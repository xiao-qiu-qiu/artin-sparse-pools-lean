"""Check the external short-interval input with the local, pinned Lean distribution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


PROOF = "Main"
AP = "Conjectures.Goldbach.GrhProgressionError"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory(project, roots):
    ordered = {}
    vendor = Path(__file__).resolve().parent / "vendor"
    if vendor.is_dir():
        grh = vendor / "grh/src"
        project = vendor
    else:
        grh = project / "Migrated/lsernau/grh-lean/grh_show_term/src"

    def visit(module):
        if module in ordered:
            return
        base = project if module == AP else grh
        source = base.joinpath(*module.split(".")).with_suffix(".lean")
        imports = re.findall(r"^import\s+([\w.]+)", source.read_text(encoding="utf-8"), re.M)
        deps = [name for name in imports if name.startswith(("Lib.", "New.")) or name == "Statements"]
        for dep in deps:
            visit(dep)
        ordered[module] = (base, source, deps)

    for root in roots:
        visit(root)
    return ordered


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--target", choices=["all", "grh", "ap"], default="all")
    args = parser.parse_args()
    project = args.project.resolve()
    out = args.out.resolve()
    lean = args.bin.resolve() / ("lean.exe" if os.name == "nt" else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(version)
    roots = {"grh": [PROOF], "ap": [AP], "all": [PROOF, AP]}[args.target]
    ordered = inventory(project, roots)
    print(len(ordered), "inputs", flush=True)
    out.mkdir(parents=True, exist_ok=True)
    packages = project / ".lake/packages"
    paths = [out, *(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir())]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["LEAN_NUM_THREADS"] = "1"
    hashes = {}
    for index, (name, (base, src, deps)) in enumerate(ordered.items(), 1):
        obj = out.joinpath(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = obj.with_suffix(".log")
        record = obj.with_suffix(".json")
        flags = ["-j1", "-M8192", "--tstack=400000", "-DautoImplicit=false",
                 "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000"]
        if name != AP:
            flags.extend(["-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"])
        key = [version, flags, digest(src), [hashes[dep] for dep in deps]]
        if record.exists() and obj.exists():
            prior = json.loads(record.read_text(encoding="utf-8"))
            if prior["inputs"] == key and prior["output"] == digest(obj):
                hashes[name] = prior["output"]
                continue
        if index % 10 == 1 or name in roots:
            print(index, name, flush=True)
        start = time.monotonic()
        with log.open("wb") as stream:
            result = subprocess.run([lean, *flags, "-R", base, "-o", obj, src],
                                    env=env, cwd=out, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(name, result.returncode, log.read_text(encoding="utf-8", errors="replace")[-2500:])
            raise SystemExit(1)
        if digest(src) != key[2]:
            raise RuntimeError(f"Changed input {src}")
        hashes[name] = digest(obj)
        record.write_text(json.dumps({"inputs": key, "output": hashes[name]}), encoding="utf-8")
        with (out / "passed.log").open("a", encoding="utf-8") as passed:
            print(index, name, f"{time.monotonic()-start:.1f}s", key[2], hashes[name], file=passed)
    print("Verified", len(ordered), "inputs", flush=True)


if __name__ == "__main__":
    main()
