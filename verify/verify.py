"""Build or replay the Lean 4.36.0 sparse-pool theorem. Standard library only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parent
TARGET = "Artin.sparse_pools"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPORT = "artin-export.jsonl"


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def executable(name, folder):
    path = shutil.which(name, path=str(folder.resolve()) if folder else None)
    if not path:
        raise FileNotFoundError(f"Set --bin to a Lean 4.36.0 bin directory containing {name}")
    return str(Path(path).resolve())


def module_order():
    sources = {p.stem: p for p in (ROOT / "src").glob("*.lean")}
    ordered = []

    def visit(name):
        if name in ordered:
            return
        for line in sources[name].read_text(encoding="utf-8").splitlines():
            dep = re.fullmatch(r"import (Artin\w+)", line)
            if dep:
                visit(dep[1])
        ordered.append(name)

    visit("ArtinAudit")
    if set(ordered) != sources.keys():
        raise ValueError(f"Files missing from audit: {sources.keys() - set(ordered)}")
    return [sources[name] for name in ordered]


def build(out, project, folder):
    lean = executable("lean", folder)
    exporter = executable("leanexport", folder)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(version)
    lock = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    if not any(pkg["name"] == "mathlib" and pkg.get("rev") == MATHLIB for pkg in lock["packages"]):
        raise ValueError(f"Expected mathlib {MATHLIB}")
    packages = project / lock.get("packagesDir", ".lake/packages")
    paths = [out] + [pkg / ".lake/build/lib/lean" for pkg in sorted(packages.iterdir()) if pkg.is_dir()]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["LEAN_NUM_THREADS"] = "1"
    flags = ["-j1", "-M8192", "--tstack=65536", "-DautoImplicit=false",
             "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
    files = module_order() + [ROOT / "WholeAudit.lean"]
    out.mkdir(parents=True, exist_ok=False)
    hashes = {file: sha256(file) for file in files}
    with (out / "build.log").open("w", encoding="utf-8") as log:
        print(version, "\nmathlib", MATHLIB, file=log, flush=True)
        for i, file in enumerate(files, 1):
            name = file.stem
            print(f"[{i}/{len(files)}] {name}", flush=True)
            cmd = [lean, *flags, "-R", file.parent, "-o", out / f"{name}.olean", file]
            start = time.monotonic()
            with (out / f"{name}.log").open("wb") as output:
                rc = subprocess.run(cmd, cwd=out, env=env, stdout=output, stderr=subprocess.STDOUT).returncode
            if rc:
                raise RuntimeError((out / f"{name}.log").read_text(encoding="utf-8"))
            print(f"{name} {hashes[file]} {time.monotonic()-start:.1f}s", file=log, flush=True)
    if any(sha256(file) != checksum for file, checksum in hashes.items()):
        raise RuntimeError("Source changed during build")
    print((out / "WholeAudit.log").read_text(encoding="utf-8"), flush=True)
    print("Exporting", TARGET, flush=True)
    with (out / EXPORT).open("xb") as stream:
        subprocess.run([exporter, "ArtinSparsePools", "--", TARGET], cwd=out, env=env,
                       stdout=stream, check=True)
    digest = sha256(out / EXPORT)
    (out / EXPORT).with_suffix(".sha256").write_text(f"{digest}  {EXPORT}\n", encoding="ascii")


def inspect_export(path):
    expected = path.with_suffix(".sha256").read_text(encoding="ascii").split()[0]
    digest = hashlib.sha256()
    names = [()]
    axioms = set()
    found = False
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean 4.36.0 export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            record = json.loads(line)
            if "in" in record:
                if record["in"] != len(names):
                    raise ValueError("Unexpected name index")
                part = record.get("str", record.get("num"))
                names.append(names[part["pre"]] + (str(part.get("str", part.get("i"))),))
            elif "axiom" in record:
                entry = record["axiom"]
                name = ".".join(names[entry["name"]])
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                count += 1
                entry = record["thm"]
                if ".".join(names[entry["name"]]) == TARGET:
                    if found or "value" not in entry:
                        raise ValueError(f"Invalid target {TARGET}")
                    found = True
    if not found or axioms != AXIOMS or digest.hexdigest() != expected:
        raise ValueError("Target, axioms or SHA256 mismatch")
    print("SHA256", expected)
    print(f"{path.stat().st_size} bytes, {count} theorem entries")
    print("Target", TARGET)
    print("Axioms", ", ".join(sorted(axioms)), flush=True)


def replay(path, folder):
    checker = executable("leanchecker", folder)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="artin-", dir=path.parent) as empty:
        print("Empty working directory, LEAN_PATH unset, leanchecker --from-export", flush=True)
        subprocess.run([checker, "--from-export", path], check=True, cwd=empty, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--project", type=Path, help="Lake project with the pinned mathlib build")
    parser.add_argument("--build", type=Path, help="Build and export to a new directory")
    parser.add_argument("--inspect-only", action="store_true", help="Check the export without replay")
    parser.add_argument("--export", type=Path, default=ROOT / EXPORT)
    args = parser.parse_args()
    path = args.export.resolve()
    if args.build:
        if not args.project:
            parser.error("--build requires --project")
        build(args.build.resolve(), args.project.resolve(), args.bin)
        path = args.build.resolve() / EXPORT
    inspect_export(path)
    if not args.inspect_only:
        replay(path, args.bin)


if __name__ == "__main__":
    main()
