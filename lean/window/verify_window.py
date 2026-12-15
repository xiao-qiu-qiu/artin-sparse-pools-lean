"""Build the short-window extension, inspect its export, or replay it offline."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import verify


TARGET = "Artin.short_window"
EXPORT = "artin-window.jsonl"
REDUCTION = ["ArtinDivisor", "ArtinEuler", "ArtinTail", "ArtinPrimeAP", "ArtinWindowScale",
             "ArtinWindowBounds", "ArtinCenter", "ArtinWindow", "ArtinProgressions", "ArtinWindowAudit"]
FINAL = ["ArtinFullWindow", "ArtinFinalAudit"]


def check_core(out, project, folder):
    if not out.exists():
        verify.build(out, project, folder)
    log = (out / "build.log").read_text(encoding="utf-8").splitlines()
    files = verify.module_order() + [ROOT / "WholeAudit.lean"]
    if len(log) != 2 + len(files) or verify.MATHLIB not in log[1]:
        raise ValueError("Incomplete core build")
    for record, source in zip(log[2:], files):
        name, checksum, _ = record.split()
        if source.stem != name or verify.sha256(source) != checksum or not (out / f"{name}.olean").is_file():
            raise ValueError(f"Stale core build: {source.name}")


def build(base, project, folder, reduction_only):
    core = base / "clean"
    inputs = base / "grh436"
    out = base / "window-clean"
    check_core(core, project, folder)
    subprocess.run([sys.executable, "-I", "-B", HERE / "build_inputs.py", "--bin", folder,
                    "--project", project, "--out", inputs, "--target", "ap" if reduction_only else "all"],
                   check=True)
    lean = verify.executable("lean", folder)
    exporter = verify.executable("leanexport", folder)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    out.mkdir(parents=True, exist_ok=True)
    packages = project / ".lake/packages"
    paths = [out, core, inputs, *(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir())]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["LEAN_NUM_THREADS"] = "1"
    flags = ["-j1", "-M8192", "--tstack=400000", "-DautoImplicit=false",
             "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
    history = [version, flags, verify.sha256(core / "ArtinSparsePools.olean"),
               verify.sha256(inputs / "Conjectures/Goldbach/GrhProgressionError.olean")]
    modules = REDUCTION if reduction_only else REDUCTION + FINAL
    for name in modules:
        if name == FINAL[0]:
            history.append(verify.sha256(inputs / "Main.olean"))
        src = HERE / f"{name}.lean"
        obj = out / f"{name}.olean"
        log = out / f"{name}.log"
        record = out / f"{name}.json"
        history.append(verify.sha256(src))
        if record.exists() and obj.exists() and log.exists():
            data = json.loads(record.read_text(encoding="utf-8"))
            if data["key"] == history and data["output"] == verify.sha256(obj):
                history.append(data["output"])
                continue
        print("Checking", name, flush=True)
        with log.open("wb") as stream:
            rc = subprocess.run([lean, *flags, "-R", HERE, "-o", obj, src],
                                env=env, cwd=out, stdout=stream, stderr=subprocess.STDOUT).returncode
        if rc:
            raise RuntimeError(log.read_text(encoding="utf-8", errors="replace")[-3000:])
        if verify.sha256(src) != history[-1]:
            raise ValueError(f"Changed input {name}")
        checksum = verify.sha256(obj)
        record.write_text(json.dumps({"key": history, "output": checksum}), encoding="utf-8")
        history.append(checksum)
    if reduction_only:
        print("Verified the short-window reduction with its stated input")
        return
    print((out / "ArtinFinalAudit.log").read_text(encoding="utf-8"), flush=True)
    path = out / EXPORT
    part = path.with_suffix(".partial")
    with part.open("wb") as stream:
        subprocess.run([exporter, "ArtinFullWindow", "--", TARGET], env=env, cwd=out,
                       stdout=stream, check=True)
    part.replace(path)
    path.with_suffix(".sha256").write_text(f"{verify.sha256(path)}  {EXPORT}\n", encoding="ascii")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--build", type=Path)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--reduction-only", action="store_true")
    parser.add_argument("--inspect-only", action="store_true")
    parser.add_argument("--export", type=Path, default=HERE / EXPORT)
    args = parser.parse_args()
    if args.reduction_only and not args.build:
        parser.error("--reduction-only requires --build")
    path = args.export.resolve()
    if args.build:
        if not args.project or not args.bin:
            parser.error("--build requires --project and --bin")
        build(args.build.resolve(), args.project.resolve(), args.bin.resolve(), args.reduction_only)
        if args.reduction_only:
            return
        path = args.build.resolve() / "window-clean" / EXPORT
    verify.inspect_export(path, TARGET)
    if not args.inspect_only:
        verify.replay(path, args.bin)


if __name__ == "__main__":
    main()
