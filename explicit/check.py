#!/usr/bin/env python3
"""Check the numerical diameter certificate in this repository using the pinned PowerGap sources."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FLAGS = ["-j2", "-s", "65536", "-DrelaxedAutoImplicit=false",
         "-DmaxSynthPendingDepth=3", "-DmaxRecDepth=32768", "-DmaxHeartbeats=1500000"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def verify_files(root, name):
    for line in (HERE / name).read_text(encoding="utf-8").splitlines():
        expected, relative = line.split("  ", 1)
        path = root / relative
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Wrong source revision or changed file at {path}")


def run(cmd, cwd, env=None, output=None):
    print("+", " ".join(map(str, cmd)), flush=True)
    subprocess.run(cmd, check=True, cwd=cwd, env=env, stdout=output)


def prepare(alt):
    stage = Path(tempfile.mkdtemp(prefix="diameter-check-"))
    print(f"Temporary build directory {stage}", flush=True)
    for src in (HERE / "order.txt").read_text().splitlines() + ["CheckBridge.lean"]:
        dst = stage / src
        dst.parent.mkdir(parents=True, exist_ok=True)
        base = alt if src.startswith(("Reduction/", "Radius/", "Radius.lean")) else HERE
        shutil.copyfile(base / src, dst)
    run(["patch", "-s", "-p1", "-i", str(HERE / "lean436.patch")], stage)
    run(["patch", "-s", "-p1", "-i", str(HERE / "tuning.patch")], stage)
    verify_files(stage, "ported.sha256")
    return stage


def check(stage, replay):
    env = os.environ.copy()
    out = stage / "oleans"
    out.mkdir()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
    env["LEAN_NUM_THREADS"] = "2"
    version = subprocess.check_output(["lean", "--version"], cwd=stage, env=env, text=True)
    print(version.strip(), flush=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Use Lean 4.36.0.")
    for src in (HERE / "order.txt").read_text().splitlines():
        dest = out / Path(src).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        opts = ["-DwarningAsError=true"] if (HERE / src).is_file() else [
            "-Dpp.unicode.fun=true", "-Dweak.linter.mathlibStandardSet=false", "-DwarningAsError=true"]
        run(["lean", *FLAGS, *opts, "-o", str(dest), src], stage, env)
    report = stage / "Bridge.report"
    with report.open("wb") as f:
        run(["lean", *FLAGS, "-DwarningAsError=true", "CheckBridge.lean"], stage, env, f)
    text = report.read_text(encoding="utf-8")
    print(text, flush=True)
    actual = [line for line in text.splitlines() if "depends on axioms" in line]
    if len(actual) != 4 or any(not line.endswith(AXIOMS) for line in actual):
        raise SystemExit("Unexpected axiom report.")
    if report.read_bytes() != (HERE / "Bridge.report").read_bytes():
        raise SystemExit("The printed theorem report differs. Inspect both reports.")
    if replay:
        env["LEAN_NUM_THREADS"] = "1"
        run(["leanchecker", "--fresh", "-v", "Bridge"], stage, env)
    print(f"Checks passed. The compiled modules and report are in {stage}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("powergap", type=Path, help="The powergap subdirectory of finitary-gromov-lean")
    parser.add_argument("--prepare-only", action="store_true", help="Only check hashes and apply the port in a temporary tree")
    parser.add_argument("--prebuilt", action="store_true", help="Use an existing Lean 4.36 PATH and absolute LEAN_PATH containing PowerGap.Main")
    parser.add_argument("--no-replay", action="store_true", help="Compile and check axioms without the second kernel replay")
    parser.add_argument("--inside-lake", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    alt, pg = HERE.parent, args.powergap.resolve()
    verify_files(HERE, "SHA256SUMS")
    verify_files(alt, "diameter.sha256")
    verify_files(pg, "powergap.sha256")
    if args.inside_lake:
        stage = args.inside_lake
        verify_files(stage, "ported.sha256")
    else:
        stage = prepare(alt)
    shutil.copyfile(pg / "lean-toolchain", stage / "lean-toolchain")
    if args.prepare_only:
        return
    if args.prebuilt or args.inside_lake:
        check(stage, not args.no_replay)
    else:
        run(["lake", "build", "PowerGap.Main"], pg)
        cmd = ["lake", "env", "python3", str(HERE / "check.py"), str(pg),
               "--inside-lake", str(stage)]
        if args.no_replay:
            cmd.append("--no-replay")
        run(cmd, pg)


if __name__ == "__main__":
    main()
