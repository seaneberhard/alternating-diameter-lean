"""Replay the private 40-page proof in the pinned local project."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
pin = "599bddd849675ca83063bdda63bdf94772f4e11e"
def verify(cond, msg):
    if not cond:
        raise SystemExit(msg)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

manifest = {}
for line in (root / "READING-SHA256SUMS").read_text(encoding="utf8").splitlines():
    value, name = line.split("  ", 1)
    verify(name not in manifest, f"Repeated path {name}")
    manifest[name] = value
    verify(digest(root / name) == value, f"Hash mismatch in {name}")

def imports(path):
    return re.findall(r"^import ([\w.]+)", path.read_text(encoding="utf-8-sig"), re.M)

audit = root / "Check38.lean"
sources = {name[:-5].replace("/", "."): Path(name) for name in manifest
           if name.startswith("Reduction/") and name.endswith(".lean")}
modules = {m for m in sources if m.startswith("Reduction.Read")}
verify(len(modules) == 164 and set(imports(audit)) == modules, "Reading module list differs")
verify(len(sources) == 226, "Incomplete private extension")
verify("Reduction.ReadRestart" not in sources and "Reduction.ReadMixedOpening" not in sources,
       "Wrong edition of the opening")
seen, active, order, prereq, background = set(), set(), [], set(), set()
def visit(m):
    if m in seen:
        return
    verify(m not in active, f"Cyclic import {m}")
    if m not in sources:
        verify(not m.startswith("Reduction.Read"), f"Missing reading module {m}")
        if m.startswith(("Reduction.", "Radius.")):
            background.add(m.replace(".", "/") + ".lean")
        return
    active.add(m)
    for child in imports(sources[m]):
        if m in modules and child not in modules and child.startswith(("Reduction.", "Radius.")):
            prereq.add(child)
        visit(child)
    active.remove(m)
    seen.add(m)
    if m in modules:
        order.append(m)

for key in sorted(modules):
    visit(key)
verify(seen == set(sources), "Unused or incomplete source list")
print(f"Verified {len(manifest)} files and {len(order)} reading modules", flush=True)
if "--check-files" in sys.argv:
    raise SystemExit(0)

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()
verify(subprocess.run(["git", "merge-base", "--is-ancestor", pin, "HEAD"]).returncode == 0,
       f"Missing pinned base {pin} in this checkout")
added = set(manifest) | {"READING-SHA256SUMS"}
changes = set(git("diff", "--no-renames", "--name-status", pin, "HEAD").splitlines())
verify(changes == {"A\t" + name for name in added}, "Expected only the recorded additions to the pinned base")
verify(not git("status", "--porcelain", "--untracked-files=no"), "Tracked files differ from the checked commit")
tracked = set(git("ls-files").splitlines())
verify(background <= tracked, f"Missing base modules {background - tracked}")
verify(added <= tracked, "Untracked files in the extension")
if "--check-project" in sys.argv:
    print("Pinned project and direct background imports verified")
    raise SystemExit(0)
if "--local" not in sys.argv:
    subprocess.run(["lake", "build", *sorted(prereq)], check=True)
    subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()), "--local"], check=True)
else:
    build = root / ".lake/build/lib/lean"
    for m in order:
        source = sources[m]
        obj = build / source.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {source}", flush=True)
        subprocess.run(["lean", "-o", str(obj), str(source)], check=True)
    subprocess.run(["lean", audit.name], check=True)
