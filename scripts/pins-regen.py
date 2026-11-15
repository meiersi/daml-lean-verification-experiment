"""Print the current output of the pinned commands, to compare with or paste
into tests/SpliceLeanTests/Pins.lean. A pin is changed only with the
maintainer's agreement (AGENTS.md); this only shows what Lean prints now.
Usage: python3 -I scripts/pins-regen.py   (from the repo root)"""
import re, subprocess, sys, pathlib
pins = pathlib.Path("tests/SpliceLeanTests/Pins.lean").read_text()
cmds = re.findall(r"^#guard_msgs in\n(#\S+(?: axioms)? \S+)$", pins, re.M)
scratch = pathlib.Path(".lake/scratch"); scratch.mkdir(parents=True, exist_ok=True)
f = scratch / "PinsNow.lean"
f.write_text("import SpliceLean\n" + "".join(f"\n#guard_msgs in\n{c}\n" for c in cmds))
out = subprocess.run(["lake", "env", "lean", str(f)], capture_output=True, text=True)
print(out.stdout + out.stderr)
