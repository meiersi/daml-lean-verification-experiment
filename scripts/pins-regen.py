"""Show, or with --write update, the expected output of the pinned commands
in tests/SpliceLeanTests/Pins.lean.

A pin changes only with the maintainer's agreement (AGENTS.md). Use --write
only for a change the maintainer has agreed to (for example a choice clause
of balanceDelta from the agreed plan), and say so in the commit message.
Usage (from the repo root): python3 -I scripts/pins-regen.py [--write]
"""
import json
import pathlib
import re
import subprocess
import sys

PINS = pathlib.Path("tests/SpliceLeanTests/Pins.lean")
BLOCK = re.compile(r"/--\n(.*?)\n-/\n#guard_msgs in\n(#[^\n]+)\n", re.S)


def current_messages(cmds: list[str]) -> list[str]:
    scratch = pathlib.Path(".lake/scratch")
    scratch.mkdir(parents=True, exist_ok=True)
    f = scratch / "PinsNow.lean"
    f.write_text("import SpliceLean\n" + "".join(f"\n{c}\n" for c in cmds))
    out = subprocess.run(["lake", "env", "lean", "--json", str(f)],
                         capture_output=True, text=True)
    msgs = [json.loads(l) for l in out.stdout.splitlines() if l.startswith("{")]
    errors = [m for m in msgs if m.get("severity") == "error"]
    if errors:
        sys.exit("lean errors:\n" + "\n".join(m["data"] for m in errors))
    # one info message per command, in order
    infos = sorted((m for m in msgs if m.get("severity") == "information"),
                   key=lambda m: m["pos"]["line"])
    if len(infos) != len(cmds):
        sys.exit(f"expected {len(cmds)} messages, got {len(infos)}")
    return ["info: " + m["data"].rstrip("\n") for m in infos]


def main() -> None:
    text = PINS.read_text()
    blocks = list(BLOCK.finditer(text))
    now = current_messages([b.group(2) for b in blocks])
    changed = False
    for b, msg in zip(reversed(blocks), reversed(now)):
        if b.group(1) != msg:
            changed = True
            print(f"--- {b.group(2)}\n{msg}\n")
            text = text[:b.start(1)] + msg + text[b.end(1):]
    if not changed:
        print("pins up to date")
    elif "--write" in sys.argv:
        PINS.write_text(text)
        print("written")


if __name__ == "__main__":
    main()
