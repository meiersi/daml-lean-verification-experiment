"""Source gates for splice-lean (run by scripts/check.sh as `python3 -I`).

trust     -- no `axiom`, `opaque`, `native_decide`, `implemented_by`, `extern`,
             `unsafe` in Lean code; `sorry` only on a line marked
             `-- pending property` (a stated, not yet proved property).
citations -- every top-level `def`/`abbrev`/`structure`/`inductive`/`class` in
             SpliceLean/ carries a docstring with a source line:
               Daml: <checkout>/<path>:L<n>[-L<m>]   mirrors Daml code
               Spec: <checkout>/<path>[:L<n>]        follows the LF spec / ledger model
               Model: <reason>                       modelling choice, no source
             and every cited `_refs/<checkout>/<path>` exists (when _refs/ is
             present) with at least <m> lines.

Comments and string literals are blanked by a small lexer (nested block
comments, escapes, string gaps) before the token scan, so prose and data do
not trip the trust gate.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN = ["axiom", "opaque", "native_decide", "implemented_by", "extern", "unsafe"]
PENDING = "-- pending property"


def blank(src: str) -> str:
    """Replace comments and string/char literals by spaces, keeping newlines."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j): depth += 1; j += 2
                elif src.startswith("-/", j): depth -= 1; j += 2
                else: j += 1
            out.append(re.sub(r"[^\n]", " ", src[i:j])); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(re.sub(r"[^\n]", " ", src[i:j])); i = j
        elif c == "'" and i + 2 < n and (src[i + 2] == "'" or src[i + 1] == "\\"):
            j = src.find("'", i + 2) + 1 or n
            out.append(" " * (j - i)); i = j
        else:
            out.append(c); i += 1
    return "".join(out)


def lean_files():
    for d in ["SpliceLean", "tests"]:
        yield from sorted((ROOT / d).rglob("*.lean"))
    yield from sorted(ROOT.glob("*.lean"))


def trust() -> list[str]:
    errs = []
    for f in lean_files():
        raw = f.read_text().splitlines()
        code = blank(f.read_text()).splitlines()
        for k, (r, c) in enumerate(zip(raw, code), 1):
            where = f"{f.relative_to(ROOT)}:{k}"
            for tok in FORBIDDEN:
                if re.search(rf"(?<![\w.']){tok}(?![\w'])", c):
                    errs.append(f"{where}: forbidden `{tok}`")
            if re.search(r"(?<![\w.'])sorry(?![\w'])", c) and not r.rstrip().endswith(PENDING):
                errs.append(f"{where}: `sorry` outside a line marked `{PENDING}`")
    return errs


DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|nonrec)\s+)*"
    r"(def|abbrev|structure|inductive|class)\s+(\S+)")
CITE = re.compile(r"^\s*(?:/--\s*)?(Daml|Spec|Model):\s*(\S.*?)\s*(?:-/)?\s*$", re.M)


def citations() -> list[str]:
    errs = []
    refs = ROOT / "_refs"
    for f in sorted((ROOT / "SpliceLean").rglob("*.lean")):
        src = f.read_text()
        code = blank(src).splitlines()
        lines = src.splitlines()
        for k, c in enumerate(code):
            m = DECL.match(c)
            if not m:
                continue
            where = f"{f.relative_to(ROOT)}:{k + 1}"
            # the docstring ending right above the declaration (attributes may sit between)
            j = k - 1
            while j >= 0 and lines[j].lstrip().startswith("@["):
                j -= 1
            if j < 0 or not lines[j].rstrip().endswith("-/"):
                errs.append(f"{where}: `{m.group(2)}` has no docstring with a Daml:/Spec:/Model: line")
                continue
            start = j
            while start > 0 and "/--" not in lines[start]:
                start -= 1
            doc = "\n".join(lines[start:j + 1])
            cites = CITE.findall(doc)
            if not cites:
                errs.append(f"{where}: `{m.group(2)}` docstring lacks a Daml:/Spec:/Model: line")
            for kind, target in cites:
                if kind == "Model" or not refs.is_dir():
                    continue
                pm = re.match(r"([^\s:]+)(?::L(\d+)(?:-L(\d+))?)?", target)
                path = refs / pm.group(1)
                last = int(pm.group(3) or pm.group(2) or 0)
                if not path.is_file():
                    errs.append(f"{where}: cited `_refs/{pm.group(1)}` does not exist")
                elif last and last > len(path.read_text(errors="replace").splitlines()):
                    errs.append(f"{where}: cited line L{last} is past the end of `{pm.group(1)}`")
    return errs


def main() -> int:
    gates = {"trust": trust, "citations": citations}
    which = sys.argv[1:] or list(gates)
    bad = 0
    for g in which:
        errs = gates[g]()
        print(f"{g}: {'ok' if not errs else f'{len(errs)} problem(s)'}")
        for e in errs:
            print("  " + e)
        bad += len(errs)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
