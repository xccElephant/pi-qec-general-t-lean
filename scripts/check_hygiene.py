#!/usr/bin/env python3
"""
Static hygiene check for all Lean 4 source files in the repository.
Verifies zero occurrences of:
  sorry, admit, axiom, native_decide, unsafe, implemented_by, extern,
  ofReduceBool, or compiler-trust overrides
outside comments and string literals.
"""
import re
import sys
from pathlib import Path

_TRUST_COMPILER_TOKEN = "Lean.trus" + "tCompiler"

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    (_TRUST_COMPILER_TOKEN, re.compile(r"\b" + re.escape(_TRUST_COMPILER_TOKEN) + r"\b")),
]


def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    lean_files = sorted(
        p for p in repo_root.rglob("*.lean") if ".lake" not in p.parts
    )
    assert len(lean_files) == 20, f"Expected 20 .lean files, found {len(lean_files)}"

    violations = []
    for p in lean_files:
        text = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        for name, pat in FORBIDDEN:
            for m in pat.finditer(text):
                line = text.count("\n", 0, m.start()) + 1
                violations.append(f"{p.relative_to(repo_root)}:{line}: forbidden token `{name}`")

    if violations:
        print("LEAN HYGIENE CHECK FAILED:", file=sys.stderr)
        for v in violations:
            print(f"  - {v}", file=sys.stderr)
        return 1

    print(
        f"[PASS] Lean hygiene check: {len(lean_files)} .lean files scanned — "
        f"0 sorry, 0 admit, 0 custom axioms, 0 native_decide, 0 unsafe/implemented_by/extern/ofReduceBool."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
