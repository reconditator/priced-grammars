#!/usr/bin/env python3
"""book_audit_regen.py -- regenerate the statement layer's axiom record `Book/Audit.lean` from its sources.

usage: book_audit_regen.py [--check] [--out FILE]

Reads the theorems and lemmas of `Book/Chapter*.lean` (under their namespaces, comments stripped) and writes
`Book/Audit.lean` as one `#print axioms <full name>` line per theorem, grouped by file under a
`-- <module>` comment line. The header is the classic-command-file form of
`PricedGrammars/Audit.lean` (plain `import Book`, the long-line linter off, a module docstring). With --check it
compares the names in the present record with the files of `Book/` and prints the missing and the stale ones (exit 1 if
either is non-empty) without writing. Stdlib only. Run from anywhere; PG_DIR names another package root.
"""
import glob
import os
import re
import sys

H = os.environ.get('PG_DIR') or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AUDIT = os.path.join(H, 'Book', 'Audit.lean')
HEADER = '''/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
import Book

-- The record names declarations by full name; long lines are unavoidable here and are not
-- a style target.
set_option linter.style.longLine false

/-!
# The axiom record of the statement layer

One `#print axioms` line per theorem of `Book/` (the book's clauses as Lean statements), grouped by chapter file.
This is a command file, not a module of the layer: it imports the root `Book` and prints. Running it
(`lake -d .. env lean Book/Audit.lean`) prints, for every theorem, the axioms it depends on, through the whole chain of
library declarations its proof names; every line must name a subset of `propext`, `Classical.choice` and
`Quot.sound`. The record is generated from the Book sources and is complete by construction: a theorem without a
line is a defect of the generator, not a choice.
-/

'''


def strip_comments(text):
    out = []; i = 0; n = len(text); depth = 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1: break
            i = j; continue
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth == 0 or text[i] == "\n": out.append(text[i])
        i += 1
    return "".join(out)


RE_NS = re.compile(r"^\s*namespace\s+(\S+)")
RE_SEC = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")
RE_END = re.compile(r"^\s*end\b\s*(\S*)")
RE_THM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)")


def decls():
    out = []
    for f in sorted(glob.glob(os.path.join(H, "Book", "Chapter*.lean"))):
        mod = "Book." + os.path.splitext(os.path.basename(f))[0]
        scopes = []
        names = []
        for line in strip_comments(open(f, encoding="utf-8").read()).split("\n"):
            m = RE_NS.match(line)
            if m: scopes.append(("namespace", m.group(1))); continue
            m = RE_SEC.match(line)
            if m: scopes.append(("section", m.group(1))); continue
            m = RE_END.match(line)
            if m:
                if scopes: scopes.pop()
                continue
            m = RE_THM.match(line)
            if m:
                ns = ".".join(name for kind, name in scopes if kind == "namespace")
                names.append((ns + "." if ns else "") + m.group(1))
        out.append((mod, names))
    return out


def render(groups):
    parts = [HEADER]
    for mod, names in groups:
        parts.append(f"-- {mod}\n")
        parts.extend(f"#print axioms {n}\n" for n in names)
        parts.append("\n")
    return "".join(parts).rstrip("\n") + "\n"


def main():
    groups = decls()
    if '--check' in sys.argv[1:]:
        want = {n for _, ns in groups for n in ns}
        have = set()
        if os.path.exists(AUDIT):
            have = {ln.split(None, 2)[2].strip() for ln in open(AUDIT, encoding='utf-8') if ln.startswith('#print axioms ')}
        missing, stale = sorted(want - have), sorted(have - want)
        print(f"Book audit: {len(want)} theorems in Book, {len(have)} lines in the record, missing {len(missing)}, stale {len(stale)}")
        for n in missing: print("  MISSING", n)
        for n in stale: print("  STALE", n)
        sys.exit(1 if missing or stale else 0)
    text = render(groups)
    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else AUDIT
    open(out, 'w', encoding='utf-8').write(text)
    print(f"Book/Audit.lean written: {sum(len(ns) for _, ns in groups)} theorems over {len(groups)} files -> {os.path.relpath(AUDIT, H)}")


if __name__ == '__main__':
    main()
