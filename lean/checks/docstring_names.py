#!/usr/bin/env python3
"""docstring_names.py [--work DIR] [--accepted TSV] [--selftest]: the declaration names that the docstrings of the library quote.

Every token in backticks in a docstring (`/-- -/`, `/-! -/`) that has the form of a declaration name, that is a dot or an underscore in it, must be a
name of the compiled library or of mathlib: a full name, the end of one, the beginning of one (a namespace), or a module or file of the package.
Read as something else and passed over: a variable with an index (`s_c`), a part of a name (`_eq`), a field of a variable (`G.cost`), a file name.
What is let through stands in accepted/docstring_names.tsv, and the list is read both ways: a name that is not on it fails, and so does a row whose
name is found, or is quoted no longer.

It says that a name exists somewhere, not that the sentence around it is true, nor that the name is one of the module that quotes it.
Needs a built package. Writes only into the work folder (default .lake/checks/docstring_names). Last line: STATUS."""
import argparse
import collections
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.environ.get("PG_DIR") or os.path.dirname(HERE))
DUMP = """import PricedGrammars
open Lean
run_cmd Lean.Elab.Command.liftTermElabM do
  let h ← IO.FS.Handle.mk (← IO.getEnv "NAMES_OUT").get! IO.FS.Mode.write
  for (n, _) in (← getEnv).constants.toList do h.putStrLn n.toString
"""
DOC = re.compile(r"/--(.*?)-/|/-!(.*?)-/", re.S)
TOKEN = re.compile(r"`([^`\n]+)`")
# letters of every alphabet: Lean names carry Greek letters and subscripts
LETTER, ALNUM = r"[^\W\d_]", r"[^\W_]"
NAME = re.compile(r"^(?:" + LETTER + r"|_)(?:" + ALNUM + r"|['!?_])*(?:\.(?:" + ALNUM + r"|['!?_])+)*$")
VARIABLE = re.compile(r"^" + LETTER + r"(?:" + ALNUM + r"|'){0,2}_" + ALNUM + r"{1,6}$")
FIELD = re.compile(r"^" + LETTER + r"(?:" + ALNUM + r"|'){0,2}\.")
FILE = re.compile(r"\.(md|lean|txt|tsv|py|sh)$")


def end(code, text):
    print(f"STATUS: {code} {text}")
    sys.exit(0 if code == "OK" else 1)


def read(p):
    with open(p, encoding="utf-8") as f:
        return f.read()


def known(names, files):
    out = set()
    for n in names:
        c = n.split(".")
        out.update(".".join(c[i:]) for i in range(len(c)))
        out.update(".".join(c[:i]) for i in range(1, len(c)))
    for f in files:
        m = f[:-5].replace(os.sep, ".")
        out.update((m, m.split(".")[-1], os.path.basename(f)))
    return out


def scan(texts, have):
    """texts: {file: text}. The unresolved names with their number and the first file; how many tokens were read"""
    missing, where, n = collections.Counter(), {}, 0
    for f, s in sorted(texts.items()):
        for m in DOC.finditer(s):
            for t in TOKEN.findall(m[1] or m[2] or ""):
                t = t.strip()
                if not NAME.match(t) or ("_" not in t and "." not in t) or VARIABLE.match(t) or t[0] == "_" or FIELD.match(t):
                    continue
                if FILE.search(t) and t not in have:
                    continue
                n += 1
                if t not in have:
                    missing[t] += 1
                    where.setdefault(t, f)
    return missing, where, n


def compare(missing, rows):
    return sorted(set(missing) - rows), sorted(rows - set(missing))


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--work", default=os.path.dirname(ROOT) + "/.lake/checks/docstring_names")
    a.add_argument("--accepted", default=HERE + "/accepted/docstring_names.tsv")
    a.add_argument("--selftest", action="store_true")
    a = a.parse_args()
    work = os.path.abspath(a.work)
    os.makedirs(work, exist_ok=True)
    out = work + "/names.txt"
    with open(work + "/Names.lean", "w", encoding="utf-8") as f:
        f.write(DUMP)
    open(out, "w").close()
    r = subprocess.run(["lake", "-d", "..", "env", "lean", work + "/Names.lean"], cwd=ROOT, env=dict(os.environ, NAMES_OUT=out), capture_output=True, text=True)
    names = [n for n in read(out).split("\n") if n]
    if r.returncode or len(names) < 10000:
        print((r.stdout + r.stderr)[:2000])
        end("FAIL", f"docstring names: the names of the library could not be read ({len(names)})")
    texts = {os.path.relpath(os.path.join(d, f), ROOT): read(os.path.join(d, f)) for d, _, fs in os.walk(ROOT + "/PricedGrammars") for f in fs
             if f.endswith(".lean")}
    have = known(names, texts)
    rows = {l.split("\t")[0] for l in read(a.accepted).split("\n") if l.strip() and l[0] != "#"}
    if a.selftest:
        texts["planted.lean"] = "/-- `Skeleton.no_such_theorem` and `Skeleton.Productive` -/"
        new, gone = compare(scan(texts, have)[0], rows | {"Planted.row_of_the_list"})
        ok = new == ["Skeleton.no_such_theorem"] and gone == ["Planted.row_of_the_list"]
        end("OK" if ok else "FAIL", f"docstring names self-test: a dead name and a stale row, both planted; reported: {new + gone}")
    missing, where, n = scan(texts, have)
    new, gone = compare(missing, rows)
    for t in new[:60]:
        print(f"  no such name: {t} ({missing[t]} times, first in {where[t]})")
    for t in gone:
        print(f"  a stale row of the list: {t}")
    end("FAIL" if new or gone else "OK", f"docstring names: {n} read in {len(texts)} files, {len(missing)} not found, {len(rows)} on the list; {len(new) + len(gone)} faults")


if __name__ == "__main__":
    main()
