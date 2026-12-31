#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""duplicates.py [--tree PKG] [--accepted TSV] [--hashes FILE] [--report] [--selftest]: no statement of the library stands under two names.

A search by name does not find a statement that carries two names, and printed types hide implicit arguments. So the elaborated terms are compared:

  * a THEOREM GROUP is two or more theorems whose statements are equal up to the names of bound variables and universes, implicit arguments included;
  * a DEFINITION GROUP is two or more definitions whose types AND bodies are equal in that sense. Equal types alone are no duplication.

Two declarations of one file count like two of different files. The hashes come from duplicates.lean, run on the compiled library.

Every group found must have a row in accepted/duplicates.tsv (class, kind, names of the members sorted and joined by commas, reason), and every row
must still name a group that is found: MISSING and STALE are both faults. The list is empty.

  --hashes FILE  read an existing table of hashes and do not run Lean
  --report       print every group, accepted or not
  --selftest     plant a duplicate and a stale row; each has to be reported
Exit 0 clean, 1 a fault, 2 the check could not run.
"""
import argparse, collections, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_TREE = os.environ.get("PG_DIR") or os.path.dirname(HERE)
DEFAULT_ACCEPTED = os.path.join(HERE, "accepted", "duplicates.tsv")
GEN = os.path.join(HERE, "duplicates.lean")


def run_generator(tree, out):
    env = dict(os.environ, DUPLICATES_OUT=out)
    r = subprocess.run(["lake", "-d", "..", "env", "lean", GEN], cwd=tree, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode != 0 or not os.path.exists(out):
        print("duplicates: generator FAILED (rc=%d)" % r.returncode)
        print(r.stdout)
        sys.exit(2)
    return r.stdout.strip()


def read_hashes(path):
    rows = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) != 4:
                print("duplicates: malformed census line: %r" % line)
                sys.exit(2)
            rows.append(tuple(parts))
    return rows


def measure(rows):
    """-> {(kind, names-tuple): [(name, module), ...]} for every group of size >= 2."""
    by = collections.defaultdict(list)
    for kind, name, module, h in rows:
        by[(kind, h)].append((name, module))
    groups = {}
    for (kind, _h), members in by.items():
        if len(members) >= 2:
            members.sort()
            groups[(kind, tuple(n for n, _ in members))] = members
    return groups


def read_accepted(path):
    acc = {}
    with open(path, encoding="utf-8") as f:
        for ln, line in enumerate(f, 1):
            if not line.strip() or line.startswith("#"):
                continue
            c = line.rstrip("\n").split("\t")
            if len(c) < 4:
                print("duplicates: accepted row %d has %d columns, need 4" % (ln, len(c)))
                sys.exit(2)
            cls, kind, names, note = c[0], c[1], tuple(sorted(names_ for names_ in c[2].split(","))), c[3]
            acc[(kind, names)] = (cls, note, ln)
    return acc


def verdict(groups, acc, tree, report):
    types = {}
    idx = os.path.join(tree, "corpus", "tree_index.txt")
    if os.path.exists(idx):
        with open(idx, encoding="utf-8") as f:
            for line in f:
                if line.startswith("#"):
                    continue
                p = line.rstrip("\n").split("\t")
                if len(p) == 4:
                    types[p[1]] = p[3]
    n_thm = sum(1 for k in groups if k[0] == "thm")
    n_def = sum(1 for k in groups if k[0] == "def")
    cross = sum(1 for k, v in groups.items() if len({m for _, m in v}) >= 2)
    redundant = sum(len(v) - 1 for v in groups.values())
    print("duplicate-statement census: %d theorem groups, %d definition groups "
          "(%d cross-module, %d same-module); %d redundant declarations if one survivor per group"
          % (n_thm, n_def, cross, len(groups) - cross, redundant))
    print("accepted list: %d rows" % len(acc))
    missing = [k for k in groups if k not in acc]
    stale = [k for k in acc if k not in groups]
    if report or missing:
        for kind, names in sorted(missing if not report else groups, key=lambda k: k[1][0]):
            members = groups[(kind, names)]
            tag = "" if (kind, names) in acc else "MISSING "
            print("   %s%s | %s" % (tag, kind, (types.get(members[0][0]) or "(type not in tree index)")[:220]))
            for n, m in members:
                print("      %s   [%s]" % (n, m.replace("PricedGrammars.", "")))
    for kind, names in stale:
        cls, note, ln = acc[(kind, names)]
        print("   STALE ROW (%s, line %d) %s group %s no longer measured -- %s" % (cls, ln, kind, ",".join(names), note))
    if missing or stale:
        print("duplicates: FAULTS -- %d unlisted group(s), %d stale row(s)" % (len(missing), len(stale)))
        return 1
    print("duplicates: clean -- every duplicate-statement group is on the accepted list, and every row still fires")
    return 0


def selftest(tree, accepted):
    """A planted duplicate (a new name with the hash of an existing theorem) has to be reported as MISSING, a planted row as STALE."""
    ok = fail = 0
    with tempfile.TemporaryDirectory() as td:
        census = os.path.join(td, "census.txt")
        print(run_generator(tree, census))
        rows = read_hashes(census)
        thm = next(r for r in rows if r[0] == "thm")
        planted = rows + [("thm", "PricedGrammars.ZzSelftest.planted_duplicate", "PricedGrammars.ZzSelftest", thm[3])]
        acc = read_accepted(accepted)
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = verdict(measure(planted), acc, tree, False)
        out = buf.getvalue()
        if rc == 1 and "MISSING thm" in out and "planted_duplicate" in out:
            ok += 1; print("selftest ok:   planted duplicate statement -> RED, named as MISSING")
        else:
            fail += 1; print("selftest FAIL: planted duplicate not caught for the right reason\n" + out)
        fake = dict(acc)
        fake[("thm", ("PricedGrammars.ZzSelftest.a", "PricedGrammars.ZzSelftest.b"))] = ("FABRICATED", "selftest", 0)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = verdict(measure(rows), fake, tree, False)
        out = buf.getvalue()
        if rc == 1 and "STALE ROW (FABRICATED" in out:
            ok += 1; print("selftest ok:   fabricated accepted row -> RED, named as STALE")
        else:
            fail += 1; print("selftest FAIL: stale row not caught for the right reason\n" + out)
        rc_real = verdict(measure(rows), acc, tree, False)
        print("selftest note: the real census today is %s" % ("GREEN" if rc_real == 0 else "RED"))
    print("selftest: %d ok, %d failed (of 2)" % (ok, fail))
    return 0 if fail == 0 else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", default=DEFAULT_TREE)
    ap.add_argument("--accepted", default=DEFAULT_ACCEPTED)
    ap.add_argument("--hashes", default=None, help="reuse an existing census file (skip the generator)")
    ap.add_argument("--report", action="store_true", help="list every group, accepted or not")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    for p in (a.tree, a.accepted, GEN):
        if not os.path.exists(p):
            print("duplicates: cannot read %s" % p); sys.exit(2)
    if a.selftest:
        rc = selftest(a.tree, a.accepted)
        print("STATUS: %s duplicates self-test" % ("FAIL" if rc else "OK"))
        sys.exit(rc)
    if a.hashes:
        rows = read_hashes(a.hashes)
    else:
        with tempfile.TemporaryDirectory() as td:
            census = os.path.join(td, "census.txt")
            print(run_generator(a.tree, census))
            rows = read_hashes(census)
    rc = verdict(measure(rows), read_accepted(a.accepted), a.tree, a.report)
    print("STATUS: %s duplicates" % ("FAIL" if rc else "OK"))
    sys.exit(rc)


if __name__ == "__main__":
    main()
