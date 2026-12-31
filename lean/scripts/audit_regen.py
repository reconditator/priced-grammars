#!/usr/bin/env python3
"""audit_regen.py -- regenerate the library's axiom record `PricedGrammars/Audit.lean` from the declaration index.

usage: audit_regen.py [--check] [--out FILE]

Reads `corpus/tree_index.txt` (kind, full name, module, type) and writes `Audit.lean` as one
`#print axioms <full name>` line per declaration, GROUPED BY MODULE (Classical first, then the folders in roll-up order,
modules alphabetical within a folder), each module under a `-- <dotted module>` comment line, with no dates.
The header is the classic-command-file form (plain `import PricedGrammars`, the long-line linter off, a module
docstring that says what the roster is and how to run it). With --check it compares the set of names in the
present record with the index and prints the missing and the stale ones (exit 1 if either is non-empty) without
writing. Stdlib only. Run from anywhere; PG_DIR names another package root.
"""
import os
import re
import sys

H = os.environ.get('PG_DIR') or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INDEX = os.path.join(H, 'corpus', 'tree_index.txt')
AUDIT = os.path.join(H, 'PricedGrammars', 'Audit.lean')
ORDER = ['Classical', 'Skeleton', 'ChargedOperator', 'Charge', 'Pricing', 'DerivationLaw', 'Solver', 'Diversity',
         'Sweep', 'Estimation', 'StructureChange', 'Countable', 'Witness']
HEADER = '''/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
import PricedGrammars

-- The record names declarations by full name; long lines are unavoidable here and are not
-- a style target.
set_option linter.style.longLine false

/-!
# The axiom record

One `#print axioms` line per declaration of the declaration index, grouped by
module: the general mathematics of `Classical/` first, then the folders in the order the root module imports them,
modules alphabetical within a folder. This is a command file, not a module of the library: it imports the root and
prints. Running this file (`lake -d .. env lean PricedGrammars/Audit.lean`) prints, for each of them, the axioms it
depends on; every line must name a subset of `propext`, `Classical.choice` and `Quot.sound`. The record is generated
from the index (`corpus/tree_index.txt`), which leaves out the private declarations and the compiler's internal ones;
`scripts/EnvCheck.lean` reads the axioms of every declaration of the built library, those included.
-/

'''


def load_index():
    rows = []
    for ln in open(INDEX, encoding='utf-8'):
        c = ln.rstrip('\n').split('\t')
        if len(c) < 3 or c[0].startswith('#'):
            continue
        mod = c[2]
        if mod.startswith('PricedGrammars.'):
            mod = mod[len('PricedGrammars.'):]
        rows.append((mod, c[1]))
    return rows


def module_key(mod):
    top = mod.split('.')[0]
    return (ORDER.index(top) if top in ORDER else len(ORDER), mod)


def main():
    if '--help' in sys.argv or '-h' in sys.argv:
        print(__doc__); return
    check = '--check' in sys.argv
    out = AUDIT
    if '--out' in sys.argv:
        out = sys.argv[sys.argv.index('--out') + 1]
    rows = load_index()
    by_mod = {}
    for mod, name in rows:
        by_mod.setdefault(mod, []).append(name)
    names = {n for _, n in rows}
    if check:
        have = set(re.findall(r'^#print axioms (\S+)$', open(AUDIT, encoding='utf-8').read(), re.M))
        missing = sorted(names - have); stale = sorted(have - names)
        print(f'roster: {len(have)} lines; index: {len(names)} declarations; missing {len(missing)}; stale {len(stale)}')
        for n in missing[:10]:
            print('  missing', n)
        for n in stale[:10]:
            print('  stale', n)
        sys.exit(1 if (missing or stale) else 0)
    body = []
    for mod in sorted(by_mod, key=module_key):
        body.append(f'-- {mod}')
        for name in sorted(by_mod[mod]):
            body.append(f'#print axioms {name}')
        body.append('')
    open(out, 'w', encoding='utf-8').write(HEADER + '\n'.join(body))
    print(f'record written: {len(names)} lines in {len(by_mod)} modules -> {out}')


if __name__ == '__main__':
    main()
