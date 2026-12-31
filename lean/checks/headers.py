#!/usr/bin/env python3
"""headers.py [--tree PKG] [--accepted TSV] [--write | --selftest]: the sections of the module docstrings.

Every module of the library carries in its text the three headings

    ## Main results      ## Modeling decisions      ## Scope

A module without one is let through only by a row of accepted/headers.tsv (module, missing sections joined by commas, reason) that names exactly what
is missing. The list is read both ways: MISSING, a gap that is not on it; STALE, a row whose module has the section now or is gone. It is empty.
--write writes the rows anew. Reads the text only; nothing has to be built. Exit 0 when clean.
"""
import argparse, os, re, sys, tempfile, shutil

SECTIONS = ('## Main results', '## Modeling decisions', '## Scope')
SHORT = {'## Main results': 'main-results', '## Modeling decisions': 'modeling-decisions',
         '## Scope': 'scope'}


def modules(tree):
    """Every module of the library: what the roll-up imports and, through the folder hubs, what those import."""
    roll = os.path.join(tree, 'PricedGrammars.lean')
    out = []; seen = set(); queue = []
    for ln in open(roll, encoding='utf-8'):
        m = re.match(r'^(?:public )?import (PricedGrammars\.\S+)\s*$', ln)
        if m:
            queue.append(m.group(1))
    while queue:
        mod = queue.pop(0)
        if mod in seen:
            continue
        seen.add(mod); out.append(mod)
        path = os.path.join(tree, mod.replace('.', os.sep) + '.lean')
        if os.path.exists(path):
            text = open(path, encoding='utf-8').read()
            if 'module -- shake: keep-all' in text:  # a hub: a module that only imports
                for ln in text.split('\n'):
                    m = re.match(r'^(?:public )?import (PricedGrammars\.\S+)\s*$', ln)
                    if m:
                        queue.append(m.group(1))
    return out


def measure(tree):
    got = {}
    for mod in modules(tree):
        p = os.path.join(tree, *mod.split('.')) + '.lean'
        src = open(p, encoding='utf-8').read()
        miss = [SHORT[s] for s in SECTIONS if s not in src]
        if miss:
            got[mod] = ','.join(miss)
    return got


def recorded(path):
    rec = {}
    for ln in open(path, encoding='utf-8'):
        if ln.startswith('#') or not ln.strip():
            continue
        c = ln.rstrip('\n').split('\t')
        rec[c[0]] = c[1] if len(c) > 1 else ''
    return rec


def verdict(tree, acc, quiet=False):
    got, rec = measure(tree), recorded(acc)
    bad = 0
    for m, s in sorted(got.items()):
        if rec.get(m) != s:
            bad += 1
            if not quiet:
                print(f'   MISSING {m}: lacks {s}' + (f' (listed as {rec[m]})' if m in rec else ' (not listed)'))
    for m, s in sorted(rec.items()):
        if m not in got:
            bad += 1
            if not quiet:
                print(f'   STALE {m}: listed as lacking {s}, now carries every section (or left the roll-up)'
                      ' -- delete the row')
    if not quiet:
        print(f'modules: {len(modules(tree))}   lacking a header section: {len(got)}   listed: {len(rec)}')
        print('headers: ' + ('clean -- every gap is exactly as recorded' if bad == 0
                            else f'FAULTS -- {bad} rows disagree'))
    return bad == 0


def write(tree, acc):
    head = [l for l in open(acc, encoding='utf-8') if l.startswith('#')] if os.path.exists(acc) else []
    got = measure(tree)
    with open(acc, 'w', encoding='utf-8') as f:
        f.writelines(head)
        for m, s in sorted(got.items()):
            f.write(f'{m}\t{s}\tno reason given\n')
    print(f'wrote {len(got)} rows')


def selftest(tree, acc):
    sc = tempfile.mkdtemp()
    try:
        t = os.path.join(sc, 'pkg')
        os.makedirs(os.path.join(t, 'PricedGrammars'))
        full = '/-!\n## Main results\n## Modeling decisions\n## Scope\n-/\n'
        open(os.path.join(t, 'PricedGrammars', 'A.lean'), 'w').write(full)
        open(os.path.join(t, 'PricedGrammars', 'B.lean'), 'w').write('/-!\n## Main results\n-/\n')
        open(os.path.join(t, 'PricedGrammars.lean'), 'w').write(
            'public import PricedGrammars.A\npublic import PricedGrammars.B\n')
        a = os.path.join(sc, 'acc.tsv')
        ok = 0
        open(a, 'w').write('PricedGrammars.B\tmodeling-decisions,scope\tx\n')
        ok += verdict(t, a, True)                       # exact -> GREEN
        open(a, 'w').write('')
        ok += not verdict(t, a, True)                   # unlisted gap -> RED
        open(a, 'w').write('PricedGrammars.B\tmodeling-decisions,scope\tx\n'
                           'PricedGrammars.A\tscope\tx\n')
        ok += not verdict(t, a, True)                   # stale row -> RED
        open(a, 'w').write('PricedGrammars.B\tscope\tx\n')
        ok += not verdict(t, a, True)                   # wrong set -> RED
        print(f'selftest: {ok}/4 cases behave')
        return ok == 4
    finally:
        shutil.rmtree(sc)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    HERE = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument('--tree', default=os.environ.get('PG_DIR') or os.path.dirname(HERE))
    ap.add_argument('--accepted', default=os.path.join(HERE, 'accepted', 'headers.tsv'))
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--selftest', action='store_true')
    a = ap.parse_args()
    if a.selftest:
        ok = selftest(a.tree, a.accepted)
        print(f"STATUS: {'OK' if ok else 'FAIL'} headers self-test")
        sys.exit(0 if ok else 1)
    if a.write:
        write(a.tree, a.accepted); sys.exit(0)
    ok = verdict(a.tree, a.accepted)
    print(f"STATUS: {'OK' if ok else 'FAIL'} headers")
    sys.exit(0 if ok else 1)
