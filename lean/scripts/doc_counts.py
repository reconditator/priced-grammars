#!/usr/bin/env python3
"""The counts printed in README.md, CHANGELOG.md and docs/ARCHITECTURE.md, computed from the package.

Totals (modules, declarations, statements of the book), the modules of each folder, and the whole
section "The import picture" of docs/ARCHITECTURE.md. The modules of a folder are those its hub
imports; the hubs, the roll-up and the axiom record are not counted. Declarations are the lines of
corpus/tree_index.txt, statements the `#print axioms` lines of Book/Audit.lean.

    python3 scripts/doc_counts.py            rewrite the pages
    python3 scripts/doc_counts.py --check    change nothing; exit 1 when a printed count differs, when a
                                             count is not found where it is expected, when a file of a folder
                                             is not imported by the folder's hub, when a file or a folder lies
                                             beside the thirteen, or when a module is not named in the
                                             docstring of its hub (Classical and Witness, whose hubs list a
                                             selection, excepted)

Run from the package root, or with PG_DIR set to it.
"""
import collections
import difflib
import glob
import os
import re
import sys
import textwrap

ORDER = ['Classical', 'Skeleton', 'ChargedOperator', 'Charge', 'Pricing', 'DerivationLaw', 'Solver',
         'Diversity', 'Sweep', 'Estimation', 'StructureChange', 'Countable', 'Witness']
SHORT = dict(zip(ORDER, ['CL', 'SK', 'HO', 'CH', 'PR', 'DL', 'SO', 'DI', 'SW', 'ES', 'SC', 'CO', 'WI']))
RANK = {d: i for i, d in enumerate(ORDER)}
SELECTIVE = ('Classical', 'Witness')
PAGES = ['README.md', 'CHANGELOG.md', 'docs/ARCHITECTURE.md']


def read(path):
    with open(path, encoding='utf-8') as f:
        return f.read()


def measure(tree):
    """Everything the pages print, read from the package at `tree`."""
    m = {'mods': {}, 'edges': collections.Counter(), 'up': collections.Counter(),
         'upmod': collections.Counter(), 'skel': set(), 'total': 0, 'strays': []}
    for d in ORDER:
        root = os.path.join(tree, 'PricedGrammars', d)
        hub = re.findall(rf'^public import (PricedGrammars\.{d}\..+?)\s*$', read(root + '.lean'), re.M)
        m['mods'][d] = sorted(os.path.join(tree, *x.split('.')) + '.lean' for x in hub)
        files = {f for f in glob.glob(f'{root}/**/*.lean', recursive=True) if os.path.getsize(f)}
        m['strays'] += [f'{os.path.relpath(f, tree)}: not imported by the hub of its folder'
                        for f in sorted(files - set(m['mods'][d]))]
        for f in m['mods'][d]:
            name = os.path.relpath(f, os.path.join(tree, 'PricedGrammars'))[:-5]
            for t in re.findall(r'^(?:public |meta |private )*import (?:all )?PricedGrammars\.(\w+)\.',
                                read(f), re.M):
                m['total'] += 1
                if t == d:
                    continue
                m['edges'][d, t] += 1
                if RANK[t] > RANK[d]:
                    m['up'][d, t] += 1
                    m['upmod'][name] += 1
                    if d == 'Skeleton':
                        m['skel'].add(name)
    # what lies directly under PricedGrammars/ is a hub, the axiom record or a folder of ORDER
    top = os.path.join(tree, 'PricedGrammars')
    m['strays'] += [f'PricedGrammars/{f}: no hub of a folder of the library' for f in sorted(os.listdir(top))
                    if f != 'Audit.lean' and re.sub(r'\.lean$', '', f) not in ORDER]
    m['nmod'] = sum(map(len, m['mods'].values()))
    m['ndecl'] = sum(1 for l in read(os.path.join(tree, 'corpus/tree_index.txt')).splitlines()
                     if l and not l.startswith('#'))
    m['nbook'] = len(re.findall(r'^#print axioms', read(os.path.join(tree, 'Book/Audit.lean')), re.M))
    return m


def para(s):
    return textwrap.fill(s, 112, break_long_words=False, break_on_hyphens=False)


def import_picture(m):
    edges, up, skel = m['edges'], m['up'], m['skel']
    nup, total, nskel = sum(up.values()), m['total'], len(m['mods']['Skeleton'])
    graph = sorted(((a, b, n) for (a, b), n in edges.items()
                    if RANK[b] < RANK[a] and b != 'Classical' and a != 'Witness' and n >= 5),
                   key=lambda x: (RANK[x[0]], RANK[x[1]]))
    nodes = [d for d in ORDER if any(d in (a, b) for a, b, _ in graph)]
    rows = sorted(up.items(), key=lambda x: (-x[1], RANK[x[0][0]], RANK[x[0][1]]))
    none_up = [d for d in ORDER[1:] if not any(a == d for a, _ in up)]
    top = ', '.join(f'`{f}` ({n})' for f, n in sorted(m['upmod'].items(), key=lambda x: (-x[1], x[0]))[:5])
    skout = ', '.join(f'{n} into `{b}/`' for (a, b), n in rows if a == 'Skeleton')
    out = ['## The import picture', '',
           para('The order above is a reading order, not a strict layering. Counting the `import` lines of every '
                f'module under `PricedGrammars/` (hubs excluded) gives **{total} internal import edges**. Calling '
                'an edge *upward* when a module imports a module of a later folder in the order (with `Classical/` '
                f'read first), **{nup} edges ({100 * nup / total:.1f}%) point upward**; the rest point to the same '
                'folder or an earlier one.'), '',
           para('The graph below draws the downward (non-upward) edges between the grammar folders that carry at '
                'least five imports, with the count on each arrow. Two families of edges are left out to keep it '
                'legible: every folder imports `Classical/`, and `Witness/` imports every other folder.'), '',
           '```mermaid', 'graph BT']
    out += [f'  {SHORT[d]}[{d}]' for d in nodes]
    out += [f'  {SHORT[a]} -->|{n}| {SHORT[b]}' for a, b, n in graph]
    out += ['```', '', 'The upward edges concentrate in a few folder pairs:', '',
            '| importing folder → imported (later) folder | upward edges |', '|---|---:|']
    out += [f'| `{a}` → `{b}` | {n} |' for (a, b), n in rows if n >= 6]
    out += ['', para(f'The modules with the most upward imports are {top}. '
                     + (f"The folders with no upward edges are {', '.join(f'`{d}/`' for d in none_up)}; "
                        if none_up else '')
                     + '`Classical/` imports nothing outside itself (the `fence` check enforces this). Of the '
                     f'{nskel} modules of `Skeleton/`, {len(skel)} import a later folder ({skout}).'), '',
            para('The names `Census` and `Moments` each stand for a module in one folder and for a folder in another: '
                 '`DerivationLaw/BranchingProcess/Census` is the offspring law of the branching process, while '
                 '`DerivationLaw/Census/` counts derivations by size; `ChargedOperator/Moments` owns the '
                 'production charge, the mean matrix and the Neumann mean and covariance systems, while '
                 '`DerivationLaw/Moments/` measures moments of accumulated statistics under the derivation law.'),
            '', '']
    return '\n'.join(out)


def rewrite(page, text, m, problems):
    """The text of `page` with every count replaced by the measured one."""
    def sub(pattern, new):
        nonlocal text
        text, n = re.subn(pattern, new, text)
        if n != 1:
            problems.append(f'{page}: expected one match of /{pattern}/, found {n}')
    mods, decl, book = f"{m['nmod']:,}", f"{m['ndecl']:,}", f"{m['nbook']:,}"
    if page == 'README.md':
        sub(r'[\d,]+ modules and [\d,]+ declarations', f'{mods} modules and {decl} declarations')
        sub(r'stated as [\d,]+ Lean theorems', f'stated as {book} Lean theorems')
    elif page == 'CHANGELOG.md':
        sub(r'[\d,]+ modules, [\d,]+ declarations', f'{mods} modules, {decl} declarations')
        sub(r'results as [\d,]+ Lean theorems', f'results as {book} Lean theorems')
    else:
        for d in ORDER:
            sub(rf'(\*\*\d+\. `{d}/`[^*]*\*\* \()\d+( modules\))', rf"\g<1>{len(m['mods'][d])}\g<2>")
        sub(r'\d+ of its \d+ modules import a later folder',
            f"{len(m['skel'])} of its {len(m['mods']['Skeleton'])} modules import a later folder")
        a, b = text.find('## The import picture'), text.find('## Shared engines')
        if 0 <= a < b:
            text = text[:a] + import_picture(m) + text[b:]
        else:
            problems.append(f'{page}: the section "The import picture" is not where it is expected')
    return text


def unlisted(pages, m):
    """Modules their folder's hub does not name."""
    out = []
    for d in ORDER:
        if d in SELECTIVE:
            continue
        hub = read(os.path.join(pages, f'PricedGrammars/{d}.lean'))
        doc = hub[hub.index('/-!'):]
        out += [os.path.basename(f)[:-5] for f in m['mods'][d]
                if not re.search(rf"\b{re.escape(os.path.basename(f)[:-5])}\b", doc)]
    return out


def main():
    check = sys.argv[1:] == ['--check']
    if sys.argv[1:] and not check:
        sys.exit(__doc__)
    root = os.environ.get('PG_DIR') or '.'
    m, problems, drift = measure(root), [], False
    for page in PAGES:
        path = os.path.join(root, page)
        old = read(path)
        new = rewrite(page, old, m, problems)
        if old != new and check:
            drift = True
            sys.stdout.writelines(difflib.unified_diff(
                old.splitlines(True), new.splitlines(True), f'{page} (committed)', f'{page} (computed)', n=0))
        elif old != new:
            with open(path, 'w', encoding='utf-8') as f:
                f.write(new)
    problems += m['strays']
    problems += [f'{x}: not named in the hub of its folder' for x in unlisted(root, m)]
    for p in problems:
        print(p)
    if problems or drift:
        sys.exit(1)
    print(f"doc counts: {m['nmod']:,} modules, {m['ndecl']:,} declarations, {m['nbook']:,} statements, "
          f"{m['total']:,} import edges; the pages agree")


if __name__ == '__main__':
    main()
