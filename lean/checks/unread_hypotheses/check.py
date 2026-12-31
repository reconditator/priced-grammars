#!/usr/bin/env python3
"""check.py [--tree PKG] [--roots Book|PricedGrammars|both] [--accepted TSV] [--report FILE] [--findings FILE] [--work DIR]
         [--judged TSV] [--public FILE]: the hypotheses no proof reads.

Runs reader.lean (beside this file; it says what is read and what is left out) on a BUILT package, first on the faults planted in it, then on the
theorems of the Book and of the library, and holds the findings against accepted/unread_hypotheses.tsv.
The sources are those this folder stands in, or --tree; everything is written under --work (default .lake/checks/unread_hypotheses: findings.tsv, report.txt).

THE ACCEPTED LIST CANNOT ACCEPT BY ITSELF (nothing declares itself right). A row has seven fields: kind, full name of the theorem, hypothesis as Lean prints it,
key, rule, what the rule names, sentence. It counts only when all of this holds; anything else is RED:
  the finding is there          a row whose finding is gone is STALE
  the key is the theorem's      the key is a hash of the statement's type, so any change of the statement reopens it (REOPENED)
  the sentence is in the docstring of the theorem, letter for letter (line breaks apart): the reader of the theorem is told, or nothing is accepted (NOT TOLD)
  the rule holds                (RULE; NO RULE where the row names none of the five)
  the sentence has been read    asked only with --judged TSV, a record of who read which sentence (theorem, sentence, reader): a sentence that nobody but
                                its writer has read is NO JUDGE. Without the option the question is not asked, and the report says so
THE RULES, in the field `rule`; the reader checks the first four against the statement at every run (checkRule in reader.lean):
  witness T   a counterexample repeats a clause of the criterion T that it speaks of. Checked in full: the clause is found in T's statement, its variables filled in
  implied L   the hypothesis follows from the others, so the theorem loses nothing. Checked in full: the lemma L proves it from them, the hypothesis itself taken away
  defined D   without it the expression D has no value of its own. Checked: D stands below the hypothesis, at a variable the hypothesis speaks of. The rest is judged
  object P    it says what kind of object a variable is (P the predicate, or `range` for a number kept in its range). Checked: that shape. That it belongs there is judged
  sentence -  none of these: the sentence alone carries it
The other way round, a docstring that says it with nothing found behind it is a finding (`told`).
Every run prints the number of accepted theorems and their names. The classes that the reader leaves out by shape are said in reader.lean; none is listed here.

--public FILE writes the list for a reader: by rule, one line for a theorem and its twin in the Book.
--findings reads an existing findings file in place of running Lean. The report has every finding; the last line printed is STATUS: OK | FAIL.
"""
import argparse, collections, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
CH = ['I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'IX']
a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
a.add_argument('--tree', default=os.environ.get('PG_DIR') or os.path.dirname(os.path.dirname(HERE))); a.add_argument('--roots', default='both', choices=['Book', 'PricedGrammars', 'both'])
a.add_argument('--accepted', default=os.path.join(HERE, '..', 'accepted', 'unread_hypotheses.tsv')); a.add_argument('--judged'); a.add_argument('--public'); a.add_argument('--report'); a.add_argument('--findings'); a.add_argument('--work')
a = a.parse_args()
if not a.work and not a.findings: a.work = os.path.join(os.environ.get('CHECK_WORK') or os.path.join(a.tree, '..', '.lake', 'checks'), 'unread_hypotheses')
if a.work and not a.report: a.report = os.path.join(a.work, 'report.txt')
def lean_options(tree):
    '''The [leanOptions] of the lakefile as -D flags, the linters left out.'''
    out, on = [], False
    for l in open(os.path.join(tree, '..', 'lakefile.toml'), encoding='utf-8'):
        l = l.split('#')[0].strip()
        if l.startswith('['): on = l == '[leanOptions]'
        elif on and '=' in l and 'linter' not in l: out.append('-D' + ''.join(l.split()).replace('"', ''))
    return out
RULES = ('witness', 'implied', 'defined', 'object', 'sentence')
def end(ok, s): print(f"STATUS: {'OK' if ok else 'FAIL'} {s}"); sys.exit(0 if ok else 1)
A = {}
if os.path.exists(a.accepted):
    for i, l in enumerate(open(a.accepted, encoding='utf-8'), 1):
        if not l.strip() or l.startswith('#'): continue
        c = l.rstrip('\n').split('\t')
        if len(c) != 7: end(False, f'unread_hypotheses: row {i} of the accepted list has {len(c)} fields, not 7')
        A[tuple(c[:3])] = c[3:]
sq = lambda s: ' '.join(s.split())
judged = None
if a.judged: judged = {(c[0], sq(c[1])) for c in (l.rstrip('\n').split('\t') for l in open(a.judged, encoding='utf-8') if l.strip() and not l.startswith('#')) if len(c) == 3 and c[2].strip() and 'open' not in c[2].lower()}
if a.findings: rows = open(a.findings, encoding='utf-8').read().split('\n'); note = ['(findings read from a file)']
else:
    os.makedirs(a.work, exist_ok=True); a.tree = os.path.abspath(a.tree); a.work = os.path.abspath(a.work)
    imp = ['import Lean'] + ['import PricedGrammars'] + ([f'import Book.Chapter{c}' for c in CH] if a.roots != 'PricedGrammars' else [])
    src = os.path.join(a.work, 'unread_run.lean'); out = os.path.join(a.work, 'findings.tsv')
    t = open(os.path.join(HERE, 'reader.lean'), encoding='utf-8').read(); assert t.count('@@IMPORTS@@') == 1
    lem = open(os.path.join(HERE, 'implied.lean'), encoding='utf-8').read()
    open(src, 'w', encoding='utf-8').write(t.replace('@@IMPORTS@@', '\n'.join(imp) + '\n\n' + lem))
    ru = os.path.join(a.work, 'rules.tsv'); open(ru, 'w', encoding='utf-8').write(''.join('\t'.join([*k, v[1], v[2]]) + '\n' for k, v in A.items()))
    cmd = ['lake', '-d', '..', 'env', 'lean'] + lean_options(a.tree) + [src]
    p = subprocess.run(cmd, cwd=a.tree, env=dict(os.environ, UNREAD_OUT=out, UNREAD_RULES=ru, UNREAD_ROOTS={'both': 'Book,PricedGrammars'}.get(a.roots, a.roots)), capture_output=True, text=True)
    note = [l for l in (p.stdout + p.stderr).split('\n') if 'SELFTEST' in l or l.startswith('READ')]
    if p.returncode or not any(l.startswith('SELFTEST ok') for l in note) or not any(l.startswith('READ') for l in note):
        print((p.stdout + p.stderr)[:1500]); end(False, 'unread_hypotheses: the reader did not run, or missed a fault planted in it')
    rows = open(out, encoding='utf-8').read().split('\n')
F = collections.Counter(); mod = {}; key = {}; doc = {}; told = {}; twin = {}
for i, l in enumerate(rows, 1):
    if not l.strip(): continue
    c = l.split('\t')
    if len(c) != 9: end(False, f'unread_hypotheses: finding {i} has {len(c)} fields, not 9')
    F[(c[0], c[1], c[3])] += 1; mod[c[1]] = c[2]; key[c[1]] = c[4]; doc[c[1]] = sq(c[5]); twin[c[1]] = c[8].split()
    # the same hypothesis twice in one statement: the rule has to hold at both
    told[(c[0], c[1], c[3])] = c[7] if c[7].startswith('no') else told.get((c[0], c[1], c[3])) or c[7]
red = []; ok = set()
for k, (ky, rule, what, s) in sorted(A.items()):
    if a.roots != 'both' and ('.Book.' in k[1]) != (a.roots == 'Book'): continue
    r = 'STALE' if k not in F else 'REOPENED' if ky != key[k[1]] else 'NOT TOLD' if not s.strip() or sq(s) not in doc[k[1]] else 'NO RULE' if rule not in RULES \
        else f'RULE {rule} {what}: {told[k][3:] or "not checked in this run"}' if rule != 'sentence' and not told[k].startswith('ok') else 'NO JUDGE' if judged is not None and (k[1], sq(s)) not in judged else ''
    if r: red.append((r, *k))
    else: ok.add(k)
new = [('UNREAD', *k) for k in sorted(F) if k not in A]; names = sorted({k[1] for k in ok})
by = collections.Counter(A[k][1] for k in ok)
note += ['accepted by rule: ' + ', '.join(f'{r} {by[r]}' for r in RULES)] + ([] if judged is not None else ['(who read the sentences is not asked: no --judged)'])
if a.public:
    short = lambda n: n.replace('PricedGrammars.', '')
    P = ['# Hypotheses that no proof reads', '', 'A theorem may ask for something its proof never uses. A tool looks for every such hypothesis of the library and of the Book.',
         'Most have been taken out. Those below stay, each for a reason that also stands in the docstring of its theorem.', 'The tool checks the first two reasons itself. The third and the fourth it checks in part; there, and in the last, a reader other than the writer judged the sentence.',
         'It does not see a hypothesis hidden behind a definition, nor one that a proof takes apart and packs again.', 'A change of a statement or of a sentence reopens its line. The key it goes by can also move when only the way Lean finds an instance has changed.']
    T = {'witness': ('A counterexample repeats the clause it speaks of', 'It shows that a criterion fails without one of its hypotheses. The others are listed in the words of the criterion, so that the two can be compared.'),
         'implied': ('The hypothesis follows from the others', 'The theorem would say the same without it. The lemma that proves it is named.'),
         'defined': ('The expression has no value otherwise', 'Outside the condition the definition divides by zero, takes the logarithm of zero, or returns a default. The definition is named.'),
         'object': ('It says what the object is', 'A charge is positive, a share vector sums to one, a parameter keeps to its range. The statement is about such objects.'),
         'sentence': ('For a reason of its own', 'The sentence says it.')}
    for r in RULES:
        g = collections.OrderedDict()
        for k in sorted(ok):
            if A[k][1] == r: g.setdefault(k[1], []).append(k)
        used = {n: next((m for m in twin[n] if m in g and '.Book.' not in m), None) for n in g if '.Book.' in n}
        P += ['', f'## {T[r][0]}', '', T[r][1], '']
        for n, ks in g.items():
            if n in used.values(): continue
            sent = A[ks[0]][3].split('read it: ', 1)[-1]; w = sorted({A[k][2] for k in ks} - {'-', 'range'})
            P.append(f"- `{short(used.get(n) or n)}`" + (f" and, in the Book, `{short(n)}`" if used.get(n) else '') + ': ' + ', '.join(f'`{short(k[2])}`' for k in ks if k[2] != 'the docstring says so') + (' (' + ', '.join(f'`{short(x)}`' for x in w) + ')' if w and r != 'object' else '') + f'. Kept: {sent}')
    open(a.public, 'w', encoding='utf-8').write('\n'.join(P) + '\n')
L = note + [f'findings {len(F)}, accepted {len(ok)} in {len(names)} theorems, not accepted {len(new)}, rows of the list that do not hold {len(red)}', '']
L += [f'{r}\t{k}\t{n}\t{mod.get(n, "")}\t{h}' for r, k, n, h in red + new]
L += ['', f'ACCEPTED, {len(names)} theorems, each with its sentence in its docstring:'] + ['  ' + n for n in names]
if a.report: os.makedirs(os.path.dirname(os.path.abspath(a.report)), exist_ok=True); open(a.report, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('\n'.join(L[:len(note) + 2] + (L[len(note) + 2:][:40] if not a.report else []) + ([] if not a.report and len(red + new) < 38 - len(names) else L[-len(names) - 1:])))
n = sum(k[1] == 'failed' for k in new)
end(not new and not red, f'unread_hypotheses: {len(F)} findings, {len(names)} theorems accepted, {len(new)} not accepted ({n} theorems not read), {len(red)} rows that do not hold' + (f', {a.report}' if a.report else ''))
