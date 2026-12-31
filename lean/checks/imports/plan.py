#!/usr/bin/env python3
"""plan.py -- compute (and write) the import lines of every module of a package from the uses needs.lean dumped.

usage: plan.py PKG NEEDS.tsv [--write] [--before NEEDS0.tsv] [--extras EXTRAS.tsv] [--out DIR] [--minimal]
   default        : report only (hubs, `module -- shake: keep-all`, and roll-ups that import only their own folder are skipped); the plan goes to DIR/PLAN.tsv, the differences to DIR/DIFF.tsv
   --write        : rewrite the import blocks
   --extras FILE  : module <TAB> kind (pub|priv) <TAB> import <TAB> reason : imports that no recorded use shows but a build needs
Exit 0 when nothing differs, 1 when something does.

The rule is that of `lake shake --keep-implied --keep-prefix` (Lake/CLI/Shake.lean of the pinned toolchain), with four
differences, each stricter or narrower: an import that is implied AND not used by the module goes; an implied public
import used only by proofs becomes plain; the extension modules shake preserves everywhere (norm_num, positivity, aesop
rule sets: "reverse uses") are not added; a use of a toolchain module (Init, Std, Lean) gets no line of its own.
"""
import collections, os, re, sys
A = sys.argv[1:]
def opt(n, d=None):
    if n in A:
        i = A.index(n); v = A[i + 1]; del A[i:i + 2]; return v
    return d
before = opt('--before'); extras_f = opt('--extras'); out = opt('--out', '.')
write = '--write' in A; minimal = '--minimal' in A
A = [a for a in A if not a.startswith('--')]
PKG, NEEDS = A[0], A[1]
K = {'pub': 0, 'priv': 1, 'mpub': 2, 'mpriv': 3}
TOOLCHAIN = re.compile(r'(Init|Std|Lean|Lake)(\.|$)')
names, own, imps, idx = [], [], [], {}
needs = {}; spaces = collections.defaultdict(int); ind = collections.defaultdict(list); srcu = collections.defaultdict(list)
for l in open(NEEDS, encoding='utf-8'):
    p = l.rstrip('\n').split('\t')
    if p[0] == 'M':
        idx[p[1]] = len(names); names.append(p[1]); own.append(p[2] == '1')
        imps.append([(x.split(':', 1)[0], x.split(':', 1)[1]) for x in p[4:]])
    elif p[0] == 'N':
        needs.setdefault(p[1], [0, 0, 0, 0])[K[p[2]]] |= 1 << idx[p[3]]
    elif p[0] == 'S':
        for q in p[2:]: spaces[q] |= 1 << idx[p[1]]
    elif p[0] == 'R':
        if p[3] in idx: srcu[p[1]].append((K[p[2]], idx[p[3]], p[4]))
    elif p[0] == 'I': ind[p[1]].append((K[p[2]], idx[p[3]]))
E0 = (0, 0, 0, 0)
def add(t, pub, meta, all_, j, tj):
    a, b, c, d = t; bit = 1 << j
    if pub and not meta: a |= bit | tj[0]
    if not pub and not meta:
        b |= bit | tj[0]
        if all_: b |= tj[0] | tj[1]
    if pub:
        c |= tj[2]
        if meta: c |= bit | tj[0] | tj[2]
    if not pub:
        if meta: d |= bit | tj[0] | tj[2]
        if all_: d |= tj[2] | tj[3]
        else: d |= tj[2]
    return (a, b, c, d)
def close(i, T, L):
    t = E0
    for f, m in L: t = add(t, 'p' in f, 'm' in f, 'a' in f, idx[m], T[idx[m]])
    return t
orig = []
for i in range(len(names)): orig.append(close(i, orig, imps[i]))
ROOT = idx.get('PricedGrammars', len(names));   # not there when single modules are read
LIB = sum(1 << i for i, x in enumerate(names) if x.startswith('PricedGrammars.'))
def bits(x):   # descending
    while x:
        j = x.bit_length() - 1; yield j; x ^= 1 << j
orig0 = orig                                          # what each module saw before the wave (for `open`)
if before:
    nb, ib = [], []
    for l in open(before, encoding='utf-8'):
        if l[0] != 'M': break
        p = l.rstrip('\n').split('\t'); nb.append(p[1]); ib.append([(x.split(':', 1)[0], x.split(':', 1)[1]) for x in p[4:]])
    ixb = {n: k for k, n in enumerate(nb)}; o = []; sv = idx; idx = ixb
    for k in range(len(nb)): o.append(close(k, o, ib[k]))
    idx = sv; orig0 = []
    for n in names:
        if n not in ixb: orig0.append(orig[idx[n]]); continue
        orig0.append(tuple(sum(1 << idx[nb[j]] for j in bits(x) if nb[j] in idx) if own[idx[n]] else 0 for x in o[ixb[n]]))
# An instance provider the search finds only where it happens to be visible, and that no source file names: a use of it is the effect
# of the import, not a reason for it.  Dropped everywhere; an EXTRAS line puts it back where a file does not compile without it.
INCIDENTAL = [l.split('\t')[0] for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'incidental.tsv'), encoding='utf-8') if l.strip()]
toolmask = sum(1 << idx[x] for x in INCIDENTAL if x in idx) | sum(1 << i for i, n in enumerate(names) if TOOLCHAIN.match(n))
def bits_up(x):
    while x:
        b = x & -x; yield b.bit_length() - 1; x ^= b
FL = ('p', '', 'pm', 'm')
def trans1(k, j, tj): return add(E0, k in (0, 2), k in (2, 3), False, j, tj)
extras = collections.defaultdict(list)
if extras_f and os.path.exists(extras_f):
    for l in open(extras_f, encoding='utf-8'):
        p = l.rstrip('\n').split('\t')
        if len(p) >= 4 and p[2] in idx: extras[p[0]].append((K[p[1]], idx[p[2]], p[3]))
def opened(src):
    """the namespaces a file opens, each as the list of full names it may stand for, less those the file declares"""
    code = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
    pre = {''}; mine = set(); res = []
    for x in re.finditer(r'^[ \t]*(?:(namespace)[ \t]+(\S+)|open[ \t]+((?:[^\n]*)(?:\n[ \t]+[A-Z_][^\n:=]*$)*))', code, re.M):
        if x.group(1):
            new = {(a + '.' if a else '') + x.group(2) for a in pre}
            for q in new:
                c = q.split('.'); pre |= {'.'.join(c[:k]) for k in range(1, len(c) + 1)}
            mine |= {q for q in pre if q}; continue
        words = re.split(r'\(|\bin\b|\bhiding\b|\brenaming\b', x.group(3))[0].split()
        for w in words:
            if w == 'scoped': continue
            if w.startswith('_root_.'): c = {w[7:]}
            else: c = {(a + '.' if a else '') + w for a in pre}
            if not c & mine: res.append((w, c))
            pre |= {q for q in c if q in spaces}
    return res
SRCKEEP = {'variable': '-- shake: keep (variable)', 'example': '-- shake: keep (example)',
           'command': '-- shake: keep (command)', 'decl': '-- shake: keep (proof)'}
OPENKEEP = '-- shake: keep (open)'
IMP = re.compile(r'^(public +)?(meta +)?import +(all +)?(\S+)[ \t]*(--.*)?$')
def path(m): return os.path.join(PKG, m.replace('.', '/') + '.lean')
T = list(orig); plan = {}; diff = []; tally = collections.Counter(); through = []; opens = []
for i, m in enumerate(names):
    if not own[i]:
        T[i] = close(i, T, imps[i]); continue
    src = open(path(m), encoding='utf-8').read(); S = src.split('\n')
    a = next(k for k, s in enumerate(S) if s == 'module' or s.startswith('module '))
    k = a + 1; blk = []; e = a
    while k < len(S):
        x = IMP.match(S[k])
        if x: blk.append((x, S[k])); e = k
        elif S[k].strip(): break
        k += 1
    old = [s for _, s in blk]
    if 'shake: keep-all' in S[a] or (blk and all(x.group(4).startswith(m + '.') for x, _ in blk)):   # hub or roll-up
        T[i] = close(i, T, imps[i]); tally['hub or roll-up, not touched'] += 1; continue
    n = list(needs.get(m, [0, 0, 0, 0]))
    for kd, j in ind[m]:
        if orig[i][kd] >> j & 1: n[kd] |= 1 << j
    n = [x & ~toolmask for x in n]
    if not m.startswith('PricedGrammars') and orig[i][0] >> ROOT & 1:     # Book: the root hands every library module on
        for kd in range(2):
            if n[kd] & LIB: n[kd] = n[kd] & ~LIB | 1 << ROOT
    full = list(n); keep = {}
    cur = []
    for x, s in blk:
        kd = (0 if x.group(1) else 1) + (2 if x.group(2) else 0); cur.append((kd, idx[x.group(4)], x, s))
        c = x.group(5) or ''
        if any(q in c for q in (OPENKEEP, *SRCKEEP.values())): cur.pop(); continue           # worked out again below
        if extras_f and c.strip() == '-- shake: keep' and (kd, idx[x.group(4)]) not in {z[:2] for z in extras.get(m, [])}:
            cur.pop(); continue                             # no room for its reason, and none on record: worked out again
        if 'shake: keep' in c: keep[(kd, idx[x.group(4)])] = c; n[kd] |= 1 << idx[x.group(4)]
    for kd, j, why in extras.get(m, []):
        if (kd, j) not in keep: keep[(kd, j)] = '-- shake: keep (' + why + ')'
        n[kd] |= 1 << j
    for kd, j, who in sorted(srcu.get(m, []), key=lambda z: ('variable', 'example', 'command').index(z[2]) if z[2] in SRCKEEP else 3):
        if TOOLCHAIN.match(names[j]) or n[0] >> j & 1 or n[kd] >> j & 1: continue
        n[kd] |= 1 << j; keep[(kd, j)] = SRCKEEP.get(who, SRCKEEP['decl']); tally['used in the source only: ' + (who if who in SRCKEEP else 'decl')] += 1
    dep = list(n)
    # transitive reduction
    for j in bits_up(dep[0] | dep[1] | dep[2] | dep[3]):
        for kd in range(4):
            if dep[kd] >> j & 1:
                t = trans1(kd, j, T[j]); me = 1 << j
                for q in range(4): dep[q] &= ~(t[q] & ~me)
    new = {}; t = E0
    have = {(kd, j) for kd, j, _, _ in cur}
    for kd, j, x, s in cur:
        nested = names[j].startswith(m + '.')
        if dep[kd] >> j & 1 or nested or x.group(3):
            new[(kd, j)] = 1; t = add(t, kd in (0, 2), kd > 1, bool(x.group(3)), j, T[j]); dep[kd] |= 1 << j
            if nested and not full[kd] >> j & 1: tally['folder-nested kept without a use'] += 1
    def cover(t0, items):
        t = t0; got = {}
        for j in bits(items[0] | items[1] | items[2] | items[3]):
            for kd in range(4):
                if items[kd] >> j & 1 and not t[kd] >> j & 1 and not t[kd & 2] >> j & 1:
                    jj = j
                    parts = names[j].split('.')       # --keep-prefix: a parent module that gives it publicly
                    for q in range(1, len(parts)):
                        P = idx.get('.'.join(parts[:q]))
                        if P is None or P == i: continue
                        if not (orig[i][kd] >> P & 1 or orig[i][kd | 2] >> P & 1): continue
                        if trans1(0, P, T[P])[0] >> j & 1: jj = P; break
                    got[(kd, jj)] = 1; t = add(t, kd in (0, 2), kd > 1, False, jj, T[jj])
        return t, got
    t1, got = cover(t, dep)
    if any(kj not in have for kj in got):             # a prefix may have made another line superfluous
        t2 = t; g2 = {}
        for kd, j in sorted(got, key=lambda z: -z[1]):
            if not (t2[kd] >> j & 1 or t2[kd & 2] >> j & 1):
                g2[(kd, j)] = 1; t2 = add(t2, kd in (0, 2), kd > 1, False, j, T[j])
        t1, got = t2, g2
    new.update(got)
    if not minimal:                                   # lines the module uses though another line implies them
        for kd, j, x, s in cur:
            if (kd, j) in new or kd > 1: continue
            if kd == 0 and full[0] >> j & 1: new[(0, j)] = 2; tally['implied line kept, used (public)'] += 1
            elif full[1] >> j & 1 and not t1[0] >> j & 1 and (1, j) not in new:
                new[(1, j)] = 2; tally['implied line kept, used (plain)'] += 1
    for kd, j in list(new):                           # a plain line beside a public path to the same module goes
        if kd == 1:
            r = E0
            for kk, q in new:
                if kk == 0: r = add(r, True, False, False, q, T[q])
            if r[0] >> j & 1 and (1, j) not in keep: del new[(kd, j)]; tally['plain line beside a public path, gone'] += 1
    r = E0
    for kd, j in new: r = add(r, kd in (0, 2), kd > 1, False, j, T[j])
    for w, c in opened(src):                          # an `open` must find its namespace, used or not
        prov = 0
        for q in c: prov |= spaces.get(q, 0)
        if not prov or prov & (r[0] | r[1]): continue
        was = [j for j in bits_up(prov & (orig0[i][0] | orig0[i][1]))]
        if not was: continue
        j = next((j for j in was if not re.search(r'Tactic|Util', names[j])), was[0])
        new[(1, j)] = 3; keep[(1, j)] = OPENKEEP; full[1] &= ~(1 << j); r = add(r, False, False, False, j, T[j])
        opens.append((m, w, names[j])); tally['import for an `open` only'] += 1
    lines = []
    for kd, j in sorted(new, key=lambda z: (z[0] & 1, z[0] >> 1, names[z[1]])):
        s = ('public ' if kd in (0, 2) else '') + ('meta ' if kd > 1 else '') + 'import ' + names[j]
        if (kd, j) in keep and not full[kd] >> j & 1 and not (kd == 1 and full[0] >> j & 1): t_ = s + ' ' + keep[(kd, j)]; through.append((m, t_)); s = t_ if len(t_) <= 100 else s + ' -- shake: keep'   # no room for the reason
        lines.append(s)
    tt = E0
    for kd, j in new: tt = add(tt, kd in (0, 2), kd > 1, False, j, T[j])
    T[i] = tt
    for kd in range(2):                               # nothing used is out of reach
        miss = n[kd] & ~tt[0] & ~(tt[1] if kd else 0)
        for j in bits(miss): tally['USE NOT COVERED'] += 1; print('NOT COVERED', m, names[j])
    plan[m] = lines
    tally['modules'] += 1; tally['lines before'] += len(old); tally['lines after'] += len(lines)
    tally['public after'] += sum(s.startswith('public') for s in lines)
    if lines != old:
        tally['modules changed'] += 1
        so, sn = set(old), set(lines)
        if so == sn: tally['order only'] += 1
        for s in old:
            if s not in sn: diff.append((m, '-', s))
        for s in lines:
            if s not in so: diff.append((m, '+', s))
        if so == sn: diff.append((m, '~', 'order'))
        if write:
            body = S[:a + 1] + [''] + lines + [''] if lines else S[:a + 1] + ['']
            r = e + 1
            while r < len(S) and not S[r].strip(): r += 1
            open(path(m), 'w', encoding='utf-8').write('\n'.join(body + S[r:]))
os.makedirs(out, exist_ok=True)
open(out + '/PLAN.tsv', 'w', encoding='utf-8').write(''.join('%s\t%s\n' % (m, s) for m, L in plan.items() for s in L))
open(out + '/DIFF.tsv', 'w', encoding='utf-8').write(''.join('\t'.join(d) + '\n' for d in diff))
open(out + '/KEPT_LINES.tsv', 'w', encoding='utf-8').write(''.join('\t'.join(d) + '\n' for d in through))
open(out + '/OPENS.tsv', 'w', encoding='utf-8').write(''.join('\t'.join(d) + '\n' for d in opens))
print(dict(tally)); print('added', sum(d[1] == '+' for d in diff), 'removed', sum(d[1] == '-' for d in diff))
ch = tally['modules changed']
print('STATUS: %s %d modules differ from the form; %d uses not covered' % ('OK' if not ch else 'OTHER', ch, tally['USE NOT COVERED']))
sys.exit(1 if ch else 0)
