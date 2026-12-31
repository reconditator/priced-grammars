#!/usr/bin/env python3
"""source_uses.py -- the uses that leave no trace in a module's declarations, read from the .ilean files.

usage: source_uses.py PKG ILEAN_DIR [MODULE…] >> NEEDS.tsv      (default: every module)
Lines  R <module> <kind> <used module> <where> <used name>:  a declaration of another module named in the source
  where = variable (a `variable` line: public), example (an `example`: plain), command (another command outside a
  declaration), or the declaration's name (named in it, gone from its term).  plan.py uses only those that nothing else shows.
"""
import json, os, re, sys
PKG, IL = sys.argv[1:3]; ONLY = set(sys.argv[3:])
CMD = re.compile(r'^[ \t]*(?:@\[[^\]]*\][ \t]*)?(variable|open|attribute|namespace|section|end|include|omit|theorem|lemma|def|instance|example|noncomputable|local|scoped|universe|alias|export|deriving|set_option|abbrev|structure)\b')
seen = set(); out = []
for root in ('PricedGrammars', 'Book'):
    for d, _, fs in os.walk(os.path.join(PKG, root)):
        for f in sorted(fs):
            if not f.endswith('.lean') or f == 'Audit.lean': continue
            rel = os.path.relpath(os.path.join(d, f), PKG)[:-5]; m = rel.replace('/', '.')
            if ONLY and m not in ONLY: continue
            p = os.path.join(IL, rel + '.ilean')
            if not os.path.exists(p): continue
            S = None
            for k, v in json.load(open(p))['references'].items():
                c = json.loads(k).get('c')
                if not c or c['m'] == m: continue
                for u in v['usages']:
                    who = u[4] if len(u) > 4 else ''
                    if who.endswith('_example'): who = 'example'
                    elif not who:
                        if S is None: S = open(os.path.join(d, f), encoding='utf-8').read().split('\n')
                        q = u[0]
                        while q >= 0 and not (q < len(S) and CMD.match(S[q])): q -= 1
                        w = CMD.match(S[q]).group(1) if q >= 0 else ''
                        who = w if w in ('variable', 'example') else 'command'
                    key = (m, c['m'], who if who in ('variable', 'example', 'command') else 'decl')
                    if key in seen: continue
                    seen.add(key); out.append('R\t%s\t%s\t%s\t%s\t%s' % (m, 'pub' if who == 'variable' else 'priv', c['m'], who, c['n']))
print('\n'.join(out))
