#!/usr/bin/env python3
"""hubs.py [--check]: the import blocks of the hubs, from the content of the folders.

For every top-level folder `PricedGrammars/<F>/`, the hub `PricedGrammars/<F>.lean` imports exactly the modules under the folder (subfolders
included), sorted, as `public import` lines between the line `module -- shake: keep-all` and the module docstring; the docstring and everything after it
are kept as they are. Without --check the import blocks are rewritten; with --check the differences are printed and the exit code is 1 when a hub is
out of date. Stdlib only. PG_DIR names another package root.
"""
import glob
import os
import re
import sys

H = os.environ.get('PG_DIR') or os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LIB = os.path.join(H, 'PricedGrammars')


def main():
    if '--help' in sys.argv or '-h' in sys.argv:
        print(__doc__); return
    check = '--check' in sys.argv
    bad = 0
    folders = sorted(d for d in os.listdir(LIB) if os.path.isdir(os.path.join(LIB, d)))
    for f in folders:
        hub = os.path.join(LIB, f + '.lean')
        want = sorted(os.path.relpath(p, LIB)[:-5].replace(os.sep, '.')
                      for p in glob.glob(os.path.join(LIB, f, '**', '*.lean'), recursive=True))
        block = ''.join(f'public import PricedGrammars.{m}\n' for m in want)
        if not os.path.exists(hub):
            print(f'MISSING hub {f}'); bad += 1; continue
        s = open(hub, encoding='utf-8').read()
        i = s.index('module -- shake: keep-all\n') + len('module -- shake: keep-all\n')
        j = s.index('/-!')
        new = s[:i] + '\n' + block + '\n' + s[j:]
        if new != s:
            bad += 1
            have = re.findall(r'^public import PricedGrammars\.(\S+)$', s[i:j], re.M)
            print(f'{f}: missing {sorted(set(want) - set(have))[:6]} extra {sorted(set(have) - set(want))[:6]}')
            if not check:
                open(hub, 'w', encoding='utf-8').write(new)
    print('hubs out of date:' if check else 'hubs rewritten:', bad)
    sys.exit(1 if (check and bad) else 0)


if __name__ == '__main__':
    main()
