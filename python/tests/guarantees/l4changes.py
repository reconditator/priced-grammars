"""A uniform suite of structure changes over any priced grammar, for the L4 guarantee tests (public API only).

`suite(p, seed)` returns `[(name, fn)]`; `fn(shares=None)` applies the change at the share policy (None: the
library default, KEEP) and returns the library's `Change`. Arguments (rules, productions, blocks, automata) are chosen
by my own reading of the skeleton (`l4oracle`), never from a library routine, so the same call is meaningful on every
battery shape. `second` is a fixed small grammar on rule names no battery grammar uses.
"""

import l4oracle as L
import numpy as np

import scfg
from scfg.structure import Annotate, Block, SizeWindow

SECOND = 'zz -> "0" | "1" zz | zz zz'


def second_priced(seed=2, charge=None):
    g = scfg.Grammar.from_text(SECOND)
    return L.priced_random(g, seed) if charge is None else g.price(charge=charge)


def min_height_size(g):
    """(min height, min size) over derivations from each rule, by my own least fixed point."""
    ks = L.child_rules(g)
    h = dict.fromkeys(g.rules, np.inf)
    sz = dict.fromkeys(g.rules, np.inf)
    for _ in range(len(g.rules) + 2):
        for pi, p in enumerate(g.productions):
            hh = 1 + max([h[c] for c in ks[pi]] or [0])
            ss = 1 + sum(sz[c] for c in ks[pi])
            h[p.rule] = min(h[p.rule], hh)
            sz[p.rule] = min(sz[p.rule], ss)
    s = g.rules[g.start_index]
    return h[s], sz[s]


def sample_blocks(p, k=3, seed=1, depth=1):
    """Up to k distinct blocks (order >= 2) cut from sampled derivations."""
    out, seen = [], set()
    for d in p.sample(60, seed=seed):
        if not d.children:
            continue
        b = Block.from_derivation(d, depth=depth)
        if b.order >= 2 and b not in seen:
            seen.add(b)
            out.append(b)
        if len(out) >= k:
            break
    return out


def suite(p, seed=0, with_two=True, second=None):
    g = p.grammar
    s = g.rules[g.start_index]
    nonstart = [R for R in g.rules if s != R]
    out = []
    # masks that pass my gate
    n_masks = 0
    for pr in g.productions:
        key = (pr.rule, pr.index)
        if L.gate_after_mask(g, {key}) is not None and len([q for q in g.productions if q.rule == pr.rule]) > 1:
            out.append((f"mask{key}", lambda shares=None, key=key: p.mask([key], shares=shares)))
            n_masks += 1
            if n_masks >= 2:
                break
    for R in nonstart[:2]:
        out.append((f"duplicate:{R}:ref", lambda shares=None, R=R: p.duplicate(R, "ref", shares=shares)))
        out.append((f"duplicate:{R}:parent", lambda shares=None, R=R: p.duplicate(R, "parent", shares=shares)))
    for R in nonstart[:1]:
        out.append((f"annotate:{R}", lambda shares=None, R=R: _apply(Annotate({R: 2}), p, shares)))
    out.append(("merge", lambda shares=None: p.merge(shares=shares)))
    blocks = sample_blocks(p, 3, seed)
    if blocks:
        out.append(("lift1", lambda shares=None: p.lift(blocks[0], shares=shares)))
        if len(blocks) > 1:
            out.append(("lift2", lambda shares=None: p.lift(blocks[:2], shares=shares)))
    nf = 0
    for pr in g.productions:
        nk = len(L.kids(pr))
        if nk >= 1 and nf < 3:
            key = (pr.rule, pr.index)
            moved = [0] if nk >= 1 else []
            out.append((f"factor{key}:{moved}", lambda shares=None, key=key, moved=moved: p.factor(key, moved, shares=shares)))
            if nk >= 2:
                out.append((f"factor{key}:all", lambda shares=None, key=key, nk=nk: p.factor(key, list(range(nk)), shares=shares)))
            nf += 1
    for R in g.rules:
        ps = [q for q in g.productions if q.rule == R]
        if len(ps) >= 2:
            out.append((f"group:{R}:01", lambda shares=None, R=R: p.group(R, [0, 1], shares=shares)))
            if len(ps) >= 3:
                out.append((f"group:{R}:all", lambda shares=None, R=R, n=len(ps): p.group(R, list(range(n)), shares=shares)))
            break
    ni = 0
    for pr in g.productions:
        if L.kids(pr) and ni < 3:
            key = (pr.rule, pr.index)
            out.append((f"inline{key}", lambda shares=None, key=key: p.inline(key, 0, shares=shares)))
            ni += 1
    if with_two:
        q2 = second if second is not None else second_priced()
        out.append(("union", lambda shares=None: scfg.union(p, q2, shares=shares)))
        if nonstart:
            X = nonstart[0]
            out.append((f"compose:{X}", lambda shares=None, X=X: scfg.compose(p, q2, X, shares=shares)))
    out.append(("product_self", lambda shares=None: scfg.product(p, p, shares=shares)))
    hmin, smin = min_height_size(g)
    out.append(("constrain_window", lambda shares=None: p.constrain(SizeWindow(int(smin), int(smin) + 4), shares=shares)))
    out.append(("depth_grow", lambda shares=None: p.depth_limit(int(hmin) + 2, shares=shares)))
    out.append(("depth_full", lambda shares=None: p.depth_limit(int(hmin) + 2, mode="full", shares=shares)))
    return out


def _apply(change, p, shares):
    return change.apply(p) if shares is None else change.apply(p, shares)
