"""My own tree maps for FACTOR, GROUP and INLINE (both directions), built from the book (VII.27(a), VII.32(a),
VII.33(a)) and the production correspondence of the change (public: `Change.correspondence`), never from the
library's tree-map routines. Derivations are nested tuples `(rule, production index in rule, children)`.
"""

import l4oracle as L

from scfg import Ref


def _plist(g, R):
    return [q for q in g.productions if q.rule == R]


def _new_in_rule(change, R):
    corr = dict(change.correspondence)
    return [k for k, v in corr.items() if k[0] == R and len(v) == 0]


def _tables(change):
    corr = dict(change.correspondence)
    new2old = {k: v[0] for k, v in corr.items() if len(v) == 1}
    old2new = {v: k for k, v in new2old.items()}
    return new2old, old2new


# ------------------------------------------------------------------------------------------- FACTOR
class FactorMap:
    def __init__(self, g_old, change, key, moved):
        self.g, self.gn = g_old, change.priced.grammar
        self.key, self.moved = key, sorted(moved)
        R, i = key
        self.n_old, self.o2n = _tables(change)
        self.n_old, self.o2n = self.n_old, self.o2n
        fresh_rules = [r for r in self.gn.rules if r not in g_old.rules]
        assert len(fresh_rules) == 1, "factoring adds exactly one fresh rule"
        self.fresh = fresh_rules[0]
        assert len(_plist(self.gn, self.fresh)) == 1, "the fresh rule has exactly one production"
        new_in_R = _new_in_rule(change, R)
        assert len(new_in_R) == 1, "one factored production at R"
        self.fkey = new_in_R[0]

    def fwd(self, d):
        R, i = self.key
        ch = [self.fwd(c) for c in d[2]]
        if (d[0], d[1]) == self.key:
            mv = [c for j, c in enumerate(ch) if j in self.moved]
            new = []
            for j, c in enumerate(ch):
                if j == self.moved[0]:
                    new.append((self.fresh, 0, tuple(mv)))
                elif j not in self.moved:
                    new.append(c)
            return (R, self.fkey[1], tuple(new))
        return (self.o2n[(d[0], d[1])][0], self.o2n[(d[0], d[1])][1], tuple(ch))

    def bwd(self, d):
        R, i = self.key
        if (d[0], d[1]) == self.fkey:
            fpos = [j for j, c in enumerate(d[2]) if c[0] == self.fresh]
            assert len(fpos) == 1
            fr = d[2][fpos[0]]
            kept = [self.bwd(c) for j, c in enumerate(d[2]) if j != fpos[0]]
            mv = [self.bwd(c) for c in fr[2]]
            ch, ki, mi = [], 0, 0
            for j in range(len(kept) + len(mv)):
                if j in self.moved:
                    ch.append(mv[mi])
                    mi += 1
                else:
                    ch.append(kept[ki])
                    ki += 1
            return (R, i, tuple(ch))
        o = self.n_old[(d[0], d[1])]
        return (o[0], o[1], tuple(self.bwd(c) for c in d[2]))


# -------------------------------------------------------------------------------------------- GROUP
class GroupMap:
    def __init__(self, g_old, change, R, members):
        self.g, self.gn, self.R, self.members = g_old, change.priced.grammar, R, list(members)
        self.n_old, self.o2n = _tables(change)
        fresh_rules = [r for r in self.gn.rules if r not in g_old.rules]
        assert len(fresh_rules) == 1
        self.X = fresh_rules[0]
        new_in_R = _new_in_rule(change, R)
        assert len(new_in_R) == 1
        self.gkey = new_in_R[0]
        # X's productions are copies of the members
        self.x_of_member = {self.n_old[(self.X, j)][1]: j for j in range(len(_plist(self.gn, self.X)))}

    def fwd(self, d):
        ch = tuple(self.fwd(c) for c in d[2])
        if d[0] == self.R and d[1] in self.members:
            return (self.R, self.gkey[1], ((self.X, self.x_of_member[d[1]], ch),))
        k = self.o2n[(d[0], d[1])]
        return (k[0], k[1], ch)

    def bwd(self, d):
        if (d[0], d[1]) == self.gkey:
            (x,) = d[2]
            o = self.n_old[(x[0], x[1])]
            return (o[0], o[1], tuple(self.bwd(c) for c in x[2]))
        o = self.n_old[(d[0], d[1])]
        return (o[0], o[1], tuple(self.bwd(c) for c in d[2]))


# ------------------------------------------------------------------------------------------- INLINE
class InlineMap:
    """Inlining X at (p, i), p = key of rule R. The lifted productions are the new productions of R, in index order,
    one per production x of X in X's order (my reading of VII.D18)."""

    def __init__(self, g_old, change, key, ref):
        self.g, self.gn, self.key, self.ref = g_old, change.priced.grammar, key, ref
        R, i = key
        self.n_old, self.o2n = _tables(change)
        p = _plist(g_old, R)[i]
        refs = [x for x in p.body if isinstance(x, Ref)]
        self.X = refs[ref].name
        self.xs = _plist(g_old, self.X)
        lifted = sorted(_new_in_rule(change, R), key=lambda k: k[1])
        assert len(lifted) == len(self.xs), (len(lifted), len(self.xs))
        self.lifted = lifted
        # check bodies/costs against my own splice
        for x, k in zip(self.xs, lifted):
            body = []
            j = 0
            for t in p.body:
                if isinstance(t, Ref):
                    if j == ref:
                        body += list(x.body)
                    else:
                        body.append(t)
                    j += 1
                else:
                    body.append(t)
            q = _plist(self.gn, R)[k[1]]
            assert list(q.body) == body, f"lifted body {q.body} != {body}"
            assert abs(q.cost - (p.cost + x.cost)) < 1e-9
        self.nx = len(L.kids(self.xs[0])) if self.xs else 0

    def _x_nrefs(self, x):
        return len(L.kids(x))

    def fwd(self, d):
        R, i = self.key
        if (d[0], d[1]) == self.key:
            chs = [self.fwd(c) if j != self.ref else None for j, c in enumerate(d[2])]
            child = d[2][self.ref]
            x_idx = child[1]
            xch = [self.fwd(c) for c in child[2]]
            new_children = chs[: self.ref] + xch + chs[self.ref + 1 :]
            return (R, self.lifted[x_idx][1], tuple(new_children))
        k = self.o2n[(d[0], d[1])]
        return (k[0], k[1], tuple(self.fwd(c) for c in d[2]))

    def bwd(self, d):
        R, i = self.key
        if (d[0], d[1]) in self.lifted_set():
            x_idx = [k[1] for k in self.lifted].index(d[1])
            nx = self._x_nrefs(self.xs[x_idx])
            ch = [self.bwd(c) for c in d[2]]
            xch = ch[self.ref : self.ref + nx]
            node_x = (self.X, x_idx, tuple(xch))
            return (R, i, tuple(ch[: self.ref]) + (node_x,) + tuple(ch[self.ref + nx :]))
        o = self.n_old[(d[0], d[1])]
        return (o[0], o[1], tuple(self.bwd(c) for c in d[2]))

    def lifted_set(self):
        return set(self.lifted)
