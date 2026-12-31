"""The skeleton read as a graph: reachability, the productivity gate, the condensation.

Every function here takes the skeleton as two arrays and reads nothing else:
- `C`, an integer matrix with one row per production and one column per rule, `C[p, S] = c_p(S)`,
  the number of references to rule `S` in production `p` — a numpy array or a `scipy.sparse` matrix
  (read as CSR: the work is linear in the references, not in productions × rules);
- `rule_of`, the rule index of each production.

## Implements
- I.D1: dependency graph, condensation, component kinds (acyclic / cyclic linear / cyclic
  branching), stays and exits.
- I.2 (G1, the gate): `Prod(G)` by stages, the productive depth of every productive rule
  and a witness production for each, in one linear pass.
- I.D2: `Reach(s)`, the rules reachable from the start.
- I.D14: the cut skeleton's references (`cut_references`): every reference crossing a component
  boundary deleted.

## Scope
No charges, shares or probabilities. Recursion is never used, so deep skeletons are safe.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp


@dataclass(frozen=True)
class Component:
    """One strongly connected component of the dependency graph.

    `rules` holds rule indices; `kind` is "acyclic" (a single rule on no cycle), "linear" (cyclic,
    every production of the component references the component at most once) or "branching"
    (cyclic, some production references the component at least twice).
    """

    rules: tuple[int, ...]
    kind: str

    @property
    def cyclic(self) -> bool:
        """Whether the component is linear or branching."""
        return self.kind != "acyclic"


def csr(C) -> sp.csr_matrix:
    """`C` as a CSR matrix with no stored zeros (sorted column indices in every row)."""
    out = sp.csr_matrix(C, copy=sp.issparse(C))
    out.eliminate_zeros()
    out.sort_indices()
    return out


def _entries(C) -> tuple[sp.csr_matrix, np.ndarray]:
    """`(C as CSR, the production of each stored entry)`."""
    M = csr(C)
    return M, np.repeat(np.arange(M.shape[0]), np.diff(M.indptr))


def successors(C, rule_of: np.ndarray, n_rules: int) -> list[list[int]]:
    """The dependency graph: `R → S` when some production of `R` references `S` (each list sorted)."""
    M, rows = _entries(C)
    edges = np.unique(np.asarray(rule_of)[rows].astype(np.int64) * n_rules + M.indices)
    out: list[list[int]] = [[] for _ in range(n_rules)]
    for edge in edges.tolist():
        out[edge // n_rules].append(edge % n_rules)
    return out


def reachable(C: np.ndarray, rule_of: np.ndarray, n_rules: int, start: Any,
              succ: list[list[int]] | None = None) -> np.ndarray:
    """`Reach(s)` (I.D2; the reach, the reachable set) as a boolean mask over rules; the start is included.

    `start` is a rule index or several (the union of their reaches); `succ`, the `successors` lists
    when the caller already has them (then `C` is not read).
    """
    if succ is None:
        succ = successors(C, rule_of, n_rules)
    seen = np.zeros(n_rules, dtype=bool)
    stack = [int(start)] if np.ndim(start) == 0 else [int(r) for r in start]
    seen[stack] = True
    while stack:
        for s in succ[stack.pop()]:
            if not seen[s]:
                seen[s] = True
                stack.append(s)
    return seen


def productivity(
    C: np.ndarray, rule_of: np.ndarray, n_rules: int
) -> tuple[np.ndarray, np.ndarray]:
    """The gate (I.2): productive depth and witness production of every rule, in one pass.

    Stages: `Prod_0 = ∅`, `Prod_{k+1} = {R : ∃ p ∈ out(R), dest(p) ⊆ Prod_k}`. A rule's productive depth
    is its least stage `k ≥ 1`; its witness production `p^wit_R` has `dest(p^wit_R) ⊆ Prod_{k−1}`. Returns
    `(depth, witness)`, both `-1` at a rule outside `Prod(G)`. Each production keeps a count of its
    distinct referenced rules not yet known productive, so the pass is linear in the skeleton.
    """
    M = csr(C)
    n_prods = M.shape[0]
    missing = np.diff(M.indptr).astype(np.int64)  # distinct referenced rules not yet productive
    by_rule = M.tocsc()
    by_rule.sort_indices()
    used_by = [by_rule.indices[by_rule.indptr[s]:by_rule.indptr[s + 1]].tolist() for s in range(n_rules)]

    depth = np.full(n_rules, -1, dtype=np.int64)
    witness = np.full(n_rules, -1, dtype=np.int64)
    ready = [p for p in range(n_prods) if missing[p] == 0]  # productions completed at this stage
    stage = 0
    while ready:
        stage += 1
        newly: list[int] = []
        for p in ready:
            r = rule_of[p]
            if depth[r] < 0:
                depth[r] = stage
                witness[r] = p
                newly.append(r)
        ready = []
        for r in newly:
            for p in used_by[r]:
                missing[p] -= 1
                if missing[p] == 0:
                    ready.append(p)
    return depth, witness


def condensation(C: np.ndarray, rule_of: np.ndarray, n_rules: int) -> tuple[Component, ...]:
    """The strongly connected components in bottom-up order (every component after those it references).

    Tarjan's algorithm with an explicit stack; it emits a component only after every component
    reachable from it, which is the bottom-up order the component solve needs (I.26).
    """
    succ = successors(C, rule_of, n_rules)
    index = np.full(n_rules, -1, dtype=np.int64)
    low = np.zeros(n_rules, dtype=np.int64)
    on_stack = np.zeros(n_rules, dtype=bool)
    stack: list[int] = []
    groups: list[list[int]] = []
    counter = 0

    for root in range(n_rules):
        if index[root] >= 0:
            continue
        work = [(root, 0)]  # (rule, position of the next successor to visit)
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = counter
                counter += 1
                stack.append(v)
                on_stack[v] = True
            if i < len(succ[v]):
                work.append((v, i + 1))
                s = succ[v][i]
                if index[s] < 0:
                    work.append((s, 0))
                elif on_stack[s]:
                    low[v] = min(low[v], index[s])
                continue
            if low[v] == index[v]:
                group = []
                while True:
                    s = stack.pop()
                    on_stack[s] = False
                    group.append(s)
                    if s == v:
                        break
                groups.append(sorted(group))
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[v])

    components = tuple(Component(tuple(g), "") for g in groups)
    widest = np.zeros(len(groups), dtype=np.int64)  # the largest s_p over each component's productions
    rule_of = np.asarray(rule_of)
    if rule_of.size:
        comp = component_of(components, n_rules)
        np.maximum.at(widest, comp[rule_of], _inside_counts(C, rule_of, comp))
    return tuple(Component(c.rules, _kind(int(w))) for c, w in zip(components, widest))


def _kind(widest: int) -> str:
    """Acyclic, linear or branching (I.D1), from the largest in-component reference count `s_p`."""
    if widest == 0:
        return "acyclic"
    return "linear" if widest == 1 else "branching"


def _inside_counts(C, rule_of: np.ndarray, comp: np.ndarray) -> np.ndarray:
    """`s_p`: the number of references of each production into its own rule's component."""
    M, rows = _entries(C)
    inside = comp[M.indices] == comp[np.asarray(rule_of)[rows]]
    return np.bincount(rows[inside], M.data[inside], minlength=M.shape[0]).astype(np.int64)


def component_of(components: tuple[Component, ...], n_rules: int) -> np.ndarray:
    """The position, in the bottom-up order, of each rule's component."""
    out = np.empty(n_rules, dtype=np.int64)
    for k, comp in enumerate(components):
        out[list(comp.rules)] = k
    return out


def stays(C: np.ndarray, rule_of: np.ndarray, components: tuple[Component, ...]) -> np.ndarray:
    """Boolean mask over productions: `p` is a stay when it references a rule of its own component.

    In a cyclic component the other productions are its exits (I.D1); an acyclic component
    has no stays.
    """
    return _inside_counts(C, rule_of, component_of(components, C.shape[1])) > 0


def cut_references(C, rule_of: np.ndarray, components: tuple[Component, ...]) -> sp.csr_matrix:
    """`C_cut[p, S] = c_p(S)` when `S` lies in the component of `p`'s rule, else `0` (I.D14).

    The cut skeleton `G_cut` keeps every production and production count and deletes every reference
    that crosses a component boundary: what remains of a production is its references into its own
    component (none for an exit).
    """
    comp = component_of(components, C.shape[1])
    M, rows = _entries(C)
    keep = comp[M.indices] == comp[np.asarray(rule_of)[rows]]
    return sp.csr_matrix((M.data[keep], (rows[keep], M.indices[keep])), shape=M.shape)
