"""The moments of the per-derivation sums by a recursion over the tree: the independent route to VI.6's covariances.

`tree_moments(g, P, gamma, cut)` solves the first and second moments of `(cnt_τ, Γ^Σ_τ, Γ_τ)` as linear systems over the
rules, from the law's rows alone (no visits, no martingale, no chart): it forms every second moment, so it is for the
battery's small grammars. The package reads the same covariances in closed form (`estimation.asymptotics`).
"""

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from scfg import systems


def tree_moments(g, P: np.ndarray, gamma: np.ndarray, cut: bool) -> tuple[np.ndarray, np.ndarray]:
    """The mean and covariance, from the start under the rows `P`, of `Y_τ = (cnt_τ, Γ^Σ_τ, Γ_τ)`: the production
    counts, the pooled subtree charge per rule and the accumulated charge of the root's subtree (its piece at a
    cut). `Y` of a node expanded by `p ∈ R` is `b_p + Σ_children L Y_child`, `b_p = (e_p, γ_p e_R, γ_p)`, where a
    child carries its counts and pooled charges up and, when in `R`'s piece, its accumulated charge, which also
    adds to `Γ^Σ(R)`; children are independent given `p`, so the first and second moments solve linear systems
    over the rules, one component at a time (the law is subcritical)."""
    nP, nV = len(g.productions), len(g.rules)
    D = nP + nV + 1
    r = g.prod_rule
    Cf = g.references(False).toarray()
    Cc = g.references(cut).toarray()
    acc = D - 1
    Mf = np.zeros((nV, nV))
    Mc = np.zeros((nV, nV))
    np.add.at(Mf, r, P[:, None] * Cf)
    np.add.at(Mc, r, P[:, None] * Cc)
    parts = systems.blocks(g)
    # means: the accumulated charge, then the counts and pooled charges
    A = systems.resolvent_solve(Mc, np.bincount(r, P * gamma, minlength=nV), parts=parts)
    beta = np.zeros((nV, nP + nV))
    np.add.at(beta, (r, np.arange(nP)), P)
    beta[np.arange(nV), nP + np.arange(nV)] += np.bincount(r, P * gamma, minlength=nV) + Mc @ A
    mu_ct = systems.resolvent_solve(Mf, beta, parts=parts)
    mu = np.hstack([mu_ct, A[:, None]])  # rules × D

    def lift(R: int, y: np.ndarray, same: bool) -> np.ndarray:
        """`P0 y` (the child's counts and pooled charges), plus its accumulated charge when in `R`'s piece."""
        out = y.copy()
        if not same:
            out[..., acc] = 0.0
        else:
            out[..., nP + R] += y[..., acc]
        return out

    # the conditional mean of Y given the production at the root: m_p = b_p + Σ_S (cf P0 + cc Λ_R) μ_S
    m_p = np.zeros((nP, D))
    m_p[np.arange(nP), np.arange(nP)] = 1.0
    m_p[np.arange(nP), nP + r] += gamma
    m_p[:, acc] = gamma
    for k in range(nP):
        R = int(r[k])
        for S in np.flatnonzero(Cf[k]):
            free = Cf[k, S] - Cc[k, S]
            if free:
                m_p[k] += free * lift(R, mu[S], False)
            if Cc[k, S]:
                m_p[k] += Cc[k, S] * lift(R, mu[S], True)
    base = np.zeros((nV, D, D))
    for k in range(nP):
        base[r[k]] += P[k] * np.outer(m_p[k], m_p[k])
    base -= np.einsum("ri,rj->rij", mu, mu)
    # Cov_R = base_R + Σ_S (Mf − Mc)(R,S) P0 Cov_S P0ᵀ + Mc(R,S) L_R Cov_S L_Rᵀ, one component at a time
    cov = np.zeros((nV, D, D))
    Mfree = Mf - Mc

    def congruence(R: int, S: int, X: np.ndarray, same: bool) -> np.ndarray:
        return lift(R, lift(R, X, same).swapaxes(0, 1), same).swapaxes(0, 1)

    for block in parts:
        block = [int(b) for b in block]
        below = np.zeros((len(block), D, D))
        for i, R in enumerate(block):
            below[i] = base[R]
            for S in range(nV):
                if S in block:
                    continue
                if Mfree[R, S]:
                    below[i] += Mfree[R, S] * congruence(R, S, cov[S], False)
                if Mc[R, S]:
                    below[i] += Mc[R, S] * congruence(R, S, cov[S], True)
        if all(not Mf[R, S] for R in block for S in block):
            cov[block] = below
            continue

        # sparse LU of I − Σ coef (L ⊗ L), block by block (each L is the identity plus one entry)
        n_b, DD = len(block), D * D
        pieces = [[None] * n_b for _ in range(n_b)]
        for i, R in enumerate(block):
            pieces[i][i] = sp.identity(DD, format="csr")
            for j, S in enumerate(block):
                for coef, same in ((Mfree[R, S], False), (Mc[R, S], True)):
                    if coef:
                        L = sp.csr_matrix(lift(R, np.eye(D), same).T)  # L y = lift(y)
                        term = -coef * sp.kron(L, L, format="csr")
                        pieces[i][j] = term if pieces[i][j] is None else pieces[i][j] + term
        matrix = sp.bmat(pieces, format="csc")
        solved = spla.spsolve(matrix, below.ravel()).reshape(n_b, D, D)
        cov[block] = (solved + solved.swapaxes(1, 2)) / 2
    s = g.start_index
    return mu[s], cov[s]
