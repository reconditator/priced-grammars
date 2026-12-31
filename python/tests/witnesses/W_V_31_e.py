"""V.31(e)'s witness (`PricedGrammars.Book.ChapterV.witness_imageRepeats_const_comp_distinctCountUpto`,
`witness_diracLaw_repeatFraction_eq_zero`, `witness_diracLaw_not_boundedFibers_const`,
`witness_diracLaw_not_ceiling_const`, `witness_diracLaw_ceiling_attained`): the bound on the points sharing an image
is needed, and the ceiling is attained at `δ = 0`, `K = N`.

The run of `N` stages, one draw each, stage `j` drawing the point `j` with probability one (`j = 0, …, N − 1`), has `rep(N) = 0`.
The one-point map sends every draw to one image: `1 − 𝔼 D^φ_N/N = 1 − 1/N` at every run; on this run it meets the
bound on the fibres at no `K < N` and breaks the ceiling `1 − (1 − 0)/K` for every `1 ≤ K < N`. The map
`x ↦ ⌊x/N⌋`, whose fibres have at most `N` points, meets the hypotheses at `K = N`, `δ = 0` and attains
`1 − 1/N` exactly.
"""


def stage_laws(N: int) -> list[dict]:
    """The `N` stage laws, one draw each: stage `j` is the point mass at `j`."""
    return [{j: 1.0} for j in range(N)]


def one_point(x) -> int:
    return 0


def floor_map(N: int):
    return lambda x: x // N
