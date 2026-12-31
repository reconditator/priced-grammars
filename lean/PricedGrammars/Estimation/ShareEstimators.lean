/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.LeakBound
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.Pricing.ShareSoftmax

/-!
# Share estimators, pseudo-shares, shrinkage toward a base, and tempered shares

The corpus objects (counts, the count system, the pooled subtree charge, the share map at counts)
are given elsewhere. This file names the share vectors read off them, and the
share-space moves applied afterwards, at a general charge `γ`, general base shares `m⁰` and
general provenance weights. Every object here is a share vector (or a margin); the pricing equation
is solved again from zero at it. Nothing forms, mixes or tempers a probability row.

* **The plug-in estimate** `m̂^pl := 𝔪_{Γ̂^pl}[cnt]`: the share map at counts at the solution
  `Γ̂^pl` of the count system of the corpus counts. At the level of a count vector `N` the same
  construction is `𝔪_{Γ̄_N}[N]`, named once and shared with expected counts and count targets.
* **The pooled estimate** `m̂^loc := 𝔪_Γ̂[cnt]`: the share map at counts at the pooled subtree
  charge, `m̂^loc_p = n_R·cnt(p)·Γ̂(p)/Σ_q cnt(q)·Γ̂(q)` at visited rules, `m⁰` elsewhere.
* **Cut readings.** Both estimates read on the cut skeleton: the count system and the share map
  of the cut skeleton, and, for the pooled estimate, the pooled piece charge.
* **The data support** of a corpus: the observed productions at visited rules, every production
  at unvisited rules.
* **The re-priced grammar** of a share vector: the from-zero solve and the chart at it; at a closed
  share vector, the face's pricing on its support at the face shares, extended by zero.
* **Pseudo-shares** `m̂^ps|_R := (cnt(R)·m̂|_R + N^ps_R·m⁰|_R)/(cnt(R) + N^ps_R)`: a per-rule convex
  combination of two share rows.
* **Shrinkage toward a base** `(1 − λ)·m + λ·m⁰`, the structural bound at the unnormalised shares
  `λ·m⁰`, the retirement margin `δ_ret(t) = 1 − (1 − t^{|V|})^{1/|V|}` and the margin
  `δ_ret(λ·m^wit_{m⁰})` toward a base.
* **Tempered shares** `m^T := σ(ln m⁰ + (ln m − ln m⁰)/T)`, the share softmax of tempered logits.

## Main definitions

* `Skeleton.countSystemShares` — `𝔪_{Γ̄_N}[N]` for a count vector `N`.
* `Corpus.plugInEstimate` — `m̂^pl`.
* `Corpus.pooledEstimate` — `m̂^loc`.
* `Corpus.cutPlugInEstimate`, `Corpus.cutPooledEstimate` — their readings on the cut skeleton.
* `Corpus.dataSupport` — the support of the data.
* `Skeleton.repricedChargedLfp`, `Skeleton.repricedOutput` — the re-priced grammar
  of shares: the from-zero solve and the chart.
* `Skeleton.pseudoShares`, `Corpus.pseudoEstimate` — pseudo-shares.
* `Skeleton.shrinkToward`, `Skeleton.shrinkStructuralBound` — shrinkage toward a base
  and its structural bound.
* `retirementMargin`, `Skeleton.adaptMargin` — the retirement margin and the margin toward a
  base.
* `Skeleton.temperLogits`, `Skeleton.temperedShares` — the temperature family.

## Main results

* `Skeleton.isShareVector_pseudoShares` — for counts `k ≥ 0`, masses `α > 0`, a closed
  share vector `m̂` and a share vector `m⁰`, the pseudo-shares are a (strictly positive) share
  vector.
* `Skeleton.productionCountKeptLaw_supportMask_eq_chart` — at nonnegative shares the
  production-count-kept law on the plain support family is the chart.
* `Skeleton.pos_of_repricedOutput_ne_zero` — the re-priced output vanishes off the support: at
  nonnegative shares, a production with nonzero re-priced output at `m` has a positive share.
* `ResetChainWitness.retirementMargin_le_pow` — for `t ∈ [0, 1]` the retirement margin is at most
  `t^{|V|}`.

Otherwise definitional lemmas: unfolding equations, the two branches (visited / unvisited) of each
estimate, the explicit pooled formula at a visited rule, the pseudo-share value at a rule with no
counts, and a shifted form of the tempered logits. Shrinkage toward equal shares is
`ShrinkEstimator.shrink`, defined from `Skeleton.shrinkToward`.

## Modeling decisions

* **Built on the corpus objects.** The estimates are the `shareAtCounts` read at the
  `countSystemSolution` (plug-in) or at the `Corpus.pooledCharge` (pooled); nothing is
  re-defined. They inherit every junk value of those objects: the Neumann-solve junk `0`, the
  pooled junk `0` at unvisited references, and the share-row junk `0` where
  `Σ_q N(q)·γ_x(q) = 0`.
* **The charge is a separate argument.** Every charge is a `G.ProdFun`; the `cost` field is never
  read. For the cut readings the charge passed is the charge of the cut pricing (for a
  component-supplied family, the frozen charge of the skeleton).
* **One count-level construction.** `countSystemShares γ m⁰ N` is defined for every count vector,
  so the plug-in estimate, the share vector of a count target and the maximisation step on
  expected counts are the same object at different `N`.
* **Cut readings pass the same functions.** The cut skeleton has the productions of `G`, so the
  corpus counts and the charge are passed unchanged to the objects of `Condensation.cutGraph G`.
* **The data support** uses classical decidability. At an unvisited rule every production is kept.
* **The re-priced grammar is the chart, not a priced grammar.** `repricedChargedLfp γ m` is the
  from-zero solve `chargedLfp γ m` and `repricedOutput γ m` the chart `chart γ m`, at every share
  family, with no hypothesis on the support; they inherit the junk values of the from-zero solve
  (`0` where the from-zero orbit is unbounded) and of the output. The face reading (the support as
  a kept set, priced at the face shares) is a theorem at a closed share vector, not the definition,
  so no masked grammar is formed. That this from-zero solve is a fixed point is a theorem, not
  proved here. Read on the cut skeleton, the same definitions give the re-priced cut pricing.
* **Pseudo-shares mix share rows, never counts into rows.** `pseudoShares k α m̂ m⁰` takes the rule
  counts `k`, the masses `α`, and two share vectors, and forms at each rule the convex combination
  with coefficient `α_R/(k_R + α_R)` on `m⁰`. JUNK VALUE: `0` at a rule with `k_R + α_R = 0` (not
  reached with `α > 0` and `k ≥ 0`). The estimate `m̂` is an argument, so either estimate (or its
  cut reading) can be the share vector combined with the base `m⁰`.
* **Shrinkage** `shrinkToward m⁰ λ m` is the share mixture `(1 − λ)·m + λ·m⁰`, for any `λ`; the
  restriction `λ ∈ (0,1]` is a hypothesis of the statements. At `m⁰ = 𝟙` it is the
  `ShrinkEstimator.shrink`.
* **Margins.** `retirementMargin V t = 1 − Matrix.leakBound t |V|`, the closed form
  `(1 − t^{|V|})^{1/|V|}`. JUNK VALUES: at `|V| = 0` the value is `0` (`0^0 = 1`); for `t` outside
  `[0,1]` the real power of a negative base is Lean's `rpow` value. `adaptMargin m⁰ λ` is the
  retirement margin at `λ·m^wit_{m⁰}`, `m^wit` the witness share (junk `0` when no witness choice
  exists). `shrinkStructuralBound γ m⁰ λ` is the structural bound at the unnormalised shares `λ·m⁰`,
  with its junk values.
* **Temperature acts on shares through the share softmax.** `temperedShares m⁰ T m` is the
  `softmaxShare` of the logits `ln m⁰ + (ln m − ln m⁰)/T`. On strictly positive `m`, `m⁰` it is
  `n_R·m⁰_p(m_p/m⁰_p)^{1/T}/Σ_q m⁰_q(m_q/m⁰_q)^{1/T}` (a theorem, not proved here). JUNK VALUES:
  Lean's `Real.log 0 = 0` and `Real.log x = Real.log |x|`, so a zero or negative share is read at
  that logit; at `T = 0` the division gives `0`, so the logits are `ln m⁰`.

## Scope

Objects, definitional lemmas, the share-vector property of pseudo-shares, the vanishing of the
re-priced output off the support and the bound `t^{|V|}` on the retirement margin
(`ResetChainWitness.retirementMargin_le_pow`) only. Nothing here proves that either estimate is a
closed share vector with the data support, that the data support passes the productivity gate, that
the re-priced grammar is admissible, proper or subcritical, that the plug-in estimate reproduces the
count ratios or maximises the likelihood, that either estimate is consistent or asymptotically
normal, that shrunk or tempered shares are strictly positive share vectors, that any margin bounds a
spectral radius, or the closed form of the tempered shares. The limit laws and efficiency objects,
the partial-observation step and the codelength terms are built elsewhere on these objects.

## Tags

share estimator, plug-in, pooled subtree charge, count system, data support, re-pricing,
pseudo-shares, shrinkage, retirement margin, temperature, share softmax
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

/-! ### The retirement margin -/

/-- **The retirement margin** `δ_ret(t) := 1 − (1 − t^{|V|})^{1/|V|}` on a finite rule type `V`,
through the closed form `Matrix.leakBound`. JUNK VALUES: `0` when `V` is empty; for `t`
outside `[0,1]` the value of Lean's real power. -/
noncomputable def retirementMargin (V : Type*) [Fintype V] (t : ℝ) : ℝ :=
  1 - Matrix.leakBound t (Fintype.card V)

/-- Unfolding the retirement margin. -/
lemma retirementMargin_eq (V : Type*) [Fintype V] (t : ℝ) :
    retirementMargin V t = 1 - (1 - t ^ Fintype.card V) ^ ((Fintype.card V : ℝ)⁻¹) := rfl

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The re-priced grammar of a share vector -/

/-- **The re-priced from-zero solve** of shares `m` at a charge `γ`: the from-zero solve
`chargedLfp γ m` that the chart reads. At a closed share vector it is the from-zero solve of the
face on its support at the face shares (`Skeleton.maskChargedLfp_faceShares_eq_chargedLfp`). JUNK
VALUE: `0` at a rule whose from-zero orbit is unbounded above. -/
noncomputable def repricedChargedLfp (γ m : G.ProdFun) : V → ℝ :=
  G.chargedLfp γ m

/-- Unfolding the re-priced from-zero solve. -/
lemma repricedChargedLfp_eq (γ m : G.ProdFun) :
    G.repricedChargedLfp γ m = G.chargedLfp γ m := rfl

/-- **The re-priced output** of shares `m` at a charge `γ`: the chart `G.chart γ m`, the pricing
output at the from-zero solve. At a closed share vector it is the face's pricing on its support,
extended by zero (`Skeleton.maskLaw_faceShares_eq_chart` with `repricedOutput_eq`). It inherits the
junk value of the from-zero solve. -/
noncomputable def repricedOutput (γ m : G.ProdFun) : G.ProdFun :=
  G.chart γ m

/-- Unfolding the re-priced output. -/
lemma repricedOutput_eq (γ m : G.ProdFun) : G.repricedOutput γ m = G.chart γ m := rfl

/-- **The production-count-kept law on the support is the chart**: at every nonnegative family `m`,
the production-count-kept law on the plain support family of `m` (no kept-set hypothesis) is the
chart at `m`. -/
theorem productionCountKeptLaw_supportMask_eq_chart (γ m : G.ProdFun)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) :
    G.productionCountKeptLaw γ m (G.supportMask m) = G.chart γ m := by
  have hphi : G.productionCountKeptPhi γ m (G.supportMask m) = G.chargedPhiAtShares γ m := by
    funext x R
    simp only [productionCountKeptPhi, chargedPhiAtShares]
    rw [G.sum_supportMask_mul_eq m hm fun p => (G.prodCharge γ x p)⁻¹]
  have hlfp : G.productionCountKeptChargedLfp γ m (G.supportMask m) = G.chargedLfp γ m := by
    funext R
    rw [productionCountKeptChargedLfp_apply, chargedLfp_apply, hphi]
  funext R p
  by_cases hp : p ∈ G.supportMask m R
  · rw [G.productionCountKeptLaw_of_mem γ m _ hp, hlfp, chart_eq]
    rfl
  · rw [G.productionCountKeptLaw_of_notMem γ m _ hp, chart_eq, pricingOutput_apply,
      G.eq_zero_of_notMem_supportMask m hm hp, zero_mul, zero_div]

/-- **The re-priced output vanishes off the support**: at nonnegative shares `m`, a production with
nonzero re-priced output at `m` has a positive share. -/
theorem pos_of_repricedOutput_ne_zero (H : Skeleton V) (γ m : H.ProdFun)
    (hm : ∀ R (p : H.Production R), 0 ≤ m R p) {R : V} {p : H.Production R}
    (h : H.repricedOutput γ m R p ≠ 0) : 0 < m R p := by
  by_contra hp
  refine h ?_
  rw [repricedOutput_eq, chart_eq, pricingOutput_apply,
    le_antisymm (not_lt.mp hp) (hm R p), zero_mul, zero_div]

/-! ### Pseudo-shares -/

/-- **Pseudo-shares**: at every rule the convex combination
`(k_R·m̂|_R + α_R·m⁰|_R)/(k_R + α_R)` of the share row of an estimate `m̂` and the share row of the
base `m⁰`, with rule counts `k` and masses `α`. A share mixture: no count enters a row. JUNK VALUE:
`0` at a rule with `k_R + α_R = 0`. -/
noncomputable def pseudoShares (k α : V → ℝ) (mhat m0 : G.ProdFun) : G.ProdFun :=
  fun R p => (k R * mhat R p + α R * m0 R p) / (k R + α R)

/-- Unfolding the pseudo-shares. -/
@[simp]
lemma pseudoShares_apply (k α : V → ℝ) (mhat m0 : G.ProdFun) (R : V) (p : G.Production R) :
    G.pseudoShares k α mhat m0 R p = (k R * mhat R p + α R * m0 R p) / (k R + α R) := rfl

/-- At a rule without counts and with a nonzero mass, the pseudo-shares are the base shares. -/
lemma pseudoShares_of_count_eq_zero {k α : V → ℝ} (mhat m0 : G.ProdFun) {R : V} (hk : k R = 0)
    (hα : α R ≠ 0) (p : G.Production R) : G.pseudoShares k α mhat m0 R p = m0 R p := by
  simp [hk, hα]

/-! ### Shrinkage toward a base and its margins -/

/-- **Shrinkage toward a base** `m' := (1 − λ)·m + λ·m⁰`: the share mixture of `m` with the base
shares `m⁰`, at every `λ`. -/
def shrinkToward (m0 : G.ProdFun) (lam : ℝ) (m : G.ProdFun) : G.ProdFun :=
  fun R p => (1 - lam) * m R p + lam * m0 R p

/-- Unfolding the shrinkage toward a base. -/
@[simp]
lemma shrinkToward_apply (m0 : G.ProdFun) (lam : ℝ) (m : G.ProdFun) (R : V) (p : G.Production R) :
    G.shrinkToward m0 lam m R p = (1 - lam) * m R p + lam * m0 R p := rfl

/-- **The structural bound of a shrink toward a base**: the structural bound `bnd_{γ,λ·m⁰}`
at the unnormalised shares `λ·m⁰`, with its junk values (`0` at non-productive
rules). -/
noncomputable def shrinkStructuralBound (γ m0 : G.ProdFun) (lam : ℝ) : V → ℝ :=
  G.structuralBound γ fun R p => lam * m0 R p

/-- Unfolding the structural bound of a shrink toward a base. -/
lemma shrinkStructuralBound_eq (γ m0 : G.ProdFun) (lam : ℝ) :
    G.shrinkStructuralBound γ m0 lam = G.structuralBound γ fun R p => lam * m0 R p := rfl

/-- **The margin toward a base** `δ_ret(λ·m^wit_{m⁰})`: the retirement margin at `λ` times the
witness share of the base. JUNK VALUE: the witness share is `0` when no witness choice
exists. -/
noncomputable def adaptMargin (m0 : G.ProdFun) (lam : ℝ) : ℝ :=
  retirementMargin V (lam * G.witnessShare m0)

/-! ### Tempered shares -/

/-- **The tempered logits** of a share vector `m` about the base `m⁰` at temperature `T`:
`ln m⁰_p + (ln m_p − ln m⁰_p)/T`. JUNK VALUES: Lean's `Real.log` (`log 0 = 0`,
`log x = log |x|`), and `(·)/0 = 0` at `T = 0`. -/
noncomputable def temperLogits (m0 : G.ProdFun) (T : ℝ) (m : G.ProdFun) : G.ProdFun :=
  fun R p => Real.log (m0 R p) + (Real.log (m R p) - Real.log (m0 R p)) / T

/-- Unfolding the tempered logits. -/
@[simp]
lemma temperLogits_apply (m0 : G.ProdFun) (T : ℝ) (m : G.ProdFun) (R : V) (p : G.Production R) :
    G.temperLogits m0 T m R p =
      Real.log (m0 R p) + (Real.log (m R p) - Real.log (m0 R p)) / T := rfl

/-- **The tempered shares** `m^T` of a share vector `m` about the base `m⁰` at temperature `T`: the
share softmax of the tempered logits. It inherits the junk values of the logits. -/
noncomputable def temperedShares (m0 : G.ProdFun) (T : ℝ) (m : G.ProdFun) : G.ProdFun :=
  G.softmaxShare (G.temperLogits m0 T m)

/-- Unfolding the tempered shares. -/
lemma temperedShares_eq (m0 : G.ProdFun) (T : ℝ) (m : G.ProdFun) :
    G.temperedShares m0 T m = G.softmaxShare (G.temperLogits m0 T m) := rfl

/-! ### The share vector of a count vector -/

variable [DecidableEq V]

/-- **The shares of a count vector** `𝔪_{Γ̄_N}[N]` at a charge `γ` and base shares `m⁰`: the
share map at counts, read at the Neumann solve `Γ̄_N` of the count system of `N`. It
inherits the junk values of both. -/
noncomputable def countSystemShares (γ m0 N : G.ProdFun) : G.ProdFun :=
  G.shareAtCounts γ m0 (G.countSystemSolution γ N) N

/-- Unfolding the shares of a count vector. -/
lemma countSystemShares_eq (γ m0 N : G.ProdFun) :
    G.countSystemShares γ m0 N = G.shareAtCounts γ m0 (G.countSystemSolution γ N) N := rfl

namespace Corpus

variable {G} {s : V}

/-! ### The data support -/

open Classical in
/-- **The data support** of a corpus: at a visited rule the productions with a positive count; at
an unvisited rule every production. -/
noncomputable def dataSupport (c : G.Corpus s) : ∀ R, Finset (G.Production R) :=
  fun R => if c.IsVisited R then Finset.univ.filter fun p => 0 < c.count R p else Finset.univ

/-- At a visited rule the data support is the observed productions. -/
lemma mem_dataSupport_of_visited (c : G.Corpus s) {R : V} (hR : c.IsVisited R) (p : G.Production R)
    :
    p ∈ c.dataSupport R ↔ 0 < c.count R p := by
  simp only [dataSupport, if_pos hR, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At an unvisited rule the data support is every production. -/
lemma mem_dataSupport_of_not_visited (c : G.Corpus s) {R : V} (hR : ¬ c.IsVisited R)
    (p : G.Production R) : p ∈ c.dataSupport R := by
  simp only [dataSupport, if_neg hR, Finset.mem_univ]

/-! ### The plug-in estimate -/

/-- **The plug-in estimate** `m̂^pl := 𝔪_{Γ̂^pl}[cnt]` of a corpus at a charge `γ` and base shares
`m⁰`: the shares of the corpus counts. -/
noncomputable def plugInEstimate (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  G.countSystemShares γ m0 c.count

/-! ### The pooled estimate -/

/-- **The pooled estimate** `m̂^loc := 𝔪_Γ̂[cnt]` of a corpus at a charge `γ` and base shares `m⁰`:
the share map at counts read at the pooled subtree charge. -/
noncomputable def pooledEstimate (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  G.shareAtCounts γ m0 (c.pooledCharge γ) c.count

/-- At a visited rule the pooled estimate is
`n_R·cnt(p)·Γ̂(p) / Σ_q cnt(q)·Γ̂(q)`, with `Γ̂(·)` the pooled production charges. -/
lemma pooledEstimate_of_visited (c : G.Corpus s) (γ m0 : G.ProdFun) {R : V} (hR : c.IsVisited R)
    (p : G.Production R) :
    c.pooledEstimate γ m0 R p =
      (G.n R : ℝ) * c.count R p * c.pooledProdCharge γ R p /
        ∑ q : G.Production R, c.count R q * c.pooledProdCharge γ R q :=
  G.shareAtCounts_of_pos γ m0 _ c.count hR p

/-! ### Readings on the cut skeleton -/

/-- **The plug-in estimate on the cut skeleton**: the shares of the corpus counts computed by the
count system and the share map of the cut skeleton (in-component references only), at the charge `γ`
of the cut pricing. -/
noncomputable def cutPlugInEstimate (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  (Condensation.cutGraph G).countSystemShares γ m0 c.count

/-- **The pooled estimate on the cut skeleton**: the share map at counts of the cut skeleton, read
at the pooled piece charge, at the charge `γ` of the cut pricing. -/
noncomputable def cutPooledEstimate (c : G.Corpus s) (γ m0 : G.ProdFun) : G.ProdFun :=
  (Condensation.cutGraph G).shareAtCounts γ m0 (c.piecePooledCharge γ) c.count

/-! ### Pseudo-shares of a corpus -/

/-- **The pseudo-share estimate** of a corpus: the pseudo-shares of an estimate `m̂` (either
estimate, or a cut reading) toward the base `m⁰`, with the corpus rule counts and masses `α`. -/
noncomputable def pseudoEstimate (c : G.Corpus s) (α : V → ℝ) (mhat m0 : G.ProdFun) : G.ProdFun :=
  G.pseudoShares c.ruleCount α mhat m0

/-- Unfolding the pseudo-share estimate. -/
lemma pseudoEstimate_eq (c : G.Corpus s) (α : V → ℝ) (mhat m0 : G.ProdFun) :
    c.pseudoEstimate α mhat m0 = G.pseudoShares c.ruleCount α mhat m0 := rfl

end Corpus

open Filter Topology in
/-- The tempered logits in shifted form: at a production where `m` and `m⁰` are positive, the
tempered logit minus a constant `c/T` is `log m⁰ + (log (m/m⁰) − c)/T`. -/
lemma temperLogits_sub_div {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    {m0 m : G.ProdFun} {R : V} {p : G.Production R} (h0 : (0 : ℝ) < m0 R p) (h : (0 : ℝ) < m R p)
    (T c : ℝ) : G.temperLogits m0 T m R p - c / T = Real.log (m0 R p) + (Real.log (m R p / m0 R p) -
    c) / T := by
  rw [temperLogits_apply, Real.log_div h.ne' h0.ne']
  ring

/-- **Pseudo-shares are a share vector**: a per-rule mixture of a closed share vector and a share
vector, with nonnegative counts and positive masses. -/
theorem isShareVector_pseudoShares {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {k α : V → ℝ} (hk : ∀ (R : V), (0 : ℝ) ≤ k R)
    (hα : ∀ (R : V), (0 : ℝ) < α R) {mhat m0 : G.ProdFun} (hmhat : G.IsClosedShare mhat)
    (hm0 : G.IsShareVector m0) : G.IsShareVector (G.pseudoShares k α mhat m0) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · rw [pseudoShares_apply]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (hk R) (hmhat.1 R p))
      (mul_pos (hα R) (hm0.1 R p))) (add_pos_of_nonneg_of_pos (hk R) (hα R))
  · simp only [pseudoShares_apply]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmhat.2 R, hm0.2 R, ← add_mul]
    exact mul_div_cancel_left₀ _ (add_pos_of_nonneg_of_pos (hk R) (hα R)).ne'

end Skeleton

open Matrix PricedGrammars.Skeleton in
/-- **The retirement margin is at most `t^{|V|}`** for `t ∈ [0, 1]`. -/
theorem ResetChainWitness.retirementMargin_le_pow (V : Type*) [Fintype V] {t : ℝ}
    (ht0 : (0 : ℝ) ≤ t) (ht1 : t ≤ (1 : ℝ)) : PricedGrammars.retirementMargin V t ≤ t ^
    Fintype.card V := by
  rw [retirementMargin_eq]
  have hx0 : 0 ≤ t ^ Fintype.card V := pow_nonneg ht0 _
  have hx1 : t ^ Fintype.card V ≤ 1 := pow_le_one₀ ht0 ht1
  have := Real.self_le_rpow_of_le_one (sub_nonneg.2 hx1) (by linarith)
    (Nat.cast_inv_le_one (Fintype.card V))
  linarith

/-- The exponential of a tempered logit at positive base and shares is
`m⁰ · (m/m⁰)^{1/T}`. -/
lemma Skeleton.exp_temperLogits {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {m0 m : G.ProdFun} {R : V} {p : G.Production R}
    (h0 : (0 : ℝ) < m0 R p) (h : (0 : ℝ) < m R p) (T : ℝ) : Real.exp (G.temperLogits m0 T m R p) =
    m0 R p * (m R p / m0 R p) ^ ((1 : ℝ) / T) := by
  rw [temperLogits_apply, Real.exp_add, Real.exp_log h0, Real.rpow_def_of_pos (div_pos h h0),
    Real.log_div h.ne' h0.ne']
  ring_nf

end PricedGrammars
