/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.Finishing

/-!
# Flows with given rows and the expected uses of a law on a countable skeleton

A count vector `N ≥ 0` on productions *has rows `Q`* (a law) when `N(p) = N(R)·Q(p|R)` at every
production, `N(R) = Σ_p N(p)` its rule mass. Such a vector conserves flow with root mass `𝟙_s`
exactly when its rule masses solve the visitation equation `n = 𝟙_s + M_Qᵀ n`; so, finite, it is
`(Gr_Q(s, ·) + ϰ)·Q` with `ϰ` in the invariant-measure cone `𝒩_∞(Q)`, and conversely every such
vector conserves flow. A law's expected uses (under the law of the derivation tree, at every law; on
finished derivations, at a law that finishes from `s`) are `Gr_Q(s, ·)·Q`, the least of these: where
`Gr_Q(s, ·)` is finite, a flow with `ϰ ≠ 0` (a flow with no root mass) is no law's expected uses.
The module states when a vector with given rows is a law's expected uses, under both readings, and
proves that on a linear productive skeleton, at strictly positive rows, a finite total forces
leastness and finishing.

## Main results

* `PricedGrammars.CountableSkeleton.conservesFlow_mul_rows_iff` — `n·Q` conserves flow with root
  mass `𝟙_s` iff `n = 𝟙_s + M_Qᵀ n`; any law.
* `PricedGrammars.CountableSkeleton.exists_mem_invariantMeasureCone_eq_treeLawVisitation_add_mul` —
  a flow-conserving vector with rows `Q` and finite rule masses is `(Gr_Q(s, ·) + ϰ)·Q`,
  `ϰ ∈ 𝒩_∞(Q)`; `PricedGrammars.CountableSkeleton.conservesFlow_treeLawVisitation_add_mul` — each
  such vector conserves flow.
* `PricedGrammars.CountableSkeleton.not_forall_treeLawExpectedUses_eq_treeLawVisitation_add_mul`,
  `CountableSkeleton.not_forall_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul`
  — when `Gr_Q(s, ·)` is finite and `ϰ ≠ 0`, `(Gr_Q(s, ·) + ϰ)·Q` is the expected uses of no law
  under the tree law, and of no law finishing from `s` on finished derivations.
* `PricedGrammars.CountableSkeleton.exists_treeLawExpectedUses_eq_iff` — under the tree law, a
  vector with rows `Q` and finite rule masses is some law's expected uses iff its rule masses are
  the tree-law visitation of `Q` (flow conservation follows).
* `PricedGrammars.CountableSkeleton.exists_tsum_derivMass_mul_useCount_eq_iff` — on finished
  derivations, a vector with rows `Q` and finite nonzero rule masses is the expected uses of a law
  finishing from `s` iff it conserves flow with root mass `𝟙_s`, `Q` finishes from `s`, and its
  rule masses are the least solution, the tree-law visitation of `Q`.
* `PricedGrammars.CountableSkeleton.ruleMass_eq_treeLawVisitation_of_tsum_ruleMass_ne_top` — on a
  productive skeleton with at most one reference per production, a flow-conserving vector with
  strictly positive rows `Q` and finite total is `Gr_Q(s, ·)·Q`, and `Q` finishes from `s`.

## Modeling decisions

* **Rows are given, not formed.** A count vector enters through the law whose rows it has; the
  module never forms a row from counts. Where a statement quantifies over laws whose uses are `N`,
  those laws are the existential's, and the module proves they agree with `Q` where `N` lives.
* **Two readings of a statement on expected uses.** `treeLawExpectedUses` (`Gr_Q(s, ·)·Q`) is the
  expectation under
  the law of the derivation tree at every law (`lintegral_tsum_uses_eq_treeLawExpectedUses`); the
  finished reading `Σ_τ Q(τ)·N_p(τ)` agrees with it at a law that finishes from `s`
  (`tsum_derivMass_mul_useCount_eq`). The finished form of the characterisation keeps finishing
  as a condition; the tree-law form does not need it.
* Values lie in `[0, ∞]`; finiteness of the rule masses is a hypothesis where it is used.

## Scope

* The finished-reading characterisation is stated for laws finishing from `s`; the finished sums
  of a law that does not finish are not characterised here.
* The linear statement needs a productive skeleton, strictly positive rows and a finite total:
  without productivity or positivity a circulation on rules no derivation enters is a finite
  flow-conserving vector with `ϰ ≠ 0`
  (`CountableSkeleton.UnreachedCirculationWitness.loop_counterexample`,
  `CountableSkeleton.UnreachedCirculationWitness.exit_counterexample`); without a finite total a
  flow with no root mass on an infinite chain is one
  (`CountableSkeleton.RootlessFlowWitness.conservesFlow_flow`). On branching skeletons the
  corresponding statement is not proved here.

## Tags

flow conservation, expected uses, invariant measure, tree-law visitation, count vector, countable
skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Vectors with given rows -/

/-- The counted inflow of `n·Q` is `M_Qᵀ n`. -/
theorem countInflow_mul_rows (Q : ∀ R, G.Production R → ℝ≥0∞) (n : V → ℝ≥0∞) :
    G.countInflow (fun R p => n R * Q R p) = (G.meanMatrix Q).transpose • n := by
  funext R
  simp only [countInflow, meanMatrix_apply, NonnegKernel.smul_apply,
    NonnegKernel.transpose_apply]
  refine tsum_congr fun T => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun q => by ring

/-- **A vector with rows `Q` conserves flow iff its rule masses solve the visitation equation**:
`n·Q` conserves flow with root mass `𝟙_s` iff `n = 𝟙_s + M_Qᵀ n`. -/
theorem conservesFlow_mul_rows_iff [DecidableEq V] (Q : G.ProperLaw) (n : V → ℝ≥0∞) (s : V) :
    G.ConservesFlow (fun R p => n R * Q.rows R p) (Pi.single s 1) ↔
      n = Pi.single s 1 + (G.meanMatrix Q.rows).transpose • n := by
  rw [ConservesFlow, funext (ruleMass_expectedUses Q n), countInflow_mul_rows, funext_iff]
  rfl

/-- A vector with rows `Q` is `n·Q` for its rule masses `n`. -/
theorem eq_ruleMass_mul_rows {Q : G.ProperLaw} {N : ∀ R, G.Production R → ℝ≥0∞}
    (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p) :
    N = fun R p => G.ruleMass N R * Q.rows R p :=
  funext fun R => funext fun p => hN R p

/-- **Every flow-conserving vector with rows `Q` is `(Gr_Q(s, ·) + ϰ)·Q`**: if `N` has rows `Q`,
finite rule masses and conserves flow with root mass `𝟙_s`, then `N = (Gr_Q(s, ·) + ϰ)·Q` for some
`ϰ ∈ 𝒩_∞(Q)`. -/
theorem exists_mem_invariantMeasureCone_eq_treeLawVisitation_add_mul [DecidableEq V] {Q :
    G.ProperLaw}
    {s : V} {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hfin : ∀ R, G.ruleMass N R ≠ ⊤) (hc : G.ConservesFlow N (Pi.single s 1)) :
    ∃ ϰ ∈ G.invariantMeasureCone Q.rows,
      ∀ R p, N R p = (G.treeLawVisitation Q.rows s R + ϰ R) * Q.rows R p := by
  rw [eq_ruleMass_mul_rows hN, conservesFlow_mul_rows_iff] at hc
  obtain ⟨ϰ, hϰ, heq⟩ := exists_mem_invariantMeasureCone_eq_treeLawVisitation_add hc hfin
  exact ⟨ϰ, hϰ, fun R p => by rw [hN R p, heq]; rfl⟩

/-- **Every `(Gr_Q(s, ·) + ϰ)·Q` conserves flow** with root mass `𝟙_s`, `ϰ ∈ 𝒩_∞(Q)`. -/
theorem conservesFlow_treeLawVisitation_add_mul [DecidableEq V] {Q : G.ProperLaw} {s : V}
    {ϰ : V → ℝ≥0∞} (hϰ : ϰ ∈ G.invariantMeasureCone Q.rows) :
    G.ConservesFlow (fun R p => (G.treeLawVisitation Q.rows s R + ϰ R) * Q.rows R p)
      (Pi.single s 1) :=
  (conservesFlow_mul_rows_iff Q (G.treeLawVisitation Q.rows s + ϰ) s).2
    (treeLawVisitation_add_eq_single_add hϰ)

/-! ### A flow with no root mass is no law's uses -/

/-- **A flow with no root mass is no law's expected uses under the tree law**: if `Gr_Q(s, ·)` is
finite and `ϰ ∈ 𝒩_∞(Q)` is nonzero, no law `Q'` has expected uses `(Gr_Q(s, ·) + ϰ)·Q`. -/
theorem not_forall_treeLawExpectedUses_eq_treeLawVisitation_add_mul {Q Q' : G.ProperLaw} {s : V}
    {ϰ : V → ℝ≥0∞} (hϰ : ϰ ∈ G.invariantMeasureCone Q.rows) (hϰ0 : ϰ ≠ 0)
    (hv : ∀ R, G.treeLawVisitation Q.rows s R ≠ ⊤) :
    ¬ ∀ R p, G.treeLawExpectedUses Q'.rows s R p = (G.treeLawVisitation Q.rows s R + ϰ R) * Q.rows R
        p
        := by
  intro h
  have heq := eq_treeLawVisitation_of_treeLawExpectedUses_eq_mul
    (n := G.treeLawVisitation Q.rows s + ϰ) (fun R => ENNReal.add_ne_top.2 ⟨hv R, hϰ.2 R⟩) h
  refine hϰ0 (funext fun R => ?_)
  have hR := congrFun heq R
  rw [Pi.add_apply] at hR
  exact (ENNReal.add_right_inj (hv R)).1 (hR.trans (add_zero _).symm)

/-- **A flow with no root mass is no finishing law's expected uses on finished derivations**: if
`Gr_Q(s, ·)` is finite and `ϰ ∈ 𝒩_∞(Q)` is nonzero, no law `Q'` that finishes from `s` has finished
expected uses `(Gr_Q(s, ·) + ϰ)·Q`. -/
theorem not_forall_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul {Q Q' : G.ProperLaw}
    {s : V} (hq : G.extinctionVector Q'.rows s = 1) {ϰ : V → ℝ≥0∞}
    (hϰ : ϰ ∈ G.invariantMeasureCone Q.rows) (hϰ0 : ϰ ≠ 0)
    (hv : ∀ R, G.treeLawVisitation Q.rows s R ≠ ⊤) :
    ¬ ∀ R (p : G.Production R), ∑' τ : G.Derivation s, G.derivMass Q'.rows τ * τ.useCount p =
      (G.treeLawVisitation Q.rows s R + ϰ R) * Q.rows R p := fun h =>
  not_forall_treeLawExpectedUses_eq_treeLawVisitation_add_mul hϰ hϰ0 hv fun R p =>
    (tsum_derivMass_mul_useCount_eq Q' hq p).symm.trans (h R p)

/-! ### When a vector with given rows is a law's uses -/

/-- **A law's uses are its rows times the rule masses**: if a law's expected uses are a vector
with rows `Q` and finite nonzero rule masses, the law's rows are `Q`. -/
theorem rows_eq_of_treeLawExpectedUses_eq {Q Q' : G.ProperLaw} {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hpos : ∀ R, G.ruleMass N R ≠ 0) (hfin : ∀ R, G.ruleMass N R ≠ ⊤)
    (h : ∀ R p, G.treeLawExpectedUses Q'.rows s R p = N R p) : Q'.rows = Q.rows := by
  have hv : ∀ R, G.treeLawVisitation Q'.rows s R = G.ruleMass N R := fun R => by
    rw [ruleMass_apply, ← tsum_congr (h R)]
    simp only [treeLawExpectedUses_apply]
    rw [ENNReal.tsum_mul_left, Q'.tsum_rows, mul_one]
  funext R p
  have := h R p
  rw [treeLawExpectedUses_apply, hv, hN R p] at this
  exact (ENNReal.mul_right_inj (hpos R) (hfin R)).1 this

/-- **Under the tree law, a vector with rows `Q` is a law's expected uses iff its rule masses are
the tree-law visitation of `Q`**; flow conservation with root mass `𝟙_s` then holds. The rule masses
of the vector are finite; no finishing is assumed. -/
theorem exists_treeLawExpectedUses_eq_iff [DecidableEq V] {Q : G.ProperLaw} {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hfin : ∀ R, G.ruleMass N R ≠ ⊤) :
    (∃ Q' : G.ProperLaw, ∀ R p, G.treeLawExpectedUses Q'.rows s R p = N R p) ↔
      G.ConservesFlow N (Pi.single s 1) ∧ G.ruleMass N = G.treeLawVisitation Q.rows s := by
  constructor
  · rintro ⟨Q', h⟩
    have hv : G.ruleMass N = G.treeLawVisitation Q.rows s :=
      eq_treeLawVisitation_of_treeLawExpectedUses_eq_mul hfin fun R p => (h R p).trans (hN R p)
    refine ⟨?_, hv⟩
    rw [eq_ruleMass_mul_rows hN, conservesFlow_mul_rows_iff, hv]
    exact treeLawVisitation_eq_single_add Q.rows s
  · rintro ⟨-, hv⟩
    exact ⟨Q, fun R p => by rw [treeLawExpectedUses_apply, hN R p, hv]⟩

/-- **On finished derivations, a vector with rows `Q` is the expected uses of a law finishing
from `s` iff** (i) it conserves flow with root mass `𝟙_s`, (ii) `Q` finishes from `s`, and (iii)
its rule masses are the least solution of its visitation equation, the tree-law visitation of `Q`;
for a vector with finite nonzero rule masses. -/
theorem exists_tsum_derivMass_mul_useCount_eq_iff [DecidableEq V] {Q : G.ProperLaw} {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hpos : ∀ R, G.ruleMass N R ≠ 0) (hfin : ∀ R, G.ruleMass N R ≠ ⊤) :
    (∃ Q' : G.ProperLaw, G.extinctionVector Q'.rows s = 1 ∧
        ∀ R (p : G.Production R),
          ∑' τ : G.Derivation s, G.derivMass Q'.rows τ * τ.useCount p = N R p) ↔
      G.ConservesFlow N (Pi.single s 1) ∧ G.extinctionVector Q.rows s = 1 ∧
        G.ruleMass N = G.treeLawVisitation Q.rows s := by
  constructor
  · rintro ⟨Q', hq, h⟩
    have h' : ∀ R p, G.treeLawExpectedUses Q'.rows s R p = N R p := fun R p =>
      (tsum_derivMass_mul_useCount_eq Q' hq p).symm.trans (h R p)
    have hrows := rows_eq_of_treeLawExpectedUses_eq hN hpos hfin h'
    obtain ⟨hc, hv⟩ := (exists_treeLawExpectedUses_eq_iff hN hfin).1 ⟨Q', h'⟩
    exact ⟨hc, hrows ▸ hq, hv⟩
  · rintro ⟨-, hq, hv⟩
    exact ⟨Q, hq, fun R p => by
      rw [tsum_derivMass_mul_useCount_eq Q hq, treeLawExpectedUses_apply, hN R p, hv]⟩

/-! ### Linear skeletons: a finite total forces leastness and finishing -/

/-- The row sum of the mean matrix at a rule is the row's mean number of references. -/
theorem tsum_meanMatrix_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (S : V) :
    ∑' R, G.meanMatrix Q S R = ∑' p, Q S p * (G.refCount p : ℝ≥0∞) := by
  simp only [meanMatrix_apply]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [ENNReal.tsum_mul_left, refCount, Finsupp.degree_apply, Nat.cast_sum,
    tsum_eq_sum (s := (G.mult S p).support) fun R hR => by
      rw [Finsupp.notMem_support_iff.mp hR, Nat.cast_zero]]

/-- **On a linear productive skeleton a finite total forces leastness and finishing**: if every
production has at most one reference, every rule is productive, the law `Q` is strictly positive,
and `N` has rows `Q`, conserves flow with root mass `𝟙_s` and has finite total `Σ_R N(R)`, then its
rule masses are the tree-law visitation of `Q` and `Q` finishes from `s`. -/
theorem ruleMass_eq_treeLawVisitation_of_tsum_ruleMass_ne_top [DecidableEq V] (hprod : G.Productive)
    (hlin : G.RefsBoundedBy 1) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hc : G.ConservesFlow N (Pi.single s 1)) (htot : ∑' R, G.ruleMass N R ≠ ⊤) :
    G.ruleMass N = G.treeLawVisitation Q.rows s ∧ G.extinctionVector Q.rows s = 1 := by
  set n := G.ruleMass N with hn
  set M := G.meanMatrix Q.rows with hM
  have hfin : ∀ R, n R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top htot (ENNReal.le_tsum (f := n) R)
  rw [eq_ruleMass_mul_rows hN, conservesFlow_mul_rows_iff] at hc
  obtain ⟨ϰ, hϰ, heq⟩ := exists_mem_invariantMeasureCone_eq_treeLawVisitation_add hc hfin
  have hϰn : ϰ ≤ n := fun R => by rw [hn, heq]; exact le_add_self
  have hϰtot : ∑' R, ϰ R ≠ ⊤ := ne_top_of_le_ne_top htot (ENNReal.tsum_le_tsum hϰn)
  -- the row sums of `M` are at most one
  have hrow : ∀ S, ∑' R, M S R ≤ 1 := fun S => by
    rw [hM, tsum_meanMatrix_apply, ← Q.tsum_rows S]
    refine ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' ?_
    exact_mod_cast hlin S p
  -- the total of `ϰ` is preserved by `M`
  have htotal : ∑' S, ϰ S * ∑' R, M S R = ∑' S, ϰ S := by
    conv_rhs => rw [← hϰ.1]
    simp only [NonnegKernel.smul_apply, NonnegKernel.transpose_apply]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun S => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun R => mul_comm _ _
  -- where `ϰ` lives, every production has a reference
  have hnt : ∀ S, ϰ S ≠ 0 → ∀ p : G.Production S, 1 ≤ G.refCount p := by
    intro S hS p
    by_contra hp
    have hp0 : G.refCount p = 0 := by omega
    have hlt : ∑' R, M S R < 1 := by
      rw [hM, tsum_meanMatrix_apply, ← Q.tsum_rows S]
      refine ENNReal.tsum_lt_tsum (i := p) ?_ (fun q => mul_le_of_le_one_right' ?_) ?_
      · rw [← tsum_meanMatrix_apply]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (hrow S)
      · exact_mod_cast hlin S q
      · rw [hp0, Nat.cast_zero, mul_zero]
        exact hQ S p
    have hlt' : ∑' S, ϰ S * ∑' R, M S R < ∑' S, ϰ S := by
      refine ENNReal.tsum_lt_tsum (i := S) ?_ (fun T => mul_le_of_le_one_right' (hrow T)) ?_
      · exact ne_top_of_le_ne_top hϰtot
          (ENNReal.tsum_le_tsum fun T => mul_le_of_le_one_right' (hrow T))
      · calc ϰ S * ∑' R, M S R < ϰ S * 1 :=
              ENNReal.mul_lt_mul_right hS (hϰ.2 S) hlt
          _ = ϰ S := mul_one _
    exact hlt'.ne htotal
  -- no productive rule carries `ϰ`
  have hzero : ∀ S, G.IsProductive S → ϰ S = 0 := by
    intro S hS
    induction hS with
    | step p h ih =>
      rename_i S
      by_contra hS0
      obtain ⟨T, hT⟩ : ∃ T, G.mult S p T ≠ 0 := by
        by_contra hall
        push Not at hall
        have : G.refCount p = 0 := by
          rw [refCount, Finsupp.degree_apply, Finset.sum_eq_zero fun T _ => hall T]
        have := hnt S hS0 p
        omega
      have hT0 := ih T hT
      have hle : M S T * ϰ S ≤ ϰ T := by
        conv_rhs => rw [← hϰ.1]
        rw [NonnegKernel.smul_apply]
        exact ENNReal.le_tsum (f := fun S' => M.transpose T S' * ϰ S') S
      rw [hT0, nonpos_iff_eq_zero, mul_eq_zero] at hle
      rcases hle with hle | hle
      · have : Q.rows S p * (G.mult S p T : ℝ≥0∞) ≤ M S T := by
          rw [hM, meanMatrix_apply]
          exact ENNReal.le_tsum (f := fun q => Q.rows S q * (G.mult S q T : ℝ≥0∞)) p
        rw [hle, nonpos_iff_eq_zero, mul_eq_zero] at this
        rcases this with h1 | h1
        · exact (hQ S p).ne' h1
        · exact hT (by exact_mod_cast h1)
      · exact hS0 hle
  have hϰ0 : ϰ = 0 := funext fun S => hzero S (hprod S)
  have hnv : n = G.treeLawVisitation Q.rows s := by rw [hn, heq, hϰ0, add_zero]
  refine ⟨hnv, extinctionVector_eq_one_of_expectedSize_ne_top Q ?_⟩
  have hsize : G.expectedSize Q.rows s = ∑' R, G.treeLawVisitation Q.rows s R := by
    rw [expectedSize, potential_eq_tsum_treeLawVisitation_mul]
    simp
  rw [hsize, ← hnv]
  exact htot

end CountableSkeleton

end PricedGrammars
