/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger

/-!
# The derivation divergence as a visit-weighted ledger of row divergences

Let `P` be proper subcritical rows (zeros allowed) and `Q` strictly positive rows on the same
skeleton. The Kullback–Leibler divergence of the derivation law of `P` from that of `Q`, from a
start `s`, is the sum `KL_s(P ‖ Q) = Σ_τ P(τ)·(ln P(τ) − ln Q(τ))` over the derivations from `s`.
This file shows that the series converges absolutely and that its value is the visit-weighted
total of the row divergences,

`KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)`,

with `v^P_s = treeLawVisitation P s` the tree-law visitation of `P` (the Neumann solve of `M_Pᵀ` at
`e_s`). At proper strictly positive `Q` it is nonnegative, and it vanishes exactly when `P` and `Q`
agree on every rule `P` visits from `s`.

## Main results

* `Skeleton.summable_prob_mul_log_ratio` — the derivation series of the divergence is
  summable.
* `Skeleton.treeDivergence_eq_sum_treeLawVisitation` — the visit-weighted ledger.
* `Skeleton.treeDivergence_nonneg` — the divergence is nonnegative.
* `Skeleton.treeDivergence_eq_zero_iff_of_treeLawVisitation` — it vanishes exactly when the rows
  agree on every visited rule.
* `Skeleton.summable_prob_mul_log_ratio_of_isDrawnRows`,
  `Skeleton.treeDivergence_eq_sum_treeLawVisitation_of_isDrawnRows`,
  `Skeleton.treeDivergence_nonneg_of_isDrawnRows`,
  `Skeleton.treeDivergence_eq_zero_iff_of_isDrawnRows` — the divergence ledger at drawn rows.
* `Skeleton.summable_prob_mul_log_ratio_of_drawnTriple`,
  `Skeleton.treeDivergence_eq_sum_treeLawVisitation_of_drawnTriple`,
  `Skeleton.treeDivergence_nonneg_of_drawnTriple`,
  `Skeleton.treeDivergence_eq_zero_iff_of_drawnTriple` — the ledger when `P` is proper subcritical
  (the pricing of a mask, for one) and `Q` the rows of a drawn pricing triple.

## Modeling decisions

* **Rows, not priced grammars.** Both laws are row assignments; a pricing output, the drawn rows
  of a cut pricing and the pricing of a mask (rows with zeros) all enter as rows.
* **Zeros in the averaged law.** A derivation that applies a production of zero `P`-probability
  has `P(τ) = 0` and contributes `0`; no strict positivity of `P` is assumed.

## Scope

The second law is strictly positive throughout. A second law with zeros is not treated: the
real-valued divergence here does not record a derivation that `P` reaches and `Q` does not.

## Tags

Kullback–Leibler divergence, derivation law, tree-law visitation, ledger
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The divergence series converges.** At proper subcritical rows `P` (zeros allowed) and
strictly positive rows `Q`, the series `Σ_τ P(τ)·(ln P(τ) − ln Q(τ))` over the derivations from
`s` is summable: each term is a finite combination of production counts weighted by `P(τ)`, and
every production has a finite expected count. -/
theorem summable_prob_mul_log_ratio {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hQ : G.IsPositiveLaw Q) (s : V) :
    Summable fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q)) := by
  have hcountfin : ∀ (T : V) (q : G.Production T),
      ExpectedCounts.expCount G (fun w : G.Derivation s =>
        DerivationLaw.derivMass (ResidualLedger.lawOf G P) w) q ≠ ⊤ :=
    fun T q => ne_top_of_le_ne_top
      (CriticalVisits.expVisits_ne_top hP.1 hP.2 hsub s T)
      (ExpectedCounts.expCount_le_expVisits G _ q)
  have hsum : Summable fun τ : G.Derivation s =>
      ∑ e : Σ T : V, G.Production T,
        (ResidualLedger.treeProb G P τ * (ResidualLedger.prodCount G e.2 τ : ℝ))
          * Real.log (P e.1 e.2 / Q e.1 e.2) :=
    summable_sum fun e _ =>
      (VisitKL.summable_treeProb_mul_prodCount hP.1 hP.2 e.2
        (hcountfin e.1 e.2)).mul_right _
  refine hsum.congr fun τ => ?_
  rw [EntropyLedger.prob_eq_treeProb, EntropyLedger.prob_eq_treeProb]
  exact (VisitKL.treeProb_mul_log_ratio hQ τ).symm

/-- **The visit-weighted ledger.** At proper subcritical rows `P` (zeros allowed) and strictly
positive rows `Q`, `KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)`. -/
theorem treeDivergence_eq_sum_treeLawVisitation {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hQ : G.IsPositiveLaw Q) (s : V) :
    VisitKL.treeDivergence G s P Q = ∑ R, G.treeLawVisitation P s R * VisitKL.rowKL G P Q R := by
  rw [DerivationLaw.treeDivergence_eq_sum_visits_mul G hP.1 hP.2 hQ hsub s,
    EntropyLedger.visits_eq_neumannSolve_single G hP hsub s]
  rfl

/-- **The divergence is nonnegative** at proper subcritical `P` and proper strictly positive `Q`:
every visit weight and every row divergence is nonnegative. -/
theorem treeDivergence_nonneg {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (s : V) :
    0 ≤ VisitKL.treeDivergence G s P Q := by
  rw [treeDivergence_eq_sum_treeLawVisitation hP hsub hQpos s]
  exact Finset.sum_nonneg fun R _ => mul_nonneg (treeLawVisitation_nonneg hP.1 s R)
    (DivergenceRigidity.rowKL_nonneg hP hQ hQpos R)

/-- **The divergence vanishes exactly on agreement where `P` visits.** At proper subcritical `P`
and proper strictly positive `Q`, `KL_s(P ‖ Q) = 0` if and only if `P(·|R) = Q(·|R)` at every
rule with `v^P_s(R) > 0`. -/
theorem treeDivergence_eq_zero_iff_of_treeLawVisitation {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (s : V) :
    VisitKL.treeDivergence G s P Q = 0 ↔
      ∀ R : V, 0 < G.treeLawVisitation P s R → ∀ p : G.Production R, P R p = Q R p := by
  rw [treeDivergence_eq_sum_treeLawVisitation hP hsub hQpos s]
  have hterm : ∀ R : V, 0 ≤ G.treeLawVisitation P s R * VisitKL.rowKL G P Q R := fun R =>
    mul_nonneg (treeLawVisitation_nonneg hP.1 s R) (DivergenceRigidity.rowKL_nonneg hP hQ hQpos R)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun R _ => hterm R]
  constructor
  · intro h R hv p
    have h0 := h R (Finset.mem_univ R)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hv.ne'
    · exact DivergenceRigidity.eq_of_rowKL_eq_zero hP hQ hQpos h1 p
  · intro h R _
    rcases (treeLawVisitation_nonneg hP.1 s R).lt_or_eq with hv | hv
    · have hrow : VisitKL.rowKL G P Q R = VisitKL.rowKL G P P R := by
        unfold VisitKL.rowKL
        exact Finset.sum_congr rfl fun p _ => by rw [h R hv p]
      rw [hrow, VisitKL.rowKL_self, mul_zero]
    · rw [← hv, zero_mul]

section

open Filter Topology Matrix

/-- **The divergence series converges at drawn rows.** At drawn rows `P` and `Q`, the series
`Σ_τ P(τ)·(ln P(τ) − ln Q(τ))` over the derivations from `s` is summable. -/
theorem summable_prob_mul_log_ratio_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) :=
  summable_prob_mul_log_ratio (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- **The visit-weighted ledger at drawn rows.** At drawn rows `P` and `Q`, the divergence from `s`
of the derivation law of `P` from that of `Q` is `Σ_R v^P_s(R)·KL_R(P ‖ Q)`, with `v^P_s` the
tree-law visitation of `P` from `s`. -/
theorem treeDivergence_eq_sum_treeLawVisitation_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq
    V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) :
    PricedGrammars.VisitKL.treeDivergence G s P Q = ∑ R, G.treeLawVisitation P s R *
    PricedGrammars.VisitKL.rowKL G P Q R :=
  treeDivergence_eq_sum_treeLawVisitation (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- **The divergence is nonnegative at drawn rows.** At drawn rows `P` and `Q`, the divergence from
`s` of the derivation law of `P` from that of `Q` is nonnegative. -/
theorem treeDivergence_nonneg_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : (0 : ℝ) ≤
    PricedGrammars.VisitKL.treeDivergence G s P Q :=
  treeDivergence_nonneg (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP)
    (Skeleton.isProperLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- **At drawn rows the divergence vanishes exactly on agreement where `P` visits.** At drawn rows
`P` and `Q`, the divergence from `s` of the derivation law of `P` from that of `Q` is zero if and
only if `P(·|R) = Q(·|R)` at every rule `R` with tree-law visitation `v^P_s(R) > 0`. -/
theorem treeDivergence_eq_zero_iff_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) :
    PricedGrammars.VisitKL.treeDivergence G s P Q = (0 : ℝ) ↔ ∀ (R : V), (0 : ℝ) <
    G.treeLawVisitation P s R → ∀ (p : G.Production R), P R p = Q R p :=
  treeDivergence_eq_zero_iff_of_treeLawVisitation (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- **The divergence series converges against a drawn triple.** At proper subcritical rows `P`
(zeros allowed) and rows `Q` priced from a drawn triple, the series `Σ_τ P(τ)·(ln P(τ) − ln Q(τ))`
over the derivations from `s` is summable. -/
theorem summable_prob_mul_log_ratio_of_drawnTriple {P Q m : G.ProdFun}
    {Γ : V → ℝ} {Γp : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : (∃ P' : G.PricedGrammar,
        P'.output = Q ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧ P'.prodSolvedCharge = Γp) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = Γp)
    (s : V) :
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) :=
  summable_prob_mul_log_ratio hPp hPs
    (Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ)) s

/-- **The visit-weighted ledger against a drawn triple.** At proper subcritical rows `P` (zeros
allowed) and rows `Q` priced from a drawn triple, the divergence from `s` of the derivation law of
`P` from that of `Q` is `Σ_R v^P_s(R)·KL_R(P ‖ Q)`, with `v^P_s` the tree-law visitation of `P` from
`s`. -/
theorem treeDivergence_eq_sum_treeLawVisitation_of_drawnTriple
    {P Q m : G.ProdFun} {Γ : V → ℝ} {Γp : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P)
    (hQ : (∃ P' : G.PricedGrammar,
        P'.output = Q ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧ P'.prodSolvedCharge = Γp) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = Γp)
    (s : V) :
    VisitKL.treeDivergence G s P Q = ∑ R, G.treeLawVisitation P s R * VisitKL.rowKL G P Q R :=
  treeDivergence_eq_sum_treeLawVisitation hPp hPs
    (Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ)) s

/-- **The divergence against a drawn triple is nonnegative.** At proper subcritical rows `P` (zeros
allowed) and rows `Q` priced from a drawn triple, the divergence from `s` of the derivation law of
`P` from that of `Q` is nonnegative. -/
theorem treeDivergence_nonneg_of_drawnTriple {P Q m : G.ProdFun}
    {Γ : V → ℝ} {Γp : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : (∃ P' : G.PricedGrammar,
        P'.output = Q ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧ P'.prodSolvedCharge = Γp) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = Γp)
    (s : V) : 0 ≤ VisitKL.treeDivergence G s P Q :=
  treeDivergence_nonneg hPp hPs
    (Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ))
    (Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ)) s

/-- **The divergence against a drawn triple vanishes exactly on agreement where `P` visits.** At
proper subcritical rows `P` (zeros allowed) and rows `Q` priced from a drawn triple, the divergence
from `s` of the derivation law of `P` from that of `Q` is zero if and only if `P(·|R) = Q(·|R)` at
every rule `R` with tree-law visitation `v^P_s(R) > 0`. -/
theorem treeDivergence_eq_zero_iff_of_drawnTriple {P Q m : G.ProdFun}
    {Γ : V → ℝ} {Γp : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : (∃ P' : G.PricedGrammar,
        P'.output = Q ∧ P'.shares = m ∧ P'.solvedCharge = Γ ∧ P'.prodSolvedCharge = Γp) ∨
      ∃ cp : G.CutPricing,
          cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧ cp.prodSolvedCharge = Γp)
    (s : V) :
    VisitKL.treeDivergence G s P Q = 0 ↔
      ∀ R : V, 0 < G.treeLawVisitation P s R → ∀ p : G.Production R, P R p = Q R p :=
  treeDivergence_eq_zero_iff_of_treeLawVisitation hPp hPs
    (Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ))
    (Skeleton.isPositiveLaw_of_isDrawnRows (isDrawnRows_of_drawnTriple hQ)) s

end

end Skeleton

end PricedGrammars
