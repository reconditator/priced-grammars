/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.CountSystem
import PricedGrammars.Classical.NonnegMatrix.VisitationAnyStart
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.NeumannVisits
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.VisitationIteration
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# Expected visits and expected applications are the Neumann series of the mean matrix

At proper rows `Q` whose mean matrix `M = M_Q` has spectral radius below one, the derivation measure
from a start `s` is the derivation law of the rows, and the two counts read on a derivation — how
many of its nodes carry a rule `R`, and how often a production `p` of `R` is applied — have
finite expectations `v_s(R)` and `t_s(p)` with

```text
v_s = Σ_{k ≥ 0} (Mᵀ)^k 𝟙_s,     t_s(p) = v_s(R)·Q(p|R).
```

The vector `v_s` is therefore the Neumann solve of `Mᵀ` at the one-hot source `𝟙_s`: it solves
`v = 𝟙_s + Mᵀ·v`, it is the ONLY real solution of that system, the series converges to it, and
the iteration `v ← 𝟙_s + Mᵀ·v` reaches it from every initialisation.

## Main results

* `VisitationNeumann.visitCount_cast`, `VisitationNeumann.useCount_cast` — the multiset readings
  of the two counts are the `derivVisits` and `derivProductionCount`.
* `VisitationNeumann.lintegral_visitCount_eq_ofReal`,
  `VisitationNeumann.lintegral_useCount_eq_ofReal` — the two lower integrals in closed form, with
  finiteness (`lintegral_visitCount_ne_top`, `lintegral_useCount_ne_top`) as an immediate reading.
* `VisitationNeumann.expectedVisits_eq_neumannSolve` — `v_s = neumannSolve Mᵀ 𝟙_s`.
* `VisitationNeumann.expectedVisits_eq_single_add_transpose`,
  `VisitationNeumann.eq_expectedVisits_of_affine`,
  `VisitationNeumann.hasSum_transpose_pow_single`,
  `VisitationNeumann.tendsto_expectedVisits_iter` — the affine system, its uniqueness, the
  convergent series and the convergence of the iteration from every initialisation.
* `VisitationNeumann.expectedUses_eq_expectedVisits_mul` — `t_s(p) = v_s(R)·Q(p|R)`.
* `VisitationNeumann.expectedVisits_eq_meanTreeLawVisitation` — at a priced grammar on a skeleton,
  the tree-law visitation `meanTreeLawVisitation` names the vector.
* `EntropyLedger.meanTreeLawVisitation_eq_visits` — the tree-law visitation of a priced
  grammar is the visitation of its output law.
* `VisitationNeumann.lintegral_visitCount_ne_top_of_pricedGrammar`,
  `VisitationNeumann.expectedVisits_eq_single_add_transpose_of_pricedGrammar`,
  `VisitationNeumann.eq_expectedVisits_of_affine_of_pricedGrammar`,
  `VisitationNeumann.hasSum_transpose_pow_single_of_pricedGrammar`,
  `VisitationNeumann.tendsto_expectedVisits_iter_of_pricedGrammar`,
  `VisitationNeumann.expectedUses_eq_of_pricedGrammar` — the visit counts of a priced grammar on a
  skeleton: finite, the Neumann solve of the transposed mean matrix at the start, and
  the applications of a production as visits times the priced row.
* The same statements at the drawn rows of a cut pricing, with
  `VisitationNeumann.expectedVisits_eq_neumannSolve_of_cutPricing`.
* `VisitationNeumann.visitCount_node`, `VisitationNeumann.visitCount_eq_zero_of_not_reach` — the
  visits of a rule at a node are the root's plus the children's; a derivation from a rule that
  cannot reach `R₀` never visits it.
* `VisitationNeumann.visitCount_node_pos_iff` — a rule occurs in a derivation with root rule `R`
  iff it is `R` or it occurs in some child.
* `VisitationNeumann.prob_mask_target` — on a grammar, setting to zero the rows of
  the productions of `R₀` keeps the likelihood of a derivation that avoids `R₀` and makes it zero
  otherwise, for any row assignment.

## Modeling decisions

* **Rows are data.** Every expectation is at a row assignment `Q` that the caller supplies, with
  its properness and the spectral bound on its own mean matrix as hypotheses. No row is
  reweighted, tilted, mixed, floored or renormalised anywhere in this file, and the priced
  reading is the same statement at the pricing output of a priced grammar, whose solved-charge
  vector is the from-zero solve of its own charge and shares. The masking identity
  `prob_mask_target` reads the likelihood of a derivation at the row assignment whose rows at the
  productions of `R₀` are zero; it is an identity between likelihoods, not a law of the grammar.
* **Counts are multiset counts.** `visitCount` counts EVERY node carrying a rule, leaves
  included; `useCount` counts application nodes only. They are identified here with the recursive
  counts and hence with the `ℝ≥0∞`-valued derivation statistics.
* **Expectations in `ℝ≥0∞`, values over the reals.** The `expectedVisits` and
  `expectedUses` are `toReal` of lower integrals, so they carry the junk value `0` where the
  integral is infinite or the measure is the junk zero measure. Both junk branches are excluded
  here by the finiteness statement, which is proved, not assumed.
* **The series, not an inverse.** The tree-law visitation vector is named by `Matrix.neumannSolve`,
  the entrywise series; uniqueness and the convergence of the iteration are obtained from entrywise
  summability of the powers, never by inverting `1 − Mᵀ`.

## Scope

The hypotheses of the expectation results are exactly properness of the rows and a spectral radius
below one for their own mean matrix; the node-count, reachability and masking identities carry only
the hypotheses in their statements; the priced reading needs no spectral hypothesis, since the
output of a priced grammar is subcritical
(`PricedGrammars.Skeleton.PricedGrammar.isSubcriticalLaw_output`). Nothing here bounds the
visitation quantitatively, measures entropy, treats supercritical or critical rows (where the
derivation measure is the junk zero measure), or says anything about laws that are not row
assignments of the skeleton.

## Tags

visitation, Neumann series, mean matrix, derivation measure, expected counts, skeleton
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open MeasureTheory Matrix Filter

namespace PricedGrammars

namespace VisitationNeumann

open PricedGrammars.Skeleton PricedGrammars.DerivationLaw

/-! ### The two counts of a derivation -/

section Counts

variable {V : Type*} [Fintype V] {G : Skeleton V}

open scoped Classical in
/-- The number of applications of a production in a derivation, read as a multiset count, is the
recursive count. -/
theorem useCount_eq {T : V} (q : G.Production T) {R : V} (τ : G.Derivation R) :
    τ.useCount ⟨T, q⟩ = ResidualLedger.prodCount G q τ := by
  induction τ with
  | @node R' p ch ih =>
      rw [Skeleton.Derivation.useCount, Skeleton.Derivation.uses_node,
        Multiset.count_cons, Multiset.count_sum', ResidualLedger.prodCount, add_comm]
      congr 1
      · by_cases hp : (⟨R', p⟩ : Σ U : V, G.Production U) = ⟨T, q⟩
        · rw [if_pos hp, if_pos hp.symm]
        · rw [if_neg hp, if_neg (fun h => hp h.symm)]
      · exact Finset.sum_congr rfl fun (c : Σ S : V, Fin (G.mult R' p S)) _ => ih c.1 c.2

variable [DecidableEq V]

/-- The number of nodes of a derivation carrying a rule, read as a multiset count, is the
recursive count. -/
theorem visitCount_eq (S : V) {R : V} (τ : G.Derivation R) :
    τ.visitCount S = ResidualLedger.visitCount G S τ := by
  induction τ with
  | @node R' p ch ih =>
      rw [Skeleton.Derivation.visitCount, Skeleton.Derivation.labels_node,
        Multiset.count_cons, Multiset.count_sum', ResidualLedger.visitCount, add_comm]
      congr 1
      · split_ifs <;> rfl
      · exact Finset.sum_congr rfl fun (c : Σ S : V, Fin (G.mult R' p S)) _ => ih c.1 c.2

/-- The node count of a rule is the `ℝ≥0∞`-valued visit statistic of the derivation. -/
theorem visitCount_cast (S : V) {R : V} (τ : G.Derivation R) :
    (τ.visitCount S : ℝ≥0∞) = DerivationLaw.derivVisits G τ S := by
  rw [visitCount_eq, ResidualLedger.visitCount_cast]

/-- The application count of a production is the `ℝ≥0∞`-valued production statistic of
the derivation. -/
theorem useCount_cast {T : V} (q : G.Production T) {R : V} (τ : G.Derivation R) :
    (τ.useCount ⟨T, q⟩ : ℝ≥0∞) = DerivationLaw.derivProductionCount G q τ := by
  rw [useCount_eq, ResidualLedger.prodCount_cast]

end Counts

/-! ### The two expectations at proper subcritical rows -/

section Law

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

variable {Q : G.ProdFun}

/-- **The expected node count of a rule, in closed form.** At proper rows with a subcritical mean
matrix the lower integral of the node count of `R` over derivations from `s` is the `R`
coordinate of the Neumann solve of the transposed mean matrix at the one-hot source `𝟙_s`. -/
theorem lintegral_visitCount_eq_ofReal (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s R : V) :
    ∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure Q hQ s
      = ENNReal.ofReal (Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R) := by
  have hL : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) :=
    DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) hsub
  have hM : G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ)) = G.meanMatrix Q := by
    rw [Skeleton.rowsLaw_eq_ofAssignment G hQ]
    exact DerivationLaw.meanMatrix_ofAssignment
  have hsum : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  have hhs : HasSum
      (fun k => (G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ)) ^ k) s R)
      (Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R) := by
    rw [hM, Matrix.neumannSolve_transpose_single_apply]
    exact (hsum s R).hasSum
  rw [G.derivationMeasure_of_isSubcritical Q hQ s hL,
    show (fun τ : G.Derivation s => ((τ.visitCount R : ℕ) : ℝ≥0∞))
      = fun τ => DerivationLaw.derivVisits G τ R from funext fun τ => visitCount_cast R τ,
    PMF.lintegral_toMeasure]
  exact DerivationLaw.expect_derivVisits_ofReal _ hL s R hhs

/-- **Finiteness of the expected node count.** Here `Q` is proper and subcritical. -/
theorem lintegral_visitCount_ne_top (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s R : V) : ∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure Q hQ s ≠ ⊤ := by
  rw [lintegral_visitCount_eq_ofReal G hQ hsub s R]
  exact ENNReal.ofReal_ne_top

/-- **The expected node count of a rule.** `v_s = Σ_k (Mᵀ)^k 𝟙_s`, coordinatewise. Here `Q` is
proper and subcritical. -/
theorem expectedVisits_eq_neumannSolve (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) :
    (fun R => G.expectedVisits Q hQ s R)
      = Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) := by
  funext R
  rw [G.expectedVisits_eq Q hQ s R, lintegral_visitCount_eq_ofReal G hQ hsub s R,
    ENNReal.toReal_ofReal
      (Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ.1) s R)]

/-- **The expected application count of a production, in closed form.** Here `Q` is proper and
subcritical. -/
theorem lintegral_useCount_eq_ofReal (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) {R : V} (p : G.Production R) :
    ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s
      = ENNReal.ofReal (Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R * Q R p) := by
  have hL : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) :=
    DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) hsub
  have hM : G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ)) = G.meanMatrix Q := by
    rw [Skeleton.rowsLaw_eq_ofAssignment G hQ]
    exact DerivationLaw.meanMatrix_ofAssignment
  have hsum : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  have hnn : 0 ≤ Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R :=
    Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ.1) s R
  have hhs : HasSum
      (fun k => (G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ)) ^ k) s R)
      (Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R) := by
    rw [hM, Matrix.neumannSolve_transpose_single_apply]
    exact (hsum s R).hasSum
  have hedge : (G.rowsLaw Q hQ).productionLaw R p = ENNReal.ofReal (Q R p) := by
    rw [Skeleton.rowsLaw_eq_ofAssignment G hQ]
    exact DerivationLaw.productionLaw_ofAssignment p
  rw [G.derivationMeasure_of_isSubcritical Q hQ s hL,
    show (fun τ : G.Derivation s => ((τ.useCount ⟨R, p⟩ : ℕ) : ℝ≥0∞))
      = fun τ => DerivationLaw.derivProductionCount G p τ from
        funext fun τ => useCount_cast p τ,
    PMF.lintegral_toMeasure,
    DerivationLaw.expect_derivProductionCount (G.rowsLaw Q hQ) hL p s,
    DerivationLaw.expect_derivVisits_ofReal _ hL s R hhs, hedge,
    ← ENNReal.ofReal_mul hnn]

/-- **Finiteness of the expected application count.** Here `Q` is proper and subcritical. -/
theorem lintegral_useCount_ne_top (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) {R : V} (p : G.Production R) :
    ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s ≠ ⊤ := by
  rw [lintegral_useCount_eq_ofReal G hQ hsub s p]
  exact ENNReal.ofReal_ne_top

/-- **The expected application count factors through the visits.** A production of `R` is applied,
in expectation, as often as `R` is visited times the probability its row gives the production. Here
`Q` is proper and subcritical. -/
theorem expectedUses_eq_expectedVisits_mul (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) {R : V} (p : G.Production R) :
    G.expectedUses Q hQ s p = G.expectedVisits Q hQ s R * Q R p := by
  have hnn : 0 ≤ Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R :=
    Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ.1) s R
  have hv : G.expectedVisits Q hQ s R
      = Matrix.neumannSolve (G.meanMatrix Q)ᵀ (Pi.single s 1) R :=
    congrFun (expectedVisits_eq_neumannSolve G hQ hsub s) R
  rw [G.expectedUses_eq Q hQ s p, lintegral_useCount_eq_ofReal G hQ hsub s p,
    ENNReal.toReal_ofReal (mul_nonneg hnn (hQ.1 R p)), hv]

/-- **The visitation vector solves the transposed affine system** `v = 𝟙_s + Mᵀ·v`. Here `Q` is
proper and subcritical. -/
theorem expectedVisits_eq_single_add_transpose (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    (fun R => G.expectedVisits Q hQ s R)
      = (Pi.single s 1 : V → ℝ)
        + (G.meanMatrix Q)ᵀ *ᵥ fun R => G.expectedVisits Q hQ s R := by
  rw [expectedVisits_eq_neumannSolve G hQ hsub s]
  exact Matrix.neumannSolve_eq
    (Matrix.summable_transpose_pow_entry fun i j =>
      Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j) _

/-- **Uniqueness.** Every real solution of `v = 𝟙_s + Mᵀ·v` is the visitation vector. Here `Q` is
proper and subcritical. -/
theorem eq_expectedVisits_of_affine (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V)
    (x : V → ℝ) (hx : x = (Pi.single s 1 : V → ℝ) + (G.meanMatrix Q)ᵀ *ᵥ x) :
    x = fun R => G.expectedVisits Q hQ s R :=
  (Matrix.eq_neumannSolve
    (Matrix.summable_transpose_pow_entry fun i j =>
      Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j) hx).trans
    (expectedVisits_eq_neumannSolve G hQ hsub s).symm

/-- **The series converges to the visitation vector.** Here `Q` is proper and subcritical. -/
theorem hasSum_transpose_pow_single (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    HasSum (fun k : ℕ => ((G.meanMatrix Q)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (fun R => G.expectedVisits Q hQ s R) := by
  rw [expectedVisits_eq_neumannSolve G hQ hsub s, Pi.hasSum]
  exact fun R => (Matrix.summable_pow_mulVec_of_summable_apply
    (Matrix.summable_transpose_pow_entry fun i j =>
      Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j) _ R).hasSum

/-- **The visitation iteration.** `v ← 𝟙_s + Mᵀ·v` converges to the visitation vector from every
initialisation. Here `Q` is proper and subcritical. -/
theorem tendsto_expectedVisits_iter (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V)
    (x₀ : V → ℝ) :
    Tendsto (fun t : ℕ =>
        (fun x => (Pi.single s 1 : V → ℝ) + (G.meanMatrix Q)ᵀ *ᵥ x)^[t] x₀) atTop
      (𝓝 fun R => G.expectedVisits Q hQ s R) := by
  rw [expectedVisits_eq_neumannSolve G hQ hsub s, tendsto_pi_nhds]
  exact fun i => Matrix.tendsto_iterate_affine_transpose_of_summable
    (fun a b => Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub a b)
    (Pi.single s 1) x₀ i


end Law

/-! ### The reading at a priced grammar -/

section Priced

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The visitation of a priced grammar is its pricing-coordinate visitation.** On a skeleton, the
visitation vector of the derivation law of a priced grammar from `s` is the tree-law visitation
`meanTreeLawVisitation` of its charge and shares. -/
theorem expectedVisits_eq_meanTreeLawVisitation (P : G.PricedGrammar) (s : V) :
    (fun R => P.expectedVisits s R) = G.meanTreeLawVisitation P.charge P.shares s :=
  (expectedVisits_eq_neumannSolve G P.output_isProperLaw
    (P.isSubcriticalLaw_output) s).trans
    (Skeleton.meanTreeLawVisitation_eq_neumannSolve G P s).symm

end Priced

/-! ### Visits at a node, unreachable rules and masked rows -/

section Mask

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- The number of visits of `R₀` in a derivation with root production `p`: one for the root when
it is `R₀`, plus the visits in the children. -/
theorem visitCount_node (R₀ : V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).visitCount R₀ =
      (if R₀ = R then 1 else 0) +
        ∑ o : Σ U, Fin (G.mult R p U), (ch o.1 o.2).visitCount R₀ := by
  simp only [VisitationNeumann.visitCount_eq]
  rw [ResidualLedger.visitCount]
  congr

variable {G} in
/-- A rule occurs in a derivation with root production `p` of `R` iff it is `R` or it occurs in
some child. -/
theorem visitCount_node_pos_iff (r : V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    0 < (Derivation.node p ch).visitCount r ↔
      R = r ∨ ∃ x : Σ S, Fin (G.mult R p S), 0 < (ch x.1 x.2).visitCount r := by
  rw [visitCount_node, Nat.pos_iff_ne_zero, Ne, Nat.add_eq_zero_iff,
    Finset.sum_eq_zero_iff, not_and_or]
  simp only [Finset.mem_univ, true_implies, not_forall, Nat.pos_iff_ne_zero]
  refine or_congr ?_ Iff.rfl
  by_cases h : r = R
  · simp [h]
  · simp [h, Ne.symm h]

/-- A derivation from a rule that cannot reach `R₀` never visits `R₀`. -/
theorem visitCount_eq_zero_of_not_reach (R₀ : V) {S : V} (τ : G.Derivation S) :
    ¬ G.Reach S R₀ → τ.visitCount R₀ = 0 := by
  induction τ with
  | @node S p ch ih =>
    intro hS
    rw [visitCount_node]
    have h1 : R₀ ≠ S := by
      rintro rfl
      exact hS CountFlow.UsedReaches.refl
    rw [if_neg h1, zero_add]
    refine Finset.sum_eq_zero fun o _ => ih o.1 o.2 fun h => hS ?_
    exact CountFlow.UsedReaches.trans
      (G.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl p
        (Fin.pos o.2).ne') h

/-- **Masking the target's productions** keeps the probability of the derivations that avoid the
target and kills the others. -/
theorem prob_mask_target (P : G.ProdFun) (R₀ : V) {R : V}
    (τ : G.Derivation R) :
    τ.prob (fun T p => if T = R₀ then 0 else P T p) =
      if τ.visitCount R₀ = 0 then τ.prob P else 0 := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.prob_node, Derivation.prob_node, visitCount_node]
    simp_rw [ih]
    rw [Finset.prod_ite_zero]
    by_cases hR : R = R₀
    · subst hR
      simp
    · simp only [hR, Ne.symm hR, if_false, zero_add, Finset.sum_eq_zero_iff, Finset.mem_univ,
        true_implies, mul_ite, mul_zero]

end Mask

end VisitationNeumann

/-! ### The tree-law visitation is the visitation of the output law -/

namespace EntropyLedger

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Priced

variable [DecidableEq V] (G) (P : G.PricedGrammar)

/-- **The tree-law visitation of a priced grammar is the visitation of its output law.**
-/
theorem meanTreeLawVisitation_eq_visits (s R : V) :
    G.meanTreeLawVisitation P.charge P.shares s R = CriticalVisits.visits G P.output s R := by
  have hsub : G.IsSubcriticalLaw P.output := P.isSubcriticalLaw_output
  rw [Skeleton.meanTreeLawVisitation_eq_neumannSolve G P s,
    CriticalVisits.visits_eq_neumannSolve_transpose P.output_isProperLaw.1
      P.output_isProperLaw.2 hsub s, Pi.single_one_eq_ite s]
  rfl

end Priced

end EntropyLedger

/-- **Positive visiting probability is positive expected visits.** Under proper subcritical rows,
the law from `s` gives positive mass to the derivations visiting `R` exactly when the expected
number of visits of `R` is positive. -/
theorem Skeleton.measure_visit_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) : (0 : ENNReal) < (G.derivationMeasure Q hQ s : Set
    (G.Derivation s) → ENNReal) {τ | (0 : ℕ) <
    PricedGrammars.Skeleton.Derivation.visitCount R τ} ↔ (0 : ℝ) < G.expectedVisits
    Q hQ s R := by
  have hfin := VisitationNeumann.lintegral_visitCount_ne_top G hQ hsub s R
  rw [expectedVisits_eq, ENNReal.toReal_pos_iff]
  constructor
  · intro h
    refine ⟨lt_of_lt_of_le h ?_, lt_top_iff_ne_top.mpr hfin⟩
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete)]
    refine lintegral_mono fun τ => ?_
    by_cases hτ : 0 < τ.visitCount R
    · rw [Set.indicator_of_mem (show τ ∈ {τ : G.Derivation s | 0 < τ.visitCount R} from hτ),
        Pi.one_apply]
      exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hτ.ne')
    · rw [Set.indicator_of_notMem (show τ ∉ {τ : G.Derivation s | 0 < τ.visitCount R} from hτ)]
      exact zero_le
  · rintro ⟨h, -⟩
    by_contra h0
    have hzero : G.derivationMeasure Q hQ s {τ | 0 < τ.visitCount R} = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    have hae : ∀ᵐ τ ∂G.derivationMeasure Q hQ s, (τ.visitCount R : ℝ≥0∞) = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun τ hτ => ?_) hzero
      simp only [Set.mem_ofPred_eq, Nat.cast_eq_zero] at hτ ⊢
      exact Nat.pos_of_ne_zero hτ
    rw [lintegral_congr_ae hae, lintegral_zero] at h
    exact lt_irrefl _ h

/-- **Visits propagate along positive rows.** If `R` has positive expected visits, a production of
`R` with a positive row gives positive expected visits to every rule it references. Here `Q` is
proper and subcritical. -/
theorem Skeleton.expectedVisits_pos_of_row {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s R S : V} (hR : (0 : ℝ) < G.expectedVisits Q hQ s R)
    {p : G.Production R} (hp : (0 : ℝ) < Q R p) (hS : G.mult R p S ≠ (0 : ℕ)) : (0 : ℝ)
        < G.expectedVisits
    Q hQ s S := by
  have h := congrFun (VisitationNeumann.expectedVisits_eq_single_add_transpose G hQ hsub s) S
  have hv : ∀ T, 0 ≤ G.expectedVisits Q hQ s T := fun T => ENNReal.toReal_nonneg
  have hM : ∀ T U, 0 ≤ G.meanMatrix Q T U := G.meanMatrix_nonneg hQ.1
  have hRS : Q R p ≤ G.meanMatrix Q R S := by
    rw [meanMatrix_apply]
    have hmult : (1 : ℝ) ≤ (G.mult R p S : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
    calc Q R p = Q R p * 1 := (mul_one _).symm
      _ ≤ Q R p * (G.mult R p S : ℝ) := mul_le_mul_of_nonneg_left hmult (hQ.1 R p)
      _ ≤ ∑ q : G.Production R, Q R q * (G.mult R q S : ℝ) :=
        Finset.single_le_sum (f := fun q => Q R q * (G.mult R q S : ℝ))
          (fun q _ => mul_nonneg (hQ.1 R q) (Nat.cast_nonneg _)) (Finset.mem_univ p)
  have hsum : G.meanMatrix Q R S * G.expectedVisits Q hQ s R ≤
      ((G.meanMatrix Q).transpose.mulVec fun T => G.expectedVisits Q hQ s T) S := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.single_le_sum (f := fun T => G.meanMatrix Q T S * G.expectedVisits Q hQ s T)
      (fun T _ => mul_nonneg (hM T S) (hv T)) (Finset.mem_univ R)
  have hsingle : (0 : ℝ) ≤ (Pi.single s 1 : V → ℝ) S := by
    by_cases hs : S = s
    · subst hs
      simp
    · simp [hs]
  have hpos : 0 < G.meanMatrix Q R S * G.expectedVisits Q hQ s R :=
    mul_pos (lt_of_lt_of_le hp hRS) hR
  rw [h, Pi.add_apply]
  linarith

/-- The start has positive expected visits: it is the root of every derivation. Here the law `Q` is
proper and subcritical. -/
theorem Skeleton.expectedVisits_start_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) : (0 : ℝ) < G.expectedVisits Q hQ s s := by
  have h := congrFun (VisitationNeumann.expectedVisits_eq_single_add_transpose G hQ hsub s) s
  have hv : ∀ T, 0 ≤ G.expectedVisits Q hQ s T := fun T => ENNReal.toReal_nonneg
  have hM : ∀ T U, 0 ≤ G.meanMatrix Q T U := G.meanMatrix_nonneg hQ.1
  have hsum : 0 ≤ ((G.meanMatrix Q).transpose.mulVec fun T => G.expectedVisits Q hQ s T) s := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun T _ => mul_nonneg (hM T s) (hv T)
  rw [h, Pi.add_apply, Pi.single_eq_same]
  linarith

/-- **Equal laws have equal rows where they visit.** Two proper subcritical assignments with the
same law from `s` agree on every production of every rule of positive expected visits. -/
theorem Skeleton.rows_eq_of_derivationMeasure_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q Q' : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q') (hsub' : G.IsSubcriticalLaw Q') {s : V}
    (h : G.derivationMeasure Q hQ s = G.derivationMeasure Q' hQ' s) {R : V}
    (hR : (0 : ℝ) < G.expectedVisits Q hQ s R) (p : G.Production R) : Q R p = Q' R p := by
  have hv : G.expectedVisits Q' hQ' s R = G.expectedVisits Q hQ s R := by
    rw [expectedVisits_eq, expectedVisits_eq, h]
  have hu : G.expectedUses Q' hQ' s p = G.expectedUses Q hQ s p := by
    rw [expectedUses_eq, expectedUses_eq, h]
  have h1 := VisitationNeumann.expectedUses_eq_expectedVisits_mul G hQ hsub s p
  have h2 := VisitationNeumann.expectedUses_eq_expectedVisits_mul G hQ' hsub' s p
  rw [hu, hv, h1] at h2
  exact mul_left_cancel₀ hR.ne' h2

open Topology in
/-- The counted inflow of `N = x(R)·Q(p|R)` is the transposed mean matrix of `Q` applied to `x`. -/
theorem Skeleton.countInflow_eq_transpose_mulVec {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q N : G.ProdFun} {x : V → ℝ}
    (hmean : ∀ (R : V) (p : G.Production R), N R p = x R * Q R p) (R : V) : G.countInflow N R =
    (G.meanMatrix Q).transpose.mulVec x R := by
  rw [countInflow_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Matrix.transpose_apply, meanMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hmean]
  ring

open Topology in
/-- **Expected uses conserve flow.** On a skeleton, if a nonnegative `N` is the vector
of expected production uses from `s` under a proper subcritical law `Q`, then `N` conserves flow
with root mass `𝟙_s`, and `N(p) = N(R)·Q(p|R)`. -/
theorem Skeleton.conservesFlow_of_lintegral_useCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) {N : G.ProdFun}
    (hN0 : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ N R p)
    (hN : ∀ (R : V) (p : G.Production R), ∫⁻ (τ : G.Derivation s),
      (↑(PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk R p) τ) : ENNReal)
      ∂G.derivationMeasure Q hQ s = ENNReal.ofReal (N R p)) :
    G.ConservesFlow N (Pi.single s (1 : ℝ)) ∧ ∀ (R : V) (p : G.Production R), N R p = G.ruleMass N R
        * Q R
    p := by
  set v := (G.meanMatrix Q).transpose.neumannSolve (Pi.single s 1) with hv
  have hv0 : ∀ R, 0 ≤ v R :=
    Matrix.neumannSolve_transpose_single_nonneg (G.meanMatrix_nonneg hQ.1) s
  have hNv : ∀ R (p : G.Production R), N R p = v R * Q R p := fun R p => by
    have h := (VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p).symm.trans (hN R p)
    exact ((ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hv0 R) (hQ.1 R p)) (hN0 R p)).1 h).symm
  have hmass : ∀ R, G.ruleMass N R = v R := fun R => by
    rw [ruleMass_apply]
    simp only [hNv]
    rw [← Finset.mul_sum, hQ.2 R, mul_one]
  have hbal : v = Pi.single s 1 + (G.meanMatrix Q).transpose.mulVec v :=
    Matrix.neumannSolve_eq (summable_meanMatrix_transpose_pow_entry hsub) _
  refine ⟨⟨hN0, fun R => ?_, fun R => ?_⟩, fun R p => by rw [hmass, hNv]⟩
  · rw [Pi.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [hmass, countInflow_eq_transpose_mulVec hNv R]
    exact congrFun hbal R

open Topology in
/-- **Flow determines expected uses.** If `N` conserves flow with root mass `𝟙_s` and
`N(p) = N(R)·Q(p|R)` for a proper subcritical law `Q`, then `N` is the vector of expected
production uses from `s` under `Q`. -/
theorem Skeleton.lintegral_useCount_of_conservesFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s (1 : ℝ)))
    (hmean : ∀ (R : V) (p : G.Production R), N R p = G.ruleMass N R * Q R p) (R : V) (p :
        G.Production R) : ∫⁻
    (τ : G.Derivation s), (↑(PricedGrammars.Skeleton.Derivation.useCount
    (Sigma.mk R p) τ) : ENNReal) ∂G.derivationMeasure Q hQ s = ENNReal.ofReal (N R p) := by
  have hv : G.ruleMass N = (G.meanMatrix Q).transpose.neumannSolve (Pi.single s 1) := by
    refine Matrix.eq_neumannSolve (summable_meanMatrix_transpose_pow_entry hsub) ?_
    funext T
    rw [Pi.add_apply, hflow.balance T, countInflow_eq_transpose_mulVec hmean T]
  rw [VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p, ← hv, ← hmean]

open PricedGrammars.Skeleton in
/-- **Positive expected visits along the reach.** A proper, strictly positive, subcritical law
visits every rule reachable from the start a positive expected number of times. -/
theorem DivergenceRigidity.expectedVisits_pos_of_reach {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {A : G.ProdFun} (hA : G.IsProperLaw A)
    (hApos : G.IsPositiveLaw A) (hAsub : G.IsSubcriticalLaw A) {s R : V} (h : G.Reach s R) : (0 : ℝ)
    < G.expectedVisits A hA s R := by
  induction h with
  | refl => exact expectedVisits_start_pos hA hAsub s
  | step _ q _ hm ih => exact expectedVisits_pos_of_row hA hAsub ih (hApos _ q) hm

open PricedGrammars.Skeleton in
/-- **The real visit vector is the expected visits** of a proper subcritical law. -/
theorem DivergenceRigidity.visits_eq_expectedVisits {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {A : G.ProdFun} (hA : G.IsProperLaw A)
    (hAsub : G.IsSubcriticalLaw A) (s R : V) : PricedGrammars.CriticalVisits.visits G A s R
    = G.expectedVisits A hA s R := by
  have hfix := CriticalVisits.visits_eq_single_add_transpose hA.1 hA.2 hAsub s
  have hsingle : (fun R => if s = R then (1 : ℝ) else 0) = Pi.single s 1 := by
    funext R
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [hsingle] at hfix
  exact congrFun (VisitationNeumann.eq_expectedVisits_of_affine G hA hAsub s _ hfix) R

open Topology PricedGrammars.Skeleton in
/-- **Finite expected visits at a priced grammar.** For a priced grammar `P` on a skeleton and rules
`s` and `R`, the expected number of nodes at `R` in a derivation from `s`, under the derivation law
of `P`, is finite. -/
theorem VisitationNeumann.lintegral_visitCount_ne_top_of_pricedGrammar {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (P : G.PricedGrammar) (s R : V) : ∫⁻ (τ : G.Derivation s),
    (↑(PricedGrammars.Skeleton.Derivation.visitCount R τ) : ENNReal)
    ∂P.derivationMeasure s ≠ ⊤ :=
  lintegral_visitCount_ne_top G P.output_isProperLaw (P.isSubcriticalLaw_output)
    s R

open Topology PricedGrammars.Skeleton in
/-- **The visits of a priced grammar solve the affine system.** For a priced grammar `P` on a
skeleton and a start `s`, the visit vector `v_s` of `P` satisfies `v_s = 𝟙_s + Mᵀ·v_s`, with `M` the
mean matrix of the output of `P` and `𝟙_s` the indicator of `s`. -/
theorem VisitationNeumann.expectedVisits_eq_single_add_transpose_of_pricedGrammar {V : Type*}
    [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (P : G.PricedGrammar) (s : V) : (fun R ↦ P.expectedVisits s R) = Pi.single s (1 : ℝ) +
    P.meanMat.transpose.mulVec fun R ↦ P.expectedVisits s R :=
  expectedVisits_eq_single_add_transpose G P.output_isProperLaw
    (P.isSubcriticalLaw_output) s

open Topology PricedGrammars.Skeleton in
/-- **The affine system of a priced grammar has one solution.** For a priced grammar `P` on a
skeleton and a start `s`, every real vector `x` with `x = 𝟙_s + Mᵀ·x` is the visit vector of `P`
from `s`, where `M` is the mean matrix of the output of `P` and `𝟙_s` the indicator of `s`. -/
theorem VisitationNeumann.eq_expectedVisits_of_affine_of_pricedGrammar {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (P : G.PricedGrammar) (s : V) (x : V → ℝ)
    (hx : x = Pi.single s (1 : ℝ) + P.meanMat.transpose.mulVec x) : x = fun R ↦ P.expectedVisits s R
        :=
  eq_expectedVisits_of_affine G P.output_isProperLaw (P.isSubcriticalLaw_output)
    s x hx

open Topology PricedGrammars.Skeleton in
/-- **The Neumann series converges to the visits of a priced grammar.** For a priced grammar `P` on
a skeleton and a start `s`, the series `Σ_k (Mᵀ)^k 𝟙_s` has sum the visit vector of `P` from `s`,
where `M` is the mean matrix of the output of `P` and `𝟙_s` the indicator of `s`. -/
theorem VisitationNeumann.hasSum_transpose_pow_single_of_pricedGrammar {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (P : G.PricedGrammar) (s : V) : HasSum (fun k ↦ (P.meanMat.transpose ^ k).mulVec (Pi.single s (1
    : ℝ))) fun R ↦ P.expectedVisits s R :=
  hasSum_transpose_pow_single G P.output_isProperLaw
    (P.isSubcriticalLaw_output) s

open Topology PricedGrammars.Skeleton in
/-- **The affine iteration reaches the visits of a priced grammar from every initial vector.** For a
priced grammar `P` on a skeleton, a start `s` and any real vector `x₀`, the iterates of
`x ↦ 𝟙_s + Mᵀ·x` from `x₀` converge to the visit vector of `P` from `s`, where `M` is the mean
matrix of the output of `P` and `𝟙_s` the indicator of `s`. -/
theorem VisitationNeumann.tendsto_expectedVisits_iter_of_pricedGrammar {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (P : G.PricedGrammar) (s : V) (x₀ : V → ℝ) : Filter.Tendsto (fun t ↦ (fun x ↦ Pi.single s (1 :
    ℝ) + P.meanMat.transpose.mulVec x)^[t] x₀) Filter.atTop (nhds fun R ↦ P.expectedVisits s R) :=
  tendsto_expectedVisits_iter G P.output_isProperLaw (P.isSubcriticalLaw_output)
    s x₀

open Topology PricedGrammars.Skeleton in
/-- At a priced grammar on a skeleton, the expected number of applications of a
production is the expected number of visits to its rule times the priced row. -/
theorem VisitationNeumann.expectedUses_eq_of_pricedGrammar {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (P : G.PricedGrammar) (s : V)
    {R : V} (p : G.Production R) : P.expectedUses s p = P.expectedVisits s R * (P.shares R p *
    P.solvedCharge R / ((↑(G.n R) : ℝ) * P.prodSolvedCharge R p)) :=
  expectedUses_eq_expectedVisits_mul G P.output_isProperLaw
    (P.isSubcriticalLaw_output) s p

open Topology PricedGrammars.Skeleton in
theorem VisitationNeumann.lintegral_visitCount_ne_top_of_cutPricing {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (cp : G.CutPricing) (s R : V) : ∫⁻ (τ : G.Derivation s),
    (↑(PricedGrammars.Skeleton.Derivation.visitCount R τ) : ENNReal)
    ∂G.derivationMeasure cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s ≠ ⊤ :=
  lintegral_visitCount_ne_top G cp.output_isProperLaw (CutPricing.isSubcriticalLaw_drawnRows
      cp)
    s R

open Topology PricedGrammars.Skeleton in
/-- **The visits at the drawn rows of a cut pricing are the Neumann solve.** For a cut pricing on a
skeleton and a start `s`, the expected visits from `s` under its drawn rows are the Neumann solve of
the transposed drawn mean matrix at the indicator `𝟙_s` of `s`. -/
theorem VisitationNeumann.expectedVisits_eq_neumannSolve_of_cutPricing {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (cp : G.CutPricing) (s : V) : (fun R ↦ G.expectedVisits cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R) =
    cp.drawnMean.transpose.neumannSolve (Pi.single s (1 : ℝ)) :=
  expectedVisits_eq_neumannSolve G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s

open Topology PricedGrammars.Skeleton in
theorem VisitationNeumann.expectedVisits_eq_single_add_transpose_of_cutPricing {V : Type*}
    [Fintype V] [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (cp : G.CutPricing) (s : V) : (fun R ↦ G.expectedVisits cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R) = Pi.single s
    (1 : ℝ) + cp.drawnMean.transpose.mulVec fun R ↦ G.expectedVisits cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R :=
  expectedVisits_eq_single_add_transpose G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s

open Topology PricedGrammars.Skeleton in
theorem VisitationNeumann.eq_expectedVisits_of_affine_of_cutPricing {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (cp : G.CutPricing) (s : V) (x : V → ℝ)
    (hx : x = Pi.single s (1 : ℝ) + cp.drawnMean.transpose.mulVec x) : x = fun R ↦ G.expectedVisits
    cp.drawnRows (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R :=
  eq_expectedVisits_of_affine G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s x hx

open Topology PricedGrammars.Skeleton in
theorem VisitationNeumann.hasSum_transpose_pow_single_of_cutPricing {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (cp : G.CutPricing) (s : V) : HasSum (fun k ↦ (cp.drawnMean.transpose ^ k).mulVec (Pi.single s
    (1 : ℝ))) fun R ↦ G.expectedVisits cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R :=
  hasSum_transpose_pow_single G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s

open Topology PricedGrammars.Skeleton in
theorem VisitationNeumann.tendsto_expectedVisits_iter_of_cutPricing {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (cp : G.CutPricing) (s : V) (x₀ : V → ℝ) : Filter.Tendsto (fun t ↦ (fun x ↦ Pi.single s (1 : ℝ)
    + cp.drawnMean.transpose.mulVec x)^[t] x₀) Filter.atTop (nhds fun R ↦ G.expectedVisits
    cp.drawnRows (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R)
        :=
  tendsto_expectedVisits_iter G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s x₀

open Topology PricedGrammars.Skeleton in
/-- At the drawn rows of a cut pricing on a skeleton, the expected number of
applications of a production is the expected number of visits to its rule times the drawn row. -/
theorem VisitationNeumann.expectedUses_eq_of_cutPricing {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (cp : G.CutPricing) (s : V)
    {R : V} (p : G.Production R) : G.expectedUses cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s p =
    G.expectedVisits cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) s R * (cp.shares R
    p * cp.solvedCharge R / ((↑(G.n R) : ℝ) *
    PricedGrammars.Skeleton.PricedGrammar.prodSolvedCharge cp R p)) :=
  expectedUses_eq_expectedVisits_mul G cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) s p

end PricedGrammars
