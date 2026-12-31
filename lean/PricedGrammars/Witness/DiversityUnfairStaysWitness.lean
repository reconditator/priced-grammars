/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversitySingleRule
import PricedGrammars.Diversity.DiversityTicket

/-!
# Two stays of different multiplicity break level fairness: the witness `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a`

On the one-rule skeleton `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a` (every cost zero), computed at the Diversity
base: the component of `A` is `{A}`, cyclic, with nothing below it; the base solved charge
`Γ̄_D(A)` solves `3/Γ̄ = 1/(1 + Γ̄) + 1/(1 + 2Γ̄) + 1`, that is the cubic `2Γ̄³ − 6Γ̄ − 3 = 0`, and
lies in `(1.94, 1.945)`; and the two derivations with one stay, `A → ⟨A⟩, A → a` and
`A → ⟨A⟩⟨A⟩, A → a, A → a`, have different base probabilities, in the ratio
`3(1 + 2Γ̄_D(A))/(Γ̄_D(A)(1 + Γ̄_D(A)))`, which lies in `[2.56, 2.57)`.

It shows that the equal-factor condition of the level-fairness criterion
`Skeleton.diversityBase_levelFair_iff` cannot be dropped: stays of different in-component
multiplicity have different factors here.

## Main definitions

* `Skeleton.UnfairStaysWitness.unfairStays` — the skeleton `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a`.

## Main results

* `Skeleton.UnfairStaysWitness.unfairStays_cubic` — `2Γ̄_D(A)³ − 6Γ̄_D(A) − 3 = 0`.
* `Skeleton.UnfairStaysWitness.unfairStays_solvedCharge_bounds` —
  `1.94 < Γ̄_D(A) < 1.945`.
* `Skeleton.UnfairStaysWitness.unfairStays_not_isAcyclicComponent` — the component of `A` is
  cyclic (it is `{A}`, with nothing cyclic strictly below, by
  `Condensation.component_eq_singleton_of_fin_one` and
  `Condensation.isAcyclicStrictlyBelow_of_fin_one`).
* `Skeleton.UnfairStaysWitness.unfairStays_exists_stayCount_eq_one_prob_ratio` — the two
  one-stay derivations with their applications, their stay counts, distinct base probabilities,
  the exact ratio and its interval.

## Modeling decisions

* **Pricing coordinates only.** The probabilities are the rows of the Diversity base (Diversity
  field, equal shares), `Γ̄_D(A)/(3Γ̄_D(p))` with `Γ̄_D(⟨A⟩) = 1 + Γ̄_D(A)`,
  `Γ̄_D(⟨A⟩⟨A⟩) = 1 + 2Γ̄_D(A)` and `Γ̄_D(a) = 1`; the solved charge is identified only through
  the fixed-point equation of the base, cleared of denominators.
* **The root as an interval.** The root is located by sign changes of the cubic at rational points,
  and the decimal ratio is stated as an interval.
* **Derivations named by their applications.** The applications are a multiset, so the repeated
  exit of the second derivation is counted twice.

## Scope

One explicit skeleton: a witness that a single-rule cyclic component with two stays of different
in-component multiplicity is not level fair at the Diversity base. Nothing general is claimed here.

## Tags

witness, Diversity base, level fairness, cubic
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace UnfairStaysWitness

/-- The skeleton `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a`: one rule; production `0` is the stay `⟨A⟩`,
production `1` the stay `⟨A⟩⟨A⟩`, production `2` the exit `a`. -/
abbrev unfairStays : Skeleton (Fin 1) where
  Production := fun _ => Fin 3
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p.val = 0 then 1 else if p.val = 1 then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The skeleton `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a` is productive. -/
theorem unfairStays_productive : unfairStays.Productive := fun _ =>
  .step (2 : Fin 3) fun _ h => absurd rfl h

/-- **The fixed-point equation of the Diversity base of `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a`, cleared of
denominators**: `2Γ̄_D(A)³ − 6Γ̄_D(A) − 3 = 0`. -/
theorem unfairStays_cubic :
    2 * unfairStays.diversityBase.solvedCharge 0 ^ 3 -
      6 * unfairStays.diversityBase.solvedCharge 0 - 3 = 0 := by
  have h := unfairStays.diversityBase_solvedCharge_mul_sum_inv_of_fin_one
    unfairStays_productive 0
  have hΓ := (unfairStays.diversityChargedLfp_isNonnegFixedPoint_and_pos
    unfairStays_productive unfairStays.diversityExportVector_pos
    unfairStays.isShareVector_equalShares.1).2 0
  rw [← diversityBase_solvedCharge] at hΓ
  change _ * ∑ p : Fin 3, _ = _ at h
  rw [Fin.sum_univ_three] at h
  have hn : (unfairStays.n 0 : ℝ) = 3 := by simp [Skeleton.n]
  rw [hn] at h
  set Γ := unfairStays.diversityBase.solvedCharge 0
  simp at h
  field_simp at h
  nlinarith

/-- **The solved charge of `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a` at the Diversity base lies in `(1.94, 1.945)`**,
by the sign changes of the cubic. -/
theorem unfairStays_solvedCharge_bounds :
    1.94 < unfairStays.diversityBase.solvedCharge 0 ∧
      unfairStays.diversityBase.solvedCharge 0 < 1.945 := by
  have hΓ := (unfairStays.diversityChargedLfp_isNonnegFixedPoint_and_pos
    unfairStays_productive unfairStays.diversityExportVector_pos
    unfairStays.isShareVector_equalShares.1).2 0
  rw [← diversityBase_solvedCharge] at hΓ
  have h := unfairStays_cubic
  set Γ := unfairStays.diversityBase.solvedCharge 0
  constructor
  · by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [mul_pos hΓ hΓ, mul_nonneg hΓ.le (sub_nonneg.2 hc)]
  · by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [mul_pos hΓ hΓ, mul_nonneg hΓ.le (sub_nonneg.2 hc)]

/-- The component of `A` in `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a` is cyclic: the stays reference `A` from `A`. -/
theorem unfairStays_not_isAcyclicComponent :
    ¬ Condensation.IsAcyclicComponent unfairStays 0 :=
  (Condensation.not_isAcyclicComponent_iff_of_fin_one _ 0).2 ⟨(0 : Fin 3), by simp⟩

/-- **Two stays of different multiplicity break level fairness.** On `A → ⟨A⟩ | ⟨A⟩⟨A⟩ | a`, the
derivations `A → ⟨A⟩, A → a` and `A → ⟨A⟩⟨A⟩, A → a, A → a`, one stay each, have different base
probabilities, in the ratio `3(1 + 2Γ̄_D(A))/(Γ̄_D(A)(1 + Γ̄_D(A)))`, which lies in
`[2.56, 2.57)`. -/
theorem unfairStays_exists_stayCount_eq_one_prob_ratio :
    ∃ τ₁ τ₂ : unfairStays.Derivation 0,
      τ₁.uses = {⟨0, 0⟩, ⟨0, 2⟩} ∧ τ₂.uses = {⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩} ∧
      unfairStays.stayCount τ₁ = 1 ∧ unfairStays.stayCount τ₂ = 1 ∧
      τ₁.prob unfairStays.diversityBase.rows ≠ τ₂.prob unfairStays.diversityBase.rows ∧
      τ₁.prob unfairStays.diversityBase.rows / τ₂.prob unfairStays.diversityBase.rows =
        3 * (1 + 2 * unfairStays.diversityBase.solvedCharge 0) /
          (unfairStays.diversityBase.solvedCharge 0 *
            (1 + unfairStays.diversityBase.solvedCharge 0)) ∧
      2.56 ≤ τ₁.prob unfairStays.diversityBase.rows / τ₂.prob unfairStays.diversityBase.rows ∧
      τ₁.prob unfairStays.diversityBase.rows / τ₂.prob unfairStays.diversityBase.rows < 2.57 := by
  classical
  have hΓ := (unfairStays.diversityChargedLfp_isNonnegFixedPoint_and_pos
    unfairStays_productive unfairStays.diversityExportVector_pos
    unfairStays.isShareVector_equalShares.1).2 0
  rw [← diversityBase_solvedCharge] at hΓ
  obtain ⟨hlo, hhi⟩ := unfairStays_solvedCharge_bounds
  have hexit : ∀ (S : Fin 1) U, unfairStays.mult S (2 : Fin 3) U = 0 := fun _ _ => rfl
  let e : ∀ S : Fin 1, unfairStays.Derivation S := fun S =>
    childlessDeriv (G := unfairStays) (2 : Fin 3) (hexit S)
  have he_uses : ∀ S, (e S).uses = {⟨S, 2⟩} := fun S =>
    Derivation.uses_node_of_mult_eq_zero _ (hexit S) _
  have he_stay : ∀ S, unfairStays.stayCount (e S) = 0 := fun S => by
    have : IsEmpty (Σ U : Fin 1, Fin (unfairStays.mult S (2 : Fin 3) U)) :=
      ⟨fun c => (Fin.cast (hexit S c.1) c.2).elim0⟩
    rw [show e S = .node (2 : Fin 3) _ from rfl, stayCount_node, Finset.univ_eq_empty,
      Finset.sum_empty, if_neg (by rw [Condensation.isStay_iff_of_fin_one]; simp)]
    rfl
  have he_prob : ∀ (Q : unfairStays.ProdFun) S, (e S).prob Q = Q S 2 := fun Q S =>
    prob_childlessDeriv Q _ (hexit S)
  have hcount : ∀ p : unfairStays.Production 0, unfairStays.mult 0 p 0 ≠ 0 →
      unfairStays.stayCount (.node p fun S _ => e S) = 1 := by
    intro p hp
    rw [stayCount_node, if_pos ((Condensation.isStay_iff_of_fin_one _ _ _).2 hp),
      Finset.sum_eq_zero fun c _ => by simp [he_stay]]
    rfl
  have hn : (unfairStays.n 0 : ℝ) = 3 := by simp [Skeleton.n]
  have hr : ∀ p : unfairStays.Production 0, unfairStays.diversityBase.rows 0 p =
      unfairStays.diversityBase.solvedCharge 0 /
        (3 * (1 + (unfairStays.mult 0 p 0 : ℝ) * unfairStays.diversityBase.solvedCharge 0)) :=
    fun p => by
      rw [← diversityBase_prodSolvedCharge_of_fin_one, diversityBase_rows, diversityRows_apply,
        hn]
      change 1 * _ / _ = _
      rw [one_mul]
      rfl
  set Γ := unfairStays.diversityBase.solvedCharge 0
  have hP₁ : (Derivation.node (0 : unfairStays.Production 0) fun S _ => e S).prob
      unfairStays.diversityBase.rows = Γ / (3 * (1 + Γ)) * (Γ / 3) := by
    rw [Derivation.prob_node_const, Fin.prod_univ_one, he_prob, hr, hr]
    norm_num
  have hP₂ : (Derivation.node (1 : unfairStays.Production 0) fun S _ => e S).prob
      unfairStays.diversityBase.rows = Γ / (3 * (1 + 2 * Γ)) * (Γ / 3) ^ 2 := by
    rw [Derivation.prob_node_const, Fin.prod_univ_one, he_prob, hr, hr]
    norm_num
  have hratio : Γ / (3 * (1 + Γ)) * (Γ / 3) / (Γ / (3 * (1 + 2 * Γ)) * (Γ / 3) ^ 2) =
      3 * (1 + 2 * Γ) / (Γ * (1 + Γ)) := by
    field_simp
  refine ⟨.node (0 : unfairStays.Production 0) fun S _ => e S,
    .node (1 : unfairStays.Production 0) fun S _ => e S,
    ?_, ?_, hcount 0 (by simp), hcount 1 (by simp), ?_, ?_, ?_, ?_⟩
  · rw [Derivation.uses_node_const]
    simp [he_uses]
  · rw [Derivation.uses_node_const]
    simp [he_uses]
    rfl
  · rw [hP₁, hP₂]
    intro h
    rw [h, div_self (by positivity), eq_div_iff (by positivity)] at hratio
    nlinarith
  · rw [hP₁, hP₂, hratio]
  · rw [hP₁, hP₂, hratio, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hP₁, hP₂, hratio, div_lt_iff₀ (by positivity)]
    nlinarith

end UnfairStaysWitness

end Skeleton

end PricedGrammars
