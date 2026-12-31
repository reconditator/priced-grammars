/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ResidualBoundSolvedCharge
public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
public import PricedGrammars.Countable.RuleTruncationCertificates
public import PricedGrammars.Witness.CountableDoublingOnlyWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Witness.CountableZeroChargeComparisonWitness

/-!
# Uniqueness at infinity, frozen solutions and the rule truncation need a positive charge

On the rule that only doubles, `S → ⟨S⟩⟨S⟩` (`DoublingOnlyWitness.doublingOnly`), at the zero
charge and the share `2`, the charged operator is the identity, so every positive finite constant
is a solved charge (`ZeroChargeComparisonWitness.isSolvedCharge_const`) and, with one rule, any two
vectors agree at infinity. This module reads four families of statements there, each of which
assumes some positivity of the charge, and shows the conclusion fails while every other hypothesis
holds.

## Main results

* `CountableSkeleton.ZeroChargeUniquenessWitness.witness_doublingOnly_residualBound_not_unique`
  — the hypotheses of
  `CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerResidualBound` and
  `CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isResidualBound` other than a
  positive charge hold at `g = θ = 1`, and no solved charge is the only one agreeing with `g` at
  infinity.
* `CountableSkeleton.ZeroChargeUniquenessWitness.witness_doublingOnly_ruleCut_pairing_fails` —
  with every production kept, the hypotheses of the uniqueness and pairing statements of
  `PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence` and
  `PricedGrammars.Countable.RuleCutBoundTransfer` other than a positive charge hold at `θ = 1`,
  while no solved charge of the grammar or of the rule cut is the only one agreeing with a given
  vector, the solved charges `2` and `1` agree with `¬ 2 ≤ 1`, and the pairing neither preserves
  the order nor is one to one.
* `CountableSkeleton.ZeroChargeUniquenessWitness.witness_doublingOnly_frozenSolution_fails` — with
  the one rule as the finite set, every vector is a frozen solution at every held value: the
  comparison of `CountableSkeleton.mul_le_of_layerPhiAtShares_eq_self`, the uniqueness of
  `CountableSkeleton.eq_of_layerPhiAtShares_eq_self`, the convergence of
  `CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity` and the bound of
  `CountableSkeleton.limsup_div_le_max_one_limsup_div` fail.
* `CountableSkeleton.ZeroChargeUniquenessWitness.witness_doublingOnly_ruleTruncation_fails` —
  the positive rule floor fails; at the indexing by `0` the limit of the rule truncation is `0`,
  so the solved charge `1` is not below it, the subsolution `1` is not below the least fixed point
  of the layer, and the limit differs from the infimum over strict fraction vectors, which is `∞`.

## Modeling decisions

* The skeleton is the shipped one-rule doubling skeleton; the charge `fun _ _ ↦ 0`, the shares
  `fun _ _ ↦ 2`, the kept set `fun _ ↦ Set.univ`, the bounds `θ` and the compared vectors are
  written as literals.
* The hypothesis that fails is stated in each theorem as a negated conjunct; the conclusion is
  refuted by its conjunct that fails (an "only", a comparison, a limit, an equality).

## Scope

* A witness on one skeleton that is not productive
  (`CountableSkeleton.DoublingOnlyWitness.not_productive`), at the zero charge.
  Whether a productive witness at a charge zero on some productions exists is not treated here.
* The order isomorphism of `CountableSkeleton.keptSharesSolvedChargeOrderIso` is not refuted here:
  with every production kept the identity pairs the solved charges of the grammar and of the rule
  cut. The independence of the indexing
  (`CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_of_finite`) holds at every charge
  (`PricedGrammars.Countable.RuleTruncationIndexingLimit`).

## Tags

witness, countable skeleton, agree at infinity, rule cut, frozen solution, rule truncation,
zero charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace PricedGrammars

namespace CountableSkeleton

namespace ZeroChargeUniquenessWitness

open DoublingOnlyWitness ZeroChargeComparisonWitness

/-- With one rule, any two vectors agree at infinity. -/
theorem agreeAtInfinity_of_unit (x y : Unit → ℝ≥0∞) : AgreeAtInfinity x y :=
  fun _ _ ↦ eventually_cofinite.mpr (Set.toFinite _)

/-- The zero charge is not positive. -/
theorem not_isPositiveCharge_zero : ¬ doublingOnly.IsPositiveCharge (fun _ _ ↦ 0) :=
  fun h ↦ lt_irrefl _ (h () ())

/-- **No solved charge is the only one agreeing with a vector at infinity**: at the zero charge and
the share `2`, the solved charges `1` and `2` of the doubling rule both agree with every vector. -/
theorem not_exists_forall_eq_of_agreeAtInfinity (y : Unit → ℝ≥0∞) :
    ¬ ∃ x, ∀ x', doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x' →
      AgreeAtInfinity x' y → x' = x := by
  rintro ⟨x, h⟩
  have h1 := h _ (isSolvedCharge_const one_pos ENNReal.one_ne_top) (agreeAtInfinity_of_unit _ _)
  have h2 := h _ (isSolvedCharge_const two_pos ENNReal.ofNat_ne_top) (agreeAtInfinity_of_unit _ _)
  have := congrFun (h1.trans h2.symm) ()
  norm_num at this

/-- Keeping every production of the doubling rule keeps the share `2`. -/
theorem keptShares_univ :
    doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ) = fun _ _ ↦ (2 : ℝ≥0∞) := by
  funext R p
  simp [keptShares]

/-- **Every vector is a frozen solution on the doubling rule**: with no rule held, the layer of the
charged operator at the zero charge and the share `2` is the identity. -/
theorem layerPhiAtShares_empty_eq_self (g y : Unit → ℝ≥0∞) :
    doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) ∅ g y = y := by
  simp [layerPhiAtShares, chargedPhiAtShares_eq_self]

/-- With no rule held, the least fixed point of the layer is `0`. Here the grammar is the doubling
rule, the charge zero and the share `2`. -/
theorem lfp_layerPhiAtShares_empty (g : Unit → ℝ≥0∞) :
    OrderHom.lfp (doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) ∅ g) = 0 :=
  le_antisymm (OrderHom.lfp_le _ (layerPhiAtShares_empty_eq_self g 0).le) fun _ ↦ zero_le

/-- At the indexing by `0`, the limit of the rule truncation is `0`. Here the grammar is the
doubling rule, the charge zero and the share `2`. -/
theorem iInf_lfp_layerPhiAtShares_top_const_zero :
    ⨅ N, OrderHom.lfp (doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2)
      {S : Unit | N < (fun _ : Unit ↦ 0) S} fun _ ↦ ⊤) = 0 := by
  have h : ∀ N : ℕ, {S : Unit | N < (fun _ : Unit ↦ 0) S} = ∅ :=
    fun N ↦ Set.eq_empty_of_forall_notMem fun _ h ↦ Nat.not_lt_zero _ h
  simp only [h, lfp_layerPhiAtShares_empty, iInf_const]

/-- **The uniqueness at infinity under a residual bound needs a positive charge.** On the
doubling rule at the zero charge and the share `2`, with `g = 1` and `θ = 1`: the charge is not
positive; the shares are unnormalised; `g` is positive and finite, `θ` finite; `g` is a
supersolution; `θ` is a lower and an upper residual bound at `g` and tends to one; yet no solved
charge is the only one agreeing with `g` at infinity. -/
theorem witness_doublingOnly_residualBound_not_unique :
    ¬ doublingOnly.IsPositiveCharge (fun _ _ ↦ 0) ∧
    doublingOnly.IsUnnormalizedShares (fun _ _ ↦ 2) ∧
    (∀ _ : Unit, (1 : ℝ≥0∞) ≠ 0 ∧ (1 : ℝ≥0∞) ≠ ⊤) ∧
    doublingOnly.IsSupersolution (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    doublingOnly.IsLowerResidualBound (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    doublingOnly.IsUpperResidualBound (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    Tendsto (fun _ : Unit ↦ (1 : ℝ≥0∞)) cofinite (𝓝 1) ∧
    ¬ ∃ x, ∀ x', doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x' →
      AgreeAtInfinity x' (fun _ ↦ 1) → x' = x :=
  ⟨not_isPositiveCharge_zero, fun _ _ ↦ ⟨two_pos, ENNReal.ofNat_ne_top⟩,
    fun _ ↦ ⟨one_ne_zero, ENNReal.one_ne_top⟩, (chargedPhiAtShares_eq_self _).le,
    fun _ ↦ by simp [chargedPhiAtShares_eq_self], fun _ ↦ by simp [chargedPhiAtShares_eq_self],
    tendsto_const_nhds, not_exists_forall_eq_of_agreeAtInfinity _⟩

/-- **The pairing of the solved charges of a grammar and of its rule cut needs a positive
charge.** On the doubling rule at the zero charge and the share `2`, every production kept and
`θ = 1`: the charge is not positive; the shares are unnormalised; `1` is a solved charge of the
rule cut and of the grammar; `θ` is finite, a lower cut-output bound at `1` and an upper one at
`1`, and tends to one. Yet no solved charge of the grammar, nor of the rule cut, is the only one
agreeing at infinity with a given vector; the solved charge `2` of the grammar and `1` of the rule
cut agree at infinity with `¬ 2 ≤ 1`; for the agreeing pairs `(2, 1)` and `(1, 2)` the order is
not preserved, and for `(1, 1)` and `(2, 1)` the pairing is not one to one. -/
theorem witness_doublingOnly_ruleCut_pairing_fails :
    ¬ doublingOnly.IsPositiveCharge (fun _ _ ↦ 0) ∧
    doublingOnly.IsUnnormalizedShares (fun _ _ ↦ 2) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
      (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) (fun _ ↦ 1) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    (∀ _ : Unit, (1 : ℝ≥0∞) ≠ ⊤) ∧
    doublingOnly.IsLowerCutOutputBound (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ Set.univ)
      (fun _ ↦ 1) (fun _ ↦ 1) ∧
    doublingOnly.IsUpperCutOutputBound (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ Set.univ)
      (fun _ ↦ 1) (fun _ ↦ 1) ∧
    Tendsto (fun _ : Unit ↦ (1 : ℝ≥0∞)) cofinite (𝓝 1) ∧
    (∀ y, ¬ ∃ x, ∀ x', doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x' →
      AgreeAtInfinity x' y → x' = x) ∧
    (∀ x, ¬ ∃ y, ∀ y', doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
      (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) y' →
      AgreeAtInfinity y' x → y' = y) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 2) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
      (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) (fun _ ↦ 2) ∧
    AgreeAtInfinity (fun _ : Unit ↦ (2 : ℝ≥0∞)) (fun _ ↦ 1) ∧
    AgreeAtInfinity (fun _ : Unit ↦ (1 : ℝ≥0∞)) (fun _ ↦ 2) ∧
    AgreeAtInfinity (fun _ : Unit ↦ (1 : ℝ≥0∞)) (fun _ ↦ 1) ∧
    ¬ (fun _ : Unit ↦ (2 : ℝ≥0∞)) ≤ (fun _ ↦ 1) ∧
    ¬ ((fun _ : Unit ↦ (2 : ℝ≥0∞)) ≤ (fun _ ↦ 1) ↔ (fun _ : Unit ↦ (1 : ℝ≥0∞)) ≤ (fun _ ↦ 2)) ∧
    ¬ ((fun _ : Unit ↦ (1 : ℝ≥0∞)) = (fun _ ↦ 2) ↔ (fun _ : Unit ↦ (1 : ℝ≥0∞)) = (fun _ ↦ 1)) := by
  have hle : ¬ (fun _ : Unit ↦ (2 : ℝ≥0∞)) ≤ (fun _ ↦ 1) := fun h ↦ by
    have := h ()
    norm_num at this
  have hne : (fun _ : Unit ↦ (1 : ℝ≥0∞)) ≠ (fun _ ↦ 2) := fun h ↦ by
    have := congrFun h ()
    norm_num at this
  have hcut : ∀ x, doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
      (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) x ↔
      doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x := by
    simp only [keptShares_univ, implies_true]
  refine ⟨not_isPositiveCharge_zero, fun _ _ ↦ ⟨two_pos, ENNReal.ofNat_ne_top⟩,
    (hcut _).2 (isSolvedCharge_const one_pos ENNReal.one_ne_top),
    isSolvedCharge_const one_pos ENNReal.one_ne_top, fun _ ↦ ENNReal.one_ne_top,
    fun _ ↦ by simp, fun _ ↦ by simp, tendsto_const_nhds,
    fun y ↦ not_exists_forall_eq_of_agreeAtInfinity y, fun x ⟨y, h⟩ ↦
      not_exists_forall_eq_of_agreeAtInfinity x ⟨y, fun y' hy' ↦ h y' ((hcut y').2 hy')⟩,
    isSolvedCharge_const two_pos ENNReal.ofNat_ne_top,
    (hcut _).2 (isSolvedCharge_const two_pos ENNReal.ofNat_ne_top),
    agreeAtInfinity_of_unit _ _, agreeAtInfinity_of_unit _ _, agreeAtInfinity_of_unit _ _, hle,
    fun h ↦ hle (h.2 fun _ ↦ by norm_num), fun h ↦ hne (h.2 rfl)⟩

/-- **Frozen solutions need a production of positive charge at every rule.** On the doubling rule
at the zero charge and the share `2`, with the one rule as the finite set (no rule held): the
charge has no production of positive charge; the shares are unnormalised; the held set has a
finite complement; every vector is a frozen solution at every held value; the constants `1` and
`2` are positive and finite. Yet `1·2 ≤ 1` fails, the frozen solutions `1` and `2` differ; and
with `1` the solved charge and the held value, the frozen solutions `2` along every step do not
converge to `1`, and the limit superior of `2/1` exceeds `max 1 (lim sup 1/1)`. -/
theorem witness_doublingOnly_frozenSolution_fails :
    ¬ (∀ R, ∃ q : doublingOnly.Production R, 0 < (fun _ _ ↦ 0 :
      ∀ R, doublingOnly.Production R → ℝ≥0) R q) ∧
    doublingOnly.IsUnnormalizedShares (fun _ _ ↦ 2) ∧
    (∅ : Set Unit)ᶜ.Finite ∧
    (∀ g y, doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) ∅ g y = y) ∧
    (∀ _ : Unit, (1 : ℝ≥0∞) ≠ 0 ∧ (1 : ℝ≥0∞) ≠ ⊤ ∧ (2 : ℝ≥0∞) ≠ 0 ∧ (2 : ℝ≥0∞) ≠ ⊤) ∧
    ¬ (∀ _ : Unit, (1 : ℝ≥0∞) * 2 ≤ 1) ∧
    (fun _ : Unit ↦ (1 : ℝ≥0∞)) ≠ (fun _ ↦ 2) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    (∀ R : Unit, ∀ᶠ k in atTop, R ∉ (fun _ : ℕ ↦ (∅ : Set Unit)) k) ∧
    AgreeAtInfinity (fun _ : Unit ↦ (1 : ℝ≥0∞)) (fun _ ↦ 1) ∧
    ¬ Tendsto (fun _ : ℕ ↦ (2 : ℝ≥0∞)) atTop (𝓝 1) ∧
    ¬ limsup (fun _ : ℕ ↦ (2 : ℝ≥0∞) / 1) atTop ≤
      max 1 (limsup (fun _ : Unit ↦ (1 : ℝ≥0∞) / 1) cofinite) := by
  refine ⟨fun h ↦ ?_, fun _ _ ↦ ⟨two_pos, ENNReal.ofNat_ne_top⟩, Set.toFinite _,
    layerPhiAtShares_empty_eq_self, fun _ ↦ ⟨one_ne_zero, ENNReal.one_ne_top, two_ne_zero,
      ENNReal.ofNat_ne_top⟩, fun h ↦ ?_, fun h ↦ ?_,
    isSolvedCharge_const one_pos ENNReal.one_ne_top, fun _ ↦ Eventually.of_forall fun _ ↦ id,
    agreeAtInfinity_of_unit _ _, fun h ↦ ?_, ?_⟩
  · obtain ⟨_, h⟩ := h ()
    exact lt_irrefl _ h
  · have := h ()
    norm_num at this
  · have := congrFun h ()
    norm_num at this
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this
  · rw [limsup_const, cofinite_eq_bot, limsup_bot]
    norm_num

/-- **The bounds of the rule truncation need the positive rule floor.** On the doubling rule at
the zero charge and the share `2`, at the indexing by `0`: the positive rule floor fails; the
levels are finite; `1` is a solved charge and a subsolution, finite. Yet the limit of the rule
truncation is `0`, so `1` is not below it; `1` is not below the least fixed point of the layer
holding no rule; and the limit at the rule is not the infimum over the strict fraction vectors,
which is `∞` since no vector lies strictly above the identity. -/
theorem witness_doublingOnly_ruleTruncation_fails :
    ¬ doublingOnly.HasPositiveRuleFloor (fun _ _ ↦ 0) (fun _ _ ↦ 2) ∧
    (∀ N, {S : Unit | (fun _ : Unit ↦ 0) S ≤ N}.Finite) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    doublingOnly.IsSubsolution (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    (⨅ N, OrderHom.lfp (doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2)
      {S : Unit | N < (fun _ : Unit ↦ 0) S} fun _ ↦ ⊤)) = 0 ∧
    ¬ (fun _ ↦ 1) ≤ ⨅ N, OrderHom.lfp (doublingOnly.layerPhiAtShares (fun _ _ ↦ 0)
      (fun _ _ ↦ 2) {S : Unit | N < (fun _ : Unit ↦ 0) S} fun _ ↦ ⊤) ∧
    ¬ (fun _ ↦ 1) ≤
      OrderHom.lfp (doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) ∅ fun _ ↦ ⊤) ∧
    (⨅ (c : List (Unit × FracCode)) (_ : ∀ s ∈ c,
        doublingOnly.chargedPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) (codeListVector c) s.1 <
          codeListVector c s.1), codeListVector c ()) = ⊤ ∧
    (⨅ N, OrderHom.lfp (doublingOnly.layerPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2)
      {S : Unit | N < (fun _ : Unit ↦ 0) S} fun _ ↦ ⊤)) () ≠
      ⨅ (c : List (Unit × FracCode)) (_ : ∀ s ∈ c,
        doublingOnly.chargedPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) (codeListVector c) s.1 <
          codeListVector c s.1), codeListVector c () := by
  have htop : (⨅ (c : List (Unit × FracCode)) (_ : ∀ s ∈ c,
      doublingOnly.chargedPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) (codeListVector c) s.1 <
        codeListVector c s.1), codeListVector c ()) = ⊤ := by
    refine le_antisymm le_top (le_iInf₂ fun c hc ↦ ?_)
    cases c with
    | nil => exact (codeListVector_eq_top (by simp)).ge
    | cons s c =>
      have := hc s List.mem_cons_self
      rw [chargedPhiAtShares_eq_self] at this
      exact absurd this (lt_irrefl _)
  have hone : ∀ z : Unit → ℝ≥0∞, z = 0 → ¬ (fun _ ↦ (1 : ℝ≥0∞)) ≤ z := fun z hz h ↦ by
    have := h ()
    simp [hz] at this
  refine ⟨fun h ↦ ?_, fun _ ↦ Set.toFinite _, isSolvedCharge_const one_pos ENNReal.one_ne_top,
    (chargedPhiAtShares_eq_self _).ge, iInf_lfp_layerPhiAtShares_top_const_zero,
    hone _ iInf_lfp_layerPhiAtShares_top_const_zero, hone _ (lfp_layerPhiAtShares_empty _), htop,
    ?_⟩
  · have := h ()
    simp only [ENNReal.coe_zero, tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at this
    exact this (ENNReal.div_zero two_ne_zero)
  · rw [iInf_lfp_layerPhiAtShares_top_const_zero, htop]
    simp

end ZeroChargeUniquenessWitness

end CountableSkeleton

end PricedGrammars
