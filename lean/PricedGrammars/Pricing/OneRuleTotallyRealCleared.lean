/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.OneRuleSolvedCharge
public import PricedGrammars.Pricing.TotallyRealSolvedChargeConstruction
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.FieldTheory.InterlacedPartialFractions
import PricedGrammars.Pricing.OneRuleSolvedChargeConjugates
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.TotallyRealSolvedChargeFractions

/-!
# One rule: the cleared equation's roots, and d productions for a solved charge of degree d

Two results on one rule. (a) On one productive rule at a positive charge and positive unnormalised
shares, the cleared pricing polynomial has only real roots, `0` is not a root, and the solved charge
is its only nonnegative root. (b) The one-rule grammar whose solved charge is a positive algebraic
`α` of degree `d`, all of whose other conjugates are negative reals, can be taken with `d`
productions: one terminal and `d - 1` productions `S → ⟨S⟩`.

## Main results

* `PricedGrammars.Skeleton.clearedEquation_roots` — the cleared polynomial splits over `ℝ`, does
  not vanish at `0`, has the solved charge as a root, and the solved charge is its only nonnegative
  root (so its only positive root).
* `PricedGrammars.TotallyRealShareVectorWitness.exists_oneRule_isShareVector_chargedLfp_eq_card` —
  the one-rule share-vector witness of `exists_oneRule_isShareVector_chargedLfp_eq`, at the
  grammar `oneRuleGrammar k` with `k + 1 = d` productions.

## Modeling decisions

* The cleared equation is `Skeleton.rulePricingPoly` (the product of the production factors, not
  the reduced numerator over distinct poles).
* The shape is `oneRuleGrammar k`: production `0` terminal (no reference), the `k` others with one
  reference to the rule; `d` is `natDegree (minpoly ℚ α)`.

## Scope

(a) is at a positive charge (the library's hypothesis `IsPositiveCharge`), not at charges `≥ 0`;
simplicity of the roots and their number are not stated here. (b) is at rational data as in the
witness.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-- **The root structure of the cleared equation at a positive charge.** Here `G` is productive with
a single rule and `m` is a vector of unnormalised shares. -/
theorem clearedEquation_roots [Subsingleton V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V) :
    (G.rulePricingPoly γ m R).Splits ∧ ¬ (G.rulePricingPoly γ m R).IsRoot 0 ∧
    (G.rulePricingPoly γ m R).IsRoot (G.chargedLfp γ m R) ∧ 0 < G.chargedLfp γ m R ∧
    ∀ z : ℝ, 0 ≤ z → (G.rulePricingPoly γ m R).IsRoot z → z = G.chargedLfp γ m R := by
  refine ⟨splits_rulePricingPoly hγ hm, ?_, isRoot_rulePricingPoly_chargedLfp_of_subsingleton hγ hm
    hG R, chargedLfp_pos hG hγ hm R, fun z hz0 hz =>
    eq_chargedLfp_of_isRoot_rulePricingPoly_of_nonneg hγ hm hG R hz0 hz⟩
  intro h0
  have hL : ∀ p, algebraMap ℝ ℝ (γ R p) + (G.mult R p R : ℝ) * 0 ≠ 0 := fun p => by
    simpa using (hγ R p).ne'
  have := aeval_rulePricingPoly (m := m) R hL
  rw [coe_aeval_eq_eval] at this
  rw [IsRoot] at h0
  rw [h0] at this
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero, zero_mul,
    sub_zero] at this
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => (hγ R p).ne')
    (Nat.cast_ne_zero.2 (G.n_ne_zero R)) this.symm

end Skeleton

end PricedGrammars

namespace Polynomial

open Finset

/-- **Normalised partial fractions with the count of poles.** If `y > 0` is algebraic over `ℚ` of
degree `d` and every complex root of its minimal polynomial other than `y` is a negative real, there
are positive rationals `c`, `β i`, `w i` (`i < k`, `k + 1 = d`) with `∑ i, w i < 1` and
`1 / y = c + ∑ i, w i / (y + β i)`. -/
theorem exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly_card {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (k : ℕ) (c : ℚ) (β w : Fin k → ℚ), k + 1 = (minpoly ℚ y).natDegree ∧ 0 < c ∧
      (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧
      y⁻¹ = c + ∑ i, (w i : ℝ) / (y + β i) := by
  classical
  obtain ⟨N, hyN, hNroot, hP⟩ :=
    exists_finset_map_minpoly_eq_mul_prod hint fun z hz ↦ (hconj z hz).1
  have hneg : ∀ t : N, (t : ℝ) < 0 := fun t ↦ by
    have h0 : aeval ((t : ℝ) : ℂ) (minpoly ℚ y) = 0 := by
      rw [show ((t : ℝ) : ℂ) = algebraMap ℝ ℂ t from rfl, aeval_algebraMap_apply,
        hNroot t t.2, map_zero]
    rcases (hconj _ h0).2 with h | h
    · simpa using h
    · exact absurd (Complex.ofReal_injective h ▸ t.2) hyN
  have hdeg : (minpoly ℚ y).natDegree = N.card + 1 := by
    have h1 := congrArg Polynomial.natDegree hP
    rw [Polynomial.natDegree_map, Polynomial.natDegree_mul (X_sub_C_ne_zero y)
      (Finset.prod_ne_zero_iff.2 fun t _ => X_sub_C_ne_zero t), natDegree_X_sub_C,
      natDegree_finsetProd_X_sub_C_eq_card] at h1
    omega
  obtain ⟨c, β, w, hc, hβ, hw, hws, he⟩ :=
    exists_rat_inv_eq_add_sum_div_add_sum_lt_one (L := 1) one_ne_zero hy
    Subtype.val_injective hneg
    (by rw [hP, Rat.cast_one, C_1, one_mul, prod_coe_sort N fun t ↦ X - C t])
  let e := Fintype.equivFin N
  refine ⟨Fintype.card N, c, β ∘ e.symm, w ∘ e.symm, by rw [hdeg, Fintype.card_coe], hc,
    fun i ↦ hβ _, fun i ↦ hw _, ?_, ?_⟩
  · simpa [Function.comp_def, e.symm.sum_comp w] using hws
  · rw [he]
    exact congrArg _ (e.symm.sum_comp fun i ↦ (w i : ℝ) / (y + β i)).symm

end Polynomial

namespace PricedGrammars

namespace TotallyRealShareVectorWitness

open Skeleton TotallyRealSolvedChargeWitness

/-- **The shape.** If `y > 0` is algebraic of degree `d` and every other conjugate is a
negative real, `y` is the solved charge of the one-rule grammar `oneRuleGrammar k` with `k + 1 = d`
productions (one terminal, `d - 1` of the form `S → ⟨S⟩`), admissible, at a positive rational
charge and a rational share vector. -/
theorem exists_oneRule_isShareVector_chargedLfp_eq_card {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (k : ℕ) (γ m : (oneRuleGrammar k).ProdFun), k + 1 = (minpoly ℚ y).natDegree ∧
      (oneRuleGrammar k).IsAdmissibleGrammar 0 γ ∧
      (oneRuleGrammar k).IsPositiveCharge γ ∧ (oneRuleGrammar k).IsShareVector m ∧
      (∀ R p, ∃ q : ℚ, γ R p = q) ∧ (∀ R p, ∃ q : ℚ, m R p = q) ∧
      (oneRuleGrammar k).chargedLfp γ m 0 = y := by
  obtain ⟨k, c, β, w, hkd, hc, hβ, hw, hws, he⟩ :=
    Polynomial.exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly_card hy hint hconj
  have hk : (0 : ℚ) < k + 1 := by positivity
  set s0 : ℚ := 1 - ∑ i, w i with hs0
  have hs0pos : 0 < s0 := sub_pos.2 hws
  set t : ℚ := s0 / c with ht
  have htpos : 0 < t := by positivity
  have hapos : (oneRuleGrammar k).IsPositiveCharge (oneNormCharge t β) :=
    oneNormCharge_pos htpos hβ
  have hpos : (oneRuleGrammar k).IsUnnormalizedShares
      (oneRuleShares ((k + 1) * s0) fun i ↦ (k + 1) * w i) :=
    oneRuleShares_pos (mul_pos hk hs0pos) fun i ↦ mul_pos hk (hw i)
  refine ⟨k, oneNormCharge t β, oneRuleShares ((k + 1) * s0) fun i ↦ (k + 1) * w i, hkd,
    ⟨oneRuleGrammar_isPreconditioned k, oneRuleGrammar_productive k, fun R _ p ↦ hapos R p⟩,
    hapos, ⟨hpos, fun R ↦ ?_⟩, fun _ _ ↦ ⟨_, rfl⟩, fun _ _ ↦ ⟨_, rfl⟩, ?_⟩
  · rw [oneRuleGrammar_n, sum_oneRuleGrammar_production]
    have : ((((k : ℚ) + 1) * s0 + ∑ i, (k + 1) * w i : ℚ) : ℝ) = ((k + 1 : ℚ) : ℝ) := by
      rw [← Finset.mul_sum, hs0]
      congr 1
      ring
    push_cast at this
    change ((((k : ℚ) + 1) * s0 : ℚ) : ℝ) + ∑ i : Fin k, ((((k : ℚ) + 1) * w i : ℚ) : ℝ) =
      (k + 1 : ℕ)
    push_cast at this ⊢
    linarith
  · rw [ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hapos hpos
      ⟨fun _ ↦ hy.le, fun R ↦ ?_⟩]
    rw [chargedPhiAtShares_oneNormGrammar]
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hs0R : (s0 : ℝ) ≠ 0 := by exact_mod_cast hs0pos.ne'
    have hden : ((((k : ℚ) + 1) * s0 : ℚ) : ℝ) * (t : ℝ)⁻¹ +
        ∑ i, ((((k : ℚ) + 1) * w i : ℚ) : ℝ) * ((β i : ℝ) + y)⁻¹ = (k + 1) * y⁻¹ := by
      rw [he, mul_add, Finset.mul_sum]
      push_cast
      rw [ht]
      push_cast
      field_simp
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm (β i : ℝ)])
    rw [hden]
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp

end TotallyRealShareVectorWitness

end PricedGrammars

end
