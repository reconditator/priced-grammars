/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ChargeSelfCompensation

/-!
# Cheapening the productions a derivation uses never lowers it

Fix a derivation `t` from a rule `R` and call `U` the set of productions `t` uses. Cheapen every
production of `U` by the factor `e^{−z}` and keep the share vector: the derivation is at least as
likely under the new pricing output (the chart) as under the old one. The same holds when every
production outside `U` is re-charged by any factor at least `e^{−z}`, chosen per production. The
route rescales the new charge by `e^{z}`, which leaves the chart unchanged: the productions of `U`
then carry their old charges and the others are at least as dear, so every growth factor
`g = Γ̄′/Γ̄` of the solved charges is at least `1`; at a production of `U` the growth is a convex
combination of `1` and the growths of the referenced rules, hence at most their product; and the
row identity `P′(q|T)/P(q|T) = g(T)/g(q)` telescopes along `t`.

## Main results

* `PricedGrammars.Pricing.ChargeSelfCompensation`'s
  `Skeleton.prodChargeGrowth_le_prod_pow` —
  on a productive skeleton, at two positive charges `γ ≤ γ'` and a share vector, the
  growth through a production whose charge is unchanged is at most `Π_S g(S)^{c(S)}`, the product of
  the referenced rules' growths.
* `PricedGrammars.Pricing.ChargeSelfCompensation`'s
  `Skeleton.Derivation.chargeGrowth_mul_prob_chart_le` — on the same skeleton and charges,
  for a derivation every production of which keeps its charge, `g(R)·P(t) ≤ P′(t)`.
* `Skeleton.prob_chart_le_of_recharge_uses` — at an admissible grammar and a share vector,
  `P(t) ≤ P′(t)` when the charge `γ'` is `e^{−z}·γ` on the productions `t` uses and at least
  `e^{−z}·γ` off them, at every real `z`.
* `Skeleton.prob_chart_le_of_cheapen_uses` — the case `γ' = γ` off `U`, for `z ≥ 0`.
* `Skeleton.prob_chart_mono_of_cheapen_uses` — that case is nondecreasing in `z ∈ ℝ`.
* `Skeleton.prob_chart_le_of_recharge_path` — the re-charged form along a path: from a
  re-charge at `z₁`, a further cheapening of `U` by `e^{−(z₂−z₁)}` with no production outside `U`
  cut by more never lowers the derivation.
* `Skeleton.prob_chart_eq_of_cheapen_all` — at every charge and share vector, when `t`
  uses every production, cheapening all of them by `e^{−z}` leaves `P(t)` unchanged.

## Modeling decisions

A derivation is `t : G.Derivation R`; the productions it uses are the members of `t.uses`; its
probability is `t.prob (G.chart γ m)`, the product over its nodes of the pricing output at the
charge `γ` and the share vector `m`. A re-charged charge is any `γ'` described pointwise
(`= e^{−z}·γ` on `U`, `≥ e^{−z}·γ` or `= γ` off `U`), the shares held. The growth factors are
those of `Skeleton.chargeGrowth_bounds`, read off the from-zero solve
`G.chargedLfp`. The standing hypotheses of the two general lemmas are every rule
productive, positive charges and a share vector; the re-charge statements take an
admissible grammar at a start `s`, which supplies these (the start is otherwise not read), and
the root `R` of `t` is any rule. The equality statement needs no hypothesis on the grammar, the
charge or the shares: a positive rescale of the whole charge leaves the chart unchanged.

## Scope

The inequalities are weak: no strictness is claimed. The re-charged form needs the factor off `U`
to be at least the factor on `U`; a smaller factor off `U` can lower the derivation (a labelled
witness is `RechargeDerivationWitness`). The path form is stated along the path (`γ₂` compared
with `γ₁`), not with the factors outside `U` chosen independently at each `z`. Only the
probability of the one derivation `t` is compared; nothing is claimed about other derivations or
about the law as a whole.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Re-charging around a derivation never lowers it.** At an admissible grammar and a share
vector, let `γ'` be `e^{−z}·γ` on the productions the derivation `t` uses and at least `e^{−z}·γ`
on every other production, at any real `z`. Then `t` is at least as likely under the chart at
`γ'` as under the chart at `γ`. -/
theorem prob_chart_le_of_recharge_uses (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {R : V}
    (t : G.Derivation R) (z : ℝ) (γ' : G.ProdFun)
    (hU : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γ' T q = Real.exp (-z) * γ T q)
    (hnU : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∉ t.uses →
      Real.exp (-z) * γ T q ≤ γ' T q) :
    t.prob (G.chart γ m) ≤ t.prob (G.chart γ' m) := by
  have hγ : G.IsPositiveCharge γ := hadm.charge_pos
  have hpr := hadm.productive
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlow : ∀ T (q : G.Production T), Real.exp (-z) * γ T q ≤ γ' T q := fun T q => by
    by_cases h : (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses
    · exact (hU T q h).ge
    · exact hnU T q h
  have hle : ∀ (T : V) (q : G.Production T), γ T q ≤ (Real.exp z • γ') T q := fun T q => by
    have := mul_le_mul_of_nonneg_left (hlow T q) (Real.exp_pos z).le
    rw [← mul_assoc, hexp, one_mul] at this
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hδ : G.IsPositiveCharge (Real.exp z • γ') := fun T q => (hγ T q).trans_le (hle T q)
  have heq : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      (Real.exp z • γ') T q = γ T q := fun T q h => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hU T q h, ← mul_assoc, hexp, one_mul]
  have key := Derivation.chargeGrowth_mul_prob_chart_le hpr hγ hδ hm hle t heq
  have hg := ((G.chargeGrowth_bounds hpr hγ hδ hm).2.2.2 hle).1 R
  simp only at hg
  rw [ChargeRescale.chart_smul G γ' m (Real.exp_pos z)] at key
  have hP := Derivation.prob_nonneg
    (fun T q => (chart_pos_of_isShareVector hpr hγ hm T q).le) t
  nlinarith

/-- **Cheapening the productions a derivation uses never lowers it.** At an admissible grammar
and a share vector, let `γz` be `e^{−z}·γ` on the productions the derivation `t` uses and `γ` on
every other production, for `z ≥ 0`. Then `t` is at least as likely under the chart at `γz` as
under the chart at `γ`. -/
theorem prob_chart_le_of_cheapen_uses (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {R : V}
    (t : G.Derivation R) (z : ℝ) (hz : 0 ≤ z) (γz : G.ProdFun)
    (hU : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γz T q = Real.exp (-z) * γ T q)
    (hnU : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∉ t.uses → γz T q = γ T q)
        :
    t.prob (G.chart γ m) ≤ t.prob (G.chart γz m) := by
  refine prob_chart_le_of_recharge_uses G s γ m hadm hm t z γz hU fun T q h => ?_
  rw [hnU T q h]
  exact mul_le_of_le_one_left (hadm.charge_pos T q).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))

/-- **Cheapening the productions a derivation uses is nondecreasing in the cut.** At an
admissible grammar and a share vector, with `γ₁`, `γ₂` the charges `e^{−z₁}·γ`, `e^{−z₂}·γ` on the
productions the derivation `t` uses and `γ` elsewhere, `z₁ ≤ z₂` gives `P_{γ₁}(t) ≤ P_{γ₂}(t)`. -/
theorem prob_chart_mono_of_cheapen_uses (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {R : V}
    (t : G.Derivation R) (z₁ z₂ : ℝ) (h12 : z₁ ≤ z₂) (γ₁ γ₂ : G.ProdFun)
    (hU₁ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γ₁ T q = Real.exp (-z₁) * γ T q)
    (hnU₁ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∉ t.uses → γ₁ T q = γ T q)
    (hU₂ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γ₂ T q = Real.exp (-z₂) * γ T q)
    (hnU₂ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∉ t.uses → γ₂ T q = γ T q)
        :
    t.prob (G.chart γ₁ m) ≤ t.prob (G.chart γ₂ m) := by
  have hpos : G.IsPositiveCharge γ₁ := fun T q => by
    by_cases h : (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses
    · rw [hU₁ T q h]; exact mul_pos (Real.exp_pos _) (hadm.charge_pos T q)
    · rw [hnU₁ T q h]; exact hadm.charge_pos T q
  refine prob_chart_le_of_cheapen_uses G s γ₁ m (hadm.of_isPositiveCharge hpos) hm t (z₂ - z₁)
    (sub_nonneg.mpr h12) γ₂ (fun T q h => ?_) (fun T q h => by rw [hnU₂ T q h, hnU₁ T q h])
  rw [hU₂ T q h, hU₁ T q h, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **Re-charging along a path never lowers the derivation.** At an admissible grammar and a
share vector, let `γ₁` be a re-charge of `γ` at `z₁` (`e^{−z₁}·γ` on the productions the
derivation `t` uses, at least `e^{−z₁}·γ` elsewhere) and `γ₂` be `e^{−(z₂−z₁)}·γ₁` on those
productions and at least `e^{−(z₂−z₁)}·γ₁` elsewhere, at any reals `z₁`, `z₂`. Then
`P_{γ₁}(t) ≤ P_{γ₂}(t)`. -/
theorem prob_chart_le_of_recharge_path (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {R : V}
    (t : G.Derivation R) (z₁ z₂ : ℝ) (γ₁ γ₂ : G.ProdFun)
    (hU₁ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γ₁ T q = Real.exp (-z₁) * γ T q)
    (hnU₁ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∉ t.uses →
      Real.exp (-z₁) * γ T q ≤ γ₁ T q)
    (hU₂ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γ₂ T q = Real.exp (-(z₂ - z₁)) * γ₁ T q)
    (hnU₂ : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∉ t.uses →
      Real.exp (-(z₂ - z₁)) * γ₁ T q ≤ γ₂ T q) :
    t.prob (G.chart γ₁ m) ≤ t.prob (G.chart γ₂ m) := by
  have hpos : G.IsPositiveCharge γ₁ := fun T q => by
    have h0 := mul_pos (Real.exp_pos (-z₁)) (hadm.charge_pos T q)
    by_cases h : (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses
    · rw [hU₁ T q h]; exact h0
    · exact h0.trans_le (hnU₁ T q h)
  exact prob_chart_le_of_recharge_uses G s γ₁ m (hadm.of_isPositiveCharge hpos) hm t (z₂ - z₁)
    γ₂ hU₂ hnU₂

/-- **Cheapening every production leaves a derivation unchanged.** At every charge and share
vector, if the derivation `t` uses every production and `γz` is `e^{−z}·γ` on them, then `t` has
the same probability under the charts at `γz` and at `γ`, at every real `z`. -/
theorem prob_chart_eq_of_cheapen_all (G : Skeleton V)
    (γ m : G.ProdFun) {R : V}
    (t : G.Derivation R) (z : ℝ) (γz : G.ProdFun)
    (hall : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses)
    (hU : ∀ T (q : G.Production T), (⟨T, q⟩ : (T : V) × G.Production T) ∈ t.uses →
      γz T q = Real.exp (-z) * γ T q) :
    t.prob (G.chart γz m) = t.prob (G.chart γ m) := by
  have : γz = Real.exp (-z) • γ := funext fun T => funext fun q => hU T q (hall T q)
  rw [this, ChargeRescale.chart_smul G γ m (Real.exp_pos _)]

end Skeleton

end PricedGrammars
