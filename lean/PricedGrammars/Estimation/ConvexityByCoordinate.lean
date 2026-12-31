/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.MomentMatchingProjection
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Convexity by coordinate

Which problems on a grammar are convex depends on the coordinates they are posed in. This module
proves the convex and flat readings, at every admissible grammar and positive charge, on either
arm (the grammar itself, or its cut skeleton); the log-weight reading is recalled from
`PricedGrammars.Pricing.NaturalDomain`:

* **Expected uses.** The expected charge from `s` of the drawn rows is linear in the expected uses
  `t^m_s`, and the expected uses of the share vectors are exactly the strictly positive vectors
  conserving flow with root mass `𝟙_s`, a convex set.
* **Log-weights.** The tree total `Z_s(θ)` of the weights `e^θ` has a convex finite set, `ln Z_s`
  is convex on it, and the finite part of every line `θ₀ + t v` is convex in `t`
  (`NaturalDomain.treeTotal_exp_convex`, every skeleton and start).
* **A positive target `y` of expected charges.** The laws with expected charges `y` are cut out by
  the per-rule equations `Σ_p Q(p|R)·γ_y(p) = y(R)`, linear in the rows, and every proper row
  table meeting them is subcritical.
* **One rule.** On a one-rule skeleton the solved charge along a share segment stays between its
  values at the two ends.

## Main results

* `Skeleton.cutIf_expectedCharge_eq_iff` — for proper rows `Q` and `y > 0`, on either arm,
  `Γ̄^γ_Q = y` iff `Σ_p Q(p|R)·γ_y(p) = y(R)` at every rule (admissible grammar, positive charge).
* `Skeleton.isSubcriticalLaw_of_cutIf_sum_mul_prodChargeFun_eq` — proper rows meeting those
  equations at a positive `y` on either arm are subcritical on the grammar.
* `Skeleton.expectedCharge_drawnChart_eq_sum_sum_drawnUses` — `Γ̄^γ_{P_m}(s) =
  Σ_R Σ_p γ(p)·t^m_s(p)` at a share vector.
* `Skeleton.setOf_drawnUses_eq_setOf_isCountTarget` — the expected uses of the share vectors are
  exactly the strictly positive flows with root mass `𝟙_s`.
* `Skeleton.convex_setOf_isCountTarget_conservesFlow` — those flows form a convex set (any
  skeleton).
* `Skeleton.cutIf_chargedLfp_segment_mem_of_unique` — on a one-rule skeleton (`Unique V`),
  for share vectors `m₀`, `m₁` and `t ∈ [0, 1]`, the solved charge at `(1 − t)m₀ + t m₁` lies
  between its values at `m₀` and `m₁`.

## Modeling decisions

* The solved charge of a share vector is the from-zero solve `chargedLfp` of the
  priced skeleton `G.cutIf cut`; the expected charge of a row table is `expectedCharge`; the
  expected uses are `drawnUses`; "strictly positive" is `IsCountTarget`.

## Scope

* The one-rule result needs `Unique V`: with two rules the solved charge can fail to be quasi-convex
  along share segments (`ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex`).
* Nothing here states that the solved charge or the spectral radius is convex in shares; they need
  not be (`ShareQuasiconvexityWitness.chargedLfp_not_quasiconvex`,
  `ShareQuasiconvexityWitness.radius_not_quasiconvex`), and the share segment is in general neither
  the geometric mixture nor the segment of expected uses (`ThreeSegmentsWitness.three_segments`).
* The convexity of the count function in the expected uses is not restated here
  (`Skeleton.convexOn_countDivergence`).
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The expected charge of a law equals a positive target exactly at the target's
accumulated-charge equation**, at an admissible grammar on either arm: for proper rows `Q` and
`y > 0`, the expected charge `Γ̄^γ_Q` on the priced skeleton is `y` iff `Σ_p Q(p|R)·γ_y(p) = y(R)`
at every rule, with `γ_y(p)` the production charge at `y`. -/
theorem cutIf_expectedCharge_eq_iff {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {y : V → ℝ} (hy : ∀ R, 0 < y R) :
    (G.cutIf cut).expectedCharge γ Q = y ↔
      ∀ R, ∑ p : G.Production R, Q R p * (G.cutIf cut).prodChargeFun γ y R p = y R := by
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hQ' : (G.cutIf cut).IsProperLaw Q := hQ
  have hsum : ∀ R, ∑ p : G.Production R, Q R p * (G.cutIf cut).prodChargeFun γ y R p =
      (G.cutIf cut).chargePerNode γ Q R + ((G.cutIf cut).meanMatrix Q).mulVec y R :=
    fun R => sum_mul_prodCharge (G := G.cutIf cut) Q γ y R
  constructor
  · intro h
    have hsub : (G.cutIf cut).IsSubcriticalLaw Q := by
      refine ((G.cutIf cut).isSubcriticalLaw_iff_summable_chargePerNode hγ hQ').2 fun R => ?_
      by_contra hns'
      have h0 : (G.cutIf cut).expectedCharge γ Q R = 0 :=
        ((G.cutIf cut).expectedCharge_apply γ Q R).trans (tsum_eq_zero_of_not_summable hns')
      rw [h] at h0
      exact (hy R).ne' h0
    have haff := ((G.cutIf cut).affine_iff_eq_expectedCharge hsub y).2 h.symm
    exact fun R => (hsum R).trans (haff R).symm
  · intro h
    have hsub : (G.cutIf cut).IsSubcriticalLaw Q :=
      (G.cutIf cut).isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ hQ'
        (fun R => (hy R).le) fun R => (h R).le
    exact (((G.cutIf cut).affine_iff_eq_expectedCharge hsub y).1
      fun R => ((h R).symm.trans (hsum R))).symm

/-- **A positive solution of the accumulated-charge equation certifies subcriticality**, at an
admissible grammar on either arm: if proper rows `Q` satisfy `Σ_p Q(p|R)·γ_y(p) = y(R)` at a
positive `y` on the priced skeleton, `γ_y(p)` the production charge at `y`, then `Q` is subcritical
on `G`. -/
theorem isSubcriticalLaw_of_cutIf_sum_mul_prodChargeFun_eq {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {y : V → ℝ} (hy : ∀ R, 0 < y R)
    (h : ∀ R, ∑ p : G.Production R, Q R p * (G.cutIf cut).prodChargeFun γ y R p = y R) :
    G.IsSubcriticalLaw Q := by
  have hsub : (G.cutIf cut).IsSubcriticalLaw Q :=
    (G.cutIf cut).isSubcriticalLaw_of_sum_mul_prodChargeFun_le
      hadm.charge_pos hQ (fun R => (hy R).le) fun R => (h R).le
  cases cut
  · exact hsub
  · exact (isSubcriticalLaw_cutGraph_iff G hQ.1).1 hsub

/-- **The expected charge is the charge-weighted sum of the expected uses**, written rule by rule:
at an admissible grammar, on either arm, `Γ̄^γ_{P_m}(s) = Σ_R Σ_p γ(p)·t^m_s(p)`. Here `m` is a
share vector. -/
theorem expectedCharge_drawnChart_eq_sum_sum_drawnUses {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    G.expectedCharge γ (G.drawnChart cut γ m) s =
      ∑ R, ∑ p : G.Production R, γ R p * G.drawnUses cut γ m s R p := by
  rw [expectedCharge_drawnChart_eq_sum_drawnUses hadm cut hm γ, Fintype.sum_sigma]

/-- **The expected uses of the share vectors are the strictly positive flows**: at an admissible
grammar, on either arm, a vector is the expected uses `t^m_s` of some share vector exactly when it
is strictly positive and conserves flow with root mass `𝟙_s`. -/
theorem setOf_drawnUses_eq_setOf_isCountTarget {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    {N : G.ProdFun | ∃ m : G.ProdFun, G.IsShareVector m ∧ G.drawnUses cut γ m s = N} =
      {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1)} := by
  ext N
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨drawnUses_pos hadm cut hm, conservesFlow_drawnUses hadm cut hm⟩
  · rintro ⟨hN, hflow⟩
    obtain ⟨h1, h2⟩ := drawnUses_countSystemShares hadm cut isShareVector_equalShares hN hflow
    exact ⟨_, h1, h2⟩

/-- **The strictly positive flows with root mass `𝟙_s` form a convex set.** -/
theorem convex_setOf_isCountTarget_conservesFlow (G : Skeleton V) (s : V) :
    Convex ℝ {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1)} := by
  have h := convex_setOf_pos_flow_meets (G := G) (s := s) (k := 0) Fin.elim0 Fin.elim0
  have hset : {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1)} =
      {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧
        G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions Fin.elim0 Fin.elim0 N} := by
    ext N
    exact ⟨fun h => ⟨h.1, h.2, fun i => i.elim0⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [hset]
  exact h

omit [DecidableEq V] in
/-- **The fiber function `x·Σ_p m_p/γ_x(p)` at constant states is strictly increasing** in the state
`x > 0`, at a positive charge `γ` and positive shares `m`, with `γ_x(p)` the production charge at
the constant state `x`. -/
theorem sum_mul_div_prodChargeFun_const_lt {H : Skeleton V} {γ m : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hm : H.IsPositiveCharge m) {R : V}
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∑ p : H.Production R, m R p * (x / H.prodChargeFun γ (fun _ => x) R p) <
      ∑ p : H.Production R, m R p * (y / H.prodChargeFun γ (fun _ => y) R p) := by
  have hne : (Finset.univ : Finset (H.Production R)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    exact (H.n_ne_zero R) (Fintype.card_eq_zero (α := H.Production R))
  refine Finset.sum_lt_sum_of_nonempty hne fun p _ => ?_
  rw [prodChargeFun_const_apply, prodChargeFun_const_apply]
  have hc : 0 ≤ ∑ S, (H.mult R p S : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hγp := hγ R p
  have h1 : 0 < γ R p + (∑ S, (H.mult R p S : ℝ)) * x := by positivity
  have h2 : 0 < γ R p + (∑ S, (H.mult R p S : ℝ)) * y := by nlinarith
  refine mul_lt_mul_of_pos_left ?_ (hm R p)
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- **The solved charge on a one-rule skeleton stays between its values at the ends of a share
segment**, at every admissible charge and on either arm: for share vectors `m₀`, `m₁` and
`t ∈ [0, 1]`, `Γ̄((1 − t)m₀ + t m₁)(s)` lies between `Γ̄(m₀)(s)` and `Γ̄(m₁)(s)`. The fiber equation
`x·Σ_p m_p/γ_x(p) = n` is linear in the shares and strictly increasing in `x`, with `n` the number
of productions and `γ_x(p)` the production charge at the state `x`. -/
theorem cutIf_chargedLfp_segment_mem_of_unique [Unique V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m₀ m₁ : G.ProdFun}
    (hm₀ : G.IsShareVector m₀) (hm₁ : G.IsShareVector m₁) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      min ((G.cutIf cut).chargedLfp γ m₀ s) ((G.cutIf cut).chargedLfp γ m₁ s) ≤
        (G.cutIf cut).chargedLfp γ (fun R p => (1 - t) * m₀ R p + t * m₁ R p) s ∧
      (G.cutIf cut).chargedLfp γ (fun R p => (1 - t) * m₀ R p + t * m₁ R p) s ≤
        max ((G.cutIf cut).chargedLfp γ m₀ s)
          ((G.cutIf cut).chargedLfp γ m₁ s) := by
  intro t ⟨ht0, ht1⟩
  set H := G.cutIf cut with hH
  have hprod : H.Productive := G.cutIf_productive cut hadm.productive
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  -- the segment is a share vector
  have hmt : G.IsShareVector (fun R p => (1 - t) * m₀ R p + t * m₁ R p) := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · rcases ht0.eq_or_lt with h0 | h0
      · subst h0
        simpa using hm₀.1 R p
      · nlinarith [hm₀.1 R p, hm₁.1 R p]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm₀.2 R, hm₁.2 R]
      ring
  -- the fiber function and its value at the solved charge
  let F : G.ProdFun → ℝ → ℝ := fun m x =>
    ∑ p : G.Production s, m s p * (x / H.prodChargeFun γ (fun _ => x) s p)
  have hfib : ∀ m, G.IsShareVector m →
      0 < H.chargedLfp γ m s ∧ F m (H.chargedLfp γ m s) = G.n s := by
    intro m hm
    have hpos : 0 < H.chargedLfp γ m s :=
      chargedLfp_pos_of_fixedPoint hγ (IsShareVector.isClosedShare H hm)
        (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1
          hprod) s
    refine ⟨hpos, ?_⟩
    have hconst : H.chargedLfp γ m = fun _ => H.chargedLfp γ m s := by
      funext R
      rw [Subsingleton.elim R s]
    have heq := (chargedLfp_eq_iff_sum_div_prodChargeFun_eq hprod hγ hm
      (E := fun _ => H.chargedLfp γ m s) fun _ => hpos).1 hconst s
    change ∑ p : G.Production s, m s p * (H.chargedLfp γ m s /
      H.prodChargeFun γ (fun _ => H.chargedLfp γ m s) s p) = G.n s
    have heq' : ∑ p : G.Production s, m s p /
        H.prodChargeFun γ (fun _ => H.chargedLfp γ m s) s p =
          (G.n s : ℝ) / H.chargedLfp γ m s := heq
    calc ∑ p : G.Production s, m s p * (H.chargedLfp γ m s /
          H.prodChargeFun γ (fun _ => H.chargedLfp γ m s) s p)
        = H.chargedLfp γ m s * ∑ p : G.Production s, m s p /
          H.prodChargeFun γ (fun _ => H.chargedLfp γ m s) s p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ = G.n s := by rw [heq']; field_simp
  have hmono : ∀ m, G.IsShareVector m → ∀ x y, 0 < x → x < y → F m x < F m y :=
    fun m hm x y hx hxy =>
      sum_mul_div_prodChargeFun_const_lt (H := H) hγ hm.1 hx hxy
  have hlin : ∀ x, F (fun R p => (1 - t) * m₀ R p + t * m₁ R p) x =
      (1 - t) * F m₀ x + t * F m₁ x := by
    intro x
    simp only [F, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  obtain ⟨ha, hFa⟩ := hfib m₀ hm₀
  obtain ⟨hb, hFb⟩ := hfib m₁ hm₁
  obtain ⟨hg, hFg⟩ := hfib _ hmt
  rw [hlin] at hFg
  set a := H.chargedLfp γ m₀ s
  set b := H.chargedLfp γ m₁ s
  set g := H.chargedLfp γ (fun R p => (1 - t) * m₀ R p + t * m₁ R p) s
  replace hFg : (1 - t) * F m₀ g + t * F m₁ g = G.n s := hFg
  constructor
  · by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    have h0 := hmono m₀ hm₀ g a hg hlt.1
    have h1 := hmono m₁ hm₁ g b hg hlt.2
    rw [hFa] at h0
    rw [hFb] at h1
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (F m₀ g) (F m₁ g)) (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left (le_max_right (F m₀ g) (F m₁ g)) ht0, max_lt h0 h1]
  · by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    have h0 := hmono m₀ hm₀ a g ha hlt.1
    have h1 := hmono m₁ hm₁ b g hb hlt.2
    rw [hFa] at h0
    rw [hFb] at h1
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (F m₀ g) (F m₁ g)) (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left (min_le_right (F m₀ g) (F m₁ g)) ht0, lt_min h0 h1]

end Skeleton

end PricedGrammars
