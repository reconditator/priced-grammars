/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.ShareSoftmax
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.Analysis.NearLine
import PricedGrammars.Classical.Calculus.LogitShare
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ShareRatioBound
import PricedGrammars.Pricing.SolvedChargeDyadicMonomial
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality
import PricedGrammars.Pricing.UnitChargePositive

/-!
# The exponent of the solved charge in the powers of the shares

On a productive skeleton let the shares vanish at different speeds: production `p` has a share
proportional to `ε^{k_p}` at its rule and `ε` tends to zero. The solved charge of `R` is then, up to
constant factors, a power `ε^{-𝔵}`. This module defines the exponent `𝔵 = 𝔵_R(k) ≥ 0` of the solved
charge and proves that it is a piecewise linear function of the powers `k` whose coefficients are
integer multiples of `2^{-|V|}`. The exponent does not depend on the charge, and the estimate is
uniform: at a given positive charge there is one constant such that at every share vector `m` the
logarithm of the solved charge is within it of the exponent at the powers `k = −ln m`.

## Main definitions

* `Skeleton.solvedChargeExponent` — `𝔵_R(k)`, the limit of `ln Γ̄(R)/t` as `t → ∞`, at the unit
  charge and at the shares proportional to `e^{-t k}`.
* `Skeleton.leastPower` — the least power at a rule.
* `Skeleton.powerForm` — `2^{-|V|} Σ_i n_i (k_i − least power at the rule of i)`, for integers `n`.

## Main results

On a productive skeleton:

* `Skeleton.exists_forall_abs_log_chargedLfp_sub_exponent_le` — at a positive charge there is `K`
  with `|ln Γ̄(R) − 𝔵_R(k)| ≤ K` at every `k` and `R`, the shares proportional to `e^{-k}`.
* `Skeleton.exists_forall_rpow_exponent_bounds` — at a positive charge there are `0 < c ≤ C` with
  `c·ε^{-𝔵_R(k)} ≤ Γ̄(R) ≤ C·ε^{-𝔵_R(k)}` at all powers `k`, all `ε ∈ (0, 1]` and all rules, the
  shares proportional to `ε^{k}`.
* `Skeleton.exists_int_forms_exponent` — there is `N` such that at every `k` and `R` there are
  integers `a_p`, at most `N` in absolute value and of sum zero at each rule, with
  `2^{|V|} 𝔵_R(k) = Σ_p a_p k_p`.
* `Skeleton.continuous_solvedChargeExponent`, `Skeleton.solvedChargeExponent_smul`,
  `Skeleton.solvedChargeExponent_nonneg`, `Skeleton.solvedChargeExponent_add_row` — the exponent is
  continuous, homogeneous of degree one under nonnegative factors, nonnegative, and does not change
  when a constant is added to the powers of a rule.
* `Skeleton.solvedChargeExponent_sub_le` — powers that differ by between `a_R` and `a_R + w_R` at
  each rule `R` have exponents that differ by at most `Σ_R w_R`.
* `Skeleton.eq_solvedChargeExponent_of_forall_abs_le` — at any positive charge, `𝔵_R(k)` is the only
  number `c` for which `ln Γ̄(R) − t c` is bounded along the ray `t k`, `t ≥ 0`.
* `Skeleton.exists_forall_abs_log_chargedLfp_sub_mul_exponent_le` — the uniform estimate at every
  share vector whose ratios are those of `e^{-t k}` up to bounded factors.

## Modeling decisions

* The shares proportional to `e^{-k}` are `G.softmaxShare (−k)`; every share vector has this form,
  with `k` minus the logarithm of the shares. The powers are arbitrary real numbers: adding a
  constant at a rule changes nothing, so no normalisation of `k` is imposed.
* The exponent is defined at the unit charge; `Skeleton.tendsto_log_chargedLfp_div_exponent` proves
  that every positive charge gives the same limit.
* "Piecewise linear" is carried as: continuous, and at every point equal to one of finitely many
  linear forms, those with bounded integer coefficients over `2^{|V|}`.

## Scope

* The estimate is up to a constant factor; no limit of `Γ̄(R)·e^{-𝔵_R(k)}` is proved here.
* The constants depend on the skeleton and the charge and are not computed.
* No procedure to compute the exponent is given here.
* Share vectors only: at unnormalised shares nothing is proved here.

## Tags

solved charge, share vector, exponent, piecewise linear, dyadic rational, wall
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Powers at a rule -/

/-- **The least power** at a rule: the minimum of `k` over its productions. -/
noncomputable def leastPower (k : G.ProdFun) (R : V) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 (G.nonempty R)) (k R)

/-- The least power is at most each power at the rule. -/
lemma leastPower_le (k : G.ProdFun) (R : V) (p : G.Production R) : leastPower k R ≤ k R p :=
  Finset.inf'_le _ (Finset.mem_univ p)

/-- The least power is attained. -/
lemma exists_leastPower_eq (k : G.ProdFun) (R : V) : ∃ p, leastPower k R = k R p := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 (G.nonempty R)) (k R)
  exact ⟨p, hp⟩

/-- The least power is homogeneous under nonnegative factors. -/
lemma leastPower_smul (k : G.ProdFun) (R : V) {t : ℝ} (ht : 0 ≤ t) :
    leastPower (t • k) R = t * leastPower k R := by
  obtain ⟨p, hp⟩ := exists_leastPower_eq k R
  obtain ⟨q, hq⟩ := exists_leastPower_eq (t • k) R
  apply le_antisymm
  · rw [hp]; exact leastPower_le (t • k) R p
  · rw [hq]; exact mul_le_mul_of_nonneg_left (leastPower_le k R q) ht

/-- The logarithm of the solved charge is continuous in the logits `η`, the shares at each rule
proportional to `e^η`. Here the skeleton is productive and the charge is positive. -/
lemma continuous_log_chargedLfp_softmaxShare (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (R : V) :
    Continuous fun η => Real.log (G.chargedLfp γ (G.softmaxShare η) R) := by
  refine Continuous.log ?_ fun η => (chargedLfp_pos hG hγ (isShareVector_softmaxShare η).1 R).ne'
  refine continuous_iff_continuousAt.2 fun η => ?_
  have h := (ChargedSolveAnalytic.analyticAt_chargedLfp hG hγ
    (isShareVector_softmaxShare η).1).continuousAt
  have h2 : ContinuousAt (fun η => G.chargedLfp γ (G.softmaxShare η)) η :=
    ContinuousAt.comp (f := fun η => (γ, G.softmaxShare η))
      (g := fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) h
      (continuous_const.prodMk continuous_softmaxShare).continuousAt
  exact (continuous_apply R).continuousAt.comp h2

/-! ### Integer forms in the powers -/

/-- **An integer form in the powers**, `2^{-|V|} Σ_i n_i (k_i − min k)`, each power measured from
the least one at its rule. -/
noncomputable def powerForm (n : (Σ R, G.Production R) → ℤ) (k : G.ProdFun) : ℝ :=
  (∑ i, (n i : ℝ) * (k i.1 i.2 - leastPower k i.1)) / 2 ^ Fintype.card V

/-- An integer form in the powers is homogeneous under nonnegative factors. -/
lemma powerForm_smul (n : (Σ R, G.Production R) → ℤ) (k : G.ProdFun) {t : ℝ} (ht : 0 ≤ t) :
    powerForm n (t • k) = t * powerForm n k := by
  unfold powerForm
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leastPower_smul k i.1 ht]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The logarithm of a normalised share proportional to `e^{-k}` differs from minus its power,
measured from the least one at the rule, by at most the number of productions of the rule. -/
lemma abs_log_softmaxShare_neg_add (k : G.ProdFun) (R : V) (p : G.Production R) :
    |Real.log (G.softmaxShare (-k) R p / G.n R) + (k R p - leastPower k R)| ≤ G.n R := by
  have hn := cast_n_pos (G := G) R
  have hZ := Real.sum_exp_pos (fun q => -k R q) (G.nonempty R).some
  have h1 : Real.log (G.softmaxShare (-k) R p / G.n R) =
      -k R p - Real.log (∑ q, Real.exp (-k R q)) := by
    simp only [softmaxShare, Pi.neg_apply]
    rw [mul_div_cancel_left₀ _ hn.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
      Real.log_exp]
  obtain ⟨q, hq⟩ := exists_leastPower_eq k R
  have h2 : -leastPower k R ≤ Real.log (∑ q, Real.exp (-k R q)) := by
    rw [Real.le_log_iff_exp_le hZ, hq]
    exact Finset.single_le_sum (f := fun q => Real.exp (-k R q))
      (fun q _ => (Real.exp_pos _).le) (Finset.mem_univ q)
  have h3 : Real.log (∑ q, Real.exp (-k R q)) ≤ G.n R - leastPower k R := by
    have h4 : ∑ q, Real.exp (-k R q) ≤ G.n R * Real.exp (-leastPower k R) := by
      have : ∑ _q : G.Production R, Real.exp (-leastPower k R) =
          G.n R * Real.exp (-leastPower k R) := by
        simp [Skeleton.n]
      rw [← this]
      exact Finset.sum_le_sum fun q _ => Real.exp_le_exp.2 (by linarith [leastPower_le k R q])
    have h5 := Real.log_le_log hZ h4
    rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
    linarith [Real.log_le_self hn.le]
  rw [h1, abs_le]
  constructor <;> linarith

/-- **One integer form for the whole ray.** On a productive skeleton, at a positive charge, there
are `N` and `K` such that for all powers `k` one form with integers at most `N` is within `K` of the
logarithm of the solved charge at every point of the ray `t k`, `t ≥ 0`, the shares proportional to
`e^{-t k}`. -/
theorem exists_powerForm_near_ray (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (R : V) :
    ∃ (N : ℕ) (K : ℝ), ∀ k : G.ProdFun, ∃ n : (Σ R, G.Production R) → ℤ, (∀ i, |n i| ≤ N) ∧
      ∀ t : ℝ, 0 ≤ t →
        |Real.log (G.chargedLfp γ (G.softmaxShare (-(t • k))) R) - t * powerForm n k| ≤ K := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_abs_log_chargedLfp_sub_le hG hγ R
  let B : ℝ := ∑ i : (Σ R, G.Production R), (N : ℝ) * G.n i.1
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hP : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  let K₀ : ℝ := (N + B) / 2 ^ Fintype.card V
  have hK₀ : 0 ≤ K₀ := by positivity
  let box : Finset ((Σ R, G.Production R) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N
  have hbox : ∀ n, n ∈ box ↔ ∀ i, |n i| ≤ N := fun n => by simp [box, abs_le]
  have hnear : ∀ k : G.ProdFun, ∃ n ∈ box,
      |Real.log (G.chargedLfp γ (G.softmaxShare (-k)) R) - powerForm n k| ≤ K₀ := by
    intro k
    obtain ⟨n, hn, hb⟩ := hN _ (isShareVector_softmaxShare (-k))
    refine ⟨-n, (hbox _).2 fun i => by simpa using hn i, ?_⟩
    have e : |∑ i, (n i : ℝ) * (Real.log (G.softmaxShare (-k) i.1 i.2 / G.n i.1) +
        (k i.1 i.2 - leastPower k i.1))| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have : |(n i : ℝ)| ≤ N := by exact_mod_cast hn i
      exact mul_le_mul this (abs_log_softmaxShare_neg_add k i.1 i.2) (abs_nonneg _)
        (Nat.cast_nonneg _)
    have e2 : Real.log (G.chargedLfp γ (G.softmaxShare (-k)) R) - powerForm (-n) k =
        (2 ^ Fintype.card V * Real.log (G.chargedLfp γ (G.softmaxShare (-k)) R) -
        ∑ i, (n i : ℝ) * Real.log (G.softmaxShare (-k) i.1 i.2 / G.n i.1) +
        ∑ i, (n i : ℝ) * (Real.log (G.softmaxShare (-k) i.1 i.2 / G.n i.1) +
          (k i.1 i.2 - leastPower k i.1))) / 2 ^ Fintype.card V := by
      simp only [powerForm, mul_add, Finset.sum_add_distrib, Pi.neg_apply, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib]
      field_simp
      ring
    rw [e2, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hb e)) hP.le
  refine ⟨N, (2 * box.card + 1) * K₀, fun k => ?_⟩
  obtain ⟨c, hc, hcK⟩ := ContinuousOn.exists_near_line (box.image fun n => powerForm n k)
    hK₀ (F := fun t => Real.log (G.chargedLfp γ (G.softmaxShare (-(t • k))) R))
    ((continuous_log_chargedLfp_softmaxShare hG hγ R).comp (by fun_prop)).continuousOn
    (fun t ht => by
      obtain ⟨n, hn, hnk⟩ := hnear (t • k)
      exact ⟨powerForm n k, Finset.mem_image_of_mem _ hn, by rwa [← powerForm_smul n k ht]⟩)
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc
  refine ⟨n, (hbox n).1 hn, fun t ht => (hcK t ht).trans ?_⟩
  have : ((box.image fun n => powerForm n k).card : ℝ) ≤ box.card := by
    exact_mod_cast Finset.card_image_le
  gcongr

/-- On a productive skeleton two positive charges give logarithms of the solved charge that differ
by a bounded amount, uniformly in the powers `k` and the rules, the shares proportional to `e^{-k}`.
-/
lemma exists_forall_abs_log_chargedLfp_sub_charge_le (hG : G.Productive) {γ γ' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') :
    ∃ B : ℝ, ∀ k R, |Real.log (G.chargedLfp γ (G.softmaxShare (-k)) R) -
      Real.log (G.chargedLfp γ' (G.softmaxShare (-k)) R)| ≤ B := by
  have aux : ∀ {γ γ' : G.ProdFun}, G.IsPositiveCharge γ → G.IsPositiveCharge γ' →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k R, Real.log (G.chargedLfp γ (G.softmaxShare (-k)) R) ≤
        Real.log (G.chargedLfp γ' (G.softmaxShare (-k)) R) + B := by
    intro γ γ' hγ hγ'
    let l : ℝ := 1 + ∑ i : (Σ R, G.Production R), γ i.1 i.2 / γ' i.1 i.2
    have hnn : ∀ i : (Σ R, G.Production R), 0 ≤ γ i.1 i.2 / γ' i.1 i.2 := fun i =>
      (div_pos (hγ _ _) (hγ' _ _)).le
    have hl : 1 ≤ l := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn i)
    have hl0 : 0 < l := zero_lt_one.trans_le hl
    refine ⟨Real.log l, Real.log_nonneg hl, fun k R => ?_⟩
    have hle : ∀ R p, γ R p ≤ (l • γ') R p := by
      intro R p
      have h1 : γ R p / γ' R p ≤ l := by
        have := Finset.single_le_sum
          (f := fun i : (Σ R, G.Production R) => γ i.1 i.2 / γ' i.1 i.2)
          (fun i _ => hnn i) (Finset.mem_univ ⟨R, p⟩)
        simp only at this
        linarith
      exact (div_le_iff₀ (hγ' R p)).1 h1
    have h2 := SolveSensitivity.chargedLfp_mono_charge hG hγ
      (γ' := l • γ') (fun R p => mul_pos hl0 (hγ' R p)) (isShareVector_softmaxShare (-k)).1 hle R
    rw [ChargeRescale.chargedLfp_smul G γ' _ hl0.le] at h2
    have h3 := Real.log_le_log (chargedLfp_pos hG hγ (isShareVector_softmaxShare (-k)).1 R) h2
    rw [Pi.smul_apply, smul_eq_mul, Real.log_mul hl0.ne'
      (chargedLfp_pos hG hγ' (isShareVector_softmaxShare (-k)).1 R).ne'] at h3
    linarith
  obtain ⟨B, hB, h⟩ := aux hγ hγ'
  obtain ⟨B', hB', h'⟩ := aux hγ' hγ
  refine ⟨B + B', fun k R => ?_⟩
  have := h k R
  have := h' k R
  rw [abs_le]
  constructor <;> linarith

/-- On a productive skeleton, at the unit charge, the logarithm of the solved charge is nonnegative,
the shares proportional to `e^{-k}`. -/
lemma log_chargedLfp_unitCharge_nonneg (hG : G.Productive) (k : G.ProdFun) (R : V) :
    0 ≤ Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-k)) R) := by
  have hγ : G.IsPositiveCharge G.unitCharge := G.isPositiveCharge_unitCharge
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ (isShareVector_softmaxShare (-k)).1 hG
  have hpos := chargedLfp_pos hG hγ (isShareVector_softmaxShare (-k)).1 R
  refine Real.log_nonneg ?_
  have h1 := sum_mul_inv_prodCharge_fixed hfix R
  have h2 : ∑ p, G.softmaxShare (-k) R p *
      (G.prodCharge G.unitCharge (G.chargedLfp G.unitCharge (G.softmaxShare (-k))) p)⁻¹ ≤
      ∑ p, G.softmaxShare (-k) R p := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine mul_le_of_le_one_right ((isShareVector_softmaxShare (-k)).1 R p).le
      (inv_le_one_of_one_le₀ ?_)
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hfix.1 S))
  rw [h1, (isShareVector_softmaxShare (-k)).2 R, div_le_iff₀ hpos] at h2
  exact le_of_mul_le_mul_left (by linarith) (cast_n_pos (G := G) R)

/-! ### The exponent -/

variable (G) in
/-- **The exponent of the solved charge** at a rule in the powers `k`: the limit of `ln Γ̄(R)/t` as
`t → ∞`, at the unit charge and at the share vector whose shares are proportional to `e^{-t k}` at
each rule. On a productive skeleton the limit exists (`tendsto_log_chargedLfp_div_exponent`). JUNK
VALUE: off productive skeletons no limit is proved and the value is that of `limUnder`. -/
noncomputable def solvedChargeExponent (k : G.ProdFun) (R : V) : ℝ :=
  limUnder atTop fun t : ℝ =>
    Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) R) / t

section Exponent

variable (hG : G.Productive)

include hG

/-- On a productive skeleton, at the unit charge, the exponent of a rule is an integer form in the
powers with a uniform bound on its integers, and `t` times the exponent stays at bounded distance
from the logarithm of the solved charge along the ray `t k`, `t ≥ 0`, the shares proportional to
`e^{-t k}`, uniformly in the powers. -/
theorem exists_powerForm_eq_exponent (R : V) :
    ∃ (N : ℕ) (K : ℝ), ∀ k : G.ProdFun,
      (∃ n : (Σ R, G.Production R) → ℤ, (∀ i, |n i| ≤ N) ∧
        G.solvedChargeExponent k R = powerForm n k) ∧
      ∀ t : ℝ, 0 ≤ t → |Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) R) -
        t * G.solvedChargeExponent k R| ≤ K := by
  obtain ⟨N, K, h⟩ := exists_powerForm_near_ray hG G.isPositiveCharge_unitCharge R
  refine ⟨N, K, fun k => ?_⟩
  obtain ⟨n, hn, hK⟩ := h k
  have e : G.solvedChargeExponent k R = powerForm n k :=
      (Real.tendsto_div_atTop_of_near_line hK).limUnder_eq
  exact ⟨⟨n, hn, e⟩, by rwa [e]⟩

/-- **The estimate along rays, uniform in the powers and the time**: on a productive skeleton, at a
positive charge, there is `K` with `|ln Γ̄(R) − t 𝔵_R(k)| ≤ K` at every rule, at all powers `k` and
all `t ≥ 0`, the shares proportional to `e^{-t k}`. -/
theorem exists_forall_abs_log_chargedLfp_sub_mul_le {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : G.ProdFun) (t : ℝ), 0 ≤ t → ∀ R,
      |Real.log (G.chargedLfp γ (G.softmaxShare (-(t • k))) R) -
        t * G.solvedChargeExponent k R| ≤ K := by
  obtain ⟨B, hB⟩ := exists_forall_abs_log_chargedLfp_sub_charge_le hG hγ
    G.isPositiveCharge_unitCharge
  choose N K h using exists_powerForm_eq_exponent hG
  refine ⟨|B| + ∑ R, |K R|, add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun k t ht R => ?_⟩
  have h2 := (h R k).2 t ht
  have h3 : |K R| ≤ ∑ R, |K R| :=
    Finset.single_le_sum (f := fun R => |K R|) (fun _ _ => abs_nonneg _) (Finset.mem_univ R)
  have h4 := hB (t • k) R
  have h5 := le_abs_self (K R)
  have h6 := le_abs_self B
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith

/-- **Homogeneity**: the exponent at the powers `t k`, `t ≥ 0`, is `t` times the exponent at `k`, on
a productive skeleton. -/
theorem solvedChargeExponent_smul (k : G.ProdFun) {t : ℝ} (ht : 0 ≤ t) (R : V) :
    G.solvedChargeExponent (t • k) R = t * G.solvedChargeExponent k R := by
  obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG G.isPositiveCharge_unitCharge
  refine Real.eq_of_near_line (K' := K) (F := fun s =>
    Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(s • t • k))) R))
    (fun s hs => hK (t • k) s hs R) fun s hs => ?_
  have := hK k (s * t) (mul_nonneg hs ht) R
  rwa [mul_smul, mul_assoc] at this

/-- **The uniform estimate.** On a productive skeleton, at a positive charge, there is `K` with
`|ln Γ̄(R) − 𝔵_R(k)| ≤ K` at all powers `k` and every rule, the shares proportional to `e^{-k}`.
Every share vector is of this form, so this compares the solved charge with the exponent at every
share vector. -/
theorem exists_forall_abs_log_chargedLfp_sub_exponent_le {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : G.ProdFun) (R : V),
      |Real.log (G.chargedLfp γ (G.softmaxShare (-k)) R) - G.solvedChargeExponent k R| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG hγ
  exact ⟨K, hK0, fun k R => by simpa using hK k 1 zero_le_one R⟩

/-- **The exponent does not read the charge**: on a productive skeleton, at every positive charge,
`ln Γ̄(R)/t` tends to it as `t → ∞`, the shares proportional to `e^{-t k}`. -/
theorem tendsto_log_chargedLfp_div_exponent {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (k : G.ProdFun) (R : V) :
    Tendsto (fun t : ℝ => Real.log (G.chargedLfp γ (G.softmaxShare (-(t • k))) R) / t) atTop
      (𝓝 (G.solvedChargeExponent k R)) := by
  obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG hγ
  exact Real.tendsto_div_atTop_of_near_line fun t ht => hK k t ht R

/-- **Uniqueness.** On a productive skeleton, at any positive charge, the exponent is the only
number `c` for which `ln Γ̄(R) − t c` is bounded for `t ≥ 0`, the shares proportional to `e^{-t k}`.
-/
theorem eq_solvedChargeExponent_of_forall_abs_le {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {k : G.ProdFun} {R : V} {c K : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      |Real.log (G.chargedLfp γ (G.softmaxShare (-(t • k))) R) - t * c| ≤ K) :
    c = G.solvedChargeExponent k R := by
  obtain ⟨K', _, hK'⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG hγ
  exact Real.eq_of_near_line h fun t ht => hK' k t ht R

/-- On a productive skeleton the exponent is nonnegative. -/
theorem solvedChargeExponent_nonneg (k : G.ProdFun) (R : V) : 0 ≤ G.solvedChargeExponent k R :=
  ge_of_tendsto (tendsto_log_chargedLfp_div_exponent hG G.isPositiveCharge_unitCharge k R) <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_nonneg (log_chargedLfp_unitCharge_nonneg hG (t • k) R) ht

/-- A constant added to the powers of each rule does not change the exponent, on a productive
skeleton. -/
theorem solvedChargeExponent_add_row (k : G.ProdFun) (c : V → ℝ) (R : V) :
    G.solvedChargeExponent (fun S p => k S p + c S) R = G.solvedChargeExponent k R := by
  obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG G.isPositiveCharge_unitCharge
  refine eq_solvedChargeExponent_of_forall_abs_le hG G.isPositiveCharge_unitCharge (K := K)
    fun t ht => ?_
  have e : G.softmaxShare (-(t • k)) =
      G.softmaxShare (-(t • fun S (p : G.Production S) => k S p + c S)) := by
    rw [← softmaxShare_gauge G (-(t • k)) fun S => -(t * c S)]
    congr 1
    funext S p
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact hK _ t ht R

/-- **How far the exponent moves.** On a productive skeleton, if at each rule `R` the powers change
by between `a_R` and `a_R + w_R`, every exponent changes by at most the sum of the `w_R`, up or
down. -/
theorem solvedChargeExponent_sub_le {k k' : G.ProdFun} {a w : V → ℝ}
    (ha : ∀ R p, a R ≤ k' R p - k R p) (hw : ∀ R p, k' R p - k R p ≤ a R + w R) (s : V) :
    |G.solvedChargeExponent k' s - G.solvedChargeExponent k s| ≤ ∑ R, w R := by
  classical
  have h1 := G.isPositiveCharge_unitCharge
  have hw0 : ∀ R, 0 ≤ w R := fun R => by
    obtain ⟨p⟩ := G.nonempty R
    linarith [ha R p, hw R p]
  have hlim := ((tendsto_log_chargedLfp_div_exponent hG h1 k' s).sub
    (tendsto_log_chargedLfp_div_exponent hG h1 k s)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine (IsShareVector.abs_log_chargedLfp_sub_le h1 (isShareVector_softmaxShare (-(t • k)))
    (isShareVector_softmaxShare (-(t • k'))) hG s).trans ?_
  have hspread : ∀ R, Real.log (shareSpread (G.softmaxShare (-(t • k)))
      (G.softmaxShare (-(t • k'))) R) ≤ w R * t := by
    intro R
    let Z := ∑ q, Real.exp ((-(t • k)) R q)
    let Z' := ∑ q, Real.exp ((-(t • k')) R q)
    have hZ : 0 < Z := Real.sum_exp_pos _ (G.nonempty R).some
    have hZ' : 0 < Z' := Real.sum_exp_pos _ (G.nonempty R).some
    have hn := cast_n_pos (G := G) R
    have hr : ∀ p, G.softmaxShare (-(t • k')) R p / G.softmaxShare (-(t • k)) R p =
        Z / Z' * Real.exp (-(t * (k' R p - k R p))) := by
      intro p
      have e : Real.exp (-(t * (k' R p - k R p))) =
          Real.exp ((-(t • k')) R p) / Real.exp ((-(t • k)) R p) := by
        rw [← Real.exp_sub]
        congr 1
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      have := (Real.exp_pos ((-(t • k)) R p)).ne'
      change G.n R * (_ / Z') / (G.n R * (_ / Z)) = _
      field_simp
    have hu : Finset.univ.sup' (Finset.univ_nonempty_iff.2 (G.nonempty R))
        (fun p => G.softmaxShare (-(t • k')) R p / G.softmaxShare (-(t • k)) R p) ≤
        Z / Z' * Real.exp (-(t * a R)) := by
      refine Finset.sup'_le _ _ fun p _ => ?_
      rw [hr p]
      gcongr
      exact ha R p
    have hl : Z / Z' * Real.exp (-(t * (a R + w R))) ≤
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 (G.nonempty R))
        (fun p => G.softmaxShare (-(t • k')) R p / G.softmaxShare (-(t • k)) R p) := by
      refine Finset.le_inf' _ _ fun p _ => ?_
      rw [hr p]
      gcongr
      exact hw R p
    have hl0 : 0 < Z / Z' * Real.exp (-(t * (a R + w R))) := by positivity
    have h2 : shareSpread (G.softmaxShare (-(t • k))) (G.softmaxShare (-(t • k'))) R ≤
        Real.exp (w R * t) := by
      rw [shareSpread, div_le_iff₀ (hl0.trans_le hl)]
      refine hu.trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le))
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    exact (Real.log_le_iff_le_exp (one_pos.trans_le (one_le_shareSpread
      (isShareVector_softmaxShare _).1 (isShareVector_softmaxShare _).1 R))).2 h2
  refine (Finset.sum_le_sum fun R _ => hspread R).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun R _ _ => mul_nonneg (hw0 R) ht.le

/-- **The exponent is continuous** in the powers, on a productive skeleton. -/
theorem continuous_solvedChargeExponent : Continuous fun k : G.ProdFun =>
    G.solvedChargeExponent k := by
  refine continuous_pi fun R => ?_
  obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG G.isPositiveCharge_unitCharge
  have hlim : TendstoUniformly (fun (i : ℕ) (k : G.ProdFun) =>
      Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(((i : ℝ) + 1) • k))) R) / (i + 1))
      (fun k => G.solvedChargeExponent k R) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun i : ℕ => K / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi k
    have hi0 : (0 : ℝ) < i + 1 := by positivity
    have e : G.solvedChargeExponent k R -
        Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(((i : ℝ) + 1) • k))) R) / (i + 1) =
        -((Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(((i : ℝ) + 1) • k))) R) -
          (i + 1) * G.solvedChargeExponent k R) / (i + 1)) := by
      field_simp
      ring
    rw [Real.dist_eq, e, abs_neg, abs_div, abs_of_pos hi0]
    exact (div_le_div_of_nonneg_right (hK k _ hi0.le R) hi0.le).trans_lt hi
  refine hlim.continuous (Eventually.of_forall fun i => ?_).frequently
  exact ((continuous_log_chargedLfp_softmaxShare hG G.isPositiveCharge_unitCharge R).comp
    (continuous_const_smul _).neg).div_const _

/-- **The exponent is dyadic and piecewise linear.** On a productive skeleton there is `N` such that
at all powers `k` and every rule `R` there are integers `a_p`, at most `N` in absolute value and of
sum zero over the productions of each rule, with `2^{|V|} 𝔵_R(k) = Σ_p a_p k_p`. There are finitely
many such families of integers, and the exponent is continuous (`continuous_solvedChargeExponent`).
-/
theorem exists_int_forms_exponent :
    ∃ N : ℕ, ∀ (k : G.ProdFun) (R : V), ∃ a : ∀ S, G.Production S → ℤ, (∀ S p, |a S p| ≤ N) ∧
      (∀ S, ∑ p, a S p = 0) ∧
      2 ^ Fintype.card V * G.solvedChargeExponent k R = ∑ S, ∑ p, (a S p : ℝ) * k S p := by
  classical
  choose N K h using exists_powerForm_eq_exponent hG
  choose n hn he using fun R k => (h R k).1
  let P : ℕ := Fintype.card (Σ R, G.Production R)
  refine ⟨∑ R, N R * (1 + P), fun k R => ?_⟩
  choose q hq using exists_leastPower_eq k
  refine ⟨fun S p => n R k ⟨S, p⟩ - if p = q S then ∑ p, n R k ⟨S, p⟩ else 0, ?_, ?_, ?_⟩
  · intro S p
    have hNR : N R * (1 + P) ≤ ∑ R, N R * (1 + P) :=
      Finset.single_le_sum (f := fun R => N R * (1 + P)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ R)
    have hs : |if p = q S then ∑ p, n R k ⟨S, p⟩ else 0| ≤ (N R * P : ℕ) := by
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun p _ => hn R k ⟨S, p⟩).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact_mod_cast Fintype.card_le_of_injective (fun p => (⟨S, p⟩ : Σ R, G.Production R))
          sigma_mk_injective
      · rw [abs_zero]; exact Int.natCast_nonneg _
    have h2 := hn R k ⟨S, p⟩
    refine (abs_sub _ _).trans ?_
    calc _ ≤ (N R : ℤ) + (N R * P : ℕ) := add_le_add h2 hs
      _ = ((N R * (1 + P) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast hNR
  · intro S
    simp [Finset.sum_sub_distrib]
  · have hP : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
    rw [he R k]
    simp only [powerForm]
    rw [mul_div_cancel₀ _ hP, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    have e : ∑ p, ((if p = q S then ∑ p, n R k ⟨S, p⟩ else 0 : ℤ) : ℝ) * k S p =
        ∑ p, (n R k ⟨S, p⟩ : ℝ) * leastPower k S := by
      rw [Finset.sum_eq_single (q S) (fun p _ hp => by simp [hp]) (by simp), if_pos rfl, hq S,
        Int.cast_sum, Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, Int.cast_sub, sub_mul]
    rw [e]

/-- **The solved charge along vanishing shares.** On a productive skeleton, at a positive charge,
there are constants `0 < c ≤ C` with `c·ε^{-𝔵_R(k)} ≤ Γ̄(R) ≤ C·ε^{-𝔵_R(k)}` at all powers `k`, all
`ε ∈ (0, 1]` and every rule, the share of `p` proportional to `ε^{k_p}` at its rule. -/
theorem exists_forall_rpow_exponent_bounds {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (k : G.ProdFun) (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ R,
      c * ε ^ (-G.solvedChargeExponent k R) ≤
          G.chargedLfp γ (fun R p => G.n R * (ε ^ k R p / ∑ q, ε ^ k R q)) R ∧
        G.chargedLfp γ (fun R p => G.n R * (ε ^ k R p / ∑ q, ε ^ k R q)) R ≤
          C * ε ^ (-G.solvedChargeExponent k R) := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG hγ
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Real.exp_le_exp.2 (by linarith),
    fun k ε he he1 R => ?_⟩
  have ht : 0 ≤ -Real.log ε := neg_nonneg.2 (Real.log_nonpos he.le he1)
  have e1 : (fun R p => G.n R * (ε ^ k R p / ∑ q, ε ^ k R q)) =
      G.softmaxShare (-(-Real.log ε • k)) := by
    funext R p
    simp [softmaxShare, Real.rpow_def_of_pos he]
  rw [e1]
  have h3 := abs_le.1 (hK k _ ht R)
  have hp := chargedLfp_pos hG hγ (isShareVector_softmaxShare (-(-Real.log ε • k))).1 R
  rw [Real.rpow_def_of_pos he, ← Real.exp_add, ← Real.exp_add, ← Real.le_log_iff_exp_le hp,
    ← Real.log_le_iff_le_exp hp]
  constructor <;> linarith

/-- **Shares known up to bounded factors.** On a productive skeleton, at a positive charge, there is
`K` such that at every share vector `m`, all powers `k`, all `t ≥ 0` and `B`: if at every rule the
ratios `m_p/m_q` agree with `e^{-t(k_p − k_q)}` up to a factor of at most `e^B`, then
`|ln Γ̄(R) − t 𝔵_R(k)| ≤ K + |V|·B` at every rule. -/
theorem exists_forall_abs_log_chargedLfp_sub_mul_exponent_le {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : G.ProdFun), G.IsShareVector m → ∀ (k : G.ProdFun) (t B : ℝ), 0 ≤ t →
      (∀ R p q, |Real.log (m R p) - Real.log (m R q) + t * (k R p - k R q)| ≤ B) →
      ∀ R, |Real.log (G.chargedLfp γ m R) - t * G.solvedChargeExponent k R| ≤
        K + Fintype.card V * B := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_log_chargedLfp_sub_exponent_le hG hγ
  refine ⟨K, hK0, fun m hm k t B ht hB R => ?_⟩
  have h1 := hK (-G.shareLogits m) R
  rw [neg_neg, show G.softmaxShare (G.shareLogits m) = m from
    softmaxShare_log_eq G hm.1 hm.2] at h1
  choose p hp using fun S => Finset.exists_min_image Finset.univ
    (fun p => (-G.shareLogits m) S p - (t • k) S p) (Finset.univ_nonempty_iff.2 (G.nonempty S))
  have h2 := solvedChargeExponent_sub_le hG (k := t • k) (k' := -G.shareLogits m)
    (a := fun S => (-G.shareLogits m) S (p S) - (t • k) S (p S)) (w := fun _ => B)
    (fun S q => (hp S).2 q (Finset.mem_univ q)) (fun S q => by
      have := (abs_le.1 (hB S (p S) q)).2
      simp only [Pi.neg_apply, shareLogits_apply, Pi.smul_apply, smul_eq_mul]
      linarith) R
  rw [solvedChargeExponent_smul hG k ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end Exponent

end Skeleton

end PricedGrammars
