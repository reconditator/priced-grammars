/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SolvedChargeExponent
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Pricing.MaskLimitOperator
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality
import PricedGrammars.Pricing.UnitChargePositive
import PricedGrammars.Skeleton.ProductiveDepthDecreasingProduction

/-!
# When the exponent of the solved charge is positive

On a productive skeleton let the shares at every rule be proportional to `ε^{k_p}`, `ε → 0`. At a
positive charge the solved charge of a rule stays bounded exactly when the productions of least
power *finish* the rule: some derivation from it uses only these productions, whose shares do not
vanish. At every other rule the exponent is at least half the least positive excess of a power over
the least power at its rule. This gives the speed at which the solved charge grows as share vectors
tend to a closed share vector, when their ratios follow such powers: at a rule that the support of
the limit does not finish it grows like a positive power, and at a rule that the support finishes it
is bounded.

## Main definitions

* `Skeleton.leastPowerMask` — the productions of least power at every rule; every rule keeps one
  (`Skeleton.isKeptSet_leastPowerMask`).

## Main results

On a productive skeleton:

* `Skeleton.solvedChargeExponent_le_of_references` — a rule's exponent is at most the excess of the
  power of any of its productions over the least one plus any nonnegative bound on the exponents of
  the references of the production.
* `Skeleton.solvedChargeExponent_eq_zero_iff` — `𝔵_R(k) = 0` exactly when `R` is productive using
  the productions of least power alone.
* `Skeleton.half_le_solvedChargeExponent` — otherwise `𝔵_R(k)` is at least half of any lower bound
  on the positive excesses.
* `Skeleton.solvedChargeExponent_le_depth_mul` — `𝔵_R(k)` is at most the productive depth of `R`
  times the greatest excess.
* `Skeleton.exists_forall_abs_log_chargedLfp_sub_exponent_neg_log_le` — at a positive charge
  `|ln Γ̄_m(R) − 𝔵_R(−ln m)| ≤ K` at every share vector `m`, with one `K`.
* `Skeleton.exists_forall_abs_log_chargedLfp_sub_le_of_ratio_bound`,
  `Skeleton.tendsto_log_chargedLfp_div_of_tendsto_closedShare`,
  `Skeleton.tendsto_log_iSup_chargedLfp_div_of_tendsto_closedShare` — at a positive charge, along
  share vectors whose ratios are those of `e^{-s k}` up to bounded factors, with `s → ∞` and a limit
  `m̄`: the support of `m̄` is the set of productions of least power, `ln Γ̄(R) − s 𝔵_R(k)` is
  bounded, `ln Γ̄(R)/s` tends to `𝔵_R(k)`, which is positive exactly at the rules that the support
  of `m̄` does not finish, and the logarithm of the greatest solved charge over `s` tends to the
  greatest exponent, positive exactly when the support of `m̄` leaves a rule unproductive.
* `Skeleton.exists_tendsto_closedShare_of_leastPowerMask_eq` — such share vectors exist for every
  closed share vector and all powers whose productions of least power are its support.

## Modeling decisions

* "Can finish using some productions only" is `Skeleton.IsMaskProductive`: productive with every
  production taken from the given sets. At a kept set it is productivity of the subgraph.
* An approach is a family of share vectors over any filter, with a real parameter that tends to
  infinity; only the ratios of the shares at a rule are compared with the powers.

## Scope

* The approaches are by share vectors; at unnormalised shares nothing is proved here.
* An approach whose shares are not comparable to powers of one parameter has the uniform estimate at
  each of its points and no limit statement in this module.

## Tags

solved charge, exponent, wall, closed share vector, productive, rate of divergence
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The productions of least power -/

open Classical in
/-- **The productions of least power** at every rule. -/
noncomputable def leastPowerMask (k : G.ProdFun) (R : V) : Finset (G.Production R) :=
  Finset.univ.filter fun p => k R p = leastPower k R

/-- Membership in the productions of least power. -/
lemma mem_leastPowerMask {k : G.ProdFun} {R : V} {p : G.Production R} :
    p ∈ leastPowerMask k R ↔ k R p = leastPower k R := by
  simp [leastPowerMask]

/-- Every rule has a production of least power. -/
lemma isKeptSet_leastPowerMask (k : G.ProdFun) : G.IsKeptSet (leastPowerMask k) := fun R => by
  obtain ⟨p, hp⟩ := exists_leastPower_eq k R
  exact ⟨p, mem_leastPowerMask.2 hp.symm⟩

/-- The excesses over the least power that are positive have a common positive lower bound. -/
lemma exists_pos_le_excess (k : G.ProdFun) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R, ∀ p ∉ leastPowerMask k R, leastPower k R + δ ≤ k R p := by
  classical
  let f : (Σ R, G.Production R) → ℝ := fun i =>
    if i.2 ∈ leastPowerMask k i.1 then 1 else k i.1 i.2 - leastPower k i.1
  have hf : ∀ i, 0 < f i := by
    intro i
    by_cases h : i.2 ∈ leastPowerMask k i.1
    · simp [f, h]
    · have h1 : k i.1 i.2 ≠ leastPower k i.1 := fun e => h (mem_leastPowerMask.2 e)
      have h2 := lt_of_le_of_ne (leastPower_le k i.1 i.2) h1.symm
      simp only [f, h, if_false]
      linarith
  obtain ⟨δ, hδ, h⟩ := Finite.exists_pos_le_of_forall_pos hf
  refine ⟨δ, hδ, fun R p hp => ?_⟩
  have := h ⟨R, p⟩
  simp only [f, hp, if_false] at this
  linarith

/-! ### Bounds of the exponent -/

/-- On a productive skeleton, at a positive charge and a share vector, the solved charge of a rule
is at most the charge through any of its productions times the production count over the share. -/
lemma IsShareVector.chargedLfp_le_mul_prodCharge (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    G.chargedLfp γ m R ≤ G.n R / m R p * G.prodCharge γ (G.chargedLfp γ m) p := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have h1 := sum_mul_inv_prodCharge_fixed hfix R
  have hp : ∀ q : G.Production R, 0 < G.prodCharge γ (G.chargedLfp γ m) q := fun q =>
    prodCharge_pos_of_pos_charge hγ (fun S => (chargedLfp_pos hG hγ hm.1 S).le) q
  have h2 : m R p * (G.prodCharge γ (G.chargedLfp γ m) p)⁻¹ ≤
      G.n R / G.chargedLfp γ m R := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun q => m R q * (G.prodCharge γ (G.chargedLfp γ m) q)⁻¹)
      (fun q _ => (mul_pos (hm.1 R q) (inv_pos.2 (hp q))).le) (Finset.mem_univ p)
  have h3 := chargedLfp_pos hG hγ hm.1 R
  have h4 := hm.1 R p
  have h5 := hp p
  rw [← div_eq_mul_inv, div_le_div_iff₀ h5 h3] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ h4]
  linarith

section Bounds

variable (hG : G.Productive)

include hG

/-- On a productive skeleton, a bound `ln Γ̄(R) ≤ t c + C` along the ray `t k`, `t > 0`, at the unit
charge and the shares proportional to `e^{-t k}`, bounds the exponent by `c`. -/
lemma solvedChargeExponent_le_of_forall_le {k : G.ProdFun} {R : V} {c C : ℝ}
    (h : ∀ t : ℝ, 0 < t →
      Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) R) ≤ t * c + C) :
    G.solvedChargeExponent k R ≤ c := by
  have h0 : Tendsto (fun t : ℝ => c + C / t) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h0
  refine le_of_tendsto_of_tendsto
    (tendsto_log_chargedLfp_div_exponent hG G.isPositiveCharge_unitCharge k R) h0 ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne', mul_comm c]
  exact h t ht

/-- On a productive skeleton, a bound `t c − C ≤ ln Γ̄(R)` along the ray `t k`, `t > 0`, at the unit
charge and the shares proportional to `e^{-t k}`, bounds the exponent from below by `c`. -/
lemma le_solvedChargeExponent_of_forall_le {k : G.ProdFun} {R : V} {c C : ℝ}
    (h : ∀ t : ℝ, 0 < t →
      t * c - C ≤ Real.log (G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) R)) :
    c ≤ G.solvedChargeExponent k R := by
  have h0 : Tendsto (fun t : ℝ => c - C / t) atTop (𝓝 (c - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h0
  refine le_of_tendsto_of_tendsto h0
    (tendsto_log_chargedLfp_div_exponent hG G.isPositiveCharge_unitCharge k R) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [le_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne', mul_comm c]
  exact h t ht

/-- **One production bounds the exponent.** On a productive skeleton, if `b ≥ 0` bounds the
exponents of the references of a production `p` of `R`, the exponent of `R` is at most `b` plus the
excess of the power of `p` over the least power at `R`. -/
theorem solvedChargeExponent_le_of_references (k : G.ProdFun) {R : V} (p : G.Production R) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ S, G.mult R p S ≠ 0 → G.solvedChargeExponent k S ≤ b) :
    G.solvedChargeExponent k R ≤ k R p - leastPower k R + b := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG
    G.isPositiveCharge_unitCharge
  let M : ℝ := 1 + ∑ S, (G.mult R p S : ℝ) * Real.exp K
  have hM : 0 < M := by positivity
  refine solvedChargeExponent_le_of_forall_le hG (C := G.n R + Real.log M) fun t ht => ?_
  have hm := isShareVector_softmaxShare (G := G) (-(t • k))
  have hpos := chargedLfp_pos hG G.isPositiveCharge_unitCharge hm.1
  have h1 := hm.chargedLfp_le_mul_prodCharge hG G.isPositiveCharge_unitCharge R p
  have hbt : 1 ≤ Real.exp (t * b) := Real.one_le_exp (mul_nonneg ht.le hb)
  have h2 : G.prodCharge G.unitCharge
      (G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k)))) p ≤ M * Real.exp (t * b) := by
    simp only [prodCharge, unitCharge, M]
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add hbt (Finset.sum_le_sum fun S _ => ?_)
    by_cases hS : G.mult R p S = 0
    · simp [hS]
    · rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← Real.log_le_iff_le_exp (hpos S)]
      have := (abs_le.1 (hK k t ht.le S)).2
      have := mul_le_mul_of_nonneg_left (h S hS) ht.le
      linarith
  have hn := cast_n_pos (G := G) R
  have h3 : 0 < G.n R / G.softmaxShare (-(t • k)) R p := div_pos hn (hm.1 R p)
  have h4 := Real.log_le_log (hpos R) (h1.trans (mul_le_mul_of_nonneg_left h2 h3.le))
  rw [Real.log_mul h3.ne' (by positivity), Real.log_mul hM.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h4
  have h5 := (abs_le.1 (abs_log_softmaxShare_neg_add (t • k) R p)).1
  rw [leastPower_smul _ _ ht.le, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at h5
  have h6 : Real.log (G.n R / G.softmaxShare (-(t • k)) R p) =
      -Real.log (G.softmaxShare (-(t • k)) R p / G.n R) := by
    rw [← Real.log_inv, inv_div]
  rw [h6] at h4
  nlinarith

/-- **Depth times excess bounds the exponent.** On a productive skeleton, if no power exceeds the
least power at its rule by more than `w`, the exponent of `R` is at most the productive depth of `R`
times `w`. -/
theorem solvedChargeExponent_le_depth_mul {k : G.ProdFun} {w : ℝ}
    (hw : ∀ R p, k R p - leastPower k R ≤ w) (R : V) :
    G.solvedChargeExponent k R ≤ G.depth R * w := by
  have hw0 : ∀ R : V, 0 ≤ w := fun R => by
    obtain ⟨p⟩ := G.nonempty R
    linarith [hw R p, leastPower_le k R p]
  induction hd : G.depth R using Nat.strong_induction_on generalizing R with
  | _ d ih =>
    obtain ⟨p, hp⟩ := G.exists_witness_production_isProductive (hG R)
    have hd0 : (0 : ℝ) ≤ (d - 1 : ℕ) := Nat.cast_nonneg _
    have h1 := solvedChargeExponent_le_of_references hG k p (mul_nonneg hd0 (hw0 R)) fun S hS => by
      have h2 := (hp S hS).2
      refine (ih _ (hd ▸ h2) S rfl).trans (mul_le_mul_of_nonneg_right ?_ (hw0 R))
      exact_mod_cast (by omega : G.depth S ≤ d - 1)
    have hd1 : 1 ≤ d := by
      by_contra h0
      have h3 := G.mem_prodStage_depth (hG R)
      rw [hd, (by omega : d = 0)] at h3
      exact h3
    rw [Nat.cast_sub hd1, Nat.cast_one] at h1
    linarith [hw R p]

/-- **A rule that the productions of least power do not finish has a positive exponent**, at least
half of any lower bound `δ` on the positive excesses, on a productive skeleton. -/
theorem half_le_solvedChargeExponent {k : G.ProdFun} {δ : ℝ}
    (hδ : ∀ R, ∀ p ∉ leastPowerMask k R, leastPower k R + δ ≤ k R p) {R : V}
    (hR : ¬ G.IsMaskProductive (leastPowerMask k) R) :
    δ / 2 ≤ G.solvedChargeExponent k R := by
  classical
  let U : Finset V := Finset.univ.filter fun S => ¬ G.IsMaskProductive (leastPowerMask k) S
  have hRU : R ∈ U := by simp [U, hR]
  let D : ℝ := ∑ S, ∑ _p : G.Production S, Real.exp (G.n S)
  have hD : 0 ≤ D :=
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine le_solvedChargeExponent_of_forall_le hG (C := Real.log (2 * (D + 1)) / 2) fun t ht => ?_
  have hm := isShareVector_softmaxShare (G := G) (-(t • k))
  have hγ := G.isPositiveCharge_unitCharge
  set Γ := G.chargedLfp G.unitCharge (G.softmaxShare (-(t • k))) with hΓ
  have hpos : ∀ S, 0 < Γ S := chargedLfp_pos hG hγ hm.1
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image U Γ ⟨R, hRU⟩
  have hA' : ¬ G.IsMaskProductive (leastPowerMask k) A := (Finset.mem_filter.1 hA).2
  set y := Γ A with hy
  have hy0 : 0 < y := hpos A
  have hge1 : ∀ p : G.Production A, 1 ≤ G.prodCharge G.unitCharge Γ p := fun p => by
    simp only [prodCharge, unitCharge]
    linarith [Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.mult A p S)) (hpos S).le]
  have hn := cast_n_pos (G := G) A
  have hfix := sum_mul_inv_prodCharge_fixed
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG) A
  rw [← hΓ, ← hy, div_eq_mul_inv] at hfix
  have hterm : ∀ p : G.Production A, G.softmaxShare (-(t • k)) A p *
      (G.prodCharge G.unitCharge Γ p)⁻¹ ≤ G.softmaxShare (-(t • k)) A p * (1 + y)⁻¹ +
        G.n A * (Real.exp (G.n A) * Real.exp (-(t * δ))) := by
    intro p
    have h0 := (hm.1 A p)
    by_cases hp : p ∈ leastPowerMask k A
    · obtain ⟨S, hS, hSU⟩ : ∃ S, G.mult A p S ≠ 0 ∧ S ∈ U := by
        by_contra hcon
        push Not at hcon
        exact hA' (.step p hp fun S hS => by simpa [U] using hcon S hS)
      have h1 : 1 + y ≤ G.prodCharge G.unitCharge Γ p := by
        simp only [prodCharge, unitCharge]
        have h2 : (G.mult A p S : ℝ) * Γ S ≤ ∑ S, (G.mult A p S : ℝ) * Γ S :=
          Finset.single_le_sum (f := fun S => (G.mult A p S : ℝ) * Γ S)
            (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hpos S).le) (Finset.mem_univ S)
        have h3 : (1 : ℝ) ≤ G.mult A p S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
        have h4 := hmin S hSU
        nlinarith [hpos S]
      have h5 := mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) h1) h0.le
      have : 0 ≤ G.n A * (Real.exp (G.n A) * Real.exp (-(t * δ))) := by positivity
      linarith
    · have h1 := (abs_le.1 (abs_log_softmaxShare_neg_add (t • k) A p)).2
      rw [leastPower_smul _ _ ht.le, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hδ A p hp) ht.le
      have h3 : G.softmaxShare (-(t • k)) A p / G.n A ≤
          Real.exp (G.n A) * Real.exp (-(t * δ)) := by
        rw [← Real.exp_add, ← Real.log_le_iff_le_exp (div_pos h0 hn)]
        linarith
      rw [div_le_iff₀ hn] at h3
      have h4 := mul_le_of_le_one_right h0.le (inv_le_one_of_one_le₀ (hge1 p))
      have : 0 ≤ G.softmaxShare (-(t • k)) A p * (1 + y)⁻¹ := by positivity
      linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
  rw [hfix, Finset.sum_add_distrib, ← Finset.sum_mul, hm.2 A, ← Finset.mul_sum,
    ← mul_add, mul_le_mul_iff_right₀ hn] at hsum
  have hDA : ∑ _p : G.Production A, Real.exp (G.n A) * Real.exp (-(t * δ)) ≤
      (D + 1) * Real.exp (-(t * δ)) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Finset.single_le_sum (f := fun S => ∑ _p : G.Production S, Real.exp (G.n S))
      (fun S _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ A)
    linarith
  have hy1 : 1 ≤ y := by
    have := (hm.chargedLfp_le_mul_prodCharge hG hγ A (G.nonempty A).some)
    have h1 := log_chargedLfp_unitCharge_nonneg hG (t • k) A
    rwa [← hΓ, ← hy, Real.log_nonneg_iff hy0] at h1
  have h1 : y⁻¹ - (1 + y)⁻¹ ≤ (D + 1) * Real.exp (-(t * δ)) := by linarith
  have h2 : y⁻¹ - (1 + y)⁻¹ = (y * (1 + y))⁻¹ := by field_simp; ring
  have h3 : (2 * (y * y))⁻¹ ≤ (D + 1) * Real.exp (-(t * δ)) := by
    rw [h2] at h1
    exact (inv_anti₀ (by positivity) (by nlinarith)).trans h1
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_inv, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul two_ne_zero (by positivity), Real.log_mul hy0.ne' hy0.ne'] at h4
  have h5 := Real.log_le_log hy0 (hmin R hRU)
  rw [Real.log_mul two_ne_zero (by linarith)]
  linarith

/-- **When the exponent vanishes.** On a productive skeleton the exponent of `R` is zero exactly
when `R` is productive using the productions of least power alone. -/
theorem solvedChargeExponent_eq_zero_iff (k : G.ProdFun) (R : V) :
    G.solvedChargeExponent k R = 0 ↔ G.IsMaskProductive (leastPowerMask k) R := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hR
    obtain ⟨δ, hδ, hle⟩ := exists_pos_le_excess k
    linarith [half_le_solvedChargeExponent hG hle hR]
  · refine le_antisymm ?_ (solvedChargeExponent_nonneg hG k R)
    induction h with
    | @step R p hp _ ih =>
      have := solvedChargeExponent_le_of_references hG k p le_rfl ih
      rwa [mem_leastPowerMask.1 hp, sub_self, zero_add] at this

/-- On a productive skeleton the exponent is positive exactly at the rules that are not productive
using the productions of least power alone. -/
theorem solvedChargeExponent_pos_iff (k : G.ProdFun) (R : V) :
    0 < G.solvedChargeExponent k R ↔ ¬ G.IsMaskProductive (leastPowerMask k) R := by
  rw [← solvedChargeExponent_eq_zero_iff hG]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (solvedChargeExponent_nonneg hG k R) (Ne.symm h)⟩

/-- **The estimate at every share vector.** On a productive skeleton, at a positive charge, there is
`K` with `|ln Γ̄_m(R) − 𝔵_R(−ln m)| ≤ K` at every share vector `m` and every rule. So along any
family of share vectors, whatever its limit, the solved charge of `R` is `e^{𝔵_R(−ln m)}` up to one
constant factor. -/
theorem exists_forall_abs_log_chargedLfp_sub_exponent_neg_log_le {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : G.ProdFun, G.IsShareVector m → ∀ R,
      |Real.log (G.chargedLfp γ m R) -
        G.solvedChargeExponent (fun S p => -Real.log (m S p)) R| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_abs_log_chargedLfp_sub_exponent_le hG hγ
  refine ⟨K, hK0, fun m hm R => ?_⟩
  have h1 := hK (-G.shareLogits m) R
  rw [neg_neg, show G.softmaxShare (G.shareLogits m) = m from
    softmaxShare_log_eq G hm.1 hm.2] at h1
  exact h1

end Bounds

/-! ### Approaches to a closed share vector -/

section Path

variable {ι : Type*} {l : Filter ι} {m : ι → G.ProdFun} {s : ι → ℝ} {k mbar : G.ProdFun} {B : ℝ}

/-- **The support of the limit is the set of productions of least power**, along share vectors whose
ratios are those of `e^{-s k}` up to bounded factors, with `s → ∞`. -/
theorem supportMask_eq_leastPowerMask_of_tendsto [NeBot l] (hm : ∀ i, G.IsShareVector (m i))
    (hs : Tendsto s l atTop)
    (hB : ∀ i R p q, |Real.log (m i R p) - Real.log (m i R q) + s i * (k R p - k R q)| ≤ B)
    (hlim : Tendsto m l (𝓝 mbar)) : G.supportMask mbar = leastPowerMask k := by
  funext R
  ext p
  have hp : Tendsto (fun i => m i R p) l (𝓝 (mbar R p)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim R) p
  have hn := cast_n_pos (G := G) R
  rw [mem_supportMask, mem_leastPowerMask]
  constructor
  · intro h
    by_contra hne
    obtain ⟨q, hq⟩ := exists_leastPower_eq k R
    have hδ : 0 < k R p - k R q := by
      rw [← hq]
      exact sub_pos.2 (lt_of_le_of_ne (leastPower_le k R p) (Ne.symm hne))
    have h1 : ∀ i, m i R p ≤ G.n R * Real.exp B * Real.exp (-(s i * (k R p - k R q))) := by
      intro i
      have h2 := (abs_le.1 (hB i R p q)).2
      have h3 := Real.log_le_log ((hm i).1 R q)
        ((le_abs_self _).trans (abs_le_n_of_isShareVector (hm i) R q))
      rw [← Real.log_le_log_iff ((hm i).1 R p) (by positivity), Real.log_mul (by positivity)
        (Real.exp_pos _).ne', Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      linarith
    have h4 : Tendsto (fun i => G.n R * Real.exp B * Real.exp (-(s i * (k R p - k R q)))) l
        (𝓝 (G.n R * Real.exp B * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.atTop_mul_const hδ)).const_mul _
    rw [mul_zero] at h4
    exact h.not_ge (le_of_tendsto_of_tendsto' hp h4 h1)
  · intro h
    refine lt_of_lt_of_le (Real.exp_pos (-B)) (ge_of_tendsto hp ?_)
    filter_upwards [hs.eventually_ge_atTop 0] with i hi
    have h1 : ∀ q : G.Production R, m i R q ≤ Real.exp B * m i R p := by
      intro q
      have h2 := (abs_le.1 (hB i R q p)).2
      have h3 := mul_nonneg hi (sub_nonneg.2 (h ▸ leastPower_le k R q : k R p ≤ k R q))
      rw [← Real.log_le_log_iff ((hm i).1 R q) (mul_pos (Real.exp_pos _) ((hm i).1 R p)),
        Real.log_mul (Real.exp_pos _).ne' ((hm i).1 R p).ne', Real.log_exp]
      linarith
    have h4 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => h1 q
    rw [(hm i).2 R, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    change (G.n R : ℝ) ≤ G.n R * _ at h4
    have h5 : 1 ≤ Real.exp B * m i R p := le_of_mul_le_mul_left (by simpa using h4) hn
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    exact h5

/-- **Every closed share vector is a limit along all powers whose productions of least power are its
support.** If the productions of least power are the support of `m̄`, there are share vectors `m_t`
that tend to `m̄` as `t → ∞` with ratios those of `e^{-t k}` up to bounded factors. -/
theorem exists_tendsto_closedShare_of_leastPowerMask_eq (hmbar : G.IsClosedShare mbar)
    (hk : leastPowerMask k = G.supportMask mbar) :
    ∃ m : ℝ → G.ProdFun, (∀ t, G.IsShareVector (m t)) ∧ Tendsto m atTop (𝓝 mbar) ∧
      ∃ B : ℝ, ∀ t R p q,
        |Real.log (m t R p) - Real.log (m t R q) + t * (k R p - k R q)| ≤ B := by
  let η : ℝ → G.ProdFun := fun t R p => Real.log (mbar R p) - t * (k R p - leastPower k R)
  refine ⟨fun t => G.softmaxShare (η t), fun t => isShareVector_softmaxShare _, ?_,
    2 * ∑ i : (Σ R, G.Production R), |Real.log (mbar i.1 i.2)|, fun t R p q => ?_⟩
  · refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
    have h1 : ∀ q : G.Production R, Tendsto (fun t => Real.exp (η t R q)) atTop
        (𝓝 (mbar R q)) := by
      intro q
      by_cases hq : 0 < mbar R q
      · have h2 : k R q = leastPower k R := by
          rw [← mem_leastPowerMask, hk, mem_supportMask]
          exact hq
        simp only [η, h2, sub_self, mul_zero, sub_zero, Real.exp_log hq]
        exact tendsto_const_nhds
      · have h0 : mbar R q = 0 := le_antisymm (not_lt.1 hq) (hmbar.1 R q)
        have h2 : 0 < k R q - leastPower k R := by
          refine sub_pos.2 (lt_of_le_of_ne (leastPower_le k R q) fun h => hq ?_)
          rw [← mem_supportMask, ← hk, mem_leastPowerMask]
          exact h.symm
        simp only [η, h0, Real.log_zero, zero_sub]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const h2)
    have hn := cast_n_pos (G := G) R
    have h3 := (tendsto_const_nhds (x := (G.n R : ℝ))).mul ((h1 p).div
      (tendsto_finsetSum Finset.univ fun q _ => h1 q) (by rw [hmbar.2 R]; exact hn.ne'))
    rw [hmbar.2 R, mul_div_cancel₀ _ hn.ne'] at h3
    exact h3
  · have h1 : ∀ p, Real.log (G.softmaxShare (η t) R p) =
        Real.log (G.n R) + η t R p - Real.log (∑ q, Real.exp (η t R q)) := by
      intro p
      have hn := cast_n_pos (G := G) R
      have hZ : 0 < ∑ q, Real.exp (η t R q) := Finset.sum_pos (fun q _ => Real.exp_pos _)
        (Finset.univ_nonempty_iff.2 (G.nonempty R))
      rw [softmaxShare, Real.log_mul hn.ne' (div_pos (Real.exp_pos _) hZ).ne',
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
    have h2 : ∀ p : G.Production R, |Real.log (mbar R p)| ≤
        ∑ i : (Σ R, G.Production R), |Real.log (mbar i.1 i.2)| := fun p =>
      Finset.single_le_sum (f := fun i : (Σ R, G.Production R) => |Real.log (mbar i.1 i.2)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨R, p⟩)
    have h3 : Real.log (G.softmaxShare (η t) R p) - Real.log (G.softmaxShare (η t) R q) +
        t * (k R p - k R q) = Real.log (mbar R p) - Real.log (mbar R q) := by
      rw [h1 p, h1 q]
      simp only [η]
      ring
    rw [h3]
    linarith [abs_sub (Real.log (mbar R p)) (Real.log (mbar R q)), h2 p, h2 q]

variable (hG : G.Productive)

include hG

/-- **Bounded distance along an approach.** On a productive skeleton, at a positive charge, along
share vectors whose ratios are those of `e^{-s k}`, `s ≥ 0`, up to bounded factors,
`ln Γ̄(R) − s 𝔵_R(k)` is bounded, by one constant at every rule. -/
theorem exists_forall_abs_log_chargedLfp_sub_le_of_ratio_bound {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ i, G.IsShareVector (m i)) (hs : ∀ i, 0 ≤ s i)
    (hB : ∀ i R p q, |Real.log (m i R p) - Real.log (m i R q) + s i * (k R p - k R q)| ≤ B) :
    ∃ C : ℝ, ∀ i R, |Real.log (G.chargedLfp γ (m i) R) - s i * G.solvedChargeExponent k R| ≤ C := by
  obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_exponent_le hG hγ
  exact ⟨_, fun i R => hK (m i) (hm i) k (s i) B (hs i) (hB i) R⟩

/-- **The speed of growth at each rule on the way to a closed share vector.** On a productive
skeleton, at a positive charge, let share vectors tend to `m̄` with ratios those of `e^{-s k}` up to
bounded factors, `s → ∞`. At every rule `ln Γ̄(R)/s` tends to `𝔵_R(k)`, and `𝔵_R(k)` is positive
exactly when `R` is not productive on the support of `m̄`. -/
theorem tendsto_log_chargedLfp_div_of_tendsto_closedShare [NeBot l] {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ i, G.IsShareVector (m i)) (hs : Tendsto s l atTop)
    (hB : ∀ i R p q, |Real.log (m i R p) - Real.log (m i R q) + s i * (k R p - k R q)| ≤ B)
    (hmbar : G.IsClosedShare mbar) (hlim : Tendsto m l (𝓝 mbar)) (R : V) :
    Tendsto (fun i => Real.log (G.chargedLfp γ (m i) R) / s i) l
        (𝓝 (G.solvedChargeExponent k R)) ∧
      (0 < G.solvedChargeExponent k R ↔ ¬ (G.maskSub hmbar.support).IsProductive R) := by
  constructor
  · obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_exponent_le hG hγ
    have h0 : Tendsto (fun i => (K + Fintype.card V * B) / s i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    have h1 := hK (m i) (hm i) k (s i) B hi.le (hB i) R
    rw [Real.dist_eq, show Real.log (G.chargedLfp γ (m i) R) / s i - G.solvedChargeExponent k R =
      (Real.log (G.chargedLfp γ (m i) R) - s i * G.solvedChargeExponent k R) / s i by
        field_simp, abs_div, abs_of_pos hi]
    exact div_le_div_of_nonneg_right h1 hi.le
  · rw [solvedChargeExponent_pos_iff hG, G.isProductive_maskSub_iff,
      ← supportMask_eq_leastPowerMask_of_tendsto hm hs hB hlim]
    rfl

/-- **The speed of growth of the greatest solved charge** on the way to a closed share vector: on a
productive skeleton, at a positive charge, for share vectors that tend to `m̄` with ratios those of
`e^{-s k}` up to bounded factors, `s → ∞`, `ln (max_R Γ̄(R))/s` tends to `max_R 𝔵_R(k)`, which is
positive exactly when the support of `m̄` leaves some rule unproductive. -/
theorem tendsto_log_iSup_chargedLfp_div_of_tendsto_closedShare [Nonempty V] [NeBot l]
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : ∀ i, G.IsShareVector (m i))
    (hs : Tendsto s l atTop)
    (hB : ∀ i R p q, |Real.log (m i R p) - Real.log (m i R q) + s i * (k R p - k R q)| ≤ B)
    (hmbar : G.IsClosedShare mbar) (hlim : Tendsto m l (𝓝 mbar)) :
    Tendsto (fun i => Real.log (⨆ R, G.chargedLfp γ (m i) R) / s i) l
        (𝓝 (⨆ R, G.solvedChargeExponent k R)) ∧
      (0 < ⨆ R, G.solvedChargeExponent k R ↔ ¬ (G.maskSub hmbar.support).Productive) := by
  have hle : ∀ (f : V → ℝ) R, f R ≤ ⨆ S, f S := fun f R => le_ciSup (Set.finite_range f).bddAbove R
  constructor
  · obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_mul_exponent_le hG hγ
    have h0 : Tendsto (fun i => (K + Fintype.card V * B) / s i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0)
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    have h1 := fun R => abs_le.1 (hK (m i) (hm i) k (s i) B hi.le (hB i) R)
    have hpos := chargedLfp_pos hG hγ (hm i).1
    obtain ⟨R₁, hR₁⟩ := exists_eq_ciSup_of_finite (f := G.chargedLfp γ (m i))
    obtain ⟨R₂, hR₂⟩ := exists_eq_ciSup_of_finite (f := fun R => G.solvedChargeExponent k R)
    have h2 := mul_le_mul_of_nonneg_left (hle (fun R => G.solvedChargeExponent k R) R₁) hi.le
    have h3 := Real.log_le_log (hpos R₂) (hle (G.chargedLfp γ (m i)) R₂)
    rw [Real.dist_eq, show Real.log (⨆ R, G.chargedLfp γ (m i) R) / s i -
      (⨆ R, G.solvedChargeExponent k R) = (Real.log (⨆ R, G.chargedLfp γ (m i) R) -
        s i * ⨆ R, G.solvedChargeExponent k R) / s i by field_simp, abs_div, abs_of_pos hi]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hi.le
    · rw [← hR₂]
      linarith [(h1 R₂).1]
    · rw [← hR₁]
      linarith [(h1 R₁).2]
  · have h1 := fun R =>
      (tendsto_log_chargedLfp_div_of_tendsto_closedShare hG hγ hm hs hB hmbar hlim R).2
    constructor
    · intro h hprod
      obtain ⟨R, hR⟩ := exists_eq_ciSup_of_finite (f := fun R => G.solvedChargeExponent k R)
      rw [← hR] at h
      exact (h1 R).1 h (hprod R)
    · intro h
      obtain ⟨R, hR⟩ := not_forall.1 h
      exact ((h1 R).2 hR).trans_le (hle (fun R => G.solvedChargeExponent k R) R)

end Path

end Skeleton

end PricedGrammars
