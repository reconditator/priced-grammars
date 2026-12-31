/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.NearLinearOrbit
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.BoundedReachability
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
import PricedGrammars.DerivationLaw.DepthTail.NearLinearOrbitLimits
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrder

/-!
# The order of the depth tail at every rule of a subcritical system

The survival probabilities of a probabilistic polynomial system of radius at most `ρ`, `0 < ρ < 1`,
at every rule: geometrically smaller than `ρ ^ n` at critical height zero, and of order
`n ^ k ρ ^ n`, with a positive limit along residue classes, at critical height `k + 1`. Several
critical classes of one height and periodic ones are included.

## Main results

* `IsNearLinearOrbit.limit_residue_of_ruleHeight`: the statement for a near-linear orbit.
* `subcritical_depthTail_residue_of_loop`: the survival rate at every rule, for a given period.
* `exists_subcritical_depthTail_residue`: the same, with the existence of a period.
* `isCriticalClass_inv_smul_iff`: a critical class of `ρ⁻¹ M` in terms of `M`.
* `subcritical_depthTail_bounds`: the order of the survival rate, two-sided.

## Modeling decisions

* Critical heights are those of `ρ⁻¹ M`, whose critical classes are the classes of `M` of radius
  `ρ`.

## Scope

* The limits are shown positive, not computed.

## Tags

subcritical branching, depth tail, critical height, period
-/

@[expose] public section

open PricedGrammars.DepthTail Filter PricedGrammars Matrix
open scoped Topology

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The statement along residue classes.** For a near-linear orbit of a matrix of radius at
most one, bounded below on the critical classes, and a length `H` of closed walks common to
their rules: at a rule of critical height zero the orbit decays geometrically; at height `k +
1`, along every residue class modulo `H`, it has a positive limit at the scale `C(m + k, k)`. -/
theorem IsNearLinearOrbit.limit_residue_of_ruleHeight {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ) (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1)
    (hpos : ∀ C, DepthTail.IsCriticalClass M C → ∀ c ∈ C, ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ w n c)
    {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass M C → ∀ c ∈ C, 0 < (M ^ H) c c) (R : V) :
    (ruleHeight M R = 0 → ∃ K₁ r : ℝ, 0 ≤ K₁ ∧ 0 < r ∧ r < 1 ∧ ∀ n, w n R ≤ K₁ * r ^ n) ∧
    (∀ k, ruleHeight M R = k + 1 → ∀ r, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m => w (H * m + r) R / Real.binomScale k m) atTop (𝓝 c)) := by
  have hMnn := hD.nonneg
  have hN : ∀ i j, 0 ≤ (M ^ H) i j := Matrix.pow_apply_nonneg hMnn H
  refine ⟨fun h0 => ?_, fun k hk r => ?_⟩
  · obtain ⟨K₁, r, hK, hr0, hr1, hgeo⟩ := exists_le_geometric hD hrad
    refine ⟨K₁, r, hK, hr0, hr1, fun n => hgeo n R h0.le⟩
  · obtain ⟨K', hD'⟩ := hD.pow hH
    have hradN := spectralRadius_pow_le_one hrad hH
    have hprimN : ∀ C', DepthTail.IsCriticalClass (M ^ H) C' →
        ∃ k, 0 < k ∧ ∀ a ∈ C', ∀ b ∈ C', 0 < ((M ^ H) ^ k) a b := fun C' hC' => by
      obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_pow hMnn hrad hH hC'
      obtain ⟨x, hx⟩ := hC'.1.nonempty
      refine ⟨Fintype.card V, Fintype.card_pos_iff.2 ⟨x⟩, fun a ha b hb => ?_⟩
      obtain ⟨m, hm0, hmle, hmp⟩ :=
        (Matrix.reachable_iff_exists_pow_le_card hN).1 (hC'.1.connected a ha b hb)
      have hself : 0 < ((M ^ H) ^ 1) a a := by
        rw [pow_one]; exact hloop C hC a (hsub ha)
      have h1 := pow_mul_apply_self_pos hN hself (Fintype.card V - m)
      have h2 := Matrix.pow_add_apply_pos hN h1 hmp
      have e : 1 * (Fintype.card V - m) + m = Fintype.card V := by omega
      rwa [e] at h2
    have hposN : ∀ C', DepthTail.IsCriticalClass (M ^ H) C' → ∀ c ∈ C',
        ∃ δ : ℝ, 0 < δ ∧ ∀ m, δ ≤ w (H * m + r) c := fun C' hC' c hc => by
      obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_pow hMnn hrad hH hC'
      obtain ⟨δ, hδ, h⟩ := hpos C hC c (hsub hc)
      exact ⟨δ, hδ, fun m => h _⟩
    exact (limit_of_ruleHeight (hD' r) hradN hprimN hposN R).2 k
      (by rw [ruleHeight_pow_of_loop hMnn hrad hH hloop]; exact hk)

end Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- **The survival rate at every rule of a subcritical system.** `F` is probabilistic, `0 < ρ <
1`, the mean matrix `M` has radius at most `ρ`, and `H ≥ 1` is a length of closed walks common
to the rules of the critical classes of `ρ⁻¹ M`. At critical height zero the depth tail is
geometrically smaller than `ρ ^ n`; at height `k + 1`, along `n = H m + r`, `(1 - F^n(0)_R) / (n
^ k ρ ^ n)` has a positive limit. -/
theorem subcritical_depthTail_residue_of_loop (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1)
    (hrad : F.meanMatrix.realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • F.meanMatrix) C →
      ∀ c ∈ C, 0 < (F.meanMatrix ^ H) c c) (R : V) :
    (ruleHeight (ρ⁻¹ • F.meanMatrix) R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧
      ∀ n, 1 - F.evalReal^[n] 0 R ≤ K * (r * ρ) ^ n) ∧
    (∀ k, ruleHeight (ρ⁻¹ • F.meanMatrix) R = k + 1 → ∀ r, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => (1 - F.evalReal^[H * m + r] 0 R) /
        (((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r))) atTop (𝓝 c)) := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨K, hD⟩ := isNearLinearOrbit_depthTail_div_pow hF hρ0 hρ1
  have hrad' : spectralRadius ℂ ((ρ⁻¹ • F.meanMatrix).map Complex.ofReal) ≤ 1 := by
    rw [← Matrix.realRadius_le_one_iff, Matrix.realRadius_smul_of_nonneg hMnn hi]
    calc ρ⁻¹ * F.meanMatrix.realRadius ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left hrad hi.le
      _ = 1 := inv_mul_cancel₀ hρ0.ne'
  have hloop' : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • F.meanMatrix) C →
      ∀ c ∈ C, 0 < ((ρ⁻¹ • F.meanMatrix) ^ H) c c := fun C hC c hc => by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hi H) (hloop C hC c hc)
  have hpos' : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • F.meanMatrix) C → ∀ c ∈ C,
      ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ (1 - F.evalReal^[n] 0 c) / ρ ^ n := fun C hC c hc => by
    obtain ⟨hcl, u, hu, hu0, hum⟩ := IsCriticalClass.exists_left_perron_of_inv_smul hMnn hρ0 hC
    exact exists_pos_le_one_sub_iterate_div_pow hF hρ0 hρ1 hcl hu hu0 hum hc
  obtain ⟨h0, h1⟩ := IsNearLinearOrbit.limit_residue_of_ruleHeight hD hrad' hpos' hH hloop' R
  refine ⟨fun hd => ?_, fun k hk r => ?_⟩
  · obtain ⟨K₁, r, hK₁, hr0, hr1, hle⟩ := h0 hd
    refine ⟨K₁, r, hK₁, hr0, hr1, fun n => ?_⟩
    have h2 := hle n
    rw [div_le_iff₀ (pow_pos hρ0 n)] at h2
    rw [mul_pow]
    linarith
  · obtain ⟨c, hc, ht⟩ := h1 k hk r
    refine ⟨c * (1 / (k.factorial : ℝ) * ((H : ℝ)⁻¹) ^ k), mul_pos hc (mul_pos (by positivity)
      (pow_pos (inv_pos.2 (Nat.cast_pos.2 hH)) k)), ?_⟩
    have h2 := ht.mul (Real.tendsto_binomScale_div_pow_residue k hH r)
    refine h2.congr fun m => ?_
    have hs := (Real.binomScale_pos k m).ne'
    rw [div_div, div_mul_div_comm]
    have e : ρ ^ (H * m + r) * Real.binomScale k m * ((H * m + r : ℕ) : ℝ) ^ k =
        ((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r) * Real.binomScale k m := by ring
    rw [e, mul_div_mul_right _ _ hs]

/-- **The survival rate at every rule of every subcritical system**: for a probabilistic system,
under `0 < ρ < 1` and radius at most `ρ` alone, there is an `H ≥ 1` for which the conclusion of
`subcritical_depthTail_residue_of_loop` holds at every rule. -/
theorem exists_subcritical_depthTail_residue (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1)
    (hrad : F.meanMatrix.realRadius ≤ ρ) :
    ∃ H : ℕ, 0 < H ∧ ∀ R : V,
      (ruleHeight (ρ⁻¹ • F.meanMatrix) R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧
        ∀ n, 1 - F.evalReal^[n] 0 R ≤ K * (r * ρ) ^ n) ∧
      (∀ k, ruleHeight (ρ⁻¹ • F.meanMatrix) R = k + 1 → ∀ r, ∃ c : ℝ, 0 < c ∧
        Tendsto (fun m : ℕ => (1 - F.evalReal^[H * m + r] 0 R) /
          (((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r))) atTop (𝓝 c)) := by
  obtain ⟨H, hH, hl⟩ := exists_pos_forall_pow_apply_self_pos F.meanMatrix_nonneg
  exact ⟨H, hH, fun R => subcritical_depthTail_residue_of_loop hF hρ0 hρ1 hrad hH
    (fun C hC c hc => hl c ((IsClass.of_smul (inv_pos.2 hρ0) hC.1).connected c hc c hc)) R⟩

/-- A critical class of `ρ⁻¹ M` is a class of `M` whose block has radius `ρ`. Here `M` is
nonnegative and `ρ > 0`. -/
theorem isCriticalClass_inv_smul_iff {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) (C : Set V) :
    DepthTail.IsCriticalClass (ρ⁻¹ • M) C ↔ M.IsClass C ∧ (M.blockOn C).realRadius = ρ := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hr : (ρ⁻¹ • M.blockOn C).realRadius = 1 ↔ (M.blockOn C).realRadius = ρ := by
    rw [Matrix.realRadius_smul_of_nonneg (Matrix.blockOn_nonneg hM C) hi, inv_mul_eq_one₀ hρ.ne']
    exact eq_comm
  constructor
  · rintro ⟨hcl, hsr⟩
    rw [spectralRadius_eq_one_iff_realRadius, blockOn_smul] at hsr
    exact ⟨IsClass.of_smul hi hcl, hr.1 hsr⟩
  · rintro ⟨hcl, hrr⟩
    refine ⟨IsClass.of_smul (c := ρ) (M := ρ⁻¹ • M) hρ ?_, ?_⟩
    · rwa [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    · rw [spectralRadius_eq_one_iff_realRadius, blockOn_smul]
      exact hr.2 hrr

/-- **The survival rate, two-sided.** `F` is probabilistic with radius at most `ρ`, `0 < ρ < 1`.
At a rule of critical height `k + 1` there are `c₁ > 0` and `c₂` with `c₁ n ^ k ρ ^ n ≤ 1 -
F^n(0)_R ≤ c₂ n ^ k ρ ^ n` for all large `n`. -/
theorem subcritical_depthTail_bounds (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hrad : F.meanMatrix.realRadius ≤ ρ) (R : V) (k : ℕ)
    (hk : ruleHeight (ρ⁻¹ • F.meanMatrix) R = k + 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      c₁ * ((n : ℝ) ^ k * ρ ^ n) ≤ 1 - F.evalReal^[n] 0 R ∧
      1 - F.evalReal^[n] 0 R ≤ c₂ * ((n : ℝ) ^ k * ρ ^ n) := by
  obtain ⟨H, hH, h⟩ := exists_subcritical_depthTail_residue hF hρ0 hρ1 hrad
  have hr := (h R).2 k hk
  choose c hc ht using hr
  have hev : ∀ r, ∃ M : ℕ, ∀ m, M ≤ m →
      c r / 2 ≤ (1 - F.evalReal^[H * m + r] 0 R) /
        (((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r)) ∧
      (1 - F.evalReal^[H * m + r] 0 R) /
        (((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r)) ≤ 2 * c r := fun r => by
    have h1 := (ht r).eventually (Icc_mem_nhds (by linarith [hc r] : c r / 2 < c r)
      (by linarith [hc r] : c r < 2 * c r))
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    exact ⟨M, fun m hm => hM m hm⟩
  choose Mr hMr using hev
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_min_image (Finset.range H) c
    ⟨0, Finset.mem_range.2 hH⟩
  refine ⟨c r₀ / 2, ∑ r ∈ Finset.range H, 2 * c r, half_pos (hc r₀),
    H * (∑ r ∈ Finset.range H, Mr r) + 1, fun n hn => ?_⟩
  have hmod : n % H ∈ Finset.range H := Finset.mem_range.2 (Nat.mod_lt n hH)
  have hdiv : Mr (n % H) ≤ n / H := by
    have h1 : Mr (n % H) ≤ ∑ r ∈ Finset.range H, Mr r :=
      Finset.single_le_sum (f := Mr) (fun _ _ => Nat.zero_le _) hmod
    have h2 : (∑ r ∈ Finset.range H, Mr r) ≤ n / H := by
      rw [Nat.le_div_iff_mul_le hH, mul_comm]
      omega
    exact h1.trans h2
  have h3 := hMr (n % H) (n / H) hdiv
  rw [Nat.div_add_mod] at h3
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hden : 0 < (n : ℝ) ^ k * ρ ^ n := mul_pos (pow_pos hn0 k) (pow_pos hρ0 n)
  have hc1 : c r₀ / 2 ≤ c (n % H) / 2 := by linarith [hr₀ (n % H) hmod]
  have hc2 : 2 * c (n % H) ≤ ∑ r ∈ Finset.range H, 2 * c r :=
    Finset.single_le_sum (f := fun r => 2 * c r) (fun r _ => by linarith [hc r]) hmod
  constructor
  · have := (le_div_iff₀ hden).1 (hc1.trans h3.1)
    exact this
  · have := (div_le_iff₀ hden).1 (h3.2.trans hc2)
    exact this

end PricedGrammars.DepthTail
