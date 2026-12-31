/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SpinePath
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.DoobHarmonicCone
import PricedGrammars.Countable.PositiveChargeOutput
import PricedGrammars.Countable.SpineLaw

/-!
# The two-ray walk: the escaping spine goes to one end

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`) with its law, of expected charge
`Γ̄^γ_Q ≡ 4` at the unit charge (`CountableSkeleton.TwoRayWalkWitness.walkLaw`), every fibre point
`y = 4 + cp·𝔥⁺ + cm·𝔥⁻` (`cp, cm ≥ 0`) is a solved charge whose pricing output is the law, with
harmonic part `cp·𝔥⁺ + cm·𝔥⁻`. This module reads the spine at `y` on its paths
(`CountableSkeleton.spinePathLaw`): from every rule `R_s`, a path that never stops has its level
tending to `+∞` or to `−∞`, and it escapes toward `+∞` with probability `cp·𝔥⁺(R_s)/y(R_s)` and
toward `−∞` with probability `cm·𝔥⁻(R_s)/y(R_s)`. From `R_0` these are `cp/(4 + cp + cm)` and
`cm/(4 + cp + cm)`: at `(cp, cm) = (1, 0), (0, 1), (2, 3)` the spine escapes toward `+∞` with
probability `1/5, 0, 2/9`.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.ae_spinePathLaw_escape_level` — for `cp, cm ≥ 0` and every
  start, on escape the level tends to `+∞` or to `−∞` almost surely.
* `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_atTop`,
  `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_atBot`,
  `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_atTop_add_atBot` — for `cp, cm ≥ 0`
  and every start `R_s`: escape toward `+∞` with probability `cp·𝔥⁺(R_s)/y(R_s)`, toward `−∞`
  with probability `cm·𝔥⁻(R_s)/y(R_s)`, in total the escape probability.
* `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level_zero`,
  `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level_values` — from `R_0`:
  `cp/(4 + cp + cm)` and `cm/(4 + cp + cm)`; at the three fibre points `(1, 0), (0, 1), (2, 3)`
  toward `+∞` `1/5, 0, 2/9` and toward `−∞` `0, 1/5, 1/3`.
* `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level` — the packaged statement.
* `CountableSkeleton.TwoRayWalkWitness.green_spineKernel_fibreCharge_ne_top`,
  `CountableSkeleton.TwoRayWalkWitness.spineKernel_fibreCharge_eq_zero`,
  `CountableSkeleton.TwoRayWalkWitness.isHarmonic_spineKernel_rising`,
  `CountableSkeleton.TwoRayWalkWitness.isHarmonic_spineKernel_falling` — the spine's Green kernel
  is finite, its steps go to neighbours, and `cp·𝔥⁺/y`, `cm·𝔥⁻/y` are harmonic for it.

## Modeling decisions

* **The level.** A path is `ℕ → Option ℤ`; its level at time `n` is `(ω n).getD 0`, the index of
  the rule visited, read on paths that never stop. "Escapes toward `+∞`" is the event
  `(∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop`, and toward `−∞` likewise.
* **The direct route.** The escape toward `+∞` is measured by the bounded harmonic function
  `cp·𝔥⁺/y` of the spine kernel: along the path it tends to the indicator of the escape toward
  `+∞` (one toward `+∞` where `cp > 0`, zero toward `−∞` and once the spine has stopped), and a
  bounded harmonic function keeps its value at the limit
  (`CountableSkeleton.IsSolvedCharge.lintegral_spinePathLaw_eq_of_tendsto`). That the escaping
  path goes to one end comes from the finite Green kernel (each level is visited finitely often,
  by Borel–Cantelli) and from the nearest-neighbour steps.
* **The degenerate fibre points.** `cp = 0` (no escape toward `+∞`), `cm = 0`, and the exact point
  `cp = cm = 0` (where the escape probability is zero) are covered by the same statements; the
  zero cases are read off the sum of the two escapes.

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules; nothing here is a
result about every admissible grammar. It does not identify the two ends with points of a Martin
boundary, and it does not prove that `𝔥⁺` and `𝔥⁻` span the cone of finite nonnegative harmonic
vectors of the law's mean matrix.

## References

W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

witness, countable skeleton, walk grammar, spine, path law, escape, level, harmonic function,
martingale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal NonnegKernel
open MeasureTheory Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-! ### A level sequence that moves by at most one -/

/-- **A walk on the integers that visits every level finitely often escapes to one end**: an
integer sequence moving by at most one per step and taking every value finitely often tends to
`+∞` or to `−∞`. -/
theorem tendsto_atTop_or_atBot_of_finite_level {z : ℕ → ℤ} (hfin : ∀ k, {n | z n = k}.Finite)
    (hstep : ∀ n, |z (n + 1) - z n| ≤ 1) :
    Tendsto z atTop atTop ∨ Tendsto z atTop atBot := by
  have hbig : ∀ M : ℕ, ∀ᶠ n in atTop, (M : ℤ) < |z n| := by
    intro M
    have hf : {n | |z n| ≤ M}.Finite := by
      refine ((Finset.Icc (-(M : ℤ)) M).finite_toSet.biUnion fun k _ => hfin k).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      exact ⟨z n, abs_le.1 hn, rfl⟩
    rw [← Nat.cofinite_eq_atTop]
    exact hf.eventually_cofinite_notMem.mono fun n hn => lt_of_not_ge hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hbig 0)
  have hne : ∀ n ≥ N, z n ≠ 0 := fun n hn h => by simpa [h] using hN n hn
  rcases lt_or_gt_of_ne (hne N le_rfl) with hneg | hpos
  · have hall : ∀ n ≥ N, z n < 0 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hneg
      | succ n hn ih =>
        have := (abs_le.1 (hstep n)).2
        exact lt_of_le_of_ne (by omega) (hne (n + 1) (by omega))
    refine Or.inr (tendsto_atBot.2 fun b => ?_)
    filter_upwards [hbig b.natAbs, eventually_ge_atTop N] with n h1 h2
    have := hall n h2
    rw [abs_of_neg this] at h1
    omega
  · have hall : ∀ n ≥ N, 0 < z n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hpos
      | succ n hn ih =>
        have := (abs_le.1 (hstep n)).1
        exact lt_of_le_of_ne (by omega) (hne (n + 1) (by omega)).symm
    refine Or.inl (tendsto_atTop.2 fun b => ?_)
    filter_upwards [hbig b.natAbs, eventually_ge_atTop N] with n h1 h2
    have := hall n h2
    rw [abs_of_pos this] at h1
    omega

/-! ### The spine at a fibre point moves to neighbours and leaves every level -/

variable {cp cm : ℝ}

/-- **The spine steps to neighbours**: at the fibre point, the spine kernel from `R_k` charges only
`R_{k+1}` and `R_{k−1}`. Here `cp, cm ≥ 0`, the charge is the unit charge and the law is that of the
two-ray walk. -/
theorem spineKernel_fibreCharge_eq_zero (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) {k j : ℤ}
    (h1 : j ≠ k + 1) (h2 : j ≠ k - 1) :
    twoRayWalk.spineKernel twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) k j = 0 := by
  classical
  obtain ⟨-, -, hout⟩ := prices_fibreCharge hcp hcm
  rw [spineKernel_apply, hout]
  have h := meanMatrix_walkLaw_smul_apply (fun i => if i = j then 1 else 0) k
  rw [NonnegKernel.smul_apply] at h
  simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq, if_neg h1.symm, if_neg h2.symm,
    add_zero] at h
  rw [h, zero_mul, ENNReal.zero_div]

/-- **The spine's Green kernel is finite** at the fibre point: the expected number of visits of the
spine from `R_s` to `R_k` is finite. Here `cp, cm ≥ 0`, the charge is the unit charge and the law is
that of the two-ray walk. -/
theorem green_spineKernel_fibreCharge_ne_top (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s k : ℤ) :
    (twoRayWalk.spineKernel twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm)).green s k ≠ ⊤ := by
  obtain ⟨-, -, hout⟩ := prices_fibreCharge hcp hcm
  rw [green_spineKernel _ _ (fun n => (fibreCharge_pos hcp hcm n).ne') (fibreCharge_ne_top cp cm),
    hout]
  have hg := treeLawVisitation_mul_chargePerNode_le_expectedCharge twoRayWalk.unitCharge
      walkLaw.rows s k
  rw [chargePerNode_walkLaw, mul_one, expectedCharge_walkLaw] at hg
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top (by norm_num) hg)
    (fibreCharge_ne_top cp cm k)) (fibreCharge_pos hcp hcm s).ne'

/-- **Along almost every path the spine steps to a neighbour or stops**, at the fibre point. Here
`cp, cm ≥ 0`, the charge is the unit charge and the law is that of the two-ray walk. -/
theorem ae_spinePathLaw_fibreCharge_step (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ) :
    ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s, ∀ n k, ω n = some k →
        ω (n + 1) = none ∨ ω (n + 1) = some (k + 1) ∨ ω (n + 1) = some (k - 1) := by
  obtain ⟨hsp, hx, -⟩ := prices_fibreCharge hcp hcm
  have hm := hsp.isClosedShareProfile
  have key : ∀ n k j, j ≠ k + 1 → j ≠ k - 1 →
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) s {ω | ω n = some k ∧ ω (n + 1) = some j} = 0 := by
    intro n k j h1 h2
    have hset : {ω : ℕ → Option ℤ | ω n = some k ∧ ω (n + 1) = some j} =
        {ω | ω n = some k} ∩ (fun ω i => ω (n + i)) ⁻¹' {η | η 1 = some j} := by
      ext ω; simp
    have hB : MeasurableSet {η : ℕ → Option ℤ | η 1 = some j} :=
      measurable_pi_apply (1 : ℕ) (measurableSet_singleton _)
    rw [hx.spinePathLaw_eq hm, hset, NonnegKernel.pathLaw_eval_eq_inter_shift _ _ n _ hB,
      show {η : ℕ → Option ℤ | η 1 = some j} = (fun η => η 1) ⁻¹' {some j} from rfl,
      ← Measure.map_apply (measurable_pi_apply (1 : ℕ)) (measurableSet_singleton _),
      NonnegKernel.map_eval_one_pathLaw_dirac, NonnegKernel.stepKernel_some_apply_some,
      spineKernel_fibreCharge_eq_zero hcp hcm h1 h2, mul_zero]
  have hae : ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s, ∀ n k j, j ≠ k + 1 → j ≠ k - 1 →
        ¬(ω n = some k ∧ ω (n + 1) = some j) := by
    simp only [ae_all_iff]
    intro n k j h1 h2
    exact measure_eq_zero_iff_ae_notMem.1 (key n k j h1 h2)
  filter_upwards [hae] with ω hω n k hk
  cases h : ω (n + 1) with
  | none => exact Or.inl rfl
  | some j =>
    by_cases h1 : j = k + 1
    · exact Or.inr (Or.inl (by rw [h1]))
    by_cases h2 : j = k - 1
    · exact Or.inr (Or.inr (by rw [h2]))
    exact absurd ⟨hk, h⟩ (hω n k j h1 h2)

/-- **Every level is visited finitely often** along almost every path of the spine at the fibre
point: its Green kernel is finite. Here `cp, cm ≥ 0`, the charge is the unit charge and the law is
that of the two-ray walk. -/
theorem ae_spinePathLaw_fibreCharge_finite (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ) :
    ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s, ∀ k, {n | ω n = some k}.Finite := by
  obtain ⟨hsp, hx, -⟩ := prices_fibreCharge hcp hcm
  have hm := hsp.isClosedShareProfile
  rw [ae_all_iff]
  intro k
  have h := ae_finite_setOfPred_mem (μ := twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s) (s := fun n => {ω : ℕ → Option ℤ | ω n = some k}) (by
    rw [hx.spinePathLaw_eq hm]
    simp_rw [NonnegKernel.pathLaw_dirac_some_eval_eq_some]
    rw [← NonnegKernel.green_apply]
    exact green_spineKernel_fibreCharge_ne_top hcp hcm s k)
  exact h

/-- **On escape the level tends to `+∞` or to `−∞`**: at the fibre point, along almost every path of
the spine from `R_s` that never stops, the level `(ω n).getD 0` tends to `+∞` or to `−∞`. Here
`cp, cm ≥ 0`, the charge is the unit charge and the law is that of the two-ray walk. -/
theorem ae_spinePathLaw_escape_level (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ) :
    ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s, (∀ n, ω n ≠ none) →
        Tendsto (fun n => (ω n).getD 0) atTop atTop ∨
          Tendsto (fun n => (ω n).getD 0) atTop atBot := by
  filter_upwards [ae_spinePathLaw_fibreCharge_step hcp hcm s,
    ae_spinePathLaw_fibreCharge_finite hcp hcm s] with ω hst hfin hesc
  refine tendsto_atTop_or_atBot_of_finite_level (fun k => (hfin k).subset fun n hn => ?_)
    fun n => ?_
  · simp only [Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hesc n)
    rw [hj] at hn ⊢
    simp only [Option.getD_some] at hn
    rw [hn]
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hesc n)
    rcases hst n k hk with h | h | h
    · exact absurd h (hesc _)
    · simp [hk, h]
    · simp [hk, h]

/-! ### The two harmonic functions of the spine and their limits at the two ends -/

/-- The fibre point of the two-ray walk at `−n` is the fibre point at `n` with the coefficients
exchanged. -/
theorem fibreChargeR_neg (cp cm : ℝ) (n : ℤ) : fibreChargeR cp cm (-n) = fibreChargeR cm cp n := by
  unfold fibreChargeR hmR
  rw [neg_neg]
  ring

/-- The two-ray walk's vector `𝔥⁺` grows without bound toward `+∞`. -/
theorem tendsto_hpR_atTop : Tendsto hpR atTop atTop := by
  have h32 : Tendsto (fun m : ℤ => (3 / 2 : ℝ) ^ m) atTop atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one (3 / 2) (by norm_num)).comp
      tendsto_intCast_atTop_atTop).congr fun m => by simp [Function.comp, Real.rpow_intCast]
  refine tendsto_atTop_mono' atTop ?_ h32
  filter_upwards [eventually_ge_atTop 0] with n hn
  rw [hpR_of_nonneg hn]
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_zpow₀ (by norm_num) hn
  have h2 : (6 : ℝ) ^ (-n) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  nlinarith

/-- The two-ray walk's vector `𝔥⁺` vanishes toward `−∞`. -/
theorem tendsto_hpR_atBot : Tendsto hpR atBot (𝓝 0) := by
  have h6 : Tendsto (fun m : ℤ => (6 : ℝ) ^ m) atTop atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one 6 (by norm_num)).comp
      tendsto_intCast_atTop_atTop).congr fun m => by simp [Function.comp, Real.rpow_intCast]
  have h := (h6.comp tendsto_neg_atBot_atTop).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot 0] with n hn
  simp [Function.comp, hpR_of_nonpos hn, zpow_neg]

/-- **The share of `𝔥⁺` in the two-ray walk's fibre point tends to one toward `+∞`**, for `cp > 0`
and `cm ≥ 0`. -/
theorem tendsto_rising_div_atTop (hcp : 0 < cp) (hcm : 0 ≤ cm) :
    Tendsto (fun n => cp * hpR n / fibreChargeR cp cm n) atTop (𝓝 1) := by
  have hup : Tendsto (fun n => (4 + cm) / (cp * hpR n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_hpR_atTop.const_mul_atTop hcp)
  have hlow : Tendsto (fun n => 1 - cp * hpR n / fibreChargeR cp cm n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with n
      have hF := fibreChargeR_pos hcp.le hcm n
      rw [sub_nonneg, div_le_one hF]
      have := hmR_pos n
      unfold fibreChargeR
      nlinarith
    · filter_upwards [eventually_ge_atTop 0] with n hn
      have hF := fibreChargeR_pos hcp.le hcm n
      have hp := hpR_pos n
      have hm1 : hmR n ≤ 1 := by
        rw [hmR, hpR_of_nonpos (by omega)]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hm0 := hmR_pos n
      rw [one_sub_div hF.ne']
      have hnum : fibreChargeR cp cm n - cp * hpR n = 4 + cm * hmR n := by
        unfold fibreChargeR; ring
      rw [hnum]
      refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) ?_
      unfold fibreChargeR
      nlinarith
  have := hlow.const_sub 1
  simpa using this

/-- **The share of `𝔥⁺` in the two-ray walk's fibre point vanishes toward `−∞`**. Here `cp, cm ≥ 0`.
-/
theorem tendsto_rising_div_atBot (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    Tendsto (fun n => cp * hpR n / fibreChargeR cp cm n) atBot (𝓝 0) := by
  have hup : Tendsto (fun n => cp * hpR n / 4) atBot (𝓝 0) := by
    simpa using (tendsto_hpR_atBot.const_mul cp).div_const 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
    fun n => ?_
  · have := hpR_pos n
    have := fibreChargeR_pos hcp hcm n
    positivity
  · have hp := hpR_pos n
    have hm := hmR_pos n
    have hF := fibreChargeR_pos hcp hcm n
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    unfold fibreChargeR
    nlinarith

/-- The share of `𝔥⁻` at `n` is the share of `𝔥⁺` at `−n` with the coefficients exchanged, in the
two-ray walk's fibre point. -/
theorem falling_div_eq (cp cm : ℝ) (n : ℤ) :
    cm * hmR n / fibreChargeR cp cm n = cm * hpR (-n) / fibreChargeR cm cp (-n) := by
  rw [fibreChargeR_neg, hmR]

/-- **The share of `𝔥⁻` in the two-ray walk's fibre point tends to one toward `−∞`**, for `cm > 0`
and `cp ≥ 0`. -/
theorem tendsto_falling_div_atBot (hcp : 0 ≤ cp) (hcm : 0 < cm) :
    Tendsto (fun n => cm * hmR n / fibreChargeR cp cm n) atBot (𝓝 1) := by
  simp_rw [falling_div_eq]
  exact (tendsto_rising_div_atTop hcm hcp).comp tendsto_neg_atBot_atTop

/-- **The share of `𝔥⁻` in the two-ray walk's fibre point vanishes toward `+∞`**. Here `cp, cm ≥ 0`.
-/
theorem tendsto_falling_div_atTop (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    Tendsto (fun n => cm * hmR n / fibreChargeR cp cm n) atTop (𝓝 0) := by
  simp_rw [falling_div_eq]
  exact (tendsto_rising_div_atBot hcm hcp).comp tendsto_neg_atTop_atBot


/-- The escape share `cp·𝔥⁺/y` as a real quotient, with `y = 4 + cp·𝔥⁺ + cm·𝔥⁻` the two-ray walk's
fibre point. Here `cp, cm ≥ 0`. -/
theorem rising_div_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) :
    ENNReal.ofReal cp * risingHarmonic n / fibreCharge cp cm n =
      ENNReal.ofReal (cp * hpR n / fibreChargeR cp cm n) := by
  rw [risingHarmonic, fibreCharge, ← ENNReal.ofReal_mul hcp,
    ENNReal.ofReal_div_of_pos (fibreChargeR_pos hcp hcm n)]

/-- The escape share `cm·𝔥⁻/y` as a real quotient, with `y = 4 + cp·𝔥⁺ + cm·𝔥⁻` the two-ray walk's
fibre point. Here `cp, cm ≥ 0`. -/
theorem falling_div_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) :
    ENNReal.ofReal cm * fallingHarmonic n / fibreCharge cp cm n =
      ENNReal.ofReal (cm * hmR n / fibreChargeR cp cm n) := by
  rw [fallingHarmonic, fibreCharge, ← ENNReal.ofReal_mul hcm,
    ENNReal.ofReal_div_of_pos (fibreChargeR_pos hcp hcm n)]

/-- **The escape probability is the sum of the two escape shares** `cp·𝔥⁺/y + cm·𝔥⁻/y` at every
rule, at the fibre point `y = 4 + cp·𝔥⁺ + cm·𝔥⁻`. Here `cp, cm ≥ 0`, the charge is the unit charge
and the law is that of the two-ray walk. -/
theorem escapeProbability_fibreCharge_eq_add (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) :
    twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) n =
      ENNReal.ofReal cp * risingHarmonic n / fibreCharge cp cm n +
        ENNReal.ofReal cm * fallingHarmonic n / fibreCharge cp cm n := by
  have hF := fibreChargeR_pos hcp hcm n
  have := hpR_pos n
  have := hmR_pos n
  rw [escapeProbability_fibreCharge hcp hcm, rising_div_fibreCharge hcp hcm,
    falling_div_fibreCharge hcp hcm, ← ENNReal.ofReal_add (by positivity) (by positivity),
    add_div]

/-- **`cp·𝔥⁺/y` is harmonic for the spine kernel** at the fibre point. Here `cp, cm ≥ 0`, the charge
is the unit charge and the law is that of the two-ray walk. -/
theorem isHarmonic_spineKernel_rising (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    (twoRayWalk.spineKernel twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm)).IsHarmonic
        fun n => ENNReal.ofReal cp * risingHarmonic n / fibreCharge cp cm n := by
  obtain ⟨-, -, hout⟩ := prices_fibreCharge hcp hcm
  unfold spineKernel
  rw [hout]
  have hH := isHarmonic_ofReal (f := fun n => cp * hpR n)
    (fun n => mul_nonneg hcp (hpR_pos n).le) fun n => by linear_combination cp * upR_mul_hpR_add n
  have h := (NonnegKernel.isHarmonic_doobTransform_div_iff
    (fun n => (fibreCharge_pos hcp hcm n).ne') (fibreCharge_ne_top cp cm) _).2 hH
  convert h using 3 with n
  rw [risingHarmonic, ENNReal.ofReal_mul hcp]

/-- **`cm·𝔥⁻/y` is harmonic for the spine kernel** at the fibre point. Here `cp, cm ≥ 0`, the charge
is the unit charge and the law is that of the two-ray walk. -/
theorem isHarmonic_spineKernel_falling (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    (twoRayWalk.spineKernel twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm)).IsHarmonic
        fun n => ENNReal.ofReal cm * fallingHarmonic n / fibreCharge cp cm n := by
  obtain ⟨-, -, hout⟩ := prices_fibreCharge hcp hcm
  unfold spineKernel
  rw [hout]
  have hH := isHarmonic_ofReal (f := fun n => cm * hmR n)
    (fun n => mul_nonneg hcm (hmR_pos n).le) fun n => by linear_combination cm * upR_mul_hmR_add n
  have h := (NonnegKernel.isHarmonic_doobTransform_div_iff
    (fun n => (fibreCharge_pos hcp hcm n).ne') (fibreCharge_ne_top cp cm) _).2 hH
  convert h using 3 with n
  rw [fallingHarmonic, ENNReal.ofReal_mul hcm]


/-! ### Escape toward each end -/

/-- The paths that never stop and whose level tends along `l` form a measurable set. -/
theorem measurableSet_escape_level (l : Filter ℤ) [l.IsCountablyGenerated]
    [l.IsMeasurablyGenerated] :
    MeasurableSet
      {ω : ℕ → Option ℤ | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop l} := by
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · have : {ω : ℕ → Option ℤ | ∀ n, ω n ≠ none} = ⋂ n, {ω | ω n ≠ none} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n =>
      (measurable_pi_apply (n : ℕ) (measurableSet_singleton _)).compl
  · exact measurableSet_tendsto l fun n =>
      (Measurable.of_discrete (f := fun o : Option ℤ => o.getD 0)).comp (measurable_pi_apply n)


/-- **The limit of a function of the level along the spine's path**: at the fibre point, for `u`
tending to `a` toward `+∞` and to `b` toward `−∞`, along almost every path of the spine from `R_s`
the values `u(X_n)` (zero once the spine has stopped) tend to `a` on the paths escaping toward `+∞`,
to `b` on those escaping toward `−∞`, and to zero on the paths that stop. Here `cp, cm ≥ 0`, the
charge is the unit charge and the law is that of the two-ray walk. -/
theorem ae_tendsto_spinePathLaw_escape_level (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ)
    {u : ℤ → ℝ≥0∞} {a b : ℝ≥0∞} (hua : Tendsto u atTop (𝓝 a)) (hub : Tendsto u atBot (𝓝 b)) :
    ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s, Tendsto (fun n => (ω n).elim 0 u) atTop (𝓝
        ({ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop}.indicator
            (fun _ => a) ω +
          {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot}.indicator
            (fun _ => b) ω)) := by
  obtain ⟨hsp, hx, -⟩ := prices_fibreCharge hcp hcm
  have hm := hsp.isClosedShareProfile
  filter_upwards [ae_spinePathLaw_escape_level hcp hcm s, hx.ae_spinePathLaw_eq_none hm s]
    with ω hlev habs
  by_cases hesc : ∀ n, ω n ≠ none
  · have hval : (fun n => (ω n).elim 0 u) = u ∘ fun n => (ω n).getD 0 := funext fun n => by
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hesc n)
      simp [hk]
    rw [hval]
    rcases hlev hesc with h | h
    · have hnot : ¬Tendsto (fun n => (ω n).getD 0) atTop atBot :=
        h.not_tendsto disjoint_atTop_atBot
      rw [Set.indicator_of_mem (show ω ∈ {ω : ℕ → Option ℤ | (∀ n, ω n ≠ none) ∧
          Tendsto (fun n => (ω n).getD 0) atTop atTop} from ⟨hesc, h⟩),
        Set.indicator_of_notMem (fun hh => hnot hh.2), add_zero]
      exact hua.comp h
    · have hnot : ¬Tendsto (fun n => (ω n).getD 0) atTop atTop :=
        h.not_tendsto disjoint_atBot_atTop
      rw [Set.indicator_of_mem (show ω ∈ {ω : ℕ → Option ℤ | (∀ n, ω n ≠ none) ∧
          Tendsto (fun n => (ω n).getD 0) atTop atBot} from ⟨hesc, h⟩),
        Set.indicator_of_notMem (fun hh => hnot hh.2), zero_add]
      exact hub.comp h
  · obtain ⟨n0, hn0⟩ := not_forall.1 hesc
    rw [not_not] at hn0
    rw [Set.indicator_of_notMem (fun hh => hh.1 n0 hn0),
      Set.indicator_of_notMem (fun hh => hh.1 n0 hn0), add_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n0] with n hn
    rw [habs n0 n hn hn0]
    rfl

/-- **The spine escapes toward `+∞` with probability `cp·𝔥⁺(R_s)/y(R_s)`**, at the fibre point with
`cp > 0`. Here `cm ≥ 0`, the charge is the unit charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_atTop_of_pos (hcp : 0 < cp) (hcm : 0 ≤ cm) (s : ℤ) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
      ENNReal.ofReal cp * risingHarmonic s / fibreCharge cp cm s := by
  obtain ⟨hsp, hx, -⟩ := prices_fibreCharge hcp.le hcm
  have hm := hsp.isClosedShareProfile
  have hua : Tendsto (fun n => ENNReal.ofReal cp * risingHarmonic n / fibreCharge cp cm n)
      atTop (𝓝 1) := by
    simp_rw [rising_div_fibreCharge hcp.le hcm]
    simpa using ENNReal.tendsto_ofReal (tendsto_rising_div_atTop hcp hcm)
  have hub : Tendsto (fun n => ENNReal.ofReal cp * risingHarmonic n / fibreCharge cp cm n)
      atBot (𝓝 0) := by
    simp_rw [rising_div_fibreCharge hcp.le hcm]
    simpa using ENNReal.tendsto_ofReal (tendsto_rising_div_atBot hcp.le hcm)
  have hL := ae_tendsto_spinePathLaw_escape_level hcp.le hcm s hua hub
  simp only [Set.indicator_zero, add_zero] at hL
  have hb : ∀ n, ENNReal.ofReal cp * risingHarmonic n / fibreCharge cp cm n ≤ 1 := fun n => by
    rw [rising_div_fibreCharge hcp.le hcm]
    refine ENNReal.ofReal_le_one.2 ((div_le_one (fibreChargeR_pos hcp.le hcm n)).2 ?_)
    have := hmR_pos n
    unfold fibreChargeR
    nlinarith
  have h := hx.lintegral_spinePathLaw_eq_of_tendsto hm (isHarmonic_spineKernel_rising hcp.le hcm)
    ENNReal.one_ne_top hb hL
  rwa [lintegral_indicator_const (measurableSet_escape_level atTop), one_mul] at h

/-- **The spine escapes toward `−∞` with probability `cm·𝔥⁻(R_s)/y(R_s)`**, at the fibre point with
`cm > 0`. Here `cp ≥ 0`, the charge is the unit charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_atBot_of_pos (hcp : 0 ≤ cp) (hcm : 0 < cm) (s : ℤ) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
      ENNReal.ofReal cm * fallingHarmonic s / fibreCharge cp cm s := by
  obtain ⟨hsp, hx, -⟩ := prices_fibreCharge hcp hcm.le
  have hm := hsp.isClosedShareProfile
  have hua : Tendsto (fun n => ENNReal.ofReal cm * fallingHarmonic n / fibreCharge cp cm n)
      atTop (𝓝 0) := by
    simp_rw [falling_div_fibreCharge hcp hcm.le]
    simpa using ENNReal.tendsto_ofReal (tendsto_falling_div_atTop hcp hcm.le)
  have hub : Tendsto (fun n => ENNReal.ofReal cm * fallingHarmonic n / fibreCharge cp cm n)
      atBot (𝓝 1) := by
    simp_rw [falling_div_fibreCharge hcp hcm.le]
    simpa using ENNReal.tendsto_ofReal (tendsto_falling_div_atBot hcp hcm)
  have hL := ae_tendsto_spinePathLaw_escape_level hcp hcm.le s hua hub
  simp only [Set.indicator_zero, zero_add] at hL
  have hb : ∀ n, ENNReal.ofReal cm * fallingHarmonic n / fibreCharge cp cm n ≤ 1 := fun n => by
    rw [falling_div_fibreCharge hcp hcm.le]
    refine ENNReal.ofReal_le_one.2 ((div_le_one (fibreChargeR_pos hcp hcm.le n)).2 ?_)
    have := hpR_pos n
    unfold fibreChargeR
    nlinarith
  have h := hx.lintegral_spinePathLaw_eq_of_tendsto hm (isHarmonic_spineKernel_falling hcp hcm.le)
    ENNReal.one_ne_top hb hL
  rwa [lintegral_indicator_const (measurableSet_escape_level atBot), one_mul] at h

/-- **Escape splits between the two ends**: at the fibre point, the probabilities that the spine
from `R_s` escapes toward `+∞` and toward `−∞` sum to the escape probability
`cp·𝔥⁺(R_s)/y(R_s) + cm·𝔥⁻(R_s)/y(R_s)`. Here `cp, cm ≥ 0`, the charge is the unit charge and the
law is that of the two-ray walk. -/
theorem spinePathLaw_escape_atTop_add_atBot (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} +
        twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
      twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) s := by
  obtain ⟨hsp, hx, -⟩ := prices_fibreCharge hcp hcm
  have hm := hsp.isClosedShareProfile
  have hdisj : Disjoint
      {ω : ℕ → Option ℤ | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop}
      {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} :=
    Set.disjoint_left.2 fun ω h1 h2 => h1.2.not_tendsto disjoint_atTop_atBot h2.2
  rw [← hx.spinePathLaw_escape_eq hm s, ← measure_union hdisj (measurableSet_escape_level atBot)]
  refine measure_congr ?_
  filter_upwards [ae_spinePathLaw_escape_level hcp hcm s] with ω hω
  refine propext ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun he => ?_⟩
  rcases hω he with h | h
  · exact Or.inl ⟨he, h⟩
  · exact Or.inr ⟨he, h⟩


/-- **The spine escapes toward `+∞` with probability `cp·𝔥⁺(R_s)/y(R_s)`**, at every fibre point
(`cp, cm ≥ 0`) and from every rule; at `cp = 0` the probability is zero. Here the charge is the unit
charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_atTop (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
      ENNReal.ofReal cp * risingHarmonic s / fibreCharge cp cm s := by
  rcases hcp.lt_or_eq with hcp' | rfl
  · exact spinePathLaw_escape_atTop_of_pos hcp' hcm s
  have hz : ENNReal.ofReal 0 * risingHarmonic s / fibreCharge 0 cm s = 0 := by simp
  rw [hz]
  have hsum := spinePathLaw_escape_atTop_add_atBot le_rfl hcm s
  rw [escapeProbability_fibreCharge_eq_add le_rfl hcm, hz, zero_add] at hsum
  rcases hcm.lt_or_eq with hcm' | rfl
  · have hne : ENNReal.ofReal cm * fallingHarmonic s / fibreCharge 0 cm s ≠ ⊤ := by
      rw [falling_div_fibreCharge le_rfl hcm]
      exact ENNReal.ofReal_ne_top
    rw [spinePathLaw_escape_atBot_of_pos le_rfl hcm' s] at hsum
    exact (ENNReal.add_left_inj hne).1 (hsum.trans (zero_add _).symm)
  · have hz' : ENNReal.ofReal 0 * fallingHarmonic s / fibreCharge 0 0 s = 0 := by simp
    rw [hz'] at hsum
    exact (add_eq_zero.1 hsum).1

/-- **The spine escapes toward `−∞` with probability `cm·𝔥⁻(R_s)/y(R_s)`**, at every fibre point
(`cp, cm ≥ 0`) and from every rule; at `cm = 0` the probability is zero. Here the charge is the unit
charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_atBot (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (s : ℤ) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
      ENNReal.ofReal cm * fallingHarmonic s / fibreCharge cp cm s := by
  rcases hcm.lt_or_eq with hcm' | rfl
  · exact spinePathLaw_escape_atBot_of_pos hcp hcm' s
  have hz : ENNReal.ofReal 0 * fallingHarmonic s / fibreCharge cp 0 s = 0 := by simp
  rw [hz]
  have hsum := spinePathLaw_escape_atTop_add_atBot hcp le_rfl s
  rw [escapeProbability_fibreCharge_eq_add hcp le_rfl, hz, add_zero,
    spinePathLaw_escape_atTop hcp le_rfl s] at hsum
  have hne : ENNReal.ofReal cp * risingHarmonic s / fibreCharge cp 0 s ≠ ⊤ := by
    rw [rising_div_fibreCharge hcp le_rfl]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.add_right_inj hne).1 (hsum.trans (add_zero _).symm)

/-- **The escape toward each end from `R_0`**: at the fibre point (`cp, cm ≥ 0`) the spine from
`R_0` escapes toward `+∞` with probability `cp/(4 + cp + cm)` and toward `−∞` with probability
`cm/(4 + cp + cm)`. Here the charge is the unit charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_level_zero (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        ENNReal.ofReal (cp / (4 + cp + cm)) ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        ENNReal.ofReal (cm / (4 + cp + cm)) :=
  ⟨(spinePathLaw_escape_atTop hcp hcm 0).trans (escapeProbability_fibreCharge_zero hcp hcm).2.1,
    (spinePathLaw_escape_atBot hcp hcm 0).trans (escapeProbability_fibreCharge_zero hcp hcm).2.2⟩

/-! ### Packaged statements -/

/-- **The escaping spine of the two-ray walk goes to one end**: at every fibre point
`y = 4 + cp·𝔥⁺ + cm·𝔥⁻` (`cp, cm ≥ 0`) and from every rule `R_s`, along almost every path of the
spine that never stops the level tends to `+∞` or to `−∞`; the spine escapes toward `+∞` with
probability `cp·𝔥⁺(R_s)/y(R_s)` and toward `−∞` with probability `cm·𝔥⁻(R_s)/y(R_s)`, the two
summing to the escape probability; from `R_0` these are `cp/(4 + cp + cm)` and `cm/(4 + cp + cm)`.
Here the charge is the unit charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_level (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    (∀ s, ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s, (∀ n, ω n ≠ none) →
        Tendsto (fun n => (ω n).getD 0) atTop atTop ∨
          Tendsto (fun n => (ω n).getD 0) atTop atBot) ∧
      (∀ s, twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        ENNReal.ofReal cp * risingHarmonic s / fibreCharge cp cm s) ∧
      (∀ s, twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        ENNReal.ofReal cm * fallingHarmonic s / fibreCharge cp cm s) ∧
      (∀ s, twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} +
          twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) s {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        twoRayWalk.escapeProbability twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) s) ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
          ENNReal.ofReal (cp / (4 + cp + cm)) ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
          ENNReal.ofReal (cm / (4 + cp + cm)) :=
  ⟨ae_spinePathLaw_escape_level hcp hcm, spinePathLaw_escape_atTop hcp hcm,
    spinePathLaw_escape_atBot hcp hcm, spinePathLaw_escape_atTop_add_atBot hcp hcm,
    spinePathLaw_escape_level_zero hcp hcm⟩

/-- **Three fibre points**: from `R_0` the spine escapes toward `+∞` with probability `1/5, 0, 2/9`
and toward `−∞` with probability `0, 1/5, 1/3` at `(cp, cm) = (1, 0), (0, 1), (2, 3)`. Here the
charge is the unit charge and the law is that of the two-ray walk. -/
theorem spinePathLaw_escape_level_values :
    (twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
      (fibreCharge 1 0) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        ENNReal.ofReal (1 / 5) ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
      (fibreCharge 1 0) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        0) ∧
    (twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1))
      (fibreCharge 0 1) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        0 ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1))
      (fibreCharge 0 1) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        ENNReal.ofReal (1 / 5)) ∧
    (twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3))
      (fibreCharge 2 3) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        ENNReal.ofReal (2 / 9) ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3))
      (fibreCharge 2 3) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        ENNReal.ofReal (1 / 3)) := by
  obtain ⟨a1, a2⟩ := spinePathLaw_escape_level_zero (cp := 1) (cm := 0) zero_le_one le_rfl
  obtain ⟨b1, b2⟩ := spinePathLaw_escape_level_zero (cp := 0) (cm := 1) le_rfl zero_le_one
  obtain ⟨c1, c2⟩ := spinePathLaw_escape_level_zero (cp := 2) (cm := 3) (by norm_num)
    (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [a1]; norm_num
  · rw [a2]; norm_num
  · rw [b1]; norm_num
  · rw [b2]; norm_num
  · rw [c1]; norm_num
  · rw [c2]; norm_num

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars

end
