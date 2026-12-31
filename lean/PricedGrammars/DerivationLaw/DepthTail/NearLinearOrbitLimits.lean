/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.NearLinearOrbit
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalClassPowerResidues
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps

/-!
# The limits of a near-linear orbit at every critical height

A near-linear orbit of a nonnegative matrix of spectral radius at most one is followed up the
critical heights. Where the rules reach no critical class it is geometrically small; on a set of
rules whose block has radius below one it follows the rules referenced outside; and a critical
class above the previous height gains one power of `n`. This module proves the resulting limits at
the binomial scales.

## Main definitions

* `PricedGrammars.DepthTail.HasOrbitLimitsAt` — the limits at the scale `C(n + j, j)` of every rule
  of critical height at most `j + 1`.

## Main results

* `IsNearLinearOrbit.tendsto_div_of_blockOn` — the linear step.
* `IsNearLinearOrbit.exists_le_geometric` — geometric smallness at critical height zero.
* `IsNearLinearOrbit.exists_tendsto_div_of_ruleHeight_le` — one critical height, from the limits of
  its critical classes.
* `IsNearLinearOrbit.hasOrbitLimitsAt` — every critical height, for aperiodic critical classes.
* `IsNearLinearOrbit.limit_of_ruleHeight` — the same read rule by rule.

## Modeling decisions

* A class is aperiodic in the form that one power of the matrix is positive on it.
* The orbit is asked to stay bounded below by a positive number on the critical classes.

## Scope

* Finite index set, critical classes with a positive power only.

## Tags

critical height, binomial scale, near-linear orbit
-/

@[expose] public section

open PricedGrammars.DepthTail Filter PricedGrammars
open scoped Matrix Topology

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The linear step.** On a set `L` of rules whose block has radius below one, a near-linear orbit
follows the rules referenced outside `L`: at a positive scale `s` with `s (n + 1) / s n → 1` and
`θ ^ n s n → 0`, if `w n S / s n → κ S` at every rule `S` outside `L` referenced from `L`, and `κ`
solves `κ = M κ` on `L`, then `w n R / s n → κ R` on `L`. -/
theorem IsNearLinearOrbit.tendsto_div_of_blockOn {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M L).map Complex.ofReal) < 1)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsl : Tendsto (fun n => θ ^ n * s n) atTop (𝓝 0))
    (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1)) {κ : V → ℝ}
    (hκL : ∀ R ∈ L, (M *ᵥ κ) R = κ R)
    (hκ : ∀ R ∈ L, ∀ S, S ∉ L → M R S ≠ 0 → Tendsto (fun n => w n S / s n) atTop (𝓝 (κ S)))
    {R : V} (hR : R ∈ L) : Tendsto (fun n => w n R / s n) atTop (𝓝 (κ R)) := by
  refine Matrix.tendsto_div_of_blockOn_of_defect_le (t := fun n => K * θ ^ n) (r := fun _ => 0)
    hD.nonneg hρ hs0 hsr hD.w_nonneg (fun n R _ => hD.up n R)
    (by simpa [mul_assoc] using hsl.const_mul K) tendsto_const_nhds (fun n R _ => ?_) hκL hκ hR
  rw [zero_mul, add_zero]
  exact hD.low n R

/-- **At critical height zero** a near-linear orbit is geometrically small, the matrix having
spectral radius at most one. -/
theorem IsNearLinearOrbit.exists_le_geometric {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) :
    ∃ K₁ r : ℝ, 0 ≤ K₁ ∧ 0 < r ∧ r < 1 ∧ ∀ (n : ℕ) (R : V), ruleHeight M R ≤ 0 →
      w n R ≤ K₁ * r ^ n := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, fun n R => (hV.false R).elim⟩
  have hMnn := hD.nonneg
  have hw0 := hD.w_nonneg
  obtain ⟨N, hN⟩ : ∃ N : Set V, ∀ R, R ∈ N ↔ ruleHeight M R ≤ 0 :=
    ⟨{R | ruleHeight M R ≤ 0}, fun _ => Iff.rfl⟩
  have hρ : spectralRadius ℂ ((Matrix.blockOn M N).map Complex.ofReal) < 1 :=
    DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad fun C hC c hc hcN =>
      absurd ((one_le_ruleHeight_iff hMnn).2 ⟨C, hC, c, hc, hC.1.connected c hc c hc⟩)
        (by have := (hN c).1 hcN; omega)
  have hBnn := Matrix.blockOn_nonneg hMnn N
  obtain ⟨h, q, hh, hq0, hq1, hBh⟩ := DepthTail.exists_contraction hBnn hρ
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ S, w 0 S := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact Finset.sum_nonneg fun S _ => hw0 0 S
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = W * ∑ i, (h i)⁻¹ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₀ := by
    rw [hK₀]
    exact mul_nonneg hW0 (Finset.sum_nonneg fun i _ => (inv_pos.2 (hh i)).le)
  have hK1 : ∀ R, w 0 R ≤ K₀ * h R := fun R => by
    have h1 : (h R)⁻¹ ≤ ∑ i, (h i)⁻¹ :=
      Finset.single_le_sum (f := fun i => (h i)⁻¹) (fun i _ => (inv_pos.2 (hh i)).le)
        (Finset.mem_univ R)
    have h2 : w 0 R ≤ W := by
      rw [hW]; exact Finset.single_le_sum (fun S _ => hw0 0 S) (Finset.mem_univ R)
    calc w 0 R ≤ W := h2
      _ = W * ((h R)⁻¹ * h R) := by rw [inv_mul_cancel₀ (hh R).ne', mul_one]
      _ ≤ W * ((∑ i, (h i)⁻¹) * h R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hh R).le) hW0
      _ = K₀ * h R := by rw [hK₀]; ring
  have hstep : ∀ (n : ℕ) (R : V), R ∈ N → w n R ≤ K₀ * q ^ n * h R := by
    intro n
    induction n with
    | zero =>
      intro R _
      simpa using hK1 R
    | succ n ih =>
      intro R hR
      refine (hD.up n R).trans ?_
      have h2 : (M *ᵥ w n) R ≤ K₀ * q ^ n * (Matrix.blockOn M N *ᵥ h) R := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S ∈ N
        · rw [Matrix.blockOn_of_mem hR hS]
          have := mul_le_mul_of_nonneg_left (ih S hS) (hMnn R S)
          linarith
        · have hz : M R S = 0 := by
            by_contra hne
            have h1 : 1 ≤ ruleHeight M S := by
              by_contra h
              exact hS ((hN S).2 (by omega))
            have h2 := ruleHeight_le_of_reachable hMnn (Matrix.reachable_of_apply_pos
              (lt_of_le_of_ne (hMnn R S) (Ne.symm hne)))
            have h3 := (hN R).1 hR
            omega
          rw [hz, Matrix.blockOn_of_notMem_right hS]
          simp
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_left (hBh R) (mul_nonneg hK0 (pow_nonneg hq0 n))
      rw [pow_succ]
      linarith
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ i, h i := ⟨_, rfl⟩
  have hHle : ∀ R, h R ≤ H := fun R => by
    rw [hH]; exact Finset.single_le_sum (fun i _ => (hh i).le) (Finset.mem_univ R)
  have hH0 : 0 ≤ H := by rw [hH]; exact Finset.sum_nonneg fun i _ => (hh i).le
  refine ⟨K₀ * H, max q (1 / 2), mul_nonneg hK0 hH0, lt_max_of_lt_right (by norm_num),
    max_lt hq1 (by norm_num), fun n R hR => ?_⟩
  refine (hstep n R ((hN R).2 hR)).trans ?_
  have h1 : q ^ n ≤ max q (1 / 2) ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
  calc K₀ * q ^ n * h R ≤ K₀ * max q (1 / 2) ^ n * H :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hK0) (hHle R) (hh R).le
          (mul_nonneg hK0 (pow_nonneg (le_trans hq0 (le_max_left _ _)) n))
    _ = K₀ * H * max q (1 / 2) ^ n := by ring

/-- **One critical height.** If the rules of critical height at most `j` are of smaller order than
the scale `s` and the critical classes of height `j + 1` have positive limits at the scale `s`, then
every rule of critical height at most `j + 1` has a limit at the scale `s`, positive exactly at
height `j + 1`. Here the matrix has spectral radius at most one, and the scale `s` is positive with
`s (n + 1) / s n → 1` and `θ ^ n s n → 0`, `θ` the rate in the defect of the orbit. -/
theorem IsNearLinearOrbit.exists_tendsto_div_of_ruleHeight_le {M : Matrix V V ℝ} {w : ℕ → V → ℝ}
    {K θ : ℝ} (hD : IsNearLinearOrbit M w K θ)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {j : ℕ} {s : ℕ → ℝ}
    (hs0 : ∀ n, 0 < s n) (hsl : Tendsto (fun n => θ ^ n * s n) atTop (𝓝 0))
    (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    (hlow : ∀ S, ruleHeight M S ≤ j → Tendsto (fun n => w n S / s n) atTop (𝓝 0))
    (hcrit : ∀ C, DepthTail.IsCriticalClass M C →
      (∀ c ∈ C, j + 1 ≤ ruleHeight M c ∧ ruleHeight M c ≤ j + 1) →
      ∀ c ∈ C, ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun n => w n c / s n) atTop (𝓝 κ)) :
    ∀ R, ruleHeight M R ≤ j + 1 → ∃ κ : ℝ, 0 ≤ κ ∧
      Tendsto (fun n => w n R / s n) atTop (𝓝 κ) ∧ (0 < κ ↔ j + 1 ≤ ruleHeight M R) := by
  classical
  intro R₀ hR₀
  have hne : Nonempty V := ⟨R₀⟩
  have hMnn : ∀ i j, 0 ≤ M i j := hD.nonneg
  -- the rules of the top critical height outside the critical classes
  obtain ⟨L, hL⟩ : ∃ L : Set V, ∀ S, S ∈ L ↔ (j + 1 ≤ ruleHeight M S ∧
      ruleHeight M S ≤ j + 1 ∧ ∀ C, DepthTail.IsCriticalClass M C → S ∉ C) :=
    ⟨{S | j + 1 ≤ ruleHeight M S ∧ ruleHeight M S ≤ j + 1 ∧
      ∀ C, DepthTail.IsCriticalClass M C → S ∉ C}, fun _ => Iff.rfl⟩
  -- the limits off `L`
  have hoff : ∀ S, ∃ l : ℝ, 0 ≤ l ∧ (S ∉ L → ruleHeight M S ≤ j + 1 →
      Tendsto (fun n => w n S / s n) atTop (𝓝 l) ∧
        (0 < l ↔ j + 1 ≤ ruleHeight M S)) := by
    intro S
    by_cases h2 : j + 2 ≤ ruleHeight M S
    · exact ⟨0, le_rfl, fun _ h => by omega⟩
    by_cases hSL : S ∈ L
    · exact ⟨0, le_rfl, fun h _ => absurd hSL h⟩
    by_cases h1 : j + 1 ≤ ruleHeight M S
    · have hex : ∃ C, DepthTail.IsCriticalClass M C ∧ S ∈ C := by
        by_contra hcon
        exact hSL ((hL S).2 ⟨h1, by omega, fun C hC hS => hcon ⟨C, hC, hS⟩⟩)
      obtain ⟨C, hC, hSC⟩ := hex
      have htop : ∀ c ∈ C, j + 1 ≤ ruleHeight M c ∧ ruleHeight M c ≤ j + 1 :=
        fun c hc => ⟨h1.trans (ruleHeight_le_of_reachable hMnn (hC.1.connected c hc S hSC)), by
          have := ruleHeight_le_of_reachable hMnn (hC.1.connected S hSC c hc)
          omega⟩
      obtain ⟨κ, hκ, ht⟩ := hcrit C hC htop S hSC
      exact ⟨κ, hκ.le, fun _ _ => ⟨ht, iff_of_true hκ h1⟩⟩
    · exact ⟨0, le_rfl, fun _ _ => ⟨hlow S (by omega), iff_of_false (lt_irrefl _) h1⟩⟩
  choose lam hlam0 hlam using hoff
  -- the block on `L` and the solution of `κ = M κ` on `L`
  have hρ : spectralRadius ℂ ((Matrix.blockOn M L).map Complex.ofReal) < 1 :=
    DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad fun C hC c hc hcL =>
      ((hL c).1 hcL).2.2 C hC hc
  obtain ⟨κ, hκ0, hκoff, hκL⟩ :=
    Matrix.exists_nonneg_eq_mulVec_on_of_blockOn_lt_one hMnn hρ fun S _ => hlam0 S
  have hreach2 : ∀ R S, ruleHeight M R ≤ j + 1 → M.Reachable R S →
      ruleHeight M S ≤ j + 1 := fun R S h hRS =>
    (ruleHeight_le_of_reachable hMnn hRS).trans h
  have hlin : ∀ R ∈ L, Tendsto (fun n => w n R / s n) atTop (𝓝 (κ R)) :=
    fun R hR => tendsto_div_of_blockOn hD hρ hs0 hsl hsr hκL (fun R' hR' S hS hM0 => by
      rw [hκoff S hS]
      exact (hlam S hS (hreach2 R' S ((hL R').1 hR').2.1 (Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hMnn R' S) (Ne.symm hM0))))).1) hR
  -- positivity on `L`
  have hpos : ∀ R ∈ L, 0 < κ R := by
    intro R hR
    obtain ⟨h1, h2, -⟩ := (hL R).1 hR
    obtain ⟨C, hC, c, hc, hRc, h'⟩ := (add_one_le_ruleHeight_iff hMnn).1 h1
    have hc1 : j + 1 ≤ ruleHeight M c :=
      (add_one_le_ruleHeight_iff hMnn).2 ⟨C, hC, c, hc, hC.1.connected c hc c hc, h'⟩
    have hgood : ∀ X, (X = R ∨ M.Reachable R X) → M.Reachable X c →
        X ∈ L ∨ 0 < κ X := by
      intro X hX hXc
      by_cases hXL : X ∈ L
      · exact Or.inl hXL
      · right
        have hX2 : ruleHeight M X ≤ j + 1 := by
          rcases hX with heq | hX
          · exact heq ▸ h2
          · exact hreach2 R X h2 hX
        rw [hκoff X hXL]
        exact ((hlam X hXL hX2).2).2 (hc1.trans (ruleHeight_le_of_reachable hMnn hXc))
    have hcL : c ∉ L := fun h => ((hL c).1 h).2.2 C hC hc
    have hcpos : 0 < κ c := by
      rw [hκoff c hcL]
      exact ((hlam c hcL (hreach2 R c h2 hRc)).2).2 hc1
    obtain ⟨k, hk, hp⟩ := hRc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact pos_of_pow_pos_of_harmonicOn hMnn hκ0 hκL hcpos hgood m R (Or.inl rfl) hp
  by_cases hRL : R₀ ∈ L
  · exact ⟨κ R₀, hκ0 R₀, hlin R₀ hRL, iff_of_true (hpos R₀ hRL) ((hL R₀).1 hRL).1⟩
  · exact ⟨lam R₀, hlam0 R₀, hlam R₀ hRL hR₀⟩

end Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The limits at critical height `j + 1`: at the scale `C(n + j, j)` every rule of critical
height at most `j + 1` has a limit, positive exactly at height `j + 1`. -/
def HasOrbitLimitsAt (M : Matrix V V ℝ) (w : ℕ → V → ℝ) (j : ℕ) : Prop :=
  ∀ R, ruleHeight M R ≤ j + 1 → ∃ κ : ℝ, 0 ≤ κ ∧
    Tendsto (fun n => w n R / Real.binomScale j n) atTop (𝓝 κ) ∧ (0 < κ ↔ j + 1 ≤ ruleHeight M R)

end PricedGrammars.DepthTail

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Every critical height**: for a near-linear orbit of a matrix of radius at most one whose
critical classes are aperiodic, bounded below by a positive number at each rule of a critical class,
the limits exist at every critical height. -/
theorem IsNearLinearOrbit.hasOrbitLimitsAt {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1)
    (hprim : ∀ C, DepthTail.IsCriticalClass M C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (M ^ k) a b)
    (hpos : ∀ C, DepthTail.IsCriticalClass M C → ∀ c ∈ C, ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ w n c) :
    ∀ j, HasOrbitLimitsAt M w j := by
  classical
  have hMnn := hD.nonneg
  have hw0 := hD.w_nonneg
  intro j
  induction j with
  | zero =>
    obtain ⟨K₁, r, hK₁, hr0, hr1, hgeo⟩ := exists_le_geometric hD hrad
    refine exists_tendsto_div_of_ruleHeight_le hD hrad (j := 0) (s := Real.binomScale 0)
      (Real.binomScale_pos 0)
      (Real.tendsto_pow_mul_binomScale hD.θ_pos hD.θ_lt 0) (Real.tendsto_binomScale_succ_div 0)
        (fun S hS => ?_)
      (fun C hC htop c hc => ?_)
    · have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul K₁
      rw [mul_zero] at h1
      refine squeeze_zero (fun n => div_nonneg (hw0 n S) (Real.binomScale_pos 0 n).le) (fun n => ?_)
        h1
      rw [Real.binomScale_zero, div_one]
      exact hgeo n S hS
    · obtain ⟨u, v, hu, hv, hu0, hv0, hum, hvm, huv, hpow⟩ :=
        IsCriticalClass.exists_perron_pow_limit hMnn hC (hprim C hC)
      obtain ⟨δ, hδ, hδw⟩ := hpos C hC c hc
      obtain ⟨κ, hκ, ht⟩ :=
        exists_tendsto_of_geometric_outside hD hu hu0 hum hvm huv hpow hK₁ hr0.le hr1
        (fun b hb S hS hM0 n => hgeo n S (by
          have h2 : ruleHeight M b ≤ 1 := (htop b hb).2
          have := ruleHeight_lt_of_exit hMnn hC hb hS (Matrix.reachable_of_apply_pos
            (lt_of_le_of_ne (hMnn b S) (Ne.symm hM0)))
          omega)) hc hδ hδw
      refine ⟨κ, hκ, ?_⟩
      simpa only [Real.binomScale_zero, div_one] using ht
  | succ j ih =>
    refine exists_tendsto_div_of_ruleHeight_le hD hrad (j := j + 1) (s := Real.binomScale (j + 1))
      (Real.binomScale_pos (j + 1))
      (Real.tendsto_pow_mul_binomScale hD.θ_pos hD.θ_lt (j + 1))
        (Real.tendsto_binomScale_succ_div (j + 1)) (fun S hS => ?_)
      (fun C hC htop c hc => ?_)
    · obtain ⟨l, -, hl, -⟩ := ih S hS
      have h1 := hl.mul (Real.tendsto_binomScale_div_binomScale_succ j)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      have := (Real.binomScale_pos j n).ne'
      field_simp
    · obtain ⟨u, v, hu, hv, hu0, hv0, hum, hvm, huv, hpow⟩ :=
        IsCriticalClass.exists_perron_pow_limit hMnn hC (hprim C hC)
      have hbelow : ∀ S, ∃ l : ℝ, 0 ≤ l ∧ (ruleHeight M S ≤ j + 1 →
          Tendsto (fun n => w n S / Real.binomScale j n) atTop (𝓝 l) ∧
            (0 < l ↔ j + 1 ≤ ruleHeight M S)) := by
        intro S
        by_cases h2 : j + 2 ≤ ruleHeight M S
        · exact ⟨0, le_rfl, fun h => by omega⟩
        · obtain ⟨l, hl0, hl, hliff⟩ := ih S (by omega)
          exact ⟨l, hl0, fun _ => ⟨hl, hliff⟩⟩
      choose lam hlam0 hlam using hbelow
      have hout : ∀ b ∈ C, ∀ S, S ∉ C → M b S ≠ 0 → ruleHeight M S ≤ j + 1 :=
        fun b hb S hS hM0 => by
          have := ruleHeight_lt_of_exit hMnn hC hb hS (Matrix.reachable_of_apply_pos
            (lt_of_le_of_ne (hMnn b S) (Ne.symm hM0)))
          have := (htop b hb).2
          omega
      have ht := tendsto_div_binomScale_succ hD hu hu0 hum hvm huv hpow j (lam := lam)
        (fun b hb S hS hM0 => (hlam S (hout b hb S hS hM0)).1) hc
      obtain ⟨a, ha, b, hb, hab, hbd⟩ := exists_exit_edge_ruleHeight hMnn hC hc (htop c hc).1
      have hb2 : ruleHeight M b ≤ j + 1 := by
        have := ruleHeight_lt_of_exit hMnn hC ha hb (Matrix.reachable_of_apply_pos hab)
        have := (htop a ha).2
        omega
      have hlb : 0 < lam b := ((hlam b hb2).2).2 hbd
      have hunn : ∀ i, 0 ≤ u i := fun i => by
        by_cases hi : i ∈ C
        · exact (hu i hi).le
        · rw [hu0 i hi]
      have hg : 0 < ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * lam S) := by
        refine Finset.sum_pos' (fun i _ => mul_nonneg (hunn i)
          (Finset.sum_nonneg fun S _ => ?_)) ⟨a, Finset.mem_univ a, mul_pos (hu a ha)
            (Finset.sum_pos' (fun S _ => ?_) ⟨b, Finset.mem_univ b, ?_⟩)⟩
        · split_ifs
          · exact le_rfl
          · exact mul_nonneg (hMnn i S) (hlam0 S)
        · split_ifs
          · exact le_rfl
          · exact mul_nonneg (hMnn a S) (hlam0 S)
        · rw [if_neg hb]; exact mul_pos hab hlb
      exact ⟨_, mul_pos hg (hv c hc), ht⟩

/-- **The limit of a near-linear orbit rule by rule.** For a matrix of radius at most one with
aperiodic critical classes and an orbit bounded below by a positive number at each of their rules:
at a rule of critical height `0` the orbit is geometrically small, and at a rule of critical height
`k + 1` it has a positive limit at the scale `C(n + k, k)`. -/
theorem IsNearLinearOrbit.limit_of_ruleHeight {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1)
    (hprim : ∀ C, DepthTail.IsCriticalClass M C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (M ^ k) a b)
    (hpos : ∀ C, DepthTail.IsCriticalClass M C → ∀ c ∈ C, ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ w n c)
    (R : V) :
    (ruleHeight M R = 0 → ∃ K₁ r : ℝ, 0 ≤ K₁ ∧ 0 < r ∧ r < 1 ∧ ∀ n, w n R ≤ K₁ * r ^ n) ∧
    (∀ k, ruleHeight M R = k + 1 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n => w n R / Real.binomScale k n) atTop (𝓝 c)) := by
  have hMnn := hD.nonneg
  refine ⟨fun h0 => ?_, fun k hk => ?_⟩
  · obtain ⟨K₁, r, hK, hr0, hr1, hgeo⟩ := exists_le_geometric hD hrad
    refine ⟨K₁, r, hK, hr0, hr1, fun n => hgeo n R h0.le⟩
  · have h1 : k + 1 ≤ ruleHeight M R := hk.ge
    have h2 : ruleHeight M R ≤ k + 1 := hk.le
    obtain ⟨κ, -, hκ, hiff⟩ := hasOrbitLimitsAt hD hrad hprim hpos k R h2
    exact ⟨κ, hiff.2 h1, hκ⟩

end Matrix
