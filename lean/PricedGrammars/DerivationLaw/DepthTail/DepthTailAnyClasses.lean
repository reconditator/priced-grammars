/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.DecayScale
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainSteps
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.DerivationLaw.DepthTail.CriticalClassStep
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# The depth tail at every rule of a system of spectral radius at most one

For a probabilistic system whose mean matrix has spectral radius at most one, and whose critical
classes each have a branching production, the depth tail `1 - 𝔉^n(0)_R` of a rule of critical
height `0` is geometrically small, and that of a rule of critical height `k + 1` is
asymptotically a positive constant times `n ^ (-2 ^ (-k))`. The proof goes up through the
critical heights: the geometric bound below every critical class, then at each height the critical
classes, and the linear step for the other rules. Critical classes may have any size and period.

## Main results

* `PricedGrammars.DepthTail.depthTail_of_ruleHeight` — the depth tail at every rule of the
  system.
* `PricedGrammars.Skeleton.depthMass_of_ruleHeight` — the same for the mass of derivations of a
  grammar whose derivations finish.
* `PricedGrammars.DepthTail.HasTailLimitsAt`, `PricedGrammars.DepthTail.hasTailLimitsAt` — the
  limits at one critical height, and at all of them.

## Modeling decisions

* A branching production is one of positive coefficient with at least two references into its
  class.
* The critical height of a rule is the greatest number of critical classes on a chain going down
  from it.

## Scope

* Finite systems of spectral radius at most one.
* Existence and positivity of the constants; their values are not computed here.
-/

@[expose] public section

open Matrix Filter MonotonePolySystem PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

open scoped Classical in
/-- A critical class with a branching production has Perron vectors making it
`IsBranchingPerronPair`. -/
theorem IsCriticalClass.exists_isBranchingPerronPair (F : MonotonePolySystem V) {C : Set V}
    (hC : DepthTail.IsCriticalClass F.meanMatrix C)
    (hbr : ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    ∃ u v : V → ℝ, IsBranchingPerronPair F C u v := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨x, hx⟩ := hC.1.nonempty
  have : Nonempty V := ⟨x⟩
  obtain ⟨u, v, rho, hrho, hu, hv, hu0, hv0, hum, hvm, huv⟩ :=
    Matrix.exists_class_perron_pair hMnn hC.1
  have h1 := Matrix.spectralRadius_blockOn_class hMnn hC.1.nonempty hrho hu hu0 hum
  rw [hC.2] at h1
  have hrho1 : rho = 1 := ENNReal.ofReal_eq_one.1 h1.symm
  subst hrho1
  rw [one_smul] at hum hvm
  refine ⟨u, v, ⟨?_, ⟨fun R hR => ⟨hu R hR, hv R hR⟩, fun R hR => ⟨hu0 R hR, hv0 R hR⟩, hum, hvm,
    huv⟩, hbr⟩⟩
  have := DepthTail.isIrreducible_restrict F C hC.1
  rwa [DepthTail.restrictSystem_meanMatrix] at this

/-- **Below every critical class** the depth tail is geometrically small: at the rules of critical
height `0` of a probabilistic system of spectral radius at most one. -/
theorem exists_one_sub_iterate_le_geometric (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ (n : ℕ) (R : V), ruleHeight F.meanMatrix R ≤ 0 →
      1 - F.evalReal^[n] 0 R ≤ K * r ^ n := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, fun n R => (hV.false R).elim⟩
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨N, hN⟩ : ∃ N : Set V, ∀ R, R ∈ N ↔ ruleHeight F.meanMatrix R ≤ 0 :=
    ⟨{R | ruleHeight F.meanMatrix R ≤ 0}, fun _ => Iff.rfl⟩
  have hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix N).map Complex.ofReal) < 1 :=
    DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad fun C hC c hc hcN =>
      absurd ((one_le_ruleHeight_iff hMnn).2 ⟨C, hC, c, hc, hC.1.connected c hc c hc⟩)
        (by have := (hN c).1 hcN; omega)
  have hBnn := Matrix.blockOn_nonneg hMnn N
  obtain ⟨h, q, hh, hq0, hq1, hBh⟩ := DepthTail.exists_contraction hBnn hρ
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i, (h i)⁻¹ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact Finset.sum_nonneg fun i _ => (inv_pos.2 (hh i)).le
  have hK1 : ∀ R, 1 ≤ K * h R := fun R => by
    have h1 : (h R)⁻¹ ≤ K := by
      rw [hK]
      exact Finset.single_le_sum (f := fun i => (h i)⁻¹) (fun i _ => (inv_pos.2 (hh i)).le)
        (Finset.mem_univ R)
    calc (1 : ℝ) = (h R)⁻¹ * h R := (inv_mul_cancel₀ (hh R).ne').symm
      _ ≤ K * h R := mul_le_mul_of_nonneg_right h1 (hh R).le
  have hstep : ∀ (n : ℕ) (R : V), R ∈ N → 1 - F.evalReal^[n] 0 R ≤ K * q ^ n * h R := by
    intro n
    induction n with
    | zero =>
      intro R _
      simpa using hK1 R
    | succ n ih =>
      intro R hR
      have h1 := F.one_sub_evalReal_le hF (y := F.evalReal^[n] 0) (F.iterate_evalReal_nonneg n)
        (F.iterate_evalReal_le_one hF n) R
      rw [Function.iterate_succ_apply']
      refine h1.trans ?_
      have h2 : (F.meanMatrix *ᵥ (1 - F.evalReal^[n] 0)) R ≤
          K * q ^ n * (Matrix.blockOn F.meanMatrix N *ᵥ h) R := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S ∈ N
        · rw [Matrix.blockOn_of_mem hR hS]
          have := mul_le_mul_of_nonneg_left (ih S hS) (hMnn R S)
          simp only [Pi.sub_apply, Pi.one_apply]
          linarith
        · have hz : F.meanMatrix R S = 0 := by
            by_contra hne
            have h1 : 1 ≤ ruleHeight F.meanMatrix S := by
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
  refine ⟨K * H, max q (1 / 2), mul_nonneg hK0 hH0, lt_max_of_lt_right (by norm_num),
    max_lt hq1 (by norm_num), fun n R hR => ?_⟩
  refine (hstep n R ((hN R).2 hR)).trans ?_
  have h1 : q ^ n ≤ max q (1 / 2) ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
  calc K * q ^ n * h R ≤ K * max q (1 / 2) ^ n * H :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hK0) (hHle R) (hh R).le
          (mul_nonneg hK0 (pow_nonneg (le_trans hq0 (le_max_left _ _)) n))
    _ = K * H * max q (1 / 2) ^ n := by ring

/-- The limits at critical height `j + 1`: at the scale `(n + 1) ^ (-(1/2)^j)` every rule of
critical height at most `j + 1` has a nonnegative limit of its depth tail, positive exactly at
critical height `j + 1`. -/
def HasTailLimitsAt (F : MonotonePolySystem V) (j : ℕ) : Prop :=
  ∀ R, ruleHeight F.meanMatrix R ≤ j + 1 → ∃ κ : ℝ, 0 ≤ κ ∧
    Tendsto (fun n => (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ j) n) atTop (𝓝 κ) ∧
    (0 < κ ↔ j + 1 ≤ ruleHeight F.meanMatrix R)

/-- **One critical height.** Suppose the depth tails of the rules of critical height at most `j` are
of smaller order than the scale `s`, with `s (n + 1) / s n → 1`, and the critical classes of
critical height `j + 1` have positive limits at the scale `s`. Then every rule of critical height at
most `j + 1` has a limit at the scale `s`, positive exactly at critical height `j + 1`. Here the
system is probabilistic of spectral radius at most one, and the scale `s` is positive and tends to
zero. -/
theorem exists_tendsto_div_of_ruleHeight_le (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {j : ℕ} {s : ℕ → ℝ}
    (hs0 : ∀ n, 0 < s n) (hsl : Tendsto s atTop (𝓝 0))
    (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    (hlow : ∀ S, ruleHeight F.meanMatrix S ≤ j →
      Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n) atTop (𝓝 0))
    (hcrit : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, j + 1 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 1) →
      ∀ c ∈ C, ∃ κ : ℝ, 0 < κ ∧
        Tendsto (fun n => (1 - F.evalReal^[n] 0 c) / s n) atTop (𝓝 κ)) :
    ∀ R, ruleHeight F.meanMatrix R ≤ j + 1 → ∃ κ : ℝ, 0 ≤ κ ∧
      Tendsto (fun n => (1 - F.evalReal^[n] 0 R) / s n) atTop (𝓝 κ) ∧
      (0 < κ ↔ j + 1 ≤ ruleHeight F.meanMatrix R) := by
  classical
  intro R₀ hR₀
  have hne : Nonempty V := ⟨R₀⟩
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  -- the rules of the top level outside the critical classes
  obtain ⟨L, hL⟩ : ∃ L : Set V, ∀ S, S ∈ L ↔ (j + 1 ≤ ruleHeight F.meanMatrix S ∧
      ruleHeight F.meanMatrix S ≤ j + 1 ∧ ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → S ∉ C) :=
    ⟨{S | j + 1 ≤ ruleHeight F.meanMatrix S ∧ ruleHeight F.meanMatrix S ≤ j + 1 ∧
      ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → S ∉ C}, fun _ => Iff.rfl⟩
  -- the limits off `L`
  have hoff : ∀ S, ∃ l : ℝ, 0 ≤ l ∧ (S ∉ L → ruleHeight F.meanMatrix S ≤ j + 1 →
      Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / s n) atTop (𝓝 l) ∧
        (0 < l ↔ j + 1 ≤ ruleHeight F.meanMatrix S)) := by
    intro S
    by_cases h2 : j + 2 ≤ ruleHeight F.meanMatrix S
    · exact ⟨0, le_rfl, fun _ h => by omega⟩
    by_cases hSL : S ∈ L
    · exact ⟨0, le_rfl, fun h _ => absurd hSL h⟩
    by_cases h1 : j + 1 ≤ ruleHeight F.meanMatrix S
    · have hex : ∃ C, DepthTail.IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
        by_contra hcon
        exact hSL ((hL S).2 ⟨h1, by omega, fun C hC hS => hcon ⟨C, hC, hS⟩⟩)
      obtain ⟨C, hC, hSC⟩ := hex
      have htop : ∀ c ∈ C, j + 1 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 1 :=
        fun c hc => ⟨h1.trans (ruleHeight_le_of_reachable hMnn (hC.1.connected c hc S hSC)), by
          have := ruleHeight_le_of_reachable hMnn (hC.1.connected S hSC c hc)
          omega⟩
      obtain ⟨κ, hκ, ht⟩ := hcrit C hC htop S hSC
      exact ⟨κ, hκ.le, fun _ _ => ⟨ht, iff_of_true hκ h1⟩⟩
    · exact ⟨0, le_rfl, fun _ _ => ⟨hlow S (by omega), iff_of_false (lt_irrefl _) h1⟩⟩
  choose lam hlam0 hlam using hoff
  -- the block on `L` and the solution of `κ = M κ` on `L`
  have hρ : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1 :=
    DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad fun C hC c hc hcL =>
      ((hL c).1 hcL).2.2 C hC hc
  obtain ⟨κ, hκ0, hκoff, hκL⟩ :=
    Matrix.exists_nonneg_eq_mulVec_on_of_blockOn_lt_one hMnn hρ fun S _ => hlam0 S
  have hreach2 : ∀ R S, ruleHeight F.meanMatrix R ≤ j + 1 → F.meanMatrix.Reachable R S →
      ruleHeight F.meanMatrix S ≤ j + 1 := fun R S h hRS =>
    (ruleHeight_le_of_reachable hMnn hRS).trans h
  have hlin : ∀ R ∈ L, Tendsto (fun n => (1 - F.evalReal^[n] 0 R) / s n) atTop (𝓝 (κ R)) :=
    fun R hR =>
      tendsto_one_sub_iterate_div_of_blockOn hF hρ hs0 hsl hsr hκL (fun R' hR' S hS hM0 => by
      rw [hκoff S hS]
      exact (hlam S hS (hreach2 R' S ((hL R').1 hR').2.1 (Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hMnn R' S) (Ne.symm hM0))))).1) hR
  -- positivity on `L`
  have hpos : ∀ R ∈ L, 0 < κ R := by
    intro R hR
    obtain ⟨h1, h2, -⟩ := (hL R).1 hR
    obtain ⟨C, hC, c, hc, hRc, h'⟩ := (add_one_le_ruleHeight_iff hMnn).1 h1
    have hc1 : j + 1 ≤ ruleHeight F.meanMatrix c :=
      (add_one_le_ruleHeight_iff hMnn).2 ⟨C, hC, c, hc, hC.1.connected c hc c hc, h'⟩
    have hgood : ∀ X, (X = R ∨ F.meanMatrix.Reachable R X) → F.meanMatrix.Reachable X c →
        X ∈ L ∨ 0 < κ X := by
      intro X hX hXc
      by_cases hXL : X ∈ L
      · exact Or.inl hXL
      · right
        have hX2 : ruleHeight F.meanMatrix X ≤ j + 1 := by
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

open scoped Classical in
/-- **The critical classes of critical height one** with a branching production: the depth tail of
each of their rules has a positive limit at the scale `(n + 1) ^ (-1)`. Here the system is
probabilistic of spectral radius at most one. -/
theorem exists_tendsto_div_of_ruleHeight_eq_one (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {C : Set V}
    (hC : DepthTail.IsCriticalClass F.meanMatrix C)
    (hbr : ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    (htop : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) {c : V} (hc : c ∈ C) :
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun n => (1 - F.evalReal^[n] 0 c) / Real.decayScale 1 n) atTop (𝓝 κ) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨u, v, hCC⟩ := IsCriticalClass.exists_isBranchingPerronPair F hC hbr
  obtain ⟨K, r, hK, hr0, hr1, hgeo⟩ := exists_one_sub_iterate_le_geometric hF hrad
  obtain ⟨hirr, hum, hvm, huv, hB⟩ := hCC.restrictSystem
  have h := DepthTail.tendsto_class_of_below F C hF hirr (fun R => hCC.left_pos R R.2)
    (fun R => hCC.right_pos R R.2) hum hvm huv
      (DepthTail.exists_two_le_restrict F _ hCC.exists_two_le)
    hK hr0 hr1 (fun n R S hS hM => hgeo n S (by
      have := ruleHeight_lt_of_exit hMnn hC R.2 hS
        (Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hMnn _ _) (Ne.symm hM)))
      have := htop R R.2
      omega))
  rw [DepthTail.dot_hessianOne_restrict F _ hCC.left_eq_zero hCC.right_eq_zero] at h
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F.evalReal^[n] 0 c)) atTop
      (𝓝 ((u ⬝ᵥ F.hessianOne v / 2)⁻¹ * v c)) := tendsto_pi_nhds.1 h ⟨c, hc⟩
  have h2 := h1.add (DepthTail.tendsto_zero_of_mul_tendsto h1)
  rw [add_zero] at h2
  refine ⟨(u ⬝ᵥ F.hessianOne v / 2)⁻¹ * v c, mul_pos (inv_pos.2 hB) (hCC.right_pos c hc),
    h2.congr fun n => ?_⟩
  rw [Real.decayScale, Real.rpow_neg_one, div_inv_eq_mul]
  ring

open scoped Classical in
/-- **The critical classes of critical height `j + 2`** with a branching production: given the
limits at critical height `j + 1`, the depth tail of each of their rules has a positive limit at the
scale `(n + 1) ^ (-(1/2)^(j + 1))`. Here the system is probabilistic. -/
theorem exists_tendsto_div_of_ruleHeight_succ (hF : F.IsProbabilistic) {j : ℕ}
    (hprev : HasTailLimitsAt F j) {C : Set V}
    (hC : DepthTail.IsCriticalClass F.meanMatrix C)
    (hbr : ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    (htop : ∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) {c : V}
    (hc : c ∈ C) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun n => (1 - F.evalReal^[n] 0 c) /
      Real.decayScale ((1 / 2 : ℝ) ^ (j + 1)) n) atTop (𝓝 κ) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨u, v, hCC⟩ := IsCriticalClass.exists_isBranchingPerronPair F hC hbr
  have hB := hCC.restrictSystem.2.2.2.2
  have hbelow : ∀ S, ∃ l : ℝ, 0 ≤ l ∧ (S ∈ C → l = 0) ∧
      (S ∉ C → ruleHeight F.meanMatrix S ≤ j + 1 →
        Tendsto (fun n => (1 - F.evalReal^[n] 0 S) / Real.decayScale ((1 / 2 : ℝ) ^ j) n) atTop
          (𝓝 l) ∧
          (0 < l ↔ j + 1 ≤ ruleHeight F.meanMatrix S)) := by
    intro S
    by_cases hS : S ∈ C
    · exact ⟨0, le_rfl, fun _ => rfl, fun h => absurd hS h⟩
    by_cases h2 : j + 2 ≤ ruleHeight F.meanMatrix S
    · exact ⟨0, le_rfl, fun h => absurd h hS, fun _ h => by omega⟩
    · obtain ⟨l, hl0, hl, hliff⟩ := hprev S (by omega)
      exact ⟨l, hl0, fun h => absurd h hS, fun _ _ => ⟨hl, hliff⟩⟩
  choose κ hκ0 hκC hκ using hbelow
  have hout : ∀ R ∈ C, ∀ S, S ∉ C → F.meanMatrix R S ≠ 0 → ruleHeight F.meanMatrix S ≤ j + 1 :=
    fun R hR S hS hM0 => by
      have := ruleHeight_lt_of_exit hMnn hC hR hS (Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hMnn R S) (Ne.symm hM0)))
      have := (htop R hR).2
      omega
  have he : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
  have hα1 : ((1 : ℝ) / 2) ^ (j + 1) < 1 := by
    rw [he]
    have : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨a, ha, b, hb, hab, hbd⟩ := exists_exit_edge_ruleHeight hMnn hC hc (htop c hc).1
  have hb2 : ruleHeight F.meanMatrix b ≤ j + 1 := by
    have := ruleHeight_lt_of_exit hMnn hC ha hb (Matrix.reachable_of_apply_pos hab)
    have := (htop a ha).2
    omega
  have hκb : 0 < κ b := ((hκ b hb hb2).2).2 hbd
  have hunn : ∀ R, 0 ≤ u R := fun R => by
    by_cases h : R ∈ C
    · exact (hCC.left_pos R h).le
    · rw [hCC.left_eq_zero R h]
  have hφ : 0 < u ⬝ᵥ (F.meanMatrix *ᵥ κ) :=
    Finset.sum_pos' (fun R _ => mul_nonneg (hunn R) (Finset.sum_nonneg fun S _ =>
      mul_nonneg (hMnn R S) (hκ0 S)))
      ⟨a, Finset.mem_univ a, mul_pos (hCC.left_pos a ha) (Finset.sum_pos' (fun S _ =>
        mul_nonneg (hMnn a S) (hκ0 S)) ⟨b, Finset.mem_univ b, mul_pos hab hκb⟩)⟩
  have hstep := hCC.tendsto_one_sub_iterate_div hF (s := Real.decayScale ((1 / 2 : ℝ) ^ (j + 1)))
    (fun n => Real.decayScale_pos _ n)
    (Real.decayScale_antitone (pow_pos one_half_pos _).le)
      (Real.tendsto_decayScale_zero (pow_pos one_half_pos _)) (κ := κ) hκC hκ0
    (fun R hR S hS hM0 => by
      simp only [he, Real.decayScale_half_sq]
      exact (hκ S hS (hout R hR S hS hM0)).1)
    (Real.tendsto_decayScale_sub_succ_div_sq (pow_pos one_half_pos _) hα1) hφ hc
  exact ⟨_, mul_pos (Real.sqrt_pos.2 (div_pos hφ hB)) (hCC.right_pos c hc), hstep⟩

open scoped Classical in
/-- The limits exist at every critical height, when the spectral radius is at most one and every
critical class has a branching production. Here the system is probabilistic. -/
theorem hasTailLimitsAt (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) : ∀ j, HasTailLimitsAt F j := by
  have hy0 : ∀ n S, 0 ≤ 1 - F.evalReal^[n] 0 S := fun n S =>
    sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  intro j
  induction j with
  | zero =>
    obtain ⟨K, r, hK, hr0, hr1, hgeo⟩ := exists_one_sub_iterate_le_geometric hF hrad
    exact exists_tendsto_div_of_ruleHeight_le hF hrad (j := 0)
      (s := Real.decayScale ((1 / 2 : ℝ) ^ 0))
      (fun n => Real.decayScale_pos _ n) (Real.tendsto_decayScale_zero (pow_pos one_half_pos 0))
        (Real.tendsto_decayScale_succ_div _)
      (fun S hS => Real.tendsto_div_decayScale_of_le_geometric (fun n => hy0 n S) hr0 hr1
        (by norm_num) (fun n => hgeo n S hS))
      (fun C hC htop c hc => by
        rw [pow_zero]
        exact exists_tendsto_div_of_ruleHeight_eq_one hF hrad hC (hBR C hC)
          (fun c hc => (htop c hc).2) hc)
  | succ j ih =>
    exact exists_tendsto_div_of_ruleHeight_le hF hrad (j := j + 1)
      (s := Real.decayScale ((1 / 2 : ℝ) ^ (j + 1)))
      (fun n => Real.decayScale_pos _ n) (Real.tendsto_decayScale_zero (pow_pos one_half_pos _))
        (Real.tendsto_decayScale_succ_div _)
      (fun S hS => by
        obtain ⟨l, -, hl, -⟩ := ih S hS
        have h1 := hl.mul (Real.tendsto_decayScale_zero (α := (1 / 2 : ℝ) ^ j - (1 / 2) ^ (j + 1))
          (by rw [pow_succ]; have := pow_pos (one_half_pos (α := ℝ)) j; linarith))
        rw [mul_zero] at h1
        refine h1.congr fun n => ?_
        rw [← Real.decayScale_div_decayScale]
        have h3 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ j) n).ne'
        have h4 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ (j + 1)) n).ne'
        field_simp)
      (fun C hC htop c hc => exists_tendsto_div_of_ruleHeight_succ hF ih hC (hBR C hC) htop hc)

open scoped Classical in
/-- Every depth tail tends to zero, so derivations finish, when the spectral radius is at most one
and every critical class has a branching production. Here the system is probabilistic. -/
theorem tendsto_one_sub_iterate_zero (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) (R : V) :
    Tendsto (fun n => 1 - F.evalReal^[n] 0 R) atTop (𝓝 0) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  have hnd : ruleHeight F.meanMatrix R ≤ Fintype.card V + 1 :=
      ((ruleHeight_le_card hMnn le_rfl).trans (Finset.card_le_univ _)).trans
    (Nat.le_succ _)
  obtain ⟨κ, -, hκ, -⟩ := hasTailLimitsAt hF hrad hBR (Fintype.card V) R hnd
  have h1 := hκ.mul (Real.tendsto_decayScale_zero (pow_pos one_half_pos (Fintype.card V)))
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  have := (Real.decayScale_pos ((1 / 2 : ℝ) ^ Fintype.card V) n).ne'
  field_simp

open scoped Classical in
/-- **The depth tail at every rule of a system of spectral radius at most one**, probabilistic,
with a branching production in every critical class. Let `d` be the critical height of the rule
`R`. If `d = 0` the depth tail `1 - 𝔉^n(0)_R` is geometrically small; if `d = k + 1` then `n ^ (2 ^
(-k)) (1 - 𝔉^n(0)_R)` has a positive limit. Classes of any size and period; `R` in a critical class
or not. -/
theorem depthTail_of_ruleHeight (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) (R : V) :
    (ruleHeight F.meanMatrix R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧
      ∀ n, 1 - F.evalReal^[n] 0 R ≤ K * r ^ n) ∧
    (∀ k, ruleHeight F.meanMatrix R = k + 1 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (1 - F.evalReal^[n] 0 R)) atTop
        (𝓝 c)) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  refine ⟨fun h0 => ?_, fun k hk => ?_⟩
  · obtain ⟨K, r, hK, hr0, hr1, hgeo⟩ := exists_one_sub_iterate_le_geometric hF hrad
    refine ⟨K, r, hK, hr0, hr1, fun n => hgeo n R h0.le⟩
  · have h1 : k + 1 ≤ ruleHeight F.meanMatrix R := hk.ge
    have h2 : ruleHeight F.meanMatrix R ≤ k + 1 := hk.le
    obtain ⟨κ, -, hκ, hiff⟩ := hasTailLimitsAt hF hrad hBR k R h2
    refine ⟨κ, hiff.2 h1, ?_⟩
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ ((1 / 2 : ℝ) ^ k)) atTop
        (𝓝 1) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
        (p := (1 / 2 : ℝ) ^ k) (Or.inr (pow_pos one_half_pos k).le)
      rwa [Real.one_rpow] at this
    have h4 := h3.mul hκ
    rw [one_mul] at h4
    refine h4.congr fun n => ?_
    rw [Real.decayScale, Real.div_rpow (Nat.cast_nonneg n) (by positivity),
      Real.rpow_neg (by positivity)]
    have := (Real.rpow_pos_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
      ((1 / 2 : ℝ) ^ k)).ne'
    field_simp

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **The depth tail at the rules of a grammar whose derivations finish.** `Q` is a proper law on
the skeleton `G` and the derivations from every rule have total mass one. At a rule `R` of critical
height `d` for the mean matrix: if `d = 0` the mass of the derivations from `R` of height greater
than `n` is geometrically small; if `d = k + 1`, `n ^ (2 ^ (-k))` times that mass has a positive
limit. -/
theorem depthMass_of_ruleHeight {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hmass : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) (R : V) :
    (ruleHeight (G.meanMatrix Q) R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ n,
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal ≤ K * r ^ n) ∧
    (∀ k, ruleHeight (G.meanMatrix Q) R = k + 1 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop (𝓝 c)) := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have hls := (Skeleton.forall_mass_rowsLaw_eq_one_iff hQ).1 hmass
  have hnf : ∀ C : Finset V, ¬ (G.offspringSystem Q hQ.1).IsFinalComponent C := by
    intro C hCf
    obtain ⟨x, hx⟩ := hCf.1
    have hxC : x ∈ C := by
      have := Matrix.self_mem_sccClass (G.offspringSystem Q hQ.1).meanMatrix x
      rw [← hx] at this
      exact Finset.mem_coe.1 this
    have h0 := (G.offspringSystem Q hQ.1).leastSolution_eq_zero_of_isFinalComponent hCf hxC
    rw [hls] at h0
    exact one_ne_zero h0
  have hrad := ((G.offspringSystem Q hQ.1).leastSolution_eq_one_iff hF hnf).1 hls
  have hs : ∀ (R : V) (n : ℕ), (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := fun R n =>
    Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hmass n R
  simp only [hs]
  exact depthTail_of_ruleHeight hF hrad (fun C hC => exists_two_le_of_leastSolution_eq_one hls hC) R

end PricedGrammars.Skeleton
