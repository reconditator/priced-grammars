/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.IteratesNearOrbit
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.PolynomialSystem.ChordBounds
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.Classical.PolynomialSystem.YaglomCore
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses
import PricedGrammars.DerivationLaw.DepthTail.NearOrbitStep

/-!
# The limits of a near-orbit at every critical height

A near-orbit of the complement map that has limits at the scale `1 / (n + 1)` at the rules of
critical height at most one is shown to have limits at every critical height, at the scales
`(n + 1) ^ (-(2 ^ (-j)))`, computed by a square root on each critical class and a mean-matrix
equation at the other rules. The diagonal of the exponential start is a near-orbit.

## Main definitions

* `IsNearOrbitLimit` — the limits of a sequence at one critical height.
* `expStartDiagonal` — the sequence `1 - 𝔉^(n+1)(exp(-t w / (n + 1)))`.

## Main results

* `exists_isNearOrbitLimit` — limits at every critical height from those at critical height one.
* `isNearOrbit_expStartDiagonal` — the diagonal of the exponential start is a near-orbit.
* `exists_expStartDiagonal_limits` — the limits of the exponential start at every critical height,
  given those at critical height one.

## Modeling decisions

* The index `j` belongs to critical height `j + 1`; limits at greater critical heights are set to
  zero.

## Scope

* Finite probabilistic systems of radius at most one with branching critical classes. The limits at
  critical height one are a hypothesis.

## Tags

critical branching, exponential start, near-orbit, critical height
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- The limits of a sequence at critical height `j + 1`: `x n S / (n + 1) ^ (-(2 ^ (-j))) → K S`
at the rules of critical height at most `j + 1`, with `K ≥ 0` and `K S = 0` at the rules of
greater height. -/
def IsNearOrbitLimit (F : MonotonePolySystem V) (x : ℕ → V → ℝ) (j : ℕ) (K : V → ℝ) : Prop :=
  (∀ S, 0 ≤ K S) ∧ (∀ S, j + 2 ≤ ruleHeight F.meanMatrix S → K S = 0) ∧
    ∀ S, ruleHeight F.meanMatrix S ≤ j + 1 →
      Tendsto (fun n => x n S / Real.decayScale ((1 / 2 : ℝ) ^ j) n) atTop (𝓝 (K S))

open scoped Classical in
/-- **A critical class of height `j + 2`, for a near-orbit**: above the limits `K` of the height
below, the class has the limit `√(⟨u, M K⟩ / B) v` at the next scale. Here the system is
probabilistic, the class is a critical class with a branching production and Perron pair `u`, `v`,
and `B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`. -/
theorem tendsto_nearOrbit_of_criticalClass (hF : F.IsProbabilistic) {x : ℕ → V → ℝ} {r : ℕ → ℝ}
    (hx : IsNearOrbit F x r)
    {j : ℕ} {K : V → ℝ} (hK : IsNearOrbitLimit F x j K)
    {C : Set V} (hC : DepthTail.IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (hCC : IsBranchingPerronPair F C u v)
    (htop : ∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) {c : V}
    (hc : c ∈ C) :
    Tendsto (fun n => x n c / Real.decayScale ((1 / 2 : ℝ) ^ (j + 1)) n) atTop
      (𝓝 (Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K) / (u ⬝ᵥ F.hessianOne v / 2)) * v c)) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  have he : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
  have hα1 : ((1 : ℝ) / 2) ^ (j + 1) < 1 := by
    rw [he]
    have : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  exact IsBranchingPerronPair.tendsto_nearOrbit_div hCC hF
    (s := Real.decayScale ((1 / 2 : ℝ) ^ (j + 1))) (fun n => Real.decayScale_pos _ n)
    (Real.decayScale_antitone (pow_pos one_half_pos _).le)
      (Real.tendsto_decayScale_zero (pow_pos one_half_pos _))
    (Real.tendsto_decayScale_sub_succ_div_sq (pow_pos one_half_pos _) hα1)
      (Real.tendsto_sum_decayScale_atTop hα1.le) hx.nonneg hx.le_one
    hx.defect_nonneg hx.defect_le_one (hx.defect _ (pow_pos one_half_pos _) hα1)
    (fun n R _ => hx.le n R) (fun n R _ => hx.ge n R) (fun R _ => hx.tendsto R) hK.1
    (fun S hS => hK.2.1 S (htop S hS).1)
    (fun R hR S hS hM0 => by
      simp only [he, Real.decayScale_half_sq]
      refine hK.2.2 S ?_
      have := ruleHeight_lt_of_exit hMnn hC hR hS (Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hMnn R S) (Ne.symm hM0)))
      have := (htop R hR).2
      omega) hc

open scoped Classical in
/-- **One critical height up, for a near-orbit.** From the limits `K` at index `j` to limits `K'` at
index `j + 1`: zero at critical height at most `j + 1`; `√(⟨u, M K⟩ / B) v` on the critical classes
of height `j + 2`; a solution of `K' = M K'` at the rules of critical height at most `j + 2` in no
critical class. Here the system is probabilistic of spectral radius at most one with a branching
production in every critical class, `u`, `v` are the Perron vectors of the class and `B` is its
constant. -/
theorem exists_isNearOrbitLimit_succ (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {x : ℕ → V → ℝ} {r : ℕ → ℝ} (hx : IsNearOrbit F x r) {j : ℕ} {K : V → ℝ}
    (hK : IsNearOrbitLimit F x j K) :
    ∃ K' : V → ℝ, IsNearOrbitLimit F x (j + 1) K' ∧
      (∀ S, ruleHeight F.meanMatrix S ≤ j + 1 → K' S = 0) ∧
      (∀ C u v, DepthTail.IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
        (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
          K' c = Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K) / (u ⬝ᵥ F.hessianOne v / 2)) * v c) ∧
      (∀ R, ruleHeight F.meanMatrix R ≤ j + 2 →
        (∀ C, DepthTail.IsCriticalClass F.meanMatrix C → R ∉ C) →
          (F.meanMatrix *ᵥ K') R = K' R) := by
  classical
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨s, hsd⟩ : ∃ s : ℕ → ℝ, s = Real.decayScale ((1 / 2 : ℝ) ^ (j + 1)) := ⟨_, rfl⟩
  have hs0 : ∀ n, 0 < s n := fun n => by rw [hsd]; exact Real.decayScale_pos _ n
  have hsl : Tendsto s atTop (𝓝 0) := by
    rw [hsd]; exact Real.tendsto_decayScale_zero (pow_pos one_half_pos _)
  have hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1) := by
    rw [hsd]; exact Real.tendsto_decayScale_succ_div _
  -- the lower critical heights are invisible at the new scale
  have hlow : ∀ S, ruleHeight F.meanMatrix S ≤ j + 1 →
      Tendsto (fun n => x n S / s n) atTop (𝓝 0) := by
    intro S hS
    have h1 :=
      (hK.2.2 S hS).mul (Real.tendsto_decayScale_zero (α := (1 / 2 : ℝ) ^ j - (1 / 2) ^ (j + 1))
      (by rw [pow_succ]; have := pow_pos (one_half_pos (α := ℝ)) j; linarith))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [hsd, ← Real.decayScale_div_decayScale]
    have h3 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ j) n).ne'
    have h4 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ (j + 1)) n).ne'
    field_simp
  have hcrit : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ u v,
      IsBranchingPerronPair F C u v → ∀ c ∈ C, Tendsto (fun n => x n c / s n) atTop
        (𝓝 (Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K) / (u ⬝ᵥ F.hessianOne v / 2)) * v c)) :=
    fun C hC htop u v hCC c hc => by
      rw [hsd]; exact tendsto_nearOrbit_of_criticalClass hF hx hK hC hCC htop hc
  -- the rules of the top critical height outside the critical classes
  obtain ⟨L, hL⟩ : ∃ L : Set V, ∀ S, S ∈ L ↔ (j + 2 ≤ ruleHeight F.meanMatrix S ∧
      ruleHeight F.meanMatrix S ≤ j + 2 ∧ ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → S ∉ C) :=
    ⟨{S | j + 2 ≤ ruleHeight F.meanMatrix S ∧ ruleHeight F.meanMatrix S ≤ j + 2 ∧
      ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → S ∉ C}, fun _ => Iff.rfl⟩
  have hoff : ∀ S, ∃ l : ℝ, 0 ≤ l ∧ (j + 3 ≤ ruleHeight F.meanMatrix S → l = 0) ∧
      (ruleHeight F.meanMatrix S ≤ j + 1 → l = 0) ∧
      (S ∉ L → ruleHeight F.meanMatrix S ≤ j + 2 →
        Tendsto (fun n => x n S / s n) atTop (𝓝 l)) := by
    intro S
    by_cases h3 : j + 3 ≤ ruleHeight F.meanMatrix S
    · exact ⟨0, le_rfl, fun _ => rfl, fun _ => rfl, fun _ h => by omega⟩
    by_cases h2 : j + 2 ≤ ruleHeight F.meanMatrix S
    · by_cases hSL : S ∈ L
      · exact ⟨0, le_rfl, fun _ => rfl, fun _ => rfl, fun h _ => absurd hSL h⟩
      · have hex : ∃ C, DepthTail.IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
          by_contra hcon
          exact hSL ((hL S).2 ⟨h2, by omega, fun C hC hS => hcon ⟨C, hC, hS⟩⟩)
        obtain ⟨C, hC, hSC⟩ := hex
        have htop : ∀ c ∈ C, j + 2 ≤
            ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2 :=
          fun c hc => ⟨h2.trans (ruleHeight_le_of_reachable hMnn (hC.1.connected c hc S hSC)), by
            have := ruleHeight_le_of_reachable hMnn (hC.1.connected S hSC c hc)
            omega⟩
        obtain ⟨u, v, hCC⟩ := IsCriticalClass.exists_isBranchingPerronPair F hC (hBR C hC)
        exact ⟨_, mul_nonneg (Real.sqrt_nonneg _) (hCC.right_pos S hSC).le, fun h => absurd h h3,
          fun h => by omega, fun _ _ => hcrit C hC htop u v hCC S hSC⟩
    · exact ⟨0, le_rfl, fun _ => rfl, fun _ => rfl, fun _ _ => hlow S (by omega)⟩
  choose lam hlam0 hlam3 hlam2 hlam using hoff
  -- the block on `L` and the solution of `K' = M K'` on `L`
  have hρ : Nonempty V →
      spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1 := fun hne =>
    DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad fun C hC c hc hcL =>
      ((hL c).1 hcL).2.2 C hC hc
  have hρ' : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix L).map Complex.ofReal) < 1 := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [spectrum.SpectralRadius.of_subsingleton]; exact zero_lt_one
    · exact hρ hV
  obtain ⟨K', hK'0, hK'd, hK'L⟩ :=
    Matrix.exists_nonneg_eq_mulVec_on_of_blockOn_lt_one hMnn hρ' fun S _ => hlam0 S
  have hreach : ∀ R S, ruleHeight F.meanMatrix R ≤ j + 2 → F.meanMatrix.Reachable R S →
      ruleHeight F.meanMatrix S ≤ j + 2 := fun R S h hRS =>
    (ruleHeight_le_of_reachable hMnn hRS).trans h
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 := (hx.defect (1 / 2) (by norm_num) (by norm_num)).mul
      (Real.tendsto_decayScale_zero (α := 1 / 2) (by norm_num))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [div_mul_cancel₀ _ (Real.decayScale_pos _ n).ne']
  have hlin : ∀ R ∈ L, Tendsto (fun n => x n R / s n) atTop (𝓝 (K' R)) :=
    fun R hR => tendsto_nearOrbit_div_of_blockOn hF (hρ ⟨R⟩) hs0 hsl hsr hx.nonneg hx.le_one
      hx.defect_nonneg hr
      (fun n R _ => hx.le n R) (fun n R _ => hx.ge n R) hK'L (fun R' hR' S hS hM0 => by
        rw [hK'd S hS]
        exact hlam S hS (hreach R' S ((hL R').1 hR').2.1 (Matrix.reachable_of_apply_pos
          (lt_of_le_of_ne (hMnn R' S) (Ne.symm hM0))))) hR
  refine ⟨K', ⟨hK'0, fun S h3 => ?_, fun S h3 => ?_⟩, fun S h2 => ?_,
    fun C u v hC hCC htop c hc => ?_, fun R h3 hnc => ?_⟩
  · have hSL : S ∉ L := fun h => by
      have := ((hL S).1 h).2.1
      omega
    rw [hK'd S hSL]; exact hlam3 S h3
  · rw [← hsd]
    by_cases hSL : S ∈ L
    · exact hlin S hSL
    · rw [hK'd S hSL]; exact hlam S hSL h3
  · have hSL : S ∉ L := fun h => by
      have := ((hL S).1 h).1
      omega
    rw [hK'd S hSL]; exact hlam2 S h2
  · have hcL : c ∉ L := fun h => ((hL c).1 h).2.2 C hC hc
    rw [hK'd c hcL]
    exact tendsto_nhds_unique (hlam c hcL (htop c hc).2) (hcrit C hC htop u v hCC c hc)
  · by_cases hRL : R ∈ L
    · exact hK'L R hRL
    · have h2 : ruleHeight F.meanMatrix R ≤ j + 1 := by
        by_contra h
        exact hRL ((hL R).2 ⟨by omega, h3, hnc⟩)
      have hK'R : K' R = 0 := by rw [hK'd R hRL]; exact hlam2 R h2
      rw [hK'R]
      refine Finset.sum_eq_zero fun S _ => ?_
      change F.meanMatrix R S * K' S = 0
      by_cases hM0 : F.meanMatrix R S = 0
      · rw [hM0, zero_mul]
      · have hS2 : ruleHeight F.meanMatrix S ≤ j + 1 := (ruleHeight_le_of_reachable hMnn
          (Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hMnn R S) (Ne.symm hM0)))).trans h2
        have hSL : S ∉ L := fun h => by
          have := ((hL S).1 h).1
          omega
        rw [hK'd S hSL, hlam2 S hS2, mul_zero]

open scoped Classical in
/-- **Every critical height, for a near-orbit.** A near-orbit with limits `K₀` at critical height
one has limits `K j` at every index: on a critical class of height `j + 2` the limit `K (j + 1)` is
`√(⟨u, M K j⟩ / B) v`; at the rules of height at most `j + 2` in no critical class it solves
`K = M K`; at height at most `j + 1` it is zero. Here the system is probabilistic of spectral radius
at most one with a branching production in every critical class, `u`, `v` are the Perron vectors of
the class and `B` is its constant. -/
theorem exists_isNearOrbitLimit (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {x : ℕ → V → ℝ} {r : ℕ → ℝ} (hx : IsNearOrbit F x r) {K₀ : V → ℝ}
    (hK₀ : IsNearOrbitLimit F x 0 K₀) :
    ∃ K : ℕ → V → ℝ, K 0 = K₀ ∧ (∀ j, IsNearOrbitLimit F x j (K j)) ∧
      (∀ j S, ruleHeight F.meanMatrix S ≤ j + 1 → K (j + 1) S = 0) ∧
      (∀ j C u v, DepthTail.IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
        (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
          K (j + 1) c =
            Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K j) / (u ⬝ᵥ F.hessianOne v / 2)) * v c) ∧
      (∀ j R, ruleHeight F.meanMatrix R ≤ j + 2 →
        (∀ C, DepthTail.IsCriticalClass F.meanMatrix C → R ∉ C) →
          (F.meanMatrix *ᵥ K (j + 1)) R = K (j + 1) R) := by
  classical
  have hstep : ∀ j (K : {K : V → ℝ // IsNearOrbitLimit F x j K}),
      ∃ K' : {K' : V → ℝ // IsNearOrbitLimit F x (j + 1) K'},
        (∀ S, ruleHeight F.meanMatrix S ≤ j + 1 → K'.1 S = 0) ∧
        (∀ C u v, DepthTail.IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
          (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) →
              ∀ c ∈ C,
            K'.1 c =
              Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K.1) / (u ⬝ᵥ F.hessianOne v / 2)) * v c) ∧
        (∀ R, ruleHeight F.meanMatrix R ≤ j + 2 →
          (∀ C, DepthTail.IsCriticalClass F.meanMatrix C → R ∉ C) →
            (F.meanMatrix *ᵥ K'.1) R = K'.1 R) := by
    intro j K
    obtain ⟨K', h1, h2, h3, h4⟩ := exists_isNearOrbitLimit_succ hF hrad hBR hx K.2
    exact ⟨⟨K', h1⟩, h2, h3, h4⟩
  choose next hn1 hn2 hn3 using hstep
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : (j : ℕ) → {K : V → ℝ // IsNearOrbitLimit F x j K},
      (seq 0).1 = K₀ ∧ ∀ j, seq (j + 1) = next j (seq j) :=
    ⟨fun j => Nat.rec (motive := fun j => {K : V → ℝ // IsNearOrbitLimit F x j K}) ⟨K₀, hK₀⟩
      (fun j K => next j K) j, rfl, fun j => rfl⟩
  refine ⟨fun j => (seq j).1, hseq0, fun j => (seq j).2, fun j S hS => ?_,
    fun j C u v hC hCC htop c hc => ?_, fun j R h3 hnc => ?_⟩
  · change (seq (j + 1)).1 S = 0
    rw [hseqS]; exact hn1 j (seq j) S hS
  · change (seq (j + 1)).1 c = _
    rw [hseqS]; exact hn2 j (seq j) C u v hC hCC htop c hc
  · change (F.meanMatrix *ᵥ (seq (j + 1)).1) R = (seq (j + 1)).1 R
    rw [hseqS]; exact hn3 j (seq j) R h3 hnc

/-- The shifted diagonal of the exponential start: `1 - 𝔉^(n+1)(exp(-t w / (n + 1)))`. -/
noncomputable def expStartDiagonal (F : MonotonePolySystem V) (t : ℝ) (w : V → ℝ) (n : ℕ) (S : V) :
    ℝ :=
  1 - F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1)) S

omit [Fintype V] [DecidableEq V] in
/-- The exponential start `exp(-t w / n)` grows with `n`. Here `t ≥ 0`, `w ≥ 0` and `n ≥ 1`. -/
theorem expStart_le_expStart_succ {t : ℝ} (ht : 0 ≤ t) {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (n : ℕ)
    (S : V) :
    DepthTail.expStart t w (n + 1) S ≤ DepthTail.expStart t w (n + 1 + 1) S := by
  change Real.exp (-(t * w S) / ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-(t * w S) / ((n + 1 + 1 : ℕ) : ℝ))
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ t * w S := mul_nonneg ht (hw S)
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left h0 h1 h2

omit [Fintype V] [DecidableEq V] in
/-- The start at `n + 2` lies below the chord from one to the start at `n + 1`, at `1 - 1 / (n +
2)`. -/
theorem expStart_succ_le (t : ℝ) (w : V → ℝ) (n : ℕ) (S : V) :
    DepthTail.expStart t w (n + 1 + 1) S ≤
      1 - (1 - 1 / ((n : ℝ) + 2)) * (1 - DepthTail.expStart t w (n + 1) S) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hθ0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hθ1 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := sub_le_self _ (by positivity)
  have h := Real.exp_neg_mul_le_one_sub (a := t * w S / ((n : ℝ) + 1)) hθ0 hθ1
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have e1 : DepthTail.expStart t w (n + 1 + 1) S =
      Real.exp (-((1 - 1 / ((n : ℝ) + 2)) * (t * w S / ((n : ℝ) + 1)))) := by
    change Real.exp (-(t * w S) / ((n + 1 + 1 : ℕ) : ℝ)) = _
    congr 1
    push_cast
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  have e2 : DepthTail.expStart t w (n + 1) S = Real.exp (-(t * w S / ((n : ℝ) + 1))) := by
    change Real.exp (-(t * w S) / ((n + 1 : ℕ) : ℝ)) = _
    congr 1
    push_cast
    ring
  rw [e1, e2]
  exact h

open scoped Classical in
/-- **The diagonal of the exponential start is a near-orbit of the complement map**, with the defect
`1 / (n + 2)`, for `w ≥ 0` and `t ≥ 0`. Here the system is probabilistic of spectral radius at most
one with a branching production in every critical class. -/
theorem isNearOrbit_expStartDiagonal (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) :
    IsNearOrbit F (expStartDiagonal F t w) (fun n => 1 / ((n : ℝ) + 2)) := by
  have hs0 : ∀ (n : ℕ) S, 0 ≤ DepthTail.expStart t w n S := fun n S =>
    (DepthTail.expStart_mem ht hw n).1 S
  have hs1 : ∀ (n : ℕ) S, DepthTail.expStart t w n S ≤ 1 := fun n S =>
    (DepthTail.expStart_mem ht hw n).2 S
  have hit : ∀ n m : ℕ, (∀ S, 0 ≤ F.evalReal^[m] (DepthTail.expStart t w n) S) ∧
      ∀ S, F.evalReal^[m] (DepthTail.expStart t w n) S ≤ 1 := fun n m =>
    iterate_mem_Icc hF (hs0 n) (hs1 n) m
  have hd0 : ∀ n S, 0 ≤ expStartDiagonal F t w n S := fun n S =>
    sub_nonneg.2 ((hit (n + 1) (n + 1)).2 S)
  have hd1 : ∀ n S, expStartDiagonal F t w n S ≤ 1 := fun n S =>
    sub_le_self _ ((hit (n + 1) (n + 1)).1 S)
  have hsucc : ∀ (n : ℕ) R, expStartDiagonal F t w (n + 1) R =
      1 - F.evalReal (F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1 + 1))) R := fun n R => by
    change 1 - F.evalReal^[n + 1 + 1] (DepthTail.expStart t w (n + 1 + 1)) R = _
    rw [Function.iterate_succ_apply' F.evalReal (n + 1)]
  refine ⟨hd0, hd1, fun n => by positivity, fun n => ?_, fun α hα0 hα1 => ?_, fun n R => ?_,
    fun n R => ?_, fun R => ?_⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_one (by positivity)]; linarith
  · refine squeeze_zero (fun n => div_nonneg (by positivity) (Real.decayScale_pos α n).le)
      (fun n => ?_)
      (Real.tendsto_decayScale_zero (sub_pos.2 hα1))
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← Real.decayScale_div_decayScale]
    refine div_le_div_of_nonneg_right ?_ (Real.decayScale_pos α n).le
    rw [Real.decayScale, Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rw [hsucc]
    have h1 := F.evalReal_le_evalReal (y := fun S => 1 - expStartDiagonal F t w n S)
      (y' := F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1 + 1)))
      (fun S => sub_nonneg.2 (hd1 n S)) (fun S => by
        change 1 - (1 - F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1)) S) ≤ _
        have := MonotonePolySystem.iterate_evalReal_le_iterate_evalReal (F := F) (hs0 (n + 1))
          (expStart_le_expStart_succ ht hw n) (n + 1) S
        linarith) R
    linarith
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hθ0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hθ1 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := sub_le_self _ (by positivity)
    have h3 := F.evalReal_le_evalReal
      (y := F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1 + 1)))
      (y' := fun S => 1 - (1 - 1 / ((n : ℝ) + 2)) * expStartDiagonal F t w n S)
      (hit (n + 1 + 1) (n + 1)).1 (fun S => by
        have h1 := MonotonePolySystem.iterate_evalReal_le_iterate_evalReal (F := F)
          (hs0 (n + 1 + 1)) (expStart_succ_le t w n) (n + 1) S
        have h2 := iterate_segment_le hF hθ0 hθ1 (hs0 (n + 1)) (hs1 (n + 1)) (n + 1) S
        change _ ≤ 1 - (1 - 1 / ((n : ℝ) + 2)) *
          (1 - F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1)) S)
        linarith) R
    have h4 := mul_one_sub_evalReal_le hF hθ0 hθ1 (y := expStartDiagonal F t w n) (hd0 n) (hd1 n) R
    rw [hsucc]
    linarith
  · refine squeeze_zero (fun n => hd0 n R) (fun n => ?_)
      ((tendsto_one_sub_iterate_zero hF hrad hBR R).comp (tendsto_add_atTop_nat 1))
    have := MonotonePolySystem.iterate_evalReal_le_iterate_evalReal (F := F) (x := 0)
      (fun S => le_rfl) (hs0 (n + 1)) (n + 1) R
    change 1 - F.evalReal^[n + 1] (DepthTail.expStart t w (n + 1)) R ≤
      1 - F.evalReal^[n + 1] 0 R
    linarith

open scoped Classical in
/-- **The exponential start at every critical height, given height one.** Let `F` be probabilistic
of radius at most one with branching critical classes, `w ≥ 0`, `t ≥ 0`. Let `K₀ ≥ 0` vanish at the
rules of critical height at least two. If `n (1 - 𝔉^n(exp(-t w / n))_S) → K₀ S` at the rules of
critical height at most one, then for every `j` the limit `K j` of
`(n + 1) ^ (2 ^ (-j)) (1 - 𝔉^n(exp(-t w / n))_S)` exists at the rules of critical height at most
`j + 1`: on a critical class of height `j + 2` with Perron vectors `u`, `v` and constant `B`,
`K (j + 1) = √(⟨u, M K j⟩ / B) v`; at the rules of height at most `j + 2` in no critical class,
`K (j + 1) = M K (j + 1)`; at height at most `j + 1`, `K (j + 1) = 0`. -/
theorem exists_expStartDiagonal_limits (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {K₀ : V → ℝ}
    (hK₀0 : ∀ S, 0 ≤ K₀ S) (hK₀d : ∀ S, 2 ≤ ruleHeight F.meanMatrix S → K₀ S = 0)
    (hK₀ : ∀ S, ruleHeight F.meanMatrix S ≤ 1 → Tendsto (fun n : ℕ => (n : ℝ) *
      (1 - F.evalReal^[n] (DepthTail.expStart t w n) S)) atTop (𝓝 (K₀ S))) :
    ∃ K : ℕ → V → ℝ, K 0 = K₀ ∧ (∀ j S, 0 ≤ K j S) ∧
      (∀ j S, j + 2 ≤ ruleHeight F.meanMatrix S → K j S = 0) ∧
      (∀ j S, ruleHeight F.meanMatrix S ≤ j + 1 → K (j + 1) S = 0) ∧
      (∀ j S, ruleHeight F.meanMatrix S ≤ j + 1 → Tendsto (fun n : ℕ =>
        (1 - F.evalReal^[n] (DepthTail.expStart t w n) S) / Real.decayScale ((1 / 2 : ℝ) ^ j) n)
          atTop
          (𝓝 (K j S))) ∧
      (∀ j C u v, DepthTail.IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
        (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
          K (j + 1) c =
            Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K j) / (u ⬝ᵥ F.hessianOne v / 2)) * v c) ∧
      (∀ j R, ruleHeight F.meanMatrix R ≤ j + 2 →
        (∀ C, DepthTail.IsCriticalClass F.meanMatrix C → R ∉ C) →
          (F.meanMatrix *ᵥ K (j + 1)) R = K (j + 1) R) := by
  have hx := isNearOrbit_expStartDiagonal hF hrad hBR hw ht
  have hlev0 : IsNearOrbitLimit F (expStartDiagonal F t w) 0 K₀ := ⟨hK₀0, hK₀d, fun S hS => by
    refine ((hK₀ S hS).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.decayScale_half_pow_zero, div_inv_eq_mul, expStartDiagonal]
    push_cast
    ring⟩
  obtain ⟨K, hK0, hlev, hz, hcl, hharm⟩ := exists_isNearOrbitLimit hF hrad hBR hx hlev0
  exact ⟨K, hK0, fun j => (hlev j).1, fun j => (hlev j).2.1, hz, fun j S hS =>
    Real.tendsto_div_decayScale_of_succ
      (X := fun m => 1 - F.evalReal^[m] (DepthTail.expStart t w m) S)
      ((hlev j).2.2 S hS), hcl, hharm⟩

end PricedGrammars.DepthTail
