/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.IteratesNearOrbit
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimit
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses
import PricedGrammars.DerivationLaw.DepthTail.NearOrbitLimits

/-!
# The family of tail vectors and the comparison of transform limits with it

The tail vectors at all critical heights of a probabilistic system obey a recursion: a square
root at the critical classes and the mean matrix at the other rules. This module proves that such
a family exists, compares two families computed by the recursion, and compares a transform limit
with the family: on a critical class the two differ by a square root of a ratio of inflows, and
the transform limit is small uniformly when `t` is small.

## Main results

* `PricedGrammars.DepthTail.IsTailVectorFamily` — the tail vectors at all critical heights with
  the recursion that computes them.
* `PricedGrammars.DepthTail.exists_isTailVectorFamily` — the family exists.
* `PricedGrammars.DepthTail.IsTransformLimit.le_iterate_sqrt` — comparison of a transform limit
  with the family at every index.
* `PricedGrammars.DepthTail.IsTransformLimit.eq_sqrt_ratio_mul_tailVector` — on a critical class.
* `PricedGrammars.DepthTail.IsTransformLimit.exists_forall_le_mul_tailVector` — the transform
  limit vanishes as `t → 0`, uniformly over the rules.

## Modeling decisions

* The index `j` of the family stands for critical height `j + 1`.
* The transform limit is that of the exponential start `exp(-t w / n)` (`IsTransformLimit`).

## Scope

* Finite probabilistic systems of spectral radius at most one with a branching production in
  every critical class; `w ≥ 0`, and some critical class for the bounds as `t → 0`.
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- **Comparison off the critical classes.** `N` is a set of rules that meets no critical class,
in a system of spectral radius at most one. A vector `d` with `d ≤ M d` on `N` that is
nonpositive off `N` is nonpositive. -/
theorem nonpos_of_le_mulVec_off_critical
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {d : V → ℝ}
    (hd : ∀ R ∈ N, d R ≤ (F.meanMatrix *ᵥ d) R) (hout : ∀ S, S ∉ N → d S ≤ 0) (R : V) :
    d R ≤ 0 := by
  classical
  have hMnn := F.meanMatrix_nonneg
  have hne : Nonempty V := ⟨R⟩
  have hρ := DepthTail.spectralRadius_blockOn_notReach_lt_one hMnn hrad hN
  obtain ⟨h, q, hh, hq0, hq1, hDh⟩ :=
    DepthTail.exists_contraction (Matrix.blockOn_nonneg hMnn N) hρ
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => d i / h i)
    ⟨R, Finset.mem_univ R⟩
  by_contra hcon
  have hR : 0 < d R := not_le.1 hcon
  have hm : 0 < d i₀ / h i₀ := lt_of_lt_of_le (div_pos hR (hh R)) (hmax R (Finset.mem_univ R))
  have hi₀ : 0 < d i₀ := by
    by_contra h0
    exact absurd hm (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (hh i₀).le))
  have hi₀N : i₀ ∈ N := by
    by_contra hnot
    exact absurd (hout i₀ hnot) (not_le.2 hi₀)
  have hle : ∀ S, d S ≤ d i₀ / h i₀ * h S := fun S => by
    have := hmax S (Finset.mem_univ S)
    rwa [div_le_iff₀ (hh S)] at this
  have h1 : (F.meanMatrix *ᵥ d) i₀ ≤
      d i₀ / h i₀ * (Matrix.blockOn F.meanMatrix N *ᵥ h) i₀ := by
    change ∑ S, F.meanMatrix i₀ S * d S ≤
      d i₀ / h i₀ * ∑ S, Matrix.blockOn F.meanMatrix N i₀ S * h S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S ∈ N
    · rw [Matrix.blockOn_of_mem hi₀N hS]
      calc F.meanMatrix i₀ S * d S ≤ F.meanMatrix i₀ S * (d i₀ / h i₀ * h S) :=
            mul_le_mul_of_nonneg_left (hle S) (hMnn i₀ S)
        _ = d i₀ / h i₀ * (F.meanMatrix i₀ S * h S) := by ring
    · rw [Matrix.blockOn_of_notMem_right hS, zero_mul, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hMnn i₀ S) (hout S hS)
  have h2 := hd i₀ hi₀N
  have h4 : d i₀ / h i₀ * (Matrix.blockOn F.meanMatrix N *ᵥ h) i₀ ≤
      d i₀ / h i₀ * (q * h i₀) := mul_le_mul_of_nonneg_left (hDh i₀) hm.le
  have h5 : d i₀ / h i₀ * (q * h i₀) = q * d i₀ := by
    rw [mul_comm q (h i₀), ← mul_assoc, div_mul_cancel₀ _ (hh i₀).ne', mul_comm]
  have h6 := mul_pos (sub_pos.2 hq1) hi₀
  nlinarith

open scoped Classical in
/-- The shifted depth tail is a near-orbit of the complement map with no defect. Here the system is
probabilistic, of spectral radius at most one, with a production with two references into the class
on every critical class. -/
theorem isNearOrbit_shiftedTail (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    IsNearOrbit F (shiftedTail F) (fun _ => 0) := by
  have hit : ∀ m : ℕ, (∀ S, 0 ≤ F.evalReal^[m] 0 S) ∧ ∀ S, F.evalReal^[m] 0 S ≤ 1 := fun m =>
    iterate_mem_Icc hF (x := 0) (fun _ => le_rfl) (fun _ => zero_le_one) m
  have hsucc : ∀ (n : ℕ) R, shiftedTail F (n + 1) R =
      1 - F.evalReal (fun S => 1 - shiftedTail F n S) R := fun n R => by
    have e : (fun S => 1 - shiftedTail F n S) = F.evalReal^[n + 1] 0 := funext fun S => by
      change 1 - (1 - F.evalReal^[n + 1] 0 S) = _
      ring
    rw [e]
    change 1 - F.evalReal^[n + 1 + 1] 0 R = _
    rw [Function.iterate_succ_apply' F.evalReal (n + 1)]
  refine ⟨fun n S => sub_nonneg.2 ((hit (n + 1)).2 S),
    fun n S => sub_le_self _ ((hit (n + 1)).1 S), fun n => le_rfl, fun n => zero_le_one,
    fun α _ _ => (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (zero_div _).symm,
    fun n R => (hsucc n R).le, fun n R => ?_,
    fun R => (tendsto_one_sub_iterate_zero hF hrad hBR R).comp (tendsto_add_atTop_nat 1)⟩
  show (1 - (0 : ℝ)) * (1 - F.evalReal (fun S => 1 - shiftedTail F n S) R) ≤ shiftedTail F (n + 1) R
  rw [sub_zero, one_mul]
  exact (hsucc n R).ge

/-- **The family of tail vectors**: `T j` is the tail vector at critical height `j + 1`; `T (j + 1)`
vanishes at critical height at most `j + 1`, is `√(⟨u, M T j⟩ / B) v` on a critical class of
critical height `j + 2` with a branching production and Perron vectors `u`, `v`, where `M` is the
mean matrix and `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩` the constant of the class, and `T (j + 1) = M T (j + 1)` at
the rules of critical height at most `j + 2` in no critical class.
-/
structure IsTailVectorFamily (F : MonotonePolySystem V) (T : ℕ → V → ℝ) : Prop where
  /-- `T j` is the tail vector at critical height `j + 1`. -/
  isTailVector : ∀ j, IsTailVector F j (T j)
  /-- `T (j + 1)` vanishes at the rules of critical height at most `j + 1`. -/
  zero_below : ∀ j S, ruleHeight F.meanMatrix S ≤ j + 1 → T (j + 1) S = 0
  /-- The square root on a critical class of critical height `j + 2`. -/
  crit : ∀ j C u v, IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
    (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
      T (j + 1) c = Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ T j) / (u ⬝ᵥ F.hessianOne v / 2)) * v c
  /-- The mean matrix fixes `T (j + 1)` at the rules of critical height at most `j + 2` in no
  critical class. -/
  harmonic : ∀ j R, ruleHeight F.meanMatrix R ≤ j + 2 →
    (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ T (j + 1)) R = T (j + 1) R

/-- The tail vector at critical height `k + 1` vanishes at the rules of critical height at least
`k + 2`. -/
theorem IsTailVector.eq_zero_of_lt_ruleHeight {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ) {S : V}
    (hS : k + 2 ≤ ruleHeight F.meanMatrix S) : κ S = 0 :=
  le_antisymm (not_lt.1 fun h => by
    have := ((hκ.pos_iff S).1 h).2
    omega) (hκ.nonneg S)

/-- The tail vector at critical height `k + 1` is unique. -/
theorem IsTailVector.unique {k : ℕ} {κ κ' : V → ℝ} (hκ : IsTailVector F k κ)
    (hκ' : IsTailVector F k κ') : κ = κ' := by
  funext S
  by_cases hS : k + 2 ≤ ruleHeight F.meanMatrix S
  · rw [hκ.eq_zero_of_lt_ruleHeight hS, hκ'.eq_zero_of_lt_ruleHeight hS]
  · exact tendsto_nhds_unique (hκ.tendsto S (by omega)) (hκ'.tendsto S (by omega))

open scoped Classical in
/-- **The family of tail vectors exists.** Here the system is probabilistic, of spectral radius at
most one, with a production with two references into the class on every critical class. -/
theorem exists_isTailVectorFamily (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) : ∃ T, IsTailVectorFamily F T := by
  have hx := isNearOrbit_shiftedTail hF hrad hBR
  obtain ⟨κ₀, hκ₀⟩ := exists_isTailVector hF hrad hBR 0
  have hshift : ∀ (j : ℕ) (κ : V → ℝ), IsTailVector F j κ →
    IsNearOrbitLimit F (shiftedTail F) j κ :=
    fun j κ hκ => ⟨hκ.nonneg, fun S hS => hκ.eq_zero_of_lt_ruleHeight hS, fun S hS => by
      have h1 := ((hκ.tendsto S hS).comp (tendsto_add_atTop_nat 1)).mul
        (Real.tendsto_decayScale_succ_div ((1 / 2 : ℝ) ^ j))
      rw [mul_one] at h1
      refine h1.congr fun n => ?_
      change (1 - F.evalReal^[n + 1] 0 S) / Real.decayScale ((1 / 2 : ℝ) ^ j) (n + 1) *
        (Real.decayScale ((1 / 2 : ℝ) ^ j) (n + 1) / Real.decayScale ((1 / 2 : ℝ) ^ j) n) =
          (1 - F.evalReal^[n + 1] 0 S) / Real.decayScale ((1 / 2 : ℝ) ^ j) n
      have h1 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ j) (n + 1)).ne'
      have h2 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ j) n).ne'
      field_simp⟩
  obtain ⟨T, -, hlev, hzb, hcl, hharm⟩ := exists_isNearOrbitLimit hF hrad hBR hx (hshift 0 κ₀ hκ₀)
  refine ⟨T, fun j => ?_, hzb, hcl, hharm⟩
  obtain ⟨κ, hκ⟩ := exists_isTailVector hF hrad hBR j
  have e : T j = κ := by
    funext S
    by_cases hS : j + 2 ≤ ruleHeight F.meanMatrix S
    · rw [(hlev j).2.1 S hS, hκ.eq_zero_of_lt_ruleHeight hS]
    · exact tendsto_nhds_unique ((hlev j).2.2 S (by omega)) ((hshift j κ hκ).2.2 S (by omega))
  rw [e]; exact hκ

open scoped Classical in
/-- **One step of the comparison of two vectors computed by the recursion**: if `a ≤ ε a'` and
`b' ≥ 0`, then `b ≤ √ε b'`, where `b`, `b'` are computed from `a`, `a'` by the square root on the
critical classes of critical height `j + 2`, at every Perron pair of such a class, are fixed by the
mean matrix at the other rules of critical height at most `j + 2`, and `b` vanishes at critical
height at most `j + 1` and at least `j + 3`. Here `ε ≥ 0`, the system has spectral radius at most
one and every critical class has a production with two references into the class. -/
theorem le_sqrt_mul_of_ruleHeight_succ
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {j : ℕ} {a a' b b' : V → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∀ S, a S ≤ ε * a' S)
    (hbz : ∀ S, ruleHeight F.meanMatrix S ≤ j + 1 → b S = 0)
    (hbA : ∀ S, j + 3 ≤ ruleHeight F.meanMatrix S → b S = 0)
    (hb'0 : ∀ S, 0 ≤ b' S)
    (hbc : ∀ C u v, IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
      (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
        b c = Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ a) / (u ⬝ᵥ F.hessianOne v / 2)) * v c)
    (hb'c : ∀ C u v, IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
      (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
        b' c = Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ a') / (u ⬝ᵥ F.hessianOne v / 2)) * v c)
    (hbh : ∀ R, ruleHeight F.meanMatrix R ≤ j + 2 →
      (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ b) R = b R)
    (hb'h : ∀ R, ruleHeight F.meanMatrix R ≤ j + 2 →
      (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ b') R = b' R) (S : V) :
    b S ≤ Real.sqrt ε * b' S := by
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨N, hNdef⟩ : ∃ N : Set V, N = {R | ruleHeight F.meanMatrix R ≤ j + 2 ∧
      ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C} := ⟨_, rfl⟩
  have hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N := fun C hC c hc hcN => by
    rw [hNdef] at hcN; exact hcN.2 C hC hc
  have hs := Real.sqrt_nonneg ε
  have hd : ∀ R ∈ N, (b - Real.sqrt ε • b') R ≤
      (F.meanMatrix *ᵥ (b - Real.sqrt ε • b')) R := by
    intro R hR
    rw [hNdef] at hR
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have e1 := hbh R hR.1 hR.2
    have e2 := hb'h R hR.1 hR.2
    rw [e1, e2]
  have hout : ∀ S, S ∉ N → (b - Real.sqrt ε • b') S ≤ 0 := by
    intro S hS
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hzero : b S = 0 → b S - Real.sqrt ε * b' S ≤ 0 := fun h0 => by
      rw [h0]; linarith [mul_nonneg hs (hb'0 S)]
    by_cases hS3 : j + 3 ≤ ruleHeight F.meanMatrix S
    · exact hzero (hbA S hS3)
    by_cases hS2 : j + 2 ≤ ruleHeight F.meanMatrix S
    swap
    · exact hzero (hbz S (by omega))
    have hex : ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
      by_contra hcon
      exact hS (by rw [hNdef]; exact ⟨by omega, fun C hC hSC => hcon ⟨C, hC, hSC⟩⟩)
    obtain ⟨C, hC, hSC⟩ := hex
    obtain ⟨u, v, hCC⟩ := IsCriticalClass.exists_isBranchingPerronPair F hC (hBR C hC)
    have hdeep : ∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2 :=
      fun c hc => ⟨hS2.trans (ruleHeight_le_of_reachable hMnn (hC.1.connected c hc S hSC)), by
        have := ruleHeight_le_of_reachable hMnn (hC.1.connected S hSC c hc)
        omega⟩
    rw [hbc C u v hC hCC hdeep S hSC, hb'c C u v hC hCC hdeep S hSC]
    have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := hCC.restrictSystem.2.2.2.2
    have hu0 : ∀ R, 0 ≤ u R := fun R => by
      by_cases hR : R ∈ C
      · exact (hCC.left_pos R hR).le
      · exact (hCC.left_eq_zero R hR).ge
    have hA : u ⬝ᵥ (F.meanMatrix *ᵥ a) ≤ ε * (u ⬝ᵥ (F.meanMatrix *ᵥ a')) := by
      change ∑ R, u R * ∑ T, F.meanMatrix R T * a T ≤
        ε * ∑ R, u R * ∑ T, F.meanMatrix R T * a' T
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun R _ => ?_
      have hin : ∑ T, F.meanMatrix R T * a T ≤ ε * ∑ T, F.meanMatrix R T * a' T := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun T _ => ?_
        calc F.meanMatrix R T * a T ≤ F.meanMatrix R T * (ε * a' T) :=
              mul_le_mul_of_nonneg_left (hle T) (hMnn R T)
          _ = ε * (F.meanMatrix R T * a' T) := by ring
      calc u R * ∑ T, F.meanMatrix R T * a T
          ≤ u R * (ε * ∑ T, F.meanMatrix R T * a' T) :=
            mul_le_mul_of_nonneg_left hin (hu0 R)
        _ = ε * (u R * ∑ T, F.meanMatrix R T * a' T) := by ring
    have hsq : Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ a) / (u ⬝ᵥ F.hessianOne v / 2)) ≤
        Real.sqrt ε * Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ a') / (u ⬝ᵥ F.hessianOne v / 2)) := by
      rw [← Real.sqrt_mul hε]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hA hB.le
    have hv : 0 ≤ v S := (hCC.right_pos S hSC).le
    have h7 := mul_le_mul_of_nonneg_right hsq hv
    linarith
  have hfin := nonpos_of_le_mulVec_off_critical hrad hN hd hout S
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hfin
  linarith

open scoped Classical in
/-- **Comparison of a transform limit with the family of tail vectors**: if `K 0 ≤ ε T 0`, then
`K j ≤ ε^(1/2^j) T j` at every `j`, `ε^(1/2^j)` written as the `j`-fold square root. Here `K` is the
transform limit of `exp(-t w / n)`, `T` a family of tail vectors, `ε ≥ 0`, and the system has
spectral radius at most one, with a production with two references into the class on every critical
class. -/
theorem IsTransformLimit.le_iterate_sqrt
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {t : ℝ} {w : V → ℝ} {K T : ℕ → V → ℝ} (hK : IsTransformLimit F t w K)
      (hT : IsTailVectorFamily F T)
    {ε : ℝ} (hε : 0 ≤ ε) (h0 : ∀ S, K 0 S ≤ ε * T 0 S) :
    ∀ j S, K j S ≤ Real.sqrt^[j] ε * T j S := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro S
    rw [Function.iterate_succ_apply']
    have hεj : 0 ≤ Real.sqrt^[j] ε := by
      cases j with
      | zero => exact hε
      | succ i => rw [Function.iterate_succ_apply']; exact Real.sqrt_nonneg _
    exact le_sqrt_mul_of_ruleHeight_succ hrad hBR hεj ih (hK.zero_below j) (hK.zero_above (j + 1))
      (fun S => (hT.isTailVector (j + 1)).nonneg S) (hK.crit j) (hT.crit j) (hK.harmonic j)
      (hT.harmonic j) S

open scoped Classical in
/-- **On a critical class the transform limit is the tail vector times a square root**: on a
critical class of critical height `j + 2`, `K (j + 1) = √(⟨u, M K j⟩ / ⟨u, M T j⟩) T (j + 1)`. Here
`K` is the transform limit of `exp(-t w / n)`, `T` a family of tail vectors and `u`, `v` the Perron
pair of the class, which has a production with two references into it. -/
theorem IsTransformLimit.eq_sqrt_ratio_mul_tailVector {t : ℝ} {w : V → ℝ} {K T : ℕ → V → ℝ}
    (hK : IsTransformLimit F t w K)
    (hT : IsTailVectorFamily F T) {j : ℕ} {C : Set V} {u v : V → ℝ}
    (hC : IsCriticalClass F.meanMatrix C) (hCC : IsBranchingPerronPair F C u v)
    (hdeep : ∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) {c : V}
    (hc : c ∈ C) :
    K (j + 1) c = Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K j) / (u ⬝ᵥ (F.meanMatrix *ᵥ T j))) *
      T (j + 1) c := by
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := hCC.restrictSystem.2.2.2.2
  have hTpos : 0 < T (j + 1) c := ((hT.isTailVector (j + 1)).pos_iff c).2 (hdeep c hc)
  have hTc := hT.crit j C u v hC hCC hdeep c hc
  have hA' : 0 < u ⬝ᵥ (F.meanMatrix *ᵥ T j) := by
    by_contra hcon
    have h0 : u ⬝ᵥ (F.meanMatrix *ᵥ T j) / (u ⬝ᵥ F.hessianOne v / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hB.le
    rw [hTc, Real.sqrt_eq_zero_of_nonpos h0, zero_mul] at hTpos
    exact lt_irrefl _ hTpos
  have hA : 0 ≤ u ⬝ᵥ (F.meanMatrix *ᵥ K j) := by
    refine Finset.sum_nonneg fun R _ => mul_nonneg ?_
      (Finset.sum_nonneg fun S _ => mul_nonneg (F.meanMatrix_nonneg R S) (hK.nonneg j S))
    by_cases hR : R ∈ C
    · exact (hCC.left_pos R hR).le
    · exact (hCC.left_eq_zero R hR).ge
  rw [hK.crit j C u v hC hCC hdeep c hc, hTc, ← mul_assoc,
    ← Real.sqrt_mul (div_nonneg hA hA'.le)]
  congr 2
  field_simp

open scoped Classical in
/-- **The transform limit at critical height one is of order `t`**: there is `Λ ≥ 0` with
`K 0 ≤ t Λ κ₀` for all `t ≥ 0`, `κ₀` the tail vector at critical height one. Here `K` is the
transform limit of `exp(-t w / n)`, `w ≥ 0`, and the system is probabilistic, of spectral radius at
most one, with a production with two references into the class on every critical class and at least
one critical class. -/
theorem exists_forall_transformLimit_zero_le (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t, 0 ≤ t → ∀ K, IsTransformLimit F t w K → ∀ κ₀, IsTailVector F 0 κ₀ →
      ∀ S, K 0 S ≤ t * Λ * κ₀ S := by
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  obtain ⟨C₁, hC₁, hC₁L⟩ := IsCriticalClass.exists_forall_ruleHeight_le_one F hC₀
  have hRC := reducibleCritical_heightOneSystem F hF hrad hBR hC₁ hC₁L
  obtain ⟨u, v, κ, vt, ut, huv, hκ, -, hvt, hut⟩ := exists_perron_depthTail_entrance_vectors hRC
  have hmem : ∀ C ∈ criticalClasses (heightOneSystem F),
      IsCriticalClass (heightOneSystem F).meanMatrix C :=
    fun C hC => by simpa [criticalClasses] using hC
  have hlam : ∀ C ∈ criticalClasses (heightOneSystem F),
      0 ≤ classMixMean (heightOneSystem F) u v ut w C :=
    fun C hC => classMixMean_nonneg hRC huv hut hw (hmem C hC)
  have hB : ∀ C ∈ criticalClasses (heightOneSystem F),
      0 < classConstant (heightOneSystem F) (u C) (v C) :=
    fun C hC => classConstant_pos hRC (hmem C hC) (huv C (hmem C hC))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∑ C ∈ criticalClasses (heightOneSystem F),
      classMixMean (heightOneSystem F) u v ut w C := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact Finset.sum_nonneg hlam
  have hΛle : ∀ C ∈ criticalClasses (heightOneSystem F),
      classMixMean (heightOneSystem F) u v ut w C ≤ Λ := fun C hC => by
    rw [hΛ]; exact Finset.single_le_sum hlam hC
  refine ⟨Λ, hΛ0, ?_⟩
  intro t ht K hK κ₀ hκ₀ S
  by_cases hS : 2 ≤ ruleHeight F.meanMatrix S
  · rw [hK.zero_above 0 S hS]
    exact mul_nonneg (mul_nonneg ht hΛ0) (hκ₀.nonneg S)
  have hκS : κ S = κ₀ S := by
    have h1 := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible hRC huv hκ) S
    have h2 := (hκ₀.tendsto S (by omega)).sub (tendsto_one_sub_iterate_zero hF hrad hBR S)
    rw [sub_zero] at h2
    refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
    change (n : ℝ) * (1 - (heightOneSystem F).evalReal^[n] 0 S) = _
    rw [iterate_evalReal_stopOutside F hL 0 n S (show ruleHeight F.meanMatrix S ≤ 1 by omega),
        Real.decayScale_half_pow_zero, div_inv_eq_mul]
    ring
  rw [hK.bottom u v κ vt ut huv hκ hvt hut S (by omega), ← hκS,
    IsDepthTailVector.eq_sum_entranceRight hRC hκ hvt]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  have hl := hlam C hC
  have hvt0 : 0 ≤ vt C S := (hvt C (hmem C hC)).1 S
  have hBi : 0 ≤ (classConstant (heightOneSystem F) (u C) (v C))⁻¹ := (inv_pos.2 (hB C hC)).le
  have hfrac : t * classMixMean (heightOneSystem F) u v ut w C /
      (1 + t * classMixMean (heightOneSystem F) u v ut w C) ≤ t * Λ := by
    have h1 : 0 ≤ t * classMixMean (heightOneSystem F) u v ut w C := mul_nonneg ht hl
    exact (div_le_self h1 (by linarith)).trans (mul_le_mul_of_nonneg_left (hΛle C hC) ht)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hBi) hvt0).trans
    (le_of_eq ?_)
  ring

open scoped Classical in
/-- **The transform limit vanishes as `t → 0`, uniformly**: for every `j` and every `η > 0` there is
`δ > 0` such that for `0 ≤ t < δ` the transform limit of `exp(-t w / n)` satisfies `K j ≤ η κ`, `κ`
the tail vector at critical height `j + 1`. Here `w ≥ 0`, and the system is probabilistic, of
spectral radius at most one, with a production with two references into the class on every critical
class and at least one critical class. -/
theorem IsTransformLimit.exists_forall_le_mul_tailVector (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → ∀ K, IsTransformLimit F t w K → ∀ κ, IsTailVector F j κ →
      ∀ S, K j S ≤ η * κ S := by
  obtain ⟨Λ, hΛ0, hbot⟩ := exists_forall_transformLimit_zero_le hF hrad hBR hC₀ hw
  obtain ⟨T, hT⟩ := exists_isTailVectorFamily hF hrad hBR
  have hcont : Tendsto (fun ε : ℝ => Real.sqrt^[j] ε) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.iterate j).tendsto 0
    rwa [Function.iterate_fixed Real.sqrt_zero j] at h
  obtain ⟨δ', hδ', hsmall⟩ := Metric.tendsto_nhds_nhds.1 hcont η hη
  refine ⟨δ' / (Λ + 1), div_pos hδ' (by linarith), ?_⟩
  intro t ht htδ K hK κ hκ S
  have hε : 0 ≤ t * Λ := mul_nonneg ht hΛ0
  have hεlt : t * Λ < δ' := by
    have h1 : t * (Λ + 1) < δ' := (lt_div_iff₀ (by linarith)).1 htδ
    nlinarith
  have hκT : κ = T j := hκ.unique (hT.isTailVector j)
  have h1 := hK.le_iterate_sqrt hrad hBR hT hε
    (fun S => hbot t ht K hK (T 0) (hT.isTailVector 0) S) j S
  have h2 : Real.sqrt^[j] (t * Λ) < η := by
    have h3 := hsmall (x := t * Λ) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hε]; exact hεlt)
    rw [Real.dist_eq, sub_zero] at h3
    exact lt_of_le_of_lt (le_abs_self _) h3
  rw [hκT]
  exact h1.trans (mul_le_mul_of_nonneg_right h2.le ((hT.isTailVector j).nonneg S))

end PricedGrammars.DepthTail
