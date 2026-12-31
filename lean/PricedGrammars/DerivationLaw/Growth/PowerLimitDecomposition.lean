/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.PowerLimits
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalClassPowerResidues
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.Growth.GrowthOneDirection

/-!
# The limit of the powers over the classes of greatest height

For a nonnegative matrix of radius at most one with aperiodic critical classes, the limit of the
powers at the scale `n ^ j`, on the rows of critical height at most `j + 1`, is a sum of rank-one
terms, one for each critical class of height `j + 1`.

## Main results

* `exists_powerLimit_eq_sum`: the limit matrix over the critical classes of height `j + 1`.
* `exists_powerLimit_eq_sum_support`: the same with the support of the row coefficients.

## Modeling decisions

* Each critical class has a positive power, and the power limits are taken along all `n`.

## Scope

* Periodic classes are not treated here.

## Tags

nonnegative matrix, powers, critical class, decomposition
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `A ≥ 0` whose powers have limits along the residues mod `H`: on the rows of critical
height at most `j`, the limit of the powers at the scale `n ^ j` vanishes. -/
private theorem powerLimit_apply_eq_zero_of_ruleHeight_le {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hOL : HasPowerLimitsMod A H) {j : ℕ} {T : V}
    (hT : ruleHeight A T ≤ j) (r : ℕ) (S : V) : powerLimit A H j r T S = 0 := by
  have hnn : ∀ S, 0 ≤ powerLimit A H j r T S := fun S => powerLimit_nonneg hA hOL j r T S
  have hs : ∑ S, powerLimit A H j r T S = 0 :=
    le_antisymm (not_lt.1 fun h => by
      have := (sum_powerLimit_pos_iff hA hOL j r (hT.trans j.le_succ)).1 h
      omega)
      (Finset.sum_nonneg fun S _ => hnn S)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hnn S).1 hs S (Finset.mem_univ S)

/-- For `A ≥ 0` with power limits along all `n`: on the rows of critical height at most `j + 1`,
the limit of the powers at the scale `n ^ j` is fixed by `A`. -/
private theorem sum_mul_powerLimit_one_of_ruleHeight_le {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hOL : HasPowerLimitsMod A 1) {j : ℕ} {T : V}
    (hT : ruleHeight A T ≤ j + 1) (S : V) :
    ∑ T', A T T' * powerLimit A 1 j 0 T' S = powerLimit A 1 j 0 T S := by
  have e1 : powerLimit A 1 j (0 + 1) = powerLimit A 1 j 0 := by
    rw [powerLimit_mod hA hOL j (0 + 1), Nat.mod_one]
  have h := sum_mul_powerLimit hA hOL one_pos j 0 hT S
  rwa [e1] at h

/-- **The rows of the limit of the powers on a critical class.** `A ≥ 0` with power limits along
all `n`, `C` a critical class whose rules have critical height at most `j + 1`, `c ∈ C`, and `x`,
`u` such that the entry `(c, b)` of the powers of the block of `C` tends to `x * u b` for every
`b`. Then the row of the limit at `c` is `x` times `∑ b, u b` times the row of `b`. -/
theorem powerLimit_eq_mul_of_mem_class {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hOL : HasPowerLimitsMod A 1) {C : Set V} (hC : DepthTail.IsCriticalClass A C) {j : ℕ}
    (htop : ∀ c ∈ C, ruleHeight A c ≤ j + 1) {u : V → ℝ} {x : ℝ} {c : V} (hc : c ∈ C)
    (hpow : ∀ b, Tendsto (fun k => (A.blockOn C ^ k) c b) atTop (𝓝 (x * u b))) (S : V) :
    powerLimit A 1 j 0 c S = x * ∑ b, u b * powerLimit A 1 j 0 b S := by
  classical
  obtain ⟨ā, hā_in, hā_out⟩ : ∃ ā : V → ℝ, (∀ T ∈ C, ā T = powerLimit A 1 j 0 T S) ∧
      ∀ T, T ∉ C → ā T = 0 :=
    ⟨fun T => if T ∈ C then powerLimit A 1 j 0 T S else 0, fun T hT => if_pos hT,
      fun T hT => if_neg hT⟩
  have hfix : A.blockOn C *ᵥ ā = ā := by
    funext T
    by_cases hT : T ∈ C
    · have h1 : (A.blockOn C *ᵥ ā) T = ∑ T', A T T' * powerLimit A 1 j 0 T' S := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun T' _ => ?_
        by_cases hT' : T' ∈ C
        · rw [Matrix.blockOn_of_mem hT hT', hā_in T' hT']
        · rw [Matrix.blockOn_of_notMem_right hT', zero_mul]
          by_cases hpos : A T T' = 0
          · rw [hpos, zero_mul]
          · have hpos' : 0 < A T T' := lt_of_le_of_ne (hA T T') (Ne.symm hpos)
            have hnd : ruleHeight A T' ≤ j := by
              by_contra hd
              have h1 := htop T hT
              have h2 : (j + 1) + 1 ≤ ruleHeight A T :=
                (add_one_le_ruleHeight_iff hA (k := j + 1)).2
                ⟨C, hC, T, hT, hC.1.connected T hT T hT,
                  Or.inr ⟨T', hT', Matrix.reachable_of_apply_pos hpos', by omega⟩⟩
              omega
            rw [powerLimit_apply_eq_zero_of_ruleHeight_le hA hOL hnd 0 S, mul_zero]
      rw [h1, sum_mul_powerLimit_one_of_ruleHeight_le hA hOL (htop T hT) S, hā_in T hT]
    · have h1 : (A.blockOn C *ᵥ ā) T = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun T' _ => by
          rw [Matrix.blockOn_of_notMem_left hT, zero_mul]
      rw [h1, hā_out T hT]
  have hlim : Tendsto (fun k => ((A.blockOn C ^ k) *ᵥ ā) c) atTop (𝓝 (∑ b, x * u b * ā b)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun b _ => (hpow b).mul_const (ā b)
  have h3 : ā c = ∑ b, x * u b * ā b :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k => by
      rw [Matrix.pow_mulVec_eq_of_mulVec_eq (r := 1) (fun i => by rw [hfix, one_mul]) k c, one_pow,
        one_mul]) hlim
  -- the limit of the block powers vanishes at the columns outside the class
  have hout : ∀ b, b ∉ C → x * u b = 0 := fun b hb =>
    tendsto_nhds_unique ((hpow b).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.congr fun k => by
        rw [Function.comp_apply, pow_succ, Matrix.mul_apply]
        exact (Finset.sum_eq_zero fun y _ => by
          rw [Matrix.blockOn_of_notMem_right hb, mul_zero]).symm)
  rw [← hā_in c hc, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ C
  · rw [hā_in b hb, mul_assoc]
  · rw [hout b hb, zero_mul, ← mul_assoc, hout b hb, zero_mul]

/-- **The limit matrix over the classes of height `j + 1`.** On the rows of critical height at most
`j + 1`, `lim (A ^ n) T S / n ^ j = ∑ C, γ C T * w C S` over the critical classes `C` of height
`j + 1`, with `w C` nonnegative and nonzero, and `γ C` nonnegative, fixed by `A` on those rows, and
zero at rows outside `C` that do not reach `C`. Here `A` is nonnegative of spectral radius at most
one, its critical classes are aperiodic and `1` is a period of its powers (`HasPowerLimitsMod`). -/
theorem exists_powerLimit_eq_sum {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hOL : HasPowerLimitsMod A 1)
    (hprim : ∀ C, DepthTail.IsCriticalClass A C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (A ^ k) a b) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (γ w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass A C ∧
        ∀ c ∈ C, j + 1 ≤ ruleHeight A c ∧ ruleHeight A c ≤ j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 → 0 ≤ γ C T) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 → ∑ T', A T T' * γ C T' = γ C T) ∧
      (∀ C ∈ tops, ∀ T, T ∉ C → (∀ c ∈ C, ¬ A.Reachable T c) → γ C T = 0) ∧
      ∀ T, ruleHeight A T ≤ j + 1 → ∀ S, powerLimit A 1 j 0 T S = ∑ C ∈ tops, γ C T * w C S := by
  classical
  have hdata : ∀ C : Set V, DepthTail.IsCriticalClass A C → ∃ u v : V → ℝ,
      (∀ i ∈ C, 0 < u i) ∧ (∀ i ∈ C, 0 < v i) ∧ (∀ i, i ∉ C → u i = 0) ∧
      (∀ i, i ∉ C → v i = 0) ∧ u ᵥ* A.blockOn C = u ∧ A.blockOn C *ᵥ v = v ∧ u ⬝ᵥ v = 1 ∧
      ∀ a b, Tendsto (fun k => (A.blockOn C ^ k) a b) atTop (𝓝 (v a * u b)) :=
    fun C hC => IsCriticalClass.exists_perron_pow_limit hA hC (hprim C hC)
  choose! uu vv huu hvv huu0 hvv0 _ hPv _ hpow using hdata
  obtain ⟨tops, htops⟩ : ∃ tops : Finset (Set V), ∀ C, C ∈ tops ↔
      (DepthTail.IsCriticalClass A C ∧ ∀ c ∈ C, j + 1 ≤ ruleHeight A c ∧ ruleHeight A c ≤ j + 1) :=
    ⟨Finset.univ.filter fun C => DepthTail.IsCriticalClass A C ∧
      ∀ c ∈ C, j + 1 ≤ ruleHeight A c ∧ ruleHeight A c ≤ j + 1, fun C => by simp⟩
  have hcrit : ∀ C ∈ tops, DepthTail.IsCriticalClass A C := fun C hC => ((htops C).1 hC).1
  have hΛnn : ∀ T S, 0 ≤ powerLimit A 1 j 0 T S := fun T S => powerLimit_nonneg hA hOL j 0 T S
  obtain ⟨N, hN⟩ : ∃ N : Set V, ∀ T, T ∈ N ↔ ruleHeight A T ≤ j + 1 :=
    ⟨{T | ruleHeight A T ≤ j + 1}, fun _ => Iff.rfl⟩
  have hNf : A.ForwardClosed N := by
    rw [show N = {T | ruleHeight A T ≤ j + 1} from Set.ext hN]
    exact forwardClosed_ruleHeight_le hA (j + 1)
  obtain ⟨w, hw⟩ : ∃ w : Set V → V → ℝ, ∀ C S, w C S = ∑ b, uu C b * powerLimit A 1 j 0 b S :=
    ⟨_, fun _ _ => rfl⟩
  have huunn : ∀ C ∈ tops, ∀ b, 0 ≤ uu C b := fun C hC b => by
    by_cases hb : b ∈ C
    · exact (huu C (hcrit C hC) b hb).le
    · exact (huu0 C (hcrit C hC) b hb).ge
  have hvvnn : ∀ C ∈ tops, ∀ b, 0 ≤ vv C b := fun C hC b => by
    by_cases hb : b ∈ C
    · exact (hvv C (hcrit C hC) b hb).le
    · exact (hvv0 C (hcrit C hC) b hb).ge
  have hwnn : ∀ C ∈ tops, ∀ S, 0 ≤ w C S := fun C hC S => by
    rw [hw]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (huunn C hC b) (hΛnn b S)
  -- the rows of a class of height `j + 1`
  have hrow : ∀ C ∈ tops, ∀ c ∈ C, ∀ S, powerLimit A 1 j 0 c S = vv C c * w C S :=
    fun C hC c hc S => by
      rw [hw]
      exact powerLimit_eq_mul_of_mem_class hA hOL (hcrit C hC)
        (fun x hx => (((htops C).1 hC).2 x hx).2) hc (hpow C (hcrit C hC) c) S
  -- the columns outside these classes
  obtain ⟨K, q, hK, hq0, hq1, hcol⟩ := exists_pow_apply_le_geometric_of_not_reachable hA hrad hNf
  have hcol' : ∀ T', j + 1 ≤ ruleHeight A T' → (∀ C ∈ tops, T' ∉ C) →
      ∀ T, ruleHeight A T ≤ j + 1 → ∀ n, (A ^ n) T T' ≤ K * q ^ n :=
    fun T' hd hno T hT n => hcol T' (fun C hC hCN c hc hcT' => by
      by_cases hT'C : T' ∈ C
      · exact hno C ((htops C).2 ⟨hC, fun x hx =>
          ⟨hd.trans (ruleHeight_le_of_reachable hA (hC.1.connected x hx T' hT'C)),
            (hN x).1 (hCN hx)⟩⟩) hT'C
      · have h1 := (hN c).1 (hCN hc)
        have h2 : (j + 1) + 1 ≤ ruleHeight A c :=
          (add_one_le_ruleHeight_iff hA (k := j + 1)).2 ⟨C, hC, c, hc,
          hC.1.connected c hc c hc, Or.inr ⟨T', hT'C, hcT', hd⟩⟩
        omega) T ((hN T).2 hT) n
  -- the part of a row carried by these classes, and the rest
  have hPin : ∀ C₀ ∈ tops, ∀ T' ∈ C₀, ∀ S,
      ∑ C ∈ tops, vv C T' * w C S = powerLimit A 1 j 0 T' S := fun C₀ hC₀ T' hT' S => by
    rw [Finset.sum_eq_single C₀ (fun C hC hne => by
        have hT'C : T' ∉ C := fun h =>
          hne (IsClass.eq_of_mem (hcrit C hC).1 (hcrit C₀ hC₀).1 h hT')
        rw [hvv0 C (hcrit C hC) T' hT'C, zero_mul]) (fun h => absurd hC₀ h),
      hrow C₀ hC₀ T' hT' S]
  have hPout : ∀ T', (∀ C ∈ tops, T' ∉ C) → ∀ S, ∑ C ∈ tops, vv C T' * w C S = 0 :=
    fun T' hno S => Finset.sum_eq_zero fun C hC => by
      rw [hvv0 C (hcrit C hC) T' (hno C hC), zero_mul]
  obtain ⟨E, hE⟩ : ∃ E : V → V → ℝ, ∀ T' S,
      E T' S = powerLimit A 1 j 0 T' S - ∑ C ∈ tops, vv C T' * w C S := ⟨_, fun _ _ => rfl⟩
  have hEcases : ∀ T' S, E T' S = 0 ∨
      ((∀ C ∈ tops, T' ∉ C) ∧ E T' S = powerLimit A 1 j 0 T' S) := fun T' S => by
    by_cases h : ∃ C ∈ tops, T' ∈ C
    · obtain ⟨C₀, hC₀, hT'⟩ := h
      left
      rw [hE, hPin C₀ hC₀ T' hT' S, sub_self]
    · right
      have hno : ∀ C ∈ tops, T' ∉ C := fun C hC hT' => h ⟨C, hC, hT'⟩
      exact ⟨hno, by rw [hE, hPout T' hno S, sub_zero]⟩
  have hEnn : ∀ T' S, 0 ≤ E T' S := fun T' S => by
    rcases hEcases T' S with h | ⟨-, h⟩
    · exact h.ge
    · rw [h]
      exact hΛnn T' S
  have hiter : ∀ n, ∀ T, ruleHeight A T ≤ j + 1 → ∀ S,
      powerLimit A 1 j 0 T S = ∑ T', (A ^ n) T T' * powerLimit A 1 j 0 T' S :=
    fun n T hT S => (Matrix.pow_mulVec_apply_eq_of_forwardClosed hA
      (forwardClosed_ruleHeight_le hA (j + 1)) (f := fun T' => powerLimit A 1 j 0 T' S)
      (fun T' hT' => sum_mul_powerLimit_one_of_ruleHeight_le hA hOL hT' S) n T hT).symm
  have herr : ∀ T, ruleHeight A T ≤ j + 1 → ∀ S n,
      powerLimit A 1 j 0 T S = ∑ C ∈ tops, (∑ T', (A ^ n) T T' * vv C T') * w C S +
        ∑ T', (A ^ n) T T' * E T' S := fun T hT S n => by
    calc powerLimit A 1 j 0 T S = ∑ T', (A ^ n) T T' * powerLimit A 1 j 0 T' S := hiter n T hT S
      _ = ∑ T', (∑ C ∈ tops, (A ^ n) T T' * vv C T' * w C S + (A ^ n) T T' * E T' S) :=
        Finset.sum_congr rfl fun T' _ => by
          have h1 : ∑ C ∈ tops, (A ^ n) T T' * vv C T' * w C S =
              (A ^ n) T T' * ∑ C ∈ tops, vv C T' * w C S := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun C _ => mul_assoc _ _ _
          rw [h1, hE]
          ring
      _ = ∑ C ∈ tops, (∑ T', (A ^ n) T T' * vv C T') * w C S +
          ∑ T', (A ^ n) T T' * E T' S := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun C _ => (Finset.sum_mul _ _ _).symm
  have hebound : ∀ T, ruleHeight A T ≤ j + 1 → ∀ S n,
      ∑ T', (A ^ n) T T' * E T' S ≤ K * q ^ n * ∑ T', powerLimit A 1 j 0 T' S :=
    fun T hT S n => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T' _ => ?_
      have hKq : 0 ≤ K * q ^ n := mul_nonneg hK (pow_nonneg hq0.le n)
      rcases hEcases T' S with h | ⟨hno, h⟩
      · rw [h, mul_zero]
        exact mul_nonneg hKq (hΛnn T' S)
      · rw [h]
        by_cases hpos : (A ^ n) T T' = 0
        · rw [hpos, zero_mul]
          exact mul_nonneg hKq (hΛnn T' S)
        · by_cases hd : j + 1 ≤ ruleHeight A T'
          · exact mul_le_mul_of_nonneg_right (hcol' T' hd hno T hT n) (hΛnn T' S)
          · simp [powerLimit_apply_eq_zero_of_ruleHeight_le hA hOL (j := j) (by omega :
              ruleHeight A T' ≤ j) 0 S]
  have henn : ∀ T S n, 0 ≤ ∑ T', (A ^ n) T T' * E T' S := fun T S n =>
    Finset.sum_nonneg fun T' _ => mul_nonneg (Matrix.pow_apply_nonneg hA n T T') (hEnn T' S)
  have he0 : ∀ T, ruleHeight A T ≤ j + 1 → ∀ S,
      Tendsto (fun n => ∑ T', (A ^ n) T T' * E T' S) atTop (𝓝 0) := fun T hT S => by
    refine squeeze_zero (fun n => henn T S n) (fun n => hebound T hT S n) ?_
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul K).mul_const
      (∑ T', powerLimit A 1 j 0 T' S)
    rwa [mul_zero, zero_mul] at h
  -- the coefficients of these classes converge
  have hg_nn : ∀ C ∈ tops, ∀ T n, 0 ≤ ∑ T', (A ^ n) T T' * vv C T' := fun C hC T n =>
    Finset.sum_nonneg fun T' _ =>
      mul_nonneg (Matrix.pow_apply_nonneg hA n T T') (hvvnn C hC T')
  have hAv : ∀ C ∈ tops, ∀ X, vv C X ≤ ∑ T', A X T' * vv C T' := fun C hC X => by
    by_cases hX : X ∈ C
    · have h := congrFun (hPv C (hcrit C hC)) X
      simp only [Matrix.mulVec, dotProduct] at h
      refine le_of_eq (h.symm.trans (Finset.sum_congr rfl fun T' _ => ?_))
      by_cases hT' : T' ∈ C
      · rw [Matrix.blockOn_of_mem hX hT']
      · rw [hvv0 C (hcrit C hC) T' hT', mul_zero, mul_zero]
    · rw [hvv0 C (hcrit C hC) X hX]
      exact Finset.sum_nonneg fun T' _ => mul_nonneg (hA X T') (hvvnn C hC T')
  have hg_mono : ∀ C ∈ tops, ∀ T, Monotone fun n => ∑ T', (A ^ n) T T' * vv C T' :=
    fun C hC T _ _ h => Matrix.monotone_pow_mulVec_of_le hA (hAv C hC) h T
  have hwsum : ∀ C ∈ tops, 0 < ∑ S, w C S := fun C hC => by
    obtain ⟨c, hc⟩ := (hcrit C hC).1.nonempty
    have htop := ((htops C).1 hC).2 c hc
    have h := (sum_powerLimit_pos_iff hA hOL j 0 htop.2).2 htop.1
    have e : ∑ S, powerLimit A 1 j 0 c S = vv C c * ∑ S, w C S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => hrow C hC c hc S
    rw [e] at h
    exact (mul_pos_iff_of_pos_left (hvv C (hcrit C hC) c hc)).1 h
  have hwpos : ∀ C ∈ tops, ∃ S₀, 0 < w C S₀ := fun C hC => by
    by_contra hcon
    have hle : ∑ S, w C S ≤ 0 := Finset.sum_nonpos fun S _ => not_lt.1 fun h => hcon ⟨S, h⟩
    exact absurd (hwsum C hC) (not_lt.2 hle)
  have hg_le : ∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 → ∀ S n,
      (∑ T', (A ^ n) T T' * vv C T') * w C S ≤ powerLimit A 1 j 0 T S := fun C hC T hT S n => by
    have h1 : (∑ T', (A ^ n) T T' * vv C T') * w C S ≤
        ∑ C' ∈ tops, (∑ T', (A ^ n) T T' * vv C' T') * w C' S :=
      Finset.single_le_sum (f := fun C' => (∑ T', (A ^ n) T T' * vv C' T') * w C' S)
        (fun C' hC' => mul_nonneg (hg_nn C' hC' T n) (hwnn C' hC' S)) hC
    have h2 := herr T hT S n
    have h3 := henn T S n
    linarith
  have hg_bdd : ∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 →
      BddAbove (Set.range fun n => ∑ T', (A ^ n) T T' * vv C T') := fun C hC T hT => by
    obtain ⟨S₀, hS₀⟩ := hwpos C hC
    refine ⟨powerLimit A 1 j 0 T S₀ / w C S₀, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (le_div_iff₀ hS₀).2 (hg_le C hC T hT S₀ n)
  obtain ⟨γ, hγ⟩ : ∃ γ : Set V → V → ℝ, ∀ C T,
      γ C T = ⨆ n, ∑ T', (A ^ n) T T' * vv C T' := ⟨_, fun _ _ => rfl⟩
  have hg_lim : ∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 →
      Tendsto (fun n => ∑ T', (A ^ n) T T' * vv C T') atTop (𝓝 (γ C T)) := fun C hC T hT => by
    rw [hγ]
    exact tendsto_atTop_ciSup (hg_mono C hC T) (hg_bdd C hC T hT)
  refine ⟨tops, γ, w, htops, fun C hC => ⟨hwnn C hC, hwsum C hC⟩,
    fun C hC T hT => ge_of_tendsto' (hg_lim C hC T hT) fun n => hg_nn C hC T n,
    fun C hC T hT => ?_, fun C hC T hTC hnr => ?_, fun T hT S => ?_⟩
  · have hrec : ∀ n, ∑ T'', (A ^ (n + 1)) T T'' * vv C T'' =
        ∑ T', A T T' * ∑ T'', (A ^ n) T' T'' * vv C T'' := fun n => by
      change (A ^ (n + 1) *ᵥ vv C) T = (A *ᵥ (A ^ n *ᵥ vv C)) T
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hl := (hg_lim C hC T hT).comp (tendsto_add_atTop_nat 1)
    have hr : Tendsto (fun n => ∑ T', A T T' * ∑ T'', (A ^ n) T' T'' * vv C T'') atTop
        (𝓝 (∑ T', A T T' * γ C T')) := by
      refine tendsto_finsetSum _ fun T' _ => ?_
      by_cases h0 : A T T' = 0
      · simp only [h0, zero_mul]
        exact tendsto_const_nhds
      · exact (hg_lim C hC T' (Nat.le_of_lt_succ
          (ruleHeight_lt_of_apply_ne_zero (k := j + 2) hA (Nat.lt_succ_of_le hT) h0))).const_mul _
    exact tendsto_nhds_unique (hr.congr fun n => (hrec n).symm) hl
  · have hz0 : ∀ n, ∑ T', (A ^ n) T T' * vv C T' = 0 := fun n =>
      Finset.sum_eq_zero fun T' _ => by
        by_cases hT' : T' ∈ C
        · have h0 : (A ^ n) T T' = 0 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [pow_zero, Matrix.one_apply, if_neg]
              exact fun h => hTC (by rw [h]; exact hT')
            · exact le_antisymm (not_lt.1 fun hpos => hnr T' hT' ⟨n, hn, hpos⟩)
                (Matrix.pow_apply_nonneg hA n T T')
          rw [h0, zero_mul]
        · rw [hvv0 C (hcrit C hC) T' hT', mul_zero]
    rw [hγ, iSup_congr hz0, ciSup_const]
  · have h := (tendsto_finsetSum tops fun C hC =>
      (hg_lim C hC T hT).mul_const (w C S)).add (he0 T hT S)
    rw [add_zero] at h
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => herr T hT S n) h

/-- A nonzero entry of a power goes from a rule of critical height below `k` only to rules of height
below `k`. Here the matrix is nonnegative. -/
theorem ruleHeight_lt_of_pow_apply_ne_zero {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {k t : ℕ}
    {T T' : V}
    (hT : ruleHeight A T < k) (h : (A ^ t) T T' ≠ 0) : ruleHeight A T' < k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero, Matrix.one_apply] at h
    by_cases e : T = T'
    · rwa [← e]
    · rw [if_neg e] at h
      exact absurd rfl h
  · exact (ruleHeight_le_of_reachable hA
      ⟨t, ht, lt_of_le_of_ne (Matrix.pow_apply_nonneg hA t T T') (Ne.symm h)⟩).trans_lt hT

/-- **The limit matrix over the classes of height `j + 1`, with the support**: on the rows of
critical height at most `j + 1`, `lim (A ^ n) T S / n ^ j = ∑ C, γ C T * w C S` over the critical
classes `C` of height `j + 1`, and `γ C T` is positive exactly when `T` lies in `C` or reaches it.
Here `A` is nonnegative of spectral radius at most one, its critical classes are aperiodic and `1`
is a period of its powers (`HasPowerLimitsMod`). -/
theorem exists_powerLimit_eq_sum_support {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hOL : HasPowerLimitsMod A 1)
    (hprim : ∀ C, DepthTail.IsCriticalClass A C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (A ^ k) a b) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (γ w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass A C ∧
        ∀ c ∈ C, j + 1 ≤ ruleHeight A c ∧ ruleHeight A c ≤ j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 → 0 ≤ γ C T) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 → ∑ T', A T T' * γ C T' = γ C T) ∧
      (∀ C ∈ tops, ∀ T, T ∉ C → (∀ c ∈ C, ¬ A.Reachable T c) → γ C T = 0) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 →
        (0 < γ C T ↔ T ∈ C ∨ ∃ c ∈ C, A.Reachable T c)) ∧
      ∀ T, ruleHeight A T ≤ j + 1 → ∀ S, powerLimit A 1 j 0 T S = ∑ C ∈ tops, γ C T * w C S := by
  obtain ⟨tops, γ, w, htops, hw, hγnn, hharm, hγ0, hfac⟩ :=
    exists_powerLimit_eq_sum hA hrad hOL hprim j
  refine ⟨tops, γ, w, htops, hw, hγnn, hharm, hγ0, fun C hC T hT => ?_, hfac⟩
  obtain ⟨hCc, hCd⟩ := (htops C).1 hC
  -- positive on the class
  have hpos : ∀ c ∈ C, 0 < γ C c := fun c hc => by
    have hcd := hCd c hc
    have hsum := (sum_powerLimit_pos_iff hA hOL j 0 hcd.2).2 hcd.1
    have hrow : ∀ S, powerLimit A 1 j 0 c S = γ C c * w C S := fun S => by
      rw [hfac c hcd.2 S]
      refine Finset.sum_eq_single C (fun C' hC' hne => ?_) (fun h => absurd hC h)
      obtain ⟨hC'c, hC'd⟩ := (htops C').1 hC'
      have hcC' : c ∉ C' := fun h => hne (IsClass.eq_of_mem hC'c.1 hCc.1 h hc)
      have hno : ∀ c' ∈ C', ¬ A.Reachable c c' := fun c' hc' hreach => by
          have h1 := hcd.2
          have h2 : (j + 1) + 1 ≤ ruleHeight A c :=
            (add_one_le_ruleHeight_iff hA (k := j + 1) (R := c)).2
            ⟨C, hCc, c, hc, hCc.1.connected c hc c hc, Or.inr ⟨c', fun h =>
              hne (IsClass.eq_of_mem hC'c.1 hCc.1 hc' h), hreach, (hC'd c' hc').1⟩⟩
          omega
      rw [hγ0 C' hC' c hcC' hno, zero_mul]
    rw [Finset.sum_congr rfl fun S _ => hrow S, ← Finset.mul_sum] at hsum
    by_contra hle
    rw [not_lt] at hle
    nlinarith [(hw C hC).2]
  -- the coefficient is carried along the powers
  have hpow : ∀ k T', ruleHeight A T' ≤ j + 1 → ∑ T'', (A ^ k) T' T'' * γ C T'' = γ C T' :=
    Matrix.pow_mulVec_apply_eq_of_forwardClosed hA (forwardClosed_ruleHeight_le hA (j + 1))
      (hharm C hC)
  refine ⟨fun hpos' => ?_, fun h => ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    exact (ne_of_gt hpos') (hγ0 C hC T hcon.1 fun c hc hr => hcon.2 ⟨c, hc, hr⟩)
  · rcases h with hTC | ⟨c, hc, k, hk, hpc⟩
    · exact hpos T hTC
    · rw [← hpow k T hT]
      refine lt_of_lt_of_le (mul_pos hpc (hpos c hc)) ?_
      refine Finset.single_le_sum (f := fun T'' => (A ^ k) T T'' * γ C T'') (fun T'' _ => ?_)
        (Finset.mem_univ c)
      by_cases h0 : (A ^ k) T T'' = 0
      · rw [h0, zero_mul]
      · exact mul_nonneg (Matrix.pow_apply_nonneg hA k T T'')
          (hγnn C hC T'' (Nat.le_of_lt_succ
          (ruleHeight_lt_of_pow_apply_ne_zero (k := j + 2) hA (Nat.lt_succ_of_le hT) h0)))

end PricedGrammars.DepthTail
