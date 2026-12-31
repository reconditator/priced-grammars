/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.Growth.GrowthLimit
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet
import PricedGrammars.DerivationLaw.Growth.PowerLimitDecomposition

/-!
# The limit of the powers along residue classes, over cyclic classes

The decomposition of the limit of the powers of a nonnegative matrix `A` of spectral radius at most
one, when the critical classes may be periodic. `H ≥ 1` is a common length of closed walks of their
rules. Along the residue class of `t` modulo `H`, the limit on the rows of critical height at most
`j + 1` is a sum of rank-one terms, one for each critical class of `A ^ H` of height `j + 1`; the
row factors turn with `t`. For a multitype branching process the limit vector of the generations is
the corresponding random combination.

## Main results

* `powerLimit_eq_pow`: the limit at a residue through the limit of the `H`-step matrix.
* `exists_powerLimit_eq_sum_residue`: the limit matrix along a residue class, over cyclic classes.
* `exists_growthLimit_eq_sum_residue`: the limit vector along a residue class, over cyclic classes.

## Modeling decisions

* In the two decompositions the hypothesis on `H` is that every rule `c` of a critical class has a
  positive entry `(A ^ H) c c`.

## Scope

* Finitely many rules; the random statement assumes finite second moments and `ρ > 1`.

## Tags

nonnegative matrix, period, cyclic class, branching process
-/

@[expose] public section

open Matrix Filter PricedGrammars MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limit along a residue class through the `H`-step matrix**: when `A` and `A ^ H` have the
same critical heights and the power limits exist, those of `A` modulo `H` and those of `A ^ H`
modulo one, the limit at residue `t` on a row of height at most `j + 1` is `H ^ (-j)` times `A ^ t`
applied to the limit of the powers of `A ^ H`. Here `A` is nonnegative and `H ≥ 1`. -/
theorem powerLimit_eq_pow {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod A H) (hOLB : HasPowerLimitsMod (A ^ H) 1)
    (hdeep : ∀ k R, k ≤ ruleHeight (A ^ H) R ↔ k ≤ ruleHeight A R) (j t : ℕ) {T : V}
    (hT : ruleHeight A T ≤ j + 1) (S : V) :
    powerLimit A H j t T S =
      ((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * powerLimit (A ^ H) 1 j 0 T' S := by
  have hB : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  refine tendsto_nhds_unique (tendsto_powerLimit hA hOL j t hT S) ?_
  have hterm : ∀ T',
    Tendsto (fun m : ℕ => (A ^ t) T T' * (((A ^ H) ^ m) T' S / Real.powScale j m)) atTop
      (𝓝 ((A ^ t) T T' * powerLimit (A ^ H) 1 j 0 T' S)) := fun T' => by
    by_cases h0 : (A ^ t) T T' = 0
    · simp only [h0, zero_mul]
      exact tendsto_const_nhds
    · have hT' : ruleHeight (A ^ H) T' ≤ j + 1 :=
        (((hdeep _ _).1 le_rfl).trans (Nat.le_of_lt_succ
          (ruleHeight_lt_of_pow_apply_ne_zero (k := j + 2) hA (Nat.lt_succ_of_le hT) h0)))
      have h := tendsto_powerLimit hB hOLB j 0 hT' S
      simp only [one_mul, add_zero] at h
      exact h.const_mul _
  have hsum := (Real.tendsto_powScale_div_residue j hH t).mul
    (tendsto_finsetSum Finset.univ fun T' _ => hterm T')
  refine hsum.congr fun m => ?_
  have e : (A ^ (H * m + t)) T S = ∑ T', (A ^ t) T T' * ((A ^ H) ^ m) T' S := by
    rw [add_comm (H * m) t, pow_add, pow_mul, Matrix.mul_apply]
  have h1 := (Real.powScale_pos j m).ne'
  have h2 := (Real.powScale_pos j (H * m + t)).ne'
  rw [e, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun T' _ => ?_
  field_simp

/-- **The limit matrix along a residue class, over cyclic classes.** For each critical class `C` of
`A ^ H` of height `j + 1` there are a nonnegative nonzero `w C` and row factors `γ C t` with
`A (γ C t) = γ C (t + 1)`, periodic with period `H` and nonnegative on the rows of height at most
`j + 1`, zero on rows that neither lie in `C` nor reach it, positive at `T` exactly when some walk
from `T` to `C` has length `≡ t`; on those rows the limit of the powers at residue `t` is
`∑ C, γ C t ⊗ w C`. Here `A` is nonnegative of spectral radius at most one and `H ≥ 1` is such that
`(A ^ H) c c > 0` at every rule `c` of a critical class. -/
theorem exists_powerLimit_eq_sum_residue {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass A C → ∀ c ∈ C, 0 < (A ^ H) c c) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (γ : Set V → ℕ → V → ℝ) (w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass (A ^ H) C ∧
        ∀ c ∈ C, j + 1 ≤ ruleHeight A c ∧ ruleHeight A c ≤ j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      (∀ C ∈ tops, ∀ t T, ruleHeight A T ≤ j + 1 → 0 ≤ γ C t T) ∧
      (∀ C t T, ∑ T', A T T' * γ C t T' = γ C (t + 1) T) ∧
      (∀ C ∈ tops, ∀ t T, ruleHeight A T ≤ j + 1 → γ C (t + H) T = γ C t T) ∧
      (∀ C ∈ tops, ∀ t T, T ∉ C → (∀ c ∈ C, ¬ A.Reachable T c) → γ C t T = 0) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 → (T ∈ C ∨ ∃ c ∈ C, A.Reachable T c) →
        ∃ t, 0 < γ C t T) ∧
      (∀ C ∈ tops, ∀ t T, ruleHeight A T ≤ j + 1 →
        (0 < γ C t T ↔ ∃ c ∈ C, ∃ k, k % H = t % H ∧ 0 < (A ^ k) T c)) ∧
      ∀ t T, ruleHeight A T ≤ j + 1 → ∀ S,
        powerLimit A H j t T S = ∑ C ∈ tops, γ C t T * w C S := by
  have hB : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  have hradB := spectralRadius_pow_le_one hrad hH
  have hprimB := fun C' hC' => (isPeriodMultiple_of_loop hA hloop).exists_pow_pos hA hrad hH
    (C := C') hC'
  have hOLB := hasPowerLimitsMod_one_of_aperiodic hB hradB hprimB
  have hOL := hasPowerLimitsMod_of_loop hA hrad hH hloop
  have hdeep : ∀ k R, k ≤ ruleHeight (A ^ H) R ↔ k ≤ ruleHeight A R :=
    le_ruleHeight_pow_iff_of_loop hA hrad hH hloop
  obtain ⟨tops, γ₀, w, htops, hw, hγnn, hharm, hγ0, hγpos, hfac⟩ :=
    exists_powerLimit_eq_sum_support hB hradB hOLB hprimB j
  have hreach : ∀ t T T', (A ^ t) T T' ≠ 0 → T = T' ∨ A.Reachable T T' := fun t T T' h => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [pow_zero, Matrix.one_apply] at h
      by_cases e : T = T'
      · exact Or.inl e
      · rw [if_neg e] at h
        exact absurd rfl h
    · exact Or.inr ⟨t, ht, lt_of_le_of_ne (Matrix.pow_apply_nonneg hA t T T') (Ne.symm h)⟩
  have hrowH : ∀ t T T', ruleHeight A T ≤ j + 1 → (A ^ t) T T' ≠ 0 →
      ruleHeight (A ^ H) T' ≤ j + 1 := fun t T T' hT h0 =>
    ((hdeep _ _).1 le_rfl).trans (Nat.le_of_lt_succ
      (ruleHeight_lt_of_pow_apply_ne_zero (k := j + 2) hA (Nat.lt_succ_of_le hT) h0))
  have hcH : (0 : ℝ) < ((H : ℝ)⁻¹) ^ j := pow_pos (inv_pos.2 (Nat.cast_pos.2 hH)) j
  have hsumper : ∀ C ∈ tops, ∀ t T, ruleHeight A T ≤ j + 1 →
      ∑ T'', (A ^ (t + H)) T T'' * γ₀ C T'' = ∑ T', (A ^ t) T T' * γ₀ C T' :=
    fun C hC t T hT => by
      calc ∑ T'', (A ^ (t + H)) T T'' * γ₀ C T''
          = ∑ T'', ∑ T', (A ^ t) T T' * ((A ^ H) T' T'' * γ₀ C T'') := by
            refine Finset.sum_congr rfl fun T'' _ => ?_
            rw [pow_add, Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun T' _ => by ring
        _ = ∑ T', (A ^ t) T T' * ∑ T'', (A ^ H) T' T'' * γ₀ C T'' := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun T' _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ T', (A ^ t) T T' * γ₀ C T' := by
            refine Finset.sum_congr rfl fun T' _ => ?_
            by_cases h0 : (A ^ t) T T' = 0
            · rw [h0, zero_mul, zero_mul]
            · rw [hharm C hC T' (hrowH t T T' hT h0)]
  have hsummod : ∀ C ∈ tops, ∀ T, ruleHeight A T ≤ j + 1 →
      Function.Periodic (fun s => ∑ T', (A ^ s) T T' * γ₀ C T') H :=
    fun C hC T hT s => hsumper C hC s T hT
  have hpos₀ : ∀ C ∈ tops, ∀ c ∈ C, 0 < γ₀ C c := fun C hC c hc' =>
    (hγpos C hC c (((htops C).1 hC).2 c hc').2).2 (Or.inl hc')
  have hsumpos : ∀ C ∈ tops, ∀ t T, ruleHeight A T ≤ j + 1 → ∀ c ∈ C, 0 < (A ^ t) T c →
      0 < ∑ T', (A ^ t) T T' * γ₀ C T' := fun C hC t T hT c hc' hpc => by
    refine lt_of_lt_of_le (mul_pos hpc (hpos₀ C hC c hc')) ?_
    refine Finset.single_le_sum (f := fun T' => (A ^ t) T T' * γ₀ C T') (fun T' _ => ?_)
      (Finset.mem_univ c)
    by_cases h0 : (A ^ t) T T' = 0
    · rw [h0, zero_mul]
    · exact mul_nonneg (Matrix.pow_apply_nonneg hA t T T')
        (hγnn C hC T' (hrowH t T T' hT h0))
  refine ⟨tops, fun C t T => ((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * γ₀ C T', w,
    fun C => (htops C).trans ⟨fun h => ⟨h.1, fun c hc => ?_⟩, fun h => ⟨h.1, fun c hc => ?_⟩⟩,
    hw, fun C hC t T hT => ?_, fun C t T => ?_, fun C hC t T hT => ?_,
    fun C hC t T hTC hTr => ?_, fun C hC T hT h => ?_, fun C hC t T hT => ?_,
    fun t T hT S => ?_⟩
  · have := h.2 c hc
    have e : ruleHeight (A ^ H) c = ruleHeight A c :=
      le_antisymm ((hdeep _ _).1 le_rfl) ((hdeep _ _).2 le_rfl)
    rwa [e] at this
  · have e : ruleHeight (A ^ H) c = ruleHeight A c :=
      le_antisymm ((hdeep _ _).1 le_rfl) ((hdeep _ _).2 le_rfl)
    rw [e]
    exact h.2 c hc
  · refine mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg H)) j)
      (Finset.sum_nonneg fun T' _ => ?_)
    by_cases h0 : (A ^ t) T T' = 0
    · rw [h0, zero_mul]
    · exact mul_nonneg (Matrix.pow_apply_nonneg hA t T T')
        (hγnn C hC T' (hrowH t T T' hT h0))
  · have e : ∀ T'', (A ^ (t + 1)) T T'' = ∑ T', A T T' * (A ^ t) T' T'' := fun T'' => by
      rw [pow_succ', Matrix.mul_apply]
    calc ∑ T', A T T' * (((H : ℝ)⁻¹) ^ j * ∑ T'', (A ^ t) T' T'' * γ₀ C T'')
        = ((H : ℝ)⁻¹) ^ j * ∑ T', ∑ T'', A T T' * ((A ^ t) T' T'' * γ₀ C T'') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T' _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ = ((H : ℝ)⁻¹) ^ j * ∑ T'', ∑ T', A T T' * ((A ^ t) T' T'' * γ₀ C T'') := by
          rw [Finset.sum_comm]
      _ = ((H : ℝ)⁻¹) ^ j * ∑ T'', (A ^ (t + 1)) T T'' * γ₀ C T'' := by
          congr 1
          refine Finset.sum_congr rfl fun T'' _ => ?_
          rw [e, Finset.sum_mul]
          exact Finset.sum_congr rfl fun T' _ => by ring
  · change ((H : ℝ)⁻¹) ^ j * ∑ T'', (A ^ (t + H)) T T'' * γ₀ C T'' =
      ((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * γ₀ C T'
    rw [hsumper C hC t T hT]
  · change ((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * γ₀ C T' = 0
    rw [Finset.sum_eq_zero fun T' _ => ?_, mul_zero]
    by_cases h0 : (A ^ t) T T' = 0
    · rw [h0, zero_mul]
    · have hT'C : T' ∉ C := fun hT'C => by
        rcases hreach t T T' h0 with e | hr
        · exact hTC (e ▸ hT'C)
        · exact hTr T' hT'C hr
      rw [hγ0 C hC T' hT'C fun c hc hr => ?_, mul_zero]
      have hr' : A.Reachable T' c := Reachable.of_pow hH hr
      rcases hreach t T T' h0 with e | hr₀
      · exact hTr c hc (e ▸ hr')
      · exact hTr c hc (hr₀.trans hA hr')
  · obtain ⟨c, hc', t, hpc⟩ : ∃ c ∈ C, ∃ t, 0 < (A ^ t) T c := by
      rcases h with hTC | ⟨c, hc', k, -, hpc⟩
      · exact ⟨T, hTC, 0, by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos⟩
      · exact ⟨c, hc', k, hpc⟩
    refine ⟨t, ?_⟩
    change 0 < ((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * γ₀ C T'
    exact mul_pos hcH (hsumpos C hC t T hT c hc' hpc)
  · change 0 < ((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * γ₀ C T' ↔
      ∃ c ∈ C, ∃ k, k % H = t % H ∧ 0 < (A ^ k) T c
    constructor
    · intro hpos
      have hs : 0 < ∑ T', (A ^ t) T T' * γ₀ C T' :=
        lt_of_not_ge fun hle => (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hcH.le hle)) hpos
      obtain ⟨T', -, hT'⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ : V => (0 : ℝ)) (g := fun T' => (A ^ t) T T' * γ₀ C T')
        (by rw [Finset.sum_const_zero]; exact hs)
      have h0 : (A ^ t) T T' ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hT'
        exact lt_irrefl _ hT'
      have hAp : 0 < (A ^ t) T T' :=
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hA t T T') (Ne.symm h0)
      have hT'd : ruleHeight (A ^ H) T' ≤ j + 1 := hrowH t T T' hT h0
      have hγp : 0 < γ₀ C T' :=
        lt_of_not_ge fun hle => (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hAp.le hle)) hT'
      rcases (hγpos C hC T' hT'd).1 hγp with hT'C | ⟨c, hc', m, -, hpc⟩
      · exact ⟨T', hT'C, t, rfl, hAp⟩
      · refine ⟨c, hc', t + H * m, Nat.add_mul_mod_self_left t H m, ?_⟩
        rw [← pow_mul] at hpc
        exact Matrix.pow_add_apply_pos hA hAp hpc
    · rintro ⟨c, hc', k, hk, hpc⟩
      have hs := hsumpos C hC k T hT c hc' hpc
      have e1 : ∑ T', (A ^ (k % H)) T T' * γ₀ C T' = ∑ T', (A ^ k) T T' * γ₀ C T' :=
        (hsummod C hC T hT).map_mod_nat k
      have e2 : ∑ T', (A ^ (t % H)) T T' * γ₀ C T' = ∑ T', (A ^ t) T T' * γ₀ C T' :=
        (hsummod C hC T hT).map_mod_nat t
      rw [← e1, hk, e2] at hs
      exact mul_pos hcH hs
  · change powerLimit A H j t T S =
      ∑ C ∈ tops, (((H : ℝ)⁻¹) ^ j * ∑ T', (A ^ t) T T' * γ₀ C T') * w C S
    rw [powerLimit_eq_pow hA hH hOL hOLB hdeep j t hT S]
    have h1 : ∀ T', (A ^ t) T T' * powerLimit (A ^ H) 1 j 0 T' S =
        ∑ C ∈ tops, (A ^ t) T T' * γ₀ C T' * w C S := fun T' => by
      by_cases h0 : (A ^ t) T T' = 0
      · simp [h0]
      · rw [hfac T' (hrowH t T T' hT h0) S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun C _ => by ring
    rw [Finset.sum_congr rfl fun T' _ => h1 T', Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_mul, mul_assoc]

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- **The limit vector along a residue class, over cyclic classes.** For `ρ > 1`, radius at most `ρ`
and finite second moments, the classes `C`, vectors `w C` and row factors `γ C t` of the matrix
`ρ⁻¹ M` give: from a start with no rule of height `j + 2` or more there are random `W r C ≥ 0` with
`growthLimit = ∑ C, W r C • w C` almost surely; `W r C` vanishes when no rule of the start lies in
`C` or reaches it, and it is the limit of the generations paired with `γ C (r + (H - 1) n)`, over
`ρ ^ n`. Here the offspring laws are probability laws with mean matrix `M`, and `H ≥ 1` is such that
`(M ^ H) c c > 0` at every rule `c` of a critical class of `ρ⁻¹ M`. -/
theorem exists_growthLimit_eq_sum_residue (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 1 < ρ) (hrad : M.realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • M) C → ∀ c ∈ C, 0 < (M ^ H) c c) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (γ : Set V → ℕ → V → ℝ) (w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • M) ^ H) C ∧
        ∀ c ∈ C, j + 1 ≤ ruleHeight (ρ⁻¹ • M) c ∧ ruleHeight (ρ⁻¹ • M) c ≤ j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      (∀ C ∈ tops, ∀ t T, ruleHeight (ρ⁻¹ • M) T ≤ j + 1 → 0 ≤ γ C t T) ∧
      (∀ C t T, ∑ T', M T T' * γ C t T' = ρ * γ C (t + 1) T) ∧
      (∀ C ∈ tops, ∀ t T, ruleHeight (ρ⁻¹ • M) T ≤ j + 1 → γ C (t + H) T = γ C t T) ∧
      (∀ C ∈ tops, ∀ t T, T ∉ C → (∀ c ∈ C, ¬ (ρ⁻¹ • M).Reachable T c) → γ C t T = 0) ∧
      (∀ C ∈ tops, ∀ T, ruleHeight (ρ⁻¹ • M) T ≤ j + 1 →
        (T ∈ C ∨ ∃ c ∈ C, (ρ⁻¹ • M).Reachable T c) → ∃ t, 0 < γ C t T) ∧
      (∀ C ∈ tops, ∀ t T, ruleHeight (ρ⁻¹ • M) T ≤ j + 1 →
        (0 < γ C t T ↔ ∃ c ∈ C, ∃ k, k % H = t % H ∧ 0 < ((ρ⁻¹ • M) ^ k) T c)) ∧
      (∀ t T, ruleHeight (ρ⁻¹ • M) T ≤ j + 1 → ∀ S,
        powerLimit (ρ⁻¹ • M) H j t T S = ∑ C ∈ tops, γ C t T * w C S) ∧
      ∀ z₀ : V → ℕ, (∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) →
        ∃ W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ, ∀ r : ℕ, ∀ᵐ ω ∂offspringArrayLaw μ,
          (∀ C ∈ tops, 0 ≤ W r C ω) ∧
          (∀ C ∈ tops, (∀ R, z₀ R ≠ 0 → R ∉ C ∧ ∀ c ∈ C, ¬ (ρ⁻¹ • M).Reachable R c) →
            W r C ω = 0) ∧
          (∀ C ∈ tops, Tendsto (fun n => ∑ R, (generationVector z₀ n ω R : ℝ) *
            γ C (r + (H - 1) * n) R / ρ ^ n) atTop (𝓝 (W r C ω))) ∧
          ∀ S, growthLimit M ρ H j r z₀ ω S = ∑ C ∈ tops, W r C ω * w C S := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hA := inv_smul_apply_nonneg hMnn hρ0
  have hradA := spectralRadius_inv_smul_le_one hMnn hρ0 hrad
  have hloopA : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • M) C →
      ∀ c ∈ C, 0 < ((ρ⁻¹ • M) ^ H) c c := fun C hC c hc => by
    rw [inv_smul_pow_apply]
    exact div_pos (hloop C hC c hc) (pow_pos hρ0 H)
  have hOL := hasPowerLimitsMod_of_loop hA hradA hH hloopA
  obtain ⟨tops, γ, w, htops, hw, hγnn, hstep, hper, hγ0, hγex, hγiff, hfac⟩ :=
    exists_powerLimit_eq_sum_residue hA hradA hH hloopA j
  have hstepM : ∀ C t T, ∑ T', M T T' * γ C t T' = ρ * γ C (t + 1) T := fun C t T => by
    have h := hstep C t T
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
    rwa [inv_mul_eq_iff_eq_mul₀ hρ0.ne'] at h
  refine ⟨tops, γ, w, htops, hw, hγnn, hstepM, hper, hγ0, hγex, hγiff, hfac, fun z₀ hz =>
    ⟨fun r C ω => ∑ R, (z₀ R : ℝ) * γ C (r + (H - 1) * 0) R +
      ∑' i, ∑ R, incrementVector M z₀ i ω R / ρ ^ (i + 1) * γ C (r + (H - 1) * (i + 1)) R,
      fun r => ?_⟩⟩
  -- the coefficients depend on the residue only
  have hmod : ∀ C ∈ tops, ∀ T, ruleHeight (ρ⁻¹ • M) T ≤ j + 1 →
      ∀ q s, γ C (s + H * q) T = γ C s T := fun C hC T hT q s => by
    have hp : Function.Periodic (fun s => γ C s T) H := fun s => hper C hC s T hT
    rw [Nat.mul_comm]
    exact hp.nat_mul q s
  have hΓ : ∀ C ∈ tops, ∀ i R, ruleHeight (ρ⁻¹ • M) R ≤ j + 1 →
      ∑ T, M R T * γ C (r + (H - 1) * (i + 1)) T = ρ * γ C (r + (H - 1) * i) R :=
    fun C hC i R hR => by
      have h := hstep C (r + (H - 1) * (i + 1)) R
      have e : r + (H - 1) * (i + 1) + 1 = r + (H - 1) * i + H := by
        rw [Nat.mul_succ]; omega
      rw [e, hper C hC _ R hR] at h
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
      rwa [inv_mul_eq_iff_eq_mul₀ hρ0.ne'] at h
  have hbd : ∀ C ∈ tops, ∀ n R, ruleHeight (ρ⁻¹ • M) R ≤ j + 1 →
      |γ C n R| ≤ ∑ t ∈ Finset.range H, ∑ R', |γ C t R'| := fun C hC n R hR => by
    have e : γ C n R = γ C (n % H) R := by
      have h := hmod C hC R hR (n / H) (n % H)
      rwa [Nat.mod_add_div] at h
    rw [e]
    exact (Finset.single_le_sum (f := fun R' => |γ C (n % H) R'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ R)).trans
      (Finset.single_le_sum (f := fun t => ∑ R', |γ C t R'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.mod_lt _ hH)))
  -- the rules that the start reaches
  obtain ⟨U, hUd⟩ : ∃ U : Set V, ∀ S, S ∈ U ↔
      ∃ R, z₀ R ≠ 0 ∧ (R = S ∨ (ρ⁻¹ • M).Reachable R S) :=
    ⟨{S | ∃ R, z₀ R ≠ 0 ∧ (R = S ∨ (ρ⁻¹ • M).Reachable R S)}, fun _ => Iff.rfl⟩
  have hUcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0 := fun R hR S hS => by
    by_contra hne
    obtain ⟨R₀, hR₀, h⟩ := (hUd R).1 hR
    have hRS : (ρ⁻¹ • M).Reachable R S := Matrix.reachable_of_apply_pos (by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 hρ0) (lt_of_le_of_ne (hMnn R S) (Ne.symm hne)))
    refine hS ((hUd S).2 ⟨R₀, hR₀, Or.inr ?_⟩)
    rcases h with rfl | h
    · exact hRS
    · exact h.trans hA hRS
  have hzU : ∀ R, R ∉ U → z₀ R = 0 := fun R hR =>
    by_contra fun h => hR ((hUd R).2 ⟨R, h, Or.inl rfl⟩)
  filter_upwards [tendsto_sum_shiftedPowerLimit hM h2 hMnn hρ hH hOL j z₀ hz r,
    (tendsto_div_powScale_growthLimit hM h2 hMnn hρ hH hOL j z₀ hz r).1,
      ae_generationVector_eq_zero_of_closed hM hUcl z₀ hzU]
    with ω hY hco hU0
  have hWC : ∀ C ∈ tops, Tendsto
      (fun n => ∑ R, (generationVector z₀ n ω R : ℝ) * γ C (r + (H - 1) * n) R / ρ ^ n) atTop
      (𝓝 (∑ R, (z₀ R : ℝ) * γ C (r + (H - 1) * 0) R +
        ∑' i, ∑ R, incrementVector M z₀ i ω R / ρ ^ (i + 1) * γ C (r + (H - 1) * (i + 1)) R)) :=
    fun C hC => tendsto_sum_mul_generationVector_growthLimit hMnn hρ0 (k := j + 2) (z₀ := z₀)
      (ω := ω) hco.2.1 hco.2.2
      (Γ := fun i R => γ C (r + (H - 1) * i) R) (fun i R hR => hΓ C hC i R (Nat.le_of_lt_succ hR))
      (B := ∑ t ∈ Finset.range H, ∑ R', |γ C t R'|)
          (fun i R hR => hbd C hC _ R (Nat.le_of_lt_succ hR))
  refine ⟨fun C hC => ?_, fun C hC hno => ?_, hWC, fun S => ?_⟩
  · refine ge_of_tendsto' (hWC C hC) fun n => Finset.sum_nonneg fun R _ => ?_
    by_cases hR : j + 2 ≤ ruleHeight (ρ⁻¹ • M) R
    · rw [hco.2.1 n R hR, Nat.cast_zero, zero_mul, zero_div]
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hγnn C hC _ R (by omega)))
          (pow_pos hρ0 n).le
  · refine tendsto_nhds_unique (hWC C hC) (tendsto_const_nhds.congr fun n => ?_)
    refine (Finset.sum_eq_zero fun R _ => ?_).symm
    by_cases hRU : R ∈ U
    · obtain ⟨R₀, hR₀, h⟩ := (hUd R).1 hRU
      have hg : γ C (r + (H - 1) * n) R = 0 := by
        obtain ⟨hR₀C, hR₀r⟩ := hno R₀ hR₀
        rcases h with rfl | h
        · exact hγ0 C hC _ R₀ hR₀C hR₀r
        · exact hγ0 C hC _ R (fun hRC => hR₀r R hRC h)
            fun c hc hRc => hR₀r c hc (h.trans hA hRc)
      rw [hg, mul_zero, zero_div]
    · rw [hU0 n R hRU, Nat.cast_zero, zero_mul, zero_div]
  · have hrew : ∀ n, ∑ R, (generationVector z₀ n ω R : ℝ) *
      shiftedPowerLimit M ρ H j r n R S / ρ ^ n =
        ∑ C ∈ tops, (∑ R, (generationVector z₀ n ω R : ℝ) *
          γ C (r + (H - 1) * n) R / ρ ^ n) * w C S :=
      fun n => by
        have h1 : ∀ R, (generationVector z₀ n ω R : ℝ) * shiftedPowerLimit M ρ H j r n R S / ρ ^ n =
            ∑ C ∈ tops, (generationVector z₀ n ω R : ℝ) *
              γ C (r + (H - 1) * n) R / ρ ^ n * w C S := fun R => by
          by_cases hR : j + 2 ≤ ruleHeight (ρ⁻¹ • M) R
          · rw [hco.2.1 n R hR, Nat.cast_zero]
            simp
          · rw [shiftedPowerLimit, hfac _ R (by omega) S, Finset.mul_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun C _ => by ring
        rw [Finset.sum_congr rfl fun R _ => h1 R, Finset.sum_comm]
        exact Finset.sum_congr rfl fun C _ => (Finset.sum_mul _ _ _).symm
    have h := tendsto_finsetSum tops fun C hC => (hWC C hC).mul_const (w C S)
    exact tendsto_nhds_unique ((hY S).congr fun n => hrew n) h

end MultitypeGaltonWatson
