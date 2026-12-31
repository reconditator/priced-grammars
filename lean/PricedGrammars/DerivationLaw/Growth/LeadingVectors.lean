/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.StopOutsideProcess
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
import PricedGrammars.DerivationLaw.Growth.CyclicClassVectors
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple

/-!
# The vectors and the limits of a rule at its own rate: the statements

`M` is a nonnegative matrix on finitely many rules and `R` a rule of own rate `r_R` and own height
`d`, the greatest number of leading classes on a chain going down from `R`. This module states what
the limits are of a process of generations `Z_n` from `R` with mean matrix `M` at the order
`n ^ (d - 1) r_R ^ n`, along the residue classes modulo a common multiple `H` of the periods of the
leading classes, and proves the part that concerns the matrix: the vectors of the limits.

## Main definitions

* `IsLeadingVectorFamily` — what the vectors are, one for each cyclic class of a leading
  class that starts a chain of `d`.
* `HasLeadingLimits` — the limits as combinations of these vectors, with random factors.
* `HasOwnRateDirection` — the limit is a random multiple of one vector.

## Main results

* `isLeadingVectorFamily` — the vectors of the growth statement
  `HasCyclicClassLimitsAt` on the rules reached from `R` form such a family.

## Modeling decisions

* The process is `generationVector (Pi.single R 1)` on an array of independent offspring draws.
* The order is written `n ^ (ownHeight M R - 1) * ownRate M R ^ n`; the own height is at least one
  when the own rate is positive (`one_le_ownHeight`).
* A walk of length zero from a rule to itself counts: a rule of the class `C` is a rule from which
  `C` is reached in no steps.
* In the uniqueness of the vectors at `d = 1` the rules below the cyclic class `C` are those reached
  from `C` in a number of steps that `H` divides.

## Scope

* The two structures on the process are statements; this module does not prove that they hold.

## Tags

nonnegative matrix, left eigenvector, leading class, period, growth rate
-/

@[expose] public section

open Matrix Filter PricedGrammars MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The statements -/

/-- **The vectors of the cyclic classes.** For a matrix `M`, a period `H` and a rule `R` of own rate
`r_R` and own height `d`, the vectors `w C`, one for each cyclic class `C` of a leading class that
starts a chain of `d`. -/
structure IsLeadingVectorFamily (M : Matrix V V ℝ) (H : ℕ) (R : V) (w : Set V → V → ℝ) :
    Prop where
  /-- The vectors have no negative entry. -/
  nonneg : ∀ C, IsLeadingCyclicClass M H R C → ∀ S, 0 ≤ w C S
  /-- No vector is zero. -/
  ne_zero : ∀ C, IsLeadingCyclicClass M H R C → w C ≠ 0
  /-- `w C M ^ H = r_R ^ H w C`. -/
  vecMul_pow : ∀ C, IsLeadingCyclicClass M H R C → w C ᵥ* M ^ H = ownRate M R ^ H • w C
  /-- From every rule `c` of `C`: the entry at `S` is positive exactly when some walk from `c` to
  `S`, of a length that `H` divides, meets `d` leading classes. -/
  pos_iff : ∀ C, IsLeadingCyclicClass M H R C → ∀ c ∈ C, ∀ S, 0 < w C S ↔
    ∃ n, H ∣ n ∧ HasClassWalk ((ownRate M R)⁻¹ • M) (ownHeight M R) n c S
  /-- In `i` steps `C` reaches exactly one cyclic class, and `w C M ^ i` is a positive multiple of
  its vector. -/
  exists_vecMul_pow : ∀ C, IsLeadingCyclicClass M H R C → ∀ i : ℕ,
    ∃ C₁, IsLeadingCyclicClass M H R C₁ ∧ (∃ c ∈ C, ∃ c₁ ∈ C₁, 0 < (M ^ i) c c₁) ∧
      (∀ C₂, IsLeadingCyclicClass M H R C₂ → (∃ c ∈ C, ∃ c₂ ∈ C₂, 0 < (M ^ i) c c₂) → C₂ = C₁) ∧
      ∃ b : ℝ, 0 < b ∧ w C ᵥ* M ^ i = b • w C₁
  /-- At `d = 1` a vector carried by `C` and the rules that `C` reaches in a number of steps that
  `H` divides, and multiplied by `r_R ^ H` under `M ^ H`, is a multiple of `w C`. -/
  eq_smul_of_vecMul_pow : ownHeight M R = 1 → ∀ C, IsLeadingCyclicClass M H R C → ∀ x : V → ℝ,
    (∀ T, x T ≠ 0 → T ∈ C ∨ ∃ c ∈ C, (M ^ H).Reachable c T) →
    x ᵥ* M ^ H = ownRate M R ^ H • x → ∃ t : ℝ, x = t • w C
  /-- At `d ≥ 2` the vector `w C` is zero on `C`. -/
  eq_zero_of_mem : 1 < ownHeight M R → ∀ C, IsLeadingCyclicClass M H R C → ∀ S ∈ C, w C S = 0

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limits of the generations of `R` at its own rate** `r_R`, along the residue classes modulo
`H`, for offspring laws `μ`, a matrix `M`, vectors `w C` and random factors `W r C`, one for each
residue `r` and each cyclic class `C` of a leading class that starts a chain of `d`, `d` the own
height of `R`. -/
structure HasLeadingLimits (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]
    (M : Matrix V V ℝ) (H : ℕ) (R : V) (w : Set V → V → ℝ)
    (W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ) : Prop where
  /-- The factors are almost surely not negative. -/
  ae_nonneg : ∀ r C, IsLeadingCyclicClass M H R C → ∀ᵐ ω ∂offspringArrayLaw μ, 0 ≤ W r C ω
  /-- The factors are integrable. -/
  integrable : ∀ r C, IsLeadingCyclicClass M H R C → Integrable (W r C) (offspringArrayLaw μ)
  /-- Along `n = H m + r`, almost surely, the counts divided by `n ^ (d - 1) r_R ^ n` converge to
  the sum of the vectors with their factors. -/
  ae_tendsto : ∀ r : ℕ, ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, Tendsto (fun m : ℕ =>
    (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
      (((H * m + r : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ (H * m + r))) atTop
    (𝓝 (∑ C ∈ leadingCyclicClasses M H R, W r C ω * w C S))
  /-- The squared differences to the limit are integrable. -/
  integrable_sq : ∀ r S, ∀ m : ℕ, Integrable (fun ω =>
    ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
      (((H * m + r : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ (H * m + r)) -
      ∑ C ∈ leadingCyclicClasses M H R, W r C ω * w C S) ^ 2) (offspringArrayLaw μ)
  /-- The convergence holds in mean square. -/
  tendsto_sq : ∀ r S, Tendsto (fun m : ℕ => ∫ ω,
    ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
      (((H * m + r : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ (H * m + r)) -
      ∑ C ∈ leadingCyclicClasses M H R, W r C ω * w C S) ^ 2 ∂offspringArrayLaw μ) atTop (𝓝 0)
  /-- Almost surely `W r C` is positive exactly when every generation `n` holds a rule from which
  `C` is reached in some number `k` of steps with `n + k ≡ r` modulo `H`. -/
  pos_ae_eq : ∀ r C, IsLeadingCyclicClass M H R C →
    {ω | 0 < W r C ω} =ᵐ[offspringArrayLaw μ]
      {ω | ∀ n, ∃ S, (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧ 0 < (M ^ k) S c) ∧
        generationVector (Pi.single R 1) n ω S ≠ 0}
  /-- `W r C` has positive mean when `R` reaches `C` in some number of steps `≡ r` modulo `H`. -/
  integral_pos : ∀ r C, IsLeadingCyclicClass M H R C →
    (∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (M ^ k) R c) → 0 < ∫ ω, W r C ω ∂offspringArrayLaw μ
  /-- Otherwise `W r C` is almost surely zero. -/
  ae_eq_zero : ∀ r C, IsLeadingCyclicClass M H R C →
    (¬ ∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (M ^ k) R c) → ∀ᵐ ω ∂offspringArrayLaw μ, W r C ω = 0
  /-- For every residue `r` the rule `R` reaches one of the cyclic classes `C` in some number of
steps `≡ r` modulo `H`, so that some factor has positive mean. -/
  exists_reached : ∀ r : ℕ, ∃ C, IsLeadingCyclicClass M H R C ∧
    ∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (M ^ k) R c
  /-- Almost surely the limit is not the zero vector exactly when every generation holds a rule with
  a chain of `d` leading classes going down from it. -/
  limit_ne_zero_ae_eq : ∀ r : ℕ,
    {ω | ∃ S, ∑ C ∈ leadingCyclicClasses M H R, W r C ω * w C S ≠ 0} =ᵐ[offspringArrayLaw μ]
      {ω | ∀ n, ∃ S, ownHeight M R ≤ ruleHeight ((ownRate M R)⁻¹ • M) S ∧
        generationVector (Pi.single R 1) n ω S ≠ 0}

/-- **One direction at the own rate of `R`, along the generations `φ m`**, for offspring laws `μ`
and a matrix `M`: the counts of generation `n = φ m` of the process from one `R`, divided by
`n ^ (d - 1) r_R ^ n`, `r_R` the own rate and `d` the own height of `R`, converge to the random
multiple `W` of one vector `u`. -/
structure HasOwnRateDirection (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]
    (M : Matrix V V ℝ) (R : V) (φ : ℕ → ℕ) (u : V → ℝ) (W : (ℕ → V × ℕ → V → ℕ) → ℝ) :
    Prop where
  /-- The factor is almost surely not negative. -/
  ae_nonneg : ∀ᵐ ω ∂offspringArrayLaw μ, 0 ≤ W ω
  /-- The factor is integrable. -/
  integrable : Integrable W (offspringArrayLaw μ)
  /-- The factor has positive mean. -/
  integral_pos : 0 < ∫ ω, W ω ∂offspringArrayLaw μ
  /-- The counts converge almost surely. -/
  ae_tendsto : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, Tendsto (fun m : ℕ =>
    (generationVector (Pi.single R 1) (φ m) ω S : ℝ) /
      (((φ m : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ φ m)) atTop (𝓝 (W ω * u S))
  /-- The squared differences to the limit are integrable. -/
  integrable_sq : ∀ S, ∀ m : ℕ, Integrable (fun ω =>
    ((generationVector (Pi.single R 1) (φ m) ω S : ℝ) /
      (((φ m : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ φ m) - W ω * u S) ^ 2)
    (offspringArrayLaw μ)
  /-- The counts converge in mean square. -/
  tendsto_sq : ∀ S, Tendsto (fun m : ℕ => ∫ ω,
    ((generationVector (Pi.single R 1) (φ m) ω S : ℝ) /
      (((φ m : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ φ m) - W ω * u S) ^ 2
    ∂offspringArrayLaw μ) atTop (𝓝 0)
  /-- Almost surely the factor is positive exactly when every generation holds a rule with a chain
  of `d` leading classes going down from it. -/
  pos_ae_eq : {ω | 0 < W ω} =ᵐ[offspringArrayLaw μ]
    {ω | ∀ n, ∃ S, ownHeight M R ≤ ruleHeight ((ownRate M R)⁻¹ • M) S ∧
      generationVector (Pi.single R 1) n ω S ≠ 0}

/-- **The vectors of the growth statement are the vectors of the cyclic classes.** Here `M` is
nonnegative, `R` has positive own rate and own height `j + 1`, `H ≥ 1` is a common multiple of the
periods of its leading classes, the vectors are nonnegative and nonzero, and the growth statement
(`HasCyclicClassLimitsAt`) holds for them on the matrix cut down to the rules reached, at each of
those of critical height `j + 1`. -/
theorem HasCyclicClassLimitsAt.isLeadingVectorFamily {μ : V → Measure (V → ℕ)}
    {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {R : V}
    (hr : 0 < ownRate M R) {H j : ℕ} (hH : 0 < H) (hj : ownHeight M R = j + 1)
    (hP : IsLeadingPeriodMultiple M R H) {w : Set V → V → ℝ}
    (hw : ∀ C ∈ leadingCyclicClasses M H R, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S)
    (hT : ∀ S ∈ M.reachFinset R, ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) S = j + 1 →
      HasCyclicClassLimitsAt μ (reachedMatrix M R) (ownRate M R) H j (leadingCyclicClasses M H R) w
        S) :
    IsLeadingVectorFamily M H R w := by
  have hB : ∀ i j, 0 ≤ reachedMatrix M R i j := rowsOn_nonneg hM _
  have hA := inv_smul_apply_nonneg hB hr
  have hrad := spectralRadius_inv_smul_le_one hB hr le_rfl
  have hP' := (isLeadingPeriodMultiple_iff hM hr hH).1 hP
  have htops : ∀ C, C ∈ leadingCyclicClasses M H R ↔
      (DepthTail.IsCriticalClass (((ownRate M R)⁻¹ • reachedMatrix M R) ^ H) C ∧
        ∀ c ∈ C, ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) c = j + 1) := fun C => by
    rw [mem_leadingCyclicClasses, isLeadingCyclicClass_iff hM hr hH, hj]
  have hmem : ∀ C, IsLeadingCyclicClass M H R C → C ∈ leadingCyclicClasses M H R :=
    fun C hC => mem_leadingCyclicClasses.2 hC
  have hTC : ∀ C, IsLeadingCyclicClass M H R C → ∀ c ∈ C,
      HasCyclicClassLimitsAt μ (reachedMatrix M R) (ownRate M R) H j (leadingCyclicClasses M H R) w
        c :=
    fun C hC c hc => hT c (Finset.mem_coe.1 (hC.subset hM hc)) (((htops C).1 (hmem C hC)).2 c hc)
  have hv : ∀ C, IsLeadingCyclicClass M H R C →
      IsCyclicClassVector ((ownRate M R)⁻¹ • reachedMatrix M R) H j C (w C) := fun C hC =>
    isCyclicClassVector hB hr le_rfl hH hP' htops (hmem C hC) (hTC C hC)
  have hpos : ∀ C, IsLeadingCyclicClass M H R C → ∀ c ∈ C, ∀ S, 0 < w C S ↔
      ∃ n, H ∣ n ∧ HasClassWalk ((ownRate M R)⁻¹ • M) (ownHeight M R) n c S := fun C hC c hc S => by
    rw [(hv C hC).pos_iff hA hrad hH hP' hc (((htops C).1 (hmem C hC)).2 c hc) S, hj]
    exact exists_congr fun n => and_congr_right fun _ =>
      hasClassWalk_smul_reachedMatrix_iff hM hr (Finset.mem_coe.1 (hC.subset hM hc)) _ n S
  have hsupp : ∀ C, IsLeadingCyclicClass M H R C → ∀ S, w C S ≠ 0 → S ∈ M.reachFinset R :=
    fun C hC S hS => by
      obtain ⟨c, hc⟩ := hC.1.nonempty
      obtain ⟨n, -, hn⟩ := (hpos C hC c hc S).1 (((hw C (hmem C hC)).1 S).lt_of_ne hS.symm)
      have h1 := hn.pow_pos (inv_smul_apply_nonneg hM hr)
      rw [inv_smul_pow_apply, div_pos_iff_of_pos_right (pow_pos hr n)] at h1
      exact mem_reachFinset_of_pow_pos hM (Finset.mem_coe.1 (hC.subset hM hc)) h1
  refine ⟨fun C hC => (hw C (hmem C hC)).1, fun C hC h0 => ?_, fun C hC => ?_, hpos,
    fun C hC i => ?_, fun h1 C hC x hx hfix => ?_, fun h1 C hC S hS => ?_⟩
  · have h := (hw C (hmem C hC)).2
    rw [h0] at h
    simp at h
  · rw [vecMul_pow_eq_smul_reachedMatrix hM hr (hsupp C hC) H]
    have hCc := (htops C).1 (hmem C hC)
    rw [(hv C hC).vecMul_pow hA hrad hH hP' hCc.1.1.nonempty hCc.2]
  · obtain ⟨c, hc⟩ := hC.1.nonempty
    have hcU := Finset.mem_coe.1 (hC.subset hM hc)
    have hCc := (htops C).1 (hmem C hC)
    obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hCc.1
    obtain ⟨C₁, hC₁, ⟨c₁, hc₁, k, hk, hp⟩, huniq⟩ :=
      exists_unique_cyclicClass_residue_pow hA hrad hH htops hD (hsub hc) (hCc.2 c hc) i
    -- the endpoint after exactly `i` steps
    obtain ⟨x, hxD, hpx⟩ := IsClass.exists_pow_pos_of_mem hA hD.1 (hsub hc) i
    obtain ⟨C', hC', hxC', hsub'⟩ := exists_isCriticalClass_pow hA hrad hH hD hxD
    have hxh : ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) x = j + 1 := by
      rw [← hCc.2 c hc]
      exact le_antisymm (ruleHeight_le_of_reachable hA (hD.1.connected c (hsub hc) x hxD))
        (ruleHeight_le_of_reachable hA (hD.1.connected x hxD c (hsub hc)))
    have hC'm : C' ∈ leadingCyclicClasses M H R := (htops C').2 ⟨hC', fun y hy => by
      rw [← hxh]
      exact le_antisymm (ruleHeight_le_of_reachable hA (hD.1.connected x hxD y (hsub' hy)))
        (ruleHeight_le_of_reachable hA (hD.1.connected y (hsub' hy) x hxD))⟩
    have hCC : C' = C₁ := huniq C' hC'm ⟨x, hxC', i, rfl, hpx⟩
    subst hCC
    refine ⟨C', mem_leadingCyclicClasses.1 hC₁, ⟨c, hc, x, hxC',
      (smul_reachedMatrix_pow_pos_iff hM hr hcU i x).1 hpx⟩, fun C₂ hC₂ => ?_, ?_⟩
    · rintro ⟨a, ha, c₂, hc₂, hp₂⟩
      -- go from `c` to `a` in a multiple of `H` steps first
      obtain ⟨t, -, ht⟩ := hCc.1.1.connected c hc a ha
      rw [← pow_mul] at ht
      refine huniq C₂ (hmem C₂ hC₂) ⟨c₂, hc₂, H * t + i, Nat.mul_add_mod H t i,
        Matrix.pow_add_apply_pos hA ht
          ((smul_reachedMatrix_pow_pos_iff hM hr (Finset.mem_coe.1 (hC.subset hM ha)) i c₂).2 hp₂)⟩
    · obtain ⟨b, hb, hbw⟩ := exists_vecMul_pow_eq hB hr le_rfl hH hP' htops (hmem C hC)
        (hTC C hC) hC₁ (r := i) ⟨c, hc, x, hxC', i, rfl, hpx⟩
      refine ⟨ownRate M R ^ i * b, mul_pos (pow_pos hr i) hb, ?_⟩
      rw [vecMul_pow_eq_smul_reachedMatrix hM hr (hsupp C hC) i, hbw, smul_smul]
  · have hj0 : j = 0 := by omega
    subst hj0
    have hCc := (htops C).1 (hmem C hC)
    have hxU : ∀ T, x T ≠ 0 → T ∈ M.reachFinset R := fun T hT' => by
      rcases hx T hT' with h | ⟨c, hc, k, -, hk⟩
      · exact Finset.mem_coe.1 (hC.subset hM h)
      · rw [← pow_mul] at hk
        exact mem_reachFinset_of_pow_pos hM (Finset.mem_coe.1 (hC.subset hM hc)) hk
    refine (hv C hC).eq_smul_of_fixed hA hrad hH hP' hCc.1 hCc.2 (fun T hT' => ?_) ?_
    · refine (hx T hT').imp_right fun ⟨c, hc, k, hk0, hk⟩ => ⟨c, hc, k, hk0, ?_⟩
      rw [← pow_mul] at hk ⊢
      exact (smul_reachedMatrix_pow_pos_iff hM hr (Finset.mem_coe.1 (hC.subset hM hc)) _ T).2 hk
    · rw [vecMul_pow_eq_smul_reachedMatrix hM hr hxU H] at hfix
      exact smul_right_injective _ (pow_pos hr H).ne' hfix
  · have hCc := (htops C).1 (hmem C hC)
    exact (hv C hC).eq_zero_of_mem (by omega) hA hrad hH hP' hCc.1 hCc.2 hS

end MultitypeGaltonWatson
