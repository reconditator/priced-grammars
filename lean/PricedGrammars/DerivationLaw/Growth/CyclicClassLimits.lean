/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SingleStart
import PricedGrammars.DerivationLaw.Growth.GrowthAtEveryRule
import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans
import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet
import PricedGrammars.DerivationLaw.Growth.PowerLimitDecompositionPeriodic

/-!
# Generations along residue classes, over cyclic classes

The limits of the generations of a probabilistic polynomial system of radius at most `ρ`, `ρ > 1`,
when the critical classes of `ρ⁻¹ M` may be periodic. `H ≥ 1` is a common length of closed walks of
the rules of the critical classes. Along `n = H m + r`, the counts of generation `n` from a rule of
critical height `j + 1`, divided by `n ^ j ρ ^ n`, converge to a random combination of one vector
for each critical class of `(ρ⁻¹ M) ^ H` of height `j + 1`.

## Main results

* `exists_cyclicClass_limits`: the vectors, the random coefficients, the convergence almost surely
  and in mean square, the events on which a coefficient is nonzero, and the limits of the means.

## Modeling decisions

* The hypothesis on `H` is that every rule `c` of a critical class has `(M ^ H) c c > 0`.
* The vectors do not depend on the residue class; the coefficients do.
* Heights are critical heights for the matrix `ρ⁻¹ M`.

## Scope

* The statement is for one start rule at a time, and for `ρ > 1`.

## Tags

multitype branching process, period, cyclic class, growth
-/

@[expose] public section

open PricedGrammars.DepthTail Matrix Filter PricedGrammars MeasureTheory
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The generations along a residue class, at every rule.** Let `F` be a probabilistic polynomial
system with mean matrix `M` of radius at most `ρ`, `ρ > 1`, and `H ≥ 1` with `(M ^ H) c c > 0` at
every rule `c` of a critical class of `ρ⁻¹ M`. There are the critical classes `C` of `(ρ⁻¹ M) ^ H`
whose rules have critical height `j + 1` (the finset `tops`), and for each a nonnegative nonzero
vector `w C`, not random and the same for every residue. At a rule `R` of critical height `j + 1`
there are random coefficients `W r C` with the following properties.

* Along `n = H m + r`, almost surely `W r C ≥ 0`, `W r C = 0` when no walk from `R` reaches `C` in
  `k ≡ r` steps modulo `H`, and the counts of generation `n` divided by `n ^ j ρ ^ n` converge to
  `∑ C, W r C • w C`, also in mean square.
* Almost surely `W r C ≠ 0` exactly when every generation `n` holds a rule from which `C` is reached
  in `k` steps with `n + k ≡ r`; if `R` reaches `C` in such steps then `W r C` vanishes with
  probability below one.
* Almost surely the `W r C`, `r < H`, are not all zero exactly when every generation holds a rule of
  `C` or one that reaches `C`; if `R` lies in `C` or reaches it, they are all zero with probability
  below one.
* Each `W r C` is integrable, of positive mean if `R` reaches `C` in `k ≡ r` steps, and along
  `n = H m + r` the entries `(M ^ n) R S / (n ^ j ρ ^ n)` converge to `∑ C, E[W r C] w C S`. -/
theorem exists_cyclicClass_limits {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ)
    (hrad : F.meanMatrix.realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • F.meanMatrix) C →
      ∀ c ∈ C, 0 < (F.meanMatrix ^ H) c c) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • F.meanMatrix) ^ H) C ∧
        ∀ c ∈ C, ruleHeight (ρ⁻¹ • F.meanMatrix) c = j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      ∀ R, ruleHeight (ρ⁻¹ • F.meanMatrix) R = j + 1 →
        ∃ W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ,
          (∀ r : ℕ,
            (∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure,
              (∀ C ∈ tops, 0 ≤ W r C ω) ∧
              (∀ C ∈ tops, (¬ ∃ c ∈ C, ∃ k, k % H = r % H ∧
                  0 < ((ρ⁻¹ • F.meanMatrix) ^ k) R c) → W r C ω = 0) ∧
              ∀ S, Tendsto (fun m : ℕ =>
                (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
                  (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
                (𝓝 (∑ C ∈ tops, W r C ω * w C S))) ∧
            ∀ S, (∀ m : ℕ, Integrable (fun ω =>
                ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
                  (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) -
                  ∑ C ∈ tops, W r C ω * w C S) ^ 2) (offspringArrayLaw F.offspringMeasure)) ∧
              Tendsto (fun m : ℕ => ∫ ω,
                ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
                  (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) -
                  ∑ C ∈ tops, W r C ω * w C S) ^ 2
                ∂offspringArrayLaw F.offspringMeasure) atTop (𝓝 0)) ∧
          (∀ C ∈ tops, ∀ r : ℕ,
            {ω | W r C ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
              {ω | ∀ n, ∃ S, (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧
                  0 < ((ρ⁻¹ • F.meanMatrix) ^ k) S c) ∧
                generationVector (Pi.single R 1) n ω S ≠ 0} ∧
            ((∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • F.meanMatrix) ^ k) R c) →
              (offspringArrayLaw F.offspringMeasure).real {ω | W r C ω = 0} < 1)) ∧
          (∀ C ∈ tops,
            {ω | ∃ r < H, W r C ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
              {ω | ∀ n, ∃ S, (S ∈ C ∨ ∃ c ∈ C, (ρ⁻¹ • F.meanMatrix).Reachable S c) ∧
                generationVector (Pi.single R 1) n ω S ≠ 0} ∧
            ((R ∈ C ∨ ∃ c ∈ C, (ρ⁻¹ • F.meanMatrix).Reachable R c) →
              (offspringArrayLaw F.offspringMeasure).real {ω | ∀ r < H, W r C ω = 0} < 1)) ∧
          ∀ r : ℕ,
            (∀ C ∈ tops, Integrable (W r C) (offspringArrayLaw F.offspringMeasure) ∧
              ((∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • F.meanMatrix) ^ k) R c) →
                0 < ∫ ω, W r C ω ∂offspringArrayLaw F.offspringMeasure)) ∧
            ∀ S, Tendsto (fun m : ℕ => (F.meanMatrix ^ (H * m + r)) R S /
                (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
              (𝓝 (∑ C ∈ tops,
                (∫ ω, W r C ω ∂offspringArrayLaw F.offspringMeasure) * w C S)) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMnn := F.meanMatrix_nonneg
  have hM := F.hasMeanMatrix_offspringMeasure
  have h2 := F.lintegral_sq_offspringMeasure_ne_top
  have hA := inv_smul_apply_nonneg hMnn hρ0
  have hOL := hasPowerLimitsMod_inv_smul_of_loop hMnn hρ0 hrad hH hloop
  obtain ⟨tops, γ, w, htops, hw, hγnn, hstepM, hper, hγ0, hγex, hγiff, hfac, hall⟩ :=
    exists_growthLimit_eq_sum_residue hM h2 hMnn hρ hrad hH hloop j
  refine ⟨tops, w, fun C => (htops C).trans
    ⟨fun h => ⟨h.1, fun c hc => le_antisymm (h.2 c hc).2 (h.2 c hc).1⟩,
      fun h => ⟨h.1, fun c hc => ⟨(h.2 c hc).ge, (h.2 c hc).le⟩⟩⟩, hw, fun R hR => ?_⟩
  have hz := single_apply_eq_zero_of_add_one_le_ruleHeight hR
  have hRd : ruleHeight (ρ⁻¹ • F.meanMatrix) R ≤ j + 1 := hR.le
  obtain ⟨W, hW⟩ := hall (Pi.single R 1) hz
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ T, T ∈ U ↔ ruleHeight (ρ⁻¹ • F.meanMatrix) T ≤ j + 1 :=
    ⟨{T | ruleHeight (ρ⁻¹ • F.meanMatrix) T ≤ j + 1}, fun _ => Iff.rfl⟩
  have hcl : ∀ T ∈ U, ∀ S, S ∉ U → F.meanMatrix T S = 0 := fun T hT S hS =>
    apply_eq_zero_of_ruleHeight_lt (k := j + 2) hMnn hρ0 (Nat.lt_succ_of_le ((hU T).1 hT))
      (by have := mt (hU S).2 hS; omega)
  have hzU : ∀ T, T ∉ U → (Pi.single R 1 : V → ℕ) T = 0 := fun T hT =>
    hz T (by have := mt (hU T).2 hT; omega)
  have hcore := (tendsto_div_powScale_growthLimit hM h2 hMnn hρ hH hOL j (Pi.single R 1) hz 0).1
  -- the sum of the coefficients over a period
  have hvpos : ∀ C ∈ tops, ∀ T, ruleHeight (ρ⁻¹ • F.meanMatrix) T ≤ j + 1 →
      (0 < ∑ t ∈ Finset.range H, γ C t T ↔
        T ∈ C ∨ ∃ c ∈ C, (ρ⁻¹ • F.meanMatrix).Reachable T c) :=
    fun C hC T hT => by
      refine ⟨fun hpos => ?_, fun h => ?_⟩
      · by_contra hcon
        rw [not_or] at hcon
        exact (ne_of_gt hpos) (Finset.sum_eq_zero fun t _ =>
          hγ0 C hC t T hcon.1 fun c hc hr => hcon.2 ⟨c, hc, hr⟩)
      · obtain ⟨t, ht⟩ := hγex C hC T hT h
        have hp : Function.Periodic (fun s => γ C s T) H := fun s => hper C hC s T hT
        rw [← show γ C (t % H) T = γ C t T from hp.map_mod_nat t] at ht
        exact lt_of_lt_of_le ht (Finset.single_le_sum (f := fun t => γ C t T)
          (fun t _ => hγnn C hC t T hT) (Finset.mem_range.2 (Nat.mod_lt _ hH)))
  have hzs := fun C (hC : C ∈ tops) =>
    exists_lt_limit_ne_zero_ae_eq_of_periodic (F := F) hρ (g := γ C) (U := U)
      (fun t T hT => hγnn C hC t T ((hU T).1 hT)) hcl (fun t T _ => hstepM C t T)
      (fun t T hT => hper C hC t T ((hU T).1 hT)) (Pi.single R 1) hzU (W := fun r => W r C)
      (fun r _ => by
        filter_upwards [hW r] with ω h
        exact h.2.2.1 C hC)
  -- the zero set of each coefficient: the vectors turn with the generation
  have hH1 : H - 1 + 1 = H := Nat.sub_add_cancel hH
  have hres : ∀ r n k : ℕ, (k % H = (r + (H - 1) * n) % H ↔ (n + k) % H = r % H) :=
    fun r n k => by
      have e : r + (H - 1) * n + n = r + H * n := by
        calc r + (H - 1) * n + n = r + (H - 1 + 1) * n := by ring
          _ = r + H * n := by rw [hH1]
      constructor
      · intro h
        have h1 : (k + n) % H = (r + (H - 1) * n + n) % H := Nat.ModEq.add_right n h
        rw [e, Nat.add_mul_mod_self_left] at h1
        rw [Nat.add_comm]
        exact h1
      · intro h
        refine Nat.ModEq.add_right_cancel' n ?_
        change (k + n) % H = (r + (H - 1) * n + n) % H
        rw [e, Nat.add_mul_mod_self_left, Nat.add_comm]
        exact h
  have hstepg : ∀ C ∈ tops, ∀ (r t : ℕ), ∀ T ∈ U,
      ∑ S, F.meanMatrix T S * γ C (r + (H - 1) * (t + 1)) S = ρ * γ C (r + (H - 1) * t) T :=
    fun C hC r t T hT => by
    rw [hstepM C _ T]
    have e : r + (H - 1) * (t + 1) + 1 = r + (H - 1) * t + H := by
      calc r + (H - 1) * (t + 1) + 1 = r + (H - 1) * t + (H - 1 + 1) := by ring
        _ = r + (H - 1) * t + H := by rw [hH1]
    rw [e, hper C hC _ T ((hU T).1 hT)]
  have hturn : ∀ C ∈ tops, ∀ r : ℕ,
      {ω | W r C ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
        {ω | ∀ n, ∃ S, S ∈ U ∧ 0 < γ C (r + (H - 1) * n) S ∧
          generationVector (Pi.single R 1) n ω S ≠ 0} ∧
      ((∃ R', R' ∈ U ∧ 0 < γ C (r + (H - 1) * 0) R' ∧ (Pi.single R 1 : V → ℕ) R' ≠ 0) →
        (offspringArrayLaw F.offspringMeasure).real {ω | W r C ω = 0} < 1) := fun C hC r =>
    limit_ne_zero_ae_eq_of_periodic (F := F) hρ hH (g := fun n => γ C (r + (H - 1) * n)) (U := U)
      (fun t T hT => hγnn C hC _ T ((hU T).1 hT)) hcl (hstepg C hC r)
      (fun t T hT => by
        show γ C (r + (H - 1) * (t + H)) T = γ C (r + (H - 1) * t) T
        have e : r + (H - 1) * (t + H) = r + (H - 1) * t + H * (H - 1) := by ring
        have hp : Function.Periodic (fun s => γ C s T) H := fun s => hper C hC s T ((hU T).1 hT)
        rw [e, Nat.mul_comm H]
        exact hp.nat_mul _ _)
      (Pi.single R 1) hzU (W := W r C)
      (by
        filter_upwards [hW r] with ω h
        exact h.2.2.1 C hC)
  have hfinal : ∀ C ∈ tops, ∀ r : ℕ,
      {ω | W r C ω ≠ 0} =ᵐ[offspringArrayLaw F.offspringMeasure]
        {ω | ∀ n, ∃ S, (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧
            0 < ((ρ⁻¹ • F.meanMatrix) ^ k) S c) ∧
          generationVector (Pi.single R 1) n ω S ≠ 0} ∧
      ((∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • F.meanMatrix) ^ k) R c) →
        (offspringArrayLaw F.offspringMeasure).real {ω | W r C ω = 0} < 1) := fun C hC r => by
    obtain ⟨h1, h2⟩ := hturn C hC r
    refine ⟨h1.trans ?_, fun ⟨c, hc, k, hk, hpc⟩ => h2 ⟨R, (hU R).2 hRd, ?_, ?_⟩⟩
    · filter_upwards [hcore] with ω hco
      refine propext (forall_congr' fun n =>
        ⟨fun ⟨S, hSU, hpos, hne⟩ => ?_, fun ⟨S, ⟨c, hc, k, hk, hpc⟩, hne⟩ => ?_⟩)
      · obtain ⟨c, hc, k, hk, hpc⟩ := (hγiff C hC _ S ((hU S).1 hSU)).1 hpos
        exact ⟨S, ⟨c, hc, k, (hres r n k).1 hk, hpc⟩, hne⟩
      · have hSd : ruleHeight (ρ⁻¹ • F.meanMatrix) S ≤ j + 1 := by
          by_contra hd
          exact hne (hco.2.1 n S (by omega))
        exact ⟨S, (hU S).2 hSd,
          (hγiff C hC _ S hSd).2 ⟨c, hc, k, (hres r n k).2 hk, hpc⟩, hne⟩
    · refine (hγiff C hC _ R hRd).2 ⟨c, hc, k, ?_, hpc⟩
      rw [Nat.mul_zero, Nat.add_zero]
      exact hk
    · rw [Pi.single_eq_same]
      exact one_ne_zero
  have hphase : ∀ r : ℕ, ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ C, C ∈ tops →
      (¬ ∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • F.meanMatrix) ^ k) R c) →
      W r C ω = 0 := fun r => by
    rw [ae_all_iff]
    intro C
    by_cases hC : C ∈ tops
    · filter_upwards [(hfinal C hC r).1] with ω h _ hno
      by_contra hne
      have hall' : ∀ n, ∃ S, (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧
          0 < ((ρ⁻¹ • F.meanMatrix) ^ k) S c) ∧
          generationVector (Pi.single R 1) n ω S ≠ 0 := Eq.mp h hne
      obtain ⟨S, ⟨c, hc, k, hk, hpc⟩, hS⟩ := hall' 0
      have hSR : S = R := by
        by_contra hSR
        refine hS ?_
        rw [generationVector_zero]
        exact Pi.single_eq_of_ne hSR 1
      rw [Nat.zero_add] at hk
      exact hno ⟨c, hc, k, hk, hSR ▸ hpc⟩
    · exact ae_of_all _ fun ω hC' => absurd hC' hC
  -- the means of the coefficients
  have hWi : ∀ C ∈ tops, ∀ r : ℕ, Integrable (W r C) (offspringArrayLaw F.offspringMeasure) ∧
      ∫ ω, W r C ω ∂offspringArrayLaw F.offspringMeasure ≤ γ C r R := fun C hC r => by
    have h := integral_limit_le hM hρ0 (U := U) (g := fun n => γ C (r + (H - 1) * n))
      (fun t T hT => hγnn C hC _ T ((hU T).1 hT)) hcl (hstepg C hC r)
      (Pi.single R 1) hzU (W := W r C)
      (by
        filter_upwards [hW r] with ω h
        exact h.2.2.1 C hC)
    simp only [Finset.sum_natCast_single_mul, Nat.mul_zero, Nat.add_zero] at h
    exact h
  have hmeanW : ∀ C ∈ tops, ∀ r : ℕ,
      ∫ ω, W r C ω ∂offspringArrayLaw F.offspringMeasure = γ C r R := fun C hC r =>
    integral_eq_of_sum_mul_eq
      (L := fun ω S => growthLimit F.meanMatrix ρ H j r (Pi.single R 1) ω S) hw
      (fun C hC => hWi C hC r)
      (fun S => by rw [(hasGrowthAt hρ hH hOL hR r).mean S, hfac r R hRd S])
      (by
        filter_upwards [hW r] with ω h
        exact h.2.2.2) C hC
  refine ⟨W, fun r => ⟨?_, fun S => ?_⟩, hfinal, fun C hC => ⟨?_, fun hRC => ?_⟩,
    fun r => ⟨fun C hC => ⟨(hWi C hC r).1, fun hph => ?_⟩, fun S => ?_⟩⟩
  · filter_upwards [hW r, (hasGrowthAt hρ hH hOL hR r).ae, hphase r] with ω h h1 hp
    refine ⟨h.1, fun C hC hno => hp C hC hno, fun S => ?_⟩
    rw [← h.2.2.2 S]
    exact h1 S
  · refine ⟨fun m => ((hasGrowthAt hρ hH hOL hR r).l2_integrable S m).congr ?_,
      ((hasGrowthAt hρ hH hOL hR r).l2 S).congr fun m => integral_congr_ae ?_⟩
    · filter_upwards [hW r] with ω h
      simp only [h.2.2.2 S]
    · filter_upwards [hW r] with ω h
      simp only [h.2.2.2 S]
  · refine (hzs C hC).1.trans ?_
    filter_upwards [hcore] with ω hco
    refine propext ⟨fun h n => ?_, fun h n => ?_⟩
    · obtain ⟨S, hSU, hS, hne⟩ := h n
      exact ⟨S, (hvpos C hC S ((hU S).1 hSU)).1 hS, hne⟩
    · obtain ⟨S, hS, hne⟩ := h n
      have hSd : ruleHeight (ρ⁻¹ • F.meanMatrix) S ≤ j + 1 := by
        by_contra hd
        exact hne (hco.2.1 n S (by omega))
      exact ⟨S, (hU S).2 hSd, (hvpos C hC S hSd).2 hS, hne⟩
  · refine (hzs C hC).2 ⟨R, (hU R).2 hRd, (hvpos C hC R hRd).2 hRC, ?_⟩
    rw [Pi.single_eq_same]
    exact one_ne_zero
  · rw [hmeanW C hC r]
    exact (hγiff C hC r R hRd).2 hph
  · have h := (hasGrowthAt hρ hH hOL hR r).means S
    rw [hfac r R hRd S] at h
    have e : ∑ C ∈ tops, (∫ ω, W r C ω ∂offspringArrayLaw F.offspringMeasure) * w C S =
        ∑ C ∈ tops, γ C r R * w C S := Finset.sum_congr rfl fun C hC => by rw [hmeanW C hC r]
    rw [e]
    exact h

end MultitypeGaltonWatson
