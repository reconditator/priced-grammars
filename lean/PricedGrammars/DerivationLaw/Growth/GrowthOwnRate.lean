/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Growth.LeadingVectors
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.BlockProcess
import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple

/-!
# The growth of the generations of a rule at its own rate

`Q` is a proper law on a grammar with mean matrix `M`, and `R` a rule whose own rate `r_R`, the
radius of the block of `M` on `R` and the rules it reaches, is above one. Let `d ≥ 1` be the
greatest number of leading classes on a chain going down from `R`, and `H ≥ 1` a common multiple of
the periods of the leading classes. This module proves the growth of the generations `Z_n` from
`R`: divided by `n ^ (d - 1) r_R ^ n` they converge, along each residue class modulo `H`, to a
random combination of vectors that do not depend on the run, one for each cyclic class of a leading
class that starts a chain of `d`.

## Main results

* `exists_leadingLimits` — the vectors and the limits, at every rule of own rate above
  one.
* `exists_hasOwnRateDirection_of_mem` — at a rule of a leading class the limit along each
  residue class is a random multiple of one of the vectors.
* `exists_hasOwnRateDirection_of_aperiodic` — when the leading classes are aperiodic and
  only one of them starts a chain of `d`, the limit along all generations is a random multiple of
  one vector.
* `ae_exists_tendsto_div_ownRate_pow_iff` — over `r_R ^ n` alone the counts converge
  almost surely along each residue class modulo `H` exactly when `d = 1`.

## Modeling decisions

* The process is `generationVector (Pi.single R 1)` on the offspring laws of the grammar: one `R`,
  every rule rewritten by an independent draw from its row.
* What the vectors are is `IsLeadingVectorFamily`, what the limits are `HasLeadingLimits`, and
  `HasOwnRateDirection` says that the limit is a random multiple of one vector.

## Scope

* Nothing is asked of the mean matrix but the own rate of `R`; the other rules may have any rate.

## Tags

branching process, growth rate, leading class, period, direction
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory PricedGrammars.DepthTail MultitypeGaltonWatson
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limits of the generations at the own rate of a rule** (system form): when the own rate of
`R` is above one and `H ≥ 1` is a common multiple of the periods of its leading classes, there are
vectors as in `IsLeadingVectorFamily` and random factors as in `HasLeadingLimits`. Here the system
is probabilistic. -/
theorem exists_leadingLimits {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {R : V}
    (hr : 1 < ownRate F.meanMatrix R) {H : ℕ} (hH : 0 < H)
    (hP : IsLeadingPeriodMultiple F.meanMatrix R H) :
    ∃ (w : Set V → V → ℝ) (W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ),
      IsLeadingVectorFamily F.meanMatrix H R w ∧
        HasLeadingLimits F.offspringMeasure F.meanMatrix H R w W := by
  have hM := F.meanMatrix_nonneg
  have hr0 : 0 < ownRate F.meanMatrix R := one_pos.trans hr
  have hB : ∀ i j, 0 ≤ reachedMatrix F.meanMatrix R i j := rowsOn_nonneg hM _
  have hA := inv_smul_apply_nonneg hB hr0
  have hrad := spectralRadius_inv_smul_le_one hB hr0 le_rfl
  have hP' := (isLeadingPeriodMultiple_iff hM hr0 hH).1 hP
  have hOL := hP'.hasPowerLimitsMod hA hrad hH
  have hcl := reachFinset_closed hM R
  have hRU := Matrix.self_mem_reachFinset F.meanMatrix R
  obtain ⟨j, hj⟩ : ∃ j, ownHeight F.meanMatrix R = j + 1 :=
    ⟨ownHeight F.meanMatrix R - 1, by have := one_le_ownHeight hM hr0; omega⟩
  have hd : ownHeight F.meanMatrix R - 1 = j := by omega
  have hRj : ruleHeight ((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R) R = j + 1 := by
    rw [ruleHeight_smul_reachedMatrix hM hRU]
    exact hj
  obtain ⟨tops, w, ht, hw, hT⟩ := exists_cyclicClass_limits_closed_periodMultiple (F := F) hcl hr
    (le_refl (ownRate F.meanMatrix R)) hH hP' j
  have htops : tops = leadingCyclicClasses F.meanMatrix H R := Finset.ext fun C => by
    rw [mem_leadingCyclicClasses, isLeadingCyclicClass_iff hM hr0 hH, hj]
    exact ht C
  subst htops
  obtain ⟨W, h1, h2, -, h4⟩ := hT R hRU hRj
  have hmem : ∀ C, IsLeadingCyclicClass F.meanMatrix H R C →
      C ∈ leadingCyclicClasses F.meanMatrix H R := fun C hC => mem_leadingCyclicClasses.2 hC
  have hph : ∀ S ∈ F.meanMatrix.reachFinset R, ∀ (C : Set V) (n r : ℕ),
      (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧
        0 < (((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R) ^ k) S c) ↔
      ∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧ 0 < (F.meanMatrix ^ k) S c := fun S hS C n r =>
    exists_congr fun c => and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ =>
      smul_reachedMatrix_pow_pos_iff hM hr0 hS k c
  have hph0 : ∀ (C : Set V) (r : ℕ), (∃ c ∈ C, ∃ k, k % H = r % H ∧
        0 < (((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R) ^ k) R c) ↔
      ∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (F.meanMatrix ^ k) R c := fun C r => by
    simpa only [Nat.zero_add] using hph R hRU C 0 r
  have hgen := ae_mem_reachFinset F R
  have hW0 : ∀ r C, IsLeadingCyclicClass F.meanMatrix H R C →
      (¬ ∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (F.meanMatrix ^ k) R c) →
      ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, W r C ω = 0 := fun r C hC hn => by
    filter_upwards [(h1 r).1] with ω hω
    exact hω.2.1 C (hmem C hC) fun h => hn ((hph0 C r).1 h)
  refine ⟨w, W, HasCyclicClassLimitsAt.isLeadingVectorFamily hM hr0 hH hj hP hw hT,
    fun r C hC => ?_, fun r C hC => ((h4 r).1 C (hmem C hC)).1, fun r => ?_, fun r S m => ?_,
    fun r S => ?_, fun r C hC => ?_, fun r C hC hin => ?_, hW0, fun r => ?_, fun r => ?_⟩
  · filter_upwards [(h1 r).1] with ω hω
    exact hω.1 C (hmem C hC)
  · filter_upwards [(h1 r).1] with ω hω S
    simp only [hd]
    exact hω.2.2 S
  · simp only [hd]
    exact ((h1 r).2 S).1 m
  · simp only [hd]
    exact ((h1 r).2 S).2
  · refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [Filter.eventuallyEq_set.1 (h2 C (hmem C hC) r).1, (h1 r).1, hgen]
      with ω hω hω' hg
    refine Iff.trans ⟨fun h => ne_of_gt h, fun h => (hω'.1 C (hmem C hC)).lt_of_ne (Ne.symm h)⟩
      (hω.trans (forall_congr' fun n => exists_congr fun S => and_congr_left fun hS => ?_))
    exact hph S (hg n S hS) C n r
  · exact ((h4 r).1 C (hmem C hC)).2 ((hph0 C r).2 hin)
  · by_contra hno
    push Not at hno
    have hzero : ∀ S,
      powerLimit ((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R) H j r R S
        = 0 := fun S => by
      refine tendsto_nhds_unique (tendsto_pow_apply_div_powerLimit hB hr0 hH hOL j r hRj.le S) ?_
      have h := (h4 r).2 S
      rwa [Finset.sum_eq_zero fun C hC => ?_] at h
      have hC' := mem_leadingCyclicClasses.1 hC
      rw [integral_eq_zero_of_ae (hW0 r C hC' fun ⟨c, hc, k, hk, hp⟩ =>
        (hno C hC' c hc k hk).not_gt hp), zero_mul]
    have h := (sum_powerLimit_pos_iff hA hOL j r hRj.le).2 hRj.ge
    rw [Finset.sum_eq_zero fun S _ => hzero S] at h
    exact lt_irrefl _ h
  · have hm : (stopOutside F (F.meanMatrix.reachFinset R)).meanMatrix =
        reachedMatrix F.meanMatrix R := meanMatrix_stopOutside_eq_rowsOn F _
    have hG := hasGrowthAt (F := stopOutside F (F.meanMatrix.reachFinset R)) hr hH
      (by rw [hm]; exact hOL) (R := R) (j := j) (by rw [hm]; exact hRj) r
    rw [hm] at hG
    have hΦ := measurable_stopArray (V := V) (F.meanMatrix.reachFinset R)
    have hmap := map_stopArray F (F.meanMatrix.reachFinset R)
    have hcut := ae_generationVector_stopArray F hcl (Pi.single R 1) fun R' hR' =>
      Pi.single_eq_of_ne (fun e => hR' (by rw [e]; exact hRU)) 1
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_comp_of_map_eq hΦ hmap hG.ae,
      ae_comp_of_map_eq hΦ hmap (Filter.eventuallyEq_set.1 hG.zero), hcut, (h1 r).1, hgen]
      with ω a1 a2 a3 a4 a5
    simp only [a3] at a1 a2
    have hlim : ∀ S, growthLimit (reachedMatrix F.meanMatrix R) (ownRate F.meanMatrix R) H j r
        (Pi.single R 1) (stopArray (F.meanMatrix.reachFinset R) ω) S =
        ∑ C ∈ leadingCyclicClasses F.meanMatrix H R, W r C ω * w C S := fun S =>
      tendsto_nhds_unique (a1 S) (a4.2.2 S)
    refine Iff.trans (exists_congr fun S => by rw [hlim S]) (a2.trans (forall_congr' fun n =>
      exists_congr fun S => and_congr_left fun hS => ?_))
    rw [ruleHeight_smul_reachedMatrix hM (a5 n S hS), hj]

/-! ### One direction -/

/-- **Where one cyclic class only is reached at a residue, the direction is fixed**: along
`n = H m + r` the limit is the factor of that class times its vector. Here the offspring laws are
probability laws, and the vectors and the factors are those of the limits at the own rate
(`HasLeadingLimits`, `IsLeadingVectorFamily`). -/
theorem HasLeadingLimits.hasOwnRateDirection
    {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} {H : ℕ} {R : V} {w : Set V → V → ℝ}
    {W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ} (h : HasLeadingLimits μ M H R w W)
    (hv : IsLeadingVectorFamily M H R w) {r : ℕ} {C₁ : Set V}
    (hC₁ : IsLeadingCyclicClass M H R C₁)
    (hone : ∀ C, IsLeadingCyclicClass M H R C →
      (∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (M ^ k) R c) → C = C₁) :
    HasOwnRateDirection μ M R (fun m => H * m + r) (w C₁) (W r C₁) := by
  have hsum : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S,
      ∑ C ∈ leadingCyclicClasses M H R, W r C ω * w C S = W r C₁ ω * w C₁ S := by
    have h0 : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ C ∈ leadingCyclicClasses M H R, C ≠ C₁ →
        W r C ω = 0 := by
      rw [Finset.eventually_all]
      intro C hC
      by_cases e : C = C₁
      · exact Filter.Eventually.of_forall fun ω hne => absurd e hne
      · filter_upwards [h.ae_eq_zero r C (mem_leadingCyclicClasses.1 hC) fun hin =>
          e (hone C (mem_leadingCyclicClasses.1 hC) hin)] with ω hω _ using hω
    filter_upwards [h0] with ω hω S
    exact Finset.sum_eq_single_of_mem C₁ (mem_leadingCyclicClasses.2 hC₁) fun C hC hne => by
      rw [hω C hC hne, zero_mul]
  have hin : ∃ c ∈ C₁, ∃ k, k % H = r % H ∧ 0 < (M ^ k) R c := by
    obtain ⟨C, hC, hCin⟩ := h.exists_reached r
    exact hone C hC hCin ▸ hCin
  refine ⟨h.ae_nonneg r C₁ hC₁, h.integrable r C₁ hC₁, h.integral_pos r C₁ hC₁ hin, ?_,
    fun S m => ?_, fun S => ?_, ?_⟩
  · filter_upwards [h.ae_tendsto r, hsum] with ω h1 h2 S
    rw [← h2 S]
    exact h1 S
  · refine (h.integrable_sq r S m).congr ?_
    filter_upwards [hsum] with ω hω
    simp only [hω S]
  · refine (h.tendsto_sq r S).congr fun m => integral_congr_ae ?_
    filter_upwards [hsum] with ω hω
    simp only [hω S]
  · refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [Filter.eventuallyEq_set.1 (h.limit_ne_zero_ae_eq r), hsum,
      h.ae_nonneg r C₁ hC₁] with ω h1 h2 h3
    refine Iff.trans ⟨fun hpos => ?_, fun ⟨S, hS⟩ => ?_⟩ h1
    · obtain ⟨S, hS⟩ := Function.ne_iff.1 (hv.ne_zero C₁ hC₁)
      exact ⟨S, by rw [h2 S]; exact mul_ne_zero (ne_of_gt hpos) hS⟩
    · rw [h2 S] at hS
      exact h3.lt_of_ne (Ne.symm (mul_ne_zero_iff.1 hS).1)

/-- **Over `r_R ^ n` alone.** When the limits at the own rate hold, the counts divided by `r_R ^ n`
converge almost surely along a residue class exactly when the own height is one. Here the offspring
laws are probability laws, the vectors are as in `IsLeadingVectorFamily`, `H ≥ 1`, and the own
height of `R` is at least one. -/
theorem HasLeadingLimits.ae_exists_tendsto_div_pow_iff
    {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ} {H : ℕ} (hH : 0 < H) {R : V}
    {w : Set V → V → ℝ} {W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ}
    (h : HasLeadingLimits μ M H R w W) (hv : IsLeadingVectorFamily M H R w)
    (hd : 1 ≤ ownHeight M R) (r : ℕ) :
    (∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, ∃ y : ℝ, Tendsto (fun m : ℕ =>
      (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) / ownRate M R ^ (H * m + r)) atTop
      (𝓝 y)) ↔ ownHeight M R = 1 := by
  constructor
  · intro hall
    by_contra hne
    obtain ⟨C, hC, hin⟩ := h.exists_reached r
    obtain ⟨S, hS⟩ := Function.ne_iff.1 (hv.ne_zero C hC)
    have hto : Tendsto (fun m : ℕ => ((H * m + r : ℕ) : ℝ) ^ (ownHeight M R - 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hH).trans (Nat.le_add_right _ r))
          tendsto_id))
    have hnn : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ C ∈ leadingCyclicClasses M H R, 0 ≤ W r C ω := by
      rw [Finset.eventually_all]
      exact fun C hC => h.ae_nonneg r C (mem_leadingCyclicClasses.1 hC)
    refine (h.integral_pos r C hC hin).ne' (integral_eq_zero_of_ae ?_)
    filter_upwards [hall, h.ae_tendsto r, hnn] with ω h1 h2 h3
    obtain ⟨y, hy⟩ := h1 S
    have h4 := hy.mul hto.inv_tendsto_atTop
    rw [mul_zero] at h4
    have h5 := tendsto_nhds_unique (h2 S) (h4.congr fun m => by
      rw [Pi.inv_apply, ← div_eq_mul_inv, div_div, mul_comm (ownRate M R ^ _)])
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun C hC =>
      mul_nonneg (h3 C hC) (hv.nonneg C (mem_leadingCyclicClasses.1 hC) S)).1 h5 C
        (mem_leadingCyclicClasses.2 hC)
    exact (mul_eq_zero.1 h6).resolve_right hS
  · intro h1
    filter_upwards [h.ae_tendsto r] with ω hω S
    exact ⟨_, (hω S).congr fun m => by rw [h1, Nat.sub_self, pow_zero, one_mul]⟩

end MultitypeGaltonWatson

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- From a rule of a leading class at most one cyclic class is reached at each residue `r`: there is
a cyclic class `C₁` that equals every cyclic class reached in `k ≡ r` steps modulo `H`. Here `M` is
nonnegative, the own rate of `R` is positive and `H ≥ 1`. -/
theorem exists_leadingCyclicClass_forall_eq_of_mem {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {R : V}
    (hr : 0 < ownRate M R) {H : ℕ} (hH : 0 < H) {D : Set V} (hD : IsLeadingClass M R D)
    (hRD : R ∈ D) (r : ℕ) :
    ∃ C₁, IsLeadingCyclicClass M H R C₁ ∧ ∀ C, IsLeadingCyclicClass M H R C →
      (∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (M ^ k) R c) → C = C₁ := by
  have hB : ∀ i j, 0 ≤ reachedMatrix M R i j := rowsOn_nonneg hM _
  have hRU := Matrix.self_mem_reachFinset M R
  obtain ⟨j, hj⟩ : ∃ j, ownHeight M R = j + 1 :=
    ⟨ownHeight M R - 1, by have := one_le_ownHeight hM hr; omega⟩
  obtain ⟨C₁, hC₁, -, huniq⟩ := exists_unique_cyclicClass_residue_pow (inv_smul_apply_nonneg hB hr)
    (spectralRadius_inv_smul_le_one hB hr le_rfl) hH (tops := leadingCyclicClasses M H R) (j := j)
    (fun C => by rw [mem_leadingCyclicClasses, isLeadingCyclicClass_iff hM hr hH, hj])
    ((isLeadingClass_iff hM hr).1 hD) hRD
    (by rw [ruleHeight_smul_reachedMatrix hM hRU]; exact hj) r
  refine ⟨C₁, mem_leadingCyclicClasses.1 hC₁, fun C hC ⟨c, hc, k, hk, hp⟩ =>
    huniq C (mem_leadingCyclicClasses.2 hC) ⟨c, hc, k, hk, ?_⟩⟩
  exact (smul_reachedMatrix_pow_pos_iff hM hr hRU k c).2 hp

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The grammar -/

/-- **The growth of the generations of a grammar at every rule, at its own rate.** `Q` is a proper
law on the skeleton `G` with mean matrix `M`, `R` a rule of own rate `r_R > 1` and own height `d`,
and `H ≥ 1` a common multiple of the periods of its leading classes; nothing else. There are
vectors `w C`, one for each cyclic class `C` of a leading class that starts a chain of `d`, and
random factors `W r C`, such that along `n = H m + r` the counts of generation `n` of the
derivations from `R`, divided by `n ^ (d - 1) r_R ^ n`, converge to `∑ C, W r C • w C`, almost
surely and in mean square. `IsLeadingVectorFamily` says what the vectors are, `HasLeadingLimits`
when each factor, and the limit, is zero. -/
theorem exists_leadingLimits {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    {R : V} (hr : 1 < ownRate (G.meanMatrix Q) R) {H : ℕ} (hH : 0 < H)
    (hP : IsLeadingPeriodMultiple (G.meanMatrix Q) R H) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    ∃ (w : Set V → V → ℝ) (W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ),
      IsLeadingVectorFamily (G.meanMatrix Q) H R w ∧
        HasLeadingLimits (G.offspringSystem Q hQ.1).offspringMeasure (G.meanMatrix Q) H R w W := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have h := MultitypeGaltonWatson.exists_leadingLimits (F := G.offspringSystem Q hQ.1) (R := R)
    (by rw [hm]; exact hr) hH
    (by rw [hm]; exact hP)
  rw [hm] at h
  exact h

/-- **One direction at a rule of a leading class.** `Q` is a proper law on the skeleton `G`, `R` a
rule of own rate `r_R > 1` and own height `d` that lies in a leading class, and `H ≥ 1` a common
multiple of the periods of its leading classes. Then there are vectors and factors as in
`exists_leadingLimits` for which, at every residue `r`, exactly one cyclic class `C₁` has a factor
that is not almost surely zero, and along `n = H m + r` the counts divided by `n ^ (d - 1) r_R ^ n`
converge to its factor times its vector. -/
theorem exists_hasOwnRateDirection_of_mem {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) {R : V} (hr : 1 < ownRate (G.meanMatrix Q) R) {H : ℕ} (hH : 0 < H)
    (hP : IsLeadingPeriodMultiple (G.meanMatrix Q) R H) {D : Set V}
    (hD : IsLeadingClass (G.meanMatrix Q) R D) (hRD : R ∈ D) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    ∃ (w : Set V → V → ℝ) (W : ℕ → Set V → (ℕ → V × ℕ → V → ℕ) → ℝ),
      IsLeadingVectorFamily (G.meanMatrix Q) H R w ∧
      HasLeadingLimits (G.offspringSystem Q hQ.1).offspringMeasure (G.meanMatrix Q) H R w W ∧
      ∀ r : ℕ, ∃ C₁, IsLeadingCyclicClass (G.meanMatrix Q) H R C₁ ∧
        (∀ C, IsLeadingCyclicClass (G.meanMatrix Q) H R C → C ≠ C₁ →
          ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure, W r C ω = 0) ∧
        HasOwnRateDirection (G.offspringSystem Q hQ.1).offspringMeasure (G.meanMatrix Q) R
          (fun m => H * m + r) (w C₁) (W r C₁) := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have hMnn : ∀ i j, 0 ≤ (G.meanMatrix Q) i j := by
    rw [← hm]
    exact (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  obtain ⟨w, W, hv, hW⟩ := exists_leadingLimits Q hQ hr hH hP
  refine ⟨w, W, hv, hW, fun r => ?_⟩
  obtain ⟨C₁, hC₁, huniq⟩ :=
    exists_leadingCyclicClass_forall_eq_of_mem hMnn (one_pos.trans hr) hH hD hRD r
  exact ⟨C₁, hC₁, fun C hC hne => hW.ae_eq_zero r C hC fun hin => hne (huniq C hC hin),
    hW.hasOwnRateDirection hv hC₁ huniq⟩

/-- **One direction along all generations.** `Q` is a proper law on the skeleton `G` with mean
matrix `M`, and `R` a rule of own rate `r_R > 1` and own height `d`. Suppose that the leading
classes of `R` are aperiodic, and that only one of them starts a chain of `d`. Then there are one
vector `u ≥ 0`, not zero, with `u M = r_R u`, and a random `W ≥ 0` of positive mean such that along
all `n` the counts of generation `n`, divided by `n ^ (d - 1) r_R ^ n`, converge to `W • u`, almost
surely and in mean square. -/
theorem exists_hasOwnRateDirection_of_aperiodic {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) {R : V} (hr : 1 < ownRate (G.meanMatrix Q) R)
    (hap : ∀ C, IsLeadingClass (G.meanMatrix Q) R C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (G.meanMatrix Q ^ k) a b)
    (hone : ∀ C D, IsLeadingClass (G.meanMatrix Q) R C → IsLeadingClass (G.meanMatrix Q) R D →
      (∀ c ∈ C, ruleHeight ((ownRate (G.meanMatrix Q) R)⁻¹ • G.meanMatrix Q) c =
        ownHeight (G.meanMatrix Q) R) →
      (∀ c ∈ D, ruleHeight ((ownRate (G.meanMatrix Q) R)⁻¹ • G.meanMatrix Q) c =
        ownHeight (G.meanMatrix Q) R) → C = D) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    ∃ (u : V → ℝ) (W : (ℕ → V × ℕ → V → ℕ) → ℝ), (∀ S, 0 ≤ u S) ∧ u ≠ 0 ∧
      u ᵥ* G.meanMatrix Q = ownRate (G.meanMatrix Q) R • u ∧
      HasOwnRateDirection (G.offspringSystem Q hQ.1).offspringMeasure (G.meanMatrix Q) R
        (fun n => n) u W := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have hMnn : ∀ i j, 0 ≤ (G.meanMatrix Q) i j := by
    rw [← hm]
    exact (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  obtain ⟨w, W, hv, hW⟩ := exists_leadingLimits Q hQ hr one_pos
    ((isLeadingPeriodMultiple_one_iff hMnn (one_pos.trans hr)).2 hap)
  obtain ⟨C₁, hC₁, -⟩ := hW.exists_reached 0
  have h := hW.hasOwnRateDirection hv (r := 0) hC₁ fun C hC _ => by
    obtain ⟨h1, h2⟩ := isLeadingCyclicClass_one_iff.1 hC
    obtain ⟨h3, h4⟩ := isLeadingCyclicClass_one_iff.1 hC₁
    exact hone C C₁ h1 h3 h2 h4
  simp only [one_mul, add_zero] at h
  exact ⟨w C₁, W 0 C₁, hv.nonneg C₁ hC₁, hv.ne_zero C₁ hC₁,
    by simpa only [pow_one] using hv.vecMul_pow C₁ hC₁, h⟩

/-- **Over `r_R ^ n` alone.** `Q` is a proper law on the skeleton `G`, `R` a rule of own rate
`r_R > 1`, and `H ≥ 1` a common multiple of the periods of its leading classes; nothing else. Along
each residue class modulo `H`, the counts of the generations from `R`, divided by `r_R ^ n`,
converge almost surely at every rule exactly when the own height of `R` is one: no leading class
of `R` reaches another. -/
theorem ae_exists_tendsto_div_ownRate_pow_iff {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) {R : V} (hr : 1 < ownRate (G.meanMatrix Q) R) {H : ℕ} (hH : 0 < H)
    (hP : IsLeadingPeriodMultiple (G.meanMatrix Q) R H) (r : ℕ) :
    (∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure, ∀ S, ∃ y : ℝ,
      Tendsto (fun m : ℕ => (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        ownRate (G.meanMatrix Q) R ^ (H * m + r)) atTop (𝓝 y)) ↔
      ownHeight (G.meanMatrix Q) R = 1 := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have hMnn : ∀ i j, 0 ≤ (G.meanMatrix Q) i j := by
    rw [← hm]
    exact (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  obtain ⟨w, W, hv, hW⟩ := exists_leadingLimits Q hQ hr hH hP
  exact hW.ae_exists_tendsto_div_pow_iff hH hv (one_le_ownHeight hMnn (one_pos.trans hr)) r

end PricedGrammars.Skeleton
