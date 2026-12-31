/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.StopOutsideProcess
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
public import PricedGrammars.DerivationLaw.Growth.GrowthAtEveryRule
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrder
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
import PricedGrammars.DerivationLaw.Growth.CyclicClassLimits
import PricedGrammars.DerivationLaw.Growth.GrowthInsideClass

/-!
# The growth statements along every common multiple of the periods

`Q` is a proper law on a grammar whose mean matrix `M` has radius `ρ`. The growth statements of the
supercritical grammar and the survival rates of the subcritical one are limits along the residue
classes modulo a number `H`. This module proves them for every `H ≥ 1` that is a common multiple of
the periods of the classes of radius `ρ`, in particular for `H = 1` when these are aperiodic. The
mechanism is that a statement proved at a multiple `H K` passes down to `H`.

## Main results

* `isPeriodMultiple_inv_smul_iff` — `H ≥ 1` is a common multiple exactly when the period of
  every class of `M` of radius `ρ` divides `H`; `exists_isPeriodMultiple_inv_smul` — one exists.
* `hasGrowthAt_of_periodMultiple` — the growth of the generations at every rule of positive
  critical height.
* `subcritical_depthTail_of_periodMultiple` — the survival rates of a subcritical system.
* `HasCyclicClassLimitsAt.of_pow_mul` — the statement over cyclic classes at a multiple of `H` gives
  the one at `H`, with the same classes, vectors and coefficients, when the growth statement holds
  at `H` along every residue class.
* `exists_cyclicClass_limits_of_periodMultiple`,
  `exists_cyclicClass_limits_closed_periodMultiple` — the limits over cyclic classes, for the
  system and for a closed set of rules.

## Modeling decisions

* The condition on `H` is `IsPeriodMultiple` at `ρ⁻¹ M`, whose critical classes are the classes of
  `M` of radius `ρ`.
* The cyclic classes are critical classes of `(ρ⁻¹ M) ^ H`: the pieces into which a critical class
  splits when only every `H`-th generation is read.

## Scope

* Rates above one for the growth, below one for the survival.

## Tags

branching process, growth rate, period, cyclic class
-/

@[expose] public section

open Matrix Filter MonotonePolySystem PricedGrammars MeasureTheory MultitypeGaltonWatson
  PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The common multiples of the periods**: for `H ≥ 1`, `IsPeriodMultiple (ρ⁻¹ • M) H` says that
the period of every class of `M` of radius `ρ` divides `H`. Here `M` is nonnegative and `ρ > 0`. -/
theorem isPeriodMultiple_inv_smul_iff {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) {H : ℕ} (hH : 0 < H) :
    IsPeriodMultiple (ρ⁻¹ • M) H ↔ ∀ C : Set V, M.IsClass C → (M.blockOn C).realRadius = ρ →
      ∀ [Fintype C] (c₀ : C) (h : ℕ),
        (M.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h → h ∣ H := by
  have hA := inv_smul_apply_nonneg hM hρ
  have hpos : ∀ (n : ℕ) (a b : V), 0 < ((ρ⁻¹ • M) ^ n) a b ↔ 0 < (M ^ n) a b := fun n a b => by
    rw [inv_smul_pow_apply]
    exact div_pos_iff_of_pos_right (pow_pos hρ n)
  have key : ∀ C : Set V, M.IsClass C → ∀ [Fintype C] (c₀ : C) (h : ℕ),
      (M.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ↔
        ((ρ⁻¹ • M).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h :=
    fun C hC _ c₀ h => by
      have hC' : (ρ⁻¹ • M).IsClass C := IsClass.of_smul (c := ρ) hρ (by
        rwa [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul])
      have e : ∀ n, 0 < ((M.submatrix (Subtype.val : C → V) Subtype.val) ^ n) c₀ c₀ ↔
          0 < (((ρ⁻¹ • M).submatrix (Subtype.val : C → V) Subtype.val) ^ n) c₀ c₀ := fun n => by
        rw [IsClass.pow_submatrix_pos_iff hM hC, IsClass.pow_submatrix_pos_iff hA hC', hpos]
      exact ⟨fun hp => ⟨hp.pos, fun n hn => hp.dvd_of_apply_pos n ((e n).2 hn),
          fun e' h0 he' => hp.greatest e' h0 fun n hn => he' n ((e n).1 hn)⟩,
        fun hp => ⟨hp.pos, fun n hn => hp.dvd_of_apply_pos n ((e n).1 hn),
          fun e' h0 he' => hp.greatest e' h0 fun n hn => he' n ((e n).2 hn)⟩⟩
  rw [isPeriodMultiple_iff hA hH]
  constructor
  · intro h C hC hr _ c₀ p hp
    exact h C ((isCriticalClass_inv_smul_iff hM hρ C).2 ⟨hC, hr⟩) c₀ p ((key C hC c₀ p).1 hp)
  · intro h C hC _ c₀ p hp
    obtain ⟨hC', hr⟩ := (isCriticalClass_inv_smul_iff hM hρ C).1 hC
    exact h C hC' hr c₀ p ((key C hC' c₀ p).2 hp)

/-- If every rule `c` of a class of radius `ρ` has `(M ^ H) c c > 0`, then `H` is a common multiple
of the periods of these classes. Here `M` is nonnegative and `ρ > 0`. -/
theorem isPeriodMultiple_inv_smul_of_loop {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) {H : ℕ} (hloop : ∀ C : Set V, M.IsClass C → (M.blockOn C).realRadius = ρ →
      ∀ c ∈ C, 0 < (M ^ H) c c) : IsPeriodMultiple (ρ⁻¹ • M) H :=
  isPeriodMultiple_of_loop (inv_smul_apply_nonneg hM hρ) fun C hC c hc => by
    obtain ⟨hC', hr⟩ := (isCriticalClass_inv_smul_iff hM hρ C).1 hC
    rw [inv_smul_pow_apply]
    exact div_pos (hloop C hC' hr c hc) (pow_pos hρ H)

/-- **A common multiple of the periods exists, for all rates at once.** Here `M` is a nonnegative
matrix. -/
theorem exists_isPeriodMultiple_inv_smul {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∃ H : ℕ, 0 < H ∧ ∀ ρ : ℝ, 0 < ρ → IsPeriodMultiple (ρ⁻¹ • M) H := by
  obtain ⟨H, hH, h⟩ := exists_pos_forall_pow_apply_self_pos hM
  exact ⟨H, hH, fun ρ hρ => isPeriodMultiple_inv_smul_of_loop hM hρ
    fun C hC _ c hc => h c (hC.connected c hc c hc)⟩

/-- **From a rule of critical height `j + 1` in a critical class, each residue reaches exactly one
cyclic class**, for every `H ≥ 1`: among the critical classes of `A ^ H` of height `j + 1`, exactly
one is reached from `R` in `k ≡ r` steps modulo `H`. Here `A` is nonnegative of spectral radius at
most one. -/
theorem exists_unique_cyclicClass_residue_pow {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H) {j : ℕ}
    {tops : Finset (Set V)}
    (htops : ∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass (A ^ H) C ∧
      ∀ c ∈ C, ruleHeight A c = j + 1))
    {D : Set V} (hD : DepthTail.IsCriticalClass A D) {R : V} (hR : R ∈ D)
    (hRd : ruleHeight A R = j + 1) (r : ℕ) :
    ∃ C₁ ∈ tops, (∃ c ∈ C₁, ∃ k, k % H = r % H ∧ 0 < (A ^ k) R c) ∧
      ∀ C ∈ tops, (∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < (A ^ k) R c) → C = C₁ := by
  obtain ⟨x, hxD, hpx⟩ := IsClass.exists_pow_pos_of_mem hA hD.1 hR r
  obtain ⟨C₁, hC₁, hxC₁, hsub⟩ := exists_isCriticalClass_pow hA hrad hH hD hxD
  have hdepth : ∀ y ∈ D, ruleHeight A y = j + 1 := fun y hy => by
    have h1 := ruleHeight_le_of_reachable hA (hD.1.connected R hR y hy)
    have h2 := ruleHeight_le_of_reachable hA (hD.1.connected y hy R hR)
    omega
  refine ⟨C₁, (htops C₁).2 ⟨hC₁, fun c hc => hdepth c (hsub hc)⟩, ⟨x, hxC₁, r, rfl, hpx⟩,
    fun C hC hin => ?_⟩
  obtain ⟨c, hc, k, hk, hp⟩ := hin
  have hCt := (htops C).1 hC
  exact eq_cyclicClass_of_mod_eq hA hH hD hR hCt.1.1 hC₁.1 hc hxC₁
    (le_of_eq (by rw [hCt.2 c hc, hRd])) (le_of_eq (by rw [hdepth x hxD, hRd])) hk hp hpx

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The survival rate at every rule of a subcritical system.** `F` is probabilistic, `0 < ρ <
1`, the mean matrix has radius at most `ρ`, and `H ≥ 1` is a common multiple of the periods of
the critical classes of `ρ⁻¹ M`. At a rule of critical height zero the depth tail is
geometrically smaller than `ρ ^ n`; at a rule of critical height `k + 1`, along `n = H m + r`,
`(1 - F^n(0)_R) / (n ^ k ρ ^ n)` has a positive limit. -/
theorem subcritical_depthTail_of_periodMultiple (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1)
    (hrad : F.meanMatrix.realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) (R : V) :
    (ruleHeight (ρ⁻¹ • F.meanMatrix) R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧
      ∀ n, 1 - F.evalReal^[n] 0 R ≤ K * (r * ρ) ^ n) ∧
    (∀ k, ruleHeight (ρ⁻¹ • F.meanMatrix) R = k + 1 → ∀ r, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => (1 - F.evalReal^[H * m + r] 0 R) /
        (((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r))) atTop (𝓝 c)) := by
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨K, hD⟩ := isNearLinearOrbit_depthTail_div_pow hF hρ0 hρ1
  have hpos' : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • F.meanMatrix) C → ∀ c ∈ C,
      ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ (1 - F.evalReal^[n] 0 c) / ρ ^ n := fun C hC c hc => by
    obtain ⟨hcl, u, hu, hu0, hum⟩ := IsCriticalClass.exists_left_perron_of_inv_smul hMnn hρ0 hC
    exact exists_pos_le_one_sub_iterate_div_pow hF hρ0 hρ1 hcl hu hu0 hum hc
  obtain ⟨h0, h1⟩ :=
    hM.nearLinearOrbit_limits hD (spectralRadius_inv_smul_le_one hMnn hρ0 hrad) hpos' hH R
  refine ⟨fun hd => ?_, fun k hk r => ?_⟩
  · obtain ⟨K₁, r, hK₁, hr0, hr1, hle⟩ := h0 hd
    refine ⟨K₁, r, hK₁, hr0, hr1, fun n => ?_⟩
    have h2 := hle n
    rw [div_le_iff₀ (pow_pos hρ0 n)] at h2
    rw [mul_pow]
    linarith
  · obtain ⟨c, hc, ht⟩ := h1 k hk r
    refine ⟨c * (1 / (k.factorial : ℝ) * ((H : ℝ)⁻¹) ^ k), mul_pos hc (mul_pos (by positivity)
      (pow_pos (inv_pos.2 (Nat.cast_pos.2 hH)) k)), ?_⟩
    refine (ht.mul (Real.tendsto_binomScale_div_pow_residue k hH r)).congr fun m => ?_
    have hs := (Real.binomScale_pos k m).ne'
    rw [div_div, div_mul_div_comm]
    have e : ρ ^ (H * m + r) * Real.binomScale k m * ((H * m + r : ℕ) : ℝ) ^ k =
        ((H * m + r : ℕ) : ℝ) ^ k * ρ ^ (H * m + r) * Real.binomScale k m := by ring
    rw [e, mul_div_mul_right _ _ hs]

end

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **From a multiple of `H` down to `H`.** When the growth statement holds at `H` along every
residue class, the statement over cyclic classes at `H K` gives the one at `H`, with the same
classes, vectors and coefficients. Here the offspring laws are probability laws, `ρ⁻¹ M` is
nonnegative, `H, K ≥ 1`, and the sets of the statement are classes of `(ρ⁻¹ M) ^ H`. -/
theorem HasCyclicClassLimitsAt.of_pow_mul {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)]
    {M : Matrix V V ℝ} {ρ : ℝ} {H K j : ℕ} {tops : Finset (Set V)} {w : Set V → V → ℝ} {R : V}
    (hA : ∀ i j, 0 ≤ (ρ⁻¹ • M) i j) (hH : 0 < H) (hK : 0 < K)
    (hcl : ∀ C ∈ tops, ((ρ⁻¹ • M) ^ H).IsClass C) (hT : ∀ r, HasGrowthAt μ M ρ H R j r)
    (h : HasCyclicClassLimitsAt μ M ρ (H * K) j tops w R) :
      HasCyclicClassLimitsAt μ M ρ H j tops w R := by
  obtain ⟨W, h1, h2, h3, h4⟩ := h
  have hph : ∀ C ∈ tops, ∀ (S : V) (n r : ℕ),
      (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧ 0 < ((ρ⁻¹ • M) ^ k) S c) ↔
        ∃ c ∈ C, ∃ k, (n + k) % (H * K) = r % (H * K) ∧ 0 < ((ρ⁻¹ • M) ^ k) S c :=
    fun C hC S n r => exists_reached_at_residue_mul_iff hA hH hK (hcl C hC) S n r
  have hph0 : ∀ C ∈ tops, ∀ (S : V) (r : ℕ),
      (∃ c ∈ C, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • M) ^ k) S c) ↔
        ∃ c ∈ C, ∃ k, k % (H * K) = r % (H * K) ∧ 0 < ((ρ⁻¹ • M) ^ k) S c :=
    fun C hC S r => by simpa only [Nat.zero_add] using hph C hC S 0 r
  -- the sequence along `H K` is a subsequence of the sequence along `H`
  have hsub : Tendsto (fun m : ℕ => K * m) atTop atTop :=
    tendsto_id.const_mul_atTop' hK
  have hidx : ∀ m r : ℕ, H * (K * m) + r = H * K * m + r := fun m r => by rw [Nat.mul_assoc]
  have hlim : ∀ r, ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S,
      growthLimit M ρ H j r (Pi.single R 1) ω S = ∑ C ∈ tops, W r C ω * w C S := fun r => by
    filter_upwards [(hT r).ae, (h1 r).1] with ω hω hω' S
    refine tendsto_nhds_unique ((hω S).comp hsub) ((hω'.2.2 S).congr fun m => ?_)
    simp only [Function.comp, hidx]
  have hW : ∀ C ∈ tops, ∀ r r' : ℕ, r % H = r' % H →
      {ω | W r C ω ≠ 0} =ᵐ[offspringArrayLaw μ] {ω | W r' C ω ≠ 0} := fun C hC r r' hrr => by
    refine (h2 C hC r).1.trans (Filter.EventuallyEq.trans (Eq.eventuallyEq ?_) (h2 C hC r').1.symm)
    refine Set.ext fun ω => forall_congr' fun n => exists_congr fun S => and_congr_left fun _ => ?_
    rw [← hph C hC S n r, ← hph C hC S n r', hrr]
  have hWall : ∀ C ∈ tops, ∀ᵐ ω ∂offspringArrayLaw μ,
      ((∃ r < H * K, W r C ω ≠ 0) ↔ ∃ r < H, W r C ω ≠ 0) := fun C hC => by
    have hall : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ r, (W r C ω ≠ 0 ↔ W (r % H) C ω ≠ 0) :=
      ae_all_iff.2 fun r => by
        filter_upwards [hW C hC r (r % H) (Nat.mod_mod r H).symm] with ω hω
        exact iff_of_eq hω
    filter_upwards [hall] with ω hω
    constructor
    · rintro ⟨r, -, hr⟩
      exact ⟨r % H, Nat.mod_lt r hH, (hω r).1 hr⟩
    · rintro ⟨r, hr, hr'⟩
      exact ⟨r, hr.trans_le (Nat.le_mul_of_pos_right H hK), hr'⟩
  refine ⟨W, fun r => ⟨?_, fun S => ⟨fun m => ?_, ?_⟩⟩, fun C hC r => ⟨?_, fun hin => ?_⟩,
    fun C hC => ⟨?_, fun hin => ?_⟩, fun r => ⟨fun C hC => ⟨((h4 r).1 C hC).1, fun hin => ?_⟩,
      fun S => ?_⟩⟩
  · filter_upwards [(h1 r).1, (hT r).ae, hlim r] with ω hω hω' hω''
    refine ⟨hω.1, fun C hC hn => hω.2.1 C hC fun hn' => hn ((hph0 C hC R r).2 hn'), fun S => ?_⟩
    rw [← hω'' S]
    exact hω' S
  · refine ((hT r).l2_integrable S m).congr ?_
    filter_upwards [hlim r] with ω hω
    rw [hω S]
  · refine ((hT r).l2 S).congr fun m => integral_congr_ae ?_
    filter_upwards [hlim r] with ω hω
    simp only [hω S]
  · refine (h2 C hC r).1.trans (Eq.eventuallyEq ?_)
    exact Set.ext fun ω => forall_congr' fun n => exists_congr fun S => and_congr_left fun _ =>
      (hph C hC S n r).symm
  · exact (h2 C hC r).2 ((hph0 C hC R r).1 hin)
  · refine Filter.EventuallyEq.trans ?_ (h3 C hC).1
    filter_upwards [hWall C hC] with ω hω
    exact propext hω.symm
  · refine lt_of_eq_of_lt (measureReal_congr ?_) ((h3 C hC).2 hin)
    filter_upwards [hWall C hC] with ω hω
    refine propext ⟨fun h0 r hr => ?_, fun h0 r hr => ?_⟩
    · by_contra hne
      obtain ⟨r', hr', hne'⟩ := hω.1 ⟨r, hr, hne⟩
      exact hne' (h0 r' hr')
    · by_contra hne
      obtain ⟨r', hr', hne'⟩ := hω.2 ⟨r, hr, hne⟩
      exact hne' (h0 r' hr')
  · exact ((h4 r).1 C hC).2 ((hph0 C hC R r).1 hin)
  · have h5 := ((hT r).means S).comp hsub
    have h6 := (h4 r).2 S
    rw [← tendsto_nhds_unique h5 (h6.congr fun m => by simp only [Function.comp, hidx])]
    exact (hT r).means S

/-- **The limits over cyclic classes, along every common multiple of the periods** (system form), at
`ρ > 1` at least the radius of `M`: the vectors `w C` of `exists_cyclicClass_limits`, with
`HasCyclicClassLimitsAt` at every rule of critical height `j + 1`, at every `H ≥ 1` that is a common
multiple of the periods of the critical classes of `ρ⁻¹ M`. Here the system is probabilistic and `M`
is its mean matrix. -/
theorem exists_cyclicClass_limits_of_periodMultiple {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ)
    (hrad : F.meanMatrix.realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • F.meanMatrix) ^ H) C ∧
        ∀ c ∈ C, ruleHeight (ρ⁻¹ • F.meanMatrix) c = j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      ∀ R, ruleHeight (ρ⁻¹ • F.meanMatrix) R = j + 1 →
        HasCyclicClassLimitsAt F.offspringMeasure F.meanMatrix ρ H j tops w R := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hρ0
  have hrad' := spectralRadius_inv_smul_le_one hMnn hρ0 hrad
  obtain ⟨K, hK, hKl⟩ := exists_pos_forall_pow_apply_self_pos (Matrix.pow_apply_nonneg hA H)
  have hloop : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • F.meanMatrix) C →
      ∀ c ∈ C, 0 < (F.meanMatrix ^ (H * K)) c c := fun C hC c hc => by
    obtain ⟨C', hC', hc', -⟩ := exists_isCriticalClass_pow hA hrad' hH hC hc
    have h := hKl c (hC'.1.connected c hc' c hc')
    rw [← pow_mul, inv_smul_pow_apply] at h
    exact (div_pos_iff_of_pos_right (pow_pos hρ0 _)).1 h
  obtain ⟨tops, w, ht, hw, hW⟩ := exists_cyclicClass_limits hρ hrad (Nat.mul_pos hH hK) hloop j
  have ht' : ∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • F.meanMatrix) ^ H) C ∧
      ∀ c ∈ C, ruleHeight (ρ⁻¹ • F.meanMatrix) c = j + 1) := fun C => by
    rw [ht C, hM.isCriticalClass_pow_mul_iff hA hrad' hH hK]
  exact ⟨tops, w, ht', hw, fun R hR => HasCyclicClassLimitsAt.of_pow_mul hA hH hK
    (fun C hC => ((ht' C).1 hC).1.1)
    (fun r => hasGrowthAt hρ hH (hM.hasPowerLimitsMod hA hrad' hH) hR r) (hW R hR)⟩

/-- **The limits over cyclic classes from the rules of a closed set** `U`, with `M` cut down to `U`:
its radius is at most `ρ` and `H` is a common multiple of the periods of its critical classes at the
rate `ρ`. Here the system is probabilistic with mean matrix `M`, `ρ > 1` and `H ≥ 1`. -/
theorem exists_cyclicClass_limits_closed_periodMultiple {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {U : Finset V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0) {ρ : ℝ} (hρ : 1 < ρ)
    (hrad : (rowsOn F.meanMatrix U).realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple (ρ⁻¹ • rowsOn F.meanMatrix U) H) (j : ℕ) :
    ∃ (tops : Finset (Set V)) (w : Set V → V → ℝ),
      (∀ C, C ∈ tops ↔
        (DepthTail.IsCriticalClass ((ρ⁻¹ • rowsOn F.meanMatrix U) ^ H) C ∧
          ∀ c ∈ C, ruleHeight (ρ⁻¹ • rowsOn F.meanMatrix U) c = j + 1)) ∧
      (∀ C ∈ tops, (∀ S, 0 ≤ w C S) ∧ 0 < ∑ S, w C S) ∧
      ∀ R ∈ U, ruleHeight (ρ⁻¹ • rowsOn F.meanMatrix U) R = j + 1 →
        HasCyclicClassLimitsAt F.offspringMeasure (rowsOn F.meanMatrix U) ρ H j tops w R := by
  have hm := meanMatrix_stopOutside_eq_rowsOn F U
  have h := exists_cyclicClass_limits_of_periodMultiple (F := stopOutside F U) hρ
    (by rw [hm]; exact hrad) hH
    (by rw [hm]; exact hM) j
  rw [hm] at h
  obtain ⟨tops, w, ht, hw, hW⟩ := h
  exact ⟨tops, w, ht, hw, fun R hR hd => HasCyclicClassLimitsAt.of_stopOutside hcl hR (hW R hd)⟩

end MultitypeGaltonWatson

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The grammar -/

/-- **Generations of a grammar under a supercritical proper law, along every common multiple of
the periods.** `Q` is a proper law on the skeleton `G` whose mean matrix has radius `ρ > 1`, and
`H ≥ 1` is a common multiple of the periods of its classes of radius `ρ`; nothing else. At each
rule `R` of critical height `j + 1` and along every residue class `n = H m + r`, the growth
statement `HasGrowthAt` holds for the generations of the derivation from `R`. -/
theorem hasGrowthAt_of_periodMultiple {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hρ : 1 < (G.meanMatrix Q).realRadius) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple ((G.meanMatrix Q).realRadius⁻¹ • G.meanMatrix Q) H) {R : V} {j : ℕ}
    (hR : ruleHeight ((G.meanMatrix Q).realRadius⁻¹ • G.meanMatrix Q) R = j + 1) (r : ℕ) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    HasGrowthAt (G.offspringSystem Q hQ.1).offspringMeasure (G.meanMatrix Q)
      (G.meanMatrix Q).realRadius H R j r := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have hMnn : ∀ i j, 0 ≤ (G.meanMatrix Q) i j := by
    rw [← hm]
    exact (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  have hρ0 : 0 < (G.meanMatrix Q).realRadius := one_pos.trans hρ
  have hOL := hM.hasPowerLimitsMod (inv_smul_apply_nonneg hMnn hρ0)
    (spectralRadius_inv_smul_le_one hMnn hρ0 le_rfl) hH
  have h := hasGrowthAt (F := G.offspringSystem Q hQ.1) hρ hH (by rw [hm]; exact hOL)
    (by rw [hm]; exact hR) r
  rw [hm] at h
  exact h

end PricedGrammars.Skeleton
