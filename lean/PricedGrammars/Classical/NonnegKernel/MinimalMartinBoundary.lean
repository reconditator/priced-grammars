/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinHProcess
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import PricedGrammars.Classical.MeasureTheory.DiracDensity
import PricedGrammars.Classical.NonnegKernel.SingletonHarmonicImage

/-!
# The minimal Martin boundary

A nonnegative harmonic function `u` of a nonnegative kernel `K` is *minimal* when it is not zero,
finite, and every harmonic function below it is a constant multiple of it. The *minimal Martin
boundary* at a reference measure `π` is the set of Martin boundary points `ξ` whose kernel
`K_π(·, ξ)` is minimal harmonic with reference mass `∑' o, π o * K_π(o, ξ)` equal to one. This
module gives the basic facts on minimal harmonic functions, reads the representing measure of a
harmonic function through its kernels (almost every kernel is harmonic of reference mass one, and a
part of the measure represents a harmonic function), compares representing measures (additive and
monotone in the function, through the path law of the h-process read on the index of `K`), and
proves the probabilistic characterisation of minimal points: a boundary point with harmonic kernel
of reference mass one is minimal exactly when the exit law of its own h-process from the masses
`π · K_π(·, ξ)` is the point mass at it. It then conditions an h-process on the set where its Martin
limit falls, writes the path law of the h-process of a mixture of kernels as the mixture of their
path laws, and concludes that the representing measure of every harmonic function of finite
reference mass is carried by the minimal Martin boundary, which is a measurable set. The
representing measures, the characterisation of minimal points and the theorem on where they are
carried take `π` a Martin reference.

## Main definitions

* `NonnegKernel.IsMinimalHarmonic K u` — `u` harmonic, not zero, finite, and every harmonic
  function below it a constant multiple of it.
* `NonnegKernel.minimalMartinBoundary K π` — the boundary points with minimal harmonic kernel of
  reference mass one.
* `NonnegKernel.hProcessPathLaw K π hh` — for `h` excessive, the path law of the h-process from the
  masses `π · h`, its paths read on `ι`.

## Main results

* `NonnegKernel.IsMinimalHarmonic.of_forall_le` (the constructor from multiples `c ≤ 1`),
  `NonnegKernel.IsMinimalHarmonic.exists_le_one`,
  `NonnegKernel.IsMinimalHarmonic.smul_left_injective` (the multiple is unique),
  `NonnegKernel.IsMinimalHarmonic.smul`,
  `NonnegKernel.IsMinimalHarmonic.exists_smul_of_add_eq` (not a sum of two non-proportional
  harmonic functions); no hypothesis on `K`.
* `NonnegKernel.mem_minimalMartinBoundary_iff_of_finite` — at a Martin reference of finite support
  the normalisation is automatic.
* Standing below: `ι` countable, `π` a Martin reference, `h` of finite reference mass.
  `NonnegKernel.ae_tsum_mul_martinKernelAt_eq_one` (`h` excessive) and
  `NonnegKernel.ae_isHarmonic_martinKernelAt` (`h` harmonic) — almost every kernel of the
  representing measure has reference mass one and is harmonic;
  `NonnegKernel.isHarmonic_setLIntegral_martinKernelAt` — `x ↦ ∫⁻ η in B, K_π(x, η) ∂ν` is harmonic
  (`h` harmonic, `ν` its representing measure).
* `NonnegKernel.hProcessPathLaw_setOf_forall_le_eq_some` — the path law of the h-process gives the
  paths through `p 0, …, p m` the mass `π (p 0) * (∏ K (p i) (p (i+1))) * h (p m)` (`h` excessive
  and finite); `NonnegKernel.martinRepresentingMeasure_eq_map_hProcessPathLaw` — for `h`
  harmonic, the representing measure is the law of `NonnegKernel.martinLimit K π` under it.
* `NonnegKernel.martinRepresentingMeasure_add`, `NonnegKernel.martinRepresentingMeasure_mono` — the
  representing measure is additive and monotone on harmonic functions of finite reference mass.
* `NonnegKernel.isMinimalHarmonic_iff_martinRepresentingMeasure_eq_dirac` — for a boundary point
  `ξ` with `K_π(·, ξ)` harmonic of reference mass one: minimal iff its representing measure is the
  point mass at `ξ` (the two directions:
  `NonnegKernel.IsMinimalHarmonic.martinRepresentingMeasure_eq_dirac`,
  `NonnegKernel.isMinimalHarmonic_of_martinRepresentingMeasure_eq_dirac`);
  `NonnegKernel.mem_minimalMartinBoundary_iff` — the minimal boundary through exit laws.
* `NonnegKernel.hProcessPathLaw_setLIntegral_eq_restrict` — conditioning: for `h` harmonic with
  representing measure `ν` and `B` measurable, the path law of the h-process of
  `h_B = ∫⁻ η in B, K_π(·, η) ∂ν` is that of `h` restricted to the paths with Martin limit in `B`;
  `NonnegKernel.martinRepresentingMeasure_setLIntegral` — the representing measure of this
  function is `ν.restrict B` (`h` harmonic and finite, of finite reference mass).
* `NonnegKernel.hProcessPathLaw_lintegral_martinKernelAt` — the mixture: for any measure `ν'` under
  which almost every kernel is harmonic, with `h = ∫⁻ η, K_π(·, η) ∂ν'` of finite reference mass,
  the path law of the h-process of `h` is `S ↦ ∫⁻ η, P^η(S) ∂ν'`, `P^η` that of `K_π(·, η)`;
  `NonnegKernel.measurable_indicator_hProcessPathLaw_martinKernelAt` — `η ↦ P^η` is measurable on
  the measurable set of points with harmonic kernel.
* `NonnegKernel.IsHarmonic.martinRepresentingMeasure_compl_minimalMartinBoundary` — the
  representing measure of `h` harmonic of finite reference mass gives no mass to the complement of
  the minimal boundary; `NonnegKernel.exists_martinRepresentation_minimal` — every such `h` is
  `∫⁻ ξ, K_π(·, ξ) ∂ν` with `ν` finite, of mass `∑' o, π o * h o`, carried by the minimal boundary;
  `NonnegKernel.IsHarmonic.hProcessExitLaw_dirac_compl_minimalMartinBoundary` — the h-process from
  a state where `h` is positive exits in the minimal boundary.
* `NonnegKernel.measurableSet_minimalMartinBoundary` — the minimal Martin boundary is measurable
  (`ι` countable, `π` a Martin reference).

## Modeling decisions

* `NonnegKernel.minimalMartinBoundary` is defined intrinsically (minimal harmonic kernel of
  reference mass one); the description through exit laws is the theorem
  `NonnegKernel.mem_minimalMartinBoundary_iff`. The normalisation by the reference mass picks one
  point on each minimal ray; at a Martin reference of finite support it holds at every point with
  minimal harmonic kernel.
* The h-process of `h` is read on the index of `K` (`NonnegKernel.hProcessPathLaw`), so that the
  path laws of different functions live on one path space and are compared on cylinders; the
  representing measure is `NonnegKernel.martinRepresentingMeasure` of the h-process module.
* The proof that a minimal point exits at itself uses no path argument: a part of the representing
  measure represents a harmonic function below `K_π(·, ξ)`, hence a multiple of it, and the kernel
  determines a boundary point.
* The carrying theorem uses no martingale convergence: conditioning (the Markov property at a fixed
  time, and a Martin limit unchanged by a shift in time) and the mixture (cylinder masses linear in
  the harmonic function) give `ν (B ∩ B') = ∫⁻ η in B, P^η(limit ∈ B') ∂ν` for all measurable `B`,
  `B'`, so `P^η(limit ∈ B')` is the indicator of `B'` at `η` for `ν`-almost every `η`; a countable
  basis of the compactification then makes the exit law of `η`'s process the point mass at `η`.
* The family `η ↦ P^η` is measured on the set of points with harmonic kernel and set to zero off
  it: there the cylinders through the cemetery have mass zero, which is the case the proofs use.

## Scope

* The theorems on representing measures, conditioning, mixtures, the carrying theorem and the
  measurability of the minimal boundary take `ι` countable; the results on minimal harmonic
  functions and the definition of the minimal boundary take no hypothesis on `ι` or `K`.
* The carrying theorem is stated for harmonic functions of finite reference mass; excessive
  functions (whose representing measure also gives mass to embedded states) are not treated here.
* Uniqueness of representing measures is not treated here.
* The measurability of `η ↦ P^η` is not stated off the set of points with harmonic kernel.
* A boundary point whose kernel is excessive and not harmonic is not exhibited here.

## References

G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
E. B. Dynkin, *Boundary theory of Markov processes (the discrete case)*, Russian Math. Surveys 24
(1969) 1–42; W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

minimal harmonic function, minimal Martin boundary, Martin boundary, representing measure,
h-process, exit law
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Filter

namespace NonnegKernel

variable {ι : Type*}

open MartinCompactification

/-! ## Minimal harmonic functions -/

section Minimal

variable {K : NonnegKernel ι} {u v w : ι → ℝ≥0∞}

/-- A function `u` is **minimal harmonic** for `K` when it is harmonic, not zero, finite at every
state, and every harmonic function below it is a constant multiple of it. -/
def IsMinimalHarmonic (K : NonnegKernel ι) (u : ι → ℝ≥0∞) : Prop :=
  IsHarmonic K u ∧ u ≠ 0 ∧ (∀ i, u i ≠ ⊤) ∧
    ∀ v, IsHarmonic K v → v ≤ u → ∃ c : ℝ≥0∞, v = c • u

/-- **Establishing minimality** from multiples of at most one: a harmonic `u`, not zero and finite
at every state, every harmonic function below which is `c • u` with `c ≤ 1`, is minimal
harmonic. -/
theorem IsMinimalHarmonic.of_forall_le (hu : IsHarmonic K u) (h0 : u ≠ 0)
    (hfin : ∀ i, u i ≠ ⊤)
    (h : ∀ v, IsHarmonic K v → v ≤ u → ∃ c : ℝ≥0∞, c ≤ 1 ∧ v = c • u) :
    IsMinimalHarmonic K u :=
  ⟨hu, h0, hfin, fun v hv hle => by
    obtain ⟨c, -, hc⟩ := h v hv hle
    exact ⟨c, hc⟩⟩

theorem IsMinimalHarmonic.isHarmonic (hu : IsMinimalHarmonic K u) : IsHarmonic K u := hu.1

theorem IsMinimalHarmonic.ne_zero (hu : IsMinimalHarmonic K u) : u ≠ 0 := hu.2.1

theorem IsMinimalHarmonic.ne_top (hu : IsMinimalHarmonic K u) (i : ι) : u i ≠ ⊤ := hu.2.2.1 i

/-- A state where a minimal harmonic function is positive. -/
theorem IsMinimalHarmonic.exists_ne_zero (hu : IsMinimalHarmonic K u) : ∃ i, u i ≠ 0 := by
  by_contra h
  push Not at h
  exact hu.ne_zero (funext h)

/-- **The multiple is unique**: for `u` minimal harmonic, `c • u = d • u` forces `c = d`. -/
theorem IsMinimalHarmonic.smul_left_injective (hu : IsMinimalHarmonic K u) {c d : ℝ≥0∞}
    (h : c • u = d • u) : c = d := by
  obtain ⟨i, hi⟩ := hu.exists_ne_zero
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact (ENNReal.mul_left_inj hi (hu.ne_top i)).1 this

/-- **Below a minimal harmonic function**, every harmonic function is `c • u` with `c ≤ 1`. -/
theorem IsMinimalHarmonic.exists_le_one (hu : IsMinimalHarmonic K u) (hv : IsHarmonic K v)
    (hle : v ≤ u) : ∃ c : ℝ≥0∞, c ≤ 1 ∧ v = c • u := by
  obtain ⟨c, hc⟩ := hu.2.2.2 v hv hle
  refine ⟨c, ?_, hc⟩
  obtain ⟨i, hi⟩ := hu.exists_ne_zero
  have := hle i
  rw [hc, Pi.smul_apply, smul_eq_mul] at this
  exact (ENNReal.mul_le_mul_iff_left hi (hu.ne_top i)).mp (by rwa [one_mul])

/-- A positive finite multiple of a minimal harmonic function is minimal harmonic. -/
theorem IsMinimalHarmonic.smul (hu : IsMinimalHarmonic K u) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) : IsMinimalHarmonic K (c • u) := by
  refine ⟨IsHarmonic.const_smul hu.isHarmonic c, fun h => hu.ne_zero ?_, fun i => ?_,
    fun v hv hle => ?_⟩
  · funext i
    have := congrFun h i
    simpa [hc0] using this
  · simpa [smul_eq_mul] using ENNReal.mul_ne_top hct (hu.ne_top i)
  · have hle' : c⁻¹ • v ≤ u := fun i => by
      have := hle i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      calc c⁻¹ * v i ≤ c⁻¹ * (c * u i) := mul_le_mul_right this _
        _ = u i := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    obtain ⟨d, hd⟩ := hu.2.2.2 _ (IsHarmonic.const_smul hv _) hle'
    refine ⟨d, funext fun i => ?_⟩
    have := congrFun hd i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    calc v i = c * (c⁻¹ * v i) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
      _ = d * (c * u i) := by rw [this]; ring

/-- **A minimal harmonic function is not a sum of two non-proportional harmonic functions**: if
`v + w = u` with `v`, `w` harmonic, both are multiples of `u`. -/
theorem IsMinimalHarmonic.exists_smul_of_add_eq (hu : IsMinimalHarmonic K u)
    (hv : IsHarmonic K v) (hw : IsHarmonic K w) (h : v + w = u) :
    (∃ c : ℝ≥0∞, c ≤ 1 ∧ v = c • u) ∧ ∃ c : ℝ≥0∞, c ≤ 1 ∧ w = c • u :=
  ⟨hu.exists_le_one hv (h ▸ le_add_right le_rfl),
    hu.exists_le_one hw (h ▸ le_add_left le_rfl)⟩

end Minimal

/-! ## The minimal Martin boundary -/

section Boundary

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

variable (K π) in
/-- The **minimal Martin boundary**: the boundary points `ξ` whose kernel `K_π(·, ξ)` is minimal
harmonic and has reference mass `∑' o, π o * K_π(o, ξ)` equal to one. -/
def minimalMartinBoundary : Set (MartinCompactification K π) :=
  {ξ | ξ ∈ martinBoundary K π ∧ IsMinimalHarmonic K (fun x => martinKernelAt x ξ) ∧
    ∑' o, π o * martinKernelAt o ξ = 1}

theorem minimalMartinBoundary_subset_martinBoundary :
    minimalMartinBoundary K π ⊆ martinBoundary K π := fun _ h => h.1

/-- **At a Martin reference of finite support the normalisation is automatic**: a boundary point is
in the minimal boundary exactly when its kernel is minimal harmonic. -/
theorem mem_minimalMartinBoundary_iff_of_finite (hπ : IsMartinReference K π)
    (hfin : (Function.support π).Finite) {ξ : MartinCompactification K π} :
    ξ ∈ minimalMartinBoundary K π ↔
      ξ ∈ martinBoundary K π ∧ IsMinimalHarmonic K (fun x => martinKernelAt x ξ) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, tsum_mul_martinKernelAt_eq_one_of_finite hπ hfin ξ⟩⟩

end Boundary

/-! ## The representing measure, read through its kernels -/

section Representing

variable [Countable ι] {K : NonnegKernel ι} {π h : ι → ℝ≥0∞}

/-- **The action of `K` under the representing measure**: for a Martin reference `π` and `h`
excessive, finite, of finite reference mass, integrating `K • K_π(·, η)` at `x` against the
representing measure gives `(K • h) x`. -/
theorem lintegral_smul_martinKernelAt_martinRepresentingMeasure (hπ : IsMartinReference K π)
    (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) (x : ι) :
    ∫⁻ η, (K • fun y => martinKernelAt y η) x ∂martinRepresentingMeasure K π hh hfin =
      (K • h) x := by
  simp only [smul_apply]
  rw [lintegral_tsum fun y => ((measurable_martinKernelAt y).const_mul _).aemeasurable]
  refine tsum_congr fun y => ?_
  rw [lintegral_const_mul _ (measurable_martinKernelAt y),
    ← lintegral_martinKernelAt_martinRepresentingMeasure hπ hh hfin hm y]

/-- **Almost every kernel of the representing measure has reference mass one**: for a Martin
reference `π` and `h` excessive, finite, of finite reference mass. -/
theorem ae_tsum_mul_martinKernelAt_eq_one (hπ : IsMartinReference K π) (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) :
    ∀ᵐ η ∂martinRepresentingMeasure K π hh hfin, ∑' o, π o * martinKernelAt o η = 1 := by
  have hmeas : Measurable fun η : MartinCompactification K π => ∑' o, π o * martinKernelAt o η :=
    Measurable.tsum fun o => (measurable_martinKernelAt o).const_mul _
  have hint : ∫⁻ η, ∑' o, π o * martinKernelAt o η ∂martinRepresentingMeasure K π hh hfin =
      ∑' o, π o * h o := by
    rw [lintegral_tsum fun o => ((measurable_martinKernelAt o).const_mul _).aemeasurable]
    refine tsum_congr fun o => ?_
    rw [lintegral_const_mul _ (measurable_martinKernelAt o),
      ← lintegral_martinKernelAt_martinRepresentingMeasure hπ hh hfin hm o]
  have := ae_eq_of_ae_le_of_lintegral_le (f := fun η => ∑' o, π o * martinKernelAt o η)
    (g := fun _ => (1 : ℝ≥0∞)) (Eventually.of_forall fun η => tsum_mul_martinKernelAt_le_one hπ η)
    (by rw [hint]; exact hm) aemeasurable_const
    (by rw [hint, lintegral_const, one_mul, martinRepresentingMeasure_univ])
  exact this

/-- **Almost every kernel of the representing measure of a harmonic function is harmonic**: for a
Martin reference `π` and `h` harmonic, finite, of finite reference mass, `K_π(·, η)` is harmonic for
almost every `η`. -/
theorem ae_isHarmonic_martinKernelAt (hπ : IsMartinReference K π) (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) :
    ∀ᵐ η ∂martinRepresentingMeasure K π hh.isExcessive hfin,
      IsHarmonic K fun x => martinKernelAt x η := by
  have hx : ∀ x, ∀ᵐ η ∂martinRepresentingMeasure K π hh.isExcessive hfin,
      (K • fun y => martinKernelAt y η) x = martinKernelAt x η := by
    intro x
    refine ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun η =>
      isExcessive_martinKernelAt η x) ?_ (measurable_martinKernelAt x).aemeasurable ?_
    · rw [lintegral_smul_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm, hh]
      exact hfin x
    · rw [lintegral_smul_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm, hh,
        ← lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm x]
  filter_upwards [ae_all_iff.2 hx] with η hη
  exact funext hη

/-- **A mixture of harmonic kernels is harmonic**: for a measure `ν'` on the compactification
under which almost every kernel `K_π(·, η)` is harmonic, `x ↦ ∫⁻ η, K_π(x, η) ∂ν'` is harmonic. -/
theorem isHarmonic_lintegral_martinKernelAt {ν' : Measure (MartinCompactification K π)}
    (hν : ∀ᵐ η ∂ν', IsHarmonic K fun x => martinKernelAt x η) :
    IsHarmonic K fun x => ∫⁻ η, martinKernelAt x η ∂ν' := by
  funext x
  rw [smul_apply]
  have e : ∀ y, K x y * ∫⁻ η, martinKernelAt y η ∂ν' = ∫⁻ η, K x y * martinKernelAt y η ∂ν' :=
    fun y => (lintegral_const_mul _ (measurable_martinKernelAt y)).symm
  simp only [e]
  rw [← lintegral_tsum fun y => ((measurable_martinKernelAt y).const_mul _).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hν] with η hη
  have := congrFun hη x
  rwa [smul_apply] at this

/-- **A part of the representing measure represents a harmonic function**: for a Martin reference
`π`, `h` harmonic, finite, of finite reference mass, with representing measure `ν`, and a measurable
set `B`, `x ↦ ∫⁻ η in B, K_π(x, η) ∂ν` is harmonic. -/
theorem isHarmonic_setLIntegral_martinKernelAt (hπ : IsMartinReference K π) (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) (B : Set (MartinCompactification K π)) :
    IsHarmonic K fun x => ∫⁻ η in B, martinKernelAt x η
      ∂martinRepresentingMeasure K π hh.isExcessive hfin :=
  isHarmonic_lintegral_martinKernelAt
    (ae_restrict_of_ae (ae_isHarmonic_martinKernelAt hπ hh hfin hm))

/-- **A minimal boundary point is the exit point of its own process** (one direction of the
probabilistic characterisation): for a Martin reference `π` and a boundary point `ξ` with
`K_π(·, ξ)` minimal harmonic and of reference mass one, the representing measure of `K_π(·, ξ)` (the
exit law of its h-process from the masses `π · K_π(·, ξ)`) is the point mass at `ξ`. -/
theorem IsMinimalHarmonic.martinRepresentingMeasure_eq_dirac (hπ : IsMartinReference K π)
    {ξ : MartinCompactification K π} (hξ : ξ ∈ martinBoundary K π)
    (hmin : IsMinimalHarmonic K fun x => martinKernelAt x ξ)
    (hone : ∑' o, π o * martinKernelAt o ξ = 1) :
    martinRepresentingMeasure K π (isExcessive_martinKernelAt ξ)
      (fun x => martinKernelAt_ne_top hπ x ξ) = Measure.dirac ξ := by
  have hfin : ∀ x, martinKernelAt x ξ ≠ ⊤ := fun x => martinKernelAt_ne_top hπ x ξ
  have hm : ∑' o, π o * martinKernelAt o ξ ≠ ⊤ := by rw [hone]; exact ENNReal.one_ne_top
  have hh := hmin.isHarmonic
  set ν := martinRepresentingMeasure K π hh.isExcessive hfin with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm
  have hrep : ∀ x, martinKernelAt x ξ = ∫⁻ η, martinKernelAt x η ∂ν := fun x =>
    lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm x
  have hone' := ae_tsum_mul_martinKernelAt_eq_one hπ hh.isExcessive hfin hm
  have hB : ∀ B, MeasurableSet B → ∀ x,
      ∫⁻ η in B, martinKernelAt x η ∂ν = ν B * martinKernelAt x ξ := by
    intro B hBm
    have hhB := isHarmonic_setLIntegral_martinKernelAt hπ hh hfin hm B
    have hle : (fun x => ∫⁻ η in B, martinKernelAt x η ∂ν) ≤ fun x => martinKernelAt x ξ :=
      fun x => by
        change ∫⁻ η in B, martinKernelAt x η ∂ν ≤ martinKernelAt x ξ
        rw [hrep x]
        exact setLIntegral_le_lintegral _ _
    obtain ⟨c, hc⟩ := hmin.2.2.2 _ hhB hle
    have hmass : ∑' o, π o * ∫⁻ η in B, martinKernelAt o η ∂ν = ν B := by
      have e : ∀ o, π o * ∫⁻ η in B, martinKernelAt o η ∂ν =
          ∫⁻ η in B, π o * martinKernelAt o η ∂ν := fun o =>
        (lintegral_const_mul _ (measurable_martinKernelAt o)).symm
      simp only [e]
      rw [← lintegral_tsum fun o => ((measurable_martinKernelAt o).const_mul _).aemeasurable,
        lintegral_congr_ae (g := fun _ => 1) (ae_restrict_of_ae hone'), lintegral_const,
        one_mul, Measure.restrict_apply_univ]
    have hc' : c = ν B := by
      have e := congrArg (fun f : ι → ℝ≥0∞ => ∑' o, π o * f o) hc
      simp only [Pi.smul_apply, smul_eq_mul] at e
      rw [hmass] at e
      rw [e]
      simp_rw [mul_left_comm (π _) c]
      rw [ENNReal.tsum_mul_left, hone, mul_one]
    intro x
    rw [congrFun hc x, hc', Pi.smul_apply, smul_eq_mul]
  have hae : ∀ x, (fun η => martinKernelAt x η) =ᵐ[ν] fun _ => martinKernelAt x ξ := fun x =>
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_martinKernelAt x)
      measurable_const fun B hBm _ => by rw [hB B hBm x, setLIntegral_const, mul_comm]
  have hbd : ∀ᵐ η ∂ν, η ∈ martinBoundary K π :=
    mem_ae_iff.2 (hh.martinRepresentingMeasure_compl_martinBoundary hπ hfin)
  have hξae : ∀ᵐ η ∂ν, η = ξ := by
    filter_upwards [ae_all_iff.2 hae, hbd] with η h1 h2
    exact injOn_martinKernelAt h2 hξ (funext h1)
  rw [Measure.eq_smul_dirac_of_ae_eq hξae, martinRepresentingMeasure_univ, hone, one_smul]

end Representing

/-! ## The path law of the h-process read on the index of `K` -/

section PathLaw

variable {K : NonnegKernel ι} {π h : ι → ℝ≥0∞}

/-- **Telescoping a Doob transform along a path**: for `g` positive and finite,
`g (q 0) * ∏ K^g (q i) (q (i+1)) = (∏ K (q i) (q (i+1))) * g (q m)`. -/
theorem mul_prod_doobTransform {κ : Type*} (L : NonnegKernel κ) {g : κ → ℝ≥0∞}
    (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) (q : ℕ → κ) (m : ℕ) :
    g (q 0) * ∏ i ∈ Finset.range m, L.doobTransform g (q i) (q (i + 1)) =
      (∏ i ∈ Finset.range m, L (q i) (q (i + 1))) * g (q m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, doobTransform_apply]
    calc (∏ i ∈ Finset.range m, L (q i) (q (i + 1))) * g (q m) *
          (L (q m) (q (m + 1)) * g (q (m + 1)) / g (q m))
        = (∏ i ∈ Finset.range m, L (q i) (q (i + 1))) * L (q m) (q (m + 1)) * g (q (m + 1)) *
          (g (q m) * (g (q m))⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (hpos _) (hfin _), mul_one]

/-- The map reading a path of a chain on a subset `C` as a path on `ι` is measurable. -/
theorem measurable_map_val (C : Set ι) :
    Measurable fun (ω : ℕ → Option C) (n : ℕ) => (ω n).map Subtype.val :=
  measurable_pi_lambda _ fun n =>
    (Measurable.of_discrete (f := fun o : Option C => o.map Subtype.val)).comp
      (measurable_pi_apply n)

variable (K π) in
/-- **The path law of the h-process on the index of `K`**: for `h` excessive, the path law of the
h-process from the masses `π · h`, its paths read on `ι` (a state of the support of `h` as itself,
the cemetery as the cemetery). -/
def hProcessPathLaw (hh : IsExcessive K h) : Measure (ℕ → Option ι) :=
  (pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
    hh.isSubstochastic_hProcess
    (Measure.sum fun i : Function.support h => (π i * h i) • Measure.dirac (some i))).map
      fun ω n => (ω n).map Subtype.val

/-- The path law of the h-process of an excessive `h` has total mass the reference mass of `h`. -/
theorem hProcessPathLaw_univ (hh : IsExcessive K h) :
    hProcessPathLaw K π hh Set.univ = ∑' o, π o * h o := by
  rw [hProcessPathLaw, Measure.map_apply (measurable_map_val _) MeasurableSet.univ,
    Set.preimage_univ, pathLaw_univ, Measure.sum_apply _ MeasurableSet.univ,
    ← tsum_support_mul_eq]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- A path that leaves the support of an excessive function does not come back: the weight
`(∏ K) * h (p m)` of a path through a zero of `h` vanishes. -/
theorem IsExcessive.prod_mul_eq_zero_of_notMem (hh : IsExcessive K h) (p : ℕ → ι) :
    ∀ m, (∃ j ≤ m, p j ∉ Function.support h) →
      (∏ i ∈ Finset.range m, K (p i) (p (i + 1))) * h (p m) = 0 := by
  have hC := hh.entry_eq_zero_of_notMem_support
  intro m
  induction m with
  | zero =>
    rintro ⟨j, hj, hp⟩
    rw [Nat.le_zero.1 hj] at hp
    rw [Function.notMem_support.1 hp, mul_zero]
  | succ m ih =>
    rintro ⟨j, hj, hp⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · have e := ih ⟨j, Nat.lt_succ_iff.1 hj, hp⟩
      rw [Finset.prod_range_succ]
      rcases mul_eq_zero.1 e with e | e
      · rw [e, zero_mul, zero_mul]
      · by_cases hm : p (m + 1) ∈ Function.support h
        · rw [hC _ _ (Function.notMem_support.2 e) hm, mul_zero, zero_mul]
        · rw [Function.notMem_support.1 hm, mul_zero]
    · rw [Function.notMem_support.1 hp, mul_zero]

/-- A cylinder of paths on `ι` through states of a set `C`, read back on `C`. -/
theorem preimage_map_val_setOf_forall_le_eq {C : Set ι} (m : ℕ) (p : ℕ → ι) (q : ℕ → C)
    (hq : ∀ i ≤ m, (q i : ι) = p i) :
    (fun (ω : ℕ → Option C) (n : ℕ) => (ω n).map Subtype.val) ⁻¹'
      {ω | ∀ i ≤ m, ω i = some (p i)} = {ω | ∀ i ≤ m, ω i = some (q i)} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine forall₂_congr fun i hi => ?_
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, hap⟩
    rw [ha]
    exact congrArg some (Subtype.ext (hap.trans (hq i hi).symm))
  · intro hω
    exact ⟨q i, hω, hq i hi⟩

/-- **The cylinders of the path law of the h-process**: for `h` excessive and finite, the mass of
the paths through the states `p 0, …, p m` is `π (p 0) * (∏ K (p i) (p (i+1))) * h (p m)`. -/
theorem hProcessPathLaw_setOf_forall_le_eq_some (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (m : ℕ) (p : ℕ → ι) :
    hProcessPathLaw K π hh {ω | ∀ i ≤ m, ω i = some (p i)} =
      π (p 0) * (∏ i ∈ Finset.range m, K (p i) (p (i + 1))) * h (p m) := by
  rw [hProcessPathLaw, Measure.map_apply (measurable_map_val _)
    (measurableSet_setOf_forall_le_eq m _)]
  by_cases hall : ∀ i ≤ m, p i ∈ Function.support h
  · set q : ℕ → Function.support h := fun i =>
      if hi : i ≤ m then ⟨p i, hall i hi⟩ else ⟨p 0, hall 0 (Nat.zero_le _)⟩ with hq
    have hqi : ∀ i ≤ m, (q i : ι) = p i := fun i hi => by simp [hq, hi]
    have hset := preimage_map_val_setOf_forall_le_eq m p q hqi
    have e := mul_prod_doobTransform (K.restrict (Function.support h))
      (g := fun i : Function.support h => h i) (fun i => Function.mem_support.1 i.2)
      (fun i => hfin i) q m
    rw [hset, pathLaw_setOf_forall_le_eq_some, Measure.sum_apply _ (measurableSet_singleton _),
      tsum_eq_single (q 0) fun i hi => by
        rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa using hi), smul_zero],
      Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one, mul_assoc,
      e, hqi 0 (Nat.zero_le _), hqi m le_rfl, ← mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [restrict_apply, hqi i (Finset.mem_range.1 hi).le, hqi (i + 1) (Finset.mem_range.1 hi)]
  · push Not at hall
    obtain ⟨j, hj, hp⟩ := hall
    have hempty : (fun (ω : ℕ → Option (Function.support h)) (n : ℕ) => (ω n).map Subtype.val) ⁻¹'
        {ω | ∀ i ≤ m, ω i = some (p i)} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hω
      obtain ⟨a, -, hap⟩ := Option.map_eq_some_iff.1 (hω j hj)
      exact hp (hap ▸ a.2)
    rw [hempty, measure_empty, mul_assoc, hh.prod_mul_eq_zero_of_notMem p m ⟨j, hj, hp⟩,
      mul_zero]

/-- **The path law of a finite harmonic function's h-process never reaches the cemetery**: a
cylinder through the cemetery has mass zero. -/
theorem IsHarmonic.hProcessPathLaw_setOf_forall_le_eq_of_none [Countable ι] (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) {m : ℕ} {p : ℕ → Option ι} {j : ℕ} (hj : j ≤ m) (hp : p j = none) :
    hProcessPathLaw K π hh.isExcessive {ω | ∀ i ≤ m, ω i = p i} = 0 := by
  rw [hProcessPathLaw, Measure.map_apply (measurable_map_val _)
    (measurableSet_setOf_forall_le_eq m _)]
  refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hh.ae_hProcess_survives hfin _
    (sum_smul_dirac_some_none _)))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  intro hs
  have e := hω j hj
  rw [hp] at e
  exact hs j (Option.map_eq_none_iff.1 e)

/-- On an empty index the compactification is empty. -/
theorem isEmpty_martinCompactification [IsEmpty ι] : IsEmpty (MartinCompactification K π) :=
  ⟨fun ⟨p, hp⟩ => by
    rw [Set.range_eq_empty, closure_empty] at hp
    exact hp⟩

/-- **The Martin limit of a convergent path**: a path through the states `y 0, y 1, …` whose
embedded states converge to `ξ` has Martin limit `ξ`. -/
theorem martinLimit_eq_of_tendsto [Nonempty ι] {ω : ℕ → Option ι} {y : ℕ → ι}
    {ξ : MartinCompactification K π} (hy : ∀ n, ω n = some (y n))
    (ht : Tendsto (fun n => ofIndex K π (y n)) atTop (𝓝 ξ)) : martinLimit K π ω = ξ :=
  Tendsto.limUnder_eq (ht.congr fun n => by
    rw [lastStateUpTo_of_ne_none (by rw [hy n]; exact Option.some_ne_none _), hy n,
      Option.getD_some])

/-- **The exit law of a harmonic function's h-process is the image of its path law** read on the
index of `K`: from every initial measure with no mass at the cemetery, the exit law is the law of
`NonnegKernel.martinLimit K π` under the path law of the h-process, its paths read on `ι`. Here `π`
is a Martin reference and `h` is finite at every state. -/
theorem IsHarmonic.hProcessExitLaw_eq_map [Countable ι] [Nonempty ι]
    (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤)
    (μ : Measure (Option (Function.support h))) (h0 : μ {none} = 0) :
    hProcessExitLaw K π hh.isExcessive hfin μ =
      ((pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
        hh.isExcessive.isSubstochastic_hProcess μ).map
          fun ω n => (ω n).map Subtype.val).map (martinLimit K π) := by
  by_cases hne : Nonempty (Function.support h)
  · have hC := hh.isExcessive.entry_eq_zero_of_notMem_support
    have hpos : ∀ i : Function.support h, h i ≠ 0 := fun i => Function.mem_support.1 i.2
    have hΦ := measurable_ofRestrictDoobTransform hC hpos (fun i => hfin i) (π := π)
    rw [hProcessExitLaw_of_nonempty, martinExitLaw,
      Measure.map_map (measurable_martinLimit π) (measurable_map_val _),
      Measure.map_map hΦ (measurable_martinLimit _)]
    refine Measure.map_congr ?_
    filter_upwards [hh.isExcessive.ae_tendsto_hProcess_of_nonempty hπ hfin μ,
      hh.ae_hProcess_survives hfin μ h0] with ω hω hs
    obtain ⟨-, ht⟩ := hω hs
    obtain ⟨x₀⟩ := hne
    have hy : ∀ n, ω n = some ((ω n).getD x₀) := fun n => by
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hs n)
      rw [ha]
      rfl
    exact (martinLimit_eq_of_tendsto (fun n => by
      change (ω n).map Subtype.val = _
      rw [hy n]
      rfl) (ht _ hy)).symm
  · have hμ : μ = 0 := Measure.ext fun s _ => measure_mono_null (fun o _ => by
      cases o with
      | none => rfl
      | some a => exact (hne ⟨a⟩).elim) h0
    have hz : pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
        hh.isExcessive.isSubstochastic_hProcess μ = 0 := by
      rw [← Measure.measure_univ_eq_zero, pathLaw_univ, hμ, Measure.coe_zero, Pi.zero_apply]
    rw [hz, Measure.map_zero, Measure.map_zero, hProcessExitLaw_of_isEmpty _ _ _ _ hne]

/-- **The representing measure is the image of the path law** under the Martin limit: for a Martin
reference `π` and `h` harmonic and finite, the representing measure is the law of
`NonnegKernel.martinLimit K π` under `NonnegKernel.hProcessPathLaw`. -/
theorem martinRepresentingMeasure_eq_map_hProcessPathLaw [Countable ι] [Nonempty ι]
    (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) :
    martinRepresentingMeasure K π hh.isExcessive hfin =
      (hProcessPathLaw K π hh.isExcessive).map (martinLimit K π) :=
  hh.hProcessExitLaw_eq_map hπ hfin _ (sum_smul_dirac_some_none _)

/-- The representing measure depends on `h` only. -/
theorem martinRepresentingMeasure_congr {h' : ι → ℝ≥0∞} (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) (hh' : IsExcessive K h') (hfin' : ∀ i, h' i ≠ ⊤) (e : h = h') :
    martinRepresentingMeasure K π hh hfin = martinRepresentingMeasure K π hh' hfin' := by
  subst e
  rfl

/-- **The representing measure is additive** on finite harmonic functions of finite reference mass.
Here `π` is a Martin reference. -/
theorem martinRepresentingMeasure_add [Countable ι] (hπ : IsMartinReference K π) {h₁ h₂ : ι → ℝ≥0∞}
    (hh₁ : IsHarmonic K h₁) (hh₂ : IsHarmonic K h₂) (hfin₁ : ∀ i, h₁ i ≠ ⊤)
    (hfin₂ : ∀ i, h₂ i ≠ ⊤) (hm₁ : ∑' o, π o * h₁ o ≠ ⊤) (hm₂ : ∑' o, π o * h₂ o ≠ ⊤)
    (hh : IsHarmonic K (h₁ + h₂)) (hfin : ∀ i, (h₁ + h₂) i ≠ ⊤) :
    martinRepresentingMeasure K π hh.isExcessive hfin =
      martinRepresentingMeasure K π hh₁.isExcessive hfin₁ +
        martinRepresentingMeasure K π hh₂.isExcessive hfin₂ := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    have : IsEmpty (MartinCompactification K π) := isEmpty_martinCompactification
    exact Measure.ext fun s _ => by simp [Set.eq_empty_of_isEmpty s]
  rw [martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hh hfin,
    martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hh₁ hfin₁,
    martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hh₂ hfin₂,
    ← Measure.map_add _ _ (measurable_martinLimit π)]
  congr 1
  have : IsFiniteMeasure (hProcessPathLaw K π hh.isExcessive) := ⟨by
    rw [hProcessPathLaw_univ]
    simp only [Pi.add_apply, mul_add]
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.2 ⟨hm₁.lt_top, hm₂.lt_top⟩⟩
  refine ext_of_setOf_forall_le_eq fun m p => ?_
  rw [Measure.add_apply]
  by_cases hn : ∃ j ≤ m, p j = none
  · obtain ⟨j, hj, hp⟩ := hn
    rw [hh.hProcessPathLaw_setOf_forall_le_eq_of_none hfin hj hp,
      hh₁.hProcessPathLaw_setOf_forall_le_eq_of_none hfin₁ hj hp,
      hh₂.hProcessPathLaw_setOf_forall_le_eq_of_none hfin₂ hj hp, add_zero]
  · push Not at hn
    obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.1 (hn 0 (Nat.zero_le _))
    have hset : {ω : ℕ → Option ι | ∀ i ≤ m, ω i = p i} =
        {ω | ∀ i ≤ m, ω i = some ((p i).getD x₀)} := by
      ext ω
      refine forall₂_congr fun i hi => ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hn i hi)
      rw [hy, Option.getD_some]
    rw [hset, hProcessPathLaw_setOf_forall_le_eq_some _ hfin,
      hProcessPathLaw_setOf_forall_le_eq_some _ hfin₁,
      hProcessPathLaw_setOf_forall_le_eq_some _ hfin₂, Pi.add_apply, mul_add]

/-- **The representing measure is monotone**: for harmonic `v ≤ h`, finite, with `h` of finite
reference mass, the representing measure of `v` is at most that of `h`. Here `π` is a Martin
reference. -/
theorem martinRepresentingMeasure_mono [Countable ι] (hπ : IsMartinReference K π)
    {v : ι → ℝ≥0∞} (hv : IsHarmonic K v) (hh : IsHarmonic K h) (hfinv : ∀ i, v i ≠ ⊤)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) (hle : v ≤ h) :
    martinRepresentingMeasure K π hv.isExcessive hfinv ≤
      martinRepresentingMeasure K π hh.isExcessive hfin := by
  set w : ι → ℝ≥0∞ := fun x => h x - v x with hw
  have hvw : v + w = h := funext fun x => add_tsub_cancel_of_le (hle x)
  have hww : IsHarmonic K w := by
    funext x
    have e := congrFun (show K • (v + w) = v + w by rw [hvw]; exact hh) x
    rw [smul_add, Pi.add_apply, Pi.add_apply, hv] at e
    exact (ENNReal.add_right_inj (hfinv x)).1 e
  have hfinw : ∀ i, w i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hfin i) tsub_le_self
  have hmle : ∀ u ≤ h, ∑' o, π o * u o ≠ ⊤ := fun u hu =>
    ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum fun o => mul_le_mul_right (hu o) _)
  have hadd : IsHarmonic K (v + w) := by rw [hvw]; exact hh
  have hfinadd : ∀ i, (v + w) i ≠ ⊤ := by rw [hvw]; exact hfin
  rw [martinRepresentingMeasure_congr hh.isExcessive hfin hadd.isExcessive hfinadd hvw.symm,
    martinRepresentingMeasure_add hπ hv hww hfinv hfinw (hmle v hle)
      (hmle w fun i => tsub_le_self) hadd hfinadd]
  exact Measure.le_add_right le_rfl

end PathLaw

/-! ## The probabilistic characterisation of minimal points -/

section Characterisation

variable [Countable ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

/-- **A point that is the exit point of its own process is minimal** (the other direction of the
probabilistic characterisation): if `π` is a Martin reference, `K_π(·, ξ)` is harmonic of reference
mass one and its representing measure is the point mass at `ξ`, then `K_π(·, ξ)` is minimal
harmonic. -/
theorem isMinimalHarmonic_of_martinRepresentingMeasure_eq_dirac (hπ : IsMartinReference K π)
    {ξ : MartinCompactification K π} (hh : IsHarmonic K fun x => martinKernelAt x ξ)
    (hone : ∑' o, π o * martinKernelAt o ξ = 1)
    (hδ : martinRepresentingMeasure K π (isExcessive_martinKernelAt ξ)
      (fun x => martinKernelAt_ne_top hπ x ξ) = Measure.dirac ξ) :
    IsMinimalHarmonic K fun x => martinKernelAt x ξ := by
  have hfin : ∀ x, martinKernelAt x ξ ≠ ⊤ := fun x => martinKernelAt_ne_top hπ x ξ
  refine ⟨hh, fun h0 => ?_, hfin, fun v hv hle => ?_⟩
  · have e : ∑' o, π o * martinKernelAt o ξ = 0 := by
      simp only [show ∀ o, martinKernelAt o ξ = 0 from fun o => congrFun h0 o, mul_zero,
        tsum_zero]
    rw [hone] at e
    exact one_ne_zero e
  have hfinv : ∀ i, v i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hfin i) (hle i)
  have hm : ∑' o, π o * martinKernelAt o ξ ≠ ⊤ := by rw [hone]; exact ENNReal.one_ne_top
  have hmv : ∑' o, π o * v o ≠ ⊤ :=
    ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum fun o => mul_le_mul_right (hle o) _)
  have hmono := martinRepresentingMeasure_mono hπ hv hh hfinv hfin hm hle
  rw [hδ] at hmono
  set ν := martinRepresentingMeasure K π hv.isExcessive hfinv
  have hnull : ν {ξ}ᶜ = 0 := le_antisymm ((hmono _).trans (by
    rw [Measure.dirac_apply' _ (measurableSet_singleton ξ).compl,
      Set.indicator_of_notMem (by simp)])) zero_le
  have hae : ∀ᵐ η ∂ν, η = ξ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with η hη
    simpa using hη
  refine ⟨ν Set.univ, funext fun x => ?_⟩
  have e := congrArg (fun m : Measure (MartinCompactification K π) =>
    ∫⁻ η, martinKernelAt x η ∂m) (Measure.eq_smul_dirac_of_ae_eq hae)
  refine (lintegral_martinKernelAt_martinRepresentingMeasure hπ hv.isExcessive hfinv hmv x).trans
    (e.trans ?_)
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_martinKernelAt x)]
  rfl

/-- **The probabilistic characterisation of minimal points**: for a Martin reference `π` and a
boundary point `ξ` whose kernel `K_π(·, ξ)` is harmonic of reference mass one, the kernel is minimal
harmonic exactly when its representing measure (the exit law of its h-process from the masses
`π · K_π(·, ξ)`) is the point mass at `ξ`. -/
theorem isMinimalHarmonic_iff_martinRepresentingMeasure_eq_dirac (hπ : IsMartinReference K π)
    {ξ : MartinCompactification K π} (hξ : ξ ∈ martinBoundary K π)
    (hh : IsHarmonic K fun x => martinKernelAt x ξ) (hone : ∑' o, π o * martinKernelAt o ξ = 1) :
    IsMinimalHarmonic K (fun x => martinKernelAt x ξ) ↔
      martinRepresentingMeasure K π (isExcessive_martinKernelAt ξ)
        (fun x => martinKernelAt_ne_top hπ x ξ) = Measure.dirac ξ :=
  ⟨fun hmin => hmin.martinRepresentingMeasure_eq_dirac hπ hξ hone,
    isMinimalHarmonic_of_martinRepresentingMeasure_eq_dirac hπ hh hone⟩

/-- **The minimal boundary through exit laws**: a point is in the minimal Martin boundary exactly
when it is a boundary point with harmonic kernel of reference mass one whose representing measure is
the point mass at it. Here `π` is a Martin reference. -/
theorem mem_minimalMartinBoundary_iff (hπ : IsMartinReference K π)
    {ξ : MartinCompactification K π} :
    ξ ∈ minimalMartinBoundary K π ↔ ξ ∈ martinBoundary K π ∧
      IsHarmonic K (fun x => martinKernelAt x ξ) ∧ ∑' o, π o * martinKernelAt o ξ = 1 ∧
      martinRepresentingMeasure K π (isExcessive_martinKernelAt ξ)
        (fun x => martinKernelAt_ne_top hπ x ξ) = Measure.dirac ξ :=
  ⟨fun h => ⟨h.1, h.2.1.isHarmonic, h.2.2,
      h.2.1.martinRepresentingMeasure_eq_dirac hπ h.1 h.2.2⟩,
    fun h => ⟨h.1, isMinimalHarmonic_of_martinRepresentingMeasure_eq_dirac hπ h.2.1 h.2.2.1
      h.2.2.2, h.2.2.1⟩⟩

end Characterisation

/-! ## Conditioning an h-process on its exit set -/

section Conditioning

variable [Countable ι] {K : NonnegKernel ι} {π h : ι → ℝ≥0∞}

/-- **The Martin limit does not see a shift in time**: under the path law of a harmonic function's
h-process from an initial measure with no mass at the cemetery, almost every path read on `ι` has
the Martin limit of its shift by `m`. Here `π` is a Martin reference and `h` is finite at every
state. -/
theorem IsHarmonic.ae_martinLimit_shift [Nonempty ι] (hπ : IsMartinReference K π)
    (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) (μ : Measure (Option (Function.support h)))
    (h0 : μ {none} = 0) (m : ℕ) :
    ∀ᵐ ω ∂pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      hh.isExcessive.isSubstochastic_hProcess μ,
      martinLimit K π (fun k => (ω (m + k)).map Subtype.val) =
        martinLimit K π fun n => (ω n).map Subtype.val := by
  by_cases hne : Nonempty (Function.support h)
  · filter_upwards [hh.isExcessive.ae_tendsto_hProcess_of_nonempty hπ hfin μ,
      hh.ae_hProcess_survives hfin μ h0] with ω hω hs
    obtain ⟨-, ht⟩ := hω hs
    obtain ⟨x₀⟩ := hne
    have hy : ∀ n, ω n = some ((ω n).getD x₀) := fun n => by
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hs n)
      rw [ha]
      rfl
    have hy' : ∀ n, (ω n).map Subtype.val = some ((ω n).getD x₀ : ι) := fun n => by
      rw [hy n]
      rfl
    have hshift : Tendsto (fun k => m + k) atTop atTop :=
      (tendsto_add_atTop_nat m).congr fun k => add_comm k m
    rw [martinLimit_eq_of_tendsto (fun k => hy' (m + k)) ((ht _ hy).comp hshift),
      martinLimit_eq_of_tendsto hy' (ht _ hy)]
  · have hnone : ∀ o : Option (Function.support h), o = none := fun o => by
      cases o with
      | none => rfl
      | some a => exact (hne ⟨a⟩).elim
    exact Eventually.of_forall fun ω => congrArg _ (funext fun k => by
      rw [hnone (ω (m + k)), hnone (ω k)])

/-- **Conditioning an h-process on its exit set**: for `h` harmonic, finite, of finite reference
mass, with representing measure `ν`, and a measurable set `B`, the path law of the h-process of
`h_B x = ∫⁻ η in B, K_π(x, η) ∂ν` is the path law of the h-process of `h` restricted to the paths
whose Martin limit lies in `B`. Here `π` is a Martin reference. -/
theorem hProcessPathLaw_setLIntegral_eq_restrict [Nonempty ι] (hπ : IsMartinReference K π)
    (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤)
    {B : Set (MartinCompactification K π)} (hB : MeasurableSet B)
    (hhB : IsExcessive K fun x => ∫⁻ η in B, martinKernelAt x η
      ∂martinRepresentingMeasure K π hh.isExcessive hfin) :
    hProcessPathLaw K π hhB =
      (hProcessPathLaw K π hh.isExcessive).restrict (martinLimit K π ⁻¹' B) := by
  set ν := martinRepresentingMeasure K π hh.isExcessive hfin with hν
  set g : ι → ℝ≥0∞ := fun x => ∫⁻ η in B, martinKernelAt x η ∂ν with hg
  have hgh : IsHarmonic K g := isHarmonic_setLIntegral_martinKernelAt hπ hh hfin hm B
  have hle : ∀ x, g x ≤ h x := fun x => by
    rw [lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm x]
    exact setLIntegral_le_lintegral _ _
  have hfing : ∀ x, g x ≠ ⊤ := fun x => ne_top_of_le_ne_top (hfin x) (hle x)
  have hmg : ∑' o, π o * g o ≠ ⊤ :=
    ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum fun o => mul_le_mul_right (hle o) _)
  have : IsFiniteMeasure (hProcessPathLaw K π hhB) :=
    ⟨by rw [hProcessPathLaw_univ]; exact hmg.lt_top⟩
  have hV := measurable_map_val (Function.support h)
  have hlimV : MeasurableSet ((fun ω n => (ω n).map Subtype.val) ⁻¹' (martinLimit K π ⁻¹' B) :
      Set (ℕ → Option (Function.support h))) :=
    hV (measurable_martinLimit π hB)
  refine ext_of_setOf_forall_le_eq fun m p => ?_
  rw [Measure.restrict_apply (measurableSet_setOf_forall_le_eq m p)]
  rcases setOf_forall_le_eq_cases m p with ⟨j, hj, hp⟩ | ⟨q, hq⟩
  · rw [hgh.hProcessPathLaw_setOf_forall_le_eq_of_none hfing hj hp]
    exact (measure_mono_null Set.inter_subset_left
      (hh.hProcessPathLaw_setOf_forall_le_eq_of_none hfin hj hp)).symm
  rw [hq, hProcessPathLaw_setOf_forall_le_eq_some _ hfing]
  by_cases hall : ∀ i ≤ m, q i ∈ Function.support h
  swap
  · push Not at hall
    obtain ⟨j, hj, hqj⟩ := hall
    have hqj' : q j ∉ Function.support g := fun hq' =>
      hqj (Function.mem_support.2 fun h0 => hq' (le_antisymm (h0 ▸ hle (q j)) zero_le))
    rw [mul_assoc, hgh.isExcessive.prod_mul_eq_zero_of_notMem q m ⟨j, hj, hqj'⟩, mul_zero]
    refine (measure_mono_null Set.inter_subset_left ?_).symm
    rw [hProcessPathLaw_setOf_forall_le_eq_some _ hfin, mul_assoc,
      hh.isExcessive.prod_mul_eq_zero_of_notMem q m ⟨j, hj, hqj⟩, mul_zero]
  set q' : ℕ → Function.support h := fun i =>
    if hi : i ≤ m then ⟨q i, hall i hi⟩ else ⟨q 0, hall 0 (Nat.zero_le _)⟩ with hq'
  have hqi : ∀ i ≤ m, (q' i : ι) = q i := fun i hi => by simp [hq', hi]
  have hset := preimage_map_val_setOf_forall_le_eq m q q' hqi
  have hcyl := hProcessPathLaw_setOf_forall_le_eq_some (π := π) hh.isExcessive hfin m q
  rw [hProcessPathLaw, Measure.map_apply hV (measurableSet_setOf_forall_le_eq m _), hset] at hcyl
  have hshift := hh.ae_martinLimit_shift hπ hfin
    (Measure.sum fun i : Function.support h => (π i * h i) • Measure.dirac (some i))
    (sum_smul_dirac_some_none _) m
  have hae : ((fun ω n => (ω n).map Subtype.val) ⁻¹' (martinLimit K π ⁻¹' B) :
      Set (ℕ → Option (Function.support h))) =ᵐ[pathLaw
        ((K.restrict (Function.support h)).doobTransform fun i => h i)
        hh.isExcessive.isSubstochastic_hProcess
        (Measure.sum fun i : Function.support h => (π i * h i) • Measure.dirac (some i))]
      (fun ω k => ω (m + k)) ⁻¹'
        ((fun ω n => (ω n).map Subtype.val) ⁻¹' (martinLimit K π ⁻¹' B)) := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [hshift] with ω hω
    change martinLimit K π _ ∈ B ↔ martinLimit K π _ ∈ B
    rw [hω]
  have hexit : pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      hh.isExcessive.isSubstochastic_hProcess (Measure.dirac (some (q' m)))
        ((fun ω n => (ω n).map Subtype.val) ⁻¹' (martinLimit K π ⁻¹' B)) = g (q m) / h (q m) := by
    rw [← Measure.map_apply hV (measurable_martinLimit π hB),
      ← Measure.map_apply (measurable_martinLimit π) hB,
      ← hh.hProcessExitLaw_eq_map hπ hfin _ (by simp),
      hProcessExitLaw_dirac_eq_withDensity hπ hh.isExcessive hfin hm, withDensity_apply _ hB]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ (measurable_martinKernelAt _), hqi m le_rfl]
  rw [hProcessPathLaw, Measure.map_apply hV ((measurableSet_setOf_forall_le_eq m _).inter
    (measurable_martinLimit π hB)), Set.preimage_inter, hset,
    measure_congr ((EventuallyEq.refl _ _).inter hae),
    pathLaw_inter_shift _ _ m (fun i => some (q' i)) hlimV, hcyl, hexit, mul_assoc _ (h (q m)),
    ENNReal.mul_div_cancel (hall m le_rfl) (hfin _)]

/-- **The representing measure of a part of a representing measure**: for `h` harmonic, finite, of
finite reference mass, with representing measure `ν`, and a measurable set `B`, the representing
measure of `x ↦ ∫⁻ η in B, K_π(x, η) ∂ν` is the restriction of `ν` to `B`. Here `π` is a Martin
reference. -/
theorem martinRepresentingMeasure_setLIntegral (hπ : IsMartinReference K π) (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) {B : Set (MartinCompactification K π)}
    (hB : MeasurableSet B)
    (hhB : IsExcessive K fun x => ∫⁻ η in B, martinKernelAt x η
      ∂martinRepresentingMeasure K π hh.isExcessive hfin)
    (hfinB : ∀ x, ∫⁻ η in B, martinKernelAt x η
      ∂martinRepresentingMeasure K π hh.isExcessive hfin ≠ ⊤) :
    martinRepresentingMeasure K π hhB hfinB =
      (martinRepresentingMeasure K π hh.isExcessive hfin).restrict B := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    have : IsEmpty (MartinCompactification K π) := isEmpty_martinCompactification
    exact Measure.ext fun s _ => by simp [Set.eq_empty_of_isEmpty s]
  have hgh := isHarmonic_setLIntegral_martinKernelAt hπ hh hfin hm B
  rw [martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hgh hfinB,
    hProcessPathLaw_setLIntegral_eq_restrict hπ hh hfin hm hB hgh.isExcessive,
    ← Measure.restrict_map (measurable_martinLimit π) hB,
    ← martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hh hfin]

end Conditioning

/-! ## The path law of a mixture of kernels -/

section Mixture

variable [Countable ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

/-- The points of the compactification with harmonic kernel form a measurable set. -/
theorem measurableSet_setOf_isHarmonic_martinKernelAt :
    MeasurableSet {η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η} := by
  have : {η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η} =
      ⋂ x, {η | (K • fun y => martinKernelAt y η) x = martinKernelAt x η} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact funext_iff
  rw [this]
  refine MeasurableSet.iInter fun x => measurableSet_eq_fun ?_ (measurable_martinKernelAt x)
  simp only [smul_apply]
  exact Measurable.tsum fun y => (measurable_martinKernelAt y).const_mul _

/-- **The path laws of the kernels' h-processes depend measurably on the point**: on the set of
points with harmonic kernel, `η ↦` the path law of the h-process of `K_π(·, η)` (from the masses
`π · K_π(·, η)`, read on `ι`) is measurable; it is set to zero off that set. Here `π` is a Martin
reference. -/
theorem measurable_indicator_hProcessPathLaw_martinKernelAt (hπ : IsMartinReference K π) :
    Measurable
      ({η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η}.indicator
        fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η)) := by
  set H := {η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η} with hHd
  have hH : MeasurableSet H := measurableSet_setOf_isHarmonic_martinKernelAt
  have hfinη : ∀ η : MartinCompactification K π, ∀ x, martinKernelAt x η ≠ ⊤ := fun η x =>
    martinKernelAt_ne_top hπ x η
  have happ : ∀ s, (fun η => H.indicator (fun η => hProcessPathLaw K π
      (isExcessive_martinKernelAt η)) η s) =
      H.indicator fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η) s := fun s =>
    funext fun η => by
      by_cases hη : η ∈ H
      · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη]
      · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη, Measure.coe_zero,
          Pi.zero_apply]
  have : ∀ η, IsFiniteMeasure (H.indicator (fun η => hProcessPathLaw K π
      (isExcessive_martinKernelAt η)) η) := fun η => by
    by_cases hη : η ∈ H
    · rw [Set.indicator_of_mem hη]
      refine ⟨?_⟩
      rw [hProcessPathLaw_univ]
      exact (tsum_mul_martinKernelAt_le_one hπ η).trans_lt ENNReal.one_lt_top
    · rw [Set.indicator_of_notMem hη]
      infer_instance
  refine measurable_measure_of_setOf_forall_le_eq (fun m p => ?_) ?_
  · rw [happ]
    rcases setOf_forall_le_eq_cases m p with ⟨j, hj, hp⟩ | ⟨q, hq⟩
    · have hzero : (H.indicator fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η)
          {ω | ∀ i ≤ m, ω i = p i}) = 0 := funext fun η => by
        by_cases hη : η ∈ H
        · have hη' : IsHarmonic K fun x => martinKernelAt x η := hη
          rw [Set.indicator_of_mem hη, Pi.zero_apply]
          exact hη'.hProcessPathLaw_setOf_forall_le_eq_of_none (hfinη η) hj hp
        · rw [Set.indicator_of_notMem hη, Pi.zero_apply]
      rw [hzero]
      exact measurable_const
    · rw [hq]
      refine Measurable.indicator ?_ hH
      have e : (fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η)
          {ω | ∀ i ≤ m, ω i = some (q i)}) = fun η =>
          π (q 0) * (∏ i ∈ Finset.range m, K (q i) (q (i + 1))) * martinKernelAt (q m) η :=
        funext fun η => hProcessPathLaw_setOf_forall_le_eq_some _ (hfinη η) m q
      rw [e]
      exact (measurable_martinKernelAt _).const_mul _
  · rw [happ]
    refine Measurable.indicator ?_ hH
    simp only [hProcessPathLaw_univ]
    exact Measurable.tsum fun o => (measurable_martinKernelAt o).const_mul _

/-- **The path law of a mixture of kernels** (the h-process of a mixture is the mixture of the
h-processes): for a measure `ν'` on the compactification under which almost every kernel `K_π(·, η)`
is harmonic, and `h x = ∫⁻ η, K_π(x, η) ∂ν'` of finite reference mass, the path law of the h-process
of `h` gives every measurable set of paths `S` the mass `∫⁻ η, P^η(S) ∂ν'`, with `P^η` the path law
of the h-process of `K_π(·, η)`. Here `π` is a Martin reference. -/
theorem hProcessPathLaw_lintegral_martinKernelAt (hπ : IsMartinReference K π)
    {ν' : Measure (MartinCompactification K π)}
    (hν : ∀ᵐ η ∂ν', IsHarmonic K fun x => martinKernelAt x η)
    (hm : ∑' o, π o * ∫⁻ η, martinKernelAt o η ∂ν' ≠ ⊤)
    (hh : IsExcessive K fun x => ∫⁻ η, martinKernelAt x η ∂ν')
    {S : Set (ℕ → Option ι)} (hS : MeasurableSet S) :
    hProcessPathLaw K π hh S =
      ∫⁻ η, hProcessPathLaw K π (isExcessive_martinKernelAt η) S ∂ν' := by
  set H := {η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η} with hHd
  set κ := H.indicator fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η) with hκd
  have hκ : Measurable κ := measurable_indicator_hProcessPathLaw_martinKernelAt hπ
  have hκae : ∀ᵐ η ∂ν', κ η = hProcessPathLaw K π (isExcessive_martinKernelAt η) := by
    filter_upwards [hν] with η hη
    exact Set.indicator_of_mem (show η ∈ H from hη) _
  have hharm := isHarmonic_lintegral_martinKernelAt hν
  have hfin : ∀ x, ∫⁻ η, martinKernelAt x η ∂ν' ≠ ⊤ := fun x =>
    hharm.isExcessive.ne_top_of_tsum_mul_ne_top hm (hπ.refGreen_ne_zero x)
  have : IsFiniteMeasure (hProcessPathLaw K π hh) :=
    ⟨by rw [hProcessPathLaw_univ]; exact hm.lt_top⟩
  have hbind : ∀ T, MeasurableSet T → ν'.bind κ T =
      ∫⁻ η, hProcessPathLaw K π (isExcessive_martinKernelAt η) T ∂ν' := fun T hT => by
    rw [Measure.bind_apply hT hκ.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hκae] with η hη
    rw [hη]
  have heq : hProcessPathLaw K π hh = ν'.bind κ := by
    refine ext_of_setOf_forall_le_eq fun m p => ?_
    rw [hbind _ (measurableSet_setOf_forall_le_eq m p)]
    rcases setOf_forall_le_eq_cases m p with ⟨j, hj, hp⟩ | ⟨q, hq⟩
    · rw [hharm.hProcessPathLaw_setOf_forall_le_eq_of_none hfin hj hp]
      refine (lintegral_eq_zero_iff' ?_).2 ?_ |>.symm
      · exact ((Measure.measurable_coe (measurableSet_setOf_forall_le_eq m p)).comp
          hκ).aemeasurable.congr (by filter_upwards [hκae] with η hη; simp only [Function.comp,
            hη])
      · filter_upwards [hν] with η hη
        exact hη.hProcessPathLaw_setOf_forall_le_eq_of_none (fun x => martinKernelAt_ne_top hπ x η)
          hj hp
    · rw [hq, hProcessPathLaw_setOf_forall_le_eq_some _ hfin]
      have e : ∀ η : MartinCompactification K π, hProcessPathLaw K π
          (isExcessive_martinKernelAt η) {ω | ∀ i ≤ m, ω i = some (q i)} =
          π (q 0) * (∏ i ∈ Finset.range m, K (q i) (q (i + 1))) * martinKernelAt (q m) η :=
        fun η => hProcessPathLaw_setOf_forall_le_eq_some _ (fun x => martinKernelAt_ne_top hπ x η)
          m q
      simp only [e]
      rw [lintegral_const_mul _ (measurable_martinKernelAt _)]
  rw [heq, hbind S hS]

end Mixture

/-! ## The representing measure is carried by the minimal boundary -/

section Minimal

variable [Countable ι] {K : NonnegKernel ι} {π h : ι → ℝ≥0∞}

/-- **Almost every kernel's process exits at its own point**: for `h` harmonic, finite, of finite
reference mass, with representing measure `ν`, and a measurable set `B'`, for `ν`-almost every `η`
the h-process of `K_π(·, η)` has Martin limit in `B'` with mass one if `η ∈ B'` and zero otherwise.
Here `π` is a Martin reference. -/
theorem ae_hProcessPathLaw_martinKernelAt_preimage_martinLimit [Nonempty ι]
    (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤)
    (hm : ∑' o, π o * h o ≠ ⊤) {B' : Set (MartinCompactification K π)} (hB' : MeasurableSet B') :
    ∀ᵐ η ∂martinRepresentingMeasure K π hh.isExcessive hfin,
      hProcessPathLaw K π (isExcessive_martinKernelAt η) (martinLimit K π ⁻¹' B') =
        B'.indicator 1 η := by
  set ν := martinRepresentingMeasure K π hh.isExcessive hfin with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm
  set H := {η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η} with hHd
  set κ := H.indicator fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η) with hκd
  have hlim := measurable_martinLimit (K := K) π hB'
  have hf : Measurable fun η => κ η (martinLimit K π ⁻¹' B') :=
    (Measure.measurable_coe hlim).comp (measurable_indicator_hProcessPathLaw_martinKernelAt hπ)
  have hνH := ae_isHarmonic_martinKernelAt hπ hh hfin hm
  have hfae : ∀ᵐ η ∂ν, κ η (martinLimit K π ⁻¹' B') =
      hProcessPathLaw K π (isExcessive_martinKernelAt η) (martinLimit K π ⁻¹' B') := by
    filter_upwards [hνH] with η hη
    rw [hκd, Set.indicator_of_mem (show η ∈ H from hη)]
  have hrep := lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm
  have hint : ∀ B, MeasurableSet B → ν B < ⊤ → ∫⁻ η in B, κ η (martinLimit K π ⁻¹' B') ∂ν =
      ∫⁻ η in B, B'.indicator 1 η ∂ν := fun B hB _ => by
    have hle : ∀ x, ∫⁻ η in B, martinKernelAt x η ∂ν ≤ h x := fun x => by
      rw [hrep x]
      exact setLIntegral_le_lintegral _ _
    have hmB : ∑' o, π o * ∫⁻ η in B, martinKernelAt o η ∂ν ≠ ⊤ :=
      ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum fun o => mul_le_mul_right (hle o) _)
    have hgh := isHarmonic_setLIntegral_martinKernelAt hπ hh hfin hm B
    rw [setLIntegral_congr_fun_ae hB (by filter_upwards [hfae] with η hη _; exact hη),
      ← hProcessPathLaw_lintegral_martinKernelAt hπ (ae_restrict_of_ae hνH) hmB hgh.isExcessive
        hlim,
      hProcessPathLaw_setLIntegral_eq_restrict hπ hh hfin hm hB hgh.isExcessive,
      Measure.restrict_apply hlim, lintegral_indicator_one hB', Measure.restrict_apply hB',
      hν, martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hh hfin,
      Measure.map_apply (measurable_martinLimit π) (hB'.inter hB), Set.preimage_inter]
  filter_upwards [hfae, ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf
    (measurable_one.indicator hB') hint] with η h1 h2
  rw [← h1, h2]

/-- **The representing measure is carried by the minimal Martin boundary** (the boundary theorem
of Martin, Hunt and Dynkin): for `h` harmonic, finite, of finite reference mass under a Martin
reference `π`, its representing measure gives no mass to the complement of the minimal Martin
boundary. -/
theorem IsHarmonic.martinRepresentingMeasure_compl_minimalMartinBoundary
    (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤)
    (hm : ∑' o, π o * h o ≠ ⊤) :
    martinRepresentingMeasure K π hh.isExcessive hfin (minimalMartinBoundary K π)ᶜ = 0 := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    have : IsEmpty (MartinCompactification K π) := isEmpty_martinCompactification
    rw [Set.eq_empty_of_isEmpty (minimalMartinBoundary K π)ᶜ, measure_empty]
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (MartinCompactification K π)
  have hall := (ae_ball_iff hbc).2 fun U hU =>
    ae_hProcessPathLaw_martinKernelAt_preimage_martinLimit hπ hh hfin hm
      (hb.isOpen hU).measurableSet
  refine mem_ae_iff.1 ?_
  filter_upwards [hall, mem_ae_iff.2 (hh.martinRepresentingMeasure_compl_martinBoundary hπ hfin),
    ae_isHarmonic_martinKernelAt hπ hh hfin hm,
    ae_tsum_mul_martinKernelAt_eq_one hπ hh.isExcessive hfin hm] with η h1 h2 h3 h4
  refine (mem_minimalMartinBoundary_iff hπ).2 ⟨h2, h3, h4, ?_⟩
  rw [martinRepresentingMeasure_eq_map_hProcessPathLaw hπ h3]
  refine Measure.eq_dirac_of_isTopologicalBasis hb hbc ?_ fun U hU => ?_
  · rw [Measure.map_apply (measurable_martinLimit π) MeasurableSet.univ, Set.preimage_univ,
      hProcessPathLaw_univ, h4]
  · rw [Measure.map_apply (measurable_martinLimit π) (hb.isOpen hU).measurableSet]
    exact h1 U hU

/-- **The Poisson–Martin representation on the minimal boundary**: every harmonic function `h` of
finite reference mass under a Martin reference `π` is `x ↦ ∫⁻ ξ, K_π(x, ξ) ∂ν` for a finite
measure `ν` of mass `∑' o, π o * h o` carried by the minimal Martin boundary. -/
theorem exists_martinRepresentation_minimal (hπ : IsMartinReference K π) (hh : IsHarmonic K h)
    (hm : ∑' o, π o * h o ≠ ⊤) :
    ∃ ν : Measure (MartinCompactification K π), IsFiniteMeasure ν ∧
      ν Set.univ = ∑' o, π o * h o ∧ ν (minimalMartinBoundary K π)ᶜ = 0 ∧
      ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν := by
  have hfin : ∀ i, h i ≠ ⊤ := fun i =>
    hh.isExcessive.ne_top_of_tsum_mul_ne_top hm (hπ.refGreen_ne_zero i)
  exact ⟨_, isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm,
    martinRepresentingMeasure_univ π hh.isExcessive hfin,
    hh.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfin hm,
    lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm⟩

/-- **The h-process exits in the minimal boundary**: for `h` harmonic, finite, of finite reference
mass, the exit law of the h-process from a state `x` with `h x ≠ 0` gives no mass to the complement
of the minimal Martin boundary. Here `π` is a Martin reference. -/
theorem IsHarmonic.hProcessExitLaw_dirac_compl_minimalMartinBoundary
    (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤)
    (hm : ∑' o, π o * h o ≠ ⊤) (x : Function.support h) :
    hProcessExitLaw K π hh.isExcessive hfin (Measure.dirac (some x))
      (minimalMartinBoundary K π)ᶜ = 0 := by
  rw [hProcessExitLaw_dirac_eq_withDensity hπ hh.isExcessive hfin hm]
  exact withDensity_absolutelyContinuous _ _
    (hh.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfin hm)

/-- **The minimal Martin boundary at a Martin reference is measurable**. -/
theorem measurableSet_minimalMartinBoundary (hπ : IsMartinReference K π) :
    MeasurableSet (minimalMartinBoundary K π) := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    have : IsEmpty (MartinCompactification K π) := isEmpty_martinCompactification
    rw [Set.eq_empty_of_isEmpty (minimalMartinBoundary K π)]
    exact MeasurableSet.empty
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (MartinCompactification K π)
  set H := {η : MartinCompactification K π | IsHarmonic K fun x => martinKernelAt x η} with hHd
  set κ := H.indicator fun η => hProcessPathLaw K π (isExcessive_martinKernelAt η) with hκd
  have hκ : Measurable κ := measurable_indicator_hProcessPathLaw_martinKernelAt hπ
  have hUm : ∀ U ∈ b, MeasurableSet (martinLimit K π ⁻¹' U) := fun U hU =>
    measurable_martinLimit π (hb.isOpen hU).measurableSet
  have hset : minimalMartinBoundary K π = martinBoundary K π ∩ H ∩
      {ξ | ∑' o, π o * martinKernelAt o ξ = 1} ∩
      ⋂ U ∈ b, {ξ | κ ξ (martinLimit K π ⁻¹' U) = U.indicator 1 ξ} := by
    ext ξ
    rw [mem_minimalMartinBoundary_iff hπ]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun U hU => ?_⟩
      rw [hκd, Set.indicator_of_mem (show ξ ∈ H from h2),
        ← Measure.map_apply (measurable_martinLimit π) (hb.isOpen hU).measurableSet,
        ← martinRepresentingMeasure_eq_map_hProcessPathLaw hπ h2
          fun x => martinKernelAt_ne_top hπ x ξ, h4,
        Measure.dirac_apply' _ (hb.isOpen hU).measurableSet]
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [martinRepresentingMeasure_eq_map_hProcessPathLaw hπ h2]
      refine Measure.eq_dirac_of_isTopologicalBasis hb hbc ?_ fun U hU => ?_
      · rw [Measure.map_apply (measurable_martinLimit π) MeasurableSet.univ, Set.preimage_univ,
          hProcessPathLaw_univ, h3]
      · have := h4 U hU
        rw [hκd, Set.indicator_of_mem (show ξ ∈ H from h2)] at this
        rw [Measure.map_apply (measurable_martinLimit π) (hb.isOpen hU).measurableSet]
        exact this
  rw [hset]
  refine ((measurableSet_martinBoundary.inter measurableSet_setOf_isHarmonic_martinKernelAt).inter
    ?_).inter (MeasurableSet.biInter hbc fun U hU => measurableSet_eq_fun
      ((Measure.measurable_coe (hUm U hU)).comp hκ)
      (measurable_one.indicator (hb.isOpen hU).measurableSet))
  exact measurableSet_eq_fun (Measurable.tsum fun o => (measurable_martinKernelAt o).const_mul _)
    measurable_const

end Minimal

end NonnegKernel
