/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
public import PricedGrammars.Classical.NonnegKernel.SingletonHarmonicImage
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# The Martin representation: uniqueness, the cone, minimal functions and the exit theorem

For a nonnegative kernel `K` on a countable index and a Martin reference `π`, every harmonic
function `h` of finite reference mass `∑' o, π o * h o` is represented as `h x = ∫⁻ ξ, K_π(x, ξ) ∂ν`
by a finite measure `ν` carried by the minimal Martin boundary (the lemma
`NonnegKernel.exists_martinRepresentation_minimal`). This module proves that such a measure is
unique and is the representing measure `NonnegKernel.martinRepresentingMeasure` of `h`, that finite
reference mass is necessary, that `ν ↦ (x ↦ ∫⁻ ξ, K_π(x, ξ) ∂ν)` is a bijection of cones (with its
form at a point reference and for an irreducible transient kernel), that the minimal harmonic
functions of reference mass one are the kernels of the minimal boundary, and the exit theorem: the
h-process of `h`, and the chain of a substochastic kernel on survival (when its survival function
has finite reference mass), converge almost surely to a point of the minimal boundary, with the law
of the limit given by a density against a representing measure.

## Main results

Standing: `ι` countable, `π` a Martin reference of `K`.
* `NonnegKernel.tsum_mul_le_of_eq_lintegral` — a function represented by a measure `ν` has
  reference mass at most `ν univ`; `NonnegKernel.tsum_mul_eq_of_eq_lintegral` — equality when `ν`
  is carried by the minimal boundary.
* `NonnegKernel.IsHarmonic.tsum_mul_ne_top_iff_exists_martinRepresentation` — a harmonic function
  has finite reference mass iff a finite measure carried by the minimal boundary represents it.
* `NonnegKernel.martinRepresentingMeasure_eq_of_eq_lintegral` — a finite measure carried by the
  minimal boundary is the representing measure of the function it represents;
  `NonnegKernel.martinRepresentation_unique` — two such measures representing the same function
  are equal.
* Linearity of the cone map and of its inverse: `NonnegKernel.lintegral_martinKernelAt_add_measure`
  and `NonnegKernel.lintegral_martinKernelAt_smul_measure` (`ν ↦ ∫⁻ ξ, K_π(·, ξ) ∂ν` is additive and
  `ℝ≥0∞`-homogeneous); `NonnegKernel.martinRepresentingMeasure_add` and
  `NonnegKernel.martinRepresentingMeasure_smul` (the representing measure is additive and, for a
  finite constant, homogeneous on harmonic functions of finite reference mass).
* `NonnegKernel.martinRepresentation_bijOn` — the cone isomorphism between the finite measures
  carried by the minimal boundary and the harmonic functions of finite reference mass;
  `NonnegKernel.martinRepresentation_bijOn_single` — at the point reference `Pi.single o 1`, `o`
  reaching every state with a finite Green row, onto the harmonic functions finite at every
  state, with mass the value at `o` (`NonnegKernel.measure_univ_eq_lintegral_single`);
  `NonnegKernel.IsIrreducible.martinRepresentation_bijOn_single` — `K` irreducible, any `o` with
  `green K o o` finite.
* `NonnegKernel.isMinimalHarmonic_iff_existsUnique` — a function of reference mass one is minimal
  harmonic iff it is `K_π(·, ξ)` for exactly one point `ξ` of the minimal boundary;
  `NonnegKernel.IsMinimalHarmonic.existsUnique_eq_smul` — a minimal harmonic function of finite
  reference mass is that mass times such a kernel; `NonnegKernel.IsExcessive.tsum_mul_ne_zero` —
  an excessive function that is not zero has positive reference mass;
  `NonnegKernel.martinKernelAt_self_of_mem_minimalMartinBoundary` — at `Pi.single s 1` the kernel
  of a minimal point is one at `s`.
* `NonnegKernel.IsHarmonic.hProcess_exit` — the exit theorem for the h-process of `h` harmonic,
  finite, of finite reference mass, from a state `x` with `h x ≠ 0`: almost surely its states
  converge to a point of the minimal boundary, and the law of the limit has density
  `K_π(x, ·) / h x` against the representing measure of `h`.
* `NonnegKernel.pathLaw_dirac_exit` — the exit theorem for the chain of a substochastic `K` from
  `x`, when the survival function `harmonicPart K 1` has finite reference mass: on survival the
  states converge almost surely to a point of the minimal boundary, and the law of the limit on
  survival has density `K_π(x, ·)` against the representing measure of `harmonicPart K 1`;
  `NonnegKernel.restrict_survives_pathLaw_dirac` — the chain on survival is the h-process of the
  survival function.

## Modeling decisions

* The cone isomorphism is a `Set.BijOn` between sets of measures (`IsFiniteMeasure ν` and no mass
  off the minimal boundary) and of functions; its inverse is
  `NonnegKernel.martinRepresentingMeasure`, by
  `NonnegKernel.martinRepresentingMeasure_eq_of_eq_lintegral`.
* Uniqueness is proved through path laws: the path law of the h-process of a mixture of kernels is
  the mixture of their path laws (`NonnegKernel.hProcessPathLaw_lintegral_martinKernelAt`), and the
  process of a minimal point exits at that point.
* The exit theorem of an h-process is stated on the path law of the h-process on the support of
  `h`, its paths read on `ι`; the exit theorem of the chain restricts the path law to the paths
  that never reach the cemetery. The finite reference mass of the survival function is weaker
  than finite total mass of `π`, since `harmonicPart K 1 ≤ 1`.

## Scope

* Representations of harmonic functions of infinite reference mass (by measures that are not
  finite) are not treated; nor is a change of reference measure.
* The exit theorem of the chain is not treated when the survival function has infinite reference
  mass.
* Excessive functions that are not harmonic are represented with atoms on the index by
  `NonnegKernel.exists_martinRepresentation_of_isExcessive`; their uniqueness is not treated here.

## References

G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
E. B. Dynkin, *Boundary theory of Markov processes (the discrete case)*, Russian Math. Surveys 24
(1969) 1–42; W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Martin representation, Martin boundary, minimal Martin boundary, minimal harmonic function,
representing measure, h-process, exit law
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Filter

namespace NonnegKernel

variable {ι : Type*} [Countable ι] {K : NonnegKernel ι} {π h : ι → ℝ≥0∞}

open MartinCompactification

/-! ## The reference mass of a represented function -/

section Mass

/-- **A function represented by a measure has reference mass at most the mass of the measure**: if
`h x = ∫⁻ ξ, K_π(x, ξ) ∂ν` at every state, then `∑' o, π o * h o ≤ ν univ`. Here `π` is a Martin
reference of `K`. -/
theorem tsum_mul_le_of_eq_lintegral (hπ : IsMartinReference K π)
    {ν : Measure (MartinCompactification K π)} (hrep : ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν) :
    ∑' o, π o * h o ≤ ν Set.univ := by
  have e : ∀ o, π o * h o = ∫⁻ ξ, π o * martinKernelAt o ξ ∂ν := fun o => by
    rw [hrep o, lintegral_const_mul _ (measurable_martinKernelAt o)]
  simp only [e]
  rw [← lintegral_tsum fun o => ((measurable_martinKernelAt o).const_mul _).aemeasurable,
    ← lintegral_one]
  exact lintegral_mono fun ξ => tsum_mul_martinKernelAt_le_one hπ ξ

/-- **The mass identity**: a measure carried by the minimal Martin boundary has the reference mass
of the function it represents. -/
theorem tsum_mul_eq_of_eq_lintegral {ν : Measure (MartinCompactification K π)}
    (hν : ν (minimalMartinBoundary K π)ᶜ = 0)
    (hrep : ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν) :
    ∑' o, π o * h o = ν Set.univ := by
  have e : ∀ o, π o * h o = ∫⁻ ξ, π o * martinKernelAt o ξ ∂ν := fun o => by
    rw [hrep o, lintegral_const_mul _ (measurable_martinKernelAt o)]
  simp only [e]
  rw [← lintegral_tsum fun o => ((measurable_martinKernelAt o).const_mul _).aemeasurable,
    ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hν] with ξ hξ
  exact hξ.2.2

omit [Countable ι] in
/-- A finite measure on the compactification represents a function finite at every state. Here `π`
is a Martin reference of `K`. -/
theorem lintegral_martinKernelAt_ne_top (hπ : IsMartinReference K π)
    (ν : Measure (MartinCompactification K π)) [IsFiniteMeasure ν] (x : ι) :
    ∫⁻ ξ, martinKernelAt x ξ ∂ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (green_apply_self_div_refGreen_ne_top hπ x)
    (measure_ne_top ν Set.univ)) ?_
  rw [← lintegral_const]
  exact lintegral_mono fun ξ => martinKernelAt_le hπ x ξ

omit [Countable ι] in
/-- Almost every point of a measure carried by the minimal Martin boundary has harmonic kernel. -/
theorem ae_isHarmonic_martinKernelAt_of_compl {ν : Measure (MartinCompactification K π)}
    (hν : ν (minimalMartinBoundary K π)ᶜ = 0) :
    ∀ᵐ ξ ∂ν, IsHarmonic K fun x => martinKernelAt x ξ := by
  filter_upwards [mem_ae_iff.2 hν] with ξ hξ
  exact hξ.2.1.isHarmonic

/-- **Representable exactly at finite reference mass**: a harmonic function has finite reference
mass if and only if it is represented by a finite measure carried by the minimal Martin boundary.
Here `π` is a Martin reference of `K`. -/
theorem IsHarmonic.tsum_mul_ne_top_iff_exists_martinRepresentation (hπ : IsMartinReference K π)
    (hh : IsHarmonic K h) :
    ∑' o, π o * h o ≠ ⊤ ↔ ∃ ν : Measure (MartinCompactification K π), IsFiniteMeasure ν ∧
      ν (minimalMartinBoundary K π)ᶜ = 0 ∧ ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν := by
  refine ⟨fun hm => ?_, fun ⟨ν, _, _, hrep⟩ =>
    ne_top_of_le_ne_top (measure_ne_top ν _) (tsum_mul_le_of_eq_lintegral hπ hrep)⟩
  obtain ⟨ν, hf, -, hν, hrep⟩ := exists_martinRepresentation_minimal hπ hh hm
  exact ⟨ν, hf, hν, hrep⟩

end Mass

/-! ## Uniqueness of the representing measure -/

section Uniqueness

/-- **A measure on the minimal boundary is the representing measure of what it represents**: if a
finite measure `ν` carried by the minimal Martin boundary represents `h`, then `ν` is the
representing measure `NonnegKernel.martinRepresentingMeasure` of `h`. Here `π` is a Martin reference
of `K`, and `h` is excessive for `K` and finite at every state. -/
theorem martinRepresentingMeasure_eq_of_eq_lintegral (hπ : IsMartinReference K π)
    {ν : Measure (MartinCompactification K π)} [IsFiniteMeasure ν]
    (hν : ν (minimalMartinBoundary K π)ᶜ = 0) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (hrep : ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν) :
    martinRepresentingMeasure K π hh hfin = ν := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    have : IsEmpty (MartinCompactification K π) := isEmpty_martinCompactification
    exact Measure.ext fun s _ => by simp [Set.eq_empty_of_isEmpty s]
  have hνM : ∀ᵐ ξ ∂ν, ξ ∈ minimalMartinBoundary K π := mem_ae_iff.2 hν
  have hνH := ae_isHarmonic_martinKernelAt_of_compl hν
  obtain rfl : h = fun x => ∫⁻ ξ, martinKernelAt x ξ ∂ν := funext hrep
  have hharm := isHarmonic_lintegral_martinKernelAt hνH
  have hm : ∑' o, π o * ∫⁻ ξ, martinKernelAt o ξ ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) (tsum_mul_le_of_eq_lintegral hπ fun _ => rfl)
  rw [martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hharm hfin]
  ext B hB
  rw [Measure.map_apply (measurable_martinLimit π) hB,
    hProcessPathLaw_lintegral_martinKernelAt hπ hνH hm hharm.isExcessive
      (measurable_martinLimit π hB), ← lintegral_indicator_one hB]
  refine lintegral_congr_ae ?_
  filter_upwards [hνM] with ξ hξ
  obtain ⟨-, hξh, -, hδ⟩ := (mem_minimalMartinBoundary_iff hπ).1 hξ
  rw [martinRepresentingMeasure_eq_map_hProcessPathLaw hπ hξh
    fun x => martinKernelAt_ne_top hπ x ξ] at hδ
  have := congrArg (fun m : Measure (MartinCompactification K π) => m B) hδ
  rw [Measure.map_apply (measurable_martinLimit π) hB, Measure.dirac_apply' _ hB] at this
  exact this

/-- **Uniqueness of the representing measure**: two finite measures carried by the minimal Martin
boundary that represent the same function are equal. Here `π` is a Martin reference of `K`. -/
theorem martinRepresentation_unique (hπ : IsMartinReference K π)
    {ν ν' : Measure (MartinCompactification K π)} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hν : ν (minimalMartinBoundary K π)ᶜ = 0) (hν' : ν' (minimalMartinBoundary K π)ᶜ = 0)
    (h : ∀ x, ∫⁻ ξ, martinKernelAt x ξ ∂ν = ∫⁻ ξ, martinKernelAt x ξ ∂ν') : ν = ν' := by
  have hνH := ae_isHarmonic_martinKernelAt_of_compl hν
  have hharm := isHarmonic_lintegral_martinKernelAt hνH
  have hfin := lintegral_martinKernelAt_ne_top hπ ν
  rw [← martinRepresentingMeasure_eq_of_eq_lintegral hπ hν hharm.isExcessive hfin fun _ => rfl,
    ← martinRepresentingMeasure_eq_of_eq_lintegral hπ hν' hharm.isExcessive hfin h]

/-- **The representing measure is homogeneous**: for `h` harmonic of finite reference mass and a
finite constant `c`, the representing measure of `c • h` is `c` times that of `h`. Here `π` is a
Martin reference of `K` and `h` is finite at every state. -/
theorem martinRepresentingMeasure_smul (hπ : IsMartinReference K π) (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    martinRepresentingMeasure K π (hh.const_smul c).isExcessive
        (fun i => ENNReal.mul_ne_top hc (hfin i)) =
      c • martinRepresentingMeasure K π hh.isExcessive hfin := by
  have : IsFiniteMeasure (martinRepresentingMeasure K π hh.isExcessive hfin) :=
    isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm
  have : IsFiniteMeasure (c • martinRepresentingMeasure K π hh.isExcessive hfin) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  refine martinRepresentingMeasure_eq_of_eq_lintegral hπ ?_ _ _ fun x => ?_
  · rw [Measure.smul_apply, hh.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfin hm,
      smul_zero]
  · rw [lintegral_smul_measure, Pi.smul_apply, smul_eq_mul,
      lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm x]
    rfl

end Uniqueness

section Linear

omit [Countable ι] in
/-- **The cone map is additive**: the function represented by `ν + ν'` is the sum of the functions
represented by `ν` and `ν'`. -/
theorem lintegral_martinKernelAt_add_measure (ν ν' : Measure (MartinCompactification K π)) :
    (fun x => ∫⁻ ξ, martinKernelAt x ξ ∂(ν + ν')) =
      (fun x => ∫⁻ ξ, martinKernelAt x ξ ∂ν) + fun x => ∫⁻ ξ, martinKernelAt x ξ ∂ν' :=
  funext fun _ => lintegral_add_measure _ ν ν'

omit [Countable ι] in
/-- **The cone map is homogeneous**: the function represented by `c • ν` is `c` times the function
represented by `ν`. -/
theorem lintegral_martinKernelAt_smul_measure (c : ℝ≥0∞)
    (ν : Measure (MartinCompactification K π)) :
    (fun x => ∫⁻ ξ, martinKernelAt x ξ ∂(c • ν)) = c • fun x => ∫⁻ ξ, martinKernelAt x ξ ∂ν :=
  funext fun _ => lintegral_smul_measure c _

end Linear

/-! ## The cone of harmonic functions -/

section Cone

/-- **The cone isomorphism** (the Martin representation theorem): `ν ↦ (x ↦ ∫⁻ ξ, K_π(x, ξ) ∂ν)` is
a bijection from the finite measures carried by the minimal Martin boundary onto the harmonic
functions of finite reference mass. Here `π` is a Martin reference of `K`. -/
theorem martinRepresentation_bijOn (hπ : IsMartinReference K π) :
    Set.BijOn (fun (ν : Measure (MartinCompactification K π)) x => ∫⁻ ξ, martinKernelAt x ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary K π)ᶜ = 0}
      {h | IsHarmonic K h ∧ ∑' o, π o * h o ≠ ⊤} := by
  refine ⟨fun ν hν => ⟨isHarmonic_lintegral_martinKernelAt
    (ae_isHarmonic_martinKernelAt_of_compl hν.2), ?_⟩,
    fun ν hν ν' hν' he => ?_, fun h hh => ?_⟩
  · have := hν.1
    exact ne_top_of_le_ne_top (measure_ne_top ν _) (tsum_mul_le_of_eq_lintegral hπ fun _ => rfl)
  · have := hν.1
    have := hν'.1
    exact martinRepresentation_unique hπ hν.2 hν'.2 (congrFun he)
  · obtain ⟨ν, hf, -, hν, hrep⟩ := exists_martinRepresentation_minimal hπ hh.1 hh.2
    exact ⟨ν, ⟨hf, hν⟩, (funext hrep).symm⟩

/-- **The cone isomorphism at a point reference**: for a state `o` from which every state is reached
and whose Green row is finite, `ν ↦ (x ↦ ∫⁻ ξ, K_{δ_o}(x, ξ) ∂ν)`, with `δ_o` the point mass at `o`,
is a bijection from the finite measures carried by the minimal Martin boundary at `Pi.single o 1`
onto the harmonic functions finite at every state; the mass of the measure is the value at `o`
(`NonnegKernel.measure_univ_eq_lintegral_single`). -/
theorem martinRepresentation_bijOn_single [DecidableEq ι] {o : ι}
    (hr : ∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y) (ht : ∀ y, green K o y ≠ ⊤) :
    Set.BijOn (fun (ν : Measure (MartinCompactification K (Pi.single o 1))) x =>
        ∫⁻ ξ, martinKernelAt x ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0}
      {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤} := by
  have e : {h : ι → ℝ≥0∞ | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤} =
      {h | IsHarmonic K h ∧ ∑' i, (Pi.single o 1 : ι → ℝ≥0∞) i * h i ≠ ⊤} := by
    ext h
    refine and_congr_right fun hh => ?_
    rw [tsum_single_mul, hh.isExcessive.forall_ne_top_iff hr]
  rw [e]
  exact martinRepresentation_bijOn (isMartinReference_single hr ht)

/-- **The mass at a point reference**: a measure carried by the minimal Martin boundary at
`Pi.single o 1` has the mass of the value at `o` of the function it represents. -/
theorem measure_univ_eq_lintegral_single [DecidableEq ι] {o : ι}
    {ν : Measure (MartinCompactification K (Pi.single o 1))}
    (hν : ν (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0) :
    ν Set.univ = ∫⁻ ξ, martinKernelAt o ξ ∂ν := by
  rw [← tsum_mul_eq_of_eq_lintegral hν fun _ => rfl, tsum_single_mul]

/-- **The cone isomorphism for an irreducible transient kernel**: at any state `o` with
`green K o o` finite, the conclusion of `NonnegKernel.martinRepresentation_bijOn_single`. -/
theorem IsIrreducible.martinRepresentation_bijOn_single [DecidableEq ι] (hK : IsIrreducible K)
    {o : ι} (ht : green K o o ≠ ⊤) :
    Set.BijOn (fun (ν : Measure (MartinCompactification K (Pi.single o 1))) x =>
        ∫⁻ ξ, martinKernelAt x ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0}
      {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤} := by
  have hπ := hK.isMartinReference_single ht
  refine NonnegKernel.martinRepresentation_bijOn_single (fun y => (hK o y).to_reflTransGen)
    fun y => ?_
  have := hπ.refGreen_ne_top y
  rwa [refGreen_single] at this

omit [Countable ι] in
/-- **At a point reference the minimal boundary is normalised at the point**: on the minimal
Martin boundary at `Pi.single s 1` the extended Martin kernel is one at `s`. -/
theorem martinKernelAt_self_of_mem_minimalMartinBoundary [DecidableEq ι] {K : NonnegKernel ι}
    {s : ι} {ξ : MartinCompactification K (Pi.single s 1)}
    (hξ : ξ ∈ minimalMartinBoundary K (Pi.single s 1)) : martinKernelAt s ξ = 1 := by
  have := hξ.2.2
  rwa [tsum_single_mul] at this

end Cone

/-! ## Minimal harmonic functions -/

section MinimalFunctions

omit [Countable ι] in
/-- **An excessive function that is not zero has positive reference mass** under a Martin
reference. -/
theorem IsExcessive.tsum_mul_ne_zero (hπ : IsMartinReference K π) (hh : IsExcessive K h)
    (h0 : h ≠ 0) : ∑' o, π o * h o ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y, h y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  have hr := hπ.refGreen_ne_zero y
  rw [refGreen_apply, Ne, ENNReal.tsum_eq_zero, not_forall] at hr
  obtain ⟨o, ho⟩ := hr
  have hg := right_ne_zero_of_mul ho
  rw [green_apply, Ne, ENNReal.tsum_eq_zero, not_forall] at hg
  obtain ⟨n, hn⟩ := hg
  rw [Ne, ENNReal.tsum_eq_zero, not_forall]
  refine ⟨o, mul_ne_zero (left_ne_zero_of_mul ho) fun hzero => ?_⟩
  have := hh.pow_apply_mul_le n o y
  rw [hzero] at this
  exact mul_ne_zero hn hy (le_antisymm this zero_le)

/-- **A minimal harmonic function of reference mass one is a kernel of the minimal boundary**. Here
`π` is a Martin reference of `K`. -/
theorem IsMinimalHarmonic.exists_mem_minimalMartinBoundary (hπ : IsMartinReference K π)
    {u : ι → ℝ≥0∞} (hmin : IsMinimalHarmonic K u) (hu : ∑' o, π o * u o = 1) :
    ∃ ξ ∈ minimalMartinBoundary K π, u = fun x => martinKernelAt x ξ := by
  have hh := hmin.isHarmonic
  have hfin := hmin.ne_top
  have hm : ∑' o, π o * u o ≠ ⊤ := by rw [hu]; exact ENNReal.one_ne_top
  set ν := martinRepresentingMeasure K π hh.isExcessive hfin with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm
  have hrep : ∀ x, u x = ∫⁻ η, martinKernelAt x η ∂ν := fun x =>
    lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm x
  have hone := ae_tsum_mul_martinKernelAt_eq_one hπ hh.isExcessive hfin hm
  have hB : ∀ B, MeasurableSet B → ∀ x, ∫⁻ η in B, martinKernelAt x η ∂ν = ν B * u x := by
    intro B hBm
    have hhB := isHarmonic_setLIntegral_martinKernelAt hπ hh hfin hm B
    have hle : (fun x => ∫⁻ η in B, martinKernelAt x η ∂ν) ≤ u := fun x => by
      change ∫⁻ η in B, martinKernelAt x η ∂ν ≤ u x
      rw [hrep x]
      exact setLIntegral_le_lintegral _ _
    obtain ⟨c, hc⟩ := hmin.2.2.2 _ hhB hle
    have hmass : ∑' o, π o * ∫⁻ η in B, martinKernelAt o η ∂ν = ν B := by
      have e : ∀ o, π o * ∫⁻ η in B, martinKernelAt o η ∂ν =
          ∫⁻ η in B, π o * martinKernelAt o η ∂ν := fun o =>
        (lintegral_const_mul _ (measurable_martinKernelAt o)).symm
      simp only [e]
      rw [← lintegral_tsum fun o => ((measurable_martinKernelAt o).const_mul _).aemeasurable,
        lintegral_congr_ae (g := fun _ => 1) (ae_restrict_of_ae hone), lintegral_const,
        one_mul, Measure.restrict_apply_univ]
    have hc' : c = ν B := by
      have e := congrArg (fun f : ι → ℝ≥0∞ => ∑' o, π o * f o) hc
      simp only [Pi.smul_apply, smul_eq_mul] at e
      rw [hmass] at e
      rw [e]
      simp_rw [mul_left_comm (π _) c]
      rw [ENNReal.tsum_mul_left, hu, mul_one]
    intro x
    rw [congrFun hc x, hc', Pi.smul_apply, smul_eq_mul]
  have hae : ∀ x, (fun η => martinKernelAt x η) =ᵐ[ν] fun _ => u x := fun x =>
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_martinKernelAt x)
      measurable_const fun B hBm _ => by rw [hB B hBm x, setLIntegral_const, mul_comm]
  have hM : ∀ᵐ η ∂ν, η ∈ minimalMartinBoundary K π :=
    mem_ae_iff.2 (hh.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfin hm)
  have hne : ν ≠ 0 := fun h0 => by
    have := martinRepresentingMeasure_univ π hh.isExcessive hfin
    rw [← hν, h0, hu, Measure.coe_zero, Pi.zero_apply] at this
    exact zero_ne_one this
  have : (ae ν).NeBot := ae_neBot.2 hne
  obtain ⟨η, h1, h2⟩ := ((ae_all_iff.2 hae).and hM).exists
  exact ⟨η, h2, funext fun x => (h1 x).symm⟩

/-- **The minimal harmonic functions of reference mass one are the kernels of the minimal
boundary**: a function `u` of reference mass one is minimal harmonic if and only if it is
`K_π(·, ξ)` for exactly one point `ξ` of the minimal Martin boundary. Here `π` is a Martin reference
of `K`. -/
theorem isMinimalHarmonic_iff_existsUnique (hπ : IsMartinReference K π) {u : ι → ℝ≥0∞}
    (hu : ∑' o, π o * u o = 1) :
    IsMinimalHarmonic K u ↔
      ∃! ξ, ξ ∈ minimalMartinBoundary K π ∧ u = fun x => martinKernelAt x ξ := by
  constructor
  · intro hmin
    obtain ⟨ξ, hξ, rfl⟩ := hmin.exists_mem_minimalMartinBoundary hπ hu
    exact ⟨ξ, ⟨hξ, rfl⟩, fun η ⟨hη, he⟩ => injOn_martinKernelAt hη.1 hξ.1 he.symm⟩
  · rintro ⟨ξ, ⟨hξ, rfl⟩, -⟩
    exact hξ.2.1

/-- **A minimal harmonic function of finite reference mass is a multiple of a kernel of the minimal
boundary**: `u = (∑' o, π o * u o) • K_π(·, ξ)` for exactly one point `ξ` of the minimal Martin
boundary. Here `π` is a Martin reference of `K`. -/
theorem IsMinimalHarmonic.existsUnique_eq_smul (hπ : IsMartinReference K π) {u : ι → ℝ≥0∞}
    (hmin : IsMinimalHarmonic K u) (hm : ∑' o, π o * u o ≠ ⊤) :
    ∃! ξ, ξ ∈ minimalMartinBoundary K π ∧
      u = (∑' o, π o * u o) • fun x => martinKernelAt x ξ := by
  set c := ∑' o, π o * u o with hcd
  have hc0 : c ≠ 0 := hmin.isHarmonic.isExcessive.tsum_mul_ne_zero hπ hmin.ne_zero
  have hv : IsMinimalHarmonic K (c⁻¹ • u) :=
    hmin.smul (ENNReal.inv_ne_zero.2 hm) (ENNReal.inv_ne_top.2 hc0)
  have hvm : ∑' o, π o * (c⁻¹ • u) o = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (π _) c⁻¹]
    rw [ENNReal.tsum_mul_left, ← hcd, ENNReal.inv_mul_cancel hc0 hm]
  have key : ∀ ξ : MartinCompactification K π,
      (c⁻¹ • u = fun x => martinKernelAt x ξ) ↔ u = c • fun x => martinKernelAt x ξ := by
    intro ξ
    constructor
    · intro he
      rw [← he, smul_smul, ENNReal.mul_inv_cancel hc0 hm, one_smul]
    · intro he
      rw [he, smul_smul, ENNReal.inv_mul_cancel hc0 hm, one_smul]
  obtain ⟨ξ, ⟨hξ, he⟩, huniq⟩ := (isMinimalHarmonic_iff_existsUnique hπ hvm).1 hv
  exact ⟨ξ, ⟨hξ, (key ξ).1 he⟩, fun η ⟨hη, he'⟩ => huniq η ⟨hη, (key η).2 he'⟩⟩

end MinimalFunctions

/-! ## The exit theorem -/

section Exit

/-- **The exit theorem for an h-process**: for `h` harmonic, finite, of finite reference mass
under a Martin reference `π`, the h-process started at a state `x` with `h x ≠ 0` never reaches
the cemetery, its states converge almost surely in the Martin compactification of `K` to the
Martin limit of its path read on `ι`, that limit lies in the minimal Martin boundary, and its law
is the measure with density `K_π(x, ·) / h x` against the representing measure of `h`. -/
theorem IsHarmonic.hProcess_exit [Nonempty ι] (hπ : IsMartinReference K π) (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) (x : Function.support h) :
    (∀ᵐ ω ∂pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
        hh.isExcessive.isSubstochastic_hProcess (Measure.dirac (some x)),
      ∃ y : ℕ → Function.support h, (∀ n, ω n = some (y n)) ∧
        martinLimit K π (fun n => (ω n).map Subtype.val) ∈ minimalMartinBoundary K π ∧
        Tendsto (fun n => ofIndex K π (y n : ι)) atTop
          (𝓝 (martinLimit K π fun n => (ω n).map Subtype.val))) ∧
    (pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
        hh.isExcessive.isSubstochastic_hProcess (Measure.dirac (some x))).map
        (fun ω => martinLimit K π fun n => (ω n).map Subtype.val) =
      (martinRepresentingMeasure K π hh.isExcessive hfin).withDensity
        fun ξ => martinKernelAt (x : ι) ξ / h x := by
  have : Nonempty (Function.support h) := ⟨x⟩
  have hmeas : Measurable fun (ω : ℕ → Option (Function.support h)) =>
      martinLimit K π fun n => (ω n).map Subtype.val :=
    (measurable_martinLimit π).comp (measurable_map_val _)
  have hlaw : (pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      hh.isExcessive.isSubstochastic_hProcess (Measure.dirac (some x))).map
        (fun ω => martinLimit K π fun n => (ω n).map Subtype.val) =
      hProcessExitLaw K π hh.isExcessive hfin (Measure.dirac (some x)) := by
    rw [hh.hProcessExitLaw_eq_map hπ hfin _ (by simp),
      Measure.map_map (measurable_martinLimit π) (measurable_map_val _)]
    rfl
  refine ⟨?_, hlaw.trans (hProcessExitLaw_dirac_eq_withDensity hπ hh.isExcessive hfin hm x)⟩
  have h0 := hh.hProcessExitLaw_dirac_compl_minimalMartinBoundary hπ hfin hm x
  rw [← hlaw, Measure.map_apply hmeas (measurableSet_minimalMartinBoundary hπ).compl] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0,
    hh.isExcessive.ae_tendsto_hProcess_of_nonempty hπ hfin _,
    hh.ae_hProcess_survives hfin _ (by simp)] with ω h1 h2 hs
  obtain ⟨-, ht⟩ := h2 hs
  have hy : ∀ n, ω n = some ((ω n).getD x) := fun n => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hs n)
    rw [ha]
    rfl
  have heq := martinLimit_eq_of_tendsto (K := K) (π := π)
    (ω := fun n => (ω n).map Subtype.val) (y := fun n => ((ω n).getD x : ι)) (fun n => by
      rw [hy n]
      rfl) (ht _ hy)
  refine ⟨fun n => (ω n).getD x, hy, by simpa using h1, ?_⟩
  rw [heq]
  exact ht _ hy

/-- **The chain on survival is the h-process of the survival function**: for a substochastic `K`,
the path law of the chain from `x` restricted to the paths that never reach the cemetery is the
path law of the h-process of `harmonicPart K 1` from the masses `Pi.single x 1 · harmonicPart K 1`,
read on `ι`. -/
theorem restrict_survives_pathLaw_dirac [DecidableEq ι] (hK : IsSubstochastic K) (x : ι) :
    (pathLaw K hK (Measure.dirac (some x))).restrict {ω | ∀ n, ω n ≠ none} =
      hProcessPathLaw K (Pi.single x 1) hK.isHarmonic_harmonicPart_one.isExcessive := by
  have hS : MeasurableSet {ω : ℕ → Option ι | ∀ n, ω n ≠ none} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_setOf_eval n (· ≠ none)
  have hh1 := hK.isHarmonic_harmonicPart_one
  refine ext_of_setOf_forall_le_eq fun m p => ?_
  rw [Measure.restrict_apply (measurableSet_setOf_forall_le_eq m p)]
  rcases setOf_forall_le_eq_cases m p with ⟨j, hj, hp⟩ | ⟨q, hq⟩
  · rw [hh1.hProcessPathLaw_setOf_forall_le_eq_of_none (harmonicPart_one_ne_top K) hj hp]
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    exact hω.2 j (by rw [hω.1 j hj, hp])
  rw [hq, hProcessPathLaw_setOf_forall_le_eq_some _ (harmonicPart_one_ne_top K)]
  have hset : {ω : ℕ → Option ι | ∀ i ≤ m, ω i = some (q i)} ∩ {ω | ∀ n, ω n ≠ none} =
      {ω | ∀ i ≤ m, ω i = some (q i)} ∩ (fun ω k => ω (m + k)) ⁻¹' {ω | ∀ n, ω n ≠ none} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr_right fun hω => ⟨fun h k => h (m + k), fun h n => ?_⟩
    rcases le_or_gt n m with hn | hn
    · rw [hω n hn]
      exact Option.some_ne_none _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
      have := h (k + 1)
      rwa [show m + (k + 1) = m + k + 1 by ring] at this
  rw [hset, pathLaw_inter_shift hK _ m (fun i => some (q i)) hS, pathLaw_setOf_forall_le_eq_some,
    pathLaw_dirac_some_survives]
  congr 2
  by_cases hx : q 0 = x
  · rw [hx, Pi.single_eq_same, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  · rw [Pi.single_eq_of_ne hx, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa using Ne.symm hx)]

/-- **The exit theorem for a substochastic chain**: under a Martin reference `π` for which the
survival function `harmonicPart K 1` has finite reference mass, the chain of a substochastic `K`
started at `x` converges almost surely on survival, in the Martin compactification, to its Martin
limit, which lies in the minimal Martin boundary; and the law of the limit on survival is the
measure with density `K_π(x, ·)` against the representing measure of `harmonicPart K 1`. -/
theorem pathLaw_dirac_exit [Nonempty ι] (hK : IsSubstochastic K) (hπ : IsMartinReference K π)
    (hm : ∑' o, π o * harmonicPart K 1 o ≠ ⊤) (x : ι) :
    (∀ᵐ ω ∂pathLaw K hK (Measure.dirac (some x)), (∀ n, ω n ≠ none) →
      martinLimit K π ω ∈ minimalMartinBoundary K π ∧
        ∀ y : ℕ → ι, (∀ n, ω n = some (y n)) →
          Tendsto (fun n => ofIndex K π (y n)) atTop (𝓝 (martinLimit K π ω))) ∧
    ((pathLaw K hK (Measure.dirac (some x))).restrict {ω | ∀ n, ω n ≠ none}).map
        (martinLimit K π) =
      (martinRepresentingMeasure K π hK.isHarmonic_harmonicPart_one.isExcessive
        (harmonicPart_one_ne_top K)).withDensity fun ξ => martinKernelAt x ξ := by
  classical
  set h1 := harmonicPart K 1 with hh1d
  have hh1 : IsHarmonic K h1 := hK.isHarmonic_harmonicPart_one
  have hfin1 : ∀ i, h1 i ≠ ⊤ := harmonicPart_one_ne_top K
  set ν := martinRepresentingMeasure K π hh1.isExcessive hfin1 with hν
  have hS : MeasurableSet {ω : ℕ → Option ι | ∀ n, ω n ≠ none} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_setOf_eval n (· ≠ none)
  have hlaw : ((pathLaw K hK (Measure.dirac (some x))).restrict {ω | ∀ n, ω n ≠ none}).map
      (martinLimit K π) = ν.withDensity fun ξ => martinKernelAt x ξ := by
    rw [restrict_survives_pathLaw_dirac hK x]
    by_cases hx : h1 x = 0
    · have hz : hProcessPathLaw K (Pi.single x 1) hh1.isExcessive = 0 := by
        rw [← Measure.measure_univ_eq_zero, hProcessPathLaw_univ, tsum_single_mul, hx]
      have hz' : ν.withDensity (fun ξ => martinKernelAt x ξ) = 0 := by
        rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ,
          ← lintegral_martinKernelAt_martinRepresentingMeasure hπ hh1.isExcessive hfin1 hm x, hx]
      rw [hz, hz', Measure.map_zero]
    set x' : Function.support h1 := ⟨x, hx⟩
    have hinit : (Measure.sum fun i : Function.support h1 =>
        ((Pi.single x 1 : ι → ℝ≥0∞) i * h1 i) • Measure.dirac (some i)) =
        h1 x • Measure.dirac (some x') := by
      ext s hs
      rw [Measure.sum_apply _ hs, tsum_eq_single x' fun i hi => by
        rw [Pi.single_eq_of_ne (fun h' => hi (Subtype.ext h')), zero_mul, zero_smul,
          Measure.coe_zero, Pi.zero_apply], Pi.single_eq_same, one_mul]
    have hpath : ∀ (μ : Measure (Option (Function.support h1))) (c : ℝ≥0∞),
        pathLaw ((K.restrict (Function.support h1)).doobTransform fun i => h1 i)
          hh1.isExcessive.isSubstochastic_hProcess (c • μ) =
        c • pathLaw ((K.restrict (Function.support h1)).doobTransform fun i => h1 i)
          hh1.isExcessive.isSubstochastic_hProcess μ := fun μ c => by
      ext s hs
      rw [pathLaw_apply _ _ hs, lintegral_smul_measure, Measure.smul_apply,
        pathLaw_apply _ _ hs, smul_eq_mul]
    rw [hProcessPathLaw, hinit, hpath, Measure.map_smul, Measure.map_smul,
      ← hh1.hProcessExitLaw_eq_map hπ hfin1 _ (by simp),
      hProcessExitLaw_dirac_eq_withDensity hπ hh1.isExcessive hfin1 hm x', ← withDensity_smul _
        ((measurable_martinKernelAt _).div_const _)]
    congr 1
    funext ξ
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel hx (hfin1 x)]
  refine ⟨?_, hlaw⟩
  have h0 : ((pathLaw K hK (Measure.dirac (some x))).restrict {ω | ∀ n, ω n ≠ none}).map
      (martinLimit K π) (minimalMartinBoundary K π)ᶜ = 0 := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
      (hh1.martinRepresentingMeasure_compl_minimalMartinBoundary hπ hfin1 hm)
  have hMc := (measurableSet_minimalMartinBoundary hπ).compl
  rw [Measure.map_apply (measurable_martinLimit π) hMc,
    Measure.restrict_apply ((measurable_martinLimit π) hMc)] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, ae_tendsto_martinBoundary_dirac hK hπ x]
    with ω h1 h2 hs
  refine ⟨?_, (h2 hs).2⟩
  by_contra hc
  exact h1 ⟨hc, hs⟩

end Exit

end NonnegKernel
