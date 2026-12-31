/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundary
import Mathlib.Topology.Metrizable.Urysohn
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.MartinRepresentation
import PricedGrammars.Classical.NonnegKernel.MinimalMartinBoundaryDoobTransform

/-!
# The Martin boundary of a nonnegative kernel, stated whole

The theorems of this module state the sentences of the Martin boundary theory of a nonnegative
kernel `K` on a type `ι` at a reference measure `π`, each as one conjunction of facts proved in
the modules it imports, except one new composition, stated at a Martin reference and at a point
reference: the representation of an excessive function by atoms on the index and a measure
carried by the MINIMAL Martin boundary, with that measure unique.

## Main results

* `NonnegKernel.martinCompactification_readings` — `π` a Martin reference: the bound and the
  column normalisation of the Martin kernel; the compactification compact (every `ι`) and
  metrisable (`ι` countable); the extended kernel excessive at every point, harmonic at every
  boundary point when every row has finite support, and injective on the boundary.
* `NonnegKernel.isMartinReference_single_readings` — the point reference `Pi.single o 1`: a Martin
  reference iff the Green row of `o` is positive and finite, iff `o` reaches every state with a
  finite Green row; for an irreducible kernel iff `green K o o` is finite.
* `NonnegKernel.martinExitLaw_dirac_readings` — `ι` countable and nonempty, `K` substochastic, `π`
  a Martin reference: the exit law from a state gives the boundary the survival probability and
  each embedded state `y` the mass `G(x, y)(1 − ∑' j, K y j)`; when `∑' i, π i` is finite it has
  density `K_π(x, ·)` against the exit law from `π`.
* `NonnegKernel.martinRepresentation_cone`, `NonnegKernel.martinRepresentation_cone_single` — `ι`
  countable: the cone isomorphism with its additivity, homogeneity and mass identity, at a Martin
  reference and at a point reference reaching every state with a finite Green row.
* `NonnegKernel.minimalMartinBoundary_readings` — `ι` countable, `π` a Martin reference: minimal
  harmonic functions of reference mass one are the kernels of the minimal boundary, one point
  each; the minimal boundary through representing measures; its measurability.
* `NonnegKernel.martinExit_readings` — `ι` countable and nonempty, `π` a Martin reference: the exit
  theorem of the chain of a substochastic kernel (survival function of finite reference mass) and
  of the h-process of a harmonic function (finite, of finite reference mass).
* `NonnegKernel.MartinCompactification.doobTransformHomeomorph_readings` — `g` positive and finite:
  the Martin kernel, the Martin reference, the embedded index, the extended kernel, the boundary,
  the minimal boundary and the minimal harmonic functions under the Doob transform by `g`, and
  (`ι` countable, `π` a Martin reference) the representing measures.
* `NonnegKernel.exists_martinRepresentation_minimal_of_isExcessive`,
  `NonnegKernel.exists_martinRepresentation_minimal_single_of_isExcessive` — `ι` countable and `π` a
  Martin reference: an excessive function of finite reference mass is the integral of the Martin
  kernel against the atoms `(π G)(y) · (h − K h)(y)` at the embedded states plus a finite measure
  carried by the minimal Martin boundary, of mass the reference mass of the harmonic part, and that
  measure is unique; likewise at a point reference reaching every state with a finite Green row, for
  `h` finite at the point.

## Modeling decisions

* A packaged theorem states its parts as they are proved, each conjunct with the hypotheses it
  needs: the hypotheses common to every part are binders of the theorem, and a hypothesis that
  only one part needs (finite rows, a countable index, finite total reference mass, a
  substochastic kernel) is the premise of that conjunct. An instance conjunct (compactness,
  metrisability) is stated as the `Prop` of its class.
* The excessive representation keeps the atoms of
  `NonnegKernel.exists_martinRepresentation_of_isExcessive` at the embedded states and replaces
  the boundary measure by the representing measure of the harmonic part
  (`NonnegKernel.harmonicPart`), which is carried by the minimal boundary; its uniqueness is
  uniqueness of the boundary measure once the atoms are those of `h − K h`.

## Scope

* The atoms of the excessive representation are fixed by `h − K h`; uniqueness of the whole
  measure among measures carried by the embedded index and the minimal boundary together is not
  stated here.
* Each part keeps the hypotheses of the theorem it comes from. Finite total reference mass cannot
  be dropped from the density of the exit law
  (`NonnegKernel.MartinReferenceWitness.natRay_martinExitLaw_ne_withDensity`), nor finite rows
  from harmonicity at the boundary
  (`NonnegKernel.MartinReferenceWitness.fan_exists_martinBoundary_not_isHarmonic`); whether the
  exit theorem of the chain holds when the survival function has infinite reference mass is not
  treated.
* A change of reference measure and representations by measures that are not finite are not
  treated.

## References

R. S. Martin, *Minimal positive harmonic functions*, Trans. Amer. Math. Soc. 49 (1941) 137–172;
G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
E. B. Dynkin, *Boundary theory of Markov processes (the discrete case)*, Russian Math. Surveys 24
(1969) 1–42; W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

Martin kernel, Martin compactification, Martin boundary, minimal Martin boundary, exit law,
h-process, Martin representation, Doob transform
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open MeasureTheory Filter

namespace NonnegKernel

variable {ι : Type*}

open MartinCompactification

/-! ### The Martin kernel and the compactification -/

/-- **The Martin kernel and its compactification.** Under a Martin reference `π`: the Martin kernel
is bounded by `G(x, x) / (π G)(x)` and each column has reference mass one; the compactification is
compact, and metrisable on a countable index; the extended kernel `K_π(·, ξ)` is excessive at every
point, harmonic at every boundary point when every row of `K` has finite support, and determines
the boundary point. -/
theorem martinCompactification_readings {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    (∀ x y, martinKernel K π x y ≤ green K x x / refGreen K π x) ∧
    (∀ y, ∑' o, π o * martinKernel K π o y = 1) ∧
    CompactSpace (MartinCompactification K π) ∧
    (Countable ι → TopologicalSpace.MetrizableSpace (MartinCompactification K π)) ∧
    (∀ ξ : MartinCompactification K π, IsExcessive K fun x => martinKernelAt x ξ) ∧
    ((∀ x, (Function.support (K x)).Finite) →
      ∀ ξ ∈ martinBoundary K π, IsHarmonic K fun x => martinKernelAt x ξ) ∧
    Set.InjOn (fun (ξ : MartinCompactification K π) x => martinKernelAt x ξ)
      (martinBoundary K π) :=
  ⟨martinKernel_le hπ, tsum_mul_martinKernel hπ, inferInstance, fun _ => inferInstance,
    isExcessive_martinKernelAt, fun hK _ hξ => isHarmonic_martinKernelAt_of_finite hπ hK hξ,
    injOn_martinKernelAt⟩

/-- **The point reference.** The point mass at `o` is a Martin reference exactly when the Green row
of `o` is positive and finite, equivalently when every state is reached from `o` and the row is
finite; for an irreducible kernel, exactly when `green K o o` is finite. A point reference gives
the Martin kernel the value one on the row of `o`. -/
theorem isMartinReference_single_readings [DecidableEq ι] (K : NonnegKernel ι) (o : ι) :
    (IsMartinReference K (Pi.single o 1) ↔ ∀ y, green K o y ≠ 0 ∧ green K o y ≠ ⊤) ∧
    (IsMartinReference K (Pi.single o 1) ↔
      (∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y) ∧ ∀ y, green K o y ≠ ⊤) ∧
    (K.IsIrreducible → (IsMartinReference K (Pi.single o 1) ↔ green K o o ≠ ⊤)) ∧
    (IsMartinReference K (Pi.single o 1) → ∀ y, martinKernel K (Pi.single o 1) o y = 1) := by
  refine ⟨isMartinReference_single_iff K o,
    ⟨fun h => ?_, fun h => isMartinReference_single h.1 h.2⟩,
    fun hK => ⟨fun h => ?_, hK.isMartinReference_single⟩, martinKernel_single_apply_self⟩
  · have h' := (isMartinReference_single_iff K o).1 h
    exact ⟨fun y => (green_apply_ne_zero_iff K o y).1 (h' y).1, fun y => (h' y).2⟩
  · exact ((isMartinReference_single_iff K o).1 h o).2

/-! ### The exit law -/

/-- **The exit law from a state.** For a substochastic `K` on a countable nonempty index and a
Martin reference `π`, the exit law from the state `x` gives the Martin boundary the survival
probability `harmonicPart K 1 x` and the embedded state `y` the mass `G(x, y)(1 − ∑' j, K y j)`;
when `π` has finite total mass, it has density `K_π(x, ·)` against the exit law from the masses
`π`. -/
theorem martinExitLaw_dirac_readings [Countable ι] [Nonempty ι] {K : NonnegKernel ι}
    (hK : IsSubstochastic K) {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π) :
    (∀ x, martinExitLaw K π hK (Measure.dirac (some x)) (martinBoundary K π) =
      harmonicPart K 1 x) ∧
    (∀ x y, martinExitLaw K π hK (Measure.dirac (some x)) {ofIndex K π y} =
      green K x y * (1 - ∑' j, K y j)) ∧
    (∑' i, π i ≠ ⊤ → ∀ x, martinExitLaw K π hK (Measure.dirac (some x)) =
      (martinExitLaw K π hK (Measure.sum fun i => π i • Measure.dirac (some i))).withDensity
        fun ξ => martinKernelAt x ξ) :=
  ⟨martinExitLaw_dirac_martinBoundary hK hπ, martinExitLaw_dirac_singleton_ofIndex hK hπ,
    fun hsum => martinExitLaw_dirac_eq_withDensity hK hπ hsum⟩

/-! ### The cone of harmonic functions -/

/-- **The cone isomorphism, as a cone.** On a countable index, under a Martin reference `π`,
`ν ↦ (x ↦ ∫⁻ ξ, K_π(x, ξ) ∂ν)` is a bijection from the finite measures carried by the minimal
Martin boundary onto the harmonic functions of finite reference mass; it is additive and
`ℝ≥0∞`-homogeneous in `ν`; and a measure carried by the minimal boundary has the reference mass of
the function it represents. -/
theorem martinRepresentation_cone [Countable ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    Set.BijOn (fun (ν : Measure (MartinCompactification K π)) x => ∫⁻ ξ, martinKernelAt x ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary K π)ᶜ = 0}
      {h | IsHarmonic K h ∧ ∑' o, π o * h o ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification K π)) (x : ι),
      ∫⁻ ξ, martinKernelAt x ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt x ξ ∂ν + ∫⁻ ξ, martinKernelAt x ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification K π)) (x : ι),
      ∫⁻ ξ, martinKernelAt x ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt x ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification K π), ν (minimalMartinBoundary K π)ᶜ = 0 →
      ∑' o, π o * ∫⁻ ξ, martinKernelAt o ξ ∂ν = ν Set.univ :=
  ⟨martinRepresentation_bijOn hπ,
    fun ν ν' x => congrFun (lintegral_martinKernelAt_add_measure ν ν') x,
    fun c ν x => congrFun (lintegral_martinKernelAt_smul_measure c ν) x,
    fun _ hν => tsum_mul_eq_of_eq_lintegral hν fun _ => rfl⟩

/-- **The cone isomorphism at a point reference, as a cone.** On a countable index, for a state
`o` from which every state is reached and whose Green row is finite,
`ν ↦ (x ↦ ∫⁻ ξ, K(x, ξ) ∂ν)` at the reference `Pi.single o 1` is a bijection from the finite
measures carried by the minimal Martin boundary onto the harmonic functions finite at every state;
it is additive and `ℝ≥0∞`-homogeneous in `ν`; and a measure carried by the minimal boundary has
mass the value at `o` of the function it represents. -/
theorem martinRepresentation_cone_single [Countable ι] [DecidableEq ι] {K : NonnegKernel ι}
    {o : ι} (hr : ∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y)
    (ht : ∀ y, green K o y ≠ ⊤) :
    Set.BijOn (fun (ν : Measure (MartinCompactification K (Pi.single o 1))) x =>
        ∫⁻ ξ, martinKernelAt x ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧ ν (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0}
      {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification K (Pi.single o 1))) (x : ι),
      ∫⁻ ξ, martinKernelAt x ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt x ξ ∂ν + ∫⁻ ξ, martinKernelAt x ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification K (Pi.single o 1))) (x : ι),
      ∫⁻ ξ, martinKernelAt x ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt x ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification K (Pi.single o 1)),
      ν (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt o ξ ∂ν :=
  ⟨martinRepresentation_bijOn_single hr ht,
    fun ν ν' x => congrFun (lintegral_martinKernelAt_add_measure ν ν') x,
    fun c ν x => congrFun (lintegral_martinKernelAt_smul_measure c ν) x,
    fun _ hν => measure_univ_eq_lintegral_single hν⟩

/-! ### Minimal harmonic functions and the minimal boundary -/

/-- **Minimal harmonic functions and the minimal Martin boundary.** On a countable index, under a
Martin reference `π`: a function of reference mass one is minimal harmonic exactly when it is the
kernel `K_π(·, ξ)` of exactly one point `ξ` of the minimal boundary; a point is in the minimal
boundary exactly when it is a boundary point with harmonic kernel of reference mass one whose
representing measure is the point mass at it; and the minimal boundary is measurable. -/
theorem minimalMartinBoundary_readings [Countable ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    (∀ u : ι → ℝ≥0∞, ∑' o, π o * u o = 1 →
      (IsMinimalHarmonic K u ↔
        ∃! ξ, ξ ∈ minimalMartinBoundary K π ∧ u = fun x => martinKernelAt x ξ)) ∧
    (∀ ξ : MartinCompactification K π, ξ ∈ minimalMartinBoundary K π ↔
      ξ ∈ martinBoundary K π ∧ IsHarmonic K (fun x => martinKernelAt x ξ) ∧
        ∑' o, π o * martinKernelAt o ξ = 1 ∧
        martinRepresentingMeasure K π (isExcessive_martinKernelAt ξ)
          (fun x => martinKernelAt_ne_top hπ x ξ) = Measure.dirac ξ) ∧
    MeasurableSet (minimalMartinBoundary K π) :=
  ⟨fun _ hu => isMinimalHarmonic_iff_existsUnique hπ hu, fun _ => mem_minimalMartinBoundary_iff hπ,
    measurableSet_minimalMartinBoundary hπ⟩

/-! ### The exit theorem -/

/-- **The exit theorem.** On a countable nonempty index, under a Martin reference `π`:
- for a substochastic `K` whose survival function `harmonicPart K 1` has finite reference mass,
  the chain from a state `x`, on the event that it never reaches the cemetery, converges almost
  surely in the Martin compactification to a point of the minimal Martin boundary, and the law of
  the limit on that event has density `K_π(x, ·)` against the representing measure of the
  survival function;
- for `h` harmonic, finite, of finite reference mass, the h-process from a state `x` with
  `h x ≠ 0` converges almost surely to a point of the minimal Martin boundary, and the law of the
  limit has density `K_π(x, ·) / h x` against the representing measure of `h`. -/
theorem martinExit_readings [Countable ι] [Nonempty ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    (∀ (hK : IsSubstochastic K), ∑' o, π o * harmonicPart K 1 o ≠ ⊤ → ∀ x : ι,
      (∀ᵐ ω ∂pathLaw K hK (Measure.dirac (some x)), (∀ n, ω n ≠ none) →
        martinLimit K π ω ∈ minimalMartinBoundary K π ∧
          ∀ y : ℕ → ι, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex K π (y n)) atTop (𝓝 (martinLimit K π ω))) ∧
      ((pathLaw K hK (Measure.dirac (some x))).restrict {ω | ∀ n, ω n ≠ none}).map
          (martinLimit K π) =
        (martinRepresentingMeasure K π hK.isHarmonic_harmonicPart_one.isExcessive
          (harmonicPart_one_ne_top K)).withDensity fun ξ => martinKernelAt x ξ) ∧
    (∀ (h : ι → ℝ≥0∞) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤), ∑' o, π o * h o ≠ ⊤ →
      ∀ x : Function.support h,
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
          fun ξ => martinKernelAt (x : ι) ξ / h x) :=
  ⟨fun hK hm x => pathLaw_dirac_exit hK hπ hm x,
    fun _ hh hfin hm x => hh.hProcess_exit hπ hfin hm x⟩

/-! ### The transfer along a Doob transform -/

namespace MartinCompactification

/-- **The Martin boundary under a Doob transform.** For `g` positive and finite at every state, the
Doob transform `K^g` at the reference `π · g` has the Martin kernel of `K` at `π` divided by `g` at
the first argument, and `π · g` is a Martin reference of `K^g` exactly when `π` is one of `K`; the
homeomorphism `NonnegKernel.MartinCompactification.doobTransformHomeomorph` of the
compactifications fixes the embedded states, divides the extended kernel by `g`, and maps the
Martin boundary and the minimal Martin boundary onto those of `K^g`; `u / g` is minimal harmonic
for `K^g` exactly when `u` is for `K`; and, on a countable index under a Martin reference, the
representing measure of `h / g` for `K^g` is the image of that of `h` for every harmonic `h`,
finite, of finite reference mass. -/
theorem doobTransformHomeomorph_readings {K : NonnegKernel ι} {π g : ι → ℝ≥0∞}
    (hpos : ∀ i, g i ≠ 0) (hfin : ∀ i, g i ≠ ⊤) :
    (∀ x y, martinKernel (K.doobTransform g) (fun o => π o * g o) x y =
      martinKernel K π x y / g x) ∧
    (IsMartinReference (K.doobTransform g) (fun o => π o * g o) ↔ IsMartinReference K π) ∧
    (∀ y, doobTransformHomeomorph hpos hfin (ofIndex K π y) =
      ofIndex (K.doobTransform g) (fun o => π o * g o) y) ∧
    (∀ (x : ι) (ξ : MartinCompactification K π),
      martinKernelAt x (doobTransformHomeomorph hpos hfin ξ) = martinKernelAt x ξ / g x) ∧
    doobTransformHomeomorph hpos hfin '' martinBoundary K π =
      martinBoundary (K.doobTransform g) (fun o => π o * g o) ∧
    doobTransformHomeomorph hpos hfin '' minimalMartinBoundary K π =
      minimalMartinBoundary (K.doobTransform g) (fun o => π o * g o) ∧
    (∀ u : ι → ℝ≥0∞,
      IsMinimalHarmonic (K.doobTransform g) (fun j => u j / g j) ↔ IsMinimalHarmonic K u) ∧
    (Countable ι → IsMartinReference K π → ∀ (h : ι → ℝ≥0∞) (hh : IsHarmonic K h)
      (hfinh : ∀ i, h i ≠ ⊤), ∑' o, π o * h o ≠ ⊤ →
      ∀ (hh' : IsExcessive (K.doobTransform g) fun j => h j / g j)
        (hfin' : ∀ i, h i / g i ≠ ⊤),
        martinRepresentingMeasure (K.doobTransform g) (fun o => π o * g o) hh' hfin' =
          (martinRepresentingMeasure K π hh.isExcessive hfinh).map
            (doobTransformHomeomorph hpos hfin)) :=
  ⟨martinKernel_doobTransform hpos hfin π, isMartinReference_doobTransform_iff hpos hfin π,
    doobTransformHomeomorph_ofIndex hpos hfin, martinKernelAt_doobTransformHomeomorph hpos hfin,
    image_doobTransformHomeomorph_martinBoundary hpos hfin,
    image_doobTransformHomeomorph_minimalMartinBoundary hpos hfin,
    isMinimalHarmonic_doobTransform_div_iff hpos hfin,
    fun _ hπ _ hh hfinh hm hh' hfin' =>
      martinRepresentingMeasure_doobTransform hpos hfin hπ hh hfinh hm hh' hfin'⟩

end MartinCompactification

/-! ### Excessive functions over the minimal boundary -/

/-- **Excessive functions over the minimal Martin boundary.** On a countable index, under a Martin
reference `π`, an excessive function `h` of finite reference mass is
`h x = ∫⁻ ξ, K_π(x, ξ) ∂(α + ν)`, where `α` puts the mass `(π G)(y) · (h y − (K • h) y)` at each
embedded state `y` and `ν` is a finite measure carried by the MINIMAL Martin boundary, of mass the
reference mass of the harmonic part of `h`; and `ν` is the only finite measure carried by the
minimal boundary that represents `h` together with these atoms. -/
theorem exists_martinRepresentation_minimal_of_isExcessive [Countable ι] {K : NonnegKernel ι}
    {π h : ι → ℝ≥0∞} (hπ : IsMartinReference K π) (hh : IsExcessive K h)
    (hm : ∑' o, π o * h o ≠ ⊤) :
    ∃ ν : Measure (MartinCompactification K π),
      (IsFiniteMeasure ν ∧ ν Set.univ = ∑' o, π o * harmonicPart K h o ∧
        ν (minimalMartinBoundary K π)ᶜ = 0 ∧
        ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ
          ∂(Measure.sum (fun y => (refGreen K π y * (h y - (K • h) y)) •
            Measure.dirac (ofIndex K π y)) + ν)) ∧
      ∀ ν' : Measure (MartinCompactification K π), IsFiniteMeasure ν' →
        ν' (minimalMartinBoundary K π)ᶜ = 0 →
        (∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ
          ∂(Measure.sum (fun y => (refGreen K π y * (h y - (K • h) y)) •
            Measure.dirac (ofIndex K π y)) + ν')) → ν' = ν := by
  have hfin : ∀ i, h i ≠ ⊤ := fun i => hh.ne_top_of_tsum_mul_ne_top hm (hπ.refGreen_ne_zero i)
  have hu : IsHarmonic K (harmonicPart K h) :=
    isHarmonic_harmonicPart hh fun i => ne_top_of_le_ne_top (hfin i) (hh i)
  have hum : ∑' o, π o * harmonicPart K h o ≠ ⊤ :=
    ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum fun o =>
      mul_le_mul_right (harmonicPart_le K h o) _)
  obtain ⟨ν, hνf, hνu, hνM, hνr⟩ := exists_martinRepresentation_minimal hπ hu hum
  have ha : ∀ x, ∫⁻ ξ, martinKernelAt x ξ
      ∂Measure.sum (fun y => (refGreen K π y * (h y - (K • h) y)) •
        Measure.dirac (ofIndex K π y)) = potential K (h - K • h) x := fun x => by
    simpa only [Pi.sub_apply] using lintegral_martinKernelAt_sum_dirac_ofIndex hπ (h - K • h) x
  have hR : ∀ x, potential K (h - K • h) x + harmonicPart K h x = h x := fun x =>
    congrFun (potential_sub_add_harmonicPart hh) x
  refine ⟨ν, ⟨hνf, hνu, hνM, fun x => ?_⟩, fun ν' hν'f hν'M hrep => ?_⟩
  · rw [lintegral_add_measure, ha, ← hνr x]
    exact (hR x).symm
  · refine martinRepresentation_unique hπ hν'M hνM fun x => ?_
    have e := hrep x
    rw [lintegral_add_measure, ha] at e
    have hp : potential K (h - K • h) x ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin x) ((hR x) ▸ le_self_add)
    rw [← hνr x]
    exact (ENNReal.add_right_inj hp).1 (e.symm.trans (hR x).symm)

/-- **Excessive functions over the minimal Martin boundary at a point reference.** On a countable
index, for a state `o` from which every state is reached and whose Green row is finite, an
excessive function `h` finite at `o` is `h x = ∫⁻ ξ, K(x, ξ) ∂(α + ν)` at the reference
`Pi.single o 1`, where `α` puts the mass `G(o, y) · (h y − (K • h) y)` at each embedded state `y`
and `ν` is a finite measure carried by the minimal Martin boundary of mass the value at `o` of the
harmonic part of `h`; and `ν` is the only finite measure carried by the minimal boundary that
represents `h` together with these atoms. -/
theorem exists_martinRepresentation_minimal_single_of_isExcessive [Countable ι] [DecidableEq ι]
    {K : NonnegKernel ι} {o : ι} {h : ι → ℝ≥0∞}
    (hr : ∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y) (ht : ∀ y, green K o y ≠ ⊤)
    (hh : IsExcessive K h) (ho : h o ≠ ⊤) :
    ∃ ν : Measure (MartinCompactification K (Pi.single o 1)),
      (IsFiniteMeasure ν ∧ ν Set.univ = harmonicPart K h o ∧
        ν (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0 ∧
        ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ
          ∂(Measure.sum (fun y => (green K o y * (h y - (K • h) y)) •
            Measure.dirac (ofIndex K (Pi.single o 1) y)) + ν)) ∧
      ∀ ν' : Measure (MartinCompactification K (Pi.single o 1)), IsFiniteMeasure ν' →
        ν' (minimalMartinBoundary K (Pi.single o 1))ᶜ = 0 →
        (∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ
          ∂(Measure.sum (fun y => (green K o y * (h y - (K • h) y)) •
            Measure.dirac (ofIndex K (Pi.single o 1) y)) + ν')) → ν' = ν := by
  have h1 : ∑' i, (Pi.single o 1 : ι → ℝ≥0∞) i * h i ≠ ⊤ := by rwa [tsum_single_mul]
  have := exists_martinRepresentation_minimal_of_isExcessive (isMartinReference_single hr ht) hh h1
  simpa only [refGreen_single, tsum_single_mul] using this

end NonnegKernel
