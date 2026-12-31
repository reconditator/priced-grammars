/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinDoobTransform
public import PricedGrammars.Classical.NonnegKernel.MartinExitLaw
import PricedGrammars.Classical.MeasureTheory.DiracDensity

/-!
# h-processes and the Poisson–Martin representation

For a nonnegative kernel `K` on a countable index and an excessive function `h`, finite at every
state, the *h-process* is the chain of the Doob transform by `h` of the restriction of `K` to the
set where `h` is nonzero: a substochastic kernel for every `K`, stochastic when `h` is harmonic.
Under a Martin reference `π` of `K`, the reference `π · h` is a Martin reference of the h-process,
so the convergence theorem and the exit law apply to it in its own compactification, and the map
`NonnegKernel.MartinCompactification.ofRestrictDoobTransform` carries both into the Martin
compactification of `K`. When the reference mass `∑' o, π o * h o` is finite, the exit law of the
h-process from the masses `π · h` represents `h`: `h x = ∫⁻ ξ, K_π(x, ξ) ∂ν`. For a harmonic `h`
it is carried by the Martin boundary: the Poisson–Martin representation, for every kernel with a
Martin reference, with no row bound on `K`.

## Main definitions

* `NonnegKernel.hProcessExitLaw K π hh hfin μ` — the exit law in the compactification of `K` of
  the h-process started from any initial measure `μ` on `Option (Function.support h)`.
* `NonnegKernel.martinRepresentingMeasure K π hh hfin` — the exit law from the masses `π · h`.

## Main results

Standing: `ι` countable, `π` a Martin reference of `K`, `h` finite at every state.

* `NonnegKernel.IsExcessive.isSubstochastic_hProcess` — for every kernel (no hypothesis but `h`
  excessive) the h-process kernel is substochastic; for `h` harmonic it fixes the constant one
  (`NonnegKernel.IsHarmonic.isHarmonic_hProcess_one`), and from every initial measure with no mass
  at the cemetery the h-process survives almost surely
  (`NonnegKernel.IsHarmonic.ae_hProcess_survives`).
* `NonnegKernel.IsExcessive.ae_tendsto_hProcess` (with the limit named:
  `NonnegKernel.IsExcessive.ae_tendsto_hProcess_of_nonempty`) — from every initial measure,
  almost every surviving path of the h-process converges in the compactification of `K` to a
  boundary point in the closure of the embedded support of `h`.
* `NonnegKernel.hProcessExitLaw_univ`, `NonnegKernel.hProcessExitLaw_compl_closure`,
  `NonnegKernel.IsHarmonic.hProcessExitLaw_compl_martinBoundary` — the exit law has the mass of
  the initial measure (no mass at the cemetery), lives on the closure of the embedded support of
  `h`, and is carried by the Martin boundary when `h` is harmonic.
* `NonnegKernel.hProcessExitLaw_dirac_eq_withDensity` — for `∑' o, π o * h o` finite, the exit law
  from a state `x` with `h x ≠ 0` has density `K_π(x, ·) / h x` against the representing measure;
  no finiteness of the total mass of `π`.
* `NonnegKernel.lintegral_martinKernelAt_martinRepresentingMeasure` — for `h` excessive of finite
  reference mass, `h x = ∫⁻ ξ, K_π(x, ξ) ∂ν_h` at every state, `ν_h` the representing measure, of
  mass `∑' o, π o * h o` (`NonnegKernel.martinRepresentingMeasure_univ`), carried by the boundary
  for `h` harmonic (`NonnegKernel.IsHarmonic.martinRepresentingMeasure_compl_martinBoundary`).
* `NonnegKernel.exists_martinRepresentation` — the Poisson–Martin representation: for `h`
  harmonic of finite reference mass, a finite measure on the compactification, of mass the
  reference mass, carried by the boundary, representing `h`; at a point reference reaching every
  state with a finite Green row, `NonnegKernel.exists_martinRepresentation_single` (mass `h o`).
* `NonnegKernel.exists_martinRepresentation_of_isExcessive` — the excessive form: atoms
  `(π G)(y) · (h y - (K • h) y)` at the embedded states plus a boundary measure of mass the
  reference mass of the harmonic part; `NonnegKernel.tsum_refGreen_mul_sub_add` — for every
  excessive `h` the two masses add up to its reference mass, so the potential part has finite mass
  whenever `h` has; `NonnegKernel.tsum_refGreen_mul_eq` — the mass of a potential.

## Modeling decisions

* The h-process of `h` is `(K.restrict (Function.support h)).doobTransform fun i => h i` on the
  index `Function.support h`, run at the reference `fun o => π o * h o`; its chain is the path law
  of that substochastic kernel. No row bound is asked of `K` itself: every statement about `K` is
  read through an h-process.
* The exit law of the h-process is defined from every initial measure on
  `Option (Function.support h)`; it is the zero measure when `h` vanishes everywhere (the
  h-process then has no state).
* The density theorem of the exit law needs a reference of finite total mass; the h-process is
  run at `π · h`, whose total mass is the reference mass of `h`, so the representation needs only
  that mass finite, whatever the total mass of `π`.
* Finiteness of `h` at every state follows from a finite reference mass under a Martin reference
  (`NonnegKernel.IsExcessive.ne_top_of_tsum_mul_ne_top`); the existence theorems do not assume it.

## Scope

* The representing measure is shown carried by the Martin boundary, not by its minimal part; its
  uniqueness and the minimal boundary are not treated here.
* Only harmonic and excessive functions of finite reference mass are represented; a function of
  infinite reference mass is not treated.
* The index is countable throughout the chain statements; the definitions take any index.
* For a kernel `K` that is not substochastic the convergence and the density of the exit law are
  stated for its h-processes (`NonnegKernel.IsExcessive.ae_tendsto_hProcess`,
  `NonnegKernel.hProcessExitLaw_dirac_eq_withDensity`); no path law of `K` itself is formed.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959) 433–458;
G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
E. B. Dynkin, *Boundary theory of Markov processes (the discrete case)*, Russian Math. Surveys 24
(1969) 1–42; W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

h-process, Doob transform, Martin boundary, Poisson–Martin representation, exit law, harmonic
function, excessive function
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open MeasureTheory ProbabilityTheory Filter

namespace NonnegKernel

variable {ι : Type*}

open MartinCompactification

/-! ## The kernel of the h-process -/

section Kernel

variable {K : NonnegKernel ι} {h : ι → ℝ≥0∞}

/-- **The h-process kernel is substochastic**: for every excessive `h` of every kernel, the Doob
transform by `h` of the restriction of `K` to the set where `h` is nonzero has row sums at most
one. -/
theorem IsExcessive.isSubstochastic_hProcess (hh : IsExcessive K h) :
    IsSubstochastic ((K.restrict (Function.support h)).doobTransform fun i => h i) :=
  (hh.restrict_of_support_subset subset_rfl).isSubstochastic_doobTransform

/-- For a harmonic `h`, finite at every state, the h-process kernel fixes the constant one: it is
stochastic. -/
theorem IsHarmonic.isHarmonic_hProcess_one (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) :
    IsHarmonic ((K.restrict (Function.support h)).doobTransform fun i => h i) 1 := by
  funext i
  rw [smul_apply, Pi.one_apply]
  simp only [Pi.one_apply, mul_one]
  exact (hh.restrict_of_support_subset subset_rfl).tsum_doobTransform_eq_one i.2 (hfin i)

/-- For a harmonic `h`, finite at every state, the h-process survives with mass one from every
state: `harmonicPart` of the constant one is one. -/
theorem IsHarmonic.harmonicPart_hProcess_one (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) :
    harmonicPart ((K.restrict (Function.support h)).doobTransform fun i => h i) 1 = 1 := by
  funext i
  rw [harmonicPart_apply]
  simp only [(hh.isHarmonic_hProcess_one hfin).pow_smul, iInf_const]

/-- **The h-process of a harmonic function survives almost surely**: for `h` harmonic and finite,
from every initial measure with no mass at the cemetery, almost every path of the h-process never
reaches the cemetery. -/
theorem IsHarmonic.ae_hProcess_survives [Countable ι] (hh : IsHarmonic K h)
    (hfin : ∀ i, h i ≠ ⊤) (μ : Measure (Option (Function.support h))) (h0 : μ {none} = 0) :
    ∀ᵐ ω ∂pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      hh.isExcessive.isSubstochastic_hProcess μ, ∀ n, ω n ≠ none := by
  set hK := hh.isExcessive.isSubstochastic_hProcess
  have hS : MeasurableSet {ω : ℕ → Option (Function.support h) | ∀ n, ω n ≠ none} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_setOf_eval n (· ≠ none)
  rw [ae_iff, ← Set.compl_ofPred, pathLaw_apply hK μ hS.compl]
  have hne : ∀ᵐ o ∂μ, o ∉ ({none} : Set (Option (Function.support h))) :=
    measure_eq_zero_iff_ae_notMem.1 h0
  rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
  filter_upwards [hne] with o ho
  cases o with
  | none => exact absurd rfl ho
  | some x =>
    rw [prob_compl_eq_zero_iff hS, pathLaw_dirac_some_survives,
      hh.harmonicPart_hProcess_one hfin, Pi.one_apply]

end Kernel

/-! ## The exit law of the h-process in the compactification of `K` -/

section ExitLaw

variable {K : NonnegKernel ι} {h : ι → ℝ≥0∞}

variable (K) in
open Classical in
/-- **The exit law of the h-process** in the Martin compactification of `K` at the reference `π`:
for `h` excessive and finite, the law of the Martin limit of the h-process (the Doob transform by
`h` of the restriction of `K` to the set where `h` is nonzero) started from the initial measure
`μ` on that set with its cemetery, taken in the compactification of the h-process at the reference
`π · h` and carried into that of `K` by
`NonnegKernel.MartinCompactification.ofRestrictDoobTransform`. It is the zero measure when `h`
vanishes everywhere. -/
def hProcessExitLaw (π : ι → ℝ≥0∞) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (μ : Measure (Option (Function.support h))) : Measure (MartinCompactification K π) :=
  if _ : Nonempty (Function.support h) then
    (martinExitLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      (fun o => π o * h o) hh.isSubstochastic_hProcess μ).map
        (ofRestrictDoobTransform hh.entry_eq_zero_of_notMem_support
          (fun i => Function.mem_support.1 i.2) (fun i => hfin i))
  else 0

theorem hProcessExitLaw_of_nonempty (π : ι → ℝ≥0∞) (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) (μ : Measure (Option (Function.support h)))
    [Nonempty (Function.support h)] :
    hProcessExitLaw K π hh hfin μ =
      (martinExitLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
        (fun o => π o * h o) hh.isSubstochastic_hProcess μ).map
          (ofRestrictDoobTransform hh.entry_eq_zero_of_notMem_support
            (fun i => Function.mem_support.1 i.2) (fun i => hfin i)) := by
  rw [hProcessExitLaw, dif_pos ‹_›]

theorem hProcessExitLaw_of_isEmpty (π : ι → ℝ≥0∞) (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) (μ : Measure (Option (Function.support h)))
    (he : ¬ Nonempty (Function.support h)) : hProcessExitLaw K π hh hfin μ = 0 := by
  rw [hProcessExitLaw, dif_neg he]

/-- The exit law of the h-process has the mass of an initial measure with no mass at the cemetery.
Here `h` is excessive for `K` and finite at every state. -/
theorem hProcessExitLaw_univ [Countable ι] (π : ι → ℝ≥0∞) (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) (μ : Measure (Option (Function.support h))) (h0 : μ {none} = 0) :
    hProcessExitLaw K π hh hfin μ Set.univ = μ Set.univ := by
  by_cases hne : Nonempty (Function.support h)
  · rw [hProcessExitLaw_of_nonempty,
      Measure.map_apply (measurable_ofRestrictDoobTransform _ _ _) MeasurableSet.univ,
      Set.preimage_univ, martinExitLaw_univ]
  · rw [hProcessExitLaw_of_isEmpty π hh hfin μ hne, Measure.coe_zero, Pi.zero_apply]
    have hu : (Set.univ : Set (Option (Function.support h))) = {none} := by
      ext o
      cases o with
      | none => simp
      | some x => exact absurd ⟨x⟩ hne
    rw [hu, h0]

/-- **The exit law of the h-process lives on the closure of the set where `h` is nonzero**, in the
compactification of `K`. Here `h` is excessive for `K` and finite at every state. -/
theorem hProcessExitLaw_compl_closure [Countable ι] (π : ι → ℝ≥0∞) (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) (μ : Measure (Option (Function.support h))) :
    hProcessExitLaw K π hh hfin μ (closure (ofIndex K π '' Function.support h))ᶜ = 0 := by
  by_cases hne : Nonempty (Function.support h)
  · rw [hProcessExitLaw_of_nonempty,
      Measure.map_apply (measurable_ofRestrictDoobTransform _ _ _)
        isClosed_closure.measurableSet.compl,
      ← range_ofRestrictDoobTransform hh.entry_eq_zero_of_notMem_support
        (fun i => Function.mem_support.1 i.2) (fun i => hfin i),
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty]
  · rw [hProcessExitLaw_of_isEmpty π hh hfin μ hne, Measure.coe_zero, Pi.zero_apply]

/-- **Convergence of the h-process inside the compactification of `K`**, with the limit named: for
`h` excessive and finite and `π` a Martin reference of `K`, from every initial measure, almost every
surviving path of the h-process converges in the compactification of `K` to the image of its Martin
limit, a point of the Martin boundary of `K`. -/
theorem IsExcessive.ae_tendsto_hProcess_of_nonempty [Countable ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (μ : Measure (Option (Function.support h))) [Nonempty (Function.support h)] :
    ∀ᵐ ω ∂pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      hh.isSubstochastic_hProcess μ, (∀ n, ω n ≠ none) →
        ofRestrictDoobTransform hh.entry_eq_zero_of_notMem_support
            (fun i => Function.mem_support.1 i.2) (fun i => hfin i)
            (martinLimit ((K.restrict (Function.support h)).doobTransform fun i => h i)
              (fun o => π o * h o) ω) ∈ martinBoundary K π ∧
        ∀ y : ℕ → Function.support h, (∀ n, ω n = some (y n)) →
          Tendsto (fun n => ofIndex K π (y n)) atTop
            (𝓝 (ofRestrictDoobTransform hh.entry_eq_zero_of_notMem_support
              (fun i => Function.mem_support.1 i.2) (fun i => hfin i)
              (martinLimit ((K.restrict (Function.support h)).doobTransform fun i => h i)
                (fun o => π o * h o) ω))) := by
  have hC := hh.entry_eq_zero_of_notMem_support
  have hπh := hπ.restrict_doobTransform hC (fun i => Function.mem_support.1 i.2) (fun i => hfin i)
  filter_upwards [ae_tendsto_martinBoundary hh.isSubstochastic_hProcess hπh μ] with ω hω hs
  obtain ⟨hb, ht⟩ := hω hs
  refine ⟨(ofRestrictDoobTransform_mem_martinBoundary_iff _ _ _ _).2 hb, fun y hy => ?_⟩
  have hc := ((isClosedEmbedding_ofRestrictDoobTransform hC (fun i => Function.mem_support.1 i.2)
    (fun i => hfin i) (π := π)).continuous.tendsto _).comp (ht y hy)
  refine hc.congr fun n => ?_
  simp only [Function.comp_apply, ofRestrictDoobTransform_ofIndex]

/-- **Convergence of the h-process inside the compactification of `K`**: for `h` excessive and
finite and `π` a Martin reference of `K`, from every initial measure, almost every surviving path
of the h-process converges in the compactification of `K` to a point of the Martin boundary of `K`
in the closure of the embedded set where `h` is nonzero. -/
theorem IsExcessive.ae_tendsto_hProcess [Countable ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (μ : Measure (Option (Function.support h))) :
    ∀ᵐ ω ∂pathLaw ((K.restrict (Function.support h)).doobTransform fun i => h i)
      hh.isSubstochastic_hProcess μ, (∀ n, ω n ≠ none) →
        ∃ ξ ∈ martinBoundary K π, ξ ∈ closure (ofIndex K π '' Function.support h) ∧
          ∀ y : ℕ → Function.support h, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex K π (y n)) atTop (𝓝 ξ) := by
  by_cases hne : Nonempty (Function.support h)
  · filter_upwards [hh.ae_tendsto_hProcess_of_nonempty hπ hfin μ] with ω hω hs
    obtain ⟨hb, ht⟩ := hω hs
    refine ⟨_, hb, ?_, ht⟩
    rw [← range_ofRestrictDoobTransform hh.entry_eq_zero_of_notMem_support
      (fun i => Function.mem_support.1 i.2) (fun i => hfin i)]
    exact Set.mem_range_self _
  · refine Eventually.of_forall fun ω hs => absurd ?_ (hs 0)
    cases h0 : ω 0 with
    | none => rfl
    | some x => exact absurd ⟨x⟩ hne

/-- **The exit law of a harmonic function's h-process is carried by the Martin boundary of `K`**:
for `h` harmonic and finite and `π` a Martin reference of `K`, from every initial measure with no
mass at the cemetery. -/
theorem IsHarmonic.hProcessExitLaw_compl_martinBoundary [Countable ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤)
    (μ : Measure (Option (Function.support h))) (h0 : μ {none} = 0) :
    hProcessExitLaw K π hh.isExcessive hfin μ (martinBoundary K π)ᶜ = 0 := by
  by_cases hne : Nonempty (Function.support h)
  · have hC := hh.isExcessive.entry_eq_zero_of_notMem_support
    have hπh := hπ.restrict_doobTransform hC (fun i => Function.mem_support.1 i.2)
      (fun i => hfin i)
    have hm := measurable_ofRestrictDoobTransform hC (fun i => Function.mem_support.1 i.2)
      (fun i => hfin i) (π := π)
    rw [hProcessExitLaw_of_nonempty,
      Measure.map_apply hm isClosed_martinBoundary.measurableSet.compl,
      martinExitLaw_apply _ _ _ (hm isClosed_martinBoundary.measurableSet.compl),
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_tendsto_martinBoundary hh.isExcessive.isSubstochastic_hProcess hπh μ,
      hh.ae_hProcess_survives hfin μ h0] with ω hω hs
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    exact (ofRestrictDoobTransform_mem_martinBoundary_iff _ _ _ _).2 (hω hs).1
  · rw [hProcessExitLaw_of_isEmpty π _ hfin μ hne, Measure.coe_zero, Pi.zero_apply]

variable (K) in
/-- **The representing measure** of an excessive function `h`, finite at every state, at the
reference `π`: the exit law in the compactification of `K` of the h-process started from the
masses `π · h` on the set where `h` is nonzero. -/
def martinRepresentingMeasure (π : ι → ℝ≥0∞) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤) :
    Measure (MartinCompactification K π) :=
  hProcessExitLaw K π hh hfin
    (Measure.sum fun i : Function.support h => (π i * h i) • Measure.dirac (some i))

/-- The reference mass of `h` read on the set where `h` is nonzero is its reference mass. -/
theorem tsum_support_mul_eq (π h : ι → ℝ≥0∞) :
    ∑' i : Function.support h, π i * h i = ∑' o, π o * h o :=
  tsum_subtype_eq_of_support_subset (f := fun o => π o * h o)
    (Function.support_mul_subset_right _ _)

/-- **The density of the exit law of the h-process** (Hunt's theorem at the h-process): for `h`
excessive and finite of finite reference mass under a Martin reference `π` of `K`, the exit law of
the h-process from a state `x` where `h` is nonzero has density `K_π(x, ·) / h x` with respect to
its exit law from the masses `π · h`. No finiteness of the total mass of `π` is assumed: the
h-process is run at the reference `π · h`, whose total mass is the reference mass of `h`. -/
theorem hProcessExitLaw_dirac_eq_withDensity [Countable ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (hm : ∑' o, π o * h o ≠ ⊤) (x : Function.support h) :
    hProcessExitLaw K π hh hfin (Measure.dirac (some x)) =
      (martinRepresentingMeasure K π hh hfin).withDensity
        fun ξ => martinKernelAt (x : ι) ξ / h x := by
  have : Nonempty (Function.support h) := ⟨x⟩
  have hC := hh.entry_eq_zero_of_notMem_support
  have hpos : ∀ i : Function.support h, h i ≠ 0 := fun i => Function.mem_support.1 i.2
  have hπh := hπ.restrict_doobTransform hC hpos (fun i => hfin i)
  have hsum : ∑' i : Function.support h, π i * h i ≠ ⊤ := by rwa [tsum_support_mul_eq]
  have hΦ := measurable_ofRestrictDoobTransform hC hpos (fun i => hfin i) (π := π)
  rw [martinRepresentingMeasure, hProcessExitLaw_of_nonempty, hProcessExitLaw_of_nonempty,
    martinExitLaw_dirac_eq_withDensity hh.isSubstochastic_hProcess hπh hsum x,
    ← Measure.map_withDensity_comp _ hΦ ((measurable_martinKernelAt _).div_const _)]
  congr 2
  funext η
  rw [Function.comp_apply, martinKernelAt_ofRestrictDoobTransform hC hpos (fun i => hfin i) x η,
    ENNReal.mul_div_cancel_right (hpos x) (hfin x)]

/-- The exit law of the h-process from the masses `π · h` has total mass the reference mass of `h`.
Here `h` is excessive for `K` and finite at every state. -/
theorem martinRepresentingMeasure_univ [Countable ι] (π : ι → ℝ≥0∞) (hh : IsExcessive K h)
    (hfin : ∀ i, h i ≠ ⊤) :
    martinRepresentingMeasure K π hh hfin Set.univ = ∑' o, π o * h o := by
  rw [martinRepresentingMeasure, hProcessExitLaw_univ π hh hfin _ (sum_smul_dirac_some_none _),
    Measure.sum_apply _ MeasurableSet.univ, ← tsum_support_mul_eq]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- **An excessive function is represented by the exit law of its own h-process**: for `h`
excessive and finite of finite reference mass under a Martin reference `π` of `K`, at every state
`x`, `h x = ∫⁻ ξ, K_π(x, ξ) ∂ν_h`, with `ν_h` the exit law in the compactification of `K` of the
h-process from the masses `π · h`. -/
theorem lintegral_martinKernelAt_martinRepresentingMeasure [Countable ι] {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤)
    (hm : ∑' o, π o * h o ≠ ⊤) (x : ι) :
    h x = ∫⁻ ξ, martinKernelAt x ξ
      ∂martinRepresentingMeasure K π hh hfin := by
  by_cases hx : h x = 0
  · rw [hx]
    by_cases hne : Nonempty (Function.support h)
    · have hC := hh.entry_eq_zero_of_notMem_support
      have hpos : ∀ i : Function.support h, h i ≠ 0 := fun i => Function.mem_support.1 i.2
      rw [martinRepresentingMeasure, hProcessExitLaw_of_nonempty,
        lintegral_map (measurable_martinKernelAt x)
          (measurable_ofRestrictDoobTransform hC hpos (fun i => hfin i))]
      simp only [martinKernelAt_ofRestrictDoobTransform_of_notMem hC hpos (fun i => hfin i)
        (Function.notMem_support.2 hx), lintegral_zero]
    · rw [martinRepresentingMeasure, hProcessExitLaw_of_isEmpty π hh hfin _ hne,
        lintegral_zero_measure]
  · set x' : Function.support h := ⟨x, hx⟩
    have h1 := hProcessExitLaw_univ π hh hfin (Measure.dirac (some x')) (by simp)
    rw [hProcessExitLaw_dirac_eq_withDensity hπ hh hfin hm x',
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
    simp only [div_eq_mul_inv] at h1
    rw [lintegral_mul_const _ (measurable_martinKernelAt _)] at h1
    have h2 : (∫⁻ ξ, martinKernelAt x ξ ∂martinRepresentingMeasure K π hh hfin) / h x = 1 := by
      rw [div_eq_mul_inv]; exact h1
    exact ((ENNReal.div_eq_one_iff hx (hfin x)).1 h2).symm

/-- The representing measure is finite when the reference mass of `h` is finite. Here `h` is
excessive for `K` and finite at every state. -/
theorem isFiniteMeasure_martinRepresentingMeasure [Countable ι] {π : ι → ℝ≥0∞}
    (hh : IsExcessive K h) (hfin : ∀ i, h i ≠ ⊤) (hm : ∑' o, π o * h o ≠ ⊤) :
    IsFiniteMeasure (martinRepresentingMeasure K π hh hfin) :=
  ⟨by rw [martinRepresentingMeasure_univ]; exact hm.lt_top⟩

/-- **The representing measure of a harmonic function is carried by the Martin boundary**. Here `π`
is a Martin reference of `K` and `h` is finite at every state. -/
theorem IsHarmonic.martinRepresentingMeasure_compl_martinBoundary [Countable ι]
    {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π) (hh : IsHarmonic K h) (hfin : ∀ i, h i ≠ ⊤) :
    martinRepresentingMeasure K π hh.isExcessive hfin (martinBoundary K π)ᶜ = 0 :=
  hh.hProcessExitLaw_compl_martinBoundary hπ hfin _ (sum_smul_dirac_some_none _)

end ExitLaw

/-! ## The Poisson–Martin representation -/

section Representation

variable {K : NonnegKernel ι} {π h : ι → ℝ≥0∞}

/-- **The Poisson–Martin representation** (existence): for every nonnegative kernel `K` on a
countable index with a Martin reference `π`, every harmonic function `h` of finite reference mass
`∑' o, π o * h o` is `h x = ∫⁻ ξ, K_π(x, ξ) ∂ν` for a finite measure `ν` on the Martin
compactification, carried by the Martin boundary, of total mass the reference mass of `h`. The
measure is `NonnegKernel.martinRepresentingMeasure`, the exit law of the h-process. -/
theorem exists_martinRepresentation [Countable ι] (hπ : IsMartinReference K π)
    (hh : IsHarmonic K h) (hm : ∑' o, π o * h o ≠ ⊤) :
    ∃ ν : Measure (MartinCompactification K π), IsFiniteMeasure ν ∧
      ν Set.univ = ∑' o, π o * h o ∧ ν (martinBoundary K π)ᶜ = 0 ∧
      ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν := by
  have hfin : ∀ i, h i ≠ ⊤ := fun i =>
    hh.isExcessive.ne_top_of_tsum_mul_ne_top hm (hπ.refGreen_ne_zero i)
  exact ⟨_, isFiniteMeasure_martinRepresentingMeasure hh.isExcessive hfin hm,
    martinRepresentingMeasure_univ π hh.isExcessive hfin,
    hh.martinRepresentingMeasure_compl_martinBoundary hπ hfin,
    lintegral_martinKernelAt_martinRepresentingMeasure hπ hh.isExcessive hfin hm⟩

/-- **The mass of a potential against the reference**: `∑' y, (π G)(y) · d y` is the reference
mass `∑' o, π o * potential K d o` of the potential of `d`. -/
theorem tsum_refGreen_mul_eq (K : NonnegKernel ι) (π d : ι → ℝ≥0∞) :
    ∑' y, refGreen K π y * d y = ∑' o, π o * potential K d o := by
  simp only [refGreen_apply, ← green_smul, smul_apply, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun o => tsum_congr fun y => mul_assoc _ _ _

/-- **The masses of the Riesz decomposition**: for every excessive `h`, the reference mass of `h`
splits into the mass `∑' y, (π G)(y) · (h y - (K • h) y)` of its potential part and the reference
mass of its harmonic part. In particular the potential part has finite mass whenever `h` has. -/
theorem tsum_refGreen_mul_sub_add (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (hh : IsExcessive K h) :
    ∑' y, refGreen K π y * (h y - (K • h) y) + ∑' o, π o * harmonicPart K h o =
      ∑' o, π o * h o := by
  have e := tsum_refGreen_mul_eq K π (h - K • h)
  simp only [Pi.sub_apply] at e
  rw [e, ← ENNReal.tsum_add]
  refine tsum_congr fun o => ?_
  rw [← mul_add]
  exact congrArg (π o * ·) (congrFun (potential_sub_add_harmonicPart hh) o)

/-- **The excessive form of the representation** (Dynkin): under a Martin reference `π` on a
countable index, every excessive `h` of finite reference mass is
`h x = ∫⁻ ξ, K_π(x, ξ) ∂(α + ν)`, where `α` puts the mass `(π G)(y) · (h y - (K • h) y)` at each
embedded state `y` (the potential part of the Riesz decomposition) and `ν` is a finite measure
carried by the Martin boundary of mass the reference mass of the harmonic part (the representing
measure of the harmonic part). The two masses add up to the reference mass of `h`. -/
theorem exists_martinRepresentation_of_isExcessive [Countable ι] (hπ : IsMartinReference K π)
    (hh : IsExcessive K h) (hm : ∑' o, π o * h o ≠ ⊤) :
    ∃ ν : Measure (MartinCompactification K π), IsFiniteMeasure ν ∧
      ν Set.univ = ∑' o, π o * harmonicPart K h o ∧ ν (martinBoundary K π)ᶜ = 0 ∧
      ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ
        ∂(Measure.sum (fun y => (refGreen K π y * (h y - (K • h) y)) •
          Measure.dirac (ofIndex K π y)) + ν) := by
  have hfin : ∀ i, h i ≠ ⊤ := fun i => hh.ne_top_of_tsum_mul_ne_top hm (hπ.refGreen_ne_zero i)
  have hu : IsHarmonic K (harmonicPart K h) :=
    isHarmonic_harmonicPart hh fun i => ne_top_of_le_ne_top (hfin i) (hh i)
  have hum : ∑' o, π o * harmonicPart K h o ≠ ⊤ :=
    ne_top_of_le_ne_top hm (ENNReal.tsum_le_tsum fun o =>
      mul_le_mul_right (harmonicPart_le K h o) _)
  obtain ⟨ν, hνf, hνu, hνb, hνr⟩ := exists_martinRepresentation hπ hu hum
  refine ⟨ν, hνf, hνu, hνb, fun x => ?_⟩
  have ha := lintegral_martinKernelAt_sum_dirac_ofIndex hπ (h - K • h) x
  simp only [Pi.sub_apply] at ha
  rw [lintegral_add_measure, ha, ← hνr x]
  exact (congrFun (potential_sub_add_harmonicPart hh) x).symm

/-- **The representation at a point reference**: for `o` reaching every state with `G(o, ·)` finite
(on a countable index), every harmonic `h` finite at `o` is `h x = ∫⁻ ξ, K_{δ_o}(x, ξ) ∂ν` for a
finite measure `ν` of mass `h o` carried by the Martin boundary at the reference `δ_o`. -/
theorem exists_martinRepresentation_single [Countable ι] [DecidableEq ι] {o : ι}
    (hr : ∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y) (ht : ∀ y, green K o y ≠ ⊤)
    (hh : IsHarmonic K h) (ho : h o ≠ ⊤) :
    ∃ ν : Measure (MartinCompactification K (Pi.single o 1)), IsFiniteMeasure ν ∧
      ν Set.univ = h o ∧ ν (martinBoundary K (Pi.single o 1))ᶜ = 0 ∧
      ∀ x, h x = ∫⁻ ξ, martinKernelAt x ξ ∂ν := by
  have hs : ∑' i, (Pi.single o 1 : ι → ℝ≥0∞) i * h i = h o := by
    rw [tsum_eq_single o fun i hi => by rw [Pi.single_eq_of_ne hi, zero_mul],
      Pi.single_eq_same, one_mul]
  have := exists_martinRepresentation (isMartinReference_single hr ht) hh (hs ▸ ho)
  rwa [hs] at this

end Representation

end NonnegKernel
