/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FirstEntrance
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The embedded one-type tree: the branching recursion in conditional form

For a marked branching process started from a node of type `o`, let `Z k` be the number of nodes
of type `o` with exactly `k` strict ancestors of type `o` (the size of the `k`-th generation of
`o`-nodes, possibly infinite) and `N` the size of the entrance line into `{o}`. The size of a
stopping line of nodes is known before the line; hence the Markov property at the line applies
with any factor `g(Z k)`, and for every `g : ℕ∞ → [0, ∞]` and every `s`,
`𝔼[g(Z k) · s^{Z (k+1)}; Z k < ∞] = 𝔼[g(Z k) · φ(s)^{Z k}; Z k < ∞]` with `φ(s) = 𝔼[s^N]` and
`s^∞ = 0`. Taking `g` the indicator of `{m}`, `m < ∞`, gives
`𝔼[s^{Z (k+1)}; Z k = m] = ℙ(Z k = m) · φ(s)^m`: given `Z k = m`, the generating function of
`Z (k + 1)` is that of a sum of `m` independent copies of `N` (the identification of the
conditional law itself is not stated).

## Main results

* `MarkedGaltonWatson.IsNodeStoppingLine.measurableSet_encard_eq_before` — the size of a stopping
  line of nodes has fibres in the σ-algebra before the line.
* `MarkedGaltonWatson.lintegral_mul_powENat_entranceGeneration_succ` — countably many types,
  probability mark laws, measurable children counts: the recursion with a test function of `Z k`.

## Modeling decisions

* Sizes are in `ℕ∞` (`Set.encard`) and `powENat s` is `s ^ ·` with `s ^ ∞ = 0`, as in
  `MarkedGaltonWatson.lintegral_powENat_entranceGeneration_succ` (the case `g = 1`).
* The test function is any `g : ℕ∞ → [0, ∞]`; no measurability is needed since `Z k` takes
  countably many values with measurable fibres.

## Scope

* Only test functions of the current size `Z k` are treated, not of the whole history
  `Z 0, …, Z k`; the recursion is stated on the event `Z k < ∞`.

## Tags

branching process, stopping line, embedded process, generating function, Markov property
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

namespace IsNodeStoppingLine

variable {R₀ : V} {L : Sample P → Set (Address V)}

/-- **The size of a stopping line of nodes is known before the line**: its fibres are events
before the line. -/
theorem measurableSet_encard_eq_before [Countable V] (hL : IsNodeStoppingLine c R₀ L) (m : ℕ∞) :
    MeasurableSet[hL.measurableSpace] {ω : Sample P | (L ω).encard = m} := by
  intro n
  have h : {ω : Sample P | (L ω).encard = m} ∩ withinDepth L n = withinDepth L n ∩
      ⋃ (t : Finset (Address V)) (_ : (t : Set (Address V)).encard = m),
        {ω | lineUpTo c R₀ L n ω = t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hm, hn⟩
      exact ⟨hn, _, by rwa [← hL.eq_coe_lineUpTo hn], rfl⟩
    · rintro ⟨hn, t, ht, hJ⟩
      exact ⟨by rw [hL.eq_coe_lineUpTo hn, hJ, ht], hn⟩
  rw [h]
  exact (hL.measurableSet_withinDepth n).inter (MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun _ => (hL.isStoppingLine_lineUpTo n).measurableSet_eq t)

end IsNodeStoppingLine

/-- **The embedded one-type tree, conditional form.** Started from a node of type `o`, with `Z k`
the size of the `k`-th generation of `o`-nodes, `N` the size of the entrance line into `{o}` and
`φ(s) = 𝔼[s^N]`: for every `g : ℕ∞ → [0, ∞]` and every `s`,
`𝔼[g(Z k) · s^{Z (k+1)}; Z k < ∞] = 𝔼[g(Z k) · φ(s)^{Z k}; Z k < ∞]`, with `s^∞ = 0`. Here every
`μ R` is a probability law. -/
theorem lintegral_mul_powENat_entranceGeneration_succ [Countable V] (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] (hc : MeasurableChildren c) (o : V) (k : ℕ)
    (g : ℕ∞ → ℝ≥0∞) (s : ℝ≥0∞) :
    ∫⁻ ω, {ω | (entranceGeneration c {o} o k ω).Finite}.indicator
        (fun ω => g (entranceGeneration c {o} o k ω).encard *
          powENat s (entranceGeneration c {o} o (k + 1) ω).encard) ω ∂markArrayLaw μ =
      ∫⁻ ω, {ω | (entranceGeneration c {o} o k ω).Finite}.indicator
        (fun ω => g (entranceGeneration c {o} o k ω).encard *
          powENat (∫⁻ ω', powENat s (entranceLine c {o} o ω').encard ∂markArrayLaw μ)
            (entranceGeneration c {o} o k ω).encard) ω ∂markArrayLaw μ := by
  have hL := isNodeStoppingLine_entranceGeneration (P := P) hc {o} o k
  have htype : ∀ ω, ∀ u ∈ entranceGeneration c {o} o k ω, typeAt o u = o := by
    intro ω u hu
    cases k with
    | zero =>
      simp only [entranceGeneration, Set.mem_singleton_iff] at hu
      rw [hu, typeAt_nil]
    | succ k => exact typeAt_mem_of_mem_entranceGeneration hu
  have hG : Measurable[hL.measurableSpace]
      fun ω => g (entranceGeneration c {o} o k ω).encard :=
    measurable_apply_of_measurableSet_eq (mΩ := hL.measurableSpace) (Z := fun _ => ())
      measurable_const hL.measurableSet_encard_eq_before (F := fun m _ => g m)
      fun _ => measurable_const
  have key := hL.lintegral_finite_mul_prod_shift μ hG
    (f := fun _ ω' => powENat s (entranceLine c {o} o ω').encard)
    fun _ => (isNodeStoppingLine_entranceLine hc {o} o).measurable_powENat_encard s
  refine (lintegral_congr fun ω => ?_).trans (key.trans (lintegral_congr fun ω => ?_))
  · by_cases hfin : (entranceGeneration c {o} o k ω).Finite
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        encard_entranceGeneration_succ hL.1 hfin, powENat_sum,
        finprod_mem_eq_finite_toFinset_prod _ hfin]
      congr 1
      exact Finset.prod_congr rfl fun u hu => by rw [htype ω u (hfin.mem_toFinset.1 hu)]
    · have hω : ω ∉ {ω | (entranceGeneration c {o} o k ω).Finite} := hfin
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  · by_cases hfin : (entranceGeneration c {o} o k ω).Finite
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        Set.indicator_of_mem (show ω ∈ {ω | (entranceGeneration c {o} o k ω).Finite} from hfin),
        finprod_mem_eq_finite_toFinset_prod _ hfin, Finset.prod_const,
        hfin.encard_eq_coe_toFinset_card, powENat_coe]
    · have hω : ω ∉ {ω | (entranceGeneration c {o} o k ω).Finite} := hfin
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]

end MarkedGaltonWatson
