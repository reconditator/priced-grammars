/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process

/-!
# The marks of a marked branching process at addresses and at finitely many slots

For the law of the sample of a marked branching process (independent marks at every address, the
type-`R` mark drawn from the probability law `μ R`): the mark of type `R` at any address has the law
`μ R`; with countably many types, almost surely no mark falls in a set its law gives measure zero;
and the marks at the root and the subtree samples at the slots of a finite set are independent, with
the product of their probabilities.

## Main results

* `MarkedGaltonWatson.markArrayLaw_apply_mem` — the mark of type `R` at an address has the law
  `μ R`.
* `MarkedGaltonWatson.ae_forall_notMem` — countably many types: almost surely no mark lies in a
  null set of its law.
* `MarkedGaltonWatson.measurableSet_root_mem_forall_shift_mem`,
  `MarkedGaltonWatson.markArrayLaw_root_mem_forall_shift_mem` — the event that the root marks lie
  in `T` and the subtree samples at the slots of a finite set lie in given events is measurable,
  and its probability is the product.

## Modeling decisions

* The sample and its law are those of `MarkedGaltonWatson.markArrayLaw`; the subtree sample at a
  slot is `MarkedGaltonWatson.shift`, and the root and the slots are split by
  `MarkedGaltonWatson.rootSplit`.

## Scope

* Finitely many slots only; the independence over infinitely many slots is not stated. The case
  of one slot is `MarkedGaltonWatson.markArrayLaw_root_mem_shift_mem`.

## Tags

marked branching process, Galton–Watson, independence, product measure
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)]

/-- **The mark of type `R` at an address has the law `μ R`** under the law of the sample. -/
theorem markArrayLaw_apply_mem (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    (u : Address V) (R : V) {T : Set (P R)} (hT : MeasurableSet T) :
    markArrayLaw μ {ω | ω u R ∈ T} = μ R T :=
  ((measurePreserving_eval_infinitePi μ R).comp
    (measurePreserving_eval_infinitePi (fun _ : Address V => Measure.infinitePi μ)
      u)).measure_preimage hT.nullMeasurableSet

/-- **Almost surely no mark falls in a null set**: with countably many types, if the mark law of
every type gives the measurable set `N R` measure zero, then almost surely no mark of type `R` at
any address lies in `N R`. -/
theorem ae_forall_notMem [Countable V] (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    {N : ∀ R, Set (P R)} (hN : ∀ R, MeasurableSet (N R)) (h0 : ∀ R, μ R (N R) = 0) :
    ∀ᵐ ω ∂markArrayLaw μ, ∀ u R, ω u R ∉ N R := by
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro R
  rw [ae_iff]
  simp only [not_not]
  rw [markArrayLaw_apply_mem μ u R (hN R), h0 R]

/-- The event that the root marks lie in `T` and the subtree samples at the slots of a finite set
lie in given events is measurable. -/
theorem measurableSet_root_mem_forall_shift_mem {T : Set (∀ R, P R)} (hT : MeasurableSet T)
    (F : Finset (V × ℕ)) {B : V × ℕ → Set (Sample P)} (hB : ∀ s, MeasurableSet (B s)) :
    MeasurableSet {ω : Sample P | ω [] ∈ T ∧ ∀ s ∈ F, shift [s] ω ∈ B s} := by
  have hset : {ω : Sample P | ω [] ∈ T ∧ ∀ s ∈ F, shift [s] ω ∈ B s} =
      rootSplit ⁻¹' (T ×ˢ Set.pi (F : Set (V × ℕ)) B) := by
    ext ω
    simp
  rw [hset]
  exact rootSplit.measurable (hT.prod (MeasurableSet.pi F.countable_toSet fun s _ => hB s))

/-- **The root marks and the subtree samples at finitely many slots are independent**: the
probability that the marks at the root lie in `T` and the subtree sample at every slot `s` of the
finite set `F` lies in `B s` is the product of the probabilities. -/
theorem markArrayLaw_root_mem_forall_shift_mem (μ : ∀ R, Measure (P R))
    [∀ R, IsProbabilityMeasure (μ R)] {T : Set (∀ R, P R)} (hT : MeasurableSet T)
    (F : Finset (V × ℕ)) {B : V × ℕ → Set (Sample P)} (hB : ∀ s, MeasurableSet (B s)) :
    markArrayLaw μ {ω | ω [] ∈ T ∧ ∀ s ∈ F, shift [s] ω ∈ B s} =
      Measure.infinitePi μ T * ∏ s ∈ F, markArrayLaw μ (B s) := by
  have hset : {ω : Sample P | ω [] ∈ T ∧ ∀ s ∈ F, shift [s] ω ∈ B s} =
      rootSplit ⁻¹' (T ×ˢ Set.pi (F : Set (V × ℕ)) B) := by
    ext ω
    simp
  rw [hset, (measurePreserving_rootSplit μ).measure_preimage
    (hT.prod (MeasurableSet.pi F.countable_toSet fun s _ => hB s)).nullMeasurableSet,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun s _ => hB s)]

end MarkedGaltonWatson

end
