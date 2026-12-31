/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process

/-!
# The probability that an address is a node

For the marked branching process of `MarkedGaltonWatson` (independent marks at every address, the
type-`R` mark drawn from `μ R`), an address `u = [(S₁, i₁), …, (S_m, i_m)]` is a node of the tree
from a root of type `R₀` exactly when, at each node along it, the mark has at least `i_j + 1`
children of the next type. These are events at distinct addresses, so the probability that `u` is a
node is the product along `u` of `μ R {x | i < c R x S}`; and the subtree sample at `u`, which has
the law of the sample, is independent of the event that `u` is a node.

## Main definitions

* `MarkedGaltonWatson.pathProb c μ R₀ u` — the product along `u` of the probabilities that each
  mark has the next slot of `u` among its children.

## Main results

* `MarkedGaltonWatson.markArrayLaw_root_mem_shift_mem` — the root mark and the subtree sample at a
  slot are independent, the latter with the law of the sample.
* `MarkedGaltonWatson.markArrayLaw_isNode_shift_mem` — for measurable children counts and a
  measurable set `E` of samples, the probability that `u` is a node and the subtree sample at `u`
  lies in `E` is `pathProb c μ R₀ u` times the probability of `E`.
* `MarkedGaltonWatson.pathProb_append` — `pathProb` multiplies along a concatenation.

## Modeling decisions

* No hypothesis on the type set or the mark spaces beyond measurable children counts; the marks
  are drawn from probability measures.

## Scope

* Only single addresses are treated; the joint probability that several addresses are nodes is
  not stated.

## Tags

branching process, marked tree, Ulam–Harris address, independence
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)]

/-- **The probability that an address is a node**, as a product along the address: at a node of
type `R` followed by the slot `(S, i)`, the probability `μ R {x | i < c R x S}` that the mark has
at least `i + 1` children of type `S`. -/
def pathProb (c : ∀ R, P R → V →₀ ℕ) (μ : ∀ R, Measure (P R)) : V → Address V → ℝ≥0∞
  | _, [] => 1
  | R₀, (S, i) :: u => μ R₀ {x | i < c R₀ x S} * pathProb c μ S u

variable (c : ∀ R, P R → V →₀ ℕ) (μ : ∀ R, Measure (P R))

@[simp] theorem pathProb_nil (R₀ : V) : pathProb c μ R₀ [] = 1 := rfl

theorem pathProb_cons (R₀ S : V) (i : ℕ) (u : Address V) :
    pathProb c μ R₀ ((S, i) :: u) = μ R₀ {x | i < c R₀ x S} * pathProb c μ S u := rfl

/-- `pathProb` multiplies along a concatenation of addresses. -/
theorem pathProb_append (R₀ : V) (u v : Address V) :
    pathProb c μ R₀ (u ++ v) = pathProb c μ R₀ u * pathProb c μ (typeAt R₀ u) v := by
  induction u generalizing R₀ with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    rw [List.cons_append, pathProb_cons, ih, pathProb_cons, typeAt_cons, mul_assoc]

variable [∀ R, IsProbabilityMeasure (μ R)]

/-- **The root mark and a subtree sample are independent**: for measurable `T` and `E`, the
probability that the root mark lies in `T` and the subtree sample at the slot `s` lies in `E` is
`μ R₀ T` times the probability of `E`. -/
theorem markArrayLaw_root_mem_shift_mem (R₀ : V) {T : Set (P R₀)} (hT : MeasurableSet T)
    (s : V × ℕ) {E : Set (Sample P)} (hE : MeasurableSet E) :
    markArrayLaw μ {ω | ω [] R₀ ∈ T ∧ shift [s] ω ∈ E} = μ R₀ T * markArrayLaw μ E := by
  have hset : {ω : Sample P | ω [] R₀ ∈ T ∧ shift [s] ω ∈ E} =
      rootSplit ⁻¹' ({x : ∀ R, P R | x R₀ ∈ T} ×ˢ {η : V × ℕ → Sample P | η s ∈ E}) := rfl
  have hT' : MeasurableSet {x : ∀ R, P R | x R₀ ∈ T} := measurable_pi_apply R₀ hT
  have hE' : MeasurableSet {η : V × ℕ → Sample P | η s ∈ E} := measurable_pi_apply s hE
  rw [hset, (measurePreserving_rootSplit μ).measure_preimage (hT'.prod hE').nullMeasurableSet,
    Measure.prod_prod, ← (measurePreserving_eval_infinitePi μ R₀).measure_preimage
      hT.nullMeasurableSet, ← (measurePreserving_eval_infinitePi
        (fun _ : V × ℕ => markArrayLaw μ) s).measure_preimage hE.nullMeasurableSet]
  rfl

/-- **An address is a node with probability `pathProb`, independently of the subtree below it**:
for measurable children counts and a measurable set `E` of samples,
`P(u is a node, subtree sample at u ∈ E) = pathProb c μ R₀ u · P(E)`. -/
theorem markArrayLaw_isNode_shift_mem (hc : MeasurableChildren c) (R₀ : V) (u : Address V)
    {E : Set (Sample P)} (hE : MeasurableSet E) :
    markArrayLaw μ {ω | IsNode c R₀ ω u ∧ shift u ω ∈ E} =
      pathProb c μ R₀ u * markArrayLaw μ E := by
  induction u generalizing R₀ with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    have hE' : MeasurableSet {η : Sample P | IsNode c S η u ∧ shift u η ∈ E} :=
      (filtration.le _ _ (measurableSet_isNode hc S u)).inter (measurable_shift u hE)
    have hT : MeasurableSet {x : P R₀ | i < c R₀ x S} :=
      hc R₀ S (MeasurableSet.of_discrete (s := {n | i < n}))
    have hset : {ω : Sample P | IsNode c R₀ ω ((S, i) :: u) ∧ shift ((S, i) :: u) ω ∈ E} =
        {ω | ω [] R₀ ∈ {x | i < c R₀ x S} ∧
          shift [(S, i)] ω ∈ {η | IsNode c S η u ∧ shift u η ∈ E}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, isNode_cons, shift_shift, List.singleton_append, and_assoc]
    rw [hset, markArrayLaw_root_mem_shift_mem μ R₀ hT _ hE', ih S, pathProb_cons, mul_assoc]

end MarkedGaltonWatson
