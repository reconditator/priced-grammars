/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Process
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.OneTypeReduction
import PricedGrammars.Countable.LumpedGenerations

/-!
# A law with one law of the number of references: the generation sizes are a single-type process

Let `Q` be a proper law on a countable skeleton whose law of the number of references of the drawn
production is the same at every rule: `Q` is lumpable onto one class
(`CountableSkeleton.IsLumpable Q.rows (fun _ => ())`); a one-rule grammar is the first instance.
Then, under the law of the derivation tree from any rule `R`
(`CountableSkeleton.ProperLaw.productionArrayLaw`, finished or not), the sequence of generation
sizes `k ↦ #(nodes at depth k)` has the law of the generation sizes of the single-type
Galton–Watson process (`GaltonWatson.offspringArrayLaw`) whose offspring law is the law of the
number of references of `Q` at any rule.

## Main results

* `CountableSkeleton.IsLumpable.map_productionArrayLaw_card_generation` — the equality of laws of
  the generation-size sequences, for a law lumpable onto one class, at every start `R` and with
  the offspring law read at any rule `T`.

## Modeling decisions

* The equality is of laws of sequences `ℕ → ℕ` (generation sizes), the strongest form the library's
  class-count identification gives: it is the one-class case of
  `CountableSkeleton.IsLumpable.map_productionArrayLaw_classCount_generationVector`, read through
  `MultitypeGaltonWatson.map_generationVector_unit`.
* The offspring law is an argument `ν` with the hypothesis that it is the image of the row at `T`
  under the number of references, so the single-type statements apply as stated.

## Scope

* Laws lumpable onto one class only; with several classes the class counts are the multitype
  quotient process (the class-count identification) and no single-type statement is made.
* The two offspring arrays are not identified; only the generation-size sequences are.

## Tags

Galton–Watson process, derivation tree, generation sizes, lumpable law, one class
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V} {Q : G.ProperLaw}

/-- The count of the one class of a finitely supported vector is its total:
`(v.mapDomain (fun _ => ())) () = Σ_S v S`. -/
theorem mapDomain_unit_apply (v : V →₀ ℕ) :
    (v.mapDomain fun _ => ()) () = v.sum fun _ b => b := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp

/-- The total of the `k`-th generation is the number of nodes at depth `k`. -/
theorem sum_generationVector (k : ℕ) (R : V) (ω : Sample G.Production) :
    ((generationVector G.mult k R ω).sum fun _ b => b) = (generation G.mult k R ω).card := by
  rw [generationVector, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp [Finsupp.sum_single_index]

/-- **The generation sizes of a one-class law are a single-type Galton–Watson process, in law.**
For a proper law on a countable skeleton lumpable onto one class (the law of the number of
references of the drawn production is the same at every rule), the sequence of the numbers of
nodes at depth `k` of the derivation from `R`, finished or not, has the law of the generation
sizes of the single-type process whose offspring law `ν` is the law of the number of references of
the row at any rule `T`. -/
theorem IsLumpable.map_productionArrayLaw_card_generation [Countable V]
    (h : G.IsLumpable Q.rows (fun _ : V => ())) (R T : V) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : (Q.productionMeasure T).map (fun p => G.refCount p) = ν) :
    Q.productionArrayLaw.map (fun ω k => (generation G.mult k R ω).card) =
      (GaltonWatson.offspringArrayLaw ν).map fun ω k => GaltonWatson.generationSize k ω := by
  have hlump := h.map_productionArrayLaw_classCount_generationVector R
  have hν' : ((Q.lumpedLaw fun _ : V => ()).offspringMeasure ()).map (fun x => x ()) = ν := by
    rw [← h.map_productionMeasure_classCount T, Measure.map_map (measurable_pi_apply ())
      Measurable.of_discrete, ← hν]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [mapDomain_unit_apply]
    rfl
  have hmulti := MultitypeGaltonWatson.map_generationVector_unit
    (Q.lumpedLaw fun _ : V => ()).offspringMeasure ν hν'
  rw [← hmulti]
  have hev : Measurable fun (z : ℕ → Unit → ℕ) (k : ℕ) => z k () :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply ()).comp (measurable_pi_apply k)
  have hF : Measurable fun (ω : Sample G.Production) (k : ℕ) =>
      ⇑((generationVector G.mult k R ω).mapDomain fun _ : V => ()) := by
    refine measurable_pi_iff.2 fun k => measurable_to_countable' fun x => ?_
    exact MarkedGaltonWatson.filtration.le k _ (measurableSet_comp_generation_eq
      measurableChildren_mult k R
      (fun t => ⇑((∑ u ∈ t, Finsupp.single (typeAt R u) 1).mapDomain fun _ : V => ())) x)
  have hM : Measurable fun (ω : ℕ → Unit × ℕ → Unit → ℕ) (k : ℕ) =>
      MultitypeGaltonWatson.generationVector (Pi.single () 1) k ω :=
    measurable_pi_iff.2 fun k => MultitypeGaltonWatson.measurable_generationVector _ k
  have h2 := congrArg (Measure.map fun (z : ℕ → Unit → ℕ) (k : ℕ) => z k ()) hlump
  rw [Measure.map_map hev hF, Measure.map_map hev hM] at h2
  convert h2 using 2
  all_goals first
    | rfl
    | funext ω k
      simp only [Function.comp_apply]
      rw [mapDomain_unit_apply, sum_generationVector]

end CountableSkeleton

end PricedGrammars
