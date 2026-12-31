/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.Countable.BranchingProcess
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.LumpedQuotient
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ClassCounts

/-!
# Lumpable laws: the class counts of the generations are the quotient process

For a proper law `Q` on a countable skeleton, lumpable over a partition `π` of the rules into
finitely many classes (the law of the class counts of the references of the drawn production depends
on the rule only through its class), read on the law of the derivation tree
(`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`): the sequence of class-count
vectors of the generations of the derivation from `R`, finished or not, has the law of the
sequence of generations of the finite-type process of the quotient law
(`PricedGrammars.CountableSkeleton.ProperLaw.lumpedLaw`) started from one individual of the class
of `R`. So the quotient readings stated through class counts, totals and a class-constant vector
transfer to `Q` as statements about laws of class-count sequences.

## Main results

* `PricedGrammars.CountableSkeleton.IsLumpable.map_productionMeasure_classCount` — the class-count
  vector of the references of the production drawn at `T` has the quotient's offspring law at the
  class of `T`.
* `PricedGrammars.CountableSkeleton.IsLumpable.map_productionArrayLaw_classCount_generationVector`
  — the class counts of the generations are the quotient process, in law, as sequences.

## Modeling decisions

* The quotient process is the finite-type Galton–Watson process
  (`MultitypeGaltonWatson.offspringArrayLaw`) with the quotient law's offspring laws, the object
  the quotient readings are stated on; the identification is an equality of image measures on
  sequences of class-count vectors, read from the law, never formed by editing a row.
* Countably many rules (`[Countable V]`) is assumed, as for the law of the derivation tree.

## Scope

* No productivity, finitely many productions at every rule, positivity or irreducibility is used;
  finitely many classes is.
* The transfer of each quotient reading (the martingale limit, the conditioned limit laws) to
  `Q` through this identity is not restated here.

## Tags

lumpable law, quotient, class counts, multitype Galton–Watson process, derivation tree
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V} {W : Type*} {Q : G.ProperLaw} {π : V → W}

/-- **The class counts of the references of the drawn production have the quotient's offspring
law**: for a law lumpable over `π`, the class-count vector of the references of the production drawn
at `T` has the offspring law of the quotient law at the class of `T`. -/
theorem IsLumpable.map_productionMeasure_classCount [Finite W] (h : G.IsLumpable Q.rows π)
    (T : V) :
    (Q.productionMeasure T).map (fun p => ⇑((G.mult T p).mapDomain π)) =
      (Q.lumpedLaw π).offspringMeasure (π T) := by
  classical
  have := Fintype.ofFinite W
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
    ← lintegral_indicator_one (MeasurableSet.of_discrete),
    ← lintegral_indicator_one (measurableSet_singleton x),
    ProperLaw.lintegral_productionMeasure, ProperLaw.lintegral_offspringMeasure,
    funext (ProperLaw.lumpedSkeleton_mult Q π (π T)),
    ProperLaw.tsum_lumpedLaw_mul (g := fun c => ({x} : Set (W → ℕ)).indicator 1 ⇑c),
    ProperLaw.lumpedRow_eq_classCountLaw h T]
  simp only [ProperLaw.classCountLaw_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  simp only [ite_mul, zero_mul]
  rw [tsum_eq_single ((G.mult T p).mapDomain π) fun c hc => if_neg (Ne.symm hc), if_pos rfl]
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]

/-- **A lumpable law's class counts are the quotient process, in law**: for a law lumpable over a
partition `π` of the rules into finitely many classes, the sequence of class-count vectors of
the generations of the derivation from `R`, finished or not, has the law of the sequence of
generations of the finite-type process of the quotient law, started from one individual
of the class of `R`. -/
theorem IsLumpable.map_productionArrayLaw_classCount_generationVector [Countable V] [Fintype W]
    [DecidableEq W] (h : G.IsLumpable Q.rows π) (R : V) :
    Q.productionArrayLaw.map (fun ω k => ⇑((generationVector G.mult k R ω).mapDomain π)) =
      (MultitypeGaltonWatson.offspringArrayLaw (Q.lumpedLaw π).offspringMeasure).map
        (fun ω k => MultitypeGaltonWatson.generationVector (Pi.single (π R) 1) k ω) :=
  map_classCount_generationVector_eq Q.productionMeasure π measurableChildren_mult
    (fun _ => Measurable.of_discrete) h.map_productionMeasure_classCount R

end CountableSkeleton

end PricedGrammars
