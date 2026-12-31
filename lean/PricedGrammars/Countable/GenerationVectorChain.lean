/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.PopulationCertificate
import PricedGrammars.Countable.ClassCountChain

/-!
# The generations are the chain of the population step, path by path

For a proper law `Q` on a countable skeleton, the generations `Z_0, Z_1, …` of the
derivation from `R` (`MarkedGaltonWatson.generationVector`, under the tree law
`CountableSkeleton.ProperLaw.productionArrayLaw`, finished or not) are the Markov chain of the
population step (`CountableSkeleton.populationStep`) started at the one-node population `𝟙_R`:
the probability of a path of `n + 2` populations is the probability of its first `n + 1` times one
entry of the step. This is the identity class map of the class-count chain of a lumpable law.

## Main results

* `CountableSkeleton.measure_generationVector_eq_succ_populationStep` — any proper law,
  countably many rules: the path probabilities of the generations factor through the
  population step.

## Modeling decisions

* The chain is given by its path probabilities, events of the tree law; the start `Z_0 = 𝟙_R` is
  `MarkedGaltonWatson.generationVector_zero`. No law on sequences of populations is formed.

## Scope

* Countably many rules. The law of the whole sequence as one measure on sequences is not stated.

## Tags

derivation tree, Markov chain, population, generation
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **The generations are the chain of the population step, path by path**: for a proper
law on countably many rules, the probability that the first `n + 2`
generations of the derivation from `R` are `y 0, …, y (n + 1)` is the probability for the first
`n + 1` times the entry of the population step at `(y n, y (n + 1))`. -/
theorem measure_generationVector_eq_succ_populationStep [Countable V] (Q : G.ProperLaw) (R : V)
    (n : ℕ) (y : ℕ → V →₀ ℕ) :
    Q.productionArrayLaw {ω | ∀ k ≤ n + 1, generationVector G.mult k R ω = y k} =
      G.populationStep Q.rows (y n) (y (n + 1)) *
        Q.productionArrayLaw {ω | ∀ k ≤ n, generationVector G.mult k R ω = y k} := by
  have h := (isLumpable_id Q.rows).measure_classCount_eq_succ_classStep (Q := Q) R n y
  simp only [Finsupp.mapDomain_id] at h
  have hrow : (fun a => ⇑(Q.lumpedRow id a)) = fun T => G.countVectorLaw Q.rows T := by
    funext T z
    rw [show Q.lumpedRow id T = Q.lumpedRow id (id T) from rfl,
      ProperLaw.lumpedRow_eq_classCountLaw (isLumpable_id Q.rows), ProperLaw.classCountLaw_id]
  rw [h, populationStep_eq_classStep, hrow]

end CountableSkeleton

end PricedGrammars
