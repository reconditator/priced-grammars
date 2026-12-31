/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ClassCountStep
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.LumpedQuotient
public import PricedGrammars.Countable.PopulationCertificate

/-!
# The class counts of a lumpable law form a Markov chain; so do the populations

For a proper law `Q` on a countable skeleton and a class map `π : V → W` (countably many classes)
along which `Q` is lumpable, the class-count vectors `Z_n` (the `n`-th generation,
read through `Finsupp.mapDomain π`) of the derivation from `R`
(`CountableSkeleton.ProperLaw.productionArrayLaw`, finished or not) form the Markov chain on
`W →₀ ℕ` whose one-step kernel is the class step of the lumped rows
(`MarkedGaltonWatson.classStep`, with `CountableSkeleton.ProperLaw.lumpedRow`): the law of `Z_n` is
the `n`-step row of that kernel from the one-node vector of the class of `R`. At the identity map
the class step is the population step (`CountableSkeleton.populationStep`, defined as that class
step), so the law of the `n`-th generation is the `n`-step row of the population
step.

## Main results

* `CountableSkeleton.IsLumpable.measure_classCount_eq_succ_classStep` — for a lumpable law, the
  path probabilities of the class counts factor through the class step.
* `CountableSkeleton.IsLumpable.productionArrayLaw_classCount_eq_pow` — for a lumpable law, the
  law of the class counts at depth `n` is the `n`-step row of the class step.
* `CountableSkeleton.productionArrayLaw_generationVector_eq_pow_populationStep` — the law of the
  `n`-th generation from `R` is the `n`-step row of the population step from the
  one-node population at `R`; any proper law, countably many rules.

## Modeling decisions

* The class step is read at the lumped rows `Q.lumpedRow π a` (the class-count law at a chosen rule
  of `a`); lumpability makes it the class-count law at every rule of the class.
* The equalities are of probabilities of events of the tree law and entries of kernels on
  finitely supported counts; no σ-algebra on `W →₀ ℕ` is used.

## Scope

* Countably many rules and classes. The law of the whole sequence of class counts is given by its
  path probabilities (`IsLumpable.measure_classCount_eq_succ_classStep`), not as an image measure.

## Tags

derivation tree, Markov chain, population, class counts, lumpable law
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

variable {W : Type*} {Q : G.ProperLaw} {π : V → W}

/-- For a lumpable law, the event that the references of the drawn production at `T` have class
counts `z` has the probability of the lumped row of the class of `T` at `z`. -/
theorem IsLumpable.productionMeasure_classCount_eq (h : G.IsLumpable Q.rows π) (T : V)
    (z : W →₀ ℕ) :
    Q.productionMeasure T {p | (G.mult T p).mapDomain π = z} = Q.lumpedRow π (π T) z := by
  classical
  rw [ProperLaw.lumpedRow_eq_classCountLaw h, ProperLaw.classCountLaw_apply,
    ProperLaw.productionMeasure, PMF.toMeasure_apply]
  · exact tsum_congr fun p => by simp [Set.indicator, ProperLaw.rows_apply]
  · exact MeasurableSet.of_discrete

/-- **The class counts of a lumpable law are a Markov chain, path by path**: the probability
that the class-count vectors of the first `n + 2` generations of the derivation from `R` are
`y 0, …, y (n + 1)` is the probability for the first `n + 1` times the entry of the class step of
the lumped rows at `(y n, y (n + 1))`. -/
theorem IsLumpable.measure_classCount_eq_succ_classStep [Countable V] [Countable W]
    (h : G.IsLumpable Q.rows π) (R : V) (n : ℕ) (y : ℕ → W →₀ ℕ) :
    Q.productionArrayLaw {ω | ∀ k ≤ n + 1, (generationVector G.mult k R ω).mapDomain π = y k} =
      classStep (fun a => Q.lumpedRow π a) (y n) (y (n + 1)) *
        Q.productionArrayLaw {ω | ∀ k ≤ n, (generationVector G.mult k R ω).mapDomain π = y k} :=
  measure_forall_classCount_eq_succ_classStep Q.productionMeasure π measurableChildren_mult
    (fun _ _ => MeasurableSet.of_discrete) h.productionMeasure_classCount_eq R n y

/-- **The law of the class counts at depth `n` is the `n`-step row of the class step**: for a
law lumpable along `π`, the class-count vector of the `n`-th generation of the derivation
from `R` is `y` with probability `(classStep ν ^ n) (single (π R) 1) y`, `ν` the lumped rows. -/
theorem IsLumpable.productionArrayLaw_classCount_eq_pow [Countable V] [Countable W]
    (h : G.IsLumpable Q.rows π) (R : V) (n : ℕ) (y : W →₀ ℕ) :
    Q.productionArrayLaw {ω | (generationVector G.mult n R ω).mapDomain π = y} =
      (classStep (fun a => Q.lumpedRow π a) ^ n) (Finsupp.single (π R) 1) y :=
  measure_classCount_eq_pow_classStep Q.productionMeasure π measurableChildren_mult
    (fun _ _ => MeasurableSet.of_discrete) h.productionMeasure_classCount_eq R n y

/-- Every law is lumpable along the identity. -/
theorem isLumpable_id (Q : ∀ R, G.Production R → ℝ≥0∞) : G.IsLumpable Q id :=
  fun R R' hR _ => by rw [show R = R' from hR]

/-- **The `n`-step row of the population step is the law of the `n`-th generation**: for a proper
law on countably many rules, the `n`-th generation of the derivation from `R` is `y`
with probability `(populationStep Q ^ n) (single R 1) y`, the `n`-step row of the population step
from the one-node population at `R`. -/
theorem productionArrayLaw_generationVector_eq_pow_populationStep [Countable V] (Q : G.ProperLaw)
    (R : V) (n : ℕ) (y : V →₀ ℕ) :
    Q.productionArrayLaw {ω | generationVector G.mult n R ω = y} =
      (G.populationStep Q.rows ^ n) (Finsupp.single R 1) y := by
  have h := (isLumpable_id Q.rows).productionArrayLaw_classCount_eq_pow (Q := Q) R n y
  simp only [Finsupp.mapDomain_id, id] at h
  have hrow : (fun a => ⇑(Q.lumpedRow id a)) = fun T => G.countVectorLaw Q.rows T := by
    funext T z
    rw [show Q.lumpedRow id T = Q.lumpedRow id (id T) from rfl,
      ProperLaw.lumpedRow_eq_classCountLaw (isLumpable_id Q.rows), ProperLaw.classCountLaw_id]
  rw [h, populationStep_eq_classStep, hrow]

end CountableSkeleton

end PricedGrammars
