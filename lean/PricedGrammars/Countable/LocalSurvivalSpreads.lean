/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KilledTree
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.SpinePath

/-!
# A rule met at infinitely many depths brings the rules it leads to

Under the tree law of a proper law `Q`, let the mean matrix lead from a rule `o` into a set `A` of
rules in some number of generations. Then almost surely, from every start, a tree with `o` at
infinitely many depths has rules of `A` at infinitely many depths: `q(R, A) ≤ q(R, {o})`. So at an
irreducible mean matrix the probability `q(R, {o})` that `o` is met at finitely many depths is the
same number at every rule `o`, and one rule survives locally exactly when every rule does. The
skeleton need not be productive.

## Main results

* `CountableSkeleton.localExtinctionProb_le_singleton_of_pow_ne_zero` — the comparison.
* `CountableSkeleton.localExtinctionProb_singleton_eq_of_isIrreducible` — at an irreducible mean
  matrix, one number at every rule.
* `CountableSkeleton.exists_hasLocalSurvival_iff_forall_of_isIrreducible` — at an irreducible mean
  matrix, some rule and every rule.
* `CountableSkeleton.hasLocalSurvival_iff_forall_localExtinctionProb_lt_one` — local survival from
  one start and from every start, at a strictly positive law with an irreducible mean matrix.

## Modeling decisions

* `CountableSkeleton.localExtinctionProb Q A R` is the probability that `A` is met at finitely many
  depths of the tree from `R` (`CountableSkeleton.productionArrayLaw_locallyExtinct`);
  `CountableSkeleton.HasLocalSurvival` is `q(R, {o}) < 1` at some `R`.
* The comparison asks countably many rules, for the events to be measurable; an irreducible mean
  matrix gives them.

## Scope

* Local survival is not read off the local rate here; that criterion asks a productive skeleton
  (`CountableSkeleton.hasLocalSurvival_iff_one_lt_localRate`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A rule met at infinitely many depths brings the rules it leads to**: where the mean matrix
leads from `o` to a rule of `A` in `k` generations, `q(R, A) ≤ q(R, {o})` at every start. -/
theorem localExtinctionProb_le_singleton_of_pow_ne_zero [Countable V] (Q : G.ProperLaw) {o S : V}
    {A : Set V} (hS : S ∈ A) {k : ℕ} (hk : (G.meanMatrix Q.rows ^ k) o S ≠ 0) (R : V) :
    G.localExtinctionProb Q.rows A R ≤ G.localExtinctionProb Q.rows {o} R := by
  have hlt : Q.productionArrayLaw (AvoidsFrom G.mult A 0 o) < 1 := by
    rw [← lintegral_generationVector_mult Q k o S] at hk
    obtain ⟨u, -, hu, hpos⟩ :=
      exists_measure_isNode_pos_of_lintegral_generationVector_ne_zero Q.productionMeasure hk
    exact measure_avoidsFrom_zero_lt_one_of_measure_isNode_pos _ measurableChildren_mult
      (hu ▸ hS) hpos
  rw [← productionArrayLaw_locallyExtinct, ← productionArrayLaw_locallyExtinct]
  refine measure_mono_ae ?_
  filter_upwards [ae_all_iff.2 fun n => ae_mem_locallyExtinct_of_avoid_lt_one Q.productionMeasure
    measurableChildren_mult A n R o hlt] with ω h hω
  obtain ⟨n, hn⟩ := hω
  exact h n hn

/-- **At an irreducible mean matrix `q(R, {o})` is one number at every rule `o`.** -/
theorem localExtinctionProb_singleton_eq_of_isIrreducible (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o o' R : V) :
    G.localExtinctionProb Q.rows {o} R = G.localExtinctionProb Q.rows {o'} R := by
  have : Countable V := G.countable_of_forall_reach (s := o) fun S => by
    obtain ⟨k, hk⟩ := hirr.exists_pow_apply_ne_zero o S
    exact reach_of_meanMatrix_pow_ne_zero Q.rows hk
  obtain ⟨k, hk⟩ := hirr.exists_pow_apply_ne_zero o' o
  obtain ⟨j, hj⟩ := hirr.exists_pow_apply_ne_zero o o'
  exact le_antisymm (localExtinctionProb_le_singleton_of_pow_ne_zero Q (Set.mem_singleton _) hk R)
    (localExtinctionProb_le_singleton_of_pow_ne_zero Q (Set.mem_singleton _) hj R)

/-- **Some rule survives locally exactly when every rule does**, at an irreducible mean matrix; the
skeleton need not be productive. -/
theorem exists_hasLocalSurvival_iff_forall_of_isIrreducible [Nonempty V] (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) :
    (∃ o, G.HasLocalSurvival Q.rows o) ↔ ∀ o, G.HasLocalSurvival Q.rows o :=
  ⟨fun ⟨o, R, hR⟩ o' =>
    ⟨R, (localExtinctionProb_singleton_eq_of_isIrreducible Q hirr o' o R).trans_lt hR⟩,
    fun h => ⟨Classical.arbitrary V, h _⟩⟩

/-- **Local survival does not depend on the start**, at a strictly positive law with an irreducible
mean matrix; the skeleton need not be productive. -/
theorem hasLocalSurvival_iff_forall_localExtinctionProb_lt_one {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.HasLocalSurvival Q.rows o ↔ ∀ R, G.localExtinctionProb Q.rows {o} R < 1 := by
  refine ⟨fun ⟨S, hS⟩ R => lt_of_le_of_ne (localExtinctionProb_le_one Q {o} R) fun h => ?_,
    fun h => ⟨o, h o⟩⟩
  exact hS.ne (eq_one_of_reach_of_generatingMap_eq hQ (fun T => localExtinctionProb_le_one Q {o} T)
    (generatingMap_localExtinctionProb Q {o}) (reach_of_isIrreducible hQ hirr R S) h)

end CountableSkeleton

end PricedGrammars
