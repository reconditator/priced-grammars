/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.Classical.Probability.GaltonWatson.Process

/-!
# A multitype Galton–Watson process with one type is the single-type process

With one type, the multitype Galton–Watson process of
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/Process.lean`, started from one
individual, has the generation sizes of the single-type process of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean` whose offspring law is the law of
the one coordinate of the offspring vector: the two sequences of generation sizes have the same
law.

## Main results

* `MultitypeGaltonWatson.generationVector_single_unit` — on the sample space, generation `k` of
  the one-type process is the single-type generation size of the reindexed offspring array.
* `MultitypeGaltonWatson.map_offspringArrayLaw_unit` — the reindexed offspring array of the
  one-type process has the law of the single-type offspring array.
* `MultitypeGaltonWatson.map_generationVector_unit` — **the reduction**: for offspring laws `μ`
  on the one type `Unit`, the sequence `k ↦ Z_k` of generation sizes started from one individual
  has the law of the single-type sequence `k ↦ GaltonWatson.generationSize k` under the offspring
  law `ν = (μ ()).map (· ())`.

## Modeling decisions

* The one type is `Unit`; the reindexing sends the entry `ω n ((), i)` of the multitype array to
  the entry `ω n i` of the single-type array, reading its one coordinate.
* The offspring law `ν` is an argument with the hypothesis `(μ ()).map (· ()) = ν`, so that the
  single-type statements, which take `[IsProbabilityMeasure ν]`, apply as stated.

## Scope

* One type only, and the start from one individual; the identity is an equality of laws of the
  generation-size sequences, not of the offspring arrays' filtrations.

## Tags

Galton–Watson process, multitype, single type, generation sizes, law
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MultitypeGaltonWatson

/-- The **reindexed offspring array**: the entry `ω n ((), i)` of a one-type array, read at its
one coordinate, as the entry `(n, i)` of a single-type array. -/
def unitArray (ω : ℕ → Unit × ℕ → Unit → ℕ) : ℕ → ℕ → ℕ := fun n i => ω n ((), i) ()

theorem measurable_unitArray : Measurable unitArray := by
  unfold unitArray
  fun_prop

/-- **Generation sizes agree on the sample space**: generation `k` of the one-type process from
one individual is the single-type generation size of the reindexed array. -/
theorem generationVector_single_unit (k : ℕ) (ω : ℕ → Unit × ℕ → Unit → ℕ) :
    generationVector (Pi.single () 1) k ω () = GaltonWatson.generationSize k (unitArray ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [generationVector_succ, GaltonWatson.generationSize_succ, Fintype.sum_unique, ← ih]
    rfl

/-- **The reindexed array has the single-type law**: under the one-type offspring array law with
offspring laws `μ`, the reindexed array has the law of the single-type offspring array with
offspring law `ν = (μ ()).map (· ())`. -/
theorem map_offspringArrayLaw_unit (μ : Unit → Measure (Unit → ℕ))
    [∀ R, IsProbabilityMeasure (μ R)] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : (μ ()).map (fun x => x ()) = ν) :
    (offspringArrayLaw μ).map unitArray = GaltonWatson.offspringArrayLaw ν := by
  -- the inner reindexing: read the one coordinate, then precompose with `i ↦ ((), i)`
  set e : ℕ ≃ Unit × ℕ := (Equiv.punitProd ℕ).symm
  have hcoord : (Measure.infinitePi fun j : Unit × ℕ => μ j.1).map (fun f j => f j ()) =
      Measure.infinitePi fun _ : Unit × ℕ => ν := by
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_pi_apply ())]
    simp only [hν]
  have hre : (Measure.infinitePi fun _ : Unit × ℕ => ν).map (fun g (i : ℕ) => g (e i)) =
      Measure.infinitePi fun _ : ℕ => ν := by
    have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : Unit × ℕ => ℕ)
      (fun _ : Unit × ℕ => ν) e
    rw [← h, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    have hid : (fun g (i : ℕ) => g (e i)) ∘ (MeasurableEquiv.piCongrLeft (fun _ => ℕ) e) =
        id := by
      funext g i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [hid, Measure.map_id]
  have hinner : (Measure.infinitePi fun j : Unit × ℕ => μ j.1).map
      (fun f (i : ℕ) => f ((), i) ()) = Measure.infinitePi fun _ : ℕ => ν := by
    rw [← hre, ← hcoord, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  unfold offspringArrayLaw GaltonWatson.offspringArrayLaw
  calc _ = Measure.infinitePi (fun _ : ℕ => (Measure.infinitePi fun j : Unit × ℕ => μ j.1).map
        (fun f (i : ℕ) => f ((), i) ())) :=
        Measure.infinitePi_map_pi _ (f := fun _ (f : Unit × ℕ → Unit → ℕ) (i : ℕ) => f ((), i) ())
          (fun _ => by fun_prop)
    _ = _ := by simp only [hinner]

/-- **A one-type process is the single-type process, in law**: for offspring laws `μ` on the one
type `Unit`, the sequence of generation sizes from one individual has the law of the sequence of
generation sizes of the single-type process with offspring law `ν = (μ ()).map (· ())`. -/
theorem map_generationVector_unit (μ : Unit → Measure (Unit → ℕ))
    [∀ R, IsProbabilityMeasure (μ R)] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : (μ ()).map (fun x => x ()) = ν) :
    (offspringArrayLaw μ).map (fun ω k => generationVector (Pi.single () 1) k ω ()) =
      (GaltonWatson.offspringArrayLaw ν).map fun ω k => GaltonWatson.generationSize k ω := by
  rw [← map_offspringArrayLaw_unit μ ν hν, Measure.map_map (by
      exact measurable_pi_iff.2 fun k => GaltonWatson.measurable_generationSize k)
    measurable_unitArray]
  congr 1
  funext ω k
  exact generationVector_single_unit k ω

end MultitypeGaltonWatson
