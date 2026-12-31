/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits

/-!
# Sequences of random variables with a random limit

A sequence of real random variables may converge to a random limit almost surely and in mean square.
This module gives the statement one name, together with the mean of the limit and the event on which
the limit is not zero, and moves it between two probability spaces joined by a measurable map.

## Main definitions

* `HasRandomLimit` — `a m` converges almost surely and in mean square to an integrable limit
  `L ≥ 0` of mean `κ`, and almost surely `L ≠ 0` exactly on the event `E`.

## Main results

* `comp` — from the image space back to the space of the map.
* `of_map` — from the space of the map to the image space.
* `measureReal_pos`, `ae_tendsto_zero` — a positive mean gives the event `E` a positive probability;
  an empty event makes the limit zero almost surely.

## Modeling decisions

* The limit is existentially quantified; two limits of one sequence agree almost surely.

## Scope

* Real random variables on probability spaces, nonnegative limits.

## Tags

almost sure convergence, mean square convergence, image measure
-/

@[expose] public section

open Filter
open scoped Topology MeasureTheory

namespace MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **The random variables `a m` have a random limit of mean `κ`, not zero exactly on the event
`E`**: there is an integrable `L`, of mean `κ`, such that almost surely `L ≥ 0` and `a m → L`; the
mean of `(a m - L) ^ 2` is finite and tends to zero; and almost surely `L ≠ 0` exactly on `E`. -/
def HasRandomLimit (P : Measure Ω) (a : ℕ → Ω → ℝ) (κ : ℝ) (E : Set Ω) : Prop :=
  ∃ L : Ω → ℝ, (∀ᵐ ω ∂P, 0 ≤ L ω ∧ Tendsto (fun m => a m ω) atTop (𝓝 (L ω))) ∧
    (∀ m, Integrable (fun ω => (a m ω - L ω) ^ 2) P) ∧
    Tendsto (fun m => ∫ ω, (a m ω - L ω) ^ 2 ∂P) atTop (𝓝 0) ∧
    Integrable L P ∧ ∫ ω, L ω ∂P = κ ∧ {ω | L ω ≠ 0} =ᵐ[P] E

/-- A random limit read through a measurable map: the sequence `a' m ∘ Φ` has the random limit that
`a' m` has under the image law. Here the event `E` on which the first limit is not zero is almost
surely the preimage of the event `E'` on which the second is not zero. -/
theorem HasRandomLimit.comp {P : Measure Ω} {P' : Measure Ω'} {Φ : Ω → Ω'} (hΦ : Measurable Φ)
    (hmap : P.map Φ = P') {a : ℕ → Ω → ℝ} {a' : ℕ → Ω' → ℝ} {κ : ℝ} {E : Set Ω} {E' : Set Ω'}
    (ha : ∀ᵐ ω ∂P, ∀ m, a' m (Φ ω) = a m ω) (hE : ∀ᵐ ω ∂P, (Φ ω ∈ E' ↔ ω ∈ E))
    (h : HasRandomLimit P' a' κ E') : HasRandomLimit P a κ E := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6⟩ := h
  have hsq : ∀ m, (fun ω => (a' m (Φ ω) - L (Φ ω)) ^ 2) =ᵐ[P] fun ω => (a m ω - L (Φ ω)) ^ 2 :=
    fun m => ha.mono fun ω hω => by simp only [hω m]
  refine ⟨fun ω => L (Φ ω), ?_, fun m => (integrable_comp_of_map_eq hΦ hmap (h2 m)).congr (hsq m),
    ?_,
    integrable_comp_of_map_eq hΦ hmap h4, (integral_comp_of_map_eq hΦ hmap h4).trans h5, ?_⟩
  · filter_upwards [ae_comp_of_map_eq hΦ hmap h1, ha] with ω hω ha'
    exact ⟨hω.1, hω.2.congr ha'⟩
  · exact h3.congr fun m => by
      rw [← integral_comp_of_map_eq hΦ hmap (h2 m)]; exact integral_congr_ae (hsq m)
  · refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_comp_of_map_eq hΦ hmap (Filter.eventuallyEq_set.1 h6), hE] with ω hω hω'
    exact hω.trans hω'

/-- A random limit pushed forward by a measurable map: when `a' m ∘ Φ` has a random limit, so has
`a' m` under the image law. Here the event `E` on which the first limit is not zero is almost surely
the preimage of the event `E'` on which the second is not zero. -/
theorem HasRandomLimit.of_map {P : Measure Ω} {P' : Measure Ω'} {Φ : Ω → Ω'} (hΦ : Measurable Φ)
    (hmap : P.map Φ = P') {a : ℕ → Ω → ℝ} {a' : ℕ → Ω' → ℝ} {κ : ℝ} {E : Set Ω} {E' : Set Ω'}
    (hm : ∀ m, Measurable (a' m)) (hE' : MeasurableSet E')
    (ha : ∀ᵐ ω ∂P, ∀ m, a' m (Φ ω) = a m ω) (hE : ∀ᵐ ω ∂P, (Φ ω ∈ E' ↔ ω ∈ E))
    (h : HasRandomLimit P a κ E) : HasRandomLimit P' a' κ E' := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨L', hL'⟩ : ∃ L' : Ω' → ℝ, L' = fun ω => limsup (fun m => a' m ω) atTop := ⟨_, rfl⟩
  have hL'm : Measurable L' := hL' ▸ Measurable.limsup hm
  have hLe : (fun ω => L' (Φ ω)) =ᵐ[P] L := by
    filter_upwards [h1, ha] with ω hω hω'
    rw [hL']
    exact (hω.2.congr fun m => (hω' m).symm).limsup_eq
  have hsq : ∀ m, (fun ω => (a m ω - L ω) ^ 2) =ᵐ[P]
      fun ω => (a' m (Φ ω) - L' (Φ ω)) ^ 2 := fun m => by
    filter_upwards [hLe, ha] with ω hω hω'
    rw [hω, hω' m]
  have hsqm : ∀ m, Measurable fun ω => (a' m ω - L' ω) ^ 2 := fun m =>
    ((hm m).sub hL'm).pow_const 2
  subst hmap
  refine ⟨L', ?_, fun m => ?_, h3.congr fun m => ?_, ?_, ?_, ?_⟩
  · refine (ae_map_iff hΦ.aemeasurable
      ((measurableSet_le measurable_const hL'm).inter (measurableSet_tendsto_fun hm hL'm))).2 ?_
    filter_upwards [h1, ha, hLe] with ω hω hω' hω''
    change 0 ≤ L' (Φ ω) ∧ Tendsto (fun m => a' m (Φ ω)) atTop (𝓝 (L' (Φ ω)))
    rw [hω'']
    exact ⟨hω.1, hω.2.congr fun m => (hω' m).symm⟩
  · exact (integrable_map_measure (hsqm m).aestronglyMeasurable hΦ.aemeasurable).2
      ((h2 m).congr (hsq m))
  · rw [integral_map hΦ.aemeasurable (hsqm m).aestronglyMeasurable]
    exact integral_congr_ae (hsq m)
  · exact (integrable_map_measure hL'm.aestronglyMeasurable hΦ.aemeasurable).2 (h4.congr hLe.symm)
  · rw [integral_map hΦ.aemeasurable hL'm.aestronglyMeasurable, ← h5]
    exact integral_congr_ae hLe
  · refine Filter.eventuallyEq_set.2 ?_
    have hms : MeasurableSet {ω | L' ω ≠ 0 ↔ ω ∈ E'} := by
      have hA : MeasurableSet {ω | L' ω ≠ 0} := (hL'm (measurableSet_singleton 0)).compl
      have e : {ω | L' ω ≠ 0 ↔ ω ∈ E'} =
          ({ω | L' ω ≠ 0} ∩ E') ∪ ({ω | L' ω ≠ 0}ᶜ ∩ E'ᶜ) := Set.ext fun ω =>
        iff_iff_and_or_not_and_not
      rw [e]
      exact (hA.inter hE').union (hA.compl.inter hE'.compl)
    refine (ae_map_iff hΦ.aemeasurable hms).2 ?_
    filter_upwards [Filter.eventuallyEq_set.1 h6, hLe, hE] with ω hω hω' hω''
    exact ((not_congr (by rw [hω'])).trans hω).trans hω''.symm

/-- If a random limit under a probability measure has a positive mean, the event on which it is not
zero has a positive probability. -/
theorem HasRandomLimit.measureReal_pos {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → Ω → ℝ}
    {κ : ℝ} {E : Set Ω} (h : HasRandomLimit P a κ E) (hκ : 0 < κ) : 0 < P.real E := by
  obtain ⟨L, -, -, -, -, h5, h6⟩ := h
  rw [← measureReal_congr h6]
  refine measureReal_nonneg.lt_of_ne fun h0 => hκ.ne' ?_
  have h0' : P {ω | L ω ≠ 0} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm
  rw [← h5]
  exact integral_eq_zero_of_ae (ae_iff.2 h0')

/-- When a sequence has a random limit and the event on which that limit is not zero is empty, the
sequence tends to zero almost surely. -/
theorem HasRandomLimit.ae_tendsto_zero {P : Measure Ω} {a : ℕ → Ω → ℝ} {κ : ℝ}
    (h : HasRandomLimit P a κ ∅) : ∀ᵐ ω ∂P, Tendsto (fun m => a m ω) atTop (𝓝 0) := by
  obtain ⟨L, h1, -, -, -, -, h6⟩ := h
  filter_upwards [h1, Filter.eventuallyEq_set.1 h6] with ω hω hω'
  have h0 : L ω = 0 := by_contra fun hne => (hω'.1 hne).elim
  exact h0 ▸ hω.2

end MeasureTheory
