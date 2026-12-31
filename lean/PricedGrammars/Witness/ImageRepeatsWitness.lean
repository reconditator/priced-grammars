/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.Sweep.StageImageRepeats

/-!
# Repeats through a map: the bound on the fibres is needed, and the ceiling is attained

The statement bounded here is the ceiling on image repeats
(`StageClock.one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers`): if at most `K` points of
positive mass under some stage law share an image, a staged run whose repeat fraction is at most `δ`
has an image repeat fraction `1 − E[U^f(M)]/M`, `U^f(M)` the number of distinct images among the
first `M` draws, at most `1 − (1 − δ)/K`.

A map sending every draw to one point has image repeat fraction exactly `1 − 1/M` at every staged
run and every `M ≥ 1`, whatever the run's own repeat fraction. At the run that draws `0, 1, 2, …` in
turn (stage `j` draws `j` surely, one draw per stage) the run has no repeats, so the hypothesis
`rep(M) ≤ δ` holds at `δ = 0`; the bound on the fibres fails for every `K` (the one fibre is all of
`ℕ`); and the conclusion fails for every `1 ≤ K < M`. On the same run the map `x ↦ x / M`, whose
fibres have `M` points, meets the hypotheses at `K = M`, `δ = 0` and attains the ceiling
`1 − (1 − 0)/M` exactly.

## Main definitions

* `ImageRepeatsWitness.diracLaw j` — the law that draws `j` surely.

## Main results

* `ImageRepeatsWitness.one_sub_integral_distinctCountUpto_const_comp` — for every staged run and
  `M ≥ 1`, the constant map has image repeat fraction `1 − 1/M`.
* `ImageRepeatsWitness.repeatFraction_eq_zero` — the witness run has repeat fraction `0` at every
  `M ≥ 1` (the hypothesis `rep(M) ≤ δ` holds at `δ = 0`).
* `ImageRepeatsWitness.not_boundedFibers_const` — the bound on the fibres fails for the constant
  map at every `K`.
* `ImageRepeatsWitness.not_ceiling_const` — the conclusion of the ceiling fails for the constant
  map at `δ = 0` and every `1 ≤ K < M`.
* `ImageRepeatsWitness.encard_preimage_div_le` — every fibre of `x ↦ x / M` has at most `M`
  points, at every `M ≥ 1`.
* `ImageRepeatsWitness.ceiling_attained` — the map `x ↦ x / M` meets the hypotheses at `K = M`,
  `δ = 0`, and its image repeat fraction equals `1 − (1 − 0)/M`.

## Modeling decisions

* The run is `StageClock.sweepMeasure (fun j ↦ j) ImageRepeatsWitness.diracLaw` on `ℕ`: the
  checkpoints `N j = j` give one draw to each stage, and stage `j` draws `j`.
* The image repeat fraction is `1 − E[U^f(M)]/M` under the run's law, as in
  `StageClock.repeatFraction_le_one_sub_integral_distinctCountUpto_comp`; no law on the image is
  formed.

## Scope

A witness for the ceiling on image repeats at bounded fibres: the constant map and the map
`x ↦ x / M` on one run. The general theorem `one_sub_integral_distinctCountUpto_const_comp` holds at
every staged run, and `ImageRepeatsWitness.encard_preimage_div_le` is a fact about the map
`x ↦ x / M`; every other statement is about the named run.

## Tags

witness, repeat fraction, image, fibre, distinct count
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory.Occupancy

namespace PricedGrammars.ImageRepeatsWitness

open StageClock

/-- **The constant map has image repeat fraction `1 − 1/M`** at every staged run and every
`M ≥ 1`. -/
theorem one_sub_integral_distinctCountUpto_const_comp {T Y : Type*} [MeasurableSpace T]
    (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (y : Y) {M : ℕ} (hM : 0 < M) :
    1 - (∫ ω, distinctCountUpto M ((fun _ : T ↦ y) ∘ ω) ∂sweepMeasure N law) / M =
      1 - 1 / M := by
  have h : ∀ ω : ℕ → T, distinctCountUpto M ((fun _ : T ↦ y) ∘ ω) = 1 := fun ω ↦ by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have : Set.range (prefixSample M ((fun _ : T ↦ y) ∘ ω)) = {y} := Set.range_const
    simp [distinctCountUpto, distinctCount, this]
  simp [h]

/-- **The witness stage laws**: stage `j` draws `j` surely. -/
def diracLaw (j : ℕ) : ProbabilityMeasure ℕ :=
  ⟨Measure.dirac j, inferInstance⟩

/-- With one draw per stage, the draw of index `i` belongs to stage `i`. -/
theorem stageOf_id (i : ℕ) : stageOf (fun j ↦ j) i = i := by
  rw [stageOf_eq]
  refine le_antisymm (Nat.sInf_le (by simp)) (le_csInf ⟨i, by simp⟩ fun j hj ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hj
  omega

/-- Almost surely the witness run draws `0, 1, 2, …` in turn. -/
theorem ae_eq_self : ∀ᵐ ω ∂sweepMeasure (fun j ↦ j) diracLaw, ∀ i, ω i = i := by
  filter_upwards [ae_stageLawAt_singleton_ne_zero (fun j ↦ j) diracLaw] with ω hω i
  have h := hω i
  simp only [stageLawAt_eq, stageOf_id, diracLaw, ProbabilityMeasure.coe_mk,
    Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff] at h
  by_contra hne
  exact h (if_neg (Ne.symm hne))

/-- The integral of the distinct count of a map of the first `M` draws, at the witness run, is
its value at the sequence `0, 1, 2, …`. -/
theorem integral_distinctCountUpto_comp_eq {Y : Type*} (g : ℕ → Y) (M : ℕ) :
    ∫ ω, distinctCountUpto M (g ∘ ω) ∂sweepMeasure (fun j ↦ j) diracLaw =
      distinctCountUpto M g := by
  have : (fun ω : ℕ → ℕ ↦ distinctCountUpto M (g ∘ ω)) =ᵐ[sweepMeasure (fun j ↦ j) diracLaw]
      fun _ ↦ distinctCountUpto M g := by
    filter_upwards [ae_eq_self] with ω hω
    have : ω = id := funext hω
    simp [this]
  rw [integral_congr_ae this]
  simp

/-- **The witness run has no repeats**: its repeat fraction is `0` at every `M ≥ 1`. -/
theorem repeatFraction_eq_zero {M : ℕ} (hM : 0 < M) :
    (runDrawFamily (fun j ↦ j) diracLaw M).repeatFraction = 0 := by
  have h := integral_distinctCountUpto_comp_eq id M
  rw [repeatFraction_runDrawFamily]
  simp only [Function.id_comp] at h
  rw [h]
  have hU : distinctCountUpto M (id : ℕ → ℕ) = M := by
    simp only [distinctCountUpto, distinctCount]
    rw [show prefixSample M (id : ℕ → ℕ) = Fin.val from rfl,
      Set.ncard_range_of_injective Fin.val_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hU, div_self hM', sub_self]

/-- **The bound on the fibres fails for the constant map**: at the witness run every point has
positive mass under some stage law, so the one fibre has infinitely many such points. -/
theorem not_boundedFibers_const (K : ℕ) :
    ¬ ∀ y : Unit, ((fun _ : ℕ ↦ y) ⁻¹' {y} ∩
      {x | ∃ j, (diracLaw j : Measure ℕ) {x} ≠ 0}).encard ≤ K := by
  intro h
  have hset : ((fun _ : ℕ ↦ ()) ⁻¹' {()} ∩
      {x | ∃ j, (diracLaw j : Measure ℕ) {x} ≠ 0}) = Set.univ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true, true_and]
    exact ⟨x, by simp [diracLaw]⟩
  have := h ()
  rw [hset, Set.infinite_univ.encard_eq] at this
  exact ENat.natCast_ne_top K (top_le_iff.1 this)

/-- **The conclusion of the ceiling fails for the constant map**: at the witness run, with
`δ = 0`, the image repeat fraction `1 − 1/M` exceeds `1 − (1 − δ)/K` for every `1 ≤ K < M`. -/
theorem not_ceiling_const {K M : ℕ} (hK : 0 < K) (hKM : K < M) :
    ¬ (1 - (∫ ω, distinctCountUpto M ((fun _ : ℕ ↦ ()) ∘ ω)
        ∂sweepMeasure (fun j ↦ j) diracLaw) / M ≤ 1 - (1 - 0) / K) := by
  rw [one_sub_integral_distinctCountUpto_const_comp _ _ _ (hK.trans hKM)]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hKM' : (K : ℝ) < M := by exact_mod_cast hKM
  have : 1 / (M : ℝ) < 1 / K := one_div_lt_one_div_of_lt hK' hKM'
  intro h
  linarith

/-- **The fibres of `x ↦ x / M` have at most `M` points**: the fibre over `y` lies in the interval
`[y * M, y * M + M)`. Here `M ≥ 1`. -/
theorem encard_preimage_div_le {M : ℕ} (hM : 0 < M) (y : ℕ) :
    ((fun x : ℕ ↦ x / M) ⁻¹' {y}).encard ≤ M := by
  have hsub : (fun x : ℕ ↦ x / M) ⁻¹' {y} ⊆ (Finset.Ico (y * M) (y * M + M) : Set ℕ) := by
    intro x hx
    have hx' : x / M = y := hx
    simp only [Finset.coe_Ico, Set.mem_Ico]
    subst hx'
    constructor
    · exact Nat.div_mul_le_self x M
    · have := Nat.lt_div_mul_add (a := x) hM
      linarith
  calc _ ≤ ((Finset.Ico (y * M) (y * M + M) : Set ℕ)).encard := Set.encard_le_encard hsub
    _ = M := by rw [Set.encard_coe_eq_coe_finsetCard]; simp

/-- **The ceiling is attained**: at the witness run the map `x ↦ x / M` has at most `M` points in
every fibre and the run has repeat fraction `0`, and its image repeat fraction equals
`1 − (1 − 0)/M`. Here `M ≥ 1`. -/
theorem ceiling_attained {M : ℕ} (hM : 0 < M) :
    (∀ y, ((fun x : ℕ ↦ x / M) ⁻¹' {y} ∩
      {x | ∃ j, (diracLaw j : Measure ℕ) {x} ≠ 0}).encard ≤ M) ∧
    (runDrawFamily (fun j ↦ j) diracLaw M).repeatFraction ≤ 0 ∧
    1 - (∫ ω, distinctCountUpto M ((fun x : ℕ ↦ x / M) ∘ ω)
        ∂sweepMeasure (fun j ↦ j) diracLaw) / M = 1 - (1 - 0) / M := by
  refine ⟨fun y ↦ ?_, (repeatFraction_eq_zero hM).le, ?_⟩
  · exact (Set.encard_le_encard Set.inter_subset_left).trans (encard_preimage_div_le hM y)
  · rw [integral_distinctCountUpto_comp_eq]
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have hr : Set.range (prefixSample M (fun x : ℕ ↦ x / M)) = {0} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff, prefixSample]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Nat.div_eq_of_lt i.2,
        fun hz ↦ ⟨⟨0, hM⟩, by simp [hz]⟩⟩
    simp [distinctCountUpto, distinctCount, hr]

end PricedGrammars.ImageRepeatsWitness
