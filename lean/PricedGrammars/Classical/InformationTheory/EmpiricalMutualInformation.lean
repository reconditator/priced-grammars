/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The mutual information of an empirical law is biased upward

The mutual information of two variables is the Kullback–Leibler divergence of their joint law from
the product of their laws; it is zero exactly when they are independent. Its plug-in value on a
sample is the same divergence read at the empirical law of the sample, and is never negative. For
two independent variables and a sample of `n ≥ 2` independent draws, the expected plug-in value is
positive exactly when neither variable is almost surely constant: the plug-in value overshoots, on
average, a true value of zero.

The variables may be read on an event `E`, with the sample points outside `E` dropped: the plug-in
value is then that of the empirical law conditioned on `E`, and the true law is conditioned on `E`.

## Main definitions

* `InformationTheory.empiricalMeasure` — the law that gives each point of a finite sample the same
  mass.

## Main results

* `InformationTheory.klDiv_map_prodMk_eq_zero_iff_indepFun` — under a probability measure the mutual
  information of two measurable variables is zero iff they are independent.
* `InformationTheory.lintegral_klDiv_empiricalMeasure_cond_pos_iff` — for a finite measure `ν`, an
  event `E` with `ν E ≠ 0`, two measurable variables with values in countably separated spaces,
  independent given `E`, and `n ≥ 2` points drawn independently with `ν`, the expected plug-in
  mutual information given `E` is positive iff neither variable is almost surely constant given `E`.
* `InformationTheory.lintegral_klDiv_empiricalMeasure_pos_iff` — the same with no event, for a
  probability measure.
* `InformationTheory.klDiv_empiricalMeasure_cond_eq_zero_of_le_one` — a sample of at most one point
  has plug-in value zero, so `n ≥ 2` is needed.

## Modeling decisions

* **Values.** The two variables take values in any countably separated measurable spaces: finite
  sets with every subset measurable, countable ones, and the real line among them.
* **The sample** is `ω : Fin n → Ω` under the product measure `Measure.pi fun _ => ν`; the plug-in
  value is a function of `ω`, and its expectation is a lower integral in `[0, ∞]`. The spaces are
  general, so the plug-in value is not claimed to be measurable in the sample; the lower bound used
  is a constant on a measurable event.
* **Conditioning** is `ProbabilityTheory.cond`. JUNK VALUE: a sample with no point in `E` has
  empirical law zero given `E`, and plug-in value zero.
* **Mutual information** is written out as `klDiv` of the joint law from the product of the laws.

## Scope

Positivity only: no size of the expected plug-in value, no rate in `n` and no correction is proved
here. The draws are independent, and the variables are independent under the true law.

## Tags

mutual information, plug-in estimate, empirical law, bias, independence
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **The empirical law** of a finite sample: every sample point carries the mass `1/n`. JUNK VALUE:
the zero measure on the empty sample. -/
noncomputable def empiricalMeasure {n : ℕ} (ω : Fin n → Ω) : Measure Ω :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (ω i)

/-- The empirical law of a nonempty sample is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {n : ℕ} (hn : n ≠ 0) (ω : Fin n → Ω) :
    IsProbabilityMeasure (empiricalMeasure ω) := by
  refine ⟨?_⟩
  rw [empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)

/-- The empirical law of any sample is a finite measure. -/
instance isFiniteMeasure_empiricalMeasure {n : ℕ} (ω : Fin n → Ω) :
    IsFiniteMeasure (empiricalMeasure ω) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : empiricalMeasure ω = 0 := by simp [empiricalMeasure]
    rw [this]
    infer_instance
  · have := isProbabilityMeasure_empiricalMeasure hn ω
    infer_instance

/-- The empirical law of the images is the image of the empirical law. -/
theorem map_empiricalMeasure {n : ℕ} (ω : Fin n → Ω) {f : Ω → α} (hf : Measurable f) :
    (empiricalMeasure ω).map f = empiricalMeasure fun i => f (ω i) := by
  rw [empiricalMeasure, empiricalMeasure, Measure.map_smul, Measure.map_finset_sum' hf.aemeasurable]
  simp only [Measure.map_dirac' hf]

/-- A measurable property of every sample point holds almost surely under the empirical law. -/
theorem ae_empiricalMeasure {n : ℕ} (ω : Fin n → Ω) {p : Ω → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ i, p (ω i)) : ∀ᵐ x ∂empiricalMeasure ω, p x := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← ae_iff, ae_dirac_iff hp]
  exact h i

/-- An empirical law whose points all lie in `E` is its own conditioned law. -/
theorem cond_empiricalMeasure_of_forall_mem {n : ℕ} (hn : n ≠ 0) (ω : Fin n → Ω) {E : Set Ω}
    (hE : MeasurableSet E) (h : ∀ i, ω i ∈ E) : (empiricalMeasure ω)[|E] = empiricalMeasure ω := by
  have := isProbabilityMeasure_empiricalMeasure hn ω
  have hae : ∀ᵐ x ∂empiricalMeasure ω, x ∈ E := ae_empiricalMeasure ω hE h
  have h1 : empiricalMeasure ω E = 1 := (prob_compl_eq_zero_iff hE).1 hae
  rw [ProbabilityTheory.cond, h1, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem hae]

/-- **Mutual information is zero exactly at independence**, for two measurable variables under a
probability measure. -/
theorem klDiv_map_prodMk_eq_zero_iff_indepFun {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    klDiv (ν.map fun x => (X x, Y x)) ((ν.map X).prod (ν.map Y)) = 0 ↔ IndepFun X Y ν := by
  have := Measure.isProbabilityMeasure_map (μ := ν) hX.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) hY.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) (hX.prodMk hY).aemeasurable
  rw [klDiv_eq_zero_iff, indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]

/-- Under a conditioned finite measure, mutual information vanishes when one variable is almost
surely constant. -/
lemma klDiv_cond_eq_zero_of_const_left {κ : Measure Ω} [IsFiniteMeasure κ] {E : Set Ω}
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) {a : α}
    (h : X =ᵐ[κ[|E]] Function.const Ω a) :
    klDiv (κ[|E].map fun x => (X x, Y x)) ((κ[|E].map X).prod (κ[|E].map Y)) = 0 := by
  by_cases h0 : κ E = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    simp
  · have := cond_isProbabilityMeasure (μ := κ) h0
    rw [klDiv_map_prodMk_eq_zero_iff_indepFun hX hY]
    exact (indepFun_const_left a Y).congr h.symm Filter.EventuallyEq.rfl

/-- Under a conditioned finite measure, mutual information vanishes when the second variable is
almost surely constant. -/
lemma klDiv_cond_eq_zero_of_const_right {κ : Measure Ω} [IsFiniteMeasure κ] {E : Set Ω}
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) {b : β}
    (h : Y =ᵐ[κ[|E]] Function.const Ω b) :
    klDiv (κ[|E].map fun x => (X x, Y x)) ((κ[|E].map X).prod (κ[|E].map Y)) = 0 := by
  by_cases h0 : κ E = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    simp
  · have := cond_isProbabilityMeasure (μ := κ) h0
    rw [klDiv_map_prodMk_eq_zero_iff_indepFun hX hY]
    exact (indepFun_const_right X b).congr Filter.EventuallyEq.rfl h.symm

/-- A variable that is not almost surely constant splits the space in two parts of positive mass.
Here the measure is a probability law. -/
lemma exists_measurableSet_of_not_ae_const {κ : Measure Ω} [IsProbabilityMeasure κ]
    [MeasurableSpace.CountablySeparated α] {X : Ω → α}
    (h : ¬ ∃ a, X =ᵐ[κ] Function.const Ω a) :
    ∃ A, MeasurableSet A ∧ κ (X ⁻¹' A) ≠ 0 ∧ κ (X ⁻¹' Aᶜ) ≠ 0 := by
  by_contra hne
  push Not at hne
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure κ
  have : Nonempty α := ⟨X (Classical.arbitrary Ω)⟩
  refine h (Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_)
  by_cases h0 : κ (X ⁻¹' U) = 0
  · exact Or.inr (by rw [ae_iff]; simp only [not_not]; exact h0)
  · exact Or.inl (by rw [ae_iff]; exact hne U hU h0)

/-- The two-point law behind the lower bound: a sample whose first point is in both of two sets and
whose other points are in neither. JUNK VALUE: the zero measure at `n = 0`. -/
noncomputable def splitLaw (n : ℕ) : Measure (Bool × Bool) :=
  empiricalMeasure fun i : Fin n => (decide (i.val = 0), decide (i.val = 0))

/-- The two-point law is not the product of its marginals when `n ≥ 2`. -/
lemma klDiv_splitLaw_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    klDiv (splitLaw n) (((splitLaw n).map Prod.fst).prod ((splitLaw n).map Prod.snd)) ≠ 0 := by
  have := isProbabilityMeasure_empiricalMeasure (show n ≠ 0 by omega)
    fun i : Fin n => (decide (i.val = 0), decide (i.val = 0))
  have : IsProbabilityMeasure (splitLaw n) := this
  have := Measure.isProbabilityMeasure_map (μ := splitLaw n) measurable_fst.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := splitLaw n) measurable_snd.aemeasurable
  rw [ne_eq, klDiv_eq_zero_iff]
  intro h
  have hpos : ∀ (ω : Fin n → Bool) (b : Bool), (∃ i, ω i = b) → empiricalMeasure ω {b} ≠ 0 := by
    rintro ω b ⟨i, hi⟩
    rw [empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)) fun h0 => ?_
    have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
    rw [hi] at this
    simp at this
  have h1 : splitLaw n ({true} ×ˢ {false}) = 0 := by
    have hae := ae_empiricalMeasure (fun i : Fin n => (decide (i.val = 0), decide (i.val = 0)))
      (p := fun x : Bool × Bool => x.1 = x.2) (MeasurableSet.of_discrete) fun i => rfl
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    rintro ⟨x, y⟩ ⟨hx, hy⟩ (hxy : x = y)
    have hx' : x = true := hx
    have hy' : y = false := hy
    rw [hx', hy'] at hxy
    cases hxy
  rw [h, Measure.prod_prod, splitLaw, map_empiricalMeasure _ measurable_fst,
    map_empiricalMeasure _ measurable_snd] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hpos _ _ ⟨⟨0, by omega⟩, by simp⟩ h2
  · exact hpos _ _ ⟨⟨1, by omega⟩, by simp⟩ h2

/-- The plug-in value of a sample in `E` whose first point is in `X ⁻¹' A ∩ Y ⁻¹' B`, and whose
other points are in neither preimage, is at least that of the two-point law. -/
lemma klDiv_splitLaw_le {n : ℕ} (hn : n ≠ 0) {E : Set Ω} (hE : MeasurableSet E) {X : Ω → α}
    {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) {A : Set α} (hA : MeasurableSet A)
    {B : Set β} (hB : MeasurableSet B) {ω : Fin n → Ω} (hωE : ∀ i, ω i ∈ E)
    (hωA : ∀ i, X (ω i) ∈ A ↔ i.val = 0) (hωB : ∀ i, Y (ω i) ∈ B ↔ i.val = 0) :
    klDiv (splitLaw n) (((splitLaw n).map Prod.fst).prod ((splitLaw n).map Prod.snd)) ≤
      klDiv ((empiricalMeasure ω)[|E].map fun x => (X x, Y x))
        (((empiricalMeasure ω)[|E].map X).prod ((empiricalMeasure ω)[|E].map Y)) := by
  classical
  rw [cond_empiricalMeasure_of_forall_mem hn ω hE hωE]
  have ha : Measurable fun x : α => decide (x ∈ A) := by
    refine measurable_to_bool ?_
    have : (fun x : α => decide (x ∈ A)) ⁻¹' {true} = A := by ext x; simp
    rwa [this]
  have hb : Measurable fun x : β => decide (x ∈ B) := by
    refine measurable_to_bool ?_
    have : (fun x : β => decide (x ∈ B)) ⁻¹' {true} = B := by ext x; simp
    rwa [this]
  have hjoint : ((empiricalMeasure ω).map fun x => (X x, Y x)).map
      (Prod.map (fun x => decide (x ∈ A)) fun x => decide (x ∈ B)) = splitLaw n := by
    rw [map_empiricalMeasure ω (hX.prodMk hY), map_empiricalMeasure _ (ha.prodMap hb), splitLaw]
    simp only [Prod.map_apply, hωA, hωB]
  have hfst : ((empiricalMeasure ω).map X).map (fun x => decide (x ∈ A)) =
      (splitLaw n).map Prod.fst := by
    rw [splitLaw, map_empiricalMeasure ω hX, map_empiricalMeasure _ ha,
      map_empiricalMeasure _ measurable_fst]
    simp only [hωA]
  have hsnd : ((empiricalMeasure ω).map Y).map (fun x => decide (x ∈ B)) =
      (splitLaw n).map Prod.snd := by
    rw [splitLaw, map_empiricalMeasure ω hY, map_empiricalMeasure _ hb,
      map_empiricalMeasure _ measurable_snd]
    simp only [hωB]
  rw [← hfst, ← hsnd, ← hjoint, Measure.map_prod_map _ _ ha hb]
  exact klDiv_map_le _ _ (ha.prodMap hb)

section Sample

variable {ν : Measure Ω} [IsFiniteMeasure ν] {E : Set Ω} {X : Ω → α} {Y : Ω → β}

/-- Almost every sample of independent draws has, at each of its points in `E`, the value a variable
takes almost surely given `E`. Here the draws are from a finite measure `ν`. -/
lemma ae_pi_forall_mem_imp_eq [MeasurableSingletonClass α] (hE : MeasurableSet E) (n : ℕ) {a : α}
    (hX : Measurable X) (h : X =ᵐ[ν[|E]] Function.const Ω a) :
    ∀ᵐ ω ∂Measure.pi fun _ : Fin n => ν,
      X =ᵐ[(empiricalMeasure ω)[|E]] Function.const Ω a := by
  have h1 : ∀ᵐ x ∂ν, x ∈ E → X x = a := by
    by_cases h0 : ν E = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxE using absurd hxE hx
    · rw [ProbabilityTheory.cond] at h
      have h2 := (Measure.ae_ennreal_smul_measure_iff
        (ENNReal.inv_ne_zero.2 (measure_ne_top ν E))).1 h
      exact (ae_restrict_iff' hE).1 h2
  have h3 : ∀ᵐ ω ∂Measure.pi fun _ : Fin n => ν, ∀ i, ω i ∈ E → X (ω i) = a :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) i).ae h1
  filter_upwards [h3] with ω hω
  have hset : MeasurableSet {x | x ∈ E → X x = a} := by
    have : {x | x ∈ E → X x = a} = Eᶜ ∪ X ⁻¹' {a} := by
      ext x; simp [imp_iff_not_or]
    rw [this]
    exact hE.compl.union (hX (measurableSet_singleton a))
  rw [ProbabilityTheory.cond]
  refine Measure.ae_smul_measure ?_ _
  exact (ae_restrict_iff' hE).2 (ae_empiricalMeasure ω hset hω)

/-- **The plug-in mutual information of two independent variables, neither constant, is biased
upward.** Let `X` and `Y` be independent given an event `E`, and draw `n ≥ 2` points independently.
The expected mutual information of the empirical law given `E` is positive iff neither variable is
almost surely constant given `E`; that of the true law is zero
(`klDiv_map_prodMk_eq_zero_iff_indepFun`). Here the points are drawn with a finite measure `ν`, and
`E` is measurable with `ν E ≠ 0`. -/
theorem lintegral_klDiv_empiricalMeasure_cond_pos_iff [MeasurableSpace.CountablySeparated α]
    [MeasurableSpace.CountablySeparated β] (hE : MeasurableSet E) (hE0 : ν E ≠ 0)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y ν[|E]) {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫⁻ ω, klDiv ((empiricalMeasure ω)[|E].map fun x => (X x, Y x))
          (((empiricalMeasure ω)[|E].map X).prod ((empiricalMeasure ω)[|E].map Y))
          ∂Measure.pi (fun _ : Fin n => ν) ↔
      (¬ ∃ a, X =ᵐ[ν[|E]] Function.const Ω a) ∧ ¬ ∃ b, Y =ᵐ[ν[|E]] Function.const Ω b := by
  classical
  have := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := α)
  have := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := β)
  have hprob := cond_isProbabilityMeasure (μ := ν) hE0
  constructor
  · intro hpos
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      refine hpos.ne' (lintegral_eq_zero_of_ae_eq_zero ?_)
      filter_upwards [ae_pi_forall_mem_imp_eq hE n hX ha] with ω hω
      exact klDiv_cond_eq_zero_of_const_left hX hY hω
    · rintro ⟨b, hb⟩
      refine hpos.ne' (lintegral_eq_zero_of_ae_eq_zero ?_)
      filter_upwards [ae_pi_forall_mem_imp_eq hE n hY hb] with ω hω
      exact klDiv_cond_eq_zero_of_const_right hX hY hω
  · rintro ⟨hXc, hYc⟩
    obtain ⟨A, hA, hA1, hA2⟩ := exists_measurableSet_of_not_ae_const hXc
    obtain ⟨B, hB, hB1, hB2⟩ := exists_measurableSet_of_not_ae_const hYc
    have hmass : ∀ {A' : Set α} {B' : Set β}, MeasurableSet A' → MeasurableSet B' →
        ν[|E] (X ⁻¹' A') ≠ 0 → ν[|E] (Y ⁻¹' B') ≠ 0 →
          ν (E ∩ (X ⁻¹' A' ∩ Y ⁻¹' B')) ≠ 0 := by
      intro A' B' hA' hB' h1 h2 h0
      have h3 := hXY.measure_inter_preimage_eq_mul A' B' hA' hB'
      rw [cond_apply hE, h0, mul_zero] at h3
      exact mul_ne_zero h1 h2 h3.symm
    set D : Fin n → Set Ω := fun i => if i.val = 0 then E ∩ (X ⁻¹' A ∩ Y ⁻¹' B)
      else E ∩ (X ⁻¹' Aᶜ ∩ Y ⁻¹' Bᶜ) with hD
    have hDm : ∀ i, MeasurableSet (D i) := fun i => by
      simp only [hD]
      split_ifs
      · exact hE.inter ((hX hA).inter (hY hB))
      · exact hE.inter ((hX hA.compl).inter (hY hB.compl))
    have hD0 : Measure.pi (fun _ : Fin n => ν) (Set.univ.pi D) ≠ 0 := by
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      simp only [hD]
      split_ifs
      · exact hmass hA hB hA1 hB1
      · exact hmass hA.compl hB.compl hA2 hB2
    set c := klDiv (splitLaw n) (((splitLaw n).map Prod.fst).prod ((splitLaw n).map Prod.snd))
      with hc
    have hle : ∀ ω : Fin n → Ω, (Set.univ.pi D).indicator (fun _ => c) ω ≤
        klDiv ((empiricalMeasure ω)[|E].map fun x => (X x, Y x))
          (((empiricalMeasure ω)[|E].map X).prod ((empiricalMeasure ω)[|E].map Y)) := by
      intro ω
      by_cases hω : ω ∈ Set.univ.pi D
      · rw [Set.indicator_of_mem hω]
        have hmem : ∀ i, ω i ∈ D i := fun i => hω i (Set.mem_univ i)
        have key : ∀ i, ω i ∈ E ∧ (X (ω i) ∈ A ↔ i.val = 0) ∧ (Y (ω i) ∈ B ↔ i.val = 0) := by
          intro i
          have h := hmem i
          simp only [hD] at h
          split_ifs at h with h0
          · exact ⟨h.1, iff_of_true h.2.1 h0, iff_of_true h.2.2 h0⟩
          · exact ⟨h.1, iff_of_false h.2.1 h0, iff_of_false h.2.2 h0⟩
        exact klDiv_splitLaw_le (by omega) hE hX hY hA hB (fun i => (key i).1)
          (fun i => (key i).2.1) fun i => (key i).2.2
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    refine lt_of_lt_of_le ?_ (lintegral_mono hle)
    rw [lintegral_indicator_const (MeasurableSet.univ_pi hDm)]
    exact pos_iff_ne_zero.2 (mul_ne_zero (klDiv_splitLaw_ne_zero hn) hD0)

/-- A sample of at most one point has plug-in mutual information zero. -/
theorem klDiv_empiricalMeasure_cond_eq_zero_of_le_one [MeasurableSingletonClass α]
    (E : Set Ω) (hX : Measurable X) (hY : Measurable Y) {n : ℕ} (hn : n ≤ 1) (ω : Fin n → Ω) :
    klDiv ((empiricalMeasure ω)[|E].map fun x => (X x, Y x))
      (((empiricalMeasure ω)[|E].map X).prod ((empiricalMeasure ω)[|E].map Y)) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have h0 : empiricalMeasure ω = 0 := by simp [empiricalMeasure]
    rw [h0, cond_eq_zero_of_meas_eq_zero (by simp)]
    simp
  · refine klDiv_cond_eq_zero_of_const_left (a := X (ω 0)) hX hY ?_
    rw [ProbabilityTheory.cond]
    refine Measure.ae_smul_measure (ae_restrict_of_ae (ae_empiricalMeasure ω
      (p := fun x => X x = X (ω 0)) (hX (measurableSet_singleton _)) fun i => ?_)) _
    rw [Subsingleton.elim i 0]

/-- **The plug-in mutual information of two independent variables, neither constant, is biased
upward**, with no event: for `n ≥ 2` independent draws from a probability measure under which `X`
and `Y` are independent, the expected mutual information of the empirical law is positive iff
neither variable is almost surely constant. -/
theorem lintegral_klDiv_empiricalMeasure_pos_iff {ν : Measure Ω} [IsProbabilityMeasure ν]
    [MeasurableSpace.CountablySeparated α] [MeasurableSpace.CountablySeparated β]
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y ν) {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫⁻ ω, klDiv ((empiricalMeasure ω).map fun x => (X x, Y x))
          (((empiricalMeasure ω).map X).prod ((empiricalMeasure ω).map Y))
          ∂Measure.pi (fun _ : Fin n => ν) ↔
      (¬ ∃ a, X =ᵐ[ν] Function.const Ω a) ∧ ¬ ∃ b, Y =ᵐ[ν] Function.const Ω b := by
  have h := lintegral_klDiv_empiricalMeasure_cond_pos_iff (E := Set.univ) (ν := ν)
    MeasurableSet.univ (by simp) hX hY (by rwa [cond_univ]) hn
  have hω : ∀ ω : Fin n → Ω, (empiricalMeasure ω)[|Set.univ] = empiricalMeasure ω := fun ω =>
    cond_empiricalMeasure_of_forall_mem (by omega) ω MeasurableSet.univ fun i => Set.mem_univ _
  simpa only [cond_univ, hω] using h

end Sample

end InformationTheory
