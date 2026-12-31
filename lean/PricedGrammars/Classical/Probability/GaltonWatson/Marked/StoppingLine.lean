/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The Markov property of the marked branching process at a stopping line

For the marked branching process of
`PricedGrammars/Classical/Probability/GaltonWatson/Marked/Process.lean` (types `V`, marks in
measurable spaces `P R`, mark laws `μ R`, children map `c`), a stopping line is a random finite
prefix-free set `J` of addresses such that every event `{J = t}` is decided by the marks outside the
subtrees rooted in `t`. Given the marks before the line, the subtree samples at the line are
independent copies of the sample: this is proved as an identity of lower integrals for every
nonnegative measurable function before the line and every family of nonnegative measurable functions
of the subtree samples, with real, set-integral and conditional-expectation forms. Generations and
first-entrance lines are stopping lines, and the conditional-expectation form at a generation is
stated for the filtration by depth. Lévy's upward theorem holds on the filtration by depth.

## Main definitions

* `MarkedGaltonWatson.IsStoppingLine` — a random finite prefix-free set of addresses whose
  events `{J = t}` are decided by the marks outside the subtrees rooted in `t`.
* `MarkedGaltonWatson.IsStoppingLine.measurableSpace` — the σ-algebra before a stopping line.
* `MarkedGaltonWatson.firstEntrance` — the first nodes with type in a set `A` on each line from
  the root, at depth at most `n`.

## Main results

The mark laws are probability measures; the type set is countable where stated.

* `MarkedGaltonWatson.IsStoppingLine.of_forall_mem` — Jagers' criterion (`{u ∈ J}` decided by the
  marks at the strict prefixes of `u`, for a `J` prefix-free at every sample) gives a stopping line,
  for countably many types.
* `MarkedGaltonWatson.IsStoppingLine.lintegral_mul_prod_shift` — **the Markov property at a
  stopping line**, countably many types: for `G ≥ 0` measurable before the line and measurable
  `f u ≥ 0`, `𝔼[G · ∏_{u ∈ J} f u (shift u ω)] = 𝔼[G · ∏_{u ∈ J} 𝔼[f u]]`.
* `MarkedGaltonWatson.IsStoppingLine.setIntegral_prod_shift`,
  `MarkedGaltonWatson.IsStoppingLine.condExp_prod_shift`,
  `MarkedGaltonWatson.IsStoppingLine.integral_mul_prod_shift` — the same for `f u` with values in
  `[0, 1]`: on events before the line, as a conditional expectation given the σ-algebra before
  the line, and against an integrable real `G` measurable before the line.
* `MarkedGaltonWatson.isStoppingLine_generation`,
  `MarkedGaltonWatson.isStoppingLine_firstEntrance` — generation `m` and the first-entrance line
  into `A` at depth `≤ n` are stopping lines (countably many types, measurable children counts);
  `MarkedGaltonWatson.filtration_le_measurableSpace_generation` — the marks at depth `< m` are
  known before generation `m`.
* `MarkedGaltonWatson.condExp_prod_shift_generation` — **the Markov property at generation `m`**
  for the filtration by depth: `𝔼[∏_{u ∈ gen m} f u (shift u ω) | filtration m] =
  ∏_{u ∈ gen m} 𝔼[f u]` almost surely, `f u` with values in `[0, 1]`.
* `MarkedGaltonWatson.tendsto_ae_condExp_filtration` — **Lévy's upward theorem**: for every
  integrable `g`, `𝔼[g | filtration n] → g` almost surely.

## Modeling decisions

* A stopping line here is FINITE for every sample (`Finset`-valued), so that the product over it
  is a finite product and the line takes countably many values. The stopping condition is the
  weakest one the Markov property uses: `{J = t}` decided by the marks outside the subtrees
  rooted in `t`; Jagers' condition through strict prefixes implies it.
* The σ-algebra before the line is defined as for stopping times: `A` with `A ∩ {J = t}` decided
  by the marks outside the subtrees rooted in `t`, for every `t`.
* The functions `f u` are indexed by addresses, so that functions of the node's type
  (`f (typeAt R₀ u)`) are a special case; a line need not consist of nodes.
* The first-entrance line is truncated at depth `n`, where it is finite.

## Scope

* Stopping lines that may be infinite (the full first-entrance line of an infinite tree) are not
  covered: the Markov property is stated for finite lines only, and the full first-entrance line
  enters only through its truncations at depth `n`.
* The real forms take `f u` with values in `[0, 1]`; unbounded real functions are covered only
  through the `[0, ∞]` form.
* No generating-function identity is proved here.

## References

* P. Jagers, *General branching processes as Markov fields*, Stochastic Process. Appl. 32 (1989).
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

branching process, stopping line, branching property, strong Markov property, Lévy's upward
theorem
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

/-! ### Stopping lines -/

/-- A **stopping line**: a random finite set `J ω` of addresses, prefix-free for every sample,
such that every event `{J = t}` is decided by the marks outside the subtrees rooted in `t`. -/
def IsStoppingLine (J : Sample P → Finset (Address V)) : Prop :=
  (∀ ω, IsPrefixFree (J ω : Set (Address V))) ∧
    ∀ t : Finset (Address V), MeasurableSet[marksAt (outside (t : Set (Address V)))]
      {ω | J ω = t}

variable {J : Sample P → Finset (Address V)}

/-- The **σ-algebra before a stopping line**: the events `A` such that `A ∩ {J = t}` is decided
by the marks outside the subtrees rooted in `t`, for every `t`. -/
@[instance_reducible] def IsStoppingLine.measurableSpace (hJ : IsStoppingLine J) :
    MeasurableSpace (Sample P) where
  MeasurableSet' A := ∀ t : Finset (Address V),
    MeasurableSet[marksAt (outside (t : Set (Address V)))] (A ∩ {ω | J ω = t})
  measurableSet_empty t := by simp
  measurableSet_compl A hA t := by
    rw [show Aᶜ ∩ {ω | J ω = t} = {ω | J ω = t} \ (A ∩ {ω | J ω = t}) by ext; simp; tauto]
    exact (hJ.2 t).diff (hA t)
  measurableSet_iUnion f hf t := by
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun i => hf i t

theorem IsStoppingLine.measurableSet_measurableSpace (hJ : IsStoppingLine J) {A : Set (Sample P)} :
    MeasurableSet[hJ.measurableSpace] A ↔ ∀ t : Finset (Address V),
      MeasurableSet[marksAt (outside (t : Set (Address V)))] (A ∩ {ω | J ω = t}) := Iff.rfl

theorem IsStoppingLine.measurableSpace_le [Countable V] (hJ : IsStoppingLine J) :
    hJ.measurableSpace ≤ (MeasurableSpace.pi : MeasurableSpace (Sample P)) := by
  intro A hA
  rw [show A = ⋃ t : Finset (Address V), A ∩ {ω | J ω = t} by ext; simp]
  exact MeasurableSet.iUnion fun t => marksAt_le _ _ (hA t)

theorem IsStoppingLine.measurableSet_eq (hJ : IsStoppingLine J) (t : Finset (Address V)) :
    MeasurableSet[hJ.measurableSpace] {ω | J ω = t} := fun t' => by
  by_cases h : t = t'
  · subst h
    simpa using hJ.2 t
  · convert MeasurableSet.empty using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h (h1.symm.trans h2)

/-- **Jagers' criterion**: a random finite set of addresses, prefix-free for every sample, whose
events `{u ∈ J}` are decided by the marks at the strict prefixes of `u`, is a stopping line. -/
theorem IsStoppingLine.of_forall_mem [Countable V] (hpf : ∀ ω, IsPrefixFree (J ω : Set (Address V)))
    (hmem : ∀ u, MeasurableSet[marksAt {w | w <+: u ∧ w ≠ u}] {ω : Sample P | u ∈ J ω}) :
    IsStoppingLine J := by
  refine ⟨hpf, fun t => ?_⟩
  by_cases ht : IsPrefixFree (t : Set (Address V))
  · have h : {ω : Sample P | J ω = t} = (⋂ u ∈ t, {ω | u ∈ J ω}) ∩
        ⋂ w ∈ outside (t : Set (Address V)), {ω | w ∉ J ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro rfl
        exact ⟨fun u hu => hu, fun w hw hwJ => mem_outside.1 hw w hwJ List.prefix_rfl⟩
      · rintro ⟨h1, h2⟩
        ext w
        refine ⟨fun hw => ?_, fun hw => h1 w hw⟩
        by_contra hwt
        by_cases hwo : w ∈ outside (t : Set (Address V))
        · exact h2 w hwo hw
        · simp only [mem_outside, not_forall, not_not] at hwo
          obtain ⟨u, hu, hp⟩ := hwo
          have := hpf ω (h1 u hu) hw hp
          subst this
          exact hwt hu
    rw [h]
    refine MeasurableSet.inter (MeasurableSet.biInter (Set.to_countable _) fun u hu => ?_)
      (MeasurableSet.biInter (Set.to_countable _) fun w hw => ?_)
    · refine marksAt_mono ?_ _ (hmem u)
      rintro w ⟨hwu, hne⟩
      refine mem_outside.2 fun u' hu' hp => hne ?_
      have := ht hu' hu (hp.trans hwu)
      subst this
      exact List.IsPrefix.eq_of_length hwu (le_antisymm hwu.length_le hp.length_le)
    · refine marksAt_mono ?_ _ (hmem w).compl
      rintro w' ⟨hw'w, -⟩
      exact mem_outside.2 fun u hu hp => mem_outside.1 hw u hu (hp.trans hw'w)
  · convert MeasurableSet.empty using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact ht (hpf ω)

/-! ### The Markov property at a stopping line -/

section Markov

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The Markov property at a stopping line**: for `G ≥ 0` measurable before the line and
measurable `f u ≥ 0`, `𝔼[G · ∏_{u ∈ J} f u (shift u ω)] = 𝔼[G · ∏_{u ∈ J} 𝔼[f u]]`: given the
marks before the line, the subtree samples at the line are independent copies of the sample. -/
theorem IsStoppingLine.lintegral_mul_prod_shift [Countable V] (hJ : IsStoppingLine J)
    {G : Sample P → ℝ≥0∞} (hG : Measurable[hJ.measurableSpace] G)
    {f : Address V → Sample P → ℝ≥0∞} (hf : ∀ u, Measurable (f u)) :
    ∫⁻ ω, G ω * ∏ u ∈ J ω, f u (shift u ω) ∂markArrayLaw μ =
      ∫⁻ ω, G ω * ∏ u ∈ J ω, ∫⁻ ω', f u ω' ∂markArrayLaw μ ∂markArrayLaw μ := by
  classical
  set C : Address V → ℝ≥0∞ := fun u => ∫⁻ ω', f u ω' ∂markArrayLaw μ
  have hpiece : ∀ t : Finset (Address V),
      Measurable[marksAt (outside (t : Set (Address V)))] ({ω | J ω = t}.indicator G) := by
    intro t B hB
    rw [Set.indicator_preimage, Set.ite]
    refine MeasurableSet.union ?_ ?_
    · exact hG hB t
    · by_cases h0 : (0 : Sample P → ℝ≥0∞) ⁻¹' B = Set.univ
      · rw [h0]; exact (hJ.2 t).compl.congr (by ext; simp)
      · have : (0 : Sample P → ℝ≥0∞) ⁻¹' B = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Pi.zero_apply, Set.mem_empty_iff_false, iff_false]
          intro hB0
          exact h0 (Set.eq_univ_of_forall fun _ => hB0)
        rw [this, Set.empty_sdiff]; exact @MeasurableSet.empty _ (marksAt _)
  have hpiece' : ∀ t, Measurable ({ω : Sample P | J ω = t}.indicator G) := fun t =>
    (hpiece t).mono (marksAt_le _) le_rfl
  have hsplit : ∀ (H : Finset (Address V) → Sample P → ℝ≥0∞) ω,
      G ω * H (J ω) ω = ∑' t, {ω | J ω = t}.indicator G ω * H t ω := by
    intro H ω
    rw [tsum_eq_single (J ω) fun t ht => by simp [Set.indicator, Ne.symm ht]]
    simp [Set.indicator]
  have key : ∀ t : Finset (Address V),
      ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, f u (shift u ω) ∂markArrayLaw μ =
        ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, C u ∂markArrayLaw μ := by
    intro t
    by_cases ht : ∃ ω, J ω = t
    · obtain ⟨ω₀, rfl⟩ := ht
      have hL := hJ.1 ω₀
      set t := J ω₀
      have e : ∀ (F : Address V → ℝ≥0∞),
          ∏ u ∈ t.subtype (· ∈ (t : Set (Address V))), F u.1 = ∏ u ∈ t, F u := fun F =>
        Finset.prod_subtype_of_mem F fun _ hu => hu
      have := lintegral_mul_prod_finset_eq_of_indep (marksAt_le _)
        (X := fun (u : (t : Set (Address V))) (ω : Sample P) => shift u.1 ω)
        (fun u => measurable_shift u.1) (iIndepFun_subtreeSamples μ hL)
        (indep_marksAt_outside_subtreeSamples μ _)
        (S := fun _ => t.subtype (· ∈ (t : Set (Address V))))
        (fun s => MeasurableSet.const _) (hpiece t) (f := fun u => f u.1) (fun u => hf u.1)
        (c := fun u => C u.1) (fun u => (measurePreserving_shift μ u.1).lintegral_comp (hf u.1))
      calc ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, f u (shift u ω) ∂markArrayLaw μ
          = ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t.subtype (· ∈ (t : Set (Address V))),
              f u.1 (shift u.1 ω) ∂markArrayLaw μ :=
            lintegral_congr fun ω => by rw [e (fun u => f u (shift u ω))]
        _ = _ := this
        _ = _ := lintegral_congr fun ω => by rw [e C]
    · simp only [not_exists] at ht
      have h0 : {ω : Sample P | J ω = t}.indicator G = 0 := by
        ext ω; simp [ht ω]
      simp [h0]
  calc ∫⁻ ω, G ω * ∏ u ∈ J ω, f u (shift u ω) ∂markArrayLaw μ
      = ∑' t, ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, f u (shift u ω)
          ∂markArrayLaw μ := by
        rw [lintegral_congr fun ω => hsplit (fun t ω => ∏ u ∈ t, f u (shift u ω)) ω]
        exact lintegral_tsum fun t => ((hpiece' t).mul (Finset.measurable_prod _ fun u _ =>
          (hf u).comp (measurable_shift u))).aemeasurable
    _ = ∑' t, ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, C u ∂markArrayLaw μ :=
        tsum_congr key
    _ = ∫⁻ ω, G ω * ∏ u ∈ J ω, C u ∂markArrayLaw μ := by
        rw [lintegral_congr fun ω => hsplit (fun t _ => ∏ u ∈ t, C u) ω]
        exact (lintegral_tsum fun t => ((hpiece' t).mul_const _).aemeasurable).symm

end Markov

section RealForms

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
  {f : Address V → Sample P → ℝ}

omit [∀ R, MeasurableSpace (P R)] in
theorem measurable_prod_real_of_measurableSet_eq [Countable V] {mΩ : MeasurableSpace (Sample P)}
    {T : Sample P → Finset (Address V)} (hT : ∀ t, MeasurableSet[mΩ] {ω | T ω = t})
    {F : Address V → Sample P → ℝ} (hF : ∀ u, Measurable[mΩ] (F u)) :
    Measurable[mΩ] fun ω => ∏ u ∈ T ω, F u ω :=
  measurable_apply_of_measurableSet_eq (mΩ := mΩ) (@measurable_id _ mΩ) hT
    (F := fun t (ω : Sample P) => ∏ u ∈ t, F u ω) fun _ => by
      exact Finset.measurable_prod _ fun u _ => hF u

/-- The product over a stopping line of constants is measurable before the line. -/
theorem IsStoppingLine.measurable_prod_const (hJ : IsStoppingLine J) (C : Address V → ℝ) :
    Measurable[hJ.measurableSpace] fun ω => ∏ u ∈ J ω, C u := by
  intro B _ t
  by_cases hB : ∏ u ∈ t, C u ∈ B
  · convert hJ.2 t using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hB, h⟩⟩
  · convert @MeasurableSet.empty _ (marksAt (outside (t : Set (Address V)))) using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro h rfl
    exact hB h

/-- **The Markov property at a stopping line, set-integral form**: for `f u` measurable with
values in `[0, 1]` and `A` an event before the line,
`∫_A ∏_{u ∈ J} f u (shift u ω) = ∫_A ∏_{u ∈ J} 𝔼[f u]`. -/
theorem IsStoppingLine.setIntegral_prod_shift [Countable V] (hJ : IsStoppingLine J)
    {A : Set (Sample P)} (hA : MeasurableSet[hJ.measurableSpace] A) (hf : ∀ u, Measurable (f u))
    (hf0 : ∀ u ω, 0 ≤ f u ω) (hf1 : ∀ u ω, f u ω ≤ 1) :
    ∫ ω in A, ∏ u ∈ J ω, f u (shift u ω) ∂markArrayLaw μ =
      ∫ ω in A, ∏ u ∈ J ω, ∫ ω', f u ω' ∂markArrayLaw μ ∂markArrayLaw μ := by
  have hA' : MeasurableSet A := hJ.measurableSpace_le _ hA
  have hT : ∀ t, MeasurableSet {ω : Sample P | J ω = t} := fun t => marksAt_le _ _ (hJ.2 t)
  have hint : ∀ u, Integrable (f u) (markArrayLaw μ) := fun u =>
    Integrable.of_bound (hf u).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hf0 u ω)]; exact hf1 u ω)
  have hc0 : ∀ u, 0 ≤ ∫ ω', f u ω' ∂markArrayLaw μ := fun u => integral_nonneg (hf0 u)
  have hlc : ∀ u, ∫⁻ ω', ENNReal.ofReal (f u ω') ∂markArrayLaw μ =
      ENNReal.ofReal (∫ ω', f u ω' ∂markArrayLaw μ) :=
    fun u => (ofReal_integral_eq_lintegral_ofReal (hint u) (ae_of_all _ (hf0 u))).symm
  have hG : Measurable[hJ.measurableSpace] (A.indicator (1 : Sample P → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have key := hJ.lintegral_mul_prod_shift μ hG
    (f := fun u ω => ENNReal.ofReal (f u ω)) fun u => ENNReal.measurable_ofReal.comp (hf u)
  simp only [hlc] at key
  have hX : Measurable fun ω => ∏ u ∈ J ω, f u (shift u ω) :=
    measurable_prod_real_of_measurableSet_eq hT fun u => (hf u).comp (measurable_shift u)
  have hY : Measurable fun ω => ∏ u ∈ J ω, ∫ ω', f u ω' ∂markArrayLaw μ :=
    measurable_prod_real_of_measurableSet_eq hT fun _ => measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => Finset.prod_nonneg fun u _ => hf0 u _) hX.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => Finset.prod_nonneg fun u _ => hc0 u) hY.aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator hA', ← lintegral_indicator hA']
  refine (lintegral_congr fun ω => ?_).trans (key.trans (lintegral_congr fun ω => ?_))
  · by_cases h : ω ∈ A
    · simp [h, ENNReal.ofReal_prod_of_nonneg fun u _ => hf0 u _]
    · simp [h]
  · by_cases h : ω ∈ A
    · simp [h, ENNReal.ofReal_prod_of_nonneg fun u _ => hc0 u]
    · simp [h]

theorem integrable_prod_shift [Countable V] (hJ : IsStoppingLine J) (hf : ∀ u, Measurable (f u))
    (hf0 : ∀ u ω, 0 ≤ f u ω) (hf1 : ∀ u ω, f u ω ≤ 1) :
    Integrable (fun ω => ∏ u ∈ J ω, f u (shift u ω)) (markArrayLaw μ) :=
  Integrable.of_bound (measurable_prod_real_of_measurableSet_eq
    (fun t => marksAt_le _ _ (hJ.2 t)) fun u => (hf u).comp
      (measurable_shift u)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun u _ => hf0 u _)]
      exact Finset.prod_le_one (fun u _ => hf0 u _) fun u _ => hf1 u _)

/-- **The Markov property at a stopping line, conditional-expectation form**: for `f u`
measurable with values in `[0, 1]`, given the marks before the line, the conditional expectation
of `∏_{u ∈ J} f u (shift u ω)` is `∏_{u ∈ J} 𝔼[f u]`. -/
theorem IsStoppingLine.condExp_prod_shift [Countable V] (hJ : IsStoppingLine J)
    (hf : ∀ u, Measurable (f u)) (hf0 : ∀ u ω, 0 ≤ f u ω) (hf1 : ∀ u ω, f u ω ≤ 1) :
    (markArrayLaw μ)[fun ω => ∏ u ∈ J ω, f u (shift u ω) | hJ.measurableSpace] =ᵐ[markArrayLaw μ]
      fun ω => ∏ u ∈ J ω, ∫ ω', f u ω' ∂markArrayLaw μ := by
  have hYm := hJ.measurable_prod_const fun u => ∫ ω', f u ω' ∂markArrayLaw μ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hJ.measurableSpace_le
    (integrable_prod_shift μ hJ hf hf0 hf1)
    (fun _ _ _ => (Integrable.of_bound (hYm.mono hJ.measurableSpace_le le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun ω => ?_)).integrableOn)
    (fun A hA _ => (hJ.setIntegral_prod_shift μ hA hf hf0 hf1).symm)
    hYm.stronglyMeasurable.aestronglyMeasurable).symm
  have hc0 : ∀ u, 0 ≤ ∫ ω', f u ω' ∂markArrayLaw μ := fun u => integral_nonneg (hf0 u)
  have hc1 : ∀ u, ∫ ω', f u ω' ∂markArrayLaw μ ≤ 1 := fun u => by
    calc ∫ ω', f u ω' ∂markArrayLaw μ ≤ ∫ _, (1 : ℝ) ∂markArrayLaw μ :=
          integral_mono_of_nonneg (ae_of_all _ (hf0 u)) (integrable_const 1)
            (ae_of_all _ (hf1 u))
      _ = 1 := by simp
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun u _ => hc0 u)]
  exact Finset.prod_le_one (fun u _ => hc0 u) fun u _ => hc1 u

/-- **The Markov property at a stopping line, integral form**: for `G` integrable and
measurable before the line, and `f u` measurable with values in `[0, 1]`,
`𝔼[G · ∏_{u ∈ J} f u (shift u ω)] = 𝔼[G · ∏_{u ∈ J} 𝔼[f u]]`. -/
theorem IsStoppingLine.integral_mul_prod_shift [Countable V] (hJ : IsStoppingLine J)
    {G : Sample P → ℝ} (hGm : Measurable[hJ.measurableSpace] G)
    (hG : Integrable G (markArrayLaw μ)) (hf : ∀ u, Measurable (f u))
    (hf0 : ∀ u ω, 0 ≤ f u ω) (hf1 : ∀ u ω, f u ω ≤ 1) :
    ∫ ω, G ω * ∏ u ∈ J ω, f u (shift u ω) ∂markArrayLaw μ =
      ∫ ω, G ω * ∏ u ∈ J ω, ∫ ω', f u ω' ∂markArrayLaw μ ∂markArrayLaw μ := by
  have hX := integrable_prod_shift μ hJ hf hf0 hf1
  have hGX : Integrable (G * fun ω => ∏ u ∈ J ω, f u (shift u ω)) (markArrayLaw μ) :=
    hG.mul_bdd hX.aestronglyMeasurable (c := 1) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun u _ => hf0 u _)]
      exact Finset.prod_le_one (fun u _ => hf0 u _) fun u _ => hf1 u _)
  have hce := integral_condExp hJ.measurableSpace_le (μ := markArrayLaw μ)
    (f := G * fun ω => ∏ u ∈ J ω, f u (shift u ω))
  simp only [Pi.mul_apply] at hce
  rw [← hce]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hGm.stronglyMeasurable hGX hX,
    hJ.condExp_prod_shift μ hf hf0 hf1] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

end RealForms

/-! ### Generations and first-entrance lines -/

section Instances

variable [Countable V]

/-- **Generation `m` is a stopping line.** -/
theorem isStoppingLine_generation (hc : MeasurableChildren c) (m : ℕ) (R₀ : V) :
    IsStoppingLine (P := P) (generation c m R₀) := by
  refine ⟨fun ω u hu u' hu' hp => hp.eq_of_length
    ((length_of_mem_generation hu).trans (length_of_mem_generation hu').symm), fun t => ?_⟩
  by_cases ht : ∀ u ∈ t, u.length = m
  · refine marksAt_mono (fun w hw => mem_outside.2 fun u hu hp => ?_) _
      (measurableSet_generation_eq hc m R₀ t)
    have := hp.length_le
    have := ht u hu
    simp only [Set.mem_ofPred_eq] at hw
    omega
  · push Not at ht
    obtain ⟨u, hu, hl⟩ := ht
    convert @MeasurableSet.empty _ (marksAt (outside (t : Set (Address V)))) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hl (length_of_mem_generation hu)

/-- The marks at depth `< m` are known before generation `m`. -/
theorem filtration_le_measurableSpace_generation (hc : MeasurableChildren c) (m : ℕ) (R₀ : V) :
    filtration m ≤ (isStoppingLine_generation (P := P) hc m R₀).measurableSpace := by
  intro A hA t
  by_cases ht : ∀ u ∈ t, u.length = m
  · refine marksAt_mono (fun w hw => mem_outside.2 fun u hu hp => ?_) _
      (hA.inter (measurableSet_generation_eq hc m R₀ t))
    have := hp.length_le
    have := ht u hu
    simp only [Set.mem_ofPred_eq] at hw
    omega
  · push Not at ht
    obtain ⟨u, hu, hl⟩ := ht
    convert @MeasurableSet.empty _ (marksAt (outside (t : Set (Address V)))) using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro - rfl
    exact hl (length_of_mem_generation hu)

/-- **The Markov property at generation `m`, conditional-expectation form** (the filtration by
depth): for `f u` measurable with values in `[0, 1]`,
`𝔼[∏_{u ∈ gen m} f u (shift u ω) | filtration m] = ∏_{u ∈ gen m} 𝔼[f u]` almost surely. -/
theorem condExp_prod_shift_generation (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    (hc : MeasurableChildren c) (m : ℕ) (R₀ : V) {f : Address V → Sample P → ℝ}
    (hf : ∀ u, Measurable (f u)) (hf0 : ∀ u ω, 0 ≤ f u ω) (hf1 : ∀ u ω, f u ω ≤ 1) :
    (markArrayLaw μ)[fun ω => ∏ u ∈ generation c m R₀ ω, f u (shift u ω) | filtration m]
      =ᵐ[markArrayLaw μ] fun ω => ∏ u ∈ generation c m R₀ ω, ∫ ω', f u ω' ∂markArrayLaw μ := by
  have hJ := isStoppingLine_generation (P := P) hc m R₀
  have hYm : Measurable[filtration m]
      fun ω => ∏ u ∈ generation c m R₀ ω, ∫ ω', f u ω' ∂markArrayLaw μ :=
    measurable_prod_real_of_measurableSet_eq (measurableSet_generation_eq hc m R₀)
      fun _ => measurable_const
  have hYi : Integrable (fun ω => ∏ u ∈ generation c m R₀ ω, ∫ ω', f u ω' ∂markArrayLaw μ)
      (markArrayLaw μ) := by
    have h := (hJ.condExp_prod_shift μ hf hf0 hf1)
    exact (integrable_congr h).1 integrable_condExp
  refine (condExp_condExp_of_le (filtration_le_measurableSpace_generation hc m R₀)
    hJ.measurableSpace_le).symm.trans ?_
  refine (condExp_congr_ae (hJ.condExp_prod_shift μ hf hf0 hf1)).trans ?_
  rw [condExp_of_stronglyMeasurable (filtration.le m) hYm.stronglyMeasurable hYi]

variable (c) in
/-- The **first-entrance line** into a set `A` of types, at depth `≤ n`: the nodes of type in `A`
at depth `≤ n` none of whose strict ancestors has its type in `A`. The full first-entrance line
is the union over `n`. -/
def firstEntrance (A : Set V) (n : ℕ) (R₀ : V) (ω : Sample P) : Finset (Address V) :=
  (((Finset.range (n + 1)).finite_toSet.biUnion fun k _ =>
    (generation c k R₀ ω).finite_toSet).subset (t := {u : Address V | u.length ≤ n ∧
      IsNode c R₀ ω u ∧ typeAt R₀ u ∈ A ∧ ∀ k < u.length, typeAt R₀ (u.take k) ∉ A})
    fun _ hu => Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hu.1))
      (mem_generation.2 ⟨rfl, hu.2.1⟩)).toFinset

omit [∀ R, MeasurableSpace (P R)] [Countable V] in
theorem mem_firstEntrance {A : Set V} {n : ℕ} {R₀ : V} {ω : Sample P} {u : Address V} :
    u ∈ firstEntrance c A n R₀ ω ↔ u.length ≤ n ∧ IsNode c R₀ ω u ∧ typeAt R₀ u ∈ A ∧
      ∀ k < u.length, typeAt R₀ (u.take k) ∉ A := by
  simp [firstEntrance]

/-- **The first-entrance line into `A`, at depth `≤ n`, is a stopping line.** -/
theorem isStoppingLine_firstEntrance (hc : MeasurableChildren c) (A : Set V) (n : ℕ) (R₀ : V) :
    IsStoppingLine (P := P) (firstEntrance c A n R₀) := by
  refine IsStoppingLine.of_forall_mem (fun ω u hu u' hu' hp => ?_) fun u => ?_
  · have h1 := mem_firstEntrance.1 hu
    have h2 := mem_firstEntrance.1 hu'
    by_contra hne
    have hlt : u.length < u'.length :=
      lt_of_le_of_ne hp.length_le fun h => hne (hp.eq_of_length h)
    have : u'.take u.length = u := (List.prefix_iff_eq_take.1 hp).symm
    have h3 := h2.2.2.2 u.length hlt
    rw [this] at h3
    exact h3 h1.2.2.1
  · by_cases hD : u.length ≤ n ∧ typeAt R₀ u ∈ A ∧ ∀ k < u.length, typeAt R₀ (u.take k) ∉ A
    · convert measurableSet_isNode_strictPrefixes hc R₀ u using 1
      ext ω
      simp only [Set.mem_ofPred_eq, mem_firstEntrance]
      exact ⟨fun h => h.2.1, fun h => ⟨hD.1, h, hD.2⟩⟩
    · convert @MeasurableSet.empty _ (marksAt {w : Address V | w <+: u ∧ w ≠ u}) using 1
      ext ω
      simp only [Set.mem_ofPred_eq, mem_firstEntrance, Set.mem_empty_iff_false, iff_false]
      exact fun h => hD ⟨h.1, h.2.2⟩

end Instances

/-! ### Lévy's upward theorem -/

/-- **Lévy's upward theorem on the filtration by depth**: for every integrable `g`, the
conditional expectations given the marks at depth `< n` converge almost surely to `g`. -/
theorem tendsto_ae_condExp_filtration (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
    {g : Sample P → ℝ} (hg : Integrable g (markArrayLaw μ)) :
    ∀ᵐ ω ∂markArrayLaw μ,
      Tendsto (fun n => (markArrayLaw μ)[g | filtration n] ω) atTop (𝓝 (g ω)) := by
  have h1 := tendsto_ae_condExp (μ := markArrayLaw μ) (ℱ := filtration (P := P)) g
  have h2 : (markArrayLaw μ)[g | ⨆ n, filtration (P := P) n] =ᵐ[markArrayLaw μ] g := by
    rw [iSup_filtration]
    exact condExp_of_aestronglyMeasurable' le_rfl hg.1 hg
  filter_upwards [h1, h2] with ω h1 h2
  rwa [h2] at h1

end MarkedGaltonWatson
