/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Convergence in distribution to a constant, and the delta method

This file proves the partial converse of "convergence in probability implies convergence in
distribution" that holds when the limit is a *constant* — convergence in distribution to a constant
implies convergence in probability — and derives from it the delta method for a map between real
normed spaces that is Fréchet differentiable at the centring point, along an arbitrary scaling
sequence `cn` with `cn n ≠ 0` and `(cn n)⁻¹ → 0`, on probability spaces, along a countably generated
filter. A map continuous at a constant carries convergence in measure to that constant.

## Main results

* `ProbabilityTheory.limsup_measure_preimage_closed_le` — the portmanteau inequality read on
  random variables rather than on their laws: for closed `F`,
  `limsup μ (X n ⁻¹' F) ≤ μ' (Z ⁻¹' F)` (target with `HasOuterApproxClosed`).
* `ProbabilityTheory.tendstoInMeasure_of_tendstoInDistribution_const` — convergence in
  distribution to a constant implies convergence in probability (pseudometric target, any
  filter).
* `ProbabilityTheory.tendstoInMeasure_sub_const_of_smul` — consistency: if `cn n ≠ 0`,
  `(cn n)⁻¹ → 0` and `cn n • (X n − a)` converges in distribution, then `X n → a` in probability.
* `ProbabilityTheory.tendstoInMeasure_remainder` — under the same hypotheses and
  `HasFDerivAt g L a`, the scaled first-order remainder `cn n • (g (X n) − g a − L (X n − a))`
  vanishes in probability.
* `ProbabilityTheory.tendstoInDistribution_deltaMethod` — **the delta method**: under the same
  hypotheses and `Measurable g`, `cn n • (g (X n) − g a)` converges in distribution to `L Z`.
* `ProbabilityTheory.tendstoInDistribution_deltaMethod_real` — the one-dimensional form, phrased
  with `HasDerivAt`, also assuming `Measurable g`.
* `ProbabilityTheory.tendstoInDistribution_deltaMethod_of_aemeasurable` — the delta method
  with `Measurable g` replaced by a.e.-measurability of each `cn n • (g (X n) − g a)`.
* `MeasureTheory.tendstoInMeasure_pi` — convergence in probability into `ι → ℝ`
  (`ι` finite, sequences indexed by `ℕ`) follows from coordinatewise convergence.
* `MeasureTheory.TendstoInMeasure.comp_continuousAt_const` — continuous mapping for convergence in
  measure to a constant: a map continuous at the constant carries convergence in measure through.

## Modeling decisions

* Random variables are functions on probability spaces `(Ω, μ)` (the sequence, one law for every
  index) and `(Ω', μ')` (the limit); convergence in distribution is mathlib's
  `TendstoInDistribution`, which includes a.e.-measurability of every term and of the limit.
* The scaling is an arbitrary real sequence `cn : ι → ℝ` with `cn n ≠ 0` and `(cn n)⁻¹ → 0`, not
  `√n`; the statistical application takes `cn n = √n`.
* `hgm : Measurable g` in the delta method is a side condition that makes every
  `cn n • (g (X n) − g a)` measurable, as `TendstoInDistribution` requires of the sequence;
  differentiability at the single point `a` does not supply it.
  `ProbabilityTheory.tendstoInDistribution_deltaMethod_of_aemeasurable` assumes that
  measurability of the sequence directly instead.
* Convergence in probability is mathlib's `TendstoInMeasure`, with distance measured by `edist`.

## Scope

* Only the converse for a *constant* limit is proved; convergence in distribution to a
  non-degenerate limit does not imply convergence in probability, and nothing here claims it.
* The consistency, remainder and delta-method statements need a countably generated filter and
  second-countable Borel normed spaces; the delta method assumes measurability (either `Measurable
  g` or a.e.-measurability of the sequence).
* Only the first-order delta method is given: when `L = 0` the limit `L Z` is the point mass at
  `0`, and no second-order version is proved.

## Implementation notes

* No tightness of the sequence is used: the only "large values are rare" fact is on the *limit*
  `Z`, by continuity from above of a finite measure, and the portmanteau inequality transfers it
  to the sequence.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Ch. 3.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, §2.

## Tags

delta method, convergence in distribution, convergence in probability, Slutsky
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics

open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Portmanteau, read on random variables -/

section Portmanteau

variable {ι E Ω Ω' : Type*} {l : Filter ι}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E]

/-- **Portmanteau for random variables.** If `X n → Z` in distribution then for every closed set
`F` the limsup of `μ (X n ⁻¹' F)` is at most `μ' (Z ⁻¹' F)`.

Mathlib states portmanteau for `MeasureTheory.ProbabilityMeasure`s; this is the reading a
random-variable argument wants. -/
theorem limsup_measure_preimage_closed_le
    {X : ι → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z (fun _ => μ) μ')
    {F : Set E} (hF : IsClosed F) :
    (l.limsup fun n => μ (X n ⁻¹' F)) ≤ μ' (Z ⁻¹' F) := by
  have key := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at key
  have h1 : ∀ n, (μ.map (X n)) F = μ (X n ⁻¹' F) := fun n =>
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF.measurableSet
  have h2 : (μ'.map Z) F = μ' (Z ⁻¹' F) :=
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet
  simpa only [h1, h2] using key

end Portmanteau

/-! ### Convergence in distribution to a constant -/

section Const

variable {ι E Ω Ω' : Type*} {l : Filter ι}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Convergence in distribution to a constant implies convergence in probability.** This
partial converse of "convergence in probability implies convergence in distribution" holds
because the limit law is a point mass, so the closed set `{x | ε ≤ edist x c}` is null for it.

No countable generation of the filter and no completeness or second countability of the target is
required. -/
theorem tendstoInMeasure_of_tendstoInDistribution_const
    {X : ι → Ω → E} {c : E}
    (h : TendstoInDistribution X l (fun _ : Ω' => c) (fun _ => μ) μ') :
    TendstoInMeasure μ X l (fun _ => c) := by
  intro ε hε
  have hcont : Continuous fun x : E => edist x c := continuous_id.edist continuous_const
  have hF : IsClosed {x : E | ε ≤ edist x c} := isClosed_le continuous_const hcont
  have hlim := limsup_measure_preimage_closed_le h hF
  have hz : ((fun _ : Ω' => c) ⁻¹' {x : E | ε ≤ edist x c}) = (∅ : Set Ω') := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, edist_self, Set.mem_empty_iff_false, iff_false,
      not_le]
    exact hε
  rw [hz, measure_empty] at hlim
  exact tendsto_of_le_liminf_of_limsup_le zero_le hlim

end Const

/-! ### Consistency -/

section Consistency

variable {ι E Ω Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [l.IsCountablyGenerated] [IsProbabilityMeasure μ] in
/-- A deterministic sequence converging to `0`, read as a sequence of constant random variables,
converges to `0` in probability. -/
theorem tendstoInMeasure_const_of_tendsto {cn : ι → ℝ}
    (hcinv : Tendsto (fun n => (cn n)⁻¹) l (𝓝 (0 : ℝ))) :
    TendstoInMeasure μ (fun n (_ : Ω) => (cn n)⁻¹) l (fun _ => (0 : ℝ)) := by
  intro ε hε
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := l))
  have hev : ∀ᶠ n in l, edist ((cn n)⁻¹) (0 : ℝ) < ε := EMetric.tendsto_nhds.mp hcinv ε hε
  filter_upwards [hev] with n hn
  have : {x : Ω | ε ≤ edist ((cn n)⁻¹) (0 : ℝ)} = (∅ : Set Ω) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hn
  rw [this, measure_empty]

/-- **Consistency.** If the scaled deviations `c n • (X n − a)` converge in distribution and the
scaling is never zero and diverges, then `X n → a` in probability. This is the first half of the
Slutsky sandwich behind the delta method. -/
theorem tendstoInMeasure_sub_const_of_smul
    {X : ι → Ω → E} {Z : Ω' → E} {a : E} {cn : ι → ℝ}
    (hcne : ∀ n, cn n ≠ 0) (hcinv : Tendsto (fun n => (cn n)⁻¹) l (𝓝 (0 : ℝ)))
    (h : TendstoInDistribution (fun n ω => cn n • (X n ω - a)) l Z (fun _ => μ) μ') :
    TendstoInMeasure μ (fun n ω => X n ω - a) l (fun _ => (0 : E)) := by
  have hconst : TendstoInMeasure μ (fun n (_ : Ω) => (cn n)⁻¹) l (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_const_of_tendsto hcinv
  have hslut :=
    h.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : E × ℝ => p.2 • p.1)
      (by fun_prop) hconst (fun _ => aemeasurable_const)
  have hd : TendstoInDistribution (fun n ω => X n ω - a) l (fun _ : Ω' => (0 : E))
      (fun _ => μ) μ' := by
    refine hslut.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => by simp)
    simp only [smul_smul, inv_mul_cancel₀ (hcne n), one_smul]
  exact tendstoInMeasure_of_tendstoInDistribution_const hd

end Consistency

/-! ### The delta method -/

section Delta

variable {ι E F Ω Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
/-- The scaled first-order remainder of a map differentiable at `a` vanishes in probability along
any sequence whose scaled deviations `c n • (X n − a)` converge in distribution, where `c n ≠ 0` and
`(c n)⁻¹ → 0`. The inputs are the little-`o` estimate at `a`, consistency, and the portmanteau bound
on the limit's own tail. -/
theorem tendstoInMeasure_remainder
    {X : ι → Ω → E} {Z : Ω' → E} {a : E} {cn : ι → ℝ} {g : E → F} {L : E →L[ℝ] F}
    (hg : HasFDerivAt g L a) (hcne : ∀ n, cn n ≠ 0)
    (hcinv : Tendsto (fun n => (cn n)⁻¹) l (𝓝 (0 : ℝ)))
    (h : TendstoInDistribution (fun n ω => cn n • (X n ω - a)) l Z (fun _ => μ) μ') :
    TendstoInMeasure μ (fun n ω => cn n • (g (X n ω) - g a - L (X n ω - a))) l
      (fun _ => (0 : F)) := by
  have hcons := tendstoInMeasure_sub_const_of_smul hcne hcinv h
  -- the limit's own tail, from continuity from above of a finite measure
  set ν : Measure E := μ'.map Z with hν
  have hZm : AEMeasurable Z μ' := h.aemeasurable_limit
  have hνprob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZm
  have hclosed : ∀ K : ℝ, IsClosed {x : E | K ≤ ‖x‖} :=
    fun K => isClosed_le continuous_const continuous_norm
  have htail : Tendsto (fun k : ℕ => ν {x : E | ((k : ℝ) + 1) ≤ ‖x‖}) atTop (𝓝 0) := by
    have hanti : Antitone fun k : ℕ => {x : E | ((k : ℝ) + 1) ≤ ‖x‖} := by
      intro i j hij x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have : ((i : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
        have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
        linarith
      linarith
    have hempty : (⋂ k : ℕ, {x : E | ((k : ℝ) + 1) ≤ ‖x‖}) = (∅ : Set E) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      push Not
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, by linarith⟩
    have := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun k : ℕ => {x : E | ((k : ℝ) + 1) ≤ ‖x‖})
      (fun k => ((hclosed _).measurableSet).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at this
    exact this
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  have hτ2 : 0 < τ / 2 := ENNReal.half_pos hτ.ne'
  -- choose the cut level `K` for the limit's tail
  obtain ⟨k, hk⟩ := ((htail.eventually (gt_mem_nhds hτ2)).exists)
  set K : ℝ := (k : ℝ) + 1 with hK
  have hKpos : 0 < K := by positivity
  -- the little-o estimate at `a`, at slope `η / K`
  set ε : ℝ := η / K with hε
  have hεpos : 0 < ε := div_pos hη hKpos
  have hlo := hasFDerivAt_iff_isLittleO.mp hg
  have hbound : ∀ᶠ x in 𝓝 a, ‖g x - g a - L (x - a)‖ ≤ ε * ‖x - a‖ := hlo.def hεpos
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδpos, hδ⟩ := hbound
  -- the two events whose union covers the bad event
  have hincl : ∀ n : ι, {ω : Ω | η ≤ ‖cn n • (g (X n ω) - g a - L (X n ω - a)) - 0‖} ⊆
      {ω : Ω | δ ≤ ‖X n ω - a - 0‖} ∪ {ω : Ω | K ≤ ‖cn n • (X n ω - a)‖} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq, sub_zero] at hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, not_or, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hdist : dist (X n ω) a < δ := by rwa [dist_eq_norm]
    have hr := hδ hdist
    have hnorm : ‖cn n • (g (X n ω) - g a - L (X n ω - a))‖
        = |cn n| * ‖g (X n ω) - g a - L (X n ω - a)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hsm : ‖cn n • (X n ω - a)‖ = |cn n| * ‖X n ω - a‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have habs : 0 ≤ |cn n| := abs_nonneg _
    have hchain : ‖cn n • (g (X n ω) - g a - L (X n ω - a))‖ ≤ ε * ‖cn n • (X n ω - a)‖ := by
      rw [hnorm, hsm]
      calc |cn n| * ‖g (X n ω) - g a - L (X n ω - a)‖
          ≤ |cn n| * (ε * ‖X n ω - a‖) := mul_le_mul_of_nonneg_left hr habs
        _ = ε * (|cn n| * ‖X n ω - a‖) := by ring
    have hlt : ε * ‖cn n • (X n ω - a)‖ < ε * K := mul_lt_mul_of_pos_left h2 hεpos
    have hεK : ε * K = η := by
      rw [hε, div_mul_cancel₀ η hKpos.ne']
    linarith [hchain, hlt, hω]
  -- the first event is eventually small, by consistency
  have hA : ∀ᶠ n in l, μ {ω : Ω | δ ≤ ‖X n ω - a - 0‖} ≤ τ / 2 := by
    have := (tendstoInMeasure_iff_norm.mp hcons) δ hδpos
    exact ENNReal.tendsto_nhds_zero.mp this (τ / 2) hτ2
  -- the second event is eventually small, by portmanteau at the limit's tail
  have hB : ∀ᶠ n in l, μ {ω : Ω | K ≤ ‖cn n • (X n ω - a)‖} ≤ τ / 2 := by
    have hlimsup := limsup_measure_preimage_closed_le h (hclosed K)
    have hZpre : μ' (Z ⁻¹' {x : E | K ≤ ‖x‖}) = ν {x : E | K ≤ ‖x‖} :=
      (Measure.map_apply_of_aemeasurable hZm ((hclosed K)).measurableSet).symm
    rw [hZpre] at hlimsup
    have hlt : (l.limsup fun n => μ ((fun ω => cn n • (X n ω - a)) ⁻¹' {x : E | K ≤ ‖x‖}))
        < τ / 2 := lt_of_le_of_lt hlimsup hk
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn using hn.le
  filter_upwards [hA, hB] with n hA' hB'
  calc μ {ω : Ω | η ≤ ‖cn n • (g (X n ω) - g a - L (X n ω - a)) - 0‖}
      ≤ μ ({ω : Ω | δ ≤ ‖X n ω - a - 0‖} ∪ {ω : Ω | K ≤ ‖cn n • (X n ω - a)‖}) :=
        measure_mono (hincl n)
    _ ≤ μ {ω : Ω | δ ≤ ‖X n ω - a - 0‖} + μ {ω : Ω | K ≤ ‖cn n • (X n ω - a)‖} :=
        measure_union_le _ _
    _ ≤ τ / 2 + τ / 2 := add_le_add hA' hB'
    _ = τ := ENNReal.add_halves τ

/-- **The delta method.** Along scales `c n ≠ 0` with `(c n)⁻¹ → 0`, and for `g` measurable: if the
scaled deviations `c n • (X n − a)` converge in distribution to `Z` and `g` is Fréchet
differentiable at `a` with derivative `L`, then `c n • (g (X n) − g a)` converges in distribution to
`L Z`. -/
theorem tendstoInDistribution_deltaMethod
    {X : ι → Ω → E} {Z : Ω' → E} {a : E} {cn : ι → ℝ} {g : E → F} {L : E →L[ℝ] F}
    (hg : HasFDerivAt g L a) (hgm : Measurable g) (hcne : ∀ n, cn n ≠ 0)
    (hcinv : Tendsto (fun n => (cn n)⁻¹) l (𝓝 (0 : ℝ)))
    (h : TendstoInDistribution (fun n ω => cn n • (X n ω - a)) l Z (fun _ => μ) μ') :
    TendstoInDistribution (fun n ω => cn n • (g (X n ω) - g a)) l (fun ω => L (Z ω))
      (fun _ => μ) μ' := by
  have hXm : ∀ n, AEMeasurable (X n) μ := by
    intro n
    have h1 := ((h.forall_aemeasurable n).const_smul (cn n)⁻¹).add_const a
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ (hcne n), one_smul, sub_add_cancel]
  have hV : TendstoInDistribution (fun n ω => L (cn n • (X n ω - a))) l (fun ω => L (Z ω))
      (fun _ => μ) μ' := h.continuous_comp L.continuous
  have hrem := tendstoInMeasure_remainder hg hcne hcinv h
  have hYm : ∀ n, AEMeasurable (fun ω => cn n • (g (X n ω) - g a)) μ := fun n =>
    ((hgm.comp_aemeasurable (hXm n)).sub aemeasurable_const).const_smul (cn n)
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => L (cn n • (X n ω - a)))
    (fun n ω => cn n • (g (X n ω) - g a)) (fun ω => L (Z ω)) hV ?_ hYm
  have hfun : ((fun n ω => cn n • (g (X n ω) - g a)) - fun n ω => L (cn n • (X n ω - a)))
      = fun n ω => cn n • (g (X n ω) - g a - L (X n ω - a)) := by
    funext n ω
    change cn n • (g (X n ω) - g a) - L (cn n • (X n ω - a))
        = cn n • (g (X n ω) - g a - L (X n ω - a))
    rw [map_smul, ← smul_sub]
  rw [hfun]
  exact hrem

end Delta

/-! ### The one-dimensional delta method -/

section DeltaReal

variable {ι Ω Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- **The delta method on the line.** If `c n · (X n − a)` converges in distribution to `Z` and
`g : ℝ → ℝ` is differentiable at `a` with derivative `g'`, then `c n · (g (X n) − g a)` converges in
distribution to `g' · Z`. This is the form used in statistics, with `c n = √n`. Here `g` is
measurable, `c n ≠ 0` and `(c n)⁻¹ → 0`. -/
theorem tendstoInDistribution_deltaMethod_real
    {X : ι → Ω → ℝ} {Z : Ω' → ℝ} {a : ℝ} {cn : ι → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' a) (hgm : Measurable g) (hcne : ∀ n, cn n ≠ 0)
    (hcinv : Tendsto (fun n => (cn n)⁻¹) l (𝓝 (0 : ℝ)))
    (h : TendstoInDistribution (fun n ω => cn n * (X n ω - a)) l Z (fun _ => μ) μ') :
    TendstoInDistribution (fun n ω => cn n * (g (X n ω) - g a)) l (fun ω => g' * Z ω)
      (fun _ => μ) μ' := by
  have hsmul : ∀ r x : ℝ, r • x = r * x := fun r x => smul_eq_mul r x
  have h' : TendstoInDistribution (fun n ω => cn n • (X n ω - a)) l Z (fun _ => μ) μ' := by
    simpa only [hsmul] using h
  have hfd : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') a :=
    hasDerivAt_iff_hasFDerivAt.mp hg
  have hdm := tendstoInDistribution_deltaMethod hfd hgm hcne hcinv h'
  refine hdm.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
    (Filter.Eventually.of_forall fun ω => ?_)
  · exact (hsmul _ _).symm
  · simp [mul_comm]

end DeltaReal

end ProbabilityTheory

namespace ProbabilityTheory

open Topology in
open scoped BigOperators in
/-- **Convergence in probability is coordinatewise** for functions into a finite product of real
lines. -/
theorem _root_.MeasureTheory.tendstoInMeasure_pi {Ω : Type*} [MeasurableSpace Ω] {P :
    MeasureTheory.Measure Ω}
    {ι : Type*} [Fintype ι] {f : ℕ → Ω → ι → ℝ} {g : Ω → ι → ℝ}
    (h : ∀ (k : ι), MeasureTheory.TendstoInMeasure P (fun n ω ↦ f n ω k) Filter.atTop
      fun ω ↦ g ω k) :
    MeasureTheory.TendstoInMeasure P f Filter.atTop g := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ edist (f n ω) (g ω)} ⊆ ⋃ k, {ω | ε ≤ edist (f n ω k) (g ω k)} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq, edist_pi_def] at hω
    obtain ⟨k, -, hk⟩ := (Finset.le_sup_iff (bot_lt_iff_ne_bot.mpr hε.ne')).mp hω
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hsum : Tendsto (fun n => ∑ k, P {ω | ε ≤ edist (f n ω k) (g ω k)}) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι))]
    exact tendsto_finsetSum _ fun k _ => h k ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  exact (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)

open Topology in
open scoped Matrix in
/-- **The delta method, measurability on the sequence.** If the scaled deviations `c n • (X n − a)`
converge in distribution to `Z`, the map `g` is Fréchet differentiable at `a` with derivative `L`,
and every `c n • (g (X n) − g a)` is almost everywhere measurable, then `c n • (g (X n) − g a)`
converges in distribution to `L Z`. No measurability of `g` is needed. Here `c n ≠ 0` and
`(c n)⁻¹ → 0`. -/
theorem tendstoInDistribution_deltaMethod_of_aemeasurable {ι : Type*} {E : Type*} {F : Type*}
    {Ω : Type*} {Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] [MeasurableSpace Ω']
    {μ' : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure μ'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {X : ι → Ω → E} {Z : Ω' → E} {a : E} {cn : ι → ℝ} {g : E → F}
    {L : E →L[ℝ] F} (hg : HasFDerivAt g L a) (hcne : ∀ (n : ι), cn n ≠ (0 : ℝ))
    (hcinv : Filter.Tendsto (fun n ↦ (cn n)⁻¹) l (nhds (0 : ℝ)))
    (h : MeasureTheory.TendstoInDistribution (fun n ω ↦ cn n • (X n ω - a)) l Z (fun _ ↦ μ) μ')
    (hYm : ∀ (n : ι), AEMeasurable (fun ω ↦ cn n • (g (X n ω) - g a)) μ) :
    MeasureTheory.TendstoInDistribution (fun n ω ↦ cn n • (g (X n ω) - g a)) l (fun ω ↦ (L : E → F)
    (Z ω)) (fun _ ↦ μ) μ' := by
  have hV : TendstoInDistribution (fun n ω => L (cn n • (X n ω - a))) l (fun ω => L (Z ω))
      (fun _ => μ) μ' := h.continuous_comp L.continuous
  have hrem := tendstoInMeasure_remainder hg hcne hcinv h
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => L (cn n • (X n ω - a)))
    (fun n ω => cn n • (g (X n ω) - g a)) (fun ω => L (Z ω)) hV ?_ hYm
  have hfun : ((fun n ω => cn n • (g (X n ω) - g a)) - fun n ω => L (cn n • (X n ω - a)))
      = fun n ω => cn n • (g (X n ω) - g a - L (X n ω - a)) := by
    funext n ω
    change cn n • (g (X n ω) - g a) - L (cn n • (X n ω - a))
        = cn n • (g (X n ω) - g a - L (X n ω - a))
    rw [map_smul, ← smul_sub]
  rw [hfun]
  exact hrem

end ProbabilityTheory

namespace MeasureTheory.TendstoInMeasure

open Topology in
/-- **Continuous mapping for convergence in measure to a constant.** If `f i` converges in measure
to the constant `c` and `g` is continuous at `c`, then `g ∘ f i` converges in measure to `g c`. Any
measure, any filter; no measurability is asked. -/
theorem comp_continuousAt_const {α : Type*} {ι : Type*} {E : Type*} {F : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {l : Filter ι} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {f : ι → α → E} {c : E} {g : E → F} (hg : ContinuousAt g c)
    (hf : MeasureTheory.TendstoInMeasure μ f l fun _ ↦ c) : MeasureTheory.TendstoInMeasure μ (fun i
    x ↦ g (f i x)) l fun _ ↦ g c := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := EMetric.continuousAt_iff.1 hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ => bot_le) fun i => measure_mono fun x hx => ?_
  by_contra h
  exact (not_lt.2 hx) (hδε (not_le.1 h))

end MeasureTheory.TendstoInMeasure
