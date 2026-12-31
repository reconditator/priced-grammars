/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
import PricedGrammars.Classical.InformationTheory.FiberChainRule

/-!
# Jeffrey's rule as the law of least relative entropy; the chain rule over a partition

Let `P` be a law on a countable set with measurable points and `cls` a map onto a set of classes
(a partition into the cells `cls⁻¹{c}`). The relative entropy of a finite measure `μ` from `P`
splits along the partition (the *chain rule*): it is the divergence of the class masses plus the
class-mass average of the relative entropies of the conditional laws within the classes.

When the classes are finitely many and `q` is a law on them that charges only classes of
positive `P`-mass, *Jeffrey's rule* updates `P` to the class law `q` by keeping `P`'s conditional
law within every class:

`μ*{τ} = q(c) · P{τ} / P(cls⁻¹{c})`, `c = cls τ`.

By the chain rule, every law `μ` with class law `q` exceeds `μ*` in relative entropy from `P` by
the `q`-average of the relative entropies of its conditional laws from `P`'s; so `μ*` is the
unique law of least relative entropy from `P` with class law `q`, and its relative entropy is
that of the class laws, `Σ_c q(c) ln(q(c)/P(cls⁻¹{c}))`.

## Main definitions

* `InformationTheory.jeffreyFactor P cls q` — the class factor `c ↦ q(c)/P(cls⁻¹{c})`.
* `InformationTheory.jeffreyUpdate P cls q` — Jeffrey's update, the law of
  `InformationTheory.jeffreyFactor` (`ClassInvariantLaw.factorLaw`).

## Main results

* `InformationTheory.discreteRelEntropy_eq_discDiv_add_tsum_cond` — **the chain rule of
  relative entropy over a partition**, for two finite measures and any map `cls`, in `[0, ∞]`:
  `KL(μ ‖ P) = KL(μ ∘ cls⁻¹ ‖ P ∘ cls⁻¹) + Σ_c μ(cls⁻¹{c})·KL(μ(· | cls⁻¹{c}) ‖ P(· | cls⁻¹{c}))`.
* `InformationTheory.tsum_klTerm_eq_klTerm_add_mul` — the same for one class, on nonnegative
  real tables with sums `M`, `Q`: the divergence is `klTerm M Q` plus `M` times the divergence of
  the normalised tables.

The results on Jeffrey's update take a finite measure `P` (a probability law where stated),
finitely many classes, and a class law `q` summing to one that vanishes on the classes of zero
`P`-mass.

* `InformationTheory.jeffreyUpdate_singleton` — the point masses `q(c)·P(cls⁻¹{c})⁻¹·P{τ}`.
* `InformationTheory.jeffreyUpdate_preimage_singleton` — the class law of the update is `q`;
  `InformationTheory.isProbabilityMeasure_jeffreyUpdate` — the update is a probability law.
* `InformationTheory.jeffreyUpdate_cond` — within every class charged by `q` the update has
  `P`'s conditional law.
* `InformationTheory.discreteRelEntropy_jeffreyUpdate` — for a probability law `P`, the relative
  entropy of the update from `P` is `Σ_c q(c) ln(q(c)/P(cls⁻¹{c}))` (finite);
  `InformationTheory.discreteRelEntropy_jeffreyUpdate_eq_discDiv` — it is the divergence of the
  class laws.
* `InformationTheory.discreteRelEntropy_eq_jeffreyUpdate_add` — **the excess**: every finite
  measure `μ` with class masses `q` has
  `KL(μ ‖ P) = KL(μ* ‖ P) + Σ_c q(c)·KL(μ(· | cls⁻¹{c}) ‖ P(· | cls⁻¹{c}))`.
* `InformationTheory.discreteRelEntropy_jeffreyUpdate_le` — **minimality** (probability law
  `P`): every finite measure `μ` with class masses `q` has `KL(μ* ‖ P) ≤ KL(μ ‖ P)`.
* `InformationTheory.eq_jeffreyUpdate_of_discreteRelEntropy_le` — **uniqueness** (probability
  law `P`): a finite measure with class masses `q` and `KL(μ ‖ P) ≤ KL(μ* ‖ P)` is the update.
* Auxiliary: `InformationTheory.jeffreyFactor_mul`,
  `InformationTheory.classNormalizer_jeffreyFactor` (the normaliser of the factor is `1`),
  `InformationTheory.sum_measure_preimage_singleton_eq_one`,
  `InformationTheory.tsum_ofReal_eq_top_of_not_summable`.

## Modeling decisions

* **The update is a class-factor law.** `jeffreyUpdate P cls q` is
  `ClassInvariantLaw.factorLaw P cls (jeffreyFactor P cls q)`, the law that rescales every outcome
  of class `c` by `q(c)/P(cls⁻¹{c})`; at the hypotheses its normaliser is `1`. The factor is read
  in `ℝ≥0`, with `x / 0 = 0` on a class of zero `P`-mass, where `q` vanishes.
* **Laws and classes.** The class law `q` is a function `κ → ℝ≥0` on a `Fintype` with
  `Σ_c q c = 1`; the competitors `μ` are finite measures with `μ(cls⁻¹{c}) = q c`, hence
  probability laws. No absolute continuity `μ ≪ P` is assumed: a competitor charging a point of
  zero `P`-mass is at relative entropy `⊤` and the inequality holds for it trivially.
* **The relative entropy** is `InformationTheory.discreteRelEntropy`, the divergence of the point
  masses in `[0, ∞]`; its value at the update is stated as `ENNReal.ofReal` of the finite real
  sum, with `0 · ln 0 = 0` (`Real.log 0 = 0`) on the classes `q` does not charge.
* **Conditional laws** are Mathlib's `ProbabilityTheory.cond`; on a class of zero mass the
  conditional is the zero measure, and the chain rule weighs its term by the class mass `0`
  (with `0 · ⊤ = 0`).
* **The chain rule needs no hypothesis** beyond finite measures: both sides are `⊤` together
  (a class charged by `μ` and not by `P`, or a divergent sum of conditional divergences).

## Scope

* The Jeffrey statements ask finitely many classes: with infinitely many, the value
  `Σ_c q(c) ln(q(c)/P(cls⁻¹{c}))` may diverge, and uniqueness is not claimed there. The chain rule
  itself holds for any set of classes.
* The hypothesis that `q` vanishes on the classes of zero `P`-mass cannot be dropped: otherwise
  no law with class law `q` is at finite relative entropy from `P`.
* The space is countable with measurable points; general measurable spaces are not treated.

## References

* R. C. Jeffrey, *The Logic of Decision*, McGraw-Hill, 1965, ch. 11.
* P. M. Williams, *Bayesian conditionalisation and the principle of minimum information*, British
  J. Philos. Sci. 31 (1980), 131–144.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §2.5
  (the chain rule of relative entropy).

## Tags

Jeffrey's rule, relative entropy, minimum discrimination information, partition, chain rule,
conditional law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InformationTheory

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **Jeffrey's class factor** `c ↦ q(c)/P(cls⁻¹{c})` in `ℝ≥0` (`0` on a class of zero
`P`-mass). -/
noncomputable def jeffreyFactor (P : Measure T) (cls : T → κ) (q : κ → ℝ≥0) (c : κ) : ℝ≥0 :=
  q c / (P (cls ⁻¹' {c})).toNNReal

/-- **Jeffrey's update** of a law `P` to the class law `q` on the partition by `cls`: the law
`q(c)·P{τ}/P(cls⁻¹{c})` at a point `τ` of class `c`, which keeps `P`'s conditional law within every
class that `q` charges (`InformationTheory.jeffreyUpdate_cond`). The formula and this property hold
for a finite `P`, finitely many classes and a `q` that sums to one and vanishes on the classes of
zero `P`-mass. -/
noncomputable def jeffreyUpdate (P : Measure T) (cls : T → κ) (q : κ → ℝ≥0) : Measure T :=
  ClassInvariantLaw.factorLaw P cls (jeffreyFactor P cls q)

omit [MeasurableSingletonClass T] [Countable T] in
/-- Jeffrey's factor times the class mass is the target class mass, when `q` vanishes on the classes
of zero `P`-mass. Here `P` is a finite measure. -/
theorem jeffreyFactor_mul (P : Measure T) [IsFiniteMeasure P] (cls : T → κ) (q : κ → ℝ≥0)
    (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0) (c : κ) :
    (jeffreyFactor P cls q c : ℝ≥0∞) * P (cls ⁻¹' {c}) = q c := by
  by_cases h0 : P (cls ⁻¹' {c}) = 0
  · rw [h0, mul_zero, hq c h0, ENNReal.coe_zero]
  · have hne : (P (cls ⁻¹' {c})).toNNReal ≠ 0 := by
      rw [Ne, ENNReal.toNNReal_eq_zero_iff]
      exact not_or.2 ⟨h0, measure_ne_top _ _⟩
    rw [jeffreyFactor, ENNReal.coe_div hne, ENNReal.coe_toNNReal (measure_ne_top _ _),
      ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]

/-- The normaliser of Jeffrey's factor is `1`. Here `P` is a finite measure, and `q` sums to one and
vanishes on the classes of zero `P`-mass. -/
theorem classNormalizer_jeffreyFactor [Fintype κ] (P : Measure T) [IsFiniteMeasure P]
    (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) :
    ClassInvariantLaw.classNormalizer P cls (jeffreyFactor P cls q) = 1 := by
  rw [ClassInvariantLaw.classNormalizer_eq,
    tsum_congr fun τ => mul_comm (jeffreyFactor P cls q (cls τ) : ℝ≥0∞) (P {τ}),
    ClassInvariantLaw.tsum_mul_comp_cls P cls (fun c => (jeffreyFactor P cls q c : ℝ≥0∞)),
    tsum_fintype, Finset.sum_congr rfl fun c _ => (mul_comm _ _).trans
      (jeffreyFactor_mul P cls q hq c)]
  rw [← ENNReal.ofNNReal_finsetSum, hq1, ENNReal.coe_one]

/-- **The point masses of Jeffrey's update**: `μ*{τ} = q(c)·P(cls⁻¹{c})⁻¹·P{τ}` at `c = cls τ`. Here
`P` is a finite measure, and `q` sums to one and vanishes on the classes of zero `P`-mass. -/
theorem jeffreyUpdate_singleton [Fintype κ] (P : Measure T) [IsFiniteMeasure P] (cls : T → κ)
    (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0) (hq1 : ∑ c, q c = 1) (τ : T) :
    jeffreyUpdate P cls q {τ} = q (cls τ) * (P (cls ⁻¹' {cls τ}))⁻¹ * P {τ} := by
  rw [jeffreyUpdate, ClassInvariantLaw.factorLaw_singleton,
    classNormalizer_jeffreyFactor P cls q hq hq1, inv_one, one_mul]
  by_cases h0 : P (cls ⁻¹' {cls τ}) = 0
  · rw [jeffreyFactor, hq _ h0]
    simp
  · have hne : (P (cls ⁻¹' {cls τ})).toNNReal ≠ 0 := by
      rw [Ne, ENNReal.toNNReal_eq_zero_iff]
      exact not_or.2 ⟨h0, measure_ne_top _ _⟩
    rw [jeffreyFactor, ENNReal.coe_div hne, ENNReal.coe_toNNReal (measure_ne_top _ _),
      div_eq_mul_inv]

/-- **The class law of Jeffrey's update is `q`.** Here `P` is a finite measure, and `q` sums to one
and vanishes on the classes of zero `P`-mass. -/
theorem jeffreyUpdate_preimage_singleton [Fintype κ] (P : Measure T) [IsFiniteMeasure P]
    (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) (c : κ) :
    jeffreyUpdate P cls q (cls ⁻¹' {c}) = q c := by
  rw [jeffreyUpdate, ClassInvariantLaw.factorLaw_preimage_singleton,
    classNormalizer_jeffreyFactor P cls q hq hq1, inv_one, one_mul, jeffreyFactor_mul P cls q hq]

/-- **Jeffrey's update is a probability law.** Here `P` is a finite measure, and `q` sums to one and
vanishes on the classes of zero `P`-mass. -/
theorem isProbabilityMeasure_jeffreyUpdate [Fintype κ] (P : Measure T) [IsFiniteMeasure P]
    (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) : IsProbabilityMeasure (jeffreyUpdate P cls q) := by
  have hZ := classNormalizer_jeffreyFactor P cls q hq hq1
  exact ClassInvariantLaw.isProbabilityMeasure_factorLaw P cls _ (by rw [hZ]; exact one_ne_zero)
    (by rw [hZ]; exact ENNReal.one_ne_top)

/-- **Jeffrey's update keeps `P`'s conditional law within every class it charges.** Here `P` is a
finite measure, and `q` sums to one and vanishes on the classes of zero `P`-mass. -/
theorem jeffreyUpdate_cond [Fintype κ] (P : Measure T) [IsFiniteMeasure P] (cls : T → κ)
    (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0) (hq1 : ∑ c, q c = 1) {c : κ}
    (hc : q c ≠ 0) : (jeffreyUpdate P cls q)[|cls ⁻¹' {c}] = P[|cls ⁻¹' {c}] := by
  have hP0 : P (cls ⁻¹' {c}) ≠ 0 := fun h => hc (hq c h)
  refine Measure.ext_of_singleton fun τ => ?_
  rw [cond_apply MeasurableSet.of_discrete, cond_apply MeasurableSet.of_discrete,
    jeffreyUpdate_preimage_singleton P cls q hq hq1]
  by_cases hτ : cls τ = c
  · have hsub : cls ⁻¹' {c} ∩ {τ} = {τ} :=
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ)
    rw [hsub, jeffreyUpdate_singleton P cls q hq hq1, hτ, ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top, one_mul]
  · have hemp : cls ⁻¹' {c} ∩ {τ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => by
        rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_singleton_iff] at hx
        exact hτ (hx.2 ▸ hx.1)
    rw [hemp, measure_empty, measure_empty, mul_zero, mul_zero]

/-- The class masses of a probability law sum to one. -/
theorem sum_measure_preimage_singleton_eq_one [Fintype κ] (P : Measure T)
    [IsProbabilityMeasure P] (cls : T → κ) : ∑ c, P (cls ⁻¹' {c}) = 1 := by
  have h := ClassInvariantLaw.tsum_mul_comp_cls P cls (fun _ => 1)
  simp only [mul_one] at h
  have hf : ∑' c, P (cls ⁻¹' {c}) = ∑ c, P (cls ⁻¹' {c}) := tsum_fintype _
  rw [← hf, ← h, tsum_measure_singleton, measure_univ]

/-- **The relative entropy of Jeffrey's update is the divergence of the class laws**,
`KL(μ* ‖ P) = KL(q ‖ P ∘ cls⁻¹)`. Here `P` is a finite measure, and `q` sums to one and vanishes on
the classes of zero `P`-mass. -/
theorem discreteRelEntropy_jeffreyUpdate_eq_discDiv [Fintype κ] (P : Measure T)
    [IsFiniteMeasure P] (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) :
    discreteRelEntropy (jeffreyUpdate P cls q) P =
      discDiv (fun c => (q c : ℝ≥0∞)) (fun c => P (cls ⁻¹' {c})) := by
  refine (ClassInvariantLaw.discreteRelEntropy_factorLaw P cls (jeffreyFactor P cls q)).trans ?_
  congr 1
  funext c
  exact jeffreyUpdate_preimage_singleton P cls q hq hq1 c

/-- **The relative entropy of Jeffrey's update is that of the class laws**:
`KL(μ* ‖ P) = Σ_c q(c) ln(q(c)/P(cls⁻¹{c}))`, a finite number. Here `P` is a probability law, and
`q` sums to one and vanishes on the classes of zero `P`-mass. -/
theorem discreteRelEntropy_jeffreyUpdate [Fintype κ] (P : Measure T) [IsProbabilityMeasure P]
    (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) :
    discreteRelEntropy (jeffreyUpdate P cls q) P =
      ENNReal.ofReal (∑ c, (q c : ℝ) * Real.log (q c / (P (cls ⁻¹' {c})).toReal)) := by
  rw [discreteRelEntropy_jeffreyUpdate_eq_discDiv P cls q hq hq1, discDiv, tsum_fintype]
  have hp1 : ∑ c, (P (cls ⁻¹' {c})).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun c _ => measure_ne_top _ _,
      sum_measure_preimage_singleton_eq_one P cls, ENNReal.toReal_one]
  simp only [ENNReal.coe_toReal]
  refine sum_klTerm_eq_ofReal_sum_mul_log (fun c => (q c).2) (fun c => ENNReal.toReal_nonneg)
    (fun c hc => ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)) ?_
  · rw [hq c h0, NNReal.coe_zero] at hc
    exact lt_irrefl _ hc
  · rw [hp1]
    exact_mod_cast hq1

/-- **Minimality of Jeffrey's update**: every finite measure `μ` with class masses `q` is at least
as far from `P` in relative entropy as the update. Here `P` is a probability law, and `q` sums to
one and vanishes on the classes of zero `P`-mass. -/
theorem discreteRelEntropy_jeffreyUpdate_le [Fintype κ] (P : Measure T) [IsProbabilityMeasure P]
    (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) (μ : Measure T) [IsFiniteMeasure μ]
    (hμ : ∀ c, μ (cls ⁻¹' {c}) = q c) :
    discreteRelEntropy (jeffreyUpdate P cls q) P ≤ discreteRelEntropy μ P := by
  rw [discreteRelEntropy_jeffreyUpdate_eq_discDiv P cls q hq hq1]
  have hμt : ∑' τ, μ {τ} ≠ ⊤ := by
    rw [tsum_measure_singleton]
    exact measure_ne_top _ _
  have hPt : ∑' τ, P {τ} ≠ ⊤ := by
    rw [tsum_measure_singleton]
    exact measure_ne_top _ _
  have h := discDiv_coverSum_le cls (fun τ => μ {τ}) (fun τ => P {τ}) hμt hPt
  have e1 : coverSum (fun τ => μ {τ}) cls = fun c => (q c : ℝ≥0∞) :=
    funext fun c => by rw [← measure_preimage_singleton_eq_coverSum, hμ]
  have e2 : coverSum (fun τ => P {τ}) cls = fun c => P (cls ⁻¹' {c}) :=
    funext fun c => (measure_preimage_singleton_eq_coverSum P cls c).symm
  rw [e1, e2] at h
  exact h

/-- **Uniqueness of Jeffrey's update**: a finite measure `μ` with class masses `q` whose relative
entropy from `P` is at most that of the update is the update. Here `P` is a probability law, and `q`
sums to one and vanishes on the classes of zero `P`-mass. -/
theorem eq_jeffreyUpdate_of_discreteRelEntropy_le [Fintype κ] (P : Measure T)
    [IsProbabilityMeasure P] (cls : T → κ) (q : κ → ℝ≥0)
    (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0) (hq1 : ∑ c, q c = 1) (μ : Measure T)
    [IsFiniteMeasure μ] (hμ : ∀ c, μ (cls ⁻¹' {c}) = q c)
    (hle : discreteRelEntropy μ P ≤ discreteRelEntropy (jeffreyUpdate P cls q) P) :
    μ = jeffreyUpdate P cls q := by
  have hfin : discreteRelEntropy (jeffreyUpdate P cls q) P ≠ ⊤ := by
    rw [discreteRelEntropy_jeffreyUpdate P cls q hq hq1]
    exact ENNReal.ofReal_ne_top
  have hμfin : discreteRelEntropy μ P ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  have heq : discDiv (fun c => μ (cls ⁻¹' {c})) (fun c => P (cls ⁻¹' {c})) =
      discreteRelEntropy μ P := by
    have h1 : discDiv (fun c => μ (cls ⁻¹' {c})) (fun c => P (cls ⁻¹' {c})) =
        discreteRelEntropy (jeffreyUpdate P cls q) P := by
      rw [discreteRelEntropy_jeffreyUpdate_eq_discDiv P cls q hq hq1]
      simp_rw [hμ]
    rw [h1]
    exact le_antisymm (discreteRelEntropy_jeffreyUpdate_le P cls q hq hq1 μ hμ) hle
  have hcond := (discDiv_preimage_eq_iff_cond_eq cls μ P hμfin).1 heq
  refine Measure.ext_of_singleton fun τ => ?_
  rw [jeffreyUpdate_singleton P cls q hq hq1]
  have hsub : cls ⁻¹' {cls τ} ∩ {τ} = {τ} :=
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2 rfl)
  by_cases hqc : q (cls τ) = 0
  · have h0 : μ {τ} = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ {τ} ≤ μ (cls ⁻¹' {cls τ}) := measure_mono (Set.singleton_subset_iff.2 rfl)
        _ = 0 := by rw [hμ, hqc, ENNReal.coe_zero]
    rw [h0, hqc, ENNReal.coe_zero, zero_mul, zero_mul]
  · have hpos : 0 < μ (cls ⁻¹' {cls τ}) := by
      rw [hμ]
      exact ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hqc)
    have h1 : μ[|cls ⁻¹' {cls τ}] {τ} = (μ (cls ⁻¹' {cls τ}))⁻¹ * μ {τ} := by
      rw [cond_apply MeasurableSet.of_discrete, hsub]
    have h2 : P[|cls ⁻¹' {cls τ}] {τ} = (P (cls ⁻¹' {cls τ}))⁻¹ * P {τ} := by
      rw [cond_apply MeasurableSet.of_discrete, hsub]
    rw [hcond (cls τ) hpos, h2, hμ] at h1
    rw [mul_assoc, h1, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hqc)
      ENNReal.coe_ne_top, one_mul]

/-! ### The chain rule of relative entropy over a partition -/

/-- A real series of nonnegative terms that does not converge has the sum `⊤` in `ℝ≥0∞`. -/
theorem tsum_ofReal_eq_top_of_not_summable {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hnf : ¬ Summable f) : ∑' i, ENNReal.ofReal (f i) = ⊤ := by
  by_contra hne
  exact hnf ((ENNReal.summable_toReal hne).congr fun i => ENNReal.toReal_ofReal (hf i))

/-- **The chain rule of relative entropy for one class, on real tables.** For nonnegative tables
`x`, `y` with sums `M`, `Q`, the divergence of `x` from `y` is the divergence of the totals plus
`M` times the divergence of the normalised tables `x/M` from `y/Q`, in `[0, ∞]`. -/
theorem tsum_klTerm_eq_klTerm_add_mul {ι : Type*} {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) {M Q : ℝ} (hM : HasSum x M) (hQ : HasSum y Q) :
    ∑' i, klTerm (x i) (y i) =
      klTerm M Q + ENNReal.ofReal M * ∑' i, klTerm (x i / M) (y i / Q) := by
  have hM0 : 0 ≤ M := hM.nonneg hx
  have hQ0 : 0 ≤ Q := hQ.nonneg hy
  rcases hM0.eq_or_lt with hMz | hMp
  · -- the first table vanishes
    subst hMz
    have hx0 : ∀ i, x i = 0 := fun i => congrFun ((hasSum_zero_iff_of_nonneg hx).1 hM) i
    simp only [hx0, ENNReal.ofReal_zero, zero_mul, add_zero]
    rw [klTerm_of_nonpos le_rfl, tsum_congr fun i => klTerm_of_nonpos le_rfl,
      ← ENNReal.ofReal_tsum_of_nonneg hy hQ.summable, hQ.tsum_eq]
  rcases hQ0.eq_or_lt with hQz | hQp
  · -- the second table vanishes while the first does not
    subst hQz
    have hy0 : ∀ i, y i = 0 := fun i => congrFun ((hasSum_zero_iff_of_nonneg hy).1 hQ) i
    obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
      by_contra h
      push Not at h
      have hx0 : x = fun _ => 0 := funext fun i => le_antisymm (h i) (hx i)
      rw [hx0] at hM
      exact hMp.ne' (hM.unique hasSum_zero)
    rw [klTerm_of_pos_of_nonpos hMp le_rfl, top_add, ← top_le_iff]
    calc ⊤ = klTerm (x i) (y i) := by rw [hy0 i, klTerm_of_pos_of_nonpos hi le_rfl]
      _ ≤ ∑' j, klTerm (x j) (y j) := ENNReal.le_tsum i
  by_cases hbad : ∃ i, 0 < x i ∧ y i = 0
  · -- a point charged by `x` only: both sides are infinite
    obtain ⟨i, hi, hyi⟩ := hbad
    have hl : ∑' j, klTerm (x j) (y j) = ⊤ := by
      rw [← top_le_iff]
      calc ⊤ = klTerm (x i) (y i) := by rw [hyi, klTerm_of_pos_of_nonpos hi le_rfl]
        _ ≤ ∑' j, klTerm (x j) (y j) := ENNReal.le_tsum i
    have hr : ∑' j, klTerm (x j / M) (y j / Q) = ⊤ := by
      rw [← top_le_iff]
      calc ⊤ = klTerm (x i / M) (y i / Q) := by
            rw [hyi, zero_div, klTerm_of_pos_of_nonpos (div_pos hi hMp) le_rfl]
        _ ≤ ∑' j, klTerm (x j / M) (y j / Q) := ENNReal.le_tsum i
    rw [hl, hr, ENNReal.mul_top (ENNReal.ofReal_pos.2 hMp).ne', add_top]
  push Not at hbad
  have hxy : ∀ i, 0 < x i → 0 < y i := fun i hi =>
    lt_of_le_of_ne (hy i) (fun h => (hbad i hi) h.symm)
  set f : ι → ℝ := fun i => x i * Real.log (x i / y i) - x i + y i with hf
  set g : ι → ℝ := fun i => x i / M * Real.log (x i / M / (y i / Q)) - x i / M + y i / Q with hg
  set h : ι → ℝ := fun i => x i * Real.log (M / Q) + y i * (1 - M / Q) with hh
  have hfk : ∀ i, klTerm (x i) (y i) = ENNReal.ofReal (f i) ∧ 0 ≤ f i := fun i =>
    klTerm_eq_ofReal_of_pos_imp (hx i) (hy i) (hxy i)
  have hgk : ∀ i, klTerm (x i / M) (y i / Q) = ENNReal.ofReal (g i) ∧ 0 ≤ g i := fun i =>
    klTerm_eq_ofReal_of_pos_imp (div_nonneg (hx i) hM0) (div_nonneg (hy i) hQ0)
      fun hi => div_pos (hxy i ((div_pos_iff_of_pos_right hMp).1 hi)) hQp
  have hsplit : ∀ i, f i = M * g i + h i := by
    intro i
    rcases (hx i).eq_or_lt with h0 | h0
    · simp only [hf, hg, hh, ← h0, zero_div, zero_mul, sub_zero, zero_add]
      field_simp
      ring
    · have hyi := hxy i h0
      simp only [hf, hg, hh]
      rw [Real.log_div (div_pos h0 hMp).ne' (div_pos hyi hQp).ne',
        Real.log_div h0.ne' hMp.ne', Real.log_div hyi.ne' hQp.ne', Real.log_div h0.ne' hyi.ne',
        Real.log_div hMp.ne' hQp.ne']
      field_simp
      ring
  have hK : HasSum h (M * Real.log (M / Q) - M + Q) := by
    have := (hM.mul_right (Real.log (M / Q))).add (hQ.mul_right (1 - M / Q))
    have e : M * Real.log (M / Q) + Q * (1 - M / Q) = M * Real.log (M / Q) - M + Q := by
      field_simp
      ring
    rw [e] at this
    exact this
  rw [tsum_congr fun i => (hfk i).1, tsum_congr fun i => (hgk i).1, klTerm_eq_ofReal hM0 hQp]
  by_cases hgs : Summable g
  · have hfs : HasSum f (M * ∑' i, g i + (M * Real.log (M / Q) - M + Q)) :=
      ((hgs.hasSum.mul_left M).add hK).congr_fun fun i => (hsplit i)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hfk i).2) hfs.summable, hfs.tsum_eq,
      ← ENNReal.ofReal_tsum_of_nonneg (fun i => (hgk i).2) hgs,
      ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_add (klReal_nonneg hM0 hQp)
        (mul_nonneg hM0 (tsum_nonneg fun i => (hgk i).2)), add_comm]
  · have hfs : ¬ Summable f := fun hfs => hgs <|
      ((hfs.sub hK.summable).div_const M).congr fun i => by
        rw [hsplit i]
        field_simp
        ring
    rw [tsum_ofReal_eq_top_of_not_summable (fun i => (hfk i).2) hfs,
      tsum_ofReal_eq_top_of_not_summable (fun i => (hgk i).2) hgs,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hMp).ne', add_top]

/-- **The chain rule of relative entropy over a partition.** For two finite measures `μ`, `P` on
a countable set with measurable points and any map `cls`, the relative entropy of `μ` from `P` is
the divergence of the class masses plus the class-mass average of the relative entropies of the
conditional laws within the classes:
`KL(μ ‖ P) = KL(μ ∘ cls⁻¹ ‖ P ∘ cls⁻¹) + Σ_c μ(cls⁻¹{c})·KL(μ(· | cls⁻¹{c}) ‖ P(· | cls⁻¹{c}))`,
an identity in `[0, ∞]`. -/
theorem discreteRelEntropy_eq_discDiv_add_tsum_cond (cls : T → κ) (μ P : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure P] :
    discreteRelEntropy μ P =
      discDiv (fun c => μ (cls ⁻¹' {c})) (fun c => P (cls ⁻¹' {c})) +
        ∑' c, μ (cls ⁻¹' {c}) * discreteRelEntropy (μ[|cls ⁻¹' {c}]) (P[|cls ⁻¹' {c}]) := by
  have hsig : discreteRelEntropy μ P =
      ∑' c, ∑' τ : {x // cls x = c}, klTerm (μ {(τ : T)}).toReal (P {(τ : T)}).toReal := by
    rw [discreteRelEntropy_eq, discDiv, ← ENNReal.tsum_sigma'
      (fun p : (c : κ) × {x // cls x = c} => klTerm (μ {(p.2 : T)}).toReal (P {(p.2 : T)}).toReal)]
    exact (Equiv.tsum_eq (Equiv.sigmaFiberEquiv cls)
      fun τ => klTerm (μ {τ}).toReal (P {τ}).toReal).symm
  rw [hsig, discDiv, ← ENNReal.tsum_add]
  refine tsum_congr fun c => ?_
  -- the class `c` as a subtype, with the real point masses of the two measures on it
  have hmass : ∀ (ν : Measure T) [IsFiniteMeasure ν],
      HasSum (fun τ : {x // cls x = c} => (ν {(τ : T)}).toReal) (ν (cls ⁻¹' {c})).toReal := by
    intro ν _
    have hfin : ∑' τ : {x // cls x = c}, ν {(τ : T)} ≠ ⊤ := by
      rw [← ClassInvariantLaw.measure_preimage_singleton_eq_tsum]
      exact measure_ne_top _ _
    rw [ClassInvariantLaw.measure_preimage_singleton_eq_tsum, ENNReal.tsum_toReal_eq
      fun τ => ne_top_of_le_ne_top hfin (ENNReal.le_tsum τ)]
    exact (ENNReal.summable_toReal hfin).hasSum
  rw [tsum_klTerm_eq_klTerm_add_mul (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (hmass μ) (hmass P),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 2
  -- the relative entropy of the conditional laws is a sum over the class
  have hcond : ∀ (ν : Measure T) (τ : T), cls τ = c →
      ((ν[|cls ⁻¹' {c}]) {τ}).toReal = (ν {τ}).toReal / (ν (cls ⁻¹' {c})).toReal := by
    intro ν τ hτ
    have hs : cls ⁻¹' {c} ∩ {τ} = {τ} := Set.inter_eq_right.2
      (Set.singleton_subset_iff.2 (Set.mem_preimage.2 (Set.mem_singleton_iff.2 hτ)))
    rw [cond_apply MeasurableSet.of_discrete, hs, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_inv_mul]
  have hzero : ∀ (ν : Measure T) (τ : T), cls τ ≠ c → (ν[|cls ⁻¹' {c}]) {τ} = 0 := by
    intro ν τ hτ
    rw [cond_apply MeasurableSet.of_discrete]
    have : cls ⁻¹' {c} ∩ {τ} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_singleton_iff] at hx
      exact hτ (hx.2 ▸ hx.1)
    rw [this, measure_empty, mul_zero]
  rw [discreteRelEntropy_eq, discDiv]
  symm
  rw [← tsum_subtype_eq_of_support_subset (s := cls ⁻¹' {c})]
  · exact tsum_congr fun τ => by rw [hcond μ τ τ.2, hcond P τ τ.2]
  · intro τ hτ
    by_contra hc
    apply hτ
    beta_reduce
    rw [hzero μ τ hc, hzero P τ hc, ENNReal.toReal_zero]
    exact klTerm_self_eq_zero le_rfl

/-- **The excess over Jeffrey's update.** Every finite measure `μ` with class masses `q` exceeds the
update in relative entropy from `P` by the `q`-average of the relative entropies of its conditional
laws within the classes from `P`'s:
`KL(μ ‖ P) = KL(μ* ‖ P) + Σ_c q(c)·KL(μ(· | cls⁻¹{c}) ‖ P(· | cls⁻¹{c}))`. Here `P` is a finite
measure, and `q` sums to one and vanishes on the classes of zero `P`-mass. -/
theorem discreteRelEntropy_eq_jeffreyUpdate_add [Fintype κ] (P : Measure T)
    [IsFiniteMeasure P] (cls : T → κ) (q : κ → ℝ≥0) (hq : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0)
    (hq1 : ∑ c, q c = 1) (μ : Measure T) [IsFiniteMeasure μ]
    (hμ : ∀ c, μ (cls ⁻¹' {c}) = q c) :
    discreteRelEntropy μ P = discreteRelEntropy (jeffreyUpdate P cls q) P +
      ∑ c, (q c : ℝ≥0∞) * discreteRelEntropy (μ[|cls ⁻¹' {c}]) (P[|cls ⁻¹' {c}]) := by
  rw [discreteRelEntropy_eq_discDiv_add_tsum_cond cls μ P,
    discreteRelEntropy_jeffreyUpdate_eq_discDiv P cls q hq hq1, tsum_fintype]
  simp_rw [hμ]

end InformationTheory
