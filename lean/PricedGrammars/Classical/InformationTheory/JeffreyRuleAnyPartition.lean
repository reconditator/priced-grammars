/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.InformationTheory.DiscretePinsker
import PricedGrammars.Classical.InformationTheory.FiberChainRule
import PricedGrammars.Classical.InformationTheory.JeffreyRule

/-!
# Jeffrey's rule over any partition; the divergence of two coins away from the reference

Let `P` be a law on a countable set with measurable points and `cls` a map onto any set of
classes, finite or infinite. Among the laws giving every class `cls⁻¹{c}` a prescribed mass
`q(c)`, the law of least relative entropy from `P` exists and is unique as soon as one law with
these masses is at finite relative entropy from `P`, and it keeps `P`'s conditional law within
every class it charges (Jeffrey's rule). The finite-class form, with its explicit value, is
`InformationTheory.discreteRelEntropy_jeffreyUpdate_le` and its neighbours.

The second part is about one coin: the relative entropy `t ln(t/p) + (1 − t) ln((1 − t)/(1 − p))` of
a coin of bias `t` from a coin of bias `p ∈ (0, 1)` grows as `t` moves away from `p`: at every `u`
between `p` and `t` it is at most its value at `t`, with equality only at `u = t`. Together with
Jeffrey's rule on a set and its complement this shows that a law moving only the mass of one set is
closest among the laws whose mass of that set lies at least as far from the reference's, on the same
side.

## Main results

* `InformationTheory.discDiv_preimage_le_discreteRelEntropy` — the divergence of the class masses
  is at most the relative entropy (finite measures, any classes).
* `InformationTheory.eq_of_preimage_eq_of_cond_eq` — two finite measures with the same class
  masses and the same conditional law within every class they charge are equal.
* `InformationTheory.cond_eq_of_discreteRelEntropy_le_discDiv` — a finite measure whose relative
  entropy from a finite `P` is at most the (finite) divergence of its class masses keeps `P`'s
  conditional law within every class it charges.
* `InformationTheory.jeffrey_closest_theory` — **Jeffrey's rule over any partition**: for a
  probability law `P` and class masses `q` in `[0, ∞]` such that some probability law with these
  masses is at finite relative entropy from `P`, there is exactly one probability law with these
  masses of least relative entropy from `P`, and every such least law has `P`'s conditional law
  within every class of nonzero prescribed mass.
* `InformationTheory.klTerm_add_klTerm_one_sub` — for `t ∈ [0, 1]` and `p ∈ (0, 1)` the two-coin
  integrand `klTerm t p + klTerm (1 − t) (1 − p)` is `ENNReal.ofReal` of
  `t ln(t/p) + (1 − t) ln((1 − t)/(1 − p))`.
* `InformationTheory.coinDiv_le_of_between` — for `p ∈ (0, 1)`, `t ∈ [0, 1]` and `u` between `p`
  and `t`, the coin divergence at `u` is at most that at `t`, and equal only at `u = t`.
* `InformationTheory.discreteRelEntropy_le_and_eq_of_le_coinDiv_of_between` — on any countable
  space: a probability law `M` whose relative entropy from `P` is at most the coin divergence of
  its mass `x` on a set `A` from `P(A) ∈ (0, 1)` is at least as close to `P` as any probability
  law `μ` with `x` between `P(A)` and `μ(A)`, and is the only one that close.

## Modeling decisions

* The relative entropy is `InformationTheory.discreteRelEntropy` in `[0, ∞]`; class masses are
  measures of the fibres `cls⁻¹{c}`, conditional laws Mathlib's `ProbabilityTheory.cond`.
* The prescribed masses `q` are values in `[0, ∞]` on an arbitrary index type; no finiteness of the
  classes and no summability is assumed. The finiteness hypothesis is that some probability law with
  masses `q` is at finite relative entropy from `P`: without it every such law is at `⊤` and the
  least law is not unique as soon as a class of nonzero prescribed mass has two points.
* The least law is built as the class-factor law `ClassInvariantLaw.factorLaw` of `P` at the factor
  `q(c)/P(cls⁻¹{c})`.
* The coin divergence is written in reals with Mathlib's conventions (`Real.log 0 = 0`,
  `x / 0 = 0`), which agree with `0 · ln 0 = 0` at `t ∈ {0, 1}`.

## Scope

* The space is countable with measurable points; general measurable spaces are not treated.
* `jeffrey_closest_theory` does not compute the least relative entropy; it is the divergence of the
  class masses (`ClassInvariantLaw.discreteRelEntropy_factorLaw`), which may be any value in
  `[0, ∞)`.
* The coin statement is the monotonicity used to minimise over an interval of biases; it is not a
  statement about the derivative.

## Tags

Jeffrey's rule, relative entropy, minimum discrimination information, partition, conditional law,
binary relative entropy
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InformationTheory

section Partition

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **The divergence of the class masses is at most the relative entropy**, for finite measures
and any map onto classes. -/
theorem discDiv_preimage_le_discreteRelEntropy (cls : T → κ) (μ P : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure P] :
    discDiv (fun c => μ (cls ⁻¹' {c})) (fun c => P (cls ⁻¹' {c})) ≤ discreteRelEntropy μ P := by
  rw [discreteRelEntropy_eq_discDiv_add_tsum_cond cls μ P]
  exact le_self_add

/-- **A finite measure is fixed by its class masses and its conditional laws**: two finite
measures with the same class masses and the same conditional law within every class of nonzero
mass are equal. -/
theorem eq_of_preimage_eq_of_cond_eq (cls : T → κ) {μ ν : Measure T} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hm : ∀ c, μ (cls ⁻¹' {c}) = ν (cls ⁻¹' {c}))
    (hc : ∀ c, μ (cls ⁻¹' {c}) ≠ 0 → μ[|cls ⁻¹' {c}] = ν[|cls ⁻¹' {c}]) : μ = ν := by
  refine Measure.ext_of_singleton fun τ => ?_
  have hsub : cls ⁻¹' {cls τ} ∩ {τ} = {τ} :=
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2 rfl)
  have hμ := cond_mul_eq_inter (MeasurableSet.of_discrete (s := cls ⁻¹' {cls τ})) {τ} μ
  have hν := cond_mul_eq_inter (MeasurableSet.of_discrete (s := cls ⁻¹' {cls τ})) {τ} ν
  rw [hsub] at hμ hν
  by_cases h0 : μ (cls ⁻¹' {cls τ}) = 0
  · rw [← hμ, ← hν, h0, ← hm, h0, mul_zero, mul_zero]
  · rw [← hμ, ← hν, hc _ h0, hm]

/-- **Equality with the class divergence fixes the conditional laws**: a finite measure `μ` with
class masses `q` whose relative entropy from a finite `P` is at most the divergence of `q` from
`P`'s class masses, that divergence being finite, has `P`'s conditional law within every class of
nonzero mass. -/
theorem cond_eq_of_discreteRelEntropy_le_discDiv (cls : T → κ) (P : Measure T) [IsFiniteMeasure P]
    (q : κ → ℝ≥0∞) (hD : discDiv q (fun c => P (cls ⁻¹' {c})) ≠ ⊤) (μ : Measure T)
    [IsFiniteMeasure μ] (hμ : ∀ c, μ (cls ⁻¹' {c}) = q c)
    (hle : discreteRelEntropy μ P ≤ discDiv q (fun c => P (cls ⁻¹' {c}))) {c : κ}
    (hc : q c ≠ 0) : μ[|cls ⁻¹' {c}] = P[|cls ⁻¹' {c}] := by
  have hq : (fun c => μ (cls ⁻¹' {c})) = q := funext hμ
  have hlow := discDiv_preimage_le_discreteRelEntropy cls μ P
  rw [hq] at hlow
  have heq : discDiv (fun c => μ (cls ⁻¹' {c})) (fun c => P (cls ⁻¹' {c})) =
      discreteRelEntropy μ P := by
    rw [hq]
    exact le_antisymm hlow hle
  refine (discDiv_preimage_eq_iff_cond_eq cls μ P (ne_top_of_le_ne_top hD hle)).1 heq c ?_
  rw [hμ]
  exact pos_iff_ne_zero.2 hc

/-- **Jeffrey's rule over any partition.** Let `P` be a probability law on a countable set with
measurable points, `cls` a map onto any set of classes and `q` class masses in `[0, ∞]`, such that
some probability law with class masses `q` is at finite relative entropy from `P`. Exactly one
probability law with class masses `q` has the least relative entropy from `P` among all of them,
and every probability law with class masses `q` of least relative entropy keeps `P`'s conditional
law within every class of nonzero mass. -/
theorem jeffrey_closest_theory (cls : T → κ) (P : Measure T) [IsProbabilityMeasure P]
    (q : κ → ℝ≥0∞)
    (hfin : ∃ μ : Measure T, IsProbabilityMeasure μ ∧ (∀ c, μ (cls ⁻¹' {c}) = q c) ∧
      discreteRelEntropy μ P ≠ ⊤) :
    (∃! μs : Measure T, IsProbabilityMeasure μs ∧ (∀ c, μs (cls ⁻¹' {c}) = q c) ∧
      ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ c, μ (cls ⁻¹' {c}) = q c) →
        discreteRelEntropy μs P ≤ discreteRelEntropy μ P) ∧
    ∀ μs : Measure T, IsProbabilityMeasure μs → (∀ c, μs (cls ⁻¹' {c}) = q c) →
      (∀ μ : Measure T, IsProbabilityMeasure μ → (∀ c, μ (cls ⁻¹' {c}) = q c) →
        discreteRelEntropy μs P ≤ discreteRelEntropy μ P) →
      ∀ c, q c ≠ 0 → μs[|cls ⁻¹' {c}] = P[|cls ⁻¹' {c}] := by
  obtain ⟨μ₀, hμ₀, hq₀, hfin₀⟩ := hfin
  have hq₀' : (fun c => μ₀ (cls ⁻¹' {c})) = q := funext hq₀
  have hD : discDiv q (fun c => P (cls ⁻¹' {c})) ≠ ⊤ := by
    have h := discDiv_preimage_le_discreteRelEntropy cls μ₀ P
    rw [hq₀'] at h
    exact ne_top_of_le_ne_top hfin₀ h
  have hqP : ∀ c, P (cls ⁻¹' {c}) = 0 → q c = 0 := by
    intro c hc
    by_contra hne
    exact hD (discDiv_eq_top_of_ne_zero_of_eq_zero _ _ c hne
      (hq₀ c ▸ measure_ne_top _ _) hc)
  set f : κ → ℝ≥0 := fun c => (q c / P (cls ⁻¹' {c})).toNNReal with hfdef
  have hf : ∀ c, (f c : ℝ≥0∞) * P (cls ⁻¹' {c}) = q c := by
    intro c
    by_cases h0 : P (cls ⁻¹' {c}) = 0
    · rw [h0, mul_zero, hqP c h0]
    · have hqt : q c ≠ ⊤ := hq₀ c ▸ measure_ne_top _ _
      rw [hfdef, ENNReal.coe_toNNReal (ENNReal.div_ne_top hqt h0),
        ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
  have hZ : ClassInvariantLaw.classNormalizer P cls f = 1 := by
    rw [ClassInvariantLaw.classNormalizer_eq,
      tsum_congr fun τ => mul_comm (f (cls τ) : ℝ≥0∞) (P {τ}),
      ClassInvariantLaw.tsum_mul_comp_cls P cls (fun c => (f c : ℝ≥0∞)),
      tsum_congr fun c => (mul_comm _ _).trans (hf c)]
    have h := ClassInvariantLaw.tsum_mul_comp_cls μ₀ cls (fun _ => 1)
    simp only [mul_one] at h
    rw [← tsum_congr hq₀, ← h, tsum_measure_singleton, measure_univ]
  set J := ClassInvariantLaw.factorLaw P cls f with hJdef
  have hJc : ∀ c, J (cls ⁻¹' {c}) = q c := by
    intro c
    rw [hJdef, ClassInvariantLaw.factorLaw_preimage_singleton, hZ, inv_one, one_mul, hf]
  have hJ : IsProbabilityMeasure J :=
    ClassInvariantLaw.isProbabilityMeasure_factorLaw P cls f (by rw [hZ]; exact one_ne_zero)
      (by rw [hZ]; exact ENNReal.one_ne_top)
  have hKJ : discreteRelEntropy J P = discDiv q (fun c => P (cls ⁻¹' {c})) := by
    rw [hJdef, ClassInvariantLaw.discreteRelEntropy_factorLaw, ← hJdef]
    congr 1
    exact funext hJc
  have hlow : ∀ μ : Measure T, IsProbabilityMeasure μ → (∀ c, μ (cls ⁻¹' {c}) = q c) →
      discreteRelEntropy J P ≤ discreteRelEntropy μ P := by
    intro μ _ hμ
    have h := discDiv_preimage_le_discreteRelEntropy cls μ P
    rw [funext hμ] at h
    rw [hKJ]
    exact h
  refine ⟨⟨J, ⟨hJ, hJc, hlow⟩, fun y ⟨_, hyc, hymin⟩ => ?_⟩, ?_⟩
  · have hle := (hymin J hJ hJc).trans hKJ.le
    refine eq_of_preimage_eq_of_cond_eq cls (fun c => (hyc c).trans (hJc c).symm)
      fun c h0 => ?_
    have hc0 : q c ≠ 0 := hyc c ▸ h0
    rw [cond_eq_of_discreteRelEntropy_le_discDiv cls P q hD y hyc hle hc0,
      cond_eq_of_discreteRelEntropy_le_discDiv cls P q hD J hJc hKJ.le hc0]
  · intro μs _ hc hmin c hc0
    exact cond_eq_of_discreteRelEntropy_le_discDiv cls P q hD μs hc
      ((hmin J hJ hJc).trans hKJ.le) hc0

end Partition

section Coin

/-- **The two-coin integrand in closed form**: for `t ∈ [0, 1]` and `p ∈ (0, 1)`,
`klTerm t p + klTerm (1 − t) (1 − p) = ofReal (t ln(t/p) + (1 − t) ln((1 − t)/(1 − p)))`. -/
theorem klTerm_add_klTerm_one_sub {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 < p)
    (hp1 : p < 1) :
    klTerm t p + klTerm (1 - t) (1 - p) =
      ENNReal.ofReal (t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p))) := by
  rw [klTerm_eq_ofReal ht0 hp0, klTerm_eq_ofReal (by linarith) (by linarith),
    ← ENNReal.ofReal_add (klReal_nonneg ht0 hp0) (klReal_nonneg (by linarith) (by linarith))]
  congr 1
  ring

/-- The coin divergence as a mixture of `klFun`, for `p ∈ (0, 1)`:
`t ln(t/p) + (1 − t) ln((1 − t)/(1 − p)) = p·klFun(t/p) + (1 − p)·klFun((1 − t)/(1 − p))`. -/
theorem coinDiv_eq_klFun {t p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p)) =
      p * klFun (t / p) + (1 - p) * klFun ((1 - t) / (1 - p)) := by
  have h1 : (1 - p) ≠ 0 := by linarith
  rw [klFun_apply, klFun_apply]
  field_simp
  ring

/-- **The coin divergence is nonnegative**: `t ln(t/p) + (1 − t) ln((1 − t)/(1 − p)) ≥ 0` for
`t ∈ [0, 1]` and `p ∈ (0, 1)`. -/
theorem coinDiv_nonneg {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p)) := by
  rw [coinDiv_eq_klFun hp0 hp1]
  exact add_nonneg (mul_nonneg hp0.le (klFun_nonneg (div_nonneg ht0 hp0.le)))
    (mul_nonneg (by linarith) (klFun_nonneg (div_nonneg (by linarith) (by linarith))))

/-- **The coin divergence grows away from the reference bias.** For `p ∈ (0, 1)`, `t ∈ [0, 1]` and
`u` between `p` and `t`, the relative entropy `u ln(u/p) + (1 − u) ln((1 − u)/(1 − p))` of a coin
of bias `u` from one of bias `p` is at most its value at `t`, and equal to it only at `u = t`. -/
theorem coinDiv_le_of_between {p t u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hu : min p t ≤ u ∧ u ≤ max p t) :
    u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)) ≤
        t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p)) ∧
      (u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)) =
          t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p)) → u = t) := by
  rw [coinDiv_eq_klFun hp0 hp1, coinDiv_eq_klFun hp0 hp1]
  have hq0 : 0 < 1 - p := by linarith
  set G : ℝ → ℝ := fun x => p * klFun (x / p) + (1 - p) * klFun ((1 - x) / (1 - p)) with hG
  change G u ≤ G t ∧ (G u = G t → u = t)
  have hGt : 0 ≤ G t := add_nonneg (mul_nonneg hp0.le (klFun_nonneg (div_nonneg ht0 hp0.le)))
    (mul_nonneg hq0.le (klFun_nonneg (div_nonneg (by linarith) hq0.le)))
  by_cases htp : t = p
  · subst htp
    have hut : u = t := le_antisymm (by simpa using hu.2) (by simpa using hu.1)
    subst hut
    exact ⟨le_rfl, fun _ => rfl⟩
  -- `u = λ p + (1 − λ) t` with `λ = (t − u)/(t − p) ∈ [0, 1]`
  have hden : t - p ≠ 0 := sub_ne_zero.2 htp
  set l : ℝ := (t - u) / (t - p) with hl
  have hl0 : 0 ≤ l ∧ l ≤ 1 := by
    rcases lt_or_gt_of_ne htp with h | h
    · rw [min_eq_right h.le, max_eq_left h.le] at hu
      have hneg : t - p < 0 := by linarith
      refine ⟨div_nonneg_of_nonpos (by linarith) hneg.le, ?_⟩
      rw [div_le_one_of_neg hneg]
      linarith
    · rw [min_eq_left h.le, max_eq_right h.le] at hu
      have hpos : 0 < t - p := by linarith
      refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
      rw [div_le_one hpos]
      linarith
  have hu_eq : u = l * p + (1 - l) * t := by
    rw [hl]
    field_simp
    ring
  have hconv : ∀ y : ℝ, 0 ≤ y → klFun (l * 1 + (1 - l) * y) ≤ (1 - l) * klFun y := by
    intro y hy
    have h : klFun (l • 1 + (1 - l) • y) ≤ l • klFun 1 + (1 - l) • klFun y :=
      convexOn_klFun.2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hy) hl0.1
        (by linarith [hl0.2]) (by ring)
    simp only [smul_eq_mul, klFun_one, mul_zero, zero_add] at h
    exact h
  have h1 : u / p = l * 1 + (1 - l) * (t / p) := by
    rw [hu_eq]
    field_simp
  have h2 : (1 - u) / (1 - p) = l * 1 + (1 - l) * ((1 - t) / (1 - p)) := by
    rw [hu_eq]
    field_simp
    ring
  have hGu : G u ≤ (1 - l) * G t := by
    simp only [hG]
    rw [h1, h2]
    have ha := hconv (t / p) (div_nonneg ht0 hp0.le)
    have hb := hconv ((1 - t) / (1 - p)) (div_nonneg (by linarith) hq0.le)
    nlinarith [mul_le_mul_of_nonneg_left ha hp0.le, mul_le_mul_of_nonneg_left hb hq0.le]
  refine ⟨hGu.trans (by nlinarith [hl0.1]), fun heq => ?_⟩
  have hlG : l * G t ≤ 0 := by nlinarith
  rcases mul_nonpos_iff.1 hlG with h | h
  · have hGt0 : G t = 0 := le_antisymm h.2 hGt
    have hb := mul_nonneg hq0.le (klFun_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)
      hq0.le))
    have ha := mul_nonneg hp0.le (klFun_nonneg (div_nonneg ht0 hp0.le))
    have hpk : p * klFun (t / p) = 0 := by
      simp only [hG] at hGt0
      linarith
    have hk1 := (klFun_eq_zero_iff (div_nonneg ht0 hp0.le)).1
      ((mul_eq_zero.1 hpk).resolve_left hp0.ne')
    rw [div_eq_one_iff_eq hp0.ne'] at hk1
    exact absurd hk1 htp
  · have hl00 : l = 0 := le_antisymm h.1 hl0.1
    rw [hu_eq, hl00]
    ring

end Coin

/-- **The law that moves only the mass of one set is the closest one.** Let `P` be a probability
law on a countable space, `A` a set of mass `p ∈ (0, 1)`, and `M` a probability law giving `A` the
mass `x` whose relative entropy from `P` is at most the coin divergence
`x ln(x/p) + (1 − x) ln((1 − x)/(1 − p))`. Then every probability law `μ` with `x` between `p` and
`μ(A)` is at least as far from `P` as `M` in relative entropy, and equals `M` when it is no
farther. -/
theorem discreteRelEntropy_le_and_eq_of_le_coinDiv_of_between
    {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    {P M : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure M] {A : Set T} {p x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hPA : P A = ENNReal.ofReal p) (hMA : M A = ENNReal.ofReal x)
    (hM : InformationTheory.discreteRelEntropy M P ≤
      ENNReal.ofReal (x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))))
    (μ : Measure T) [IsProbabilityMeasure μ]
    (hbet : min p (μ A).toReal ≤ x ∧ x ≤ max p (μ A).toReal) :
    InformationTheory.discreteRelEntropy M P ≤ InformationTheory.discreteRelEntropy μ P ∧
      (InformationTheory.discreteRelEntropy μ P ≤ InformationTheory.discreteRelEntropy M P →
        μ = M) := by
  have hAm : MeasurableSet A := MeasurableSet.of_discrete
  have ht0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  have ht1 : (μ A).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hx0 : 0 ≤ x := (le_min hp0.le ht0).trans hbet.1
  have hx1 : x ≤ 1 := hbet.2.trans (max_le hp1.le ht1)
  -- the law `μ` is at least the coin divergence at its mass on `A`
  have hl : ENNReal.ofReal ((μ A).toReal * Real.log ((μ A).toReal / p) +
      (1 - (μ A).toReal) * Real.log ((1 - (μ A).toReal) / (1 - p))) ≤
        InformationTheory.discreteRelEntropy μ P := by
    have h := InformationTheory.klTerm_add_klTerm_compl_le_discreteRelEntropy μ P A
    rw [prob_compl_eq_one_sub hAm, prob_compl_eq_one_sub hAm,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, hPA,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one,
      InformationTheory.klTerm_add_klTerm_one_sub ht0 ht1 hp0 hp1] at h
    exact h
  obtain ⟨hle, heq⟩ := InformationTheory.coinDiv_le_of_between hp0 hp1 ht0 ht1 hbet
  refine ⟨hM.trans ((ENNReal.ofReal_le_ofReal hle).trans hl), fun hμle => ?_⟩
  have hFt := (ENNReal.ofReal_le_ofReal_iff
    (InformationTheory.coinDiv_nonneg hx0 hx1 hp0 hp1)).1 (hl.trans (hμle.trans hM))
  have htx : x = (μ A).toReal := heq (le_antisymm hle hFt)
  have hμA' : μ A = M A := by rw [hMA, htx, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- the partition into `A` and its complement
  classical
  set c2 : T → Bool := fun τ => decide (τ ∈ A) with hc2
  have hc2t : c2 ⁻¹' {true} = A := by
    ext τ
    simp [hc2]
  have hc2f : c2 ⁻¹' {false} = Aᶜ := by
    ext τ
    simp [hc2]
  set q2 : Bool → ℝ≥0∞ := fun b => M (c2 ⁻¹' {b}) with hq2
  have hMc : ∀ b, M (c2 ⁻¹' {b}) = q2 b := fun b => rfl
  have hμc : ∀ b, μ (c2 ⁻¹' {b}) = q2 b := by
    rintro (_ | _)
    · rw [hq2]
      dsimp only
      rw [hc2f, prob_compl_eq_one_sub hAm, prob_compl_eq_one_sub hAm, hμA']
    · rw [hq2]
      dsimp only
      rw [hc2t, hμA']
  have hD : InformationTheory.discDiv q2 (fun b => P (c2 ⁻¹' {b})) =
      ENNReal.ofReal (x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))) := by
    rw [InformationTheory.discDiv, tsum_fintype, Fintype.sum_bool, hq2]
    dsimp only
    rw [hc2t, hc2f, prob_compl_eq_one_sub hAm, prob_compl_eq_one_sub hAm, hMA, hPA,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0, ← ENNReal.ofReal_sub _ hp0.le,
      ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    exact InformationTheory.klTerm_add_klTerm_one_sub hx0 hx1 hp0 hp1
  have hDne : InformationTheory.discDiv q2 (fun b => P (c2 ⁻¹' {b})) ≠ ⊤ := by
    rw [hD]
    exact ENNReal.ofReal_ne_top
  have hμle' : InformationTheory.discreteRelEntropy μ P ≤
      InformationTheory.discDiv q2 (fun b => P (c2 ⁻¹' {b})) := by
    rw [hD]
    exact hμle.trans hM
  have hMle' : InformationTheory.discreteRelEntropy M P ≤
      InformationTheory.discDiv q2 (fun b => P (c2 ⁻¹' {b})) := by
    rw [hD]
    exact hM
  refine InformationTheory.eq_of_preimage_eq_of_cond_eq c2
    (fun b => (hμc b).trans (hMc b).symm) fun b hb => ?_
  have hb' : q2 b ≠ 0 := hμc b ▸ hb
  rw [InformationTheory.cond_eq_of_discreteRelEntropy_le_discDiv c2 P q2 hDne μ hμc hμle' hb',
    InformationTheory.cond_eq_of_discreteRelEntropy_le_discDiv c2 P q2 hDne M hMc hMle' hb']

end InformationTheory
