/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.ConfidenceBox
public import PricedGrammars.Estimation.CappedSampler
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.Probability.PrefixHoeffding

/-!
# The capped-protocol confidence box

The *combinatorial* half is `PricedGrammars.Estimation.CappedSampler`: when no draw is
rejected (`CappedSampler.NoRejection`) and each stream is read in order
(`CappedSampler.InOrder`), the batch's counts at a rule are the histogram of a
**prefix** of that rule's draw stream. The *bookkeeping* half is
`PricedGrammars.Classical.Probability.ConfidenceBox`: the spending schemes, the calibration
of the
radius, and the union kernel. This module proves the per-length Hoeffding bound that
connects them, and then assembles the box.

## Main definitions

* `numParameters` — the number of parameters the union bound is spread over.
* `streamAt`, `ind` — a rule's draw stream and the indicator of a production.
* `StreamSpace`, `streamLaw`, `canonicalDraw` — the canonical i.i.d. model that
  inhabits the coupling's hypotheses.

## Main results

The assembly runs in three steps.

1. `ProbabilityTheory.measure_abs_prefixAvg_sub_ge_le` — **Hoeffding at a fixed prefix length**,
   in `PricedGrammars.Classical.Probability.PrefixHoeffding`: for an i.i.d.
   `[0,1]`-valued stream of mean `q`, the prefix average deviates from `q` by `t` or more with
   probability at most `2 e^{−2 j t²}`.
2. `measure_exists_prefix_deviation_le` — **the uniform-in-length event.**
   Spending `δ·a_j/n_tot` at prefix length `j` and unioning over the `n_tot`
   parameters and all lengths costs `δ` in total, and the telescoped scheme's
   radius is exactly `h(j)`. The conclusion is uniform in `j`, which
   is why it may be read at a data-dependent `v_R` **however determined** — no
   optional-stopping argument is invoked or needed.
3. `measure_capped_deviation_le` — **the box.** Reading the uniform event at
   `j = v_R` through the coupling gives the confidence box for the capped protocol,
   for whatever law `P` the streams have: no termination, no subcriticality, no
   regularity, `ρ(M(P))` unrestricted.

`iIndepFun_canonicalDraw` and `measureReal_canonicalDraw` show that the canonical product
model `streamLaw` meets the coupling's hypotheses.

## Modeling decisions

* **Streams, not grammars.** Each rule `R` has a stream of draws `Y R k` from a fixed row
  `P R` over a finite production type `ι R`, and the streams are jointly independent. The row
  is the unknown that the estimator reads; nothing here constructs or changes it.
* **The protocol.** A batch is a `CappedSampler.Trace` that keeps every draw
  (`CappedSampler.NoRejection`) and reads each rule's stream in order (`CappedSampler.InOrder`);
  these two properties are the only facts used about the generator.
* **The radius** is `ProbabilityTheory.ConfidenceBox.radiusTel`, with the confidence `δ ∈ (0, 1]`
  spread over
  `numParameters`, the number of (rule, production) pairs.

## Scope

The box holds for any row `P`, subcritical or not, and says nothing about whether the
generator terminates. It needs joint independence of the streams and both protocol
properties; a sampler that discards draws or reads a stream out of order is not covered. Only
rules visited at least once are boxed. The radius is an upper bound on the deviation from
Hoeffding's inequality; no matching lower bound is claimed. The canonical product model shows
the hypotheses can be met.

## Implementation notes

Every hypothesis carried is either a hypothesis of the statement itself — no rejection,
in-order reading, the i.i.d. streams of the coupling — or a measurability side condition.
No `class` bundle is used.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963), 13–30

## Tags

Hoeffding inequality, confidence box, union bound, prefix average, i.i.d.
stream, capped sampler
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace PrefixDeviation

/-! ### The number of parameters -/

section Ntot

variable (V : Type*) [Fintype V] (ι : V → Type*) [∀ R, Fintype (ι R)]

/-- `n_tot`: the total number of productions across all rules. -/
noncomputable def numParameters : ℝ := (Fintype.card ((R : V) × ι R) : ℝ)

/-- There is at least one parameter. -/
theorem one_le_numParameters [Nonempty ((R : V) × ι R)] : (1 : ℝ) ≤ numParameters V ι := by
  rw [numParameters]
  exact_mod_cast Fintype.card_pos

end Ntot

/-! ### Step 1: Hoeffding at a fixed prefix length -/

section Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

end Hoeffding

/-! ### The telescoped spend, in `ℝ≥0∞` -/

/-- The cap-free spending scheme costs at most one in `ℝ≥0∞` as well — the form
the union kernel consumes. -/
theorem tsum_ofReal_telescopedSpend_le :
    ∑' j : ℕ, ENNReal.ofReal (ConfidenceBox.telescopedSpend j) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have hle : ∑ j ∈ s, ConfidenceBox.telescopedSpend j ≤ 1 := by
    have h1 : ∑ j ∈ s, ConfidenceBox.telescopedSpend j
        ≤ ∑ j ∈ Finset.range n, ConfidenceBox.telescopedSpend j :=
      Finset.sum_le_sum_of_subset_of_nonneg hn
        fun i _ _ => (ConfidenceBox.telescopedSpend_pos i).le
    have h2 := ConfidenceBox.sum_range_telescopedSpend n
    have h3 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  calc ∑ j ∈ s, ENNReal.ofReal (ConfidenceBox.telescopedSpend j)
      = ENNReal.ofReal (∑ j ∈ s, ConfidenceBox.telescopedSpend j) :=
        (ENNReal.ofReal_sum_of_nonneg
          fun i _ => (ConfidenceBox.telescopedSpend_pos i).le).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle
    _ = 1 := ENNReal.ofReal_one

/-! ### The streams and their indicators -/

section Streams

variable {Ω : Type*} {V : Type*} {ι : V → Type*}

/-- The `ω`-section of a family of draw streams: the stream family the
combinatorial coupling of `PricedGrammars.Estimation.CappedSampler` runs on. -/
def streamAt (Y : ∀ R, ℕ → Ω → ι R) (ω : Ω) : ∀ R, ℕ → ι R := fun R k => Y R k ω

variable [∀ R, DecidableEq (ι R)]

/-- The indicator of "the `k`-th draw at `R` is `p`". -/
noncomputable def ind (Y : ∀ R, ℕ → Ω → ι R) (R : V) (p : ι R) (k : ℕ) (ω : Ω) : ℝ :=
  if Y R k ω = p then 1 else 0

/-- The prefix frequency is the average of the indicators — the form in which
the Hoeffding bound reads it. -/
theorem prefixFreq_eq_avg (Y : ∀ R, ℕ → Ω → ι R) (R : V) (p : ι R) (j : ℕ) (ω : Ω) :
    CappedSampler.prefixFreq (streamAt Y ω) j R p
      = (∑ k ∈ Finset.range j, ind Y R p k ω) / (j : ℝ) := by
  rw [CappedSampler.prefixFreq, CappedSampler.prefixCount]
  simp [ind, streamAt, Finset.sum_boole]
  congr

end Streams

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {V : Type*} {ι : V → Type*} [∀ R, DecidableEq (ι R)]
variable [∀ R, MeasurableSpace (ι R)] [∀ R, MeasurableSingletonClass (ι R)]

omit [∀ R, DecidableEq (ι R)] in
/-- The event that a given draw takes a given value is measurable. -/
theorem measurableSet_draw {Y : ∀ R, ℕ → Ω → ι R} (hmeas : ∀ R k, Measurable (Y R k))
    (R : V) (k : ℕ) (p : ι R) : MeasurableSet {ω | Y R k ω = p} :=
  (hmeas R k) (measurableSet_singleton p)

omit [MeasurableSpace Ω] [∀ R, MeasurableSpace (ι R)] [∀ R, MeasurableSingletonClass (ι R)] in
/-- The indicator, written as an indicator function. -/
theorem ind_eq_indicator (Y : ∀ R, ℕ → Ω → ι R) (R : V) (p : ι R) (k : ℕ) :
    ind Y R p k = Set.indicator {ω | Y R k ω = p} 1 := by
  funext ω
  by_cases h : Y R k ω = p <;> simp [ind, h]

/-- The indicator is measurable when the draws are. -/
theorem measurable_ind {Y : ∀ R, ℕ → Ω → ι R} (hmeas : ∀ R k, Measurable (Y R k))
    (R : V) (p : ι R) (k : ℕ) : Measurable (ind Y R p k) := by
  rw [ind_eq_indicator]
  exact measurable_const.indicator (measurableSet_draw hmeas R k p)

/-- The indicator of a production has its probability `P R p` for its mean, when every draw at a
rule `R` has the point probabilities `P R`. -/
theorem integral_ind {Y : ∀ R, ℕ → Ω → ι R} {P : ∀ R, ι R → ℝ}
    (hmeas : ∀ R k, Measurable (Y R k))
    (hlaw : ∀ R k p, μ.real {ω | Y R k ω = p} = P R p) (R : V) (p : ι R) (k : ℕ) :
    μ[ind Y R p k] = P R p := by
  rw [ind_eq_indicator, integral_indicator_one (measurableSet_draw hmeas R k p), hlaw R k p]

omit [MeasurableSpace Ω] [∀ R, MeasurableSpace (ι R)] [∀ R, MeasurableSingletonClass (ι R)] in
/-- The indicator lies in `[0,1]`. -/
theorem ind_mem_Icc (Y : ∀ R, ℕ → Ω → ι R) (R : V) (p : ι R) (k : ℕ) (ω : Ω) :
    ind Y R p k ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : Y R k ω = p <;> simp [ind, h]

/-- The indicator family at one parameter is independent across prefix
positions, inherited from the independence of the draws. -/
theorem iIndepFun_ind {Y : ∀ R, ℕ → Ω → ι R}
    (hindep : iIndepFun (fun rk : V × ℕ => fun ω => Y rk.1 rk.2 ω) μ)
    (R : V) (p : ι R) : iIndepFun (fun k => ind Y R p k) μ := by
  have hinj : Function.Injective fun k : ℕ => (R, k) := by
    intro a b hab
    simpa using congrArg Prod.snd hab
  have hrow := hindep.precomp hinj
  have hite : Measurable fun x : ι R => if x = p then (1 : ℝ) else 0 := by
    have : (fun x : ι R => if x = p then (1 : ℝ) else 0)
        = Set.indicator {x : ι R | x = p} 1 := by
      funext x
      by_cases h : x = p <;> simp [h]
    rw [this]
    exact measurable_const.indicator (by simp)
  exact hrow.comp (fun _ : ℕ => fun x : ι R => if x = p then (1 : ℝ) else 0) fun _ => hite

end Measurability

/-! ### Step 2: the uniform-in-length event -/

section Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {V : Type*} [Fintype V] {ι : V → Type*}
variable [∀ R, Fintype (ι R)] [∀ R, DecidableEq (ι R)]
variable [∀ R, MeasurableSpace (ι R)] [∀ R, MeasurableSingletonClass (ι R)]
variable [Nonempty ((R : V) × ι R)]

/-- **The uniform-in-length deviation event.** With probability at least `1 − δ`, every parameter's
prefix frequency sits within the telescoped radius of its target **at every prefix length
simultaneously**. Because the statement is uniform in the length it may be read at a data-dependent
visit count however determined: `v_R` is a functional of all the streams jointly and need not be a
stopping time for `R`'s stream alone, and no optional-stopping argument is invoked or needed. Here
the draws are jointly independent over all rules and positions, every draw at a rule `R` has the
point probabilities `P R`, and `0 < δ ≤ 1`. -/
theorem measure_exists_prefix_deviation_le {Y : ∀ R, ℕ → Ω → ι R} {P : ∀ R, ι R → ℝ}
    (hindep : iIndepFun (fun rk : V × ℕ => fun ω => Y rk.1 rk.2 ω) μ)
    (hmeas : ∀ R k, Measurable (Y R k))
    (hlaw : ∀ R k p, μ.real {ω | Y R k ω = p} = P R p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    μ {ω | ∃ (R : V) (p : ι R) (j : ℕ), 0 < j ∧
        ConfidenceBox.radiusTel (numParameters V ι) δ j
          < |CappedSampler.prefixFreq (streamAt Y ω) j R p - P R p|}
      ≤ ENNReal.ofReal δ := by
  classical
  have hn1 : (1 : ℝ) ≤ numParameters V ι := one_le_numParameters V ι
  have hn0 : (0 : ℝ) < numParameters V ι := lt_of_lt_of_le zero_lt_one hn1
  have hcharge : ∀ (q : (R : V) × ι R) (j : ℕ),
      μ {ω | ConfidenceBox.radiusTel (numParameters V ι) δ (j + 1)
          ≤ |CappedSampler.prefixFreq (streamAt Y ω) (j + 1) q.1 q.2 - P q.1 q.2|}
        ≤ ENNReal.ofReal δ * ENNReal.ofReal (ConfidenceBox.telescopedSpend j)
          / (Fintype.card ((R : V) × ι R) : ℝ≥0∞) := by
    rintro ⟨R, p⟩ j
    have hjpos : 0 < j + 1 := Nat.succ_pos j
    have hspend : (0 : ℝ) < ConfidenceBox.telescopedSpend j :=
      ConfidenceBox.telescopedSpend_pos j
    have haj : ConfidenceBox.telescopedSpend j
        = 1 / ((((j + 1 : ℕ)) : ℝ) * ((((j + 1 : ℕ)) : ℝ) + 1)) := by
      rw [ConfidenceBox.telescopedSpend]
      push_cast
      ring_nf
    have hrad : ConfidenceBox.radiusOf (numParameters V ι) δ
          (ConfidenceBox.telescopedSpend j) (j + 1)
        = ConfidenceBox.radiusTel (numParameters V ι) δ (j + 1) := by
      rw [haj]
      exact ConfidenceBox.radiusOf_telescoped (ntot := numParameters V ι) (δ := δ)
        (j + 1)
    have hle : δ * ConfidenceBox.telescopedSpend j ≤ 2 * numParameters V ι := by
      have h1 : ConfidenceBox.telescopedSpend j ≤ 1 := by
        rw [ConfidenceBox.telescopedSpend, div_le_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    have hcal := ConfidenceBox.two_mul_exp_neg_radiusOf_eq_div (ntot := numParameters V ι) (δ := δ)
      (aj := ConfidenceBox.telescopedSpend j) (v := j + 1) hjpos hδ0 hspend hn0 hle
    rw [hrad] at hcal
    have hhoef := measure_abs_prefixAvg_sub_ge_le (μ := μ) (X := ind Y R p)
      (q := P R p) (iIndepFun_ind hindep R p)
      (fun k => (measurable_ind hmeas R p k).aemeasurable)
      (fun k => Filter.Eventually.of_forall fun ω => ind_mem_Icc Y R p k ω)
      (fun k => integral_ind hmeas hlaw R p k) hjpos
      (ConfidenceBox.radiusOf_nonneg (numParameters V ι) δ
        (ConfidenceBox.telescopedSpend j) (j + 1))
    rw [hrad] at hhoef
    have hset : {ω | ConfidenceBox.radiusTel (numParameters V ι) δ (j + 1)
          ≤ |CappedSampler.prefixFreq (streamAt Y ω) (j + 1) R p - P R p|}
        = {ω | ConfidenceBox.radiusTel (numParameters V ι) δ (j + 1)
            ≤ |(∑ k ∈ Finset.range (j + 1), ind Y R p k ω) / (((j + 1 : ℕ)) : ℝ) - P R p|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, prefixFreq_eq_avg]
    rw [hset]
    refine hhoef.trans (le_of_eq ?_)
    rw [hcal]
    have hcard : ((Fintype.card ((R : V) × ι R) : ℝ≥0∞)) = ENNReal.ofReal (numParameters V ι) := by
      rw [numParameters, ENNReal.ofReal_natCast]
    rw [hcard, ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_mul hδ0.le]
  have hspendle : ∑' _q : (R : V) × ι R, ∑' j : ℕ,
      ENNReal.ofReal δ * ENNReal.ofReal (ConfidenceBox.telescopedSpend j)
        / (Fintype.card ((R : V) × ι R) : ℝ≥0∞) ≤ ENNReal.ofReal δ :=
    ConfidenceBox.tsum_spend_le (κ := (R : V) × ι R) (δ := ENNReal.ofReal δ)
      (fun j => ENNReal.ofReal (ConfidenceBox.telescopedSpend j)) tsum_ofReal_telescopedSpend_le
  have hunion := ConfidenceBox.measure_iUnion₂_le_of_spend (μ := μ) (D := ENNReal.ofReal δ)
    (fun (q : (R : V) × ι R) (j : ℕ) =>
      {ω | ConfidenceBox.radiusTel (numParameters V ι) δ (j + 1)
        ≤ |CappedSampler.prefixFreq (streamAt Y ω) (j + 1) q.1 q.2 - P q.1 q.2|})
    (fun _ j => ENNReal.ofReal δ * ENNReal.ofReal (ConfidenceBox.telescopedSpend j)
      / (Fintype.card ((R : V) × ι R) : ℝ≥0∞)) hcharge hspendle
  refine le_trans (measure_mono ?_) hunion
  rintro ω ⟨R, p, j, hj, hdev⟩
  refine Set.mem_iUnion.mpr ⟨⟨R, p⟩, Set.mem_iUnion.mpr ⟨j - 1, ?_⟩⟩
  have hj1 : j - 1 + 1 = j := Nat.succ_pred_eq_of_pos hj
  rw [Set.mem_ofPred_eq, hj1]
  exact hdev.le

end Uniform

/-! ### Step 3: the confidence box -/

section CappedDeviation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {V : Type*} [Fintype V] [DecidableEq V] {ι : V → Type*}
variable [∀ R, Fintype (ι R)] [∀ R, DecidableEq (ι R)]
variable [∀ R, MeasurableSpace (ι R)] [∀ R, MeasurableSingletonClass (ι R)]
variable [Nonempty ((R : V) × ι R)]

/-- **The capped-protocol confidence box.** Run the capped protocol on
streams of any law `P` — no termination, subcriticality, or regularity
hypothesis, and in particular `ρ(M(P))` unrestricted. Then with probability at
least `1 − δ`, simultaneously for every rule with `v_R ≥ 1` and every
production,

`|P̂(p|R) − P(p|R)| ≤ h_R = sqrt(ln(2 n_tot v_R (v_R+1)/δ)/(2 v_R))`,

the *same* radius as the visit-level box of `TreeSampleBox`.

The two protocol properties do all the work: no rejection and in-order reading are what turn the
batch's counts into a stream prefix, and nothing else about the generator is used. Here the draws
are jointly independent over all rules and positions, every draw at a rule `R` has the point
probabilities `P R`, the trace rejects nothing and reads in order, and `0 < δ ≤ 1`. -/
theorem measure_capped_deviation_le {Y : ∀ R, ℕ → Ω → ι R} {P : ∀ R, ι R → ℝ}
    (hindep : iIndepFun (fun rk : V × ℕ => fun ω => Y rk.1 rk.2 ω) μ)
    (hmeas : ∀ R k, Measurable (Y R k))
    (hlaw : ∀ R k p, μ.real {ω | Y R k ω = p} = P R p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (T : Ω → CappedSampler.Trace V)
    (hkeep : ∀ ω, CappedSampler.NoRejection (T ω))
    (horder : ∀ ω, CappedSampler.InOrder (T ω)) :
    μ {ω | ∃ (R : V) (p : ι R), 0 < CappedSampler.visits (T ω) R ∧
        ConfidenceBox.radiusTel (numParameters V ι) δ (CappedSampler.visits (T ω) R)
          < |CappedSampler.empFreq (streamAt Y ω) (T ω) R p - P R p|}
      ≤ ENNReal.ofReal δ := by
  refine le_trans (measure_mono ?_)
    (measure_exists_prefix_deviation_le hindep hmeas hlaw hδ0 hδ1)
  rintro ω ⟨R, p, hv, hdev⟩
  refine ⟨R, p, CappedSampler.visits (T ω) R, hv, ?_⟩
  rwa [CappedSampler.empFreq_eq_prefixFreq (hkeep ω) (horder ω)] at hdev

end CappedDeviation

/-! ### The coupling's streams exist: the canonical i.i.d. model

The box is stated for an arbitrary probability space carrying independent
per-rule streams with the environment's production law. That object has to be
*constructed* — the sampler is realised as a deterministic function of a family
of streams rather than having its laws identified after the fact — so the
hypotheses must be inhabited, not merely assumed. They are: the countable
product of the rules' own production distributions, one factor per (rule, prefix
index), satisfies all three. -/

section Canonical

variable {V : Type*} {ι : V → Type*} [∀ R, MeasurableSpace (ι R)]
variable [∀ R, MeasurableSingletonClass (ι R)]

/-- The canonical stream space of the coupling: one draw per rule and prefix
index. -/
abbrev StreamSpace (V : Type*) (ι : V → Type*) : Type _ := (rk : V × ℕ) → ι rk.1

/-- The canonical i.i.d. stream law: the product, over rules and prefix
indices, of the rule's own production distribution. -/
noncomputable def streamLaw (P : ∀ R, PMF (ι R)) : Measure (StreamSpace V ι) :=
  Measure.infinitePi fun rk : V × ℕ => (P rk.1).toMeasure

/-- The canonical stream law is a probability measure. -/
instance instIsProbabilityMeasureStreamLaw (P : ∀ R, PMF (ι R)) :
    IsProbabilityMeasure (streamLaw P) := by
  rw [streamLaw]
  infer_instance

/-- The canonical streams: the `k`-th draw at `R` is the `(R,k)` coordinate. -/
def canonicalDraw (R : V) (k : ℕ) : StreamSpace V ι → ι R := fun ω => ω (R, k)

omit [∀ R, MeasurableSingletonClass (ι R)] in
/-- Reading a coordinate is measurable. -/
theorem measurable_canonicalDraw (R : V) (k : ℕ) :
    Measurable (canonicalDraw (ι := ι) R k) := measurable_pi_apply _

omit [∀ R, MeasurableSingletonClass (ι R)] in
/-- **The canonical streams are independent** under the canonical stream law — across rules and
along each rule, which is what the coupling asks for. -/
theorem iIndepFun_canonicalDraw (P : ∀ R, PMF (ι R)) :
    iIndepFun (fun rk : V × ℕ => fun ω => canonicalDraw (ι := ι) rk.1 rk.2 ω)
      (streamLaw P) := by
  rw [streamLaw]
  exact iIndepFun_infinitePi (X := fun _ ω => ω) fun _ => measurable_id

/-- **The canonical streams have the rules' own production distributions**: under the canonical
stream law of `P`, every draw at a rule `R` is the production `p` with probability `P R p`. -/
theorem measureReal_canonicalDraw (P : ∀ R, PMF (ι R)) (R : V) (k : ℕ) (p : ι R) :
    (streamLaw P).real {ω | canonicalDraw (ι := ι) R k ω = p} = (P R p).toReal := by
  have hset : {ω : StreamSpace V ι | canonicalDraw (ι := ι) R k ω = p}
      = (fun ω : StreamSpace V ι => ω (R, k)) ⁻¹' {p} := rfl
  have hmap : (streamLaw P).map (fun ω : StreamSpace V ι => ω (R, k)) = (P R).toMeasure := by
    rw [streamLaw]
    exact Measure.infinitePi_map_eval _ (R, k)
  have hval : (streamLaw P) {ω : StreamSpace V ι | canonicalDraw (ι := ι) R k ω = p}
      = P R p := by
    rw [hset, ← PMF.toMeasure_apply_singleton (P R) p (measurableSet_singleton p), ← hmap,
      Measure.map_apply (measurable_pi_apply (R, k)) (measurableSet_singleton p)]
  rw [measureReal_def, hval]

end Canonical

end PrefixDeviation

end PricedGrammars
