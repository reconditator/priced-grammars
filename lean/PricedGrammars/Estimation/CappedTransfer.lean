/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.IdentDistrib
public import PricedGrammars.Estimation.PrefixDeviation
import Mathlib.Probability.StrongLaw
import PricedGrammars.Classical.InformationTheory.RelativeEntropy

/-!
# What transfers to the capped protocol

Under the capped sampling protocol of `CappedSampler` (a batch is a trace of rule expansions, each
reading the next entry of that rule's draw stream), the module proves the likelihood factorisation
in the counts, sufficiency of the counts, the maximum-likelihood property of the empirical
frequencies, and their consistency, under the no-rejection hypothesis `CappedSampler.NoRejection`
where a batch's draws are involved, and under in-order reading for the consistency of the estimator.

## Main definitions

* `logLik` — the batch log-likelihood of an assignment `P` written in visit counts and a
  frequency row `P̂`: `Σ_{R,p} v_R · P̂(p|R) · ln P(p|R)`.

## Main results

* `prod_draw_eq_prod_pow_count` — for a trace with no rejection, the product over the first
  `n ≤ length` consumed draws of any per-production factor `w` (values in a commutative
  monoid) equals `Π_q w q ^ (count of q up to n)`; with `w = P` this is the batch likelihood
  `Π_R Π_p P(p|R)^{count}`, with no truncation correction.
* `likelihood_eq_of_count_eq` — if the first trace has no rejection and two batches have equal
  counts, the first one's likelihood at every factor `w` is the product of the powers of `w` at the
  second one's counts: the counts are a sufficient statistic.
* `sum_mul_log_le`, `logLik_le` — for probability rows `P̂`, `P` with `P(p|R) ≠ 0` wherever
  `P̂(p|R) ≠ 0`, `logLik v P̂ P ≤ logLik v P̂ P̂` (Gibbs' inequality per rule, weighted by the
  visit counts): `P̂` maximises the log-likelihood among such rows.
* `tendsto_empFreq` — if every batch `T m` has no rejection and is in order, the prefix
  frequencies at `R` converge to `c`, and the visits at `R` tend to infinity, then the
  estimator `CappedSampler.empFreq` (the empirical frequencies of `CappedSampler`) at `R`
  converges to `c`.
* `tendsto_prefixFreq_ae` — on the canonical i.i.d. model `PrefixDeviation.streamLaw P`, the
  prefix frequencies of each production converge almost surely to `P(p|R)` (the strong law).

## Modeling decisions

* The environment's production rows `P R` and the frequency rows `P̂ R` are probability rows
  taken as given (`ProbabilityTheory.ConfidenceBox.IsRow`, or a `PMF` on the canonical model); `P̂`
  is read as
  the estimator when it is the batch's empirical frequencies `CappedSampler.empFreq`. The
  module measures and estimates these rows; it does not construct or install any row.
* `NoRejection` says every consumed draw is kept, so it enters the counts; this is what makes
  the likelihood factorise with no truncation correction — a consumed and discarded draw would
  enter the product over draws and not the counts.
* `logLik_le` is stated for an arbitrary frequency row `P̂`; the maximum-likelihood reading
  needs `P̂` to be the batch's empirical frequencies, and `P` to be supported where `P̂` is.
* Consistency is split in two: `tendsto_empFreq` is a deterministic composition along a
  sequence of batches; `tendsto_prefixFreq_ae` is the strong law on the canonical model.

## Scope

* Unbiasedness `𝔼[P̂] = P` is not claimed: the capped estimator is a ratio at a data-dependent
  stopping time. Uniform concentration for it is in `PrefixDeviation`.
* No central limit theorem, covariance, or efficiency statement for the estimator is made
  under this protocol.
* `logLik_le` shows `P̂` is a maximiser; uniqueness of the maximiser is not proved.
* The two consistency statements are not combined here into one almost-sure statement about
  `empFreq` along a random sequence of batches.

## Tags

capped protocol, likelihood, sufficient statistic, maximum likelihood,
consistency, Gibbs inequality
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal BigOperators Topology

namespace PricedGrammars

namespace CappedTransfer

open CappedSampler

/-! ### The likelihood -/

section Likelihood

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : V → Type*}
variable [∀ R, Fintype (ι R)] [∀ R, DecidableEq (ι R)]
variable {M : Type*} [CommMonoid M]

/-- **The capped-protocol likelihood, with no truncation correction.** For a trace with no
rejection, the product, over the batch's first `n` consumed draws, of any per-production
factor `w` is the product of `w`'s powers at the batch's **counts** up to `n`. Taking `w` to be
the assignment `P` reads: the batch's likelihood is `Π_R Π_p P(p|R)^{count}`.

The no-rejection hypothesis is what makes this an identity: a draw the sampler consumed and
then discarded would enter the left product and not the right. -/
theorem prod_draw_eq_prod_pow_count {T : Trace V} (hkeep : NoRejection T)
    (Y : ∀ R, ℕ → ι R) (w : ((R : V) × ι R) → M) {n : ℕ} (hn : n ≤ T.length) :
    ∏ t ∈ Finset.range n, w (draw Y T t)
      = ∏ q : (R : V) × ι R, (w q) ^ (countUpTo Y T n q.1 q.2) := by
  classical
  induction n with
  | zero => simp [countUpTo]
  | succ m ih =>
      have hm : m < T.length := lt_of_lt_of_le (Nat.lt_succ_self m) hn
      have ihm := ih (le_of_lt hm)
      have hstep : ∀ q : (R : V) × ι R,
          countUpTo Y T (m + 1) q.1 q.2
            = countUpTo Y T m q.1 q.2 + (if q = draw Y T m then 1 else 0) := by
        intro q
        rw [countUpTo_succ]
        congr 1
        by_cases h : q = draw Y T m
        · rw [if_pos h, if_pos ⟨hkeep m hm, h.symm⟩]
        · rw [if_neg h, if_neg fun hc => h hc.2.symm]
      have key : ∀ q : (R : V) × ι R,
          w q ^ countUpTo Y T (m + 1) q.1 q.2
            = (w q ^ countUpTo Y T m q.1 q.2) * (if q = draw Y T m then w q else 1) := by
        intro q
        rw [hstep q, pow_add]
        congr 1
        by_cases h : q = draw Y T m
        · rw [if_pos h, if_pos h, pow_one]
        · rw [if_neg h, if_neg h, pow_zero]
      calc ∏ t ∈ Finset.range (m + 1), w (draw Y T t)
          = (∏ t ∈ Finset.range m, w (draw Y T t)) * w (draw Y T m) :=
            Finset.prod_range_succ _ _
        _ = (∏ q : (R : V) × ι R, w q ^ countUpTo Y T m q.1 q.2) * w (draw Y T m) := by
            rw [ihm]
        _ = (∏ q : (R : V) × ι R, w q ^ countUpTo Y T m q.1 q.2)
              * ∏ q : (R : V) × ι R, (if q = draw Y T m then w q else 1) := by
            rw [Finset.prod_ite_eq' Finset.univ (draw Y T m) w, if_pos (Finset.mem_univ _)]
        _ = ∏ q : (R : V) × ι R,
              ((w q ^ countUpTo Y T m q.1 q.2) * (if q = draw Y T m then w q else 1)) :=
            Finset.prod_mul_distrib.symm
        _ = ∏ q : (R : V) × ι R, w q ^ countUpTo Y T (m + 1) q.1 q.2 :=
            Finset.prod_congr rfl fun q _ => (key q).symm

/-- **Sufficiency by factorisation.** For a batch with no rejection, the capped-protocol likelihood
depends on the batch only through the counts, and at every factor `w` it is the product of the
powers of `w` at the counts of any second batch with the same counts: the counts are a sufficient
statistic. -/
theorem likelihood_eq_of_count_eq {T T' : Trace V} (hkeep : NoRejection T)
    {Y Y' : ∀ R, ℕ → ι R}
    (hcount : ∀ (R : V) (p : ι R), count Y T R p = count Y' T' R p)
    (w : ((R : V) × ι R) → M) :
    ∏ t ∈ Finset.range T.length, w (draw Y T t)
      = ∏ q : (R : V) × ι R, (w q) ^ (count Y' T' q.1 q.2) := by
  rw [prod_draw_eq_prod_pow_count hkeep Y w le_rfl]
  exact Finset.prod_congr rfl fun q _ => by rw [← count, hcount q.1 q.2]

end Likelihood

/-! ### `P̂` is the maximum-likelihood estimator -/

section MLE

variable {V : Type*} {ι : V → Type*} [∀ R, Fintype (ι R)]

/-- **Gibbs' inequality, per rule.** A probability row's own log-score is at
least its log-score against any other probability row supported where it is. -/
theorem sum_mul_log_le (R : V) {Phat P : ∀ R, ι R → ℝ}
    (hhat : ConfidenceBox.IsRow (Phat R)) (hrow : ConfidenceBox.IsRow (P R))
    (hsupp : ∀ p, Phat R p ≠ 0 → P R p ≠ 0) :
    ∑ p : ι R, Phat R p * Real.log (P R p)
      ≤ ∑ p : ι R, Phat R p * Real.log (Phat R p) := by
  have hgibbs := InformationTheory.entropy_le_crossEntropy
    (τ := (Finset.univ : Finset (ι R))) (p := Phat R) (q := P R)
    (fun p _ => hhat.1 p) (fun p _ => hrow.1 p) hhat.2 (le_of_eq hrow.2)
    fun p _ => hsupp p
  rw [InformationTheory.entropy, InformationTheory.crossEntropy] at hgibbs
  have hE : ∑ p : ι R, Real.negMulLog (Phat R p)
      = -∑ p : ι R, Phat R p * Real.log (Phat R p) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [Real.negMulLog, neg_mul]
  have hC : ∑ p : ι R, -(Phat R p * Real.log (P R p))
      = -∑ p : ι R, Phat R p * Real.log (P R p) := by
    rw [← Finset.sum_neg_distrib]
  rw [hE, hC] at hgibbs
  linarith

variable [Fintype V]

/-- The batch log-likelihood of an assignment `P`, in the counts:
`Σ_{R,p} v_R · P̂(p|R) · ln P(p|R)`. JUNK VALUE: a production with `P(p|R) = 0` enters as `0`. -/
noncomputable def logLik (v : V → ℕ) (Phat P : ∀ R, ι R → ℝ) : ℝ :=
  ∑ R : V, (v R : ℝ) * ∑ p : ι R, Phat R p * Real.log (P R p)

/-- **`P̂` maximises the batch log-likelihood.** For probability rows `P̂`, among probability rows
`P` supported wherever `P̂` is, the log-likelihood is largest at `P = P̂`; with `P̂` the batch's
empirical frequencies this is the maximum-likelihood property of the capped estimator. -/
theorem logLik_le (v : V → ℕ) {Phat P : ∀ R, ι R → ℝ}
    (hhat : ∀ R, ConfidenceBox.IsRow (Phat R)) (hrow : ∀ R, ConfidenceBox.IsRow (P R))
    (hsupp : ∀ (R : V) (p : ι R), Phat R p ≠ 0 → P R p ≠ 0) :
    logLik v Phat P ≤ logLik v Phat Phat := by
  refine Finset.sum_le_sum fun R _ => ?_
  exact mul_le_mul_of_nonneg_left (sum_mul_log_le R (hhat R) (hrow R) (hsupp R))
    (Nat.cast_nonneg _)

end MLE

/-! ### Consistency -/

section Consistency

variable {V : Type*} [DecidableEq V] {ι : V → Type*} [∀ R, DecidableEq (ι R)]

/-- **Consistency, the composition step.** If the prefix frequencies of a production at a rule
converge to a limit, the environment's probability in use, and the visit counts of a sequence of
batches at that rule grow without bound, the capped estimator of that production converges to the
same limit. Here every batch has no rejection and reads in order. -/
theorem tendsto_empFreq {Y : ∀ R, ℕ → ι R} {T : ℕ → Trace V} {R : V} {p : ι R} {c : ℝ}
    (hkeep : ∀ m, NoRejection (T m)) (horder : ∀ m, InOrder (T m))
    (hfreq : Tendsto (fun j : ℕ => prefixFreq Y j R p) atTop (𝓝 c))
    (hv : Tendsto (fun m : ℕ => visits (T m) R) atTop atTop) :
    Tendsto (fun m : ℕ => empFreq Y (T m) R p) atTop (𝓝 c) := by
  have hcomp := hfreq.comp hv
  refine hcomp.congr fun m => ?_
  rw [Function.comp_apply, ← empFreq_eq_prefixFreq (hkeep m) (horder m)]

end Consistency

section StrongLaw

variable {V : Type*} {ι : V → Type*}
variable [∀ R, MeasurableSpace (ι R)] [∀ R, MeasurableSingletonClass (ι R)]

open PrefixDeviation

omit [∀ R, MeasurableSingletonClass (ι R)] in
/-- The canonical coordinate draws at one rule are identically distributed under the canonical
i.i.d. stream law. -/
theorem identDistrib_canonicalDraw (P : ∀ R, PMF (ι R)) (R : V) (i j : ℕ) :
    IdentDistrib (canonicalDraw (ι := ι) R i) (canonicalDraw (ι := ι) R j)
      (streamLaw P) (streamLaw P) where
  aemeasurable_fst := (measurable_canonicalDraw R i).aemeasurable
  aemeasurable_snd := (measurable_canonicalDraw R j).aemeasurable
  map_eq := by
    have hi : (streamLaw P).map (canonicalDraw (ι := ι) R i) = (P R).toMeasure := by
      rw [streamLaw]
      exact Measure.infinitePi_map_eval _ (R, i)
    have hj : (streamLaw P).map (canonicalDraw (ι := ι) R j) = (P R).toMeasure := by
      rw [streamLaw]
      exact Measure.infinitePi_map_eval _ (R, j)
    rw [hi, hj]

variable [∀ R, DecidableEq (ι R)]

/-- **Consistency, the strong law.** On the canonical i.i.d. model the prefix
frequencies converge almost surely to the environment's production
probabilities. -/
theorem tendsto_prefixFreq_ae (P : ∀ R, PMF (ι R)) (R : V) (p : ι R) :
    ∀ᵐ ω ∂(streamLaw P), Tendsto
      (fun j : ℕ => CappedSampler.prefixFreq (streamAt (canonicalDraw (ι := ι)) ω) j R p)
      atTop (𝓝 ((P R p).toReal)) := by
  have hmeasY : ∀ (S : V) (k : ℕ), Measurable (canonicalDraw (ι := ι) S k) :=
    fun S k => measurable_canonicalDraw S k
  have hlaw : ∀ (S : V) (k : ℕ) (q : ι S),
      (streamLaw P).real {ω | canonicalDraw (ι := ι) S k ω = q} = (P S q).toReal :=
    fun S k q => measureReal_canonicalDraw P S k q
  have hint : Integrable (ind (canonicalDraw (ι := ι)) R p 0) (streamLaw P) := by
    rw [ind_eq_indicator]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_draw hmeasY R 0 p)
  have hite : Measurable fun x : ι R => if x = p then (1 : ℝ) else 0 := by
    have hset : (fun x : ι R => if x = p then (1 : ℝ) else 0)
        = Set.indicator {x : ι R | x = p} 1 := by
      funext x
      by_cases h : x = p <;> simp [h]
    rw [hset]
    exact measurable_const.indicator (by simp)
  have hmean : ∫ ω, ind (canonicalDraw (ι := ι)) R p 0 ω ∂(streamLaw P) = (P R p).toReal :=
    integral_ind hmeasY hlaw R p 0
  have hslln := ProbabilityTheory.strong_law_ae
    (X := fun k => ind (canonicalDraw (ι := ι)) R p k) (μ := streamLaw P) hint
    (fun i j hij => (iIndepFun_ind (iIndepFun_canonicalDraw P) R p).indepFun hij)
    (fun i => (identDistrib_canonicalDraw P R i 0).comp hite)
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  refine hω.congr fun j => ?_
  rw [prefixFreq_eq_avg, smul_eq_mul, div_eq_inv_mul]

end StrongLaw

end CappedTransfer

end PricedGrammars
