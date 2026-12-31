/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# Coinciding derivations in a batch drawn from a priced law

Draw derivations from one rule independently, all with the same law, and look at the first `N`
coordinates of the sequence. Two questions have exact answers in terms of the powered sums of the
law: how many pairs of positions of the batch carry the SAME derivation, and how many positions
repeat a derivation seen earlier.

This file answers both at every drawn row assignment — the pricing output of a priced grammar, or
the rows a cut pricing draws on the skeleton — on a skeleton. The expected number of coinciding
pairs is exactly `C(N,2)·Y₂(s)` with `Y₂(s) = Σ_τ P(τ)²` the powered sum at order two, equivalently
`C(N,2)` divided by the diversity of order two; its variance splits over the pairs that meet, with
the third powered sum carried by the pairs that share a position; the repeats of a batch never
exceed its coinciding pairs, so the expected repeats obey the same bound, and the expected repeat
fraction is at most a target as long as the batch is small enough against the diversity of order
two.

## Main results

* `BatchCollision.lintegral_pi_derivation`, `BatchCollision.lintegral_prefixSample_derivation` — the
  expectation of any `[0, ∞]`-valued statistic of the first `N` coordinates against the infinite
  product of derivation laws is the sum over batches weighted by the product of the derivation
  weights, at the rows of a pricing or a cut pricing.
* `BatchCollision.lintegral_collisionCount`,
  `BatchCollision.lintegral_collisionCount_eq_div` — the expected number of coinciding pairs is
  `C(N,2)·Y₂(s)`, equivalently `C(N,2)` over the diversity of order two.
* `BatchCollision.integral_natCast_derivation` — the Bochner integral of a `ℕ`-valued batch
  statistic against the product of derivation laws.
* `BatchCollision.variance_collisionCount` — the variance of the number of coinciding pairs.
* `BatchCollision.lintegral_repeats_le`, `BatchCollision.lintegral_repeats_div_le` — the expected
  repeats and the expected repeat fraction.

## Modeling decisions

* **Pricing coordinates.** No law is formed, tilted, mixed or renormalised here. The only law in
  sight is the law of the rows the caller supplies, and the rows themselves are the output
  of a pricing — a function of the charge, the shares and the solved charges. The powered sums are
  sums of powers of derivation likelihoods read as numbers; they are never normalised into a new
  law.
* **The rows are drawn rows.** The `Skeleton.IsDrawnRows` is the disjunction the laws satisfy:
  the output of a priced grammar, or the rows a cut pricing draws on the
  skeleton. It is used for exactly one thing — subcriticality of the law of the rows, which makes
  the derivation measure a probability measure rather than the junk zero measure.
* **A batch is a prefix of the sequence.** The `N` draws are the first `N` coordinates of the
  infinite product measure, through the projection; the projection is measure preserving
  onto the finite product, which is where the combinatorics lives.
* **Counts are natural numbers, integrals are lower integrals.** The number of coinciding pairs
  and the number of repeats are `ℕ`-valued statistics; their expectations are lower integrals of
  the casts, so no integrability side condition enters. The variance is the Bochner variance of
  the real-valued cast, which is legitimate because the count is bounded by the number of pairs.
* **Junk values are not hidden.** The diversity of order two is `∞` when the powered sum at order
  two vanishes; the bound on the expected repeats and the repeat-fraction bound are stated so
  that they remain true there, and the proof of the fraction bound takes that branch explicitly.

## Scope

* Nothing is claimed about a law whose mean matrix is not subcritical: there the derivation
  measure is the zero measure and the expectations are zero, which the statements do not assert.
* The repeat bound is one-sided. No lower bound on the repeats, and no concentration statement
  for either count, is proved here.
* The batch statistics are read at one start rule at a time and at one batch size at a time; no
  uniformity in either is claimed.

## Tags

skeleton, derivation, batch, collision, powered sum, diversity of order two, variance
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal BigOperators

namespace PricedGrammars

namespace BatchCollision

/-! ### Counting pairs in a batch -/

/-- **The same identity in `[0, ∞]`**: twice the number of pairs of a batch of `N`, read as an
extended nonnegative real, is `N·(N−1)` with the truncated subtraction. -/
theorem natCast_two_mul_choose_two (N : ℕ) :
    2 * (N.choose 2 : ℝ≥0∞) = (N : ℝ≥0∞) * ((N : ℝ≥0∞) - 1) := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Nat.two_mul_choose_two, Nat.cast_mul,
    ENNReal.natCast_sub, Nat.cast_one]

/-! ### Batch integrals against the derivation law -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

section Derivation

variable {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q)

include hQ

/-- **A lower integral of a batch statistic against the product of derivation laws** is the sum over
batches weighted by the product of the derivation weights. Here `Q` is proper drawn rows. -/
theorem lintegral_pi_derivation (s : V) (N : ℕ) (F : (Fin N → G.Derivation s) → ℝ≥0∞) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin N => G.derivationMeasure Q hQp s)
      = ∑' x : Fin N → G.Derivation s,
          (∏ i, DerivationLaw.derivMass (G.rowsLaw Q hQp) (x i)) * F x := by
  have := isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [ProbabilityTheory.Occupancy.lintegral_pi_eq_tsum _ N F]
  exact tsum_congr fun x => congrArg (· * F x)
    (Finset.prod_congr rfl fun i _ => derivationMeasure_apply_singleton hQ hQp s (x i))

/-- **The expectation of a batch statistic of the first `N` coordinates of the infinite sequence of
draws**: the projection onto the prefix is measure preserving, so the expectation of a batch
statistic against the infinite product is the sum over batches weighted by the product of the
derivation weights. Here `Q` is proper drawn rows. -/
theorem lintegral_prefixSample_derivation (s : V) (N : ℕ)
    (F : (Fin N → G.Derivation s) → ℝ≥0∞) :
    ∫⁻ ω, F (ProbabilityTheory.Occupancy.prefixSample N ω)
        ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)
      = ∑' x : Fin N → G.Derivation s,
          (∏ i, DerivationLaw.derivMass (G.rowsLaw Q hQp) (x i)) * F x := by
  have := isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [(ProbabilityTheory.Occupancy.measurePreserving_prefixSample
      (fun _ : ℕ => G.derivationMeasure Q hQp s) N).lintegral_comp (measurable_of_countable F),
    lintegral_pi_derivation hQ hQp s N F]

/-- **The expected number of coinciding pairs in a batch.** Each of the `N` choose two pairs of
positions collides with probability the powered sum at order two, and the expectation is the sum of
those probabilities: linearity over pairs, with no independence between pairs. Here `Q` is proper
drawn rows. -/
theorem lintegral_collisionCount (s : V) (N : ℕ) :
    ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)
      = (N.choose 2 : ℝ≥0∞) * G.collisionProbability Q s := by
  rw [lintegral_prefixSample_derivation hQ hQp s N
      (fun x => (Draws.collisionCount x : ℝ≥0∞)),
    tsum_congr fun x => congrArg
      (fun y : ℝ≥0∞ => (∏ i, DerivationLaw.derivMass (G.rowsLaw Q hQp) (x i)) * y)
      (collisionCount_cast x),
    DerivationLaw.tsum_prod_weight_mul_collisionCount _ (isSubcritical_rowsLaw hQ hQp) s N,
    Skeleton.collisionProbability_eq, poweredSum_eq_derivMass Q hQp 2 s]

/-- **The collision rate is one over the diversity of order two.** The expected number of coinciding
pairs is the number of pairs of positions divided by that diversity. Here `Q` is proper drawn rows.
-/
theorem lintegral_collisionCount_eq_div (s : V) (N : ℕ) :
    ∫⁻ ω, (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)
      = (N.choose 2 : ℝ≥0∞) / G.renyiDiversity Q 2 s := by
  rw [lintegral_collisionCount hQ hQp s N, renyiDiversity_two Q s, div_eq_mul_inv, inv_inv]

/-- **A Bochner integral of a `ℕ`-valued batch statistic against the product of derivation laws** is
the real value of the corresponding weighted sum. Here `Q` is proper drawn rows. -/
theorem integral_natCast_derivation (s : V) (N : ℕ) (f : (Fin N → G.Derivation s) → ℕ) :
    ∫ x, (f x : ℝ) ∂(Measure.pi fun _ : Fin N => G.derivationMeasure Q hQp s)
      = (∑' x : Fin N → G.Derivation s,
          (∏ i, DerivationLaw.derivMass (G.rowsLaw Q hQp) (x i)) * (f x : ℝ≥0∞)).toReal := by
  have := isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Nat.cast_nonneg (f x))
      (measurable_of_countable _).aestronglyMeasurable,
    ← lintegral_pi_derivation hQ hQp s N (fun x => (f x : ℝ≥0∞))]
  exact congrArg ENNReal.toReal (lintegral_congr fun x => ENNReal.ofReal_natCast (f x))

/-- **The variance of the number of coinciding pairs.** Pairs of positions that are disjoint
contribute nothing — they are independent — so the variance is carried by the pairs that meet: the
number of pairs times the powered sum at order two less its square, plus the number of ordered pairs
of pairs sharing a position times the powered sum at order three less that same square. Here `Q` is
proper drawn rows and the batch has at least two positions. -/
theorem variance_collisionCount (s : V) (N : ℕ) (hN : 2 ≤ N) :
    variance (fun ω : ℕ → G.Derivation s =>
        (Draws.collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ))
        (Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)
      = (N.choose 2 : ℝ) * ((G.collisionProbability Q s).toReal - (G.collisionProbability Q
          s).toReal ^ 2) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
          ((G.poweredSum Q 3 s).toReal - (G.collisionProbability Q s).toReal ^ 2) := by
  have hprob := isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [(ProbabilityTheory.Occupancy.measurePreserving_prefixSample
      (fun _ : ℕ => G.derivationMeasure Q hQp s) N).variance_fun_comp
      (f := fun x : Fin N → G.Derivation s => (Draws.collisionCount x : ℝ))
      (measurable_of_countable _).aemeasurable,
    variance_eq_sub (memLp_collisionCount (G.derivationMeasure Q hQp s) N),
    Skeleton.collisionProbability_eq, poweredSum_eq_derivMass Q hQp 2 s,
    poweredSum_eq_derivMass Q hQp 3 s]
  have hsq : ((fun x : Fin N → G.Derivation s => ((Draws.collisionCount x : ℝ))) ^ 2)
      = fun x => ((Draws.collisionCount x ^ 2 : ℕ) : ℝ) := by
    funext x
    rw [Pi.pow_apply, Nat.cast_pow]
  rw [hsq, integral_natCast_derivation hQ hQp s N (fun x => Draws.collisionCount x ^ 2),
    integral_natCast_derivation hQ hQp s N (fun x => Draws.collisionCount x),
    tsum_congr fun x : Fin N → G.Derivation s => congrArg
      (fun y : ℝ≥0∞ => (∏ i, DerivationLaw.derivMass (G.rowsLaw Q hQp) (x i)) * y)
      (show ((Draws.collisionCount x ^ 2 : ℕ) : ℝ≥0∞) = DerivationLaw.collisionCount x ^ 2 by
        rw [Nat.cast_pow, collisionCount_cast x]),
    tsum_congr fun x : Fin N → G.Derivation s => congrArg
      (fun y : ℝ≥0∞ => (∏ i, DerivationLaw.derivMass (G.rowsLaw Q hQp) (x i)) * y)
      (collisionCount_cast x),
    DerivationLaw.variance_collisionCount_eq _ (isSubcritical_rowsLaw hQ hQp) s N,
    Finset.card_sharingPairs]
  have h1 : (1 : ℕ) ≤ N := le_trans one_le_two hN
  push_cast [Nat.cast_sub h1, Nat.cast_sub hN]
  ring

/-- **The expected repeats are bounded by the expected coinciding pairs.** Here `Q` is proper drawn
rows. -/
theorem lintegral_repeats_le_lintegral_collisionCount (s : V) (N : ℕ) :
    ∫⁻ ω, (Draws.repeats (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)
      ≤ (N.choose 2 : ℝ≥0∞) * G.collisionProbability Q s := by
  rw [← lintegral_collisionCount hQ hQp s N]
  exact lintegral_mono fun ω =>
    Nat.cast_le.mpr (repeats_le_collisionCount (ProbabilityTheory.Occupancy.prefixSample N ω))

/-- **The expected repeats of a batch**, against the diversity of order two. Here `Q` is proper
drawn rows. -/
theorem lintegral_repeats_le (s : V) (N : ℕ) :
    ∫⁻ ω, (Draws.repeats (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)
      ≤ (N : ℝ≥0∞) * ((N : ℝ≥0∞) - 1) / (2 * G.renyiDiversity Q 2 s) := by
  refine (lintegral_repeats_le_lintegral_collisionCount hQ hQp s N).trans (le_of_eq ?_)
  rw [renyiDiversity_two Q s, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv,
    ← natCast_two_mul_choose_two N, mul_mul_mul_comm,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **The batch size a diversity licenses.** If the batch is small enough against the diversity of
order two, the expected fraction of the batch that repeats an earlier draw is at most the target.
Here `Q` is proper drawn rows. -/
theorem lintegral_repeats_div_le (s : V) (N : ℕ) (δ : ℝ≥0∞)
    (hδ : (N : ℝ≥0∞) ≤ 2 * δ * G.renyiDiversity Q 2 s + 1) :
    (∫⁻ ω, (Draws.repeats (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQp s)) / N ≤ δ := by
  refine ENNReal.div_le_of_le_mul
    ((lintegral_repeats_le_lintegral_collisionCount hQ hQp s N).trans ?_)
  rcases eq_or_ne (G.collisionProbability Q s) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact zero_le
  have htop : G.collisionProbability Q s ≠ ⊤ := by
    rw [Skeleton.collisionProbability_eq, poweredSum_eq_derivMass Q hQp 2 s]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (DerivationLaw.derivMass_le_one _ (isSubcritical_rowsLaw hQ hQp) (by norm_num) s)
  rw [renyiDiversity_two Q s] at hδ
  have hmul : (N : ℝ≥0∞) * G.collisionProbability Q s ≤ 2 * δ + G.collisionProbability Q s := by
    refine (mul_le_mul_left hδ (G.collisionProbability Q s)).trans (le_of_eq ?_)
    rw [add_mul, one_mul, mul_assoc, ENNReal.inv_mul_cancel h0 htop, mul_one]
  have hstep : ((N : ℝ≥0∞) - 1) * G.collisionProbability Q s ≤ 2 * δ := by
    rw [ENNReal.sub_mul fun _ _ => htop, one_mul]
    exact tsub_le_iff_right.2 hmul
  refine (ENNReal.mul_le_mul_iff_left (c := 2) (by norm_num) (by norm_num)).1 ?_
  calc (N.choose 2 : ℝ≥0∞) * G.collisionProbability Q s * 2
      = 2 * (N.choose 2 : ℝ≥0∞) * G.collisionProbability Q s := by ring
    _ = (N : ℝ≥0∞) * ((N : ℝ≥0∞) - 1) * G.collisionProbability Q s := by
        rw [natCast_two_mul_choose_two N]
    _ = ((N : ℝ≥0∞) - 1) * G.collisionProbability Q s * (N : ℝ≥0∞) := by ring
    _ ≤ 2 * δ * (N : ℝ≥0∞) := mul_le_mul_left hstep _
    _ = δ * (N : ℝ≥0∞) * 2 := by ring

end Derivation

end BatchCollision

end PricedGrammars
