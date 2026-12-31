/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.DiversityPairCounts
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.DerivationLaw.Entropy.MostProbableDerivation
import PricedGrammars.Classical.Topology.PiTsum

/-!
# Collisions and the ends of the diversity ladder

The diversity of a rule is one number on a scale of them. This module reads two more points of that
scale off the derivation law: the collision rung, which says how often two independent derivations
of the same rule come out the same, and the far end, which reads only the single most likely
derivation. No occupancy identity is stated.

**Collisions are linearity over pairs, and nothing else.** Draw `n` derivations
independently from a subcritical law and count the pairs of draws that
coincide. Each of the `n` choose two pairs coincides with probability the second
graded mass of the law, and the expectation of a sum is the sum of the
expectations, so the expected count is exactly the number of pairs times that
mass. There is no birthday approximation and no independence between pairs, and
the only hypothesis is that the law is subcritical: everything is in the extended
nonnegative reals, where the sums converge unconditionally. The same expectation read against the
distribution over derivations and against the genuine measure on them is the
same number.

**The variance needs the pairs of pairs, and there are exactly three kinds.**
Squaring the count runs over ordered pairs of batch pairs. Two copies of one pair
ask two draws to agree and contribute the second graded mass; two pairs sharing a
position ask three draws to agree and contribute the third; two disjoint pairs
read disjoint coordinates of a product law and are independent, so their
covariance vanishes. The three classes partition the ordered pairs of pairs, and
that partition is what turns the second moment into a variance carried entirely
by the pairs that meet.

## Main definitions

* `PricedGrammars.DerivationLaw.agreeInd`,
  `PricedGrammars.DerivationLaw.sameInd` — the indicator that a listed
  set of positions of a batch all carry the same derivation, and its one-point
  companion.
* `PricedGrammars.DerivationLaw.collisionCount` — the number of pairs of
  positions of a batch that collide (the pairs of positions are
  `Finset.batchPairs`, declared in
  `PricedGrammars.Classical.Combinatorics.DiversityPairCounts`).
* `PricedGrammars.DerivationLaw.samePairs`,
  `PricedGrammars.DerivationLaw.disjointPairs` — two of the three classes of
  ordered pairs of batch pairs; the third, `Finset.sharingPairs`, is
  declared in `PricedGrammars.Classical.Combinatorics.DiversityPairCounts`.
* `PricedGrammars.DerivationLaw.minEntropyDiversity` — the reciprocal of
  the largest derivation probability.

## Main results

* `PricedGrammars.DerivationLaw.tsum_prod_weight_mul_collisionCount` — the expected number of
  colliding pairs among `n` independent derivations is the number of pairs times the collision mass,
  exactly, at a subcritical law.
* `PricedGrammars.DerivationLaw.tsum_prod_weight_mul_collisionCount_sq`,
  `PricedGrammars.DerivationLaw.variance_collisionCount_eq` — the second moment over the three
  classes of pairs of pairs, and the variance the disjoint class drops out of, at a subcritical law.
* `PricedGrammars.DerivationLaw.tsum_prod_weight_mul_agreeInd`,
  `PricedGrammars.DerivationLaw.tsum_prod_weight_mul_agreeInd_mul`,
  `PricedGrammars.DerivationLaw.tsum_prod_weight_mul_agreeInd_mul_of_disjoint` — the marginals every
  count above is assembled from, at a subcritical law: a nonempty set of positions agrees at the
  graded mass of its size, two overlapping sets at the mass of their union, two disjoint sets
  independently.
* `PricedGrammars.DerivationLaw.card_le_card_image_add_collisionCount` —
  the one-sided certificate: a batch has at least as many distinct derivations as
  its size less its collision count.
* `PricedGrammars.DerivationLaw.minEntropyDiversity_le_collisionDiversity` — the min-entropy
  diversity is at most the collision diversity, at any law.
* `PricedGrammars.DerivationLaw.minEntropyDiversity_eq_collisionDiversity_iff`
  — for a subcritical law under which every derivation of the rule has positive weight,
  the two ends agree exactly when all those derivations have equal weight.
* `PricedGrammars.BatchCollision.collisionCount_le_choose`,
  `PricedGrammars.BatchCollision.collisionCount_cast`,
  `PricedGrammars.BatchCollision.repeats_le_collisionCount`,
  `PricedGrammars.BatchCollision.memLp_collisionCount` — the bridge to the
  batch counters `Draws.collisionCount` and `Draws.repeats` declared in
  `PricedGrammars.DerivationLaw.Collision.PoweredSums`: the pairs that collide are
  among the pairs of positions, the two readings of the count agree, a batch never
  repeats more often than it collides, and the count is square integrable.

## Modeling decisions

* **Two kinds of input.** The collision and variance results are law-generic: they hold for
  any subcritical `ProperLaw` on a `Skeleton`, with the `n` derivations of a batch
  drawn independently from it. The ladder relations are law-generic too; no statement here
  fixes a particular law.
* **Extended reals first.** Expectations and graded masses are in `ℝ≥0∞`; the variance is
  taken over `ℝ` afterwards, through `toReal`.

## Scope

No exact value of the ladder is proved here: `collisionDiversity` and `minEntropyDiversity` are not
shown equal to the diversity or to the derivation count at any rule, acyclic closures included. The
module proves law-generic relations only: the min-entropy diversity is at most the collision
diversity and every Rényi diversity of order above one (`minEntropyDiversity_le_collisionDiversity`,
`minEntropyDiversity_le_renyiDiversity`), and under subcriticality with every derivation of positive
weight the two ends agree exactly when all derivations of the rule have equal weight
(`minEntropyDiversity_eq_collisionDiversity_iff`, `derivMass_two_eq_maxMass_iff`), in which case the
rule has finitely many derivations (`finite_derivation_of_forall_weight_eq`). The expected collision
count is exact, but the bound on distinct derivations `card_le_card_image_add_collisionCount` is
one-sided, and no concentration or tail bound is drawn from the variance. The min-entropy diversity
is defined directly as the reciprocal of the largest derivation probability; no limit of the Rényi
family is taken. No two-class witness is stated.

## Implementation notes

### Why the agreement indicator is resolved into a sum

Every expectation here is a sum over batches of an indicator that some listed
positions agree. Resolving that indicator as a sum over the derivation they agree
on turns the summand into a product over coordinates, which the
independent-coordinates identity factors immediately: an unlisted coordinate
contributes the total mass one, and a listed one contributes the weight of the
derivation being agreed on. The one-group and two-group marginals are then the
same computation at different prescriptions, and the whole collision layer runs
on that single lemma.

### Why the second moment is stated before the variance

In the extended nonnegative reals there is no subtraction worth having, so the
second moment is proved there — where every term is an honest mass and no
finiteness is needed — and the variance is deduced over the reals afterwards,
using only that the graded masses of a subcritical law are at most one. The
count of the disjoint class never appears in the variance: it is eliminated by
the partition identity, which is why the statement mentions only two of the three
classes.

### What the ladder's far end is, and is not

The min-entropy diversity here is the reciprocal of the largest derivation
probability. It is defined directly, not as a limit: no limit of the Rényi family
is taken. What is proved about it is that it lies at or below every Rényi diversity
of order above one (`minEntropyDiversity_le_renyiDiversity`) and the collision
diversity, and when it equals the collision diversity; no exact value of it is
proved.

## Tags

collision, batch, occupancy, Renyi diversity, min-entropy, skeleton,
derivation tree, variance
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Matrix

namespace PricedGrammars

namespace DerivationLaw

open PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Per-class occupancy -/

variable {G : Skeleton V}

/-! ### Agreement among a batch of derivations -/

open scoped Classical in
/-- **The one-point indicator.** One where the two derivations are the same and
zero elsewhere; it is the device that turns "these positions of a batch agree"
into a sum over the derivation they agree on. -/
noncomputable def sameInd {W : Type*} (a b : W) : ℝ≥0∞ :=
  if a = b then 1 else 0

theorem sameInd_self {W : Type*} (a : W) : sameInd a a = 1 := by
  classical
  rw [sameInd, if_pos rfl]

theorem sameInd_eq_zero {W : Type*} {a b : W} (h : a ≠ b) : sameInd a b = 0 := by
  classical
  rw [sameInd, if_neg h]

open scoped Classical in
/-- **The agreement indicator of a batch.** One when the positions listed by `s`
all carry the same derivation, zero otherwise. -/
noncomputable def agreeInd {ι W : Type*} (s : Finset ι) (f : ι → W) : ℝ≥0∞ :=
  if ∀ k ∈ s, ∀ l ∈ s, f k = f l then 1 else 0

theorem agreeInd_eq_one {ι W : Type*} {s : Finset ι} {f : ι → W}
    (h : ∀ k ∈ s, ∀ l ∈ s, f k = f l) : agreeInd s f = 1 := by
  classical
  rw [agreeInd, if_pos h]

theorem agreeInd_eq_zero {ι W : Type*} {s : Finset ι} {f : ι → W}
    (h : ¬ ∀ k ∈ s, ∀ l ∈ s, f k = f l) : agreeInd s f = 0 := by
  classical
  rw [agreeInd, if_neg h]

/-- **The agreement indicator, resolved over the value agreed on.** A batch of positions agrees
exactly when there is a derivation every one of them carries, and there is at most one such
derivation, so summing the one-point indicators over all derivations recovers the indicator. Here
the set of positions is nonempty. -/
theorem agreeInd_eq_tsum {ι W : Type*} {s : Finset ι} {k₀ : ι} (hk₀ : k₀ ∈ s)
    (f : ι → W) : agreeInd s f = ∑' w : W, ∏ k ∈ s, sameInd (f k) w := by
  classical
  have hsingle : (∑' w : W, ∏ k ∈ s, sameInd (f k) w) = ∏ k ∈ s, sameInd (f k) (f k₀) :=
    tsum_eq_single (f k₀) fun w hw =>
      Finset.prod_eq_zero hk₀ (sameInd_eq_zero (show f k₀ ≠ w from fun h => hw h.symm))
  rw [hsingle]
  by_cases h : ∀ k ∈ s, ∀ l ∈ s, f k = f l
  · rw [agreeInd_eq_one h, Finset.prod_eq_one fun k hk => by rw [h k hk k₀ hk₀, sameInd_self]]
  · rw [agreeInd_eq_zero h]
    rw [not_forall] at h
    obtain ⟨k, hk⟩ := h
    rw [not_forall] at hk
    obtain ⟨hks, hk⟩ := hk
    rw [not_forall] at hk
    obtain ⟨l, hl⟩ := hk
    rw [not_forall] at hl
    obtain ⟨hls, hl⟩ := hl
    by_cases hkk : f k = f k₀
    · refine (Finset.prod_eq_zero hls ?_).symm
      exact sameInd_eq_zero (a := f l) (b := f k₀) fun hlk => hl (hkk.trans hlk.symm)
    · refine (Finset.prod_eq_zero hks ?_).symm
      exact sameInd_eq_zero (a := f k) (b := f k₀) hkk

/-! ### The marginal of a batch at a prescribed set of positions -/

/-- **The independent-coordinates marginal.** A batch of independent draws from the derivation law,
weighted by the requirement that a listed set of positions take prescribed derivations, has total
mass the product of those derivations' own weights: the unlisted positions integrate away against
the total mass one, and the listed ones each contribute their weight. Here `L` is subcritical. -/
theorem tsum_prod_weight_mul_prod_sameInd {ι : Type*} [Fintype ι]
    (L : ProperLaw G) (hsub : IsSubcritical L) {R : V} (s : Finset ι)
    (tgt : ι → G.Derivation R) :
    (∑' f : ι → G.Derivation R,
        (∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s, sameInd (f k) (tgt k))
      = ∏ k ∈ s, DerivationLaw.derivMass L (tgt k) := by
  classical
  have hre : ∀ f : ι → G.Derivation R,
      (∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s, sameInd (f k) (tgt k)
        = ∏ k : ι, (DerivationLaw.derivMass L (f k) * if k ∈ s then sameInd (f k) (tgt k) else 1)
            := by
    intro f
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  have hrhs : (∏ k ∈ s, DerivationLaw.derivMass L (tgt k))
      = ∏ k : ι, (if k ∈ s then DerivationLaw.derivMass L (tgt k) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [tsum_congr hre,
    ENNReal.tsum_pi_prod
      (fun (k : ι) (b : G.Derivation R) =>
        DerivationLaw.derivMass L b * if k ∈ s then sameInd b (tgt k) else 1),
    hrhs]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ s
  · rw [if_pos hk, tsum_congr fun b => congrArg (DerivationLaw.derivMass L b * ·) (if_pos hk),
      tsum_eq_single (tgt k) fun b hb => by rw [sameInd_eq_zero hb, mul_zero],
      sameInd_self, mul_one]
  · rw [if_neg hk, tsum_congr fun b => congrArg (DerivationLaw.derivMass L b * ·) (if_neg hk)]
    rw [tsum_congr fun b : G.Derivation R => mul_one (DerivationLaw.derivMass L b)]
    exact mass_eq_one L hsub R

/-- **A batch of positions agrees at the Rényi mass of its size.** Drawing the whole batch
independently from the derivation law, the probability that a listed set of positions all produce
the same derivation is the graded mass of the law at the size of that set. Here `L` is subcritical
and the set `s` of positions is nonempty. -/
theorem tsum_prod_weight_mul_agreeInd {ι : Type*} [Fintype ι] (L : ProperLaw G)
    (hsub : IsSubcritical L) {R : V} {s : Finset ι} (hs : s.Nonempty) :
    (∑' f : ι → G.Derivation R, (∏ k : ι, DerivationLaw.derivMass L (f k)) * agreeInd s f)
      = GradedMass.derivMass L (s.card : ℝ) R := by
  classical
  obtain ⟨k₀, hk₀⟩ := hs
  have hstep : ∀ f : ι → G.Derivation R,
      (∏ k : ι, DerivationLaw.derivMass L (f k)) * agreeInd s f
        = ∑' w : G.Derivation R,
            (∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s, sameInd (f k) w := fun f => by
    rw [agreeInd_eq_tsum hk₀ f, ENNReal.tsum_mul_left]
  have hinner : ∀ w : G.Derivation R,
      (∑' f : ι → G.Derivation R,
          (∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s, sameInd (f k) w)
        = DerivationLaw.derivMass L w ^ s.card := fun w => by
    rw [tsum_prod_weight_mul_prod_sameInd L hsub s fun _ => w, Finset.prod_const]
  rw [tsum_congr hstep, ENNReal.tsum_comm, tsum_congr hinner,
    derivMass_natCast_eq_tsum_pow L s.card R]

/-- Two overlapping sets of positions agree exactly when their union does. -/
theorem agreeInd_mul_agreeInd_of_inter {ι W : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : (s ∩ t).Nonempty) (f : ι → W) :
    agreeInd s f * agreeInd t f = agreeInd (s ∪ t) f := by
  classical
  obtain ⟨m, hm⟩ := hst
  rw [Finset.mem_inter] at hm
  by_cases hu : ∀ k ∈ s ∪ t, ∀ l ∈ s ∪ t, f k = f l
  · rw [agreeInd_eq_one hu,
      agreeInd_eq_one fun k hk l hl =>
        hu k (Finset.mem_union_left t hk) l (Finset.mem_union_left t hl),
      agreeInd_eq_one fun k hk l hl =>
        hu k (Finset.mem_union_right s hk) l (Finset.mem_union_right s hl), one_mul]
  · rw [agreeInd_eq_zero hu]
    by_cases hs : ∀ k ∈ s, ∀ l ∈ s, f k = f l
    · by_cases ht : ∀ k ∈ t, ∀ l ∈ t, f k = f l
      · refine absurd (fun k hk l hl => ?_) hu
        have hk' : f k = f m := by
          rcases Finset.mem_union.1 hk with h | h
          · exact hs k h m hm.1
          · exact ht k h m hm.2
        have hl' : f l = f m := by
          rcases Finset.mem_union.1 hl with h | h
          · exact hs l h m hm.1
          · exact ht l h m hm.2
        rw [hk', hl']
      · rw [agreeInd_eq_zero ht, mul_zero]
    · rw [agreeInd_eq_zero hs, zero_mul]

/-- **Two overlapping sets of positions agree at the mass of their union.** Here `L` is subcritical.
-/
theorem tsum_prod_weight_mul_agreeInd_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ProperLaw G) (hsub : IsSubcritical L) {R : V} {s t : Finset ι}
    (hst : (s ∩ t).Nonempty) :
    (∑' f : ι → G.Derivation R,
        (∏ k : ι, DerivationLaw.derivMass L (f k)) * (agreeInd s f * agreeInd t f))
      = GradedMass.derivMass L ((s ∪ t).card : ℝ) R := by
  rw [tsum_congr fun f => by rw [agreeInd_mul_agreeInd_of_inter hst f]]
  exact tsum_prod_weight_mul_agreeInd L hsub
    (Finset.Nonempty.mono Finset.subset_union_left
      (hst.mono Finset.inter_subset_left))

/-- **Disjoint sets of positions agree independently.** Their joint agreement mass is the product of
the two masses, so the covariance of the two events vanishes — the batch's coordinates are
independent and disjoint sets of them read disjoint coordinates. Here `L` is subcritical and the
sets `s` and `t` are nonempty. -/
theorem tsum_prod_weight_mul_agreeInd_mul_of_disjoint {ι : Type*} [Fintype ι]
    (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t) :
    (∑' f : ι → G.Derivation R,
        (∏ k : ι, DerivationLaw.derivMass L (f k)) * (agreeInd s f * agreeInd t f))
      = GradedMass.derivMass L (s.card : ℝ) R * GradedMass.derivMass L (t.card : ℝ) R := by
  classical
  obtain ⟨k₀, hk₀⟩ := hs
  obtain ⟨l₀, hl₀⟩ := ht
  have hsplit : ∀ (f : ι → G.Derivation R) (w v : G.Derivation R),
      (∏ k ∈ s ∪ t, sameInd (f k) (if k ∈ s then w else v))
        = (∏ k ∈ s, sameInd (f k) w) * ∏ k ∈ t, sameInd (f k) v := by
    intro f w v
    rw [Finset.prod_union hst]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun k hk => congrArg _ (if_pos hk))
      (Finset.prod_congr rfl fun k hk =>
        congrArg _ (if_neg (Finset.disjoint_right.1 hst hk)))
  have hstep : ∀ f : ι → G.Derivation R,
      (∏ k : ι, DerivationLaw.derivMass L (f k)) * (agreeInd s f * agreeInd t f)
        = ∑' w : G.Derivation R, ∑' v : G.Derivation R,
            (∏ k : ι, DerivationLaw.derivMass L (f k))
              * ∏ k ∈ s ∪ t, sameInd (f k) (if k ∈ s then w else v) := fun f => by
    have e1 : ∀ w v : G.Derivation R,
        (∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s ∪ t, sameInd (f k) (if k ∈ s then w
            else v)
          = ((∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s, sameInd (f k) w)
              * ∏ k ∈ t, sameInd (f k) v := fun w v => by
      rw [hsplit f w v, mul_assoc]
    have e2 : ∀ w : G.Derivation R,
        (∑' v : G.Derivation R, (∏ k : ι, DerivationLaw.derivMass L (f k))
            * ∏ k ∈ s ∪ t, sameInd (f k) (if k ∈ s then w else v))
          = ((∏ k : ι, DerivationLaw.derivMass L (f k)) * ∏ k ∈ s, sameInd (f k) w)
              * ∑' v : G.Derivation R, ∏ k ∈ t, sameInd (f k) v := fun w => by
      rw [tsum_congr (e1 w)]
      exact ENNReal.tsum_mul_left
    have e3 : (∑' w : G.Derivation R, ∑' v : G.Derivation R,
          (∏ k : ι, DerivationLaw.derivMass L (f k))
            * ∏ k ∈ s ∪ t, sameInd (f k) (if k ∈ s then w else v))
        = ((∏ k : ι, DerivationLaw.derivMass L (f k))
            * ∑' w : G.Derivation R, ∏ k ∈ s, sameInd (f k) w)
          * ∑' v : G.Derivation R, ∏ k ∈ t, sameInd (f k) v := by
      rw [tsum_congr e2, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rw [e3, agreeInd_eq_tsum hk₀ f, agreeInd_eq_tsum hl₀ f, ← mul_assoc]
  have hinner : ∀ w v : G.Derivation R,
      (∑' f : ι → G.Derivation R, (∏ k : ι, DerivationLaw.derivMass L (f k))
          * ∏ k ∈ s ∪ t, sameInd (f k) (if k ∈ s then w else v))
        = DerivationLaw.derivMass L w ^ s.card * DerivationLaw.derivMass L v ^ t.card := fun w v
            => by
    have h1 : (∏ k ∈ s, DerivationLaw.derivMass L (if k ∈ s then w else v))
        = DerivationLaw.derivMass L w ^ s.card :=
      (Finset.prod_congr rfl fun k hk => congrArg (DerivationLaw.derivMass L) (if_pos hk)).trans
        (Finset.prod_const _)
    have h2 : (∏ k ∈ t, DerivationLaw.derivMass L (if k ∈ s then w else v))
        = DerivationLaw.derivMass L v ^ t.card :=
      (Finset.prod_congr rfl fun k hk =>
          congrArg (DerivationLaw.derivMass L) (if_neg (Finset.disjoint_right.1 hst hk))).trans
        (Finset.prod_const _)
    rw [tsum_prod_weight_mul_prod_sameInd L hsub (s ∪ t) fun k => if k ∈ s then w else v,
      Finset.prod_union hst, h1, h2]
  rw [tsum_congr hstep, ENNReal.tsum_comm, tsum_congr fun w => ENNReal.tsum_comm,
    tsum_congr fun w => tsum_congr fun v => hinner w v,
    derivMass_natCast_eq_tsum_pow L s.card R, derivMass_natCast_eq_tsum_pow L t.card R,
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun w => ENNReal.tsum_mul_left

/-! ### The collision count of a batch of derivations -/

/-- A batch pair names two positions, so its index set has two elements. -/
theorem card_pair_of_mem_batchPairs {n : ℕ} {q : Fin n × Fin n} (hq : q ∈ Finset.batchPairs n) :
    ({q.1, q.2} : Finset (Fin n)).card = 2 :=
  Finset.card_pair (Finset.mem_batchPairs.1 hq).ne

/-- **There are `n` choose two pairs in a batch of `n`.** -/
theorem card_batchPairs (n : ℕ) : (Finset.batchPairs n).card = n.choose 2 := by
  classical
  have hIio : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j := fun j => by
    ext i
    rw [Finset.mem_filter, Finset.mem_Iio]
    exact and_iff_right (Finset.mem_univ i)
  have h1 : (Finset.batchPairs n).card = ∑ j : Fin n, (j : ℕ) := by
    rw [Finset.batchPairs, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, hIio j, Fin.card_Iio]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

/-- **The collision count of a batch.** The number of pairs of positions that
carry the same derivation. -/
noncomputable def collisionCount {W : Type*} {n : ℕ} (f : Fin n → W) : ℝ≥0∞ :=
  ∑ q ∈ Finset.batchPairs n, agreeInd {q.1, q.2} f

omit [DecidableEq V] in
/-- The expected collision count of a batch of `n` derivations drawn
independently from the law of an offspring assignment, expanded over the pairs of
positions. -/
theorem tsum_prod_weight_mul_collisionCount_eq_sum (L : ProperLaw G) (R : V) (n : ℕ) :
    (∑' f : Fin n → G.Derivation R, (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * collisionCount
        f)
      = ∑' f : Fin n → G.Derivation R,
          ∑ q ∈ Finset.batchPairs n, (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * agreeInd {q.1,
              q.2} f
              :=
  tsum_congr fun f => by rw [collisionCount, Finset.mul_sum]

/-- **The expected number of collisions in a batch is exactly the number of pairs times the
collision mass.** Each of the `n` choose two pairs of positions collides with probability the second
graded mass of the derivation law, and the expectation of the count is the sum of those
probabilities — linearity over the pairs, with no independence between pairs and no approximation.
Here `L` is subcritical. -/
theorem tsum_prod_weight_mul_collisionCount (L : ProperLaw G)
    (hsub : IsSubcritical L) (R : V) (n : ℕ) :
    (∑' f : Fin n → G.Derivation R, (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * collisionCount
        f)
      = (n.choose 2 : ℝ≥0∞) * GradedMass.derivMass L 2 R := by
  classical
  have hterm : ∀ q ∈ Finset.batchPairs n,
      (∑' f : Fin n → G.Derivation R,
          (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * agreeInd {q.1, q.2} f)
        = GradedMass.derivMass L 2 R := fun q hq => by
    rw [tsum_prod_weight_mul_agreeInd L hsub (Finset.insert_nonempty _ _),
      card_pair_of_mem_batchPairs hq, Nat.cast_ofNat]
  rw [tsum_prod_weight_mul_collisionCount_eq_sum L R n,
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    Finset.sum_congr rfl hterm, Finset.sum_const, card_batchPairs, nsmul_eq_mul]

/-! ### The three ways two batch pairs can meet -/

/-- A batch pair is determined by the two positions it names. -/
theorem eq_of_pair_eq {n : ℕ} {q q' : Fin n × Fin n} (hq : q ∈ Finset.batchPairs n)
    (hq' : q' ∈ Finset.batchPairs n) (h : ({q.1, q.2} : Finset (Fin n)) = {q'.1, q'.2}) :
    q = q' := by
  have h1 : q.1 < q.2 := Finset.mem_batchPairs.1 hq
  have h2 : q'.1 < q'.2 := Finset.mem_batchPairs.1 hq'
  have hm1 : q.1 ∈ ({q'.1, q'.2} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
  have hm2 : q.2 ∈ ({q'.1, q'.2} : Finset (Fin n)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hm3 : q'.1 ∈ ({q.1, q.2} : Finset (Fin n)) :=
    h.symm ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hm1 with ha | ha
  · refine Prod.ext ha ?_
    rcases Finset.mem_insert.1 hm2 with hb | hb
    · exact absurd (ha.trans hb.symm) h1.ne
    · exact Finset.mem_singleton.1 hb
  · rw [Finset.mem_singleton] at ha
    rcases Finset.mem_insert.1 hm3 with hc | hc
    · exact absurd (hc.trans ha) h2.ne
    · rw [Finset.mem_singleton] at hc
      have hlt : q.2 < q.1 := by rw [← hc, ha]; exact h2
      exact absurd hlt h1.asymm

/-- The ordered pairs of batch pairs that are the same pair. -/
def samePairs (n : ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (Finset.batchPairs n ×ˢ Finset.batchPairs n).filter fun z => z.1 = z.2

/-- The ordered pairs of batch pairs with no position in common. -/
def disjointPairs (n : ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (Finset.batchPairs n ×ˢ Finset.batchPairs n).filter
    fun z => Disjoint ({z.1.1, z.1.2} : Finset (Fin n)) {z.2.1, z.2.2}

/-- **The diagonal is the batch's own pair set.** -/
theorem card_samePairs (n : ℕ) : (samePairs n).card = n.choose 2 := by
  classical
  have himg : samePairs n = (Finset.batchPairs n).image fun q => (q, q) := by
    ext z
    rw [samePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, _⟩, heq⟩
      exact ⟨z.1, h1, Prod.ext rfl heq⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨hq, hq⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h,
    card_batchPairs]

/-- **Two batch pairs that meet at one position span three positions.** -/
theorem card_union_of_mem_sharingPairs {n : ℕ}
    {z : (Fin n × Fin n) × (Fin n × Fin n)} (hz : z ∈ Finset.sharingPairs n) :
    (({z.1.1, z.1.2} : Finset (Fin n)) ∪ {z.2.1, z.2.2}).card = 3 := by
  classical
  rw [Finset.sharingPairs, Finset.mem_filter, Finset.mem_product] at hz
  obtain ⟨⟨h1, h2⟩, hmeet, hne⟩ := hz
  have hc1 : ({z.1.1, z.1.2} : Finset (Fin n)).card = 2 := card_pair_of_mem_batchPairs h1
  have hc2 : ({z.2.1, z.2.2} : Finset (Fin n)).card = 2 := card_pair_of_mem_batchPairs h2
  have hsum := Finset.card_union_add_card_inter
    ({z.1.1, z.1.2} : Finset (Fin n)) {z.2.1, z.2.2}
  have hpos : 1 ≤ (({z.1.1, z.1.2} : Finset (Fin n)) ∩ {z.2.1, z.2.2}).card :=
    Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 hmeet)
  have hle : (({z.1.1, z.1.2} : Finset (Fin n)) ∩ {z.2.1, z.2.2}).card ≤ 1 := by
    by_contra hcon
    have hge : 2 ≤ (({z.1.1, z.1.2} : Finset (Fin n)) ∩ {z.2.1, z.2.2}).card :=
      Nat.lt_of_not_le hcon
    have he1 : (({z.1.1, z.1.2} : Finset (Fin n)) ∩ {z.2.1, z.2.2}) = {z.1.1, z.1.2} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hc1 ▸ hge)
    have he2 : (({z.1.1, z.1.2} : Finset (Fin n)) ∩ {z.2.1, z.2.2}) = {z.2.1, z.2.2} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hc2 ▸ hge)
    exact hne (eq_of_pair_eq h1 h2 (he1.symm.trans he2))
  omega

/-- **A batch pair taken twice spans two positions.** -/
theorem card_union_of_mem_samePairs {n : ℕ}
    {z : (Fin n × Fin n) × (Fin n × Fin n)} (hz : z ∈ samePairs n) :
    (({z.1.1, z.1.2} : Finset (Fin n)) ∪ {z.2.1, z.2.2}).card = 2 := by
  classical
  rw [samePairs, Finset.mem_filter, Finset.mem_product] at hz
  obtain ⟨⟨h1, _⟩, heq⟩ := hz
  rw [heq, Finset.union_self]
  exact card_pair_of_mem_batchPairs (heq ▸ h1)

theorem disjoint_samePairs_sharingPairs (n : ℕ) :
    Disjoint (samePairs n) (Finset.sharingPairs n) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [samePairs, Finset.mem_filter] at hz
  rw [Finset.sharingPairs, Finset.mem_filter] at hz'
  exact hz'.2.2 hz.2

theorem disjoint_union_disjointPairs (n : ℕ) :
    Disjoint (samePairs n ∪ Finset.sharingPairs n) (disjointPairs n) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [disjointPairs, Finset.mem_filter] at hz'
  rcases Finset.mem_union.1 hz with h | h
  · rw [samePairs, Finset.mem_filter] at h
    refine (Finset.insert_nonempty z.2.1 {z.2.2}).ne_empty
      ((Finset.disjoint_self_iff_empty _).1 ?_)
    rw [← h.2] at hz'
    exact h.2 ▸ hz'.2
  · rw [Finset.sharingPairs, Finset.mem_filter] at h
    exact h.2.1 hz'.2

/-- **Two batch pairs are the same, or share one position, or are disjoint.** -/
theorem samePairs_union_sharingPairs_union_disjointPairs (n : ℕ) :
    samePairs n ∪ Finset.sharingPairs n ∪ disjointPairs n = Finset.batchPairs n ×ˢ Finset.batchPairs
        n := by
  classical
  ext z
  rw [Finset.mem_union, Finset.mem_union, samePairs, Finset.sharingPairs, disjointPairs,
    Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hz
    by_cases hD : Disjoint ({z.1.1, z.1.2} : Finset (Fin n)) {z.2.1, z.2.2}
    · exact Or.inr ⟨hz, hD⟩
    · by_cases heq : z.1 = z.2
      · exact Or.inl (Or.inl ⟨hz, heq⟩)
      · exact Or.inl (Or.inr ⟨hz, hD, heq⟩)

/-- A sum over the ordered pairs of batch pairs splits into the three classes. -/
theorem sum_pairs_product {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : (Fin n × Fin n) × (Fin n × Fin n) → M) :
    (∑ z ∈ Finset.batchPairs n ×ˢ Finset.batchPairs n, g z)
      = ∑ z ∈ samePairs n, g z + ∑ z ∈ Finset.sharingPairs n, g z + ∑ z ∈ disjointPairs n, g z := by
  classical
  rw [← samePairs_union_sharingPairs_union_disjointPairs n,
    Finset.sum_union (disjoint_union_disjointPairs n),
    Finset.sum_union (disjoint_samePairs_sharingPairs n)]

/-- **The three classes exhaust the ordered pairs of batch pairs.** The count of
the third class is therefore determined by the other two. -/
theorem card_pairClasses_eq_choose_mul_choose (n : ℕ) :
    (samePairs n).card + (Finset.sharingPairs n).card + (disjointPairs n).card
      = n.choose 2 * n.choose 2 := by
  classical
  have hc : (samePairs n).card + (Finset.sharingPairs n).card + (disjointPairs n).card
      = (samePairs n ∪ Finset.sharingPairs n ∪ disjointPairs n).card := by
    rw [Finset.card_union_of_disjoint (disjoint_union_disjointPairs n),
      Finset.card_union_of_disjoint (disjoint_samePairs_sharingPairs n)]
  rw [hc, samePairs_union_sharingPairs_union_disjointPairs, Finset.card_product,
    card_batchPairs]

/-! ### The second moment and the variance of the collision count -/

/-- **The second moment of the collision count.** Expanding the square over ordered pairs of batch
pairs and reading the three ways two pairs can meet: two copies of the same pair want two
derivations to agree, two pairs sharing a position want three to agree, and two disjoint pairs are
independent. Here `L` is subcritical. -/
theorem tsum_prod_weight_mul_collisionCount_sq (L : ProperLaw G)
    (hsub : IsSubcritical L) (R : V) (n : ℕ) :
    (∑' f : Fin n → G.Derivation R,
        (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * collisionCount f ^ 2)
      = (n.choose 2 : ℝ≥0∞) * GradedMass.derivMass L 2 R
        + ((Finset.sharingPairs n).card : ℝ≥0∞) * GradedMass.derivMass L 3 R
        + ((disjointPairs n).card : ℝ≥0∞) * GradedMass.derivMass L 2 R ^ 2 := by
  classical
  have hexp : ∀ f : Fin n → G.Derivation R,
      (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * collisionCount f ^ 2
        = ∑ z ∈ Finset.batchPairs n ×ˢ Finset.batchPairs n,
            (∏ k : Fin n, DerivationLaw.derivMass L (f k))
              * (agreeInd {z.1.1, z.1.2} f * agreeInd {z.2.1, z.2.2} f) := fun f => by
    rw [pow_two, collisionCount, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hsame : ∀ z ∈ samePairs n,
      (∑' f : Fin n → G.Derivation R, (∏ k : Fin n, DerivationLaw.derivMass L (f k))
          * (agreeInd {z.1.1, z.1.2} f * agreeInd {z.2.1, z.2.2} f))
        = GradedMass.derivMass L 2 R := by
    intro z hz
    have hmem := hz
    rw [samePairs, Finset.mem_filter] at hmem
    have hinter : (({z.1.1, z.1.2} : Finset (Fin n)) ∩ {z.2.1, z.2.2}).Nonempty := by
      rw [hmem.2, Finset.inter_self]
      exact Finset.insert_nonempty _ _
    rw [tsum_prod_weight_mul_agreeInd_mul L hsub hinter, card_union_of_mem_samePairs hz,
      Nat.cast_ofNat]
  have hshare : ∀ z ∈ Finset.sharingPairs n,
      (∑' f : Fin n → G.Derivation R, (∏ k : Fin n, DerivationLaw.derivMass L (f k))
          * (agreeInd {z.1.1, z.1.2} f * agreeInd {z.2.1, z.2.2} f))
        = GradedMass.derivMass L 3 R := by
    intro z hz
    have hmem := hz
    rw [Finset.sharingPairs, Finset.mem_filter] at hmem
    rw [tsum_prod_weight_mul_agreeInd_mul L hsub
        (Finset.not_disjoint_iff_nonempty_inter.1 hmem.2.1),
      card_union_of_mem_sharingPairs hz, Nat.cast_ofNat]
  have hdisj : ∀ z ∈ disjointPairs n,
      (∑' f : Fin n → G.Derivation R, (∏ k : Fin n, DerivationLaw.derivMass L (f k))
          * (agreeInd {z.1.1, z.1.2} f * agreeInd {z.2.1, z.2.2} f))
        = GradedMass.derivMass L 2 R ^ 2 := by
    intro z hz
    rw [disjointPairs, Finset.mem_filter, Finset.mem_product] at hz
    rw [tsum_prod_weight_mul_agreeInd_mul_of_disjoint L hsub (Finset.insert_nonempty _ _)
        (Finset.insert_nonempty _ _) hz.2, card_pair_of_mem_batchPairs hz.1.1,
      card_pair_of_mem_batchPairs hz.1.2, pow_two, Nat.cast_ofNat]
  rw [tsum_congr hexp, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    sum_pairs_product, Finset.sum_congr rfl hsame, Finset.sum_congr rfl hshare,
    Finset.sum_congr rfl hdisj, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, card_samePairs]

/-- **The variance of the collision count, and with it the batch size.** The disjoint pairs
contribute nothing — they are independent — so the whole variance is carried by the pairs that meet:
the number of pairs times the collision mass less its square, plus the number of pairs sharing a
position times the third graded mass less that same square. Here `L` is subcritical. -/
theorem variance_collisionCount_eq (L : ProperLaw G) (hsub : IsSubcritical L)
    (R : V) (n : ℕ) :
    (∑' f : Fin n → G.Derivation R,
          (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * collisionCount f ^ 2).toReal
        - ((∑' f : Fin n → G.Derivation R,
            (∏ k : Fin n, DerivationLaw.derivMass L (f k)) * collisionCount f).toReal) ^ 2
      = (n.choose 2 : ℝ)
          * ((GradedMass.derivMass L 2 R).toReal - (GradedMass.derivMass L 2 R).toReal ^ 2)
        + ((Finset.sharingPairs n).card : ℝ)
          * ((GradedMass.derivMass L 3 R).toReal
              - (GradedMass.derivMass L 2 R).toReal ^ 2) := by
  have h2 : GradedMass.derivMass L 2 R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one L hsub Nat.one_le_ofNat R)
  have h3 : GradedMass.derivMass L 3 R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one L hsub Nat.one_le_ofNat R)
  have hcard : ((n.choose 2 : ℕ) : ℝ) + ((Finset.sharingPairs n).card : ℝ)
      + ((disjointPairs n).card : ℝ) = (n.choose 2 : ℝ) * (n.choose 2 : ℝ) := by
    have hnat := card_pairClasses_eq_choose_mul_choose n
    rw [card_samePairs] at hnat
    rw [← Nat.cast_add, ← Nat.cast_add, hnat, Nat.cast_mul]
  have hX : ((n.choose 2 : ℝ≥0∞) * GradedMass.derivMass L 2 R) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h2
  have hY : (((Finset.sharingPairs n).card : ℝ≥0∞) * GradedMass.derivMass L 3 R) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h3
  have hZ : (((disjointPairs n).card : ℝ≥0∞) * GradedMass.derivMass L 2 R ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top h2)
  have e1 : ((n.choose 2 : ℝ≥0∞) * GradedMass.derivMass L 2 R).toReal
      = (n.choose 2 : ℝ) * (GradedMass.derivMass L 2 R).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have e2 : (((Finset.sharingPairs n).card : ℝ≥0∞) * GradedMass.derivMass L 3 R).toReal
      = ((Finset.sharingPairs n).card : ℝ) * (GradedMass.derivMass L 3 R).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have e3 : (((disjointPairs n).card : ℝ≥0∞) * GradedMass.derivMass L 2 R ^ 2).toReal
      = ((disjointPairs n).card : ℝ) * (GradedMass.derivMass L 2 R).toReal ^ 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  rw [tsum_prod_weight_mul_collisionCount_sq L hsub R n,
    tsum_prod_weight_mul_collisionCount L hsub R n,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hX, hY⟩) hZ,
    ENNReal.toReal_add hX hY, e1, e2, e3]
  linear_combination (GradedMass.derivMass L 2 R).toReal ^ 2 * hcard

/-! ### The one-sided certificate: repeats are bounded by colliding pairs -/

/-- **A batch has at least as many distinct derivations as its size less its
collision count.** Every position that repeats an earlier one is
the second half of a colliding pair, and different repeating positions are
different halves — so the number of repeats never exceeds the number of colliding
pairs, and the expected count of the latter bounds the expected shortfall in
distinct derivations. -/
theorem card_le_card_image_add_collisionCount {W : Type*} [DecidableEq W] {n : ℕ}
    (f : Fin n → W) :
    (n : ℝ≥0∞) ≤ (Finset.image f Finset.univ).card + collisionCount f := by
  classical
  have hsplit : (Finset.univ.filter fun j : Fin n => ∀ i, i < j → f i ≠ f j).card
      + (Finset.univ.filter fun j : Fin n => ¬ ∀ i, i < j → f i ≠ f j).card = n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn f
      (Finset.univ.filter fun j : Fin n => ∀ i, i < j → f i ≠ f j) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hb.2 a h)
    · exact h
    · exact absurd hab.symm (ha.2 b h)
  have hfirst : (Finset.univ.filter fun j : Fin n => ∀ i, i < j → f i ≠ f j).card
      ≤ (Finset.image f Finset.univ).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hrep : ((Finset.univ.filter
      fun j : Fin n => ¬ ∀ i, i < j → f i ≠ f j).card : ℝ≥0∞) ≤ collisionCount f := by
    have hsubimg : (Finset.univ.filter fun j : Fin n => ¬ ∀ i, i < j → f i ≠ f j)
        ⊆ Finset.image Prod.snd ((Finset.batchPairs n).filter fun q => f q.1 = f q.2) := by
      intro j hj
      rw [Finset.mem_filter, not_forall] at hj
      obtain ⟨i, hi⟩ := hj.2
      rw [Classical.not_imp, not_not] at hi
      exact Finset.mem_image.2 ⟨(i, j),
        Finset.mem_filter.2 ⟨Finset.mem_batchPairs.2 hi.1, hi.2⟩, rfl⟩
    have hcard : (Finset.univ.filter fun j : Fin n => ¬ ∀ i, i < j → f i ≠ f j).card
        ≤ ((Finset.batchPairs n).filter fun q => f q.1 = f q.2).card :=
      le_trans (Finset.card_le_card hsubimg) Finset.card_image_le
    have hone : ∀ q ∈ (Finset.batchPairs n).filter fun q => f q.1 = f q.2,
        agreeInd {q.1, q.2} f = 1 := by
      intro q hq
      rw [Finset.mem_filter] at hq
      refine agreeInd_eq_one fun k hk l hl => ?_
      have hval : ∀ m ∈ ({q.1, q.2} : Finset (Fin n)), f m = f q.1 := by
        intro m hm
        rcases Finset.mem_insert.1 hm with h | h
        · rw [h]
        · rw [Finset.mem_singleton.1 h, hq.2]
      rw [hval k hk, hval l hl]
    have hle : ((((Finset.batchPairs n).filter fun q => f q.1 = f q.2).card : ℕ) : ℝ≥0∞)
        ≤ collisionCount f := by
      rw [collisionCount]
      refine le_trans (le_of_eq ?_)
        (Finset.sum_le_sum_of_subset
          (Finset.filter_subset (fun q => f q.1 = f q.2) (Finset.batchPairs n)))
      rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_trans (by exact_mod_cast hcard) hle
  have hn : ((Finset.univ.filter fun j : Fin n => ∀ i, i < j → f i ≠ f j).card : ℝ≥0∞)
      + ((Finset.univ.filter fun j : Fin n => ¬ ∀ i, i < j → f i ≠ f j).card : ℝ≥0∞)
        = (n : ℝ≥0∞) := by
    rw [← Nat.cast_add, hsplit]
  rw [← hn]
  exact add_le_add (by exact_mod_cast hfirst) hrep

/-! ### The min-entropy end of the ladder -/

/-- **The min-entropy diversity** — the ladder's far end: the reciprocal of the
largest derivation probability. -/
noncomputable def minEntropyDiversity (L : ProperLaw G) (R : V) : ℝ≥0∞ :=
  (MostProbableDerivation.maxMass L R)⁻¹

omit [DecidableEq V] in
/-- The collision mass never exceeds the largest single derivation probability. -/
theorem derivMass_two_le_maxMass (L : ProperLaw G) (R : V) :
    GradedMass.derivMass L 2 R ≤ MostProbableDerivation.maxMass L R := by
  have hpow := derivMass_natCast_eq_tsum_pow L 2 R
  rw [Nat.cast_ofNat] at hpow
  have hsq : GradedMass.derivMass L 2 R
      = ∑' w : G.Derivation R, DerivationLaw.derivMass L w * DerivationLaw.derivMass L w := by
    rw [hpow]
    exact tsum_congr fun w => pow_two _
  rw [hsq]
  refine le_trans (ENNReal.tsum_le_tsum fun w =>
    mul_le_mul' (le_refl (DerivationLaw.derivMass L w)) (MostProbableDerivation.weight_le_maxMass L
        w)) ?_
  rw [ENNReal.tsum_mul_right]
  exact le_trans (mul_le_mul' (mass_le_one L R) (le_refl _)) (le_of_eq (one_mul _))

omit [DecidableEq V] in
/-- **The min-entropy diversity is at most the collision diversity.** It is at most every rung of
order above one by `minEntropyDiversity_le_renyiDiversity`. -/
theorem minEntropyDiversity_le_collisionDiversity (L : ProperLaw G) (R : V) :
    minEntropyDiversity L R ≤ collisionDiversity L R := by
  rw [minEntropyDiversity, collisionDiversity]
  exact ENNReal.inv_le_inv.2 (derivMass_two_le_maxMass L R)

/-- A subcritical law has a derivation from every rule. -/
theorem nonempty_derivation_of_isSubcritical (L : ProperLaw G)
    (hsub : IsSubcritical L) (R : V) : Nonempty (G.Derivation R) := by
  by_contra hcon
  rw [not_nonempty_iff] at hcon
  have hzero : mass L R = 0 := tsum_empty
  rw [mass_eq_one L hsub R] at hzero
  exact one_ne_zero hzero

omit [DecidableEq V] in
/-- A law that is constant on derivations attains that constant as its maximum. Here the rule has a
derivation. -/
theorem maxMass_eq_of_forall_weight_eq (L : ProperLaw G) {R : V}
    (hne : Nonempty (G.Derivation R)) {c : ℝ≥0∞}
    (hc : ∀ w : G.Derivation R, DerivationLaw.derivMass L w = c) :
    MostProbableDerivation.maxMass L R = c := by
  rw [MostProbableDerivation.maxMass, iSup_congr hc]
  exact iSup_const

end DerivationLaw

/-! ### The two readings of a batch's collision count -/

namespace BatchCollision

open MeasureTheory

/-- **A batch of `N` has at most `N` choose two coinciding pairs**: the colliding pairs are among
the pairs of positions. -/
theorem collisionCount_le_choose {T : Type*} {N : ℕ} (ω : Fin N → T) :
    Draws.collisionCount ω ≤ N.choose 2 := by
  classical
  rw [Draws.collisionCount_eq, ← DerivationLaw.card_batchPairs N, Finset.batchPairs]
  refine Finset.card_le_card fun q hq => ?_
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.1⟩

open scoped Classical in
/-- **The two readings of the number of coinciding pairs agree.** The `ℕ`-valued count of pairs
of positions `i < j` carrying the same value, read in `[0, ∞]`, is the sum of the agreement
indicators over the pairs of positions. -/
theorem collisionCount_cast {T : Type*} {N : ℕ} (ω : Fin N → T) :
    (Draws.collisionCount ω : ℝ≥0∞) = DerivationLaw.collisionCount ω := by
  classical
  rw [DerivationLaw.collisionCount, Draws.collisionCount_eq,
    ← Finset.sum_filter_add_sum_filter_not (Finset.batchPairs N)
      (fun q => ω q.1 = ω q.2)]
  have h1 : ∀ q ∈ (Finset.batchPairs N).filter (fun q => ω q.1 = ω q.2),
      DerivationLaw.agreeInd {q.1, q.2} ω = 1 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    refine DerivationLaw.agreeInd_eq_one fun k hk l hl => ?_
    have hval : ∀ m ∈ ({q.1, q.2} : Finset (Fin N)), ω m = ω q.1 := by
      intro m hm
      rcases Finset.mem_insert.1 hm with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h, hq.2]
    rw [hval k hk, hval l hl]
  have h2 : ∀ q ∈ (Finset.batchPairs N).filter (fun q => ¬ ω q.1 = ω q.2),
      DerivationLaw.agreeInd {q.1, q.2} ω = 0 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    exact DerivationLaw.agreeInd_eq_zero fun hall => hq.2 (hall q.1
      (Finset.mem_insert_self _ _) q.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const_zero,
    add_zero, nsmul_eq_mul, mul_one, Finset.batchPairs, Finset.filter_filter]

/-- **A batch never repeats more often than it collides.** Every position that repeats an earlier
one is the second half of a colliding pair, so the batch size less the number of distinct values
is at most the number of coinciding pairs. -/
theorem repeats_le_collisionCount {T : Type*} {N : ℕ} (ω : Fin N → T) :
    Draws.repeats ω ≤ Draws.collisionCount ω := by
  classical
  have hcard : (Finset.image ω Finset.univ).card = ProbabilityTheory.Occupancy.distinctCount ω := by
    rw [ProbabilityTheory.Occupancy.distinctCount, ← Set.ncard_coe_finset, Finset.coe_image,
        Finset.coe_univ,
      Set.image_univ]
  have h := DerivationLaw.card_le_card_image_add_collisionCount ω
  rw [hcard, ← collisionCount_cast ω, ← Nat.cast_add] at h
  have hN : N ≤ ProbabilityTheory.Occupancy.distinctCount ω + Draws.collisionCount ω := by
      exact_mod_cast h
  rw [Draws.repeats_eq]
  omega

/-- **The number of coinciding pairs of a batch is square integrable**: it is bounded by the number
of pairs of positions. Here the batch is drawn from the product of copies of one probability
measure. -/
theorem memLp_collisionCount {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (ν : Measure T) [IsProbabilityMeasure ν] (N : ℕ) :
    MemLp (fun x : Fin N → T => (Draws.collisionCount x : ℝ)) 2
      (Measure.pi fun _ : Fin N => ν) :=
  (memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable (N.choose 2 : ℝ)
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast collisionCount_le_choose x)).mono_exponent le_top

end BatchCollision

open PricedGrammars.DerivationLaw in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass MostProbableDerivation in
/-- **The graded mass at an order at least one is at most the largest derivation weight raised
to the excess order.** -/
theorem DerivationLaw.derivMass_le_maxMass_rpow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G) {k : ℝ} (hk : (1 : ℝ) ≤ k)
    (R : V) : PricedGrammars.GradedMass.derivMass L k R ≤
    PricedGrammars.MostProbableDerivation.maxMass L R ^ (k - (1 : ℝ)) := by
  have hstep : ∀ w : G.Derivation R,
      DerivationLaw.derivMass L w ^ k ≤ DerivationLaw.derivMass L w * maxMass L R ^ (k - 1) := by
    intro w
    have hk1 : k = 1 + (k - 1) := by ring
    have hsplit : DerivationLaw.derivMass L w ^ k = DerivationLaw.derivMass L w
        * DerivationLaw.derivMass L w ^ (k - 1) := by
      conv_lhs => rw [hk1]
      rw [ENNReal.rpow_add_of_nonneg (1 : ℝ) (k - 1) zero_le_one (by linarith), ENNReal.rpow_one]
    rw [hsplit]
    gcongr
    exact weight_le_maxMass L w
  calc GradedMass.derivMass L k R ≤ ∑' w : G.Derivation R, DerivationLaw.derivMass L w * maxMass L R
      ^ (k - 1)
      :=
        ENNReal.tsum_le_tsum hstep
    _ = mass L R * maxMass L R ^ (k - 1) := ENNReal.tsum_mul_right
    _ ≤ 1 * maxMass L R ^ (k - 1) := by gcongr; exact mass_le_one L R
    _ = maxMass L R ^ (k - 1) := one_mul _

open PricedGrammars.DerivationLaw in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass MostProbableDerivation in
/-- **Every rung strictly above order one is at least the far end of the ladder.** -/
theorem DerivationLaw.minEntropyDiversity_le_renyiDiversity {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G) {k : ℝ} (hk : (1 : ℝ) < k)
    (R : V) : PricedGrammars.DerivationLaw.minEntropyDiversity L R ≤
    PricedGrammars.DerivationLaw.renyiDiversity L k R := by
  have hM : GradedMass.derivMass L k R ^ (1 / (k - 1)) ≤ maxMass L R := by
    calc GradedMass.derivMass L k R ^ (1 / (k - 1))
        ≤ (maxMass L R ^ (k - 1)) ^ (1 / (k - 1)) :=
          ENNReal.rpow_le_rpow (derivMass_le_maxMass_rpow L hk.le R) (by positivity)
      _ = maxMass L R := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
  rw [minEntropyDiversity, DerivationLaw.renyiDiversity,
    show (1 : ℝ) / (1 - k) = -(1 / (k - 1)) by rw [show (1 : ℝ) - k = -(k - 1) by ring]; field_simp,
    ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr hM

open PricedGrammars.DerivationLaw in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass MostProbableDerivation in
/-- **A law that gives every derivation the same nonzero weight has finitely many derivations.**
Here `L` is subcritical. -/
theorem DerivationLaw.finite_derivation_of_forall_weight_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical L) {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass L w ≠ (0 : ENNReal))
    (h : ∀ (w w' : G.Derivation R), PricedGrammars.DerivationLaw.derivMass L w =
      PricedGrammars.DerivationLaw.derivMass L w') :
    Finite (G.Derivation R) := by
  rw [← not_infinite_iff_finite]
  intro hinf
  obtain ⟨w₀⟩ := nonempty_derivation_of_isSubcritical L hsub R
  have htop : mass L R = ⊤ := by
    have hconst : mass L R = ∑' _ : G.Derivation R, DerivationLaw.derivMass L w₀ := tsum_congr fun w
        => h w w₀
    rw [hconst]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (hpos w₀)
  rw [mass_eq_one L hsub R] at htop
  exact ENNReal.one_ne_top htop

open PricedGrammars.DerivationLaw in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass MostProbableDerivation in
/-- **The collision mass reaches the largest derivation weight exactly at a uniform law.** Here `L`
is subcritical and gives no derivation from `R` the mass zero. -/
theorem DerivationLaw.derivMass_two_eq_maxMass_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical L) {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass L w ≠ (0 : ENNReal)) :
    PricedGrammars.GradedMass.derivMass L (2 : ℝ) R =
    PricedGrammars.MostProbableDerivation.maxMass L R ↔ ∀ (w w' : G.Derivation R),
    PricedGrammars.DerivationLaw.derivMass L w =
    PricedGrammars.DerivationLaw.derivMass L w' := by
  obtain ⟨w₀⟩ := nonempty_derivation_of_isSubcritical L hsub R
  have hpow : GradedMass.derivMass L 2 R = ∑' w : G.Derivation R, DerivationLaw.derivMass L w
      * DerivationLaw.derivMass L w := by
    have h2 := derivMass_natCast_eq_tsum_pow L 2 R
    rw [Nat.cast_ofNat] at h2
    rw [h2]
    exact tsum_congr fun w => sq (DerivationLaw.derivMass L w)
  have hconst : ∀ c : ℝ≥0∞, ∑' _w : G.Derivation R, DerivationLaw.derivMass L _w * c = c := by
    intro c
    calc ∑' w : G.Derivation R, DerivationLaw.derivMass L w * c = mass L R * c
        := ENNReal.tsum_mul_right
      _ = c := by rw [mass_eq_one L hsub R, one_mul]
  constructor
  · intro heq w w'
    have hall : ∀ w : G.Derivation R, DerivationLaw.derivMass L w = maxMass L R := by
      intro w₁
      by_contra hne
      have hlt : DerivationLaw.derivMass L w₁ < maxMass L R := lt_of_le_of_ne (weight_le_maxMass L
          w₁) hne
      have hw₁ : DerivationLaw.derivMass L w₁ * DerivationLaw.derivMass L w₁
          < DerivationLaw.derivMass L w₁ * maxMass L R := by
        have h := ENNReal.mul_lt_mul_left (a := DerivationLaw.derivMass L w₁) (hpos w₁)
          (ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w₁)) hlt
        rwa [mul_comm (maxMass L R) (DerivationLaw.derivMass L w₁)] at h
      have hfin : ∑' w : G.Derivation R, DerivationLaw.derivMass L w * DerivationLaw.derivMass L w ≠
          ⊤ := by
        rw [← hpow, heq]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top
          ((maxMass_le_mass L R).trans (mass_le_one L R))
      have hle : ∀ w : G.Derivation R,
          DerivationLaw.derivMass L w * DerivationLaw.derivMass L w ≤ DerivationLaw.derivMass L w
              * maxMass L R := by
        intro w
        gcongr
        exact weight_le_maxMass L w
      have hstrict := ENNReal.tsum_lt_tsum (i := w₁) hfin hle hw₁
      rw [← hpow, hconst (maxMass L R), heq] at hstrict
      exact lt_irrefl _ hstrict
    rw [hall w, hall w']
  · intro h
    rw [hpow, maxMass_eq_of_forall_weight_eq L ⟨w₀⟩ fun w => h w w₀]
    calc ∑' w : G.Derivation R, DerivationLaw.derivMass L w * DerivationLaw.derivMass L w
        = ∑' w : G.Derivation R, DerivationLaw.derivMass L w * DerivationLaw.derivMass L w₀
            := tsum_congr fun w => by rw [h w w₀]
      _ = DerivationLaw.derivMass L w₀ := hconst (DerivationLaw.derivMass L w₀)

open PricedGrammars.DerivationLaw in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass MostProbableDerivation in
/-- **The far end of the ladder meets the collision rung exactly at a uniform law.** Here `L` is
subcritical and gives no derivation from `R` the mass zero. -/
theorem DerivationLaw.minEntropyDiversity_eq_collisionDiversity_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical L) {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass L w ≠ (0 : ENNReal)) :
    PricedGrammars.DerivationLaw.minEntropyDiversity L R =
    PricedGrammars.DerivationLaw.collisionDiversity L R ↔ ∀ (w w' : G.Derivation R),
    PricedGrammars.DerivationLaw.derivMass L w =
    PricedGrammars.DerivationLaw.derivMass L w' := by
  rw [← derivMass_two_eq_maxMass_iff L hsub hpos, minEntropyDiversity, collisionDiversity]
  constructor
  · intro h
    have := congrArg (·⁻¹) h
    simpa using this.symm
  · intro h; rw [h]

end PricedGrammars
