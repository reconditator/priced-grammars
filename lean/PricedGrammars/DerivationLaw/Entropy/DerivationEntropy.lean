/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.DerivationLaw.Entropy.CountableResidual
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.DerivationLaw.Divergence.TreeTailDivergence
import PricedGrammars.DerivationLaw.Entropy.DiversityGlobal
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The entropy of the derivation law

A probability assignment on a skeleton induces a law on the complete derivations from each rule, and
that law has an entropy: an infinite sum over derivations. The log-diversity `logDiversity` of the
same assignment is a finite linear solve on the grammar. This module proves that they are the same
number at a spectrally subcritical proper assignment.

**One assembly, two readings.** Everything here runs on a single interchange.
A derivation accumulates one unit of a per-production quantity each time it uses
that production, so the law's average of the accumulated total is the
visit-weighted total of the rows' own averages — the production index is finite
and each production's expected count is finite because its rule's expected visits
are. Read at the negated logarithm of the assignment itself the interchange gives
the entropy; read at the log-likelihood ratio against a second assignment it is the
divergence decomposition `VisitKL.treeDivergence_eq`, restated here as
`treeDivergence_eq_sum_visits_mul`. At a single row, the entropy is the cross entropy against
a positive row less the row divergence (`ruleEntropy_eq_crossEntropy_sub_rowKL`).

**The objects.** The entropy of a countably supported derivation law is
`CountableResidual.treeEntropy`, in the extended nonnegative reals; the derivation law of an
assignment is `ResidualLedger.lawOf`, with likelihood `ResidualLedger.treeProb`. This module
computes that entropy at the derivation law of an assignment and reads the diversity off it.

**The identity is stated where it is total.** In the extended nonnegative reals the entropy
identity needs only a proper assignment whose induced law is subcritical: no finiteness
hypothesis enters, and both sides agree whether or not the expected visits are finite.
Finiteness enters when the identity is moved to the reals, and there it is supplied by
spectral subcriticality of the assignment, as it is for the log-diversity. The real form then
says the log-diversity *is* the entropy of the law over derivations.

**The law is uniform where the grammar is acyclic.** At a positive field which is its own
base law's diversity, on a productive grammar, a rule all of whose productions leave
their component prices each production in proportion to what it carries. Running that down a
derivation makes the factors telescope: every complete derivation of an acyclic closure
carries the same probability, one over the rule's diversity, and those
probabilities total one. That is what licenses reading the diversity there as the
number of derivations.

## Main results

* `PricedGrammars.DerivationLaw.treeEntropy_eq_sum_expVisits_mul` — the
  entropy of the derivation law is the visit-weighted total of the rules' own
  entropies, in the extended nonnegative reals, for a proper assignment whose induced law is
  subcritical, with no finiteness hypothesis.
* `PricedGrammars.DerivationLaw.toReal_treeEntropy_eq_sum_visits_mul`,
  `PricedGrammars.DerivationLaw.treeEntropy_lawOf_ne_top` — the same
  identity over the reals at a spectrally subcritical proper assignment, and the finiteness
  (from finite expected visits) that lets it descend.
* `PricedGrammars.DerivationLaw.logDiversity_eq_toReal_treeEntropy` —
  at a spectrally subcritical proper assignment the log-diversity is the entropy.
* `PricedGrammars.DerivationLaw.treeDivergence_eq_sum_visits_mul` — the visit-weighted
  divergence decomposition in the real visit vector, at a spectrally subcritical proper
  assignment against a strictly positive one.
* `PricedGrammars.DerivationLaw.ruleEntropy_eq_crossEntropy_sub_rowKL` — a row's
  entropy is its cross entropy against a strictly positive row less the row divergence.
* `PricedGrammars.DerivationLaw.treeProb_mul_diversity_eq_one_of_acyclicBelow` —
  at the charged base at a positive field equal to its own base law's diversity, on a
  productive grammar, every complete derivation of an acyclic closure has likelihood
  one over its start rule's diversity.
* `PricedGrammars.DerivationLaw.tsum_inv_diversity_eq_one_of_acyclicBelow` — under the
  same hypotheses and a nonempty rule type, those likelihoods total one: the diversity counts
  the derivations.
* `PricedGrammars.EntropyLedger.treeEntropy_eq_tsum_ofReal`,
  `PricedGrammars.EntropyLedger.treeEntropy_ne_top`,
  `PricedGrammars.EntropyLedger.derivationEntropy_eq_toReal_treeEntropy`
  — the bridge between the extended-real entropy of the derivation law and the
  real one: the extended-real entropy is the series of the entropy integrands of
  the derivation likelihoods, it is finite at a subcritical proper assignment,
  and the real entropy is its `toReal`.
* `DivergenceRigidity.treeDivergence_eq_zero_iff` — when every rule is reachable from the start
  (`Skeleton.IsPreconditioned` of `GrammarSkeleton`), the divergence of a proper, strictly
  positive, subcritical law from a proper, strictly positive law is zero exactly when the two are
  equal.
* `CrossAgreement.rowKL_uniform_eq` — the divergence of a row summing to one from the uniform
  row is `ln n_R` less the row's entropy.
* `Skeleton.PricedGrammar.derivationEntropy` and its unfolding
  `Skeleton.PricedGrammar.derivationEntropy_eq` — the entropy of the derivation law of a
  priced grammar is the entropy at its pricing output.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type of rules; a derivation is a finite
  tree of productions from a rule, and the entropy is that of the law over derivations, not over
  strings.
* **The assignment is an input.** The identities take any row family `Q` that is nonnegative and
  sums to one at every rule — for instance the pricing output of a charge and a share vector. The
  module measures the law `Q` induces; it does not build one.
* **Subcriticality.** The extended-real identity assumes the induced law subcritical; the real
  forms assume the assignment matrix has spectral radius below one (`IsSubcriticalLaw` in
  `EntropyLedger.treeEntropy_ne_top`).
* **Extended reals first.** The entropy lives in `ℝ≥0∞`; the real entropy is its `toReal`.
* **Which visitation.** `CriticalVisits.visits G Q s R` is the real visit vector: by its
  definition the real part of `ExpectedCounts.expVisits` at the weight of `ResidualLedger.lawOf G
  Q`. At proper rows that is `(LawVisitation.visits Q s R).toReal`, the visitation of
  `LawVisitation` (through `LawVisitation.visits_eq_expVisits_lawOf`), and under spectral radius
  below one it is `Skeleton.expectedVisits` (`DivergenceRigidity.visits_eq_expectedVisits`).

## Scope

The entropy identity and its real form hold for every proper assignment under the
subcriticality above, with no positivity or productivity hypothesis; the divergence forms
also need the second assignment strictly positive. No bound on the entropy is stated. The
uniformity of the law over derivations and the reading of the diversity as a derivation count
hold only at the charged base at a strictly positive field equal to its own base law's
diversity, on a productive grammar, and only for rules whose whole closure is
acyclic; the counting form also takes a nonempty rule type. Nothing is claimed at another
field or on a cyclic closure. `DivergenceRigidity.treeDivergence_eq_zero_iff` needs every rule
reachable from the start.

## Implementation notes

### Why the entropy identity is proved twice

The extended-real form is proved first and directly, because there every term is
nonnegative: a production's share is at most one, so its negated logarithm is
nonnegative, the expansion of the entropy integrand over productions is an
identity between sums of nonnegative quantities, and the interchange is free.
Finiteness is then a *corollary* of the identity rather than an input to it, and
the real form follows by moving a finite sum of finite products to the reals. The
other option — proving the real form directly and deducing finiteness afterwards —
needs the summability before it can state anything.

### The route to the entropy decomposition

The decomposition is proved by the one-step count identity — each visit to a rule applies one
production drawn from that rule's own row, so a production's expected count is its rule's
expected visits times its share — and not by a filtration and a stopping time. The two
arguments prove the same statement; the first has a short proof because the count identity,
the interchange and the summability are available, and the second has no cheap form.

## Tags

entropy, derivation tree, skeleton, offspring law, visit count, diversity,
Kullback-Leibler divergence, cross entropy, uniform law
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Matrix

namespace PricedGrammars

namespace DerivationLaw

open PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ExpectedCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The entropy integrand of a derivation -/

omit [DecidableEq V] in
/-- **A production of a probability row has nonpositive logarithm.** A row
sums to one, so the production's share is at most one. -/
theorem neg_log_nonneg_of_sum_eq_one (G : Skeleton V) {Q : ∀ R : V, G.Production R → ℝ}
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (R : V) (p : G.Production R)
        :
    0 ≤ -Real.log (Q R p) := by
  have hle : Q R p ≤ 1 := by
    rw [← hQnorm R]
    exact Finset.single_le_sum (fun q _ => hQnn R q) (Finset.mem_univ p)
  exact neg_nonneg.mpr (Real.log_nonpos (hQnn R p) hle)

omit [DecidableEq V] in
/-- **The entropy integrand of a derivation, expanded over productions.** The
likelihood of a derivation is the product of the shares of the productions it
uses, so its own entropy contribution is the count-weighted total of the shares'
negated logarithms. On the degenerate derivations — those using a production of
zero share, where the logarithm of the likelihood is not the sum of the
logarithms — both sides vanish because the likelihood does, so no positivity of
the assignment is needed. -/
theorem negMulLog_treeProb_eq_sum (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    {s : V} (t : G.Derivation s) :
    Real.negMulLog (ResidualLedger.treeProb G Q t)
      = ∑ e : Σ T : V, G.Production T, (-Real.log (Q e.1 e.2))
          * (ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ)) := by
  classical
  by_cases hz : ∀ (T : V) (q : G.Production T), ResidualLedger.prodCount G q t ≠ 0 → Q T q ≠ 0
  · rw [Real.negMulLog, ResidualLedger.log_treeProb G Q t hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rw [not_forall] at hz
    obtain ⟨T, hT⟩ := hz
    rw [not_forall] at hT
    obtain ⟨q, hq⟩ := hT
    rw [Classical.not_imp, not_not] at hq
    have h0 : ResidualLedger.treeProb G Q t = 0 := by
      rw [ResidualLedger.treeProb_eq_prod_pow]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨T, q⟩ : Σ U : V, G.Production U)) ?_
      rw [hq.2]
      exact zero_pow hq.1
    rw [h0, Real.negMulLog_zero]
    exact (Finset.sum_eq_zero fun e _ => by rw [zero_mul, mul_zero]).symm

omit [DecidableEq V] in
/-- For a proper row table `Q`, with `P(t)` the probability of the derivation `t` under it,
`−P(t)·ln P(t)` in `[0, ∞]` is the sum over the productions `p` of `−ln Q(p)` times the derivation's
probability and its number of uses of `p`; every term is nonnegative, a probability being at most
one. -/
theorem ofReal_negMulLog_treeProb_eq_sum (G : Skeleton V)
    {Q : ∀ R : V, G.Production R → ℝ} (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) {s : V}
    (t : G.Derivation s) :
    ENNReal.ofReal (Real.negMulLog (ResidualLedger.treeProb G Q t))
      = ∑ e : Σ T : V, G.Production T, ENNReal.ofReal (-Real.log (Q e.1 e.2))
          * ENNReal.ofReal
              (ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ)) := by
  rw [negMulLog_treeProb_eq_sum G Q t,
    ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (neg_log_nonneg_of_sum_eq_one G hQnn hQnorm e.1 e.2)
        (mul_nonneg (ResidualLedger.treeProb_nonneg G hQnn t) (Nat.cast_nonneg _))]
  exact Finset.sum_congr rfl fun e _ =>
    ENNReal.ofReal_mul (neg_log_nonneg_of_sum_eq_one G hQnn hQnorm e.1 e.2)

/-! ### The derivation law of an assignment, and its expected counts -/

omit [DecidableEq V] in
/-- The entropy of the derivation law of an assignment is the entropy series of the assignment's own
likelihoods. Here the assignment is nonnegative and sums to one at every rule. -/
theorem treeEntropy_lawOf_eq_tsum (G : Skeleton V) {Q : ∀ R : V, G.Production R → ℝ}
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (s : V) :
    CountableResidual.treeEntropy G
        (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)
      = ∑' t : G.Derivation s,
          ENNReal.ofReal (Real.negMulLog (ResidualLedger.treeProb G Q t)) := by
  rw [CountableResidual.treeEntropy]
  exact tsum_congr fun t => by rw [VisitKL.toReal_weight_lawOf hQnn hQnorm]

/-- The expected count of a production, read on the likelihoods. Here the assignment is nonnegative
and sums to one at every rule. -/
theorem tsum_ofReal_treeProb_mul_prodCount (G : Skeleton V)
    {Q : ∀ R : V, G.Production R → ℝ} (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) {s T : V}
    (q : G.Production T) :
    (∑' t : G.Derivation s, ENNReal.ofReal
        (ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G q t : ℝ)))
      = expCount G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) q := by
  rw [VisitKL.expCount_def]
  refine tsum_congr fun t => ?_
  rw [ENNReal.ofReal_mul (ResidualLedger.treeProb_nonneg G hQnn t),
    VisitKL.weight_lawOf hQnn hQnorm, ← ResidualLedger.prodCount_cast G q t,
    ENNReal.ofReal_natCast]

/-! ### The entropy of the derivation law is the visit-weighted entropy total -/

/-- **The entropy of the derivation law is the visit-weighted total of the rules'
own entropies.** Each visit to a rule spends that rule's row entropy once, so the
entropy of a whole derivation, averaged over the law, is the expected number of
visits to each rule against that rule's own entropy.

The statement is in the extended nonnegative reals and needs no finiteness: both
sides are total, and the identity holds whether or not the expected visits are
finite. The one hypothesis beyond the assignment being a probability assignment
is subcriticality of the law it induces, which is what makes each production's
expected count its rule's expected visits times the production's share. -/
theorem treeEntropy_eq_sum_expVisits_mul (G : Skeleton V)
    {Q : ∀ R : V, G.Production R → ℝ} (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (s : V) :
    CountableResidual.treeEntropy G
        (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)
      = ∑ R : V, expVisits G (fun w : G.Derivation s =>
          derivMass (ResidualLedger.lawOf G Q) w) R * ENNReal.ofReal (ruleEntropy G Q R) := by
  classical
  have hrow : ∀ (R : V) (p : G.Production R),
      ENNReal.ofReal (-Real.log (Q R p)) * ENNReal.ofReal (Q R p)
        = ENNReal.ofReal (Real.negMulLog (Q R p)) := by
    intro R p
    rw [← ENNReal.ofReal_mul (neg_log_nonneg_of_sum_eq_one G hQnn hQnorm R p), Real.negMulLog]
    exact congrArg ENNReal.ofReal (by ring)
  have hgroup : ∀ e : Σ T : V, G.Production T,
      ENNReal.ofReal (-Real.log (Q e.1 e.2))
          * expCount G (fun w : G.Derivation s =>
              derivMass (ResidualLedger.lawOf G Q) w) e.2
        = expVisits G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) e.1
              * ENNReal.ofReal (Real.negMulLog (Q e.1 e.2)) := by
    intro e
    rw [VisitKL.expCount_eq_expVisits_mul (ResidualLedger.lawOf G Q) hsub e.2 s,
      TiltSupersolution.productionLaw_lawOf hQnn hQnorm, ← mul_assoc, mul_comm
        (ENNReal.ofReal (-Real.log (Q e.1 e.2)))
        (expVisits G (fun w : G.Derivation s =>
          derivMass (ResidualLedger.lawOf G Q) w) e.1), mul_assoc, hrow e.1 e.2]
  rw [treeEntropy_lawOf_eq_tsum G hQnn hQnorm s,
    tsum_congr fun t => ofReal_negMulLog_treeProb_eq_sum G hQnn hQnorm t,
    Summable.tsum_finsetSum fun (_ : Σ T : V, G.Production T) _ => ENNReal.summable,
    Finset.sum_congr rfl fun (e : Σ T : V, G.Production T) _ => by
      rw [ENNReal.tsum_mul_left, tsum_ofReal_treeProb_mul_prodCount G hQnn hQnorm,
        hgroup e],
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  change (∑ p : G.Production R, expVisits G (fun w : G.Derivation s =>
      derivMass (ResidualLedger.lawOf G Q) w) R * ENNReal.ofReal (Real.negMulLog (Q R p)))
    = expVisits G (fun w : G.Derivation s =>
        derivMass (ResidualLedger.lawOf G Q) w) R * ENNReal.ofReal (ruleEntropy G Q R)
  rw [← Finset.mul_sum, ruleEntropy_def,
    ENNReal.ofReal_sum_of_nonneg fun p _ => Real.negMulLog_nonneg (hQnn R p) (by
      rw [← hQnorm R]
      exact Finset.single_le_sum (fun q _ => hQnn R q) (Finset.mem_univ p))]

/-- **The entropy of the derivation law is finite when the expected visits are.** The visit-weighted
total has one term per rule, each a finite product. Here `Q` is proper and subcritical. -/
theorem treeEntropy_lawOf_ne_top (G : Skeleton V) {Q : ∀ R : V, G.Production R → ℝ}
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (s : V)
    (hfin : ∀ S : V, expVisits G (fun w : G.Derivation s =>
      derivMass (ResidualLedger.lawOf G Q) w) S ≠ ⊤) :
    CountableResidual.treeEntropy G
      (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) ≠ ⊤ := by
  rw [treeEntropy_eq_sum_expVisits_mul G hQnn hQnorm hsub]
  exact ENNReal.sum_ne_top.mpr fun R _ =>
    ENNReal.mul_ne_top (hfin R) ENNReal.ofReal_ne_top

/-- **The entropy of the derivation law, over the reals.** Under spectral subcriticality of a proper
assignment every expected visit count is finite, so the extended-real identity descends to the reals
in the visit vector's own letters. -/
theorem toReal_treeEntropy_eq_sum_visits_mul (G : Skeleton V)
    {Q : ∀ R : V, G.Production R → ℝ} (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    (CountableResidual.treeEntropy G
        (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)).toReal
      = ∑ R : V, CriticalVisits.visits G Q s R * ruleEntropy G Q R := by
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho
  have hfin : ∀ S : V, expVisits G (fun w : G.Derivation s =>
      derivMass (ResidualLedger.lawOf G Q) w) S ≠ ⊤ :=
    fun S => CriticalVisits.expVisits_ne_top hQnn hQnorm hrho s S
  rw [treeEntropy_eq_sum_expVisits_mul G hQnn hQnorm hsub,
    ENNReal.toReal_sum fun R _ => ENNReal.mul_ne_top (hfin R) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ruleEntropy_nonneg G Q hQnn hQnorm R),
    CriticalVisits.visits]

/-! ### The log-diversity is the entropy of the derivation law -/

/-- **The log-diversity is the entropy of the derivation law.** The left side is solved by linear
algebra on the grammar; the right side is an infinite sum over derivations. They are the same
number, because both are the visit-weighted total of the rules' own entropies. Here `Q` is proper
and subcritical. -/
theorem logDiversity_eq_toReal_treeEntropy (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    logDiversity G Q s
      = (CountableResidual.treeEntropy G
          (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)).toReal := by
  rw [toReal_treeEntropy_eq_sum_visits_mul G hQnn hQnorm hrho]
  exact logDiversity_eq_sum_visits_mul G Q hQnn hQnorm hrho s

/-! ### The divergence, in the visit vector's letters -/

/-- **The visit-weighted divergence decomposition**, restated in the visit vector's own letters.
`VisitKL.treeDivergence_eq` is stated with the extended-real visit table; this is the same statement
with the real visit vector the log-diversity uses, so that it and the entropy identity can be read
against each other. Here `Q` is proper and subcritical and `P` is strictly positive. -/
theorem treeDivergence_eq_sum_visits_mul (G : Skeleton V)
    {Q P : ∀ R : V, G.Production R → ℝ} (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    VisitKL.treeDivergence G s Q P
      = ∑ R : V, CriticalVisits.visits G Q s R * VisitKL.rowKL G Q P R :=
  VisitKL.treeDivergence_eq hQnn hQnorm hPpos
    (ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho) s
    fun S => CriticalVisits.expVisits_ne_top hQnn hQnorm hrho s S

/-! ### The entropy, the cross entropy and the divergence -/

omit [DecidableEq V] in
/-- **A row's entropy is its cross entropy against any positive row, less the row
divergence.** The productions of zero share contribute nothing to any of the
three totals, so no positivity of the first row is needed. -/
theorem ruleEntropy_eq_crossEntropy_sub_rowKL (G : Skeleton V)
    {Q P : ∀ R : V, G.Production R → ℝ} (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p) (R : V)
        :
    ruleEntropy G Q R
      = InformationTheory.crossEntropy Finset.univ (Q R) (P R) - VisitKL.rowKL G Q P R := by
  rw [ruleEntropy_def, InformationTheory.crossEntropy, VisitKL.rowKL, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hz : Q R p = 0
  · rw [hz, Real.negMulLog_zero]
    rw [zero_mul, zero_mul, neg_zero, sub_zero]
  · rw [Real.log_div hz (hPpos R p).ne', Real.negMulLog]
    ring

/-! ### The law is uniform over the derivations of an acyclic closure -/

/-- **A derivation of an acyclic closure has probability the reciprocal of its
start rule's diversity.** At a field which is its own base law's diversity, a
rule all of whose productions leave their component prices each production in
proportion to what it carries; running that down the derivation, the factors
telescope and every complete derivation of the closure carries exactly the same
probability, namely one over the diversity.

This is the derivation-level form of the row-level statement that the shares stand in the ratios of
what the productions carry: the induced law is uniform over the complete derivations, and the
diversity is the number of them. Here `G` is productive and the field `e` is strictly positive. -/
theorem treeProb_mul_diversity_eq_one_of_acyclicBelow (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive)
    (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S) {R : V}
    (hacyc : ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T) :
    ∀ {T : V} (t : G.Derivation T), T ∈ downClosure G {R} →
      ResidualLedger.treeProb G (Condensation.baseAssign G e) t
          * diversity G (Condensation.baseAssign G e) T = 1
  | T, .node p ch, hT => by
      have hexit : ∀ q : G.Production T, Condensation.IsExit G T q :=
        isExit_of_isAcyclicComponent G (hacyc T hT)
      have hprodpos : (0 : ℝ)
          < ∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult T p S :=
        Finset.prod_pos fun S _ => pow_pos (diversity_pos G _ S) _
      have hchild : ∀ c : Σ U : V, Fin (G.mult T p U),
          ResidualLedger.treeProb G (Condensation.baseAssign G e) (ch c.1 c.2)
            = (diversity G (Condensation.baseAssign G e) c.1)⁻¹ := fun c =>
        eq_inv_of_mul_eq_one_left
          (treeProb_mul_diversity_eq_one_of_acyclicBelow G e he hG hfe hacyc
            (ch c.1 c.2)
            (mem_downClosure_of_mult_ne_zero G {R} hT p
              (Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt).ne'))
      have hbrood : (∏ c : Σ U : V, Fin (G.mult T p U),
            diversity G (Condensation.baseAssign G e) c.1)
          = ∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult T p S :=
        (OffspringProduct.prod_pow_mult _ p).symm
      have hprod : (∏ c : Σ U : V, Fin (G.mult T p U),
            ResidualLedger.treeProb G (Condensation.baseAssign G e) (ch c.1 c.2))
          = (∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult T p S)⁻¹ := by
        rw [Finset.prod_congr rfl fun c _ => hchild c, Finset.prod_inv_distrib, hbrood]
      rw [ResidualLedger.treeProb, hprod, mul_comm
        (Condensation.baseAssign G e T p)
        ((∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult T p S)⁻¹),
        mul_assoc, baseAssign_mul_diversity_eq_prod_pow_of_forall_isExit G e he hG
          hfe hexit p]
      exact inv_mul_cancel₀ hprodpos.ne'

/-- **The diversity counts the derivations of an acyclic closure.** Every complete derivation
carries the same probability, one over the rule's diversity, and the probabilities total one — so
the diversity is the number of derivations, stated without any cardinality object standing between
the two. Here `G` is productive and the field `e` is strictly positive and equal at every rule to
the diversity of its own base law. -/
theorem tsum_inv_diversity_eq_one_of_acyclicBelow [Nonempty V] (G : Skeleton V)
    (e : V → ℝ) (he : ∀ S : V, 0 < e S) (hG : G.Productive)
    (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S) {R : V}
    (hacyc : ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T) {T : V}
    (hT : T ∈ downClosure G {R}) :
    (∑' _t : G.Derivation T, (diversity G (Condensation.baseAssign G e) T)⁻¹) = 1 := by
  have hproper := Condensation.chargedBase_proper G e he hG
    (ResidualLedger.lawOf G (Condensation.baseAssign G e))
    (fun _ p => ScoreRay.prodProb_lawOf
      (Condensation.baseAssign_nonneg G e he hG)
      (Condensation.sum_baseAssign G e he hG) p)
  rw [← tsum_congr fun t => eq_inv_of_mul_eq_one_left
      (treeProb_mul_diversity_eq_one_of_acyclicBelow G e he hG hfe hacyc t hT),
    TreeTail.tsum_treeProb (Condensation.baseAssign_nonneg G e he hG)
      (Condensation.sum_baseAssign G e he hG) T, hproper.2 T, ENNReal.toReal_one]

end DerivationLaw

/-! ### The real and the extended-real entropy of the derivation law -/

namespace EntropyLedger

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Law

variable [DecidableEq V] (G) {Q : G.ProdFun}

omit [DecidableEq V] in
/-- The extended-real entropy of the derivation law is the series of the entropy integrands of the
likelihoods, read through the multiset form. Here `Q` is proper. -/
theorem treeEntropy_eq_tsum_ofReal (hQ : G.IsProperLaw Q) (s : V) :
    CountableResidual.treeEntropy G
        (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) =
      ∑' τ : G.Derivation s, ENNReal.ofReal (Real.negMulLog (τ.prob Q)) := by
  rw [DerivationLaw.treeEntropy_lawOf_eq_tsum G hQ.1 hQ.2 s]
  exact tsum_congr fun τ => by rw [prob_eq_treeProb]

/-- The entropy of the derivation law of a subcritical proper assignment is finite. -/
theorem treeEntropy_ne_top (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    CountableResidual.treeEntropy G
      (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) ≠ ⊤ :=
  DerivationLaw.treeEntropy_lawOf_ne_top G hQ.1 hQ.2
    (ScoreRay.isSubcritical_lawOf hQ.1 hQ.2 hsub) s
    (fun S => CriticalVisits.expVisits_ne_top hQ.1 hQ.2 hsub s S)

omit [DecidableEq V] in
/-- The real entropy of the derivation law is the `toReal` of the extended-real one. Here `Q` is
proper. -/
theorem derivationEntropy_eq_toReal_treeEntropy (hQ : G.IsProperLaw Q) (s : V) :
    G.derivationEntropy Q s =
      (CountableResidual.treeEntropy G
        (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)).toReal := by
  rw [treeEntropy_eq_tsum_ofReal G hQ s,
    ENNReal.tsum_toReal_eq fun τ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun τ => (ENNReal.toReal_ofReal (negMulLog_prob_nonneg hQ τ)).symm

end Law

end EntropyLedger

open PricedGrammars.Skeleton in
/-- **A zero divergence determines the law on a reached skeleton.** When every rule is reachable
from `s`, the visit-weighted divergence from `s` of a proper, strictly positive, subcritical law `A`
from a proper, strictly positive law `B` is zero exactly when `A = B`. -/
theorem DivergenceRigidity.treeDivergence_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} (hpre : G.IsPreconditioned s)
    {A B : G.ProdFun} (hA : G.IsProperLaw A) (hApos : G.IsPositiveLaw A)
    (hAsub : G.IsSubcriticalLaw A) (hB : G.IsProperLaw B) (hBpos : G.IsPositiveLaw B) :
    PricedGrammars.VisitKL.treeDivergence G s A B = (0 : ℝ) ↔ A = B := by
  refine ⟨fun h => ?_, fun h => h ▸ VisitKL.treeDivergence_self G s A⟩
  rw [DerivationLaw.treeDivergence_eq_sum_visits_mul G hA.1 hA.2 hBpos hAsub
    s] at h
  have hnn : ∀ R ∈ (Finset.univ : Finset V),
      0 ≤ CriticalVisits.visits G A s R * VisitKL.rowKL G A B R := fun R _ =>
    mul_nonneg (CriticalVisits.visits_nonneg G A s R) (rowKL_nonneg hA hB hBpos R)
  funext R p
  have hR := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h R (Finset.mem_univ R)
  rw [visits_eq_expectedVisits hA hAsub] at hR
  have hvis := expectedVisits_pos_of_reach hA hApos hAsub (hpre R)
  exact eq_of_rowKL_eq_zero hA hB hBpos ((mul_eq_zero.1 hR).resolve_left hvis.ne') p

open MeasureTheory PricedGrammars.Skeleton in
/-- **Divergence from the uniform row**: for a row `θ` summing to one at a rule, `KL(θ_R ‖ uniform)
= ln n_R − H(θ_R)`. -/
theorem CrossAgreement.rowKL_uniform_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {θ : G.ProdFun} {R : V}
    (hsum : ∑ p, θ R p = (1 : ℝ)) : PricedGrammars.VisitKL.rowKL G θ (fun T _ ↦ (↑(G.n T) :
    ℝ)⁻¹) R = Real.log (↑(G.n R) : ℝ) - PricedGrammars.DerivationLaw.ruleEntropy G θ R :=
    by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hH := DerivationLaw.ruleEntropy_eq_crossEntropy_sub_rowKL G
    (Q := θ) (P := fun T _ => ((G.n T : ℝ))⁻¹)
    (fun T _ => inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨‹G.Production T›⟩))) R
  have hX : InformationTheory.crossEntropy Finset.univ (θ R) (fun _ => ((G.n R : ℝ))⁻¹)
      = Real.log (G.n R) := by
    unfold InformationTheory.crossEntropy
    simp only [Real.log_inv, mul_neg, neg_neg]
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [hH, hX]
  ring

open MeasureTheory in
/-- **The row entropy at a state**
`H_R = ln(n_R/Γ(R)) + Σ_p P(p|R)·ln γ_Γ(p) − Σ_p P(p|R)·ln m_p` at `(γ, m, Γ)`, with
`γ_Γ = prodChargeFun γ Γ` and `P = pricingOutput γ m Γ` (`Real.log` conventions). -/
noncomputable def Skeleton.rowEntropy {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (γ m : G.ProdFun) (Γ : V → ℝ) (R : V) : ℝ :=
  Real.log ((G.n R : ℝ) / Γ R)
    + ∑ p : G.Production R, G.pricingOutput γ m Γ R p * Real.log (G.prodChargeFun γ Γ R p)
    - ∑ p : G.Production R, G.pricingOutput γ m Γ R p * Real.log (m R p)

open MeasureTheory in
/-- **The row entropy** of a priced grammar, in solved-charge form. -/
noncomputable def Skeleton.PricedGrammar.rowEntropy {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) : V → ℝ :=
  G.rowEntropy P.charge P.shares P.solvedCharge

open MeasureTheory in
/-- **The entropy ledger** `H(·) = Σ_{k≥0} M^k H_·` of a charge `γ`, shares `m` and a vector `x` of
solved charges: the `Matrix.neumannSolve` of the mean matrix and the row entropy. JUNK VALUE: `0` at
every coordinate whose series is not summable. -/
noncomputable def Skeleton.entropyLedger {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) [DecidableEq V] (γ m : G.ProdFun) (x : V → ℝ) : V
    → ℝ :=
  (G.meanMat γ m x).neumannSolve (G.rowEntropy γ m x)

open MeasureTheory in
/-- **The entropy ledger** of a priced grammar. -/
noncomputable def Skeleton.PricedGrammar.entropyLedger {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] (P : G.PricedGrammar) : V → ℝ :=
  G.entropyLedger P.charge P.shares P.solvedCharge

open MeasureTheory in
/-- The entropy ledger of a priced grammar unfolds. -/
@[simp]
lemma Skeleton.PricedGrammar.entropyLedger_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] (P : G.PricedGrammar) :
    P.entropyLedger = G.entropyLedger P.charge P.shares P.solvedCharge := rfl

open MeasureTheory in
/-- The row entropy of a priced grammar unfolds. -/
@[simp]
lemma Skeleton.PricedGrammar.rowEntropy_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) : P.rowEntropy =
    G.rowEntropy P.charge P.shares P.solvedCharge := rfl

open MeasureTheory in
/-- Unfolding the row entropy. -/
lemma Skeleton.rowEntropy_eq {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (γ m : G.ProdFun) (Γ : V → ℝ) (R : V) :
    G.rowEntropy γ m Γ R = Real.log ((↑(G.n R) : ℝ) / Γ R) + ∑ p, G.pricingOutput γ m Γ R p *
    Real.log (G.prodChargeFun γ Γ R p) - ∑ p, G.pricingOutput γ m Γ R p * Real.log (m R p) :=
    rfl

/-- **The entropy of the derivation law** of a priced grammar from `s`. -/
noncomputable def Skeleton.PricedGrammar.derivationEntropy {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) (s : V) : ℝ :=
  G.derivationEntropy P.output s

open MeasureTheory in
/-- The derivation entropy of a priced grammar unfolds. -/
@[simp]
lemma Skeleton.PricedGrammar.derivationEntropy_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) (s : V) :
    P.derivationEntropy s = G.derivationEntropy P.output s := rfl

end PricedGrammars
