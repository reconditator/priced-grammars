/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution

/-!
# The visit-weighted divergence decomposition

The divergence between two derivation-tree laws on the same skeleton splits into
per-rule row divergences weighted by expected visit counts:

    KL(Q ‖ P) = Σ_R x_R(Q)·KL(Q(·∣R) ‖ P(·∣R)),

with `x(Q)` the vector of expected visits from the start rule. This file carries it for the
countably supported tree law of a proper assignment `Q` with subcritical tree law and finite
expected visit counts, against a strictly positive `P`; there the interchange has to be justified
rather than assumed.

## Main definitions

* `VisitKL.rowKL`, `VisitKL.treeDivergence`, `VisitKL.visitWeightedKL` — the
  per-rule row divergence, the derivation-level divergence, and the
  visit-weighted total.

## Main results

### The three ingredients

1. **The count identity** `𝔼_Q[count_p] = x_R(Q)·Q(p∣R)`
   (`expCount_eq_expVisits_mul`), at an arbitrary subcritical offspring law. It is
   `DerivationLaw.expect_derivProductionCount` of
   `PricedGrammars.DerivationLaw.BranchingProcess.Corpus`,
   proved there through
   the Neumann series of the mean matrix against proportional source vectors and stated with
   `PMF.expect`, rewritten with the expected counts `ExpectedCounts.expCount` and
   `ExpectedCounts.expVisits` of `ExpectedCounts`.
2. **The pointwise factorization** `Q(τ)·ln[Q(τ)/P(τ)] = Σ_p Q(τ)·count_p(τ)·ln(Q_p/P_p)`
   (`treeProb_mul_log_ratio`), at a strictly positive `P`. Stated as a product so that the
   degenerate derivations — those using a production of zero `Q`-probability, where the log-ratio
   identity itself fails — are covered by both sides vanishing. No strict positivity of `Q` is
   needed.
3. **The interchange.** The production index set is finite, so the swap is
   `Summable.tsum_finsetSum`; its hypothesis is summability of each
   `t ↦ Q(τ)·count_p(τ)`, which is exactly finiteness of that production's
   expected count, which is dominated by the rule's expected visit count. The
   decomposition assumes every expected visit count finite, as a hypothesis separate from
   subcriticality.

`treeDivergence_eq` is the assembly.

### Self-divergence

`rowKL_self` and `treeDivergence_self`: against itself every row divergence and the tree-level
divergence vanish, for every assignment — subcritical, critical or supercritical. So a reading
of the decomposition at a non-subcritical `Q` in which both sides are `+∞` needs a rule with a
divergent visit count *and* a strictly positive row divergence; at `P = Q` both sides are `0`.

### Contents

* `expCount_eq_expVisits_mul` — the count identity, at any subcritical offspring law.
* `weight_lawOf`, `toReal_weight_lawOf` — the tree law of an assignment over the
  reals.
* `rowKL`, `treeDivergence`, `treeProb_mul_log_ratio` — the two sides and the
  pointwise factorization.
* `toReal_expCount`, `summable_toReal_expCount`, `tsum_treeProb_mul_prodCount`,
  `summable_treeProb_mul_prodCount` — the summability layer.
* `treeDivergence_eq` — **the decomposition**.
* `visitWeightedKL` — the right-hand side of the decomposition in `ℝ≥0∞`, where visit
  counts may be `⊤`.
* `rowKL_self`, `treeDivergence_self` — self-divergence vanishes.
* Gibbs' inequality for one row and its rigidity (`DivergenceRigidity.rowKL_nonneg`,
  `DivergenceRigidity.eq_of_rowKL_eq_zero`) are in
  `PricedGrammars.DerivationLaw.Divergence.RowKL`.

## Modeling decisions

* **Laws are given, not built.** A grammar is a `Skeleton` with a start rule `s`. The
  two laws compared are the tree laws of row assignments `Q` and `P` on the same skeleton, or
  an arbitrary offspring law for the count identity; the results hold for any such rows, the
  priced ones included, and nothing here constructs or changes a row.
* **Standing hypotheses of the decomposition.** `Q` has nonnegative rows summing to one on
  every rule, its tree law is subcritical (`DerivationLaw.IsSubcritical`), and every
  expected visit count from `s` is finite; `P` is strictly positive. `Q` need not be strictly
  positive.
* **Values.** The decomposition is stated in `ℝ`; the visit-weighted total
  `VisitKL.visitWeightedKL` is defined in `ℝ≥0∞`, where visit counts may be `⊤`.

## Scope

The decomposition `treeDivergence_eq` is proved only when every expected visit count is
finite, for a subcritical tree law of `Q`. Nothing is proved here at the boundary, where some
expected visit count is infinite: no identity, no divergence of the visit vector or of
`visitWeightedKL`, and no link between finiteness of the visit vector and the spectral radius
of the assignment. Of the headline results, only the decomposition carries the finite-visit
hypothesis; the count identity, the pointwise factorisation and the self-divergence results do
not (the count identity asks for subcriticality).

## Implementation notes

The pointwise factorization is stated as a product rather than through a
log-ratio identity, so that the degenerate derivations — those using a
production of zero `Q`-probability, where the log-ratio identity itself fails —
are covered by both sides vanishing; no strict positivity of `Q` is assumed
anywhere. The interchange is a finite swap (`Summable.tsum_finsetSum`) because
the production index set is finite; its summability hypothesis is finiteness of
each production's expected count, which the finite-visit hypothesis supplies.

## Tags

Kullback-Leibler divergence, visit count, derivation tree, offspring law,
subcriticality
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Filter Matrix

namespace PricedGrammars

namespace VisitKL

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ExpectedCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The count identity -/

/-- The expected production count in the countable-support letters is the derivation-law
expectation. Here `L` is subcritical. -/
theorem expCount_eq_expect (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (p : G.Production R) (s : V) :
    expCount G (fun w : G.Derivation s => derivMass L w) p
      = PMF.expect (derivPMF L hsub s) (fun w => derivProductionCount G p w) := by
  rw [PMF.expect_def, expCount]
  exact tsum_congr fun w => by rw [derivPMF_apply]

/-- The expected visit count in the countable-support letters is the derivation-law expectation.
Here `L` is subcritical. -/
theorem expVisits_eq_expect (L : ProperLaw G) (hsub : IsSubcritical L) (R s : V) :
    expVisits G (fun w : G.Derivation s => derivMass L w) R
      = PMF.expect (derivPMF L hsub s) (fun w => derivVisits G w R) := by
  rw [PMF.expect_def, expVisits]
  exact tsum_congr fun w => by rw [derivPMF_apply]

/-- **The count identity** `𝔼_Q[count_p] = x_R(Q)·Q(p|R)`: each visit to `R`
applies one production drawn from the law's own row at `R`, so the expected use
of `p` is the expected number of `R`-visits scaled by `p`'s probability. Stated
at an arbitrary subcritical offspring law and start rule. -/
theorem expCount_eq_expVisits_mul (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (p : G.Production R) (s : V) :
    expCount G (fun w : G.Derivation s => derivMass L w) p
      = expVisits G (fun w : G.Derivation s => derivMass L w) R * L.productionLaw R p := by
  rw [expCount_eq_expect L hsub p s, expVisits_eq_expect L hsub R s]
  exact expect_derivProductionCount L hsub p s

/-! ### The tree law of an assignment, over the reals -/

omit [DecidableEq V] in
/-- The derivation weight of `lawOf` at a normalized nonnegative assignment is the
derivation likelihood. -/
theorem weight_lawOf {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) :
    ∀ {R : V} (t : G.Derivation R),
      derivMass (ResidualLedger.lawOf G Q) t = ENNReal.ofReal (ResidualLedger.treeProb G Q t)
  | R, .node p ch => by
      rw [derivMass, ResidualLedger.treeProb, ENNReal.ofReal_mul (hQ0 R p),
        TiltSupersolution.productionLaw_lawOf hQ0 hQnorm,
        ENNReal.ofReal_prod_of_nonneg
          fun c _ => ResidualLedger.treeProb_nonneg G hQ0 (ch c.1 c.2)]
      exact congrArg (ENNReal.ofReal (Q R p) * ·)
        (Finset.prod_congr rfl fun c _ => weight_lawOf hQ0 hQnorm (ch c.1 c.2))

omit [DecidableEq V] in
/-- The tree law of an assignment, read over the reals, is the derivation likelihood. Here the
assignment is nonnegative and sums to one at every rule. -/
theorem toReal_weight_lawOf {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    {R : V} (t : G.Derivation R) :
    (derivMass (ResidualLedger.lawOf G Q) t).toReal = ResidualLedger.treeProb G Q t := by
  rw [weight_lawOf hQ0 hQnorm,
    ENNReal.toReal_ofReal (ResidualLedger.treeProb_nonneg G hQ0 t)]

/-! ### The pointwise log-likelihood ratio -/

/-- The **per-rule row divergence** `KL(Q(·|R) ‖ P(·|R))`. JUNK VALUE: a production with
`P(p|R) = 0` enters as `0`, where the divergence is `∞` if `Q(p|R) > 0`. -/
noncomputable def rowKL (G : Skeleton V) (Q P : ∀ R : V, G.Production R → ℝ)
    (R : V) : ℝ :=
  ∑ p : G.Production R, Q R p * Real.log (Q R p / P R p)

/-- **The divergence between two derivation-tree laws** on the derivations from
`s`: the `Q`-expectation of the log-likelihood ratio. JUNK VALUES: `0` when the series is not
summable; a derivation with `treeProb G P t = 0` enters with `Real.log 0 = 0`, so the reading as a
divergence asks that `P` give positive mass wherever `Q` does. -/
noncomputable def treeDivergence (G : Skeleton V) (s : V)
    (Q P : ∀ R : V, G.Production R → ℝ) : ℝ :=
  ∑' t : G.Derivation s,
    ResidualLedger.treeProb G Q t
      * (Real.log (ResidualLedger.treeProb G Q t)
          - Real.log (ResidualLedger.treeProb G P t))

omit [DecidableEq V] in
/-- **The pointwise factorization.** `ln[Q(τ)/P(τ)] = Σ_p count_p(τ)·ln(Q_p/P_p)`, weighted by
`Q(τ)`. On the degenerate derivations — those using a production of zero `Q`-probability — both
sides vanish because `Q(τ)` does, so no strict positivity of `Q` is needed. Here `P` is strictly
positive. -/
theorem treeProb_mul_log_ratio {Q P : ∀ R : V, G.Production R → ℝ}
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p) {s : V} (t : G.Derivation s) :
    ResidualLedger.treeProb G Q t
        * (Real.log (ResidualLedger.treeProb G Q t)
            - Real.log (ResidualLedger.treeProb G P t))
      = ∑ e : Σ T : V, G.Production T,
          (ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ))
            * Real.log (Q e.1 e.2 / P e.1 e.2) := by
  classical
  by_cases hz : ∀ (T : V) (q : G.Production T), ResidualLedger.prodCount G q t ≠ 0 → Q T q ≠ 0
  · rw [ResidualLedger.log_treeProb G Q t hz,
      ResidualLedger.log_treeProb G P t (fun T q _ => (hPpos T q).ne'),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hc : ResidualLedger.prodCount G e.2 t = 0
    · rw [hc]; push_cast; ring
    · rw [Real.log_div (hz e.1 e.2 hc) (hPpos e.1 e.2).ne']
      ring
  · simp only [not_forall, not_not] at hz
    obtain ⟨T, q, hcount, hQzero⟩ := hz
    have h0 : ResidualLedger.treeProb G Q t = 0 := by
      rw [ResidualLedger.treeProb_eq_prod_pow]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨T, q⟩ : Σ U : V, G.Production U)) ?_
      rw [hQzero]
      exact zero_pow hcount
    rw [h0]
    simp

/-! ### The visit-weighted divergence decomposition -/

/-- The expected production count, unfolded as a `tsum` over derivations. -/
theorem expCount_def (G : Skeleton V) {s : V} (ν : G.Derivation s → ℝ≥0∞)
    {T : V} (q : G.Production T) :
    expCount G ν q = ∑' t : G.Derivation s, ν t * derivProductionCount G q t := rfl

/-- The `toReal` of an expected count is the real `tsum`, termwise. Here every derivation has finite
mass under `ν`. -/
theorem toReal_expCount (G : Skeleton V) {s : V} (ν : G.Derivation s → ℝ≥0∞)
    (hν : ∀ t, ν t ≠ ⊤) {T : V} (q : G.Production T) :
    (expCount G ν q).toReal
      = ∑' t : G.Derivation s, (ν t * derivProductionCount G q t).toReal := by
  rw [expCount_def]
  exact ENNReal.tsum_toReal_eq fun t =>
    ENNReal.mul_ne_top (hν t) (CountFlow.derivProductionCount_ne_top G q t)

/-- A finite expected count makes its real termwise series summable. -/
theorem summable_toReal_expCount (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) {T : V} (q : G.Production T) (hfin : expCount G ν q ≠ ⊤) :
    Summable fun t : G.Derivation s => (ν t * derivProductionCount G q t).toReal := by
  rw [expCount_def] at hfin
  exact ENNReal.summable_toReal hfin

/-- The real expected count of a production, in the derivation-likelihood letters. Here `Q` is
nonnegative and sums to one at every rule. -/
theorem tsum_treeProb_mul_prodCount {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    {s : V} {T : V} (q : G.Production T) :
    ∑' t : G.Derivation s,
        ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G q t : ℝ)
      = (expCount G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)
          q).toReal := by
  rw [toReal_expCount G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w)
    (fun t => by
      show derivMass (ResidualLedger.lawOf G Q) t ≠ ⊤
      rw [weight_lawOf hQ0 hQnorm]; exact ENNReal.ofReal_ne_top) q]
  refine tsum_congr fun t => ?_
  show _ = ((derivMass (ResidualLedger.lawOf G Q) t) * derivProductionCount G q t).toReal
  rw [ENNReal.toReal_mul, toReal_weight_lawOf hQ0 hQnorm,
    ← ResidualLedger.prodCount_cast G q t, ENNReal.toReal_natCast]

/-- A finite expected count makes the derivation-likelihood series of that production summable — the
hypothesis the interchange consumes. Here `Q` is nonnegative and sums to one at every rule. -/
theorem summable_treeProb_mul_prodCount {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    {s : V} {T : V} (q : G.Production T)
    (hfin : expCount G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) q
      ≠ ⊤) :
    Summable fun t : G.Derivation s =>
      ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G q t : ℝ) := by
  refine (summable_toReal_expCount G
    (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) q hfin).congr fun t => ?_
  show ((derivMass (ResidualLedger.lawOf G Q) t) * derivProductionCount G q t).toReal = _
  rw [ENNReal.toReal_mul, toReal_weight_lawOf hQ0 hQnorm,
    ← ResidualLedger.prodCount_cast G q t, ENNReal.toReal_natCast]

/-- **The visit-weighted divergence decomposition.** For a countably supported derivation-tree law
of a nonnegative row-normalized assignment `Q` whose tree law is subcritical and whose expected
visit counts from `s` are finite, and any strictly positive assignment `P` on the same skeleton, the
tree-level divergence is the visit-weighted total of the per-rule row divergences.

The interchange is absolutely convergent because the production index set is
finite and each production's expected count is finite — which follows from the finite
expected visit counts assumed. -/
theorem treeDivergence_eq {Q P : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (s : V)
    (hfin : ∀ S : V,
      expVisits G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) S ≠ ⊤) :
    treeDivergence G s Q P
      = ∑ R : V,
          (expVisits G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) R).toReal * rowKL G Q P R := by
  classical
  have hcountfin : ∀ (T : V) (q : G.Production T),
      expCount G (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) q ≠ ⊤ :=
    fun T q => ne_top_of_le_ne_top (hfin T)
      (expCount_le_expVisits G
        (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) q)
  have hstep : treeDivergence G s Q P
      = ∑' t : G.Derivation s, ∑ e : Σ T : V, G.Production T,
          Real.log (Q e.1 e.2 / P e.1 e.2)
            * (ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ)) := by
    rw [treeDivergence]
    refine tsum_congr fun t => ?_
    rw [treeProb_mul_log_ratio hPpos t]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hswap : (∑' t : G.Derivation s, ∑ e : Σ T : V, G.Production T,
        Real.log (Q e.1 e.2 / P e.1 e.2)
          * (ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ)))
      = ∑ e : Σ T : V, G.Production T, Real.log (Q e.1 e.2 / P e.1 e.2)
          * ∑' t : G.Derivation s,
              ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ) := by
    rw [Summable.tsum_finsetSum fun (e : Σ T : V, G.Production T) _ =>
      (summable_treeProb_mul_prodCount hQ0 hQnorm e.2 (hcountfin e.1 e.2)).mul_left
        (Real.log (Q e.1 e.2 / P e.1 e.2))]
    exact Finset.sum_congr rfl fun e _ => tsum_mul_left
  have hcount : ∀ e : Σ T : V, G.Production T,
      (∑' t : G.Derivation s,
          ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ))
        = (expVisits G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) e.1).toReal * Q e.1 e.2 := by
    intro e
    rw [tsum_treeProb_mul_prodCount hQ0 hQnorm,
      expCount_eq_expVisits_mul (ResidualLedger.lawOf G Q) hsub e.2 s, ENNReal.toReal_mul,
      TiltSupersolution.productionLaw_lawOf hQ0 hQnorm,
      ENNReal.toReal_ofReal (hQ0 e.1 e.2)]
  have hgroup : (∑ e : Σ T : V, G.Production T, Real.log (Q e.1 e.2 / P e.1 e.2)
        * ((expVisits G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) e.1).toReal * Q e.1 e.2))
      = ∑ R : V,
          (expVisits G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) R).toReal * rowKL G Q P R := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [rowKL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hstep, hswap]
  rw [show (∑ e : Σ T : V, G.Production T, Real.log (Q e.1 e.2 / P e.1 e.2)
        * ∑' t : G.Derivation s,
            ResidualLedger.treeProb G Q t * (ResidualLedger.prodCount G e.2 t : ℝ))
      = ∑ e : Σ T : V, G.Production T, Real.log (Q e.1 e.2 / P e.1 e.2)
        * ((expVisits G (fun w : G.Derivation s =>
            derivMass (ResidualLedger.lawOf G Q) w) e.1).toReal * Q e.1 e.2) from
    Finset.sum_congr rfl fun e _ => by rw [hcount e]]
  exact hgroup

/-! ### The visit-weighted total in `ℝ≥0∞` -/

/-- **The right-hand side of the decomposition, in `ℝ≥0∞`**: the row divergences are read through
`ENNReal.ofReal`, so that a negative value enters as `0`, and the visit counts can be `⊤`. -/
noncomputable def visitWeightedKL (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (Q P : ∀ R : V, G.Production R → ℝ) : ℝ≥0∞ :=
  ∑ R : V, expVisits G ν R * ENNReal.ofReal (rowKL G Q P R)

/-! ### Self-divergence vanishes

A reading "if `ρ(M(Q)) > 1` … both sides are `+∞`" fails without a restriction on the
comparison assignment: at `P = Q` both sides are **zero**, whatever `ρ(M(Q))` is, since
`KL(Q‖Q) = 0`. -/

omit [DecidableEq V] in
/-- A row divergence against itself vanishes, junk values included: at
`Q(p∣R) = 0` the summand is `0·log(0/0) = 0`, and elsewhere `log 1 = 0`. -/
theorem rowKL_self (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    rowKL G Q Q R = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : Q R p = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

omit [DecidableEq V] in
/-- The tree-level divergence against itself vanishes, for **every**
assignment — subcritical, critical or supercritical. -/
theorem treeDivergence_self (G : Skeleton V) (s : V)
    (Q : ∀ R : V, G.Production R → ℝ) : treeDivergence G s Q Q = 0 := by
  rw [treeDivergence]
  simp

end VisitKL

end PricedGrammars
