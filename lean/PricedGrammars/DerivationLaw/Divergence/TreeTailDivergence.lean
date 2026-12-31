/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL

/-!
# The derivation divergence in `ℝ≥0∞`, and the size-marginal route to `+∞`

This module builds the `ℝ≥0∞`-valued divergence between the tree laws of two row assignments,
characterises when it is `+∞`, relates it to the `ℝ`-valued divergence where it is finite, and
proves that a countable law of finite mass with **divergent expected derivation size** has
infinite divergence from any law of finite mass with a finite exponential moment of the size.
The route is the size marginal:

* against an exponential tail of the size, a divergent expected size forces the size-marginal
  divergence to be `⊤` (`InformationTheory.discDiv_eq_top`);
* coarse-graining cannot increase a divergence (`InformationTheory.discDiv_coverSum_le`), so the
  derivation-level divergence is `⊤` too.

The size hypotheses are supplied in another module: the derivation size dominates the
visit count at every rule (`ProgenyMoments.derivVisits_le_nodeCount`), so a divergent visit
count is a divergent expected size; and a strictly subcritical assignment has a finite
exponential moment of the size (`TiltSupersolution.exists_mgf_ne_top_gt_one_assign`).

The `ℝ`-valued derivation divergence cannot express `+∞` — it is a `tsum` with junk value `0`
off summability — so the `⊤` statements are made on the `ℝ≥0∞`-valued `treeDivergenceTop`,
built on the nonnegative integrand. `toReal_treeDivergenceTop` identifies its `toReal` with the
`ℝ`-valued divergence up to the two total masses, and `treeDivergenceTop_eq_top_iff` says it
is `⊤` exactly when the integrand fails to be summable.

## Main definitions

* `TreeTail.treeDivergenceTop` — the `ℝ≥0∞`-valued derivation divergence of two
  assignments, built on the nonnegative integrand.
* `TreeTail.expProgeny` — the expected derivation size of a countable law.

## Main results

* `treeProb_pos`, `summable_treeProb`, `tsum_treeProb` — the real derivation
  likelihoods are positive (for positive rows) and summable, with total mass the law's own.
* `toReal_treeDivergenceTop` — **the bridge to the `ℝ`-valued divergence**, for `Q`
  nonnegative and normalised on every rule and `P` strictly positive with summable
  likelihoods, where the `ℝ≥0∞` divergence is finite; the mass correction is carried
  explicitly.
* `treeDivergenceTop_eq_top_iff` — **the `⊤` criterion**, for `Q` nonnegative and `P`
  strictly positive.
* `discDiv_eq_top_of_expProgeny` — **the size-marginal route**: two countable laws of finite
  mass, the first with divergent expected size, the second with a finite moment `𝔼 z^size` at
  some `z > 1`, are at divergence `⊤`.

## Modeling decisions

* **Laws are given, not built.** A grammar is a `Skeleton` with a start rule `s`. A law
  is either an arbitrary countable weight of finite mass on the complete derivations from `s`,
  or the tree law of a row assignment. The results hold for any such rows, the priced ones
  included, and nothing here constructs or changes a row.
* **Values in `ℝ≥0∞`.** The divergence is `treeDivergenceTop`, so `+∞` is a value, and the
  bridge to `VisitKL.treeDivergence` carries both total masses explicitly rather than assuming
  them equal.

## Scope

Only the infinite end is treated: nothing here bounds the divergence when the expected size is
finite. The size-marginal route takes the comparison law's exponential moment as a hypothesis; it is
not derived here from subcriticality of an assignment, and no statement in this module is phrased
through visit counts. The bridge to `ℝ` holds only where the `ℝ≥0∞` divergence is finite, and its
mass correction vanishes when the two tree laws have equal mass; that special case is not stated
separately.

## Tags

divergence, Kullback-Leibler, derivation tree, derivation size, exponential tail
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace PricedGrammars

namespace TreeTail

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ExpectedCounts PricedGrammars.ResidualLedger



variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The `ℝ≥0∞`-valued derivation divergence -/

/-- **The derivation divergence in `ℝ≥0∞`**, on the nonnegative integrand `q·ln(q/p) − q + p`. Total
— no summability hypothesis enters the definition — and, unlike the `ℝ`-valued `tsum`, able to
express `+∞`. The term is read as `p` where `q ≤ 0` and as `⊤` where `q > 0` and `p ≤ 0`. -/
noncomputable def treeDivergenceTop (G : Skeleton V) (s : V)
    (Q P : ∀ R : V, G.Production R → ℝ) : ℝ≥0∞ :=
  ∑' t : G.Derivation s, InformationTheory.klTerm (treeProb G Q t) (treeProb G P t)

omit [DecidableEq V] in
/-- A strictly positive assignment gives every derivation a positive
likelihood. -/
theorem treeProb_pos {P : ∀ R : V, G.Production R → ℝ}
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p) {R : V} (t : G.Derivation R) :
    0 < treeProb G P t := by
  induction t with
  | @node R' p ch ih =>
      rw [treeProb]
      exact mul_pos (hPpos R' p) (Finset.prod_pos fun c _ => ih c.1 c.2)

/-! ### The real derivation likelihoods are summable -/

omit [DecidableEq V] in
/-- The total `ℝ≥0∞` mass of a derivation law is finite — it is at most one,
whatever the assignment. -/
theorem mass_ne_top (L : ProperLaw G) (s : V) : mass L s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one L s)

omit [DecidableEq V] in
/-- The real derivation likelihoods of a nonnegative normalized assignment are summable. -/
theorem summable_treeProb {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (s : V) :
    Summable fun t : G.Derivation s => treeProb G Q t := by
  refine (ENNReal.summable_toReal
    (f := fun t : G.Derivation s => derivMass (lawOf G Q) t) ?_).congr fun t => ?_
  · exact mass_ne_top (lawOf G Q) s
  · exact VisitKL.toReal_weight_lawOf hQ0 hQnorm t

omit [DecidableEq V] in
/-- The real derivation likelihoods sum to the derivation law's own total mass, for a nonnegative
assignment with rows summing to one. -/
theorem tsum_treeProb {Q : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (s : V) :
    (∑' t : G.Derivation s, treeProb G Q t) = (mass (lawOf G Q) s).toReal := by
  rw [mass, ENNReal.tsum_toReal_eq fun t => by
    rw [VisitKL.weight_lawOf hQ0 hQnorm t]; exact ENNReal.ofReal_ne_top]
  exact tsum_congr fun t =>
    (VisitKL.toReal_weight_lawOf hQ0 hQnorm t).symm

/-! ### The bridge to the `ℝ`-valued divergence -/

omit [DecidableEq V] in
/-- The two integrands agree pointwise at a strictly positive comparison assignment: the correction
`−q + p` is the whole difference. Here `Q` is nonnegative. -/
theorem klTerm_treeProb_eq {Q P : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p) {s : V} (t : G.Derivation s) :
    InformationTheory.klTerm (treeProb G Q t) (treeProb G P t)
      = ENNReal.ofReal (treeProb G Q t
          * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
          - treeProb G Q t + treeProb G P t) := by
  rw [InformationTheory.klTerm_eq_ofReal (treeProb_nonneg G hQ0 t) (treeProb_pos hPpos t)]
  rcases (treeProb_nonneg G hQ0 t).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [Real.log_div h.ne' (treeProb_pos hPpos t).ne']

omit [DecidableEq V] in
/-- **The `⊤` criterion.** The `ℝ≥0∞` divergence is infinite exactly when the nonnegative integrand
fails to be summable. Here `Q` is nonnegative and `P` is strictly positive. -/
theorem treeDivergenceTop_eq_top_iff {Q P : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p) (s : V) :
    treeDivergenceTop G s Q P = ⊤
      ↔ ¬ Summable fun t : G.Derivation s =>
          treeProb G Q t
              * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
            - treeProb G Q t + treeProb G P t := by
  have hnn : ∀ t : G.Derivation s, 0 ≤ treeProb G Q t
      * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
      - treeProb G Q t + treeProb G P t := by
    intro t
    have h := klTerm_treeProb_eq hQ0 hPpos t
    rcases (treeProb_nonneg G hQ0 t).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_sub, neg_zero, zero_add]
      exact (treeProb_pos hPpos t).le
    · have hkl := InformationTheory.klReal_nonneg (treeProb_nonneg G hQ0 t) (treeProb_pos hPpos t)
      rwa [Real.log_div h0.ne' (treeProb_pos hPpos t).ne'] at hkl
  have hrw : treeDivergenceTop G s Q P
      = ∑' t : G.Derivation s, ENNReal.ofReal (treeProb G Q t
          * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
          - treeProb G Q t + treeProb G P t) :=
    tsum_congr fun t => klTerm_treeProb_eq hQ0 hPpos t
  constructor
  · intro htop hsum
    rw [hrw, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at htop
    exact ENNReal.ofReal_ne_top htop
  · intro hns
    by_contra hne
    refine hns ?_
    rw [hrw] at hne
    exact (ENNReal.summable_toReal hne).congr fun t => ENNReal.toReal_ofReal (hnn t)

omit [DecidableEq V] in
/-- **The bridge to the `ℝ`-valued divergence.** Where the `ℝ≥0∞` divergence is finite, its real
value is the `ℝ`-valued divergence corrected by the two total masses — the `−q + p` of the
nonnegative integrand, summed. The comparison assignment is *not* assumed row-normalized: its mass
is carried explicitly. Here `Q` is nonnegative with rows summing to one, `P` is strictly positive
and its likelihoods are summable. -/
theorem toReal_treeDivergenceTop {Q P : ∀ R : V, G.Production R → ℝ}
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hPpos : ∀ (R : V) (p : G.Production R), 0 < P R p) (s : V)
    (hPsum : Summable fun t : G.Derivation s => treeProb G P t)
    (hfin : treeDivergenceTop G s Q P ≠ ⊤) :
    (treeDivergenceTop G s Q P).toReal
      = VisitKL.treeDivergence G s Q P
          - (∑' t : G.Derivation s, treeProb G Q t)
          + ∑' t : G.Derivation s, treeProb G P t := by
  have hnn : ∀ t : G.Derivation s, 0 ≤ treeProb G Q t
      * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
      - treeProb G Q t + treeProb G P t := by
    intro t
    rcases (treeProb_nonneg G hQ0 t).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_sub, neg_zero, zero_add]
      exact (treeProb_pos hPpos t).le
    · have hkl := InformationTheory.klReal_nonneg (treeProb_nonneg G hQ0 t) (treeProb_pos hPpos t)
      rwa [Real.log_div h0.ne' (treeProb_pos hPpos t).ne'] at hkl
  have hrw : treeDivergenceTop G s Q P
      = ∑' t : G.Derivation s, ENNReal.ofReal (treeProb G Q t
          * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
          - treeProb G Q t + treeProb G P t) :=
    tsum_congr fun t => klTerm_treeProb_eq hQ0 hPpos t
  have hsumkl : Summable fun t : G.Derivation s =>
      treeProb G Q t * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
        - treeProb G Q t + treeProb G P t :=
    not_not.mp fun h => hfin ((treeDivergenceTop_eq_top_iff hQ0 hPpos s).mpr h)
  have hval : (treeDivergenceTop G s Q P).toReal
      = ∑' t : G.Derivation s, (treeProb G Q t
          * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
          - treeProb G Q t + treeProb G P t) := by
    rw [hrw, ← ENNReal.ofReal_tsum_of_nonneg hnn hsumkl,
      ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  have hsplit : (∑' t : G.Derivation s, (treeProb G Q t
        * (Real.log (treeProb G Q t) - Real.log (treeProb G P t))
        - treeProb G Q t + treeProb G P t))
      = VisitKL.treeDivergence G s Q P
          - (∑' t : G.Derivation s, treeProb G Q t)
          + ∑' t : G.Derivation s, treeProb G P t := by
    have hQsum := summable_treeProb hQ0 hQnorm s
    have hdiv : Summable fun t : G.Derivation s =>
        treeProb G Q t
          * (Real.log (treeProb G Q t) - Real.log (treeProb G P t)) := by
      refine ((hsumkl.add hQsum).sub hPsum).congr fun t => ?_
      ring
    rw [VisitKL.treeDivergence, ← Summable.tsum_sub hdiv hQsum,
      ← Summable.tsum_add (hdiv.sub hQsum) hPsum]
  rw [hval, hsplit]

/-! ### The expected derivation size -/

/-- The expected derivation size of a countable law. -/
noncomputable def expProgeny (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : G.Derivation s, ν t * (nodeCount t : ℝ≥0∞)

/-! ### The size-marginal route -/

omit [DecidableEq V] in
/-- **A countable law of finite mass with divergent expected size is at divergence `⊤`** from any
law of finite mass with a finite moment `z^size` at some `z > 1`. The proof is the size marginal:
coarse-grain both laws along the derivation size, apply the variational bound there — the divergent
mean against the finite exponential moment — and pull the conclusion back with the data-processing
inequality. -/
theorem discDiv_eq_top_of_expProgeny {s : V} (μ ν : G.Derivation s → ℝ≥0∞)
    (hμ : ∑' t : G.Derivation s, μ t ≠ ⊤)
    (hν : ∑' t : G.Derivation s, ν t ≠ ⊤) (hprog : expProgeny G μ = ⊤)
    {z : ℝ} (hz : 1 < z)
    (hmgf : (∑' t : G.Derivation s,
      ν t * ENNReal.ofReal z ^ (nodeCount t)) ≠ ⊤) :
    InformationTheory.discDiv μ ν = ⊤ := by
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hmarg : InformationTheory.discDiv (InformationTheory.coverSum μ (fun t : G.Derivation s
      => nodeCount t))
      (InformationTheory.coverSum ν (fun t : G.Derivation s => nodeCount t)) = ⊤ := by
    refine InformationTheory.discDiv_eq_top _ _
      (fun n => ne_top_of_le_ne_top hμ (InformationTheory.coverSum_le_tsum μ _ n))
      (fun n => ne_top_of_le_ne_top hν (InformationTheory.coverSum_le_tsum ν _ n))
      (u := fun n : ℕ => Real.log z * n)
      (fun n => mul_nonneg hlog.le (Nat.cast_nonneg n)) ?_ ?_
    · have hstep : ∀ n : ℕ,
          InformationTheory.coverSum μ (fun t : G.Derivation s => nodeCount t) n
              * ENNReal.ofReal (Real.log z * n)
            = InformationTheory.coverSum μ (fun t : G.Derivation s => nodeCount t) n * (n : ℝ≥0∞)
                * ENNReal.ofReal (Real.log z) := by
        intro n
        rw [ENNReal.ofReal_mul hlog.le, ENNReal.ofReal_natCast, mul_comm
          (ENNReal.ofReal (Real.log z)) ((n : ℝ≥0∞)), ← mul_assoc]
      rw [tsum_congr hstep, ENNReal.tsum_mul_right,
        InformationTheory.tsum_coverSum_mul μ (fun t : G.Derivation s => nodeCount t)
          (fun n : ℕ => (n : ℝ≥0∞))]
      rw [← expProgeny, hprog, ENNReal.top_mul (by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hlog)]
    · have hstep : ∀ n : ℕ,
          InformationTheory.coverSum ν (fun t : G.Derivation s => nodeCount t) n
              * ENNReal.ofReal (Real.exp (Real.log z * n))
            = InformationTheory.coverSum ν (fun t : G.Derivation s => nodeCount t) n
                * ENNReal.ofReal z ^ n := by
        intro n
        rw [mul_comm (Real.log z) (n : ℝ), Real.exp_nat_mul,
          Real.exp_log (lt_trans zero_lt_one hz),
          ENNReal.ofReal_pow (le_of_lt (lt_trans zero_lt_one hz))]
      rw [tsum_congr hstep,
        InformationTheory.tsum_coverSum_mul ν (fun t : G.Derivation s => nodeCount t)
          (fun n : ℕ => ENNReal.ofReal z ^ n)]
      exact hmgf
  exact le_antisymm le_top (hmarg ▸ InformationTheory.discDiv_coverSum_le _ μ ν hμ hν)

end TreeTail

end PricedGrammars
