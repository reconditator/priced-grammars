/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountTest
public import PricedGrammars.Estimation.ShareAtCountsClosed
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.PricedOutputCharacterization

/-!
# The pooled estimate at every charge: safety at every corpus size, and strong consistency

This module proves two things about the pooled estimate of a share vector from a corpus of
complete derivations of an admissible grammar, at every charge and on either arm (the grammar
itself, or its cut skeleton, whose estimator pools the piece charge).

**Safety, for every corpus.** For every weighted corpus the pooled estimate is safe: it is a
closed share vector whose support is the data support; the pooled production charges are read
only where they are defined (every rule an observed production references is visited); the
counted production charge at a visited rule is at least the least charge times the rule count, and
positive; the restriction of the grammar to the data support is admissible after preconditioning;
the estimate is priced by its support mask; and it is interior once every production of every
visited rule is observed.

**Strong consistency.** For independent derivations drawn from the law at a share vector `m_true`,
the pooled reading of the unweighted corpora of the first `n` draws is strongly consistent at the
general charge: almost surely the pooled subtree charge converges to the solved charges
`Γ̄_{γ,m_true}` of the priced skeleton, the pooled production charges converge to the production
charges at `Γ̄_{γ,m_true}`, the pooled estimate converges to `m_true`, the re-priced from-zero
solve and output of the estimate converge to the solved charges and drawn rows at `m_true`, and
the estimate is eventually strictly positive. The limit is identified by the fringe identity with
the accumulated charge: the expected subtree charge per visit is the expected charge
`Γ̄^γ_Q` of the drawn rows `Q`, which is the solved charge at `m_true`, and the share row
of the drawn rows at their expected charge is the share vector the chart reads off them,
which is `m_true`.

## Main results

Safety at every corpus (grammar, either arm):
* `Skeleton.Corpus.isVisited_of_count_pos` — every rule referenced by an observed
  production is visited.
* `Skeleton.Corpus.pooledProdCharge_sum_bounds` — at a visited rule,
  `c·cnt(R) ≤ Σ_q cnt(q)·Γ̂(q)` for every lower bound `c` of the charge, and the sum is positive.
* `Skeleton.Corpus.pooled_safety` — the full safety statement, for an admissible grammar.

Consistency:
* `Skeleton.tendsto_rowShareAt`, `Skeleton.rowShareAt_const_mul`,
  `Skeleton.tendsto_shareAtCounts` — continuity and scale invariance of the share row, and
  the limit of the share map at counts.
* `Skeleton.expectedCharge_chart` — the chart output read as a law gives the solved
  charge back.
* `Skeleton.rowShareAt_expectedCharge` — the share row of a subcritical law at its
  expected charge is the share vector the chart reads off it.
* `Skeleton.pooled_limits` — deterministic consistency of the pooled reading, for any
  positive normaliser.
* `Skeleton.pooled_strong_consistency` — the almost-sure statement, on either arm.
* `CertifiedDecisions.chartInv_mem_shareEnclosure` — at a nonnegative function in place of the
  charge, the shares the chart reads off a subcritical law lie in the share enclosure over any
  confidence box containing its row and any nonnegative expected-charge bracket containing its
  expected charge.

## Modeling decisions

* **The arm is a Boolean.** On the cut arm every object is read on the cut skeleton, whose
  productions are those of the grammar, and the estimator reads the pooled piece charge and the
  production charges of the cut skeleton; the cut law is still a law on the grammar's
  derivations, and the visited references are read on `G`, which is stronger than reading them
  inside the component.
* **Every lower bound of the charge.** The least charge enters as an arbitrary lower bound `c`;
  the bound at the least charge is the case `c = min γ`.
* **Deterministic core, probabilistic shell.** The limits are first proved for any sequence of
  count vectors and subtree charges whose normalised values converge to the right limits; the
  strong law then supplies such sequences almost surely.

## Scope

* The safety clauses use no sample-size, coverage or linear-algebra hypothesis: every clause holds
  for every corpus, including the empty one (where every rule is unvisited and the estimate is the
  base, `Skeleton.shareAtCounts_of_not_pos`). The admissibility of the restricted grammar and the
  pricing by the support mask are the mask gate and the count test, applied to the data support.
* The consistency statement is for unweighted corpora of independent draws; no consistency
  statement for weighted corpora is made here, and no rate is given.
* Admissibility of the grammar (preconditioned, productive, positive charge) is used in
  full for consistency: preconditioning makes every rule visited with positive expected frequency.

## Tags

pooled estimate, corpus, share vector, strong consistency, read-off shares, cut skeleton
-/

@[expose] public section
section PooledSafety

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Corpus

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **Observed productions reference visited rules**: on a grammar, every rule
referenced by a production with a positive corpus count is visited. -/
theorem isVisited_of_count_pos (c : G.Corpus s) {R : V} {p : G.Production R}
    (hp : 0 < c.count R p) {S : V} (hS : G.mult R p S ≠ 0) : c.IsVisited S := by
  obtain ⟨i, hi⟩ := c.exists_derivProductionCount_ne_zero_of_count_pos hp
  have hvis : derivVisits G (c.tree i) S ≠ 0 := by
    rw [CountFlow.derivVisits_eq_single_add_productionCount]
    refine ne_of_gt (lt_of_lt_of_le ?_ (le_add_self))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun T _ => zero_le) (Finset.mem_univ R))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun q => derivProductionCount G q (c.tree i) * (G.mult R q S : ENNReal))
      (fun q _ => zero_le) (Finset.mem_univ p))
    exact ENNReal.mul_pos hi (by exact_mod_cast hS)
  rw [← CountFlow.sum_derivProductionCount_eq_derivVisits G (c.tree i)] at hvis
  obtain ⟨q, hq⟩ : ∃ q : G.Production S, derivProductionCount G q (c.tree i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hvis (Finset.sum_eq_zero fun q _ => h q)
  have hcq := c.count_pos_of_derivProductionCount_ne_zero i hq
  exact lt_of_lt_of_le hcq (Finset.single_le_sum (fun q _ => c.count_nonneg S q)
    (Finset.mem_univ q))

/-- **The counted production charge at a visited rule**: on either arm, at a positive charge, for
every lower bound `cmin` of the charge, `cmin·cnt(R) ≤ Σ_q cnt(q)·Γ̂(q)`, with `Γ̂(q)` the pooled
production charge, and the sum is positive. -/
theorem pooledProdCharge_sum_bounds (c : G.Corpus s) (cut : Bool) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (cmin : ℝ) (hc : ∀ R (p : G.Production R), cmin ≤ γ R p) {R : V}
    (hR : c.IsVisited R) :
    cmin * c.ruleCount R ≤ ∑ q : G.Production R,
        c.count R q * (cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)) R q ∧
      0 < ∑ q : G.Production R,
        c.count R q * (cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)) R q := by
  have hw : ∀ q : G.Production R,
      γ R q ≤ (cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)) R q := by
    intro q
    cases cut
    · rw [cond_false, pooledProdCharge_apply]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (c.pooledCharge_nonneg γ S))
    · rw [cond_true, piecePooledProdCharge_apply]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (c.piecePooledCharge_nonneg γ S))
  constructor
  · rw [ruleCount_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((hc R q).trans (hw q)) (c.count_nonneg R q)
  · obtain ⟨q, hq⟩ := c.exists_count_pos_of_isVisited hR
    exact lt_of_lt_of_le (mul_pos hq ((hγ R q).trans_le (hw q)))
      (Finset.single_le_sum
        (f := fun q => c.count R q *
          (cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)) R q)
        (fun q _ => mul_nonneg (c.count_nonneg R q) ((hγ R q).le.trans (hw q)))
        (Finset.mem_univ q))

/-- **Safety of the pooled estimate at every size.** On an admissible grammar, for every corpus, on
either arm and for base shares a share vector:
1. the pooled estimate is a closed share vector;
2. its support is the data support;
3. every rule referenced by an observed production is visited;
4. at a visited rule, `cmin·cnt(R) ≤ Σ_q cnt(q)·Γ̂(q)` for every lower bound `cmin` of the charge,
   and the sum is positive;
5. the restriction of the grammar to the data support is admissible after preconditioning, at the
   restricted charge;
6. the estimate is priced by its support mask on the priced skeleton: the mask is productive, its
   from-zero solve is a nonnegative fixed point, and the re-priced output is proper, positive on the
   support and subcritical on `G`;
7. once every production of every visited rule is observed, the estimate is strictly positive. -/
theorem pooled_safety (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) :
    G.IsClosedShare (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) ∧
    G.supportMask (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) =
      c.dataSupport ∧
    (∀ R (p : G.Production R), 0 < c.count R p → ∀ S, G.mult R p S ≠ 0 → c.IsVisited S) ∧
    (∀ cmin : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) → ∀ R, c.IsVisited R →
      cmin * c.ruleCount R ≤ ∑ q : G.Production R, c.count R q *
        (cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)) R q ∧
      0 < ∑ q : G.Production R, c.count R q *
        (cond cut (c.piecePooledProdCharge γ) (c.pooledProdCharge γ)) R q) ∧
    ((G.maskSub c.dataSupportKept).precondition s).IsAdmissibleGrammar
      ((G.maskSub c.dataSupportKept).reachStart s)
      ((G.maskSub c.dataSupportKept).restrictProdFun s (G.maskCharge γ c.dataSupportKept)) ∧
    (((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
        (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))
        (c.pooled_isClosedShare_supportMask cut hadm.charge_pos hm0).1.2.isKeptSet_supportMask)
        ).Productive ∧
      ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
          (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))
          (c.pooled_isClosedShare_supportMask cut hadm.charge_pos hm0).1.2.isKeptSet_supportMask)
          ).IsNonnegFixedPoint
        ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf
          (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))
          (c.pooled_isClosedShare_supportMask cut hadm.charge_pos hm0).1.2.isKeptSet_supportMask))
        ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf
            (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))
            (c.pooled_isClosedShare_supportMask cut hadm.charge_pos hm0).1.2.isKeptSet_supportMask)
          ((G.cutIf cut).faceShares
            (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))
            (c.pooled_isClosedShare_supportMask cut hadm.charge_pos hm0).1.2.isKeptSet_supportMask))
        ((G.cutIf cut).repricedChargedLfp γ
          (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))) ∧
      G.IsProperLaw ((G.cutIf cut).repricedOutput γ
        (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))) ∧
      (∀ R (p : G.Production R), 0 < (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) R
          p →
        0 < (G.cutIf cut).repricedOutput γ
          (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) R p) ∧
      G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ
        (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)))) ∧
    ((∀ R, c.IsVisited R → ∀ p : G.Production R, 0 < c.count R p) →
      ∀ R (p : G.Production R), 0 < (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) R
          p) :=
  by
  have hγ : G.IsPositiveCharge γ := hadm.charge_pos
  obtain ⟨hcl, hsupp⟩ := c.pooled_isClosedShare_supportMask cut hγ hm0
  have hprod : (G.maskSub c.dataSupportKept).Productive :=
    c.productive_maskSub_of_dataSupport_subset hadm.productive fun _ => subset_rfl
  refine ⟨hcl, hsupp, fun R p hp S hS => c.isVisited_of_count_pos hp hS,
    fun cmin hc R hR => c.pooledProdCharge_sum_bounds cut hγ cmin hc hR,
    (G.maskSub_precondition_admissible_and_shares c.dataSupportKept s γ hadm
      fun R _ => hprod R).1,
    ((c.countTest G s γ hadm cut).2.2 _ hcl fun R => by rw [hsupp]).2,
    c.pooled_pos_of_observed cut hγ hm0⟩

end Corpus

end Skeleton

end PricedGrammars

end PooledSafety

section PooledConsistency

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

section Assembly

/-- **Continuity of the share row** in the state and the counts, at a point where the
counted production charge does not vanish. -/
theorem tendsto_rowShareAt (H : Skeleton V) (γ : H.ProdFun) {x : ℕ → V → ℝ} {X : V → ℝ}
    (hx : ∀ S, Tendsto (fun n => x n S) atTop (𝓝 (X S))) {R : V} {q : ℕ → H.Production R → ℝ}
    {q' : H.Production R → ℝ} (hq : ∀ p, Tendsto (fun n => q n p) atTop (𝓝 (q' p)))
    (hden : ∑ p, q' p * H.prodChargeFun γ X R p ≠ 0) (p : H.Production R) :
    Tendsto (fun n => H.rowShareAt γ (x n) R (q n) p) atTop (𝓝 (H.rowShareAt γ X R q' p)) := by
  have hw : ∀ p : H.Production R, Tendsto (fun n => H.prodChargeFun γ (x n) R p) atTop
      (𝓝 (H.prodChargeFun γ X R p)) := fun p => by
    simp only [prodChargeFun_apply]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => (hx S).const_mul _)
  simp only [rowShareAt_apply]
  exact (((hq p).const_mul _).mul (hw p)).div
    (tendsto_finsetSum _ fun p _ => (hq p).mul (hw p)) hden

/-- **The share row is invariant under scaling the counts** by a nonzero constant. -/
theorem rowShareAt_const_mul (H : Skeleton V) (γ : H.ProdFun) (x : V → ℝ) (R : V)
    (q : H.Production R → ℝ) {c : ℝ} (hc : c ≠ 0) (p : H.Production R) :
    H.rowShareAt γ x R (fun p => c * q p) p = H.rowShareAt γ x R q p := by
  simp only [rowShareAt_apply]
  have : ∑ p', c * q p' * H.prodChargeFun γ x R p' = c * ∑ p',
      q p' * H.prodChargeFun γ x R p' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  by_cases h : ∑ p', q p' * H.prodChargeFun γ x R p' = 0
  · rw [h, mul_zero, div_zero, div_zero]
  · field_simp

/-- **Limit of the share map at counts.** If the states converge and the counts at a rule, divided
by a positive normaliser, converge to `v·Q(·|R)` with `v > 0` and `Σ_p Q(p|R) > 0`, and the
production charges at the limit state, summed against `Q(·|R)`, do not add up to zero, then the
share map at counts converges to the share row of `Q` at the limit state. -/
theorem tendsto_shareAtCounts (H : Skeleton V) (γ m0 : H.ProdFun) {x : ℕ → V → ℝ}
    {X : V → ℝ} (hx : ∀ S, Tendsto (fun n => x n S) atTop (𝓝 (X S))) {N : ℕ → H.ProdFun}
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) {R : V} {v : ℝ} (hv : 0 < v) {Q : H.ProdFun}
    (hN : ∀ p, Tendsto (fun n => N n R p / a n) atTop (𝓝 (v * Q R p)))
    (hQR : 0 < ∑ p, Q R p) (hden : ∑ p, Q R p * H.prodChargeFun γ X R p ≠ 0) (p : H.Production
        R) :
    Tendsto (fun n => H.shareAtCounts γ m0 (x n) (N n) R p) atTop
      (𝓝 (H.rowShareAt γ X R (Q R) p)) := by
  have hmass : Tendsto (fun n => H.ruleMass (N n) R / a n) atTop (𝓝 (v * ∑ p, Q R p)) := by
    simp only [ruleMass_apply, Finset.sum_div, Finset.mul_sum]
    exact tendsto_finsetSum _ fun p _ => hN p
  have hpos : ∀ᶠ n in atTop, 0 < H.ruleMass (N n) R := by
    filter_upwards [hmass.eventually (lt_mem_nhds (mul_pos hv hQR)), ha] with n h1 h2
    exact (div_pos_iff_of_pos_right h2).mp h1
  have hlim := H.tendsto_rowShareAt γ hx hN (q' := fun p => v * Q R p) (by
    rw [show ∑ p, v * Q R p * H.prodChargeFun γ X R p = v * ∑ p,
        Q R p * H.prodChargeFun γ X R p by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_ne_zero hv.ne' hden) p
  rw [H.rowShareAt_const_mul γ X R (Q R) hv.ne' p] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos, ha] with n h1 h2
  rw [H.shareAtCounts_of_pos γ m0 _ _ h1]
  rw [← H.rowShareAt_const_mul γ (x n) R (N n R) (inv_ne_zero h2.ne') p]
  simp only [div_eq_inv_mul]

end Assembly

section Chart

variable [DecidableEq V]

/-- **The chart output read as a law gives the solved charge back**: on a
productive grammar at a positive charge and a share vector, `Γ̄^γ_{chart γ m} = Γ̄_{γ,m}`. -/
theorem expectedCharge_chart (H : Skeleton V) (hprod : H.Productive)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) :
    H.expectedCharge γ (H.chart γ m) = H.chargedLfp γ m :=
  funext fun R => PricedOutputCharacterization.expectedCharge_output
    ⟨γ, m, H.chargedLfp γ m, hγ, hm,
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hprod⟩ R

/-- **The share row of a subcritical law at its expected charge is the share
vector the chart reads off it.** -/
theorem rowShareAt_expectedCharge (H : Skeleton V) {Q : H.ProdFun} (hsub :
    H.IsSubcriticalLaw Q)
    (γ : H.ProdFun) (R : V) (p : H.Production R) :
    H.rowShareAt γ (H.expectedCharge γ Q) R (Q R) p = H.chartInv γ Q R p := by
  rw [rowShareAt_apply, chartInv_apply]
  congr 1
  exact ChargedChartBijection.sum_mul_prodChargeAtExpected hsub γ R

/-- **Deterministic consistency of the pooled reading.** On a productive grammar `H` at a
positive charge `γ` and a share vector `m_true`, let `Q = chart γ m_true`. Suppose counts `N_n` and
subtree charges `T_n`, divided by an eventually positive normaliser `a_n`, converge to `v(R)·Q(p|R)`
and `v(S)·Γ̄^γ_Q(S)` with `v > 0`. Then the pooled subtree charges `T_n/N_n(S)` converge to
`Γ̄_{γ,m_true}`, the production charges at them converge to the production charges at
`Γ̄_{γ,m_true}`, and the share map at counts read at them converges to `m_true`. -/
theorem pooled_limits (H : Skeleton V) (hprod : H.Productive)
    {γ mstar : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector mstar)
    (m0 : H.ProdFun) {v : V → ℝ} (hv : ∀ R, 0 < v R) {N : ℕ → H.ProdFun} {T : ℕ → V → ℝ}
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hN : ∀ R (p : H.Production R), Tendsto (fun n : ℕ => N n R p / a n) atTop
      (𝓝 (v R * H.chart γ mstar R p)))
    (hT : ∀ S, Tendsto (fun n : ℕ => T n S / a n) atTop
      (𝓝 (v S * H.expectedCharge γ (H.chart γ mstar) S))) :
    (∀ S, Tendsto (fun n =>
        T n S / H.ruleMass (N n) S) atTop (𝓝 (H.chargedLfp γ mstar S))) ∧
    (∀ R (p : H.Production R), Tendsto (fun n => H.prodChargeFun γ (fun S =>
        T n S / H.ruleMass (N n) S)
      R p) atTop (𝓝 (H.prodChargeFun γ (H.chargedLfp γ mstar) R p))) ∧
    (∀ R (p : H.Production R), Tendsto (fun n => H.shareAtCounts γ m0
      (fun S => T n S / H.ruleMass (N n) S) (N n) R p) atTop (𝓝 (mstar R p))) := by
  obtain ⟨hQ, hQpos, hQsub⟩ := ChargedChartBijection.chart_mem hprod hγ hm
  have hdoor := H.expectedCharge_chart hprod hγ hm
  have hsum : ∀ R, ∑ p, H.chart γ mstar R p = 1 := fun R => hQ.2 R
  have hmass : ∀ S, Tendsto (fun n : ℕ => H.ruleMass (N n) S / a n) atTop (𝓝 (v S)) := by
    intro S
    have h := tendsto_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) => hN S p
    rw [← Finset.mul_sum, hsum, mul_one] at h
    simpa only [ruleMass_apply, Finset.sum_div] using h
  have hW : ∀ S, Tendsto (fun n => T n S / H.ruleMass (N n) S) atTop
      (𝓝 (H.chargedLfp γ mstar S)) := by
    intro S
    have h := (hT S).div (hmass S) (hv S).ne'
    rw [hdoor, mul_div_cancel_left₀ _ (hv S).ne'] at h
    refine h.congr' ?_
    filter_upwards [ha] with n hn
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hn.ne']
  have hw : ∀ R (p : H.Production R), Tendsto (fun n => H.prodChargeFun γ
      (fun S => T n S / H.ruleMass (N n) S) R p) atTop
      (𝓝 (H.prodChargeFun γ (H.chargedLfp γ mstar) R p)) := fun R p => by
    simp only [prodChargeFun_apply]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => (hW S).const_mul _)
  refine ⟨hW, hw, fun R p => ?_⟩
  have hden : ∑ p,
      H.chart γ mstar R p * H.prodChargeFun γ (H.expectedCharge γ (H.chart γ mstar)) R p ≠
      0 := by
    rw [show ∑ p,
        H.chart γ mstar R p
            * H.prodChargeFun γ (H.expectedCharge γ (H.chart γ mstar)) R p =
      H.expectedCharge γ (H.chart γ mstar) R from
        ChargedChartBijection.sum_mul_prodChargeAtExpected hQsub γ R]
    exact (ChargedChartBijection.expectedCharge_pos hγ hQ hQsub R).ne'
  have hlim := H.tendsto_shareAtCounts γ m0 (X := H.expectedCharge γ (H.chart γ mstar))
    (fun S => by rw [hdoor]; exact hW S) ha (hv R) (hN R) (by rw [hsum]; exact one_pos) hden p
  rwa [H.rowShareAt_expectedCharge hQsub,
      ChargedChartBijection.chartInv_chart hprod hγ hm] at hlim

end Chart

section Consistency

variable [DecidableEq V]

open DerivationLaw

/-- **Strong consistency of the pooled estimate at every charge, on either arm.** With a share
vector as base shares, and for independent draws from the law at a share vector `m_true` of an
admissible grammar, almost surely, along the unweighted corpora of the first `n` draws: the pooled
subtree charge converges to the solved charges `Γ̄_{γ,m_true}` of the priced skeleton, the pooled
production charges to the production charges at `Γ̄_{γ,m_true}`, the pooled estimate to `m_true`;
the re-priced from-zero solve and output of the estimate converge to the solved charges and drawn
rows at `m_true`; and the estimate is eventually strictly positive. -/
theorem pooled_strong_consistency (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P,
      (∀ R, Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).piecePooledCharge γ)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledCharge γ) R)
        atTop (𝓝 ((G.cutIf cut).chargedLfp γ mstar R))) ∧
      (∀ R (p : G.Production R), Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).piecePooledProdCharge
            γ)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledProdCharge γ)
          R p)
        atTop (𝓝 ((G.cutIf cut).prodChargeFun γ
          ((G.cutIf cut).chargedLfp γ mstar) R p))) ∧
      (∀ R (p : G.Production R), Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate γ m0)
          R p)
        atTop (𝓝 (mstar R p))) ∧
      (∀ R, Tendsto (fun n => (G.cutIf cut).repricedChargedLfp γ (cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate γ m0))
          R)
        atTop (𝓝 ((G.cutIf cut).chargedLfp γ mstar R))) ∧
      (∀ R (p : G.Production R), Tendsto (fun n => (G.cutIf cut).repricedOutput γ (cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate γ m0))
          R p)
        atTop (𝓝 (G.drawnChart cut γ mstar R p))) ∧
      (∀ᶠ n in atTop, ∀ R (p : G.Production R), 0 < (cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate γ m0))
          R p) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  filter_upwards [ae_tendsto_ofSeq_stats hQ hL hadm.charge_pos τ hlaw hind]
    with ω ⟨hc, hT, hTp⟩
  set v : V → ℝ := fun R => (PMF.expect (derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ
      mstar))
    hL s) (fun w => derivVisits G w R)).toReal with hv_def
  have hv : ∀ R, 0 < v R := fun R => ENNReal.toReal_pos
    (expect_derivVisits_ne_zero hQ (drawnChart_safe hadm cut hmstar).2.1 hL (hadm.preconditioned R))
    (expect_derivVisits_ne_top hQ hL s R)
  set c : ℕ → G.Corpus s := fun n =>
    Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n with hc_def
  have hnat : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    (eventually_gt_atTop 0).mono fun n hn => Nat.cast_pos.mpr hn
  -- the three limits of the pooled reading, arm by arm
  have key : (∀ R, Tendsto (fun n => cond cut ((c n).piecePooledCharge γ) ((c n).pooledCharge γ) R)
        atTop (𝓝 ((G.cutIf cut).chargedLfp γ mstar R))) ∧
      (∀ R (p : G.Production R), Tendsto (fun n => cond cut ((c n).piecePooledProdCharge γ)
          ((c n).pooledProdCharge γ) R p)
        atTop (𝓝 ((G.cutIf cut).prodChargeFun γ
          ((G.cutIf cut).chargedLfp γ mstar) R p))) ∧
      (∀ R (p : G.Production R), Tendsto (fun n => cond cut ((c n).cutPooledEstimate γ m0)
          ((c n).pooledEstimate γ m0) R p) atTop (𝓝 (mstar R p))) := by
    cases cut
    · exact G.pooled_limits hadm.productive hadm.charge_pos hmstar m0 hv
        (N := fun n => (c n).count) (T := fun n => (c n).subtreeCharge γ) hnat hc hT
    · exact (Condensation.cutGraph G).pooled_limits
        (Condensation.cutGraph_productive G hadm.productive) (γ := γ) hadm.charge_pos hmstar m0 hv
        (N := fun n => (c n).count) (T := fun n => (c n).pieceSubtreeCharge γ) hnat hc hTp
  obtain ⟨k1, k2, k3⟩ := key
  -- the re-priced from-zero solve and output, by continuity on closed shares with a
  -- productive mask
  have hsafe := fun n => Corpus.pooled_safety G s γ hadm cut m0 hm0 (c n)
  have hmask : ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf mstar
      hmstar.isClosedShare.2.isKeptSet_supportMask)).Productive :=
    (Corpus.countTest G s γ hadm cut (c 0)).2.1 _ fun R p _ =>
      (mem_supportMask _ _ p).mpr (hmstar.1 R p)
  have hcont :=
      (G.cutIf cut).tendsto_chargedLfp_and_chart_of_eventually_isClosedShare
    γ hadm.charge_pos mstar hmstar.isClosedShare hmask
    (m := fun n => cond cut ((c n).cutPooledEstimate γ m0) ((c n).pooledEstimate γ m0))
    (Eventually.of_forall fun n =>
      ⟨(hsafe n).1.1, (hsafe n).1.2, (hsafe n).2.2.2.2.2.1.1⟩) k3
  refine ⟨k1, k2, k3, fun R => ?_, fun R p => ?_, ?_⟩
  · refine ((continuous_apply R).tendsto _).comp hcont.1 |>.congr fun n => ?_
    exact (congrFun ((G.cutIf cut).repricedChargedLfp_eq γ _) R).symm
  · refine ((continuous_apply p).tendsto _).comp (((continuous_apply R).tendsto _).comp
      hcont.2) |>.congr fun n => ?_
    exact (congrFun (congrFun ((G.cutIf cut).repricedOutput_eq γ _) R) p).symm
  · have hall : ∀ R (p : G.Production R), ∀ᶠ n in atTop, 0 < (cond cut ((c n).cutPooledEstimate γ
        m0)
        ((c n).pooledEstimate γ m0)) R p := fun R p =>
      (k3 R p).eventually (lt_mem_nhds (hmstar.1 R p))
    exact eventually_all.mpr fun R => eventually_all.mpr (hall R)

end Consistency

end Skeleton

open ProbabilityTheory.ConfidenceBox PricedGrammars.CornerTransfer Dinkelbach
  PricedGrammars.Skeleton in
open scoped BigOperators Matrix Uniformity in
/-- At a nonnegative production function `γ` in place of the charge, the shares the chart reads off
a subcritical law lie in the share enclosure over any box containing its row and any nonnegative
expected-charge bracket containing its expected charge. -/
theorem CertifiedDecisions.chartInv_mem_shareEnclosure {V : Type*} [Fintype V] [DecidableEq V]
    {H : PricedGrammars.Skeleton V} {γ Q Phat : H.ProdFun} {h lo hi : V → ℝ}
    (hγ : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ γ R p) (hlo : (0 : V → ℝ) ≤ lo)
    (hsub : H.IsSubcriticalLaw Q) {R : V}
    (hmem : Q R ∈ ProbabilityTheory.ConfidenceBox.box (Phat R) (h R))
    (hloE : lo ≤ H.expectedCharge γ Q) (hEhi : H.expectedCharge γ Q ≤ hi) (p : H.Production
        R) :
    H.shareEnclosureDn γ Phat h lo hi R p ≤ H.chartInv γ Q R p ∧ H.chartInv γ Q R p ≤
    H.shareEnclosureUp γ Phat h lo hi R p := by
  set S := (fun qx : (H.Production R → ℝ) × (V → ℝ) => H.rowShareAt γ qx.2 R qx.1 p) ''
    (box (Phat R) (h R) ×ˢ Set.Icc lo hi) with hS
  have hin : H.chartInv γ Q R p ∈ S :=
    ⟨(Q R, H.expectedCharge γ Q), ⟨hmem, hloE, hEhi⟩,
        rowShareAt_expectedCharge H hsub γ R p⟩
  have hbd : ∀ y ∈ S, 0 ≤ y ∧ y ≤ H.n R := by
    rintro _ ⟨⟨q, x⟩, ⟨hq, hx, -⟩, rfl⟩
    exact rowShareAt_nonneg_le hγ (hlo.trans hx) hq.1.1 p
  exact ⟨csInf_le ⟨0, fun y hy => (hbd y hy).1⟩ hin,
    le_csSup ⟨(H.n R : ℝ), fun y hy => (hbd y hy).2⟩ hin⟩

end PricedGrammars

end PooledConsistency
