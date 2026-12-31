/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.CountTest
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The MAP estimate of a prior read as counts, and its limit as the prior strength vanishes

At an admissible grammar `G` with start `s` and charge `γ`, a base share vector `m⁰` and a prior
strength `ω₀ > 0`, on either arm (`cut : Bool`), the augmented counts `cnt^pr = cnt + ω₀·t^0_s` of a
weighted corpus (`Skeleton.Corpus.augmentedCount`) are a strictly positive flow with root mass
`(Σ_i ω_i + ω₀)·𝟙_s`, anchored there. Their count-system shares, the MAP estimate `m̂^pr`
(`Skeleton.Corpus.mapEstimate`), are a strictly positive share vector whose law has expected
uses `cnt^pr/(Σ_i ω_i + ω₀)`; its pricing output is the ratio of augmented counts; it is the unique
maximiser of the augmented likelihood over share vectors; and it moves continuously with the
strength, towards the base as `ω₀ → ∞`.

As `ω₀ → 0⁺` the MAP estimate converges at every rule. The limit `m₀` is the count-system share
vector of the mixed counts `N₀`: the corpus counts on the rules the corpus visits and `t^0_s` on the
others. It is a closed share vector with productive support on the priced skeleton and is priced by
its mask (re-priced output proper, strictly positive on the support, subcritical on `G`); its
re-priced output is the corpus frequency `cnt(p)/cnt(R)` at a visited rule and the base's output at
an unvisited rule; and it is zero at the zero-count productions of the visited rules.

## Main results

Count ratios and the Gibbs inequality:
* `Skeleton.eq_countRatio_of_sum_mul_log_eq` — on a skeleton, a proper,
  strictly positive assignment whose log-likelihood of strictly positive counts `N` equals the
  value at the count ratios `N(p)/N(R)` is the count ratios (the equality case of the Gibbs
  inequality, from the row lemma `Real.sum_mul_log_div_sum_sub_nonneg_and_eq` of
  `PricedGrammars.Classical.InformationTheory.Gibbs`);
* `Skeleton.prod_rpow_le_prod_countRatio_rpow` (`N ≥ 0`) and
  `Skeleton.eq_countRatio_of_prod_rpow_eq` (`N > 0`) — over every proper assignment of rows
  (zero entries allowed, read through real powers) on a skeleton,
  `Π_R Π_p Q(p|R)^{N(p)}` is at most its value at the count ratios, with equality only there;

The MAP estimate at a positive strength:
* `Skeleton.Corpus.conservesFlow_augmentedCount` (`ω₀ ≥ 0`),
  `Skeleton.Corpus.isAnchored_augmentedCount` (`ω₀ > 0`) — the augmented counts as a flow;
* `Skeleton.Corpus.isShareVector_mapEstimate`,
  `Skeleton.Corpus.lintegral_useCount_mapEstimate`,
  `Skeleton.Corpus.eq_mapEstimate_of_lintegral_useCount`,
  `Skeleton.Corpus.mapEstimate_of_size_eq_zero` — the MAP estimate is a share vector, its
  law has expected uses `cnt^pr/(Σ_i ω_i + ω₀)` and is the only share vector whose law has them, and
  the empty corpus gives back `m⁰`;
* `Skeleton.Corpus.drawnChart_mapEstimate_eq`,
  `Skeleton.Corpus.drawnChart_mapEstimate_of_not_isVisited` — the output of `m̂^pr` is
  `(cnt(p) + ω₀·t^0_s(p))/(cnt(R) + ω₀·v⁰_s(R))`, the base's output at rules the corpus never
  visits;
* `Skeleton.Corpus.augmentedLogLik_le_mapEstimate`,
  `Skeleton.Corpus.eq_mapEstimate_of_augmentedLogLik_eq`,
  `Skeleton.Corpus.countRatio_augmentedCount_eq_drawnChart` — `m̂^pr` is the unique maximiser
  of the augmented likelihood over share vectors and its output is the count ratios of `cnt^pr`;

Dependence on the strength:
* `Skeleton.Corpus.continuousOn_mapEstimate`,
  `Skeleton.Corpus.tendsto_mapEstimate_atTop`,
  `Skeleton.Corpus.tendsto_drawnChart_mapEstimate_zero` — `ω₀ ↦ m̂^pr` is continuous on
  `(0, ∞)` and tends to `m⁰` as `ω₀ → ∞`; as `ω₀ → 0⁺` the output at a visited rule tends to
  `cnt(p)/cnt(R)`.
* `Skeleton.Corpus.mapEstimate_zero_limit` — for every weighted corpus (the empty one
  included), on either arm: `m̂^pr → m₀` as `ω₀ → 0⁺`, with `m₀` gated, priced by its mask, its
  re-priced output the corpus frequencies at visited rules and the base's output at unvisited
  rules, and zero at the zero-count productions of visited rules.

The corpus statements assume an admissible grammar and a base share vector (except the unfolding
`Skeleton.Corpus.mapEstimate_eq_countSystemShares_div` and
`Skeleton.Corpus.totalWeight_nonneg`), and a strength `ω₀ > 0` where one is fixed, except
`ω₀ ≥ 0` for the flow and any `ω₀` for `Skeleton.Corpus.ruleMass_augmentedCount`.

## Modeling decisions

* **Pricing coordinates only.** The base enters as counts (its expected uses `t^0_s`, a sibling
  definition); the MAP estimate and its limit are share vectors computed by the count system and
  the share map at counts of the priced skeleton; every row named here is a pricing output
  (`drawnChart`, `repricedOutput`) or a ratio of counts compared with one. No row is smoothed, mixed
  or edited: the mixed object `N₀` is a count vector, and only the per-rule ratios of its counts
  enter its shares.
* **Counts up to scale.** The share map reads counts up to a positive factor
  (`Skeleton.countSystemShares_const_mul`), so `m̂^pr` is also the shares of
  `cnt^pr/(Σ_i ω_i + ω₀)`, a flow with root mass `𝟙_s`; the attainment and uniqueness results for
  such targets then apply.
* **Per-rule ratios.** On an unvisited rule the augmented counts are `ω₀·t^0_s`; rescaling each
  rule by its own factor (`1` on visited rules, `1/ω₀` on the others) leaves the shares unchanged
  (`Skeleton.countSystemShares_rule_mul`), so `m̂^pr` is the shares of a count vector
  depending affinely on `ω₀` whose value at `ω₀ = 0` is `N₀`.
* **Continuity within the nonnegative counts.** `N₀` has zero entries, so the count system is
  read on the nonnegative orthant, where a strictly subinvariant vector of the limit's count
  matrix keeps the spectral radius below one nearby
  (`Skeleton.spectralRadius_countMatrix_splice_lt_one`,
  `Skeleton.continuousWithinAt_countSystemShares`); there the Neumann solve is
  `(1 − M_N)⁻¹·d_N`.
* **The likelihood over rows with zeros** is read through real powers, `0^x = 0` for `x > 0`, never
  through `log 0`; over strictly positive rows (the outputs of share vectors) it is read through
  `Real.log`.
* **Topology.** Production functions carry the product topology; `ω₀ → 0` is from the right.

## Scope

* Nothing is claimed at `ω₀ ≤ 0` beyond the flow statement at `ω₀ = 0` and the rule-mass
  identity, nor at a base that is not a share vector, nor at a grammar that is not admissible.
* Nothing is stated comparing `m₀` with the plug-in estimate at unvisited rules, and no rate of
  convergence of `m̂^pr` to `m₀` is stated.
* No density on share vectors, no Dirichlet reading of the prior factor and no mode in share
  coordinates is stated: the optimality is that of the augmented likelihood, a function of counts.
* The equality case of the likelihood inequalities over rows needs strictly positive counts.

## Tags

prior, pseudo-counts, augmented counts, MAP estimate, Gibbs inequality, count ratios, count system,
spectral radius, continuity
-/

@[expose] public section
section MapEstimate

open Filter Topology MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

/-! ### Count ratios maximise the likelihood of positive counts -/

section CountRatio

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The count ratios are the only maximiser among positive rows.** For a proper, strictly
positive assignment `Q` on a skeleton and strictly positive counts `N`, if
`Σ_R Σ_{p∈R} N(p)·ln Q(p|R)` equals its value at the count ratios `N(p)/N(R)`, then `Q` is the
count ratios. -/
theorem eq_countRatio_of_sum_mul_log_eq {Q N : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p)
    (hN : ∀ R (p : G.Production R), 0 < N R p)
    (h : ∑ R, ∑ p : G.Production R, N R p * Real.log (Q R p) =
      ∑ R, ∑ p : G.Production R, N R p * Real.log (N R p / G.ruleMass N R)) :
    Q = fun R p => N R p / G.ruleMass N R := by
  have hS : ∀ R, 0 < G.ruleMass N R := fun R => by
    obtain ⟨p⟩ : Nonempty (G.Production R) := inferInstance
    exact Finset.sum_pos (fun p _ => hN R p) ⟨p, Finset.mem_univ _⟩
  have hrow : ∀ R, 0 ≤ ∑ p : G.Production R,
      N R p * (Real.log (N R p / G.ruleMass N R) - Real.log (Q R p)) := fun R =>
    (Real.sum_mul_log_div_sum_sub_nonneg_and_eq (hQpos R) (hQ.2 R)
      (fun p => (hN R p).le) (hS R)).1
  have hsum : ∑ R, ∑ p : G.Production R,
      N R p * (Real.log (N R p / G.ruleMass N R) - Real.log (Q R p)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun R _ => hrow R).mp hsum
  funext R p
  exact (Real.sum_mul_log_div_sum_sub_nonneg_and_eq (hQpos R) (hQ.2 R)
    (fun p => (hN R p).le) (hS R)).2 (hzero R (Finset.mem_univ R)).le p

/-- **The likelihood of counts is largest at the count ratios**, over every proper assignment
of rows (zero entries allowed, read through real powers) on a skeleton:
`Π_R Π_{p∈R} Q(p|R)^{N(p)} ≤ Π_R Π_{p∈R} (N(p)/N(R))^{N(p)}` for `N ≥ 0`. -/
theorem prod_rpow_le_prod_countRatio_rpow {Q N : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hN : ∀ R (p : G.Production R), 0 ≤ N R p) :
    ∏ R, ∏ p : G.Production R, Q R p ^ N R p ≤
      ∏ R, ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p :=
  Finset.prod_le_prod
    (fun R _ => Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hQ.1 R p) _)
    (fun R _ => prod_rpow_le_prod_rpow_self (hQ.1 R) (hQ.2 R).le (hN R))

/-- **The likelihood of positive counts attains its maximum only at the count ratios**: over
proper assignments of rows (zero entries allowed) on a skeleton, with `N > 0`,
equality in `prod_rpow_le_prod_countRatio_rpow` forces `Q = N/N(R)`. -/
theorem eq_countRatio_of_prod_rpow_eq {Q N : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hN : ∀ R (p : G.Production R), 0 < N R p)
    (h : ∏ R, ∏ p : G.Production R, Q R p ^ N R p =
      ∏ R, ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p) :
    Q = fun R p => N R p / G.ruleMass N R := by
  have hmass : ∀ R (p : G.Production R), 0 < G.ruleMass N R := fun R p =>
    lt_of_lt_of_le (hN R p) (by
      rw [ruleMass_apply]
      exact Finset.single_le_sum (fun q _ => (hN R q).le) (Finset.mem_univ p))
  have hratio : ∀ R (p : G.Production R), 0 < N R p / G.ruleMass N R := fun R p =>
    div_pos (hN R p) (hmass R p)
  have hrhs : 0 < ∏ R, ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p :=
    Finset.prod_pos fun R _ => Finset.prod_pos fun p _ => Real.rpow_pos_of_pos (hratio R p) _
  have hQpos : ∀ R (p : G.Production R), 0 < Q R p := by
    intro R p
    rcases (hQ.1 R p).lt_or_eq with hp | hp
    · exact hp
    · exfalso
      have h0 : ∏ R, ∏ p : G.Production R, Q R p ^ N R p = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ R) (Finset.prod_eq_zero (Finset.mem_univ p)
          (by rw [← hp, Real.zero_rpow (hN R p).ne']))
      rw [h0] at h
      exact hrhs.ne' h.symm
  refine eq_countRatio_of_sum_mul_log_eq hQ hQpos hN ?_
  have hlog := congrArg Real.log h
  rw [Real.log_prod (fun R _ => (Finset.prod_pos fun p _ =>
      Real.rpow_pos_of_pos (hQpos R p) _).ne'),
    Real.log_prod (fun R _ => (Finset.prod_pos fun p _ =>
      Real.rpow_pos_of_pos (hratio R p) _).ne')] at hlog
  have hrow : ∀ (f : G.ProdFun), (∀ R (p : G.Production R), 0 < f R p) →
      ∑ R, Real.log (∏ p : G.Production R, f R p ^ N R p) =
        ∑ R, ∑ p : G.Production R, N R p * Real.log (f R p) := fun f hf =>
    Finset.sum_congr rfl fun R _ => by
      rw [Real.log_prod (fun p _ => (Real.rpow_pos_of_pos (hf R p) _).ne')]
      exact Finset.sum_congr rfl fun p _ => Real.log_rpow (hf R p) _
  rw [hrow Q hQpos, hrow _ hratio] at hlog
  exact hlog

end CountRatio

/-! ### The augmented counts as a flow, and the MAP estimate -/

namespace Corpus

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}
  {γ : G.ProdFun}

omit [DecidableEq V] in
/-- The total weight of a corpus is nonnegative. -/
theorem totalWeight_nonneg (c : G.Corpus s) : 0 ≤ c.totalWeight :=
  Finset.sum_nonneg fun i _ => (c.weight_pos i).le

/-- **The augmented counts conserve flow** on `G` with root mass `(Σ_i ω_i + ω₀)·𝟙_s`, at an
admissible grammar, a base share vector and a strength `ω₀ ≥ 0`, on either arm, with `ω_i` the
weights of the corpus. -/
theorem conservesFlow_augmentedCount (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) :
    G.ConservesFlow (c.augmentedCount cut γ m0 ω₀) (Pi.single s (c.totalWeight + ω₀)) := by
  have h := (conservesFlow_count c).add
    ((conservesFlow_drawnUses hadm cut hm0).const_mul hω₀)
  have hroot : Pi.single s c.totalWeight + ω₀ • (Pi.single s 1 : V → ℝ) =
      Pi.single s (c.totalWeight + ω₀) := by
    funext R
    by_cases hR : R = s
    · subst hR; simp
    · simp [hR]
  rwa [rootMass_eq_single, hroot] at h

/-- **The augmented counts are anchored** at `(Σ_i ω_i + ω₀)·𝟙_s`, at an admissible grammar, a base
share vector and a strength `ω₀ > 0`, on either arm, with `ω_i` the weights of the corpus. -/
theorem isAnchored_augmentedCount (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    G.IsAnchored (c.augmentedCount cut γ m0 ω₀) (Pi.single s (c.totalWeight + ω₀)) := by
  have h := IsAnchored.add (conservesFlow_count c) (isAnchored_count c)
    ((conservesFlow_drawnUses hadm cut hm0).const_mul hω₀.le)
    ((isAnchored_drawnUses hadm cut hm0).const_mul hω₀)
  have hroot : Pi.single s c.totalWeight + ω₀ • (Pi.single s 1 : V → ℝ) =
      Pi.single s (c.totalWeight + ω₀) := by
    funext R
    by_cases hR : R = s
    · subst hR; simp
    · simp [hR]
  rwa [rootMass_eq_single, hroot] at h

/-- The augmented counts `cnt^pr` per unit of root mass, `cnt^pr/(Σ_i ω_i + ω₀)` with `ω_i` the
weights of the corpus, conserve flow with root mass `𝟙_s` and are anchored there, at an admissible
grammar, a base share vector and a prior strength `ω₀ > 0`. -/
theorem conservesFlow_isAnchored_augmentedCount_div (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ}
    (hω₀ : 0 < ω₀) :
    G.ConservesFlow (fun R p => (c.totalWeight + ω₀)⁻¹ * c.augmentedCount cut γ m0 ω₀ R p)
        (Pi.single s 1) ∧
      G.IsAnchored (fun R p => (c.totalWeight + ω₀)⁻¹ * c.augmentedCount cut γ m0 ω₀ R p)
        (Pi.single s 1) := by
  have hk : 0 < c.totalWeight + ω₀ := add_pos_of_nonneg_of_pos c.totalWeight_nonneg hω₀
  have hroot : (c.totalWeight + ω₀)⁻¹ • Pi.single s (c.totalWeight + ω₀) =
      (Pi.single s 1 : V → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hk.ne']
  have h1 := (c.conservesFlow_augmentedCount hadm cut hm0 hω₀.le).const_mul (inv_pos.2 hk).le
  have h2 := (c.isAnchored_augmentedCount hadm cut hm0 hω₀).const_mul (inv_pos.2 hk)
  rw [hroot] at h1 h2
  exact ⟨h1, h2⟩

/-- The MAP estimate reads the augmented counts up to scale: it is the count-system shares of
`cnt^pr/(Σ_i ω_i + ω₀)` at a prior strength `ω₀ > 0`, with `cnt^pr` the augmented counts and `ω_i`
the weights of the corpus. -/
theorem mapEstimate_eq_countSystemShares_div (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun)
    {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    c.mapEstimate cut γ m0 ω₀ = (G.cutIf cut).countSystemShares γ m0
      (fun R p => (c.totalWeight + ω₀)⁻¹ * c.augmentedCount cut γ m0 ω₀ R p) :=
  ((G.cutIf cut).countSystemShares_const_mul γ m0 _
    (inv_pos.2 (add_pos_of_nonneg_of_pos c.totalWeight_nonneg hω₀))).symm

/-- **The MAP estimate is a strictly positive share vector**, at an admissible grammar, a base share
vector and a prior strength `ω₀ > 0`, on either arm. -/
theorem isShareVector_mapEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    G.IsShareVector (c.mapEstimate cut γ m0 ω₀) :=
  isShareVector_countSystemShares hadm cut hm0 (c.augmentedCount_pos hadm cut hm0 hω₀)

/-- **The law of the MAP estimate has expected uses `cnt^pr/(Σ_i ω_i + ω₀)`**, at an admissible
grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm, with `cnt^pr` the
augmented counts and `ω_i` the weights of the corpus. -/
theorem lintegral_useCount_mapEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (R : V) (p : G.Production R) :
    ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ (c.mapEstimate cut γ m0 ω₀) s =
      ENNReal.ofReal (c.augmentedCount cut γ m0 ω₀ R p / (c.totalWeight + ω₀)) := by
  obtain ⟨h1, h2⟩ := c.conservesFlow_isAnchored_augmentedCount_div hadm cut hm0 hω₀
  rw [c.mapEstimate_eq_countSystemShares_div cut γ m0 hω₀, div_eq_inv_mul]
  exact lintegral_useCount_countSystemShares hadm cut hm0 h1 h2 R p

/-- **Only the MAP estimate has those expected uses**: a share vector whose law has expected uses
`cnt^pr/(Σ_i ω_i + ω₀)` is the MAP estimate, at an admissible grammar, a base share vector and a
prior strength `ω₀ > 0`, on either arm, with `cnt^pr` the augmented counts and `ω_i` the weights of
the corpus.
-/
theorem eq_mapEstimate_of_lintegral_useCount (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {m : G.ProdFun} (hm : G.IsShareVector m)
    (huses : ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
      ENNReal.ofReal (c.augmentedCount cut γ m0 ω₀ R p / (c.totalWeight + ω₀))) :
    m = c.mapEstimate cut γ m0 ω₀ := by
  have hk : 0 < c.totalWeight + ω₀ := add_pos_of_nonneg_of_pos c.totalWeight_nonneg hω₀
  rw [c.mapEstimate_eq_countSystemShares_div cut γ m0 hω₀]
  refine eq_countSystemShares_of_lintegral_useCount hadm cut m0
    (fun R p => mul_pos (inv_pos.2 hk) (c.augmentedCount_pos hadm cut hm0 hω₀ R p)) hm
    fun R p => ?_
  rw [huses R p, div_eq_inv_mul]

/-- **The empty corpus gives back the base**: a corpus of size zero has MAP estimate `m⁰`, at an
admissible grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm. -/
theorem mapEstimate_of_size_eq_zero (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hc : c.size = 0) : c.mapEstimate cut γ m0 ω₀ = m0 := by
  rw [mapEstimate, c.augmentedCount_of_size_eq_zero hc]
  change (G.cutIf cut).countSystemShares γ m0
    (fun R p => ω₀ * G.drawnUses cut γ m0 s R p) = m0
  exact ((G.cutIf cut).countSystemShares_const_mul γ m0 _ hω₀).trans
    (eq_countSystemShares_of_lintegral_useCount hadm cut m0 (drawnUses_pos hadm cut hm0) hm0
      (lintegral_useCount_shareLaw hadm cut hm0)).symm

/-- **The expected uses at the MAP estimate** are `cnt^pr/(Σ_i ω_i + ω₀)`, at an admissible grammar,
a base share vector and a prior strength `ω₀ > 0`, on either arm, with `cnt^pr` the augmented counts
and `ω_i` the weights of the corpus. -/
theorem drawnUses_mapEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    G.drawnUses cut γ (c.mapEstimate cut γ m0 ω₀) s =
      fun R p => c.augmentedCount cut γ m0 ω₀ R p / (c.totalWeight + ω₀) := by
  have hk : 0 < c.totalWeight + ω₀ := add_pos_of_nonneg_of_pos c.totalWeight_nonneg hω₀
  have hm := c.isShareVector_mapEstimate hadm cut hm0 hω₀
  funext R p
  have h := (lintegral_useCount_shareLaw hadm cut hm R p).symm.trans
    (c.lintegral_useCount_mapEstimate hadm cut hm0 hω₀ R p)
  exact (ENNReal.ofReal_eq_ofReal_iff (drawnUses_pos hadm cut hm R p).le
    (div_nonneg (c.augmentedCount_pos hadm cut hm0 hω₀ R p).le hk.le)).mp h

/-- **The output of the MAP estimate is the ratio of augmented counts** `cnt^pr(p)/cnt^pr(R)`, at an
admissible grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm. -/
theorem drawnChart_mapEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (R : V) (p : G.Production R) :
    G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p =
      c.augmentedCount cut γ m0 ω₀ R p / G.ruleMass (c.augmentedCount cut γ m0 ω₀) R := by
  have hk : 0 < (c.totalWeight + ω₀)⁻¹ :=
    inv_pos.2 (add_pos_of_nonneg_of_pos c.totalWeight_nonneg hω₀)
  obtain ⟨h1, h2⟩ := c.conservesFlow_isAnchored_augmentedCount_div hadm cut hm0 hω₀
  have hmass : G.ruleMass (fun R p => (c.totalWeight + ω₀)⁻¹ *
      c.augmentedCount cut γ m0 ω₀ R p) R =
      (c.totalWeight + ω₀)⁻¹ * G.ruleMass (c.augmentedCount cut γ m0 ω₀) R := by
    simp only [ruleMass_apply, Finset.mul_sum]
  have hpos : 0 < G.ruleMass (fun R p => (c.totalWeight + ω₀)⁻¹ *
      c.augmentedCount cut γ m0 ω₀ R p) R :=
    ruleMass_pos_of_isCountTarget
      (fun R p => mul_pos hk (c.augmentedCount_pos hadm cut hm0 hω₀ R p)) R
  rw [c.mapEstimate_eq_countSystemShares_div cut γ m0 hω₀]
  refine ((countSystemShares_of_anchored hadm cut hm0 h1 h2).2.2.1 R hpos p).trans ?_
  rw [hmass, mul_div_mul_left _ _ hk.ne']

/-- The rule mass of the augmented counts is `cnt(R) + ω₀·v⁰_s(R)`, at an admissible grammar and a
base share vector, on either arm, with `ω₀` the prior strength and `v⁰_s` the base's tree-law
visitation. -/
theorem ruleMass_augmentedCount (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) (ω₀ : ℝ) (R : V) :
    G.ruleMass (c.augmentedCount cut γ m0 ω₀) R =
      c.ruleCount R + ω₀ * G.drawnTreeLawVisitation cut γ m0 s R := by
  have hsum := (drawnChart_safe hadm cut hm0).1.2 R
  simp only [ruleMass_apply, augmentedCount_apply, priorCounts_apply, drawnUses_apply,
    Finset.sum_add_distrib, ruleCount_apply, ← Finset.mul_sum, hsum, mul_one]

/-- **What the prior adds, read at the output**: the output of the MAP estimate is
`(cnt(p) + ω₀·t^0_s(p))/(cnt(R) + ω₀·v⁰_s(R))`, at an admissible grammar, a base share vector and a
prior strength `ω₀ > 0`, on either arm, with `t^0_s` the base's expected uses and `v⁰_s` its
tree-law visitation. -/
theorem drawnChart_mapEstimate_eq (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (R : V) (p : G.Production R) :
    G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p =
      (c.count R p + ω₀ * G.drawnUses cut γ m0 s R p) /
        (c.ruleCount R + ω₀ * G.drawnTreeLawVisitation cut γ m0 s R) := by
  rw [c.drawnChart_mapEstimate hadm cut hm0 hω₀, c.ruleMass_augmentedCount hadm cut hm0]
  rfl

/-- **At a rule the corpus never visits the MAP estimate prices the base's output**, at an
admissible grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm. -/
theorem drawnChart_mapEstimate_of_not_isVisited (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {R : V} (hR : ¬ c.IsVisited R) (p : G.Production R) :
    G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p = G.drawnChart cut γ m0 R p := by
  have hrc : c.ruleCount R = 0 := le_antisymm (not_lt.mp hR) (c.ruleCount_nonneg R)
  have hcp : c.count R p = 0 := by
    rw [ruleCount_apply] at hrc
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => c.count_nonneg R q).mp hrc p
      (Finset.mem_univ p)
  have hv := drawnTreeLawVisitation_pos hadm cut hm0 R
  rw [c.drawnChart_mapEstimate_eq hadm cut hm0 hω₀, hrc, hcp, drawnUses_apply]
  field_simp
  ring

/-! ### Optimality of the MAP estimate -/

/-- **The count ratios of the augmented counts are the output of the MAP estimate**, at an
admissible grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm:
`drawnChart_mapEstimate` as an equality of production functions. -/
theorem countRatio_augmentedCount_eq_drawnChart (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    (fun R p => c.augmentedCount cut γ m0 ω₀ R p /
        G.ruleMass (c.augmentedCount cut γ m0 ω₀) R) =
      G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) :=
  funext fun R => funext fun p => (c.drawnChart_mapEstimate hadm cut hm0 hω₀ R p).symm

/-- **The MAP estimate maximises the augmented likelihood** over share vectors, at an admissible
grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm. -/
theorem augmentedLogLik_le_mapEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    c.augmentedLogLik cut γ m0 ω₀ m ≤
      c.augmentedLogLik cut γ m0 ω₀ (c.mapEstimate cut γ m0 ω₀) := by
  obtain ⟨hQ, hQpos, -⟩ := drawnChart_safe hadm cut hm
  have h := sum_mul_log_sub_nonneg (Q := G.drawnChart cut γ m)
    (Q' := G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀)) (N := c.augmentedCount cut γ m0 ω₀)
    hQ (fun T p => (c.augmentedCount_pos hadm cut hm0 hω₀ T p).le)
    (fun T p _ => hQpos T p) (fun R _ p => c.drawnChart_mapEstimate hadm cut hm0 hω₀ R p)
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] at h
  rw [augmentedLogLik_eq, augmentedLogLik_eq]
  exact h

/-- **The MAP estimate is the only maximiser** of the augmented likelihood over share vectors, at an
admissible grammar, a base share vector and a prior strength `ω₀ > 0`, on either arm. -/
theorem eq_mapEstimate_of_augmentedLogLik_eq (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {m : G.ProdFun} (hm : G.IsShareVector m)
    (h : c.augmentedLogLik cut γ m0 ω₀ m =
      c.augmentedLogLik cut γ m0 ω₀ (c.mapEstimate cut γ m0 ω₀)) :
    m = c.mapEstimate cut γ m0 ω₀ := by
  obtain ⟨hQ, hQpos, -⟩ := drawnChart_safe hadm cut hm
  rw [augmentedLogLik_eq, augmentedLogLik_eq] at h
  simp only [c.drawnChart_mapEstimate hadm cut hm0 hω₀] at h
  have hQ' := eq_countRatio_of_sum_mul_log_eq hQ hQpos
    (c.augmentedCount_pos hadm cut hm0 hω₀) h
  exact (bijOn_drawnChart hadm cut).injOn hm (c.isShareVector_mapEstimate hadm cut hm0 hω₀)
    (hQ'.trans (c.countRatio_augmentedCount_eq_drawnChart hadm cut hm0 hω₀))

/-! ### The ends of the strength -/

/-- **The MAP estimate is continuous in the strength** on `(0, ∞)`, at an admissible grammar and a
base share vector, on either arm. -/
theorem continuousOn_mapEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) :
    ContinuousOn (fun ω₀ : ℝ => c.mapEstimate cut γ m0 ω₀) (Set.Ioi 0) := by
  intro ω₀ hω₀
  have hω₀' : 0 < ω₀ := hω₀
  refine ContinuousAt.continuousWithinAt ?_
  have hk : 0 < (c.totalWeight + ω₀)⁻¹ :=
    inv_pos.2 (add_pos_of_nonneg_of_pos c.totalWeight_nonneg hω₀')
  set g : ℝ → (Σ R : V, G.Production R) → ℝ := fun ω a =>
    (c.totalWeight + ω₀)⁻¹ * (c.count a.1 a.2 + ω * G.drawnUses cut γ m0 s a.1 a.2) with hg
  have heq : (fun ω : ℝ => c.mapEstimate cut γ m0 ω) = fun ω => countShareMap cut γ m0 (g ω) :=
    funext fun ω => ((G.cutIf cut).countSystemShares_const_mul γ m0 _ hk).symm
  have hm := c.isShareVector_mapEstimate hadm cut hm0 hω₀'
  have hz : g ω₀ = fun a => meanPerTreeStats cut γ (c.mapEstimate cut γ m0 ω₀) s (Sum.inl a) := by
    funext a
    obtain ⟨R, p⟩ := a
    rw [meanPerTreeStats_inl_eq_drawnUses hadm cut hm, c.drawnUses_mapEstimate hadm cut hm0 hω₀']
    exact (div_eq_inv_mul _ _).symm
  have hdiff := (countShareMap_meanPerTreeStats hadm cut hm m0).2.1
  rw [← hz] at hdiff
  rw [heq]
  have hgc : Continuous g := continuous_pi fun a => by fun_prop
  exact hdiff.continuousAt.comp hgc.continuousAt

/-- **The MAP estimate tends to the base** as the strength grows, at an admissible grammar and a
base share vector, on either arm. -/
theorem tendsto_mapEstimate_atTop (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) :
    Tendsto (fun ω₀ : ℝ => c.mapEstimate cut γ m0 ω₀) atTop (𝓝 m0) := by
  obtain ⟨h0, hdiff, -⟩ := countShareMap_meanPerTreeStats hadm cut hm0 m0
  set g : ℝ → (Σ R : V, G.Production R) → ℝ := fun ω a =>
    ω⁻¹ * c.count a.1 a.2 + G.drawnUses cut γ m0 s a.1 a.2 with hg
  have hlimg : Tendsto g atTop (𝓝 fun a => meanPerTreeStats cut γ m0 s (Sum.inl a)) := by
    rw [tendsto_pi_nhds]
    intro a
    obtain ⟨R, p⟩ := a
    rw [meanPerTreeStats_inl_eq_drawnUses hadm cut hm0]
    have h := (tendsto_inv_atTop_zero.mul_const (c.count R p)).add_const
      (G.drawnUses cut γ m0 s R p)
    rwa [zero_mul, zero_add] at h
  have hlim := hdiff.continuousAt.tendsto.comp hlimg
  rw [h0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  have e : (fun R p => (g ω) ⟨R, p⟩) = fun R p => ω⁻¹ * c.augmentedCount cut γ m0 ω R p := by
    funext R p
    simp only [hg, augmentedCount_apply, priorCounts_apply]
    field_simp
  exact (congrArg (fun N => (G.cutIf cut).countSystemShares γ m0 N) e).trans
    ((G.cutIf cut).countSystemShares_const_mul γ m0 _ (inv_pos.2 hω))

/-- **As the strength vanishes the output at a visited rule tends to the corpus frequencies**
`cnt(p)/cnt(R)`, at an admissible grammar and a base share vector, on either arm. -/
theorem tendsto_drawnChart_mapEstimate_zero (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (c : G.Corpus s) {R : V} (hR : c.IsVisited R)
    (p : G.Production R) :
    Tendsto (fun ω₀ : ℝ => G.drawnChart cut γ (c.mapEstimate cut γ m0 ω₀) R p) (𝓝[>] 0)
      (𝓝 (c.count R p / c.ruleCount R)) := by
  have hcont : ContinuousAt (fun ω : ℝ => (c.count R p + ω * G.drawnUses cut γ m0 s R p) /
      (c.ruleCount R + ω * G.drawnTreeLawVisitation cut γ m0 s R)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using (hR : 0 < c.ruleCount R).ne'
  have h := hcont.tendsto
  simp only [zero_mul, add_zero] at h
  refine (tendsto_nhdsWithin_of_tendsto_nhds h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact (c.drawnChart_mapEstimate_eq hadm cut hm0 hω R p).symm

end Corpus

end Skeleton

end PricedGrammars

end MapEstimate

section MapZeroLimit

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

section ZeroLimit

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Corpus

/-- **The limit of the MAP estimate as the strength vanishes.** At an admissible grammar and a base
share vector `m⁰`, on either arm and for every weighted corpus, let `N₀` be the corpus counts on
the visited rules and the base's expected uses `t^0_s` on the others, and `m₀` its count-system
shares on the priced skeleton. Then `m̂^pr → m₀` as `N^pr → 0⁺` (product topology); `m₀` is a gated
closed share vector priced by its mask (the support, a kept set by the gated share's
normalization; its from-zero solve a fixed point; re-priced output proper,
positive on the support and subcritical on `G`); its re-priced output is `cnt(p)/cnt(R)` at a
visited rule and the base's output `P⁰` at an unvisited rule; and it is zero at a zero-count
production of a visited rule. -/
theorem mapEstimate_zero_limit (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) (N₀ m₀ : G.ProdFun)
    (hN₀ : N₀ = fun R p => if 0 < c.ruleCount R then c.count R p else G.drawnUses cut γ m0 s R p)
    (hm₀ : m₀ = (G.cutIf cut).countSystemShares γ m0 N₀) :
    Tendsto (fun ω₀ : ℝ => c.mapEstimate cut γ m0 ω₀) (𝓝[>] 0) (𝓝 m₀) ∧
    ∃ hg : (G.cutIf cut).IsGatedClosedShare m₀,
    (((G.cutIf cut).maskSub
        ((G.cutIf cut).supportOf m₀ hg.share.isKeptSet_supportMask)).Productive ∧
      ((G.cutIf cut).maskSub
          ((G.cutIf cut).supportOf m₀ hg.share.isKeptSet_supportMask)).IsNonnegFixedPoint
        ((G.cutIf cut).maskCharge γ
          ((G.cutIf cut).supportOf m₀ hg.share.isKeptSet_supportMask))
        ((G.cutIf cut).maskSubShares
          ((G.cutIf cut).supportOf m₀ hg.share.isKeptSet_supportMask)
          ((G.cutIf cut).faceShares m₀ hg.share.isKeptSet_supportMask))
        ((G.cutIf cut).repricedChargedLfp γ m₀) ∧
      G.IsProperLaw ((G.cutIf cut).repricedOutput γ m₀) ∧
      (∀ R (p : G.Production R), 0 < m₀ R p → 0 < (G.cutIf cut).repricedOutput γ m₀ R p) ∧
      G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m₀)) ∧
    (∀ R, c.IsVisited R → ∀ p : G.Production R,
      (G.cutIf cut).repricedOutput γ m₀ R p = c.count R p / c.ruleCount R) ∧
    (∀ R, ¬ c.IsVisited R → ∀ p : G.Production R,
      (G.cutIf cut).repricedOutput γ m₀ R p = G.drawnChart cut γ m0 R p) ∧
    ∀ R, c.IsVisited R → ∀ p : G.Production R, c.count R p = 0 → m₀ R p = 0 := by
  have : Nonempty V := ⟨s⟩
  set H := G.cutIf cut
  set U := G.drawnUses cut γ m0 s with hUdef
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hm0H : H.IsShareVector m0 := hm0
  have hU : ∀ R (p : G.Production R), 0 < U R p := drawnUses_pos hadm cut hm0
  have hUmass : ∀ R, H.ruleMass U R = G.drawnTreeLawVisitation cut γ m0 s R := fun R => by
    have hsum := (drawnChart_safe hadm cut hm0).1.2 R
    change ∑ p, U R p = _
    simp only [hUdef, drawnUses_apply, ← Finset.mul_sum, hsum, mul_one]
  have hcnt0 : ∀ R, ¬ 0 < c.ruleCount R → ∀ p : G.Production R, c.count R p = 0 := by
    intro R hR p
    have h0 : c.ruleCount R = 0 := le_antisymm (not_lt.mp hR) (c.ruleCount_nonneg R)
    rw [ruleCount_apply] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => c.count_nonneg R q).mp h0 p
      (Finset.mem_univ p)
  subst hN₀ hm₀
  set N₀ : G.ProdFun := fun R p => if 0 < c.ruleCount R then c.count R p else U R p with hN₀
  have hN : ∀ R (p : H.Production R), 0 ≤ N₀ R p := fun R p => by
    simp only [hN₀]
    split_ifs
    · exact c.count_nonneg R p
    · exact (hU R p).le
  have hmassN : ∀ R, H.ruleMass N₀ R =
      if 0 < c.ruleCount R then c.ruleCount R else G.drawnTreeLawVisitation cut γ m0 s R := fun R
          => by
    change ∑ p, (if 0 < c.ruleCount R then c.count R p else U R p) = _
    split_ifs with hR
    · exact (ruleCount_apply c R).symm
    · exact hUmass R
  have hmass : ∀ R, 0 < H.ruleMass N₀ R := fun R => by
    rw [hmassN]
    split_ifs with hR
    · exact hR
    · exact drawnTreeLawVisitation_pos hadm cut hm0 R
  have hclosed : ∀ R (p : H.Production R) S, 0 < N₀ R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N₀ S :=
    fun _ _ S _ _ => hmass S
  have hρ : spectralRadius ℂ ((H.countMatrix N₀).map Complex.ofReal) < 1 :=
    H.spectralRadius_countMatrix_splice_lt_one (N₁ := c.count) (N₂ := U)
      c.count_nonneg (fun R p => (hU R p).le) (c.summable_countMatrix_pow cut)
      (summable_countMatrix_pow_of_anchored (conservesFlow_drawnUses hadm cut hm0)
        (isAnchored_drawnUses hadm cut hm0) cut)
      (c.cutIf_count_closed cut)
  have hsum := Matrix.summable_pow_apply_of_spectralRadius_lt_one hρ
  have hsol : H.IsCountSystemSolution γ N₀ (H.countSystemSolution γ N₀) :=
    H.isCountSystemSolution_countSystemSolution hsum
  have hx : 0 ≤ H.countSystemSolution γ N₀ :=
    H.countSystemSolution_nonneg hN fun R p => (hadm.charge_pos R p).le
  set m₀ := H.countSystemShares γ m0 N₀
  have hmeq : m₀ = H.shareAtCounts γ m0 (H.countSystemSolution γ N₀) N₀ := rfl
  have hmc : G.IsClosedShare m₀ := H.shareAtCounts_isClosedShare hγ hm0.isClosedShare hx hN
  have hpos : ∀ R (p : G.Production R), 0 < m₀ R p ↔ 0 < N₀ R p := fun R p =>
    (H.shareAtCounts_pos_iff hγ hm0H hx hN R p).trans ⟨fun h => h (hmass R), fun h _ => h⟩
  have hsupp : ∀ R, c.dataSupport R ⊆ G.supportMask m₀ R := by
    intro R p hp
    refine (G.mem_supportMask _ p).2 ((hpos R p).2 ?_)
    rw [mem_dataSupport_iff] at hp
    change 0 < if 0 < c.ruleCount R then c.count R p else U R p
    split_ifs with hR
    · exact hp hR
    · exact hU R p
  obtain ⟨hgate, hprice⟩ := (countTest G s γ hadm cut c).2.2 m₀ hmc hsupp
  have hface : (H.maskSub
      (H.shareAtCounts_isClosedShare hγ hm0H.isClosedShare hx hN).support).Productive :=
    (countTest G s γ hadm cut c).2.1 _ hsupp
  have hout : ∀ R (p : G.Production R), H.repricedOutput γ m₀ R p = N₀ R p / H.ruleMass N₀ R :=
    fun R p => H.chart_shareAtCounts_eq hγ hm0H hN hclosed hx hsol hface R (hmass R) p
  refine ⟨?_, hgate, hprice, fun R hR p => ?_, fun R hR p => ?_, fun R hR p hp => ?_⟩
  · set n₀ : (Σ R : V, H.Production R) → ℝ := fun a => N₀ a.1 a.2 with hn₀
    have hcont := continuousWithinAt_countSystemShares (H := H) γ m0 (N0 := n₀)
      (fun a => hN a.1 a.2) hmass hρ
      (fun R => (H.sum_mul_prodChargeFun_pos hγ hx hN (hmass R)).ne')
    set g : ℝ → (Σ R : V, H.Production R) → ℝ := fun ω a =>
      if 0 < c.ruleCount a.1 then c.count a.1 a.2 + ω * U a.1 a.2 else U a.1 a.2 with hg
    have hgc : Continuous g := continuous_pi fun a => by
      simp only [hg]
      split_ifs <;> fun_prop
    have hg0 : g 0 = n₀ := by
      funext a
      simp only [hg, hn₀, hN₀, zero_mul, add_zero]
    have hgt : Tendsto g (𝓝[>] 0) (𝓝[{N | 0 ≤ N}] n₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hg0]
        exact hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ω hω a
        have hω' : 0 < ω := hω
        simp only [hg]
        split_ifs
        · exact add_nonneg (c.count_nonneg _ _) (mul_nonneg hω'.le (hU _ _).le)
        · exact (hU _ _).le
    refine (hcont.tendsto.comp hgt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    have hω' : 0 < ω := hω
    have haug : c.augmentedCount cut γ m0 ω =
        fun R p => (if 0 < c.ruleCount R then 1 else ω) * g ω ⟨R, p⟩ := by
      funext R p
      simp only [augmentedCount_apply, priorCounts_apply, hg]
      split_ifs with hR
      · rw [one_mul, hUdef]
      · rw [hcnt0 R hR p, zero_add, hUdef]
    have hfac : ∀ R, 0 < (if 0 < c.ruleCount R then (1 : ℝ) else ω) := fun R => by
      split_ifs
      · exact one_pos
      · exact hω'
    exact ((congrArg (H.countSystemShares γ m0) haug).trans
      (H.countSystemShares_rule_mul γ m0 (fun R p => g ω ⟨R, p⟩) hfac)).symm.trans
      (c.mapEstimate_eq cut γ m0 ω).symm
  · have hR' : 0 < c.ruleCount R := hR
    rw [hout, hmassN, if_pos hR']
    change (if 0 < c.ruleCount R then c.count R p else U R p) / _ = _
    rw [if_pos hR']
  · have hR' : ¬ 0 < c.ruleCount R := hR
    have hv := drawnTreeLawVisitation_pos hadm cut hm0 R
    rw [hout, hmassN, if_neg hR']
    change (if 0 < c.ruleCount R then c.count R p else U R p) / _ = _
    rw [if_neg hR', hUdef, drawnUses_apply]
    field_simp
  · have hR' : 0 < c.ruleCount R := hR
    have h0 : N₀ R p = 0 := by
      change (if 0 < c.ruleCount R then c.count R p else U R p) = 0
      rw [if_pos hR', hp]
    rw [hmeq, H.shareAtCounts_of_pos γ m0 _ _ (hmass R) p]
    simp only [rowShareAt, h0, mul_zero, zero_mul, zero_div]

end Corpus

end ZeroLimit

end Skeleton

end PricedGrammars

end MapZeroLimit
