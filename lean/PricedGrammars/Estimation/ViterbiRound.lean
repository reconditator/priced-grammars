/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareAtCountsClosed
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.DerivationLaw.Enumeration.ProbabilityOrderRank
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CountTest
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The Viterbi round: the plug-in at the best parses never lowers the best-parse fit

Let `G` be admissible with start `s` at a charge `γ`, `P` its pricing at a share vector `m`, base
shares `m⁰` a share vector, and observation data `(O_i, ω_i)` with a best parse `τ_i ∈ O_i` under
`P` (`P(σ) ≤ P(τ_i)` on `O_i`). The Viterbi round reads the plug-in share vector `m⁺` off the
corpus of the best parses with the weights `ω_i`. This module proves that `m⁺` is a gated closed
share vector priced by its support mask, that every best parse keeps positive mass under it, that
every `O_i` has a best parse under it, and that the best-parse fit `Σ_i ω_i ln max_{O_i} P` does
not fall across the round.

## Main results

* `Skeleton.ObservationData.viterbiRound_theory` — admissible `G`, share vectors `m` and `m⁰`,
  observation data with derivations `τ_i ∈ O_i` (in the Viterbi round, the best parses under
  `P = G.chart γ m`): with `m⁺` the plug-in of the corpus `(τ_i, ω_i)`, `m⁺` is a gated closed share
  vector; its support mask is productive, the from-zero solve of its mask is a fixed point and its
  re-priced output is proper, strictly positive on the support and subcritical; `0 < P_{m⁺}(τ_i)`;
  every `O_i` has a member maximising `P_{m⁺}` on `O_i`; and for any such maximisers `τ'_i`,
  `Σ_i ω_i ln P_m(τ_i) ≤ Σ_i ω_i ln P_{m⁺}(τ'_i)`.
* `Skeleton.ObservationData.viterbiRound_of_isGatedClosedShare` — the round from a gated closed
  share vector `m`, zeros allowed, at an admissible `G`, a share vector `m⁰` and derivations
  `τ_i ∈ O_i` of positive probability under the pricing of `m`: `m⁺` is a gated closed share vector,
  `0 < P_{m⁺}(τ_i)`, every `O_i` has a member maximising `P_{m⁺}` on `O_i`, and the same inequality
  between the fits holds.

## Modeling decisions

* The plug-in is `Skeleton.Corpus.plugInEstimate` on the full skeleton (no cut), at the
  corpus `⟨d.size, τ, d.weight, d.weight_pos⟩` of the best parses.
* The best-parse fit is stated through maximisers: `max_{O_i} P` is `P` at a best parse, so the
  inequality is between `Σ_i ω_i ln P_m(τ_i)` and `Σ_i ω_i ln P_{m⁺}(τ'_i)`, logarithms in `ℝ`
  of positive masses.
* The observations are arbitrary nonempty sets of derivations; the chosen derivations `τ_i ∈ O_i`
  are hypotheses, not built here, and need not be best parses: the fit inequality holds at any
  choice of positive probability under `m` (at a share vector `m`, any choice), and the best-parse
  fit is its reading when every `τ_i` is a best parse under `m`.

## Scope

The round is stated on the full skeleton only, at an admissible grammar with `m⁰` a share vector and
`m` a share vector or a gated closed one. The chosen derivations are given, not built (best parses
exist for automaton observations by `Skeleton.TreeAutomaton.constrainedForest_bestParse`). The fit
inequality is one round; iterating the round and convergence are not treated here.

## Tags

Viterbi, hard EM, best parse, plug-in estimate, likelihood
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace ObservationData

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The Viterbi round.** At an admissible grammar priced at a share vector `m`, for observation
data and any chosen derivations `τ_i ∈ O_i` (the best parses under `m` in the Viterbi round, but any
choice serves), let `m⁺` be the plug-in share vector over a base share vector `m⁰` at the corpus of
the `τ_i` with the weights of the data. Then `m⁺` is gated closed and priced by its support mask
(its rows are proper, strictly positive on the support and subcritical), gives every `τ_i` positive
mass and admits a best parse of every observation, and the weighted sum of the log-probabilities
under `m⁺` of any best parses under `m⁺` is at least that under `m` of the `τ_i`: when these are
best parses under `m`, the best-parse fit does not fall. -/
theorem viterbiRound_theory (G : Skeleton V) (s : V) (γ m m0 : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) (τ : Fin d.size → G.Derivation s)
    (hτ : ∀ i, τ i ∈ (d.obs i).carrier) :
    G.IsGatedClosedShare
        ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0) ∧
    ((G.maskSub (G.supportOf
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugIn_isClosedShare_supportMask
            false hadm.charge_pos hm0).1.2.isKeptSet_supportMask)).Productive ∧
      IsNonnegFixedPoint (G.maskSub (G.supportOf
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugIn_isClosedShare_supportMask
            false hadm.charge_pos hm0).1.2.isKeptSet_supportMask))
        (G.maskCharge γ (G.supportOf
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugIn_isClosedShare_supportMask
            false hadm.charge_pos hm0).1.2.isKeptSet_supportMask))
        (G.maskSubShares (G.supportOf
            ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)
            ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugIn_isClosedShare_supportMask
              false hadm.charge_pos hm0).1.2.isKeptSet_supportMask)
          (G.faceShares
            ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)
            ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugIn_isClosedShare_supportMask
              false hadm.charge_pos hm0).1.2.isKeptSet_supportMask))
        (G.repricedChargedLfp γ
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)) ∧
      G.IsProperLaw (G.repricedOutput γ
        ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)) ∧
      (∀ R (p : G.Production R),
        0 < (⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0 R p →
        0 < G.repricedOutput γ
          ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0) R p) ∧
      G.IsSubcriticalLaw (G.repricedOutput γ
        ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0))) ∧
    (∀ i, 0 < (τ i).prob
      (G.chart γ ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0))) ∧
    (∀ i, ∃ τ' ∈ (d.obs i).carrier, ∀ σ ∈ (d.obs i).carrier,
      σ.prob (G.chart γ ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0))
        ≤ τ'.prob
          (G.chart γ ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0))) ∧
    ∀ τ' : Fin d.size → G.Derivation s, (∀ i, τ' i ∈ (d.obs i).carrier) →
      (∀ i, ∀ σ ∈ (d.obs i).carrier,
        σ.prob (G.chart γ ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0))
          ≤ (τ' i).prob
            (G.chart γ ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0)))
        →
      ∑ i, d.weight i * Real.log ((τ i).prob (G.chart γ m)) ≤
        ∑ i, d.weight i * Real.log ((τ' i).prob
          (G.chart γ
            ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0))) := by
  set c : G.Corpus s := ⟨d.size, τ, d.weight, d.weight_pos⟩ with hc
  set mp := c.plugInEstimate γ m0 with hmp
  obtain ⟨hclosed, hsupp⟩ := c.plugIn_isClosedShare_supportMask false hadm.charge_pos hm0
  have hg : G.IsGatedClosedShare mp :=
    ((c.countTest G s γ hadm false).2.2 mp hclosed (fun R => (congrFun hsupp R).ge)).1
  have hpr := repricedOutput_pricing_of_isGatedClosedShare G hadm false (m := mp) hg
  obtain ⟨-, -, hQ, hposR, hsub⟩ := id hpr
  have hchart : G.chart γ mp = G.repricedOutput γ mp := by
    rw [← drawnChart_false]
    exact (Corpus.drawnChart_eq_repricedOutput G s γ hadm false hg).1
  -- positivity of the best parses under `m⁺`
  have hposτ : ∀ i, 0 < (τ i).prob (G.chart γ mp) := by
    intro i
    rw [hchart]
    refine Derivation.prob_pos_of_useCount fun T p hp => hposR T p ?_
    have hne : DerivationLaw.derivProductionCount G p (c.tree i) ≠ 0 := by
      rw [← VisitationNeumann.useCount_cast]
      exact_mod_cast hp.ne'
    have hmem := c.mem_dataSupport_of_derivProductionCount_ne_zero i hne
    rw [← hsupp, mem_supportMask] at hmem
    exact hmem
  refine ⟨hg, hpr, hposτ, fun i => ?_, fun τ' hτ' hbest' => ?_⟩
  · -- a best parse of `O_i` under `m⁺`: the derivations above the level of `τ_i` are finitely many
    have hfin := SizeEnumeration.finite_setOf_le_prob (hchart ▸ hQ) (hchart ▸ hsub) s (hposτ i)
    obtain ⟨τ₀, ⟨hτ₀O, hτ₀le⟩, hmax⟩ := (hfin.inter_of_right (d.obs i).carrier).exists_maximalFor
      (fun σ => σ.prob (G.chart γ mp)) _
      ⟨τ i, hτ i, le_refl ((τ i).prob (G.chart γ mp))⟩
    refine ⟨τ₀, hτ₀O, fun σ hσ => ?_⟩
    by_cases h : (τ i).prob (G.chart γ mp) ≤ σ.prob (G.chart γ mp)
    · by_contra hlt
      exact hlt (hmax ⟨hσ, h⟩ (le_of_not_ge hlt))
    · exact (le_of_not_ge h).trans hτ₀le
  · -- the fit: the plug-in maximises the weighted likelihood, then the best parses under `m⁺`
    have hpos := (drawnChart_safe hadm false hm).2.1
    rw [drawnChart_false] at hpos
    have hposm : ∀ i, 0 < (τ i).prob (G.chart γ m) := fun i => RootConditioning.prob_pos hpos _
    have hlik := c.plugIn_maximizes_likelihood G s γ hadm false m0 hm0 m
      (IsGatedClosedShare.of_pos (G.cutIf_productive false hadm.productive) hm.1 hm.2)
    simp only [drawnChart_false, cond_false] at hlik
    have hlog := Real.log_le_log (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hposm i) _)
      hlik
    rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hposm i) _).ne'),
      Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hposτ i) _).ne')] at hlog
    simp only [Real.log_rpow (hposm _), Real.log_rpow (hposτ _)] at hlog
    refine hlog.trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hposτ i) (hbest' i (τ i) (hτ i)))
      (d.weight_pos i).le

end ObservationData

end Skeleton

end PricedGrammars

/-! ### The round from a closed share vector -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

/-- **The best-parse round from a gated closed share vector.** Let `G` be admissible with start `s`
at `γ`, `m` a gated closed share vector, `m⁰` a share vector, `(O_i, ω_i)` observation data and
`τ_i ∈ O_i` derivations of positive probability at the pricing of `m`. Let `m⁺` be the plug-in
estimate of the corpus `(τ_i, ω_i)` over `m⁰`. Then `m⁺` is a gated closed share vector, every
`τ_i` has positive probability at `m⁺`, every observation has a derivation of greatest probability
at `m⁺`, and for any such derivations `τ′_i` the weighted sum of the log-probabilities at `m⁺` of
the `τ′_i` is at least that at `m` of the `τ_i`.

Kept, though the proof does not read it: that `τ′_i` lies in its observation, in the last clause.
The `τ′_i` are best parses, and a best parse is a derivation of its observation; the inequality
needs only that each is at least as probable at `m⁺` as every derivation of the observation. -/
theorem ObservationData.viterbiRound_of_isGatedClosedShare {V : Type} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {s : V} {γ m m0 : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsGatedClosedShare m) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) (τ : Fin d.size → G.Derivation s)
    (hτ : ∀ i, τ i ∈ (d.obs i).carrier) (hpos : ∀ i, 0 < (τ i).prob (G.chart γ m)) :
    let mp := (⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0
    G.IsGatedClosedShare mp ∧
      (∀ i, 0 < (τ i).prob (G.chart γ mp)) ∧
      (∀ i, ∃ τ' ∈ (d.obs i).carrier, ∀ σ ∈ (d.obs i).carrier,
        σ.prob (G.chart γ mp) ≤ τ'.prob (G.chart γ mp)) ∧
      ∀ τ' : Fin d.size → G.Derivation s, (∀ i, τ' i ∈ (d.obs i).carrier) →
        (∀ i, ∀ σ ∈ (d.obs i).carrier, σ.prob (G.chart γ mp) ≤ (τ' i).prob (G.chart γ mp)) →
        ∑ i, d.weight i * Real.log ((τ i).prob (G.chart γ m)) ≤
          ∑ i, d.weight i * Real.log ((τ' i).prob (G.chart γ mp)) := by
  intro mp
  obtain ⟨hg, -, hposτ, hbest, -⟩ := d.viterbiRound_theory G s γ G.equalShares m0 hadm
    isShareVector_equalShares hm0 τ hτ
  refine ⟨hg, hposτ, hbest, fun τ' _ hbest' => ?_⟩
  have hlik := Corpus.plugIn_maximizes_likelihood G s γ hadm false m0 hm0
    (⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s) m hm
  simp only [drawnChart_false, cond_false] at hlik
  have hlog := Real.log_le_log (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _) hlik
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne'),
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hposτ i) _).ne')] at hlog
  simp only [Real.log_rpow (hpos _), Real.log_rpow (hposτ _)] at hlog
  refine hlog.trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (hposτ i) (hbest' i (τ i) (hτ i)))
    (d.weight_pos i).le

end Skeleton

end PricedGrammars
