/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.PosteriorForest
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountingBridgeForget
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.EscortAdmission
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.ForestTempering

/-!
# Tempered counts: the counting bridge at the escort of the posterior

Let `G` be admissible with start `s` at a charge `γ`, `P` its pricing at a share vector `m`, and
`𝒜` a tree automaton whose accepted set from `s` is a nonempty set `O` of derivations. For an
order `θ` above the abscissa of convergence of the posterior rows on the constrained grammar (or any
`θ ≥ 0` when that grammar has finitely many derivations), the escort of order `θ` of the posterior
is a proper, strictly positive, subcritical law of the preconditioned constrained grammar
`G_𝒜 = 𝒜.constrainedGrammar s hs` (formed under the proof `hs` that the constraint is not refused,
which a nonempty accepted set gives), the pricing there at exactly one share vector at each positive
charge. Read on the derivations from `s` through forgetting, it is the
tempered law giving each `τ ∈ O` the mass `P(τ)^θ / Σ_{σ ∈ O} P(σ)^θ`. This module computes its
expected production counts by one linear solve on `G_𝒜` (the tempered counts) and assembles them
over observation data into a count vector that conserves flow and is anchored.

## Main definitions

* `Skeleton.TreeAutomaton.escortCopyUses` — the sum of the expected uses (`drawnUses false`)
  of the copies of a production of `G` in `G_𝒜` at the share vector read off the escort rows of
  order `θ` of the conditional rows of `P`.
* `Skeleton.escortCountTable` — the weighted sum of the `escortCopyUses` of the automata of
  observation data.
* `Skeleton.TreeAutomaton.not_isConstrainRefused_of_observationData` — the constraint of every
automaton of
  observation data is not refused, the proof each `G_𝒜` is formed under.

## Main results

* `Skeleton.TreeAutomaton.escort_counts_theory` — admissible `G`, share vector `m`,
  `[Nonempty Q]`, accepted set a nonempty `O`, `θ` above the posterior's abscissa of convergence or
  the constrained grammar finite and `θ ≥ 0`: the powered mass `Σ_{O} P^θ` is positive and finite,
  and some probability law of finite mean size has singleton masses `P(τ)^θ / Σ_{O} P^θ` on `O` and
  `0` off `O`, with expected counts `escortCopyUses` at every positive charge of `G_𝒜`.
* `Skeleton.TreeAutomaton.temperedCounts_theory` — the same per observation of observation
  data whose observations are accepted sets of automata, with the chart clause (exactly one share
  vector of `G_𝒜` priced to the escort rows at each positive charge), flow conservation of each
  observation's counts with root mass one at `s`, and flow conservation and anchoring of the
  weighted table `escortCountTable`.

## Modeling decisions

* The escort rows are `escortRows` of the conditional rows `conditionalRows s hs P`, computed on
  `G_𝒜` itself; the share vector is the chart's read-off of them at the given charge, so every
  count is a pricing output of `G_𝒜`.
* The powered mass is the sum over all derivations from `s` of the indicator of `O` applied to
  `ENNReal.ofReal P(τ) ^ θ`, in `[0, ∞]`; the tempered law is an existential measure determined
  by its singleton masses (`ENNReal` division).
* The copies of a production are marked by its indicator (at any decision procedure for equality
  of the pairs `⟨R', p'⟩`, an implicit argument) carried by `constrainedProdFun` with start value
  `0`, as in `Skeleton.TreeAutomaton.copyExpectedUses`.
* The premise on the order is per observation: some constrained grammars may be finite while others
  are not; `θ = 0` is admitted on a finite one.

## Scope

The two theorems on the tempered law need the accepted set to be nonempty and `θ` above the
posterior's abscissa of convergence, or a finite constrained grammar and `θ ≥ 0`; on an infinite
constrained grammar nothing is claimed at or below the abscissa of convergence. The counts are
expected production counts only (no higher moments). The weighted table is in general not strictly
positive (a production no derivation of any observation uses has count `0`); only flow conservation
and anchoring are stated for it.

## Tags

tempering, escort, posterior, counting bridge, expected counts, anchored flow
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

/-- **The expected uses of the copies of a production at the escort of the posterior** on the
preconditioned constrained grammar `G_𝒜` (`𝒜.constrainedGrammar s hs`, at the proof `hs` that the
constraint is not refused): the sum, over the productions of `G_𝒜`, of the indicator of the
production `p` of `R` carried onto `G_𝒜` (`1` at the copies of `p`, `0` elsewhere and at the fresh
start productions) times their expected uses (`drawnUses false`) at the share vector read, at the
charge `γ'`, off the escort rows of order `θ` of the conditional rows of the rows `P` given
acceptance. -/
noncomputable def escortCopyUses {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    [DecidableEq (Σ S : V, G.Production S)] {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (P : G.ProdFun) (θ : ℝ) (γ' : (𝒜.constrainedGrammar s hs).ProdFun) (R : V)
    (p : G.Production R) : ℝ :=
  ∑ y, ∑ e : (𝒜.constrainedGrammar s hs).Production y,
    𝒜.constrainedProdFun s hs
        (fun R' p' => if (⟨R', p'⟩ : Σ S : V, G.Production S) = ⟨R, p⟩ then 1 else 0)
        (fun _ => 0) y e *
      (𝒜.constrainedGrammar s hs).drawnUses false γ'
        ((𝒜.constrainedGrammar s hs).chartInv γ'
          ((𝒜.constrainedGrammar s hs).escortRows (𝒜.conditionalRows s hs P) θ))
        (𝒜.constrainedStart s hs) y e

/-- **The tempered law of one observation and its counting bridge.** Let `G` be admissible with
start `s` at `γ`, `P` its pricing at the share vector `m`, and `𝒜` an automaton whose accepted
set is a nonempty `O`; let `θ` be above the abscissa of convergence of the posterior rows on the
constrained grammar `G_𝒜`, or `G_𝒜` have finitely many derivations and `θ ≥ 0`. Then the
powered mass `W = Σ_{τ ∈ O} P(τ)^θ` is positive and finite, and there is a probability law on the
derivations from `s`, of finite mean size, giving each `τ ∈ O` the mass `P(τ)^θ / W` and every other
derivation `0`, whose expected count of every production is `escortCopyUses` at every positive
charge of `G_𝒜`. -/
theorem escort_counts_theory {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {decP : DecidableEq (Σ S : V, G.Production S)} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (𝒜 : G.TreeAutomaton Q) {O : Set (G.Derivation s)}
    (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) (θ : ℝ)
    (hθ : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).discoveryExponent
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) < θ ∨
        (Finite ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) ∧ 0 ≤ θ)) :
    (0 < ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ∧
      ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ≠ ⊤) ∧
    ∃ ν : Measure (G.Derivation s), IsProbabilityMeasure ν ∧ G.HasFiniteMeanSize ν ∧
      (∀ τ, ν {τ} = O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ /
          ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ) τ) ∧
      ∀ γ' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).ProdFun,
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
            hne)).IsPositiveCharge γ' →
        ∀ (R : V) (p : G.Production R),
          G.expectedCountsUnder ν R p =
            𝒜.escortCopyUses s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                m) θ γ' R p := by
  set hs := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne with hhs
  obtain ⟨hpre', hprod'⟩ := ((𝒜.constrained_admissible s).2 hs).1
  obtain ⟨hP, hZ, hmass⟩ := prob_conditionalRows_eq_div 𝒜 s γ m hadm hm hO hne
  have hPpos : G.IsPositiveLaw (G.chart γ m) := (drawnChart_safe hadm false hm).2.1
  have hprobpos : ∀ σ : G.Derivation s, 0 < σ.prob (G.chart γ m) := fun σ =>
    Derivation.prob_pos_of_useCount fun T p _ => hPpos T p
  have hθ0 : 0 ≤ θ := by
    rcases hθ with h | h
    · refine le_trans ?_ h.le
      rw [discoveryExponent_eq]
      exact Real.sInf_nonneg fun x hx => hx.1
    · exact h.2
  obtain ⟨-, h2, -⟩ := constrainedGrammar_escort_theory s γ m hadm hm 𝒜
    (decO := fun σ => Classical.propDecidable (σ ∈ O)) hO hne
  obtain ⟨hform, hchart⟩ := h2 θ hθ
  -- the powered mass through the posterior rows
  have hK : ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ =
      (𝒜.constrainedGrammar s hs).poweredSum (𝒜.conditionalRows s hs (G.chart γ m)) θ
          (𝒜.constrainedStart s hs) *
        ENNReal.ofReal (G.derivationMeasure (G.chart γ m) hP s O).toReal ^ θ := by
    rw [poweredSum_eq, ← ENNReal.tsum_mul_right]
    refine (tsum_eq_tsum_indicator_of_constrainedForget 𝒜 hO hne _ _
      fun t τ h => ?_).symm
    rw [(hmass t τ h).2, ← ENNReal.mul_rpow_of_nonneg _ _ hθ0, ← ENNReal.ofReal_mul
      (div_nonneg (hprobpos τ).le hZ.le), div_mul_cancel₀ _ hZ.ne']
  have hfinK : (𝒜.constrainedGrammar s hs).poweredSum (𝒜.conditionalRows s hs (G.chart γ m)) θ
      (𝒜.constrainedStart s hs) ≠ ⊤ :=
    (poweredSum_ne_top_and_lawShares_escortRows_of_lt_or_finite hpre'
      (isDrawnRows_conditionalRows 𝒜 s γ m hadm hm hs) hθ).1
  have hWfin : ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ≠ ⊤ := by
    rw [hK]
    exact ENNReal.mul_ne_top hfinK (ENNReal.rpow_ne_top_of_nonneg hθ0 ENNReal.ofReal_ne_top)
  have hWpos : 0 < ∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ := by
    obtain ⟨τ, hτ⟩ := hne
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [Set.indicator_of_mem hτ]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (hprobpos τ)) ENNReal.ofReal_ne_top
  refine ⟨⟨hWpos, hWfin⟩, ?_⟩
  -- the real form of the powered mass
  have hWr : (∑' σ : G.Derivation s, @ite _ (σ ∈ O) (Classical.propDecidable _)
      (σ.prob (G.chart γ m) ^ θ) 0) =
      (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ).toReal := by
    rw [ENNReal.tsum_toReal_eq fun σ => ?_]
    · refine tsum_congr fun σ => ?_
      by_cases hσ : σ ∈ O
      · rw [Set.indicator_of_mem hσ, if_pos hσ, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal (hprobpos σ).le]
      · rw [Set.indicator_of_notMem hσ, if_neg hσ, ENNReal.toReal_zero]
    · by_cases hσ : σ ∈ O
      · rw [Set.indicator_of_mem hσ]
        exact ENNReal.rpow_ne_top_of_nonneg hθ0 ENNReal.ofReal_ne_top
      · rw [Set.indicator_of_notMem hσ]
        exact ENNReal.zero_ne_top
  have hWtr : 0 < (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ)
      τ).toReal := ENNReal.toReal_pos hWpos.ne' hWfin
  -- the escort rows on the forest are a safe law
  have hγ1 : (𝒜.constrainedGrammar s hs).IsPositiveCharge
      (𝒜.constrainedGrammar s hs).unitCharge := fun _ _ => one_pos
  obtain ⟨hXs, hXc, -⟩ := hchart _ hγ1
  obtain ⟨hXp, hXpos, hXsub⟩ := ChargedChartBijection.chart_mem hprod' hγ1 hXs
  rw [hXc] at hXp hXpos hXsub
  obtain ⟨F, hFinj, hF, hsurj⟩ := exists_forget_constrainedForest 𝒜 s hO hne
  have hXprob : ∀ t, t.prob ((𝒜.constrainedGrammar s hs).escortRows
      (𝒜.conditionalRows s hs (G.chart γ m)) θ) =
        (F t).prob (G.chart γ m) ^ θ /
          (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ).toReal := by
    intro t
    rw [← hWr]
    exact hform _ _ (hF t).1
  set μ := (𝒜.constrainedGrammar s hs).derivationMeasure
    ((𝒜.constrainedGrammar s hs).escortRows (𝒜.conditionalRows s hs (G.chart γ m)) θ) hXp
    (𝒜.constrainedStart s hs) with hμ
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_derivationMeasure hXp hXsub _
  have hFm : Measurable F := Measurable.of_discrete
  have hpre : ∀ t, F ⁻¹' {F t} = {t} := fun t => Set.ext fun x => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hFinj.eq_iff]
  have hνF : ∀ t, Measure.map F μ {F t} = μ {t} := fun t => by
    rw [Measure.map_apply hFm MeasurableSet.of_discrete, hpre]
  have hνoff : ∀ τ, τ ∉ Set.range F → Measure.map F μ {τ} = 0 := fun τ hτ => by
    rw [Measure.map_apply hFm MeasurableSet.of_discrete]
    have : F ⁻¹' {τ} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hτ ⟨x, hx⟩
    rw [this, measure_empty]
  refine ⟨Measure.map F μ, Measure.isProbabilityMeasure_map hFm.aemeasurable, ?_, fun τ => ?_,
    fun γ' hγ' R p => ?_⟩
  · -- finite mean size
    unfold HasFiniteMeanSize
    rw [lintegral_map Measurable.of_discrete hFm]
    refine ne_top_of_le_ne_top (hasFiniteMeanSize_derivationMeasure hXp hXsub)
      (lintegral_mono fun t => ?_)
    have h1 := 𝒜.nodeCount_constrainedForget s hs (hF t).1
    exact Nat.cast_le.2 (show DerivationLaw.nodeCount (F t) ≤ DerivationLaw.nodeCount t by omega)
  · -- the singleton masses
    by_cases hτ : τ ∈ O
    · obtain ⟨t, rfl⟩ := hsurj τ hτ
      have hμt : μ {t} = ENNReal.ofReal ((F t).prob (G.chart γ m) ^ θ /
          (∑' τ, O.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ).toReal) := by
        rw [hμ, RootConditioning.derivationMeasure_singleton _ hXp hXsub]
        exact congrArg ENNReal.ofReal (hXprob t)
      rw [hνF, hμt, Set.indicator_of_mem hτ, ENNReal.ofReal_div_of_pos hWtr,
        ENNReal.ofReal_toReal hWfin,
        ← ENNReal.ofReal_rpow_of_pos (hprobpos _)]
    · rw [Set.indicator_of_notMem hτ]
      exact hνoff τ fun ⟨t, ht⟩ => hτ (ht ▸ (hF t).2)
  · -- the counting bridge at the escort rows
    unfold escortCopyUses
    refine expectedCountsUnder_eq_sum_drawnUses_of_injective hpre' hprod' hγ'
      hXp hXpos hXsub _ F hFinj (fun t => ?_) (fun τ hτ => hνoff τ hτ) p _ (fun y e => ?_)
      (fun t => ?_)
    · rw [hνF]
    · rw [constrainedProdFun_apply]
      rcases y with ⟨_ | x, hx⟩
      · exact le_rfl
      · change 0 ≤ ite _ _ _
        split_ifs <;> norm_num
    · obtain ⟨q, -, hq⟩ := 𝒜.derivCharge_constrainedForget s hs
        (fun R' p' => if (⟨R', p'⟩ : Σ S : V, G.Production S) = ⟨R, p⟩ then (1 : ℝ) else 0)
        (fun _ => 0) (hF t).1
      rw [derivProductionCount_eq_ofReal_derivCharge]
      exact congrArg ENNReal.ofReal (hq.trans (zero_add _)).symm

/-- The constraint of every automaton of observation data is not refused: each observation is
the accepted set of its automaton and is nonempty. -/
theorem not_isConstrainRefused_of_observationData {V : Type} [Fintype V] [DecidableEq V] {G :
  Skeleton V}
    {s : V} (d : G.ObservationData s) {Q : Fin d.size → Type} [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)] (𝒜 : ∀ i, G.TreeAutomaton (Q i))
    (hO : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier) (i : Fin d.size) :
    ¬ (𝒜 i).IsConstrainRefused s :=
  (𝒜 i).not_isConstrainRefused_of_setOf_eq s (hO i) (d.obs i).nonempty

end TreeAutomaton

/-- **The tempered count table** of observation data: the sum over the observations, each with its
weight in the data, of the escort copy uses of their automata at the rows `P`, the order `θ` and the
charges `γ'_i`. -/
noncomputable def escortCountTable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    [DecidableEq (Σ S : V, G.Production S)] {s : V} (d : G.ObservationData s)
    {Q : Fin d.size → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)]
    (𝒜 : ∀ i, G.TreeAutomaton (Q i)) (hs : ∀ i, ¬ (𝒜 i).IsConstrainRefused s)
    (P : G.ProdFun) (θ : ℝ)
    (γ' : ∀ i, ((𝒜 i).constrainedGrammar s (hs i)).ProdFun) :
    G.ProdFun :=
  fun R p => ∑ i, d.weight i * (𝒜 i).escortCopyUses s (hs i) P θ (γ' i) R p


namespace TreeAutomaton

/-- **The tempered counts of observation data.** Let `G` be admissible with start `s` at `γ`, `P`
its pricing at the share vector `m`, and observation data `(O_i, ω_i)` each of whose observations
is the accepted set of an automaton `𝒜_i`; let `θ` be, for each observation, above the abscissa of
convergence of the posterior rows on its constrained grammar `G_{𝒜_i}`, or `G_{𝒜_i}` have finitely
many derivations and `θ ≥ 0`. Then: every powered mass `Σ_{τ ∈ O_i} P(τ)^θ` is positive and finite;
the escort rows of order `θ` of each posterior on `G_{𝒜_i}` are the pricing at exactly one share
vector at each positive charge `γ'_i`; there is a law on the derivations from `s` giving each
`τ ∈ O_i` the mass `P(τ)^θ / Σ_{O_i} P^θ` and every other derivation `0`, whose expected counts are
the escort copy uses `N_i`; each `N_i` conserves flow with root mass one at `s`; and the
`ω`-weighted sum `Σ_i ω_i N_i` conserves flow with root mass one at `s` and is anchored there. -/
theorem temperedCounts_theory {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    {decP : DecidableEq (Σ S : V, G.Production S)} (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (d : G.ObservationData s)
    {Q : Fin d.size → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)]
    (𝒜 : ∀ i, G.TreeAutomaton (Q i))
    (hO : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier) (θ : ℝ)
    (hθ : ∀ i, (((𝒜 i).constrainedGrammar s
            (not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
          ((𝒜 i).conditionalRows s (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart γ
            m))
          ((𝒜 i).constrainedStart s (not_isConstrainRefused_of_observationData d 𝒜 hO i)) < θ ∨
        (Finite (((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
          i)).Derivation
          ((𝒜 i).constrainedStart s (not_isConstrainRefused_of_observationData d 𝒜 hO i))) ∧ 0 ≤
            θ)))
    (γ' : ∀ i, ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
      i)).ProdFun)
    (hγ' : ∀ i, ((𝒜 i).constrainedGrammar s
          (not_isConstrainRefused_of_observationData d 𝒜 hO i)).IsPositiveCharge (γ' i)) :
    (∀ i, 0 < ∑' τ, (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ∧
      ∑' τ, (d.obs i).carrier.indicator
          (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ ≠ ⊤) ∧
    (∀ i, ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
      i)).IsShareVector
        (((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO i)).chartInv
          (γ' i)
          (((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
            i)).escortRows
            ((𝒜 i).conditionalRows s (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart γ
              m))
            θ)) ∧
      ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO i)).chart (γ' i)
          (((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
            i)).chartInv (γ' i)
            (((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
              i)).escortRows
              ((𝒜 i).conditionalRows s (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart
                γ m))
              θ)) =
        ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO i)).escortRows
          ((𝒜 i).conditionalRows s (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart γ
            m)) θ ∧
      ∀ m' : ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
        i)).ProdFun,
        ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
          i)).IsShareVector m' →
        ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO i)).chart (γ'
          i) m' =
          ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
            i)).escortRows
            ((𝒜 i).conditionalRows s (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart γ
              m))
            θ →
        m' = ((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
          i)).chartInv
          (γ' i)
          (((𝒜 i).constrainedGrammar s (not_isConstrainRefused_of_observationData d 𝒜 hO
            i)).escortRows
            ((𝒜 i).conditionalRows s (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart γ
              m))
            θ)) ∧
    (∀ i, ∃ ν : Measure (G.Derivation s), IsProbabilityMeasure ν ∧
      (∀ τ : G.Derivation s, ν {τ} =
        (d.obs i).carrier.indicator (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ /
          ∑' τ, (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob (G.chart γ m)) ^ θ) τ) τ) ∧
      ∀ (R : V) (p : G.Production R),
        G.expectedCountsUnder ν R p = (𝒜 i).escortCopyUses s
          (not_isConstrainRefused_of_observationData d 𝒜 hO i) (G.chart γ m) θ (γ' i) R p) ∧
    (∀ i, G.ConservesFlow ((𝒜 i).escortCopyUses s (not_isConstrainRefused_of_observationData d 𝒜 hO
      i)
      (G.chart γ m) θ (γ' i)) (Pi.single s 1)) ∧
    G.ConservesFlow (escortCountTable d 𝒜 (not_isConstrainRefused_of_observationData d 𝒜 hO)
      (G.chart γ m)
      θ γ') (Pi.single s 1) ∧
    G.IsAnchored (escortCountTable d 𝒜 (not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ
      m) θ
      γ') (Pi.single s 1) := by
  have hper := fun i => escort_counts_theory (decP := decP) s γ m hadm hm (𝒜 i) (hO i)
    (d.obs i).nonempty θ (hθ i)
  choose ν hνprob hνfin hνs hνc using fun i => (hper i).2
  have hN : ∀ i, (𝒜 i).escortCopyUses s (not_isConstrainRefused_of_observationData d 𝒜 hO i)
    (G.chart γ m) θ
      (γ' i) = G.expectedCountsUnder (ν i) :=
    fun i => funext fun R => funext fun p => (hνc i (γ' i) (hγ' i) R p).symm
  -- the mixture of the tempered laws
  set μ : Measure (G.Derivation s) := ∑ i, ENNReal.ofReal (d.weight i) • ν i with hμ
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (d.weight_pos i).le, d.weight_sum,
      ENNReal.ofReal_one]
  have hμfin : G.HasFiniteMeanSize μ := by
    unfold HasFiniteMeanSize
    rw [hμ, lintegral_finsetSum_measure]
    refine ENNReal.sum_ne_top.2 fun i _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hνfin i)
  have htable : escortCountTable d 𝒜 (not_isConstrainRefused_of_observationData d 𝒜 hO) (G.chart γ
    m) θ γ' =
      G.expectedCountsUnder μ := by
    funext R p
    unfold escortCountTable
    rw [hμ, expectedCountsUnder_sum_smul _ _ (fun i _ => (d.weight_pos i).le) _
      (fun i _ => hνfin i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hN i]
  refine ⟨fun i => (hper i).1, fun i => ?_, fun i => ⟨ν i, hνprob i, hνs i, hνc i (γ' i) (hγ' i)⟩,
    fun i => ?_, ?_, ?_⟩
  · exact ((constrainedGrammar_escort_theory s γ m hadm hm (𝒜 i)
      (decO := fun σ => Classical.propDecidable (σ ∈ (d.obs i).carrier)) (hO i)
      (d.obs i).nonempty).2.1 θ (hθ i)).2 (γ' i) (hγ' i)
  · rw [hN i]
    exact conservesFlow_expectedCountsUnder (ν i) (hνfin i)
  · rw [htable]
    exact conservesFlow_expectedCountsUnder μ hμfin
  · rw [htable]
    exact isAnchored_expectedCountsUnder μ hμfin

end TreeAutomaton

end Skeleton

end PricedGrammars
