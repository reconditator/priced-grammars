/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Witness.CountableChainFlowWitness
public import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness
public import PricedGrammars.Witness.CountableInexactChainReadingsWitness
public import PricedGrammars.Witness.CountableKilledWalkWitness
public import PricedGrammars.Witness.CountableMissingCentreWitness
public import PricedGrammars.Witness.CountableWalkInvariantMeasureWitness
import PricedGrammars.Countable.RowEntropy
import PricedGrammars.Witness.CountableInexactChainEstimationWitness

/-!
# Measuring on countable skeletons on the witnesses, each reading as one statement

Readings of tree-law visitation, flows, count conditions, estimation, charge-forced substitutes and
discovery on the witness grammars, each a conjunction of facts proved in the witness modules
(and, where a sentence pairs a general fact with its witness, the general theorem beside it).

## Main results

* `WalkInvariantMeasureWitness.invariantTwoPow` — on the walk at `(mw, pw) = (4/5, 1/2)`, rows
  `(3/5, 1/10, 1/5, 1/10)` and mean matrix `2/5` between neighbouring levels, `2^n` is a finite
  invariant measure and `Gr_Q(s, ·) + 2^n` solves the visitation equation from every start.
* `WalkInvariantMeasureWitness.treeLawVisitationNotUnique` — there, uniqueness, convergence of the
  iteration from every initial vector and the lower tree-law visitation bound fail, while the
  tree-law visitation is the least solution and lies below every supersolution.
* `KilledWalkWitness.anchored_flow_ne_treeLawExpectedUses` — on the killed walk the mean matrix is
  symmetric, `𝔥` is a finite invariant measure, and `(Gr_Q(s, ·) + 𝔥)·Q` conserves flow, is
  anchored, strictly positive, of infinite total and the tree-law expected uses of no law.
* `ChainFlowWitness.twoCones_halfLaw` — on the chain at `(1/2, 1/2)` the finite invariant measures
  are `{0}` while the harmonic functions are the multiples of `2^n`.
* `ChainFlowWitness.countConditionsReadings` — on the pass-or-stop chain the two terminal count
  conditions leave exactly the chain flow among flow-conserving vectors; it is anchored and no law
  on the finished derivations meets them.
* `ChainFlowWitness.refusalSoundnessReadings` — a refusal certificate with bounded multipliers
  refuses every strictly positive flow-conserving vector of finite total; on the chain the
  certificate `ζ = (1, 1)`, `π ≡ −1` exists while the chain flow meets the conditions, with
  infinite total.
* `ChainFlowWitness.nonFinishingFlow` — the chain flow conserves flow, is anchored, is the tree-law
  expected uses of the law that always passes (which never finishes), and is the only
  flow-conserving vector meeting the conditions, which no law meets.
* `InexactChainWitness.pooledEstimatorLimits` — on the inexact chain, for pairwise independent
  derivations from `R_0` drawn by the law `(1/2, 1/2)`, the pooled subtree charge tends to `2` and
  the pooled share of the stop to `1/4` almost surely.
* `CountableSkeleton.chargeTransform_eq_top_readings` — on a rule with infinitely many productions
  at bounded charges the charge transform is infinite at every positive argument when infinitely
  many productions have referenced totals bounded below (in particular infinitely many terminals);
  the descending skeleton shows the hypothesis cannot be dropped.
* `HeavyTerminalProductionsWitness.discoveryAndEntropy_lawA` — the heavy terminal productions:
  discovery exponent one at a safe law, and infinite entropy.

## Modeling decisions

* Every part is a theorem of the witness modules or of the general modules they instantiate;
  laws are given, and nothing is formed from counts.

## Scope

* Nothing new is proved here.

## Tags

witness, countable skeleton, tree-law visitation, flow, count conditions, refusal certificate,
pooled estimator, charge transform, discovery
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WalkInvariantMeasureWitness

open SurvivingOutputWitness

/-- **`2^n` is invariant on the walk** at `(mw, pw) = (4/5, 1/2)`: the rows are
`(3/5, 1/10, 1/5, 1/10)`, the mean matrix is `2/5` between neighbouring levels, `2^n` is a finite
invariant measure, and from every start `s` the vector `Gr_Q(s, ·) + 2^n` solves `v = 𝟙_s + M_Qᵀ v`.
-/
theorem invariantTwoPow :
    (∀ (n : ℤ) (p : Fin 4),
      walkLaw.rows n p = ((![3 / 5, 1 / 10, 1 / 5, 1 / 10] : Fin 4 → ℝ≥0) p : ℝ≥0∞)) ∧
    (∀ n m : ℤ, binaryWalk.meanMatrix walkLaw.rows n m =
      if m - n = 1 ∨ m - n = -1 then ((2 / 5 : ℝ≥0) : ℝ≥0∞) else 0) ∧
    twoPow ∈ binaryWalk.invariantMeasureCone walkLaw.rows ∧
    ∀ s : ℤ, binaryWalk.treeLawVisitation walkLaw.rows s + twoPow =
      Pi.single s 1 + (binaryWalk.meanMatrix walkLaw.rows).transpose •
        (binaryWalk.treeLawVisitation walkLaw.rows s + twoPow) :=
  ⟨walkLaw_rows, meanMatrix_walkLaw_apply, twoPow_mem_invariantMeasureCone,
    treeLawVisitation_add_twoPow_eq⟩

/-- **Tree-law visitation is not unique on the walk**, from every start `s`: `Gr_Q(s, ·) + 2^n` is a
second solution; the iteration `v ← 𝟙_s + M_Qᵀ v` started at `2^n` tends to `Gr_Q(s, ·) + 2^n`, not
to `Gr_Q(s, ·)`; a solution need not lie below `Gr_Q(s, ·)`; while `Gr_Q(s, ·)` is the least
solution and lies below every supersolution. -/
theorem treeLawVisitationNotUnique (s : ℤ) :
    binaryWalk.treeLawVisitation walkLaw.rows s + twoPow ≠ binaryWalk.treeLawVisitation walkLaw.rows
        s ∧
    (∀ n : ℤ, Tendsto (fun k => (((binaryWalk.meanMatrix walkLaw.rows).transpose.affineOrderHom
        (Pi.single s 1))^[k] twoPow) n) atTop
      (𝓝 (binaryWalk.treeLawVisitation walkLaw.rows s n + twoPow n))) ∧
    ¬ binaryWalk.treeLawVisitation walkLaw.rows s + twoPow ≤ binaryWalk.treeLawVisitation
        walkLaw.rows s ∧
    IsLeast {v | v = Pi.single s 1 + (binaryWalk.meanMatrix walkLaw.rows).transpose • v}
      (binaryWalk.treeLawVisitation walkLaw.rows s) ∧
    ∀ u : ℤ → ℝ≥0∞, Pi.single s 1 + (binaryWalk.meanMatrix walkLaw.rows).transpose • u ≤ u →
      binaryWalk.treeLawVisitation walkLaw.rows s ≤ u :=
  ⟨treeLawVisitation_add_twoPow_ne s, tendsto_iterate_twoPow s, not_le_treeLawVisitation s,
    isLeast_treeLawVisitation _ s, fun _ hu => treeLawVisitation_le_of_le hu⟩

end WalkInvariantMeasureWitness

namespace KilledWalkWitness

/-- **A flow of infinite total on the killed walk**: the mean matrix is symmetric, so the harmonic
function `𝔥` is a finite invariant measure; the flow `N = (v_{R_0} + 𝔥)·Q` conserves flow with root
mass `𝟙_{R_0}`, is anchored, strictly positive and of infinite total, and is the tree-law expected
uses of no law. -/
theorem anchored_flow_ne_treeLawExpectedUses :
    (killedWalk.meanMatrix walkLaw.rows).transpose = killedWalk.meanMatrix walkLaw.rows ∧
    harmonicFn ∈ killedWalk.invariantMeasureCone walkLaw.rows ∧
    killedWalk.ConservesFlow flow (Pi.single 0 1) ∧
    killedWalk.IsAnchored flow (Pi.single 0 1) ∧
    (∀ n (p : killedWalk.Production n), 0 < flow n p) ∧
    ∑' n, killedWalk.ruleMass flow n = ⊤ ∧
    ∀ Q' : killedWalk.ProperLaw, ¬ ∀ n p, killedWalk.treeLawExpectedUses Q'.rows 0 n p = flow n p :=
  ⟨transpose_meanMatrix, harmonicFn_mem_invariantMeasureCone, conservesFlow_flow,
    isAnchored_flow, flow_pos, tsum_ruleMass_flow, not_forall_treeLawExpectedUses_eq_flow⟩

end KilledWalkWitness

namespace ChainFlowWitness

open InexactChainWitness

/-- **Two cones on the chain** at `(1/2, 1/2)`: the finite invariant measures are `{0}`, while the
harmonic functions of the mean matrix are the multiples of `2^n`. -/
theorem twoCones_halfLaw :
    passStop.invariantMeasureCone halfLaw.rows = {0} ∧
    ∀ h : ℕ → ℝ≥0∞,
      (passStop.meanMatrix halfLaw.rows).IsHarmonic h ↔ ∃ t, h = fun n => t * 2 ^ n :=
  ⟨invariantMeasureCone_halfLaw, isHarmonic_halfLaw_iff⟩

/-- **The count conditions on the pass-or-stop chain**: the conditions `N(s → a) ≤ 0`, with
`s = R_0`, and `Σ_{n ≥ 1} N(R_n → b_n) ≤ 0`, on the uses of the terminal productions, are met by the
chain flow (one use of every pass, none of a terminal), which conserves flow with root mass
`𝟙_{R_0}`; every flow-conserving vector meeting them is the chain flow; it is anchored; and every
law on the finished derivations from `R_0` uses the terminal productions at least once in
expectation, so none meets them. -/
theorem countConditionsReadings :
    passStop.ConservesFlow chainFlow (Pi.single 0 1) ∧
    passStop.MeetsCountConditions terminalConditions 0 chainFlow ∧
    (∀ N : ∀ n, passStop.Production n → ℝ≥0∞, passStop.ConservesFlow N (Pi.single 0 1) →
      passStop.MeetsCountConditions terminalConditions 0 N → N = chainFlow) ∧
    passStop.IsAnchored chainFlow (Pi.single 0 1) ∧
    ∀ μ : PMF (passStop.Derivation 0), 1 ≤ ∑' n, ∑' τ, μ τ * τ.useCount (R := n) false :=
  ⟨conservesFlow_chainFlow, meetsCountConditions_chainFlow,
    fun _ hc hm => eq_chainFlow_of_meetsCountConditions hc hm, isAnchored_chainFlow,
    one_le_tsum_tsum_useCount_terminal⟩

/-- **The refusal certificate is sound for bounded multipliers at finite total, and not for the
flow of a law that does not finish**: on any countable skeleton a refusal certificate with
bounded multipliers refuses every strictly positive vector that conserves flow with finite total;
on the pass-or-stop chain `ζ = (1, 1)`, `π ≡ −1` is a refusal certificate, while the chain flow
conserves flow, meets the conditions and has infinite total. -/
theorem refusalSoundnessReadings {V : Type*} {G : CountableSkeleton V} [DecidableEq V] {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hc : G.ConservesFlow N (Pi.single s 1))
    (htot : ∑' R, G.ruleMass N R ≠ ⊤) (hpos : ∀ R (p : G.Production R), N R p ≠ 0) {k : ℕ}
    {a : Fin k → ∀ R, G.Production R → ℝ} {abar : Fin k → ℝ} {ζ : Fin k → ℝ} {π : V → ℝ}
    (hcert : G.IsRefusalCertificate a abar s ζ π) {B : ℝ} (hπ : ∀ R, |π R| ≤ B) :
    ¬ G.MeetsCountConditions a abar N ∧
    passStop.IsRefusalCertificate terminalConditions 0 0 (fun _ => 1) (fun _ => -1) ∧
    passStop.ConservesFlow chainFlow (Pi.single 0 1) ∧
    passStop.MeetsCountConditions terminalConditions 0 chainFlow ∧
    ∑' n, passStop.ruleMass chainFlow n = ⊤ :=
  ⟨not_meetsCountConditions_of_isRefusalCertificate hc htot hpos hcert hπ,
    isRefusalCertificate_terminalConditions, conservesFlow_chainFlow,
    meetsCountConditions_chainFlow, tsum_ruleMass_chainFlow⟩

/-- **A flow of a law that does not finish**: on the pass-or-stop chain the flow along the chain
conserves flow with root mass `𝟙_{R_0}` and is anchored; it is the tree-law expected uses of the
law that always passes, which finishes from no rule; under the two terminal count conditions it
is the only flow-conserving vector, and no law on the finished derivations meets them. -/
theorem nonFinishingFlow :
    passStop.ConservesFlow chainFlow (Pi.single 0 1) ∧
    passStop.IsAnchored chainFlow (Pi.single 0 1) ∧
    (∀ n, passStop.extinctionVector passLaw.rows n = 0) ∧
    passStop.treeLawExpectedUses passLaw.rows 0 = chainFlow ∧
    passStop.MeetsCountConditions terminalConditions 0 chainFlow ∧
    (∀ N : ∀ n, passStop.Production n → ℝ≥0∞, passStop.ConservesFlow N (Pi.single 0 1) →
      passStop.MeetsCountConditions terminalConditions 0 N → N = chainFlow) ∧
    ∀ μ : PMF (passStop.Derivation 0), 1 ≤ ∑' n, ∑' τ, μ τ * τ.useCount (R := n) false :=
  ⟨conservesFlow_chainFlow, isAnchored_chainFlow, extinctionVector_passLaw,
      treeLawExpectedUses_passLaw,
    meetsCountConditions_chainFlow, fun _ hc hm => eq_chainFlow_of_meetsCountConditions hc hm,
    one_le_tsum_tsum_useCount_terminal⟩

end ChainFlowWitness

namespace InexactChainWitness

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {τ : ℕ → Ω → passStop.Derivation 0}

/-- **Both pooled limits on the inexact chain**: for pairwise independent draws from `R_0` with the
law of the derivation of `(1/2, 1/2)`, at every rule `R_k` the pooled subtree charge tends to `2`
and the pooled share of the stop to `1/4` (of the pass to `3/4`) almost surely: the read-off of the
priced law, not the profile. Here the charge is the unit charge. -/
theorem pooledEstimatorLimits
    (hlaw : ∀ i, HasLaw (τ i)
      (passStop.derivPMF halfLaw.rows (extinctionVector_halfLaw 0)).toMeasure P)
    (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j) (m0 : ∀ n, passStop.Production n → ℝ≥0∞)
    (k : ℕ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) n).pooledCharge passStop.unitCharge k) atTop (𝓝 2)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate passStop.unitCharge m0 k false) atTop
        (𝓝 4⁻¹) ∧
      Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate passStop.unitCharge m0 k true) atTop
        (𝓝 (3 / 4)) :=
  ⟨ae_tendsto_pooledCharge_halfLaw hlaw hindep k,
    ae_tendsto_pooledEstimate_halfLaw hlaw hindep m0 k⟩

end InexactChainWitness

/-- **Charge-forced substitutes need a convergent counting series**: at a rule `s` of bounded
charges, at every argument `x ∈ (0, ∞)`, the charge transform is infinite when infinitely many
productions have referenced totals at least some `c > 0`, in particular when infinitely many
productions are terminal; and on the descending skeleton (productive, infinitely many productions,
unit charge) the transform is finite at every `e^{−θ}`, `θ > 0`, so the hypothesis cannot be
dropped. -/
theorem chargeTransform_eq_top_readings {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} {s : V} {γmax : ℝ≥0} (hγ : ∀ p, γ s p ≤ γmax) {x : ℝ≥0∞}
    (hx0 : x ≠ 0) (hxt : x ≠ ⊤) :
    (∀ c : ℝ≥0∞, c ≠ 0 →
      {p : G.Production s | c ≤
        (G.mult s p).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k}.Infinite →
      G.chargeTransform γ (fun _ _ => 1) x s = ⊤) ∧
    ({p : G.Production s | G.mult s p = 0}.Infinite →
      G.chargeTransform γ (fun _ _ => 1) x s = ⊤) ∧
    ∀ θ : ℝ, 0 < θ →
      DescendingProductionsWitness.descSkeleton.Productive ∧
      Infinite (DescendingProductionsWitness.descSkeleton.Production none) ∧
      (∀ p, DescendingProductionsWitness.descSkeleton.unitCharge none p ≤ 1) ∧
      DescendingProductionsWitness.descSkeleton.chargeTransform
          DescendingProductionsWitness.descSkeleton.unitCharge
        (fun _ _ => 1) (ENNReal.ofReal (Real.exp (-θ))) none ≠ ⊤ :=
  ⟨fun _ hc hinf => chargeTransform_eq_top_of_infinite hγ hx0 hxt hc hinf,
    fun hterm => chargeTransform_eq_top_of_infinite_terminal hγ hterm hx0 hxt,
    DescendingProductionsWitness.counterexample⟩

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-- **The heavy terminal productions** with masses `∝ 1/((k + 1)ln²(k + 1))`: the law is its own
pricing output at the unit charge, safe, with zero mean matrix; every power sum below order one
diverges, the power sum at order one is `1`, the discovery exponent and the critical order are one;
and the entropy of the row is infinite. -/
theorem discoveryAndEntropy_lawA :
    ((∀ j, terminalSkeleton.pricingOutput terminalSkeleton.unitCharge lawA.rows
      (terminalSkeleton.chargedLfp terminalSkeleton.unitCharge lawA.rows) () j = lawA.rows () j) ∧
    terminalSkeleton.IsSafeLaw lawA ∧ terminalSkeleton.meanMatrix lawA.rows = 0 ∧
    (∀ β : ℝ, β < 1 → terminalSkeleton.poweredSum lawA.rows β () = ⊤) ∧
    terminalSkeleton.poweredSum lawA.rows 1 () = 1 ∧
    terminalSkeleton.discoveryExponent lawA.rows () = 1 ∧ terminalSkeleton.criticalOrder lawA.rows
        () = 1) ∧
    ¬ Summable fun j : ℕ => Real.negMulLog (bertrandMass 1 2 j) :=
  ⟨discovery_lawA, not_summable_negMulLog_lawA⟩

end HeavyTerminalProductionsWitness

end CountableSkeleton

end PricedGrammars
