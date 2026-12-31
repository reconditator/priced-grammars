/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CertificateFloor
public import PricedGrammars.Sweep.Ramp.CounterLawDoors
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.Sweep.StageCheckpoints

/-!
# The stage laws under a repeat budget, priced on the counter skeleton

A run draws in stages at the checkpoints of a slack clock; under a repeat budget the law of stage
`j` is chosen against the earlier stages (`CappedRamp.stageLaws`): the ramp of the family
truncated at the least qualifying level `J`, or, when no level qualifies, the least-reading
projection onto the closure of the size family. This file reads a stage law that
is the law of a class factor on the sizes truncated at a level `J` as a priced law of the counter
skeleton `G^J`: a generator draws it from the draw law of the node counter's conditional rows, and
its door share vector on `G^J`, given by the theorems here, is not formed.

* **The pricing on the counter skeleton.** For a factor `f > 0` the law of `f` on the counter
  skeleton is proper, strictly positive and subcritical, so it is the output of a priced grammar
  and the pricing, at the charge lifted by copying, of its chart-inverse share vector; for a
  factor `f ≥ 0` the same holds on the counter skeleton masked at the start to the positive
  classes of `f`.
* **The certificate.** Forgetting the counter preserves likelihoods, so the counting function of
  the law of `f` on the (masked) counter skeleton, from its start, is that of the stage law. The
  floored certificate of its strata at the certified length therefore bounds the stage exponent
  from below whenever a tuple of the grid qualifies.

## Main results

* `Skeleton.exists_injective_maskedCounterStart`, `countingFunction_maskedCounterLaw` — the
  derivations of the masked counter skeleton carry the likelihoods of the law of the factor, and
  the two counting functions agree at every positive horizon.
* `Skeleton.flooredCertExponent_counterLaw_le_lawStageExponent`,
  `flooredCertExponent_maskedCounterLaw_le_lawStageExponent` — the certificate on the (masked)
  counter skeleton is at most the stage exponent, when a tuple of the grid qualifies at the
  certified length.
* `Skeleton.counterLaw_stage_pricing`, `maskedCounterLaw_stage_pricing` — the law of a class
  factor is a priced law of the (masked) counter skeleton, with its door share vector.

## Modeling decisions

* **Pricing coordinates.** No probability is edited: the law of a class factor is NAMED by its
  factor and drawn from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`); its door share vector on the counter skeleton
  (`counterShares`, `maskedCounterShares`, at a positive charge of that skeleton) prices to it and
  is not formed.
* **Any sequence of stage laws.** The stage laws are arbitrary probability measures on the
  derivations from `s`; a stage enters the certificate only when its law is given as the law of
  a class factor, and the grammar enters only through the counter skeleton.
* **The certificate is read on the counter skeleton.** The strata are those of the law of the
  factor on the counter skeleton from its fresh start; the stage exponent is that of the stage law
  on the derivations of `G`.

## Scope

Productive grammars; proper, strictly positive, subcritical bases; the stages of
a slack clock. That a stage law of a run under a repeat budget is the law of a class factor is
a hypothesis of the certificate clauses, not proved here. Nothing here bounds the stage
exponents themselves, decides which branch a stage takes, or proves that a tuple of the grid
qualifies.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat budget, stage law, class factor, counter skeleton, share vector, counting function,
certificate, stage exponent
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

/-! ### The derivations of the masked counter skeleton -/

section MaskedDerivations

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)
include hP hsub hpos

/-- **The derivations of the masked counter skeleton from its start are the derivations of `G` from
`s` in the positive classes of the factor, with the likelihoods of the law of the factor**:
forgetting the counter is injective on the derivations of the counter skeleton masked at the
positive classes of a nonnegative factor of nonzero normaliser; every derivation of `G` whose
truncated size carries a positive factor is reached; and every derivation gets the likelihood `Q_f{Ψ
t}` of its image under the law of the factor on the truncated sizes. Here `P` is proper, strictly
positive and subcritical, and the truncation level `J` is positive. -/
theorem exists_injective_maskedCounterStart (s : V) (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) :
    ∃ Ψ : (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).Derivation
        (G.maskedCounterStart s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)) →
        G.Derivation s,
      Function.Injective Ψ ∧
      (∀ τ : G.Derivation s, 0 < f (min (DerivationLaw.nodeCount τ) J) →
        τ ∈ Set.range Ψ) ∧
      ∀ t, t.prob (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) =
        (ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
          (fun c => (f c.toNat).toNNReal) {Ψ t}).toReal := by
  set 𝒜 := (G.nodeCounter J).keepAccepting (positiveClasses J f) with h𝒜
  have hs := keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ
  have hsome : ∀ t : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs),
      (𝒜.constrainedForget s hs t).isSome := 𝒜.constrainedForget_isSome_formed s hs
  refine ⟨fun t => (𝒜.constrainedForget s hs t).get (hsome t), fun t₁ t₂ he => ?_,
    fun τ hτ => ?_, fun t => ?_⟩
  · exact 𝒜.constrainedForget_injective s hs
      ((Option.some_get (hsome t₁)).symm.trans (congrArg some he))
      (Option.some_get (hsome t₂)).symm
  · have hk : (sizeClass J τ : ℕ) + 1 = min (DerivationLaw.nodeCount τ) J :=
      sizeClass_val_add_one J (Nat.one_le_iff_ne_zero.2 (BranchingGap.nodeCount_ne_zero τ))
    have hadm : 𝒜.IsAcceptedBy τ := by
      refine ⟨sizeClass J τ, ?_, ?_⟩
      · rw [h𝒜, TreeAutomaton.keepAccepting_accepting, nodeCounter_accepting, Finset.univ_inter,
          mem_positiveClasses, hk]
        exact hτ
      · rw [h𝒜, TreeAutomaton.evalState_keepAccepting]
        exact nodeCounter_evalState J τ
    obtain ⟨τ', hτ'⟩ := 𝒜.exists_constrainedForget_eq s τ hadm
    exact ⟨τ', Option.some_injective _ ((Option.some_get (hsome τ')).trans hτ')⟩
  · exact prob_maskedRows_of_constrainedForget hP hsub hpos s J hf hs
      (Option.some_get (hsome t)).symm

/-- **The counting function of the law of a factor on the masked counter skeleton, from its start,
is the counting function of the law of the factor** on the derivations of `G` from `s`, at every
positive horizon, for a nonnegative factor of nonzero normaliser. Here `P` is proper, strictly
positive and subcritical, and the truncation level `J` is positive. -/
theorem countingFunction_maskedCounterLaw (s : V) (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) {x : ℝ} (hx : 0 < x) :
    (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).countingFunction
        (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f)
        (G.maskedCounterStart s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)) x =
      StageClock.lawCountingFunction (ClassInvariantLaw.factorLaw
        (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal)) x := by
  obtain ⟨Ψ, hΨ, hrange, hprob⟩ := exists_injective_maskedCounterStart hP hsub hpos s J hf hZ
  rw [countingFunction_eq, StageClock.lawCountingFunction_eq, ProbabilityTheory.Occupancy.nu,
    ProbabilityTheory.Occupancy.nu]
  have hset : ProbabilityTheory.Occupancy.heavySet
      (fun t => t.prob (G.maskedCounterLaw s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f)) x =
      Ψ ⁻¹' ProbabilityTheory.Occupancy.heavySet (fun τ => (ClassInvariantLaw.factorLaw
        (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal) {τ}).toReal) x := by
    ext t
    simp only [ProbabilityTheory.Occupancy.mem_heavySet_iff, Set.mem_preimage, hprob]
  rw [hset, Set.ncard_preimage_of_injective_subset_range hΨ fun τ hτ => hrange τ ?_]
  have h1 : 0 < (ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) {τ}).toReal :=
    lt_of_lt_of_le (one_div_pos.2 hx) (ProbabilityTheory.Occupancy.mem_heavySet_iff.1 hτ)
  rw [toReal_factorLaw_singleton hP hsub hpos s J hf τ] at h1
  refine lt_of_le_of_ne (hf _) fun h0 => ?_
  rw [← h0, zero_mul, zero_div] at h1
  exact lt_irrefl _ h1

end MaskedDerivations

/-! ### The certificate of a stage law read on a counter skeleton -/

section Certificate

/-- **A certificate of drawn rows bounds the stage exponent of a law counting at least as many
heavy outcomes**: at stage `j` of a slack clock, if the counting function of drawn rows `Q` of a
skeleton from `r` is at most that of the stage law at the certified length `M_j`, then
the floored certificate of the strata of `Q` from `r` at `M_j`, when a tuple of the grid
qualifies there, is at most the stage exponent `ζ_j`. -/
theorem flooredCertExponent_le_lawStageExponent_of_countingFunction_le {W : Type*} [Fintype W]
    [DecidableEq W] {H : Skeleton W} {Q : H.ProdFun}
    (hQ : Skeleton.IsDrawnRows H Q) (r : W) {T : Type*} [MeasurableSpace T] {N : ℕ → ℕ}
    {σ : ℝ} (hN : StageClock.IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) (j : ℕ)
    (hν : (H.countingFunction Q r (StageClock.certifiedLength N j) : ℝ) ≤
      StageClock.lawCountingFunction (law j : Measure T) (StageClock.certifiedLength N j))
    (g : WideningGrid)
    (hq : ∃ p ∈ g.gridTuples (StageClock.certifiedLength N j),
      WideningGrid.Qualifies (H.strataSum Q r) (StageClock.certifiedLength N j) p) :
    g.flooredCertExponent (H.strataSum Q r) (StageClock.certifiedLength N j) ≤
      StageClock.lawStageExponent N law j := by
  have hM2 : 2 ≤ StageClock.certifiedLength N j := hN.two_le_certifiedLength j
  have hx : (1 : ℝ) < StageClock.certifiedLength N j := by exact_mod_cast hM2
  have hx0 : (0 : ℝ) < StageClock.certifiedLength N j := zero_lt_one.trans hx
  have hb := CertificateFloor.rpow_flooredCertExponent_le_countingFunction hQ r g hx hq
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) (hb.trans hν)
  rw [Real.log_rpow hx0] at hl
  rw [StageClock.lawStageExponent_eq, StageClock.exponentAt_eq,
    le_div_iff₀ (Real.log_pos hx)]
  exact hl

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The certificate on the counter skeleton bounds the stage exponent of the law of a positive
class factor.** On a productive grammar with a proper, strictly positive, subcritical base, at stage
`j` of a slack clock whose law is the law of a factor `f > 0` on the sizes truncated at `J ≥ 1`: the
floored certificate of the strata of the law of `f` on the counter skeleton, from its start, at the
certified length `M_j`, is at most the stage exponent `ζ_j` whenever a tuple of the grid qualifies
there. Forgetting the counter preserves the likelihoods, so the two laws count the same heavy
derivations. -/
theorem flooredCertExponent_counterLaw_le_lawStageExponent (hG : G.Productive)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (j J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (hlaw : (law j : Measure (G.Derivation s)) =
      ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
        (fun c => (f c.toNat).toNNReal))
    (g : WideningGrid)
    (hq : ∃ p ∈ g.gridTuples (StageClock.certifiedLength N j),
      WideningGrid.Qualifies
        ((G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).strataSum
          (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f)
          (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)))
        (StageClock.certifiedLength N j) p) :
    g.flooredCertExponent
        ((G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).strataSum
          (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f)
          (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)))
        (StageClock.certifiedLength N j) ≤
      StageClock.lawStageExponent N law j := by
  obtain ⟨-, hskp⟩ := counterSkeleton_isPreconditioned_productive (hG s) J
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos (hG s) J
      (f := f) fun k => hf _
  refine flooredCertExponent_le_lawStageExponent_of_countingFunction_le
    (isDrawnRows_of_laws hQ hQpos hQsub) _ hN law j (le_of_eq ?_) g hq
  rw [countingFunction_counterLaw hPp hPsub hPpos (hG s) J fun n => (hf n).le, hlaw, hPm]

/-- **The certificate on the masked counter skeleton bounds the stage exponent of the law of a
nonnegative class factor.** As `flooredCertExponent_counterLaw_le_lawStageExponent`, for a stage law
that is the law of a factor `f ≥ 0` on the sizes truncated at `J` (a member of the closure), read on
the counter skeleton masked at the start to the positive classes of `f`. The normaliser of `f` is
nonzero because the stage law is a probability law. Here `P` is proper, strictly positive and
subcritical, `Pm` is its derivation law from `s`, `J` is positive, `N` are checkpoints with slack
`σ` and some tuple of the grid `g` qualifies at the certified length of stage `j`. -/
theorem flooredCertExponent_maskedCounterLaw_le_lawStageExponent
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (j J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hlaw : (law j : Measure (G.Derivation s)) =
      ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
        (fun c => (f c.toNat).toNNReal))
    (g : WideningGrid)
    (hq : ∃ p ∈ g.gridTuples (StageClock.certifiedLength N j),
      WideningGrid.Qualifies
        ((G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J
            (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))).strataSum
          (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J
            (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw)) P f)
          (G.maskedCounterStart s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J
            (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))))
        (StageClock.certifiedLength N j) p) :
    g.flooredCertExponent
        ((G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J
            (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))).strataSum
          (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J
            (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw)) P f)
          (G.maskedCounterStart s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J
            (ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw))))
        (StageClock.certifiedLength N j) ≤
      StageClock.lawStageExponent N law j := by
  have hZ := ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw
  rw [hPm] at hZ
  obtain ⟨-, hskp⟩ := maskedCounterSkeleton_isPreconditioned_productive _ J hZ
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    maskedCounterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos J hZ
  have hx0 : (0 : ℝ) < StageClock.certifiedLength N j := by
    exact_mod_cast (Nat.succ_le_iff.1 (hN.two_le_certifiedLength j)).trans' Nat.one_pos
  refine flooredCertExponent_le_lawStageExponent_of_countingFunction_le
    (isDrawnRows_of_laws hQ hQpos hQsub) _ hN law j (le_of_eq ?_) g hq
  rw [countingFunction_maskedCounterLaw hPp hPsub hPpos s J hf hZ hx0, hlaw, hPm]

end Certificate

/-! ### The pricing of the law of a class factor on the counter skeleton -/

section Pricing

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The law of a positive class factor is a priced law of the counter skeleton, with its door
share vector.** On a productive grammar, for a proper, strictly positive, subcritical base and a
factor `f > 0`: the counter skeleton is admissible from its start at some charge; the law of `f` on
it is drawn rows (the output of a priced grammar, or the rows a cut pricing draws), strictly
positive and subcritical; and at the charge lifted by copying of every admissible charge of `G` and
every positive start value, the share vector `counterShares` is a share vector whose pricing is the
law of `f`. -/
theorem counterLaw_stage_pricing (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V)
    (J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    (∃ γ' : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).ProdFun,
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsAdmissibleGrammar
        (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)) γ') ∧
    Skeleton.IsDrawnRows
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J))
      (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsPositiveLaw
      (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsSubcriticalLaw
      (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
    ∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsShareVector
        (G.counterShares s J (nodeCounter_not_isConstrainRefused (hG s) J)
          ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)
          P f) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).chart
          ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)
          (G.counterShares s J (nodeCounter_not_isConstrainRefused (hG s) J)
            ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused (hG s) J)
              γ γ₀)
            P f) =
        G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f := by
  obtain ⟨hskpre, hskp⟩ := counterSkeleton_isPreconditioned_productive (hG s) J
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos (hG s) J
      (f := f) fun k => hf _
  refine ⟨exists_isAdmissibleGrammar hskpre hskp,
    isDrawnRows_of_laws hQ hQpos hQsub, hQpos, hQsub, fun γ hadm γ₀ hγ₀ => ?_⟩
  have hγ' := isPositiveCharge_counterLiftedCharge s J
    (nodeCounter_not_isConstrainRefused (hG s) J) hadm hγ₀
  exact ⟨ChargedChartBijection.isShareVector_chartInv hγ' hQ hQpos hQsub,
    ChargedChartBijection.chart_chartInv hγ' hQ hQpos hQsub⟩

/-- **The law of a nonnegative class factor is a priced law of the masked counter skeleton, with its
door share vector.** For a proper, strictly positive, subcritical base and a factor `f ≥ 0` of
nonzero normaliser on the sizes truncated at `J ≥ 1`, take the counter skeleton masked at the start
to the positive classes of `f`. It is admissible from its start at some charge; the law of `f` on it
is drawn rows, strictly positive and subcritical; and at the charge lifted by copying, through the
masked node counter, of every admissible charge of `G` and every positive start value,
`maskedCounterShares` is a share vector whose pricing is the law of `f`. -/
theorem maskedCounterLaw_stage_pricing {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V) (J : ℕ) [NeZero J]
    {f : ℕ → ℝ}
    (hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hPp s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) :
    (∃ γ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun,
      (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsAdmissibleGrammar
        (G.maskedCounterStart s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)) γ') ∧
    Skeleton.IsDrawnRows (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ))
      (G.maskedCounterLaw s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) ∧
    (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsPositiveLaw
      (G.maskedCounterLaw s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) ∧
    (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsSubcriticalLaw
      (G.maskedCounterLaw s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) ∧
    ∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
      (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsShareVector
        (G.maskedCounterShares s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)
          (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) γ γ₀) P f) ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).chart
          (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) γ γ₀)
          (G.maskedCounterShares s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)
            (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) γ γ₀) P f) =
        G.maskedCounterLaw s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f := by
  obtain ⟨hskpre, hskp⟩ := maskedCounterSkeleton_isPreconditioned_productive _ J hZ
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    maskedCounterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos J hZ
  refine ⟨exists_isAdmissibleGrammar hskpre hskp,
    isDrawnRows_of_laws hQ hQpos hQsub, hQpos, hQsub, fun γ hadm γ₀ hγ₀ => ?_⟩
  have hγ' := ((G.nodeCounter J).keepAccepting
    (positiveClasses J f)).isPositiveCharge_liftedCharge_of_isAdmissibleGrammar s
      (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) hadm hγ₀
  exact ⟨ChargedChartBijection.isShareVector_chartInv hγ' hQ hQpos hQsub,
    ChargedChartBijection.chart_chartInv hγ' hQ hQpos hQsub⟩

end Pricing

/-! ### The stage laws of a run under a repeat budget, read on the counter skeleton -/

section Stages

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

end Stages

end Skeleton

end PricedGrammars
