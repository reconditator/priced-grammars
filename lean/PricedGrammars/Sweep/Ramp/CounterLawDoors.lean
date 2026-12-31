/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.StructureChange.DuplicationMergeBase
public import PricedGrammars.Sweep.Ramp.CounterSkeleton
public import PricedGrammars.Sweep.StageClock
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The law of a size-class factor on the counter skeleton: entry conditions and derivations

Let `G` be a grammar, `s` a start with a derivation, `J ≥ 1` a bound and `P` a proper, strictly
positive, subcritical law of `G`. The counter skeleton `G^J` is `G` constrained by the node counter
saturating at `J` and preconditioned at its fresh start; the law of a class factor `f` on it has the
start row `β(s, k)·f(k + 1) / Σ_{k'} β(s, k')·f(k' + 1)` and, below the start, the rows of `P`
conditioned on the size class. This file proves that the counter skeleton (and its version masked at
the start to the positive classes of a factor) is preconditioned at its start and productive, that
the law of a factor positive on the classes (nonnegative with nonzero normaliser, on the masked
skeleton) is proper, strictly positive and subcritical, and that its derivations carry, through
forgetting the counter, the likelihoods `Q_f{τ} = P{τ}·f(min(|τ|, J)) / Z_f` of the law of the
factor on the truncated sizes. Below a copy `(R, k)` of the counter skeleton, the derivations are
those of `G` from `R` evaluating to `k`, with the likelihoods of `P` conditioned on that event, so
the expected lifted charge at a copy below the saturated class is the expected charge of `P` given
the exact size.

## Main results

* `Skeleton.nodeCounter_not_isConstrainRefused` (of
  `PricedGrammars.StructureChange.CounterAutomata`),
  `keepAccepting_positiveClasses_not_isConstrainRefused` — the constraint is not refused, the proof
  under which the (masked) counter skeleton is formed.
* `Skeleton.TreeAutomaton.isSubcriticalLaw_startRowLaw_rootStateStartRow` — the rows of a
  factor positive on the accepting states are subcritical, for every tree automaton whose
  constraint is not refused.
* `Skeleton.counterSkeleton_isPreconditioned_productive`,
  `maskedCounterSkeleton_isPreconditioned_productive` — the skeletons are preconditioned at their
  starts and productive.
* `Skeleton.counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw`,
  `maskedCounterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw` — the chart's entry conditions of
  the laws.
* `Skeleton.classNormalizer_truncatedSize_eq`, `toReal_factorLaw_singleton` — the normaliser
  and the point masses of the law of a factor on the truncated sizes.
* `Skeleton.prob_counterRows_of_constrainedForget`, `prob_maskedRows_of_constrainedForget` —
  forgetting carries the likelihoods of the law of the factor.
* `Skeleton.exists_bijective_counterStart`, `countingFunction_counterLaw` — the derivations of
  the counter skeleton from its start are those of `G` from `s`, and the counting function of the
  law of the factor on the skeleton is that of the law of the factor.
* `Skeleton.TreeAutomaton.copyForget` and its theory (`copyForget_isSome`,
  `copyForget_injective`, `exists_copyForget_eq`, `prob_startRowLaw_mul_of_copyForget`,
  `pathStat_liftedCharge_of_copyForget`) — forgetting the states below a copy.
* `Skeleton.TreeAutomaton.lintegral_accumulatedCharge_liftedCharge_copy`,
  `Skeleton.expectedCharge_counterLaw_copy` — the expected lifted charge below a copy is
  the expected charge of `P` given the state (given the exact size, below the saturated class).
* `Skeleton.prob_counterRows_eq_factorLaw_of_measure` — on the counter skeleton the law of a
  positive class factor gives a derivation the factor law's mass at its image.
* `Skeleton.stage_factorLaw_singleton_ne_zero` — at the pricing output of an admissible
  grammar at a share vector, a truncation `J ≥ 1` and a class factor `f > 0`: the law of the factor
  on the truncated size classes charges every derivation `τ` with `φ(τ)·P{τ} ≠ 0`, for every
  statistic `φ ≥ 0` (the domination hypothesis of the importance identity).

## Modeling decisions

* **Pricing coordinates.** The laws here are targets named by a factor; nothing installs rows. The
  door share vector of the law at a positive charge of the skeleton (`counterShares`, the chart
  inverse) is not formed; the chart's entry conditions proved here are what the chart theorems need
  to give it. No probability of `G` is edited.
* **One argument for every start row.** The rows below the fresh start do not depend on the start
  row, and no production references the fresh start; so the chart's entry conditions and the
  forgetting likelihoods are read off the conditional law given acceptance (the factor `1`).
* **Derivations through the applied productions.** Every identity along forgetting is read on the
  multiset of applied productions, stage by stage (the restriction along the kept transitions, the
  fresh start, the replicating duplication).

## Scope

Starts with a derivation, and proper, strictly positive, subcritical base
laws; a factor strictly positive on the classes, or nonnegative with nonzero normaliser on the
masked skeleton; an automaton has a state (`[Nonempty Q]`, the product skeleton's fresh start has a
production per state). The size of the counter skeleton, its unrefused admissibility at every cost
family and the share vectors themselves are read off results proved elsewhere.

## Tags

node counter, counter skeleton, size class, class factor, start row, forgetting, entry conditions,
counting function, expected charge
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

/-! ### A law changed only at a rule that no production references -/

/-! ### The rows of a factor on the root state -/

namespace TreeAutomaton

section StartRowLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P) {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s)
  {f : Q → ℝ} (hf : ∀ q ∈ 𝒜.accepting, 0 < f q)
include hP hsub hpos hrefuse hf

/-- **The rows of a factor on the root state are subcritical** on the constrained grammar, for a
factor positive on the accepting states: they agree with the subcritical conditional rows below the
fresh start, which no production references. Here `P` is proper, strictly positive and subcritical,
and the constraint of `𝒜` is not refused at `s`. -/
theorem isSubcriticalLaw_startRowLaw_rootStateStartRow :
    (𝒜.constrainedGrammar s hrefuse).IsSubcriticalLaw
      (𝒜.startRowRows s hrefuse P (𝒜.rootStateStartRow s P f)) := by
  have hprop := 𝒜.isProperLaw_startRowLaw_rootStateStartRow hP hsub hpos hrefuse hf
  have hcprop := 𝒜.isProperLaw_conditionalRows hP hsub hrefuse hpos
  have hcsub := 𝒜.isSubcriticalLaw_conditionalRows hP hsub hrefuse hpos
  refine isSubcriticalLaw_of_eq_off_unreferenced _
    (r₀ := 𝒜.constrainedStart s _)
    (𝒜.constrainedGrammar_mult_constrainedStart s _) hcprop.1 hprop.1 ?_ hcsub
  rintro ⟨y, hy⟩ hne e
  cases y with
  | none => exact absurd (Subtype.ext rfl) hne
  | some x => rfl

end StartRowLaw

end TreeAutomaton

/-! ### The counter skeleton is admissible -/

section Counter

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The counter skeleton is preconditioned at its start and productive**, at a start
with a derivation. -/
theorem counterSkeleton_isPreconditioned_productive {s : V}
    (hs : G.IsProductive s) (J : ℕ) [NeZero J] :
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).IsPreconditioned
        (G.counterStart s J (nodeCounter_not_isConstrainRefused hs J)) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).Productive :=
  (((G.nodeCounter J).constrained_admissible s).2 (nodeCounter_not_isConstrainRefused hs J)).1

/-! ### Size classes and the normaliser of a class factor -/

omit [DecidableEq V] in
/-- **A class factor read at the truncated size is the sum of its values over the classes** of the
node counter saturating at `J ≥ 1`: `f(min(|τ|, J)) = Σ_k [min(|τ|, J) = k + 1]·f(k + 1)` for every
derivation `τ`, `|τ|` its size. -/
theorem ofReal_factor_truncatedSize_eq_sum (J : ℕ) [NeZero J] (f : ℕ → ℝ)
    {R : V} (τ : G.Derivation R) :
    ENNReal.ofReal (f (min (DerivationLaw.nodeCount τ) J)) =
      ∑ k : Fin J, {τ : G.Derivation R | min (DerivationLaw.nodeCount τ) J = k + 1}.indicator
        (fun _ => ENNReal.ofReal (f ((k : ℕ) + 1))) τ := by
  have hk : (sizeClass J τ : ℕ) + 1 = min (DerivationLaw.nodeCount τ) J :=
    sizeClass_val_add_one J (Nat.one_le_iff_ne_zero.2 (BranchingGap.nodeCount_ne_zero τ))
  rw [Finset.sum_eq_single (sizeClass J τ)]
  · simp [← hk]
  · intro k _ hne
    refine Set.indicator_of_notMem (fun hm => hne (Fin.ext ?_)) _
    have hm' : min (DerivationLaw.nodeCount τ) J = (k : ℕ) + 1 := hm
    omega
  · exact fun h => absurd (Finset.mem_univ _) h

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
include hP hsub

/-- **The normaliser of a class factor over the truncated sizes is `Σ_k β(s, k)·f(k + 1)`**, the
evaluation probabilities `β(s, k)` of the node counter from the start `s` weighted by the factor `f`
at the classes, under a proper subcritical law and a nonnegative factor. -/
theorem classNormalizer_truncatedSize_eq (s : V) (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) :
    ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal) =
      ENNReal.ofReal (∑ k : Fin J, (G.nodeCounter J).evalProb P s k * f ((k : ℕ) + 1)) := by
  rw [ClassInvariantLaw.classNormalizer_eq, ← lintegral_countable']
  have hpt : ∀ τ : G.Derivation s,
      (((f (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞)
        τ).toNat).toNNReal : ℝ≥0) : ℝ≥0∞) =
      ∑ k : Fin J, {τ : G.Derivation s | min (DerivationLaw.nodeCount τ) J = k + 1}.indicator
        (fun _ => ENNReal.ofReal (f ((k : ℕ) + 1))) τ := by
    intro τ
    exact ofReal_factor_truncatedSize_eq_sum J f τ
  simp only [hpt]
  rw [lintegral_finsetSum _ fun k _ => Measurable.of_discrete]
  simp only [lintegral_indicator_const MeasurableSet.of_discrete]
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ =>
    mul_nonneg ((G.nodeCounter J).zero_le_evalProb _ s k) (hf _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nodeCounter_evalProb_eq J hP hsub s k, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (TreeAutomaton.derivationMeasure_ne_top hP _ _), mul_comm]

variable (hpos : G.IsPositiveLaw P)
include hpos

/-- **The point mass of the law of a class factor** at a derivation `τ` of `G` from `s`: `f(min(|τ|,
J))·P(τ) / Σ_k β(s, k)·f(k + 1)`, for a nonnegative factor. Here `P` is proper, strictly positive
and subcritical. -/
theorem toReal_factorLaw_singleton (s : V) (J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (τ : G.Derivation s) :
    (ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal) {τ}).toReal =
      f (min (DerivationLaw.nodeCount τ) J) * τ.prob P /
        ∑ k : Fin J, (G.nodeCounter J).evalProb P s k * f ((k : ℕ) + 1) := by
  rw [ClassInvariantLaw.factorLaw_singleton, classNormalizer_truncatedSize_eq hP hsub s J
      hf,
    RootConditioning.derivationMeasure_singleton G hP hsub τ, ENNReal.toReal_mul,
        ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ =>
      mul_nonneg ((G.nodeCounter J).zero_le_evalProb _ s k) (hf _)),
    ENNReal.toReal_ofReal (RootConditioning.prob_pos hpos τ).le, ENNReal.coe_toReal]
  change _ * ((f (min (DerivationLaw.nodeCount τ) J)).toNNReal.toReal * _) = _
  rw [Real.coe_toNNReal _ (hf _)]
  ring

end Counter

/-! ### The law of a class factor on the counter skeleton -/

section CounterLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **A nonnegative class factor of nonzero normaliser is positive at the class of some
derivation**: some derivation `τ` of `G` from `s` has `f(min(|τ|, J)) > 0`, `|τ|` its size and `J`
the bound of the truncated sizes, against any law. -/
theorem exists_factor_pos_of_classNormalizer_ne_zero {s : V} (μ : Measure (G.Derivation s))
    (J : ℕ) {f : ℕ → ℝ}
    (hZ : ClassInvariantLaw.classNormalizer μ
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) :
    ∃ τ : G.Derivation s, 0 < f (min (DerivationLaw.nodeCount τ) J) := by
  rw [ClassInvariantLaw.classNormalizer_eq] at hZ
  obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hZ (ENNReal.tsum_eq_zero.2 h)
  refine ⟨τ, ?_⟩
  have h1 : ((f (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞)
      τ).toNat).toNNReal : ℝ≥0∞) ≠ 0 := left_ne_zero_of_mul hτ
  rw [ENNReal.coe_ne_zero, Ne, Real.toNNReal_eq_zero, not_le] at h1
  exact h1

/-- **The node counter masked at the positive classes of a factor of nonzero normaliser is not
refused**. -/
theorem keepAccepting_positiveClasses_not_isConstrainRefused {s : V}
    (μ : Measure (G.Derivation s)) (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hZ : ClassInvariantLaw.classNormalizer μ
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) :
    ¬ ((G.nodeCounter J).keepAccepting (positiveClasses J f)).IsConstrainRefused s := by
  obtain ⟨τ, hτ⟩ := exists_factor_pos_of_classNormalizer_ne_zero μ J hZ
  have hk : (sizeClass J τ : ℕ) + 1 = min (DerivationLaw.nodeCount τ) J :=
    sizeClass_val_add_one J (Nat.one_le_iff_ne_zero.2 (BranchingGap.nodeCount_ne_zero τ))
  refine fun hr => (((G.nodeCounter J).keepAccepting (positiveClasses J f)).isConstrainRefused_iff
    s).1 hr ⟨τ, sizeClass J τ, ?_, ?_⟩
  · rw [TreeAutomaton.keepAccepting_accepting, nodeCounter_accepting, Finset.univ_inter,
      mem_positiveClasses, hk]
    exact hτ
  · rw [TreeAutomaton.evalState_keepAccepting]
    exact nodeCounter_evalState J τ

/-- **The masked counter skeleton is preconditioned at its start and productive**, at
the positive classes of a factor of nonzero normaliser. -/
theorem maskedCounterSkeleton_isPreconditioned_productive {s : V}
    (μ : Measure (G.Derivation s)) (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hZ : ClassInvariantLaw.classNormalizer μ
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) :
    (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused μ J hZ)).IsPreconditioned
        (G.maskedCounterStart s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused μ J hZ)) ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused μ J hZ)).Productive :=
  ((((G.nodeCounter J).keepAccepting (positiveClasses J f)).constrained_admissible s).2
    (keepAccepting_positiveClasses_not_isConstrainRefused μ J hZ)).1

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)
include hP hsub hpos

/-- **The law of a class factor positive on the classes is proper, strictly positive and
subcritical** on the counter skeleton, at a start with a derivation, for a proper, strictly
positive, subcritical `P`. -/
theorem counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw {s : V} (hs : G.IsProductive s)
    (J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ k : Fin J, 0 < f ((k : ℕ) + 1)) :
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).IsProperLaw
        (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).IsPositiveLaw
        (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f) ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).IsSubcriticalLaw
        (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f) := by
  have hr := nodeCounter_not_isConstrainRefused hs J
  have hf' : ∀ q ∈ (G.nodeCounter J).accepting,
      0 < (fun k : Fin J => f ((k : ℕ) + 1)) q := fun q _ => hf q
  exact ⟨(G.nodeCounter J).isProperLaw_startRowLaw_rootStateStartRow hP hsub hpos hr hf',
    (G.nodeCounter J).isPositiveLaw_startRowLaw_rootStateStartRow hP hsub hpos hr hf',
    (G.nodeCounter J).isSubcriticalLaw_startRowLaw_rootStateStartRow hP hsub hpos hr hf'⟩

/-- **The law of a nonnegative class factor of nonzero normaliser is proper, strictly positive and
subcritical** on the counter skeleton masked at the factor's positive classes. Here the base law `P`
is proper, strictly positive and subcritical, and the normaliser is read under it. -/
theorem maskedCounterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw {s : V} (J : ℕ) [NeZero J]
    {f : ℕ → ℝ}
    (hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
      (fun c => (f c.toNat).toNNReal) ≠ 0) :
    (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsProperLaw
        (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsPositiveLaw
        (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsSubcriticalLaw
        (G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) := by
  have hr := keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ
  have hf' : ∀ q ∈ ((G.nodeCounter J).keepAccepting (positiveClasses J f)).accepting,
      0 < (fun k : Fin J => f ((k : ℕ) + 1)) q := by
    intro q hq
    rw [TreeAutomaton.keepAccepting_accepting, nodeCounter_accepting, Finset.univ_inter,
      mem_positiveClasses] at hq
    exact hq
  exact ⟨((G.nodeCounter J).keepAccepting
      (positiveClasses J f)).isProperLaw_startRowLaw_rootStateStartRow hP hsub hpos hr hf',
    ((G.nodeCounter J).keepAccepting
      (positiveClasses J f)).isPositiveLaw_startRowLaw_rootStateStartRow hP hsub hpos hr hf',
    ((G.nodeCounter J).keepAccepting
      (positiveClasses J f)).isSubcriticalLaw_startRowLaw_rootStateStartRow hP hsub hpos hr hf'⟩

/-- **The rows of a class factor carry, through forgetting, the likelihood of the law of the
factor**: a derivation of the constrained grammar of the node counter forgotten to `τ` has the
likelihood `Q_f{τ}` of `τ` under the law of the factor on the truncated sizes, for a nonnegative
factor. Here `P` is proper, strictly positive and subcritical, and the counter is not refused at
`s`. -/
theorem prob_counterRows_of_constrainedForget (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    {τ' : (G.counterSkeleton s J hs).Derivation (G.counterStart s J hs)} {τ : G.Derivation s}
    (h : (G.nodeCounter J).constrainedForget s hs τ' = some τ) :
    τ'.prob (G.counterRows s J hs P f) =
      (ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal) {τ}).toReal := by
  obtain ⟨q, hq, hprob⟩ :=
    (G.nodeCounter J).prob_startRowRows_rootStateStartRow_of_constrainedForget
      hP hsub hpos s hs (fun k => f ((k : ℕ) + 1)) h
  rw [toReal_factorLaw_singleton hP hsub hpos s J hf τ,
    (nodeCounter_evalState_eq_some_iff J τ q.1).1 hq]
  exact hprob

/-- **The masked rows of a class factor carry, through forgetting, the likelihood of the law of the
factor**, for a nonnegative factor: a derivation of the constrained grammar of the node counter
masked at the positive classes, forgotten to `τ`, has the likelihood `Q_f{τ}`. Here `P` is proper,
strictly positive and subcritical, and the masked counter is not refused at `s`. -/
theorem prob_maskedRows_of_constrainedForget (s : V) (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hs : ¬ ((G.nodeCounter J).keepAccepting (positiveClasses J f)).IsConstrainRefused s)
    {τ' : (((G.nodeCounter J).keepAccepting (positiveClasses J f)).constrainedGrammar
      s hs).Derivation (((G.nodeCounter J).keepAccepting (positiveClasses J f)).constrainedStart
        s hs)} {τ : G.Derivation s}
    (h : ((G.nodeCounter J).keepAccepting (positiveClasses J f)).constrainedForget s hs τ' =
      some τ) :
    τ'.prob (((G.nodeCounter J).keepAccepting (positiveClasses J f)).startRowRows s hs P
        (((G.nodeCounter J).keepAccepting (positiveClasses J f)).rootStateStartRow s P
          fun k => f ((k : ℕ) + 1))) =
      (ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal) {τ}).toReal := by
  obtain ⟨q, hq, hprob⟩ := ((G.nodeCounter J).keepAccepting
    (positiveClasses J f)).prob_startRowRows_rootStateStartRow_of_constrainedForget
      hP hsub hpos s hs (fun k => f ((k : ℕ) + 1)) h
  rw [TreeAutomaton.evalState_keepAccepting] at hq
  rw [toReal_factorLaw_singleton hP hsub hpos s J hf τ,
    (nodeCounter_evalState_eq_some_iff J τ q.1).1 hq, hprob]
  congr 1
  rw [TreeAutomaton.keepAccepting_accepting, nodeCounter_accepting, Finset.univ_inter]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  rw [mem_positiveClasses, not_lt] at hk
  rw [le_antisymm hk (hf _), mul_zero]

end CounterLaw

/-! ### Derivations of a preconditioned skeleton -/

section Precondition

variable {W : Type*} [Fintype W] (H : Skeleton W) (r : W)

/-- **The likelihood of a derivation of the preconditioned skeleton** is the likelihood of the
derivation it reads in the skeleton, under the restricted rows. -/
theorem prob_preconditionCoarsening_forget (Q : H.ProdFun)
    {R : {R : W // R ∈ H.reachSet r}} (t : (H.precondition r).Derivation R) :
    ((H.preconditionCoarsening r).forget R t).prob Q = t.prob (H.restrictProdFun r Q) := by
  rw [Derivation.prob_eq, Derivation.prob_eq, GrammarCoarsening.Coarsening.uses_forget,
    Multiset.map_map]
  rfl

/-- **The accumulated statistic of a derivation of the preconditioned skeleton** is that of the
derivation it reads in the skeleton, under the restricted production function. -/
theorem pathStat_preconditionCoarsening_forget (γ : H.ProdFun)
    {R : {R : W // R ∈ H.reachSet r}} (t : (H.precondition r).Derivation R) :
    ((H.preconditionCoarsening r).forget R t).pathStat γ = t.pathStat (H.restrictProdFun r γ) := by
  rw [Derivation.pathStat_eq, Derivation.pathStat_eq, GrammarCoarsening.Coarsening.uses_forget,
    Multiset.map_map]
  rfl

/-- **Reading a derivation of the preconditioned skeleton in the skeleton is a bijection** onto
the derivations from the same rule. -/
theorem bijective_preconditionCoarsening_forget (R : {R : W // R ∈ H.reachSet r}) :
    Function.Bijective ((H.preconditionCoarsening r).forget R) :=
  (H.preconditionCoarsening r).forget_bijective
    (fun _ => ⟨fun _ _ h => h, fun p => ⟨p, rfl⟩⟩) R

end Precondition

/-! ### Forgetting the states below a copy -/

namespace TreeAutomaton

section CopyForget

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **Forgetting the states of a derivation from a copy** of the constrained grammar (formed under
the proof `hs` that the constraint is not refused): read it in the product skeleton with a fresh
start, below the fresh start in the replicating duplication, and send every copy `⟨R, q⟩` to `R`
and every replicated production to its production. It is always `some` (`copyForget_isSome`). -/
noncomputable def copyForget (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {x : Σ _ : V, Q} (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩) :
    Option (G.Derivation x.1) :=
  some ((ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x
    ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget (stateTarget s)
      (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget ⟨some x, h⟩ t) x rfl))

/-- **The stages of forgetting the states below a copy**: a derivation from the copy is forgotten to
`τ` exactly when reading it in the product skeleton with a fresh start, then below the fresh start
in the replicating duplication, then along the replication, gives `τ`. Here the automaton is not
refused at the start `s`. -/
theorem copyForget_eq_some_iff (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {x : Σ _ : V, Q} (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩)
    (τ : G.Derivation x.1) :
    𝒜.copyForget s hs h t = some τ ↔
      ∃ t₂ ρ, ((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget ⟨some x, h⟩ t = t₂ ∧
        (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
          (stateTarget s) t₂ x rfl = ρ ∧
        (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ = τ := by
  constructor
  · intro hc
    exact ⟨_, _, rfl, rfl, Option.some_injective _ hc⟩
  · rintro ⟨t₂, ρ, rfl, rfl, rfl⟩
    rfl

/-- Below a copy, the derivation read below the fresh start applies only transitions. -/
private theorem transitions_copyForget (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    {x : Σ _ : V, Q} (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩) :
    ∀ u ∈ ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
        (stateTarget s) (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s)
          none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget ⟨some x, h⟩ t)
        x rfl).uses,
      u.2 ∈ 𝒜.transitionMask u.1 := by
  have hkept : ∀ w ∈ (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget ⟨some x, h⟩ t).uses,
      w.2 ∈ 𝒜.constraintKept s w.1 := by
    have e := GrammarCoarsening.Coarsening.uses_forget
      ((productStart G Q s).restrictToKeptCoarsening
      (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) ⟨some x, h⟩ t
    intro w hw
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 ((congrArg (fun m => w ∈ m) e).mp hw)
    exact ((mem_keptProductiveMask _ _).1 v.2.2).1
  have h₁ := uses_addStartForget (stateTarget s)
    (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget ⟨some x, h⟩ t) x rfl
  intro u hu
  exact hkept ⟨some u.1, u.2⟩ ((congrArg (fun m => _ ∈ m) h₁).mpr (Multiset.mem_map_of_mem _ hu))

/-- **Forgetting below a copy is defined**, when the automaton is not refused at the start `s`. -/
theorem copyForget_isSome (s : V) (hrefuse : ¬ 𝒜.IsConstrainRefused s) {x : Σ _ : V, Q}
    (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse))
    (t : (𝒜.constrainedGrammar s hrefuse).Derivation ⟨some x, h⟩) :
    ∃ τ, 𝒜.copyForget s _ h t = some τ :=
  ⟨_, rfl⟩

/-- **Forgetting below the copy `⟨R, q⟩` lands on a derivation evaluating to `q`**. Here the
automaton is not refused at the start `s`. -/
theorem evalState_of_copyForget (s : V) {x : Σ _ : V, Q}
    {hs : ¬ 𝒜.IsConstrainRefused s}
    {h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩}
    {τ : G.Derivation x.1} (hc : 𝒜.copyForget s hs h t = some τ) : 𝒜.evalState τ = some x.2 := by
  obtain ⟨t₂, ρ, rfl, rfl, rfl⟩ := (𝒜.copyForget_eq_some_iff s hs h t τ).1 hc
  exact 𝒜.evalState_forget_replicate x _ (𝒜.transitions_copyForget s hs h t)

/-- **Forgetting below a copy is injective**. Here the automaton is not refused at the start `s`. -/
theorem copyForget_injective (s : V) {x : Σ _ : V, Q}
    {hs : ¬ 𝒜.IsConstrainRefused s}
    {h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {t₁ t₂ : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩}
    {τ : G.Derivation x.1} (h₁ : 𝒜.copyForget s hs h t₁ = some τ)
    (h₂ : 𝒜.copyForget s hs h t₂ = some τ) : t₁ = t₂ := by
  obtain ⟨a₁, ρ₁, ha₁, hρ₁, hτ₁⟩ := (𝒜.copyForget_eq_some_iff s hs h t₁ τ).1 h₁
  obtain ⟨a₂, ρ₂, ha₂, hρ₂, hτ₂⟩ := (𝒜.copyForget_eq_some_iff s hs h t₂ τ).1 h₂
  subst ha₁ ha₂ hρ₁ hρ₂
  have hρ := 𝒜.forget_replicate_injective x _ _ (𝒜.transitions_copyForget s hs h t₁)
    (𝒜.transitions_copyForget s hs h t₂) (hτ₁.trans hτ₂.symm)
  have ha := (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget_injective
    (stateTarget s) _ _ x rfl hρ
  exact (productStart G Q s).injective_restrictToKeptCoarsening_forget (𝒜.constraintKept s) none
    _ _ ha

/-- **Every derivation evaluating to `q` is forgotten from a derivation from the copy `⟨R, q⟩`**,
when the copy is kept. Here the automaton is not refused at the start `s`. -/
theorem exists_copyForget_eq (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) {x : Σ _ : V, Q}
    (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (τ : G.Derivation x.1) (hτ : 𝒜.evalState τ = some x.2) :
    ∃ t, 𝒜.copyForget s hs h t = some τ := by
  obtain ⟨R, q⟩ := x
  obtain ⟨ρ, hρT, hρ⟩ := 𝒜.exists_forget_replicate_eq τ q hτ
  let τ₁ : (productStart G Q s).Derivation (some ⟨R, q⟩) :=
    (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartEmbed (stateTarget s) ρ
  have hback : (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget
      (stateTarget s) τ₁ ⟨R, q⟩ rfl = ρ :=
    (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartForget_addStartEmbed
      (stateTarget s) ρ
  have hK : ∀ u ∈ τ₁.uses, u.2 ∈ 𝒜.constraintKept s u.1 := by
    rw [uses_addStartForget (stateTarget s) τ₁ ⟨R, q⟩ rfl, hback]
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hu
    exact hρT w hw
  obtain ⟨t, ht⟩ := (productStart G Q s).exists_restrictToKeptCoarsening_forget_eq
    (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs) τ₁ h
    (isMaskProductive_and_uses_mem_keptProductiveMask (𝒜.constraintKept s) τ₁ hK).2
  exact ⟨t, (𝒜.copyForget_eq_some_iff s hs h t τ).2 ⟨τ₁, ρ, ht, hback, hρ⟩⟩

/-- **The productions applied below a copy, along forgetting**: a derivation from a copy forgotten
to `τ` applies, read in the product skeleton with a fresh start, the productions of a derivation `ρ`
of the replicating duplication that applies only transitions and is forgotten to `τ`. Here the
automaton is not refused at the start `s`. -/
theorem exists_uses_of_copyForget (s : V) {x : Σ _ : V, Q}
    {hs : ¬ 𝒜.IsConstrainRefused s}
    {h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩}
    {τ : G.Derivation x.1} (hc : 𝒜.copyForget s hs h t = some τ) :
    ∃ ρ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation x,
      (t.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ y, (productStart G Q s).Production y)) =
        ρ.uses.map (fun u => ⟨some u.1, u.2⟩) ∧
      (∀ u ∈ ρ.uses, u.2 ∈ 𝒜.transitionMask u.1) ∧
      (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget x ρ = τ := by
  obtain ⟨t₂, ρ, h₂, h₃, hτ⟩ := (𝒜.copyForget_eq_some_iff s hs h t τ).1 hc
  subst h₂ h₃
  refine ⟨_, ?_, 𝒜.transitions_copyForget s hs h t, hτ⟩
  have e₁ := GrammarCoarsening.Coarsening.uses_forget ((productStart G Q s).restrictToKeptCoarsening
    (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) ⟨some x, h⟩ t
  have e₂ := uses_addStartForget (stateTarget s)
    (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget ⟨some x, h⟩ t) x rfl
  exact e₁.symm.trans e₂

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)
include hP hsub hpos

/-- **Rows with a supplied start row give a derivation from a copy `⟨R, q⟩` the likelihood `P(τ) /
β(R, q)`** of its forgotten derivation `τ`: `P` conditioned on evaluating to `q`, whatever the start
row (the values of `ν` off the accepting states are not read). Here `P` is proper, strictly positive
and subcritical, and the automaton is not refused at the start `s`. -/
theorem prob_startRowLaw_mul_of_copyForget (s : V) (ν : Q → ℝ)
    {x : Σ _ : V, Q} {hs : ¬ 𝒜.IsConstrainRefused s}
    {h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩}
    {τ : G.Derivation x.1} (hc : 𝒜.copyForget s hs h t = some τ) :
    t.prob (𝒜.startRowRows s hs P ν) * 𝒜.evalProb P x.1 x.2 = τ.prob P := by
  obtain ⟨ρ, h₁, -, hτ⟩ := 𝒜.exists_uses_of_copyForget s hc
  have hβ : ∀ u ∈ ρ.uses, 𝒜.evalProb P u.1.1 u.1.2 ≠ 0 := by
    intro u hu
    have hw' : (⟨some u.1, u.2⟩ : Σ y, (productStart G Q s).Production y) ∈
        t.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ y, (productStart G Q s).Production y) := by
      rw [h₁]
      exact Multiset.mem_map_of_mem _ hu
    obtain ⟨v, -, hvw⟩ := Multiset.mem_map.1 hw'
    have hv1 : v.1.1 = some u.1 := congrArg Sigma.fst hvw
    have hmem := v.1.2
    rw [hv1] at hmem
    exact (𝒜.evalProb_pos_of_mem_keptReachSet hP hsub hs hpos hmem).ne'
  have e₁ : t.prob (𝒜.startRowRows s hs P ν) =
      ρ.prob (replicateCondRows P (𝒜.evalProb P)) := by
    rw [Derivation.prob_eq, Derivation.prob_eq]
    have : (t.uses.map fun u => 𝒜.startRowRows s hs P ν u.1 u.2) =
        ((t.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ y, (productStart G Q s).Production y)).map
          fun v => 𝒜.startRowRawRows s P ν v.1 v.2) := by
      rw [Multiset.map_map]
      rfl
    rw [this, h₁, Multiset.map_map]
    rfl
  rw [e₁, prob_replicate_mul P (𝒜.evalProb P) x ρ hβ, hτ]
  rfl

omit hP hsub hpos in
/-- **The lifted charge accumulated below a copy is the charge accumulated by the forgotten
derivation**, at every start value of the lifted charge. Here the automaton is not refused at the
start `s`. -/
theorem pathStat_liftedCharge_of_copyForget (s : V) (γ : G.ProdFun) (γ₀ : ℝ)
    {x : Σ _ : V, Q} {hs : ¬ 𝒜.IsConstrainRefused s}
    {h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}
    {t : (𝒜.constrainedGrammar s hs).Derivation ⟨some x, h⟩}
    {τ : G.Derivation x.1} (hc : 𝒜.copyForget s hs h t = some τ) :
    t.pathStat (𝒜.liftedCharge s hs γ γ₀) = τ.pathStat γ := by
  obtain ⟨ρ, h₁, -, hτ⟩ := 𝒜.exists_uses_of_copyForget s hc
  have e : τ.uses = ρ.uses.map (ReplicatingDuplication.replicateCoarsening G fun _ => Q).imgProd :=
    (congrArg Derivation.uses hτ.symm).trans
      (GrammarCoarsening.Coarsening.uses_forget _ x ρ)
  rw [Derivation.pathStat_eq, Derivation.pathStat_eq, e, Multiset.map_map]
  have : (t.uses.map fun u => 𝒜.liftedCharge s hs γ γ₀ u.1 u.2) =
      ((t.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ y, (productStart G Q s).Production y)).map
        fun v => (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
          (stateTarget s) (fun y e => γ y.1 e.1) (fun _ => γ₀) v.1 v.2) := by
    rw [Multiset.map_map]
    rfl
  rw [this, h₁, Multiset.map_map]
  rfl

/-- **The expected lifted charge below a copy `⟨R, q⟩`** under rows with a supplied start row is the
expected charge accumulated under `P` from `R` on the event that the derivation evaluates to `q`,
divided by the probability `β(R, q)` of that event: the expected charge of `P` conditioned on the
state (the values of the start row `ν` off the accepting states are not read). Here `P` is proper,
strictly positive and subcritical, the rows with the supplied start row are proper and subcritical,
the automaton is not refused at the start `s`, and the charge `γ` and the start value `γ₀` are
nonnegative. -/
theorem lintegral_accumulatedCharge_liftedCharge_copy (s : V)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) (ν : Q → ℝ)
    (hQ : (𝒜.constrainedGrammar s hrefuse).IsProperLaw (𝒜.startRowRows s hrefuse P ν))
    (hQsub : (𝒜.constrainedGrammar s hrefuse).IsSubcriticalLaw (𝒜.startRowRows s hrefuse P ν))
    {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) {x : Σ _ : V, Q}
    (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse)) :
    ∫⁻ t, (𝒜.constrainedGrammar s hrefuse).accumulatedCharge
        (𝒜.liftedCharge s hrefuse γ γ₀) ⟨some x, h⟩ t
        ∂((𝒜.constrainedGrammar s hrefuse).derivationMeasure
          (𝒜.startRowRows s hrefuse P ν) hQ ⟨some x, h⟩) =
      (∫⁻ τ in {τ : G.Derivation x.1 | 𝒜.evalState τ = some x.2},
          G.accumulatedCharge γ x.1 τ ∂(G.derivationMeasure P hP x.1)) /
        ENNReal.ofReal (𝒜.evalProb P x.1 x.2) := by
  have hβ := 𝒜.evalProb_pos_of_mem_keptReachSet hP hsub hrefuse hpos h
  have hγ' : ∀ R p, 0 ≤ 𝒜.liftedCharge s hrefuse γ γ₀ R p := by
    rintro ⟨y, hy⟩ e
    cases y with
    | none => exact hγ₀
    | some y => exact hγ _ _
  have hsome : ∀ t, (𝒜.copyForget s hrefuse h t).isSome := fun t =>
    Option.isSome_iff_exists.2 (𝒜.copyForget_isSome s hrefuse h t)
  set Φ : (𝒜.constrainedGrammar s hrefuse).Derivation ⟨some x, h⟩ →
      G.Derivation x.1 := fun t => (𝒜.copyForget s hrefuse h t).get (hsome t) with hΦdef
  have hΦ : ∀ t, 𝒜.copyForget s hrefuse h t = some (Φ t) := fun t => (Option.some_get _).symm
  have hΦinj : Function.Injective Φ := fun t₁ t₂ he =>
    𝒜.copyForget_injective s (hΦ t₁) (he ▸ hΦ t₂)
  set E := {τ : G.Derivation x.1 | 𝒜.evalState τ = some x.2} with hE
  let g : G.Derivation x.1 → ℝ≥0∞ := E.indicator fun τ =>
    ENNReal.ofReal (τ.pathStat γ) * ENNReal.ofReal (τ.prob P / 𝒜.evalProb P x.1 x.2)
  have hleft : ∀ t, (𝒜.constrainedGrammar s hrefuse).accumulatedCharge
      (𝒜.liftedCharge s hrefuse γ γ₀) ⟨some x, h⟩ t *
        (𝒜.constrainedGrammar s hrefuse).derivationMeasure
          (𝒜.startRowRows s hrefuse P ν) hQ ⟨some x, h⟩ {t} = g (Φ t) := by
    intro t
    have hE' : Φ t ∈ E := 𝒜.evalState_of_copyForget s (hΦ t)
    have hp := 𝒜.prob_startRowLaw_mul_of_copyForget hP hsub hpos s ν (hΦ t)
    rw [accumulatedCharge_eq_ofReal_pathStat _ hγ',
      RootConditioning.derivationMeasure_singleton _ hQ hQsub,
      𝒜.pathStat_liftedCharge_of_copyForget s γ γ₀ (hΦ t)]
    simp only [g, Set.indicator_of_mem hE']
    rw [← hp, mul_div_cancel_right₀ _ hβ.ne']
  rw [lintegral_countable']
  simp only [hleft]
  rw [hΦinj.tsum_eq fun τ hτ => ?_]
  · rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_countable',
      ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    by_cases hτ : τ ∈ E
    · simp only [g, Set.indicator_of_mem hτ]
      rw [RootConditioning.derivationMeasure_singleton _ hP hsub,
        accumulatedCharge_eq_ofReal_pathStat _ hγ, ENNReal.ofReal_div_of_pos hβ,
        ENNReal.div_eq_inv_mul]
      ring
    · simp only [g, Set.indicator_of_notMem hτ, zero_mul, mul_zero]
  · by_cases hτE : τ ∈ E
    · obtain ⟨t, ht⟩ := 𝒜.exists_copyForget_eq s hrefuse h τ hτE
      exact ⟨t, Option.some_injective _ ((hΦ t).symm.trans ht)⟩
    · exact absurd (Set.indicator_of_notMem hτE _) hτ

end CopyForget

end TreeAutomaton

/-! ### The derivations of the counter skeleton -/

section CounterDerivations

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)
include hP hsub hpos

/-- **The derivations of the counter skeleton from its start are the derivations of `G` from `s`,
with the likelihoods of the law of the factor**: a bijection `Ψ` from the derivations of the counter
skeleton from its fresh start onto the derivations of `G` from `s` (forgetting the counter), along
which the law of a nonnegative class factor on the counter skeleton gives every derivation the
likelihood `Q_f{Ψ t}` of its image under the law of the factor on the truncated sizes. Here `P` is
proper, strictly positive and subcritical, and the start `s` is productive. -/
theorem exists_bijective_counterStart {s : V} (hs : G.IsProductive s) (J : ℕ) [NeZero J]
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∃ Ψ : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).Derivation
        (G.counterStart s J (nodeCounter_not_isConstrainRefused hs J)) → G.Derivation s,
      Function.Bijective Ψ ∧
        ∀ t, t.prob (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f) =
        (ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
          (fun c => (f c.toNat).toNNReal) {Ψ t}).toReal := by
  have hr := nodeCounter_not_isConstrainRefused hs J
  have hs' := nodeCounter_not_isConstrainRefused hs J
  have hsome : ∀ t : (G.counterSkeleton s J hs').Derivation (G.counterStart s J hs'),
      ((G.nodeCounter J).constrainedForget s hs' t).isSome := fun t => by
    obtain ⟨τ, hτ, -⟩ := (G.nodeCounter J).constrainedForget_isSome s hr t
    exact Option.isSome_iff_exists.2 ⟨τ, hτ⟩
  refine ⟨fun t => ((G.nodeCounter J).constrainedForget s hs' t).get (hsome t),
    ⟨fun t₁ t₂ he => ?_, fun τ => ?_⟩, fun t => ?_⟩
  · exact (G.nodeCounter J).constrainedForget_injective s hs'
      ((Option.some_get (hsome t₁)).symm.trans (congrArg some he))
      (Option.some_get (hsome t₂)).symm
  · obtain ⟨τ', hτ'⟩ := (G.nodeCounter J).exists_constrainedForget_eq s τ
      (nodeCounter_isAcceptedBy J τ)
    exact ⟨τ', Option.some_injective _ ((Option.some_get (hsome τ')).trans hτ')⟩
  · exact prob_counterRows_of_constrainedForget hP hsub hpos s J hs' hf
      (Option.some_get (hsome t)).symm

/-- **The counting function of the law of a class factor on the counter skeleton, from its start, is
the counting function of the law of the factor** on the derivations of `G` from `s`, for a
nonnegative factor. Here `P` is proper, strictly positive and subcritical, and the start `s` is
productive. -/
theorem countingFunction_counterLaw {s : V} (hs : G.IsProductive s) (J : ℕ) [NeZero J]
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).countingFunction
        (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f)
        (G.counterStart s J (nodeCounter_not_isConstrainRefused hs J)) =
      StageClock.lawCountingFunction (ClassInvariantLaw.factorLaw
        (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal)) := by
  obtain ⟨Ψ, hΨ, hprob⟩ := exists_bijective_counterStart hP hsub hpos hs J hf
  funext x
  rw [countingFunction_eq, StageClock.lawCountingFunction_eq, ProbabilityTheory.Occupancy.nu,
    ProbabilityTheory.Occupancy.nu]
  have hset : ProbabilityTheory.Occupancy.heavySet
      (fun t => t.prob (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f)) x =
      Ψ ⁻¹' ProbabilityTheory.Occupancy.heavySet (fun τ => (ClassInvariantLaw.factorLaw
        (G.derivationMeasure P hP s)
        (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
        (fun c => (f c.toNat).toNNReal) {τ}).toReal) x := by
    ext t
    simp only [ProbabilityTheory.Occupancy.mem_heavySet_iff, Set.mem_preimage, hprob]
  rw [hset, Set.ncard_preimage_of_injective_subset_range hΨ.1 (by
    rw [hΨ.2.range_eq]; exact Set.subset_univ _)]

/-- **The expected lifted charge at a copy of the counter skeleton below the saturated class is the
expected charge of `P` given the exact size**: at the copy `(R, k)` with `k + 1 < J`, under the law
of a positive class factor and the charge lifted by copying, the law's expected charge is
`𝔼_P[charge; |τ| = k + 1] / P(|τ| = k + 1)` from `R`, whatever the factor, the start value and the
bound. Here `s` is productive, `P` is proper, strictly positive and subcritical, `γ` is a positive
charge and the start value `γ₀` is positive. -/
theorem expectedCharge_counterLaw_copy {s : V} (hs : G.IsProductive s) (J : ℕ) [NeZero J]
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {f : ℕ → ℝ}
    (hf : ∀ k : Fin J, 0 < f ((k : ℕ) + 1)) (x : Σ _ : V, Fin J)
    (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused
        (nodeCounter_not_isConstrainRefused hs J)))
    (hx : (x.2 : ℕ) + 1 < J) :
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hs J)).expectedCharge
        ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused hs J) γ γ₀)
        (G.counterLaw s J (nodeCounter_not_isConstrainRefused hs J) P f) ⟨some x, h⟩ =
      (∫⁻ τ in {τ : G.Derivation x.1 | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1},
          G.accumulatedCharge γ x.1 τ ∂G.derivationMeasure P hP x.1).toReal /
        (G.derivationMeasure P hP x.1
          {τ | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1}).toReal := by
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hP hsub hpos hs J hf
  have hr := nodeCounter_not_isConstrainRefused hs J
  have hγ' := (G.nodeCounter J).isPositiveCharge_liftedCharge s
    (nodeCounter_not_isConstrainRefused hs J) hγ hγ₀
  have h1 := (G.counterSkeleton s J
    (nodeCounter_not_isConstrainRefused hs J)).lintegral_accumulatedCharge_eq_expectedCharge
    (fun R p => (hγ' R p).le) hQ hQsub ⟨some x, h⟩
  have h2 := (G.nodeCounter J).lintegral_accumulatedCharge_liftedCharge_copy hP hsub hpos s hr
    ((G.nodeCounter J).rootStateStartRow s P fun k => f ((k : ℕ) + 1)) hQ hQsub
    (fun R p => (hγ R p).le) hγ₀.le h
  have hE : {τ : G.Derivation x.1 | (G.nodeCounter J).evalState τ = some x.2} =
      {τ | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1} := by
    ext τ
    change (G.nodeCounter J).evalState τ = some x.2 ↔ _
    rw [nodeCounter_evalState_eq_some_iff J τ x.2]
    change _ ↔ DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1
    omega
  have hβ : ENNReal.ofReal ((G.nodeCounter J).evalProb P x.1 x.2) =
      G.derivationMeasure P hP x.1 {τ | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1} := by
    rw [nodeCounter_evalProb_eq J hP hsub x.1 x.2,
      ENNReal.ofReal_toReal (TreeAutomaton.derivationMeasure_ne_top hP _ _), ← hE]
    congr 1
    ext τ
    exact (nodeCounter_evalState_eq_some_iff J τ x.2).symm
  rw [← ENNReal.toReal_ofReal (ChargedChartBijection.expectedCharge_nonneg hγ' hQ.1 _), ← h1]
  refine (congrArg ENNReal.toReal h2).trans ?_
  rw [hE, hβ, ENNReal.toReal_div]

end CounterDerivations

open PricedGrammars.DerivationLaw ClassInvariantLaw in
/-- **The counter law's likelihoods through a base measure.** For a base measure `Pm` equal to the
derivation measure of `P` and a positive class factor `f`, a derivation of the counter skeleton
whose image under forgetting is `τ` has, under the rows of the counter law, the mass of `{τ}` in the
law of the factor on `Pm` over the classes truncated at `J`. Here `P` is proper, strictly positive
and subcritical, and the counter is not refused at `s`. -/
theorem prob_counterRows_eq_factorLaw_of_measure {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : MeasureTheory.ProbabilityMeasure (G.Derivation s))
    (hPm : (↑Pm : MeasureTheory.Measure (G.Derivation s)) = G.derivationMeasure P hPp s) (J : ℕ)
    [NeZero J] (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) {f : ℕ → ℝ}
    (hf : ∀ (n : ℕ), (0 : ℝ) < f n)
    (τ' : (G.counterSkeleton s J hs).Derivation (G.counterStart s J hs)) (τ : G.Derivation s) :
    (G.nodeCounter J).constrainedForget s hs τ' = Option.some τ
        → PricedGrammars.Skeleton.Derivation.prob
    (G.counterRows s J hs P f) τ' = ((ClassInvariantLaw.factorLaw (↑Pm : MeasureTheory.Measure
    (G.Derivation s)) (ClassInvariantLaw.truncatedSize
    PricedGrammars.DerivationLaw.nodeCount (↑J : ℕ∞)) fun c ↦ (f c.toNat).toNNReal : Set
    (G.Derivation s) → ENNReal) {τ}).toReal := by
  intro h
  rw [hPm]
  exact prob_counterRows_of_constrainedForget hPp hPsub hPpos s J hs (fun n => (hf n).le) h

/-- **The law of a size-class factor charges what the pricing output charges.** Let `G` be
admissible with start `s` at the charge `γ` and `P = G.chart γ m` its pricing output at a share
vector `m`. At a truncation `J ≥ 1` and a class factor `f > 0`, the law of the factor on the
truncated size classes charges every derivation `τ` with `φ(τ)·P{τ} ≠ 0`, for every statistic
`φ ≥ 0`. -/
theorem stage_factorLaw_singleton_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (J : ℕ) [NeZero J] (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∀ (φ : G.Derivation s → ℝ≥0∞) (τ : G.Derivation s),
        φ τ * G.derivationMeasure (G.chart γ m) hP s {τ} ≠ 0 →
          ClassInvariantLaw.factorLaw (G.derivationMeasure (G.chart γ m) hP s)
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) {τ} ≠ 0 := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  refine ⟨hP, fun φ τ h => ?_⟩
  rw [ClassInvariantLaw.factorLaw_singleton,
    classNormalizer_truncatedSize_eq hP hsub s J fun n => (hf n).le]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (mul_ne_zero (ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 (hf _)).ne')
      (right_ne_zero_of_mul h))

end Skeleton

end PricedGrammars
