/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.CounterLawDoors
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.ConstrainedGrammarSize

/-!
# The counter skeleton: its admissibility, its derivations, the pricing of a class factor, its rows

Let `G` be an admissible grammar (preconditioned at the start `s`, productive) and `J ≥ 1`. The
counter skeleton `G^J` is `G` constrained by the node counter saturating at `J`, preconditioned at
its fresh start. This file and the modules it builds on prove its theory:

* it is never refused and is admissible, at the charge lifted by copying and at the charge of every
  cost family holding the skeleton ticket; it has at most `J` copies of each rule, at most
  `J^{refs(p)}` copies of each production, and below the saturated class a copy references only
  lower classes;
* forgetting the counter is a bijection onto the derivations of `G` from `s`, adding one node and
  the fresh start charge, and the class of the start production's child is the saturated size;
* for a positive class factor, the law on `G^J` is proper, strictly positive and subcritical, its
  mean size is at most `max f / Z_f` times the base's, its derivations carry the likelihoods of the
  law of the factor, and it is the pricing of exactly one share vector at every positive charge of
  `G^J` and of its cut; for a nonnegative factor of nonzero normaliser, the same, its cut left
  aside, on the skeleton masked at the positive classes;
* below the start, the rows are the base's rows conditioned on the size class, the exact size below
  the saturated class, and the expected lifted charge there is the base's expected charge given the
  exact size.

## Main results

* `Skeleton.lintegral_nodeCount_factorLaw_le` — the mean size of the law of a class factor is
  at most `max_{1 ≤ n ≤ J} f_n / Z_f` times the base's.
* `Skeleton.counterLaw_copy_eq_of_lt` — below the saturated class, the rows below the start
  through exact sizes.
* `Skeleton.counterSkeleton_isAdmissibleGrammar_liftedCharge`,
  `Skeleton.counterSkeleton_isAdmissibleGrammar_of_hasSkeletonTickets` — the counter
  skeleton is admissible at the charge lifted by copying from an admissible charge of `G`, and at
  the charge of every cost family holding the skeleton ticket.
* `Skeleton.card_counterSkeleton_copies_le`,
  `Skeleton.sum_card_counterSkeleton_production_le` — at most `J` copies of each rule and
  `J^{refs(p)}` copies of each production.
* `Skeleton.exists_sizeClass_derivCharge_counterForget` — forgetting the counter reads the
  saturated size and adds the fresh start charge.
* `Skeleton.counterLaw_existsUnique_chart_eq`, `Skeleton.counterLaw_existsUnique_chart_eq_cutGraph`,
  `Skeleton.maskedCounterLaw_existsUnique_chart_eq` — the law of a class factor is the pricing of
  exactly one share vector at every positive charge: for a positive factor on the counter skeleton
  and on its cut, and for a nonnegative factor of nonzero normaliser on the masked skeleton.
* `Skeleton.maskedCounterLaw_theory_of_measure` — for a proper, strictly positive, subcritical base
  law `P` of derivation measure `Pm`, and a factor of nonzero normaliser under `Pm`, the masked
  counter law is proper, strictly positive and subcritical, carries the factor law's likelihoods
  where the factor is nonnegative, and is the pricing of exactly one share vector at every positive
  charge of the masked skeleton.

## Modeling decisions

* **Pricing coordinates.** The law of a class factor names a target; a generator draws it from the
  draw law of the node counter's conditional rows (`Skeleton.stage_drawLaw_theory`), and the
  unique share vector whose pricing output it is, at a positive charge of `G^J`, is its door share
  vector (`counterLaw_existsUnique_chart_eq`), not formed. No probability of `G` is
  edited.
* **The factor on the classes.** A factor `f : ℕ → ℝ` is read at the classes `1, …, J`; the law of
  the factor on the derivations of `G` is `ClassInvariantLaw.factorLaw` over the truncated
  sizes.
* **The fresh start charge is a function of the start production.** The forgetting identity carries
  a start value per accepting state; the lifted charge of a constant start value is an instance.

## Scope

Admissible grammars, and proper, strictly positive, subcritical base laws where laws enter. The
statements are read at every positive charge of the skeleton; nothing here chooses a factor.

## Tags

node counter, counter skeleton, constrained grammar, class factor, forgetting, share vector, size
class, expected charge
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The mean size of the law of a class factor -/

omit [DecidableEq V] in
/-- **The mean size of the law of a class factor on the truncated sizes is at most
`max_{1 ≤ n ≤ J} f_n / Z_f` times the mean size of the base**, `f` the factor and `Z_f` its
normaliser against the base (every derivation has size at least `1`, so its class lies in
`1, …, J`). -/
theorem lintegral_nodeCount_factorLaw_le {s : V} (μ : Measure (G.Derivation s))
    (J : ℕ) [NeZero J] (f : ℕ → ℝ) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂(ClassInvariantLaw.factorLaw μ
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
          (fun c => (f c.toNat).toNNReal)) ≤
      (⨆ n ∈ Finset.Icc 1 J, ENNReal.ofReal (f n)) /
          ClassInvariantLaw.classNormalizer μ
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
            (fun c => (f c.toNat).toNNReal) *
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂μ := by
  rw [ClassInvariantLaw.factorLaw_eq, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete]
  have hJ := NeZero.pos J
  have hg : ∀ τ : G.Derivation s, (((f (ClassInvariantLaw.truncatedSize
      DerivationLaw.nodeCount (J : ℕ∞) τ).toNat).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
        ⨆ n ∈ Finset.Icc 1 J, ENNReal.ofReal (f n) := by
    intro τ
    have h1 := Nat.one_le_iff_ne_zero.2 (BranchingGap.nodeCount_ne_zero τ)
    refine le_iSup₂_of_le (f := fun n (_ : n ∈ Finset.Icc 1 J) => ENNReal.ofReal (f n))
      (min (DerivationLaw.nodeCount τ) J) (Finset.mem_Icc.2 ⟨by omega, min_le_right _ _⟩)
      le_rfl
  calc _ ≤ (ClassInvariantLaw.classNormalizer μ
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞))
          (fun c => (f c.toNat).toNNReal))⁻¹ *
        ∫⁻ τ, (⨆ n ∈ Finset.Icc 1 J, ENNReal.ofReal (f n)) *
          (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂μ :=
        mul_le_mul_right (lintegral_mono fun τ => mul_le_mul_left (hg τ) _) _
    _ = _ := by
      rw [lintegral_const_mul _ Measurable.of_discrete, ENNReal.div_eq_inv_mul, mul_assoc]

/-! ### The rows below the start -/

omit [DecidableEq V] in
/-- Below the saturated class, the saturated size class is the exact size. -/
theorem setOf_min_nodeCount_eq_of_lt {R : V} (J k : ℕ) (hk : k + 1 < J) :
    {τ : G.Derivation R | min (DerivationLaw.nodeCount τ) J = k + 1} =
      {τ | DerivationLaw.nodeCount τ = k + 1} := by
  ext τ
  change min (DerivationLaw.nodeCount τ) J = k + 1 ↔ DerivationLaw.nodeCount τ = k + 1
  omega

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
include hP hsub

/-- **Below the saturated class the rows read the exact sizes**: at a copy of class `k + 1 < J`,
`P(p|R)·Π_i P_{S_i}(|τ| = k_i + 1) / P_R(|τ| = k + 1)`, the same at every bound above `k + 1`. Here
`P` is proper and subcritical, and the counter is not refused at `s`. -/
theorem counterLaw_copy_eq_of_lt (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (f : ℕ → ℝ)
    (x : Σ _ : V, Fin J)
    (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs))
    (e : (G.counterSkeleton s J hs).Production ⟨some x, h⟩) (hx : (x.2 : ℕ) + 1 < J) :
    G.counterLaw s J hs P f ⟨some x, h⟩ e =
      P x.1 e.1.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
        (G.derivationMeasure P hP y.1
          {τ | DerivationLaw.nodeCount τ = (e.1.2 y : ℕ) + 1}).toReal) /
        (G.derivationMeasure P hP x.1
          {τ | DerivationLaw.nodeCount τ = (x.2 : ℕ) + 1}).toReal := by
  rw [counterLaw_copy_eq_derivationMeasure hP hsub, setOf_min_nodeCount_eq_of_lt J _ hx]
  congr 2
  refine Finset.prod_congr rfl fun y _ => ?_
  have hy := counterSkeleton_child_lt s J hs x h e hx y
  rw [setOf_min_nodeCount_eq_of_lt J _ (by omega)]

end Skeleton

/-! ### The admissibility, the forgetting and the pricing of a class factor -/

namespace Skeleton

/-- **The counter skeleton is admissible at the charge lifted by copying**: for `G`
productive at `s`, `J ≥ 1`, a charge `γ` at which `G` is admissible from `s` and a positive start
value `γ₀`, the counter skeleton is admissible at its fresh start under the lifted charge. -/
theorem counterSkeleton_isAdmissibleGrammar_liftedCharge {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} (hGs : G.IsProductive s) (J : ℕ) [NeZero J]
    {γ : G.ProdFun} (hadmissible : G.IsAdmissibleGrammar s γ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).IsAdmissibleGrammar
      (G.counterStart s J (nodeCounter_not_isConstrainRefused hGs J))
      ((G.nodeCounter J).liftedCharge s (nodeCounter_not_isConstrainRefused hGs J) γ γ₀) := by
  obtain ⟨hadm, -⟩ := ((G.nodeCounter J).constrained_admissible s).2
    (nodeCounter_not_isConstrainRefused hGs J)
  exact IsAdmissibleGrammar.mk hadm.1 hadm.2
    ((isPositiveCharge_counterLiftedCharge s J (nodeCounter_not_isConstrainRefused hGs J)
      hadmissible hγ₀).isActiveCharge _)

/-- **The counter skeleton is admissible at the charge of every cost family holding the skeleton
ticket** (for `G` productive at `s` and `J ≥ 1`). -/
theorem counterSkeleton_isAdmissibleGrammar_of_hasSkeletonTickets {V : Type} [Fintype V]
    [DecidableEq V] {G : Skeleton V} {s : V} (hGs : G.IsProductive s)
    (J : ℕ) [NeZero J] (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.HasSkeletonTickets) :
    (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).IsAdmissibleGrammar
      (G.counterStart s J (nodeCounter_not_isConstrainRefused hGs J))
      ((𝓕.family _).charge
        (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J))) :=
  (((G.nodeCounter J).constrained_admissible s).2
    (nodeCounter_not_isConstrainRefused hGs J)).2 𝓕 h𝓕

open scoped Classical in
/-- **At most `J` rules of the counter skeleton lie over each rule of `G`.** Here the counter
saturating at `J` is not refused at the start `s`. -/
theorem card_counterSkeleton_copies_le {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (R : V) :
    Fintype.card
      {x : (G.nodeCounter J).ConstrainedRule s hs // ∃ k : Fin J, x.1 = some ⟨R, k⟩} ≤ J := by
  refine (Fintype.card_le_of_injective (fun x => Classical.choose x.2) ?_).trans
    (Fintype.card_fin J).le
  intro x y hxy
  have hx := Classical.choose_spec x.2
  have hy := Classical.choose_spec y.2
  simp only at hxy
  rw [hxy] at hx
  exact Subtype.ext (Subtype.ext (hx.trans hy.symm))

open scoped Classical in
/-- **At most `J^{refs(p)}` productions of the counter skeleton lie over each production `p` of
`G`**, summed over the surviving copies of the rule `R` of `p`, `refs(p)` the number of references
of `p`. Here the counter saturating at `J` is not refused at the start `s`. -/
theorem sum_card_counterSkeleton_production_le {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (R : V) (p : G.Production R) :
    ∑ k : {k : Fin J // some ⟨R, k⟩ ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
        ((G.nodeCounter J).constraintKept s) none
        ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs)},
      Fintype.card {e : ((G.nodeCounter J).constrainedGrammar s hs).Production
        ⟨some ⟨R, k.1⟩, k.2⟩ // e.1.1 = p} ≤ J ^ (∑ S : V, G.mult R p S) :=
  ((G.nodeCounter J).sum_card_constrainedGrammar_production_le s R hs p).trans_eq
    (by rw [Fintype.card_fin])

/-- **Forgetting the counter reads the saturated size and keeps the accumulated charge**: for a
grammar `G`, a derivation `τ'` of the constrained grammar forgotten onto `τ` starts at the accepting
state `q` that `τ` evaluates to, with `min(|τ|, J) = q + 1`, and under the charge carried by copying
its accumulated charge is the fresh start value at `q` plus that of `τ`. This holds for all fresh
start values `γ₀`. Here the counter saturating at `J` is not refused at the start `s`. -/
theorem exists_sizeClass_derivCharge_counterForget {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {J : ℕ} [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (γ : G.ProdFun)
    {τ' : ((G.nodeCounter J).constrainedGrammar s hs).Derivation
      ((G.nodeCounter J).constrainedStart s hs)} {τ : G.Derivation s}
    (hf : (G.nodeCounter J).constrainedForget s hs τ' = some τ) :
    ∃ q : {q : Fin J // q ∈ (G.nodeCounter J).accepting},
      (G.nodeCounter J).evalState τ = some q.1 ∧
      min (DerivationLaw.nodeCount τ) J = (q.1 : ℕ) + 1 ∧
      ∀ γ₀ : Fin J → ℝ,
        BlockLift.derivCharge ((G.nodeCounter J).constrainedCharge s hs γ γ₀) τ' =
          γ₀ q.1 + BlockLift.derivCharge γ τ := by
  refine ⟨⟨sizeClass J τ, Finset.mem_univ _⟩, nodeCounter_evalState J τ,
    (sizeClass_val_add_one J (Nat.one_le_iff_ne_zero.2
      (BranchingGap.nodeCount_ne_zero τ))).symm, fun γ₀ => ?_⟩
  obtain ⟨q, hq, hw⟩ :=
    (G.nodeCounter J).exists_evalState_derivCharge_constrainedForget s hs γ hf γ₀
  have hqe : q = ⟨sizeClass J τ, Finset.mem_univ _⟩ :=
    Subtype.ext (Option.some_injective _ (hq.symm.trans (nodeCounter_evalState J τ)))
  rw [hw, hqe]

/-- **The law of a positive class factor is the pricing of exactly one share vector on the
counter skeleton**: for a proper, strictly positive, subcritical base law on `G`
productive at `s`, a positive factor and every positive charge of the counter skeleton. -/
theorem counterLaw_existsUnique_chart_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hPpos : G.IsPositiveLaw P)
    (hGs : G.IsProductive s) (J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    {γ' : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).ProdFun}
    (hγ' : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).IsPositiveCharge
      γ') :
    ∃! w : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).ProdFun,
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).IsShareVector w ∧
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J)).chart γ' w =
        G.counterLaw s J (nodeCounter_not_isConstrainRefused hGs J) P f := by
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos hGs J
      (fun _ => hf _)
  have hadm := counterSkeleton_isPreconditioned_productive hGs J
  exact existsUnique_chart_eq_of_isSubcriticalLaw hadm.2 hQ hQpos hQsub hγ'

/-- **The law of a positive class factor is the pricing of exactly one share vector on the cut of
the counter skeleton**, at every positive charge of the cut . Here `s` is productive, and `P` is
proper, strictly positive and subcritical. -/
theorem counterLaw_existsUnique_chart_eq_cutGraph {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hPpos : G.IsPositiveLaw P)
    (hGs : G.IsProductive s) (J : ℕ) [NeZero J] {f : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    {γcut : (Condensation.cutGraph
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J))).ProdFun}
    (hγcut : (Condensation.cutGraph
      (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J))).IsPositiveCharge
        γcut) :
    ∃! w : (Condensation.cutGraph
        (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J))).ProdFun,
      (Condensation.cutGraph
        (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J))).IsShareVector w ∧
      (Condensation.cutGraph
        (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused hGs J))).chart γcut w =
        G.counterLaw s J (nodeCounter_not_isConstrainRefused hGs J) P f := by
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos hGs J
      (fun _ => hf _)
  have hadm := counterSkeleton_isPreconditioned_productive hGs J
  have hb := bijOn_chart_cutGraph _ hadm.2 hγcut
  obtain ⟨w, hw, hwQ⟩ := hb.surjOn ⟨hQ, hQpos, hQsub⟩
  exact ⟨w, ⟨hw, hwQ⟩, fun w' hw' => hb.injOn hw'.1 hw (hw'.2.trans hwQ.symm)⟩

/-- **The law of a nonnegative class factor of nonzero normaliser is the pricing of exactly one
share vector on the counter skeleton masked at the factor's positive classes**, at every positive
charge of the masked skeleton (proper, strictly positive, subcritical base law). -/
theorem maskedCounterLaw_existsUnique_chart_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hPpos : G.IsPositiveLaw P)
    (J : ℕ) [NeZero J] {f : ℕ → ℝ}
    (hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hPp s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
      (fun c => (f c.toNat).toNNReal) ≠ 0)
    {γ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
      (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun}
    (hγ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
      (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsPositiveCharge γ') :
    ∃! w : (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun,
      (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsShareVector w ∧
      (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).chart γ' w =
        G.maskedCounterLaw s J (positiveClasses J f)
          (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f := by
  obtain ⟨hQ, hQpos, hQsub⟩ :=
    maskedCounterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos J hZ
  have hadm := maskedCounterSkeleton_isPreconditioned_productive _ J hZ
  exact existsUnique_chart_eq_of_isSubcriticalLaw hadm.2 hQ hQpos hQsub hγ'

section

open PricedGrammars.DerivationLaw ClassInvariantLaw

/-- **The masked counter law through a base measure.** For a base measure `Pm` equal to the
derivation measure of `P` and a class factor `f` whose normaliser under `Pm` is nonzero, the law of
`f` on the counter skeleton masked at the start to the positive classes of `f` is proper, strictly
positive and subcritical; where `f` is nonnegative, a derivation of the masked constrained grammar
whose image under forgetting is `τ` has, under the start-row rows, the mass of `{τ}` in the law of
the factor on `Pm`; and at every positive charge of the masked skeleton the law is the pricing of
exactly one share vector. Here `P` is proper, strictly positive and subcritical. -/
theorem maskedCounterLaw_theory_of_measure {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) (J : ℕ) [NeZero J] :
    ∀ (f : ℕ → ℝ)
      (hZ : ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s))
          (truncatedSize nodeCount J) (fun c => (f c.toNat).toNNReal) ≠ 0),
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
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f) ∧
      ((∀ n, 0 ≤ f n) → ∀ (τ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).Derivation
            (G.maskedCounterStart s J (positiveClasses J f)
              (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)))
        (τ : G.Derivation s),
        ((G.nodeCounter J).keepAccepting (positiveClasses J f)).constrainedForget s
            (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) τ' = some τ →
          τ'.prob (((G.nodeCounter J).keepAccepting (positiveClasses J f)).startRowRows s
              (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P
              (((G.nodeCounter J).keepAccepting (positiveClasses J f)).rootStateStartRow s P
                fun k => f ((k : ℕ) + 1))) =
            (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (truncatedSize nodeCount J) (fun c => (f c.toNat).toNNReal) {τ}).toReal) ∧
      ∀ γ' : (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun,
        (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsPositiveCharge γ' →
        ∃! w : (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).ProdFun,
          (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).IsShareVector w ∧
          (G.maskedCounterSkeleton s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ)).chart γ' w =
            G.maskedCounterLaw s J (positiveClasses J f)
        (keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ) P f := by
  intro f hZ
  have hZ' := hZ
  rw [hPm] at hZ'
  obtain ⟨h1, h2, h3⟩ :=
    maskedCounterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hPp hPsub hPpos J hZ'
  refine ⟨h1, h2, h3, fun hf _ _ h => ?_, fun _ hγ' =>
    maskedCounterLaw_existsUnique_chart_eq hPp hPsub hPpos J hZ' hγ'⟩
  rw [prob_maskedRows_of_constrainedForget hPp hPsub hPpos s J hf _ h, hPm]

end

end Skeleton

end PricedGrammars
