/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableSizeLevelWitness
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.EnumeratedOfComputablePresentation
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Countable.Lumping
import PricedGrammars.Countable.QuestionLevels

/-!
# Finite expected size where a production has probability zero: the third level

Infinitely many copies of the spine with loops, each with the law of its own event sequence, and at
every rule of the `n`-th copy one production more, which passes to the first rule of the next copy
and has probability zero. The start, the first rule of the first copy, reaches every rule, by the
productions of probability zero. The expected size is finite at every rule exactly when every copy
has finitely many events, which is `Π⁰₃`-complete: for finiteness at every rule to be finiteness at
the start, that the start reaches every rule is not enough, and the law must be strictly positive.

## Main definitions

* `CountableSkeleton.SpineLoopWitness.zeroPass` — the copies with the passes between them.
* `CountableSkeleton.SpineLoopWitness.zeroPassLaw` — its law, zero at the passes between copies.
* `CountableSkeleton.SpineLoopWitness.zeroPassPresentation` — its computable presentation.

## Main results

* `SpineLoopWitness.reach_zeroPass` — the start reaches every rule.
* `SpineLoopWitness.hasFiniteExpectedSize_zeroPassLaw_iff` — the expected size is finite at every
  rule exactly when every copy has finitely many events.
* `SpineLoopWitness.exists_isPiComplete_zeroPassLaw` — finite expected size at every rule is
  `Π⁰₃`-complete on the family, and at some member the expected size is finite at the start and
  infinite at another rule.

## Modeling decisions

* The productions are `Option Bool`: `none` is the pass to the next copy, `some b` the production
  `b` of the spine with loops. One skeleton serves every event sequence.

## Scope

* A boundary of the result at a strictly positive law
  (`CountableSkeleton.hasFiniteExpectedSize_iff_of_reach`).

## Tags

witness, countable skeleton, expected size, strictly positive law, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SpineLoopWitness

variable {α : Type*} [Primcodable α]

/-- Copies of the spine with loops, numbered by `ℕ`, with a pass from every rule of the `n`-th copy
to the first rule of the next. -/
noncomputable abbrev zeroPass : CountableSkeleton (ℕ × (ℕ ⊕ ℕ)) where
  Production _ := Option Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult x p := p.elim (Finsupp.single (x.1 + 1, Sum.inl 0) 1)
    fun b ↦ (spineLoops.mult x.2 b).mapDomain (Prod.mk x.1)

/-- The weights of the law `zeroPassLaw` on `zeroPass`: zero at the pass between copies, and in each
copy those of the law of its event sequence. -/
noncomputable def zeroPassRows (ev : ℕ → ℕ → Bool) (x : ℕ × (ℕ ⊕ ℕ)) (p : Option Bool) : ℝ≥0∞ :=
  p.elim 0 fun b ↦ (spineLaw (ev x.1)).rows x.2 b

/-- The weights of `zeroPassLaw` at a rule of `zeroPass` sum to one. -/
theorem tsum_zeroPassRows (ev : ℕ → ℕ → Bool) (x : ℕ × (ℕ ⊕ ℕ)) :
    ∑' p : Option Bool, zeroPassRows ev x p = 1 := by
  rw [tsum_fintype, Fintype.sum_option]
  simp only [zeroPassRows, Option.elim_none, Option.elim_some, zero_add]
  exact (tsum_fintype _).symm.trans ((spineLaw (ev x.1)).tsum_rows x.2)

/-- **The law of a sequence of event sequences**: the `n`-th copy has the law of the `n`-th
sequence, and the passes between copies have probability zero. The grammar is `zeroPass`. -/
noncomputable def zeroPassLaw (ev : ℕ → ℕ → Bool) : zeroPass.ProperLaw where
  productionLaw x := (⟨fun p : Option Bool ↦ zeroPassRows ev x p,
    ENNReal.summable.hasSum_iff.2 (tsum_zeroPassRows ev x)⟩ : PMF (Option Bool))

/-- The start of `zeroPass` reaches every rule. -/
theorem reach_zeroPass (x : ℕ × (ℕ ⊕ ℕ)) : zeroPass.Reach (0, Sum.inl 0) x := by
  have hcopy : ∀ n R, zeroPass.Reach (n, Sum.inl 0) (n, R) := fun n R ↦ by
    have h : spineLoops.Reach (Sum.inl 0) R := reach_spineLoops R
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail S T _ hST ih =>
      obtain ⟨b, hb⟩ := hST
      refine ih.tail ⟨some b, ?_⟩
      change ((spineLoops.mult S b).mapDomain (Prod.mk n)) (n, T) ≠ 0
      rwa [Finsupp.mapDomain_apply (Prod.mk_right_injective n)]
  have hstart : ∀ n, zeroPass.Reach (0, Sum.inl 0) (n, Sum.inl 0) := fun n ↦ by
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail ⟨none, by simp⟩
  exact (hstart x.1).trans (hcopy x.1 x.2)

/-- Every rule of `zeroPass` is productive. -/
theorem productive_zeroPass : zeroPass.Productive := fun _ ↦
  .step (some false) fun _ h ↦ absurd (by simp) h

/-- Each copy keeps the expected size of its own law. Here the grammar is `zeroPass` and the law
`zeroPassLaw`. -/
theorem expectedSize_zeroPassLaw (ev : ℕ → ℕ → Bool) (n : ℕ) (R : ℕ ⊕ ℕ) :
    zeroPass.expectedSize (zeroPassLaw ev).rows (n, R) =
      spineLoops.expectedSize (spineLaw (ev n)).rows R := by
  have h : spineLoops.IsLumpingOf zeroPass (Prod.mk n) (spineLaw (ev n)).rows
      (zeroPassLaw ev).rows := fun R c ↦ by
    refine Eq.trans ?_ (ENNReal.tsum_option _).symm
    refine Eq.trans ?_ (congrArg (· + _) (ite_self (0 : ℝ≥0∞)).symm)
    rw [zero_add]
    exact tsum_congr fun b ↦ rfl
  exact (congrFun h.expectedSize_eq_comp R).symm

/-- **The expected size is finite at every rule exactly when every copy has finitely many events.**
Here the grammar is `zeroPass` and the law `zeroPassLaw`. -/
theorem hasFiniteExpectedSize_zeroPassLaw_iff (ev : ℕ → ℕ → Bool) :
    zeroPass.HasFiniteExpectedSize (zeroPassLaw ev).rows ↔ ∀ n, {t | ev n t = true}.Finite := by
  simp only [← expectedSize_spineLaw_ne_top_iff, HasFiniteExpectedSize, Prod.forall,
    expectedSize_zeroPassLaw]
  exact forall_congr' fun n ↦ hasFiniteExpectedSize_iff_of_reach (isPositiveLaw_spineLaw (ev n))
    reach_spineLoops

/-- The computable presentation of the skeleton `zeroPass`. -/
noncomputable def zeroPassPresentation (α : Type*) [Primcodable α] :
    ComputablePresentation fun _ : α ↦ zeroPass where
  refLists a x := [(x.1 + 1, Sum.inl 0)] ::
    ((spinePresentation α).refLists a x.2).map (List.map (Prod.mk x.1))
  computable_rows := by
    have h1 : Computable₂ fun (y : (α × (ℕ × (ℕ ⊕ ℕ)))) (l : List (ℕ ⊕ ℕ)) ↦
        l.map (Prod.mk y.2.1) :=
      (Computable.list_map Computable.snd
        ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
          Computable.snd).to₂).to₂
    have h2 : Computable fun y : α × (ℕ × (ℕ ⊕ ℕ)) ↦
        [((y.2.1 + 1, Sum.inl 0) : ℕ × (ℕ ⊕ ℕ))] := Computable.list_cons.comp
      ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.const (Sum.inl 0))) (Computable.const [])
    exact (Computable.list_cons.comp h2 (Computable.list_map
      ((spinePresentation α).computable_rows.comp Computable.fst
        (Computable.snd.comp Computable.snd)) h1)).to₂
  prodEquiv a x := (finTwoEquiv.symm.optionCongr.trans (finSuccEquiv 2).symm).trans
    (finCongr (by simp [spinePresentation]))
  mult_eq a x p := by
    have hl : ∀ l : List (ℕ ⊕ ℕ), (l.map fun S ↦ Finsupp.single S 1).sum.mapDomain (Prod.mk x.1) =
        ((l.map (Prod.mk x.1)).map fun S ↦ Finsupp.single S 1).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons b l ih => simp only [List.map_cons, List.sum_cons, Finsupp.mapDomain_add, ih,
          Finsupp.mapDomain_single]
    rcases p with _ | b
    · change Finsupp.single (x.1 + 1, Sum.inl 0) 1 =
        ([(x.1 + 1, (Sum.inl 0 : ℕ ⊕ ℕ))].map fun S ↦ Finsupp.single S 1).sum
      simp
    · change (spineLoops.mult x.2 b).mapDomain (Prod.mk x.1) = _
      rw [(spinePresentation α).mult_eq a x.2 b, hl]
      cases b <;> rfl

/-- The rows of the law `zeroPassLaw` on `zeroPass` are computable, for a computable family of
sequences of event sequences. -/
theorem isComputableRow_zeroPassLaw {ev : α × ℕ → ℕ → Bool} (hev : Computable₂ ev) :
    (zeroPassPresentation α).IsComputableRow
      fun a ↦ (zeroPassLaw fun n ↦ ev (a, n)).rows := by
  obtain ⟨c, hc, h⟩ := isComputableRow_spineLaw hev
  have h1 : Computable fun y : α × ((ℕ × (ℕ ⊕ ℕ)) × ℕ) ↦
      c (y.1, y.2.1.1) (y.2.1.2, y.2.2 - 1) :=
    hc.comp (Computable.fst.pair (Computable.fst.comp (Computable.fst.comp Computable.snd)))
      ((Computable.snd.comp (Computable.fst.comp Computable.snd)).pair
        (Primrec.nat_sub.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 1)))
  refine ⟨fun a y ↦ bif decide (y.2 = 0) then FracCode.ofNat 0 else c (a, y.1.1) (y.1.2, y.2 - 1),
    (Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const 0)) (Computable.const _) h1).to₂, fun a x p ↦ ?_⟩
  rcases p with _ | b
  · have h0 : (0 : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.ofNat 0) := by simp
    exact h0
  · refine (h (a, x.1) x.2 b).trans ?_
    cases b <;> rfl

/-- **With a production of probability zero the level rises although the start reaches every rule.**
The computably presented productive skeleton `zeroPass`, whose start reaches every rule, carries a
family of proper laws with computable rows for which "the expected size is finite at every rule" is
`Π⁰₃`-complete, while "it is finite at the start" is `Σ⁰₂`; and at some member it is finite at the
start and not at every rule. -/
theorem exists_isPiComplete_zeroPassLaw : ∃ Q : Code → zeroPass.ProperLaw,
    ((∀ x, zeroPass.Reach (0, Sum.inl 0) x) ∧ zeroPass.Productive) ∧
    (zeroPassPresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
    IsPiComplete 3 (fun c ↦ zeroPass.HasFiniteExpectedSize (Q c).rows) ∧
    IsSigma 2 (fun c ↦ zeroPass.expectedSize (Q c).rows (0, Sum.inl 0) ≠ ⊤) ∧
    ∃ c, zeroPass.expectedSize (Q c).rows (0, Sum.inl 0) ≠ ⊤ ∧
      ¬ zeroPass.HasFiniteExpectedSize (Q c).rows := by
  obtain ⟨ev, hev, he⟩ := exists_isPiComplete_forall_finite_events
  have hQ := isComputableRow_zeroPassLaw hev
  have h3 : IsPiComplete 3 fun c ↦
      zeroPass.HasFiniteExpectedSize (zeroPassLaw fun n ↦ ev (c, n)).rows :=
    he.of_eq fun c ↦ (hasFiniteExpectedSize_zeroPassLaw_iff _).symm
  have h2 : IsSigma 2 fun c ↦
      zeroPass.expectedSize (zeroPassLaw fun n ↦ ev (c, n)).rows (0, Sum.inl 0) ≠ ⊤ := by
    let E := (zeroPassPresentation Code).toEnumeratedPresentation
    have h := (E.isSigma_two_expectedCharge_ne_top E.isComputableRow_unitCharge
      hQ.toEnumeratedPresentation).comp (Computable.id.pair (Computable.const (0, Sum.inl 0)))
    simpa only [id, expectedCharge_unitCharge] using h
  refine ⟨fun c ↦ zeroPassLaw fun n ↦ ev (c, n), ⟨reach_zeroPass, productive_zeroPass⟩, hQ, h3, h2,
    ?_⟩
  by_contra hne
  push Not at hne
  exact h3.not_isSigma ((h2.of_eq fun c ↦ ⟨hne c, fun h ↦ h _⟩).succ)

end SpineLoopWitness

end CountableSkeleton

end PricedGrammars
