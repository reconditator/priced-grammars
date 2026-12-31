/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Pricing.FinishingLawDecidable
import PricedGrammars.Classical.NonnegMatrix.BoundedReachability

/-!
# Which classes are critical is decidable on codes

On the codes of finite skeletons with rational laws (`LawCode`), paired with a list of rules,
"the listed rules form a class of the mean matrix" (nonempty, strongly connected, maximal) is a
computable predicate, and so is "the listed rules form a class whose diagonal block has radius
one" — a critical class. Reachability in the digraph of a nonnegative matrix on a finite type
is witnessed by a path of length at most the number of coordinates, which turns reachability on
a code into a bounded Boolean iteration.

## Main definitions

* `LawCode.reachRound` — one round of the reach set of a rule on a code, as a list of Booleans.
* `LawCode.ReachCheck` — the test on a code that a rule reaches a rule.
* `LawCode.ClassCheck` — the test on a code and a list that the listed rules form a class.

## Main results

* `LawCode.meanMatrix_pos_iff` — on a code that passes the row check, an entry of the mean matrix
  of the code's law is positive exactly when a production of the row with a nonzero numerator
  references the column.
* `LawCode.reachCheck_iff` — on a code that passes the row check, the reach test reads
  reachability in the digraph of the mean matrix.
* `LawCode.classCheck_iff` — on a code that passes the row check, the class test reads
  `Matrix.IsClass` of the mean matrix on the listed rules.
* `LawCode.computablePred_isClass_meanMatrix` — **"the code passes the row check and the listed
  rules form a class of the mean matrix" is decidable** on pairs of a code and a list; no
  hypothesis on the code or the list.
* `LawCode.computablePred_isClass_and_componentRadius_eq_one` — **"the code passes the row check
  and the listed rules form a class whose block has radius one" is decidable** on pairs of a code
  and a list.
* `LawCode.computablePred_isFinishingLaw_and_isClass_and_componentRadius_eq_one` — the same with
  the law finishing (`LawCode.IsFinishingLaw`).

## Modeling decisions

* A code, its skeleton and its law are those of `LawCode`; the skeleton and the law are formed
  on a code that passes the row check (`LawCode.NoEmptyRow`), and a predicate on every code reads
  "the code passes the row check and …" (`∃ h : NoEmptyRow c, …`). A set of rules is given by a
  list of natural numbers (`RatMatrixCode.listedSet`), an entry at or past the number of rules
  naming no rule.
* A class is `Matrix.IsClass` of the mean matrix: a nonempty, strongly connected and maximal set
  of rules, where strong connection asks a path of positive length between every ordered pair,
  so a single rule on no cycle is not a class. A class is critical when the diagonal block of
  the mean matrix on it has radius one (`Matrix.componentRadius`). At a finishing law the mean
  matrix has real spectral radius at most one
  (`Skeleton.forall_extinctionVector_eq_one_iff_productive`) and every block's radius is at most
  that (`Matrix.componentRadius_le_realRadius`), so one is the largest radius a class of a
  finishing law can carry.
* Reachability on a code is read from the positive entries of the mean matrix, which are the
  references of productions with a nonzero numerator (`meanMatrix_pos_iff`); the reach set of a
  rule is built by as many rounds as there are rules (`Matrix.reachable_iff_exists_pow_le_card`,
  module `PricedGrammars.Classical.NonnegMatrix.BoundedReachability`).
* Decidability is `ComputablePred` over the `Primcodable` structure of nested lists of natural
  numbers.

## Scope

* The classes are decided for a listed set, not enumerated: no list of all the classes of a code
  is computed here.
* The decisions are existence statements of computable procedures; no bound on their running
  time is stated here.
-/

@[expose] public section

namespace PricedGrammars

namespace LawCode

open RatMatrixCode

/-- The mean matrix of a code's law is entrywise nonnegative. Here the code passes the row check. -/
theorem meanMatrix_nonneg (c : LawCode) (h : NoEmptyRow c) (i j : Fin c.length) :
    0 ≤ (skeleton c h).meanMatrix (law c h) i j :=
  (skeleton c h).meanMatrix_nonneg (fun _ _ ↦ Rat.cast_nonneg.2 (prob_nonneg _)) i j

/-- **The positive entries of the mean matrix on a code** that passes the row check: the entry
`(i, j)` is positive exactly when a production of rule `i` with a nonzero numerator references
rule `j`. -/
theorem meanMatrix_pos_iff (c : LawCode) (h : NoEmptyRow c) (i j : Fin c.length) :
    0 < (skeleton c h).meanMatrix (law c h) i j ↔ ∃ t ∈ c.row i, t.2.1 ≠ 0 ∧ (j : ℕ) ∈ t.1 := by
  have hnn : ∀ p ∈ Finset.univ, 0 ≤ law c h i p * ((skeleton c h).mult i p j : ℝ) :=
    fun p _ ↦ mul_nonneg (Rat.cast_nonneg.2 (prob_nonneg _)) (Nat.cast_nonneg _)
  rw [Skeleton.meanMatrix_apply, Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨p, -, hp⟩
    have hp' := (pos_and_pos_or_neg_and_neg_of_mul_pos hp).resolve_right
      (fun hn ↦ (Nat.cast_nonneg _).not_gt hn.2)
    refine ⟨(c.row i).get p, List.get_mem _ _, (prob_pos_iff _).1 (Rat.cast_pos.1 hp'.1), ?_⟩
    exact List.count_pos_iff.1 (by exact_mod_cast hp'.2)
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨p, rfl⟩ := List.get_of_mem ht
    refine ⟨p, Finset.mem_univ p, mul_pos ?_ ?_⟩
    · exact Rat.cast_pos.2 ((prob_pos_iff _).2 h1)
    · exact_mod_cast List.count_pos_iff.2 h2

/-- One round of the reach set of rule `i` on a code: entry `j` says that a production of rule
`i` with a nonzero numerator references `j`, or that some rule already reached has such a
production referencing `j`. -/
def reachRound (c : LawCode) (i : ℕ) (S : List Bool) : List Bool :=
  (List.range c.length).map fun j ↦ decide ((∃ t ∈ c.row i, t.2.1 ≠ 0 ∧ j ∈ t.1) ∨
    ∃ l ∈ List.range c.length, S.getD l false = true ∧ ∃ t ∈ c.row l, t.2.1 ≠ 0 ∧ j ∈ t.1)

/-- The test on a code that rule `i` reaches rule `j`: `j` is in the reach set of `i` after as
many rounds as there are rules. -/
def ReachCheck (c : LawCode) (i j : ℕ) : Prop :=
  ((reachRound c i)^[c.length] []).getD j false = true

/-- **The Boolean rounds are the bounded reach sets**: after `k` rounds, rule `j` is in the reach
set of rule `i` exactly when the entry `(i, j)` of a power of the mean matrix with exponent between
one and `k` is positive. Here the code passes the row check. -/
theorem getD_reachRound_iterate (c : LawCode) (h : NoEmptyRow c) (k : ℕ) (i j : Fin c.length) :
    ((reachRound c i)^[k] []).getD j false = true ↔
      ∃ m, 0 < m ∧ m ≤ k ∧ 0 < ((skeleton c h).meanMatrix (law c h) ^ m) i j := by
  induction k generalizing j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.getD_nil, Bool.false_eq_true, false_iff]
    rintro ⟨m, h1, h2, -⟩
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', reachRound, getD_map_range j.2, decide_eq_true_eq,
      Matrix.exists_pow_apply_pos_succ_iff (meanMatrix_nonneg c h), meanMatrix_pos_iff c h]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨l, hl, hS, ht⟩
      have hl' := List.mem_range.1 hl
      exact ⟨⟨l, hl'⟩, (ih ⟨l, hl'⟩).1 hS, (meanMatrix_pos_iff c h ⟨l, hl'⟩ j).2 ht⟩
    · rintro ⟨l, hS, ht⟩
      exact ⟨l, List.mem_range.2 l.2, (ih l).2 hS, (meanMatrix_pos_iff c h l j).1 ht⟩

/-- **The reach test reads reachability** in the digraph of the mean matrix of a code's law, on a
code that passes the row check. -/
theorem reachCheck_iff (c : LawCode) (h : NoEmptyRow c) (i j : Fin c.length) :
    ReachCheck c i j ↔ ((skeleton c h).meanMatrix (law c h)).Reachable i j := by
  rw [ReachCheck, getD_reachRound_iterate c h, Matrix.reachable_iff_exists_pow_le_card
    (meanMatrix_nonneg c h), Fintype.card_fin]

/-- The test on a code and a list that the listed rules form a class of the mean matrix: some
listed rule exists, every listed rule reaches every listed rule, and every rule that reaches a
listed rule and is reached from a listed rule is listed. -/
def ClassCheck (c : LawCode) (l : List ℕ) : Prop :=
  (∃ i ∈ List.range c.length, i ∈ l) ∧
    (∀ i ∈ List.range c.length, i ∈ l → ∀ j ∈ List.range c.length, j ∈ l → ReachCheck c i j) ∧
    ∀ v ∈ List.range c.length, (∃ a ∈ List.range c.length, a ∈ l ∧ ReachCheck c v a) →
      (∃ b ∈ List.range c.length, b ∈ l ∧ ReachCheck c b v) → v ∈ l

/-- A rule lies in the set a list names exactly when the list holds its index. -/
theorem mem_coe_listedSet {n : ℕ} (l : List ℕ) (i : Fin n) :
    i ∈ (listedSet l n : Set (Fin n)) ↔ (i : ℕ) ∈ l := by
  simp [listedSet]

/-- **The class test reads the classes** of the mean matrix of a code's law, on a code that passes
the row check: it holds exactly when the listed rules form a class (`Matrix.IsClass`). -/
theorem classCheck_iff (c : LawCode) (h : NoEmptyRow c) (l : List ℕ) :
    ClassCheck c l ↔
      ((skeleton c h).meanMatrix (law c h)).IsClass
        (listedSet l c.length : Set (Fin c.length)) := by
  constructor
  · rintro ⟨⟨i, hi, hil⟩, h2, h3⟩
    refine ⟨⟨⟨i, List.mem_range.1 hi⟩, (mem_coe_listedSet l _).2 hil⟩, ?_, ?_⟩
    · intro i hi j hj
      exact (reachCheck_iff c h i j).1 (h2 i (List.mem_range.2 i.2) ((mem_coe_listedSet l i).1 hi)
        j (List.mem_range.2 j.2) ((mem_coe_listedSet l j).1 hj))
    · rintro v ⟨a, ha, hva⟩ ⟨b, hb, hbv⟩
      exact (mem_coe_listedSet l v).2 (h3 v (List.mem_range.2 v.2)
        ⟨a, List.mem_range.2 a.2, (mem_coe_listedSet l a).1 ha, (reachCheck_iff c h v a).2 hva⟩
        ⟨b, List.mem_range.2 b.2, (mem_coe_listedSet l b).1 hb, (reachCheck_iff c h b v).2 hbv⟩)
  · rintro ⟨⟨i, hi⟩, h2, h3⟩
    refine ⟨⟨i, List.mem_range.2 i.2, (mem_coe_listedSet l i).1 hi⟩, ?_, ?_⟩
    · intro i hi hil j hj hjl
      exact (reachCheck_iff c h ⟨i, List.mem_range.1 hi⟩ ⟨j, List.mem_range.1 hj⟩).2
        (h2 _ ((mem_coe_listedSet l _).2 hil) _ ((mem_coe_listedSet l _).2 hjl))
    · rintro v hv ⟨a, ha, hal, hva⟩ ⟨b, hb, hbl, hbv⟩
      have hv' := List.mem_range.1 hv
      have ha' := List.mem_range.1 ha
      have hb' := List.mem_range.1 hb
      exact (mem_coe_listedSet l ⟨v, hv'⟩).1 (h3 ⟨v, hv'⟩
        ⟨⟨a, ha'⟩, (mem_coe_listedSet l _).2 hal, (reachCheck_iff c h ⟨v, hv'⟩ ⟨a, ha'⟩).1 hva⟩
        ⟨⟨b, hb'⟩, (mem_coe_listedSet l _).2 hbl, (reachCheck_iff c h ⟨b, hb'⟩ ⟨v, hv'⟩).1 hbv⟩)

section Primrec

open Primrec

/-- "A production of rule `i` with a nonzero numerator references rule `j`" is a primitive
recursive predicate of the code, `i` and `j`. -/
theorem primrecPred_refers :
    PrimrecPred fun y : (LawCode × ℕ) × ℕ ↦ ∃ t ∈ y.1.1.row y.1.2, t.2.1 ≠ 0 ∧ y.2 ∈ t.1 := by
  have hmem : PrimrecRel fun (b : ℕ) (L : List ℕ) ↦ b ∈ L :=
    (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun x ↦ by simp
  have hin : PrimrecRel fun (t : List ℕ × (ℕ × ℕ)) (y : (LawCode × ℕ) × ℕ) ↦
      t.2.1 ≠ 0 ∧ y.2 ∈ t.1 :=
    (Primrec.eq.comp (fst.comp (snd.comp fst)) (const 0)).not.and
      (hmem.comp (snd.comp snd) (fst.comp fst))
  exact hin.exists_mem_list.comp ((list_getD []).comp (fst.comp fst) (snd.comp fst)) Primrec.id

/-- One round of the reach set is primitive recursive in the code, the rule and the list of Booleans
it starts from. -/
theorem primrec₂_reachRound :
    Primrec₂ fun (x : LawCode × ℕ) (S : List Bool) ↦ reachRound x.1 x.2 S := by
  have hstep : PrimrecRel fun (l : ℕ) (z : ((LawCode × ℕ) × List Bool) × ℕ) ↦
      z.1.2.getD l false = true ∧ ∃ t ∈ z.1.1.1.row l, t.2.1 ≠ 0 ∧ z.2 ∈ t.1 :=
    (Primrec.eq.comp ((list_getD false).comp (snd.comp (fst.comp snd)) fst) (const true)).and
      (primrecPred_refers.comp (pair (pair (fst.comp (fst.comp (fst.comp snd))) fst)
        (snd.comp snd)))
  have hrow : PrimrecPred fun z : ((LawCode × ℕ) × List Bool) × ℕ ↦
      (∃ t ∈ z.1.1.1.row z.1.1.2, t.2.1 ≠ 0 ∧ z.2 ∈ t.1) ∨
        ∃ l ∈ List.range z.1.1.1.length, z.1.2.getD l false = true ∧
          ∃ t ∈ z.1.1.1.row l, t.2.1 ≠ 0 ∧ z.2 ∈ t.1 :=
    (primrecPred_refers.comp (pair (fst.comp fst) snd)).or
      (hstep.exists_mem_list.comp (list_range.comp (list_length.comp (fst.comp (fst.comp fst))))
        Primrec.id)
  exact (list_map (list_range.comp (list_length.comp (fst.comp fst)))
    (PrimrecPred.decide hrow).to₂).to₂.of_eq fun x S ↦ rfl

/-- The reach test is a primitive recursive predicate of the code and the two rules. -/
theorem primrecPred_reachCheck :
    PrimrecPred fun y : (LawCode × ℕ) × ℕ ↦ ReachCheck y.1.1 y.1.2 y.2 := by
  have hit : Primrec fun x : LawCode × ℕ ↦ (reachRound x.1 x.2)^[x.1.length] [] :=
    nat_iterate (list_length.comp fst) (const []) primrec₂_reachRound
  exact (Primrec.eq.comp ((list_getD false).comp (hit.comp fst) snd) (const true)).of_eq
    fun y ↦ Iff.rfl

/-- The class test is a primitive recursive predicate of the code and the list. -/
theorem primrecPred_classCheck : PrimrecPred fun x : LawCode × List ℕ ↦ ClassCheck x.1 x.2 := by
  have hmem : PrimrecRel fun (b : ℕ) (L : List ℕ) ↦ b ∈ L :=
    (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun x ↦ by simp
  have hrange : Primrec fun x : LawCode × List ℕ ↦ List.range x.1.length :=
    list_range.comp (list_length.comp fst)
  have hin : PrimrecRel fun (i : ℕ) (x : LawCode × List ℕ) ↦ i ∈ x.2 :=
    hmem.comp fst (snd.comp snd)
  have hne : PrimrecPred fun x : LawCode × List ℕ ↦ ∃ i ∈ List.range x.1.length, i ∈ x.2 :=
    hin.exists_mem_list.comp hrange Primrec.id
  have hreach : ∀ {β : Type} [Primcodable β] {f : β → LawCode} {g h : β → ℕ},
      Primrec f → Primrec g → Primrec h → PrimrecPred fun b ↦ ReachCheck (f b) (g b) (h b) :=
    fun hf hg hh ↦ primrecPred_reachCheck.comp (pair (pair hf hg) hh)
  have hinner : PrimrecRel fun (j : ℕ) (y : (LawCode × List ℕ) × ℕ) ↦
      ¬ j ∈ y.1.2 ∨ ReachCheck y.1.1 y.2 j :=
    (hmem.comp fst (snd.comp (fst.comp snd))).not.or
      (hreach (fst.comp (fst.comp snd)) (snd.comp snd) fst)
  have hconn : PrimrecRel fun (i : ℕ) (x : LawCode × List ℕ) ↦
      ¬ i ∈ x.2 ∨ ∀ j ∈ List.range x.1.length, ¬ j ∈ x.2 ∨ ReachCheck x.1 i j :=
    (hmem.comp fst (snd.comp snd)).not.or
      (hinner.forall_mem_list.comp (hrange.comp snd) (pair snd fst))
  have hto : PrimrecRel fun (a : ℕ) (y : (LawCode × List ℕ) × ℕ) ↦
      a ∈ y.1.2 ∧ ReachCheck y.1.1 y.2 a :=
    (hmem.comp fst (snd.comp (fst.comp snd))).and
      (hreach (fst.comp (fst.comp snd)) (snd.comp snd) fst)
  have hfrom : PrimrecRel fun (b : ℕ) (y : (LawCode × List ℕ) × ℕ) ↦
      b ∈ y.1.2 ∧ ReachCheck y.1.1 b y.2 :=
    (hmem.comp fst (snd.comp (fst.comp snd))).and
      (hreach (fst.comp (fst.comp snd)) fst (snd.comp snd))
  have hmax : PrimrecRel fun (v : ℕ) (x : LawCode × List ℕ) ↦
      ¬ (∃ a ∈ List.range x.1.length, a ∈ x.2 ∧ ReachCheck x.1 v a) ∨
        ¬ (∃ b ∈ List.range x.1.length, b ∈ x.2 ∧ ReachCheck x.1 b v) ∨ v ∈ x.2 :=
    (hto.exists_mem_list.comp (hrange.comp snd) (pair snd fst)).not.or
      ((hfrom.exists_mem_list.comp (hrange.comp snd) (pair snd fst)).not.or
        (hmem.comp fst (snd.comp snd)))
  refine (hne.and ((hconn.forall_mem_list.comp hrange Primrec.id).and
    (hmax.forall_mem_list.comp hrange Primrec.id))).of_eq fun x ↦ ?_
  simp only [ClassCheck, imp_iff_not_or, id_eq]

end Primrec

/-- **"The listed rules form a class of the mean matrix" is decidable on codes.** The pairs of a
code that passes the row check and a list whose listed rules form a nonempty, strongly connected
and maximal set of the mean matrix of the code's law form a computable predicate. -/
theorem computablePred_isClass_meanMatrix :
    ComputablePred fun x : LawCode × List ℕ ↦ ∃ h : NoEmptyRow x.1,
      ((skeleton x.1 h).meanMatrix (law x.1 h)).IsClass
        (listedSet x.2 x.1.length : Set (Fin x.1.length)) := by
  classical
  refine ComputablePred.computable_iff.2 ⟨fun x ↦
    decide (NoEmptyRow x.1) && decide (ClassCheck x.1 x.2),
    Primrec.and.to_comp.comp (primrecPred_noEmptyRow.decide.comp Primrec.fst).to_comp
      primrecPred_classCheck.decide.to_comp, ?_⟩
  funext x
  apply propext
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, (classCheck_iff x.1 h x.2).2 hc⟩,
    fun ⟨h, hc⟩ ↦ ⟨h, (classCheck_iff x.1 h x.2).1 hc⟩⟩

/-- **"The listed rules form a critical class" is decidable on codes.** The pairs of a code that
passes the row check and a list whose listed rules form a class of the mean matrix whose diagonal
block has radius one form a computable predicate. -/
theorem computablePred_isClass_and_componentRadius_eq_one :
    ComputablePred fun x : LawCode × List ℕ ↦ ∃ h : NoEmptyRow x.1,
      ((skeleton x.1 h).meanMatrix (law x.1 h)).IsClass
          (listedSet x.2 x.1.length : Set (Fin x.1.length)) ∧
        ((skeleton x.1 h).meanMatrix (law x.1 h)).componentRadius
          (listedSet x.2 x.1.length) = 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_isClass_meanMatrix
  obtain ⟨g, hg, hgeq⟩ :=
    ComputablePred.computable_iff.1 computablePred_componentRadius_meanMatrix_eq_one
  refine ComputablePred.computable_iff.2 ⟨fun x ↦ f x && g x, Primrec.and.to_comp.comp hf hg, ?_⟩
  funext x
  apply propext
  rw [Bool.and_eq_true, ← congrFun hfeq x, ← congrFun hgeq x]
  exact ⟨fun ⟨h, hc, hr⟩ ↦ ⟨⟨h, hc⟩, ⟨h, hr⟩⟩, fun ⟨⟨h, hc⟩, ⟨_, hr⟩⟩ ↦ ⟨h, hc, hr⟩⟩

/-- **"The law is finishing and the listed rules form a critical class" is decidable on codes**:
the pairs of a code whose law is finishing (`IsFinishingLaw`) and a list whose listed rules form a
class of the mean matrix with block radius one form a computable predicate. -/
theorem computablePred_isFinishingLaw_and_isClass_and_componentRadius_eq_one :
    ComputablePred fun x : LawCode × List ℕ ↦ IsFinishingLaw x.1 ∧ ∃ h : NoEmptyRow x.1,
      ((skeleton x.1 h).meanMatrix (law x.1 h)).IsClass
          (listedSet x.2 x.1.length : Set (Fin x.1.length)) ∧
        ((skeleton x.1 h).meanMatrix (law x.1 h)).componentRadius
          (listedSet x.2 x.1.length) = 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_isFinishingLaw
  obtain ⟨g, hg, hgeq⟩ :=
    ComputablePred.computable_iff.1 computablePred_isClass_and_componentRadius_eq_one
  refine ComputablePred.computable_iff.2 ⟨fun x ↦ f x.1 && g x,
    Primrec.and.to_comp.comp (hf.comp Computable.fst) hg, ?_⟩
  funext x
  rw [congrFun hfeq x.1, congrFun hgeq x]
  simp

end LawCode

end PricedGrammars
