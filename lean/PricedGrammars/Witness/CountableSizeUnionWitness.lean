/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Witness.CountableEventSizeWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.Lumping

/-!
# Finite expected size where no rule reaches every rule: the third level

A disjoint union of infinitely many chains, each with a law of finite expected size exactly when its
own event sequence has finitely many events. "The expected size is finite at every rule" asks this
of every chain, and is `Π⁰₃`-complete, one level above the question where a start reaches every
rule. The union has no such start, and the hypothesis of the lower level is so needed.

## Main definitions

* `CountableSkeleton.EventChainWitness.sizeUnion` — the union of the size chains.
* `CountableSkeleton.EventChainWitness.sizeUnionLaw` — its law.

## Main results

* `EventChainWitness.hasFiniteExpectedSize_sizeUnionLaw_iff` — the expected size is finite at every
  rule exactly when every chain has finitely many events.
* `EventChainWitness.fst_eq_of_reach_sizeUnion` — a rule reaches only rules of its own chain.
* `EventChainWitness.exists_isPiComplete_hasFiniteExpectedSize` — finite expected size at every rule
  and safety are `Π⁰₃`-complete on the unions.

## Modeling decisions

* The rules are pairs of the number of a chain and a rule of it.

## Scope

* A boundary of the result where the start reaches every rule
  (`CountableSkeleton.hasFiniteExpectedSize_iff_of_reach`), not a statement about grammars whose
  start reaches every rule.

## Tags

witness, countable skeleton, expected size, reachability, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness

variable {α : Type*} [Primcodable α]

/-- The disjoint union of the size chains of a sequence of event sequences. -/
noncomputable def sizeUnion (ev : ℕ → ℕ → Bool) : CountableSkeleton (ℕ × (ℕ ⊕ ℕ)) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult x p := ((sizeChain (ev x.1)).mult x.2 p).mapDomain (Prod.mk x.1)

/-- **The law of the union of the size chains**: the size law on every chain. -/
noncomputable def sizeUnionLaw (ev : ℕ → ℕ → Bool) : (sizeUnion ev).ProperLaw where
  productionLaw x := (sizeLaw (ev x.1)).productionLaw x.2

/-- The law of the union of the size chains is strictly positive. -/
theorem isPositiveLaw_sizeUnionLaw (ev : ℕ → ℕ → Bool) : IsPositiveLaw (sizeUnionLaw ev) :=
  fun x p ↦ isPositiveLaw_sizeLaw (ev x.1) x.2 p

/-- **Under the law of the union of the size chains the expected size is finite at every rule
exactly when every chain has finitely many events.**
-/
theorem hasFiniteExpectedSize_sizeUnionLaw_iff (ev : ℕ → ℕ → Bool) :
    (sizeUnion ev).HasFiniteExpectedSize (sizeUnionLaw ev).rows ↔
      ∀ n, {t | ev n t = true}.Finite := by
  have h : ∀ n, (sizeChain (ev n)).IsLumpingOf (sizeUnion ev) (Prod.mk n) (sizeLaw (ev n)).rows
      (sizeUnionLaw ev).rows := fun n R c ↦ rfl
  simp only [← hasFiniteExpectedSize_sizeLaw_iff, HasFiniteExpectedSize, Prod.forall]
  exact forall_congr' fun n ↦ forall_congr' fun R ↦ by rw [(h n).expectedSize_eq_comp]; rfl

/-- The size chains of a computable family of event sequences are computably presented. -/
noncomputable def sizeChainPresentation {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    ComputablePresentation fun a ↦ sizeChain (ev a) where
  refLists a R := Sum.elim
    (fun t ↦ [[], bif ev a t then [Sum.inl (t + 1), Sum.inr t] else [Sum.inl (t + 1)]])
    (fun t ↦ [[], [Sum.inr t]]) R
  computable_rows := by
    have hl : Computable₂ fun (x : α × (ℕ ⊕ ℕ)) (t : ℕ) ↦ (Sum.inl (t + 1) : ℕ ⊕ ℕ) :=
      (Computable.sumInl.comp (Computable.succ.comp Computable.snd)).to₂
    have hr : Computable₂ fun (x : α × (ℕ ⊕ ℕ)) (t : ℕ) ↦ (Sum.inr t : ℕ ⊕ ℕ) :=
      (Computable.sumInr.comp Computable.snd).to₂
    have h1 : Computable fun y : (α × (ℕ ⊕ ℕ)) × ℕ ↦ ([Sum.inr y.2] : List (ℕ ⊕ ℕ)) :=
      Computable.list_cons.comp hr (Computable.const [])
    have h2 : Computable fun y : (α × (ℕ ⊕ ℕ)) × ℕ ↦
        ([Sum.inl (y.2 + 1), Sum.inr y.2] : List (ℕ ⊕ ℕ)) := Computable.list_cons.comp hl h1
    have h3 : Computable fun y : (α × (ℕ ⊕ ℕ)) × ℕ ↦ ([Sum.inl (y.2 + 1)] : List (ℕ ⊕ ℕ)) :=
      Computable.list_cons.comp hl (Computable.const [])
    have hc := Computable.cond
      (hev.comp (Computable.fst.comp Computable.fst) Computable.snd :
        Computable fun y : (α × (ℕ ⊕ ℕ)) × ℕ ↦ ev y.1.1 y.2) h2 h3
    refine (Computable.sumCasesOn (f := fun x : α × (ℕ ⊕ ℕ) ↦ x.2) Computable.snd
      (Computable.list_cons.comp (Computable.const []) (Computable.list_cons.comp hc
        (Computable.const []))).to₂
      (Computable.list_cons.comp (Computable.const []) (Computable.list_cons.comp h1
        (Computable.const []))).to₂).of_eq fun x ↦ ?_
    rcases x with ⟨a, t | t⟩ <;> rfl
  prodEquiv a R := finTwoEquiv.symm.trans (finCongr (by cases R <;> rfl))
  mult_eq a R p := by
    rcases R with t | t <;> cases p
    · rfl
    · change sizePassMult (ev a) (Sum.inl t) = ((bif ev a t then [Sum.inl (t + 1), Sum.inr t]
        else [Sum.inl (t + 1)] : List (ℕ ⊕ ℕ)).map fun S ↦ Finsupp.single S 1).sum
      cases h : ev a t <;> simp [sizePassMult, h]
    · rfl
    · change sizePassMult (ev a) (Sum.inr t) = ([Sum.inr t].map fun S ↦ Finsupp.single S 1).sum
      simp [sizePassMult]

/-- For a computable family of event sequences the rows of the size laws are a computable row of the
presented size chains. -/
theorem isComputableRow_sizeLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (sizeChainPresentation hev).IsComputableRow fun a ↦ (sizeLaw (ev a)).rows := by
  let sq : ℕ → ℕ := fun t ↦ (t + 2) * (t + 2)
  have hsq : Computable sq := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have hs1 : Computable fun t ↦ sq t - 1 := Primrec.nat_sub.to_comp.comp hsq (Computable.const 1)
  let num : (ℕ ⊕ ℕ) × ℕ → ℕ × ℕ := fun q ↦ Sum.elim
    (fun t ↦ (bif decide (q.2 = 0) then sq t - (t + 1) * (t + 1) else (t + 1) * (t + 1), sq t - 1))
    (fun t ↦ (bif decide (q.2 = 0) then 1 else sq t - 1, sq t - 1)) q.1
  have hn : Computable num := by
    have hd : Computable fun y : ((ℕ ⊕ ℕ) × ℕ) × ℕ ↦ decide (y.1.2 = 0) :=
      Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 0)
    have hm : Computable fun y : ((ℕ ⊕ ℕ) × ℕ) × ℕ ↦ (y.2 + 1) * (y.2 + 1) :=
      Primrec.nat_mul.to_comp.comp (Computable.succ.comp Computable.snd)
        (Computable.succ.comp Computable.snd)
    refine (Computable.sumCasesOn (f := fun x : (ℕ ⊕ ℕ) × ℕ ↦ x.1) Computable.fst
      ((Computable.cond hd (Primrec.nat_sub.to_comp.comp (hsq.comp Computable.snd) hm) hm).pair
        (hs1.comp Computable.snd)).to₂
      ((Computable.cond hd (Computable.const 1) (hs1.comp Computable.snd)).pair
        (hs1.comp Computable.snd)).to₂).of_eq fun x ↦ ?_
    rcases x with ⟨t | t, i⟩ <;> rfl
  refine ⟨fun _ q ↦ some (num q), (Computable.option_some.comp (hn.comp Computable.snd)).to₂,
    fun a R b ↦ ?_⟩
  have key : ∀ t A : ℕ, ENNReal.ofFracCode (some (A, sq t - 1)) =
      ENNReal.ofReal ((A : ℝ) / (sq t : ℕ)) := fun t A ↦
    (ENNReal.ofReal_natCast_div_natCast A (by positivity)).symm
  have hle : ∀ t, (t + 1) * (t + 1) ≤ sq t := fun t ↦ Nat.mul_le_mul (by omega) (by omega)
  have h1 : ∀ t, 1 ≤ sq t := fun t ↦ Nat.mul_pos (by omega) (by omega)
  rcases R with t | t <;> cases b
  · change ENNReal.ofReal (1 - (((t : ℝ) + 1) / (t + 2)) ^ 2) =
      ENNReal.ofFracCode (some (sq t - (t + 1) * (t + 1), sq t - 1))
    rw [key, Nat.cast_sub (hle t)]
    congr 1; simp only [sq]; push_cast; field_simp
  · change ENNReal.ofReal ((((t : ℝ) + 1) / (t + 2)) ^ 2) =
      ENNReal.ofFracCode (some ((t + 1) * (t + 1), sq t - 1))
    rw [key]
    congr 1; simp only [sq]; push_cast; field_simp
  · change ENNReal.ofReal (1 - (1 - (((t : ℝ) + 2) ^ 2)⁻¹)) =
      ENNReal.ofFracCode (some (1, sq t - 1))
    rw [key]
    congr 1; simp only [sq]; push_cast; field_simp; ring
  · change ENNReal.ofReal (1 - (((t : ℝ) + 2) ^ 2)⁻¹) =
      ENNReal.ofFracCode (some (sq t - 1, sq t - 1))
    rw [key, Nat.cast_sub (h1 t)]
    congr 1; simp only [sq]; push_cast; field_simp

/-- For a computable family of sequences of event sequences the union of the size chains is
computably presented. -/
noncomputable def sizeUnionPresentation {ev : α × ℕ → ℕ → Bool} (hev : Computable₂ ev) :
    ComputablePresentation fun a ↦ sizeUnion fun n ↦ ev (a, n) where
  refLists a x := ((sizeChainPresentation hev).refLists (a, x.1) x.2).map (List.map (Prod.mk x.1))
  computable_rows := by
    have h1 : Computable₂ fun (y : (α × (ℕ × (ℕ ⊕ ℕ)))) (l : List (ℕ ⊕ ℕ)) ↦
        l.map (Prod.mk y.2.1) :=
      (Computable.list_map Computable.snd
        ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
          Computable.snd).to₂).to₂
    exact (Computable.list_map ((sizeChainPresentation hev).computable_rows.comp
      (Computable.fst.pair (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)) h1).to₂
  prodEquiv a x := ((sizeChainPresentation hev).prodEquiv (a, x.1) x.2).trans
    (finCongr (by simp))
  mult_eq a x p := by
    change ((sizeChain (ev (a, x.1))).mult x.2 p).mapDomain (Prod.mk x.1) = _
    rw [(sizeChainPresentation hev).mult_eq (a, x.1) x.2 p]
    have hl : ∀ l : List (ℕ ⊕ ℕ), (l.map fun S ↦ Finsupp.single S 1).sum.mapDomain (Prod.mk x.1) =
        ((l.map (Prod.mk x.1)).map fun S ↦ Finsupp.single S 1).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons b l ih => simp only [List.map_cons, List.sum_cons, Finsupp.mapDomain_add, ih,
          Finsupp.mapDomain_single]
    rw [hl]
    simp only [List.get_eq_getElem, List.getElem_map]
    rfl

/-- For a computable family of sequences of event sequences the rows of the law of the union of the
size chains are computable. -/
theorem isComputableRow_sizeUnionLaw {ev : α × ℕ → ℕ → Bool} (hev : Computable₂ ev) :
    (sizeUnionPresentation hev).IsComputableRow fun a ↦ (sizeUnionLaw fun n ↦ ev (a, n)).rows := by
  obtain ⟨c, hc, h⟩ := isComputableRow_sizeLaw hev
  refine ⟨fun a y ↦ c (a, y.1.1) (y.1.2, y.2), ?_, fun a x p ↦ h (a, x.1) x.2 p⟩
  exact (hc.comp (Computable.fst.pair (Computable.fst.comp (Computable.fst.comp Computable.snd)))
    ((Computable.snd.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))).to₂

/-- A rule of the union of the size chains reaches only rules of its own chain. -/
theorem fst_eq_of_reach_sizeUnion {ev : ℕ → ℕ → Bool} {S R : ℕ × (ℕ ⊕ ℕ)}
    (h : (sizeUnion ev).Reach S R) : R.1 = S.1 := by
  induction h with
  | refl => rfl
  | @tail T R _ hTR ih =>
    obtain ⟨p, hp⟩ := hTR
    change (((sizeChain (ev T.1)).mult T.2 p).mapDomain (Prod.mk T.1)) R ≠ 0 at hp
    obtain ⟨S', -, hS'⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hp))
    rw [← hS', ih]

/-- **Without a rule that reaches every rule the level rises.** On a computably presented family of
skeletons, the disjoint unions of infinitely many size chains, at their laws, which are strictly
positive with computable rows, "the expected size is finite at every rule" and "the law is safe" are
`Π⁰₃`-complete; and in no member does one rule reach every rule. -/
theorem exists_isPiComplete_hasFiniteExpectedSize : ∃ ev : Code × ℕ → ℕ → Bool,
    ∃ hev : Computable₂ ev,
    (∀ c, IsPositiveLaw (sizeUnionLaw fun n ↦ ev (c, n))) ∧
    (sizeUnionPresentation hev).IsComputableRow (fun c ↦ (sizeUnionLaw fun n ↦ ev (c, n)).rows) ∧
    (∀ c S, ∃ R, ¬ (sizeUnion fun n ↦ ev (c, n)).Reach S R) ∧
    IsPiComplete 3 (fun c ↦ (sizeUnion fun n ↦ ev (c, n)).HasFiniteExpectedSize
      (sizeUnionLaw fun n ↦ ev (c, n)).rows) ∧
    IsPiComplete 3 (fun c ↦ (sizeUnion fun n ↦ ev (c, n)).IsSafeLaw
      (sizeUnionLaw fun n ↦ ev (c, n))) := by
  obtain ⟨ev, hev, he⟩ := exists_isPiComplete_forall_finite_events
  exact ⟨ev, hev, fun c ↦ isPositiveLaw_sizeUnionLaw _, isComputableRow_sizeUnionLaw hev,
    fun c S ↦ ⟨(S.1 + 1, S.2), fun h ↦ absurd (fst_eq_of_reach_sizeUnion h) (by simp)⟩,
    he.of_eq fun c ↦ (hasFiniteExpectedSize_sizeUnionLaw_iff _).symm,
    he.of_eq fun c ↦ ((and_iff_right (isPositiveLaw_sizeUnionLaw _)).trans
      (hasFiniteExpectedSize_sizeUnionLaw_iff _)).symm⟩

end EventChainWitness

end CountableSkeleton

end PricedGrammars
