/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.FinishingLawDecidable
public import PricedGrammars.Pricing.MaskGatePricing
import Mathlib.Data.List.GetD
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Pricing.ProductiveSupport

/-!
# Codes of finite grammars with a rational charge and rational shares

A finite grammar with a nonnegative rational charge and a nonnegative rational share at every
production is written down as a finite list: the code of the grammar with its shares, as the code
of a grammar with a rational number at every production, and the list of the charges. Whether the
charge is positive and the productions of positive share leave a productive grammar is a primitive
recursive test on the code, and every finite grammar with such data has a code.

## Main definitions

* `PricingCode` — the codes.
* `PricingCode.shares`, `PricingCode.charge` — the shares and the charge a code names, on the
  skeleton `LawCode.skeleton` of its first part.
* `PricingCode.solvedChargeAt`, `PricingCode.outputAt` — the solved charge at a rule number and the
  output probability at a rule number and a production number, `0` past the end of the lists.

## Main results

* `PricingCode.dataCheck_iff` — the test on codes reads: every rule has a production, the charge is
  positive, and the shares have a productive support.
* `PricingCode.primrecPred_dataCheck` — the test is primitive recursive.
* `PricingCode.computablePred_isPositiveCharge_and_hasProductiveSupport` — so whether the data are
  of this kind is decided.
* `PricingCode.exists_pricingCode` — every finite skeleton with a nonnegative rational charge and
  nonnegative rational shares has a code, up to a relabelling of rules and productions that keeps
  the multiplicities, the charge, the shares, the solved charge and the pricing output, and the
  productive support.

## Modeling decisions

* A pair `(a, b)` of natural numbers names `a / (b + 1)`, as in `LawCode.prob`; the shares are the
  numbers at the productions of the `LawCode`, and they need not be normalized.
* A charge missing from the list of charges is read as `0`, so the test refuses the code.
* The rules of a code are numbered from `0`, and so are the productions of each rule.

## Scope

* Nonnegative rational data on a finite grammar only.
* The surcharge a skeleton carries is not part of the code, whose skeleton has surcharge `0`: the
  solved charge and the pricing output depend on the skeleton through its multiplicities only
  (`PricingCode.exists_pricingCode`).

## Tags

pricing, code, rational data, primitive recursive, zero shares
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

/-- A **code of a finite grammar with a rational charge and rational shares**: a code of the
grammar with its shares, and for every rule the list of the pairs naming the charges of its
productions. -/
abbrev PricingCode : Type := LawCode × List (List (ℕ × ℕ))

namespace PricingCode

open LawCode

/-- The shares a code names. -/
def shares (c : PricingCode) (h : NoEmptyRow c.1) : (skeleton c.1 h).ProdFun := law c.1 h

/-- The pair naming the charge of production `p` of rule `i`; `(0, 0)` when there is none on the
list. -/
def chargePair (c : PricingCode) (i p : ℕ) : ℕ × ℕ := (c.2.getD i []).getD p (0, 0)

/-- The charge a code names, `0` at a production with no pair on the list. -/
def charge (c : PricingCode) (h : NoEmptyRow c.1) : (skeleton c.1 h).ProdFun :=
  fun i p ↦ (prob (c.chargePair i (Fin.val (n := (c.1.row i).length) p)) : ℝ)

/-- The solved charge at the rule with number `i`, and `0` when there is no such rule. It is the
from-zero solve at the code's charge and shares, which is `0` at a rule whose iterates are
unbounded. -/
def solvedChargeAt (c : PricingCode) (h : NoEmptyRow c.1) (i : ℕ) : ℝ :=
  if hi : i < c.1.length then (skeleton c.1 h).chargedLfp (c.charge h) (c.shares h) ⟨i, hi⟩ else 0

/-- The output probability of the production with number `p` of the rule with number `i`, and `0`
when there is no such production. -/
def outputAt (c : PricingCode) (h : NoEmptyRow c.1) (i p : ℕ) : ℝ :=
  if hi : i < c.1.length then
    if hp : p < (c.1.row i).length then
      (skeleton c.1 h).chart (c.charge h) (c.shares h) ⟨i, hi⟩ ⟨p, hp⟩ else 0 else 0

/-! ### The test on codes -/

/-- The code of the productions with a positive share. -/
def supportCode (c : LawCode) : LawCode := c.map fun l ↦ l.filter fun t ↦ t.2.1 ≠ 0

/-- The support code has as many rules as the code. -/
theorem length_supportCode (c : LawCode) : (supportCode c).length = c.length := by
  simp [supportCode]

/-- The rows of the support code are the productions of positive share of the rows. -/
theorem row_supportCode (c : LawCode) (i : ℕ) :
    (supportCode c).row i = (c.row i).filter fun t ↦ t.2.1 ≠ 0 := by
  rcases lt_or_ge i c.length with h | h
  · simp [supportCode, row, List.getD_eq_getElem?_getD, h]
  · simp [supportCode, row, List.getD_eq_getElem?_getD, h]

/-- **The test on a code**: every rule has a production, every charge is positive, every rule has a
production of positive share, and the productions of positive share form a productive skeleton. -/
def DataCheck (c : PricingCode) : Prop :=
  (NoEmptyRow c.1 ∧ ∀ i < c.1.length, ∀ p < (c.1.row i).length, (c.chargePair i p).1 ≠ 0) ∧
    NoEmptyRow (supportCode c.1) ∧ ProductiveCheck (supportCode c.1)

/-- The numbers of the references of a production are the rules with a nonzero multiplicity. -/
theorem mult_skeleton_ne_zero_iff (c : LawCode) (h : NoEmptyRow c) (i j : Fin c.length)
    (p : (skeleton c h).Production i) :
    (skeleton c h).mult i p j ≠ 0 ↔ (j : ℕ) ∈ ((c.row i).get p).1 := by
  change List.count _ _ ≠ 0 ↔ _
  rw [Ne, List.count_eq_zero, not_not]

/-- **The support code tests the support**: the shares of a code have a productive support exactly
when the support code passes the row check and the productivity test. -/
theorem hasProductiveSupport_law_iff (c : LawCode) (h : NoEmptyRow c) :
    (skeleton c h).HasProductiveSupport (law c h) ↔
      NoEmptyRow (supportCode c) ∧ ProductiveCheck (supportCode c) := by
  have hlen := length_supportCode c
  have hpos : ∀ i (p : (skeleton c h).Production i),
      p ∈ (skeleton c h).supportMask (law c h) i ↔ ((c.row i).get p).2.1 ≠ 0 := fun i p ↦ by
    rw [Skeleton.mem_supportMask, ← prob_pos_iff]
    exact Rat.cast_pos
  -- a production of positive share, and the same production on the support code
  have hto : ∀ i (p : (skeleton c h).Production i), ((c.row i).get p).2.1 ≠ 0 →
      ∃ q : Fin ((supportCode c).row i).length,
        ((supportCode c).row i).get q = (c.row i).get p := fun i p hp ↦ by
    refine List.get_of_mem ?_
    rw [row_supportCode, List.mem_filter]
    exact ⟨List.get_mem _ _, by simpa using hp⟩
  have hfrom : ∀ (i : Fin c.length) (q : Fin ((supportCode c).row i).length),
      ∃ p : (skeleton c h).Production i, ((c.row i).get p).2.1 ≠ 0 ∧
        (c.row i).get p = ((supportCode c).row i).get q := fun i q ↦ by
    have hq : ((supportCode c).row i).get q ∈ c.row i ∧
        (((supportCode c).row i).get q).2.1 ≠ 0 := by
      have h1 : ((supportCode c).row i).get q ∈ (c.row i).filter fun t ↦ t.2.1 ≠ 0 := by
        rw [← row_supportCode]
        exact List.get_mem _ _
      simpa using List.mem_filter.1 h1
    obtain ⟨p, hp⟩ := List.get_of_mem hq.1
    exact ⟨p, hp ▸ hq.2, hp⟩
  constructor
  · rintro ⟨hA, hprod⟩
    have hN : NoEmptyRow (supportCode c) := fun i hi hrow ↦ by
      have hi' : i < c.length := hlen ▸ List.mem_range.1 hi
      obtain ⟨p, hp⟩ := hA ⟨i, hi'⟩
      obtain ⟨q, -⟩ := hto ⟨i, hi'⟩ p ((hpos _ p).1 hp)
      rw [hrow] at q
      exact q.elim0
    refine ⟨hN, (productiveCheck_iff _ hN).2 fun j ↦ ?_⟩
    have key := (hprod (Fin.cast hlen j)).of_map
      (G := (skeleton c h).maskSub ((skeleton c h).supportOf (law c h) hA))
      (H := skeleton (supportCode c) hN) (Fin.cast hlen.symm) fun i p ↦ by
        obtain ⟨q, hq⟩ := hto i p.1 ((hpos i p.1).1 p.2)
        refine ⟨q, fun T hT ↦ ⟨Fin.cast hlen T, rfl, ?_⟩⟩
        have h1 := (mult_skeleton_ne_zero_iff (supportCode c) hN (Fin.cast hlen.symm i) T q).1 hT
        exact (mult_skeleton_ne_zero_iff c h i (Fin.cast hlen T) p.1).2 (hq ▸ h1)
    exact key
  · rintro ⟨hN, hcheck⟩
    have hprod := (productiveCheck_iff _ hN).1 hcheck
    have hA : (skeleton c h).IsKeptSet ((skeleton c h).supportMask (law c h)) := fun i ↦ by
      have hne := hN i (List.mem_range.2 (hlen.symm ▸ i.2))
      obtain ⟨p, hp, -⟩ := hfrom i ⟨0, List.length_pos_iff.2 hne⟩
      exact ⟨p, (hpos i p).2 hp⟩
    refine ⟨hA, fun i ↦ ?_⟩
    have key := (hprod (Fin.cast hlen.symm i)).of_map (G := skeleton (supportCode c) hN)
      (H := (skeleton c h).maskSub ((skeleton c h).supportOf (law c h) hA))
      (Fin.cast hlen) fun j q ↦ by
        obtain ⟨p, hp, hpq⟩ := hfrom (Fin.cast hlen j) q
        refine ⟨⟨p, (hpos _ p).2 hp⟩, fun T hT ↦ ⟨Fin.cast hlen.symm T, rfl, ?_⟩⟩
        have h1 := (mult_skeleton_ne_zero_iff c h (Fin.cast hlen j) T p).1 hT
        exact (mult_skeleton_ne_zero_iff (supportCode c) hN j (Fin.cast hlen.symm T) q).2
          (hpq ▸ h1)
    exact key

/-- **The test reads the data**: a code passes exactly when no rule of its list has an empty list of
productions, the charge is positive at every production, and the shares have a productive
support. -/
theorem dataCheck_iff (c : PricingCode) :
    c.DataCheck ↔ ∃ h : NoEmptyRow c.1, (skeleton c.1 h).IsPositiveCharge (c.charge h) ∧
      (skeleton c.1 h).HasProductiveSupport (c.shares h) := by
  have hch : ∀ h : NoEmptyRow c.1, (skeleton c.1 h).IsPositiveCharge (c.charge h) ↔
      ∀ i < c.1.length, ∀ p < (c.1.row i).length, (c.chargePair i p).1 ≠ 0 := fun h ↦ by
    have : ∀ i p, 0 < (prob (c.chargePair i p) : ℝ) ↔ (c.chargePair i p).1 ≠ 0 := fun i p ↦ by
      rw [← prob_pos_iff, Rat.cast_pos]
    exact ⟨fun H i hi p hp ↦ (this i p).1 (H ⟨i, hi⟩ ⟨p, hp⟩), fun H i p ↦
      (this _ _).2 (H i i.2 _ (Fin.is_lt (n := (c.1.row i).length) p))⟩
  constructor
  · rintro ⟨⟨h, h1⟩, h2⟩
    exact ⟨h, (hch h).2 h1, (hasProductiveSupport_law_iff c.1 h).2 h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨h, (hch h).1 h1⟩, (hasProductiveSupport_law_iff c.1 h).1 h2⟩

section Primrec

open Primrec

/-- The rows of a code are primitive recursive in the code and the rule number. -/
theorem primrec₂_row : Primrec₂ fun (c : LawCode) (i : ℕ) ↦ c.row i := list_getD []

/-- The pair naming a charge is primitive recursive in the code and the numbers of the rule and
the production. -/
theorem primrec_chargePair : Primrec fun x : PricingCode × ℕ × ℕ ↦ x.1.chargePair x.2.1 x.2.2 :=
  (list_getD (0, 0)).comp ((list_getD []).comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)

/-- The support code is primitive recursive. -/
theorem primrec_supportCode : Primrec supportCode := by
  have h : PrimrecPred fun t : List ℕ × (ℕ × ℕ) ↦ t.2.1 ≠ 0 :=
    (Primrec.eq.comp (fst.comp snd) (const 0)).not
  exact list_map Primrec.id ((listFilter h).comp snd).to₂

/-- **The test on codes is primitive recursive.** -/
theorem primrecPred_dataCheck : PrimrecPred DataCheck := by
  have h1 : PrimrecRel fun (p : ℕ) (y : PricingCode × ℕ) ↦ (y.1.chargePair y.2 p).1 ≠ 0 :=
    (Primrec.eq.comp (fst.comp (primrec_chargePair.comp
      ((fst.comp snd).pair ((snd.comp snd).pair fst)))) (const 0)).not
  have h2 : PrimrecRel fun (i : ℕ) (c : PricingCode) ↦
      ∀ p ∈ List.range (c.1.row i).length, (c.chargePair i p).1 ≠ 0 :=
    h1.forall_mem_list.comp (list_range.comp (list_length.comp
      (primrec₂_row.comp (fst.comp snd) fst))) (snd.pair fst)
  have h3 : PrimrecPred fun c : PricingCode ↦ ∀ i < c.1.length,
      ∀ p < (c.1.row i).length, (c.chargePair i p).1 ≠ 0 :=
    (h2.forall_mem_list.comp (list_range.comp (list_length.comp fst)) Primrec.id).of_eq
      fun c ↦ by simp only [List.mem_range, id]
  exact ((primrecPred_noEmptyRow.comp fst).and h3).and
    ((primrecPred_noEmptyRow.comp (primrec_supportCode.comp fst)).and
      (primrecPred_productiveCheck.comp (primrec_supportCode.comp fst)))

end Primrec

/-- **The kind of the data is decided**: whether every rule of a code has a production, the charge
is positive, and the shares have a productive support. -/
theorem computablePred_isPositiveCharge_and_hasProductiveSupport :
    ComputablePred fun c : PricingCode ↦ ∃ h : NoEmptyRow c.1,
      (skeleton c.1 h).IsPositiveCharge (c.charge h) ∧
        (skeleton c.1 h).HasProductiveSupport (c.shares h) :=
  primrecPred_dataCheck.computablePred.of_eq dataCheck_iff

/-! ### Every finite grammar with rational data has a code -/

/-- **Every finite skeleton with a nonnegative rational charge and nonnegative rational shares has a
code**, up to a relabelling of the rules and of the productions of each rule. The relabelling keeps
the multiplicities, the charge and the shares, and with them the from-zero solve
`Skeleton.chargedLfp`, the pricing output at it, the positivity of the charge and the productive
support. Where the charge is not positive or the support not productive the solve may be a default
value (`0` at a rule whose iterates are unbounded), equal on both sides. -/
theorem exists_pricingCode {V : Type*} [Fintype V] (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p) (hγq : ∀ R p, ∃ q : ℚ, (q : ℝ) = γ R p)
    (hmq : ∀ R p, ∃ q : ℚ, (q : ℝ) = m R p) :
    ∃ c : PricingCode, ∃ h : NoEmptyRow c.1, ∃ e : V ≃ Fin c.1.length,
      ∃ ι : ∀ R, G.Production R ≃ (skeleton c.1 h).Production (e R),
        (∀ R p S, (skeleton c.1 h).mult (e R) (ι R p) (e S) = G.mult R p S) ∧
        (∀ R p, c.charge h (e R) (ι R p) = γ R p) ∧ (∀ R p, c.shares h (e R) (ι R p) = m R p) ∧
        (∀ R, (skeleton c.1 h).chargedLfp (c.charge h) (c.shares h) (e R) = G.chargedLfp γ m R) ∧
        (∀ R p, (skeleton c.1 h).chart (c.charge h) (c.shares h) (e R) (ι R p) =
          G.chart γ m R p) ∧
        ((skeleton c.1 h).IsPositiveCharge (c.charge h) ↔ G.IsPositiveCharge γ) ∧
        ((skeleton c.1 h).HasProductiveSupport (c.shares h) ↔ G.HasProductiveSupport m) := by
  obtain ⟨d, h, e, ι, hmult, hlaw⟩ := exists_lawCode G m hm hmq
  choose q hq using hγq
  let l : List (List (ℕ × ℕ)) := List.ofFn fun i : Fin d.length ↦
    List.ofFn fun p : Fin (d.row (e (e.symm i))).length ↦
      RatMatrixCode.pairOf (q (e.symm i) ((ι (e.symm i)).symm p))
  have hc : ∀ R (p : G.Production R), charge (d, l) h (e R) (ι R p) = γ R p := fun R p ↦ by
    have h0 : (0 : ℚ) ≤ q R p := by exact_mod_cast (hq R p).symm ▸ hγ R p
    have h1 : l.getD (e R) [] = List.ofFn fun p : Fin (d.row (e R)).length ↦
        RatMatrixCode.pairOf (q R ((ι R).symm p)) := by
      rw [List.getD_eq_getElem _ _ (by simp [l])]
      simp only [l, List.getElem_ofFn, Fin.eta]
      rw [e.symm_apply_apply]
    have h2 : chargePair (d, l) (e R) (Fin.val (n := (d.row (e R)).length) (ι R p)) =
        RatMatrixCode.pairOf (q R p) := by
      have hlt := Fin.is_lt (n := (d.row (e R)).length) (ι R p)
      rw [chargePair, h1, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
      exact congrArg (fun x ↦ RatMatrixCode.pairOf (q R x)) ((ι R).symm_apply_apply p)
    rw [← hq R p, ← prob_pairOf h0, ← h2]
    rfl
  have hγe : (fun R p ↦ charge (d, l) h (e R) (ι R p)) = γ := funext fun R ↦ funext (hc R)
  have hme : (fun R p ↦ shares (d, l) h (e R) (ι R p)) = m := funext fun R ↦ funext (hlaw R)
  refine ⟨(d, l), h, e, ι, hmult, hc, hlaw, fun R ↦ ?_, fun R p ↦ ?_, ?_,
    Skeleton.hasProductiveSupport_iff_of_equiv e ι hmult hlaw⟩
  · have := Skeleton.chargedLfp_comap (e := ι) e.injective hmult
      (fun _ _ T _ ↦ e.surjective T) (charge (d, l) h) (shares (d, l) h) R
    rw [hγe, hme] at this
    exact this.symm
  · have := Skeleton.chart_comap (e := ι) e.injective hmult
      (fun _ _ T _ ↦ e.surjective T) (charge (d, l) h) (shares (d, l) h) R p
    rw [hγe, hme] at this
    exact this.symm
  · constructor
    · exact fun H R p ↦ hc R p ▸ H (e R) (ι R p)
    · intro H T p
      obtain ⟨R, rfl⟩ := e.surjective T
      obtain ⟨p, rfl⟩ := (ι R).surjective p
      exact (hc R p).symm ▸ H R p

end PricingCode

end PricedGrammars
