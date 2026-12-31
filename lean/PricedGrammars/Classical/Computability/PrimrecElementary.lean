/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Elementary facts on primitive recursive functions and recursively enumerable predicates

Small facts about Mathlib's `Primrec` and `REPred` that are not tied to one construction: case
analysis on two optional values, the powers of two and the binary logarithm, a function on a
finite type read with a capped natural argument, the values of a finite family as a list, and
the search form of a recursively enumerable predicate.

## Main definitions

* `Finite.listOfFn`, `Finite.listOfFnEquiv` — the values of a finite family as a list, in an
  order chosen once, and the indices as the positions of the list.

## Main results

* `Primrec.option_elim₂` — a function of two optional values defined by the four cases is
  primitive recursive, under the hypothesis that its three nonconstant cases are.
* `Primrec.nat_two_pow`, `Primrec.nat_log_two` — the powers of two and the binary logarithm
  are primitive recursive.
* `Finite.getElem?_listOfFn` — the list of the values of a finite family holds the value at an
  index at the index's position.
* `Primrec.comp_min_fst` — a function of a natural number and an element of a finite coded
  type, read with the number capped at a fixed bound, is primitive recursive.
* `rePred_iff_exists_computable₂` — a predicate on a coded type is recursively enumerable
  exactly when it is the projection of a computable `Bool`-valued function of one more natural
  argument.

## Modeling decisions

* Primitive recursiveness, computability and recursive enumerability are Mathlib's `Primrec`,
  `Computable` and `REPred` on `Primcodable` types; the lemmas are stated in the namespaces of
  the objects they are about.
* `Finite.listOfFn` orders the index type through `Finite.equivFin`, which is a choice: the list
  is data that depends on it, and the only facts stated are its length, through
  `Finite.listOfFnEquiv`, and its entries, through `Finite.getElem?_listOfFn`.
* In `Primrec.comp_min_fst` the function `g` is arbitrary: with the first argument capped, it is
  read at finitely many points only.

## Scope

* The base of the powers and of the logarithm is two; no statement is made for another base.
* `Primrec.comp_min_fst` is stated for a cap on the first argument of a pair whose second
  component ranges over a finite type; without the cap nothing is stated.
* No statement is made about how `Finite.listOfFn` depends on the chosen order, and it is not
  claimed to be computable in the family.
* `rePred_iff_exists_computable₂` is stated for a search over `ℕ`.

## Tags

primitive recursive, recursively enumerable, binary logarithm, finite type, list
-/

@[expose] public section

/-! ### Case analysis, powers of two and the binary logarithm -/

/-- **Case analysis on two optional values is primitive recursive** when the three nonconstant
cases are. -/
theorem Primrec.option_elim₂ {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} {g : α → σ} {h : β → σ} (n : σ) (hf : Primrec₂ f) (hg : Primrec g)
    (hh : Primrec h) :
    Primrec₂ fun (c : Option α) (d : Option β) ↦ c.elim (d.elim n h) fun a ↦ d.elim (g a) (f a) :=
  Primrec.of_eq
    (Primrec.option_casesOn Primrec.fst
      (Primrec.option_casesOn Primrec.snd (Primrec.const n) (hh.comp Primrec.snd).to₂)
      (Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (hg.comp Primrec.snd)
        (hf.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
    fun ⟨c, d⟩ ↦ by cases c <;> cases d <;> rfl

/-- The powers of two are a primitive recursive function of the exponent. -/
theorem Primrec.nat_two_pow : Primrec fun n : ℕ ↦ 2 ^ n :=
  (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun n ↦ by
      change (fun b : ℕ ↦ 2 * b)^[n] 1 = 2 ^ n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

/-- The binary logarithm of a natural number is primitive recursive. -/
theorem Primrec.nat_log_two : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun v j ↦ 2 ^ j ≤ v) Primrec.id
    (Primrec.nat_le.comp (Primrec.nat_two_pow.comp Primrec.snd) Primrec.fst)).of_eq fun v ↦ by
      refine (Nat.findGreatest_eq_iff).2 ⟨Nat.log_le_self 2 v, fun h ↦ Nat.pow_log_le_self 2 ?_,
        fun n hn _ ↦ not_le.2 (Nat.lt_pow_of_log_lt one_lt_two hn)⟩
      rintro rfl
      exact h (Nat.log_zero_right 2)

/-! ### The values of a finite family as a list -/

namespace Finite

variable {ι β : Type*} [Finite ι]

/-- The **list of the values of a finite family**, in an order of the index type chosen once. -/
noncomputable def listOfFn (f : ι → β) : List β :=
  List.ofFn fun i : Fin (Nat.card ι) ↦ f ((Finite.equivFin ι).symm i)

/-- The indices of a finite family are the positions of the list of its values. -/
noncomputable def listOfFnEquiv (f : ι → β) : ι ≃ Fin (listOfFn f).length :=
  (Finite.equivFin ι).trans (finCongr List.length_ofFn.symm)

/-- The list of the values of a finite family holds the value at an index at the index's
position. -/
theorem getElem?_listOfFn (f : ι → β) (x : ι) :
    (listOfFn f)[(listOfFnEquiv f x : ℕ)]? = some (f x) := by
  have h : (listOfFnEquiv f x : ℕ) = (Finite.equivFin ι x : ℕ) := rfl
  rw [h, listOfFn, List.getElem?_ofFn, dif_pos (Finite.equivFin ι x).isLt, Fin.eta,
    Equiv.symm_apply_apply]

end Finite

/-- A function of a pair of a natural number and an element of a finite type, read with the
number capped at `N`, is primitive recursive. -/
theorem Primrec.comp_min_fst {β σ : Type*} [Primcodable β] [Finite β] [Primcodable σ] (N : ℕ)
    (g : ℕ × β → σ) : Primrec fun x : ℕ × β ↦ g (min x.1 N, x.2) :=
  (Primrec.dom_finite fun y : Fin (N + 1) × β ↦ g (y.1, y.2)).comp
    (Primrec.pair ((Primrec.fin_val_iff (f := fun x : ℕ × β ↦
      (⟨min x.1 N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1)))).1
      (Primrec.nat_min.comp Primrec.fst (Primrec.const N))) Primrec.snd)

/-! ### The search form of a recursively enumerable predicate -/

/-- **The search form of a recursively enumerable predicate**: `p` is recursively enumerable
exactly when `p a ↔ ∃ n, f a n = true` for a computable `Bool`-valued `f`. -/
theorem rePred_iff_exists_computable₂ {α : Type*} [Primcodable α] {p : α → Prop} :
    REPred p ↔ ∃ f : α → ℕ → Bool, Computable₂ f ∧ ∀ a, p a ↔ ∃ n, f a n = true := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
    refine ⟨fun a n ↦ (Nat.Partrec.Code.evaln n c (Encodable.encode a)).isSome, ?_, fun a ↦ ?_⟩
    · exact Primrec.option_isSome.to_comp.comp (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        ((Computable.snd.pair (Computable.const c)).pair
          (Computable.encode.comp Computable.fst)))
    · have h1 : p a ↔ (c.eval (Encodable.encode a)).Dom := by
        rw [hc]
        simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
        exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
      rw [h1, Part.dom_iff_mem]
      simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
      exact ⟨fun ⟨y, k, h⟩ ↦ ⟨k, y, h⟩, fun ⟨k, y, h⟩ ↦ ⟨y, k, h⟩⟩
  · rintro ⟨f, hf, h⟩
    have hr : Partrec fun a ↦ Nat.rfind (fun n ↦ Part.some (f a n) : ℕ →. Bool) :=
      Partrec.rfind hf.partrec₂
    exact hr.dom_re.of_eq fun a ↦
      (Nat.rfind_dom.trans
        ⟨fun ⟨n, hn, _⟩ ↦ ⟨n, (Part.mem_some_iff.1 hn).symm⟩,
          fun ⟨n, hn⟩ ↦ ⟨n, Part.mem_some_iff.2 hn.symm, fun _ ↦ trivial⟩⟩).trans (h a).symm
