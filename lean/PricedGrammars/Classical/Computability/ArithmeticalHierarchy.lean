/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Reduce
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# The arithmetical hierarchy of predicates on coded types

A predicate on a coded type is `Σ⁰₀` when it is computable, and `Σ⁰ₙ₊₁` when it has the form
"some `k` has `r a k`" with the failure of `r` in `Σ⁰ₙ`. A predicate is `Π⁰ₙ` when its failure is
`Σ⁰ₙ`. So `Σ⁰₁` is "recursively enumerable", `Π⁰₂` is "for every `k`, a recursively enumerable
condition", and the levels go on by alternating the two quantifiers. The file proves the closure
rules by which a question is placed at a level, and that every level from the first on holds a
complete predicate, which is not at the dual level: the hierarchy does not collapse.

## Main definitions

* `ArithmeticalHierarchy.IsSigma n p`, `ArithmeticalHierarchy.IsPi n p` — the levels `Σ⁰ₙ` and
  `Π⁰ₙ`.
* `ArithmeticalHierarchy.IsSigmaComplete n p`, `ArithmeticalHierarchy.IsPiComplete n p` — at the
  level, and every predicate of the level on a coded type reduces to `p` by a computable map.
* `ArithmeticalHierarchy.universal n` — on pairs of a code and a number, the predicate that lists
  every `Σ⁰ₙ₊₁` predicate.

## Main results

* `isSigma_one_iff`, `isPi_one_iff` — the first level is recursive enumerability of the predicate
  and of its failure.
* `IsSigma.comp`, `IsSigma.and`, `IsSigma.or`, `IsSigma.exists`, `IsPi.forall` and their duals —
  closure under computable substitution, under "and" and "or" at every level, and from the first
  level on under the level's own quantifier over any coded type.
* `IsSigma.isPi_succ`, `IsSigma.succ`, `IsPi.isSigma_succ`, `IsPi.succ` — each level is contained
  in both levels above it.
* `isSigmaComplete_universal`, `IsSigmaComplete.not_isPi`, `IsPiComplete.not_isSigma` — complete
  predicates exist at every level from the first on, and none is at the dual level.
* `isPiComplete_forall_eval_dom` — "the program halts on every input" is `Π⁰₂`-complete.

## Modeling decisions

* **Level zero is the computable predicates.** This is the usual convention (Mathlib's
  `ComputablePred`); it makes the first level Mathlib's `REPred`, which is a theorem here and not
  the definition.
* **One quantifier at a time, over `ℕ`.** The definition quantifies over natural numbers;
  `IsSigma.exists` and `IsPi.forall` show that any coded type gives the same levels.
* **Complete means for many-one reductions**, Mathlib's `ManyOneReducible`, and includes membership
  in the level. The reduced predicates range over the coded types in `Type`, and
  `IsSigma.exists_code` gives the reduction to the universal predicate in every universe.

## Scope

* Only predicates with a coded parameter are placed. Relative levels (over an oracle) and levels of
  subsets of the reals are not treated.
* Complete predicates are given from the first level on. At level zero nothing is claimed.

## References

* R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 4.

## Tags

arithmetical hierarchy, many-one reduction, complete predicate, recursively enumerable
-/

@[expose] public section

open Nat.Partrec Encodable

namespace ArithmeticalHierarchy

universe u v

/-- **The level `Σ⁰ₙ`**: computable at `n = 0`; at `n + 1`, "some `k` has `r a k`" where the failure
of `r` is at level `Σ⁰ₙ`. -/
def IsSigma : ℕ → ∀ {α : Type u} [Primcodable α], (α → Prop) → Prop
  | 0, _, _, p => ComputablePred p
  | n + 1, α, _, p => ∃ r : α → ℕ → Prop,
      IsSigma n (fun x : α × ℕ ↦ ¬ r x.1 x.2) ∧ ∀ a, p a ↔ ∃ k, r a k

/-- **The level `Π⁰ₙ`**: the failure of the predicate is `Σ⁰ₙ`. -/
def IsPi (n : ℕ) {α : Type u} [Primcodable α] (p : α → Prop) : Prop := IsSigma n fun a ↦ ¬ p a

/-- **Complete at `Σ⁰ₙ`**: at the level, and every predicate of the level reduces to it by a
computable map. -/
def IsSigmaComplete (n : ℕ) {α : Type u} [Primcodable α] (p : α → Prop) : Prop :=
  IsSigma n p ∧ ∀ {β : Type} [Primcodable β] (q : β → Prop), IsSigma n q → q ≤₀ p

/-- **Complete at `Π⁰ₙ`**: at the level, and every predicate of the level reduces to it by a
computable map. -/
def IsPiComplete (n : ℕ) {α : Type u} [Primcodable α] (p : α → Prop) : Prop :=
  IsPi n p ∧ ∀ {β : Type} [Primcodable β] (q : β → Prop), IsPi n q → q ≤₀ p

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β] {n : ℕ}

/-! ### First rules -/

theorem IsSigma.of_eq {p q : α → Prop} (h : IsSigma n p) (e : ∀ a, p a ↔ q a) : IsSigma n q :=
  (funext fun a ↦ propext (e a) : p = q) ▸ h

theorem IsPi.of_eq {p q : α → Prop} (h : IsPi n p) (e : ∀ a, p a ↔ q a) : IsPi n q :=
  IsSigma.of_eq h fun a ↦ not_congr (e a)

theorem isPi_not_iff {p : α → Prop} : IsPi n (fun a ↦ ¬ p a) ↔ IsSigma n p :=
  ⟨fun h ↦ IsSigma.of_eq h fun _ ↦ not_not, fun h ↦ IsSigma.of_eq h fun _ ↦ not_not.symm⟩

theorem isSigma_not_iff {p : α → Prop} : IsSigma n (fun a ↦ ¬ p a) ↔ IsPi n p := Iff.rfl

/-- `Π⁰ₙ₊₁` is "for every `k`, a `Σ⁰ₙ` condition". -/
theorem isPi_succ_iff {p : α → Prop} : IsPi (n + 1) p ↔
    ∃ r : α → ℕ → Prop, IsSigma n (fun x : α × ℕ ↦ r x.1 x.2) ∧ ∀ a, p a ↔ ∀ k, r a k := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨fun a k ↦ ¬ r a k, hr, fun a ↦
      not_not.symm.trans ((not_congr (h a)).trans not_exists)⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨fun a k ↦ ¬ r a k, hr.of_eq fun _ ↦ not_not.symm, fun a ↦
      (not_congr (h a)).trans not_forall⟩

/-- **The first level is recursive enumerability.** -/
theorem isSigma_one_iff {p : α → Prop} : IsSigma 1 p ↔ REPred p := by
  rw [rePred_iff_exists_computable₂]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨g, hg, hr⟩ := ComputablePred.computable_iff.1 hr
    refine ⟨fun a k ↦ !g (a, k), (Primrec.not.to_comp.comp hg).to₂, fun a ↦ (h a).trans
      (exists_congr fun k ↦ ?_)⟩
    have := congrFun hr (a, k)
    simp only [eq_iff_iff] at this
    rw [← not_iff_not, this]
    simp
  · rintro ⟨f, hf, h⟩
    refine ⟨fun a k ↦ f a k = true, ComputablePred.computable_iff.2 ⟨fun x ↦ !f x.1 x.2,
      Primrec.not.to_comp.comp hf, ?_⟩, h⟩
    funext x
    simp

/-- The dual first level: the failure is recursively enumerable. -/
theorem isPi_one_iff {p : α → Prop} : IsPi 1 p ↔ REPred fun a ↦ ¬ p a := isSigma_one_iff

/-- **`Σ⁰ₙ` is closed under computable substitution.** -/
theorem IsSigma.comp : ∀ {n : ℕ} {α : Type u} {β : Type v} [Primcodable α] [Primcodable β]
    {p : β → Prop}, IsSigma n p → ∀ {f : α → β}, Computable f → IsSigma n fun a ↦ p (f a)
  | 0, _, _, _, _, p, h, f, hf => by
    obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 h
    exact ComputablePred.computable_iff.2 ⟨fun a ↦ g (f a), hg.comp hf, rfl⟩
  | _ + 1, _, _, _, _, _, ⟨r, hr, h⟩, f, hf => ⟨fun a k ↦ r (f a) k,
      IsSigma.comp hr ((hf.comp Computable.fst).pair Computable.snd), fun a ↦ h (f a)⟩

/-- **`Π⁰ₙ` is closed under computable substitution.** -/
theorem IsPi.comp {p : β → Prop} (h : IsPi n p) {f : α → β} (hf : Computable f) :
    IsPi n fun a ↦ p (f a) := IsSigma.comp h hf

/-! ### Each level lies in the two levels above it -/

/-- **A `Σ⁰ₙ` predicate is `Π⁰ₙ₊₁`.** -/
theorem IsSigma.isPi_succ {p : α → Prop} (h : IsSigma n p) : IsPi (n + 1) p :=
  isPi_succ_iff.2 ⟨fun a _ ↦ p a, h.comp Computable.fst, fun _ ↦ (forall_const ℕ).symm⟩

/-- **A `Π⁰ₙ` predicate is `Σ⁰ₙ₊₁`.** -/
theorem IsPi.isSigma_succ {p : α → Prop} (h : IsPi n p) : IsSigma (n + 1) p :=
  isPi_not_iff.1 (IsSigma.isPi_succ h)

/-- **A `Σ⁰ₙ` predicate is `Σ⁰ₙ₊₁`.** -/
theorem IsSigma.succ : ∀ {n : ℕ} {α : Type u} [Primcodable α] {p : α → Prop},
    IsSigma n p → IsSigma (n + 1) p
  | 0, _, _, _, h => IsPi.isSigma_succ (ComputablePred.not h)
  | _ + 1, _, _, _, ⟨r, hr, h⟩ => ⟨r, IsSigma.succ hr, h⟩

/-- **A `Π⁰ₙ` predicate is `Π⁰ₙ₊₁`.** -/
theorem IsPi.succ {p : α → Prop} (h : IsPi n p) : IsPi (n + 1) p := IsSigma.succ h

/-! ### Conjunction and disjunction -/

theorem isSigma_and_or : ∀ (n : ℕ) {α : Type u} [Primcodable α] {p q : α → Prop},
    IsSigma n p → IsSigma n q → IsSigma n (fun a ↦ p a ∧ q a) ∧ IsSigma n (fun a ↦ p a ∨ q a)
  | 0, _, _, _, _, hp, hq => by
    obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
    obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
    exact ⟨ComputablePred.computable_iff.2 ⟨fun a ↦ f a && g a,
        Primrec.and.to_comp.comp hf hg, by simp⟩,
      ComputablePred.computable_iff.2 ⟨fun a ↦ f a || g a,
        Primrec.or.to_comp.comp hf hg, by simp⟩⟩
  | n + 1, α, _, _, _, ⟨r, hr, hp⟩, ⟨s, hs, hq⟩ => by
    have hu : Computable fun x : α × ℕ ↦ (x.1, x.2.unpair.1) :=
      Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have hv : Computable fun x : α × ℕ ↦ (x.1, x.2.unpair.2) :=
      Computable.fst.pair (Computable.snd.comp (Computable.unpair.comp Computable.snd))
    refine ⟨⟨fun a k ↦ r a k.unpair.1 ∧ s a k.unpair.2,
      (isSigma_and_or n (hr.comp hu) (hs.comp hv)).2.of_eq fun _ ↦ not_and_or.symm, fun a ↦ ?_⟩,
      ⟨fun a k ↦ r a k ∨ s a k, (isSigma_and_or n hr hs).1.of_eq fun _ ↦ not_or.symm,
        fun a ↦ ((or_congr (hp a) (hq a)).trans exists_or.symm)⟩⟩
    refine (and_congr (hp a) (hq a)).trans ?_
    exact ⟨fun ⟨⟨k, hk⟩, l, hl⟩ ↦ ⟨Nat.pair k l, by simpa using ⟨hk, hl⟩⟩,
      fun ⟨k, h1, h2⟩ ↦ ⟨⟨_, h1⟩, _, h2⟩⟩

/-- **`Σ⁰ₙ` is closed under "and".** -/
theorem IsSigma.and {p q : α → Prop} (hp : IsSigma n p) (hq : IsSigma n q) :
    IsSigma n fun a ↦ p a ∧ q a := (isSigma_and_or n hp hq).1

/-- **`Σ⁰ₙ` is closed under "or".** -/
theorem IsSigma.or {p q : α → Prop} (hp : IsSigma n p) (hq : IsSigma n q) :
    IsSigma n fun a ↦ p a ∨ q a := (isSigma_and_or n hp hq).2

/-- **`Π⁰ₙ` is closed under "and".** -/
theorem IsPi.and {p q : α → Prop} (hp : IsPi n p) (hq : IsPi n q) : IsPi n fun a ↦ p a ∧ q a :=
  (IsSigma.or hp hq).of_eq fun _ ↦ not_and_or.symm

/-- **`Π⁰ₙ` is closed under "or".** -/
theorem IsPi.or {p q : α → Prop} (hp : IsPi n p) (hq : IsPi n q) : IsPi n fun a ↦ p a ∨ q a :=
  (IsSigma.and hp hq).of_eq fun _ ↦ not_or.symm

/-! ### The level's own quantifier over a coded type -/

/-- **`Σ⁰ₙ₊₁` is closed under "some `b`"**, `b` in any coded type. -/
theorem IsSigma.exists {p : α → β → Prop} (h : IsSigma (n + 1) fun x : α × β ↦ p x.1 x.2) :
    IsSigma (n + 1) fun a ↦ ∃ b, p a b := by
  obtain ⟨r, hr, h⟩ := h
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · refine IsSigma.of_eq (p := fun _ ↦ False) ?_ fun a ↦ by simp
    clear hr h
    induction n with
    | zero => exact IsSigma.succ (ComputablePred.computable_iff.2
        ⟨fun _ ↦ false, Computable.const _, by simp⟩)
    | succ n ih => exact IsSigma.succ ih
  let g : ℕ → β := fun k ↦ (decode k).getD b₀
  have hg : Computable g := Computable.option_getD Computable.decode (Computable.const b₀)
  refine ⟨fun a k ↦ r (a, g k.unpair.1) k.unpair.2, hr.comp
    ((Computable.fst.pair (hg.comp (Computable.fst.comp (Computable.unpair.comp
      Computable.snd)))).pair (Computable.snd.comp (Computable.unpair.comp Computable.snd))),
    fun a ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨_, (h (a, g k.unpair.1)).2 ⟨_, hk⟩⟩⟩⟩
  obtain ⟨k, hk⟩ := (h (a, b)).1 hb
  exact ⟨Nat.pair (encode b) k, by simpa [g] using hk⟩

/-- **`Π⁰ₙ₊₁` is closed under "every `b`"**, `b` in any coded type. -/
theorem IsPi.forall {p : α → β → Prop} (h : IsPi (n + 1) fun x : α × β ↦ p x.1 x.2) :
    IsPi (n + 1) fun a ↦ ∀ b, p a b :=
  (IsSigma.exists (p := fun a b ↦ ¬ p a b) h).of_eq fun _ ↦ not_forall.symm

/-- "For every `b`, a `Σ⁰ₙ` condition" is `Π⁰ₙ₊₁`, `b` in any coded type. -/
theorem IsSigma.forall {p : α → β → Prop} (h : IsSigma n fun x : α × β ↦ p x.1 x.2) :
    IsPi (n + 1) fun a ↦ ∀ b, p a b := h.isPi_succ.forall

/-- "For some `b`, a `Π⁰ₙ` condition" is `Σ⁰ₙ₊₁`, `b` in any coded type. -/
theorem IsPi.exists {p : α → β → Prop} (h : IsPi n fun x : α × β ↦ p x.1 x.2) :
    IsSigma (n + 1) fun a ↦ ∃ b, p a b := h.isSigma_succ.exists

/-! ### Complete predicates -/

theorem IsSigmaComplete.of_eq {p q : α → Prop} (h : IsSigmaComplete n p) (e : ∀ a, p a ↔ q a) :
    IsSigmaComplete n q := (funext fun a ↦ propext (e a) : p = q) ▸ h

theorem IsPiComplete.of_eq {p q : α → Prop} (h : IsPiComplete n p) (e : ∀ a, p a ↔ q a) :
    IsPiComplete n q := (funext fun a ↦ propext (e a) : p = q) ▸ h

/-- The failure of a `Σ⁰ₙ`-complete predicate is `Π⁰ₙ`-complete. -/
theorem IsSigmaComplete.not {p : α → Prop} (h : IsSigmaComplete n p) :
    IsPiComplete n fun a ↦ ¬ p a := by
  refine ⟨isPi_not_iff.2 h.1, fun q hq ↦ ?_⟩
  obtain ⟨f, hf, hfq⟩ := h.2 (fun b ↦ ¬ q b) hq
  exact ⟨f, hf, fun b ↦ not_not.symm.trans (not_congr (hfq b))⟩

/-- The failure of a `Π⁰ₙ`-complete predicate is `Σ⁰ₙ`-complete. -/
theorem IsPiComplete.not {p : α → Prop} (h : IsPiComplete n p) :
    IsSigmaComplete n fun a ↦ ¬ p a := by
  refine ⟨h.1, fun q hq ↦ ?_⟩
  obtain ⟨f, hf, hfq⟩ := h.2 (fun b ↦ ¬ q b) (isPi_not_iff.2 hq)
  exact ⟨f, hf, fun b ↦ not_not.symm.trans (not_congr (hfq b))⟩

/-- A predicate at `Π⁰ₙ` to which a `Π⁰ₙ`-complete one reduces is `Π⁰ₙ`-complete. -/
theorem IsPiComplete.of_reducible {q : β → Prop} {p : α → Prop} (hq : IsPiComplete n q)
    (hp : IsPi n p) (h : q ≤₀ p) : IsPiComplete n p :=
  ⟨hp, fun q' hq' ↦ (hq.2 q' hq').trans h⟩

/-- **The universal predicate of the level `Σ⁰ₙ₊₁`** on pairs of a code and a number: at `n = 0`,
"the program halts on the input"; at `n + 1`, "for some `k`, the pair of the program and the input
with `k` joined to it fails the universal predicate of the level below". -/
def universal : ℕ → Code × ℕ → Prop
  | 0, x => (x.1.eval x.2).Dom
  | n + 1, x => ∃ k, ¬ universal n (x.1, Nat.pair x.2 k)

theorem isSigma_universal : ∀ n, IsSigma (n + 1) (universal n)
  | 0 => isSigma_one_iff.2 (Code.eval_part.comp Computable.fst Computable.snd).dom_re
  | n + 1 => ⟨fun x k ↦ ¬ universal n (x.1, Nat.pair x.2 k),
      ((isSigma_universal n).comp ((Computable.fst.comp Computable.fst).pair
        (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst)
          Computable.snd))).of_eq fun _ ↦ not_not.symm, fun _ ↦ Iff.rfl⟩

/-- **Enumeration**: every `Σ⁰ₙ₊₁` predicate is the universal predicate at some code. -/
theorem IsSigma.exists_code : ∀ {n : ℕ} {β : Type v} [Primcodable β] {q : β → Prop},
    IsSigma (n + 1) q → ∃ c : Code, ∀ b, q b ↔ universal n (c, encode b)
  | 0, β, _, q, h => by
    have hq := isSigma_one_iff.1 h
    have hg : Partrec fun x : ℕ ↦ ((decode (α := β) x : Option β) : Part β).bind fun b ↦
        (Part.assert (q b) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ) :=
      (Computable.ofOption Computable.decode).bind
        ((hq.comp Computable.snd).map (Computable.const 0).to₂).to₂
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hg)
    refine ⟨c, fun b ↦ ?_⟩
    change q b ↔ (c.eval (encode b)).Dom
    rw [hc]
    simp only [encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
    exact ⟨fun h ↦ ⟨by simpa using h, trivial⟩, fun h ↦ by simpa using h.1⟩
  | n + 1, _, _, _, ⟨r, hr, h⟩ => by
    obtain ⟨c, hc⟩ := hr.exists_code
    refine ⟨c, fun b ↦ (h b).trans (exists_congr fun k ↦ ?_)⟩
    exact not_not.symm.trans (not_congr (hc (b, k)))

/-- **The universal predicate of the level `Σ⁰ₙ₊₁` is `Σ⁰ₙ₊₁`-complete**, so every level from the
first on has a complete predicate. -/
theorem isSigmaComplete_universal (n : ℕ) : IsSigmaComplete (n + 1) (universal n) := by
  refine ⟨isSigma_universal n, fun q hq ↦ ?_⟩
  obtain ⟨c, hc⟩ := hq.exists_code
  exact ⟨fun b ↦ (c, encode b), (Computable.const c).pair Computable.encode, hc⟩

/-- The universal predicate is not at the dual level (the diagonal argument). -/
theorem not_isPi_universal (n : ℕ) : ¬ IsPi (n + 1) (universal n) := by
  intro h
  obtain ⟨c, hc⟩ := (IsSigma.comp h (f := fun c : Code ↦ (c, encode c))
    (Computable.id.pair Computable.encode)).exists_code
  exact iff_not_self (hc c).symm

/-- **The levels are strict**: a `Σ⁰ₙ₊₁`-complete predicate is not `Π⁰ₙ₊₁`. -/
theorem IsSigmaComplete.not_isPi {p : α → Prop} (h : IsSigmaComplete (n + 1) p) :
    ¬ IsPi (n + 1) p := by
  intro hp
  obtain ⟨f, hf, hfq⟩ := h.2 _ (isSigma_universal n)
  exact not_isPi_universal n ((hp.comp hf).of_eq fun x ↦ (hfq x).symm)

/-- **The levels are strict**: a `Π⁰ₙ₊₁`-complete predicate is not `Σ⁰ₙ₊₁`. -/
theorem IsPiComplete.not_isSigma {p : α → Prop} (h : IsPiComplete (n + 1) p) :
    ¬ IsSigma (n + 1) p := fun hp ↦ h.not.not_isPi (isPi_not_iff.2 hp)

/-- A complete predicate at `Σ⁰ₙ₊₁` on the codes alone. -/
theorem exists_isSigmaComplete_code (n : ℕ) : ∃ p : Code → Prop, IsSigmaComplete (n + 1) p := by
  have hg : Computable fun c : Code ↦
      (Denumerable.ofNat Code (encode c).unpair.1, (encode c).unpair.2) := by
    have h : Computable fun c : Code ↦ (encode c).unpair :=
      Computable.unpair.comp Computable.encode
    exact ((Computable.ofNat Code).comp (Computable.fst.comp h)).pair (Computable.snd.comp h)
  refine ⟨_, (isSigma_universal n).comp hg, fun q hq ↦ ?_⟩
  obtain ⟨c, hc⟩ := hq.exists_code
  refine ⟨fun b ↦ Denumerable.ofNat Code (Nat.pair (encode c) (encode b)),
    (Computable.ofNat Code).comp (Primrec₂.natPair.to_comp.comp (Computable.const _)
      Computable.encode), fun b ↦ (hc b).trans ?_⟩
  simp

/-- **"The program halts on every input" is `Π⁰₂`-complete.** -/
theorem isPiComplete_forall_eval_dom : IsPiComplete 2 fun c : Code ↦ ∀ k, (c.eval k).Dom := by
  refine (isSigmaComplete_universal 1).not.of_reducible (isPi_succ_iff.2
    ⟨fun c k ↦ (c.eval k).Dom, isSigma_one_iff.2 (Code.eval_part.comp Computable.fst
      Computable.snd).dom_re, fun _ ↦ Iff.rfl⟩) ⟨fun x ↦ Code.curry x.1 x.2,
        (Code.primrec₂_curry.comp Primrec.fst Primrec.snd).to_comp, fun x ↦ ?_⟩
  simp only [universal, not_exists, not_not, Code.eval_curry]

end ArithmeticalHierarchy
