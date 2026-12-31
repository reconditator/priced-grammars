/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import PricedGrammars.Classical.Computability.CounterRoutine
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Abel

/-!
# Any number of registers in one counter

Give the register `i` the `i`-th prime and write the contents of all registers as one number, the
product of the primes, each to the power of what its register holds. Adding one to a register
multiplies the number by its prime, and taking one away divides it, where that is possible. Two
counters can do both, the second as scratch space. So whatever a finite program does with registers
by adding, taking away and testing for zero, a routine on two counters does as well.

## Main definitions

* `CounterRoutine.Registers` — the contents of the registers.
* `CounterRoutine.code` — the contents as one number.
* `CounterRoutine.Runs`, `CounterRoutine.Operation` — a relation between contents that a routine
  carries out on the coded contents, with exits and with one exit.

## Main results

* `CounterRoutine.runs_dec` — take one from a register, or report that it is empty.
* `CounterRoutine.operation_add` — add fixed contents.
* `CounterRoutine.Operation.while` — repeat an operation once for every unit of a register.
* `CounterRoutine.operation_drain`, `CounterRoutine.operation_copy` — empty a register into others,
  and add a register to another by way of an empty one.

## Modeling decisions

* The registers are numbered by the natural numbers and all but finitely many are empty; the
  contents are finitely supported functions, so that adding contents is their sum.
* Before and after an operation the second counter is empty. In between it is not.

## Scope

* Each statement says which contents are reached from which; steps are not counted.

## Tags

counter machine, register, prime factorisation, Gödel numbering
-/

@[expose] public section

open Relation

namespace CounterRoutine

variable {E E' : Type}

/-! ### The contents of all registers as one number -/

/-- The contents of the registers `0, 1, 2, …`, zero in all but finitely many. -/
abbrev Registers := ℕ →₀ ℕ

/-- The prime that stands for the register `i`: the `i`-th prime. -/
noncomputable def registerPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem prime_registerPrime (i : ℕ) : (registerPrime i).Prime := Nat.prime_nth_prime i

/-- The contents of the registers as one number: the product of the primes of the registers, each to
the power of what the register holds. -/
noncomputable def code (s : Registers) : ℕ := s.prod fun i k ↦ registerPrime i ^ k

theorem code_add (s t : Registers) : code (s + t) = code s * code t :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem code_single (r k : ℕ) : code (Finsupp.single r k) = registerPrime r ^ k :=
  Finsupp.prod_single_index (pow_zero _)

theorem not_dvd_code {s : Registers} {r : ℕ} (h : s r = 0) : ¬ registerPrime r ∣ code s := by
  intro hd
  rw [code, Finsupp.prod, Prime.dvd_finsetProd_iff (prime_registerPrime r).prime] at hd
  obtain ⟨i, hi, hd⟩ := hd
  have := (Nat.prime_dvd_prime_iff_eq (prime_registerPrime r) (prime_registerPrime i)).1
    ((prime_registerPrime r).dvd_of_dvd_pow hd)
  have hri : r = i := Nat.nth_injective Nat.infinite_setOfPred_prime this
  subst hri
  exact (Finsupp.mem_support_iff.1 hi) h

/-- A relation between contents of registers **runs** on two counters: a routine carries it out with
the contents coded in the first counter and the second counter empty, before and after. -/
def Runs (T : Registers → E → Registers → Prop) : Prop :=
  Realizes fun c e c' ↦ ∃ s s', T s e s' ∧ c = (code s, 0) ∧ c' = (code s', 0)

theorem Runs.mono {T T' : Registers → E → Registers → Prop} (h : Runs T)
    (hT : ∀ s e s', T' s e s' → T s e s') :
    Runs T' :=
  Realizes.mono h fun _ _ _ ⟨s, s', h1, h2⟩ ↦ ⟨s, s', hT _ _ _ h1, h2⟩

/-- One after the other, the second chosen by the exit of the first. -/
theorem Runs.bind [Finite E] {T : Registers → E → Registers → Prop}
    {T' : E → Registers → E' → Registers → Prop}
    (h : Runs T) (h' : ∀ e, Runs (T' e)) : Runs fun s e' s' ↦ ∃ e s₁, T s e s₁ ∧ T' e s₁ e' s' := by
  refine (Realizes.bind h h').mono ?_
  rintro _ _ _ ⟨s, s', ⟨e, s₁, h1, h2⟩, rfl, rfl⟩
  exact ⟨e, _, ⟨s, s₁, h1, rfl, rfl⟩, ⟨s₁, s', h2, rfl, rfl⟩⟩

/-- One of two, by a Boolean exit. -/
theorem Runs.branch {T : Registers → Bool → Registers → Prop}
    {Tt Tf : Registers → E' → Registers → Prop}
    (h : Runs T) (ht : Runs Tt) (hf : Runs Tf) :
    Runs fun s e' s' ↦ (∃ s₁, T s true s₁ ∧ Tt s₁ e' s') ∨ (∃ s₁, T s false s₁ ∧ Tf s₁ e' s') := by
  refine (Realizes.branch h ht hf).mono ?_
  rintro _ _ _ ⟨s, s', ⟨s₁, h1, h2⟩ | ⟨s₁, h1, h2⟩, rfl, rfl⟩
  · exact Or.inl ⟨_, ⟨s, s₁, h1, rfl, rfl⟩, ⟨s₁, s', h2, rfl, rfl⟩⟩
  · exact Or.inr ⟨_, ⟨s, s₁, h1, rfl, rfl⟩, ⟨s₁, s', h2, rfl, rfl⟩⟩

/-- Repeated until an exit `some e`. -/
theorem Runs.loop {T : Registers → Option E → Registers → Prop} (h : Runs T) : Runs (Loop T) := by
  refine (Realizes.loop h).mono ?_
  rintro _ e _ ⟨s, s', hl, rfl, rfl⟩
  induction hl with
  | exit h => exact .exit ⟨_, _, h, rfl, rfl⟩
  | again h _ ih => exact .again ⟨_, _, h, rfl, rfl⟩ ih

/-- Leave by the exit `e`. -/
theorem runs_exit (e : E) : Runs fun s e' s' ↦ e' = e ∧ s' = s := by
  refine (realizes_exit e).mono ?_
  rintro _ _ _ ⟨s, s', ⟨rfl, rfl⟩, rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Take one from the register `r`, or report that it is empty. -/
theorem runs_dec (r : ℕ) : Runs fun s e s' ↦
    (s = s' + Finsupp.single r 1 ∧ e = true) ∨ (s r = 0 ∧ e = false ∧ s' = s) := by
  refine (realizes_divFst (prime_registerPrime r).pos).mono ?_
  rintro _ _ _ ⟨s, s', ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨rfl, Or.inl ⟨code s', by simp [code_add, code_single], rfl, rfl⟩⟩
  · exact ⟨rfl, Or.inr ⟨not_dvd_code h, rfl, rfl⟩⟩

/-- A relation between contents that runs, with one exit. -/
def Operation (T : Registers → Registers → Prop) : Prop := Runs fun s (_ : Unit) s' ↦ T s s'

theorem Operation.mono {T T' : Registers → Registers → Prop} (h : Operation T)
    (hT : ∀ s s', T' s s' → T s s') : Operation T' :=
  Runs.mono h fun _ _ _ ↦ hT _ _

/-- One operation after another. -/
theorem Operation.seq {T T' : Registers → Registers → Prop} (h : Operation T) (h' : Operation T') :
    Operation fun s s' ↦ ∃ s₁, T s s₁ ∧ T' s₁ s' :=
  (Runs.bind h fun _ ↦ h').mono fun _ _ _ ⟨s₁, h⟩ ↦ ⟨(), s₁, h⟩

/-- Change nothing. -/
theorem operation_id : Operation fun s s' ↦ s' = s := (runs_exit ()).mono fun _ _ _ h ↦ ⟨rfl, h⟩

/-- Add fixed contents. -/
theorem operation_add (D : Registers) : Operation fun s s' ↦ s' = s + D := by
  induction D using Finsupp.induction_linear with
  | zero => exact operation_id.mono fun s s' h ↦ by simpa using h
  | add D D' h h' =>
    refine (h.seq h').mono ?_
    rintro s _ rfl
    exact ⟨_, rfl, (add_assoc ..).symm⟩
  | single r k =>
    refine (realizes_mulFst (registerPrime r ^ k)).mono ?_
    rintro _ _ _ ⟨s, _, rfl, rfl, rfl⟩
    exact ⟨rfl, by rw [code_add, code_single]⟩

/-- Run `T` once for every unit of the register `r`. -/
theorem Operation.while {T : Registers → Registers → Prop} (h : Operation T) (r : ℕ) :
    Operation fun s s' ↦
    ∃ (y : ℕ) (f : ℕ → Registers), s = f 0 + Finsupp.single r y ∧ s' = f y ∧ f y r = 0 ∧
      ∀ j k, j + k + 1 = y → T (f j + Finsupp.single r k) (f (j + 1) + Finsupp.single r k) := by
  have hT : Runs fun s (e : Option Unit) s' ↦ e = none ∧ T s s' :=
    (Runs.bind h fun _ ↦ runs_exit none).mono fun _ _ _ ⟨h1, h2⟩ ↦ ⟨(), _, h2, h1, rfl⟩
  refine ((runs_dec r).branch hT (runs_exit (some ()))).loop.mono ?_
  rintro _ _ _ ⟨y, f, rfl, rfl, h0, hf⟩
  suffices H : ∀ k j, j + k = y → Loop (fun s (e' : Option Unit) s' ↦
      (∃ s₁, ((s = s₁ + Finsupp.single r 1 ∧ true = true) ∨ (s r = 0 ∧ true = false ∧ s₁ = s)) ∧
        e' = none ∧ T s₁ s') ∨
      (∃ s₁, ((s = s₁ + Finsupp.single r 1 ∧ false = true) ∨ (s r = 0 ∧ false = false ∧ s₁ = s)) ∧
        e' = some () ∧ s' = s₁)) (f j + Finsupp.single r k) () (f y) from H y 0 (by simp)
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = y := by omega
    rw [Finsupp.single_zero, add_zero]
    exact .exit (Or.inr ⟨_, Or.inr ⟨h0, rfl, rfl⟩, rfl, rfl⟩)
  | succ k ih =>
    intro j hj
    exact .again (Or.inl ⟨f j + Finsupp.single r k, Or.inl ⟨by rw [add_assoc, ← Finsupp.single_add],
      rfl⟩, rfl, hf j k (by omega)⟩) (ih (j + 1) (by omega))

/-- Empty the register `r`, adding `D` for every unit. Here `D` holds nothing in the register `r`.
-/
theorem operation_drain (r : ℕ) (D : Registers) (hD : D r = 0) : Operation fun s s' ↦
    ∃ t y, t r = 0 ∧ s = t + Finsupp.single r y ∧ s' = t + y • D := by
  refine ((operation_add D).while r).mono ?_
  rintro _ _ ⟨t, y, ht, rfl, rfl⟩
  refine ⟨y, fun j ↦ t + j • D, by simp, rfl, by simp [ht, hD], fun j k _ ↦ ?_⟩
  change t + (j + 1) • D + _ = t + j • D + _ + D
  rw [succ_nsmul]; abel

/-- Add the register `r` to the register `q`, by a register `t` which is empty. Here `t` differs
from `r` and from `q`. -/
theorem operation_copy {r q t : ℕ} (hrt : r ≠ t) (hqt : q ≠ t) : Operation fun s s' ↦
    s t = 0 ∧ s' = s + Finsupp.single q (s r) := by
  refine ((operation_drain r (Finsupp.single t 1) (by simp [hrt.symm])).seq
    (operation_drain t (Finsupp.single r 1 + Finsupp.single q 1) (by simp [hrt, hqt]))).mono ?_
  rintro s _ ⟨h, rfl⟩
  have hs : s = s.erase r + Finsupp.single r (s r) := (Finsupp.erase_add_single r s).symm
  refine ⟨_, ⟨s.erase r, s r, by simp, hs, rfl⟩, s.erase r, s r, by simp [hrt.symm, h],
    by simp, ?_⟩
  conv_lhs => rw [hs]
  simp [add_assoc]

end CounterRoutine
