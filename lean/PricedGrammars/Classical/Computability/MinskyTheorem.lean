/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Classical.Computability.PrimeCodedRegisters
public import PricedGrammars.Classical.Computability.TwoCounterMachine
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FinCases
import PricedGrammars.Classical.Computability.HaltingLevel
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Classical.Computability.RegisterCompile

/-!
# Minsky's theorem: two counters are enough

There is one two-counter machine, with a fixed finite table, whose halting decides the halting of
every program. Started in a certain state with `2 ^ c` in the first counter and zero in the second,
where `c` is the number of a program, the machine halts exactly when the program halts on the input
`0`. So whether this one machine halts is `Σ⁰₁`-complete, and no program computes it.

## Main results

* `TwoCounterMachine.exists_halts_iff_eval_dom` — **Minsky's theorem**: the machine.
* `ArithmeticalHierarchy.IsSigmaComplete.not_computablePred` — a predicate complete at the first
  level is not computable.
* `TwoCounterMachine.exists_isSigmaComplete_halts` — its halting is `Σ⁰₁`-complete, as a predicate
  of the configuration, and as a predicate of the first counter alone, in one state and with the
  second counter at zero.

## Modeling decisions

* The programs are Mathlib's `Nat.Partrec.Code`, and the number of a program is its `encode`.
* **The input is the power of two and not the number itself.** The machine keeps all its registers
  in one counter, coded by prime powers, so the program's number is the exponent of `2`. The map
  from the program to the start is computable, and that is all a reduction needs.
* The machine searches: it tries `k = 0, 1, 2, …` steps of the program and halts at the first `k`
  within which the program halts. The test is a computable function, which a routine on two
  counters carries out (`CounterRoutine.compiles_partrec`); a routine that leaves by one of two
  exits becomes a machine when one exit is the halt and the other the start
  (`CounterRoutine.exists_twoCounterMachine`).

## Scope

* The number of states of the machine is not computed.
* Whether a start that holds the number of the program itself would do is not treated here.

## References

* M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967.

## Tags

Minsky's theorem, counter machine, two-counter machine, halting problem, complete predicate
-/

@[expose] public section

open Relation ArithmeticalHierarchy

/-- A `Σ⁰₁`-complete predicate is not computable. -/
theorem ArithmeticalHierarchy.IsSigmaComplete.not_computablePred {α : Type*} [Primcodable α]
    {p : α → Prop} (h : IsSigmaComplete 1 p) : ¬ ComputablePred p := fun hc ↦
  h.not_isPi (isPi_one_iff.2 hc.not.to_re)

namespace CounterRoutine

/-- **One turn of a search**: for a computable `g` some routine, from the registers `x` and `k`,
leaves by `false` if `g x k = 0`, and otherwise by `true` with the registers `x` and `k + 1`. -/
theorem exists_search_routine {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    ∃ M : CounterRoutine Bool, ∀ x k, ∃ c',
      ReflTransGen M.Step
        (.inl M.entry, (code (Finsupp.single 0 x + Finsupp.single 1 k), 0))
        (.inr (decide (g x k ≠ 0)), c') ∧
      (g x k ≠ 0 → c' = (code (Finsupp.single 0 x + Finsupp.single 1 (k + 1)), 0)) := by
  have hf : Nat.Partrec' fun v : List.Vector ℕ 2 ↦ Part.some (g v.head v.tail.head) :=
    Nat.Partrec'.of_part (Computable.partrec (hg.comp (Primrec.vector_head.to_comp)
      ((Primrec.vector_head.comp Primrec.vector_tail).to_comp)))
  have hc := compiles_partrec hf (fun i ↦ (i : ℕ)) 2 3 (fun i ↦ by omega) (by omega)
    (fun i ↦ by omega)
  have hnext : Runs fun s (e : Bool) s' ↦ e = true ∧
      ∃ s₁, (∃ t y, t 2 = 0 ∧ s = t + Finsupp.single 2 y ∧ s₁ = t + y • (0 : Registers)) ∧
        s' = s₁ + Finsupp.single 1 1 :=
    (Runs.bind ((operation_drain 2 0 rfl).seq (operation_add (Finsupp.single 1 1)))
      fun _ ↦ runs_exit true).mono fun _ _ _ ⟨h1, h2⟩ ↦ ⟨(), _, h2, h1, rfl⟩
  obtain ⟨M, hM⟩ := Runs.bind hc fun _ ↦ (runs_dec 2).branch hnext (runs_exit false)
  refine ⟨M, fun x k ↦ ?_⟩
  have hrun : (∀ r, 3 ≤ r → (Finsupp.single 0 x + Finsupp.single 1 k : Registers) r = 0) ∧
      ∃ v : List.Vector ℕ 2, (∀ i : Fin 2, (Finsupp.single 0 x + Finsupp.single 1 k : Registers) i =
        v.get i) ∧ ∃ y ∈ Part.some (g v.head v.tail.head),
        (Finsupp.single 0 x + Finsupp.single 1 k : Registers) + Finsupp.single 2 (g x k) =
          Finsupp.single 0 x + Finsupp.single 1 k + Finsupp.single 2 y := by
    refine ⟨fun r hr ↦ ?_, x ::ᵥ k ::ᵥ List.Vector.nil, fun i ↦ ?_, g x k, ?_, rfl⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (by omega),
        if_neg (by omega), add_zero]
    · fin_cases i <;> simp
      rfl
    · simp
  rcases Nat.eq_zero_or_pos (g x k) with h | h
  · refine ⟨(code (Finsupp.single 0 x + Finsupp.single 1 k + Finsupp.single 2 (g x k)), 0),
      ?_, fun h' ↦ absurd h h'⟩
    exact hM _ _ _ ⟨_, _, ⟨(), _, hrun, Or.inr ⟨_, Or.inr ⟨by simp [h], rfl, rfl⟩,
      by simp [h], rfl⟩⟩, rfl, rfl⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    refine ⟨(code (Finsupp.single 0 x + Finsupp.single 1 (k + 1)), 0), ?_, fun _ ↦ rfl⟩
    exact hM _ _ _ ⟨_, _, ⟨(), _, hrun, Or.inl ⟨Finsupp.single 0 x + Finsupp.single 1 k +
      Finsupp.single 2 m, Or.inl ⟨by rw [hm, Nat.succ_eq_add_one, Finsupp.single_add, add_assoc,
        add_assoc, add_assoc], rfl⟩, by simp [h.ne'], _,
      ⟨Finsupp.single 0 x + Finsupp.single 1 k, m, by simp, rfl, rfl⟩, by
        rw [smul_zero, add_zero, Finsupp.single_add, add_assoc]⟩⟩, rfl, rfl⟩

/-- **A routine with a Boolean exit closed into a machine**: halt at `false`, start again at
`true`. -/
theorem exists_twoCounterMachine (M : CounterRoutine Bool) :
    ∃ (n : ℕ) (T : TwoCounterMachine n) (q : Fin n),
      (∀ c c', ReflTransGen M.Step (.inl M.entry, c) (.inr false, c') → T.Halts (q, c)) ∧
      ∀ c c', ReflTransGen M.Step (.inl M.entry, c) (.inr true, c') →
        TransGen T.Steps (q, c) (q, c') := by
  let := M.fintypeState
  let e : M.State ≃ Fin (Fintype.card M.State) := Fintype.equivFin _
  let T : TwoCounterMachine (Fintype.card M.State) := ⟨fun s x y ↦
    (M.step (e.symm s) x y).1.elim
      (fun s' ↦ some (e s', (M.step (e.symm s) x y).2))
      (fun b ↦ if b then some (e M.entry, (M.step (e.symm s) x y).2) else none)⟩
  refine ⟨_, T, e M.entry, fun c c' h ↦ ?_, fun c c' h ↦ ?_⟩
  · suffices H : ∀ x, ReflTransGen M.Step x (.inr false, c') →
        x.1.elim (fun s ↦ T.Halts (e s, x.2)) (fun b' ↦ b' = false) from H _ h
    intro x hx
    induction hx using ReflTransGen.head_induction_on with
    | refl => rfl
    | head h1 _ ih =>
      obtain ⟨s, u, v⟩ := h1
      simp only [Sum.elim_inl]
      rcases hs : (M.step s (decide (u = 0)) (decide (v = 0))) with ⟨s' | b', m⟩
      · rw [hs] at ih
        exact (TwoCounterMachine.halts_iff_of_steps
          (by simp [TwoCounterMachine.Steps, TwoCounterMachine.next, T, hs, move])).2 ih
      · rw [hs] at ih
        simp only [Sum.elim_inr] at ih
        subst ih
        exact TwoCounterMachine.halts_of_next_eq_none (by simp [TwoCounterMachine.next, T, hs])
  · suffices H : ∀ x, ReflTransGen M.Step x (.inr true, c') →
        x.1.elim (fun s ↦ TransGen T.Steps (e s, x.2) (e M.entry, c'))
          (fun b' ↦ b' = true ∧ x.2 = c') from H _ h
    intro x hx
    induction hx using ReflTransGen.head_induction_on with
    | refl => exact ⟨rfl, rfl⟩
    | head h1 _ ih =>
      obtain ⟨s, u, v⟩ := h1
      simp only [Sum.elim_inl]
      rcases hs : (M.step s (decide (u = 0)) (decide (v = 0))) with ⟨s' | b', m⟩
      · rw [hs] at ih
        exact .head (by simp [TwoCounterMachine.Steps, TwoCounterMachine.next, T, hs, move]) ih
      · rw [hs] at ih
        simp only [Sum.elim_inr] at ih
        obtain ⟨rfl, rfl⟩ := ih
        exact .single (by simp [TwoCounterMachine.Steps, TwoCounterMachine.next, T, hs, move])

end CounterRoutine

namespace TwoCounterMachine

open CounterRoutine

/-- **Minsky's theorem**: there are a two-counter machine and one of its states such that, for every
program `c`, the machine started in that state with the counters `2 ^ c` and `0`, where `c` stands
for the number of the program, halts iff the program halts on the input `0`. -/
theorem exists_halts_iff_eval_dom : ∃ (n : ℕ) (M : TwoCounterMachine n) (q : Fin n),
    ∀ c : Nat.Partrec.Code, M.Halts (q, 2 ^ Encodable.encode c, 0) ↔ (c.eval 0).Dom := by
  -- `g x k = 0` iff the program numbered `x` halts on `0` within the bound `k`
  let g : ℕ → ℕ → ℕ := fun x k ↦
    bif (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code x) 0).isSome then 0 else 1
  have hg : Computable₂ g := (Primrec.cond (Primrec.option_isSome.comp
    (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat _).comp
      Primrec.fst)).pair (Primrec.const 0)))) (Primrec.const 0) (Primrec.const 1)).to_comp.to₂
  obtain ⟨M, hM⟩ := exists_search_routine hg
  obtain ⟨n, T, q, hf, ht⟩ := exists_twoCounterMachine M
  refine ⟨n, T, q, fun c ↦ ?_⟩
  set x := Encodable.encode c with hx
  let C : ℕ → Config n := fun k ↦ (q, code (Finsupp.single 0 x + Finsupp.single 1 k), 0)
  have hC0 : C 0 = (q, 2 ^ x, 0) := by
    simp only [C, Finsupp.single_zero, add_zero]
    rw [code_single, registerPrime, Nat.nth_prime_zero_eq_two]
  have hgx : ∀ k, g x k = 0 ↔ (Nat.Partrec.Code.evaln k c 0).isSome = true := fun k ↦ by
    simp only [g, hx, Denumerable.ofNat_encode]
    cases (Nat.Partrec.Code.evaln k c 0).isSome <;> simp
  have hdom : (c.eval 0).Dom ↔ ∃ k, g x k = 0 := by
    simp only [hgx, Option.isSome_iff_exists, Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete,
      Option.mem_def]
    exact exists_comm
  have hstep : ∀ k, g x k ≠ 0 → TransGen T.Steps (C k) (C (k + 1)) := fun k hk ↦ by
    obtain ⟨c', hr, hc'⟩ := hM x k
    rw [decide_eq_true hk, hc' hk] at hr
    exact ht _ _ hr
  have hstop : ∀ k, g x k = 0 → T.Halts (C k) := fun k hk ↦ by
    obtain ⟨c', hr, -⟩ := hM x k
    rw [show decide (g x k ≠ 0) = false by simp [hk]] at hr
    exact hf _ _ hr
  rw [← hC0, hdom]
  refine ⟨fun h ↦ ?_, fun hex ↦ ?_⟩
  · by_contra hne
    exact not_halts_of_forall_transGen (fun k ↦ hstep k fun h0 ↦ hne ⟨k, h0⟩) h
  · have : ∀ j k, k + j = Nat.find hex → T.Halts (C k) := by
      intro j
      induction j with
      | zero => intro k hj; exact hstop k (by rw [show k = _ from hj]; exact Nat.find_spec hex)
      | succ j ih =>
        intro i hi
        exact (halts_iff_of_transGen (hstep i (Nat.find_min hex (by omega)))).2
          (ih (i + 1) (by omega))
    exact this _ 0 (Nat.zero_add _)

/-- **The halting of one two-counter machine is `Σ⁰₁`-complete**: there are a machine and one of its
states `q` such that "the machine halts from `c`" is complete as a predicate of the configuration
`c`, and "the machine halts from the state `q` with the counters `k` and `0`" is complete as a
predicate of the number `k`. -/
theorem exists_isSigmaComplete_halts : ∃ (n : ℕ) (M : TwoCounterMachine n) (q : Fin n),
    IsSigmaComplete 1 M.Halts ∧ IsSigmaComplete 1 fun k : ℕ ↦ M.Halts (q, k, 0) := by
  obtain ⟨n, M, q, h⟩ := exists_halts_iff_eval_dom
  have hq : Computable fun k : ℕ ↦ ((q, k, 0) : Config n) :=
    (Computable.const q).pair (Computable.id.pair (Computable.const 0))
  have hk : IsSigmaComplete 1 fun k : ℕ ↦ M.Halts (q, k, 0) :=
    ⟨isSigma_one_iff.2 (M.rePred_halts.comp hq), fun r hr ↦
      ((isSigmaComplete_eval_dom 0).2 r hr).trans ⟨fun c ↦ 2 ^ Encodable.encode c,
        Primrec.nat_two_pow.to_comp.comp Computable.encode,
        fun c ↦ (h c).symm⟩⟩
  exact ⟨n, M, q, ⟨isSigma_one_iff.2 M.rePred_halts, fun r hr ↦ (hk.2 r hr).trans
    ⟨_, hq, fun _ ↦ Iff.rfl⟩⟩, hk⟩

end TwoCounterMachine
