/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.ToAdditive
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring.RingNF

/-!
# Routines on two counters

A routine works on two counters by a finite table: it sees which state it is in and which of the
two counters is zero, moves each counter by at most one, and goes to another state or leaves by one
of its exits. Routines compose: one after another, chosen by an exit, or repeated until an exit. So
the arithmetic a program needs is built from single steps, up to multiplying the first counter by a
fixed number and dividing it by one, with the second counter as scratch space.

## Main definitions

* `CounterRoutine` — a finite table with an entry and exits.
* `CounterRoutine.Step` — one step.
* `CounterRoutine.Realizes` — some routine carries out a relation between counters.
* `CounterRoutine.Loop` — a relation repeated until it leaves.

## Main results

* `CounterRoutine.Realizes.bind`, `CounterRoutine.Realizes.branch`, `CounterRoutine.Realizes.loop`
  — routines in sequence, chosen by an exit, and repeated.
* `CounterRoutine.realizes_mulFst` — the first counter times a fixed number, from an empty second
  counter.
* `CounterRoutine.realizes_divFst` — with the second counter empty, the first counter divided by a
  fixed positive number where it is a multiple of it, and unchanged where it is not, with the exit
  saying which.

## Modeling decisions

* A move is a digit: `0` takes one away, `1` leaves the counter, `2` adds one. A counter at zero
  stays at zero when one is taken away, so no table can fail.
* The table reads of a counter only whether it is zero.
* `Realizes R` asks for a run wherever `R` holds, and says nothing of a start at which `R` holds for
  no result.

## Scope

* What a relation says is reached; how many steps it takes is not counted.
* The numbers multiplied by and divided by are fixed in the table.

## Tags

counter machine, routine, composition, multiplication, division
-/

@[expose] public section

open Relation

/-! ### Routines and the relations they realize -/

/-- A **routine on two counters** with exits in `E`: finitely many states, an entry, and a table
that reads the state and which of the two counters is zero and gives the next state or an exit,
with one move of each counter (`0` down, `1` stay, `2` up). -/
structure CounterRoutine (E : Type) where
  /-- The states. -/
  State : Type
  /-- There are finitely many states. -/
  fintypeState : Fintype State
  /-- The table: the state, whether the first and the second counter is zero, and what follows. -/
  step : State → Bool → Bool → (State ⊕ E) × Fin 3 × Fin 3
  /-- The state in which a run begins. -/
  entry : State

namespace CounterRoutine

/-- A counter after a move: one less (zero stays zero), the same, or one more. -/
def move (k : ℕ) (m : Fin 3) : ℕ := k + m - 1

/-- One step of a routine, from a state with two counters to a state or an exit with two
counters. -/
inductive Step {E : Type} (M : CounterRoutine E) :
    (M.State ⊕ E) × (ℕ × ℕ) → (M.State ⊕ E) × (ℕ × ℕ) → Prop
  | mk (s : M.State) (a b : ℕ) : M.Step (.inl s, (a, b))
      ((M.step s (decide (a = 0)) (decide (b = 0))).1,
        (move a (M.step s (decide (a = 0)) (decide (b = 0))).2.1,
         move b (M.step s (decide (a = 0)) (decide (b = 0))).2.2))

/-- A relation between counters, an exit and counters is **realized** when some routine, whenever
`R c e c'`, runs from its entry with the counters `c` to the exit `e` with the counters `c'`. -/
def Realizes {E : Type} (R : (ℕ × ℕ) → E → (ℕ × ℕ) → Prop) : Prop :=
  ∃ M : CounterRoutine E, ∀ c e c', R c e c' →
    ReflTransGen M.Step (.inl M.entry, c) (.inr e, c')

variable {E E' : Type}

theorem Realizes.mono {R R' : (ℕ × ℕ) → E → (ℕ × ℕ) → Prop} (h : Realizes R)
    (hR : ∀ c e c', R' c e c' → R c e c') : Realizes R' :=
  h.imp fun _ hM c e c' hr ↦ hM c e c' (hR _ _ _ hr)

/-- One line of a table is realized. -/
theorem realizes_act (g : Bool → Bool → E × Fin 3 × Fin 3) :
    Realizes fun c e c' ↦ e = (g (decide (c.1 = 0)) (decide (c.2 = 0))).1 ∧
      c' = (move c.1 (g (decide (c.1 = 0)) (decide (c.2 = 0))).2.1,
        move c.2 (g (decide (c.1 = 0)) (decide (c.2 = 0))).2.2) := by
  refine ⟨⟨Unit, inferInstance, fun _ x y ↦ (.inr (g x y).1, (g x y).2), ()⟩, ?_⟩
  rintro ⟨a, b⟩ e c' ⟨rfl, rfl⟩
  exact ReflTransGen.single (Step.mk (M := ⟨Unit, inferInstance,
    fun _ x y ↦ (.inr (g x y).1, (g x y).2), ()⟩) () a b)

/-- Routines in sequence, the second chosen by the exit of the first. -/
theorem Realizes.bind [Finite E] {R : (ℕ × ℕ) → E → (ℕ × ℕ) → Prop}
    {R' : E → (ℕ × ℕ) → E' → (ℕ × ℕ) → Prop}
    (h : Realizes R) (h' : ∀ e, Realizes (R' e)) :
    Realizes fun c e' c' ↦ ∃ e c₁, R c e c₁ ∧ R' e c₁ e' c' := by
  obtain ⟨M, hM⟩ := h
  choose N hN using h'
  let := Fintype.ofFinite E
  let := M.fintypeState
  let := fun e ↦ (N e).fintypeState
  let B : CounterRoutine E' := ⟨M.State ⊕ Σ e, (N e).State, inferInstance,
    fun s x y ↦ match s with
    | .inl s => ((M.step s x y).1.elim (fun s' ↦ .inl (.inl s'))
        (fun e ↦ .inl (.inr ⟨e, (N e).entry⟩)), (M.step s x y).2)
    | .inr ⟨e, s⟩ => (((N e).step s x y).1.elim (fun s' ↦ .inl (.inr ⟨e, s'⟩)) .inr,
        ((N e).step s x y).2), .inl M.entry⟩
  let φ : (M.State ⊕ E) × (ℕ × ℕ) → (B.State ⊕ E') × (ℕ × ℕ) := fun x ↦
    (x.1.elim (fun s' ↦ .inl (.inl s')) (fun e ↦ .inl (.inr ⟨e, (N e).entry⟩)), x.2)
  let ψ : ∀ e, ((N e).State ⊕ E') × (ℕ × ℕ) → (B.State ⊕ E') × (ℕ × ℕ) := fun e x ↦
    (x.1.elim (fun s' ↦ .inl (.inr ⟨e, s'⟩)) .inr, x.2)
  have hφ : ∀ x y, M.Step x y → B.Step (φ x) (φ y) := by
    rintro _ _ ⟨s, a, b⟩
    exact Step.mk (M := B) (.inl s) a b
  have hψ : ∀ e x y, (N e).Step x y → B.Step (ψ e x) (ψ e y) := by
    rintro e _ _ ⟨s, a, b⟩
    exact Step.mk (M := B) (.inr ⟨e, s⟩) a b
  refine ⟨B, ?_⟩
  rintro c e' c' ⟨e, c₁, h1, h2⟩
  exact ((hM _ _ _ h1).lift φ hφ).trans ((hN e _ _ _ h2).lift (ψ e) (hψ e))

/-- A relation repeated while its exit is `none`, up to its first exit `some e`. -/
inductive Loop {σ : Type} (R : σ → Option E → σ → Prop) : σ → E → σ → Prop
  | exit {c e c'} : R c (some e) c' → Loop R c e c'
  | again {c c₁ e c'} : R c none c₁ → Loop R c₁ e c' → Loop R c e c'

/-- A routine repeated until it leaves by an exit `some e`. -/
theorem Realizes.loop {R : (ℕ × ℕ) → Option E → (ℕ × ℕ) → Prop} (h : Realizes R) :
    Realizes (Loop R) := by
  obtain ⟨M, hM⟩ := h
  let B : CounterRoutine E := ⟨M.State, M.fintypeState, fun s x y ↦ ((M.step s x y).1.elim .inl
    (fun o ↦ o.elim (.inl M.entry) .inr), (M.step s x y).2), M.entry⟩
  let φ : (M.State ⊕ Option E) × (ℕ × ℕ) → (B.State ⊕ E) × (ℕ × ℕ) := fun x ↦
    (x.1.elim .inl (fun o ↦ o.elim (.inl M.entry) .inr), x.2)
  have hφ : ∀ x y, M.Step x y → B.Step (φ x) (φ y) := by
    rintro _ _ ⟨s, a, b⟩
    exact Step.mk (M := B) s a b
  refine ⟨B, fun c e c' hl ↦ ?_⟩
  induction hl with
  | exit h => exact (hM _ _ _ h).lift φ hφ
  | again h _ ih => exact ((hM _ _ _ h).lift φ hφ).trans ih

/-! ### Multiplying and dividing the first counter -/

/-- Leave by the exit `e`. -/
theorem realizes_exit (e : E) : Realizes fun c e' c' ↦ e' = e ∧ c' = c :=
  (realizes_act fun _ _ ↦ (e, 1, 1)).mono (by rintro ⟨a, b⟩ _ _ ⟨rfl, rfl⟩; simp [move])

/-- Add `p` to the first counter and `q` to the second. -/
theorem realizes_add (e : E) (p q : ℕ) :
    Realizes fun c e' c' ↦ e' = e ∧ c' = (c.1 + p, c.2 + q) := by
  have h1 : ∀ p, Realizes fun c (_ : Unit) c' ↦ c' = (c.1 + p, c.2) := by
    intro p
    induction p with
    | zero => exact (realizes_exit ()).mono fun c e c' h ↦ ⟨rfl, h⟩
    | succ p ih =>
      refine (ih.bind fun _ ↦ realizes_act fun _ _ ↦ ((), 2, 1)).mono ?_
      rintro ⟨a, b⟩ _ _ rfl
      exact ⟨(), _, rfl, rfl, by simp [move]; omega⟩
  have h2 : ∀ q, Realizes fun c (_ : Unit) c' ↦ c' = (c.1, c.2 + q) := by
    intro q
    induction q with
    | zero => exact (realizes_exit ()).mono fun c e c' h ↦ ⟨rfl, h⟩
    | succ p ih =>
      refine (ih.bind fun _ ↦ realizes_act fun _ _ ↦ ((), 1, 2)).mono ?_
      rintro ⟨a, b⟩ _ _ rfl
      exact ⟨(), _, rfl, rfl, by simp [move]; omega⟩
  refine ((h1 p).bind fun _ ↦ (h2 q).bind fun _ ↦ realizes_exit e).mono ?_
  rintro ⟨a, b⟩ _ _ ⟨rfl, rfl⟩
  exact ⟨(), _, rfl, (), _, rfl, rfl, rfl⟩

/-- A branch on a Boolean exit. -/
theorem Realizes.branch {R : (ℕ × ℕ) → Bool → (ℕ × ℕ) → Prop}
    {Rt Rf : (ℕ × ℕ) → E' → (ℕ × ℕ) → Prop}
    (h : Realizes R) (ht : Realizes Rt) (hf : Realizes Rf) :
    Realizes fun c e' c' ↦
      (∃ c₁, R c true c₁ ∧ Rt c₁ e' c') ∨ (∃ c₁, R c false c₁ ∧ Rf c₁ e' c') := by
  refine (h.bind (R' := fun b ↦ if b then Rt else Rf) fun b ↦ by cases b <;> simpa).mono ?_
  rintro c e' c' (⟨c₁, h1, h2⟩ | ⟨c₁, h1, h2⟩)
  · exact ⟨true, c₁, h1, by simpa using h2⟩
  · exact ⟨false, c₁, h1, by simpa using h2⟩

/-- Take one from the first counter, or report that it is empty. -/
theorem realizes_decFst : Realizes fun c e c' ↦
    (∃ k, c.1 = k + 1 ∧ e = true ∧ c' = (k, c.2)) ∨ (c.1 = 0 ∧ e = false ∧ c' = c) := by
  refine (realizes_act fun x _ ↦ if x then (false, 1, 1) else (true, 0, 1)).mono ?_
  rintro ⟨a, b⟩ _ _ (⟨k, hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩) <;> simp only at hk <;>
    subst hk <;> simp [move]

/-- Take one from the second counter, or report that it is empty. -/
theorem realizes_decSnd : Realizes fun c e c' ↦
    (∃ k, c.2 = k + 1 ∧ e = true ∧ c' = (c.1, k)) ∨ (c.2 = 0 ∧ e = false ∧ c' = c) := by
  refine (realizes_act fun _ y ↦ if y then (false, 1, 1) else (true, 1, 0)).mono ?_
  rintro ⟨a, b⟩ _ _ (⟨k, hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩) <;> simp only at hk <;>
    subst hk <;> simp [move]

/-- Empty the second counter into the first, `p` for every one. -/
theorem realizes_pourSnd (p : ℕ) : Realizes fun c (_ : Unit) c' ↦ c' = (c.1 + p * c.2, 0) := by
  refine (realizes_decSnd.branch (realizes_add (none : Option Unit) p 0)
    (realizes_exit (some ()))).loop.mono ?_
  rintro ⟨a, b⟩ _ _ rfl
  induction b generalizing a with
  | zero => exact .exit (Or.inr ⟨_, Or.inr ⟨rfl, rfl, rfl⟩, rfl, by simp⟩)
  | succ k ih =>
    refine .again (Or.inl ⟨_, Or.inl ⟨k, rfl, rfl, rfl⟩, rfl, rfl⟩) ?_
    have e : (a + p * (k + 1), 0) = ((a + p) + p * k, 0) := by congr 1; ring
    change Loop _ _ _ (a + p * (k + 1), 0)
    rw [e]; exact ih (a + p)

/-- Empty the first counter into the second. -/
theorem realizes_pourFst : Realizes fun c (_ : Unit) c' ↦ c' = (0, c.2 + c.1) := by
  refine (realizes_decFst.branch (realizes_add (none : Option Unit) 0 1)
    (realizes_exit (some ()))).loop.mono ?_
  rintro ⟨a, b⟩ _ _ rfl
  induction a generalizing b with
  | zero => exact .exit (Or.inr ⟨_, Or.inr ⟨rfl, rfl, rfl⟩, rfl, by simp⟩)
  | succ k ih =>
    refine .again (Or.inl ⟨_, Or.inl ⟨k, rfl, rfl, rfl⟩, rfl, rfl⟩) ?_
    have e : (0, b + (k + 1)) = (0, (b + 1) + k) := by congr 1; ring
    change Loop _ _ _ (0, b + (k + 1))
    rw [e]; exact ih (b + 1)

/-- With the second counter empty, multiply the first by `p`. -/
theorem realizes_mulFst (p : ℕ) :
    Realizes fun c (_ : Unit) c' ↦ c.2 = 0 ∧ c' = (c.1 * p, 0) := by
  refine (realizes_pourFst.bind fun _ ↦ realizes_pourSnd p).mono ?_
  rintro ⟨a, b⟩ _ _ ⟨h, rfl⟩
  simp only at h
  subst h
  exact ⟨(), _, rfl, by simp [mul_comm]⟩

/-- Take `k ≤ p` from the first counter; where it holds `a < k`, leave with `a + p - k`, which is
`a` at `k = p`. -/
theorem realizes_subFst (p k : ℕ) (hk : k ≤ p) : Realizes fun c (e : Option (Fin p)) c' ↦
    (k ≤ c.1 ∧ e = none ∧ c' = (c.1 - k, c.2)) ∨
    (∃ r : Fin p, e = some r ∧ c.1 < k ∧ (r : ℕ) + k = p + c.1 ∧ c' = (0, c.2)) := by
  induction k with
  | zero =>
    refine (realizes_exit none).mono ?_
    rintro ⟨a, b⟩ _ _ (⟨-, rfl, rfl⟩ | ⟨r, -, h, -⟩)
    · simp
    · exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    refine (realizes_decFst.branch (ih (by omega))
      (realizes_exit (some ⟨p - (k + 1), by omega⟩))).mono ?_
    rintro ⟨a, b⟩ e c' (⟨h, rfl, rfl⟩ | ⟨r, rfl, h, hr, rfl⟩) <;> simp only at h
    · refine Or.inl ⟨(a - 1, b), Or.inl ⟨a - 1, by simp only; omega, rfl, rfl⟩,
        Or.inl ⟨by simp only; omega, rfl, ?_⟩⟩
      simp only [Prod.mk.injEq, and_true]; omega
    · simp only at hr
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · refine Or.inr ⟨_, Or.inr ⟨rfl, rfl, rfl⟩, ?_, rfl⟩
        congr 1; ext; simp only; omega
      · exact Or.inl ⟨(a - 1, b), Or.inl ⟨a - 1, by simp only; omega, rfl, rfl⟩,
          Or.inr ⟨r, rfl, by simp only; omega, by simp only; omega, rfl⟩⟩

/-- With the second counter empty, divide the first by a positive `p` if `p` divides it, and report
whether it does. -/
theorem realizes_divFst {p : ℕ} (hp : 0 < p) : Realizes fun c (e : Bool) c' ↦ c.2 = 0 ∧
    ((∃ k, c.1 = k * p ∧ e = true ∧ c' = (k, 0)) ∨ (¬ p ∣ c.1 ∧ e = false ∧ c' = c)) := by
  have hl : Realizes fun c (r : Fin p) c' ↦ (r : ℕ) = c.1 % p ∧ c' = (0, c.2 + c.1 / p) := by
    refine ((realizes_subFst p p le_rfl).bind (R' := fun o c e' c' ↦ match o with
      | none => e' = (none : Option (Fin p)) ∧ c' = (c.1 + 0, c.2 + 1)
      | some r => e' = some r ∧ c' = c) ?_).loop.mono ?_
    · rintro (_ | r)
      · exact realizes_add none 0 1
      · exact realizes_exit (some r)
    · rintro ⟨a, b⟩ r _ ⟨hr, rfl⟩
      simp only at hr ⊢
      induction a using Nat.strong_induction_on generalizing b with
      | _ a ih =>
        by_cases ha : p ≤ a
        · refine .again ⟨none, _, Or.inl ⟨ha, rfl, rfl⟩, rfl, rfl⟩ ?_
          have := ih (a - p) (by omega) (b + 1) (by rw [hr, Nat.mod_eq_sub_mod ha])
          have e : (0, b + a / p) = (0, b + 1 + (a - p) / p) := by
            rw [Nat.div_eq_sub_div hp ha]; congr 1; ring
          rw [e]; exact this
        · rw [not_le] at ha
          refine .exit ⟨some r, _, Or.inr ⟨r, rfl, ha, ?_, rfl⟩, rfl, ?_⟩
          · rw [hr, Nat.mod_eq_of_lt ha]; simp only; ring
          · rw [Nat.div_eq_of_lt ha]; rfl
  refine (hl.bind (R' := fun (r : Fin p) c e' c' ↦
    if (r : ℕ) = 0 then e' = true ∧ c' = (c.1 + 1 * c.2, 0)
    else e' = false ∧ c' = (c.1 + p * c.2 + r, 0)) fun r ↦ ?_).mono ?_
  · by_cases hr : (r : ℕ) = 0
    · simp only [hr, if_true]
      refine ((realizes_pourSnd 1).bind fun _ ↦ realizes_exit true).mono ?_
      rintro c _ _ ⟨rfl, rfl⟩
      exact ⟨(), _, rfl, rfl, rfl⟩
    · simp only [hr, if_false]
      refine ((realizes_pourSnd p).bind fun _ ↦ realizes_add false r 0).mono ?_
      rintro c _ _ ⟨rfl, rfl⟩
      exact ⟨(), _, rfl, rfl, rfl⟩
  · rintro ⟨a, b⟩ _ _ ⟨hb, ⟨k, hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩⟩ <;> simp only at hb hk <;>
      subst hb
    · subst hk
      exact ⟨⟨0, hp⟩, _, ⟨by simp, rfl⟩, by simp [Nat.mul_div_cancel _ hp]⟩
    · refine ⟨⟨a % p, Nat.mod_lt _ hp⟩, _, ⟨rfl, rfl⟩, ?_⟩
      have : a % p ≠ 0 := fun h ↦ hk (Nat.dvd_of_mod_eq_zero h)
      simp only [this, if_false, true_and]
      simp [Nat.div_add_mod]

end CounterRoutine
