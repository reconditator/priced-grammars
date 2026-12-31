/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.PartrecBasis
public import PricedGrammars.Classical.Computability.PrimeCodedRegisters
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Abel

/-!
# Partial recursive functions on two counters

Every partial recursive function is carried out by a routine on two counters, with its arguments
and its value in registers that are coded into the first counter. The proof follows the ways such
functions are built: zero, successor, projections, composition, primitive recursion and unbounded
search.

## Main definitions

* `CounterRoutine.Compiles` — an operation adds the value of a partial function at some input
  registers to an output register.

## Main results

* `CounterRoutine.compiles_partrec` — every partial recursive function of several numbers
  compiles.
* `CounterRoutine.compiles_comp`, `CounterRoutine.compiles_prec`, `CounterRoutine.compiles_rfind` —
  composition, primitive recursion of a total function, and unbounded search with a total test.

## Modeling decisions

* The value is added to the output register, and the inputs are left as they were; the registers
  from a bound on serve as scratch space and are empty before and after.
* The partial recursive functions of several numbers are Mathlib's `Nat.Partrec'`.

## Scope

* Where the function has no value nothing is said of the routine: that it then runs for ever is not
  stated here.

## Tags

counter machine, partial recursive function, primitive recursion, unbounded search, compilation
-/

@[expose] public section

open Relation

namespace CounterRoutine

/-! ### Partial recursive functions on registers -/

/-- A partial function of `n` numbers **compiles** when, for every choice of input registers and of
another register `out`, all below `b`, some operation adds the value at the inputs to `out` and
changes no other register, from any contents in which the registers from `b` on are empty and the
function has a value at the inputs. -/
def Compiles {n : ℕ} (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∀ (inp : Fin n → ℕ) (out b : ℕ), (∀ i, inp i < b) → out < b → (∀ i, inp i ≠ out) →
    Operation fun s s' ↦ (∀ r, b ≤ r → s r = 0) ∧
      ∃ v : List.Vector ℕ n, (∀ i, s (inp i) = v.get i) ∧
      ∃ y ∈ f v, s' = s + Finsupp.single out y

/-- The contents `w 0, …, w (k - 1)` in the registers `b, …, b + k - 1`. -/
noncomputable def block (b : ℕ) (w : ℕ → ℕ) (k : ℕ) : Registers :=
  ∑ j ∈ Finset.range k, Finsupp.single (b + j) (w j)

theorem block_succ (b : ℕ) (w : ℕ → ℕ) (k : ℕ) :
    block b w (k + 1) = block b w k + Finsupp.single (b + k) (w k) := Finset.sum_range_succ ..

theorem block_apply (b : ℕ) (w : ℕ → ℕ) (k r : ℕ) :
    block b w k r = if b ≤ r ∧ r < b + k then w (r - b) else 0 := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block_succ, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases h : b + k = r
    · subst h; simp
    · by_cases h' : b ≤ r ∧ r < b + k
      · rw [if_pos h', if_neg h, if_pos ⟨h'.1, by omega⟩, add_zero]
      · rw [if_neg h', if_neg h, if_neg (by omega), add_zero]

/-- **Composition compiles**, the inner values kept in a block of free registers. -/
theorem compiles_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ} {g : Fin n → List.Vector ℕ m →. ℕ}
    {h : List.Vector ℕ m →. ℕ} (hf : Compiles f) (hg : ∀ i, Compiles (g i))
    (hh : ∀ v, ∀ y ∈ h v, ∃ w : List.Vector ℕ n, (∀ i, w.get i ∈ g i v) ∧ y ∈ f w) :
    Compiles h := by
  intro inp out b hi ho hio
  have hset : ∀ k ≤ n, Operation fun s s' ↦ (∀ r, b ≤ r → s r = 0) ∧ ∃ v : List.Vector ℕ m,
      (∀ i, s (inp i) = v.get i) ∧
        ∃ w : ℕ → ℕ, (∀ i : Fin n, w i ∈ g i v) ∧ s' = s + block b w k := by
    intro k
    induction k with
    | zero =>
      refine fun _ ↦ operation_id.mono ?_
      rintro s _ ⟨-, v, -, w, -, rfl⟩
      simp [block]
    | succ k ih =>
      intro hk
      refine ((ih (by omega)).seq (hg ⟨k, hk⟩ inp (b + k) (b + n) (fun i ↦ by have := hi i; omega)
        (by omega) (fun i ↦ by have := hi i; omega))).mono ?_
      rintro s _ ⟨hz, v, hv, w, hw, rfl⟩
      refine ⟨_, ⟨hz, v, hv, w, hw, rfl⟩, fun r hr ↦ ?_, v, fun i ↦ ?_, w k, hw ⟨k, hk⟩, ?_⟩
      · rw [Finsupp.add_apply, hz r (by omega), block_apply, if_neg (by omega)]
      · rw [Finsupp.add_apply, block_apply, if_neg (by have := hi i; omega), add_zero, hv]
      · rw [block_succ, add_assoc]
  have hclr : ∀ k, Operation fun s s' ↦ (∀ j < k, s' (b + j) = 0) ∧ ∃ w, s = s' + block b w k := by
    intro k
    induction k with
    | zero =>
      refine operation_id.mono ?_
      rintro s s' ⟨-, w, rfl⟩
      simp [block]
    | succ k ih =>
      refine ((operation_drain (b + k) 0 rfl).seq ih).mono ?_
      rintro _ s' ⟨h0, w, rfl⟩
      refine ⟨s' + block b w k, ⟨s' + block b w k, w k, ?_, by rw [block_succ, add_assoc], by simp⟩,
        fun j hj ↦ h0 j (by omega), w, rfl⟩
      rw [Finsupp.add_apply, h0 k (by omega), block_apply, if_neg (by omega)]
  refine (((hset n le_rfl).seq (hf (fun i ↦ b + i) out (b + n) (fun i ↦ by omega) (by omega)
    (fun i ↦ by omega))).seq (hclr n)).mono ?_
  rintro s _ ⟨hz, v, hv, y, hy, rfl⟩
  obtain ⟨w, hw, hyw⟩ := hh v y hy
  let w' : ℕ → ℕ := fun j ↦ if h : j < n then w.get ⟨j, h⟩ else 0
  have hw' : ∀ i : Fin n, w' i = w.get i := fun i ↦ by simp [w']
  refine ⟨_, ⟨_, ⟨hz, v, hv, w', fun i ↦ by rw [hw']; exact hw i, rfl⟩, fun r hr ↦ ?_, w,
    fun i ↦ ?_, y, hyw, rfl⟩, fun j hj ↦ ?_, w', by abel⟩
  · rw [Finsupp.add_apply, hz r (by omega), block_apply, if_neg (by omega)]
  · rw [Finsupp.add_apply, hz _ (by omega), block_apply, if_pos (by omega), zero_add,
      Nat.add_sub_cancel_left, hw']
  · rw [Finsupp.add_apply, hz _ (by omega), Finsupp.single_apply, if_neg (by omega), add_zero]

/-- The projections compile. -/
theorem compiles_get {n : ℕ} (i : Fin n) : Compiles fun v ↦ Part.some (v.get i) := by
  intro inp out b hi ho hio
  refine (operation_copy (r := inp i) (q := out) (t := b) (by have := hi i; omega)
    (by omega)).mono ?_
  rintro s _ ⟨hz, v, hv, y, hy, rfl⟩
  replace hy := (Part.mem_some_iff.1 hy).symm
  exact ⟨hz b le_rfl, by rw [hv, ← hy]⟩

/-- **Primitive recursion compiles**, for a total base and a total step that compile. -/
theorem compiles_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Compiles fun v ↦ Part.some (f v)) (hg : Compiles fun v ↦ Part.some (g v)) :
    Compiles fun v : List.Vector ℕ (n + 1) ↦
      Part.some (v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)) := by
  intro inp out b hi ho hio
  have hi0 := hi 0
  -- `b` counts down, `b + 1` counts up, `b + 2` is the value, `b + 3` the next value
  have body := (((hg (Fin.cons (b + 1) (Fin.cons (b + 2) fun i ↦ inp i.succ)) (b + 3) (b + 4)
    (by
      intro i
      refine Fin.cases (by simp) (fun i ↦ Fin.cases (by simp) (fun i ↦ ?_) i) i
      have := hi i.succ
      simp only [Fin.cons_succ]; omega) (by omega)
    (by
      intro i
      refine Fin.cases (by simp) (fun i ↦ Fin.cases (by simp) (fun i ↦ ?_) i) i
      have := hi i.succ
      simp only [Fin.cons_succ]; omega)).seq
    (operation_drain (b + 2) 0 rfl)).seq
    (operation_drain (b + 3) (Finsupp.single (b + 2) 1) (by simp))).seq
    (operation_add (Finsupp.single (b + 1) 1))
  refine ((((operation_copy (r := inp 0) (q := b) (t := b + 1) (by omega) (by omega)).seq
    (hf (fun i ↦ inp i.succ) (b + 2) (b + 4) (fun i ↦ by have := hi i.succ; omega) (by omega)
      (fun i ↦ by have := hi i.succ; omega))).seq (body.while b)).seq
    ((operation_drain (b + 2) (Finsupp.single out 1)
      (by rw [Finsupp.single_apply, if_neg (by omega)])).seq
      (operation_drain (b + 1) 0 rfl))).mono ?_
  rintro s _ ⟨hz, v, hv, y, hy, rfl⟩
  replace hy := (Part.mem_some_iff.1 hy).symm
  let R : ℕ → ℕ := fun j ↦ j.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)
  have hyR : R v.head = y := hy
  have hh : s (inp 0) = v.head := by rw [hv, List.Vector.get_zero]
  have ht : ∀ i, s (inp i.succ) = v.tail.get i := fun i ↦ by rw [hv, List.Vector.get_tail_succ]
  have z0 := hz b le_rfl
  have z1 := hz (b + 1) (by omega)
  have z2 := hz (b + 2) (by omega)
  have z3 := hz (b + 3) (by omega)
  have hne : ∀ i r, b ≤ r → inp i ≠ r := fun i r hr ↦ by have := hi i; omega
  let F : ℕ → Registers := fun j ↦ s + Finsupp.single (b + 1) j + Finsupp.single (b + 2) (R j)
  refine ⟨F v.head, ⟨s + Finsupp.single b v.head + Finsupp.single (b + 2) (R 0),
    ⟨s + Finsupp.single b v.head, ⟨z1, by rw [hh]⟩, ?_, v.tail, ?_, R 0, Part.mem_some _, rfl⟩,
    v.head, F, ?_, rfl, ?_, ?_⟩, ?_⟩
  · intro r hr
    rw [Finsupp.add_apply, hz r (by omega), Finsupp.single_apply, if_neg (by omega), add_zero]
  · intro i
    rw [Finsupp.add_apply, ht, Finsupp.single_apply, if_neg (hne _ _ le_rfl).symm, add_zero]
  · simp only [F, Finsupp.single_zero, add_zero]; abel
  · simp [F, z0]
  · intro j k _
    refine ⟨s + Finsupp.single (b + 1) j + Finsupp.single b k +
        (R (j + 1)) • Finsupp.single (b + 2) 1,
      ⟨s + Finsupp.single (b + 1) j + Finsupp.single b k + Finsupp.single (b + 3) (R (j + 1)),
      ⟨F j + Finsupp.single b k + Finsupp.single (b + 3) (R (j + 1)),
        ⟨?_, j ::ᵥ R j ::ᵥ v.tail, ?_, R (j + 1), Part.mem_some _, rfl⟩,
        s + Finsupp.single (b + 1) j + Finsupp.single b k + Finsupp.single (b + 3) (R (j + 1)), R j,
          ?_, ?_, ?_⟩,
        s + Finsupp.single (b + 1) j + Finsupp.single b k, R (j + 1), ?_, rfl, rfl⟩, ?_⟩
    · intro r hr
      simp only [F, Finsupp.add_apply, Finsupp.single_apply, hz r (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · intro i
      refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · simp [F, z1]
      · rw [List.Vector.get_cons_succ]; simp [F, z2]
      · simp only [Fin.cons_succ, F, Finsupp.add_apply, Finsupp.single_apply, ht,
          List.Vector.get_cons_succ]
        rw [if_neg (hne _ _ (by omega)).symm, if_neg (hne _ _ (by omega)).symm,
          if_neg (hne _ _ (by omega)).symm]
        simp
    · simp [z2]
    · simp only [F]; abel
    · simp
    · simp [z3]
    · simp only [F, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_add]; abel
  · refine ⟨s + Finsupp.single (b + 1) v.head + R v.head • Finsupp.single out 1,
      ⟨s + Finsupp.single (b + 1) v.head, R v.head, by simp [z2], rfl, rfl⟩,
      s + Finsupp.single out y, v.head, ?_, ?_, by simp⟩
    · rw [Finsupp.add_apply, z1, Finsupp.single_apply, if_neg (by omega), add_zero]
    · simp only [hyR, Finsupp.smul_single, smul_eq_mul, mul_one]; abel

/-- The primitive recursive functions compile. -/
theorem compiles_primrec {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Compiles fun v ↦ Part.some (f v) := by
  induction hf with
  | zero =>
    intro inp out b _ _ _
    refine operation_id.mono ?_
    rintro s _ ⟨-, v, -, y, hy, rfl⟩
    replace hy := (Part.mem_some_iff.1 hy).symm
    simp [← hy]
  | succ =>
    intro inp out b hi ho hio
    refine ((compiles_get 0 inp out b hi ho hio).seq (operation_add (Finsupp.single out 1))).mono ?_
    rintro s _ ⟨hz, v, hv, y, hy, rfl⟩
    replace hy := (Part.mem_some_iff.1 hy).symm
    refine ⟨_, ⟨hz, v, hv, v.get 0, Part.mem_some _, rfl⟩, ?_⟩
    rw [add_assoc, ← Finsupp.single_add, ← hy, List.Vector.get_zero]
  | get i => exact compiles_get i
  | @comp m n f g _ _ hf hg =>
    refine compiles_comp hf hg fun v y hy ↦ ⟨List.Vector.ofFn fun i ↦ g i v, fun i ↦ ?_, hy⟩
    simp
  | prec _ _ hf hg => exact compiles_prec hf hg

/-- The entries of a vector computed entry by entry. -/
theorem mem_mOfFn {n : ℕ} {g : Fin n → Part ℕ} {w : List.Vector ℕ n}
    (h : w ∈ List.Vector.mOfFn g) (i : Fin n) : w.get i ∈ g i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := Part.mem_bind_iff.1 h
    obtain ⟨w', hw', h⟩ := Part.mem_bind_iff.1 h
    obtain rfl := Part.mem_some_iff.1 h
    refine Fin.cases (by simpa using ha) (fun i ↦ ?_) i
    simpa using ih hw' i

/-- **Unbounded search compiles**, for a total test that compiles. -/
theorem compiles_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : Compiles fun v ↦ Part.some (f v)) :
    Compiles fun v ↦ Nat.rfind fun n ↦ Part.some (decide (f (n ::ᵥ v) = 0)) := by
  intro inp out b hi ho hio
  have hc := hf (Fin.cons b inp) (b + 1) (b + 2)
    (by
      intro i; refine Fin.cases (by simp) (fun i ↦ ?_) i
      have := hi i; simp only [Fin.cons_succ]; omega) (by omega)
    (by
      intro i; refine Fin.cases (by simp) (fun i ↦ ?_) i
      have := hi i; simp only [Fin.cons_succ]; omega)
  have hnext : Runs fun s (e : Option Unit) s' ↦ e = none ∧
      ∃ s₁, (∃ t y, t (b + 1) = 0 ∧ s = t + Finsupp.single (b + 1) y ∧
        s₁ = t + y • (0 : Registers)) ∧
        s' = s₁ + Finsupp.single b 1 :=
    (Runs.bind ((operation_drain (b + 1) 0 rfl).seq (operation_add (Finsupp.single b 1)))
      fun _ ↦ runs_exit none).mono fun _ _ _ ⟨h1, h2⟩ ↦ ⟨(), _, h2, h1, rfl⟩
  have hl := (Runs.bind hc fun _ ↦
    (runs_dec (b + 1)).branch hnext (runs_exit (some ()))).loop
  obtain ⟨L, hL, hl⟩ : ∃ L, L = _ ∧ Runs (Loop L) := ⟨_, rfl, hl⟩
  refine (Operation.seq (T := fun s s' ↦ Loop L s () s') (hl.mono fun _ _ _ h ↦ h)
    (operation_drain b (Finsupp.single out 1)
      (by rw [Finsupp.single_apply, if_neg (by omega)]))).mono ?_
  rintro s _ ⟨hz, v, hv, y, hy, rfl⟩
  obtain ⟨hy0, hym⟩ := Nat.mem_rfind.1 hy
  have hy0 : f (y ::ᵥ v) = 0 := by simpa using hy0
  have hym : ∀ m < y, f (m ::ᵥ v) ≠ 0 := fun m hm ↦ by simpa using hym hm
  have z0 := hz b le_rfl
  have z1 := hz (b + 1) (by omega)
  refine ⟨s + Finsupp.single b y, ?_, s, y, z0, rfl, by simp⟩
  have hcall : ∀ j, (∀ r, b + 2 ≤ r → (s + Finsupp.single b j) r = 0) ∧
      ∃ w : List.Vector ℕ (n + 1), (∀ i, (s + Finsupp.single b j)
        ((Fin.cons b inp : Fin (n + 1) → ℕ) i) = w.get i) ∧ ∃ x ∈ Part.some (f w),
        s + Finsupp.single b j + Finsupp.single (b + 1) (f (j ::ᵥ v)) =
          s + Finsupp.single b j + Finsupp.single (b + 1) x := by
    intro j
    refine ⟨fun r hr ↦ ?_, j ::ᵥ v, fun i ↦ ?_, _, Part.mem_some _, rfl⟩
    · rw [Finsupp.add_apply, hz r (by omega), Finsupp.single_apply, if_neg (by omega), add_zero]
    · refine Fin.cases (by simp [z0]) (fun i ↦ ?_) i
      have := hi i
      rw [Fin.cons_succ, Finsupp.add_apply, hv, Finsupp.single_apply, if_neg (by omega), add_zero,
        List.Vector.get_cons_succ]
  suffices H : ∀ k j, j + k = y →
      Loop L (s + Finsupp.single b j) () (s + Finsupp.single b y) from by
    simpa using H y 0 (by simp)
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = y := by omega
    refine .exit ?_
    rw [hL]
    refine ⟨(), _, hcall j, Or.inr ⟨_, Or.inr ⟨?_, rfl, rfl⟩, rfl, ?_⟩⟩
    · simp [z1, hy0]
    · simp [hy0]
  | succ k ih =>
    intro j hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hym j (by omega))
    have h1 : L (s + Finsupp.single b j) none (s + Finsupp.single b j + m • (0 : Registers) +
        Finsupp.single b 1) := by
      rw [hL]
      exact ⟨(), _, hcall j, Or.inl ⟨s + Finsupp.single b j + Finsupp.single (b + 1) m,
        Or.inl ⟨by rw [hm, Nat.succ_eq_add_one, Finsupp.single_add, ← add_assoc], rfl⟩, rfl, _,
        ⟨s + Finsupp.single b j, m, by simp [z1], rfl, rfl⟩, rfl⟩⟩
    refine .again h1 ?_
    have := ih (j + 1) (by omega)
    simpa [Finsupp.single_add, add_assoc] using this

/-- **Every partial recursive function compiles.** -/
theorem compiles_partrec {n : ℕ} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    Compiles f := by
  induction hf with
  | prim hf => exact compiles_primrec hf
  | @comp m n f g _ _ hf hg =>
    refine compiles_comp hf hg fun v y hy ↦ ?_
    obtain ⟨w, hw, hy⟩ := Part.mem_bind_iff.1 hy
    exact ⟨w, mem_mOfFn hw, hy⟩
  | rfind _ hf => exact compiles_rfind hf

end CounterRoutine
