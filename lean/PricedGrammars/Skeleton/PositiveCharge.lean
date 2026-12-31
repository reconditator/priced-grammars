/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.Skeleton.Basic

/-!
# Positive charges and the least charge of a skeleton

A charge `γ : ∀ R, G.Production R → ℝ` prices every production of a skeleton. This
module names the charges that price *every* production strictly positively, attaches to a
charge its least value over all productions of the skeleton, and shows that positivity survives
the usual pointwise operations. No fixed point, share vector or law is in force.

## Main definitions

* `Skeleton.IsPositiveCharge` — every production carries a strictly positive charge.
* `Skeleton.leastCharge` — the minimum of a charge over all productions of the skeleton, a
  finite minimum over the nonempty type `(R : V) × G.Production R`.

## Main results

* `Skeleton.leastCharge_le`, `Skeleton.exists_leastCharge_eq` — the least charge
  is at most every production's charge, and is attained.
* `Skeleton.le_leastCharge_iff` — a real is at most the least charge iff it is at most every
  production's charge.
* `Skeleton.leastCharge_pos_iff` — the least charge is positive iff the charge is
  positive.
* `Skeleton.isPositiveCharge_stepCharge` — the step charge `1 + κ` is positive.
* `Skeleton.IsPositiveCharge.exists_floor` — a positive charge admits a uniform positive
  lower bound, with no nonemptiness assumption.
* `Skeleton.IsPositiveCharge.smul_add_smul`, `Skeleton.IsPositiveCharge.mul`,
  `Skeleton.IsPositiveCharge.max`, `Skeleton.IsPositiveCharge.min`,
  `Skeleton.IsPositiveCharge.mul_exp`, `Skeleton.IsPositiveCharge.closed` —
  positivity of a charge survives positive combinations, pointwise products, pointwise maxima
  with any production function, pointwise minima, and multiplication by the exponential of any
  real production function; and the five bundled.

## Modeling decisions

* **The least charge is a genuine minimum, never a junk infimum.** It is `Finset.inf'` over
  `Finset.univ` of the finite type `(R : V) × G.Production R` of all productions, and it takes
  the nonemptiness of that type as an instance argument. A real `iInf` over a possibly empty
  index would silently return `0` on a skeleton without productions; here the value simply does
  not exist there. The instance form keeps every lemma free of proof arguments and lets the
  value be written `G.leastCharge γ`.
* **The cost is a charge.** `G.cost` has the type of a charge, so its least value is
  `G.leastCharge G.cost`.
* **The closure operations are pointwise.** The combination `a • γ + b • γ'` is the pointwise
  (`Pi`) module structure, and products, maxima, minima and exponential factors are written
  production by production. The exponent of the exponential factor is itself a production
  function, which covers a constant exponent as a special case.
* **Bare `max` inside the namespace.** Within declarations named `IsPositiveCharge.*` the bare
  names `max` and `min` resolve to the closure lemmas above, so the bundled statement writes the
  order operations as `Max.max` and `Min.min`; these are the same terms as `max` and `min`.

## Scope

* On a skeleton with no productions `IsPositiveCharge` holds vacuously and `leastCharge` is not
  defined; `IsPositiveCharge.exists_floor` covers that case uniformly.
* The combination result asks both coefficients to be strictly positive. A combination with one
  zero coefficient is a positive multiple of a single charge; it is not stated separately.
* The closure results are pointwise and hold on every skeleton and for arbitrary
  charges; no admissibility condition (productivity, reachability) is used.
* Of extreme values only the least is treated. Of the charge families only the step charge
  `1 + cost` is shown positive here; the lower bounds `1 ≤` on it and on its least value are in
  `PricedGrammars.Charge.ChargeFloor`.

## Tags

charge, positive charge, least charge
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A charge is **positive** when every production of the skeleton carries a
strictly positive charge. -/
def IsPositiveCharge (γ : ∀ R, G.Production R → ℝ) : Prop := ∀ R (p : G.Production R), 0 < γ R p

/-- **The least charge** of a skeleton: the minimum of `γ` over all productions
`⟨R, p⟩ : (R : V) × G.Production R`. It is a finite minimum, defined only when the
skeleton has at least one production. -/
noncomputable def leastCharge (γ : ∀ R, G.Production R → ℝ) [Nonempty ((R : V) × G.Production R)] :
    ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun q : (R : V) × G.Production R => γ q.1 q.2

variable {G}

section Least

variable (γ : ∀ R, G.Production R → ℝ) [Nonempty ((R : V) × G.Production R)]

/-- The least charge is at most the charge of every production. -/
theorem leastCharge_le (R : V) (p : G.Production R) : G.leastCharge γ ≤ γ R p :=
  Finset.inf'_le (fun q : (R : V) × G.Production R => γ q.1 q.2)
    (Finset.mem_univ (⟨R, p⟩ : (R : V) × G.Production R))

/-- The least charge is attained: some production carries exactly the least
charge. -/
theorem exists_leastCharge_eq : ∃ (R : V) (p : G.Production R), γ R p = G.leastCharge γ := by
  obtain ⟨q, -, hq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := (R : V) × G.Production R))
      fun q : (R : V) × G.Production R => γ q.1 q.2
  exact ⟨q.1, q.2, hq.symm⟩

/-- A real is at most the least charge iff it is at most every production's charge. -/
theorem le_leastCharge_iff {c : ℝ} : c ≤ G.leastCharge γ ↔ ∀ R (p : G.Production R), c ≤ γ R p := by
  unfold leastCharge
  rw [Finset.le_inf'_iff]
  exact ⟨fun h R p => h ⟨R, p⟩ (Finset.mem_univ _), fun h q _ => h q.1 q.2⟩

/-- The least charge is strictly positive iff the charge is positive. -/
theorem leastCharge_pos_iff : 0 < G.leastCharge γ ↔ G.IsPositiveCharge γ := by
  constructor
  · intro h R p
    exact h.trans_le (leastCharge_le γ R p)
  · intro h
    obtain ⟨R, p, hp⟩ := exists_leastCharge_eq γ
    exact hp ▸ h R p

end Least

variable (G) in
/-- The step charge `1 + κ` is positive. -/
theorem isPositiveCharge_stepCharge : G.IsPositiveCharge G.stepCharge := fun R p =>
  add_pos_of_pos_of_nonneg one_pos (G.cost_nonneg R p)

/-- A positive charge is nonnegative. -/
theorem IsPositiveCharge.nonneg {γ : ∀ R, G.Production R → ℝ} (h : G.IsPositiveCharge γ) (R : V)
    (p : G.Production R) : 0 ≤ γ R p :=
  (h R p).le

/-- A positive charge admits a uniform positive lower bound over all productions.
No nonemptiness is assumed: on a skeleton without productions any bound works. -/
theorem IsPositiveCharge.exists_floor {γ : ∀ R, G.Production R → ℝ} (h : G.IsPositiveCharge γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R (p : G.Production R), c ≤ γ R p := by
  cases isEmpty_or_nonempty ((R : V) × G.Production R) with
  | inl hE => exact ⟨1, one_pos, fun R p => (IsEmpty.false (⟨R, p⟩ : (R : V) × G.Production
      R)).elim⟩
  | inr hN =>
    exact ⟨G.leastCharge γ, (leastCharge_pos_iff γ).2 h, (le_leastCharge_iff γ).1 le_rfl⟩

/-! ### Closure of positivity under pointwise operations -/

/-- A combination of two positive charges with positive coefficients is positive. -/
theorem IsPositiveCharge.smul_add_smul {γ γ' : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    G.IsPositiveCharge (a • γ + b • γ') := fun R p =>
  add_pos (mul_pos ha (hγ R p)) (mul_pos hb (hγ' R p))

/-- The pointwise product of two positive charges is positive. -/
theorem IsPositiveCharge.mul {γ γ' : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') : G.IsPositiveCharge (fun R p => γ R p * γ' R p) :=
  fun R p => mul_pos (hγ R p) (hγ' R p)

/-- The pointwise maximum of a positive charge with any production function is positive. -/
theorem IsPositiveCharge.max {γ : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (γ' : ∀ R, G.Production R → ℝ) :
    G.IsPositiveCharge (fun R p => max (γ R p) (γ' R p)) :=
  fun R p => lt_max_of_lt_left (hγ R p)

/-- The pointwise minimum of two positive charges is positive. -/
theorem IsPositiveCharge.min {γ γ' : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') : G.IsPositiveCharge (fun R p => min (γ R p) (γ' R p)) :=
  fun R p => lt_min (hγ R p) (hγ' R p)

/-- Multiplying a positive charge by the exponential of an arbitrary real production
function keeps it positive. -/
theorem IsPositiveCharge.mul_exp {γ : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (h : ∀ R, G.Production R → ℝ) :
    G.IsPositiveCharge (fun R p => γ R p * Real.exp (h R p)) :=
  fun R p => mul_pos (hγ R p) (Real.exp_pos (h R p))

/-- Positive charges are closed under positive combinations, pointwise products, pointwise
maxima and minima, and multiplication by the exponential of any real production function. -/
theorem IsPositiveCharge.closed {γ γ' : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') :
    (∀ a b : ℝ, 0 < a → 0 < b → G.IsPositiveCharge (a • γ + b • γ')) ∧
    G.IsPositiveCharge (fun R p => γ R p * γ' R p) ∧
    G.IsPositiveCharge (fun R p => Max.max (γ R p) (γ' R p)) ∧
    G.IsPositiveCharge (fun R p => Min.min (γ R p) (γ' R p)) ∧
    ∀ h : ∀ R, G.Production R → ℝ, G.IsPositiveCharge (fun R p => γ R p * Real.exp (h R p)) :=
  ⟨fun _ _ ha hb => hγ.smul_add_smul hγ' ha hb, hγ.mul hγ', hγ.max γ', hγ.min hγ',
    hγ.mul_exp⟩

end Skeleton

end PricedGrammars
