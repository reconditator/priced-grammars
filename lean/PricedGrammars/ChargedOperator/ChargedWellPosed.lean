/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.Order.Star.Real

/-!
# Functions in place of the charge without free derivations; uniqueness of the charged fixed point

Under the step charge `1 + cost` (with `cost ≥ 0`) every production is
charged, so every production charge is at least one and the charged operator cannot
degenerate. A nonnegative function in place of the charge may leave productions free,
and then it can. This file states a structural well-posedness criterion
(`NoFreeDerivation`), proves its finite characterisation, and proves uniqueness
of strictly positive charged fixed points under the hypotheses listed below.

## Main definitions

* `IsNullable` — a rule admitting a complete derivation along which nothing is
  charged.
* `NoFreeDerivation` — the no-free-derivation condition: no rule is nullable.
* `ReachesCharged` — a rule reaching a charged production along the dependency
  edges.

## Main results

### The criterion

A rule is **nullable** (`IsNullable`) when it admits a complete derivation
along which nothing is charged: a rule is nullable as soon as `γ` is zero on
one of its productions and all its references are nullable. A function `γ`
with no nullable rule satisfies the no-free-derivation condition
(`NoFreeDerivation`). The criterion is structural, and its structural reading is the content of
`noFreeDerivation_iff`:

> **No rule is nullable exactly when every production**
> **without references carries a nonzero value of `γ`.**

This is a finite check on the skeleton and `γ`, over the productions. For a nonnegative `γ`
the criterion gives that at a strictly positive state every production charge is strictly positive
(`NoFreeDerivation.prodCharge_pos`).

### Uniqueness

* **Uniqueness.** For a nonnegative `γ` on a nonempty skeleton in
  which every rule reaches a charged production (`ReachesCharged`), two
  strictly positive charged fixed points with strictly positive production charges
  coincide (`chargedFixedPoint_unique`), by a minimum-ratio comparison. Under
  the criterion every rule of a productive skeleton reaches a charged production
  (`IsProductive.reachesCharged`).

## Modeling decisions

* The function `γ` in place of the charge is an arbitrary real function on productions; the
  results that need it carry `0 ≤ γ` as a hypothesis. The production charge of `p` at a state `x`
  is `prodCharge γ x p = γ_p + Σ_S c_p(S)·x(S)`, and `chargedPhi` is its
  harmonic mean over the productions of a rule (`ProductionCharge`).
* A free production has production charge `0` wherever its references are `0`, and the
  harmonic mean `chargedPhi` reads `0⁻¹` as `0`, so such a production drops out of the sum
  there; at a rule all of whose productions are free the operator takes the value `0` at the
  state `0`. The uniqueness statement is therefore among strictly positive fixed points. With a
  free production the operator at shares may have no nonnegative fixed point at all
  (`FreeExitWitness.not_exists_fixedPoint_exitFree`).

## Scope

* No existence statement for a charged fixed point is made in this file; only uniqueness and
  comparison are proved. Existence on a productive skeleton, for a nonnegative `γ` without free
  derivations at positive subnormalised shares, is
  `Skeleton.existsUnique_isNonnegFixedPoint_of_noFreeDerivation`.
* Uniqueness is among strictly positive fixed points with strictly positive
  production charges; fixed points with a zero coordinate are not excluded.
* `IsProductive.reachesCharged` gives only one direction: the criterion and
  productivity imply reachability of a charged production; the converse is not
  claimed.
* `IsNullable`, `NoFreeDerivation` and `noFreeDerivation_iff` take an arbitrary
  real function `γ` in place of the charge; every positivity, comparison and uniqueness result
  assumes `0 ≤ γ`, and fixed points at a `γ` with negative values are not treated.

## Tags

skeleton, charge, well-posedness, nullable, fixed point, uniqueness
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Nullable rules and the no-free-derivation condition -/

/-- A rule is **nullable** for the function `γ` in place of the charge when it admits a complete
derivation along which `γ` is zero: a rule is nullable as soon as `γ` is zero on one of its
productions and all its references are nullable. -/
inductive IsNullable (γ : ∀ R, G.Production R → ℝ) : V → Prop
  | step {R : V} (p : G.Production R) (hγ : γ R p = 0)
      (h : ∀ S, G.mult R p S ≠ 0 → IsNullable γ S) : IsNullable γ R

/-- **The no-free-derivation condition**: no rule admits a charge-free complete
derivation. Under the step charge `1 + cost` with `cost ≥ 0` this holds on a
skeleton. -/
def NoFreeDerivation (γ : ∀ R, G.Production R → ℝ) : Prop := ∀ R, ¬ G.IsNullable γ R

variable {G}

/-- **The structural characterization of the criterion.** No rule is nullable
exactly when every production without references
carries a nonzero value of the function in place of the charge — a finite check over the
productions. -/
theorem noFreeDerivation_iff (γ : ∀ R, G.Production R → ℝ) :
    G.NoFreeDerivation γ ↔
      ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → γ R p ≠ 0 := by
  constructor
  · intro h R p hmult hγ
    exact h R (IsNullable.step p hγ fun S hS => absurd (hmult S) hS)
  · intro hcharge R hR
    induction hR with
    | step p hγ _h ih =>
        by_cases hex : ∃ S, G.mult _ p S ≠ 0
        · obtain ⟨S, hS⟩ := hex
          exact ih S hS
        · push Not at hex
          exact hcharge _ p hex hγ

/-- **Production charge positivity.** Under the criterion, for a nonnegative function in place
of the charge, every production charge is strictly positive at every strictly positive state. -/
lemma NoFreeDerivation.prodCharge_pos {γ : ∀ R, G.Production R → ℝ} {x : V → ℝ}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (h : G.NoFreeDerivation γ)
    (hx : ∀ S, 0 < x S) {R : V} (p : G.Production R) :
    0 < G.prodCharge γ x p := by
  refine Skeleton.prodCharge_pos hγ hx ?_
  by_cases hex : ∃ S, G.mult R p S ≠ 0
  · exact Or.inr hex
  · push Not at hex
    exact Or.inl ((noFreeDerivation_iff γ).mp h R p hex)

/-! ### Uniqueness: reachability of the charged productions -/

variable (G)

/-- A rule **reaches a charged production** when some production carrying
positive charge is reachable from it along the dependency edges. -/
inductive ReachesCharged (γ : ∀ R, G.Production R → ℝ) : V → Prop
  | here (R : V) (p : G.Production R) (hγ : 0 < γ R p) : ReachesCharged γ R
  | step (R : V) (p : G.Production R) (S : V) (hS : G.mult R p S ≠ 0)
      (h : ReachesCharged γ S) : ReachesCharged γ R

variable {G}

/-- **The criterion gives emission-reachability.** On a productive skeleton, for
a nonnegative function in place of the charge with no free derivation, every rule reaches a
charged production: a
productive rule has a complete derivation, whose leaves are reference-free
productions, and the criterion charges every one of them. -/
theorem IsProductive.reachesCharged {γ : ∀ R, G.Production R → ℝ}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (h : G.NoFreeDerivation γ) {R : V}
    (hR : G.IsProductive R) : G.ReachesCharged γ R := by
  induction hR with
  | step p _hp ih =>
      by_cases hex : ∃ S, G.mult _ p S ≠ 0
      · obtain ⟨S, hS⟩ := hex
        exact ReachesCharged.step _ p S hS (ih S hS)
      · push Not at hex
        exact ReachesCharged.here _ p
          (lt_of_le_of_ne (hγ _ p)
            (Ne.symm ((noFreeDerivation_iff γ).mp h _ p hex)))

section Uniqueness

variable {γ : ∀ R, G.Production R → ℝ} {x y : V → ℝ} {t : ℝ}

/-- **Strict comparison of the operator.** If every production charge at `x` dominates `t` times the
production charge at `y`, strictly at one production, then the operator's value at the rule at `x`
strictly exceeds `t` times its value at `y`. Here `0 < t` and the production charges of `y` at the
rule are positive. -/
lemma lt_chargedPhi_of_prodCharge_lt (ht : 0 < t) {R : V}
    (hy : ∀ p : G.Production R, 0 < G.prodCharge γ y p)
    (hle : ∀ p : G.Production R, t * G.prodCharge γ y p ≤ G.prodCharge γ x p)
    {p₀ : G.Production R}
    (hlt : t * G.prodCharge γ y p₀ < G.prodCharge γ x p₀) :
    t * G.chargedPhi γ y R < G.chargedPhi γ x R := by
  have hxpos : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    lt_of_lt_of_le (mul_pos ht (hy p)) (hle p)
  have hSx : 0 < ∑ p : G.Production R, (G.prodCharge γ x p)⁻¹ :=
    sum_inv_prodCharge_pos hxpos
  have hSy : 0 < ∑ p : G.Production R, (G.prodCharge γ y p)⁻¹ :=
    sum_inv_prodCharge_pos hy
  have hsum : ∑ p : G.Production R, (G.prodCharge γ x p)⁻¹
      < ∑ p : G.Production R, t⁻¹ * (G.prodCharge γ y p)⁻¹ := by
    refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    · rw [← mul_inv]
      exact inv_anti₀ (mul_pos ht (hy p)) (hle p)
    · rw [← mul_inv]
      exact inv_strictAnti₀ (mul_pos ht (hy p₀)) hlt
  have h2 : t * ∑ p : G.Production R, (G.prodCharge γ x p)⁻¹
      < ∑ p : G.Production R, (G.prodCharge γ y p)⁻¹ := by
    rw [← Finset.mul_sum] at hsum
    have := mul_lt_mul_of_pos_left hsum ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
  have hn : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast Fintype.card_pos (α := G.Production R)
  rw [chargedPhi_apply, chargedPhi_apply, ← mul_div_assoc,
    div_lt_div_iff₀ hSy hSx]
  nlinarith [mul_lt_mul_of_pos_left h2 hn]

/-- The production charge comparison under a scaling `t ≤ 1` of the state: for a nonnegative `γ` and
`t·y ≤ x` at every rule, `t·γ_y(p) ≤ γ_x(p)`. -/
lemma mul_prodCharge_le (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (ht1 : t ≤ 1)
    (hty : ∀ S, t * y S ≤ x S) {R : V} (p : G.Production R) :
    t * G.prodCharge γ y p ≤ G.prodCharge γ x p := by
  have hexp : t * G.prodCharge γ y p
      = t * γ R p + ∑ S, (G.mult R p S : ℝ) * (t * y S) := by
    simp only [prodCharge, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  have hγle : t * γ R p ≤ γ R p := mul_le_of_le_one_left (hγ R p) ht1
  have hsum : ∑ S, (G.mult R p S : ℝ) * (t * y S)
      ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
    Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (hty S) (Nat.cast_nonneg _)
  rw [hexp]
  simp only [prodCharge]
  linarith

/-- Strictness of the production charge comparison at a charged production: if `t < 1`, `t·y ≤ x` at
every rule and `0 < γ_p`, then `t·γ_y(p) < γ_x(p)`. -/
lemma mul_prodCharge_lt_of_charge (ht1 : t < 1)
    (hty : ∀ S, t * y S ≤ x S) {R : V} {p : G.Production R} (hp : 0 < γ R p) :
    t * G.prodCharge γ y p < G.prodCharge γ x p := by
  have hexp : t * G.prodCharge γ y p
      = t * γ R p + ∑ S, (G.mult R p S : ℝ) * (t * y S) := by
    simp only [prodCharge, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  have hγlt : t * γ R p < γ R p := by nlinarith
  have hsum : ∑ S, (G.mult R p S : ℝ) * (t * y S)
      ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
    Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (hty S) (Nat.cast_nonneg _)
  rw [hexp]
  simp only [prodCharge]
  linarith

/-- Strictness of the production charge comparison at a production with a strictly comparing
reference: for a nonnegative `γ`, `t ≤ 1` and `t·y ≤ x`, if `p` references a rule `S` with
`t·y(S) < x(S)` then `t·γ_y(p) < γ_x(p)`. -/
lemma mul_prodCharge_lt_of_reference (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (ht1 : t ≤ 1) (hty : ∀ S, t * y S ≤ x S) {R : V}
    {p : G.Production R} {S₀ : V} (hS : G.mult R p S₀ ≠ 0) (hlt : t * y S₀ < x S₀) :
    t * G.prodCharge γ y p < G.prodCharge γ x p := by
  have hexp : t * G.prodCharge γ y p
      = t * γ R p + ∑ S, (G.mult R p S : ℝ) * (t * y S) := by
    simp only [prodCharge, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  have hγle : t * γ R p ≤ γ R p := mul_le_of_le_one_left (hγ R p) ht1
  have hmS : (0 : ℝ) < (G.mult R p S₀ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hS
  have hsum : ∑ S, (G.mult R p S : ℝ) * (t * y S)
      < ∑ S, (G.mult R p S : ℝ) * x S :=
    Finset.sum_lt_sum
      (fun S _ => mul_le_mul_of_nonneg_left (hty S) (Nat.cast_nonneg _))
      ⟨S₀, Finset.mem_univ S₀, mul_lt_mul_of_pos_left hlt hmS⟩
  rw [hexp]
  simp only [prodCharge]
  linarith

/-- **Comparison of strictly positive charged fixed points.** For a
nonnegative function in place of the charge on a skeleton whose charged productions are
reachable from every rule, a strictly positive charged fixed point `x`
dominates a strictly positive charged fixed point `y` with strictly positive
production charges. The
argument is a minimum-ratio comparison: at the minimizing rule the ratio
cannot be below one, because strictness propagates from the charged
productions along the dependency edges. -/
theorem chargedFixedPoint_le [Nonempty V]
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hreach : ∀ R, G.ReachesCharged γ R)
    (hx : ∀ S, 0 < x S) (hy : ∀ S, 0 < y S)
    (hypay : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ y p)
    (hxfix : G.IsChargedFixedPoint γ x) (hyfix : G.IsChargedFixedPoint γ y) :
    ∀ S, y S ≤ x S := by
  classical
  obtain ⟨R₀, hR₀⟩ := Finite.exists_min fun R => x R / y R
  set t : ℝ := x R₀ / y R₀ with htdef
  have htpos : 0 < t := div_pos (hx R₀) (hy R₀)
  have hty : ∀ R, t * y R ≤ x R := fun R =>
    (le_div_iff₀ (hy R)).mp (hR₀ R)
  have htR₀ : t * y R₀ = x R₀ := div_mul_cancel₀ (x R₀) (hy R₀).ne'
  have hone : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    have hstrict : ∀ R, G.ReachesCharged γ R → t * y R < x R := by
      intro R hR
      induction hR with
      | here R p hp =>
          have hlt := mul_prodCharge_lt_of_charge hcon hty hp
          have := lt_chargedPhi_of_prodCharge_lt htpos (hypay _)
            (fun q => mul_prodCharge_le hγ hcon.le hty q) hlt
          rwa [hxfix _, hyfix _] at this
      | step R p S hS _hreach ih =>
          have hlt := mul_prodCharge_lt_of_reference hγ hcon.le hty hS ih
          have := lt_chargedPhi_of_prodCharge_lt htpos (hypay _)
            (fun q => mul_prodCharge_le hγ hcon.le hty q) hlt
          rwa [hxfix _, hyfix _] at this
    exact absurd (hstrict R₀ (hreach R₀)) (by rw [htR₀]; exact lt_irrefl _)
  intro S
  calc y S = 1 * y S := (one_mul _).symm
    _ ≤ t * y S := mul_le_mul_of_nonneg_right hone (hy S).le
    _ ≤ x S := hty S

/-- **Uniqueness.** For a nonnegative function in place of the charge on a nonempty
skeleton whose charged productions are reachable from every rule, there is at most one
strictly positive charged fixed point with strictly positive production charges. -/
theorem chargedFixedPoint_unique [Nonempty V]
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hreach : ∀ R, G.ReachesCharged γ R)
    (hx : ∀ S, 0 < x S) (hy : ∀ S, 0 < y S)
    (hxpay : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p)
    (hypay : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ y p)
    (hxfix : G.IsChargedFixedPoint γ x) (hyfix : G.IsChargedFixedPoint γ y) :
    x = y :=
  funext fun S => le_antisymm
    (chargedFixedPoint_le hγ hreach hy hx hxpay hyfix hxfix S)
    (chargedFixedPoint_le hγ hreach hx hy hypay hxfix hyfix S)

end Uniqueness

end Skeleton

end PricedGrammars
