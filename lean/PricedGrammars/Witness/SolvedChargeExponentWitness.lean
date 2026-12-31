/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SolvedChargeExponentFloor
public import PricedGrammars.Pricing.SolvedChargeExponentRules
import PricedGrammars.Pricing.SolvedChargeExponentPositive

/-!
# Witness: chains of loops attain the denominator and the depth of the exponent's bounds

Take `n` rules in a row. Each rule either stays, by a production that references the rule itself `c`
times, or moves on, by a production that references the next rule; the last rule moves on by a
terminal production. The share of every move is proportional to `ε`.

With one reference in the loop the exponents of the solved charges, counted from the end of the row,
are `1/2`, `3/4`, `7/8` and so on: the exponent of a rule is half of one plus the exponent of the
next rule, `0` after the last. The first rule has the exponent `1 − 2^{-n}` at powers that are all
`0` or `1`, so the coefficients of the exponent in the powers need the denominator `2^n`. With two
references in the loop the exponent of a rule is one plus that of the next rule: the exponents are
`1`, `2`, `3` and so on, and the bound of the floor exponent by the productive depth is attained.

## Main definitions

* `ExponentChainWitness.chain` — the chain of `n` rules, each with a loop of `c` references and a
  move.
* `ExponentChainWitness.movePowers` — the power `0` at the loop and `1` at the move of every rule.

## Main results

* `ExponentChainWitness.productive_chain` — the chain is productive.
* `ExponentChainWitness.solvedChargeExponent_linear` — for `c = 1` the exponent of the rule with `j`
  rules from it to the end of the row, itself included, is `1 − 2^{-j}`.
* `ExponentChainWitness.two_pow_mul_exponent_ne_int_form` — for `c = 1` and `j < n` the exponent of
  the first rule times `2^j` is no combination of the powers with integer coefficients.
* `ExponentChainWitness.solvedChargeExponent_branching` — for `c = 2` the exponent is `j`.
* `ExponentChainWitness.floorExponent_linear` — for `c = 1` the floor exponent is `1 − 2^{-j}`, less
  than `1` at every length of the chain.
* `ExponentChainWitness.floorExponent_branching` — for `c = 2` the floor exponent is the productive
  depth.

## Modeling decisions

* The rules are `Fin n`; the productions of a rule are `false`, the loop, and `true`, the move. The
  surcharges are zero and the exponent is read at the unit charge.

## Scope

* The powers are `0` and `1`; at other powers the exponents of the chain are not computed here.

## Tags

witness, chain, loop, exponent, dyadic rational, productive depth
-/

@[expose] public section

namespace PricedGrammars

namespace ExponentChainWitness

open Skeleton

/-- **The chain of loops**: rule `i` stays by `c` references to itself or moves by one reference to
`i + 1`; the last rule moves by a terminal production. -/
@[reducible] def chain (c n : ℕ) : Skeleton (Fin n) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult i b S := if b then (if S.1 = i.1 + 1 then 1 else 0) else if S = i then c else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The powers `0` at every loop and `1` at every move. -/
def movePowers (c n : ℕ) : (chain c n).ProdFun := fun _ (b : Bool) => if b then 1 else 0

variable {c n : ℕ}

/-- The references of a loop. -/
lemma mult_false (i S : Fin n) : (chain c n).mult i false S = if S = i then c else 0 := rfl

/-- The references of a move. -/
lemma mult_true (i S : Fin n) :
    (chain c n).mult i true S = if S.1 = i.1 + 1 then 1 else 0 := rfl

/-- Induction along the chain from its last rule: a statement about a rule and the number of rules
from it to the end of the row holds if it passes from the next rule to a rule. -/
lemma chain_induction {P : Fin n → ℕ → Prop}
    (h : ∀ (i : Fin n) (j : ℕ), n - i.1 = j + 1 → (∀ S : Fin n, S.1 = i.1 + 1 → P S j) →
      P i (j + 1)) (i : Fin n) : P i (n - i.1) := by
  have h' : ∀ j : ℕ, ∀ i : Fin n, n - i.1 = j → P i j := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih => exact fun i hi => h i j hi fun S hS => ih S (by omega)
  exact h' _ i rfl

/-- Every rule of the chain is productive, at a depth of at most the number of rules from it to the
end of the row. -/
lemma mem_prodStage_chain (i : Fin n) : i ∈ (chain c n).prodStage (n - i.1) := by
  refine chain_induction (P := fun i j => i ∈ (chain c n).prodStage j) (fun i j _ ih => ?_) i
  refine Or.inr ⟨true, fun S hS => ih S ?_⟩
  by_contra hne
  exact hS (if_neg hne)

/-- Every rule of the chain is productive. -/
theorem productive_chain (c n : ℕ) : (chain c n).Productive := fun i =>
  (chain c n).isProductive_of_mem_prodStage (mem_prodStage_chain i)

/-- These powers are those of the choice of the loop at every rule. -/
lemma movePowers_eq_chosenPowers :
    movePowers c n = chosenPowers (G := chain c n) fun _ => false := by
  funext i b
  cases b <;> simp [movePowers, chosenPowers]

/-- A nonnegative bound on the exponent of the next rule bounds that of the references of a move. -/
lemma referenceExponent_move_le (k : (chain c n).ProdFun) (i : Fin n) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ S : Fin n, S.1 = i.1 + 1 → (chain c n).solvedChargeExponent k S ≤ b) :
    (chain c n).referenceExponent k ((chain c n).mult i true) ≤ b := by
  have : Nonempty (Fin n) := ⟨i⟩
  refine ciSup_le fun S => ?_
  split_ifs with hS
  · exact hb
  · refine h S ?_
    by_contra hne
    exact hS (if_neg hne)

/-- When every next rule has a nonnegative exponent `b`, and `b = 0` if there is none, the
references of a move have the exponent `b`. -/
lemma referenceExponent_move_eq (k : (chain c n).ProdFun) (i : Fin n) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ S : Fin n, S.1 = i.1 + 1 → (chain c n).solvedChargeExponent k S = b)
    (h0 : ¬ i.1 + 1 < n → b = 0) :
    (chain c n).referenceExponent k ((chain c n).mult i true) = b := by
  refine le_antisymm (referenceExponent_move_le k i hb fun S hS => (h S hS).le) ?_
  by_cases hl : i.1 + 1 < n
  · rw [← h ⟨i.1 + 1, hl⟩ rfl]
    refine le_referenceExponent k ?_
    rw [mult_true, if_pos rfl]
    exact one_ne_zero
  · rw [h0 hl]
    exact referenceExponent_nonneg (productive_chain c n) k _

/-- The move is the only production other than the loop. -/
lemma iInf_ne_false (i : Fin n) (f : (chain c n).Production i → ℝ) :
    ⨅ q : {q // q ≠ (false : (chain c n).Production i)}, f q.1 = f true := by
  have : Nonempty {q // q ≠ (false : (chain c n).Production i)} := ⟨⟨true, nofun⟩⟩
  refine (iInf_congr fun q => ?_).trans ciInf_const
  obtain ⟨q, hq⟩ := q
  cases q with
  | false => exact absurd rfl hq
  | true => rfl

/-- **One step along the chain with one reference in the loops**: where the power is `0` at the loop
and `1` at the move, the exponent of a rule is half of one plus the exponent of the references of
its move, when the latter is at most `1`. -/
lemma solvedChargeExponent_step (d : ∀ i, (chain 1 n).Production i) (i : Fin n) (hd : d i = false)
    (h : (chain 1 n).referenceExponent (chosenPowers d) ((chain 1 n).mult i true) ≤ 1) :
    (chain 1 n).solvedChargeExponent (chosenPowers d) i =
      (1 + (chain 1 n).referenceExponent (chosenPowers d) ((chain 1 n).mult i true)) / 2 := by
  have h0 : ∀ inst : DecidableEq (Fin n), (chain 1 n).referenceExponent (chosenPowers d)
      (@Function.update _ _ inst ((chain 1 n).mult i false) i 0) = 0 := by
    intro inst
    have : Function.update ((chain 1 n).mult i false) i 0 = fun _ => 0 := by
      funext S
      by_cases hS : S = i
      · subst hS; simp
      · rw [Function.update_of_ne hS, mult_false, if_neg hS]
    rw [this, referenceExponent]
    have : Nonempty (Fin n) := ⟨i⟩
    simp
  have h1 := referenceExponent_nonneg (productive_chain 1 n) (chosenPowers d)
    ((chain 1 n).mult i true)
  rw [solvedChargeExponent_eq_of_linear_loop (productive_chain 1 n) (chosenPowers d) (p := false)
    (by rw [mult_false, if_pos rfl]), h0, iInf_ne_false i fun q => chosenPowers d i q -
      leastPower (chosenPowers d) i +
        (chain 1 n).referenceExponent (chosenPowers d) ((chain 1 n).mult i q),
    iInf_ne_false i fun q => chosenPowers d i q - leastPower (chosenPowers d) i,
    leastPower_chosenPowers]
  have e : chosenPowers d i true = 1 := by
    rw [chosenPowers, hd]
    exact if_neg nofun
  rw [e, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- One minus a power of one half is between zero and one. -/
lemma one_sub_inv_two_pow_mem (j : ℕ) :
    0 ≤ 1 - ((2 : ℝ) ^ j)⁻¹ ∧ 1 - ((2 : ℝ) ^ j)⁻¹ < 1 :=
  ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)), by
    have : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
    linarith⟩

/-- **The exponents along the chain with one reference in the loops**: a rule from which `j` rules
lead to the end of the row, itself included, has the exponent `1 − 2^{-j}`, at the powers `0` at
every loop and `1` at every move. -/
theorem solvedChargeExponent_linear (i : Fin n) :
    (chain 1 n).solvedChargeExponent (movePowers 1 n) i = 1 - ((2 : ℝ) ^ (n - i.1))⁻¹ := by
  rw [movePowers_eq_chosenPowers]
  refine chain_induction (P := fun i j => (chain 1 n).solvedChargeExponent
    (chosenPowers fun _ => false) i = 1 - ((2 : ℝ) ^ j)⁻¹) (fun i j hi ih => ?_) i
  have hj := one_sub_inv_two_pow_mem j
  have hr := referenceExponent_move_eq _ i hj.1 ih fun hl => by
    obtain rfl : j = 0 := by omega
    simp
  rw [solvedChargeExponent_step _ i rfl (by rw [hr]; exact hj.2.le), hr, pow_succ, mul_inv]
  ring

/-- **The floor exponent of the chain with one reference in the loops**: `1 − 2^{-j}` at a rule from
which `j` rules lead to the end of the row. It is less than `1`, while the productive depth grows
with the chain. -/
theorem floorExponent_linear (i : Fin n) :
    (chain 1 n).floorExponent i = 1 - ((2 : ℝ) ^ (n - i.1))⁻¹ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨d, hd⟩ := exists_solvedChargeExponent_eq_floorExponent (G := chain 1 n) i
    rw [← hd]
    refine chain_induction (P := fun i j => (chain 1 n).solvedChargeExponent (chosenPowers d) i ≤
      1 - ((2 : ℝ) ^ j)⁻¹) (fun i j _ ih => ?_) i
    have hj := one_sub_inv_two_pow_mem j
    have hr := referenceExponent_move_le _ i hj.1 ih
    have hs : 1 - ((2 : ℝ) ^ (j + 1))⁻¹ = (1 + (1 - ((2 : ℝ) ^ j)⁻¹)) / 2 := by
      rw [pow_succ, mul_inv]
      ring
    cases hdi : d i with
    | false =>
      rw [solvedChargeExponent_step d i hdi (hr.trans hj.2.le), hs]
      linarith
    | true =>
      have h1 := solvedChargeExponent_le_of_references (productive_chain 1 n) (chosenPowers d)
        (R := i) true hj.1 fun S hS => ih S (by
          by_contra hne
          exact hS (if_neg hne))
      rw [leastPower_chosenPowers, sub_zero, chosenPowers, hdi, if_pos rfl, zero_add] at h1
      rw [hs]
      linarith
  · rw [← solvedChargeExponent_linear i, movePowers_eq_chosenPowers]
    exact solvedChargeExponent_chosenPowers_le _ i

/-- **The exponents along the chain with two references in the loops**: a rule from which `j` rules
lead to the end of the row, itself included, has the exponent `j`, at the powers `0` at every loop
and `1` at every move. -/
theorem solvedChargeExponent_branching (i : Fin n) :
    (chain 2 n).solvedChargeExponent (movePowers 2 n) i = (n - i.1 : ℕ) := by
  rw [movePowers_eq_chosenPowers]
  refine chain_induction (P := fun i j => (chain 2 n).solvedChargeExponent
    (chosenPowers fun _ => false) i = (j : ℝ)) (fun i j hi ih => ?_) i
  have hr := referenceExponent_move_eq _ i (Nat.cast_nonneg j) ih fun hl => by
    obtain rfl : j = 0 := by omega
    simp
  have hf := iInf_ne_false (c := 2) i fun q =>
    chosenPowers (G := chain 2 n) (fun _ => false) i q -
      leastPower (chosenPowers (G := chain 2 n) fun _ => false) i +
        (chain 2 n).referenceExponent (chosenPowers fun _ => false) ((chain 2 n).mult i q)
  rw [solvedChargeExponent_eq_of_branching_loop (productive_chain 2 n) _ (p := false)
    (by rw [mult_false, if_pos rfl]), hf, hr, leastPower_chosenPowers, chosenPowers,
    if_neg nofun, Nat.cast_succ]
  ring

/-- **The bound by the productive depth is attained**: along the chain with two references in the
loops the floor exponent of a rule is its productive depth, the number of rules from it to the end
of the row. -/
theorem floorExponent_branching (i : Fin n) :
    (chain 2 n).floorExponent i = (chain 2 n).depth i ∧ (chain 2 n).depth i = n - i.1 := by
  have h1 := floorExponent_le_depth (productive_chain 2 n) i
  have h2 := (chain 2 n).depth_le (mem_prodStage_chain i)
  have h3 := solvedChargeExponent_chosenPowers_le (G := chain 2 n) (fun _ => false) i
  rw [← movePowers_eq_chosenPowers, solvedChargeExponent_branching] at h3
  have h4 : n - i.1 ≤ (chain 2 n).depth i := by exact_mod_cast h3.trans h1
  have h5 := le_antisymm h2 h4
  exact ⟨le_antisymm h1 (by rw [h5]; exact h3), h5⟩

/-- **The denominator `2^n` is needed on `n` rules**: for `j < n` the exponent of the first rule of
the chain times `2^j` is no combination of the powers with integer coefficients, although every
power is `0` or `1`. -/
theorem two_pow_mul_exponent_ne_int_form {j : ℕ} (hj : j < n)
    (a : ∀ i, (chain 1 n).Production i → ℤ) :
    (2 : ℝ) ^ j * (chain 1 n).solvedChargeExponent (movePowers 1 n) ⟨0, by omega⟩ ≠
      ∑ i, ∑ p, (a i p : ℝ) * movePowers 1 n i p := by
  intro h
  have h1 : ∑ i, ∑ p, (a i p : ℝ) * movePowers 1 n i p =
      ((∑ i, ∑ p : Bool, a i p * if p then 1 else 0 : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h1, solvedChargeExponent_linear] at h
  set z : ℤ := ∑ i, ∑ p : Bool, a i p * if p then 1 else 0
  obtain ⟨d, rfl⟩ : ∃ d, n = j + (d + 1) := ⟨n - j - 1, by omega⟩
  have h2 : (2 : ℝ) ^ (j + (d + 1)) - 1 = z * 2 ^ (d + 1) := by
    rw [← h, Nat.sub_zero, pow_add]
    field_simp
  have h3 : (2 : ℤ) ^ (j + (d + 1)) - 1 = z * 2 ^ (d + 1) := by exact_mod_cast h2
  have h4 : (2 : ℤ) * (2 ^ (j + d) - z * 2 ^ d) = 1 := by
    rw [← add_assoc, pow_succ, pow_succ] at h3
    linarith
  omega

end ExponentChainWitness

end PricedGrammars
