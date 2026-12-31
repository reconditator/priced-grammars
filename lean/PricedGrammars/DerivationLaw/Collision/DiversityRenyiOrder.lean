/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.DiversityLadder
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
import PricedGrammars.Classical.InformationTheory.EntropyCharacterization

/-!
# The order-`α` diversities, and the row-level facts behind compounding

A diversity is an effective count: a rule with `n` equally likely productions
should be worth `n`, and a derivation that visits a rule many times should
multiply that rule's own count once per visit. The second requirement is
the **compounding identity** — the diversity of a whole derivation is the
product of the rows' own diversities, each raised to the expected number of
visits the derivation makes to that row.

This module sets up the objects in which that identity is read and proves its row-level
ingredients. The order-`α` family reads the derivation law's graded mass at an exponent and
rescales it; order two is the collision reading and the far end reads the single most likely
derivation. At order one the defining exponent is undefined, and the family takes the
diversity there (the classical limit of the rungs at order one; that limit is not proved
here). A uniform row is worth its production count at every order, so on a grammar whose rows
are all uniform the compounded product does not depend on the order: whatever separates the
orders comes from the derivation law, not from the rows.

The module also proves the real-number identities that separate the two sides on the two-rule
grammar at equal shares, whose first rule has three derivations with probabilities one half,
one quarter, one quarter: there the compounded value is `(2^{3/2})^{1-k}` at every order `k`
and the power sum is `(1/2)^k·(2·(1/2)^k) + (1/2)^k`; their difference is a square, positive
away from order one; and eight thirds is strictly below `2^{3/2}`.

The two-rule identities are read by `PricedGrammars.Witness.StrictLadderWitness`, on which
compounding fails away from order one, and by
`PricedGrammars.Witness.DiversityLadderStrictWitness`.

## Main definitions

* `PricedGrammars.DerivationLaw.renyiOrder` — the order-`α` diversity
  of an assignment, taking the diversity at order one.
* `PricedGrammars.DerivationLaw.rowRenyi` — the same reading of a
  single row.

## Main results

* `renyiOrder_one`, `renyiOrder_of_ne_one`, `renyiOrder_two`, `rowRenyi_one`,
  `rowRenyi_of_ne_one` — the unfolding of the two families.
* `ruleEntropy_of_uniform`, `rowRenyi_of_uniform` — a uniform row has entropy `log n_R` and is
  worth its production count `n_R` at every order.
* `prod_rowRenyi_eq_of_uniform` — on a grammar whose rows are all uniform, the product of the row
  readings raised to any exponents `w` is the same at every two orders.
* `minEntropyDiversity_le_renyiOrder_two` — the far end of the ladder never exceeds the
  collision rung, at every assignment with no hypothesis.
* `PricedGrammars.DerivationLaw.sub_compounded_unifPair_eq_sq`,
  `PricedGrammars.DerivationLaw.compounded_lt_derivMass_unifPair` — the power sum minus
  the compounded value is a square, so away from order one the compounded value is strictly
  below the power sum (identities of real numbers).
* `StrictLadderWitness.eight_div_three_lt_two_rpow` — `8/3 < 2^{3/2}`.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type of rules; an assignment `Q` is
  any row family, for instance the pricing output of a charge and a share vector. The module
  measures the law `Q` induces on derivations; it builds no law from probabilities.
* **The order-one value is set.** `renyiOrder` is the raw order-`α` rung away from one and the
  diversity at one, valued in `ℝ≥0∞`; the row readings `rowRenyi` and the diversity are
  real-valued.
* **The witness numbers are real-number statements.** `sub_compounded_unifPair_eq_sq` and
  `compounded_lt_derivMass_unifPair` are stated on the closed-form values, not on a grammar.

## Scope

No compounding identity is stated or proved here, at order one or at any other order, and no failure
of compounding is stated on a grammar: the witness inequalities are identities of real numbers, and
their reading as the two sides of compounding on the two-rule grammar is not proved here. No
axiomatic characterisation of the diversity (grouping, symmetry, continuity, calibration) is stated.
The convergence of the rungs to the diversity at order one is not proved here.

## Implementation notes

### Why the family is redefined rather than used raw

The order-`α` diversity of a law is its graded mass raised to `1 / (1 - α)`,
and at `α = 1` that exponent is not a real number. Lean's division makes the
raw expression evaluate to one there, which is a junk value and not the limit.
So the family used here is the raw one away from order one and the diversity
at order one, and every statement about the family is stated on that object. The raw rung is
still what the family unfolds to away from one, and that unfolding is a
theorem (`renyiOrder_of_ne_one`).

## Tags

witness, compounding, Renyi diversity, entropy, effective count, skeleton, derivation tree
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Matrix

namespace PricedGrammars

namespace DerivationLaw

open PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The order-`α` family, with the hole at order one filled -/

/-- **The diversity of order `α` at an assignment.** Away from order one it is
the ladder's rung of the assignment's derivation law; at order one — where the
defining exponent is not a real number — it is the diversity, the classical
limit of the rungs at order one (that limit is not proved here). -/
noncomputable def renyiOrder (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (α : ℝ) (R : V) : ℝ≥0∞ :=
  if α = 1 then ENNReal.ofReal (diversity G Q R)
  else renyiDiversity (ResidualLedger.lawOf G Q) α R

/-- At order one the family is the diversity. -/
theorem renyiOrder_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    renyiOrder G Q 1 R = ENNReal.ofReal (diversity G Q R) := if_pos rfl

/-- Away from order one the family is the raw rung of the derivation law. -/
theorem renyiOrder_of_ne_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    {α : ℝ} (hα : α ≠ 1) (R : V) :
    renyiOrder G Q α R = renyiDiversity (ResidualLedger.lawOf G Q) α R := if_neg hα

/-- Order two is the collision rung. -/
theorem renyiOrder_two (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    renyiOrder G Q 2 R = collisionDiversity (ResidualLedger.lawOf G Q) R := by
  rw [renyiOrder_of_ne_one G Q (ne_of_gt one_lt_two) R,
    renyiDiversity_two_eq_collisionDiversity]

/-! ### The same reading of a single row -/

/-- **The order-`α` diversity of one row.** A row is a finite probability
vector, and its order-`α` reading is the same rescaled power sum, with the
hole at order one filled by the exponential of the row entropy. JUNK VALUES: a zero entry of the row
counts `1` at order zero and enters as `0` at a negative order. -/
noncomputable def rowRenyi (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (α : ℝ) (R : V) : ℝ :=
  if α = 1 then Real.exp (ruleEntropy G Q R) else (∑ p, (Q R p) ^ α) ^ (1 / (1 - α))

omit [DecidableEq V] in
/-- At order one the row reading is the exponential of the row entropy. -/
theorem rowRenyi_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    rowRenyi G Q 1 R = Real.exp (ruleEntropy G Q R) := if_pos rfl

omit [DecidableEq V] in
/-- Away from order one the row reading is the rescaled power sum. -/
theorem rowRenyi_of_ne_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    {α : ℝ} (hα : α ≠ 1) (R : V) :
    rowRenyi G Q α R = (∑ p, (Q R p) ^ α) ^ (1 / (1 - α)) := if_neg hα

omit [DecidableEq V] in
/-- **A uniform row's entropy is the logarithm of its production count.** This
is the calibration a diversity is supposed to have, read one rule at a time. -/
theorem ruleEntropy_of_uniform (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) {R : V}
    (hQ : ∀ p : G.Production R, Q R p = ((G.n R : ℝ))⁻¹) :
    ruleEntropy G Q R = Real.log (G.n R) := by
  have hcard : (Finset.univ : Finset (G.Production R)).card = G.n R := Finset.card_univ
  rw [ruleEntropy, funext hQ, ← hcard,
    InformationTheory.entropy_const_inv Finset.univ
      (Finset.card_pos.mp (by rw [hcard]; exact (G.n_pos R)))]

omit [DecidableEq V] in
/-- **A uniform row is worth its production count, at every order.** This is
why a grammar with uniform rows compounds to the same value whatever the order
is: the order can only be read off a law that is not uniform. -/
theorem rowRenyi_of_uniform (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (α : ℝ) {R : V} (hQ : ∀ p : G.Production R, Q R p = ((G.n R : ℝ))⁻¹) :
    rowRenyi G Q α R = G.n R := by
  have hcard : (Finset.univ : Finset (G.Production R)).card = G.n R := Finset.card_univ
  have hpos : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  by_cases hα : α = 1
  · rw [hα, rowRenyi_one, ruleEntropy_of_uniform G Q hQ, Real.exp_log hpos]
  · have hsum : ∑ p : G.Production R, (Q R p) ^ α = ((G.n R : ℝ)) ^ (1 - α) := by
      have hterm : ∀ p : G.Production R, (Q R p) ^ α = (((G.n R : ℝ)) ^ α)⁻¹ := fun p => by
        rw [hQ p, Real.inv_rpow hpos.le]
      rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, hcard, nsmul_eq_mul,
        Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
    have hne : (1 : ℝ) - α ≠ 0 := sub_ne_zero_of_ne (Ne.symm hα)
    rw [rowRenyi_of_ne_one G Q hα R, hsum, ← Real.rpow_mul hpos.le,
      mul_one_div_cancel hne, Real.rpow_one]

/-! ### The compounding identity -/

omit [DecidableEq V] in
/-- **On a grammar whose every row is uniform the compounded side does not
depend on the order.** Each row is worth its own production count at every
order, so the whole product is order-free — whatever separates the orders has to
come from the derivation law, not from the rows. -/
theorem prod_rowRenyi_eq_of_uniform (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (huni : ∀ (R : V) (p : G.Production R), Q R p = ((G.n R : ℝ))⁻¹)
    (α β : ℝ) (w : V → ℝ) :
    ∏ R : V, rowRenyi G Q α R ^ w R = ∏ R : V, rowRenyi G Q β R ^ w R :=
  Finset.prod_congr rfl fun R _ => by
    rw [rowRenyi_of_uniform G Q α (huni R), rowRenyi_of_uniform G Q β (huni R)]

/-! ### The far end below the collision rung -/

variable {G : Skeleton V}

/-- **The far end never exceeds the collision rung**, at every law and with no
hypothesis: the ladder descends. -/
theorem minEntropyDiversity_le_renyiOrder_two (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    minEntropyDiversity (ResidualLedger.lawOf G Q) R ≤ renyiOrder G Q 2 R := by
  rw [renyiOrder_two]
  exact minEntropyDiversity_le_collisionDiversity _ R

/-! ### The two sides on the witness numbers -/

/-- Two to the three halves squares to eight. -/
theorem two_rpow_three_half_sq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by rw [Nat.cast_ofNat, Nat.cast_ofNat]; ring,
    Real.rpow_natCast]
  ring

/-- **The power sum minus the compounded value is a square.** Both sides of the compounding
identity are powers of two here, and their difference collects into a half to the order times
the square of `2 ^ ((1 − k)/2) − 1` — the quadratic whose discriminant vanishes, which is why
the two sides can agree at one order only. -/
theorem sub_compounded_unifPair_eq_sq (k : ℝ) :
    (1 / 2 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k
        - ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 - k)
      = (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ ((1 - k) / 2) - 1) ^ 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hb2 : ((2 : ℝ) ^ ((1 - k) / 2)) ^ 2 = 2 * (1 / 2 : ℝ) ^ k := by
    rw [pow_two, ← Real.rpow_add h2, show (1 - k) / 2 + (1 - k) / 2 = 1 - k by ring,
      Real.rpow_sub h2, Real.rpow_one, one_div, Real.inv_rpow h2.le]
    ring
  have hb3 : ((2 : ℝ) ^ ((1 - k) / 2)) ^ 3 = ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 - k) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 - k) / 2)) 3, ← Real.rpow_mul h2.le,
      ← Real.rpow_mul h2.le]
    congr 1
    push_cast
    ring
  linear_combination (-((1 / 2 : ℝ) ^ k + (2 : ℝ) ^ ((1 - k) / 2))) * hb2 + hb3

/-- **Away from order one the compounded value is strictly below the power sum.** The square
is positive unless `2 ^ ((1 − k)/2)` is one, and that happens only at order one. -/
theorem compounded_lt_derivMass_unifPair {k : ℝ} (hk : k ≠ 1) :
    ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 - k)
      < (1 / 2 : ℝ) ^ k * (2 * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k := by
  have hne : (2 : ℝ) ^ ((1 - k) / 2) - 1 ≠ 0 := by
    rcases lt_or_gt_of_ne hk with h | h
    · have h1 : (1 : ℝ) < (2 : ℝ) ^ ((1 - k) / 2) :=
        (Real.one_lt_rpow_iff_of_pos (by norm_num)).mpr (Or.inl ⟨by norm_num, by linarith⟩)
      exact sub_ne_zero_of_ne (ne_of_gt h1)
    · have h1 : (2 : ℝ) ^ ((1 - k) / 2) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      exact sub_ne_zero_of_ne (ne_of_lt h1)
  have hsq : 0 < (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ ((1 - k) / 2) - 1) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) k) (by positivity)
  linarith [sub_compounded_unifPair_eq_sq k]

end DerivationLaw

open scoped BigOperators ENNReal in
open PricedGrammars.DerivationLaw in
open Skeleton GradedMass DerivationLaw MostProbableDerivation in
/-- **Eight thirds is strictly below two to the three halves**: squaring, eight times nine
exceeds sixty-four. -/
lemma StrictLadderWitness.eight_div_three_lt_two_rpow : (8 / 3 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg (by positivity) _) ?_
  rw [two_rpow_three_half_sq, div_pow, div_lt_iff₀ (by positivity)]
  exact sub_pos.mp (by rw [show (8 : ℝ) * 3 ^ 2 - 8 ^ 2 = 8 from by ring]; positivity)

end PricedGrammars
