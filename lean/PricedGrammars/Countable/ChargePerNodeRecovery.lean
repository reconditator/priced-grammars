/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.Moments

/-!
# A vector on the rules recovered from its pairings with the charge per node

The charge per node of a law at a charge that depends on the rule alone is that charge. So a vector
of finite total mass on the rules is determined by its pairings with the charge per node, as the
charge varies over the charges with values between one and two.

## Main results

* `CountableSkeleton.eq_of_forall_tsum_mul_chargePerNode_eq` — equal pairings at every charge with
  values in `[1, 2]` force equal vectors.
* `CountableSkeleton.chargePerNode_ruleConst` — the charge per node at a charge constant on every
  rule.

## Modeling decisions

* The pairing is `∑ R, u R * d R` in `[0, ∞]`, `d` the charge per node of the law. The first vector
  has finite total mass; the second may be any vector.

## Scope

* The law is any proper law. It need not finish.

## Tags

charge per node, pairing, left eigenvector
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge per node of a proper law at a charge that depends on the rule alone** is that
charge. -/
theorem chargePerNode_ruleConst (Q : G.ProperLaw) (c : V → ℝ≥0) (R : V) :
    G.chargePerNode (fun R _ => c R) Q.rows R = c R := by
  simp only [chargePerNode, ENNReal.tsum_mul_right]
  rw [show ∑' p, Q.rows R p = 1 from Q.tsum_rows R, one_mul]

/-- **The pairings with the charge per node of a proper law determine the vector**: two vectors on
the rules, the first of finite total mass, with equal pairings at every charge whose values lie in
`[1, 2]` are equal. -/
theorem eq_of_forall_tsum_mul_chargePerNode_eq (Q : G.ProperLaw) {u u' : V → ℝ≥0∞}
    (hu : ∑' R, u R ≠ ⊤)
    (h : ∀ γ : ∀ R, G.Production R → ℝ≥0, (∀ R p, 1 ≤ γ R p ∧ γ R p ≤ 2) →
      ∑' R, u R * G.chargePerNode γ Q.rows R = ∑' R, u' R * G.chargePerNode γ Q.rows R) :
    u = u' := by
  classical
  have key : ∀ (w : V → ℝ≥0∞) (S : V), ∑' R, w R *
      G.chargePerNode (fun R _ => if R = S then 2 else 1) Q.rows R = ∑' R, w R + w S := by
    intro w S
    have : ∀ R, w R * G.chargePerNode (fun R _ => if R = S then 2 else 1) Q.rows R =
        w R + (if R = S then w R else 0) := fun R => by
      rw [chargePerNode_ruleConst Q (fun R => if R = S then 2 else 1)]
      by_cases hR : R = S <;> simp [hR, mul_two]
    rw [tsum_congr this, ENNReal.tsum_add, tsum_ite_eq]
  have h1 : ∑' R, u R = ∑' R, u' R := by
    simpa [chargePerNode_ruleConst Q fun _ => 1] using h (fun _ _ => 1) fun _ _ => by norm_num
  funext S
  have hS := h (fun R _ => if R = S then 2 else 1) fun R _ => by
    by_cases hR : R = S <;> simp [hR]
  rw [key, key, ← h1] at hS
  exact (ENNReal.add_right_inj hu).mp hS

end CountableSkeleton

end PricedGrammars
