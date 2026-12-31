/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.TruncationBracketsGeneral

/-!
# The iterate from zero is the expected charge of the grammar unrolled to a depth

The `n`-th iterate from zero of the charged operator prices the grammar unrolled to depth `n`. On
the depth-unrolled copy, the rule `(R, k)` with `k < n` takes the row
`m_p·Φ^{n−k}(0)(R)/γ_{Φ^{n−k−1}(0)}(p)` and the charge of `p`; from depth `n` on every production
is charged nothing. The expected charge of that copy from `(R, k)` is `Φ^{n−k}(0)(R)`, so from `(R,
0)` it is `Φ^n(0)(R)`.

## Main results

* `CountableSkeleton.expectedCharge_unrolled_eq_iterate_zero` — the expected charge, at every rule
of the copy, at a positive charge and a closed share profile.
* `CountableSkeleton.tsum_unrolledRows_eq_one` — the rows above depth `n` sum to one wherever the
iterate is positive, at a positive charge and a closed share profile.

## Modeling decisions

* The copy is `CountableSkeleton.depthUnrolled`. The rows from depth `n` on are any rows: with the
  charge `0` there, they do not enter the expected charge.
* The charge is positive on every production and the shares sum to one at every rule, zero shares
  allowed; the skeleton need not be productive.

## Scope

* The rows depend on `n`: no single law on the copy has all the iterates as its expected charges.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge of the grammar unrolled to depth `n`**: the charge of the production above depth
`n`, and `0` from depth `n` on. -/
def unrolledCharge (γ : ∀ R, G.Production R → ℝ≥0) (n : ℕ) :
    ∀ x, G.depthUnrolled.Production x → ℝ≥0 :=
  fun x p => if x.2 < n then γ x.1 p else 0

/-- **The rows of the grammar unrolled to depth `n`**: at depth `k < n` the row
`m_p·Φ^{n−k}(0)(R)/γ_{Φ^{n−k−1}(0)}(p)`; from depth `n` on, the rows `Q`. A quotient with
denominator zero is `0` where its numerator is zero and `∞` otherwise. -/
noncomputable def unrolledRows (γ : ∀ R, G.Production R → ℝ≥0) (m Q : ∀ R, G.Production R → ℝ≥0∞)
    (n : ℕ) : ∀ x, G.depthUnrolled.Production x → ℝ≥0∞ :=
  fun x p => if x.2 < n then m x.1 p * (G.chargedPhiAtShares γ m)^[n - x.2] 0 x.1 /
    G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n - (x.2 + 1)] 0) p else Q x.1 p

/-- The mean matrix of any rows on the copy reads a vector one depth down. -/
theorem meanMatrix_depthUnrolled_smul_apply (ρ : ∀ x, G.depthUnrolled.Production x → ℝ≥0∞)
    (y : V × ℕ → ℝ≥0∞) (R : V) (k : ℕ) :
    (G.depthUnrolled.meanMatrix ρ • y) (R, k) =
      ∑' p : G.Production R, ρ (R, k) p *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y (S, k + 1) := by
  rw [meanMatrix_smul_apply]
  refine tsum_congr fun p => congrArg (ρ (R, k) p * ·) ?_
  change ∑ S ∈ ((G.mult R p).embDomain (depthEmbedding (k + 1))).support, _ = _
  rw [Finsupp.support_embDomain, Finset.sum_map]
  exact Finset.sum_congr rfl fun S _ => by rw [← depthUnrolled_mult_succ R k p S]; rfl

/-- **The iterate from zero is the expected charge of the grammar unrolled to depth `n`**: at every
rule `(R, k)` of the copy the expected charge is `Φ^{n−k}(0)(R)`. Here `γ` is a positive charge and
`m` is a closed share profile. -/
theorem expectedCharge_unrolled_eq_iterate_zero {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) (k : ℕ) :
    G.depthUnrolled.expectedCharge (unrolledCharge γ n) (unrolledRows γ m Q n) (R, k) =
      (G.chargedPhiAtShares γ m)^[n - k] 0 R := by
  have hzero : ∀ S j, n ≤ j →
      G.depthUnrolled.expectedCharge (unrolledCharge γ n) (unrolledRows γ m Q n) (S, j) = 0 := by
    intro S j hj
    have hle := expectedCharge_le_of_le (G := G.depthUnrolled) (γ := unrolledCharge γ n)
      (Q := unrolledRows γ m Q n) (y := fun x => if n ≤ x.2 then 0 else ⊤) (fun x => by
        obtain ⟨T, i⟩ := x
        by_cases hi : n ≤ i
        · refine le_of_eq ?_
          rw [Pi.add_apply, meanMatrix_depthUnrolled_smul_apply, chargePerNode_apply]
          simp [unrolledCharge, hi, not_lt.2 hi, Nat.le_succ_of_le hi]
        · simp [hi])
    simpa [hj] using hle (S, j)
  induction hd : n - k generalizing R k with
  | zero => exact hzero R k (by omega)
  | succ d ih =>
    have hk : k < n := by omega
    rw [expectedCharge_eq, Pi.add_apply, meanMatrix_depthUnrolled_smul_apply, chargePerNode_apply,
      congrFun (iterate_succ_zero_recursion hγ hm d).1 R, Pi.add_apply, meanMatrix_smul_apply,
      chargePerNode_apply]
    have hrow : ∀ p : G.Production R, unrolledRows γ m Q n (R, k) p =
        m R p * (G.chargedPhiAtShares γ m)^[d + 1] 0 R /
          G.prodCharge γ ((G.chargedPhiAtShares γ m)^[d] 0) p := fun p => by
      change (if k < n then _ else _) = _
      rw [if_pos hk, hd, show n - (k + 1) = d by omega]
    congr 1
    · refine tsum_congr fun p => ?_
      rw [hrow p]
      change _ * ((if k < n then γ R p else 0 : ℝ≥0) : ℝ≥0∞) = _
      rw [if_pos hk]
    · refine tsum_congr fun p => ?_
      rw [hrow p]
      refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
      rw [ih S (k + 1) (by omega)]

/-- **The rows above depth `n` are probability rows** wherever the iterate they stand on is
positive. Here `γ` is a positive charge and `m` is a closed share profile. -/
theorem tsum_unrolledRows_eq_one {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {n k : ℕ} (hk : k < n) {R : V}
    (hpos : 0 < (G.chargedPhiAtShares γ m)^[n - k] 0 R) :
    ∑' p, unrolledRows γ m Q n (R, k) p = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
  rw [hd] at hpos
  rw [← (iterate_succ_zero_recursion hγ hm d).2 R hpos]
  refine tsum_congr fun p => ?_
  change (if k < n then _ else _) = _
  rw [if_pos hk, hd, show n - (k + 1) = d by omega]

end CountableSkeleton

end PricedGrammars
