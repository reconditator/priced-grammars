/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law

/-!
# The uncapped depth-unrolled skeleton `G^{[∞]}`

The *uncapped depth-unrolled skeleton* of a countable skeleton `G` has the rules `(R, k)`, `k ∈ ℕ`
(the rule `R` at depth `k`), and at `(R, k)` the productions of `R`, the production `p` of `(R, k)`
referencing `(S, k + 1)` with the multiplicity `c_p(S)`. At the dial `𝔰` its charge is
`γ(p)𝔰^{-(k+1)}` on the copy of `p` at depth `k`. A row function of `G` (a law, a profile) is read
at every depth. It is the depth annotation of the finite library
(`PricedGrammars.Skeleton.depthReplicate`, capped at a depth and masked) with no cap and no mask.

## Main definitions

* `CountableSkeleton.depthUnrolled` — the skeleton `G^{[∞]}` on `V × ℕ`.
* `CountableSkeleton.depthUnrolledCharge` — the charge `γ(p)𝔰^{-(k+1)}` at depth `k`.
* `CountableSkeleton.depthUnrolledRows` — a row function of `G` read at every depth.
* `CountableSkeleton.ProperLaw.depthUnrolled` — a law of `G` read at every depth.

## Main results

* `CountableSkeleton.depthUnrolled_mult_succ`, `CountableSkeleton.depthUnrolled_mult_of_ne` — the
  copy of `p` at depth `k` references `(S, k + 1)` exactly `c_p(S)` times and no rule at another
  depth.
* `CountableSkeleton.meanMatrix_depthUnrolledRows_succ`,
  `CountableSkeleton.meanMatrix_depthUnrolledRows_of_ne` — the mean matrix of the rows read at every
  depth moves one depth down with the entries of `M_Q`.
* `CountableSkeleton.ProperLaw.depthUnrolled_rows` — the rows of the law read at every depth.

## Modeling decisions

* **Rules `V × ℕ`.** The depth is the second coordinate; there is no cap, so every production of
  `G` has a copy at every depth and no production is masked.
* **The dial `𝔰 ∈ ℝ≥0`.** The charge is real-valued with `𝔰⁻¹` computed in `ℝ≥0` (`0⁻¹ = 0`); it is
  the dial's charge for `𝔰 > 0`.

## Scope

Nothing here relates the pricing of `G^{[∞]}` to the dial of `G`; the level-scaled fixed points,
the least fixed point of the copy and its expected charge are statements about these objects.

## Tags

countable skeleton, depth annotation, unrolled skeleton, dial, varying environment
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- The embedding of the rules into depth `k`. -/
def depthEmbedding (k : ℕ) : V ↪ V × ℕ :=
  ⟨fun S => (S, k), fun _ _ h => congrArg Prod.fst h⟩

/-- **The uncapped depth-unrolled skeleton** `G^{[∞]}`: rules `(R, k)`, the productions of `R` at
`(R, k)`, the copy of `p` at depth `k` referencing `(S, k + 1)` with multiplicity `c_p(S)`. -/
def depthUnrolled : CountableSkeleton (V × ℕ) where
  Production x := G.Production x.1
  countable x := G.countable x.1
  nonempty x := G.nonempty x.1
  mult x p := (G.mult x.1 p).embDomain (depthEmbedding (x.2 + 1))

/-- **The charge of `G^{[∞]}` at the dial `𝔰`**: `γ(p)𝔰^{-(k+1)}` on the copy of `p` at depth `k`;
at `𝔰 = 0` it is `0`. -/
def depthUnrolledCharge (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0) :
    ∀ x, G.depthUnrolled.Production x → ℝ≥0 :=
  fun x p => γ x.1 p * s⁻¹ ^ (x.2 + 1)

/-- **A row function read at every depth**: the copy of `p` at depth `k` gets the value of `p`. -/
def depthUnrolledRows (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ x, G.depthUnrolled.Production x → ℝ≥0∞ :=
  fun x p => Q x.1 p

variable {G}

/-- **A law read at every depth**: the row of `(R, k)` is the row of `R`. -/
def ProperLaw.depthUnrolled (Q : G.ProperLaw) : G.depthUnrolled.ProperLaw where
  productionLaw x := Q.productionLaw x.1

/-- **The rows of the law `Q` read at every depth** are the row function of `Q` read at every depth.
-/
@[simp]
theorem ProperLaw.depthUnrolled_rows (Q : G.ProperLaw) :
    Q.depthUnrolled.rows = G.depthUnrolledRows Q.rows := rfl

theorem depthUnrolledCharge_apply (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0) (R : V) (k : ℕ)
    (p : G.Production R) : G.depthUnrolledCharge γ s (R, k) p = γ R p * s⁻¹ ^ (k + 1) := rfl

/-- The copy of `p` at depth `k` references `(S, k + 1)` exactly `c_p(S)` times. -/
@[simp]
theorem depthUnrolled_mult_succ (R : V) (k : ℕ) (p : G.Production R) (S : V) :
    G.depthUnrolled.mult (R, k) p (S, k + 1) = G.mult R p S :=
  Finsupp.embDomain_apply_self (depthEmbedding (k + 1)) _ S

/-- The copy of `p` at depth `k` references no rule at a depth other than `k + 1`. -/
theorem depthUnrolled_mult_of_ne (R : V) (k : ℕ) (p : G.Production R) (S : V) {j : ℕ}
    (hj : j ≠ k + 1) : G.depthUnrolled.mult (R, k) p (S, j) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨_, h⟩ => hj (congrArg Prod.snd h).symm

/-- The mean matrix of a row function read at every depth moves one depth down with the entries of
the mean matrix of the row function. -/
theorem meanMatrix_depthUnrolledRows_succ (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) (k : ℕ) :
    G.depthUnrolled.meanMatrix (G.depthUnrolledRows Q) (R, k) (S, k + 1) = G.meanMatrix Q R S := by
  rw [meanMatrix_apply, meanMatrix_apply]
  refine tsum_congr fun p => ?_
  exact congrArg (fun n : ℕ => Q R p * (n : ℝ≥0∞)) (depthUnrolled_mult_succ R k p S)

/-- The mean matrix of a row function read at every depth vanishes from depth `k` to every depth
other than `k + 1`. -/
theorem meanMatrix_depthUnrolledRows_of_ne (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) (k : ℕ)
    {j : ℕ} (hj : j ≠ k + 1) :
    G.depthUnrolled.meanMatrix (G.depthUnrolledRows Q) (R, k) (S, j) = 0 := by
  rw [meanMatrix_apply]
  exact ENNReal.tsum_eq_zero.mpr fun p => by
    rw [depthUnrolled_mult_of_ne R k p S hj, Nat.cast_zero, mul_zero]

end CountableSkeleton

end PricedGrammars

end
