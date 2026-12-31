/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Countable.Finishing

/-!
# First-entrance means at a core rule set

At a set `V₀` of rules and a row function `Q`, the *first-entrance mean matrix* `M^{V₀}(R, S)`
(`R, S ∈ V₀`) is the expected number of `S`-leaves below an `R`-node before the next core-rule
nodes, and the *expected charge of the piece* `d^{V₀}(R)` the expected charge accumulated there.
Both are kernel objects of the mean matrix `M_Q`: `M^{V₀}` is its first-entrance kernel on `V₀`
(`NonnegKernel.firstEntranceKernel`, the Schur complement
`M_{V₀V₀} + M_{V₀,¬V₀}(Σ_n M_{¬V₀}^n) M_{¬V₀,V₀}`), and `d^{V₀}` is the potential of the charge per
node under the taboo kernel at `V₀`. They count the infinite pieces below the node too; for a law,
over the finite blocks the block law gives at most these means, and exactly these at a rule where
the row mass is one.

## Main definitions

* `CountableSkeleton.pieceExpectedCharge` — the expected charge of the piece `d^{V₀}`.

## Main results

* `CountableSkeleton.meanMatrix_killedRegion` — the mean matrix of the killed region at the same
  rows is the taboo kernel of the mean matrix at `V₀`; no hypothesis.
* `CountableSkeleton.pieceExpectedCharge_eq_expectedCharge` — the expected charge of the piece is
  the expected charge of the killed region at the same rows; no hypothesis.
* `CountableSkeleton.coe_blockMult_eq_accumulatedCharge` — the number of `S`-leaves of a block
  (`S ∈ V₀`) is the accumulated number of references to `S` over its nodes.
* `CountableSkeleton.tsum_blockLaw_mul_blockMult_le`,
  `CountableSkeleton.tsum_blockLaw_mul_blockMult_eq` — for a law, the mean reference multiset of the
  block law at `R ∈ V₀` is at most the first-entrance mean `M^{V₀}(R, S)`, with equality where the
  row mass at `R` is one.
* `CountableSkeleton.tsum_blockLaw_mul_inlineOntoCharge_le`,
  `CountableSkeleton.tsum_blockLaw_mul_inlineOntoCharge_eq` — for a law and every charge, the
  expected charge of the block law at `R ∈ V₀` is at most the expected charge of the piece,
  with equality where the row mass at `R` is one.

## Modeling decisions

* **Kernel objects, not block sums.** `M^{V₀}` and `d^{V₀}` count the `S`-leaves and the charges of
  the infinite pieces below a node as well, so they are defined from the mean matrix and the charge
  per node, not as means of the block law; the inequalities above relate the two.
* **No grammar-side name for `M^{V₀}`.** The first-entrance mean matrix of a row function `Q` is
  `(G.meanMatrix Q).firstEntranceKernel V₀`, a `NonnegKernel V₀`; its powers and potential are
  that type's.
* **Values in `[0, ∞]`.** Every object is a series in `ℝ≥0∞`; no finiteness is assumed.

## Scope

No identity between the powers of `M^{V₀}` and the tree-law visitation of `M_Q`, and no relation
between `d^{V₀}` and the expected charge of the skeleton, is proved here. The expected block size
and the second moments of the block are not defined. Nothing is said where the row mass is below one
beyond the inequalities.

## Tags

countable skeleton, core rule set, first-entrance mean, Schur complement, expected charge of the
piece, block
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The expected charge of the piece** `d^{V₀}(R)` at `R ∈ V₀`: the charge per node of `Q` at a
charge `γ` accumulated below an `R`-node before the next core-rule nodes, the potential of the
charge per node under the taboo kernel of the mean matrix at `V₀`. -/
def pieceExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set
    V) :
    V₀ → ℝ≥0∞ :=
  fun R => ((G.meanMatrix Q).taboo V₀).potential (G.chargePerNode γ Q) R

variable {G}

/-- **The mean matrix of the killed region is the taboo kernel** of the mean matrix at `V₀`. -/
theorem meanMatrix_killedRegion (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) :
    (G.killedRegion V₀).meanMatrix Q = (G.meanMatrix Q).taboo V₀ := by
  classical
  ext R S
  rw [meanMatrix_apply]
  by_cases hS : S ∈ V₀
  · rw [NonnegKernel.taboo_apply_of_mem _ hS]
    refine ENNReal.tsum_eq_zero.mpr fun p => ?_
    rw [killedRegion_mult_apply, if_pos hS, Nat.cast_zero, mul_zero]
  · rw [NonnegKernel.taboo_apply_of_notMem _ hS, meanMatrix_apply]
    refine tsum_congr fun p => ?_
    rw [killedRegion_mult_apply, if_neg hS]

/-- **The expected charge of the piece is the expected charge of the killed region** at the same
rows. -/
theorem pieceExpectedCharge_eq_expectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V) (R : V₀) :
    G.pieceExpectedCharge γ Q V₀ R = (G.killedRegion V₀).expectedCharge γ Q R := by
  rw [pieceExpectedCharge, expectedCharge, meanMatrix_killedRegion]
  rfl

/-- **The `S`-leaves of a block are its accumulated number of references to `S`** (`S ∈ V₀`): the
sum over its nodes of `c_{p_u}(S)`. -/
theorem coe_blockMult_eq_accumulatedCharge (V₀ : Set V) {S : V} (hS : S ∈ V₀) {R : V}
    (blk : G.Block V₀ R) :
    (G.blockMult V₀ blk S : ℝ≥0∞) =
      Derivation.accumulatedCharge (G := G.killedRegion V₀) (fun T p => (G.mult T p S : ℝ≥0))
        blk := by
  classical
  induction blk with
  | node p ch ih =>
    rw [blockMult_node_apply, if_pos hS, Derivation.accumulatedCharge_node]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ih T i)

/-- The first-entrance mean of a row function as a potential under the taboo kernel. -/
theorem firstEntranceKernel_meanMatrix_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V)
    (R S : V₀) :
    (G.meanMatrix Q).firstEntranceKernel V₀ R S =
      (G.killedRegion V₀).expectedCharge (fun T p => (G.mult T p S : ℝ≥0)) Q R := by
  rw [NonnegKernel.firstEntranceKernel, NonnegKernel.restrict_apply,
    NonnegKernel.green_mul_apply_eq_potential, expectedCharge, meanMatrix_killedRegion]
  congr 1

/-- **The mean reference multiset of the block law is at most the first-entrance mean**: for a law,
`Σ_blk Q^{V₀}(blk|R)·c_blk(S) ≤ M^{V₀}(R, S)` at `R, S ∈ V₀`. -/
theorem tsum_blockLaw_mul_blockMult_le (Q : G.ProperLaw) (V₀ : Set V) (R S : V₀) :
    ∑' blk : G.Block V₀ R, G.blockLaw Q.rows V₀ R blk * G.blockMult V₀ blk S ≤
      (G.meanMatrix Q.rows).firstEntranceKernel V₀ R S := by
  simp_rw [blockLaw, coe_blockMult_eq_accumulatedCharge V₀ S.2]
  rw [firstEntranceKernel_meanMatrix_apply]
  exact tsum_derivMass_mul_accumulatedCharge_le _
    (extinctionVector_le_one (Q.toKilledRegion V₀)) R

/-- **For a law, where the row mass is one, the mean reference multiset of the block law is the
first-entrance mean.** -/
theorem tsum_blockLaw_mul_blockMult_eq (Q : G.ProperLaw) (V₀ : Set V) (R S : V₀)
    (hR : G.rowMass Q.rows V₀ R = 1) :
    ∑' blk : G.Block V₀ R, G.blockLaw Q.rows V₀ R blk * G.blockMult V₀ blk S =
      (G.meanMatrix Q.rows).firstEntranceKernel V₀ R S := by
  simp_rw [blockLaw, coe_blockMult_eq_accumulatedCharge V₀ S.2]
  rw [firstEntranceKernel_meanMatrix_apply]
  exact tsum_derivMass_mul_accumulatedCharge_eq _ (Q.toKilledRegion V₀)
    ((congrFun (rowMass_eq_extinctionVector Q.rows V₀) R).symm.trans hR)

/-- **The expected charge of the block law is at most the expected charge of the piece**: for
a law and every charge, `Σ_blk Q^{V₀}(blk|R)·Γ(blk) ≤ d^{V₀}(R)` at `R ∈ V₀`. -/
theorem tsum_blockLaw_mul_inlineOntoCharge_le (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (V₀ : Set V) (R : V₀) :
    ∑' blk : G.Block V₀ R, G.blockLaw Q.rows V₀ R blk * G.inlineOntoCharge γ V₀ R blk ≤
      G.pieceExpectedCharge γ Q.rows V₀ R := by
  simp_rw [coe_inlineOntoCharge, blockLaw]
  rw [pieceExpectedCharge_eq_expectedCharge]
  exact tsum_derivMass_mul_accumulatedCharge_le _
    (extinctionVector_le_one (Q.toKilledRegion V₀)) R

/-- **For a law, where the row mass is one, the expected charge of the block law is the expected
charge of the piece.** -/
theorem tsum_blockLaw_mul_inlineOntoCharge_eq (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (V₀ : Set V) (R : V₀) (hR : G.rowMass Q.rows V₀ R = 1) :
    ∑' blk : G.Block V₀ R, G.blockLaw Q.rows V₀ R blk * G.inlineOntoCharge γ V₀ R blk =
      G.pieceExpectedCharge γ Q.rows V₀ R := by
  simp_rw [coe_inlineOntoCharge, blockLaw]
  rw [pieceExpectedCharge_eq_expectedCharge]
  exact tsum_derivMass_mul_accumulatedCharge_eq _ (Q.toKilledRegion V₀)
    ((congrFun (rowMass_eq_extinctionVector Q.rows V₀) R).symm.trans hR)

end CountableSkeleton

end PricedGrammars

end
