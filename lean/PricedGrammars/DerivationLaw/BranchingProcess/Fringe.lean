/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.Expectation
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment

/-!
# The fringe decomposition

The expected total of an arbitrary nonnegative *subtree statistic* over all the
nodes of one prescribed type, in a single random complete derivation drawn from the derivation law
`derivPMF L hsub` of a subcritical offspring law `L`.

For a family `χ` assigning to each type `S` and each complete derivation from `S` a
value in `ℝ≥0∞`, `derivFringeTotal χ S w` is the sum of `χ S` over the subtrees
rooted at the `S`-labelled nodes of `w`
(`derivFringeTotal_node` is its structural recursion).
The theorem is

`expect_derivFringeTotal` :  `E_R[ Σ_{S-nodes} χ(subtree) ] = v_R(S) · E_S[χ]`,

with `M` the mean matrix and `v_R(S) = Σ_k (Mᵏ)(R,S)` the expected number of `S`-nodes
(`expect_derivVisits`). It is proved depth by depth (`derivFringeAt`), the depth-`k` slice
contributing `(Mᵏ)(R,S)·E_S[χ]` (`tsum_weight_derivFringeAt`). At `χ ≡ 1` the identity reads as the
visit count of `expect_derivVisits`; no specialisation is stated as a theorem here.

## Main definitions

* `derivFringeAt` — the `χ`-total over the `S`-labelled nodes at depth exactly
  `k` of a complete derivation.
* `derivFringeTotal` — the same total over all `S`-labelled nodes, `∑' k`.

## Main results

The expectation results assume `IsSubcritical L` (the derivation law `derivPMF L hsub` needs it);
the structural lemmas on `derivFringeAt` and `derivFringeTotal` need no law. `χ` is any
`ℝ≥0∞`-valued family.

* `tsum_weight_derivFringeAt` — the depth slice: the weighted total of the
  depth-`k` fringe is `(Mᵏ)(R,S)` times the `χ`-mass of one derivation from `S`.
* `derivFringeTotal_node` — `derivFringeTotal` is
  the sum of `χ` over the `S`-labelled nodes, stated as a structural recursion
  (this needs no law).
* `expect_derivFringeTotal` — the fringe decomposition
  `E_R[ Σ_{S-nodes} χ(subtree) ] = (Σ_k (Mᵏ)(R,S)) · E_S[χ]`, an identity in `ℝ≥0∞`.

## Modeling decisions

* The random tree is a complete derivation drawn from `derivPMF L hsub R`; the offspring law `L` is
  an arbitrary input subject only to subcriticality.
* The statistic `χ` is a dependent family `∀ T, G.Derivation T → ℝ≥0∞`, evaluated on the
  subtree rooted at each `S`-node; working in `ℝ≥0∞` means both sides may be `⊤`, and
  no moment or integrability hypothesis is needed.
* The subtrees rooted at distinct `S`-nodes are NOT independent (nested ones contain one
  another), and no independence is assumed. What is used is that a node's presence and
  label are decided by its strict ancestry, which on this inductive tree type is the shape
  of the structural recursion rather than an extra assumption.
* `derivFringeTotal` is defined as the depth series `∑' k, derivFringeAt χ S w k`; the
  structural recursions confirm it is the sum over `S`-nodes.

## Scope

* Only the expectation of the fringe total is computed; its variance or distribution is
  not treated here.
* Every expectation statement needs `IsSubcritical L`; without it no derivation law is
  available and nothing is claimed.
* The identity is in `ℝ≥0∞`; finiteness of either side (e.g. of `E_S[χ]`) is not
  asserted, and reading it in `ℝ` requires finiteness proved elsewhere.

## Tags

branching process, multitype, fringe, subtree statistic, mean matrix
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The depth-graded fringe total -/

/-- The `χ`-total over the `S`-labelled nodes sitting at depth exactly `k`:
each such node contributes `χ` of the subtree it roots. -/
noncomputable def derivFringeAt (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S : V) :
    ∀ {R : V}, G.Derivation R → ℕ → ℝ≥0∞
  | R, w, 0 => if R = S then χ R w else 0
  | R, .node p ch, k + 1 =>
      ∑ c : Σ U : V, Fin (G.mult R p U), derivFringeAt χ S (ch c.1 c.2) k

/-- Depth `0` of the graded fringe total: only the root can contribute, and it
does so exactly when it is labelled `S`. -/
@[simp] lemma derivFringeAt_zero (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S : V)
    {R : V} (w : G.Derivation R) :
    derivFringeAt χ S w 0 = if R = S then χ R w else 0 := by
  cases w; rfl

/-- Structural recursion for the graded fringe total at a node: depth `k + 1`
below the root is depth `k` summed over the offspring. -/
lemma derivFringeAt_node_succ (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S : V)
    {R : V} (p : G.Production R) (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U)
    (k : ℕ) :
    derivFringeAt χ S (.node p ch) (k + 1)
      = ∑ c : Σ U : V, Fin (G.mult R p U),
          derivFringeAt χ S (ch c.1 c.2) k := rfl

/-- **The depth slice.** The weighted total of the depth-`k` fringe is `(Mᵏ)(R,S)` times the
`χ`-mass of a single derivation from `S`: the depth-`k` `S`-nodes are counted by `(Mᵏ)`, and each of
them roots a derivation from `S`. Here `L` is subcritical. -/
theorem tsum_weight_derivFringeAt (L : ProperLaw G) (hsub : IsSubcritical L)
    (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S : V) (k : ℕ) (R : V) :
    (∑' w : G.Derivation R, derivMass L w * derivFringeAt χ S w k)
      = (lawMeanMatrix L ^ k) R S
        * ∑' w : G.Derivation S, derivMass L w * χ S w := by
  classical
  induction k generalizing R with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      by_cases hRS : R = S
      · subst hRS
        simp
      · simp [hRS]
  | succ k ih =>
      rw [tsum_weight_step_mulVec L hsub (fun _ w => derivFringeAt χ S w k)
        (fun _ w => derivFringeAt χ S w (k + 1))
        (fun _ p ch => derivFringeAt_node_succ χ S p ch k)]
      simp only [ih]
      rw [pow_succ' (lawMeanMatrix L) k, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun T _ => (mul_assoc _ _ _).symm

/-! ### The fringe total and its expectation -/

/-- Peeling the first term of an `ℝ≥0∞`-valued series over `ℕ`. -/
private lemma tsum_zero_add_succ (f : ℕ → ℝ≥0∞) :
    ∑' k, f k = f 0 + ∑' k, f (k + 1) :=
  tsum_eq_zero_add' ENNReal.summable

/-- **The fringe total.** The `χ`-total over ALL `S`-labelled nodes of a
complete derivation: each `S`-node contributes `χ` of the subtree it roots. -/
noncomputable def derivFringeTotal (χ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (S : V) {R : V} (w : G.Derivation R) : ℝ≥0∞ :=
  ∑' k, derivFringeAt χ S w k

/-- **Structural recursion, node case** — this is the statement that
`derivFringeTotal` really is "the sum of `χ(subtree)` over the `S`-labelled
nodes": the root contributes iff it is labelled `S`, and the rest of the sum is
the same total over each child's subtree. -/
lemma derivFringeTotal_node (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S : V)
    {R : V} (p : G.Production R) (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) :
    derivFringeTotal χ S (.node p ch)
      = (if R = S then χ R (.node p ch) else 0)
        + ∑ c : Σ U : V, Fin (G.mult R p U),
            derivFringeTotal χ S (ch c.1 c.2) := by
  rw [derivFringeTotal, tsum_zero_add_succ]
  congr 1
  simp only [derivFringeAt_node_succ]
  exact tsum_finsetSum _ _

/-- **Fringe decomposition.** The expected total of a subtree statistic `χ`
over the `S`-labelled nodes of a random complete derivation from `R` factors as the
expected number of `S`-nodes times the expected value of `χ` on a single derivation
from `S`:

`E_R[ Σ_{S-nodes u} χ(subtree u) ] = (Σ_k (Mᵏ)(R,S)) · E_S[χ]`.

An identity in `ℝ≥0∞`: no moment hypothesis, no integrability side condition, and no independence
between the (generally nested, hence strongly dependent) subtrees. Here `L` is subcritical. -/
theorem expect_derivFringeTotal (L : ProperLaw G) (hsub : IsSubcritical L)
    (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S R : V) :
    PMF.expect (derivPMF L hsub R) (fun w => derivFringeTotal χ S w)
      = (∑' k, (lawMeanMatrix L ^ k) R S) * PMF.expect (derivPMF L hsub S) (χ S) := by
  classical
  rw [PMF.expect_def, PMF.expect_def]
  have h1 : ∀ w : G.Derivation R,
      derivPMF L hsub R w * derivFringeTotal χ S w
        = ∑' k, derivMass L w * derivFringeAt χ S w k := by
    intro w
    rw [derivPMF_apply, derivFringeTotal, ← ENNReal.tsum_mul_left]
  rw [tsum_congr h1, ENNReal.tsum_comm,
    tsum_congr fun k => tsum_weight_derivFringeAt L hsub χ S k R,
    ENNReal.tsum_mul_right]
  exact congrArg _ (tsum_congr fun w => by rw [derivPMF_apply])

end PricedGrammars.DerivationLaw
