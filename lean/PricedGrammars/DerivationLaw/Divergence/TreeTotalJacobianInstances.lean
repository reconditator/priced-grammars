/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusJacobian
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
import PricedGrammars.Classical.Calculus.RpowSums

/-!
# The tree Jacobian of the powered tables

The tree Jacobian `J^w_y` (`TreeSystem.treeJacobian`) of a coefficient table `w` is identified with
the matrices the powered and two-law systems carry. The evaluation probabilities of a tree
automaton, identified with a tree total on the constrained grammar, are in
`PricedGrammars.StructureChange.ConstrainedConditionalLaw`.

* At the powered table `w(p) = Q(p|R)^β` of rows `Q ≥ 0`, the tree Jacobian at the unit point is the
  powered transfer matrix `M_β`, and at every point `y > 0` it is the census Jacobian of the rows
  `Q^β` at parameter `1`. At the two-law table, at the unit point, it is the two-law mean matrix.
* At a proper law, a rule from which a derivation finishes with probability one has powered sum
  `Y_β ≥ 1` at every order `β ≤ 1`.

## Main results

* `TreeSystem.treeJacobian_one_rpow` — for rows `Q ≥ 0` and every real `β`, the tree Jacobian of
  `w(p) = Q(p|R)^β` at `𝟙` is `G.poweredMatrix Q β`.
* `TreeSystem.treeJacobian_one_twoLaw_of_isPositiveLaw` — for strictly positive rows `P` and rows
  `Q ≥ 0`, the tree Jacobian of the two-law table at `𝟙` is
  `Σ_p P(p|R)^α Q(p|R)^{1−α} c_p(S)`.
* `TreeSystem.censusJacobian_toReal_eq_treeJacobian` — for a table `w` and a point `y > 0`, the
  census
  Jacobian at parameter `1` of the real reading of `w` is `J^w_y`;
  `TreeSystem.censusJacobian_rpow_eq_treeJacobian` reads it at the powered table of rows `Q ≥ 0`.
* `Skeleton.one_le_poweredSum_of_finishProb_eq_one` — at a proper law `Q`, at a rule `R`
  with `LawVisitation.finishProb Q R = 1`, `1 ≤ Y_β(R)` for every `β ≤ 1`.

For every table the Jacobian at `𝟙` is the mean matrix of the table read in `ℝ` (at the two-law
table, rows `P` arbitrary and `Q ≥ 0`, the mask-convention matrix of the two-law factor
`Skeleton.twoLawFactor`, defined in `TwoLawDivergence`), and it lies below the Jacobian at
every point `y ≥ 𝟙`: `TreeSystem.treeJacobian_one` and `TreeSystem.treeJacobian_mono`, proved in
`TreeTotalJacobian`.

## Modeling decisions

* Tables are `ℝ≥0∞`-valued and read through `ENNReal.ofReal`; the powered table is
  `ofReal (Q(p|R)) ^ β`. The tree Jacobian reads a table through `toReal`, and
  `ENNReal.toReal_ofReal_rpow` shows this reading is `Real.rpow` at `Q ≥ 0` for every real `β`
  (including the conventions at `Q(p|R) = 0`), so `M_β` is matched with no positivity hypothesis.
* The census Jacobian divides by `y(S)` and the tree Jacobian does not; the two agree at points
  positive at every rule, which is the hypothesis of the identification.
* The two-law table is the mask's convention: a production with `P(p|R) ≤ 0` carries `0`, as in
  `twoLawFactor`. The mask-convention identity at `𝟙` is `TreeSystem.treeJacobian_one` itself, since
  the table is `twoLawFactor` by its definition.
* "Finishes with probability one" is `LawVisitation.finishProb Q R = 1`, the total probability of
  the complete derivations from `R`.

## Scope

* The tree Jacobian identities hold at every skeleton, rows `Q ≥ 0`, every real order; the
  census identification needs `y > 0` at every rule, and the strictly positive two-law form needs
  `P` strictly positive (otherwise the mask form applies).
* The bound `1 ≤ Y_β(R)` is proved for `β ≤ 1` only, and only at rules where the finishing
  probability is one; nothing is claimed for `β > 1`.

## Tags

tree Jacobian, powered transfer matrix, census Jacobian, two-law mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The tree Jacobian of the powered table at the unit point is the powered transfer matrix**:
for rows `Q ≥ 0` and every real order `β`, `J^w_𝟙 = M_β` at `w(p) = Q(p|R)^β`. -/
theorem treeJacobian_one_rpow (Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) (β : ℝ) :
    treeJacobian (fun T p => ENNReal.ofReal (Q T p) ^ β) (fun _ => 1) = G.poweredMatrix Q β := by
  rw [treeJacobian_one]
  ext R S
  simp only [Skeleton.meanMatrix_apply, Skeleton.poweredMatrix_apply,
    ENNReal.toReal_ofReal_rpow (hQ _ _)]

/-- **At strictly positive rows `P` and rows `Q ≥ 0`** the tree Jacobian of the two-law table at
the unit point is `M^{(α)}(R, S) = Σ_p P(p|R)^α Q(p|R)^{1−α} c_p(S)`. -/
theorem treeJacobian_one_twoLaw_of_isPositiveLaw {P Q : G.ProdFun} (hP : G.IsPositiveLaw P)
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) (α : ℝ) :
    treeJacobian (fun T p => if 0 < P T p then
        ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) (fun _ => 1) =
      G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α)) := by
  rw [treeJacobian_one]
  congr 1
  funext R p
  rw [if_pos (hP R p), ENNReal.toReal_mul, ENNReal.toReal_ofReal_rpow (hP R p).le,
    ENNReal.toReal_ofReal_rpow (hQ R p)]

/-- **The census Jacobian is the tree Jacobian** at a point positive at every rule: for a table `w`,
the census Jacobian at parameter `1` of the real reading of `w`,
`Σ_p w(p)·Π_T y(T)^{c_p(T)}·c_p(S) / y(S)`, is `J^w_y`. -/
theorem censusJacobian_toReal_eq_treeJacobian (w : ∀ T : V, G.Production T → ℝ≥0∞) {y : V → ℝ}
    (hy : ∀ S, 0 < y S) :
    Skeleton.censusJacobian G (fun R p => (w R p).toReal) 1 y = treeJacobian w y := by
  ext R S
  rw [treeJacobian_apply]
  change ∑ p : G.Production R, (w R p).toReal * 1 * (∏ T, y T ^ G.mult R p T) *
    (G.mult R p S : ℝ) / y S = _
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun T => y T ^ G.mult R p T) (Finset.mem_univ S)]
  have hyS := (hy S).ne'
  rcases Nat.eq_zero_or_pos (G.mult R p S) with h0 | hpos
  · simp [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hm]
    simp only [Nat.add_sub_cancel, zero_add, pow_succ]
    field_simp

/-- **The census Jacobian of the powered rows is the tree Jacobian of the powered table**: for
rows `Q ≥ 0`, every real order `β` and every point `y > 0`. -/
theorem censusJacobian_rpow_eq_treeJacobian (Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T
    p)
    (β : ℝ) {y : V → ℝ} (hy : ∀ S, 0 < y S) :
    Skeleton.censusJacobian G (fun R p => Q R p ^ β) 1 y =
      treeJacobian (fun T p => ENNReal.ofReal (Q T p) ^ β) y := by
  rw [← censusJacobian_toReal_eq_treeJacobian _ hy]
  simp only [ENNReal.toReal_ofReal_rpow (hQ _ _)]

end TreeSystem

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A derivation finishing with probability one has powered sum at least one below order one**:
at a proper law `Q`, at a rule `R` with `finishProb Q R = 1`, `1 ≤ Y_β(R)` for every `β ≤ 1`. -/
theorem one_le_poweredSum_of_finishProb_eq_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : LawVisitation.finishProb Q R = 1) {β : ℝ} (hβ : β ≤ 1) : 1 ≤ G.poweredSum Q β R := by
  rw [← hR, LawVisitation.finishProb, poweredSum_eq]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  have h1 : ENNReal.ofReal (τ.prob Q) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (EntropyLedger.prob_le_one hQ τ)
  calc ENNReal.ofReal (τ.prob Q) = ENNReal.ofReal (τ.prob Q) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ ENNReal.ofReal (τ.prob Q) ^ β := ENNReal.rpow_le_rpow_of_exponent_ge h1 hβ

end Skeleton

end PricedGrammars
