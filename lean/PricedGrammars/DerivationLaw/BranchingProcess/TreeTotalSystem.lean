/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.ScoreTransform

/-!
# The tree system: tree totals, closure, least solution, supersolutions

A *coefficient table* `w` gives every production `p` of a rule `R` a value `w(p) ∈ [0, ∞]`. The
*tree total* of a rule is the sum, over the derivations from it, of the product of the
coefficients of the productions applied at the derivation's nodes:

```text
Z_w(R) = Σ_{τ ∈ Der(R)} Π_{u ∈ τ} w(p_u)   ∈ [0, ∞].
```

The *tree operator* is `T_w(Y)(R) = Σ_{p ∈ out(R)} w(p) · Π_S Y(S)^{c_p(S)}` on `[0, ∞]^V`. This
module proves, at every skeleton and every coefficient table, with no other hypothesis, that the
tree total solves the tree system `Y = T_w(Y)` (in the standard terms, the monotone polynomial
system of the weighted grammar with weights `w`, whose partition function is `Z_w`), that it is the
supremum of the iteration of `T_w` from zero, and that it lies below every supersolution `T_w(Y) ≤
Y` — hence below every solution. No law enters these statements: the coefficient table is the
only datum. One reading takes the table of production masses of a proper offspring law: on a
skeleton the iterates from zero are then the masses of the height-truncated
derivations.

## Main definitions

* `TreeSystem.treeTotal`: the tree total `Z_w(R)`.
* `TreeSystem.treeStep`: the tree operator `T_w`.
* `TreeSystem.treeTotalAt`: the tree total over the derivations of height at most `n`.

## Main results

* `TreeSystem.treeStep_treeTotal` — **closure**: `T_w(Z_w) = Z_w` at every rule, in `[0, ∞]`.
* `TreeSystem.treeTotal_le_of_treeStep_le` — **supersolution bound**: every `Y ∈ [0, ∞]^V` with
  `T_w(Y) ≤ Y` has `Z_w ≤ Y`.
* `TreeSystem.isLeast_treeTotal` — `Z_w` is the least solution of the tree system in `[0, ∞]^V`;
  with the supersolution bound it lies below every supersolution as well.
* `TreeSystem.monotone_iterate_treeStep` and `TreeSystem.treeTotal_eq_iSup_iterate` — **least
  solution by iteration**: the iteration `Y_0 = 0`, `Y_{n+1} = T_w(Y_n)` is nondecreasing and
  `Z_w(R)` is the supremum of its values at `R`.
* `TreeSystem.treeTotal_eq_iSup_treeTotalAt` — the tree total is the supremum of its height
  truncations; `TreeSystem.treeTotalAt_succ` is the closure one height at a time.
* `TreeSystem.treeTotal_mono`, `TreeSystem.treeStep_mono` — the tree total is monotone in the
  coefficient table, and the tree operator is monotone in its argument and in the table.
* `TreeSystem.iterate_treeStep_productionLaw_eq_truncMass` — on a skeleton, at
  the production masses `DerivationLaw.productionLaw L` of a proper offspring law `L`, the `n`-th
  iterate from zero is the mass `DerivationLaw.truncMass L n` of the derivations of height at
  most `n`.

## Modeling decisions

* The skeleton is a `Skeleton`: productions of `R` are `G.Production R`, the reference
  multiplicities `c_p(S)` are `G.mult R p S`. Derivations are the finite trees
  `G.Derivation R`, and the product of coefficients over a derivation is the accumulator
  `ScoreTransform.derivFactor` (a production applied at a node contributes its
  coefficient; the product over the node's children follows).
* Values live in `ℝ≥0∞`, whose arithmetic already reads `0 · ∞ = 0` and `y ^ 0 = 1`; the
  multiplicities enter as natural-number powers. No finiteness of `w` is assumed.
* **The tree operator.** At every rule the operator is exactly
  `Σ_p w(p) Π_S Y(S)^{c_p(S)}` (`TreeSystem.treeStep_apply`).
* The height truncation counts a node at height one more than its tallest child
  (`DerivationLaw.height`). The truncation at `n` and the iterate at `n` bracket each other
  (`TreeSystem.treeTotalAt_le_iterate_succ`), which is all the Kleene identity needs.

## Scope

* Only the extended-real tree system is treated. The real reading for a finite coefficient
  table (real arithmetic, finiteness from a real supersolution, the real iteration), the tree
  Jacobian and the divergence bridge are not in this module.
* No instance (counting series, size tilt normaliser, finishing probabilities, the tree
  total of a named law's weights, powered sums) is identified with `TreeSystem.treeTotal` here. The
  iterates are identified with the truncated masses only at the production masses of a proper law.
* Uniqueness of the solution is not claimed: `Z_w` is the least solution in `[0, ∞]^V`
  (`TreeSystem.isLeast_treeTotal`).

## Tags

tree system, least fixed point, supersolution, derivation, coefficient table
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw PricedGrammars.ScoreTransform

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The tree total and the tree operator -/

/-- **The tree total** of a coefficient table `w` at a rule `R`: the sum, over the derivations
from `R`, of the product of the coefficients of the productions applied at the derivation's
nodes, `Z_w(R) = Σ_τ Π_{u ∈ τ} w(p_u) ∈ [0, ∞]`. -/
noncomputable def treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, derivFactor w τ

open scoped Classical in
/-- **The tree operator** of a coefficient table `w` on `[0, ∞]^V`:
`T_w(Y)(R) = Σ_p w(p) · Π_S Y(S)^{c_p(S)}`. -/
noncomputable def treeStep (w : ∀ T : V, G.Production T → ℝ≥0∞) (Y : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑ p : G.Production R, w R p * ∏ S : V, Y S ^ G.mult R p S

/-- At a rule the tree operator is `Σ_p w(p) · Π_S Y(S)^{c_p(S)}`. -/
theorem treeStep_apply (w : ∀ T : V, G.Production T → ℝ≥0∞) (Y : V → ℝ≥0∞) {R : V}
    :
    treeStep w Y R = ∑ p : G.Production R, w R p * ∏ S : V, Y S ^ G.mult R p S := by
  classical
  simp only [treeStep]

/-- **Closure**: the tree total solves the tree system, `T_w(Z_w) = Z_w`, in `[0, ∞]`, at every
skeleton and every coefficient table. -/
theorem treeStep_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) :
    treeStep w (treeTotal w) = treeTotal w := by
  funext R
  rw [treeStep_apply w _]
  exact (tsum_derivation _ (fun _ τ => derivFactor w τ) (w R)
    fun p ch => derivFactor_node w p ch).symm

/-- The tree operator is monotone in its argument and in the coefficient table. -/
theorem treeStep_mono {w w' : ∀ T : V, G.Production T → ℝ≥0∞} (hw : w ≤ w') {Y Y' : V → ℝ≥0∞}
    (hY : Y ≤ Y') : treeStep w Y ≤ treeStep w' Y' := by
  intro R
  rw [treeStep_apply w _, treeStep_apply w' _]
  exact Finset.sum_le_sum fun p _ => mul_le_mul' (hw R p)
    (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hY S) _)

/-- The tree total is monotone in the coefficient table. -/
theorem treeTotal_mono {w w' : ∀ T : V, G.Production T → ℝ≥0∞} (hw : w ≤ w') :
    treeTotal w ≤ treeTotal w' :=
  fun _ => ENNReal.tsum_le_tsum fun τ => derivFactor_mono (fun T p => hw T p) τ

/-! ### The height truncation -/

/-- **The tree total truncated by height**: the same sum over the derivations from `R` of
height at most `n` only. -/
noncomputable def treeTotalAt (w : ∀ T : V, G.Production T → ℝ≥0∞) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, if height τ ≤ n then derivFactor w τ else 0

/-- No derivation from a rule has height zero. -/
theorem treeTotalAt_zero (w : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    : treeTotalAt w 0 R = 0 := by
  have hz : ∀ τ : G.Derivation R,
      (if height τ ≤ 0 then derivFactor w τ else 0) = (0 : ℝ≥0∞) := by
    intro τ
    cases τ with
    | node p ch => exact if_neg (height_node_ne_zero p ch)
  rw [treeTotalAt, tsum_congr hz, tsum_zero]

/-- **The closure one height at a time**: at a rule, the truncation at `n + 1` is the tree operator
applied to the truncation at `n`. -/
theorem treeTotalAt_succ (w : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (n : ℕ) :
    treeTotalAt w (n + 1) R = treeStep w (treeTotalAt w n) R := by
  rw [treeStep_apply w _]
  refine tsum_derivation _
    (fun _ τ => if height τ ≤ n then derivFactor w τ else 0) (w R) ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), height (ch c.1 c.2) ≤ n
  · rw [if_pos ((height_node_le_succ p ch n).mpr H), derivFactor_node]
    exact congrArg (w R p * ·) (Finset.prod_congr rfl fun c _ => (if_pos (H c)).symm)
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((height_node_le_succ p ch n).mp hle c),
      Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]

/-- **The tree total is the supremum of its height truncations.** -/
theorem treeTotal_eq_iSup_treeTotalAt (w : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    treeTotal w R = ⨆ n : ℕ, treeTotalAt w n R := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rw [treeTotal, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hs : ∑ τ ∈ s, derivFactor w τ
        = ∑ τ ∈ s, (if height τ ≤ s.sup height then derivFactor w τ else 0) :=
      Finset.sum_congr rfl fun τ hτ => (if_pos (Finset.le_sup hτ)).symm
    rw [hs]
    exact le_trans (ENNReal.sum_le_tsum s)
      (le_iSup (fun m : ℕ => treeTotalAt w m R) (s.sup height))
  · refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs
    · exact le_rfl
    · exact bot_le

/-- A supersolution of the tree system dominates every height truncation. -/
theorem treeTotalAt_le_of_treeStep_le (w : ∀ T : V, G.Production T → ℝ≥0∞) {Y : V → ℝ≥0∞}
    (hY : treeStep w Y ≤ Y) (n : ℕ) : treeTotalAt w n ≤ Y := by
  induction n with
  | zero =>
      intro R
      rw [treeTotalAt_zero w]; exact bot_le
  | succ n ih =>
      intro R
      rw [treeTotalAt_succ w]
      exact le_trans (treeStep_mono le_rfl ih R) (hY R)

/-- The truncation at height `n` lies below the `(n + 1)`-st iterate of the tree operator
from zero. -/
theorem treeTotalAt_le_iterate_succ (w : ∀ T : V, G.Production T → ℝ≥0∞) (n : ℕ) :
    treeTotalAt w n ≤ (treeStep w)^[n + 1] 0 := by
  induction n with
  | zero =>
      intro R
      rw [treeTotalAt_zero w]; exact bot_le
  | succ n ih =>
      intro R
      rw [treeTotalAt_succ w, Function.iterate_succ_apply' _ (n + 1)]
      exact treeStep_mono le_rfl ih R

/-! ### Supersolutions, least solution, iteration -/

/-- **Supersolution bound**: every `Y ∈ [0, ∞]^V` with `T_w(Y) ≤ Y` lies above the tree total,
at every skeleton and every coefficient table. -/
theorem treeTotal_le_of_treeStep_le (w : ∀ T : V, G.Production T → ℝ≥0∞) {Y : V → ℝ≥0∞}
    (hY : treeStep w Y ≤ Y) : treeTotal w ≤ Y := fun R => by
  rw [treeTotal_eq_iSup_treeTotalAt]
  exact iSup_le fun n => treeTotalAt_le_of_treeStep_le w hY n R

/-- **Least solution**: the tree total solves the tree system and lies below every solution
in `[0, ∞]^V`. -/
theorem isLeast_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) :
    IsLeast {Y : V → ℝ≥0∞ | treeStep w Y = Y} (treeTotal w) :=
  ⟨treeStep_treeTotal w, fun _ hY => treeTotal_le_of_treeStep_le w (le_of_eq hY)⟩

/-- Every iterate of the tree operator from zero lies below the tree total. -/
theorem iterate_treeStep_le_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (n : ℕ) :
    (treeStep w)^[n] 0 ≤ treeTotal w := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
      rw [Function.iterate_succ_apply', ← treeStep_treeTotal w]
      exact treeStep_mono le_rfl ih

/-- **The iteration from zero is nondecreasing**: `Y_n ≤ Y_{n+1}` for
`Y_0 = 0`, `Y_{n+1} = T_w(Y_n)`. -/
theorem monotone_iterate_treeStep (w : ∀ T : V, G.Production T → ℝ≥0∞) :
    Monotone fun n : ℕ => (treeStep w)^[n] 0 := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact bot_le
  | succ n ih =>
      rw [Function.iterate_succ_apply' _ n, Function.iterate_succ_apply' _ (n + 1)]
      exact treeStep_mono le_rfl ih

/-- **Least solution by iteration**: the tree total at every rule is the supremum of the
iteration of the tree operator from zero. -/
theorem treeTotal_eq_iSup_iterate (w : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    treeTotal w R = ⨆ n : ℕ, (treeStep w)^[n] 0 R := by
  refine le_antisymm ?_ (iSup_le fun n => iterate_treeStep_le_treeTotal w n R)
  rw [treeTotal_eq_iSup_treeTotalAt]
  exact iSup_le fun n => le_trans (treeTotalAt_le_iterate_succ w n R)
    (le_iSup (fun m : ℕ => (treeStep w)^[m] 0 R) (n + 1))

open MeasureTheory Matrix in
open scoped NNReal in
/-- **The tree operator's iterate is the truncated extinction mass**: on a skeleton, iterating the
tree operator `n` times from `0` at the production masses of an offspring law gives the mass of the
derivations of height at most `n`. -/
theorem iterate_treeStep_productionLaw_eq_truncMass {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (n : ℕ) :
    (PricedGrammars.TreeSystem.treeStep (fun R p => L.productionLaw R p))^[n]
      (0 : V → ENNReal) = PricedGrammars.DerivationLaw.truncMass L n := by
  induction n with
  | zero =>
      funext R
      rw [Function.iterate_zero_apply, DerivationLaw.truncMass_zero]
      rfl
  | succ n ih =>
      funext R
      rw [Function.iterate_succ_apply', ih, treeStep_apply _ _,
        DerivationLaw.truncMass_succ L]

end TreeSystem

end PricedGrammars
