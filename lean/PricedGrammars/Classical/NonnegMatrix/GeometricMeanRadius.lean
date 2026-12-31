/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius

/-!
# The radius of a principal block under an entrywise geometric mean; Kingman's convexity

For nonnegative real square matrices `A`, `B`, `C` and weights `a, b > 0` with `a + b = 1`, if every
entry of `A` on a principal block `D × D` is at most `B_{ij}^a·C_{ij}^b`, then the real radii of the
three blocks on `D` obey `ρ_D(A) ≤ ρ_D(B)^a·ρ_D(C)^b`. Consequently, along a one-parameter family of
nonnegative matrices whose entries on the block are logarithmically convex in the parameter, the
logarithm of the block radius is convex wherever the radius is positive (Kingman's theorem).

## Main results

* `Matrix.componentRadius_le_rpow_mul_rpow` — the geometric-mean bound for the real radius of a
  principal block (nonnegative matrices, weights `a, b > 0`, `a + b = 1`).
* `Matrix.convexOn_log_componentRadius` — Kingman's theorem on a principal block: the logarithm of
  the block radius is convex on a convex set along a family of nonnegative matrices whose entries
  are logarithmically convex there, provided the radius is positive on that set.

## Modeling decisions

* **The block radius** is `Matrix.componentRadius A D`, the real spectral radius of the principal
  block `A.blockOn D` (entries off `D × D` set to `0`).
* **The route** is Gelfand's formula: the entrywise bound passes to every matrix power by Hölder's
  inequality, the radius bound for whole matrices is `Matrix.spectralRadius_le_rpow_mul_rpow`, and
  this module reads it on principal blocks.
* **Weights strictly inside `(0, 1)`.** The geometric mean is stated for `a, b > 0`; convexity only
  ever needs the interior weights (`convexOn_iff_forall_pos`), and the endpoints would force the
  convention `0^0 = 1` into the entrywise hypothesis.
* **Log-convexity in multiplicative form.** A family of entries is read as logarithmically convex
  through `F(a·x + b·y)_{ij} ≤ F(x)_{ij}^a·F(y)_{ij}^b`, which allows entries that vanish
  identically.

## Scope

* The results are for nonnegative real matrices over a finite nonempty index only.
* The bound is one-sided; equality cases are not addressed.
* Convexity of the logarithm of the block radius is claimed only on a set where the radius is
  positive; where it vanishes Lean's `Real.log 0 = 0` is a junk value and nothing is claimed.

## Tags

spectral radius, principal block, geometric mean, Hölder's inequality, Kingman's theorem,
log-convexity
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The geometric-mean bound for the radius of a principal block.** If `A ≤ B^a·C^b` entrywise on
`D × D` (all three nonnegative, `a, b > 0`, `a + b = 1`), then the real radii of the three blocks on
`D` obey `ρ_D(A) ≤ ρ_D(B)^a·ρ_D(C)^b`. -/
theorem componentRadius_le_rpow_mul_rpow [Nonempty V] {A B C : Matrix V V ℝ} {D : Finset V}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hABC : ∀ i ∈ D, ∀ j ∈ D, A i j ≤ B i j ^ a * C i j ^ b) :
    componentRadius A D ≤ componentRadius B D ^ a * componentRadius C D ^ b := by
  have hnn : ∀ M : Matrix V V ℝ, 0 ≤ componentRadius M D := fun M => ENNReal.toReal_nonneg
  have hblk : ∀ i j, (A.blockOn (D : Set V)) i j
      ≤ (B.blockOn (D : Set V)) i j ^ a * (C.blockOn (D : Set V)) i j ^ b := by
    intro i j
    by_cases hij : i ∈ (D : Set V) ∧ j ∈ (D : Set V)
    · rw [Matrix.blockOn_of_mem hij.1 hij.2, Matrix.blockOn_of_mem hij.1 hij.2,
        Matrix.blockOn_of_mem hij.1 hij.2]
      exact hABC i hij.1 j hij.2
    · rw [not_and_or] at hij
      rcases hij with hi | hj
      · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi,
          Matrix.blockOn_of_notMem_left hi, Real.zero_rpow ha.ne', zero_mul]
      · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj,
          Matrix.blockOn_of_notMem_right hj, Real.zero_rpow ha.ne', zero_mul]
  have h := Matrix.spectralRadius_le_rpow_mul_rpow (Matrix.blockOn_nonneg hA _)
    (Matrix.blockOn_nonneg hB _) (Matrix.blockOn_nonneg hC _) ha hb hab hblk
  rw [← Matrix.ofReal_componentRadius, ← Matrix.ofReal_componentRadius,
    ← Matrix.ofReal_componentRadius,
    ENNReal.ofReal_rpow_of_nonneg (hnn B) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (hnn C) hb.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn B) _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (hnn B) _)
    (Real.rpow_nonneg (hnn C) _))).1 h

/-- **Kingman's theorem on a principal block.** Along a family `x ↦ F x` of nonnegative matrices
whose entries on `D × D` are logarithmically convex in `x` on a convex set `s`
(`F(a·x + b·y)_{ij} ≤ F(x)_{ij}^a·F(y)_{ij}^b`), the logarithm of the radius of the block on `D` is
convex on `s`, provided that radius is positive on `s`. -/
theorem convexOn_log_componentRadius [Nonempty V] {F : ℝ → Matrix V V ℝ} {D : Finset V}
    {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ x ∈ s, ∀ i j, 0 ≤ F x i j)
    (hmix : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∀ i ∈ D, ∀ j ∈ D, F (a * x + b * y) i j ≤ F x i j ^ a * F y i j ^ b)
    (hpos : ∀ x ∈ s, 0 < componentRadius (F x) D) :
    ConvexOn ℝ s (fun x => Real.log (componentRadius (F x) D)) := by
  refine convexOn_iff_forall_pos.2 ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hxy ⊢
  have hle := componentRadius_le_rpow_mul_rpow (hF _ hxy) (hF x hx) (hF y hy) ha hb hab
    (hmix x hx y hy a b ha hb hab)
  have hlog := Real.log_le_log (hpos _ hxy) hle
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x hx) a).ne'
    (Real.rpow_pos_of_pos (hpos y hy) b).ne', Real.log_rpow (hpos x hx),
    Real.log_rpow (hpos y hy)] at hlog
  exact hlog

end Matrix
