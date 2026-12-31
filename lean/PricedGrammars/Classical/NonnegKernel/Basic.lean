/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Nonnegative kernels on an arbitrary index set

A *nonnegative kernel* on a type `ι` is a function `K : ι → ι → [0, ∞]`, a square matrix with
entries in `[0, ∞]` whose rows may be infinite. This module gives kernels their algebra: the
action `(K • y) i = ∑' j, K i j * y j` on functions `y : ι → [0, ∞]`, the composition
`(K * L) i k = ∑' j, K i j * L j k`, the identity kernel, and hence powers `K ^ n`. Every sum is
an unconditional sum in `[0, ∞]`, so no summability or countability hypothesis is needed, and
finiteness only for passing a decreasing limit through the action.

## Main definitions

* `NonnegKernel ι` — the nonnegative kernels on `ι`.
* The `Semiring (NonnegKernel ι)` instance — entrywise addition, composition by `tsum`, the
  identity kernel; `K ^ n` is the `n`-step kernel.
* The `Module (NonnegKernel ι) (ι → ℝ≥0∞)` instance — the action of a kernel on functions.
* The `Module ℝ≥0∞ (NonnegKernel ι)` instance — entrywise scaling, compatible with composition
  and with the action.

## Main results

* `NonnegKernel.mul_apply`, `NonnegKernel.one_apply`, `NonnegKernel.smul_apply` — the
  composition, the identity and the action entry by entry; associativity of the composition and
  `(K * L) • y = K • (L • y)` are the `Semiring` and `Module` laws (Tonelli for sums in `[0, ∞]`).
* `NonnegKernel.smul_mono_right`, `NonnegKernel.smul_mono_left` — the action is monotone in the
  function and in the kernel; additivity and homogeneity are the `Module` laws and `smul_comm`.
* `NonnegKernel.smul_iSup` — the action commutes with the supremum of a monotone family of
  functions indexed by a directed order (monotone convergence), with no hypothesis.
* `NonnegKernel.smul_iInf_apply` — the action at `i` commutes with the infimum of an antitone
  sequence of functions when its value at `i` on the first term is finite.
* `NonnegKernel.smul_tsum` — the action commutes with sums of families of functions (Tonelli).
* `NonnegKernel.pow_succ_smul` — the two ways of peeling one step off `K ^ (n + 1) • y`.
* `NonnegKernel.apply_self_pow_le_pow_apply` — `K(i,i)^n ≤ K^n(i,i)`: staying at `i` for `n` steps
  is one of the paths of length `n` from `i` to `i`.

## Modeling decisions

* A kernel is a type synonym of `ι → ι → ℝ≥0∞`, the pattern of Mathlib's `Matrix`: entries are
  read by application, `K i j`, and the synonym carries its own `Semiring` so that `K ^ n` is the
  `n`-step kernel rather than the entrywise power the function type would give. The name does
  not collide with `ProbabilityTheory.Kernel`, which is a measure-valued kernel.
* The action is written `K • y` through a `Module` instance on functions, so that
  `(K * L) • y = K • (L • y)` is `mul_smul` and `K ^ (m + n) • y` unfolds by `pow_add`.
* Entries and values live in `[0, ∞]`: `∞` entries are allowed, sums never fail to exist, and
  `0 * ∞ = 0` (an absent transition contributes nothing however large the target value).
* The identity kernel is the Kronecker delta, defined with a classical decision of equality, so
  no `DecidableEq ι` is carried by the algebra; `NonnegKernel.one_apply` reads it under any
  decision procedure.

## Scope

* No finiteness of entries, rows or values is assumed; the one statement that needs one,
  `NonnegKernel.smul_iInf_apply`, carries it (a finite first term, as for the decreasing form
  `ENNReal.tsum_iInf_of_antitone` of monotone convergence it rests on).
* Countability of `ι` is not used: unconditional sums in `[0, ∞]` exist over any type (only
  countably many terms of a finite sum are nonzero).
* No real-valued reading of a kernel is given here.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6.

## Tags

nonnegative kernel, countable matrix, kernel composition, monotone convergence

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- Tonelli's exchange in the form composition of kernels needs:
`∑' k, (∑' j, a j * b j k) * c k = ∑' j, a j * ∑' k, b j k * c k` in `[0, ∞]`. -/
theorem tsum_tsum_mul_assoc {α β : Type*} (a : α → ℝ≥0∞) (b : α → β → ℝ≥0∞) (c : β → ℝ≥0∞) :
    ∑' k, (∑' j, a j * b j k) * c k = ∑' j, a j * ∑' k, b j k * c k := by
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

end ENNReal

/-! ## Kernels and their algebra -/

/-- A **nonnegative kernel** on `ι`: a square array of entries in `[0, ∞]` indexed by `ι`, read
as `K i j`, the mass that `K` sends from `i` to `j`. Rows may be infinite and entries may be
`∞`. -/
def NonnegKernel (ι : Type*) : Type _ := ι → ι → ℝ≥0∞

namespace NonnegKernel

variable {ι : Type*}

/-- Kernels add entrywise. -/
instance : AddCommMonoid (NonnegKernel ι) :=
  inferInstanceAs (AddCommMonoid (ι → ι → ℝ≥0∞))

/-- Kernels are compared entrywise. -/
instance : PartialOrder (NonnegKernel ι) :=
  inferInstanceAs (PartialOrder (ι → ι → ℝ≥0∞))

/-- Kernels are scaled entrywise by numbers of `[0, ∞]`. -/
instance : Module ℝ≥0∞ (NonnegKernel ι) :=
  inferInstanceAs (Module ℝ≥0∞ (ι → ι → ℝ≥0∞))

@[ext]
theorem ext {K L : NonnegKernel ι} (h : ∀ i j, K i j = L i j) : K = L :=
  funext fun i => funext (h i)

@[simp]
theorem zero_apply (i j : ι) : (0 : NonnegKernel ι) i j = 0 := rfl

@[simp]
theorem add_apply (K L : NonnegKernel ι) (i j : ι) : (K + L) i j = K i j + L i j := rfl

@[simp]
theorem smul_kernel_apply (c : ℝ≥0∞) (K : NonnegKernel ι) (i j : ι) :
    (c • K) i j = c * K i j := rfl

theorem le_def {K L : NonnegKernel ι} : K ≤ L ↔ ∀ i j, K i j ≤ L i j := Iff.rfl

/-- The **composition** of kernels: `(K * L) i k = ∑' j, K i j * L j k`, the mass sent from `i`
to `k` by a step of `K` followed by a step of `L`. -/
instance : Mul (NonnegKernel ι) := ⟨fun K L i k => ∑' j, K i j * L j k⟩

/-- The **identity kernel**, the Kronecker delta. -/
instance : One (NonnegKernel ι) := ⟨fun i j => @ite _ (i = j) (Classical.dec _) 1 0⟩

/-- **The composition entry by entry**: `(K * L) i k` is the sum over `j` of `K i j * L j k`. -/
theorem mul_apply (K L : NonnegKernel ι) (i k : ι) : (K * L) i k = ∑' j, K i j * L j k := rfl

/-- **The identity kernel entry by entry**: its entry at `(i, j)` is one when `i = j` and zero
otherwise. -/
theorem one_apply [DecidableEq ι] (i j : ι) :
    (1 : NonnegKernel ι) i j = if i = j then 1 else 0 := by
  change @ite _ (i = j) (Classical.dec _) 1 0 = _
  congr

@[simp]
theorem one_apply_self (i : ι) : (1 : NonnegKernel ι) i i = 1 := by
  classical simp [one_apply]

theorem one_apply_of_ne {i j : ι} (h : i ≠ j) : (1 : NonnegKernel ι) i j = 0 := by
  classical simp [one_apply, h]

/-- The **action** of a kernel on functions: `(K • y) i = ∑' j, K i j * y j`. -/
instance : SMul (NonnegKernel ι) (ι → ℝ≥0∞) := ⟨fun K y i => ∑' j, K i j * y j⟩

/-- **The action entry by entry**: `(K • y) i` is the sum over `j` of `K i j * y j`. -/
theorem smul_apply (K : NonnegKernel ι) (y : ι → ℝ≥0∞) (i : ι) :
    (K • y) i = ∑' j, K i j * y j := rfl

/-- The identity kernel reproduces a function under the row sum. -/
theorem tsum_one_mul (i : ι) (y : ι → ℝ≥0∞) :
    ∑' j, (1 : NonnegKernel ι) i j * y j = y i := by
  classical
  simp_rw [one_apply, ite_mul, one_mul, zero_mul, eq_comm (a := i)]
  exact tsum_ite_eq i y

/-- The identity kernel reproduces a function under the column sum. -/
theorem tsum_mul_one (k : ι) (y : ι → ℝ≥0∞) :
    ∑' j, y j * (1 : NonnegKernel ι) j k = y k := by
  classical
  simp_rw [one_apply, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq k y

/-- Kernels form a semiring under entrywise addition and composition. -/
instance : Semiring (NonnegKernel ι) where
  __ := (inferInstance : AddCommMonoid (NonnegKernel ι))
  mul := (· * ·)
  one := 1
  left_distrib K L M := by
    ext i k
    simp only [mul_apply, add_apply, mul_add, ENNReal.tsum_add]
  right_distrib K L M := by
    ext i k
    simp only [mul_apply, add_apply, add_mul, ENNReal.tsum_add]
  zero_mul K := by ext i k; simp [mul_apply]
  mul_zero K := by ext i k; simp [mul_apply]
  mul_assoc K L M := by
    ext i l
    exact ENNReal.tsum_tsum_mul_assoc (K i) L (fun k => M k l)
  one_mul K := by
    classical
    ext i k
    exact tsum_one_mul i (fun j => K j k)
  mul_one K := by
    classical
    ext i k
    exact tsum_mul_one k (K i)

/-- Kernels act on functions `ι → [0, ∞]`, composition acting as successive application. -/
instance : Module (NonnegKernel ι) (ι → ℝ≥0∞) where
  one_smul y := by
    classical
    funext i
    exact tsum_one_mul i y
  mul_smul K L y := by
    funext i
    exact ENNReal.tsum_tsum_mul_assoc (K i) L y
  smul_zero K := by funext i; simp [smul_apply]
  smul_add K y z := by
    funext i
    simp only [smul_apply, Pi.add_apply, mul_add, ENNReal.tsum_add]
  add_smul K L y := by
    funext i
    simp only [smul_apply, Pi.add_apply, add_apply, add_mul, ENNReal.tsum_add]
  zero_smul y := by funext i; simp [smul_apply]

/-- Scaling commutes with the action. -/
instance : SMulCommClass ℝ≥0∞ (NonnegKernel ι) (ι → ℝ≥0∞) where
  smul_comm c K y := by
    funext i
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by ring

/-- The action commutes with scaling (the symmetric form). -/
instance : SMulCommClass (NonnegKernel ι) ℝ≥0∞ (ι → ℝ≥0∞) := SMulCommClass.symm _ _ _

/-- A scaled kernel acts as the scaled action. -/
instance : IsScalarTower ℝ≥0∞ (NonnegKernel ι) (ι → ℝ≥0∞) where
  smul_assoc c K y := by
    funext i
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, smul_kernel_apply,
      ← ENNReal.tsum_mul_left, mul_assoc]

/-- Scaling commutes with composition on the right. -/
instance : SMulCommClass ℝ≥0∞ (NonnegKernel ι) (NonnegKernel ι) where
  smul_comm c K L := by
    ext i k
    simp only [smul_eq_mul, mul_apply, smul_kernel_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by ring

/-- Scaling commutes with composition on the left. -/
instance : IsScalarTower ℝ≥0∞ (NonnegKernel ι) (NonnegKernel ι) where
  smul_assoc c K L := by
    ext i k
    simp only [smul_eq_mul, mul_apply, smul_kernel_apply, ← ENNReal.tsum_mul_left, mul_assoc]

/-! ## Order and limits -/

/-- The action is monotone in the function. -/
theorem smul_mono_right (K : NonnegKernel ι) {y z : ι → ℝ≥0∞} (h : y ≤ z) : K • y ≤ K • z :=
  fun i => ENNReal.tsum_le_tsum fun j => by gcongr; exact h j

/-- The action is monotone in the kernel. -/
theorem smul_mono_left {K L : NonnegKernel ι} (h : K ≤ L) (y : ι → ℝ≥0∞) : K • y ≤ L • y :=
  fun i => ENNReal.tsum_le_tsum fun j => by gcongr; exact h i j

/-- **Monotone convergence for the action**: a kernel's action commutes with the supremum of a
directed family of functions. -/
theorem smul_iSup {κ : Type*} [Preorder κ] [IsDirectedOrder κ]
    (K : NonnegKernel ι) {y : κ → ι → ℝ≥0∞} (hy : Monotone y) :
    K • (⨆ n, y n) = ⨆ n, K • y n := by
  funext i
  simp only [smul_apply, iSup_apply, ENNReal.mul_iSup]
  exact ENNReal.tsum_iSup_of_monotone fun j m n hmn => by gcongr; exact hy hmn j

/-- **Monotone convergence from above for the action**: at an index `i` where the action on the
first term is finite, the action commutes with the infimum of an antitone sequence. -/
theorem smul_iInf_apply (K : NonnegKernel ι) {y : ℕ → ι → ℝ≥0∞} (hy : Antitone y) (i : ι)
    (h0 : (K • y 0) i ≠ ⊤) : (K • ⨅ n, y n) i = ⨅ n, (K • y n) i := by
  have hterm : ∀ j, K i j * ⨅ n, y n j = ⨅ n, K i j * y n j := by
    intro j
    refine ENNReal.mul_iInf fun hK _ => ⟨0, ?_⟩
    have h : K i j * y 0 j ≠ ⊤ :=
      ne_top_of_le_ne_top h0 (ENNReal.le_tsum (f := fun j => K i j * y 0 j) j)
    rw [hK] at h
    by_contra hne
    exact h (ENNReal.top_mul hne)
  simp only [smul_apply, iInf_apply, hterm]
  exact ENNReal.tsum_iInf_of_antitone (f := fun j n => K i j * y n j)
    (fun j m n hmn => by dsimp only; gcongr; exact hy hmn j) h0

/-- The action commutes with sums of families of functions (Tonelli), with no hypothesis. -/
theorem smul_tsum {κ : Type*} (K : NonnegKernel ι) (y : κ → ι → ℝ≥0∞) :
    K • (fun i => ∑' n, y n i) = fun i => ∑' n, (K • y n) i := by
  funext i
  simp only [smul_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

/-- Peeling a step of `K ^ (n + 1)` on either side. -/
theorem pow_succ_smul (K : NonnegKernel ι) (n : ℕ) (y : ι → ℝ≥0∞) :
    K ^ (n + 1) • y = K ^ n • (K • y) ∧ K ^ (n + 1) • y = K • (K ^ n • y) :=
  ⟨by rw [pow_succ, mul_smul], by rw [pow_succ', mul_smul]⟩

/-- **A diagonal entry bounds the diagonal of the powers**: `K(i,i)^n ≤ K^n(i,i)`. -/
theorem apply_self_pow_le_pow_apply (K : NonnegKernel ι) (i : ι) (n : ℕ) :
    K i i ^ n ≤ (K ^ n) i i := by
  induction n with
  | zero => simp [NonnegKernel.one_apply_self]
  | succ n ih =>
    rw [pow_succ, pow_succ, NonnegKernel.mul_apply]
    exact le_trans (mul_le_mul_left ih _)
      (ENNReal.le_tsum (f := fun j => (K ^ n) i j * K j i) i)

end NonnegKernel
