/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Riesz

/-!
# Lumping a nonnegative kernel along a map of index sets

Let `K` be a nonnegative kernel on a countable or arbitrary index set `ι` (`NonnegKernel`), and
`π : ι → κ` a map to a set of classes. A kernel `K'` on `κ` is *the lumping of `K` along `π`* when
the mass `K` sends from `i` into the class `b` depends only on the class of `i` and equals
`K' (π i) b`: `Σ_{j : π j = b} K i j = K' (π i) b` (exact, or strong, lumpability of Kemeny and
Snell, for a kernel with entries in `[0, ∞]`). Equivalently, `K` sends every function constant on
the classes to a function constant on the classes, through `K'`: `K • (f ∘ π) = (K' • f) ∘ π`.

Lumping passes to products and powers, so the row sums of the powers of `K` at `i` are those of `K'`
at `π i`: the row growth rate, its lower companion, the row-sum series and its convergence at the
radius are read at the class. The potential and the harmonic part of a function constant on the
classes are constant on the classes. The return masses of `K` at `i` are at most those of `K'` at
`π i`, so the convergence norm (the local rate) of `K` at `i` is at most that of `K'` at `π i`.

## Main definitions

* `NonnegKernel.IsLumpingOf π K K'` — `K'` is the lumping of `K` along `π`.

## Main results

* `NonnegKernel.isLumpingOf_iff_smul_comp` — lumping is `K • (f ∘ π) = (K' • f) ∘ π` for every
  `f : κ → [0, ∞]`.
* `NonnegKernel.IsLumpingOf.mul`, `NonnegKernel.IsLumpingOf.one`, `NonnegKernel.IsLumpingOf.pow` —
  products, the identity and powers of lumped kernels are lumped.
* `NonnegKernel.IsLumpingOf.pow_smul_comp`, `NonnegKernel.IsLumpingOf.potential_comp`,
  `NonnegKernel.IsLumpingOf.harmonicPart_comp` — the powers, the potential and the harmonic part
  act on class-constant functions through `K'`.
* `NonnegKernel.IsLumpingOf.rowSumSeries_eq`, `NonnegKernel.IsLumpingOf.rowGrowthRate_eq`,
  `NonnegKernel.IsLumpingOf.lowerRowGrowthRate_eq`,
  `NonnegKernel.IsLumpingOf.isRowGrowthRateAttained_iff` — the row growth of `K` at `i` is that of
  `K'` at `π i`.
* `NonnegKernel.IsLumpingOf.pow_apply_self_le`, `NonnegKernel.IsLumpingOf.convergenceNorm_le` —
  `(K ^ n) i i ≤ (K' ^ n) (π i) (π i)`, so the convergence norm of `K` at `i` is at most that of
  `K'` at `π i`.
* `Finsupp.natCast_mapDomain_apply_eq_tsum`, `Finsupp.prod_comp_pow_eq_prod_mapDomain` — the class
  counts of a finitely supported multiset: the count in a class is the sum over the class, and a
  monomial in a class-constant vector is the monomial in the class counts.
* `ENNReal.tsum_mul_comp_eq_tsum_fiber` — a mean of a function of a key is a mean against the
  masses of the key's values.

## Modeling decisions

* The partition is a map `π : ι → κ`; it need not be surjective. A lumping sends no mass from a
  class of `π`'s range into a class with no index (the fibre sum is empty), so the rows of `K'` at
  such classes never enter a statement made at an index of `ι`.
* Entries lie in `[0, ∞]`, with no finiteness or summability assumed: every identity holds with
  infinite entries.

## Scope

Only the class-level quantities transfer: no statement is made about the eigenvectors or the
convergence norm of `K` beyond the inequality. Weak lumpability (lumping for one initial law only)
is not treated.

## References

* J. G. Kemeny, J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, §6.3.
* F. Zucca, *Survival, extinction and approximation of discrete-time branching random walks*,
  J. Stat. Phys. 142 (2011), Def. 4.2.

## Tags

nonnegative kernel, lumping, lumpability, quotient, row growth rate, convergence norm
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal

namespace NonnegKernel

variable {ι κ : Type*}

open Classical in
/-- **`K'` is the lumping of `K` along `π`**: the mass that `K` sends from `i` into the class `b`,
`Σ_{j : π j = b} K i j`, is `K' (π i) b`. -/
def IsLumpingOf (π : ι → κ) (K : NonnegKernel ι) (K' : NonnegKernel κ) : Prop :=
  ∀ i b, ∑' j, (if π j = b then K i j else 0) = K' (π i) b

variable {π : ι → κ} {K L : NonnegKernel ι} {K' L' : NonnegKernel κ}

open Classical in
/-- **A lumped kernel acts on class-constant functions through its lumping.** -/
theorem IsLumpingOf.smul_comp (h : IsLumpingOf π K K') (f : κ → ℝ≥0∞) :
    K • (f ∘ π) = (K' • f) ∘ π := by
  funext i
  simp only [smul_apply, Function.comp_apply, ← h i, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  simp only [ite_mul, zero_mul, eq_comm (a := π j)]
  exact (_root_.tsum_ite_eq (π j) (fun b => K i j * f b)).symm

open Classical in
/-- **Lumping is the action on class-constant functions**: `K'` is the lumping of `K` along `π`
exactly when `K • (f ∘ π) = (K' • f) ∘ π` for every `f : κ → [0, ∞]`. -/
theorem isLumpingOf_iff_smul_comp :
    IsLumpingOf π K K' ↔ ∀ f : κ → ℝ≥0∞, K • (f ∘ π) = (K' • f) ∘ π := by
  refine ⟨fun h => h.smul_comp, fun h i b => ?_⟩
  have hi := congrFun (h fun c => if c = b then 1 else 0) i
  simp only [smul_apply, Function.comp_apply, mul_ite, mul_one, mul_zero] at hi
  rw [hi]
  exact _root_.tsum_ite_eq b _

/-- **The identity kernel is lumped to the identity**: along any `π`, the identity kernel on `κ` is
the lumping of the identity kernel on `ι`. -/
theorem IsLumpingOf.one : IsLumpingOf π (1 : NonnegKernel ι) (1 : NonnegKernel κ) :=
  isLumpingOf_iff_smul_comp.mpr fun f => by rw [one_smul, one_smul]

/-- **Products of lumped kernels are lumped**: if `K'` is the lumping of `K` along `π` and `L'` that
of `L`, then `K' * L'` is the lumping of `K * L`. -/
theorem IsLumpingOf.mul (hK : IsLumpingOf π K K') (hL : IsLumpingOf π L L') :
    IsLumpingOf π (K * L) (K' * L') :=
  isLumpingOf_iff_smul_comp.mpr fun f => by
    rw [mul_smul, hL.smul_comp, hK.smul_comp, mul_smul]

/-- **Powers of lumped kernels are lumped**: if `K'` is the lumping of `K` along `π`, then `K' ^ n`
is the lumping of `K ^ n`. -/
theorem IsLumpingOf.pow (h : IsLumpingOf π K K') (n : ℕ) : IsLumpingOf π (K ^ n) (K' ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using IsLumpingOf.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- **The powers of a lumped kernel act on class-constant functions through the powers of its
lumping.** -/
theorem IsLumpingOf.pow_smul_comp (h : IsLumpingOf π K K') (n : ℕ) (f : κ → ℝ≥0∞) :
    K ^ n • (f ∘ π) = (K' ^ n • f) ∘ π :=
  (h.pow n).smul_comp f

/-- **The potential of a class-constant function is class-constant**: for `K'` the lumping of `K`
along `π`, the potential of `d ∘ π` under `K` is the potential of `d` under `K'`, composed with `π`.
-/
theorem IsLumpingOf.potential_comp (h : IsLumpingOf π K K') (d : κ → ℝ≥0∞) :
    K.potential (d ∘ π) = K'.potential d ∘ π := by
  funext i
  simp only [potential_apply, Function.comp_apply, h.pow_smul_comp]

/-- **The harmonic part of a class-constant function is class-constant**: for `K'` the lumping of
`K` along `π`, the harmonic part of `x ∘ π` under `K` is the harmonic part of `x` under `K'`,
composed with `π`. -/
theorem IsLumpingOf.harmonicPart_comp (h : IsLumpingOf π K K') (x : κ → ℝ≥0∞) :
    K.harmonicPart (x ∘ π) = K'.harmonicPart x ∘ π := by
  funext i
  simp only [harmonicPart_apply, Function.comp_apply, h.pow_smul_comp]

theorem IsLumpingOf.pow_smul_one_apply (h : IsLumpingOf π K K') (n : ℕ) (i : ι) :
    (K ^ n • fun _ => (1 : ℝ≥0∞)) i = (K' ^ n • fun _ => (1 : ℝ≥0∞)) (π i) :=
  congrFun (h.pow_smul_comp n fun _ => 1) i

/-- **The row-sum series of a lumped kernel at `i` is that of its lumping at `π i`.** -/
theorem IsLumpingOf.rowSumSeries_eq (h : IsLumpingOf π K K') (i : ι) :
    K.rowSumSeries i = K'.rowSumSeries (π i) := by
  ext n
  simp only [rowSumSeries, PowerSeries.coeff_mk, h.pow_smul_one_apply]

/-- **The row growth rate of a lumped kernel at `i` is that of its lumping at `π i`.** -/
theorem IsLumpingOf.rowGrowthRate_eq (h : IsLumpingOf π K K') (i : ι) :
    K.rowGrowthRate i = K'.rowGrowthRate (π i) := by
  simp only [rowGrowthRate, h.pow_smul_one_apply]

/-- **The lower row growth rate of a lumped kernel at `i` is that of its lumping at `π i`.** -/
theorem IsLumpingOf.lowerRowGrowthRate_eq (h : IsLumpingOf π K K') (i : ι) :
    K.lowerRowGrowthRate i = K'.lowerRowGrowthRate (π i) := by
  simp only [lowerRowGrowthRate, h.pow_smul_one_apply]

/-- **The row growth rate of a lumped kernel is attained at `i` exactly when that of its lumping is
attained at `π i`.** -/
theorem IsLumpingOf.isRowGrowthRateAttained_iff (h : IsLumpingOf π K K') (i : ι) :
    K.IsRowGrowthRateAttained i ↔ K'.IsRowGrowthRateAttained (π i) := by
  rw [IsRowGrowthRateAttained, IsRowGrowthRateAttained, h.rowSumSeries_eq]

open Classical in
/-- **A return mass of a lumped kernel is at most the return mass of its lumping at the class.** -/
theorem IsLumpingOf.pow_apply_self_le (h : IsLumpingOf π K K') (n : ℕ) (i : ι) :
    (K ^ n) i i ≤ (K' ^ n) (π i) (π i) := by
  rw [← h.pow n i (π i)]
  calc (K ^ n) i i = if π i = π i then (K ^ n) i i else 0 := (if_pos rfl).symm
    _ ≤ ∑' j, (if π j = π i then (K ^ n) i j else 0) :=
      ENNReal.le_tsum (f := fun j => if π j = π i then (K ^ n) i j else 0) i

/-- **The convergence norm of a lumped kernel at `i` is at most that of its lumping at `π i`**. -/
theorem IsLumpingOf.convergenceNorm_le (h : IsLumpingOf π K K') (i : ι) :
    K.convergenceNorm i ≤ K'.convergenceNorm (π i) := by
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  exact ENNReal.rpow_le_rpow (h.pow_apply_self_le n i) (by positivity)

end NonnegKernel

namespace Finsupp

variable {ι κ : Type*}

/-- **The count of a finitely supported multiset in a class**, read in `[0, ∞]`, is the sum of
its counts over the class: `(f.mapDomain π) b = Σ_{j : π j = b} f j`. -/
theorem natCast_mapDomain_apply_eq_tsum [DecidableEq κ] (f : ι →₀ ℕ) (π : ι → κ) (b : κ) :
    ((f.mapDomain π b : ℕ) : ℝ≥0∞) = ∑' j, if π j = b then (f j : ℝ≥0∞) else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Nat.cast_sum]
  rw [tsum_eq_sum (s := f.support) fun j hj => by simp [Finsupp.notMem_support_iff.1 hj]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

/-- **The monomial of a class-constant vector is the monomial of the class counts**:
`Π_j x(π j)^{f j} = Π_b x(b)^{(f.mapDomain π) b}`. -/
theorem prod_comp_pow_eq_prod_mapDomain (f : ι →₀ ℕ) (π : ι → κ) (x : κ → ℝ≥0∞) :
    (f.prod fun j k => x (π j) ^ k) = (f.mapDomain π).prod fun b k => x b ^ k :=
  (Finsupp.prod_mapDomain_index (fun b => pow_zero (x b)) fun b m n => pow_add (x b) m n).symm

end Finsupp

namespace ENNReal

variable {P X : Type*}

/-- **A mean of a function of a key is a mean against the masses of the key's values**: for masses
`w` on `P` and a key `k : P → X`, `Σ_p w p · F (k p) = Σ_x (Σ_{p : k p = x} w p) · F x`. -/
theorem tsum_mul_comp_eq_tsum_fiber [DecidableEq X] (w : P → ℝ≥0∞) (k : P → X) (F : X → ℝ≥0∞) :
    ∑' p, w p * F (k p) = ∑' x, (∑' p, if k p = x then w p else 0) * F x := by
  have h : ∀ p, w p * F (k p) = ∑' x, if k p = x then w p * F x else 0 := fun p => by
    refine Eq.symm ((tsum_eq_single (k p) fun x hx => ?_).trans (if_pos rfl))
    exact if_neg fun h => hx h.symm
  simp_rw [h]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun p => by split_ifs <;> simp

end ENNReal

