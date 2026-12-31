/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyClasses
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.Census.SizeTailReducible

/-!
# The mean matrix and the Perron vectors of the residue copy

Let `𝔉` be a polynomial system that finishes, `M` its mean matrix, `D ≥ 1`, `m(R, j)` the mass of
the sizes of `R` that are `≡ j (mod D)` and `N` the mean matrix of the residue copy. The residue `j`
occurs at `R` when `m(R, j) > 0`, and the lift of a set `C` of rules is the set of pairs `(T, i)`
with `T ∈ C` and `i` occurring at `T`. Then
`N((R, j), (S, i)) = A((R, j), (S, i)) m(S, i) / m(R, j)`, where the kernel `A` sums, over the slots
of rule `S`, the mass of the ways the other slots make up the missing residue. A column of `A` at a
residue that occurs, summed over the residues that occur, is an entry of `M`, and so is such a row
inside a critical class whose size period divides `D`. So a left vector of a block of `M` lifts to
the residue copy, and a critical class of `𝔉` whose size period divides `D` lifts to a critical
class of the residue copy with explicit Perron vectors and the same class constant.

## Main definitions

* `MonotonePolySystem.siblingMass` — the mass of the residues of the slots beside a given one.
* `MonotonePolySystem.residueKernel` — the kernel `A`.
* `MonotonePolySystem.residueLeft`, `MonotonePolySystem.residueRight` — the lifted vectors
  `u_R m(R, j)` and `(d / D) v_R / m(R, j)`, `d` the size period of the class.

## Main results

All for a system that finishes (`leastSolution = 1`) and `D ≥ 1`, except the first; the last two at
a critical class whose size period divides `D`.

* `MonotonePolySystem.meanMatrix_residueCopy_eq` — the mean matrix of the residue copy; here the
  system need not finish.
* `MonotonePolySystem.residueLeft_vecMul_blockOn` — a left eigenvector of the block on a set of
  rules, zero off the set, lifts, with its eigenvalue.
* `MonotonePolySystem.spectralRadius_blockOn_residueLift` — where the set is nonempty, the vector is
  positive on it and the eigenvalue `ρ` is positive, the lifted block has spectral radius `ρ`.
* `MonotonePolySystem.isClassPerronPair_residueLift` — the lifted Perron pair.
* `MonotonePolySystem.classConstant_residueCopy` — the class constant does not change.

## Modeling decisions

* `siblingMass k z c` sums over the functions `β` on the slots `z' ≠ z` (a subtype) with sum `c`.
* `residueLeft` and `residueRight` are written on all pairs with no case distinction. Where the
  residue does not occur the first is `0` and the second is `x / 0 = 0`; off the class both vanish
  with `u`, `v`.
* The left vector is lifted at any set of rules and any real eigenvalue; the set need not be a
  class. The spectral radius asks a nonempty set and `ρ > 0`.

## Scope

* The kernel `A` is an auxiliary matrix; no polynomial system is attached to it here.
* That the residue copy has no other critical class is not proved here.

## Tags

mean matrix, Perron vector, residue class, critical class, spectral radius
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ} [NeZero D]

/-- A sum of products over the residues `α` at the places of a finite type with `1 + Σ α = j` and
`α z = i` splits off the factor of the place `z`. -/
theorem sum_filter_prod_ite_apply_eq (m : ι → ZMod D → ℝ) (z : ι) (j i : ZMod D) :
    (∑ α : ι → ZMod D with 1 + ∑ z', α z' = j, if α z = i then ∏ z', m z' (α z') else 0) =
      m z i * ∑ β : {z' // z' ≠ z} → ZMod D with ∑ z', β z' = j - 1 - i, ∏ z', m z'.1 (β z') := by
  rw [Finset.sum_filter, Fintype.sum_equiv (Equiv.funSplitAt z (ZMod D)) _
    (fun q => if 1 + (q.1 + ∑ z', q.2 z') = j then
      (if q.1 = i then m z q.1 * ∏ z', m z'.1 (q.2 z') else 0) else 0) fun α => ?_]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i, Finset.sum_filter, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun β _ => ?_
      have h : 1 + (i + ∑ z', β z') = j ↔ ∑ z', β z' = j - 1 - i :=
        ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
      simp only [h, if_true]
      split_ifs <;> simp
    · intro a _ ha
      simp [ha]
    · simp
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ z, Fintype.prod_eq_mul_prod_subtype_ne _ z]
    rfl

/-- The products over the residues at the places of a finite type sum to one if the factors do. -/
theorem sum_prod_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ZMod D → ℝ}
    (hm : ∀ z, ∑ i, m z i = 1) : ∑ α : ι → ZMod D, ∏ z, m z (α z) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hm]

/-- If the factors `m z` sum to one, the products over the residues `α`, times functions of `α z₁`
and `α z₂` at two different places, sum to the product of the two single sums. -/
theorem sum_prod_mul_mul {m : ι → ZMod D → ℝ} (hm : ∀ z, ∑ i, m z i = 1) {z₁ z₂ : ι}
    (hz : z₁ ≠ z₂) (w : ι → ZMod D → ℝ) :
    ∑ α : ι → ZMod D, (∏ z, m z (α z)) * (w z₁ (α z₁) * w z₂ (α z₂)) =
      (∑ i, m z₁ i * w z₁ i) * ∑ i, m z₂ i * w z₂ i := by
  have h1 : ∀ α : ι → ZMod D, (∏ z, m z (α z)) * (w z₁ (α z₁) * w z₂ (α z₂)) =
      ∏ z, m z (α z) * if z = z₁ ∨ z = z₂ then w z (α z) else 1 := fun α => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_or, Finset.prod_union (by simp [Finset.disjoint_left, hz])]
    simp [Finset.filter_eq']
  have h2 : ∀ z, (∑ i, m z i * if z = z₁ ∨ z = z₂ then w z i else 1) =
      if z = z₁ ∨ z = z₂ then ∑ i, m z i * w z i else 1 := fun z => by
    split_ifs <;> simp [hm]
  rw [Finset.sum_congr rfl fun α _ => h1 α, ← Fintype.prod_sum
    fun z i => m z i * if z = z₁ ∨ z = z₂ then w z i else 1, Finset.prod_congr rfl fun z _ => h2 z,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_or,
    Finset.prod_union (by simp [Finset.disjoint_left, hz])]
  simp [Finset.filter_eq']

end ZMod

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V) (D : ℕ) [NeZero D]

open scoped Classical in
/-- The **sibling mass** `π_{k,z}(c)`: the sum, over the residues `β` at the slots of `k` other than
`z` with `Σ β = c`, of the products of the masses. -/
def siblingMass {R : V} (k : F.Monomial R) (z : F.Slot R k) (c : ZMod D) : ℝ :=
  ∑ β : {z' : F.Slot R k // z' ≠ z} → ZMod D with ∑ z', β z' = c,
    ∏ z', F.residueMass D z'.1.1 (β z')

open scoped Classical in
/-- The **residue kernel** `A((R, j), (S, i)) = Σ_k c_k Σ_{z : S_z = S} π_{k,z}(j − 1 − i)`. -/
def residueKernel : Matrix (V × ZMod D) (V × ZMod D) ℝ :=
  Matrix.of fun x y => ∑ k, F.coeff x.1 k *
    ∑ z : F.Slot x.1 k, if z.1 = y.1 then F.siblingMass D k z (x.2 - 1 - y.2) else 0

/-- The **lifted left vector** `(R, j) ↦ u_R m(R, j)`. -/
def residueLeft (u : V → ℝ) : V × ZMod D → ℝ := fun x => u x.1 * F.residueMass D x.1 x.2

/-- The **lifted right vector** `(R, j) ↦ (d / D) v_R / m(R, j)`, `d` the size period of the class
`C`. JUNK VALUE: `x / 0 = 0` where the residue does not occur. -/
def residueRight (C : Set V) (v : V → ℝ) : V × ZMod D → ℝ :=
  fun x => (F.classSizePeriod C / D : ℝ) * v x.1 / F.residueMass D x.1 x.2

open scoped Classical in
/-- An entry of the residue kernel at two given pairs. -/
theorem residueKernel_apply (R S : V) (j i : ZMod D) :
    F.residueKernel D (R, j) (S, i) = ∑ k, F.coeff R k *
      ∑ z : F.Slot R k, if z.1 = S then F.siblingMass D k z (j - 1 - i) else 0 := rfl

omit [NeZero D] in
/-- The lift of a left vector that vanishes off `C` vanishes off the lift of `C`. -/
theorem residueLeft_eq_zero {C : Set V} {u : V → ℝ} (hu0 : ∀ R, R ∉ C → u R = 0)
    {x : V × ZMod D} (hx : x ∉ F.residueLift D C) : F.residueLeft D u x = 0 := by
  by_cases h : x.1 ∈ C
  · rw [residueLeft, le_antisymm (not_lt.1 fun h0 => hx ⟨h, h0⟩) (F.residueMass_nonneg D _ _),
      mul_zero]
  · rw [residueLeft, hu0 _ h, zero_mul]

omit [NeZero D] in
/-- The lift of a right vector that vanishes off `C` vanishes off the lift of `C`. -/
theorem residueRight_eq_zero {C : Set V} {v : V → ℝ} (hv0 : ∀ R, R ∉ C → v R = 0)
    {x : V × ZMod D} (hx : x ∉ F.residueLift D C) : F.residueRight D C v x = 0 := by
  by_cases h : x.1 ∈ C
  · rw [residueRight, le_antisymm (not_lt.1 fun h0 => hx ⟨h, h0⟩) (F.residueMass_nonneg D _ _),
      div_zero]
  · rw [residueRight, hv0 _ h, mul_zero, zero_div]

theorem siblingMass_nonneg {R : V} (k : F.Monomial R) (z : F.Slot R k) (c : ZMod D) :
    0 ≤ F.siblingMass D k z c :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => F.residueMass_nonneg D _ _

theorem residueKernel_nonneg (x y : V × ZMod D) : 0 ≤ F.residueKernel D x y :=
  Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg _ k) <| Finset.sum_nonneg fun z _ => by
    split_ifs
    exacts [F.siblingMass_nonneg D k z _, le_rfl]

/-! ### Sums over the slots and over the monomials of the residue copy -/

/-- A sum over the slots of a function of their rules, over the rules. -/
theorem sum_slot (R : V) (k : F.Monomial R) (w : V → ℝ) :
    ∑ z : F.Slot R k, w z.1 = ∑ S, (F.exponent R k S : ℝ) * w S := by
  simp [Fintype.sum_sigma]

open scoped Classical in
/-- The mean matrix, over the slots: `M(R, S) = Σ_k c_k #{z : S_z = S}`. -/
theorem meanMatrix_eq_sum_slot (R S : V) :
    F.meanMatrix R S = ∑ k, F.coeff R k * ∑ z : F.Slot R k, if z.1 = S then 1 else 0 := by
  simp only [F.sum_slot R _ fun T => if T = S then (1 : ℝ) else 0]
  simp [meanMatrix]

open scoped Classical in
/-- The second derivative at `𝟙`, over the ordered pairs of different slots. -/
theorem hessianOne_eq_sum_slot (w : V → ℝ) (R : V) :
    F.hessianOne w R = ∑ k, F.coeff R k *
      ∑ z : F.Slot R k, ∑ z' : F.Slot R k with z' ≠ z, w z.1 * w z'.1 := by
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [← F.sum_slot R k w, ← F.sum_slot R k fun S => w S ^ 2, sq, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.filter_ne', ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  ring

open scoped Classical in
/-- A sum over the monomials of the residue copy at `(R, j)` that vanishes at the dummy, over the
monomials of `R` and the residues at their slots. -/
theorem sum_monomial_residueCopy (R : V) (j : ZMod D)
    (G : (F.residueCopy D).Monomial (R, j) → ℝ) (h0 : G none = 0)
    (g : ∀ k : F.Monomial R, (F.Slot R k → ZMod D) → ℝ)
    (hg : ∀ k α h, G (some ⟨⟨k, α⟩, h⟩) = g k α) :
    ∑ κ, G κ = ∑ k, ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j, g k α := by
  rw [F.sum_monomial_residueCopy_eq_none_add D R j G g hg, h0, zero_add]

open scoped Classical in
/-- The kernel times the mass of the target, over the monomials and the residues at their slots. -/
theorem residueKernel_mul_residueMass (R S : V) (j i : ZMod D) :
    F.residueKernel D (R, j) (S, i) * F.residueMass D S i =
      ∑ k, ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j, F.coeff R k *
        (∏ z, F.residueMass D z.1 (α z)) * ∑ z, if (z.1, α z) = (S, i) then 1 else 0 := by
  simp only [residueKernel_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := ZMod.sum_filter_prod_ite_apply_eq (fun z : F.Slot R k => F.residueMass D z.1) z j i
  by_cases hz : z.1 = S
  · subst hz
    simp only [if_true, Prod.mk.injEq, true_and]
    rw [mul_assoc, mul_comm (F.siblingMass D k z _), siblingMass]
    refine (congrArg (F.coeff R k * ·) h.symm).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> simp
  · simp [hz]

variable {F}

/-! ### The mean matrix of the residue copy -/

/-- For a probabilistic system, a coefficient of the residue copy times the mass, also where the
residue does not occur. -/
theorem residueMass_mul_coeff_div (hF : F.IsProbabilistic) {R : V} (k : F.Monomial R)
    {α : F.Slot R k → ZMod D} {j : ZMod D} (h : 1 + ∑ z, α z = j) :
    F.residueMass D R j *
        (F.coeff R k * (∏ z, F.residueMass D z.1 (α z)) / F.residueMass D R j) =
      F.coeff R k * ∏ z, F.residueMass D z.1 (α z) := by
  rcases eq_or_ne (F.residueMass D R j) 0 with h0 | h0
  · rw [h0, zero_mul, eq_comm]
    by_contra hne
    have hk := (F.coeff_nonneg R k).lt_of_ne' (left_ne_zero_of_mul hne)
    have hp := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne)
    have := residueMass_pos_of_forall_slot D hF hk α fun z =>
      (F.residueMass_nonneg D _ _).lt_of_ne' (hp z (Finset.mem_univ z))
    exact this.ne' (h ▸ h0)
  · exact mul_div_cancel₀ _ h0

/-- **The mean matrix of the residue copy** is the residue kernel, scaled by the masses. Where the
residue of `x` does not occur both sides are zero. -/
theorem meanMatrix_residueCopy_eq (x y : V × ZMod D) :
    (F.residueCopy D).meanMatrix x y =
      F.residueKernel D x y * F.residueMass D y.1 y.2 / F.residueMass D x.1 x.2 := by
  classical
  obtain ⟨R, j⟩ := x
  obtain ⟨S, i⟩ := y
  rcases eq_or_ne (F.residueMass D R j) 0 with h0 | h0
  · rw [meanMatrix_residueCopy_of_residueMass_eq_zero_left D h0, h0, div_zero]
  rw [eq_div_iff h0, mul_comm, residueKernel_mul_residueMass]
  refine (Finset.mul_sum _ _ _).trans <| F.sum_monomial_residueCopy D R j _
    (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ Nat.cast_zero)) _ fun k α h => ?_
  rw [coeff_residueCopy_some, ← mul_assoc, mul_div_cancel₀ _ h0]
  simp only [residueCopy]
  push_cast
  congr!

/-- In a probabilistic system, if the entry of the residue kernel at `(x, y)` is positive and the
residue of `y` occurs, so does the residue of `x`. -/
theorem residueMass_pos_of_residueKernel_pos (hF : F.IsProbabilistic) {x y : V × ZMod D}
    (hy : 0 < F.residueMass D y.1 y.2) (h : 0 < F.residueKernel D x y) :
    0 < F.residueMass D x.1 x.2 := by
  classical
  obtain ⟨R, j⟩ := x
  obtain ⟨S, i⟩ := y
  have h1 := mul_pos h hy
  rw [residueKernel_mul_residueMass] at h1
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
  obtain ⟨α, hα, hkα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have h2 := left_ne_zero_of_mul hkα
  have h3 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h2)
  have h4 := residueMass_pos_of_forall_slot D hF
    ((F.coeff_nonneg R k).lt_of_ne' (left_ne_zero_of_mul h2)) α fun z =>
      (F.residueMass_nonneg D _ _).lt_of_ne' (h3 z (Finset.mem_univ z))
  rwa [(Finset.mem_filter.1 hα).2] at h4

/-- An entry of the mean matrix of the residue copy of a probabilistic system times the mass of the
source is the entry of the residue kernel times the mass of the target. -/
theorem residueMass_mul_meanMatrix_eq_residueKernel_mul (hF : F.IsProbabilistic) (R S : V)
    (j i : ZMod D) :
    F.residueMass D R j * (F.residueCopy D).meanMatrix (R, j) (S, i) =
      F.residueKernel D (R, j) (S, i) * F.residueMass D S i := by
  rw [meanMatrix_residueCopy_eq]
  rcases (F.residueMass_nonneg D R j).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    rcases (F.residueMass_nonneg D S i).eq_or_lt with h1 | h1
    · rw [← h1, mul_zero]
    · refine (mul_eq_zero_of_left (le_antisymm (not_lt.1 fun h => ?_)
        (F.residueKernel_nonneg D _ _)) _).symm
      exact (residueMass_pos_of_residueKernel_pos D hF (x := (R, j)) (y := (S, i)) h1 h).ne h0
  · exact mul_div_cancel₀ _ h0.ne'

section Finishing

variable (hF : F.leastSolution = 1)
include hF

/-- In a system that finishes the sibling masses at a slot sum to one. -/
theorem sum_siblingMass {R : V} (k : F.Monomial R) (z : F.Slot R k) :
    ∑ c, F.siblingMass D k z c = 1 := by
  classical
  simp only [siblingMass]
  rw [Finset.sum_fiberwise]
  exact ZMod.sum_prod_eq_one fun z' => sum_residueMass_eq_one hF D z'.1.1

/-- In a system that finishes a row of the residue kernel, summed over all residues of the target,
gives the entry of the mean matrix. -/
theorem sum_residueKernel_row (R S : V) (j : ZMod D) :
    ∑ i, F.residueKernel D (R, j) (S, i) = F.meanMatrix R S := by
  classical
  rw [meanMatrix_eq_sum_slot]
  simp only [residueKernel_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
  split_ifs
  · exact ((Equiv.subLeft (j - 1)).sum_comp _).trans (sum_siblingMass D hF k z)
  · simp

/-- In a system that finishes a column of the residue kernel, summed over all residues of the
source, gives the entry of the mean matrix. -/
theorem sum_residueKernel_column_univ (R S : V) (i : ZMod D) :
    ∑ j, F.residueKernel D (R, j) (S, i) = F.meanMatrix R S := by
  classical
  rw [meanMatrix_eq_sum_slot]
  simp only [residueKernel_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
  split_ifs
  · refine (Fintype.sum_equiv (Equiv.subRight (1 + i)) _ _ fun j => ?_).trans
      (sum_siblingMass D hF k z)
    simp [sub_sub]
  · simp

/-- **Columns.** In a system that finishes the column of the residue kernel at `(S, i)`, `i`
occurring at `S`, summed over the residues that occur at `R`, gives the entry of the mean matrix. -/
theorem sum_residueKernel_column {S : V} {i : ZMod D} (hi : 0 < F.residueMass D S i) (R : V) :
    ∑ j with 0 < F.residueMass D R j, F.residueKernel D (R, j) (S, i) = F.meanMatrix R S := by
  rw [← sum_residueKernel_column_univ D hF R S i, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · refine ((F.residueKernel_nonneg D _ _).eq_or_lt.resolve_right fun h1 => h ?_)
    exact residueMass_pos_of_residueKernel_pos D
      (isProbabilistic_of_leastSolution_eq_one F hF) (y := (S, i)) hi h1

open scoped Classical in
/-- In a system that finishes, the second derivative of the residue copy at `𝟙` in the direction
`w`, at `(R, j)` and times the mass of `j` at `R`, is a sum over the monomials of `R`, the residues
at their slots and the ordered pairs of different slots. -/
theorem residueMass_mul_hessianOne_residueCopy (w : V × ZMod D → ℝ) (R : V) (j : ZMod D) :
    F.residueMass D R j * (F.residueCopy D).hessianOne w (R, j) =
      ∑ k, ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j, F.coeff R k *
        ((∏ z, F.residueMass D z.1 (α z)) *
          ((∑ z, w (z.1, α z)) ^ 2 - ∑ z, w (z.1, α z) ^ 2)) := by
  classical
  have h (f : V × ZMod D → ℝ) (k : F.Monomial R) (α : F.Slot R k → ZMod D)
      (h : 1 + ∑ z, α z = j) :
      ∑ y, ((F.residueCopy D).exponent (R, j) (some ⟨⟨k, α⟩, h⟩) y : ℝ) * f y =
        ∑ z, f (z.1, α z) := by
    simp only [residueCopy]
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  rw [hessianOne, Finset.mul_sum]
  refine F.sum_monomial_residueCopy D R j _ ?_ _ fun k α hα => ?_
  · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    change (∑ y, ((0 : ℕ) : ℝ) * w y) ^ 2 - ∑ y, ((0 : ℕ) : ℝ) * w y ^ 2 = 0
    simp
  · rw [h w k α hα, h (fun y => w y ^ 2) k α hα, coeff_residueCopy_some, ← mul_assoc,
      residueMass_mul_coeff_div D (isProbabilistic_of_leastSolution_eq_one F hF) k hα, mul_assoc]

open scoped Classical in
/-- In a system that finishes a quadratic form over the ordered pairs of different slots, averaged
over the residues at the slots, is the form at the averages. -/
theorem sum_prod_residueMass_mul_sq_sub {R : V} (k : F.Monomial R) (w : V × ZMod D → ℝ) :
    ∑ α : F.Slot R k → ZMod D, (∏ z, F.residueMass D z.1 (α z)) *
        ((∑ z, w (z.1, α z)) ^ 2 - ∑ z, w (z.1, α z) ^ 2) =
      ∑ z : F.Slot R k, ∑ z' : F.Slot R k with z' ≠ z,
        (∑ i, F.residueMass D z.1 i * w (z.1, i)) * ∑ i, F.residueMass D z'.1 i * w (z'.1, i) := by
  have h1 : ∀ α : F.Slot R k → ZMod D, (∑ z, w (z.1, α z)) ^ 2 - ∑ z, w (z.1, α z) ^ 2 =
      ∑ z, ∑ z' with z' ≠ z, w (z.1, α z) * w (z'.1, α z') := fun α => by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.filter_ne', ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    ring
  simp only [h1, Finset.mul_sum (s := Finset.univ), Finset.mul_sum (s := Finset.filter _ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' hz' => ?_
  rw [← Finset.mul_sum]
  exact ZMod.sum_prod_mul_mul (m := fun z : F.Slot R k => F.residueMass D z.1)
    (fun z => sum_residueMass_eq_one hF D z.1) (Finset.mem_filter.1 hz').2.symm
    fun z i => w (z.1, i)

/-- In a system that finishes the second derivative of the residue copy at `𝟙` in a direction `w`,
averaged over the residues of `R`, is that of the system in the direction of the averages
`Σ_i m(S, i) w(S, i)`. Here `m(S, i)` is the mass of the sizes of `S` that are `≡ i (mod D)`. -/
theorem sum_residueMass_mul_hessianOne_residueCopy (w : V × ZMod D → ℝ) (R : V) :
    ∑ j, F.residueMass D R j * (F.residueCopy D).hessianOne w (R, j) =
      F.hessianOne (fun S => ∑ i, F.residueMass D S i * w (S, i)) R := by
  classical
  have h2 (g : ∀ k : F.Monomial R, (F.Slot R k → ZMod D) → ℝ) :
      ∑ j : ZMod D, ∑ k, ∑ α with 1 + ∑ z, α z = j, g k α = ∑ k, ∑ α, g k α := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_fiberwise _ _ _
  rw [hessianOne_eq_sum_slot,
    Finset.sum_congr rfl fun j _ => residueMass_mul_hessianOne_residueCopy D hF w R j]
  refine (h2 _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Finset.mul_sum, sum_prod_residueMass_mul_sq_sub D hF]

/-- In a system that finishes the lift of a left vector, paired with the second derivative of the
residue copy at `𝟙` in a direction `w`, is the vector paired with the second derivative of the
system in the direction of the averages `Σ_i m(S, i) w(S, i)`. Here `m(S, i)` is the mass of the
sizes of `S` that are `≡ i (mod D)`. -/
theorem residueLeft_dotProduct_hessianOne (u : V → ℝ) (w : V × ZMod D → ℝ) :
    F.residueLeft D u ⬝ᵥ (F.residueCopy D).hessianOne w =
      u ⬝ᵥ F.hessianOne fun S => ∑ i, F.residueMass D S i * w (S, i) := by
  simp only [dotProduct, Fintype.sum_prod_type, residueLeft, mul_assoc, ← Finset.mul_sum,
    sum_residueMass_mul_hessianOne_residueCopy D hF]

variable [DecidableEq V]

/-- **Rows in a critical class.** In a system that finishes let `R`, `S` be rules of a critical
class whose size period divides the modulus `D ≥ 1`, and `j` a residue that occurs at `R`. The row
of the residue kernel at `(R, j)`, summed over the residues that occur at `S`, gives the entry of
the mean matrix.
-/
theorem sum_residueKernel_row_of_isCriticalClass {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hd : F.classSizePeriod C ∣ D) {R S : V} (hR : R ∈ C) (hS : S ∈ C) {j : ZMod D}
    (hj : 0 < F.residueMass D R j) :
    ∑ i with 0 < F.residueMass D S i, F.residueKernel D (R, j) (S, i) = F.meanMatrix R S := by
  rw [← sum_residueKernel_row D hF R S j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  refine (F.residueKernel_nonneg D _ _).eq_or_lt.resolve_right fun h1 => h ?_
  obtain ⟨i₀, hi₀⟩ := exists_residueMass_pos hF D S
  have h2 : F.residueKernel D (R, j) (S, i) = F.residueKernel D (R, j - i + i₀) (S, i₀) := by
    rw [residueKernel_apply, residueKernel_apply, show j - i + i₀ - 1 - i₀ = j - 1 - i by ring]
  have h3 := residueMass_pos_of_residueKernel_pos D
    (isProbabilistic_of_leastSolution_eq_one F hF) (y := (S, i₀)) hi₀ (h2 ▸ h1)
  obtain ⟨n, hn⟩ := sizes_nonempty hF R
  obtain ⟨n', hn'⟩ := sizes_nonempty hF S
  have h4 := (residueMass_pos_iff_castHom_eq hF hC hd hR hn _).1 h3
  rw [← (residueMass_pos_iff_castHom_eq hF hC hd hR hn j).1 hj, map_add, map_sub] at h4
  rw [residueMass_pos_iff_castHom_eq hF hC hd hS hn',
    ← (residueMass_pos_iff_castHom_eq hF hC hd hS hn' i₀).1 hi₀]
  linear_combination -h4

/-! ### Lifting a left vector -/

section Left

variable {C : Set V} {ρ : ℝ} {u : V → ℝ} (hu0 : ∀ R, R ∉ C → u R = 0)
  (hu : u ᵥ* blockOn F.meanMatrix C = ρ • u)
include hu0 hu

omit [DecidableEq V] in
/-- In a system that finishes a left eigenvector of the block of the mean matrix on a set `C` of
rules, zero off `C`, lifts to the block of the residue copy on the lift of `C`, with the same
eigenvalue. -/
theorem residueLeft_vecMul_blockOn :
    F.residueLeft D u ᵥ* blockOn (F.residueCopy D).meanMatrix (F.residueLift D C) =
      ρ • F.residueLeft D u := by
  classical
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  ext ⟨S, i⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hx : (S, i) ∈ F.residueLift D C
  · have hS : S ∈ C := hx.1
    have h1 : ∀ R j, F.residueLeft D u (R, j) *
        blockOn (F.residueCopy D).meanMatrix (F.residueLift D C) (R, j) (S, i) =
          F.residueMass D S i * (u R *
            if 0 < F.residueMass D R j then F.residueKernel D (R, j) (S, i) else 0) := by
      intro R j
      by_cases hR : (R, j) ∈ F.residueLift D C
      · have h0 := hR.2.ne'
        rw [blockOn_of_mem hR hx, meanMatrix_residueCopy_eq D, residueLeft, if_pos hR.2]
        dsimp only at h0 ⊢
        field_simp
      · rw [F.residueLeft_eq_zero D hu0 hR, zero_mul]
        by_cases hRC : R ∈ C
        · rw [if_neg fun h => hR ⟨hRC, h⟩, mul_zero, mul_zero]
        · rw [hu0 R hRC, zero_mul, mul_zero]
    have h2 : ∑ R, u R * F.meanMatrix R S = ρ * u S := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← hu]
      refine Finset.sum_congr rfl fun R _ => ?_
      beta_reduce
      by_cases hRC : R ∈ C
      · rw [blockOn_of_mem hRC hS]
      · rw [hu0 R hRC, zero_mul, zero_mul]
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, h1, ← Finset.mul_sum]
    simp only [← Finset.sum_filter, sum_residueKernel_column D hF hx.2, h2, residueLeft]
    ring
  · rw [F.residueLeft_eq_zero D hu0 hx, mul_zero]
    exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ (blockOn_of_notMem_right hx)

/-- In a system that finishes let the block of the mean matrix on a nonempty set `C` of rules have a
left eigenvector positive on `C` and zero off `C`, with eigenvalue `ρ > 0`. Then the block of the
residue copy on the lift of `C` has spectral radius `ρ`. -/
theorem spectralRadius_blockOn_residueLift (hCne : C.Nonempty) (hρ : 0 < ρ)
    (hupos : ∀ R ∈ C, 0 < u R) :
    spectralRadius ℂ
        ((blockOn (F.residueCopy D).meanMatrix (F.residueLift D C)).map Complex.ofReal) =
      ENNReal.ofReal ρ := by
  have hne : (F.residueLift D C).Nonempty :=
    Set.image_nonempty.1 ((image_fst_residueLift hF D C).symm ▸ hCne)
  have : Nonempty (V × ZMod D) := ⟨hne.some⟩
  exact spectralRadius_blockOn_class (F.residueCopy D).meanMatrix_nonneg hne hρ
    (fun x hx => mul_pos (hupos _ hx.1) hx.2) (fun x hx => F.residueLeft_eq_zero D hu0 hx)
    (residueLeft_vecMul_blockOn D hF hu0 hu)

end Left

/-! ### The Perron pair and the class constant -/

section Class

variable {D} {C : Set V} (hC : IsCriticalClass F.meanMatrix C) (hd : F.classSizePeriod C ∣ D)
include hC hd

/-- In a system that finishes a critical class whose size period divides the modulus `D ≥ 1` lifts
to a critical class of the residue copy. -/
theorem isCriticalClass_residueLift :
    IsCriticalClass (F.residueCopy D).meanMatrix (F.residueLift D C) := by
  obtain ⟨u, v, h1, h2, h3, -, -⟩ := Skeleton.exists_isClassPerronPair F.meanMatrix_nonneg hC
  refine ⟨isClass_residueLift hF hC hd, ?_⟩
  rw [spectralRadius_blockOn_residueLift D hF (fun R hR => (h2 R hR).1) (by rw [h3, one_smul])
    hC.1.nonempty one_pos fun R hR => (h1 R hR).1, ENNReal.ofReal_one]

/-- In a system that finishes the masses average the lift of a right vector `v` to `v` itself, for
`v` vanishing off a critical class `C` whose size period `d` divides `D`:
`Σ_j m(R, j) (d / D) v_R / m(R, j) = v_R`. Here `m(R, j)` is the mass of the sizes of `R` that are
`≡ j (mod D)`. -/
theorem sum_residueMass_mul_residueRight {v : V → ℝ} (hv0 : ∀ R, R ∉ C → v R = 0) (R : V) :
    ∑ j, F.residueMass D R j * F.residueRight D C v (R, j) = v R := by
  by_cases hR : R ∈ C
  · have h1 : ∀ j, F.residueMass D R j * F.residueRight D C v (R, j) =
        if 0 < F.residueMass D R j then (F.classSizePeriod C / D : ℝ) * v R else 0 := fun j => by
      split_ifs with h
      · exact mul_div_cancel₀ _ h.ne'
      · rw [le_antisymm (not_lt.1 h) (F.residueMass_nonneg D _ _), zero_mul]
    have hd0 : (F.classSizePeriod C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (classSizePeriod_pos hF hC.1).ne'
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne D)
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_filter, Finset.sum_const,
      card_residueMass_pos hF hC hd hR, nsmul_eq_mul, Nat.cast_div hd hd0]
    field_simp
  · refine (Finset.sum_eq_zero fun j _ => ?_).trans (hv0 R hR).symm
    rw [F.residueRight_eq_zero D hv0 fun h => hR h.1, mul_zero]

/-- In a system that finishes a right eigenvector of eigenvalue one, zero off `C`, of the block of
the mean matrix on a critical class `C` whose size period divides the modulus `D ≥ 1` lifts to the
block of the residue copy. -/
theorem blockOn_mulVec_residueRight {v : V → ℝ} (hv0 : ∀ R, R ∉ C → v R = 0)
    (hv : blockOn F.meanMatrix C *ᵥ v = v) :
    blockOn (F.residueCopy D).meanMatrix (F.residueLift D C) *ᵥ F.residueRight D C v =
      F.residueRight D C v := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  ext ⟨R, j⟩
  by_cases hx : (R, j) ∈ F.residueLift D C
  · have h1 : ∀ S i, blockOn (F.residueCopy D).meanMatrix (F.residueLift D C) (R, j) (S, i) *
        F.residueRight D C v (S, i) = (F.classSizePeriod C / D : ℝ) / F.residueMass D R j * (v S *
          if 0 < F.residueMass D S i then F.residueKernel D (R, j) (S, i) else 0) := by
      intro S i
      by_cases hS : (S, i) ∈ F.residueLift D C
      · have h0 := hS.2.ne'
        have h0' := hx.2.ne'
        rw [blockOn_of_mem hx hS, meanMatrix_residueCopy_eq D, residueRight, if_pos hS.2]
        dsimp only at h0 h0' ⊢
        field_simp
      · rw [F.residueRight_eq_zero D hv0 hS, mul_zero]
        by_cases hSC : S ∈ C
        · rw [if_neg fun h => hS ⟨hSC, h⟩, mul_zero, mul_zero]
        · rw [hv0 S hSC, zero_mul, mul_zero]
    have h2 : ∀ S, v S * ∑ i with 0 < F.residueMass D S i, F.residueKernel D (R, j) (S, i) =
        blockOn F.meanMatrix C R S * v S := fun S => by
      by_cases hSC : S ∈ C
      · rw [sum_residueKernel_row_of_isCriticalClass D hF hC hd hx.1 hSC hx.2,
          blockOn_of_mem hx.1 hSC, mul_comm]
      · rw [hv0 S hSC, zero_mul, mul_zero]
    have h3 : ∑ S, blockOn F.meanMatrix C R S * v S = v R := congrFun hv R
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, h1, ← Finset.mul_sum]
    simp only [← Finset.sum_filter, h2, h3, residueRight]
    ring
  · rw [F.residueRight_eq_zero D hv0 hx]
    exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_left (blockOn_of_notMem_left hx) _

variable {u v : V → ℝ} (huv : IsClassPerronPair F.meanMatrix C u v)
include huv

/-- **The Perron pair of the residue copy.** In a system that finishes let `C` be a critical class
whose size period `d` divides `D`, with Perron pair `(u, v)`. Then `u_R m(R, j)` and
`(d / D) v_R / m(R, j)` form the Perron pair of the lift of `C`. Here `m(R, j)` is the mass of the
sizes of `R` that are `≡ j (mod D)`. -/
theorem isClassPerronPair_residueLift :
    IsClassPerronPair (F.residueCopy D).meanMatrix (F.residueLift D C) (F.residueLeft D u)
      (F.residueRight D C v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := huv
  have hu0 := fun R hR => (h2 R hR).1
  have hv0 := fun R hR => (h2 R hR).2
  have hdD : (0 : ℝ) < F.classSizePeriod C / D :=
    div_pos (Nat.cast_pos.2 (classSizePeriod_pos hF hC.1)) (Nat.cast_pos.2 (NeZero.pos D))
  refine ⟨fun x hx => ⟨mul_pos (h1 _ hx.1).1 hx.2, div_pos (mul_pos hdD (h1 _ hx.1).2) hx.2⟩,
    fun x hx => ⟨F.residueLeft_eq_zero D hu0 hx, F.residueRight_eq_zero D hv0 hx⟩, ?_,
    blockOn_mulVec_residueRight hF hC hd hv0 h4, ?_⟩
  · simpa using residueLeft_vecMul_blockOn D hF (ρ := 1) hu0 (by rw [h3, one_smul])
  · rw [← h5]
    simp only [dotProduct, Fintype.sum_prod_type, residueLeft, mul_assoc, ← Finset.mul_sum,
      sum_residueMass_mul_residueRight hF hC hd hv0]

/-- **The class constant does not change.** In a system that finishes let `C` be a critical class
whose size period divides the modulus `D ≥ 1`. The class constant of the residue copy at the lift of
a Perron pair of `C` is that of the system at the pair. -/
theorem classConstant_residueCopy :
    classConstant (F.residueCopy D) (F.residueLeft D u) (F.residueRight D C v) =
      classConstant F u v := by
  rw [classConstant, classConstant, residueLeft_dotProduct_hessianOne D hF]
  simp only [sum_residueMass_mul_residueRight hF hC hd fun R hR => (huv.2.1 R hR).2]

end Class

end Finishing

end MonotonePolySystem
