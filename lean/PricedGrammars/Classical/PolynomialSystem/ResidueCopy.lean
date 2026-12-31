/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
public import PricedGrammars.Classical.PolynomialSystem.ResiduePart
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The residue copy of a probabilistic polynomial system

Let `𝔉` be a probabilistic polynomial system on a finite set `V` of variables, and `D ≥ 1`. Write
`m(R, j)` for the mass of the sizes of `R` that are `≡ j (mod D)`, and say that the residue `j`
occurs at `R` when `m(R, j) > 0`. The residue copy of `𝔉` lives on `V × ZMod D`. A monomial of
`(R, j)` is a monomial `k` of `R` with a residue at each of its slots such that one plus the
residues is `j`; its coefficient is the coefficient of `k` times the masses at the slots, divided by
`m(R, j)`. A pair whose residue does not occur gets the constant monomial `1` instead. Where `j`
occurs at `R`, the coefficients of the tree function of the residue copy at `(R, j)` are those of
`𝔉` at `R` cut to the residue `j` and divided by the mass. The residue copy finishes with
probability one at every pair.

At the modulus `D = 1` there is one residue, the mass is the extinction probability `q_R`, and the
residue copy is `𝔉` conditioned on finishing: where `q_R > 0` the coefficient of the monomial `k` is
`c_k Π_z q_{S_z} / q_R`, the product over the slots of `k`.

## Main definitions

* `MonotonePolySystem.residueMass` — the mass `m(R, j)`. The residue `j` **occurs at** `R` when
  `0 < F.residueMass D R j`.
* `MonotonePolySystem.residueCopy` — the residue copy.

## Main results

All for a probabilistic system `F` and `D ≥ 1`; the extinction probabilities need not be one.

* `MonotonePolySystem.residueMass_mul_treeCoeff_residueCopy` — the coefficients of the residue copy.
* `MonotonePolySystem.residueMass_eq_sum` — the masses solve the system split by residues.
* `MonotonePolySystem.leastSolution_residueCopy` — the residue copy finishes.
* `MonotonePolySystem.coeff_residueCopy_pos_iff_of_residueMass_pos`,
  `MonotonePolySystem.meanMatrix_residueCopy_pos_iff` — the monomials of positive coefficient and
  the positive entries of the mean matrix of the residue copy.
* `MonotonePolySystem.meanMatrix_residueCopy_of_residueMass_eq_zero_left`,
  `MonotonePolySystem.meanMatrix_residueCopy_of_residueMass_eq_zero_right` — a pair whose residue
  does not occur has a zero row and a zero column in that matrix.

## Modeling decisions

* Residues live in `ZMod D` and `D ≥ 1` is the instance `NeZero D`.
* A monomial of `(R, j)` is `none`, the dummy, or `some ⟨⟨k, α⟩, h⟩` with `k` a monomial of `R`,
  `α` a residue at each slot of `k` and `h : 1 + Σ_z α z = j`.
* At a pair of mass zero the coefficient of every `some` monomial is `x / 0 = 0` and the dummy has
  coefficient `1`; elsewhere the dummy has coefficient `0`. So the residue copy is probabilistic at
  every pair, and a pair whose residue does not occur has the one size `1`.
* The masses are sums `∑'` over `ℕ`; they converge for a probabilistic system. JUNK VALUE: where the
  coefficients are not summable on a residue class the mass is `0`.

## Scope

* The residue copy is not a system in the variable `z ^ D`, and no statement here reads it as one.
* Of the classes of the residue copy, only that the residue occurs at each of their pairs is proved
  here (`MonotonePolySystem.residueMass_pos_of_mem_isClass`).

## Tags

polynomial system, tree function, residue class, conditioning, branching process
-/

@[expose] public section

open Matrix Polynomial

noncomputable section

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V)

/-! ### The masses on the residues -/

/-- The **mass of the sizes of `R` on the residue `j`**: `m(R, j) = Σ_{n ≡ j (mod D)} a_n(R)`. The
residue `j` **occurs at** `R` when it is positive. JUNK VALUE: `0` where the family is not summable,
which does not happen for a probabilistic system. -/
def residueMass (D : ℕ) (R : V) (j : ZMod D) : ℝ :=
  ∑' n : ℕ, if (n : ZMod D) = j then F.treeCoeff R n else 0

theorem residueMass_nonneg (D : ℕ) (R : V) (j : ZMod D) : 0 ≤ F.residueMass D R j :=
  tsum_nonneg fun n => by split_ifs; exacts [F.treeCoeff_nonneg R n, le_rfl]

variable {F}

/-- For a probabilistic system the coefficients on one residue are summable. -/
theorem summable_ite_treeCoeff (hF : F.IsProbabilistic) (D : ℕ) (R : V) (j : ZMod D) :
    Summable fun n : ℕ => if (n : ZMod D) = j then F.treeCoeff R n else 0 :=
  (summable_treeCoeff hF R).of_nonneg_of_le
    (fun n => by split_ifs; exacts [F.treeCoeff_nonneg R n, le_rfl])
    fun n => by split_ifs; exacts [le_rfl, F.treeCoeff_nonneg R n]

/-- For a probabilistic system the residue `j` occurs at `R` exactly when some size of `R` is
`≡ j (mod D)`. -/
theorem residueMass_pos_iff (hF : F.IsProbabilistic) {D : ℕ} {R : V} {j : ZMod D} :
    0 < F.residueMass D R j ↔ ∃ n ∈ F.sizes R, (n : ZMod D) = j := by
  have h0 : ∀ n : ℕ, 0 ≤ if (n : ZMod D) = j then F.treeCoeff R n else 0 := fun n => by
    split_ifs
    exacts [F.treeCoeff_nonneg R n, le_rfl]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    refine h.ne' ((tsum_congr fun n => ?_).trans tsum_zero)
    split_ifs with hn
    · exact le_antisymm (not_lt.1 fun hp => hno n hp hn) (F.treeCoeff_nonneg R n)
    · rfl
  · rintro ⟨n, hn, hj⟩
    exact (summable_ite_treeCoeff hF D R j).tsum_pos h0 n (by rwa [if_pos hj])

/-- For a probabilistic system the masses of `R` over the residues sum to its extinction
probability. -/
theorem sum_residueMass (hF : F.IsProbabilistic) (D : ℕ) [NeZero D] (R : V) :
    ∑ j, F.residueMass D R j = F.extinctionProb R := by
  simp only [residueMass]
  rw [← Summable.tsum_finsetSum fun j _ => summable_ite_treeCoeff hF D R j,
    ← tsum_treeCoeff_eq_extinctionProb hF R]
  exact tsum_congr fun n => by simp

/-- **One Picard step on a residue**: the part of the `(s + 1)`-st iterate at `R` on `j` is `X`
times the sum, over the monomials `k` of `R` and the residues `α` at its slots with
`1 + Σ_z α z = j`, of `c_k` times the product of the parts of the `s`-th iterate. -/
theorem residuePart_treeIterate_succ [DecidableEq V] (F : MonotonePolySystem.{u, v} V) (D : ℕ)
    [NeZero D] (s : ℕ) (R : V) (j : ZMod D) :
    residuePart D j (F.treeIterate (s + 1) R) = X * ∑ k, C (F.coeff R k) *
      ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j,
        ∏ z, residuePart D (α z) (F.treeIterate s z.1) := by
  rw [treeIterate_succ, residuePart_X_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [residuePart_C_mul, F.prod_pow_exponent_eq_prod_slot, residuePart_prod]
  simp only [eq_sub_iff_add_eq']

/-- For a probabilistic system the part of the `s`-th iterate at `R` on the residue `j`, read at
`1`, tends to the mass `m(R, j)`. -/
theorem tendsto_eval_residuePart_treeIterate (hF : F.IsProbabilistic) (D : ℕ) (R : V)
    (j : ZMod D) :
    Filter.Tendsto (fun s => (residuePart D j (F.treeIterate s R)).eval 1) Filter.atTop
      (nhds (F.residueMass D R j)) := by
  have h (s : ℕ) : (residuePart D j (F.treeIterate s R)).eval 1 =
      ∑' n, (residuePart D j (F.treeIterate s R)).coeff n := by
    rw [eval_eq_sum_range, tsum_eq_sum
      (s := Finset.range ((residuePart D j (F.treeIterate s R)).natDegree + 1))]
    · simp
    · intro n hn
      exact coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hn; omega)
  simp_rw [h, coeff_residuePart]
  refine tendsto_tsum_of_dominated_convergence (summable_ite_treeCoeff hF D R j) (fun n => ?_)
    (Filter.Eventually.of_forall fun s n => ?_)
  · exact tendsto_atTop_of_eventually_const (i₀ := n) fun s hs => by
      rw [F.coeff_treeIterate_of_le hs]
  · split_ifs
    · rw [Real.norm_of_nonneg (F.coeff_treeIterate_nonneg s R n)]
      exact F.coeff_treeIterate_le_treeCoeff s n R
    · simp

/-- **The masses solve the split system**: for a probabilistic system `m(R, j)` is the sum, over the
monomials `k` of `R` and the residues `α` at its slots with `1 + Σ_z α z = j`, of
`c_k Π_z m(S_z, α z)`. -/
theorem residueMass_eq_sum [DecidableEq V] (hF : F.IsProbabilistic) (D : ℕ) [NeZero D] (R : V)
    (j : ZMod D) :
    F.residueMass D R j = ∑ k, F.coeff R k *
      ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j, ∏ z, F.residueMass D z.1 (α z) := by
  have h1 := (tendsto_eval_residuePart_treeIterate hF D R j).comp (Filter.tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h1 (Filter.Tendsto.congr (fun s => ?_)
    (tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun α _ => tendsto_finsetProd _
      fun z _ => tendsto_eval_residuePart_treeIterate hF D z.1 (α z)).const_mul _))
  simp [residuePart_treeIterate_succ, eval_finsetSum, eval_prod]

/-! ### The residue copy -/

variable (F)

open scoped Classical in
/-- The **residue copy** of `𝔉` at the modulus `D ≥ 1`, a system on `V × ZMod D`. A monomial of
`(R, j)` is `none` (the dummy), or a monomial `k` of `R` with a residue `α z` at every slot such
that `1 + Σ_z α z = j`; the latter has coefficient `c_k Π_z m(S_z, α z) / m(R, j)`, `S_z` the
variable of the slot `z`, and its exponent at `(S, i)` is the number of slots of variable `S` and
residue `i`. The dummy has all exponents zero; its coefficient is `1` where `m(R, j) = 0` and `0`
elsewhere. At `m(R, j) = 0` the other coefficients are `x / 0 = 0`. -/
def residueCopy (D : ℕ) [NeZero D] : MonotonePolySystem.{u, max u v} (V × ZMod D) where
  Monomial x := Option {a : Σ k : F.Monomial x.1, (F.Slot x.1 k → ZMod D) // 1 + ∑ z, a.2 z = x.2}
  monomialFintype _ := inferInstance
  coeff x
    | none => if F.residueMass D x.1 x.2 = 0 then 1 else 0
    | some a => F.coeff x.1 a.1.1 * (∏ z, F.residueMass D z.1 (a.1.2 z)) /
        F.residueMass D x.1 x.2
  coeff_nonneg x
    | none => by dsimp only; split_ifs <;> norm_num
    | some a => div_nonneg (mul_nonneg (F.coeff_nonneg _ _)
        (Finset.prod_nonneg fun z _ => F.residueMass_nonneg D z.1 _)) (F.residueMass_nonneg D _ _)
  exponent x
    | none => fun _ => 0
    | some a => fun y => ∑ z, if (z.1, a.1.2 z) = y then 1 else 0

variable (D : ℕ) [NeZero D]

/-- The coefficient of the dummy monomial. -/
theorem coeff_residueCopy_none (x : V × ZMod D) :
    (F.residueCopy D).coeff x none = if F.residueMass D x.1 x.2 = 0 then 1 else 0 := by
  simp only [residueCopy]

/-- The coefficient of the monomial `k` with the residues `α`. -/
theorem coeff_residueCopy_some (R : V) (k : F.Monomial R) (α : F.Slot R k → ZMod D) (j : ZMod D)
    (h : 1 + ∑ z, α z = j) :
    (F.residueCopy D).coeff (R, j) (some ⟨⟨k, α⟩, h⟩) =
      F.coeff R k * (∏ z, F.residueMass D z.1 (α z)) / F.residueMass D R j := rfl

/-- The exponents of the dummy are zero. -/
theorem exponent_residueCopy_none (x y : V × ZMod D) :
    (F.residueCopy D).exponent x none y = 0 := rfl

/-- A monomial `(k, α)` of the residue copy is the product of the variables `(S_z, α z)` over the
slots of `k`. -/
theorem prod_pow_exponent_residueCopy_some {A : Type*} [CommMonoid A] (R : V)
    (k : F.Monomial R) (α : F.Slot R k → ZMod D) (j : ZMod D) (h : 1 + ∑ z, α z = j)
    (y : V × ZMod D → A) :
    ∏ x, y x ^ (F.residueCopy D).exponent (R, j) (some ⟨⟨k, α⟩, h⟩) x = ∏ z, y (z.1, α z) := by
  classical
  simp only [residueCopy, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp [pow_ite, Finset.prod_ite_eq]

/-- The monomial `(k, α)` of the residue copy contains `(S, i)` exactly when some slot of `k` has
variable `S` and residue `i`. -/
theorem exponent_residueCopy_some_pos_iff (R : V) (k : F.Monomial R) (α : F.Slot R k → ZMod D)
    (j : ZMod D) (h : 1 + ∑ z, α z = j) (S : V) (i : ZMod D) :
    0 < (F.residueCopy D).exponent (R, j) (some ⟨⟨k, α⟩, h⟩) (S, i) ↔
      ∃ z : F.Slot R k, z.1 = S ∧ α z = i := by
  classical
  simp only [residueCopy, Finset.sum_pos_iff, Finset.mem_univ, true_and, Prod.mk.injEq]
  refine exists_congr fun z => ?_
  split_ifs with h <;> simp [h]

/-- The dummy monomial of the residue copy is the empty product. -/
theorem prod_pow_exponent_residueCopy_none {A : Type*} [CommMonoid A] (x : V × ZMod D)
    (y : V × ZMod D → A) : ∏ w, y w ^ (F.residueCopy D).exponent x none w = 1 :=
  Finset.prod_eq_one fun w _ => by rw [exponent_residueCopy_none, pow_zero]

/-- A sum over `Option` of the pairs of a monomial `k` of `R` and residues `α` at its slots with
`1 + Σ_z α z = j` is the term at `none` plus the sum over the pairs. -/
theorem sum_option_slot_residue [DecidableEq V] {A : Type*} [AddCommMonoid A]
    {F : MonotonePolySystem.{u, v} V} (D : ℕ) [NeZero D] (R : V) (j : ZMod D)
    [ι : Fintype (Option {a : Σ k : F.Monomial R, (F.Slot R k → ZMod D) // 1 + ∑ z, a.2 z = j})]
    (ψ : Option {a : Σ k : F.Monomial R, (F.Slot R k → ZMod D) // 1 + ∑ z, a.2 z = j} → A)
    (g : ∀ k : F.Monomial R, (F.Slot R k → ZMod D) → A)
    (hψ : ∀ k α (h : 1 + ∑ z, α z = j), ψ (some ⟨⟨k, α⟩, h⟩) = g k α) :
    ∑ κ, ψ κ = ψ none + ∑ k, ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j, g k α := by
  have h1 : ∑ a : {a : Σ k : F.Monomial R, (F.Slot R k → ZMod D) // 1 + ∑ z, a.2 z = j},
      g a.1.1 a.1.2 = ∑ a : Σ k : F.Monomial R, (F.Slot R k → ZMod D) with 1 + ∑ z, a.2 z = j,
        g a.1 a.2 :=
    (Finset.sum_subtype _ (fun a => by simp)
      fun a : Σ k : F.Monomial R, (F.Slot R k → ZMod D) => g a.1 a.2).symm
  rw [Subsingleton.elim ι instFintypeOption, Fintype.sum_option,
    Finset.sum_congr rfl fun a _ => hψ a.1.1 a.1.2 a.2, h1, Finset.sum_filter, Fintype.sum_sigma]
  simp_rw [Finset.sum_filter]

/-- A sum over the monomials of the residue copy at `(R, j)` is the term of the dummy plus the sum
over the monomials `k` of `R` and the residues `α` at its slots with `1 + Σ_z α z = j`. -/
theorem sum_monomial_residueCopy_eq_none_add [DecidableEq V] {A : Type*} [AddCommMonoid A] (R : V)
    (j : ZMod D) (φ : (F.residueCopy D).Monomial (R, j) → A)
    (g : ∀ k : F.Monomial R, (F.Slot R k → ZMod D) → A)
    (hg : ∀ k α (h : 1 + ∑ z, α z = j), φ (some ⟨⟨k, α⟩, h⟩) = g k α) :
    ∑ κ, φ κ = φ none + ∑ k, ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j, g k α := by
  exact sum_option_slot_residue (ι := (F.residueCopy D).monomialFintype (R, j)) D R j φ g hg

/-- The right-hand sides of the residue copy at a real point, expanded over the monomials of `𝔉` and
the residues at their slots. -/
theorem evalReal_residueCopy [DecidableEq V] (y : V × ZMod D → ℝ) (R : V) (j : ZMod D) :
    (F.residueCopy D).evalReal y (R, j) = (if F.residueMass D R j = 0 then 1 else 0) +
      (∑ k, F.coeff R k * ∑ α : F.Slot R k → ZMod D with 1 + ∑ z, α z = j,
        ∏ z, F.residueMass D z.1 (α z) * y (z.1, α z)) / F.residueMass D R j := by
  rw [evalReal, F.sum_monomial_residueCopy_eq_none_add D R j _ (fun k α => F.coeff R k *
    (∏ z, F.residueMass D z.1 (α z) * y (z.1, α z)) / F.residueMass D R j) fun k α h => ?_]
  · rw [coeff_residueCopy_none, prod_pow_exponent_residueCopy_none, mul_one]
    simp_rw [Finset.mul_sum, Finset.sum_div]
  · rw [coeff_residueCopy_some, prod_pow_exponent_residueCopy_some, Finset.prod_mul_distrib]
    ring

/-! ### The coefficients of the residue copy -/

variable {F} (hF : F.IsProbabilistic)
include hF

/-- **Every Picard step splits**: for a probabilistic system the `s`-th iterate of the residue copy
at `(R, j)`, times the mass, is the part of the `s`-th iterate of `𝔉` at `R` on the residue `j`. -/
theorem C_residueMass_mul_treeIterate_residueCopy (s : ℕ) (R : V) (j : ZMod D) :
    C (F.residueMass D R j) * (F.residueCopy D).treeIterate s (R, j) =
      residuePart D j (F.treeIterate s R) := by
  classical
  induction s generalizing R j with
  | zero => simp
  | succ s ih =>
    by_cases hm : F.residueMass D R j = 0
    · rw [hm, map_zero, zero_mul]
      refine Polynomial.ext fun n => ?_
      rw [coeff_zero, coeff_residuePart]
      split_ifs with hn
      · refine le_antisymm (F.coeff_treeIterate_nonneg _ R n)
          ((F.coeff_treeIterate_le_treeCoeff _ n R).trans (not_lt.1 fun hp => ?_))
        exact ((residueMass_pos_iff hF).2 ⟨n, hp, hn⟩).ne' hm
      · rfl
    · rw [residuePart_treeIterate_succ, treeIterate_succ,
        F.sum_monomial_residueCopy_eq_none_add D R j _ (fun k α =>
          C (F.coeff R k * (∏ z, F.residueMass D z.1 (α z)) / F.residueMass D R j) *
          ∏ z, (F.residueCopy D).treeIterate s (z.1, α z)) fun k α h => by
            rw [coeff_residueCopy_some, prod_pow_exponent_residueCopy_some],
        coeff_residueCopy_none, if_neg hm, map_zero, zero_mul, zero_add, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [← ih, Finset.prod_mul_distrib]
      rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hm, C_mul, map_prod, mul_assoc]

/-- **The coefficients of the residue copy**: for a probabilistic system `m(R, j)` times the `n`-th
coefficient of the residue copy at `(R, j)` is the `n`-th coefficient of `𝔉` at `R` if
`n ≡ j (mod D)`, and zero otherwise. -/
theorem residueMass_mul_treeCoeff_residueCopy (R : V) (j : ZMod D) (n : ℕ) :
    F.residueMass D R j * (F.residueCopy D).treeCoeff (R, j) n =
      if (n : ZMod D) = j then F.treeCoeff R n else 0 := by
  rw [treeCoeff, ← coeff_C_mul, C_residueMass_mul_treeIterate_residueCopy D hF, coeff_residuePart,
    treeCoeff]

/-- For a probabilistic system, where `j` occurs at `R`, the coefficients of the residue copy are
those of `𝔉` on the residue, divided by the mass. -/
theorem treeCoeff_residueCopy_of_residueMass_pos {R : V} {j : ZMod D} (h : 0 < F.residueMass D R j)
    (n : ℕ) :
    (F.residueCopy D).treeCoeff (R, j) n =
      if (n : ZMod D) = j then F.treeCoeff R n / F.residueMass D R j else 0 := by
  have h1 := residueMass_mul_treeCoeff_residueCopy D hF R j n
  rw [← mul_right_inj' h.ne', h1]
  split_ifs
  · field_simp
  · simp

omit hF in
/-- Where `j` does not occur at `R`, the residue copy has the one size `1` at `(R, j)`. -/
theorem treeCoeff_residueCopy_of_residueMass_eq_zero {R : V} {j : ZMod D}
    (h : F.residueMass D R j = 0)
    (n : ℕ) : (F.residueCopy D).treeCoeff (R, j) n = if n = 1 then 1 else 0 := by
  classical
  rw [treeCoeff, treeIterate_succ, F.sum_monomial_residueCopy_eq_none_add D R j _ (fun _ _ => 0)
    fun k α h' => by rw [coeff_residueCopy_some, h, div_zero, map_zero, zero_mul],
    coeff_residueCopy_none, if_pos h, prod_pow_exponent_residueCopy_none]
  simp [coeff_X, eq_comm]

/-- For a probabilistic system, where `j` occurs at `R`, the sizes of the residue copy at `(R, j)`
are the sizes of `R` that are `≡ j (mod D)`. -/
theorem mem_sizes_residueCopy_iff {R : V} {j : ZMod D} (h : 0 < F.residueMass D R j) {n : ℕ} :
    n ∈ (F.residueCopy D).sizes (R, j) ↔ n ∈ F.sizes R ∧ (n : ZMod D) = j := by
  rw [mem_sizes, mem_sizes, treeCoeff_residueCopy_of_residueMass_pos D hF h]
  split_ifs with hn
  · simp [hn, div_pos_iff_of_pos_right h]
  · simp [hn]

/-- The residue copy of a probabilistic system is probabilistic. -/
theorem isProbabilistic_residueCopy : (F.residueCopy D).IsProbabilistic := by
  classical
  funext ⟨R, j⟩
  rw [evalReal_residueCopy]
  simp only [Pi.one_apply, mul_one]
  rw [← residueMass_eq_sum hF]
  split_ifs with h
  · simp [h]
  · rw [zero_add, div_self h]

/-- **The residue copy finishes with probability one**, for every probabilistic system and every
modulus `D ≥ 1`. -/
theorem leastSolution_residueCopy : (F.residueCopy D).leastSolution = 1 := by
  funext ⟨R, j⟩
  have h := tsum_treeCoeff_eq_extinctionProb (isProbabilistic_residueCopy D hF) (R, j)
  rw [extinctionProb] at h
  rw [Pi.one_apply, ← ENNReal.toReal_eq_one_iff, ← h]
  by_cases hm : F.residueMass D R j = 0
  · simp_rw [treeCoeff_residueCopy_of_residueMass_eq_zero D hm]
    exact tsum_ite_eq 1 _
  · refine mul_left_cancel₀ hm ?_
    rw [← tsum_mul_left, mul_one]
    simp_rw [residueMass_mul_treeCoeff_residueCopy D hF]
    rfl

/-! ### Residues that occur and residues that do not -/

omit hF in
/-- Where `j` occurs at `R`, the monomials of positive coefficient at `(R, j)` are the `(k, α)` with
`c_k > 0` and every residue `α z` occurring at `S_z`. -/
theorem coeff_residueCopy_pos_iff_of_residueMass_pos {R : V} {j : ZMod D}
    (h : 0 < F.residueMass D R j)
    (κ : (F.residueCopy D).Monomial (R, j)) :
    0 < (F.residueCopy D).coeff (R, j) κ ↔
      ∃ (k : F.Monomial R) (α : F.Slot R k → ZMod D) (hα : 1 + ∑ z, α z = j),
        κ = some ⟨⟨k, α⟩, hα⟩ ∧ 0 < F.coeff R k ∧ ∀ z, 0 < F.residueMass D z.1 (α z) := by
  rcases κ with _ | ⟨⟨k, α⟩, hα⟩
  · rw [coeff_residueCopy_none, if_neg h.ne']
    simp
  · have hp : 0 ≤ ∏ z, F.residueMass D z.1 (α z) :=
      Finset.prod_nonneg fun z _ => F.residueMass_nonneg D z.1 _
    rw [coeff_residueCopy_some, div_pos_iff_of_pos_right h]
    constructor
    · intro h1
      refine ⟨k, α, hα, rfl, pos_of_mul_pos_left h1 hp, fun z => ?_⟩
      refine lt_of_le_of_ne (F.residueMass_nonneg D z.1 _) fun h0 => h1.ne' ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ z) h0.symm, mul_zero]
    · rintro ⟨k', α', hα', he, hk, hm⟩
      cases he
      exact mul_pos hk (Finset.prod_pos fun z _ => hm z)

/-- For a probabilistic system, if `c_k > 0` and every residue `α z` occurs at `S_z`, the residue
`1 + Σ_z α z` occurs at `R`. -/
theorem residueMass_pos_of_forall_slot {R : V} {k : F.Monomial R} (hk : 0 < F.coeff R k)
    (α : F.Slot R k → ZMod D) (hα : ∀ z, 0 < F.residueMass D z.1 (α z)) :
    0 < F.residueMass D R (1 + ∑ z, α z) := by
  classical
  have h0 (k' : F.Monomial R) (β : F.Slot R k' → ZMod D) :
      0 ≤ ∏ z, F.residueMass D z.1 (β z) :=
    Finset.prod_nonneg fun z _ => F.residueMass_nonneg D z.1 _
  rw [residueMass_eq_sum hF]
  refine Finset.sum_pos' (fun k' _ => mul_nonneg (F.coeff_nonneg R k')
    (Finset.sum_nonneg fun β _ => h0 k' β)) ⟨k, Finset.mem_univ k, mul_pos hk ?_⟩
  exact Finset.sum_pos' (fun β _ => h0 k β)
    ⟨α, by simp, Finset.prod_pos fun z _ => hα z⟩

omit hF in
/-- Where `j` does not occur at `R`, the only monomial of positive coefficient at `(R, j)` is the
dummy. -/
theorem coeff_residueCopy_pos_iff_of_residueMass_eq_zero {R : V} {j : ZMod D}
    (h : F.residueMass D R j = 0)
    (κ : (F.residueCopy D).Monomial (R, j)) :
    0 < (F.residueCopy D).coeff (R, j) κ ↔ κ = none := by
  rcases κ with _ | ⟨⟨k, α⟩, hα⟩
  · rw [coeff_residueCopy_none, if_pos h]
    exact iff_of_true one_pos rfl
  · rw [coeff_residueCopy_some, h, div_zero]
    exact iff_of_false (lt_irrefl 0) (Option.some_ne_none _)

/-- **The positive entries of the mean matrix of the residue copy.** For a probabilistic system the
entry from `(R, j)` to `(S, i)` is positive exactly when some monomial `k` of `R` with `c_k > 0` and
residues `α` at its slots, each `α z` occurring at `S_z` and `1 + Σ_z α z = j`, has a slot of
variable `S` and residue `i`. -/
theorem meanMatrix_residueCopy_pos_iff {R S : V} {j i : ZMod D} :
    0 < (F.residueCopy D).meanMatrix (R, j) (S, i) ↔
      ∃ (k : F.Monomial R) (α : F.Slot R k → ZMod D), 0 < F.coeff R k ∧
        (∀ z, 0 < F.residueMass D z.1 (α z)) ∧ 1 + ∑ z, α z = j ∧
          ∃ z : F.Slot R k, z.1 = S ∧ α z = i := by
  rw [meanMatrix_pos_iff]
  constructor
  · rintro ⟨κ, hκ, he⟩
    by_cases hm : F.residueMass D R j = 0
    · rw [(coeff_residueCopy_pos_iff_of_residueMass_eq_zero D hm κ).1 hκ,
        exponent_residueCopy_none] at he
      exact absurd he (lt_irrefl 0)
    · obtain ⟨k, α, hα, rfl, hk, hz⟩ := (coeff_residueCopy_pos_iff_of_residueMass_pos D
        ((F.residueMass_nonneg D R j).lt_of_ne' hm) κ).1 hκ
      exact ⟨k, α, hk, hz, hα, (F.exponent_residueCopy_some_pos_iff D R k α j hα S i).1 he⟩
  · rintro ⟨k, α, hk, hz, hα, hs⟩
    have hm : 0 < F.residueMass D R j := hα ▸ residueMass_pos_of_forall_slot D hF hk α hz
    exact ⟨some ⟨⟨k, α⟩, hα⟩, (coeff_residueCopy_pos_iff_of_residueMass_pos D hm _).2
      ⟨k, α, hα, rfl, hk, hz⟩, (F.exponent_residueCopy_some_pos_iff D R k α j hα S i).2 hs⟩

omit hF in
/-- Where the residue does not occur, the row of the pair in the mean matrix of the residue copy is
zero. -/
theorem meanMatrix_residueCopy_of_residueMass_eq_zero_left {x : V × ZMod D}
    (h : F.residueMass D x.1 x.2 = 0)
    (y : V × ZMod D) : (F.residueCopy D).meanMatrix x y = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) ((F.residueCopy D).meanMatrix_nonneg x y)
  obtain ⟨κ, hκ, he⟩ := ((F.residueCopy D).meanMatrix_pos_iff x y).1 hp
  rw [(coeff_residueCopy_pos_iff_of_residueMass_eq_zero D h κ).1 hκ,
    exponent_residueCopy_none] at he
  exact absurd he (lt_irrefl 0)

omit hF in
/-- Where the residue does not occur, the column of the pair in the mean matrix of the residue copy
is zero. -/
theorem meanMatrix_residueCopy_of_residueMass_eq_zero_right {y : V × ZMod D}
    (h : F.residueMass D y.1 y.2 = 0)
    (x : V × ZMod D) : (F.residueCopy D).meanMatrix x y = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) ((F.residueCopy D).meanMatrix_nonneg x y)
  have hx : F.residueMass D x.1 x.2 ≠ 0 := fun h0 =>
    hp.ne' (meanMatrix_residueCopy_of_residueMass_eq_zero_left D h0 y)
  obtain ⟨κ, hκ, he⟩ := ((F.residueCopy D).meanMatrix_pos_iff x y).1 hp
  obtain ⟨k, α, hα, rfl, _, hz⟩ := (coeff_residueCopy_pos_iff_of_residueMass_pos D
    ((F.residueMass_nonneg D x.1 x.2).lt_of_ne' hx) κ).1 hκ
  obtain ⟨z, h1, h2⟩ := (F.exponent_residueCopy_some_pos_iff D x.1 k α x.2 hα y.1 y.2).1 he
  exact (hz z).ne' (by rw [h1, h2, h])

variable [DecidableEq V]

omit hF in
/-- At two pairs joined by a nonempty path of the residue copy the residues occur: a pair whose
residue does not occur reaches nothing and is reached by nothing. -/
theorem residueMass_pos_of_reachable {x y : V × ZMod D}
    (h : Reachable (F.residueCopy D).meanMatrix x y) :
    0 < F.residueMass D x.1 x.2 ∧ 0 < F.residueMass D y.1 y.2 := by
  obtain ⟨k, hk, hp⟩ := h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · refine (F.residueMass_nonneg D x.1 x.2).lt_of_ne' fun h0 => hp.ne' ?_
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun w _ => by
      rw [meanMatrix_residueCopy_of_residueMass_eq_zero_left D h0 w, zero_mul]
  · refine (F.residueMass_nonneg D y.1 y.2).lt_of_ne' fun h0 => hp.ne' ?_
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun w _ => by
      rw [meanMatrix_residueCopy_of_residueMass_eq_zero_right D h0 w, mul_zero]

omit hF in
/-- At every pair of a class of the residue copy the residue occurs. -/
theorem residueMass_pos_of_mem_isClass {E : Set (V × ZMod D)}
    (hE : IsClass (F.residueCopy D).meanMatrix E) {x : V × ZMod D} (hx : x ∈ E) :
    0 < F.residueMass D x.1 x.2 :=
  (residueMass_pos_of_reachable D (hE.connected x hx x hx)).1

end MonotonePolySystem
