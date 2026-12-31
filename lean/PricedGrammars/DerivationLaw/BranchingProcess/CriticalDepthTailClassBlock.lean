/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailPerturbedOrbit
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The block system of a class

For a monotone polynomial system `𝔉` on `V` and a set `C` of its variables, the **block system**
`𝔉̂(s_C) = 𝔉_C(s_C, 𝟙)` is a monotone polynomial system on the subtype `C`: it keeps the monomials
of the rules of `C`, with the variables outside `C` set to one.

## Main results

* `DepthTail.restrictSystem` — the block system, as a `MonotonePolySystem` on `↥C`.
* `DepthTail.tendsto_class_of_below` — the depth tail of an irreducible critical class block, driven
  from below by a geometrically small tail, tends to `v / B`, for a probabilistic `𝔉` and a block
  with a monomial of positive coefficient and degree at least two in the class variables.
* `DepthTail.restrictSystem_meanMatrix`, `restrictSystem_isProbabilistic` — its mean matrix is the
  submatrix of the mean matrix; it is probabilistic when `𝔉` is.
* `PricedGrammars.DepthTail.restrictSystem_meanMatrix_mulVec_eq_smul` — an eigenvector relation on
  the rows of a set of types, for a vector vanishing off the set, holds for the system restricted to
  the set.
* `DepthTail.evalReal_le_add` — the tangent bound `𝔉(a) ≤ 𝔉(b) + 𝔉′(𝟙)(a − b)` for `0 ≤ b ≤ a ≤ 𝟙`.
* `DepthTail.complementLike_of_probabilistic` — the complement map of a probabilistic system, with
  its mean matrix, is `ComplementLike` when that matrix has a positive right fixed vector.

## Modeling decisions

* The block system is read in real arithmetic only (`evalReal`), as in the Kolmogorov estimate.
* The variables of the system outside `C` are filled with `1` by `extendOne`.

## Scope

General mathematics on `MonotonePolySystem`; no grammar appears.

## Tags

class block, critical branching, polynomial system, complement map
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable {V : Type*} [Fintype V]

/-- The **block system** of `C`: the monomials of the rules of `C`, with the variables outside `C`
read as `1`. -/
def restrictSystem (F : MonotonePolySystem V) (C : Set V) : MonotonePolySystem C where
  Monomial R := F.Monomial R
  monomialFintype R := F.monomialFintype R
  coeff R k := F.coeff R k
  coeff_nonneg R k := F.coeff_nonneg R k
  exponent R k S := F.exponent R k S

open scoped Classical in
/-- Extend a point of `C` by `1` off `C`. -/
def extendOne (C : Set V) (y : C → ℝ) : V → ℝ := fun S => if h : S ∈ C then y ⟨S, h⟩ else 1

variable (F : MonotonePolySystem V) (C : Set V)

open scoped Classical in
omit [Fintype V] in
theorem extendOne_mem (y : C → ℝ) (S : C) : extendOne C y S = y S := by
  simp [extendOne]

open scoped Classical in
omit [Fintype V] in
theorem extendOne_notMem (y : C → ℝ) {S : V} (h : S ∉ C) : extendOne C y S = 1 := by
  simp [extendOne, h]

omit [Fintype V] in
/-- **The mean matrix of the block system** is the principal submatrix on `C` of the mean matrix of
the system `𝔉`. -/
theorem restrictSystem_meanMatrix :
    (restrictSystem F C).meanMatrix =
      F.meanMatrix.submatrix (fun x : C => (x : V)) fun x : C => (x : V) := by
  ext R S
  rfl

open scoped Classical in
/-- **The block system of a probabilistic system is probabilistic**: if `𝔉(𝟙) = 𝟙`, then the block
system on `C` also maps `𝟙` to `𝟙`. -/
theorem restrictSystem_isProbabilistic (hF : F.IsProbabilistic) :
    (restrictSystem F C).IsProbabilistic := by
  rw [isProbabilistic_iff] at hF ⊢
  intro R
  exact hF R

open scoped Classical in
theorem restrictSystem_evalReal (y : C → ℝ) (R : C) :
    (restrictSystem F C).evalReal y R = F.evalReal (extendOne C y) R := by
  unfold evalReal
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h1 : ∏ S : V, extendOne C y S ^ F.exponent R k S =
      ∏ S ∈ Finset.univ.filter (· ∈ C), extendOne C y S ^ F.exponent R k S :=
    (Finset.prod_subset (Finset.filter_subset _ _) fun S _ hS => by
      rw [extendOne_notMem C y (by simpa using hS), one_pow]).symm
  rw [h1, Finset.prod_subtype (Finset.univ.filter (· ∈ C)) (p := fun x => x ∈ C) (fun x => by simp)]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [extendOne_mem]
  rfl

theorem mulVec_apply_eq (w : V → ℝ) (R : V) :
    (F.meanMatrix *ᵥ w) R = ∑ k, F.coeff R k * ∑ S, (F.exponent R k S : ℝ) * w S := by
  simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => by ring

/-- **The tangent bound** (convexity in every variable): for a monotone polynomial system `𝔉` with
mean matrix `𝔉′(𝟙)` and `0 ≤ b ≤ a ≤ 𝟙`, `𝔉(a) ≤ 𝔉(b) + 𝔉′(𝟙)(a − b)`. -/
theorem evalReal_le_add {a b : V → ℝ} (hb : ∀ S, 0 ≤ b S) (hba : ∀ S, b S ≤ a S)
    (ha : ∀ S, a S ≤ 1) (R : V) :
    F.evalReal a R ≤ F.evalReal b R + (F.meanMatrix *ᵥ (a - b)) R := by
  rw [mulVec_apply_eq, evalReal, evalReal, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := Finset.prod_pow_sub_prod_pow_le hb hba ha (F.exponent R k)
  have h2 := mul_le_mul_of_nonneg_left h (F.coeff_nonneg R k)
  simp only [Pi.sub_apply]
  nlinarith [h2]

section Complement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F' : MonotonePolySystem ι)

omit [Fintype ι] [DecidableEq ι] in
theorem Icc_nonneg_apply {y : ι → ℝ} (hy : y ∈ Set.Icc (0 : ι → ℝ) 1) (S : ι) : 0 ≤ y S := by
  exact hy.1 S

omit [Fintype ι] [DecidableEq ι] in
theorem Icc_le_one_apply {y : ι → ℝ} (hy : y ∈ Set.Icc (0 : ι → ℝ) 1) (S : ι) : y S ≤ 1 := by
  exact hy.2 S

theorem pow_mulVec_eq_of_mulVec_eq {v : ι → ℝ} (hvm : F'.meanMatrix *ᵥ v = v) (k : ℕ) :
    F'.meanMatrix ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hvm]

theorem sum_pow_le_of_mulVec_eq {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvm : F'.meanMatrix *ᵥ v = v) :
    ∃ c : ℝ, ∀ (k : ℕ) (i : ι), ∑ j, (F'.meanMatrix ^ k) i j ≤ c := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun k i => (hι.false i).elim⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  refine ⟨(∑ j, v j) / v i₀, fun k i => ?_⟩
  have hnn : ∀ j, 0 ≤ (F'.meanMatrix ^ k) i j := fun j =>
    Matrix.pow_apply_nonneg F'.meanMatrix_nonneg k i j
  have h1 : v i₀ * ∑ j, (F'.meanMatrix ^ k) i j ≤ v i := by
    have h := pow_mulVec_eq_of_mulVec_eq F' hvm k
    have := congrFun h i
    rw [Matrix.mulVec, dotProduct] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hnn j)
  have h2 : v i ≤ ∑ j, v j :=
    Finset.single_le_sum (f := v) (fun j _ => (hv j).le) (Finset.mem_univ i)
  rw [le_div_iff₀ (hv i₀)]
  nlinarith

open scoped Classical in
/-- **The complement map of a probabilistic system is `ComplementLike`** for its mean matrix when
the mean matrix has a positive right fixed vector. -/
theorem complementLike_of_probabilistic (hF : F'.IsProbabilistic) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hvm : F'.meanMatrix *ᵥ v = v) :
    ComplementLike (fun y => 1 - F'.evalReal (1 - y)) F'.meanMatrix where
  mapsTo y hy := by
    have h0 : ∀ S, 0 ≤ (1 - y) S := fun S => by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [Icc_le_one_apply hy S]
    have h1 : ∀ S, (1 - y) S ≤ 1 := fun S => by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [Icc_nonneg_apply hy S]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := F'.evalReal_le_one hF h0 h1 i
      simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply]
      linarith
    · have := F'.evalReal_nonneg h0 i
      simp only [Pi.sub_apply, Pi.one_apply]
      linarith
  mono y hy y' hy' hyy' := by
    intro i
    have := F'.evalReal_le_evalReal (y := 1 - y') (y' := 1 - y)
      (fun S => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [Icc_le_one_apply hy' S])
      (fun S => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hyy' S]) i
    simp only [Pi.sub_apply, Pi.one_apply]
    linarith
  lip y hy e he hye := by
    intro i
    have := evalReal_le_add F' (a := 1 - y) (b := 1 - (y + e))
      (fun S => by
        simp only [Pi.sub_apply, Pi.one_apply, Pi.add_apply]
        linarith [(show y S + e S ≤ 1 from Icc_le_one_apply hye S)])
      (fun S => by simp only [Pi.sub_apply, Pi.add_apply]; have h : 0 ≤ e S := he S; linarith)
      (fun S => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [Icc_nonneg_apply hy S]) i
    have e1 : (1 - y) - (1 - (y + e)) = e := by ext S; simp
    rw [e1] at this
    simp only [Pi.sub_apply, Pi.one_apply, Pi.add_apply] at this ⊢
    linarith
  nonneg i j := F'.meanMatrix_nonneg i j
  bdd := sum_pow_le_of_mulVec_eq F' hv hvm

omit [DecidableEq ι] in
theorem iterate_complement_one (N : ℕ) :
    (fun y : ι → ℝ => 1 - F'.evalReal (1 - y))^[N] 1 = 1 - (F'.evalReal)^[N] 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext R
    simp

end Complement

section Orbit

variable (F : MonotonePolySystem V) (C : Set V)

theorem mulVec_nonneg_of_nonneg {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (R : V) :
    0 ≤ (F.meanMatrix *ᵥ w) R :=
  Finset.sum_nonneg fun S _ => mul_nonneg (F.meanMatrix_nonneg R S) (hw S)

open scoped Classical in
/-- **The depth tail of a class block, driven from below.** Let `𝔉` be probabilistic and `C` a set
of rules whose block system is irreducible and critical (Perron vectors `u, v` of the block,
`u ⬝ v = 1`) with a monomial of positive coefficient and degree at least two in the class variables.
If the rules referenced from `C` outside `C` have a geometrically small depth tail, then
`n (𝟙 − 𝔉^n(0))` restricted to `C` tends to `v / B`, `B = ½ u ⬝ 𝔉̂″(𝟙)[v, v]`. -/
theorem tendsto_class_of_below (hF : F.IsProbabilistic)
    (hirr : (restrictSystem F C).meanMatrix.IsIrreducible)
    {u v : C → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* (restrictSystem F C).meanMatrix = u)
    (hvm : (restrictSystem F C).meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ (R : C) (k : (restrictSystem F C).Monomial R), 0 < (restrictSystem F C).coeff R k ∧
      2 ≤ ∑ S, (restrictSystem F C).exponent R k S)
    {K r : ℝ} (hK : 0 ≤ K) (hr0 : 0 < r) (hr1 : r < 1)
    (hbelow : ∀ (n : ℕ) (R : C) (S : V), S ∉ C → F.meanMatrix R S ≠ 0 →
      1 - (F.evalReal)^[n] 0 S ≤ K * r ^ n) :
    Tendsto (fun n : ℕ => (n : ℝ) • (fun R : C => 1 - (F.evalReal)^[n] 0 R)) atTop
      (𝓝 (((u ⬝ᵥ (restrictSystem F C).hessianOne v) / 2)⁻¹ • v)) := by
  classical
  set F' := restrictSystem F C with hF'
  have hF'p : F'.IsProbabilistic := restrictSystem_isProbabilistic F C hF
  have hCL := complementLike_of_probabilistic F' hF'p hv hvm
  have hKol := F'.tendsto_mul_one_sub_iterate_evalReal hF'p hirr hu hv hum hvm huv hnl
  have hKol' : Tendsto (fun N : ℕ => (N : ℝ) • (fun y : C → ℝ => 1 - F'.evalReal (1 - y))^[N] 1)
      atTop (𝓝 (((u ⬝ᵥ F'.hessianOne v) / 2)⁻¹ • v)) := by
    simpa only [iterate_complement_one F'] using hKol
  set z : ℕ → V → ℝ := fun n => (F.evalReal)^[n] 0 with hz
  have hz0 : ∀ n S, 0 ≤ z n S := fun n S => F.iterate_evalReal_nonneg n S
  have hz1 : ∀ n S, z n S ≤ 1 := fun n S => F.iterate_evalReal_le_one hF n S
  set a : ℕ → V → ℝ := fun n => extendOne C (fun S : C => z n S) with ha
  have ha1 : ∀ n S, a n S ≤ 1 := fun n S => by
    by_cases h : S ∈ C
    · simp only [ha, extendOne, dif_pos h]; exact hz1 n S
    · simp [ha, extendOne, h]
  have hba : ∀ n S, z n S ≤ a n S := fun n S => by
    by_cases h : S ∈ C
    · simp [ha, extendOne, dif_pos h]
    · simp only [ha, extendOne, dif_neg h]; exact hz1 n S
  have hstep : ∀ n, z (n + 1) = F.evalReal (z n) := fun n => by
    simp only [hz]; rw [Function.iterate_succ_apply']
  have hFa : ∀ n R, F'.evalReal (fun S : C => z n S) R = F.evalReal (a n) R := fun n R =>
    restrictSystem_evalReal F C _ R
  set Mtot : ℝ := ∑ R, ∑ S, F.meanMatrix R S with hMtot
  have hMtot0 : 0 ≤ Mtot := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun S _ =>
    F.meanMatrix_nonneg R S
  refine hCL.tendsto_mul_perturbed (y := fun n R => 1 - z n R)
    (ε := fun n R => (F.meanMatrix *ᵥ (a n - z n)) R) (K := Mtot * K) (r := r) (j := 0) hKol'
    ?_ ?_ ?_ ?_ (mul_nonneg hMtot0 hK) hr0 hr1 ?_ ?_
  · intro n
    exact ⟨fun R => by simp only [Pi.zero_apply]; linarith [hz1 n R],
      fun R => by simp only [Pi.one_apply]; linarith [hz0 n R]⟩
  · intro n R
    have h1 : (1 - F'.evalReal (1 - fun R : C => 1 - z n R)) R = 1 - F.evalReal (a n) R := by
      have : (1 - fun R : C => 1 - z n R) = fun S : C => z n S := by ext S; simp
      simp only [this, Pi.sub_apply, Pi.one_apply, hFa]
    rw [h1, hstep n]
    have := F.evalReal_le_evalReal (hz0 n) (hba n) R
    linarith
  · intro n R
    have h1 : (1 - F'.evalReal (1 - fun R : C => 1 - z n R)) R = 1 - F.evalReal (a n) R := by
      have : (1 - fun R : C => 1 - z n R) = fun S : C => z n S := by ext S; simp
      simp only [this, Pi.sub_apply, Pi.one_apply, hFa]
    simp only [Pi.add_apply, h1, hstep n]
    have := evalReal_le_add F (hz0 n) (hba n) (ha1 n) R
    linarith
  · intro n R
    exact mulVec_nonneg_of_nonneg F (fun S => by simp only [Pi.sub_apply]; linarith [hba n S]) R
  · intro n R
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ S, F.meanMatrix R S * (a n - z n) S ≤ F.meanMatrix R S * (K * r ^ n) := by
      intro S
      by_cases hS : S ∈ C
      · have : (a n - z n) S = 0 := by simp [ha, extendOne, hS, hz]
        rw [this, mul_zero]
        exact mul_nonneg (F.meanMatrix_nonneg R S) (mul_nonneg hK (pow_nonneg hr0.le _))
      · by_cases hM0 : F.meanMatrix R S = 0
        · rw [hM0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (F.meanMatrix_nonneg R S)
          have : (a n - z n) S = 1 - z n S := by simp [ha, extendOne, hS]
          rw [this]
          exact hbelow n R S hS hM0
    calc ∑ S, F.meanMatrix R S * (a n - z n) S
        ≤ ∑ S, F.meanMatrix R S * (K * r ^ n) := Finset.sum_le_sum fun S _ => hterm S
      _ = (∑ S, F.meanMatrix R S) * (K * r ^ n) := by rw [Finset.sum_mul]
      _ ≤ Mtot * (K * r ^ n) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK (pow_nonneg hr0.le _))
        exact Finset.single_le_sum (f := fun R => ∑ S, F.meanMatrix R S)
          (fun R _ => Finset.sum_nonneg fun S _ => F.meanMatrix_nonneg R S)
          (Finset.mem_univ (R : V))
      _ = Mtot * K * r ^ n := by ring
  · intro R
    simp [hz]

end Orbit

section Class

variable (F : MonotonePolySystem V) (C : Set V) [DecidableEq V]

open scoped Classical in
theorem isIrreducible_restrict (hcl : Matrix.IsClass F.meanMatrix C) :
    (restrictSystem F C).meanMatrix.IsIrreducible := by
  rw [restrictSystem_meanMatrix, Matrix.isIrreducible_iff_exists_pow_pos
    (A := F.meanMatrix.submatrix (fun x : C => (x : V)) fun x : C => (x : V))
    (fun a b => F.meanMatrix_nonneg (a : V) (b : V))]
  intro a b
  obtain ⟨k, hk, hkp⟩ := hcl.connected (a : V) a.2 (b : V) b.2
  exact ⟨k, hk, Matrix.IsClass.pow_pos_submatrix F.meanMatrix_nonneg hcl k a b hkp⟩

open scoped Classical in
omit [DecidableEq V] in
theorem vecMul_restrict {u : V → ℝ}
    (h : u ᵥ* Matrix.blockOn F.meanMatrix C = u) :
    (fun R : C => u R) ᵥ* (restrictSystem F C).meanMatrix = fun R : C => u R := by
  funext j
  have hj := congrFun h (j : V)
  rw [Matrix.vecMul, dotProduct] at hj
  rw [Matrix.vecMul, dotProduct]
  rw [Matrix.sum_eq_sum_subtype _ (fun v hv => by
    rw [Matrix.blockOn_of_notMem_left hv, mul_zero])] at hj
  rw [← hj]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.blockOn_of_mem c.2 j.2]
  rfl

open scoped Classical in
omit [DecidableEq V] in
/-- **The mean matrix of a restricted system on a vector supported in the restriction.** `F` is a
polynomial system with mean matrix `M`, `L` a set of types, and `v` a vector that vanishes off `L`
with `M v = ρ v` on the rows of `L`. Then the mean matrix of the system restricted to `L`
multiplies the restriction of `v` to `L` by `ρ`. -/
theorem restrictSystem_meanMatrix_mulVec_eq_smul {F : MonotonePolySystem V} {v : V → ℝ}
    {ρ : ℝ} {L : Set V} (hvL : ∀ S, S ∉ L → v S = 0)
    (hvm : ∀ R ∈ L, (F.meanMatrix *ᵥ v) R = ρ * v R) :
    ((restrictSystem F L).meanMatrix *ᵥ fun S : L => v S) = ρ • fun S : L => v S := by
  funext R
  rw [Pi.smul_apply, smul_eq_mul, ← hvm R R.2, restrictSystem_meanMatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Matrix.sum_eq_sum_subtype (fun S => F.meanMatrix R S * v S) (fun S hS => by
    rw [hvL S hS, mul_zero])).symm

open scoped Classical in
omit [DecidableEq V] in
theorem mulVec_restrict {v : V → ℝ} (hv : ∀ i, i ∉ C → v i = 0)
    (h : Matrix.blockOn F.meanMatrix C *ᵥ v = v) :
    (restrictSystem F C).meanMatrix *ᵥ (fun R : C => v R) = fun R : C => v R := by
  rw [restrictSystem_meanMatrix_mulVec_eq_smul (ρ := 1) hv fun R hR => ?_, one_smul]
  rw [one_mul, ← congrFun h R]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ C
  · beta_reduce
    rw [Matrix.blockOn_of_mem hR hj]
  · rw [hv j hj, mul_zero, mul_zero]

open scoped Classical in
omit [DecidableEq V] in
theorem dotProduct_restrict {u v : V → ℝ} (hu : ∀ i, i ∉ C → u i = 0) :
    (fun R : C => u R) ⬝ᵥ (fun R : C => v R) = u ⬝ᵥ v := by
  rw [dotProduct, dotProduct]
  exact (Matrix.sum_eq_sum_subtype (fun w => u w * v w)
    (fun w hw => by rw [hu w hw, zero_mul])).symm

open scoped Classical in
omit [DecidableEq V] in
theorem exists_two_le_restrict
    (h : ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    ∃ (R : C) (k : (restrictSystem F C).Monomial R), 0 < (restrictSystem F C).coeff R k ∧
      2 ≤ ∑ S, (restrictSystem F C).exponent R k S := by
  obtain ⟨R, hR, k, hk, h2⟩ := h
  refine ⟨⟨R, hR⟩, k, hk, ?_⟩
  rw [← Finset.sum_filter] at h2
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (p := fun x => x ∈ C)
    (fun x => by simp)] at h2
  exact h2

open scoped Classical in
omit [DecidableEq V] in
theorem hessianOne_restrict {v : V → ℝ} (hv : ∀ i, i ∉ C → v i = 0) (R : C) :
    (restrictSystem F C).hessianOne (fun S : C => v S) R = F.hessianOne v R := by
  unfold hessianOne
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ∑ S : V, (F.exponent R k S : ℝ) * v S = ∑ S : C, (F.exponent R k S : ℝ) * v S :=
    Matrix.sum_eq_sum_subtype _ (fun S hS => by rw [hv S hS, mul_zero])
  have e2 : ∑ S : V, (F.exponent R k S : ℝ) * v S ^ 2 =
      ∑ S : C, (F.exponent R k S : ℝ) * v S ^ 2 :=
    Matrix.sum_eq_sum_subtype _ (fun S hS => by rw [hv S hS]; simp)
  rw [e1, e2]
  rfl

omit [DecidableEq V] in
open scoped Classical in
theorem dot_hessianOne_restrict {u v : V → ℝ} (hu : ∀ i, i ∉ C → u i = 0)
    (hv : ∀ i, i ∉ C → v i = 0) :
    (fun R : C => u R) ⬝ᵥ (restrictSystem F C).hessianOne (fun S : C => v S) =
      u ⬝ᵥ F.hessianOne v := by
  rw [dotProduct, dotProduct]
  refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_)
    (Matrix.sum_eq_sum_subtype (fun w => u w * F.hessianOne v w)
      (fun w hw => by rw [hu w hw, zero_mul])).symm
  rw [hessianOne_restrict F C hv R]

end Class

end PricedGrammars.DepthTail
