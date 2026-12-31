/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyCritical
public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstant
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyHeight

/-!
# The size constants of the residue copy against those of the system

Let `𝔉` be a polynomial system that finishes, `D ≥ 1` a common multiple of the size periods of its
critical classes, `K` its residue copy at the modulus `D` and `m(R, j)` the mass of the sizes of `R`
that are `≡ j (mod D)`; the residue `j` occurs at `R` when `m(R, j) > 0`. Let `c_R` be the size
constant of `𝔉` at the rule `R` and `c^K(R, j)` that of `K` at the pair `(R, j)`. The size constant
of `R` at the residue `j` is `c_{R,j} = m(R, j) c^K(R, j)`. At a rule `R` of a critical class of
size period `d`, every residue `j` that occurs has `c_{R,j} = (d / D) c_R`. At every rule the
`c_{R,j}` over the residues at which the pair has the height of `R` sum to `c_R`. Where `R` has
positive height and every critical class of that height which `R` lies in or reaches has size period
one, every residue occurs at `R`, gives a pair with the height of `R`, and has `c_{R,j} = c_R / D`.

## Main results

All for a system that finishes (`leastSolution = 1`) and a common multiple `D ≥ 1` of the size
periods; `c` and `c^K` solve the recursion of the size constant at a family of Perron pairs of `𝔉`
and at its lift.

* `MonotonePolySystem.residueMass_mul_eq_of_mem_class` — `c_{R,j}` inside a critical class.
* `MonotonePolySystem.sum_residueMass_mul_eq` — the sum of `c_{R,j}` over the residues of greatest
  height.
* `MonotonePolySystem.residueMass_pos_and_ruleHeight_eq_of_classSizePeriod_eq_one`,
  `MonotonePolySystem.residueMass_mul_eq_div_of_classSizePeriod_eq_one` — size period one at the
  top.

## Modeling decisions

* `c^K` (`cK` in the Lean) is taken at the lifted Perron pairs `F.residueLeftFamily D u`,
  `F.residueRightFamily D v`.
* `c_{R,j}` is written out as `F.residueMass D R j * cK (R, j)`; it is `0` at a residue that does
  not occur. So the sum over the residues of greatest height may include residues that do not occur,
  which happens only at a rule of height zero.

## Scope

* No asymptotic statement is made here.
* At a rule in no critical class the single `c_{R,j}` are given only where the rule has positive
  height and the critical classes of that height that it reaches have size period one; otherwise
  only their sum over the residues of greatest height is given.

## Tags

critical class, height, size period, residue class, Perron vector, size constant
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace MonotonePolySystem

universe u' v'

variable {V : Type u'} [Fintype V] {F : MonotonePolySystem.{u', v'} V} {D : ℕ} [NeZero D]

/-- The scaled form of the mean matrix of the residue copy: where the residue of `x` occurs,
`m(x) N(x, y) = A(x, y) m(y)`, `A` the residue kernel, `N` the mean matrix of the residue copy and
`m(x)` the mass of the sizes of the rule of `x` on its residue. -/
theorem residueMass_mul_meanMatrix_residueCopy {x : V × ZMod D}
    (hx : 0 < F.residueMass D x.1 x.2) (y : V × ZMod D) :
    F.residueMass D x.1 x.2 * (F.residueCopy D).meanMatrix x y =
      F.residueKernel D x y * F.residueMass D y.1 y.2 := by
  rw [meanMatrix_residueCopy_eq D]
  field_simp

/-! ### Columns of the residue copy, weighted by the masses -/

section Columns

variable (hF : F.leastSolution = 1)
include hF

/-- In a system that finishes a column of the mean matrix of the residue copy, weighted by the
masses of one rule, gives the entry of the mean matrix of the system times the mass of the target.
-/
theorem sum_residueMass_mul_meanMatrix (R S : V) (i : ZMod D) :
    ∑ j, F.residueMass D R j * (F.residueCopy D).meanMatrix (R, j) (S, i) =
      F.meanMatrix R S * F.residueMass D S i := by
  have h := fun j => residueMass_mul_meanMatrix_eq_residueKernel_mul (D := D)
    (isProbabilistic_of_leastSolution_eq_one F hF) R S j i
  simp only [h, ← Finset.sum_mul]
  rcases (F.residueMass_nonneg D S i).eq_or_lt with hi | hi
  · rw [← hi, mul_zero, mul_zero]
  · congr 1
    rw [← sum_residueKernel_column D hF hi R]
    refine (Finset.sum_filter_of_ne fun j _ hj => ?_).symm
    exact residueMass_pos_of_residueKernel_pos D (isProbabilistic_of_leastSolution_eq_one F hF)
      (x := (R, j)) hi ((F.residueKernel_nonneg D _ _).lt_of_ne' hj)

/-- In a system that finishes the mean matrix of the residue copy, applied to a vector and summed
over the residues of a rule with the masses as weights, is the mean matrix of the system applied to
the sums of the vector over the residues, with the masses as weights. -/
theorem sum_residueMass_mul_sum_meanMatrix (R : V) (g : V × ZMod D → ℝ) :
    ∑ j, F.residueMass D R j * ∑ y, (F.residueCopy D).meanMatrix (R, j) y * g y =
      ∑ S, F.meanMatrix R S * ∑ i, F.residueMass D S i * g (S, i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← sum_residueMass_mul_meanMatrix hF, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- In a system that finishes let `N` be a set of rules meeting no critical class. Two solutions of
`x = e + M_N x` on `N`, `M_N` the block of the mean matrix on `N`, agree on `N`. -/
theorem eq_of_eq_add_sum_indicator [DecidableEq V] {N : Set V}
    (hN : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N) {e x y : V → ℝ}
    (hx : ∀ R ∈ N, x R = e R + ∑ S, F.meanMatrix R S * N.indicator x S)
    (hy : ∀ R ∈ N, y R = e R + ∑ S, F.meanMatrix R S * N.indicator y S) {R : V} (hR : R ∈ N) :
    x R = y R := by
  have h := eq_zero_of_le_mulVec_of_finishing hF hN
    (d := fun S => |N.indicator x S - N.indicator y S|) (fun _ => abs_nonneg _)
    (fun S hS => by simp [hS]) fun S hS => by
      simp only [Set.indicator_of_mem hS]
      rw [hx S hS, hy S hS, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (F.meanMatrix_nonneg S T)]
  have := congrFun h R
  simpa [Set.indicator_of_mem hR, sub_eq_zero] using this

end Columns

variable [DecidableEq V] (hF : F.leastSolution = 1) (hD : F.IsSizePeriodMultiple D)
  {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v) {c : V → ℝ}
  (hc : IsSizeConstant F u v c) {cK : V × ZMod D → ℝ}
  (hcK : IsSizeConstant (F.residueCopy D) (F.residueLeftFamily D u) (F.residueRightFamily D v) cK)
include hF hD huv hc hcK

/-! ### The three steps of the induction on the height

The system finishes, `D ≥ 1` is a common multiple of the size periods, and `c`, `c^K` solve the
recursion of the size constant for the system and for its residue copy. The **sum rule** at a rule
`S` says that the products `m(S, i) c^K(S, i)`, over the residues `i` at which the pair has the
height of `S`, sum to `c_S`. -/

omit huv in
/-- Height zero: in a system that finishes, at a common multiple `D ≥ 1` of the size periods, at a
rule `R` of height zero the products `m(R, j) c^K(R, j)` over all residues `j` sum to `c_R`. Here
`c` solves the recursion of the size constant of the system at two families of vectors, `c^K` that
of the residue copy at their lifts, and `m(R, j)` is the mass of the sizes of `R` that are
`≡ j (mod D)`. -/
theorem sum_residueMass_mul_eq_of_ruleHeight_eq_zero {R : V} (hR : ruleHeight F.meanMatrix R = 0) :
    ∑ j, F.residueMass D R j * cK (R, j) = c R := by
  have hM := F.meanMatrix_nonneg
  refine eq_of_eq_add_sum_indicator hF (N := {S | ruleHeight F.meanMatrix S = 0}) (e := fun _ => 1)
    (x := fun S => ∑ j, F.residueMass D S j * cK (S, j))
    (fun C hC S hS h0 => notMem_of_ruleHeight_eq_zero hM h0 hC hS) (fun S hS => ?_)
    (fun S hS => ?_) hR
  · have h0 : ∀ j, ruleHeight (F.residueCopy D).meanMatrix (S, j) = 0 := fun j =>
      Nat.eq_zero_of_le_zero ((ruleHeight_residueCopy_le hF hD S j).trans_eq hS)
    have h1 : ∀ j, F.residueMass D S j * cK (S, j) = F.residueMass D S j + F.residueMass D S j *
        ∑ y, (F.residueCopy D).meanMatrix (S, j) y *
          if ruleHeight (F.residueCopy D).meanMatrix y = 0 then cK y else 0 := fun j => by
      rw [hcK.height_zero _ (h0 j), mul_add, mul_one]
      simp only [mul_ite, mul_zero]
    simp only [h1]
    rw [Finset.sum_add_distrib, sum_residueMass_eq_one hF, sum_residueMass_mul_sum_meanMatrix hF]
    refine congrArg _ (Finset.sum_congr rfl fun T _ => ?_)
    rcases (hM S T).eq_or_lt with hST | hST
    · rw [← hST, zero_mul, zero_mul]
    · have hT : ruleHeight F.meanMatrix T = 0 := Nat.eq_zero_of_le_zero
        ((ruleHeight_le_of_reachable hM (reachable_of_apply_pos hST)).trans_eq hS)
      rw [Set.indicator_of_mem (show T ∈ {S | ruleHeight F.meanMatrix S = 0} from hT)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [if_pos (Nat.eq_zero_of_le_zero ((ruleHeight_residueCopy_le hF hD T i).trans_eq hT))]
  · rw [hc.height_zero S hS]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_zero]

omit huv hc hcK in
/-- **The forcing of a critical class is unchanged in the residue copy.** In a system that finishes,
at a common multiple `D ≥ 1` of the size periods, let `C` be a critical class, `u` a vector that
vanishes off `C`, `w` a vector on the residue copy and `c` one on the rules, and suppose that at
every rule `S` of height one less than that of `C` the products `m(S, i) w(S, i)` over the residues
at which the pair has the height of `S` sum to `c_S`. Then the forcing vector of the lift of `C` at
`w`, paired with the lift of `u`, is the forcing vector of `C` at `c` paired with `u`. Here
`m(S, i)` is the mass of the sizes of `S` that are `≡ i (mod D)`. -/
theorem residueLeft_dotProduct_classForcing {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {u₀ : V → ℝ} (hu₀ : ∀ R, R ∉ C → u₀ R = 0) {w : V × ZMod D → ℝ} {c : V → ℝ}
    (h : ∀ S, ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C →
      ∑ i with ruleHeight (F.residueCopy D).meanMatrix (S, i) = ruleHeight F.meanMatrix S,
        F.residueMass D S i * w (S, i) = c S) :
    F.residueLeft D u₀ ⬝ᵥ classForcing (F.residueCopy D) (F.residueLift D C) w =
      u₀ ⬝ᵥ classForcing F C c := by
  have hM := F.meanMatrix_nonneg
  have hht := classHeight_residueLift hF hD C
  simp only [dotProduct, Fintype.sum_prod_type, residueLeft, mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hR : R ∈ C
  swap
  · rw [hu₀ R hR, zero_mul, zero_mul]
  refine congrArg _ ?_
  simp only [classForcing, hht, ← mul_ite_zero, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_residueMass_eq_one hF, one_mul]
  rw [sum_residueMass_mul_sum_meanMatrix hF]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  rcases (hM R S).eq_or_lt with hRS | hRS
  · rw [← hRS, zero_mul, zero_mul]
  refine congrArg _ ?_
  by_cases hS : S ∈ C
  · rw [if_neg fun h' => h'.1 hS]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (F.residueMass_nonneg D S i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [if_neg fun h' => h'.1 ⟨hS, hi⟩, mul_zero]
  have hle := ruleHeight_add_one_le_classHeight_of_exit hM hC hR hS hRS
  by_cases hk : ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C
  · rw [if_pos ⟨hS, hk⟩, ← h S hk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : ruleHeight (F.residueCopy D).meanMatrix (S, i) = ruleHeight F.meanMatrix S
    · rw [if_pos hik, if_pos ⟨fun h' => hS h'.1, by omega⟩]
    · rw [if_neg hik, if_neg fun h' => hik (by have := h'.2; omega), mul_zero]
  · rw [if_neg fun h' => hk h'.2]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := ruleHeight_residueCopy_le hF hD S i
    rw [if_neg fun h' => by have := h'.2; omega, mul_zero]

/-- A critical class: in a system that finishes, with a Perron pair at every critical class and at a
common multiple `D ≥ 1` of the size periods, let `C` be a critical class of size period `d`. Let `c`
and `c^K` solve the recursion of the size constant of the system and of the residue copy, at those
pairs and at their lift, and let `m(R, j)` be the mass of the sizes of `R` that are `≡ j (mod D)`.
If at every rule `S` of height one less than that of `C` the products `m(S, i) c^K(S, i)` over the
residues at which the pair has the height of `S` sum to `c_S`, then every residue `j` that occurs at
a rule `T` of `C` has `m(T, j) c^K(T, j) = (d / D) c_T`. -/
theorem residueMass_mul_eq_of_mem_class_of_forall {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (h : ∀ S, ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C →
      ∑ i with ruleHeight (F.residueCopy D).meanMatrix (S, i) = ruleHeight F.meanMatrix S,
        F.residueMass D S i * cK (S, i) = c S) {T : V} (hT : T ∈ C) {j : ZMod D}
    (hj : 0 < F.residueMass D T j) :
    F.residueMass D T j * cK (T, j) = (F.classSizePeriod C / D : ℝ) * c T := by
  have hE := isCriticalClass_residueLift hF hC (hD C hC)
  rw [hcK.on_class _ hE (T, j) ⟨hT, hj⟩, hc.on_class C hC T hT]
  simp only [residueLeftFamily, residueRightFamily, image_fst_residueLift hF]
  rw [residueLeft_dotProduct_classForcing hF hD hC (fun R hR => ((huv C hC).2.1 R hR).1) h,
    classConstant_residueCopy hF hC (hD C hC) (huv C hC)]
  simp only [residueRight]
  have := hj.ne'
  field_simp

omit huv in
/-- A rule in no critical class: in a system that finishes, at a common multiple `D ≥ 1` of the size
periods, let `R` be a rule of positive height in no critical class. Let `c` and `c^K` solve the
recursion of the size constant of the system at two families of vectors and of the residue copy at
their lifts, and let `m(S, i)` be the mass of the sizes of `S` that are `≡ i (mod D)`. The sum rule
at a rule `S` says that the products `m(S, i) c^K(S, i)` over the residues at which the pair has the
height of `S` sum to `c_S`. If it holds at every rule of the height of `R` in a critical class, it
holds at `R`. -/
theorem sum_residueMass_mul_eq_of_forall_notMem {R : V} (hR : 1 ≤ ruleHeight F.meanMatrix R)
    (hRC : ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C)
    (h : ∀ S, ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R →
      (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
      ∑ i with ruleHeight (F.residueCopy D).meanMatrix (S, i) = ruleHeight F.meanMatrix S,
        F.residueMass D S i * cK (S, i) = c S) :
    ∑ j with ruleHeight (F.residueCopy D).meanMatrix (R, j) = ruleHeight F.meanMatrix R,
      F.residueMass D R j * cK (R, j) = c R := by
  have hM := F.meanMatrix_nonneg
  set k := ruleHeight F.meanMatrix R with hk
  set g : V × ZMod D → ℝ := fun y =>
    if ruleHeight (F.residueCopy D).meanMatrix y = k then cK y else 0 with hg
  set X : V → ℝ := fun S => ∑ i, F.residueMass D S i * g (S, i) with hX
  have hXlow : ∀ S, ruleHeight F.meanMatrix S < k → X S = 0 := fun S hS =>
    Finset.sum_eq_zero fun i _ => by
      have := ruleHeight_residueCopy_le hF hD S i
      simp only [hg, if_neg (by omega : ruleHeight (F.residueCopy D).meanMatrix (S, i) ≠ k),
        mul_zero]
  have hXeq : ∀ S, ruleHeight F.meanMatrix S = k →
      (∀ C, IsCriticalClass F.meanMatrix C → S ∉ C) → X S = ∑ T, F.meanMatrix S T * X T := by
    intro S hS hSC
    rw [← sum_residueMass_mul_sum_meanMatrix hF]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    by_cases hj : ruleHeight (F.residueCopy D).meanMatrix (S, j) = k
    · simp only [hg, if_pos hj, mul_ite, mul_zero]
      rw [hcK.off_class (S, j) (hj ▸ hR) fun E hE hSE =>
        hSC _ (isCriticalClass_image_fst hF hD hE).1 ⟨_, hSE, rfl⟩, hj]
    · simp only [hg, if_neg hj]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      have hle := ruleHeight_residueCopy_le hF hD S j
      rcases ((F.residueCopy D).meanMatrix_nonneg (S, j) y).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · have := ruleHeight_le_of_reachable (F.residueCopy D).meanMatrix_nonneg
          (reachable_of_apply_pos h0)
        rw [if_neg (by omega), mul_zero]
  have hXR : X R = c R := by
    classical
    let N : Set V := {S | ruleHeight F.meanMatrix S = k ∧
      ∀ C, IsCriticalClass F.meanMatrix C → S ∉ C}
    refine eq_of_eq_add_sum_indicator hF (N := N) (fun C hC S hS hSN => hSN.2 C hC hS)
      (e := fun S => ∑ T, if ruleHeight F.meanMatrix T = k ∧ T ∉ N then
        F.meanMatrix S T * c T else 0) (fun S hS => ?_) (fun S hS => ?_) ⟨hk.symm, hRC⟩
    · rw [hXeq S hS.1 hS.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rcases (hM S T).eq_or_lt with hST | hST
      · simp only [← hST, zero_mul, ite_self, add_zero]
      have hT : ruleHeight F.meanMatrix T ≤ k :=
        hS.1 ▸ ruleHeight_le_of_reachable hM (reachable_of_apply_pos hST)
      by_cases hTN : T ∈ N
      · rw [if_neg fun h' => h'.2 hTN, Set.indicator_of_mem hTN, zero_add]
      rw [Set.indicator_of_notMem hTN, mul_zero, add_zero]
      rcases hT.eq_or_lt with hT | hT
      · have hTC : ∃ C, IsCriticalClass F.meanMatrix C ∧ T ∈ C := by
          by_contra h'
          exact hTN ⟨hT, fun C hC hTC => h' ⟨C, hC, hTC⟩⟩
        rw [if_pos ⟨hT, hTN⟩, ← h T hT hTC, hT, Finset.sum_filter]
        simp only [hX, hg, mul_ite, mul_zero]
      · rw [if_neg fun h' => hT.ne h'.1, hXlow T hT, mul_zero]
    · rw [hc.off_class S (hS.1 ▸ hR) hS.2, hS.1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hTN : T ∈ N
      · rw [if_pos hTN.1, if_neg fun h' => h'.2 hTN, Set.indicator_of_mem hTN, zero_add]
      · simp [hTN]
  rw [← hXR, Finset.sum_filter]
  simp only [hX, hg, mul_ite, mul_zero]

/-! ### The constants compared -/

omit huv hc hcK in
/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, let `T` be a rule
of a critical class of size period `d`, `w` a vector on the residue copy and `x` a number with
`m(T, j) w(T, j) = (d / D) x` at every residue `j` that occurs at `T`. Then these products, over the
residues at which the pair has the height of `T`, sum to `x`. Here `m(T, j)` is the mass of the
sizes of `T` that are `≡ j (mod D)`. -/
theorem sum_eq_of_forall_mem_class {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {T : V}
    (hT : T ∈ C) {w : V × ZMod D → ℝ} {x : ℝ} (h : ∀ j, 0 < F.residueMass D T j →
      F.residueMass D T j * w (T, j) = (F.classSizePeriod C / D : ℝ) * x) :
    ∑ j with ruleHeight (F.residueCopy D).meanMatrix (T, j) = ruleHeight F.meanMatrix T,
      F.residueMass D T j * w (T, j) = x := by
  have hd := hD C hC
  have hd0 : (F.classSizePeriod C : ℝ) ≠ 0 := by exact_mod_cast (classSizePeriod_pos hF hC.1).ne'
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have h1 : ∀ j, (if ruleHeight (F.residueCopy D).meanMatrix (T, j) = ruleHeight F.meanMatrix T then
      F.residueMass D T j * w (T, j) else 0) =
        if 0 < F.residueMass D T j then (F.classSizePeriod C / D : ℝ) * x else 0 := fun j => by
    by_cases hj : 0 < F.residueMass D T j
    · rw [if_pos hj, h j hj, if_pos (by rw [ruleHeight_residueCopy_of_mem hF hD hC hT hj,
        ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hT])]
    · rw [if_neg hj, le_antisymm (not_lt.1 hj) (F.residueMass_nonneg D T j), zero_mul, ite_self]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_filter,
    Finset.sum_const, card_residueMass_pos hF hC hd hT, nsmul_eq_mul, Nat.cast_div hd hd0]
  field_simp

/-- **The constants over the residues of greatest height sum to the constant of the rule.** In a
system that finishes, at a common multiple `D ≥ 1` of the size periods, let `c` and `c^K` solve the
recursion of the size constant at a family of Perron pairs and at its lift. At every rule `R` the
products `m(R, j) c^K(R, j)` over the residues `j` at which the pair has the height of `R` sum to
`c_R`. Here `m(R, j)` is the mass of the sizes of `R` that are `≡ j (mod D)`. -/
theorem sum_residueMass_mul_eq (R : V) :
    ∑ j with ruleHeight (F.residueCopy D).meanMatrix (R, j) = ruleHeight F.meanMatrix R,
      F.residueMass D R j * cK (R, j) = c R := by
  induction h : ruleHeight F.meanMatrix R using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    subst h
    have hM := F.meanMatrix_nonneg
    have hclass : ∀ S, ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R →
        (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
        ∑ i with ruleHeight (F.residueCopy D).meanMatrix (S, i) = ruleHeight F.meanMatrix S,
          F.residueMass D S i * cK (S, i) = c S := by
      rintro S hS ⟨C, hC, hSC⟩
      refine sum_eq_of_forall_mem_class hF hD hC hSC fun j hj =>
        residueMass_mul_eq_of_mem_class_of_forall hF hD huv hc hcK hC (fun T hT => ih _ ?_ T rfl)
          hSC hj
      rw [← hS, ruleHeight_eq_classHeight hM hC hSC, ← hT]
      exact Nat.lt_succ_self _
    rcases Nat.eq_zero_or_pos (ruleHeight F.meanMatrix R) with h0 | h0
    · rw [← sum_residueMass_mul_eq_of_ruleHeight_eq_zero hF hD hc hcK h0]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => absurd ?_ hj
      have h1 := ruleHeight_residueCopy_le hF hD R j
      exact Finset.mem_filter.2 ⟨Finset.mem_univ j, by omega⟩
    by_cases hR : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C
    · exact hclass R rfl hR
    · exact sum_residueMass_mul_eq_of_forall_notMem hF hD hc hcK h0
        (fun C hC hRC => hR ⟨C, hC, hRC⟩) hclass

/-- **The constants inside a critical class.** In a system that finishes, at a common multiple
`D ≥ 1` of the size periods, let `c` and `c^K` solve the recursion of the size constant at a family
of Perron pairs and at its lift. At a rule `T` of a critical class of size period `d` every residue
`j` that occurs has `m(T, j) c^K(T, j) = (d / D) c_T`. Here `m(R, j)` is the mass of the sizes of
`R` that are `≡ j (mod D)`. -/
theorem residueMass_mul_eq_of_mem_class {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {T : V}
    (hT : T ∈ C) {j : ZMod D} (hj : 0 < F.residueMass D T j) :
    F.residueMass D T j * cK (T, j) = (F.classSizePeriod C / D : ℝ) * c T :=
  residueMass_mul_eq_of_mem_class_of_forall hF hD huv hc hcK hC
    (fun S _ => sum_residueMass_mul_eq hF hD huv hc hcK S) hT hj

/-! ### Size period one at the greatest height -/

omit huv hc hcK in
/-- **Size period one at the greatest height, the residues.** In a system that finishes, at a
common multiple `D ≥ 1` of the size periods, let `R` have positive height, and let every critical
class of that height which `R` lies in or reaches have size period one. Then every residue occurs at
`R` and gives a pair with the height of `R`. -/
theorem residueMass_pos_and_ruleHeight_eq_of_classSizePeriod_eq_one {R : V}
    (hR : 1 ≤ ruleHeight F.meanMatrix R)
    (hper : ∀ C, IsCriticalClass F.meanMatrix C → ReachesClass F.meanMatrix R C →
      classHeight F.meanMatrix C = ruleHeight F.meanMatrix R → F.classSizePeriod C = 1)
        (j : ZMod D) :
    0 < F.residueMass D R j ∧
      ruleHeight (F.residueCopy D).meanMatrix (R, j) = ruleHeight F.meanMatrix R := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  obtain ⟨C, hC, hRC, hht⟩ := exists_classHeight_eq_ruleHeight hR
  have hd := hper C hC hRC hht
  have hmet : ∀ T ∈ C, ∀ i : ZMod D, 0 < F.residueMass D T i := fun T hT i => by
    have h := card_residueMass_pos hF hC (hD C hC) hT
    rw [hd, Nat.div_one] at h
    have h' := (Finset.card_eq_iff_eq_univ _).1 (h.trans (ZMod.card D).symm)
    simpa using Finset.ext_iff.1 h' i
  rcases hRC with hRC | ⟨T, hT, hRT⟩
  · exact ⟨hmet R hRC j, (ruleHeight_residueCopy_of_mem hF hD hC hRC (hmet R hRC j)).trans hht⟩
  obtain ⟨t, ht⟩ := (reachable_iff_exists_isStrictContextSize hF).1 hRT
  obtain ⟨n, hn, hnj⟩ := (residueMass_pos_iff hP).1 (hmet T hT (j - t))
  have hj : 0 < F.residueMass D R j := (residueMass_pos_iff hP).2
    ⟨t + n, ht.isContextSize.add_mem_sizes hn, by rw [Nat.cast_add, hnj, add_sub_cancel]⟩
  refine ⟨hj, le_antisymm (ruleHeight_residueCopy_le hF hD R j) ?_⟩
  rw [← hht, ← ruleHeight_residueCopy_of_mem hF hD hC hT (hmet T hT (j - t))]
  exact ruleHeight_le_of_reachable (F.residueCopy D).meanMatrix_nonneg
    ((reachable_residueCopy_iff hF D hj (hmet T hT (j - t))).2 ⟨t, ht, (add_sub_cancel _ _).symm⟩)

omit huv hc hcK in
/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, let `S` have height
`k`, let `j` occur at `S`, and let every rule of height `k` that `S` references have every residue
occurring, each with a pair of height `k`. For a vector `c` on the rules, with `m(T, i)` the mass of
the sizes of `T` that are `≡ i (mod D)`, `N` the mean matrix of the residue copy and `M` that of the
system, the sum of `N((S, j), (T, i)) c_T / (D m(T, i))` over the pairs `(T, i)` of height `k` is
the sum of `M(S, T) c_T` over the rules `T` of height `k`, divided by `D m(S, j)`. -/
theorem sum_meanMatrix_residueCopy_mul_div {k : ℕ} {S : V} {j : ZMod D}
    (hS : ruleHeight F.meanMatrix S = k) (hj : 0 < F.residueMass D S j)
    (h : ∀ T, 0 < F.meanMatrix S T → ruleHeight F.meanMatrix T = k → ∀ i : ZMod D,
      0 < F.residueMass D T i ∧ ruleHeight (F.residueCopy D).meanMatrix (T, i) = k) (c : V → ℝ) :
    ∑ y, (if ruleHeight (F.residueCopy D).meanMatrix y = k then
        (F.residueCopy D).meanMatrix (S, j) y * (c y.1 / (D * F.residueMass D y.1 y.2)) else 0) =
      (∑ T, if ruleHeight F.meanMatrix T = k then F.meanMatrix S T * c T else 0) /
        (D * F.residueMass D S j) := by
  have hM := F.meanMatrix_nonneg
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rcases (hM S T).eq_or_lt with hST | hST
  · have hA := sum_residueKernel_row D hF S T j
    rw [← hST, Finset.sum_eq_zero_iff_of_nonneg fun i _ => F.residueKernel_nonneg D _ _] at hA
    rw [← hST, zero_mul, ite_self, zero_div]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [meanMatrix_residueCopy_eq D,
      hA i (Finset.mem_univ i)]
    simp
  by_cases hT : ruleHeight F.meanMatrix T = k
  · rw [if_pos hT, ← sum_residueKernel_row D hF S T j, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hi, hik⟩ := h T hST hT i
    rw [if_pos hik, meanMatrix_residueCopy_eq D]
    dsimp only
    have h1 := hi.ne'
    have h2 := hj.ne'
    field_simp
  · rw [if_neg hT, zero_div]
    refine Finset.sum_eq_zero fun i _ => if_neg fun hik => hT ?_
    have h1 := ruleHeight_residueCopy_le hF hD T i
    have h2 := ruleHeight_le_of_reachable hM (reachable_of_apply_pos hST)
    omega

/-- **Size period one at the greatest height, the constants.** In a system that finishes, at a
common multiple `D ≥ 1` of the size periods, let `R` have positive height, and let every critical
class of that height which `R` lies in or reaches have size period one. Let `c` and `c^K` solve the
recursion of the size constant at a family of Perron pairs and at its lift. Then
`m(R, j) c^K(R, j) = c_R / D` at every residue `j`. Here `m(R, j)` is the mass of the sizes of `R`
that are `≡ j (mod D)`. -/
theorem residueMass_mul_eq_div_of_classSizePeriod_eq_one {R : V}
    (hR : 1 ≤ ruleHeight F.meanMatrix R)
    (hper : ∀ C, IsCriticalClass F.meanMatrix C → ReachesClass F.meanMatrix R C →
      classHeight F.meanMatrix C = ruleHeight F.meanMatrix R → F.classSizePeriod C = 1)
        (j : ZMod D) :
    F.residueMass D R j * cK (R, j) = c R / D := by
  have hM := F.meanMatrix_nonneg
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  set k := ruleHeight F.meanMatrix R with hk
  let P : V → Prop := fun S => ruleHeight F.meanMatrix S = k ∧
    ∀ C, IsCriticalClass F.meanMatrix C → ReachesClass F.meanMatrix S C →
      classHeight F.meanMatrix C = k → F.classSizePeriod C = 1
  have hmet : ∀ S, P S → ∀ i : ZMod D, 0 < F.residueMass D S i ∧
      ruleHeight (F.residueCopy D).meanMatrix (S, i) = k := fun S hS i => by
    have := residueMass_pos_and_ruleHeight_eq_of_classSizePeriod_eq_one hF hD (hS.1.symm ▸ hR)
      (fun C hC hSC hCk => hS.2 C hC hSC (hCk.trans hS.1)) i
    exact ⟨this.1, this.2.trans hS.1⟩
  have hstep : ∀ S T, P S → 0 < F.meanMatrix S T → ruleHeight F.meanMatrix T = k → P T :=
    fun S T hS hST hT => ⟨hT, fun C hC hTC hCk =>
      hS.2 C hC (hTC.of_reachable hM (reachable_of_apply_pos hST)) hCk⟩
  have hdown : ∀ x y : V × ZMod D, P x.1 → 0 < (F.residueCopy D).meanMatrix x y →
      ruleHeight (F.residueCopy D).meanMatrix y = k → P y.1 := fun x y hx hxy hyk => by
    have hr := reachable_of_reachable_residueCopy hF D (reachable_of_apply_pos hxy)
    have h1 := ruleHeight_le_of_reachable hM hr
    have h2 := ruleHeight_residueCopy_le hF hD y.1 y.2
    exact ⟨le_antisymm (hx.1 ▸ h1) (hyk ▸ h2), fun C hC hyC hCk =>
      hx.2 C hC (hyC.of_reachable hM hr) hCk⟩
  have hclass : ∀ S, P S → (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) → ∀ i,
      cK (S, i) = c S / (D * F.residueMass D S i) := by
    rintro S hS ⟨C, hC, hSC⟩ i
    have h1 := (hmet S hS i).1
    have h2 := residueMass_mul_eq_of_mem_class hF hD huv hc hcK hC hSC h1
    rw [hS.2 C hC (Or.inl hSC) ((ruleHeight_eq_classHeight hM hC hSC).symm.trans hS.1),
      Nat.cast_one] at h2
    rw [eq_div_iff (mul_ne_zero hD0 h1.ne'), mul_comm (D : ℝ), ← mul_assoc, mul_comm (cK _), h2]
    field_simp
  suffices hall : ∀ S, P S → ∀ i, cK (S, i) = c S / (D * F.residueMass D S i) by
    have h1 := (hmet R ⟨hk.symm, hper⟩ j).1.ne'
    rw [hall R ⟨hk.symm, hper⟩ j]
    field_simp
  intro S hS i
  by_cases hSC : ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C
  · exact hclass S hS hSC i
  classical
  let N : Set (V × ZMod D) := {x | P x.1 ∧ ∀ C, IsCriticalClass F.meanMatrix C → x.1 ∉ C}
  have hfin := leastSolution_residueCopy D (isProbabilistic_of_leastSolution_eq_one F hF)
  have key : ∀ x ∈ N, ∀ w : V × ZMod D → ℝ,
      (∀ y, P y.1 → y ∉ N → w y = c y.1 / (D * F.residueMass D y.1 y.2)) →
      (w x = ∑ y, if ruleHeight (F.residueCopy D).meanMatrix y = k then
        (F.residueCopy D).meanMatrix x y * w y else 0) →
      w x = (∑ y, if ruleHeight (F.residueCopy D).meanMatrix y = k ∧ y ∉ N then
        (F.residueCopy D).meanMatrix x y * (c y.1 / (D * F.residueMass D y.1 y.2)) else 0) +
        ∑ y, (F.residueCopy D).meanMatrix x y * N.indicator w y := by
    intro x hx w hw hwx
    rw [hwx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyN : y ∈ N
    · rw [if_pos (hmet y.1 hyN.1 y.2).2, if_neg fun h' => h'.2 hyN, Set.indicator_of_mem hyN,
        zero_add]
    rw [Set.indicator_of_notMem hyN, mul_zero, add_zero]
    by_cases hyk : ruleHeight (F.residueCopy D).meanMatrix y = k
    swap
    · rw [if_neg hyk, if_neg fun h' => hyk h'.1]
    rw [if_pos hyk, if_pos ⟨hyk, hyN⟩]
    rcases ((F.residueCopy D).meanMatrix_nonneg x y).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    rw [hw y (hdown x y hx.1 h0 hyk) hyN]
  refine eq_of_eq_add_sum_indicator hfin (N := N) (x := cK)
    (y := fun y => c y.1 / (D * F.residueMass D y.1 y.2)) (R := (S, i))
    (fun E hE x hxE hxN => hxN.2 _ (isCriticalClass_image_fst hF hD hE).1 ⟨x, hxE, rfl⟩)
    (fun x hx => key x hx cK (fun y hy hyN => ?_) ?_)
    (fun x hx => key x hx _ (fun _ _ _ => rfl) ?_) ⟨hS, fun C hC h' => hSC ⟨C, hC, h'⟩⟩
  · refine hclass y.1 hy ?_ y.2
    by_contra h'
    exact hyN ⟨hy, fun C hC hyC => h' ⟨C, hC, hyC⟩⟩
  · have hxk := (hmet x.1 hx.1 x.2).2
    rw [hcK.off_class x (hxk ▸ hR) fun E hE hxE =>
      hx.2 _ (isCriticalClass_image_fst hF hD hE).1 ⟨x, hxE, rfl⟩, hxk]
  · rw [sum_meanMatrix_residueCopy_mul_div hF hD hx.1.1 (hmet x.1 hx.1 x.2).1
      (fun T hT hTk => hmet T (hstep x.1 T hx.1 hT hTk)) c,
      hc.off_class x.1 (hx.1.1.symm ▸ hR) hx.2, hx.1.1]

end MonotonePolySystem
