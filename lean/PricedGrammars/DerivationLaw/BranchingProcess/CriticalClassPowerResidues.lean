/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.CyclicClassPowerLimits
import PricedGrammars.Classical.NonnegMatrix.PrimitivePowerEntries
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# Powers on critical classes along residues

The convergence of the powers of the mean matrix of a polynomial system at the rules of a critical
class that may be periodic. Let `H` be a multiple of the period. The powers of the block of the
class converge along the multiples of `H`, and, for a reducible critical system, the powers of the
whole matrix converge at the rules of the class along the residue classes modulo `H`.

## Main results

* `exists_tendsto_submatrix_pow_mulVec`: the powers of the class block converge along the
  multiples of `H`.
* `exists_tendsto_pow_mulVec_residue`: the powers of the mean matrix converge along residue classes
  at the rules of a critical class.
* `exists_pos_forall_isPeriod_dvd`: one positive number divisible by a period of every critical
  class.
* `IsCriticalClass.exists_perron_pow_limit`: the Perron pair and the limit of the powers for a
  critical class with a positive power.

## Modeling decisions

* The period of a class is that of the submatrix on the class, at a base rule.

## Scope

* The limits at the rules of a critical class are shown to exist, not computed.

## Tags

critical class, period, powers of a matrix
-/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **On a critical class the powers of the class block converge along the multiples of `H`**,
at every vector, when the class has a Perron pair and `H` is a positive multiple of its period. -/
theorem exists_tendsto_submatrix_pow_mulVec {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    {H : ℕ} (hH : 0 < H) (hdvd : h ∣ H) (x : C → ℝ) (a : C) :
    ∃ l : ℝ, Tendsto (fun m : ℕ =>
      (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ (H * m)) *ᵥ x) a) atTop
      (𝓝 l) := by
  have hirr : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsIrreducible := by
    have := DepthTail.isIrreducible_restrict F C hC.1
    rwa [DepthTail.restrictSystem_meanMatrix] at this
  obtain ⟨c, hc⟩ := Matrix.exists_isCyclicClassMap hirr hper
  obtain ⟨hpos, hzero, hum, hvm, huv1⟩ := huv
  have hlA : (fun b : C => u b) ᵥ* (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) =
      (1 : ℝ) • (fun b : C => u b) := by
    funext b
    have e := congrFun hum b
    simp only [Matrix.vecMul, dotProduct, one_smul] at e ⊢
    rw [← e, Matrix.sum_eq_sum_subtype (C := C) _ (fun S hS => by rw [(hzero S hS).1, zero_mul])]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.blockOn_of_mem a.2 b.2]; rfl
  have hAz : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) *ᵥ (fun b : C => v b) =
      (1 : ℝ) • (fun b : C => v b) := by
    funext b
    have e := congrFun hvm b
    simp only [Matrix.mulVec, dotProduct, one_smul] at e ⊢
    rw [← e, Matrix.sum_eq_sum_subtype (C := C) _ (fun S hS => by rw [(hzero S hS).2, mul_zero])]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.blockOn_of_mem b.2 a.2]; rfl
  have hn : (fun b : C => u b) ⬝ᵥ (fun b : C => v b) = 1 := by
    rw [← huv1]
    exact (Matrix.sum_eq_sum_subtype (C := C) (fun S => u S * v S)
      (fun S hS => by rw [(hzero S hS).1, zero_mul])).symm
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hH
  have key := IsIrreducible.tendsto_pow_period_mul_mulVec hirr hper hc (l := fun b : C => u b)
    (z := fun b : C => v b) (ρ := 1) (fun b => (hpos b b.2).1) (fun b => (hpos b b.2).2) one_pos
    hlA hAz hn x a
  have hsub : Tendsto (fun m : ℕ => q * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hq) tendsto_id
  refine ⟨_, (key.comp hsub).congr fun m => ?_⟩
  rw [Function.comp_apply, one_pow, inv_one, one_mul, mul_assoc]

open scoped Classical in
/-- **The powers of the mean matrix converge along residue classes at the rules of a critical
class** of a reducible critical system, for every positive multiple `H` of the period of the
class and every nonnegative vector. -/
theorem exists_tendsto_pow_mulVec_residue (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    {H : ℕ} [NeZero H] (hdvd : h ∣ H) {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V} (hR : R ∈ C)
    (ρ : ZMod H) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ((F.meanMatrix ^ n) *ᵥ w) R)
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = ρ}) (𝓝 L) := by
  have hM := F.meanMatrix_nonneg
  have hH : 0 < H := Nat.pos_of_ne_zero (NeZero.ne H)
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  have hpair := huv C hC
  obtain ⟨ut, hut0, hutM, hutC, -⟩ := exists_isEntranceLeft hF hC hpair
  obtain ⟨hpos, hzero, hum, -, -⟩ := hpair
  have hy0 : ∀ n S, 0 ≤ ((F.meanMatrix ^ n) *ᵥ w) S := fun n S =>
    Finset.sum_nonneg fun T _ => mul_nonneg (Matrix.pow_apply_nonneg hM _ _ _) (hw T)
  have hysucc : ∀ n, (F.meanMatrix ^ (n + 1)) *ᵥ w = F.meanMatrix *ᵥ ((F.meanMatrix ^ n) *ᵥ w) :=
    fun n => by rw [pow_succ', Matrix.mulVec_mulVec]
  -- the walks that stay in the class are a part of all walks
  have hm1 : ∀ k n (a : C),
      (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
        fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V)) a ≤ ((F.meanMatrix ^ (n + k)) *ᵥ w) (a : V)
            := by
    intro k
    induction k with
    | zero => intro n a; simp
    | succ k ih =>
      intro n a
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← add_assoc, hysucc]
      calc ((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) *ᵥ
            (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
              fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V))) a
          = ∑ b : C, F.meanMatrix a b *
              (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
                fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V)) b := rfl
        _ ≤ ∑ b : C, F.meanMatrix a b * ((F.meanMatrix ^ (n + k)) *ᵥ w) (b : V) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih n b) (hM _ _)
        _ ≤ ∑ S, F.meanMatrix a S * ((F.meanMatrix ^ (n + k)) *ᵥ w) S :=
            Finset.sum_coe_set_le_sum_univ
              (fun S => F.meanMatrix a S * ((F.meanMatrix ^ (n + k)) *ᵥ w) S)
              (fun S => mul_nonneg (hM _ _) (hy0 _ _))
        _ = (F.meanMatrix *ᵥ ((F.meanMatrix ^ (n + k)) *ᵥ w)) (a : V) := rfl
  -- the left Perron vector on the class
  have hlA : (fun b : C => u C b) ᵥ* (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) =
      fun b : C => u C b := by
    funext b
    have e := congrFun hum b
    simp only [Matrix.vecMul, dotProduct] at e ⊢
    rw [← e, Matrix.sum_eq_sum_subtype (C := C) _ (fun S hS => by rw [(hzero S hS).1, zero_mul])]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.blockOn_of_mem a.2 b.2]; rfl
  have hlAk : ∀ k, (fun b : C => u C b) ᵥ*
      (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k = fun b : C => u C b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hlA]
  have hutk : ∀ k, ut ᵥ* F.meanMatrix ^ k = ut := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hutM]
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ n, s n = ∑ b : C, u C b * ((F.meanMatrix ^ n) *ᵥ w) (b : V) :=
    ⟨_, fun _ => rfl⟩
  have hm2 : ∀ k n, ∑ b : C, u C b *
      (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
        fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V)) b = s n := fun k n => by
    have := Matrix.dotProduct_mulVec (fun b : C => u C b)
      ((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k)
      (fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V))
    rw [hlAk k] at this
    rw [hs]
    exact this
  have hgap : ∀ k n (a : C), ((F.meanMatrix ^ (n + k)) *ᵥ w) (a : V) -
      (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
        fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V)) a ≤ (s (n + k) - s n) / u C a := by
    intro k n a
    have hua : 0 < u C a := (hpos a a.2).1
    rw [le_div_iff₀ hua]
    have hsum : s (n + k) - s n = ∑ b : C, u C b * (((F.meanMatrix ^ (n + k)) *ᵥ w) (b : V) -
        (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
          fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V)) b) := by
      rw [← hm2 k n, hs, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, mul_comm]
    exact Finset.single_le_sum (f := fun b : C => u C b * (((F.meanMatrix ^ (n + k)) *ᵥ w) (b : V) -
        (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ k) *ᵥ
          fun b : C => ((F.meanMatrix ^ n) *ᵥ w) (b : V)) b))
      (fun b _ => mul_nonneg (hpos b b.2).1.le (sub_nonneg.2 (hm1 k n b))) (Finset.mem_univ a)
  have hsmono : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [← hm2 1 n, hs]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hm1 1 n b) (hpos b b.2).1.le
  have hsbdd : ∀ n, s n ≤ ut ⬝ᵥ w := fun n => by
    calc s n = ∑ b : C, ut b * ((F.meanMatrix ^ n) *ᵥ w) (b : V) := by
          rw [hs]; exact Finset.sum_congr rfl fun b _ => by rw [hutC b b.2]
      _ ≤ ∑ S, ut S * ((F.meanMatrix ^ n) *ᵥ w) S :=
          Finset.sum_coe_set_le_sum_univ (fun S => ut S * ((F.meanMatrix ^ n) *ᵥ w) S)
            (fun S => mul_nonneg (hut0 S) (hy0 n S))
      _ = ut ⬝ᵥ ((F.meanMatrix ^ n) *ᵥ w) := rfl
      _ = ut ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec, hutk]
  obtain ⟨σ, hσ⟩ : ∃ σ, Tendsto s atTop (𝓝 σ) :=
    ⟨_, tendsto_atTop_ciSup hsmono ⟨ut ⬝ᵥ w, by rintro _ ⟨n, rfl⟩; exact hsbdd n⟩⟩
  have hsle : ∀ n, s n ≤ σ := fun n => hsmono.ge_of_tendsto hσ n
  have hua : 0 < u C R := (hpos R hR).1
  have hCauchy : CauchySeq (fun m : ℕ => ((F.meanMatrix ^ (H * m + ρ.val)) *ᵥ w) R) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsub : Tendsto (fun m : ℕ => s (H * m + ρ.val)) atTop (𝓝 σ) :=
      hσ.comp (tendsto_atTop_mono (fun m => le_trans (Nat.le_mul_of_pos_left m hH)
        (Nat.le_add_right _ _)) tendsto_id)
    have hlim0 : Tendsto (fun m : ℕ => (σ - s (H * m + ρ.val)) / u C R) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := σ)).sub hsub |>.div_const (u C R)
      rwa [sub_self, zero_div] at this
    obtain ⟨m₁, hm₁⟩ := (hlim0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
    obtain ⟨l, hl⟩ := exists_tendsto_submatrix_pow_mulVec hC (huv C hC) hper hH hdvd
      (fun b : C => ((F.meanMatrix ^ (H * m₁ + ρ.val)) *ᵥ w) (b : V)) ⟨R, hR⟩
    obtain ⟨J, hJ⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 hl) (ε / 4) (by positivity))
    have hclose : ∀ m, m₁ + J ≤ m →
        dist (((F.meanMatrix ^ (H * m + ρ.val)) *ᵥ w) R) l < ε / 2 := by
      intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = m₁ + j := ⟨m - m₁, by omega⟩
      have hj : J ≤ j := by omega
      have e : H * (m₁ + j) + ρ.val = (H * m₁ + ρ.val) + H * j := by ring
      have h1 : (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ (H * j)) *ᵥ
          fun b : C => ((F.meanMatrix ^ (H * m₁ + ρ.val)) *ᵥ w) (b : V)) ⟨R, hR⟩ ≤
          ((F.meanMatrix ^ (H * m₁ + ρ.val + H * j)) *ᵥ w) R :=
        hm1 (H * j) (H * m₁ + ρ.val) ⟨R, hR⟩
      have h2 : ((F.meanMatrix ^ (H * m₁ + ρ.val + H * j)) *ᵥ w) R -
          (((F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val) ^ (H * j)) *ᵥ
            fun b : C => ((F.meanMatrix ^ (H * m₁ + ρ.val)) *ᵥ w) (b : V)) ⟨R, hR⟩ ≤
          (s (H * m₁ + ρ.val + H * j) - s (H * m₁ + ρ.val)) / u C R :=
        hgap (H * j) (H * m₁ + ρ.val) ⟨R, hR⟩
      have h3 : (s (H * m₁ + ρ.val + H * j) - s (H * m₁ + ρ.val)) / u C R ≤
          (σ - s (H * m₁ + ρ.val)) / u C R :=
        div_le_div_of_nonneg_right (sub_le_sub_right (hsle _) _) hua.le
      have h4 := hJ j hj
      have h5 : (σ - s (H * m₁ + ρ.val)) / u C R < ε / 4 := hm₁
      rw [e]
      rw [Real.dist_eq, abs_lt] at h4 ⊢
      constructor <;> linarith [h4.1, h4.2]
    refine ⟨m₁ + J, fun m hm m' hm' => ?_⟩
    calc dist (((F.meanMatrix ^ (H * m + ρ.val)) *ᵥ w) R)
          (((F.meanMatrix ^ (H * m' + ρ.val)) *ᵥ w) R)
        ≤ dist (((F.meanMatrix ^ (H * m + ρ.val)) *ᵥ w) R) l +
          dist (((F.meanMatrix ^ (H * m' + ρ.val)) *ᵥ w) R) l := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hclose m hm) (hclose m' hm')
      _ = ε := add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨L, tendsto_inf_principal_residue_of_tendsto ρ hL⟩

open scoped Classical in
/-- **A modulus for the critical classes**: a positive number divisible by a period of every
critical class. -/
theorem exists_pos_forall_isPeriod_dvd (F : MonotonePolySystem V) :
    ∃ H : ℕ, 0 < H ∧ ∀ C : Set V, IsCriticalClass F.meanMatrix C →
      ∃ (c₀ : C) (h : ℕ),
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H := by
  have key : ∀ C : Set V, ∃ h : ℕ, 0 < h ∧ (IsCriticalClass F.meanMatrix C → ∃ c₀ : C,
      (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h) := by
    intro C
    by_cases hC : IsCriticalClass F.meanMatrix C
    · obtain ⟨x, hx⟩ := hC.1.nonempty
      have hirr : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsIrreducible := by
        have := DepthTail.isIrreducible_restrict F C hC.1
        rwa [DepthTail.restrictSystem_meanMatrix] at this
      obtain ⟨h, hh⟩ := Matrix.exists_isPeriod hirr ⟨x, hx⟩
      exact ⟨h, hh.pos, fun _ => ⟨⟨x, hx⟩, hh⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hC⟩
  choose h hpos hper using key
  refine ⟨∏ C ∈ criticalClasses F, h C, Finset.prod_pos fun C _ => hpos C, fun C hC => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hper C hC
  exact ⟨c₀, h C, hc₀, Finset.dvd_prod_of_mem h (by simpa [criticalClasses] using hC)⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A critical class with a positive power**: it has vectors `u`, `v`, positive on the class and
zero outside, fixed by the block from each side, with `u ⬝ v = 1`, and the powers of the block tend
to `v uᵀ`. Here the matrix is nonnegative. -/
theorem IsCriticalClass.exists_perron_pow_limit {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j)
    {C : Set V}
    (hC : DepthTail.IsCriticalClass M C)
    (hprim : ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (M ^ k) a b) :
    ∃ u v : V → ℝ, (∀ i ∈ C, 0 < u i) ∧ (∀ i ∈ C, 0 < v i) ∧ (∀ i, i ∉ C → u i = 0) ∧
      (∀ i, i ∉ C → v i = 0) ∧ u ᵥ* M.blockOn C = u ∧ M.blockOn C *ᵥ v = v ∧ u ⬝ᵥ v = 1 ∧
      ∀ a b, Tendsto (fun k => (M.blockOn C ^ k) a b) atTop (𝓝 (v a * u b)) := by
  classical
  obtain ⟨x, hx⟩ := hC.1.nonempty
  have : Nonempty V := ⟨x⟩
  obtain ⟨u, v, rho, hrho, hu, hv, hu0, hv0, hum, hvm, huv⟩ :=
    Matrix.exists_class_perron_pair hMnn hC.1
  have h1 := Matrix.spectralRadius_blockOn_class hMnn hC.1.nonempty hrho hu hu0 hum
  rw [hC.2] at h1
  have hrho1 : rho = 1 := ENNReal.ofReal_eq_one.1 h1.symm
  subst hrho1
  rw [one_smul] at hum hvm
  refine ⟨u, v, hu, hv, hu0, hv0, hum, hvm, huv, fun a b => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset V, (T : Set V) = C :=
    ⟨Finset.univ.filter (· ∈ C), by ext i; simp⟩
  subst hT
  obtain ⟨k, hk, hpos⟩ := hprim
  have split : ∀ g : V → ℝ, (∀ i, i ∉ T → g i = 0) → ∑ i, g i = ∑ a : T, g a := fun g hg => by
    rw [Finset.sum_coe_sort T g]
    exact (Finset.sum_subset (Finset.subset_univ T) fun i _ hi => hg i hi).symm
  have hBprim : (M.submatrix (Subtype.val : T → V) Subtype.val).IsPrimitive := by
    refine ⟨fun a b => hMnn _ _, k, hk, fun a b => ?_⟩
    exact @Matrix.IsClass.pow_pos_submatrix V _ _ M (↑T) (Finset.fintypeCoeSort T) hMnn hC.1 k a b
      (hpos a a.2 b b.2)
  have hlB : (fun a : T => u a) ᵥ* M.submatrix (Subtype.val : T → V) Subtype.val =
      (1 : ℝ) • fun a : T => u a := by
    funext b
    have e := congrFun hum b
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at e ⊢
    rw [← e, split _ fun i hi => by rw [hu0 i hi, zero_mul]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.submatrix_apply, Matrix.blockOn_of_mem a.2 b.2]
  have hBz : M.submatrix (Subtype.val : T → V) Subtype.val *ᵥ (fun a : T => v a) =
      (1 : ℝ) • fun a : T => v a := by
    funext a
    have e := congrFun hvm a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at e ⊢
    rw [← e, split _ fun i hi => by rw [hv0 i hi, mul_zero]]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.submatrix_apply, Matrix.blockOn_of_mem a.2 b.2]
  have hlz : (fun a : T => u a) ⬝ᵥ (fun a : T => v a) = 1 := by
    rw [← huv]
    simp only [dotProduct]
    exact (split (fun i => u i * v i) fun i hi => by rw [hu0 i hi, zero_mul]).symm
  have key := hBprim.tendsto_pow_apply_div_pow (fun a => hu a a.2) (fun a => hv a a.2) one_pos
    hlB hBz hlz
  by_cases ha : a ∈ T
  · by_cases hb : b ∈ T
    · have h := key ⟨a, ha⟩ ⟨b, hb⟩
      simp only [one_pow, div_one] at h
      refine h.congr fun k => ?_
      exact Matrix.pow_submatrix_eq_pow_blockOn M T k ⟨a, ha⟩ ⟨b, hb⟩
    · rw [hu0 b hb, mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, Matrix.mul_apply]
      exact (Finset.sum_eq_zero fun j _ => by
        rw [Matrix.blockOn_of_notMem_right hb, mul_zero]).symm
  · rw [hv0 a ha, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ', Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [Matrix.blockOn_of_notMem_left ha, zero_mul]).symm

end

end PricedGrammars.DepthTail
