/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.Primitive

/-!
# Powers of an irreducible matrix along multiples of its period

The limit of `ρ ^ (-h m) A ^ (h m)` for an irreducible nonnegative matrix `A` of period `h`, with
positive left and right eigenvectors `l`, `z` at `ρ` normalised by `l ⬝ᵥ z = 1`: at a coordinate it
reads a vector on the cyclic class of that coordinate. Two facts on limits along residue classes and
on sums over subsets are included.

## Main results

* `IsIrreducible.period_mul_sum_cyclicClass_eq_one`: each cyclic class carries the fraction `1 / h`
  of `l ⬝ᵥ z`.
* `IsIrreducible.tendsto_pow_period_mul_apply`: the limit at a vector whose class averages are
  all equal.
* `IsIrreducible.tendsto_pow_period_mul_mulVec`: the limit at every vector.
* `Filter.tendsto_inf_principal_residue_of_tendsto`: from the progression `H m + r` to the
  residue class.

## Modeling decisions

* The cyclic classes are a map `c : n → ZMod h` satisfying `IsCyclicClassMap`.
* The eigenvectors and their normalisation are hypotheses, not constructed here.

## Scope

* No rate of convergence.

## Tags

Perron–Frobenius, period, cyclic class
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Every cyclic class carries the fraction `1 / h`.** For an irreducible `A` with cyclic
class map `c` into `ZMod h`, and `l A = ρ l`, `A z = ρ z`, `l ⬝ᵥ z = 1`, `ρ > 0`: `h` times the
sum of `l S * z S` over the class `i` is `1`. -/
theorem IsIrreducible.period_mul_sum_cyclicClass_eq_one {A : Matrix n n ℝ} (hirr : A.IsIrreducible)
    {i₀ : n} {h : ℕ} [NeZero h]
    {c : n → ZMod h} (hc : A.IsCyclicClassMap i₀ h c) {l z : n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hlA : l ᵥ* A = ρ • l) (hAz : A *ᵥ z = ρ • z) (hn : l ⬝ᵥ z = 1) (i : ZMod h) :
    (h : ℝ) * ∑ S, (if c S = i then l S * z S else 0) = 1 := by
  set W : ZMod h → ℝ := fun i => ∑ S, (if c S = i then l S * z S else 0) with hW
  have hstep : ∀ i, W (i + 1) = W i := fun i => by
    refine mul_left_cancel₀ hρ.ne' ?_
    have e1 : ρ * W (i + 1) = ∑ T, ∑ R, (if c T = i + 1 then l R * A R T * z T else 0) := by
      rw [hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : c T = i + 1
      · have := congrFun hlA T
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
        simp only [hT, if_true]
        rw [← mul_assoc, ← this, Finset.sum_mul]
      · simp [hT]
    have e2 : ρ * W i = ∑ R, ∑ T, (if c R = i then l R * A R T * z T else 0) := by
      rw [hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hR : c R = i
      · have := congrFun hAz R
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
        simp only [hR, if_true]
        rw [mul_left_comm, ← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by ring
      · simp [hR]
    rw [e1, e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ => ?_
    by_cases hz : c T = c R + 1
    · simp [hz]
    · simp [hc.apply_eq_zero_of_ne hirr hz]
  have hconst : ∀ k : ℕ, W (k : ZMod h) = W 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  have hall : ∀ j, W j = W 0 := fun j => by simpa using hconst j.val
  have hsum : ∑ j, W j = 1 := by
    rw [hW, Finset.sum_comm, ← hn]
    exact Finset.sum_congr rfl fun S _ => by simp
  rw [Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  change (h : ℝ) * W i = 1
  rw [hall i, hsum]

/-- **Powers along multiples of the period, at a balanced vector.** With `A` irreducible of period
`h`, `c` a cyclic class map into `ZMod h`, `ρ > 0`, and positive `l`, `z` with `l A = ρ l`,
`A z = ρ z` and `l ⬝ᵥ z = 1`: if `h` times the sum of `l S * x S` over each cyclic class equals `θ`,
then `ρ ^ (-h m) (A ^ (h m) x) R` tends to `θ z R`. -/
theorem IsIrreducible.tendsto_pow_period_mul_apply {A : Matrix n n ℝ} (hirr : A.IsIrreducible)
    {i₀ : n} {h : ℕ}
    (hper : A.IsPeriod i₀ h) {c : n → ZMod h} (hc : A.IsCyclicClassMap i₀ h c) {l z : n → ℝ}
    {ρ : ℝ} (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ)
    (hlA : l ᵥ* A = ρ • l) (hAz : A *ᵥ z = ρ • z) (hn : l ⬝ᵥ z = 1) {x : n → ℝ} {θ : ℝ}
    (hx : ∀ i, (h : ℝ) * ∑ S, (if c S = i then l S * x S else 0) = θ) (R : n) :
    Tendsto (fun m : ℕ => (ρ ^ (h * m))⁻¹ * (A ^ (h * m) *ᵥ x) R) atTop (𝓝 (θ * z R)) := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hh : (0 : ℝ) < h := Nat.cast_pos.2 hper.pos
  set i := c R
  set B : Matrix {S // c S = i} {S // c S = i} ℝ :=
    (A ^ h).submatrix Subtype.val Subtype.val with hB
  have hzero : ∀ m, h ∣ m → ∀ (T : {S // c S = i}) (S : n), c S ≠ i → (A ^ m) T S = 0 :=
    fun m hm T S hS => hc.pow_apply_eq_zero_of_ne hirr hm (by rw [T.2]; exact Ne.symm hS)
  have split : ∀ g : n → ℝ, (∀ S, c S ≠ i → g S = 0) →
      ∑ S, g S = ∑ S : {S // c S = i}, g S := fun g hg => by
    rw [← Finset.sum_subtype (Finset.univ.filter (c · = i)) (by simp) g]
    exact (Finset.sum_filter_of_ne fun S _ hS => by_contra fun h' => hS (hg S h')).symm
  have hpow : ∀ m, B ^ m = (A ^ (h * m)).submatrix Subtype.val Subtype.val := fun m => by
    induction m with
    | zero => ext a b; simp [Matrix.one_apply, Subtype.ext_iff]
    | succ m ih =>
      ext a b
      rw [pow_succ, ih, Matrix.mul_apply, Nat.mul_succ, pow_add, Matrix.submatrix_apply,
        Matrix.mul_apply, split _ fun S hS => by rw [hzero _ (dvd_mul_right _ _) a S hS, zero_mul]]
      rfl
  have hBprim : B.IsPrimitive := by
    obtain ⟨K, hK⟩ := hc.exists_pow_pow_apply_pos_of_le hirr hper
    refine ⟨fun a b => Matrix.pow_apply_nonneg hirr.nonneg _ _ _, K + 1, K.succ_pos, fun a b => ?_⟩
    rw [hpow, pow_mul]
    exact hK _ K.le_succ _ _ (a.2.trans b.2.symm)
  have hAhz : ∀ k, A ^ k *ᵥ z = ρ ^ k • z := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have hAhl : ∀ k, l ᵥ* A ^ k = ρ ^ k • l := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hlA, smul_smul,
        pow_succ]
  have key := hBprim.tendsto_pow_mulVec (l := fun S => h * l S) (z := fun S => z S) (ρ := ρ ^ h)
    (fun S => mul_pos hh (hl S)) (fun S => hz S) (pow_pos hρ h)
    (funext fun b => by
      have e := congrFun (hAhl h) b
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [mul_left_comm, ← e, split _ fun S hS => by
        rw [hc.pow_apply_eq_zero_of_ne hirr dvd_rfl (by rw [b.2]; exact hS), mul_zero],
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [hB, Matrix.submatrix_apply]; ring)
    (funext fun a => by
      have e := congrFun (hAhz h) a
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [← e, split _ fun S hS => by rw [hzero h dvd_rfl a S hS, zero_mul]]
      rfl)
    (by
      have e := period_mul_sum_cyclicClass_eq_one hirr hc hρ hlA hAz hn i
      rw [split _ fun S hS => by simp [hS], Finset.mul_sum] at e
      rw [← e]
      exact Finset.sum_congr rfl fun S _ => by simp [S.2, mul_assoc])
    fun S => x S
  have hθ : (fun S : {S // c S = i} => (h : ℝ) * l S) ⬝ᵥ (fun S => x S) = θ := by
    rw [← hx i, split _ fun S hS => by simp [hS], Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by simp [S.2, mul_assoc]
  rw [hθ] at key
  refine (tendsto_pi_nhds.1 key ⟨R, rfl⟩).congr fun m => ?_
  rw [hpow, Pi.smul_apply, smul_eq_mul, ← pow_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [split _ fun S hS => by rw [hzero _ (dvd_mul_right _ _) ⟨R, rfl⟩ S hS, zero_mul]]
  rfl

/-- **Powers along multiples of the period, at every vector**: `ρ ^ (-h m) (A ^ (h m) x) R` tends to
`h` times the sum of `l S * x S` over the cyclic class of `R`, times `z R`. Here `A` is irreducible
of period `h` with cyclic class map `c`, `ρ > 0`, and `l`, `z` are positive left and right
eigenvectors of `A` at `ρ` with `l ⬝ᵥ z = 1`. -/
theorem IsIrreducible.tendsto_pow_period_mul_mulVec {A : Matrix n n ℝ} (hirr : A.IsIrreducible)
    {i₀ : n} {h : ℕ}
    (hper : A.IsPeriod i₀ h) {c : n → ZMod h} (hc : A.IsCyclicClassMap i₀ h c) {l z : n → ℝ}
    {ρ : ℝ} (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ)
    (hlA : l ᵥ* A = ρ • l) (hAz : A *ᵥ z = ρ • z) (hn : l ⬝ᵥ z = 1) (x : n → ℝ) (R : n) :
    Tendsto (fun m : ℕ => (ρ ^ (h * m))⁻¹ * (A ^ (h * m) *ᵥ x) R) atTop
      (𝓝 ((h : ℝ) * (∑ S, (if c S = c R then l S * x S else 0)) * z R)) := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hh : (0 : ℝ) < h := Nat.cast_pos.2 hper.pos
  set i := c R
  set B : Matrix {S // c S = i} {S // c S = i} ℝ :=
    (A ^ h).submatrix Subtype.val Subtype.val with hB
  have hzero : ∀ m, h ∣ m → ∀ (T : {S // c S = i}) (S : n), c S ≠ i → (A ^ m) T S = 0 :=
    fun m hm T S hS => hc.pow_apply_eq_zero_of_ne hirr hm (by rw [T.2]; exact Ne.symm hS)
  have split : ∀ g : n → ℝ, (∀ S, c S ≠ i → g S = 0) →
      ∑ S, g S = ∑ S : {S // c S = i}, g S := fun g hg => by
    rw [← Finset.sum_subtype (Finset.univ.filter (c · = i)) (by simp) g]
    exact (Finset.sum_filter_of_ne fun S _ hS => by_contra fun h' => hS (hg S h')).symm
  have hpow : ∀ m, B ^ m = (A ^ (h * m)).submatrix Subtype.val Subtype.val := fun m => by
    induction m with
    | zero => ext a b; simp [Matrix.one_apply, Subtype.ext_iff]
    | succ m ih =>
      ext a b
      rw [pow_succ, ih, Matrix.mul_apply, Nat.mul_succ, pow_add, Matrix.submatrix_apply,
        Matrix.mul_apply, split _ fun S hS => by rw [hzero _ (dvd_mul_right _ _) a S hS, zero_mul]]
      rfl
  have hBprim : B.IsPrimitive := by
    obtain ⟨K, hK⟩ := hc.exists_pow_pow_apply_pos_of_le hirr hper
    refine ⟨fun a b => Matrix.pow_apply_nonneg hirr.nonneg _ _ _, K + 1, K.succ_pos, fun a b => ?_⟩
    rw [hpow, pow_mul]
    exact hK _ K.le_succ _ _ (a.2.trans b.2.symm)
  have hAhz : ∀ k, A ^ k *ᵥ z = ρ ^ k • z := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have hAhl : ∀ k, l ᵥ* A ^ k = ρ ^ k • l := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hlA, smul_smul,
        pow_succ]
  have key := hBprim.tendsto_pow_mulVec (l := fun S => h * l S) (z := fun S => z S) (ρ := ρ ^ h)
    (fun S => mul_pos hh (hl S)) (fun S => hz S) (pow_pos hρ h)
    (funext fun b => by
      have e := congrFun (hAhl h) b
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [mul_left_comm, ← e, split _ fun S hS => by
        rw [hc.pow_apply_eq_zero_of_ne hirr dvd_rfl (by rw [b.2]; exact hS), mul_zero],
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [hB, Matrix.submatrix_apply]; ring)
    (funext fun a => by
      have e := congrFun (hAhz h) a
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e ⊢
      rw [← e, split _ fun S hS => by rw [hzero h dvd_rfl a S hS, zero_mul]]
      rfl)
    (by
      have e := period_mul_sum_cyclicClass_eq_one hirr hc hρ hlA hAz hn i
      rw [split _ fun S hS => by simp [hS], Finset.mul_sum] at e
      rw [← e]
      exact Finset.sum_congr rfl fun S _ => by simp [S.2, mul_assoc])
    fun S => x S
  have hθ : (fun S : {S // c S = i} => (h : ℝ) * l S) ⬝ᵥ (fun S => x S) =
      (h : ℝ) * ∑ S, (if c S = i then l S * x S else 0) := by
    rw [split _ fun S hS => by simp [hS], Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by simp [S.2, mul_assoc]
  rw [hθ] at key
  refine (tendsto_pi_nhds.1 key ⟨R, rfl⟩).congr fun m => ?_
  rw [hpow, Pi.smul_apply, smul_eq_mul, ← pow_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [split _ fun S hS => by rw [hzero _ (dvd_mul_right _ _) ⟨R, rfl⟩ S hS, zero_mul]]
  rfl

end Matrix

namespace Filter

/-- If `f` converges along the progression `H m + ρ.val`, then it converges along the large `n`
of residue `ρ` modulo `H`. -/
theorem tendsto_inf_principal_residue_of_tendsto {α : Type*} {H : ℕ} [NeZero H] (ρ : ZMod H)
    {f : ℕ → α}
    {l : Filter α} (h : Tendsto (fun m : ℕ => f (H * m + ρ.val)) atTop l) :
    Tendsto f (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = ρ}) l := by
  intro s hs
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (h hs)
  rw [Filter.mem_map, mem_inf_principal]
  refine eventually_atTop.2 ⟨H * m₀ + ρ.val, fun n hn hnρ => ?_⟩
  have hmod : n % H = ρ.val := by
    have := congrArg ZMod.val (show (n : ZMod H) = ρ from hnρ)
    rwa [ZMod.val_natCast] at this
  have hn' : H * (n / H) + ρ.val = n := by rw [← hmod]; exact Nat.div_add_mod n H
  have hm : m₀ ≤ n / H := by
    by_contra hlt
    have hlt := Nat.lt_of_not_le hlt
    have h3 : H * (n / H + 1) ≤ H * m₀ := Nat.mul_le_mul_left H hlt
    have h4 : ρ.val < H := ZMod.val_lt ρ
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  have : f (H * (n / H) + ρ.val) ∈ s := hm₀ _ hm
  rw [hn'] at this
  exact this

end Filter

namespace Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The sum of a nonnegative function over a subset is at most its sum over all of `V`. -/
theorem sum_coe_set_le_sum_univ {C : Set V} [Fintype C] (f : V → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∑ b : C, f b ≤ ∑ S, f S := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => hf S

end Finset
