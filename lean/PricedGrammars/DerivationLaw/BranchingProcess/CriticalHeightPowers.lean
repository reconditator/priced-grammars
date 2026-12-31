/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.PrincipalBlockPowers
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Pricing.ZeroChargeChart

/-!
# Critical classes and critical height of a matrix power

For a nonnegative matrix `M` of spectral radius at most one, a critical class of `M ^ H` lies in
a critical class of `M`, and a rule of a critical class of `M` with a closed walk of length `H`
lies in a critical class of `M ^ H` inside it. When every rule of every critical class has such a
walk, the critical height of every rule is the same for `M ^ H` as for `M`.

## Main results

* `PricedGrammars.DepthTail.exists_isCriticalClass_of_pow` — a critical class of `M ^ H` lies in a
  critical class of `M`.
* `PricedGrammars.DepthTail.IsCriticalClass.exists_pow_of_loop` — a rule of a critical class of
  `M` with a closed walk of length `H` lies in a critical class of `M ^ H`.
* `PricedGrammars.DepthTail.ruleHeight_pow_of_loop` — the critical height of a rule for `M ^ H` is
  that for `M`, when every rule of every critical class of `M` has a closed walk of length `H`.

## Modeling decisions

* A closed walk of length `H` at `c` is `0 < (M ^ H) c c`.
* The critical height of a rule is `ruleHeight`.

## Scope

* Nonnegative matrices of spectral radius at most one, and `H > 0`.
* The equality of critical heights asks for a closed walk of length `H` at every rule of every
  critical class.
-/

@[expose] public section

open PricedGrammars Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- The spectral radius of a positive power of a matrix of spectral radius at most one is at most
one. -/
theorem spectralRadius_pow_le_one (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {H : ℕ}
    (hH : 0 < H) : spectralRadius ℂ ((M ^ H).map Complex.ofReal) ≤ 1 := by
  rw [← Matrix.map_ofReal_pow]
  exact (ZeroCharge.spectralRadius_pow_le_pow _ hH).trans (pow_le_one' hrad H)

end Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- **A critical class of `M ^ H` lies in a critical class of `M`.** Here `M` is nonnegative with
spectral radius at most one, and `H > 0`. -/
theorem exists_isCriticalClass_of_pow (hM : ∀ i j, 0 ≤ M i j)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H) {C' : Set V}
    (hC' : DepthTail.IsCriticalClass (M ^ H) C') :
    ∃ C, DepthTail.IsCriticalClass M C ∧ C' ⊆ C := by
  obtain ⟨x, hx⟩ := hC'.1.nonempty
  have hne : Nonempty V := ⟨x⟩
  have hxx : M.Reachable x x := Reachable.of_pow hH (hC'.1.connected x hx x hx)
  obtain ⟨C, hCd⟩ : ∃ C : Set V, C = {y | M.Reachable x y ∧ M.Reachable y x} := ⟨_, rfl⟩
  have hCl : M.IsClass C := by rw [hCd]; exact isClass_setOf_reachable hM hxx
  have hsub : C' ⊆ C := fun y hy => by
    rw [hCd]
    exact ⟨Reachable.of_pow hH (hC'.1.connected x hx y hy),
      Reachable.of_pow hH (hC'.1.connected y hy x hx)⟩
  refine ⟨C, ⟨hCl, ?_⟩, hsub⟩
  rw [spectralRadius_eq_one_iff_realRadius]
  have hBnn := Matrix.blockOn_nonneg hM C
  refine le_antisymm ((Matrix.realRadius_le_one_iff _).2
    ((Matrix.spectralRadius_blockOn_le hM C).trans hrad)) (not_lt.1 fun hlt => ?_)
  obtain ⟨h, hh, hBh⟩ := (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt hBnn one_pos).1 hlt
  simp only [one_mul] at hBh
  have hP : ∀ k i, ((M.blockOn C) ^ k *ᵥ h) i ≤ h i := fun k => by
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (Matrix.mulVec_mono hBnn ih i).trans (hBh i).le
  obtain ⟨H', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have hPH : ∀ i, ((M.blockOn C) ^ (H' + 1) *ᵥ h) i < h i := fun i => by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (Matrix.mulVec_mono hBnn (hP H') i).trans_lt (hBh i)
  have hNnn : ∀ i j, 0 ≤ ((M ^ (H' + 1)).blockOn C') i j :=
    Matrix.blockOn_nonneg (Matrix.pow_apply_nonneg hM (H' + 1)) C'
  have hlt' : ((M ^ (H' + 1)).blockOn C').realRadius < 1 := by
    refine (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt hNnn one_pos).2 ⟨h, hh, fun i => ?_⟩
    rw [one_mul]
    by_cases hi : i ∈ C'
    · refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) (hPH i)
      change ((M ^ (H' + 1)).blockOn C') i j * h j ≤ ((M.blockOn C) ^ (H' + 1)) i j * h j
      by_cases hj : j ∈ C'
      · rw [Matrix.blockOn_of_mem hi hj]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_blockOn hM hCl (H' + 1) (hsub hi) (hsub hj))
          (hh j).le
      · rw [Matrix.blockOn_of_notMem_right hj, zero_mul]
        exact mul_nonneg (Matrix.pow_apply_nonneg hBnn (H' + 1) i j) (hh j).le
    · have hz : (((M ^ (H' + 1)).blockOn C') *ᵥ h) i = 0 :=
        Finset.sum_eq_zero fun j _ => by
          change ((M ^ (H' + 1)).blockOn C') i j * h j = 0
          rw [Matrix.blockOn_of_notMem_left hi, zero_mul]
      rw [hz]; exact hh i
  have h1 := (spectralRadius_eq_one_iff_realRadius _).1 hC'.2
  rw [h1] at hlt'
  exact lt_irrefl _ hlt'

open scoped Classical in
/-- **A rule of a critical class of `M` with a closed walk of length `H` lies in a critical class of
`M ^ H`**, inside its class. Here `M` is nonnegative with spectral radius at most one, and `H > 0`.
-/
theorem IsCriticalClass.exists_pow_of_loop (hM : ∀ i j, 0 ≤ M i j)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H) {C : Set V}
    (hC : DepthTail.IsCriticalClass M C) {x : V} (hx : x ∈ C) (hloop : 0 < (M ^ H) x x) :
    ∃ C', DepthTail.IsCriticalClass (M ^ H) C' ∧ x ∈ C' ∧ C' ⊆ C := by
  have hne : Nonempty V := ⟨x⟩
  have hN : ∀ i j, 0 ≤ (M ^ H) i j := Matrix.pow_apply_nonneg hM H
  have hxx : (M ^ H).Reachable x x := Matrix.reachable_of_apply_pos hloop
  obtain ⟨C', hCd⟩ : ∃ C' : Set V, C' = {y | (M ^ H).Reachable x y ∧ (M ^ H).Reachable y x} :=
    ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ C' ↔ (M ^ H).Reachable x y ∧ (M ^ H).Reachable y x := fun y => by
    rw [hCd]; rfl
  have hCl : (M ^ H).IsClass C' := by rw [hCd]; exact isClass_setOf_reachable hN hxx
  have hxC' : x ∈ C' := (hmem x).2 ⟨hxx, hxx⟩
  have hsub : C' ⊆ C := fun y hy =>
    hC.1.maximal y ⟨x, hx, Reachable.of_pow hH ((hmem y).1 hy).2⟩
      ⟨x, hx, Reachable.of_pow hH ((hmem y).1 hy).1⟩
  refine ⟨C', ⟨hCl, ?_⟩, hxC', hsub⟩
  rw [spectralRadius_eq_one_iff_realRadius]
  have hN' : ∀ i j, 0 ≤ ((M ^ H).blockOn C') i j := Matrix.blockOn_nonneg hN C'
  refine le_antisymm ((Matrix.realRadius_le_one_iff _).2
    ((Matrix.spectralRadius_blockOn_le hN C').trans (spectralRadius_pow_le_one hrad hH))) ?_
  -- the right Perron vector of the class of `M`
  obtain ⟨u, v, rho, hrho, hu, hv, hu0, hv0, hum, hvm, huv⟩ :=
    Matrix.exists_class_perron_pair hM hC.1
  have h1 := Matrix.spectralRadius_blockOn_class hM hC.1.nonempty hrho hu hu0 hum
  rw [hC.2] at h1
  have hrho1 : rho = 1 := ENNReal.ofReal_eq_one.1 h1.symm
  subst hrho1
  rw [one_smul] at hvm
  have hBk : ∀ k, (M.blockOn C) ^ k *ᵥ v = v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hvm]
  have hvnn : ∀ i, 0 ≤ v i := fun i => by
    by_cases hi : i ∈ C
    · exact (hv i hi).le
    · rw [hv0 i hi]
  obtain ⟨v', hv'⟩ : ∃ v' : V → ℝ, ∀ i, v' i = if i ∈ C' then v i else 0 := ⟨_, fun _ => rfl⟩
  have hv'0 : ∀ i, 0 ≤ v' i := fun i => by
    rw [hv']; split_ifs
    · exact hvnn i
    · exact le_rfl
  have hv'ne : v' ≠ 0 := fun h0 => by
    have h2 := congrFun h0 x
    rw [hv', if_pos hxC'] at h2
    exact (hv x hx).ne' h2
  refine Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg hN' hv'0 hv'ne zero_le_one fun i => ?_
  rw [one_mul]
  by_cases hi : i ∈ C'
  · have h2 : v' i = ((M.blockOn C) ^ H *ᵥ v) i := by rw [hBk H, hv', if_pos hi]
    rw [h2]
    refine Finset.sum_le_sum fun j _ => ?_
    change ((M.blockOn C) ^ H) i j * v j ≤ ((M ^ H).blockOn C') i j * v' j
    by_cases hj : j ∈ C'
    · rw [Matrix.blockOn_of_mem hi hj, hv', if_pos hj]
      exact mul_le_mul_of_nonneg_right (pow_blockOn_le_pow hM C H i j) (hvnn j)
    · have hz : ((M.blockOn C) ^ H) i j * v j = 0 := by
        by_contra hne'
        have hBnn : 0 ≤ ((M.blockOn C) ^ H) i j :=
          Matrix.pow_apply_nonneg (Matrix.blockOn_nonneg hM C) H i j
        have h3 : 0 < ((M.blockOn C) ^ H) i j :=
          lt_of_le_of_ne hBnn fun h0 => hne' (by rw [← h0, zero_mul])
        have hjC : j ∈ C := by
          by_contra hjC
          exact hne' (by rw [hv0 j hjC, mul_zero])
        have h4 : (M ^ H).Reachable i j :=
          Matrix.reachable_of_apply_pos (h3.trans_le (pow_blockOn_le_pow hM C H i j))
        have h5 : (M ^ H).Reachable j i :=
          reachable_pow_symm hM hH h4 (hC.1.connected j hjC i (hsub hi))
        exact hj ((hmem j).2 ⟨((hmem i).1 hi).1.trans hN h4, h5.trans hN ((hmem i).1 hi).2⟩)
      rw [hz, Matrix.blockOn_of_notMem_right hj, zero_mul]
  · rw [hv', if_neg hi]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hN' i j) (hv'0 j)

/-- When every rule of every critical class of `M` has a closed walk of length `H`,
`k ≤ ruleHeight (M ^ H) R` if and only if `k ≤ ruleHeight M R`. Here `M` is nonnegative with
spectral radius at most one, and `H > 0`. -/
theorem le_ruleHeight_pow_iff_of_loop (hM : ∀ i j, 0 ≤ M i j)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass M C → ∀ c ∈ C, 0 < (M ^ H) c c) :
    ∀ k R, k ≤ ruleHeight (M ^ H) R ↔ k ≤ ruleHeight M R := by
  have hN : ∀ i j, 0 ≤ (M ^ H) i j := Matrix.pow_apply_nonneg hM H
  intro k
  induction k with
  | zero => exact fun R => ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    intro R
    constructor
    · intro h
      obtain ⟨C', hC', c, hc, hRc, hrest⟩ := (add_one_le_ruleHeight_iff hN).1 h
      obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_pow hM hrad hH hC'
      refine (add_one_le_ruleHeight_iff hM).2 ⟨C, hC, c, hsub hc, Reachable.of_pow hH hRc, ?_⟩
      rcases hrest with h0 | ⟨S, hS, hcS, hDS⟩
      · exact Or.inl h0
      · refine Or.inr ⟨S, fun hSC => hS (hC'.1.maximal S ⟨c, hc, ?_⟩ ⟨c, hc, hcS⟩),
          Reachable.of_pow hH hcS, (ih S).1 hDS⟩
        exact reachable_pow_symm hM hH hcS (hC.1.connected S hSC c (hsub hc))
    · intro h
      obtain ⟨C, hC, c, hc, hRc, hrest⟩ := (add_one_le_ruleHeight_iff hM).1 h
      obtain ⟨x, hx, hRx⟩ := IsClass.exists_reachable_pow hM hH hC.1 hc hRc
      obtain ⟨C', hC', hxC', hsub⟩ :=
        IsCriticalClass.exists_pow_of_loop hM hrad hH hC hx (hloop C hC x hx)
      refine (add_one_le_ruleHeight_iff hN).2 ⟨C', hC', x, hxC', hRx, ?_⟩
      rcases hrest with h0 | ⟨S, hS, hcS, hDS⟩
      · exact Or.inl h0
      · cases k with
        | zero => exact Or.inl rfl
        | succ k' =>
          obtain ⟨C₂, hC₂, c₂, hc₂, hSc₂, hrest₂⟩ := (add_one_le_ruleHeight_iff hM).1 hDS
          have hc₂C : c₂ ∉ C := fun h2 => hS (hC.1.maximal S ⟨c₂, h2, hSc₂⟩ ⟨c, hc, hcS⟩)
          have hxc₂ : M.Reachable x c₂ :=
            ((hC.1.connected x hx c hc).trans hM hcS).trans hM hSc₂
          obtain ⟨x₂, hx₂, hxx₂⟩ := IsClass.exists_reachable_pow hM hH hC₂.1 hc₂ hxc₂
          have hx₂C : x₂ ∉ C := fun h2 => hc₂C (hC.1.maximal c₂
            ⟨x₂, h2, hC₂.1.connected c₂ hc₂ x₂ hx₂⟩ ⟨x₂, h2, hC₂.1.connected x₂ hx₂ c₂ hc₂⟩)
          have hD₂ : k' + 1 ≤ ruleHeight M x₂ :=
            (add_one_le_ruleHeight_iff hM).2
              ⟨C₂, hC₂, c₂, hc₂, hC₂.1.connected x₂ hx₂ c₂ hc₂, hrest₂⟩
          exact Or.inr ⟨x₂, fun h2 => hx₂C (hsub h2), hxx₂, (ih x₂).2 hD₂⟩

/-- When every rule of every critical class of `M` has a closed walk of length `H`, the critical
height of a rule for `M ^ H` is that for `M`. Here `M` is nonnegative with spectral radius at most
one, and `H > 0`. -/
theorem ruleHeight_pow_of_loop (hM : ∀ i j, 0 ≤ M i j)
    (hrad : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass M C → ∀ c ∈ C, 0 < (M ^ H) c c) (R : V) :
    ruleHeight (M ^ H) R = ruleHeight M R := by
  exact le_antisymm ((le_ruleHeight_pow_iff_of_loop hM hrad hH hloop _ R).1 le_rfl)
    ((le_ruleHeight_pow_iff_of_loop hM hrad hH hloop _ R).2 le_rfl)

end PricedGrammars.DepthTail
