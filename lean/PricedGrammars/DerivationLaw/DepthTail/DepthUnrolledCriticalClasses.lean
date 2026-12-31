/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.Classical.NonnegMatrix.OwnRate
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues

/-!
# Critical classes and critical heights under unrolling by depth

This module compares the classes of a polynomial system with those of the system unrolled by depth
modulo `H`. Classes of the unrolled system lie over classes of the system with the same radius, and
every class of positive radius lifts. Hence critical classes, reducible criticality, the branching
condition and the critical height of a rule carry over.

## Main results

* `IsCriticalClass.exists_depthUnrolledMod` — every critical class lifts to the unrolled system.
* `exists_isClass_depthUnrolledMod_radius` — over a class of radius `ρ > 0` there is, through every
  pair `(c, i)` with `c` in the class, a class of radius `ρ`.
* `exists_isClass_of_depthUnrolledMod` — a class of the unrolled system lies over a class of the
  system with the same radius.
* `exists_isCriticalClass_of_depthUnrolledMod` — a critical class of the unrolled system lies over a
  critical class of the system.
* `reducibleCritical_depthUnrolledMod` — the unrolled system of a reducible critical system is
  reducible critical.
* `le_ruleHeight_depthUnrolledMod_iff` — the pair `(R, i)` has the critical height of `R`.
* `ruleHeight_depthUnrolledMod` — the critical height of a pair in the unrolled system is that of
  its rule.

## Modeling decisions

* The unrolled system is `MonotonePolySystem.depthUnrolledMod`, on pairs of a rule and a residue.

## Scope

* Finite systems.

## Tags

critical class, spectral radius, critical height, depth residue
-/

@[expose] public section

open Matrix MonotonePolySystem

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V] (H : ℕ) [NeZero H]

open scoped Classical in
/-- **Every critical class lifts to the unrolled system**: for a rule `c` of a critical class
`C` and every residue `i` there is a critical class of the unrolled system that holds `(c, i)`
and lies over `C`. -/
theorem IsCriticalClass.exists_depthUnrolledMod {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {c : V}
    (hc : c ∈ C) (i : ZMod H) :
    ∃ Ct : Set (V × ZMod H), IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧ (c, i) ∈ Ct ∧
      ∀ p ∈ Ct, p.1 ∈ C := by
  have hM := F.meanMatrix_nonneg
  have hMt := (depthUnrolledMod F H).meanMatrix_nonneg
  obtain ⟨l, hl, hpos⟩ := hC.1.connected c hc c hc
  have h1 : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (c, i) (c, i + l) :=
    ⟨l, hl, meanMatrix_depthUnrolledMod_pow_pos F H hpos i⟩
  have h00 : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (c, i) (c, i) :=
    Matrix.Reachable.trans hMt h1 (reachable_depthUnrolledMod_symm F H hC.1 hc hc h1)
  obtain ⟨Ct, hCtdef⟩ : ∃ Ct : Set (V × ZMod H), ∀ q, q ∈ Ct ↔
      (Matrix.Reachable (depthUnrolledMod F H).meanMatrix (c, i) q ∧
        Matrix.Reachable (depthUnrolledMod F H).meanMatrix q (c, i)) :=
    ⟨{q | Matrix.Reachable (depthUnrolledMod F H).meanMatrix (c, i) q ∧
      Matrix.Reachable (depthUnrolledMod F H).meanMatrix q (c, i)}, fun _ => Iff.rfl⟩
  have hp₀ : (c, i) ∈ Ct := (hCtdef _).2 ⟨h00, h00⟩
  have hsub : ∀ p ∈ Ct, p.1 ∈ C := fun p hp =>
    hC.1.maximal p.1 ⟨c, hc, reachable_fst_of_depthUnrolledMod F H ((hCtdef p).1 hp).2⟩
      ⟨c, hc, reachable_fst_of_depthUnrolledMod F H ((hCtdef p).1 hp).1⟩
  have hclass : (depthUnrolledMod F H).meanMatrix.IsClass Ct :=
    ⟨⟨(c, i), hp₀⟩,
      fun a ha b hb => Matrix.Reachable.trans hMt ((hCtdef a).1 ha).2 ((hCtdef b).1 hb).1,
      fun x ⟨c1, hc1, hxc⟩ ⟨c2, hc2, hcx⟩ => (hCtdef x).2
        ⟨Matrix.Reachable.trans hMt ((hCtdef c2).1 hc2).1 hcx,
          Matrix.Reachable.trans hMt hxc ((hCtdef c1).1 hc1).2⟩⟩
  have hedge : ∀ (R S : V) (j : ZMod H), R ∈ C → (S, j) ∈ Ct → 0 < F.meanMatrix R S →
      (R, j - 1) ∈ Ct := by
    intro R S j hR hq hpos
    have hSC : S ∈ C := hsub _ hq
    have hr : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (R, j - 1) (S, j) :=
      Matrix.reachable_of_apply_pos (by
        rw [meanMatrix_depthUnrolledMod_apply, if_pos (sub_add_cancel j 1).symm]; exact hpos)
    exact hclass.maximal _ ⟨_, hq, hr⟩ ⟨_, hq, reachable_depthUnrolledMod_symm F H hC.1 hR hSC hr⟩
  refine ⟨Ct, ⟨hclass, ?_⟩, hp₀, hsub⟩
  obtain ⟨u, v, rho, hrho, hu, hv, hu0, hv0, hum, hvm, huv⟩ :=
    Matrix.exists_class_perron_pair hM hC.1
  have hne : Nonempty V := ⟨c⟩
  have hr1 := Matrix.spectralRadius_blockOn_class hM hC.1.nonempty hrho hu hu0 hum
  rw [hC.2] at hr1
  have hrho1 : rho = 1 := ENNReal.ofReal_eq_one.1 hr1.symm
  subst hrho1
  rw [one_smul] at hum
  have hneT : Nonempty (V × ZMod H) := ⟨(c, i)⟩
  have key : Matrix.vecMul (fun q : V × ZMod H => if q ∈ Ct then u q.1 else 0)
      (Matrix.blockOn (depthUnrolledMod F H).meanMatrix Ct) =
      (1 : ℝ) • (fun q : V × ZMod H => if q ∈ Ct then u q.1 else 0) := by
    funext ⟨S, j⟩
    rw [one_smul]
    change ∑ p : V × ZMod H, (if p ∈ Ct then u p.1 else 0) *
      Matrix.blockOn (depthUnrolledMod F H).meanMatrix Ct p (S, j) = if (S, j) ∈ Ct then u S else 0
    by_cases hq : (S, j) ∈ Ct
    · rw [if_pos hq, Fintype.sum_prod_type]
      have hSC : S ∈ C := hsub _ hq
      have hin : ∀ R : V, ∑ i' : ZMod H, (if (R, i') ∈ Ct then u R else 0) *
          Matrix.blockOn (depthUnrolledMod F H).meanMatrix Ct (R, i') (S, j) =
          u R * Matrix.blockOn F.meanMatrix C R S := by
        intro R
        rw [Finset.sum_eq_single (j - 1)]
        · by_cases hR : R ∈ C
          · rw [Matrix.blockOn_of_mem hR hSC]
            rcases (hM R S).eq_or_lt with h0 | hpos
            · have hz : Matrix.blockOn (depthUnrolledMod F H).meanMatrix Ct (R, j - 1) (S, j) = 0 :=
                by
                by_cases hmem : (R, j - 1) ∈ Ct
                · rw [Matrix.blockOn_of_mem hmem hq, meanMatrix_depthUnrolledMod_apply,
                    if_pos (sub_add_cancel j 1).symm, ← h0]
                · exact Matrix.blockOn_of_notMem_left hmem
              rw [hz, ← h0, mul_zero, mul_zero]
            · have hmem := hedge R S j hR hq hpos
              rw [if_pos hmem, Matrix.blockOn_of_mem hmem hq, meanMatrix_depthUnrolledMod_apply,
                if_pos (sub_add_cancel j 1).symm]
          · rw [hu0 R hR]; simp
        · intro i' _ hi'
          have hz : Matrix.blockOn (depthUnrolledMod F H).meanMatrix Ct (R, i') (S, j) = 0 := by
            by_cases hmem : (R, i') ∈ Ct
            · rw [Matrix.blockOn_of_mem hmem hq, meanMatrix_depthUnrolledMod_apply, if_neg]
              intro hj
              exact hi' (by rw [hj]; ring)
            · exact Matrix.blockOn_of_notMem_left hmem
          rw [hz, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      refine (Finset.sum_congr rfl fun R _ => hin R).trans ?_
      exact congrFun hum S
    · rw [if_neg hq]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.blockOn_of_notMem_right hq, mul_zero]
  have hpos' : ∀ q ∈ Ct, 0 < (fun q : V × ZMod H => if q ∈ Ct then u q.1 else 0) q :=
    fun q hq => by
      change 0 < if q ∈ Ct then u q.1 else 0
      rw [if_pos hq]; exact hu q.1 (hsub q hq)
  have hzero : ∀ q, q ∉ Ct → (fun q : V × ZMod H => if q ∈ Ct then u q.1 else 0) q = 0 :=
    fun q hq => if_neg hq
  have hfin := Matrix.spectralRadius_blockOn_class hMt ⟨(c, i), hp₀⟩ one_pos hpos' hzero key
  rw [hfin, ENNReal.ofReal_one]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} (H : ℕ) [NeZero H]

/-- **Over a class of radius `ρ > 0` the unrolled system has, through every pair `(c, i)` with
`c` in the class, a class of radius `ρ`** that lies over the class. -/
theorem exists_isClass_depthUnrolledMod_radius {C : Set V} (hC : F.meanMatrix.IsClass C) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hrad : (F.meanMatrix.blockOn C).realRadius = ρ) {c : V} (hc : c ∈ C) (i : ZMod H) :
    ∃ Ct : Set (V × ZMod H), (depthUnrolledMod F H).meanMatrix.IsClass Ct ∧
      ((depthUnrolledMod F H).meanMatrix.blockOn Ct).realRadius = ρ ∧ (c, i) ∈ Ct ∧ ∀ p ∈ Ct,
        p.1 ∈ C := by
  have hM := F.meanMatrix_nonneg
  have hMt := (depthUnrolledMod F H).meanMatrix_nonneg
  have hUt : IsReachConvex (depthUnrolledMod F H).meanMatrix {p | p.1 ∈ C} :=
    fun T hT X hX Y h1 h2 =>
    hC.maximal Y.1 ⟨X.1, hX, reachable_fst_of_depthUnrolledMod F H h2⟩
      ⟨T.1, hT, reachable_fst_of_depthUnrolledMod F H h1⟩
  have hU : IsReachConvex F.meanMatrix C := fun T hT X hX Y h1 h2 =>
    hC.maximal Y ⟨X, hX, h2⟩ ⟨T, hT, h1⟩
  have hB : ∀ i j, 0 ≤ (ρ⁻¹ • F.meanMatrix.blockOn C) i j :=
    inv_smul_apply_nonneg (Matrix.blockOn_nonneg hM C) hρ
  have hF₁ := meanMatrix_ofMatrix hB
  have hcrit : IsCriticalClass (ρ⁻¹ • F.meanMatrix.blockOn C) C := by
    rw [← blockOn_smul]
    refine (isCriticalClass_blockOn_iff (inv_smul_apply_nonneg hM hρ) fun T hT X hX Y h1 h2 =>
      hU T hT X hX Y ((reachable_smul_iff (inv_pos.2 hρ)).1 h1)
        ((reachable_smul_iff (inv_pos.2 hρ)).1 h2)).2
        ⟨(isCriticalClass_inv_smul_iff hM hρ C).2 ⟨hC, hrad⟩, subset_rfl⟩
  obtain ⟨Ct, hCt, hmem, hsub⟩ := IsCriticalClass.exists_depthUnrolledMod (F := ofMatrix _ hB) H
    (by rw [hF₁]; exact hcrit) hc i
  have e : (depthUnrolledMod (ofMatrix _ hB) H).meanMatrix =
      (ρ⁻¹ • (depthUnrolledMod F H).meanMatrix).blockOn {p | p.1 ∈ C} := by
    ext ⟨R, i⟩ ⟨S, k⟩
    rw [meanMatrix_depthUnrolledMod_apply, hF₁]
    by_cases hR : R ∈ C
    · by_cases hS : S ∈ C
      · rw [Matrix.blockOn_of_mem (S := {p : V × ZMod H | p.1 ∈ C}) hR hS, Matrix.smul_apply,
          Matrix.smul_apply, Matrix.blockOn_of_mem hR hS, meanMatrix_depthUnrolledMod_apply,
            smul_ite, smul_zero]
      · rw [Matrix.blockOn_of_notMem_right (S := {p : V × ZMod H | p.1 ∈ C}) hS,
          Matrix.smul_apply, Matrix.blockOn_of_notMem_right hS, smul_zero, ite_self]
    · rw [Matrix.blockOn_of_notMem_left (S := {p : V × ZMod H | p.1 ∈ C}) hR,
        Matrix.smul_apply, Matrix.blockOn_of_notMem_left hR, smul_zero, ite_self]
  rw [e] at hCt
  have h1 := ((isCriticalClass_blockOn_iff (inv_smul_apply_nonneg hMt hρ) fun T hT X hX Y h1 h2 =>
    hUt T hT X hX Y ((reachable_smul_iff (inv_pos.2 hρ)).1 h1)
      ((reachable_smul_iff (inv_pos.2 hρ)).1 h2)).1 hCt).1
  obtain ⟨h2, h3⟩ := (isCriticalClass_inv_smul_iff hMt hρ Ct).1 h1
  exact ⟨Ct, h2, h3, hmem, hsub⟩

/-- **A class of the unrolled system lies over a class of the system with the same radius.** -/
theorem exists_isClass_of_depthUnrolledMod {Ct : Set (V × ZMod H)}
    (hCt : (depthUnrolledMod F H).meanMatrix.IsClass Ct) :
    ∃ C : Set V, F.meanMatrix.IsClass C ∧ (∀ p ∈ Ct, p.1 ∈ C) ∧
      (F.meanMatrix.blockOn C).realRadius =
        ((depthUnrolledMod F H).meanMatrix.blockOn Ct).realRadius := by
  have hM := F.meanMatrix_nonneg
  obtain ⟨p, hp⟩ := hCt.nonempty
  have hloop := reachable_fst_of_depthUnrolledMod F H (hCt.connected p hp p hp)
  have hC := isClass_setOf_reachable hM hloop
  obtain ⟨Ct', hCt', hrad, hmem, -⟩ :=
    exists_isClass_depthUnrolledMod_radius H hC (IsClass.realRadius_blockOn_pos hM hC) rfl
      ⟨hloop, hloop⟩ p.2
  refine ⟨_, hC, fun q hq => ⟨reachable_fst_of_depthUnrolledMod F H (hCt.connected p hp q hq),
    reachable_fst_of_depthUnrolledMod F H (hCt.connected q hq p hp)⟩, ?_⟩
  rw [IsClass.eq_of_mem hCt hCt' hp hmem, hrad]

/-- A class is critical when its block has radius one. -/
theorem isCriticalClass_iff_realRadius {A : Matrix V V ℝ} (C : Set V) :
    IsCriticalClass A C ↔ A.IsClass C ∧ (A.blockOn C).realRadius = 1 :=
  and_congr_right fun _ => spectralRadius_eq_one_iff_realRadius _

/-- **A critical class of the unrolled system lies over a critical class of the system.** -/
theorem exists_isCriticalClass_of_depthUnrolledMod {Ct : Set (V × ZMod H)}
    (hCt : IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct) :
    ∃ C : Set V, IsCriticalClass F.meanMatrix C ∧ ∀ p ∈ Ct, p.1 ∈ C := by
  obtain ⟨h1, h2⟩ := (isCriticalClass_iff_realRadius Ct).1 hCt
  obtain ⟨C, hC, hsub, hrad⟩ := exists_isClass_of_depthUnrolledMod H h1
  exact ⟨C, (isCriticalClass_iff_realRadius C).2 ⟨hC, hrad.trans h2⟩, hsub⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V) (H : ℕ) [NeZero H]

/-- **The unrolled system of a reducible critical system is reducible critical.** -/
theorem reducibleCritical_depthUnrolledMod (hF : DepthTail.ReducibleCritical F) :
    DepthTail.ReducibleCritical (depthUnrolledMod F H) := by
  have hM := F.meanMatrix_nonneg
  have hMt := (depthUnrolledMod F H).meanMatrix_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ⟨R, i⟩
    rw [evalReal_depthUnrolledMod]
    exact congrFun hF.probabilistic R
  · rw [Matrix.spectralRadius_eq_of_lumping Prod.fst_surjective hMt
      (meanMatrix_depthUnrolledMod_mul_submatrix_fst F H)]
    exact hF.radius
  · intro Ct Ct' hCt hCt' hne c hc c' hc' hreach
    obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
    obtain ⟨C', hC', hsub'⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt'
    by_cases hCC : C = C'
    · subst hCC
      have hback := reachable_depthUnrolledMod_symm F H hC.1 (hsub c hc) (hsub' c' hc') hreach
      have hc'Ct : c' ∈ Ct := hCt.1.maximal c' ⟨c, hc, hback⟩ ⟨c, hc, hreach⟩
      exact hne (IsClass.eq_of_mem hCt.1 hCt'.1 hc'Ct hc')
    · exact hF.noCriticalReach C C' hC hC' hCC c.1 (hsub c hc) c'.1 (hsub' c' hc')
        (reachable_fst_of_depthUnrolledMod F H hreach)
  · intro Ct hCt
    obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
    obtain ⟨R, hR, k, hk, h2⟩ := hF.branching C hC
    obtain ⟨⟨R₀, i₀⟩, hp₀⟩ := hCt.1.nonempty
    obtain ⟨a, ha, hposa⟩ := hC.1.connected R₀ (hsub _ hp₀) R hR
    have hin : (R, i₀ + a) ∈ Ct := by
      have hr : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (R₀, i₀) (R, i₀ + a) :=
        ⟨a, ha, meanMatrix_depthUnrolledMod_pow_pos F H hposa i₀⟩
      exact hCt.1.maximal _ ⟨_, hp₀, reachable_depthUnrolledMod_symm F H hC.1 (hsub _ hp₀) hR hr⟩
        ⟨_, hp₀, hr⟩
    have hstep : ∀ S, S ∈ C → 0 < F.exponent R k S → (S, i₀ + a + 1) ∈ Ct := fun S hS he => by
      have hpos : 0 < F.meanMatrix R S := (F.meanMatrix_pos_iff R S).2 ⟨k, hk, he⟩
      have hr : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (R, i₀ + a) (S, i₀ + a + 1) :=
        Matrix.reachable_of_apply_pos
          (by rw [meanMatrix_depthUnrolledMod_apply, if_pos rfl]; exact hpos)
      exact hCt.1.maximal _ ⟨_, hin, reachable_depthUnrolledMod_symm F H hC.1 hR hS hr⟩ ⟨_, hin, hr⟩
    refine ⟨(R, i₀ + a), hin, k, hk, ?_⟩
    rw [Fintype.sum_prod_type]
    refine le_trans h2 (Finset.sum_le_sum fun S _ => ?_)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ (i₀ + a + 1)))
    have hexp : (depthUnrolledMod F H).exponent (R, i₀ + a) k (S, i₀ + a + 1) = F.exponent R k S :=
      if_pos rfl
    rw [hexp]
    by_cases hS : S ∈ C
    · rw [if_pos hS]
      rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · rw [if_pos (hstep S hS hpos)]
    · rw [if_neg hS]; exact Nat.zero_le _

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V] (H : ℕ) [NeZero H]

open scoped Classical in
/-- If every critical class of the system has a production of positive coefficient with two
references into the class, so does every critical class of the unrolled system. -/
theorem branching_depthUnrolledMod
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    ∀ Ct, IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct → ∃ p ∈ Ct, ∃ k,
      0 < (depthUnrolledMod F H).coeff p k ∧
        2 ≤ ∑ q, if q ∈ Ct then (depthUnrolledMod F H).exponent p k q else 0 := by
  intro Ct hCt
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
  obtain ⟨R, hR, k, hk, h2⟩ := hBR C hC
  obtain ⟨⟨R₀, i₀⟩, hp₀⟩ := hCt.1.nonempty
  obtain ⟨a, ha, hposa⟩ := hC.1.connected R₀ (hsub _ hp₀) R hR
  have hin : (R, i₀ + a) ∈ Ct := by
    have hr : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (R₀, i₀) (R, i₀ + a) :=
      ⟨a, ha, meanMatrix_depthUnrolledMod_pow_pos F H hposa i₀⟩
    exact hCt.1.maximal _ ⟨_, hp₀, reachable_depthUnrolledMod_symm F H hC.1 (hsub _ hp₀) hR hr⟩
      ⟨_, hp₀, hr⟩
  have hstep : ∀ S, S ∈ C → 0 < F.exponent R k S → (S, i₀ + a + 1) ∈ Ct := fun S hS he => by
    have hpos : 0 < F.meanMatrix R S := (F.meanMatrix_pos_iff R S).2 ⟨k, hk, he⟩
    have hr : Matrix.Reachable (depthUnrolledMod F H).meanMatrix (R, i₀ + a) (S, i₀ + a + 1) :=
      Matrix.reachable_of_apply_pos
        (by rw [meanMatrix_depthUnrolledMod_apply, if_pos rfl]; exact hpos)
    exact hCt.1.maximal _ ⟨_, hin, reachable_depthUnrolledMod_symm F H hC.1 hR hS hr⟩ ⟨_, hin, hr⟩
  refine ⟨(R, i₀ + a), hin, k, hk, ?_⟩
  rw [Fintype.sum_prod_type]
  refine le_trans h2 (Finset.sum_le_sum fun S _ => ?_)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _)
    (Finset.mem_univ (i₀ + a + 1)))
  have hexp : (depthUnrolledMod F H).exponent (R, i₀ + a) k (S, i₀ + a + 1) = F.exponent R k S :=
    if_pos rfl
  rw [hexp]
  by_cases hS : S ∈ C
  · rw [if_pos hS]
    rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · rw [if_pos (hstep S hS hpos)]
  · rw [if_neg hS]; exact Nat.zero_le _

/-- **The critical height of `(R, i)` in the unrolled system is that of `R`**, stated as
equivalence of the lower bounds. -/
theorem le_ruleHeight_depthUnrolledMod_iff
    (k : ℕ) : ∀ (R : V) (i : ZMod H),
      k ≤ ruleHeight (depthUnrolledMod F H).meanMatrix (R, i) ↔ k ≤ ruleHeight F.meanMatrix R := by
  induction k with
  | zero => intro R i; exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    intro R i
    rw [add_one_le_ruleHeight_iff (depthUnrolledMod F H).meanMatrix_nonneg,
      add_one_le_ruleHeight_iff F.meanMatrix_nonneg]
    constructor
    · rintro ⟨Ct, hCt, p, hp, hreach, hex⟩
      obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
      refine ⟨C, hC, p.1, hsub p hp, reachable_fst_of_depthUnrolledMod F H hreach, ?_⟩
      rcases hex with h0 | ⟨q, hq, hpq, hdeep⟩
      · exact Or.inl h0
      · refine Or.inr ⟨q.1, fun hqC => hq ?_, reachable_fst_of_depthUnrolledMod F H hpq,
          (ih q.1 q.2).1 hdeep⟩
        exact hCt.1.maximal q ⟨p, hp, reachable_depthUnrolledMod_symm F H hC.1 (hsub p hp) hqC hpq⟩
          ⟨p, hp, hpq⟩
    · rintro ⟨C, hC, c, hc, ⟨a, ha, hposa⟩, hex⟩
      obtain ⟨Ct, hCt, hpCt, hsub⟩ :=
        IsCriticalClass.exists_depthUnrolledMod H hC hc (i + (a : ZMod H))
      refine ⟨Ct, hCt, (c, i + (a : ZMod H)), hpCt,
        ⟨a, ha, meanMatrix_depthUnrolledMod_pow_pos F H hposa i⟩, ?_⟩
      rcases hex with h0 | ⟨S, hS, ⟨b, hb, hposb⟩, hdeep⟩
      · exact Or.inl h0
      · exact Or.inr ⟨(S, i + (a : ZMod H) + (b : ZMod H)), fun hin => hS (hsub _ hin),
          ⟨b, hb, meanMatrix_depthUnrolledMod_pow_pos F H hposb (i + (a : ZMod H))⟩,
          (ih S (i + (a : ZMod H) + (b : ZMod H))).2 hdeep⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]

/-- **The critical height in the unrolled system.** For a polynomial system `F` and a modulus `H`,
a pair `p` of a rule and a residue has in the system unrolled modulo `H` the critical height that
its rule has in `F`. -/
theorem ruleHeight_depthUnrolledMod (p : V × ZMod H) :
    ruleHeight (depthUnrolledMod F H).meanMatrix p = ruleHeight F.meanMatrix p.1 :=
  le_antisymm ((le_ruleHeight_depthUnrolledMod_iff H _ p.1 p.2).1 le_rfl)
    ((le_ruleHeight_depthUnrolledMod_iff H _ p.1 p.2).2 le_rfl)

end

end PricedGrammars.DepthTail
