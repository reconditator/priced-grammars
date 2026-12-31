/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.ChargedOperator.ChargedSubcritical
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# Read-off share vectors near a critical block, along any approach

Let rows `P_t` approach a table `Q` along any filter. This module follows the share vectors
`chartInv γ (P_t)` that the chart reads off `P_t` at a positive charge `γ`, at two kinds of rules,
asking of `Q` only what is needed on the rules involved.

* **At a rule of a critical block.** If `Q` is strictly positive on the rules of a cyclic component
  `C` whose block has radius one, and the rows `P_t` are eventually proper and subcritical and
  converge to `Q` on those rules, the expected charges on `C` diverge, their direction converges to
  the right Perron vector of the block, the expected charges of the rules referenced from `C`
  outside `C` become negligible, and the read-off share vectors at the rules of `C` converge to the
  size-biased share vector `m^sb_C(Q)`.
* **At a rule whose reachable blocks are all subcritical.** If `Q` is strictly positive on the
  rules reachable from `R` and every component reachable from `R` has block radius below one, the
  read-off share vectors at `R` converge to the read-off of `Q` at `R`, whatever `Q` is
  elsewhere.

## Main results

* `Skeleton.tendsto_sum_expectedCharge_atTop_of_left_fixed`,
  `Skeleton.tendsto_expectedCharge_div_sum_of_right_fixed` — along rows converging on a set `C`
  of rules: the total expected charge on `C` diverges when the limit block has a nonnegative left
  fixed vector `u` with `Σ_C u·d > 0` for its charge per node `d`, and the normalised charges
  follow a positive right fixed vector when the block is irreducible.
* `Skeleton.tendsto_expectedCharge_div_of_critical_block` — at a cyclic component `C` of
  block radius one, strictly positive rows of `Q` on `C`: the total expected charge on `C`
  diverges, its direction tends to every right Perron vector of the block (normalised), and the
  expected charge of a rule outside `C` referenced from `C` with positive mean is negligible.
* `Skeleton.tendsto_chartInv_sizeBiasedShares_of_mem` — under the same hypotheses, the read-off
  share vectors converge to `m^sb_C(Q)` at every rule of `C`.
* `Skeleton.tendsto_chartInv_of_componentRadius_lt_one` — at a rule `R` whose reachable
  components all have block radius below one, with `Q` strictly positive on the rules reachable
  from `R`, the read-off share vectors converge at `R` to the read-off of `Q`.
* `Skeleton.sizeBiasedShares_congr_of_eqOn`, `Skeleton.isRightPerronVectorOn_congr_of_eqOn`,
  `Skeleton.blockOn_meanMatrix_congr_of_eqOn` — these objects read only the rows of the
  component (or set) involved.
* `Skeleton.exists_isPositiveLaw_isSubcriticalLaw` — every skeleton carries a strictly positive
  subcritical table (a small constant).

## Modeling decisions

* The approach is any family `P_t` along any filter; the rows are only required to converge on the
  rules involved; for the critical block they are also eventually proper and subcritical, for the
  subcritical case nothing more is asked of them. Nothing here forms or edits a row.
* The read-off of a table that is not subcritical is the chart's read-off with its Neumann series
  summed coordinate by coordinate (`Skeleton.chartInv`, `Matrix.neumannSolve`); at a rule whose
  reachable blocks are subcritical those coordinates converge.
* Positivity of `Q` is asked only on the rules involved; the proofs replace `Q` elsewhere by a
  strictly positive (subcritical) table, which changes neither the block nor the read-off at the
  rules involved.

## Scope

* At a rule of a critical block the limit is identified only at the rules of that block; rules
  that reach the block from above are treated in `Pricing/ReducibleWallHull.lean`.
* No rate of convergence is given.
* Strict positivity of `Q` on the rules involved is assumed throughout.
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- The block of the mean matrix on a set `A` reads only the rows of `A`. -/
theorem blockOn_meanMatrix_congr_of_eqOn {Q Q' : G.ProdFun} {A : Finset V}
    (h : ∀ T ∈ A, Q T = Q' T) :
    (G.meanMatrix Q).blockOn (A : Set V) = (G.meanMatrix Q').blockOn (A : Set V) := by
  ext i j
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj),
        Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), meanMatrix_apply,
        meanMatrix_apply, h i hi]
    · rw [Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h')),
        Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h'))]
  · rw [Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h')),
      Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h'))]

/-- Being a right Perron vector of the block on `C` reads only the rows of `C`. -/
theorem isRightPerronVectorOn_congr_of_eqOn {Q Q' : G.ProdFun} {C : Finset V}
    (h : ∀ T ∈ C, Q T = Q' T) : G.IsRightPerronVectorOn Q C = G.IsRightPerronVectorOn Q' C := by
  have hrad : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q').componentRadius C := by
    rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq, blockOn_meanMatrix_congr_of_eqOn h]
  funext v
  simp only [IsRightPerronVectorOn, hrad]
  refine propext (and_congr_right fun _ => forall₂_congr fun T hT => ?_)
  have hrow : ∀ S, G.meanMatrix Q T S = G.meanMatrix Q' T S := fun S => by
    simp only [meanMatrix_apply, h T hT]
  simp only [hrow]

/-- **The size-biased share vector reads only the rows of its component.** Two production
functions agreeing on the rules of `C` have the same size-biased share vector at the rules of
`C`. -/
theorem sizeBiasedShares_congr_of_eqOn {Q Q' : G.ProdFun} {C : Finset V}
    (h : ∀ T ∈ C, Q T = Q' T) {R : V} (hR : R ∈ C) (p : G.Production R) :
    G.sizeBiasedShares Q C R p = G.sizeBiasedShares Q' C R p := by
  have hrad : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q').componentRadius C := by
    rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq, blockOn_meanMatrix_congr_of_eqOn h]
  have hv : G.rightPerronVector Q C = G.rightPerronVector Q' C := by
    unfold rightPerronVector
    rw [isRightPerronVectorOn_congr_of_eqOn h]
  simp only [sizeBiasedShares, sizeBiasedLaw, hv, hrad, h R hR]

/-- **The charges paid by a block and received from outside it, against its left fixed vector.**
Let `L` be a table, `C` a set of rules and `u` a vector with `Σ_{T ∈ C} u_T·M_L(T, S) = u_S` at
every `S ∈ C`. Let `γ` be a charge nonnegative on every production, and let rows `P_t`, eventually
nonnegative and subcritical, converge to `L` on the rules of `C`. Then there are `K_t ≥ 0` tending
to zero with, eventually, `Σ_{T ∈ C} u_T·(d_t(T) + Σ_{S ∉ C} M_t(T, S)·Γ_t(S))` at most
`K_t·Σ_{S ∈ C} Γ_t(S)`, where `d_t`, `M_t` and `Γ_t` are the charge per node, the mean matrix and
the expected charge of `P_t`. -/
theorem exists_tendsto_zero_left_balance_le {γ : G.ProdFun} (hγ : ∀ T p, 0 ≤ γ T p)
    {L : G.ProdFun} {C : Finset V} {u : V → ℝ}
    (huM : ∀ S ∈ C, ∑ T ∈ C, u T * G.meanMatrix L T S = u S) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (L T p)))
    (hsafe : ∀ᶠ t in l, (∀ T p, 0 ≤ P t T p) ∧ G.IsSubcriticalLaw (P t)) :
    ∃ K : ι → ℝ, Tendsto K l (𝓝 0) ∧ (∀ t, 0 ≤ K t) ∧ ∀ᶠ t in l,
      ∑ T ∈ C, u T * (G.chargePerNode γ (P t) T +
          ∑ S ∈ Cᶜ, G.meanMatrix (P t) T S * G.expectedCharge γ (P t) S) ≤
        K t * ∑ S ∈ C, G.expectedCharge γ (P t) S := by
  set a : ι → V → ℝ :=
    fun t S => ∑ T ∈ C, u T * (G.meanMatrix L T S - G.meanMatrix (P t) T S) with hadef
  have hK0 : Tendsto (fun t => ∑ S ∈ C, |a t S|) l (𝓝 0) := by
    have h : Tendsto (fun t => ∑ S ∈ C, |a t S|) l
        (𝓝 (∑ S ∈ C, |∑ T ∈ C, u T * (G.meanMatrix L T S - G.meanMatrix L T S)|)) := by
      refine tendsto_finsetSum _ fun S _ => (tendsto_finsetSum _ fun T hT => ?_).abs
      have hMt : Tendsto (fun t => G.meanMatrix (P t) T S) l (𝓝 (G.meanMatrix L T S)) := by
        simp only [meanMatrix_apply]
        exact tendsto_finsetSum _ fun q _ => (hP T hT q).mul_const _
      exact (tendsto_const_nhds.sub hMt).const_mul _
    simpa using h
  refine ⟨fun t => ∑ S ∈ C, |a t S|, hK0, fun t => Finset.sum_nonneg fun S _ => abs_nonneg _, ?_⟩
  filter_upwards [hsafe] with t ht
  set Γ := G.expectedCharge γ (P t) with hΓdef
  have hΓ0 : ∀ S, 0 ≤ Γ S := fun S => Matrix.neumannSolve_nonneg (G.meanMatrix_nonneg ht.1)
    (fun T => G.chargePerNode_nonneg hγ ht.1 T) S
  have hfix : ∀ T, Γ T = G.chargePerNode γ (P t) T + ∑ S, G.meanMatrix (P t) T S * Γ S :=
    fun T => by
      have := congrFun (ChargedChartBijection.expectedCharge_eq_affine ht.2 γ) T
      rw [Pi.add_apply] at this
      exact this
  have h1 : ∑ T ∈ C, u T * Γ T =
      ∑ T ∈ C, u T * (G.chargePerNode γ (P t) T + ∑ S ∈ Cᶜ, G.meanMatrix (P t) T S * Γ S) +
        ∑ T ∈ C, u T * ∑ S ∈ C, G.meanMatrix (P t) T S * Γ S := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hfix T, ← Finset.sum_add_sum_compl C]
    ring
  have h2 : ∑ T ∈ C, u T * Γ T = ∑ S ∈ C, (∑ T ∈ C, u T * G.meanMatrix L T S) * Γ S :=
    Finset.sum_congr rfl fun S hS => by rw [huM S hS]
  have h3 : ∑ T ∈ C, u T * ∑ S ∈ C, G.meanMatrix (P t) T S * Γ S =
      ∑ S ∈ C, (∑ T ∈ C, u T * G.meanMatrix (P t) T S) * Γ S := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ S ∈ C, a t S * Γ S = ∑ S ∈ C, (∑ T ∈ C, u T * G.meanMatrix L T S) * Γ S -
      ∑ S ∈ C, (∑ T ∈ C, u T * G.meanMatrix (P t) T S) * Γ S := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hadef, mul_sub, Finset.sum_sub_distrib]
    ring
  have h5 : ∑ S ∈ C, a t S * Γ S ≤ (∑ S ∈ C, |a t S|) * ∑ S ∈ C, Γ S := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun S => |a t S|) (fun _ _ => abs_nonneg _) hS)) (hΓ0 S)
  rw [h4, ← h2, ← h3] at h5
  linarith

/-- **A block with a charged left fixed vector pays a divergent total charge.** Let `C` be a set
of rules, `L` a table and `u` nonnegative on `C` with `Σ_{T ∈ C} u_T·M_L(T, S) = u_S` at every
`S ∈ C` and `Σ_{T ∈ C} u_T·d_L(T) > 0`, where `d_L` is the charge per node of `L`. Let `γ` be a
charge nonnegative on every production, and let rows `P_t`, eventually nonnegative and
subcritical, converge to `L` on the rules of `C`. Then the total expected charge of `P_t` on `C`
tends to infinity. -/
theorem tendsto_sum_expectedCharge_atTop_of_left_fixed {γ : G.ProdFun} (hγ : ∀ T p, 0 ≤ γ T p)
    {L : G.ProdFun} {C : Finset V} {u : V → ℝ} (hu : ∀ T ∈ C, 0 ≤ u T)
    (huM : ∀ S ∈ C, ∑ T ∈ C, u T * G.meanMatrix L T S = u S)
    (hudpos : 0 < ∑ T ∈ C, u T * G.chargePerNode γ L T) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (L T p)))
    (hsafe : ∀ᶠ t in l, (∀ T p, 0 ≤ P t T p) ∧ G.IsSubcriticalLaw (P t)) :
    Tendsto (fun t => ∑ S ∈ C, G.expectedCharge γ (P t) S) l atTop := by
  obtain ⟨K, hK0, hKnn, hbal⟩ := exists_tendsto_zero_left_balance_le hγ huM hP hsafe
  have hud : Tendsto (fun t => ∑ T ∈ C, u T * G.chargePerNode γ (P t) T) l
      (𝓝 (∑ T ∈ C, u T * G.chargePerNode γ L T)) := by
    refine tendsto_finsetSum _ fun T hT => Tendsto.const_mul _ ?_
    simp only [chargePerNode_apply]
    exact tendsto_finsetSum _ fun q _ => (hP T hT q).mul_const _
  have hlow : ∀ᶠ t in l, ∑ T ∈ C, u T * G.chargePerNode γ (P t) T ≤
      K t * ∑ S ∈ C, G.expectedCharge γ (P t) S := by
    filter_upwards [hbal, hsafe] with t h1 h2
    refine le_trans (Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (hu T hT)) h1
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
      mul_nonneg (G.meanMatrix_nonneg h2.1 T S) ?_)
    exact Matrix.neumannSolve_nonneg (G.meanMatrix_nonneg h2.1)
      (fun R => G.chargePerNode_nonneg hγ h2.1 R) S
  refine tendsto_atTop.2 fun B => ?_
  have hc : 0 < (∑ T ∈ C, u T * G.chargePerNode γ L T) / 2 := half_pos hudpos
  have hK1 : ∀ᶠ t in l, K t * max B 1 < (∑ T ∈ C, u T * G.chargePerNode γ L T) / 2 := by
    have h := hK0.mul_const (max B 1)
    rw [zero_mul] at h
    exact h.eventually (eventually_lt_nhds hc)
  have hd1 : ∀ᶠ t in l, (∑ T ∈ C, u T * G.chargePerNode γ L T) / 2 <
      ∑ T ∈ C, u T * G.chargePerNode γ (P t) T :=
    hud.eventually (eventually_gt_nhds (half_lt_self hudpos))
  filter_upwards [hlow, hK1, hd1] with t h1 h2 h3
  refine le_of_not_gt fun hlt => ?_
  have : K t * ∑ S ∈ C, G.expectedCharge γ (P t) S ≤ K t * max B 1 :=
    mul_le_mul_of_nonneg_left (hlt.le.trans (le_max_left B 1)) (hKnn t)
  linarith

/-- **The expected charges on a block with an irreducible limit point along its right fixed
vector.** Let `γ` be a positive charge, `L` a table and `C` a set of rules whose block of `M_L` is
irreducible, with `v` positive on `C` and `Σ_{S ∈ C} M_L(T, S)·v_S = v_T` at every `T ∈ C`. Let
rows `P_t`, eventually proper and subcritical, converge to `L` on the rules of `C`. Then at every
`S ∈ C` the expected charge of `P_t` at `S`, divided by the total over `C`, converges to
`v_S / Σ_C v`. -/
theorem tendsto_expectedCharge_div_sum_of_right_fixed {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {L : G.ProdFun} {C : Finset V}
    (hirr : ((G.meanMatrix L).submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V))).IsIrreducible)
    {v : V → ℝ} (hv : ∀ S ∈ C, 0 < v S)
    (hvM : ∀ T ∈ C, ∑ S ∈ C, G.meanMatrix L T S * v S = v T) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (L T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) {S : V} (hS : S ∈ C) :
    Tendsto (fun t => G.expectedCharge γ (P t) S /
      ∑ S' ∈ C, G.expectedCharge γ (P t) S') l (𝓝 (v S / ∑ S' ∈ C, v S')) := by
  have hCne : Nonempty {x // x ∈ C} := ⟨⟨S, hS⟩⟩
  have hsumC : ∀ f : V → ℝ, ∑ b : {x // x ∈ C}, f b = ∑ S ∈ C, f S := fun f =>
    Finset.sum_coe_sort C f
  have hvsub : ∀ a : {x // x ∈ C}, ((G.meanMatrix L).submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V)) *ᵥ fun b => v b) a = 1 * v a := fun a => by
    rw [Matrix.mulVec, dotProduct, one_mul]
    simp only [Matrix.submatrix_apply]
    rw [hsumC (fun S => G.meanMatrix L a S * v S), hvM a a.2]
  have hAt : Tendsto (fun t => (G.meanMatrix (P t)).submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V))) l (𝓝 ((G.meanMatrix L).submatrix
        (fun x : {x // x ∈ C} => (x : V)) (fun x : {x // x ∈ C} => (x : V)))) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [Matrix.submatrix_apply, meanMatrix_apply]
    exact tendsto_finsetSum _ fun q _ => (hP a a.2 q).mul_const _
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < G.expectedCharge γ (P t) S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hdir0 := hirr.tendsto_inv_sum_smul_of_mulVec_le (fun a => hv a a.2) hvsub hAt
    (c := fun _ => 1) (y := fun t a => G.expectedCharge γ (P t) a) tendsto_const_nhds
    (hΓpos.mono fun t ht a => (ht a).le)
    (hΓpos.mono fun t ht h0 => (ht S).ne' (congrFun h0 ⟨S, hS⟩))
    (by
      filter_upwards [hsafe, hΓpos] with t h1 h2 a
      change ∑ b : {x // x ∈ C}, G.meanMatrix (P t) a b * G.expectedCharge γ (P t) b ≤
        1 * G.expectedCharge γ (P t) a
      have hfix := congrFun (ChargedChartBijection.expectedCharge_eq_affine h1.2 γ) a
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl C] at hfix
      rw [one_mul, hsumC (fun S => G.meanMatrix (P t) a S * G.expectedCharge γ (P t) S)]
      have hrest : 0 ≤ ∑ S ∈ Cᶜ, G.meanMatrix (P t) a S * G.expectedCharge γ (P t) S :=
        Finset.sum_nonneg fun S _ => mul_nonneg (G.meanMatrix_nonneg h1.1.1 _ S) (h2 S).le
      linarith [(G.chargePerNode_pos hγ h1.1 a).le])
  have h := tendsto_pi_nhds.1 hdir0 ⟨S, hS⟩
  have e1 : ∀ t, ∑ b : {x // x ∈ C}, G.expectedCharge γ (P t) b =
      ∑ S ∈ C, G.expectedCharge γ (P t) S := fun t => hsumC (G.expectedCharge γ (P t))
  have e2 : ∑ b : {x // x ∈ C}, v b = ∑ S ∈ C, v S := hsumC v
  simp only [Pi.smul_apply, smul_eq_mul, e1, e2] at h
  simpa only [inv_mul_eq_div] using h

/-- **The expected charges at a critical block**, along any approach by proper subcritical rows.
On a skeleton, at a positive charge, let `C` be a cyclic component on whose rules
`Q` is strictly positive with `ρ(M_Q|_C) = 1`, and let rows `P_t`, eventually proper and
subcritical, converge to `Q` on the rules of `C`. Then the total expected charge `N_t` on `C`
diverges, the expected charges on `C` divided by `N_t` converge to the right Perron direction of
the block, and the expected charge of every rule outside `C` referenced from `C` with positive
mean is negligible against `N_t`. -/
theorem tendsto_expectedCharge_div_of_critical_block {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hQ : ∀ T ∈ C, ∀ p : G.Production T, 0 < Q T p)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) :
    Tendsto (fun t => ∑ S ∈ C, G.expectedCharge γ (P t) S) l atTop ∧
    (∀ v : V → ℝ, G.IsRightPerronVectorOn Q C v → ∀ S ∈ C,
      Tendsto (fun t => G.expectedCharge γ (P t) S /
        ∑ S' ∈ C, G.expectedCharge γ (P t) S') l (𝓝 (v S / ∑ S' ∈ C, v S'))) ∧
    ∀ T ∈ C, ∀ S ∉ C, 0 < G.meanMatrix Q T S →
      Tendsto (fun t => G.expectedCharge γ (P t) S /
        ∑ S' ∈ C, G.expectedCharge γ (P t) S') l (𝓝 0) := by
  classical
  -- a strictly positive law agreeing with `Q` on `C`
  set Q' : G.ProdFun := fun T q => if T ∈ C then Q T q else 1 with hQ'def
  have hQ' : G.IsPositiveLaw Q' := fun T q => by
    by_cases hT : T ∈ C
    · simp only [hQ'def, if_pos hT]; exact hQ T hT q
    · simp only [hQ'def, if_neg hT]; exact one_pos
  have hrowQ : ∀ T ∈ C, Q' T = Q T := fun T hT => by
    funext q; simp only [hQ'def, if_pos hT]
  have hMrow : ∀ T ∈ C, ∀ S, G.meanMatrix Q' T S = G.meanMatrix Q T S := fun T hT S => by
    simp only [meanMatrix_apply, hrowQ T hT]
  have hblock : (G.meanMatrix Q').blockOn (C : Set V) = (G.meanMatrix Q).blockOn (C : Set V) :=
    blockOn_meanMatrix_congr_of_eqOn hrowQ
  have hrad' : (G.meanMatrix Q').componentRadius C = 1 := by
    rw [Matrix.componentRadius_eq, hblock, ← Matrix.componentRadius_eq, hrad]
  -- the Perron vectors of the block
  obtain ⟨R, hR⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  obtain ⟨u, hu, huM⟩ := exists_isLeftPerronVectorOn hQ' hC
  have hv := isRightPerronVectorOn_rightPerronVector hQ' hC
  set v := G.rightPerronVector Q' C with hvdef
  set M := G.meanMatrix Q with hMdef
  have huM1 : ∀ S ∈ C, ∑ T ∈ C, u T * M T S = u S := fun S hS => by
    have := huM S hS
    rw [hrad', one_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun T hT => by rw [hMrow T hT]
  have hvM1 : ∀ T ∈ C, ∑ S ∈ C, M T S * v S = v T := fun T hT => by
    have := hv.2 T hT
    rw [hrad', one_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun S _ => by rw [hMrow T hT]
  -- the rows and the charges converge on `C`
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  set N : ι → ℝ := fun t => ∑ S ∈ C, Γ t S with hNdef
  have hMt : ∀ T ∈ C, ∀ S, Tendsto (fun t => G.meanMatrix (P t) T S) l (𝓝 (M T S)) :=
    fun T hT S => by
      simp only [hMdef, meanMatrix_apply]
      exact tendsto_finsetSum _ fun q _ => (hP T hT q).mul_const _
  have hdQ : ∀ T ∈ C, 0 < G.chargePerNode γ Q T := fun T hT => by
    rw [chargePerNode_apply]
    obtain ⟨q⟩ : Nonempty (G.Production T) :=
      Fintype.card_pos_iff.1 (G.n_pos T)
    exact Finset.sum_pos (fun q _ => mul_pos (hQ T hT q) (hγ T q)) ⟨q, Finset.mem_univ q⟩
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < Γ t S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hnn : ∀ᶠ t in l, ∀ T S, 0 ≤ G.meanMatrix (P t) T S := hsafe.mono fun t ht =>
    G.meanMatrix_nonneg ht.1.1
  have hdnn : ∀ᶠ t in l, ∀ T, 0 ≤ G.chargePerNode γ (P t) T := hsafe.mono fun t ht T => by
    rw [chargePerNode_apply]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (ht.1.1 T q) (hγ T q).le
  have hNpos : ∀ᶠ t in l, 0 < N t := by
    filter_upwards [hΓpos] with t ht
    exact Finset.sum_pos (fun S _ => ht S) ⟨R, hR⟩
  -- divergence of the charges on `C`
  have hsafe' : ∀ᶠ t in l, (∀ T p, 0 ≤ P t T p) ∧ G.IsSubcriticalLaw (P t) :=
    hsafe.mono fun t ht => ⟨ht.1.1, ht.2⟩
  have hNtop : Tendsto N l atTop := tendsto_sum_expectedCharge_atTop_of_left_fixed
    (fun T p => (hγ T p).le) (fun T hT => (hu T hT).le) huM1
    (Finset.sum_pos (fun T hT => mul_pos (hu T hT) (hdQ T hT)) ⟨R, hR⟩) hP hsafe'
  obtain ⟨K, hK0, -, hbal⟩ :=
    exists_tendsto_zero_left_balance_le (fun T p => (hγ T p).le) huM1 hP hsafe'
  -- the charges just below `C` are negligible against `N`
  have hneg : ∀ T ∈ C, ∀ S ∉ C, 0 < M T S → Tendsto (fun t => Γ t S / N t) l (𝓝 0) := by
    intro T hT S hS hMS
    have hev : ∀ᶠ t in l, M T S / 2 < G.meanMatrix (P t) T S :=
      (hMt T hT S).eventually (eventually_gt_nhds (half_lt_self hMS))
    have hup : ∀ᶠ t in l, Γ t S / N t ≤ K t / (u T * (M T S / 2)) := by
      filter_upwards [hbal, hnn, hΓpos, hdnn, hev, hNpos] with t h1 h3 h4 h5 h6 h7
      have hc : 0 < u T * (M T S / 2) := mul_pos (hu T hT) (half_pos hMS)
      rw [div_le_div_iff₀ h7 hc]
      have hout : ∀ T', 0 ≤ ∑ S' ∈ Cᶜ, G.meanMatrix (P t) T' S' * Γ t S' := fun T' =>
        Finset.sum_nonneg fun S' _ => mul_nonneg (h3 T' S') (h4 S').le
      have e1 : u T * (G.meanMatrix (P t) T S * Γ t S) ≤ ∑ T' ∈ C, u T' *
          (G.chargePerNode γ (P t) T' + ∑ S' ∈ Cᶜ, G.meanMatrix (P t) T' S' * Γ t S') := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun T' => u T' *
          (G.chargePerNode γ (P t) T' + ∑ S' ∈ Cᶜ, G.meanMatrix (P t) T' S' * Γ t S'))
          (fun T' hT' => mul_nonneg (hu T' hT').le (add_nonneg (h5 T') (hout T'))) hT)
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (h5 T) ?_) (hu T hT).le
        exact Finset.single_le_sum (f := fun S' => G.meanMatrix (P t) T S' * Γ t S')
          (fun S' _ => mul_nonneg (h3 T S') (h4 S').le) (Finset.mem_compl.2 hS)
      have e3 : u T * (M T S / 2) * Γ t S ≤ u T * (G.meanMatrix (P t) T S * Γ t S) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6.le (h4 S).le)
          (hu T hT).le
      have e4 : Γ t S * (u T * (M T S / 2)) = u T * (M T S / 2) * Γ t S := mul_comm _ _
      exact e4.le.trans (e3.trans (e1.trans h1))
    have hlo : ∀ᶠ t in l, 0 ≤ Γ t S / N t := by
      filter_upwards [hΓpos, hNpos] with t h1 h2
      exact div_nonneg (h1 S).le h2.le
    have hK' : Tendsto (fun t => K t / (u T * (M T S / 2))) l (𝓝 0) := by
      simpa using hK0.div_const (u T * (M T S / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK' hlo hup
  -- the direction on `C`
  have hirr : (M.submatrix (fun x : {x // x ∈ C} => (x : V))
      (fun x : {x // x ∈ C} => (x : V))).IsIrreducible := by
    have h := isIrreducible_submatrix_meanMatrix hQ' hC
    have e : (G.meanMatrix Q').submatrix (fun x : {x // x ∈ C} => (x : V))
        (fun x : {x // x ∈ C} => (x : V)) = M.submatrix (fun x : {x // x ∈ C} => (x : V))
          (fun x : {x // x ∈ C} => (x : V)) := by
      ext a b
      exact hMrow a a.2 b
    exact e ▸ h
  have hdir : ∀ S ∈ C, Tendsto (fun t => Γ t S / N t) l (𝓝 (v S / ∑ S' ∈ C, v S')) :=
    fun S hS => tendsto_expectedCharge_div_sum_of_right_fixed hγ hirr hv.1 hvM1 hP hsafe hS
  refine ⟨hNtop, fun w hw S hS => ?_, hneg⟩
  have hw' : G.IsRightPerronVectorOn Q' C w := by
    rwa [isRightPerronVectorOn_congr_of_eqOn hrowQ]
  obtain ⟨c, hc, hwc⟩ := hv.eq_smul hQ' hC hw'
  have hsum : ∑ S' ∈ C, w S' = c * ∑ S' ∈ C, v S' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S' hS' => hwc S' hS'
  rw [hwc S hS, hsum, mul_div_mul_left _ _ hc.ne']
  exact hdir S hS

/-- **Read-off shares at a rule of a critical component**, along any approach by proper
subcritical rows. On a skeleton, at a positive charge, let `C` be a cyclic
component on whose rules `Q` is strictly positive with `ρ(M_Q|_C) = 1`, and let rows `P_t`,
eventually proper and subcritical, converge to `Q` on the rules of `C`. Then at every rule `R` of
`C` the read-off share vectors `chartInv γ (P_t)` converge to the size-biased share vector
`m^sb_C(Q)`: the expected charges on `C` diverge in the Perron direction of the block and swamp
every charge below `C`. -/
theorem tendsto_chartInv_sizeBiasedShares_of_mem {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hQ : ∀ T ∈ C, ∀ p : G.Production T, 0 < Q T p)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ C, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) {R : V} (hR : R ∈ C)
    (p : G.Production R) :
    Tendsto (fun t => G.chartInv γ (P t) R p) l (𝓝 (G.sizeBiasedShares Q C R p)) := by
  classical
  set Q' : G.ProdFun := fun T q => if T ∈ C then Q T q else 1 with hQ'def
  have hQ' : G.IsPositiveLaw Q' := fun T q => by
    by_cases hT : T ∈ C
    · simp only [hQ'def, if_pos hT]; exact hQ T hT q
    · simp only [hQ'def, if_neg hT]; exact one_pos
  have hrowQ : ∀ T ∈ C, Q' T = Q T := fun T hT => by
    funext q; simp only [hQ'def, if_pos hT]
  rw [sizeBiasedShares_congr_of_eqOn (fun T hT => (hrowQ T hT).symm) hR p]
  have hrad' : (G.meanMatrix Q').componentRadius C = 1 := by
    rw [Matrix.componentRadius_eq, blockOn_meanMatrix_congr_of_eqOn hrowQ,
      ← Matrix.componentRadius_eq, hrad]
  have hv := isRightPerronVectorOn_rightPerronVector hQ' hC
  set v := G.rightPerronVector Q' C with hvdef
  have hvQ : G.IsRightPerronVectorOn Q C v := by
    rwa [← isRightPerronVectorOn_congr_of_eqOn hrowQ]
  set M := G.meanMatrix Q
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  set N : ι → ℝ := fun t => ∑ S ∈ C, Γ t S with hNdef
  obtain ⟨hNtop, hdir', hneg⟩ :=
    tendsto_expectedCharge_div_of_critical_block hγ hC hQ hrad hP hsafe
  have hdir := hdir' v hvQ
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < Γ t S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hNpos : ∀ᶠ t in l, 0 < N t := by
    filter_upwards [hΓpos] with t ht
    exact Finset.sum_pos (fun S _ => ht S) ⟨R, hR⟩
  have hvpos : 0 < ∑ S ∈ C, v S := Finset.sum_pos (fun S hS => hv.1 S hS) ⟨R, hR⟩
  -- the share limit
  set L : V → ℝ := fun S => if S ∈ C then v S / ∑ S' ∈ C, v S' else 0 with hLdef
  have hterm : ∀ S, Tendsto (fun t => (G.mult R p S : ℝ) * (Γ t S / N t)) l
      (𝓝 ((G.mult R p S : ℝ) * L S)) := by
    intro S
    by_cases hS : S ∈ C
    · simp only [hLdef, if_pos hS]
      exact (hdir S hS).const_mul _
    · simp only [hLdef, if_neg hS, mul_zero]
      by_cases hc : G.mult R p S = 0
      · simp only [hc, Nat.cast_zero, zero_mul]
        exact tendsto_const_nhds
      · have hMS : 0 < M R S := meanMatrix_pos_of_refs_of_forall_pos (hQ R hR) ⟨p, hc⟩
        simpa using (hneg R hR S hS hMS).const_mul (G.mult R p S : ℝ)
  have hnum : Tendsto (fun t => γ R p / N t + ∑ S, (G.mult R p S : ℝ) * (Γ t S / N t)) l
      (𝓝 (0 + ∑ S, (G.mult R p S : ℝ) * L S)) :=
    (tendsto_const_nhds.div_atTop hNtop).add (tendsto_finsetSum _ fun S _ => hterm S)
  have hRL : L R ≠ 0 := by
    simp only [hLdef, if_pos hR]
    exact (div_pos (hv.1 R hR) hvpos).ne'
  have hlim := ((((hP R hR p).const_mul (G.n R : ℝ)).mul hnum).div
    (by simpa [hLdef, if_pos hR] using hdir R hR) hRL)
  have heq : ∀ᶠ t in l, (G.n R : ℝ) * P t R p *
      (γ R p / N t + ∑ S, (G.mult R p S : ℝ) * (Γ t S / N t)) / (Γ t R / N t) =
      G.chartInv γ (P t) R p := by
    filter_upwards [hΓpos, hNpos] with t h1 h2
    rw [chartInv_apply, prodChargeAtExpected_apply]
    have hs : ∑ S, (G.mult R p S : ℝ) * (Γ t S / N t) =
        (∑ S, (G.mult R p S : ℝ) * Γ t S) / N t := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hs]
    have hΓR := (h1 R).ne'
    have hN := h2.ne'
    simp only [hΓdef] at hΓR ⊢
    field_simp
  refine (hlim.congr' heq).trans (le_of_eq ?_)
  congr 1
  have hsumL : ∑ S, (G.mult R p S : ℝ) * L S =
      (∑ S ∈ C, (G.mult R p S : ℝ) * v S) / ∑ S' ∈ C, v S' := by
    simp only [hLdef, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hsumL]
  simp only [hLdef, if_pos hR, sizeBiasedShares, sizeBiasedLaw, hrad', one_mul, ← hvdef]
  rw [show Q' R p = Q R p by simp only [hQ'def, if_pos hR]]
  have hvR := (hv.1 R hR).ne'
  have hvs := hvpos.ne'
  field_simp
  ring

/-- **Some strictly positive law is subcritical**: the constant law `ε` with `ε` small enough. -/
theorem exists_isPositiveLaw_isSubcriticalLaw (G : Skeleton V) :
    ∃ W : G.ProdFun, G.IsPositiveLaw W ∧ G.IsSubcriticalLaw W := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ _ => 1, fun _ _ => one_pos, isSubcriticalLaw_of_isEmpty G _⟩
  set c : ℝ := ∑ T, ∑ S, ∑ q : G.Production T, (G.mult T q S : ℝ) with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set ε : ℝ := 1 / (1 + c) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨fun _ _ => ε, fun _ _ => hεpos, ?_⟩
  refine (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt
    (G.meanMatrix_nonneg fun _ _ => hεpos.le)).2 ⟨fun _ => 1, fun _ => one_pos, fun T => ?_⟩
  have hT : ∑ S, ∑ q : G.Production T, (G.mult T q S : ℝ) ≤ c :=
    Finset.single_le_sum (f := fun T => ∑ S, ∑ q : G.Production T, (G.mult T q S : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ T)
  have h1 : (G.meanMatrix (fun _ _ => ε) *ᵥ fun _ => (1 : ℝ)) T =
      ε * ∑ S, ∑ q : G.Production T, (G.mult T q S : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, mul_one, Finset.mul_sum]
  rw [h1]
  calc ε * ∑ S, ∑ q : G.Production T, (G.mult T q S : ℝ) ≤ ε * c :=
        mul_le_mul_of_nonneg_left hT hεpos.le
    _ < 1 := by rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith

/-- **Read-off shares at a rule whose reachable components are all subcritical**, along any
approach. On a skeleton, at a positive charge, let `Q` be strictly positive on the
rules reachable from `R` (`R` included), with every component reachable from `R` of block radius
below one, and let rows `P_t` converge to `Q` on those rules along any filter. Then the read-off
share vectors at `R` converge to the read-off of `Q` at `R`, the Neumann series of `Q`'s expected
charges being summed coordinate by coordinate. Nothing is asked of the rows elsewhere. -/
theorem tendsto_chartInv_of_componentRadius_lt_one {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {R : V}
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hrad : ∀ T ∈ Condensation.downClosure G R,
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hP : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Tendsto (fun t => P t T p) l (𝓝 (Q T p))) (p : G.Production R) :
    Tendsto (fun t => G.chartInv γ (P t) R p) l (𝓝 (G.chartInv γ Q R p)) := by
  classical
  have hV : Nonempty V := ⟨R⟩
  set D := Condensation.downClosure G R with hDdef
  have hRD : R ∈ D := (Condensation.mem_downClosure G R R).2 (Or.inl rfl)
  obtain ⟨W, hW, hWs⟩ := G.exists_isPositiveLaw_isSubcriticalLaw
  set f : G.ProdFun → G.ProdFun := fun X T q => if T ∈ D then X T q else W T q with hfdef
  have hfeq : ∀ X : G.ProdFun, G.chartInv γ X R p = G.chartInv γ (f X) R p := fun X =>
    chartInv_congr_of_eqOn_downClosure G (fun T hT q => by
      simp only [hfdef]; rw [if_pos (show T ∈ D from hT)]) R hRD p
  have hfQ : G.IsPositiveLaw (f Q) := fun T q => by
    by_cases hT : T ∈ D
    · simp only [hfdef, if_pos hT]; exact hQ T hT q
    · simp only [hfdef, if_neg hT]; exact hW T q
  have hMrow : ∀ T ∈ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix Q T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_pos hT]
  have hMrowW : ∀ T ∉ D, ∀ S, G.meanMatrix (f Q) T S = G.meanMatrix W T S := fun T hT S => by
    simp only [meanMatrix_apply, hfdef, if_neg hT]
  have hblock : ∀ A : Finset V, A ⊆ D →
      (G.meanMatrix (f Q)).blockOn (A : Set V) = (G.meanMatrix Q).blockOn (A : Set V) := by
    intro A hA
    ext i j
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj),
          Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hMrow i (hA hi)]
      · rw [Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h')),
          Matrix.blockOn_of_notMem_right (fun h' => hj (Finset.mem_coe.1 h'))]
    · rw [Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h')),
        Matrix.blockOn_of_notMem_left (fun h' => hi (Finset.mem_coe.1 h'))]
  -- the spliced law is subcritical
  have hnn : ∀ i j, 0 ≤ G.meanMatrix (f Q) i j := G.meanMatrix_nonneg fun T q => (hfQ T q).le
  have hDrad : (G.meanMatrix (f Q)).componentRadius D < 1 := by
    have h := PoweredDivergence.componentRadius_downClosure_lt_one (β := 1) (s := R) hfQ
      (fun C hC ⟨T, hTC, hTD⟩ => by
        rw [poweredMatrix_one]
        have hCD : C ⊆ D := fun S hS => mem_downClosure_of_mem_cycComponents hC hTC hTD hS
        rw [Matrix.componentRadius_eq, hblock C hCD, ← Matrix.componentRadius_eq,
          ← CensusShape.component_eq_of_mem_cycComponents hC hTC]
        exact hrad T hTD)
    rwa [poweredMatrix_one] at h
  have hfwd : (G.meanMatrix (f Q)).ForwardClosed (D : Set V) := by
    intro i hi j hij
    rw [meanMatrix_apply] at hij
    obtain ⟨q, hq⟩ : ∃ q : G.Production i, G.mult i q j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hij
    exact PoweredDivergence.mem_downClosure_of_mult (Finset.mem_coe.1 hi) hq
  have hsub : G.IsSubcriticalLaw (f Q) := by
    unfold IsSubcriticalLaw
    rw [Matrix.spectralRadius_eq_max_of_forwardClosed hnn hfwd]
    refine max_lt ((Matrix.realRadius_lt_one_iff _).1 hDrad) ?_
    have hc : (G.meanMatrix (f Q)).blockOn (D : Set V)ᶜ =
        (G.meanMatrix W).blockOn (D : Set V)ᶜ := by
      ext i j
      by_cases hi : i ∈ (D : Set V)ᶜ
      · by_cases hj : j ∈ (D : Set V)ᶜ
        · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj,
            hMrowW i (fun h => hi (Finset.mem_coe.2 h))]
        · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
      · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
    rw [hc]
    exact lt_of_le_of_lt (Matrix.spectralRadius_blockOn_le
      (G.meanMatrix_nonneg fun T q => (hW T q).le) _) hWs
  -- continuity of the read-off at the spliced law
  have hcont := (ChargedSolveAnalytic.analyticAt_chartInv hγ hfQ hsub).continuousAt
  have hfP : Tendsto (fun t => f (P t)) l (𝓝 (f Q)) := by
    refine tendsto_pi_nhds.2 fun T => tendsto_pi_nhds.2 fun q => ?_
    by_cases hT : T ∈ D
    · simp only [hfdef, if_pos hT]; exact hP T hT q
    · simp only [hfdef, if_neg hT]; exact tendsto_const_nhds
  have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hcont.tendsto.comp hfP) R) p
  rw [hfeq Q]
  exact h.congr fun t => (hfeq (P t)).symm

end Skeleton

end PricedGrammars
