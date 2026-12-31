/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.Classical.Calculus.MatrixEntries
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.NeumannSolvePruning
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Smoothness of the share maps at the mean per-tree statistics

The two share estimators of a corpus are smooth maps at the mean per-tree statistics. The pooled
estimate reads the share map at counts at the pooled subtree charges `z_T(S)/z_cnt(S)` of a vector
of totals `z` (production counts, then accumulated subtree charges); the plug-in estimate reads the
share map at counts at the count system solve of a count vector. This file proves that both maps
are `C^k` for every order `k`, the analytic one included, at the mean per-tree statistics of the
law at a share vector `m*` of an admissible grammar, on either arm (the grammar itself, or its cut
skeleton, where the subtree charge is the piece charge), and that the map from totals to pooled
subtree charges is differentiable there. The values there are `m*` (and the solved charges
`Γ̄_{γ,m*}`), and every row of either share map sums to the out-degree near the mean, so that every
row of the derivative sums to zero. The per-tree statistics are square integrable.

## Main definitions

* `Skeleton.pooledChargeOfTotals`, `Skeleton.pooledSharesOfTotals` — the pooled subtree
  charges and pooled shares read from a vector of totals.
* `Skeleton.pooledShareMap`, `Skeleton.countShareMap` — the two share maps of the
  priced skeleton, on totals indexed by the grammar's productions and rules.
* `Skeleton.perTreeStats` — the per-tree statistics of a derivation.
* `Skeleton.meanPerTreeStats` — their mean under the law at `(γ, m)`.

## Main results

* `sum_fderiv_apply_eq_zero` — locally constant row sums give derivative rows summing to zero.
* `Skeleton.contDiffAt_pooledSharesOfTotals`, `Skeleton.contDiffAt_countSystemSolution`,
  `Skeleton.contDiffAt_countSystemShares` — smoothness of the maps: the pooled shares at totals of
  positive mass at every rule, the two count-system maps at strictly positive counts whose count
  matrix has spectral radius below one, and, for the shares, where the counted production charges do
  not vanish.
* `Skeleton.meanPerTreeStats_structure` — at a share vector of an admissible grammar, on either arm,
  the mean totals are `v(R)·Q(p|R)` and `v(S)·Γ̄^γ_Q(S)`, with `Q` the drawn rows and `v` the mean
  rule counts, all positive.
* `Skeleton.memLp_perTreeStats` — the per-tree statistics are square integrable under the same law.
* `Skeleton.pooledChargeOfTotals_meanPerTreeStats`, `Skeleton.pooledShareMap_meanPerTreeStats`,
  `Skeleton.countShareMap_meanPerTreeStats` — under the same hypotheses, values and
  differentiability at the mean, with local row sums for the two share maps;
  `Skeleton.contDiffAt_pooledShareMap_meanPerTreeStats`,
  `Skeleton.contDiffAt_countShareMap_meanPerTreeStats` — the same with `C^k` for every order `k`.
* `Skeleton.contDiffAt_countSystemSolution_of_ruleMass_pos`,
  `Skeleton.contDiffAt_countSystemShares_of_ruleMass_pos` — the count system solve and the shares of
  a count vector are `C^k` for every order `k` at counts of positive mass at every rule, possibly
  zero or negative at a production, whose count matrix has spectral radius below one (and, for the
  shares, whose counted production charge vanishes at no rule).

## Modeling decisions

* **Shares only.** Both maps are the share map at counts, read at charges computed from the counts
  (the pooled subtree charges, or the count system solve); no probability row is formed or edited.
  The drawn rows enter only as the law the totals are averaged under.
* **Local formulas.** Near the mean every rule has positive count mass, so the share map at counts
  is its share-row branch; near the mean counts the count matrix stays subcritical (a strict
  subinvariant vector persists), so the Neumann solve is `(1 − M_N)⁻¹·d_N`, whose entries are
  rational in the counts through the adjugate and the determinant
  (`ContDiffAt.matrix_inv`).
* **Two arms, one skeleton argument.** Every statement at the mean is read on the priced skeleton
  `cutIf cut`, whose productions are those of the grammar; the generic statements are proved for any
  skeleton, and for a productive one at a mean point.

## Scope

* Smoothness is proved at the mean point (and at any point satisfying the stated
  nondegeneracy conditions); no formula for the derivative is given.
* The limit theorems that consume these facts are elsewhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace PricedGrammars

section MatrixCalculus

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Locally constant block sums have zero derivative.** If a map into families of rows is
differentiable at `x` and, near `x`, every row sums to a constant, then every row of its derivative
sums to zero in every direction. -/
theorem sum_fderiv_apply_eq_zero {β : V → Type*} [∀ R, Fintype (β R)]
    {F : E → ∀ R, β R → ℝ} {x : E} (hF : DifferentiableAt ℝ F x) {c : V → ℝ}
    (hc : ∀ᶠ y in 𝓝 x, ∀ R, ∑ p, F y R p = c R) (v : E) (R : V) :
    ∑ p, fderiv ℝ F x v R p = 0 := by
  set e : β R → (∀ R, β R → ℝ) →L[ℝ] ℝ := fun p =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β R => ℝ) p).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun R => β R → ℝ) R) with he
  have h1 : HasFDerivAt (fun y => ∑ p, F y R p) (∑ p, (e p).comp (fderiv ℝ F x)) x :=
    HasFDerivAt.fun_sum fun p _ => hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hF.hasFDerivAt R) p
  have h2 : HasFDerivAt (fun y => ∑ p, F y R p) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (c R) x).congr_of_eventuallyEq (hc.mono fun y hy => hy R)
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L v) h3
  simpa [he] using h4

end MatrixCalculus

namespace Skeleton

section Totals

variable {V : Type*} [Fintype V] (H : Skeleton V)

/-- **The pooled subtree charges read from a vector of totals**: at every rule `S`, the total on
`S` divided by the rule mass of the totals on the productions, `z_T(S)/Σ_{q ∈ S} z_cnt(q)`. JUNK
VALUE: `0` at a rule whose production totals sum to `0`. -/
noncomputable def pooledChargeOfTotals (z : ((Σ R : V, H.Production R) ⊕ V) → ℝ) : V → ℝ :=
  fun S => z (Sum.inr S) / H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S

/-- **The pooled shares read from a vector of totals**: the share map at counts of the production
totals, read at the pooled subtree charges of the totals. It inherits the junk values of both. -/
noncomputable def pooledSharesOfTotals (γ m0 : H.ProdFun) (z : ((Σ R : V, H.Production R) ⊕ V) → ℝ)
    :
    H.ProdFun :=
  H.shareAtCounts γ m0 (H.pooledChargeOfTotals z) (fun R p => z (Sum.inl ⟨R, p⟩))

variable {H}

/-- If a state `x` and counts `N` are differentiable functions of a parameter at a point, and the
counted production charge of the rule `R` does not vanish there, then the share row at `R` read from
them is differentiable in the parameter at that point. -/
theorem differentiableAt_rowShareAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : H.ProdFun) {x : E → V → ℝ} {N : E → H.ProdFun} {e : E}
    (hx : ∀ S, DifferentiableAt ℝ (fun y => x y S) e)
    (hN : ∀ R (p : H.Production R), DifferentiableAt ℝ (fun y => N y R p) e) {R : V}
    (hden : ∑ q, N e R q * H.prodChargeFun γ (x e) R q ≠ 0) (p : H.Production R) :
    DifferentiableAt ℝ (fun y => H.rowShareAt γ (x y) R (N y R) p) e := by
  have hw : ∀ q : H.Production R, DifferentiableAt ℝ (fun y => H.prodChargeFun γ (x y) R q) e
      := by
    intro q
    simp only [prodChargeFun_apply]
    exact (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun S _ => (hx S).const_mul _)
  have hs : DifferentiableAt ℝ (fun y => ∑ q, N y R q * H.prodChargeFun γ (x y) R q) e :=
    DifferentiableAt.fun_sum fun q _ => (hN R q).mul (hw q)
  have hnum : DifferentiableAt ℝ (fun y =>
      (H.n R : ℝ) * N y R p * H.prodChargeFun γ (x y) R p) e :=
    ((differentiableAt_const _).mul (hN R p)).mul (hw p)
  simp only [rowShareAt_apply]
  fun_prop (disch := exact hden)

/-- If a state `x` and counts `N` are `C^k` functions of a parameter at a point, for an order `k`
(the analytic order included), and the counted production charge of the rule `R` does not vanish
there, then the share row at `R` read from them is `C^k` in the parameter at that point. -/
theorem contDiffAt_rowShareAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} (γ : H.ProdFun) {x : E → V → ℝ} {N : E → H.ProdFun} {e : E}
    (hx : ∀ S, ContDiffAt ℝ k (fun y => x y S) e)
    (hN : ∀ R (p : H.Production R), ContDiffAt ℝ k (fun y => N y R p) e) {R : V}
    (hden : ∑ q, N e R q * H.prodChargeFun γ (x e) R q ≠ 0) (p : H.Production R) :
    ContDiffAt ℝ k (fun y => H.rowShareAt γ (x y) R (N y R) p) e := by
  have hw : ∀ q : H.Production R, ContDiffAt ℝ k (fun y => H.prodChargeFun γ (x y) R q) e := by
    intro q
    simp only [prodChargeFun_apply]
    exact contDiffAt_const.add (.sum fun S _ => contDiffAt_const.mul (hx S))
  simp only [rowShareAt_apply]
  exact ((contDiffAt_const.mul (hN R p)).mul (hw p)).div
    (.sum fun q _ => (hN R q).mul (hw q)) hden

/-- The counted production charge `Σ_q N(q)·γ_x(q)` of a rule is continuous at a point where the
state `x` and the counts `N`, functions of a parameter, are differentiable. -/
theorem continuousAt_sum_mul_prodChargeFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : H.ProdFun) {x : E → V → ℝ} {N : E → H.ProdFun} {e : E}
    (hx : ∀ S, DifferentiableAt ℝ (fun y => x y S) e)
    (hN : ∀ R (p : H.Production R), DifferentiableAt ℝ (fun y => N y R p) e) (R : V) :
    ContinuousAt (fun y => ∑ q, N y R q * H.prodChargeFun γ (x y) R q) e := by
  have hw : ∀ q : H.Production R, DifferentiableAt ℝ (fun y => H.prodChargeFun γ (x y) R q) e
      := by
    intro q
    simp only [prodChargeFun_apply]
    exact (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun S _ => (hx S).const_mul _)
  exact (DifferentiableAt.fun_sum fun q _ => (hN R q).mul (hw q)).continuousAt

/-- The share row sums to the out-degree wherever the counted production charge does not
vanish. -/
theorem sum_rowShareAt_eq (γ : H.ProdFun) (x : V → ℝ) (R : V) (q : H.Production R → ℝ)
    (hden : ∑ p, q p * H.prodChargeFun γ x R p ≠ 0) :
    ∑ p, H.rowShareAt γ x R q p = H.n R := by
  simp only [rowShareAt_apply]
  rw [← Finset.sum_div]
  rw [div_eq_iff hden, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

variable (γ m0 : H.ProdFun)

/-- **The pooled subtree charges of totals are `C^k`**, for every order `k`, at totals whose
production totals have positive mass at every rule. -/
theorem contDiffAt_pooledChargeOfTotals {k : WithTop ℕ∞}
    {z : ((Σ R : V, H.Production R) ⊕ V) → ℝ}
    (hmass : ∀ R, 0 < H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) R) :
    ContDiffAt ℝ k H.pooledChargeOfTotals z := by
  refine contDiffAt_pi.2 fun S => ?_
  have hm : ContDiffAt ℝ k (fun y : ((Σ R : V, H.Production R) ⊕ V) → ℝ =>
      H.ruleMass (fun R p => y (Sum.inl ⟨R, p⟩)) S) z := by
    simp only [ruleMass_apply]
    exact .sum fun p _ => contDiffAt_apply _ _ _ _
  simp only [pooledChargeOfTotals]
  exact (contDiffAt_apply _ _ _ _).div hm (hmass S).ne'

/-- Near totals whose production totals have positive mass at every rule, they still do. -/
theorem eventually_ruleMass_pos {ι : Type*} (f : (Σ R : V, H.Production R) → ι)
    {z : ι → ℝ} (hmass : ∀ R, 0 < H.ruleMass (fun R p => z (f ⟨R, p⟩)) R) :
    ∀ᶠ y in 𝓝 z, ∀ R, 0 < H.ruleMass (fun R p => y (f ⟨R, p⟩)) R := by
  refine Filter.eventually_all.2 fun R => ?_
  have hc : ContinuousAt (fun y : ι → ℝ => H.ruleMass (fun R p => y (f ⟨R, p⟩)) R) z := by
    simp only [ruleMass_apply]
    exact (continuous_finsetSum _ fun p _ => continuous_apply (f ⟨R, p⟩)).continuousAt
  exact hc.eventually (lt_mem_nhds (hmass R))

/-- **The pooled shares of totals are `C^k` for every `k`, with locally constant row sums**, at
totals whose production totals have positive mass at every rule and whose counted production charge
at the pooled subtree charges does not vanish at any rule. -/
theorem contDiffAt_pooledSharesOfTotals {z : ((Σ R : V, H.Production R) ⊕ V) → ℝ}
    (hmass : ∀ R, 0 < H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) R)
    (hden : ∀ R, ∑ q, z (Sum.inl ⟨R,
        q⟩) * H.prodChargeFun γ (H.pooledChargeOfTotals z) R q ≠ 0) :
    (∀ k : WithTop ℕ∞, ContDiffAt ℝ k (H.pooledSharesOfTotals γ m0) z) ∧
      ∀ᶠ y in 𝓝 z, ∀ R, ∑ p, H.pooledSharesOfTotals γ m0 y R p = H.n R := by
  have hx' : ∀ (k : WithTop ℕ∞) S, ContDiffAt ℝ k (fun y => H.pooledChargeOfTotals y S) z :=
    fun k => contDiffAt_pi.1 (contDiffAt_pooledChargeOfTotals hmass)
  have hx : ∀ S, DifferentiableAt ℝ (fun y => H.pooledChargeOfTotals y S) z := fun S =>
    (hx' 1 S).differentiableAt one_ne_zero
  have hN : ∀ R (p : H.Production R), DifferentiableAt ℝ
      (fun y : ((Σ R : V, H.Production R) ⊕ V) → ℝ => y (Sum.inl ⟨R, p⟩)) z := fun R p =>
    differentiableAt_apply _ _
  have hm_ev := eventually_ruleMass_pos Sum.inl hmass
  have hd_ev : ∀ᶠ y in 𝓝 z, ∀ R, ∑ q, y (Sum.inl ⟨R, q⟩) *
      H.prodChargeFun γ (H.pooledChargeOfTotals y) R q ≠ 0 :=
    Filter.eventually_all.2 fun R =>
      (continuousAt_sum_mul_prodChargeFun (N := fun y R p => y (Sum.inl ⟨R, p⟩)) γ hx hN
        R).eventually_ne (hden R)
  have heq : H.pooledSharesOfTotals γ m0 =ᶠ[𝓝 z] fun y R p =>
      H.rowShareAt γ (H.pooledChargeOfTotals y) R (fun p => y (Sum.inl ⟨R, p⟩)) p := by
    filter_upwards [hm_ev] with y hy
    funext R p
    exact H.shareAtCounts_of_pos γ m0 _ _ (hy R) p
  refine ⟨fun k => ContDiffAt.congr_of_eventuallyEq ?_ heq, ?_⟩
  · refine contDiffAt_pi.2 fun R => contDiffAt_pi.2 fun p => ?_
    exact contDiffAt_rowShareAt (N := fun y R p => y (Sum.inl ⟨R, p⟩)) γ (hx' k)
      (fun R p => contDiffAt_apply _ _ _ _) (hden R) p
  · filter_upwards [hm_ev, hd_ev] with y hy hd R
    simp only [pooledSharesOfTotals]
    rw [Finset.sum_congr rfl fun p _ => H.shareAtCounts_of_pos γ m0 _ _ (hy R) p]
    exact sum_rowShareAt_eq γ _ R _ (hd R)

end Totals

section CountSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V} (γ m0 : H.ProdFun)

omit [DecidableEq V] in
/-- The entries of the count matrix and the per-visit charge are `C^k` in the counts, for every
order `k`, at counts with positive mass at every rule. -/
theorem contDiffAt_countMatrix_countCharge {k : WithTop ℕ∞}
    {N0 : (Σ R : V, H.Production R) → ℝ}
    (hmass : ∀ R, 0 < H.ruleMass (fun R p => N0 ⟨R, p⟩) R) :
    (∀ R S, ContDiffAt ℝ k
      (fun N : (Σ R : V, H.Production R) → ℝ => H.countMatrix (fun R p => N ⟨R, p⟩) R S) N0) ∧
    ∀ R, ContDiffAt ℝ k
      (fun N : (Σ R : V, H.Production R) → ℝ => H.countCharge γ (fun R p => N ⟨R, p⟩) R) N0 := by
  refine ⟨fun R S => ?_, fun R => ?_⟩
  · have hne := (hmass R).ne'
    simp only [countMatrix_apply, ruleMass_apply] at hne ⊢
    exact ContDiffAt.div (.sum fun p _ => (contDiffAt_apply _ _ _ _).mul contDiffAt_const)
      (.sum fun p _ => contDiffAt_apply _ _ _ _) hne
  · have hne := (hmass R).ne'
    simp only [countCharge_apply, ruleMass_apply] at hne ⊢
    exact ContDiffAt.div (.sum fun p _ => (contDiffAt_apply _ _ _ _).mul contDiffAt_const)
      (.sum fun p _ => contDiffAt_apply _ _ _ _) hne

omit [DecidableEq V] in
/-- Strictly positive counts have positive mass at every rule: a rule has a production. -/
theorem ruleMass_pos_of_pos {N0 : (Σ R : V, H.Production R) → ℝ} (hpos : ∀ a, 0 < N0 a) (R : V) :
    0 < H.ruleMass (fun R p => N0 ⟨R, p⟩) R :=
  Finset.sum_pos (fun _ _ => hpos _) Finset.univ_nonempty

/-- **The count system solve is `C^k` in the counts**, for every order `k`, at strictly positive
counts whose count matrix has spectral radius below one: near such counts the Neumann solve is
`(1 − M_N)⁻¹·d_N`. -/
theorem contDiffAt_countSystemSolution {k : WithTop ℕ∞} {N0 : (Σ R : V, H.Production R) → ℝ}
    (hpos : ∀ a, 0 < N0 a)
    (hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N0 ⟨R, p⟩)).map Complex.ofReal) < 1) :
    ContDiffAt ℝ k
      (fun N : (Σ R : V, H.Production R) → ℝ => H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) N0
          := by
  have hmass := ruleMass_pos_of_pos hpos
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (contDiffAt_const (c := (0 : V → ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _)
  set M : ((Σ R : V, H.Production R) → ℝ) → Matrix V V ℝ :=
    fun N => H.countMatrix (fun R p => N ⟨R, p⟩) with hM
  set d : ((Σ R : V, H.Production R) → ℝ) → V → ℝ :=
    fun N => H.countCharge γ (fun R p => N ⟨R, p⟩) with hd
  obtain ⟨hMd, hdd⟩ := contDiffAt_countMatrix_countCharge (k := k) γ hmass
  have hMnn : ∀ N : (Σ R : V, H.Production R) → ℝ, (∀ a, 0 < N a) → ∀ i j, 0 ≤ M N i j := by
    intro N hN i j
    simp only [hM, countMatrix_apply, ruleMass_apply]
    exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hN _).le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun p _ => (hN _).le)
  -- the certificate vector `u = Σ_k M^k·1 ≥ 1`
  set u : V → ℝ := (M N0).neumannSolve 1 with hu
  have hu1 : ∀ i, 1 ≤ u i := Matrix.one_le_neumannSolve_one (hMnn N0 hpos) hsub
  have haff : u = 1 + M N0 *ᵥ u := Matrix.neumannSolve_affine hsub 1
  have hlt0 : ∀ i, (M N0 *ᵥ u) i < u i := by
    intro i
    have h := congrFun haff i
    simp only [Pi.add_apply, Pi.one_apply] at h
    linarith
  -- near `N0`: positive counts and a strict subinvariance certificate
  have hpos_ev : ∀ᶠ N in 𝓝 N0, ∀ a, 0 < N a :=
    Filter.eventually_all.2 fun a => (continuous_apply a).continuousAt.eventually
      (lt_mem_nhds (hpos a))
  have hlt_ev : ∀ᶠ N in 𝓝 N0, ∀ i, (M N *ᵥ u) i < u i := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun N => (M N *ᵥ u) i) N0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun j _ => (hMd i j).continuousAt.mul continuousAt_const
    exact hc.eventually (gt_mem_nhds (hlt0 i))
  have hsub_ev : ∀ᶠ N in 𝓝 N0, spectralRadius ℂ ((M N).map Complex.ofReal) < 1 := by
    filter_upwards [hpos_ev, hlt_ev] with N hN hN'
    exact Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (hMnn N hN)
      (fun i => lt_of_lt_of_le one_pos (hu1 i)) one_pos (by simpa only [pow_one] using hN')
  have heq : (fun N : (Σ R : V, H.Production R) → ℝ => H.countSystemSolution γ (fun R p => N ⟨R,
      p⟩))
      =ᶠ[𝓝 N0] fun N => (1 - M N)⁻¹ *ᵥ d N := by
    filter_upwards [hsub_ev] with N hN
    exact (Matrix.inv_one_sub_mulVec_eq_neumannSolve
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hN) (d N)).symm
  have hdet : (1 - M N0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_summable_pow_entry
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub))).ne_zero
  refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_pi.2 fun i => ?_) heq
  simp only [Matrix.mulVec, dotProduct]
  refine .sum fun j _ => ContDiffAt.mul ?_ (hdd j)
  refine ContDiffAt.matrix_inv (A := fun N => 1 - M N) (fun a b => ?_) hdet i j
  simp only [Matrix.sub_apply]
  exact contDiffAt_const.sub (hMd a b)

/-- **The shares of a count vector are `C^k` for every `k`, with locally constant row sums**, at
strictly positive counts whose count matrix has spectral radius below one and whose counted
production charge at the count system solve does not vanish at any rule. -/
theorem contDiffAt_countSystemShares {N0 : (Σ R : V, H.Production R) → ℝ}
    (hpos : ∀ a, 0 < N0 a)
    (hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N0 ⟨R, p⟩)).map Complex.ofReal) < 1)
    (hden : ∀ R, ∑ q, N0 ⟨R, q⟩ *
      H.prodChargeFun γ (H.countSystemSolution γ (fun R p => N0 ⟨R, p⟩)) R q ≠ 0) :
    (∀ k : WithTop ℕ∞, ContDiffAt ℝ k
      (fun N : (Σ R : V, H.Production R) → ℝ =>
        H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩)) N0) ∧
      ∀ᶠ N in 𝓝 N0, ∀ R,
        ∑ p, H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩) R p = H.n R := by
  have hx' : ∀ (k : WithTop ℕ∞) S, ContDiffAt ℝ k
      (fun N : (Σ R : V, H.Production R) → ℝ => H.countSystemSolution γ (fun R p => N ⟨R, p⟩) S) N0
          := fun k =>
    contDiffAt_pi.1 (contDiffAt_countSystemSolution γ hpos hsub)
  have hmass := ruleMass_pos_of_pos hpos
  have hx := fun S => (hx' 1 S).differentiableAt one_ne_zero
  have hN : ∀ R (p : H.Production R), DifferentiableAt ℝ
      (fun N : (Σ R : V, H.Production R) → ℝ => N ⟨R, p⟩) N0 := fun R p =>
    differentiableAt_apply _ _
  have hm_ev := eventually_ruleMass_pos (fun a => a) hmass
  have hd_ev : ∀ᶠ N in 𝓝 N0, ∀ R, ∑ q, N ⟨R, q⟩ *
      H.prodChargeFun γ (H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) R q ≠ 0 :=
    Filter.eventually_all.2 fun R =>
      (continuousAt_sum_mul_prodChargeFun (N := fun N R p => N ⟨R, p⟩) γ hx hN
        R).eventually_ne (hden R)
  have heq : (fun N : (Σ R : V, H.Production R) → ℝ => H.countSystemShares γ m0 (fun R p => N ⟨R,
      p⟩))
      =ᶠ[𝓝 N0] fun N R p =>
        H.rowShareAt γ (H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) R (fun p => N ⟨R, p⟩) p := by
    filter_upwards [hm_ev] with N hN
    funext R p
    exact H.shareAtCounts_of_pos γ m0 _ _ (hN R) p
  refine ⟨fun k => ContDiffAt.congr_of_eventuallyEq ?_ heq, ?_⟩
  · refine contDiffAt_pi.2 fun R => contDiffAt_pi.2 fun p => ?_
    exact contDiffAt_rowShareAt (N := fun N R p => N ⟨R, p⟩) γ (hx' k)
      (fun R p => contDiffAt_apply _ _ _ _) (hden R) p
  · filter_upwards [hm_ev, hd_ev] with N hN hd R
    simp only [countSystemShares]
    rw [Finset.sum_congr rfl fun p _ => H.shareAtCounts_of_pos γ m0 _ _ (hN R) p]
    exact sum_rowShareAt_eq γ _ R _ (hd R)

end CountSystem

section PerTree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The per-tree statistics** of a derivation `τ`: the production counts of the one-tree corpus of
`τ`, then its accumulated subtree charge at every rule (the piece charge on the cut arm). -/
noncomputable def perTreeStats (cut : Bool) (γ : G.ProdFun) (τ : G.Derivation s) :
    ((Σ R : V, G.Production R) ⊕ V) → ℝ :=
  Sum.elim (fun a => (Corpus.unweighted ![τ]).count a.1 a.2)
    (fun S => cond cut ((Corpus.unweighted ![τ]).pieceSubtreeCharge γ S)
      ((Corpus.unweighted ![τ]).subtreeCharge γ S))

/-- **The mean per-tree statistics** under the law at `(γ, m)` from `s`. JUNK VALUE: a coordinate
whose statistic is not integrable is `0`. -/
noncomputable def meanPerTreeStats (cut : Bool) (γ m : G.ProdFun) (s : V) :
    ((Σ R : V, G.Production R) ⊕ V) → ℝ :=
  fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ m s

/-- The production coordinates of the per-tree statistics are the production counts. -/
@[simp]
theorem perTreeStats_inl (cut : Bool) (γ : G.ProdFun) (τ : G.Derivation s)
    (a : Σ R : V, G.Production R) :
    perTreeStats cut γ τ (Sum.inl a) = (DerivationLaw.derivProductionCount G a.2 τ).toReal := by
  simp [perTreeStats, Corpus.count_apply, Corpus.unweighted]

/-- The rule coordinates of the per-tree statistics are the fringe totals of the accumulated charge
(of the accumulated piece charge on the cut arm). -/
theorem perTreeStats_inr (cut : Bool) (γ : G.ProdFun) (τ : G.Derivation s) (S : V) :
    perTreeStats cut γ τ (Sum.inr S) = (DerivationLaw.derivFringeTotal
      (cond cut (G.pieceAccumulatedCharge γ) (G.accumulatedCharge γ)) S τ).toReal := by
  cases cut <;>
    simp [perTreeStats, Corpus.subtreeCharge_apply, Corpus.pieceSubtreeCharge_apply,
      Corpus.unweighted]

open DerivationLaw in
/-- **The mean per-tree statistics at a share vector.** At an admissible charge and a share vector
`m*`, on either arm, with `v(R)` the mean rule count (the rule mass of the mean production counts):
every rule has `v(R) > 0`, the mean count of a production is `v(R)·Q(p|R)` with `Q` the drawn rows,
and the mean subtree charge at a rule is `v(S)·Γ̄^γ_Q(S)`, the expected charge of `Q` on the
priced skeleton. -/
theorem meanPerTreeStats_structure {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) :
    (∀ R, 0 < G.ruleMass (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)) R) ∧
    (∀ R (p : G.Production R), meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩) =
      G.ruleMass (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)) R *
        G.drawnChart cut γ mstar R p) ∧
    ∀ S, meanPerTreeStats cut γ mstar s (Sum.inr S) =
      G.ruleMass (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)) S *
        (G.cutIf cut).expectedCharge γ (G.drawnChart cut γ mstar) S := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  have hlaw := shareLaw_eq_derivPMF hadm cut hmstar s
  set Q := G.drawnChart cut γ mstar with hQdef
  set μ := derivPMF (ResidualLedger.lawOf G Q) hL s with hμ
  set v : V → ℝ := fun R => (PMF.expect μ (fun w => derivVisits G w R)).toReal with hv
  have hvpos : ∀ R, 0 < v R := fun R => ENNReal.toReal_pos
    (expect_derivVisits_ne_zero hQ hpos hL (hadm.preconditioned R))
    (expect_derivVisits_ne_top hQ hL s R)
  have hcnt : ∀ R (p : G.Production R), meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩) = v R * Q R
      p
      := by
    intro R p
    have hfin := expect_derivProductionCount_ne_top hQ hL s p
    simp only [meanPerTreeStats, perTreeStats_inl]
    rw [hlaw, PMF.integral_toReal _ _ hfin, expect_derivProductionCount_eq hQ hL s p,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (hQ.1 R p)]
  have hmass : ∀ R, G.ruleMass (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)) R = v R
      := by
    intro R
    simp only [ruleMass_apply, hcnt]
    rw [← Finset.mul_sum, hQ.2 R, mul_one]
  refine ⟨fun R => by rw [hmass]; exact hvpos R, fun R p => by rw [hmass, hcnt], fun S => ?_⟩
  rw [hmass]
  simp only [meanPerTreeStats, perTreeStats_inr]
  rw [hlaw]
  cases cut
  · have hE := expect_derivFringeTotal_accumulatedCharge hQ hL
      (fun R p => (hadm.charge_pos R p).le) s S
    have hfin : PMF.expect μ (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) ≠ ⊤ := by
      rw [hE]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S)
        ENNReal.ofReal_ne_top
    simp only [cond_false]
    rw [PMF.integral_toReal _ _ hfin, hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (ChargedChartBijection.expectedCharge_nonneg hadm.charge_pos hQ.1 S)]
    rfl
  · have hE := expect_derivFringeTotal_pieceAccumulatedCharge hQ hL
      (fun R p => (hadm.charge_pos R p).le) s S
    have hfin : PMF.expect μ (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) ≠ ⊤ := by
      rw [hE]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S)
        ENNReal.ofReal_ne_top
    simp only [cond_true]
    rw [PMF.integral_toReal _ _ hfin, hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (ChargedChartBijection.expectedCharge_nonneg (G := Condensation.cutGraph G)
          hadm.charge_pos
        hQ.1 S)]
    rfl

open DerivationLaw in
/-- **The per-tree statistics are square integrable** under the law at a share vector of an
admissible grammar, on either arm: every coordinate is dominated by a power of the size, whose
moments are all finite. -/
theorem memLp_perTreeStats {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (j : (Σ R : V, G.Production R) ⊕ V) :
    MemLp (fun τ => perTreeStats cut γ τ j) 2 (G.shareLaw cut γ mstar s) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  rw [G.shareLaw_of_isProperLaw cut γ mstar s hQ]
  set c : ℝ := ∑ R, ∑ p : G.Production R, |γ R p| with hcdef
  have hc : ∀ T (q : G.Production T), γ T q ≤ c := fun T q =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun q : G.Production T => |γ T q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, |γ R p|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ T)))
  rcases j with a | S
  · simp only [perTreeStats_inl]
    refine memLp_two_of_le_pow_size hQ hsub (c := 1) 1 fun w => ?_
    rw [ENNReal.ofReal_one, one_mul, pow_one]
    exact derivProductionCount_le_size a.2 w
  · simp only [perTreeStats_inr]
    cases cut
    · refine memLp_two_of_le_pow_size hQ hsub (c := c) 2 fun w => ?_
      refine derivFringeTotal_le_sq_size hc (fun T u => ?_) S w
      rw [accumulatedCharge_eq_derivAccum]
      exact le_rfl
    · exact memLp_two_of_le_pow_size hQ hsub (c := c) 2 fun w =>
        derivFringeTotal_le_sq_size hc (pieceAccumulatedCharge_le γ) S w

end PerTree

section MeanPoint

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V} {γ mstar : H.ProdFun}

/-- **The pooled subtree charges at a mean point.** On a productive grammar at a positive charge and
a share vector `m*`, if the rule totals are `v(S)·Γ̄^γ_Q(S)`, with `Q = chart γ m*` and `v` the rule
mass of the production totals, positive at every rule, then the pooled subtree charges of the totals
are the solved charges `Γ̄_{γ,m*}`. -/
theorem pooledChargeOfTotals_eq_of_mean (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector mstar) {z : ((Σ R : V, H.Production R) ⊕ V)
        → ℝ}
    (hv : ∀ R, 0 < H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) R)
    (hT : ∀ S, z (Sum.inr S) = H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S *
      H.expectedCharge γ (H.chart γ mstar) S) :
    H.pooledChargeOfTotals z = H.chargedLfp γ mstar := by
  rw [← H.expectedCharge_chart hprod hγ hm]
  funext S
  simp only [pooledChargeOfTotals]
  rw [hT S, mul_div_cancel_left₀ _ (hv S).ne']

/-- **The pooled shares at a mean point.** On a productive grammar at a positive charge `γ` and a
share vector `m*`, let the production totals be `v(R)·Q(p|R)` and the rule totals `v(S)·Γ̄^γ_Q(S)`,
with `Q = chart γ m*`, `Γ̄^γ_Q` its expected charge and `v` the rule mass of the production totals,
positive at every rule. Then, for any base shares, the pooled shares of the totals are `m*`, the map
from totals to pooled shares is `C^k` there for every `k`, and near the totals every row of the
pooled shares sums to the out-degree. -/
theorem pooledSharesOfTotals_eq_of_mean (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector mstar) (m0 : H.ProdFun)
    {z : ((Σ R : V, H.Production R) ⊕ V) → ℝ}
    (hv : ∀ R, 0 < H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) R)
    (hcnt : ∀ R (p : H.Production R), z (Sum.inl ⟨R, p⟩) =
      H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) R * H.chart γ mstar R p)
    (hT : ∀ S, z (Sum.inr S) = H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S *
      H.expectedCharge γ (H.chart γ mstar) S) :
    H.pooledSharesOfTotals γ m0 z = mstar ∧
      (∀ k : WithTop ℕ∞, ContDiffAt ℝ k (H.pooledSharesOfTotals γ m0) z) ∧
      ∀ᶠ y in 𝓝 z, ∀ R, ∑ p, H.pooledSharesOfTotals γ m0 y R p = H.n R := by
  obtain ⟨hQ, -, hQsub⟩ := ChargedChartBijection.chart_mem hprod hγ hm
  have hW := pooledChargeOfTotals_eq_of_mean hprod hγ hm hv hT
  rw [← H.expectedCharge_chart hprod hγ hm] at hW
  set Q := H.chart γ mstar with hQdef
  set v : V → ℝ := fun R => H.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) R with hvdef
  have hrow : ∀ R, (fun p => z (Sum.inl ⟨R, p⟩)) = fun p => v R * Q R p := fun R =>
    funext fun p => hcnt R p
  have hden : ∀ R, ∑ q, z (Sum.inl ⟨R, q⟩) *
      H.prodChargeFun γ (H.pooledChargeOfTotals z) R q ≠ 0 := by
    intro R
    rw [hW]
    have h1 : ∑ q, z (Sum.inl ⟨R, q⟩) * H.prodChargeFun γ (H.expectedCharge γ Q) R q =
        v R * ∑ q, Q R q * H.prodChargeAtExpected γ Q R q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcnt R q]
      change v R * Q R q * H.prodChargeFun γ (H.expectedCharge γ Q) R q =
        v R * (Q R q * H.prodChargeFun γ (H.expectedCharge γ Q) R q)
      ring
    rw [h1, ChargedChartBijection.sum_mul_prodChargeAtExpected hQsub γ R]
    exact mul_ne_zero (hv R).ne' (ChargedChartBijection.expectedCharge_pos hγ hQ hQsub R).ne'
  obtain ⟨hdiff, hsum⟩ := contDiffAt_pooledSharesOfTotals γ m0 hv hden
  refine ⟨funext fun R => funext fun p => ?_, hdiff, hsum⟩
  simp only [pooledSharesOfTotals]
  rw [H.shareAtCounts_of_pos γ m0 _ _ (hv R) p, hW, hrow R,
    H.rowShareAt_const_mul γ _ R (Q R) (hv R).ne' p, H.rowShareAt_expectedCharge hQsub γ R p,
    ChargedChartBijection.chartInv_chart hprod hγ hm]

/-- **The count system at a mean point.** On a productive grammar at a positive charge and a share
vector `m*`, if the counts are `v(R)·Q(p|R)` with `Q = chart γ m*` and `v` their (positive) rule
mass, then the count matrix is the mean matrix of `Q` and the count system solve is the solved
charge `Γ̄_{γ,m*}`. -/
theorem countSystemSolution_eq_of_mean (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector mstar) {N : H.ProdFun}
    (hv : ∀ R, 0 < H.ruleMass N R) (hcnt : ∀ R (p : H.Production R), N R p =
      H.ruleMass N R * H.chart γ mstar R p) :
    H.countMatrix N = H.meanMatrix (H.chart γ mstar) ∧
    H.countSystemSolution γ N = H.chargedLfp γ mstar := by
  have hM : H.countMatrix N = H.meanMatrix (H.chart γ mstar) := by
    ext R S
    rw [countMatrix_apply, div_eq_iff (hv R).ne']
    simp only [meanMatrix, Matrix.of_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [hcnt R p]; ring
  have hd : H.countCharge γ N = H.chargePerNode γ (H.chart γ mstar) := by
    funext R
    rw [countCharge_apply, chargePerNode_apply, div_eq_iff (hv R).ne', Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [hcnt R p]; ring
  refine ⟨hM, ?_⟩
  rw [← H.expectedCharge_chart hprod hγ hm]
  funext R
  rw [countSystemSolution_apply, expectedCharge_apply, hM, hd]

/-- **The count shares at a mean point.** On a productive grammar at a positive charge `γ` and a
share vector `m*`, let the counts be `v(R)·Q(p|R)`, with `Q = chart γ m*` and `v` their rule mass,
positive at every rule. Then, for any base shares, the shares of the counts are `m*`, the map from
counts to shares is `C^k` there for every `k`, and near the counts every row of the shares sums to
the out-degree. -/
theorem countSystemShares_eq_of_mean (hprod : H.Productive)
    (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector mstar) (m0 : H.ProdFun)
    {N : (Σ R : V, H.Production R) → ℝ} (hv : ∀ R, 0 < H.ruleMass (fun R p => N ⟨R, p⟩) R)
    (hcnt : ∀ R (p : H.Production R), N ⟨R, p⟩ =
      H.ruleMass (fun R p => N ⟨R, p⟩) R * H.chart γ mstar R p) :
    H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩) = mstar ∧
    (∀ k : WithTop ℕ∞, ContDiffAt ℝ k
      (fun N : (Σ R : V, H.Production R) → ℝ => H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩)) N) ∧
    ∀ᶠ y in 𝓝 N, ∀ R,
      ∑ p, H.countSystemShares γ m0 (fun R p => y ⟨R, p⟩) R p = H.n R := by
  obtain ⟨hQ, hQpos, hQsub⟩ := ChargedChartBijection.chart_mem hprod hγ hm
  obtain ⟨hM, hx⟩ := countSystemSolution_eq_of_mean hprod hγ hm hv hcnt
  rw [← H.expectedCharge_chart hprod hγ hm] at hx
  set Q := H.chart γ mstar with hQdef
  set v : V → ℝ := fun R => H.ruleMass (fun R p => N ⟨R, p⟩) R with hvdef
  have hpos : ∀ a, 0 < N a := fun a => by
    rw [hcnt a.1 a.2]
    exact mul_pos (hv a.1) (hQpos a.1 a.2)
  have hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N ⟨R, p⟩)).map Complex.ofReal) < 1 := by
    rw [hM]
    exact hQsub
  have hden : ∀ R, ∑ q, N ⟨R, q⟩ *
      H.prodChargeFun γ (H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) R q ≠ 0 := by
    intro R
    rw [hx]
    have h1 : ∑ q, N ⟨R, q⟩ * H.prodChargeFun γ (H.expectedCharge γ Q) R q =
        v R * ∑ q, Q R q * H.prodChargeAtExpected γ Q R q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcnt R q]
      change v R * Q R q * H.prodChargeFun γ (H.expectedCharge γ Q) R q =
        v R * (Q R q * H.prodChargeFun γ (H.expectedCharge γ Q) R q)
      ring
    rw [h1, ChargedChartBijection.sum_mul_prodChargeAtExpected hQsub γ R]
    exact mul_ne_zero (hv R).ne' (ChargedChartBijection.expectedCharge_pos hγ hQ hQsub R).ne'
  obtain ⟨hdiff, hsum⟩ := contDiffAt_countSystemShares γ m0 hpos hsub hden
  refine ⟨funext fun R => funext fun p => ?_, hdiff, hsum⟩
  have hrow : (fun p => N ⟨R, p⟩) = fun p => v R * Q R p := funext fun p => hcnt R p
  simp only [countSystemShares]
  rw [H.shareAtCounts_of_pos γ m0 _ _ (hv R) p, hx, hrow,
    H.rowShareAt_const_mul γ _ R (Q R) (hv R).ne' p, H.rowShareAt_expectedCharge hQsub γ R p,
    ChargedChartBijection.chartInv_chart hprod hγ hm]

end Generic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The pooled share map of the priced skeleton**, on totals indexed by the grammar's productions
and rules: the share map at counts of `cutIf cut` read at the pooled subtree charges of the
totals. It is `pooledSharesOfTotals` of the priced skeleton, read with the grammar's index types.
JUNK VALUE: the pooled subtree charge reads `0` at a rule whose productions have total count `0`. -/
noncomputable def pooledShareMap (cut : Bool) (γ m0 : G.ProdFun)
    (z : ((Σ R : V, G.Production R) ⊕ V) → ℝ) : G.ProdFun :=
  (G.cutIf cut).shareAtCounts γ m0
    (fun S => z (Sum.inr S) / G.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S)
    (fun R p => z (Sum.inl ⟨R, p⟩))

/-- **The count share map of the priced skeleton**, on counts indexed by the grammar's productions:
the shares of a count vector (count system and share map) of `cutIf cut`. -/
noncomputable def countShareMap (cut : Bool) (γ m0 : G.ProdFun) (z : (Σ R : V, G.Production R) → ℝ)
    :
    G.ProdFun :=
  (G.cutIf cut).countSystemShares γ m0 (fun R p => z ⟨R, p⟩)

/-- **The pooled subtree charges at the mean totals are the solved charges.** At an
admissible charge and a share vector `m*`, on either arm, the pooled subtree charges of the mean
per-tree statistics are the solved charges `Γ̄_{γ,m*}` of the priced skeleton, and the pooled
subtree charges of totals are differentiable at the mean totals. -/
theorem pooledChargeOfTotals_meanPerTreeStats (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) :
    G.pooledChargeOfTotals (meanPerTreeStats cut γ mstar s) =
      (G.cutIf cut).chargedLfp γ mstar ∧
    DifferentiableAt ℝ G.pooledChargeOfTotals (meanPerTreeStats cut γ mstar s) := by
  have hprod : (G.cutIf cut).Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  obtain ⟨hv, -, hT⟩ := meanPerTreeStats_structure hadm cut hmstar
  exact ⟨pooledChargeOfTotals_eq_of_mean (H := G.cutIf cut) hprod hadm.charge_pos
    hmstar hv hT,
    (contDiffAt_pooledChargeOfTotals (H := G) (k := 1) hv).differentiableAt one_ne_zero⟩

/-- **The pooled share map is smooth at the mean totals.** At an admissible charge and a share
vector `m*`, on either arm, for any base shares: the pooled share map at the mean per-tree
statistics is `m*`; it is `C^k` there for every order `k`, the analytic one included; and near the
mean totals every row of it sums to the out-degree. -/
theorem contDiffAt_pooledShareMap_meanPerTreeStats (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    pooledShareMap cut γ m0 (meanPerTreeStats cut γ mstar s) = mstar ∧
    (∀ k : WithTop ℕ∞, ContDiffAt ℝ k (pooledShareMap cut γ m0)
      (meanPerTreeStats cut γ mstar s)) ∧
    ∀ᶠ z in 𝓝 (meanPerTreeStats cut γ mstar s), ∀ R,
      ∑ p, pooledShareMap cut γ m0 z R p = G.n R := by
  have hprod : (G.cutIf cut).Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  obtain ⟨hv, hcnt, hT⟩ := meanPerTreeStats_structure hadm cut hmstar
  exact pooledSharesOfTotals_eq_of_mean (H := G.cutIf cut) hprod hadm.charge_pos
    hmstar m0 hv hcnt hT

/-- **The pooled shares at the mean totals.** At an admissible charge and a share vector `m*`, on
either arm, for any base shares: the pooled share map at the mean per-tree statistics is `m*`; the
map is differentiable at the mean totals; and near the mean totals every row of it sums to the
out-degree. -/
theorem pooledShareMap_meanPerTreeStats (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    pooledShareMap cut γ m0 (meanPerTreeStats cut γ mstar s) = mstar ∧
    DifferentiableAt ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s) ∧
    ∀ᶠ z in 𝓝 (meanPerTreeStats cut γ mstar s), ∀ R, ∑ p, pooledShareMap cut γ m0 z R p = G.n R
        :=
  have h := contDiffAt_pooledShareMap_meanPerTreeStats hadm cut hmstar m0
  ⟨h.1, (h.2.1 1).differentiableAt one_ne_zero, h.2.2⟩

/-- **The count share map is smooth at the mean counts.** At an admissible charge and a share vector
`m*`, on either arm, for any base shares: the count share map at the mean production counts is
`m*`; it is `C^k` there for every order `k`, the analytic one included; and near the mean counts
every row of it sums to the out-degree. -/
theorem contDiffAt_countShareMap_meanPerTreeStats (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    countShareMap cut γ m0 (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) = mstar ∧
    (∀ k : WithTop ℕ∞, ContDiffAt ℝ k (countShareMap cut γ m0)
      (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a))) ∧
    ∀ᶠ z in 𝓝 (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)), ∀ R,
      ∑ p, countShareMap cut γ m0 z R p = G.n R := by
  have hprod : (G.cutIf cut).Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  obtain ⟨hv, hcnt, -⟩ := meanPerTreeStats_structure hadm cut hmstar
  exact countSystemShares_eq_of_mean (H := G.cutIf cut) hprod hadm.charge_pos
    hmstar m0 (N := fun a => meanPerTreeStats (G := G) cut γ mstar s (Sum.inl a)) hv hcnt

/-- **The count shares at the mean counts.** At an admissible charge and a share vector `m*`, on
either arm, for any base shares: the count share map at the mean production counts is `m*`; the
map is differentiable at the mean counts; and near the mean counts every row of it sums to the
out-degree. -/
theorem countShareMap_meanPerTreeStats (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    countShareMap cut γ m0 (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) = mstar ∧
    DifferentiableAt ℝ (countShareMap cut γ m0) (fun a => meanPerTreeStats cut γ mstar s (Sum.inl
        a)) ∧
    ∀ᶠ z in 𝓝 (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)), ∀ R,
      ∑ p, countShareMap cut γ m0 z R p = G.n R :=
  have h := contDiffAt_countShareMap_meanPerTreeStats hadm cut hmstar m0
  ⟨h.1, (h.2.1 1).differentiableAt one_ne_zero, h.2.2⟩

/-- **The shares of a count vector are continuous within nonnegative counts** at nonnegative
counts with positive mass at every rule, a count matrix of spectral radius below one, and a
counted production charge at the count system solve that vanishes at no rule. -/
theorem continuousWithinAt_countSystemShares {V : Type*} [Fintype V] [DecidableEq V]
    {H : PricedGrammars.Skeleton V} (γ m0 : H.ProdFun) {N0 : (R : V) × H.Production R
        → ℝ}
    (hnn : (0 : (R : V) × H.Production R → ℝ) ≤ N0)
    (hmass : ∀ (R : V), (0 : ℝ) < H.ruleMass (fun R p ↦ N0 (Sigma.mk R p)) R)
    (hsub : spectralRadius ℂ ((H.countMatrix fun R p ↦ N0 (Sigma.mk R p)).map Complex.ofReal) <
      (1 : ENNReal))
    (hden : ∀ (R : V), ∑ q, N0 (Sigma.mk R q) *
      H.prodChargeFun γ (H.countSystemSolution γ fun R p ↦ N0 (Sigma.mk R p)) R q ≠ (0 : ℝ)) :
    ContinuousWithinAt (fun N ↦ H.countSystemShares γ m0 fun R p ↦ N (Sigma.mk R p))
      {N | (0 : (R : V) × H.Production R → ℝ) ≤ N} N0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (continuous_of_const fun _ _ => Subsingleton.elim _ _).continuousWithinAt
  set M : ((Σ R : V, H.Production R) → ℝ) → Matrix V V ℝ :=
    fun N => H.countMatrix (fun R p => N ⟨R, p⟩) with hM
  set d : ((Σ R : V, H.Production R) → ℝ) → V → ℝ :=
    fun N => H.countCharge γ (fun R p => N ⟨R, p⟩) with hd
  obtain ⟨hMd', hdd'⟩ := contDiffAt_countMatrix_countCharge (k := 1) γ hmass
  have hMd := fun R S => (hMd' R S).differentiableAt one_ne_zero
  have hdd := fun R => (hdd' R).differentiableAt one_ne_zero
  have hMnn : ∀ N : (Σ R : V, H.Production R) → ℝ, 0 ≤ N → ∀ i j, 0 ≤ M N i j :=
    fun N hN => H.countMatrix_nonneg fun R p => hN ⟨R, p⟩
  -- the certificate vector `u = Σ_k M^k·1 ≥ 1`
  set u : V → ℝ := (M N0).neumannSolve 1 with hu
  have hu1 : ∀ i, 1 ≤ u i := Matrix.one_le_neumannSolve_one (hMnn N0 hnn) hsub
  have haff : u = 1 + M N0 *ᵥ u := Matrix.neumannSolve_affine hsub 1
  have hlt0 : ∀ i, (M N0 *ᵥ u) i < u i := by
    intro i
    have h := congrFun haff i
    simp only [Pi.add_apply, Pi.one_apply] at h
    linarith
  have hlt_ev : ∀ᶠ N in 𝓝 N0, ∀ i, (M N *ᵥ u) i < u i := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : ContinuousAt (fun N => (M N *ᵥ u) i) N0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact (DifferentiableAt.fun_sum fun j _ => (hMd i j).mul_const (u j)).continuousAt
    exact hc.eventually (gt_mem_nhds (hlt0 i))
  have hsub_ev : ∀ᶠ N in 𝓝[{N | 0 ≤ N}] N0,
      spectralRadius ℂ ((M N).map Complex.ofReal) < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt_ev] with N hN hN'
    exact Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (hMnn N hN)
      (fun i => lt_of_lt_of_le one_pos (hu1 i)) one_pos (by simpa only [pow_one] using hN')
  set x : ((Σ R : V, H.Production R) → ℝ) → V → ℝ := fun N => (1 - M N)⁻¹ *ᵥ d N with hx
  have hxsol : ∀ N, spectralRadius ℂ ((M N).map Complex.ofReal) < 1 →
      H.countSystemSolution γ (fun R p => N ⟨R, p⟩) = x N := fun N hN =>
    (Matrix.inv_one_sub_mulVec_eq_neumannSolve
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hN) (d N)).symm
  have hdet : (1 - M N0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_summable_pow_entry
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub))).ne_zero
  have hxd : ∀ S, DifferentiableAt ℝ (fun N => x N S) N0 := fun S =>
    DifferentiableAt.matrix_inv_mulVec (A := fun N => 1 - M N)
      (fun k l => by
        simp only [Matrix.sub_apply]
        exact (differentiableAt_const _).sub (hMd k l)) hdd hdet S
  have hNd : ∀ R (p : H.Production R), DifferentiableAt ℝ
      (fun N : (Σ R : V, H.Production R) → ℝ => N ⟨R, p⟩) N0 := fun R p =>
    differentiableAt_apply _ _
  have hden' : ∀ R, ∑ q, N0 ⟨R, q⟩ * H.prodChargeFun γ (x N0) R q ≠ 0 := fun R => by
    rw [← hxsol N0 hsub]
    exact hden R
  have hrhs : DifferentiableAt ℝ (fun N : (Σ R : V, H.Production R) → ℝ => fun R p =>
      H.rowShareAt γ (x N) R (fun p => N ⟨R, p⟩) p) N0 :=
    differentiableAt_pi.2 fun R => differentiableAt_pi.2 fun p =>
      differentiableAt_rowShareAt (N := fun N R p => N ⟨R, p⟩) γ hxd hNd (hden' R) p
  have hm_ev := eventually_ruleMass_pos (H := H) (fun a => a) hmass
  have hval : ∀ N : (Σ R : V, H.Production R) → ℝ, (∀ R, 0 < H.ruleMass (fun R p => N ⟨R, p⟩) R) →
      spectralRadius ℂ ((M N).map Complex.ofReal) < 1 →
      H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩) =
        fun R p => H.rowShareAt γ (x N) R (fun p => N ⟨R, p⟩) p := by
    intro N hN hρ
    funext R p
    rw [countSystemShares_eq, H.shareAtCounts_of_pos γ m0 _ _ (hN R) p, hxsol N hρ]
  refine hrhs.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hval N0 hmass hsub)
  filter_upwards [hsub_ev, nhdsWithin_le_nhds hm_ev] with N hρ hN
  exact hval N hN hρ

/-- **Splicing two summable count vectors along a closed set keeps the spectral radius below
one.** Let `N₁, N₂ ≥ 0` have count matrices with entrywise summable powers, and let the rules of
positive `N₁`-mass be closed under reference by the productions with `N₁ > 0`. The count vector
equal to `N₁` on the rules of positive `N₁`-mass and to `N₂` elsewhere has a count matrix of
spectral radius below one. -/
theorem spectralRadius_countMatrix_splice_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : PricedGrammars.Skeleton V) [Nonempty V] {N₁ N₂ : H.ProdFun}
    (h1 : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ N₁ R p)
    (h2 : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ N₂ R p)
    (hs1 : ∀ (i j : V), Summable fun k ↦ (H.countMatrix N₁ ^ k) i j)
    (hs2 : ∀ (i j : V), Summable fun k ↦ (H.countMatrix N₂ ^ k) i j)
    (hclosed : ∀ (R : V) (p : H.Production R) (S : V), (0 : ℝ) < N₁ R p → H.mult R p S ≠ (0 : ℕ) →
      (0 : ℝ) < H.ruleMass N₁ S) :
    spectralRadius ℂ ((H.countMatrix fun R p ↦ if (0 : ℝ) < H.ruleMass N₁ R then N₁ R p else N₂ R
    p).map Complex.ofReal) < (1 : ENNReal) := by
  set A : V → Prop := fun R => 0 < H.ruleMass N₁ R with hA
  set N : H.ProdFun := fun R p => if A R then N₁ R p else N₂ R p with hN
  set M1 := H.countMatrix N₁ with hM1
  set M2 := H.countMatrix N₂ with hM2
  have hnn1 : ∀ i j, 0 ≤ M1 i j := H.countMatrix_nonneg h1
  have hnn2 : ∀ i j, 0 ≤ M2 i j := H.countMatrix_nonneg h2
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := fun R p => by
    simp only [hN]
    split_ifs
    · exact h1 R p
    · exact h2 R p
  have hrow : ∀ R S, H.countMatrix N R S = if A R then M1 R S else M2 R S := by
    intro R S
    by_cases hR : A R
    · simp only [hN, countMatrix_apply, ruleMass_apply, if_pos hR, hM1]
    · simp only [hN, countMatrix_apply, ruleMass_apply, if_neg hR, hM2]
  have hρ1 := (Matrix.spectralRadius_lt_one_iff_summable_pow_apply hnn1).2 hs1
  have hρ2 := (Matrix.spectralRadius_lt_one_iff_summable_pow_apply hnn2).2 hs2
  set y1 := M1.neumannSolve 1 with hy1
  set y2 := M2.neumannSolve 1 with hy2
  have hy1one : ∀ i, 1 ≤ y1 i := Matrix.one_le_neumannSolve_one hnn1 hρ1
  have hy2one : ∀ i, 1 ≤ y2 i := Matrix.one_le_neumannSolve_one hnn2 hρ2
  have hy1aff : ∀ i, (M1 *ᵥ y1) i = y1 i - 1 := fun i => by
    have h := congrFun (Matrix.neumannSolve_affine hρ1 1) i
    simp only [Pi.add_apply, Pi.one_apply] at h
    rw [← hy1] at h
    linarith
  have hy2aff : ∀ i, (M2 *ᵥ y2) i = y2 i - 1 := fun i => by
    have h := congrFun (Matrix.neumannSolve_affine hρ2 1) i
    simp only [Pi.add_apply, Pi.one_apply] at h
    rw [← hy2] at h
    linarith
  -- the counted rules send no reference outside themselves
  have hzero : ∀ R S, A R → ¬ A S → M1 R S = 0 := by
    intro R S _ hS
    rw [hM1, countMatrix_apply]
    refine div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun p _ => ?_))
    rcases (h1 R p).lt_or_eq with hp | hp
    · by_cases hm : H.mult R p S = 0
      · simp [hm]
      · exact absurd (hclosed R p S hp hm) hS
    · rw [← hp, zero_mul]
  set K : ℝ := 1 + ∑ R, ∑ S, M2 R S * y1 S with hK
  have hBK : ∀ R, ∑ S, M2 R S * y1 S ≤ K - 1 := fun R => by
    rw [hK, add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun R => ∑ S, M2 R S * y1 S)
      (fun R _ => Finset.sum_nonneg fun S _ =>
        mul_nonneg (hnn2 R S) (zero_le_one.trans (hy1one S))) (Finset.mem_univ R)
  have hK1 : 1 ≤ K := by
    have := hBK (Classical.arbitrary V)
    have h0 : 0 ≤ ∑ S, M2 (Classical.arbitrary V) S * y1 S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (hnn2 _ S) (zero_le_one.trans (hy1one S))
    linarith
  set z : V → ℝ := fun R => if A R then y1 R else K * y2 R with hz
  have hzpos : ∀ R, 0 < z R := fun R => by
    simp only [hz]
    split_ifs
    · exact zero_lt_one.trans_le (hy1one R)
    · exact mul_pos (zero_lt_one.trans_le hK1) (zero_lt_one.trans_le (hy2one R))
  have hzle : ∀ S, z S ≤ y1 S + K * y2 S := fun S => by
    have h1' : 0 ≤ y1 S := zero_le_one.trans (hy1one S)
    have h2' : 0 ≤ K * y2 S := mul_nonneg (zero_le_one.trans hK1) (zero_le_one.trans (hy2one S))
    simp only [hz]
    split_ifs <;> linarith
  have hlt : ∀ R, (H.countMatrix N *ᵥ z) R < z R := by
    intro R
    simp only [Matrix.mulVec, dotProduct, hrow]
    by_cases hR : A R
    · simp only [if_pos hR]
      have heq : ∑ S, M1 R S * z S = ∑ S, M1 R S * y1 S := Finset.sum_congr rfl fun S _ => by
        by_cases hS : A S
        · simp only [hz, if_pos hS]
        · rw [hzero R S hR hS, zero_mul, zero_mul]
      have h := hy1aff R
      simp only [Matrix.mulVec, dotProduct] at h
      rw [heq, h]
      simp only [hz, if_pos hR]
      linarith
    · simp only [if_neg hR]
      have hle : ∑ S, M2 R S * z S ≤ ∑ S, M2 R S * y1 S + K * ∑ S, M2 R S * y2 S := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun S _ => by
          have := mul_le_mul_of_nonneg_left (hzle S) (hnn2 R S)
          linarith
      have h := hy2aff R
      simp only [Matrix.mulVec, dotProduct] at h
      rw [h] at hle
      have := hBK R
      simp only [hz, if_neg hR]
      nlinarith
  exact Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (H.countMatrix_nonneg hN0) hzpos one_pos
    (by simpa only [pow_one] using hlt)

end MeanPoint

end Skeleton

end PricedGrammars

/-! ### Counts with zero entries -/

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

section CountSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}

/-- Near counts of positive mass at every rule whose count matrix has spectral radius below one,
the count matrix keeps spectral radius below one. The counts may have zero or negative entries. -/
theorem eventually_spectralRadius_countMatrix_lt_one {N0 : (Σ R : V, H.Production R) → ℝ}
    (hmass : ∀ R, 0 < H.ruleMass (fun R p => N0 ⟨R, p⟩) R)
    (hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N0 ⟨R, p⟩)).map Complex.ofReal) < 1) :
    ∀ᶠ N in 𝓝 N0,
      spectralRadius ℂ ((H.countMatrix (fun R p => N ⟨R, p⟩)).map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Eventually.of_forall fun N => by
      rwa [Subsingleton.elim (H.countMatrix fun R p => N ⟨R, p⟩)
        (H.countMatrix fun R p => N0 ⟨R, p⟩)]
  have hcont : ContinuousAt (fun z : (Σ R : V, H.Production R) → ℝ =>
      spectralRadius ℂ ((H.countMatrix fun R p => z ⟨R, p⟩).map Complex.ofReal)) N0 :=
    (Matrix.continuous_spectralRadius_real (V := V)).continuousAt.comp
      (continuousAt_pi.2 fun R => continuousAt_pi.2 fun S =>
        ((contDiffAt_countMatrix_countCharge (H := H) (k := 0) (N0 := N0) 0 hmass).1
          R S).continuousAt)
  exact hcont.eventually (gt_mem_nhds hsub)

/-- **The count system solve is `C^k` in the counts**, for every order `k`, at counts of positive
mass at every rule whose count matrix has spectral radius below one. The counts may have zero or
negative entries. -/
theorem contDiffAt_countSystemSolution_of_ruleMass_pos (γ : H.ProdFun) {k : WithTop ℕ∞}
    {N0 : (Σ R : V, H.Production R) → ℝ} (hmass : ∀ R, 0 < H.ruleMass (fun R p => N0 ⟨R, p⟩) R)
    (hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N0 ⟨R, p⟩)).map Complex.ofReal) < 1) :
    ContDiffAt ℝ k (fun N : (Σ R : V, H.Production R) → ℝ =>
      H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) N0 := by
  obtain ⟨hMd, hdd⟩ := contDiffAt_countMatrix_countCharge (k := k) γ hmass
  have heq : (fun N : (Σ R : V, H.Production R) → ℝ =>
      H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) =ᶠ[𝓝 N0] fun N =>
        (1 - H.countMatrix (fun R p => N ⟨R, p⟩))⁻¹ *ᵥ H.countCharge γ (fun R p => N ⟨R, p⟩) := by
    filter_upwards [eventually_spectralRadius_countMatrix_lt_one hmass hsub] with N hN
    exact (Matrix.inv_one_sub_mulVec_eq_neumannSolve
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hN) _).symm
  have hdet : (1 - H.countMatrix (fun R p => N0 ⟨R, p⟩)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_summable_pow_entry
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub))).ne_zero
  refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_pi.2 fun i => ?_) heq
  simp only [Matrix.mulVec, dotProduct]
  refine .sum fun j _ => ContDiffAt.mul ?_ (hdd j)
  refine ContDiffAt.matrix_inv
    (A := fun N : (Σ R : V, H.Production R) → ℝ => 1 - H.countMatrix (fun R p => N ⟨R, p⟩))
    (fun a b => ?_) hdet i j
  simp only [Matrix.sub_apply]
  exact contDiffAt_const.sub (hMd a b)

/-- **The shares of a count vector are `C^k` for every `k`** at counts of positive mass at every
rule whose count matrix has spectral radius below one and whose counted production charge at the
count system solve vanishes at no rule. The counts may have zero or negative entries. -/
theorem contDiffAt_countSystemShares_of_ruleMass_pos (γ m0 : H.ProdFun) {k : WithTop ℕ∞}
    {N0 : (Σ R : V, H.Production R) → ℝ} (hmass : ∀ R, 0 < H.ruleMass (fun R p => N0 ⟨R, p⟩) R)
    (hsub : spectralRadius ℂ ((H.countMatrix (fun R p => N0 ⟨R, p⟩)).map Complex.ofReal) < 1)
    (hden : ∀ R, ∑ q, N0 ⟨R, q⟩ *
      H.prodChargeFun γ (H.countSystemSolution γ (fun R p => N0 ⟨R, p⟩)) R q ≠ 0) :
    ContDiffAt ℝ k (fun N : (Σ R : V, H.Production R) → ℝ =>
      H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩)) N0 := by
  have hx : ∀ S, ContDiffAt ℝ k (fun N : (Σ R : V, H.Production R) → ℝ =>
      H.countSystemSolution γ (fun R p => N ⟨R, p⟩) S) N0 :=
    contDiffAt_pi.1 (contDiffAt_countSystemSolution_of_ruleMass_pos γ hmass hsub)
  have heq : (fun N : (Σ R : V, H.Production R) → ℝ =>
      H.countSystemShares γ m0 (fun R p => N ⟨R, p⟩)) =ᶠ[𝓝 N0] fun N R p =>
        H.rowShareAt γ (H.countSystemSolution γ (fun R p => N ⟨R, p⟩)) R
          (fun p => N ⟨R, p⟩) p := by
    filter_upwards [eventually_ruleMass_pos (fun a => a) hmass] with N hN
    funext R p
    exact H.shareAtCounts_of_pos γ m0 _ _ (hN R) p
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  refine contDiffAt_pi.2 fun R => contDiffAt_pi.2 fun p => ?_
  exact contDiffAt_rowShareAt (N := fun N R p => N ⟨R, p⟩) γ hx
    (fun R p => contDiffAt_apply _ _ _ _) (hden R) p

end CountSystem

end Skeleton

end PricedGrammars
