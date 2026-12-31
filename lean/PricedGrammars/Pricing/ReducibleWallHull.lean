/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Charge.ChargedPruning
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.SupersolutionDefect
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.WallDirections

/-!
# Wall limits at a rule with several maximal critical components: the hull of the vertex rows

Let `Q` be a table on a finite skeleton, strictly positive on the rules reachable from a rule `R`,
and let rows `P_t`, eventually proper and subcritical, approach `Q` there along any filter. When
several critical components (block radius one) are maximal for `R` — reachable from `R` and reached
by no other critical component reachable from `R` — each such component `C` has its own wall
direction `y C`: the right Perron vector of the block on `C`, zero where `C` is not reachable, fixed
by `M_Q` between `R` and `C`. The charge is positive, and every reachable component that is neither
one of these nor below one has block radius below one. The read-off share vectors at `R` then lean
onto the convex hull of the vertex rows `n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`: along an approach on
which the fraction of the expected charge carried by each maximal component converges, the read-off
converges to the wall share of the corresponding mixture of the wall directions, and every limit
point of the read-offs lies in the hull. The module
`PricedGrammars/Pricing/ReducibleWallHullApproach.lean` shows, on a productive skeleton with `Q`
proper, strictly positive and `ρ(M_Q) ≤ 1`, that every point of the hull is reached.

## Main results

* `Skeleton.tendsto_chartInv_of_tendsto_blockFraction` — positive charge, `Q` strictly
  positive on the rules reachable from `R`, a nonempty family `𝒞` of mutually unreachable cyclic
  components of block radius one reachable from `R`, every other reachable component not below
  a member subcritical: if the block fractions converge to `μ`, the read-offs at `R` converge to
  the wall share of `Σ_C μ C·y C/Σ_{S∈C} y C S`.
* `Skeleton.tendsto_chartInv_wallShare` — the case of one maximal component: when every
  reachable component neither `C` nor below it is subcritical, the read-offs at `R` converge to
  the wall share of the wall direction of `C`.
* `Skeleton.wallShare_eq_sum_smul`, `Skeleton.wallShare_mem_convexHull` — that wall share is the
  convex combination of the vertex rows with coefficients `μ C·(y C R/Σ_{S∈C} y C S)` normalised.
* `Skeleton.exists_eq_wallShare_of_mapClusterPt_chartInv`,
  `Skeleton.mapClusterPt_chartInv_mem_convexHull` — every cluster point of the read-offs at `R`
  is such a wall share, hence lies in the hull of the vertex rows.
* `Skeleton.mapClusterPt_chartInv_mem_convexHull_of_maximal` — the same for `Q` strictly
  positive with `ρ(M_Q) ≤ 1` (properness of `Q` is not used), `𝒞` exactly the maximal critical
  components for `R`, and rows converging to `Q` at every rule.
* `Skeleton.exists_invariant_direction_of_mapClusterPt_chartInv` — under the same hypotheses each
  limit point is the wall share of a direction `Σ_C c C·y C`, `c ≥ 0`, nonnegative and fixed by
  `M_Q` at every rule reachable from `R`, positive at `R`.
* `Skeleton.wallDirection_nonneg_and_pos`, `Skeleton.wallDirection_eq_meanMatrix_mulVec`,
  `Skeleton.wallDirection_eq_sum_of_not_mem` — a wall direction for one component is nonnegative on
  the reachable rules and positive where its component is reachable, when the components between `R`
  and it are subcritical, and is fixed by `M_Q` at every reachable rule (the last at block radius
  one). That one exists when only the components between `R` and it are subcritical is
  `Skeleton.exists_wallDirection_of_subcritical_between`, in
  `PricedGrammars.Pricing.WallDirections`.
* `Skeleton.tendsto_expectedCharge_div_of_reachByStep` — the expected charge of a rule
  strictly below a critical cyclic component is negligible against the component's total.
* `Skeleton.componentRadius_lt_one_of_maximal`, `Skeleton.maximalCritical_structure` — off the
  maximal critical components and not below them every reachable component is subcritical, and the
  maximal ones reach one another nowhere (at nonnegative rows with `ρ(M_Q) ≤ 1`).

## Modeling decisions

* The share vectors are the chart's read-offs `Skeleton.chartInv`, which carry the factor `n_R`
  (the profile normalisation divides it out); the vertex rows carry it too.
* The family of maximal components is a `Finset (Finset V)`; the wall directions are a function
  `y : Finset V → V → ℝ` constrained only at the members. "Maximal for `R`" is written out as in
  `Skeleton.componentRadius_lt_one_of_unique_maximal`.
* An approach is any family of rows along any filter; only their convergence on the rules
  reachable from `R` (or, in the forms at maximal components, at every rule) and eventual
  properness and subcriticality are used. The block fraction of `C` is
  `Σ_{S∈C} Γ̄^γ_{P_t}(S)/Σ_{C'∈𝒞} Σ_{S∈C'} Γ̄^γ_{P_t}(S)`. Nothing here forms or edits a row.

## Scope

* Finite skeletons only. Strict positivity of `Q` on the rules reachable from `R` is assumed in the
  wall limits.
* Which point of the hull a particular approach (for instance the size tilt) reaches is not
  claimed; only the limit set of all approaches is located. No rate of convergence is given.
* The directions of the cone are the given wall directions; that every nonnegative vector fixed
  by `M_Q` on the reachable rules is a nonnegative combination of them is not proved here.

## Tags

wall, critical component, read-off, convex hull, Perron vector, limit point
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **A wall direction is fixed by `M_Q` off its component.** At a rule `T` reachable from `R`
and outside `C`, a wall direction `y` for `C` (zero where `C` is not reachable, fixed by `M_Q` at
the other rules that reach `C`) satisfies `y(T) = Σ_S M_Q(T, S)·y(S)`. -/
theorem wallDirection_eq_sum_of_not_mem {Q : G.ProdFun} {R : V} {C : Finset V} {y : V → ℝ}
    (hy0 : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y T = 0)
    (hyfix : ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
      (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
        y T = (G.meanMatrix Q *ᵥ y) T)
    {T : V} (hRT : Relation.ReflTransGen (Condensation.Refs G) R T) (hTC : T ∉ C) :
    y T = ∑ S, G.meanMatrix Q T S * y S := by
  classical
  by_cases hreach : ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S
  · rw [hyfix T hRT hreach hTC, Matrix.mulVec, dotProduct]
  · rw [hy0 T hRT hreach]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hMS : G.meanMatrix Q T S = 0
    · rw [hMS, zero_mul]
    · have href := refs_of_meanMatrix_ne_zero hMS
      rw [hy0 S (hRT.tail href) fun ⟨S', hS', h⟩ => hreach ⟨S', hS', h.head href⟩, mul_zero]

/-- **A wall direction is nonnegative on the rules reachable from `R`, and positive at those that
reach its component.** Let `Q` be strictly positive on the rules reachable from `R`, `C` a cyclic
component, and every component between `R` and `C` subcritical. A wall
direction `y` for `C` (a right Perron vector of the block on `C`, zero where `C` is not
reachable, fixed by `M_Q` at the other rules that reach `C`) is nonnegative at every rule
reachable from `R` and positive at every such rule from which `C` is reachable. -/
theorem wallDirection_nonneg_and_pos {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V}
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsubU : ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1) {y : V → ℝ}
    (hy : G.IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y T = (G.meanMatrix Q *ᵥ y) T) :
    (∀ T ∈ Condensation.downClosure G R, 0 ≤ y T) ∧
      ∀ T ∈ Condensation.downClosure G R,
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → 0 < y T := by
  classical
  set D := Condensation.downClosure G R with hDdef
  have hDref : ∀ T ∈ D, ∀ S, Condensation.Refs G T S → S ∈ D := fun T hT S h =>
    mem_downClosure_iff_reflTransGen.2 ((mem_downClosure_iff_reflTransGen.1 hT).tail h)
  set M := G.meanMatrix Q with hMdef
  have hMD : ∀ i ∈ D, ∀ j, 0 ≤ M i j := fun i hi =>
    meanMatrix_apply_nonneg_of_forall_nonneg fun q => (hQ i hi q).le
  have hrefs_of_M : ∀ T S, M T S ≠ 0 → Condensation.Refs G T S := fun _ _ =>
    refs_of_meanMatrix_ne_zero
  have hMpos : ∀ T ∈ D, ∀ S, Condensation.Refs G T S → 0 < M T S := fun T hT _ =>
    meanMatrix_pos_of_refs_of_forall_pos (hQ T hT)
  -- the rules between `R` and `C`
  set U := D.filter (fun T => T ∉ C ∧ ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S)
    with hUdef
  have hmemU : ∀ T, T ∈ U ↔ T ∈ D ∧ T ∉ C ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S := fun T => by
    rw [hUdef, Finset.mem_filter]
  have hUD : U ⊆ D := Finset.filter_subset _ _
  have hUcomp : ∀ T ∈ U, ∀ S ∈ Condensation.component G T, S ∈ U := by
    intro T hT S hS
    obtain ⟨hTD, hTC, S₁, hS₁, h₁⟩ := (hmemU T).1 hT
    rw [Condensation.mem_component_iff] at hS
    rcases hS with rfl | ⟨hTS, hST⟩
    · exact hT
    refine (hmemU S).2 ⟨mem_downClosure_iff_reflTransGen.2
      ((mem_downClosure_iff_reflTransGen.1 hTD).trans hTS.to_reflTransGen), fun hSC => ?_,
      ⟨S₁, hS₁, hST.to_reflTransGen.trans h₁⟩⟩
    exact hTC (mem_of_reach_of_reflTransGen_mem hC hSC hST hTS.to_reflTransGen hSC)
  have hρU := spectralRadius_blockOn_meanMatrix_lt_one hUD hUcomp (fun T hT => hQ T (hUD hT))
    (fun T hT => hsubU T (hUD hT) ((hmemU T).1 hT).2.1 ((hmemU T).1 hT).2.2)
  set B := M.blockOn (U : Set V) with hBdef
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by
    by_cases hi : i ∈ (U : Set V)
    · by_cases hj : j ∈ (U : Set V)
      · rw [hBdef, Matrix.blockOn_of_mem hi hj]; exact hMD i (hUD hi) j
      · rw [hBdef, Matrix.blockOn_of_notMem_right hj]
    · rw [hBdef, Matrix.blockOn_of_notMem_left hi]
  have hsumB : ∀ i j, Summable fun k => (B ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hρU
  -- off `U` and `C`, the direction vanishes; at the rules referenced from `U` it is nonnegative
  have hyC : ∀ T ∈ C, 0 < y T := hy.1.1
  have hyout : ∀ S ∈ D, S ∉ U → 0 ≤ y S := fun S hSD hSU => by
    by_cases hSC : S ∈ C
    · exact (hyC S hSC).le
    · have hnr : ¬ ∃ S' ∈ C, Relation.ReflTransGen (Condensation.Refs G) S S' := fun h =>
        hSU ((hmemU S).2 ⟨hSD, hSC, h⟩)
      rw [hy.2.1 S (mem_downClosure_iff_reflTransGen.1 hSD) hnr]
  set x : V → ℝ := fun T => if T ∈ U then y T else 0 with hxdef
  set h : V → ℝ := fun T => if T ∈ U then ∑ S ∈ Uᶜ, M T S * y S else 0 with hhdef
  have hh : ∀ T, 0 ≤ h T := fun T => by
    by_cases hT : T ∈ U
    · simp only [hhdef, if_pos hT]
      refine Finset.sum_nonneg fun S hS => ?_
      by_cases hMS : M T S = 0
      · rw [hMS, zero_mul]
      · exact mul_nonneg (hMD T (hUD hT) S) (hyout S (hDref T (hUD hT) S (hrefs_of_M T S hMS))
          (Finset.mem_compl.1 hS))
    · simp only [hhdef, if_neg hT, le_refl]
  have hxeq : x = h + B *ᵥ x := by
    funext T
    rw [Pi.add_apply]
    by_cases hT : T ∈ U
    · obtain ⟨hTD, hTC, -⟩ := (hmemU T).1 hT
      rw [hBdef, Matrix.blockOn_mulVec_apply_of_mem M U x hT]
      simp only [hxdef, hhdef, if_pos hT]
      rw [wallDirection_eq_sum_of_not_mem hy.2.1 hy.2.2 (mem_downClosure_iff_reflTransGen.1 hTD)
        hTC, ← Finset.sum_add_sum_compl U (fun S => M T S * y S), add_comm]
      congr 1
      exact Finset.sum_congr rfl fun S hS => by rw [if_pos hS]
    · have hrow : (B *ᵥ x) T = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun S _ => by
          rw [hBdef, Matrix.blockOn_of_notMem_left (Finset.mem_coe.not.2 hT), zero_mul]
      rw [hrow]
      simp only [hxdef, hhdef, if_neg hT, add_zero]
  have hxN : B.neumannSolve h = x := Matrix.neumannSolve_eq_of_residual_eq_zero hsumB hxeq
  have hyU : ∀ T ∈ U, 0 ≤ y T := fun T hT => by
    have := Matrix.neumannSolve_nonneg hBnn hh T
    rw [hxN] at this
    simpa only [hxdef, if_pos hT] using this
  have hnn : ∀ T ∈ D, 0 ≤ y T := fun T hT => by
    by_cases hTU : T ∈ U
    · exact hyU T hTU
    · exact hyout T hT hTU
  refine ⟨hnn, fun T hT ⟨S₀, hS₀C, hTS₀⟩ => ?_⟩
  induction hTS₀ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hyC S₀ hS₀C
  | @head T T' h' h'' ih =>
    by_cases hTC : T ∈ C
    · exact hyC T hTC
    · have hT'D := hDref T hT T' h'
      rw [wallDirection_eq_sum_of_not_mem hy.2.1 hy.2.2 (mem_downClosure_iff_reflTransGen.1 hT)
        hTC]
      refine lt_of_lt_of_le (mul_pos (hMpos T hT T' h') (ih hT'D ⟨S₀, hS₀C, h''⟩)) ?_
      refine Finset.single_le_sum (f := fun S => M T S * y S) (fun S _ => ?_)
        (Finset.mem_univ T')
      by_cases hMS : M T S = 0
      · rw [hMS, zero_mul]
      · exact mul_nonneg (hMD T hT S) (hnn S (hDref T hT S (hrefs_of_M T S hMS)))

/-- **The charges strictly below a critical block are negligible.** At a positive charge, let `C`
be a cyclic component of block radius one inside a set `D` closed under references, `Q` strictly
positive on the rules of `D`, and let rows `P_t`, eventually proper and subcritical, converge to
`Q` on the rules of `D`. Then at every rule `T` outside `C` reached from a rule of `C`, the
expected charge of `T` divided by the total expected charge on `C` tends to zero. -/
theorem tendsto_expectedCharge_div_of_reachByStep {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {Q : G.ProdFun} {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) {D : Finset V}
    (hD : ∀ T ∈ D, ∀ S, Condensation.Refs G T S → S ∈ D) (hCD : C ⊆ D)
    (hQ : ∀ T ∈ D, ∀ p : G.Production T, 0 < Q T p) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun}
    (hP : ∀ T ∈ D, ∀ p : G.Production T, Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) {S T : V} (hS : S ∈ C)
    (hST : Condensation.ReachByStep G S T) (hTC : T ∉ C) :
    Tendsto (fun t => G.expectedCharge γ (P t) T / ∑ S' ∈ C, G.expectedCharge γ (P t) S') l
      (𝓝 0) := by
  have hblk := tendsto_expectedCharge_div_of_critical_block hγ hC
    (fun T hT => hQ T (hCD hT)) hrad (fun T hT => hP T (hCD hT)) hsafe
  have hMpos : ∀ T ∈ D, ∀ S, Condensation.Refs G T S → 0 < G.meanMatrix Q T S := fun T hT _ =>
    meanMatrix_pos_of_refs_of_forall_pos (hQ T hT)
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < Γ t S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hNpos : ∀ᶠ t in l, 0 < ∑ S' ∈ C, Γ t S' := by
    filter_upwards [hΓpos] with t ht
    exact Finset.sum_pos (fun S _ => ht S) ⟨S, hS⟩
  induction hST with
  | single h => exact hblk.2.2 S hS _ hTC (hMpos S (hCD hS) _ h)
  | @tail T' T hST' h ih =>
    have hT'D : T' ∈ D := Condensation.mem_of_reach_of_reachClosed G
      (fun T hT p S hp => hD T hT S ⟨p, hp⟩) (hCD hS) hST'
    by_cases hT' : T' ∈ C
    · exact hblk.2.2 T' hT' _ hTC (hMpos T' hT'D _ h)
    · have ih' := ih hT'
      have hm := hMpos T' hT'D T h
      have hev : ∀ᶠ t in l, G.meanMatrix Q T' T / 2 < G.meanMatrix (P t) T' T := by
        have hMt : Tendsto (fun t => G.meanMatrix (P t) T' T) l (𝓝 (G.meanMatrix Q T' T)) := by
          simp only [meanMatrix_apply]
          exact tendsto_finsetSum _ fun q _ => (hP T' hT'D q).mul_const _
        exact hMt.eventually (eventually_gt_nhds (half_lt_self hm))
      have hup : ∀ᶠ t in l, Γ t T / ∑ S' ∈ C, Γ t S' ≤
          Γ t T' / (∑ S' ∈ C, Γ t S') / (G.meanMatrix Q T' T / 2) := by
        filter_upwards [hsafe, hΓpos, hev, hNpos] with t h1 h3 h5 h6
        rw [le_div_iff₀ (half_pos hm), div_mul_eq_mul_div, div_le_div_iff_of_pos_right h6]
        have : G.meanMatrix (P t) T' T * Γ t T ≤ Γ t T' := by
          have hfix := congrFun (ChargedChartBijection.expectedCharge_eq_affine h1.2 γ) T'
          rw [Pi.add_apply] at hfix
          have := Finset.single_le_sum (f := fun S => G.meanMatrix (P t) T' S * Γ t S)
            (fun S _ => mul_nonneg (G.meanMatrix_nonneg h1.1.1 T' S) (h3 S).le)
            (Finset.mem_univ T)
          change Γ t T' = _ + ∑ S, G.meanMatrix (P t) T' S * Γ t S at hfix
          linarith [(G.chargePerNode_pos hγ h1.1 T').le]
        nlinarith [h3 T]
      have hlo : ∀ᶠ t in l, 0 ≤ Γ t T / ∑ S' ∈ C, Γ t S' := by
        filter_upwards [hΓpos, hNpos] with t h1 h2
        exact div_nonneg (h1 T).le h2.le
      have hlim : Tendsto (fun t => Γ t T' / (∑ S' ∈ C, Γ t S') / (G.meanMatrix Q T' T / 2)) l
          (𝓝 0) := by
        simpa using ih'.div_const (G.meanMatrix Q T' T / 2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlo hup

/-- **The wall limit at a rule with several maximal critical components, along an approach whose
block fractions converge.** On a skeleton, at a positive charge, let `Q` be strictly positive on the
rules reachable from `R`, and let `𝒞` be a nonempty finite family of cyclic components reachable
from `R`, each of block radius one, none reaching another; let every component reachable from `R`
that is neither in `𝒞` nor below a member of `𝒞` have block radius below one, and let `y C` be a
wall direction for each `C ∈ 𝒞`. Let rows `P_t`, eventually proper and subcritical, converge to `Q`
on the rules reachable from `R`, and let the fraction of the total expected charge on `⋃ 𝒞` carried
by each `C` converge to `μ C`. Then the read-off share vectors at `R` converge to the wall share of
the direction `z := Σ_C μ C·y C/Σ_{S∈C} y C S`: `n_R·Q(p|R)·(Σ_S c_p(S)·z(S))/z(R)`, where `n_R` is
the number of productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem tendsto_chartInv_of_tendsto_blockFraction {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C ∈ 𝒞, C ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius C = 1 ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsub : ∀ T ∈ Condensation.downClosure G R,
      (∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hP : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {μ : Finset V → ℝ}
    (hμ : ∀ C ∈ 𝒞, Tendsto (fun t => (∑ S ∈ C, G.expectedCharge γ (P t) S) /
      ∑ C' ∈ 𝒞, ∑ S ∈ C', G.expectedCharge γ (P t) S) l (𝓝 (μ C)))
    (p : G.Production R) :
    Tendsto (fun t => G.chartInv γ (P t) R p) l
      (𝓝 (G.n R * Q R p *
        (∑ S, (G.mult R p S : ℝ) * ∑ C ∈ 𝒞, μ C * (y C S / ∑ S' ∈ C, y C S')) /
          ∑ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S'))) := by
  classical
  rcases eq_or_neBot l with hl | hl
  · rw [hl]; exact tendsto_bot
  set D := Condensation.downClosure G R with hDdef
  have hRD : R ∈ D := mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl
  have hDref : ∀ T ∈ D, ∀ S, Condensation.Refs G T S → S ∈ D := fun T hT S h =>
    mem_downClosure_iff_reflTransGen.2 ((mem_downClosure_iff_reflTransGen.1 hT).tail h)
  have hCD : ∀ C ∈ 𝒞, C ⊆ D := fun C hC S hS => by
    obtain ⟨hCc, -, S₀, hS₀C, hRS₀⟩ := h𝒞 C hC
    exact mem_downClosure_of_mem_cycComponents hCc hS₀C
      (mem_downClosure_iff_reflTransGen.2 hRS₀) hS
  have hCne : ∀ C ∈ 𝒞, C.Nonempty := fun C hC => by
    obtain ⟨-, -, S₀, hS₀C, -⟩ := h𝒞 C hC
    exact ⟨S₀, hS₀C⟩
  set M := G.meanMatrix Q with hMdef
  have hMtD : ∀ T ∈ D, ∀ S, Tendsto (fun t => G.meanMatrix (P t) T S) l (𝓝 (M T S)) :=
    fun T hT S => by
      simp only [hMdef, meanMatrix_apply]
      exact tendsto_finsetSum _ fun q _ => (hP T hT q).mul_const _
  have hzeroM : ∀ T ∈ D, ∀ S ∉ D, ∀ X : G.ProdFun, G.meanMatrix X T S = 0 :=
    fun T hT S hS X => by
      rw [meanMatrix_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      have : G.mult T q S = 0 := by
        by_contra h
        exact hS (hDref T hT S ⟨q, h⟩)
      simp [this]
  -- the expected charges, the block totals, and the normalised charges
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  set NC : ι → Finset V → ℝ := fun t C => ∑ S ∈ C, Γ t S with hNCdef
  set N : ι → ℝ := fun t => ∑ C ∈ 𝒞, NC t C with hNdef
  set g : ι → V → ℝ := fun t S => Γ t S / N t with hgdef
  have hblk := fun C (hC : C ∈ 𝒞) => tendsto_expectedCharge_div_of_critical_block hγ
    (h𝒞 C hC).1 (fun T hT => hQ T (hCD C hC hT)) (h𝒞 C hC).2.1
    (fun T hT => hP T (hCD C hC hT)) hsafe
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < Γ t S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hNCpos : ∀ᶠ t in l, ∀ C ∈ 𝒞, 0 < NC t C := by
    filter_upwards [hΓpos] with t ht C hC
    exact Finset.sum_pos (fun S _ => ht S) (hCne C hC)
  have hNpos : ∀ᶠ t in l, 0 < N t := by
    filter_upwards [hNCpos] with t ht
    exact Finset.sum_pos (fun C hC => ht C hC) h𝒞ne
  have hNCleN : ∀ᶠ t in l, ∀ C ∈ 𝒞, NC t C ≤ N t := by
    filter_upwards [hNCpos] with t ht C hC
    exact Finset.single_le_sum (f := fun C => NC t C) (fun C hC => (ht C hC).le) hC
  obtain ⟨C₀, hC₀⟩ := h𝒞ne
  have hNtop : Tendsto N l atTop :=
    tendsto_atTop_mono' l (hNCleN.mono fun t ht => ht C₀ hC₀) (hblk C₀ hC₀).1
  have hfix : ∀ᶠ t in l, ∀ T, Γ t T = G.chargePerNode γ (P t) T +
      ∑ S, G.meanMatrix (P t) T S * Γ t S := hsafe.mono fun t ht T => by
    have := congrFun (ChargedChartBijection.expectedCharge_eq_affine ht.2 γ) T
    rw [Pi.add_apply] at this
    exact this
  have hnn : ∀ᶠ t in l, ∀ T S, 0 ≤ G.meanMatrix (P t) T S := hsafe.mono fun t ht =>
    G.meanMatrix_nonneg ht.1.1
  -- the limit coefficients
  have hμnn : ∀ C ∈ 𝒞, 0 ≤ μ C := fun C hC => ge_of_tendsto (hμ C hC) (by
    filter_upwards [hNCpos, hNpos] with t h1 h2
    exact div_nonneg (h1 C hC).le h2.le)
  have hμsum : ∑ C ∈ 𝒞, μ C = 1 := by
    have h1 : Tendsto (fun t => ∑ C ∈ 𝒞, NC t C / N t) l (𝓝 (∑ C ∈ 𝒞, μ C)) :=
      tendsto_finsetSum _ fun C hC => hμ C hC
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hNpos] with t ht
    rw [← Finset.sum_div, div_self ht.ne']
  -- the normalised wall directions and their mixture
  have hσ : ∀ C ∈ 𝒞, 0 < ∑ S ∈ C, y C S := fun C hC =>
    Finset.sum_pos (fun S hS => (hy C hC).1.1 S hS) (hCne C hC)
  set yh : Finset V → V → ℝ := fun C S => y C S / ∑ S' ∈ C, y C S' with hyhdef
  set z : V → ℝ := fun S => ∑ C ∈ 𝒞, μ C * yh C S with hzdef
  have hyh0 : ∀ C ∈ 𝒞, ∀ S ∈ D,
      ¬ (∃ S' ∈ C, Relation.ReflTransGen (Condensation.Refs G) S S') → yh C S = 0 :=
    fun C hC S hSD h => by
      simp only [hyhdef, (hy C hC).2.1 S (mem_downClosure_iff_reflTransGen.1 hSD) h, zero_div]
  have hyhfix : ∀ C ∈ 𝒞, ∀ T ∈ D, T ∉ C → yh C T = ∑ S, M T S * yh C S :=
    fun C hC T hT hTC => by
      simp only [hyhdef]
      rw [wallDirection_eq_sum_of_not_mem (hy C hC).2.1 (hy C hC).2.2
        (mem_downClosure_iff_reflTransGen.1 hT) hTC, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by ring
  -- a rule of a member `C` reaches no other member
  have hzC : ∀ C ∈ 𝒞, ∀ S ∈ C, z S = μ C * yh C S := fun C hC S hS => by
    simp only [hzdef]
    refine Finset.sum_eq_single_of_mem C hC fun C' hC' hne => ?_
    rw [hyh0 C' hC' S (hCD C hC hS) fun ⟨S', hS', h⟩ =>
      hdisj C hC C' hC' (Ne.symm hne) ⟨S, hS, S', hS', h⟩, mul_zero]
  -- a rule strictly below a member reaches no member
  have hzBl : ∀ C ∈ 𝒞, ∀ S₀ ∈ C, ∀ T, Condensation.ReachByStep G S₀ T → T ∉ C → z T = 0 := by
    intro C hC S₀ hS₀ T hreach hTC
    have hTD : T ∈ D := mem_downClosure_iff_reflTransGen.2
      ((mem_downClosure_iff_reflTransGen.1 (hCD C hC hS₀)).trans hreach.to_reflTransGen)
    simp only [hzdef]
    refine Finset.sum_eq_zero fun C' hC' => ?_
    rw [hyh0 C' hC' T hTD fun ⟨S', hS', h⟩ => ?_, mul_zero]
    by_cases hCC : C = C'
    · subst hCC
      exact hTC (mem_of_reach_of_reflTransGen_mem (h𝒞 C hC).1 hS₀ hreach h hS')
    · exact hdisj C hC C' hC' hCC ⟨S₀, hS₀, S', hS', hreach.to_reflTransGen.trans h⟩
  -- the limits on the members
  have hgC : ∀ C ∈ 𝒞, ∀ S ∈ C, Tendsto (fun t => g t S) l (𝓝 (z S)) := by
    intro C hC S hS
    rw [hzC C hC S hS]
    have h := (hμ C hC).mul ((hblk C hC).2.1 (y C) (hy C hC).1 S hS)
    refine h.congr' ?_
    filter_upwards [hNCpos, hNpos] with t h1 h2
    have h1' := (h1 C hC).ne'
    have h2' := h2.ne'
    simp only [hgdef, hNdef, hNCdef, hΓdef] at h1' h2' ⊢
    field_simp
  -- the rules strictly below a member carry negligible charges
  have hbelowC : ∀ C ∈ 𝒞, ∀ T, ∀ S ∈ C, Condensation.ReachByStep G S T → T ∉ C →
      Tendsto (fun t => Γ t T / NC t C) l (𝓝 0) := fun C hC T S hS hST hTC =>
    tendsto_expectedCharge_div_of_reachByStep hγ (h𝒞 C hC).1 (h𝒞 C hC).2.1 hDref (hCD C hC) hQ
      hP hsafe hS hST hTC
  have hgBl : ∀ C ∈ 𝒞, ∀ S ∈ C, ∀ T, Condensation.ReachByStep G S T → T ∉ C →
      Tendsto (fun t => g t T) l (𝓝 (z T)) := by
    intro C hC S hS T hST hTC
    rw [hzBl C hC S hS T hST hTC]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hbelowC C hC T S hS hST hTC) ?_ ?_
    · filter_upwards [hΓpos, hNpos] with t h1 h2
      exact div_nonneg (h1 T).le h2.le
    · filter_upwards [hΓpos, hNCpos, hNCleN] with t h1 h2 h3
      exact div_le_div_of_nonneg_left (h1 T).le (h2 C hC) (h3 C hC)
  -- the rules neither in a member nor below one
  set E := D.filter (fun T => ∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T)
    with hEdef
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hmemE : ∀ T, T ∈ E ↔ T ∈ D ∧ ∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T :=
    fun T => by rw [hEdef, Finset.mem_filter]
  have hgD' : ∀ S ∈ D, S ∉ E → Tendsto (fun t => g t S) l (𝓝 (z S)) := by
    intro S hSD hSE
    have : ∃ C ∈ 𝒞, S ∈ C ∨ ∃ S' ∈ C, Condensation.ReachByStep G S' S := by
      by_contra h
      push Not at h
      exact hSE ((hmemE S).2 ⟨hSD, fun C hC => ⟨(h C hC).1, fun ⟨S', hS', h'⟩ =>
        (h C hC).2 S' hS' h'⟩⟩)
    obtain ⟨C, hC, hSC | ⟨S', hS', hreach⟩⟩ := this
    · exact hgC C hC S hSC
    · by_cases hSC : S ∈ C
      · exact hgC C hC S hSC
      · exact hgBl C hC S' hS' S hreach hSC
  have hEcomp : ∀ T ∈ E, ∀ S ∈ Condensation.component G T, S ∈ E := by
    intro T hT S hS
    obtain ⟨hTD, hTC⟩ := (hmemE T).1 hT
    rw [Condensation.mem_component_iff] at hS
    rcases hS with rfl | ⟨hTS, hST⟩
    · exact hT
    refine (hmemE S).2 ⟨mem_downClosure_iff_reflTransGen.2
      ((mem_downClosure_iff_reflTransGen.1 hTD).trans hTS.to_reflTransGen), fun C hC =>
        ⟨fun hSC => (hTC C hC).2 ⟨S, hSC, hST⟩, fun ⟨S', hS', h⟩ =>
          (hTC C hC).2 ⟨S', hS', h.trans hST⟩⟩⟩
  have hρE := spectralRadius_blockOn_meanMatrix_lt_one hED hEcomp
    (fun T hT => hQ T (hED hT)) (fun T hT => hsub T (hED hT) ((hmemE T).1 hT).2)
  -- the limit direction is fixed by `M_Q` on `E`
  have hzE : ∀ T ∈ E, z T = ∑ S, M T S * z S := by
    intro T hT
    obtain ⟨hTD, hTC⟩ := (hmemE T).1 hT
    simp only [hzdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [hyhfix C hC T hTD (hTC C hC).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  -- the residual of the perturbed system on `E` vanishes
  set r : ι → V → ℝ := fun t T => (g t T - z T) -
    ∑ S ∈ E, G.meanMatrix (P t) T S * (g t S - z S) with hrdef
  have hr : ∀ T ∈ E, Tendsto (fun t => r t T) l (𝓝 0) := by
    intro T hT
    have hTD := hED hT
    have heq : ∀ᶠ t in l, r t T = G.chargePerNode γ (P t) T / N t +
        ∑ S ∈ Eᶜ, G.meanMatrix (P t) T S * g t S - z T +
        ∑ S ∈ E, G.meanMatrix (P t) T S * z S := by
      filter_upwards [hfix, hNpos] with t h1 h2
      have hg : g t T = G.chargePerNode γ (P t) T / N t +
          ∑ S, G.meanMatrix (P t) T S * g t S := by
        simp only [hgdef]
        rw [h1 T, add_div, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [hrdef]
      simp only
      rw [hg, ← Finset.sum_add_sum_compl E (fun S => G.meanMatrix (P t) T S * g t S)]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hd : Tendsto (fun t => G.chargePerNode γ (P t) T / N t) l (𝓝 0) := by
      have hdT : Tendsto (fun t => G.chargePerNode γ (P t) T) l (𝓝 (G.chargePerNode γ Q T)) := by
        simp only [chargePerNode_apply]
        exact tendsto_finsetSum _ fun q _ => (hP T hTD q).mul_const _
      exact hdT.div_atTop hNtop
    have hout : Tendsto (fun t => ∑ S ∈ Eᶜ, G.meanMatrix (P t) T S * g t S) l
        (𝓝 (∑ S ∈ Eᶜ, M T S * z S)) := by
      refine tendsto_finsetSum _ fun S hS => ?_
      by_cases hSD : S ∈ D
      · exact (hMtD T hTD S).mul (hgD' S hSD (Finset.mem_compl.1 hS))
      · simp only [hzeroM T hTD S hSD, zero_mul]
        rw [show M T S = 0 from hzeroM T hTD S hSD Q, zero_mul]
        exact tendsto_const_nhds
    have hin : Tendsto (fun t => ∑ S ∈ E, G.meanMatrix (P t) T S * z S) l
        (𝓝 (∑ S ∈ E, M T S * z S)) :=
      tendsto_finsetSum _ fun S _ => (hMtD T hTD S).mul_const _
    have hlim := ((hd.add hout).sub (tendsto_const_nhds (x := z T))).add hin
    have h0 : 0 + ∑ S ∈ Eᶜ, M T S * z S - z T + ∑ S ∈ E, M T S * z S = 0 := by
      rw [hzE T hT, ← Finset.sum_add_sum_compl E (fun S => M T S * z S)]
      ring
    rw [h0] at hlim
    exact hlim.congr' (heq.mono fun t h => h.symm)
  have hgE : ∀ T ∈ E, Tendsto (fun t => g t T) l (𝓝 (z T)) := by
    intro T hT
    have h0 : Tendsto (fun t => g t T - z T) l (𝓝 0) :=
      Matrix.tendsto_zero_of_tendsto_sub_sum_mul (A := fun t => G.meanMatrix (P t))
        (hnn.mono fun t h i _ j _ => h i j) (fun i hi j _ => hMtD i (hED hi) j) hρE
        (e := fun t S => g t S - z S) hr hT
    simpa using h0.add_const (z T)
  have hgD : ∀ S ∈ D, Tendsto (fun t => g t S) l (𝓝 (z S)) := fun S hS => by
    by_cases hSE : S ∈ E
    · exact hgE S hSE
    · exact hgD' S hS hSE
  -- the limit direction is positive at `R`
  have hdir : ∀ C ∈ 𝒞, (∀ T ∈ D, 0 ≤ y C T) ∧ 0 < y C R := fun C hC => by
    obtain ⟨hCc, -, S₀, hS₀C, hRS₀⟩ := h𝒞 C hC
    have hsubU : ∀ T ∈ D, T ∉ C → (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) →
        (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 := by
      rintro T hT hTC ⟨S, hS, hTS⟩
      refine hsub T hT fun C' hC' => ?_
      by_cases hCC : C' = C
      · subst hCC
        exact ⟨hTC, fun ⟨S', hS', hST⟩ => hTC (mem_of_reach_of_reflTransGen_mem hCc hS' hST hTS hS)⟩
      · exact ⟨fun hTC' => hdisj C' hC' C hC hCC ⟨T, hTC', S, hS, hTS⟩, fun ⟨S', hS', hST⟩ =>
          hdisj C' hC' C hC hCC ⟨S', hS', S, hS, hST.to_reflTransGen.trans hTS⟩⟩
    have h := wallDirection_nonneg_and_pos hCc hQ hsubU (hy C hC)
    exact ⟨h.1, h.2 R hRD ⟨S₀, hS₀C, hRS₀⟩⟩
  have hzR : 0 < z R := by
    obtain ⟨C₁, hC₁, hμ₁⟩ : ∃ C ∈ 𝒞, 0 < μ C := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hμsum] at this
      exact absurd this (by norm_num)
    refine Finset.sum_pos' (fun C hC => mul_nonneg (hμnn C hC) ?_)
      ⟨C₁, hC₁, mul_pos hμ₁ (div_pos (hdir C₁ hC₁).2 (hσ C₁ hC₁))⟩
    exact div_nonneg ((hdir C hC).1 R hRD) (hσ C hC).le
  -- the share limit at `R`
  have hterm : ∀ S, Tendsto (fun t => (G.mult R p S : ℝ) * g t S) l
      (𝓝 ((G.mult R p S : ℝ) * z S)) := by
    intro S
    by_cases hc : G.mult R p S = 0
    · simp only [hc, Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
    · exact (hgD S (hDref R hRD S ⟨p, hc⟩)).const_mul _
  have hnum : Tendsto (fun t => γ R p / N t + ∑ S, (G.mult R p S : ℝ) * g t S) l
      (𝓝 (0 + ∑ S, (G.mult R p S : ℝ) * z S)) :=
    (tendsto_const_nhds.div_atTop hNtop).add (tendsto_finsetSum _ fun S _ => hterm S)
  have hlim := (((hP R hRD p).const_mul (G.n R : ℝ)).mul hnum).div (hgD R hRD) hzR.ne'
  have heq : ∀ᶠ t in l, (G.n R : ℝ) * P t R p *
      (γ R p / N t + ∑ S, (G.mult R p S : ℝ) * g t S) / g t R = G.chartInv γ (P t) R p := by
    filter_upwards [hΓpos, hNpos] with t h1 h2
    rw [chartInv_apply, prodChargeAtExpected_apply]
    have hs : ∑ S, (G.mult R p S : ℝ) * g t S = (∑ S, (G.mult R p S : ℝ) * Γ t S) / N t := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by simp only [hgdef]; ring
    rw [hs]
    have hΓR := (h1 R).ne'
    have hN := h2.ne'
    simp only [hgdef, hΓdef] at hΓR ⊢
    field_simp
  rw [zero_add] at hlim
  exact hlim.congr' heq

/-- **The wall limit at a rule with one maximal critical component**, along any approach by proper
subcritical rows. On a skeleton, at a positive charge, let `Q` be strictly positive on the rules
reachable from `R`, let `C` be a cyclic component reachable from `R` with `ρ(M_Q|_C) = 1`, and let
every other component reachable from `R` and not below `C` have block radius below one. Let `y` be a
wall direction: a right Perron vector of the block on `C`, zero at the reachable rules that do not
reach `C`, and fixed by `M_Q` at the other reachable rules that reach `C`. Then for rows `P_t`,
eventually proper and subcritical, converging to `Q` on the rules reachable from `R`, the read-off
share vectors at `R` converge to the wall share `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`, where `n_R` is
the number of productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem tendsto_chartInv_wallShare {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V}
    (hRC : ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hrad : (G.meanMatrix Q).componentRadius C = 1)
    (hsub : ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hP : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) {y : V → ℝ}
    (hy : G.IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y T = (G.meanMatrix Q *ᵥ y) T)
    (p : G.Production R) :
    Tendsto (fun t => G.chartInv γ (P t) R p) l
      (𝓝 (G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * y S) / y R)) := by
  classical
  have hmain := tendsto_chartInv_of_tendsto_blockFraction (G := G) hγ (R := R) (𝒞 := {C})
    (Finset.singleton_nonempty C)
    (fun C' h => by rw [Finset.mem_singleton] at h; subst h; exact ⟨hC, hrad, hRC⟩)
    (fun C' h C'' h' hne => by
      rw [Finset.mem_singleton] at h h'; exact absurd (h.trans h'.symm) hne)
    hQ (fun T hT h => by
      obtain ⟨h1, h2⟩ := h C (Finset.mem_singleton_self C)
      exact hsub T hT h1 h2) hP hsafe
    (y := fun _ => y) (fun C' h => by rw [Finset.mem_singleton] at h; subst h; exact hy)
    (μ := fun _ => 1) (fun C' h => by
      rw [Finset.mem_singleton] at h
      have hne : C'.Nonempty := by
        obtain ⟨S, hS, -⟩ := hRC; exact h ▸ ⟨S, hS⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsafe] with t ht
      rw [h, Finset.sum_singleton, div_self]
      refine (Finset.sum_pos (fun S _ => ?_) (h ▸ hne)).ne'
      have h1 := congrFun (ChargedChartBijection.expectedCharge_eq_affine ht.2 γ) S
      have hd := G.chargePerNode_pos hγ ht.1 S
      have hM : 0 ≤ (G.meanMatrix (P t) *ᵥ G.expectedCharge γ (P t)) S :=
        Matrix.mulVec_nonneg (G.meanMatrix_nonneg ht.1.1)
          (ChargedChartBijection.expectedCharge_nonneg hγ ht.1.1) S
      rw [h1, Pi.add_apply]; linarith) p
  have hne : C.Nonempty := by
    obtain ⟨S, hS, -⟩ := hRC; exact ⟨S, hS⟩
  have hsum : ∑ S ∈ C, y S ≠ 0 := (Finset.sum_pos (fun S hS => hy.1.1 S hS) hne).ne'
  simp only [Finset.sum_singleton, one_mul] at hmain
  have h2 : (∑ S, (G.mult R p S : ℝ) * (y S / ∑ S' ∈ C, y S')) =
      (∑ S, (G.mult R p S : ℝ) * y S) / ∑ S' ∈ C, y S' := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ => by rw [mul_div_assoc]
  rw [h2] at hmain
  rw [show G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * y S) / y R =
    G.n R * Q R p * ((∑ S, (G.mult R p S : ℝ) * y S) / ∑ S' ∈ C, y S') / (y R / ∑ S' ∈ C, y S') by
      rw [← mul_div_assoc, div_div_div_cancel_right₀ hsum]]
  exact hmain

omit [DecidableEq V] in
/-- **The wall share of a mixture of wall directions is the mixture of the vertex rows.** For
coefficients `μ` on `𝒞`, with each `y C` nonzero at `R` and of nonzero total on `C`, the wall share
`n_R·Q(p|R)·(Σ_S c_p(S)·z(S))/z(R)` of `z = Σ_C μ C·y C/Σ_{S∈C} y C S` is
`Σ_C (μ C·(y C R/Σ_{S∈C} y C S)/z(R))·n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, where `n_R` is the
number of productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem wallShare_eq_sum_smul {Q : G.ProdFun} {R : V} {𝒞 : Finset (Finset V)}
    {y : Finset V → V → ℝ} {μ : Finset V → ℝ} (hyR : ∀ C ∈ 𝒞, y C R ≠ 0)
    (hσ : ∀ C ∈ 𝒞, ∑ S ∈ C, y C S ≠ 0) :
    (fun p : G.Production R => G.n R * Q R p *
        (∑ S, (G.mult R p S : ℝ) * ∑ C ∈ 𝒞, μ C * (y C S / ∑ S' ∈ C, y C S')) /
          ∑ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S')) =
      ∑ C ∈ 𝒞, (μ C * (y C R / ∑ S' ∈ C, y C S') /
          ∑ C' ∈ 𝒞, μ C' * (y C' R / ∑ S' ∈ C', y C' S')) •
        fun p : G.Production R => G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * y C S) / y C R := by
  set zR := ∑ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S') with hzRdef
  funext p
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S') / zR *
      (G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) =
      G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * (μ C * (y C S / ∑ S' ∈ C, y C S'))) / zR :=
    fun C hC => by
      have h1 := hyR C hC
      have h2 := hσ C hC
      have hs : ∑ S, (G.mult R p S : ℝ) * (μ C * (y C S / ∑ S' ∈ C, y C S')) =
          μ C / (∑ S' ∈ C, y C S') * ∑ S, (G.mult R p S : ℝ) * y C S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [hs]
      field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]

/-- **The read-off limit of a block-fraction approach is a convex combination of the vertex rows.**
With `Q` strictly positive on the rules reachable from `R`, `𝒞` a family of cyclic components
reachable from `R`, none reaching another, every reachable component neither in `𝒞` nor below a
member subcritical, a wall direction `y C` for each `C ∈ 𝒞`, and coefficients `μ ≥ 0` on `𝒞` summing
to one, the wall share of the direction `Σ_C μ C·y C/Σ_{S∈C} y C S` is the convex combination, with
coefficients `μ C·y C R/(Σ_{S∈C} y C S)` normalised, of the rows
`n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, where `n_R` is the number of productions of `R` and `c_p(S)`
the number of references of `p` to `S`. That at a positive charge, with block radius one at every
member, this wall share is the limit of the read-offs along an approach with block fractions `μ` is
proved separately (`Skeleton.tendsto_chartInv_of_tendsto_blockFraction`). -/
theorem wallShare_mem_convexHull {Q : G.ProdFun} {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C ∈ 𝒞, C ∈ Condensation.cycComponents G ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsub : ∀ T ∈ Condensation.downClosure G R,
      (∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {μ : Finset V → ℝ} (hμnn : ∀ C ∈ 𝒞, 0 ≤ μ C) (hμsum : ∑ C ∈ 𝒞, μ C = 1) :
    (fun p : G.Production R => G.n R * Q R p *
        (∑ S, (G.mult R p S : ℝ) * ∑ C ∈ 𝒞, μ C * (y C S / ∑ S' ∈ C, y C S')) /
          ∑ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S')) ∈
      convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
        (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V))) := by
  classical
  have hRD : R ∈ Condensation.downClosure G R :=
    mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl
  -- every wall direction is positive at `R`
  have hyR : ∀ C ∈ 𝒞, 0 < y C R := fun C hC => by
    obtain ⟨hCc, S₀, hS₀C, hRS₀⟩ := h𝒞 C hC
    refine (wallDirection_nonneg_and_pos hCc hQ (fun T hTD hTC ⟨S₁, hS₁C, hTS₁⟩ =>
      hsub T hTD fun C' hC' => ⟨fun hTC' => ?_, fun ⟨S', hS', hST⟩ => ?_⟩) (hy C hC)).2 R hRD
      ⟨S₀, hS₀C, hRS₀⟩
    · by_cases hCC : C' = C
      · exact hTC (hCC ▸ hTC')
      · exact hdisj C' hC' C hC hCC ⟨T, hTC', S₁, hS₁C, hTS₁⟩
    · by_cases hCC : C' = C
      · subst hCC
        exact hTC (mem_of_reach_of_reflTransGen_mem hCc hS' hST hTS₁ hS₁C)
      · exact hdisj C' hC' C hC hCC ⟨S', hS', S₁, hS₁C, hST.to_reflTransGen.trans hTS₁⟩
  have hσ : ∀ C ∈ 𝒞, 0 < ∑ S ∈ C, y C S := fun C hC => by
    obtain ⟨-, S₀, hS₀C, -⟩ := h𝒞 C hC
    exact Finset.sum_pos (fun S hS => (hy C hC).1.1 S hS) ⟨S₀, hS₀C⟩
  set zR := ∑ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S') with hzRdef
  have hzR : 0 < zR := by
    obtain ⟨C₁, hC₁, hμ₁⟩ : ∃ C ∈ 𝒞, 0 < μ C := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hμsum] at this
      exact absurd this (by norm_num)
    refine lt_of_lt_of_le (mul_pos hμ₁ (div_pos (hyR C₁ hC₁) (hσ C₁ hC₁))) ?_
    exact Finset.single_le_sum (f := fun C => μ C * (y C R / ∑ S' ∈ C, y C S'))
      (fun C hC => mul_nonneg (hμnn C hC) (div_pos (hyR C hC) (hσ C hC)).le) hC₁
  set lam : Finset V → ℝ := fun C => μ C * (y C R / ∑ S' ∈ C, y C S') / zR with hlamdef
  have hlam0 : ∀ C ∈ 𝒞, 0 ≤ lam C := fun C hC =>
    div_nonneg (mul_nonneg (hμnn C hC) (div_pos (hyR C hC) (hσ C hC)).le) hzR.le
  have hlam1 : ∑ C ∈ 𝒞, lam C = 1 := by
    simp only [hlamdef]
    rw [← Finset.sum_div, div_self hzR.ne']
  have hsum := (convex_convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
      (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V)))).sum_mem hlam0 hlam1
    (fun C hC => subset_convexHull ℝ _ ⟨C, hC, rfl⟩)
  convert hsum using 1
  exact wallShare_eq_sum_smul (fun C hC => (hyR C hC).ne') (fun C hC => (hσ C hC).ne')

/-- **Every limit point of the read-offs at a rule with several maximal critical components is the
wall share of a mixture of the wall directions.** Every cluster point of the read-off share vectors
at `R` along the approach is the wall share of the direction `Σ_C μ C·y C/Σ_{S∈C} y C S` for some
coefficients `μ ≥ 0` on `𝒞` summing to one (the limits of the block fractions along a finer
approach). Here the charge is positive, `𝒞` is a nonempty family of cyclic components of block
radius one reachable from `R`, none reaching another, `Q` is strictly positive on the rules
reachable from `R`, every reachable component neither in `𝒞` nor below a member is subcritical,
`y C` is a wall direction for each `C ∈ 𝒞` (a right Perron vector on `C` extended by `M_Q` to the
rules reachable from `R`), and the approach is by rows that are eventually proper and subcritical
and converge to `Q` on the rules reachable from `R`. -/
theorem exists_eq_wallShare_of_mapClusterPt_chartInv {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C ∈ 𝒞, C ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius C = 1 ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsub : ∀ T ∈ Condensation.downClosure G R,
      (∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hP : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {a : G.Production R → ℝ}
    (ha : MapClusterPt a l (fun t (p : G.Production R) => G.chartInv γ (P t) R p)) :
    ∃ μ : Finset V → ℝ, (∀ C ∈ 𝒞, 0 ≤ μ C) ∧ ∑ C ∈ 𝒞, μ C = 1 ∧
      a = fun p : G.Production R => G.n R * Q R p *
        (∑ S, (G.mult R p S : ℝ) * ∑ C ∈ 𝒞, μ C * (y C S / ∑ S' ∈ C, y C S')) /
          ∑ C ∈ 𝒞, μ C * (y C R / ∑ S' ∈ C, y C S') := by
  classical
  obtain ⟨U, hUl, hUa⟩ := mapClusterPt_iff_ultrafilter.1 ha
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  set φ : Finset V → ι → ℝ := fun C t =>
    (∑ S ∈ C, Γ t S) / ∑ C' ∈ 𝒞, ∑ S ∈ C', Γ t S with hφdef
  have hCne : ∀ C ∈ 𝒞, C.Nonempty := fun C hC => by
    obtain ⟨-, -, S₀, hS₀C, -⟩ := h𝒞 C hC
    exact ⟨S₀, hS₀C⟩
  have hΓpos : ∀ᶠ t in l, ∀ S, 0 < Γ t S := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
  have hNCpos : ∀ᶠ t in l, ∀ C ∈ 𝒞, 0 < ∑ S ∈ C, Γ t S := by
    filter_upwards [hΓpos] with t ht C hC
    exact Finset.sum_pos (fun S _ => ht S) (hCne C hC)
  have hNpos : ∀ᶠ t in l, 0 < ∑ C' ∈ 𝒞, ∑ S ∈ C', Γ t S := by
    filter_upwards [hNCpos] with t ht
    exact Finset.sum_pos (fun C hC => ht C hC) h𝒞ne
  have hφIcc : ∀ C ∈ 𝒞, ∀ᶠ t in l, φ C t ∈ Set.Icc (0 : ℝ) 1 := fun C hC => by
    filter_upwards [hNCpos, hNpos] with t h1 h2
    refine ⟨div_nonneg (h1 C hC).le h2.le, (div_le_one h2).2 ?_⟩
    exact Finset.single_le_sum (f := fun C => ∑ S ∈ C, Γ t S) (fun C hC => (h1 C hC).le) hC
  have hlim : ∀ C ∈ 𝒞, ∃ m, Tendsto (φ C) (U : Filter ι) (𝓝 m) := fun C hC => by
    obtain ⟨m, -, hm⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (φ C)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact hUl (hφIcc C hC))
    exact ⟨m, hm⟩
  choose! μ hμ using hlim
  have hμnn : ∀ C ∈ 𝒞, 0 ≤ μ C := fun C hC =>
    ge_of_tendsto (hμ C hC) (Filter.Eventually.mono (f := (U : Filter ι))
      (hUl (hφIcc C hC)) fun _ h => h.1)
  have hμsum : ∑ C ∈ 𝒞, μ C = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun C hC => hμ C hC)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hUl hNpos] with t ht
    simp only [hφdef]
    rw [← Finset.sum_div, div_self ht.ne']
  have hA := fun p => tendsto_chartInv_of_tendsto_blockFraction hγ h𝒞ne h𝒞 hdisj hQ hsub
    (fun T hT q => (hP T hT q).mono_left hUl) (hUl hsafe) hy hμ p
  refine ⟨μ, hμnn, hμsum, ?_⟩
  funext p
  exact tendsto_nhds_unique ((continuous_apply p).continuousAt.tendsto.comp hUa) (hA p)

/-- **Every limit point of the read-offs at a rule with several maximal critical components lies in
the hull of the vertex rows.** Every cluster point of the read-off share vectors at `R` along the
approach lies in the convex hull of the rows `n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, `C ∈ 𝒞`. Here
the charge is positive, `𝒞` is a nonempty family of cyclic components of block radius one reachable
from `R`, none reaching another, `Q` is strictly positive on the rules reachable from `R`, every
reachable component neither in `𝒞` nor below a member is subcritical, `y C` is a wall direction for
each `C ∈ 𝒞` (a right Perron vector on `C` extended by `M_Q` to the rules reachable from `R`), and
the approach is by rows that are eventually proper and subcritical and converge to `Q` on the rules
reachable from `R`; `n_R` is the number of productions of `R` and `c_p(S)` the number of references
of `p` to `S`. -/
theorem mapClusterPt_chartInv_mem_convexHull {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C ∈ 𝒞, C ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius C = 1 ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S)
    (hdisj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')
    (hQ : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, 0 < Q T p)
    (hsub : ∀ T ∈ Condensation.downClosure G R,
      (∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1)
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hP : ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T,
      Tendsto (fun t => P t T p) l (𝓝 (Q T p)))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {a : G.Production R → ℝ}
    (ha : MapClusterPt a l (fun t (p : G.Production R) => G.chartInv γ (P t) R p)) :
    a ∈ convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
      (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V))) := by
  obtain ⟨μ, hμnn, hμsum, rfl⟩ := exists_eq_wallShare_of_mapClusterPt_chartInv hγ h𝒞ne h𝒞
    hdisj hQ hsub hP hsafe hy ha
  exact wallShare_mem_convexHull (fun C hC => ⟨(h𝒞 C hC).1, (h𝒞 C hC).2.2⟩) hdisj hQ hsub hy
    hμnn hμsum

/-- **A wall direction is fixed by `M_Q` at every rule reachable from `R`.** At a cyclic component
`C` of block radius one, a wall direction `y` for `C` satisfies `y = M_Q y` at every rule reachable
from `R`: on `C` it is the Perron vector of the block, and every rule referenced from `C` outside
`C` does not reach `C`, where `y` vanishes. -/
theorem wallDirection_eq_meanMatrix_mulVec {Q : G.ProdFun} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hrad : (G.meanMatrix Q).componentRadius C = 1)
    {R : V} {y : V → ℝ}
    (hy : G.IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y T = (G.meanMatrix Q *ᵥ y) T)
    {T : V} (hRT : Relation.ReflTransGen (Condensation.Refs G) R T) :
    y T = (G.meanMatrix Q *ᵥ y) T := by
  classical
  by_cases hTC : T ∈ C
  · rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl C]
    have hout : ∑ S ∈ Cᶜ, G.meanMatrix Q T S * y S = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      by_cases hMS : G.meanMatrix Q T S = 0
      · rw [hMS, zero_mul]
      · have href := refs_of_meanMatrix_ne_zero hMS
        rw [hy.2.1 S (hRT.tail href) fun ⟨S', hS', h⟩ => (Finset.mem_compl.1 hS)
          (mem_of_reach_of_reflTransGen_mem hC hTC (Relation.TransGen.single href) h hS'),
          mul_zero]
    rw [hout, add_zero, hy.1.2 T hTC, hrad, one_mul]
  · rw [wallDirection_eq_sum_of_not_mem hy.2.1 hy.2.2 hRT hTC, Matrix.mulVec, dotProduct]

/-- **Off the maximal critical components and below none of them, every component is
subcritical.** At nonnegative rows, let every component reachable from `R` have block radius at
most one, and let `𝒞` contain every critical cyclic component that is maximal for `R` (reachable
from `R`, reached by no other critical component reachable from `R`). Then every component
reachable from `R` that is neither in `𝒞` nor below a member of `𝒞` has block radius below one. -/
theorem componentRadius_lt_one_of_maximal {Q : G.ProdFun}
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C', ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') → C' ∈ 𝒞)
    (hle : ∀ T ∈ Condensation.downClosure G R,
      (G.meanMatrix Q).componentRadius (Condensation.component G T) ≤ 1) :
    ∀ T ∈ Condensation.downClosure G R,
      (∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 := by
  intro T hTD hT
  by_cases hac : Condensation.IsAcyclicComponent G T
  · rw [componentRadius_component_eq_zero_of_isAcyclicComponent hQ hac]
    exact one_pos
  refine lt_of_le_of_ne (hle T hTD) fun h1 => ?_
  have hK : Condensation.component G T ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents _ _).2 ⟨T, hac, rfl⟩
  have hTK : T ∈ Condensation.component G T :=
    (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl)
  obtain ⟨K', hmax, a, ha, b, hb, hab⟩ := exists_maximal_critical_reaching hK h1
    ⟨T, hTK, mem_downClosure_iff_reflTransGen.1 hTD⟩
  have hK'𝒞 := h𝒞 K' hmax
  have hbT : Relation.ReflTransGen (Condensation.Refs G) b T := by
    rcases (Condensation.mem_component_iff _ _ _).1 hb with rfl | ⟨-, h⟩
    · exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 (hab.trans hbT) with h | h
  · exact (hT K' hK'𝒞).1 (h ▸ ha)
  · exact (hT K' hK'𝒞).2 ⟨a, ha, h⟩

/-- **The maximal critical components of a law of spectral radius at most one.** At nonnegative
rows with `ρ(M_Q) ≤ 1`, let `𝒞` be exactly the critical cyclic components maximal for `R`
(reachable from `R`, reached by no other critical component reachable from `R`). Then each member
is a cyclic component of block radius one reachable from `R`, no member reaches another, and every
component reachable from `R` that is neither in `𝒞` nor below a member is subcritical. -/
theorem maximalCritical_structure {Q : G.ProdFun} (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T')) :
    (∀ C ∈ 𝒞, C ∈ Condensation.cycComponents G ∧
      (G.meanMatrix Q).componentRadius C = 1 ∧
      ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) R S) ∧
    (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') ∧
    ∀ T ∈ Condensation.downClosure G R,
      (∀ C ∈ 𝒞, T ∉ C ∧ ¬ ∃ S ∈ C, Condensation.ReachByStep G S T) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 := by
  refine ⟨fun C hC => ?_, fun C hC C' hC' hne => ?_, componentRadius_lt_one_of_maximal hQ
    (fun C' h => (h𝒞 C').2 h) fun T _ => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, -⟩ := (h𝒞 C).1 hC
    exact ⟨h1, h2, h3⟩
  · obtain ⟨hCc, hCR, -⟩ := (h𝒞 C).1 hC
    exact ((h𝒞 C').1 hC').2.2 C hCc hCR hne
  · exact (Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQ) _).trans hcrit

/-- **The hull theorem: the limit points.** Let `G` be a skeleton, `γ` a positive charge, `Q`
strictly positive with `ρ(M_Q) ≤ 1`, `R` a rule, and `𝒞` the nonempty family of the critical
components maximal for `R`, with a wall direction `y C` for each. Along any approach of `Q` by
proper subcritical rows, every limit point of the read-off share vectors at `R` lies in the convex
hull of the rows `n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, `C ∈ 𝒞`, where `n_R` is the number of
productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem mapClusterPt_chartInv_mem_convexHull_of_maximal {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun} (hP : Tendsto P l (𝓝 Q))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {a : G.Production R → ℝ}
    (ha : MapClusterPt a l (fun t (p : G.Production R) => G.chartInv γ (P t) R p)) :
    a ∈ convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
      (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V))) := by
  obtain ⟨h1, h2, h3⟩ := maximalCritical_structure (fun T p => (hQ T p).le) hcrit h𝒞
  exact mapClusterPt_chartInv_mem_convexHull hγ h𝒞ne h1 h2 (fun T _ p => hQ T p) h3
    (fun T _ p => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP T)) p) hsafe hy ha

/-- **The wall point reached is fixed by a nonnegative invariant direction.** At a positive charge,
with `Q` strictly positive, `ρ(M_Q) ≤ 1` and `𝒞` the nonempty family of the critical components
maximal for `R`, with a wall direction `y C` for each, a right Perron vector on `C` extended by
`M_Q` to the rules reachable from `R`, along any approach of `Q` by proper subcritical rows, every
limit point of the read-off share vectors at `R` is the wall share
`n_R·Q(p|R)·(Σ_S c_p(S)·z(S))/z(R)` of a direction `z = Σ_C c C·y C` with `c ≥ 0` on `𝒞`,
nonnegative and fixed by `M_Q` at every rule reachable from `R`, positive at `R`; at `z = y C` the
wall share is the vertex row of `C`. Here `n_R` is the number of productions of `R` and `c_p(S)` the
number of references of `p` to `S`. -/
theorem exists_invariant_direction_of_mapClusterPt_chartInv {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun} (hP : Tendsto P l (𝓝 Q))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {a : G.Production R → ℝ}
    (ha : MapClusterPt a l (fun t (p : G.Production R) => G.chartInv γ (P t) R p)) :
    ∃ c : Finset V → ℝ, (∀ C ∈ 𝒞, 0 ≤ c C) ∧
      (∀ T ∈ Condensation.downClosure G R, 0 ≤ ∑ C ∈ 𝒞, c C * y C T ∧
        ∑ C ∈ 𝒞, c C * y C T =
          (G.meanMatrix Q *ᵥ fun S => ∑ C ∈ 𝒞, c C * y C S) T) ∧
      0 < ∑ C ∈ 𝒞, c C * y C R ∧
      a = fun p : G.Production R => G.n R * Q R p *
        (∑ S, (G.mult R p S : ℝ) * ∑ C ∈ 𝒞, c C * y C S) / ∑ C ∈ 𝒞, c C * y C R := by
  classical
  obtain ⟨h1, h2, h3⟩ := maximalCritical_structure (fun T p => (hQ T p).le) hcrit h𝒞
  obtain ⟨μ, hμnn, hμsum, rfl⟩ := exists_eq_wallShare_of_mapClusterPt_chartInv hγ h𝒞ne h1
    h2 (fun T _ p => hQ T p) h3 (fun T _ p => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP T)) p)
    hsafe hy ha
  have hRD : R ∈ Condensation.downClosure G R :=
    mem_downClosure_iff_reflTransGen.2 Relation.ReflTransGen.refl
  -- each wall direction is nonnegative, positive at `R`
  have hsubU : ∀ C ∈ 𝒞, ∀ T ∈ Condensation.downClosure G R, T ∉ C →
      (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) < 1 :=
    fun C hC T hTD hTC ⟨S₁, hS₁C, hTS₁⟩ => h3 T hTD fun C' hC' => ⟨fun hTC' => by
      by_cases hCC : C' = C
      · exact hTC (hCC ▸ hTC')
      · exact h2 C' hC' C hC hCC ⟨T, hTC', S₁, hS₁C, hTS₁⟩, fun ⟨S', hS', hST⟩ => by
      by_cases hCC : C' = C
      · subst hCC
        exact hTC (mem_of_reach_of_reflTransGen_mem (h1 C' hC').1 hS' hST hTS₁ hS₁C)
      · exact h2 C' hC' C hC hCC ⟨S', hS', S₁, hS₁C, hST.to_reflTransGen.trans hTS₁⟩⟩
  have hynn := fun C (hC : C ∈ 𝒞) =>
    wallDirection_nonneg_and_pos (h1 C hC).1 (fun T _ p => hQ T p) (hsubU C hC) (hy C hC)
  have hσ : ∀ C ∈ 𝒞, 0 < ∑ S ∈ C, y C S := fun C hC => by
    obtain ⟨-, -, S₀, hS₀C, -⟩ := h1 C hC
    exact Finset.sum_pos (fun S hS => (hy C hC).1.1 S hS) ⟨S₀, hS₀C⟩
  refine ⟨fun C => μ C / ∑ S' ∈ C, y C S', fun C hC => div_nonneg (hμnn C hC) (hσ C hC).le,
    fun T hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sum_nonneg fun C hC =>
      mul_nonneg (div_nonneg (hμnn C hC) (hσ C hC).le) ((hynn C hC).1 T hT)
  · rw [Matrix.mulVec, dotProduct]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [wallDirection_eq_meanMatrix_mulVec (h1 C hC).1 (h1 C hC).2.1 (hy C hC)
      (mem_downClosure_iff_reflTransGen.1 hT), Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  · obtain ⟨C₁, hC₁, hμ₁⟩ : ∃ C ∈ 𝒞, 0 < μ C := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hμsum] at this
      exact absurd this (by norm_num)
    obtain ⟨-, -, S₀, hS₀C, hRS₀⟩ := h1 C₁ hC₁
    refine lt_of_lt_of_le (mul_pos (div_pos hμ₁ (hσ C₁ hC₁))
      ((hynn C₁ hC₁).2 R hRD ⟨S₀, hS₀C, hRS₀⟩)) ?_
    exact Finset.single_le_sum (f := fun C => (μ C / ∑ S' ∈ C, y C S') * y C R)
      (fun C hC => mul_nonneg (div_nonneg (hμnn C hC) (hσ C hC).le) ((hynn C hC).1 R hRD)) hC₁
  · have hz : ∀ S, ∑ C ∈ 𝒞, μ C * (y C S / ∑ S' ∈ C, y C S') =
        ∑ C ∈ 𝒞, (μ C / ∑ S' ∈ C, y C S') * y C S := fun S =>
      Finset.sum_congr rfl fun C _ => by ring
    simp only [hz]

end Skeleton

end PricedGrammars
