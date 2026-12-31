/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.WallLimitSet
public import PricedGrammars.Pricing.SizeBiasedShares
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Pricing.ReducibleWallPositiveApproach

/-!
# The limit set along safe laws, on a finite skeleton

At a rule `R` of a finite skeleton at a positive charge and a strictly positive proper law `Q` of
spectral radius at most one, let `𝒞` be the nonempty family of the critical components maximal for
`R`, with a wall direction `y C` for each. The limits of the exact read-offs at `R` along sequences
of safe laws converging to `Q`, read on the skeleton as a countable one
(`CountableSkeleton.safeLawLimitSet`), lie in the convex hull of the rows
`Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`; on a productive skeleton they are the hull.

## Main results

* `Skeleton.safeLawLimitSet_toCountableSkeleton_subset` — the limits lie in the hull.
* `Skeleton.safeLawLimitSet_toCountableSkeleton_eq` — on a productive skeleton they are the hull.

## Modeling decisions

* The hull is that of `Skeleton.mapClusterPt_chartInv_mem_convexHull_of_maximal`, whose rows sum to
  `n_R`; the countable read-off divides by `n_R`, and so does the map onto `[0, ∞]`.

## Scope

* The family `𝒞` is nonempty, so the spectral radius of the mean matrix is one.

## Tags

wall, safe law, limit set, convex hull, critical component, finite skeleton
-/

public section

open scoped ENNReal NNReal Topology Matrix

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The limits along safe laws lie in the hull.** On a finite skeleton, at a positive charge and
a proper, strictly positive law `Q` with `ρ(M_Q) ≤ 1`, let `𝒞` be the nonempty family of the
critical components maximal for `R`, with a wall direction `y C` for each. Every limit of the exact
read-offs at `R` along safe laws converging to `Q` is a point of the convex hull of the rows
`n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, divided by `n_R`. -/
theorem safeLawLimitSet_toCountableSkeleton_subset {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T) :
    (G.toCountableSkeleton).safeLawLimitSet (G.toCountableCharge γ) (G.toProperLaw Q hQp) R ⊆
      (fun (a : G.Production R → ℝ) p => ENNReal.ofReal (a p) / G.n R) ''
        convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
          (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V))) := by
  rintro L ⟨Qs, hsafe, hlim, hL⟩
  let P : ℕ → G.ProdFun := fun n T p => ((Qs n).rows T p).toReal
  have hne : ∀ n T (p : G.Production T), (Qs n).rows T p ≠ ⊤ := fun n T p =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum p).trans_eq ((Qs n).productionLaw T).tsum_coe)
  have hPp : ∀ n, G.IsProperLaw (P n) := fun n => ⟨fun T p => ENNReal.toReal_nonneg, fun T => by
    have h := ((Qs n).productionLaw T).tsum_coe
    rw [tsum_fintype] at h
    change ∑ p, ((Qs n).rows T p).toReal = 1
    rw [← ENNReal.toReal_sum fun p _ => hne n T p]
    exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_one⟩
  have hPQ : ∀ n, G.toProperLaw (P n) (hPp n) = Qs n := fun n => by
    exact CountableSkeleton.ProperLaw.rows_injective
      (funext fun T => funext fun p => ENNReal.ofReal_toReal (hne n T p))
  have hPs : ∀ n, G.IsSubcriticalLaw (P n) := fun n =>
    ((isSafeLaw_toCountableSkeleton_iff (hPp n)).1 ((hPQ n).symm ▸ hsafe n)).2.2
  have hPt : Tendsto P atTop (𝓝 Q) := by
    refine tendsto_pi_nhds.2 fun T => tendsto_pi_nhds.2 fun p => ?_
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (hlim T p)
    rwa [ENNReal.toReal_ofReal (hQ T p).le] at h
  have hchart : ∀ n, (G.toCountableSkeleton).chartInv (G.toCountableCharge γ) (Qs n) R =
      fun p => ENNReal.ofReal (G.chartInv γ (P n) R p) / G.n R := fun n => by
    rw [← hPQ n, chartInv_toCountableSkeleton hγ (hPp n) (hPs n)]
    rfl
  have hprof : ∀ n, (G.toCountableSkeleton).IsShareProfile
      ((G.toCountableSkeleton).chartInv (G.toCountableCharge γ) (Qs n)) := fun n =>
    CountableSkeleton.isShareProfile_chartInv
      (IsPositiveCharge.isPositiveCharge_toCountableCharge hγ) (hsafe n).1 (by
        have h := (hasFiniteExpectedCharge_toCountableSkeleton_iff hγ (hPp n)).2 (hPs n)
        rwa [← rows_toProperLaw (hPp n), hPQ n] at h)
  have hcI : ∀ n (p : G.Production R), 0 ≤ G.chartInv γ (P n) R p := fun n p => by
    have hE := fun S => (ChargedChartBijection.expectedCharge_pos hγ (hPp n) (hPs n) S).le
    rw [chartInv_apply]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((hPp n).1 R p))
      (add_nonneg (hγ R p).le (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (hE S)))) (hE R)
  have hn0 : (G.n R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hnt : (G.n R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hL1 : ∀ p, L p ≠ ⊤ := fun p => by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_of_tendsto (tendsto_pi_nhds.1 hL p) (Eventually.of_forall fun n => ?_))
    exact (ENNReal.le_tsum p).trans_eq ((hprof n).2 R)
  refine ⟨fun p => (L p * G.n R).toReal, ?_, funext fun p => ?_⟩
  · refine mapClusterPt_chartInv_mem_convexHull_of_maximal hγ hQ hcrit h𝒞ne h𝒞 hPt
      (Eventually.of_forall fun n => ⟨hPp n, hPs n⟩) hy (Tendsto.mapClusterPt ?_)
    refine tendsto_pi_nhds.2 fun p => ?_
    have h := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (hL1 p) hnt)).comp
      (ENNReal.Tendsto.mul_const (tendsto_pi_nhds.1 hL p) (Or.inr hnt))
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, hchart n]
    rw [ENNReal.div_mul_cancel hn0 hnt, ENNReal.toReal_ofReal (hcI n p)]
  · change ENNReal.ofReal (L p * G.n R).toReal / G.n R = L p
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (hL1 p) hnt),
      ENNReal.mul_div_cancel_right hn0 hnt]

/-- **The limit set along safe laws is the hull.** On a finite productive skeleton, in the setting
of `Skeleton.safeLawLimitSet_toCountableSkeleton_subset`, the limits of the exact read-offs at `R`
along safe laws converging to `Q` are the points of the convex hull of the rows
`n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, `C ∈ 𝒞`, divided by `n_R`. -/
theorem safeLawLimitSet_toCountableSkeleton_eq (hprod : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) {R : V} {𝒞 : Finset (Finset V)}
    (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ C', C' ∈ 𝒞 ↔ ((C' ∈ Condensation.cycComponents G ∧
        (G.meanMatrix Q).componentRadius C' = 1) ∧
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs G) R T) ∧
      ∀ C'', (C'' ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C'' = 1) →
        (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs G) R T) → C'' ≠ C' →
        ¬ ∃ T ∈ C'', ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T'))
    {y : Finset V → V → ℝ}
    (hy : ∀ C ∈ 𝒞, G.IsRightPerronVectorOn Q C (y C) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → y C T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) T S) → T ∉ C →
          y C T = (G.meanMatrix Q *ᵥ y C) T) :
    (G.toCountableSkeleton).safeLawLimitSet (G.toCountableCharge γ) (G.toProperLaw Q hQp) R =
      (fun (a : G.Production R → ℝ) p => ENNReal.ofReal (a p) / G.n R) ''
        convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
          (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V))) := by
  refine (safeLawLimitSet_toCountableSkeleton_subset hγ hQp hQ hcrit h𝒞ne h𝒞 hy).antisymm ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨P, hP, hPt, hchart⟩ := exists_isPositiveLaw_tendsto_chartInv_of_mem_convexHull hprod hγ
    hQp hQ hcrit h𝒞ne h𝒞 hy ha
  refine ⟨fun n => G.toProperLaw (P n) (hP n).1, fun n =>
    (isSafeLaw_toCountableSkeleton_iff (hP n).1).2 (hP n), fun S p => ?_, ?_⟩
  · exact ENNReal.tendsto_ofReal (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hPt S) p)
  · refine tendsto_pi_nhds.2 fun p => ?_
    have h := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal (tendsto_pi_nhds.1 hchart p))
      (b := (G.n R : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.2 (G.n_ne_zero R)))
    refine h.congr fun n => ?_
    rw [chartInv_toCountableSkeleton hγ (hP n).1 (hP n).2.2]
    rfl

end Skeleton

end PricedGrammars
