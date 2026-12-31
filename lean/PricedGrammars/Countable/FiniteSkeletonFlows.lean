/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.RefusalSoundness
public import PricedGrammars.Estimation.CountConditions
import PricedGrammars.Countable.FiniteSkeletonCorpus

/-!
# A finite skeleton as a countable skeleton: count flows and count conditions

For a finite skeleton and a nonnegative count vector `N` on its productions, the
counted inflow, flow conservation, anchoring and the count conditions of the countable skeleton
(`Skeleton.toCountableSkeleton`), at the counts read in `[0, ∞]`, are the finite ones; the reduced
cost and the refusal certificate of the count conditions are the finite ones at every real input.

## Main results

* `Skeleton.countInflow_toCountableSkeleton` — the counted inflow is carried; `N ≥ 0`.
* `Skeleton.conservesFlow_toCountableSkeleton_iff` — flow conservation with a root mass `a` is
  carried; `N ≥ 0`, `a ≥ 0`.
* `Skeleton.reflTransGen_usedRefs_toCountableSkeleton_iff` — reaching along references through
  productions of nonzero count is the finite `CountFlow.UsedReaches` at positive counts; `N ≥ 0`.
* `Skeleton.isAnchored_toCountableSkeleton_iff` — anchoring at a root mass `a` is carried; `N ≥ 0`,
  any real `a`.
* `Skeleton.meetsCountConditions_toCountableSkeleton_iff` — the count conditions are carried;
  `N ≥ 0`.
* `Skeleton.refusalReducedCost_toCountableSkeleton`,
  `Skeleton.isRefusalCertificate_toCountableSkeleton_iff` — the reduced cost and the refusal
  certificate are the finite ones; any real data.

## Modeling decisions

* **Counts read in `[0, ∞]`.** Real counts and root masses enter by `ENNReal.ofReal`; the finite
  flow conservation carries the nonnegativity of both as fields, which the bridge takes as
  hypotheses. The countable count conditions read the counts back in `ℝ` by `ENNReal.toReal`.
* **Anchoring.** The finite anchoring asks for positive mass and positive counts, the countable
  one for nonzero ones; at counts read from nonnegative reals these agree.

## Scope

* Negative counts are not covered: the countable count vector reads them as `0`, while the finite
  objects keep their sign.
* Both theories of count flows stand on their own proofs; this module joins the objects and
  replaces neither.

## Tags

countable skeleton, finite skeleton, count vector, flow conservation, anchoring, count conditions,
refusal certificate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Inflow, conservation and anchoring -/

/-- **The counted inflow is carried**: at counts `N ≥ 0`, the countable counted inflow of the counts
read in `[0, ∞]` is the finite counted inflow. -/
theorem countInflow_toCountableSkeleton {N : G.ProdFun} (hN : ∀ R p, 0 ≤ N R p)
    (R : V) :
    (G.toCountableSkeleton).countInflow (fun R p => ENNReal.ofReal (N R p)) R =
      ENNReal.ofReal (G.countInflow N R) := by
  rw [CountableSkeleton.countInflow, meanMatrix_toCountableSkeleton hN, tsum_fintype,
    countInflow_apply, ENNReal.ofReal_sum_of_nonneg fun T _ =>
      Finset.sum_nonneg fun q _ => mul_nonneg (hN T q) (Nat.cast_nonneg _)]
  exact Finset.sum_congr rfl fun T _ => by rw [NonnegKernel.ofMatrix_apply, meanMatrix_apply]

/-- **Flow conservation is carried**: at counts `N ≥ 0` and a root mass `a ≥ 0`, the counts read in
`[0, ∞]` conserve flow with the root mass read in `[0, ∞]` exactly when `N` conserves flow with
root mass `a`. -/
theorem conservesFlow_toCountableSkeleton_iff {N : G.ProdFun} {a : V → ℝ}
    (hN : ∀ R p, 0 ≤ N R p) (ha : ∀ R, 0 ≤ a R) :
    (G.toCountableSkeleton).ConservesFlow (fun R p => ENNReal.ofReal (N R p))
        (fun R => ENNReal.ofReal (a R)) ↔ G.ConservesFlow N a := by
  have hin : ∀ R, 0 ≤ G.countInflow N R := fun R =>
    Finset.sum_nonneg fun T _ =>
      Finset.sum_nonneg fun q _ => mul_nonneg (hN T q) (Nat.cast_nonneg _)
  have key : ∀ R, (G.toCountableSkeleton).ruleMass (fun R p => ENNReal.ofReal (N R p)) R =
      ENNReal.ofReal (a R) +
        (G.toCountableSkeleton).countInflow (fun R p => ENNReal.ofReal (N R p)) R ↔
      G.ruleMass N R = a R + G.countInflow N R := fun R => by
    have hm : 0 ≤ G.ruleMass N R := Finset.sum_nonneg fun p _ => hN R p
    rw [ruleMass_toCountableSkeleton hN, countInflow_toCountableSkeleton hN,
      ← ENNReal.ofReal_add (ha R) (hin R),
      ENNReal.ofReal_eq_ofReal_iff hm (add_nonneg (ha R) (hin R))]
  exact ⟨fun h => ⟨hN, ha, fun R => (key R).mp (h R)⟩, fun h R => (key R).mpr (h.balance R)⟩

/-- **Reaching through counted productions is carried**: at counts `N ≥ 0`, `R` is reached from `T`
along references through productions of nonzero count read in `[0, ∞]` exactly when it is reached
along productions of positive count. -/
theorem reflTransGen_usedRefs_toCountableSkeleton_iff {N : G.ProdFun}
    {T R : V} :
    Relation.ReflTransGen
        ((G.toCountableSkeleton).UsedRefs fun R p => ENNReal.ofReal (N R p)) T R ↔
      CountFlow.UsedReaches G (fun T q => 0 < N T q) T R := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hst ih =>
      obtain ⟨q, hq, hm⟩ := hst
      exact .step ih q (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq)) hm
  · intro h
    induction h with
    | refl => exact .refl
    | step _ q hq hm ih =>
      exact .tail ih ⟨q, (ENNReal.ofReal_pos.mpr hq).ne', hm⟩

/-- **Anchoring is carried**: at counts `N ≥ 0` and any real root mass `a`, the counts read in
`[0, ∞]` are anchored at the root mass read in `[0, ∞]` exactly when `N` is anchored at `a`. -/
theorem isAnchored_toCountableSkeleton_iff {N : G.ProdFun} {a : V → ℝ}
    (hN : ∀ R p, 0 ≤ N R p) :
    (G.toCountableSkeleton).IsAnchored (fun R p => ENNReal.ofReal (N R p))
        (fun R => ENNReal.ofReal (a R)) ↔ G.IsAnchored N a := by
  have hne : ∀ x : ℝ, ENNReal.ofReal x ≠ 0 ↔ 0 < x := fun x =>
    pos_iff_ne_zero.symm.trans ENNReal.ofReal_pos
  simp only [CountableSkeleton.IsAnchored, IsAnchored, ruleMass_toCountableSkeleton hN, hne,
    reflTransGen_usedRefs_toCountableSkeleton_iff]

/-! ### Count conditions and the refusal certificate -/

/-- **The count conditions are carried**: at counts `N ≥ 0`, the counts read in `[0, ∞]` meet the
countable count conditions `(a_i, a_{i,0})` exactly when `N` meets the finite ones. -/
theorem meetsCountConditions_toCountableSkeleton_iff {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) {N : G.ProdFun} (hN : ∀ R p, 0 ≤ N R p) :
    (G.toCountableSkeleton).MeetsCountConditions a abar (fun R p => ENNReal.ofReal (N R p)) ↔
      G.MeetsCountConditions a abar N := by
  let _ : Fintype (Σ R, (G.toCountableSkeleton).Production R) :=
    inferInstanceAs (Fintype (Σ R, G.Production R))
  have hsum : ∀ i, ∑' x : Σ R, (G.toCountableSkeleton).Production R,
      a i x.1 x.2 * (ENNReal.ofReal (N x.1 x.2)).toReal =
        ∑ R, ∑ p : G.Production R, a i R p * N R p :=
    fun i => by
      rw [tsum_fintype, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by
        rw [ENNReal.toReal_ofReal (hN R p)]
  simp only [CountableSkeleton.MeetsCountConditions, MeetsCountConditions, hsum,
    ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true, implies_true, true_and,
    Summable.of_finite]

/-- **The reduced cost is carried**: the countable reduced cost of multipliers `ζ` and potentials
`π` at a production is the finite reduced cost. -/
theorem refusalReducedCost_toCountableSkeleton {k : ℕ} (a : Fin k → G.ProdFun)
    (ζ : Fin k → ℝ) (π : V → ℝ) (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).refusalReducedCost a ζ π R p = G.refusalReducedCost a ζ π R p := by
  rw [CountableSkeleton.refusalReducedCost, refusalReducedCost_apply,
    Finsupp.sum_fintype _ _ fun S => by rw [Nat.cast_zero, zero_mul]]
  rfl

/-- **The refusal certificate is carried**: multipliers `ζ` and potentials `π` are a countable
refusal certificate for the count conditions `(a_i, a_{i,0})` from `s` exactly when they are a
finite one. -/
theorem isRefusalCertificate_toCountableSkeleton_iff {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (s : V) (ζ : Fin k → ℝ) (π : V → ℝ) :
    (G.toCountableSkeleton).IsRefusalCertificate a abar s ζ π ↔
      G.IsRefusalCertificate a abar s ζ π := by
  simp only [CountableSkeleton.IsRefusalCertificate, IsRefusalCertificate,
    refusalReducedCost_toCountableSkeleton]

end Skeleton

end PricedGrammars

end
