/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Pricing.ReducibleWallCone
import PricedGrammars.Pricing.ReducibleWallHullApproach

/-!
# Strictly positive approaching laws for the wall limits at several maximal critical components

On a finite skeleton, laws converging to a strictly positive law are eventually strictly
positive: there are finitely many productions, and each probability of the limit is positive.
Hence the approaching laws of `Skeleton.exists_tendsto_chartInv_of_mem_convexHull` and
`Skeleton.exists_tendsto_chartInv_of_mulVec_eq`, which are proper and subcritical and converge to
a strictly positive `Q`, may be taken strictly positive as well, by dropping finitely many of them:
every point of the hull of the vertex rows, and the wall share of every nonnegative invariant
direction positive at `R`, is a limit of the read-offs at `R` along SAFE laws (proper, strictly
positive, subcritical) converging to `Q`.

## Main results

* `Skeleton.eventually_isPositiveLaw_of_tendsto` — rows converging to a strictly positive table
  are eventually strictly positive.
* `Skeleton.exists_isPositiveLaw_of_exists_tendsto` — a sequence of proper subcritical laws
  converging to a strictly positive `Q` along which a function of the law converges has a tail
  that is strictly positive, with the same limits.
* `Skeleton.exists_isPositiveLaw_tendsto_chartInv_of_mem_convexHull` — the hypotheses of
  `Skeleton.exists_tendsto_chartInv_of_mem_convexHull` (productive, positive charge, `Q`
  proper, strictly positive, `ρ(M_Q) ≤ 1`, `𝒞` exactly the maximal critical components for `R`,
  wall directions `y C`): every point of the hull is a limit of the read-offs at `R` along proper,
  strictly positive, subcritical laws converging to `Q`.
* `Skeleton.exists_isPositiveLaw_tendsto_chartInv_of_mulVec_eq` — the same hypotheses and `z ≥ 0`
  fixed by `M_Q` on the rules `R` reaches with `z(R) > 0`: its wall share is such a limit.

## Modeling decisions

* The approaching laws are laws that are read, for an existence statement; nothing is priced,
  installed or offered as an operation on a grammar.
* Convergence of laws is in the product topology on `Skeleton.ProdFun`.

## Scope

* Finite skeletons; the hypotheses of the two existing approach theorems are kept unchanged. No
  particular approach (such as the size tilt) is located on the hull.

## Tags

wall, critical component, convex hull, safe law, strictly positive law
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Strict positivity is eventual along a convergent family**: rows converging to a strictly
positive table are strictly positive eventually (finitely many productions). -/
theorem eventually_isPositiveLaw_of_tendsto {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    {Q : G.ProdFun} (hP : Tendsto P l (𝓝 Q)) (hQ : G.IsPositiveLaw Q) :
    ∀ᶠ t in l, G.IsPositiveLaw (P t) :=
  eventually_all.2 fun R => eventually_all.2 fun p =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP R) p).eventually (lt_mem_nhds (hQ R p))

variable [DecidableEq V]

/-- **A strictly positive tail.** If proper subcritical laws `P_n` converge to a strictly positive
`Q` and `F(P_n)` converges to `b`, then some proper, strictly positive, subcritical laws converge
to `Q` with `F` of them converging to `b` (a tail of `P_n`). -/
theorem exists_isPositiveLaw_of_exists_tendsto {β : Type*} [TopologicalSpace β]
    {F : G.ProdFun → β} {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {b : β}
    (h : ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsSubcriticalLaw (P n)) ∧
      Tendsto P atTop (𝓝 Q) ∧ Tendsto (fun n => F (P n)) atTop (𝓝 b)) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsPositiveLaw (P n) ∧
        G.IsSubcriticalLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n => F (P n)) atTop (𝓝 b) := by
  obtain ⟨P, hsafe, hPQ, hF⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_isPositiveLaw_of_tendsto hPQ hQ)
  refine ⟨fun n => P (n + N), fun n => ⟨(hsafe _).1, hN _ (Nat.le_add_left N n), (hsafe _).2⟩,
    hPQ.comp (tendsto_add_atTop_nat N), hF.comp (tendsto_add_atTop_nat N)⟩

/-- **Every point of the hull is reached along safe laws.** Every point `a` of the convex hull of
the rows `n_R·Q(p|R)·(Σ_S c_p(S)·y C S)/y C R`, `C ∈ 𝒞`, is the limit of the read-off share vectors
at `R` along some sequence of proper, strictly positive, subcritical laws converging to `Q`. Here
the skeleton is productive, the charge positive, `Q` proper and strictly positive with `ρ(M_Q) ≤ 1`,
and `𝒞` the nonempty family of the critical components maximal for `R`, with a wall direction `y C`
for each, a right Perron vector on `C` extended by `M_Q` to the rules reachable from `R`; `n_R` is
the number of productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem exists_isPositiveLaw_tendsto_chartInv_of_mem_convexHull
    (hprod : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {R : V} {𝒞 : Finset (Finset V)} (h𝒞ne : 𝒞.Nonempty)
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
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {a : G.Production R → ℝ}
    (ha : a ∈ convexHull ℝ ((fun C (p : G.Production R) => G.n R * Q R p *
      (∑ S, (G.mult R p S : ℝ) * y C S) / y C R) '' (𝒞 : Set (Finset V)))) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsPositiveLaw (P n) ∧
        G.IsSubcriticalLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n (p : G.Production R) => G.chartInv γ (P n) R p) atTop (𝓝 a) :=
  exists_isPositiveLaw_of_exists_tendsto (F := fun P (p : G.Production R) => G.chartInv γ P R p)
    hQ (exists_tendsto_chartInv_of_mem_convexHull hprod hγ hQp hQ hcrit h𝒞ne h𝒞 hy ha)

/-- **Every nonnegative invariant direction positive at `R` is reached along safe laws.** For every
`z` nonnegative and fixed by `M_Q` at every rule reachable from `R`, with `z(R) > 0`, the wall share
`n_R·Q(p|R)·(Σ_S c_p(S)·z(S))/z(R)` is the limit of the read-off share vectors at `R` along some
sequence of proper, strictly positive, subcritical laws converging to `Q`. Here the skeleton is
productive, the charge positive, `Q` proper and strictly positive with `ρ(M_Q) ≤ 1`, and `𝒞` the
nonempty family of the critical components maximal for `R`, with a wall direction `y C` for each, a
right Perron vector on `C` extended by `M_Q` to the rules reachable from `R`; `n_R` is the number of
productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
theorem exists_isPositiveLaw_tendsto_chartInv_of_mulVec_eq
    (hprod : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1)
    {R : V} {𝒞 : Finset (Finset V)} (h𝒞ne : 𝒞.Nonempty)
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
          y C T = (G.meanMatrix Q *ᵥ y C) T)
    {z : V → ℝ} (hz0 : ∀ T ∈ Condensation.downClosure G R, 0 ≤ z T)
    (hzM : ∀ T ∈ Condensation.downClosure G R, z T = (G.meanMatrix Q *ᵥ z) T) (hzR : 0 < z R) :
    ∃ P : ℕ → G.ProdFun, (∀ n, G.IsProperLaw (P n) ∧ G.IsPositiveLaw (P n) ∧
        G.IsSubcriticalLaw (P n)) ∧ Tendsto P atTop (𝓝 Q) ∧
      Tendsto (fun n (p : G.Production R) => G.chartInv γ (P n) R p) atTop
        (𝓝 fun p => G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * z S) / z R) :=
  exists_isPositiveLaw_of_exists_tendsto (F := fun P (p : G.Production R) => G.chartInv γ P R p)
    hQ (exists_tendsto_chartInv_of_mulVec_eq hprod hγ hQp hQ hcrit h𝒞ne h𝒞 hy hz0 hzM hzR)

end Skeleton

end PricedGrammars
