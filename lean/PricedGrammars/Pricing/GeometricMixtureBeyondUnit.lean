/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.ConditionedSkeleton
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.NamedLawDoor
import PricedGrammars.DerivationLaw.BranchingProcess.ProperLawRadius
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.DerivationLaw.Divergence.TwoLawRadiusCriterion
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.GeometricMixtureRows
import PricedGrammars.Pricing.NamedLawInstancesBase
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# The geometric mixture outside the unit interval

Two row assignments `P` and `Q` on one skeleton name, at every real order `α`, the two-law powered
sums `Z^{(α)}`, the mixture weights `ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}`, the geometric mixture
`μ_α(τ) = P(τ)^α·Q(τ)^{1−α}/Z^{(α)}(s)` and its rows `Q_α`
(`PricedGrammars.Pricing.GeometricMixture`); `PricedGrammars.Pricing.GeometricMixtureRows` treats
the orders in `[0, 1]`. This file treats every order at which `Z^{(α)}(s)` is finite. With `P`
proper and subcritical and `Q` strictly positive, the set `I` of those orders is an interval, and it
contains `[0, 1]` when `Q` is proper and subcritical too. At two priced laws on a productive
skeleton preconditioned at `s`, and at an interior order of `I` (above one and below zero included),
a weighted mean bound between `Z^{(α')}` at a farther order of `I` and an exponential size moment of
`P` or `Q` gives the mixture weights a margin (a factor `x > 1` keeping `x·ω_α` of finite tree
total), so the rows `Q_α` are a proper, strictly positive, subcritical law that generates `μ_α` and
is the pricing output of exactly one share vector at every positive charge. Conversely a margin at
`α` puts `α` in the interior of `I`, so at an endpoint of `I` where the sum is finite the rows are
critical (their mean matrix has radius one) and no share vector prices to them.

## Main results

* `Skeleton.exists_mix_of_mem_interior` — an interior point of a set of reals is a proper
  mixture of a farther point of the set and any other point.
* `Skeleton.geometricMixture_support_core` — at proper subcritical `P` (zeros allowed),
  strictly positive `Q` and `Z^{(α)}(s)` finite, the restriction along the support of
  `P` at `s` is preconditioned at its start and is productive, and the rows read on
  it are the named law of the mixture weights there, proper and strictly positive of total mass
  one.
* `Skeleton.Icc_subset_twoLawPoweredSum_ne_top`,
  `Skeleton.ordConnected_twoLawPoweredSum_ne_top` — at proper subcritical `P` (zeros
  allowed) and strictly positive `Q` (proper and subcritical for the first): `I` contains `[0, 1]`
  and is an interval.
* `Skeleton.geometricMixtureRows_of_mem_interior`,
  `Skeleton.geometricMixtureRows_of_mem_frontier` — at two priced laws on a productive
  skeleton, preconditioned at `s`: at an interior order the rows are a proper, strictly
  positive, subcritical law generating `μ_α`, read by exactly one share vector on the skeleton and
  on the cut skeleton; at an endpoint with a finite sum they are critical and refused.
* `Skeleton.geometricMixtureRows_support_of_mem_interior`,
  `Skeleton.geometricMixtureRows_support_of_mem_frontier` — at proper subcritical `P` (zeros
  allowed) and drawn `Q` on a skeleton: at interior orders above one, and at endpoints
  with a finite sum, the same statements, the subcriticality, the radius and the share vector read
  on the restriction along the support of `P` at `s`.

The steps these read are proved in other modules. In
`PricedGrammars.Pricing.GeometricMixtureRows`: the size transform of the mixture weights
at a mixed order and the geometric mean of two values of the size variable is at most the matching
mixture of the two transforms (`Skeleton.sizeTransform_geometricMixtureWeights_mix_le`), with its
margin (`Skeleton.sizeTotal_geometricMixtureWeights_ne_top_of_mix`); a finite tree total at
some value of the size variable above one puts the order in the interior
(`Skeleton.mem_interior_of_treeTotal_mul_ne_top`); `μ_α` sums to one
(`Skeleton.hasSum_geometricMixtureLaw`); and from a rule with `Z^{(α)}` finite the product of
the rows along a derivation is `ω_α(τ)/Z^{(α)}(R)`
(`Skeleton.prob_geometricMixtureRows_of_ne_top`). A proper subcritical law has a size
transform finite at some value of the size variable above one from every rule
(`Skeleton.exists_sizeTransform_ne_top_of_isSubcriticalLaw`, in
`PricedGrammars.DerivationLaw.Census.SizeTilt`); every rule derives within the support of a
proper subcritical law (`NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw`, in
`PricedGrammars.Pricing.ConditionedSkeleton`); and on the restriction along a kept family the
tree total of a weight table is its total over the kept productions and the size-weighted total is
at most that of `G` (`TreeSystem.treeTotal_restrictToKept`,
`Skeleton.sizeTotal_keptProdFun_le`, in
`PricedGrammars.StructureChange.NamedLawInstancesConditional`).

## Modeling decisions

* **Orders.** `I = {α | Z^{(α)}(s) ≠ ⊤}`; "an interval" is `Set.OrdConnected`; interior and
  endpoints are `interior I` and `frontier I` in `ℝ`, so an endpoint is a finite order.
* **Real normalisers.** `Z^{(α)}` is `[0, ∞]`-valued and enters the rows through `toReal`; every
  statement carries the finiteness that keeps the junk value of the definitions out of reach.
* **Criticality and refusal.** "Radius one" is `Matrix.realRadius` of the mean matrix `meanMatrix`
  of
  the rows; "the chart refuses" is `chart γ m ≠ Q_α` at every positive charge `γ` and every share
  vector `m`, read from the subcriticality of every pricing output
  (`ChargedChartBijection.chart_mem`).
* **What is installed.** The rows `Q_α` are a reading of the two inputs; nothing here edits a row of
  `P` or `Q`. At two priced laws and an interior order of `I`, what may be installed is the share
  vector `lawShares γ Q_α`, whose pricing output at the charge `γ` is `Q_α`, at every positive
  charge.
* **Preconditioning.** The statement at two priced laws assumes every rule reachable from `s`:
  off the reach of `s` the two-law sum may be infinite at an order where `Z^{(α)}(s)` is finite.
  The statement at a law with zeros reads subcriticality, the radius and the chart on the
  restriction along the support of `P` at `s` (`Skeleton.restrictToKept`: the rules `s` reaches
  through the productions `P` uses, each with those productions), through `Skeleton.keptProdFun`,
  where the rows live. Every rule derives within that support, so the restriction is formed with
  no further hypothesis; no masked skeleton is formed.

## Scope

* At a first law with zeros the interior clauses are stated at orders above one only; orders in
  `[0, 1]` are treated in `PricedGrammars.Pricing.GeometricMixtureRows`, and interior
  orders below zero are not covered. The endpoint clauses hold at every finite endpoint.
* At an endpoint of `I` where `Z^{(α)}(s)` is infinite nothing is claimed; whether a given pair has
  a finite endpoint with a finite sum is not decided here (`CriticalEndpointWitness` shows one
  can).
* The endpoints of `I` are not computed; `I` may be all of `ℝ`.
* `Q` is strictly positive throughout; at two priced laws `P` is strictly positive too, and the
  share vector on the whole skeleton needs that.

## Tags

geometric mixture, two-law powered sum, margin, subcritical, critical endpoint, share vector
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap NamedLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **An interior order is a mixture of a farther finite order and a given point.** If `α` is an
interior point of a set `I` of reals and `c ≠ α`, then `α = θα' + (1 − θ)c` for some `α' ∈ I`
and some `θ ∈ [0, 1)`. -/
theorem exists_mix_of_mem_interior {I : Set ℝ} {α : ℝ} (hα : α ∈ interior I) {c : ℝ}
    (hc : c ≠ α) : ∃ α' ∈ I, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ θ * α' + (1 - θ) * c = α := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hα)
  have key : ∀ α' : ℝ, |α' - α| < ε → (c < α ∧ α < α' ∨ α' < α ∧ α < c) →
      ∃ α' ∈ I, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ θ * α' + (1 - θ) * c = α := by
    intro α' hd hord
    have hne : α' - c ≠ 0 := by rcases hord with h | h <;> linarith [h.1, h.2]
    refine ⟨α', hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hd), (α - c) / (α' - c),
      ?_, ?_, ?_⟩
    · rcases hord with h | h
      · exact div_nonneg (by linarith [h.1]) (by linarith [h.1, h.2])
      · exact div_nonneg_of_nonpos (by linarith [h.2]) (by linarith [h.1, h.2])
    · rcases hord with h | h
      · exact (div_lt_one (by linarith [h.1, h.2])).2 (by linarith [h.2])
      · exact (div_lt_one_of_neg (by linarith [h.1, h.2])).2 (by linarith [h.1])
    · field_simp
      ring
  rcases lt_or_gt_of_ne hc with h | h
  · exact key (α + ε / 2) (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl ⟨h, by linarith⟩)
  · exact key (α - ε / 2) (by rw [abs_of_neg (by linarith)]; linarith) (Or.inr ⟨by linarith, h⟩)



variable [DecidableEq V]


/-- **The geometric mixture read on the support of a law with zeros.** At proper subcritical `P`
(zeros allowed) and strictly positive `Q`, on a skeleton, at an order `α` with
`Z^{(α)}(s)` finite, write `K` for the restriction along the support of `P` at `s` (formed since
every rule derives within that support) and `c` for the mixture weights read on it. Then:
`0 < Z^{(α)} < ∞` at every rule `s` reaches through the productions `P` uses; `K` is
preconditioned at its start and is productive; `c` is strictly positive with tree
total `Z^{(α)}`; the named law of `c` on `K` is `Q_α` read on `K`, a proper strictly positive law
of total mass one from every rule of `K`; `Q_α` is proper on the rules of that reach and strictly
positive on the productions `P` uses; and from `s` the geometric mixture sums to one and is
generated by `Q_α`. -/
theorem geometricMixture_support_core (s : V) {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : ∀ R (p : G.Production R), 0 < Q R p)
    {α : ℝ} (hZs : G.twoLawPoweredSum P Q α s ≠ ⊤) :
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s),
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≠ ⊤) ∧
    (G.restrictToKept (G.supportMask P) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsPreconditioned
        (G.keptStart (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)) ∧
    (G.restrictToKept (G.supportMask P) s
      (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).Productive ∧
    (∀ R (p : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).Production R),
      0 < G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureWeights P Q α) R p) ∧
    (∀ R, treeTotal (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureWeights P Q α)) R = G.twoLawPoweredSum P Q α R.1) ∧
    (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).namedRows
        (G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureWeights P Q α)) =
      G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureRows P Q α) ∧
    (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsProperLaw
      (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureRows P Q α)) ∧
    (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsPositiveLaw
      (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureRows P Q α)) ∧
    (∀ R, ∑' τ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).Derivation R,
      ENNReal.ofReal (τ.prob (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureRows P Q α))) = 1) ∧
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s),
      ∑ p : G.Production R, G.geometricMixtureRows P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < P R p → 0 < G.geometricMixtureRows P Q α R p) ∧
    HasSum (G.geometricMixtureLaw P Q α s) 1 ∧
    ∀ τ : G.Derivation s,
      τ.prob (G.geometricMixtureRows P Q α) = G.geometricMixtureLaw P Q α s τ := by
  set hs := isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s with hhs
  set H := G.restrictToKept (G.supportMask P) s hs with hH
  set ω := G.geometricMixtureWeights P Q α with hωdef
  set c := G.keptProdFun (G.supportMask P) s hs ω with hc
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hω0 : ∀ T (p : G.Production T), 0 ≤ ω T p := fun T p =>
    geometricMixtureWeights_nonneg P α (hQ0 T p)
  have hωpos : ∀ T (p : G.Production T), 0 < P T p → 0 < ω T p := fun T p hp => by
    rw [hωdef, geometricMixtureWeights_apply, if_pos hp]
    exact mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (hQ T p) _)
  -- every rule derives within the support, so the kept productions are those `P` uses
  have hmemK : ∀ {T : V} (p : G.Production T),
      p ∈ G.keptProductiveMask (G.supportMask P) T ↔ 0 < P T p := fun p => by
    rw [mem_keptProductiveMask, mem_supportMask]
    exact ⟨fun h => h.1, fun h =>
      ⟨h, fun S _ => isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs S⟩⟩
  have hZpos : ∀ R, 0 < G.twoLawPoweredSum P Q α R := twoLawPoweredSum_pos hPp hPs hQ α
  have hreach : ∀ R ∈ G.keptReachSet (G.supportMask P) s hs,
      G.twoLawPoweredSum P Q α R ≠ ⊤ := fun R hR =>
    twoLawPoweredSum_ne_top_of_mem_maskDownClosure hPp hPs hQ
      (fun T _ p hp => (hmemK p).1 hp) hZs ((G.mem_keptReachSet _ hs).1 hR)
  have hpartG : ∀ R, treeTotal ω R = G.twoLawPoweredSum P Q α R := fun R => by
    rw [treeTotal_eq_sizeTransform ω hω0]
    exact sizeTransform_geometricMixtureWeights hPp.1 hQ α R
  -- off the support of `P` the weights vanish, so the restriction loses no tree total
  have hpart : ∀ R, treeTotal c R = G.twoLawPoweredSum P Q α R.1 := fun R => by
    rw [← hpartG]
    refine (TreeSystem.treeTotal_restrictToKept (G.supportMask P) s hs
      (fun T p => ENNReal.ofReal (ω T p)) R).trans ?_
    change _ = TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) R.1
    congr 1
    funext T p
    split_ifs with hp
    · rfl
    · rw [eq_comm, ENNReal.ofReal_eq_zero, hωdef, geometricMixtureWeights_of_not_pos Q α
        fun h => hp ((G.mem_supportMask P p).2 h)]
  -- the three admissibility clauses of the restriction
  obtain ⟨hpre, hprod'⟩ :=
    restrictToKept_isPreconditioned_productive G (G.supportMask P) hs
  have hc0 : ∀ R (p : H.Production R), 0 ≤ c R p := fun R p => hω0 R.1 p.1
  have hcpos : ∀ R (p : H.Production R), 0 < c R p := fun R p =>
    hωpos R.1 p.1 ((hmemK p.1).1 p.2)
  have hfinK : ∀ R, treeTotal c R ≠ ⊤ := fun R => by rw [hpart]; exact hreach R.1 R.2
  have hneK : ∀ R, treeTotal c R ≠ 0 := fun R => by rw [hpart]; exact (hZpos R.1).ne'
  have hrows : H.namedRows c =
      G.keptProdFun (G.supportMask P) s hs (G.geometricMixtureRows P Q α) := by
    have hZK : ∀ S, (sizeTransform H c 1 S).toReal =
        (G.twoLawPoweredSum P Q α S.1).toReal := fun S => by
      rw [← treeTotal_eq_sizeTransform c hc0, hpart]
    funext R p
    rw [namedRows_apply]
    simp only [hZK]
    change _ = G.geometricMixtureRows P Q α R.1 p.1
    rw [geometricMixtureRows_apply,
      prod_pow_mult_reachSet R p fun S => (G.twoLawPoweredSum P Q α S).toReal]
    rfl
  obtain ⟨hpropK, hposK', hmassK, -⟩ := normalizable hc0 hfinK hneK
  rw [hrows] at hpropK hposK' hmassK
  have hposK : H.IsPositiveLaw
      (G.keptProdFun (G.supportMask P) s hs (G.geometricMixtureRows P Q α)) :=
    fun R p => hposK' R p (hcpos R p)
  refine ⟨fun R hR => ⟨hZpos R, hreach R hR⟩, hpre, hprod', hcpos, hpart, hrows, hpropK,
    hposK, hmassK, fun R hR => ⟨?_, fun p hp => hposK ⟨R, hR⟩ ⟨p, (hmemK p).2 hp⟩⟩,
    hasSum_geometricMixtureLaw hPp.1 hQ (hZpos s).ne' hZs, fun τ => ?_⟩
  · have h1 : ∑ p : H.Production ⟨R, hR⟩,
        G.keptProdFun (G.supportMask P) s hs (G.geometricMixtureRows P Q α) ⟨R, hR⟩ p = 1 :=
      hpropK.2 ⟨R, hR⟩
    rw [← h1]
    change ∑ p : G.Production R, G.geometricMixtureRows P Q α R p =
      ∑ p : {p : G.Production R // p ∈ G.keptProductiveMask (G.supportMask P) R},
        G.geometricMixtureRows P Q α R p.1
    rw [Finset.sum_coe_sort (G.keptProductiveMask (G.supportMask P) R)
      (G.geometricMixtureRows P Q α R)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
    rw [geometricMixtureRows_apply,
      geometricMixtureWeights_of_not_pos Q α fun h => hp ((hmemK p).2 h),
      zero_mul, zero_div]
  · rw [prob_geometricMixtureRows_of_ne_top hPp hPs hQ α τ hZs, geometricMixtureLaw_apply,
      Derivation.prob_geometricMixtureWeights hPp.1 hQ0]

/-- **The orders of a finite two-law powered sum contain `[0, 1]`.** At proper subcritical `P`
(zeros allowed) and proper, subcritical, strictly positive `Q`, `Z^{(α)}(s)` is finite at every
`α ∈ [0, 1]`. -/
theorem Icc_subset_twoLawPoweredSum_ne_top {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : G.IsPositiveLaw Q) (s : V) :
    Set.Icc (0 : ℝ) 1 ⊆ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} := fun _ hα =>
  ne_top_of_le_ne_top ENNReal.one_ne_top (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1 hα.2 s)

/-- **The orders of a finite two-law powered sum form an interval.** At proper subcritical `P`
(zeros allowed) and strictly positive `Q`, the set of orders `α` with `Z^{(α)}(s)` finite is
order-connected. -/
theorem ordConnected_twoLawPoweredSum_ne_top {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQ : G.IsPositiveLaw Q) (s : V) :
    Set.OrdConnected {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  convex_iff_ordConnected.1 (convexOn_log_twoLawPoweredSum hPp hPs hQ s).1

/-- **The geometric mixture of two priced laws at an interior order.** On a productive skeleton,
preconditioned at `s`, at two priced rows, let `I` be the set of orders
at which `Z^{(α)}(s)` is finite. At every interior order of `I` (above one and below zero
included) `0 < Z^{(α)} < ∞` at every rule, the rows `Q_α` are proper, strictly positive,
subcritical, the named law of the mixture weights, and generate the geometric
mixture `μ_α` from `s`, which sums to one; at every positive charge exactly one share vector prices
to them, and likewise on the cut skeleton. The interior margin comes from a weighted mean bound
between `Z^{(α')}` at a farther finite order and an exponential size moment of `P` or `Q`. -/
theorem geometricMixtureRows_of_mem_interior (hprod : G.Productive)
    {P Q : G.ProdFun} (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (hpre : G.IsPreconditioned s) {α : ℝ}
    (hα : α ∈ interior {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}) :
    (∀ R, 0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≠ ⊤) ∧
    G.IsProperLaw (G.geometricMixtureRows P Q α) ∧
    G.IsPositiveLaw (G.geometricMixtureRows P Q α) ∧
    G.namedRows (G.geometricMixtureWeights P Q α) = G.geometricMixtureRows P Q α ∧
    HasSum (G.geometricMixtureLaw P Q α s) 1 ∧
    (∀ τ : G.Derivation s,
      τ.prob (G.geometricMixtureRows P Q α) = G.geometricMixtureLaw P Q α s τ) ∧
    G.IsSubcriticalLaw (G.geometricMixtureRows P Q α) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.IsShareVector (G.lawShares γ (G.geometricMixtureRows P Q α)) ∧
      G.chart γ (G.lawShares γ (G.geometricMixtureRows P Q α)) =
        G.geometricMixtureRows P Q α ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = G.geometricMixtureRows P Q α →
        m = G.lawShares γ (G.geometricMixtureRows P Q α)) ∧
    ∀ γcut : (Condensation.cutGraph G).ProdFun,
      (Condensation.cutGraph G).IsPositiveCharge γcut →
      ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
        (Condensation.cutGraph G).chart γcut m = G.geometricMixtureRows P Q α := by
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hZfin : ∀ α, G.twoLawPoweredSum P Q α s ≠ ⊤ → ∀ R, G.twoLawPoweredSum P Q α R ≠ ⊤ :=
    fun α h R => twoLawPoweredSum_ne_top_of_mem_downClosure hPp hPs hPpos hQpos h
      (by rw [← Finset.mem_coe, coe_downClosure_eq_univ_of_isPreconditioned hpre]; trivial)
  have hZpos := twoLawPoweredSum_pos hPp hPs hQpos
  have hω0 : ∀ α T (p : G.Production T), 0 ≤ G.geometricMixtureWeights P Q α T p := fun α T p =>
    geometricMixtureWeights_nonneg P α (hQpos T p).le
  have hωpos : ∀ α T (p : G.Production T), 0 < G.geometricMixtureWeights P Q α T p := fun α T p
      => by
    rw [geometricMixtureWeights_apply, if_pos (hPpos T p)]
    exact mul_pos (Real.rpow_pos_of_pos (hPpos T p) _) (Real.rpow_pos_of_pos (hQpos T p) _)
  have hpartZ : ∀ α R, treeTotal (G.geometricMixtureWeights P Q α) R
      = G.twoLawPoweredSum P Q α R := fun α R => by
    rw [treeTotal_eq_sizeTransform _ (hω0 α)]
    exact sizeTransform_geometricMixtureWeights hPp.1 hQpos α R
  have hrows := namedRows_geometricMixtureWeights hPp.1 hQpos
  have hsize : ∀ R, sizeTotal (G.geometricMixtureWeights P Q α) R ≠ ⊤ := by
    rcases lt_or_ge 1 α with h1 | h1
    · obtain ⟨α', hα', θ, hθ0, hθ1, hmix⟩ := exists_mix_of_mem_interior hα h1.ne
      obtain ⟨y, hy, hyfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hPp hPs
      intro R
      rw [← hmix]
      refine sizeTotal_geometricMixtureWeights_ne_top_of_mix hPp.1 hQpos hθ0 hθ1 hy
        (hZfin α' hα' R) ?_
      rw [geometricMixtureWeights_one hPp.1]
      exact hyfin R
    rcases lt_or_ge α 0 with h0 | h0
    · obtain ⟨α', hα', θ, hθ0, hθ1, hmix⟩ := exists_mix_of_mem_interior hα h0.ne'
      obtain ⟨y, hy, hyfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hQp hQs
      have hω : G.geometricMixtureWeights P Q 0 = Q := by
        rw [geometricMixtureWeights_zero]
        funext T p
        rw [if_pos (hPpos T p)]
      intro R
      rw [← hmix]
      refine sizeTotal_geometricMixtureWeights_ne_top_of_mix hPp.1 hQpos hθ0 hθ1 hy
        (hZfin α' hα' R) ?_
      rw [hω]
      exact hyfin R
    exact sizeTotal_geometricMixtureWeights_ne_top hPp hPs hQp hQs hQpos ⟨h0, h1⟩
  obtain ⟨hpart, hprob, hprop, hpos, hsub, -, hcut⟩ := door hprod (hωpos α) hsize
  rw [hrows] at hprob hprop hpos hsub hcut
  refine ⟨fun R => ⟨hpartZ α R ▸ (hpart R).1, hpartZ α R ▸ (hpart R).2⟩, hprop, hpos,
    hrows α, hasSum_geometricMixtureLaw hPp.1 hQpos (hZpos α s).ne'
      (hpartZ α s ▸ (hpart s).2), fun τ => ?_, hsub,
    fun γ hγ => ⟨isShareVector_lawShares hprod hγ hprop hpos hsub,
      chart_lawShares hprod hγ hprop hpos hsub,
      fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprod hγ hm hc⟩, hcut⟩
  rw [hprob τ, hpartZ, geometricMixtureLaw_apply,
    Derivation.prob_geometricMixtureWeights hPp.1 hQp.1]

/-- **The geometric mixture of two priced laws at a finite endpoint is critical.** On a productive
skeleton, preconditioned at `s`, at two priced rows, let `I` be the set of
orders at which `Z^{(α)}(s)` is finite. At an endpoint of `I` where `Z^{(α)}(s)` is finite the
rows `Q_α` are proper and strictly positive, their mean matrix has radius exactly one, and no share
vector at any positive charge prices to them. -/
theorem geometricMixtureRows_of_mem_frontier (hprod : G.Productive)
    {P Q : G.ProdFun} (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (hpre : G.IsPreconditioned s) {α : ℝ}
    (hαf : α ∈ frontier {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤})
    (hαs : G.twoLawPoweredSum P Q α s ≠ ⊤) :
    G.IsProperLaw (G.geometricMixtureRows P Q α) ∧
    G.IsPositiveLaw (G.geometricMixtureRows P Q α) ∧
    Matrix.realRadius (G.meanMatrix (G.geometricMixtureRows P Q α)) = 1 ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ → ∀ m : G.ProdFun, G.IsShareVector m →
      G.chart γ m ≠ G.geometricMixtureRows P Q α := by
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hZfin : ∀ α, G.twoLawPoweredSum P Q α s ≠ ⊤ → ∀ R, G.twoLawPoweredSum P Q α R ≠ ⊤ :=
    fun α h R => twoLawPoweredSum_ne_top_of_mem_downClosure hPp hPs hPpos hQpos h
      (by rw [← Finset.mem_coe, coe_downClosure_eq_univ_of_isPreconditioned hpre]; trivial)
  have hZpos := twoLawPoweredSum_pos hPp hPs hQpos
  have hω0 : ∀ α T (p : G.Production T), 0 ≤ G.geometricMixtureWeights P Q α T p := fun α T p =>
    geometricMixtureWeights_nonneg P α (hQpos T p).le
  have hωpos : ∀ α T (p : G.Production T), 0 < G.geometricMixtureWeights P Q α T p := fun α T p
      => by
    rw [geometricMixtureWeights_apply, if_pos (hPpos T p)]
    exact mul_pos (Real.rpow_pos_of_pos (hPpos T p) _) (Real.rpow_pos_of_pos (hQpos T p) _)
  have hpartZ : ∀ α R, treeTotal (G.geometricMixtureWeights P Q α) R
      = G.twoLawPoweredSum P Q α R := fun α R => by
    rw [treeTotal_eq_sizeTransform _ (hω0 α)]
    exact sizeTransform_geometricMixtureWeights hPp.1 hQpos α R
  have hrows := namedRows_geometricMixtureWeights hPp.1 hQpos
  have hfin : ∀ R, treeTotal (G.geometricMixtureWeights P Q α) R ≠ ⊤ := fun R => by
    rw [hpartZ]; exact hZfin α hαs R
  have hne : ∀ R, treeTotal (G.geometricMixtureWeights P Q α) R ≠ 0 := fun R => by
    rw [hpartZ]; exact (hZpos α R).ne'
  obtain ⟨hprop, hpos, hmass, -⟩ := normalizable (hω0 α) hfin hne
  rw [hrows] at hprop hpos hmass
  have hnot : ¬ G.IsSubcriticalLaw (G.geometricMixtureRows P Q α) := fun hsub => by
    rw [← hrows] at hsub
    obtain ⟨x, hx, hxfin⟩ :=
      ((sizeTotal_ne_top_tfae hprod (hωpos α) hfin).out 1 2).1 hsub
    exact hαf.2 (mem_interior_of_treeTotal_mul_ne_top hPp.1 hQpos hx (hxfin s))
  refine ⟨hprop, fun R p => hpos R p (hωpos α R p), le_antisymm ?_ ?_,
    fun γ hγ m hm heq => hnot (heq ▸ (ChargedChartBijection.chart_mem hprod hγ hm).2.2)⟩
  · rw [Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one, ENNReal.ofReal_one]
    exact spectralRadius_le_one_of_tsum_ofReal_prob_eq_one hprop hmass
  · exact not_lt.1 fun h => hnot ((Matrix.realRadius_lt_one_iff _).1 h)

/-- **The geometric mixture at a law with zeros, at an interior order above one.** On a skeleton,
at proper subcritical `P` (zeros allowed, for instance the pricing of a mask) and
drawn rows `Q`, let `I` be the set of orders at which `Z^{(α)}(s)` is finite. At every
interior order of `I` above one, `0 < Z^{(α)} < ∞` at every rule `s` reaches through the
productions `P` uses; `Q_α` is proper there and strictly positive on those productions, is the
named law of the mixture weights, and generates the geometric mixture from
`s`, which sums to one; read on the restriction along the support of `P` at `s` it is subcritical
and, at
every positive charge there, the pricing of exactly one share vector. -/
theorem geometricMixtureRows_support_of_mem_interior (s : V) {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : Skeleton.IsDrawnRows G Q)
    {α : ℝ} (hα : α ∈ interior {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}) (h1 : 1 < α) :
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s),
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≠ ⊤) ∧
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s),
      ∑ p : G.Production R, G.geometricMixtureRows P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < P R p → 0 < G.geometricMixtureRows P Q α R p) ∧
    G.namedRows (G.geometricMixtureWeights P Q α) = G.geometricMixtureRows P Q α ∧
    HasSum (G.geometricMixtureLaw P Q α s) 1 ∧
    (∀ τ : G.Derivation s,
      τ.prob (G.geometricMixtureRows P Q α) = G.geometricMixtureLaw P Q α s τ) ∧
    (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsSubcriticalLaw
      (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureRows P Q α)) ∧
    ∀ γ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsShareVector
        ((G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α))) ∧
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).chart γ
        ((G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α))) =
        G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
          (G.geometricMixtureRows P Q α) ∧
      ∀ m : (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsShareVector m →
        (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).chart γ m =
          G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α) →
        m = (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α)) := by
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hZs : G.twoLawPoweredSum P Q α s ≠ ⊤ := interior_subset hα
  obtain ⟨hZ, hpre, hprod', hcpos, -, hrows, hpropK, hposK, -, hrowsG, hsum, hprob⟩ :=
    geometricMixture_support_core s hPp hPs hQpos hZs
  set hs := isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s with hhs
  set ω := G.geometricMixtureWeights P Q α with hωdef
  have hsizeG : sizeTotal ω s ≠ ⊤ := by
    obtain ⟨α', hα', θ, hθ0, hθ1, hmix⟩ := exists_mix_of_mem_interior hα h1.ne
    obtain ⟨y, hy, hyfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hPp hPs
    rw [hωdef, ← hmix]
    refine sizeTotal_geometricMixtureWeights_ne_top_of_mix hPp.1 hQpos hθ0 hθ1 hy hα' ?_
    rw [geometricMixtureWeights_one hPp.1]
    exact hyfin s
  -- a derivation of the restriction is read as a derivation of `G`
  have hsizeK := door_of_start hprod' hpre hcpos (ne_top_of_le_ne_top hsizeG
    (sizeTotal_keptProdFun_le (G.supportMask P) s hs ω (G.keptStart _ s hs)))
  obtain ⟨-, -, -, -, hsubK, -, -⟩ := door hprod' hcpos hsizeK
  rw [hrows] at hsubK
  exact ⟨hZ, hrowsG, namedRows_geometricMixtureWeights hPp.1 hQpos α, hsum, hprob, hsubK,
    fun γ hγ => ⟨isShareVector_lawShares hprod' hγ hpropK hposK hsubK,
      chart_lawShares hprod' hγ hpropK hposK hsubK,
      fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprod' hγ hm hc⟩⟩

/-- **The geometric mixture at a law with zeros, at a finite endpoint, is critical.** On a
skeleton, at proper subcritical `P` (zeros allowed) and drawn rows `Q`,
let `I` be the set of orders at which `Z^{(α)}(s)` is finite. At an endpoint of `I` where
`Z^{(α)}(s)` is finite, `Q_α` is proper on the rules `s` reaches through the productions `P` uses
and strictly positive on those productions, its mean matrix on the restriction along the support
of `P` at `s` has radius exactly one, and no share vector of that skeleton at any positive charge
prices to it. -/
theorem geometricMixtureRows_support_of_mem_frontier (s : V)
    {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hαf : α ∈ frontier {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤})
    (hαs : G.twoLawPoweredSum P Q α s ≠ ⊤) :
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s),
      ∑ p : G.Production R, G.geometricMixtureRows P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < P R p → 0 < G.geometricMixtureRows P Q α R p) ∧
    Matrix.realRadius ((G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).meanMatrix
      (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
        (G.geometricMixtureRows P Q α))) = 1 ∧
    ∀ γ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsPositiveCharge γ →
      ∀ m : (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).IsShareVector m →
        (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)).chart γ m ≠
          G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s)
            (G.geometricMixtureRows P Q α) := by
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨hZ, -, hprod', hcpos, hpart, hrows, hpropK, -, hmassK, hrowsG, -, -⟩ :=
    geometricMixture_support_core s hPp hPs hQpos hαs
  set hs := isMaskProductive_supportMask_of_isSubcriticalLaw hPp hPs s with hhs
  set H := G.restrictToKept (G.supportMask P) s hs with hH
  have hfinK : ∀ R, treeTotal (G.keptProdFun (G.supportMask P) s hs
      (G.geometricMixtureWeights P Q α)) R ≠ ⊤ := fun R => by
    rw [hpart]
    exact (hZ R.1 R.2).2
  have hnot : ¬ H.IsSubcriticalLaw
      (G.keptProdFun (G.supportMask P) s hs (G.geometricMixtureRows P Q α)) := by
    intro hsub
    rw [← hrows] at hsub
    obtain ⟨x, hx, hxfin⟩ :=
      ((sizeTotal_ne_top_tfae hprod' hcpos hfinK).out 1 2).1 hsub
    -- off the support of `P` the scaled weights vanish, so the restriction loses no tree total
    have heq : treeTotal (G := H) (fun T p => x * G.keptProdFun (G.supportMask P) s hs
          (G.geometricMixtureWeights P Q α) T p) (G.keptStart (G.supportMask P) s hs) =
        treeTotal (fun T p => x * G.geometricMixtureWeights P Q α T p) s := by
      refine (TreeSystem.treeTotal_restrictToKept (G.supportMask P) s hs
        (fun T p => ENNReal.ofReal (x * G.geometricMixtureWeights P Q α T p))
        (G.keptStart (G.supportMask P) s hs)).trans ?_
      change _ = TreeSystem.treeTotal
        (fun T p => ENNReal.ofReal (x * G.geometricMixtureWeights P Q α T p)) s
      congr 1
      funext T p
      split_ifs with hp
      · rfl
      · rw [geometricMixtureWeights_of_not_pos Q α fun h => hp ((G.mem_supportMask P p).2 h),
          mul_zero, ENNReal.ofReal_zero]
    refine hαf.2 (mem_interior_of_treeTotal_mul_ne_top hPp.1 hQpos hx ?_)
    rw [← heq]
    exact hxfin (G.keptStart (G.supportMask P) s hs)
  refine ⟨hrowsG, le_antisymm ?_ ?_, fun γ hγ m hm heq =>
    hnot (heq ▸ (ChargedChartBijection.chart_mem hprod' hγ hm).2.2)⟩
  · rw [Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one, ENNReal.ofReal_one]
    exact spectralRadius_le_one_of_tsum_ofReal_prob_eq_one hpropK hmassK
  · exact not_lt.1 fun h => hnot ((Matrix.realRadius_lt_one_iff _).1 h)

end Skeleton

end PricedGrammars
