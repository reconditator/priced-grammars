/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.CensusTangentBounds
import PricedGrammars.DerivationLaw.Census.ComponentPressureRuleFree
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.Skeleton.FragmentCut

/-!
# The per-node rate of a completed return is a floor for the pressure

A completed return at a rule `R` inside a set of rules is a partial derivation from `R` whose one
hole is at `R` itself, every subtree hanging off its path being complete. Its *per-node rate* is
`ln(u)/ν`, with `u` the product of the rows over its production nodes and `ν` its size, the hanging
subtrees included in both. Splicing the return `k` times into a fixed derivation from `R` gives a
derivation `k ν` nodes longer and `u^k` times as likely, so at every real order `β` the growth rate
of the graded sums from `R` is at least `β` times the per-node rate. Through the components of the
dependency graph this floor reaches the start, and as `β → ∞` it bounds the asymptotic slope from
below; a return turning at the rate `𝒫(1)` therefore closes the order-one gap.

## Main definitions

* `Skeleton.CompletedReturn.perNodeRate` — the per-node rate `ln(u)/ν` of a completed return.
* `Skeleton.heaviestPerNodeRate` — the supremum, in `EReal`, of the per-node rates of the
  completed returns of positive size at the rules of a set.

## Main results

* `Skeleton.mul_perNodeRate_le_pressure` — at strictly positive rows on a productive
  grammar, for every completed return of positive size at `R` and every real `β`, `β` times its
  per-node rate is at most the pressure `𝒫_R(β)`.
* `Skeleton.mul_perNodeRate_le_pressure_of_reach` — the same at a start from which the
  return's rule is reached through its cyclic component;
  `Skeleton.perNodeRate_le_pressure_of_reach` is its reading at order one.
* `Skeleton.perNodeRate_le_asymptoticSlope` — at proper, strictly positive, subcritical rows
  on a productive grammar with a cyclic reach, the per-node rate of every such return
  is at most the asymptotic slope from the start.
* `Skeleton.orderOneGap_nonneg` — the order-one gap is nonnegative there.
* `Skeleton.orderOneGap_eq_zero_of_perNodeRate_eq` — and it vanishes as soon as one
  completed return of positive size at a rule of a reachable cyclic component turns at the rate
  `𝒫(1)`.

## Modeling decisions

* **Pricing coordinates.** The rows are the caller's; nothing here forms or edits a row. The
  per-node rate reads the product of the given rows over the return's production nodes.
* **The size counts every production node** of the return: the nodes on the path and those of the
  complete subtrees hanging off it (`Skeleton.CompletedReturn.size`). The set of rules the
  return stays inside plays no role in the floor; it matters only for which returns a supremum
  ranges over.
* **Junk value.** The per-node rate of the degenerate return of size `0` is `0`; every statement
  here asks for positive size.
* **The heaviest per-node rate is an `EReal` supremum**, `⊥` when the set carries no completed
  return of positive size.
* **The reach** is through a cyclic component `C` containing the return's rule, some rule of which
  lies in the down-closure of the start; the component pressure carries the floor from the rule to
  the start.

## Scope

Only lower bounds are proved: the floor on the pressure, the floor on the asymptotic slope, the
nonnegativity of the gap and its vanishing when a return attains `𝒫(1)`. No upper bound on the
asymptotic slope by per-node rates, no converse (that a zero gap is attained by a return) and no
strict comparison between a component pressure and its heaviest per-node rate is proved here.

## Tags

completed return, per-node rate, pressure, asymptotic slope, order-one gap
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open BlockLift Condensation

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The per-node rate of a completed return**: `ln(u)/ν`, with `u` the product of the rows `Q`
over the return's production nodes (the hanging subtrees included) and `ν` its size (the nodes on
the path and on the hanging subtrees). It is `0` at the degenerate return of size `0`. JUNK VALUE:
`0` where `u = 0`. -/
noncomputable def CompletedReturn.perNodeRate (Q : G.ProdFun) {C : Finset V} {R : V}
    (ρ : G.CompletedReturn C R) : ℝ :=
  Real.log (Fragment.nodeProd Q ρ.toFragment) / ρ.size

/-- **The heaviest per-node rate of a set of rules**: the supremum, in `EReal`, of the per-node
rates of the completed returns of positive size at the rules of `C` inside `C`; `⊥` when there is
none. -/
noncomputable def heaviestPerNodeRate (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) :
    EReal :=
  ⨆ R ∈ C, ⨆ ρ : G.CompletedReturn C R, ⨆ (_ : 0 < ρ.size), (ρ.perNodeRate Q : EReal)

/-- The real inequality behind the floor: for a positive size `ν` per turn, past some number of
turns the exponent of the spliced derivation's likelihood beats any rate below the floor. -/
theorem exists_turns_mul_le {a β r : ℝ} {ν : ℕ} (hν : 0 < ν) (ha : a < β * r) (m : ℕ) (c : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → a * ((k * ν + m : ℕ) : ℝ) ≤ β * (k * (ν * r)) + c := by
  obtain ⟨K, hK⟩ := exists_nat_ge (|a * m - c| / (β * r - a))
  refine ⟨K, fun k hk => ?_⟩
  have hd : 0 < β * r - a := by linarith
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : |a * m - c| ≤ k * (β * r - a) := by
    rw [div_le_iff₀ hd] at hK
    nlinarith
  have h2 : a * m - c ≤ k * ν * (β * r - a) := by
    have h3 : (k : ℝ) * (β * r - a) ≤ k * ν * (β * r - a) := by
      have := mul_nonneg hk0 hd.le
      nlinarith
    linarith [le_abs_self (a * m - c)]
  push_cast
  nlinarith

/-- **The floor at the return's own rule.** At strictly positive rows on a productive grammar,
`β` times the per-node rate of a completed return of positive size at `R` is at most the pressure
`𝒫_R(β)`, at every real order `β`. -/
theorem mul_perNodeRate_le_pressure (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} {R : V} (ρ : G.CompletedReturn C R) (hρ : 0 < ρ.size) (β : ℝ) :
    ((β * ρ.perNodeRate Q : ℝ) : EReal) ≤ G.pressure Q R β := by
  obtain ⟨σ⟩ := G.nonempty_derivation_of_isProductive (hG R)
  have hu : 0 < Fragment.nodeProd Q ρ.toFragment := Fragment.nodeProd_pos hQ _
  have hp : 0 < σ.prob Q := RootConditioning.prob_pos hQ σ
  have hν : (0 : ℝ) < ρ.size := by exact_mod_cast hρ
  rw [pressure_eq]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
  have ha' : a < β * ρ.perNodeRate Q := by exact_mod_cast ha
  refine Frequently.le_expGrowthSup ?_
  obtain ⟨K, hK⟩ := exists_turns_mul_le hρ ha' (DerivationLaw.nodeCount σ)
    (β * Real.log (σ.prob Q))
  rw [frequently_atTop]
  intro N
  set k := max K N
  refine ⟨k * ρ.size + DerivationLaw.nodeCount σ, ?_, ?_⟩
  · have : N ≤ k := le_max_right _ _
    nlinarith
  · set w := ρ.splice^[k] σ
    have hw : DerivationLaw.nodeCount w = k * ρ.size + DerivationLaw.nodeCount σ :=
      CompletedReturn.nodeCount_iterate_splice ρ k σ
    have hwp : w.prob Q = Fragment.nodeProd Q ρ.toFragment ^ k * σ.prob Q :=
      CompletedReturn.prob_iterate_splice Q ρ k σ
    have hwpos : 0 < w.prob Q := by rw [hwp]; positivity
    have hterm : ENNReal.ofReal (w.prob Q) ^ β ≤
        G.strataSum Q R (k * ρ.size + DerivationLaw.nodeCount σ) β := by
      rw [strataSum_eq]
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum w)
      rw [if_pos hw]
    refine le_trans ?_ hterm
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe,
      ENNReal.ofReal_rpow_of_pos hwpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos hwpos]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log (w.prob Q) =
        k * Real.log (Fragment.nodeProd Q ρ.toFragment) + Real.log (σ.prob Q) := by
      rw [hwp, Real.log_mul (by positivity) hp.ne', Real.log_pow]
    have hr : (ρ.size : ℝ) * ρ.perNodeRate Q = Real.log (Fragment.nodeProd Q ρ.toFragment) := by
      rw [CompletedReturn.perNodeRate]
      field_simp
    have := hK k (le_max_left _ _)
    rw [hlog, ← hr]
    linarith

/-- **The floor at a start reaching the component.** At strictly positive rows on a productive
grammar, if `R` lies in a cyclic component some rule of which is in the down-closure of `s`, then
`β` times the per-node rate of every completed return of positive size at `R` is at most `𝒫_s(β)`,
at every real order `β`. -/
theorem mul_perNodeRate_le_pressure_of_reach [DecidableEq V] (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} {C : Finset V} (hC : C ∈ cycComponents G)
    (hreach : ∃ R' ∈ C, R' ∈ Condensation.downClosure G s) {D : Finset V} {R : V} (hR : R ∈ C)
    (ρ : G.CompletedReturn D R) (hρ : 0 < ρ.size) (β : ℝ) :
    ((β * ρ.perNodeRate Q : ℝ) : EReal) ≤ G.pressure Q s β :=
  (mul_perNodeRate_le_pressure hG hQ ρ hρ β).trans
    ((pressure_le_componentPressure Q (C := ⟨C, hC⟩) hR β).trans
      (componentPressure_le_pressure hQ ((absorbing_iff_productive G).2 hG) hreach β))

/-- **The floor at order one.** At strictly positive rows on a productive grammar, the per-node
rate of every completed return of positive size at a rule of a cyclic component reached from `s` is
at most `𝒫_s(1)`. -/
theorem perNodeRate_le_pressure_of_reach [DecidableEq V] (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s : V} {C : Finset V} (hC : C ∈ cycComponents G)
    (hreach : ∃ R' ∈ C, R' ∈ Condensation.downClosure G s) {D : Finset V} {R : V} (hR : R ∈ C)
    (ρ : G.CompletedReturn D R) (hρ : 0 < ρ.size) :
    (ρ.perNodeRate Q : EReal) ≤ G.pressure Q s 1 := by
  simpa using mul_perNodeRate_le_pressure_of_reach hG hQ hC hreach hR ρ hρ 1

section Slope

variable [DecidableEq V]

/-- At proper, strictly positive, subcritical rows with a cyclic reach, the ratio `realPressure β /
β` tends to the asymptotic slope. -/
theorem tendsto_asymptoticSlope_of_isProperLaw
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hcyc : ¬ IsAcyclicBelow G s) :
    Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 (G.asymptoticSlope Q s)) := by
  have : Nonempty ((R : V) × G.Production R) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))
    exact ⟨⟨s, p⟩⟩
  exact tendsto_asymptoticSlope (isDrawnRows_of_laws hQp hQpos hQsub) hcyc

/-- **The asymptotic slope is at least every reachable per-node rate.** At proper, strictly
positive, subcritical rows on a productive grammar with a cyclic reach from `s`, the
per-node rate of every completed return of positive size at a rule of a cyclic component reached
from `s` is at most the asymptotic slope from `s`. -/
theorem perNodeRate_le_asymptoticSlope (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hcyc : ¬ IsAcyclicBelow G s) {C : Finset V} (hC : C ∈ cycComponents G)
    (hreach : ∃ R' ∈ C, R' ∈ Condensation.downClosure G s) {D : Finset V} {R : V} (hR : R ∈ C)
    (ρ : G.CompletedReturn D R) (hρ : 0 < ρ.size) :
    ρ.perNodeRate Q ≤ G.asymptoticSlope Q s := by
  have : Nonempty ((R : V) × G.Production R) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))
    exact ⟨⟨s, p⟩⟩
  have hQ := isDrawnRows_of_laws hQp hQpos hQsub
  refine ge_of_tendsto (tendsto_asymptoticSlope_of_isProperLaw hQp hQpos hQsub hcyc) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [le_div_iff₀ hβ, mul_comm]
  have h := mul_perNodeRate_le_pressure_of_reach hG hQpos hC hreach hR ρ hρ β
  have hne := pressure_ne_top_of_isDrawnRows hQ s β
  rw [realPressure_apply]
  have hbot : G.pressure Q s β ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h
  lift G.pressure Q s β to ℝ using ⟨hne, hbot⟩ with x hx
  exact EReal.coe_le_coe_iff.1 h

/-- **The order-one gap is nonnegative** at proper, strictly positive, subcritical rows with a
cyclic reach. -/
theorem orderOneGap_nonneg {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hcyc : ¬ IsAcyclicBelow G s) : 0 ≤ G.orderOneGap Q s := by
  have : Nonempty ((R : V) × G.Production R) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))
    exact ⟨⟨s, p⟩⟩
  obtain ⟨binf, hlim, hgap, -⟩ := exists_asymptSlope_le_tangentIntercept
    (isDrawnRows_of_laws hQp hQpos hQsub) hcyc
  have := tendsto_nhds_unique hlim
    (tendsto_asymptoticSlope_of_isProperLaw hQp hQpos hQsub hcyc)
  rw [orderOneGap_eq, ← this]
  exact hgap

/-- **A return turning at the rate `𝒫(1)` forces a zero gap.** At proper, strictly positive,
subcritical rows on a productive grammar with a cyclic reach from `s`, if a completed
return of positive size at a rule of a cyclic component reached from `s` has per-node rate equal to
`𝒫_s(1)`, the order-one gap is `0`. -/
theorem orderOneGap_eq_zero_of_perNodeRate_eq (hG : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hcyc : ¬ IsAcyclicBelow G s) {C : Finset V}
    (hC : C ∈ cycComponents G) (hreach : ∃ R' ∈ C, R' ∈ Condensation.downClosure G s) {D : Finset V}
        {R : V}
    (hR : R ∈ C) (ρ : G.CompletedReturn D R) (hρ : 0 < ρ.size)
    (heq : (ρ.perNodeRate Q : EReal) = G.pressure Q s 1) : G.orderOneGap Q s = 0 := by
  have h1 := perNodeRate_le_asymptoticSlope hG hQp hQpos hQsub hcyc hC hreach hR ρ hρ
  have h2 := orderOneGap_nonneg hQp hQpos hQsub hcyc
  have hr : G.realPressure Q s 1 = ρ.perNodeRate Q := by
    rw [realPressure_apply, ← heq, EReal.toReal_coe]
  rw [orderOneGap_eq] at h2 ⊢
  linarith

end Slope

end Skeleton

end PricedGrammars
