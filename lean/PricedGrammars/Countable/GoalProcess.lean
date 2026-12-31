/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.Classical.Probability.GaltonWatson.CriticalLinearFractional
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
public import PricedGrammars.Countable.FiniteSkeleton
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement

/-!
# The solved charge as a reciprocal reaching probability

On a productive grammar with at most one reference per production, under a charge floor, the pricing
equation is an equation between probabilities. Fix a scale `c > 0`, at most the charge of every
production without references. Start one individual at a rule `R`; it draws a production `p` with
its normalised share as probability. If `p` references the rule `S`, the individual leaves a random
number of individuals of type `S`, drawn from an offspring law of mean one and variance `2γ_p/c`: a
larger charge gives a larger variance at the same mean. If `p` references no rule, the individual
reaches a *goal* with probability `c/γ_p` and otherwise leaves nothing. The probability that the
tree from `R` ever reaches a goal is then `c/Γ̄(R)`.

The offspring law is the critical linear fractional law (`GaltonWatson.criticalLinearFractional`),
whose generating function is `f_a(s) = 1 − (1 − s)/(1 + a(1 − s))`. Read at the probability
`v = 1 − s` of reaching a goal it is the step `v ↦ v/(1 + a·v)`, i.e. `1/v ↦ 1/v + a`: passing
through a production adds its charge to the reciprocal. A draw by shares averages the probabilities
`v`, so the reciprocal of the result is the harmonic mean of the reciprocals `1/v`.

## Main definitions

* `CountableSkeleton.GoalMark`, `CountableSkeleton.goalChildren`,
  `CountableSkeleton.goalCount`, `CountableSkeleton.goalMarkPMF` — the marks of the process, the
  children of a mark, the law of the number of children of a production and the law of a mark.
* `CountableSkeleton.goalLaw`, `CountableSkeleton.ReachesGoal` — the law of the process and the
  event that the tree from a rule reaches a goal.

## Main results

* `CountableSkeleton.integral_goalCount`, `CountableSkeleton.variance_goalCount` — a production
  with a reference leaves one individual on average, with variance `2γ_p/c`.
* `CountableSkeleton.goalLaw_reachesGoal_eq_div_gfp` — on a countable skeleton with at most one
  reference per production, at a closed share profile, the tree from `R` reaches a goal with
  probability `c` over the greatest fixed point of the charged operator.
* `CountableSkeleton.goalLaw_reachesGoal_eq_div_chargedLfp` — on a productive skeleton with at most
  one reference per production, at a share profile and under a charge floor, that probability is
  `c/Γ̄_m(R)`.
* `Skeleton.goalLaw_reachesGoal_toCountableSkeleton` — the same on a finite productive skeleton at
  a positive charge and a share vector.

## Modeling decisions

* **The process** is the marked branching process of `MarkedGaltonWatson` on the types
  `Option V`: `none` is the goal, `some R` a rule. A mark at a rule is a production with a number
  of children, and the marks are independent at every address; the event is a set of samples of
  that process, not a limit of iterates.
* **The scale.** The charge enters through `γ_p/c` and `c/γ_p`, so the statement holds in every
  unit of charge. The scale is at most the charge of every production without references, so that
  `c/γ_p` is a probability; a production with a reference may have any charge, `0` included, in
  the statement at the greatest fixed point.
* **The greatest fixed point first.** The probabilities of reaching a goal within `n + 1`
  generations are `c` over the iterates of the charged operator from `⊤`
  (`CountableSkeleton.iterate_weightedGenFun_goalChildren`), so the process reads the greatest
  fixed point; the least one is read where the two agree.
* **Finite skeletons** are read through `Skeleton.toCountableSkeleton`, whose shares are `m_p/n_R`.
* **Total definitions.** `CountableSkeleton.goalOrNothing` truncates its probability at one, and
  `CountableSkeleton.goalChildren` copies the whole reference multiset of a production; the
  theorems use neither beyond their hypotheses.

## Scope

* At most one reference per production (`CountableSkeleton.RefsBoundedBy` at `1`). A production
  with several references adds the solved charges of its references, and no process is given for
  that sum: in the process of this module one goal below any of the references is enough, and
  already at `R → ⟨A⟩⟨A⟩` with `A` terminal the two numbers differ, `1/2` against `1/3`
  (`CountableSkeleton.TwoReferenceWitness.goalLaw_reachesGoal_ne_div_chargedLfp`).
* The shares sum to one at every rule: they are the probabilities of the draw.
* Whether the least and the greatest fixed point agree without a charge floor is not treated here.
* The process is a reading of the solved charge; nothing is drawn from it to price a grammar.

## Tags

branching process, linear fractional law, critical, reaching probability, solved charge, greatest
fixed point, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-! ### The branching process of a charge at one reference per production -/

namespace PricedGrammars

namespace CountableSkeleton

open MarkedGaltonWatson

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
/-- **The marks** of the process: at a rule, a production together with a number of children; at
the goal, nothing. -/
def GoalMark : Option V → Type _
  | none => PUnit
  | some R => G.Production R × ℕ

/-- The marks carry the discrete σ-algebra. -/
instance instMeasurableSpaceGoalMark (R : Option V) : MeasurableSpace (G.GoalMark R) := ⊤

/-- The σ-algebra of the marks is discrete. -/
instance instDiscreteMeasurableSpaceGoalMark (R : Option V) :
    DiscreteMeasurableSpace (G.GoalMark R) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- There are countably many marks. -/
instance instCountableGoalMark : ∀ R : Option V, Countable (G.GoalMark R)
  | none => inferInstanceAs (Countable PUnit)
  | some R => inferInstanceAs (Countable (G.Production R × ℕ))

open Classical in
variable (G) in
/-- **The children of a mark**: `k` copies of the reference multiset of a production, `k` goals at a
production without references, none at the goal. -/
def goalChildren : ∀ R : Option V, G.GoalMark R → Option V →₀ ℕ
  | none, _ => 0
  | some R, (p, k) =>
    if G.IsTerminal p then Finsupp.single none k else k • (G.mult R p).mapDomain some

/-- The number of children at a production without references: one with probability
`min(1, q)`, none otherwise. -/
def goalOrNothing (q : ℝ≥0∞) : PMF ℕ :=
  ⟨fun k => if k = 0 then 1 - min 1 q else if k = 1 then min 1 q else 0, by
    refine ENNReal.summable.hasSum_iff.2 ?_
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
      have : 1 < k := by simpa using hk
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega]]
    simp [Finset.sum_range_succ, tsub_add_cancel_of_le (min_le_left 1 q)]⟩

theorem goalOrNothing_apply (q : ℝ≥0∞) (k : ℕ) :
    goalOrNothing q k = if k = 0 then 1 - min 1 q else if k = 1 then min 1 q else 0 := rfl

open Classical in
/-- **The number of children of a production** `p` at the scale `c`: at a production with a
reference the critical linear fractional law at `γ_p/c`; at a production without references one goal
with probability `c/γ_p`, truncated at one, and nothing otherwise. -/
def goalCount (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (p : G.Production R) : PMF ℕ :=
  if G.IsTerminal p then goalOrNothing (c / γ R p)
  else GaltonWatson.criticalLinearFractional (γ R p / c)

theorem goalCount_of_not_isTerminal (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    {p : G.Production R} (hp : ¬ G.IsTerminal p) :
    goalCount c γ p = GaltonWatson.criticalLinearFractional (γ R p / c) := if_neg hp

/-- **A production with a reference leaves one individual on average.** -/
theorem integral_goalCount (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    {p : G.Production R} (hp : ¬ G.IsTerminal p) :
    ∫ k : ℕ, (k : ℝ) ∂(goalCount c γ p).toMeasure = 1 := by
  rw [goalCount_of_not_isTerminal c γ hp, GaltonWatson.integral_criticalLinearFractional]

/-- **The variance of the number of individuals a production with a reference leaves is twice its
charge** in the unit `c`: `2γ_p/c`. -/
theorem variance_goalCount (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    {p : G.Production R} (hp : ¬ G.IsTerminal p) :
    ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) (goalCount c γ p).toMeasure =
      2 * (γ R p / c) := by
  rw [goalCount_of_not_isTerminal c γ hp, GaltonWatson.variance_criticalLinearFractional,
    NNReal.coe_div]

/-- **The law of a mark**: a production drawn by its share, then its number of children. -/
def goalMarkPMF (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) : ∀ R : Option V, PMF (G.GoalMark R)
  | none => PMF.pure PUnit.unit
  | some R => (hm.toPMF R).bind fun p => (goalCount c γ p).map (Prod.mk p)

/-- **The branching process of a charge at the scale `c`**: independent marks at every address. -/
def goalLaw (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) : Measure (Sample G.GoalMark) :=
  markArrayLaw fun R => (goalMarkPMF c γ hm R).toMeasure

variable (G) in
/-- **The tree from the rule `R` reaches a goal**: some node of it is a goal. -/
def ReachesGoal (R : V) : Set (Sample G.GoalMark) :=
  {ω | ∃ u : Address (Option V), IsNode G.goalChildren (some R) ω u ∧ typeAt (some R) u = none}

theorem reachesGoal_eq_compl_avoidsFrom (R : V) :
    G.ReachesGoal R = (AvoidsFrom G.goalChildren {none} 0 (some R))ᶜ := by
  ext ω
  simp only [ReachesGoal, AvoidsFrom, Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall,
    mem_generation, Set.mem_singleton_iff, not_not]
  constructor
  · rintro ⟨u, h, h'⟩
    exact ⟨u.length, Nat.zero_le _, u, ⟨rfl, h⟩, h'⟩
  · rintro ⟨_, _, u, ⟨_, h⟩, h'⟩
    exact ⟨u, h, h'⟩

theorem measurableChildren_goalChildren : MeasurableChildren G.goalChildren :=
  fun _ _ => Measurable.of_discrete

theorem goalMarkPMF_some_apply (c : ℝ≥0) (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m) (R : V)
    (p : G.Production R) (k : ℕ) :
    goalMarkPMF c γ hm (some R) (p, k) = m R p * goalCount c γ p k := by
  classical
  change ((hm.toPMF R).bind fun p => (goalCount c γ p).map (Prod.mk p)) (p, k) = _
  rw [PMF.bind_apply, tsum_eq_single p]
  · rw [IsClosedShareProfile.toPMF_apply, PMF.map_apply, tsum_eq_single k]
    · simp
    · intro j hj
      simp [hj.symm]
  · intro q hq
    rw [PMF.map_apply]
    simp [hq.symm]

/-- **One production of the step.** Where `s` is `0` at the goal and `s(S) + c/x(S) = 1` at every
rule, the generating function of the children of `p` at `s` and `c/γ_x(p)` sum to one, at a
production of at most one reference; at a production that references no rule the scale is at most
the charge. Here the scale `c` is positive. -/
theorem tsum_goalCount_mul_prod_add {c : ℝ≥0} (hc : 0 < c) {γ : ∀ R, G.Production R → ℝ≥0}
    {s : Option V → ℝ≥0∞} {x : V → ℝ≥0∞} (hs0 : s none = 0) (hs : ∀ S, s (some S) + c / x S = 1)
    {R : V} (p : G.Production R) (hp : G.refCount p ≤ 1) (hcp : G.IsTerminal p → c ≤ γ R p) :
    ∑' k, goalCount c γ p k * (G.goalChildren (some R) (p, k)).prod (fun S j => s S ^ j) +
      c / G.prodCharge γ x p = 1 := by
  classical
  by_cases ht : G.IsTerminal p
  · have hγ : 0 < γ R p := hc.trans_le (hcp ht)
    have hq : (c : ℝ≥0∞) / γ R p ≤ 1 := by
      rw [ENNReal.div_le_iff (by exact_mod_cast hγ.ne') ENNReal.coe_ne_top, one_mul]
      exact_mod_cast hcp ht
    have hx : G.prodCharge γ x p = γ R p := by
      rw [prodCharge, show G.mult R p = 0 from ht]; simp
    have hk : ∀ k, (G.goalChildren (some R) (p, k)).prod (fun S j => s S ^ j) = 0 ^ k := fun k => by
      simp only [goalChildren, if_pos ht]
      rw [Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero _), hs0]
    simp_rw [hk, goalCount, if_pos ht]
    rw [tsum_eq_single 0 fun k hk => by simp [hk], hx, goalOrNothing_apply, if_pos rfl,
      min_eq_right hq, pow_zero, mul_one, tsub_add_cancel_of_le hq]
  · obtain ⟨S, hS⟩ : ∃ S, G.mult R p = Finsupp.single S 1 := by
      have h1 : (G.mult R p).degree = 1 := by
        have h0 : (G.mult R p).degree ≠ 0 := fun h => ht ((Finsupp.degree_eq_zero_iff _).1 h)
        have : (G.mult R p).degree ≤ 1 := hp
        omega
      obtain ⟨S, hS⟩ := Finsupp.support_nonempty_iff.2 (show G.mult R p ≠ 0 from ht)
      have h2 : Finsupp.single S 1 ≤ G.mult R p :=
        Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hS))
      have h3 := congrArg Finsupp.degree (tsub_add_cancel_of_le h2)
      rw [map_add, Finsupp.degree_single, h1] at h3
      have h4 := (Finsupp.degree_eq_zero_iff _).1 (Nat.add_eq_right.1 h3)
      exact ⟨S, by simpa [h4] using (tsub_add_cancel_of_le h2).symm⟩
    have hx : G.prodCharge γ x p = γ R p + x S := by
      rw [prodCharge_eq_tsum, hS, tsum_eq_single S fun T hT => by simp [hT.symm]]; simp
    have hk : ∀ k, (G.goalChildren (some R) (p, k)).prod (fun S j => s S ^ j) = s (some S) ^ k :=
      fun k => by
        simp only [goalChildren, if_neg ht, hS, Finsupp.mapDomain_single, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        rw [Finsupp.prod_single_index (h := fun S j => s S ^ j) (pow_zero _)]
    simp_rw [hk, goalCount, if_neg ht]
    rw [hx]
    exact GaltonWatson.tsum_criticalLinearFractional_mul_pow_add hc (hs S)

/-- **One step of the process at a rule.** The tree system reads at a rule the average over its
productions, by share, of the generating function of the children. Here the shares are a closed
share profile. -/
theorem weightedGenFun_goalChildren_some {c : ℝ≥0} {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m) (s : Option V → ℝ≥0∞)
    (R : V) :
    weightedGenFun G.goalChildren (fun R => (goalMarkPMF c γ hm R).toMeasure) 1 s (some R) =
      ∑' p : G.Production R, m R p * ∑' k, goalCount c γ p k *
        (G.goalChildren (some R) (p, k)).prod fun S j => s S ^ j := by
  rw [weightedGenFun_apply, PMF.lintegral_toMeasure, PMF.expect_def]
  refine (ENNReal.tsum_prod (f := fun (p : G.Production R) (k : ℕ) =>
    goalMarkPMF c γ hm (some R) (p, k) * ((1 : ∀ R, G.GoalMark R → ℝ≥0∞) (some R) (p, k) *
      (G.goalChildren (some R) (p, k)).prod fun S j => s S ^ j))).trans ?_
  refine tsum_congr fun p => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [goalMarkPMF_some_apply]
  change m R p * goalCount c γ p k * (1 * _) = _
  rw [one_mul, mul_assoc]

/-- **The iterates of the process are the iterates of the charged operator.** The tree system that
gives the goal the value `0`, iterated `n + 1` times from `1`, is `0` at the goal and
`1 − c/Φ_m^n(⊤)` at the rules. Here the scale `c > 0` is at most the charge of every production that
references no rule, `m` is a closed share profile and every production has at most one reference. -/
theorem iterate_weightedGenFun_goalChildren {c : ℝ≥0} (hc : 0 < c)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hlin : G.RefsBoundedBy 1)
    (hcγ : ∀ R (p : G.Production R), G.IsTerminal p → c ≤ γ R p)
    [DecidablePred (· ∈ ({none} : Set (Option V)))] (n : ℕ) :
    (weightedGenFun G.goalChildren (fun R => (goalMarkPMF c γ hm R).toMeasure)
        fun R _ => if R ∈ ({none} : Set (Option V)) then 0 else 1)^[n + 1] 1 none = 0 ∧
      ∀ R, (weightedGenFun G.goalChildren (fun R => (goalMarkPMF c γ hm R).toMeasure)
        fun R _ => if R ∈ ({none} : Set (Option V)) then 0 else 1)^[n + 1] 1 (some R) +
          c / (G.chargedPhiAtShares γ m)^[n] ⊤ R = 1 := by
  induction n with
  | zero =>
    refine ⟨by rw [zero_add, Function.iterate_one, weightedGenFun_ite_apply,
      if_pos (Set.mem_singleton _)], fun R => ?_⟩
    rw [zero_add, Function.iterate_one, weightedGenFun_ite_apply, if_neg (by simp),
      weightedGenFun_apply]
    simp
  | succ n ih =>
    set s := (weightedGenFun G.goalChildren (fun R => (goalMarkPMF c γ hm R).toMeasure)
        fun R _ => if R ∈ ({none} : Set (Option V)) then 0 else 1)^[n + 1] 1 with hs
    set x := (G.chargedPhiAtShares γ m)^[n] ⊤ with hx
    rw [Function.iterate_succ_apply', ← hs]
    refine ⟨by rw [weightedGenFun_ite_apply, if_pos (Set.mem_singleton _)], fun R => ?_⟩
    rw [Function.iterate_succ_apply', ← hx, weightedGenFun_ite_apply, if_neg (by simp),
      weightedGenFun_goalChildren_some]
    have h2 : (c : ℝ≥0∞) / G.chargedPhiAtShares γ m x R =
        ∑' p, m R p * (c / G.prodCharge γ x p) := by
      change (c : ℝ≥0∞) / (∑' p, m R p / G.prodCharge γ x p)⁻¹ = _
      rw [div_eq_mul_inv, inv_inv, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun p => by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [h2, ← ENNReal.tsum_add, ← hm R]
    refine tsum_congr fun p => ?_
    rw [← mul_add, tsum_goalCount_mul_prod_add hc ih.1 ih.2 p (hlin R p) (hcγ R p), mul_one]

/-- **The greatest fixed point is a reciprocal reaching probability.** On a countable skeleton
with at most one reference in every production, at a closed share profile and a scale `c > 0` at
most the charge of every production without references, the tree from `R` reaches a goal with
probability `c` over the greatest fixed point of the charged operator. -/
theorem goalLaw_reachesGoal_eq_div_gfp [Countable V] {c : ℝ≥0} (hc : 0 < c)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hlin : G.RefsBoundedBy 1)
    (hcγ : ∀ R (p : G.Production R), G.IsTerminal p → c ≤ γ R p) (R : V) :
    goalLaw c γ hm (G.ReachesGoal R) = c / (G.chargedPhiAtShares γ m).gfp R := by
  classical
  set A := weightedGenFun G.goalChildren (fun R => (goalMarkPMF c γ hm R).toMeasure)
    fun R _ => if R ∈ ({none} : Set (Option V)) then 0 else 1 with hA
  have hle : A 1 ≤ 1 := fun S => by
    rw [hA, weightedGenFun_ite_apply]
    split_ifs
    · exact zero_le
    · simp [weightedGenFun_apply]
  have hanti : Antitone fun n => A^[n] 1 := A.monotone.antitone_iterate_of_map_le hle
  have h1 : Tendsto (fun n => A^[n + 1] 1 (some R)) atTop (𝓝 (⨅ n, A^[n] 1 (some R))) :=
    (tendsto_atTop_iInf fun _ _ h => hanti h (some R)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => (c : ℝ≥0∞) / (G.chargedPhiAtShares γ m)^[n] ⊤ R) atTop
      (𝓝 (c / (G.chargedPhiAtShares γ m).gfp R)) :=
    ENNReal.Tendsto.const_div (tendsto_iterate_top_gfp γ m R) (Or.inr ENNReal.coe_ne_top)
  have h3 : (⨅ n, A^[n] 1 (some R)) + c / (G.chargedPhiAtShares γ m).gfp R = 1 := by
    refine tendsto_nhds_unique (h1.add h2) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact ((iterate_weightedGenFun_goalChildren hc hm hlin hcγ n).2 R).symm
  have h4 : goalLaw c γ hm (AvoidsFrom G.goalChildren {none} 0 (some R)) =
      ⨅ n, A^[n] 1 (some R) := by
    rw [goalLaw, measure_avoidsFrom_zero _ measurableChildren_goalChildren, hA]
    congr!
  have : IsProbabilityMeasure (goalLaw c γ hm) := by unfold goalLaw; infer_instance
  rw [reachesGoal_eq_compl_avoidsFrom, prob_compl_eq_one_sub
    (measurableSet_avoidsFrom measurableChildren_goalChildren _ _ _), h4]
  exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
    (h3 ▸ le_self_add)) (by rw [add_comm]; exact h3)).symm

/-- **The solved charge is a reciprocal reaching probability**, at countable size: on a productive
skeleton with at most one reference in every production, at a share profile and under a charge
floor, the tree from `R` reaches a goal with probability `c/Γ̄_m(R)`, for every scale `c > 0` at
most the charge of every production without references. -/
theorem goalLaw_reachesGoal_eq_div_chargedLfp [Countable V] {c : ℝ≥0} (hc : 0 < c)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} (hG : G.Productive)
    (hm : G.IsShareProfile m) (hfl : G.HasChargeFloor γ) (hlin : G.RefsBoundedBy 1)
    (hcγ : ∀ R (p : G.Production R), G.IsTerminal p → c ≤ γ R p) (R : V) :
    goalLaw c γ hm.isClosedShareProfile (G.ReachesGoal R) = c / G.chargedLfp γ m R := by
  rw [goalLaw_reachesGoal_eq_div_gfp hc hm.isClosedShareProfile hlin hcγ,
    gfp_eq_chargedLfp_of_hasChargeFloor hG hm.1 hfl fun R => (hm.2 R).le]

end CountableSkeleton

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The solved charge is a reciprocal reaching probability.** On a finite productive skeleton
with at most one reference in every production, at a positive charge and a share vector, the tree
from `R` reaches a goal with probability `c/Γ̄(R)`, for every scale `c > 0` at most the charge of
every production without references. -/
theorem goalLaw_reachesGoal_toCountableSkeleton {γ m : G.ProdFun} (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (hlin : ∀ R (p : G.Production R), ∑ S, G.mult R p S ≤ 1) {c : ℝ≥0} (hc : 0 < c)
    (hcγ : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → (c : ℝ) ≤ γ R p) (R : V) :
    CountableSkeleton.goalLaw c (G.toCountableCharge γ)
        hm.isShareProfile_toCountableShares.isClosedShareProfile
        (G.toCountableSkeleton.ReachesGoal R) =
      ENNReal.ofReal (c / G.chargedLfp γ m R) := by
  have hx : 0 < G.chargedLfp γ m R := by
    have h := (isSolvedCharge_toCountableSkeleton hG hγ hm.1).pos R
    exact ENNReal.ofReal_pos.1 h
  rw [CountableSkeleton.goalLaw_reachesGoal_eq_div_chargedLfp hc
      (productive_toCountableSkeleton_iff.2 hG) hm.isShareProfile_toCountableShares
      hγ.hasChargeFloor_toCountableCharge, chargedLfp_toCountableSkeleton hG hγ
      hm.1, ENNReal.ofReal_div_of_pos hx, ENNReal.ofReal_coe_nnreal]
  · intro R p
    simpa [CountableSkeleton.refCount, Finsupp.degree_eq_sum] using hlin R p
  · intro R p hp
    have h := hcγ R p fun S => by simpa using DFunLike.congr_fun hp S
    exact (Real.le_toNNReal_iff_coe_le (hγ R p).le).2 h

end Skeleton

end PricedGrammars

end
