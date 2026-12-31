/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Sweep.CollisionRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Ramp.BudgetedSweepNodeCount
import PricedGrammars.Sweep.Ramp.SizeCapLogBounds
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.SizeCutDiscovery
import PricedGrammars.Witness.TiedBranchSizeWitness

/-!
# The tie of the two cyclic components on S → ⟨A⟩ | ⟨B⟩: the repeating rule share, linear size
  below the threshold, logarithmic bounds above it

On the tied-branch grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`
(`TiedBranchWitness.skeleton`) take the base at the tie: start row `(π_A, 1 − π_A)` and rows
`(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`, so that the stay of `A` equals the two
stays of `B` together. This module is a witness grammar for the threshold between linear and
logarithmic stage laws of the sweep.

* **The share.** At every size `n ≥ 2` the derivations visiting `B` carry
  `(1 − π_A) a^{n−2} (1 − a)` and `A`'s one derivation of the size carries
  `π_A a^{n−2} (1 − a)`, so that derivation holds exactly the share `π_A` of the size's mass, at
  every size: the base is not spread.
* **Linear size below the threshold.** Every stage law of the sweep agrees with the base within
  every size class, so it keeps that share too: its draws of `A`'s derivations repeat unless the
  stage law spreads over many sizes. This gives two lower bounds on the expected size of the
  stage laws, linear in the count: below the threshold `δ < π_A` at every repeat measure, and at
  every budget at the collision measure.
* **Logarithmic bounds above it.** The base is spread outside `A`'s derivations: a derivation
  visiting `B` of size `k + 2` carries the share `(1 − π_A)/(3·2^k)` of the size. With `A`'s
  derivations as the heavy set, the stage laws are logarithmic at every budget `δ > 0` with
  `π_A·Λ < δ`, `Λ` the repeat measure's gradient bound; at the exact measure (`Λ = 1`) this is
  every `δ > π_A`.

## Main results

### The repeating rule share

* `TiedBranchSize.tie_heavy_share` — at every proper, strictly positive, subcritical base with
  the rows above (`π_A, a ∈ (0, 1)`): the two strata at every `n ≥ 2`, the share identity
  `P(|τ| = n, τ avoids B) = π_A · P(|τ| = n)` at every `n`, and
  `heavyMass P 0 n π_A ≥ π_A` at every `n` with `strataSum P 0 n 1 > 0`.

### Logarithmic bounds above the threshold

* `TiedBranchSize.prob_derivation_two` — at rows `(b/2, b/2, (1 − b)/3 ×3)` at `B`, every
  derivation of `B` of size `k + 1` has likelihood `(b/2)^k (1 − b)/3`.
* `TiedBranchSize.prob_of_visitCount_ne_zero` — a derivation from `S` visiting `B`, of size
  `k + 2`, has likelihood `P(S → ⟨B⟩)·(b/2)^k (1 − b)/3`.
* `TiedBranchSize.tie_heavySpread` — at the tie base, for every `X ≥ 1` some size
  `n ≤ log X/log 2 + 3` has positive mass, `A`'s derivation carries the share `π_A` of it
  (`TiedBranchSize.tie_heavy_share`), and every derivation visiting `B` at most `1/X` of it.
* `TiedBranchSize.tie_sweep_log_upper` — at the tie base, at every ratio cap, tolerance `η > 0`,
  repeat measure with gradient bound at most `Λ` and budget `δ > 0` with `π_A·Λ < δ`: the least
  strength, relative entropy and expected size of every stage law used by the draws below `n` are at
  most `C₀ ln n` on every slack clock for all large `n`, `C₀` chosen before the clock.
* `TiedBranchSize.tie_sweep_exact_log_of_lt` — at the tie base, at the size-bound cap and the exact
  measure, for every `δ > π_A` and `η > 0`: one `C > 0`, chosen before the clock, with expected size
  at most `C ln n` for every stage law used by the draws below `n`, on every slack clock for all
  large `n`.

### Linear size below the threshold

* The linear floor over the collision measure, `CappedRamp.IsBudgetedSweep.collision_size_floor` (at
  a budget `δ > 0` on a slack clock, if every stage law has expected size at least `1` and at every
  size a heavy outcome, holding the share `θ` of the size, then its expected size is at least
  `θ² N_{j+1} / (192 δ)`, at every stage `j`), is in
  `PricedGrammars.Sweep.Ramp.BudgetedSweepNodeCount`; it is read here.
* `TiedBranchSize.tie_visit_share`, `TiedBranchSize.tie_member_visit_le`,
  `TiedBranchSize.tie_noVisit_count`, `TiedBranchSize.tie_member_heavy` — on the tied-branch
  grammar at the tie base: the `B`-visiting derivations take the share `1 − π_A` of every size;
  every member of the size family (any truncation) puts mass at most `1 − π_A` on them; at most
  `K` derivations avoid `B` below size `K`; and `A`'s derivation of size `n` gives every member
  collision mass at least `(π_A q_n)²` at `n`.
* `TiedBranchSize.tie_sweep_linear` — at the tie, for every `0 < δ < π_A` there is `c > 0`
  such that, at every ratio cap and repeat measure, tolerance `η > 0`, row `a ∈ (0, 1)` and
  slack clock, the law of the draw of index `n` has expected size at least `c·n` for all large `n`.
* `TiedBranchSize.tie_sweep_collision` — at the tie, at the collision measure, one `c′ > 0` such
  that at every ratio cap, budget `δ > 0`, tolerance `η > 0` and slack clock, stage `j`'s law
  has expected size at least `c′ π_A² N_{j+1} / δ`, at every stage `j`.

## Modeling decisions

* **The skeleton** is `TiedBranchWitness.skeleton` (`S = 0`, `A = 1`, `B = 2`, productions
  numbered in the order written). **Sizes are node counts:** `|τ|` is
  `DerivationLaw.nodeCount`, the start node included, so the attainable sizes from `S` are
  `n ≥ 2` and `A`'s derivations have sizes `k + 2` (`TiedBranchSize.aDeriv`).
* **`A`'s one derivation of a size** is read as the derivations never visiting `B`
  (`visitCount 2 = 0`), which is `TiedBranchSize.aDeriv (n − 2)`; these form the heavy set.
* **The sweep through its contract.** The stage laws are read only through
  `CappedRamp.IsBudgetedSweep` (`Skeleton.ratioCap_isBudgetedSweep_of_derivations`):
  membership in the truncated size family, the run totals at a positive strength, the stage
  readings. The linear floor runs at every repeat measure: from some stage on every strength is
  positive (`CappedRamp.IsBudgetedSweep.eventually_stageStrength_pos`), so each stage's own
  draws discover at least `(1 − δ)m` outcomes, of which at most `(1 − π)m` in expectation lie in
  `B`, and the rest are `A`'s derivations, one per size. Its generic inputs are
  `ClassInvariantLaw.IsMember.measure_size_inter_eq` (a member of the size family keeps the
  base's share of a set within every size), `RepeatPenalty.expectedDistinct_single_le_measure_add`
  (the expected distinct count of `m` draws) and
  `CappedRamp.IsBudgetedSweep.eventually_linear_le_lintegral_size` (the generic linear floor).
* **Through the heavy-spread theorems.** The logarithmic bounds are
  `Skeleton.ratioCap_sweep_log_upper_of_heavySpread` at the heavy set above with share
  `π_A`, the spread size read at `n ≤ log X/log 2 + 3`; the base facts are those of
  `Skeleton.ramp_sweep_base_facts`, the grammar having a cyclic component reachable. Every
  budget above the threshold is covered, `δ ≥ 1` included.
* **Expected sizes in `[0, ∞]`.** The expected size is the lower integral of the node count; a
  stage law of infinite expected size satisfies every lower bound.
* **Laws named, not built.** Nothing here edits a probability: the base is named by its rows,
  which are pricing outputs (every proper, strictly positive, subcritical row assignment is the
  output of a priced grammar), and its law `Pm` is the derivation law of these rows from `S`; the
  stage laws are those of `CappedRamp.stageLaws`, named by their extremal property.

## Scope

* One hand-built grammar at the tie (`b = a`: equal stays at `B`, equal exits at `B`; the start row
  and `a ∈ (0, 1)` free), a witness grammar; nothing is claimed for `a ≠ b`. The generic floors in
  `CappedRamp.IsBudgetedSweep` carry their hypotheses as stated, and the general logarithmic
  theorems are in `SizeCapLogBounds`.
* The knife edge `π_A·Λ = δ` is not covered here: the upper-bound argument of this module charges
  every draw of `A`'s derivations as a repeat, which leaves no margin at `δ = π_A`, and the linear
  floor needs `δ < π_A`. `TiedBranchEdgeWitness` proves the logarithmic cost at `δ = π_A` at the
  exact measure.
* The constants (`(π − δ)²/16`, `1/192` and those of the logarithmic bounds) are explicit and
  crude; no sharpness is claimed.
* The linear floor and the logarithmic bounds hold for all large counts, with a threshold
  depending on the base, the clock and the sweep; the collision floor holds at every stage.

## Tags

witness, sweep, repeat budget, tie, heavy derivation, heavy mass, within-size share, one
derivation per size, spread outside a heavy set, linear size, logarithmic size, collision
measure, threshold
-/

@[expose] public section
section HeavyShare

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw

/-- **At the tie, `A`'s one derivation of each size holds the share `π_A` of the size.** On the
tied-branch grammar, at a proper, strictly positive, subcritical base with rows `(π_A, 1 − π_A)` at
`S`, `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`: the sizes `n ≥ 2` visiting `B` carry
`(1 − π_A) a^{n−2} (1 − a)` and those avoiding it `π_A a^{n−2} (1 − a)`; at every size the
derivations avoiding `B` carry `π_A` times the size's mass; and the heavy mass at threshold `π_A` is
at least `π_A` at every size of positive mass. -/
theorem tie_heavy_share {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0) :
    (∀ n : ℕ, 2 ≤ n →
      (Pm : Measure (skeleton.Derivation 0))
          {τ | nodeCount τ = n ∧ 0 < τ.visitCount 2} =
        ENNReal.ofReal ((1 - πA) * (a ^ (n - 2) * (1 - a))) ∧
      (Pm : Measure (skeleton.Derivation 0))
          {τ | nodeCount τ = n ∧ τ.visitCount 2 = 0} =
        ENNReal.ofReal (πA * (a ^ (n - 2) * (1 - a)))) ∧
    (∀ n : ℕ,
      (Pm : Measure (skeleton.Derivation 0))
          {τ | nodeCount τ = n ∧ τ.visitCount 2 = 0} =
        ENNReal.ofReal πA *
          (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n}) ∧
    ∀ n : ℕ, 0 < skeleton.strataSum P 0 n 1 →
      ENNReal.ofReal πA ≤ skeleton.heavyMass P 0 n πA := by
  have hone : P 0 toOne = πA := by rw [hS]; rfl
  have htwo : P 0 toTwo = 1 - πA := by rw [hS]; rfl
  have hset : ∀ k, {τ : skeleton.Derivation 0 | nodeCount τ = k + 2 ∧ τ.visitCount 2 = 0} =
      {aDeriv k} := fun k => by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [(two_le_nodeCount_and_eq_aDeriv τ).2 h2, h1]
      rfl
    · rintro rfl
      exact ⟨nodeCount_aDeriv k, visitCount_aDeriv k⟩
  have hstrata : ∀ k,
      (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = k + 2 ∧ 0 < τ.visitCount 2} =
        ENNReal.ofReal ((1 - πA) * (a ^ k * (1 - a))) ∧
      (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = k + 2 ∧ τ.visitCount 2 = 0} =
        ENNReal.ofReal (πA * (a ^ k * (1 - a))) := fun k => by
    obtain ⟨h1, h2⟩ := measure_visits_eq ha0 ha0 hPp hPpos hPsub hA hB Pm hPm k
    rw [hset, h2, h1, hone, htwo]
    exact ⟨rfl, rfl⟩
  have hc : ∀ k : ℕ, 0 < a ^ k * (1 - a) := fun k => by
    have := sub_pos.2 ha1
    positivity
  have htotal : ∀ k, (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = k + 2} =
      ENNReal.ofReal (a ^ k * (1 - a)) := fun k => by
    have hsplit : {τ : skeleton.Derivation 0 | nodeCount τ = k + 2} =
        {τ | nodeCount τ = k + 2 ∧ 0 < τ.visitCount 2} ∪
          {τ | nodeCount τ = k + 2 ∧ τ.visitCount 2 = 0} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        rcases Nat.eq_zero_or_pos (τ.visitCount 2) with hv | hv
        · exact Or.inr ⟨h, hv⟩
        · exact Or.inl ⟨h, hv⟩
      · rintro (h | h) <;> exact h.1
    have hdisj : Disjoint {τ : skeleton.Derivation 0 | nodeCount τ = k + 2 ∧ 0 < τ.visitCount 2}
        {τ | nodeCount τ = k + 2 ∧ τ.visitCount 2 = 0} :=
      Set.disjoint_left.2 fun τ h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        omega
    rw [hsplit, measure_union hdisj (by rw [hset]; exact measurableSet_singleton _),
      (hstrata k).1, (hstrata k).2, ← ENNReal.ofReal_add
        (mul_nonneg (sub_pos.2 hπ1).le (hc k).le) (mul_nonneg hπ0.le (hc k).le)]
    congr 1
    ring
  have hempty : ∀ n < 2, {τ : skeleton.Derivation 0 | nodeCount τ = n} = ∅ := fun n hn =>
    Set.eq_empty_of_forall_notMem fun τ h => by
      have := (two_le_nodeCount_and_eq_aDeriv τ).1
      simp only [Set.mem_ofPred_eq] at h
      omega
  refine ⟨fun n hn => ?_, fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simpa only [Nat.add_sub_cancel] using hstrata k
  · by_cases hn : n < 2
    · have hsub : {τ : skeleton.Derivation 0 | nodeCount τ = n ∧ τ.visitCount 2 = 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun τ h => by
          have := (two_le_nodeCount_and_eq_aDeriv τ).1
          simp only [Set.mem_ofPred_eq] at h
          omega
      rw [hsub, hempty n hn, measure_empty, mul_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [(hstrata k).2, htotal k, ← ENNReal.ofReal_mul hπ0.le]
  · have hp : skeleton.strataSum P 0 n 1 =
        (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n} := by
      rw [hPm, SizeEquipartition.derivationMeasure_nodeCount_eq hPp hPsub 0 n]
    by_cases hn2 : n < 2
    · rw [hp, hempty n hn2, measure_empty] at hn
      exact absurd hn (lt_irrefl 0)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hwithin : skeleton.withinSizeProb P 0 (k + 2) (aDeriv k) = ENNReal.ofReal πA := by
      have hstay : P 1 stayOne = a := by rw [hA]; rfl
      have hexit : P 1 exitOne = 1 - a := by rw [hA]; rfl
      rw [withinSizeProb_eq, hp, htotal k, prob_aDeriv, hone, hstay, hexit,
        ENNReal.ofReal_mul hπ0.le, ENNReal.mul_div_cancel_right
          (ENNReal.ofReal_pos.2 (hc k)).ne' ENNReal.ofReal_ne_top]
    classical
    rw [heavyMass_eq]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (aDeriv k))
    rw [if_pos ⟨nodeCount_aDeriv k, hwithin.ge⟩, hwithin]

end TiedBranchSize

end PricedGrammars

end HeavyShare

section LogarithmicUpper

open MeasureTheory Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw

/-- **Every derivation of `B` has the likelihood of its stays and its stop**: at rows
`(b/2, b/2, (1 − b)/3 ×3)` at `B`, a derivation of `B` in the tied-branch grammar, of size `k + 1`,
has likelihood `(b/2)^k·(1 − b)/3`. -/
theorem prob_derivation_two {b : ℝ} (Q : skeleton.ProdFun)
    (hB : ∀ e : skeleton.Production 2, Q 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
    (σ : skeleton.Derivation 2) :
    σ.prob Q = (b / 2) ^ (nodeCount σ - 1) * ((1 - b) / 3) := by
  induction hn : nodeCount σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases σ with
    | node p ch =>
      rcases cover_two p with hp | hp
      · have hst : ∀ U, U ≠ 2 → skeleton.mult 2 p U = 0 := fun U hU => by
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · rw [mult_stayTwoA, if_neg hU]
          · rw [Finset.mem_singleton.1 hp', mult_stayTwoB, if_neg hU]
        have hst2 : skeleton.mult 2 p 2 = 1 := by
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · rw [mult_stayTwoA, if_pos rfl]
          · rw [Finset.mem_singleton.1 hp', mult_stayTwoB, if_pos rfl]
        have hQp : Q 2 p = b / 2 := by
          rw [hB, if_pos]
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · decide
          · rw [Finset.mem_singleton.1 hp']; decide
        rw [node_eq_singleChildDeriv (S := 2) p hst hst2 ch] at hn ⊢
        rw [nodeCount_singleChildDeriv _ _ hst2] at hn
        have h1 := one_le_nodeCount (ch 2 ⟨0, by omega⟩)
        rw [prob_singleChildDeriv _ _ _ hst2, ih _ (by omega) _ rfl, hQp,
          show n - 1 = (nodeCount (ch 2 ⟨0, by omega⟩) - 1) + 1 by omega, pow_succ]
        ring
      · have hex : ∀ U, skeleton.mult 2 p U = 0 := fun U => by
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · exact mult_exitTwoA U
          rcases Finset.mem_insert.1 hp' with rfl | hp''
          · exact mult_exitTwoB U
          · rw [Finset.mem_singleton.1 hp'']; exact mult_exitTwoC U
        have hQp : Q 2 p = (1 - b) / 3 := by
          rw [hB, if_neg]
          rcases Finset.mem_insert.1 hp with rfl | hp'
          · decide
          rcases Finset.mem_insert.1 hp' with rfl | hp''
          · decide
          · rw [Finset.mem_singleton.1 hp'']; decide
        rw [node_eq_childlessDeriv p hex ch] at hn ⊢
        rw [nodeCount_childlessDeriv] at hn
        subst hn
        rw [prob_childlessDeriv, hQp]
        simp

/-- **A derivation from `S` in the tied-branch grammar visiting `B` has likelihood
`P(S → ⟨B⟩)·(b/2)^k·(1 − b)/3`**, `k + 2` its size, at rows `(b/2, b/2, (1 − b)/3 ×3)` at `B`. -/
theorem prob_of_visitCount_ne_zero {b : ℝ} (Q : skeleton.ProdFun)
    (hB : ∀ e : skeleton.Production 2, Q 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
    (τ : skeleton.Derivation 0) (hτ : τ.visitCount 2 ≠ 0) :
    τ.prob Q = Q 0 toTwo * ((b / 2) ^ (nodeCount τ - 2) * ((1 - b) / 3)) := by
  cases τ with
  | node p ch =>
    have hp : p = toOne ∨ p = toTwo := by
      have : p.val < 2 := p.isLt
      rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hp with rfl | rfl
    · exfalso
      apply hτ
      rw [node_eq_singleChildDeriv (S := 1) toOne (fun _ hU => toOne_ne hU)
        (by rw [mult_toOne]; rfl) ch]
      set σ := ch 1 ⟨0, by decide⟩
      have he : singleChildDeriv toOne (fun _ hU => toOne_ne hU) σ = aDeriv (nodeCount σ - 1) :=
        congrArg (singleChildDeriv toOne _) (eq_chainOne σ)
      rw [he]
      exact visitCount_aDeriv _
    · rw [node_eq_singleChildDeriv (S := 2) toTwo (fun _ hU => toTwo_ne hU)
        (by rw [mult_toTwo]; rfl) ch]
      set ρ := ch 2 ⟨0, by decide⟩
      have h1 := one_le_nodeCount ρ
      rw [prob_singleChildDeriv _ _ _ (by rw [mult_toTwo]; rfl), prob_derivation_two Q hB ρ,
        nodeCount_singleChildDeriv _ _ (by rw [mult_toTwo]; rfl),
        show 1 + nodeCount ρ - 2 = nodeCount ρ - 1 by omega]

/-- **At the tie the base is spread outside `A`'s derivations.** At a proper, strictly positive,
subcritical base with rows `(π_A, 1 − π_A)` at `S`, `(a, 1 − a)` at `A` and
`(a/2, a/2, (1 − a)/3 ×3)` at `B` (`π_A, a ∈ (0, 1)`): for every `X ≥ 1` there is on the tied-branch
grammar a size `n ≤ log X/log 2 + 3` of positive mass, of which the derivations avoiding `B` carry
at most the share `π_A` and every derivation visiting `B` carries at most `1/X` of it. -/
theorem tie_heavySpread {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    (X : ℝ) (hX : 1 ≤ X) :
    ∃ n : ℕ, (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (skeleton.Derivation 0))
          (nodeCount ⁻¹' {n} ∩ {τ | τ.visitCount 2 = 0}) ≤
        ENNReal.ofReal πA * (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n}) ∧
      (∀ τ, nodeCount τ = n → τ ∉ {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0} →
        ENNReal.ofReal X * (Pm : Measure (skeleton.Derivation 0)) {τ} ≤
          (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ 1 / Real.log 2 * Real.log X + 3 := by
  obtain ⟨-, hshare, -⟩ := tie_heavy_share hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
  set k : ℕ := ⌈Real.log X / Real.log 2⌉₊ with hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hc : 0 < a ^ k * (1 - a) := by have := sub_pos.2 ha1; positivity
  -- the mass of the size
  have hclass : (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {k + 2}) =
      ENNReal.ofReal (a ^ k * (1 - a)) := by
    have h1 := hshare (k + 2)
    obtain ⟨-, h2⟩ := (tie_heavy_share hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm).1 (k + 2)
      (by omega)
    rw [h2, Nat.add_sub_cancel, ENNReal.ofReal_mul hπ0.le] at h1
    exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hπ0).ne' ENNReal.ofReal_ne_top).1
      h1).symm
  have hXk : X ≤ 2 ^ k := by
    have h1 : Real.log X / Real.log 2 ≤ k := Nat.le_ceil _
    have h2 : Real.log X ≤ k * Real.log 2 := by
      rw [div_le_iff₀ hl2] at h1
      exact h1
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow]
    exact h2
  refine ⟨k + 2, by rw [hclass]; exact (ENNReal.ofReal_pos.2 hc).ne', ?_, fun τ hτ hτH => ?_, ?_⟩
  · exact (hshare (k + 2)).le
  · have hv : τ.visitCount 2 ≠ 0 := hτH
    rw [hPm, RootConditioning.derivationMeasure_singleton skeleton hPp hPsub,
      prob_of_visitCount_ne_zero P hB τ hv, hτ, Nat.add_sub_cancel, ← hPm, hclass,
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hto : P 0 toTwo = 1 - πA := by rw [hS]; rfl
    rw [hto, div_pow]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hak : 0 ≤ a ^ k := by positivity
    have h1a : 0 ≤ 1 - a := by linarith
    rw [show X * ((1 - πA) * (a ^ k / 2 ^ k * ((1 - a) / 3))) =
      (X / 2 ^ k) * ((1 - πA) / 3) * (a ^ k * (1 - a)) by field_simp]
    have hX2 : X / 2 ^ k ≤ 1 := (div_le_one h2k).2 hXk
    have hπ3 : (1 - πA) / 3 ≤ 1 := by linarith
    have hX0 : 0 ≤ X / 2 ^ k := by positivity
    calc X / 2 ^ k * ((1 - πA) / 3) * (a ^ k * (1 - a)) ≤ 1 * 1 * (a ^ k * (1 - a)) := by
          gcongr
      _ = a ^ k * (1 - a) := by ring
  · have h1 : (k : ℝ) ≤ Real.log X / Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    rw [one_div_mul_eq_div]
    linarith

/-- **At the tie, logarithmic bounds above the threshold.** On the tied-branch grammar at the tie
base (start row `(π_A, 1 − π_A)`, rows `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`,
`π_A, a ∈ (0, 1)`), at every ratio cap `C`, every tolerance `η > 0`, every repeat measure whose
gradient bound is at most `Λ` at every history and stage, and every budget `δ > 0` with `π_A·Λ < δ`:
there is `C₀ > 0`, chosen before the clock, such that on every slack clock, for all large `n`, every
stage law of the sweep at `C` used by the draws below `n` has least strength at its frontier,
relative entropy from the base and expected size at most `C₀ ln n`. Here `P` is proper, strictly
positive and subcritical. -/
theorem tie_sweep_log_upper (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    (R : RepeatMeasure (skeleton.Derivation 0)) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : Occupancy.DrawFamily (skeleton.Derivation 0) ι) (m : ℕ),
      R.bound F m ≤ Λ)
    {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {δ : ℝ} (hδ : 0 < δ) (hπΛ : πA * Λ < δ) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm nodeCount
            (CappedRamp.truncationLevel C Pm nodeCount R δ η
              (StageClock.earlierStages N (CappedRamp.stageLaws C Pm nodeCount R δ η N)
                (StageClock.stageOf N i))
              (StageClock.stageDrawCount N (N (StageClock.stageOf N i + 1))
                (StageClock.stageOf N i))) R
            (StageClock.earlierStages N (CappedRamp.stageLaws C Pm nodeCount R δ η N)
              (StageClock.stageOf N i))
            (StageClock.stageDrawCount N (N (StageClock.stageOf N i + 1))
              (StageClock.stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm nodeCount R δ η N (StageClock.stageOf N i) :
              Measure (skeleton.Derivation 0))
            (Pm : Measure (skeleton.Derivation 0)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N (StageClock.stageOf N i) :
              Measure (skeleton.Derivation 0)) ≤
          ENNReal.ofReal (C₀ * Real.log n) :=
  ratioCap_sweep_log_upper_of_heavySpread skeleton_productive hPp hPpos hPsub
    Pm hPm not_isAcyclicBelow_zero C R hΛ hπ0.le
    ⟨1 / Real.log 2, 3, by positivity,
      tie_heavySpread hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm⟩ hδ hπΛ hη

/-- **At the tie, at the exact measure, the expected size is at most logarithmic strictly above
`π_A`.** On the tied-branch grammar at a proper, strictly positive, subcritical base with start row
`(π_A, 1 − π_A)` and rows `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`, at the
size-bound cap `CappedRamp.RatioCap.size` and the exact measure `Ramp.exactMeasure`: for every
budget `δ > π_A` and every `η > 0` there is `C > 0`, chosen before the clock, such that on every
slack clock, for all large `n`, every stage law used by the draws below `n` has expected size at
most `C ln n`. -/
theorem tie_sweep_exact_log_of_lt :
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
        skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      ∀ δ : ℝ, πA < δ → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∀ᶠ n : ℕ in atTop, ∀ i < n,
          ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
              ∂(CappedRamp.stageLaws CappedRamp.RatioCap.size
                  Pm nodeCount Ramp.exactMeasure δ η N
                (StageClock.stageOf N i) : Measure (skeleton.Derivation 0)) ≤
            ENNReal.ofReal (C * Real.log n) := by
  intro πA a hπ0 hπ1 ha0 ha1 P hPp hPpos hPsub hS hA hB Pm hPm δ hδ η hη
  obtain ⟨C₀, hC₀, h⟩ := tie_sweep_log_upper CappedRamp.RatioCap.size
    Ramp.exactMeasure (Λ := 1) (fun F m => (Ramp.bound_exactMeasure F m).le)
    hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm (hπ0.trans hδ) (by linarith) hη
  refine ⟨C₀, hC₀, fun N σ hN => ?_⟩
  filter_upwards [h N σ hN] with n hn i hi
  exact (hn i hi).2.2

end TiedBranchSize

end PricedGrammars

end LogarithmicUpper

section LinearFloor

open MeasureTheory Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

namespace IsBudgetedSweep

open StageClock Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ}
  {R : RepeatMeasure T} {δ η : ℝ} {N : ℕ → ℕ} {law : ℕ → ProbabilityMeasure T}

end IsBudgetedSweep

end CappedRamp

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw ClassInvariantLaw StageClock

/-- **At the tie the derivations visiting `B` take the share `1 − π_A` of every size**, at the base
of `tie_heavy_share`. Here `P` is proper, strictly positive and subcritical, with start row `(π_A, 1
− π_A)`, rows `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`. The numbers `π_A` and `a`
lie strictly between zero and one. -/
theorem tie_visit_share {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    (n : ℕ) :
    (Pm : Measure (skeleton.Derivation 0))
        {τ | nodeCount τ = n ∧ τ ∈ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}} =
      ENNReal.ofReal (1 - πA) * (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n} := by
  have h2 := (tie_heavy_share hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm).2.1 n
  set μ : Measure (skeleton.Derivation 0) := (Pm : Measure (skeleton.Derivation 0))
  have hunion : {τ : skeleton.Derivation 0 | nodeCount τ = n} =
      {τ | nodeCount τ = n ∧ τ ∈ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}} ∪
        {τ | nodeCount τ = n ∧ τ.visitCount 2 = 0} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hdisj : Disjoint
      {τ | nodeCount τ = n ∧ τ ∈ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}}
      {τ : skeleton.Derivation 0 | nodeCount τ = n ∧ τ.visitCount 2 = 0} :=
    Set.disjoint_left.2 fun τ h h' => by
      simp only [Set.mem_ofPred_eq] at h h'
      omega
  have hadd := measure_union hdisj (μ := μ) (Set.to_countable _).measurableSet
  rw [← hunion, h2] at hadd
  have hfin : ENNReal.ofReal πA * μ {τ | nodeCount τ = n} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  rw [ENNReal.eq_sub_of_add_eq hfin hadd.symm, ENNReal.ofReal_sub 1 hπ0.le, ENNReal.ofReal_one,
    ENNReal.sub_mul fun _ _ => measure_ne_top μ _, one_mul]

/-- **Every member of the size family puts mass at most `1 − π_A` on the derivations visiting `B`**,
at the base of `tie_heavy_share`, at every truncation level. Here `P` is proper, strictly positive
and subcritical, `0 < π_A < 1`, the row parameter `a` satisfies `0 < a < 1`, and the member `Q` is a
probability law. -/
theorem tie_member_visit_le {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a)
    (ha1 : a < 1) {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {J : ℕ∞} {Q : Measure (skeleton.Derivation 0)} [IsProbabilityMeasure Q]
    (hQ : ClassInvariantLaw.IsMember (Pm : Measure (skeleton.Derivation 0)) (truncatedSize nodeCount
        J) Q) :
    Q {τ | 0 < τ.visitCount 2} ≤ ENNReal.ofReal (1 - πA) := by
  have hn : ∀ n : ℕ, Q {τ | nodeCount τ = n ∧ τ ∈ {τ : skeleton.Derivation 0 |
      0 < τ.visitCount 2}} ≤ ENNReal.ofReal ((1 - πA) * 1 ^ n) * Q {τ | nodeCount τ = n} :=
    fun n => by
      rw [one_pow, mul_one,
          (ClassInvariantLaw.IsMember.measure_size_inter_eq hQ) _ _
        (tie_visit_share hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm) n]
  have h := ClassInvariantLaw.measure_tail_le Q nodeCount _ (sub_nonneg.2 hπ1.le) zero_le_one
    le_rfl hn 0
  rw [one_pow, mul_one] at h
  refine le_trans (measure_mono fun τ hτ => ?_) h
  exact ⟨hτ, by have := (two_le_nodeCount_and_eq_aDeriv τ).1; omega⟩

/-- **At most `K` derivations of the tied-branch grammar never visiting `B` have size below `K`**:
at most one per size. -/
theorem tie_noVisit_count (K : ℕ) :
    ∑' τ, {τ : skeleton.Derivation 0 | τ ∉ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2} ∧
      nodeCount τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤ K := by
  calc ∑' τ, {τ : skeleton.Derivation 0 | τ ∉ {τ : skeleton.Derivation 0 |
          0 < τ.visitCount 2} ∧ nodeCount τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ
      ≤ ∑' τ, ∑ k ∈ Finset.range K,
          ({aDeriv k} : Set (skeleton.Derivation 0)).indicator (fun _ => (1 : ℝ≥0∞)) τ := by
        refine ENNReal.tsum_le_tsum fun τ => ?_
        by_cases hτ : τ ∈ {τ : skeleton.Derivation 0 | τ ∉ {τ : skeleton.Derivation 0 |
            0 < τ.visitCount 2} ∧ nodeCount τ < K}
        · rw [Set.indicator_of_mem hτ]
          obtain ⟨hv, hlt⟩ := hτ
          have hv0 : τ.visitCount 2 = 0 := by
            simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hv
            exact hv
          have heq := (two_le_nodeCount_and_eq_aDeriv τ).2 hv0
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k =>
            ({aDeriv k} : Set (skeleton.Derivation 0)).indicator (fun _ => (1 : ℝ≥0∞)) τ)
            (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : nodeCount τ - 2 < K)))
          rw [Set.indicator_of_mem (Set.mem_singleton_iff.2 heq)]
        · rw [Set.indicator_of_notMem hτ]
          exact zero_le
    _ = ∑ k ∈ Finset.range K, ∑' τ,
          ({aDeriv k} : Set (skeleton.Derivation 0)).indicator (fun _ => (1 : ℝ≥0∞)) τ :=
        DerivationLaw.tsum_finsetSum _ _
    _ = K := by
        have : ∀ k, ∑' τ, ({aDeriv k} : Set (skeleton.Derivation 0)).indicator
            (fun _ => (1 : ℝ≥0∞)) τ = 1 := fun k => by
          rw [tsum_eq_single (f := fun τ => ({aDeriv k} : Set (skeleton.Derivation 0)).indicator
            (fun _ => (1 : ℝ≥0∞)) τ) (aDeriv k) fun τ hτ =>
              Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hτ) _]
          exact Set.indicator_of_mem (Set.mem_singleton (aDeriv k)) (fun _ => (1 : ℝ≥0∞))
        simp [this]

/-- **`A`'s derivation of each size gives every member of the size family collision mass at least
`(π_A q_n)²` at the size `n`**, at the base of `tie_heavy_share`, at every truncation level (`q_n`
the member's mass of size `n`). Here `P` is proper, strictly positive and subcritical, with start
row `(π_A, 1 − π_A)`, rows `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`. The numbers
`π_A` and `a` lie strictly between zero and one. -/
theorem tie_member_heavy {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {J : ℕ∞} {Q : Measure (skeleton.Derivation 0)}
    (hQ : ClassInvariantLaw.IsMember (Pm : Measure (skeleton.Derivation 0)) (truncatedSize nodeCount
        J) Q)
    (n : ℕ) :
    (ENNReal.ofReal πA * Q (nodeCount ⁻¹' {n})) ^ 2 ≤
      ∑' τ, (nodeCount ⁻¹' {n}).indicator (fun τ => Q {τ} ^ 2) τ := by
  have he := (ClassInvariantLaw.IsMember.measure_size_inter_eq hQ) {τ :
      skeleton.Derivation 0 | τ.visitCount 2 = 0}
    (ENNReal.ofReal πA) (tie_heavy_share hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm).2.1 n
  have hpre : nodeCount ⁻¹' {n} = {τ : skeleton.Derivation 0 | nodeCount τ = n} := rfl
  rw [hpre, ← he]
  by_cases hw : nodeCount (aDeriv (n - 2)) = n
  · have hsub : {τ : skeleton.Derivation 0 | nodeCount τ = n ∧
        τ ∈ {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0}} ⊆ {aDeriv (n - 2)} :=
      fun τ hτ => by
        rw [Set.mem_singleton_iff, (two_le_nodeCount_and_eq_aDeriv τ).2 hτ.2, hτ.1]
    refine (pow_le_pow_left₀ (zero_le) (measure_mono hsub) 2).trans ?_
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (aDeriv (n - 2)))
    rw [Set.indicator_of_mem (show aDeriv (n - 2) ∈ {τ : skeleton.Derivation 0 |
      nodeCount τ = n} from hw)]
  · have hemp : {τ : skeleton.Derivation 0 | nodeCount τ = n ∧
        τ ∈ {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ hτ => hw (by
        have h1 := (two_le_nodeCount_and_eq_aDeriv τ).2 hτ.2
        rw [hτ.1] at h1
        rw [← h1]
        exact hτ.1)
    rw [hemp, measure_empty]
    simp

/-- **At the tie the sweep is linear below the threshold `π_A`, at every repeat measure.** On the
tied-branch grammar with start row `(π_A, 1 − π_A)` and rows `(a, 1 − a)` at `A` and
`(a/2, a/2, (1 − a)/3 ×3)` at `B` (a proper, strictly positive, subcritical base), for every budget
`0 < δ < π_A` there is `c > 0` such that at every ratio cap and repeat measure, every row
`a ∈ (0, 1)`, every tolerance `η > 0` and every slack clock, the law of the draw of index `n` of the
sweep has expected size at least `c·n` for all large `n`. `A`'s one derivation of each size keeps
the share `π_A` of the size in every stage law, so its draws repeat unless the sizes spread. -/
theorem tie_sweep_linear :
    ∀ πA δ : ℝ, 0 < πA → πA < 1 → 0 < δ → δ < πA → ∃ c : ℝ, 0 < c ∧
      ∀ (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
        (R : RepeatMeasure (skeleton.Derivation 0)),
      ∀ a : ℝ, 0 < a → a < 1 →
      ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
        skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
        ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * n) ≤
          ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N n) :
              Measure (skeleton.Derivation 0)) := by
  intro πA δ hπ0 hπ1 hδ hδπ
  refine ⟨(πA - δ) ^ 2 / 16, by have := sub_pos.2 hδπ; positivity, ?_⟩
  intro C R a ha0 ha1 P hPp hPpos hPsub hS hA hB Pm hPm η hη N σ hN
  have hsw := ratioCap_isBudgetedSweep_of_derivations skeleton_productive hPp hPpos hPsub C Pm
    hPm R not_isAcyclicBelow_zero hN hδ hη
  obtain ⟨t, ht, hfin⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hPp hPsub
  have hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * nodeCount τ))
      ∂(Pm : Measure (skeleton.Derivation 0)) ≤ ENNReal.ofReal (∫⁻ τ, ENNReal.ofReal
        (Real.exp (t * nodeCount τ)) ∂(Pm : Measure (skeleton.Derivation 0))).toReal := by
    rw [ENNReal.ofReal_toReal (hPm ▸ hfin 0)]
  obtain ⟨c, d, -, hcount⟩ :=
    tsum_indicator_nodeCount_lt_le_exp hPp hPpos hPsub 0
  refine (hsw.eventually_linear_le_lintegral_size hN ht hM
    hcount hδπ hπ1.le {τ | 0 < τ.visitCount 2}
    (fun j => tie_member_visit_le hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
      (hsw.isMember j)) tie_noVisit_count).mono fun n hn =>
    (ENNReal.ofReal_le_ofReal ?_).trans hn
  gcongr
  linarith

/-- **At the tie the collision measure's sweep is linear at every budget.** On the tied-branch
grammar at a proper, strictly positive, subcritical base with start row `(π_A, 1 − π_A)` and rows
`(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`, at the collision measure and every ratio
cap, for one constant `c′ > 0` that serves every such base and cap: at every budget `δ > 0`, every
tolerance `η > 0` and every slack clock, stage `j`'s law has expected size at least `c′ π_A² N_{j+1}
/ δ`, at every stage. The pairs among a stage's draws of `A`'s derivations alone coincide often
unless the sizes spread. -/
theorem tie_sweep_collision :
    ∃ c' : ℝ, 0 < c' ∧ ∀ C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0),
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
        skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
        ∀ j : ℕ, ENNReal.ofReal (c' * πA ^ 2 * N (j + 1) / δ) ≤
          ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm nodeCount
                (Ramp.collisionMeasure :
                  RepeatMeasure (skeleton.Derivation 0)) δ η N j :
              Measure (skeleton.Derivation 0)) := by
  refine ⟨1 / 192, by norm_num, ?_⟩
  intro C πA a hπ0 hπ1 ha0 ha1 P hPp hPpos hPsub hS hA hB Pm hPm δ hδ η hη N σ hN j
  have hsw := ratioCap_isBudgetedSweep_of_derivations skeleton_productive hPp hPpos hPsub C Pm
    hPm Ramp.collisionMeasure not_isAcyclicBelow_zero hN hδ hη
  exact hsw.collision_size_floor hN hδ hπ0.le
    (fun j n => tie_member_heavy hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
      (hsw.isMember j) n)
    (fun j => one_le_lintegral_nodeCount _) j

end TiedBranchSize

end PricedGrammars

end LinearFloor
