/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Collision.ProgenyTail
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The powered system: its least solution, the orders at least one, and the floor

The powered sum `Y_k(R) = Σ_τ P(τ)^k` totals the `k`-th powers of the likelihoods of the complete
derivations from a rule `R`, under the rows `Q` a priced law assigns. This file settles
the system that sum solves and the two ends of the order axis.

At every nonnegative order the powered operator `Y ↦ (R ↦ Σ_p Q(p|R)^k·Π_S Y(S)^{c_p(S)})` is
monotone, so the iteration from the zero vector increases; its supremum is the powered sum, which
is therefore the *least* solution of the system — every vector the operator returns to itself
dominates it. The bridge that identifies the supremum with the sum is a truncation by the height
of a derivation: the derivations of height at most `n` carry the mass the `n+1`-st iterate at
least reaches, and every derivation is of some finite height.

At an order at least one the sum lies in `(0, 1]` and is exactly one at order one, because the
rows of a priced law are a probability law with no null production and the population founded by
any rule dies out. Below order one the sum may diverge; the floor of the orders at which it does
not is the critical order, which is strictly below one, is `⊥` exactly when every rule reachable
from `R` lies on no cycle, and otherwise is the discovery exponent read as an extended real.

## Main results

* `BatchCollision.iSup_poweredIter_eq_poweredSum` — the iteration of the powered operator from
  zero increases to the powered sum.
* `BatchCollision.poweredSum_le_of_poweredStep_le` — the powered sum is the least solution of the
  powered system.
* `BatchCollision.poweredSum_pos`, `BatchCollision.poweredSum_le_one_of_one_le`,
  `BatchCollision.poweredSum_one_eq_one` — the values at the orders at least one.
* `BatchCollision.poweredSum_ne_top_of_criticalOrder_lt`,
  `BatchCollision.poweredSum_eq_top_of_lt_criticalOrder`,
  `BatchCollision.criticalOrder_lt_one_of_isDrawnRows` — the order axis and its floor.
* `BatchCollision.criticalOrder_eq_bot_iff_isAcyclicBelow`,
  `BatchCollision.zero_le_criticalOrder_of_not_isAcyclicBelow`,
  `BatchCollision.criticalOrder_eq_discoveryExponent` — the two regimes of the floor.
* `PoweredDivergence.one_le_poweredSum` — at drawn rows on a skeleton, the powered
  sum is at least one at every order `β ≤ 1`.
* `PoweredDivergence.poweredSum_eq_top_of_refs`, `PoweredDivergence.poweredSum_eq_top_of_reach`,
  `PoweredDivergence.poweredSum_ne_top_of_mem_downClosure` — at drawn rows on a
  skeleton and an order `β ≥ 0`, an infinite powered sum at a referenced (or reached) rule makes
  it infinite at the referring (or reaching) rule, and a finite sum from `s` is finite on the
  down-closure of `s`.
* `BatchCollision.poweredSum_le_of_poweredStep_eq_of_isDrawnRows`,
  `BatchCollision.iSup_poweredIter_of_isDrawnRows` — at a nonnegative order the powered sum at drawn
  rows is the least solution of the powered system and the limit of its iteration from zero.
* `BatchCollision.poweredSum_pos_of_isDrawnRows`, `BatchCollision.poweredSum_le_one_of_isDrawnRows`,
  `BatchCollision.poweredSum_one_of_isDrawnRows` — the values at the orders at least one.
* `BatchCollision.poweredSum_antitone_of_isDrawnRows`,
  `BatchCollision.poweredSum_ne_top_of_criticalOrder_lt_of_isDrawnRows`,
  `BatchCollision.poweredSum_eq_top_of_lt_criticalOrder_of_isDrawnRows` — the order axis.

## Modeling decisions

* **The law is measured, not changed.** The rows `Q` are drawn rows — the pricing output of a
  priced grammar, or the rows a cut pricing draws on the skeleton — and every object is a function
  of them. A power `P(τ)^k` is a number that is summed; no new law is defined from it.
* **The order is nonnegative where the recursion is used.** The one-step recursion of the powered
  system splits a power over a product, which the extended nonnegative reals allow at a
  nonnegative exponent only (at a negative one a null production would contribute `∞` on one side
  and nothing on the other). Clause by clause the hypothesis appears exactly where the recursion
  does; the statements about the order axis carry no sign hypothesis at all.
* **Truncation by height, not by size.** The iteration from zero is indexed by the number of
  steps, so the natural truncation of the sum is by the height of a derivation tree, the sibling
  `DerivationLaw.height` used by the truncated mass `DerivationLaw.massAt`. The graded
  truncation `GradedMass.derivMassAt` is that object at a real order; that the graded masses of the
  derivations of bounded height increase to the graded mass of all of them is
  `GradedMass.iSup_derivMassAt`, another module's lemma (`GradedMass`), used here.
* **The floor lives in `EReal`.** The critical order is the infimum of the real orders at which
  the sum is finite, `⊥` when every real order is finite. Its identification with the discovery
  exponent — a real number, the infimum of the *nonnegative* such orders — therefore holds
  exactly where the floor is at or above zero, which is where some rule reachable from `R` lies
  on a cycle.

## Scope

The powered system at a nonnegative order, the values at the orders at least one, the order axis and
the two regimes of its floor, at the rows of a priced law on a skeleton. Nothing here proves any
property of the diversity ladder read off these sums, any derivative or cumulant identity, any bound
on the far-end diversity, the convexity or differentiability of the pressure, or any statement about
the counting function whose exponent the discovery exponent is. The identification of the floor with
the discovery exponent is proved only where the floor is at or above zero; where it is `⊥` the
discovery exponent is the infimum of a set whose infimum in `EReal` is not the same object, and no
claim is made about it.

## Tags

powered sum, powered operator, least fixed point, critical order, discovery exponent, floor
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

/-! ### The powered system at the rows of a priced law -/

namespace BatchCollision

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The iterate reaches the height bound**: the derivations of height at most `n` carry no more
than the `n + 1`-st iterate of the powered operator from zero. Here `Q` is proper and the order `k`
is nonnegative. -/
lemma derivMassAt_le_poweredIter (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    {k : ℝ} (hk : 0 ≤ k) (n : ℕ) (R : V) :
    GradedMass.derivMassAt (G.rowsLaw Q hQp) k n R ≤ G.poweredIter Q k (n + 1) R := by
  induction n generalizing R with
  | zero =>
      rw [GradedMass.derivMassAt_zero _ k]
      exact _root_.zero_le
  | succ n ih =>
      rw [GradedMass.derivMassAt_succ _ hk n,
        G.poweredIter_succ Q k (n + 1), G.poweredStep_apply Q k _]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Skeleton.rowsLaw_productionLaw_apply G Q hQp]
      exact mul_le_mul_right (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (ih S) _) _

/-- **The supremum of the iteration from zero is the powered sum**, at every order at least zero, on
a skeleton and at proper rows. -/
theorem iSup_poweredIter_eq_poweredSum (Q : G.ProdFun) (hQp : G.IsProperLaw Q)
    {k : ℝ} (hk : 0 ≤ k) (R : V) :
    ⨆ t : ℕ, G.poweredIter Q k t R = G.poweredSum Q k R := by
  refine le_antisymm (iSup_le fun t => poweredIter_le_of_poweredStep_le Q k
    (le_of_eq (poweredStep_poweredSum Q hQp hk)) t R) ?_
  rw [poweredSum_eq_derivMass Q hQp k R, ← GradedMass.iSup_derivMassAt (G.rowsLaw Q hQp) k R]
  exact iSup_le fun n => (derivMassAt_le_poweredIter Q hQp hk n R).trans
    (le_iSup (fun t : ℕ => G.poweredIter Q k t R) (n + 1))

/-- **The powered sum is the least solution of the powered system**: every vector the powered
operator does not raise dominates it. Here `Q` is proper and the order `k` is nonnegative. -/
theorem poweredSum_le_of_poweredStep_le (Q : G.ProdFun)
    (hQp : G.IsProperLaw Q) {k : ℝ} (hk : 0 ≤ k) {Y : V → ℝ≥0∞}
    (hY : G.poweredStep Q k Y ≤ Y) : G.poweredSum Q k ≤ Y := by
  intro R
  rw [← iSup_poweredIter_eq_poweredSum Q hQp hk R]
  exact iSup_le fun t => poweredIter_le_of_poweredStep_le Q k hY t R

variable [DecidableEq V]

/-! ### The powered sums at the orders at least one -/

/-- **The powered sum is positive at every order**: no derivation is null. Here `Q` is priced
rows. -/
theorem poweredSum_pos {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (k : ℝ) (R : V) :
    0 < G.poweredSum Q k R := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [poweredSum_eq_derivMass Q hQp k R]
  exact LadderVarentropy.derivMass_pos _ (isSubcritical_rowsLaw hQ hQp)
    (weight_rowsLaw_ne_zero hQ hQp) k

/-- **At an order at least one the powered sum is at most one**: no derivation weighs more than one,
and the total of the weights themselves is one. Here `Q` is priced rows. -/
theorem poweredSum_le_one_of_one_le {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {k : ℝ}
    (hk : 1 ≤ k) (R : V) : G.poweredSum Q k R ≤ 1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [poweredSum_eq_derivMass Q hQp k R]
  exact DerivationLaw.derivMass_le_one _ (isSubcritical_rowsLaw hQ hQp) hk R

/-- **At order one the powered sum is one**: the derivation from a rule is finite almost surely.
Here `Q` is priced rows. -/
theorem poweredSum_one_eq_one {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    G.poweredSum Q 1 R = 1 := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [poweredSum_eq_derivMass Q hQp 1 R, DerivationLaw.derivMass_one_eq_mass,
    DerivationLaw.mass_eq_one _ (isSubcritical_rowsLaw hQ hQp)]

/-! ### The order axis and its floor -/

omit [DecidableEq V] in
/-- **Strictly above the floor the powered sum is finite.** Here `Q` is proper. -/
theorem poweredSum_ne_top_of_criticalOrder_lt {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) {k : ℝ} {R : V}
    (h : G.criticalOrder Q R < (k : EReal)) : G.poweredSum Q k R ≠ ⊤ := by
  rw [poweredSum_eq_derivMass Q hQp k R]
  exact DerivationLaw.derivMass_ne_top_of_criticalOrder_lt _
    (by rwa [criticalOrder_eq_criticalOrder_rowsLaw Q hQp R] at h)

omit [DecidableEq V] in
/-- **Strictly below the floor the powered sum is infinite.** Here `Q` is proper. -/
theorem poweredSum_eq_top_of_lt_criticalOrder (Q : G.ProdFun) (hQp : G.IsProperLaw Q) {k : ℝ}
    {R : V} (h : (k : EReal) < G.criticalOrder Q R) : G.poweredSum Q k R = ⊤ := by
  rw [poweredSum_eq_derivMass Q hQp k R]
  exact DerivationLaw.derivMass_eq_top_of_lt_criticalOrder _
    (by rwa [criticalOrder_eq_criticalOrder_rowsLaw Q hQp R] at h)

/-- **The floor is strictly below one**, at the rows of a priced law on a skeleton: those rows are
strictly positive, proper and subcritical. -/
theorem criticalOrder_lt_one_of_isDrawnRows {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (R : V) : G.criticalOrder Q R < 1 := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [criticalOrder_eq_criticalOrder_rowsLaw Q hQp R, SizeMoment.rowsLaw_eq_lawOf Q hQp]
  exact DerivationLaw.criticalOrder_lt_one_of_pos G Q (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (fun R => hQp.2 R) (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) R

/-- **The floor is `⊥` exactly when no rule reachable from the rule lies on a cycle.** Here `Q` is
drawn rows. -/
theorem criticalOrder_eq_bot_iff_isAcyclicBelow {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (R : V) :
    G.criticalOrder Q R = ⊥ ↔ Condensation.IsAcyclicBelow G R := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [criticalOrder_eq_criticalOrder_rowsLaw Q hQp R, SizeMoment.rowsLaw_eq_lawOf Q hQp,
    DerivationLaw.criticalOrder_eq_bot_iff_acyclicBelow_of_pos G Q
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (fun R => hQp.2 R)
      (by rw [← SizeMoment.rowsLaw_eq_lawOf Q hQp]; exact isSubcritical_rowsLaw hQ hQp) R,
    Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R]

/-- **Where a cycle is reachable the floor is at or above zero.** Here `Q` is drawn rows. -/
theorem zero_le_criticalOrder_of_not_isAcyclicBelow {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {R : V} (h : ¬ Condensation.IsAcyclicBelow G R) :
    (0 : EReal) ≤ G.criticalOrder Q R := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [criticalOrder_eq_criticalOrder_rowsLaw Q hQp R, SizeMoment.rowsLaw_eq_lawOf Q hQp,
    DerivationLaw.zero_le_criticalOrder_iff_not_acyclicBelow_of_pos G Q
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (fun R => hQp.2 R)
      (by rw [← SizeMoment.rowsLaw_eq_lawOf Q hQp]; exact isSubcritical_rowsLaw hQ hQp) R]
  rwa [← Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R]

/-- The infimum in the extended reals of the image of a nonempty set of reals bounded below is
the image of its infimum. -/
private theorem sInf_coe_image_eq {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    sInf ((fun k : ℝ => (k : EReal)) '' A) = ((sInf A : ℝ) : EReal) := by
  refine IsGLB.sInf_eq ⟨?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩
    change ((sInf A : ℝ) : EReal) ≤ ((a : ℝ) : EReal)
    exact_mod_cast csInf_le hbdd ha
  · rintro b hb
    induction b using EReal.rec with
    | bot => exact bot_le
    | coe r =>
        have hr : r ∈ lowerBounds A := by
          intro a ha
          have hra : ((r : ℝ) : EReal) ≤ ((a : ℝ) : EReal) := hb ⟨a, ha, rfl⟩
          exact_mod_cast hra
        exact_mod_cast le_csInf hne hr
    | top =>
        obtain ⟨a, ha⟩ := hne
        exact absurd (hb ⟨a, ha, rfl⟩) (by simp)

/-- **Where a cycle is reachable the floor is the discovery exponent.** The floor is then at or
above zero, so the orders at which the powered sum is finite are all nonnegative and the two infima
— one in the extended reals over all orders, one in the reals over the nonnegative ones — are taken
over the same set. Here `Q` is drawn rows. -/
theorem criticalOrder_eq_discoveryExponent {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {R : V} (h : ¬ Condensation.IsAcyclicBelow G R) :
    G.criticalOrder Q R = (G.discoveryExponent Q R : EReal) := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have h0 : (0 : EReal) ≤ G.criticalOrder Q R :=
    zero_le_criticalOrder_of_not_isAcyclicBelow hQ h
  have hlb : ∀ k ∈ {k : ℝ | G.poweredSum Q k R ≠ ⊤}, (0 : ℝ) ≤ k := by
    intro k hk
    have hle : G.criticalOrder Q R ≤ (k : EReal) := by
      rw [Skeleton.criticalOrder_eq]
      exact sInf_le ⟨k, hk, rfl⟩
    exact_mod_cast h0.trans hle
  have hAB : {k : ℝ | G.poweredSum Q k R ≠ ⊤}
      = {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β R ≠ ⊤} :=
    Set.ext fun k => ⟨fun hk => ⟨hlb k hk, hk⟩, fun hk => hk.2⟩
  have hne : {k : ℝ | G.poweredSum Q k R ≠ ⊤}.Nonempty := by
    refine ⟨1, ?_⟩
    change G.poweredSum Q 1 R ≠ ⊤
    rw [poweredSum_one_eq_one hQ R]
    exact ENNReal.one_ne_top
  rw [Skeleton.discoveryExponent_eq, ← hAB, Skeleton.criticalOrder_eq]
  exact sInf_coe_image_eq hne ⟨0, hlb⟩

end BatchCollision

open PricedGrammars.BatchCollision in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
open LadderVarentropy in
/-- **No derivation is null** under the offspring law of priced rows. -/
theorem BatchCollision.weight_lawOf_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {R : V}
    (w : G.Derivation R) : PricedGrammars.DerivationLaw.derivMass
    (PricedGrammars.ResidualLedger.lawOf G Q) w ≠ (0 : ENNReal) :=
  DerivationLaw.forall_weight_ne_zero_of_pos G Q (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (fun R => (Skeleton.isProperLaw_of_isDrawnRows hQ).2 R) w

open PricedGrammars.BatchCollision in
open MeasureTheory Filter Set ProbabilityTheory in
open scoped BigOperators ENNReal Topology in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
open LadderVarentropy in
/-- **The offspring law of priced rows is subcritical**, in the form the ladder
consumes. -/
theorem BatchCollision.isSubcritical_lawOf_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) :
    PricedGrammars.DerivationLaw.IsSubcritical
    (PricedGrammars.ResidualLedger.lawOf G Q) :=
  ScoreRay.isSubcritical_lawOf (fun R p => (Skeleton.isPositiveLaw_of_isDrawnRows hQ R p).le)
    (fun R => (Skeleton.isProperLaw_of_isDrawnRows hQ).2 R)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)

open Matrix in
open Skeleton Condensation in
/-- **At an order at most one the powered sum is at least one.** Here `Q` is drawn rows. -/
theorem PoweredDivergence.one_le_poweredSum {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {β : ℝ} (hβ : β ≤ (1 : ℝ))
    (T : V) :
    (1 : ENNReal) ≤ G.poweredSum Q β T := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have h : G.poweredSum Q 1 T ≤ G.poweredSum Q β T :=
    Skeleton.poweredSum_antitone_of_isProperLaw hQp T hβ
  rwa [BatchCollision.poweredSum_one_eq_one hQ T] at h

open Matrix in
open Skeleton Condensation in
/-- **An infinite powered sum at a reference makes the powered sum infinite at the referring rule.**
Here `Q` is drawn rows and the order is nonnegative. -/
theorem PoweredDivergence.poweredSum_eq_top_of_refs {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {β : ℝ} (hβ : (0 : ℝ) ≤ β)
    {R S : V} (h : PricedGrammars.Condensation.Refs G R S) (hS : G.poweredSum Q β S = ⊤) :
    G.poweredSum Q β R = ⊤ := by
  classical
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨p, hp⟩ := h
  have hstep := congrFun (BatchCollision.poweredStep_poweredSum Q hQp hβ) R
  rw [G.poweredStep_apply Q β _] at hstep
  have hprod : ∏ T : V, G.poweredSum Q β T ^ G.mult R p T = ⊤ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hS,
      ENNReal.top_pow hp]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun T _ => ?_)
    exact pow_ne_zero _ (BatchCollision.poweredSum_pos hQ β T).ne'
  have hterm : ENNReal.ofReal (Q R p) ^ β * ∏ T : V, G.poweredSum Q β T ^ G.mult R p T = ⊤ := by
    rw [hprod]
    refine ENNReal.mul_top ?_
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (hQpos R p)) ENNReal.ofReal_ne_top).ne'
  refine top_le_iff.1 ?_
  rw [← hstep, ← hterm]
  exact Finset.single_le_sum (f := fun q : G.Production R =>
    ENNReal.ofReal (Q R q) ^ β * ∏ T : V, G.poweredSum Q β T ^ G.mult R q T)
    (fun q _ => bot_le) (Finset.mem_univ p)

open Matrix in
open Skeleton Condensation in
/-- **An infinite powered sum at a rule the start reaches makes the powered sum from the start
infinite.** Here `Q` is drawn rows and the order is nonnegative. -/
theorem PoweredDivergence.poweredSum_eq_top_of_reach {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {β : ℝ} (hβ : (0 : ℝ) ≤ β)
    {R S : V} (h : PricedGrammars.Condensation.ReachByStep G R S) (hS : G.poweredSum Q β S = ⊤) :
    G.poweredSum Q β R = ⊤ := by
  induction h with
  | single hb => exact poweredSum_eq_top_of_refs hQ hβ hb hS
  | tail _ hb ih => exact ih (poweredSum_eq_top_of_refs hQ hβ hb hS)

open Matrix in
open Skeleton Condensation in
/-- **A finite powered sum from the start is finite everywhere the start reaches.** Here `Q` is
drawn rows and the order is nonnegative. -/
theorem PoweredDivergence.poweredSum_ne_top_of_mem_downClosure {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {β : ℝ}
    (hβ : (0 : ℝ) ≤ β) {s : V} (hs : G.poweredSum Q β s ≠ ⊤) {T : V}
    (hT : T ∈ PricedGrammars.Condensation.downClosure G s) : G.poweredSum Q β T ≠ ⊤ := by
  intro hTop
  rcases (Condensation.mem_downClosure G s T).1 hT with rfl | hreach
  · exact hs hTop
  · exact hs (poweredSum_eq_top_of_reach hQ hβ hreach hTop)

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- At drawn rows and a nonnegative order the powered sum lies below every solution of the
powered system. -/
theorem BatchCollision.poweredSum_le_of_poweredStep_eq_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {k : ℝ}
    (hk : (0 : ℝ) ≤ k) {Y : V → ENNReal} (hY : G.poweredStep Q k Y = Y) : G.poweredSum Q k ≤ Y :=
  poweredSum_le_of_poweredStep_le Q (Skeleton.isProperLaw_of_isDrawnRows hQ) hk (le_of_eq hY)

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- At drawn rows and a nonnegative order the supremum of the iteration of the powered operator from
zero is the powered sum. -/
theorem BatchCollision.iSup_poweredIter_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {k : ℝ} (hk : (0 : ℝ) ≤ k) (R : V)
        :
    ⨆ t, G.poweredIter Q k t R = G.poweredSum Q k R :=
  iSup_poweredIter_eq_poweredSum Q (Skeleton.isProperLaw_of_isDrawnRows hQ) hk R

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- **At drawn rows the powered sum is positive at every order.** -/
theorem BatchCollision.poweredSum_pos_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (k : ℝ) (R : V) : (0 : ENNReal) <
    G.poweredSum Q k R :=
  poweredSum_pos hQ k R

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- **At drawn rows and an order at least one the powered sum is at most one.** -/
theorem BatchCollision.poweredSum_le_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {k : ℝ} (hk : (1 : ℝ) ≤ k) (R : V)
        :
    G.poweredSum Q k R ≤ (1 : ENNReal) :=
  poweredSum_le_one_of_one_le hQ hk R

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- **At drawn rows the powered sum at order one is one.** -/
theorem BatchCollision.poweredSum_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (R : V) : G.poweredSum Q (1 : ℝ) R
    = (1 : ENNReal) :=
  poweredSum_one_eq_one hQ R

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- **At drawn rows the powered sum is antitone in its order.** -/
theorem BatchCollision.poweredSum_antitone_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (R : V) : Antitone fun k
        ↦ G.poweredSum
    Q k R :=
  Skeleton.poweredSum_antitone_of_isProperLaw (Skeleton.isProperLaw_of_isDrawnRows hQ) R

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- **At drawn rows the powered sum at an order strictly above the critical order is finite.** -/
theorem BatchCollision.poweredSum_ne_top_of_criticalOrder_lt_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {k : ℝ} {R : V}
    (hk : G.criticalOrder Q R < (↑k : EReal)) : G.poweredSum Q k R ≠ ⊤ :=
  poweredSum_ne_top_of_criticalOrder_lt (Skeleton.isProperLaw_of_isDrawnRows hQ) hk

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- **At drawn rows the powered sum at an order strictly below the critical order is infinite.** -/
theorem BatchCollision.poweredSum_eq_top_of_lt_criticalOrder_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {k : ℝ} {R : V}
    (hk : (↑k : EReal) < G.criticalOrder Q R) : G.poweredSum Q k R = ⊤ :=
  poweredSum_eq_top_of_lt_criticalOrder Q (Skeleton.isProperLaw_of_isDrawnRows hQ) hk

end PricedGrammars
