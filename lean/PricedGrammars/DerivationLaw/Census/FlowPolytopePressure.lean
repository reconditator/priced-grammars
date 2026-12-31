/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.GibbsInequality
import PricedGrammars.DerivationLaw.Census.CriticalLawPressure
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.SizeTargetParameter
import PricedGrammars.Pricing.SizeTargetReading
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The census pressure at strictly positive rows and its maximum over the flow polytope

On a skeleton, a *flow table from `s`* is a probability table `μ` on the productions of the rules
reachable from `s` (including `s`) in which the mass leaving each rule equals the mass of
references to it (`Skeleton.IsFlowTable`); the flow tables from `s` form the flow polytope.
At a flow table `μ` the row law is `μ(R,p)/π(R)`, `π(R) = Σ_p μ(R,p)`, and
`Skeleton.flowValue β μ = h(μ) + β L(μ)` with the entropy `h` of the row laws against `μ` and
`L(μ) = Σ μ(R,p) ln Q(p|R)`.

## Main definitions

* `Skeleton.IsFlowTable` — the flow polytope of a start `s` (membership).
* `Skeleton.flowRowMass`, `Skeleton.flowEntropy`, `Skeleton.flowLogMean`, `Skeleton.flowValue`.
* `Skeleton.flowDivergence` — the divergence `Σ_R π(R) KL(μ(·|R)/π(R) ‖ T(·|R))` of the row
  laws of a table from rows `T`.

## Main results

* `Skeleton.flowValue_eq_neg_log_sub_flowDivergence` — at strictly positive rows `Q` on a
  productive skeleton, an order `β`, a parameter `z > 0` with the size transform of the powered
  rows `Q^β` finite at `s`, and a flow table `μ` from `s`: `V_β(μ) = −ln z − D(μ)`, where `D(μ)` is
  `Skeleton.flowDivergence` against the size-tilt rows `T_z` of `Q^β`.
* `Skeleton.flowDivergence_nonneg` — Gibbs' inequality for a table against rows positive and
  summing to one at every rule of positive table mass.
* `Skeleton.reach_of_visits_ne_zero` — a rule with a nonzero number of visits is reached from the
  start.
* `Skeleton.flowValue_le_pressure` — on a productive skeleton at strictly positive rows, every
  flow table from `s` has `V_β(μ) ≤ 𝒫_s(β)` in `EReal`.
* `Skeleton.pressure_eq_bot_of_finite` — finitely many derivations give pressure `⊥`.
* `Skeleton.flowValue_eq_negMulLog` — the value of a nonnegative table in continuous form.
* `Skeleton.exists_flowTable_pressure_le` — on a productive skeleton at strictly positive rows with
  infinitely many derivations from `s`, some flow table has value at least the pressure, by
  compactness of the simplex.
* `Skeleton.flowDivergence_eq_neg_flowEntropy_sub_flowLogMean`,
  `Skeleton.flowValue_eq_entropy_sub_divergence` — `D = −h − L` and `V_β = (1 − β) h − β D`.
* `Skeleton.pressure_zero_eq_max_flowEntropy`, `Skeleton.pressure_one_eq_neg_min_flowDivergence` —
  the readings at `β = 0` and `β = 1`, on a productive skeleton at strictly positive rows.
* `Skeleton.pressure_eq_max_flowValue` — the assembled statement, on a productive skeleton at
  strictly positive rows: upper bound, attainment when the polytope is nonempty, emptiness iff
  finitely many derivations, and `𝒫_s(β) = sup V_β` in `EReal`.

## Modeling decisions

* A flow table is a function on all productions of the skeleton with support in the rules reachable
  from `s`; this is the polytope on the productions of the reachable rules extended by zero, and
  the flow equation is stated at every rule (outside the reachable rules both sides vanish).
* Logarithms are `Real.log`, with `log 0 = 0`; the terms `μ(R,p) ln(μ(R,p)/π(R))` then vanish
  where `μ(R,p) = 0`, which is the convention `0 ln 0 = 0`.
* The pressure is the library's `Skeleton.pressure` in `EReal`; the powered rows `Q^β` enter only
  through derivation likelihoods and the size transform.
* `Skeleton.flowDivergence` is the sum `Σ_e μ_e (ln(μ_e/π) − ln T_e)`, which is
  `Σ_R π(R) KL(μ(·|R)/π(R) ‖ T(·|R))` wherever `T` is positive.
* Attainment goes along the size tilt: the table of expected production counts of the tilt at `z`
  has flow defect the reciprocal of the expected size at the start, and the expected size diverges
  at the radius of convergence.

## Scope

* Properness and safety of `Q` are not assumed. The readings
  `Skeleton.pressure_zero_eq_max_flowEntropy`
  (`β = 0`) and `Skeleton.pressure_one_eq_neg_min_flowDivergence` (`β = 1`) are stated in the
  pressure `𝒫_s` (its definition is the growth rate of the stratum sums); the root `β*`, the
  positivity of `h + D` and the limit `β → ±∞` are not treated here.

## Implementation notes

* `Skeleton.exists_tiltTable` (the table of expected production counts of the size tilt, with its
  flow defect and value) is read from the library's visitation of proper rows, applied to the
  size-tilt rows made proper off the rules reachable from `s` (`Skeleton.tiltRowsProper`).
* `Skeleton.tendsto_tiltExpectedSize` is the library's divergence of the expected size at a finite
  radius (`Skeleton.tendsto_sizeTiltExpectedSize_wall`), read in `ℝ`, with no hypothesis that every
  rule is reachable from the start.

## Tags

census pressure, flow polytope, size tilt, Gibbs inequality
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A flow table from `s`**: a probability table `μ` on the productions, supported on the rules
reachable from `s` (including `s`), such that at every rule `S` the mass of the productions of `S`
equals the mass of references to `S`, `Σ_p μ(S,p) = Σ_{(R,p)} μ(R,p)·c_p(S)`. -/
def IsFlowTable (G : Skeleton V) (s : V) (μ : (Σ R : V, G.Production R) → ℝ) : Prop :=
  (∀ e, 0 ≤ μ e) ∧ ∑ e, μ e = 1 ∧
    (∀ e, μ e ≠ 0 → e.1 = s ∨ Condensation.ReachByStep G s e.1) ∧
    ∀ S, ∑ p : G.Production S, μ ⟨S, p⟩ = ∑ e, μ e * (G.mult e.1 e.2 S : ℝ)

/-- The mass `π(R) = Σ_p μ(R,p)` that a table puts on the productions of a rule. -/
def flowRowMass (μ : (Σ R : V, G.Production R) → ℝ) (R : V) : ℝ :=
  ∑ p : G.Production R, μ ⟨R, p⟩

/-- The entropy `h(μ) = −Σ μ(R,p) ln (μ(R,p)/π(R))` of the row laws of a table against the
table. -/
noncomputable def flowEntropy (μ : (Σ R : V, G.Production R) → ℝ) : ℝ :=
  -∑ e, μ e * Real.log (μ e / flowRowMass μ e.1)

/-- The mean log-probability `L(μ) = Σ μ(R,p) ln Q(p|R)` of a table under rows `Q`. JUNK VALUE: an
entry with `Q(p|R) = 0` enters as `0`, where the mean is `−∞` if `μ(R,p) > 0`. -/
noncomputable def flowLogMean (Q : G.ProdFun) (μ : (Σ R : V, G.Production R) → ℝ) : ℝ :=
  ∑ e, μ e * Real.log (Q e.1 e.2)

/-- The value `V_β(μ) = h(μ) + β L(μ)` of a table at the order `β`. -/
noncomputable def flowValue (Q : G.ProdFun) (β : ℝ)
    (μ : (Σ R : V, G.Production R) → ℝ) : ℝ :=
  flowEntropy μ + β * flowLogMean Q μ

/-- The mass-weighted divergence `Σ_R π(R) KL(μ(·|R)/π(R) ‖ T(·|R))` of the row laws of a
table from rows `T`. JUNK VALUE: the logarithm of `T(p|R) = 0` reads `0`, where the divergence is
`∞` if `μ(R,p) > 0`. -/
noncomputable def flowDivergence (T : G.ProdFun) (μ : (Σ R : V, G.Production R) → ℝ) : ℝ :=
  ∑ e, μ e * (Real.log (μ e / flowRowMass μ e.1) - Real.log (T e.1 e.2))

variable {s : V} {μ : (Σ R : V, G.Production R) → ℝ}

/-- The sum over the productions of the table times a function of the rule is the sum over the rules
of the row mass times that function. -/
lemma sum_flowRowMass (f : V → ℝ) (μ : (Σ R : V, G.Production R) → ℝ) :
    ∑ e, μ e * f e.1 = ∑ R, flowRowMass μ R * f R := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [flowRowMass, Finset.sum_mul]

/-- A reference of a production in the support of the table is reachable from `s`. Here `μ` is a
flow table from `s`. -/
lemma reach_of_mult_ne_zero (hμ : IsFlowTable G s μ) {e : Σ R : V, G.Production R}
    (he : μ e ≠ 0) {S : V} (hS : G.mult e.1 e.2 S ≠ 0) : Condensation.ReachByStep G s S := by
  rcases hμ.2.2.1 e he with h | h
  · exact Relation.TransGen.single (h ▸ ⟨e.2, hS⟩)
  · exact Relation.TransGen.tail h ⟨e.2, hS⟩

/-- **The mean log-probability of the size tilt along a flow table**: the log of the tilt rows
`W(p|R)·z·Π_S Z_S^{c_p(S)}/Z_R` averages, over a flow table, to `ln z` plus the mean log of `W`.
Here `μ` is a flow table from `s`, `W` is strictly positive, `z > 0`, and `Z` is positive at `s` and
at every rule reachable from `s`. -/
lemma flow_sum_log_tilt (hμ : IsFlowTable G s μ) {W : G.ProdFun}
    (hW : ∀ R (p : G.Production R), 0 < W R p) {z : ℝ} (hz : 0 < z) {Z : V → ℝ}
    (hZ : ∀ S, (S = s ∨ Condensation.ReachByStep G s S) → 0 < Z S) :
    ∑ e, μ e * Real.log (W e.1 e.2 * z * (∏ S, Z S ^ G.mult e.1 e.2 S) / Z e.1)
      = ∑ e, μ e * Real.log (W e.1 e.2) + Real.log z := by
  have hZe : ∀ e : (Σ R : V, G.Production R), μ e ≠ 0 → 0 < Z e.1 := fun e he =>
    hZ _ (hμ.2.2.1 e he)
  have hpt : ∀ e : (Σ R : V, G.Production R), μ e * Real.log (W e.1 e.2 * z *
      (∏ S, Z S ^ G.mult e.1 e.2 S) / Z e.1)
      = μ e * Real.log (W e.1 e.2) + μ e * Real.log z
        + (∑ S, μ e * (G.mult e.1 e.2 S : ℝ) * Real.log (Z S)) - μ e * Real.log (Z e.1) := by
    intro e
    by_cases he : μ e = 0
    · simp [he]
    have hZS : ∀ S, G.mult e.1 e.2 S ≠ 0 → 0 < Z S :=
      fun S hS => hZ S (Or.inr (reach_of_mult_ne_zero hμ he hS))
    have hprod : 0 < ∏ S, Z S ^ G.mult e.1 e.2 S :=
      Finset.prod_pos fun S _ => by
        by_cases h : G.mult e.1 e.2 S = 0
        · simp [h]
        · exact pow_pos (hZS S h) _
    have hlogprod : Real.log (∏ S, Z S ^ G.mult e.1 e.2 S)
        = ∑ S, (G.mult e.1 e.2 S : ℝ) * Real.log (Z S) := by
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [Real.log_pow]
      · intro S _
        by_cases h : G.mult e.1 e.2 S = 0
        · simp [h]
        · exact (pow_pos (hZS S h) _).ne'
    rw [Real.log_div (mul_pos (mul_pos (hW _ _) hz) hprod).ne' (hZe e he).ne',
      Real.log_mul (mul_pos (hW _ _) hz).ne' hprod.ne', Real.log_mul (hW _ _).ne' hz.ne',
      hlogprod]
    simp only [mul_sub, mul_add, Finset.mul_sum]
    refine congrArg₂ _ ?_ rfl
    simp only [add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun S _ => by ring))
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hμ.2.1, Finset.sum_comm]
  have hflow : ∑ S, ∑ e, μ e * (G.mult e.1 e.2 S : ℝ) * Real.log (Z S)
      = ∑ e, μ e * Real.log (Z e.1) := by
    simp_rw [← Finset.sum_mul, ← hμ.2.2.2]
    rw [sum_flowRowMass (fun R => Real.log (Z R)) μ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [flowRowMass]
  rw [hflow]
  ring

section Tilt

variable {Q : G.ProdFun}

/-- At strictly positive rows on a productive skeleton, the size transform is nonzero at every
rule for a positive parameter. -/
lemma sizeTransform_ne_zero_of_isPositiveLaw (hprod : G.Productive) (hQ : G.IsPositiveLaw Q)
    {z : ℝ} (hz : 0 < z) (R : V) : BranchingGap.sizeTransform G Q z R ≠ 0 := by
  obtain ⟨τ⟩ := (G.nonempty_derivation_iff R).2 (hprod R)
  intro h
  have h0 := (ENNReal.tsum_eq_zero.1 h) τ
  have hp : 0 < τ.prob Q := RootConditioning.prob_pos hQ τ
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact (pow_ne_zero _ (ENNReal.ofReal_pos.2 hz).ne') h1
  · exact (ENNReal.ofReal_pos.2 hp).ne' h1

/-- Finiteness of the transform at `s` gives finiteness at every rule reachable from `s`. Here `G`
is productive, `Q` is strictly positive and `z > 0`. -/
lemma sizeTransform_ne_top_of_reach_start (hprod : G.Productive) (hQ : G.IsPositiveLaw Q)
    {z : ℝ} (hz : 0 < z) {s : V} (hs : BranchingGap.sizeTransform G Q z s ≠ ⊤) {S : V}
    (hS : S = s ∨ Condensation.ReachByStep G s S) : BranchingGap.sizeTransform G Q z S ≠ ⊤ := by
  rcases hS with rfl | h
  · exact hs
  · exact sizeTransform_ne_top_of_reach hprod hQ hz h hs

/-- **The identity of the size tilt.** At strictly positive rows `Q`, an order `β`, a parameter `z >
0` with finite transform of the powered rows at `s`, and a flow table `μ` from `s`: `V_β(μ) = −ln z
− Σ_R π(R) KL(μ(·|R)/π(R) ‖ T_z(·|R))`, `T_z` the size-tilt rows of `Q^β`. Here `G` is productive.
-/
theorem flowValue_eq_neg_log_sub_flowDivergence (hprod : G.Productive) (hQ : G.IsPositiveLaw Q)
    (β : ℝ) {s : V} {μ : (Σ R : V, G.Production R) → ℝ} (hμ : IsFlowTable G s μ) {z : ℝ}
    (hz : 0 < z) (hfin : BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z s ≠ ⊤) :
    flowValue Q β μ
      = -Real.log z - flowDivergence (G.sizeTiltRows (fun R p => Q R p ^ β) z) μ := by
  have hW : ∀ R (p : G.Production R), 0 < Q R p ^ β := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  have hZ : ∀ S, (S = s ∨ Condensation.ReachByStep G s S) →
      0 < (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z S).toReal := fun S hS =>
    ENNReal.toReal_pos (sizeTransform_ne_zero_of_isPositiveLaw hprod hW hz S)
      (sizeTransform_ne_top_of_reach_start hprod hW hz hfin hS)
  have h1 := flow_sum_log_tilt hμ hW hz hZ
  have hL : ∑ e, μ e * Real.log (Q e.1 e.2 ^ β) = β * flowLogMean Q μ := by
    rw [flowLogMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Real.log_rpow (hQ _ _)]
    ring
  rw [hL] at h1
  have h2 : flowDivergence (G.sizeTiltRows (fun R p => Q R p ^ β) z) μ
      = -flowEntropy μ - ∑ e, μ e * Real.log (G.sizeTiltRows (fun R p => Q R p ^ β) z e.1 e.2) := by
    rw [flowDivergence, flowEntropy, neg_neg]
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h2, flowValue]
  simp only [sizeTiltRows_apply]
  rw [h1]
  ring

/-- **Gibbs' inequality for a table against rows**: the divergence of the row laws of a nonnegative
table from rows that are positive and sum to one at every rule of positive table mass is
nonnegative. -/
theorem flowDivergence_nonneg {T : G.ProdFun} {μ : (Σ R : V, G.Production R) → ℝ}
    (hμ : ∀ e, 0 ≤ μ e) (hT : ∀ R, flowRowMass μ R ≠ 0 → (∀ p, 0 < T R p) ∧ ∑ p, T R p = 1) :
    0 ≤ flowDivergence T μ := by
  rw [flowDivergence, Fintype.sum_sigma]
  refine Finset.sum_nonneg fun R _ => ?_
  by_cases hπ : flowRowMass μ R = 0
  · have : ∀ p : G.Production R, μ ⟨R, p⟩ = 0 := fun p =>
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hμ ⟨R, q⟩).1 hπ p (Finset.mem_univ p)
    simp [this]
  · have hπpos : 0 < flowRowMass μ R :=
      lt_of_le_of_ne (Finset.sum_nonneg fun q _ => hμ ⟨R, q⟩) (Ne.symm hπ)
    obtain ⟨hTpos, hTsum⟩ := hT R hπ
    have hG := Real.sum_mul_log_div_nonneg (ι := G.Production R)
      (a := fun p => μ ⟨R, p⟩ / flowRowMass μ R) (b := fun p => T R p)
      (fun p => div_nonneg (hμ _) hπpos.le) (fun p => (hTpos p).le)
      (fun p _ => hTpos p)
      (by
        rw [hTsum, ← Finset.sum_div, ← flowRowMass, div_self hπ])
    have : ∑ p : G.Production R, μ ⟨R, p⟩ * (Real.log (μ ⟨R, p⟩ / flowRowMass μ R)
        - Real.log (T R p))
        = flowRowMass μ R * ∑ p : G.Production R, μ ⟨R, p⟩ / flowRowMass μ R *
          Real.log (μ ⟨R, p⟩ / flowRowMass μ R / T R p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h0 : μ ⟨R, p⟩ = 0
      · simp [h0]
      · have ha : 0 < μ ⟨R, p⟩ / flowRowMass μ R :=
          div_pos (lt_of_le_of_ne (hμ _) (Ne.symm h0)) hπpos
        rw [Real.log_div ha.ne' (hTpos p).ne']
        field_simp
    rw [this]
    exact mul_nonneg hπpos.le hG

/-- A reference of a production of a rule reachable from `s` is reachable from `s`. -/
lemma condensationReach_of_mult_of_reach {s R : V} (hR : R = s ∨ Condensation.ReachByStep G s R)
    {p : G.Production R} {S : V} (hS : G.mult R p S ≠ 0) : Condensation.ReachByStep G s S := by
  rcases hR with rfl | h
  · exact Relation.TransGen.single ⟨p, hS⟩
  · exact Relation.TransGen.tail h ⟨p, hS⟩

/-- **At a start of finite transform the size-tilt rows of the reachable rules are strictly positive
and sum to one.** Here `G` is productive, `Q` is strictly positive and `z` is positive. -/
theorem sizeTiltRows_pos_sum_of_reach (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {z : ℝ} (hz : 0 < z) {s : V}
    (hfin : BranchingGap.sizeTransform G Q z s ≠ ⊤) {R : V}
    (hR : R = s ∨ Condensation.ReachByStep G s R) :
    (∀ p, 0 < G.sizeTiltRows Q z R p) ∧ ∑ p, G.sizeTiltRows Q z R p = 1 := by
  have hZ : ∀ S, (S = s ∨ Condensation.ReachByStep G s S) →
      0 < (BranchingGap.sizeTransform G Q z S).toReal := fun S hS =>
    ENNReal.toReal_pos (sizeTransform_ne_zero_of_isPositiveLaw hprod hQ hz S)
      (sizeTransform_ne_top_of_reach_start hprod hQ hz hfin hS)
  refine ⟨fun p => ?_, sum_sizeTiltRows (fun R p => (hQ R p).le) hz.le
    (sizeTransform_ne_top_of_reach_start hprod hQ hz hfin hR)
    (sizeTransform_ne_zero_of_isPositiveLaw hprod hQ hz R)⟩
  rw [sizeTiltRows_apply]
  refine div_pos (mul_pos (mul_pos (hQ R p) hz) (Finset.prod_pos fun S _ => ?_)) (hZ R hR)
  by_cases h : G.mult R p S = 0
  · simp [h]
  · exact pow_pos (hZ S (Or.inr (condensationReach_of_mult_of_reach hR h))) _

/-- **The key inequality.** At strictly positive rows on a productive skeleton, a flow table `μ`
from `s` has `V_β(μ) ≤ −ln z` at every `z > 0` at which the size transform of the powered rows `Q^β`
from `s` is finite. -/
theorem flowValue_le_neg_log (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (β : ℝ) {s : V}
    {μ : (Σ R : V, G.Production R) → ℝ} (hμ : IsFlowTable G s μ) {z : ℝ} (hz : 0 < z)
    (hfin : BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z s ≠ ⊤) :
    flowValue Q β μ ≤ -Real.log z := by
  have hW : G.IsPositiveLaw (fun R p => Q R p ^ β) := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  rw [flowValue_eq_neg_log_sub_flowDivergence hprod hQ β hμ hz hfin]
  have := flowDivergence_nonneg (T := G.sizeTiltRows (fun R p => Q R p ^ β) z) hμ.1 (fun R hπ => by
    obtain ⟨p, hp⟩ : ∃ p, μ ⟨R, p⟩ ≠ 0 := by
      by_contra h
      exact hπ (Finset.sum_eq_zero fun p _ => by simpa using not_exists.1 h p)
    exact sizeTiltRows_pos_sum_of_reach hprod hW hz hfin (hμ.2.2.1 ⟨R, p⟩ hp))
  linarith

/-- The powered stratum sums are the stratum sums of the powered rows at order one. Here `Q` is
strictly positive. -/
lemma strataSum_eq_strataSum_rpow (hQ : G.IsPositiveLaw Q) (s : V) (n : ℕ) (β : ℝ) :
    G.strataSum Q s n β = G.strataSum (fun R p => Q R p ^ β) s n 1 := by
  rw [strataSum_eq, strataSum_eq]
  refine tsum_congr fun τ => ?_
  rw [Derivation.prob_rpow (fun R p => (hQ R p).le), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (RootConditioning.prob_pos hQ τ)]

/-- The pressure at order `β` is the pressure at order one of the powered rows. Here `Q` is strictly
positive. -/
lemma pressure_eq_pressure_rpow (hQ : G.IsPositiveLaw Q) (s : V) (β : ℝ) :
    G.pressure Q s β = G.pressure (fun R p => Q R p ^ β) s 1 := by
  rw [pressure_eq, pressure_eq]
  exact congrArg _ (funext fun n => strataSum_eq_strataSum_rpow hQ s n β)

/-- **The upper bound.** On a productive skeleton at strictly positive rows, every flow table
`μ` from `s` has `V_β(μ) ≤ 𝒫_s(β)`. -/
theorem flowValue_le_pressure (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (β : ℝ) {s : V}
    {μ : (Σ R : V, G.Production R) → ℝ} (hμ : IsFlowTable G s μ) :
    ((flowValue Q β μ : ℝ) : EReal) ≤ G.pressure Q s β := by
  have hW : G.IsPositiveLaw (fun R p => Q R p ^ β) := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  have hkey : ∀ z : ℝ, 0 < z → ENNReal.ofReal z < G.sizeWall (fun R p => Q R p ^ β) s →
      flowValue Q β μ ≤ -Real.log z := fun z hz hlt =>
    flowValue_le_neg_log hprod hQ β hμ hz (sizeTransform_ne_top_of_lt_sizeWall hlt)
  have hpos := sizeWall_pos (G := G) (fun R p => (hW R p).le) s
  by_cases htop : G.sizeWall (fun R p => Q R p ^ β) s = ⊤
  · exfalso
    have h := hkey (Real.exp (-flowValue Q β μ + 1)) (Real.exp_pos _)
      (by rw [htop]; exact ENNReal.ofReal_lt_top)
    rw [Real.log_exp] at h
    linarith
  · obtain ⟨xP, hxP⟩ : ∃ xP : ℝ, G.sizeWall (fun R p => Q R p ^ β) s = ENNReal.ofReal xP :=
      ⟨_, (ENNReal.ofReal_toReal htop).symm⟩
    have hxpos : 0 < xP := by
      rw [hxP] at hpos
      exact ENNReal.ofReal_pos.1 hpos
    rw [pressure_eq_pressure_rpow hQ, pressure_one_eq_neg_log_of_sizeWall_eq hxpos hxP,
      EReal.coe_le_coe_iff]
    by_contra hlt
    replace hlt := not_le.1 hlt
    set ε := flowValue Q β μ + Real.log xP with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    have hz : 0 < xP * Real.exp (-(ε / 2)) := mul_pos hxpos (Real.exp_pos _)
    have h := hkey _ hz (by
      rw [hxP, ENNReal.ofReal_lt_ofReal_iff hxpos]
      calc xP * Real.exp (-(ε / 2)) < xP * 1 :=
            mul_lt_mul_of_pos_left (by rw [Real.exp_lt_one_iff]; linarith) hxpos
        _ = xP := mul_one _)
    rw [Real.log_mul hxpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith

end Tilt

section Attainment

open Filter Topology

variable [DecidableEq V]

/-- A rule `S` visited by a complete derivation from `R` is `R` or reachable from `R`. -/
lemma reach_of_derivVisits_ne_zero {R S : V} (τ : G.Derivation R)
    (h : DerivationLaw.derivVisits G τ S ≠ 0) : S = R ∨ Condensation.ReachByStep G R S := by
  induction τ with
  | @node R' p ch ih =>
    rw [CountFlow.derivVisits_node] at h
    by_cases hS : S = R'
    · exact Or.inl hS
    · right
      rw [if_neg hS, zero_add] at h
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hm : G.mult R' p c.1 ≠ 0 := (Fin.pos c.2).ne'
      have h1 := Condensation.reach_of_mult_ne_zero G p hm
      rcases ih c.1 c.2 hc with h2 | h2
      · exact h2 ▸ h1
      · exact h1.trans h2

/-- Under any rows `T`, a rule `R` with a nonzero expected number of visits from a rule `s` is `s`
or reachable from `s`. -/
lemma reach_of_visits_ne_zero {T : G.ProdFun} {s R : V} (hR : LawVisitation.visits T s R ≠ 0) :
    R = s ∨ Condensation.ReachByStep G s R := by
  by_contra hcon
  refine hR ?_
  unfold LawVisitation.visits
  refine ENNReal.tsum_eq_zero.2 fun τ => ?_
  by_cases h0 : (τ.visitCount R : ℝ≥0∞) = 0
  · rw [h0, mul_zero]
  · exact absurd (reach_of_derivVisits_ne_zero τ (by
      rwa [← VisitationNeumann.visitCount_cast])) hcon

omit [DecidableEq V] in
/-- For proper rows `T` under which a derivation from `s` finishes with probability one, the entropy
of the table of expected uses from `s` divided by any number `N` is the sum of `-log T` against
that table. -/
private lemma flowEntropy_uses_div_eq_neg_sum_mul_log {T : G.ProdFun} (hT : G.IsProperLaw T) {s : V}
    (hfp : LawVisitation.finishProb T s = 1) (N : ℝ) :
    flowEntropy (fun e : (Σ R : V, G.Production R) => (LawVisitation.uses T s e.2).toReal / N)
      = -∑ e : (Σ R : V, G.Production R),
          (LawVisitation.uses T s e.2).toReal / N * Real.log (T e.1 e.2) := by
  classical
  unfold flowEntropy flowRowMass
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  beta_reduce
  by_cases h0 : (LawVisitation.uses T s e.2).toReal / N = 0
  · rw [h0, zero_mul, zero_mul]
  have hN : N ≠ 0 := fun h => h0 (by rw [h, div_zero])
  have hu : ∀ p : G.Production e.1, (LawVisitation.uses T s p).toReal
      = (LawVisitation.visits T s e.1).toReal * T e.1 p := fun p => by
    rw [LawVisitation.uses_eq_visits_mul hT hfp, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hT.1 _ _)]
  have hv : (LawVisitation.visits T s e.1).toReal ≠ 0 := fun h =>
    h0 (by rw [hu, h, zero_mul, zero_div])
  have hπ : ∑ p : G.Production e.1, (LawVisitation.uses T s p).toReal / N
      = (LawVisitation.visits T s e.1).toReal / N := by
    simp_rw [← Finset.sum_div, hu, ← Finset.mul_sum, hT.2, mul_one]
  rw [hπ, div_div_div_cancel_right₀ hN, hu, mul_div_cancel_left₀ _ hv]

open Classical in
/-- The size-tilt rows of `W` at `z`, kept on the rules reachable from `s` (and `s`) and replaced by
the uniform row elsewhere. They are proper at every rule on a productive skeleton, for strictly
positive `W` and `z > 0` with a finite transform at `s` (`Skeleton.tiltRowsProper_isProperLaw`). -/
noncomputable def tiltRowsProper (W : G.ProdFun) (z : ℝ) (s : V) : G.ProdFun := fun R p =>
  if R = s ∨ Condensation.ReachByStep G s R then G.sizeTiltRows W z R p else 1 / (G.n R : ℝ)

lemma tiltRowsProper_isProperLaw (hprod : G.Productive) {W : G.ProdFun} (hW : G.IsPositiveLaw W)
    {z : ℝ} (hz : 0 < z) {s : V} (hfin : BranchingGap.sizeTransform G W z s ≠ ⊤) :
    G.IsProperLaw (tiltRowsProper W z s) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold tiltRowsProper
    split_ifs with h
    · exact ((sizeTiltRows_pos_sum_of_reach hprod hW hz hfin h).1 p).le
    · positivity
  · unfold tiltRowsProper
    split_ifs with h
    · exact (sizeTiltRows_pos_sum_of_reach hprod hW hz hfin h).2
    · have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hn

lemma prob_tiltRowsProper (W : G.ProdFun) (z : ℝ) (s : V) :
    ∀ {R : V} (τ : G.Derivation R), (R = s ∨ Condensation.ReachByStep G s R) →
      τ.prob (tiltRowsProper W z s) = τ.prob (G.sizeTiltRows W z) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR
    rw [Derivation.prob_node, Derivation.prob_node]
    have h1 : tiltRowsProper W z s R p = G.sizeTiltRows W z R p := by
      simp [tiltRowsProper, hR]
    rw [h1]
    congr 1
    exact Finset.prod_congr rfl fun c _ =>
      ih c.1 c.2 (Or.inr (condensationReach_of_mult_of_reach hR (Fin.pos c.2).ne'))

lemma ofReal_prob_tiltRowsProper (hprod : G.Productive) {W : G.ProdFun} (hW : G.IsPositiveLaw W)
    {z : ℝ} (hz : 0 < z) {s : V} (hfin : BranchingGap.sizeTransform G W z s ≠ ⊤)
    (τ : G.Derivation s) :
    ENNReal.ofReal (τ.prob (tiltRowsProper W z s))
      = (ENNReal.ofReal z ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob W))
          / BranchingGap.sizeTransform G W z s := by
  have hne := sizeTransform_ne_zero_of_isPositiveLaw hprod hW hz s
  rw [prob_tiltRowsProper W z s τ (Or.inl rfl),
    prob_sizeTiltRows_of_ne_top (fun R p => (hW R p).le) hz τ hfin,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hne hfin), ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_mul (pow_nonneg hz.le _), ENNReal.ofReal_pow hz.le]

lemma finishProb_tiltRowsProper (hprod : G.Productive) {W : G.ProdFun} (hW : G.IsPositiveLaw W)
    {z : ℝ} (hz : 0 < z) {s : V} (hfin : BranchingGap.sizeTransform G W z s ≠ ⊤) :
    LawVisitation.finishProb (tiltRowsProper W z s) s = 1 := by
  have hne := sizeTransform_ne_zero_of_isPositiveLaw hprod hW hz s
  unfold LawVisitation.finishProb
  simp_rw [ofReal_prob_tiltRowsProper hprod hW hz hfin, ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_mul_left]
  change _ * BranchingGap.sizeTransform G W z s = 1
  exact ENNReal.inv_mul_cancel hne hfin

/-- **The count balance, summed**: under rows `Q` that finish with probability one from `s`, the
expected number of nodes at `S` is `[S = s]` plus the expected uses times the multiplicities. -/
lemma visits_eq_ite_add_sum_uses (Q : G.ProdFun) {s : V}
    (hfin : LawVisitation.finishProb Q s = 1) (S : V) :
    LawVisitation.visits Q s S = (if S = s then 1 else 0)
      + ∑ e : Σ T : V, G.Production T, LawVisitation.uses Q s e.2 * (G.mult e.1 e.2 S : ℝ≥0∞) := by
  classical
  have hpt : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * (τ.visitCount S : ℝ≥0∞)
      = ENNReal.ofReal (τ.prob Q) * (if S = s then 1 else 0)
        + ENNReal.ofReal (τ.prob Q) * ∑ e : Σ T : V, G.Production T,
            (G.mult e.1 e.2 S : ℝ≥0∞) * (τ.useCount e : ℝ≥0∞) := by
    intro τ
    rw [← mul_add, VisitationNeumann.visitCount_cast,
      CountFlow.derivVisits_eq_single_add_productionCount]
    refine congrArg _ (congrArg _ ?_)
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm, VisitationNeumann.useCount_cast]
  unfold LawVisitation.visits
  rw [tsum_congr hpt, ENNReal.tsum_add, ENNReal.tsum_mul_right,
    LawVisitation.tsum_mul_sum_useCount s (fun τ => ENNReal.ofReal (τ.prob Q))
      (fun T p => (G.mult T p S : ℝ≥0∞))]
  have : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) = 1 := hfin
  rw [this, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm]
  rfl

omit [DecidableEq V] in
/-- The total expected number of production uses is the expected size. -/
lemma sum_uses_eq_tsum_nodeCount (Q : G.ProdFun) (s : V) :
    ∑ e : Σ T : V, G.Production T, LawVisitation.uses Q s e.2
      = ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * (DerivationLaw.nodeCount τ : ℝ≥0∞) := by
  classical
  have hnat : ∀ τ : G.Derivation s,
      ∑ a : Σ T : V, G.Production T, τ.useCount a = DerivationLaw.nodeCount τ := fun τ => by
    have h := sum_useCount_eq_nodeCount τ
    exact_mod_cast h
  have hcast : ∀ τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) =
      ∑ a : Σ T : V, G.Production T, (τ.useCount a : ℝ≥0∞) := fun τ => by
    rw [← hnat τ, Nat.cast_sum]
  simp_rw [hcast]
  have := LawVisitation.tsum_mul_sum_useCount s (fun τ => ENNReal.ofReal (τ.prob Q))
    (fun _ _ => (1 : ℝ≥0∞))
  simp only [one_mul] at this
  rw [this]
  rfl

/-- **The mean log-probability of the size tilt along a table with a flow defect**: for a table `μ`
of total mass one, supported on the rules reachable from `s`, with flow defect `c` at `s`, the log
of the tilt rows averages to `ln z` plus the mean log of `W`, minus `c ln Z_s`. Here `W` is strictly
positive, `z > 0`, and `Z` is positive at `s` and at every rule reachable from `s`. -/
lemma sum_log_tilt_defect {s : V} {μ : (Σ R : V, G.Production R) → ℝ}
    (hsupp : ∀ e, μ e ≠ 0 → e.1 = s ∨ Condensation.ReachByStep G s e.1) (hsum : ∑ e, μ e = 1)
    {c : ℝ} (hdef : ∀ S, ∑ p : G.Production S, μ ⟨S, p⟩ - ∑ e, μ e * (G.mult e.1 e.2 S : ℝ)
      = if S = s then c else 0)
    {W : G.ProdFun} (hW : ∀ R (p : G.Production R), 0 < W R p) {z : ℝ} (hz : 0 < z) {Z : V → ℝ}
    (hZ : ∀ S, (S = s ∨ Condensation.ReachByStep G s S) → 0 < Z S) :
    ∑ e, μ e * Real.log (W e.1 e.2 * z * (∏ S, Z S ^ G.mult e.1 e.2 S) / Z e.1)
      = ∑ e, μ e * Real.log (W e.1 e.2) + Real.log z - c * Real.log (Z s) := by
  have hZe : ∀ e : (Σ R : V, G.Production R), μ e ≠ 0 → 0 < Z e.1 := fun e he =>
    hZ _ (hsupp e he)
  have hpt : ∀ e : (Σ R : V, G.Production R), μ e * Real.log (W e.1 e.2 * z *
      (∏ S, Z S ^ G.mult e.1 e.2 S) / Z e.1)
      = μ e * Real.log (W e.1 e.2) + μ e * Real.log z
        + (∑ S, μ e * (G.mult e.1 e.2 S : ℝ) * Real.log (Z S)) - μ e * Real.log (Z e.1) := by
    intro e
    by_cases he : μ e = 0
    · simp [he]
    have hZS : ∀ S, G.mult e.1 e.2 S ≠ 0 → 0 < Z S :=
      fun S hS => hZ S (Or.inr (condensationReach_of_mult_of_reach (hsupp e he) hS))
    have hprod : 0 < ∏ S, Z S ^ G.mult e.1 e.2 S :=
      Finset.prod_pos fun S _ => by
        by_cases h : G.mult e.1 e.2 S = 0
        · simp [h]
        · exact pow_pos (hZS S h) _
    have hlogprod : Real.log (∏ S, Z S ^ G.mult e.1 e.2 S)
        = ∑ S, (G.mult e.1 e.2 S : ℝ) * Real.log (Z S) := by
      rw [Real.log_prod]
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [Real.log_pow]
      · intro S _
        by_cases h : G.mult e.1 e.2 S = 0
        · simp [h]
        · exact (pow_pos (hZS S h) _).ne'
    rw [Real.log_div (mul_pos (mul_pos (hW _ _) hz) hprod).ne' (hZe e he).ne',
      Real.log_mul (mul_pos (hW _ _) hz).ne' hprod.ne', Real.log_mul (hW _ _).ne' hz.ne',
      hlogprod]
    simp only [mul_sub, mul_add, Finset.mul_sum]
    refine congrArg₂ _ ?_ rfl
    simp only [add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun S _ => by ring))
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hsum, Finset.sum_comm]
  have hflow : ∑ S, ∑ e, μ e * (G.mult e.1 e.2 S : ℝ) * Real.log (Z S)
      = ∑ e, μ e * Real.log (Z e.1) - c * Real.log (Z s) := by
    simp_rw [← Finset.sum_mul]
    have h1 : ∀ S, ∑ e, μ e * (G.mult e.1 e.2 S : ℝ)
        = flowRowMass μ S - (if S = s then c else 0) := fun S => by
      rw [← hdef S]; unfold flowRowMass; ring
    simp_rw [h1, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [sum_flowRowMass (fun R => Real.log (Z R)) μ]
  rw [hflow]
  ring

/-- **The table of expected counts of the tilt.** Below the radius, the expected numbers of nodes of
each production in the size tilt from `s`, divided by the expected size `N`, form a table supported
on the reachable rules whose flow defect is `[S = s]/N`, with `V_β = −ln z + ln Z_s(z)/N`. Here `G`
is productive, `Q` is strictly positive and `z` is positive. -/
lemma exists_tiltTable (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (β : ℝ)
    {s : V} {z : ℝ} (hz : 0 < z) (hlt : ENNReal.ofReal z < G.sizeWall (fun R p => Q R p ^ β) s) :
    ∃ μ : (Σ R : V, G.Production R) → ℝ, (∀ e, 0 ≤ μ e) ∧ ∑ e, μ e = 1 ∧
      (∀ e, μ e ≠ 0 → e.1 = s ∨ Condensation.ReachByStep G s e.1) ∧
      (0 < (G.sizeTiltExpectedSize (fun R p => Q R p ^ β) z s).toReal) ∧
      (∀ S, ∑ p : G.Production S, μ ⟨S, p⟩ - ∑ e, μ e * (G.mult e.1 e.2 S : ℝ)
        = if S = s then ((G.sizeTiltExpectedSize (fun R p => Q R p ^ β) z s).toReal)⁻¹ else 0) ∧
      flowValue Q β μ = -Real.log z
        + Real.log (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) z s).toReal
          / (G.sizeTiltExpectedSize (fun R p => Q R p ^ β) z s).toReal := by
  obtain ⟨W, hWdef⟩ : ∃ W : G.ProdFun, W = fun R p => Q R p ^ β := ⟨_, rfl⟩
  rw [← hWdef] at hlt ⊢
  have hW : G.IsPositiveLaw W := fun R p => by
    rw [hWdef]; exact Real.rpow_pos_of_pos (hQ R p) β
  have hfin : BranchingGap.sizeTransform G W z s ≠ ⊤ := sizeTransform_ne_top_of_lt_sizeWall hlt
  have hne := sizeTransform_ne_zero_of_isPositiveLaw hprod hW hz s
  have hprop := tiltRowsProper_isProperLaw hprod hW hz hfin
  have hfp := finishProb_tiltRowsProper hprod hW hz hfin
  set T' := tiltRowsProper W z s with hT'
  -- the count identities in `[0, ∞]`
  have F1 : ∀ e : (Σ R : V, G.Production R), LawVisitation.uses T' s e.2
      = LawVisitation.visits T' s e.1 * ENNReal.ofReal (T' e.1 e.2) :=
    fun e => LawVisitation.uses_eq_visits_mul hprop hfp e.2
  have F3 : ∀ S : V, ∑ p : G.Production S, LawVisitation.uses T' s p
      = LawVisitation.visits T' s S := by
    intro S
    rw [Finset.sum_congr rfl fun p _ => LawVisitation.uses_eq_visits_mul hprop hfp p,
      ← Finset.mul_sum, hprop.sum_ofReal S, mul_one]
  have F2 := visits_eq_ite_add_sum_uses T' hfp
  have hN : ∑ e : (Σ R : V, G.Production R), LawVisitation.uses T' s e.2
      = G.sizeTiltExpectedSize W z s := by
    rw [sum_uses_eq_tsum_nodeCount, sizeTiltExpectedSize]
    simp_rw [hT', ofReal_prob_tiltRowsProper hprod hW hz hfin, ENNReal.div_eq_inv_mul]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun τ => by ring
  have hNtop : G.sizeTiltExpectedSize W z s ≠ ⊤ :=
    sizeTiltExpectedSize_ne_top_of_lt_sizeWall hz.le hlt hne
  have hu_le : ∀ e : (Σ R : V, G.Production R), LawVisitation.uses T' s e.2
      ≤ G.sizeTiltExpectedSize W z s := fun e => by
    rw [← hN]
    exact Finset.single_le_sum (f := fun e : (Σ R : V, G.Production R) =>
      LawVisitation.uses T' s e.2) (fun _ _ => zero_le) (Finset.mem_univ e)
  have hu_top : ∀ e : (Σ R : V, G.Production R), LawVisitation.uses T' s e.2 ≠ ⊤ :=
    fun e => ne_top_of_le_ne_top hNtop (hu_le e)
  have hv_le : ∀ S : V, LawVisitation.visits T' s S ≤ G.sizeTiltExpectedSize W z s := fun S => by
    rw [← hN, ← F3 S, Fintype.sum_sigma]
    exact Finset.single_le_sum (f := fun S : V => ∑ p : G.Production S,
      LawVisitation.uses T' s p) (fun _ _ => zero_le) (Finset.mem_univ S)
  have hN1 : 1 ≤ G.sizeTiltExpectedSize W z s := by
    refine le_trans ?_ (hv_le s)
    rw [F2 s, if_pos rfl]
    exact le_self_add
  have hNpos : 0 < (G.sizeTiltExpectedSize W z s).toReal :=
    ENNReal.toReal_pos (one_pos.trans_le hN1).ne' hNtop
  set Nr := (G.sizeTiltExpectedSize W z s).toReal with hNr
  -- the real versions
  have F3r : ∀ S : V, ∑ p : G.Production S, (LawVisitation.uses T' s p).toReal
      = (LawVisitation.visits T' s S).toReal := fun S => by
    rw [← ENNReal.toReal_sum (fun p _ => hu_top ⟨S, p⟩), F3 S]
  have F2r : ∀ S : V, (LawVisitation.visits T' s S).toReal
      = (if S = s then 1 else 0)
        + ∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal
            * (G.mult e.1 e.2 S : ℝ) := fun S => by
    rw [F2 S, ENNReal.toReal_add (by split_ifs <;> simp)
      (ENNReal.sum_ne_top.2 fun e _ => ENNReal.mul_ne_top (hu_top e) (ENNReal.natCast_ne_top _)),
      ENNReal.toReal_sum fun e _ => ENNReal.mul_ne_top (hu_top e) (ENNReal.natCast_ne_top _)]
    congr 1
    · split_ifs <;> simp
    · exact Finset.sum_congr rfl fun e _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  -- the table
  have hvne : ∀ e : (Σ R : V, G.Production R), LawVisitation.uses T' s e.2 ≠ 0 →
      LawVisitation.visits T' s e.1 ≠ 0 := fun e h h0 => h (by rw [F1 e, h0, zero_mul])
  have hsupp : ∀ e : (Σ R : V, G.Production R),
      (LawVisitation.uses T' s e.2).toReal / Nr ≠ 0 → e.1 = s ∨
      Condensation.ReachByStep G s e.1 := by
    intro e he
    refine reach_of_visits_ne_zero (hvne e fun h0 => he ?_)
    rw [h0]; simp
  have hsum : ∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal / Nr = 1 := by
    rw [← Finset.sum_div, ← ENNReal.toReal_sum fun e _ => hu_top e, hN]
    exact div_self hNpos.ne'
  have hdef : ∀ S : V, ∑ p : G.Production S, (LawVisitation.uses T' s p).toReal / Nr
      - ∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal / Nr
          * (G.mult e.1 e.2 S : ℝ) = if S = s then Nr⁻¹ else 0 := by
    intro S
    have h1 : ∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal / Nr
        * (G.mult e.1 e.2 S : ℝ)
        = (∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal
          * (G.mult e.1 e.2 S : ℝ)) / Nr := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h1, ← Finset.sum_div, F3r S, ← sub_div, F2r S]
    split_ifs
    · simp
    · simp
  refine ⟨fun e => (LawVisitation.uses T' s e.2).toReal / Nr, fun e => by positivity, hsum,
    hsupp, hNpos, hdef, ?_⟩
  -- the value
  have hZ : ∀ S : V, (S = s ∨ Condensation.ReachByStep G s S) →
      0 < (BranchingGap.sizeTransform G W z S).toReal := fun S hS =>
    ENNReal.toReal_pos (sizeTransform_ne_zero_of_isPositiveLaw hprod hW hz S)
      (sizeTransform_ne_top_of_reach_start hprod hW hz hfin hS)
  have hlog := sum_log_tilt_defect (G := G)
    (μ := fun e => (LawVisitation.uses T' s e.2).toReal / Nr)
    hsupp hsum hdef hW hz hZ
  have hent : flowEntropy (fun e : (Σ R : V, G.Production R) =>
      (LawVisitation.uses T' s e.2).toReal / Nr)
      = -∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal / Nr
          * Real.log (W e.1 e.2 * z * (∏ S, (BranchingGap.sizeTransform G W z S).toReal
            ^ G.mult e.1 e.2 S) / (BranchingGap.sizeTransform G W z e.1).toReal) := by
    rw [flowEntropy_uses_div_eq_neg_sum_mul_log hprop hfp]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h0 : (LawVisitation.uses T' s e.2).toReal / Nr = 0
    · rw [h0, zero_mul, zero_mul]
    have : T' e.1 e.2 = G.sizeTiltRows W z e.1 e.2 := by simp [hT', tiltRowsProper, hsupp e h0]
    rw [this, sizeTiltRows_apply]
  have hL : ∑ e : (Σ R : V, G.Production R), (LawVisitation.uses T' s e.2).toReal / Nr
      * Real.log (W e.1 e.2) = β * flowLogMean Q (fun e : (Σ R : V, G.Production R) =>
        (LawVisitation.uses T' s e.2).toReal / Nr) := by
    rw [flowLogMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hWdef, Real.log_rpow (hQ _ _)]
    ring
  beta_reduce at hlog
  rw [flowValue, hent, hlog, hL, div_eq_inv_mul]
  ring

omit [DecidableEq V] in
/-- **The expected size of the tilt diverges at the radius of convergence**, with no hypothesis that
every rule is reachable from `s`: the library's divergence at a finite radius, read in `ℝ` (the
expected size is finite below the radius). Here `G` is productive, `Q` is strictly positive and the
radius of convergence `x_P` is positive. -/
lemma tendsto_tiltExpectedSize (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (β : ℝ) {s : V} {xP : ℝ} (hxP : 0 < xP)
    (hW : G.sizeWall (fun R p => Q R p ^ β) s = ENNReal.ofReal xP) :
    Tendsto (fun z : ℝ => (G.sizeTiltExpectedSize (fun R p => Q R p ^ β) z s).toReal)
      (𝓝[<] xP) atTop := by
  have hω : ∀ T (p : G.Production T), 0 ≤ (fun R p => Q R p ^ β) T p :=
    fun T p => (Real.rpow_pos_of_pos (hQ T p) β).le
  have hQβ : G.IsPositiveLaw (fun R p => Q R p ^ β) := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  have hT := tendsto_sizeTiltExpectedSize_wall hω s xP hW
  have hfin : ∀ᶠ z : ℝ in 𝓝[<] xP,
      G.sizeTiltExpectedSize (fun R p => Q R p ^ β) z s ≠ ⊤ := by
    filter_upwards [Ioo_mem_nhdsLT hxP] with z hz
    have hz0 : 0 < z := hz.1
    refine sizeTiltExpectedSize_ne_top_of_lt_sizeWall hz0.le ?_
      (sizeTransform_ne_zero_of_isPositiveLaw hprod hQβ hz0 s)
    rw [hW]
    exact (ENNReal.ofReal_lt_ofReal_iff hxP).2 hz.2
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hfin, hT.eventually (lt_mem_nhds (show ENNReal.ofReal b < ⊤ from
    ENNReal.ofReal_lt_top))] with z h1 h2
  exact (ENNReal.ofReal_le_iff_le_toReal h1).1 h2.le

omit [DecidableEq V] in
/-- A coordinate sum of tables is continuous. -/
lemma continuous_flowRowMass (R : V) [Fintype (G.Production R)] :
    Continuous fun μ : (Σ R : V, G.Production R) → ℝ => ∑ p : G.Production R, μ ⟨R, p⟩ :=
  continuous_finsetSum _ fun _ _ => continuous_apply _

omit [DecidableEq V] in
/-- **The value of a nonnegative table in continuous form**:
`V_β(μ) = Σ_e negMulLog μ_e − Σ_R negMulLog π_R + β L(μ)`. -/
lemma flowValue_eq_negMulLog (Q : G.ProdFun) (β : ℝ) {μ : (Σ R : V, G.Production R) → ℝ}
    (hμ : ∀ e, 0 ≤ μ e) :
    flowValue Q β μ = ∑ e, Real.negMulLog (μ e) - ∑ R, Real.negMulLog (flowRowMass μ R)
      + β * flowLogMean Q μ := by
  have hπ : ∀ e, μ e ≠ 0 → 0 < flowRowMass μ e.1 := fun e he =>
    lt_of_lt_of_le (lt_of_le_of_ne (hμ e) (Ne.symm he))
      (Finset.single_le_sum (f := fun p => μ ⟨e.1, p⟩) (fun _ _ => hμ _) (Finset.mem_univ e.2))
  have h1 : ∑ e, μ e * Real.log (μ e / flowRowMass μ e.1)
      = ∑ e, μ e * Real.log (μ e) - ∑ e, μ e * Real.log (flowRowMass μ e.1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : μ e = 0
    · simp [he]
    · rw [Real.log_div he (hπ e he).ne']
      ring
  have h2 := sum_flowRowMass (fun R => Real.log (flowRowMass μ R)) μ
  rw [flowValue, flowEntropy, h1, h2]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

omit [DecidableEq V] in
/-- **The lower bound**: at strictly positive rows on a productive skeleton, with infinitely many
derivations from `s`, some flow table from `s` has value at least the census pressure. -/
theorem exists_flowTable_pressure_le (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (β : ℝ) {s : V} (hinf : Infinite (G.Derivation s)) :
    ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s β ≤ ((flowValue Q β μ : ℝ) : EReal) := by
  classical
  have hW : G.IsPositiveLaw (fun R p => Q R p ^ β) := fun R p => Real.rpow_pos_of_pos (hQ R p) β
  have htop := sizeWall_ne_top_of_infinite hW hinf
  have hpos := sizeWall_pos (G := G) (fun R p => (hW R p).le) s
  obtain ⟨xP, hxP⟩ : ∃ xP : ℝ, G.sizeWall (fun R p => Q R p ^ β) s = ENNReal.ofReal xP :=
    ⟨_, (ENNReal.ofReal_toReal htop).symm⟩
  have hxpos : 0 < xP := by
    rw [hxP] at hpos
    exact ENNReal.ofReal_pos.1 hpos
  rw [pressure_eq_pressure_rpow hQ, pressure_one_eq_neg_log_of_sizeWall_eq hxpos hxP]
  set Nf : ℝ → ℝ := fun z => (G.sizeTiltExpectedSize (fun R p => Q R p ^ β) z s).toReal with hNf
  set zk : ℕ → ℝ := fun k => xP * (((k : ℝ) + 1) / ((k : ℝ) + 2)) with hzk
  have hzk_pos : ∀ k, 0 < zk k := fun k => by positivity
  have hzk_lt : ∀ k, zk k < xP := fun k => by
    rw [hzk]
    have : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hzk_mono : Monotone zk := by
    intro a b hab
    have : ((a : ℝ) + 1) / ((a : ℝ) + 2) ≤ ((b : ℝ) + 1) / ((b : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      nlinarith
    exact mul_le_mul_of_nonneg_left this hxpos.le
  have hzk_tend : Tendsto zk atTop (𝓝[<] xP) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hzk_lt⟩
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have : (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) = fun k : ℕ => 1 - 1 / ((k : ℝ) + 2) := by
        funext k; field_simp; ring
      rw [this]
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1) |>.congr (fun k => by simp; ring_nf)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa [hzk] using h1.const_mul xP
  have hlt : ∀ k, ENNReal.ofReal (zk k) < G.sizeWall (fun R p => Q R p ^ β) s := fun k => by
    rw [hxP, ENNReal.ofReal_lt_ofReal_iff hxpos]; exact hzk_lt k
  choose μk hμ0 hμ1 hμsupp hNpos hdef hval using fun k =>
    exists_tiltTable hprod hQ β (hzk_pos k) (hlt k)
  have hN : Tendsto (fun k => Nf (zk k)) atTop atTop :=
    (tendsto_tiltExpectedSize hprod hQ β hxpos hxP).comp hzk_tend
  have hmem : ∀ k, μk k ∈ Set.Icc (0 : (Σ R : V, G.Production R) → ℝ) 1 := fun k => by
    refine ⟨fun e => hμ0 k e, fun e => ?_⟩
    calc μk k e ≤ ∑ e', μk k e' :=
          Finset.single_le_sum (f := μk k) (fun e' _ => hμ0 k e') (Finset.mem_univ e)
      _ = 1 := hμ1 k
  obtain ⟨μ, hμmem, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hcoord : ∀ e, Tendsto (fun k => μk (φ k) e) atTop (𝓝 (μ e)) := fun e =>
    (continuous_apply e).continuousAt.tendsto.comp hlim
  have hNφ : Tendsto (fun k => Nf (zk (φ k))) atTop atTop := hN.comp hφ.tendsto_atTop
  have hinv : Tendsto (fun k => (Nf (zk (φ k)))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNφ
  have hnn : ∀ e, 0 ≤ μ e := fun e => hμmem.1 e
  have hsum : ∑ e, μ e = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun e _ => hcoord e)
      (by simp [hμ1])
  have hsupp : ∀ e, μ e ≠ 0 → e.1 = s ∨ Condensation.ReachByStep G s e.1 := by
    intro e he
    by_contra hne
    apply he
    refine tendsto_nhds_unique (hcoord e) ?_
    have : ∀ k, μk (φ k) e = 0 := fun k => by
      by_contra h; exact hne (hμsupp _ e h)
    simp [this]
  have hflow : ∀ S, ∑ p : G.Production S, μ ⟨S, p⟩ = ∑ e, μ e * (G.mult e.1 e.2 S : ℝ) := by
    intro S
    have hA : Tendsto (fun k => ∑ p : G.Production S, μk (φ k) ⟨S, p⟩ -
        ∑ e, μk (φ k) e * (G.mult e.1 e.2 S : ℝ)) atTop
        (𝓝 (∑ p : G.Production S, μ ⟨S, p⟩ - ∑ e, μ e * (G.mult e.1 e.2 S : ℝ))) :=
      (tendsto_finsetSum _ fun p _ => hcoord ⟨S, p⟩).sub
        (tendsto_finsetSum _ fun e _ => (hcoord e).mul_const _)
    have hB : Tendsto (fun k => ∑ p : G.Production S, μk (φ k) ⟨S, p⟩ -
        ∑ e, μk (φ k) e * (G.mult e.1 e.2 S : ℝ)) atTop (𝓝 0) := by
      have : (fun k => ∑ p : G.Production S, μk (φ k) ⟨S, p⟩ -
          ∑ e, μk (φ k) e * (G.mult e.1 e.2 S : ℝ))
          = fun k => if S = s then (Nf (zk (φ k)))⁻¹ else 0 := funext fun k => hdef (φ k) S
      rw [this]
      by_cases hS : S = s
      · simpa [hS] using hinv
      · simp [hS]
    have := tendsto_nhds_unique hA hB
    linarith
  refine ⟨μ, ⟨hnn, hsum, hsupp, hflow⟩, ?_⟩
  -- the value
  have hvcont : Tendsto (fun k => flowValue Q β (μk (φ k))) atTop (𝓝 (flowValue Q β μ)) := by
    have hc : Continuous fun μ' : (Σ R : V, G.Production R) → ℝ => ∑ e, Real.negMulLog (μ' e)
        - ∑ R, Real.negMulLog (∑ p : G.Production R, μ' ⟨R, p⟩)
        + β * ∑ e, μ' e * Real.log (Q e.1 e.2) := by
      refine ((continuous_finsetSum _ fun e _ =>
          Real.continuous_negMulLog.comp (continuous_apply e)).sub
        (continuous_finsetSum _ fun R _ => Real.continuous_negMulLog.comp
          (continuous_flowRowMass R))).add
        (continuous_const.mul (continuous_finsetSum _ fun e _ =>
          (continuous_apply e).mul continuous_const))
    have h := (hc.tendsto μ).comp hlim
    have e1 : ∀ μ' : (Σ R : V, G.Production R) → ℝ, (∀ e, 0 ≤ μ' e) → flowValue Q β μ' =
        ∑ e, Real.negMulLog (μ' e) - ∑ R, Real.negMulLog (∑ p : G.Production R, μ' ⟨R, p⟩)
        + β * ∑ e, μ' e * Real.log (Q e.1 e.2) := fun μ' h0 => flowValue_eq_negMulLog Q β h0
    rw [e1 μ hnn]
    exact h.congr fun k => (e1 _ (hμ0 _)).symm
  -- the lower bound along the sequence
  set c : ℝ := Real.log (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) (zk 0) s).toReal
  have hlow : ∀ k, -Real.log (zk k) + c / Nf (zk k) ≤ flowValue Q β (μk k) := by
    intro k
    rw [hval k]
    have hfin : ∀ j, BranchingGap.sizeTransform G (fun R p => Q R p ^ β) (zk j) s ≠ ⊤ := fun j =>
      sizeTransform_ne_top_of_lt_sizeWall (hlt j)
    have hmono : (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) (zk 0) s).toReal ≤
        (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) (zk k) s).toReal :=
      ENNReal.toReal_mono (hfin k)
        (BranchingGap.sizeTransform_mono G _ (hzk_mono (Nat.zero_le k)) s)
    have hpos0 : 0 < (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) (zk 0) s).toReal :=
      ENNReal.toReal_pos (sizeTransform_ne_zero_of_isPositiveLaw hprod hW (hzk_pos 0) s) (hfin 0)
    have := Real.log_le_log hpos0 hmono
    have hNk : 0 < Nf (zk k) := hNpos k
    have := div_le_div_of_nonneg_right this hNk.le
    simp only [hNf] at *
    linarith
  have hlowlim : Tendsto (fun k => -Real.log (zk (φ k)) + c / Nf (zk (φ k))) atTop
      (𝓝 (-Real.log xP + 0)) := by
    have h1 : Tendsto (fun k => zk (φ k)) atTop (𝓝 xP) :=
      (tendsto_nhdsWithin_iff.1 hzk_tend).1.comp hφ.tendsto_atTop
    exact (((Real.continuousAt_log hxpos.ne').tendsto.comp h1).neg).add
      (tendsto_const_nhds.div_atTop hNφ)
  have hfinal := le_of_tendsto_of_tendsto' hlowlim hvcont fun k => hlow (φ k)
  rw [add_zero] at hfinal
  exact_mod_cast hfinal

omit [DecidableEq V] in
/-- With finitely many derivations from `s` the strata vanish eventually and the pressure is `⊥`. -/
lemma pressure_eq_bot_of_finite (Q : G.ProdFun) (β : ℝ) {s : V} (hfin : Finite (G.Derivation s)) :
    G.pressure Q s β = ⊥ := by
  obtain ⟨N, hN⟩ :=
    (Set.finite_range (fun τ : G.Derivation s => DerivationLaw.nodeCount τ)).bddAbove
  have hzero : ∀ n, N < n → G.strataSum Q s n β = 0 := fun n hn => by
    rw [strataSum_eq]
    refine ENNReal.tsum_eq_zero.2 fun τ => if_neg ?_
    have h1 : DerivationLaw.nodeCount τ ≤ N := hN ⟨τ, rfl⟩
    omega
  rw [pressure_eq]
  refine le_bot_iff.1 ?_
  rw [← ExpGrowth.expGrowthSup_zero]
  refine ExpGrowth.expGrowthSup_eventually_monotone (eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩)
  change G.strataSum Q s n β ≤ 0
  rw [hzero n (by omega)]

omit [DecidableEq V] in
/-- **The census pressure is the maximum of `V_β` over the flow polytope.** On a productive
skeleton at strictly positive rows, for every order `β` and start `s`: every flow table from `s`
has `V_β ≤ 𝒫_s(β)`; if a flow table exists the pressure is attained at one; the polytope is empty
exactly when `s` has finitely many derivations (and then `𝒫_s(β) = ⊥`); so
`𝒫_s(β) = sup_μ V_β(μ)` in `EReal`. -/
theorem pressure_eq_max_flowValue (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (β : ℝ) (s : V) :
    (∀ μ, IsFlowTable G s μ → ((flowValue Q β μ : ℝ) : EReal) ≤ G.pressure Q s β) ∧
    ((∃ μ, IsFlowTable G s μ) →
      ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s β = ((flowValue Q β μ : ℝ) : EReal)) ∧
    ((¬ ∃ μ, IsFlowTable G s μ) ↔ Finite (G.Derivation s)) ∧
    G.pressure Q s β = ⨆ (μ : (Σ R : V, G.Production R) → ℝ) (_ : IsFlowTable G s μ),
      ((flowValue Q β μ : ℝ) : EReal) := by
  have hup : ∀ μ, IsFlowTable G s μ → ((flowValue Q β μ : ℝ) : EReal) ≤ G.pressure Q s β :=
    fun μ hμ => flowValue_le_pressure hprod hQ β hμ
  by_cases hinf : Infinite (G.Derivation s)
  · obtain ⟨μ0, hμ0, hle⟩ := exists_flowTable_pressure_le hprod hQ β hinf
    have heq : G.pressure Q s β = ((flowValue Q β μ0 : ℝ) : EReal) := le_antisymm hle (hup μ0 hμ0)
    refine ⟨hup, fun _ => ⟨μ0, hμ0, heq⟩, ?_, ?_⟩
    · constructor
      · intro h; exact absurd ⟨μ0, hμ0⟩ h
      · intro h; exact absurd h (not_finite_iff_infinite.2 hinf)
    · refine le_antisymm (hle.trans (le_iSup₂ (f := fun μ (_ : IsFlowTable G s μ) =>
        ((flowValue Q β μ : ℝ) : EReal)) μ0 hμ0)) (iSup₂_le hup)
  · have hfin : Finite (G.Derivation s) := not_infinite_iff_finite.1 hinf
    have hbot := pressure_eq_bot_of_finite Q β hfin
    have hempty : ¬ ∃ μ, IsFlowTable G s μ := fun ⟨μ, hμ⟩ => by
      have := hup μ hμ
      rw [hbot] at this
      exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot _)
    refine ⟨hup, fun h => absurd h hempty, ⟨fun _ => hfin, fun _ => hempty⟩, ?_⟩
    rw [hbot]
    exact (le_bot_iff.1 (iSup₂_le fun μ h => absurd ⟨μ, h⟩ hempty)).symm

omit [DecidableEq V] in
/-- **The divergence is the negative of entropy and mean log-probability**:
`D(μ) = −h(μ) − L(μ)`, for any rows `Q` (the Kullback–Leibler form
`Σ_R π(R) KL(μ(·|R)/π(R) ‖ Q(·|R))` holds where `Q` is proper and positive). -/
lemma flowDivergence_eq_neg_flowEntropy_sub_flowLogMean (Q : G.ProdFun)
    (μ : (Σ R : V, G.Production R) → ℝ) :
    flowDivergence Q μ = -flowEntropy μ - flowLogMean Q μ := by
  simp only [flowDivergence, flowEntropy, flowLogMean, mul_sub, Finset.sum_sub_distrib]
  ring

omit [DecidableEq V] in
/-- **The value in entropy and divergence form**: `V_β = (1 − β) h − β D`. -/
lemma flowValue_eq_entropy_sub_divergence (Q : G.ProdFun) (β : ℝ)
    (μ : (Σ R : V, G.Production R) → ℝ) :
    flowValue Q β μ = (1 - β) * flowEntropy μ - β * flowDivergence Q μ := by
  rw [flowDivergence_eq_neg_flowEntropy_sub_flowLogMean, flowValue]
  ring

omit [DecidableEq V] in
/-- At `β = 0` the stratum sum counts derivations of each size. -/
lemma strataSum_order_zero (Q : G.ProdFun) (s : V) (n : ℕ) :
    G.strataSum Q s n 0 =
      ∑' τ : G.Derivation s, if DerivationLaw.nodeCount τ = n then 1 else 0 := by
  rw [strataSum_eq]
  refine tsum_congr fun τ => ?_
  split_ifs <;> simp

omit [DecidableEq V] in
/-- **Reading (a), `β = 0`: the census growth rate is the maximal entropy.** The growth rate `limsup
(1/n) ln |Der_n(s)|` is `𝒫_s(0)`; it is bounded below by every flow table's entropy, attained when a
flow table exists, and the supremum in `EReal`. Here `G` is productive and `Q` strictly positive. -/
theorem pressure_zero_eq_max_flowEntropy (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (s : V) :
    (∀ μ, IsFlowTable G s μ → ((flowEntropy μ : ℝ) : EReal) ≤ G.pressure Q s 0) ∧
    ((∃ μ, IsFlowTable G s μ) →
      ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s 0 = ((flowEntropy μ : ℝ) : EReal)) ∧
    G.pressure Q s 0 = ⨆ (μ : (Σ R : V, G.Production R) → ℝ) (_ : IsFlowTable G s μ),
      ((flowEntropy μ : ℝ) : EReal) := by
  have hv : ∀ μ, flowValue Q 0 μ = flowEntropy μ := fun μ => by simp [flowValue]
  obtain ⟨h1, h2, -, h4⟩ := pressure_eq_max_flowValue hprod hQ 0 s
  simp only [hv] at h1 h2 h4
  exact ⟨h1, h2, h4⟩

omit [DecidableEq V] in
/-- **Reading (b), `β = 1`: the size law's decay rate is `−min D`.** The rate `limsup (1/n) ln Q(|τ|
= n)` is `𝒫_s(1)`; every flow table has `−D(μ) ≤ 𝒫_s(1)`, equality is attained when a flow table
exists, and `𝒫_s(1) = sup (−D)` in `EReal`. Here `G` is productive and `Q` strictly positive. -/
theorem pressure_one_eq_neg_min_flowDivergence (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (s : V) :
    (∀ μ, IsFlowTable G s μ → ((-flowDivergence Q μ : ℝ) : EReal) ≤ G.pressure Q s 1) ∧
    ((∃ μ, IsFlowTable G s μ) →
      ∃ μ, IsFlowTable G s μ ∧ G.pressure Q s 1 = ((-flowDivergence Q μ : ℝ) : EReal) ∧
        ∀ ν, IsFlowTable G s ν → flowDivergence Q μ ≤ flowDivergence Q ν) ∧
    G.pressure Q s 1 = ⨆ (μ : (Σ R : V, G.Production R) → ℝ) (_ : IsFlowTable G s μ),
      ((-flowDivergence Q μ : ℝ) : EReal) := by
  have hv : ∀ μ, flowValue Q 1 μ = -flowDivergence Q μ := fun μ => by
    rw [flowValue_eq_entropy_sub_divergence]; ring
  obtain ⟨h1, h2, -, h4⟩ := pressure_eq_max_flowValue hprod hQ 1 s
  simp only [hv] at h1 h2 h4
  refine ⟨h1, fun hne => ?_, h4⟩
  obtain ⟨μ, hμ, heq⟩ := h2 hne
  refine ⟨μ, hμ, heq, fun ν hν => ?_⟩
  have h' := EReal.coe_le_coe_iff.1 (heq ▸ h1 ν hν)
  linarith

end Attainment

end Skeleton

end PricedGrammars
