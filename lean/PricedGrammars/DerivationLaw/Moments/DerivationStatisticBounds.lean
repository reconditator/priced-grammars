/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Visitation.VisitCountReward
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.CorpusCounts

/-!
# Pathwise bounds on derivation statistics

Bounds on the statistics a corpus is read through, for every complete derivation: accumulated
rewards are monotone and homogeneous in the reward; the subtree charges are at most the number of
visits times the accumulated charge; production counts and visits are at most the size; the piece
of a derivation accumulates no more than the derivation. Under the derivation law of a proper
subcritical assignment every statistic dominated by a power of the size is square integrable (the
size has moments of every order).

## Main results

* `Skeleton.derivAccum_mono`, `Skeleton.derivAccum_const_mul` — monotonicity and
  homogeneity of accumulated rewards.
* `Skeleton.derivFringeTotal_le_visits_mul_derivAccum` — the sum over the `S`-labelled subtrees of a
  statistic that is at most the accumulated reward is at most the number of `S`-nodes times the
  reward of the whole derivation.
* `Skeleton.accumulatedCharge_eq_derivAccum` — the accumulated charge as an accumulated
  reward.
* `Skeleton.derivAccum_piece_le`, `Skeleton.pieceAccumulatedCharge_le` — the piece
  accumulates no more than the derivation.
* `Skeleton.derivProductionCount_le_size`, `Skeleton.derivVisits_le_size`,
  `Skeleton.derivAccum_chargeStat_le`, `Skeleton.derivFringeTotal_le_sq_size` — size
  bounds.
* `Skeleton.memLp_two_of_le_pow_size` — square integrability of statistics dominated by a
  power of the size.

## Modeling decisions

* **The size is the accumulated unit charge**, `Σ_{nodes} 1`, whose real reading is the path
  statistic of the unit function; its moments come from the exponential moment of the
  size of a subcritical derivation.

## Scope

Pathwise inequalities and one integrability consequence; no expectation is computed here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The accumulated reward is monotone in the reward.** -/
theorem derivAccum_mono {r r' : ∀ T : V, G.Production T → ℝ≥0∞} (h : ∀ T q, r T q ≤ r' T q) {R : V}
    (w : G.Derivation R) : derivAccum r w ≤ derivAccum r' w := by
  induction w with
  | @node R p ch ih =>
    change r R p + ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2) ≤
      r' R p + ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r' (ch c.1 c.2)
    exact add_le_add (h R p) (Finset.sum_le_sum fun c _ => ih c.1 c.2)

/-- **The accumulated reward scales with the reward.** -/
theorem derivAccum_const_mul (c : ℝ≥0∞) (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (w : G.Derivation R) : derivAccum (fun T q => c * r T q) w = c * derivAccum r w := by
  induction w with
  | @node R p ch ih =>
    change c * r R p + ∑ x : Σ U : V, Fin (G.mult R p U), derivAccum (fun T q => c * r T q)
      (ch x.1 x.2) = c * (r R p + ∑ x : Σ U : V, Fin (G.mult R p U), derivAccum r (ch x.1 x.2))
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => ih x.1 x.2)

variable [DecidableEq V]

/-- **The subtree totals are bounded by the visits times the total.** If a statistic of
derivations is at most the reward accumulated in the derivation, then its sum over the
`S`-labelled subtrees of a derivation is at most the number of `S`-nodes times the reward
accumulated in the whole derivation. -/
theorem derivFringeTotal_le_visits_mul_derivAccum {χ : ∀ T : V, G.Derivation T → ℝ≥0∞}
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (hχ : ∀ T (u : G.Derivation T), χ T u ≤ derivAccum r u)
    (S : V) {R : V} (w : G.Derivation R) :
    derivFringeTotal χ S w ≤ derivVisits G w S * derivAccum r w := by
  induction w with
  | @node R p ch ih =>
    rw [derivFringeTotal_node, CountFlow.derivVisits_node]
    have hA : ∀ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2) ≤
        derivAccum r (Derivation.node p ch) := fun c => by
      change derivAccum r (ch c.1 c.2) ≤
        r R p + ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2)
      exact le_add_left (Finset.single_le_sum (f := fun c => derivAccum r (ch c.1 c.2))
        (fun _ _ => zero_le) (Finset.mem_univ c))
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ?_ (Finset.sum_le_sum fun c _ => (ih c.1 c.2).trans
      (mul_le_mul_right (hA c) _))
    by_cases h : R = S
    · subst h
      simp only [if_true]
      rw [one_mul]
      exact hχ _ _
    · simp [h, Ne.symm h]

omit [DecidableEq V] in
/-- The accumulated charge is the accumulated charge reward. -/
theorem accumulatedCharge_eq_derivAccum (γ : G.ProdFun) :
    G.accumulatedCharge γ = fun _ u => derivAccum (chargeStat γ) u :=
  funext fun _ => funext fun u => AccumulatedRewardMoments.derivTotalStat_eq_derivAccum _ u

/-- **The piece accumulates no more than the derivation.** The reward accumulated over the piece
of a derivation (the nodes reached without crossing a component boundary) is at most the reward
accumulated over the whole derivation. -/
theorem derivAccum_piece_le (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} (u : G.Derivation R) :
    derivAccum (G := Condensation.cutGraph G) r (G.piece u) ≤ derivAccum r u := by
  induction u with
  | @node R p ch ih =>
    rw [piece_node]
    change r R p + ∑ c : Σ U : V, Fin ((Condensation.cutGraph G).mult R p U),
        derivAccum (G := Condensation.cutGraph G) r
          ((fun S i => if hS : S ∈ Condensation.component G R then
            G.piece (ch S (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i))
          else (Fin.cast (Condensation.cutGraph_mult_of_not_mem G p hS) i).elim0 :
            ∀ S, Fin ((Condensation.cutGraph G).mult R p S) →
              (Condensation.cutGraph G).Derivation S) c.1 c.2) ≤
      r R p + ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2)
    refine add_le_add le_rfl ?_
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S ∈ Condensation.component G R
    · simp only [dif_pos hS]
      calc ∑ i : Fin ((Condensation.cutGraph G).mult R p S),
            derivAccum (G := Condensation.cutGraph G) r
              (G.piece (ch S (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i)))
          ≤ ∑ i : Fin ((Condensation.cutGraph G).mult R p S),
              derivAccum r (ch S (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i)) :=
            Finset.sum_le_sum fun i _ => ih S _
        _ = ∑ j : Fin (G.mult R p S), derivAccum r (ch S j) :=
            Fintype.sum_equiv (finCongr (Condensation.cutGraph_mult_of_mem G p hS)) _ _
              fun _ => rfl
    · have hE : IsEmpty (Fin ((Condensation.cutGraph G).mult R p S)) := by
        rw [Condensation.cutGraph_mult_of_not_mem G p hS]
        infer_instance
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact zero_le

/-- **The production count is at most the size.** -/
theorem derivProductionCount_le_size {T : V} (p : G.Production T) {R : V} (w : G.Derivation R) :
    derivProductionCount G p w ≤ derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w := by
  classical
  rw [AccumulatedRewardMoments.derivProductionCount_eq_derivAccum]
  refine derivAccum_mono (fun U q => ?_) w
  simp only [productionIndicator, chargeStat, ENNReal.ofReal_one]
  split_ifs <;> simp

/-- **The number of visits to a rule is at most the size.** -/
theorem derivVisits_le_size {S : V} {R : V} (w : G.Derivation R) :
    derivVisits G w S ≤ derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w := by
  rw [VisitCountReward.derivVisits_eq_derivAccum]
  refine derivAccum_mono (fun U q => ?_) w
  simp only [VisitCountReward.visitStat, chargeStat, ENNReal.ofReal_one]
  split_ifs <;> simp

omit [DecidableEq V] in
/-- **The accumulated charge is at most a bound of the charge times the size.** -/
theorem derivAccum_chargeStat_le {γ : G.ProdFun} {c : ℝ} (hc : ∀ T (q : G.Production T), γ T q ≤ c)
    {R : V} (w : G.Derivation R) :
    derivAccum (chargeStat γ) w ≤
      ENNReal.ofReal c * derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w := by
  rw [← derivAccum_const_mul]
  refine derivAccum_mono (fun U q => ?_) w
  simp only [chargeStat, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_le_ofReal (hc U q)

/-- **The subtree charge is at most `c·size²`** on a grammar, for any bound `c` of the
charge and any statistic dominated by the accumulated charge. -/
theorem derivFringeTotal_le_sq_size {γ : G.ProdFun} {c : ℝ}
    (hc : ∀ T (q : G.Production T), γ T q ≤ c) {χ : ∀ T : V, G.Derivation T → ℝ≥0∞}
    (hχ : ∀ T (u : G.Derivation T), χ T u ≤ derivAccum (chargeStat γ) u) (S : V) {R : V}
    (w : G.Derivation R) :
    derivFringeTotal χ S w ≤ ENNReal.ofReal c *
      derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w ^ 2 := by
  refine (derivFringeTotal_le_visits_mul_derivAccum _ hχ S w).trans ?_
  calc derivVisits G w S * derivAccum (chargeStat γ) w
      ≤ derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w *
          (ENNReal.ofReal c * derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w) :=
        mul_le_mul' (derivVisits_le_size w) (derivAccum_chargeStat_le hc w)
    _ = _ := by ring

/-- The piece charge is dominated by the accumulated charge. -/
theorem pieceAccumulatedCharge_le (γ : G.ProdFun) (T : V) (u : G.Derivation T) :
    G.pieceAccumulatedCharge γ T u ≤ derivAccum (chargeStat γ) u := by
  rw [pieceAccumulatedCharge_apply, AccumulatedRewardMoments.derivTotalStat_eq_derivAccum]
  exact derivAccum_piece_le (chargeStat γ) u

/-- **Square integrability of statistics dominated by a power of the size.** Under the derivation
law of a proper subcritical assignment, a statistic at most `c·size^k` has a finite second
moment. -/
theorem memLp_two_of_le_pow_size {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} {χ : G.Derivation R → ℝ≥0∞} {c : ℝ} (k : ℕ)
    (hχ : ∀ w, χ w ≤ ENNReal.ofReal c * derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w ^ k) :
    MemLp (fun w => (χ w).toReal) 2 (G.derivationMeasure Q hQ R) := by
  set s : G.Derivation R → ℝ := fun w => Derivation.pathStat (fun _ _ => (1 : ℝ)) w with hs
  have hs0 : ∀ w, 0 ≤ s w := fun w =>
    ChargeStatistic.pathStat_nonneg (fun _ _ => zero_le_one) w
  have hmeas : ∀ f : G.Derivation R → ℝ, AEStronglyMeasurable f (G.derivationMeasure Q hQ R) :=
    fun f => (Measurable.of_discrete (f := f)).aestronglyMeasurable
  have hsq : MemLp (fun w => s w ^ k) 2 (G.derivationMeasure Q hQ R) := by
    rw [memLp_two_iff_integrable_sq (hmeas _)]
    refine (G.integrable_pow_pathStat Q hQ hsub (fun _ _ => (1 : ℝ)) R (k * 2)).congr ?_
    exact Filter.Eventually.of_forall fun w => by simp only [hs]; rw [pow_mul]
  refine (hsq.const_mul |c|).of_le (hmeas _) (Filter.Eventually.of_forall fun w => ?_)
  have hsz : derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w = ENNReal.ofReal (s w) :=
    ChargeStatistic.derivAccum_chargeStat_eq (fun _ _ => zero_le_one) w
  have hle : (χ w).toReal ≤ |c| * s w ^ k := by
    have h1 : χ w ≤ ENNReal.ofReal (|c| * s w ^ k) := by
      refine (hχ w).trans ?_
      rw [hsz, ← ENNReal.ofReal_pow (hs0 w), ENNReal.ofReal_mul (abs_nonneg c)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self c)) _
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (abs_nonneg c) (pow_nonneg (hs0 w) k)) h1
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (mul_nonneg (abs_nonneg c) (pow_nonneg (hs0 w) k))]
  exact hle

open scoped NNReal in
/-- **The accumulated charge of a nonnegative function in place of the charge is the real
accumulated statistic** of the derivation, read through `ENNReal.ofReal`. -/
theorem accumulatedCharge_eq_ofReal_pathStat {W : Type*} [Fintype W]
    (H : PricedGrammars.Skeleton W) {γ : H.ProdFun}
    (hγ : ∀ (R : W) (p : H.Production R), (0 : ℝ) ≤ γ R p) {R : W} (t : H.Derivation R) :
    H.accumulatedCharge γ R t = ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.pathStat γ t) := by
  rw [accumulatedCharge_eq_derivAccum]
  exact ChargeStatistic.derivAccum_chargeStat_eq hγ t

end Skeleton

end PricedGrammars
