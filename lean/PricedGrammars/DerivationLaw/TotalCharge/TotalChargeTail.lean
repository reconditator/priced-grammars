/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantOnLaw
import PricedGrammars.Classical.Probability.LaplaceTransformTail
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The tail of the total charge of a derivation

At a proper law `Q` and a nonnegative charge `γ`, the total charge `Γ^γ(τ)` of a derivation `τ` from
a rule `R` of critical height `h(R) ≥ 1` has the tail

`x ^ a Q_R(Γ^γ > x) → q_R c^γ(R) / Γ(1 − a)`, `a = 2^{−h(R)}`,

as the real `x` tends to infinity: `q_R` is the finishing probability, `c^γ` the charge constant and
`Γ(1 − a)` a value of the gamma function. At a rule of critical height zero the tail is at most
exponential. The charge constant is positive at a rule of positive critical height as soon as every
critical class of height one that finishes surely has a production of positive probability at which
the charge is positive. This holds at the surprisal charge `−log Q(p|R)`
(`PricedGrammars.Skeleton.codeStat`), whose total over a derivation of positive probability is minus
the logarithm of its probability.

## Main results

* `PricedGrammars.Skeleton.tendsto_rpow_mul_tail_pathStat` — the tail at positive critical height,
  at a nonnegative charge.
* `PricedGrammars.Skeleton.exists_exp_tail_pathStat` — an exponential bound of the tail at critical
  height zero, at every real-valued charge.
* `PricedGrammars.Skeleton.chargeConstant_pos_of_one_le_criticalHeight`,
  `PricedGrammars.Skeleton.chargeConstant_codeStat_pos` — at positive critical height the charge
  constant is positive, under the condition above and at the surprisal charge.
* `PricedGrammars.Skeleton.prob_eq_exp_neg_pathStat_codeStat` — a derivation of positive probability
  has probability `e^{−Γ^s(τ)}`, `s` the surprisal charge.

## Modeling decisions

* The tails are sums over the finite derivations with the probabilities of the law; the mass of the
  derivations that never finish is not in them.
* The surprisal charge of a production of probability zero is `0`; no derivation of positive
  probability applies one.

## Scope

* At critical height zero only an upper bound is stated. No rate is given at positive critical
  height.
* No positivity of the charge constant is claimed at a charge that vanishes on a critical class of
  height one.

## Tags

total charge, tail, surprisal charge, critical class, critical height
-/

@[expose] public section

open Filter Matrix Topology PricedGrammars.DepthTail PricedGrammars.DerivationLaw
open scoped ENNReal

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- A derivation `τ` of positive probability has probability `e^{−Γ^s(τ)}`, `Γ^s(τ)` its total
charge at the surprisal charge `s`. Here `Q` is a proper law. -/
theorem prob_eq_exp_neg_pathStat_codeStat (hQ : G.IsProperLaw Q) {R : V} (τ : G.Derivation R)
    (hτ : τ.prob Q ≠ 0) : τ.prob Q = Real.exp (-τ.pathStat (G.codeStat Q)) := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.prob_node] at hτ ⊢
    have h1 := left_ne_zero_of_mul hτ
    have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hτ)
    rw [Derivation.pathStat_node, neg_add, Real.exp_add, codeStat_apply, neg_neg,
      Real.exp_log ((hQ.1 _ p).lt_of_ne' h1), ← Finset.sum_neg_distrib, Real.exp_sum]
    exact congrArg _ (Finset.prod_congr rfl fun c hc => ih c.1 c.2 (h2 c hc))

variable [DecidableEq V] (hQ : G.IsProperLaw Q)
include hQ

/-- **The tail of the total charge at positive critical height.** At a rule `R` with `h(R) ≥ 1`, for
every nonnegative charge `γ`, as the real `x` tends to infinity,
`x ^ {2^{−h(R)}} Q_R(Γ^γ > x) → q_R c^γ(R) / Γ(1 − 2^{−h(R)})`. Here `Q` is a proper law, `q_R` the
finishing probability and `c^γ` the charge constant. -/
theorem tendsto_rpow_mul_tail_pathStat {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hR : 1 ≤ G.criticalHeight Q R) :
    Tendsto (fun x : ℝ => x ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      ∑' τ : G.Derivation R, if x < τ.pathStat γ then τ.prob Q else 0) atTop
      (𝓝 (G.extinctionVector Q R * G.chargeConstant Q hQ γ R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ hR
  have hsum : HasSum (fun τ : G.Derivation R => τ.prob Q / G.extinctionVector Q R) 1 := by
    have := (summable_prob hQ R).hasSum.div_const (G.extinctionVector Q R)
    rwa [tsum_prob hQ R, div_self hq.ne'] at this
  have h := Tauberian.tendsto_rpow_mul_tsum_tail_of_laplace
    (fun τ => div_nonneg (Derivation.prob_nonneg hQ.1 τ) hq.le) hsum
    (fun τ => ChargeStatistic.pathStat_nonneg hγ τ) (a := ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹)
    (by positivity) (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega)))
    ((tendsto_one_sub_chargeTransform_div_rpow hQ hγ hq).congr fun t => by
      rw [chargeTransform, ← tsum_div_const]
      congr 3
      funext τ
      ring)
  rw [mul_div_assoc]
  refine (h.const_mul (G.extinctionVector Q R)).congr fun x => ?_
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun τ => ?_
  split_ifs
  · rw [mul_div_cancel₀ _ hq.ne']
  · rw [mul_zero]

/-- **The tail of the total charge at critical height zero is at most exponential**: for every
charge `γ`, of any real values, there are `ε > 0` and `K` with `Q_R(Γ^γ > x) ≤ K e^{−ε x}` for all
real `x` and every rule `R` with `h(R) = 0`. Here `Q` is a proper law and `h(R)` the critical
height. -/
theorem exists_exp_tail_pathStat (γ : G.ProdFun) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, ∀ R, G.criticalHeight Q R = 0 → ∀ x : ℝ,
      (∑' τ : G.Derivation R, if x < τ.pathStat γ then τ.prob Q else 0) ≤
        K * Real.exp (-(ε * x)) := by
  obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_strataSum_of_criticalHeight_eq_zero hQ
  obtain ⟨B, hB, hγB⟩ := exists_charge_le γ
  obtain ⟨s, hs1, hs2⟩ := exists_between ((one_lt_inv₀ hr0).2 hr1)
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsr : s * r < 1 := by rwa [lt_inv_comm₀ hs0 hr0, ← one_div, lt_div_iff₀ hs0, mul_comm] at hs2
  have hsr0 : 0 < s * r := mul_pos hs0 hr0
  refine ⟨Real.log s / B, div_pos (Real.log_pos hs1) hB, max K 0 * (1 - s * r)⁻¹,
    fun R hR x => ?_⟩
  have hgeo : HasSum (fun n : ℕ => max K 0 * (s * r) ^ n) (max K 0 * (1 - s * r)⁻¹) :=
    (hasSum_geometric_of_lt_one hsr0.le hsr).mul_left _
  have hT : ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q * s ^ nodeCount τ) ≤
      ENNReal.ofReal (max K 0 * (1 - s * r)⁻¹) := by
    have h1 := BranchingGap.sizeTransform_eq_tsum_strataSum Q s R
    rw [BranchingGap.sizeTransform] at h1
    rw [← hgeo.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeo.summable]
    refine (tsum_congr fun τ => ?_).trans_le (h1.trans_le (ENNReal.tsum_le_tsum fun n => ?_))
    · rw [ENNReal.ofReal_mul (Derivation.prob_nonneg hQ.1 τ), ENNReal.ofReal_pow hs0.le, mul_comm]
    · have h2 : G.strataSum Q R n 1 ≤ ENNReal.ofReal (max K 0 * r ^ n) := by
        rw [← ENNReal.ofReal_toReal (a := G.strataSum Q R n 1) (by
          rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R 0]; exact
              ENNReal.ofReal_ne_top)]
        exact ENNReal.ofReal_le_ofReal ((hK R hR n).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      calc ENNReal.ofReal s ^ n * G.strataSum Q R n 1
          ≤ ENNReal.ofReal s ^ n * ENNReal.ofReal (max K 0 * r ^ n) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_pow hs0.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
  have h0 : ∀ τ : G.Derivation R, 0 ≤ τ.prob Q * s ^ nodeCount τ := fun τ =>
    mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (by positivity)
  have hsum : Summable fun τ : G.Derivation R => τ.prob Q * s ^ nodeCount τ :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT)).congr fun τ =>
      ENNReal.toReal_ofReal (h0 τ)
  have hle : ∑' τ : G.Derivation R, τ.prob Q * s ^ nodeCount τ ≤ max K 0 * (1 - s * r)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 hsum] at hT
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (le_max_right _ _) (inv_nonneg.2 (by linarith)))).1 hT
  have hexp : Real.exp (-(Real.log s / B * x)) = s ^ (-(x / B)) := by
    rw [Real.rpow_def_of_pos hs0]
    congr 1
    ring
  have hterm : ∀ τ : G.Derivation R, (if x < τ.pathStat γ then τ.prob Q else 0) ≤
      τ.prob Q * s ^ nodeCount τ * s ^ (-(x / B)) := fun τ => by
    split_ifs with h
    · rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hs0]
      refine le_mul_of_one_le_right (Derivation.prob_nonneg hQ.1 τ)
        (Real.one_le_rpow hs1.le ?_)
      have h2 := h.trans_le (τ.pathStat_le_mul_nodeCount fun u _ => hγB u.1 u.2)
      have h3 : x / B < nodeCount τ := by rwa [div_lt_iff₀' hB]
      linarith
    · exact mul_nonneg (h0 τ) (Real.rpow_nonneg hs0.le _)
  rw [hexp]
  calc (∑' τ : G.Derivation R, if x < τ.pathStat γ then τ.prob Q else 0)
      ≤ ∑' τ : G.Derivation R, τ.prob Q * s ^ nodeCount τ * s ^ (-(x / B)) :=
        ((summable_prob hQ R).of_nonneg_of_le (fun τ => by
          split_ifs <;> simp [Derivation.prob_nonneg hQ.1 τ]) fun τ => by
            split_ifs <;> simp [Derivation.prob_nonneg hQ.1 τ]).tsum_le_tsum hterm
              (hsum.mul_right _)
    _ ≤ _ := by
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs0.le _)

/-! ### Positivity of the charge constant -/

/-- The charge constant is positive at a rule of positive critical height if the charge is positive
at some production of positive probability of every critical class of height one that finishes
surely. Here `Q` is a proper law and the charge is nonnegative. -/
theorem chargeConstant_pos_of_one_le_criticalHeight {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (h1 : ∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      ∃ R ∈ C, ∃ p, 0 < Q R p ∧ 0 < γ R p) {R : V} (hR : 1 ≤ G.criticalHeight Q R) :
    0 < G.chargeConstant Q hQ γ R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hd := fun x : V × ZMod 1 => chargeSource_nonneg hQ hγ x.1
  refine (MonotonePolySystem.isChargeConstant_chargeConstant (leastSolution_conditionedSystem hQ)
      huv
    hd).pos_of_one_le_ruleHeight (leastSolution_conditionedSystem hQ) huv hd (fun E hE hE1 => ?_)
      (hR.trans_eq (ruleHeight_conditionedSystem hQ R 0).symm)
  obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
  have hC := (isCriticalClass_conditionedSystem_iff hQ).1 hE
  obtain ⟨T, hT, p, hp, hγp⟩ := h1 C hC (by rwa [classHeight_conditionedSystem hQ hC] at hE1)
  refine ⟨(T, 0), hT, ?_⟩
  have hqT := hC.2 T hT
  rw [chargeSource, if_neg (by rw [hqT]; exact one_ne_zero)]
  refine Finset.sum_pos' (fun p _ => mul_nonneg (extinctionDualRows_nonneg hQ T p) (hγ T p))
    ⟨p, Finset.mem_univ p, mul_pos ?_ hγp⟩
  rwa [extinctionDualRows_eq_of_extinctionVector_eq_one hQ hqT]

/-- Some production of a critical class that finishes surely has a probability strictly between zero
and one. Here `Q` is a proper law. -/
theorem exists_lt_one_of_isFinishingCriticalClass {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    :
    ∃ R ∈ C, ∃ p, 0 < Q R p ∧ Q R p < 1 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  have hP : IsClassPerronPair (G.meanMatrix Q) C (u C) (v C) := huv C hC.1
  -- every rule of the class refers to the class
  have href : ∀ R ∈ C, ∃ S ∈ C, ∃ p, 0 < Q R p ∧ G.mult R p S ≠ 0 := fun R hR => by
    have h1 := congrFun hP.2.2.2.1 R
    rw [mulVec, dotProduct] at h1
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne (hP.1 R hR).2.ne')
    have hSC : S ∈ C := by
      by_contra h
      rw [blockOn_of_notMem_right h, zero_mul] at hS
      exact hS rfl
    rw [blockOn_of_mem hR hSC, meanMatrix_apply] at hS
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hS)
    exact ⟨S, hSC, p, (hQ.1 R p).lt_of_ne' (left_ne_zero_of_mul hp), fun h => by
      rw [h, Nat.cast_zero, mul_zero] at hp
      exact hp rfl⟩
  have hzero : ∀ {R : V} (τ : G.Derivation R), R ∈ C → τ.prob Q = 0 := fun {R} τ => by
    induction τ with
    | @node R p ch ih =>
      intro hR
      rw [Derivation.prob_node]
      rcases (hQ.1 R p).eq_or_lt with h | h
      · rw [← h, zero_mul]
      obtain ⟨S, hS, p', hp', hm⟩ := href R hR
      have hpp : p = p' := by
        by_contra hpne
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {p, p'})
          fun q _ _ => hQ.1 R q
        rw [Finset.sum_pair hpne, hQ.2 R] at h2
        linarith [hne R hR p h, hne R hR p' hp']
      subst hpp
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_univ (⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩ : Σ U : V, Fin (G.mult R p U)))
        (ih S _ hS))
  obtain ⟨R, hR⟩ := hC.1.1.nonempty
  have h := hC.2 R hR
  rw [← tsum_prob hQ R, tsum_congr fun τ => hzero τ hR, tsum_zero] at h
  exact zero_ne_one h

/-- **The charge constant of the surprisal charge is positive** at every rule of positive critical
height. Here `Q` is a proper law. -/
theorem chargeConstant_codeStat_pos {R : V} (hR : 1 ≤ G.criticalHeight Q R) :
    0 < G.chargeConstant Q hQ (G.codeStat Q) R := by
  refine chargeConstant_pos_of_one_le_criticalHeight hQ
    (LawVisitation.codeStat_nonneg hQ) (fun C hC _ => ?_) hR
  obtain ⟨T, hT, p, hp, hp1⟩ := exists_lt_one_of_isFinishingCriticalClass hQ hC
  exact ⟨T, hT, p, hp, neg_pos.2 (Real.log_neg hp hp1)⟩

end PricedGrammars.Skeleton
