/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CriticalChargeTail
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Witness.PathDependentWallWitness
import Mathlib.Algebra.Order.Group.DenselyOrdered
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Classical.Probability.HeavyTailOscillation
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.Witness.PathDependentWallLimitSetWitness

/-!
# Two maximal critical components: the plug-in shares oscillate

On the skeleton `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` of
`PathDependentWallWitness`, at the rows `S (r, r, 1 − 2r)`, `A (1/2, 1/2)`, `B (1/2, 1/2)` with
`0 < r < 1/2`, both components `{A}` and `{B}` are critical and both are maximal below `S`. The
plug-in's share of `⟨A⟩` at `S`, along independent records, is `3` times the charge accumulated by
the records that begin with `⟨A⟩`, over the charge accumulated by all of them. Each of the two
charges has a tail of index one half, so a single record outweighs all the earlier ones again and
again, sometimes on the side of `A` and sometimes on the side of `B`: the shares do not converge.
So `Skeleton.plugIn_finished_records_limits` cannot give convergence at a rule below which two
critical components are maximal.

## Main definitions

* `PlugInOscillationWitness.chargeWithin` — the charge of the productions that occur in the
  derivations beginning with a given production of `S`, and `0` at the others.

## Main results

* `PlugInOscillationWitness.limsup_liminf_plugIn_finished_records` — for every positive charge and
  every base, almost surely the plug-in's share of `⟨A⟩` at `S` has limit superior `3` and limit
  inferior `0`, and so has its share of `⟨B⟩`.
* `PlugInOscillationWitness.ae_not_tendsto_plugIn_finished_records` — almost surely neither share
  has a limit.
* `PlugInOscillationWitness.plugInEstimate_zero_eq` — the plug-in at `S` is a ratio of sums of
  accumulated charges; it rests on `PlugInOscillationWitness.count_mul_prodChargeFun_eq` and
  `PlugInOscillationWitness.count_mul_add_eq`, the balances at `A` and at `B`.
* `PlugInOscillationWitness.productive_skeleton`, `PlugInOscillationWitness.isProperLaw_law`,
  `PlugInOscillationWitness.extinctionVector_law` — the skeleton is productive, the rows are a
  proper law, and at them every rule finishes almost surely.
* `PlugInOscillationWitness.val_eq_of_mult_zero_ne`, `PlugInOscillationWitness.mult_eq_zero_of_ne`,
  `PlugInOscillationWitness.chargeIfRoot_eq_derivCharge`,
  `PlugInOscillationWitness.limsup_eq_and_liminf_eq` — the references of the three rules, the
  charge by the first production as an accumulated charge, and the limits of a bounded sequence.

## Modeling decisions

* **The records' law is the law given finishing**, written as the sum of point masses
  `Q(τ)/q_S`, as in `Skeleton.plugIn_finished_records_limits`. At these rows every rule finishes
  almost surely, so it is the law of the derivations.
* **Independent blocks.** The oscillation is
  `ProbabilityTheory.HeavyTail.ae_forall_frequently_mul_sum_le_of_tail`, applied to the charge of
  the records that begin with `⟨A⟩` against the charge of the others, and then to `⟨B⟩`.

## Scope

One skeleton, at every positive charge and the rows above. The corpus is unweighted and the
estimator is the plug-in on the whole skeleton.

## Tags

witness, plug-in estimator, critical component, heavy tail, oscillation
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace PricedGrammars.PlugInOscillationWitness

open Skeleton BlockLift PathDependentWallWitness

/-- The references of the start rule of the path witness skeleton: `⟨A⟩` refers only to `A`, `⟨B⟩`
only to `B`, `s` to nothing. -/
theorem val_eq_of_mult_zero_ne {p : skeleton.Production 0} {S : Fin 3}
    (h : skeleton.mult 0 p S ≠ 0) : S.val = p.val + 1 := by
  rcases production_zero_cases p with rfl | rfl | rfl <;> fin_cases S <;>
    simp [skeleton, pA, pB, ps] at h ⊢

/-- The rules `A` and `B` of the path witness skeleton refer only to themselves. -/
theorem mult_eq_zero_of_ne {R S : Fin 3} (hR : R ≠ 0) (hS : S ≠ R) (p : skeleton.Production R) :
    skeleton.mult R p S = 0 := by
  simp [skeleton, hR, hS]

/-- The charge of the productions that occur in the derivations of the path witness skeleton
beginning with `p`, and `0` at the others. -/
noncomputable def chargeWithin (γ : skeleton.ProdFun) (p : skeleton.Production 0) :
    skeleton.ProdFun := fun R q =>
  if R.val = 0 then (if q.val = p.val then γ R q else 0)
  else if R.val = p.val + 1 then γ R q else 0

/-- On the path witness skeleton the charge of the derivations beginning with `p` is the accumulated
charge of the productions that occur in them. -/
theorem chargeIfRoot_eq_derivCharge (γ : skeleton.ProdFun) (p : skeleton.Production 0)
    (τ : skeleton.Derivation 0) : chargeIfRoot γ p τ = derivCharge (chargeWithin γ p) τ := by
  classical
  obtain ⟨q, ch⟩ := τ
  have hcl : ∀ S : Fin 3, S ≠ 0 → ∀ R ∈ ({S} : Set (Fin 3)), ∀ (p : skeleton.Production R)
      (T : Fin 3), skeleton.mult R p T ≠ 0 → T ∈ ({S} : Set (Fin 3)) := by
    rintro S hS R rfl p T hT
    by_contra h
    exact hT (mult_eq_zero_of_ne hS h p)
  have hne : ∀ S : Fin 3, Fin (skeleton.mult 0 q S) → S.val = q.val + 1 := fun S i =>
    val_eq_of_mult_zero_ne (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
  rw [chargeIfRoot, derivCharge_node, derivCharge_node]
  by_cases hq : q = p
  · subst hq
    rw [if_pos (show (Derivation.node q ch).rootProduction = q from rfl)]
    refine congrArg₂ _ (by simp [chargeWithin]) (Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun i _ => ?_)
    have hS := hne S i
    have hS0 : S ≠ 0 := by rintro rfl; simp at hS
    refine derivCharge_congr (hcl S hS0) ?_ rfl (ch S i)
    rintro R rfl p
    rw [chargeWithin, if_neg (by omega), if_pos hS]
  · have hqv : q.val ≠ p.val := fun h => hq (Fin.ext h)
    rw [if_neg (show ¬ (Derivation.node q ch).rootProduction = p from hq)]
    symm
    rw [show chargeWithin γ p 0 q = 0 by simp [chargeWithin, hqv], zero_add]
    refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun i _ => ?_
    have hS := hne S i
    have hS0 : S ≠ 0 := by rintro rfl; simp at hS
    refine derivCharge_eq_zero_of_forall_mem (hcl S hS0) ?_ rfl (ch S i)
    rintro R rfl p'
    rw [chargeWithin, if_neg (by omega), if_neg (by omega)]

/-- **The balances of a critical rule** with one binary and one terminal production: let `u, v ≥ 0`
be their counts and `g₀`, `g₁` their charges, `a` the count of the entering production with
`a = v − u`, and let `x` satisfy `(u + v)·x = u·(g₀ + 2x) + v·g₁` when `u + v > 0`. Then
`a·(t + x) = a·t + (u·g₀ + v·g₁)` for every real `t`. -/
theorem count_mul_add_eq {a u v x g₀ g₁ t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : -a + (u * (1 - 2) + v) = 0)
    (hs : 0 < u + v → (u + v) * x = u * (g₀ + 2 * x) + v * g₁) :
    a * (t + x) = a * t + (u * g₀ + v * g₁) := by
  rcases (add_nonneg hu hv).eq_or_lt with h0 | h0
  · obtain rfl : u = 0 := by linarith
    obtain rfl : v = 0 := by linarith
    obtain rfl : a = 0 := by linarith
    ring
  · linear_combination hs h0 - x * h

/-- **The charge entering through a production of the start rule, read at the plug-in's solve**: at
the solution of the count system of a corpus on the path witness skeleton, the count of `p` times
the charge through `p` is the weighted charge of the derivations that begin with `p`. -/
theorem count_mul_prodChargeFun_eq (c : skeleton.Corpus 0) (γ : skeleton.ProdFun)
    (p : skeleton.Production 0) :
    c.count 0 p * skeleton.prodChargeFun γ (skeleton.countSystemSolution γ c.count) 0 p =
      ∑ i, c.weight i * chargeIfRoot γ p (c.tree i) := by
  have hsol := skeleton.isCountSystemSolution_countSystemSolution (γ := γ)
    (c.summable_countMatrix_pow false)
  set x := skeleton.countSystemSolution γ c.count
  simp_rw [chargeIfRoot_eq_derivCharge, sum_weight_derivCharge]
  -- the flow balances at `A` and at `B`
  have hflow : ∀ h : Fin 3 → ℝ, h 0 = 0 → ∑ R, ∑ p, c.count R p *
      (h R - ∑ S, (skeleton.mult R p S : ℝ) * h S) = 0 := fun h h0 => by
    rw [← sum_weight_derivCharge c fun R p => h R - ∑ S, (skeleton.mult R p S : ℝ) * h S]
    simp_rw [derivCharge_sub_sum_mult_mul, h0, mul_zero, Finset.sum_const_zero]
  have hnn := c.count_nonneg
  have h1 := hflow ![0, 1, 0] rfl
  have h2 := hflow ![0, 0, 1] rfl
  have s1 := hsol 1
  have s2 := hsol 2
  rw [Fin.sum_univ_three] at h1 h2
  simp only [sum_production_zero, sum_production_one, sum_production_two, Fin.sum_univ_three,
    ruleMass_apply, prodChargeFun_apply] at h1 h2 s1 s2
  rw [Fin.sum_univ_three]
  simp only [sum_production_zero, sum_production_one, sum_production_two, prodChargeFun_apply,
    Fin.sum_univ_three]
  have e1 := count_mul_add_eq (a := c.count 0 pA) (x := x 1) (g₀ := γ 1 stayA)
    (g₁ := γ 1 exitA) (t := γ 0 pA) (hnn 1 stayA) (hnn 1 exitA)
    (by simpa [skeleton, stayA, exitA, stayB, exitB, pA, pB, ps] using h1)
    (by simpa [skeleton, stayA, exitA, stayB, exitB, pA, pB, ps] using s1)
  have e2 := count_mul_add_eq (a := c.count 0 pB) (x := x 2) (g₀ := γ 2 stayB)
    (g₁ := γ 2 exitB) (t := γ 0 pB) (hnn 2 stayB) (hnn 2 exitB)
    (by simpa [skeleton, stayA, exitA, stayB, exitB, pA, pB, ps] using h2)
    (by simpa [skeleton, stayA, exitA, stayB, exitB, pA, pB, ps] using s2)
  rcases production_zero_cases p with rfl | rfl | rfl
  · simpa [skeleton, chargeWithin, stayA, exitA, stayB, exitB, pA, pB, ps] using e1
  · simpa [skeleton, chargeWithin, stayA, exitA, stayB, exitB, pA, pB, ps] using e2
  · simp [skeleton, chargeWithin, stayA, exitA, stayB, exitB, pA, pB, ps]

/-- **The plug-in at the start rule is a ratio of sums of accumulated charges**: on the path witness
skeleton, along the first `n ≥ 1` draws, the share of `p` is `3` times the charge of the derivations
beginning with `p`, over the charge of all the derivations. -/
theorem plugInEstimate_zero_eq (γ m0 : skeleton.ProdFun) (τ : ℕ → skeleton.Derivation 0) {n : ℕ}
    (hn : 0 < n) (p : skeleton.Production 0) :
    (Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0 0 p =
      3 * (∑ i ∈ Finset.range n, chargeIfRoot γ p (τ i)) /
        ∑ i ∈ Finset.range n, derivCharge γ (τ i) := by
  set c := Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n
  have hsum : ∀ q, c.count 0 q *
      skeleton.prodChargeFun γ (skeleton.countSystemSolution γ c.count) 0 q =
        ∑ i ∈ Finset.range n, chargeIfRoot γ q (τ i) := fun q => by
    rw [count_mul_prodChargeFun_eq]
    change ∑ i : Fin n, 1 * chargeIfRoot γ q (τ i) = _
    simp_rw [one_mul]
    exact Fin.sum_univ_eq_sum_range (fun i => chargeIfRoot γ q (τ i)) n
  have hR : 0 < skeleton.ruleMass c.count 0 := by
    have h := sum_weight_derivCharge c fun R (_ : skeleton.Production R) =>
      if R = 0 then (1 : ℝ) else 0
    have hone : ∀ σ : skeleton.Derivation 0, derivCharge (fun R (_ : skeleton.Production R) =>
        if R = 0 then (1 : ℝ) else 0) σ = 1 := by
      rintro ⟨q, ch⟩
      rw [derivCharge_node, if_pos rfl, add_eq_left]
      refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun i _ => ?_
      have hS : S ≠ 0 := by
        rintro rfl
        have := val_eq_of_mult_zero_ne (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
        simp at this
      refine derivCharge_eq_zero_of_forall_mem (C := {S}) ?_ ?_ rfl (ch S i)
      · rintro R rfl p T hT
        by_contra h
        exact hT (mult_eq_zero_of_ne hS h p)
      · rintro R rfl _
        exact if_neg hS
    simp_rw [hone] at h
    change ∑ i : Fin n, (1 : ℝ) * 1 = _ at h
    rw [Fin.sum_univ_three] at h
    simp only [one_ne_zero, if_true, if_false, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
      show (2 : Fin 3) ≠ 0 by decide, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [ruleMass_apply, ← h]
    exact_mod_cast hn
  change skeleton.shareAtCounts γ m0 (skeleton.countSystemSolution γ c.count) c.count 0 p = _
  rw [shareAtCounts_of_pos skeleton γ m0 _ c.count hR p, rowShareAt_apply, mul_assoc, hsum]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  simp_rw [sum_chargeIfRoot]
  have hn0 : (skeleton.n 0 : ℝ) = 3 := by simp [Skeleton.n, skeleton]
  rw [hn0]

/-- Every rule of the path witness skeleton has a derivation. -/
theorem productive_skeleton : skeleton.Productive := by
  intro R
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · exact .step ps fun S hS => (hS (by simp [skeleton, ps])).elim
  · exact .step exitA fun S hS => (hS (by simp [skeleton, exitA])).elim
  · exact .step exitB fun S hS => (hS (by simp [skeleton, exitB])).elim

/-- The critical rows `law r 0 0` of the path witness skeleton, `0 < r < 1/2`, are a proper law. -/
theorem isProperLaw_law {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    skeleton.IsProperLaw (law r 0 0) := by
  refine ⟨law_nonneg hr0.le hr.le le_rfl (by norm_num) le_rfl (by norm_num), fun R => ?_⟩
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · rw [sum_production_zero]
    simp [law, pA, pB, ps]
    ring
  · rw [sum_production_one]
    simp [law, stayA, exitA]
    norm_num
  · rw [sum_production_two]
    simp [law, stayB, exitB]
    norm_num

/-- At the critical rows `law r 0 0` of the path witness skeleton, `0 < r < 1/2`, a derivation from
every rule is finite almost surely. -/
theorem extinctionVector_law {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (R : Fin 3) :
    skeleton.extinctionVector (law r 0 0) R = 1 :=
  (forall_extinctionVector_eq_one_iff productive_skeleton (isProperLaw_law hr0 hr)
    (law_pos hr0 hr)).2 (path_dependent_limits r ⟨hr0, hr⟩).1.le R

/-- A sequence with values in `[0, 3]` that comes within every `ε` of both ends, again and again,
has limit superior `3` and limit inferior `0`. -/
theorem limsup_eq_and_liminf_eq {u : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 ≤ u n)
    (h3 : ∀ᶠ n in atTop, u n ≤ 3) (hu : ∀ ε > 0, ∃ᶠ n in atTop, 3 - ε ≤ u n)
    (hl : ∀ ε > 0, ∃ᶠ n in atTop, u n ≤ ε) :
    limsup u atTop = 3 ∧ liminf u atTop = 0 := by
  have hb : IsBoundedUnder (· ≤ ·) atTop u := ⟨3, h3⟩
  have hb' : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, h0⟩
  constructor
  · refine le_antisymm (limsup_le_of_le hb'.isCoboundedUnder_flip h3)
      (le_of_forall_pos_sub_le fun ε hε => le_limsup_of_frequently_le (hu ε hε) hb)
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_liminf_of_le hb.isCoboundedUnder_flip h0)
    rw [zero_add]
    exact liminf_le_of_frequently_le (hl ε hε) hb'

/-- **The charge on one start production outgrows the charge on the other derivations.** Let the
records `τ` be an independent sample of a law `ν` on the derivations from the start, `γ` a
nonnegative charge, and `p`, `p'` and `ps` all the productions of the start. Let the `ν`-tail of the
charge of the derivations beginning with `p` lie between `c·T^{−1/2}` (`c > 0`) and `C·T^{−1/2}`
for `T ≥ T₀`, and that of `p'` be at most `C'·T^{−1/2}` for `T ≥ T₀'`. Then almost surely, for
every `K`, infinitely often `K` times one plus the summed charge of the records not beginning with
`p` is at most the summed charge of the records beginning with `p`. -/
private theorem ae_frequently_mul_sum_chargeIfRoot_compl_le {γ : skeleton.ProdFun}
    (hγ0 : ∀ R (p : skeleton.Production R), 0 ≤ γ R p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℕ → Ω → skeleton.Derivation 0}
    {ν : Measure (skeleton.Derivation 0)} (hdata : skeleton.IsDataSample P τ ν)
    {p p' : skeleton.Production 0} (hpp : ∀ q, q = p ∨ q = p' ∨ q = ps)
    {c C T₀ C' T₀' : ℝ} (hc : 0 < c)
    (h1 : ∀ T, T₀ ≤ T → c * T ^ (-(1 / 2) : ℝ) ≤ ν.real {σ | T ≤ chargeIfRoot γ p σ} ∧
      ν.real {σ | T ≤ chargeIfRoot γ p σ} ≤ C * T ^ (-(1 / 2) : ℝ))
    (h2 : ∀ T, T₀' ≤ T → ν.real {σ | T ≤ chargeIfRoot γ p' σ} ≤ C' * T ^ (-(1 / 2) : ℝ)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, ∃ᶠ n in atTop,
      K * (∑ i ∈ Finset.range n, (derivCharge γ (τ i ω) - chargeIfRoot γ p (τ i ω)) + 1) ≤
        ∑ i ∈ Finset.range n, chargeIfRoot γ p (τ i ω) := by
  classical
  have hP : IsProbabilityMeasure P := hdata.indep.isProbabilityMeasure
  have hνp : IsProbabilityMeasure ν := by
    rw [← (hdata.hasLaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hdata.hasLaw 0).aemeasurable
  have hn0 := chargeIfRoot_nonneg (R := 0) hγ0
  have hC : c ≤ C := by
    have h := h1 (max 1 T₀) (le_max_right _ _)
    exact le_of_mul_le_mul_right (h.1.trans h.2)
      (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) _)
  have hC' : 0 ≤ C' := by
    have h := h2 (max 1 T₀') (le_max_right _ _)
    exact nonneg_of_mul_nonneg_left (measureReal_nonneg.trans h)
      (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) _)
  -- the other two branches together
  set g : skeleton.Production 0 → skeleton.Derivation 0 → ℝ := fun p σ =>
    derivCharge γ σ - chargeIfRoot γ p σ
  have hg : ∀ p σ, g p σ = if σ.rootProduction = p then 0 else derivCharge γ σ := fun p σ => by
    simp only [g, chargeIfRoot]
    split_ifs <;> ring
  have hg0 : ∀ p σ, 0 ≤ g p σ := fun p σ => by
    rw [hg]
    split_ifs
    exacts [le_rfl, derivCharge_eq_pathStat γ σ ▸ ChargeStatistic.pathStat_nonneg hγ0 σ]
  have hfg : ∀ p σ, chargeIfRoot γ p σ * g p σ = 0 := fun p σ => by
    rw [hg, chargeIfRoot]
    split_ifs <;> simp
  have hps : ∀ σ : skeleton.Derivation 0, σ.rootProduction = ps → derivCharge γ σ = γ 0 ps := by
    rintro ⟨q, ch⟩ (rfl : q = ps)
    rw [derivCharge_node, add_eq_left]
    refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun i _ => ?_
    have h : skeleton.mult 0 ps S = 0 := by simp [skeleton, ps]
    exact absurd h (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
  have hsub : ∀ T, γ 0 ps + 1 ≤ T →
      ν.real {σ | T ≤ g p σ} ≤ ν.real {σ | T ≤ chargeIfRoot γ p' σ} := by
    intro T hT
    refine measureReal_mono (fun σ hσ => ?_) (measure_ne_top _ _)
    have hσ' : T ≤ g p σ := hσ
    have hpos : 0 ≤ γ 0 ps := hγ0 0 ps
    rw [hg] at hσ'
    change T ≤ chargeIfRoot γ p' σ
    split_ifs at hσ' with h
    · linarith
    · rcases hpp (σ.rootProduction) with h1 | h1 | h1
      · exact absurd h1 h
      · rwa [chargeIfRoot, if_pos h1]
      · rw [hps σ h1] at hσ'
        linarith
  change ∀ᵐ ω ∂P, ∀ K : ℝ, ∃ᶠ n in atTop, K * (∑ i ∈ Finset.range n, g p (τ i ω) + 1) ≤
    ∑ i ∈ Finset.range n, chargeIfRoot γ p (τ i ω)
  refine HeavyTail.ae_forall_frequently_mul_sum_le_of_tail hdata.hasLaw hdata.indep
    Measurable.of_discrete Measurable.of_discrete (hn0 p) (hg0 p) (hfg p) (α := 1 / 2)
    (c := c) (C := C + C') (T₀ := max 1 (max T₀ (max T₀' (γ 0 ps + 1)))) (by norm_num)
    (by norm_num) hc (by linarith) (fun T hT => ?_) (fun T hT => ?_) fun T hT => ?_
  all_goals
    simp only [max_le_iff] at hT
  · exact (h1 T hT.2.1).1
  · refine (h1 T hT.2.1).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
  · exact ((hsub T hT.2.2.2).trans (h2 T hT.2.2.1)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))

/-- **A summand that outgrows the rest takes almost the whole share.** Let `F`, `F'`, `D` be real
sequences with `F' ≥ 0` and `F + F' ≤ D`, and for every `K` let `K·(D − F + 1) ≤ F` infinitely
often. Then for every `ε > 0` infinitely often both `3 − ε ≤ 3F/D` and `3F'/D ≤ ε`. -/
private theorem frequently_three_mul_div_of_forall_frequently {F F' D : ℕ → ℝ}
    (hF' : ∀ n, 0 ≤ F' n) (hpp : ∀ n, F n + F' n ≤ D n)
    (h : ∀ K : ℝ, ∃ᶠ n in atTop, K * (D n - F n + 1) ≤ F n) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, 3 - ε ≤ 3 * F n / D n ∧ 3 * F' n / D n ≤ ε := by
  refine (h (3 / ε)).mono fun n hn => ?_
  have h3 := hpp n
  have h4 := hF' n
  have h5 : 3 * (D n - F n + 1) ≤ ε * F n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hn
    linarith
  have h6 : 0 < F n := pos_of_mul_pos_right (by linarith : 0 < ε * F n) hε.le
  have h7 : 0 < D n := by linarith
  constructor
  · rw [le_div_iff₀ h7]
    nlinarith
  · rw [div_le_iff₀ h7]
    nlinarith

/-- **Two maximal critical components: the plug-in shares oscillate.** On the path witness skeleton
`S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, at the rows `S (r, r, 1 − 2r)`,
`A (1/2, 1/2)`, `B (1/2, 1/2)` with `0 < r < 1/2`, for every positive charge and every base, along
independent records of the law given finishing, almost surely the plug-in's share of `⟨A⟩` at `S`
has limit superior `3` and limit inferior `0`, and so does its share of `⟨B⟩`. -/
theorem limsup_liminf_plugIn_finished_records {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) (m0 : skeleton.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → skeleton.Derivation 0)
    (hdata : skeleton.IsDataSample P τ (Measure.sum fun σ : skeleton.Derivation 0 =>
      ENNReal.ofReal (σ.prob (law r 0 0) / skeleton.extinctionVector (law r 0 0) 0) •
        Measure.dirac σ)) :
    ∀ᵐ ω ∂P, ∀ p : skeleton.Production 0, p ≠ ps →
      limsup (fun n => (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1)
        (fun _ => one_pos) n).plugInEstimate γ m0 0 p) atTop = 3 ∧
      liminf (fun n => (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1)
        (fun _ => one_pos) n).plugInEstimate γ m0 0 p) atTop = 0 := by
  classical
  set ν : Measure (skeleton.Derivation 0) := Measure.sum fun σ : skeleton.Derivation 0 =>
      ENNReal.ofReal (σ.prob (law r 0 0) / skeleton.extinctionVector (law r 0 0) 0) •
        Measure.dirac σ
  have hν : ∀ σ, ν {σ} = ENNReal.ofReal (σ.prob (law r 0 0)) := fun σ => by
    rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single σ fun σ' h => by
      simp [h]]
    simp [extinctionVector_law hr0 hr]
  have hQ := isProperLaw_law hr0 hr
  have hγ0 : ∀ R (p : skeleton.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  have hn0 := chargeIfRoot_nonneg (R := 0) hγ0
  -- the tails of the two branches
  obtain ⟨c₁, C₁, T₁, hc₁, -, hA⟩ := exists_tail_chargeIfRoot hQ hν (p := pA) (R := 1)
    (by simp [law, pA, hr0]) (by simp [skeleton, pA]) (fun T hT => by simp [skeleton, pA, hT])
    (fun p S hS => mult_eq_zero_of_ne (by decide) hS p)
    (by rw [sum_production_one]; simp [skeleton, law, stayA, exitA]) (p₀ := stayA)
    (by simp [law, stayA]) (by simp [skeleton, stayA]) hγ
  obtain ⟨c₂, C₂, T₂, hc₂, -, hB⟩ := exists_tail_chargeIfRoot hQ hν (p := pB) (R := 2)
    (by simp [law, pB, hr0]) (by simp [skeleton, pB]) (fun T hT => by simp [skeleton, pB, hT])
    (fun p S hS => mult_eq_zero_of_ne (by decide) hS p)
    (by rw [sum_production_two]; simp [skeleton, law, stayB, exitB]) (p₀ := stayB)
    (by simp [law, stayB]) (by simp [skeleton, stayB]) hγ
  have hAB : ∀ q, q = pA ∨ q = pB ∨ q = ps := production_zero_cases
  have hBA : ∀ q, q = pB ∨ q = pA ∨ q = ps := fun q => by
    rcases production_zero_cases q with h | h | h <;> simp [h]
  filter_upwards [ae_frequently_mul_sum_chargeIfRoot_compl_le hγ0 hdata hAB hc₁ hA
      fun T hT => (hB T hT).2,
    ae_frequently_mul_sum_chargeIfRoot_compl_le hγ0 hdata hBA hc₂ hB
      fun T hT => (hA T hT).2] with ω h1 h2
  set F : skeleton.Production 0 → ℕ → ℝ := fun p n =>
    ∑ i ∈ Finset.range n, chargeIfRoot γ p (τ i ω)
  set D : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, derivCharge γ (τ i ω)
  have hF : ∀ p n, 0 ≤ F p n := fun p n => Finset.sum_nonneg fun i _ => hn0 p _
  have hFD : ∀ n, F pA n + F pB n + F ps n = D n := fun n => by
    simp only [F, D]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_chargeIfRoot γ (τ i ω), sum_production_zero]
  have hGD : ∀ p n, ∑ i ∈ Finset.range n, (derivCharge γ (τ i ω) - chargeIfRoot γ p (τ i ω)) =
      D n - F p n := fun p n => Finset.sum_sub_distrib _ _
  have hval : ∀ p n, 0 < n → (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1)
      (fun _ => one_pos) n).plugInEstimate γ m0 0 p = 3 * F p n / D n := fun p n hn =>
    plugInEstimate_zero_eq γ m0 (fun i => τ i ω) hn p
  simp_rw [hGD] at h1 h2
  have hAstep := fun ε (hε : (0 : ℝ) < ε) =>
    frequently_three_mul_div_of_forall_frequently (hF pB)
      (fun n => by have := hFD n; have := hF ps n; linarith) h1 hε
  have hBstep := fun ε (hε : (0 : ℝ) < ε) =>
    frequently_three_mul_div_of_forall_frequently (hF pA)
      (fun n => by have := hFD n; have := hF ps n; linarith) h2 hε
  have hD0 : ∀ n, 0 ≤ D n := fun n => by
    rw [← hFD]
    exact add_nonneg (add_nonneg (hF _ _) (hF _ _)) (hF _ _)
  have hrange : ∀ p : skeleton.Production 0, (∀ n, F p n ≤ D n) → ∀ n,
      0 ≤ 3 * F p n / D n ∧ 3 * F p n / D n ≤ 3 := fun p hp n =>
    ⟨div_nonneg (mul_nonneg (by norm_num) (hF p n)) (hD0 n),
      div_le_of_le_mul₀ (hD0 n) (by norm_num) (by linarith [hp n])⟩
  have hev : ∀ p, (fun n => (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1)
      (fun _ => one_pos) n).plugInEstimate γ m0 0 p) =ᶠ[atTop] fun n => 3 * F p n / D n :=
    fun p => (eventually_gt_atTop 0).mono fun n hn => hval p n hn
  intro p hp
  rw [limsup_congr (hev p), liminf_congr (hev p)]
  rcases production_zero_cases p with rfl | rfl | rfl
  · have hr := hrange pA fun n => by linarith [hFD n, hF pB n, hF ps n]
    exact limsup_eq_and_liminf_eq (.of_forall fun n => (hr n).1) (.of_forall fun n => (hr n).2)
      (fun ε hε => (hAstep ε hε).mono fun n h => h.1) fun ε hε => (hBstep ε hε).mono fun n h => h.2
  · have hr := hrange pB fun n => by linarith [hFD n, hF pA n, hF ps n]
    exact limsup_eq_and_liminf_eq (.of_forall fun n => (hr n).1) (.of_forall fun n => (hr n).2)
      (fun ε hε => (hBstep ε hε).mono fun n h => h.1) fun ε hε => (hAstep ε hε).mono fun n h => h.2
  · exact absurd rfl hp

/-- **Two maximal critical components: the plug-in shares do not converge.** On the path witness
skeleton `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, at the rows `S (r, r, 1 − 2r)`,
`A (1/2, 1/2)`, `B (1/2, 1/2)` with `0 < r < 1/2`, for every positive charge and every base, along
independent records of the law given finishing, almost surely neither the plug-in's share of `⟨A⟩`
at `S` nor its share of `⟨B⟩` has a limit. -/
theorem ae_not_tendsto_plugIn_finished_records {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) (m0 : skeleton.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℕ → Ω → skeleton.Derivation 0)
    (hdata : skeleton.IsDataSample P τ (Measure.sum fun σ : skeleton.Derivation 0 =>
      ENNReal.ofReal (σ.prob (law r 0 0) / skeleton.extinctionVector (law r 0 0) 0) •
        Measure.dirac σ)) :
    ∀ᵐ ω ∂P, ∀ p : skeleton.Production 0, p ≠ ps → ¬ ∃ L : ℝ,
      Tendsto (fun n => (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1)
        (fun _ => one_pos) n).plugInEstimate γ m0 0 p) atTop (𝓝 L) := by
  filter_upwards [limsup_liminf_plugIn_finished_records hr0 hr hγ m0 P τ hdata] with ω h p hp
  rintro ⟨L, hL⟩
  have h1 := (h p hp).1
  have h2 := (h p hp).2
  rw [hL.limsup_eq] at h1
  rw [hL.liminf_eq] at h2
  linarith

end PricedGrammars.PlugInOscillationWitness
