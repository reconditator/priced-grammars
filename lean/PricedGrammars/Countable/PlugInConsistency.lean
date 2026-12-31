/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Classical.Analysis.ENNRealLimitSeries
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing

/-!
# The solved charges of convergent counts on a countable skeleton

Count vectors `N_n` on a countable skeleton conserve flow with root mass `a_n(s)`, the number of
draws, at a start `s`, and their counts per draw `N_n(p)/a_n(s)` converge to the expected uses of a
law `Q` from `s`. Let the charge be positive on every production with `Γ̄^γ_Q(s) < ∞`, and let each
visited rule have a charge floor or converging visits per draw. This module proves that, when the
charge per draw `Σ_p N_n(p)·γ(p)/a_n(s)` converges to `Γ̄^γ_Q(s)`, the solutions of the count
systems converge to the law's expected charge at every visited rule, and the shares of the counts
converge to the exact read-off of `Q` at every production of every visited rule, a rule with
infinitely many productions included. For counts of finite support and finite entries that are
anchored at the start, their only root, the converse holds too: the solutions converge at the
visited rules only when the charge per draw does.

## Main results

* `CountableSkeleton.countSystemSolution_le_tsum_div`,
  `CountableSkeleton.countSystemSolution_eq_tsum_div` — for one count vector, the solution at the
  start is at most the charge per draw, and equals it when the support and the entries are finite,
  the only root is the start and the counts are anchored there.
* `CountableSkeleton.expectedCharge_le_liminf_countSystemSolution` — where the counts and the visits
  per draw converge, the law's expected charge is at most the lower limit of the solutions, at every
  visited rule.
* `CountableSkeleton.tendsto_countSystemSolution_of_tendsto_charge`,
  `CountableSkeleton.tendsto_countSystemShares_of_tendsto_charge` — when the charge per draw
  converges to `Γ̄^γ_Q(s)`, so do the solutions and the shares at every visited rule. The support
  may be infinite, the counts need not be anchored and may have other roots.
* `CountableSkeleton.tendsto_countSystemSolution_iff_tendsto_charge` — the equivalence, for counts
  of finite support and finite entries, anchored at the start, their only root.

## Modeling decisions

* **Counts in `[0, ∞]` along a filter.** The count vectors are indexed by any type with a filter;
  the hypotheses on one count vector are asked eventually, so a corpus with no draw may stand among
  them. The root mass is a vector `a_n`, and the draws are its value at the start.
* **What converges.** The counts per draw are asked to converge at the productions of nonzero
  expected uses only; at the others the conclusions need nothing of them.
* **A charge floor or the visits.** At each visited rule the module asks for some `c > 0` at most
  the charge of every production of the rule, or for the convergence of the visits per draw. A
  per-rule charge floor (`CountableSkeleton.HasPerRuleChargeFloor`) gives the first at every rule,
  and at a rule with finitely many productions a positive charge does
  (`CountableSkeleton.exists_charge_floor_of_finite`).
* **Visited rules** are those of nonzero tree-law visitation from the start; the finiteness of their
  visits and of their expected charges follows from `Γ̄^γ_Q(s) < ∞`.
* The count frequencies are a statistic of the counts and the coefficients of the count system; no
  law is formed from them.

## Scope

* The statements are deterministic; no probability space is read here.
* No convergence of the solutions or of the shares is stated at a rule the law does not visit from
  the start, and no rate of convergence is given.

## Tags

countable skeleton, count system, plug-in estimate, charge per draw, exact read-off, Scheffé lemma
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### One count vector: the solution at the start and the charge per draw -/

section OneCountVector

variable {N : ∀ R, G.Production R → ℝ≥0∞} {a : V → ℝ≥0∞} {s : V}

/-- **The count frequencies visit a rule at most `N(R)/a(s)` times from the start**, at a count
vector that conserves flow with a root mass that is positive and finite at `s`. -/
theorem treeLawVisitation_countFreq_le (ha0 : a s ≠ 0) (hat : a s ≠ ⊤)
    (hflow : G.ConservesFlow N a) (R : V) :
    G.treeLawVisitation (G.countFreq N) s R ≤ G.ruleMass N R / a s := by
  classical
  refine treeLawVisitation_le_of_le (u := fun T => G.ruleMass N T / a s) (fun S => ?_) R
  have hin : ((G.meanMatrix (G.countFreq N)).transpose • fun T => G.ruleMass N T / a s) S ≤
      G.countInflow N S / a s := by
    rw [NonnegKernel.smul_apply, countInflow, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun T => ?_
    rw [NonnegKernel.transpose_apply, div_eq_mul_inv, ← mul_assoc, mul_comm (G.meanMatrix _ T S)]
    exact mul_le_mul_left (ruleMass_mul_countKernel_le N T S) _
  change Pi.single (M := fun _ => ℝ≥0∞) s 1 S + _ ≤ G.ruleMass N S / a s
  rw [hflow S, ENNReal.add_div]
  refine add_le_add ?_ hin
  by_cases hS : S = s
  · subst hS
    rw [Pi.single_eq_same, ENNReal.div_self ha0 hat]
  · rw [Pi.single_eq_of_ne hS]
    exact zero_le

/-- **The solution at the start is at most the charge per draw** `Σ_p N(p)·γ(p)/a(s)`, at a count
vector that conserves flow with a root mass that is positive and finite at `s`; its support may be
infinite and it may have roots elsewhere. -/
theorem countSystemSolution_le_tsum_div (γ : ∀ R, G.Production R → ℝ≥0) (ha0 : a s ≠ 0)
    (hat : a s ≠ ⊤) (hflow : G.ConservesFlow N a) :
    G.countSystemSolution γ N s ≤ (∑' R, ∑' p, N R p * (γ R p : ℝ≥0∞)) / a s := by
  rw [countSystemSolution, expectedCharge_eq_tsum_treeLawVisitation_mul, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun T => ?_
  refine (mul_le_mul_left (treeLawVisitation_countFreq_le ha0 hat hflow T) _).trans ?_
  rw [div_eq_mul_inv, mul_right_comm, chargePerNode_apply, ← ENNReal.tsum_mul_left]
  refine mul_le_mul_left (ENNReal.tsum_le_tsum fun p => ?_) _
  rw [← mul_assoc]
  exact mul_le_mul_left (ruleMass_mul_countFreq_le N T p) _

/-- **The solution at the start is the charge per draw**: at a count vector of finite support and
finite entries that conserves flow with root mass at `s` only, positive and finite, and is anchored
there, the least solution of the count system at `s` is `Σ_p N(p)·γ(p)/a(s)`. -/
theorem countSystemSolution_eq_tsum_div (γ : ∀ R, G.Production R → ℝ≥0) (ha0 : a s ≠ 0)
    (hat : a s ≠ ⊤) (has : ∀ R, R ≠ s → a R = 0) (hflow : G.ConservesFlow N a)
    (hanch : G.IsAnchored N a)
    (hsupp : {x : Σ R, G.Production R | N x.1 x.2 ≠ 0}.Finite) (hNt : ∀ R p, N R p ≠ ⊤) :
    G.countSystemSolution γ N s = (∑' R, ∑' p, N R p * (γ R p : ℝ≥0∞)) / a s := by
  classical
  set x := G.countSystemSolution γ N with hx
  have hfinsum : ∀ f : (Σ R, G.Production R) → ℝ≥0∞, (∀ q, f q ≠ ⊤) →
      ∑' q : Σ R, G.Production R, N q.1 q.2 * f q ≠ ⊤ := fun f hf => by
    rw [tsum_eq_sum (s := hsupp.toFinset) fun q hq => by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hq
      rw [hq, zero_mul]]
    exact ENNReal.sum_ne_top.2 fun q _ => ENNReal.mul_ne_top (hNt _ _) (hf q)
  have hC : ∑' R, ∑' p, N R p * (γ R p : ℝ≥0∞) ≠ ⊤ := by
    have h := hfinsum (fun q => γ q.1 q.2) fun _ => ENNReal.coe_ne_top
    rwa [ENNReal.tsum_sigma' fun q : Σ R, G.Production R => N q.1 q.2 * (γ q.1 q.2 : ℝ≥0∞)] at h
  have hmass : ∀ R, G.ruleMass N R ≠ ⊤ := fun R => by
    have h := hfinsum (fun _ => 1) fun _ => ENNReal.one_ne_top
    rw [ENNReal.tsum_sigma' fun q : Σ R, G.Production R => N q.1 q.2 * 1] at h
    simpa [ruleMass_apply] using ENNReal.ne_top_of_tsum_ne_top h R
  have hxs : x s ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.div_ne_top hC ha0)
    (countSystemSolution_le_tsum_div γ ha0 hat hflow)
  have hxfin : ∀ R, G.ruleMass N R ≠ 0 → x R ≠ ⊤ := fun R hR => by
    obtain ⟨T, hT, hTR⟩ := hanch R hR
    have hTs : T = s := by
      by_contra h
      exact hT (has T h)
    subst hTs
    refine expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ _ hxs ?_
    clear hR
    induction hTR with
    | refl => exact treeLawVisitation_self_ne_zero _ _
    | @tail U S _ hUS ih =>
      exact treeLawVisitation_ne_zero_of_meanMatrix_ne_zero ih (countKernel_ne_zero (hmass U) hUS)
  have hpair : ∑' R, G.ruleMass N R * x R ≠ ⊤ := by
    have h := hfinsum (fun q => if G.ruleMass N q.1 = 0 then 0 else x q.1) fun q => by
      split_ifs with h0
      · exact ENNReal.zero_ne_top
      · exact hxfin _ h0
    rw [ENNReal.tsum_sigma' fun q : Σ R, G.Production R =>
      N q.1 q.2 * if G.ruleMass N q.1 = 0 then 0 else x q.1] at h
    refine ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun R => ?_)
    change _ ≤ ∑' p, N R p * if G.ruleMass N R = 0 then 0 else x R
    rw [ENNReal.tsum_mul_right, ← ruleMass_apply]
    split_ifs with h0
    · rw [h0, zero_mul, zero_mul]
    · exact le_rfl
  have hsplit : ∑' R, G.ruleMass N R * x R =
      a s * x s + ∑' R, G.countInflow N R * x R := by
    calc ∑' R, G.ruleMass N R * x R = ∑' R, (a R * x R + G.countInflow N R * x R) :=
          tsum_congr fun R => by rw [hflow R, add_mul]
      _ = _ := by
          rw [ENNReal.tsum_add, tsum_eq_single s fun R hR => by rw [has R hR, zero_mul]]
  have hsplit' : ∑' R, G.ruleMass N R * x R =
      ∑' R, ∑' p, N R p * (γ R p : ℝ≥0∞) + ∑' R, G.countInflow N R * x R := by
    rw [← tsum_ruleMass_mul_countKernel_smul hmass, ← ENNReal.tsum_add]
    refine tsum_congr fun R => ?_
    have he : x R = (G.chargePerNode γ (G.countFreq N) + G.countKernel N • x) R :=
      congrFun (expectedCharge_eq γ (G.countFreq N)) R
    conv_lhs => rw [he, Pi.add_apply, mul_add, chargePerNode_apply, ← ENNReal.tsum_mul_left]
    congr 1
    exact tsum_congr fun p => by rw [← mul_assoc, ruleMass_mul_countFreq (hmass R)]
  have hI : ∑' R, G.countInflow N R * x R ≠ ⊤ :=
    ne_top_of_le_ne_top hpair (hsplit ▸ le_add_self)
  have hkey : a s * x s = ∑' R, ∑' p, N R p * (γ R p : ℝ≥0∞) :=
    (ENNReal.add_left_inj hI).1 (hsplit.symm.trans hsplit')
  rw [← hkey, mul_comm, ENNReal.mul_div_cancel_right ha0 hat]

end OneCountVector

/-! ### Count vectors whose counts per draw converge -/

section Limits

variable {β : Type*} {l : Filter β} {N : β → ∀ R, G.Production R → ℝ≥0∞} {a : β → V → ℝ≥0∞}
  {s : V} {Q : G.ProperLaw}

/-- A production charge read at values that are at most lower limits is at most the lower limit of
the production charges. -/
theorem prodCharge_le_liminf [l.NeBot] {x : β → V → ℝ≥0∞} {z : V → ℝ≥0∞} {R : V}
    (p : G.Production R) (h : ∀ S, G.mult R p S ≠ 0 → z S ≤ liminf (fun n => x n S) l) :
    G.prodCharge γ z p ≤ liminf (fun n => G.prodCharge γ (x n) p) l := by
  simp only [prodCharge]
  refine (add_le_add (b := liminf (fun _ : β => (γ R p : ℝ≥0∞)) l) (by rw [liminf_const])
    (ENNReal.sum_le_liminf_sum _ fun S hS => ?_)).trans (ENNReal.liminf_add_liminf_le _ _)
  exact ENNReal.mul_le_liminf_mul (u := fun _ => (G.mult R p S : ℝ≥0∞)) (by rw [liminf_const])
    (h S (Finsupp.mem_support_iff.1 hS))

/-- **The count frequencies converge at a visited rule** at every production of positive
probability, where the count and the visits per draw converge. Here the charge is positive on every
production with `Γ̄^γ_Q(s) < ∞`, and the root mass at `s` is eventually positive and finite. -/
theorem tendsto_countFreq (hγ : G.IsPositiveCharge γ) (hy : G.expectedCharge γ Q.rows s ≠ ⊤)
    (ha0 : ∀ᶠ n in l, a n s ≠ 0) (hat : ∀ᶠ n in l, a n s ≠ ⊤) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) {p : G.Production R}
    (hp : Tendsto (fun n => N n R p / a n s) l (𝓝 (G.treeLawExpectedUses Q.rows s R p)))
    (hv : Tendsto (fun n => G.ruleMass (N n) R / a n s) l (𝓝 (G.treeLawVisitation Q.rows s R))) :
    Tendsto (fun n => G.countFreq (N n) R p) l (𝓝 (Q.rows R p)) := by
  have hvt := treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy R
  have h := ENNReal.Tendsto.div hp (Or.inr hR) hv (Or.inl hvt)
  rw [treeLawExpectedUses_apply, mul_comm, ENNReal.mul_div_cancel_right hR hvt] at h
  refine h.congr' ?_
  filter_upwards [ha0, hat] with n h0 ht
  rw [countFreq_apply, div_eq_mul_inv, div_eq_mul_inv (G.ruleMass (N n) R)]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)

variable (hγ : G.IsPositiveCharge γ) (hy : G.expectedCharge γ Q.rows s ≠ ⊤)
  (ha0 : ∀ᶠ n in l, a n s ≠ 0) (hat : ∀ᶠ n in l, a n s ≠ ⊤)
  (hlim : ∀ R (p : G.Production R), G.treeLawExpectedUses Q.rows s R p ≠ 0 →
    Tendsto (fun n => N n R p / a n s) l (𝓝 (G.treeLawExpectedUses Q.rows s R p)))
include hγ hy hlim

omit hγ in
/-- **The visits per draw converge at a rule with a charge floor**: where the charge per draw
converges to the law's expected charge at the start, and some `c > 0` is at most the charge of every
production of `R`. Here `Γ̄^γ_Q(s) < ∞`, and the counts per draw converge to the expected uses at
the productions of nonzero expected uses. -/
theorem tendsto_ruleMass_div_of_floor {R : V} (hR : ∃ c : ℝ≥0, 0 < c ∧ ∀ p, c ≤ γ R p)
    (hC : Tendsto (fun n => (∑' R, ∑' p, N n R p * (γ R p : ℝ≥0∞)) / a n s) l
      (𝓝 (G.expectedCharge γ Q.rows s))) :
    Tendsto (fun n => G.ruleMass (N n) R / a n s) l (𝓝 (G.treeLawVisitation Q.rows s R)) := by
  obtain ⟨c, hc, hcγ⟩ := hR
  have hsum : ∀ (M : ∀ R, G.Production R → ℝ≥0∞),
      ∑' q : Σ R, G.Production R, M q.1 q.2 * (γ q.1 q.2 : ℝ≥0∞) =
        ∑' R, ∑' p, M R p * (γ R p : ℝ≥0∞) := fun M =>
    ENNReal.tsum_sigma' fun q : Σ R, G.Production R => M q.1 q.2 * (γ q.1 q.2 : ℝ≥0∞)
  have hyt : ∑' q : Σ R, G.Production R,
      G.treeLawExpectedUses Q.rows s q.1 q.2 * (γ q.1 q.2 : ℝ≥0∞) =
        G.expectedCharge γ Q.rows s := by
    rw [hsum, expectedCharge_eq_tsum_treeLawVisitation_mul]
    refine tsum_congr fun T => ?_
    rw [chargePerNode_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by rw [treeLawExpectedUses_apply, mul_assoc]
  have hL := ENNReal.tendsto_tsum_tsub_add_tsub_of_le_liminf (l := l)
    (f := fun n (q : Σ R, G.Production R) => N n q.1 q.2 / a n s * (γ q.1 q.2 : ℝ≥0∞))
    (g := fun q => G.treeLawExpectedUses Q.rows s q.1 q.2 * (γ q.1 q.2 : ℝ≥0∞))
    (by rwa [hyt]) (by
      rw [hyt]
      refine hC.congr fun n => ?_
      rw [hsum fun R p => N n R p / a n s, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun T => ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun p => by rw [div_eq_mul_inv, mul_right_comm]) (fun q => by
      rcases l.eq_or_neBot with rfl | hl
      · simp
      by_cases h0 : G.treeLawExpectedUses Q.rows s q.1 q.2 = 0
      · rw [h0, zero_mul]
        exact zero_le
      · exact (ENNReal.Tendsto.mul_const (hlim q.1 q.2 h0)
          (Or.inr ENNReal.coe_ne_top)).liminf_eq.ge)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
  have hE := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)⁻¹) hL
    (Or.inr (ENNReal.inv_ne_top.2 hc0))
  rw [mul_zero] at hE
  have hvsum : G.treeLawVisitation Q.rows s R = ∑' p, G.treeLawExpectedUses Q.rows s R p := by
    simp only [treeLawExpectedUses_apply]
    rw [ENNReal.tsum_mul_left, Q.tsum_rows, mul_one]
  have hmsum : ∀ n, G.ruleMass (N n) R / a n s = ∑' p, N n R p / a n s := fun n => by
    simp only [ruleMass_apply, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
  -- each absolute difference at a production of `R` is at most `c⁻¹` times the charged one
  have hstep : ∀ u w : ℝ≥0∞, ∀ p : G.Production R,
      u - w ≤ (c : ℝ≥0∞)⁻¹ * (u * (γ R p : ℝ≥0∞) - w * (γ R p : ℝ≥0∞)) := fun u w p => by
    rw [← ENNReal.sub_mul fun _ _ => ENNReal.coe_ne_top, ← mul_assoc, mul_right_comm]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top]
    exact mul_le_mul_right (ENNReal.coe_le_coe.2 (hcγ p)) _
  have hrow : ∀ (f : (Σ R, G.Production R) → ℝ≥0∞), ∑' p, f ⟨R, p⟩ ≤ ∑' q, f q := fun f => by
    rw [ENNReal.tsum_sigma' f]
    exact ENNReal.le_tsum (f := fun R => ∑' p, f ⟨R, p⟩) R
  have hdiff : ∀ u w : G.Production R → ℝ≥0∞, ∑' p, u p ≤ ∑' p, w p +
      (c : ℝ≥0∞)⁻¹ * ∑' p, (u p * (γ R p : ℝ≥0∞) - w p * (γ R p : ℝ≥0∞)) := fun u w => by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun p => tsub_le_iff_left.1 (hstep _ _ p)
  refine ENNReal.tendsto_of_le_add_of_le_add hE (fun n => ?_) fun n => ?_
  · rw [hmsum, hvsum]
    refine (hdiff _ _).trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    exact (ENNReal.tsum_le_tsum fun p => le_self_add).trans (hrow _)
  · rw [hmsum, hvsum]
    refine (hdiff _ _).trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    exact (ENNReal.tsum_le_tsum fun p => le_add_self).trans (hrow _)

include ha0 hat

/-- **The solutions of the count systems do not fall below the law's expected charge in the limit**,
at every visited rule, where the counts and the visits per draw converge, at a positive charge with
`Γ̄^γ_Q(s) < ∞`. Here the root mass at `s` is eventually positive and finite. -/
theorem expectedCharge_le_liminf_countSystemSolution [l.NeBot]
    (hv : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Tendsto (fun n => G.ruleMass (N n) R / a n s) l
      (𝓝 (G.treeLawVisitation Q.rows s R))) {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    G.expectedCharge γ Q.rows R ≤ liminf (fun n => G.countSystemSolution γ (N n) R) l := by
  classical
  set z : V → ℝ≥0∞ := fun T => if G.treeLawVisitation Q.rows s T = 0 then ⊤ else
    liminf (fun n => G.countSystemSolution γ (N n) T) l with hz
  have hle : G.expectedCharge γ Q.rows ≤ z := by
    refine expectedCharge_le_of_le fun T => ?_
    by_cases hT : G.treeLawVisitation Q.rows s T = 0
    · simp only [hz, if_pos hT]
      exact le_top
    rw [chargePerNode_add_meanMatrix_smul_apply]
    simp only [hz, if_neg hT]
    have hx : ∀ n, G.countSystemSolution γ (N n) T = ∑' p, G.countFreq (N n) T p *
        G.prodCharge γ (G.countSystemSolution γ (N n)) p := fun n => by
      exact expectedCharge_eq_tsum_rows_mul_prodCharge γ (G.countFreq (N n)) T
    simp_rw [hx]
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (ENNReal.tsum_liminf_le_liminf_tsum _)
    by_cases hp : Q.rows T p = 0
    · rw [hp, zero_mul]
      exact zero_le
    refine ENNReal.mul_le_liminf_mul
      (tendsto_countFreq hγ hy ha0 hat hT (hlim T p (mul_ne_zero hT hp)) (hv T hT)).liminf_eq.ge
      (prodCharge_le_liminf p fun S hS => ?_)
    simp only [if_neg (treeLawVisitation_ne_zero_of_mem_support hT hp hS)]
    exact le_rfl
  simpa only [hz, if_neg hR] using hle R

/-- **Convergence at a visited rule passes to its productions**: where the solution of the count
systems converges to the law's expected charge at a visited rule, each term `(N(p)/N(R))·γ_x(p)` of
its equation converges to `Q(p|R)·Γ̄^γ_Q(p)`. Here the charge is positive on every production with
`Γ̄^γ_Q(s) < ∞`, the root mass at `s` is eventually positive and finite, the counts per draw
converge to the expected uses at the productions of nonzero expected uses, and the visits per draw
to the expected visits at every visited rule. -/
theorem tendsto_countFreq_mul_prodCharge
    (hv : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Tendsto (fun n => G.ruleMass (N n) R / a n s) l
      (𝓝 (G.treeLawVisitation Q.rows s R))) {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (hx : Tendsto (fun n => G.countSystemSolution γ (N n) R) l
      (𝓝 (G.expectedCharge γ Q.rows R))) (p : G.Production R) :
    Tendsto (fun n => G.countFreq (N n) R p *
      G.prodCharge γ (G.countSystemSolution γ (N n)) p) l
      (𝓝 (Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have heq : ∀ P : ∀ R, G.Production R → ℝ≥0∞, ∑' p, P R p *
      G.prodCharge γ (G.expectedCharge γ P) p = G.expectedCharge γ P R := fun P => by
    rw [← expectedCharge_eq_tsum_rows_mul_prodCharge]
  refine ENNReal.tendsto_apply_of_le_liminf_of_tendsto_tsum
    (f := fun n p => G.countFreq (N n) R p * G.prodCharge γ (G.countSystemSolution γ (N n)) p)
    (g := fun p => Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p) ?_ ?_ (fun q => ?_) p
  · rw [heq]
    exact expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy hR
  · rw [heq]
    exact hx.congr fun n => (heq (G.countFreq (N n))).symm
  · by_cases hq : Q.rows R q = 0
    · rw [hq, zero_mul]
      exact zero_le
    · exact ENNReal.mul_le_liminf_mul
        (tendsto_countFreq hγ hy ha0 hat hR (hlim R q (mul_ne_zero hR hq)) (hv R hR)).liminf_eq.ge
        (prodCharge_le_liminf q fun S hS =>
          expectedCharge_le_liminf_countSystemSolution hγ hy ha0 hat hlim hv
            (treeLawVisitation_ne_zero_of_mem_support hR hq hS))

/-- **Convergence at a visited rule passes to the rules it references** through productions of
positive probability. Here the charge is positive on every production with `Γ̄^γ_Q(s) < ∞`, the root
mass at `s` is eventually positive and finite, the counts per draw converge to the expected uses at
the productions of nonzero expected uses, and the visits per draw to the expected visits at every
visited rule. -/
theorem tendsto_countSystemSolution_of_mult_ne_zero
    (hv : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Tendsto (fun n => G.ruleMass (N n) R / a n s) l
      (𝓝 (G.treeLawVisitation Q.rows s R))) {R S : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (hx : Tendsto (fun n => G.countSystemSolution γ (N n) R) l
      (𝓝 (G.expectedCharge γ Q.rows R))) {p : G.Production R} (hp : Q.rows R p ≠ 0)
    (hS : G.mult R p S ≠ 0) :
    Tendsto (fun n => G.countSystemSolution γ (N n) S) l (𝓝 (G.expectedCharge γ Q.rows S)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hpt : Q.rows R p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p)
  have hvis : ∀ T, G.mult R p T ≠ 0 → G.treeLawVisitation Q.rows s T ≠ 0 := fun T hT =>
    treeLawVisitation_ne_zero_of_mem_support hR hp hT
  have hfr := tendsto_countFreq hγ hy ha0 hat hR (hlim R p (mul_ne_zero hR hp)) (hv R hR)
  have hterm := tendsto_countFreq_mul_prodCharge hγ hy ha0 hat hlim hv hR hx p
  -- the production charge converges
  have hpc : Tendsto (fun n => G.prodCharge γ (G.countSystemSolution γ (N n)) p) l
      (𝓝 (G.prodCharge γ (G.expectedCharge γ Q.rows) p)) := by
    have h := ENNReal.Tendsto.div hterm (Or.inr hp) hfr (Or.inl hpt)
    rw [mul_comm, ENNReal.mul_div_cancel_right hp hpt] at h
    refine h.congr' ?_
    filter_upwards [hfr.eventually_ne hp, hfr.eventually_ne hpt] with n h0 ht
    rw [mul_comm, ENNReal.mul_div_cancel_right h0 ht]
  -- so does the sum over its references
  have hsplit : ∀ x : V → ℝ≥0∞, G.prodCharge γ x p - γ R p = ∑' T, (G.mult R p T : ℝ≥0∞) * x T :=
    fun x => by
      rw [prodCharge, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
      refine (tsum_eq_sum fun T hT => ?_).symm
      rw [Finsupp.notMem_support_iff.1 hT, Nat.cast_zero, zero_mul]
  have hrefs := ENNReal.Tendsto.sub hpc (tendsto_const_nhds (x := (γ R p : ℝ≥0∞)))
    (Or.inr ENNReal.coe_ne_top)
  simp_rw [hsplit] at hrefs
  have hfin : ∑' T, (G.mult R p T : ℝ≥0∞) * G.expectedCharge γ Q.rows T ≠ ⊤ := by
    rw [tsum_eq_sum (s := (G.mult R p).support) fun T hT => by
      rw [Finsupp.notMem_support_iff.1 hT, Nat.cast_zero, zero_mul]]
    exact ENNReal.sum_ne_top.2 fun T hT => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy
        (hvis T (Finsupp.mem_support_iff.1 hT)))
  have hone := ENNReal.tendsto_apply_of_le_liminf_of_tendsto_tsum
    (f := fun n T => (G.mult R p T : ℝ≥0∞) * G.countSystemSolution γ (N n) T)
    (g := fun T => (G.mult R p T : ℝ≥0∞) * G.expectedCharge γ Q.rows T) hfin hrefs (fun T => by
      by_cases hT : G.mult R p T = 0
      · rw [hT, Nat.cast_zero, zero_mul]
        exact zero_le
      · exact ENNReal.mul_le_liminf_mul (u := fun _ => (G.mult R p T : ℝ≥0∞))
          (by rw [liminf_const])
          (expectedCharge_le_liminf_countSystemSolution hγ hy ha0 hat hlim hv (hvis T hT))) S
  have hc0 : (G.mult R p S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hS
  have h := ENNReal.Tendsto.div_const hone (Or.inr hc0)
  simpa only [mul_comm (G.mult R p S : ℝ≥0∞),
    ENNReal.mul_div_cancel_right hc0 (ENNReal.natCast_ne_top _)] using h

variable (hflow : ∀ᶠ n in l, G.ConservesFlow (N n) (a n))
  (hvis : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
    (∃ c : ℝ≥0, 0 < c ∧ ∀ p, c ≤ γ R p) ∨
      Tendsto (fun n => G.ruleMass (N n) R / a n s) l (𝓝 (G.treeLawVisitation Q.rows s R)))
  (hC : Tendsto (fun n => (∑' R, ∑' p, N n R p * (γ R p : ℝ≥0∞)) / a n s) l
    (𝓝 (G.expectedCharge γ Q.rows s)))
include hflow hvis hC

/-- **The solutions converge when the charge per draw does**: at a positive charge with
`Γ̄^γ_Q(s) < ∞`, for counts that conserve flow with a root mass positive and finite at `s`, whose
counts per draw converge at the productions of nonzero expected uses, with a charge floor or
converging visits at each visited rule, if the charge per draw tends to `Γ̄^γ_Q(s)` then the
solution of the count system tends to `Γ̄^γ_Q(R)` at every visited rule `R`. -/
theorem tendsto_countSystemSolution_of_tendsto_charge {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    Tendsto (fun n => G.countSystemSolution γ (N n) R) l (𝓝 (G.expectedCharge γ Q.rows R)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hv : ∀ T, G.treeLawVisitation Q.rows s T ≠ 0 → Tendsto (fun n => G.ruleMass (N n) T / a n s)
      l (𝓝 (G.treeLawVisitation Q.rows s T)) := fun T hT =>
    (hvis T hT).elim (fun h => tendsto_ruleMass_div_of_floor hy hlim h hC) id
  have hpath : Relation.ReflTransGen (fun T S => G.meanMatrix Q.rows T S ≠ 0) s R :=
    (NonnegKernel.green_apply_ne_zero_iff _ _ _).1 hR
  induction hpath with
  | refl =>
    refine tendsto_of_le_liminf_of_limsup_le
      (expectedCharge_le_liminf_countSystemSolution hγ hy ha0 hat hlim hv hR) ?_
    rw [← hC.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [ha0, hat, hflow] with n h0 ht hf
    exact countSystemSolution_le_tsum_div γ h0 ht hf
  | @tail T S hT hTS ih =>
    have hT' : G.treeLawVisitation Q.rows s T ≠ 0 :=
      (NonnegKernel.green_apply_ne_zero_iff _ _ _).2 hT
    obtain ⟨p, hp, hS⟩ := (meanMatrix_ne_zero_iff Q.rows T S).1 hTS
    exact tendsto_countSystemSolution_of_mult_ne_zero hγ hy ha0 hat hlim hv hT' (ih hT') hp hS

/-- **The shares of the counts converge to the exact read-off when the charge per draw converges**:
at a positive charge with `Γ̄^γ_Q(s) < ∞`, for counts that conserve flow with a root mass positive
and finite at `s`, whose counts per draw converge to the expected uses at the productions of nonzero
expected uses, with a charge floor or converging visits at each visited rule, if the charge per draw
tends to `Γ̄^γ_Q(s)` then the share map at the counts, read at the solution of their count system,
tends to `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at every production of every visited rule, at any base shares;
the rule may have infinitely many productions. -/
theorem tendsto_countSystemShares_of_tendsto_charge (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) (p : G.Production R) :
    Tendsto (fun n => G.countSystemShares γ m0 (N n) R p) l (𝓝 (G.chartInv γ Q R p)) := by
  have hv : ∀ T, G.treeLawVisitation Q.rows s T ≠ 0 → Tendsto (fun n => G.ruleMass (N n) T / a n s)
      l (𝓝 (G.treeLawVisitation Q.rows s T)) := fun T hT =>
    (hvis T hT).elim (fun h => tendsto_ruleMass_div_of_floor hy hlim h hC) id
  have hx := tendsto_countSystemSolution_of_tendsto_charge hγ hy ha0 hat hlim hflow hvis hC hR
  have hterm := tendsto_countFreq_mul_prodCharge hγ hy ha0 hat hlim hv hR hx p
  have h := ENNReal.Tendsto.div hterm (Or.inr (expectedCharge_pos hγ Q R).ne') hx
    (Or.inl (expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy hR))
  refine h.congr' ?_
  filter_upwards [ha0, hat, (hv R hR).eventually_ne hR, (hv R hR).eventually_ne
    (treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy R)] with n h0 ht hm0 hmt
  have hm0' : G.ruleMass (N n) R ≠ 0 := fun h => hm0 (by rw [h, ENNReal.zero_div])
  have hmt' : G.ruleMass (N n) R ≠ ⊤ := fun h => hmt (by rw [h, ENNReal.top_div_of_ne_top ht])
  rw [countSystemShares, shareAtCounts, if_neg hm0',
    ← isCountSystemSolution_countSystemSolution γ (N n) R hm0' hmt',
    ← ruleMass_mul_countFreq hmt' p, mul_assoc, ENNReal.mul_div_mul_left _ _ hm0' hmt']

end Limits

/-! ### The equivalence -/

/-- **A rule with finitely many productions has a charge floor** at a positive charge. -/
theorem exists_charge_floor_of_finite (hγ : G.IsPositiveCharge γ) (R : V)
    [Finite (G.Production R)] : ∃ c : ℝ≥0, 0 < c ∧ ∀ p, c ≤ γ R p := by
  obtain ⟨p, hp⟩ := Finite.exists_min (γ R)
  exact ⟨γ R p, hγ R p, hp⟩

section Equivalence

variable {β : Type*} {l : Filter β} {N : β → ∀ R, G.Production R → ℝ≥0∞} {a : β → V → ℝ≥0∞}
  {s : V} {Q : G.ProperLaw}

/-- **The solutions converge exactly when the charge per draw does**: at a positive charge with
`Γ̄^γ_Q(s) < ∞`, for counts of finite support and finite entries that conserve flow with root mass
at the start only, positive and finite there, and are anchored there, whose counts per draw converge
at the productions of nonzero expected uses, with a charge floor or converging visits at each
visited rule, the solution of the count system tends to `Γ̄^γ_Q(R)` at every visited rule `R` if and
only if the charge per draw `Σ_p N_n(p)·γ(p)/a_n(s)` tends to `Γ̄^γ_Q(s)`. -/
theorem tendsto_countSystemSolution_iff_tendsto_charge (hγ : G.IsPositiveCharge γ)
    (hy : G.expectedCharge γ Q.rows s ≠ ⊤)
    (ha0 : ∀ᶠ n in l, a n s ≠ 0) (hat : ∀ᶠ n in l, a n s ≠ ⊤)
    (has : ∀ᶠ n in l, ∀ R, R ≠ s → a n R = 0)
    (hflow : ∀ᶠ n in l, G.ConservesFlow (N n) (a n))
    (hanch : ∀ᶠ n in l, G.IsAnchored (N n) (a n))
    (hsupp : ∀ᶠ n in l, {x : Σ R, G.Production R | N n x.1 x.2 ≠ 0}.Finite)
    (hNt : ∀ᶠ n in l, ∀ R p, N n R p ≠ ⊤)
    (hlim : ∀ R (p : G.Production R), G.treeLawExpectedUses Q.rows s R p ≠ 0 →
      Tendsto (fun n => N n R p / a n s) l (𝓝 (G.treeLawExpectedUses Q.rows s R p)))
    (hvis : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
      (∃ c : ℝ≥0, 0 < c ∧ ∀ p, c ≤ γ R p) ∨
        Tendsto (fun n => G.ruleMass (N n) R / a n s) l (𝓝 (G.treeLawVisitation Q.rows s R))) :
    (∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
        Tendsto (fun n => G.countSystemSolution γ (N n) R) l (𝓝 (G.expectedCharge γ Q.rows R))) ↔
      Tendsto (fun n => (∑' R, ∑' p, N n R p * (γ R p : ℝ≥0∞)) / a n s) l
        (𝓝 (G.expectedCharge γ Q.rows s)) := by
  refine ⟨fun h => ?_, fun hC R hR =>
    tendsto_countSystemSolution_of_tendsto_charge hγ hy ha0 hat hlim hflow hvis hC hR⟩
  refine (h s (treeLawVisitation_self_ne_zero _ _)).congr' ?_
  filter_upwards [ha0, hat, has, hflow, hanch, hsupp, hNt] with n h0 ht hs hf han hfin hNt'
  exact countSystemSolution_eq_tsum_div γ h0 ht hs hf han hfin hNt'

end Equivalence

end CountableSkeleton

end PricedGrammars
