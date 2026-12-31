/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import PricedGrammars.Classical.Probability.SumRatio
public import PricedGrammars.Countable.PooledPart
public import PricedGrammars.Countable.TopmostVisits
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealLimitSeries
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.Classical.Probability.SumRatioMaximal
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PooledConsistency

/-!
# The pooled part through rules at any depth of nesting

Draw finished derivations from a start `s` independently from a law `Q` that finishes from `s`, at a
positive charge. At a visited rule `R` of finite expected charge this module proves the strong
consistency of the pooled part at `R`, the part of its average pooled production charge that comes
through a set `U` of rules that may lead to each other and to themselves in any way, but not back to
`R`. The condition is one finite sum over `U`: the expected references from `R` to a rule, times the
expected charge below its visits in a derivation from the rule, with a factor logarithmic in the
mean number of topmost visits of a draw that visits the rule. The sum is finite, with nothing
further asked, where one number bounds the expected visits to each rule of `U` of a draw that visits
it.

## Main results

* `CountableSkeleton.pooledPartConsistent_of_tsum_log_ne_top` — sets `U` of rules that do not lead
  to `R`, with
  `Σ_{S ∈ U} M_Q(R, S)·Gr_Q(S, S)·Γ̄^γ_Q(S)·(1 + log (1 + μ_S)) < ∞`.
* `CountableSkeleton.pooledPartConsistent_of_treeLawVisitation_le` — sets `U` of rules that do not
  lead to `R`, where the draws that visit a rule of `U` visit it at most `C` times in the mean, one
  finite `C` for all.
* `CountableSkeleton.pooledPartConsistent_of_visitCount_le` — sets `U` of rules that no derivation
  of positive mass from `s` visits more than `m` times, one `m` for all.
* `CountableSkeleton.exists_derivation_natCast_le_visitCount` — a visited rule on a cycle of
  references of positive probability is visited any number of times by derivations of positive mass
  from `s`.

## Modeling decisions

* The mean `μ_S`, over the draws that visit `S`, of the number of topmost visits to `S` is
  `CountableSkeleton.topmostVisitMean`, a quotient in `[0, ∞]`; its logarithm is `ENNReal.log` read
  in `[0, ∞]`, `∞` at `∞`.
* **Notation**: `Gr_Q(S, T)` is the expected number of visits to `T` in a derivation from `S`
  (`CountableSkeleton.treeLawVisitation`), `M_Q(R, S)` the expected number of references from `R` to
  `S` (`CountableSkeleton.meanMatrix`), `Γ̄^γ_Q(S)` the expected charge
  (`CountableSkeleton.expectedCharge`). A rule `R` is visited when `Gr_Q(s, R) ≠ 0`. A rule `S`
  leads to `R` when `Gr_Q(S, R) ≠ 0`.
* A visit to `S` is topmost when it lies below no other visit to `S`.
* The conditions on a rule of `U` are asked only where `R` references it under the law.
* A term of the pooled part is compared with the ratio of sums `MeasureTheory.sumRatio` of three
  statistics of a draw: the references to the topmost visits, the topmost visits, and the subtree
  charges at all visits. All visits are at least as many as the topmost ones, so the ratio is an
  upper bound.

## Scope

* The draws are jointly independent.
* The conditions are sufficient; nothing is stated about their necessity.
* Rules that lead back to `R` are outside the first two results; the third excludes them by its
  hypothesis.

## Tags

pooled estimate, strong consistency, nested visits, topmost visit, maximal inequality
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Derivations with many visits -/

/-- A derivation of positive mass from `B` is a child of a derivation of positive mass from every
rule `A` that references `B` with positive probability and from which the law finishes; the parent
has at least as many visits to `S` as the child, and at least one more where `A = S`. -/
theorem exists_derivation_of_meanMatrix_ne_zero (Q : G.ProperLaw) {A B : V}
    (hA : G.extinctionVector Q.rows A = 1) (h : G.meanMatrix Q.rows A B ≠ 0) (S : V)
    (σ : G.Derivation B) (hσ : G.derivMass Q.rows σ ≠ 0) :
    ∃ τ : G.Derivation A, G.derivMass Q.rows τ ≠ 0 ∧ σ.visitCount S ≤ τ.visitCount S ∧
      (A = S → σ.visitCount S + 1 ≤ τ.visitCount S) := by
  classical
  obtain ⟨p, hp, hpB⟩ := (meanMatrix_ne_zero_iff Q.rows A B).1 h
  have hex : ∀ x : Σ T : (G.mult A p).support, Fin (G.mult A p T),
      ∃ τ : G.Derivation x.1.1, G.derivMass Q.rows τ ≠ 0 := fun x => by
    have hT : G.meanMatrix Q.rows A x.1.1 ≠ 0 :=
      (meanMatrix_ne_zero_iff Q.rows A _).2 ⟨p, hp, Finsupp.mem_support_iff.1 x.1.2⟩
    have hv : G.treeLawVisitation Q.rows A x.1.1 ≠ 0 :=
      (NonnegKernel.green_apply_ne_zero_iff _ _ _).2 (Relation.ReflTransGen.single hT)
    have h1 := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hA hv
    by_contra hne
    push Not at hne
    rw [← tsum_derivMass, ENNReal.tsum_eq_zero.2 hne] at h1
    exact zero_ne_one h1
  choose c₀ hc₀ using hex
  let x₀ : Σ T : (G.mult A p).support, Fin (G.mult A p T) :=
    ⟨⟨B, Finsupp.mem_support_iff.2 hpB⟩, ⟨0, Nat.pos_of_ne_zero hpB⟩⟩
  let c : ∀ x : Σ T : (G.mult A p).support, Fin (G.mult A p T), G.Derivation x.1.1 :=
    Function.update c₀ x₀ σ
  have hcx : c x₀ = σ := Function.update_self _ _ _
  have hle : σ.visitCount S ≤ ∑ x, (c x).visitCount S := by
    conv_lhs => rw [← hcx]
    exact Finset.single_le_sum (f := fun x => (c x).visitCount S) (fun _ _ => zero_le)
      (Finset.mem_univ x₀)
  have hvis : (Derivation.node p ((G.childrenEquiv p).symm c)).visitCount S =
      (if A = S then 1 else 0) + ∑ x, (c x).visitCount S := by
    simp only [Derivation.visitCount_eq_nodeSum]
    rw [Derivation.nodeSum_node_eq_sum_ref, Equiv.apply_symm_apply]
  refine ⟨.node p ((G.childrenEquiv p).symm c), ?_, ?_, fun hAS => ?_⟩
  · rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
    refine mul_ne_zero hp (Finset.prod_ne_zero_iff.2 fun x _ => ?_)
    by_cases hx : x = x₀
    · subst hx
      rwa [hcx]
    · simp only [c, Function.update_of_ne hx]
      exact hc₀ x
  · rw [hvis]
    exact hle.trans le_add_self
  · rw [hvis, if_pos hAS, add_comm]
    exact add_le_add le_rfl hle

/-- A derivation of positive mass from `B` is part of one from every rule `A` that leads to `B` and
from which the law finishes, with at least as many visits to a given rule `S`. -/
theorem exists_derivation_of_treeLawVisitation_ne_zero (Q : G.ProperLaw) {A B : V}
    (hA : G.extinctionVector Q.rows A = 1) (h : G.treeLawVisitation Q.rows A B ≠ 0) (S : V)
    (σ : G.Derivation B) (hσ : G.derivMass Q.rows σ ≠ 0) :
    ∃ τ : G.Derivation A, G.derivMass Q.rows τ ≠ 0 ∧ σ.visitCount S ≤ τ.visitCount S := by
  have h1 := (NonnegKernel.green_apply_ne_zero_iff _ _ _).1 h
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨σ, hσ, le_rfl⟩
  | @head A T hAT hTB ih =>
    have hT := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hA
      ((NonnegKernel.green_apply_ne_zero_iff _ _ _).2 (Relation.ReflTransGen.single hAT))
    obtain ⟨τ, h2, h3⟩ := ih hT ((NonnegKernel.green_apply_ne_zero_iff _ _ _).2 hTB)
    obtain ⟨τ', h4, h5, -⟩ := exists_derivation_of_meanMatrix_ne_zero Q hA hAT S τ h2
    exact ⟨τ', h4, h3.trans h5⟩

/-- **A rule on a cycle is visited any number of times**: when the law finishes from `s` and visits
`S`, `R` references `S` with positive probability and `S` leads to `R`, then for every `k` some
derivation of positive mass from `s` has at least `k` visits to `S`. -/
theorem exists_derivation_natCast_le_visitCount (Q : G.ProperLaw) {s R S : V}
    (hs : G.extinctionVector Q.rows s = 1) (hv : G.treeLawVisitation Q.rows s S ≠ 0)
    (hRS : G.meanMatrix Q.rows R S ≠ 0) (hSR : G.treeLawVisitation Q.rows S R ≠ 0) (k : ℕ) :
    ∃ τ : G.Derivation s, G.derivMass Q.rows τ ≠ 0 ∧ (k : ℝ≥0∞) ≤ τ.visitCount S := by
  have hS := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv
  have hR := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hS hSR
  have key : ∀ k : ℕ, ∃ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 ∧
      (k : ℝ≥0∞) ≤ σ.visitCount S := by
    intro k
    induction k with
    | zero =>
      by_contra hne
      push Not at hne
      have h1 := hS
      rw [← tsum_derivMass, ENNReal.tsum_eq_zero.2 fun σ => by
        by_contra h
        simpa using hne σ h] at h1
      exact zero_ne_one h1
    | succ k ih =>
      obtain ⟨σ, h1, h2⟩ := ih
      obtain ⟨τ, h3, h4, h5⟩ := exists_derivation_of_meanMatrix_ne_zero Q hR hRS S σ h1
      rw [Nat.cast_add_one]
      rcases ((NonnegKernel.green_apply_ne_zero_iff _ _ _).1 hSR).cases_head with h | ⟨T, h, h'⟩
      · subst h
        exact ⟨τ, h3, (add_le_add h2 le_rfl).trans (h5 rfl)⟩
      · have hT := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hS
          ((NonnegKernel.green_apply_ne_zero_iff _ _ _).2 (Relation.ReflTransGen.single h))
        obtain ⟨τ', h6, h7⟩ := exists_derivation_of_treeLawVisitation_ne_zero Q hT
          ((NonnegKernel.green_apply_ne_zero_iff _ _ _).2 h') S τ h3
        obtain ⟨τ'', h8, -, h9⟩ := exists_derivation_of_meanMatrix_ne_zero Q hS h S τ' h6
        exact ⟨τ'', h8, (add_le_add (h2.trans (h4.trans h7)) le_rfl).trans (h9 rfl)⟩
  obtain ⟨σ, h1, h2⟩ := key k
  obtain ⟨τ, h3, h4⟩ := exists_derivation_of_treeLawVisitation_ne_zero Q hs hv S σ h1
  exact ⟨τ, h3, h2.trans h4⟩

/-! ### The statistics of a rule -/

open Classical in
/-- The sum of the subtree charges at the visits to a rule `S`, over a derivation. -/
def Derivation.subtreeChargeNNReal (γ : ∀ R, G.Production R → ℝ≥0) (S : V) {R : V}
    (τ : G.Derivation R) : ℝ≥0 :=
  (τ.nodeSum fun T σ => if T = S then σ.accumulatedCharge γ else 0).toNNReal

open Classical in
theorem Derivation.coe_subtreeChargeNNReal (γ : ∀ R, G.Production R → ℝ≥0) (S : V) {R : V}
    (τ : G.Derivation R) : (τ.subtreeChargeNNReal γ S : ℝ≥0∞) =
      τ.nodeSum fun T σ => if T = S then σ.accumulatedCharge γ else 0 :=
  ENNReal.coe_toNNReal (Derivation.nodeSum_ne_top (fun T σ => by
    split_ifs
    · exact σ.accumulatedCharge_ne_top γ
    · exact ENNReal.zero_ne_top) τ)

/-- The mean of a statistic of a derivation as an integral. The integral is against the derivation
law of `Q` from `s`, and `Q` finishes from `s`. -/
theorem lintegral_derivPMF (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
    (f : G.Derivation s → ℝ≥0∞) :
    ∫⁻ τ, f τ ∂(G.derivPMF Q.rows hs).toMeasure = ∑' τ, G.derivMass Q.rows τ * f τ :=
  PMF.lintegral_toMeasure _ f

/-- **The three statistics of a rule** `S` in a draw: the references from `R` to the topmost visits,
the topmost visits, and the subtree charges at all visits, whose mean given the other two is at most
the topmost visits times `Gr_Q(S, S)·Γ̄^γ_Q(S)`. The law finishes from `s` and from `S`. -/
theorem hasMeanLeGiven_subtreeChargeNNReal (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) (γ : ∀ R, G.Production R → ℝ≥0) (R : V) {S : V}
    (hS : G.extinctionVector Q.rows S = 1) :
    HasMeanLeGiven (G.derivPMF Q.rows hs).toMeasure
      (fun τ => (τ.topmostReferenceCount R S : ℝ≥0)) (fun τ => (τ.topmostVisitCount S : ℝ≥0))
      (fun τ => τ.subtreeChargeNNReal γ S)
      (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) := by
  classical
  refine ⟨Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    fun τ => by exact_mod_cast τ.topmostReferenceCount_le_topmostVisitCount R S,
    fun τ h => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h), fun φ _ hφ => ?_⟩
  let ψ : ℕ → ℕ → ℝ≥0∞ := fun a b => if h : ∃ τ : G.Derivation s, τ.topmostReferenceCount R S = a ∧
    τ.topmostVisitCount S = b then φ h.choose else 0
  have hψ : ∀ τ, φ τ = ψ (τ.topmostReferenceCount R S) (τ.topmostVisitCount S) := fun τ => by
    have h : ∃ τ' : G.Derivation s, τ'.topmostReferenceCount R S = τ.topmostReferenceCount R S ∧
        τ'.topmostVisitCount S = τ.topmostVisitCount S := ⟨τ, rfl, rfl⟩
    simp only [ψ, dif_pos h]
    exact hφ _ _ (by exact_mod_cast h.choose_spec.1.symm) (by exact_mod_cast h.choose_spec.2.symm)
  have hg : ∑' σ : G.Derivation S, G.derivMass Q.rows σ *
      σ.nodeSum (fun T σ => if T = S then σ.accumulatedCharge γ else 0) =
        G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S := by
    rw [tsum_derivMass_mul_nodeSum_eq Q _ hS, potential_eq_tsum_treeLawVisitation_mul,
      tsum_eq_single S fun T hT => ?_]
    · simp only [if_true]
      rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hS]
    · simp [hT]
  rw [lintegral_derivPMF Q hs, lintegral_derivPMF Q hs]
  simp only [hψ, Derivation.coe_subtreeChargeNNReal, ENNReal.coe_natCast]
  rw [tsum_derivMass_mul_nodeSum_mul_eq Q R hS (fun T hT _ => if_neg hT) ψ s, hg]

/-- The mean number of references from `R` to the topmost visits to `S`, where `S` does not lead to
`R`, is the expected visits to `R` times the expected references from `R` to `S`. Here the law
finishes from `s` and from `S`. -/
theorem lintegral_topmostReferenceCount (Q : G.ProperLaw) {s R S : V}
    (hs : G.extinctionVector Q.rows s = 1) (hS : G.extinctionVector Q.rows S = 1)
    (hSR : G.treeLawVisitation Q.rows S R = 0) :
    ∫⁻ τ, ((τ.topmostReferenceCount R S : ℝ≥0) : ℝ≥0∞) ∂(G.derivPMF Q.rows hs).toMeasure =
      G.treeLawVisitation Q.rows s R * G.meanMatrix Q.rows R S := by
  rw [lintegral_derivPMF, meanMatrix_apply, ← tsum_derivMass_mul_statisticSumAt Q hs]
  refine tsum_congr fun τ => ?_
  by_cases hτ : G.derivMass Q.rows τ = 0
  · rw [hτ, zero_mul, zero_mul]
  · rw [Derivation.statisticSumAt_mult_eq_topmostReferenceCount Q hS hSR τ hτ, ENNReal.coe_natCast]

/-- The mean number of topmost visits over the derivations with a visit is the quotient of an
integral and a probability. Here the law finishes from `s`. -/
theorem lintegral_topmostVisitCount_div (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) (S : V) :
    (∫⁻ τ, ((τ.topmostVisitCount S : ℝ≥0) : ℝ≥0∞) ∂(G.derivPMF Q.rows hs).toMeasure) /
      (G.derivPMF Q.rows hs).toMeasure {τ | (τ.topmostVisitCount S : ℝ≥0) ≠ 0} =
        G.topmostVisitMean Q.rows s S := by
  classical
  rw [lintegral_derivPMF, topmostVisitMean]
  simp only [ENNReal.coe_natCast]
  congr 1
  rw [PMF.toMeasure_apply _ (Derivation.measurableSet _), visitProbability]
  refine tsum_congr fun τ => ?_
  by_cases h : τ.visitCount S = 0
  · rw [if_pos h, Set.indicator_of_notMem]
    simpa using (τ.topmostVisitCount_eq_zero_iff S).2 h
  · rw [if_neg h, Set.indicator_of_mem, derivPMF_apply]
    simpa using mt (τ.topmostVisitCount_eq_zero_iff S).1 h

/-- A rule `R` that references with positive probability a rule `S`, which does not lead back to
`R`, is expected to be visited finitely often where the mean number of topmost visits to `S` is
finite. Here the law finishes from `s` and from `S`. -/
theorem treeLawVisitation_ne_top_of_topmostVisitMean_ne_top (Q : G.ProperLaw) {s R S : V}
    (hs : G.extinctionVector Q.rows s = 1) (hS : G.extinctionVector Q.rows S = 1)
    (hSR : G.treeLawVisitation Q.rows S R = 0) (hRS : G.meanMatrix Q.rows R S ≠ 0)
    (h : G.topmostVisitMean Q.rows s S ≠ ⊤) : G.treeLawVisitation Q.rows s R ≠ ⊤ := by
  intro htop
  refine h ?_
  have h3 : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.topmostVisitCount S = ⊤ := by
    refine top_le_iff.1 ?_
    calc ⊤ = G.treeLawVisitation Q.rows s R * G.meanMatrix Q.rows R S := by
          rw [htop, ENNReal.top_mul hRS]
      _ ≤ _ := by
          rw [← lintegral_topmostReferenceCount Q hs hS hSR, lintegral_derivPMF]
          refine ENNReal.tsum_le_tsum fun τ => mul_le_mul_right ?_ _
          rw [ENNReal.coe_natCast]
          exact Nat.cast_le.2 (τ.topmostReferenceCount_le_topmostVisitCount R S)
  rw [topmostVisitMean, h3]
  exact ENNReal.top_div_of_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (visitProbability_le_one Q s S))

/-! ### The pooled part through rules at any depth of nesting -/

/-- One term of the pooled part is at most the ratio of sums of its rule `S` times the number of
draws per visit to `R`, for derivations of positive mass, where `S` does not lead to `R`. Here the
law finishes from `S`. -/
theorem Corpus.countKernel_mul_pooledCharge_le_sumRatio (Q : G.ProperLaw)
    (γ : ∀ R, G.Production R → ℝ≥0) {s R S : V} (hS : G.extinctionVector Q.rows S = 1)
    (hSR : G.treeLawVisitation Q.rows S R = 0) (σ : ℕ → G.Derivation s)
    (hσ : ∀ i, G.derivMass Q.rows (σ i) ≠ 0) (n : ℕ) :
    G.countKernel (Corpus.ofSeq σ n).count R S * (Corpus.ofSeq σ n).pooledCharge γ S ≤
      sumRatio (fun τ => (τ.topmostReferenceCount R S : ℝ≥0))
        (fun τ => (τ.topmostVisitCount S : ℝ≥0))
        (fun τ => τ.subtreeChargeNNReal γ S) n σ * (n / (Corpus.ofSeq σ n).ruleCount R) := by
  classical
  set E := firstSum (fun τ : G.Derivation s => (τ.topmostReferenceCount R S : ℝ≥0)) n σ with hE
  set W := firstSum (fun τ : G.Derivation s => (τ.topmostVisitCount S : ℝ≥0)) n σ with hW
  set A := firstSum (fun τ : G.Derivation s => τ.subtreeChargeNNReal γ S) n σ with hA
  have hker : G.countKernel (Corpus.ofSeq σ n).count R S =
      E / (Corpus.ofSeq σ n).ruleCount R := by
    have h1 : ∑' q, (Corpus.ofSeq σ n).count R q * (G.mult R q S : ℝ≥0∞) = E := by
      rw [tsum_ofSeq_count_mul, hE, firstSum, ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Derivation.statisticSumAt_mult_eq_topmostReferenceCount Q hS hSR _ (hσ i),
            ENNReal.coe_natCast]
    rw [← h1, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun q => by rw [countFreq_apply, div_eq_mul_inv, mul_right_comm]; rfl
  have hch : (Corpus.ofSeq σ n).pooledCharge γ S ≤ (A : ℝ≥0∞) / W := by
    have h1 : (Corpus.ofSeq σ n).subtreeCharge γ S = A := by
      rw [Corpus.ofSeq_subtreeCharge, hA, firstSum, ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Derivation.coe_subtreeChargeNNReal]
        rfl
    rw [Corpus.pooledCharge, h1]
    refine ENNReal.div_le_div_left ?_ _
    rw [Corpus.ofSeq_ruleCount, hW, firstSum, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_le_sum fun i _ => by
      rw [ENNReal.coe_natCast]
      exact (σ i).topmostVisitCount_le_visitCount S
  have hEW : E ≤ W := Finset.sum_le_sum fun i _ =>
    Nat.cast_le.2 ((σ i).topmostReferenceCount_le_topmostVisitCount R S)
  rw [hker]
  by_cases hW0 : W = 0
  · have hE0 : E = 0 := le_antisymm (hEW.trans hW0.le) zero_le
    rw [hE0, ENNReal.coe_zero, ENNReal.zero_div, zero_mul]
    exact zero_le
  have hn : (n : ℝ≥0) ≠ 0 := by
    intro h0
    have h0' : n = 0 := by exact_mod_cast h0
    subst h0'
    exact hW0 (by simp [hW, firstSum])
  refine (mul_le_mul_right hch _).trans (le_of_eq ?_)
  rw [sumRatio, ← hE, ← hW, ← hA, ENNReal.coe_div (mul_ne_zero hn hW0), ENNReal.coe_mul,
    ENNReal.coe_mul, ENNReal.coe_natCast]
  have hnn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hnn) (Or.inl (ENNReal.natCast_ne_top n))]
  calc (E : ℝ≥0∞) * ((Corpus.ofSeq σ n).ruleCount R)⁻¹ * (A * (W : ℝ≥0∞)⁻¹)
      = (n : ℝ≥0∞)⁻¹ * n * (E * A * (W : ℝ≥0∞)⁻¹ * ((Corpus.ofSeq σ n).ruleCount R)⁻¹) := by
        rw [ENNReal.inv_mul_cancel hnn (ENNReal.natCast_ne_top n)]
        ring
    _ = _ := by ring

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
  {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {R : V}
  (hv : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
include hm hlaw hind hγ hv hfin

omit hm hlaw hind hfin [IsProbabilityMeasure P] in
include hs in
/-- Where `R` is a visited rule, `W` is a nonempty set of rules that `R` references with positive
probability and none of which leads back to `R`, and
`Σ_{S ∈ W} M_Q(R, S)·Gr_Q(S, S)·Γ̄^γ_Q(S)·(1 + log (1 + μ_S)) < ∞`, `μ_S` the mean number of topmost
visits to `S` of a draw that visits `S`, `R` is expected to be visited finitely often. Here the law
finishes from `s` and the charge is positive on every production. -/
theorem treeLawVisitation_ne_top_of_tsum_log_ne_top {W : Set V}
    (hW : ∀ S ∈ W, G.meanMatrix Q.rows R S ≠ 0)
    (hflat : ∀ S ∈ W, G.treeLawVisitation Q.rows S R = 0)
    (hU : ∑' S : W, G.meanMatrix Q.rows R S *
      (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) *
        (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal) ≠ ⊤)
    (hne : W.Nonempty) : G.treeLawVisitation Q.rows s R ≠ ⊤ := by
  classical
  obtain ⟨S, hS⟩ := hne
  have h1 := ENNReal.ne_top_of_tsum_ne_top hU ⟨S, hS⟩
  have hSS : G.treeLawVisitation Q.rows S S ≠ 0 := by
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same]
    exact (zero_lt_one.trans_le le_self_add).ne'
  have h2 : (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal) ≠ ⊤ := fun h =>
    h1 (ENNReal.mul_eq_top.2 (Or.inl ⟨mul_ne_zero (hW S hS)
      (mul_ne_zero hSS (expectedCharge_pos hγ Q S).ne'), h⟩))
  refine treeLawVisitation_ne_top_of_topmostVisitMean_ne_top Q hs
    (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs
      (treeLawVisitation_ne_zero_of_meanMatrix_ne_zero hv (hW S hS)))
    (hflat S hS) (hW S hS) fun h4 => h2 ?_
  rw [h4]
  simp

omit hfin in
/-- Let `R` be a visited rule and `W` a set of rules that `R` references with positive probability,
none of which leads back to `R`, with
`Σ_{S ∈ W} M_Q(R, S)·Gr_Q(S, S)·Γ̄^γ_Q(S)·(1 + log (1 + μ_S)) < ∞`, `μ_S` the mean number of topmost
visits to `S` of a draw that visits `S`. Then almost surely, for every `c > 0`, the ratios of sums
of the rules of `W` outside some finite set sum to at most `c` at every number of draws. Here the
charge is positive on every production, and the draws are jointly independent derivations from `s`,
each with the law of `Q`, which finishes from `s`. -/
theorem ae_exists_finset_tsum_visitRatio_le {W : Set V}
    (hW : ∀ S ∈ W, G.meanMatrix Q.rows R S ≠ 0)
    (hflat : ∀ S ∈ W, G.treeLawVisitation Q.rows S R = 0)
    (hU : ∑' S : W, G.meanMatrix Q.rows R S *
      (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) *
        (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ c : ℝ≥0∞, c ≠ 0 → ∃ F : Finset W, ∀ n, ∑' S : {S // S ∉ F},
      (sumRatio (fun τ : G.Derivation s => (τ.topmostReferenceCount R (S.1 : V) : ℝ≥0))
        (fun τ => (τ.topmostVisitCount (S.1 : V) : ℝ≥0))
        (fun τ => τ.subtreeChargeNNReal γ (S.1 : V)) n (fun i => Y i ω) : ℝ≥0∞) ≤ c := by
  have hvis : ∀ S ∈ W, G.treeLawVisitation Q.rows s S ≠ 0 := fun S hS =>
    treeLawVisitation_ne_zero_of_meanMatrix_ne_zero hv (hW S hS)
  have hWc : Countable W := ((countable_treeLawVisitation_ne_zero Q hs).mono hvis).to_subtype
  have hWs : ∀ S ∈ W, G.extinctionVector Q.rows S = 1 := fun S hS =>
    extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs (hvis S hS)
  refine ae_exists_finset_tsum_sumRatio_le (P := P) (ι := W)
    (fun S => hasMeanLeGiven_subtreeChargeNNReal Q hs γ R (hWs S S.2)) hm hlaw hind ?_
  rcases W.eq_empty_or_nonempty with h0 | hne
  · have : IsEmpty W := Set.isEmpty_coe_sort.2 h0
    rw [tsum_empty]
    exact ENNReal.zero_ne_top
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.ofNat_ne_top (n := 4))
        (treeLawVisitation_ne_top_of_tsum_log_ne_top Q hs hγ hv hW hflat hU hne)) hU) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun S => ?_
    rw [lintegral_topmostReferenceCount Q hs (hWs S S.2) (hflat S S.2),
      lintegral_topmostVisitCount_div Q hs S]
    have h2 : ∀ x : ℝ≥0∞, 4 + 2 * x ≤ 4 * (1 + x) := fun x => by
      rw [mul_add, mul_one]
      gcongr
      norm_num
    refine (mul_le_mul_right (h2 _) _).trans (le_of_eq ?_)
    ring

/-- At a visited rule `R` of finite expected charge the pooled part through a set `W` of rules that
`R` references with positive probability, none of which leads back to `R`, is strongly consistent
where `Σ_{S ∈ W} M_Q(R, S)·Gr_Q(S, S)·Γ̄^γ_Q(S)·(1 + log (1 + μ_S)) < ∞`, `μ_S` the mean number of
topmost visits to `S` of a draw that visits `S`. Here the charge is positive on every production,
and the draws are jointly independent derivations from `s`, each with the law of `Q`, which finishes
from `s`. -/
theorem pooledPartConsistent_of_forall_meanMatrix_ne_zero {W : Set V}
    (hW : ∀ S ∈ W, G.meanMatrix Q.rows R S ≠ 0)
    (hflat : ∀ S ∈ W, G.treeLawVisitation Q.rows S R = 0)
    (hU : ∑' S : W, G.meanMatrix Q.rows R S *
      (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) *
        (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal) ≠ ⊤) :
    PooledPartConsistent γ Q P Y R W := by
  rcases W.eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    exact pooledPartConsistent_of_finite Q hs hm hlaw hind hγ hv hfin Set.finite_empty
  have hWs : ∀ S ∈ W, G.extinctionVector Q.rows S = 1 := fun S hS =>
    extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs
      (treeLawVisitation_ne_zero_of_meanMatrix_ne_zero hv (hW S hS))
  filter_upwards [ae_exists_finset_tsum_visitRatio_le Q hs hm hlaw hind hγ hv hW hflat hU,
    ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin,
    ae_tendsto_ruleCount_div Q hs hlaw (fun i j hij => hind.indepFun hij)
      (treeLawVisitation_ne_top_of_tsum_log_ne_top Q hs hγ hv hW hflat hU hne),
    ae_forall_derivMass_ne_zero Q hs hlaw] with ω h1 h2 h3 h4
  refine ENNReal.tendsto_tsum_of_finset_tail_le (fun S : W => (h2.2.2 S).1) fun c hc => ?_
  -- the draws per visit to `R` are bounded in the end
  have hinv : Tendsto (fun n : ℕ => (n : ℝ≥0∞) / (Corpus.ofSeq (fun i => Y i ω) n).ruleCount R)
      atTop (𝓝 (G.treeLawVisitation Q.rows s R)⁻¹) := by
    refine (tendsto_inv_iff.2 h3).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top n))
      (Or.inl (Nat.cast_ne_zero.2 hn.ne'))
  set κ := (G.treeLawVisitation Q.rows s R)⁻¹ + 1 with hκ
  have hκt : κ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hv, ENNReal.one_ne_top⟩
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  have hlt : (G.treeLawVisitation Q.rows s R)⁻¹ < κ :=
    ENNReal.lt_add_right (ENNReal.inv_ne_top.2 hv) one_ne_zero
  obtain ⟨F, hF⟩ := h1 (c / κ) (ENNReal.div_ne_zero.2 ⟨hc, hκt⟩)
  refine ⟨F, ?_⟩
  filter_upwards [hinv.eventually_lt_const hlt] with n hn
  have hterm : ∀ S : W, G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
      (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S ≤
        (sumRatio (fun τ : G.Derivation s => (τ.topmostReferenceCount R (S : V) : ℝ≥0))
          (fun τ => (τ.topmostVisitCount (S : V) : ℝ≥0)) (fun τ => τ.subtreeChargeNNReal γ (S : V))
              n
            (fun i => Y i ω) : ℝ≥0∞) * κ := fun S => by
    have h5 := Corpus.countKernel_mul_pooledCharge_le_sumRatio Q γ (hWs S S.2) (hflat S S.2)
      (fun i => Y i ω) h4 n
    exact h5.trans (mul_le_mul_right hn.le _)
  have hsum := ENNReal.tsum_le_tsum fun S : {S // S ∉ F} => hterm S.1
  rw [ENNReal.tsum_mul_right] at hsum
  have h6 := mul_le_mul_left (hF n) κ
  rw [ENNReal.div_mul_cancel hκ0 hκt] at h6
  exact hsum.trans h6

/-- **The pooled part through rules at any depth of nesting**: at a visited rule `R` of finite
expected charge, the pooled part through a set `U` of rules, none of which leads back to `R` if `R`
references it with positive probability, is strongly consistent where
`Σ_{S ∈ U} M_Q(R, S)·Gr_Q(S, S)·Γ̄^γ_Q(S)·(1 + log (1 + μ_S)) < ∞`, `μ_S` the mean number of topmost
visits to `S` of a draw that visits `S`. Nothing is asked of the expected charge from the start, nor
of how the rules of `U` lead to each other. Here the charge is positive on every production, and the
draws are jointly independent derivations from `s`, each with the law of `Q`, which finishes from
`s`. -/
theorem pooledPartConsistent_of_tsum_log_ne_top {U : Set V}
    (hflat : ∀ S ∈ U, G.meanMatrix Q.rows R S ≠ 0 → G.treeLawVisitation Q.rows S R = 0)
    (hU : ∑' S : U, G.meanMatrix Q.rows R S *
      (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) *
        (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal) ≠ ⊤) :
    PooledPartConsistent γ Q P Y R U := by
  -- the rules of `U` that `R` references
  set W : Set V := {S | S ∈ U ∧ G.meanMatrix Q.rows R S ≠ 0} with hW
  have hrestr : ∀ f : V → ℝ≥0∞, (∀ S, G.meanMatrix Q.rows R S = 0 → f S = 0) →
      ∑' S : U, f S = ∑' S : W, f S := fun f hf => by
    rw [tsum_subtype U f, tsum_subtype W f]
    refine tsum_congr fun S => ?_
    by_cases h1 : S ∈ W
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1.1]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : S ∈ U
      · rw [Set.indicator_of_mem h2]
        exact hf S (by_contra fun h3 => h1 ⟨h2, h3⟩)
      · exact Set.indicator_of_notMem h2 f
  have h1 := pooledPartConsistent_of_forall_meanMatrix_ne_zero Q hs hm hlaw hind hγ hv hfin
    (W := W) (fun S hS => hS.2) (fun S hS => hflat S hS.1 hS.2) (by
      rwa [← hrestr (fun S => G.meanMatrix Q.rows R S *
        (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) *
          (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal))
        fun S h => by rw [h, zero_mul, zero_mul]])
  filter_upwards [h1, ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin] with ω h1 h2
  rw [hrestr (fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S)
    fun S h => by rw [h, zero_mul]]
  exact h1.congr fun n => (hrestr (fun S =>
    G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
      (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S)
    fun S h => by rw [(h2.2.2 S).2.2 h, zero_mul]).symm

/-- **Draws that visit each rule a bounded number of times in the mean**: at a visited rule `R` of
finite expected charge, the pooled part through a set `U` of rules is strongly consistent when no
rule `S` of `U` that `R` references with positive probability leads back to `R`, and the expected
visits to each such `S` are at most `C` times the probability of a visit to `S`, one finite `C` for
all. Here the charge is positive on every production, and the draws are jointly independent
derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem pooledPartConsistent_of_treeLawVisitation_le {U : Set V}
    (hflat : ∀ S ∈ U, G.meanMatrix Q.rows R S ≠ 0 → G.treeLawVisitation Q.rows S R = 0)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hU : ∀ S ∈ U, G.meanMatrix Q.rows R S ≠ 0 →
      G.treeLawVisitation Q.rows s S ≤ C * G.visitProbability Q.rows s S) :
    PooledPartConsistent γ Q P Y R U := by
  classical
  refine pooledPartConsistent_of_tsum_log_ne_top Q hs hm hlaw hind hγ hv hfin hflat ?_
  have hlog : (ENNReal.log (1 + C)).toENNReal ≠ ⊤ := by
    rw [Ne, EReal.toENNReal_eq_top_iff, ENNReal.log_eq_top_iff]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hlog⟩))
      (tsum_meanMatrix_mul_expectedCharge_ne_top Q hfin U)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun S => ?_
  by_cases hRS : G.meanMatrix Q.rows R S = 0
  · rw [hRS, zero_mul, zero_mul]
    exact zero_le
  have hvS : G.treeLawVisitation Q.rows s S ≠ 0 :=
    let ⟨_, hq, hm⟩ := (meanMatrix_ne_zero_iff Q.rows R S).1 hRS
    treeLawVisitation_ne_zero_of_mem_support hv hq hm
  have hS := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hvS
  have hp0 := visitProbability_ne_zero Q hs hvS
  have hpt := ne_top_of_le_ne_top ENNReal.one_ne_top (visitProbability_le_one Q s (S : V))
  have h1 := hU S S.2 hRS
  rw [treeLawVisitation_eq_topmost_mul Q hs hS] at h1
  have hSS : G.treeLawVisitation Q.rows S S ≤ C := by
    refine (ENNReal.mul_le_mul_iff_right hp0 hpt).1 ?_
    rw [mul_comm _ C]
    exact (mul_le_mul_left (visitProbability_le_tsum_topmost Q.rows s S) _).trans h1
  have hμ : G.topmostVisitMean Q.rows s S ≤ C := by
    refine ENNReal.div_le_of_le_mul (le_trans (le_mul_of_one_le_right' ?_) h1)
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same]
    exact le_self_add
  calc G.meanMatrix Q.rows R S * (G.treeLawVisitation Q.rows S S * G.expectedCharge γ Q.rows S) *
        (1 + (ENNReal.log (1 + G.topmostVisitMean Q.rows s S)).toENNReal)
      ≤ G.meanMatrix Q.rows R S * (C * G.expectedCharge γ Q.rows S) *
        (1 + (ENNReal.log (1 + C)).toENNReal) := by
        gcongr
        exact EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (add_le_add le_rfl hμ))
    _ = _ := by ring

/-- **Draws that visit each rule a bounded number of times**: at a visited rule `R` of finite
expected charge, the pooled part through a set `U` of rules is strongly consistent when every
derivation of positive mass from the start visits each rule of `U` that `R` references at most `m`
times. No condition is asked on what the rules of `U` lead to. Here the charge is positive on every
production, and the draws are jointly independent derivations from `s`, each with the law of `Q`,
which finishes from `s`. -/
theorem pooledPartConsistent_of_visitCount_le {U : Set V} (m : ℕ)
    (hU : ∀ S ∈ U, G.meanMatrix Q.rows R S ≠ 0 → ∀ τ : G.Derivation s,
      G.derivMass Q.rows τ ≠ 0 → τ.visitCount S ≤ m) :
    PooledPartConsistent γ Q P Y R U := by
  classical
  refine pooledPartConsistent_of_treeLawVisitation_le Q hs hm hlaw hind hγ hv hfin
    (fun S hS hRS => ?_) (ENNReal.natCast_ne_top m) fun S hS hRS => ?_
  · by_contra hSR
    have hvS : G.treeLawVisitation Q.rows s S ≠ 0 :=
      let ⟨_, hq, hm⟩ := (meanMatrix_ne_zero_iff Q.rows R S).1 hRS
      treeLawVisitation_ne_zero_of_mem_support hv hq hm
    obtain ⟨τ, h1, h2⟩ := exists_derivation_natCast_le_visitCount Q hs hvS hRS hSR (m + 1)
    have h3 := h2.trans (hU S hS hRS τ h1)
    have h4 : m + 1 ≤ m := by exact_mod_cast h3
    omega
  · rw [← tsum_derivMass_mul_visitCount_eq Q hs S, visitProbability, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs with h
    · rw [h, mul_zero]
      exact zero_le
    · by_cases hτ : G.derivMass Q.rows τ = 0
      · rw [hτ, zero_mul]
        exact zero_le
      · rw [mul_comm]
        exact mul_le_mul_left (hU S hS hRS τ hτ) _

end Draws

end CountableSkeleton

end PricedGrammars
