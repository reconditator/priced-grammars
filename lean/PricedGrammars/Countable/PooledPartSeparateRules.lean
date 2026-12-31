/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PooledPart
public import PricedGrammars.Countable.WholeSubtreeSkeleton
import PricedGrammars.Classical.Analysis.ENNRealLimitSeries
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.IndependentDrawsPlugIn
import PricedGrammars.Countable.PooledConsistency
import PricedGrammars.Countable.PooledEqPlugIn

/-!
# The pooled estimate through rules that do not lead to one another

The rules of a set are separate here when none of them leads to another: no derivation of positive
probability from one has a visit to another. Draw finished derivations independently from a law that
finishes from the start, at a positive charge, and let `R` be a visited rule of finite expected
charge. This module proves that the pooled part at `R`, the part of its average pooled production
charge that comes through a set `U` of separate rules, is strongly consistent in two cases: when
also no rule of `U` leads back to itself, with no other hypothesis; and when the rules of `U` are
visited, do not lead to `R`, and the expected charge below the visits to `U` in a derivation from
`R` is finite. The expected charge from the start may be infinite.

In the second case the draws are folded at `U`: the subtree at each visit to a rule of `U` with no
such visit above it becomes one production. The average charge over all visits to a rule of `U` is
at most the average, over its topmost visits, those with no visit to the same rule above them, of
the charges at all visits in the subtree. The latter is the least solution of the count system of
the folded draws, and each part of that solution converges with the whole.

## Main results

* `CountableSkeleton.tendsto_tsum_countKernel_mul_countSystemSolution` — at a visited rule of finite
  expected charge, the part of the solution of the count system that comes through a set of rules
  converges with the solution, when no row of the law is lost in the limit of the count frequencies.
* `CountableSkeleton.pooledPartConsistent_of_forall_treeLawVisitation_eq_zero` — visited rules that
  do not lead to one another nor to `R`, each of which may lead back to itself, with
  `Σ_{S ∈ U} Gr_Q(R, S)·Γ̄^γ_Q(S) < ∞`.
* `CountableSkeleton.PooledPartConsistent.of_sep` — strong consistency through the rules of a set
  that `R` references with positive probability gives it through the set.
* `CountableSkeleton.pooledPartConsistent_of_treeLawVisitation_self_eq_one` — rules that lead
  neither to one another nor back to themselves, with no other hypothesis.

## Modeling decisions

* "`S` leads to another rule `T`" is `Gr_Q(S, T) ≠ 0`; a rule does not lead back to itself when
  `Gr_Q(S, S) = 1`, the visit at the root being the only one expected.
* **Notation**: `Gr_Q(S, T)` is the expected number of visits to `T` in a derivation from `S`
  (`CountableSkeleton.treeLawVisitation`), `M_Q(R, S)` the expected number of references from `R` to
  `S` (`CountableSkeleton.meanMatrix`), `Γ̄^γ_Q(S)` the expected charge
  (`CountableSkeleton.expectedCharge`). A rule `R` is visited when `Gr_Q(s, R) ≠ 0`.
* The draws are jointly independent, each with the law `CountableSkeleton.derivPMF` of `Q`; the
  charge is positive on every production.

## Scope

* The rule `R` is visited from the start and has finite expected charge.
* Rules of `U` that lead to one another are not treated here.

## Tags

pooled estimate, strong consistency, folding, topmost visits, count system
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The part of a solved charge that comes through a set of rules -/

section Limits

variable (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {s : V} {β : Type*} {l : Filter β}
  {N : β → ∀ R, G.Production R → ℝ≥0∞}

/-- **Each part of the solution converges with the whole**: let the probability of each production
of each visited rule be at most the lower limit of its count frequency. At a visited rule `R` of
finite expected charge where the solutions of the count systems tend to the expected charge, the
part of the solution that comes through the references to any set of rules tends to its value under
the law. -/
theorem tendsto_tsum_countKernel_mul_countSystemSolution
    (hrow : ∀ T, G.treeLawVisitation Q.rows s T ≠ 0 → ∀ p : G.Production T,
      Q.rows T p ≤ liminf (fun n => G.countFreq (N n) T p) l)
    {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
    (hx : Tendsto (fun n => G.countSystemSolution γ (N n) R) l
      (𝓝 (G.expectedCharge γ Q.rows R))) (U : Set V) :
    Tendsto (fun n => ∑' S : U, G.countKernel (N n) R S * G.countSystemSolution γ (N n) S) l
      (𝓝 (∑' S : U, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hsplit : ∀ (d : ℝ≥0∞) (f : V → ℝ≥0∞), d + ∑' S, f S =
      ∑' S : U, f S + (d + ∑' S : (Uᶜ : Set V), f S) := fun d f => by
    rw [← ENNReal.summable.tsum_add_tsum_compl ENNReal.summable (s := U)]
    ring
  have heq : G.expectedCharge γ Q.rows R = G.chargePerNode γ Q.rows R +
      ∑' S, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S :=
    congrFun (expectedCharge_eq γ Q.rows) R
  have heqn : ∀ n, G.countSystemSolution γ (N n) R = G.chargePerNode γ (G.countFreq (N n)) R +
      ∑' S, G.countKernel (N n) R S * G.countSystemSolution γ (N n) S := fun n =>
    congrFun (expectedCharge_eq γ (G.countFreq (N n))) R
  -- averages over the row lose nothing in the lower limit
  have hrowf : ∀ f : G.Production R → ℝ≥0∞, ∑' q, Q.rows R q * f q ≤
      liminf (fun n => ∑' q, G.countFreq (N n) R q * f q) l := fun f =>
    (ENNReal.tsum_le_tsum fun q => ENNReal.mul_le_liminf_mul (w := fun _ => f q) (hrow R hR q)
      (by rw [liminf_const])).trans (ENNReal.tsum_liminf_le_liminf_tsum _)
  have hterm : ∀ S, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S ≤
      liminf (fun n => G.countKernel (N n) R S * G.countSystemSolution γ (N n) S) l := fun S => by
    by_cases hS : G.meanMatrix Q.rows R S = 0
    · rw [hS, zero_mul]
      exact zero_le
    · obtain ⟨p, hp, hm⟩ := (meanMatrix_ne_zero_iff Q.rows R S).1 hS
      exact ENNReal.mul_le_liminf_mul (hrowf fun q => (G.mult R q S : ℝ≥0∞))
        (expectedCharge_le_liminf_of_rows_le_liminf γ Q hrow
          (treeLawVisitation_ne_zero_of_mem_support hR hp hm))
  have hsum : ∀ A : Set V, ∑' S : A, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S ≤
      liminf (fun n => ∑' S : A, G.countKernel (N n) R S * G.countSystemSolution γ (N n) S) l :=
    fun A => (ENNReal.tsum_le_tsum fun S : A => hterm S).trans
      (ENNReal.tsum_liminf_le_liminf_tsum _)
  rw [heq, hsplit] at hfin
  refine ENNReal.tendsto_left_of_tendsto_add hfin ?_ (hsum U)
    ((add_le_add (hrowf fun q => (γ R q : ℝ≥0∞)) (hsum Uᶜ)).trans
      (ENNReal.liminf_add_liminf_le _ _))
  rw [heq, hsplit] at hx
  exact hx.congr fun n => by rw [heqn, hsplit]; rfl

end Limits

/-! ### Folding and a rule that is not folded -/

/-- Folding gives no rule more visits. -/
theorem Derivation.visitCount_fold_le (U : Set V) (T : V) {R : V} (τ : G.Derivation R) :
    (τ.fold U).visitCount T ≤ τ.visitCount T := by
  classical
  rw [Derivation.visitCount_eq_nodeSum, Derivation.visitCount_eq_nodeSum]
  induction τ with
  | @node R p ch ih =>
    by_cases hR : R ∈ U
    · rw [Derivation.fold_of_mem hR]
      exact (Derivation.nodeSum_node_of_mult_eq_zero _ (mult_subtreeProduction _) _).trans_le
        (Derivation.le_nodeSum_node (fun R _ => if R = T then 1 else 0) p ch)
    · rw [Derivation.fold_node_of_notMem hR, Derivation.nodeSum_node', Derivation.nodeSum_node']
      exact add_le_add le_rfl (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ih S i)

section Folded

variable (Q : G.ProperLaw) {U : Set V}

/-- Visits at a rule that is not folded are kept by folding, in a derivation of positive mass, when
no folded rule leads to it. -/
theorem Derivation.visitCount_fold_of_notMem {T : V} (hT : T ∉ U)
    (hflat : ∀ S ∈ U, ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.visitCount T = 0)
    {R : V} (τ : G.Derivation R) (hτ : G.derivMass Q.rows τ ≠ 0) :
    (τ.fold U).visitCount T = τ.visitCount T := by
  rw [Derivation.visitCount_eq_statisticSumAt_one, Derivation.visitCount_eq_statisticSumAt_one]
  exact Derivation.statisticSumAt_fold_of_notMem Q hT (fun _ => 1) (fun S hS σ hσ => by
    rw [← Derivation.visitCount_eq_statisticSumAt_one]; exact hflat S hS σ hσ) _ (fun _ => rfl) τ hτ

/-- The count kernel at a rule that is not folded is kept by folding derivations of positive mass,
when no folded rule leads to it. -/
theorem countKernel_fold_of_notMem {T : V} (hT : T ∉ U)
    (hflat : ∀ S ∈ U, ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.visitCount T = 0)
    {s : V} (σ : ℕ → G.Derivation s) (hσ : ∀ i, G.derivMass Q.rows (σ i) ≠ 0) (n : ℕ) (S : V) :
    G.withSubtrees.countKernel (Corpus.ofSeq (fun i => (σ i).fold U) n).count T S =
      G.countKernel (Corpus.ofSeq σ n).count T S := by
  rw [Corpus.countKernel_count_eq_div, Corpus.countKernel_count_eq_div, tsum_ofSeq_count_mul,
    tsum_ofSeq_count_mul, Corpus.ofSeq_ruleCount, Corpus.ofSeq_ruleCount]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ =>
    Derivation.visitCount_fold_of_notMem Q hT hflat (σ i) (hσ i))
  refine Derivation.statisticSumAt_fold_of_notMem Q hT (fun q => (G.mult T q S : ℝ≥0∞))
    (fun S' hS' σ hσ => ?_) _ (fun _ => rfl) (σ i) (hσ i)
  rw [Derivation.statisticSumAt_eq_nodeSum]
  exact Derivation.nodeSum_eq_zero_of_visitCount_eq_zero
    (fun R hR σ => statisticAt_of_ne hR _ σ) σ (hflat S' hS' σ hσ)

variable (hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1)

/-- The expected references of the law from a rule that is not folded are kept by folding. Here the
law finishes from every folded rule. -/
theorem meanMatrix_foldedLaw_of_notMem {R : V} (hR : R ∉ U) (S : V) :
    G.withSubtrees.meanMatrix (foldedLaw Q U hU).rows R S = G.meanMatrix Q.rows R S := by
  rw [meanMatrix_apply, meanMatrix_apply, ← (ownProduction_injective R).tsum_eq fun p hp => ?_]
  · exact tsum_congr fun p => by rw [foldedLaw_rows_inl Q hU hR, mult_ownProduction]
  · rcases p with p | σ
    · exact ⟨p, rfl⟩
    · exact absurd (mul_eq_zero_of_left (foldedLaw_rows_inr_of_notMem Q hU hR σ) _) hp

/-- Folding keeps visited a rule that is not folded, when no folded rule leads to it. Here the law
finishes from `s` and from every folded rule. -/
theorem treeLawVisitation_foldedLaw_of_notMem {s T : V} (hs : G.extinctionVector Q.rows s = 1)
    (hT : T ∉ U)
    (hflat : ∀ S ∈ U, ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.visitCount T = 0)
    (hv : G.treeLawVisitation Q.rows s T ≠ 0) :
    G.withSubtrees.treeLawVisitation (foldedLaw Q U hU).rows s T ≠ 0 := by
  intro h0
  refine hv ?_
  rw [← tsum_derivMass_mul_visitCount_eq _ (extinctionVector_foldedLaw Q hU hs) T,
    ENNReal.tsum_eq_zero] at h0
  rw [← tsum_derivMass_mul_visitCount_eq Q hs T, ENNReal.tsum_eq_zero]
  intro τ
  by_cases hτ : G.derivMass Q.rows τ = 0
  · rw [hτ, zero_mul]
  · rw [← Derivation.visitCount_fold_of_notMem Q hT hflat τ hτ, ← derivMass_fold Q hU τ]
    exact h0 (τ.fold U)

open Classical in
/-- The charge of a folded derivation, when only the folded productions carry a charge and that is
the sum of the subtree charges at the nodes of the folded rule, is at most the sum of the subtree
charges at the nodes of all folded rules. -/
theorem Derivation.accumulatedCharge_fold_le (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (τ : G.Derivation R) :
    (τ.fold U).accumulatedCharge (foldedCharge (fun _ _ => 0)
        fun T σ => (Derivation.subtreeCharge γ T σ).toNNReal) ≤
      τ.nodeSum fun T σ => if T ∈ U then σ.accumulatedCharge γ else 0 := by
  induction τ with
  | @node R p ch ih =>
    by_cases hR : R ∈ U
    · rw [Derivation.fold_of_mem hR, Derivation.accumulatedCharge_node, Finset.sum_eq_zero
        fun S hS => absurd rfl (Finsupp.mem_support_iff.1 hS), add_zero]
      refine ENNReal.coe_toNNReal_le_self.trans ?_
      refine Derivation.nodeSum_mono (fun T σ => ?_) _
      by_cases hT : T = R
      · subst hT
        rw [if_pos rfl, if_pos hR]
      · rw [if_neg hT]
        exact zero_le
    · rw [Derivation.fold_node_of_notMem hR, Derivation.accumulatedCharge_node,
        Derivation.nodeSum_node', if_neg hR]
      exact add_le_add le_rfl (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ih S i)

/-- **The average over all visits is at most the solution of the folded derivations**: for
derivations of positive mass, at a folded rule `S` to which no other folded rule leads, the pooled
subtree charge over all visits is at most the solution of the count system of the folded
derivations, where the production of a whole subtree carries the charges at all visits to `S` in
it. -/
theorem pooledCharge_le_countSystemSolution_fold (γ : ∀ R, G.Production R → ℝ≥0) {S : V}
    (hS : S ∈ U) (hflat : ∀ S' ∈ U, S' ≠ S → ∀ σ : G.Derivation S', G.derivMass Q.rows σ ≠ 0 →
      σ.visitCount S = 0) {s : V} (σ : ℕ → G.Derivation s)
    (hσ : ∀ i, G.derivMass Q.rows (σ i) ≠ 0) (n : ℕ) :
    (Corpus.ofSeq σ n).pooledCharge γ S ≤ G.withSubtrees.countSystemSolution
      (foldedCharge (fun _ _ => 0) fun T τ => (Derivation.subtreeCharge γ T τ).toNNReal)
        (Corpus.ofSeq (fun i => (σ i).fold U) n).count S := by
  classical
  have hsol := countSystemSolution_fold_of_mem Q hS hflat
    (r := fun T σ => if T = S then σ.accumulatedCharge γ else 0)
    (fun T hT _ => if_neg hT) (fun _ _ => 0)
    (fun T τ => (Derivation.subtreeCharge γ T τ).toNNReal)
    (fun σ => ENNReal.coe_toNNReal (Derivation.nodeSum_ne_top (fun T σ => by
      split_ifs
      · exact σ.accumulatedCharge_ne_top γ
      · exact ENNReal.zero_ne_top) σ)) σ hσ n
  refine le_of_le_of_eq ?_ hsol.symm
  rw [Corpus.pooledCharge, Corpus.ofSeq_subtreeCharge, Corpus.ofSeq_ruleCount,
    Corpus.ofSeq_ruleCount]
  exact ENNReal.div_le_div_left (Finset.sum_le_sum fun i _ =>
    Derivation.visitCount_fold_le U S (σ i)) _

include hU in
/-- For a law that finishes from a rule `R` and from the folded rules, the expected charge of the
folded derivations from `R` is at most the expected charge below the visits to the folded rules in a
derivation from `R`. -/
theorem expectedCharge_foldedLaw_le (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hR1 : G.extinctionVector Q.rows R = 1) :
    G.withSubtrees.expectedCharge
        (foldedCharge (fun _ _ => 0) fun T σ => (Derivation.subtreeCharge γ T σ).toNNReal)
        (foldedLaw Q U hU).rows R ≤
      ∑' S : U, G.treeLawVisitation Q.rows R S * G.expectedCharge γ Q.rows S := by
  classical
  set γ' : ∀ T, G.withSubtrees.Production T → ℝ≥0 := foldedCharge (fun _ _ => 0)
    fun T σ => (Derivation.subtreeCharge γ T σ).toNNReal with hγ'
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ' _ (extinctionVector_foldedLaw Q hU hR1)]
  have h1 : ∑' d : G.withSubtrees.Derivation R,
      G.withSubtrees.derivMass (foldedLaw Q U hU).rows d * d.accumulatedCharge γ' =
      ∑' τ : G.Derivation R, G.derivMass Q.rows τ * (τ.fold U).accumulatedCharge γ' := by
    rw [← (Derivation.fold_injective U R).tsum_eq fun d hd => ?_]
    · exact tsum_congr fun τ => by rw [derivMass_fold]
    · have h2 : G.withSubtrees.derivPMF (foldedLaw Q U hU).rows
          (extinctionVector_foldedLaw Q hU hR1) d ≠ 0 := left_ne_zero_of_mul hd
      rw [← map_fold_derivPMF Q hU hR1, ← PMF.mem_support_iff, PMF.mem_support_map_iff] at h2
      obtain ⟨τ, -, h3⟩ := h2
      exact ⟨τ, h3⟩
  rw [h1]
  refine (ENNReal.tsum_le_tsum fun τ =>
    mul_le_mul_right (Derivation.accumulatedCharge_fold_le γ τ) _).trans ?_
  rw [tsum_derivMass_mul_nodeSum_eq Q _ hR1, potential_eq_tsum_treeLawVisitation_mul,
    tsum_subtype U fun S => G.treeLawVisitation Q.rows R S * G.expectedCharge γ Q.rows S]
  refine ENNReal.tsum_le_tsum fun T => ?_
  by_cases hT : T ∈ U
  · simp only [if_pos hT, Set.indicator_of_mem hT]
    rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q (hU T hT)]
  · simp only [if_neg hT, mul_zero, tsum_zero]
    exact zero_le

end Folded

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
  {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {R : V}
  (hv : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
include hm hlaw hind hγ hv hfin

/-- **Rules that do not lead to one another**: at a visited rule `R` of finite expected charge the
pooled part through a set `U` of visited rules is strongly consistent when no rule of `U` leads to
another rule of `U` or to `R`, and the expected charge below the visits to `U` in a derivation from
`R` is finite, `Σ_{S ∈ U} Gr_Q(R, S)·Γ̄^γ_Q(S) < ∞`. A rule of `U` may lead back to itself. Here the
charge is positive on every production, and the draws are jointly independent derivations from `s`,
each with the law of `Q`, which finishes from `s`. -/
theorem pooledPartConsistent_of_forall_treeLawVisitation_eq_zero {U : Set V}
    (hvis : ∀ S ∈ U, G.treeLawVisitation Q.rows s S ≠ 0)
    (hflat : ∀ S ∈ U, ∀ T ∈ U, S ≠ T → G.treeLawVisitation Q.rows S T = 0)
    (hUR : ∀ S ∈ U, G.treeLawVisitation Q.rows S R = 0)
    (hsum : ∑' S : U, G.treeLawVisitation Q.rows R S * G.expectedCharge γ Q.rows S ≠ ⊤) :
    PooledPartConsistent γ Q P Y R U := by
  classical
  have hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1 := fun S hS =>
    extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs (hvis S hS)
  have hRU : R ∉ U := fun h => by
    have h1 := hUR R h
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same] at h1
    exact one_ne_zero (add_eq_zero.1 h1).1
  have hflatR : ∀ S ∈ U, ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.visitCount R = 0 :=
    fun S hS => Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q (hU S hS) (hUR S hS)
  set γ' : ∀ T, G.withSubtrees.Production T → ℝ≥0 := foldedCharge (fun _ _ => 0)
    fun T σ => (Derivation.subtreeCharge γ T σ).toNNReal with hγ'
  have hR1 := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv
  have hfin' : G.withSubtrees.expectedCharge γ' (foldedLaw Q U hU).rows R ≠ ⊤ :=
    ne_top_of_le_ne_top hsum (expectedCharge_foldedLaw_le Q hU γ hR1)
  have hv' := treeLawVisitation_foldedLaw_of_notMem Q hU hs hRU hflatR hv
  filter_upwards [ae_forall_derivMass_ne_zero Q hs hlaw,
    ae_tendsto_countSystemSolution_fold Q hs hU hm hlaw hind γ',
    ae_forall_rows_le_liminf_countFreq (foldedLaw Q U hU) (extinctionVector_foldedLaw Q hU hs)
      (fun i => Measurable.of_discrete.comp (hm i)) (fun i => hasLaw_fold Q hs hU (hlaw i))
      (hind.comp (fun _ => Derivation.fold U) fun _ => Measurable.of_discrete),
    ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin] with ω h0 h1 h2 h3
  simp only [Function.comp_apply] at h2
  have hpart := tendsto_tsum_countKernel_mul_countSystemSolution γ' (foldedLaw Q U hU)
    (fun T hT => (h2 T hT).1) hv' hfin' (h1 R hv')
  have hker : ∀ n S, G.withSubtrees.countKernel
      (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count R S =
        G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S := fun n S =>
    countKernel_fold_of_notMem Q hRU hflatR (fun i => Y i ω) h0 n S
  refine ENNReal.tendsto_tsum_of_le_of_tendsto_tsum
    (tsum_meanMatrix_mul_expectedCharge_ne_top (foldedLaw Q U hU) hfin' U) (fun n S => ?_)
    (fun S => ?_) (hpart U) fun S => (h3.2.2 S).1
  · -- the average over all visits is at most the solution, an average over the topmost ones
    rw [hker]
    refine mul_le_mul_right ?_ _
    exact pooledCharge_le_countSystemSolution_fold Q γ S.2 (fun S' hS' hne =>
      Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q (hU S' hS')
        (hflat S' hS' S S.2 hne)) (fun i => Y i ω) h0 n
  · have h4 := hpart {(S : V)}
    rw [tsum_singleton (S : V) fun T => G.withSubtrees.meanMatrix (foldedLaw Q U hU).rows R T *
      G.withSubtrees.expectedCharge γ' (foldedLaw Q U hU).rows T] at h4
    exact h4.congr fun n => tsum_singleton (S : V) fun T => G.withSubtrees.countKernel
      (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count R T * G.withSubtrees.countSystemSolution γ'
        (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count T

/-- Only the rules that `R` references with positive probability matter to the strong consistency of
the pooled part. Here `R` is a visited rule of finite expected charge, the charge is positive on
every production, and the draws are jointly independent derivations from `s`, each with the law of
`Q`, which finishes from `s`. -/
theorem PooledPartConsistent.of_sep {U : Set V}
    (h : PooledPartConsistent γ Q P Y R {S ∈ U | G.meanMatrix Q.rows R S ≠ 0}) :
    PooledPartConsistent γ Q P Y R U := by
  classical
  have hset : ∀ f : V → ℝ≥0∞, (∀ S, G.meanMatrix Q.rows R S = 0 → f S = 0) →
      ∑' S : {S ∈ U | G.meanMatrix Q.rows R S ≠ 0}, f S = ∑' S : U, f S := fun f hf => by
    rw [_root_.tsum_subtype, _root_.tsum_subtype]
    refine tsum_congr fun S => ?_
    by_cases hS : S ∈ U <;> by_cases h0 : G.meanMatrix Q.rows R S = 0 <;>
      simp [hS, h0, hf, Set.indicator]
  filter_upwards [h, ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin] with ω h1 h2
  rw [hset (fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S) fun S hS => by
    rw [hS, zero_mul]] at h1
  exact h1.congr fun n => hset (fun S => G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
    (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S) fun S hS => by
      rw [(h2.2.2 S).2.2 hS n, zero_mul]

/-- **A set of rules that lead neither to one another nor back to themselves**: at a visited rule
`R` of finite expected charge the pooled part through such a set is strongly consistent. Nothing is
asked of the expected visits to its rules, of their expected charges or of the expected charge from
the start. Here the charge is positive on every production, and the draws are jointly independent
derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem pooledPartConsistent_of_treeLawVisitation_self_eq_one {U : Set V}
    (hflat : ∀ S ∈ U, ∀ T ∈ U, S ≠ T → G.treeLawVisitation Q.rows S T = 0)
    (hself : ∀ S ∈ U, G.treeLawVisitation Q.rows S S = 1) :
    PooledPartConsistent γ Q P Y R U := by
  classical
  refine PooledPartConsistent.of_sep Q hs hm hlaw hind hγ hv hfin ?_
  set U' : Set V := {S ∈ U | G.meanMatrix Q.rows R S ≠ 0} with hU'
  have hvis : ∀ S ∈ U', G.treeLawVisitation Q.rows s S ≠ 0 := fun S hS =>
    let ⟨_, hq, hm⟩ := (meanMatrix_ne_zero_iff Q.rows R S).1 hS.2
    treeLawVisitation_ne_zero_of_mem_support hv hq hm
  have hU1 : ∀ S ∈ U', G.extinctionVector Q.rows S = 1 := fun S hS =>
    extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs (hvis S hS)
  have hUR : ∀ S ∈ U', G.treeLawVisitation Q.rows S R = 0 := fun S hS => by
    have h1 := congrFun (treeLawVisitation_eq_single_add Q.rows S) S
    rw [Pi.add_apply, Pi.single_eq_same, hself S hS.1] at h1
    have h2 : ((G.meanMatrix Q.rows).transpose • G.treeLawVisitation Q.rows S) S = 0 :=
      ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (h1.symm.trans (add_zero 1).symm))
    rw [NonnegKernel.smul_apply, ENNReal.tsum_eq_zero] at h2
    exact (mul_eq_zero.1 (h2 R)).resolve_left hS.2
  refine pooledPartConsistent_of_forall_treeLawVisitation_eq_zero Q hs hm hlaw hind hγ hv hfin hvis
    (fun S hS T hT => hflat S hS.1 T hT.1) hUR ?_
  -- the subtrees at the visits to the set are disjoint
  have hR1 := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv
  have hone : ∀ S ∈ U', ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.visitCount S = 1 := by
    intro S hS σ hσ
    have hge : ∀ σ : G.Derivation S, 1 ≤ σ.visitCount S := fun σ => by
      cases σ with
      | node p ch =>
        rw [Derivation.visitCount_eq_nodeSum]
        exact (if_pos rfl : (if S = S then (1 : ℝ≥0∞) else 0) = 1).ge.trans
          (Derivation.le_nodeSum_node (fun T _ => if T = S then 1 else 0) p ch)
    have h1 := tsum_derivMass_mul_visitCount_eq Q (hU1 S hS) S
    rw [hself S hS.1, tsum_congr fun σ => by
      rw [← add_tsub_cancel_of_le (hge σ), mul_add, mul_one], ENNReal.tsum_add, tsum_derivMass,
      hU1 S hS] at h1
    have h2 := ENNReal.tsum_eq_zero.1
      ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (h1.trans (add_zero 1).symm)) σ
    exact le_antisymm (tsub_eq_zero_iff_le.1 ((mul_eq_zero.1 h2).resolve_left hσ)) (hge σ)
  have hzero : ∀ {R : V} (σ : G.Derivation R), (∀ T ∈ U', σ.visitCount T = 0) →
      σ.nodeSum (fun T σ => if T ∈ U' then σ.accumulatedCharge γ else 0) = 0 := by
    intro R σ
    induction σ with
    | @node R p ch ih =>
      intro h
      simp only [Derivation.visitCount_eq_nodeSum] at h ih
      have hRU : R ∉ U' := fun hR => by
        have := h R hR
        rw [Derivation.nodeSum_node', if_pos rfl] at this
        exact one_ne_zero (add_eq_zero.1 this).1
      rw [Derivation.nodeSum_node', if_neg hRU, zero_add]
      refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => ih S i fun T hT => ?_
      have h1 := h T hT
      rw [Derivation.nodeSum_node'] at h1
      exact Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 (add_eq_zero.1 h1).2 S hS) i
        (Finset.mem_univ i)
  have hle : ∀ {R : V} (σ : G.Derivation R), G.derivMass Q.rows σ ≠ 0 →
      σ.nodeSum (fun T σ => if T ∈ U' then σ.accumulatedCharge γ else 0) ≤
        σ.accumulatedCharge γ := by
    intro R σ
    induction σ with
    | @node R p ch ih =>
      intro hσ
      by_cases hR : R ∈ U'
      · rw [Derivation.nodeSum_node', if_pos hR, Finset.sum_eq_zero, add_zero]
        refine fun S hS => Finset.sum_eq_zero fun i _ => hzero _ fun T hT => ?_
        have h1 : (Derivation.node p ch).visitCount T = if R = T then 1 else 0 := by
          split_ifs with h
          · subst h
            exact hone R hR _ hσ
          · exact Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q (hU1 R hR)
              (hflat R hR.1 T hT.1 h) _ hσ
        rw [Derivation.visitCount_eq_nodeSum, Derivation.nodeSum_node'] at h1
        have h2 : ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeSum
            (fun R _ => if R = T then 1 else 0) = 0 :=
          (ENNReal.add_right_inj (by split_ifs <;> simp)).1 (h1.trans (add_zero _).symm)
        rw [Derivation.visitCount_eq_nodeSum]
        exact Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h2 S hS) i (Finset.mem_univ i)
      · rw [Derivation.nodeSum_node', if_neg hR, Derivation.accumulatedCharge_node]
        exact add_le_add zero_le (Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun i _ =>
          ih S i (derivMass_child_ne_zero hσ hS i))
  refine ne_top_of_le_ne_top hfin ?_
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ Q hR1]
  refine le_trans ?_ (ENNReal.tsum_le_tsum (f := fun σ : G.Derivation R => G.derivMass Q.rows σ *
    σ.nodeSum fun T σ => if T ∈ U' then σ.accumulatedCharge γ else 0) fun σ => ?_)
  · rw [tsum_derivMass_mul_nodeSum_eq Q _ hR1, potential_eq_tsum_treeLawVisitation_mul,
      tsum_subtype U' fun S => G.treeLawVisitation Q.rows R S * G.expectedCharge γ Q.rows S]
    refine ENNReal.tsum_le_tsum fun T => ?_
    by_cases hT : T ∈ U'
    · simp only [if_pos hT, Set.indicator_of_mem hT]
      rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q (hU1 T hT)]
    · rw [Set.indicator_of_notMem hT]
      exact zero_le
  · by_cases hσ : G.derivMass Q.rows σ = 0
    · rw [hσ, zero_mul, zero_mul]
    · exact mul_le_mul_right (hle σ hσ) _

end Draws

end CountableSkeleton

end PricedGrammars
