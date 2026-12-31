/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import PricedGrammars.Countable.PooledPart
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Classical.MeasureTheory.WeakTypeSeries
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.Probability.ReverseSupermartingaleLimit
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.IndependentDrawsCountSystem
import PricedGrammars.Countable.IndependentDrawsVisitAverages
import PricedGrammars.Countable.PooledChargeMaximal
import PricedGrammars.Countable.PooledConsistency
import PricedGrammars.Countable.PooledPartSeparateRules

/-!
# The pooled estimate through infinitely many rules that lead to one another

Draw finished derivations independently from a law that finishes from the start. The solved charges
fitted from the draws, and with them the pooled part at a rule `R` through rules that lead neither
to one another nor to `R`, obey maximal inequalities: at some number of draws they reach a level `r`
with a probability of at most a constant over `r`. This module proves these inequalities and draws
from them, and from that of the pooled subtree charge at a rule, the strong consistency of the
pooled part through infinitely many rules that may lead to one another, under a summability
condition.

## Main results

* `CountableSkeleton.mul_measure_exists_ge_countSystemSolution_le` — the maximal inequality of the
  solved charges of the draws.
* `CountableSkeleton.mul_measure_exists_ge_pooledPart_le` — the one of the pooled part at `R`
  through visited rules that lead neither to one another nor to `R`.
* `CountableSkeleton.pooledPartConsistent_iUnion` — the union of infinitely many disjoint sets of
  such rules, with bounds `B j` of the expected charge below the visits to the `j`-th set in a
  derivation from `R` and `Σ_j B j·(1 + log⁺(1/B j)) < ∞`.
* `CountableSkeleton.pooledPartConsistent_of_tsum_sqrt_ne_top` — any rules `S`, also ones that lead
  to `R`, with `Σ_S √(M_Q(R, S)·Γ̄^γ_Q(S)) < ∞`.

## Modeling decisions

* "`S` leads to another rule `T`" is `Gr_Q(S, T) ≠ 0`.
* **Notation**: `Gr_Q(S, T)` is the expected number of visits to `T` in a derivation from `S`
  (`CountableSkeleton.treeLawVisitation`), `M_Q(R, S)` the expected number of references from `R` to
  `S` (`CountableSkeleton.meanMatrix`), `Γ̄^γ_Q(S)` the expected charge
  (`CountableSkeleton.expectedCharge`). A rule `R` is visited when `Gr_Q(s, R) ≠ 0`.
* The draws are jointly independent, each with the law `CountableSkeleton.derivPMF` of `Q`.
* The maximal inequalities hold at any charge and in `[0, ∞]`; the consistency statements take a
  positive charge.

## Scope

* The summability conditions are sufficient; that they are needed is not claimed.
* The rule `R` is visited from the start; in the consistency statements it has finite expected
  charge.

## Tags

maximal inequality, weak type, pooled estimate, strong consistency, Borel–Cantelli
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology Real

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hm hlaw hind

/-- **The maximal inequality of the solved charges**: at a visited rule the level `r` times the
probability that the least solution of the count system of the first `n` draws reaches it at some
`n` is at most the expected charge. Here the draws are jointly independent derivations from `s`,
each with the law of `Q`, which finishes from `s`. -/
theorem mul_measure_exists_ge_countSystemSolution_le (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hv : G.treeLawVisitation Q.rows s R ≠ 0) (r : ℝ≥0∞) :
    r * P {ω | ∃ n, r ≤ G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R} ≤
      G.expectedCharge γ Q.rows R := by
  simp_rw [← toCounts_drawCounts]
  exact mul_measure_exists_ge_le_of_sum_statistic Derivation.useVector
    (fun N : G.IntegerCounts => G.countSystemSolution γ N.toCounts R) hm hind
    (fun n N => setLIntegral_countSystemSolution_drawCounts_le Q hs hm hlaw hind γ R n N)
    (fun n => lintegral_countSystemSolution_drawCounts_le Q hs hm hlaw hind γ hv n) r

variable {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {R : V}
  (hv : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)

/-- **The maximal inequality of the pooled part through rules that do not lead to one another**: let
`U` be a set of visited rules, none of which leads to another rule of `U` or to the visited rule
`R`. The level `r` times the probability that the pooled part at `R` through `U` in the first `n`
draws reaches it at some `n` is at most the expected charge below the visits to `U` in a derivation
from `R`. Here the draws are jointly independent derivations from `s`, each with the law of `Q`,
which finishes from `s`. -/
theorem mul_measure_exists_ge_pooledPart_le (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hv : G.treeLawVisitation Q.rows s R ≠ 0) {U : Set V}
    (hvis : ∀ S ∈ U, G.treeLawVisitation Q.rows s S ≠ 0)
    (hflat : ∀ S ∈ U, ∀ T ∈ U, S ≠ T → G.treeLawVisitation Q.rows S T = 0)
    (hUR : ∀ S ∈ U, G.treeLawVisitation Q.rows S R = 0) (r : ℝ≥0∞) :
    r * P {ω | ∃ n, r ≤ (Corpus.ofSeq (fun i => Y i ω) n).pooledPart γ R U} ≤
      ∑' S : U, G.treeLawVisitation Q.rows R S * G.expectedCharge γ Q.rows S := by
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
  have hmax := mul_measure_exists_ge_countSystemSolution_le (foldedLaw Q U hU)
    (extinctionVector_foldedLaw Q hU hs) (fun i => Measurable.of_discrete.comp (hm i))
    (fun i => hasLaw_fold Q hs hU (hlaw i))
    (hind.comp (fun _ => Derivation.fold U) fun _ => Measurable.of_discrete) γ'
    (treeLawVisitation_foldedLaw_of_notMem Q hU hs hRU hflatR hv) r
  refine (mul_le_mul_right (measure_mono_ae ?_) r).trans (hmax.trans
    (expectedCharge_foldedLaw_le Q hU γ
      (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv)))
  filter_upwards [ae_forall_derivMass_ne_zero Q hs hlaw] with ω h0 ⟨n, hn⟩
  refine ⟨n, hn.trans ?_⟩
  have h1 : G.withSubtrees.countSystemSolution γ'
      (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count R =
      G.withSubtrees.chargePerNode γ' (G.withSubtrees.countFreq
        (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count) R +
      ∑' S, G.withSubtrees.countKernel (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count R S *
        G.withSubtrees.countSystemSolution γ' (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count S :=
    congrFun (expectedCharge_eq γ' _) R
  refine le_trans ?_ (h1.symm ▸ le_add_self)
  refine (ENNReal.tsum_le_tsum fun S : U => ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective
    Subtype.val_injective fun S => G.withSubtrees.countKernel
      (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count R S * G.withSubtrees.countSystemSolution γ'
        (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count S)
  refine mul_le_mul (countKernel_fold_of_notMem Q hRU hflatR (fun i => Y i ω) h0 n S).ge
    (pooledCharge_le_countSystemSolution_fold Q γ S.2 (fun S' hS' hne =>
      Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q (hU S' hS')
        (hflat S' hS' S S.2 hne)) (fun i => Y i ω) h0 n) zero_le zero_le

include hγ hv hfin

/-- **Infinitely many sets of rules, each without rules that lead to one another**: at a visited
rule `R` of finite expected charge, let `U j` be disjoint sets of visited rules, none of which leads
to `R` nor to another rule of the same set, and `B j` finite bounds of the expected charge below the
visits to `U j` in a derivation from `R`, `Σ_{S ∈ U j} Gr_Q(R, S)·Γ̄^γ_Q(S) ≤ B j`. If
`Σ_j B j·(1 + log⁺(1/B j)) < ∞`, the pooled part at `R` through their union is strongly consistent.
Rules of different sets may lead to one another. Here the charge is positive on every production,
and the draws are jointly independent derivations from `s`, each with the law of `Q`, which finishes
from `s`. -/
theorem pooledPartConsistent_iUnion {U : ℕ → Set V} (hdisj : Pairwise (Function.onFun Disjoint U))
    (hvis : ∀ j, ∀ S ∈ U j, G.treeLawVisitation Q.rows s S ≠ 0)
    (hflat : ∀ j, ∀ S ∈ U j, ∀ T ∈ U j, S ≠ T → G.treeLawVisitation Q.rows S T = 0)
    (hUR : ∀ j, ∀ S ∈ U j, G.treeLawVisitation Q.rows S R = 0) {B : ℕ → ℝ≥0}
    (hB : ∀ j, ∑' S : U j, G.treeLawVisitation Q.rows R S * G.expectedCharge γ Q.rows S ≤ B j)
    (hsum : Summable fun j => (B j : ℝ) * (1 + Real.posLog (B j : ℝ)⁻¹)) :
    PooledPartConsistent γ Q P Y R (⋃ j, U j) := by
  have hsplit : ∀ f : V → ℝ≥0∞, ∑' S : (⋃ j, U j : Set V), f S = ∑' j, ∑' S : U j, f S :=
    fun f => by
    rw [← (Set.unionEqSigmaOfDisjoint hdisj).symm.tsum_eq, ENNReal.tsum_sigma']
    rfl
  have hcons : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => Y i ω) n).pooledPart γ R (U j)) atTop
      (𝓝 (∑' S : U j, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S)) :=
    ae_all_iff.2 fun j => pooledPartConsistent_of_forall_treeLawVisitation_eq_zero Q hs hm hlaw hind
      hγ hv hfin (hvis j) (hflat j) (hUR j) (ne_top_of_le_ne_top ENNReal.coe_ne_top (hB j))
  have hsup := ENNReal.ae_tsum_ne_top_of_weak (P := P)
    (f := fun j ω => ⨆ n, (Corpus.ofSeq (fun i => Y i ω) n).pooledPart γ R (U j))
    (fun j => Measurable.iSup fun n => measurable_ofSeq hm n fun c => c.pooledPart γ R (U j))
    (B := B) (fun j r => (mul_le_mul_right (measure_mono fun ω (hω : r < ⨆ n, _) => by
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 hω
      exact ⟨n, hn.le⟩) r).trans ((mul_measure_exists_ge_pooledPart_le Q hs hm hlaw hind γ hv
        (hvis j) (hflat j) (hUR j) r).trans (hB j))) hsum
  filter_upwards [hcons, hsup] with ω h1 h2
  rw [hsplit fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S]
  refine (ENNReal.tendsto_tsum_of_le_of_tendsto_tsum h2 (fun n j => le_iSup (fun n =>
    (Corpus.ofSeq (fun i => Y i ω) n).pooledPart γ R (U j)) n) (fun j => tendsto_const_nhds)
    tendsto_const_nhds h1).congr fun n => ?_
  exact (hsplit fun S => G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
    (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S).symm

/-- **Referenced rules with summable square roots**: at a visited rule `R` of finite expected charge
the pooled part through a set `U` of rules is strongly consistent when
`Σ_{S ∈ U} √(M_Q(R, S)·Γ̄^γ_Q(S)) < ∞`. The rules may lead to one another and to `R`. Here the
charge is positive on every production, and the draws are jointly independent derivations from `s`,
each with the law of `Q`, which finishes from `s`. -/
theorem pooledPartConsistent_of_tsum_sqrt_ne_top {U : Set V}
    (hU : ∑' S : U, (G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S) ^ (1 / 2 : ℝ) ≠ ⊤) :
    PooledPartConsistent γ Q P Y R U := by
  classical
  refine PooledPartConsistent.of_sep Q hs hm hlaw hind hγ hv hfin ?_
  set U' : Set V := {S ∈ U | G.meanMatrix Q.rows R S ≠ 0} with hU'
  have hvt := treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hfin
  have hvis : ∀ S ∈ U', G.treeLawVisitation Q.rows s S ≠ 0 := fun S hS =>
    let ⟨_, hq, hm⟩ := (meanMatrix_ne_zero_iff Q.rows R S).1 hS.2
    treeLawVisitation_ne_zero_of_mem_support hv hq hm
  have hSfin : ∀ S ∈ U', G.expectedCharge γ Q.rows S ≠ ⊤ := fun S hS =>
    expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hfin
      ((NonnegKernel.green_apply_ne_zero_iff _ _ _).2 (Relation.ReflTransGen.single hS.2))
  set c : V → ℝ≥0∞ := G.expectedCharge γ Q.rows with hc
  have hc0 : ∀ S, c S ≠ 0 := fun S => (expectedCharge_pos hγ Q S).ne'
  have hεt : ∀ S, G.meanMatrix Q.rows R S ≠ ⊤ := fun S => by
    intro h
    refine ENNReal.ne_top_of_tsum_ne_top
      (tsum_meanMatrix_mul_expectedCharge_ne_top Q hfin {S}) ⟨S, rfl⟩ ?_
    change G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S = ⊤
    rw [h, ENNReal.top_mul (expectedCharge_pos hγ Q S).ne']
  -- the level at which the average charge at `S` is cut
  set a : V → ℝ≥0∞ := fun S => G.meanMatrix Q.rows R S ^ (1 / 2 : ℝ) with ha
  set b : V → ℝ≥0∞ := fun S => c S ^ (1 / 2 : ℝ) with hb
  have hsq : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have ha0 : ∀ S ∈ U', a S ≠ 0 := fun S hS h => hS.2 (by
    rw [← hsq (G.meanMatrix Q.rows R S)]; exact mul_eq_zero_of_left h _)
  have hat : ∀ S, a S ≠ ⊤ := fun S => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hεt S)
  have hb0 : ∀ S, b S ≠ 0 := fun S h => hc0 S (by rw [← hsq (c S)]; exact mul_eq_zero_of_left h _)
  have hbt : ∀ S ∈ U', b S ≠ ⊤ := fun S hS =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hSfin S hS)
  set β : V → ℝ≥0∞ := fun S => b S / a S with hβ
  have hβt : ∀ S ∈ U', β S ≠ ⊤ := fun S hS => ENNReal.div_ne_top (hbt S hS) (ha0 S hS)
  have hβ0 : ∀ S, β S ≠ 0 := fun S => ENNReal.div_ne_zero.2 ⟨hb0 S, hat S⟩
  have hεβ : ∀ S ∈ U', G.meanMatrix Q.rows R S * β S = a S * b S := fun S hS => by
    conv_lhs => rw [← hsq (G.meanMatrix Q.rows R S)]
    change a S * a S * (b S / a S) = _
    rw [mul_assoc, ENNReal.mul_div_cancel (ha0 S hS) (hat S)]
  have hab : ∑' S : U', a S * b S ≠ ⊤ := by
    refine ne_top_of_le_ne_top hU ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact ENNReal.tsum_mono_subtype (fun S => a S * b S) fun S hS => hS.1
  -- all but finitely many averages stay below their level
  have : Countable U' := ((countable_treeLawVisitation_ne_zero Q hs).mono hvis).to_subtype
  have hBC : ∀ᵐ ω ∂P, {S : U' | ω ∈ {ω | ∃ n, β S ≤
      (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S}}.Finite := by
    refine ae_finite_setOfPred_mem (ne_top_of_le_ne_top hab (ENNReal.tsum_le_tsum fun S => ?_))
    have h1 := mul_measure_exists_ge_pooledCharge_le Q hs hm hlaw hind γ (hvis S S.2) (β S)
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (hβ0 S)) (Or.inl (hβt S S.2))] at h1
    refine h1.trans (le_of_eq ?_)
    change c S / (b S / a S) = _
    conv_lhs => rw [← hsq (c S)]
    change b S * b S / (b S / a S) = _
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_div (Or.inl (hat S)) (Or.inl (ha0 S S.2)),
      div_eq_mul_inv, mul_assoc, mul_comm (b S : ℝ≥0∞)⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel (hb0 S) (hbt S S.2), mul_one]
  -- the averages over the row of the levels converge
  have hrow := ae_tendsto_tsum_countFreq_mul Q hs hm hlaw hind hv (hvt R)
    (fun q => ∑' S : U', (G.mult R q S : ℝ≥0∞) * β S) fun q => by
      have hle : ∑' S : U', (G.mult R q S : ℝ≥0∞) * β S ≤
          ∑' S : V, U'.indicator (fun S => (G.mult R q S : ℝ≥0∞) * β S) S :=
        (_root_.tsum_subtype U' fun S => (G.mult R q S : ℝ≥0∞) * β S).le
      refine ne_top_of_le_ne_top ?_ hle
      rw [tsum_eq_sum (s := (G.mult R q).support) fun S hS => by
        rw [Set.indicator_apply, Finsupp.notMem_support_iff.1 hS, Nat.cast_zero, zero_mul,
            ite_self]]
      refine ENNReal.sum_ne_top.2 fun S _ => ?_
      rw [Set.indicator_apply]
      split_ifs with hS
      · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hβt S hS)
      · exact ENNReal.zero_ne_top
  have hswap : ∀ N : ∀ R, G.Production R → ℝ≥0∞, ∑' q, N R q * ∑' S : U',
      (G.mult R q S : ℝ≥0∞) * β S = ∑' S : U', G.meanMatrix N R S * β S := fun N => by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun S => ?_
    rw [meanMatrix_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun q => (mul_assoc _ _ _).symm
  have hker : ∀ᵐ ω ∂P, ∀ S : U', Tendsto (fun n : ℕ =>
      G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S) atTop
      (𝓝 (G.meanMatrix Q.rows R S)) := ae_all_iff.2 fun S =>
    ae_tendsto_tsum_countFreq_mul Q hs hm hlaw hind hv (hvt R) (fun q => (G.mult R q S : ℝ≥0∞))
      fun q => ENNReal.natCast_ne_top _
  filter_upwards [hBC, hrow, hker, ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin]
    with ω h1 h2 h3 h4
  set F : Set U' := {S : U' | ω ∈ {ω | ∃ n, β S ≤
      (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S}} with hF
  have hfinite : ∀ f : U' → ℝ≥0∞, ∑' S : U', (if S ∈ F then f S else 0) =
      ∑ S ∈ h1.toFinset, f S := fun f => by
    refine (tsum_eq_sum (s := h1.toFinset) fun S hS =>
      if_neg fun h => hS (h1.mem_toFinset.2 h)).trans ?_
    exact Finset.sum_congr rfl fun S hS => if_pos (h1.mem_toFinset.1 hS)
  rw [hswap Q.rows] at h2
  have hsumβ : ∑' S : U', G.meanMatrix Q.rows R S * β S ≠ ⊤ := by
    rwa [tsum_congr fun S : U' => hεβ S S.2]
  refine ENNReal.tendsto_tsum_of_le_of_tendsto_tsum
    (g := fun n (S : U') => G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S * β S +
      if S ∈ F then G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S else 0)
    (g' := fun S : U' => G.meanMatrix Q.rows R S * β S +
      if S ∈ F then G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S else 0)
    ?_ (fun n S => ?_) (fun S => ?_) ?_ fun S => (h4.2.2 S).1
  · rw [ENNReal.tsum_add, hfinite]
    exact ENNReal.add_ne_top.2 ⟨hsumβ, ENNReal.sum_ne_top.2 fun S _ =>
      ENNReal.mul_ne_top (hεt S) (hSfin S S.2)⟩
  · by_cases hS : S ∈ F
    · rw [if_pos hS]
      exact le_add_self
    · rw [if_neg hS, add_zero]
      exact mul_le_mul_right (not_le.1 fun h => hS ⟨n, h⟩).le _
  · refine (ENNReal.Tendsto.mul (h3 S) (Or.inr (hβt S S.2)) tendsto_const_nhds
      (Or.inr (hεt S))).add ?_
    split_ifs
    · exact (h4.2.2 S).1
    · exact tendsto_const_nhds
  · simp_rw [ENNReal.tsum_add, hfinite]
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun S _ => (h4.2.2 S).1)
    exact h2.congr fun n => hswap _

end Draws

end CountableSkeleton

end PricedGrammars
