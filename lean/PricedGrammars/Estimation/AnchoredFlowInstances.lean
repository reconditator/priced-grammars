/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Anchored flows: corpora, laws on derivations, sums, and the cut skeleton

Which count vectors conserve flow and are anchored? This module answers for the three sources of
counts the estimation layer reads, on either priced skeleton of a grammar:

* the production counts of every weighted corpus of complete derivations from `s`, with root mass
  the total weight at `s`;
* the expected production counts of every probability law on complete derivations from `s` with
  finite mean size, with root mass `𝟙_s`;
* sums of flow-conserving anchored count vectors.

On the cut skeleton (every reference leaving a rule's component deleted) a count vector is read with
the cut root mass `a(R) + Σ_q N(q)·c_q(R)` over the counted references crossing into `R` from
another component.

## Main results

* `ExpectedCounts.conservesFlow_expCount`, `ExpectedCounts.isAnchored_expCount` — on a
  skeleton, the real expected counts of every `ℝ≥0∞`-weighting of the derivations from `s` with
  finite expected production counts conserve flow with root mass `𝟙_s` times the total weight, and
  are anchored there.
* `Skeleton.Corpus.conservesFlow_count`, `Skeleton.Corpus.isAnchored_count` — the
  corpus counts on a skeleton.
* `Skeleton.conservesFlow_expectedCountsUnder`,
  `Skeleton.isAnchored_expectedCountsUnder` — the expected counts of a probability law with
  finite mean size on a skeleton.
* `Skeleton.conservesFlow_cutIf`, `Skeleton.isAnchored_cutIf` — a
  flow-conserving anchored count vector on `G` stays so on either priced skeleton, read with the
  cut root mass on the cut arm.
* `Skeleton.expectedCountsUnder_pos` — under a law with finite mean size, the expected
  count of a production is positive when some derivation of positive mass applies it.
* `Skeleton.expectedCountsUnder_sum_smul` — the expected counts of a finite mixture of laws
  of finite mean size, with nonnegative weights, are the weighted sum of their expected counts.
* `Skeleton.anchoredFlow_instances` — the four instances together at an admissible grammar;
  the sum instance is `Skeleton.ConservesFlow.add` and `Skeleton.IsAnchored.add`
  (module `CorpusCounts`), which hold on every skeleton.
* `Skeleton.Corpus.isSubcriticalLaw_countFreq` — on a skeleton, the relative
  frequencies `cnt(p)/cnt(R)` of the counts of a corpus are subcritical.

## Modeling decisions

* A law on derivations is a measure on the countable type of complete derivations from `s` with
  its discrete σ-algebra; its expected counts are `expectedCountsUnder`, the real parts of the
  expected production uses, and "finite mean size" is `HasFiniteMeanSize` (finite expected number
  of applying nodes).
* The root mass on either arm is written `cond cut (G.cutRootMass N a) a`: `a` itself on the full
  arm.

## Scope

* The law instance needs a probability measure (the root mass is `𝟙_s`) and finite mean size; no
  statement is made for a law of infinite mean size.
* That the law at a share vector is a probability law of finite mean size is quoted from
  `isProbabilityMeasure_shareLaw` and `lintegral_nodeCount_shareLaw_ne_top`.
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace ExpectedCounts

open PricedGrammars.Skeleton PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A weighting of the derivations from `s` with finite expected production counts has finite total
weight. -/
theorem totalMass_ne_top_of_expCount_ne_top {G : Skeleton V} {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (hfin : ∀ T (q : G.Production T), expCount G ν q ≠ ⊤) :
    totalMass G ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (totalMass_le_expVisits_start G ν)
  rw [← sum_expCount_eq_expVisits G ν]
  exact (ENNReal.sum_lt_top.mpr fun q _ => lt_top_iff_ne_top.mpr (hfin s q)).ne

/-- The rule mass of the real expected counts is the real expected number of visits, for a weighting
of the derivations from `s` with finite expected production counts. -/
theorem ruleMass_toReal_expCount {G : Skeleton V} {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (hfin : ∀ T (q : G.Production T), expCount G ν q ≠ ⊤) (R : V) :
    G.ruleMass (fun _ q => (expCount G ν q).toReal) R = (expVisits G ν R).toReal := by
  rw [ruleMass_apply, ← ENNReal.toReal_sum fun q _ => hfin R q,
    sum_expCount_eq_expVisits G ν]

/-- **Expected counts conserve flow.** On a skeleton, the real expected production counts
of a weighting `ν` of the derivations from `s` with finite expected production counts conserve
flow with root mass the total weight at `s`. -/
theorem conservesFlow_expCount {G : Skeleton V} {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (hfin : ∀ T (q : G.Production T), expCount G ν q ≠ ⊤) :
    G.ConservesFlow (fun _ q => (expCount G ν q).toReal)
      (Pi.single s (totalMass G ν).toReal) := by
  have hmass := totalMass_ne_top_of_expCount_ne_top ν hfin
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, fun R => ?_, fun R => ?_⟩
  · rw [Pi.single_apply]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · have hterm : ∀ (T : V) (q : G.Production T), expCount G ν q * (G.mult T q R : ℝ≥0∞) ≠ ⊤ :=
      fun T q => ENNReal.mul_ne_top (hfin T q) (ENNReal.natCast_ne_top _)
    have hinner : ∀ T : V, (∑ q : G.Production T, expCount G ν q * (G.mult T q R : ℝ≥0∞)) ≠ ⊤ :=
      fun T => (ENNReal.sum_lt_top.mpr fun q _ => lt_top_iff_ne_top.mpr (hterm T q)).ne
    rw [ruleMass_toReal_expCount ν hfin, expVisits_eq_single_add_expCount,
      ENNReal.toReal_add (by split_ifs <;> simp [hmass])
        ((ENNReal.sum_lt_top.mpr fun T _ => lt_top_iff_ne_top.mpr (hinner T)).ne),
      ENNReal.toReal_sum fun T _ => hinner T, Pi.single_apply, countInflow_apply]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [ENNReal.toReal_sum fun q _ => hterm T q]
      exact Finset.sum_congr rfl fun q _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- **Expected counts are anchored.** On a skeleton, the real expected production counts
of a weighting of the derivations from `s` with finite expected production counts are anchored at
their root mass: every rule of positive mass is reached from `s` along productions of positive
expected count. -/
theorem isAnchored_expCount {G : Skeleton V} {s : V}
    (ν : G.Derivation s → ℝ≥0∞) (hfin : ∀ T (q : G.Production T), expCount G ν q ≠ ⊤) :
    G.IsAnchored (fun _ q => (expCount G ν q).toReal)
      (Pi.single s (totalMass G ν).toReal) := by
  intro R hR
  rw [ruleMass_toReal_expCount ν hfin] at hR
  have hvis : expVisits G ν R ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hR
    exact lt_irrefl 0 hR
  have hmass0 : totalMass G ν ≠ 0 := by
    intro h0
    refine hvis ?_
    rw [totalMass, ENNReal.tsum_eq_zero] at h0
    rw [expVisits, ENNReal.tsum_eq_zero]
    intro t
    rw [h0 t, zero_mul]
  refine ⟨s, ?_, (usedReaches_of_expVisits_ne_zero G ν hvis).mono fun T q hq => ?_⟩
  · rw [Pi.single_eq_same]
    exact ENNReal.toReal_pos hmass0 (totalMass_ne_top_of_expCount_ne_top ν hfin)
  · exact ENNReal.toReal_pos hq (hfin T q)

end ExpectedCounts

namespace Skeleton

open PricedGrammars.DerivationLaw PricedGrammars.ExpectedCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Corpora -/

namespace Corpus

variable {G : Skeleton V} {s : V}

open Classical in
/-- The weighting of the derivations from `s` carried by a corpus: each derivation carries the sum
of the provenance weights of its occurrences in the corpus, `0` when it does not occur. -/
noncomputable def derivWeight (c : G.Corpus s) : G.Derivation s → ℝ≥0∞ :=
  fun τ => ∑ i, if c.tree i = τ then ENNReal.ofReal (c.weight i) else 0

/-- The expected counts of the weighting of a corpus are its production counts. -/
theorem expCount_derivWeight (c : G.Corpus s) {T : V} (q : G.Production T) :
    expCount G c.derivWeight q
      = ∑ i, ENNReal.ofReal (c.weight i) * derivProductionCount G q (c.tree i) := by
  classical
  unfold derivWeight
  rw [expCount]
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (c.tree i) fun τ hτ => by rw [if_neg (Ne.symm hτ), zero_mul], if_pos rfl]

/-- The production counts of a corpus are the real expected counts of its weighting. -/
theorem count_eq_toReal_expCount (c : G.Corpus s) :
    c.count = fun _ q => (expCount G c.derivWeight q).toReal := by
  funext T q
  rw [expCount_derivWeight, ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (CountFlow.derivProductionCount_ne_top G q _), count_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (c.weight_pos i).le]

omit [DecidableEq V] in
/-- The total weight of the weighting of a corpus is the total weight of the corpus. -/
theorem toReal_totalMass_derivWeight (c : G.Corpus s) :
    (totalMass G c.derivWeight).toReal = c.totalWeight := by
  classical
  unfold derivWeight
  rw [totalMass, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  rw [Finset.sum_congr rfl fun i _ => tsum_eq_single (c.tree i) fun τ hτ => if_neg (Ne.symm hτ)]
  simp only [if_true]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.ofReal_ne_top, totalWeight]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (c.weight_pos i).le

/-- The root mass of a corpus is its total weight at `s`. -/
theorem rootMass_eq_single (c : G.Corpus s) : c.rootMass = Pi.single s c.totalWeight := by
  funext R
  rw [rootMass_apply, Pi.single_apply]

/-- **Corpus counts conserve flow.** On a skeleton the production counts of every weighted
corpus of complete derivations from `s` conserve flow with root mass the total weight at `s`. -/
theorem conservesFlow_count (c : G.Corpus s) :
    G.ConservesFlow c.count c.rootMass := by
  have hfin : ∀ T (q : G.Production T), expCount G c.derivWeight q ≠ ⊤ := fun T q => by
    rw [expCount_derivWeight]
    exact (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (CountFlow.derivProductionCount_ne_top G q _))).ne
  have h := conservesFlow_expCount c.derivWeight hfin
  rwa [toReal_totalMass_derivWeight, ← rootMass_eq_single, ← count_eq_toReal_expCount] at h

/-- **Corpus counts are anchored.** On a skeleton the production counts of every weighted
corpus of complete derivations from `s` are anchored at the corpus root mass. -/
theorem isAnchored_count (c : G.Corpus s) :
    G.IsAnchored c.count c.rootMass := by
  have hfin : ∀ T (q : G.Production T), expCount G c.derivWeight q ≠ ⊤ := fun T q => by
    rw [expCount_derivWeight]
    exact (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (CountFlow.derivProductionCount_ne_top G q _))).ne
  have h := isAnchored_expCount c.derivWeight hfin
  rwa [toReal_totalMass_derivWeight, ← rootMass_eq_single, ← count_eq_toReal_expCount] at h

end Corpus

/-! ### Laws on derivations -/

/-- The expected production uses under a law are the expected counts of its point masses. -/
theorem lintegral_derivProductionCount_eq_expCount {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s)) {T : V} (p : G.Production T) :
    ∫⁻ τ, derivProductionCount G p τ ∂q = expCount G (fun τ => q {τ}) p := by
  rw [lintegral_countable', expCount]
  exact tsum_congr fun τ => mul_comm _ _

/-- Under a law of finite mean size every expected production use is finite. -/
theorem lintegral_derivProductionCount_ne_top {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s)) (hq : G.HasFiniteMeanSize q) {T : V} (p : G.Production T) :
    ∫⁻ τ, derivProductionCount G p τ ∂q ≠ ⊤ := by
  refine ne_top_of_le_ne_top hq (lintegral_mono fun τ => ?_)
  rw [← VisitationNeumann.useCount_cast]
  have hle : (Derivation.useCount ⟨T, p⟩ τ : ℝ) ≤ (nodeCount τ : ℝ) := by
    rw [← sum_useCount_eq_nodeCount]
    exact Finset.single_le_sum (f := fun b => (Derivation.useCount b τ : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨T, p⟩ : Σ T : V, G.Production T))
  have hle' : Derivation.useCount ⟨T, p⟩ τ ≤ nodeCount τ := by exact_mod_cast hle
  exact Nat.mono_cast hle'

/-- The expected counts of a law are the real expected counts of its point masses. -/
theorem expectedCountsUnder_eq_toReal_expCount {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s)) :
    G.expectedCountsUnder q = fun _ p => (expCount G (fun τ => q {τ}) p).toReal := by
  funext T p
  rw [expectedCountsUnder_apply, lintegral_derivProductionCount_eq_expCount]

omit [DecidableEq V] in
/-- The point masses of a probability law have total weight one. -/
theorem toReal_totalMass_singleton {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] :
    (totalMass G (fun τ => q {τ})).toReal = 1 := by
  have h : ∑' τ, q {τ} = ∫⁻ _, 1 ∂q := by
    rw [lintegral_countable']
    simp
  rw [totalMass, h]
  simp

/-- **Expected counts of a law conserve flow.** On a skeleton, the expected production
counts of every probability law on the derivations from `s` with finite mean size conserve flow
with root mass `𝟙_s`. -/
theorem conservesFlow_expectedCountsUnder {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) :
    G.ConservesFlow (G.expectedCountsUnder q) (Pi.single s 1) := by
  have h := conservesFlow_expCount (fun τ => q {τ}) fun T p => by
    rw [← lintegral_derivProductionCount_eq_expCount]
    exact lintegral_derivProductionCount_ne_top q hq p
  rwa [toReal_totalMass_singleton, ← expectedCountsUnder_eq_toReal_expCount] at h

/-- **Expected counts of a law are anchored.** On a skeleton, the expected production
counts of every probability law on the derivations from `s` with finite mean size are anchored at
`𝟙_s`. -/
theorem isAnchored_expectedCountsUnder {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) :
    G.IsAnchored (G.expectedCountsUnder q) (Pi.single s 1) := by
  have h := isAnchored_expCount (fun τ => q {τ}) fun T p => by
    rw [← lintegral_derivProductionCount_eq_expCount]
    exact lintegral_derivProductionCount_ne_top q hq p
  rwa [toReal_totalMass_singleton, ← expectedCountsUnder_eq_toReal_expCount] at h

/-! ### Sums -/

/-! ### The priced skeleton of either arm -/

/-- The multiplicities of the cut skeleton, as reals. -/
theorem cutIf_true_mult_cast (G : Skeleton V) {T : V} (q : G.Production T) (R : V) :
    ((G.cutIf true).mult T q R : ℝ)
      = if R ∈ Condensation.component G T then (G.mult T q R : ℝ) else 0 := by
  by_cases h : R ∈ Condensation.component G T
  · rw [if_pos h]
    exact congrArg _ (Condensation.cutGraph_mult_of_mem G q h)
  · rw [if_neg h]
    exact (congrArg (fun n : ℕ => (n : ℝ)) (Condensation.cutGraph_mult_of_not_mem G q h)).trans
      Nat.cast_zero

/-- **Flow on either arm.** A count vector conserving flow on `G` with root mass `a` conserves
flow on the priced skeleton of either arm, with root mass `a` on the full arm and the cut root
mass on the cut arm. -/
theorem conservesFlow_cutIf {G : Skeleton V} {N : G.ProdFun} {a : V → ℝ}
    (h : G.ConservesFlow N a) (cut : Bool) :
    (G.cutIf cut).ConservesFlow N (cond cut (G.cutRootMass N a) a) := by
  cases cut
  · exact h
  refine ⟨h.count_nonneg, fun R => ?_, fun R => ?_⟩
  · rw [cond_true, cutRootMass_apply]
    refine add_nonneg (h.root_nonneg R) (Finset.sum_nonneg fun T _ =>
      Finset.sum_nonneg fun q _ => mul_nonneg (h.count_nonneg T q) ?_)
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · have hb := h.balance R
    rw [ruleMass_apply, countInflow_apply] at hb
    change ∑ p : G.Production R, N R p = G.cutRootMass N a R
      + ∑ T, ∑ q : G.Production T, N T q * ((G.cutIf true).mult T q R : ℝ)
    rw [cutRootMass_apply]
    simp_rw [cutIf_true_mult_cast]
    rw [hb, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring

/-- **Anchoring on either arm.** A count vector conserving flow on `G` with root mass `a` and
anchored there is anchored on the priced skeleton of either arm, at `a` on the full arm and at the
cut root mass on the cut arm. -/
theorem isAnchored_cutIf {G : Skeleton V} {N : G.ProdFun} {a : V → ℝ}
    (h : G.ConservesFlow N a) (ha : G.IsAnchored N a) (cut : Bool) :
    (G.cutIf cut).IsAnchored N (cond cut (G.cutRootMass N a) a) := by
  cases cut
  · exact ha
  -- every term of the cut root mass is nonnegative
  have hterm : ∀ (R T : V) (q : G.Production T), 0 ≤ N T q *
      (if R ∈ Condensation.component G T then (0 : ℝ) else (G.mult T q R : ℝ)) := by
    intro R T q
    refine mul_nonneg (h.count_nonneg T q) ?_
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _
  have hroot : ∀ R, a R ≤ G.cutRootMass N a R := fun R => by
    rw [cutRootMass_apply]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun T _ =>
      Finset.sum_nonneg fun q _ => hterm R T q)
  intro R hR
  obtain ⟨T, hT, hreach⟩ := ha R hR
  rw [cond_true]
  clear hR
  induction hreach with
  | refl => exact ⟨T, lt_of_lt_of_le hT (hroot T), .refl⟩
  | @step U S _ q hq hm ih =>
    by_cases hS : S ∈ Condensation.component G U
    · obtain ⟨T', hT', hr⟩ := ih
      refine ⟨T', hT', hr.step q hq ?_⟩
      change ((Condensation.cutGraph G).mult U q S) ≠ 0
      rwa [Condensation.cutGraph_mult_of_mem G q hS]
    · refine ⟨S, ?_, .refl⟩
      have hpos : 0 < N U q * (if S ∈ Condensation.component G U then (0 : ℝ)
          else (G.mult U q S : ℝ)) := by
        rw [if_neg hS]
        exact mul_pos hq (by exact_mod_cast Nat.pos_of_ne_zero hm)
      rw [cutRootMass_apply]
      refine add_pos_of_nonneg_of_pos (h.root_nonneg S) ?_
      refine lt_of_lt_of_le hpos ?_
      refine le_trans ?_ (Finset.single_le_sum (fun T' _ => Finset.sum_nonneg fun q' _ =>
        hterm S T' q') (Finset.mem_univ U))
      exact Finset.single_le_sum (fun q' _ => hterm S U q') (Finset.mem_univ q)

/-! ### The instances at an admissible grammar -/

/-- **Anchored flows at an admissible grammar, on either arm.** At an admissible grammar, on the
priced skeleton of either arm (read with the cut root mass on the cut arm): the counts of every
weighted corpus conserve flow with root mass the total weight at `s` and are anchored; so do the
expected counts of every probability law on the derivations from `s` with finite mean size, with
root mass `𝟙_s`; the law at a share vector is a probability law with finite mean size; and sums of
flow-conserving anchored count vectors on the skeleton are flow-conserving and anchored. -/
theorem anchoredFlow_instances (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ c : G.Corpus s,
      (G.cutIf cut).ConservesFlow c.count
          (cond cut (G.cutRootMass c.count c.rootMass) c.rootMass) ∧
        (G.cutIf cut).IsAnchored c.count
          (cond cut (G.cutRootMass c.count c.rootMass) c.rootMass)) ∧
    (∀ q : Measure (G.Derivation s), IsProbabilityMeasure q → G.HasFiniteMeanSize q →
      (G.cutIf cut).ConservesFlow (G.expectedCountsUnder q)
          (cond cut (G.cutRootMass (G.expectedCountsUnder q) (Pi.single s 1)) (Pi.single s 1)) ∧
        (G.cutIf cut).IsAnchored (G.expectedCountsUnder q)
          (cond cut (G.cutRootMass (G.expectedCountsUnder q) (Pi.single s 1))
            (Pi.single s 1))) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
      IsProbabilityMeasure (G.shareLaw cut γ m s) ∧ G.HasFiniteMeanSize (G.shareLaw cut γ m s)) ∧
    (∀ (N N' : G.ProdFun) (a a' : V → ℝ),
      (G.cutIf cut).ConservesFlow N a → (G.cutIf cut).IsAnchored N a →
      (G.cutIf cut).ConservesFlow N' a' → (G.cutIf cut).IsAnchored N' a' →
      (G.cutIf cut).ConservesFlow (fun R p => N R p + N' R p) (a + a') ∧
        (G.cutIf cut).IsAnchored (fun R p => N R p + N' R p) (a + a')) := by
  refine ⟨fun c => ⟨conservesFlow_cutIf (c.conservesFlow_count) cut,
      isAnchored_cutIf (c.conservesFlow_count) (c.isAnchored_count) cut⟩,
    fun q _ hq => ⟨conservesFlow_cutIf (conservesFlow_expectedCountsUnder q hq) cut,
      isAnchored_cutIf (conservesFlow_expectedCountsUnder q hq)
        (isAnchored_expectedCountsUnder q hq) cut⟩,
    fun m hm => ⟨isProbabilityMeasure_shareLaw hadm cut hm s,
      lintegral_nodeCount_shareLaw_ne_top hadm cut hm⟩,
    fun N N' a a' h1 h2 h3 h4 => ⟨h1.add h3, IsAnchored.add h1 h2 h3 h4⟩⟩

open ProbabilityTheory in
/-- **Expected counts are positive at a production applied by a charged derivation**, for a law
with finite mean size. -/
theorem expectedCountsUnder_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V}
    {q : MeasureTheory.Measure (G.Derivation s)} (hq : G.HasFiniteMeanSize q)
    {τ : G.Derivation s} (hτ : (0 : ENNReal) < (q : Set (G.Derivation s) → ENNReal) {τ}) {T : V}
    {p : G.Production T}
    (hp : (0 : ℕ) < PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ) :
    (0 : ℝ) < G.expectedCountsUnder q T p := by
  rw [expectedCountsUnder_apply]
  refine ENNReal.toReal_pos ?_ (lintegral_derivProductionCount_ne_top q hq p)
  have h1 : DerivationLaw.derivProductionCount G p τ * q {τ} ≤
      ∫⁻ x, DerivationLaw.derivProductionCount G p x ∂q := by
    rw [← lintegral_singleton]; exact setLIntegral_le_lintegral _ _
  refine (lt_of_lt_of_le ?_ h1).ne'
  rw [← VisitationNeumann.useCount_cast]
  exact ENNReal.mul_pos (by exact_mod_cast hp.ne') hτ.ne'

/-- **Expected counts of a finite mixture.** For laws `ν_i` of finite mean size on the derivations
from `s` and nonnegative weights `w_i`, the expected counts of the mixture `Σ_i w_i ν_i` are the
`w`-weighted sum of the expected counts of the `ν_i`. -/
theorem expectedCountsUnder_sum_smul {G : Skeleton V} {s : V} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (ν : ι → Measure (G.Derivation s))
    (hν : ∀ i ∈ S, G.HasFiniteMeanSize (ν i)) (R : V) (p : G.Production R) :
    G.expectedCountsUnder (∑ i ∈ S, ENNReal.ofReal (w i) • ν i) R p =
      ∑ i ∈ S, w i * G.expectedCountsUnder (ν i) R p := by
  rw [expectedCountsUnder_apply, lintegral_finsetSum_measure, ENNReal.toReal_sum fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i hi),
      ← expectedCountsUnder_apply]
  · rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_derivProductionCount_ne_top (ν i) (hν i hi) p)

end Skeleton

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace Corpus

variable {s : V} [DecidableEq V]

/-- **The count frequencies of a corpus are subcritical**: on a finite skeleton, the
relative frequencies `cnt(p)/cnt(R)` of the corpus counts have mean matrix of spectral radius
below one. -/
theorem isSubcriticalLaw_countFreq (c : G.Corpus s) :
    G.IsSubcriticalLaw (CountFlow.countFreq G c.count (G.ruleMass c.count)) := by
  rw [IsSubcriticalLaw, ← countMatrix_eq_meanMatrix_countFreq]
  exact spectralRadius_countMatrix_lt_one_of_anchored G (conservesFlow_count c)
    (isAnchored_count c)

end Corpus

end Skeleton

end PricedGrammars
