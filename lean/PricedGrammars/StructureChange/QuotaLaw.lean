/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.StructureChange.DrawLawInstances
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ImageLaw
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.TreeAutomatonEvaluation
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# The quota law is the law of a size-class factor

Let `G` be admissible with start `s`, `P = G.chart γ m` its pricing output at a share vector `m`,
`J ≥ 1` a frontier and `q` quotas on the size classes `1, …, J` (nonnegative, summing to one, and
positive only on classes `k + 1` whose base mass `P_𝒜(s, k)` under `P` is positive). The quota law
(`LabeledCopy.quotaLaw`) is the draw law of the node counter's conditional table at `P`, completed
at the root by the start law `q`. This module identifies it with the law of the size-class factor
`LabeledCopy.quotaFactor`, `q_k / P_𝒜(s, k)`, computes its class masses (exactly `q`), shows that it
keeps `P`'s odds within each class, and evaluates its divergence from `P`.

## Main results

* `LabeledCopy.quota_drawLaw_theory` — in the setting above: the quota law exists and is a
  probability law; it equals `ClassInvariantLaw.factorLaw` of `P` at the truncated size with the
  factor `quotaFactor`; it gives the class `i + 1` the mass `q_i`; any two derivations of one class
  have cross-multiplied equal masses under the quota law and `P`; and its divergence from `P` is
  `Σ_i q_i·log(q_i / P_𝒜(s, i))`.
* `LabeledCopy.exists_quotaLaw_eq_factorLaw` — at a proper subcritical law and
  quotas as above, the quota law exists, is a probability law and is the law of the class factor.
* `LabeledCopy.sum_evalProb_mul_quotaFactor` — for any law `P`, nonnegative quotas vanishing off
  the classes of positive base mass satisfy `Σ_k P_𝒜(s, k)·quotaFactor(k + 1) = Σ_k q_k`.
* `LabeledCopy.startLaw_nodeCounter_quotaFactor` — for any law `P` and quotas `q ≥ 0` summing to
  one and positive only on classes of positive base mass, the node counter's start law at the
  weights `k ↦ quotaFactor(k + 1)` is `q` itself.

## Modeling decisions

* The classes are the states `Fin J` of `Skeleton.nodeCounter` (index `i` the class
  `i + 1`, the last class collecting every size from `J` on), read on derivations through
  `ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J`; `P_𝒜` is the counter's `evalProb`.
* The factor is read in `ℝ≥0` through `Real.toNNReal` at the class number `ENat.toNat`, as the law
  of a size-class factor takes it; `quotaFactor` is `0` off the classes and on classes of zero base
  mass, where the quotas vanish.
* The divergence is `InformationTheory.discreteRelEntropy` in `[0, ∞]`, equal to `ENNReal.ofReal`
  of the real sum; a term with `q_i = 0` is `0`.

## Scope

The class masses, the odds and the divergence are at the pricing output of an admissible grammar;
the identification with the class factor is at any proper subcritical law; all are under the three
quota hypotheses (nonnegative, summing to one, zero on classes of zero base mass); the last is
used for the class masses and the divergence and is not dropped here. The door share vector of the
live part is not computed here.

## Tags

draw law, quota, size class, class factor, relative entropy
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- The class factor of quotas at the class `k + 1` is `q_k / P_𝒜(s, k)`, with `P_𝒜(s, k)` the base
mass of that class. -/
theorem quotaFactor_succ (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J] (q : Fin J → ℝ)
    (k : Fin J) :
    quotaFactor G P s J q ((k : ℕ) + 1) = q k / (G.nodeCounter J).evalProb P s k := by
  rw [quotaFactor, dif_pos ⟨by omega, k.2⟩]
  simp

/-- The class factor of nonnegative quotas is nonnegative. -/
theorem quotaFactor_nonneg (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J] {q : Fin J → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) : 0 ≤ quotaFactor G P s J q n := by
  simp only [quotaFactor]
  split_ifs
  · exact div_nonneg (hq0 _) ((G.nodeCounter J).zero_le_evalProb _ s _)
  · exact le_rfl

/-- With nonnegative quotas `q` vanishing off the classes of positive base mass, the class factor
weighted by the base class masses `P_𝒜(s, k)` sums to the total quota,
`Σ_k P_𝒜(s, k)·(q_k / P_𝒜(s, k)) = Σ_k q_k`. -/
theorem sum_evalProb_mul_quotaFactor (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J] (q : Fin J → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb P s i) :
    ∑ k : Fin J, (G.nodeCounter J).evalProb P s k * quotaFactor G P s J q ((k : ℕ) + 1) =
      ∑ k, q k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [quotaFactor_succ]
  rcases (hq0 k).lt_or_eq with h | h
  · field_simp [(hqpos k h).ne']
  · rw [← h, zero_div, mul_zero]

/-- At a proper subcritical law `P` and quotas `q ≥ 0` summing to one and positive only on classes
of positive base mass, the class normaliser of the factor `quotaFactor` on the truncated sizes is
one. -/
theorem classNormalizer_truncatedSize_quotaFactor {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) (J : ℕ) [NeZero J] {q : Fin J → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb P s i) :
    ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s)
      (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
      (fun c => (quotaFactor G P s J q c.toNat).toNNReal) = 1 := by
  rw [classNormalizer_truncatedSize_eq hP hsub s J (quotaFactor_nonneg G P s J hq0),
    (sum_evalProb_mul_quotaFactor G P s J q hq0 hqpos).trans hq1, ENNReal.ofReal_one]

/-- **The quota law is the law of the class factor on the truncated sizes.** At a proper
subcritical law `P` and quotas `q ≥ 0` summing to one and positive only on classes of positive
base mass, the quota law exists, is a probability law and is the law of the class factor
`quotaFactor` on the truncated sizes. -/
theorem exists_quotaLaw_eq_factorLaw {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) (J : ℕ) [NeZero J]
    {q : Fin J → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb P s i) :
    ∃ (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask (quotaRootTable G P s J q)) none)
      (hQ : (livePart G (fun _ => Fin J) s (quotaRootTable G P s J q) hr).IsProperLaw
        (liveRows G (fun _ => Fin J) s (quotaRootTable G P s J q) hr)),
      IsProbabilityMeasure (quotaLaw G P s J q hr hQ) ∧
      quotaLaw G P s J q hr hQ =
        ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s)
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (quotaFactor G P s J q c.toNat).toNNReal) := by
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  set 𝒜 := G.nodeCounter J with h𝒜
  set f : ℕ → ℝ := quotaFactor G P s J q with hfdef
  have hf0 : ∀ n, 0 ≤ f n := quotaFactor_nonneg G P s J hq0
  set cls := ClassInvariantLaw.truncatedSize (T := G.Derivation s) DerivationLaw.nodeCount J
    with hcls
  set F : ℕ∞ → NNReal := fun c => (f c.toNat).toNNReal with hF
  have hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s) cls F = 1 :=
    classNormalizer_truncatedSize_quotaFactor G hP hsub s J hq0 hq1 hqpos
  obtain ⟨hr, hQ, hprob, hmass⟩ := drawLaw_rootTable G (fun _ => Fin J) s q hq0 hq1
    (𝒜.conditionalTable_nonneg hP)
    (fun a ha => 𝒜.treeTotal_conditionalTable hP hsub (hqpos a ha))
    (fun a ha => 𝒜.sizeTotal_conditionalTable_ne_top hP hsub (hqpos a ha))
  have heq : quotaLaw G P s J q hr hQ =
      ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s) cls F := by
    refine Measure.ext_of_singleton fun τ => ?_
    refine (hmass τ).trans ?_
    have hfac : ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s) cls F {τ} =
        ENNReal.ofReal (f (min (DerivationLaw.nodeCount τ) J) * τ.prob P) := by
      rw [ClassInvariantLaw.factorLaw_singleton, hZ, inv_one, one_mul,
        RootConditioning.derivationMeasure_singleton G hP hsub, ENNReal.ofReal_mul (hf0 _)]
      rfl
    rw [hfac]
    obtain ⟨k, -, hτ⟩ := nodeCounter_isAcceptedBy J τ
    have hmin := (nodeCounter_evalState_eq_some_iff J τ k).1 hτ
    rw [hmin, Finset.sum_eq_single k]
    · rcases (hq0 k).lt_or_eq with h | h
      · rw [𝒜.tsum_fiber_conditionalTable hP hsub (hqpos k h) τ, if_pos hτ,
          ← ENNReal.ofReal_mul (hq0 k), hfdef, quotaFactor_succ]
        congr 1
        ring
      · rw [← h, ENNReal.ofReal_zero, zero_mul, hfdef, quotaFactor_succ, ← h, zero_div, zero_mul,
          ENNReal.ofReal_zero]
    · intro i _ hi
      rcases (hq0 i).lt_or_eq with h | h
      · rw [𝒜.tsum_fiber_conditionalTable hP hsub (hqpos i h) τ, if_neg, mul_zero]
        intro hτ'
        exact hi (Option.some_injective _ (hτ'.symm.trans hτ))
      · rw [← h, ENNReal.ofReal_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact ⟨hr, hQ, hprob, heq⟩

/-- **The quota law is the law of a size-class factor.** Let `G` be admissible with start `s`,
`P = G.chart γ m` its pricing output at a share vector `m`, `J ≥ 1` a frontier and `q` quotas on the
size classes, nonnegative, summing to one and positive only on classes of positive base mass. The
quota law exists and is a probability law; it is the law of the class factor `quotaFactor` on the
truncated sizes; its mass on the class `i + 1` is `q_i`; it keeps `P`'s odds within each class; and
its divergence from `P` is `Σ_i q_i·log(q_i / P_𝒜(s, i))`, with `P_𝒜(s, i)` the base mass of the
class `i + 1`. -/
theorem quota_drawLaw_theory (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (J : ℕ) [NeZero J] (q : Fin J → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb (G.chart γ m) s i) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask (quotaRootTable G (G.chart γ m) s J q))
          none)
      (hQ : (livePart G (fun _ => Fin J) s (quotaRootTable G (G.chart γ m) s J q) hr).IsProperLaw
        (liveRows G (fun _ => Fin J) s (quotaRootTable G (G.chart γ m) s J q) hr)),
      IsProbabilityMeasure (quotaLaw G (G.chart γ m) s J q hr hQ) ∧
      quotaLaw G (G.chart γ m) s J q hr hQ =
        ClassInvariantLaw.factorLaw (G.derivationMeasure (G.chart γ m) hP s)
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (quotaFactor G (G.chart γ m) s J q c.toNat).toNNReal) ∧
      (∀ i : Fin J,
        quotaLaw G (G.chart γ m) s J q hr hQ
            {τ | ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J τ =
              (((i : ℕ) + 1 : ℕ) : ℕ∞)} =
          ENNReal.ofReal (q i)) ∧
      (∀ τ τ' : G.Derivation s,
        ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J τ =
            ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J τ' →
          quotaLaw G (G.chart γ m) s J q hr hQ {τ} *
              G.derivationMeasure (G.chart γ m) hP s {τ'} =
            quotaLaw G (G.chart γ m) s J q hr hQ {τ'} *
              G.derivationMeasure (G.chart γ m) hP s {τ}) ∧
      InformationTheory.discreteRelEntropy (quotaLaw G (G.chart γ m) s J q hr hQ)
          (G.derivationMeasure (G.chart γ m) hP s) =
        ENNReal.ofReal
          (∑ i, q i * Real.log (q i / (G.nodeCounter J).evalProb (G.chart γ m) s i)) := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  set P := G.chart γ m with hPdef
  set 𝒜 := G.nodeCounter J with h𝒜
  set β : Fin J → ℝ := fun k => 𝒜.evalProb P s k with hβ
  have hβ0 : ∀ k, 0 ≤ β k := fun k => 𝒜.zero_le_evalProb _ s k
  set f : ℕ → ℝ := quotaFactor G P s J q with hfdef
  obtain ⟨hr, hQ, hprob, heq⟩ := exists_quotaLaw_eq_factorLaw G hP hsub s J hq0 hq1 hqpos
  set cls := ClassInvariantLaw.truncatedSize (T := G.Derivation s) DerivationLaw.nodeCount J
    with hcls
  set F : ℕ∞ → NNReal := fun c => (f c.toNat).toNNReal with hF
  have hZ : ClassInvariantLaw.classNormalizer (G.derivationMeasure P hP s) cls F = 1 :=
    classNormalizer_truncatedSize_quotaFactor G hP hsub s J hq0 hq1 hqpos
  set g : Fin J → ℕ∞ := fun i => (((i : ℕ) + 1 : ℕ) : ℕ∞) with hg
  have hgi : Function.Injective g := fun a b h => by
    simp only [hg, Nat.cast_inj, Nat.add_right_cancel_iff] at h
    exact Fin.ext h
  have hclsτ : ∀ τ, ∃ k, cls τ = g k := fun τ => by
    obtain ⟨k, -, hτ⟩ := nodeCounter_isAcceptedBy J τ
    have hmin := (nodeCounter_evalState_eq_some_iff J τ k).1 hτ
    refine ⟨k, ?_⟩
    simp only [hcls, hg, ClassInvariantLaw.truncatedSize, ← hmin]
    norm_cast
  have hPc : ∀ i : Fin J, G.derivationMeasure P hP s (cls ⁻¹' {g i}) = ENNReal.ofReal (β i) :=
    fun i => by
      have hset : cls ⁻¹' {g i} = {τ | min (DerivationLaw.nodeCount τ) J = i + 1} := by
        ext τ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hcls, hg,
          ClassInvariantLaw.truncatedSize]
        rw [show (min (DerivationLaw.nodeCount τ : ℕ∞) (J : ℕ∞)) =
          ((min (DerivationLaw.nodeCount τ) J : ℕ) : ℕ∞) by norm_cast]
        exact Nat.cast_inj
      change _ = ENNReal.ofReal ((G.nodeCounter J).evalProb P s i)
      rw [hset, nodeCounter_evalProb_eq J hP hsub s i,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hQc : ∀ i : Fin J, ClassInvariantLaw.factorLaw (G.derivationMeasure P hP s) cls F
      (cls ⁻¹' {g i}) = ENNReal.ofReal (q i) := fun i => by
    rw [ClassInvariantLaw.factorLaw_preimage_singleton, hZ, inv_one, one_mul, hPc]
    have hFi : (F (g i) : ℝ≥0∞) = ENNReal.ofReal (q i / β i) := by
      simp only [hF, hg, ENat.toNat_natCast, hfdef, quotaFactor_succ]
      rfl
    rw [hFi, ← ENNReal.ofReal_mul (div_nonneg (hq0 i) (hβ0 i))]
    rcases (hq0 i).lt_or_eq with h | h
    · rw [div_mul_cancel₀ _ (hqpos i h).ne']
    · rw [← h, zero_div, zero_mul]
  have hsumβ : ∑ i, β i = 1 := 𝒜.sum_evalProb_eq_one hP hsub s
  refine ⟨hP, hr, hQ, hprob, heq, fun i => ?_, fun τ τ' hττ' => ?_, ?_⟩
  · rw [heq]
    exact hQc i
  · rw [heq, ClassInvariantLaw.factorLaw_singleton, ClassInvariantLaw.factorLaw_singleton, hττ']
    ring
  · rw [heq, ClassInvariantLaw.discreteRelEntropy_factorLaw, InformationTheory.discDiv,
      tsum_eq_sum (s := Finset.univ.image g)]
    · rw [Finset.sum_image fun a _ b _ h => hgi h]
      simp_rw [hQc, hPc, ENNReal.toReal_ofReal (hq0 _), ENNReal.toReal_ofReal (hβ0 _)]
      exact InformationTheory.sum_klTerm_eq_ofReal_sum_mul_log hq0 hβ0 hqpos (hq1.trans hsumβ.symm)
    · intro c hc
      have hempty : cls ⁻¹' {c} = ∅ := by
        ext τ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hτ
        obtain ⟨k, hk⟩ := hclsτ τ
        exact hc (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.symm.trans hτ⟩)
      rw [hempty, measure_empty, measure_empty, ENNReal.toReal_zero]
      exact InformationTheory.klTerm_of_nonpos le_rfl |>.trans ENNReal.ofReal_zero

/-- **The node counter's start law at the quota weights is the quotas.** For quotas `q ≥ 0` summing
to one and positive only on classes of positive base mass, the start law of the node counter at the
weights `k ↦ q_k / P_𝒜(s, k)` is `q`, with `P_𝒜(s, k)` the base mass of the class `k + 1`. -/
theorem startLaw_nodeCounter_quotaFactor (P : G.ProdFun) (s : V) (J : ℕ) [NeZero J]
    (q : Fin J → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb P s i) :
    (G.nodeCounter J).startLaw s P (fun k => quotaFactor G P s J q ((k : ℕ) + 1)) = q := by
  funext k
  rw [startLaw_apply, nodeCounter_accepting, if_pos (Finset.mem_univ k),
    sum_evalProb_mul_quotaFactor G P s J q hq0 hqpos, hq1, div_one, quotaFactor_succ]
  rcases (hq0 k).lt_or_eq with h | h
  · field_simp [(hqpos k h).ne']
  · rw [← h, zero_div, mul_zero]

end LabeledCopy

end PricedGrammars
