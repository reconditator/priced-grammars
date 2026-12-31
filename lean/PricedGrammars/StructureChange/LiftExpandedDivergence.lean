/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Entropy.CountableResidual
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.FlatBaseMaxEntropy
import PricedGrammars.Skeleton.FragmentCut
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.LiftUnfoldCharge

/-!
# The expanded law of a block lift against the base law: cross-reading, identity and bracket

A block lift `G[ℬ]` adds, at the root rule of every block of `ℬ`, one production applying the
whole block at once; the unfold `ex = BlockLift.unfold` reads a derivation of `G[ℬ]` as a
derivation of `G`. For a law `μ` on the derivations of `G[ℬ]` and the priced law `P` of `G` (the
pricing output at a charge and a share vector, as a law on derivations), this file compares the
expanded law `ex_* μ` with `P` through the countable divergence `InformationTheory.discDiv`.

* **Cross-reading.** `C(μ ‖ P) = ∫ −ln P(ex τ) dμ` is the sum over the productions of `G[ℬ]` of
  `μ`'s expected uses times the lifted-block charge (`BlockLift.liftCharge`) of the base
  surprisal `−ln P(p | R)`, and is finite when the expected base size `∫ |ex τ| dμ` is.
* **Identity.** With `H` the entropy of a countable law and `H(μ | ex)` the conditional entropy
  `Σ_τ μ{τ}·(−ln(μ{τ} / (ex_* μ){ex τ}))`: `H(μ) = H(ex_* μ) + H(μ | ex)` and
  `KL(ex_* μ ‖ P) = (C(μ ‖ P) − H(μ)) + H(μ | ex)`.
* **Bracket.** `0 ≤ H(μ | ex) ≤ ∫ ln #seg(ex τ) dμ ≤ ln(1 + |ℬ|)·∫ |ex τ| dμ`, where `#seg(σ)`
  is the number of derivations of `G[ℬ]` expanding to `σ`, finite and at most
  `(1 + |ℬ|)^{|σ|}`; so `max(C − H(μ), 0) ≤ KL(ex_* μ ‖ P) ≤ C − H(μ) + ln(1 + |ℬ|)·∫ |ex τ| dμ`,
  with `KL(ex_* μ ‖ P) = C − H(μ)` when every charged base derivation has one segmentation.

## Main results

* `BlockLift.fiber_finite_ncard_le` — every fiber of the unfold is finite with at most
  `(1 + |ℬ|)^{|σ|}` members, at every block set and from every rule (no grammar hypothesis).
* `PricedGrammars.Classical.InformationTheory.DataProcessing`'s
  `InformationTheory.tsum_negMulLog_eq_map_add` — the chain
  rule for the entropy of a probability law on a countable set along any map.
* `PricedGrammars.Pricing.FlatBaseMaxEntropy`'s
  `DataProcessing.discDiv_eq_cross_sub_entropy` —
  `KL(ν ‖ P) = C(ν ‖ P) − H(ν)` for probability laws on a countable set, `P` charging every point,
  at finite cross-reading.
* `BlockLift.lintegral_neg_log_unfold_eq`, `BlockLift.lintegral_neg_log_unfold_ne_top` — the
  cross-reading as expected uses times lifted surprisals, at every law `μ`, and its finiteness at
  a finite expected base size, for a proper, strictly positive, subcritical law of a grammar.
* `BlockLift.discDiv_map_unfold_eq` — the identity, at a probability law `μ` of finite entropy
  and finite expected base size, against such a law.
* `BlockLift.condEntropy_le_lintegral_log_ncard`, `BlockLift.lintegral_log_ncard_le`,
  `BlockLift.condEntropy_eq_zero_of_ncard_eq_one` — the bracket on the conditional entropy, at
  every finite law `μ`.
* `BlockLift.lift_crossReading`, `BlockLift.lift_expandedDivergence_identity`,
  `BlockLift.lift_expandedDivergence_lower`, `BlockLift.lift_expandedDivergence_upper`,
  `BlockLift.lift_expandedDivergence_crude`, `BlockLift.lift_expandedDivergence_exact` — the
  statements at an admissible grammar, its charge and any share vector, with `P` the pricing output
  (`Skeleton.chart`) read as its derivation measure.

## Modeling decisions

* Laws are measures on the countable, discretely measurable type of derivations; point masses
  are read in `[0, ∞]`. The expanded law is the pushforward `Measure.map (BlockLift.unfold G ℬ) μ`.
* The entropy of a law on the derivations is `CountableResidual.treeEntropy` of its point-mass
  table, in `[0, ∞]`; the conditional entropy is the fiber sum above, in `[0, ∞]`; the
  cross-reading and the expected log-number of segmentations are lower integrals in `[0, ∞]`.
  Identities and bounds mixing them are stated in `ℝ` beside the finiteness of every term, so
  that no `toReal` is a junk value.
* `#seg(σ)` is `Set.ncard` of `BlockLift.fiber G ℬ σ`; its finiteness is proved, so the count
  is never the junk value of an infinite set. Members of `ℬ` of order below two carry no lifted
  production (`BlockLift.blocksAt`), which is why the count needs no hypothesis on `ℬ`.
* `μ` need not charge every derivation: a derivation with `μ{τ} = 0` contributes nothing to the
  entropies. The law `P` is the pricing output of a charge and a share vector.

## Scope

The cross-reading, the identity and the bounds on the divergence are stated at a proper, strictly
positive, subcritical law of a grammar (in particular at the pricing output of an admissible
grammar). The finiteness of the cross-reading, the identity and the divergence bounds need a finite
expected base size; the identity and the divergence bounds also need `μ` to be a probability law of
finite entropy. The bracket on the conditional entropy and the segmentation count hold at every
block set and every finite law. The bounds are not claimed sharp beyond the exact case, and the
entropy of `μ` is not rewritten in pricing coordinates here.

## Tags

block lift, unfold, relative entropy, conditional entropy, chain rule, segmentation, cross-entropy
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace DataProcessing

open CountableResidual

/-! ### Entropy along a map, and relative entropy as cross-reading minus entropy -/

section Countable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α] [Countable β]
  [DiscreteMeasurableSpace α] [MeasurableSingletonClass β]

end Countable

end DataProcessing

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-! ### The number of segmentations -/

open Classical in
/-- The fiber of the unfold over a derivation `σ` of `G` lies in a finite set of at most
`(1 + |ℬ|)^{|σ|}` derivations of `G[ℬ]`. -/
theorem exists_finset_fiber_subset (n : ℕ) :
    ∀ {R : V} (σ : G.Derivation R), DerivationLaw.nodeCount σ = n →
      ∃ F : Finset ((liftGraph G ℬ).Derivation R), fiber G ℬ σ ⊆ ↑F ∧
        F.card ≤ (1 + ℬ.card) ^ DerivationLaw.nodeCount σ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R σ hn
  cases σ with
  | node p chσ =>
    set b := ℬ.card with hb
    have hN : DerivationLaw.nodeCount (Derivation.node p chσ) =
        1 + ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
      rw [DerivationLaw.nodeCount_node, Fintype.sum_sigma]
    -- the children
    have hch : ∀ S (i : Fin (G.mult R p S)), ∃ F : Finset ((liftGraph G ℬ).Derivation S),
        fiber G ℬ (chσ S i) ⊆ ↑F ∧
          F.card ≤ (1 + b) ^ DerivationLaw.nodeCount (chσ S i) := by
      intro S i
      refine ih _ ?_ (chσ S i) rfl
      have h1 : DerivationLaw.nodeCount (chσ S i) ≤
          ∑ j, DerivationLaw.nodeCount (chσ S j) :=
        Finset.single_le_sum (f := fun j => DerivationLaw.nodeCount (chσ S j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ∑ j, DerivationLaw.nodeCount (chσ S j) ≤
          ∑ S', ∑ j, DerivationLaw.nodeCount (chσ S' j) :=
        Finset.single_le_sum (f := fun S' => ∑ j, DerivationLaw.nodeCount (chσ S' j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
      omega
    choose Fc hFc using hch
    set A : Finset ((liftGraph G ℬ).Derivation R) :=
      (Fintype.piFinset fun S => Fintype.piFinset fun i => Fc S i).image
        (fun ch => Derivation.node (G := liftGraph G ℬ) (Sum.inl p) ch) with hA
    have hAcard : A.card ≤ (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
      refine Finset.card_image_le.trans ?_
      refine ((Fintype.card_piFinset _).trans_le ?_)
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod' fun S _ => ?_
      rw [Fintype.card_piFinset, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod' fun i _ => (hFc S i).2
    -- the blocks
    have hblk : ∀ β : blocksAt G ℬ R, ∃ B : Finset ((liftGraph G ℬ).Derivation R),
        (∀ ch, unfold G ℬ (Derivation.node (Sum.inr β) ch) = Derivation.node p chσ →
          Derivation.node (Sum.inr β) ch ∈ B) ∧
        B.card ≤ (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
      intro β
      by_cases hex : ∃ g, β.1.fill g = Derivation.node p chσ
      · obtain ⟨g, hg⟩ := hex
        have hord : 2 ≤ β.1.order := ((mem_blocksAt G).1 β.2).2
        have hfill := Fragment.nodeCount_fill β.1 g
        rw [hg] at hfill
        have hsub : ∀ S (j : Fin (β.1.frontierMult S)), ∃ F : Finset
            ((liftGraph G ℬ).Derivation S),
            fiber G ℬ (g S ((β.1.holeEquiv S).symm j)) ⊆ ↑F ∧
              F.card ≤ (1 + b) ^ DerivationLaw.nodeCount
                (g S ((β.1.holeEquiv S).symm j)) := by
          intro S j
          refine ih _ ?_ _ rfl
          have h1 : DerivationLaw.nodeCount (g S ((β.1.holeEquiv S).symm j)) ≤
              ∑ s, DerivationLaw.nodeCount (g S s) :=
            Finset.single_le_sum (f := fun s => DerivationLaw.nodeCount (g S s))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          have h2 : ∑ s, DerivationLaw.nodeCount (g S s) ≤
              ∑ S', ∑ s, DerivationLaw.nodeCount (g S' s) :=
            Finset.single_le_sum (f := fun S' => ∑ s, DerivationLaw.nodeCount (g S' s))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)
          omega
        choose Fg hFg using hsub
        refine ⟨(Fintype.piFinset fun S => Fintype.piFinset fun j => Fg S j).image
          (fun ch => Derivation.node (G := liftGraph G ℬ) (Sum.inr β) ch), ?_, ?_⟩
        · intro ch hch
          refine Finset.mem_image.2 ⟨ch, ?_, rfl⟩
          have hch' : β.1.fill (fun S s => unfold G ℬ (ch S (β.1.holeEquiv S s))) =
              β.1.fill g := hch.trans hg.symm
          have hgg := Fragment.fill_injective β.1 _ _ hch'
          refine Fintype.mem_piFinset.2 fun S => Fintype.mem_piFinset.2 fun j => ?_
          refine (hFg S j).1 ?_
          rw [mem_fiber, ← hgg]
          simp
        · refine Finset.card_image_le.trans ?_
          refine ((Fintype.card_piFinset _).trans_le ?_)
          calc ∏ S, (Fintype.piFinset fun j => Fg S j).card
              ≤ ∏ S, (1 + b) ^ ∑ s, DerivationLaw.nodeCount (g S s) := by
                refine Finset.prod_le_prod' fun S _ => ?_
                rw [Fintype.card_piFinset, ← Finset.prod_pow_eq_pow_sum,
                  ← Equiv.prod_comp (β.1.holeEquiv S).symm]
                exact Finset.prod_le_prod' fun j _ => (hFg S j).2
            _ = (1 + b) ^ ∑ S, ∑ s, DerivationLaw.nodeCount (g S s) :=
                Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
                refine Nat.pow_le_pow_right (by omega) ?_
                rw [hN] at hfill
                omega
      · refine ⟨∅, fun ch hch => ?_, by simp⟩
        exact (hex ⟨_, hch⟩).elim
    choose Bβ hBβ using hblk
    refine ⟨A ∪ Finset.univ.biUnion Bβ, ?_, ?_⟩
    · intro τ' hτ'
      rw [mem_fiber] at hτ'
      rw [Finset.coe_union, Set.mem_union]
      cases τ' with
      | node e ch =>
        cases e with
        | inl p' =>
          left
          have hτ'' : Derivation.node p' (fun S i => unfold G ℬ (ch S i)) =
              Derivation.node p chσ := hτ'
          injection hτ'' with h1 h2 h4
          subst h2
          have h3 := eq_of_heq h4
          refine Finset.mem_image.2 ⟨ch, ?_, rfl⟩
          refine Fintype.mem_piFinset.2 fun S => Fintype.mem_piFinset.2 fun i => ?_
          exact (hFc S i).1 (by rw [mem_fiber, ← h3])
        | inr β =>
          right
          exact Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, (hBβ β).1 ch hτ'⟩
    · calc (A ∪ Finset.univ.biUnion Bβ).card
          ≤ A.card + (Finset.univ.biUnion Bβ).card := Finset.card_union_le _ _
        _ ≤ A.card + ∑ β, (Bβ β).card := by
            gcongr
            exact Finset.card_biUnion_le
        _ ≤ (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) +
              ∑ _β : blocksAt G ℬ R,
                (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
            gcongr with β
            exact (hBβ β).2
        _ = (1 + (blocksAt G ℬ R).card) *
              (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            ring
        _ ≤ (1 + b) * (1 + b) ^ ∑ S, ∑ i, DerivationLaw.nodeCount (chσ S i) := by
            gcongr
            exact card_blocksAt_le G ℬ R
        _ = (1 + b) ^ DerivationLaw.nodeCount (Derivation.node p chσ) := by
            rw [hN, pow_add, pow_one]

/-- **The number of segmentations.** The fiber of the unfold over a derivation `σ` of `G` is
finite and holds at most `(1 + |ℬ|)^{|σ|}` derivations of `G[ℬ]`, at every block set. -/
theorem fiber_finite_ncard_le {R : V} (σ : G.Derivation R) :
    (fiber G ℬ σ).Finite ∧
      (fiber G ℬ σ).ncard ≤ (1 + ℬ.card) ^ DerivationLaw.nodeCount σ := by
  obtain ⟨F, hF, hcard⟩ := exists_finset_fiber_subset G ℬ _ σ rfl
  exact ⟨F.finite_toSet.subset hF,
    (Set.ncard_le_ncard hF F.finite_toSet).trans ((Set.ncard_coe_finset F).le.trans hcard)⟩

/-! ### The cross-reading against the base law -/

section CrossReading

variable {G ℬ} {s : V} {P : G.ProdFun}

/-- **The surprisal of an expanded derivation is additive over the lifted nodes.** At a proper,
strictly positive, subcritical law `P` of `G`, the surprisal `−ln P(ex τ)` of the unfold of a
derivation `τ` of `G[ℬ]` is the sum over the productions of `G[ℬ]` of the use count of the
production in `τ` times the lifted-block charge of the base surprisal `−ln P(p | R)`. -/
theorem neg_log_derivationMeasure_unfold (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (τ : (liftGraph G ℬ).Derivation s) :
    -Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal =
      ∑ R, ∑ e : (liftGraph G ℬ).Production R, (Derivation.useCount ⟨R, e⟩ τ : ℝ) *
        liftCharge G ℬ (fun R p => -Real.log (P R p)) R e := by
  rw [RootConditioning.derivationMeasure_singleton G hP hPsub,
    ENNReal.toReal_ofReal (RootConditioning.prob_pos hPpos _).le, ← Derivation.codeLength_eq,
    ← pathStat_codeStat P _ fun q _ => (hPpos q.1 q.2).ne', ← derivCharge_eq_pathStat,
    ← derivCharge_unfold_eq G ℬ (G.codeStat P) (liftCharge G ℬ (G.codeStat P))
      (fun _ _ => rfl) (fun _ _ => rfl), derivCharge_eq_pathStat, pathStat_eq_sum_useCount,
    Fintype.sum_sigma]
  rfl

/-- The lifted-block charge of the base surprisal of a proper, strictly positive law is
nonnegative. -/
theorem liftCharge_neg_log_nonneg (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (R : V)
    (e : (liftGraph G ℬ).Production R) :
    0 ≤ liftCharge G ℬ (fun R p => -Real.log (P R p)) R e := by
  have h : ∀ (R : V) (p : G.Production R), 0 ≤ -Real.log (P R p) := fun R p =>
    neg_nonneg.2 (Real.log_nonpos (hPpos R p).le (PoweredComponent.apply_le_one hP p))
  cases e with
  | inl p => exact h R p
  | inr β => exact nodeSum_nonneg h β.1

/-- **The cross-reading is linear in the expected uses.** For every law `μ` on the derivations
of `G[ℬ]` and a proper, strictly positive, subcritical law `P` of `G`,
`∫ −ln P(ex τ) dμ` is the sum over the productions of `G[ℬ]` of the expected use count times the
lifted-block charge of the base surprisal. -/
theorem lintegral_neg_log_unfold_eq (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (μ : Measure ((liftGraph G ℬ).Derivation s)) :
    ∫⁻ τ, ENNReal.ofReal (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ =
      ∑ R, ∑ e : (liftGraph G ℬ).Production R,
        (∫⁻ τ, (Derivation.useCount ⟨R, e⟩ τ : ℝ≥0∞) ∂μ) *
          ENNReal.ofReal (liftCharge G ℬ (fun R p => -Real.log (P R p)) R e) := by
  have hc := liftCharge_neg_log_nonneg (ℬ := ℬ) hP hPpos
  calc ∫⁻ τ, ENNReal.ofReal (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ
      = ∫⁻ τ, ∑ R, ∑ e : (liftGraph G ℬ).Production R, (Derivation.useCount ⟨R, e⟩ τ : ℝ≥0∞) *
          ENNReal.ofReal (liftCharge G ℬ (fun R p => -Real.log (P R p)) R e) ∂μ := by
        refine lintegral_congr fun τ => ?_
        rw [neg_log_derivationMeasure_unfold hP hPpos hPsub, ENNReal.ofReal_sum_of_nonneg
          fun R _ => Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hc R e)]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hc R e)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = _ := by
        rw [lintegral_finsetSum _ fun R _ => measurable_of_countable _]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [lintegral_finsetSum _ fun e _ => measurable_of_countable _]
        exact Finset.sum_congr rfl fun e _ => lintegral_mul_const _ (measurable_of_countable _)

/-- **The cross-reading is finite at a finite expected base size**, for every law `μ` on the
derivations of `G[ℬ]` and a proper, strictly positive, subcritical law `P` of a grammar. -/
theorem lintegral_neg_log_unfold_ne_top (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (μ : Measure ((liftGraph G ℬ).Derivation s))
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∫⁻ τ, ENNReal.ofReal (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ ≠
      ⊤ := by
  obtain ⟨c, hc0, hc⟩ := exists_neg_log_measure_singleton_le_mul_nodeCount s hP hPpos hPsub
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) hsize) ?_
  calc ∫⁻ τ, ENNReal.ofReal (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ
      ≤ ∫⁻ τ, ENNReal.ofReal c * (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ :=
        lintegral_mono fun τ => (ENNReal.ofReal_le_ofReal (hc _)).trans_eq (by
          rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_natCast])
    _ = _ := lintegral_const_mul _ (measurable_of_countable _)

end CrossReading

/-! ### The identity: relative entropy, cross-reading, entropy and conditional entropy -/

section Identity

variable {G ℬ} {s : V} {P : G.ProdFun}

/-- **The relative entropy of the expanded law, as cross-reading minus entropy plus conditional
entropy.** For a probability law `μ` on the derivations of `G[ℬ]` with finite entropy and finite
expected base size, and a proper, strictly positive, subcritical law `P` of a grammar: the chain
rule `H(μ) = H(ex_* μ) + H(μ | ex)` holds, the cross-reading `C = ∫ −ln P(ex τ) dμ`, the
conditional entropy `H(μ | ex)` and `KL(ex_* μ ‖ P)` are finite, and
`KL(ex_* μ ‖ P) = (C − H(μ)) + H(μ | ex)` in `ℝ`. -/
theorem discDiv_map_unfold_eq (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (μ : Measure ((liftGraph G ℬ).Derivation s)) [IsProbabilityMeasure μ]
    (hH : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) ≠ ⊤)
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) =
        CountableResidual.treeEntropy G (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ}) +
          ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
            (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ∧
      ∫⁻ τ, ENNReal.ofReal (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ ≠
        ⊤ ∧
      ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ≠ ⊤ ∧
      InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure P hP s {σ}) ≠ ⊤ ∧
      (InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure P hP s {σ})).toReal =
        ((∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ).toReal -
          (CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ})).toReal) +
        (∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal))).toReal := by
  have hchain : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) =
      CountableResidual.treeEntropy G (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ}) +
        ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) :=
    InformationTheory.tsum_negMulLog_eq_map_add (unfold G ℬ) μ
  have hCfin := lintegral_neg_log_unfold_ne_top hP hPpos hPsub μ hsize
  have hH' := hH
  rw [hchain] at hH'
  obtain ⟨hHν, hK⟩ := ENNReal.add_ne_top.1 hH'
  have : IsProbabilityMeasure (G.derivationMeasure P hP s) :=
    isProbabilityMeasure_derivationMeasure hP hPsub s
  have : IsProbabilityMeasure (Measure.map (unfold G ℬ (R := s)) μ) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have hPne : ∀ σ, G.derivationMeasure P hP s {σ} ≠ 0 := fun σ => by
    rw [RootConditioning.derivationMeasure_singleton G hP hPsub]
    exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos σ)).ne'
  have hCν : ∫⁻ τ, ENNReal.ofReal
        (-Real.log (G.derivationMeasure P hP s {unfold G ℬ τ}).toReal) ∂μ =
      ∑' σ, Measure.map (unfold G ℬ (R := s)) μ {σ} *
        ENNReal.ofReal (-Real.log (G.derivationMeasure P hP s {σ}).toReal) := by
    rw [← lintegral_map (f := fun σ => ENNReal.ofReal
      (-Real.log (G.derivationMeasure P hP s {σ}).toReal)) (measurable_of_countable _)
      (measurable_of_countable _), lintegral_countable']
    exact tsum_congr fun σ => mul_comm _ _
  obtain ⟨-, hKLfin, hKL⟩ := DataProcessing.discDiv_eq_cross_sub_entropy
    (Measure.map (unfold G ℬ (R := s)) μ) (G.derivationMeasure P hP s) hPne (hCν ▸ hCfin)
  refine ⟨hchain, hCfin, hK, hKLfin, ?_⟩
  rw [hKL, ← hCν, hchain, ENNReal.toReal_add hHν hK]
  unfold CountableResidual.treeEntropy
  ring

end Identity

/-! ### The bracket on the conditional entropy -/

section Bracket

variable {G ℬ} {s : V}

/-- **The conditional entropy is at most the expected log-number of segmentations.** For every
finite law `μ` on the derivations of `G[ℬ]`, `H(μ | ex) ≤ ∫ ln #seg(ex τ) dμ`: on each fiber of
the unfold, the conditional law has entropy at most the logarithm of the fibre's size. -/
theorem condEntropy_le_lintegral_log_ncard (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsFiniteMeasure μ] :
    ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
        (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ≤
      ∫⁻ τ, ENNReal.ofReal (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ := by
  classical
  set ν := Measure.map (unfold G ℬ (R := s)) μ with hνdef
  have hU : Measurable (unfold G ℬ (R := s)) := measurable_of_countable _
  have hle : ∀ τ, μ {τ} ≤ ν {unfold G ℬ τ} := fun τ => by
    rw [hνdef, Measure.map_apply hU (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.2 rfl)
  have hfib : ∀ f : (liftGraph G ℬ).Derivation s → ℝ≥0∞,
      ∑' τ, f τ = ∑' σ : G.Derivation s,
        ∑' t : {x : (liftGraph G ℬ).Derivation s // unfold G ℬ x = σ}, f t.1 := fun f => by
    rw [← (Equiv.sigmaFiberEquiv (unfold G ℬ (R := s))).tsum_eq, ENNReal.tsum_sigma']
    rfl
  rw [lintegral_countable', hfib, hfib]
  refine ENNReal.tsum_le_tsum fun σ => ?_
  have : Finite {x // unfold G ℬ x = σ} := (fiber_finite_ncard_le G ℬ σ).1.to_subtype
  have : Fintype {x // unfold G ℬ x = σ} := Fintype.ofFinite _
  have hN : ((fiber G ℬ σ).ncard : ℝ) = Fintype.card {x // unfold G ℬ x = σ} := by
    rw [← Nat.card_coe_set_eq]
    exact_mod_cast (Nat.card_eq_fintype_card (α := {x // unfold G ℬ x = σ}))
  have hνσ : ν {σ} = ∑ t : {x // unfold G ℬ x = σ}, μ {t.1} := by
    rw [hνdef, InformationTheory.map_singleton_eq_coverSum, InformationTheory.coverSum,
        tsum_fintype]
  rw [tsum_fintype, tsum_fintype]
  have hterm : ∀ t : {x // unfold G ℬ x = σ},
      μ {t.1} * ENNReal.ofReal (-Real.log ((μ {t.1}).toReal / (ν {unfold G ℬ t.1}).toReal)) =
        ENNReal.ofReal ((μ {t.1}).toReal * -Real.log ((μ {t.1}).toReal / (ν {σ}).toReal)) := by
    intro t
    rw [t.2, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hterm' : ∀ t : {x // unfold G ℬ x = σ},
      ENNReal.ofReal (Real.log ((fiber G ℬ (unfold G ℬ t.1)).ncard : ℝ)) * μ {t.1} =
        ENNReal.ofReal (Real.log ((fiber G ℬ σ).ncard : ℝ)) * μ {t.1} := fun t => by rw [t.2]
  simp only [hterm, hterm']
  rw [← Finset.mul_sum, ← hνσ]
  by_cases h0 : ν {σ} = 0
  · have hz : ∀ t : {x // unfold G ℬ x = σ}, (μ {t.1}).toReal = 0 := fun t => by
      have := hle t.1
      rw [t.2, h0, nonpos_iff_eq_zero] at this
      rw [this, ENNReal.toReal_zero]
    simp [hz]
  have hy0 : 0 < (ν {σ}).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hxy : ∀ t : {x // unfold G ℬ x = σ}, (μ {t.1}).toReal ≤ (ν {σ}).toReal := fun t => by
    have := hle t.1
    rw [t.2] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hA : ∀ t : {x // unfold G ℬ x = σ},
      0 ≤ (μ {t.1}).toReal * -Real.log ((μ {t.1}).toReal / (ν {σ}).toReal) := fun t =>
    mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.2 (Real.log_nonpos
      (div_nonneg ENNReal.toReal_nonneg hy0.le) (div_le_one_of_le₀ (hxy t) hy0.le)))
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hA t]
  conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top ν {σ}),
    ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ t : {x // unfold G ℬ x = σ}, (μ {t.1}).toReal = (ν {σ}).toReal := by
    rw [hνσ, ENNReal.toReal_sum fun t _ => measure_ne_top μ _]
  have hq : ∑ t ∈ (Finset.univ : Finset {x // unfold G ℬ x = σ}),
      (μ {t.1}).toReal / (ν {σ}).toReal = 1 := by
    rw [← Finset.sum_div, hsum, div_self hy0.ne']
  have hJ := Real.sum_negMulLog_add_sum_mul_log_le (s := Finset.univ)
    (q := fun t : {x // unfold G ℬ x = σ} => (μ {t.1}).toReal / (ν {σ}).toReal)
    (b := fun _ => 1) (fun t _ => div_nonneg ENNReal.toReal_nonneg hy0.le) hq
    (fun _ _ => one_pos)
  simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hJ
  rw [hN]
  have hrw : ∀ t : {x // unfold G ℬ x = σ},
      (μ {t.1}).toReal * -Real.log ((μ {t.1}).toReal / (ν {σ}).toReal) =
        (ν {σ}).toReal * Real.negMulLog ((μ {t.1}).toReal / (ν {σ}).toReal) := fun t => by
    rw [Real.negMulLog]
    field_simp
  simp only [hrw]
  rw [← Finset.mul_sum, mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left hJ hy0.le

/-- **The crude bound on the expected log-number of segmentations**:
`∫ ln #seg(ex τ) dμ ≤ ln(1 + |ℬ|)·∫ |ex τ| dμ`, for every law `μ` on the derivations of
`G[ℬ]`. -/
theorem lintegral_log_ncard_le (μ : Measure ((liftGraph G ℬ).Derivation s)) :
    ∫⁻ τ, ENNReal.ofReal (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ ≤
      ENNReal.ofReal (Real.log (1 + ℬ.card)) *
        ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ := by
  rw [← lintegral_const_mul _ (measurable_of_countable _)]
  refine lintegral_mono fun τ => ?_
  have hb : (0 : ℝ) ≤ Real.log (1 + ℬ.card) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg ℬ.card : (0 : ℝ) ≤ _); linarith)
  have hlog : Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ) ≤
      (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ) * Real.log (1 + ℬ.card) := by
    rcases Nat.eq_zero_or_pos (fiber G ℬ (unfold G ℬ τ)).ncard with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hb
    · rw [← Real.log_pow]
      refine Real.log_le_log (by exact_mod_cast h) ?_
      have := (fiber_finite_ncard_le G ℬ (unfold G ℬ τ)).2
      exact_mod_cast this
  refine (ENNReal.ofReal_le_ofReal hlog).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]

/-- **One segmentation everywhere charged means no conditional entropy.** If every base
derivation charged by `ex_* μ` has exactly one derivation of `G[ℬ]` expanding to it, then
`H(μ | ex) = 0`, for every finite law `μ` on the derivations of `G[ℬ]`. -/
theorem condEntropy_eq_zero_of_ncard_eq_one (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsFiniteMeasure μ]
    (hone : ∀ σ : G.Derivation s, Measure.map (unfold G ℬ (R := s)) μ {σ} ≠ 0 →
      (fiber G ℬ σ).ncard = 1) :
    ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
        (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) = 0 := by
  have hU : Measurable (unfold G ℬ (R := s)) := measurable_of_countable _
  refine ENNReal.tsum_eq_zero.2 fun τ => ?_
  by_cases hτ : μ {τ} = 0
  · rw [hτ, zero_mul]
  have hpre : unfold G ℬ (R := s) ⁻¹' {unfold G ℬ τ} = fiber G ℬ (unfold G ℬ τ) := rfl
  have hmap : Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ} =
      μ (fiber G ℬ (unfold G ℬ τ)) := by
    rw [Measure.map_apply hU (measurableSet_singleton _), hpre]
  have hne : Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ} ≠ 0 := by
    rw [hmap]
    exact fun h => hτ (measure_mono_null
      (Set.singleton_subset_iff.2 (show τ ∈ fiber G ℬ (unfold G ℬ τ) from rfl)) h)
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (hone _ hne)
  have hτa : τ ∈ fiber G ℬ (unfold G ℬ τ) := rfl
  rw [ha, Set.mem_singleton_iff] at hτa
  rw [hmap, ha, ← hτa, div_self (ENNReal.toReal_pos hτ (measure_ne_top _ _)).ne', Real.log_one,
    neg_zero, ENNReal.ofReal_zero, mul_zero]

end Bracket

/-! ### The statements at an admissible grammar -/

section Admissible

variable (s : V) (γ m : G.ProdFun)

/-- **The cross-reading of a lifted law against the base law.** At an admissible `G` from `s`, a
charge `γ` and a share vector `m`, with `P` the pricing output as a law on the derivations from
`s`, and for every law `μ` on the derivations of `G[ℬ]` with finite expected base size:
`C(μ ‖ P) = ∫ −ln P(ex τ) dμ` is finite and is the sum over the productions of `G[ℬ]` of `μ`'s
expected uses times the lifted-block charge of the base surprisal. -/
theorem lift_crossReading (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (μ : Measure ((liftGraph G ℬ).Derivation s))
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∫⁻ τ, ENNReal.ofReal
          (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal) ∂μ ≠ ⊤ ∧
      ∫⁻ τ, ENNReal.ofReal
          (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal) ∂μ =
        ∑ R, ∑ e : (liftGraph G ℬ).Production R,
          (∫⁻ τ, (Derivation.useCount ⟨R, e⟩ τ : ℝ≥0∞) ∂μ) *
            ENNReal.ofReal (liftCharge G ℬ (fun R p => -Real.log (G.chart γ m R p)) R e) := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  exact ⟨hP, lintegral_neg_log_unfold_ne_top hP hPpos hPsub μ hsize,
    lintegral_neg_log_unfold_eq hP hPpos hPsub μ⟩

/-- **The expanded-law identity at an admissible grammar.** At an admissible `G` from `s`, a
charge `γ` and a share vector `m`, with `P` the pricing output, and for every probability law `μ`
on the derivations of `G[ℬ]` with finite entropy and finite expected base size:
`H(μ) = H(ex_* μ) + H(μ | ex)`, the cross-reading, `H(μ | ex)` and `KL(ex_* μ ‖ P)` are finite,
and `KL(ex_* μ ‖ P) = (C(μ ‖ P) − H(μ)) + H(μ | ex)`. -/
theorem lift_expandedDivergence_identity (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsProbabilityMeasure μ]
    (hH : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) ≠ ⊤)
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) =
        CountableResidual.treeEntropy G
            (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ}) +
          ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
            (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ∧
      ∫⁻ τ, ENNReal.ofReal
          (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
          ∂μ ≠ ⊤ ∧
      ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ≠ ⊤ ∧
      InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ}) ≠ ⊤ ∧
      (InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})).toReal =
        ((∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ).toReal -
          (CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ})).toReal) +
        (∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal))).toReal := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  exact ⟨hP, discDiv_map_unfold_eq hP hPpos hPsub μ hH hsize⟩

/-- **The lower bound on the expanded-law divergence.** At an admissible `G` from `s`, a charge `γ`
and a share vector `m`, with `P` the pricing output, and for every probability law `μ` on the
derivations of `G[ℬ]` with finite entropy and finite expected base size: `KL(ex_* μ ‖ P)` and
`C(μ ‖ P)` are finite and `max(C(μ ‖ P) − H(μ), 0) ≤ KL(ex_* μ ‖ P)`. -/
theorem lift_expandedDivergence_lower (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsProbabilityMeasure μ]
    (hH : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) ≠ ⊤)
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ}) ≠ ⊤ ∧
      ∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ ≠ ⊤ ∧
      max ((∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ).toReal -
          (CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ})).toReal) 0 ≤
        (InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})).toReal := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨-, hC, -, hKL, heq⟩ := discDiv_map_unfold_eq hP hPpos hPsub μ hH hsize
  refine ⟨hP, hKL, hC, max_le ?_ ENNReal.toReal_nonneg⟩
  rw [heq]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **The upper bound on the expanded-law divergence.** At an admissible `G` from `s`, a charge `γ`
and a share vector `m`, with `P` the pricing output, and for every probability law `μ` on the
derivations of `G[ℬ]` with finite entropy and finite expected base size:
`H(μ | ex) ≤ ∫ ln #seg(ex τ) dμ < ∞`, `KL(ex_* μ ‖ P)` and `C(μ ‖ P)` are finite, and
`KL(ex_* μ ‖ P) ≤ (C(μ ‖ P) − H(μ)) + ∫ ln #seg(ex τ) dμ`. -/
theorem lift_expandedDivergence_upper (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsProbabilityMeasure μ]
    (hH : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) ≠ ⊤)
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ≤
        ∫⁻ τ, ENNReal.ofReal
          (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ ∧
      ∫⁻ τ, ENNReal.ofReal
          (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ ≠ ⊤ ∧
      InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ}) ≠ ⊤ ∧
      ∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ ≠ ⊤ ∧
      (InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})).toReal ≤
        ((∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ).toReal -
          (CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ})).toReal) +
        (∫⁻ τ, ENNReal.ofReal
          (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ).toReal := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨-, hC, -, hKL, heq⟩ := discDiv_map_unfold_eq hP hPpos hPsub μ hH hsize
  have hKE := condEntropy_le_lintegral_log_ncard μ
  have hE := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsize)
    (lintegral_log_ncard_le μ)
  refine ⟨hP, hKE, hE, hKL, hC, ?_⟩
  rw [heq]
  exact add_le_add_right (ENNReal.toReal_mono hE hKE) _

/-- **The crude bound on the expanded-law divergence.** At an admissible `G` from `s`, a charge `γ`
and a share vector `m`, with `P` the pricing output, and for every probability law `μ` on the
derivations of `G[ℬ]` with finite entropy and finite expected base size:
`∫ ln #seg(ex τ) dμ ≤ ln(1 + |ℬ|)·∫ |ex τ| dμ`, `KL(ex_* μ ‖ P)` and `C(μ ‖ P)` are finite, and
`KL(ex_* μ ‖ P) ≤ (C(μ ‖ P) − H(μ)) + ln(1 + |ℬ|)·∫ |ex τ| dμ`. -/
theorem lift_expandedDivergence_crude (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsProbabilityMeasure μ]
    (hH : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) ≠ ⊤)
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∫⁻ τ, ENNReal.ofReal
          (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ ≤
        ENNReal.ofReal (Real.log (1 + ℬ.card)) *
          ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ∧
      InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ}) ≠ ⊤ ∧
      ∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ ≠ ⊤ ∧
      (InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})).toReal ≤
        ((∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ).toReal -
          (CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ})).toReal) +
        Real.log (1 + ℬ.card) *
          (∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ).toReal := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨-, hC, -, hKL, heq⟩ := discDiv_map_unfold_eq hP hPpos hPsub μ hH hsize
  have hKE := condEntropy_le_lintegral_log_ncard μ
  have hEB := lintegral_log_ncard_le (ℬ := ℬ) μ
  have hB := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.log (1 + ℬ.card))) hsize
  have hb : (0 : ℝ) ≤ Real.log (1 + ℬ.card) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg ℬ.card : (0 : ℝ) ≤ _); linarith)
  refine ⟨hP, hEB, hKL, hC, ?_⟩
  rw [heq]
  refine add_le_add_right ((ENNReal.toReal_mono hB (hKE.trans hEB)).trans_eq ?_) _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]

/-- **The exact case.** At an admissible `G` from `s`, a charge `γ` and a share vector `m`, with `P`
the pricing output, and for every probability law `μ` on the derivations of `G[ℬ]` with finite
entropy and finite expected base size: if every base derivation charged by `ex_* μ` has exactly one
derivation of `G[ℬ]` expanding to it, then `H(μ | ex) = 0`, `KL(ex_* μ ‖ P)` is finite and
`KL(ex_* μ ‖ P) = C(μ ‖ P) − H(μ)`. -/
theorem lift_expandedDivergence_exact (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s))
    [IsProbabilityMeasure μ]
    (hH : CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ}) ≠ ⊤)
    (hsize : ∫⁻ τ, (DerivationLaw.nodeCount (unfold G ℬ τ) : ℝ≥0∞) ∂μ ≠ ⊤)
    (hone : ∀ σ : G.Derivation s, Measure.map (unfold G ℬ (R := s)) μ {σ} ≠ 0 →
      (fiber G ℬ σ).ncard = 1) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
          (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) = 0 ∧
      InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ}) ≠ ⊤ ∧
      (InformationTheory.discDiv (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ})
          (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})).toReal =
        (∫⁻ τ, ENNReal.ofReal
            (-Real.log (G.derivationMeasure (G.chart γ m) hP s {unfold G ℬ τ}).toReal)
            ∂μ).toReal -
          (CountableResidual.treeEntropy (liftGraph G ℬ) (fun τ => μ {τ})).toReal := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨-, -, -, hKL, heq⟩ := discDiv_map_unfold_eq hP hPpos hPsub μ hH hsize
  have hK0 := condEntropy_eq_zero_of_ncard_eq_one μ hone
  refine ⟨hP, hK0, hKL, ?_⟩
  rw [heq, hK0, ENNReal.toReal_zero, add_zero]

end Admissible

end BlockLift

end PricedGrammars
