/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.FragmentCut
import PricedGrammars.StructureChange.AddedProductions
import PricedGrammars.StructureChange.ChangeDivergenceReading
import PricedGrammars.StructureChange.LiftKeepsStructure

/-!
# The base law read on a block lift: data processing, the chain-rule gap, the reverse direction

A block lift `G[ℬ]` adds, at the root rule of every block of `ℬ`, one production that applies the
whole block at once. The expand map `U` (`BlockLift.unfold`) reads a derivation of `G[ℬ]` back as a
derivation of `G`, and the block-free embedding `ι` (`BlockLift.embed`) is a section of it. A law
`P` on the derivations of `G` is read on `G[ℬ]` as the pushforward `ι_* P`, and a law `μ` on the
derivations of `G[ℬ]` is read on `G` as `U_* μ`. This file compares the two readings through the
countable divergence `InformationTheory.discDiv` (the relative entropy of two laws on a countable
set, `⊤` where it diverges).

* **Data processing.** `KL(P ‖ U_* μ) ≤ KL(ι_* P ‖ μ)`: coarse-graining along `U` cannot increase
  the divergence, and `U_*(ι_* P) = P`.
* **The chain-rule gap.** The difference is the expected surprise of the block-free form inside
  its fiber: `KL(ι_* P ‖ μ) = KL(P ‖ U_* μ) + E_P[−ln μ(ι σ | U = σ)]`, an identity in `[0, ∞]` at
  every strictly positive `μ`. When `ℬ` is a nonempty set of blocks occurring in derivations from
  the start, some fiber holds a second derivation and the gap is positive.
* **The base law on the lift.** At an admissible charge and a share vector of `G`, the base rows
  extended by zero on the lifted productions are a proper, subcritical law on `G[ℬ]` whose
  derivation law is `ι_* P`; its divergence from the priced law of `G[ℬ]` at any positive charge and
  share vector is finite and is the visit-weighted sum of row divergences.
* **The reverse direction.** `KL(μ ‖ ι_* P) = ⊤` as soon as `μ` charges a derivation using a lifted
  production, since `ι_* P` vanishes there.

## Main results

* `BlockLift.isProperLaw_sumElim_zero`, `BlockLift.isSubcriticalLaw_sumElim_zero`,
  `BlockLift.map_embed_derivationMeasure` — the base rows extended by zero: a proper law stays
  proper, a subcritical one subcritical, and for a proper subcritical law the derivation law is the
  pushforward along the embedding.
* `BlockLift.exists_not_isBlockFree_of_occursIn` — a block occurring in a derivation of `G` gives
  a derivation of `G[ℬ]` that uses a lifted production.
* `BlockLift.lift_dataProcessing`, `BlockLift.lift_baseLaw_divergence`,
  `BlockLift.lift_dataProcessing_gap`, `BlockLift.lift_reverse_divergence_eq_top` — the four
  statements at an admissible grammar and a share vector.

## Modeling decisions

* The laws are derivation measures (`Skeleton.derivationMeasure`) of pricing outputs
  (`Skeleton.chart`); pushforwards are `Measure.map`. No probability row is edited: the base
  rows extended by zero are the base law read on the larger skeleton, never installed.
* The divergence is `InformationTheory.discDiv` of point-mass tables, total and valued in `[0, ∞]`.

## Scope

The data-processing inequality and the chain-rule identity hold for every block set and every finite
(resp. strictly positive finite) law on the lifted derivations; the positivity of the gap needs a
nonempty set of blocks that occur in derivations from the start, and the strictness of the
inequality needs its right side finite. The finiteness and the visit-weighted form are stated at the
priced law of the lift at a positive charge and a share vector. Nothing here computes a numerical
value.

## Tags

block lift, data-processing inequality, chain rule, relative entropy, pushforward, section
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace DataProcessing

open CountableResidual

/-! ### Point masses of a pushforward, and data processing for measures -/

/-! ### The chain rule for a map with a section -/

variable {α β : Type*}

end DataProcessing

/-! ### The divergence of two derivation laws, read on point masses -/

namespace BlockLift

open Skeleton DataProcessing

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-! ### The base rows extended by zero, at every charge -/

/-- **The base rows extended by zero are a proper law on the lift**: a proper law of `G`, read on
`G[ℬ]` with value `0` on every lifted production. -/
theorem isProperLaw_sumElim_zero {B : G.ProdFun} (hB : G.IsProperLaw B) :
    (liftGraph G ℬ).IsProperLaw (fun R e => Sum.elim (B R) (fun _ => 0) e) := by
  refine ⟨fun R e => ?_, fun R => ?_⟩
  · cases e with
    | inl p => exact hB.1 R p
    | inr β => exact le_rfl
  · change ∑ e : G.Production R ⊕ blocksAt G ℬ R, Sum.elim (B R) (fun _ => (0 : ℝ)) e = 1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    exact hB.2 R

/-- The base rows extended by zero have the base mean matrix: a lifted production carries no
mass. -/
theorem meanMatrix_sumElim_zero (B : G.ProdFun) :
    (liftGraph G ℬ).meanMatrix (fun R e => Sum.elim (B R) (fun _ => 0) e) =
      G.meanMatrix B := by
  ext R S
  rw [meanMatrix_apply, meanMatrix_apply]
  change ∑ e : G.Production R ⊕ blocksAt G ℬ R,
    Sum.elim (B R) (fun _ => (0 : ℝ)) e * ((liftGraph G ℬ).mult R e S : ℝ) = _
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    liftGraph_mult_inl]

/-- **The base rows extended by zero are subcritical on the lift** when the base rows are. -/
theorem isSubcriticalLaw_sumElim_zero {B : G.ProdFun} (hB : G.IsSubcriticalLaw B) :
    (liftGraph G ℬ).IsSubcriticalLaw (fun R e => Sum.elim (B R) (fun _ => 0) e) := by
  unfold IsSubcriticalLaw
  rw [meanMatrix_sumElim_zero]
  exact hB

/-- **The block-free embedding carries the base law to the law of the base rows extended by zero**,
at every proper subcritical law of `G`. -/
theorem map_embed_derivationMeasure {B : G.ProdFun} (hB : G.IsProperLaw B)
    (hBsub : G.IsSubcriticalLaw B) (s : V) :
    Measure.map (embed G ℬ (R := s)) (G.derivationMeasure B hB s) =
      (liftGraph G ℬ).derivationMeasure _ (isProperLaw_sumElim_zero G ℬ hB) s := by
  set Q : (liftGraph G ℬ).ProdFun := fun R e => Sum.elim (B R) (fun _ => 0) e with hQdef
  have hQl : ∀ R (p : G.Production R), Q R (Sum.inl p) = B R p := fun _ _ => rfl
  have hQr : ∀ R (β : blocksAt G ℬ R), Q R (Sum.inr β) = 0 := fun _ _ => rfl
  refine Measure.ext_of_singleton fun t => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton t),
    RootConditioning.derivationMeasure_singleton _ (isProperLaw_sumElim_zero G ℬ hB)
      (isSubcriticalLaw_sumElim_zero G ℬ hBsub)]
  by_cases ht : IsBlockFree G ℬ t
  · have hpre : embed G ℬ ⁻¹' {t} = {unfold G ℬ t} := by
      ext ρ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact (unfold_embed G ℬ ρ).symm
      · rintro rfl
        exact embed_unfold_of_isBlockFree G ℬ t ht
    rw [hpre, RootConditioning.derivationMeasure_singleton _ hB hBsub]
    conv_rhs => rw [← embed_unfold_of_isBlockFree G ℬ t ht]
    rw [prob_embed_of_inl G ℬ B Q hQl]
  · have hpre : embed G ℬ ⁻¹' {t} = ∅ := by
      ext ρ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact ht (isBlockFree_embed G ℬ ρ)
    rw [hpre, measure_empty, prob_eq_zero_of_not_isBlockFree G ℬ Q hQr t ht,
      ENNReal.ofReal_zero]

/-! ### The expand map undoes the embedding, and data processing -/

/-- **The expand map undoes the embedding on laws**: `U_*(ι_* ν) = ν` for every law `ν` on the
derivations of `G`, with `U` the expand map and `ι` the block-free embedding. -/
theorem map_unfold_map_embed {R : V} (ν : Measure (G.Derivation R)) :
    Measure.map (unfold G ℬ (R := R)) (Measure.map (embed G ℬ (R := R)) ν) = ν := by
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have h : (unfold G ℬ (R := R)) ∘ (embed G ℬ (R := R)) = id := funext (unfold_embed G ℬ)
  rw [h, Measure.map_id]

/-- **Data processing along the expand map**: for every finite law `ν` on the derivations of `G` and
every finite law `μ` on those of `G[ℬ]`, `KL(ν ‖ U_* μ) ≤ KL(ι_* ν ‖ μ)`, with `U` the expand map
and `ι` the block-free embedding. -/
theorem discDiv_map_unfold_le {R : V} (ν : Measure (G.Derivation R)) [IsFiniteMeasure ν]
    (μ : Measure ((liftGraph G ℬ).Derivation R)) [IsFiniteMeasure μ] :
    InformationTheory.discDiv (fun σ => ν {σ}) (fun σ => Measure.map (unfold G ℬ (R := R)) μ {σ}) ≤
      InformationTheory.discDiv (fun τ => Measure.map (embed G ℬ (R := R)) ν {τ}) (fun τ => μ {τ})
          := by
  have h := InformationTheory.discDiv_map_le (unfold G ℬ (R := R)) (Measure.map (embed G ℬ (R := R))
      ν) μ
  rwa [map_unfold_map_embed] at h

/-- **The embedding of a law vanishes off the block-free derivations.** -/
theorem map_embed_singleton_of_not_isBlockFree {R : V} (ν : Measure (G.Derivation R))
    {τ : (liftGraph G ℬ).Derivation R} (hτ : ¬ IsBlockFree G ℬ τ) :
    Measure.map (embed G ℬ (R := R)) ν {τ} = 0 := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton τ)]
  have hpre : embed G ℬ ⁻¹' {τ} = ∅ := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact hτ (isBlockFree_embed G ℬ ρ)
  rw [hpre, measure_empty]

/-! ### A block that occurs gives a derivation using its production -/

/-- **A block occurring in a derivation gives a derivation of the lift using a lifted
production**: if a member `β` of `ℬ` that is a block occurs in a derivation of `G` from `S`,
some derivation of `G[ℬ]` from `S` is not block-free. -/
theorem exists_not_isBlockFree_of_occursIn {R : V} {β : Fragment G R}
    (hβ : β ∈ blocksAt G ℬ R) :
    ∀ {S : V} {τ : G.Derivation S}, β.OccursIn τ →
      ∃ τ' : (liftGraph G ℬ).Derivation S, ¬ IsBlockFree G ℬ τ' := by
  intro S τ h
  induction h with
  | here hm =>
    obtain ⟨g, -⟩ := Fragment.exists_fill_of_matches hm
    exact ⟨.node (Sum.inr ⟨β, hβ⟩) fun T i => embed G ℬ (g T ((β.holeEquiv T).symm i)),
      not_isBlockFree_inr G ℬ ⟨β, hβ⟩ _⟩
  | child p ch T i _ ih =>
    obtain ⟨τ'', hτ''⟩ := ih
    let chs : ∀ x : (Σ U, Fin (G.mult _ p U)), (liftGraph G ℬ).Derivation x.1 :=
      Function.update (fun x => embed G ℬ (ch x.1 x.2)) ⟨T, i⟩ τ''
    refine ⟨.node (Sum.inl p) fun U j => chs ⟨U, j⟩, fun hfree => hτ'' ?_⟩
    have h := (isBlockFree_inl G ℬ p _).1 hfree T i
    simpa [chs] using h

/-! ### The four statements at an admissible grammar -/

/-- **The base law read on the lift, and data processing along the expand map.** At an admissible
`G` from `s`, a charge `γ` and a share vector `m`, with `P` the pricing output as a law on the
derivations from `s`: the block-free embedding `ι` is a section of the expand map `U`,
`U_*(ι_* P) = P`, and for every finite law `μ` on the derivations of `G[ℬ]`,
`KL(P ‖ U_* μ) ≤ KL(ι_* P ‖ μ)`. -/
theorem lift_dataProcessing (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s)) [IsFiniteMeasure μ] :
    (∀ σ : G.Derivation s, unfold G ℬ (embed G ℬ σ) = σ) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      Measure.map (unfold G ℬ (R := s))
          (Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _ hP s)) =
        G.derivationMeasure _ hP s ∧
      InformationTheory.discDiv (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})
          (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ}) ≤
        InformationTheory.discDiv (fun τ => Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _
            hP s) {τ})
          (fun τ => μ {τ}) := by
  obtain ⟨hP, -, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hPsub s
  exact ⟨unfold_embed G ℬ, hP, map_unfold_map_embed G ℬ _, discDiv_map_unfold_le G ℬ _ μ⟩

/-- **The base law against the priced law of the lift is a finite visit-weighted sum.** At an
admissible `G` from `s`, a charge `γ` and a share vector `m`, with `P` the pricing output as a law
on the derivations from `s` and `ι` the block-free embedding, and at every positive charge `γ'` and
share vector `m'` of `G[ℬ]`: the divergence of `ι_* P` from the priced law of `G[ℬ]` is finite and
is the derivation divergence of the base rows extended by zero from the priced rows of `G[ℬ]`, the
tree-law visitation of the extended rows is the sum of its Neumann series, and the derivation
divergence is the visit-weighted sum of the row divergences. -/
theorem lift_baseLaw_divergence (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (γ' m' : (liftGraph G ℬ).ProdFun)
    (hγ' : (liftGraph G ℬ).IsPositiveCharge γ') (hm' : (liftGraph G ℬ).IsShareVector m') :
    ∃ (hP : G.IsProperLaw (G.chart γ m))
      (hμ : (liftGraph G ℬ).IsProperLaw ((liftGraph G ℬ).chart γ' m')),
      InformationTheory.discDiv
          (fun τ => Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _ hP s) {τ})
          (fun τ => (liftGraph G ℬ).derivationMeasure _ hμ s {τ}) ≠ ⊤ ∧
      InformationTheory.discDiv
          (fun τ => Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _ hP s) {τ})
          (fun τ => (liftGraph G ℬ).derivationMeasure _ hμ s {τ}) =
        ENNReal.ofReal (VisitKL.treeDivergence (liftGraph G ℬ) s
          (fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e)
          ((liftGraph G ℬ).chart γ' m')) ∧
      HasSum (fun k : ℕ => Matrix.mulVec (Matrix.transpose ((liftGraph G ℬ).meanMatrix
          (fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e)) ^ k) (Pi.single s 1 : V → ℝ))
        ((liftGraph G ℬ).treeLawVisitation
          (fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e) s) ∧
      VisitKL.treeDivergence (liftGraph G ℬ) s
          (fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e)
          ((liftGraph G ℬ).chart γ' m') =
        ∑ R, (liftGraph G ℬ).treeLawVisitation
            (fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e) s R *
          VisitKL.rowKL (liftGraph G ℬ)
            (fun R e => Sum.elim (G.chart γ m R) (fun _ => 0) e)
            ((liftGraph G ℬ).chart γ' m') R := by
  obtain ⟨hP, -, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨-, hprod⟩ := liftGraph_isPreconditioned_productive G ℬ
    hadm.preconditioned hadm.productive
  obtain ⟨hM, hMpos, hMsub⟩ := ChargedChartBijection.chart_mem hprod hγ' hm'
  have hQ := isProperLaw_sumElim_zero G ℬ hP
  have hQsub := isSubcriticalLaw_sumElim_zero G ℬ hPsub
  obtain ⟨heq, hfin⟩ := discDiv_derivationMeasure_eq_ofReal hQ hQsub hM hMpos hMsub s
  rw [← map_embed_derivationMeasure G ℬ hP hPsub s] at heq hfin
  exact ⟨hP, hM, hfin, heq, hasSum_treeLawVisitation hQ hQsub s,
    treeDivergence_eq_sum_treeLawVisitation hQ hQsub hMpos s⟩

/-- **The chain-rule gap of data processing along the expand map.** At an admissible `G` from `s`, a
charge `γ` and a share vector `m`, with `P` the pricing output as a law on the derivations from `s`,
`U` the expand map and `ι` the block-free embedding, and for every finite law `μ` on the derivations
of `G[ℬ]` charging every derivation: `KL(ι_* P ‖ μ) = KL(P ‖ U_* μ) + E_P[−ln μ(ι σ | U = σ)]` in
`[0, ∞]`. When `ℬ` is a nonempty set of blocks of derivations of `G` from `s`, the gap is positive,
and the inequality is strict wherever `KL(ι_* P ‖ μ)` is finite. -/
theorem lift_dataProcessing_gap (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (μ : Measure ((liftGraph G ℬ).Derivation s)) [IsFiniteMeasure μ]
    (hμ : ∀ τ, μ {τ} ≠ 0) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      InformationTheory.discDiv
          (fun τ => Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _ hP s) {τ})
          (fun τ => μ {τ}) =
        InformationTheory.discDiv (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})
            (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ}) +
          ∑' σ : G.Derivation s, G.derivationMeasure (G.chart γ m) hP s {σ} *
            ENNReal.ofReal (-Real.log ((μ {embed G ℬ σ}).toReal /
              (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal)) ∧
      (IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) → ℬ.Nonempty →
        0 < ∑' σ : G.Derivation s, G.derivationMeasure (G.chart γ m) hP s {σ} *
            ENNReal.ofReal (-Real.log ((μ {embed G ℬ σ}).toReal /
              (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal)) ∧
        (InformationTheory.discDiv
            (fun τ => Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _ hP s) {τ})
            (fun τ => μ {τ}) ≠ ⊤ →
          InformationTheory.discDiv (fun σ => G.derivationMeasure (G.chart γ m) hP s {σ})
              (fun σ => Measure.map (unfold G ℬ (R := s)) μ {σ}) <
            InformationTheory.discDiv
              (fun τ => Measure.map (embed G ℬ (R := s))
                (G.derivationMeasure _ hP s) {τ})
              (fun τ => μ {τ}))) := by
  obtain ⟨hP, hPpos, hPsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hPsub s
  have hid := InformationTheory.discDiv_map_section (unfold_embed G ℬ) (G.derivationMeasure _ hP s)
      μ hμ
  refine ⟨hP, hid, fun hblocks hne => ?_⟩
  have hgap : 0 < ∑' σ : G.Derivation s, G.derivationMeasure (G.chart γ m) hP s {σ} *
      ENNReal.ofReal (-Real.log ((μ {embed G ℬ σ}).toReal /
        (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal)) := by
    obtain ⟨⟨R, β⟩, hβ⟩ := hne
    obtain ⟨hblk, τ₀, -, hocc⟩ := hblocks _ hβ
    have hmem : β ∈ blocksAt G ℬ R := (mem_blocksAt G).2 ⟨hβ, hblk⟩
    obtain ⟨τ', hτ'⟩ := exists_not_isBlockFree_of_occursIn G ℬ hmem hocc
    set σ := unfold G ℬ τ' with hσ
    have hne' : embed G ℬ σ ≠ τ' := fun h => hτ' (h ▸ isBlockFree_embed G ℬ σ)
    have hge : μ {embed G ℬ σ} + μ {τ'} ≤ Measure.map (unfold G ℬ (R := s)) μ {σ} := by
      classical
      rw [InformationTheory.map_singleton_eq_coverSum]
      unfold InformationTheory.coverSum
      have h := ENNReal.sum_le_tsum (f := fun x : {x // unfold G ℬ x = σ} => μ {x.1})
        ({(⟨embed G ℬ σ, unfold_embed G ℬ σ⟩ : {x // unfold G ℬ x = σ}), ⟨τ', rfl⟩} :
          Finset {x // unfold G ℬ x = σ})
      rwa [Finset.sum_pair fun h => hne' (congrArg Subtype.val h)] at h
    have hMfin : Measure.map (unfold G ℬ (R := s)) μ {σ} ≠ ⊤ := measure_ne_top _ _
    have hm0 : 0 < (μ {embed G ℬ σ}).toReal :=
      ENNReal.toReal_pos (hμ _) (measure_ne_top μ _)
    have hr0 : 0 < (μ {τ'}).toReal := ENNReal.toReal_pos (hμ _) (measure_ne_top μ _)
    have hle : (μ {embed G ℬ σ}).toReal + (μ {τ'}).toReal ≤
        (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono hMfin hge
    have hM0 : 0 < (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal := by linarith
    have hlt : (μ {embed G ℬ σ}).toReal / (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal < 1 :=
      (div_lt_one hM0).2 (by linarith)
    have hlog : 0 < -Real.log ((μ {embed G ℬ σ}).toReal /
        (Measure.map (unfold G ℬ (R := s)) μ {σ}).toReal) :=
      neg_pos.2 (Real.log_neg (div_pos hm0 hM0) hlt)
    have hPσ : 0 < G.derivationMeasure (G.chart γ m) hP s {σ} := by
      rw [RootConditioning.derivationMeasure_singleton G hP hPsub, ENNReal.ofReal_pos]
      exact RootConditioning.prob_pos hPpos σ
    exact lt_of_lt_of_le (ENNReal.mul_pos hPσ.ne' (ENNReal.ofReal_pos.2 hlog).ne')
      (ENNReal.le_tsum σ)
  refine ⟨hgap, fun hfin => ?_⟩
  rw [hid] at hfin ⊢
  exact ENNReal.lt_add_right (ENNReal.add_ne_top.1 hfin).1 hgap.ne'

/-- **The reverse direction is infinite once a lifted production is used.** At an admissible `G`
from `s`, a charge `γ` and a share vector `m`, with `P` the pricing output as a law on the
derivations from `s` and `ι` the block-free embedding, for every finite law `μ` on the derivations
of `G[ℬ]` charging a derivation that is not block-free, `KL(μ ‖ ι_* P) = ⊤`. -/
theorem lift_reverse_divergence_eq_top (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (μ : Measure ((liftGraph G ℬ).Derivation s)) [IsFiniteMeasure μ] :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∃ τ, μ {τ} ≠ 0 ∧ ¬ IsBlockFree G ℬ τ) →
        InformationTheory.discDiv (fun τ => μ {τ})
          (fun τ => Measure.map (embed G ℬ (R := s)) (G.derivationMeasure _ hP s) {τ}) =
          ⊤ := by
  obtain ⟨hP, -, -⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  refine ⟨hP, fun ⟨τ, hτ, hfree⟩ => ?_⟩
  exact InformationTheory.discDiv_eq_top_of_ne_zero_of_eq_zero _ _ τ hτ (measure_ne_top μ _)
    (map_embed_singleton_of_not_isBlockFree G ℬ _ hfree)

end BlockLift

end PricedGrammars
