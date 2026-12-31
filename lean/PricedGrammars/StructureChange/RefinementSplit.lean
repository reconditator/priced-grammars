/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.Refinement
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.RefinementForgetting

/-!
# A split loses no fit

Let `G'` refine `G` (`GrammarCoarsening.Refinement`) and let `m` be a gated closed share vector of
`G` on either arm, with re-priced output `P_{γ,m}`. The *uniform refinement* of `P_{γ,m}` gives
each fine production over `p` at a copy `R'` the mass `P_{γ,m}(p | R) / k`, `k` the number of
productions of `R'` over `p`. This file proves that it is the re-priced output of exactly one
gated closed share vector `m♯` of `G'` at every admissible charge of `G'`, on either arm (the
*refined shares*), that the law at `m♯` gives every fibre observation the mass the law at `m`
gives the observation, and hence that `m` is fed by data exactly when `m♯` is fed by the fibre
data, with equal fits; the best fit over the share vectors of `G'` is at least that over `G`, and
EM on `G'` from the refined shares never falls below the fit of `m`. At the charge carried along
forgetting the refined shares read `m_p·n_{R'}/(n_R·k_{R'}(p))` (`Coarsening.tiedShareLift`; on the
full arm, along any coarsening with onto production maps).

## Main results

* `Refinement.arm_repricedMeasure_preimage_eq`, `Refinement.isFed_iff_and_emLikelihood_eq` — at an
  admissible `G`, for any closed share vector of `G'` whose output is the uniform refinement of
  `P_{γ,m}` (gated closed for the second): preimages under forgetting carry the masses of `m`'s law,
  fed together, equal fits.
* `Refinement.refinedShares_theory` — the whole of the split at admissible `G` and `G'`: the uniform
  refinement is proper, positive exactly over the support of `m`, subcritical, and the output of a
  unique gated closed share vector of `G'` (a share vector when `m` is), with equal masses of fibre
  observations, fed together, equal fits.
* `Refinement.sSup_arm_emLikelihood_le` — the best fit over share vectors does not fall under a
  split (admissible grammars, either arm on each).
* `Refinement.le_arm_emLikelihood_emIterate` — every EM iterate on `G'` from refined shares of a fed
  `m`, with a share-vector base, has fit at least that of `m` (admissible grammars, either arm on
  each).
* `Coarsening.isGatedClosedShare_tiedShareLift`, `Coarsening.repricedOutput_tiedShareLift` — along
  onto production maps the refined shares at the carried charge of a gated closed share vector are
  gated closed, and at the carried charge they price (full arm) to the uniform refinement of the
  output; with `Coarsening.tiedShareLift_pos_iff`, `Coarsening.tiedShareLift_nonneg`,
  `Coarsening.isShareNormalized_tiedShareLift`, `Coarsening.isKeptSet_supportMask_tiedShareLift`,
  `Coarsening.isProductive_maskSub_tiedShareLift`.

## Modeling decisions

* **Shares are refined, laws are measured.** The refined shares are obtained from the uniform
  refinement by the chart bijection on the support mask (existence) and the identifiability of a
  gated closed share vector by its output (uniqueness:
  `Skeleton.eq_of_cutIf_repricedOutput_eq`, in `ShareIdentifiability`); no row is
  installed. The uniform refinement names a target law; the share vector `m♯` is what is carried.
* **Either arm on each grammar.** The two flags `cut`, `cut'` choose the priced skeletons of `G`
  and `G'` independently; statements on the flag read the library's `bif`/`if` forms of the law,
  the fit and the fed set.
* **Fibre observations** are preimages under forgetting (`Refinement.fiberObservation`), with the
  same provenance weights (`Refinement.fiberData`).

## Scope

Admissibility of `G` (for the pricing of `m`) and of `G'` (for the existence and uniqueness of the
refined shares) are hypotheses where used. The closed form of the refined shares
(`GrammarCoarsening.Coarsening.tiedShareLift`: each copy takes its original's shares, spread evenly
over the fibre and rescaled to the copy's production count) is proved on the full arm only, at the
charge carried along the coarsening; on the cut arm it is not claimed here for a general refinement.
The comparison of best fits is between the suprema over share vectors (strictly positive), not over
closed share vectors.

## Tags

refinement, split, refined shares, uniform refinement, fit, EM
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace GrammarCoarsening.Refinement

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- **The refined shares measure what the shares measure**: if a closed share vector of the
refinement has as re-priced output the uniform refinement of the re-priced output of a gated
closed share vector `m` of `G` (either arm on each grammar, `G` admissible), the law at it gives
every preimage under forgetting the mass the law at `m` gives the set. -/
theorem arm_repricedMeasure_preimage_eq (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (γ' : G'.ProdFun) (cut cut' : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) {msharp : G'.ProdFun}
    (hout : (G'.cutIf cut').repricedOutput γ' msharp =
      r.spreadRows ((G.cutIf cut).repricedOutput γ m)) (A : Set (G.Derivation s)) :
    (bif cut' then G'.cutRepricedMeasure γ' msharp s' else G'.repricedMeasure γ' msharp s')
        (r.forgetDerivation ⁻¹' A) =
      (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) A := by
  obtain ⟨-, -, hQ, -, hsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm
  obtain ⟨hP', hsub', hagree, hforget⟩ := r.spreadRows_theory hQ hsub
  rw [arm_repricedMeasure_eq_rowsMeasure, arm_repricedMeasure_eq_rowsMeasure, hout,
    ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    (r.forgetRows_law hP' hsub' hagree).2.2.1, hforget]

/-- **Fed together, equal fits**: if a gated closed share vector of the refinement has as re-priced
output the uniform refinement of the re-priced output of a gated closed share vector `m` of `G`
(either arm on each grammar, `G` admissible), `m` is fed by data exactly when that share vector is
fed by the fibre data, and the two fits are equal. -/
theorem isFed_iff_and_emLikelihood_eq (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (γ' : G'.ProdFun) (cut cut' : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) {msharp : G'.ProdFun}
    (hmsharp : (G'.cutIf cut').IsGatedClosedShare msharp)
    (hout : (G'.cutIf cut').repricedOutput γ' msharp =
      r.spreadRows ((G.cutIf cut).repricedOutput γ m)) (d : G.ObservationData s) :
    ((if cut = true then G.IsCutFed γ d m else G.IsFed γ d m) ↔
      if cut' = true then G'.IsCutFed γ' (r.fiberData d) msharp
        else G'.IsFed γ' (r.fiberData d) msharp) ∧
    (bif cut' then G'.cutEmLikelihood γ' (r.fiberData d) msharp
        else G'.emLikelihood γ' (r.fiberData d) msharp) =
      (bif cut then G.cutEmLikelihood γ d m else G.emLikelihood γ d m) := by
  have hmass : ∀ i, G'.rowsMeasure ((G'.cutIf cut').repricedOutput γ' msharp) s'
      ((r.fiberData d).obs i).carrier =
        G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s (d.obs i).carrier := fun i => by
    have h := r.arm_repricedMeasure_preimage_eq hadm γ' cut cut' hm hout (d.obs i).carrier
    rwa [arm_repricedMeasure_eq_rowsMeasure, arm_repricedMeasure_eq_rowsMeasure] at h
  refine ⟨?_, ?_⟩
  · rw [isFed_arm_iff, isFed_arm_iff]
    exact ⟨fun h => ⟨hmsharp, fun i => (hmass i).symm ▸ h.2 i⟩,
      fun h => ⟨hm, fun i => hmass i ▸ h.2 i⟩⟩
  · rw [arm_emLikelihood_eq_observationLikelihood, arm_emLikelihood_eq_observationLikelihood,
      ObservationData.observationLikelihood_eq, ObservationData.observationLikelihood_eq]
    exact Finset.prod_congr rfl fun i _ => by rw [hmass i]; rfl

/-- **A split loses no fit.** For a gated closed share vector `m` of `G` (either arm, `G`
admissible), the uniform refinement of its re-priced output is proper, positive exactly over the
support of `m`, and subcritical; at every admissible charge of the refinement, on either arm,
exactly one gated closed share vector `msharp` has it as re-priced output (a share vector when
`m` is); the law at `msharp` gives every fibre observation the mass the law at `m` gives the
observation; and `m` is fed by data exactly when `msharp` is fed by the fibre data, with equal
fits. -/
theorem refinedShares_theory (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m) :
    G'.IsProperLaw (r.spreadRows ((G.cutIf cut).repricedOutput γ m)) ∧
    (∀ (R' : V') (p' : G'.Production R'),
      0 < r.spreadRows ((G.cutIf cut).repricedOutput γ m) R' p' ↔
        0 < m (r.vmap R') (r.emap R' p')) ∧
    G'.IsSubcriticalLaw (r.spreadRows ((G.cutIf cut).repricedOutput γ m)) ∧
    ∃ msharp : G'.ProdFun, (G'.cutIf cut').IsGatedClosedShare msharp ∧
      (G'.cutIf cut').repricedOutput γ' msharp =
        r.spreadRows ((G.cutIf cut).repricedOutput γ m) ∧
      (∀ m'' : G'.ProdFun, (G'.cutIf cut').IsGatedClosedShare m'' →
        (G'.cutIf cut').repricedOutput γ' m'' = r.spreadRows ((G.cutIf cut).repricedOutput γ m) →
        m'' = msharp) ∧
      (G.IsShareVector m → G'.IsShareVector msharp) ∧
      (∀ O : G.PartialObservation s,
        (bif cut' then G'.cutRepricedMeasure γ' msharp s' else G'.repricedMeasure γ' msharp s')
            (r.fiberObservation O).carrier =
          (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) O.carrier) ∧
      ∀ d : G.ObservationData s,
        ((if cut = true then G.IsCutFed γ d m else G.IsFed γ d m) ↔
          if cut' = true then G'.IsCutFed γ' (r.fiberData d) msharp
            else G'.IsFed γ' (r.fiberData d) msharp) ∧
        (bif cut' then G'.cutEmLikelihood γ' (r.fiberData d) msharp
            else G'.emLikelihood γ' (r.fiberData d) msharp) =
          (bif cut then G.cutEmLikelihood γ d m else G.emLikelihood γ d m) := by
  obtain ⟨-, -, hQ, -, hsub⟩ := G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm
  obtain ⟨hP', hsub', -, -⟩ := r.spreadRows_theory hQ hsub
  have hpos : ∀ (R' : V') (p' : G'.Production R'),
      0 < r.spreadRows ((G.cutIf cut).repricedOutput γ m) R' p' ↔
        0 < m (r.vmap R') (r.emap R' p') := fun R' p' =>
    (r.spreadRows_pos_iff _ R' p').trans (cutIf_repricedOutput_pos_iff hadm cut hm _ _)
  obtain ⟨msharp, hms, hout⟩ :=
    (exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff hadm' cut' hP').2 hsub'
  refine ⟨hP', hpos, hsub', msharp, hms, hout, fun m'' hm'' h =>
    eq_of_cutIf_repricedOutput_eq hadm' cut' hm'' hms (h.trans hout.symm), fun hsv => ?_,
    fun O => r.arm_repricedMeasure_preimage_eq hadm γ' cut cut' hm hout O.carrier,
    r.isFed_iff_and_emLikelihood_eq hadm γ' cut cut' hm hms hout⟩
  refine ⟨fun R' p' => (cutIf_repricedOutput_pos_iff hadm' cut' hms R' p').1 ?_, hms.share⟩
  rw [hout]
  exact (hpos R' p').2 (hsv.1 _ _)

/-- **EM on the refinement never falls below the fit of the coarse shares**: from refined shares of
a fed `m` (any gated closed share vector of the refinement whose re-priced output is the uniform
refinement of `m`'s), every EM iterate on the refinement on the fibre data has fit at least the fit
of `m`, on either arm of each grammar, at admissible grammars, with a share vector of the refinement
as base shares. -/
theorem le_arm_emLikelihood_emIterate (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) {m0' : G'.ProdFun} (hm0' : G'.IsShareVector m0') (d : G.ObservationData s)
    {m : G.ProdFun} (hfed : if cut = true then G.IsCutFed γ d m else G.IsFed γ d m)
    {msharp : G'.ProdFun} (hmsharp : (G'.cutIf cut').IsGatedClosedShare msharp)
    (hout : (G'.cutIf cut').repricedOutput γ' msharp =
      r.spreadRows ((G.cutIf cut).repricedOutput γ m)) (k : ℕ) :
    (bif cut then G.cutEmLikelihood γ d m else G.emLikelihood γ d m) ≤
      (bif cut' then G'.cutEmLikelihood γ' (r.fiberData d)
          (bif cut' then G'.cutEmIterate γ' m0' (r.fiberData d) msharp k
            else G'.emIterate γ' m0' (r.fiberData d) msharp k)
        else G'.emLikelihood γ' (r.fiberData d)
          (bif cut' then G'.cutEmIterate γ' m0' (r.fiberData d) msharp k
            else G'.emIterate γ' m0' (r.fiberData d) msharp k)) := by
  have hm := ((isFed_arm_iff G cut γ d m).1 hfed).1
  obtain ⟨hfedeq, hfit⟩ := r.isFed_iff_and_emLikelihood_eq hadm γ' cut cut' hm hmsharp hout d
  have hmono := monotone_arm_emLikelihood_emIterate G' s' γ' hadm' cut' m0' hm0' (r.fiberData d)
    (hfedeq.1 hfed) (Nat.zero_le k)
  have h0 : (bif cut' then G'.cutEmIterate γ' m0' (r.fiberData d) msharp 0
      else G'.emIterate γ' m0' (r.fiberData d) msharp 0) = msharp := by
    cases cut' <;> rfl
  simp only [h0] at hmono
  exact hfit.symm.le.trans hmono

/-- **The best fits**: the supremum of the fit over the share vectors of the refinement on the
fibre data is at least the supremum of the fit over the share vectors of `G` on the data, on
either arm of each grammar, at admissible grammars and any charges. -/
theorem sSup_arm_emLikelihood_le (r : Refinement G' s' G s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ' : G'.ProdFun} (hadm' : G'.IsAdmissibleGrammar s' γ')
    (cut cut' : Bool) (d : G.ObservationData s) :
    sSup ((fun m => bif cut then G.cutEmLikelihood γ d m else G.emLikelihood γ d m) ''
        {m : G.ProdFun | G.IsShareVector m}) ≤
      sSup ((fun m => bif cut' then G'.cutEmLikelihood γ' (r.fiberData d) m
          else G'.emLikelihood γ' (r.fiberData d) m) '' {m : G'.ProdFun | G'.IsShareVector m}) := by
  refine csSup_le_csSup ⟨1, ?_⟩ ⟨_, G.equalShares, isShareVector_equalShares, rfl⟩ ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact arm_emLikelihood_le_one G' s' γ' hadm' cut' _ (isFed_arm_of_isShareVector G' hadm' cut'
      _ hm)
  · rintro _ ⟨m, hm, rfl⟩
    have hgc := ((isFed_arm_iff G cut γ d m).1 (isFed_arm_of_isShareVector G hadm cut d hm)).1
    obtain ⟨-, -, -, msharp, -, -, -, hsv, -, hfit⟩ :=
      r.refinedShares_theory hadm hadm' cut cut' hgc
    exact ⟨msharp, hsv hm, (hfit d).2⟩

end GrammarCoarsening.Refinement

namespace GrammarCoarsening.Coarsening

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- The refined shares at the carried charge are positive exactly over the positive shares. -/
theorem tiedShareLift_pos_iff (c : Coarsening G' G) (m : G.ProdFun) (R' : V')
    (p' : G'.Production R') : 0 < c.tiedShareLift m R' p' ↔ 0 < m (c.vmap R') (c.emap R' p') := by
  rw [tiedShareLift_apply]
  have hn' : (0 : ℝ) < G'.n R' := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨p'⟩
  have hn : (0 : ℝ) < G.n (c.vmap R') := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨c.emap R' p'⟩
  have hk : (0 : ℝ) < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} := by
    have : 0 < Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨p', rfl⟩⟩, inferInstance⟩
    exact_mod_cast this
  rw [div_pos_iff_of_pos_right (mul_pos hn hk), mul_pos_iff_of_pos_right hn']

/-- The refined shares at the carried charge of nonnegative shares are nonnegative. -/
theorem tiedShareLift_nonneg (c : Coarsening G' G) {m : G.ProdFun}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (R' : V') (p' : G'.Production R') :
    0 ≤ c.tiedShareLift m R' p' := by
  rw [tiedShareLift_apply]
  exact div_nonneg (mul_nonneg (hm _ _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Along onto production maps the refined shares at the carried charge of normalised shares are
normalised. -/
theorem isShareNormalized_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {m : G.ProdFun}
    (hm : G.IsShareNormalized m) : G'.IsShareNormalized (c.tiedShareLift m) := by
  intro R'
  have h := c.sum_tiedShareLift_mul (hsurj R') m (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  rw [hm _]
  have hn : (G.n (c.vmap R') : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero _
  field_simp

/-- Along onto production maps, where the support of the shares keeps a production at every rule,
so does the support of the refined shares at the carried charge. -/
theorem isKeptSet_supportMask_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {m : G.ProdFun}
    (hA : G.IsKeptSet (G.supportMask m)) : G'.IsKeptSet (G'.supportMask (c.tiedShareLift m)) := by
  intro R'
  obtain ⟨p, hp⟩ := hA (c.vmap R')
  obtain ⟨p', rfl⟩ := hsurj R' p
  refine ⟨p', ?_⟩
  simp only [supportMask, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact (c.tiedShareLift_pos_iff m R' p').2 hp

/-- Along onto production maps, where the support of the shares keeps a production at every rule,
every copy of a rule that derives through positive shares derives through positive refined shares at
the carried charge. -/
theorem isProductive_maskSub_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (m : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask m)) {R : V}
    (h : (G.maskSub (G.supportOf m hA)).IsProductive R) :
    ∀ R' : V', c.vmap R' = R →
      (G'.maskSub (G'.supportOf (c.tiedShareLift m)
        (c.isKeptSet_supportMask_tiedShareLift hsurj hA))).IsProductive R' := by
  induction h with
  | @step R p hch ih =>
    intro R' hR'
    subst hR'
    obtain ⟨p', hp'⟩ := hsurj R' p.1
    have hmem : p' ∈ G'.supportMask (c.tiedShareLift m) R' := by
      have hp := p.2
      simp only [coe_supportOf, supportMask, Finset.mem_filter, Finset.mem_univ, true_and]
        at hp ⊢
      rw [c.tiedShareLift_pos_iff m R' p', hp']
      exact hp
    refine IsProductive.step ⟨p', hmem⟩ fun S' hS' => ?_
    have hS'' : G'.mult R' p' S' ≠ 0 := hS'
    let x := (c.ref R' p').symm ⟨S', ⟨0, Nat.pos_of_ne_zero hS''⟩⟩
    have hx : c.vmap S' = x.1 := by
      have h := c.ref_fst R' p' x
      simp only [x, Equiv.apply_symm_apply] at h
      exact h
    have hxm : G.mult (c.vmap R') p.1 x.1 ≠ 0 := by
      rw [← hp']
      exact Nat.pos_iff_ne_zero.mp (Fin.pos x.2)
    exact ih x.1 hxm S' hx

/-- **The refined shares at the carried charge of a gated closed share vector are gated closed**,
along onto production maps. -/
theorem isGatedClosedShare_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {m : G.ProdFun}
    (hm : G.IsGatedClosedShare m) : G'.IsGatedClosedShare (c.tiedShareLift m) :=
  ⟨c.tiedShareLift_nonneg hm.nonneg, c.isShareNormalized_tiedShareLift hsurj hm.share,
    fun R' => c.isProductive_maskSub_tiedShareLift hsurj m hm.share.isKeptSet_supportMask
      (hm.productive (c.vmap R')) R' rfl⟩

/-- **The refined shares at the carried charge price to the uniform refinement**: along onto
production maps, at the charge carried along the coarsening and the refined shares of any
shares, the re-priced output of the fine grammar is the uniform refinement of the re-priced output
of the shares. -/
theorem repricedOutput_tiedShareLift (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (γ : G.ProdFun) {m : G.ProdFun} :
    G'.repricedOutput (c.pullProdFun γ) (c.tiedShareLift m) =
      c.spreadRows (G.repricedOutput γ m) := by
  rw [repricedOutput_eq, repricedOutput_eq, c.spreadRows_chart hsurj]

end GrammarCoarsening.Coarsening

end PricedGrammars
