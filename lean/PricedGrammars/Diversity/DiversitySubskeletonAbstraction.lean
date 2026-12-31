/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Classical.NonnegMatrix.PrincipalBlockPowers
import PricedGrammars.DerivationLaw.Collision.DiversityLadderRows
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.ChargedLocality
import PricedGrammars.Pricing.ConditionedKeptLaw
import PricedGrammars.StructureChange.UnionComposeAdmissibility

/-!
# A sub-skeleton entered at one rule is seen through one positive real; a mask confined below one
  rule keeps the Diversity base outside

Two productive skeletons `G`, `G'` on the same rules agree outside a set `D` of rules closed under
references in both, through an equivalence of production sets at every rule outside `D` that
preserves multiplicities. Productions of rules outside `D` reference `D` only at one rule `R₀`. This
module shows that everything the Diversity pricing computes at the rules outside `D` depends on `D`
only through the export at `R₀`: when the two Diversity export vectors agree at `R₀`, they agree at
every rule outside `D`, and so do the Diversity charges, from-zero solve and rows, at equal shares
and at every pair of share vectors agreeing outside `D`.

It then applies this to masks. A mask `A` is a kept set: it keeps a nonempty set of productions at
every rule (`Skeleton.KeptSet`); the new base is the Diversity base of the masked skeleton
preconditioned at the start `s`. Let `G` be productive, and let every rule the start reaches in the
masked skeleton be productive there. Suppose the mask is confined to a set `D` of rules closed under
references (every production of a rule outside `D` is kept), which the rules outside `D` enter only
at one rule `X ∈ D`, and suppose the mask keeps the export of `X`: when the start still reaches `X`
in the masked skeleton, the Diversity export vector of the new base at `X` is that of `G`. Then at
every rule outside `D` that the start reaches in the masked skeleton, the Diversity export vector,
the solved charge, the Diversity charges and the rows of the new base are those of `G`.

## Main results

The sub-skeleton abstraction:

* `Skeleton.cutGraph_chargedLfp_congr_outside` — the from-zero solves of the two
  cut skeletons agree outside `D`, at charges and shares agreeing outside `D`.
* `Skeleton.diversityPricing_congr_outside` — at export vectors agreeing outside `D` and at `R₀`,
  and shares agreeing outside `D`, the charges, the Diversity from-zero solve and the Diversity
  rows agree outside `D`.
* `Skeleton.logDiversity_congr_outside` — the diversity ledgers of two subcritical assignments
  agreeing outside `D`, the one on `G` nonnegative, agree outside `D` as soon as they agree at `R₀`.
* `Skeleton.diversityExportVector_congr_outside` — for productive skeletons, the
  Diversity export vectors agree outside `D` as soon as they agree at `R₀`.
* `Skeleton.diversity_subskeleton_abstraction` — for productive skeletons whose Diversity export
  vectors agree at `R₀`, the Diversity export vectors, and the solved charges, charges and rows of
  the Diversity bases, agree outside `D`, and so do the Diversity rows at the Diversity export
  vector and any shares agreeing outside `D`.

The confined mask:

* `Skeleton.diversityBase_maskSub_precondition_confined` — for a productive `G`, a
  kept set passing the gate (every masked-reached rule productive in the masked skeleton, the kept
  set keeping a production at every rule), confined to such a `D` and
  keeping the export of `X`, leaves the Diversity export vector, the solved charge, the charges
  and the rows of the new base equal to those of `G` at every masked-reached rule outside `D`.

## Modeling decisions

* **Pricing coordinates only.** The objects compared are charges, the from-zero solve, the
  production charges at it and the pricing outputs of the cut skeletons; the Diversity export vector
  is the diversity of those outputs.
* **Gluing and uniqueness for the Diversity export vector.** The Diversity export vector of `G`
  outside `D`, glued to the Diversity export vector of `G'` on `D`, is shown to be a Diversity
  export vector of `G'`; uniqueness of Diversity export vectors then identifies it with the
  Diversity export vector of `G'`.
* **The ledger outside `D` is a closed linear system.** On the rules outside `D`, the diversity
  ledger reads `D` only through `R₀`; the block of the mean matrix off `D` is the same matrix for
  both skeletons, and its Neumann solve identifies the two ledgers.
* **The new base** is the Diversity base of `(G.maskSub A).precondition s`; a rule of it is a rule
  of `V` the start reaches in the masked skeleton, and a kept production `p ∈ A T` is the
  production `⟨p, hp⟩` of it.
* **A hybrid mask on the full rule set.** The masked skeleton itself need not be productive at the
  rules the start no longer reaches, so the comparison with `G` runs through the hybrid mask that
  keeps `A` on the masked reach and every production elsewhere. It is productive; it agrees with `G`
  outside `D`, so the sub-skeleton abstraction compares it with `G` there; and from every
  masked-reached rule it agrees with the masked skeleton, hence with the new base
  (`Skeleton.preconditionAgreement`, `Skeleton.ReachAgreement.diversityBase_transport`). The
  agreement of masked skeletons and the facts about masked reach (`Skeleton.maskSubAgreement`,
  `Skeleton.maskSub_reach_iff_of_agree`, `Skeleton.maskSub_reach_mem_of_closed`,
  `Skeleton.maskSub_reach_entry_of_mem`) are `ConditionedKeptLaw`'s, used here; the last three read
  reach along the kept productions in `G`, which is reach in the masked skeleton
  (`Skeleton.mem_reachSet_maskSub_iff_usedReaches`).
* **The export at `X` when the start no longer reaches `X`.** Then, from a start outside `D`, the
  masked reach avoids `D`, the hybrid mask keeps every production, and its export vector is that of
  `G` by relabelling (`Skeleton.diversityBase_relabel`).

## Scope

The two skeletons of the abstraction share their type of rules; the replacement of `D` is stated as
agreement outside `D`, not as a substitution operator. Productive skeletons on both
sides are assumed for the statements about the Diversity export vector. For the confined mask, `G`
is productive and the mask is a kept set passing the gate; the surcharges, the
recursion shape and the components are arbitrary. Nothing is claimed at the rules of `D`, nor at
rules the start does not reach in the masked skeleton. The export hypothesis at `X` is assumed,
not derived: whether a given mask keeps it is not decided here.

## Tags

diversity, abstraction, sub-skeleton, export vector, locality, cut skeleton, mask, preconditioning
-/

@[expose] public section
section SubskeletonAbstraction

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The cut solve outside the sub-skeleton -/

/-- **The cut solves agree outside a reference-closed set.** Two skeletons agreeing outside `D`
(closed under references in both) through multiplicity-preserving equivalences of production
sets, at charges and shares agreeing outside `D`, have the same from-zero solve of their cut
skeletons at every rule outside `D`. -/
theorem cutGraph_chargedLfp_congr_outside (G G' : Skeleton V) {D : Finset V}
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hclosed' : ∀ T ∈ D, ∀ (p : G'.Production T) (S : V), G'.mult T p S ≠ 0 → S ∈ D)
    (e : ∀ T, T ∉ D → (G.Production T ≃ G'.Production T))
    (he : ∀ T (h : T ∉ D) (p : G.Production T) (S : V), G'.mult T (e T h p) S = G.mult T p S)
    {γ m : G.ProdFun} {γ' m' : G'.ProdFun}
    (hγ : ∀ T (h : T ∉ D) (p : G.Production T), γ' T (e T h p) = γ T p)
    (hm : ∀ T (h : T ∉ D) (p : G.Production T), m' T (e T h p) = m T p) {T : V} (hT : T ∉ D) :
    (Condensation.cutGraph G').chargedLfp γ' m' T =
      (Condensation.cutGraph G).chargedLfp γ m T := by
  have hm' : ∀ (R : V) (h : R ∉ D) (p : G'.Production R) (S : V),
      G'.mult R p S = G.mult R ((e R h).symm p) S := fun R h p S => by
    rw [← he R h, Equiv.apply_symm_apply]
  have hcomp : ∀ S : V, S ∉ D → Condensation.component G' S = Condensation.component G S := fun S hS
      =>
    Condensation.component_congr_outside G G' (fun R h => (e R h).symm) hm' hclosed hclosed' hS
  have key : ∀ k : ℕ, ∀ R : V, R ∉ D →
      ((Condensation.cutGraph G').chargedPhiAtShares γ' m')^[k] 0 R =
        ((Condensation.cutGraph G).chargedPhiAtShares γ m)^[k] 0 R := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro R hR
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hn : (Condensation.cutGraph G').n R = (Condensation.cutGraph G).n R :=
        Fintype.card_congr (e R hR).symm
      have hsum : ∑ p : G'.Production R, m' R p *
            ((Condensation.cutGraph G').prodCharge γ'
              (((Condensation.cutGraph G').chargedPhiAtShares γ' m')^[k] 0) p)⁻¹ =
          ∑ p : G.Production R, m R p *
            ((Condensation.cutGraph G).prodCharge γ
              (((Condensation.cutGraph G).chargedPhiAtShares γ m)^[k] 0) p)⁻¹ := by
        refine (Fintype.sum_equiv (e R hR) _ _ fun p => ?_).symm
        rw [Condensation.prodCharge_cut_eq, Condensation.prodCharge_cut_eq, hm R hR p, hγ R hR p,
          hcomp R hR]
        refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun S hS => ?_)))
        rw [he R hR p S, ih S (Condensation.not_mem_of_mem_component G hclosed hR hS)]
      change ((Condensation.cutGraph G').n R : ℝ) / ∑ p : G'.Production R, m' R p *
            ((Condensation.cutGraph G').prodCharge γ'
              (((Condensation.cutGraph G').chargedPhiAtShares γ' m')^[k] 0) p)⁻¹ =
        ((Condensation.cutGraph G).n R : ℝ) / ∑ p : G.Production R, m R p *
            ((Condensation.cutGraph G).prodCharge γ
              (((Condensation.cutGraph G).chargedPhiAtShares γ m)^[k] 0) p)⁻¹
      rw [hn, hsum]
  exact iSup_congr fun k => key k T hT

/-! ### The Diversity pricing outside the sub-skeleton -/

/-- **The Diversity pricing agrees outside the sub-skeleton.** For two skeletons agreeing outside a
set `D` of rules closed under references in both, at export vectors agreeing outside `D` and at the
one rule `R₀` through which rules outside `D` enter it, and at shares agreeing outside `D`, the
charges, the Diversity from-zero solve and the Diversity rows agree at every rule outside `D`. -/
theorem diversityPricing_congr_outside (G G' : Skeleton V) {D : Finset V} {R₀ : V}
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hclosed' : ∀ T ∈ D, ∀ (p : G'.Production T) (S : V), G'.mult T p S ≠ 0 → S ∈ D)
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = R₀)
    (e : ∀ T, T ∉ D → (G.Production T ≃ G'.Production T))
    (he : ∀ T (h : T ∉ D) (p : G.Production T) (S : V), G'.mult T (e T h p) S = G.mult T p S)
    {pool pool' : V → ℝ} (hout : ∀ S, S ∉ D → pool' S = pool S) (h0 : pool' R₀ = pool R₀)
    {m : G.ProdFun} {m' : G'.ProdFun} (hm : ∀ T (h : T ∉ D) (p : G.Production T), m' T (e T h p) = m
        T p)
    {T : V} (hT : T ∉ D) :
    (∀ p : G.Production T, Condensation.charge G' pool' T (e T hT p) = Condensation.charge G pool T
        p) ∧
      G'.diversityChargedLfp pool' m' T = G.diversityChargedLfp pool m T ∧
      ∀ p : G.Production T, G'.diversityRows pool' m' T (e T hT p) = G.diversityRows pool m T p
          := by
  have hm' : ∀ (R : V) (h : R ∉ D) (p : G'.Production R) (S : V),
      G'.mult R p S = G.mult R ((e R h).symm p) S := fun R h p S => by
    rw [← he R h, Equiv.apply_symm_apply]
  have hcomp : ∀ S : V, S ∉ D → Condensation.component G' S = Condensation.component G S := fun S hS
      =>
    Condensation.component_congr_outside G G' (fun R h => (e R h).symm) hm' hclosed hclosed' hS
  have hγ : ∀ (R : V) (h : R ∉ D) (p : G.Production R),
      Condensation.charge G' pool' R (e R h p) = Condensation.charge G pool R p := fun R h p => by
    rw [Condensation.charge_congr_outside G G' pool pool' (fun R h => (e R h).symm) hm' hcomp
      (fun R hR p S hne hS => hentry R hR p S hS hne) hout h0 h (e R h p), Equiv.symm_apply_apply]
  have hW : ∀ S : V,
      S ∉ D → G'.diversityChargedLfp pool' m' S = G.diversityChargedLfp pool m S :=
    fun S hS => cutGraph_chargedLfp_congr_outside G G' hclosed hclosed' e he hγ hm hS
  refine ⟨hγ T hT, hW T hT, fun p => ?_⟩
  rw [diversityRows_apply, diversityRows_apply, diversityProdCharge_eq_charge_add_inSum,
    diversityProdCharge_eq_charge_add_inSum, diversityInSum_apply, diversityInSum_apply,
    hcomp T hT, hm T hT p, hγ T hT p, hW T hT, show G'.n T = G.n T from
      Fintype.card_congr (e T hT).symm]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun S hS => ?_)))
  rw [he T hT p S, hW S (Condensation.not_mem_of_mem_component G hclosed hT hS)]

/-! ### The diversity ledger outside the sub-skeleton -/

/-- **The diversity ledgers agree outside the sub-skeleton.** Two assignments agreeing outside a set
`D` of rules, on skeletons agreeing outside `D` whose rules outside `D` reference `D` only at `R₀`,
with a nonnegative subcritical assignment on `G` and a subcritical one on `G'`, have the same
diversity ledger at every rule outside `D` as soon as their ledgers agree at `R₀`. -/
theorem logDiversity_congr_outside (G G' : Skeleton V) {D : Finset V} {R₀ : V}
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = R₀)
    (e : ∀ T, T ∉ D → (G.Production T ≃ G'.Production T))
    (he : ∀ T (h : T ∉ D) (p : G.Production T) (S : V), G'.mult T (e T h p) S = G.mult T p S)
    {Q : G.ProdFun} {Q' : G'.ProdFun} (hQ : ∀ T (h : T ∉ D) (p : G.Production T), Q' T (e T h p) = Q
        T p)
    (hQ0 : ∀ T (p : G.Production T), 0 ≤ Q T p) (hsub : G.IsSubcriticalLaw Q)
    (hsub' : G'.IsSubcriticalLaw Q')
    (h0 : DerivationLaw.logDiversity G' Q' R₀ = DerivationLaw.logDiversity G Q R₀)
    {T : V} (hT : T ∉ D) :
    DerivationLaw.logDiversity G' Q' T = DerivationLaw.logDiversity G Q T := by
  set y := DerivationLaw.logDiversity G Q with hy
  set y' := DerivationLaw.logDiversity G' Q' with hy'
  set M := G.meanMatrix Q with hM
  set M' := G'.meanMatrix Q' with hM'
  set C : Set V := ↑(Dᶜ) with hC
  have hmemC : ∀ R : V, R ∈ C ↔ R ∉ D := fun R => by rw [hC, Finset.mem_coe, Finset.mem_compl]
  have hMM : ∀ R : V, R ∉ D → ∀ S : V, M' R S = M R S := fun R hR S => by
    rw [hM, hM', meanMatrix_apply, meanMatrix_apply]
    exact (Fintype.sum_equiv (e R hR) _ _ fun p => by rw [hQ R hR p, he R hR p S]).symm
  have hA : M'.blockOn C = M.blockOn C := by
    ext R S
    by_cases hR : R ∈ C
    · by_cases hS : S ∈ C
      · rw [Matrix.blockOn_of_mem hR hS, Matrix.blockOn_of_mem hR hS, hMM R ((hmemC R).1 hR) S]
      · rw [Matrix.blockOn_of_notMem_right hS, Matrix.blockOn_of_notMem_right hS]
    · rw [Matrix.blockOn_of_notMem_left hR, Matrix.blockOn_of_notMem_left hR]
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 i p) (Nat.cast_nonneg _)
  have hsum : ∀ i j, Summable fun k => ((M.blockOn C) ^ k) i j :=
    Matrix.summable_pow_blockOn_of_forall_mem hM0 C
      (fun i _ j _ => Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j)
  have hterm : ∀ R : V, R ∉ D → ∀ S ∈ D, M' R S * y' S = M R S * y S := fun R hR S hS => by
    rw [hMM R hR S]
    by_cases hz : M R S = 0
    · rw [hz, zero_mul, zero_mul]
    · have hne : ∃ p : G.Production R, G.mult R p S ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hz (Finset.sum_eq_zero fun p _ => by rw [hcon p, Nat.cast_zero, mul_zero])
      obtain ⟨p, hp⟩ := hne
      rw [hentry R hR p S hS hp, h0]
  have hH : ∀ R : V, R ∉ D →
      DerivationLaw.ruleEntropy G' Q' R = DerivationLaw.ruleEntropy G Q R := fun R hR => by
    rw [DerivationLaw.ruleEntropy_def, DerivationLaw.ruleEntropy_def]
    exact (Fintype.sum_equiv (e R hR) _ _ fun p => by rw [hQ R hR p]).symm
  -- The truncated ledger (the ledger outside `D`, zero on `D`) solves one closed system.
  have gen : ∀ (H : Skeleton V) (P : H.ProdFun), H.IsSubcriticalLaw P →
      (∀ R : V, R ∉ D → ∀ S : V, H.meanMatrix P R S = M R S) →
      (fun R => if R ∈ D then 0 else DerivationLaw.logDiversity H P R) =
        (fun R => if R ∈ D then 0 else DerivationLaw.ruleEntropy H P R +
            ∑ S ∈ D, H.meanMatrix P R S * DerivationLaw.logDiversity H P S) +
          (M.blockOn C).mulVec
            (fun R => if R ∈ D then 0 else DerivationLaw.logDiversity H P R) := by
    intro H P hP hHM
    funext R
    have hled := congrFun (DerivationLaw.logDiversity_eq_add_mulVec H P hP) R
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hled ⊢
    by_cases hR : R ∈ D
    · rw [if_pos hR, if_pos hR, zero_add]
      exact (Finset.sum_eq_zero fun S _ => by
        rw [Matrix.blockOn_of_notMem_left (fun h => (hmemC R).1 h hR), zero_mul]).symm
    · have h2 : ∑ S, M.blockOn C R S *
            (if S ∈ D then 0 else DerivationLaw.logDiversity H P S) =
          ∑ S ∈ Dᶜ, H.meanMatrix P R S * DerivationLaw.logDiversity H P S := by
        rw [← Finset.sum_add_sum_compl D, Finset.sum_eq_zero fun S hS => by
          rw [if_pos hS, mul_zero], zero_add]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_compl] at hS
        rw [if_neg hS, Matrix.blockOn_of_mem ((hmemC R).2 hR) ((hmemC S).2 hS), hHM R hR S]
      rw [if_neg hR, if_neg hR, hled, h2,
        ← Finset.sum_add_sum_compl D (fun S => H.meanMatrix P R S * _)]
      ring
  have hz := Matrix.eq_neumannSolve hsum (gen G Q hsub fun _ _ _ => rfl)
  have hz' := Matrix.eq_neumannSolve hsum (gen G' Q' hsub' hMM)
  have hd : (fun R => if R ∈ D then 0 else DerivationLaw.ruleEntropy G' Q' R +
        ∑ S ∈ D, G'.meanMatrix Q' R S * DerivationLaw.logDiversity G' Q' S) =
      (fun R => if R ∈ D then 0 else DerivationLaw.ruleEntropy G Q R +
        ∑ S ∈ D, G.meanMatrix Q R S * DerivationLaw.logDiversity G Q S) := by
    funext R
    by_cases hR : R ∈ D
    · rw [if_pos hR, if_pos hR]
    · rw [if_neg hR, if_neg hR, hH R hR]
      exact congrArg _ (Finset.sum_congr rfl fun S hS => hterm R hR S hS)
  have h := congrFun (hz'.trans (hd ▸ hz.symm)) T
  simp only [if_neg hT] at h
  exact h

/-! ### The Diversity export vector outside the sub-skeleton -/

/-- **The Diversity export vectors agree outside the sub-skeleton.** Two productive skeletons
agreeing outside a set `D` closed under references in both, whose rules outside `D`
enter `D` only at `R₀ ∈ D`, and whose Diversity export vectors agree at `R₀`, have the same
Diversity export vector at every rule outside `D`. -/
theorem diversityExportVector_congr_outside (G G' : Skeleton V) (hG : G.Productive)
    (hG' : G'.Productive) {D : Finset V} {R₀ : V}
    (hR₀ : R₀ ∈ D)
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hclosed' : ∀ T ∈ D, ∀ (p : G'.Production T) (S : V), G'.mult T p S ≠ 0 → S ∈ D)
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = R₀)
    (e : ∀ T, T ∉ D → (G.Production T ≃ G'.Production T))
    (he : ∀ T (h : T ∉ D) (p : G.Production T) (S : V), G'.mult T (e T h p) S = G.mult T p S)
    (hexp : G'.diversityExportVector R₀ = G.diversityExportVector R₀) {T : V} (hT : T ∉ D) :
    G'.diversityExportVector T = G.diversityExportVector T := by
  set F := G.diversityExportVector with hFdef
  set F' := G'.diversityExportVector with hF'def
  set glued : V → ℝ := fun S => if S ∈ D then F' S else F S with hglued
  have hpos : ∀ S, 0 < glued S := fun S => by
    by_cases hS : S ∈ D
    · simp only [hglued, if_pos hS]; exact G'.diversityExportVector_pos S
    · simp only [hglued, if_neg hS]; exact G.diversityExportVector_pos S
  have hout : ∀ S, S ∉ D → glued S = F S := fun S hS => if_neg hS
  have h0 : glued R₀ = F R₀ := by simp only [hglued, if_pos hR₀]; exact hexp
  have hF : G.IsDiversityExportVector G.equalShares F :=
    (diversityExportVectorAt_ticket hG G.equalShares G.isShareVector_equalShares).2.1
  have hF' : G'.IsDiversityExportVector G'.equalShares F' :=
    (diversityExportVectorAt_ticket hG' G'.equalShares G'.isShareVector_equalShares).2.1
  -- Inside `D` the glued export vector is the Diversity export vector of `G'`, and the export map
      -- reads only
      -- below.
  have hin : ∀ S ∈ D, G'.exportMap G'.equalShares glued S = glued S := fun S hS => by
    rw [G'.exportMap_congr_of_eq_strictlyBelow G'.equalShares (pool' := F') fun U hU =>
      if_pos (Condensation.mem_of_reach_of_descClosed G' hclosed' hS hU.1),
      congrFun hF'.2 S]
    simp only [hglued, if_pos hS]
  -- Outside `D` the rows agree, hence the diversity ledgers agree.
  set Q := G.diversityRows F G.equalShares with hQdef
  set Q' := G'.diversityRows glued G'.equalShares with hQ'def
  obtain ⟨hQp, -, hQsub, -⟩ :=
    G.diversityRows_isProperLaw_and_summable hG hF.1 G.isShareVector_equalShares
  obtain ⟨hQp', -, hQsub', -⟩ :=
    G'.diversityRows_isProperLaw_and_summable hG' hpos G'.isShareVector_equalShares
  have hrows : ∀ U (h : U ∉ D) (p : G.Production U), Q' U (e U h p) = Q U p := fun U h p =>
    (diversityPricing_congr_outside G G' hclosed hclosed' hentry e he hout h0
      (m := G.equalShares) (m' := G'.equalShares) (fun _ _ _ => rfl) h).2.2 p
  have hexpG : ∀ S, G.exportMap G.equalShares F S = Real.exp (DerivationLaw.logDiversity G Q S) :=
    fun S => by
      rw [exportMap_apply, BatchCollision.derivationDiversity_eq_diversity hQp hQsub]; rfl
  have hexpG' : ∀ S, G'.exportMap G'.equalShares glued S =
      Real.exp (DerivationLaw.logDiversity G' Q' S) :=
    fun S => by
      rw [exportMap_apply, BatchCollision.derivationDiversity_eq_diversity hQp' hQsub']; rfl
  have hlog0 : DerivationLaw.logDiversity G' Q' R₀ = DerivationLaw.logDiversity G Q R₀ := by
    apply Real.exp_injective
    rw [← hexpG, ← hexpG', hin R₀ hR₀, h0, congrFun hF.2 R₀]
  have hglue : G'.IsDiversityExportVector G'.equalShares glued := by
    refine ⟨hpos, funext fun S => ?_⟩
    by_cases hS : S ∈ D
    · exact hin S hS
    · rw [hexpG', logDiversity_congr_outside G G' hentry e he hrows hQp.1 hQsub hQsub' hlog0 hS,
        ← hexpG, congrFun hF.2 S, hout S hS]
  have huniq : glued = F' :=
    (existsUnique_isDiversityExportVector G' G'.equalShares).unique hglue hF'
  rw [← huniq]
  exact hout T hT

/-! ### The sub-skeleton is seen through one positive real -/

/-- **A sub-skeleton entered at one rule is seen through one positive real.** Two productive
skeletons agreeing outside a set `D` closed under references in both, whose rules
outside `D` enter `D` only at `R₀ ∈ D`, and whose Diversity export vectors agree at `R₀`: at every
rule outside `D` the Diversity export vectors, the solved charges of the Diversity bases, the
Diversity charges and the rows of the Diversity bases agree, and so do the Diversity rows at the
Diversity export vector for any shares agreeing outside `D`. -/
theorem diversity_subskeleton_abstraction (G G' : Skeleton V) (hG : G.Productive)
    (hG' : G'.Productive) (D : Finset V) (R₀ : V)
    (hR₀ : R₀ ∈ D)
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hclosed' : ∀ T ∈ D, ∀ (p : G'.Production T) (S : V), G'.mult T p S ≠ 0 → S ∈ D)
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = R₀)
    (e : ∀ T, T ∉ D → (G.Production T ≃ G'.Production T))
    (he : ∀ T (h : T ∉ D) (p : G.Production T) (S : V), G'.mult T (e T h p) S = G.mult T p S)
    (hexp : G'.diversityExportVector R₀ = G.diversityExportVector R₀)
    (m : G.ProdFun) (m' : G'.ProdFun)
    (hmagree : ∀ T (h : T ∉ D) (p : G.Production T), m' T (e T h p) = m T p) :
    ∀ T (h : T ∉ D),
      G'.diversityExportVector T = G.diversityExportVector T ∧
      G'.diversityBase.solvedCharge T = G.diversityBase.solvedCharge T ∧
      (∀ p : G.Production T, G'.diversityCharge T (e T h p) = G.diversityCharge T p) ∧
      (∀ p : G.Production T, G'.diversityBase.rows T (e T h p) = G.diversityBase.rows T p) ∧
      (∀ p : G.Production T, G'.diversityRows G'.diversityExportVector m' T (e T h p) =
        G.diversityRows G.diversityExportVector m T p) := by
  intro T hT
  have hout : ∀ S, S ∉ D → G'.diversityExportVector S = G.diversityExportVector S := fun S hS =>
    diversityExportVector_congr_outside G G' hG hG' hR₀ hclosed hclosed' hentry e he
        hexp hS
  have hbase := diversityPricing_congr_outside G G' hclosed hclosed' hentry e he hout hexp
    (m := G.equalShares) (m' := G'.equalShares) (fun _ _ _ => rfl) hT
  exact ⟨hout T hT, hbase.2.1, hbase.1, hbase.2.2,
    (diversityPricing_congr_outside G G' hclosed hclosed' hentry e he hout hexp hmagree hT).2.2⟩

end Skeleton

end PricedGrammars

end SubskeletonAbstraction

section ConfinedMask

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

/-- **A mask confined below one rule keeps the Diversity base outside.** For a productive `G` and a
kept set `A` (a production kept at every rule) whose masked skeleton is productive at every rule the
start reaches, let `D ∋ X` be closed under references, entered from outside only at `X`, with `A`
keeping every production of every rule outside `D`. If the new base (the Diversity base of the
masked skeleton preconditioned at the start) keeps the Diversity export vector of `G` at `X`
whenever the start still reaches `X`, then at every rule outside `D` that the start reaches in the
masked skeleton the new base has the Diversity export vector, the solved charge, the Diversity
charges and the rows of `G`. -/
theorem diversityBase_maskSub_precondition_confined (G : Skeleton V)
    (hG : G.Productive) (s : V) (A : G.KeptSet)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R)
    (D : Finset V) (X : V) (hX : X ∈ D)
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D)
    (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ 0 → S = X)
    (hconf : ∀ T ∉ D, A T = Finset.univ)
    (hexp : ∀ hXr : X ∈ (G.maskSub A).reachSet s,
      ((G.maskSub A).precondition s).diversityExportVector ⟨X, hXr⟩ = G.diversityExportVector X) :
    ∀ (T : V) (hT : T ∈ (G.maskSub A).reachSet s), T ∉ D →
      ((G.maskSub A).precondition s).diversityExportVector ⟨T, hT⟩ = G.diversityExportVector T ∧
      ((G.maskSub A).precondition s).diversityBase.solvedCharge ⟨T, hT⟩ =
        G.diversityBase.solvedCharge T ∧
      (∀ (p : G.Production T) (hp : p ∈ A T),
        ((G.maskSub A).precondition s).diversityCharge ⟨T, hT⟩ ⟨p, hp⟩ =
          G.diversityCharge T p) ∧
      (∀ (p : G.Production T) (hp : p ∈ A T),
        ((G.maskSub A).precondition s).diversityBase.rows ⟨T, hT⟩ ⟨p, hp⟩ =
          G.diversityBase.rows T p) := by
  classical
  intro T hT hTD
  by_cases hsD : s ∈ D
  · exact absurd (G.maskSub_reach_mem_of_closed A hclosed hsD
      (mem_reachSet_maskSub_iff_usedReaches.1 hT)) hTD
  have hne : ∀ R, (A R).Nonempty := fun R => A.nonempty
  -- the hybrid mask: `A` on the masked reach, every production elsewhere
  set A₁ : ∀ R, Finset (G.Production R) := fun R =>
    if (G.maskSub A).Reach s R then A R else Finset.univ with hA₁
  have hA₁reach : ∀ R, (G.maskSub A).Reach s R → A₁ R = A R := fun R h => by
    simp only [hA₁, if_pos h]
  have hA₁out : ∀ R, R ∉ D → A₁ R = Finset.univ := fun R hR => by
    by_cases h : (G.maskSub A).Reach s R
    · rw [hA₁reach R h, hconf R hR]
    · simp only [hA₁, if_neg h]
  have hsub : ∀ R, A R ⊆ A₁ R := fun R => by
    by_cases h : (G.maskSub A).Reach s R
    · rw [hA₁reach R h]
    · simp only [hA₁, if_neg h]
      exact Finset.subset_univ _
  let K₁ : G.KeptSet := ⟨A₁, fun R => (hne R).mono (hsub R)⟩
  set G₁ := G.maskSub K₁ with hG₁
  have hG₁p : G₁.Productive := fun R => by
    induction hG R with
    | @step R p _ ih =>
      by_cases hr : (G.maskSub A).Reach s R
      · exact G.isProductive_maskSub_of_isMaskProductive K₁
          (SupportFamily.isMaskProductive_mono hsub
            (G.isMaskProductive_of_isProductive_maskSub A (hgate R hr)))
      · refine IsProductive.step ⟨p, ?_⟩ fun S hS => ih S hS
        change p ∈ A₁ R
        simp only [hA₁, if_neg hr]
        exact Finset.mem_univ p
  have hP := (G.maskSub A).productive_precondition s hgate
  -- from a masked-reached rule the hybrid skeleton agrees with the new base
  let agree : ∀ (U : V) (hU : U ∈ (G.maskSub A).reachSet s),
      G₁.ReachAgreement ((G.maskSub A).precondition s) U ⟨U, hU⟩ := fun U hU =>
    (G.maskSubAgreement K₁ A U fun R hR =>
      hA₁reach R (((mem_reachSet _).1 hU).trans hR)).trans
      ((G.maskSub A).preconditionAgreement s ⟨U, hU⟩)
  -- the export at `X`
  have hXf : G₁.diversityExportVector X = G.diversityExportVector X := by
    by_cases hXr : (G.maskSub A).Reach s X
    · have hXm : X ∈ (G.maskSub A).reachSet s := (mem_reachSet _).2 hXr
      rw [← hexp hXm]
      exact ((agree X hXm).diversityBase_transport hG₁p hP (G₁.reachRoot X)).1.symm
    · have huniv : ∀ R, A₁ R = Finset.univ := fun R => by
        by_cases h : (G.maskSub A).Reach s R
        · exact hA₁out R fun hRD =>
            hXr ((mem_reachSet _).1 (mem_reachSet_maskSub_iff_usedReaches.2
              (G.maskSub_reach_entry_of_mem A hentry hsD
                (mem_reachSet_maskSub_iff_usedReaches.1 ((mem_reachSet _).2 h)) hRD)))
        · simp only [hA₁, if_neg h]
      exact (diversityBase_relabel G G₁ hG
        (fun R => (Equiv.subtypeUnivEquiv fun p => by
          change p ∈ A₁ R
          rw [huniv R]; exact Finset.mem_univ p).symm)
        (fun _ _ _ => rfl)).2.1 ▸ rfl
  -- outside `D`, the hybrid skeleton against `G`
  have habs := diversity_subskeleton_abstraction G G₁ hG hG₁p D X hX hclosed
    (fun T hT p S h => hclosed T hT p.1 S h) hentry
    (fun T h => (Equiv.subtypeUnivEquiv fun p => by
      change p ∈ A₁ T
      rw [hA₁out T h]; exact Finset.mem_univ p).symm)
    (fun _ _ _ _ => rfl) hXf G.equalShares (fun R q => G.equalShares R q.1) (fun _ _ _ => rfl)
    T hTD
  have htr := (agree T hT).diversityBase_transport hG₁p hP (G₁.reachRoot T)
  have hpA : ∀ p, p ∈ A T → p ∈ A₁ T := fun p hp => hsub T hp
  refine ⟨htr.1.trans habs.1, htr.2.2.1.trans habs.2.1, fun p hp => ?_, fun p hp => ?_⟩
  · exact (htr.2.1 ⟨p, hpA p hp⟩).trans (habs.2.2.1 p)
  · exact (htr.2.2.2.2 ⟨p, hpA p hp⟩).trans (habs.2.2.2.1 p)

end Skeleton

end PricedGrammars

end ConfinedMask
