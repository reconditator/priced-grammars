/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The expected charge and the harmonic part on a computable presentation

On a computable presentation of a family of countable skeletons, with a charge that is a
computable row, the expected charge `Γ̄^γ_Q` of a row function `Q` of fractions is lower
semicomputable, as a family in the parameter and the rule. At the solved charge `x = Γ̄` of
shares `m`, the expected charge `y` of the pricing output at `x` is lower semicomputable under
a charge floor at unnormalised shares of share scale at most one, and on productive skeletons
at a share profile the harmonic part `𝔥 = x − y` is upper semicomputable.

## Main results

* `CountableSkeleton.ComputablePresentation.exists_computable_expectedCharge_partialSum` —
  the partial sums `Σ_{k < n} M_Q^k d^γ_Q` of the expected-charge series of a computable row
  `Q` are named by fraction codes computable in the parameter, `n` and the rule. No hypothesis
  beyond the two computable rows.
* `CountableSkeleton.ComputablePresentation.isLowerSemicomputable_expectedCharge` — the
  expected charge of a computable row is lower semicomputable. No hypothesis beyond the two
  computable rows; the row need not be a law and the value may be `∞`.
* `CountableSkeleton.ComputablePresentation.isLowerSemicomputable_expectedCharge_pricingOutput`
  — the expected charge of the pricing output at the solved charge is lower semicomputable,
  at a charge and shares that are computable rows, with a charge floor and unnormalised
  shares of share scale at most one at every rule of every skeleton of the family. The
  skeletons need not be productive.
* `CountableSkeleton.ComputablePresentation.isUpperSemicomputable_harmonicPart` — the harmonic part
  at the solved charge is upper semicomputable, on productive skeletons, at a charge and shares that
  are computable rows, with a charge floor and a share profile.
* `CountableSkeleton.expectedCharge_iSup_of_monotone` — the expected charge of the
  supremum of a monotone sequence of row functions is the supremum of the expected charges.
* `CountableSkeleton.pricingOutput_eq_iSup_of_monotone_of_antitone` — where a monotone and an
  antitone sequence of vectors have the same limit, the pricing output at the limit is the
  supremum of `m_p·lo_j(R)/γ_{hi_j}(p)`.

## Modeling decisions

* Every statement is a family over `α × V`, the parameter and the rule, in the sense of
  `ENNReal.IsLowerSemicomputable` and `ENNReal.IsUpperSemicomputable`; values are in `[0, ∞]`.
* In the pricing output `m_p·x(R)/γ_x(p)` the numerator and the denominator both grow with `x`, so
  no monotonicity in `x` is used. The approximants from below read the iterates of the charged
  operator from zero in the numerator and the iterates from `∞` in the denominator
  (`CountableSkeleton.pricingOutput_eq_iSup_of_monotone_of_antitone`); both are computable fraction
  codes (`ComputablePresentation.exists_computable_iterate_zero`,
  `ComputablePresentation.exists_computable_iterate_top`), and under a charge floor at unnormalised
  shares of share scale at most one both tend to the solved charge.
* The expected charge is a least solution, and it is continuous along monotone sequences of
  rows (`CountableSkeleton.expectedCharge_iSup_of_monotone`); this turns the approximants
  of the rows into approximants of the expected charge.
* The harmonic part is read through the split `x = y + 𝔥` of
  `CountableSkeleton.expectedCharge_add_harmonicPart`, which holds at a charge positive on
  every production, share scale one at every rule and `x` finite at every rule; on a productive
  skeleton the solved charge is finite at every rule under the floor
  (`CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive`).

## Scope

* Nothing here says that the expected charge of the pricing output is upper semicomputable,
  or that the harmonic part is lower semicomputable.
* The partial sums of the expected-charge series are computed for rows of fractions only; for
  the pricing output at the solved charge, whose rows need not be fractions, only the
  supremum is treated.
* `isUpperSemicomputable_harmonicPart` assumes every skeleton of the family productive; the
  harmonic part of a skeleton with a rule that is not productive is not treated here, and
  nothing is stated about dropping that assumption.
* The shares, the charge and the row `Q` are rows of fractions
  (`ComputablePresentation.IsComputableRow`).

## Tags

countable skeleton, computable presentation, expected charge, harmonic part, semicomputable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### Continuity from below of the expected charge and of the pricing output -/

section Order

variable {V : Type*} {G : CountableSkeleton V}

/-- **The expected charge is continuous along monotone sequences of rows**: the expected charge
of the supremum of a monotone sequence of row functions is the supremum of their expected
charges. -/
theorem expectedCharge_iSup_of_monotone (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ℕ → ∀ R, G.Production R → ℝ≥0∞} (hQ : Monotone Q) :
    G.expectedCharge γ (fun R p ↦ ⨆ j, Q j R p) = ⨆ j, G.expectedCharge γ (Q j) := by
  have hfix : ∀ (Q' : ∀ R, G.Production R → ℝ≥0∞) (R : V),
      ∑' p, Q' R p * G.prodCharge γ (G.expectedCharge γ Q') p =
        G.expectedCharge γ Q' R := fun Q' R ↦ by
    rw [← expectedCharge_eq_tsum_rows_mul_prodCharge]
  have hmono : Monotone fun j ↦ G.expectedCharge γ (Q j) := by
    intro i j hij
    refine expectedCharge_le_of_le fun R ↦ ?_
    rw [chargePerNode_add_meanMatrix_smul_apply]
    refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun p ↦ ?_) (hfix (Q j) R)
    gcongr
    exact hQ hij R p
  refine le_antisymm (expectedCharge_le_of_le fun R ↦ ?_)
    (iSup_le fun j ↦ expectedCharge_le_of_le fun R ↦ ?_)
  · rw [chargePerNode_add_meanMatrix_smul_apply, iSup_apply]
    have hterm : ∀ p : G.Production R,
        (⨆ j, Q j R p) * G.prodCharge γ (⨆ j, G.expectedCharge γ (Q j)) p =
          ⨆ j, Q j R p * G.prodCharge γ (G.expectedCharge γ (Q j)) p := fun p ↦ by
      rw [prodCharge_iSup γ hmono p]
      exact ENNReal.iSup_mul_iSup_of_monotone (fun i j hij ↦ hQ hij R p)
        fun i j hij ↦ prodCharge_mono γ (hmono hij) p
    simp_rw [hterm]
    rw [ENNReal.tsum_iSup_of_monotone fun p i j hij ↦
      mul_le_mul' (hQ hij R p) (prodCharge_mono γ (hmono hij) p)]
    exact iSup_mono fun j ↦ (hfix (Q j) R).le
  · rw [chargePerNode_add_meanMatrix_smul_apply]
    refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun p ↦ ?_) (hfix (fun R p ↦ ⨆ j, Q j R p) R)
    gcongr
    exact le_iSup (fun j ↦ Q j R p) j

/-- **The pricing output is approached from below by bracketed rows**: where a monotone
sequence `lo` and an antitone sequence `hi` of vectors have the same limit `x`, the pricing
output at `x` is the supremum of the rows `m_p·lo_j(R)/γ_{hi_j}(p)`. -/
theorem pricingOutput_eq_iSup_of_monotone_of_antitone (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {lo hi : ℕ → V → ℝ≥0∞} (hlo : Monotone lo)
    (hhi : Antitone hi) (h : ⨆ j, lo j = ⨅ j, hi j) (R : V) (p : G.Production R) :
    G.pricingOutput γ m (⨆ j, lo j) R p = ⨆ j, m R p * lo j R / G.prodCharge γ (hi j) p := by
  have h2 : G.prodCharge γ (⨆ j, lo j) p = ⨅ j, G.prodCharge γ (hi j) p := by
    rw [h, prodCharge_iInf γ hhi p]
  rw [pricingOutput, h2, iSup_apply, div_eq_mul_inv, ENNReal.inv_iInf,
    ENNReal.mul_iSup (m R p) fun j ↦ lo j R, ENNReal.iSup_mul_iSup_of_monotone
      (fun i j hij ↦ mul_le_mul' le_rfl (hlo hij R))
      fun i j hij ↦ ENNReal.inv_le_inv.2 (prodCharge_mono γ (hhi hij) p)]
  simp only [div_eq_mul_inv]

end Order

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-! ### The expected charge of a computable row -/

open Computable in
/-- **The partial sums of the expected-charge series are computable**: on a computable
presentation, at a charge and a row function that are computable rows, the partial sums
`Σ_{k < n} M_Q^k d^γ_Q` are named by fraction codes computable jointly in the parameter, the
number of terms and the rule. -/
theorem exists_computable_expectedCharge_partialSum (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R, ENNReal.ofFracCode (c a (n, R)) =
      (∑ k ∈ Finset.range n,
        (G a).meanMatrix (Q a) ^ k • (G a).chargePerNode (γ a) (Q a)) R := by
  obtain ⟨cγ, hcγ, hγ⟩ := hγ
  obtain ⟨cQ, hcQ, hQ⟩ := hQ
  have hγ' : ∀ a R (p : (G a).Production R),
      (γ a R p : ℝ≥0∞) = ENNReal.ofFracCode (cγ a (R, P.prodEquiv a R p)) := hγ
  have : DecidableEq V := Encodable.decidableEqOfEncodable V
  let step (a : α) (R : V) (cx : V → FracCode) : FracCode :=
    FracCode.sum ((List.range (P.refLists a R).length).map fun i ↦
      FracCode.mul (cQ a (R, i)) (FracCode.add (cγ a (R, i))
        (FracCode.sum (((P.refLists a R).getD i []).map cx))))
  have hstep : ∀ a R cx, ENNReal.ofFracCode (step a R cx) =
      ((G a).chargePerNode (γ a) (Q a) +
        (G a).meanMatrix (Q a) • fun S ↦ ENNReal.ofFracCode (cx S)) R := by
    intro a R cx
    rw [chargePerNode_add_meanMatrix_smul_apply, P.tsum_eq_sum_range
      (φ := fun i ↦ ENNReal.ofFracCode (cQ a (R, i)) * (ENNReal.ofFracCode (cγ a (R, i)) +
        (((P.refLists a R).getD i []).map fun S ↦ ENNReal.ofFracCode (cx S)).sum))
      fun p ↦ by rw [hQ, P.prodCharge_eq, hγ', P.prodRefList_eq_getD]]
    simp [step, List.map_map, Function.comp_def]
  let f : α → ℕ → V → FracCode := fun a n ↦
    Nat.rec (motive := fun _ ↦ V → FracCode) (fun _ ↦ FracCode.ofNat 0)
      (fun _ ih R ↦ step a R ih) n
  have hfs : ∀ a n R, f a (n + 1) R = step a R (f a n) := fun _ _ _ ↦ rfl
  have hval : ∀ a n R, ENNReal.ofFracCode (f a n R) =
      (∑ k ∈ Finset.range n,
        (G a).meanMatrix (Q a) ^ k • (G a).chargePerNode (γ a) (Q a)) R := by
    intro a n
    rw [← NonnegKernel.iterate_affineOrderHom_zero]
    induction n with
    | zero => exact fun R ↦ (ENNReal.ofFracCode_ofNat 0).trans Nat.cast_zero
    | succ n ih =>
      intro R
      rw [hfs, hstep, Function.iterate_succ_apply', NonnegKernel.affineOrderHom_apply,
        (funext ih : (fun S ↦ ENNReal.ofFracCode (f a n S)) = _)]
  refine ⟨fun a q ↦ f a q.1 q.2, ?_, fun a n R ↦ hval a n R⟩
  have hrows : Computable fun x : α × ℕ × V × List (V × FracCode) ↦ P.refLists x.1 x.2.2.1 :=
    P.computable_rows.comp fst (fst.comp (snd.comp snd))
  have hbody : Computable fun y : (α × ℕ × V × List (V × FracCode)) × ℕ ↦
      (P.refLists y.1.1 y.1.2.2.1).getD y.2 [] :=
    (Primrec.list_getD []).to_comp.comp (hrows.comp fst) snd
  have hlook : Computable₂ fun (y : (α × ℕ × V × List (V × FracCode)) × ℕ) (S : V) ↦
      (y.1.2.2.2.lookup S).getD (none : FracCode) :=
    (option_getD (listLookup.comp snd (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
      (const none)).to₂
  have hterm : Computable₂ fun (x : α × ℕ × V × List (V × FracCode)) (i : ℕ) ↦
      FracCode.mul (cQ x.1 (x.2.2.1, i)) (FracCode.add (cγ x.1 (x.2.2.1, i))
        (FracCode.sum (((P.refLists x.1 x.2.2.1).getD i []).map
          fun S ↦ (x.2.2.2.lookup S).getD (none : FracCode)))) :=
    (FracCode.primrec₂_mul.to_comp.comp
      (hcQ.comp (fst.comp fst) ((fst.comp (snd.comp (snd.comp fst))).pair snd))
      (FracCode.primrec₂_add.to_comp.comp
        (hcγ.comp (fst.comp fst) ((fst.comp (snd.comp (snd.comp fst))).pair snd))
        (FracCode.primrec_sum.to_comp.comp (list_map hbody hlook)))).to₂
  have hg : Computable₂ fun (a : α) (q : ℕ × V × List (V × FracCode)) ↦
      step a q.2.1 fun S ↦ (q.2.2.lookup S).getD (none : FracCode) :=
    (FracCode.primrec_sum.to_comp.comp
      (list_map (Primrec.list_range.to_comp.comp (list_length.comp hrows)) hterm)).to₂
  refine nat_local_rec_graph f (l := fun a R ↦ (P.refLists a R).flatten)
    (z := fun _ _ ↦ FracCode.ofNat 0) (Primrec.list_flatten.to_comp.comp P.computable_rows)
    (Computable.const _).to₂ hg (fun _ _ ↦ rfl) fun a n R ↦ ?_
  rw [hfs]
  refine congrArg FracCode.sum (List.map_congr_left fun i hi ↦ ?_)
  refine congrArg (fun L ↦ FracCode.mul _ (FracCode.add _ (FracCode.sum L)))
    (List.map_congr_left fun S hS ↦ ?_)
  have hmem : (P.refLists a R).getD i [] ∈ P.refLists a R := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.1 hi),
      Option.getD_some]
    exact List.getElem_mem _
  rw [List.lookup_graph _ (List.mem_flatten.2 ⟨_, hmem, hS⟩)]
  rfl

/-- **The expected charge of a computable row is lower semicomputable**, on a computable
presentation at a charge that is a computable row, uniformly in the parameter and the rule: it is
the supremum of the partial sums of its series. -/
theorem isLowerSemicomputable_expectedCharge (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_expectedCharge_partialSum hγ hQ
  refine ⟨fun q n ↦ c q.1 (n, q.2), hc.comp (Computable.fst.comp Computable.fst)
    (Computable.snd.pair (Computable.snd.comp Computable.fst)), fun q ↦ ?_⟩
  change (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 =
    ⨆ n, ENNReal.ofFracCode (c q.1 (n, q.2))
  simp only [hval]
  rw [expectedCharge_apply, ENNReal.tsum_eq_iSup_nat]
  exact iSup_congr fun n ↦ (Finset.sum_apply _ _ _).symm

/-! ### The pricing output at the solved charge, and the harmonic part -/

open Computable in
/-- **The expected charge of the pricing output at the solved charge is lower
semicomputable**, uniformly in the parameter and the rule: on a computable presentation, at a
charge and shares that are computable rows, with a charge floor and unnormalised shares of
share scale at most one at every rule in every skeleton of the family. The skeletons need not
be productive. -/
theorem isLowerSemicomputable_expectedCharge_pricingOutput (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1)
        ((G q.1).chargedLfp (γ q.1) (m q.1))) q.2 := by
  obtain ⟨clo, hclo, hlo⟩ := P.exists_computable_iterate_zero hγ hm
  obtain ⟨chi, hchi, hhi⟩ := P.exists_computable_iterate_top hγ hm
  -- the rows below the pricing output: lower iterates above, upper iterates below
  let Qb : ∀ (a : α) (_ : ℕ) (R : V), (G a).Production R → ℝ≥0∞ := fun a j R p ↦
    m a R p * ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R /
      (G a).prodCharge (γ a) (((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤) p
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm''⟩ := hm
  have hγ₁ : (P.comp (f := Prod.fst) (β := α × ℕ) Computable.fst).IsComputableRow
      fun b R p ↦ (γ b.1 R p : ℝ≥0∞) :=
    ⟨fun b q ↦ cγ b.1 q, hcγ.comp (fst.comp fst) snd, fun b R p ↦ hγ' b.1 R p⟩
  have hQb : (P.comp (f := Prod.fst) (β := α × ℕ) Computable.fst).IsComputableRow
      fun b ↦ Qb b.1 b.2 := by
    refine ⟨fun b q ↦ FracCode.div (FracCode.mul (cm b.1 q) (clo b.1 (b.2, q.1)))
      (FracCode.add (cγ b.1 q) (FracCode.sum (((P.refLists b.1 q.1).getD q.2 []).map
        fun S ↦ chi b.1 (b.2, S)))), ?_, fun b R p ↦ ?_⟩
    · have hlist : Computable fun y : (α × ℕ) × V × ℕ ↦ (P.refLists y.1.1 y.2.1).getD y.2.2 [] :=
        (Primrec.list_getD []).to_comp.comp
          (P.computable_rows.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)
      have hchi' : Computable₂ fun (y : (α × ℕ) × V × ℕ) (S : V) ↦ chi y.1.1 (y.1.2, S) :=
        hchi.comp (fst.comp (fst.comp fst)) ((snd.comp (fst.comp fst)).pair snd)
      exact FracCode.primrec₂_div.to_comp.comp
        (FracCode.primrec₂_mul.to_comp.comp (hcm.comp (fst.comp fst) snd)
          (hclo.comp (fst.comp fst) ((snd.comp fst).pair (fst.comp snd))))
        (FracCode.primrec₂_add.to_comp.comp (hcγ.comp (fst.comp fst) snd)
          (FracCode.primrec_sum.to_comp.comp (list_map hlist hchi')))
    · change Qb b.1 b.2 R p = ENNReal.ofFracCode (FracCode.div
        (FracCode.mul (cm b.1 (R, P.prodEquiv b.1 R p)) (clo b.1 (b.2, R)))
        (FracCode.add (cγ b.1 (R, P.prodEquiv b.1 R p))
          (FracCode.sum (((P.refLists b.1 R).getD (P.prodEquiv b.1 R p) []).map
            fun S ↦ chi b.1 (b.2, S)))))
      simp only [Qb, ENNReal.ofFracCode_div, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add,
        ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, hlo, hhi, P.prodCharge_eq,
        P.prodRefList_eq_getD, hm'', hγ' b.1 R p]
  have h2 := isLowerSemicomputable_expectedCharge
    (P.comp (f := Prod.fst) (β := α × ℕ) Computable.fst) hγ₁ hQb
  have h3 : ENNReal.IsLowerSemicomputable fun q : α × V ↦
      ⨆ j, (G q.1).expectedCharge (γ q.1) (Qb q.1 j) q.2 :=
    ENNReal.IsLowerSemicomputable.iSup
      (y := fun (q : α × V) (j : ℕ) ↦ (G q.1).expectedCharge (γ q.1) (Qb q.1 j) q.2)
      (h2.comp (f := fun r : (α × V) × ℕ ↦ ((r.1.1, r.2), r.1.2))
        (((fst.comp fst).pair snd).pair (snd.comp fst)))
  have heq : (fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput
      (γ q.1) (m q.1) ((G q.1).chargedLfp (γ q.1) (m q.1))) q.2) =
      fun q : α × V ↦ ⨆ j, (G q.1).expectedCharge (γ q.1) (Qb q.1 j) q.2 := by
    funext q
    have hxlo : (G q.1).chargedLfp (γ q.1) (m q.1) =
        ⨆ j, ((G q.1).chargedPhiAtShares (γ q.1) (m q.1))^[j] 0 :=
      chargedLfp_eq_iSup_iterate
        ((hfl q.1).hasPerRuleChargeFloor.hasPositiveRuleFloor fun R ↦
          ne_top_of_le_ne_top ENNReal.one_ne_top (hms q.1 R))
    have hxhi : (G q.1).chargedLfp (γ q.1) (m q.1) =
        ⨅ j, ((G q.1).chargedPhiAtShares (γ q.1) (m q.1))^[j] ⊤ :=
      (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one (hm' q.1) (hfl q.1)
        (hms q.1)).symm.trans (gfp_eq_iInf_iterate_top _ _)
    have hrow : (G q.1).pricingOutput (γ q.1) (m q.1)
        ((G q.1).chargedLfp (γ q.1) (m q.1)) = fun R p ↦ ⨆ j, Qb q.1 j R p := by
      funext R p
      rw [hxlo]
      exact pricingOutput_eq_iSup_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
        (antitone_iterate_top _ _) (hxlo.symm.trans hxhi) R p
    have hQmono : Monotone fun j ↦ Qb q.1 j := fun i j hij R p ↦
      ENNReal.div_le_div (mul_le_mul' le_rfl (monotone_iterate_zero _ _ hij R))
        (prodCharge_mono _ (antitone_iterate_top _ _ hij) p)
    rw [hrow, expectedCharge_iSup_of_monotone _ hQmono, iSup_apply]
  rw [heq]
  exact h3

/-- **The harmonic part at the solved charge is upper semicomputable**, uniformly in the
parameter and the rule: on a computable presentation of productive skeletons, at a charge and
shares that are computable rows, with a charge floor and a share profile in every skeleton of
the family. There the harmonic part is the solved charge minus the expected charge of the
pricing output. -/
theorem isUpperSemicomputable_harmonicPart (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hG : ∀ a, (G a).Productive) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hm' : ∀ a, (G a).IsShareProfile (m a)) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      (G q.1).harmonicPart (γ q.1) (m q.1)
        ((G q.1).chargedLfp (γ q.1) (m q.1)) q.2 := by
  have hms : ∀ a R, (G a).shareScale (m a) R ≤ 1 := fun a R ↦ ((hm' a).2 R).le
  have hfin : ∀ a R, (G a).chargedLfp (γ a) (m a) R ≠ ⊤ := fun a R h ↦
    (chargedLfp_eq_top_iff_not_isProductive (hm' a).1 (hfl a) (hms a)).1 h (hG a R)
  have hsub := (P.isComputable_chargedLfp hγ hm (fun a ↦ (hm' a).1) hfl hms).2.sub
    (P.isLowerSemicomputable_expectedCharge_pricingOutput hγ hm (fun a ↦ (hm' a).1) hfl hms)
    fun q ↦ Or.inl (hfin q.1 q.2)
  have heq : (fun q : α × V ↦ (G q.1).harmonicPart (γ q.1) (m q.1)
      ((G q.1).chargedLfp (γ q.1) (m q.1)) q.2) =
      fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 -
        (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1)
          ((G q.1).chargedLfp (γ q.1) (m q.1))) q.2 := by
    funext q
    have hsplit := congrFun (expectedCharge_add_harmonicPart
      (hfl q.1).hasPerRuleChargeFloor.isPositiveCharge (hm' q.1).isClosedShareProfile
      (hfin q.1)) q.2
    rw [Pi.add_apply, add_comm] at hsplit
    exact ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top (hfin q.1 q.2) (hsplit ▸ le_add_self)) hsplit
  rw [heq]
  exact hsub

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
