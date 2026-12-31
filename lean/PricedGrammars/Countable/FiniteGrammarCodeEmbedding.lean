/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComputablePricingOutput
public import PricedGrammars.Countable.FiniteGrammarCodes
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.SkeletonRuleEmbedding
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.List.GetD
import PricedGrammars.Classical.Data.FinsuppList
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Countable.ProductiveRestriction

/-!
# Finite grammars with positive rational data of share scale at most one are named by codes

The codes of `PricedGrammars.Countable.FiniteGrammarCodes` form one computable presentation of a
family of skeletons on `ℕ`. This module shows that every finite grammar with a positive
rational charge and positive rational shares of share scale at most one is in the family, in the
sense of an embedding (`CountableSkeleton.RuleEmbedding`): its rules go
injectively into `ℕ`, its productions correspond to those of the image rules with the reference
multisets read along the map, and the code's charge and shares are the given ones at
corresponding productions. So productivity and the least fixed point of the pricing agree rule
by rule, and the decidability of productivity and the computability of the solved charge proved
on the codes are statements about every such finite grammar. On the codes the rows of the
pricing output at the solved charge are computable, at every code and every rule.

## Main results

* `CountableSkeleton.FiniteGrammarCode.exists_ruleEmbedding` — a countable skeleton with finitely
  many rules and finitely many productions at every rule, at a positive rational charge and
  positive rational shares of share scale at most one at every rule, embeds in the skeleton of a
  code, with the code's charge and shares equal to the given ones.
* `Skeleton.exists_finiteGrammarCode` — the same for a finite skeleton of the library,
  at a positive rational charge and positive rational shares of share scale at most one, with
  productivity carried rule by rule and, on a productive skeleton, the solved charge and the chart
  read off the code at the image.
* `CountableSkeleton.FiniteGrammarCode.isComputable_pricingOutputRow` — the row of the pricing
  output at the solved charge is computable jointly in the code, the rule and the position of the
  production; no productivity is assumed.
* `CountableSkeleton.FiniteGrammarCode.ratCode_spec` — a positive rational `q` is `(a + 1)/(b + 1)`
  for its code `ratCode q`.

## Modeling decisions

* **Agreement as an embedding.** A finite grammar names rules of its own type; the code names
  rules `0, 1, …`. The agreement is an injection of the rules into `ℕ` with bijections of the
  productions carrying the reference multisets, the charge and the shares. The rules of the code
  outside the image are its terminal rules and are referenced by no image rule.
* **Rational data.** A real charge or share is rational when it is the image of a rational; the
  finite library's shares `m` are read on the countable skeleton as `m / n_R`, rational again.
  Share scale at most one is the hypothesis under which the code reads the shares as given
  (`CountableSkeleton.FiniteGrammarCode.shares_eq_shareNumerator`).
* **The row at a rule that is not productive.** There the least fixed point is infinite at the
  rule and at a referenced rule of every production, and the pricing output reads `0`
  (`CountableSkeleton.pricingOutput_eq_zero_of_not_isProductive`); the row is computable because
  productivity is decidable on the codes.

## Scope

* Share scale at most one at every rule only, as for the codes themselves; above it nothing is
  stated.
* The finite solved charge and chart are identified with the code's values only on a productive
  skeleton; off it the finite values are not compared (the least fixed point of the countable
  skeleton is still read off the code, by `CountableSkeleton.RuleEmbedding.chargedLfp_ruleEmb`).
* The values are computable reals, not rational in general
  (`FiniteGrammarCodeIrrationalRowWitness.exists_pricingOutputRow_eq_irrational`);
  whether they are algebraic, and whether their equality with a given rational is decidable,
  is not stated.

## Tags

finite grammar, code, embedding, computable presentation, productive rule, solved charge, chart,
computable row
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteGrammarCode

/-- The **code of a rational** `q`: the pair `(num q − 1, den q − 1)`, which names `q` as
`(a + 1)/(b + 1)` when `q` is positive (`ratCode_spec`). For `q ≤ 0` the first entry is `0`. -/
def ratCode (q : ℚ) : ℕ × ℕ := (q.num.toNat - 1, q.den - 1)

/-- A positive rational is `(a + 1)/(b + 1)` for its code `(a, b)`. -/
theorem ratCode_spec {q : ℚ} (hq : 0 < q) :
    ((((ratCode q).1 + 1 : ℕ) : ℝ) / (((ratCode q).2 + 1 : ℕ) : ℝ)) = q := by
  have hn : 0 < q.num := Rat.num_pos.2 hq
  have h1 : q.num.toNat - 1 + 1 = q.num.toNat := Nat.sub_add_cancel (by omega)
  have h2 : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  simp only [ratCode, h1, h2]
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hn.le

/-- The entry of a production: its references as a list of rules read along `ι`, and the codes of
its charge and share numerator. -/
def entryOf {V : Type*} (ι : V → ℕ) (f : V →₀ ℕ) (a b : ℚ) : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((f.toMultiset.map ι).toList, ratCode a, ratCode b)

/-- The references of an entry, as a reference multiset, are its reference multiset read along
`ι`. -/
theorem sum_map_single_entryOf {V : Type*} (ι : V → ℕ) (f : V →₀ ℕ) (a b : ℚ) :
    ((entryOf ι f a b).1.map fun S ↦ Finsupp.single S 1).sum = f.mapDomain ι := by
  rw [entryOf, ← Multiset.toFinsupp_coe_list, Multiset.coe_toList, Finsupp.toMultiset_map,
    Finsupp.toMultiset_toFinsupp]

/-- The share numerator of an entry is the rational its share-numerator code names, when
positive. -/
theorem shareNumerator_entryOf {V : Type*} (ι : V → ℕ) (f : V →₀ ℕ) (a : ℚ) {b : ℚ} (hb : 0 < b) :
    shareNumerator (entryOf ι f a b) = ENNReal.ofReal b := by
  rw [shareNumerator, ENNReal.ofFracCode_some_eq_coe, ← ratCode_spec hb, ENNReal.ofReal]
  congr 1
  rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
  simp [entryOf]

variable {V : Type*} (G : CountableSkeleton V)

/-- **Every countable skeleton on finitely many rules with finitely many productions at every
rule, priced at a positive rational charge and positive rational shares of share scale at most
one, is named by a code**: some code names a skeleton on `ℕ` in which the skeleton embeds, with
the code's charge and shares equal to the given ones at corresponding productions. -/
theorem exists_ruleEmbedding [Finite V] [∀ R, Finite (G.Production R)]
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (hγ : ∀ R p, ∃ q : ℚ, 0 < q ∧ (γ R p : ℝ) = q)
    (hm : ∀ R p, ∃ q : ℚ, 0 < q ∧ m R p = ENNReal.ofReal q)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    ∃ (c : FiniteGrammarCode) (e : G.RuleEmbedding (skeleton c)),
      (∀ R p, charge c (e.ruleEmb R) (e.productionEquiv R p) = γ R p) ∧
      ∀ R p, shares c (e.ruleEmb R) (e.productionEquiv R p) = m R p := by
  classical
  choose gq hgq0 hgq using hγ
  choose mq hmq0 hmq using hm
  have : Fintype V := Fintype.ofFinite V
  have : ∀ R, Fintype (G.Production R) := fun R ↦ Fintype.ofFinite _
  let eV := Fintype.equivFin V
  let eP := fun R ↦ Fintype.equivFin (G.Production R)
  let ι : V ↪ ℕ := ⟨fun R ↦ (eV R : ℕ), fun R S h ↦ eV.injective (Fin.ext h)⟩
  let row : V → List (List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := fun R ↦
    List.ofFn fun j ↦ entryOf ι (G.mult R ((eP R).symm j)) (gq R ((eP R).symm j))
      (mq R ((eP R).symm j))
  let c : FiniteGrammarCode := List.ofFn fun i ↦ row (eV.symm i)
  have hrow : ∀ R, rows c (ι R) = row R := by
    intro R
    have hne : row R ≠ [] := by
      rw [← List.length_pos_iff, List.length_ofFn]
      exact Fintype.card_pos
    have hget : c.getD (ι R) [] = row R := by
      have hi : ι R < c.length := by
        simp only [c, List.length_ofFn]
        exact (eV R).isLt
      rw [List.getD_eq_getElem _ _ hi]
      simp only [c, List.getElem_ofFn]
      congr
      exact eV.symm_apply_apply R
    unfold rows
    rw [hget]
    cases h : row R with
    | nil => exact absurd h hne
    | cons t l => rfl
  have hlen : ∀ R, Fintype.card (G.Production R) = (rows c (ι R)).length := fun R ↦ by
    rw [hrow, List.length_ofFn]
  let π : ∀ R, G.Production R ≃ (skeleton c).Production (ι R) := fun R ↦
    (eP R).trans (finCongr (hlen R))
  have hget : ∀ R p, (rows c (ι R)).get (π R p) = entryOf ι (G.mult R p) (gq R p) (mq R p) := by
    intro R p
    change (rows c (ι R)).get (finCongr (hlen R) (eP R p)) = _
    rw [List.get_of_eq (hrow R)]
    simp [row]
  refine ⟨c, ⟨ι, π, fun R p ↦ ?_⟩, fun R p ↦ ?_, fun R p ↦ ?_⟩
  · change (((rows c (ι R)).get (π R p)).1.map fun S ↦ Finsupp.single S 1).sum = _
    rw [hget, sum_map_single_entryOf]
  · change ((((rows c (ι R)).get (π R p)).2.1.1 + 1 : ℕ) : ℝ≥0) /
        (((rows c (ι R)).get (π R p)).2.1.2 + 1) = γ R p
    rw [hget, ← NNReal.coe_inj, hgq, ← ratCode_spec (hgq0 R p)]
    simp [entryOf]
  · have hsum : ((rows c (ι R)).map shareNumerator).sum ≤ 1 := by
      rw [← tsum_shareNumerator]
      calc ∑' p' : (skeleton c).Production (ι R), shareNumerator ((rows c (ι R)).get p')
          = ∑' p, m R p := by
            rw [← (π R).tsum_eq]
            exact tsum_congr fun p ↦ by rw [hget, shareNumerator_entryOf _ _ _ (hmq0 R p), hmq]
        _ = G.shareScale m R := (shareScale_apply m R).symm
        _ ≤ 1 := hms R
    change shareNumerator ((rows c (ι R)).get (π R p)) /
      max 1 (((rows c (ι R)).map shareNumerator).sum) = _
    rw [max_eq_left hsum, div_one, hget, shareNumerator_entryOf _ _ _ (hmq0 R p), hmq]

/-! ### The rows of the pricing output on the codes -/

/-- **The chart's row is computable on all codes**: the pricing output at the solved charge, read
as a family over the code, the rule and the position of a production, is computable, with no
productivity assumed. -/
theorem isComputable_pricingOutputRow :
    ENNReal.IsComputable (presentation.pricingOutputRow charge shares) := by
  refine ⟨presentation.isLowerSemicomputable_pricingOutputRow isComputableRow_charge
    isComputableRow_shares isUnnormalizedShares_shares hasChargeFloor_charge
    shareScale_shares_le_one, ?_⟩
  obtain ⟨U, hU, h⟩ := presentation.exists_isUpperSemicomputable_eq_pricingOutput
    isComputableRow_charge isComputableRow_shares isUnnormalizedShares_shares
    hasChargeFloor_charge shareScale_shares_le_one
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_isProductive
  let pc : FiniteGrammarCode × ℕ × ℕ → FracCode := fun q ↦
    bif f (q.1, q.2.1) then FracCode.ofNat 1 else FracCode.ofNat 0
  have hpc : Computable pc := Computable.cond
    (hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
    (Computable.const _) (Computable.const _)
  have hne : ∀ q, pc q ≠ none := fun q ↦ by
    simp only [pc]
    cases f (q.1, q.2.1) <;> simp [FracCode.ofNat]
  have heq := funext (presentation.pricingOutputRow_eq_indicator_mul (γ := charge) (m := shares)
    (g := fun q ↦ ENNReal.ofFracCode (pc q) * U q) fun c R p ↦ ?_)
  · rw [heq]
    exact (hU.ofFracCode_mul hpc hne).ofFracCode_mul presentation.computable_indicatorCode
      fun q ↦ by cases decide (q.2.2 < (presentation.refLists q.1 q.2.1).length) <;>
        simp [FracCode.ofNat]
  · have hfR : f (c, R) = true ↔ (skeleton c).IsProductive R :=
      (iff_of_eq (congrFun hfeq (c, R))).symm
    rw [presentation.pricingOutputRow_prodEquiv]
    by_cases hR : (skeleton c).IsProductive R
    · simp [pc, hfR.2 hR, h c R p hR, FracCode.ofNat]
    · have hf0 : f (c, R) = false := Bool.eq_false_iff.2 fun h ↦ hR (hfR.1 h)
      rw [pricingOutput_eq_zero_of_not_isProductive _ _ (fun S hS ↦
        (chargedLfp_eq_top_iff_not_isProductive (isUnnormalizedShares_shares c)
          (hasChargeFloor_charge c) (shareScale_shares_le_one c)).2 hS) hR]
      simp [pc, hf0, FracCode.ofNat]

end FiniteGrammarCode

end CountableSkeleton

/-! ### Every finite grammar of the library -/

namespace Skeleton

open CountableSkeleton FiniteGrammarCode

/-- **Every finite grammar with rational data is named by a code**: a finite skeleton,
priced at a positive rational charge and positive rational shares of share scale at most one
at every rule, embeds in the skeleton a code names, with the code's charge and shares the given
ones read on the countable skeleton (`Skeleton.toCountableCharge`, `Skeleton.toCountableShares`).
A rule is productive exactly when its image is; on a productive skeleton the least fixed point at
the image is the solved charge, and the chart at corresponding productions is the finite chart. -/
theorem exists_finiteGrammarCode {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : ∀ R p, ∃ q : ℚ, 0 < q ∧ γ R p = q)
    (hm : ∀ R p, ∃ q : ℚ, 0 < q ∧ m R p = q) (hms : ∀ R, G.shareScale m R ≤ 1) :
    ∃ (c : FiniteGrammarCode) (e : (G.toCountableSkeleton).RuleEmbedding (skeleton c)),
      (∀ R p, charge c (e.ruleEmb R) (e.productionEquiv R p) = G.toCountableCharge γ R p) ∧
      (∀ R p, shares c (e.ruleEmb R) (e.productionEquiv R p) = G.toCountableShares m R p) ∧
      (∀ R, (skeleton c).IsProductive (e.ruleEmb R) ↔ G.IsProductive R) ∧
      (G.Productive → ∀ R, (skeleton c).chargedLfp (charge c) (shares c) (e.ruleEmb R) =
        ENNReal.ofReal (G.chargedLfp γ m R)) ∧
      (G.Productive → ∀ R p, (skeleton c).chart (charge c) (shares c) (e.ruleEmb R)
        (e.productionEquiv R p) = ENNReal.ofReal (G.chart γ m R p)) := by
  have hγpos : G.IsPositiveCharge γ := fun R p ↦ by
    obtain ⟨q, hq, h⟩ := hγ R p
    rw [h]
    exact_mod_cast hq
  have hmpos : G.IsUnnormalizedShares m := fun R p ↦ by
    obtain ⟨q, hq, h⟩ := hm R p
    rw [h]
    exact_mod_cast hq
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R ↦ Nat.cast_pos.2 (G.n_pos R)
  obtain ⟨c, e, hc, hs⟩ := FiniteGrammarCode.exists_ruleEmbedding (G.toCountableSkeleton)
    (G.toCountableCharge γ) (G.toCountableShares m)
    (fun R p ↦ by
      obtain ⟨q, hq, h⟩ := hγ R p
      exact ⟨q, hq, by rw [← h]; exact Real.coe_toNNReal _ (hγpos R p).le⟩)
    (fun R p ↦ by
      obtain ⟨q, hq, h⟩ := hm R p
      refine ⟨q / G.n R, div_pos hq (Nat.cast_pos.2 (G.n_pos R)), ?_⟩
      rw [toCountableShares_apply, h]
      push_cast
      rw [ENNReal.ofReal_div_of_pos (hn R), ENNReal.ofReal_natCast])
    (fun R ↦ by
      rw [shareScale_toCountableShares (fun R p ↦ (hmpos R p).le)]
      exact ENNReal.ofReal_le_one.2 (hms R))
  refine ⟨c, e, hc, hs, fun R ↦ (e.isProductive_iff R).trans
    (isProductive_toCountableSkeleton_iff), fun hprod R ↦ ?_, fun hprod R p ↦ ?_⟩
  · rw [e.chargedLfp_ruleEmb hc hs, chargedLfp_toCountableSkeleton hprod hγpos hmpos]
  · rw [e.chart_ruleEmb hc hs, chart_apply,
      pricingOutput_chargedLfp_toCountableSkeleton hprod hγpos hmpos]

end Skeleton

end PricedGrammars
