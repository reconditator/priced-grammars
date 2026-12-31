/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CodedHypothesisRefutation
public import PricedGrammars.Countable.ComputablePricingOutput
public import PricedGrammars.Countable.FiniteGrammarCodes
public import PricedGrammars.Countable.SkeletonRuleEmbedding
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.List.GetD
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComparisonAtInfinity
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.FiniteGrammarCodeEmbedding
import PricedGrammars.Countable.FiniteGrammarCodeProductive
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# Finite grammars with rational data at every share scale

The codes of `PricedGrammars.Countable.FiniteGrammarCodes` name a finite grammar with positive
rational charges and positive rational share numerators. Here the share numerators of a code are
read as the shares themselves (`CountableSkeleton.FiniteGrammarCode.listedShares`), at whatever
share scale they sum to at a rule, below one, at one or above one. On every code whose skeleton is
productive, the least and the greatest fixed points of the pricing agree, and the solved charge
and the rows of the pricing output are computable, uniformly in the code. On every code, "the
fraction `q` names a floor of the charge" and "share scale at most one at every rule" are decided
by reading the code.

## Main definitions

* `CountableSkeleton.FiniteGrammarCode.listedShares` — the share numerators of a code as shares.

## Main results

* `CountableSkeleton.ComputablePresentation.exists_computable_brackets_pricingOutput_of_gfp_eq`
  — on a computable presentation, at computable rows and a positive rule floor, codes computable
  in the parameter, the rule, the position and the stage that bracket the pricing output at the
  least fixed point from below, and from above at a finite rule with finite shares and a positive
  charge, at every parameter where the greatest fixed point is the least. No share scale is
  assumed.
* `CountableSkeleton.FiniteGrammarCode.gfp_eq_chargedLfp_listedShares` — on a productive code,
  at any share scale, the greatest fixed point of the pricing is the least.
* `CountableSkeleton.FiniteGrammarCode.exists_isComputable_eq_chargedLfp_listedShares` — one
  computable family in the code and the rule equals the solved charge at the code's charge and
  share numerators on every productive code, at any share scale.
* `CountableSkeleton.FiniteGrammarCode.exists_isComputable_eq_pricingOutputRow_listedShares` —
  the same for the rows of the pricing output, in the code, the rule and the position.
* `CountableSkeleton.FiniteGrammarCode.exists_ruleEmbedding_listedShares` — every countable
  skeleton on finitely many rules, with finitely many productions at every rule, at a positive
  rational charge and positive rational shares of any share scale, embeds in the skeleton of a
  code with the code's charge and share numerators the given ones.
* `CountableSkeleton.ConfirmedHypothesisWitness.computablePred_isChargeFloorCode` — on every code,
  "the fraction names a charge floor" is decidable, jointly in the code and the fraction.
* `CountableSkeleton.ConfirmedHypothesisWitness.computablePred_forall_shareScale_le_one` — on every
  code, "share scale at most one at every rule" is decidable at the listed shares.

## Modeling decisions

* **The share numerators are the shares.** `listedShares` reads the share-numerator code `(a, b)`
  of a production as the share `(a + 1)/(b + 1)`, with no normalisation; where the share
  numerators of a rule sum to at most one it is the code's
  `CountableSkeleton.FiniteGrammarCode.shares` (`listedShares_eq_shares`). The rules past the
  code's list keep their one production with no references, charge one and share one.
* **Uniformity on a decidable domain.** The computability statements give one computable family
  over all codes that equals the solved charge (the rows of the pricing output) on every code
  whose skeleton is productive; productivity of a code is itself decidable
  (`computablePred_productive`, module
  `PricedGrammars.Countable.FiniteGrammarCodeProductive`). The family is the solved charge times
  the indicator of a productive code.
* **Why productivity.** At share scale above one a rule that is not productive may have a finite
  least fixed point while the greatest is `∞` (one rule `S → ⟨S⟩` at charge one and share two:
  `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.gfp_ne_chargedLfp`); on a productive
  code both are solved charges and they agree off the finitely many listed rules, so they are
  equal (`CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity`).

## Scope

* Codes whose skeleton is productive only. On a code with a rule that is not productive, at a share
  scale above one somewhere, the least fixed point is lower semicomputable
  (`CountableSkeleton.ComputablePresentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge`)
  and it is computable at every code, which is proved in another module
  (`CountableSkeleton.FiniteGrammarCode.isComputable_chargedLfp_listedShares`); at share scale at
  most one everywhere `CountableSkeleton.FiniteGrammarCode.isComputable_chargedLfp` covers every
  code.
* Productivity of the whole skeleton is assumed, not only of the rules reachable from a given
  rule. The two decidability statements assume neither productivity nor a bound on the share scale.
* The decidability statements are on codes of finite grammars. On families with infinitely many
  productions the charge floor and the bound on the share scale can fail to be recursively
  enumerable, which is not proved here:
  `CountableSkeleton.HaltingFloorChainWitness.not_rePred_isChargeFloorCode_dropCharge`,
  `ShareScaleNeverConfirmedWitness.not_rePred_forall_shareScale_raisedShares_le_one`.
* No statement that the values are rational or algebraic, and no rate or bit size of the
  approximations.

## Tags

finite grammar, code, computable presentation, share scale, solved charge, computable real,
charge floor, decidable hypothesis
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

open Computable in
/-- **Brackets of the pricing output wherever the two fixed points agree**: on a computable
presentation, at a charge and shares that are computable rows, under a positive rule floor in every
skeleton of the family, there are codes computable jointly in the parameter, the rule, the position
and the stage such that, at every parameter where the greatest fixed point of the pricing is the
least, the supremum of the first is the pricing output at the least fixed point, and the infimum of
the second is that output at every rule where the least fixed point is finite, at a production with
finite shares and a positive charge. No share scale is assumed. -/
theorem exists_computable_brackets_pricingOutput_of_gfp_eq (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a)) :
    ∃ lo hi : α × V × ℕ → ℕ → FracCode, Computable₂ lo ∧ Computable₂ hi ∧
      ∀ a, OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) = (G a).chargedLfp (γ a) (m a) →
        ∀ R (p : (G a).Production R),
          (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
            ⨆ j, ENNReal.ofFracCode (lo (a, R, P.prodEquiv a R p) j) ∧
          ((G a).chargedLfp (γ a) (m a) R ≠ ⊤ → m a R p ≠ ⊤ → 0 < γ a R p →
            (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
              ⨅ j, ENNReal.ofFracCode (hi (a, R, P.prodEquiv a R p) j)) := by
  obtain ⟨clo, hclo, hlo⟩ := P.exists_computable_iterate_zero hγ hm
  obtain ⟨chi, hchi, hhi⟩ := P.exists_computable_iterate_top hγ hm
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm''⟩ := hm
  let code : (α → ℕ × V → FracCode) → (α → ℕ × V → FracCode) → α × V × ℕ → ℕ → FracCode :=
    fun u v q j ↦ FracCode.div (FracCode.mul (cm q.1 q.2) (u q.1 (j, q.2.1)))
      (FracCode.add (cγ q.1 q.2)
        (FracCode.sum (((P.refLists q.1 q.2.1).getD q.2.2 []).map fun S ↦ v q.1 (j, S))))
  have hcode : ∀ {u v : α → ℕ × V → FracCode}, Computable₂ u → Computable₂ v →
      Computable₂ (code u v) := by
    intro u v hu hv
    have hlist : Computable fun y : (α × V × ℕ) × ℕ ↦
        (P.refLists y.1.1 y.1.2.1).getD y.1.2.2 [] :=
      (Primrec.list_getD []).to_comp.comp
        (P.computable_rows.comp (fst.comp fst) (fst.comp (snd.comp fst)))
        (snd.comp (snd.comp fst))
    have hv' : Computable₂ fun (y : (α × V × ℕ) × ℕ) (S : V) ↦ v y.1.1 (y.2, S) :=
      hv.comp (fst.comp (fst.comp fst)) ((snd.comp fst).pair snd)
    exact FracCode.primrec₂_div.to_comp.comp
      (FracCode.primrec₂_mul.to_comp.comp (hcm.comp (fst.comp fst) (snd.comp fst))
        (hu.comp (fst.comp fst) (snd.pair (fst.comp (snd.comp fst)))))
      (FracCode.primrec₂_add.to_comp.comp (hcγ.comp (fst.comp fst) (snd.comp fst))
        (FracCode.primrec_sum.to_comp.comp (list_map hlist hv')))
  have hval : ∀ (u v : α → ℕ × V → FracCode) (lo' hi' : α → ℕ → V → ℝ≥0∞),
      (∀ a j R, ENNReal.ofFracCode (u a (j, R)) = lo' a j R) →
      (∀ a j R, ENNReal.ofFracCode (v a (j, R)) = hi' a j R) →
      ∀ a R (p : (G a).Production R) j,
        ENNReal.ofFracCode (code u v (a, R, P.prodEquiv a R p) j) =
          m a R p * lo' a j R / (G a).prodCharge (γ a) (hi' a j) p := by
    intro u v lo' hi' hu hv a R p j
    simp only [code, ENNReal.ofFracCode_div, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add,
      ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, hu, hv, P.prodCharge_eq,
      P.prodRefList_eq_getD, hm'' a R p, hγ' a R p]
  refine ⟨code clo chi, code chi clo, hcode hclo hchi, hcode hchi hclo, fun a hgfp R p ↦ ?_⟩
  set Φ := (G a).chargedPhiAtShares (γ a) (m a)
  have hxlo : (G a).chargedLfp (γ a) (m a) = ⨆ j, Φ^[j] 0 := chargedLfp_eq_iSup_iterate (hRF a)
  have hxhi : (G a).chargedLfp (γ a) (m a) = ⨅ j, Φ^[j] ⊤ :=
    hgfp.symm.trans (gfp_eq_iInf_iterate_top _ _)
  have hmeet : ⨆ j, Φ^[j] 0 = ⨅ j, Φ^[j] ⊤ := hxlo.symm.trans hxhi
  refine ⟨?_, fun hfin hmR hγR ↦ ?_⟩
  · simp only [hval clo chi (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R)
      (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ R) hlo hhi a R p]
    rw [hxlo]
    exact pricingOutput_eq_iSup_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
      (antitone_iterate_top _ _) hmeet R p
  · simp only [hval chi clo (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ R)
      (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R) hhi hlo a R p]
    rw [hxhi] at hfin ⊢
    exact pricingOutput_eq_iInf_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
      (antitone_iterate_top _ _) hmeet hmR hfin hγR

end ComputablePresentation

namespace FiniteGrammarCode

/-- **The share numerators of a code as shares**: at a production, the positive rational
`(a + 1)/(b + 1)` of its share-numerator code, with no normalisation, so at any share scale. -/
def listedShares (c : FiniteGrammarCode) (R : ℕ) (p : (skeleton c).Production R) : ℝ≥0∞ :=
  shareNumerator ((rows c R).get p)

/-- The share numerators of a code are unnormalised shares. -/
theorem isUnnormalizedShares_listedShares (c : FiniteGrammarCode) :
    (skeleton c).IsUnnormalizedShares (listedShares c) :=
  fun _ _ ↦ ⟨shareNumerator_pos _, shareNumerator_ne_top _⟩

/-- The share scale of the share numerators at a rule is the sum of the share numerators of its
productions. -/
theorem shareScale_listedShares (c : FiniteGrammarCode) (R : ℕ) :
    (skeleton c).shareScale (listedShares c) R = ((rows c R).map shareNumerator).sum :=
  tsum_shareNumerator c R

/-- Where the share numerators of a rule sum to at most one they are the code's shares. -/
theorem listedShares_eq_shares {c : FiniteGrammarCode} {R : ℕ}
    (h : ((rows c R).map shareNumerator).sum ≤ 1) : listedShares c R = shares c R :=
  funext fun p ↦ (shares_eq_shareNumerator h p).symm

/-- The share numerators of a code are a computable row of the presentation. -/
theorem isComputableRow_listedShares : presentation.IsComputableRow listedShares := by
  let wc : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) → FracCode := fun t ↦ some (t.2.2.1 + 1, t.2.2.2)
  have hwc : Primrec wc := Primrec.option_some.comp (Primrec.pair
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine ⟨fun c Ri ↦ wc ((rows c Ri.1).getD Ri.2 terminalEntry), ?_, fun c R p ↦ ?_⟩
  · have ht : Primrec₂ fun (c : FiniteGrammarCode) (Ri : ℕ × ℕ) ↦
        (rows c Ri.1).getD Ri.2 terminalEntry :=
      ((Primrec.list_getD terminalEntry).comp (primrec₂_rows.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
    exact (hwc.comp ht).to_comp.to₂
  · simp only [listedShares, presentation]
    rw [List.getD_eq_getElem _ _ (by exact p.isLt)]
    rfl

/-- The charge a code names is positive. -/
theorem isPositiveCharge_charge (c : FiniteGrammarCode) :
    (skeleton c).IsPositiveCharge (charge c) :=
  fun R p ↦ by rw [charge]; positivity

/-- At the code's charge and share numerators the rule floor is positive. -/
theorem hasPositiveRuleFloor_listedShares (c : FiniteGrammarCode) :
    (skeleton c).HasPositiveRuleFloor (charge c) (listedShares c) :=
  hasPositiveRuleFloor_of_hasFiniteProductions (presentation.hasFiniteProductions c)
    (isPositiveCharge_charge c) fun _ _ ↦ shareNumerator_ne_top _

/-- At a rule past the code's list the pricing takes the same value at every vector: its one
production has no references. -/
theorem chargedPhiAtShares_of_length_le (c : FiniteGrammarCode) {R : ℕ} (hR : c.length ≤ R)
    (x y : ℕ → ℝ≥0∞) :
    (skeleton c).chargedPhiAtShares (charge c) (listedShares c) x R =
      (skeleton c).chargedPhiAtShares (charge c) (listedShares c) y R := by
  have hnil : ∀ t ∈ rows c R, t.1 = [] := by
    rw [rows_of_length_le hR]
    simp [terminalEntry]
  have hmult : ∀ p : (skeleton c).Production R, (skeleton c).mult R p = 0 := fun p ↦ by
    change (((rows c R).get p).1.map fun S ↦ Finsupp.single S 1).sum = 0
    rw [hnil _ (List.get_mem _ p)]
    rfl
  change (∑' p, _ / (skeleton c).prodCharge (charge c) x p)⁻¹ =
    (∑' p, _ / (skeleton c).prodCharge (charge c) y p)⁻¹
  simp [prodCharge, hmult]

/-- **On a productive code the two fixed points agree at any share scale**: the greatest fixed
point of the pricing at the code's charge and share numerators is the least. -/
theorem gfp_eq_chargedLfp_listedShares {c : FiniteGrammarCode} (hc : (skeleton c).Productive) :
    OrderHom.gfp ((skeleton c).chargedPhiAtShares (charge c) (listedShares c)) =
      (skeleton c).chargedLfp (charge c) (listedShares c) := by
  have hx := isSolvedCharge_chargedLfp hc (isUnnormalizedShares_listedShares c)
    (hasPositiveRuleFloor_listedShares c)
  have hy := isSolvedCharge_gfp hc (isUnnormalizedShares_listedShares c)
    (hasPositiveRuleFloor_listedShares c)
  refine hy.eq_of_agreeAtInfinity (isPositiveCharge_charge c)
    (isUnnormalizedShares_listedShares c) hx fun a ha ↦ ?_
  refine Filter.eventually_cofinite.2 ((Set.finite_Iio c.length).subset fun R hR ↦ ?_)
  by_contra hlt
  have hle : c.length ≤ R := not_lt.1 hlt
  have heq : OrderHom.gfp ((skeleton c).chargedPhiAtShares (charge c) (listedShares c)) R =
      (skeleton c).chargedLfp (charge c) (listedShares c) R := by
    rw [← hy.fixed, ← hx.fixed]
    exact chargedPhiAtShares_of_length_le c hle _ _
  simp only [Set.mem_ofPred_eq, heq] at hR
  exact hR ⟨mul_le_of_le_one_left' ha.le, mul_le_of_le_one_left' ha.le⟩

/-- The fraction code of the indicator of the productive codes. -/
theorem exists_computable_productiveCode :
    ∃ pc : FiniteGrammarCode → FracCode, Computable pc ∧ (∀ c, pc c ≠ none) ∧
      (∀ c, (skeleton c).Productive → ENNReal.ofFracCode (pc c) = 1) ∧
      ∀ c, ¬ (skeleton c).Productive → ENNReal.ofFracCode (pc c) = 0 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_productive
  refine ⟨fun c ↦ bif f c then FracCode.ofNat 1 else FracCode.ofNat 0,
    Computable.cond hf (Computable.const _) (Computable.const _), fun c ↦ ?_, fun c h ↦ ?_,
    fun c h ↦ ?_⟩
  · cases hfc : f c <;> simp [hfc, FracCode.ofNat]
  · have : f c = true := (iff_of_eq (congrFun hfeq c)).1 h
    simp [this, ENNReal.ofFracCode_ofNat]
  · have : f c = false := Bool.eq_false_iff.2 fun h' ↦ h ((iff_of_eq (congrFun hfeq c)).2 h')
    simp [this, ENNReal.ofFracCode_ofNat]

/-- **The solved charge of a productive finite grammar is computable at any share scale,
uniformly in the code**: one computable family in the code and the rule equals the least fixed
point of the pricing at the code's charge and share numerators at every rule of every code whose
skeleton is productive. -/
theorem exists_isComputable_eq_chargedLfp_listedShares :
    ∃ f : FiniteGrammarCode × ℕ → ℝ≥0∞, ENNReal.IsComputable f ∧
      ∀ c, (skeleton c).Productive → ∀ R,
        f (c, R) = (skeleton c).chargedLfp (charge c) (listedShares c) R := by
  classical
  obtain ⟨pc, hpc, hne, h1, h0⟩ := exists_computable_productiveCode
  have hL := presentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge
    isComputableRow_charge isComputableRow_listedShares isPositiveCharge_charge
    fun _ _ _ ↦ shareNumerator_ne_top _
  have hU := presentation.isUpperSemicomputable_gfp isComputableRow_charge
    isComputableRow_listedShares
  have hpc' : Computable fun q : FiniteGrammarCode × ℕ ↦ pc q.1 := hpc.comp Computable.fst
  refine ⟨fun q ↦ ENNReal.ofFracCode (pc q.1) *
    (skeleton q.1).chargedLfp (charge q.1) (listedShares q.1) q.2,
    ⟨hL.ofFracCode_mul hpc', ?_⟩, fun c hc R ↦ by simp [h1 c hc]⟩
  have heq : (fun q : FiniteGrammarCode × ℕ ↦ ENNReal.ofFracCode (pc q.1) *
      (skeleton q.1).chargedLfp (charge q.1) (listedShares q.1) q.2) =
      fun q ↦ ENNReal.ofFracCode (pc q.1) *
        OrderHom.gfp ((skeleton q.1).chargedPhiAtShares (charge q.1) (listedShares q.1)) q.2 := by
    funext q
    by_cases h : (skeleton q.1).Productive
    · rw [gfp_eq_chargedLfp_listedShares h]
    · simp [h0 _ h]
  rw [heq]
  exact hU.ofFracCode_mul hpc' fun q ↦ hne q.1

/-- **The rows of the pricing output of a productive finite grammar are computable at any share
scale, uniformly in the code**: one computable family in the code, the rule and the position equals
the pricing output at the solved charge, at the code's charge and share numerators, at every code
whose skeleton is productive. -/
theorem exists_isComputable_eq_pricingOutputRow_listedShares :
    ∃ f : FiniteGrammarCode × ℕ × ℕ → ℝ≥0∞, ENNReal.IsComputable f ∧
      ∀ c, (skeleton c).Productive → ∀ R k,
        f (c, R, k) = presentation.pricingOutputRow charge listedShares (c, R, k) := by
  classical
  obtain ⟨pc, hpc, hne, h1, h0⟩ := exists_computable_productiveCode
  obtain ⟨lo, hi, hlo, hhi, h⟩ := presentation.exists_computable_brackets_pricingOutput_of_gfp_eq
    isComputableRow_charge isComputableRow_listedShares hasPositiveRuleFloor_listedShares
  have hpc' : Computable fun q : FiniteGrammarCode × ℕ × ℕ ↦ pc q.1 := hpc.comp Computable.fst
  have hind := presentation.computable_indicatorCode
  have hindne : ∀ q : FiniteGrammarCode × ℕ × ℕ,
      (bif decide (q.2.2 < (presentation.refLists q.1 q.2.1).length) then FracCode.ofNat 1
        else FracCode.ofNat 0) ≠ none := fun q ↦ by
    cases decide (q.2.2 < (presentation.refLists q.1 q.2.1).length) <;> simp [FracCode.ofNat]
  set f : FiniteGrammarCode × ℕ × ℕ → ℝ≥0∞ := fun q ↦
    ENNReal.ofFracCode (pc q.1) * presentation.pricingOutputRow charge listedShares q with hf
  have hrow : ∀ g : FiniteGrammarCode × ℕ × ℕ → ℝ≥0∞, (∀ c, (skeleton c).Productive →
      ∀ R (p : (skeleton c).Production R),
        (skeleton c).pricingOutput (charge c) (listedShares c)
          ((skeleton c).chargedLfp (charge c) (listedShares c)) R p =
            g (c, R, presentation.prodEquiv c R p)) →
      f = fun q ↦ ENNReal.ofFracCode (pc q.1) * (ENNReal.ofFracCode
        (bif decide (q.2.2 < (presentation.refLists q.1 q.2.1).length) then FracCode.ofNat 1
          else FracCode.ofNat 0) * g q) := by
    intro g hg
    funext q
    by_cases hc : (skeleton q.1).Productive
    · simp only [hf]
      rw [presentation.pricingOutputRow_eq_indicator_mul (γ := charge) (m := listedShares)
        (g := fun q ↦ if (skeleton q.1).Productive then g q else
          presentation.pricingOutputRow charge listedShares q) (fun c R p ↦ ?_) q, if_pos hc]
      by_cases hc' : (skeleton c).Productive
      · rw [if_pos hc', presentation.pricingOutputRow_prodEquiv]
        exact hg c hc' R p
      · rw [if_neg hc']
    · simp [hf, h0 _ hc]
  refine ⟨f, ⟨?_, ?_⟩, fun c hc R k ↦ by simp [hf, h1 c hc]⟩
  · rw [hrow (fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j))
      fun c hc R p ↦ (h c (gfp_eq_chargedLfp_listedShares hc) R p).1]
    exact ((show ENNReal.IsLowerSemicomputable fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j) from
      ⟨lo, hlo, fun _ ↦ rfl⟩).ofFracCode_mul hind).ofFracCode_mul hpc'
  · have hfin : ∀ c, (skeleton c).Productive → ∀ R,
        (skeleton c).chargedLfp (charge c) (listedShares c) R ≠ ⊤ := fun c hc ↦
      (isSolvedCharge_chargedLfp hc (isUnnormalizedShares_listedShares c)
        (hasPositiveRuleFloor_listedShares c)).ne_top
    rw [hrow (fun q ↦ ⨅ j, ENNReal.ofFracCode (hi q j)) fun c hc R p ↦
      (h c (gfp_eq_chargedLfp_listedShares hc) R p).2 (hfin c hc R) (shareNumerator_ne_top _)
        (isPositiveCharge_charge c R p)]
    exact ((show ENNReal.IsUpperSemicomputable fun q ↦ ⨅ j, ENNReal.ofFracCode (hi q j) from
      ⟨hi, hhi, fun _ ↦ rfl⟩).ofFracCode_mul hind hindne).ofFracCode_mul hpc' fun q ↦ hne q.1

/-- **Every finite grammar with positive rational data at any share scale is named by a code**:
every countable skeleton on finitely many rules with finitely many productions at every rule,
priced at a positive rational charge and positive rational shares, embeds in the skeleton a code
names, with the code's charge and share numerators equal to the given ones at corresponding
productions. -/
theorem exists_ruleEmbedding_listedShares {V : Type*} (G : CountableSkeleton V) [Finite V]
    [∀ R, Finite (G.Production R)] (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (hγ : ∀ R p, ∃ q : ℚ, 0 < q ∧ (γ R p : ℝ) = q)
    (hm : ∀ R p, ∃ q : ℚ, 0 < q ∧ m R p = ENNReal.ofReal q) :
    ∃ (c : FiniteGrammarCode) (e : G.RuleEmbedding (skeleton c)),
      (∀ R p, charge c (e.ruleEmb R) (e.productionEquiv R p) = γ R p) ∧
      ∀ R p, listedShares c (e.ruleEmb R) (e.productionEquiv R p) = m R p := by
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
  · change shareNumerator ((rows c (ι R)).get (π R p)) = _
    rw [hget, shareNumerator_entryOf _ _ _ (hmq0 R p), hmq]

end FiniteGrammarCode

namespace ConfirmedHypothesisWitness

open FiniteGrammarCode

/-- **On finite grammars given by a code, "the fraction names a charge floor" is decidable**,
uniformly in the code and the fraction. -/
theorem computablePred_isChargeFloorCode :
    ComputablePred fun x : FiniteGrammarCode × FracCode ↦
      (skeleton x.1).IsChargeFloorCode (charge x.1) x.2 := by
  have hcode : Primrec fun t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) ↦
      (some (t.2.1.1 + 1, t.2.1.2) : FracCode) := Primrec.option_some.comp (Primrec.pair
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hrow : Computable₂ fun (x : FiniteGrammarCode × FracCode) (R : ℕ) ↦
      (rows x.1 R).all fun t ↦ FracCode.ble x.2 (some (t.2.1.1 + 1, t.2.1.2)) :=
    Computable.list_all (primrec₂_rows.to_comp.comp (Computable.fst.comp Computable.fst)
      Computable.snd) (FracCode.primrec₂_ble.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (hcode.to_comp.comp Computable.snd)).to₂
  refine ComputablePred.computable_iff.2 ⟨fun x ↦
    (FracCode.blt (FracCode.ofNat 0) x.2 && FracCode.blt x.2 none) &&
      (List.range (x.1.length + 1)).all fun R ↦
        (rows x.1 R).all fun t ↦ FracCode.ble x.2 (some (t.2.1.1 + 1, t.2.1.2)),
    Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (FracCode.primrec₂_blt.to_comp.comp (Computable.const _) Computable.snd)
      (FracCode.primrec₂_blt.to_comp.comp Computable.snd (Computable.const none)))
      (Computable.list_all (Primrec.list_range.to_comp.comp
        (Computable.succ.comp (Computable.list_length.comp Computable.fst))) hrow), ?_⟩
  funext x
  obtain ⟨c, q⟩ := x
  have hR : ∀ R, (∀ p, ENNReal.ofFracCode q ≤ charge c R p) ↔
      ∀ t ∈ rows c R, ENNReal.ofFracCode q ≤ ENNReal.ofFracCode (some (t.2.1.1 + 1, t.2.1.2)) :=
    fun R ↦ by
      rw [List.forall_mem_iff_get]
      refine forall_congr' fun p ↦ ?_
      rw [ENNReal.ofFracCode_some_eq_coe]
      rfl
  rw [eq_iff_iff, IsChargeFloorCode]
  simp only [Bool.and_eq_true, FracCode.blt_iff, ENNReal.ofFracCode_ofNat, Nat.cast_zero,
    pos_iff_ne_zero, ENNReal.ofFracCode_none, lt_top_iff_ne_top, List.all_eq_true, List.mem_range,
    FracCode.ble_iff, and_assoc, hR]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h R _ ↦ h R, fun h R ↦ ?_⟩
  rcases lt_or_ge R c.length with hlt | hge
  · exact h R (hlt.trans (Nat.lt_succ_self _))
  · rw [rows_of_length_le hge, ← rows_of_length_le le_rfl]
    exact h c.length (Nat.lt_succ_self _)

/-- **On finite grammars given by a code, "share scale at most one at every rule" is decidable** at
the listed shares, uniformly in the code. -/
theorem computablePred_forall_shareScale_le_one :
    ComputablePred fun c : FiniteGrammarCode ↦
      ∀ R, (skeleton c).shareScale (listedShares c) R ≤ 1 := by
  let wc : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) → FracCode := fun t ↦ some (t.2.2.1 + 1, t.2.2.2)
  have hwc : Primrec wc := Primrec.option_some.comp (Primrec.pair
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let f : FiniteGrammarCode → ℕ → Bool := fun c R ↦
    FracCode.ble (FracCode.sum ((rows c R).map wc)) (FracCode.ofNat 1)
  have hf : Computable₂ f := (FracCode.primrec₂_ble.comp (FracCode.primrec_sum.comp
    (Primrec.list_map primrec₂_rows (hwc.comp Primrec.snd).to₂)) (Primrec.const _)).to_comp.to₂
  have hiff : ∀ c R, f c R = true ↔ (skeleton c).shareScale (listedShares c) R ≤ 1 :=
    fun c R ↦ by
      rw [shareScale_listedShares]
      simp only [f, FracCode.ble_iff, ENNReal.ofFracCode_sum, List.map_map,
        ENNReal.ofFracCode_ofNat, Nat.cast_one]
      rfl
  refine ComputablePred.computable_iff.2 ⟨fun c ↦ (List.range c.length).all (f c),
    Computable.list_all (Primrec.list_range.to_comp.comp Computable.list_length) hf, ?_⟩
  funext c
  rw [eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, hiff]
  refine ⟨fun h R _ ↦ h R, fun h R ↦ ?_⟩
  rcases lt_or_ge R c.length with hlt | hge
  · exact h R hlt
  · rw [shareScale_listedShares, rows_of_length_le hge]
    simp [shareNumerator, terminalEntry]

end ConfirmedHypothesisWitness

end CountableSkeleton

end PricedGrammars
