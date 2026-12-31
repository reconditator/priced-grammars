/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The pricing output on a computable presentation

On a computable presentation of a family of countable skeletons, at a charge and shares that are
computable rows, under a charge floor and at unnormalised shares of share scale at most one, the
pricing output at the solved charge — the chart's row — is read as a family over the parameter, the
rule and the position of the production. It is bracketed by the iterates of the charged operator
from `0` and from `∞`, which are computable: `m_p·lo_j(R)/γ_{hi_j}(p)` has the row as its supremum
at every rule, and `m_p·hi_j(R)/γ_{lo_j}(p)` has it as its infimum at every productive rule, where
the solved charge is finite. So the row is lower semicomputable at every rule, approached from above
at the productive rules, and computable on a family of productive skeletons.

## Main definitions

* `CountableSkeleton.ComputablePresentation.pricingOutputRow` — the pricing output at the solved
  charge as a family over the parameter, the rule and the position of a production (`0` past the
  end of the rule's list).

## Main results

* `CountableSkeleton.pricingOutput_eq_iInf_of_monotone_of_antitone` — where a monotone `lo` and
  an antitone `hi` have the same limit `x`, finite at the rule, at shares finite at the
  production and a positive charge of the production, the pricing output at `x` is the infimum
  of `m_p·hi_j(R)/γ_{lo_j}(p)`.
* `CountableSkeleton.ComputablePresentation.isLowerSemicomputable_pricingOutputRow` — under a
  charge floor at share scale at most one, the row is lower semicomputable, at every rule.
* `CountableSkeleton.ComputablePresentation.exists_isUpperSemicomputable_eq_pricingOutput` —
  under the same hypotheses, one upper semicomputable family agrees with the row at every
  production of every productive rule.
* `CountableSkeleton.ComputablePresentation.isComputable_pricingOutputRow` — on a family of
  productive skeletons, under the same hypotheses, the row is computable.

## Modeling decisions

* **The row as a family.** A computable presentation numbers the productions of a rule by the
  positions of its list of reference lists; `pricingOutputRow` reads the pricing output at the
  production of position `k` and is `0` at a position past the end, which a machine detects from
  the list.
* **Hypotheses.** They are those of
  `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp`: computable rows for the
  charge and the shares, unnormalised shares, a charge floor and share scale at most one in every
  skeleton of the family. No productivity is assumed for the lower side.
* **Productive rules.** The upper side is stated where the rule is productive, as a family that
  agrees with the row there: productivity of a rule is not computable on a computable presentation
  (`CountableSkeleton.ComputablePresentationWitness.isProductive_codeChain_re_not_computable`), and
  on the code chains the row read at every rule is not upper semicomputable
  (`not_isUpperSemicomputable_pricingOutput_codeChain`, in the same namespace).

## Scope

The semicomputability statements need the charge floor and the share scale at most one: the iterates
from `0` and from `∞` are compared under them, and without either the row need not be lower
semicomputable (`PricedGrammars.Witness.CountablePricingOutputRowWitness`). Rules with infinitely
many productions are outside a computable presentation. The row is the one at the least fixed point.

## Tags

countable skeleton, computable presentation, pricing output, chart, lower semicomputable, upper
semicomputable, computable, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section Order

variable {V : Type*} {G : CountableSkeleton V}

/-- **The pricing output is approached from above by bracketed rows**: where a monotone sequence
`lo` and an antitone sequence `hi` of vectors have the same limit `x`, finite at the rule `R`, at
shares finite at `p` and a positive charge of `p`, the pricing output at `x` is the infimum of the
rows `m_p·hi_j(R)/γ_{lo_j}(p)`. -/
theorem pricingOutput_eq_iInf_of_monotone_of_antitone (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {lo hi : ℕ → V → ℝ≥0∞} (hlo : Monotone lo)
    (hhi : Antitone hi) (h : ⨆ j, lo j = ⨅ j, hi j) {R : V} {p : G.Production R}
    (hm : m R p ≠ ⊤) (hx : (⨅ j, hi j) R ≠ ⊤) (hγ : 0 < γ R p) :
    G.pricingOutput γ m (⨅ j, hi j) R p = ⨅ j, m R p * hi j R / G.prodCharge γ (lo j) p := by
  have h2 : G.prodCharge γ (⨅ j, hi j) p = ⨆ j, G.prodCharge γ (lo j) p := by
    rw [← h, prodCharge_iSup γ hlo p]
  have hx' : ∃ j, m R p * hi j R ≠ ⊤ := by
    have := hx.lt_top
    rw [iInf_apply, iInf_lt_iff] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨j, ENNReal.mul_ne_top hm hj.ne⟩
  have hg : ∃ j, (G.prodCharge γ (lo j) p)⁻¹ ≠ ⊤ :=
    ⟨0, ENNReal.inv_ne_top.2 (prodCharge_pos _ hγ).ne'⟩
  simp only [pricingOutput, div_eq_mul_inv]
  rw [h2, ENNReal.inv_iSup, iInf_apply,
    ENNReal.mul_iInf' (fun h ↦ absurd h hm) fun _ ↦ inferInstance]
  refine ENNReal.iInf_mul_iInf hx' hg fun i j ↦ ⟨max i j, ?_⟩
  exact mul_le_mul' (mul_le_mul' le_rfl (hhi (le_max_left i j) R))
    (ENNReal.inv_le_inv.2 (prodCharge_mono γ (hlo (le_max_right i j)) p))

end Order

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **The chart's row on a computable presentation**: the pricing output at the solved charge,
as a family over the parameter `a`, the rule `R` and the position `k` of a production in the
rule's list of reference lists; `0` at a position past the end of the list. -/
def pricingOutputRow (P : ComputablePresentation G) (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (m : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × V × ℕ) : ℝ≥0∞ :=
  if h : q.2.2 < (P.refLists q.1 q.2.1).length then
    (G q.1).pricingOutput (γ q.1) (m q.1) ((G q.1).chargedLfp (γ q.1) (m q.1)) q.2.1
      ((P.prodEquiv q.1 q.2.1).symm ⟨q.2.2, h⟩)
  else 0

/-- The row read at the position of a production is the pricing output at that production. -/
theorem pricingOutputRow_prodEquiv (P : ComputablePresentation G) (a : α) (R : V)
    (p : (G a).Production R) :
    P.pricingOutputRow γ m (a, R, P.prodEquiv a R p) =
      (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p := by
  simp [pricingOutputRow]

/-- The row is `0` past the end of the rule's list. -/
theorem pricingOutputRow_of_le (P : ComputablePresentation G) {q : α × V × ℕ}
    (h : (P.refLists q.1 q.2.1).length ≤ q.2.2) : P.pricingOutputRow γ m q = 0 := by
  simp [pricingOutputRow, not_lt.2 h]

open Computable in
/-- **The bracketing rows are named by computable codes**: on a computable presentation, at a charge
and shares that are computable rows, under a charge floor at unnormalised shares of share scale at
most one, there are codes computable jointly in the parameter, the rule, the position and the stage
`j` that name lower bounds whose supremum is the pricing output at every rule and, at every
productive rule, upper bounds whose infimum is the pricing output. -/
theorem exists_computable_brackets_pricingOutput (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ∃ lo hi : α × V × ℕ → ℕ → FracCode, Computable₂ lo ∧ Computable₂ hi ∧
      ∀ a R (p : (G a).Production R),
        (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
          ⨆ j, ENNReal.ofFracCode (lo (a, R, P.prodEquiv a R p) j) ∧
        ((G a).IsProductive R →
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
  refine ⟨code clo chi, code chi clo, hcode hclo hchi, hcode hchi hclo, fun a R p ↦ ?_⟩
  set Φ := (G a).chargedPhiAtShares (γ a) (m a)
  have hxlo : (G a).chargedLfp (γ a) (m a) = ⨆ j, Φ^[j] 0 :=
    chargedLfp_eq_iSup_iterate ((hfl a).hasPerRuleChargeFloor.hasPositiveRuleFloor fun R ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (hms a R))
  have hxhi : (G a).chargedLfp (γ a) (m a) = ⨅ j, Φ^[j] ⊤ :=
    (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one (hm' a) (hfl a)
      (hms a)).symm.trans (gfp_eq_iInf_iterate_top _ _)
  have hmeet : ⨆ j, Φ^[j] 0 = ⨅ j, Φ^[j] ⊤ := hxlo.symm.trans hxhi
  refine ⟨?_, fun hR ↦ ?_⟩
  · simp only [hval clo chi (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R)
      (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ R) hlo hhi a R p]
    rw [hxlo]
    exact pricingOutput_eq_iSup_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
      (antitone_iterate_top _ _) hmeet R p
  · simp only [hval chi clo (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] ⊤ R)
      (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R) hhi hlo a R p]
    have hfin : (⨅ j, Φ^[j] ⊤) R ≠ ⊤ := by
      rw [← hxhi, Ne, chargedLfp_eq_top_iff_not_isProductive (hm' a) (hfl a) (hms a),
        not_not]
      exact hR
    obtain ⟨c, hc, hle⟩ := hfl a
    rw [hxhi]
    exact pricingOutput_eq_iInf_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
      (antitone_iterate_top _ _) hmeet ((hm' a R p).2) hfin
      (lt_of_lt_of_le hc (hle R p))

/-- The indicator of the positions inside a rule's list is named by computable codes. -/
theorem computable_indicatorCode (P : ComputablePresentation G) :
    Computable fun q : α × V × ℕ ↦
      (bif decide (q.2.2 < (P.refLists q.1 q.2.1).length) then FracCode.ofNat 1
        else FracCode.ofNat 0) :=
  Computable.cond (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.list_length.comp (P.computable_rows.comp Computable.fst
        (Computable.fst.comp Computable.snd))))
    (Computable.const _) (Computable.const _)

/-- The row is the indicator of the positions inside the list times any family agreeing with it
at the positions of productions. -/
theorem pricingOutputRow_eq_indicator_mul (P : ComputablePresentation G) {g : α × V × ℕ → ℝ≥0∞}
    (hg : ∀ a R (p : (G a).Production R), P.pricingOutputRow γ m (a, R, P.prodEquiv a R p) =
      g (a, R, P.prodEquiv a R p)) (q : α × V × ℕ) :
    P.pricingOutputRow γ m q = ENNReal.ofFracCode
      (bif decide (q.2.2 < (P.refLists q.1 q.2.1).length) then FracCode.ofNat 1
        else FracCode.ofNat 0) * g q := by
  obtain ⟨a, R, k⟩ := q
  by_cases hk : k < (P.refLists a R).length
  · have := hg a R ((P.prodEquiv a R).symm ⟨k, hk⟩)
    simp only [Equiv.apply_symm_apply] at this
    simp [hk, this]
  · simp [hk, P.pricingOutputRow_of_le (γ := γ) (m := m) (q := (a, R, k)) (not_lt.1 hk)]

/-- **The chart's row is lower semicomputable at every rule**: on a computable presentation, at a
charge and shares that are computable rows, under a charge floor at unnormalised shares of share
scale at most one, the pricing output at the solved charge is lower semicomputable as a family
over the parameter, the rule and the position. -/
theorem isLowerSemicomputable_pricingOutputRow (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsLowerSemicomputable (P.pricingOutputRow γ m) := by
  obtain ⟨lo, _hi, hlo, _hhi, h⟩ := P.exists_computable_brackets_pricingOutput hγ hm hm' hfl hms
  have hL : ENNReal.IsLowerSemicomputable fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j) :=
    ⟨lo, hlo, fun _ ↦ rfl⟩
  have heq := funext (P.pricingOutputRow_eq_indicator_mul (γ := γ) (m := m)
    (g := fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j))
    fun a R p ↦ (P.pricingOutputRow_prodEquiv a R p).trans (h a R p).1)
  rw [heq]
  exact hL.ofFracCode_mul P.computable_indicatorCode

/-- **The chart's row is approached from above at productive rules**: on a computable presentation,
at a charge and shares that are computable rows, under a charge floor at unnormalised shares of
share scale at most one, one upper semicomputable family over the parameter, the rule and the
position agrees with the pricing output at the solved charge at every production of every productive
rule. -/
theorem exists_isUpperSemicomputable_eq_pricingOutput (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ∃ U : α × V × ℕ → ℝ≥0∞, ENNReal.IsUpperSemicomputable U ∧
      ∀ a R (p : (G a).Production R), (G a).IsProductive R →
        U (a, R, P.prodEquiv a R p) =
          (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p := by
  obtain ⟨_lo, hi, _hlo, hhi, h⟩ := P.exists_computable_brackets_pricingOutput hγ hm hm' hfl hms
  exact ⟨fun q ↦ ⨅ j, ENNReal.ofFracCode (hi q j), ⟨hi, hhi, fun _ ↦ rfl⟩,
    fun a R p hR ↦ ((h a R p).2 hR).symm⟩

/-- **On productive skeletons the chart's row is computable**: on a computable presentation of a
family of productive skeletons, at a charge and shares that are computable rows, under a charge
floor at unnormalised shares of share scale at most one, the pricing output at the solved charge
is computable as a family over the parameter, the rule and the position. -/
theorem isComputable_pricingOutputRow (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) (hprod : ∀ a, (G a).Productive) :
    ENNReal.IsComputable (P.pricingOutputRow γ m) := by
  refine ⟨P.isLowerSemicomputable_pricingOutputRow hγ hm hm' hfl hms, ?_⟩
  obtain ⟨U, hU, h⟩ := P.exists_isUpperSemicomputable_eq_pricingOutput hγ hm hm' hfl hms
  have heq := funext (P.pricingOutputRow_eq_indicator_mul (γ := γ) (m := m) (g := U)
    fun a R p ↦ (P.pricingOutputRow_prodEquiv a R p).trans (h a R p (hprod a R)).symm)
  rw [heq]
  exact hU.ofFracCode_mul P.computable_indicatorCode fun q ↦ by
    cases decide (q.2.2 < (P.refLists q.1 q.2.1).length) <;> simp [FracCode.ofNat]

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
