/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputableHarmonicPart
import PricedGrammars.Countable.ComputablePricingOutput
import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
import PricedGrammars.Countable.EnumeratedComputablePricing
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The pricing output on an enumerated presentation

On an enumerated presentation of a family of countable skeletons a rule may have infinitely many
productions. At a charge and shares that are computable rows, at unnormalised shares of share
scale at most one, under a charge floor given as a computable fraction code and with the share
scale upper semicomputable, the solved charge is computable
(`CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp`). Its lower and upper codes
bracket the pricing output at the solved charge — the chart's row — read as a family over the
parameter, the rule and the number of the production: `m_p·lo_j(R)/γ_{hi_j}(p)` rises to the row
at every rule, and `m_p·hi_j(R)/γ_{lo_j}(p)` falls to it at every productive rule. So the row is
lower semicomputable, approached from above at the productive rules, and computable on a family
of productive skeletons; the expected charge of the row is lower semicomputable, and the solved
charge minus it is upper semicomputable.

## Main definitions

* `CountableSkeleton.EnumeratedPresentation.comp` — an enumerated presentation read along a
  computable change of parameter.
* `CountableSkeleton.EnumeratedPresentation.pricingOutputRow` — the pricing output at the solved
  charge as a family over the parameter, the rule and the number of a production (`0` at a number
  that names no production).

## Main results

* `CountableSkeleton.EnumeratedPresentation.exists_computable_brackets_pricingOutput` — computable
  codes whose rows rise to the pricing output at the solved charge at every rule, monotonically, and
  codes whose rows have it as their infimum at every productive rule.
* `CountableSkeleton.EnumeratedPresentation.isLowerSemicomputable_pricingOutputRow` — the row is
  lower semicomputable, at every rule.
* `CountableSkeleton.EnumeratedPresentation.exists_isUpperSemicomputable_eq_pricingOutput` — one
  upper semicomputable family agrees with the row at every production of every productive rule.
* `CountableSkeleton.EnumeratedPresentation.isComputable_pricingOutputRow` — on a family of
  productive skeletons the row is computable.
* `CountableSkeleton.EnumeratedPresentation.isLowerSemicomputable_expectedCharge_pricingOutput` —
  the expected charge of the row is lower semicomputable.
* `CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp_sub_expectedCharge` —
  the solved charge minus the expected charge of the row is upper semicomputable.

All of them assume: the charge and the shares computable rows, unnormalised shares of share scale
at most one at every rule, a charge floor given at every parameter by a fraction code computable
in the parameter, positive and finite, and the share scale upper semicomputable uniformly in the
parameter and the rule.

## Modeling decisions

* **The row as a family.** An enumerated presentation numbers the productions of a rule by the
  numbers at which its enumeration names a list; `pricingOutputRow` reads the pricing output at
  the production of number `k` and is `0` at a number naming none, which a machine detects from
  the enumeration.
* **Hypotheses.** They are those of
  `CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp`, whose lower and upper codes
  of the solved charge are the brackets' ingredients; no productivity is assumed except where a
  statement names it.
* **Productive rules.** As on a computable presentation
  (`CountableSkeleton.ComputablePresentation.exists_isUpperSemicomputable_eq_pricingOutput`), the
  upper side is stated where the rule is productive, as a family agreeing with the row there.
* **The expected charge.** It is read through `CountableSkeleton.EnumeratedPresentation.comp`
  over the parameter and the stage of the lower bracket, whose rows are computable, and the
  supremum over the stage.

## Scope

The statements need the charge floor as a code, the share scale at most one and upper
semicomputable, and unnormalised shares: the lower and the upper codes of the solved
charge are built under them. Without the code of the floor, or without the upper bound of the share
scale, the row need not be lower semicomputable
(`PricedGrammars.Witness.CountablePricingOutputRowWitness`) nor the gap to the expected charge upper
semicomputable (`PricedGrammars.Witness.CountableForkGapWitness`). The row is the one at the least
fixed point; the approximations come with no rate of convergence and no modulus.

## Tags

countable skeleton, enumerated presentation, infinitely many productions, pricing output, chart,
expected charge, lower semicomputable, upper semicomputable, computable, productive rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedPresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **An enumerated presentation along a change of parameter**: an enumerated presentation of
`G` read at `f b`, for `f` computable, is an enumerated presentation of `fun b ↦ G (f b)`. -/
def comp (E : EnumeratedPresentation G) {β : Type*} [Primcodable β] {f : β → α}
    (hf : Computable f) : EnumeratedPresentation fun b ↦ G (f b) where
  enum b q := E.enum (f b) q
  computable_enum := E.computable_enum.comp (hf.comp Computable.fst) Computable.snd
  prodEquiv b R := E.prodEquiv (f b) R
  mult_eq b R p := E.mult_eq (f b) R p

/-- **The chart's row on an enumerated presentation**: the pricing output at the solved charge,
as a family over the parameter `a`, the rule `R` and the number `k` of a production of `R`; `0`
at a number that names no production. -/
def pricingOutputRow (E : EnumeratedPresentation G) (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (m : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × V × ℕ) : ℝ≥0∞ :=
  if h : (E.enum q.1 (q.2.1, q.2.2)).isSome then
    (G q.1).pricingOutput (γ q.1) (m q.1) ((G q.1).chargedLfp (γ q.1) (m q.1)) q.2.1
      ((E.prodEquiv q.1 q.2.1).symm ⟨q.2.2, h⟩)
  else 0

/-- The row read at the number of a production is the pricing output at that production. -/
theorem pricingOutputRow_prodEquiv (E : EnumeratedPresentation G) (a : α) (R : V)
    (p : (G a).Production R) :
    E.pricingOutputRow γ m (a, R, E.prodEquiv a R p) =
      (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p := by
  rw [pricingOutputRow, dif_pos (E.prodEquiv a R p).2]
  simp

/-- The indicator of the numbers that name a production is named by computable codes. -/
theorem computable_indicatorCode (E : EnumeratedPresentation G) :
    Computable fun q : α × V × ℕ ↦
      (bif (E.enum q.1 (q.2.1, q.2.2)).isSome then FracCode.ofNat 1 else FracCode.ofNat 0) :=
  Computable.cond (Primrec.option_isSome.to_comp.comp (E.computable_enum.comp Computable.fst
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.snd))))
    (Computable.const _) (Computable.const _)

/-- The row is the indicator of the numbers naming a production times any family agreeing with
it at the numbers of productions. -/
theorem pricingOutputRow_eq_indicator_mul (E : EnumeratedPresentation G)
    {g : α × V × ℕ → ℝ≥0∞}
    (hg : ∀ a R (p : (G a).Production R), E.pricingOutputRow γ m (a, R, E.prodEquiv a R p) =
      g (a, R, E.prodEquiv a R p)) (q : α × V × ℕ) :
    E.pricingOutputRow γ m q = ENNReal.ofFracCode
      (bif (E.enum q.1 (q.2.1, q.2.2)).isSome then FracCode.ofNat 1 else FracCode.ofNat 0) *
        g q := by
  obtain ⟨a, R, k⟩ := q
  by_cases hk : (E.enum a (R, k)).isSome
  · have := hg a R ((E.prodEquiv a R).symm ⟨k, hk⟩)
    simp only [Equiv.apply_symm_apply] at this
    simp [hk, this]
  · simp [hk, pricingOutputRow]

open Computable in
/-- **The bracketing rows are named by computable codes**: under the hypotheses of
`isComputable_chargedLfp`, there are codes computable jointly in the parameter, the rule, the number
of the production and the stage `j` that name rows rising monotonically to the pricing output at the
solved charge at every rule and, at every productive rule, rows whose infimum it is. -/
theorem exists_computable_brackets_pricingOutput (E : EnumeratedPresentation G)
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ∃ lo hi : α × V × ℕ → ℕ → FracCode, Computable₂ lo ∧ Computable₂ hi ∧
      ∀ a R (p : (G a).Production R),
        (Monotone fun j ↦ ENNReal.ofFracCode (lo (a, R, E.prodEquiv a R p) j)) ∧
        (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
          ⨆ j, ENNReal.ofFracCode (lo (a, R, E.prodEquiv a R p) j) ∧
        ((G a).IsProductive R →
          (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
            ⨅ j, ENNReal.ofFracCode (hi (a, R, E.prodEquiv a R p) j)) := by
  have hx := E.isComputable_chargedLfp hγ hm hm' hcf hc0 hct hc hms hus
  obtain ⟨clo, hclo, hlomono, hloeq⟩ := hx.1.exists_monotone
  obtain ⟨chi, hchi, hhianti, hhieq⟩ := hx.2.exists_antitone
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm''⟩ := hm
  let code : (α × V → ℕ → FracCode) → (α × V → ℕ → FracCode) → α × V × ℕ → ℕ → FracCode :=
    fun u v q j ↦ FracCode.div (FracCode.mul (cm q.1 q.2) (u (q.1, q.2.1) j))
      (FracCode.add (cγ q.1 q.2)
        (FracCode.sum (((E.enum q.1 q.2).getD []).map fun S ↦ v (q.1, S) j)))
  have hcode : ∀ {u v : α × V → ℕ → FracCode}, Computable₂ u → Computable₂ v →
      Computable₂ (code u v) := by
    intro u v hu hv
    have hlist : Computable fun y : (α × V × ℕ) × ℕ ↦ (E.enum y.1.1 y.1.2).getD [] :=
      Primrec.option_getD.to_comp.comp (E.computable_enum.comp (fst.comp fst) (snd.comp fst))
        (const [])
    have hv' : Computable₂ fun (y : (α × V × ℕ) × ℕ) (S : V) ↦ v (y.1.1, S) y.2 :=
      hv.comp ((fst.comp (fst.comp fst)).pair snd) (snd.comp fst)
    exact FracCode.primrec₂_div.to_comp.comp
      (FracCode.primrec₂_mul.to_comp.comp (hcm.comp (fst.comp fst) (snd.comp fst))
        (hu.comp ((fst.comp fst).pair (fst.comp (snd.comp fst))) snd))
      (FracCode.primrec₂_add.to_comp.comp (hcγ.comp (fst.comp fst) (snd.comp fst))
        (FracCode.primrec_sum.to_comp.comp (list_map hlist hv')))
  have hval : ∀ (u v : α × V → ℕ → FracCode) a R (p : (G a).Production R) j,
      ENNReal.ofFracCode (code u v (a, R, E.prodEquiv a R p) j) =
        m a R p * ENNReal.ofFracCode (u (a, R) j) /
          (G a).prodCharge (γ a) (fun S ↦ ENNReal.ofFracCode (v (a, S) j)) p := by
    intro u v a R p j
    simp only [code, ENNReal.ofFracCode_div, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add,
      ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, E.prodCharge_eq, hm'' a R p,
      hγ' a R p]
  refine ⟨code clo chi, code chi clo, hcode hclo hchi, hcode hchi hclo, fun a R p ↦ ?_⟩
  let lo : ℕ → V → ℝ≥0∞ := fun j S ↦ ENNReal.ofFracCode (clo (a, S) j)
  let hi : ℕ → V → ℝ≥0∞ := fun j S ↦ ENNReal.ofFracCode (chi (a, S) j)
  have hlo : Monotone lo := fun _ _ h S ↦ hlomono (a, S) h
  have hhi : Antitone hi := fun _ _ h S ↦ hhianti (a, S) h
  have hxlo : (G a).chargedLfp (γ a) (m a) = ⨆ j, lo j :=
    funext fun S ↦ by rw [iSup_apply]; exact hloeq (a, S)
  have hxhi : (G a).chargedLfp (γ a) (m a) = ⨅ j, hi j :=
    funext fun S ↦ by rw [iInf_apply]; exact hhieq (a, S)
  have hmeet : ⨆ j, lo j = ⨅ j, hi j := hxlo.symm.trans hxhi
  refine ⟨fun i j h ↦ ?_, ?_, fun hR ↦ ?_⟩
  · simp only [hval]
    exact ENNReal.div_le_div (mul_le_mul' le_rfl (hlo h R)) (prodCharge_mono _ (hhi h) p)
  · simp only [hval]
    rw [hxlo]
    exact pricingOutput_eq_iSup_of_monotone_of_antitone _ _ hlo hhi hmeet R p
  · simp only [hval]
    have hfl : (G a).HasChargeFloor (γ a) :=
      ⟨(ENNReal.ofFracCode (cf a)).toNNReal, ENNReal.toNNReal_pos (hc0 a) (hct a),
        fun R p ↦ ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal (hct a)).trans_le (hc a R p))⟩
    have hfin : (⨅ j, hi j) R ≠ ⊤ := by
      rw [← hxhi, Ne, chargedLfp_eq_top_iff_not_isProductive (hm' a) hfl (hms a), not_not]
      exact hR
    obtain ⟨c, hc', hle⟩ := hfl
    rw [hxhi]
    exact pricingOutput_eq_iInf_of_monotone_of_antitone _ _ hlo hhi hmeet ((hm' a R p).2) hfin
      (lt_of_lt_of_le hc' (hle R p))

/-- **The chart's row is lower semicomputable at every rule on an enumerated presentation**: at a
charge and shares that are computable rows, at unnormalised shares of share scale at most one,
under a charge floor given as a computable, positive, finite fraction code and with the share
scale upper semicomputable, the pricing output at the solved charge is lower semicomputable as a
family over the parameter, the rule and the number of the production. -/
theorem isLowerSemicomputable_pricingOutputRow (E : EnumeratedPresentation G)
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ENNReal.IsLowerSemicomputable (E.pricingOutputRow γ m) := by
  obtain ⟨lo, _hi, hlo, _hhi, h⟩ :=
    E.exists_computable_brackets_pricingOutput hγ hm hm' hcf hc0 hct hc hms hus
  have hL : ENNReal.IsLowerSemicomputable fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j) :=
    ⟨lo, hlo, fun _ ↦ rfl⟩
  have heq := funext (E.pricingOutputRow_eq_indicator_mul (γ := γ) (m := m)
    (g := fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j))
    fun a R p ↦ (E.pricingOutputRow_prodEquiv a R p).trans (h a R p).2.1)
  rw [heq]
  exact hL.ofFracCode_mul E.computable_indicatorCode

/-- **The chart's row is approached from above at productive rules on an enumerated presentation**:
at a charge and shares that are computable rows, at unnormalised shares of share scale at most one
at every rule, under a charge floor given as a computable, positive, finite fraction code and with
the share scale upper semicomputable, one upper semicomputable family over the parameter, the rule
and the number of the production agrees with the pricing output at the solved charge at every
production of every productive rule. -/
theorem exists_isUpperSemicomputable_eq_pricingOutput (E : EnumeratedPresentation G)
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ∃ U : α × V × ℕ → ℝ≥0∞, ENNReal.IsUpperSemicomputable U ∧
      ∀ a R (p : (G a).Production R), (G a).IsProductive R →
        U (a, R, E.prodEquiv a R p) =
          (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p := by
  obtain ⟨_lo, hi, _hlo, hhi, h⟩ :=
    E.exists_computable_brackets_pricingOutput hγ hm hm' hcf hc0 hct hc hms hus
  exact ⟨fun q ↦ ⨅ j, ENNReal.ofFracCode (hi q j), ⟨hi, hhi, fun _ ↦ rfl⟩,
    fun a R p hR ↦ ((h a R p).2.2 hR).symm⟩

/-- **On productive skeletons the chart's row is computable on an enumerated presentation**:
under the hypotheses of `isLowerSemicomputable_pricingOutputRow`, on a family of productive
skeletons, the pricing output at the solved charge is computable as a family over the parameter,
the rule and the number of the production. -/
theorem isComputable_pricingOutputRow (E : EnumeratedPresentation G)
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2)
    (hprod : ∀ a, (G a).Productive) :
    ENNReal.IsComputable (E.pricingOutputRow γ m) := by
  refine ⟨E.isLowerSemicomputable_pricingOutputRow hγ hm hm' hcf hc0 hct hc hms hus, ?_⟩
  obtain ⟨U, hU, h⟩ :=
    E.exists_isUpperSemicomputable_eq_pricingOutput hγ hm hm' hcf hc0 hct hc hms hus
  have heq := funext (E.pricingOutputRow_eq_indicator_mul (γ := γ) (m := m) (g := U)
    fun a R p ↦ (E.pricingOutputRow_prodEquiv a R p).trans (h a R p (hprod a R)).symm)
  rw [heq]
  exact hU.ofFracCode_mul E.computable_indicatorCode fun q ↦ by
    cases (E.enum q.1 (q.2.1, q.2.2)).isSome <;> simp [FracCode.ofNat]

open Computable in
/-- **The expected charge of the chart's row is lower semicomputable on an enumerated
presentation**: at a charge and shares that are computable rows, at unnormalised shares of share
scale at most one at every rule, under a charge floor given as a computable, positive, finite
fraction code and with the share scale upper semicomputable, the expected charge at the pricing
output of the solved charge is lower semicomputable, uniformly in the parameter and the rule. -/
theorem isLowerSemicomputable_expectedCharge_pricingOutput (E : EnumeratedPresentation G)
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1)
        ((G q.1).chargedLfp (γ q.1) (m q.1))) q.2 := by
  obtain ⟨lo, _hi, hlo, _hhi, h⟩ :=
    E.exists_computable_brackets_pricingOutput hγ hm hm' hcf hc0 hct hc hms hus
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  let E' := E.comp (β := α × ℕ) (f := Prod.fst) fst
  let Qb : ∀ (b : α × ℕ) R, (G b.1).Production R → ℝ≥0∞ := fun b R p ↦
    ENNReal.ofFracCode (lo (b.1, R, E.prodEquiv b.1 R p) b.2)
  have hγ₁ : E'.IsComputableRow fun b R p ↦ (γ b.1 R p : ℝ≥0∞) :=
    ⟨fun b q ↦ cγ b.1 q, hcγ.comp (fst.comp fst) snd, fun b R p ↦ hγ' b.1 R p⟩
  have hQb : E'.IsComputableRow Qb :=
    ⟨fun b q ↦ lo (b.1, q) b.2, hlo.comp ((fst.comp fst).pair snd) (snd.comp fst),
      fun _ _ _ ↦ rfl⟩
  have h2 := E'.isLowerSemicomputable_expectedCharge hγ₁ hQb
  have h3 : ENNReal.IsLowerSemicomputable fun q : α × V ↦
      ⨆ j, (G q.1).expectedCharge (γ q.1) (Qb (q.1, j)) q.2 :=
    ENNReal.IsLowerSemicomputable.iSup
      (y := fun (q : α × V) (j : ℕ) ↦ (G q.1).expectedCharge (γ q.1) (Qb (q.1, j)) q.2)
      (h2.comp (f := fun r : (α × V) × ℕ ↦ ((r.1.1, r.2), r.1.2))
        (((fst.comp fst).pair snd).pair (snd.comp fst)))
  convert h3 using 2 with q
  have hrow : (G q.1).pricingOutput (γ q.1) (m q.1) ((G q.1).chargedLfp (γ q.1) (m q.1)) =
      fun R p ↦ ⨆ j, Qb (q.1, j) R p :=
    funext fun R ↦ funext fun p ↦ (h q.1 R p).2.1
  have hmono : Monotone
      (fun j R p ↦ Qb (q.1, j) R p : ℕ → ∀ R, (G q.1).Production R → ℝ≥0∞) :=
    fun _ _ hij R p ↦ (h q.1 R p).1 hij
  rw [hrow, expectedCharge_iSup_of_monotone _ hmono, iSup_apply]

/-- **The solved charge minus the expected charge of the chart's row is upper semicomputable on an
enumerated presentation**: at a charge and shares that are computable rows, at unnormalised shares
of share scale at most one at every rule, under a charge floor given as a computable, positive,
finite fraction code and with the share scale upper semicomputable, uniformly in the parameter and
the rule. The skeletons need not be productive: at a rule that is not productive
(`CountableSkeleton.chargedLfp_expectedCharge_harmonicPart_of_not_isProductive`) the solved charge
is `∞` and the expected charge is `0`, so the value is `∞`. -/
theorem isUpperSemicomputable_chargedLfp_sub_expectedCharge (E : EnumeratedPresentation G)
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    {cf : α → FracCode} (hcf : Computable cf) (hc0 : ∀ a, ENNReal.ofFracCode (cf a) ≠ 0)
    (hct : ∀ a, ENNReal.ofFracCode (cf a) ≠ ⊤)
    (hc : ∀ a R p, ENNReal.ofFracCode (cf a) ≤ γ a R p)
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1)
    (hus : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).shareScale (m q.1) q.2) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      (G q.1).chargedLfp (γ q.1) (m q.1) q.2 -
        (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1)
          ((G q.1).chargedLfp (γ q.1) (m q.1))) q.2 :=
  (E.isComputable_chargedLfp hγ hm hm' hcf hc0 hct hc hms hus).2.sub
    (E.isLowerSemicomputable_expectedCharge_pricingOutput hγ hm hm' hcf hc0 hct hc hms hus)
    fun q ↦ by
      have hfl : (G q.1).HasChargeFloor (γ q.1) :=
        ⟨(ENNReal.ofFracCode (cf q.1)).toNNReal, ENNReal.toNNReal_pos (hc0 q.1) (hct q.1),
          fun R p ↦ ENNReal.coe_le_coe.mp
            ((ENNReal.coe_toNNReal (hct q.1)).trans_le (hc q.1 R p))⟩
      have htop := fun S ↦
        (chargedLfp_eq_top_iff_not_isProductive (R := S) (hm' q.1) hfl (hms q.1)).2
      by_cases hR : (G q.1).IsProductive q.2
      · exact Or.inl fun h ↦
          (chargedLfp_eq_top_iff_not_isProductive (hm' q.1) hfl (hms q.1)).1 h hR
      · refine Or.inr ?_
        rw [expectedCharge_pricingOutput_eq_zero_of_not_isProductive _ _ htop hR]
        exact ENNReal.zero_ne_top

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
