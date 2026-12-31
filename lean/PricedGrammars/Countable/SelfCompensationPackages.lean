/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ShareTransferMonotonicity
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Countable.ProfileSelfCompensation

/-!
# Self-compensation and the share transfer: packaged forms

Six statements on lowering one charge and on moving share to a cheaper production, each the
one-declaration form of a sentence whose content `PricedGrammars.Countable.ProfileSelfCompensation`
and `PricedGrammars.Countable.ShareTransferMonotonicity` prove in other forms or as parts of larger
conjunctions.

* The gap: those modules state the lower bound on the growth `Γ̄′(T)/Γ̄(T)` away from `R` as
  `c/(1 − (1 − c)θ)` with `c = Γ̄′(R)/Γ̄(R)`; here it is restated as
  `Γ̄′(R)/(Γ̄(R) − (Γ̄(R) − Γ̄′(R))θ)`, equal to it where `Γ̄(R)` is finite and positive
  (`ENNReal.div_div_one_sub_mul_eq`, in `PricedGrammars.Classical.Analysis.ENNRealElementary`).
* The rivals: the clauses on the drawn productions of
  `CountableSkeleton.selfCompensation_of_finite`,
  `CountableSkeleton.selfCompensation_of_mem_boundedChargeProfiles` and
  `CountableSkeleton.IsShareTransfer.selfCompensation_of_mem_boundedChargeProfiles`, on their own.
* The cheaper receiver on finitely many rules: the hypotheses of the general transfer statements
  (a solved charge, a positive tangent margin, `Γ̄′ ≥ rΓ̄` for some `r > 0`) derived from the
  positive rule floor and a finite least fixed point, with the rivals' clause.

## Main results

* `CountableSkeleton.chargedLfp_div_sub_mul_le_of_charge_lt` — lowering the charge of one
  production `p` of `R` to a positive value, at unnormalised shares with `Γ̄` a solved charge and
  positive tangent margin: the gap in the form `Γ̄′(R)/(Γ̄(R) − (Γ̄(R) − Γ̄′(R))θ)`.
* `CountableSkeleton.pricingOutput_rivals_of_charge_lt_of_finite` — finitely many rules,
  unnormalised shares, a positive charge, `Γ̄` a solved charge, the charge of `p` lowered to a
  positive value: every other production of `R` drawn less, `p` drawn more when `R` has another
  production.
* `CountableSkeleton.pricingOutput_rivals_of_charge_lt_of_mem_boundedChargeProfiles` — the same
  under a charge floor at a bounded-charge profile.
* `CountableSkeleton.IsShareTransfer.chargedLfp_div_sub_mul_le` — a share transfer to a production
  cheaper at `Γ̄` than the giver, at unnormalised shares, with `Γ̄` a solved charge, positive
  tangent margin and `Γ̄′ ≥ rΓ̄`, `r > 0`: the gap in the same form.
* `CountableSkeleton.IsShareTransfer.pricingOutput_rival_lt_of_mem_boundedChargeProfiles` — under a
  charge floor at a bounded-charge profile, every production other than the receiver and the giver
  drawn less.
* `CountableSkeleton.IsShareTransfer.cheaperReceiver_of_finite` — finitely many rules, unnormalised
  shares, the positive rule floor, `Γ̄` finite at every rule and a share transfer to a production
  cheaper at `Γ̄` than the giver: `Γ̄` is a solved charge with positive tangent margin, `Γ̄′ ≥ rΓ̄`
  for some `r > 0`, and every other production is drawn less.

## Modeling decisions

* The statements keep the hypotheses and the quantities of the statements they restate; every
  quantity is in `[0, ∞]`, with the truncated subtraction of `ℝ≥0∞`.
* On finitely many rules a positive charge on some production of each rule, which the tangent
  margin's positivity asks for, is read off the positive rule floor at positive shares.

## Scope

* Nothing here is proved beyond the restated results; the transfer to a dearer receiver with any
  number of rules and the case of a zero tangent margin are in
  `PricedGrammars.Countable.OneRuleChange`.

## Tags

countable skeleton, self-compensation, share transfer, tangent margin, solved charge, pricing
output
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### Self-compensation -/

/-- **The gap of self-compensation, in the form `Γ̄′(R)/(Γ̄(R) − (Γ̄(R) − Γ̄′(R))θ)`**: at
unnormalised shares, when the charge of one production `p` of `R` is lowered to a positive value
and the rest held, with `Γ̄` a solved charge and positive tangent margin `θ`, the growth
`Γ̄′(T)/Γ̄(T)` at every other rule is at least `Γ̄′(R)/(Γ̄(R) − (Γ̄(R) − Γ̄′(R))θ)`, which is
strictly above the growth `Γ̄′(R)/Γ̄(R)` at `R`. -/
theorem chargedLfp_div_sub_mul_le_of_charge_lt {V : Type*} (G : CountableSkeleton V)
    {γ γ' : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) {R : V} {p : G.Production R}
    (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q) (hR : ∀ q, q ≠ p → γ' R q = γ R q)
    (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m)) :
    let Γ := G.chargedLfp γ m
    let Γ' := G.chargedLfp γ' m
    let θ := G.tangentMargin γ m Γ
    (∀ T, T ≠ R → Γ' R / (Γ R - (Γ R - Γ' R) * θ) ≤ Γ' T / Γ T) ∧
      Γ' R / Γ R < Γ' R / (Γ R - (Γ R - Γ' R) * θ) := by
  intro Γ Γ' θ
  have h := chargedLfp_div_lt_of_charge_lt hm hT hR hlt hpos' hx hθ
  have he := ENNReal.div_div_one_sub_mul_eq (hx.pos R).ne' (hx.ne_top R) (Γ' R) θ
  exact ⟨fun T hTR => he ▸ h.2 T hTR, he ▸ h.1⟩

/-- **Self-compensation, every rival, on finitely many rules**: at unnormalised shares and a
positive charge with `Γ̄` a solved charge, lowering the charge of one production `p` of `R` to a
positive value draws every other production of `R` less and, when `R` has another production,
draws `p` more. -/
theorem pricingOutput_rivals_of_charge_lt_of_finite {V : Type*} [Finite V]
    (G : CountableSkeleton V)
    {γ γ' : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hγ : G.IsPositiveCharge γ)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {R : V} {p : G.Production R}
    (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q) (hR : ∀ q, q ≠ p → γ' R q = γ R q)
    (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p) :
    (∀ q, q ≠ p → G.pricingOutput γ' m (G.chargedLfp γ' m) R q <
      G.pricingOutput γ m (G.chargedLfp γ m) R q) ∧
    ((∃ q₀, q₀ ≠ p) → G.pricingOutput γ m (G.chargedLfp γ m) R p <
      G.pricingOutput γ' m (G.chargedLfp γ' m) R p) :=
  (selfCompensation_of_finite hm hγ hx hT hR hlt hpos').2

/-- **Self-compensation, every rival, on the bounded-charge profiles**: under a charge floor, at a
bounded-charge profile, lowering the charge of one production `p` of `R` to a positive value
draws every other production of `R` less and, when `R` has another production, draws `p` more. -/
theorem pricingOutput_rivals_of_charge_lt_of_mem_boundedChargeProfiles {V : Type*}
    (G : CountableSkeleton V)
    {γ γ' : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) {R : V}
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p) :
    (∀ q, q ≠ p → G.pricingOutput γ' m (G.chargedLfp γ' m) R q <
      G.pricingOutput γ m (G.chargedLfp γ m) R q) ∧
    ((∃ q₀, q₀ ≠ p) → G.pricingOutput γ m (G.chargedLfp γ m) R p <
      G.pricingOutput γ' m (G.chargedLfp γ' m) R p) :=
  (selfCompensation_of_mem_boundedChargeProfiles hfl hm hT hR hlt hpos').2

/-! ### The share transfer to a cheaper receiver -/

/-- **The gap of the share transfer, in the form `Γ̄′(R)/(Γ̄(R) − (Γ̄(R) − Γ̄′(R))θ)`**: at
unnormalised shares, when a share transfer at `R` moves share to the production `p` cheaper at `Γ̄`
than the giver `q`, with `Γ̄` a solved charge, positive tangent margin `θ` and `Γ̄′ ≥ rΓ̄` for some
`r > 0`, the growth `Γ̄′(T)/Γ̄(T)` at every other rule is at least
`Γ̄′(R)/(Γ̄(R) − (Γ̄(R) − Γ̄′(R))θ)`, which is strictly above the growth at `R`. -/
theorem IsShareTransfer.chargedLfp_div_sub_mul_le {V : Type*} (G : CountableSkeleton V)
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {R : V} {p q : G.Production R} {δ : ℝ≥0∞}
    (h : G.IsShareTransfer m m' p q δ) (hm : G.IsUnnormalizedShares m)
    {γ : ∀ R, G.Production R → ℝ≥0} (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) :
    let Γ := G.chargedLfp γ m
    let Γ' := G.chargedLfp γ m'
    let θ := G.tangentMargin γ m Γ
    (∀ T, T ≠ R → Γ' R / (Γ R - (Γ R - Γ' R) * θ) ≤ Γ' T / Γ T) ∧
      Γ' R / Γ R < Γ' R / (Γ R - (Γ R - Γ' R) * θ) := by
  intro Γ Γ' θ
  have h' := h.chargedLfp_div_lt hm hx hθ hlt hr0 hrx
  have he := ENNReal.div_div_one_sub_mul_eq (hx.pos R).ne' (hx.ne_top R) (Γ' R) θ
  exact ⟨fun T hTR => he ▸ h'.2 T hTR, he ▸ h'.1⟩

/-- **The share transfer draws every other production less, on the bounded-charge profiles**:
under a charge floor, at a bounded-charge profile, a share transfer at `R` to the production `p`
cheaper at `Γ̄` than the giver `q` draws every production of `R` other than `p` and `q` less. -/
theorem IsShareTransfer.pricingOutput_rival_lt_of_mem_boundedChargeProfiles {V : Type*}
    (G : CountableSkeleton V)
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {R : V} {p q : G.Production R} {δ : ℝ≥0∞}
    (h : G.IsShareTransfer m m' p q δ) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hm : m ∈ G.boundedChargeProfiles γ)
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) :
    ∀ s : G.Production R, s ≠ p → s ≠ q →
      G.pricingOutput γ m' (G.chargedLfp γ m') R s <
        G.pricingOutput γ m (G.chargedLfp γ m) R s :=
  (h.selfCompensation_of_mem_boundedChargeProfiles hfl hm hlt).2.2.2

/-- **The share transfer to a cheaper receiver on finitely many rules**: at unnormalised shares
with the positive rule floor and a least fixed point `Γ̄` finite at every rule, a share transfer at
`R` to the production `p` cheaper at `Γ̄` than the giver `q` has `Γ̄` a solved charge with a
positive tangent margin, `Γ̄′ ≥ rΓ̄` for some `r > 0`, and draws every production of `R` other than
`p` and `q` less. -/
theorem IsShareTransfer.cheaperReceiver_of_finite {V : Type*} [Finite V] (G : CountableSkeleton V)
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {R : V} {p q : G.Production R} {δ : ℝ≥0∞}
    (h : G.IsShareTransfer m m' p q δ) (hm : G.IsUnnormalizedShares m)
    {γ : ∀ R, G.Production R → ℝ≥0} (hrf : G.HasPositiveRuleFloor γ m)
    (hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤)
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) ∧
      0 < G.tangentMargin γ m (G.chargedLfp γ m) ∧
      (∃ r : ℝ≥0∞, 0 < r ∧
        ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) ∧
      ∀ s : G.Production R, s ≠ p → s ≠ q →
        G.pricingOutput γ m' (G.chargedLfp γ m') R s <
          G.pricingOutput γ m (G.chargedLfp γ m) R s := by
  have hx : G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
    ⟨chargedLfp_pos hrf, hfin, chargedPhiAtShares_chargedLfp γ m⟩
  have hγ : ∀ T, ∃ q : G.Production T, 0 < γ T q := by
    intro T
    by_contra hne
    push Not at hne
    obtain ⟨q₀⟩ := G.nonempty T
    have h0 : γ T q₀ = 0 := le_antisymm (hne q₀) bot_le
    refine hrf T (top_le_iff.mp (le_trans ?_ (ENNReal.le_tsum q₀)))
    rw [h0, ENNReal.coe_zero, ENNReal.div_zero (hm T q₀).1.ne']
  exact ⟨hx, tangentMargin_pos_of_finite hm hx hγ, h.exists_pos_mul_le_of_finite hm hrf hfin,
    (h.selfCompensation_of_finite hm hrf hfin hlt).2.2.2⟩

end CountableSkeleton

end PricedGrammars
