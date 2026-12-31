/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BoundedChargeProfiles
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProfileSelfCompensation
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# A share transfer on a countable skeleton

Hold the charge `γ` and move share within one rule `R` of a countable skeleton: the share transfer
of `δ` from a production `q` to a different production `p`, `0 < δ < m(q)`, takes unnormalised
shares `m` to `m′` equal to `m` off `{p, q}`, with `m′(p) = m(p) + δ` and `m′(q) = m(q) − δ`
(`CountableSkeleton.IsShareTransfer`). When the receiver is the cheaper production at the solved
charge `x = Γ̄_m` (`γ_x(p) < γ_x(q)`), the least fixed point falls, its proportional fall is
largest at `R` with a uniform gap through the tangent margin `θ`, the receiver is drawn more
often, and the giver and every rival of positive charge less. When the receiver is the dearer
(`γ_x(q) < γ_x(p)`), on finitely many rules, the least fixed point rises, its proportional rise
is largest at `R`, the receiver is drawn more often and the giver less.

## Main definitions

* `CountableSkeleton.IsShareTransfer` — the share transfer of `δ` from `q` to `p` at `R`, taking
  `m` to `m′`.

## Main results

* `CountableSkeleton.IsShareTransfer.tsum_div_add` — `Σ_r m′_r/g_r + δ/g_q = Σ_r m_r/g_r + δ/g_p`
  for every `g` with `g_q ≠ 0`; `CountableSkeleton.IsShareTransfer.shareScale_eq`,
  `CountableSkeleton.IsShareTransfer.isUnnormalizedShares`,
  `CountableSkeleton.IsShareTransfer.isShareProfile` — the transfer keeps the share scale,
  unnormalised shares and share profiles.
* `CountableSkeleton.IsShareTransfer.chargedLfp_lt` — when `γ_x(p) < γ_x(q)` at a solved
  charge `x = Γ̄_m`: `Γ̄_{m′} ≤ Γ̄_m` and `Γ̄_{m′}(R) < Γ̄_m(R)`; no tangent margin used.
* `CountableSkeleton.IsShareTransfer.chargedLfp_div_lt` — at unnormalised shares `m`, in addition
  `θ > 0` and `Γ̄_{m′} ≥ r·Γ̄_m` for some `r > 0`: with `c = Γ̄_{m′}(R)/Γ̄_m(R)`,
  `c < c/(1 − (1 − c)·θ) ≤ Γ̄_{m′}(T)/Γ̄_m(T)` at every rule `T ≠ R`.
* `CountableSkeleton.IsShareTransfer.pricingOutput_receiver_lt`,
  `CountableSkeleton.IsShareTransfer.pricingOutput_giver_lt`,
  `CountableSkeleton.IsShareTransfer.pricingOutput_rival_lt` — under the same hypotheses the
  receiver gains probability, the giver loses it, and every other production of `R` of positive
  charge loses it.
* `CountableSkeleton.IsShareTransfer.exists_pos_mul_le_of_mem_boundedChargeProfiles`,
  `CountableSkeleton.IsShareTransfer.exists_pos_mul_le_of_finite` — the bound `Γ̄_{m′} ≥ r·Γ̄_m`,
  `r > 0`: under a charge floor at a bounded-charge profile, and on finitely many rules at
  unnormalised shares under (RF) with `Γ̄_m` finite.
* `CountableSkeleton.IsShareTransfer.selfCompensation_of_mem_boundedChargeProfiles` — all the
  clauses on any countable skeleton under a charge floor, at a bounded-charge profile;
  `CountableSkeleton.IsShareTransfer.selfCompensation_of_finite` — all the clauses on finitely many
  rules (a rule may have infinitely many productions) at unnormalised shares under (RF), with `Γ̄_m`
  finite at every rule.
* `CountableSkeleton.IsShareTransfer.selfCompensation_of_finite_of_lt` — the receiver DEARER, on a
  productive skeleton with finitely many rules (a rule may have infinitely many productions), at a
  share profile under (RF): `Γ̄_m ≤ Γ̄_{m′}`, the growth `Γ̄_{m′}/Γ̄_m` strictly largest at `R`, the
  receiver drawn more and the giver less; no tangent margin is used.
* `CountableSkeleton.chargedPhiAtShares_smul_le`, `CountableSkeleton.chargedPhiAtShares_smul_lt` —
  `Φ_m(K·y) ≤ K·Φ_m(y)` for `K ≥ 1`; strictly for `K > 1` at unnormalised shares and a finite `y`,
  at a rule with a production of positive charge where `Φ_m(y)` is positive.

## Modeling decisions

* **The transfer is a pair of shares.** The transfer is given by two unnormalised shares and the
  predicate `CountableSkeleton.IsShareTransfer`, which records `p ≠ q`, `0 < δ < m(q)`, the two
  moved shares, and that every other share (at `R` and at every other rule) is kept. The charge is
  held; the shares are moved as themselves, and the probabilities compared are the pricing
  outputs of the two shares at their least fixed points.
* **The lower bound is a hypothesis of the general form.** For a lowered charge the bound
  `Γ̄′ ≥ r·Γ̄` comes from homogeneity in the charge; the least fixed point has no such homogeneity
  in the shares, so the general statements assume it, and the two corollaries prove it from the
  rule floor `Φ_{m′}(0) ≤ Γ̄_{m′}`.
* **The dearer receiver through uniqueness.** There `Γ̄_m` is a subsolution at `m′` below the
  finite supersolution `K·Γ̄_{m′}`, so a solved charge lies between them, and on finitely many
  rules at a share profile under (RF) it is `Γ̄_{m′}`; the largest growth is attained because the
  rules are finitely many.
* **Off `R` nothing moves.** At every other rule the charged operator is unchanged, so `Γ̄_{m′}` is
  fixed there by the charged operator at `m`, which is what the comparison with `x` uses.

## Scope

* The transfer toward the strictly cheaper production is treated on every countable skeleton under
  the hypotheses named; the transfer toward the strictly dearer production only on finitely many
  rules: with any number of rules it is in `PricedGrammars.Countable.OneRuleChange`. The equal case
  is not treated.
* The general statements on the least growth and on the probabilities assume a positive tangent
  margin and the lower bound `Γ̄_{m′} ≥ r·Γ̄_m`; the corollaries discharge both at a bounded-charge
  profile under a charge floor and on finitely many rules under (RF) with a finite least fixed
  point. When the tangent margin is zero, nothing is claimed about the least growth or the
  probabilities of a transfer toward the cheaper production.
* A rival with zero in place of the charge is not covered by the rival clause.
* One transfer between two productions of one rule is covered; transfers among three or more
  productions, or at two rules at once, are not.

## Tags

countable skeleton, share transfer, solved charge, pricing output, tangent margin
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A share transfer** of `δ` from a production `q` to a different production `p` of a rule
`R`: shares `m′` equal to `m` off `{p, q}`, with `m′(p) = m(p) + δ` and `m′(q) = m(q) − δ`,
`0 < δ < m(q)`. -/
structure IsShareTransfer (m m' : ∀ R, G.Production R → ℝ≥0∞) {R : V} (p q : G.Production R)
    (δ : ℝ≥0∞) : Prop where
  /-- The receiver and the giver are different productions. -/
  ne : p ≠ q
  /-- The amount transferred is positive. -/
  pos : 0 < δ
  /-- The amount transferred is below the giver's share. -/
  lt_giver : δ < m R q
  /-- The receiver `p` gains `δ`. -/
  receiver : m' R p = m R p + δ
  /-- The giver `q` loses `δ`. -/
  giver : m' R q = m R q - δ
  /-- Every other rule keeps its shares. -/
  row_eq : ∀ T, T ≠ R → ∀ r : G.Production T, m' T r = m T r
  /-- Every other production of `R` keeps its share. -/
  rival_eq : ∀ r : G.Production R, r ≠ p → r ≠ q → m' R r = m R r

/-- **Scaling the vector up by `K ≥ 1` scales the charged operator at most by `K`**:
`Φ_m(K·y) ≤ K·Φ_m(y)`. -/
theorem chargedPhiAtShares_smul_le (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {K : ℝ≥0} (hK : 1 ≤ K) (y : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m ((K : ℝ≥0∞) • y) ≤ (K : ℝ≥0∞) • G.chargedPhiAtShares γ m y :=
  (chargedPhiAtShares_mono_charge (fun R p => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le hK) m _).trans_eq
    (chargedPhiAtShares_smul γ m (zero_lt_one.trans_le hK) y)

/-- **Strictly, at a positive charge**: for `C > 1`, unnormalised shares, `x` finite at every rule
and `Φ_m(x)(T) > 0`, if some production of `T` has positive charge, then
`Φ_m(C·x)(T) < C·Φ_m(x)(T)`. -/
theorem chargedPhiAtShares_smul_lt {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : ∀ S, x S ≠ ⊤) {C : ℝ≥0} (hC : 1 < C) {T : V} {q : G.Production T} (hγq : 0 < γ T q)
    (hpos : 0 < G.chargedPhiAtShares γ m x T) :
    G.chargedPhiAtShares γ m ((C : ℝ≥0∞) • x) T < C * G.chargedPhiAtShares γ m x T := by
  have e := congrFun (chargedPhiAtShares_smul γ m (zero_lt_one.trans hC) x) T
  rw [Pi.smul_apply, smul_eq_mul] at e
  have hfin : ∑' r, m T r / G.prodCharge (C • γ) ((C : ℝ≥0∞) • x) r ≠ ⊤ := by
    intro htop
    rw [chargedPhiAtShares_apply, htop, ENNReal.inv_top] at e
    exact (mul_ne_zero (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hC).ne') hpos.ne') e.symm
  rw [← e, chargedPhiAtShares_apply, chargedPhiAtShares_apply, ENNReal.inv_lt_inv]
  have hB : ∀ r : G.Production T, ∑ S ∈ (G.mult T r).support,
      (G.mult T r S : ℝ≥0∞) * ((C : ℝ≥0∞) • x) S ≠ ⊤ := fun r =>
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (by simpa [Pi.smul_apply] using ENNReal.mul_ne_top ENNReal.coe_ne_top (hx S))
  refine ENNReal.tsum_lt_tsum (i := q) hfin (fun r => ?_) ?_
  · refine ENNReal.div_le_div_left (add_le_add (ENNReal.coe_le_coe.mpr ?_) le_rfl) _
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le hC.le
  · simp only [div_eq_mul_inv]
    refine ENNReal.mul_lt_mul_right (hm T q).1.ne' (hm T q).2 (ENNReal.inv_lt_inv.mpr ?_)
    refine ENNReal.add_lt_add_right (hB q) (ENNReal.coe_lt_coe.mpr ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact lt_mul_of_one_lt_left hγq hC

namespace IsShareTransfer

variable {m m' : ∀ R, G.Production R → ℝ≥0∞} {R : V} {p q : G.Production R} {δ : ℝ≥0∞}

/-- **The transfer read against a row of values**: for a share transfer `m′` of `δ` from `q` to `p`
in `m` and every `g` on the productions of `R` with `g(q) ≠ 0`,
`Σ_r m′_r/g_r + δ/g_q = Σ_r m_r/g_r + δ/g_p`. -/
theorem tsum_div_add (h : G.IsShareTransfer m m' p q δ) (g : G.Production R → ℝ≥0∞)
    (hgq : g q ≠ 0) :
    ∑' r, m' R r / g r + δ / g q = ∑' r, m R r / g r + δ / g p := by
  classical
  have e1 : ∑' r, m' R r / g r + δ / g q =
      ∑' r, (m' R r / g r + if r = q then δ / g r else 0) := by
    rw [ENNReal.tsum_add, tsum_ite_eq q (fun r => δ / g r)]
  have e2 : ∑' r, m R r / g r + δ / g p =
      ∑' r, (m R r / g r + if r = p then δ / g r else 0) := by
    rw [ENNReal.tsum_add, tsum_ite_eq p (fun r => δ / g r)]
  rw [e1, e2]
  refine tsum_congr fun r => ?_
  by_cases hp : r = p
  · subst hp
    rw [if_neg h.ne, if_pos rfl, add_zero, h.receiver, ENNReal.add_div]
  · by_cases hq : r = q
    · subst hq
      rw [if_pos rfl, if_neg hp, add_zero, h.giver,
        ENNReal.sub_div fun _ _ => hgq,
        tsub_add_cancel_of_le (ENNReal.div_le_div_right h.lt_giver.le _)]
    · rw [if_neg hq, if_neg hp, h.rival_eq r hp hq]

/-- **The transfer keeps the share scale**: `Σ_r m′_r = Σ_r m_r` at every rule. -/
theorem shareScale_eq (h : G.IsShareTransfer m m' p q δ) (T : V) :
    G.shareScale m' T = G.shareScale m T := by
  by_cases hT : T = R
  · subst hT
    have e := h.tsum_div_add (fun _ => 1) one_ne_zero
    simp only [div_one] at e
    exact (ENNReal.add_left_inj (ne_top_of_lt h.lt_giver)).mp e
  · simp only [shareScale_apply, h.row_eq T hT]

/-- **The transfer keeps unnormalised shares**. -/
theorem isUnnormalizedShares (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) : G.IsUnnormalizedShares m' := by
  intro T r
  by_cases hT : T = R
  · subst hT
    by_cases hp : r = p
    · subst hp
      rw [h.receiver]
      exact ⟨(hm T r).1.trans_le le_self_add, ENNReal.add_ne_top.mpr
        ⟨(hm T r).2, ne_top_of_lt h.lt_giver⟩⟩
    · by_cases hq : r = q
      · subst hq
        rw [h.giver]
        exact ⟨tsub_pos_of_lt h.lt_giver, ENNReal.sub_ne_top (hm T r).2⟩
      · rw [h.rival_eq r hp hq]; exact hm T r
  · rw [h.row_eq T hT r]; exact hm T r

/-- **The transfer keeps share profiles**. -/
theorem isShareProfile (h : G.IsShareTransfer m m' p q δ) (hm : G.IsShareProfile m) :
    G.IsShareProfile m' :=
  ⟨h.isUnnormalizedShares hm.1, fun T => (h.shareScale_eq T).trans (hm.2 T)⟩

/-- Off the rule of the transfer the charged operator is unchanged. -/
theorem chargedPhiAtShares_of_ne (h : G.IsShareTransfer m m' p q δ) {T : V} (hT : T ≠ R)
    (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m' x T = G.chargedPhiAtShares γ m x T := by
  simp only [chargedPhiAtShares_apply, h.row_eq T hT]

/-- **Toward the cheaper production the charged operator falls at the rule**: if `γ_x(p) < γ_x(q)`
and `Σ_r m_r/γ_x(r) < ∞`, then `Φ_{m′}(x)(R) < Φ_m(x)(R)`. Here `m′` is the share transfer of `δ`
from `q` to `p` in `m`. -/
theorem chargedPhiAtShares_lt (h : G.IsShareTransfer m m' p q δ)
    {γ : ∀ R, G.Production R → ℝ≥0} {x : V → ℝ≥0∞}
    (hlt : G.prodCharge γ x p < G.prodCharge γ x q)
    (hfin : ∑' r, m R r / G.prodCharge γ x r ≠ ⊤) :
    G.chargedPhiAtShares γ m' x R < G.chargedPhiAtShares γ m x R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, ENNReal.inv_lt_inv]
  have hδt : δ ≠ ⊤ := ne_top_of_lt h.lt_giver
  have hd : δ / G.prodCharge γ x q < δ / G.prodCharge γ x p := by
    simp only [div_eq_mul_inv]
    exact ENNReal.mul_lt_mul_right h.pos.ne' hδt (ENNReal.inv_lt_inv.mpr hlt)
  have e := h.tsum_div_add (fun r => G.prodCharge γ x r) (ne_bot_of_gt hlt)
  refine lt_of_add_lt_add_right (a := δ / G.prodCharge γ x q) ?_
  rw [e]
  exact ENNReal.add_lt_add_left hfin hd

/-- **Toward the cheaper production the least fixed point falls, strictly at its rule**: if the
least fixed point `x = Γ̄_m` is a solved charge and `γ_x(p) < γ_x(q)`, then `Γ̄_{m′} ≤ Γ̄_m` at
every rule and `Γ̄_{m′}(R) < Γ̄_m(R)`. Here `m′` is the share transfer of `δ` from `q` to `p` in
`m`. -/
theorem chargedLfp_lt (h : G.IsShareTransfer m m' p q δ)
    {γ : ∀ R, G.Production R → ℝ≥0} (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) :
    G.chargedLfp γ m' ≤ G.chargedLfp γ m ∧
      G.chargedLfp γ m' R < G.chargedLfp γ m R := by
  set x := G.chargedLfp γ m
  have hfix : ∀ S, G.chargedPhiAtShares γ m x S = x S := congrFun hx.fixed
  have hsum : ∑' r, m R r / G.prodCharge γ x r ≠ ⊤ := by
    intro htop
    have hpos := hx.pos R
    rw [← hfix, chargedPhiAtShares_apply, htop, ENNReal.inv_top] at hpos
    exact lt_irrefl 0 hpos
  have hΦR : G.chargedPhiAtShares γ m' x R < x R :=
    (h.chargedPhiAtShares_lt hlt hsum).trans_eq (hfix R)
  have hsup : G.IsSupersolution γ m' x := fun T => by
    by_cases hT : T = R
    · subst hT; exact hΦR.le
    · exact ((h.chargedPhiAtShares_of_ne hT γ x).trans (hfix T)).le
  have hx'x := chargedLfp_le_of_isSupersolution hsup
  refine ⟨hx'x, ?_⟩
  calc G.chargedLfp γ m' R
      = G.chargedPhiAtShares γ m' (G.chargedLfp γ m') R :=
        (congrFun (chargedPhiAtShares_chargedLfp γ m') R).symm
    _ ≤ G.chargedPhiAtShares γ m' x R := (G.chargedPhiAtShares γ m').monotone hx'x R
    _ < x R := hΦR

/-- **A share transfer toward the cheaper production: the least growth at its rule**: at
unnormalised shares `m` whose least fixed point `x = Γ̄_m` is a solved charge with positive
tangent margin `θ`, transfer share from `q` to a production `p` of `R` with `γ_x(p) < γ_x(q)`, and
suppose `Γ̄_{m′} ≥ r·Γ̄_m` for some `r > 0`. Then with `c = Γ̄_{m′}(R)/Γ̄_m(R)`, every other rule
`T` has `c < c/(1 − (1 − c)·θ) ≤ Γ̄_{m′}(T)/Γ̄_m(T)`. -/
theorem chargedLfp_div_lt (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) :
    G.chargedLfp γ m' R / G.chargedLfp γ m R <
        G.chargedLfp γ m' R / G.chargedLfp γ m R /
          (1 - (1 - G.chargedLfp γ m' R / G.chargedLfp γ m R) *
            G.tangentMargin γ m (G.chargedLfp γ m)) ∧
      ∀ T, T ≠ R →
        G.chargedLfp γ m' R / G.chargedLfp γ m R /
            (1 - (1 - G.chargedLfp γ m' R / G.chargedLfp γ m R) *
              G.tangentMargin γ m (G.chargedLfp γ m)) ≤
          G.chargedLfp γ m' T / G.chargedLfp γ m T := by
  obtain ⟨hx'x, hstrict⟩ := h.chargedLfp_lt hx hlt
  exact div_lt_div_of_fixed_of_ne hm hx hθ hr0 hrx hx'x hstrict fun T hT =>
    (h.chargedPhiAtShares_of_ne hT γ _).symm.trans
      (congrFun (chargedPhiAtShares_chargedLfp γ m') T)

/-- The growth facts behind the pricing-output clauses of a transfer toward the cheaper production:
`c = Γ̄_{m′}(R)/Γ̄_m(R) ∈ (0, 1)`, `Γ̄_{m′} ≥ c·Γ̄_m`, and `Γ̄_{m′}` finite at every rule. Here `m′`
is the share transfer of `δ` from `q` to `p` in the unnormalised shares `m`, the least fixed point
`Γ̄_m` is a solved charge with positive tangent margin, and `Γ̄_{m′} ≥ r·Γ̄_m` for some `r > 0`. -/
theorem div_mul_le (h : G.IsShareTransfer m m' p q δ) (hm : G.IsUnnormalizedShares m)
    {γ : ∀ R, G.Production R → ℝ≥0} (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) :
    0 < G.chargedLfp γ m' R / G.chargedLfp γ m R ∧
      G.chargedLfp γ m' R / G.chargedLfp γ m R < 1 ∧
      (∀ S, G.chargedLfp γ m' R / G.chargedLfp γ m R *
        G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) ∧
      ∀ S, G.chargedLfp γ m' S ≠ ⊤ := by
  obtain ⟨hx'x, hstrict⟩ := h.chargedLfp_lt hx hlt
  obtain ⟨h1, h2, h3⟩ := div_mul_le_of_fixed_of_ne hm hx hθ hr0 hrx hx'x hstrict fun T hT =>
    (h.chargedPhiAtShares_of_ne hT γ _).symm.trans
      (congrFun (chargedPhiAtShares_chargedLfp γ m') T)
  exact ⟨h1, h2, h3, fun S => ne_top_of_le_ne_top (hx.ne_top S) (hx'x S)⟩

/-- **The giver is drawn less**: in a transfer toward the cheaper production of `R`,
`P_{Γ̄_{m′}}(q|R) < P_{Γ̄_m}(q|R)`, the pricing outputs at `m′` and at `m`. Here `m′` is the share
transfer of `δ` from `q` to `p` in the unnormalised shares `m`, the least fixed point `Γ̄_m` is a
solved charge with positive tangent margin, and `Γ̄_{m′} ≥ r·Γ̄_m` for some `r > 0`. -/
theorem pricingOutput_giver_lt (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) :
    G.pricingOutput γ m' (G.chargedLfp γ m') R q <
      G.pricingOutput γ m (G.chargedLfp γ m) R q := by
  obtain ⟨hc0, hc1, hcx, hx't⟩ := h.div_mul_le hm hx hθ hlt hr0 hrx
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ m'
  have hcR : x' R = x' R / x R * x R := by
    rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  have hx'pos : 0 < x' R := by
    rw [hcR]; exact ENNReal.mul_pos hc0.ne' (hx.pos R).ne'
  have hmq' : m' R q ≠ 0 := by rw [h.giver]; exact (tsub_pos_of_lt h.lt_giver).ne'
  have hg0 := prodCharge_ne_zero_of_fixed hmq' hx'pos
    (congrFun (chargedPhiAtShares_chargedLfp γ m') R)
  have hgt := prodCharge_ne_top γ hx't q
  calc G.pricingOutput γ m' x' R q < G.pricingOutput γ m x' R q := by
        rw [pricingOutput_apply, pricingOutput_apply, h.giver]
        refine ENNReal.div_lt_div_right hg0 hgt (ENNReal.mul_lt_mul_left hx'pos.ne' (hx't R) ?_)
        exact ENNReal.sub_lt_self (hm R q).2 (hm R q).1.ne' h.pos.ne'
    _ ≤ G.pricingOutput γ m x R q :=
        pricingOutput_le_of_mul_le (γ' := γ) hc0 hc1.le hcx hx.ne_top hcR rfl
          (prodCharge_ne_zero_of_fixed (hm R q).1.ne' (hx.pos R) (congrFun hx.fixed R))

/-- **Every other production of the rule is drawn less**: in a transfer toward the cheaper
production, a production `s ≠ p, q` of `R` with `γ(s) > 0` has `P_{Γ̄_{m′}}(s|R) < P_{Γ̄_m}(s|R)`.
Here `m′` is the share transfer of `δ` from `q` to `p` in the unnormalised shares `m`, the least
fixed point `Γ̄_m` is a solved charge with positive tangent margin, and `Γ̄_{m′} ≥ r·Γ̄_m` for some
`r > 0`. -/
theorem pricingOutput_rival_lt (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S)
    {s : G.Production R} (hsp : s ≠ p) (hsq : s ≠ q) (hγs : 0 < γ R s) :
    G.pricingOutput γ m' (G.chargedLfp γ m') R s <
      G.pricingOutput γ m (G.chargedLfp γ m) R s := by
  obtain ⟨-, hc1, hcx, -⟩ := h.div_mul_le hm hx hθ hlt hr0 hrx
  rw [pricingOutput_apply, h.rival_eq s hsp hsq, ← pricingOutput_apply]
  refine pricingOutput_lt_of_mul_le (γ' := γ) hc1 hcx hx.ne_top (hx.pos R) ?_ rfl hγs
    (hm R s).1 (hm R s).2
  rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]

/-- **The receiver is drawn more**: in a transfer toward the cheaper production,
`P_{Γ̄_m}(p|R) < P_{Γ̄_{m′}}(p|R)`; it holds at any nonnegative function in place of the charge
(positivity is not used). Here `m′` is the share transfer of `δ` from `q` to `p` in the unnormalised
shares `m`, the least fixed point `Γ̄_m` is a solved charge with positive tangent margin, and
`Γ̄_{m′} ≥ r·Γ̄_m` for some `r > 0`. -/
theorem pricingOutput_receiver_lt (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m))
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S) :
    G.pricingOutput γ m (G.chargedLfp γ m) R p <
      G.pricingOutput γ m' (G.chargedLfp γ m') R p := by
  obtain ⟨hc0, hc1, hcx, hx't⟩ := h.div_mul_le hm hx hθ hlt hr0 hrx
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ m'
  have hcR : x' R = x' R / x R * x R := by
    rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  have hx'pos : 0 < x' R := by
    rw [hcR]; exact ENNReal.mul_pos hc0.ne' (hx.pos R).ne'
  have hfix' := congrFun (chargedPhiAtShares_chargedLfp γ m') R
  by_contra hcon
  have hle : ∀ s, G.pricingOutput γ m' x' R s ≤ G.pricingOutput γ m x R s := fun s => by
    by_cases hsp : s = p
    · subst hsp; exact not_lt.mp hcon
    · by_cases hsq : s = q
      · subst hsq; exact (h.pricingOutput_giver_lt hm hx hθ hlt hr0 hrx).le
      · rw [pricingOutput_apply, h.rival_eq s hsp hsq, ← pricingOutput_apply]
        exact pricingOutput_le_of_mul_le (γ' := γ) hc0 hc1.le hcx hx.ne_top hcR rfl
          (prodCharge_ne_zero_of_fixed (hm R s).1.ne' (hx.pos R) (congrFun hx.fixed R))
  have hlt' := ENNReal.tsum_lt_tsum (i := q) (by
      rw [tsum_pricingOutput hx'pos (hx't R) hfix']
      exact ENNReal.one_ne_top) hle (h.pricingOutput_giver_lt hm hx hθ hlt hr0 hrx)
  rw [tsum_pricingOutput hx'pos (hx't R) hfix',
    tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)] at hlt'
  exact lt_irrefl 1 hlt'

/-- **The lower bound under a charge floor**: at a bounded-charge profile `m`, a share transfer `m′`
has `Γ̄_{m′} ≥ r·Γ̄_m` at every rule for some `r > 0`. -/
theorem exists_pos_mul_le_of_mem_boundedChargeProfiles (h : G.IsShareTransfer m m' p q δ)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S := by
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hm' := h.isShareProfile hm.1
  have hsup0 : (⨆ S, G.chargedLfp γ m S) ≠ 0 :=
    ((hx.pos R).trans_le (le_iSup _ R)).ne'
  refine ⟨G.leastCharge γ / ⨆ S, G.chargedLfp γ m S,
    ENNReal.div_pos ((hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne' hm.2.ne, fun S => ?_⟩
  calc G.leastCharge γ / (⨆ S, G.chargedLfp γ m S) * G.chargedLfp γ m S
      ≤ G.leastCharge γ / (⨆ S, G.chargedLfp γ m S) *
          ⨆ S, G.chargedLfp γ m S := mul_le_mul_right (le_iSup _ S) _
    _ = G.leastCharge γ := ENNReal.div_mul_cancel hsup0 hm.2.ne
    _ ≤ G.chargedPhiAtShares γ m' (G.chargedLfp γ m') S :=
        leastCharge_le_chargedPhiAtShares γ (hm'.2 S).le _
    _ = G.chargedLfp γ m' S :=
        congrFun (chargedPhiAtShares_chargedLfp γ m') S

/-- **The transfer keeps the positive rule floor (RF)**: at unnormalised shares under (RF), the
transferred shares satisfy (RF). -/
theorem hasPositiveRuleFloor (h : G.IsShareTransfer m m' p q δ) (hm : G.IsUnnormalizedShares m)
    {γ : ∀ R, G.Production R → ℝ≥0} (hrf : G.HasPositiveRuleFloor γ m) :
    G.HasPositiveRuleFloor γ m' := by
  have hγp : (γ R p : ℝ≥0∞) ≠ 0 := fun h0 =>
    hrf R (ENNReal.tsum_eq_top_of_eq_top ⟨p, by rw [h0]; exact ENNReal.div_zero (hm R p).1.ne'⟩)
  have hγq : (γ R q : ℝ≥0∞) ≠ 0 := fun h0 =>
    hrf R (ENNReal.tsum_eq_top_of_eq_top ⟨q, by rw [h0]; exact ENNReal.div_zero (hm R q).1.ne'⟩)
  intro T
  by_cases hT : T = R
  · subst hT
    have e := h.tsum_div_add (fun r => (γ T r : ℝ≥0∞)) hγq
    refine fun htop => ENNReal.add_ne_top.mpr ⟨hrf T, ENNReal.div_ne_top
      (ne_top_of_lt h.lt_giver) hγp⟩ ?_
    rw [← e, htop, top_add]
  · simp only [h.row_eq T hT]; exact hrf T

/-- **The lower bound on finitely many rules**: at unnormalised shares `m` under the positive rule
floor (RF), with `Γ̄_m` finite at every rule, a share transfer `m′` has `Γ̄_{m′} ≥ r·Γ̄_m` for some
`r > 0`. -/
theorem exists_pos_mul_le_of_finite [Finite V] (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hrf : G.HasPositiveRuleFloor γ m) (hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ S, r * G.chargedLfp γ m S ≤ G.chargedLfp γ m' S := by
  have hrf' := h.hasPositiveRuleFloor hm hrf
  have hpos := chargedLfp_pos hrf'
  refine ⟨⨅ S, G.chargedLfp γ m' S / G.chargedLfp γ m S, ?_, fun S => ?_⟩
  · have : Nonempty V := ⟨R⟩
    obtain ⟨T, hT⟩ := exists_eq_ciInf_of_finite (ι := V) (f := fun S =>
      G.chargedLfp γ m' S / G.chargedLfp γ m S)
    rw [← hT]
    exact ENNReal.div_pos (hpos T).ne' (hfin T)
  · have hx0 : G.chargedLfp γ m S ≠ 0 :=
      (chargedLfp_pos hrf S).ne'
    exact (ENNReal.le_div_iff_mul_le (Or.inl hx0) (Or.inl (hfin S))).mp (iInf_le _ S)

/-- **A share transfer toward the cheaper production at a bounded-charge profile**: on any
countable skeleton under a charge floor, at a share profile `m` of bounded solved charge, transfer
share from `q` to a production `p` of `R` with `γ_x(p) < γ_x(q)` (`x = Γ̄_m`). Then with
`c = Γ̄_{m′}(R)/Γ̄_m(R)` and `θ` the tangent margin, `c < c/(1 − (1 − c)·θ) ≤ Γ̄_{m′}(T)/Γ̄_m(T)`
at every rule `T ≠ R`; the receiver is drawn more, the giver and every other production of `R`
less. -/
theorem selfCompensation_of_mem_boundedChargeProfiles (h : G.IsShareTransfer m m' p q δ)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ)
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) :
    (G.chargedLfp γ m' R / G.chargedLfp γ m R <
        G.chargedLfp γ m' R / G.chargedLfp γ m R /
          (1 - (1 - G.chargedLfp γ m' R / G.chargedLfp γ m R) *
            G.tangentMargin γ m (G.chargedLfp γ m)) ∧
      ∀ T, T ≠ R →
        G.chargedLfp γ m' R / G.chargedLfp γ m R /
            (1 - (1 - G.chargedLfp γ m' R / G.chargedLfp γ m R) *
              G.tangentMargin γ m (G.chargedLfp γ m)) ≤
          G.chargedLfp γ m' T / G.chargedLfp γ m T) ∧
      G.pricingOutput γ m (G.chargedLfp γ m) R p <
        G.pricingOutput γ m' (G.chargedLfp γ m') R p ∧
      G.pricingOutput γ m' (G.chargedLfp γ m') R q <
        G.pricingOutput γ m (G.chargedLfp γ m) R q ∧
      ∀ s, s ≠ p → s ≠ q → G.pricingOutput γ m' (G.chargedLfp γ m') R s <
        G.pricingOutput γ m (G.chargedLfp γ m) R s := by
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hθ := tangentMargin_pos_of_mem_boundedChargeProfiles hfl hm
  have hmu := hm.1.1
  obtain ⟨r, hr0, hrx⟩ := h.exists_pos_mul_le_of_mem_boundedChargeProfiles hfl hm
  obtain ⟨c, hc, hcle⟩ := hfl
  exact ⟨h.chargedLfp_div_lt hmu hx hθ hlt hr0 hrx,
    h.pricingOutput_receiver_lt hmu hx hθ hlt hr0 hrx,
    h.pricingOutput_giver_lt hmu hx hθ hlt hr0 hrx,
    fun s hsp hsq => h.pricingOutput_rival_lt hmu hx hθ hlt hr0 hrx hsp hsq
      (hc.trans_le (hcle R s))⟩

/-- **A share transfer toward the cheaper production on finitely many rules**: on a skeleton with
finitely many rules (a rule may have infinitely many productions), at unnormalised shares `m` under
the positive rule floor (RF) whose least fixed point `x = Γ̄_m` is finite at every rule, transfer
share from `q` to a production `p` of `R` with `γ_x(p) < γ_x(q)`. Then with `c = Γ̄_{m′}(R)/Γ̄_m(R)`
and `θ` the tangent margin, `c < c/(1 − (1 − c)·θ) ≤ Γ̄_{m′}(T)/Γ̄_m(T)` at every rule `T ≠ R`; the
receiver is drawn more, the giver and every other production of `R` less. -/
theorem selfCompensation_of_finite [Finite V] (h : G.IsShareTransfer m m' p q δ)
    (hm : G.IsUnnormalizedShares m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hrf : G.HasPositiveRuleFloor γ m) (hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤)
    (hlt : G.prodCharge γ (G.chargedLfp γ m) p <
      G.prodCharge γ (G.chargedLfp γ m) q) :
    (G.chargedLfp γ m' R / G.chargedLfp γ m R <
        G.chargedLfp γ m' R / G.chargedLfp γ m R /
          (1 - (1 - G.chargedLfp γ m' R / G.chargedLfp γ m R) *
            G.tangentMargin γ m (G.chargedLfp γ m)) ∧
      ∀ T, T ≠ R →
        G.chargedLfp γ m' R / G.chargedLfp γ m R /
            (1 - (1 - G.chargedLfp γ m' R / G.chargedLfp γ m R) *
              G.tangentMargin γ m (G.chargedLfp γ m)) ≤
          G.chargedLfp γ m' T / G.chargedLfp γ m T) ∧
      G.pricingOutput γ m (G.chargedLfp γ m) R p <
        G.pricingOutput γ m' (G.chargedLfp γ m') R p ∧
      G.pricingOutput γ m' (G.chargedLfp γ m') R q <
        G.pricingOutput γ m (G.chargedLfp γ m) R q ∧
      ∀ s, s ≠ p → s ≠ q → G.pricingOutput γ m' (G.chargedLfp γ m') R s <
        G.pricingOutput γ m (G.chargedLfp γ m) R s := by
  have hγ : ∀ T (s : G.Production T), 0 < γ T s := fun T s => by
    refine pos_iff_ne_zero.mpr fun h0 => hrf T (ENNReal.tsum_eq_top_of_eq_top ⟨s, ?_⟩)
    rw [h0, ENNReal.coe_zero]
    exact ENNReal.div_zero (hm T s).1.ne'
  have hx : G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
    ⟨chargedLfp_pos hrf, hfin, chargedPhiAtShares_chargedLfp γ m⟩
  have hθ := tangentMargin_pos_of_finite hm hx fun T => ⟨(G.nonempty T).some, hγ T _⟩
  obtain ⟨r, hr0, hrx⟩ := h.exists_pos_mul_le_of_finite hm hrf hfin
  exact ⟨h.chargedLfp_div_lt hm hx hθ hlt hr0 hrx,
    h.pricingOutput_receiver_lt hm hx hθ hlt hr0 hrx,
    h.pricingOutput_giver_lt hm hx hθ hlt hr0 hrx,
    fun s hsp hsq => h.pricingOutput_rival_lt hm hx hθ hlt hr0 hrx hsp hsq (hγ R s)⟩

/-! ### The receiver dearer, on finitely many rules -/

/-- **Toward the dearer production the charged operator rises at the rule**: if `γ_x(q) < γ_x(p)`,
`γ_x(q) ≠ 0` and `Σ_r m_r/γ_x(r) < ∞`, then `Φ_m(x)(R) < Φ_{m′}(x)(R)`. Here `m′` is the share
transfer of `δ` from `q` to `p` in `m`. -/
theorem chargedPhiAtShares_lt_of_lt (h : G.IsShareTransfer m m' p q δ)
    {γ : ∀ R, G.Production R → ℝ≥0} {x : V → ℝ≥0∞}
    (hlt : G.prodCharge γ x q < G.prodCharge γ x p) (hq0 : G.prodCharge γ x q ≠ 0)
    (hfin : ∑' r, m R r / G.prodCharge γ x r ≠ ⊤) :
    G.chargedPhiAtShares γ m x R < G.chargedPhiAtShares γ m' x R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, ENNReal.inv_lt_inv]
  have hδt : δ ≠ ⊤ := ne_top_of_lt h.lt_giver
  have hd : δ / G.prodCharge γ x p < δ / G.prodCharge γ x q := by
    simp only [div_eq_mul_inv]
    exact ENNReal.mul_lt_mul_right h.pos.ne' hδt (ENNReal.inv_lt_inv.mpr hlt)
  have e := h.tsum_div_add (fun r => G.prodCharge γ x r) hq0
  refine lt_of_add_lt_add_right (a := δ / G.prodCharge γ x q) ?_
  rw [e]
  exact ENNReal.add_lt_add_left hfin hd

/-- **A share transfer toward the dearer production on finitely many rules**: on a productive
skeleton with finitely many rules (a rule may have infinitely many productions), at a share profile
`m` under the positive rule floor (RF), transfer share from `q` to a production `p` of `R` with
`γ_x(q) < γ_x(p)` (`x = Γ̄_m`). Then `Γ̄_m ≤ Γ̄_{m′}` at every rule, the growth `Γ̄_{m′}/Γ̄_m` is
strictly largest at `R`, the receiver is drawn more often and the giver less. -/
theorem selfCompensation_of_finite_of_lt [Finite V] (h : G.IsShareTransfer m m' p q δ)
    (hP : G.Productive) (hm : G.IsShareProfile m) {γ : ∀ R, G.Production R → ℝ≥0}
    (hrf : G.HasPositiveRuleFloor γ m)
    (hlt : G.prodCharge γ (G.chargedLfp γ m) q <
      G.prodCharge γ (G.chargedLfp γ m) p) :
    G.chargedLfp γ m ≤ G.chargedLfp γ m' ∧
      (∀ T, T ≠ R → G.chargedLfp γ m' T / G.chargedLfp γ m T <
        G.chargedLfp γ m' R / G.chargedLfp γ m R) ∧
      G.pricingOutput γ m (G.chargedLfp γ m) R p <
        G.pricingOutput γ m' (G.chargedLfp γ m') R p ∧
      G.pricingOutput γ m' (G.chargedLfp γ m') R q <
        G.pricingOutput γ m (G.chargedLfp γ m) R q := by
  have hmu := hm.1
  have hγ : ∀ T (s : G.Production T), 0 < γ T s := fun T s => by
    refine pos_iff_ne_zero.mpr fun h0 => hrf T (ENNReal.tsum_eq_top_of_eq_top ⟨s, ?_⟩)
    rw [h0, ENNReal.coe_zero]
    exact ENNReal.div_zero (hmu T s).1.ne'
  have hrf' := h.hasPositiveRuleFloor hmu hrf
  have hm' := h.isShareProfile hm
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ m'
  have hxpos : ∀ S, 0 < x S := chargedLfp_pos hrf
  have hx'pos : ∀ S, 0 < x' S := chargedLfp_pos hrf'
  have hxt : ∀ S, x S ≠ ⊤ := fun S =>
    ((chargedLfp_le_structuralBound_of_isProductive γ hmu (hP S)).1.trans_lt
      (chargedLfp_le_structuralBound_of_isProductive γ hmu (hP S)).2).ne
  have hx't : ∀ S, x' S ≠ ⊤ := fun S =>
    ((chargedLfp_le_structuralBound_of_isProductive γ hm'.1 (hP S)).1.trans_lt
      (chargedLfp_le_structuralBound_of_isProductive γ hm'.1 (hP S)).2).ne
  have hfix : ∀ S, G.chargedPhiAtShares γ m x S = x S :=
    congrFun (chargedPhiAtShares_chargedLfp γ m)
  have hfix' : ∀ S, G.chargedPhiAtShares γ m' x' S = x' S :=
    congrFun (chargedPhiAtShares_chargedLfp γ m')
  have hsumR : ∑' r, m R r / G.prodCharge γ x r ≠ ⊤ := by
    intro htop
    have hp0 := hxpos R
    rw [← hfix, chargedPhiAtShares_apply, htop, ENNReal.inv_top] at hp0
    exact lt_irrefl 0 hp0
  have hg0 : ∀ r : G.Production R, G.prodCharge γ x r ≠ 0 := fun r =>
    prodCharge_ne_zero_of_fixed (hmu R r).1.ne' (hxpos R) (hfix R)
  have hΦR : x R < G.chargedPhiAtShares γ m' x R :=
    (hfix R).symm.trans_lt (h.chargedPhiAtShares_lt_of_lt hlt (hg0 q) hsumR)
  -- `x` is a subsolution at `m′` lying below a finite supersolution `K·x′`
  have hsub : G.IsSubsolution γ m' x := fun T => by
    by_cases hT : T = R
    · subst hT; exact hΦR.le
    · exact ((h.chargedPhiAtShares_of_ne hT γ x).trans (hfix T)).ge
  have : Nonempty V := ⟨R⟩
  obtain ⟨T₁, hT₁⟩ := Finite.exists_max fun S => (x S / x' S).toNNReal
  set K : ℝ≥0 := max 1 (x T₁ / x' T₁).toNNReal
  have hxK : x ≤ (K : ℝ≥0∞) • x' := fun S => by
    have hle : x S / x' S ≤ K := by
      rw [← ENNReal.coe_toNNReal (ENNReal.div_ne_top (hxt S) (hx'pos S).ne')]
      exact ENNReal.coe_le_coe.mpr ((hT₁ S).trans (le_max_right _ _))
    rw [Pi.smul_apply, smul_eq_mul]
    exact (ENNReal.div_le_iff (hx'pos S).ne' (hx't S)).mp hle
  have hsup : G.IsSupersolution γ m' ((K : ℝ≥0∞) • x') := by
    refine (chargedPhiAtShares_smul_le γ m' (le_max_left _ _) x').trans_eq ?_
    rw [chargedPhiAtShares_chargedLfp]
  obtain ⟨y, hy, hxy, -⟩ := exists_isSolvedCharge_of_isSubsolution_le hsub hxpos hsup hxK
    fun S => ENNReal.mul_ne_top ENNReal.coe_ne_top (hx't S)
  have hxx' : x ≤ x' := by
    have hyx := (isSolvedCharge_iff_eq_chargedLfp_of_finite hP hγ hm' hrf').mp hy
    rw [hyx] at hxy
    exact hxy
  have hstrict : x R < x' R :=
    hΦR.trans_le (((G.chargedPhiAtShares γ m').monotone hxx' R).trans_eq (hfix' R))
  -- the largest growth
  obtain ⟨T₀, hT₀⟩ := Finite.exists_max fun S => (x' S / x S).toNNReal
  set C : ℝ≥0 := (x' T₀ / x T₀).toNNReal with hCdef
  have hρ : ∀ S, ((x' S / x S).toNNReal : ℝ≥0∞) = x' S / x S := fun S =>
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (hx't S) (hxpos S).ne')
  have hCx : ∀ S, x' S ≤ (C : ℝ≥0∞) * x S := fun S => by
    refine (ENNReal.div_le_iff (hxpos S).ne' (hxt S)).mp ?_
    rw [← hρ S]
    exact ENNReal.coe_le_coe.mpr (hT₀ S)
  have hρR : 1 < x' R / x R := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hxpos R).ne') (Or.inl (hxt R)), one_mul]
    exact hstrict
  have hC1 : 1 < C := by
    refine lt_of_lt_of_le ?_ (hT₀ R)
    rw [← ENNReal.coe_lt_coe, hρ R, ENNReal.coe_one]
    exact hρR
  have hlessT : ∀ T, T ≠ R → x' T < (C : ℝ≥0∞) * x T := fun T hT => by
    calc x' T = G.chargedPhiAtShares γ m x' T :=
          ((h.chargedPhiAtShares_of_ne hT γ x').symm.trans (hfix' T)).symm
      _ ≤ G.chargedPhiAtShares γ m ((C : ℝ≥0∞) • x) T :=
          (G.chargedPhiAtShares γ m).monotone (fun S => by
            rw [Pi.smul_apply, smul_eq_mul]; exact hCx S) T
      _ < C * G.chargedPhiAtShares γ m x T :=
          chargedPhiAtShares_smul_lt hmu hxt hC1 (hγ T (G.nonempty T).some)
            ((hxpos T).trans_eq (hfix T).symm)
      _ = C * x T := by rw [hfix T]
  have hT₀R : T₀ = R := by
    by_contra hne
    have hc : (C : ℝ≥0∞) * x T₀ = x' T₀ := by
      rw [hCdef, hρ T₀, ENNReal.div_mul_cancel (hxpos T₀).ne' (hxt T₀)]
    exact lt_irrefl _ (hc ▸ hlessT T₀ hne)
  have hCR : (C : ℝ≥0∞) = x' R / x R := by rw [hCdef, hρ T₀, hT₀R]
  have hxR' : x' R = (C : ℝ≥0∞) * x R := by
    rw [hCR, ENNReal.div_mul_cancel (hxpos R).ne' (hxt R)]
  -- every output of `R` at `x′` is at least the output at `x`, for the same share
  have hge : ∀ r : G.Production R, G.prodCharge γ x' r ≤ C * G.prodCharge γ x r := fun r => by
    calc G.prodCharge γ x' r ≤ G.prodCharge γ ((C : ℝ≥0∞) • x) r :=
          prodCharge_mono γ (fun S => by rw [Pi.smul_apply, smul_eq_mul]; exact hCx S) r
      _ ≤ C * G.prodCharge γ x r := by
          simp only [prodCharge, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
          refine add_le_add (le_mul_of_one_le_left zero_le (by exact_mod_cast hC1.le))
            (le_of_eq (Finset.sum_congr rfl fun S _ => by ring))
  have hlow : ∀ (a : ℝ≥0∞) (r : G.Production R),
      a * x R / G.prodCharge γ x r ≤ a * x' R / G.prodCharge γ x' r := fun a r => by
    calc a * x R / G.prodCharge γ x r = C * (a * x R) / (C * G.prodCharge γ x r) :=
          (ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hC1).ne')
            ENNReal.coe_ne_top).symm
      _ = a * x' R / (C * G.prodCharge γ x r) := by rw [hxR']; ring_nf
      _ ≤ a * x' R / G.prodCharge γ x' r := ENNReal.div_le_div_left (hge r) _
  have hrec : G.pricingOutput γ m x R p < G.pricingOutput γ m' x' R p := by
    rw [pricingOutput_apply, pricingOutput_apply]
    refine lt_of_lt_of_le ?_ (hlow (m' R p) p)
    refine ENNReal.div_lt_div_right (hg0 p) (prodCharge_ne_top γ hxt p)
      (ENNReal.mul_lt_mul_left (hxpos R).ne' (hxt R) ?_)
    rw [h.receiver]
    exact ENNReal.lt_add_right (hmu R p).2 h.pos.ne'
  refine ⟨hxx', fun T hT => ?_, hrec, ?_⟩
  · rw [← hCR]
    exact (ENNReal.div_lt_iff (Or.inl (hxpos T).ne') (Or.inl (hxt T))).mpr (hlessT T hT)
  · by_contra hcon
    have hle : ∀ r, G.pricingOutput γ m x R r ≤ G.pricingOutput γ m' x' R r := fun r => by
      by_cases hrp : r = p
      · subst hrp; exact hrec.le
      · by_cases hrq : r = q
        · subst hrq; exact not_lt.mp hcon
        · rw [pricingOutput_apply, pricingOutput_apply, h.rival_eq r hrp hrq]
          exact hlow (m R r) r
    have hlt' := ENNReal.tsum_lt_tsum (i := p) (by
        rw [tsum_pricingOutput (hxpos R) (hxt R) (hfix R)]
        exact ENNReal.one_ne_top) hle hrec
    rw [tsum_pricingOutput (hxpos R) (hxt R) (hfix R),
      tsum_pricingOutput (hx'pos R) (hx't R) (hfix' R)] at hlt'
    exact lt_irrefl 1 hlt'

end IsShareTransfer

end CountableSkeleton

end PricedGrammars
