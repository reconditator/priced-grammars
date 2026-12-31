/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveBracket
import PricedGrammars.ChargedOperator.ChargedWellPosed
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Pricing.ProductionChargeMonotonicity
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Monotonicity in a production's share, and a change of any number of shares

Hold the charge `γ` and move share within one rule: the share transfer of `δ` from a
production `q` to a different production `p` of a rule `R`, with `0 < δ < m(q)`, takes a share
vector `m` to the share vector `m'` equal to `m` off `{p, q}`, with `m′(p) = m(p) + δ` and
`m′(q) = m(q) − δ` (`Skeleton.IsShareTransfer`). This module compares the pricing at `(γ, m)`
and at `(γ, m')`: the solved charges `Γ̄`, `Γ̄′` at the rules and through the productions, and
the charts `P`, `P′`. Write `g(T) = Γ̄′(T)/Γ̄(T)` and `g(r) = Γ̄′(r)/Γ̄(r)` for the growth
factors. The standing assumptions are every rule productive, `γ`
positive on every production, and `m` a share vector (then `m'` is one,
`Skeleton.IsShareTransfer.isShareVector`); an admissible grammar meets the first two.

The last section replaces the shares `m` by any positive shares `m'`, at any number of rules and
productions. At a rule `R` the number `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)` gives the direction in
which the change there moves the solved charges: where `σ ≥ 0` at every rule none rises, where
`σ ≤ 0` at every rule none falls, and those that move strictly are those of the rules reaching a
rule with `σ ≠ 0`. For a transfer `σ(R) = δ·(1/Γ̄(p) − 1/Γ̄(q))`.

## Main definitions

* `Skeleton.IsShareTransfer` — the share transfer of `δ` from `q` to `p` at `R`, taking `m`
  to `m'`.
* `Skeleton.shareChangeSum` — the number `σ(R)` of a change of shares.

## Main results

* `Skeleton.IsShareTransfer.isShareVector` — a share transfer takes a share vector to a share
  vector.
* `Skeleton.IsShareTransfer.chart_receiver_lt`, `Skeleton.IsShareTransfer.chart_giver_lt` —
  `P(p|R) < P′(p|R)` and `P′(q|R) < P(q|R)`, whichever of `p`, `q` is the cheaper.
* `Skeleton.chart_strictMonoOn_strictAntiOn_shareTransfer` — along the segment `0 ≤ δ < m(q)` the
  chart of `p` strictly increases in `δ` and that of `q` strictly decreases.
* `Skeleton.IsShareTransfer.chart_div_chart_rival` — every other production `r` of `R` has
  `P′(r|R)/P(r|R) = g(R)/g(r)`.
* `Skeleton.IsShareTransfer.chargedLfp_le_or_le` — when `Γ̄(p) < Γ̄(q)`, `Γ̄′ ≤ Γ̄` at every
  rule and production; when `Γ̄(q) < Γ̄(p)`, `Γ̄ ≤ Γ̄′`.
* `Skeleton.IsShareTransfer.chargedLfp_lt_iff_reach`,
  `Skeleton.IsShareTransfer.prodChargeFun_lt_iff_reach` — in either strict case the solved
  charge at a rule moves strictly exactly at the rules reaching `R`, and the solved charge
  through a production exactly at the productions referencing such a rule; every other rule keeps
  its solved charge.
* `Skeleton.IsShareTransfer.pricing_of_eq` — when `Γ̄(p) = Γ̄(q)`: no solved charge moves,
  `P′(r|R)/P(r|R) = m′(r)/m(r)` on the row of `R`, and every other row is unchanged.
* `Skeleton.IsShareTransfer.growth_lt_growth`, `Skeleton.IsShareTransfer.growth_lt_prodGrowth` —
  when `Γ̄(p) < Γ̄(q)`, `g(R) < g(T)` at every rule `T ≠ R` and `g(R) < g(r)` at every
  production; the reverse inequalities when `Γ̄(q) < Γ̄(p)`.
* `Skeleton.IsShareTransfer.chart_div_chart_of_ne`,
  `Skeleton.IsShareTransfer.chart_lt_chart_iff_of_ne`,
  `Skeleton.IsShareTransfer.prodGrowth_eq_one_of_not_reach` — at a rule `T ≠ R`:
  `P′(r|T)/P(r|T) = g(T)/g(r)` and `1/g(T) = Σ_r P(r|T)/g(r)`; `r` gains exactly when
  `g(r) < g(T)`; a production none of whose references reaches `R` has `g(r) = 1` and never
  gains (resp. loses) when the receiver is the cheaper (resp. the dearer).
* `Skeleton.IsShareTransfer.sign_prodChargeFun_sub` — the sign of `Γ̄(p) − Γ̄(q)` is the same
  after the transfer.
* `Skeleton.shareChange_one_rule` — any change of the shares of one rule `R`: if `σ(R) > 0` no
  solved charge rises, and those that fall are exactly those of the rules reaching `R`; the reverse
  if `σ(R) < 0`; if `σ(R) = 0` none moves. `Skeleton.sign_shareChangeSum` — the number read at the
  solved charges after such a change has the sign of `σ(R)`.
* `Skeleton.chargedLfp_le_of_shareChangeSum_nonneg`,
  `Skeleton.chargedLfp_lt_iff_of_shareChangeSum_nonneg`,
  `Skeleton.prodChargeFun_lt_iff_of_shareChangeSum_nonneg` — a change at any number of rules with
  `σ ≥ 0` everywhere: `Γ̄′ ≤ Γ̄`, strictly exactly at the rules reaching a rule with `σ > 0`, and
  through the productions exactly at those referencing such a rule.
* `Skeleton.le_chargedLfp_of_shareChangeSum_nonpos`,
  `Skeleton.lt_chargedLfp_iff_of_shareChangeSum_nonpos`,
  `Skeleton.lt_prodChargeFun_iff_of_shareChangeSum_nonpos` — the reverse where `σ ≤ 0` everywhere.
* `Skeleton.chargedLfp_eq_of_shareChangeSum_eq_zero`, `Skeleton.chargedLfp_eq_of_forall_reach` — no
  solved charge moves where `σ = 0` everywhere, nor that of a rule reaching no rule with `σ ≠ 0`.
* `Skeleton.sum_mul_inv_prodCharge_eq_add_shareChangeSum`,
  `Skeleton.shareChangeSum_eq_zero_of_eq`, `Skeleton.chargedPhiAtShares_lt_of_prodCharge_lt`,
  `Skeleton.prodCharge_lt_of_reference`, `Skeleton.Reach.induction_back` — supporting statements.

## Modeling decisions

* **The transfer is a second share vector.** The transfer is given by the shares `m`, `m'` and the
  predicate `Skeleton.IsShareTransfer`, which records `p ≠ q` and `0 < δ < m(q)` as in the
  definition of a transfer; that `m'` is a share vector when `m` is one is proved
  (`Skeleton.IsShareTransfer.isShareVector`). The charge is held; the shares are edited as
  themselves, and the probabilities are the chart, an output of the charge and the shares.
* **The pricing is the from-zero solve.** `Γ̄` is `chargedLfp`, `Γ̄(r)` is
  `prodChargeFun` at it, and `P` is `chart`.
* **Finite comparison, no derivative.** At the transfer rule the charged operator at `m'`
  evaluated at `Γ̄` has denominator `Σ_r m(r)/Γ̄(r) + δ·(1/Γ̄(p) − 1/Γ̄(q))`, and it agrees with
  the operator at `m` at every other rule; so `Γ̄` is a supersolution or a subsolution at
  `(γ, m')`. The minimum of `g` over the finite rule set is attained, and the positive charge
  of every production puts every production growth strictly above it. The strictly dearer
  receiver is the transfer back from `p` to `q` at `m'`, whose receiver is then strictly the
  cheaper (`Skeleton.IsShareTransfer.symm` and the no-reversal results).
* **Reachability** is `Skeleton.Reach`, reflexive.

## Scope

* The results assume every rule productive, a charge positive on every
  production and a share vector `m` (in the last section two families of positive shares, normalised
  or not); nothing is assumed on the grammar's shape (acyclic or
  cyclic, linear or branching), on the references of `p` and `q`, on reachability or on the size
  of `δ`.
* The comparison of the charts and of the growth factors is for one transfer between two productions
  of one rule. For any other change the direction of the solved charges is given where the numbers
  `σ(R)` have one sign; when `σ` is positive at one changed rule and negative at another, no
  direction is stated.
* The comparisons are between two points of the segment of transfers; nothing is said about rates
  or derivatives in `δ`.
* Only solved charges and charts are compared. At the unit charge the solved charge is the
  expected size, and the size law need not rise in the stochastic order with it
  (`PricedGrammars.ShareMoveSizeWitness.shareMove_not_sizeOrdered`).
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-- Flipping a strict comparison of two positive ratios. -/
theorem div_lt_div_flip {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a / b < c / d) : d / c < b / a := by
  have := (inv_lt_inv₀ (div_pos hc hd) (div_pos ha hb)).2 h
  rwa [inv_div, inv_div] at this

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The share transfer -/

variable (G) in
/-- **A share transfer** of `δ` from the production `q` to a different production `p` of a rule `R`,
with `0 < δ < m(q)`: the shares `m'` equal the shares `m` at every production other than `p` and
`q`, and `m′(p) = m(p) + δ`, `m′(q) = m(q) − δ`. -/
structure IsShareTransfer (m m' : G.ProdFun) {R : V} (p q : G.Production R) (δ : ℝ) : Prop where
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
  /-- Every other production keeps its share. -/
  off : ∀ T (r : G.Production T), (⟨T, r⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ →
    (⟨T, r⟩ : (T : V) × G.Production T) ≠ ⟨R, q⟩ → m' T r = m T r

namespace IsShareTransfer

variable {m m' : G.ProdFun} {R : V} {p q : G.Production R} {δ : ℝ}

/-- **The transfer back.** At positive shares `m`, a share transfer of `δ` from `q` to `p`
taking `m` to `m'` read backwards is a share transfer of `δ` from `p` to `q` taking `m'` to
`m`. -/
theorem symm (h : G.IsShareTransfer m m' p q δ) (hm : ∀ T (r : G.Production T), 0 < m T r) :
    G.IsShareTransfer m' m q p δ :=
  ⟨h.ne.symm, h.pos, by linarith [h.receiver, hm R p], by linarith [h.giver],
    by linarith [h.receiver], fun T r h₁ h₂ => (h.off T r h₂ h₁).symm⟩

/-- A share transfer at `R` leaves the row of every other rule unchanged. -/
theorem row_eq (h : G.IsShareTransfer m m' p q δ) {T : V} (hT : T ≠ R) (r : G.Production T) :
    m' T r = m T r :=
  h.off T r (fun e => hT (congrArg Sigma.fst e)) (fun e => hT (congrArg Sigma.fst e))

/-- A share transfer leaves the share of every other production of its rule unchanged. -/
theorem rival_eq (h : G.IsShareTransfer m m' p q δ) {r : G.Production R} (hp : r ≠ p)
    (hq : r ≠ q) : m' R r = m R r :=
  h.off R r (fun e => hp (eq_of_heq (Sigma.mk.inj_iff.mp e).2))
    (fun e => hq (eq_of_heq (Sigma.mk.inj_iff.mp e).2))

/-- **A sum against the shares after the transfer**:
`Σ_r m′(r)·w(r) = Σ_r m(r)·w(r) + δ·(w(p) − w(q))` for every `w` on the productions of `R`. Here
`m'` is `m` after the share transfer of `δ` from `q` to `p` at `R`. -/
theorem sum_mul (h : G.IsShareTransfer m m' p q δ) (w : G.Production R → ℝ) :
    ∑ r, m' R r * w r = ∑ r, m R r * w r + δ * (w p - w q) := by
  have hd : ∑ r, (m' R r - m R r) * w r = δ * (w p - w q) := by
    rw [Fintype.sum_eq_add p q h.ne fun r hr => by rw [h.rival_eq hr.1 hr.2, sub_self, zero_mul],
      h.receiver, h.giver]
    ring
  simp only [sub_mul, Finset.sum_sub_distrib] at hd
  linarith

/-- **A share transfer takes a share vector to a share vector.** Here `m` is a share vector and `m'`
is `m` after the share transfer of `δ` from `q` to `p` at `R`. -/
theorem isShareVector (h : G.IsShareTransfer m m' p q δ) (hm : G.IsShareVector m) :
    G.IsShareVector m' := by
  refine ⟨fun T r => ?_, fun T => ?_⟩
  · by_cases hp : (⟨T, r⟩ : (T : V) × G.Production T) = ⟨R, p⟩
    · cases hp
      linarith [h.receiver, hm.1 R p, h.pos]
    by_cases hq : (⟨T, r⟩ : (T : V) × G.Production T) = ⟨R, q⟩
    · cases hq
      linarith [h.giver, h.lt_giver]
    rw [h.off T r hp hq]
    exact hm.1 T r
  · by_cases hT : T = R
    · subst hT
      have h1 := h.sum_mul fun _ => (1 : ℝ)
      simp only [mul_one, sub_self, mul_zero, add_zero] at h1
      rw [h1]
      exact hm.2 T
    · rw [← hm.2 T]
      exact Finset.sum_congr rfl fun r _ => h.row_eq hT r

/-- A share transfer at `R` leaves the charged operator at shares unchanged at every other
rule. -/
theorem chargedPhiAtShares_of_ne (h : G.IsShareTransfer m m' p q δ) {T : V} (hT : T ≠ R)
    (γ : G.ProdFun) (x : V → ℝ) :
    G.chargedPhiAtShares γ m' x T = G.chargedPhiAtShares γ m x T :=
  Skeleton.chargedPhiAtShares_congr_on (D := fun _ => True) (fun r => h.row_eq hT r)
    (fun _ _ _ _ => trivial) (fun _ _ => rfl)

/-- **The operator at the transfer rule falls when the receiver is no dearer.** At strictly positive
shares `m` and a state whose production charges are positive at `R`, if the production charge of `p`
is at most that of `q`, the charged operator at `m'` is at most the one at `m` at `R`. Here `m'` is
`m` after the share transfer of `δ` from `q` to `p` at `R`. -/
theorem chargedPhiAtShares_le (h : G.IsShareTransfer m m' p q δ)
    {γ : G.ProdFun} {x : V → ℝ} (hm : ∀ T (r : G.Production T), 0 < m T r)
    (hx : ∀ r : G.Production R, 0 < G.prodCharge γ x r)
    (hle : G.prodCharge γ x p ≤ G.prodCharge γ x q) :
    G.chargedPhiAtShares γ m' x R ≤ G.chargedPhiAtShares γ m x R := by
  have hs := h.sum_mul fun r => (G.prodCharge γ x r)⁻¹
  beta_reduce at hs
  rw [chargedPhiAtShares_apply,
    chargedPhiAtShares_apply, hs]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (sum_mul_inv_prodCharge_pos hm hx)
    (le_add_of_nonneg_right (mul_nonneg h.pos.le (sub_nonneg.2 (inv_anti₀ (hx p) hle))))

/-- **Strictly, when the receiver is strictly cheaper.** At strictly positive shares `m` and a state
whose production charges are positive at `R`, if the production charge of `p` is less than that of
`q`, the charged operator at `m'` is strictly less than the one at `m` at `R`. Here `m'` is `m`
after the share transfer of `δ` from `q` to `p` at `R`. -/
theorem chargedPhiAtShares_lt (h : G.IsShareTransfer m m' p q δ)
    {γ : G.ProdFun} {x : V → ℝ} (hm : ∀ T (r : G.Production T), 0 < m T r)
    (hx : ∀ r : G.Production R, 0 < G.prodCharge γ x r)
    (hlt : G.prodCharge γ x p < G.prodCharge γ x q) :
    G.chargedPhiAtShares γ m' x R < G.chargedPhiAtShares γ m x R := by
  have hs := h.sum_mul fun r => (G.prodCharge γ x r)⁻¹
  beta_reduce at hs
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  rw [chargedPhiAtShares_apply,
    chargedPhiAtShares_apply, hs]
  exact div_lt_div_of_pos_left hn (sum_mul_inv_prodCharge_pos hm hx)
    (lt_add_of_pos_right _ (mul_pos h.pos (sub_pos.2 (inv_strictAnti₀ (hx p) hlt))))

/-! ### The pricing before and after a transfer -/

section Pricing

variable {γ : G.ProdFun} (hpr : G.Productive) (hγ : G.IsPositiveCharge γ)
  (hm : G.IsShareVector m) (ht : G.IsShareTransfer m m' p q δ)
include hpr hγ hm ht

/-- **A transfer to the cheaper production lowers every solved charge.** When `Γ̄(p) ≤ Γ̄(q)` at the
pricing of `(γ, m)`, the pricing of `(γ, m')` has `Γ̄′ ≤ Γ̄` at every rule: `Γ̄` is a supersolution
at `(γ, m')`. Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem chargedLfp_le
    (hle : G.prodChargeFun γ (G.chargedLfp γ m) R p ≤
      G.prodChargeFun γ (G.chargedLfp γ m) R q) (T : V) :
    G.chargedLfp γ m' T ≤ G.chargedLfp γ m T := by
  have hm' := ht.isShareVector hm
  have hΓ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  refine ChargedLfp.chargedLfp_le_of_isSupersolution hγ hm'.1
    ⟨hΓ.1, fun U => ?_⟩ T
  by_cases hU : U = R
  · rw [hU]
    conv_rhs => rw [← hΓ.2 R]
    exact ht.chargedPhiAtShares_le hm.1 (fun r => prodCharge_pos_of_pos_charge hγ hΓ.1 r) hle
  · rw [ht.chargedPhiAtShares_of_ne hU, hΓ.2 U]

/-- **A transfer to the dearer production raises every solved charge.** When `Γ̄(q) ≤ Γ̄(p)` at the
pricing of `(γ, m)`, the pricing of `(γ, m')` has `Γ̄ ≤ Γ̄′` at every rule: `Γ̄` is a subsolution at
`(γ, m')`. Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem le_chargedLfp
    (hle : G.prodChargeFun γ (G.chargedLfp γ m) R q ≤
      G.prodChargeFun γ (G.chargedLfp γ m) R p) (T : V) :
    G.chargedLfp γ m T ≤ G.chargedLfp γ m' T := by
  have hm' := ht.isShareVector hm
  classical
  have hΓ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  have hΓ' :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr
  refine (ChargedSolveBracket.subsolution_bracket hγ hm'.1 hΓ' ⟨hΓ.1, fun U => ?_⟩).1 T
  by_cases hU : U = R
  · rw [hU]
    conv_lhs => rw [← hΓ.2 R]
    exact (ht.symm hm.1).chargedPhiAtShares_le hm'.1
      (fun r => prodCharge_pos_of_pos_charge hγ hΓ.1 r) hle
  · rw [ht.chargedPhiAtShares_of_ne hU, hΓ.2 U]

/-- **No change at a tie.** When `Γ̄(p) = Γ̄(q)`, the transfer leaves every solved charge unchanged.
Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem chargedLfp_eq
    (heq : G.prodChargeFun γ (G.chargedLfp γ m) R p =
      G.prodChargeFun γ (G.chargedLfp γ m) R q) :
    G.chargedLfp γ m' = G.chargedLfp γ m :=
  funext fun T => le_antisymm (chargedLfp_le hpr hγ hm ht heq.le T)
    (le_chargedLfp hpr hγ hm ht heq.ge T)

/-- **The transfer rule's solved charge falls strictly** when the receiver is strictly the cheaper.
Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem chargedLfp_lt_self
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.prodChargeFun γ (G.chargedLfp γ m) R q) :
    G.chargedLfp γ m' R < G.chargedLfp γ m R := by
  have hm' := ht.isShareVector hm
  have hΓ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr
  have hΓ' :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr
  calc G.chargedLfp γ m' R
      = G.chargedPhiAtShares γ m' (G.chargedLfp γ m') R := (hΓ'.2 R).symm
    _ ≤ G.chargedPhiAtShares γ m' (G.chargedLfp γ m) R :=
        chargedPhiAtShares_mono hm'.1 (chargedLfp_le hpr hγ hm ht hlt.le)
          (fun _ r => prodCharge_pos_of_pos_charge hγ hΓ'.1 r) R
    _ < G.chargedPhiAtShares γ m (G.chargedLfp γ m) R :=
        ht.chargedPhiAtShares_lt hm.1 (fun r => prodCharge_pos_of_pos_charge hγ hΓ.1 r) hlt
    _ = G.chargedLfp γ m R := hΓ.2 R

omit hpr hγ hm in
/-- **Rules that cannot reach the transfer rule keep their solved charge.** Here `m'` is `m` after
the share transfer of `δ` from `q` to `p` at `R`. -/
theorem chargedLfp_eq_of_not_reach {T : V} (hT : ¬ G.Reach T R) :
    G.chargedLfp γ m' T = G.chargedLfp γ m T := by
  refine (chargedLfp_congr_reach (fun _ _ _ => rfl) fun U hU r => ?_).symm
  refine (ht.row_eq (fun e => hT ?_) r).symm
  rw [← e]
  exact hU

/-- **The proportional fall is largest at the transfer rule, and only there.** When the receiver is
strictly the cheaper, with `g(T) = Γ̄′(T)/Γ̄(T)` and `g(r) = Γ̄′(r)/Γ̄(r)`: `g(R) < g(T)` at every
rule `T ≠ R`, and `g(R) < g(r)` at every production `r`, `p` and `q` included. Here the skeleton is
productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the share transfer of
`δ` from `q` to `p` at `R`, and `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`. -/
theorem growth_min
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.prodChargeFun γ (G.chargedLfp γ m) R q) :
    (∀ T, T ≠ R → G.chargedLfp γ m' R / G.chargedLfp γ m R <
      G.chargedLfp γ m' T / G.chargedLfp γ m T) ∧
    ∀ T (r : G.Production T),
      G.chargedLfp γ m' R / G.chargedLfp γ m R <
        G.prodChargeFun γ (G.chargedLfp γ m') T r /
          G.prodChargeFun γ (G.chargedLfp γ m) T r := by
  have hm' := ht.isShareVector hm
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  have : Nonempty V := ⟨R⟩
  obtain ⟨T₀, hT₀⟩ := Finite.exists_min fun T =>
    G.chargedLfp γ m' T / G.chargedLfp γ m T
  set θ₀ := G.chargedLfp γ m' T₀ / G.chargedLfp γ m T₀ with hθ₀
  have hθ₀pos : 0 < θ₀ := div_pos (h₂.solvedCharge_pos T₀) (h₁.solvedCharge_pos T₀)
  have hθR : G.chargedLfp γ m' R / G.chargedLfp γ m R < 1 :=
    (div_lt_one (h₁.solvedCharge_pos R)).2
      (chargedLfp_lt_self hpr hγ hm ht hlt)
  have hθ₀1 : θ₀ < 1 := (hT₀ R).trans_lt hθR
  have hB : ∀ T (r : G.Production T),
      θ₀ * G.prodChargeFun γ (G.chargedLfp γ m) T r <
        G.prodChargeFun γ (G.chargedLfp γ m') T r := fun T r =>
    mul_prodCharge_lt_of_charge hθ₀1
      (fun S => (le_div_iff₀ (h₁.solvedCharge_pos S)).1 (hT₀ S)) (hγ T r)
  have hC : ∀ T, T ≠ R → θ₀ < G.chargedLfp γ m' T / G.chargedLfp γ m T := by
    intro T hT
    obtain ⟨r₀⟩ : Nonempty (G.Production T) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero T))
    exact (lt_div_iff₀ (h₁.solvedCharge_pos T)).2
      (mul_chargedLfp_lt_of_shareRow hpr hγ hm hm' hθ₀pos T
        (fun r => (ht.row_eq hT r).symm) (fun r => (hB T r).le) ⟨r₀, hB T r₀⟩)
  have hR : T₀ = R := by
    by_contra h
    exact lt_irrefl _ (hC T₀ h)
  subst hR
  exact ⟨hC, fun T r => (lt_div_iff₀ (h₁.prodSolvedCharge_pos T r)).2 (hB T r)⟩

/-- **Where the solved charges at the rules fall.** When the receiver is strictly the cheaper,
`Γ̄′(T) < Γ̄(T)` exactly at the rules `T` that reach `R` (`R` included). Here the skeleton is
productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the share transfer of
`δ` from `q` to `p` at `R`, and `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`. -/
theorem chargedLfp_lt_iff
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.prodChargeFun γ (G.chargedLfp γ m) R q) (T : V) :
    G.chargedLfp γ m' T < G.chargedLfp γ m T ↔ G.Reach T R := by
  have hm' := ht.isShareVector hm
  have hW := chargedLfp_le hpr hγ hm ht hlt.le
  refine ⟨fun h => ?_, fun hT => ?_⟩
  · by_contra hT
    rw [ht.chargedLfp_eq_of_not_reach hT] at h
    exact lt_irrefl _ h
  have step : ∀ T U : V, Condensation.Refs G T U →
      G.chargedLfp γ m' U < G.chargedLfp γ m U →
        G.chargedLfp γ m' T < G.chargedLfp γ m T := by
    rintro T U ⟨r, hr⟩ hU
    by_cases hTR : T = R
    · rw [hTR]
      exact chargedLfp_lt_self hpr hγ hm ht hlt
    · have h := mul_chargedLfp_lt_of_shareRow hpr hγ hm' hm one_pos T
        (fun r => ht.row_eq hTR r) (fun r => by rw [one_mul]; exact prodCharge_mono hW r)
        ⟨r, by
          have h := mul_prodCharge_lt_of_reference (x := G.chargedLfp γ m)
            (y := G.chargedLfp γ m') (fun T r => (hγ T r).le) le_rfl
            (fun S => by rw [one_mul]; exact hW S) hr (by rw [one_mul]; exact hU)
          rw [one_mul] at h ⊢
          exact h⟩
      rwa [one_mul] at h
  have hR := chargedLfp_lt_self hpr hγ hm ht hlt
  rcases (G.reach_iff_eq_or_reach).1 hT with h | h
  · subst h; exact hR
  · clear hT
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact step _ _ h hR
    | head h _ ih => exact step _ _ h ih

/-- **Where the solved charges through the productions fall.** When the receiver is strictly the
cheaper, `Γ̄′(r) < Γ̄(r)` exactly at the productions `r` referencing a rule that reaches `R`. Here
the skeleton is productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the
share transfer of `δ` from `q` to `p` at `R`, and `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)`
and `(γ, m')`. -/
theorem prodChargeFun_lt_iff
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.prodChargeFun γ (G.chargedLfp γ m) R q) (T : V) (r : G.Production T) :
    G.prodChargeFun γ (G.chargedLfp γ m') T r <
        G.prodChargeFun γ (G.chargedLfp γ m) T r ↔
      ∃ U, G.mult T r U ≠ 0 ∧ G.Reach U R := by
  have hW := chargedLfp_le hpr hγ hm ht hlt.le
  refine ⟨fun h => ?_, fun ⟨U, hU, hUR⟩ => ?_⟩
  · by_contra hcon
    simp only [not_exists, not_and] at hcon
    have heq : G.prodChargeFun γ (G.chargedLfp γ m') T r =
        G.prodChargeFun γ (G.chargedLfp γ m) T r := by
      rw [prodChargeFun_apply, prodChargeFun_apply]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : G.mult T r S = 0
      · simp [hS]
      · rw [ht.chargedLfp_eq_of_not_reach (hcon S hS)]
    exact lt_irrefl _ (heq ▸ h)
  · have h := mul_prodCharge_lt_of_reference (x := G.chargedLfp γ m)
      (y := G.chargedLfp γ m') (fun T r => (hγ T r).le) le_rfl
      (fun S => by rw [one_mul]; exact hW S) hU
      (by rw [one_mul]; exact (chargedLfp_lt_iff hpr hγ hm ht hlt U).2 hUR)
    rw [one_mul] at h
    exact h

/-- **The receiver gains and the giver loses** when the receiver is strictly the cheaper. Here the
skeleton is productive, `γ` is a positive charge, `m` is a share vector, and `m'` is `m` after the
share transfer of `δ` from `q` to `p` at `R`. -/
theorem chart_lt_of_lt
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.prodChargeFun γ (G.chargedLfp γ m) R q) :
    G.chart γ m R p < G.chart γ m' R p ∧ G.chart γ m' R q < G.chart γ m R q := by
  have hm' := ht.isShareVector hm
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  have hgR : 0 < G.chargedLfp γ m' R / G.chargedLfp γ m R :=
    div_pos (h₂.solvedCharge_pos R) (h₁.solvedCharge_pos R)
  have hmin := (growth_min hpr hγ hm ht hlt).2 R
  have hfall : ∀ r : G.Production R, r ≠ p → G.chart γ m' R r < G.chart γ m R r := by
    intro r hrp
    have hP := chart_pos_of_isShareVector hpr hγ hm R r
    have hgp : 0 < G.prodChargeFun γ (G.chargedLfp γ m') R r /
        G.prodChargeFun γ (G.chargedLfp γ m) R r :=
      div_pos (h₂.prodSolvedCharge_pos R r) (h₁.prodSolvedCharge_pos R r)
    have hg1 := (div_lt_one hgp).2 (hmin r)
    have hs1 : m' R r / m R r ≤ 1 := by
      rw [div_le_one (hm.1 R r)]
      by_cases hrq : r = q
      · rw [hrq, ht.giver]; linarith [ht.pos]
      · rw [ht.rival_eq hrp hrq]
    have hratio := chart_div_chart_of_shares hpr hγ hm hm' R r
    have h1 : G.chart γ m' R r / G.chart γ m R r < 1 := by
      rw [hratio]
      calc m' R r / m R r * _ ≤ 1 * _ :=
            mul_le_mul_of_nonneg_right hs1 (div_pos hgR hgp).le
        _ < 1 := by rw [one_mul]; exact hg1
    exact (div_lt_one hP).1 h1
  refine ⟨?_, hfall q ht.ne.symm⟩
  classical
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hP' := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm'.1
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  have hs := hP.2 R
  have hs' := hP'.2 R
  rw [← chart_eq] at hs hs'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hs hs'
  have hlt' : ∑ r ∈ Finset.univ.erase p, G.chart γ m' R r <
      ∑ r ∈ Finset.univ.erase p, G.chart γ m R r :=
    Finset.sum_lt_sum_of_nonempty ⟨q, Finset.mem_erase.2 ⟨ht.ne.symm, Finset.mem_univ q⟩⟩
      fun r hr => hfall r (Finset.ne_of_mem_erase hr)
  linarith

/-- **No reversal, the cheaper receiver.** When the receiver is strictly the cheaper before the
transfer, it is strictly the cheaper after it. Here the skeleton is productive, `γ` is a positive
charge, `m` is a share vector, and `m'` is `m` after the share transfer of `δ` from `q` to `p` at
`R`. -/
theorem prodChargeFun_lt_of_lt
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R p <
      G.prodChargeFun γ (G.chargedLfp γ m) R q) :
    G.prodChargeFun γ (G.chargedLfp γ m') R p <
      G.prodChargeFun γ (G.chargedLfp γ m') R q := by
  have hm' := ht.isShareVector hm
  by_contra hc
  have hc' := not_lt.1 hc
  have heq : G.chargedLfp γ m' = G.chargedLfp γ m := funext fun T =>
    le_antisymm (chargedLfp_le hpr hγ hm ht hlt.le T)
      (chargedLfp_le hpr hγ hm' (ht.symm hm.1) hc' T)
  rw [heq] at hc'
  exact absurd hlt (not_lt.2 hc')

/-- **No reversal, the dearer receiver.** When the receiver is strictly the dearer before the
transfer, it is strictly the dearer after it. Here the skeleton is productive, `γ` is a positive
charge, `m` is a share vector, and `m'` is `m` after the share transfer of `δ` from `q` to `p` at
`R`. -/
theorem prodChargeFun_lt_of_lt'
    (hlt : G.prodChargeFun γ (G.chargedLfp γ m) R q <
      G.prodChargeFun γ (G.chargedLfp γ m) R p) :
    G.prodChargeFun γ (G.chargedLfp γ m') R q <
      G.prodChargeFun γ (G.chargedLfp γ m') R p := by
  have hm' := ht.isShareVector hm
  by_contra hc
  have hc' := not_lt.1 hc
  have heq : G.chargedLfp γ m' = G.chargedLfp γ m := funext fun T =>
    le_antisymm (le_chargedLfp hpr hγ hm' (ht.symm hm.1) hc' T)
      (le_chargedLfp hpr hγ hm ht hlt.le T)
  rw [heq] at hc'
  exact absurd hlt (not_lt.2 hc')

/-- **No reversal.** The sign of `Γ̄(p) − Γ̄(q)` is the same before and after the transfer: the
receiver is the cheaper of the two after the transfer exactly when it was before. Here the skeleton
is productive, `γ` is a positive charge, `m` is a share vector, and `m'` is `m` after the share
transfer of `δ` from `q` to `p` at `R`. -/
theorem sign_prodChargeFun_sub :
    SignType.sign (G.prodChargeFun γ (G.chargedLfp γ m') R p -
        G.prodChargeFun γ (G.chargedLfp γ m') R q) =
      SignType.sign (G.prodChargeFun γ (G.chargedLfp γ m) R p -
        G.prodChargeFun γ (G.chargedLfp γ m) R q) := by
  rcases lt_trichotomy (G.prodChargeFun γ (G.chargedLfp γ m) R p)
    (G.prodChargeFun γ (G.chargedLfp γ m) R q) with h | h | h
  · rw [sign_neg (sub_neg.2 h),
      sign_neg (sub_neg.2 (prodChargeFun_lt_of_lt hpr hγ hm ht h))]
  · rw [chargedLfp_eq hpr hγ hm ht h]
  · rw [sign_pos (sub_pos.2 h),
      sign_pos (sub_pos.2 (prodChargeFun_lt_of_lt' hpr hγ hm ht h))]

/-- **Every solved charge moves one way.** When the receiver is strictly the cheaper, `Γ̄′ ≤ Γ̄` at
every rule and through every production; when it is strictly the dearer, `Γ̄ ≤ Γ̄′` at every rule
and through every production. Here the skeleton is productive, `γ` is a positive charge, `m` is a
share vector, `m'` is `m` after the share transfer of `δ` from `q` to `p` at `R`, and `Γ̄` and `Γ̄′`
are the solved charges at `(γ, m)` and `(γ, m')`. -/
theorem chargedLfp_le_or_le :
    (G.prodChargeFun γ (G.chargedLfp γ m) R p <
        G.prodChargeFun γ (G.chargedLfp γ m) R q →
      (∀ T, G.chargedLfp γ m' T ≤ G.chargedLfp γ m T) ∧
        ∀ T (r : G.Production T), G.prodChargeFun γ (G.chargedLfp γ m') T r ≤
          G.prodChargeFun γ (G.chargedLfp γ m) T r) ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.prodChargeFun γ (G.chargedLfp γ m) R p →
      (∀ T, G.chargedLfp γ m T ≤ G.chargedLfp γ m' T) ∧
        ∀ T (r : G.Production T), G.prodChargeFun γ (G.chargedLfp γ m) T r ≤
          G.prodChargeFun γ (G.chargedLfp γ m') T r) :=
  ⟨fun h => ⟨chargedLfp_le hpr hγ hm ht h.le,
      fun _ r => prodCharge_mono (chargedLfp_le hpr hγ hm ht h.le) r⟩,
    fun h => ⟨le_chargedLfp hpr hγ hm ht h.le,
      fun _ r => prodCharge_mono (le_chargedLfp hpr hγ hm ht h.le) r⟩⟩

/-- **Where the solved charges at the rules move.** When the receiver is strictly the cheaper,
`Γ̄′(T) < Γ̄(T)` exactly at the rules that reach `R`; when it is strictly the dearer,
`Γ̄(T) < Γ̄′(T)` exactly there; in both cases `Γ̄′(T) = Γ̄(T)` at every other rule. Here the
skeleton is productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the share
transfer of `δ` from `q` to `p` at `R`, and `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and
`(γ, m')`. -/
theorem chargedLfp_lt_iff_reach :
    (G.prodChargeFun γ (G.chargedLfp γ m) R p <
        G.prodChargeFun γ (G.chargedLfp γ m) R q →
      ∀ T, (G.chargedLfp γ m' T < G.chargedLfp γ m T ↔ G.Reach T R) ∧
        (¬ G.Reach T R → G.chargedLfp γ m' T = G.chargedLfp γ m T)) ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.prodChargeFun γ (G.chargedLfp γ m) R p →
      ∀ T, (G.chargedLfp γ m T < G.chargedLfp γ m' T ↔ G.Reach T R) ∧
        (¬ G.Reach T R → G.chargedLfp γ m' T = G.chargedLfp γ m T)) :=
  ⟨fun h T => ⟨chargedLfp_lt_iff hpr hγ hm ht h T,
      fun hT => ht.chargedLfp_eq_of_not_reach hT⟩,
    fun h T => ⟨chargedLfp_lt_iff hpr hγ (ht.isShareVector hm) (ht.symm hm.1)
      (prodChargeFun_lt_of_lt' hpr hγ hm ht h) T,
      fun hT => ht.chargedLfp_eq_of_not_reach hT⟩⟩

/-- **Where the solved charges through the productions move.** When the receiver is strictly the
cheaper, `Γ̄′(r) < Γ̄(r)` exactly at the productions referencing a rule that reaches `R`; when it is
strictly the dearer, `Γ̄(r) < Γ̄′(r)` exactly there. Here the skeleton is productive, `γ` is a
positive charge, `m` is a share vector, `m'` is `m` after the share transfer of `δ` from `q` to `p`
at `R`, and `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`. -/
theorem prodChargeFun_lt_iff_reach :
    (G.prodChargeFun γ (G.chargedLfp γ m) R p <
        G.prodChargeFun γ (G.chargedLfp γ m) R q →
      ∀ T (r : G.Production T),
        G.prodChargeFun γ (G.chargedLfp γ m') T r <
            G.prodChargeFun γ (G.chargedLfp γ m) T r ↔
          ∃ U, G.mult T r U ≠ 0 ∧ G.Reach U R) ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.prodChargeFun γ (G.chargedLfp γ m) R p →
      ∀ T (r : G.Production T),
        G.prodChargeFun γ (G.chargedLfp γ m) T r <
            G.prodChargeFun γ (G.chargedLfp γ m') T r ↔
          ∃ U, G.mult T r U ≠ 0 ∧ G.Reach U R) :=
  ⟨fun h T r => prodChargeFun_lt_iff hpr hγ hm ht h T r,
    fun h T r => prodChargeFun_lt_iff hpr hγ (ht.isShareVector hm) (ht.symm hm.1)
      (prodChargeFun_lt_of_lt' hpr hγ hm ht h) T r⟩

/-- **The tie.** When `Γ̄(p) = Γ̄(q)`: `Γ̄′ = Γ̄` at every rule and through every production,
`P′(r|R)/P(r|R) = m′(r)/m(r)` at every production of `R`, and the row of every other rule is
unchanged. Here the skeleton is productive, `γ` is a positive charge, `m` is a share vector, `m'` is
`m` after the share transfer of `δ` from `q` to `p` at `R`, `Γ̄` and `Γ̄′` are the solved charges at
`(γ, m)` and `(γ, m')`, and `P` and `P′` are the charts at `(γ, m)` and `(γ, m')`. -/
theorem pricing_of_eq
    (heq : G.prodChargeFun γ (G.chargedLfp γ m) R p =
      G.prodChargeFun γ (G.chargedLfp γ m) R q) :
    (∀ T, G.chargedLfp γ m' T = G.chargedLfp γ m T) ∧
    (∀ T (r : G.Production T), G.prodChargeFun γ (G.chargedLfp γ m') T r =
      G.prodChargeFun γ (G.chargedLfp γ m) T r) ∧
    (∀ r : G.Production R, G.chart γ m' R r / G.chart γ m R r = m' R r / m R r) ∧
    ∀ T (r : G.Production T), T ≠ R → G.chart γ m' T r = G.chart γ m T r := by
  have hm' := ht.isShareVector hm
  have hs := chargedLfp_eq hpr hγ hm ht heq
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  refine ⟨fun T => congrFun hs T, fun T r => by rw [hs], fun r => ?_, fun T r hT => ?_⟩
  · rw [chart_div_chart_of_shares hpr hγ hm hm' R r, hs,
      div_self (h₁.solvedCharge_pos R).ne', div_self (h₁.prodSolvedCharge_pos R r).ne',
      div_one, mul_one]
  · rw [chart_eq, chart_eq, hs, pricingOutput_apply, pricingOutput_apply, ht.row_eq hT r]

/-- **The receiver is drawn more often.** `P(p|R) < P′(p|R)`, whichever of `p`, `q` is the cheaper.
Here the skeleton is productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after
the share transfer of `δ` from `q` to `p` at `R`, and `P` and `P′` are the charts at `(γ, m)` and
`(γ, m')`. -/
theorem chart_receiver_lt : G.chart γ m R p < G.chart γ m' R p := by
  have hm' := ht.isShareVector hm
  rcases lt_trichotomy (G.prodChargeFun γ (G.chargedLfp γ m) R p)
    (G.prodChargeFun γ (G.chargedLfp γ m) R q) with h | h | h
  · exact (chart_lt_of_lt hpr hγ hm ht h).1
  · have hr := (pricing_of_eq hpr hγ hm ht h).2.2.1 p
    rw [ht.receiver] at hr
    have h1 : 1 < G.chart γ m' R p / G.chart γ m R p := by
      rw [hr, one_lt_div (hm.1 R p)]
      linarith [ht.pos]
    exact (one_lt_div (chart_pos_of_isShareVector hpr hγ hm R p)).1 h1
  · exact (chart_lt_of_lt hpr hγ hm' (ht.symm hm.1)
      (prodChargeFun_lt_of_lt' hpr hγ hm ht h)).2

/-- **The giver is drawn less often.** `P′(q|R) < P(q|R)`, whichever of `p`, `q` is the cheaper.
Here the skeleton is productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after
the share transfer of `δ` from `q` to `p` at `R`, and `P` and `P′` are the charts at `(γ, m)` and
`(γ, m')`. -/
theorem chart_giver_lt : G.chart γ m' R q < G.chart γ m R q := by
  have hm' := ht.isShareVector hm
  rcases lt_trichotomy (G.prodChargeFun γ (G.chargedLfp γ m) R p)
    (G.prodChargeFun γ (G.chargedLfp γ m) R q) with h | h | h
  · exact (chart_lt_of_lt hpr hγ hm ht h).2
  · have hr := (pricing_of_eq hpr hγ hm ht h).2.2.1 q
    rw [ht.giver] at hr
    have h1 : G.chart γ m' R q / G.chart γ m R q < 1 := by
      rw [hr, div_lt_one (hm.1 R q)]
      linarith [ht.pos]
    exact (div_lt_one (chart_pos_of_isShareVector hpr hγ hm R q)).1 h1
  · exact (chart_lt_of_lt hpr hγ hm' (ht.symm hm.1)
      (prodChargeFun_lt_of_lt' hpr hγ hm ht h)).1

/-- **The largest proportional change is at the transfer rule: the rules.** With
`g(T) = Γ̄′(T)/Γ̄(T)`: when the receiver is strictly the cheaper, `g(R) < g(T)` at every rule
`T ≠ R`; when it is strictly the dearer, `g(T) < g(R)`. Here the skeleton is productive, `γ` is a
positive charge, `m` is a share vector, `m'` is `m` after the share transfer of `δ` from `q` to `p`
at `R`, and `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`. -/
theorem growth_lt_growth :
    (G.prodChargeFun γ (G.chargedLfp γ m) R p <
        G.prodChargeFun γ (G.chargedLfp γ m) R q → ∀ T, T ≠ R →
      G.chargedLfp γ m' R / G.chargedLfp γ m R <
        G.chargedLfp γ m' T / G.chargedLfp γ m T) ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.prodChargeFun γ (G.chargedLfp γ m) R p → ∀ T, T ≠ R →
      G.chargedLfp γ m' T / G.chargedLfp γ m T <
        G.chargedLfp γ m' R / G.chargedLfp γ m R) := by
  have hm' := ht.isShareVector hm
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  refine ⟨fun h T hT => (growth_min hpr hγ hm ht h).1 T hT, fun h T hT => ?_⟩
  exact div_lt_div_flip (h₁.solvedCharge_pos R) (h₂.solvedCharge_pos R)
    (h₁.solvedCharge_pos T) (h₂.solvedCharge_pos T)
    ((growth_min hpr hγ hm' (ht.symm hm.1)
      (prodChargeFun_lt_of_lt' hpr hγ hm ht h)).1 T hT)

/-- **The largest proportional change is at the transfer rule: the productions.** With
`g(R) = Γ̄′(R)/Γ̄(R)` and `g(r) = Γ̄′(r)/Γ̄(r)`: when the receiver is strictly the cheaper,
`g(R) < g(r)` at every production of every rule, `p` and `q` included; when it is strictly the
dearer, `g(r) < g(R)`. Here the skeleton is productive, `γ` is a positive charge, `m` is a share
vector, `m'` is `m` after the share transfer of `δ` from `q` to `p` at `R`, and `Γ̄` and `Γ̄′` are
the solved charges at `(γ, m)` and `(γ, m')`. -/
theorem growth_lt_prodGrowth :
    (G.prodChargeFun γ (G.chargedLfp γ m) R p <
        G.prodChargeFun γ (G.chargedLfp γ m) R q → ∀ T (r : G.Production T),
      G.chargedLfp γ m' R / G.chargedLfp γ m R <
        G.prodChargeFun γ (G.chargedLfp γ m') T r /
          G.prodChargeFun γ (G.chargedLfp γ m) T r) ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.prodChargeFun γ (G.chargedLfp γ m) R p → ∀ T (r : G.Production T),
      G.prodChargeFun γ (G.chargedLfp γ m') T r /
          G.prodChargeFun γ (G.chargedLfp γ m) T r <
        G.chargedLfp γ m' R / G.chargedLfp γ m R) := by
  have hm' := ht.isShareVector hm
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  refine ⟨fun h T r => (growth_min hpr hγ hm ht h).2 T r, fun h T r => ?_⟩
  exact div_lt_div_flip (h₁.solvedCharge_pos R) (h₂.solvedCharge_pos R)
    (h₁.prodSolvedCharge_pos T r) (h₂.prodSolvedCharge_pos T r)
    ((growth_min hpr hγ hm' (ht.symm hm.1)
      (prodChargeFun_lt_of_lt' hpr hγ hm ht h)).2 T r)

/-- **The other productions of the transfer rule.** Every production `r` of `R` other than `p` and
`q` has `P′(r|R)/P(r|R) = g(R)/g(r)`. Here the skeleton is productive, `γ` is a positive charge, `m`
is a share vector, `m'` is `m` after the share transfer of `δ` from `q` to `p` at `R`, `Γ̄` and
`Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`, `P` and `P′` are the charts at `(γ, m)` and
`(γ, m')`, `g(T) = Γ̄′(T)/Γ̄(T)` and `g(r) = Γ̄′(r)/Γ̄(r)`. -/
theorem chart_div_chart_rival (r : G.Production R) (hp : r ≠ p) (hq : r ≠ q) :
    G.chart γ m' R r / G.chart γ m R r =
      (G.chargedLfp γ m' R / G.chargedLfp γ m R) /
        (G.prodChargeFun γ (G.chargedLfp γ m') R r /
          G.prodChargeFun γ (G.chargedLfp γ m) R r) := by
  have hm' := ht.isShareVector hm
  rw [chart_div_chart_of_shares hpr hγ hm hm' R r, ht.rival_eq hp hq,
    div_self (hm.1 R r).ne', one_mul]

/-- **The other rows follow: the row and mean identities.** At every rule `T ≠ R`,
`P′(r|T)/P(r|T) = g(T)/g(r)` at every production of `T`, and `1/g(T) = Σ_r P(r|T)/g(r)`. Here the
skeleton is productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the share
transfer of `δ` from `q` to `p` at `R`, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and
`(γ, m')`, `P` and `P′` are the charts at `(γ, m)` and `(γ, m')`, `g(T) = Γ̄′(T)/Γ̄(T)` and
`g(r) = Γ̄′(r)/Γ̄(r)`. -/
theorem chart_div_chart_of_ne (T : V) (hT : T ≠ R) :
    (∀ r : G.Production T, G.chart γ m' T r / G.chart γ m T r =
      (G.chargedLfp γ m' T / G.chargedLfp γ m T) /
        (G.prodChargeFun γ (G.chargedLfp γ m') T r /
          G.prodChargeFun γ (G.chargedLfp γ m) T r)) ∧
    1 / (G.chargedLfp γ m' T / G.chargedLfp γ m T) =
      ∑ r, G.chart γ m T r / (G.prodChargeFun γ (G.chargedLfp γ m') T r /
        G.prodChargeFun γ (G.chargedLfp γ m) T r) :=
  ⟨fun r => by
    rw [chart_div_chart_of_shares hpr hγ hm (ht.isShareVector hm) T r, ht.row_eq hT r,
      div_self (hm.1 T r).ne', one_mul],
    chargeGrowth_harmonicMean_of_shareRow hpr hγ hm (ht.isShareVector hm) T (ht.row_eq hT)⟩

/-- **The other rows follow: who gains.** At every rule `T ≠ R`, a production `r` of `T` gains
probability exactly when `g(r) < g(T)` and loses it exactly when `g(T) < g(r)`. Here the skeleton is
productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the share transfer of
`δ` from `q` to `p` at `R`, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`,
`g(T) = Γ̄′(T)/Γ̄(T)` and `g(r) = Γ̄′(r)/Γ̄(r)`. -/
theorem chart_lt_chart_iff_of_ne (T : V) (r : G.Production T) (hT : T ≠ R) :
    (G.chart γ m T r < G.chart γ m' T r ↔
      G.prodChargeFun γ (G.chargedLfp γ m') T r /
          G.prodChargeFun γ (G.chargedLfp γ m) T r <
        G.chargedLfp γ m' T / G.chargedLfp γ m T) ∧
    (G.chart γ m' T r < G.chart γ m T r ↔
      G.chargedLfp γ m' T / G.chargedLfp γ m T <
        G.prodChargeFun γ (G.chargedLfp γ m') T r /
          G.prodChargeFun γ (G.chargedLfp γ m) T r) := by
  have hm' := ht.isShareVector hm
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have h₂ := G.isShareAccounted_prodChargeFun hγ hm'
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hpr)
  have hP := chart_pos_of_isShareVector hpr hγ hm T r
  have hgp : 0 < G.prodChargeFun γ (G.chargedLfp γ m') T r /
      G.prodChargeFun γ (G.chargedLfp γ m) T r :=
    div_pos (h₂.prodSolvedCharge_pos T r) (h₁.prodSolvedCharge_pos T r)
  have hdiv := (chart_div_chart_of_ne hpr hγ hm ht T hT).1 r
  constructor
  · rw [← one_lt_div hP, hdiv, one_lt_div hgp]
  · rw [← div_lt_one hP, hdiv, div_lt_one hgp]

/-- **A production that cannot reach the transfer rule.** At a rule `T ≠ R`, a production `r` no
rule of whose references reaches `R` has `g(r) = 1`; it never gains probability when the receiver is
strictly the cheaper and never loses it when the receiver is strictly the dearer. Here the skeleton
is productive, `γ` is a positive charge, `m` is a share vector, `m'` is `m` after the share transfer
of `δ` from `q` to `p` at `R`, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`,
`g(T) = Γ̄′(T)/Γ̄(T)` and `g(r) = Γ̄′(r)/Γ̄(r)`. -/
theorem prodGrowth_eq_one_of_not_reach (T : V) (r : G.Production T) (hT : T ≠ R)
    (hr : ∀ U, G.mult T r U ≠ 0 → ¬ G.Reach U R) :
    G.prodChargeFun γ (G.chargedLfp γ m') T r /
        G.prodChargeFun γ (G.chargedLfp γ m) T r = 1 ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R p <
        G.prodChargeFun γ (G.chargedLfp γ m) R q →
      G.chart γ m' T r ≤ G.chart γ m T r) ∧
    (G.prodChargeFun γ (G.chargedLfp γ m) R q <
        G.prodChargeFun γ (G.chargedLfp γ m) R p →
      G.chart γ m T r ≤ G.chart γ m' T r) := by
  have h₁ := G.isShareAccounted_prodChargeFun hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hpr)
  have hpe : G.prodChargeFun γ (G.chargedLfp γ m') T r =
      G.prodChargeFun γ (G.chargedLfp γ m) T r := by
    rw [prodChargeFun_apply, prodChargeFun_apply]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : G.mult T r S = 0
    · simp [hS]
    · rw [ht.chargedLfp_eq_of_not_reach (hr S hS)]
  have hgp : G.prodChargeFun γ (G.chargedLfp γ m') T r /
      G.prodChargeFun γ (G.chargedLfp γ m) T r = 1 := by
    rw [hpe, div_self (h₁.prodSolvedCharge_pos T r).ne']
  have hP := chart_pos_of_isShareVector hpr hγ hm T r
  have hdiv := (chart_div_chart_of_ne hpr hγ hm ht T hT).1 r
  rw [hgp, div_one] at hdiv
  have hW := h₁.solvedCharge_pos T
  refine ⟨hgp, fun h => ?_, fun h => ?_⟩
  · rw [← div_le_one hP, hdiv, div_le_one hW]
    exact chargedLfp_le hpr hγ hm ht h.le T
  · rw [← one_le_div hP, hdiv, one_le_div hW]
    exact le_chargedLfp hpr hγ hm ht h.le T

end Pricing

end IsShareTransfer

/-- **Along the segment of share transfers from `q` to `p`.** Let every rule be productive, `γ` a
positive charge and `m` a share vector, and let `mt δ` be the shares after the transfer of `δ` from
`q` to `p` at `R`. On `0 ≤ δ < m(q)` the chart of the receiver `p` is a strictly increasing function
of the share transferred, and the chart of the giver `q` a strictly decreasing one. -/
theorem chart_strictMonoOn_strictAntiOn_shareTransfer (hpr : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {R : V} {p q : G.Production R}
    (hpq : p ≠ q) {mt : ℝ → G.ProdFun}
    (hmt : ∀ δ ∈ Set.Ico 0 (m R q), mt δ R p = m R p + δ ∧ mt δ R q = m R q - δ ∧
      ∀ T (r : G.Production T), (⟨T, r⟩ : (T : V) × G.Production T) ≠ ⟨R, p⟩ →
        (⟨T, r⟩ : (T : V) × G.Production T) ≠ ⟨R, q⟩ → mt δ T r = m T r) :
    StrictMonoOn (fun δ => G.chart γ (mt δ) R p) (Set.Ico 0 (m R q)) ∧
      StrictAntiOn (fun δ => G.chart γ (mt δ) R q) (Set.Ico 0 (m R q)) := by
  have hsv : ∀ δ ∈ Set.Ico 0 (m R q), G.IsShareVector (mt δ) := by
    intro δ hδ
    obtain ⟨h1, h2, h3⟩ := hmt δ hδ
    rcases hδ.1.eq_or_lt with h0 | h0
    · have he : mt δ = m := by
        funext T r
        by_cases hp : (⟨T, r⟩ : (T : V) × G.Production T) = ⟨R, p⟩
        · cases hp
          rw [h1, ← h0, add_zero]
        by_cases hq : (⟨T, r⟩ : (T : V) × G.Production T) = ⟨R, q⟩
        · cases hq
          rw [h2, ← h0, sub_zero]
        exact h3 T r hp hq
      rwa [he]
    · have ht : G.IsShareTransfer m (mt δ) p q δ := ⟨hpq, h0, hδ.2, h1, h2, h3⟩
      exact ht.isShareVector hm
  have hstep : ∀ δ ∈ Set.Ico 0 (m R q), ∀ ε ∈ Set.Ico 0 (m R q), δ < ε →
      G.IsShareTransfer (mt δ) (mt ε) p q (ε - δ) := by
    intro δ hδ ε hε hlt
    obtain ⟨h1, h2, h3⟩ := hmt δ hδ
    obtain ⟨k1, k2, k3⟩ := hmt ε hε
    exact ⟨hpq, sub_pos.2 hlt, by rw [h2]; linarith [hε.2], by rw [h1, k1]; ring,
      by rw [h2, k2]; ring, fun T r hp hq => (k3 T r hp hq).trans (h3 T r hp hq).symm⟩
  exact ⟨fun δ hδ ε hε hlt =>
      (hstep δ hδ ε hε hlt).chart_receiver_lt hpr hγ (hsv δ hδ),
    fun δ hδ ε hε hlt => (hstep δ hδ ε hε hlt).chart_giver_lt hpr hγ (hsv δ hδ)⟩

end Skeleton

end PricedGrammars

namespace PricedGrammars.Skeleton

/-! ### A change of any number of shares -/

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The number deciding a change of shares at a rule**: `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)` over
the productions of `R`, with `Γ̄(p)` the solved charges through the productions at `(γ, m)`. A
production whose `Γ̄(p)` is `0` contributes `0`. -/
noncomputable def shareChangeSum (G : Skeleton V) (γ m m' : G.ProdFun) (R : V) : ℝ :=
  ∑ p : G.Production R, (m' R p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p

variable {γ m m' : G.ProdFun}

/-- A rule `R` whose shares are the same in `m` and `m'` has `σ(R) = 0` (`Skeleton.shareChangeSum`).
-/
theorem shareChangeSum_eq_zero_of_eq {R : V} (h : ∀ p : G.Production R, m' R p = m R p) :
    G.shareChangeSum γ m m' R = 0 :=
  Finset.sum_eq_zero fun p _ => by rw [h p, sub_self, zero_div]

/-- The denominator of the charged operator at the new shares, at the old solved charges. -/
theorem sum_mul_inv_prodCharge_eq_add_shareChangeSum (R : V) :
    ∑ p : G.Production R, m' R p * (G.prodCharge γ (G.chargedLfp γ m) p)⁻¹ =
      ∑ p : G.Production R, m R p * (G.prodCharge γ (G.chargedLfp γ m) p)⁻¹ +
        G.shareChangeSum γ m m' R := by
  rw [shareChangeSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = _ + (m' R p - m R p) / G.prodCharge γ (G.chargedLfp γ m) p
  rw [div_eq_mul_inv]
  ring

/-- **The charged operator rises strictly with the state** at a rule `R`: at positive shares `m`,
states `x ≤ y` and positive production charges of `R` at `x`, if some production charge of `R` is
strictly smaller at `x` than at `y`, so is the operator at `R`. -/
theorem chargedPhiAtShares_lt_of_prodCharge_lt (hm : ∀ R (p : G.Production R), 0 < m R p)
    {x y : V → ℝ} (hxy : ∀ S, x S ≤ y S) {R : V}
    (hx : ∀ p : G.Production R, 0 < G.prodCharge γ x p) {p : G.Production R}
    (hp : G.prodCharge γ x p < G.prodCharge γ y p) :
    G.chargedPhiAtShares γ m x R < G.chargedPhiAtShares γ m y R := by
  have hy : ∀ p : G.Production R, 0 < G.prodCharge γ y p := fun p =>
    (hx p).trans_le (prodCharge_mono hxy p)
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine div_lt_div_of_pos_left hn (sum_mul_inv_prodCharge_pos hm hy)
    (Finset.sum_lt_sum (fun q _ => ?_) ⟨p, Finset.mem_univ p, ?_⟩)
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ (hx q) (prodCharge_mono hxy q)) (hm R q).le
  · exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (hx p) hp) (hm R p)

/-- A production charge rises strictly with the state: when `x ≤ y` at every rule and `x < y` at a
rule that the production `p` references, the production charge of `p` is strictly smaller at `x`
than at `y`. -/
theorem prodCharge_lt_of_reference {x y : V → ℝ} (hxy : ∀ S, x S ≤ y S) {R : V}
    {p : G.Production R} {S : V} (hS : G.mult R p S ≠ 0) (h : x S < y S) :
    G.prodCharge γ x p < G.prodCharge γ y p := by
  simp only [prodCharge]
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun T _ =>
    mul_le_mul_of_nonneg_left (hxy T) (Nat.cast_nonneg _)) ⟨S, Finset.mem_univ S, ?_⟩)
  exact mul_lt_mul_of_pos_left h (by exact_mod_cast Nat.pos_of_ne_zero hS)

/-- A property that passes from a referenced rule to the referencing rule passes back along every
reference path. -/
theorem Reach.induction_back {P : V → Prop}
    (step : ∀ T U, Condensation.Refs G T U → P U → P T) {T R : V}
    (h : G.Reach T R) (hR : P R) : P T := by
  rcases (G.reach_iff_eq_or_reach).1 h with h | h
  · exact h ▸ hR
  · clear * - step h hR
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact step _ _ h hR
    | head h _ ih => exact step _ _ h ih

section Change

variable (hpr : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  (hm' : G.IsUnnormalizedShares m')
include hpr hγ hm hm'

/-- **No solved charge rises.** On a productive skeleton, at a positive charge and two families of
positive unnormalised shares, if `σ ≥ 0` at every rule, then `Γ̄′ ≤ Γ̄` at every rule. Here `γ` is
the charge, `m` and `m'` are the shares, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and
`(γ, m')`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem chargedLfp_le_of_shareChangeSum_nonneg (hσ : ∀ R, 0 ≤ G.shareChangeSum γ m m' R) (T : V) :
    G.chargedLfp γ m' T ≤ G.chargedLfp γ m T := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr
  refine ChargedLfp.chargedLfp_le_of_isSupersolution hγ hm' ⟨hΓ.1, fun R => ?_⟩ T
  conv_rhs => rw [← hΓ.2 R]
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply,
    sum_mul_inv_prodCharge_eq_add_shareChangeSum]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sum_mul_inv_prodCharge_pos hm fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p) (le_add_of_nonneg_right (hσ R))

/-- **No solved charge falls.** On a productive skeleton, at a positive charge and two families of
positive unnormalised shares, if `σ ≤ 0` at every rule, then `Γ̄ ≤ Γ̄′` at every rule. Here `γ` is
the charge, `m` and `m'` are the shares, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and
`(γ, m')`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem le_chargedLfp_of_shareChangeSum_nonpos (hσ : ∀ R, G.shareChangeSum γ m m' R ≤ 0) (T : V) :
    G.chargedLfp γ m T ≤ G.chargedLfp γ m' T := by
  classical
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr
  have hΓ' := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm' hpr
  refine (ChargedSolveBracket.subsolution_bracket hγ hm' hΓ' ⟨hΓ.1, fun R => ?_⟩).1 T
  conv_lhs => rw [← hΓ.2 R]
  have hpos := sum_mul_inv_prodCharge_pos hm' (R := R) fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ?_
  rw [sum_mul_inv_prodCharge_eq_add_shareChangeSum]
  exact add_le_of_nonpos_right (hσ R)

/-- **No solved charge moves** when `σ = 0` at every rule, on a productive skeleton, at a positive
charge and two families of positive unnormalised shares. Here `γ` is the charge, `m` and `m'` are
the shares, `Γ̄` is the solved charge at `(γ, m)`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem chargedLfp_eq_of_shareChangeSum_eq_zero (hσ : ∀ R, G.shareChangeSum γ m m' R = 0) :
    G.chargedLfp γ m' = G.chargedLfp γ m :=
  funext fun T => le_antisymm
    (chargedLfp_le_of_shareChangeSum_nonneg hpr hγ hm hm' (fun R => (hσ R).ge) T)
    (le_chargedLfp_of_shareChangeSum_nonpos hpr hγ hm hm' (fun R => (hσ R).le) T)

/-- **A rule that reaches no rule with `σ ≠ 0` keeps its solved charge**, whatever the change at the
rules it does not reach, on a productive skeleton, at a positive charge and two families of positive
unnormalised shares. Here `γ` is the charge, `m` and `m'` are the shares, `Γ̄` is the solved charge
at `(γ, m)`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem chargedLfp_eq_of_forall_reach {T : V}
    (h : ∀ R, G.Reach T R → G.shareChangeSum γ m m' R = 0) :
    G.chargedLfp γ m' T = G.chargedLfp γ m T := by
  classical
  let k : G.ProdFun := fun R p => if G.Reach T R then m' R p else m R p
  have hk : G.IsUnnormalizedShares k := fun R p => by
    simp only [k]
    split_ifs
    exacts [hm' R p, hm R p]
  have hkσ : ∀ R, G.shareChangeSum γ m k R = 0 := fun R => by
    by_cases hR : G.Reach T R
    · rw [← h R hR]
      simp only [shareChangeSum, k, if_pos hR]
    · exact shareChangeSum_eq_zero_of_eq fun p => if_neg hR
  rw [← chargedLfp_eq_of_shareChangeSum_eq_zero hpr hγ hm hk hkσ]
  exact chargedLfp_congr_reach (fun _ _ _ => rfl) fun R hR p => (if_pos hR).symm

/-- **Where the solved charges fall.** On a productive skeleton, at a positive charge and two
families of positive unnormalised shares, if `σ ≥ 0` at every rule, then `Γ̄′(T) < Γ̄(T)` exactly at
the rules `T` that reach a rule `R` with `σ(R) > 0` (a rule reaches itself). Here `γ` is the charge,
`m` and `m'` are the shares, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`, and
`σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem chargedLfp_lt_iff_of_shareChangeSum_nonneg (hσ : ∀ R, 0 ≤ G.shareChangeSum γ m m' R)
    (T : V) : G.chargedLfp γ m' T < G.chargedLfp γ m T ↔
      ∃ R, G.Reach T R ∧ 0 < G.shareChangeSum γ m m' R := by
  have hle := chargedLfp_le_of_shareChangeSum_nonneg hpr hγ hm hm' hσ
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr
  have hΓ' := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm' hpr
  have hw := fun R (p : G.Production R) => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hw' := fun R (p : G.Production R) => prodCharge_pos_of_pos_charge hγ hΓ'.1 p
  constructor
  · intro h
    by_contra hcon
    refine h.ne (chargedLfp_eq_of_forall_reach hpr hγ hm hm' fun R hR => ?_)
    exact le_antisymm (not_lt.1 fun h0 => hcon ⟨R, hR, h0⟩) (hσ R)
  · rintro ⟨R, hTR, hR⟩
    refine Reach.induction_back (P := fun T => G.chargedLfp γ m' T < G.chargedLfp γ m T) ?_ hTR ?_
    · rintro T U ⟨p, hp⟩ hU
      rw [← hΓ'.2 T, ← hΓ.2 T]
      refine (chargedPhiAtShares_lt_of_prodCharge_lt hm' hle (hw' T)
        (prodCharge_lt_of_reference hle hp hU)).trans_le ?_
      rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply,
        sum_mul_inv_prodCharge_eq_add_shareChangeSum]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sum_mul_inv_prodCharge_pos hm (hw T))
        (le_add_of_nonneg_right (hσ T))
    · have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
      rw [← hΓ'.2 R, ← hΓ.2 R]
      refine (chargedPhiAtShares_mono hm' hle hw' R).trans_lt ?_
      rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply,
        sum_mul_inv_prodCharge_eq_add_shareChangeSum]
      exact div_lt_div_of_pos_left hn (sum_mul_inv_prodCharge_pos hm (hw R))
        (lt_add_of_pos_right _ hR)

/-- **Where the solved charges rise.** On a productive skeleton, at a positive charge and two
families of positive unnormalised shares, if `σ ≤ 0` at every rule, then `Γ̄(T) < Γ̄′(T)` exactly at
the rules `T` that reach a rule `R` with `σ(R) < 0` (a rule reaches itself). Here `γ` is the charge,
`m` and `m'` are the shares, `Γ̄` and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`, and
`σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem lt_chargedLfp_iff_of_shareChangeSum_nonpos (hσ : ∀ R, G.shareChangeSum γ m m' R ≤ 0)
    (T : V) : G.chargedLfp γ m T < G.chargedLfp γ m' T ↔
      ∃ R, G.Reach T R ∧ G.shareChangeSum γ m m' R < 0 := by
  have hle := le_chargedLfp_of_shareChangeSum_nonpos hpr hγ hm hm' hσ
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hpr
  have hΓ' := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm' hpr
  have hw := fun R (p : G.Production R) => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hstep : ∀ R, G.chargedPhiAtShares γ m (G.chargedLfp γ m) R ≤
      G.chargedPhiAtShares γ m' (G.chargedLfp γ m) R := fun R => by
    rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sum_mul_inv_prodCharge_pos hm' (hw R)) ?_
    rw [sum_mul_inv_prodCharge_eq_add_shareChangeSum]
    exact add_le_of_nonpos_right (hσ R)
  constructor
  · intro h
    by_contra hcon
    refine h.ne' (chargedLfp_eq_of_forall_reach hpr hγ hm hm' fun R hR => ?_)
    exact le_antisymm (hσ R) (not_lt.1 fun h0 => hcon ⟨R, hR, h0⟩)
  · rintro ⟨R, hTR, hR⟩
    refine Reach.induction_back (P := fun T => G.chargedLfp γ m T < G.chargedLfp γ m' T) ?_ hTR ?_
    · rintro T U ⟨p, hp⟩ hU
      rw [← hΓ'.2 T, ← hΓ.2 T]
      exact (hstep T).trans_lt (chargedPhiAtShares_lt_of_prodCharge_lt hm' hle (hw T)
        (prodCharge_lt_of_reference hle hp hU))
    · have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
      rw [← hΓ'.2 R, ← hΓ.2 R]
      refine lt_of_lt_of_le ?_ (chargedPhiAtShares_mono hm' hle hw R)
      rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
      refine div_lt_div_of_pos_left hn (sum_mul_inv_prodCharge_pos hm' (hw R)) ?_
      rw [sum_mul_inv_prodCharge_eq_add_shareChangeSum]
      exact add_lt_of_neg_right _ hR

/-- **Where the solved charges through the productions fall.** On a productive skeleton, at a
positive charge and two families of positive unnormalised shares, if `σ ≥ 0` at every rule, then
`Γ̄′(p) < Γ̄(p)` exactly at the productions `p` referencing a rule that reaches a rule `R` with
`σ(R) > 0`. Here `γ` is the charge, `m` and `m'` are the shares, `Γ̄` and `Γ̄′` are the solved
charges at `(γ, m)` and `(γ, m')`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem prodChargeFun_lt_iff_of_shareChangeSum_nonneg
    (hσ : ∀ R, 0 ≤ G.shareChangeSum γ m m' R) (T : V) (p : G.Production T) :
    G.prodChargeFun γ (G.chargedLfp γ m') T p < G.prodChargeFun γ (G.chargedLfp γ m) T p ↔
      ∃ U R, G.mult T p U ≠ 0 ∧ G.Reach U R ∧ 0 < G.shareChangeSum γ m m' R := by
  have hle := chargedLfp_le_of_shareChangeSum_nonneg hpr hγ hm hm' hσ
  have hiff := chargedLfp_lt_iff_of_shareChangeSum_nonneg hpr hγ hm hm' hσ
  constructor
  · intro h
    by_contra hcon
    refine absurd h (not_lt.2 ?_)
    rw [prodChargeFun_apply, prodChargeFun_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun U _ => ?_)
    by_cases hU : G.mult T p U = 0
    · simp [hU]
    · refine mul_le_mul_of_nonneg_left (not_lt.1 fun h0 => ?_) (Nat.cast_nonneg _)
      obtain ⟨R, h1, h2⟩ := (hiff U).1 h0
      exact hcon ⟨U, R, hU, h1, h2⟩
  · rintro ⟨U, R, hU, h1, h2⟩
    exact prodCharge_lt_of_reference hle hU ((hiff U).2 ⟨R, h1, h2⟩)

/-- **Where the solved charges through the productions rise.** On a productive skeleton, at a
positive charge and two families of positive unnormalised shares, if `σ ≤ 0` at every rule, then
`Γ̄(p) < Γ̄′(p)` exactly at the productions `p` referencing a rule that reaches a rule `R` with
`σ(R) < 0`. Here `γ` is the charge, `m` and `m'` are the shares, `Γ̄` and `Γ̄′` are the solved
charges at `(γ, m)` and `(γ, m')`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`. -/
theorem lt_prodChargeFun_iff_of_shareChangeSum_nonpos
    (hσ : ∀ R, G.shareChangeSum γ m m' R ≤ 0) (T : V) (p : G.Production T) :
    G.prodChargeFun γ (G.chargedLfp γ m) T p < G.prodChargeFun γ (G.chargedLfp γ m') T p ↔
      ∃ U R, G.mult T p U ≠ 0 ∧ G.Reach U R ∧ G.shareChangeSum γ m m' R < 0 := by
  have hle := le_chargedLfp_of_shareChangeSum_nonpos hpr hγ hm hm' hσ
  have hiff := lt_chargedLfp_iff_of_shareChangeSum_nonpos hpr hγ hm hm' hσ
  constructor
  · intro h
    by_contra hcon
    refine absurd h (not_lt.2 ?_)
    rw [prodChargeFun_apply, prodChargeFun_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun U _ => ?_)
    by_cases hU : G.mult T p U = 0
    · simp [hU]
    · refine mul_le_mul_of_nonneg_left (not_lt.1 fun h0 => ?_) (Nat.cast_nonneg _)
      obtain ⟨R, h1, h2⟩ := (hiff U).1 h0
      exact hcon ⟨U, R, hU, h1, h2⟩
  · rintro ⟨U, R, hU, h1, h2⟩
    exact prodCharge_lt_of_reference hle hU ((hiff U).2 ⟨R, h1, h2⟩)

/-- **A change of the shares of one rule, of any number of its productions.** On a productive
skeleton, at a positive charge and two families of positive unnormalised shares that agree off the
rule `R`: if `σ(R) > 0`, then `Γ̄′ ≤ Γ̄` at every rule, strictly exactly at the rules that reach `R`
(`R` included); if `σ(R) < 0`, then `Γ̄ ≤ Γ̄′` at every rule, strictly exactly at the rules that
reach `R`; if `σ(R) = 0`, then `Γ̄′ = Γ̄`. Here `γ` is the charge, `m` and `m'` are the shares, `Γ̄`
and `Γ̄′` are the solved charges at `(γ, m)` and `(γ, m')`, and `σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`.
-/
theorem shareChange_one_rule {R : V} (hoff : ∀ T, T ≠ R → ∀ p : G.Production T, m' T p = m T p) :
    (0 < G.shareChangeSum γ m m' R → ∀ T, G.chargedLfp γ m' T ≤ G.chargedLfp γ m T ∧
      (G.chargedLfp γ m' T < G.chargedLfp γ m T ↔ G.Reach T R)) ∧
    (G.shareChangeSum γ m m' R < 0 → ∀ T, G.chargedLfp γ m T ≤ G.chargedLfp γ m' T ∧
      (G.chargedLfp γ m T < G.chargedLfp γ m' T ↔ G.Reach T R)) ∧
    (G.shareChangeSum γ m m' R = 0 → G.chargedLfp γ m' = G.chargedLfp γ m) := by
  have h0 : ∀ T, T ≠ R → G.shareChangeSum γ m m' T = 0 := fun T hT =>
    shareChangeSum_eq_zero_of_eq (hoff T hT)
  refine ⟨fun h T => ?_, fun h T => ?_, fun h => ?_⟩
  · have hσ : ∀ T, 0 ≤ G.shareChangeSum γ m m' T := fun T => by
      rcases eq_or_ne T R with rfl | hT
      exacts [h.le, (h0 T hT).ge]
    refine ⟨chargedLfp_le_of_shareChangeSum_nonneg hpr hγ hm hm' hσ T,
      (chargedLfp_lt_iff_of_shareChangeSum_nonneg hpr hγ hm hm' hσ T).trans
        ⟨fun ⟨U, hU, hU0⟩ => ?_, fun hT => ⟨R, hT, h⟩⟩⟩
    rcases eq_or_ne U R with rfl | hne
    exacts [hU, absurd (h0 U hne) hU0.ne']
  · have hσ : ∀ T, G.shareChangeSum γ m m' T ≤ 0 := fun T => by
      rcases eq_or_ne T R with rfl | hT
      exacts [h.le, (h0 T hT).le]
    refine ⟨le_chargedLfp_of_shareChangeSum_nonpos hpr hγ hm hm' hσ T,
      (lt_chargedLfp_iff_of_shareChangeSum_nonpos hpr hγ hm hm' hσ T).trans
        ⟨fun ⟨U, hU, hU0⟩ => ?_, fun hT => ⟨R, hT, h⟩⟩⟩
    rcases eq_or_ne U R with rfl | hne
    exacts [hU, absurd (h0 U hne) hU0.ne]
  · refine chargedLfp_eq_of_shareChangeSum_eq_zero hpr hγ hm hm' fun T => ?_
    rcases eq_or_ne T R with rfl | hT
    exacts [h, h0 T hT]

/-- **No reversal.** On a productive skeleton, at a positive charge and two families of positive
unnormalised shares that agree off the rule `R`, the number `Σ_p (m'(p) − m(p)) / Γ̄′(p)` over the
productions of `R`, read at the solved charges after the change, has the sign of the number
`σ(R) = Σ_p (m'(p) − m(p)) / Γ̄(p)`, read at the solved charges before it. -/
theorem sign_shareChangeSum {R : V} (hoff : ∀ T, T ≠ R → ∀ p : G.Production T, m' T p = m T p) :
    SignType.sign (∑ p : G.Production R, (m' R p - m R p) /
      G.prodChargeFun γ (G.chargedLfp γ m') R p) =
        SignType.sign (G.shareChangeSum γ m m' R) := by
  have hback : ∑ p : G.Production R, (m' R p - m R p) /
      G.prodChargeFun γ (G.chargedLfp γ m') R p = -G.shareChangeSum γ m' m R := by
    rw [shareChangeSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h1 := shareChange_one_rule hpr hγ hm hm' hoff
  have h2 := shareChange_one_rule hpr hγ hm' hm fun T hT p => (hoff T hT p).symm
  have hR : G.Reach R R := (G.reach_iff_eq_or_reach).2 (Or.inl rfl)
  rw [hback]
  rcases lt_trichotomy (G.shareChangeSum γ m m' R) 0 with h | h | h
  · have a := ((h1.2.1 h R).2).2 hR
    have b : 0 < G.shareChangeSum γ m' m R := by
      rcases lt_trichotomy (G.shareChangeSum γ m' m R) 0 with k | k | k
      · exact absurd (h2.2.1 k R).1 (not_le.2 a)
      · exact absurd (congrFun (h2.2.2 k) R) a.ne
      · exact k
    rw [sign_neg h, sign_neg (neg_neg_of_pos b)]
  · have a := congrFun (h1.2.2 h) R
    have b : G.shareChangeSum γ m' m R = 0 := by
      rcases lt_trichotomy (G.shareChangeSum γ m' m R) 0 with k | k | k
      · exact absurd a (((h2.2.1 k R).2).2 hR).ne
      · exact k
      · exact absurd a (((h2.1 k R).2).2 hR).ne'
    rw [h, b, neg_zero]
  · have a := ((h1.1 h R).2).2 hR
    have b : G.shareChangeSum γ m' m R < 0 := by
      rcases lt_trichotomy (G.shareChangeSum γ m' m R) 0 with k | k | k
      · exact k
      · exact absurd (congrFun (h2.2.2 k) R) a.ne'
      · exact absurd (h2.1 k R).1 (not_le.2 a)
    rw [sign_pos h, sign_pos (neg_pos.2 b)]

end Change

end PricedGrammars.Skeleton
