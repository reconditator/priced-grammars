/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.Derivations
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.ChargedOperator.ReachClosedOperator
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# The equal bill: under the pricing output every derivation pays the solved charge

The shares allot to every production a part of the traffic of its rule. A proper law `Q` may use a
production more or less than allotted; its *use ratio* at `p` is `r_p = Q(p|R)·n_R/m_p`, the
probability over the normalised share. The *bill* of a derivation under `Q` multiplies the charge
of every node by the use ratios of the productions from the root down to that node, the node's
own included, and adds the results up. On a finite productive skeleton, at a positive charge and
positive shares:

* under the pricing output every derivation from a rule has the same bill, the solved charge of the
  rule;
* conversely, a proper law under which all derivations from `s` have one bill is the pricing output
  at every rule reachable from `s`.

## Main definitions

* `Skeleton.useRatio` — the use ratio `Q(p|R)·n_R/m_p` of a law at shares.
* `Skeleton.bill` — the bill of a derivation, `r_p·(γ_p + Σ_i bill(τ_i))` at a root production `p`
  with subtrees `τ_i`.

## Main results

* `Skeleton.bill_pricingOutput` — at a positive charge and positive unnormalised shares, at any
  nonnegative fixed point `Γ` of the pricing map, the bill of EVERY derivation from `R` under the
  pricing output is `Γ(R)`.
* `Skeleton.bill_pricingOutput_chargedLfp` — on a productive skeleton, at a positive charge and
  positive unnormalised shares, the common bill is the solved charge.
* `Skeleton.forall_bill_eq_iff_eq_pricingOutput` — for a proper law on a productive skeleton, at a
  positive charge and positive unnormalised shares, all derivations from `s` have one bill iff the
  law is the pricing output at every rule reachable from `s`.
* `Skeleton.eq_chargedLfp_of_fixed_on_reach` — on a productive skeleton, at a positive charge and
  positive unnormalised shares, a nonnegative vector that solves the pricing equation at the rules
  reachable from `s` is the solved charge at those rules.

## Modeling decisions

* The law `Q` is given, and it is only compared with the pricing output. Its rows are proper
  (`Skeleton.IsProperLaw`): nonnegative, summing to one; zeros are allowed.
* Shares are positive and need not be normalised (`Skeleton.IsUnnormalizedShares`); the normalised
  share is `m_p/n_R`.
* The bill is a real number defined by recursion on `Skeleton.Derivation`; a reference of
  a production is a pair `(S, i)` with `i < c_p(S)`.
* Reachability is `Skeleton.Reach`, reflexive.

## Scope

* Finite derivations only: the bill of a tree that need not be finite is not treated here, and
  neither is the expectation of the bill.
* Nothing is said about the law at rules not reachable from the start: the bills from `s` do not
  read them (`Skeleton.bill_congr_of_reach`).

## Tags

pricing output, solved charge, derivation, bill, use ratio
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}

/-! ### The use ratio and the bill -/

/-- **The use ratio** of a law `Q` at shares `m`: the probability of the production over its
normalised share, `Q(p|R)·n_R/m_p`. It is `1` where the law uses the production exactly as often as
its share allots. JUNK VALUE: `0` where `m_p = 0`. -/
noncomputable def useRatio (Q m : G.ProdFun) : G.ProdFun := fun R p => Q R p * (G.n R : ℝ) / m R p

/-- Unfolding the use ratio. -/
theorem useRatio_apply (Q m : G.ProdFun) (R : V) (p : G.Production R) :
    useRatio Q m R p = Q R p * (G.n R : ℝ) / m R p := rfl

/-- **The bill** of a derivation under a law `Q`, at a charge `γ` and shares `m`: with `p` the
production at the root and `τ_i` the subtrees at its references, `r_p·(γ_p + Σ_i bill(τ_i))`, `r`
the use ratio. So every node pays its own charge times the use ratios of the productions from the
root down to it, its own included. -/
noncomputable def bill (Q γ m : G.ProdFun) : ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      useRatio Q m R p * (γ R p + ∑ c : Σ S : V, Fin (G.mult R p S), bill Q γ m (ch c.1 c.2))

/-- Unfolding the bill at a node. -/
theorem bill_node (Q γ m : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    bill Q γ m (.node p ch) = useRatio Q m R p *
      (γ R p + ∑ c : Σ S : V, Fin (G.mult R p S), bill Q γ m (ch c.1 c.2)) := by
  rw [bill]

/-- The use ratio of a nonnegative law at nonnegative shares is nonnegative. -/
theorem useRatio_nonneg (hQ : ∀ R p, 0 ≤ Q R p) (hm : ∀ R p, 0 ≤ m R p) (R : V)
    (p : G.Production R) : 0 ≤ useRatio Q m R p :=
  div_nonneg (mul_nonneg (hQ R p) (Nat.cast_nonneg _)) (hm R p)

/-- The bill of a nonnegative law at a nonnegative charge and nonnegative shares is nonnegative. -/
theorem bill_nonneg (hQ : ∀ R p, 0 ≤ Q R p) (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p) :
    ∀ {R : V} (τ : G.Derivation R), 0 ≤ bill Q γ m τ
  | R, .node p ch => by
      rw [bill_node]
      exact mul_nonneg (useRatio_nonneg hQ hm R p) (add_nonneg (hγ R p)
        (Finset.sum_nonneg fun c _ => bill_nonneg hQ hγ hm (ch c.1 c.2)))

/-- The bill from `s` reads the law only at the rules reachable from `s`. -/
theorem bill_congr_of_reach {Q' : G.ProdFun} {s : V}
    (h : ∀ T, G.Reach s T → ∀ p : G.Production T, Q T p = Q' T p) :
    ∀ {R : V}, G.Reach s R → ∀ τ : G.Derivation R, bill Q γ m τ = bill Q' γ m τ
  | R, hR, .node p ch => by
      rw [bill_node, bill_node, useRatio_apply, useRatio_apply, h R hR p]
      congr 2
      refine Finset.sum_congr rfl fun c _ => ?_
      exact bill_congr_of_reach h
        (G.reach_of_reach_of_mult_ne_zero hR p (by have := c.2.pos; omega)) (ch c.1 c.2)

/-! ### Under the pricing output -/

section Priced

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)

include hγ hm in
/-- The use ratio of the pricing output is the quotient of the solved charge of the rule by the
solved charge through the production. Here `γ` is a positive charge, `m` are positive unnormalised
shares and `Γ` is a nonnegative fixed point of the pricing map. -/
theorem useRatio_pricingOutput {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V)
    (p : G.Production R) :
    useRatio (G.pricingOutput γ m Γ) m R p = Γ R / G.prodCharge γ Γ p := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  have := (hm R p).ne'
  have := (prodCharge_pos_of_pos_charge hγ hΓ.1 p).ne'
  rw [useRatio_apply, pricingOutput_apply]
  field_simp

include hγ hm in
/-- **The equal bill.** At a positive charge `γ` and positive unnormalised shares `m`, let `Γ` be a
nonnegative fixed point of the pricing map. Under the pricing output at `Γ`, the bill of every
derivation from `R`, short or long, is `Γ(R)`. -/
theorem bill_pricingOutput {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ {R : V} (τ : G.Derivation R), bill (G.pricingOutput γ m Γ) γ m τ = Γ R
  | R, .node p ch => by
      have hp := (prodCharge_pos_of_pos_charge hγ hΓ.1 p).ne'
      rw [bill_node, useRatio_pricingOutput hγ hm hΓ,
        Finset.sum_congr rfl fun c _ => bill_pricingOutput hΓ (ch c.1 c.2),
        Finset.sum_sigma_eq_sum_nsmul _ Γ]
      exact div_mul_cancel₀ _ hp

include hγ hm in
/-- **The equal bill on a productive skeleton.** At a positive charge and positive unnormalised
shares, the bill of every derivation from `R` under the pricing output is the solved charge of
`R`. -/
theorem bill_pricingOutput_chargedLfp (hG : G.Productive) {R : V} (τ : G.Derivation R) :
    bill (G.pricingOutput γ m (G.chargedLfp γ m)) γ m τ = G.chargedLfp γ m R :=
  bill_pricingOutput hγ hm (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) τ

end Priced

/-! ### The converse -/

/-- **The solved charge from its equation on the reach.** On a productive skeleton, at a positive
charge and positive unnormalised shares, a nonnegative vector that satisfies the pricing equation at
every rule reachable from `s` is the solved charge at every rule reachable from `s`. -/
theorem eq_chargedLfp_of_fixed_on_reach (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) {s : V} {x : V → ℝ} (hx0 : ∀ R, 0 ≤ x R)
    (hx : ∀ R, G.Reach s R → G.chargedPhiAtShares γ m x R = x R) {R : V} (hR : G.Reach s R) :
    x R = G.chargedLfp γ m R := by
  classical
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  apply le_antisymm
  · let y : V → ℝ := fun T => if G.Reach s T then x T else 0
    have hy0 : ∀ T, 0 ≤ y T := fun T => by
      simp only [y]; split_ifs
      exacts [hx0 T, le_rfl]
    have hsub : G.IsSubsolution γ m y := by
      refine ⟨hy0, fun T => ?_⟩
      by_cases hT : G.Reach s T
      · rw [G.chargedPhiAtShares_congr_of_reach s m (fun _ _ _ => rfl)
          (y := x) (fun U hU => if_pos hU) hT, hx T hT]
        exact (if_pos hT).le
      · rw [show y T = 0 from if_neg hT]
        exact chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) hy0 T
    have h := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hsub
      hΓ.isSupersolution R
    simpa only [y, if_pos hR] using h
  · have hk : ∀ k : ℕ, ∀ T, G.Reach s T → ((G.chargedPhiAtShares γ m)^[k] 0) T ≤ x T := by
      intro k
      induction k with
      | zero => intro T _; exact hx0 T
      | succ k ih =>
        intro T hT
        rw [Function.iterate_succ_apply', ← hx T hT]
        have h0 := ChargedLfp.iterate_zero_nonneg (γ := γ) (m := m) (fun R p => (hγ R p).le)
          (fun R p => (hm R p).le) k
        let z : V → ℝ := fun T => if G.Reach s T then ((G.chargedPhiAtShares γ m)^[k] 0) T else 0
        rw [G.chargedPhiAtShares_congr_of_reach s m (fun _ _ _ => rfl)
          (y := z) (fun U hU => (if_pos hU).symm) hT]
        have hz0 : ∀ T, 0 ≤ z T := fun T => by
          simp only [z]; split_ifs
          exacts [h0 T, le_rfl]
        refine chargedPhiAtShares_mono hm (fun U => ?_)
          (fun R p => prodCharge_pos_of_pos_charge hγ hz0 p) T
        simp only [z]
        split_ifs with hU
        exacts [ih U hU, hx0 U]
    rw [chargedLfp_apply]
    exact Real.iSup_le (fun k => hk k R hR) (hx0 R)

section Converse

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)
  (hQ : G.IsProperLaw Q)

include hγ hm hG hQ in
/-- If all derivations from `R` have one bill under a proper law, then the law is positive on the
row of `R`, and all derivations from a rule referenced by `R` have one bill. Here `G` is productive,
`γ` is a positive charge and `m` are positive unnormalised shares. -/
theorem pos_and_bill_eq_of_bill_eq {R : V}
    (h : ∀ τ σ : G.Derivation R, bill Q γ m τ = bill Q γ m σ) (p : G.Production R) :
    0 < Q R p ∧ ∀ S, G.mult R p S ≠ 0 → ∀ τ σ : G.Derivation S,
      bill Q γ m τ = bill Q γ m σ := by
  classical
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  let d : ∀ S, G.Derivation S := fun S => Classical.choice (G.absorbing_iff_productive.2 hG S)
  have hb0 : ∀ {T : V} (τ : G.Derivation T), 0 ≤ bill Q γ m τ := fun τ =>
    bill_nonneg hQ.1 (fun R p => (hγ R p).le) (fun R p => (hm R p).le) τ
  have hbr : ∀ (q : G.Production R) (ch : ∀ S, Fin (G.mult R q S) → G.Derivation S),
      0 < γ R q + ∑ c : Σ S : V, Fin (G.mult R q S), bill Q γ m (ch c.1 c.2) := fun q ch =>
    add_pos_of_pos_of_nonneg (hγ R q) (Finset.sum_nonneg fun c _ => hb0 _)
  have hr0 : ∀ q : G.Production R, 0 < useRatio Q m R q := by
    intro q
    refine lt_of_le_of_ne (useRatio_nonneg hQ.1 (fun R p => (hm R p).le) R q) fun h0 => ?_
    have hall : ∀ q' : G.Production R, Q R q' = 0 := fun q' => by
      have h1 := h (.node q' fun S _ => d S) (.node q fun S _ => d S)
      rw [bill_node, bill_node, ← h0, zero_mul] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_right (hbr q' fun S _ => d S).ne'
      rw [useRatio_apply, div_eq_zero_iff, mul_eq_zero] at h2
      exact (h2.resolve_right (hm R q').ne').resolve_right hn.ne'
    have := hQ.2 R
    rw [Finset.sum_eq_zero fun q' _ => hall q'] at this
    exact zero_ne_one this
  refine ⟨?_, fun S hS τ σ => ?_⟩
  · have h1 := hr0 p
    rw [useRatio_apply] at h1
    refine lt_of_le_of_ne (hQ.1 R p) fun h0 => ?_
    simp [← h0] at h1
  · let c₀ : Σ S : V, Fin (G.mult R p S) := ⟨S, ⟨0, Nat.pos_of_ne_zero hS⟩⟩
    let ch : G.Derivation S → ∀ S, Fin (G.mult R p S) → G.Derivation S := fun x S i =>
      Function.update (fun c : Σ S : V, Fin (G.mult R p S) => d c.1) c₀ x ⟨S, i⟩
    have h1 := h (.node p (ch τ)) (.node p (ch σ))
    rw [bill_node, bill_node] at h1
    have h2 := add_left_cancel (mul_left_cancel₀ (hr0 p).ne' h1)
    have hsplit : ∀ x : G.Derivation S,
        ∑ c : Σ S : V, Fin (G.mult R p S), bill Q γ m (ch x c.1 c.2) =
          bill Q γ m x + ∑ c ∈ Finset.univ.erase c₀, bill Q γ m (d c.1) := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      congr 1
      · change bill Q γ m (Function.update
          (fun c : Σ S : V, Fin (G.mult R p S) => d c.1) c₀ x c₀) = _
        rw [Function.update_self]
      · refine Finset.sum_congr rfl fun c hc => ?_
        change bill Q γ m (Function.update
          (fun c : Σ S : V, Fin (G.mult R p S) => d c.1) c₀ x c) = _
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [hsplit, hsplit] at h2
    exact add_right_cancel h2

include hγ hm hG hQ in
/-- **No other law bills every derivation alike.** On a productive skeleton, at a positive charge
and positive unnormalised shares, for a proper law `Q` and a rule `s`: all finite derivations from
`s` have the same bill under `Q` iff `Q` is the pricing output at every rule reachable from `s`, `s`
included. -/
theorem forall_bill_eq_iff_eq_pricingOutput (s : V) :
    (∀ τ σ : G.Derivation s, bill Q γ m τ = bill Q γ m σ) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        Q R p = G.pricingOutput γ m (G.chargedLfp γ m) R p := by
  constructor
  · intro h
    let d : ∀ S, G.Derivation S := fun S => Classical.choice (G.absorbing_iff_productive.2 hG S)
    have hall : ∀ R, G.Reach s R → ∀ τ σ : G.Derivation R, bill Q γ m τ = bill Q γ m σ := by
      intro R hR
      induction hR with
      | refl => exact h
      | step _ q _ hq ih => exact (pos_and_bill_eq_of_bill_eq hγ hm hG hQ ih q).2 _ hq
    set β : V → ℝ := fun R => bill Q γ m (d R) with hβ
    have hβ0 : ∀ R, 0 ≤ β R := fun R =>
      bill_nonneg hQ.1 (fun R p => (hγ R p).le) (fun R p => (hm R p).le) _
    have hpc : ∀ {R : V} (p : G.Production R), 0 < G.prodCharge γ β p := fun p =>
      prodCharge_pos_of_pos_charge hγ hβ0 p
    have hrow : ∀ R, G.Reach s R → ∀ p : G.Production R,
        Q R p = m R p * β R / ((G.n R : ℝ) * G.prodCharge γ β p) := by
      intro R hR p
      have h1 : β R = useRatio Q m R p * G.prodCharge γ β p := by
        rw [hβ]
        change bill Q γ m (d R) = _
        rw [hall R hR (d R) (.node p fun S _ => d S), bill_node]
        congr 2
        exact Finset.sum_sigma_eq_sum_nsmul _ β
      have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
      have := (hm R p).ne'
      have := (hpc p).ne'
      rw [h1, useRatio_apply]
      field_simp
    have hfix : ∀ R, G.Reach s R → G.chargedPhiAtShares γ m β R = β R := by
      intro R hR
      have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
      have hD := sum_mul_inv_prodCharge_pos hm (x := β) (R := R) fun p => hpc p
      have h1 := hQ.2 R
      rw [Finset.sum_congr rfl fun p _ => hrow R hR p] at h1
      have h2 : ∀ p : G.Production R, m R p * β R / ((G.n R : ℝ) * G.prodCharge γ β p) =
          β R / (G.n R : ℝ) * (m R p * (G.prodCharge γ β p)⁻¹) := fun p => by
        have := (hpc p).ne'
        field_simp
      rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum] at h1
      rw [chargedPhiAtShares_apply, div_eq_iff hD.ne']
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hn.ne'] at h1
      exact h1.symm
    intro R hR p
    have hval : ∀ T, G.Reach s T → β T = G.chargedLfp γ m T := fun T hT =>
      eq_chargedLfp_of_fixed_on_reach hγ hm hG hβ0 hfix hT
    have hpp : G.prodCharge γ β p = G.prodCharge γ (G.chargedLfp γ m) p := by
      simp only [prodCharge]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · rw [hval S (G.reach_of_reach_of_mult_ne_zero hR p hS)]
    rw [hrow R hR p, hpp, hval R hR, pricingOutput_apply]
  · intro h τ σ
    have hs : G.Reach s s := CountFlow.UsedReaches.refl
    rw [bill_congr_of_reach h hs τ, bill_congr_of_reach h hs σ,
      bill_pricingOutput_chargedLfp hγ hm hG, bill_pricingOutput_chargedLfp hγ hm hG]

end Converse

end Skeleton

end PricedGrammars
