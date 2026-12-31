/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Convex.HarmonicSum

/-!
# The charged operator at shares

Two generalizations of the harmonic construction live side by side: the operator at shares
`Φ_m(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` carries an unnormalised share vector `m` but is built on the
step charge `1 + κ_p`, while the charged operator `Φ_γ(x)(R) = n_R / Σ_p γ_x(p)⁻¹` carries an
arbitrary charge `γ` but no shares. This file defines the operator carrying both,

    `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`   (`chargedPhiAtShares`)
    `P_{γ,m}(p∣R) = m_p·Γ̄(R) / (n_R·γ_{Γ̄}(p))`   (`chargedPAtShares`)

where `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)` is the production charge `Skeleton.prodCharge γ x p`,
and shows that at the unit shares `m ≡ 1` it is the charged operator.

## Main definitions

* `Skeleton.chargedPhiAtShares` — the charged operator at shares `Φ_{γ,m}`.
* `Skeleton.chargedPAtShares` — its assignment `P_{γ,m}(p∣R)`.

## Main results

* `Skeleton.chargedPhiAtShares_one`, `Skeleton.chargedPAtShares_one` — at the unit
  shares `m ≡ 1` they are the charged objects.
* `Skeleton.chargedPhiAtShares_nonneg`, `Skeleton.chargedPhiAtShares_pos`,
  `Skeleton.chargedPhiAtShares_mono` — at nonnegative shares and a nonnegative function in place of
  the charge the operator preserves the nonnegative orthant; at positive shares it is positive at
  every rule with positive production charges, and monotone on states with positive production
  charges.
* `Skeleton.chargedPAtShares_nonneg`, `Skeleton.chargedPAtShares_mul_prodCharge`,
  `Skeleton.sum_chargedPAtShares_mul_prodCharge` — the assignment is nonnegative (at nonnegative
  shares, state and production charges) and gives each production of nonzero production charge the
  share `m_p·Γ̄(R)/n_R` of its production charge.
* `Skeleton.sum_chargedPAtShares` — at a fixed point with positive unnormalised shares and
  production charges the assignment is a probability assignment on every rule.
* `Skeleton.chargedPhiAtShares_mono_of_nonneg`, `Skeleton.chargedPhiAtShares_mono_charge` — at
  positive shares, monotonicity in the state on the nonnegative orthant (at a positive charge), and
  in the charge (between ordered charges, where the production charges under the smaller are
  positive).
* `Skeleton.chargedPhiAtShares_concave`, `Skeleton.chargedPhiAtShares_smul_concave`,
  `Skeleton.chargedPhiAtShares_zero_pos` — at positive shares, concavity along segments (between
  states with positive production charges), concavity through the origin and positivity at the
  origin (both at a positive charge).
* `Skeleton.chargedPhiAtShares_smul_smul` — joint homogeneity in the charge and the state.
* `ChargedSolveBracket.chargedPhiAtShares_smul` — joint homogeneity read at one rule, for every real
  factor.
* `ChargedSolveBracket.chargedPhiAtShares_le_chargedPhiAtShares` — joint monotonicity in the charge
  and the state, at positive unnormalised shares and positive production charges of the smaller
  pair.
* `Skeleton.chargedPhiAtShares_transport`, `Skeleton.chargedPAtShares_transport` — the
  operator and the output carried along a bijection of the productions preserving the
  multiplicities.
* `Skeleton.chargedPhiAtShares_eq_of_equiv` — two rules whose productions correspond with
  equal charges, shares and numbers of references take the same operator value at every state.

## Modeling decisions

The definitions follow the operator at shares `Skeleton.PhiAtShares` with the step-charge
production charge replaced by the production charge `γ_x`: division by zero is Lean's (`a / 0 = 0`,
`0⁻¹ = 0`), and the assignment is left unguarded. The assignment takes its rule implicitly, as
`chargedP` does.

Positivity is carried as hypotheses on the production charge rather than derived: at the step charge
`γ_x(p) ≥ 1` on the nonnegative orthant, but at a general function `γ` in place of the charge a
production may be free, so the hypotheses are the ones the charged operator's own lemmas use.

## Scope

Only the per-rule algebra transfers here: the bridges, sign and monotonicity facts, the share
identity, and normalization at a fixed point. The converse (normalization forces the fixed-point
equation), convergence of the iteration, least fixed points and uniqueness are not treated.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Definitions -/

/-- **The charged operator at shares** `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`: the operator at
shares with the production charge of the charge `γ` in place of the step-charge production charge.
The shares are measured against the production count; the countable library's
`CountableSkeleton.chargedPhiAtShares` measures them against one
(`Skeleton.chargedPhiAtShares_toCountableSkeleton`). JUNK VALUES: a production of production charge
`0` drops out of the sum (`0⁻¹ = 0`), and the value is `0` where the sum is `0`.
-/
noncomputable def chargedPhiAtShares (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R : V) : ℝ :=
  (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹

/-- **The charged assignment at shares** `P_{γ,m}(p∣R) = m_p·x(R)/(n_R·γ_x(p))`. JUNK VALUE: `0`
where `γ_x(p) = 0`. -/
noncomputable def chargedPAtShares (γ m : ∀ R,
    G.Production R → ℝ) (x : V → ℝ) {R : V} (p : G.Production R) : ℝ :=
  m R p * x R / ((G.n R : ℝ) * G.prodCharge γ x p)

/-! ### Bridges -/

/-- At the unit shares `m ≡ 1` the charged operator at shares is the charged operator. -/
lemma chargedPhiAtShares_one (γ : ∀ R, G.Production R → ℝ) :
    G.chargedPhiAtShares γ (fun _ _ => (1 : ℝ)) = G.chargedPhi γ := by
  funext x R
  simp only [chargedPhiAtShares, chargedPhi, one_mul]

/-- At the unit shares `m ≡ 1` the charged assignment at shares is the charged assignment. -/
lemma chargedPAtShares_one (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) {R : V} (p : G.Production R) :
    G.chargedPAtShares γ (fun _ _ => (1 : ℝ)) x p = G.chargedP γ x p := by
  rw [chargedPAtShares, chargedP, one_mul]

/-! ### The operator -/

section Operator

variable {G} {γ m : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- At every rule the charged operator at shares is `n_R / Σ_p m_p·γ_x(p)⁻¹`, `n_R` over the
share-weighted sum of the reciprocal production charges. -/
lemma chargedPhiAtShares_apply {R : V} :
    G.chargedPhiAtShares γ m x R = (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x
        p)⁻¹
        := by
  rw [chargedPhiAtShares]

/-- The denominator of the charged operator at shares is positive at a rule with positive
unnormalised shares and positive production charges. -/
lemma sum_mul_inv_prodCharge_pos (hm : ∀ R p, 0 < m R p) {R : V}
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p) :
    0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
  have := G.nonempty R
  exact Finset.sum_pos (fun p _ => mul_pos (hm R p) (inv_pos.mpr (hw p))) Finset.univ_nonempty

/-- **The harmonic floor at unnormalised shares**: at positive unnormalised shares, if `L > 0`
bounds every production charge of a rule `R` from below, then
`Φ_{γ,m}(x)(R) ≥ n_R·L / Σ_p m_p`. -/
theorem mul_div_sum_le_chargedPhiAtShares (hm : ∀ R p, 0 < m R p) {x : V → ℝ} {R : V}
    {L : ℝ} (hL : 0 < L) (hw : ∀ p : G.Production R, L ≤ G.prodCharge γ x p) :
    (G.n R : ℝ) * L / (∑ p : G.Production R, m R p) ≤ G.chargedPhiAtShares γ m x R := by
  have hD : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm fun p => hL.trans_le (hw p)
  have hle : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≤ (∑ p : G.Production R, m R p)
      / L
      := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hL (hw p)) (hm R p).le
  rw [chargedPhiAtShares_apply, ← div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD hle

/-- The charged operator at shares maps the nonnegative orthant into itself, at nonnegative
unnormalised shares and a nonnegative function in place of the charge. -/
lemma chargedPhiAtShares_nonneg (hm : ∀ R p, 0 ≤ m R p) (hγ : ∀ (R : V) (p : G.Production R), 0 ≤ γ
    R p)
    (hx : ∀ S, 0 ≤ x S) (R : V) : 0 ≤ G.chargedPhiAtShares γ m x R := by
  rw [chargedPhiAtShares_apply]
  exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ =>
    mul_nonneg (hm R p) (inv_nonneg.mpr (prodCharge_nonneg hγ hx p)))

/-- The charged operator at shares is positive at a rule with positive unnormalised shares and
positive production charges. -/
lemma chargedPhiAtShares_pos (hm : ∀ R p, 0 < m R p) {R : V}
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p) : 0 < G.chargedPhiAtShares γ m x R := by
  rw [chargedPhiAtShares_apply]
  exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R))
    (sum_mul_inv_prodCharge_pos hm hw)

/-- **Monotonicity** of the charged operator at shares, at positive unnormalised shares, on states
with positive production charges. -/
lemma chargedPhiAtShares_mono (hm : ∀ R p, 0 < m R p) (hxy : ∀ S, x S ≤ y S)
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m y R := by
  have hwy : ∀ p : G.Production R, 0 < G.prodCharge γ y p := fun p =>
    lt_of_lt_of_le (hw R p) (prodCharge_mono hxy p)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine div_le_div_of_nonneg_left (by positivity)
    (sum_mul_inv_prodCharge_pos hm hwy) (Finset.sum_le_sum fun p _ => ?_)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (hw R p) (prodCharge_mono hxy p)) (hm R p).le

end Operator

/-! ### Order structure of the operator -/

section Order

variable {G} {γ γ' m : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- **Monotonicity in the state** on the nonnegative orthant, at a positive charge and positive
unnormalised shares. -/
theorem chargedPhiAtShares_mono_of_nonneg (hγ : ∀ R p, 0 < γ R p) (hm : ∀ R p, 0 < m R p)
    (hx : ∀ S, 0 ≤ x S) (hxy : ∀ S, x S ≤ y S) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m y R :=
  chargedPhiAtShares_mono hm hxy (fun _ p => prodCharge_pos_of_pos_charge hγ hx p) R

/-- **Concavity.** At positive unnormalised shares, for states `x`, `y` with positive production
charges and `a ∈ [0,1]`, `a·Φ_{γ,m}(x)(R) + (1−a)·Φ_{γ,m}(y)(R) ≤ Φ_{γ,m}(a·x + (1−a)·y)(R)`. -/
theorem chargedPhiAtShares_concave (hm : ∀ R p, 0 < m R p)
    (hwx : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p)
    (hwy : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ y p) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (R : V) :
    a * G.chargedPhiAtShares γ m x R + (1 - a) * G.chargedPhiAtShares γ m y R
      ≤ G.chargedPhiAtShares γ m (fun S => a * x S + (1 - a) * y S) R := by
  have := G.nonempty R
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply,
      chargedPhiAtShares_apply]
  simp only [prodCharge_convex_comb γ x y a, div_eq_mul_inv]
  have h := Finset.inv_sum_mul_inv_concave Finset.univ Finset.univ_nonempty (fun p _ => hm R p)
    (fun p _ => hwx R p) (fun p _ => hwy R p) ha0 ha1
  have hn := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (G.n R))
  linarith

/-- **Concavity through the origin.** At a positive charge, positive unnormalised shares, a
nonnegative state and `a ∈ [0,1]`, `a·Φ_{γ,m}(x)(R) + (1−a)·Φ_{γ,m}(0)(R) ≤ Φ_{γ,m}(a·x)(R)`. -/
theorem chargedPhiAtShares_smul_concave (hγ : ∀ R p, 0 < γ R p) (hm : ∀ R p, 0 < m R p)
    (hx : ∀ S, 0 ≤ x S) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (R : V) :
    a * G.chargedPhiAtShares γ m x R + (1 - a) * G.chargedPhiAtShares γ m 0 R
      ≤ G.chargedPhiAtShares γ m (a • x) R := by
  have h := chargedPhiAtShares_concave (y := 0) hm (fun _ p => prodCharge_pos_of_pos_charge hγ hx p)
    (fun _ p => prodCharge_pos_of_pos_charge hγ (fun _ => le_rfl) p) ha0 ha1 R
  have heq : (fun S => a * x S + (1 - a) * (0 : V → ℝ) S) = a • x := by
    funext S
    simp
  rwa [heq] at h

/-- **Positivity at the origin.** At a positive charge and positive unnormalised shares, `0 <
Φ_{γ,m}(0)(R)` at every rule. -/
theorem chargedPhiAtShares_zero_pos (hγ : ∀ R p, 0 < γ R p) (hm : ∀ R p, 0 < m R p) {R : V}
    : 0 < G.chargedPhiAtShares γ m 0 R :=
  chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_pos_charge hγ (fun _ => le_rfl) p

/-- **Joint homogeneity.** Scaling the charge and the state by the same scalar scales the
operator: `Φ_{a·γ,m}(a·x) = a·Φ_{γ,m}(x)`, for every scalar `a`. -/
theorem chargedPhiAtShares_smul_smul (a : ℝ) :
    G.chargedPhiAtShares (a • γ) m (a • x) = a • G.chargedPhiAtShares γ m x := by
  funext R
  rw [Pi.smul_apply, smul_eq_mul]
  have hw : ∀ p : G.Production R, G.prodCharge (a • γ) (a • x) p = a * G.prodCharge γ x p :=
    fun p => prodCharge_smul γ x p
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  have hsum : ∑ p : G.Production R, m R p * (G.prodCharge (a • γ) (a • x) p)⁻¹
      = a⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hw p, mul_inv]; ring
  rw [hsum, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **Monotonicity in the charge.** At positive unnormalised shares, if `γ ≤ γ'` pointwise and the
production charges of `x` under `γ` are positive, then `Φ_{γ,m}(x)(R) ≤ Φ_{γ',m}(x)(R)`. -/
theorem chargedPhiAtShares_mono_charge (hm : ∀ R p, 0 < m R p) (hγγ' : ∀ R p, γ R p ≤ γ' R p)
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ' m x R := by
  have hw' : ∀ p : G.Production R, 0 < G.prodCharge γ' x p := fun p =>
    (hw R p).trans_le (prodCharge_mono_charge hγγ' x p)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sum_mul_inv_prodCharge_pos hm hw')
    (Finset.sum_le_sum fun p _ => ?_)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (hw R p) (prodCharge_mono_charge hγγ' x p))
    (hm R p).le

end Order

section Operator

universe u_1

variable {W : Type u_1} [Fintype W] {H : Skeleton W}

/-- **Monotonicity of the iterates** of the charged operator on the nonnegative orthant, at a
positive charge and positive unnormalised shares. -/
theorem iterate_chargedPhiAtShares_mono {γ m : H.ProdFun} (hγ : ∀ R p, 0 < γ R p)
    (hm : ∀ R p, 0 < m R p) {x y : W → ℝ} (hx : ∀ S, 0 ≤ x S) (hxy : ∀ S, x S ≤ y S) (i : ℕ) :
    ∀ R, (H.chargedPhiAtShares γ m)^[i] x R ≤ (H.chargedPhiAtShares γ m)^[i] y R := by
  suffices h : (∀ S, 0 ≤ (H.chargedPhiAtShares γ m)^[i] x S) ∧
      ∀ S, (H.chargedPhiAtShares γ m)^[i] x S ≤ (H.chargedPhiAtShares γ m)^[i] y S from h.2
  induction i with
  | zero => exact ⟨hx, hxy⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) ih.1,
      chargedPhiAtShares_mono_of_nonneg hγ hm ih.1 ih.2⟩

end Operator

/-! ### The assignment -/

section Assignment

variable {G} {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}

/-- The charged assignment at shares is nonnegative at nonnegative unnormalised shares, a
nonnegative state and nonnegative production charges. -/
lemma chargedPAtShares_nonneg (hm : ∀ R p, 0 ≤ m R p) (hx : ∀ S, 0 ≤ x S)
    (hw : ∀ (R : V) (p : G.Production R), 0 ≤ G.prodCharge γ x p) {R : V} (p : G.Production R) :
    0 ≤ G.chargedPAtShares γ m x p :=
  div_nonneg (mul_nonneg (hm R p) (hx R)) (mul_nonneg (Nat.cast_nonneg _) (hw R p))

/-- **The share identity, per production**: `P_{γ,m}(p∣R)·γ_x(p) = m_p·x(R)/n_R`, at any
production with a nonzero production charge. -/
lemma chargedPAtShares_mul_prodCharge {R : V} {p : G.Production R} (hw : G.prodCharge γ x p ≠ 0) :
    G.chargedPAtShares γ m x p * G.prodCharge γ x p = m R p * x R / (G.n R : ℝ) := by
  have hn : (G.n R : ℝ) ≠ 0 := by
    have : Nonempty (G.Production R) := ⟨p⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [chargedPAtShares]
  field_simp

/-- The share identity summed over a rule:
`Σ_p P_{γ,m}(p∣R)·γ_x(p) = (Σ_p m_p / n_R)·x(R)`, when every production charge at the rule is
nonzero. -/
lemma sum_chargedPAtShares_mul_prodCharge {R : V} (hw : ∀ p : G.Production R, G.prodCharge γ x p ≠
    0) :
    ∑ p : G.Production R, G.chargedPAtShares γ m x p * G.prodCharge γ x p
      = (∑ p : G.Production R, m R p) / (G.n R : ℝ) * x R := by
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [chargedPAtShares_mul_prodCharge (hw p)]
  ring

/-- **Normalization at a fixed point.** At a fixed point of the charged operator at shares, with
positive unnormalised shares and positive production charges, the charged assignment at shares sums
to one on every rule. -/
theorem sum_chargedPAtShares (hm : ∀ R p, 0 < m R p) (hfix : ∀ R,
    G.chargedPhiAtShares γ m x R = x R)
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p) {R : V} :
    ∑ p : G.Production R, G.chargedPAtShares γ m x p = 1 := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast ((G.n_ne_zero R) : G.n R ≠ 0)
  have hD : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm (hw R)
  have hxR : x R = (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
    rw [← hfix R, chargedPhiAtShares_apply]
  calc ∑ p : G.Production R, G.chargedPAtShares γ m x p
      = x R / (G.n R : ℝ) * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hwp : G.prodCharge γ x p ≠ 0 := (hw R p).ne'
        rw [chargedPAtShares]
        field_simp
    _ = 1 := by
        rw [hxR]
        have hcancel : ((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹)
            / (G.n R : ℝ) = (∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹)⁻¹ := by
          field_simp
        rw [hcancel, inv_mul_cancel₀ hD.ne']

end Assignment

/-! ### Carrying the operator along a bijection of the productions -/

section Transport

variable {V : Type*} [Fintype V] {G G' : Skeleton V} (e : ∀ R, G.Production R ≃ G'.Production
    R)

/-- **The operator carried along `e`.** When `e`, a rule-by-rule bijection of the productions of the
skeleton `G` with those of `G'`, preserves the multiplicities and `m'` carries the shares `m`, the
charged operator at shares of `G'` at the carried charge is that of `G`. -/
theorem chargedPhiAtShares_transport (hmult : ∀ R (p : G.Production R) S,
    G'.mult R (e R p) S = G.mult R p S)
    (γ : ∀ R, G.Production R → ℝ) {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) :
    G'.chargedPhiAtShares (fun R p' => γ R ((e R).symm p')) m' = G.chargedPhiAtShares γ m := by
  funext x R
  have hn : G'.n R = G.n R := (Fintype.card_congr (e R)).symm
  have hsum : ∑ p' : G'.Production R, m' R p' * (G'.prodCharge (fun R p' => γ R ((e R).symm p')) x
      p')⁻¹
      = ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
    rw [← Equiv.sum_comp (e R)]
    exact Finset.sum_congr rfl fun p _ => by rw [hmm, prodCharge_transport e hmult]
  simp only [chargedPhiAtShares, hn, hsum]

/-- **The output carried along `e`**, at every state. -/
theorem chargedPAtShares_transport (hmult : ∀ R (p : G.Production R) S,
    G'.mult R (e R p) S = G.mult R p S)
    (γ : ∀ R, G.Production R → ℝ) {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) (x : V → ℝ) {R : V} (p : G.Production R)
        :
    G'.chargedPAtShares (fun R p' =>
        γ R ((e R).symm p')) m' x (e R p) = G.chargedPAtShares γ m x p := by
  have hn : G'.n R = G.n R := (Fintype.card_congr (e R)).symm
  rw [chargedPAtShares, chargedPAtShares, hmm, hn, prodCharge_transport e hmult]

end Transport

/-! ### Two rules with the same local data -/

section SameLocalData

variable {W : Type*} [Fintype W] {H : Skeleton W}

/-- **Two rules with the same local data are priced alike**: if a bijection of their productions
matches the charges, the shares and the numbers of references, the charged operator takes the same
value at the two rules, at every state. -/
theorem chargedPhiAtShares_eq_of_equiv (γ m : H.ProdFun) {R₁ R₂ : W}
    (e : H.Production R₁ ≃ H.Production R₂) (hγ : ∀ p, γ R₁ p = γ R₂ (e p))
    (hm : ∀ p, m R₁ p = m R₂ (e p)) (hmult : ∀ p S, H.mult R₁ p S = H.mult R₂ (e p) S)
    (x : W → ℝ) : H.chargedPhiAtShares γ m x R₁ = H.chargedPhiAtShares γ m x R₂ := by
  have hn : H.n R₁ = H.n R₂ := Fintype.card_congr e
  have hsum : ∑ p, m R₁ p * (H.prodCharge γ x p)⁻¹ = ∑ p, m R₂ p * (H.prodCharge γ x p)⁻¹ :=
    Fintype.sum_equiv e _ _ fun p => by simp only [prodCharge, hγ, hm, hmult]
  simp only [chargedPhiAtShares, hn, hsum]

end SameLocalData

end Skeleton

namespace ChargedSolveBracket

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}
variable {γ γ' m : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- **Homogeneity** of the charged operator at shares in the charge and the state jointly, for
every real factor. -/
theorem chargedPhiAtShares_smul (c : ℝ) (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R : V) :
    G.chargedPhiAtShares (c • γ) m (c • x) R = c * G.chargedPhiAtShares γ m x R := by
  have hw : ∀ p : G.Production R, G.prodCharge (c • γ) (c • x) p = c * G.prodCharge γ x p := fun p
      =>
    prodCharge_smul γ x p
  simp only [chargedPhiAtShares]
  simp_rw [hw, mul_inv, mul_left_comm (m R _) c⁻¹, ← Finset.mul_sum]
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_div_right_comm, mul_comm]

/-- **Joint monotonicity** of the charged operator at shares in the charge and the state, at
positive unnormalised shares, when the smaller pair has positive production charges. -/
theorem chargedPhiAtShares_le_chargedPhiAtShares (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), γ R p ≤ γ' R p) (hxy : ∀ S, x S ≤ y S)
    (hw : ∀ R (p : G.Production R), 0 < G.prodCharge γ x p) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ' m y R := by
  have hwy : ∀ p : G.Production R, 0 < G.prodCharge γ' y p := fun p =>
    lt_of_lt_of_le (hw R p) (prodCharge_le_prodCharge hγ hxy p)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sum_mul_inv_prodCharge_pos hm hwy)
    (Finset.sum_le_sum fun p _ => ?_)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (hw R p) (prodCharge_le_prodCharge hγ hxy p))
    (hm R p).le

end ChargedSolveBracket

open Matrix Filter in
open scoped BigOperators Topology in
open Skeleton in
/-- **The charged operator at shares is antitone in the unnormalised shares.** Raising a share
raises the denominator of the weighted harmonic mean, so it lowers the operator, at every state with
positive production charges, at positive unnormalised shares. -/
theorem SolveSensitivity.chargedPhiAtShares_anti_mult {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m m' : G.ProdFun}
    (hm : ∀ (R : V) (p : G.Production R), (0 : ℝ) < m R p)
    (hle : ∀ (R : V) (p : G.Production R), m R p ≤ m' R p) {x : V → ℝ}
    (hw : ∀ (R : V) (p : G.Production R),
        (0 : ℝ) < G.prodCharge γ x p) (R : V) : G.chargedPhiAtShares γ m' x R ≤
    G.chargedPhiAtShares γ m x R := by
  have hpos : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm (hw R)
  have hsum : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ ∑ p : G.Production R, m' R p * (G.prodCharge γ x p)⁻¹ :=
    Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hle R p) (inv_nonneg.2 (hw R p).le)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hsum

open Skeleton in
/-- Two states with the same production charges at every production of a rule give the operator the
same value there. -/
theorem ChargedLayer.chargedPhiAtShares_congr_of_prodCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} {x y : V → ℝ} {R : V}
    (h : ∀ (p : G.Production R), G.prodCharge γ x p = G.prodCharge γ y p) : G.chargedPhiAtShares γ m
        x R
        =
    G.chargedPhiAtShares γ m y R := by
  simp only [chargedPhiAtShares]
  exact congrArg (fun s : ℝ => (G.n R : ℝ) / s)
    (Finset.sum_congr rfl fun p _ => by rw [h p])

open MeasureTheory in
open scoped ENNReal in
/-- The charged operator at a rule reads the state only at the references of the productions of
nonzero share, and the shares only at that rule. -/
theorem Skeleton.chargedPhiAtShares_congr_on {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {D : V → Prop} {γ m m' : G.ProdFun}
    {x x' : V → ℝ} {R : V} (hm : ∀ (p : G.Production R), m R p = m' R p)
    (hD : ∀ (p : G.Production R), m R p ≠ (0 : ℝ) → ∀ (S : V), G.mult R p S ≠ (0 : ℕ) → D S)
    (hx : ∀ (S : V),
        D S → x S = x' S) : G.chargedPhiAtShares γ m x R = G.chargedPhiAtShares γ m' x' R := by
  simp only [chargedPhiAtShares]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hm p]
  by_cases hp : m R p = 0
  · rw [hp, zero_mul, zero_mul]
  · congr 2
    simp only [prodCharge]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : G.mult R p S = 0
    · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
    · rw [hx S (hD p hp S hS)]

open Filter Topology in
open scoped Matrix in
/-- **The charged operator at one rule is nondecreasing in the charge of the rule's
productions**, at positive unnormalised shares and positive production charges there. -/
theorem DiversityEnclosure.chargedPhiAtShares_le_chargedPhiAtShares_of_charge_le_at {V :
    Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {γ γ' m : H.ProdFun} {x : V → ℝ}
    (hm : ∀ (R : V) (p : H.Production R), (0 : ℝ) < m R p) {R : V}
    (hle : ∀ (p : H.Production R), γ R p ≤ γ' R p) (hpos : ∀ (p : H.Production R), (0 : ℝ)
        < H.prodCharge γ x p) :
    H.chargedPhiAtShares γ m x R ≤ H.chargedPhiAtShares γ' m x R := by
  have hcm : ∀ p : H.Production R, H.prodCharge γ x p ≤ H.prodCharge γ' x p := fun p => by
    unfold Skeleton.prodCharge
    exact add_le_add_left (hle p) _
  have hpos' : ∀ p : H.Production R, 0 < H.prodCharge γ' x p := fun p => (hpos p).trans_le (hcm p)
  unfold Skeleton.chargedPhiAtShares
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Skeleton.sum_mul_inv_prodCharge_pos hm hpos') ?_
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (inv_anti₀ (hpos p) (hcm p)) (hm R p).le

/-- **The charged operator at one rule is nondecreasing in the production charges of the rule's
productions**: at positive unnormalised shares and smaller production charges that are positive, the
operator value at the rule is no larger. -/
theorem Skeleton.chargedPhiAtShares_le_chargedPhiAtShares_of_prodCharge_le_at {V : Type*}
    [Fintype V] {H : PricedGrammars.Skeleton V} {γ γ' m : H.ProdFun} {x y : V → ℝ}
    (hm : ∀ (R : V) (p : H.Production R), (0 : ℝ) < m R p) {R : V}
    (hpos : ∀ (p : H.Production R), (0 : ℝ) < H.prodCharge γ x p)
    (hle : ∀ (p : H.Production R), H.prodCharge γ x p ≤ H.prodCharge γ' y p) : H.chargedPhiAtShares
        γ m
        x R ≤
    H.chargedPhiAtShares γ' m y R := by
  have hpos' : ∀ p : H.Production R, 0 < H.prodCharge γ' y p := fun p => (hpos p).trans_le (hle p)
  rw [Skeleton.chargedPhiAtShares_apply,
    Skeleton.chargedPhiAtShares_apply]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Skeleton.sum_mul_inv_prodCharge_pos hm hpos') ?_
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (inv_anti₀ (hpos p) (hle p)) (hm R p).le

end PricedGrammars
