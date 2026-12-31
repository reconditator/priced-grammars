/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# One rule: comparisons with the solved charge, and the real roots of its pricing polynomial

On a grammar with one rule `R`, the pricing equation is one equation in one unknown:
`x = n_R / Σ_p m_p / (γ_p + k_p x)`, where `n_R` is the number of productions of `R`, `m_p` and
`γ_p` are the share and the charge of production `p`, and `k_p` is the number of references of `p`
to `R`. Write `Φ(q)` for the pricing operator at the constant `q`.

## Main results

* `chargedLfp_le_iff_chargedPhiAtShares_le_of_subsingleton` — on a one-rule grammar,
  productive, at a positive charge and positive unnormalised shares, for every `q ≥ 0`: the
  solved charge is at most `q` exactly when `Φ(q) ≤ q`.
* `chargedLfp_lt_iff_chargedPhiAtShares_lt_of_subsingleton` — the same with strict inequalities.
* `chargedLfp_eq_iff_chargedPhiAtShares_eq_of_subsingleton` — the solved charge equals `q ≥ 0`
  exactly when `Φ(q) = q`.
* `rulePricingPoly` — the pricing equation at a rule `R`, cleared of denominators, read on the
  self-references of `R` only:
  `n_R · Π_p (γ_p + k_p X) − X · Σ_p m_p · Π_{q ≠ p} (γ_q + k_q X)`.
* `isRoot_rulePricingPoly_chargedLfp_of_subsingleton` — on a one-rule grammar, productive, at a
  positive charge and positive unnormalised shares, the solved charge is a root of it.
* `im_eq_zero_of_aeval_rulePricingPoly_eq_zero` — at a positive charge and positive unnormalised
  shares, every complex root of it is real.
* `splits_rulePricingPoly` — under the same hypotheses it splits over `ℝ`: all its roots are real.
* `im_eq_zero_of_aeval_minpoly_chargedLfp_of_subsingleton` — on a one-rule grammar as above with
  rational charges and shares, every complex root of the minimal polynomial over `ℚ` of the solved
  charge is real: every conjugate of the solved charge is real.

## Modeling decisions

* "One rule" is `[Subsingleton V]` on the type of rules: the sum over the references of a
  production then has the single term at `R`.
* The comparisons evaluate the pricing operator at the constant vector `fun _ => q`, which on one
  rule is the whole state.
* The cleared polynomial is defined at a rule of any finite skeleton, from the charges, the shares
  and the self-reference counts at that rule; the solved charge is shown to be its root on one rule
  only.
* The polynomial is over `ℝ` (the data are real). At rational data the conjugates of the solved
  charge are reached through the same polynomial written over `ℚ`, which the minimal polynomial
  divides (`im_eq_zero_of_aeval_minpoly_chargedLfp_of_subsingleton`).
* The realness of the roots holds at the rule's own data whatever the other rules are; it is
  proved off the real line, where `Σ_p m_p z / (γ_p + k_p z)` has imaginary part of the sign of
  `Im z` and so never equals `n_R`.

## Scope

* Everything here is about one rule. On several rules the comparisons with `Φ(q) ≤ q` are not
  treated here, and nor is the realness of the roots of an eliminant.
* The comparisons need `q ≥ 0`; negative `q` is not treated here.
* The degree of the cleared polynomial and its factorisation over `ℚ` are not treated here.

## Tags

solved charge, one rule, pricing polynomial, real-rooted polynomial, decision, comparison
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Polynomial

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-! ### Comparisons on one rule -/

/-- On one rule the production charge of `p` at `x` is `γ_p + k_p·x(R)`, with `γ_p` the charge of
`p` and `k_p` the number of references of `p` to `R`. -/
lemma prodCharge_of_subsingleton [Subsingleton V] (x : V → ℝ) {R : V} (p : G.Production R) :
    G.prodCharge γ x p = γ R p + (G.mult R p R : ℝ) * x R := by
  rw [prodCharge, Fintype.sum_subsingleton _ R]

/-- The map `t ↦ t · Σ_p m_p / (γ_p + k_p t)` is strictly increasing on `t ≥ 0` at a positive charge
and positive shares, when the rule has a production. Here `k_p ≥ 0`. -/
lemma strictMonoOn_mul_sum_inv {ι : Type*} [Fintype ι] [Nonempty ι] {a b k : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hk : ∀ i, 0 ≤ k i) :
    StrictMonoOn (fun t : ℝ => t * ∑ i, a i * (b i + k i * t)⁻¹) (Set.Ici 0) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  simp only [Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have h1 : 0 < b i + k i * s := by have := hb i; have := hk i; positivity
  have h2 : 0 < b i + k i * t := by have := hb i; have := hk i; positivity
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_assoc', mul_div_assoc',
    div_lt_div_iff₀ h1 h2]
  have := ha i
  have := hb i
  nlinarith [mul_lt_mul_of_pos_left hst (mul_pos (ha i) (hb i))]

/-- On one rule, at a positive charge and positive shares, the pricing operator at a constant
`t ≥ 0` is `n_R / D(t)` with `D(t) = Σ_p m_p / (γ_p + k_p t) > 0`, where `γ_p` and `m_p` are the
charge and the share of `p`, `k_p` is the number of references of `p` to `R` and `n_R` the number of
productions of `R`. -/
lemma chargedPhiAtShares_const_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) {t : ℝ} (ht : 0 ≤ t) :
    G.chargedPhiAtShares γ m (fun _ => t) R =
        (G.n R : ℝ) / ∑ p, m R p * (γ R p + (G.mult R p R : ℝ) * t)⁻¹ ∧
      0 < ∑ p, m R p * (γ R p + (G.mult R p R : ℝ) * t)⁻¹ := by
  have hn : G.n R ≠ 0 := G.n_ne_zero R
  have hne : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hn)
  refine ⟨?_, Finset.sum_pos (fun p _ => ?_) Finset.univ_nonempty⟩
  · rw [chargedPhiAtShares]
    simp only [prodCharge_of_subsingleton]
  · have := hγ R p
    have := hm R p
    positivity

/-- On one rule, at a constant `t ≥ 0`: `Φ(t) ≤ t` exactly when `n_R ≤ t·D(t)`. Here the charge is
positive, `m` are positive unnormalised shares, `Φ` is the pricing operator and
`D(t) = Σ_p m_p / (γ_p + k_p t)`, with `γ_p` and `m_p` the charge and the share of `p`, `k_p` the
number of references of `p` to `R` and `n_R` the number of productions of `R`. -/
lemma chargedPhiAtShares_const_le_iff [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) {t : ℝ} (ht : 0 ≤ t) :
    G.chargedPhiAtShares γ m (fun _ => t) R ≤ t ↔
      (G.n R : ℝ) ≤ t * ∑ p, m R p * (γ R p + (G.mult R p R : ℝ) * t)⁻¹ := by
  obtain ⟨h, hpos⟩ := chargedPhiAtShares_const_of_subsingleton hγ hm R ht
  rw [h, div_le_iff₀ hpos]

/-- On one rule, at a constant `t ≥ 0`: `Φ(t) < t` exactly when `n_R < t·D(t)`. Here the charge is
positive, `m` are positive unnormalised shares, `Φ` is the pricing operator and
`D(t) = Σ_p m_p / (γ_p + k_p t)`, with `γ_p` and `m_p` the charge and the share of `p`, `k_p` the
number of references of `p` to `R` and `n_R` the number of productions of `R`. -/
lemma chargedPhiAtShares_const_lt_iff [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) {t : ℝ} (ht : 0 ≤ t) :
    G.chargedPhiAtShares γ m (fun _ => t) R < t ↔
      (G.n R : ℝ) < t * ∑ p, m R p * (γ R p + (G.mult R p R : ℝ) * t)⁻¹ := by
  obtain ⟨h, hpos⟩ := chargedPhiAtShares_const_of_subsingleton hγ hm R ht
  rw [h, div_lt_iff₀ hpos]

/-- On one rule, at the solved charge `Γ = Γ(R)`: `n_R = Γ·D(Γ)`, and `Γ ≥ 0`. Here `G` is
productive, the charge is positive, `m` are positive unnormalised shares and
`D(t) = Σ_p m_p / (γ_p + k_p t)`, with `γ_p` and `m_p` the charge and the share of `p`, `k_p` the
number of references of `p` to `R` and `n_R` the number of productions of `R`. -/
lemma n_eq_chargedLfp_mul_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V) :
    0 ≤ G.chargedLfp γ m R ∧ (G.n R : ℝ) = G.chargedLfp γ m R *
      ∑ p, m R p * (γ R p + (G.mult R p R : ℝ) * G.chargedLfp γ m R)⁻¹ := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hconst : G.chargedLfp γ m = fun _ => G.chargedLfp γ m R :=
    funext fun S => by rw [Subsingleton.elim S R]
  have h0 := hfix.1 R
  obtain ⟨h, hpos⟩ := chargedPhiAtShares_const_of_subsingleton hγ hm R h0
  have e := hfix.2 R
  rw [hconst, h] at e
  refine ⟨h0, ?_⟩
  rw [div_eq_iff hpos.ne'] at e
  exact e

/-- **On one rule, the solved charge is at most `q` exactly when `Φ(q) ≤ q`.** On a one-rule
grammar, productive, at a positive charge and positive unnormalised shares, for every `q ≥ 0`. One
evaluation of the pricing operator decides the comparison; `Φ(q)` is its value at the constant `q`.
-/
theorem chargedLfp_le_iff_chargedPhiAtShares_le_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (R : V) {q : ℝ} (hq : 0 ≤ q) :
    G.chargedLfp γ m R ≤ q ↔ G.chargedPhiAtShares γ m (fun _ => q) R ≤ q := by
  have hne : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  obtain ⟨h0, hn⟩ := n_eq_chargedLfp_mul_of_subsingleton hγ hm hG R
  rw [chargedPhiAtShares_const_le_iff hγ hm R hq, hn]
  exact ((strictMonoOn_mul_sum_inv (hm R) (hγ R) fun p => Nat.cast_nonneg _).le_iff_le
    h0 hq).symm

/-- **On one rule, the solved charge is below `q` exactly when `Φ(q) < q`**, for every `q ≥ 0`, on a
productive grammar, at a positive charge and positive unnormalised shares; `Φ(q)` is the pricing
operator at the constant `q`. -/
theorem chargedLfp_lt_iff_chargedPhiAtShares_lt_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (R : V) {q : ℝ} (hq : 0 ≤ q) :
    G.chargedLfp γ m R < q ↔ G.chargedPhiAtShares γ m (fun _ => q) R < q := by
  have hne : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  obtain ⟨h0, hn⟩ := n_eq_chargedLfp_mul_of_subsingleton hγ hm hG R
  rw [chargedPhiAtShares_const_lt_iff hγ hm R hq, hn]
  exact ((strictMonoOn_mul_sum_inv (hm R) (hγ R) fun p => Nat.cast_nonneg _).lt_iff_lt
    h0 hq).symm

/-- **On one rule, the solved charge equals `q` exactly when `q` is fixed by the pricing operator**,
for every `q ≥ 0`, on a productive grammar, at a positive charge and positive unnormalised shares,
the operator read at the constant `q`. -/
theorem chargedLfp_eq_iff_chargedPhiAtShares_eq_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (R : V) {q : ℝ} (hq : 0 ≤ q) :
    G.chargedLfp γ m R = q ↔ G.chargedPhiAtShares γ m (fun _ => q) R = q := by
  rw [le_antisymm_iff, le_antisymm_iff,
    chargedLfp_le_iff_chargedPhiAtShares_le_of_subsingleton hγ hm hG R hq,
    ← not_lt (a := G.chargedLfp γ m R),
    chargedLfp_lt_iff_chargedPhiAtShares_lt_of_subsingleton hγ hm hG R hq, not_lt]

/-! ### The cleared pricing polynomial at a rule -/

open Classical in
/-- **The cleared pricing polynomial at a rule** `R`, read on the self-references of `R`:
`n_R · Π_p (γ_p + k_p X) − X · Σ_p m_p · Π_{q ≠ p} (γ_q + k_q X)` with `k_p` the number of
references of `p` to `R`, `γ_p` and `m_p` the charge and the share of `p` and `n_R` the number of
productions of `R`. Away from the zeros of the factors `γ_p + k_p X` it is their product times
`n_R − X · Σ_p m_p / (γ_p + k_p X)` (`aeval_rulePricingPoly`). -/
noncomputable def rulePricingPoly (G : Skeleton V) (γ m : ∀ R, G.Production R → ℝ) (R : V) :
    ℝ[X] :=
  C (G.n R : ℝ) * ∏ p, (C (γ R p) + C (G.mult R p R : ℝ) * X) -
    X * ∑ p, C (m R p) * ∏ q ∈ Finset.univ.erase p, (C (γ R q) + C (G.mult R q R : ℝ) * X)

/-- **The cleared polynomial evaluated away from the poles.** In any field over `ℝ`, at a point `z`
where no factor `L_p(z) = γ_p + k_p z` vanishes, the cleared polynomial is
`Π_p L_p(z) · (n_R − z · Σ_p m_p / L_p(z))`, with `γ_p`, `m_p`, `k_p` the charge, the share and the
number of references to `R` of the production `p` and `n_R` the number of productions of `R`. -/
lemma aeval_rulePricingPoly {K : Type*} [Field K] [Algebra ℝ K] (R : V) {z : K}
    (hL : ∀ p, algebraMap ℝ K (γ R p) + (G.mult R p R : K) * z ≠ 0) :
    aeval z (G.rulePricingPoly γ m R) =
      (∏ p, (algebraMap ℝ K (γ R p) + (G.mult R p R : K) * z)) *
        ((G.n R : K) - z * ∑ p, algebraMap ℝ K (m R p) *
          (algebraMap ℝ K (γ R p) + (G.mult R p R : K) * z)⁻¹) := by
  classical
  set L : G.Production R → K := fun p => algebraMap ℝ K (γ R p) + (G.mult R p R : K) * z
    with hLdef
  have he : ∀ p, ∏ q ∈ Finset.univ.erase p, L q = (∏ q, L q) * (L p)⁻¹ := fun p => by
    rw [eq_mul_inv_iff_mul_eq₀ (hL p), mul_comm]
    exact Finset.mul_prod_erase Finset.univ L (Finset.mem_univ p)
  have hev : aeval z (G.rulePricingPoly γ m R) =
      (G.n R : K) * ∏ p, L p - z * ∑ p, algebraMap ℝ K (m R p) *
        ∏ q ∈ Finset.univ.erase p, L q := by
    simp [rulePricingPoly, L, map_prod, map_sum]
  rw [hev]
  simp_rw [he]
  rw [show ∑ p, algebraMap ℝ K (m R p) * ((∏ q, L q) * (L p)⁻¹) =
      (∏ q, L q) * ∑ p, algebraMap ℝ K (m R p) * (L p)⁻¹ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring]
  ring

/-- **On one rule the solved charge is a root of the cleared pricing polynomial**, on a one-rule
grammar, productive, at a positive charge and positive unnormalised shares. -/
theorem isRoot_rulePricingPoly_chargedLfp_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V) :
    (G.rulePricingPoly γ m R).IsRoot (G.chargedLfp γ m R) := by
  obtain ⟨h0, hn⟩ := n_eq_chargedLfp_mul_of_subsingleton hγ hm hG R
  have hL : ∀ p, algebraMap ℝ ℝ (γ R p) + (G.mult R p R : ℝ) * G.chargedLfp γ m R ≠ 0 :=
    fun p => by
      have := hγ R p
      rw [Algebra.algebraMap_self, RingHom.id_apply]
      positivity
  rw [IsRoot, ← coe_aeval_eq_eval, aeval_rulePricingPoly R hL]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [← hn, sub_self, mul_zero]

/-- The cleared pricing polynomial is nonzero at a positive charge, when the rule has a production:
its value at `0` is `n_R · Π_p γ_p`, with `n_R` the number of productions of `R` and `γ_p` the
charge of `p`. -/
lemma rulePricingPoly_ne_zero (hγ : G.IsPositiveCharge γ) {R : V} :
    G.rulePricingPoly γ m R ≠ 0 := by
  intro h
  have hL : ∀ p, algebraMap ℝ ℝ (γ R p) + (G.mult R p R : ℝ) * 0 ≠ 0 := fun p => by
    simpa using (hγ R p).ne'
  have := aeval_rulePricingPoly (m := m) R hL
  rw [h, map_zero, zero_mul, sub_zero] at this
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero] at this
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => (hγ R p).ne')
    (Nat.cast_ne_zero.2 (G.n_ne_zero R)) this.symm

/-- **Every complex root of the cleared pricing polynomial is real**, at a positive charge and
positive shares, when the rule has a production. Off the real line the sum
`Σ_p m_p z / (γ_p + k_p z)` has imaginary part of the sign of `Im z`, so it never equals `n_R`. Here
`γ_p`, `m_p`, `k_p` are the charge, the share and the number of references to `R` of the production
`p`, and `n_R` is the number of productions of `R`. -/
theorem im_eq_zero_of_aeval_rulePricingPoly_eq_zero (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {R : V} {z : ℂ}
    (hz : aeval z (G.rulePricingPoly γ m R) = 0) : z.im = 0 := by
  by_contra him
  have hne : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hL : ∀ p, algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z ≠ 0 := fun p h => by
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.coe_algebraMap, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, Complex.zero_re, zero_mul, add_zero, zero_add,
      sub_zero] at h1 h2
    rcases mul_eq_zero.1 h1 with hk | hk
    · rw [hk, zero_mul, add_zero] at h2
      exact (hγ R p).ne' h2
    · exact him hk
  rw [aeval_rulePricingPoly R hL] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact Finset.prod_ne_zero_iff.2 (fun p _ => hL p) h
  · have hi := congrArg Complex.im h
    have hterm : ∀ p, (z * (algebraMap ℝ ℂ (m R p) *
        (algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z)⁻¹)).im =
        m R p * γ R p * z.im /
          Complex.normSq (algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z) := fun p => by
      rw [mul_left_comm, Complex.coe_algebraMap, Complex.im_ofReal_mul, ← div_eq_mul_inv,
        Complex.div_im]
      simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, zero_add, sub_zero]
      ring
    rw [Complex.sub_im, Complex.natCast_im, Finset.mul_sum, Complex.im_sum] at hi
    simp only [hterm, Complex.zero_im, zero_sub, neg_eq_zero] at hi
    have hpos : ∀ p, 0 < m R p * γ R p /
        Complex.normSq (algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z) := fun p =>
      div_pos (mul_pos (hm R p) (hγ R p)) (Complex.normSq_pos.2 (hL p))
    have hsum : 0 < ∑ p, m R p * γ R p /
        Complex.normSq (algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z) :=
      Finset.sum_pos (fun p _ => hpos p) Finset.univ_nonempty
    have : ∑ p, m R p * γ R p * z.im /
        Complex.normSq (algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z) =
        z.im * ∑ p, m R p * γ R p /
          Complex.normSq (algebraMap ℝ ℂ (γ R p) + (G.mult R p R : ℂ) * z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [this] at hi
    exact mul_ne_zero him hsum.ne' hi

/-- **The cleared pricing polynomial splits over `ℝ`**: all its roots are real, at a positive
charge and positive shares, when the rule has a production. On one rule, where the solved charge
is one of its roots (`isRoot_rulePricingPoly_chargedLfp_of_subsingleton`), every root of the
polynomial is real. -/
theorem splits_rulePricingPoly (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {R : V} : (G.rulePricingPoly γ m R).Splits := by
  have key : ∀ g : ℝ[X], Irreducible g → g ∣ G.rulePricingPoly γ m R → g.degree = 1 := by
    intro g hg hdvd
    have hdeg : (g.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [degree_map]
      intro h0
      exact hg.not_isUnit (isUnit_iff_degree_eq_zero.2 h0)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    have hgz : aeval z g = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
    obtain ⟨h, hh⟩ := hdvd
    have hNz : aeval z (G.rulePricingPoly γ m R) = 0 := by rw [hh, map_mul, hgz, zero_mul]
    have him := im_eq_zero_of_aeval_rulePricingPoly_eq_zero hγ hm hNz
    have hzre : z = algebraMap ℝ ℂ z.re := by
      apply Complex.ext <;> simp [him]
    rw [hzre, aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at hgz
    exact degree_eq_one_of_irreducible_of_root hg (by rwa [IsRoot, ← coe_aeval_eq_eval])
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (rulePricingPoly_ne_zero (m := m) hγ)
  rw [← hu]
  refine (Splits.multisetProd fun g hg => ?_).mul u.isUnit.splits
  exact Splits.of_degree_eq_one (key g (UniqueFactorizationMonoid.irreducible_of_factor g hg)
    (UniqueFactorizationMonoid.dvd_of_mem_factors hg))

/-- **On one rule every conjugate of the solved charge is real.** On a one-rule grammar, productive,
at a positive charge and positive unnormalised shares, both rational at `R`, every complex root of
the minimal polynomial over `ℚ` of the solved charge is real. -/
theorem im_eq_zero_of_aeval_minpoly_chargedLfp_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (R : V) (hγq : ∀ p, ∃ q : ℚ, γ R p = q) (hmq : ∀ p, ∃ q : ℚ, m R p = q)
    {z : ℂ} (hz : aeval z (minpoly ℚ (G.chargedLfp γ m R)) = 0) : z.im = 0 := by
  classical
  choose cγ hcγ using hγq
  choose cm hcm using hmq
  set Nq : ℚ[X] := C (G.n R : ℚ) * ∏ p, (C (cγ p) + C (G.mult R p R : ℚ) * X) -
    X * ∑ p, C (cm p) * ∏ q ∈ Finset.univ.erase p, (C (cγ q) + C (G.mult R q R : ℚ) * X)
    with hNq
  have hmap : Nq.map (algebraMap ℚ ℝ) = G.rulePricingPoly γ m R := by
    simp [hNq, rulePricingPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_prod,
      Polynomial.map_sum, hcγ, hcm]
  have hroot : aeval (G.chargedLfp γ m R) Nq = 0 := by
    rw [← aeval_map_algebraMap ℝ, hmap, coe_aeval_eq_eval]
    exact isRoot_rulePricingPoly_chargedLfp_of_subsingleton hγ hm hG R
  obtain ⟨h, hh⟩ := minpoly.dvd ℚ _ hroot
  have hzq : aeval z Nq = 0 := by rw [hh, map_mul, hz, zero_mul]
  refine im_eq_zero_of_aeval_rulePricingPoly_eq_zero hγ hm (R := R) ?_
  rw [← hmap, aeval_map_algebraMap]
  exact hzq

end Skeleton

end PricedGrammars
