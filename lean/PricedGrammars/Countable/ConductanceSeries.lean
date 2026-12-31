/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantMap
import Mathlib.Algebra.CharP.Defs
import PricedGrammars.Countable.MeanMatrixCauchySchwarz

/-!
# The conductance series

On a countable skeleton (any number of references in a production, a rule referred to several
times, rules that return, any number of productions at a rule), at a positive charge `γ` and
unnormalised shares `m`, the *conductance series* at a rule `R` is `Σ_k 1/c_k(R)`, with terms read
off the charges and the shares alone:
`c₀(R) = Σ_p m_p/γ(p)` and `c_{k+1}(R) = Σ_p m_p · sup_S c_k(S)/c_p(S)`, the supremum over the
rules `S` the production `p` refers to. A production counts through its most conductive reference
only, and a rule referred to `j` times by it counts `1/j`.

When the least fixed point `Γ̄` of the charged operator is a solved charge, every solved charge
`x'` satisfies, at every rule, `(1 − Γ̄(R)/x'(R))²·Σ_k 1/c_k(R) ≤ Γ̄(R)`. So where the conductance
series diverges, every solved charge equals `Γ̄` there: the solved charge is unique at that rule.
The bound comes from a Cauchy–Schwarz comparison of the powers of the secant map of the pair
`(Γ̄, x')` with those of the tangent maps at `Γ̄` and at `x'`.

## Main definitions

* `PricedGrammars.CountableSkeleton.conductanceTerm` — the term `c_k(R)` of the conductance series.
* `PricedGrammars.CountableSkeleton.conductanceSeries` — the series `Σ_k 1/c_k(R)` in `[0, ∞]`.

## Main results

* `PricedGrammars.CountableSkeleton.sq_one_sub_div_mul_conductanceSeries_le` — for a positive
  charge, unnormalised shares, the least fixed point a solved charge, and EVERY solved charge
  `x'`: `(1 − Γ̄(R)/x'(R))²·Σ_k 1/c_k(R) ≤ Γ̄(R)` at every rule.
* `PricedGrammars.CountableSkeleton.sq_one_sub_div_mul_inv_conductanceTerm_le` — the same at one
  term: `(1 − Γ̄(R)/x'(R))²·c_k(R)⁻¹ ≤ (J^k τ)(R)`, with `J` the solver Jacobian and `τ` the tangent
  constant at `Γ̄`.
* `PricedGrammars.CountableSkeleton.eq_chargedLfp_of_conductanceSeries_eq_top`,
  `PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_conductanceSeries_eq_top` — under the same
  hypotheses, where the conductance series diverges every solved charge equals the least fixed
  point, so any two solved charges agree there.
* `PricedGrammars.CountableSkeleton.tangentMap_pow_smul_le_conductanceTerm` — the powers of the
  tangent map at a solved charge `x'`, applied to `S ↦ x'(S)²·c₀(S)`, are at most `x'(R)²·c_k(R)`.
* `PricedGrammars.CountableSkeleton.two_mul_meanMatrix_pow_smul_le_add` — the Cauchy–Schwarz
  comparison of three mean-matrix powers with three different starting vectors;
  `PricedGrammars.CountableSkeleton.two_mul_meanMatrix_pow_smul_le` is its case of one vector.
* `PricedGrammars.CountableSkeleton.exists_secantRow_mul_eq_tangentRow`,
  `PricedGrammars.CountableSkeleton.two_mul_le_tangentConst_add_conductanceTerm_zero` — the
  production-by-production and rule-by-rule comparisons the Cauchy–Schwarz step is fed with.
* `ENNReal.two_mul_le_add_of_mul_le`, `ENNReal.sq_le_mul_of_forall_two_mul_le` — the inequality
  `2u ≤ t·v + t⁻¹·w` from a ratio, and the square form `a² ≤ e·b`, at finite `e` and `b`, from the
  form at every `t`.

## Modeling decisions

* Values are in `[0, ∞]`. A term `c_k(R)` may be `0` (its inverse is `∞`) or `∞` (its inverse is
  `0`); the series and the inequalities are stated with these conventions and hold as stated,
  so a rule with infinitely many productions, or with a divergent `Σ_p m_p/γ(p)`, is covered.
* The supremum in `c_{k+1}` runs over the rules with `c_p(S) ≠ 0`; a production with no reference
  contributes `0`.
* The charge is positive on every production (`CountableSkeleton.IsPositiveCharge`), the shares
  are finite and positive (`CountableSkeleton.IsUnnormalizedShares`). The least fixed point is the
  order-theoretic `CountableSkeleton.chargedLfp`; it is asked to be a solved charge (finite and
  positive at every rule), and nothing else is asked of the grammar: no rule floor, no bound on the
  share scale, no finiteness of the productions at a rule.

## Scope

* Nothing is said where the least fixed point is not a solved charge.
* The divergence of the conductance series is sufficient for uniqueness at a rule; its necessity
  is not claimed, and this module proves no statement in that direction.
* The partial-sum and bracket forms (a rate for the iterates from zero and from above), the
  readings at a charge floor or at a share scale, and any witness grammar are not treated here.
* The charge is asked positive on every production; the form with positivity on the productions
  reachable from a start is not stated here.

## Tags

conductance series, secant map, Cauchy–Schwarz inequality, uniqueness of the solved charge,
least fixed point, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-- If `u·ρ ≤ v` and `u·ρ⁻¹ ≤ w` at a finite positive `ρ`, then `2u ≤ t·v + t⁻¹·w` at every finite
positive `t`. -/
theorem two_mul_le_add_of_mul_le {u v w ρ t : ℝ≥0∞} (hρ0 : ρ ≠ 0) (hρt : ρ ≠ ⊤) (hv : u * ρ ≤ v)
    (hw : u * ρ⁻¹ ≤ w) (ht0 : t ≠ 0) (ht : t ≠ ⊤) : 2 * u ≤ t * v + t⁻¹ * w := by
  have hs := two_le_add_inv_self (mul_ne_zero ht0 hρ0) (mul_ne_top ht hρt)
  have hinv : (t * ρ)⁻¹ = t⁻¹ * ρ⁻¹ := ENNReal.mul_inv (Or.inl ht0) (Or.inl ht)
  calc 2 * u ≤ (t * ρ + (t * ρ)⁻¹) * u := by rw [mul_comm 2 u, mul_comm _ u]; gcongr
    _ = t * (u * ρ) + t⁻¹ * (u * ρ⁻¹) := by rw [hinv]; ring
    _ ≤ t * v + t⁻¹ * w := by gcongr

/-- **The square form, from the parametrised one.** If `2a ≤ t·e + t⁻¹·b` at every finite
positive `t`, with `e` and `b` finite, then `a² ≤ e·b`. -/
theorem sq_le_mul_of_forall_two_mul_le {a e b : ℝ≥0∞} (he : e ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ → 2 * a ≤ t * e + t⁻¹ * b) : a ^ 2 ≤ e * b := by
  rcases eq_or_ne a 0 with ha0 | ha0
  · simp [ha0]
  have hat : a ≠ ⊤ := by
    have h1 := h 1 one_ne_zero one_ne_top
    simp only [one_mul, inv_one] at h1
    have : 2 * a ≠ ⊤ := ne_top_of_le_ne_top (add_ne_top.mpr ⟨he, hb⟩) h1
    exact fun hc => this (by simp [hc])
  have two_a : 2 * a = a + a := two_mul a
  rcases eq_or_ne e 0 with he0 | he0
  · exfalso
    rcases eq_or_ne b 0 with hb0 | hb0
    · have h1 := h 1 one_ne_zero one_ne_top
      simp only [he0, hb0, mul_zero, add_zero, nonpos_iff_eq_zero, mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at h1
      exact ha0 h1
    · have h1 := h (b / a) (ENNReal.div_ne_zero.mpr ⟨hb0, hat⟩) (div_ne_top hb ha0)
      rw [he0, mul_zero, zero_add, ENNReal.inv_div (Or.inr hb) (Or.inr hb0),
        ENNReal.div_mul_cancel hb0 hb, two_a] at h1
      have h2 : a + a ≤ a + 0 := by simpa using h1
      exact ha0 (le_antisymm ((ENNReal.add_le_add_iff_left hat).mp h2) zero_le)
  · have h1 := h (a / e) (ENNReal.div_ne_zero.mpr ⟨ha0, he⟩) (div_ne_top hat he0)
    rw [ENNReal.div_mul_cancel he0 he, ENNReal.inv_div (Or.inr hat) (Or.inr ha0), two_a] at h1
    have h2 : a ≤ e / a * b := (ENNReal.add_le_add_iff_left hat).mp h1
    rw [sq]
    calc a * a ≤ e / a * b * a := by gcongr
      _ = e * b := by
        rw [mul_comm (e / a) b, mul_assoc, ENNReal.div_mul_cancel ha0 hat, mul_comm]

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **The terms of the conductance series**, in charges and shares alone:
`c₀(R) = Σ_p m_p/γ(p)` and `c_{k+1}(R) = Σ_p m_p · sup_S c_k(S)/c_p(S)`, the supremum over the
rules `S` that the production `p` refers to (`c_p(S) ≠ 0`). A production counts through its most
conductive reference only, a rule referred to `j` times by it counts `1/j`, and a production with no
reference contributes `0` to `c_{k+1}`. Values in `[0, ∞]`; every sum is a series, so a rule may
have infinitely many productions. -/
def conductanceTerm (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) : ℕ → V → ℝ≥0∞
  | 0 => fun R => ∑' p, m R p / (γ R p : ℝ≥0∞)
  | k + 1 => fun R => ∑' p, m R p *
      ⨆ (S : V) (_ : G.mult R p S ≠ 0), conductanceTerm G γ m k S / (G.mult R p S : ℝ≥0∞)

/-- **The conductance series** at a rule: `Σ_k 1/c_k(R)` in `[0, ∞]`, with `c_k` the terms
`conductanceTerm`. -/
def conductanceSeries (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' k, (G.conductanceTerm γ m k R)⁻¹

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The first term of the conductance series. -/
theorem conductanceTerm_zero (R : V) :
    G.conductanceTerm γ m 0 R = ∑' p, m R p / (γ R p : ℝ≥0∞) := rfl

/-- The recursion of the terms of the conductance series. -/
theorem conductanceTerm_succ (k : ℕ) (R : V) :
    G.conductanceTerm γ m (k + 1) R = ∑' p, m R p *
      ⨆ (S : V) (_ : G.mult R p S ≠ 0), G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞) :=
  rfl

/-- **Cauchy–Schwarz for the powers of mean matrices, with three starting vectors.** If at every
production the row `Qc` multiplied by a finite positive ratio is at most `Qa` and divided by it is
at most `Qb`, and the three vectors satisfy `2·f_c ≤ t·f_a + t⁻¹·f_b` at every rule and every finite
positive `t`, then `2·(M_c^n f_c) ≤ t·(M_a^n f_a) + t⁻¹·(M_b^n f_b)` at every rule, every power `n`
and every finite positive `t`. -/
theorem two_mul_meanMatrix_pow_smul_le_add (Qa Qb Qc : ∀ R, G.Production R → ℝ≥0∞)
    (hQ : ∀ R (p : G.Production R), ∃ ρ : ℝ≥0∞, ρ ≠ 0 ∧ ρ ≠ ⊤ ∧
      Qc R p * ρ ≤ Qa R p ∧ Qc R p * ρ⁻¹ ≤ Qb R p) (fa fb fc : V → ℝ≥0∞)
    (hf : ∀ (t : ℝ≥0∞), t ≠ 0 → t ≠ ⊤ → ∀ S, 2 * fc S ≤ t * fa S + t⁻¹ * fb S) (n : ℕ)
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ⊤) (R : V) :
    2 * (G.meanMatrix Qc ^ n • fc) R ≤
      t * (G.meanMatrix Qa ^ n • fa) R + t⁻¹ * (G.meanMatrix Qb ^ n • fb) R := by
  induction n generalizing t R with
  | zero =>
    simp only [pow_zero, one_smul]
    exact hf t ht0 ht R
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n fc).2, (NonnegKernel.pow_succ_smul _ n fa).2,
      (NonnegKernel.pow_succ_smul _ n fb).2]
    set g := G.meanMatrix Qc ^ n • fc
    set u := G.meanMatrix Qa ^ n • fa
    set v := G.meanMatrix Qb ^ n • fb
    simp only [NonnegKernel.smul_apply, meanMatrix_apply]
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun p => ?_
    obtain ⟨ρ, hρ0, hρt, ha, hb⟩ := hQ R p
    have hs0 : t * ρ ≠ 0 := mul_ne_zero ht0 hρ0
    have hst : t * ρ ≠ ⊤ := ENNReal.mul_ne_top ht hρt
    have hinv : (t * ρ)⁻¹ = t⁻¹ * ρ⁻¹ := ENNReal.mul_inv (Or.inl ht0) (Or.inl ht)
    have h := ih hs0 hst S
    calc 2 * (Qc R p * (G.mult R p S : ℝ≥0∞) * g S)
        = Qc R p * (G.mult R p S : ℝ≥0∞) * (2 * g S) := by ring
      _ ≤ Qc R p * (G.mult R p S : ℝ≥0∞) * (t * ρ * u S + (t * ρ)⁻¹ * v S) := by gcongr
      _ = t * (Qc R p * ρ * (G.mult R p S : ℝ≥0∞) * u S) +
            t⁻¹ * (Qc R p * ρ⁻¹ * (G.mult R p S : ℝ≥0∞) * v S) := by rw [hinv]; ring
      _ ≤ t * (Qa R p * (G.mult R p S : ℝ≥0∞) * u S) +
            t⁻¹ * (Qb R p * (G.mult R p S : ℝ≥0∞) * v S) := by gcongr

/-- **The secant row between the two tangent rows.** For two solved charges `x`, `x'`, at every
production the secant row of the pair times a finite positive ratio is the tangent row at `x`, and
divided by it is the tangent row at `x'`. Here `γ` is a positive charge. -/
theorem exists_secantRow_mul_eq_tangentRow (hγ : G.IsPositiveCharge γ) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (R : V) (p : G.Production R) :
    ∃ ρ : ℝ≥0∞, ρ ≠ 0 ∧ ρ ≠ ⊤ ∧
      G.secantRow γ m x x' R p * ρ =
        G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2) ∧
      G.secantRow γ m x x' R p * ρ⁻¹ =
        G.chargedPhiAtShares γ m x' R ^ 2 * (m R p / G.prodCharge γ x' p ^ 2) := by
  have ga0 : G.prodCharge γ x p ≠ 0 := (prodCharge_pos x (hγ R p)).ne'
  have gat : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hx.ne_top p
  have gb0 : G.prodCharge γ x' p ≠ 0 := (prodCharge_pos x' (hγ R p)).ne'
  have gbt : G.prodCharge γ x' p ≠ ⊤ := prodCharge_ne_top γ hx'.ne_top p
  set a := x R / G.prodCharge γ x p with ha
  set b := x' R / G.prodCharge γ x' p with hb
  have a0 : a ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(hx.pos R).ne', gat⟩
  have at' : a ≠ ⊤ := ENNReal.div_ne_top (hx.ne_top R) ga0
  have b0 : b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(hx'.pos R).ne', gbt⟩
  have bt : b ≠ ⊤ := ENNReal.div_ne_top (hx'.ne_top R) gb0
  refine ⟨a * b⁻¹, mul_ne_zero a0 (ENNReal.inv_ne_zero.mpr bt),
    ENNReal.mul_ne_top at' (ENNReal.inv_ne_top.mpr b0), ?_, ?_⟩
  · rw [congrFun hx.fixed R]
    have e : x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2) = m R p * a ^ 2 := by
      rw [ha]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
    rw [e]
    calc G.secantRow γ m x x' R p * (a * b⁻¹) = m R p * a ^ 2 * (b * b⁻¹) := by
          simp only [secantRow, ← ha, ← hb]; ring
      _ = m R p * a ^ 2 := by rw [ENNReal.mul_inv_cancel b0 bt, mul_one]
  · rw [congrFun hx'.fixed R]
    have e : x' R ^ 2 * (m R p / G.prodCharge γ x' p ^ 2) = m R p * b ^ 2 := by
      rw [hb]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
    rw [e, ENNReal.mul_inv (Or.inl a0) (Or.inl at'), inv_inv]
    calc G.secantRow γ m x x' R p * (a⁻¹ * b) = m R p * b ^ 2 * (a * a⁻¹) := by
          simp only [secantRow, ← ha, ← hb]; ring
      _ = m R p * b ^ 2 := by rw [ENNReal.mul_inv_cancel a0 at', mul_one]

/-- **The first step of the comparison.** For two solved charges `x`, `x'`, at every rule `S` and
every finite positive `t`: `2·x'(S) ≤ t·τ_x(S) + t⁻¹·x'(S)²·c₀(S)`, with `τ_x` the tangent constant
at `x` and `c₀` the first term of the conductance series. Here `γ` is a positive charge. -/
theorem two_mul_le_tangentConst_add_conductanceTerm_zero (hγ : G.IsPositiveCharge γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') (t : ℝ≥0∞) (ht0 : t ≠ 0) (ht : t ≠ ⊤) (S : V) :
    2 * x' S ≤ t * G.tangentConst γ m x S + t⁻¹ * (x' S ^ 2 * G.conductanceTerm γ m 0 S) := by
  have hsum : x' S = ∑' p, G.pricingOutput γ m x S p * x' S := by
    rw [ENNReal.tsum_mul_right, tsum_pricingOutput (hx.pos S) (hx.ne_top S)
      (congrFun hx.fixed S), one_mul]
  nth_rw 1 [hsum]
  rw [conductanceTerm_zero, tangentConst, chargePerNode_apply, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [congrFun hx.fixed S]
  have g0 : G.prodCharge γ x p ≠ 0 := (prodCharge_pos x (hγ S p)).ne'
  have gt : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hx.ne_top p
  have c0 : (γ S p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hγ S p).ne'
  have ct : (γ S p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have a0 : x S ≠ 0 := (hx.pos S).ne'
  have at' : x S ≠ ⊤ := hx.ne_top S
  have b0 : x' S ≠ 0 := (hx'.pos S).ne'
  have bt : x' S ≠ ⊤ := hx'.ne_top S
  set g := G.prodCharge γ x p
  set c := (γ S p : ℝ≥0∞)
  set a := x S
  set b := x' S
  have hρ0 : a * c * g⁻¹ * b⁻¹ ≠ 0 := by
    simp [a0, c0, gt, bt]
  have hρt : a * c * g⁻¹ * b⁻¹ ≠ ⊤ := by
    simp [at', ct, g0, b0, ENNReal.mul_eq_top]
  refine ENNReal.two_mul_le_add_of_mul_le hρ0 hρt (le_of_eq ?_) (le_of_eq ?_) ht0 ht
  · rw [pricingOutput_apply]
    calc m S p * a / g * b * (a * c * g⁻¹ * b⁻¹)
        = m S p * a ^ 2 * c * (g⁻¹) ^ 2 * (b * b⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = a ^ 2 * (m S p / g ^ 2) * c := by
          rw [ENNReal.mul_inv_cancel b0 bt, mul_one, div_eq_mul_inv, ENNReal.inv_pow]; ring
  · have h1 : a⁻¹ * c⁻¹ * g * b * (a * c * g⁻¹ * b⁻¹) = 1 := by
      calc a⁻¹ * c⁻¹ * g * b * (a * c * g⁻¹ * b⁻¹)
          = (a⁻¹ * a) * (c⁻¹ * c) * (g * g⁻¹) * (b * b⁻¹) := by ring
        _ = 1 := by
          rw [ENNReal.inv_mul_cancel a0 at', ENNReal.inv_mul_cancel c0 ct,
            ENNReal.mul_inv_cancel g0 gt, ENNReal.mul_inv_cancel b0 bt]
          ring
    rw [pricingOutput_apply, ← ENNReal.eq_inv_of_mul_eq_one_left h1]
    calc m S p * a / g * b * (a⁻¹ * c⁻¹ * g * b)
        = m S p * b ^ 2 * c⁻¹ * (a * a⁻¹) * (g * g⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = b ^ 2 * (m S p / c) := by
          rw [ENNReal.mul_inv_cancel a0 at', ENNReal.mul_inv_cancel g0 gt, div_eq_mul_inv]; ring

/-- **The tangent map at a solved charge is bounded by the conductance series.** For a solved charge
`x'`, the powers of the tangent map at `x'` applied to `S ↦ x'(S)²·c₀(S)` are at most
`x'(R)²·c_k(R)` at every rule: the fractions `x'(S)/γ_{x'}(p)` of the references of a production sum
to at most one, so the largest value is taken at the most conductive reference. Here `γ` is a
positive charge. -/
theorem tangentMap_pow_smul_le_conductanceTerm (hγ : G.IsPositiveCharge γ) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') (k : ℕ) (R : V) :
    (G.tangentMap γ m x' ^ k • fun S => x' S ^ 2 * G.conductanceTerm γ m 0 S) R ≤
      x' R ^ 2 * G.conductanceTerm γ m k R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [(NonnegKernel.pow_succ_smul _ k _).2, NonnegKernel.smul_apply]
    calc ∑' S, G.tangentMap γ m x' R S *
          (G.tangentMap γ m x' ^ k • fun S => x' S ^ 2 * G.conductanceTerm γ m 0 S) S
        ≤ ∑' S, G.tangentMap γ m x' R S * (x' S ^ 2 * G.conductanceTerm γ m k S) := by
          gcongr with S; exact ih S
      _ = ∑' p, G.chargedPhiAtShares γ m x' R ^ 2 * (m R p / G.prodCharge γ x' p ^ 2) *
            ∑' S, (G.mult R p S : ℝ≥0∞) * (x' S ^ 2 * G.conductanceTerm γ m k S) := by
          simp only [tangentMap_apply]
          simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun p => tsum_congr fun S => ?_
          ring
      _ ≤ ∑' p, x' R ^ 2 * (m R p * ⨆ (S : V) (_ : G.mult R p S ≠ 0),
            G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          rw [congrFun hx'.fixed R]
          set g := G.prodCharge γ x' p
          set μ := ⨆ (S : V) (_ : G.mult R p S ≠ 0),
            G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)
          have g0 : g ≠ 0 := (prodCharge_pos x' (hγ R p)).ne'
          have gt : g ≠ ⊤ := prodCharge_ne_top γ hx'.ne_top p
          have hsumS : ∑' S, (G.mult R p S : ℝ≥0∞) * x' S ≤ g := by
            simp only [g, prodCharge_eq_tsum]; exact le_add_self
          have hterm : ∀ S, (G.mult R p S : ℝ≥0∞) * (x' S ^ 2 * G.conductanceTerm γ m k S) ≤
              (G.mult R p S : ℝ≥0∞) * x' S * (g * μ) := by
            intro S
            rcases eq_or_ne (G.mult R p S) 0 with h0 | h0
            · simp [h0]
            have c0 : (G.mult R p S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr h0
            have ct : (G.mult R p S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            have h1 : (G.mult R p S : ℝ≥0∞) * x' S ≤ g :=
              (ENNReal.le_tsum S).trans hsumS
            have h2 : G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞) ≤ μ :=
              le_iSup₂ (f := fun (S : V) (_ : G.mult R p S ≠ 0) =>
                G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞)) S h0
            calc (G.mult R p S : ℝ≥0∞) * (x' S ^ 2 * G.conductanceTerm γ m k S)
                = (G.mult R p S : ℝ≥0∞) * x' S * ((G.mult R p S : ℝ≥0∞) * x' S *
                    (G.conductanceTerm γ m k S / (G.mult R p S : ℝ≥0∞))) := by
                  rw [div_eq_mul_inv]
                  calc (G.mult R p S : ℝ≥0∞) * (x' S ^ 2 * G.conductanceTerm γ m k S)
                      = (G.mult R p S : ℝ≥0∞) * x' S * (x' S * G.conductanceTerm γ m k S) *
                          ((G.mult R p S : ℝ≥0∞) * (G.mult R p S : ℝ≥0∞)⁻¹) := by
                        rw [ENNReal.mul_inv_cancel c0 ct]; ring
                    _ = _ := by ring
              _ ≤ (G.mult R p S : ℝ≥0∞) * x' S * (g * μ) := by gcongr
          calc x' R ^ 2 * (m R p / g ^ 2) *
                ∑' S, (G.mult R p S : ℝ≥0∞) * (x' S ^ 2 * G.conductanceTerm γ m k S)
              ≤ x' R ^ 2 * (m R p / g ^ 2) * ((∑' S, (G.mult R p S : ℝ≥0∞) * x' S) * (g * μ)) := by
                rw [← ENNReal.tsum_mul_right]
                exact mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _
            _ ≤ x' R ^ 2 * (m R p / g ^ 2) * (g * (g * μ)) := by gcongr
            _ = x' R ^ 2 * (m R p * μ) * (g ^ 2 * (g ^ 2)⁻¹) := by
                rw [div_eq_mul_inv]; ring
            _ = x' R ^ 2 * (m R p * μ) := by
                rw [ENNReal.mul_inv_cancel (pow_ne_zero 2 g0) (ENNReal.pow_ne_top gt), mul_one]
      _ = x' R ^ 2 * G.conductanceTerm γ m (k + 1) R := by
          rw [conductanceTerm_succ, ENNReal.tsum_mul_left]

/-- **The comparison at one term of the conductance series.** If the least fixed point `Γ̄` is a
solved charge and `x'` is any solved charge, then at every rule `R` and every `k`, `(1 −
Γ̄(R)/x'(R))²·c_k(R)⁻¹ ≤ (J^k τ)(R)`, with `J` the solver Jacobian, `τ` the tangent constant at `Γ̄`
and `c_k` the terms of the conductance series. Here `γ` is a positive charge and `m` unnormalised
shares. -/
theorem sq_one_sub_div_mul_inv_conductanceTerm_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (k : ℕ) (R : V) :
    (1 - G.chargedLfp γ m R / x' R) ^ 2 * (G.conductanceTerm γ m k R)⁻¹ ≤
      (G.solverJacobian γ m ^ k • G.tangentConst γ m (G.chargedLfp γ m)) R := by
  set Γ := G.chargedLfp γ m with hΓdef
  set fb : V → ℝ≥0∞ := fun S => x' S ^ 2 * G.conductanceTerm γ m 0 S
  set E := (G.solverJacobian γ m ^ k • G.tangentConst γ m Γ) R
  set A := (G.secantMap γ m Γ x' ^ k • x') R
  set η := 1 - Γ R / x' R
  have hCS : ∀ t : ℝ≥0∞, t ≠ 0 → t ≠ ⊤ →
      2 * A ≤ t * E + t⁻¹ * (G.tangentMap γ m x' ^ k • fb) R := fun t ht0 ht =>
    two_mul_meanMatrix_pow_smul_le_add
      (fun R p => G.chargedPhiAtShares γ m Γ R ^ 2 * (m R p / G.prodCharge γ Γ p ^ 2))
      (fun R p => G.chargedPhiAtShares γ m x' R ^ 2 * (m R p / G.prodCharge γ x' p ^ 2))
      (G.secantRow γ m Γ x')
      (fun R p =>
        let ⟨ρ, h0, ht, h, h'⟩ := exists_secantRow_mul_eq_tangentRow hγ hΓ hx' R p
        ⟨ρ, h0, ht, h.le, h'.le⟩)
      (G.tangentConst γ m Γ) fb x'
      (fun t ht0 ht S => two_mul_le_tangentConst_add_conductanceTerm_zero hγ hΓ hx' t ht0 ht S)
      k ht0 ht R
  rcases eq_or_ne (G.conductanceTerm γ m k R) ⊤ with hct | hct
  · simp [hct]
  have hEΓ : E ≤ Γ R := by
    have h := congrFun (chargedLfp_eq_potential_solverJacobian hm hΓ.ne_top) R
    rw [← hΓdef] at h
    rw [h, NonnegKernel.potential_apply]
    exact ENNReal.le_tsum (f := fun n => (G.solverJacobian γ m ^ n • G.tangentConst γ m Γ) R) k
  have hE : E ≠ ⊤ := ne_top_of_le_ne_top (hΓ.ne_top R) hEΓ
  have X0 : x' R ≠ 0 := (hx'.pos R).ne'
  have Xt : x' R ≠ ⊤ := hx'.ne_top R
  have hB : x' R ^ 2 * G.conductanceTerm γ m k R ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top Xt) hct
  have hA2 : A ^ 2 ≤ E * (x' R ^ 2 * G.conductanceTerm γ m k R) :=
    ENNReal.sq_le_mul_of_forall_two_mul_le hE hB fun t ht0 ht =>
      (hCS t ht0 ht).trans (by gcongr; exact tangentMap_pow_smul_le_conductanceTerm hγ hx' k R)
  have hη : x' R * η ≤ A := by
    have h1 : x' R * η = x' R - Γ R := by
      rw [ENNReal.mul_sub (fun _ _ => Xt), mul_one, ENNReal.mul_div_cancel X0 Xt]
    rw [h1, tsub_le_iff_left]
    exact le_chargedLfp_add_secantMap_pow_smul hγ hm hΓ hx' k R
  have h2 : x' R ^ 2 * η ^ 2 ≤ x' R ^ 2 * (E * G.conductanceTerm γ m k R) := by
    calc x' R ^ 2 * η ^ 2 = (x' R * η) ^ 2 := by ring
      _ ≤ A ^ 2 := by gcongr
      _ ≤ E * (x' R ^ 2 * G.conductanceTerm γ m k R) := hA2
      _ = x' R ^ 2 * (E * G.conductanceTerm γ m k R) := by ring
  have h3 : η ^ 2 ≤ E * G.conductanceTerm γ m k R :=
    (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 X0) (ENNReal.pow_ne_top Xt)).mp h2
  rcases eq_or_ne (G.conductanceTerm γ m k R) 0 with hc0 | hc0
  · rw [hc0, mul_zero, nonpos_iff_eq_zero] at h3
    simp [h3]
  · exact ENNReal.div_le_of_le_mul h3

/-- **The conductance series bounds the relative gap.** If the least fixed point `Γ̄` is a solved
charge, then for EVERY solved charge `x'` and every rule `R`, `(1 − Γ̄(R)/x'(R))²·Σ_k 1/c_k(R) ≤
Γ̄(R)`, with `c_k` the terms of the conductance series, read off the charges and the shares alone.
The inequality is exact in `[0, ∞]`. Here `γ` is a positive charge and `m` is a vector of
unnormalised shares. -/
theorem sq_one_sub_div_mul_conductanceSeries_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (R : V) :
    (1 - G.chargedLfp γ m R / x' R) ^ 2 * G.conductanceSeries γ m R ≤ G.chargedLfp γ m R := by
  have h := congrFun (chargedLfp_eq_potential_solverJacobian hm hΓ.ne_top) R
  calc (1 - G.chargedLfp γ m R / x' R) ^ 2 * G.conductanceSeries γ m R
      = ∑' k, (1 - G.chargedLfp γ m R / x' R) ^ 2 * (G.conductanceTerm γ m k R)⁻¹ := by
        rw [conductanceSeries, ENNReal.tsum_mul_left]
    _ ≤ ∑' k, (G.solverJacobian γ m ^ k • G.tangentConst γ m (G.chargedLfp γ m)) R :=
        ENNReal.tsum_le_tsum fun k => sq_one_sub_div_mul_inv_conductanceTerm_le hγ hm hΓ hx' k R
    _ = G.chargedLfp γ m R := by rw [← NonnegKernel.potential_apply, ← h]

/-- **A divergent conductance series gives the least fixed point.** If the least fixed point `Γ̄` is
a solved charge and the conductance series diverges at a rule `R`, every solved charge takes the
value `Γ̄(R)` at `R`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem eq_chargedLfp_of_conductanceSeries_eq_top (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {R : V}
    (hR : G.conductanceSeries γ m R = ⊤) {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') :
    x' R = G.chargedLfp γ m R := by
  have h := sq_one_sub_div_mul_conductanceSeries_le hγ hm hΓ hx' R
  rw [hR] at h
  have h0 : (1 - G.chargedLfp γ m R / x' R) ^ 2 = 0 := by
    by_contra hne
    rw [ENNReal.mul_top hne, top_le_iff] at h
    exact hΓ.ne_top R h
  have h1 : 1 ≤ G.chargedLfp γ m R / x' R :=
    tsub_eq_zero_iff_le.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
  have hle : x' R ≤ G.chargedLfp γ m R := by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (hx'.pos R).ne') (Or.inl (hx'.ne_top R)), one_mul]
      at h1
  exact le_antisymm hle (OrderHom.lfp_le_fixed _ hx'.fixed R)

/-- **Uniqueness at a rule where the conductance series diverges.** If the least fixed point is a
solved charge and the conductance series diverges at `R`, any two solved charges agree at `R`. Here
`γ` is a positive charge and `m` unnormalised shares. -/
theorem IsSolvedCharge.eq_of_conductanceSeries_eq_top (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {R : V}
    (hR : G.conductanceSeries γ m R = ⊤) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') : x R = x' R :=
  (eq_chargedLfp_of_conductanceSeries_eq_top hγ hm hΓ hR hx).trans
    (eq_chargedLfp_of_conductanceSeries_eq_top hγ hm hΓ hR hx').symm

end CountableSkeleton

end PricedGrammars
