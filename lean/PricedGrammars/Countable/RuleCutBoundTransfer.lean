/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The bound `e^{θ − 1}` carried to the partner of a solved charge across the rule cut

On a countable skeleton, at a charge `γ` and shares `m`, a kept set `A(R)` at every rule cuts the
productions outside it (`CountableSkeleton.keptShares`). At a vector `x` write
`c_x(R) = Σ_{p ∉ A(R)} P_x(p|R)` for the pricing output, at the full shares, of the cut productions.
A finite bound `θ = e^σ` of `1/(1 − c_x)` dying along references, read at a solved charge `x` of the
grammar (`CountableSkeleton.IsUpperCutOutputBound`), gives a solved charge `y` of the cut grammar
with `x ≤ y ≤ θ·x`; at unnormalised shares a finite bound of `1 + c_y` dying along references, read
at a solved charge `y` of the cut grammar (`CountableSkeleton.IsLowerCutOutputBound`), gives a
solved charge `x` of the grammar with `x ≤ y ≤ θ·x`.

This module shows that each bound carries over to the partner, with the bound `e^{θ − 1}` in place
of `θ`: in the exponent, `σ' = e^σ − 1`. Since `e^{θ − 1} → 1` wherever `θ → 1`, at a positive
charge and unnormalised shares the class of solved charges of the grammar carrying an upper bound
tending to one and the class of solved charges of the cut grammar carrying a lower bound tending to
one are paired one to one by agreement at infinity, and the two maps of the pairing are inverse to
each other on them.

## Main results

* `CountableSkeleton.tsum_indicator_pricingOutput_le_mul` — for `x ≤ y` and `y(R) ≤ θ(R)·x(R)`:
  `c_y(R) ≤ θ(R)·c_x(R)` (any charge, any shares).
* `CountableSkeleton.isLowerCutOutputBound_of_isUpperCutOutputBound` — if `x ≤ y ≤ θ·x` with `θ`
  finite and `θ` a bound of `1/(1 − c_x)` dying along references, then `e^{θ − 1}` is a bound of
  `1 + c_y` dying along references. No solved charge is needed.
* `CountableSkeleton.isUpperCutOutputBound_of_isLowerCutOutputBound` — the converse transfer: if
  `x` is a solved charge of the grammar, `y` one of the cut grammar, `x ≤ y ≤ θ·x` with `θ` finite
  and a bound of `1 + c_y` dying along references, then `e^{θ − 1}` is a bound of `1/(1 − c_x)`
  dying along references.
* `CountableSkeleton.tendsto_ofReal_exp_toReal_sub_one` — `e^{θ − 1} → 1` along the rules
  wherever `θ → 1`.
* `CountableSkeleton.existsUnique_isSolvedCharge_keptShares_isLowerCutOutputBound` — at a positive
  charge and unnormalised shares, the partner in the cut grammar of a solved charge `x` with a
  finite upper bound `θ → 1` carries the lower bound `e^{θ − 1} → 1`, and `x` is the only solved
  charge of the grammar agreeing with it at infinity.
* `CountableSkeleton.existsUnique_isSolvedCharge_isUpperCutOutputBound` — the mirror: the partner in
  the grammar of a solved charge `y` of the cut grammar with a finite lower bound `θ → 1` carries
  the upper bound `e^{θ − 1} → 1`, and `y` is the only solved charge of the cut grammar agreeing
  with it at infinity.

## Modeling decisions

* The two bounds are those of `PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence`, read
  at the vector named in them, multiplicatively in `[0, ∞]`. The carried bound is
  `fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1))`, written out at each use; at a finite `θ`
  it is `e^{θ − 1}`.
* The transfer from the upper bound uses only `x ≤ y ≤ θ·x`, by `c_y ≤ θ·c_x`; the transfer from
  the lower bound uses that `x` and `y` are solved charges of their grammars (the pricing output
  at a solved charge sums to one).

## Scope

* That the bound `θ` itself carries over is not claimed: the carried bound is `e^{θ − 1}`.
* The hypotheses are on a solved charge in hand; no criterion on the grammar is given for either
  bound.

## Tags

countable skeleton, rule cut, kept shares, pricing output, solved charge, agree at infinity
-/

@[expose] public section

open scoped ENNReal NNReal
open Filter Topology

namespace ENNReal

/-- For a finite `a`, `1 + a ≤ e^a`. -/
theorem one_add_le_ofReal_exp_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    1 + a ≤ ENNReal.ofReal (Real.exp a.toReal) := by
  calc 1 + a = ENNReal.ofReal (1 + a.toReal) := by
        rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal ha]
    _ ≤ ENNReal.ofReal (Real.exp a.toReal) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp a.toReal])

/-- The product of the exponentials of two reals, read in `[0, ∞]`. -/
theorem ofReal_exp_mul_ofReal_exp (a b : ℝ) :
    ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos a).le, Real.exp_add]

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The cut productions' output against the ratio of the vectors**: if `x ≤ y` and
`y(R) ≤ θ(R)·x(R)`, then `c_y(R) ≤ θ(R)·c_x(R)`, where `c` is the pricing output at the full shares
of the productions outside `A(R)`. -/
theorem tsum_indicator_pricingOutput_le_mul (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) {x y : V → ℝ≥0∞}
    {θ : ℝ≥0∞} {R : V} (hxy : x ≤ y) (hyR : y R ≤ θ * x R) :
    ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p ≤
      θ * ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  by_cases hp : p ∈ (A R)ᶜ
  · simp only [Set.indicator_of_mem hp, pricingOutput_apply]
    calc m R p * y R / G.prodCharge γ y p ≤ m R p * (θ * x R) / G.prodCharge γ x p :=
          ENNReal.div_le_div (mul_le_mul' le_rfl hyR) (prodCharge_mono γ hxy p)
      _ = θ * (m R p * x R / G.prodCharge γ x p) := by
          simp only [div_eq_mul_inv]; ring
  · simp [Set.indicator_of_notMem hp]

/-- **The upper bound carries over to the lower bound**: if `x ≤ y`, `y(R) ≤ θ(R)·x(R)` at every
rule, `θ` is finite and `θ` is a bound of `1/(1 − c_x)` dying along references, then `e^{θ − 1}`
is a bound of `1 + c_y` dying along references. -/
theorem isLowerCutOutputBound_of_isUpperCutOutputBound {A : ∀ R, Set (G.Production R)}
    {x y θ : V → ℝ≥0∞} (hxy : x ≤ y) (hyθ : ∀ R, y R ≤ θ R * x R) (hθt : ∀ R, θ R ≠ ⊤)
    (h : G.IsUpperCutOutputBound γ m A x θ) :
    G.IsLowerCutOutputBound γ m A y fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1)) := by
  intro R
  have hd := tsum_indicator_pricingOutput_le_mul γ m A hxy (hyθ R)
  set c := ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p
  set d := ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p
  have hc1 : c < 1 := by
    by_contra hc1
    have h1 := (h R).1
    rw [tsub_eq_zero_of_le (not_lt.1 hc1), mul_zero] at h1
    exact absurd h1 (by simp)
  have hct : c ≠ ⊤ := ne_top_of_lt hc1
  have h1ct : 1 - c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hsub : (1 - c).toReal = 1 - c.toReal := by
    rw [ENNReal.toReal_sub_of_le hc1.le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hreal : ∀ a : ℝ≥0∞, a ≤ θ R * (1 - c) → a.toReal ≤ (θ R).toReal * (1 - c.toReal) :=
    fun a ha ↦ by
      rw [← hsub, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hθt R) h1ct) ha
  have h1 := hreal 1 (h R).1
  rw [ENNReal.toReal_one] at h1
  have hθc : θ R * c ≠ ⊤ := ENNReal.mul_ne_top (hθt R) hct
  have hθcr : (θ R * c).toReal = (θ R).toReal * c.toReal := ENNReal.toReal_mul
  have hbound : 1 + d ≤ ENNReal.ofReal (Real.exp (θ R * c).toReal) :=
    (add_le_add_right hd 1).trans (ENNReal.one_add_le_ofReal_exp_toReal hθc)
  refine ⟨hbound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)), fun S hS ↦ ?_⟩
  · rw [hθcr]; rw [mul_sub, mul_one] at h1; linarith
  · have hs := hreal _ ((h R).2 S hS)
    calc (1 + d) * ENNReal.ofReal (Real.exp ((θ S).toReal - 1))
        ≤ ENNReal.ofReal (Real.exp (θ R * c).toReal) *
            ENNReal.ofReal (Real.exp ((θ S).toReal - 1)) := mul_le_mul' hbound le_rfl
      _ = ENNReal.ofReal (Real.exp ((θ R * c).toReal + ((θ S).toReal - 1))) :=
          ENNReal.ofReal_exp_mul_ofReal_exp _ _
      _ ≤ ENNReal.ofReal (Real.exp ((θ R).toReal - 1)) := by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [hθcr]; rw [mul_sub, mul_one] at hs; linarith

/-- If `y ≤ B·x` at every rule a production refers to, and `1 ≤ B`, then the charge through the
production at `y` is at most `B` times the charge through it at `x`. -/
theorem prodCharge_le_mul_prodCharge (γ : ∀ R, G.Production R → ℝ≥0) {x y : V → ℝ≥0∞}
    {B : ℝ≥0∞} (hB : 1 ≤ B) {R : V} {p : G.Production R}
    (h : ∀ S, G.mult R p S ≠ 0 → y S ≤ B * x S) :
    G.prodCharge γ y p ≤ B * G.prodCharge γ x p := by
  unfold prodCharge
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun S hS ↦ ?_)
  · calc (γ R p : ℝ≥0∞) = 1 * γ R p := (one_mul _).symm
      _ ≤ B * γ R p := mul_le_mul' hB le_rfl
  · calc (G.mult R p S : ℝ≥0∞) * y S ≤ G.mult R p S * (B * x S) :=
          mul_le_mul' le_rfl (h S (Finsupp.mem_support_iff.mp hS))
      _ = B * (G.mult R p S * x S) := mul_left_comm _ _ _

/-- **The lower bound carries over to the upper bound**: let `x` be a solved charge of the grammar
and `y` one of the cut grammar with `x ≤ y` and `y(R) ≤ θ(R)·x(R)` at every rule, `θ` finite and a
bound of `1 + c_y` dying along references. Then `e^{θ − 1}` is a bound of `1/(1 − c_x)` dying along
references. -/
theorem isUpperCutOutputBound_of_isLowerCutOutputBound {A : ∀ R, Set (G.Production R)}
    {x y θ : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hxy : x ≤ y) (hyθ : ∀ R, y R ≤ θ R * x R)
    (hθt : ∀ R, θ R ≠ ⊤) (h : G.IsLowerCutOutputBound γ m A y θ) :
    G.IsUpperCutOutputBound γ m A x fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1)) := by
  intro R
  set c := ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p
  set d := ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p
  set k := ∑' p, G.pricingOutput γ (G.keptShares m A) x R p
  have hy0 := (hy.pos R).ne'
  have hyt := hy.ne_top R
  have hkc : k + c = 1 := by
    rw [← tsum_pricingOutput_eq_keptShares_add γ m A x R]
    exact tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  have hky : ∑' p, G.pricingOutput γ (G.keptShares m A) y R p = 1 :=
    tsum_pricingOutput (hy.pos R) hyt (congrFun hy.fixed R)
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hkc ▸ le_add_self)
  have hk : 1 - c = k := (ENNReal.eq_sub_of_add_eq hct hkc).symm
  have hdt : 1 + d ≠ ⊤ := ne_top_of_le_ne_top (hθt R) (h R).1
  have hd0 : 1 + d ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  set B := θ R / (1 + d)
  have hBd : B * (1 + d) = θ R := ENNReal.div_mul_cancel hd0 hdt
  have hB1 : 1 ≤ B :=
    (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)).2 (by rw [one_mul]; exact (h R).1)
  have hBt : B ≠ ⊤ := ENNReal.div_ne_top (hθt R) hd0
  have hB0 : B ≠ 0 := (zero_lt_one.trans_le hB1).ne'
  have hθS : ∀ S, G.Refs R S → θ S ≤ B := fun S hS ↦
    (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)).2 (by rw [mul_comm]; exact (h R).2 S hS)
  -- the cut productions: `c·y(R) ≤ B·d·x(R)`
  have hcy : c * y R ≤ B * d * x R := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p ↦ ?_
    by_cases hp : p ∈ (A R)ᶜ
    · simp only [Set.indicator_of_mem hp, pricingOutput_apply]
      have hpc : G.prodCharge γ y p ≤ B * G.prodCharge γ x p :=
        prodCharge_le_mul_prodCharge γ hB1 fun S hS ↦
          (hyθ S).trans (mul_le_mul' (hθS S ⟨p, hS⟩) le_rfl)
      have hinv : (G.prodCharge γ x p)⁻¹ ≤ B * (G.prodCharge γ y p)⁻¹ := by
        calc (G.prodCharge γ x p)⁻¹ = B * (B * G.prodCharge γ x p)⁻¹ := by
              rw [ENNReal.mul_inv (Or.inl hB0) (Or.inl hBt), ← mul_assoc,
                ENNReal.mul_inv_cancel hB0 hBt, one_mul]
          _ ≤ B * (G.prodCharge γ y p)⁻¹ := mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hpc)
      simp only [div_eq_mul_inv]
      calc m R p * x R * (G.prodCharge γ x p)⁻¹ * y R
          ≤ m R p * x R * (B * (G.prodCharge γ y p)⁻¹) * y R := by gcongr
        _ = B * (m R p * y R * (G.prodCharge γ y p)⁻¹) * x R := by ring
    · simp [Set.indicator_of_notMem hp]
  -- the kept productions: `x(R) ≤ k·y(R)`
  have hxk : x R ≤ k * y R := by
    calc x R = (∑' p, G.pricingOutput γ (G.keptShares m A) y R p) * x R := by rw [hky, one_mul]
      _ = ∑' p, G.pricingOutput γ (G.keptShares m A) y R p * x R := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' p, G.pricingOutput γ (G.keptShares m A) x R p * y R := by
          refine ENNReal.tsum_le_tsum fun p ↦ ?_
          simp only [pricingOutput_keptShares]
          by_cases hp : p ∈ A R
          · simp only [Set.indicator_of_mem hp, pricingOutput_apply, div_eq_mul_inv]
            calc m R p * y R * (G.prodCharge γ y p)⁻¹ * x R
                ≤ m R p * y R * (G.prodCharge γ x p)⁻¹ * x R := by
                  gcongr; exact prodCharge_mono γ hxy p
              _ = m R p * x R * (G.prodCharge γ x p)⁻¹ * y R := by ring
          · simp [Set.indicator_of_notMem hp]
      _ = k * y R := ENNReal.tsum_mul_right
  have hck : c ≤ B * d * k := by
    refine (ENNReal.mul_le_mul_iff_left hy0 hyt).1 ?_
    calc c * y R ≤ B * d * x R := hcy
      _ ≤ B * d * (k * y R) := mul_le_mul' le_rfl hxk
      _ = B * d * k * y R := by ring
  have hBdt : B * d ≠ ⊤ := ENNReal.mul_ne_top hBt (ne_top_of_le_ne_top hdt le_add_self)
  have hBr : 1 ≤ B.toReal := by
    simpa using ENNReal.toReal_mono hBt hB1
  have hsum : B.toReal + (B * d).toReal = (θ R).toReal := by
    rw [← ENNReal.toReal_add hBt hBdt, ← hBd, mul_add, mul_one]
  have h1k : 1 ≤ ENNReal.ofReal (Real.exp (B * d).toReal) * k := by
    calc (1 : ℝ≥0∞) = k + c := hkc.symm
      _ ≤ k + B * d * k := add_le_add_right hck _
      _ = (1 + B * d) * k := by ring
      _ ≤ ENNReal.ofReal (Real.exp (B * d).toReal) * k :=
          mul_le_mul' (ENNReal.one_add_le_ofReal_exp_toReal hBdt) le_rfl
  rw [hk]
  refine ⟨h1k.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
    le_rfl), fun S hS ↦ ?_⟩
  have hs : (θ S).toReal ≤ B.toReal := ENNReal.toReal_mono hBt (hθS S hS)
  calc ENNReal.ofReal (Real.exp ((θ S).toReal - 1))
      = ENNReal.ofReal (Real.exp ((θ S).toReal - 1)) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (Real.exp ((θ S).toReal - 1)) *
          (ENNReal.ofReal (Real.exp (B * d).toReal) * k) := mul_le_mul' le_rfl h1k
    _ = ENNReal.ofReal (Real.exp ((θ S).toReal - 1 + (B * d).toReal)) * k := by
          rw [← mul_assoc, ENNReal.ofReal_exp_mul_ofReal_exp]
    _ ≤ ENNReal.ofReal (Real.exp ((θ R).toReal - 1)) * k :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) le_rfl

/-- `e^{θ − 1} → 1` along the rules wherever `θ → 1`. -/
theorem tendsto_ofReal_exp_toReal_sub_one {θ : V → ℝ≥0∞}
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    Tendsto (fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1))) Filter.cofinite (𝓝 1) := by
  have h1 : Tendsto (fun R ↦ (θ R).toReal) Filter.cofinite (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hθ
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (h1.sub_const 1))
  simpa [Function.comp_def] using h2

/-- **The partner of the upper class lies in the lower class**: at a positive charge and
unnormalised shares, let `x` be a solved charge of the grammar and `θ`, finite and tending to one
along the rules, a bound of `1/(1 − c_x)` dying along references. Its partner `y` in the cut grammar
(the one solved charge of the cut grammar agreeing with `x` at infinity,
`CountableSkeleton.existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound`) carries the
bound `e^{θ − 1}` of `1 + c_y`, finite, dying along references and tending to one; and `x` is the
only solved charge of the grammar agreeing with `y` at infinity. -/
theorem existsUnique_isSolvedCharge_keptShares_isLowerCutOutputBound
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Set (G.Production R)} {x θ : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hθt : ∀ R, θ R ≠ ⊤) (h : G.IsUpperCutOutputBound γ m A x θ)
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    ∃ y, (G.IsSolvedCharge γ (G.keptShares m A) y ∧ AgreeAtInfinity y x ∧ x ≤ y ∧
        (∀ R, y R ≤ θ R * x R) ∧
        G.IsLowerCutOutputBound γ m A y (fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1))) ∧
        Tendsto (fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1))) Filter.cofinite (𝓝 1)) ∧
      ∀ x', G.IsSolvedCharge γ m x' → AgreeAtInfinity x' y → x' = x := by
  obtain ⟨y, ⟨hy, hag, hxy, hyθ⟩, -⟩ :=
    existsUnique_isSolvedCharge_keptShares_of_isUpperCutOutputBound hγ hm hx hθt h hθ
  exact ⟨y, ⟨hy, hag, hxy, hyθ, isLowerCutOutputBound_of_isUpperCutOutputBound hxy hyθ hθt h,
    tendsto_ofReal_exp_toReal_sub_one hθ⟩, fun x' hx' h' ↦
    hx'.eq_of_agreeAtInfinity_of_share (exists_share_of_isPositiveCharge hγ hm) hx (h'.trans hag)⟩

/-- **The partner of the lower class lies in the upper class**: at a positive charge and
unnormalised shares, let `y` be a solved charge of the cut grammar and `θ`, finite and tending to
one along the rules, a bound of `1 + c_y` dying along references. Its partner `x` in the grammar
(the one solved charge of the grammar agreeing with `y` at infinity,
`CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerCutOutputBound`) carries
the bound `e^{θ − 1}` of `1/(1 − c_x)`, dying along references and tending to one; and `y` is the
only solved charge of the cut grammar agreeing with `x` at infinity. -/
theorem existsUnique_isSolvedCharge_isUpperCutOutputBound
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Set (G.Production R)} {y θ : V → ℝ≥0∞}
    (hy : G.IsSolvedCharge γ (G.keptShares m A) y) (hθt : ∀ R, θ R ≠ ⊤)
    (h : G.IsLowerCutOutputBound γ m A y θ) (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    ∃ x, (G.IsSolvedCharge γ m x ∧ AgreeAtInfinity x y ∧ x ≤ y ∧ (∀ R, y R ≤ θ R * x R) ∧
        G.IsUpperCutOutputBound γ m A x (fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1))) ∧
        Tendsto (fun R ↦ ENNReal.ofReal (Real.exp ((θ R).toReal - 1))) Filter.cofinite (𝓝 1)) ∧
      ∀ y', G.IsSolvedCharge γ (G.keptShares m A) y' → AgreeAtInfinity y' x → y' = y := by
  obtain ⟨x, ⟨hx, hag, hyθ, hxy⟩, -⟩ :=
    existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerCutOutputBound hγ hm hy hθt h hθ
  exact ⟨x, ⟨hx, hag, hxy, hyθ,
    isUpperCutOutputBound_of_isLowerCutOutputBound hx hy hxy hyθ hθt h,
    tendsto_ofReal_exp_toReal_sub_one hθ⟩, fun y' hy' h' ↦
    hy'.eq_of_agreeAtInfinity_of_share (hy'.exists_share_keptShares hγ hm) hy (h'.trans hag)⟩

end CountableSkeleton

end PricedGrammars
