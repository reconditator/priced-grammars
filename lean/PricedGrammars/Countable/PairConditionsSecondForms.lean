/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Countable.ResidualBoundSolvedCharge
public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
public import PricedGrammars.Countable.SecantWalk

/-!
# Second forms of four conditions on a pair of vectors

Agreement at infinity, the two bounds of the residual that die along references, the two bounds of
the cut output and the secant walk are defined multiplicatively, in `[0, ∞]`. Here each is read in
the form in which it is described: agreement at infinity of two ordered vectors is one inequality;
where the values are positive and finite the four bounds are, in logarithms, a bound at the rule and
the same bound plus the value at every rule referenced; and the secant walk stops at a drawn
production with probability `γ(p)/γ_{x′}(p)`, the walk of `(x, x)` at a fixed point `x` being the
walk of its tangent map.

## Main results

* `agreeAtInfinity_iff_of_le` — for `x ≤ y`, agreement at infinity is `a·y ≤ x` outside a finite
  set, for every `a < 1`.
* `CountableSkeleton.isLowerResidualBound_iff_log`,
  `CountableSkeleton.isUpperResidualBound_iff_log`,
  `CountableSkeleton.isLowerCutOutputBound_iff_log`,
  `CountableSkeleton.isUpperCutOutputBound_iff_log` — the four bounds in logarithms.
* `CountableSkeleton.tsum_pricingOutput_mul_charge_div_prodCharge` — the probability that the secant
  walk stops at its first step is the secant constant over `x′`, at a rule where `x′` is positive
  and finite.
* `CountableSkeleton.secantWalkKernel_self_eq_doobTransform_tangentMap` — at a fixed point `x` the
  secant walk of `(x, x)` is the walk of the tangent map.

## Modeling decisions

* Logarithms are natural, of the real values; the hypotheses are that the values read are positive
  and finite, which is where the logarithmic form speaks.

## Scope

* The four bounds themselves, with no hypothesis on the values, are the definitions.

## Tags

countable skeleton, agreement at infinity, residual, cut output, secant walk
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

/-- **Agreement at infinity of two ordered vectors**: for `x ≤ y` it says that for every `a < 1`,
`a·y ≤ x` at every rule outside a finite set. -/
theorem agreeAtInfinity_iff_of_le {V : Type*} {x y : V → ℝ≥0∞} (h : x ≤ y) :
    AgreeAtInfinity x y ↔ ∀ a : ℝ≥0∞, a < 1 → ∀ᶠ R in Filter.cofinite, a * y R ≤ x R :=
  ⟨fun hxy a ha => (hxy a ha).mono fun _ hR => hR.2, fun hxy a ha => (hxy a ha).mono fun R hR =>
    ⟨(mul_le_of_le_one_left bot_le ha.le).trans (h R), hR⟩⟩

/-- The product form `a·s ≤ b·c` of positive finite values, in logarithms. -/
theorem mul_le_mul_iff_log_sub_log_add_log_le {a b c s : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hs0 : s ≠ 0) (hst : s ≠ ⊤) :
    s * a ≤ b * c ↔
      Real.log a.toReal - Real.log c.toReal + Real.log s.toReal ≤ Real.log b.toReal := by
  have pa := ENNReal.toReal_pos ha0 hat
  have pb := ENNReal.toReal_pos hb0 hbt
  have pc := ENNReal.toReal_pos hc0 hct
  have ps := ENNReal.toReal_pos hs0 hst
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hst hat) (ENNReal.mul_ne_top hbt hct),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← Real.log_le_log_iff (mul_pos ps pa) (mul_pos pb pc),
    Real.log_mul ps.ne' pa.ne', Real.log_mul pb.ne' pc.ne']
  constructor <;> intro h <;> linarith

/-- The form `a ≤ b·c` of positive finite values, in logarithms. -/
theorem le_mul_iff_log_sub_log_le {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    a ≤ b * c ↔ Real.log a.toReal - Real.log c.toReal ≤ Real.log b.toReal := by
  simpa using mul_le_mul_iff_log_sub_log_add_log_le ha0 hat hb0 hbt hc0 hct one_ne_zero
    ENNReal.one_ne_top

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **A lower bound of the residual that dies along references, in logarithms**: where `g`, `Φ_m(g)`
and `θ` are positive and finite at every rule, `log g(R) − log Φ_m(g)(R)` is at most `log θ(R)`,
and so is that residual plus `log θ(S)` at every rule `S` that `R` references. -/
theorem isLowerResidualBound_iff_log {g θ : V → ℝ≥0∞} (hg0 : ∀ R, g R ≠ 0) (hgt : ∀ R, g R ≠ ⊤)
    (hΦ0 : ∀ R, G.chargedPhiAtShares γ m g R ≠ 0) (hΦt : ∀ R, G.chargedPhiAtShares γ m g R ≠ ⊤)
    (hθ0 : ∀ R, θ R ≠ 0) (hθt : ∀ R, θ R ≠ ⊤) :
    G.IsLowerResidualBound γ m g θ ↔ ∀ R,
      Real.log (g R).toReal - Real.log (G.chargedPhiAtShares γ m g R).toReal ≤
          Real.log (θ R).toReal ∧
        ∀ S, G.Refs R S →
          Real.log (g R).toReal - Real.log (G.chargedPhiAtShares γ m g R).toReal +
            Real.log (θ S).toReal ≤ Real.log (θ R).toReal :=
  forall_congr' fun R => and_congr
    (le_mul_iff_log_sub_log_le (hg0 R) (hgt R) (hθ0 R) (hθt R) (hΦ0 R) (hΦt R))
    (forall₂_congr fun S _ => mul_le_mul_iff_log_sub_log_add_log_le (hg0 R) (hgt R) (hθ0 R) (hθt R)
      (hΦ0 R) (hΦt R) (hθ0 S) (hθt S))

/-- **An upper bound of the residual that dies along references, in logarithms**: where `g`,
`Φ_m(g)` and `θ` are positive and finite at every rule, `log Φ_m(g)(R) − log g(R)` is at most
`log θ(R)`, and so is that plus `log θ(S)` at every rule `S` that `R` references. -/
theorem isUpperResidualBound_iff_log {g θ : V → ℝ≥0∞} (hg0 : ∀ R, g R ≠ 0) (hgt : ∀ R, g R ≠ ⊤)
    (hΦ0 : ∀ R, G.chargedPhiAtShares γ m g R ≠ 0) (hΦt : ∀ R, G.chargedPhiAtShares γ m g R ≠ ⊤)
    (hθ0 : ∀ R, θ R ≠ 0) (hθt : ∀ R, θ R ≠ ⊤) :
    G.IsUpperResidualBound γ m g θ ↔ ∀ R,
      Real.log (G.chargedPhiAtShares γ m g R).toReal - Real.log (g R).toReal ≤
          Real.log (θ R).toReal ∧
        ∀ S, G.Refs R S →
          Real.log (G.chargedPhiAtShares γ m g R).toReal - Real.log (g R).toReal +
            Real.log (θ S).toReal ≤ Real.log (θ R).toReal :=
  forall_congr' fun R => and_congr
    (le_mul_iff_log_sub_log_le (hΦ0 R) (hΦt R) (hθ0 R) (hθt R) (hg0 R) (hgt R))
    (forall₂_congr fun S _ => mul_le_mul_iff_log_sub_log_add_log_le (hΦ0 R) (hΦt R) (hθ0 R) (hθt R)
      (hg0 R) (hgt R) (hθ0 S) (hθt S))

/-- **A lower cut-output bound, in logarithms**: where the cut output `co(R)` is finite and `θ`
positive and finite at every rule, `log(1 + co(R))` is at most `log θ(R)`, and so is that plus
`log θ(S)` at every rule `S` that `R` references. -/
theorem isLowerCutOutputBound_iff_log {A : ∀ R, Set (G.Production R)} {y θ : V → ℝ≥0∞}
    (hco : ∀ R, ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p ≠ ⊤) (hθ0 : ∀ R, θ R ≠ 0)
    (hθt : ∀ R, θ R ≠ ⊤) :
    G.IsLowerCutOutputBound γ m A y θ ↔ ∀ R,
      Real.log (1 + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p).toReal ≤
          Real.log (θ R).toReal ∧
        ∀ S, G.Refs R S →
          Real.log (1 + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p).toReal +
            Real.log (θ S).toReal ≤ Real.log (θ R).toReal := by
  refine forall_congr' fun R => ?_
  have h0 : 1 + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p ≠ 0 := by simp
  have ht : 1 + ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m y R) p ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hco R⟩
  refine and_congr ?_ (forall₂_congr fun S _ => ?_)
  · simpa using le_mul_iff_log_sub_log_le h0 ht (hθ0 R) (hθt R) one_ne_zero ENNReal.one_ne_top
  · rw [mul_comm]
    simpa using mul_le_mul_iff_log_sub_log_add_log_le h0 ht (hθ0 R) (hθt R) one_ne_zero
      ENNReal.one_ne_top (hθ0 S) (hθt S)

/-- **An upper cut-output bound, in logarithms**: where the cut output `co(R)` is below one and `θ`
positive and finite at every rule, `−log(1 − co(R))` is at most `log θ(R)`, and so is that plus
`log θ(S)` at every rule `S` that `R` references. -/
theorem isUpperCutOutputBound_iff_log {A : ∀ R, Set (G.Production R)} {x θ : V → ℝ≥0∞}
    (hco : ∀ R, ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p < 1) (hθ0 : ∀ R, θ R ≠ 0)
    (hθt : ∀ R, θ R ≠ ⊤) :
    G.IsUpperCutOutputBound γ m A x θ ↔ ∀ R,
      -Real.log (1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p).toReal ≤
          Real.log (θ R).toReal ∧
        ∀ S, G.Refs R S →
          -Real.log (1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p).toReal +
            Real.log (θ S).toReal ≤ Real.log (θ R).toReal := by
  refine forall_congr' fun R => ?_
  have h0 : 1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p ≠ 0 :=
    (tsub_pos_of_lt (hco R)).ne'
  have ht : 1 - ∑' p, (A R)ᶜ.indicator (G.pricingOutput γ m x R) p ≠ ⊤ :=
    ENNReal.sub_ne_top ENNReal.one_ne_top
  refine and_congr ?_ (forall₂_congr fun S _ => ?_)
  · simpa using le_mul_iff_log_sub_log_le one_ne_zero ENNReal.one_ne_top (hθ0 R) (hθt R) h0 ht
  · simpa using mul_le_mul_iff_log_sub_log_add_log_le one_ne_zero ENNReal.one_ne_top (hθ0 R)
      (hθt R) h0 ht (hθ0 S) (hθt S)

/-! ### The steps of the secant walk -/

/-- **The secant walk stops at a drawn production `p` with probability `γ(p)/γ_{x′}(p)`**: summed
over the draw by the pricing output at `x` this is the secant constant over `x′(R)`, at every rule
`R` where `x′(R)` is positive and finite (at two solved charges and a positive charge it is the
missing mass of the row of the secant walk's kernel,
`CountableSkeleton.tsum_secantWalkKernel_add_secantConst_div`). -/
theorem tsum_pricingOutput_mul_charge_div_prodCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) {R : V} (h0 : x' R ≠ 0) (ht : x' R ≠ ⊤) :
    ∑' p : G.Production R, G.pricingOutput γ m x R p * ((γ R p : ℝ≥0∞) / G.prodCharge γ x' p) =
      G.secantConst γ m x x' R / x' R := by
  rw [secantConst, chargePerNode, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [secantRow, pricingOutput_apply]
  simp only [div_eq_mul_inv]
  calc m R p * x R * (G.prodCharge γ x p)⁻¹ * (γ R p * (G.prodCharge γ x' p)⁻¹)
      = m R p * x R * (G.prodCharge γ x p)⁻¹ * (γ R p * (G.prodCharge γ x' p)⁻¹) *
          (x' R * (x' R)⁻¹) := by rw [ENNReal.mul_inv_cancel h0 ht, mul_one]
    _ = _ := by ring

/-- **At a fixed point the secant walk of `(x, x)` is the walk of the tangent map at `x`**: its
kernel is the Doob transform by `x` of the tangent map. -/
theorem secantWalkKernel_self_eq_doobTransform_tangentMap {x : V → ℝ≥0∞}
    (hx : G.chargedPhiAtShares γ m x = x) :
    G.secantWalkKernel γ m x x = (G.tangentMap γ m x).doobTransform x := by
  rw [secantWalkKernel, secantMap_self_eq_tangentMap hx]

end CountableSkeleton

end PricedGrammars
