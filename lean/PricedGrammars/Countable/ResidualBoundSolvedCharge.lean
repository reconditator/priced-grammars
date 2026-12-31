/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComparisonAtInfinity
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ShareTransferMonotonicity
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# Which behaviours at infinity occur: solved charges near a vector of small residual

On a countable skeleton, at a charge and unnormalised shares, let `g` be a vector positive and
finite at every rule, and compare it with its image `Φ_m(g)` under the charged operator. Write
`θ = e^σ`. The vector `θ` is **a bound of the residual that dies along references** when at every
rule `R` the residual `|log Φ_m(g)(R) − log g(R)|` is at most `σ(R)`, and is at most
`σ(R) − σ(S)` at every rule `S` that a production of `R` refers to. Then the vectors `g/θ` and
`θ·g` are a subsolution and a supersolution, and a solved charge lies within the factor `θ` of
`g`. When `θ` tends to one along the rules, that solved charge agrees with `g` at infinity, and it
is the only solved charge that does (at a positive charge). The comparison at infinity says that
the behaviour at infinity decides a solved charge; this module says which behaviours occur.

## Main definitions

* `CountableSkeleton.IsLowerResidualBound` — `θ` bounds the residual of `g` from below and dies
  along references: `g(R) ≤ θ(R)·Φ_m(g)(R)` and `θ(S)·g(R) ≤ θ(R)·Φ_m(g)(R)` for every rule `S`
  that `R` refers to.
* `CountableSkeleton.IsUpperResidualBound` — the same from above: `Φ_m(g)(R) ≤ θ(R)·g(R)` and
  `θ(S)·Φ_m(g)(R) ≤ θ(R)·g(R)`.

## Main results

* `CountableSkeleton.chargedPhiAtShares_apply_mono_of_refs` — locality: `Φ_m(x)(R)` reads `x`
  only at the rules that `R` refers to; `x ≤ y` there gives `Φ_m(x)(R) ≤ Φ_m(y)(R)`.
* `CountableSkeleton.mul_chargedPhiAtShares_le_of_refs`,
  `CountableSkeleton.chargedPhiAtShares_le_mul_of_refs` — locality with scaling, at unnormalised
  shares: `s·g ≤ u` on the references of `R` with `s ≤ 1` gives `s·Φ_m(g)(R) ≤ Φ_m(u)(R)`, and
  `v ≤ s·g` there with `1 ≤ s < ∞` gives `Φ_m(v)(R) ≤ s·Φ_m(g)(R)`.
* `CountableSkeleton.isSubsolution_div_of_isLowerResidualBound`,
  `CountableSkeleton.isSupersolution_mul_of_isUpperResidualBound` — `g/θ` is a subsolution (lower
  bound, unnormalised shares, `g` positive, `θ` and `Φ_m(g)` finite) and `θ·g` a supersolution
  (upper bound, `g` and `θ` finite, `Φ_m(g)` nonzero).
* `CountableSkeleton.exists_isSolvedCharge_of_isLowerResidualBound` — at unnormalised shares, `g` a
  supersolution positive and finite with a finite lower residual bound `θ`: a solved charge `x` with
  `g ≤ θ·x` and `x ≤ g`.
* `CountableSkeleton.exists_isSolvedCharge_of_isUpperResidualBound` — `g` a subsolution positive and
  finite with a finite upper residual bound `θ`: a solved charge `x` with `g ≤ x ≤ θ·g`.
* `CountableSkeleton.exists_isSolvedCharge_of_isResidualBound` — at unnormalised shares, `g`
  positive and finite, both bounds with `θ` finite, no order between `g` and `Φ_m(g)`: a solved
  charge `x` with `g ≤ θ·x` and `x ≤ θ·g`.
* `CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity_of_le_mul` — at a positive charge, if
  `θ` tends to one along the rules and the solved charge `x` lies within the factor `θ` of `g`,
  then `x` is the only solved charge agreeing with `g` at infinity.
* `CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerResidualBound`,
  `CountableSkeleton.existsUnique_isSolvedCharge_agreeAtInfinity_of_isResidualBound` — the assembled
  statements, under the hypotheses of the existence theorems for a lower and for a two-sided bound,
  at a positive charge and with `θ` tending to one along the rules: exactly one solved charge agrees
  with `g` at infinity, and it lies within the factor `θ` of `g`.
* `AgreeAtInfinity.trans`, `agreeAtInfinity_of_le_mul` — agreement at infinity is transitive, and
  a vector within a factor tending to one of another agrees with it at infinity.

## Modeling decisions

* The bound is multiplicative: `θ = e^σ` in `[0, ∞]`, finite at every rule. The two families of
  inequalities are exactly `σ(R) ≥ residual(R)` and `σ(R) ≥ residual(R) + σ(S)` for every rule `S`
  referred to from `R`, split by the sign of `log Φ_m(g) − log g`. The first family is not implied
  by the second at a rule whose productions refer to no rule, and is stated separately.
* "Referred to from `R`" is the library's `CountableSkeleton.Refs R S`: some production of `R`
  has a reference to `S`; any number of productions and of references is allowed.
* "`σ → 0` along the rules" is `Tendsto θ Filter.cofinite (𝓝 1)`; agreement at infinity is the
  predicate `AgreeAtInfinity` of the comparison at infinity.
* Existence asks at most unnormalised shares, with no hypothesis on the charge; uniqueness asks for
  a positive charge, as the comparison at infinity does.

## Scope

* The hypothesis is on a given vector `g`, not on the grammar: it says which behaviours at
  infinity occur once a vector of small residual is produced, and produces none itself.
* The bounds are within the factor `θ` at every rule; nothing is claimed about their sharpness.
* Uniqueness is claimed only among the solved charges that agree with `g` at infinity, and only
  when `θ` tends to one along the rules.

## Tags

countable skeleton, solved charge, subsolution, supersolution, residual, agree at infinity
-/

@[expose] public section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

/-- **Agreement at infinity is transitive.** -/
theorem AgreeAtInfinity.trans {V : Type*} {x y z : V → ℝ≥0∞} (hxy : AgreeAtInfinity x y)
    (hyz : AgreeAtInfinity y z) : AgreeAtInfinity x z := by
  intro a ha
  lift a to ℝ≥0 using (ha.trans ENNReal.one_lt_top).ne
  have ha' : a < 1 := by exact_mod_cast ha
  have hb : ((NNReal.sqrt a : ℝ≥0) : ℝ≥0∞) < 1 := by
    exact_mod_cast (by simpa using NNReal.sqrt_lt_sqrt.mpr ha' : NNReal.sqrt a < 1)
  have hab : (a : ℝ≥0∞) = (NNReal.sqrt a : ℝ≥0∞) * (NNReal.sqrt a : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, NNReal.mul_self_sqrt]
  filter_upwards [hxy _ hb, hyz _ hb] with R h1 h2
  rw [hab, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_right h1.1 _).trans h2.1, (mul_le_mul_right h2.2 _).trans h1.2⟩

/-- **A vector within a factor tending to one of another agrees with it at infinity**: if
`g ≤ θ·x` and `x ≤ θ·g` at every rule and `θ → 1` along the rules, then `x` and `g` agree at
infinity. -/
theorem agreeAtInfinity_of_le_mul {V : Type*} {x g θ : V → ℝ≥0∞}
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) (hlo : ∀ R, g R ≤ θ R * x R)
    (hhi : ∀ R, x R ≤ θ R * g R) : AgreeAtInfinity x g := by
  intro a ha
  have h1 : (1 : ℝ≥0∞) < a⁻¹ := ENNReal.one_lt_inv.mpr ha
  filter_upwards [hθ.eventually (gt_mem_nhds h1)] with R hR
  have hle : a * θ R ≤ 1 :=
    (mul_le_mul_right hR.le a).trans (ENNReal.mul_inv_le_one a)
  constructor
  · calc a * x R ≤ a * (θ R * g R) := mul_le_mul_right (hhi R) a
      _ = (a * θ R) * g R := (mul_assoc _ _ _).symm
      _ ≤ 1 * g R := mul_le_mul_left hle _
      _ = g R := one_mul _
  · calc a * g R ≤ a * (θ R * x R) := mul_le_mul_right (hlo R) a
      _ = (a * θ R) * x R := (mul_assoc _ _ _).symm
      _ ≤ 1 * x R := mul_le_mul_left hle _
      _ = x R := one_mul _

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-! ### Locality of the charged operator at a rule -/

/-- **Locality, monotone form**: `Φ_m(x)(R)` reads `x` only at the rules that `R` refers to; if
`x ≤ y` there, then `Φ_m(x)(R) ≤ Φ_m(y)(R)`. -/
theorem chargedPhiAtShares_apply_mono_of_refs (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x y : V → ℝ≥0∞} {R : V}
    (h : ∀ S, G.Refs R S → x S ≤ y S) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m y R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p ↦ ENNReal.div_le_div_left ?_ _)
  unfold prodCharge
  gcongr with S hS
  exact h S ⟨p, Finsupp.mem_support_iff.mp hS⟩

/-- **Locality with scaling down**: at unnormalised shares, if `s ≤ 1` and `s·g ≤ u` at every
rule that `R` refers to, then `s·Φ_m(g)(R) ≤ Φ_m(u)(R)`. -/
theorem mul_chargedPhiAtShares_le_of_refs (hm : G.IsUnnormalizedShares m) {g u : V → ℝ≥0∞}
    {R : V} {s : ℝ≥0∞} (hs : s ≤ 1) (h : ∀ S, G.Refs R S → s * g S ≤ u S) :
    s * G.chargedPhiAtShares γ m g R ≤ G.chargedPhiAtShares γ m u R :=
  calc s * G.chargedPhiAtShares γ m g R
      ≤ s * G.chargedPhiAtShares γ m g R + (1 - s) * G.chargedPhiAtShares γ m 0 R := le_self_add
    _ ≤ G.chargedPhiAtShares γ m (s • g) R := chargedPhiAtShares_smul_concave γ hm hs g R
    _ ≤ G.chargedPhiAtShares γ m u R := chargedPhiAtShares_apply_mono_of_refs γ m h

/-- **Locality with scaling up**: if `1 ≤ s < ∞` and `v ≤ s·g` at every rule that `R` refers
to, then `Φ_m(v)(R) ≤ s·Φ_m(g)(R)`. -/
theorem chargedPhiAtShares_le_mul_of_refs (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {g v : V → ℝ≥0∞} {R : V} {s : ℝ≥0∞} (hs : 1 ≤ s)
    (hst : s ≠ ⊤) (h : ∀ S, G.Refs R S → v S ≤ s * g S) :
    G.chargedPhiAtShares γ m v R ≤ s * G.chargedPhiAtShares γ m g R := by
  lift s to ℝ≥0 using hst
  calc G.chargedPhiAtShares γ m v R ≤ G.chargedPhiAtShares γ m ((s : ℝ≥0∞) • g) R :=
        chargedPhiAtShares_apply_mono_of_refs γ m h
    _ ≤ s * G.chargedPhiAtShares γ m g R :=
        chargedPhiAtShares_smul_le γ m (by exact_mod_cast hs) g R

/-! ### A bound of the residual that dies along references -/

variable (G) in
/-- `θ` is **a bound of the residual that dies along references**, on the side where the
charged operator lowers `g`: with `θ = e^σ`, at every rule `R`,
`log g(R) − log Φ_m(g)(R) ≤ σ(R)` and `log g(R) − log Φ_m(g)(R) + σ(S) ≤ σ(R)` for every rule
`S` that `R` refers to, written multiplicatively. -/
def IsLowerResidualBound (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (g θ : V → ℝ≥0∞) : Prop :=
  ∀ R, g R ≤ θ R * G.chargedPhiAtShares γ m g R ∧
    ∀ S, G.Refs R S → θ S * g R ≤ θ R * G.chargedPhiAtShares γ m g R

variable (G) in
/-- `θ` is **a bound of the residual that dies along references**, on the side where the
charged operator raises `g`: with `θ = e^σ`, at every rule `R`,
`log Φ_m(g)(R) − log g(R) ≤ σ(R)` and `log Φ_m(g)(R) − log g(R) + σ(S) ≤ σ(R)` for every rule
`S` that `R` refers to, written multiplicatively. -/
def IsUpperResidualBound (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (g θ : V → ℝ≥0∞) : Prop :=
  ∀ R, G.chargedPhiAtShares γ m g R ≤ θ R * g R ∧
    ∀ S, G.Refs R S → θ S * G.chargedPhiAtShares γ m g R ≤ θ R * g R

/-- **`g/θ` is a subsolution** under a lower residual bound `θ` that dies along references, at
unnormalised shares, `g` positive and finite, `θ` finite and `Φ_m(g)` finite at every rule. -/
theorem isSubsolution_div_of_isLowerResidualBound (hm : G.IsUnnormalizedShares m)
    {g θ : V → ℝ≥0∞} (hg0 : ∀ R, g R ≠ 0) (hθt : ∀ R, θ R ≠ ⊤)
    (hΦt : ∀ R, G.chargedPhiAtShares γ m g R ≠ ⊤) (h : G.IsLowerResidualBound γ m g θ) :
    G.IsSubsolution γ m fun R ↦ g R / θ R := by
  intro R
  obtain ⟨hR, hrefs⟩ := h R
  have hθ0 : ∀ T, θ T ≠ 0 := fun T hT ↦ hg0 T (le_zero_iff.mp (by simpa [hT] using (h T).1))
  have hΦ0 : G.chargedPhiAtShares γ m g R ≠ 0 := fun h0 ↦ hg0 R (le_zero_iff.mp (by
    simpa [h0] using hR))
  set s := g R / θ R / G.chargedPhiAtShares γ m g R with hs_def
  have hs1 : s ≤ 1 := ENNReal.div_le_of_le_mul (by
    rw [one_mul]; exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hR))
  have hsR : s * G.chargedPhiAtShares γ m g R = g R / θ R := ENNReal.div_mul_cancel hΦ0 (hΦt R)
  change g R / θ R ≤ G.chargedPhiAtShares γ m (fun R ↦ g R / θ R) R
  rw [← hsR]
  refine mul_chargedPhiAtShares_le_of_refs hm hs1 fun S hS ↦ ?_
  have hsθ : s * θ S ≤ 1 := by
    have e : s * θ S = θ S * g R / θ R / G.chargedPhiAtShares γ m g R := by
      simp only [hs_def, div_eq_mul_inv]; ring
    rw [e]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm (G.chargedPhiAtShares γ m g R)]
    exact hrefs S hS
  calc s * g S = s * θ S * (g S / θ S) := by
        rw [mul_assoc, ENNReal.mul_div_cancel (hθ0 S) (hθt S)]
    _ ≤ 1 * (g S / θ S) := mul_le_mul_left hsθ _
    _ = g S / θ S := one_mul _

/-- **`θ·g` is a supersolution** under an upper residual bound `θ` that dies along references,
with `g` and `θ` finite and `Φ_m(g)` nonzero at every rule. -/
theorem isSupersolution_mul_of_isUpperResidualBound {g θ : V → ℝ≥0∞} (hgt : ∀ R, g R ≠ ⊤)
    (hθt : ∀ R, θ R ≠ ⊤) (hΦ0 : ∀ R, G.chargedPhiAtShares γ m g R ≠ 0)
    (h : G.IsUpperResidualBound γ m g θ) : G.IsSupersolution γ m fun R ↦ θ R * g R := by
  intro R
  obtain ⟨hR, hrefs⟩ := h R
  have hθg : θ R * g R ≠ ⊤ := ENNReal.mul_ne_top (hθt R) (hgt R)
  have hΦt : G.chargedPhiAtShares γ m g R ≠ ⊤ := ne_top_of_le_ne_top hθg hR
  set s := θ R * g R / G.chargedPhiAtShares γ m g R
  have hle : ∀ {c : ℝ≥0∞}, c * G.chargedPhiAtShares γ m g R ≤ θ R * g R → c ≤ s := fun hc ↦
    (ENNReal.le_div_iff_mul_le (Or.inl (hΦ0 R)) (Or.inl hΦt)).mpr hc
  have hs1 : 1 ≤ s := hle (by rw [one_mul]; exact hR)
  have hsR : s * G.chargedPhiAtShares γ m g R = θ R * g R := ENNReal.div_mul_cancel (hΦ0 R) hΦt
  change G.chargedPhiAtShares γ m (fun R ↦ θ R * g R) R ≤ θ R * g R
  rw [← hsR]
  exact chargedPhiAtShares_le_mul_of_refs γ m hs1 (ENNReal.div_ne_top hθg (hΦ0 R))
    fun S hS ↦ mul_le_mul_left (hle (hrefs S hS)) _

/-! ### Solved charges within the bound -/

/-- **A supersolution with a lower residual bound brackets a solved charge**: at unnormalised
shares, if `g` is a supersolution positive and finite at every rule and `θ`, finite at every rule,
is a bound of its residual that dies along references, then a solved charge `x` satisfies
`g ≤ θ·x` and `x ≤ g`. No hypothesis on the charge. -/
theorem exists_isSolvedCharge_of_isLowerResidualBound (hm : G.IsUnnormalizedShares m)
    {g θ : V → ℝ≥0∞} (hg0 : ∀ R, g R ≠ 0) (hgt : ∀ R, g R ≠ ⊤) (hθt : ∀ R, θ R ≠ ⊤)
    (hsup : G.IsSupersolution γ m g) (h : G.IsLowerResidualBound γ m g θ) :
    ∃ x, G.IsSolvedCharge γ m x ∧ (∀ R, g R ≤ θ R * x R) ∧ x ≤ g := by
  have hΦt : ∀ R, G.chargedPhiAtShares γ m g R ≠ ⊤ := fun R ↦ ne_top_of_le_ne_top (hgt R) (hsup R)
  have hθ0 : ∀ R, θ R ≠ 0 := fun R hR ↦ hg0 R (le_zero_iff.mp (by simpa [hR] using (h R).1))
  obtain ⟨x, hx, hux, hxg⟩ := exists_isSolvedCharge_of_isSubsolution_le
    (isSubsolution_div_of_isLowerResidualBound hm hg0 hθt hΦt h)
    (fun R ↦ ENNReal.div_pos (hg0 R) (hθt R))
    hsup (fun R ↦ ENNReal.div_le_of_le_mul (by
      rw [mul_comm]; exact (h R).1.trans (mul_le_mul_right (hsup R) _))) hgt
  refine ⟨x, hx, fun R ↦ ?_, hxg⟩
  rw [mul_comm]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (hθ0 R)) (Or.inl (hθt R))).mp (hux R)

/-- **A subsolution with an upper residual bound brackets a solved charge**: if `g` is a subsolution
positive and finite at every rule and `θ`, finite at every rule, is a bound of its residual that
dies along references, then a solved charge `x` satisfies `g ≤ x` and `x ≤ θ·g`. No hypothesis on
the charge or the shares. -/
theorem exists_isSolvedCharge_of_isUpperResidualBound {g θ : V → ℝ≥0∞} (hg0 : ∀ R, g R ≠ 0)
    (hgt : ∀ R, g R ≠ ⊤) (hθt : ∀ R, θ R ≠ ⊤) (hsub : G.IsSubsolution γ m g)
    (h : G.IsUpperResidualBound γ m g θ) :
    ∃ x, G.IsSolvedCharge γ m x ∧ g ≤ x ∧ ∀ R, x R ≤ θ R * g R := by
  have hΦ0 : ∀ R, G.chargedPhiAtShares γ m g R ≠ 0 := fun R h0 ↦
    hg0 R (le_zero_iff.mp (h0 ▸ hsub R))
  obtain ⟨x, hx, hgx, hxv⟩ := exists_isSolvedCharge_of_isSubsolution_le hsub
    (fun R ↦ pos_iff_ne_zero.mpr (hg0 R))
    (isSupersolution_mul_of_isUpperResidualBound hgt hθt hΦ0 h)
    (fun R ↦ (hsub R).trans (h R).1) (fun R ↦ ENNReal.mul_ne_top (hθt R) (hgt R))
  exact ⟨x, hx, hgx, hxv⟩

/-- **A vector with a two-sided residual bound has a solved charge within the bound**: at
unnormalised shares, if `g` is positive and finite at every rule and `θ`, finite at every rule,
bounds its residual on both sides and dies along references, then a solved charge `x` satisfies
`g ≤ θ·x` and `x ≤ θ·g` at every rule. No order between `g` and `Φ_m(g)` is assumed, and no
hypothesis on the charge. -/
theorem exists_isSolvedCharge_of_isResidualBound (hm : G.IsUnnormalizedShares m)
    {g θ : V → ℝ≥0∞} (hg0 : ∀ R, g R ≠ 0) (hgt : ∀ R, g R ≠ ⊤) (hθt : ∀ R, θ R ≠ ⊤)
    (hlo : G.IsLowerResidualBound γ m g θ) (hhi : G.IsUpperResidualBound γ m g θ) :
    ∃ x, G.IsSolvedCharge γ m x ∧ ∀ R, g R ≤ θ R * x R ∧ x R ≤ θ R * g R := by
  have hΦt : ∀ R, G.chargedPhiAtShares γ m g R ≠ ⊤ := fun R ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hθt R) (hgt R)) (hhi R).1
  have hΦ0 : ∀ R, G.chargedPhiAtShares γ m g R ≠ 0 := fun R h0 ↦
    hg0 R (le_zero_iff.mp (by simpa [h0] using (hlo R).1))
  have hθ0 : ∀ R, θ R ≠ 0 := fun R hR ↦ hg0 R (le_zero_iff.mp (by simpa [hR] using (hlo R).1))
  obtain ⟨x, hx, hux, hxv⟩ := exists_isSolvedCharge_of_isSubsolution_le
    (isSubsolution_div_of_isLowerResidualBound hm hg0 hθt hΦt hlo)
    (fun R ↦ ENNReal.div_pos (hg0 R) (hθt R))
    (isSupersolution_mul_of_isUpperResidualBound hgt hθt hΦ0 hhi)
    (fun R ↦ ENNReal.div_le_of_le_mul (by
      calc g R ≤ θ R * G.chargedPhiAtShares γ m g R := (hlo R).1
        _ ≤ θ R * (θ R * g R) := mul_le_mul_right (hhi R).1 _
        _ = θ R * g R * θ R := by ring))
    (fun R ↦ ENNReal.mul_ne_top (hθt R) (hgt R))
  refine ⟨x, hx, fun R ↦ ⟨?_, hxv R⟩⟩
  rw [mul_comm]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (hθ0 R)) (Or.inl (hθt R))).mp (hux R)

/-! ### Uniqueness when the bound dies at infinity -/

/-- **The only solved charge of its behaviour at infinity**: at a positive charge and
unnormalised shares, if `θ → 1` along the rules and the solved charge `x` lies within the factor
`θ` of `g` (`g ≤ θ·x`, `x ≤ θ·g`), then every solved charge that agrees with `g` at infinity is
`x`. -/
theorem IsSolvedCharge.eq_of_agreeAtInfinity_of_le_mul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {g θ x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) (hlo : ∀ R, g R ≤ θ R * x R)
    (hhi : ∀ R, x R ≤ θ R * g R) (hx' : G.IsSolvedCharge γ m x')
    (h' : AgreeAtInfinity x' g) : x' = x :=
  hx'.eq_of_agreeAtInfinity hγ hm hx (h'.trans (agreeAtInfinity_of_le_mul hθ hlo hhi).symm)

/-- **Which behaviours at infinity occur, one-sided form**: at a positive charge and unnormalised
shares, let `g` be a supersolution positive and finite at every rule, and `θ`, finite at every
rule and tending to one along the rules, a bound of its residual that dies along references.
Then exactly one solved charge agrees with `g` at infinity, and it satisfies `g ≤ θ·x ≤ θ·g`. -/
theorem existsUnique_isSolvedCharge_agreeAtInfinity_of_isLowerResidualBound
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {g θ : V → ℝ≥0∞}
    (hg0 : ∀ R, g R ≠ 0) (hgt : ∀ R, g R ≠ ⊤) (hθt : ∀ R, θ R ≠ ⊤)
    (hsup : G.IsSupersolution γ m g) (h : G.IsLowerResidualBound γ m g θ)
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    ∃ x, (G.IsSolvedCharge γ m x ∧ AgreeAtInfinity x g ∧ (∀ R, g R ≤ θ R * x R) ∧ x ≤ g) ∧
      ∀ x', G.IsSolvedCharge γ m x' → AgreeAtInfinity x' g → x' = x := by
  obtain ⟨x, hx, hlo, hxg⟩ := exists_isSolvedCharge_of_isLowerResidualBound hm hg0 hgt hθt hsup h
  have hθ1 : ∀ R, 1 ≤ θ R := fun R ↦ by
    have := (hlo R).trans (mul_le_mul_right (hxg R) _)
    exact (ENNReal.mul_le_mul_iff_left (hg0 R) (hgt R)).mp (by rwa [one_mul])
  have hhi : ∀ R, x R ≤ θ R * g R := fun R ↦ (hxg R).trans (le_mul_of_one_le_left zero_le (hθ1 R))
  exact ⟨x, ⟨hx, agreeAtInfinity_of_le_mul hθ hlo hhi, hlo, hxg⟩,
    fun x' hx' h' ↦ hx.eq_of_agreeAtInfinity_of_le_mul hγ hm hθ hlo hhi hx' h'⟩

/-- **Which behaviours at infinity occur, two-sided form**: at a positive charge and unnormalised
shares, let `g` be positive and finite at every rule, and `θ`, finite at every rule and tending to
one along the rules, a bound of its residual on both sides that dies along references. Then
exactly one solved charge agrees with `g` at infinity, and it lies within the factor `θ` of `g`. -/
theorem existsUnique_isSolvedCharge_agreeAtInfinity_of_isResidualBound
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {g θ : V → ℝ≥0∞}
    (hg0 : ∀ R, g R ≠ 0) (hgt : ∀ R, g R ≠ ⊤) (hθt : ∀ R, θ R ≠ ⊤)
    (hlo : G.IsLowerResidualBound γ m g θ) (hhi : G.IsUpperResidualBound γ m g θ)
    (hθ : Tendsto θ Filter.cofinite (𝓝 1)) :
    ∃ x, (G.IsSolvedCharge γ m x ∧ AgreeAtInfinity x g ∧ ∀ R, g R ≤ θ R * x R ∧
      x R ≤ θ R * g R) ∧ ∀ x', G.IsSolvedCharge γ m x' → AgreeAtInfinity x' g → x' = x := by
  obtain ⟨x, hx, hb⟩ := exists_isSolvedCharge_of_isResidualBound hm hg0 hgt hθt hlo hhi
  exact ⟨x, ⟨hx, agreeAtInfinity_of_le_mul hθ (fun R ↦ (hb R).1) (fun R ↦ (hb R).2), hb⟩,
    fun x' hx' h' ↦ hx.eq_of_agreeAtInfinity_of_le_mul hγ hm hθ (fun R ↦ (hb R).1)
      (fun R ↦ (hb R).2) hx' h'⟩

end CountableSkeleton

end PricedGrammars
