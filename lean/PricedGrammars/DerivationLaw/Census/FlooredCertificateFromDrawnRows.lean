/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusRegularityBelow
public import PricedGrammars.DerivationLaw.Census.CertificateFloor
import PricedGrammars.Classical.Convex.ConvexDifferentiability
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.DerivationLaw.Census.GradedMass
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.WideningCertificate

/-!
# The floored grid certificate is tight: read below the discovery exponent, and at any priced rows

The derivations from a start are graded by the number of productions they apply, and weighted by
the `β`-th power of their probability; the exponential growth rate of the graded sums `S_n(β)` is
the pressure `𝒫(β)`, a convex decreasing curve whose root is the discovery exponent `β*`. A
parameter grid reads finitely many tuples off these sums at each horizon and produces a raw
exponent reading; the certificate is the floored reading `max 0` of it
(`WideningGrid.flooredCertExponent`). A reading is *tight* when every order strictly below `β*` is
eventually below it.

This module proves tightness in two steps. First, under convergence of the strata to the pressure at
the orders of some interval below `β*`, the raw reading is tight, with every stratum sum read
strictly below `β*`: no smoothness of the pressure at its root is used. Second, at every skeleton
whose rules all have a complete derivation, and at every priced row assignment, the floored
reading is tight with no convergence hypothesis at all.

## Main results

### Reading strictly below the discovery exponent

* `WideningCertificate.qualifies_and_le_value_of_basePressure` — the arithmetic core, carrying the
  value of the curve at the base order as a parameter: a tuple whose parameters are the base
  order, a shift, the slope and a window half-width up to a rounding error qualifies at a matching
  horizon, and its value is at least the target.
* `WideningCertificate.eventually_le_certExponent_of_censusRegularBelow` — tightness of the raw
  reading: at priced rows on a skeleton, where the strata converge to the
  pressure at the orders of some interval below the discovery exponent, every order below the
  discovery exponent is eventually below the raw grid reading of every parameter grid.
* `WideningCertificate.qualifies_and_le_value`, `WideningCertificate.eventually_le_certExponent`
  — the same two statements at a root of the curve and under census regularity: the case of base
  value `0`, and of convergence at the orders around the discovery exponent.
* `CertificateFloor.eventually_le_flooredCertExponent` — under census regularity the floored
  certificate is tight.

### The floored certificate at any priced rows

* `Skeleton.eventually_le_flooredCertExponent_of_isDrawnRows` — at a skeleton whose rules all have a
  complete derivation, at priced rows and at any parameter grid, every order strictly below the
  discovery exponent is eventually at most the floored certified exponent. No convergence hypothesis
  is assumed.

## Modeling decisions

* **The base order is not the root.** For a target order `β₁ < β*` the base order is a
  `β₀ ∈ (β₁, β*)` at which the pressure is differentiable — all but countably many orders are, by
  convexity — and every order at which a stratum sum is read, namely `β₀ ∓ t` and `β₀ + h`, lies
  strictly below `β*`. Reading at `β*` itself would ask the pressure to be smooth at its root, which
  can fail: two cyclic components reachable from the start can share the discovery exponent with
  different slopes (`PricedGrammars.CornerPressureWitness.corner_pressure_witness`). What is lost by
  leaving the root is the vanishing of the pressure there; what replaces it is `𝒫(β₀) > 0`, which
  enters with a favourable sign: the value read tends to the root of the tangent to `𝒫` at `β₀`,
  which convexity places above the target.
* **The value at the base order is a parameter.** The arithmetic core carries one real for the
  value of the curve at the base order, and the hypotheses comparing a shifted value with it are
  stated as differences; that value cancels in the difference the estimate uses. Taking it `0`
  recovers the reading at a root.
* **Nothing is read outside the interval.** The only reading that needs convergence of the strata
  is the lower bound at `β₀ + h`, with `β₀ + h < β*`. The two upper bounds, at `β₀ − t` and
  `β₀ + t`, hold at every order with no convergence hypothesis; `t` is nevertheless kept below
  `β* − β₀`. The only value of the pressure read outside `(0, β*)` is the one at order one, which
  is negative at every start reaching a cyclic component.
* **Dropping the convergence hypothesis is a case split on the growth of the census.** Where the
  census grows, the completed returns of a lowest dominant component carry its whole growth rate,
  which delivers convergence at the orders strictly below the discovery exponent; positive growth
  also forbids an acyclic reach. Where the census does not grow the discovery exponent is zero, and
  the floored reading is nonnegative at every horizon by construction.
* **The floor is what carries the degenerate case.** The raw reading is `0` at a horizon where no
  tuple qualifies and can be negative where one does, so a nonnegative order need not be below it;
  every bound on the raw reading transfers to the floored one because flooring only raises it.
* **Pricing coordinates.** The powered weights of a grade are a device of the counting argument;
  the graded sums are sums of derivation likelihoods formed from the caller's rows, no row, law or
  probability is edited, and the floor is a floor on a real number the grid reports.
* **Every start, every skeleton, every grid.** No shape hypothesis on the skeleton appears; the
  grid is arbitrary.

## Scope

1. **Eventual, with no threshold.** Every conclusion holds past some horizon; no horizon is named,
   no rate is claimed, and the base order carries no bound on its distance to the discovery
   exponent.
2. **The raw reading is tight only under the convergence hypothesis.** The unconditional statement
   is for the floored reading; for the raw reading without convergence nothing is claimed.
3. **Nothing about the corner.** The module neither exhibits a pressure with a corner at its root
   nor rules one out; it only avoids reading there.
4. **The upper half of the tangent bound is not stated.** That the tangent root at the base order
   is at most the discovery exponent is not proved here; only that it exceeds the base order is
   used.
5. **Nothing about the count itself.** The lower bound on the count that the floored reading
   supports keeps its hypothesis that some tuple qualifies at the horizon, and is untouched here.

## Tags

stratum sum, pressure, discovery exponent, convexity, tangent, certificate, floored certificate,
counting floor, tightness

-/

@[expose] public section
section TightnessBelowRoot

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace WideningCertificate

section Base

/-- **A tuple near the tangent parameters at a base order qualifies and certifies nearly the
target**, with the value of the curve at the base order carried as the parameter `Pb`. Let the
strata `S` be finite and decreasing in the order. Fix positive parameters `γ, δ, t, h` with
`δ, h ≤ lam / 4`, `h < t`, `h ≤ 1`, the two slacks `Pd − Pb − t(lam+δ) ≤ −tδ/2`,
`Pu − Pb + t(lam−δ) ≤ −tδ/2` at the shifted orders and `P₀ ≥ Pb − lam·h` at the order `γ + h`,
where the strata at grade `n` satisfy `S_n(γ+h) ≥ e^{n(P₀−e)}`, `S_n(γ∓t) ≤ e^{n(P∓+e)}`. A tuple
of grade `n` whose parameters are `(γ, t, t, lam, δ)` up to `h` in the directions of the rounding,
at a horizon `e^{rn} ≤ x ≤ e^{r(n+κ+1)}` with `r = lam + δ + 2h`, qualifies, and its value is at
least `b` once the grade is large against `b`, `κ` and the slack `D`. Taking `Pb = 0` recovers the
reading at a root of the curve. -/
theorem qualifies_and_le_value_of_basePressure {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} (hx : 1 < x)
    (hfin : ∀ n β, S n β ≠ ⊤) (hanti : ∀ n, Antitone fun β => (S n β).toReal)
    {γ lam δ t h e b D κ Pb Pd Pu P₀ : ℝ} (hγ0 : 0 < γ) (hδ : 0 < δ) (hδlam : δ ≤ lam / 4)
    (ht0 : 0 < t) (hh : 0 < h) (hh1 : h ≤ 1) (hhlam : h ≤ lam / 4) (hht : h < t) (hb0 : 0 ≤ b)
    (hslD : Pd - Pb - t * (lam + δ) ≤ -(t * δ / 2))
    (hslU : Pu - Pb + t * (lam - δ) ≤ -(t * δ / 2))
    (hP₀ : Pb - lam * h ≤ P₀) (he : e ≤ t * δ / 16)
    (hhM : h * (t + 2 * lam + δ + 1) ≤ t * δ / 8)
    (hD : D / 4 ≤ Pb - lam * h - e + γ * (lam - δ - h) - b * (lam + δ + 2 * h))
    {p : WideningGrid.Tuple} (hβ1 : γ ≤ p.β) (hβ2 : p.β ≤ γ + h) (hu1 : t - h ≤ p.u)
    (hu2 : p.u ≤ t) (hu'1 : t ≤ p.u') (hu'2 : p.u' ≤ t + h) (ha1 : lam ≤ p.a)
    (ha2 : p.a ≤ lam + h) (hδ1 : δ ≤ p.δ) (hδ2 : p.δ ≤ δ + h)
    (hn0 : (0 : ℝ) ≤ p.n) (hn4 : Real.log 4 ≤ p.n * (t * δ / 4))
    (hnc : Real.log 2 + b * (lam + δ + 2 * h) * (κ + 1) ≤ p.n * (D / 4))
    (hrn : (lam + δ + 2 * h) * p.n ≤ Real.log x)
    (hlogub : Real.log x ≤ (lam + δ + 2 * h) * (p.n + κ + 1))
    (hS₀ : Real.exp (p.n * (P₀ - e)) ≤ (S p.n (γ + h)).toReal)
    (hSd : (S p.n (γ - t)).toReal ≤ Real.exp (p.n * (Pd + e)))
    (hSu : (S p.n (γ + t)).toReal ≤ Real.exp (p.n * (Pu + e))) :
    WideningGrid.Qualifies S x p ∧ b ≤ WideningGrid.value S x p := by
  have hlam : 0 < lam := by linarith
  have hlogx0 : 0 < Real.log x := Real.log_pos hx
  have hSβ : Real.exp (p.n * (P₀ - e)) ≤ (S p.n p.β).toReal := hS₀.trans (hanti p.n hβ2)
  have hSpos : 0 < (S p.n p.β).toReal := (Real.exp_pos _).trans_le hSβ
  have hquarter : ∀ X : ℝ, X ≤ -(t * δ / 4) → Real.exp (p.n * X) ≤ 1 / 4 := by
    intro X hX
    have hnX := mul_le_mul_of_nonneg_left hX hn0
    calc Real.exp (p.n * X) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 4 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          norm_num
  have hεP : WideningGrid.epsPlus S p ≤ 1 / 4 := by
    refine mul_div_le_quarter (Real.exp_pos _) hSβ ENNReal.toReal_nonneg
      ((hanti p.n (show γ - t ≤ p.β - p.u by linarith)).trans hSd)
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        (show (t - h) * (lam + δ) ≤ p.u * (p.a + p.δ) from
          mul_le_mul hu1 (by linarith) (by linarith) (by linarith)) hn0)))
      (Real.exp_pos _).le ?_
    have hX : -((t - h) * (lam + δ)) + Pd - P₀ + 2 * e ≤ -(t * δ / 4) := by
      linarith [mul_nonneg hh.le ht0.le, mul_nonneg hh.le hδ.le]
    calc Real.exp (-((t - h) * (lam + δ) * p.n)) * Real.exp (p.n * (Pd + e))
        = Real.exp (p.n * (-((t - h) * (lam + δ)) + Pd - P₀ + 2 * e)) *
            Real.exp (p.n * (P₀ - e)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ 1 / 4 * Real.exp (p.n * (P₀ - e)) :=
          mul_le_mul_of_nonneg_right (hquarter _ hX) (Real.exp_pos _).le
  have hεM : WideningGrid.epsMinus S p ≤ 1 / 4 := by
    refine mul_div_le_quarter (Real.exp_pos _) hSβ ENNReal.toReal_nonneg
      ((hanti p.n (show γ + t ≤ p.β + p.u' by linarith)).trans hSu)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (show p.u' * (p.a - p.δ) ≤
        (t + h) * (lam + h - δ) from (mul_le_mul_of_nonneg_left (by linarith)
          (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) hn0))
      (Real.exp_pos _).le ?_
    have hX : (t + h) * (lam + h - δ) + Pu - P₀ + 2 * e ≤ -(t * δ / 4) := by
      linarith [mul_nonneg hh.le ht0.le, mul_nonneg hh.le hδ.le, mul_le_of_le_one_left hh.le hh1]
    calc Real.exp ((t + h) * (lam + h - δ) * p.n) * Real.exp (p.n * (Pu + e))
        = Real.exp (p.n * ((t + h) * (lam + h - δ) + Pu - P₀ + 2 * e)) *
            Real.exp (p.n * (P₀ - e)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ 1 / 4 * Real.exp (p.n * (P₀ - e)) :=
          mul_le_mul_of_nonneg_right (hquarter _ hX) (Real.exp_pos _).le
  have hq : WideningGrid.Qualifies S x p := by
    refine ⟨hfin _ _, hfin _ _, hSpos, ?_, by linarith⟩
    have h1 := mul_le_mul_of_nonneg_right (show p.a + p.δ ≤ lam + δ + 2 * h by linarith) hn0
    calc Real.exp ((p.a + p.δ) * p.n) ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 (by linarith)
      _ = x := Real.exp_log (by linarith)
  refine ⟨hq, ?_⟩
  obtain ⟨hLpos, hv⟩ := value_eq_log_div hq
  rw [hv, le_div_iff₀ hlogx0]
  have hβa : γ * (lam - δ - h) * p.n ≤ p.β * (p.a - p.δ) * p.n :=
    mul_le_mul_of_nonneg_right (mul_le_mul hβ1 (by linarith) (by linarith) (by linarith)) hn0
  have hLlow : 1 / 2 * Real.exp (p.n * (P₀ - e)) * Real.exp (γ * (lam - δ - h) * p.n) ≤
      (1 - WideningGrid.epsPlus S p - WideningGrid.epsMinus S p) * (S p.n p.β).toReal *
        Real.exp (p.β * (p.a - p.δ) * p.n) :=
    mul_le_mul (mul_le_mul (by linarith) hSβ (Real.exp_pos _).le (by linarith))
      (Real.exp_le_exp.2 hβa) (Real.exp_pos _).le (mul_nonneg (by linarith) hSpos.le)
  have hlogL := Real.log_le_log (by positivity) hLlow
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num)
    (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, one_div, Real.log_inv] at hlogL
  have hbx : b * Real.log x ≤ b * ((lam + δ + 2 * h) * (p.n + κ + 1)) :=
    mul_le_mul_of_nonneg_left hlogub hb0
  have hPn : (p.n : ℝ) * (Pb - lam * h - e) ≤ p.n * (P₀ - e) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0
  have hcn := mul_le_mul_of_nonneg_left hD hn0
  linarith

end Base

section Tightness

/-- **The parameters of a tangent reading.** Let a real function `P` have derivative `-lam < 0` at
`β₀`, and let `b` and `γ` be reals with `0 ≤ b < β₀ < γ`. There are positive `δ, t, e, h` with
`δ, h ≤ lam / 4`, `h ≤ 1`, `h < t < β₀`, `t < γ - β₀`, both shifted slacks of `P` at `β₀ ∓ t` at
most `-tδ/2`, `e ≤ tδ/16`, `h (t + 2 lam + δ + 1) ≤ tδ/8` and
`(β₀ - b) lam / 4 ≤ β₀ (lam - δ - h) - b (lam + δ + 2 h) - lam h - e`. -/
private theorem exists_tangentParameters_of_hasDerivAt {P : ℝ → ℝ} {β₀ γ b lam : ℝ}
    (hderiv : HasDerivAt P (-lam) β₀) (hlam : 0 < lam) (hb0 : 0 ≤ b) (hbβ₀ : b < β₀)
    (hβ₀γ : β₀ < γ) :
    ∃ δ t e h : ℝ, 0 < δ ∧ 0 < t ∧ 0 < e ∧ 0 < h ∧ δ ≤ lam / 4 ∧ h ≤ 1 ∧ h ≤ lam / 4 ∧
      h < t ∧ t < β₀ ∧ t < γ - β₀ ∧
      P (β₀ - t) - P β₀ - t * (lam + δ) ≤ -(t * δ / 2) ∧
      P (β₀ + t) - P β₀ + t * (lam - δ) ≤ -(t * δ / 2) ∧
      e ≤ t * δ / 16 ∧ h * (t + 2 * lam + δ + 1) ≤ t * δ / 8 ∧
      (β₀ - b) * lam / 4 ≤ β₀ * (lam - δ - h) - b * (lam + δ + 2 * h) - lam * h - e := by
  have hβ₀0 : 0 < β₀ := hb0.trans_lt hbβ₀
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (β₀ - b) * lam := ⟨_, rfl⟩
  have hD : 0 < D := hDdef ▸ mul_pos (by linarith) hlam
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (lam / 4) (D / (4 * (β₀ + b + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min (by linarith) (div_pos hD (by linarith))
  have hδlam : δ ≤ lam / 4 := hδdef ▸ min_le_left _ _
  have hδD : δ * (β₀ + b) ≤ D / 4 := by
    have h1 : δ ≤ D / (4 * (β₀ + b + 1)) := hδdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  obtain ⟨t, ⟨hslD, hslU⟩, ht0, htmin⟩ :=
    ((eventually_slack hderiv hδ).and
      (Ioo_mem_nhdsGT (lt_min hβ₀0 (by linarith : (0 : ℝ) < γ - β₀)))).exists
  have htβ₀ : t < β₀ := htmin.trans_le (min_le_left _ _)
  have htγ : t < γ - β₀ := htmin.trans_le (min_le_right _ _)
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = min (D / 4) (t * δ / 16) := ⟨_, rfl⟩
  have he : 0 < e := hedef ▸ lt_min (by linarith) (by positivity)
  have heD : e ≤ D / 4 := hedef ▸ min_le_left _ _
  have het : e ≤ t * δ / 16 := hedef ▸ min_le_right _ _
  have hN : 0 < 4 * (β₀ + lam + 2 * b + 1) := by linarith
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min (min 1 (lam / 4)) (min (min t (γ - β₀))
      (min (t * δ / (8 * (t + 2 * lam + δ + 1))) (D / (4 * (β₀ + lam + 2 * b + 1))))) :=
    ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := hc₁def ▸ lt_min (lt_min one_pos (by linarith))
    (lt_min (lt_min ht0 (by linarith)) (lt_min (by positivity) (div_pos hD hN)))
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = c₁ / 2 := ⟨_, rfl⟩
  have hh : 0 < h := hhdef ▸ half_pos hc₁
  have hhc : h < c₁ := hhdef ▸ half_lt_self hc₁
  rw [hc₁def] at hhc
  have hh1 : h ≤ 1 := hhc.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhlam : h ≤ lam / 4 := hhc.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hht : h < t :=
    hhc.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hhM : h * (t + 2 * lam + δ + 1) ≤ t * δ / 8 := by
    have h1 : h ≤ t * δ / (8 * (t + 2 * lam + δ + 1)) :=
      hhc.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hhD : h * (β₀ + lam + 2 * b) ≤ D / 4 := by
    have h1 : h ≤ D / (4 * (β₀ + lam + 2 * b + 1)) :=
      hhc.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ hN] at h1
    nlinarith
  refine ⟨δ, t, e, h, hδ, ht0, he, hh, hδlam, hh1, hhlam, hht, htβ₀, htγ, hslD, hslU,
    het, hhM, ?_⟩
  rw [← hDdef]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The grid reading is tight, read below the discovery exponent.** At priced rows on
a skeleton, where the census grows, a cyclic component is reachable from the start and the
strata converge to the pressure at every order of some interval below the discovery exponent,
every order below the discovery exponent is eventually below the RAW grid reading of every
parameter grid — hence below the certificate, `max 0` of it. The reading is taken at a
base order strictly below the discovery exponent at which the pressure is differentiable; nothing
is read at the discovery exponent or above it. -/
theorem eventually_le_certExponent_of_censusRegularBelow
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (g : WideningGrid)
    (hCR : G.CensusRegularBelow Q s) :
    ∀ β < G.discoveryExponent Q s, ∀ᶠ x in atTop,
      β ≤ WideningGrid.certExponent g (G.strataSum Q s) x := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hcyc := hCR.not_isAcyclicBelow
  obtain ⟨hγ0, hγ1, -, -⟩ :=
    Skeleton.discoveryExponent_root hQ hCR.censusGrowth_pos hcyc
  have hconvex := Skeleton.convexOn_realPressure hQ hcyc
  have hPpos : ∀ β : ℝ, 0 ≤ β → β < G.discoveryExponent Q s → 0 < G.realPressure Q s β := by
    intro β hβ0 hβγ
    refine GradedMass.apply_pos_of_lt_rootAt_zero
      (Skeleton.isPressure_realPressure hQ hCR.censusGrowth_pos) hβ0 ?_
    rwa [← Skeleton.discoveryExponent_eq_rootAt_zero hQ
      hCR.censusGrowth_pos hcyc]
  obtain ⟨ρ, hρ, hwin⟩ := hCR.strata_converge_below
  set γ : ℝ := G.discoveryExponent Q s
  have key : ∀ b : ℝ, 0 ≤ b → b < γ → ∀ᶠ x in atTop,
      b ≤ WideningGrid.certExponent g (G.strataSum Q s) x := by
    intro b hb0 hbγ
    -- a base order: above the target, inside the window, and a point of differentiability
    obtain ⟨β₀, hβ₀mem, hdiff⟩ :=
      ConvexOn.exists_differentiableAt_mem_Ioo_univ hconvex
        (show max b (γ - ρ) < γ from max_lt hbγ (by linarith))
    have hbβ₀ : b < β₀ := (le_max_left b (γ - ρ)).trans_lt hβ₀mem.1
    have hρβ₀ : γ - ρ < β₀ := (le_max_right b (γ - ρ)).trans_lt hβ₀mem.1
    have hβ₀γ : β₀ < γ := hβ₀mem.2
    have hβ₀0 : 0 < β₀ := hb0.trans_lt hbβ₀
    have hβ₀1 : β₀ < 1 := hβ₀γ.trans hγ1
    have hPb : 0 < G.realPressure Q s β₀ := hPpos β₀ hβ₀0.le hβ₀γ
    obtain ⟨lam, hderiv⟩ : ∃ lam : ℝ, HasDerivAt (G.realPressure Q s) (-lam) β₀ :=
      ⟨-deriv (G.realPressure Q s) β₀, by rw [neg_neg]; exact hdiff.hasDerivAt⟩
    have hlam : 0 < lam := by
      have hP1 : G.realPressure Q s 1 < 0 :=
        Skeleton.realPressure_one_neg_of_not_isAcyclicBelow hQ hcyc
      have hslope := hconvex.le_slope_of_hasDerivAt (Set.mem_univ β₀) (Set.mem_univ (1 : ℝ))
        hβ₀1 hderiv
      have hneg : slope (G.realPressure Q s) β₀ 1 < 0 := by
        rw [slope_def_field]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    -- the fixed parameters
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (β₀ - b) * lam := ⟨_, rfl⟩
    have hD : 0 < D := hDdef ▸ mul_pos (by linarith) hlam
    obtain ⟨δ, t, e, h, hδ, ht0, he, hh, hδlam, hh1, hhlam, hht, htβ₀, htγ, hslD, hslU,
        het, hhM, htan⟩ :=
      exists_tangentParameters_of_hasDerivAt hderiv hlam hb0 hbβ₀ hβ₀γ
    -- every order at which a stratum sum is read lies strictly below the discovery exponent
    have hbelow : β₀ - t < γ ∧ β₀ + t < γ ∧ β₀ + h < γ :=
      ⟨by linarith, by linarith, by linarith⟩
    -- the one order at which the strata are read from below lies inside the window
    obtain ⟨A, hgapsA, hconvA⟩ := hwin (β₀ + h) ⟨by linarith, hbelow.2.2⟩
    obtain ⟨Kg, hgaps⟩ := hgapsA
    have hPc₀ : G.realPressure Q s β₀ - lam * h ≤ G.realPressure Q s (β₀ + h) := by
      have h1 := hconvex.le_slope_of_hasDerivAt (Set.mem_univ β₀) (Set.mem_univ (β₀ + h))
        (by linarith : β₀ < β₀ + h) hderiv
      rw [slope_def_field, show β₀ + h - β₀ = h by ring, le_div_iff₀ hh] at h1
      linarith
    have hr : 0 < lam + δ + 2 * h := by linarith
    have hD' : D / 4 ≤ G.realPressure Q s β₀ - lam * h - e + β₀ * (lam - δ - h) -
        b * (lam + δ + 2 * h) := by
      rw [hDdef]
      linarith [hPb.le]
    -- the eventual bounds on the strata along the grades of the set
    have hlow := CensusCountingRegular.eventually_le_toReal_strataSum hQ hcyc hconvA he
    have hupD := CensusCountingRegular.eventually_toReal_strataSum_le hQ hcyc
      (β₀ - t) he
    have hupU := CensusCountingRegular.eventually_toReal_strataSum_le hQ hcyc
      (β₀ + t) he
    have hbig : ∀ᶠ n : ℕ in atTop, max (max (4 * Real.log 4 / (t * δ))
        ((Real.log 2 + b * (lam + δ + 2 * h) * ((Kg : ℝ) + 1)) / (D / 4))) 1 ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have hall : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 A,
        (Real.exp ((n : ℝ) * (G.realPressure Q s (β₀ + h) - e)) ≤
          (G.strataSum Q s n (β₀ + h)).toReal ∧
        (G.strataSum Q s n (β₀ - t)).toReal ≤
          Real.exp ((n : ℝ) * (G.realPressure Q s (β₀ - t) + e)) ∧
        (G.strataSum Q s n (β₀ + t)).toReal ≤
          Real.exp ((n : ℝ) * (G.realPressure Q s (β₀ + t) + e))) ∧
        max (max (4 * Real.log 4 / (t * δ))
          ((Real.log 2 + b * (lam + δ + 2 * h) * ((Kg : ℝ) + 1)) / (D / 4))) 1 ≤ (n : ℝ) := by
      filter_upwards [hlow, hupD.filter_mono inf_le_left, hupU.filter_mono inf_le_left,
        hbig.filter_mono inf_le_left] with n h1 h2 h3 h4
      exact ⟨⟨h1, h2, h3⟩, h4⟩
    rw [eventually_inf_principal, eventually_atTop] at hall
    obtain ⟨n₀, hn₀⟩ := hall
    -- the eventual conditions on the horizon
    obtain ⟨N₁, hN₁def⟩ : ∃ N₁ : ℕ, N₁ = ⌈max (1 / h) (max (t + 1) (δ + 1))⌉₊ := ⟨_, rfl⟩
    filter_upwards [g.K_tendsto.eventually_ge_atTop N₁,
      g.aMin_tendsto.eventually_lt_const hlam,
      g.aMax_tendsto.eventually_ge_atTop (lam + 1), eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop ((lam + δ + 2 * h) * ((n₀ : ℝ) + Kg))]
      with x hKx haMin haMax hx1 hlogx
    have hlogx0 : 0 < Real.log x := Real.log_pos hx1
    have haMin0 : 0 < g.aMin x := g.aMin_pos x hx1
    -- the refinement
    have hNk : (N₁ : ℝ) ≤ g.K x := by exact_mod_cast hKx
    have hkmax : max (1 / h) (max (t + 1) (δ + 1)) ≤ g.K x :=
      (hN₁def ▸ Nat.le_ceil _).trans hNk
    have hk1h : 1 / h ≤ g.K x := (le_max_left _ _).trans hkmax
    have hkt : t + 1 ≤ g.K x := ((le_max_left _ _).trans (le_max_right _ _)).trans hkmax
    have hkδ : δ + 1 ≤ g.K x := ((le_max_right _ _).trans (le_max_right _ _)).trans hkmax
    have hk : (0 : ℝ) < g.K x := by linarith
    have hinv : 1 / (g.K x : ℝ) ≤ h := by
      rw [div_le_iff₀ hk]
      rw [div_le_iff₀ hh] at hk1h
      linarith
    -- the grade
    obtain ⟨n, hnA, hn₀n, hrn, hlogub⟩ :=
      Nat.exists_mem_mul_le_and_le_mul_of_gaps hgaps hr (n₀ := n₀) (L := Real.log x)
        (by linarith)
    have hnle : (n : ℝ) ≤ Real.log x / (lam + δ + 2 * h) := by
      rw [le_div_iff₀ hr]; linarith
    obtain ⟨⟨hSlow, hSD, hSU⟩, hnbig⟩ := hn₀ n hn₀n hnA
    have hn4 : Real.log 4 ≤ (n : ℝ) * (t * δ / 4) := by
      have h1 : 4 * Real.log 4 / (t * δ) ≤ (n : ℝ) :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hnbig
      rw [div_le_iff₀ (mul_pos ht0 hδ)] at h1
      linarith
    have hnc : Real.log 2 + b * (lam + δ + 2 * h) * ((Kg : ℝ) + 1) ≤ (n : ℝ) * (D / 4) := by
      have h1 : (Real.log 2 + b * (lam + δ + 2 * h) * ((Kg : ℝ) + 1)) / (D / 4) ≤ (n : ℝ) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hnbig
      rw [div_le_iff₀ (by linarith)] at h1
      linarith
    have hn1' : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnbig
    -- the rounded tuple
    obtain ⟨p, hp, hpn, hβ1, hβ2, hu1, hu2, hu'1, hu'2, ha1, ha2, hδ1, hδ2⟩ :=
      exists_mem_gridTuples_near g hx1 (n := n) (by exact_mod_cast hn1')
        (hnle.trans (div_le_div_of_nonneg_left hlogx0.le haMin0 (by linarith))) hβ₀1.le
        hht htβ₀ hδ hinv (by linarith) (by linarith) haMin.le (by linarith)
    subst hpn
    obtain ⟨hq, hv⟩ := qualifies_and_le_value_of_basePressure (S := G.strataSum Q s) hx1
      (fun n β => Skeleton.strataSum_ne_top_of_isDrawnRows hQ s n β)
      (fun n => toReal_strataSum_antitone hQ s n) hβ₀0 hδ hδlam ht0 hh hh1 hhlam hht hb0
      hslD hslU hPc₀ het hhM hD' hβ1 hβ2 hu1 hu2 hu'1 hu'2 ha1 ha2 hδ1 hδ2 (by linarith) hn4
      hnc hrn hlogub hSlow hSD hSU
    exact hv.trans (WideningGrid.value_le_certExponent hp hq)
  intro b hb
  rcases le_or_gt 0 b with hb0 | hb0
  · exact key b hb0 hb
  · exact (key 0 le_rfl hγ0).mono fun x hx => hb0.le.trans hx

/-- **A tuple near the tangent parameters qualifies and certifies nearly the target.** Let the
strata `S` be finite and decreasing in the order. Fix positive parameters `γ, δ, t, h` with `δ, h ≤
lam / 4`, `h < t`, `h ≤ 1`, the two Chernoff slacks `Pd − t(lam+δ) ≤ −tδ/2`, `Pu + t(lam−δ) ≤ −tδ/2`
at the shifted orders and `P₀ ≥ −lam·h` at the order `γ + h`, where the strata at grade `n` satisfy
`S_n(γ+h) ≥ e^{n(P₀−e)}`, `S_n(γ∓t) ≤ e^{n(P∓+e)}`. A tuple of grade `n` whose parameters are `(γ,
t, t, lam, δ)` up to `h` in the directions of the rounding, at a horizon `e^{rn} ≤ x ≤ e^{r(n+κ+1)}`
with `r = lam + δ + 2h`, qualifies, and its value is at least `b` once the grade is large against
`b`, `κ` and the slack `D`. Here `x > 1`, `b ≥ 0`, `log 4 ≤ n·tδ/4`, `e ≤ tδ/16`, `h(t + 2lam + δ +
1) ≤ tδ/8` and `D/4 ≤ −lam·h − e + γ(lam − δ − h) − b(lam + δ + 2h)`. -/
theorem qualifies_and_le_value {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} (hx : 1 < x)
    (hfin : ∀ n β, S n β ≠ ⊤) (hanti : ∀ n, Antitone fun β => (S n β).toReal)
    {γ lam δ t h e b D κ Pd Pu P₀ : ℝ} (hγ0 : 0 < γ) (hδ : 0 < δ) (hδlam : δ ≤ lam / 4)
    (ht0 : 0 < t) (hh : 0 < h) (hh1 : h ≤ 1) (hhlam : h ≤ lam / 4) (hht : h < t) (hb0 : 0 ≤ b)
    (hslD : Pd - t * (lam + δ) ≤ -(t * δ / 2)) (hslU : Pu + t * (lam - δ) ≤ -(t * δ / 2))
    (hP₀ : -(lam * h) ≤ P₀) (he : e ≤ t * δ / 16)
    (hhM : h * (t + 2 * lam + δ + 1) ≤ t * δ / 8)
    (hD : D / 4 ≤ -(lam * h) - e + γ * (lam - δ - h) - b * (lam + δ + 2 * h))
    {p : WideningGrid.Tuple} (hβ1 : γ ≤ p.β) (hβ2 : p.β ≤ γ + h) (hu1 : t - h ≤ p.u)
    (hu2 : p.u ≤ t) (hu'1 : t ≤ p.u') (hu'2 : p.u' ≤ t + h) (ha1 : lam ≤ p.a)
    (ha2 : p.a ≤ lam + h) (hδ1 : δ ≤ p.δ) (hδ2 : p.δ ≤ δ + h)
    (hn0 : (0 : ℝ) ≤ p.n) (hn4 : Real.log 4 ≤ p.n * (t * δ / 4))
    (hnc : Real.log 2 + b * (lam + δ + 2 * h) * (κ + 1) ≤ p.n * (D / 4))
    (hrn : (lam + δ + 2 * h) * p.n ≤ Real.log x)
    (hlogub : Real.log x ≤ (lam + δ + 2 * h) * (p.n + κ + 1))
    (hS₀ : Real.exp (p.n * (P₀ - e)) ≤ (S p.n (γ + h)).toReal)
    (hSd : (S p.n (γ - t)).toReal ≤ Real.exp (p.n * (Pd + e)))
    (hSu : (S p.n (γ + t)).toReal ≤ Real.exp (p.n * (Pu + e))) :
    WideningGrid.Qualifies S x p ∧ b ≤ WideningGrid.value S x p :=
  qualifies_and_le_value_of_basePressure (Pb := 0) hx hfin hanti hγ0 hδ hδlam ht0 hh hh1 hhlam hht
    hb0 (by simpa using hslD) (by simpa using hslU) (by simpa using hP₀) he hhM
    (by simpa using hD) hβ1 hβ2 hu1 hu2 hu'1 hu'2 ha1 ha2 hδ1 hδ2 hn0 hn4 hnc hrn hlogub hS₀
    hSd hSu

/-- **The Chernoff argument is tight under census regularity.** At priced rows on a
skeleton, where the census is regular, every order below the discovery exponent is
eventually below the raw grid reading of every widening grid — hence, flooring only raising it,
below the certificate too (`CertificateFloor.eventually_le_flooredCertExponent`). -/
theorem eventually_le_certExponent (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (g : WideningGrid) (hCR : G.CensusRegular Q s) :
    ∀ β < G.discoveryExponent Q s, ∀ᶠ x in atTop,
      β ≤ WideningGrid.certExponent g (G.strataSum Q s) x := by
  refine eventually_le_certExponent_of_censusRegularBelow hQ s g ?_
  obtain ⟨h1, h2, h3, I, hI, A, hA, hc⟩ := hCR
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 hI
  refine ⟨h1, h2, ρ, hρ, fun β hβ => ⟨A, hA, hc β (hsub ?_)⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩

end Tightness

end WideningCertificate

end PricedGrammars

end TightnessBelowRoot

section FlooredCertificate

open Filter

open scoped ENNReal

namespace PricedGrammars

namespace CertificateFloor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The floored certificate is tight under census regularity.** At priced rows, every order below
the discovery exponent is eventually below the certificate. This is the tightness of the raw reading
raised by the floor; no asymptotic work is redone. -/
theorem eventually_le_flooredCertExponent
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (g : WideningGrid) (hreg : G.CensusRegular Q s)
    (β : ℝ) (hβ : β < G.discoveryExponent Q s) :
    ∀ᶠ x in atTop, β ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x :=
  WideningGrid.eventually_le_flooredCertExponent_of_eventually_le g _
    (WideningCertificate.eventually_le_certExponent hQ s g hreg β hβ)

end CertificateFloor

end PricedGrammars

end FlooredCertificate

section FlooredTightness

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The floored certificate is tight, with no regularity hypothesis.** Where the census grows, the
completed returns of a lowest dominant component carry its growth rate, which gives regularity at
the orders below the discovery exponent, and the tightness then bounds the unfloored reading, whence
the floored one. Where the census does not grow the discovery exponent is zero and the floored
reading is nonnegative at every horizon. Here `G` is productive and `Q` priced rows. -/
theorem eventually_le_flooredCertExponent_of_isDrawnRows (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (g : WideningGrid) :
    ∀ β < G.discoveryExponent Q s, ∀ᶠ x in atTop,
      β ≤ g.flooredCertExponent (G.strataSum Q s) x := by
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  rcases lt_or_ge 0 (G.censusGrowth Q s) with hgrow | hdeg
  · intro β hβ
    exact g.eventually_le_flooredCertExponent_of_eventually_le (G.strataSum Q s)
      (WideningCertificate.eventually_le_certExponent_of_censusRegularBelow hQ s g
        (G.censusRegularBelow_of_linearDominant hprod Q hQ s
          (G.linearDominantReturnSumFloor hprod Q hQ s) hgrow
          (G.not_isAcyclicBelow_of_censusGrowth_pos hQ hgrow)) β hβ)
  · rw [G.discoveryExponent_eq_zero_of_censusGrowth_nonpos hQ hdeg]
    intro β hβ
    exact Eventually.of_forall fun x =>
      hβ.le.trans (g.flooredCertExponent_nonneg (G.strataSum Q s) x)

end Skeleton

end PricedGrammars

end FlooredTightness
