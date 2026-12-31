/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PricedGrammars.Countable.RowEntropy
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The rule-local readings of a priced row on countable skeletons

At a share profile `sp` and a solved charge `x` (a fixed point of the charged operator, finite and
positive at every rule), the row of the priced law at a rule `R` is
`P(p|R) = sp_p·x(R)/γ_x(p)`, with `x(R) = (Σ_p sp_p/γ_x(p))⁻¹`. The identities that read only this
row and this equation carry to a countable row, with no exactness and no floor: the priced average
of the production charges, the covariance as the solved charge times a share
gap, the row entropy in pricing form and its divergence from the shares, and the Rényi entropies
of the row as power means of the ratios `sp_p/γ_x(p)`.

## Main definitions

* `CountableSkeleton.pricedAvg` — the average `Σ_p Q(p|R)·g(p)` of a real function of the
  production under a row `Q` (the priced average at a pricing output, the share average at a
  profile).
* `CountableSkeleton.pricedCov` — the covariance of two functions under a row.
* `CountableSkeleton.shareGap` — `ū^sp_R(g) − ⟨g⟩_R`, the share average minus the priced average.
* `CountableSkeleton.sharePowerMean` — `(Σ_p (sp_p/γ_x(p))^α)^{−1/α}`, the power mean of order
  `−α` in profile normalisation.
* `CountableSkeleton.rowRenyiEntropy` — `ln(Σ_p Q(p|R)^α)/(1 − α)`, the row entropy at `α = 1`.
* `CountableSkeleton.rowMinEntropy` — `−ln sup_p Q(p|R)`.

## Main results

All at a share profile and a solved charge, at a rule `R`, with `P` the pricing output:
* `CountableSkeleton.pricedAvg_prodCharge_mul` — `⟨γ_x(·)·g⟩_R = x(R)·ū^sp_R(g)`; no summability.
* `CountableSkeleton.pricedAvg_prodCharge` — `⟨γ_x(·)⟩_R = x(R)`.
* `CountableSkeleton.toReal_eq_inv_tsum_div` — `x(R) = (Σ_p sp_p/γ_x(p))⁻¹`, the share-weighted
  harmonic mean.
* `CountableSkeleton.pricedCov_prodCharge_eq_shareGap` — `Cov_R(γ_x(·), g) = x(R)·Gap_R(g)`; no
  summability.
* `CountableSkeleton.rowEntropy_eq` — `H_R = ⟨ln γ_x(·)⟩_R − ⟨ln sp⟩_R − ln x(R)`, where
  `P·ln γ_x(·)` and `P·ln sp` are summable (`CountableSkeleton.rowEntropy_ne_top`: `H_R` is then
  finite); `H_R` is `CountableSkeleton.rowEntropy`, read as a real number.
* `CountableSkeleton.tsum_mul_log_div_eq` — `KL(P(·|R) ‖ sp) = ln x(R) − ⟨ln γ_x(·)⟩_R`, where
  `P·ln γ_x(·)` is summable, and `CountableSkeleton.rowEntropy_eq_neg_sub` —
  `H_R = −⟨ln sp⟩_R − KL(P(·|R) ‖ sp)`, where `P·ln sp` is summable too.
* `CountableSkeleton.tsum_mul_log_div_nonneg` — `KL ≥ 0`, zero iff `γ_x(p) = x(R)` at every
  production of `R`, where `P·ln γ_x(·)` is summable.
* `CountableSkeleton.sharePowerMean_one` — `pm_{−1} = x(R)`;
  `CountableSkeleton.rowRenyiEntropy_eq` — `H_α(R) = (α/(1 − α))·ln(pm_{−1}/pm_{−α})` for
  `α > 0`, `α ≠ 1`, where `Σ_p (sp_p/γ_x(p))^α` converges;
  `CountableSkeleton.rowMinEntropy_eq` — `H_∞(R) = −ln x(R) − ln sup_p sp_p/γ_x(p)`.
* `CountableSkeleton.ruleLocalReadings` — the above, packaged, with the contribution identity
  `P(p|R)·γ_x(p) = sp_p·x(R)`.

## Modeling decisions

* **Real values.** The row, the shares, `x` and `γ_x` live in `[0, ∞]`; the readings are real and
  read their `toReal`, exact here because every value is finite and the row's values positive.
* **Series.** Averages are real series `∑'`; a series that does not converge is `0`. The
  identities of the averages hold termwise and need no summability; the entropy identities split a
  series and carry the summability of `P·ln γ_x(·)` (and of `P·ln sp`) as hypotheses ("wherever its
  sums converge"); the Rényi identity carries the convergence of `Σ_p (sp_p/γ_x(p))^α` (automatic
  for `α ≥ 1`).
* **Profile normalisation.** The shares sum to one on each row, so the share average is the
  average under the profile and the finite factor `n_R` of the averages at a rule with finitely many
  productions, power means and entropy bound `ln n_R` is divided out; at a rule with finitely many
  productions `n_R·sp` is the finite share vector. The divergence of the row from the shares and the
  bound `H_R ≤ −⟨ln sp⟩_R` replace the bound `H_R ≤ ln n_R`, which reads `n_R` and is empty on a
  rule with infinitely many productions.

## Scope

* No productivity, floor or exactness is used: these are rule-local.
* The monotonicity of `α ↦ H_α(R)` and the comparison with `H_∞` at a rule with countably many
  productions are not proved here, nor the bound `H_R ≤ ln n_R` at a rule with finitely many
  productions.
* The readings that identify `x` with the law's expected charge are not rule-local and are in
  `CountableSkeleton.exactnessReadings`.

## Tags

countable skeleton, priced row, priced average, share gap, covariance, row entropy, divergence,
Rényi entropy, power mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The average of a real function of the production under a row** `Q` at `R`:
`Σ_p Q(p|R)·g(p)`. At a pricing output it is the priced average `⟨g⟩_R`; at a share profile it is
the share average `ū^sp_R(g)`. JUNK VALUE: `0` when the series is not summable. -/
def pricedAvg (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (g : G.Production R → ℝ) : ℝ :=
  ∑' p, (Q R p).toReal * g p

/-- **The covariance under a row**: `⟨f g⟩_R − ⟨f⟩_R ⟨g⟩_R`. Inherits the junk value of
`CountableSkeleton.pricedAvg` in each of its three averages. -/
def pricedCov (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (f g : G.Production R → ℝ) : ℝ :=
  G.pricedAvg Q R (fun p => f p * g p) - G.pricedAvg Q R f * G.pricedAvg Q R g

/-- **The share gap** `Gap_R(g) = ū^sp_R(g) − ⟨g⟩_R`: the share average minus the priced average
under the pricing output at `x`. Inherits the junk value of `CountableSkeleton.pricedAvg` in both
averages. -/
def shareGap (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞)
    (R : V) (g : G.Production R → ℝ) : ℝ :=
  G.pricedAvg sp R g - G.pricedAvg (G.pricingOutput γ sp x) R g

/-- **The share power mean of order `−α`** in profile normalisation:
`(Σ_p (sp_p/γ_x(p))^α)^{−1/α}`; at `α = 1` it is the share-weighted harmonic mean. JUNK VALUES: `0`
at `α ≠ 0` when the series is not summable, and `1` at `α = 0`. -/
def sharePowerMean (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (α : ℝ) (R : V) : ℝ :=
  (∑' p : G.Production R, ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α) ^ (-α⁻¹)

/-- **The Rényi entropy of order `α` of a row**: `ln(Σ_p Q(p|R)^α)/(1 − α)`, and the row entropy
at `α = 1`. JUNK VALUES: `0` at `α = 1` when the row entropy is infinite, and `0` at `α ≠ 1` when
the series is not summable. -/
def rowRenyiEntropy (Q : ∀ R, G.Production R → ℝ≥0∞) (α : ℝ) (R : V) : ℝ :=
  if α = 1 then (G.rowEntropy Q R).toReal else Real.log (∑' p, (Q R p).toReal ^ α) / (1 - α)

/-- **The min-entropy of a row**: `−ln sup_p Q(p|R)`. JUNK VALUE: `0` when the entries are unbounded
or all read `0`; neither happens at the row of a law. -/
def rowMinEntropy (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ :=
  -Real.log (⨆ p, (Q R p).toReal)

variable {G} {γ : ∀ R, G.Production R → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### The row in real numbers -/

/-- The real reading of the row entropy: for a row with values at most one, the real number of
`CountableSkeleton.rowEntropy` is the real series `Σ_p −Q(p|R) ln Q(p|R)` (both `0` when the series
diverges). -/
theorem toReal_rowEntropy {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hQ : ∀ p, (Q R p).toReal ≤ 1) :
    (G.rowEntropy Q R).toReal = ∑' p, Real.negMulLog (Q R p).toReal := by
  have h0 : ∀ p, 0 ≤ Real.negMulLog (Q R p).toReal := fun p =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (hQ p)
  rw [rowEntropy]
  by_cases hs : Summable fun p => Real.negMulLog (Q R p).toReal
  · rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.toReal_ofReal (tsum_nonneg h0)]
  · rw [tsum_eq_zero_of_not_summable hs]
    by_contra hne
    refine hs ?_
    have := ENNReal.summable_toReal (f := fun p => ENNReal.ofReal (Real.negMulLog (Q R p).toReal))
      (fun h => hne (by rw [h, ENNReal.toReal_top]))
    simpa [ENNReal.toReal_ofReal (h0 _)] using this

/-- A row with values at most one whose real entropy series converges has finite entropy. -/
theorem rowEntropy_ne_top_of_summable {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hQ : ∀ p, (Q R p).toReal ≤ 1) (hs : Summable fun p => Real.negMulLog (Q R p).toReal) :
    G.rowEntropy Q R ≠ ⊤ := by
  have h0 : ∀ p, 0 ≤ Real.negMulLog (Q R p).toReal := fun p =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (hQ p)
  rw [rowEntropy, ← ENNReal.ofReal_tsum_of_nonneg h0 hs]
  exact ENNReal.ofReal_ne_top

/-- The real contribution identity: `P(p|R)·γ_x(p) = sp_p·x(R)`. Here `x` is a solved charge at the
shares `sp` and `P` the pricing output at `x`. -/
theorem IsSolvedCharge.toReal_pricingOutput_mul (hx : G.IsSolvedCharge γ sp x) {R : V}
    (p : G.Production R) :
    (G.pricingOutput γ sp x R p).toReal * (G.prodCharge γ x p).toReal =
      (sp R p).toReal * (x R).toReal := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hx.pricingOutput_mul_prodCharge p]

/-- The real solved charge through a production is positive at a share profile. -/
theorem IsSolvedCharge.toReal_prodCharge_pos (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) {R : V} (p : G.Production R) :
    0 < (G.prodCharge γ x p).toReal :=
  ENNReal.toReal_pos (hx.prodCharge_ne_zero (hsp.1 R p).1.ne') (prodCharge_ne_top γ hx.ne_top p)

/-- The real row of the priced law: `P(p|R) = sp_p·x(R)/γ_x(p)`. Here `sp` is a share profile and
`x` a solved charge at it. -/
theorem IsSolvedCharge.toReal_pricingOutput (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) {R : V} (p : G.Production R) :
    (G.pricingOutput γ sp x R p).toReal =
      (sp R p).toReal * (x R).toReal / (G.prodCharge γ x p).toReal := by
  rw [eq_div_iff (hx.toReal_prodCharge_pos hsp p).ne', hx.toReal_pricingOutput_mul p]

/-- The real shares of a profile sum to one on a row. -/
theorem IsShareProfile.tsum_toReal (hsp : G.IsShareProfile sp) (R : V) :
    ∑' p, (sp R p).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun p => (hsp.1 R p).2]
  have h := hsp.2 R
  rw [shareScale_apply] at h
  rw [h, ENNReal.toReal_one]

/-- The real row of the priced law is at most one. Here `x` is a solved charge at the shares `sp`.
-/
theorem IsSolvedCharge.toReal_pricingOutput_le_one (hx : G.IsSolvedCharge γ sp x) {R : V}
    (p : G.Production R) : (G.pricingOutput γ sp x R p).toReal ≤ 1 := by
  have h := tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact h ▸ ENNReal.le_tsum p)

/-! ### Averages and the share gap -/

/-- **The priced average of the production charges times a function** is the solved charge times the
share average: `⟨γ_x(·)·g⟩_R = x(R)·ū^sp_R(g)`. Here `x` is a solved charge at the shares `sp`. -/
theorem pricedAvg_prodCharge_mul (hx : G.IsSolvedCharge γ sp x) (R : V)
    (g : G.Production R → ℝ) :
    G.pricedAvg (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal * g p) =
      (x R).toReal * G.pricedAvg sp R g := by
  rw [pricedAvg, pricedAvg, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [← mul_assoc, hx.toReal_pricingOutput_mul p]
  ring

/-- **The priced average of the production charges is the solved charge**: `⟨γ_x(·)⟩_R = x(R)`. Here
`sp` is a share profile and `x` a solved charge at it. -/
theorem pricedAvg_prodCharge (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    (R : V) :
    G.pricedAvg (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal) =
      (x R).toReal := by
  have h := pricedAvg_prodCharge_mul hx R (fun _ => 1)
  simp only [mul_one] at h
  rw [h, pricedAvg]
  simp only [mul_one]
  rw [hsp.tsum_toReal R, mul_one]

/-- **The fixed-point equation in real numbers**: `x(R) = (Σ_p sp_p/γ_x(p))⁻¹`, the share-weighted
harmonic mean of the production charges. Here `sp` is a share profile and `x` a solved charge at it.
-/
theorem toReal_eq_inv_tsum_div (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    (R : V) :
    (x R).toReal = (∑' p, (sp R p).toReal / (G.prodCharge γ x p).toReal)⁻¹ := by
  have h := congrFun hx.fixed R
  rw [chargedPhiAtShares_apply] at h
  rw [← h, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq fun p =>
    ENNReal.div_ne_top (hsp.1 R p).2 (hx.prodCharge_ne_zero (hsp.1 R p).1.ne')]
  simp_rw [ENNReal.toReal_div]

/-- **The covariance with the production charges is the solved charge times the share gap**:
`Cov_R(γ_x(·), g) = x(R)·Gap_R(g)`. Here `sp` is a share profile and `x` a solved charge at it. -/
theorem pricedCov_prodCharge_eq_shareGap (hx : G.IsSolvedCharge γ sp x)
    (hsp : G.IsShareProfile sp) (R : V) (g : G.Production R → ℝ) :
    G.pricedCov (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal) g =
      (x R).toReal * G.shareGap γ sp x R g := by
  rw [pricedCov, pricedAvg_prodCharge_mul hx R g, pricedAvg_prodCharge hx hsp R, shareGap]
  ring

/-! ### The row entropy in pricing form -/

/-- The logarithm of the priced row: `ln P(p|R) = ln sp_p + ln x(R) − ln γ_x(p)`. Here `sp` is a
share profile and `x` a solved charge at it. -/
theorem log_toReal_pricingOutput (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    {R : V} (p : G.Production R) :
    Real.log (G.pricingOutput γ sp x R p).toReal =
      Real.log (sp R p).toReal + Real.log (x R).toReal -
        Real.log (G.prodCharge γ x p).toReal := by
  have hs : 0 < (sp R p).toReal := ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2
  have hxr : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  rw [hx.toReal_pricingOutput hsp p, Real.log_div (mul_pos hs hxr).ne'
    (hx.toReal_prodCharge_pos hsp p).ne', Real.log_mul hs.ne' hxr.ne']

/-- The entropy terms of the priced row split: `−P ln P = P ln γ_x(·) − P ln sp − P ln x(R)`. Here
`sp` is a share profile and `x` a solved charge at it. -/
theorem negMulLog_toReal_pricingOutput (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    {R : V} (p : G.Production R) :
    Real.negMulLog (G.pricingOutput γ sp x R p).toReal =
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal -
        (G.pricingOutput γ sp x R p).toReal * Real.log (sp R p).toReal -
        (G.pricingOutput γ sp x R p).toReal * Real.log (x R).toReal := by
  rw [Real.negMulLog, log_toReal_pricingOutput hx hsp p]
  ring

/-- **The priced row has finite entropy** where `P·ln γ_x(·)` and `P·ln sp` are summable on the row.
Here `sp` is a share profile and `x` a solved charge at it. -/
theorem rowEntropy_ne_top (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) {R : V}
    (hw : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal)
    (hs : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (sp R p).toReal) :
    G.rowEntropy (G.pricingOutput γ sp x) R ≠ ⊤ := by
  have hP : Summable fun p : G.Production R => (G.pricingOutput γ sp x R p).toReal :=
    ENNReal.summable_toReal (by
      rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)]
      exact ENNReal.one_ne_top)
  refine rowEntropy_ne_top_of_summable (fun p => hx.toReal_pricingOutput_le_one p) ?_
  exact ((hw.sub hs).sub (hP.mul_right _)).congr fun p =>
    (negMulLog_toReal_pricingOutput hx hsp p).symm

/-- **The row entropy in pricing form**: `H_R = ⟨ln γ_x(·)⟩_R − ⟨ln sp⟩_R − ln x(R)` (as a real
number), where `P·ln γ_x(·)` and `P·ln sp` are summable on the row. Here `sp` is a share profile and
`x` a solved charge at it. -/
theorem rowEntropy_eq (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) {R : V}
    (hw : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal)
    (hs : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (sp R p).toReal) :
    (G.rowEntropy (G.pricingOutput γ sp x) R).toReal =
      G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (G.prodCharge γ x p).toReal) -
        G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (sp R p).toReal) -
        Real.log (x R).toReal := by
  have hP : Summable fun p : G.Production R => (G.pricingOutput γ sp x R p).toReal :=
    ENNReal.summable_toReal (by
      rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)]
      exact ENNReal.one_ne_top)
  have hc : ∑' p : G.Production R,
      (G.pricingOutput γ sp x R p).toReal * Real.log (x R).toReal = Real.log (x R).toReal := by
    rw [tsum_mul_right, hx.tsum_toReal_pricingOutput R, one_mul]
  rw [toReal_rowEntropy (fun p => hx.toReal_pricingOutput_le_one p), pricedAvg, pricedAvg, ← hc,
    ← hw.tsum_sub hs, ← (hw.sub hs).tsum_sub (hP.mul_right _)]
  exact tsum_congr fun p => negMulLog_toReal_pricingOutput hx hsp p

/-- **The divergence of the priced row from the shares**:
`Σ_p P(p|R) ln(P(p|R)/sp_p) = ln x(R) − ⟨ln γ_x(·)⟩_R`, where `P·ln γ_x(·)` is summable on the row.
Here `sp` is a share profile and `x` a solved charge at it. -/
theorem tsum_mul_log_div_eq (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) {R : V}
    (hw : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal) :
    ∑' p, (G.pricingOutput γ sp x R p).toReal *
        Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) =
      Real.log (x R).toReal -
        G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (G.prodCharge γ x p).toReal) := by
  have hP : Summable fun p : G.Production R => (G.pricingOutput γ sp x R p).toReal :=
    ENNReal.summable_toReal (by
      rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)]
      exact ENNReal.one_ne_top)
  have hc : ∑' p : G.Production R,
      (G.pricingOutput γ sp x R p).toReal * Real.log (x R).toReal = Real.log (x R).toReal := by
    rw [tsum_mul_right, hx.tsum_toReal_pricingOutput R, one_mul]
  rw [pricedAvg, ← hc, ← (hP.mul_right _).tsum_sub hw]
  refine tsum_congr fun p => ?_
  have hs : 0 < (sp R p).toReal := ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2
  have hpos : 0 < (G.pricingOutput γ sp x R p).toReal := by
    rw [hx.toReal_pricingOutput hsp p]
    exact div_pos (mul_pos hs (ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)))
      (hx.toReal_prodCharge_pos hsp p)
  rw [Real.log_div hpos.ne' hs.ne', log_toReal_pricingOutput hx hsp p]
  ring

/-- **The row entropy is the cross term minus the divergence**:
`H_R = −⟨ln sp⟩_R − Σ_p P(p|R) ln(P(p|R)/sp_p)`, where `P·ln γ_x(·)` and `P·ln sp` are summable.
Here `sp` is a share profile and `x` a solved charge at it. -/
theorem rowEntropy_eq_neg_sub (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) {R : V}
    (hw : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal)
    (hs : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (sp R p).toReal) :
    (G.rowEntropy (G.pricingOutput γ sp x) R).toReal =
      -G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (sp R p).toReal) -
        ∑' p, (G.pricingOutput γ sp x R p).toReal *
          Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) := by
  rw [rowEntropy_eq hx hsp hw hs, tsum_mul_log_div_eq hx hsp hw]
  ring

/-- **The divergence of the priced row from the shares is nonnegative, and zero exactly when the
solved charge through every production of the rule is `x(R)`**, where `P·ln γ_x(·)` is summable on
the row: so `H_R ≤ −⟨ln sp⟩_R`, with equality iff `γ_x(p) = x(R)` on `R`. Here `sp` is a share
profile and `x` a solved charge at it. -/
theorem tsum_mul_log_div_nonneg (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp)
    {R : V} (hw : Summable fun p : G.Production R =>
      (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal) :
    0 ≤ ∑' p, (G.pricingOutput γ sp x R p).toReal *
        Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) ∧
      (∑' p, (G.pricingOutput γ sp x R p).toReal *
          Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) = 0 ↔
        ∀ p : G.Production R, (G.prodCharge γ x p).toReal = (x R).toReal) := by
  set P := fun p : G.Production R => (G.pricingOutput γ sp x R p).toReal
  set s := fun p : G.Production R => (sp R p).toReal
  have hs0 : ∀ p, 0 < s p := fun p => ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2
  have hxr : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  have hP0 : ∀ p, 0 < P p := fun p => by
    simp only [P]
    rw [hx.toReal_pricingOutput hsp p]
    exact div_pos (mul_pos (hs0 p) hxr) (hx.toReal_prodCharge_pos hsp p)
  have hPsum : Summable P := ENNReal.summable_toReal (by
    rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)]
    exact ENNReal.one_ne_top)
  have hssum : Summable s := ENNReal.summable_toReal (by
    rw [← shareScale_apply, hsp.2 R]; exact ENNReal.one_ne_top)
  have hterm : ∀ p, P p * Real.log (P p / s p) =
      P p * Real.log (x R).toReal - P p * Real.log (G.prodCharge γ x p).toReal := fun p => by
    simp only [P, s]
    rw [Real.log_div (hP0 p).ne' (hs0 p).ne', log_toReal_pricingOutput hx hsp p]
    ring
  have hKLsum : Summable fun p => P p * Real.log (P p / s p) := by
    simp_rw [hterm]; exact (hPsum.mul_right _).sub hw
  have hlow : ∀ p, P p - s p ≤ P p * Real.log (P p / s p) := fun p => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hs0 p) (hP0 p))
    have h2 : Real.log (P p / s p) = -Real.log (s p / P p) := by rw [← Real.log_inv, inv_div]
    have : P p * (s p / P p - 1) = s p - P p := by field_simp [(hP0 p).ne']
    rw [h2]
    nlinarith [hP0 p]
  have hsum0 : ∑' p, (P p - s p) = 0 := by
    rw [hPsum.tsum_sub hssum, hx.tsum_toReal_pricingOutput R, hsp.tsum_toReal R, sub_self]
  have hiff : ∀ p, P p = s p ↔ (G.prodCharge γ x p).toReal = (x R).toReal := fun p => by
    have hPw : P p * (G.prodCharge γ x p).toReal = s p * (x R).toReal :=
      hx.toReal_pricingOutput_mul p
    constructor
    · intro h; rw [h] at hPw; exact mul_left_cancel₀ (hs0 p).ne' hPw
    · intro h; rw [h] at hPw; exact mul_right_cancel₀ hxr.ne' hPw
  refine ⟨hsum0 ▸ (hPsum.sub hssum).tsum_le_tsum hlow hKLsum, ⟨fun h0 => ?_, fun h => ?_⟩⟩
  · by_contra hne
    push Not at hne
    obtain ⟨q, hq⟩ := hne
    have hneq : P q ≠ s q := fun h => hq ((hiff q).mp h)
    have hstrict : P q - s q < P q * Real.log (P q / s q) := by
      have h := Real.log_lt_sub_one_of_pos (div_pos (hs0 q) (hP0 q))
        (by rw [Ne, div_eq_one_iff_eq (hP0 q).ne']; exact fun h' => hneq h'.symm)
      have h2 : Real.log (P q / s q) = -Real.log (s q / P q) := by rw [← Real.log_inv, inv_div]
      have : P q * (s q / P q - 1) = s q - P q := by field_simp [(hP0 q).ne']
      rw [h2]
      nlinarith [hP0 q]
    have := (hPsum.sub hssum).tsum_lt_tsum hlow hstrict hKLsum
    rw [hsum0, h0] at this
    exact lt_irrefl _ this
  · have : ∀ p, P p * Real.log (P p / s p) = 0 := fun p => by
      rw [(hiff p).mpr (h p), div_self (hs0 p).ne', Real.log_one, mul_zero]
    exact (tsum_congr this).trans tsum_zero

/-! ### The Rényi ladder as power means -/

/-- **The power mean of order `−1` is the solved charge**: `pm_{−1}(R) = x(R)`. Here `sp` is a share
profile and `x` a solved charge at it. -/
theorem sharePowerMean_one (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) (R : V) :
    G.sharePowerMean γ sp x 1 R = (x R).toReal := by
  rw [sharePowerMean, toReal_eq_inv_tsum_div hx hsp R, inv_one, Real.rpow_neg_one]
  simp only [Real.rpow_one]

/-- **The Rényi entropy of the priced row as a ratio of power means**: for `α > 0`, `α ≠ 1`, where
`Σ_p (sp_p/γ_x(p))^α` converges, `H_α(R) = (α/(1 − α))·ln(pm_{−1}(R)/pm_{−α}(R))`. Here `sp` is a
share profile and `x` a solved charge at it. -/
theorem rowRenyiEntropy_eq (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) {R : V}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hsum : Summable fun p : G.Production R =>
      ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α) :
    G.rowRenyiEntropy (G.pricingOutput γ sp x) α R =
      α / (1 - α) * Real.log (G.sharePowerMean γ sp x 1 R / G.sharePowerMean γ sp x α R) := by
  have hxr : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  set S := ∑' p : G.Production R, ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α with hS
  have hterm : ∀ p : G.Production R, 0 < ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α :=
    fun p => Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2)
      (hx.toReal_prodCharge_pos hsp p)) α
  have hS0 : 0 < S := by
    obtain ⟨p⟩ := G.nonempty R
    exact hsum.tsum_pos (fun q => (hterm q).le) p (hterm p)
  have hrow : ∑' p, (G.pricingOutput γ sp x R p).toReal ^ α = (x R).toReal ^ α * S := by
    rw [hS, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [hx.toReal_pricingOutput hsp p, mul_comm (sp R p).toReal, mul_div_assoc,
      Real.mul_rpow hxr.le (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [rowRenyiEntropy, if_neg hα1, hrow, sharePowerMean_one hx hsp R, sharePowerMean, ← hS,
    Real.log_mul (Real.rpow_pos_of_pos hxr α).ne' hS0.ne', Real.log_rpow hxr,
    Real.log_div hxr.ne' (Real.rpow_pos_of_pos hS0 _).ne', Real.log_rpow hS0]
  have h1 : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  field_simp
  ring

/-- **The min-entropy of the priced row**: `H_∞(R) = −ln x(R) − ln sup_p sp_p/γ_x(p)` (in the finite
normalisation, `ln(min_p γ_x(p)/sp_p) − ln x(R)`). Here `sp` is a share profile and `x` a solved
charge at it. -/
theorem rowMinEntropy_eq (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) (R : V) :
    G.rowMinEntropy (G.pricingOutput γ sp x) R =
      -Real.log (x R).toReal -
        Real.log (⨆ p, (sp R p).toReal / (G.prodCharge γ x p).toReal) := by
  have hxr : 0 < (x R).toReal := ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  have hq : ∀ p : G.Production R, 0 < (sp R p).toReal / (G.prodCharge γ x p).toReal :=
    fun p => div_pos (ENNReal.toReal_pos (hsp.1 R p).1.ne' (hsp.1 R p).2)
      (hx.toReal_prodCharge_pos hsp p)
  have hrow : ∀ p : G.Production R, (G.pricingOutput γ sp x R p).toReal =
      (x R).toReal * ((sp R p).toReal / (G.prodCharge γ x p).toReal) := fun p => by
    rw [hx.toReal_pricingOutput hsp p]; ring
  have hbdd : BddAbove (Set.range fun p : G.Production R =>
      (sp R p).toReal / (G.prodCharge γ x p).toReal) := by
    refine ⟨((x R).toReal)⁻¹, ?_⟩
    rintro _ ⟨p, rfl⟩
    rw [inv_eq_one_div, le_div_iff₀ hxr]
    have h := hx.toReal_pricingOutput_le_one p
    rw [hrow p] at h
    linarith [mul_comm ((x R).toReal) ((sp R p).toReal / (G.prodCharge γ x p).toReal)]
  obtain ⟨p₀⟩ := G.nonempty R
  have hsup : 0 < ⨆ p, (sp R p).toReal / (G.prodCharge γ x p).toReal :=
    (hq p₀).trans_le (le_ciSup hbdd p₀)
  rw [rowMinEntropy, show (fun p => (G.pricingOutput γ sp x R p).toReal) =
    fun p => (x R).toReal * ((sp R p).toReal / (G.prodCharge γ x p).toReal) from funext hrow,
    ← Real.mul_iSup_of_nonneg hxr.le, Real.log_mul hxr.ne' hsup.ne']
  ring

/-- **The rule-local readings of a priced row, packaged.** At a share profile `sp` and a solved
charge `x`, at every rule `R`, with `P` the pricing output and `γ_x(p)` the production
charge: `P(p|R)·γ_x(p) = sp_p·x(R)`; `⟨γ_x(·)·g⟩_R = x(R)·ū^sp_R(g)`, `⟨γ_x(·)⟩_R = x(R)` and
`x(R) = (Σ_p sp_p/γ_x(p))⁻¹`; `Cov_R(γ_x(·), g) = x(R)·Gap_R(g)`; where `P·ln γ_x(·)` and
`P·ln sp` are summable, `H_R = ⟨ln γ_x(·)⟩_R − ⟨ln sp⟩_R − ln x(R) = −⟨ln sp⟩_R − KL`, with
`KL = ln x(R) − ⟨ln γ_x(·)⟩_R ≥ 0`, zero iff `γ_x(p) = x(R)` on `R`, and `H_R` is finite;
`pm_{−1}(R) = x(R)`, `H_α(R) = (α/(1 − α))·ln(pm_{−1}/pm_{−α})` for `α > 0`, `α ≠ 1` where
`Σ_p (sp_p/γ_x(p))^α` converges, and `H_∞(R) = −ln x(R) − ln sup_p sp_p/γ_x(p)`. -/
theorem ruleLocalReadings (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsShareProfile sp) (R : V) :
    (∀ p : G.Production R, G.pricingOutput γ sp x R p * G.prodCharge γ x p = sp R p * x R) ∧
    (∀ g : G.Production R → ℝ,
      G.pricedAvg (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal * g p) =
        (x R).toReal * G.pricedAvg sp R g) ∧
    G.pricedAvg (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal) =
      (x R).toReal ∧
    (x R).toReal = (∑' p, (sp R p).toReal / (G.prodCharge γ x p).toReal)⁻¹ ∧
    (∀ g : G.Production R → ℝ,
      G.pricedCov (G.pricingOutput γ sp x) R (fun p => (G.prodCharge γ x p).toReal) g =
        (x R).toReal * G.shareGap γ sp x R g) ∧
    ((Summable fun p : G.Production R =>
        (G.pricingOutput γ sp x R p).toReal * Real.log (G.prodCharge γ x p).toReal) →
      (Summable fun p : G.Production R =>
        (G.pricingOutput γ sp x R p).toReal * Real.log (sp R p).toReal) →
      G.rowEntropy (G.pricingOutput γ sp x) R ≠ ⊤ ∧
        (G.rowEntropy (G.pricingOutput γ sp x) R).toReal =
          G.pricedAvg (G.pricingOutput γ sp x) R
              (fun p => Real.log (G.prodCharge γ x p).toReal) -
            G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (sp R p).toReal) -
            Real.log (x R).toReal ∧
        (G.rowEntropy (G.pricingOutput γ sp x) R).toReal =
          -G.pricedAvg (G.pricingOutput γ sp x) R (fun p => Real.log (sp R p).toReal) -
            ∑' p, (G.pricingOutput γ sp x R p).toReal *
              Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) ∧
        ∑' p, (G.pricingOutput γ sp x R p).toReal *
            Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) =
          Real.log (x R).toReal - G.pricedAvg (G.pricingOutput γ sp x) R
            (fun p => Real.log (G.prodCharge γ x p).toReal) ∧
        0 ≤ ∑' p, (G.pricingOutput γ sp x R p).toReal *
            Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) ∧
        (∑' p, (G.pricingOutput γ sp x R p).toReal *
            Real.log ((G.pricingOutput γ sp x R p).toReal / (sp R p).toReal) = 0 ↔
          ∀ p : G.Production R, (G.prodCharge γ x p).toReal = (x R).toReal)) ∧
    G.sharePowerMean γ sp x 1 R = (x R).toReal ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 → (Summable fun p : G.Production R =>
        ((sp R p).toReal / (G.prodCharge γ x p).toReal) ^ α) →
      G.rowRenyiEntropy (G.pricingOutput γ sp x) α R =
        α / (1 - α) * Real.log (G.sharePowerMean γ sp x 1 R / G.sharePowerMean γ sp x α R)) ∧
    G.rowMinEntropy (G.pricingOutput γ sp x) R =
      -Real.log (x R).toReal -
        Real.log (⨆ p, (sp R p).toReal / (G.prodCharge γ x p).toReal) :=
  ⟨fun p => hx.pricingOutput_mul_prodCharge p, fun g => pricedAvg_prodCharge_mul hx R g,
    pricedAvg_prodCharge hx hsp R, toReal_eq_inv_tsum_div hx hsp R,
    fun g => pricedCov_prodCharge_eq_shareGap hx hsp R g,
    fun hw hs => ⟨rowEntropy_ne_top hx hsp hw hs, rowEntropy_eq hx hsp hw hs,
      rowEntropy_eq_neg_sub hx hsp hw hs,
      tsum_mul_log_div_eq hx hsp hw, (tsum_mul_log_div_nonneg hx hsp hw).1,
      (tsum_mul_log_div_nonneg hx hsp hw).2⟩,
    sharePowerMean_one hx hsp R,
    fun _ hα0 hα1 hsum => rowRenyiEntropy_eq hx hsp hα0 hα1 hsum, rowMinEntropy_eq hx hsp R⟩

end CountableSkeleton

end PricedGrammars
