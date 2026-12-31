/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.RowReadings
public import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
public import PricedGrammars.DerivationLaw.Moments.ProductionAverages
public import PricedGrammars.Diversity.RowPowerMeans
import PricedGrammars.ChargedOperator.ChargedLfp -- shake: keep (example)
import PricedGrammars.Pricing.RowEntropySolvedChargeForm

/-!
# A finite skeleton as a countable skeleton: the readings of a row

For a finite skeleton, the rule-local readings of a row `Q ≥ 0` — the average and covariance of
functions of the production, the min-entropy, the Rényi entropies and the row entropy — are those of
the countable skeleton (`Skeleton.toCountableSkeleton`) under the row read in `[0, ∞]` (the row
entropy and the Rényi entropy of order one at rows with values in `[0, 1]`). The share power mean is
read up to a factor: the finite power mean averages over the `n_R` productions of `R` with the
shares `m`, the countable one sums the profile shares `m/n_R`, so the countable power mean of order
`−α` is `n_R^{1 − 1/α}` times the finite one, for `α ≠ 0`
(`Skeleton.sharePowerMean_toCountableSkeleton`).

## Main results

* `Skeleton.pricedAvg_toCountableSkeleton`, `Skeleton.pricedCov_toCountableSkeleton` — at a row
  `Q ≥ 0`, the countable average and covariance are the finite ones.
* `Skeleton.rowMinEntropy_toCountableSkeleton` — at a row `Q ≥ 0`, the min-entropies agree.
* `Skeleton.rowEntropy_toCountableSkeleton` — at a row with values in `[0, 1]`, the countable row
  entropy is the finite Shannon entropy `DerivationLaw.ruleEntropy` read in `[0, ∞]`;
  `Skeleton.PricedGrammar.rowEntropy_toCountableSkeleton` — at a priced grammar, the countable row
  entropy of the output is the row entropy in solved-charge form.
* `Skeleton.rowRenyiEntropy_toCountableSkeleton_of_ne_one` — at a row `Q ≥ 0` and an order
  `α ≠ 1`, the Rényi entropies agree; `Skeleton.rowRenyiEntropy_toCountableSkeleton` — at a row
  with values in `[0, 1]`, at every order.
* `Skeleton.sharePowerMean_toCountableSkeleton` — at a nonnegative function `γ` in place of the
  charge, shares `m ≥ 0` and a state `x ≥ 0`, for `α ≠ 0`, the countable power mean at the
  profile shares `m/n_R` is `n_R^{1 − 1/α}` times the finite power mean;
  `Skeleton.PricedGrammar.sharePowerMean_toCountableSkeleton` — the same at a priced grammar.
* An `example` derives the conclusion of `RenyiRowLadder.IsPricedRow.sharePowerMean_one` (the
  power mean of order `−1` is the solved charge) from `CountableSkeleton.sharePowerMean_one`, on
  a productive skeleton, at a positive charge, a share vector and the solved
  charge.

## Modeling decisions

* **Rows read in `[0, ∞]`.** A real row enters by `ENNReal.ofReal` and the countable readings read
  it back by `toReal`, so a nonnegative row is unchanged.
* **The row entropy.** The countable row entropy sums `ofReal (−q ln q)`, which clips a negative
  term to `0`; the finite entropy does not. They agree where every value of the row lies in
  `[0, 1]` (every proper law); the Rényi entropy of order one carries that hypothesis, the other
  orders do not.
* **The share power mean.** The finite power mean is normalised by the production count
  (`n_R⁻¹·Σ_p m_p^α·w_p^{−α}`, equal shares `m ≡ 1`), the countable one by the profile
  (`Σ_p (sp_p/w_p)^α` with `Σ_p sp_p = 1`); the passage of shares `Skeleton.toCountableShares`
  divides by `n_R`, which produces the factor `n_R^{1 − 1/α}`. At `α = 0` both power means are
  their junk value `1`, so the factor formula is stated at `α ≠ 0`.

## Scope

* The Rényi entropy of order one and the row entropy are joined only at rows with values in
  `[0, 1]`.
* The finite Rényi ladder (`RenyiRowLadder.IsPricedRow.ladder`) assumes the harmonic equation at
  one rule; the countable row identities (`CountableSkeleton.rowIdentities`) assume a solved charge
  at every rule and a share profile. The `example` reads the first rung only at the solved
  charge of a share vector on a productive skeleton, narrower than the finite statement
  (`RenyiRowLadder.IsPricedRow.sharePowerMean_one`), which assumes the harmonic equation at the
  one rule alone.
* Both the finite and the countable theories stand on their own proofs; this module joins them and
  replaces neither.

## Tags

countable skeleton, finite skeleton, priced average, covariance, Rényi entropy, min-entropy, power
mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The average under a row is carried**: at a row `Q ≥ 0` at `R`, the countable average of `g`
under the row read in `[0, ∞]` is the finite average. -/
theorem pricedAvg_toCountableSkeleton {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 ≤ Q R p) (g : G.Production R → ℝ) :
    (G.toCountableSkeleton).pricedAvg (fun R p => ENNReal.ofReal (Q R p)) R g =
      G.pricedAvg Q R g := by
  rw [CountableSkeleton.pricedAvg, tsum_fintype, pricedAvg]
  exact Finset.sum_congr rfl fun p _ => by rw [ENNReal.toReal_ofReal (hQ p)]

/-- **The covariance under a row is carried**: at a row `Q ≥ 0` at `R`, the countable covariance
of `f` and `g` under the row read in `[0, ∞]` is the finite covariance. -/
theorem pricedCov_toCountableSkeleton {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 ≤ Q R p) (f g : G.Production R → ℝ) :
    (G.toCountableSkeleton).pricedCov (fun R p => ENNReal.ofReal (Q R p)) R f g =
      G.pricedCov Q R f g := by
  rw [CountableSkeleton.pricedCov, pricedCov, pricedAvg_toCountableSkeleton hQ,
    pricedAvg_toCountableSkeleton hQ, pricedAvg_toCountableSkeleton hQ]

/-- **The min-entropy is carried**: at a row `Q ≥ 0` at `R`, the countable min-entropy of the row
read in `[0, ∞]` is the finite min-entropy. -/
theorem rowMinEntropy_toCountableSkeleton {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 ≤ Q R p) :
    (G.toCountableSkeleton).rowMinEntropy (fun R p => ENNReal.ofReal (Q R p)) R =
      G.rowMinEntropy Q R := by
  rw [CountableSkeleton.rowMinEntropy, rowMinEntropy]
  congr 2
  exact iSup_congr fun p => ENNReal.toReal_ofReal (hQ p)

/-- **The row entropy is carried**: at a row with values in `[0, 1]` at `R`, the countable row
entropy of the row read in `[0, ∞]` is the finite Shannon entropy read in `[0, ∞]`. -/
theorem rowEntropy_toCountableSkeleton {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 ≤ Q R p) (hQ1 : ∀ p, Q R p ≤ 1) :
    (G.toCountableSkeleton).rowEntropy (fun R p => ENNReal.ofReal (Q R p)) R =
      ENNReal.ofReal (DerivationLaw.ruleEntropy G Q R) := by
  rw [CountableSkeleton.rowEntropy, tsum_fintype, DerivationLaw.ruleEntropy,
    InformationTheory.entropy, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      Real.negMulLog_nonneg (hQ p) (hQ1 p)]
  exact Finset.sum_congr rfl fun p _ => by rw [ENNReal.toReal_ofReal (hQ p)]

/-- **The solved-charge form is the countable row entropy of the pricing output**: at a priced
grammar, the row entropy in solved-charge form (`Skeleton.PricedGrammar.rowEntropy`) is the
countable row entropy of the output read in `[0, ∞]`. -/
theorem PricedGrammar.rowEntropy_toCountableSkeleton (P : G.PricedGrammar) (R : V) :
    (G.toCountableSkeleton).rowEntropy (fun R p => ENNReal.ofReal (P.output R p)) R =
      ENNReal.ofReal (P.rowEntropy R) := by
  rw [Skeleton.rowEntropy_toCountableSkeleton (P.output_isProperLaw.1 R),
    SolvedChargeEntropy.rowEntropy_eq_ruleEntropy]
  intro p
  rw [← P.output_isProperLaw.2 R]
  exact Finset.single_le_sum (fun q _ => P.output_isProperLaw.1 R q) (Finset.mem_univ p)

/-- **The Rényi entropies of order `α ≠ 1` are carried**: at a row `Q ≥ 0` at `R`, the countable
Rényi entropy of the row read in `[0, ∞]` is the finite one. -/
theorem rowRenyiEntropy_toCountableSkeleton_of_ne_one {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 ≤ Q R p) {α : ℝ} (hα : α ≠ 1) :
    (G.toCountableSkeleton).rowRenyiEntropy (fun R p => ENNReal.ofReal (Q R p)) α R =
      G.rowRenyiEntropy Q α R := by
  rw [CountableSkeleton.rowRenyiEntropy, rowRenyiEntropy, if_neg hα, if_neg hα, tsum_fintype]
  congr 2
  exact Finset.sum_congr rfl fun p _ => by rw [ENNReal.toReal_ofReal (hQ p)]

/-- **The Rényi entropies are carried**: at a row with values in `[0, 1]` at `R`, the countable
Rényi entropy of every order of the row read in `[0, ∞]` is the finite one. -/
theorem rowRenyiEntropy_toCountableSkeleton {Q : G.ProdFun} {R : V}
    (hQ : ∀ p, 0 ≤ Q R p) (hQ1 : ∀ p, Q R p ≤ 1) (α : ℝ) :
    (G.toCountableSkeleton).rowRenyiEntropy (fun R p => ENNReal.ofReal (Q R p)) α R =
      G.rowRenyiEntropy Q α R := by
  by_cases hα : α = 1
  · subst hα
    have hH : 0 ≤ DerivationLaw.ruleEntropy G Q R :=
      Finset.sum_nonneg fun p _ => Real.negMulLog_nonneg (hQ p) (hQ1 p)
    rw [CountableSkeleton.rowRenyiEntropy, rowRenyiEntropy, if_pos rfl, if_pos rfl,
      rowEntropy_toCountableSkeleton hQ hQ1, ENNReal.toReal_ofReal hH]
  · exact rowRenyiEntropy_toCountableSkeleton_of_ne_one hQ hα

/-- **The share power mean is carried up to a factor**: at a nonnegative function `γ` in place of
the charge, shares `m ≥ 0` and a state `x ≥ 0`, for `α ≠ 0`, the countable power mean of
order `−α` at the profile shares `m/n_R` is `n_R^{1 − 1/α}` times the finite power mean at the
shares `m` and the production charges. -/
theorem sharePowerMean_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {α : ℝ}
    (hα : α ≠ 0) (R : V) :
    (G.toCountableSkeleton).sharePowerMean (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) α R =
      (G.n R : ℝ) ^ (1 - α⁻¹) * G.sharePowerMean m (G.prodChargeFun γ x) α R := by
  set n : ℝ := (G.n R : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.mpr (G.n_pos R)
  have hw : ∀ p : G.Production R, 0 ≤ G.prodCharge γ x p := fun p =>
    add_nonneg (hγ R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))
  set S := ∑ p : G.Production R, m R p ^ α * G.prodCharge γ x p ^ (-α) with hS_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.rpow_nonneg (hm R p) _) (Real.rpow_nonneg (hw p) _)
  have hterm : ∀ p : G.Production R,
      ((G.toCountableShares m R p).toReal /
        ((G.toCountableSkeleton).prodCharge (G.toCountableCharge γ)
          (fun S => ENNReal.ofReal (x S)) p).toReal) ^ α =
        n ^ (-α) * (m R p ^ α * G.prodCharge γ x p ^ (-α)) := fun p => by
    rw [prodCharge_toCountableSkeleton hγ hx, ENNReal.toReal_ofReal (hw p),
      toCountableShares_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal (hm R p),
      ENNReal.toReal_natCast, Real.div_rpow (div_nonneg (hm R p) hn.le) (hw p),
      Real.div_rpow (hm R p) hn.le, Real.rpow_neg hn.le, Real.rpow_neg (hw p), div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  have hpow : (n ^ (-α)) ^ (-α⁻¹) = n := by
    rw [← Real.rpow_mul hn.le, neg_mul_neg, mul_inv_cancel₀ hα, Real.rpow_one]
  rw [CountableSkeleton.sharePowerMean, tsum_fintype, Finset.sum_congr rfl fun p _ => hterm p,
    ← Finset.mul_sum, ← hS_def, Real.mul_rpow (Real.rpow_nonneg hn.le _) hS, hpow,
    sharePowerMean, ← hn_def]
  change n * S ^ (-α⁻¹) = n ^ (1 - α⁻¹) * (n⁻¹ * S) ^ (-α⁻¹)
  rw [Real.mul_rpow (inv_nonneg.mpr hn.le) hS, Real.inv_rpow hn.le, Real.rpow_neg hn.le, inv_inv,
    ← mul_assoc, ← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]

/-- **The power mean of a priced grammar is carried up to a factor**: for `α ≠ 0`, the countable
power mean of order `−α` at the passage of the charge, the profile shares `m/n_R` and the solved
charges of a priced grammar is `n_R^{1 − 1/α}` times its power mean. -/
theorem PricedGrammar.sharePowerMean_toCountableSkeleton (P : G.PricedGrammar)
    {α : ℝ} (hα : α ≠ 0) (R : V) :
    (G.toCountableSkeleton).sharePowerMean (G.toCountableCharge P.charge)
        (G.toCountableShares P.shares) (fun S => ENNReal.ofReal (P.solvedCharge S)) α R =
      (G.n R : ℝ) ^ (1 - α⁻¹) * P.sharePowerMean α R :=
  Skeleton.sharePowerMean_toCountableSkeleton (fun R p => (P.charge_pos R p).le)
    (fun R p => (P.isShareVector.1 R p).le) P.isFixedPoint.1 hα R

/-- The power mean of order `−1` is the solved charge: the conclusion of
`RenyiRowLadder.IsPricedRow.sharePowerMean_one`, read from the countable theorem at the solved
charge of a share vector, on a productive skeleton, at a positive charge. -/
example (hprod : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) :
    G.sharePowerMean m (G.prodChargeFun γ (G.chargedLfp γ m)) 1 R =
      G.chargedLfp γ m R := by
  have hx := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
    hm.1 hprod
  have h := CountableSkeleton.sharePowerMean_one
    (isSolvedCharge_toCountableSkeleton hprod hγ hm.1)
    hm.isShareProfile_toCountableShares R
  rw [sharePowerMean_toCountableSkeleton (fun R p => (hγ R p).le) (fun R p => (hm.1 R p).le)
    hx.1 one_ne_zero, inv_one, sub_self, Real.rpow_zero, one_mul,
    ENNReal.toReal_ofReal (hx.1 R)] at h
  exact h

end Skeleton

end PricedGrammars

end
