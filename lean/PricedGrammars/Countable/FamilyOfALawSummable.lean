/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RealAction
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing

/-!
# The split of the family of a law: when its two real series converge

Along the family of a law `Q` of finite expected charge on a countable skeleton, the shares at a
finite vector `y` split rule by rule into a first term, the exact read-off scaled, and a second
term `Q(p|R)·Σ_S c_p(S)·zx(S)/y(R)` in the excess `zx = y − Γ̄^γ_Q`; the second terms sum to
`(M_Q zx)(R)/y(R)`, where `M_Q zx` is the real action of the mean matrix on the excess. Both
sums are real series (a divergent real series reads `0`). This module proves that, at a rule with
`(M_Q y)(R)` finite, both series converge: the series over the productions of the second terms,
and the row series `Σ_S M_Q(R,S)·zx(S)` of the real action, whose entries are then finite. It
restates the split with these facts stated beside the sums.

## Main results

* `CountableSkeleton.meanMatrix_ne_top_of_hasFiniteExpectedCharge` — at a positive charge, every
  entry `M_Q(R,S)` of the mean matrix of a law of finite expected charge is finite.
* `CountableSkeleton.summable_meanMatrix_mul_excess` — at a finite expected charge, where
  `(M_Q y)(R)` is finite, the row series `S ↦ M_Q(R,S)·zx(S)` of the real action converges.
* `CountableSkeleton.summable_lawFamily_second` — at a finite expected charge, `y` finite, `y(R)`
  positive and `(M_Q y)(R)` finite, the series of the second terms over the productions of `R`
  converges.
* `CountableSkeleton.shareScale_lawFamily_eq_one_add_excess_and_summable` — the share scale in
  terms of the excess and the split of the shares, for a strictly positive law of finite expected
  charge at a positive charge and `y ∈ (0, ∞)^V`, with both series stated convergent.
* `CountableSkeleton.lawFamily_eq_chartInv_add_excess_and_summable` — the general split at a
  positive charge, for a strictly positive law of finite expected charge and any finite `x`, with
  both series stated convergent at every rule where `x(R) > 0` and `(M_Q x)(R)` is finite, and the
  share scale finite there.

## Modeling decisions

* The real action `NonnegKernel.realAction` reads each entry through `ENNReal.toReal`; the
  finiteness of the entries of the row is stated beside the summability, so that the series is the
  series of the entries themselves.
* The two convergence statements assume no more than `CountableSkeleton.tsum_lawFamily_second` and
  `CountableSkeleton.toReal_shareScale_lawFamily`.

## Scope

* At a rule with `(M_Q y)(R) = ∞` nothing is said: the share scale is `∞` there and the real
  action on the excess is not meaningful at `R`.
* The convergence is row by row; `NonnegKernel.RealSummable` of the excess (every row at once) is
  not claimed here (it is part of the harmonic and superharmonic predicates).

## Tags

countable skeleton, family of a law, excess, real action, summability, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-- **The mean matrix of a law of finite expected charge has finite entries**, at a charge
positive on every production. -/
theorem meanMatrix_ne_top_of_hasFiniteExpectedCharge (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) (R S : V) : G.meanMatrix Q.rows R S ≠ ⊤ :=
  NonnegKernel.ne_top_of_smul_ne_top (meanMatrix_smul_expectedCharge_ne_top hΓ R)
    (expectedCharge_pos hγ Q S).ne'

/-- **The row series of the real action on the excess converges** at a rule where `(M_Q y)(R)` is
finite, at a finite expected charge. -/
theorem summable_meanMatrix_mul_excess {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hΓ : G.HasFiniteExpectedCharge γ Q) {y : V → ℝ≥0∞} {R : V}
    (hMy : (G.meanMatrix Q • y) R ≠ ⊤) :
    Summable fun S => (G.meanMatrix Q R S).toReal * G.excess γ Q y S := by
  have hMΓ := meanMatrix_smul_expectedCharge_ne_top hΓ R
  rw [NonnegKernel.smul_apply] at hMy hMΓ
  refine ((ENNReal.summable_toReal hMy).sub (ENNReal.summable_toReal hMΓ)).congr fun S => ?_
  rw [excess_apply, mul_sub, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- **The second terms of the split form a convergent series** over the productions of `R`, at a
finite expected charge, `y` finite, `y(R)` positive and `(M_Q y)(R)` finite. -/
theorem summable_lawFamily_second {Q : G.ProperLaw}
    (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {y : V → ℝ≥0∞} (hfin : ∀ S, y S ≠ ⊤) {R : V}
    (hpos : 0 < y R) (hMy : (G.meanMatrix Q.rows • y) R ≠ ⊤) :
    Summable fun p => (Q.rows R p).toReal *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) /
          (y R).toReal := by
  have hms : G.shareScale (G.lawFamily γ Q y) R ≠ ⊤ := by
    rw [Ne, shareScale_lawFamily_eq_top_iff Q hpos (hfin R), not_or]
    exact ⟨chargePerNode_ne_top_of_hasFiniteExpectedCharge hΓ R, hMy⟩
  have hfirst : ∑' p, Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R =
      G.expectedCharge γ Q.rows R / y R := by
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    congr 1
    rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
    rfl
  have hfirst_ne : ∑' p, Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R ≠ ⊤ := by
    rw [hfirst]
    exact ENNReal.div_ne_top (hΓ R) hpos.ne'
  refine ((ENNReal.summable_toReal hms).sub (ENNReal.summable_toReal hfirst_ne)).congr
    fun p => ?_
  change (G.lawFamily γ Q y R p).toReal -
      (Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R).toReal = _
  rw [toReal_lawFamily hΓ hfin R p]
  ring

/-- **The share scale in terms of the excess, with its series convergent.** For a strictly positive
law `Q` of finite expected charge at a positive charge and `y ∈ (0, ∞)^V`: at every rule with
`(M_Q y)(R)` finite the share scale is finite, the row of the mean matrix has finite entries, the
row series of the real action on the excess converges and `ms_R(sp^y) = 1 + (M_Q zx − zx)(R)/y(R)`;
the shares split rule by rule into the scaled exact read-off and a second term; the exact read-off
is a share profile; at every rule with `(M_Q y)(R)` finite the second terms form a convergent series
summing to `(M_Q zx)(R)/y(R)`; and `ms ≡ 1` (`ms ≤ 1`) exactly when the excess is real harmonic
(superharmonic). -/
theorem shareScale_lawFamily_eq_one_add_excess_and_summable (hγ : G.IsPositiveCharge γ)
    (Q : G.ProperLaw) (hQ : IsPositiveLaw Q) (hfin : G.HasFiniteExpectedCharge γ Q.rows)
    (y : V → ℝ≥0∞) (hy : ∀ S, 0 < y S) (hyt : ∀ S, y S ≠ ⊤) :
    (∀ R, (G.meanMatrix Q.rows • y) R ≠ ⊤ →
      G.shareScale (G.lawFamily γ Q y) R ≠ ⊤ ∧
      (∀ S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
      (Summable fun S => (G.meanMatrix Q.rows R S).toReal * G.excess γ Q.rows y S) ∧
      (G.shareScale (G.lawFamily γ Q y) R).toReal = 1 +
        ((G.meanMatrix Q.rows).realAction (G.excess γ Q.rows y) R - G.excess γ Q.rows y R) /
          (y R).toReal) ∧
    (∀ R (p : G.Production R), (G.lawFamily γ Q y R p).toReal =
      (Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R).toReal +
        ((Q.rows R p).toReal *
          ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) /
          (y R).toReal) ∧
    (∀ R (p : G.Production R), Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / y R =
      G.expectedCharge γ Q.rows R / y R * G.chartInv γ Q R p) ∧
    G.IsShareProfile (G.chartInv γ Q) ∧
    (∀ R, (G.meanMatrix Q.rows • y) R ≠ ⊤ →
      (Summable fun p => ((Q.rows R p).toReal *
          ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) /
          (y R).toReal) ∧
      ∑' p, ((Q.rows R p).toReal *
          ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows y S) /
          (y R).toReal =
        (G.meanMatrix Q.rows).realAction (G.excess γ Q.rows y) R / (y R).toReal) ∧
    ((∀ R, G.shareScale (G.lawFamily γ Q y) R = 1) ↔
      (G.meanMatrix Q.rows).IsRealHarmonic (G.excess γ Q.rows y)) ∧
    ((∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ 1) ↔
      (G.meanMatrix Q.rows).IsRealSuperharmonic (G.excess γ Q.rows y)) :=
  ⟨fun R hMy => ⟨(shareScale_lawFamily_eq_top_iff Q (hy R) (hyt R)).not.mpr
      (not_or.mpr ⟨chargePerNode_ne_top_of_hasFiniteExpectedCharge hfin R, hMy⟩),
      meanMatrix_ne_top_of_hasFiniteExpectedCharge hγ hfin R,
      summable_meanMatrix_mul_excess hfin hMy,
      toReal_shareScale_lawFamily hfin (hy R) (hyt R) hMy⟩,
    toReal_lawFamily hfin hyt,
    lawFamily_first_eq_mul_chartInv hγ hfin y,
    isShareProfile_chartInv hγ hQ hfin,
    fun R hMy => ⟨summable_lawFamily_second hfin hyt (hy R) hMy,
      tsum_lawFamily_second hfin hyt (hy R) hMy⟩,
    shareScale_lawFamily_eq_one_iff hfin hy hyt,
    shareScale_lawFamily_le_one_iff hfin hy hyt⟩

/-- **The general split, with its series convergent.** For a strictly positive law `Q` of finite
expected charge at a positive charge and any finite `x`: the shares `sp^x` split rule by rule into
the first term `Q(p|R)·Γ̄^γ_Q(p)/x(R)`, which is `(Γ̄^γ_Q(R)/x(R))` times the exact read-off (a
share profile), and a second term in the excess `z = x − Γ̄^γ_Q`; at every rule with `x(R) > 0` and
`(M_Q x)(R)` finite, the second terms form a convergent series, the row of the mean matrix has
finite entries, the row series of the real action on `z` converges, the second terms sum to
`(M_Q z)(R)/x(R)`, the share scale is finite and `ms_R(sp^x) = 1 + (M_Q z − z)(R)/x(R)`. -/
theorem lawFamily_eq_chartInv_add_excess_and_summable (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) {x : V → ℝ≥0∞}
    (hfin : ∀ R, x R ≠ ⊤) :
    (∀ R (p : G.Production R), (G.lawFamily γ Q x R p).toReal =
      (Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / x R).toReal +
        (Q.rows R p).toReal *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows x S) /
            (x R).toReal) ∧
      (∀ R (p : G.Production R), Q.rows R p * G.prodChargeAtExpected γ Q.rows R p / x R =
        G.expectedCharge γ Q.rows R / x R * G.chartInv γ Q R p) ∧
      G.IsShareProfile (G.chartInv γ Q) ∧
      ∀ R, 0 < x R → (G.meanMatrix Q.rows • x) R ≠ ⊤ →
        (Summable fun p => (Q.rows R p).toReal *
            (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows x S) /
              (x R).toReal) ∧
        (∀ S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (Summable fun S => (G.meanMatrix Q.rows R S).toReal * G.excess γ Q.rows x S) ∧
        ∑' p, (Q.rows R p).toReal *
            (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * G.excess γ Q.rows x S) /
              (x R).toReal =
          (G.meanMatrix Q.rows).realAction (G.excess γ Q.rows x) R / (x R).toReal ∧
        G.shareScale (G.lawFamily γ Q x) R ≠ ⊤ ∧
        (G.shareScale (G.lawFamily γ Q x) R).toReal =
          1 + ((G.meanMatrix Q.rows).realAction (G.excess γ Q.rows x) R -
            G.excess γ Q.rows x R) / (x R).toReal :=
  ⟨toReal_lawFamily hQ.2 hfin, lawFamily_first_eq_mul_chartInv hγ hQ.2 x,
    isShareProfile_chartInv hγ hQ.1 hQ.2, fun R hpos hMx =>
      ⟨summable_lawFamily_second hQ.2 hfin hpos hMx,
        meanMatrix_ne_top_of_hasFiniteExpectedCharge hγ hQ.2 R,
        summable_meanMatrix_mul_excess hQ.2 hMx,
        tsum_lawFamily_second hQ.2 hfin hpos hMx,
        (shareScale_lawFamily_eq_top_iff Q hpos (hfin R)).not.mpr
          (not_or.mpr ⟨chargePerNode_ne_top_of_hasFiniteExpectedCharge hQ.2 R, hMx⟩),
        toReal_shareScale_lawFamily hQ.2 hpos (hfin R) hMx⟩⟩

end CountableSkeleton

end PricedGrammars
