/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.ChartCoordinates
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum.RealSqrt
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Mixing drawn rows is unsafe: an exact two-rule witness

On the two-rule grammar `R₀ → ⟨R₁,R₁⟩ | ⟨⟩`, `R₁ → ⟨R₀,R₀⟩ | ⟨⟩` at unit charge, the share vector
`(1.98, 0.02; 1.68, 0.32)` and its mirror price (from-zero solves `(10, 5)` and `(5, 10)`)
to the drawn rows `(0.9, 0.1; 0.2, 0.8)` and its mirror, each with spectral radius `√0.72`. The
entrywise midpoint of the two outputs has spectral radius `1.1`, and the output assembled from the
first row of one and the second row of the other has spectral radius `1.8`; neither is the drawn
output of any share vector at any positive charge, on either arm. Along the share segment joining
the two share vectors, the spectral radius of the priced output stays at or below `(15 − √42)/10`,
with equality at the midpoint of the segment.

## Main definitions

* `ShareMixingWitness.graph` — the two-rule grammar.
* `ShareMixingWitness.sharesA`, `ShareMixingWitness.sharesB` — the two share vectors.

## Main results

* `ShareMixingWitness.chart_relations` — at the unit charge and any share vector, the two cross
  entries `u, v` of the priced mean matrix satisfy `m₀(1+u) = u(3+2v−uv)`, `m₁(1+v) = v(3+2u−uv)`
  and `uv < 1`, where `m₀, m₁` are the recursive shares.
* `ShareMixingWitness.sqrt_mul_le_of_relations` — under those relations and `m₀ + m₁ = 3.66`,
  `√(uv) ≤ (15 − √42)/10`.
* `ShareMixingWitness.mixing_witness` — the full witness.

## Modeling decisions

* **Pricing coordinates.** Every output is the pricing of a share vector; the unsafe objects are
  mixtures of outputs, never inputs to the pricing.
* **Antidiagonal radii.** The spectral radius of a positive antidiagonal `2 × 2` matrix is the
  geometric mean of its two entries; that is another module's lemma (`Matrix.realRadius_antidiag` of
  `RealRadius`), used here.

## Scope

* One concrete grammar, as a labelled witness that mixing or assembling drawn rows can leave the
  subcritical region while mixing shares cannot.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace ShareMixingWitness

open Skeleton

/-- The two-rule grammar `R₀ → ⟨R₁,R₁⟩ | ⟨⟩`, `R₁ → ⟨R₀,R₀⟩ | ⟨⟩`: production `true` references
the other rule twice, production `false` is terminal. -/
def graph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := cond (show Bool from p) (if S = R then 0 else 2) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The share vector `(1.98, 0.02; 1.68, 0.32)` of the two-rule grammar (recursive production first
at each rule). -/
noncomputable def sharesA : graph.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.98 else 1.68) (if R = 0 then 0.02 else 0.32)

/-- The mirror share vector `(1.68, 0.32; 1.98, 0.02)` of the two-rule grammar. -/
noncomputable def sharesB : graph.ProdFun :=
  fun R p => cond (show Bool from p) (if R = 0 then 1.68 else 1.98) (if R = 0 then 0.32 else 0.02)

/-! ### Spectral radius of an antidiagonal matrix -/

/-! ### The grammar -/

/-- The two-rule grammar is productive: the terminal production closes every rule. -/
theorem graph_productive : graph.Productive := fun _ =>
  Skeleton.IsProductive.step (G := graph) false (fun _ h => absurd rfl h)

/-- Every rule of the two-rule grammar is reachable from `R₀`. -/
theorem graph_preconditioned : graph.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show graph.Production 0 from true)
      trivial (by decide)

/-- At every positive charge the two-rule grammar is admissible from `R₀`. -/
theorem graph_admissible {γ : graph.ProdFun} (hγ : graph.IsPositiveCharge γ) :
    graph.IsAdmissibleGrammar 0 γ :=
  IsAdmissibleGrammar.mk graph_preconditioned graph_productive (hγ.isActiveCharge 0)

/-- A sum over the productions of a rule of the two-rule grammar. -/
theorem sum_production {R : Fin 2} (f : graph.Production R → ℝ) : ∑ p, f p = f true + f false :=
  Fintype.sum_bool f

/-- The value `γ_x(p)`, at a charge `γ` and a vector `x`, through the recursive production `p` of
`R₀` in the two-rule grammar. -/
theorem prodCharge_zero_true (γ : graph.ProdFun) (x : Fin 2 → ℝ) :
    graph.prodCharge γ x (R := 0) true = γ 0 true + 2 * x 1 := by
  simp [Skeleton.prodCharge, graph, Fin.sum_univ_two]

/-- The value `γ_x(p)`, at a charge `γ` and a vector `x`, through the recursive production `p` of
`R₁` in the two-rule grammar. -/
theorem prodCharge_one_true (γ : graph.ProdFun) (x : Fin 2 → ℝ) :
    graph.prodCharge γ x (R := 1) true = γ 1 true + 2 * x 0 := by
  simp [Skeleton.prodCharge, graph, Fin.sum_univ_two]

/-- The value `γ_x(p)`, at a charge `γ` and a vector `x`, through a terminal production `p` of the
two-rule grammar. -/
theorem prodCharge_false (γ : graph.ProdFun) (x : Fin 2 → ℝ) (R : Fin 2) :
    graph.prodCharge γ x (R := R) false = γ R false := by
  simp [Skeleton.prodCharge, graph]

/-- The mean matrix of an assignment on the two-rule grammar is antidiagonal, with the recursive
probabilities doubled. -/
theorem meanMatrix_entries (P : graph.ProdFun) :
    graph.meanMatrix P 0 0 = 0 ∧ graph.meanMatrix P 1 1 = 0 ∧
      graph.meanMatrix P 0 1 = 2 * P 0 true ∧ graph.meanMatrix P 1 0 = 2 * P 1 true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [Skeleton.meanMatrix_apply, sum_production]
      simp [graph, mul_comm]

/-! ### The fixed point eliminated -/

/-- **Elimination of the fixed points of the charged operator.** Let `X, Y ≥ 0` solve the two
harmonic-mean equations of the two-rule grammar at unit charge with positive recursive shares `a, b`
and terminal shares `f₀ = 2 − a`, `f₁ = 2 − b`. Then the cross entries `u = aX/(1+2Y)`,
`v = bY/(1+2X)` of the priced mean matrix are positive, `uv < 1`, and `a(1+u) = u(3+2v−uv)`,
`b(1+v) = v(3+2u−uv)`. -/
theorem relations_of_fixedPoint {a b f₀ f₁ X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haf : a + f₀ = 2) (hbf : b + f₁ = 2) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hfx : X * (a / (1 + 2 * Y) + f₀) = 2) (hfy : Y * (b / (1 + 2 * X) + f₁) = 2) :
    0 < a * X / (1 + 2 * Y) ∧ 0 < b * Y / (1 + 2 * X) ∧
      a * X / (1 + 2 * Y) * (b * Y / (1 + 2 * X)) < 1 ∧
      a * (1 + a * X / (1 + 2 * Y)) = a * X / (1 + 2 * Y) *
        (3 + 2 * (b * Y / (1 + 2 * X)) - a * X / (1 + 2 * Y) * (b * Y / (1 + 2 * X))) ∧
      b * (1 + b * Y / (1 + 2 * X)) = b * Y / (1 + 2 * X) *
        (3 + 2 * (a * X / (1 + 2 * Y)) - a * X / (1 + 2 * Y) * (b * Y / (1 + 2 * X))) := by
  have hY1 : 0 < 1 + 2 * Y := by linarith
  have hX1 : 0 < 1 + 2 * X := by linarith
  have hXpos : 0 < X := by
    rcases hX.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hfx; norm_num at hfx
  have hYpos : 0 < Y := by
    rcases hY.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hfy; norm_num at hfy
  have hu' : a * X / (1 + 2 * Y) * (1 + 2 * Y) = a * X := by field_simp
  have hv' : b * Y / (1 + 2 * X) * (1 + 2 * X) = b * Y := by field_simp
  have hux : a * X / (1 + 2 * Y) + f₀ * X = 2 := by linear_combination hfx
  have hvy : b * Y / (1 + 2 * X) + f₁ * Y = 2 := by linear_combination hfy
  have hupos : 0 < a * X / (1 + 2 * Y) := by positivity
  have hvpos : 0 < b * Y / (1 + 2 * X) := by positivity
  generalize a * X / (1 + 2 * Y) = u at hu' hux hupos ⊢
  generalize b * Y / (1 + 2 * X) = v at hv' hvy hvpos ⊢
  have hXrec : X = 1 + u * Y := by
    linear_combination (1 / 2) * hux - (1 / 2) * hu' - (1 / 2) * X * haf
  have hYrec : Y = 1 + v * X := by
    linear_combination (1 / 2) * hvy - (1 / 2) * hv' - (1 / 2) * Y * hbf
  have hXs : X * (1 - u * v) = 1 + u := by linear_combination hXrec + u * hYrec
  have hYs : Y * (1 - u * v) = 1 + v := by linear_combination hYrec + v * hXrec
  have hlt : u * v < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hX (sub_nonneg.2 h)]
  refine ⟨hupos, hvpos, hlt, ?_, ?_⟩
  · linear_combination (-a) * hXs - (1 - u * v) * hu' + 2 * u * hYs
  · linear_combination (-b) * hYs - (1 - u * v) * hv' + 2 * v * hXs

/-- The constant `c = (15 − √42)/10` is a root of `x(3 − x) = 1.83`. -/
theorem bound_root : (15 - Real.sqrt 42) / 10 * (3 - (15 - Real.sqrt 42) / 10) = 1.83 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 42 by norm_num)
  nlinarith [h]

/-- The constant `c = (15 − √42)/10` lies below one. -/
theorem bound_lt_one : (15 - Real.sqrt 42) / 10 < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 42 by norm_num)
  have h0 := Real.sqrt_nonneg 42
  nlinarith [h, h0]

/-- **The share-segment bound.** If the cross entries `u, v > 0` with `uv < 1` satisfy the
eliminated relations with recursive shares `a, b` summing to `3.66`, then
`√(uv) ≤ (15 − √42)/10`. The proof is the identity
`(a + b − 2ρ(3 − ρ))(1 + u)(1 + v) = 3(1 − ρ)²(u + v − 2ρ)` for `ρ = √(uv)`, with AM–GM. -/
theorem sqrt_mul_le_of_relations {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u * v < 1)
    (h₁ : a * (1 + u) = u * (3 + 2 * v - u * v)) (h₂ : b * (1 + v) = v * (3 + 2 * u - u * v))
    (hab : a + b = 3.66) :
    Real.sqrt (u * v) ≤ (15 - Real.sqrt 42) / 10 := by
  have hr0 : 0 ≤ Real.sqrt (u * v) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_pos hu hv).le
  generalize Real.sqrt (u * v) = r at hr0 hr2 ⊢
  have hr1 : r < 1 := by nlinarith
  have hs : 2 * r ≤ u + v := by nlinarith [sq_nonneg (u - v)]
  have key : (a + b - 2 * r * (3 - r)) * ((1 + u) * (1 + v)) =
      3 * (1 - r) ^ 2 * (u + v - 2 * r) := by
    linear_combination (1 + v) * h₁ + (1 + u) * h₂ - (10 + u + v - 2 * u * v - 6 * r) * hr2
  have hpos : 0 < (1 + u) * (1 + v) := by positivity
  have hrhs : 0 ≤ 3 * (1 - r) ^ 2 * (u + v - 2 * r) := by
    have : 0 ≤ u + v - 2 * r := by linarith
    positivity
  have hge : 0 ≤ a + b - 2 * r * (3 - r) := by
    rw [← key] at hrhs
    exact nonneg_of_mul_nonneg_left hrhs hpos
  have hroot := bound_root
  have hlt := bound_lt_one
  by_contra hcon
  push Not at hcon
  have hprod : 0 < (r - (15 - Real.sqrt 42) / 10) * (3 - r - (15 - Real.sqrt 42) / 10) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hprod, hroot]

/-- **Equality at equal shares.** If the cross entries `u, v > 0` with `uv < 1` satisfy the
eliminated relations with recursive shares `a, b` both equal to `1.83`, then
`√(uv) = (15 − √42)/10`. -/
theorem sqrt_mul_eq_of_relations {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u * v < 1)
    (h₁ : a * (1 + u) = u * (3 + 2 * v - u * v)) (h₂' : b * (1 + v) = v * (3 + 2 * u - u * v))
    (ha : a = 1.83) (hb : b = 1.83) :
    Real.sqrt (u * v) = (15 - Real.sqrt 42) / 10 := by
  have h₂ : a * (1 + v) = v * (3 + 2 * u - u * v) := by rw [ha, ← hb]; exact h₂'
  have hdiff : (u - v) * (a - 3 + u * v) = 0 := by linear_combination h₁ - h₂
  have hneg : a - 3 + u * v ≠ 0 := by rw [ha]; intro h; nlinarith
  have huv' : u = v := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hneg)
  subst huv'
  rw [Real.sqrt_mul_self hu.le]
  have hu1 : u < 1 := by nlinarith
  have hq : (1 + u) * (u * (3 - u) - 1.83) = 0 := by rw [← ha]; linear_combination -h₁
  have hq' : u * (3 - u) = 1.83 := by
    have := (mul_eq_zero.1 hq).resolve_left (by linarith)
    linarith
  have hroot := bound_root
  have hlt := bound_lt_one
  have hfac : (u - (15 - Real.sqrt 42) / 10) * (3 - u - (15 - Real.sqrt 42) / 10) = 0 := by
    linear_combination hq' - hroot
  have h2 : 3 - u - (15 - Real.sqrt 42) / 10 ≠ 0 := by intro h; linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right h2)

/-! ### The priced mean matrix at a share vector -/

/-- The harmonic-mean operator of the two-rule grammar at unit charge, at a rule whose recursive
production has value `1 + 2y`. -/
theorem chargedPhiAtShares_eq (m : graph.ProdFun) (R : Fin 2) (x : Fin 2 → ℝ) (y : ℝ)
    (hy : graph.prodCharge graph.unitCharge x (R := R) true = 1 + 2 * y) :
    graph.chargedPhiAtShares graph.unitCharge m x R = 2 / (m R true / (1 + 2 * y) + m R false) := by
  rw [Skeleton.chargedPhiAtShares, sum_production, hy, prodCharge_false,
    show graph.n R = 2 from Fintype.card_bool]
  have h1 : graph.unitCharge R false = 1 := rfl
  rw [h1, inv_one, mul_one, ← div_eq_mul_inv]
  push_cast
  rfl

/-- The harmonic-mean equation at a rule, with its denominator cleared, on the two-rule grammar.
Here `m` is a share vector, `Γ` is a nonnegative fixed point of the charged operator at the unit
charge and `m`, and the recursive production of the rule `R` has value `1 + 2y` at `Γ` with `0 ≤ y`.
-/
theorem fixedPoint_cleared {m : graph.ProdFun} (hm : graph.IsShareVector m) (R : Fin 2)
    {Γ : Fin 2 → ℝ} (hΓ : graph.IsNonnegFixedPoint graph.unitCharge m Γ) (y : ℝ)
    (hy : graph.prodCharge graph.unitCharge Γ (R := R) true = 1 + 2 * y) (hy0 : 0 ≤ y) :
    Γ R * (m R true / (1 + 2 * y) + m R false) = 2 := by
  have h := hΓ.2 R
  rw [chargedPhiAtShares_eq m R Γ y hy] at h
  have hD : 0 < m R true / (1 + 2 * y) + m R false := by
    have := hm.1 R true
    have := hm.1 R false
    have : 0 < 1 + 2 * y := by linarith
    positivity
  rw [← h]
  exact div_mul_cancel₀ 2 hD.ne'

/-- **The eliminated relations at a share vector.** On the two-rule grammar at unit charge and any
share vector `m`, the two cross entries `u = M₀₁`, `v = M₁₀` of the mean matrix `M` of the drawn
rows are positive, `uv < 1`, and `m₀(1+u) = u(3+2v−uv)`, `m₁(1+v) = v(3+2u−uv)` for the recursive
shares `m₀, m₁`; the spectral radius is `√(uv)`. -/
theorem chart_relations {m : graph.ProdFun} (hm : graph.IsShareVector m) :
    0 < graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 ∧
    0 < graph.meanMatrix (graph.chart graph.unitCharge m) 1 0 ∧
    graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 *
      graph.meanMatrix (graph.chart graph.unitCharge m) 1 0 < 1 ∧
    m 0 true * (1 + graph.meanMatrix (graph.chart graph.unitCharge m) 0 1) =
      graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 *
        (3 + 2 * graph.meanMatrix (graph.chart graph.unitCharge m) 1 0 -
          graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 *
            graph.meanMatrix (graph.chart graph.unitCharge m) 1 0) ∧
    m 1 true * (1 + graph.meanMatrix (graph.chart graph.unitCharge m) 1 0) =
      graph.meanMatrix (graph.chart graph.unitCharge m) 1 0 *
        (3 + 2 * graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 -
          graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 *
            graph.meanMatrix (graph.chart graph.unitCharge m) 1 0) ∧
    Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge m)) =
      Real.sqrt (graph.meanMatrix (graph.chart graph.unitCharge m) 0 1 *
        graph.meanMatrix (graph.chart graph.unitCharge m) 1 0) := by
  have hfix : graph.IsNonnegFixedPoint graph.unitCharge m
      (graph.chargedLfp graph.unitCharge m) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp (fun _ _ =>
        one_pos) hm.1
      graph_productive
  set Γ := graph.chargedLfp graph.unitCharge m with hΓdef
  have hc0 : graph.prodCharge graph.unitCharge Γ (R := 0) true = 1 + 2 * Γ 1 :=
    prodCharge_zero_true _ _
  have hc1 : graph.prodCharge graph.unitCharge Γ (R := 1) true = 1 + 2 * Γ 0 :=
    prodCharge_one_true _ _
  have hfx := fixedPoint_cleared hm 0 hfix (Γ 1) hc0 (hfix.1 1)
  have hfy := fixedPoint_cleared hm 1 hfix (Γ 0) hc1 (hfix.1 0)
  have hn0 := hm.2 0
  have hn1 := hm.2 1
  rw [sum_production, show graph.n 0 = 2 from Fintype.card_bool] at hn0
  rw [sum_production, show graph.n 1 = 2 from Fintype.card_bool] at hn1
  push_cast at hn0 hn1
  obtain ⟨e00, e11, e01, e10⟩ := meanMatrix_entries (graph.chart graph.unitCharge m)
  have hP0 : 2 * graph.chart graph.unitCharge m 0 true = m 0 true * Γ 0 / (1 + 2 * Γ 1) := by
    have hch : graph.chart graph.unitCharge m 0 true = m 0 true * Γ 0 /
        ((graph.n 0 : ℝ) * graph.prodCharge graph.unitCharge Γ (R := 0) true) := rfl
    rw [hch, show graph.n 0 = 2 from Fintype.card_bool, hc0]
    have : 0 < 1 + 2 * Γ 1 := by linarith [hfix.1 1]
    field_simp
    ring
  have hP1 : 2 * graph.chart graph.unitCharge m 1 true = m 1 true * Γ 1 / (1 + 2 * Γ 0) := by
    have hch : graph.chart graph.unitCharge m 1 true = m 1 true * Γ 1 /
        ((graph.n 1 : ℝ) * graph.prodCharge graph.unitCharge Γ (R := 1) true) := rfl
    rw [hch, show graph.n 1 = 2 from Fintype.card_bool, hc1]
    have : 0 < 1 + 2 * Γ 0 := by linarith [hfix.1 0]
    field_simp
    ring
  rw [e01, e10, hP0, hP1]
  obtain ⟨h1, h2, h3, h4, h5⟩ := relations_of_fixedPoint (hm.1 0 true) (hm.1 1 true) hn0 hn1
    (hfix.1 0) (hfix.1 1) hfx hfy
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [Matrix.realRadius_antidiag _ e00 e11 (by rw [e01, hP0]; exact h1) (by rw [e10, hP1]; exact
      h2),
    e01, e10, hP0, hP1]

/-! ### The two share vectors and their outputs -/

/-- `sharesA` is a share vector of the two-rule grammar. -/
theorem isShareVector_sharesA : graph.IsShareVector sharesA := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> cases p <;> norm_num [sharesA]
  · rw [sum_production, show graph.n R = 2 from Fintype.card_bool]
    fin_cases R <;> norm_num [sharesA]

/-- `sharesB` is a share vector of the two-rule grammar. -/
theorem isShareVector_sharesB : graph.IsShareVector sharesB := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> cases p <;> norm_num [sharesB]
  · rw [sum_production, show graph.n R = 2 from Fintype.card_bool]
    fin_cases R <;> norm_num [sharesB]

/-- The recursive entry of the drawn rows of the two-rule grammar at unit charge, in terms of the
from-zero solves. -/
theorem chart_true_eq (m : graph.ProdFun) :
    graph.chart graph.unitCharge m 0 true = m 0 true
        * graph.chargedLfp graph.unitCharge m 0 /
        (2 * (1 + 2 * graph.chargedLfp graph.unitCharge m 1)) ∧
      graph.chart graph.unitCharge m 1 true = m 1 true
          * graph.chargedLfp graph.unitCharge m 1 /
        (2 * (1 + 2 * graph.chargedLfp graph.unitCharge m 0)) := by
  refine ⟨?_, ?_⟩
  · have hch : graph.chart graph.unitCharge m 0 true = m 0 true *
        graph.chargedLfp graph.unitCharge m 0 / ((graph.n 0 : ℝ) *
          graph.prodCharge graph.unitCharge (graph.chargedLfp graph.unitCharge m) (R
              := 0) true) :=
      rfl
    rw [hch, show graph.n 0 = 2 from Fintype.card_bool, prodCharge_zero_true]
    rfl
  · have hch : graph.chart graph.unitCharge m 1 true = m 1 true *
        graph.chargedLfp graph.unitCharge m 1 / ((graph.n 1 : ℝ) *
          graph.prodCharge graph.unitCharge (graph.chargedLfp graph.unitCharge m) (R
              := 1) true) :=
      rfl
    rw [hch, show graph.n 1 = 2 from Fintype.card_bool, prodCharge_one_true]
    rfl

/-- A vector solving the harmonic-mean equations at unit charge is the solved charge. Here `m` is a
share vector of the two-rule grammar and the vector `Γ` is nonnegative. -/
theorem chargedLfp_eq_of_eqs {m : graph.ProdFun} (hm : graph.IsShareVector m) (Γ
    : Fin 2 → ℝ)
    (hΓ : ∀ R, 0 ≤ Γ R)
    (h0 : 2 / (m 0 true / (1 + 2 * Γ 1) + m 0 false) = Γ 0)
    (h1 : 2 / (m 1 true / (1 + 2 * Γ 0) + m 1 false) = Γ 1) :
    graph.chargedLfp graph.unitCharge m = Γ := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _
      => one_pos) hm.1
    ⟨hΓ, fun R => ?_⟩
  fin_cases R
  · exact (chargedPhiAtShares_eq m 0 Γ (Γ 1) (prodCharge_zero_true _ _)).trans h0
  · exact (chargedPhiAtShares_eq m 1 Γ (Γ 0) (prodCharge_one_true _ _)).trans h1

/-- The from-zero solves of the two-rule grammar at the unit charge and `sharesA` are `(10, 5)`. -/
theorem chargedLfp_sharesA : graph.chargedLfp graph.unitCharge sharesA
    = ![10, 5] := by
  refine chargedLfp_eq_of_eqs isShareVector_sharesA _ (fun R => ?_) ?_ ?_
  · fin_cases R <;> norm_num
  · norm_num [sharesA]
  · norm_num [sharesA]

/-- The from-zero solves of the two-rule grammar at the unit charge and `sharesB` are `(5, 10)`. -/
theorem chargedLfp_sharesB : graph.chargedLfp graph.unitCharge sharesB
    = ![5, 10] := by
  refine chargedLfp_eq_of_eqs isShareVector_sharesB _ (fun R => ?_) ?_ ?_
  · fin_cases R <;> norm_num
  · norm_num [sharesB]
  · norm_num [sharesB]

/-- The recursive entries of the drawn rows of the two-rule grammar at the unit charge and
`sharesA`: `0.9` and `0.2`. -/
theorem chart_sharesA : graph.chart graph.unitCharge sharesA 0 true = 0.9 ∧
    graph.chart graph.unitCharge sharesA 1 true = 0.2 := by
  obtain ⟨h0, h1⟩ := chart_true_eq sharesA
  rw [h0, h1, chargedLfp_sharesA]
  norm_num [sharesA]

/-- The recursive entries of the drawn rows of the two-rule grammar at the unit charge and
`sharesB`: `0.2` and `0.9`. -/
theorem chart_sharesB : graph.chart graph.unitCharge sharesB 0 true = 0.2 ∧
    graph.chart graph.unitCharge sharesB 1 true = 0.9 := by
  obtain ⟨h0, h1⟩ := chart_true_eq sharesB
  rw [h0, h1, chargedLfp_sharesB]
  norm_num [sharesB]

/-! ### The witness -/

/-- The share segment from `sharesB` to `sharesA` stays among the share vectors of the two-rule
grammar. -/
theorem isShareVector_segment {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    graph.IsShareVector (fun R p => t * sharesA R p + (1 - t) * sharesB R p) :=
  ⟨graph.convex_mult_pos isShareVector_sharesA.1 isShareVector_sharesB.1 ht0 ht1,
    graph.isShareNormalized_convex isShareVector_sharesA.2 isShareVector_sharesB.2⟩

/-- **Mixing drawn rows is unsafe, mixing shares is safe.** On the two-rule grammar at unit
charge: the outputs of `sharesA` and `sharesB` have spectral radius `√0.72`; their entrywise
midpoint has spectral radius `1.1`; the output assembled from the first row of one and the second
row of the other has spectral radius `1.8`; neither is the drawn output of a share vector at any
positive charge on either arm; along the share segment the spectral radius of the output is at
most `(15 − √42)/10`, with equality at the midpoint. -/
theorem mixing_witness :
    Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge sharesA)) = Real.sqrt 0.72 ∧
    Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge sharesB)) = Real.sqrt 0.72 ∧
    Matrix.realRadius (graph.meanMatrix (fun R p =>
        (graph.chart graph.unitCharge sharesA R p +
          graph.chart graph.unitCharge sharesB R p) / 2)) = 1.1 ∧
    Matrix.realRadius (graph.meanMatrix (fun R p =>
        if R = 0 then graph.chart graph.unitCharge sharesA R p
        else graph.chart graph.unitCharge sharesB R p)) = 1.8 ∧
    (∀ (cut : Bool) (γ m : graph.ProdFun), graph.IsPositiveCharge γ →
      graph.IsShareVector m →
      graph.drawnChart cut γ m ≠ (fun R p =>
        (graph.chart graph.unitCharge sharesA R p +
          graph.chart graph.unitCharge sharesB R p) / 2) ∧
      graph.drawnChart cut γ m ≠ (fun R p =>
        if R = 0 then graph.chart graph.unitCharge sharesA R p
        else graph.chart graph.unitCharge sharesB R p)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge
        (fun R p => t * sharesA R p + (1 - t) * sharesB R p))) ≤
        (15 - Real.sqrt 42) / 10) ∧
    Matrix.realRadius (graph.meanMatrix (graph.chart graph.unitCharge
      (fun R p => (1 / 2) * sharesA R p + (1 - 1 / 2) * sharesB R p))) =
      (15 - Real.sqrt 42) / 10 := by
  obtain ⟨cA0, cA1⟩ := chart_sharesA
  obtain ⟨cB0, cB1⟩ := chart_sharesB
  -- the midpoint and the assembled outputs
  have hmid : Matrix.realRadius (graph.meanMatrix (fun R p =>
      (graph.chart graph.unitCharge sharesA R p +
        graph.chart graph.unitCharge sharesB R p) / 2)) = 1.1 := by
    obtain ⟨e00, e11, e01, e10⟩ := meanMatrix_entries (fun R p =>
      (graph.chart graph.unitCharge sharesA R p + graph.chart graph.unitCharge sharesB R p) / 2)
    have h01 : graph.meanMatrix (fun R p =>
        (graph.chart graph.unitCharge sharesA R p +
          graph.chart graph.unitCharge sharesB R p) / 2) 0 1 = 1.1 := by
      rw [e01, cA0, cB0]; norm_num
    have h10 : graph.meanMatrix (fun R p =>
        (graph.chart graph.unitCharge sharesA R p +
          graph.chart graph.unitCharge sharesB R p) / 2) 1 0 = 1.1 := by
      rw [e10, cA1, cB1]; norm_num
    rw [Matrix.realRadius_antidiag _ e00 e11 (by rw [h01]; norm_num) (by rw [h10]; norm_num), h01,
        h10,
      Real.sqrt_mul_self (by norm_num)]
  have hasm : Matrix.realRadius (graph.meanMatrix (fun R p =>
      if R = 0 then graph.chart graph.unitCharge sharesA R p
      else graph.chart graph.unitCharge sharesB R p)) = 1.8 := by
    obtain ⟨e00, e11, e01, e10⟩ := meanMatrix_entries (fun R p =>
      if R = 0 then graph.chart graph.unitCharge sharesA R p
      else graph.chart graph.unitCharge sharesB R p)
    have h01 : graph.meanMatrix (fun R p =>
        if R = 0 then graph.chart graph.unitCharge sharesA R p
        else graph.chart graph.unitCharge sharesB R p) 0 1 = 1.8 := by
      rw [e01, if_pos rfl, cA0]; norm_num
    have h10 : graph.meanMatrix (fun R p =>
        if R = 0 then graph.chart graph.unitCharge sharesA R p
        else graph.chart graph.unitCharge sharesB R p) 1 0 = 1.8 := by
      rw [e10, if_neg (by decide), cB1]; norm_num
    rw [Matrix.realRadius_antidiag _ e00 e11 (by rw [h01]; norm_num) (by rw [h10]; norm_num), h01,
        h10,
      Real.sqrt_mul_self (by norm_num)]
  refine ⟨?_, ?_, hmid, hasm, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, hr⟩ := chart_relations isShareVector_sharesA
    obtain ⟨-, -, e01, e10⟩ := meanMatrix_entries (graph.chart graph.unitCharge sharesA)
    rw [hr, e01, e10, cA0, cA1]
    norm_num
  · obtain ⟨-, -, -, -, -, hr⟩ := chart_relations isShareVector_sharesB
    obtain ⟨-, -, e01, e10⟩ := meanMatrix_entries (graph.chart graph.unitCharge sharesB)
    rw [hr, e01, e10, cB0, cB1]
    norm_num
  · intro cut γ m hγ hm
    have hsub := (drawnChart_safe (graph_admissible hγ) cut hm).2.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hsub
      have := (Matrix.realRadius_lt_one_iff _).2 hsub
      rw [hmid] at this
      norm_num at this
    · rw [h] at hsub
      have := (Matrix.realRadius_lt_one_iff _).2 hsub
      rw [hasm] at this
      norm_num at this
  · intro t ht0 ht1
    obtain ⟨hu, hv, huv, h₁, h₂, hr⟩ := chart_relations (isShareVector_segment ht0 ht1)
    rw [hr]
    refine sqrt_mul_le_of_relations hu hv huv h₁ h₂ ?_
    norm_num [sharesA, sharesB]
    ring
  · obtain ⟨hu, hv, huv, h₁, h₂, hr⟩ :=
      chart_relations (isShareVector_segment (t := 1 / 2) (by norm_num) (by norm_num))
    rw [hr]
    refine sqrt_mul_eq_of_relations hu hv huv h₁ h₂ ?_ ?_ <;>
    norm_num [sharesA, sharesB]

end ShareMixingWitness

end PricedGrammars
