/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import PricedGrammars.Classical.Analysis.BoundedFamilyAverage
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.TangentCalculus
import Mathlib.Analysis.Analytic.Constructions
import PricedGrammars.Classical.Calculus.AnalyticInverseEquation
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.FinitelyManyRulesAboveOne
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.SolverJacobianInverse

/-!
# The solved charge is analytic in the charge and the shares where the solver Jacobian inverts

At a positive charge `γ` and unnormalised shares `m`, scale the charge and the share of every
production by factors `1 + h` and `1 + k`, with `h` and `k` bounded over all productions. Where
`Σ_k J^k Γ̄` is within a bounded factor of the solved charge `Γ̄` (`J` the solver Jacobian), the
pricing equation at the scaled data has a solution `Γ̄·(1 + ψ(h, k))` near `Γ̄` in the supremum over
all rules, and `ψ` is a real-analytic map between spaces of bounded families; so is the relative
change of the pricing output. Under a charge floor, and at a finite share scale of `m` at every
rule, the solution is the least fixed point at every small scaling that leaves the share scale above
one at finitely many rules only, and at a bounded-charge profile it is the least fixed point at
every small scaling.

## Main definitions

* `CountableSkeleton.scaledCharge`, `CountableSkeleton.scaledShares` — the charge `γ·(1 + h)` and
  the shares `m·(1 + k)`.

## Main results

* `CountableSkeleton.exists_analyticAt_isSolvedCharge` — the analytic solution near `Γ̄`.
* `CountableSkeleton.exists_analyticAt_chargedLfp_of_hasChargeFloor` — under a charge floor and at
  base shares of finite share scale, it is the least fixed point at every small scaling where at
  most finitely many rules have a share scale above one.
* `CountableSkeleton.exists_analyticAt_chargedLfp_of_mem_boundedChargeProfiles` — at a
  bounded-charge profile under a charge floor it is the least fixed point at every small scaling.
* `CountableSkeleton.analyticAt_chargedLfp_apply_of_mem_boundedChargeProfiles` — so there the least
  fixed point and the pricing output are real-analytic at each rule and at each production.

## Modeling decisions

* **The coordinates** are relative: a bounded family `h` on the productions scales the charge of
  the production `p` by `1 + h_p`, and likewise the shares. At a charge bounded above and bounded
  away from zero these are the bounded changes of the charge.
* **Bounded families** are the Banach spaces `lp (fun _ => ℝ) ∞`; analyticity is that of
  `AnalyticAt ℝ` at the family zero, which gives it on a neighbourhood.
* The factors are `ENNReal.ofReal (1 + ·)` and `Real.toNNReal (1 + ·)`, positive near zero.

## Scope

* The condition on `Σ_k J^k Γ̄` is a hypothesis; a positive tangent margin gives it
  (`CountableSkeleton.existsUnique_eq_add_solverJacobian_of_tangentConst_ge` with
  `CountableSkeleton.existsUnique_eq_add_solverJacobian_iff`).
* Away from a charge floor nothing is said of the least fixed point at the scaled data, only that
  the analytic family solves the pricing equation there.

## Tags

countable skeleton, solved charge, real-analytic, implicit function theorem, solver Jacobian,
bounded-charge profile, pricing output
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The scaled charge** `γ(p)·(1 + h_p)`; where `h_p < −1` the factor is read as `0`. -/
def scaledCharge (γ : ∀ R, G.Production R → ℝ≥0) (h : (Σ R, G.Production R) → ℝ) (R : V)
    (p : G.Production R) : ℝ≥0 := γ R p * Real.toNNReal (1 + h ⟨R, p⟩)

/-- **The scaled shares** `m_p·(1 + k_p)`; where `k_p < −1` the factor is read as `0`. -/
def scaledShares (m : ∀ R, G.Production R → ℝ≥0∞) (k : (Σ R, G.Production R) → ℝ) (R : V)
    (p : G.Production R) : ℝ≥0∞ := m R p * ENNReal.ofReal (1 + k ⟨R, p⟩)

theorem isPositiveCharge_scaledCharge (hγ : G.IsPositiveCharge γ) {h : (Σ R, G.Production R) → ℝ}
    (hh : ∀ i, 0 < 1 + h i) : G.IsPositiveCharge (scaledCharge γ h) := fun R p =>
  mul_pos (hγ R p) (Real.toNNReal_pos.2 (hh _))

theorem isUnnormalizedShares_scaledShares (hm : G.IsUnnormalizedShares m)
    {k : (Σ R, G.Production R) → ℝ} (hk : ∀ i, 0 < 1 + k i) :
    G.IsUnnormalizedShares (scaledShares m k) := fun R p =>
  ⟨ENNReal.mul_pos (hm R p).1.ne' (ENNReal.ofReal_pos.2 (hk _)).ne',
    ENNReal.mul_ne_top (hm R p).2 ENNReal.ofReal_ne_top⟩

theorem prodCharge_ne_zero_of_isPositiveCharge (hγ : G.IsPositiveCharge γ) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) : G.prodCharge γ x p ≠ 0 := fun h => by
  have h1 := (add_eq_zero.1 h).1
  exact (hγ R p).ne' (by exact_mod_cast h1)

/-! ### The three tables of weights at a solved charge -/

theorem toReal_pricingOutput_summable (hx : G.IsSolvedCharge γ m x) (R : V) :
    Summable fun p => (G.pricingOutput γ m x R p).toReal :=
  ENNReal.summable_toReal (by
    rw [tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)]
    exact ENNReal.one_ne_top)

theorem pricingOutput_ne_top (hx : G.IsSolvedCharge γ m x) (R : V) (p : G.Production R) :
    G.pricingOutput γ m x R p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans_eq
    (tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)))

/-- The fractions of a production charge paid at the production and through its references sum to
one, at a positive charge and a vector finite at every rule. -/
theorem div_add_tsum_mult_mul_div (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤) {R : V}
    (p : G.Production R) :
    (γ R p : ℝ≥0∞) / G.prodCharge γ x p +
      ∑' S, (G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← add_mul, ← prodCharge_eq_tsum, ← div_eq_mul_inv]
  exact ENNReal.div_self (prodCharge_ne_zero_of_isPositiveCharge hγ x p) (prodCharge_ne_top γ hf p)

theorem tsum_mult_mul_div_le_one (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤) {R : V}
    (p : G.Production R) : ∑' S, (G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p ≤ 1 :=
  le_add_self.trans_eq (div_add_tsum_mult_mul_div hγ hf p)

theorem div_prodCharge_le_one (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤) {R : V}
    (p : G.Production R) : (γ R p : ℝ≥0∞) / G.prodCharge γ x p ≤ 1 :=
  le_self_add.trans_eq (div_add_tsum_mult_mul_div hγ hf p)

theorem mult_mul_div_ne_top (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤) {R : V}
    (p : G.Production R) (S : V) : (G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.le_tsum S).trans (tsum_mult_mul_div_le_one hγ hf p))

/-- The averaging over the productions of each rule under the pricing output at a solved charge `x`.
-/
def pricingAverage (hx : G.IsSolvedCharge γ m x) :
    lp (fun _ : Σ R, G.Production R => ℝ) ∞ →L[ℝ] lp (fun _ : V => ℝ) ∞ :=
  lp.rowAverage (fun R p => (G.pricingOutput γ m x R p).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (toReal_pricingOutput_summable hx) (fun R => (hx.tsum_toReal_pricingOutput R).le)
    (fun R p => ⟨R, p⟩)

/-- The relative change of a production charge at the relative change `h` of the charge, read at a
positive charge and a vector `x` finite at every rule. -/
def chargeAverage (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤) :
    lp (fun _ : Σ R, G.Production R => ℝ) ∞ →L[ℝ] lp (fun _ : Σ R, G.Production R => ℝ) ∞ :=
  lp.rowAverage (α := fun _ => Unit)
    (fun i _ => ((γ i.1 i.2 : ℝ≥0∞) / G.prodCharge γ x i.2).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ => (hasSum_fintype _).summable) (fun i => by
      rw [tsum_fintype, Fintype.sum_unique]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        ((div_prodCharge_le_one hγ hf i.2).trans_eq ENNReal.ofReal_one.symm)) (fun i _ => i)

/-- The relative change of a production charge at the relative change `u` of the solved charge, read
at a positive charge and a vector `x` finite at every rule. -/
def referenceAverage (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤) :
    lp (fun _ : V => ℝ) ∞ →L[ℝ] lp (fun _ : Σ R, G.Production R => ℝ) ∞ :=
  lp.rowAverage (α := fun _ => V)
    (fun i S => ((G.mult i.1 i.2 S : ℝ≥0∞) * x S / G.prodCharge γ x i.2).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun i => ENNReal.summable_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_mult_mul_div_le_one hγ hf i.2))) (fun i => by
      rw [← ENNReal.tsum_toReal_eq (mult_mul_div_ne_top hγ hf i.2)]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        ((tsum_mult_mul_div_le_one hγ hf i.2).trans_eq ENNReal.ofReal_one.symm)) (fun _ S => S)

/-- The value at the rule of a production. -/
def ruleOfProduction : lp (fun _ : V => ℝ) ∞ →L[ℝ] lp (fun _ : Σ R, G.Production R => ℝ) ∞ :=
  lp.rowAverage (α := fun _ => Unit) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ => (hasSum_fintype _).summable) (fun _ => by simp) (fun i _ => i.1)

theorem ruleOfProduction_apply (u : lp (fun _ : V => ℝ) ∞) (i : Σ R, G.Production R) :
    ruleOfProduction u i = u i.1 := by
  simp [ruleOfProduction]

theorem pricingAverage_one (hx : G.IsSolvedCharge γ m x) : pricingAverage hx 1 = 1 := by
  ext R
  simp only [pricingAverage, lp.rowAverage_apply, lp.infty_coeFn_one, Pi.one_apply, mul_one]
  exact hx.tsum_toReal_pricingOutput R

/-! ### The pricing equation in relative coordinates -/

/-- The production charge at the scaled data, at a positive charge, a vector `x` finite at every
rule and factors `1 + h` and `1 + u` all positive. -/
theorem prodCharge_scaledCharge (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤)
    {h : lp (fun _ : Σ R, G.Production R => ℝ) ∞} {u : lp (fun _ : V => ℝ) ∞}
    (hh : ∀ i, 0 < 1 + h i) (hu : ∀ S, 0 < 1 + u S) {R : V} (p : G.Production R) :
    G.prodCharge (scaledCharge γ h) (fun S => x S * ENNReal.ofReal (1 + u S)) p =
      G.prodCharge γ x p *
        ENNReal.ofReal (1 + (chargeAverage hγ hf h + referenceAverage hγ hf u) ⟨R, p⟩) := by
  set W := G.prodCharge γ x p with hW
  have hW0 : W ≠ 0 := prodCharge_ne_zero_of_isPositiveCharge hγ x p
  have hWt : W ≠ ⊤ := prodCharge_ne_top γ hf p
  set a : ℝ≥0∞ := (γ R p : ℝ≥0∞) / W with ha
  set b : V → ℝ≥0∞ := fun S => (G.mult R p S : ℝ≥0∞) * x S / W with hb
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (div_prodCharge_le_one hγ hf p)
  have hbt : ∀ S, b S ≠ ⊤ := mult_mul_div_ne_top hγ hf p
  have hbs : ∑' S, b S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_mult_mul_div_le_one hγ hf p)
  have hone : a.toReal + ∑' S, (b S).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq hbt, ← ENNReal.toReal_add hat hbs,
      div_add_tsum_mult_mul_div hγ hf p, ENNReal.toReal_one]
  have hsb : Summable fun S => (b S).toReal := ENNReal.summable_toReal hbs
  have hsbu : Summable fun S => (b S).toReal * u S :=
    lp.summable_weight_mul (ι := Unit) (α := fun _ => V) (w := fun _ S => (b S).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (fun _ => hsb) (fun _ S => S) u ()
  have hval : 1 + (chargeAverage hγ hf h + referenceAverage hγ hf u) ⟨R, p⟩ =
      a.toReal * (1 + h ⟨R, p⟩) + ∑' S, (b S).toReal * (1 + u S) := by
    have h1 : (chargeAverage hγ hf h + referenceAverage hγ hf u) ⟨R, p⟩ =
        a.toReal * h ⟨R, p⟩ + ∑' S, (b S).toReal * u S := by
      rw [lp.coeFn_add, Pi.add_apply, chargeAverage, referenceAverage, lp.rowAverage_apply,
        lp.rowAverage_apply, tsum_fintype, Fintype.sum_unique]
    simp_rw [mul_add, mul_one]
    rw [h1, hsb.tsum_add hsbu]
    linarith
  have hnn : ∀ S, 0 ≤ (b S).toReal * (1 + u S) := fun S =>
    mul_nonneg ENNReal.toReal_nonneg (hu S).le
  have hsum : Summable fun S => (b S).toReal * (1 + u S) := by
    simp_rw [mul_add, mul_one]
    exact hsb.add hsbu
  rw [hval, ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (hh _).le) (tsum_nonneg hnn),
    ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hat, mul_add, ← mul_assoc, ha, ENNReal.mul_div_cancel hW0 hWt,
    prodCharge_eq_tsum, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun S => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hbt S), ← mul_assoc,
    ← mul_assoc, hb]
  dsimp only
  rw [ENNReal.mul_div_cancel hW0 hWt]

/-- **The pricing equation in relative coordinates**: at a positive charge and a solved charge `x`,
with the factors `1 + h`, `1 + k` and `1 + u` all positive and `‖z‖ < 1`, `x·(1 + u)` solves it at
the scaled data where `(1 + u)·A((1 + k)/(1 + z)) = 1`, `A` the average under the pricing output and
`z` the relative change of the production charges. -/
theorem isSolvedCharge_of_relative_eq (hγ : G.IsPositiveCharge γ) (hx : G.IsSolvedCharge γ m x)
    {h k : lp (fun _ : Σ R, G.Production R => ℝ) ∞} {u : lp (fun _ : V => ℝ) ∞}
    (hh : ∀ i, 0 < 1 + h i) (hk : ∀ i, 0 < 1 + k i) (hu : ∀ S, 0 < 1 + u S)
    (hz : ‖chargeAverage hγ hx.ne_top h + referenceAverage hγ hx.ne_top u‖ < 1)
    (he : (1 + u) * pricingAverage hx ((1 + k) *
      Ring.inverse (1 + (chargeAverage hγ hx.ne_top h + referenceAverage hγ hx.ne_top u))) = 1) :
    G.IsSolvedCharge (scaledCharge γ h) (scaledShares m k)
      (fun S => x S * ENNReal.ofReal (1 + u S)) := by
  set z := chargeAverage hγ hx.ne_top h + referenceAverage hγ hx.ne_top u with hzdef
  have hz0 := lp.one_add_pos_of_norm_lt_one hz
  refine ⟨fun R => ENNReal.mul_pos (hx.pos R).ne' (ENNReal.ofReal_pos.2 (hu R)).ne',
    fun R => ENNReal.mul_ne_top (hx.ne_top R) ENNReal.ofReal_ne_top, ?_⟩
  funext R
  have heR := congrArg (fun f : lp (fun _ : V => ℝ) ∞ => f R) he
  have hin : ∀ i, ((1 + k) * Ring.inverse (1 + z)) i = (1 + k i) * (1 + z i)⁻¹ := fun i => by
    rw [lp.infty_coeFn_mul, Pi.mul_apply, lp.inverse_one_add_apply hz]
    rfl
  have hA : (pricingAverage hx ((1 + k) * Ring.inverse (1 + z))) R =
      ∑' p, (G.pricingOutput γ m x R p).toReal * ((1 + k ⟨R, p⟩) * (1 + z ⟨R, p⟩)⁻¹) := by
    rw [pricingAverage, lp.rowAverage_apply]
    exact tsum_congr fun p => by rw [hin]
  have hs : Summable fun p : G.Production R =>
      (G.pricingOutput γ m x R p).toReal * ((1 + k ⟨R, p⟩) * (1 + z ⟨R, p⟩)⁻¹) := by
    have := lp.summable_weight_mul (fun _ _ => ENNReal.toReal_nonneg)
      (toReal_pricingOutput_summable hx) (fun R p => ⟨R, p⟩) ((1 + k) * Ring.inverse (1 + z)) R
    simpa only [hin] using this
  have hnn : ∀ p : G.Production R,
      0 ≤ (G.pricingOutput γ m x R p).toReal * ((1 + k ⟨R, p⟩) * (1 + z ⟨R, p⟩)⁻¹) := fun p =>
    mul_nonneg ENNReal.toReal_nonneg (mul_pos (hk _) (inv_pos.2 (hz0 _))).le
  have hsum : ∑' p, (G.pricingOutput γ m x R p).toReal * ((1 + k ⟨R, p⟩) * (1 + z ⟨R, p⟩)⁻¹) =
      (1 + u R)⁻¹ := by
    rw [← hA]
    exact eq_inv_of_mul_eq_one_right heR
  have hterm : ∀ p : G.Production R, scaledShares m k R p /
      G.prodCharge (scaledCharge γ h) (fun S => x S * ENNReal.ofReal (1 + u S)) p =
      (x R)⁻¹ * ENNReal.ofReal
        ((G.pricingOutput γ m x R p).toReal * ((1 + k ⟨R, p⟩) * (1 + z ⟨R, p⟩)⁻¹)) := fun p => by
    rw [prodCharge_scaledCharge hγ hx.ne_top hh hu, ← hzdef, scaledShares,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (pricingOutput_ne_top hx R p),
      ENNReal.ofReal_mul (hk _).le, ENNReal.ofReal_inv_of_pos (hz0 _), pricingOutput_apply,
      div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (prodCharge_ne_zero_of_isPositiveCharge hγ x p))
        (Or.inl (prodCharge_ne_top γ hx.ne_top p))]
    calc _ = (x R)⁻¹ * x R * (m R p * ENNReal.ofReal (1 + k ⟨R, p⟩) *
          ((G.prodCharge γ x p)⁻¹ * (ENNReal.ofReal (1 + z ⟨R, p⟩))⁻¹)) := by
          rw [ENNReal.inv_mul_cancel (hx.pos R).ne' (hx.ne_top R), one_mul]
      _ = _ := by ring
  rw [chargedPhiAtShares_apply, tsum_congr hterm, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hs, hsum, ENNReal.ofReal_inv_of_pos (hu R),
    ← ENNReal.mul_inv (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), inv_inv]

/-- **The pricing output at the scaled data** is the output at `x` times `(1 + k)·(1 + u)/(1 + z)`,
with `u` read at the rule of the production and `z` the relative change of the production charges.
Here the charge is positive, `x` is finite at every rule, the factors `1 + h`, `1 + k` and `1 + u`
are all positive and `‖z‖ < 1`. -/
theorem pricingOutput_scaledShares (hγ : G.IsPositiveCharge γ) (hf : ∀ S, x S ≠ ⊤)
    {h k : lp (fun _ : Σ R, G.Production R => ℝ) ∞} {u : lp (fun _ : V => ℝ) ∞}
    (hh : ∀ i, 0 < 1 + h i) (hk : ∀ i, 0 < 1 + k i) (hu : ∀ S, 0 < 1 + u S)
    (hz : ‖chargeAverage hγ hf h + referenceAverage hγ hf u‖ < 1) (R : V) (p : G.Production R) :
    G.pricingOutput (scaledCharge γ h) (scaledShares m k)
        (fun S => x S * ENNReal.ofReal (1 + u S)) R p =
      G.pricingOutput γ m x R p * ENNReal.ofReal (((1 + k) * (1 + ruleOfProduction u) *
        Ring.inverse (1 + (chargeAverage hγ hf h + referenceAverage hγ hf u)) :
          lp (fun _ : Σ R, G.Production R => ℝ) ∞) ⟨R, p⟩) := by
  have hz0 := lp.one_add_pos_of_norm_lt_one hz
  have hin : ((1 + k) * (1 + ruleOfProduction u) *
        Ring.inverse (1 + (chargeAverage hγ hf h + referenceAverage hγ hf u)) :
          lp (fun _ : Σ R, G.Production R => ℝ) ∞) ⟨R, p⟩ =
      (1 + k ⟨R, p⟩) * (1 + u R) *
        (1 + (chargeAverage hγ hf h + referenceAverage hγ hf u) ⟨R, p⟩)⁻¹ := by
    rw [lp.infty_coeFn_mul, Pi.mul_apply, lp.inverse_one_add_apply hz, lp.infty_coeFn_mul,
      Pi.mul_apply]
    congr 2
    exact congrArg (1 + ·) (ruleOfProduction_apply u _)
  rw [hin, pricingOutput_apply, prodCharge_scaledCharge hγ hf hh hu, scaledShares,
    ENNReal.ofReal_mul (mul_pos (hk _) (hu _)).le, ENNReal.ofReal_mul (hk _).le,
    ENNReal.ofReal_inv_of_pos (hz0 _), pricingOutput_apply, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (prodCharge_ne_zero_of_isPositiveCharge hγ x p))
      (Or.inl (prodCharge_ne_top γ hf p))]
  ring

/-! ### The derivative in the solved charge -/

/-- The composition of the two averages is the solver Jacobian in relative coordinates, at a
positive charge where the least fixed point is a solved charge. -/
theorem tsum_solverJacobian_mul_eq (hγ : G.IsPositiveCharge γ)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) (u : lp (fun _ : V => ℝ) ∞) (R : V) :
    ∑' S, (G.solverJacobian γ m R S).toReal * ((G.chargedLfp γ m S).toReal * u S) =
      (G.chargedLfp γ m R).toReal *
        (pricingAverage hx (referenceAverage hγ hx.ne_top u)) R := by
  set Γ := G.chargedLfp γ m
  set T : V → G.Production R → ℝ≥0∞ := fun S p =>
    G.pricingOutput γ m Γ R p * ((G.mult R p S : ℝ≥0∞) * Γ S / G.prodCharge γ Γ p) with hT
  have hJ : ∀ S, G.solverJacobian γ m R S * Γ S = Γ R * ∑' p, T S p := fun S => by
    rw [solverJacobian, tangentMap_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [hx.fixed, hT]
    dsimp only
    rw [pricingOutput_apply, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow]
    ring
  have hTT : ∑' q : V × G.Production R, T q.1 q.2 ≠ ⊤ := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' p, ∑' S, T S p ≤ ∑' p, G.pricingOutput γ m Γ R p := ENNReal.tsum_le_tsum fun p => by
          rw [hT]
          dsimp only
          rw [ENNReal.tsum_mul_left]
          exact mul_le_of_le_one_right' (tsum_mult_mul_div_le_one hγ hx.ne_top p)
      _ = 1 := tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  have hTq : ∀ S p, T S p ≠ ⊤ := fun S p => ne_top_of_le_ne_top hTT
    (ENNReal.le_tsum (f := fun q : V × G.Production R => T q.1 q.2) (S, p))
  have hs : Summable (Function.uncurry fun S p => (T S p).toReal * u S) := by
    refine Summable.of_norm_bounded ((ENNReal.summable_toReal hTT).mul_right ‖u‖) fun q => ?_
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (lp.abs_apply_le_norm u _) ENNReal.toReal_nonneg
  calc ∑' S, (G.solverJacobian γ m R S).toReal * ((Γ S).toReal * u S)
      = ∑' S, (Γ R).toReal * ∑' p, (T S p).toReal * u S := tsum_congr fun S => by
        rw [← mul_assoc, ← ENNReal.toReal_mul, hJ, ENNReal.toReal_mul,
          ENNReal.tsum_toReal_eq (hTq S), mul_assoc, tsum_mul_right]
    _ = (Γ R).toReal * ∑' p, ∑' S, (T S p).toReal * u S := by
        rw [tsum_mul_left, hs.tsum_comm]
    _ = _ := by
        rw [pricingAverage, lp.rowAverage_apply]
        refine congrArg _ (tsum_congr fun p => ?_)
        rw [referenceAverage, lp.rowAverage_apply, ← tsum_mul_left]
        refine tsum_congr fun S => ?_
        rw [hT]
        dsimp only
        rw [ENNReal.toReal_mul, mul_assoc]

/-- **The derivative of the pricing equation in the solved charge is invertible** on bounded
families, at a positive charge and unnormalised shares whose least fixed point `Γ̄` is a solved
charge, where `Σ_k J^k Γ̄` is within a bounded factor of `Γ̄`. -/
theorem isInvertible_id_sub_pricingAverage_comp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (G.solverJacobian γ m).potential (G.chargedLfp γ m) ≤ C • G.chargedLfp γ m) :
    (ContinuousLinearMap.id ℝ (lp (fun _ : V => ℝ) ∞) -
      pricingAverage hx ∘L referenceAverage hγ hx.ne_top).IsInvertible := by
  set Γ := G.chargedLfp γ m
  set K := pricingAverage hx ∘L referenceAverage hγ hx.ne_top with hK
  have hpos : ∀ R, 0 < (Γ R).toReal := fun R => ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R)
  have hsol := (existsUnique_eq_add_solverJacobian_iff hm hx.ne_top).2 hC
  have hbd : ∀ v : lp (fun _ : V => ℝ) ∞, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ R, ENNReal.ofReal |(Γ R).toReal * v R| ≤ c * Γ R := fun v =>
    ⟨ENNReal.ofReal ‖v‖, ENNReal.ofReal_ne_top, fun R => by
      rw [abs_mul, abs_of_pos (hpos R), mul_comm, ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_toReal (hx.ne_top R)]
      gcongr
      exact lp.abs_apply_le_norm v R⟩
  have heq : ∀ v w : lp (fun _ : V => ℝ) ∞, v - K v = w ↔ ∀ R, (Γ R).toReal * v R =
      (Γ R).toReal * w R + ∑' S, (G.solverJacobian γ m R S).toReal * ((Γ S).toReal * v S) := by
    intro v w
    have key : ∀ R, (Γ R).toReal * (K v) R =
        ∑' S, (G.solverJacobian γ m R S).toReal * ((Γ S).toReal * v S) := fun R =>
      (tsum_solverJacobian_mul_eq hγ hx v R).symm
    constructor
    · intro h R
      have e : w R = v R - (K v) R := by rw [← h]; rfl
      calc (Γ R).toReal * v R = (Γ R).toReal * w R + (Γ R).toReal * (K v) R := by rw [e]; ring
        _ = _ := congrArg (_ + ·) (key R)
    · intro h
      ext R
      have h1 : (Γ R).toReal * v R = (Γ R).toReal * (w R + (K v) R) := by
        rw [mul_add]
        exact (h R).trans (congrArg (_ + ·) (key R).symm)
      have h2 := mul_left_cancel₀ (hpos R).ne' h1
      change v R - (K v) R = w R
      linarith
  have hbij : Function.Bijective (ContinuousLinearMap.id ℝ (lp (fun _ : V => ℝ) ∞) - K) := by
    constructor
    · intro v v' hvv
      obtain ⟨y, -, hy⟩ := hsol (fun R => (Γ R).toReal * (v - K v) R) (hbd _)
      have h1 := hy _ ⟨hbd v, (heq v _).1 rfl⟩
      have h2 := hy _ ⟨hbd v', (heq v' (v - K v)).1 hvv.symm⟩
      ext R
      exact mul_left_cancel₀ (hpos R).ne' (congrFun (h1.trans h2.symm) R)
    · intro w
      obtain ⟨y, ⟨⟨c, hc, hy⟩, he⟩, -⟩ := hsol (fun R => (Γ R).toReal * w R) (hbd _)
      have hmem : Memℓp (fun R => y R / (Γ R).toReal) ∞ := memℓp_infty ⟨c.toReal, by
        rintro _ ⟨R, rfl⟩
        dsimp only
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos R), div_le_iff₀ (hpos R),
          ← ENNReal.toReal_mul]
        exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hc (hx.ne_top R))).1 (hy R)⟩
      refine ⟨⟨_, hmem⟩, (heq _ w).2 fun R => ?_⟩
      have hv : ∀ S, (Γ S).toReal * (y S / (Γ S).toReal) = y S := fun S =>
        mul_div_cancel₀ _ (hpos S).ne'
      have hs : ∑' S, (G.solverJacobian γ m R S).toReal *
          ((Γ S).toReal * (y S / (Γ S).toReal)) =
          ∑' S, (G.solverJacobian γ m R S).toReal * y S := tsum_congr fun S => by rw [hv]
      exact (hv R).trans ((he R).trans (congrArg _ hs.symm))
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-! ### The analytic branch -/

/-- A family continuous at a zero of it has norm below one nearby. -/
theorem eventually_norm_lt_one {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {f : X → E} {a : X} (hf : ContinuousAt f a) (h0 : f a = 0) : ∀ᶠ y in 𝓝 a, ‖f y‖ < 1 := by
  have h : Tendsto (fun y => ‖f y‖) (𝓝 a) (𝓝 0) := by
    have := hf.norm
    rwa [ContinuousAt, h0, norm_zero] at this
  exact h.eventually (gt_mem_nhds one_pos)

/-- **The solved charge moves analytically with the charge and the shares.** At a positive charge
and unnormalised shares whose least fixed point `Γ̄` is a solved charge with `Σ_k J^k Γ̄ ≤ C·Γ̄`,
`C` finite, `J` the solver Jacobian: there are maps `ψ` and `ω` from pairs of bounded families on
the productions to bounded families on the rules and on the productions, real-analytic at zero and
zero there, such that at every small `(h, k)` the vector `Γ̄·(1 + ψ(h, k))` is a solved charge at
the charge `γ·(1 + h)` and the shares `m·(1 + k)`, with the pricing output `P·(1 + ω(h, k))`, all
factors positive. -/
theorem exists_analyticAt_isSolvedCharge (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (G.solverJacobian γ m).potential (G.chargedLfp γ m) ≤ C • G.chargedLfp γ m) :
    ∃ (ψ : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
        lp (fun _ : V => ℝ) ∞)
      (ω : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
        lp (fun _ : Σ R, G.Production R => ℝ) ∞),
      AnalyticAt ℝ ψ 0 ∧ AnalyticAt ℝ ω 0 ∧ ψ 0 = 0 ∧ ω 0 = 0 ∧
      ∀ᶠ hk in 𝓝 0, (∀ i, 0 < 1 + hk.1 i) ∧ (∀ i, 0 < 1 + hk.2 i) ∧ (∀ R, 0 < 1 + ψ hk R) ∧
        (∀ i, 0 < 1 + ω hk i) ∧
        G.IsSolvedCharge (scaledCharge γ hk.1) (scaledShares m hk.2)
          (fun R => G.chargedLfp γ m R * ENNReal.ofReal (1 + ψ hk R)) ∧
        ∀ R p, G.pricingOutput (scaledCharge γ hk.1) (scaledShares m hk.2)
            (fun R => G.chargedLfp γ m R * ENNReal.ofReal (1 + ψ hk R)) R p =
          G.pricingOutput γ m (G.chargedLfp γ m) R p * ENNReal.ofReal (1 + ω hk ⟨R, p⟩) := by
  obtain ⟨ψ, hψ, hψ0, hψe⟩ := (pricingAverage hx).exists_analyticAt_one_add_mul_inverse_eq
    (chargeAverage hγ hx.ne_top) (referenceAverage hγ hx.ne_top) (pricingAverage_one hx)
    (isInvertible_id_sub_pricingAverage_comp hγ hm hx hC)
  have hg : AnalyticAt ℝ (fun hk => (hk, ψ hk)) 0 := analyticAt_id.prod hψ
  have hω := AnalyticAt.comp_of_eq (ContinuousLinearMap.analyticAt_one_add_mul_inverse
    (chargeAverage hγ hx.ne_top) (referenceAverage hγ hx.ne_top) ruleOfProduction) hg
    (Prod.ext rfl hψ0)
  set ω : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
      lp (fun _ : Σ R, G.Production R => ℝ) ∞ := fun hk =>
    (1 + hk.2) * (1 + ruleOfProduction (ψ hk)) * Ring.inverse
      (1 + (chargeAverage hγ hx.ne_top hk.1 + referenceAverage hγ hx.ne_top (ψ hk))) - 1 with hωd
  change AnalyticAt ℝ ω 0 at hω
  have hω0 : ω 0 = 0 := by
    rw [hωd]
    dsimp only
    rw [hψ0, map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, add_zero, add_zero,
      add_zero, Ring.inverse_one, one_mul, one_mul, sub_self]
  refine ⟨ψ, ω, hψ, hω, hψ0, hω0, ?_⟩
  have hZ := eventually_norm_lt_one (f := fun hk => chargeAverage hγ hx.ne_top hk.1 +
      referenceAverage hγ hx.ne_top (ψ hk))
    (((chargeAverage hγ hx.ne_top).continuous.continuousAt.comp continuousAt_fst).add
      ((referenceAverage hγ hx.ne_top).continuous.continuousAt.comp hψ.continuousAt))
    (by rw [hψ0, Prod.fst_zero, map_zero, map_zero, add_zero])
  filter_upwards [eventually_norm_lt_one continuousAt_fst rfl,
    eventually_norm_lt_one continuousAt_snd rfl, eventually_norm_lt_one hψ.continuousAt hψ0,
    eventually_norm_lt_one hω.continuousAt hω0, hZ, hψe]
    with hk h1 h2 h3 h4 h5 h6
  have p1 := lp.one_add_pos_of_norm_lt_one h1
  have p2 := lp.one_add_pos_of_norm_lt_one h2
  have p3 := lp.one_add_pos_of_norm_lt_one h3
  refine ⟨p1, p2, p3, lp.one_add_pos_of_norm_lt_one h4,
    isSolvedCharge_of_relative_eq hγ hx p1 p2 p3 h5 h6, fun R p => ?_⟩
  rw [pricingOutput_scaledShares hγ hx.ne_top p1 p2 p3 h5]
  congr 2
  have h7 : (1 + hk.2) * (1 + ruleOfProduction (ψ hk)) * Ring.inverse
      (1 + (chargeAverage hγ hx.ne_top hk.1 + referenceAverage hγ hx.ne_top (ψ hk))) =
      1 + ω hk := by
    rw [hωd]
    exact (add_sub_cancel _ _).symm
  exact congrArg (fun f : lp (fun _ : Σ R, G.Production R => ℝ) ∞ => f ⟨R, p⟩) h7

/-- **Under a charge floor the analytic solution is the least fixed point** at every small scaling
of the charge and the shares at which at most finitely many rules have a share scale above one: so
at every small scaling from share profiles to share profiles. The base shares are unnormalised, with
a finite share scale at every rule, the least fixed point `Γ̄` is a solved charge there and
`Σ_k J^k Γ̄ ≤ C·Γ̄` for a finite `C`, `J` the solver Jacobian. -/
theorem exists_analyticAt_chargedLfp_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    (hm : G.IsUnnormalizedShares m) (hs : ∀ R, G.shareScale m R ≠ ⊤)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hC : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (G.solverJacobian γ m).potential (G.chargedLfp γ m) ≤ C • G.chargedLfp γ m) :
    ∃ (ψ : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
        lp (fun _ : V => ℝ) ∞)
      (ω : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
        lp (fun _ : Σ R, G.Production R => ℝ) ∞),
      AnalyticAt ℝ ψ 0 ∧ AnalyticAt ℝ ω 0 ∧ ψ 0 = 0 ∧ ω 0 = 0 ∧
      ∀ᶠ hk in 𝓝 0, {R | 1 < G.shareScale (scaledShares m hk.2) R}.Finite →
        G.IsSolvedCharge (scaledCharge γ hk.1) (scaledShares m hk.2)
          (G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2)) ∧
        (∀ R, 0 < 1 + ψ hk R ∧ G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2) R =
          G.chargedLfp γ m R * ENNReal.ofReal (1 + ψ hk R)) ∧
        ∀ R p, 0 < 1 + ω hk ⟨R, p⟩ ∧ G.pricingOutput (scaledCharge γ hk.1) (scaledShares m hk.2)
            (G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2)) R p =
          G.pricingOutput γ m (G.chargedLfp γ m) R p * ENNReal.ofReal (1 + ω hk ⟨R, p⟩) := by
  obtain ⟨c, hc, hle⟩ := hfl
  obtain ⟨ψ, ω, hψ, hω, hψ0, hω0, h⟩ := exists_analyticAt_isSolvedCharge
    (fun R p => hc.trans_le (hle R p)) hm hx hC
  refine ⟨ψ, ω, hψ, hω, hψ0, hω0, ?_⟩
  have h2 : ∀ᶠ hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
      lp (fun _ : Σ R, G.Production R => ℝ) ∞ in 𝓝 0, ‖hk.1‖ < 1 / 2 := by
    have : Tendsto (fun hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
        lp (fun _ : Σ R, G.Production R => ℝ) ∞ => ‖hk.1‖) (𝓝 0) (𝓝 0) := by
      have := (continuous_fst.norm : Continuous fun hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
        lp (fun _ : Σ R, G.Production R => ℝ) ∞ => ‖hk.1‖).tendsto 0
      rwa [Prod.fst_zero, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h, h2, eventually_norm_lt_one continuousAt_snd rfl]
    with hk ⟨_, _, p3, p4, h5, h6⟩ h1 h2 hfin
  have hfl' : G.HasChargeFloor (scaledCharge γ hk.1) := by
    refine ⟨c * Real.toNNReal (1 / 2), mul_pos hc (Real.toNNReal_pos.2 (by norm_num)),
      fun R p => mul_le_mul' (hle R p) (Real.toNNReal_le_toNNReal ?_)⟩
    have := (abs_lt.1 ((lp.abs_apply_le_norm hk.1 ⟨R, p⟩).trans_lt h1)).1
    linarith
  have hs' : ∀ R, G.shareScale (scaledShares m hk.2) R ≠ ⊤ := fun R => by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (hs R) (ENNReal.ofReal_ne_top (r := 2))) ?_
    rw [shareScale, shareScale, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have := (abs_lt.1 ((lp.abs_apply_le_norm hk.2 ⟨R, p⟩).trans_lt h2)).2
    linarith
  have he := h5.eq_chargedLfp_of_finite_one_lt_shareScale hfl' hfin hs'
  rw [he] at h5 h6
  exact ⟨h5, fun R => ⟨p3 R, (congrFun he R).symm⟩, fun R p => ⟨p4 _, h6 R p⟩⟩

/-- **At a bounded-charge profile the least fixed point is analytic in the charge and the shares**,
under a charge floor: at every small scaling of the charge and of the shares, share scales above one
included, the least fixed point is a solved charge, `Γ̄·(1 + ψ(h, k))`, and its pricing output is
`P·(1 + ω(h, k))`, with `ψ` and `ω` real-analytic at zero as maps into the bounded families. -/
theorem exists_analyticAt_chargedLfp_of_mem_boundedChargeProfiles (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ) :
    ∃ (ψ : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
        lp (fun _ : V => ℝ) ∞)
      (ω : lp (fun _ : Σ R, G.Production R => ℝ) ∞ × lp (fun _ : Σ R, G.Production R => ℝ) ∞ →
        lp (fun _ : Σ R, G.Production R => ℝ) ∞),
      AnalyticAt ℝ ψ 0 ∧ AnalyticAt ℝ ω 0 ∧ ψ 0 = 0 ∧ ω 0 = 0 ∧
      ∀ᶠ hk in 𝓝 0,
        G.IsSolvedCharge (scaledCharge γ hk.1) (scaledShares m hk.2)
          (G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2)) ∧
        (∀ R, 0 < 1 + ψ hk R ∧ G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2) R =
          G.chargedLfp γ m R * ENNReal.ofReal (1 + ψ hk R)) ∧
        ∀ R p, 0 < 1 + ω hk ⟨R, p⟩ ∧ G.pricingOutput (scaledCharge γ hk.1) (scaledShares m hk.2)
            (G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2)) R p =
          G.pricingOutput γ m (G.chargedLfp γ m) R p * ENNReal.ofReal (1 + ω hk ⟨R, p⟩) := by
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hC := (existsUnique_eq_add_solverJacobian_iff hm.1.1 hx.ne_top).1
    (existsUnique_eq_add_solverJacobian_of_mem_boundedChargeProfiles hfl hm)
  obtain ⟨c, hc, hle⟩ := hfl
  obtain ⟨ψ, ω, hψ, hω, hψ0, hω0, h⟩ := exists_analyticAt_isSolvedCharge
    (fun R p => hc.trans_le (hle R p)) hm.1.1 hx hC
  refine ⟨ψ, ω, hψ, hω, hψ0, hω0, ?_⟩
  have h2 : ∀ᶠ hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
      lp (fun _ : Σ R, G.Production R => ℝ) ∞ in 𝓝 0, ‖hk.1‖ < 1 / 2 := by
    have : Tendsto (fun hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
        lp (fun _ : Σ R, G.Production R => ℝ) ∞ => ‖hk.1‖) (𝓝 0) (𝓝 0) := by
      have := (continuous_fst.norm : Continuous fun hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
        lp (fun _ : Σ R, G.Production R => ℝ) ∞ => ‖hk.1‖).tendsto 0
      rwa [Prod.fst_zero, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h, h2, eventually_norm_lt_one continuousAt_snd rfl,
    eventually_norm_lt_one hψ.continuousAt hψ0] with hk ⟨p1, p2, p3, p4, h5, h6⟩ h1 h2 h3
  set γ' := scaledCharge γ hk.1
  set m' := scaledShares m hk.2
  set d : ℝ≥0∞ := (c : ℝ≥0∞) * ENNReal.ofReal (1 / 2) with hd
  have hd0 : d ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 hc.ne')
    (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hdt : d ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hlow : ∀ R, d / 2 ≤ G.chargedLfp γ' m' R := fun R => by
    rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply, ← inv_inv (d / 2),
      ENNReal.inv_le_inv]
    calc ∑' p, m' R p / G.prodCharge γ' (G.chargedLfp γ' m') p
        ≤ ∑' p, m R p * (2 * d⁻¹) := ENNReal.tsum_le_tsum fun p => by
          rw [div_eq_mul_inv, ← mul_assoc]
          refine mul_le_mul' (mul_le_mul' le_rfl ?_) (ENNReal.inv_le_inv.2 ?_)
          · refine (ENNReal.ofReal_le_ofReal (q := 2) ?_).trans_eq (ENNReal.ofReal_ofNat 2)
            have := (abs_lt.1 ((lp.abs_apply_le_norm hk.2 ⟨R, p⟩).trans_lt h2)).2
            linarith
          · refine le_trans ?_ (le_prodCharge γ' _ p)
            change _ ≤ ((γ R p * Real.toNNReal (1 + hk.1 ⟨R, p⟩) : ℝ≥0) : ℝ≥0∞)
            rw [ENNReal.coe_mul]
            refine mul_le_mul' (by exact_mod_cast hle R p) (ENNReal.ofReal_le_ofReal ?_)
            have := (abs_lt.1 ((lp.abs_apply_le_norm hk.1 ⟨R, p⟩).trans_lt h1)).1
            linarith
      _ = 2 * d⁻¹ := by
          rw [ENNReal.tsum_mul_right]
          exact (congrArg (· * _) (hm.1.2 R)).trans (one_mul _)
      _ = (d / 2)⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt), inv_inv, mul_comm]
  have hd2 : d / 2 ≠ 0 := (ENNReal.half_pos hd0).ne'
  have hd2t : d / 2 ≠ ⊤ := ENNReal.div_ne_top hdt (by norm_num)
  have hlex : G.chargedLfp γ' m' ≤ fun R => G.chargedLfp γ m R * ENNReal.ofReal (1 + ψ hk R) :=
    chargedLfp_le_of_isSupersolution h5.fixed.le
  have hΓ' : G.IsSolvedCharge γ' m' (G.chargedLfp γ' m') :=
    ⟨fun R => (pos_iff_ne_zero.2 hd2).trans_le (hlow R),
      fun R => ne_top_of_le_ne_top (h5.ne_top R) (hlex R), chargedPhiAtShares_chargedLfp _ _⟩
  set M := ⨆ R, G.chargedLfp γ m R
  have he := eq_chargedLfp_of_le_smul
    (isPositiveCharge_scaledCharge (fun R p => hc.trans_le (hle R p)) p1)
    (isUnnormalizedShares_scaledShares hm.1.1 p2) hΓ' h5 (c := M * 2 * (d / 2)⁻¹)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hm.2.ne (by norm_num)) (ENNReal.inv_ne_top.2 hd2))
    fun R => by
      calc G.chargedLfp γ m R * ENNReal.ofReal (1 + ψ hk R) ≤ M * 2 := by
            refine mul_le_mul' (le_iSup (G.chargedLfp γ m) R)
              ((ENNReal.ofReal_le_ofReal (q := 2) ?_).trans_eq (ENNReal.ofReal_ofNat 2))
            have := (abs_lt.1 ((lp.abs_apply_le_norm (ψ hk) R).trans_lt h3)).2
            linarith
        _ = M * 2 * (d / 2)⁻¹ * (d / 2) := by
            rw [mul_assoc (M * 2), ENNReal.inv_mul_cancel hd2 hd2t, mul_one]
        _ ≤ M * 2 * (d / 2)⁻¹ * G.chargedLfp γ' m' R := mul_le_mul' le_rfl (hlow R)
  rw [he] at h6
  exact ⟨hΓ', fun R => ⟨p3 R, (congrFun he R).symm⟩, fun R p => ⟨p4 _, h6 R p⟩⟩

/-- **Analytic at each rule and at each production**: at a bounded-charge profile under a charge
floor, the least fixed point at a rule and the pricing output at a production are real-analytic
functions of the relative changes `h` of the charge and `k` of the shares near zero. -/
theorem analyticAt_chargedLfp_apply_of_mem_boundedChargeProfiles (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ) (R : V) :
    AnalyticAt ℝ (fun hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
        lp (fun _ : Σ R, G.Production R => ℝ) ∞ =>
      (G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2) R).toReal) 0 ∧
    ∀ p, AnalyticAt ℝ (fun hk : lp (fun _ : Σ R, G.Production R => ℝ) ∞ ×
        lp (fun _ : Σ R, G.Production R => ℝ) ∞ =>
      (G.pricingOutput (scaledCharge γ hk.1) (scaledShares m hk.2)
        (G.chargedLfp (scaledCharge γ hk.1) (scaledShares m hk.2)) R p).toReal) 0 := by
  obtain ⟨ψ, ω, hψ, hω, -, -, h⟩ :=
    exists_analyticAt_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  constructor
  · have h1 : AnalyticAt ℝ (fun hk => (G.chargedLfp γ m R).toReal * (1 + ψ hk R)) 0 :=
      analyticAt_const.mul (analyticAt_const.add
        (((lp.evalCLM ℝ (fun _ : V => ℝ) ∞ R).analyticAt _).comp hψ))
    refine h1.congr ?_
    filter_upwards [h] with hk ⟨_, h2, _⟩
    rw [(h2 R).2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h2 R).1.le]
  · intro p
    have h1 : AnalyticAt ℝ (fun hk => (G.pricingOutput γ m (G.chargedLfp γ m) R p).toReal *
        (1 + ω hk ⟨R, p⟩)) 0 :=
      analyticAt_const.mul (analyticAt_const.add
        (((lp.evalCLM ℝ (fun _ : Σ R, G.Production R => ℝ) ∞ ⟨R, p⟩).analyticAt _).comp hω))
    refine h1.congr ?_
    filter_upwards [h] with hk ⟨_, _, h2⟩
    rw [(h2 R p).2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h2 R p).1.le]

end CountableSkeleton

end PricedGrammars
