/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.Census.CensusShapeTheory
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw

/-!
# The order-one gap of the flat family is the census growth

At a parameter `x` strictly between `0` and the singular point of the counting series, the flat
law `sizeTiltRows unitCharge x` gives every derivation of size `n` from `s` the likelihood
`x^n / C_s(x)`. Its stratum sum at order `β` is therefore the census `d_n` times
`(x^n/C_s(x))^β`, and its pressure is `𝒫(β) = b + β ln x`, with `b` the census growth. The
asymptotic slope is `ln x`, and the order-one gap `𝒫(1) − b_∞` is the census growth `b`: positive
exactly when a cyclic component that is not rigid is reachable from `s`.

## Main results

* `Skeleton.pressure_sizeTiltRows_unitCharge` — the pressure of the flat law at `x` is
  `β ln x + b`.
* `Skeleton.orderOneGap_sizeTiltRows_unitCharge_eq_censusGrowth`,
  `Skeleton.orderOneGap_sizeTiltRows_unitCharge_pos_iff` — with a cyclic component reachable,
  the order-one gap of the flat law equals the census growth; the gap is positive iff a non-rigid
  cyclic component is reachable (the flat law is proper, strictly positive and subcritical by
  `Skeleton.sizeTiltRows_unitCharge_safe_of_lt_sizeWall`).

## Modeling decisions

* **The flat law is named by its rows** `G.sizeTiltRows G.unitCharge x`, the pricing output the
  size tilt describes.
* **Comparison in `EReal`.** The census growth is an `EReal`; the gap, a real number, is compared
  with it through the coercion. With no cyclic component reachable the census growth is `⊥` and
  the gap reads its junk value `0`; the equality is stated only with a cyclic component
  reachable, the positivity criterion in every case.
* **Admissible grammar**: productive, preconditioned at `s`; `0 < x` and
  `ofReal x` strictly below the singular point `G.sizeWall G.unitCharge s`.

## Scope

Only the flat family at the unit charge; no other base is treated here.

## Tags

flat law, size tilt, pressure, census growth, order-one gap
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The pressure of the flat law** from `s`, at `x` below the singular point, is `β ln x` plus the
census growth, at every real order `β`. Here the flat law is the size tilt of the unit charge, `G`
is productive and preconditioned at `s`, and `x > 0`. -/
theorem pressure_sizeTiltRows_unitCharge (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) (β : ℝ) :
    G.pressure (G.sizeTiltRows G.unitCharge x) s β =
      ((β * Real.log x : ℝ) : EReal) + G.censusGrowth (G.sizeTiltRows G.unitCharge x) s := by
  set Q := G.sizeTiltRows G.unitCharge x
  have hT : ∀ R, BranchingGap.sizeTransform G G.unitCharge x R ≠ ⊤ :=
    sizeTransform_unitCharge_ne_top_of_start hG hpre hx
      (sizeTransform_ne_top_of_lt_sizeWall hxw)
  have hT0 := sizeTransform_unitCharge_ne_zero hG hx
  set C := (BranchingGap.sizeTransform G G.unitCharge x s).toReal
  have hC : 0 < C := ENNReal.toReal_pos (hT0 s) (hT s)
  set z : ℝ≥0∞ := ENNReal.ofReal (x ^ β)
  set c : ℝ≥0∞ := ENNReal.ofReal ((C ^ β)⁻¹)
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hCβ : 0 < (C ^ β)⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hC β)
  have hstrata : ∀ n : ℕ, G.strataSum Q s n β = (G.strataSum Q s n 0 * c) * z ^ n := by
    intro n
    have hreal : (x ^ n / C) ^ β = (C ^ β)⁻¹ * (x ^ β) ^ n := by
      rw [Real.div_rpow (by positivity) hC.le, div_eq_inv_mul, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, mul_comm (n : ℝ) β]
    have hval : ENNReal.ofReal (x ^ n / C) ^ β = c * z ^ n := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), hreal, ENNReal.ofReal_mul hCβ.le,
        ENNReal.ofReal_pow hxβ.le]
    rw [strataSum_eq, strataSum_eq, mul_assoc, ← hval, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    split_ifs with h
    · rw [prob_sizeTiltRows_unitCharge hT hT0 τ, h, ENNReal.rpow_zero, one_mul]
    · rw [zero_mul]
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hCβ
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hconst : ExpGrowth.expGrowthSup (fun n => G.strataSum Q s n 0 * c) =
      ExpGrowth.expGrowthSup (fun n => G.strataSum Q s n 0) := by
    refine le_antisymm (ExpGrowth.expGrowthSup_le_of_eventually_le hcT
      (Eventually.of_forall fun n => by rw [mul_comm])) ?_
    exact ExpGrowth.expGrowthSup_of_eventually_ge hc0
      (Eventually.of_forall fun n => by rw [mul_comm])
  rw [pressure_eq, funext hstrata, ExpGrowth.expGrowthSup_mul_pow
    (ENNReal.ofReal_ne_zero_iff.2 hxβ) ENNReal.ofReal_ne_top, hconst,
    ENNReal.log_ofReal_of_pos hxβ, Real.log_rpow hx, censusGrowth_eq, pressure_eq]

/-- **The flat family: its order-one gap is the census growth.** Here the flat law is the size tilt
of the unit charge. On a productive grammar, preconditioned at `s`, at `0 < x` below the singular
point, with a cyclic component reachable from `s`: the order-one gap of the flat law at `x` equals
its census growth (in `EReal`). -/
theorem orderOneGap_sizeTiltRows_unitCharge_eq_censusGrowth (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (hcyc : ¬ IsAcyclicBelow G s) :
    (G.orderOneGap (G.sizeTiltRows G.unitCharge x) s : EReal) =
      G.censusGrowth (G.sizeTiltRows G.unitCharge x) s := by
  obtain ⟨hPp, hPpos, hPsub, -⟩ := sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw
  set Q := G.sizeTiltRows G.unitCharge x
  have : Nonempty ((R : V) × G.Production R) := by
    have hcard : 0 < Fintype.card (G.Production s) := Nat.pos_of_ne_zero (G.n_ne_zero s)
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s, p⟩⟩
  have hQ := isDrawnRows_of_laws hPp hPpos hPsub
  have hbot : G.censusGrowth Q s ≠ ⊥ := pressure_ne_bot_of_not_isAcyclicBelow hQ hcyc 0
  have htop : G.censusGrowth Q s ≠ ⊤ := pressure_ne_top_of_isDrawnRows hQ s 0
  set c := (G.censusGrowth Q s).toReal
  have hc : G.censusGrowth Q s = (c : EReal) := (EReal.coe_toReal htop hbot).symm
  have hreal : ∀ β, G.realPressure Q s β = β * Real.log x + c := by
    intro β
    rw [realPressure_apply, pressure_sizeTiltRows_unitCharge hG hpre hx hxw, hc,
      ← EReal.coe_add, EReal.toReal_coe]
  have hlim : Tendsto (fun β => G.realPressure Q s β / β) atTop (𝓝 (Real.log x)) := by
    have h1 : Tendsto (fun β : ℝ => Real.log x + c * β⁻¹) atTop (𝓝 (Real.log x + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    rw [hreal]
    field_simp
  have hslope : G.asymptoticSlope Q s = Real.log x := by
    rw [asymptoticSlope_eq, hlim.limUnder_eq]
  rw [orderOneGap_eq, hslope, hreal, hc]
  congr 1
  ring

/-- **The flat family: when its order-one gap is positive.** Here the flat law is the size tilt of
the unit charge. On a productive grammar, preconditioned at `s`, at `0 < x` below the singular
point: the order-one gap of the flat law at `x` is positive iff a cyclic component that is not rigid
is reachable from `s`. -/
theorem orderOneGap_sizeTiltRows_unitCharge_pos_iff (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) :
    0 < G.orderOneGap (G.sizeTiltRows G.unitCharge x) s ↔
      ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C := by
  obtain ⟨hPp, hPpos, hPsub, -⟩ := sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw
  set Q := G.sizeTiltRows G.unitCharge x
  have : Nonempty ((R : V) × G.Production R) := by
    have hcard : 0 < Fintype.card (G.Production s) := Nat.pos_of_ne_zero (G.n_ne_zero s)
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s, p⟩⟩
  have hQ := isDrawnRows_of_laws hPp hPpos hPsub
  have hcyc_eq : ¬ IsAcyclicBelow G s →
      (G.orderOneGap Q s : EReal) = G.censusGrowth Q s :=
    orderOneGap_sizeTiltRows_unitCharge_eq_censusGrowth hG hpre hx hxw
  rw [← CensusShapeTheory.zero_lt_censusGrowth_iff hG Q s]
  by_cases hcyc : IsAcyclicBelow G s
  · have hbot : G.censusGrowth Q s = ⊥ :=
      pressure_eq_bot_of_isAcyclicBelow hPpos ((absorbing_iff_productive G).2 hG) hcyc 0
    have hzero : G.orderOneGap Q s = 0 := by
      have hr : ∀ β, G.realPressure Q s β = 0 := fun β => by
        rw [realPressure_apply,
          pressure_eq_bot_of_isAcyclicBelow hPpos ((absorbing_iff_productive G).2 hG) hcyc β]
        rfl
      have hslope : G.asymptoticSlope Q s = 0 := by
        rw [asymptoticSlope_eq]
        simp only [hr, zero_div]
        exact tendsto_const_nhds.limUnder_eq
      rw [orderOneGap_eq, hr, hslope, sub_zero]
    rw [hzero, hbot]
    simp
  · rw [← hcyc_eq hcyc]
    exact EReal.coe_pos.symm

end Skeleton

end PricedGrammars
