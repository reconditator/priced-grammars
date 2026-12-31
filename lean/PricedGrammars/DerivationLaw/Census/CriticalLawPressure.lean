/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Charge.CutSkeletonChoice
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.CensusTangentBounds
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Census.PressureFiniteness
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.Pricing.SizeTargetReading

/-!
# The pressure under the size tilt, at a critical law, and at a law conditioned on finishing

The pressure `𝒫(β) = limsup_n n⁻¹ ln S_n(β)` of rows from a start reads the stratum sums
`S_n(β) = Σ_{|τ| = n} P(τ)^β`. Two laws read from given rows, the size tilt and the law conditioned
on finishing, have strata that differ from theirs by a constant times a geometric sequence in the
size; this module reads off their pressures, and that of a critical law.

* **The size tilt.** Where the size transform `Z^x_s = Σ_τ x^{|τ|}·P(τ)` is finite, the size
  tilt is the law `τ ↦ x^{|τ|}·P(τ)/Z^x_s` on the derivations from `s`, so
  `S^{P^{(x)}}_n(β) = (Z^x_s)^{−β}·x^{βn}·S^P_n(β)` and `𝒫_{P^{(x)}}(β) = 𝒫_P(β) + β·ln x`. The
  pressure of the tilt is convex (the tilt is a proper law on every rule the start reaches), so
  adding the linear term leaves the left tangent intercept `h_− = 𝒫(1) − 𝒫′_−(1)` unchanged. The
  size transform is the power series `Σ_n S_n(1)·x^n`, so its radius of convergence `x_P` gives
  `𝒫_P(1) = −ln x_P`.
* **A critical law.** At proper, strictly positive rows every derivation of size `n` has probability
  at most `D·η^n` with `η < 1`: a rule with two or more productions applies each with probability at
  most some `θ < 1`, and the rules with one production form no cycle of forced references on a
  productive skeleton, so they fill at most a bounded multiple of the other nodes. Hence
  `𝒫(β) ≥ 𝒫(1) + c·(1 − β)` for `β ≤ 1`, with `c = −ln η > 0`. At spectral radius one, on a skeleton
  preconditioned at `s`, every derivation finishes and the radius of convergence from `s` is one
  (`CriticalSizeWall`), so `𝒫(1) = 0`, the discovery exponent is one and `h_− ≥ c > 0`.
* **The law conditioned on finishing.** `Q(τ) = q_s·Q_fin(τ)` on every derivation from `s`, so
  `S^Q_n(β) = q_s^β·S^{Q_fin}_n(β)` and every reading of the pressure agrees.

## Main results

* `Skeleton.pressure_one_eq_neg_log_of_sizeWall_eq` — at a finite positive radius of convergence
  `x_P`, `𝒫(1) = −ln x_P`.
* `Skeleton.strataSum_sizeTiltRows`, `Skeleton.pressure_sizeTiltRows` — the strata and the
  pressure of the size tilt, at nonnegative rows where `Z^x_s` is finite and nonzero.
* `Skeleton.pressure_finite_and_convexOn` — at proper strictly positive rows whose strata from `s`
  are nonempty infinitely often the pressure is real and its real reading convex on the line;
  `Skeleton.pressure_eq_bot_of_not_frequently` — otherwise it is `⊥` at every order.
* `Skeleton.leftTangentIntercept_sizeTiltRows` — at strictly positive rows on a productive
  skeleton, the tilt at a finite `Z^x_s` keeps `h_−`.
* `Skeleton.exists_prob_le_mul_pow_nodeCount_of_exists_prob_pos` — at a proper law at which every
  rule has a derivation of positive probability, derivation probabilities decay geometrically in the
  size; `Skeleton.exists_prob_le_mul_pow_nodeCount` — the case of strictly positive rows on a
  productive skeleton; `Skeleton.exists_pos_mul_add_pressure_one_le` — the linear lower bound below
  order one, at proper strictly positive rows on a productive skeleton.
* `Skeleton.pressure_of_realRadius_eq_one` — at a proper strictly positive law with spectral
  radius one on a productive skeleton preconditioned at `s`: `𝒫(1) = 0`, `β* = 1`,
  `𝒫(β) ≥ c·(1 − β)` on `[0, 1]` with `c > 0`, and `h_− > 0`.
* `Skeleton.pressure_and_leftTangentIntercept_sizeTiltRows`,
  `Skeleton.realPressure_one_and_pressure_sizeTiltRows_wall` — the size tilt below and at the radius
  of convergence, at strictly positive rows on a productive skeleton.
* `Skeleton.leftTangentIntercept_pos_of_sizeTransform_wall_ne_top` — at a proper, strictly
  positive, subcritical law on a productive preconditioned skeleton with
  `Z^{x_P}_s < ∞`: `h_− > 0`, and the discovery exponent is at least `h_−/(h_− + r)` where the
  census grows exponentially.
* `Skeleton.strataSum_and_pressure_extinctionDualRows` — at proper rows on a skeleton
  with `q_s > 0`, the strata, pressure, discovery exponent and tangent intercepts of `Q` and
  of its law conditioned on finishing.

## Modeling decisions

* The pressure is the library's `Skeleton.pressure` in `EReal`, its real reading
  `Skeleton.realPressure` (junk `0` at `⊥` and `⊤`); `h_−` is `Skeleton.leftTangentIntercept`, the
  left gap of the real reading at one, with Mathlib's within-set derivative from the left (junk `0`
  where it does not exist). The left derivative is read only where the real pressure is convex on
  the line, so that it exists; where the strata from `s` are eventually empty the pressure is `⊥`
  at every order and the real reading is the junk constant `0`.
* The rows are given: the size tilt (`Skeleton.sizeTiltRows`) and the law conditioned on finishing
  (`Skeleton.extinctionDualRows`) are read as the laws they name; no statement here forms or edits
  a row. Inside the proof of `Skeleton.leftTangentIntercept_sizeTiltRows` an auxiliary proper law
  that agrees with the tilt on the rules where `Z(x)` is finite carries the convexity; it is a
  device of the proof, not an object of any statement.
* Probabilities enter only through derivation probabilities and their stratum sums in `ℝ≥0∞`.

## Scope

* The critical statement asks spectral radius exactly one, properness, strict positivity,
  productivity and preconditioning; the constant `c` is not computed.
* The tilt statements need a positive `x` with `Z^x_s` finite; at a radius of convergence where
  `Z^{x_P}_s = ∞` nothing is claimed here.
* The positivity of `h_−` at a safe law is proved only where `Z^{x_P}_s < ∞`.

## Tags

pressure, size tilt, critical law, tangent intercept, discovery exponent
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw DerivationLaw.GradedCensusStratum

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The pressure at order one -/

/-- **The pressure at order one is minus the logarithm of the radius of convergence**: the size
transform is the power series `Σ_n S_n(1)·x^n`, so its radius of convergence `x_P > 0` reads off
the growth rate of the stratum sums at order one (Cauchy–Hadamard). -/
theorem pressure_one_eq_neg_log_of_sizeWall_eq {P : G.ProdFun} {s : V} {xP : ℝ} (hxP : 0 < xP)
    (hW : G.sizeWall P s = ENNReal.ofReal xP) :
    G.pressure P s 1 = ((-Real.log xP : ℝ) : EReal) := by
  rw [pressure_eq, PathClassPressure.expGrowthSup_eq_log_of_tsum
    (fun n => strataSum_ne_top_of_nonneg P s n zero_le_one) (inv_pos.2 hxP), Real.log_inv]
  · intro z hz hlt
    rw [← BranchingGap.sizeTransform_eq_tsum_strataSum]
    refine sizeTransform_ne_top_of_lt_sizeWall ?_
    rw [hW, ENNReal.ofReal_lt_ofReal_iff hxP]
    rwa [← div_eq_mul_inv, div_lt_one hxP] at hlt
  · intro z hz hlt
    rw [← BranchingGap.sizeTransform_eq_tsum_strataSum]
    refine sizeTransform_eq_top_of_sizeWall_lt ?_
    rw [hW, ENNReal.ofReal_lt_ofReal_iff hz]
    rwa [← div_eq_mul_inv, one_lt_div hxP] at hlt

/-! ### The stratum sums and the pressure of the size tilt -/

/-- **The stratum sums of the size tilt**: at nonnegative rows `P`, a positive `x` and a finite
transform `Z^x_s`, the tilt gives a derivation `τ` of size `n` the probability
`x^n·P(τ)/Z^x_s`, so
`S^{P^{(x)}}_n(β) = (Z^x_s)^{−β}·x^{βn}·S^P_n(β)`. -/
theorem strataSum_sizeTiltRows {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p)
    {x : ℝ} (hx : 0 < x) {s : V} (hZ : BranchingGap.sizeTransform G P x s ≠ ⊤) (n : ℕ)
    (β : ℝ) :
    G.strataSum (G.sizeTiltRows P x) s n β
      = (ENNReal.ofReal ((BranchingGap.sizeTransform G P x s).toReal⁻¹) ^ β *
          (ENNReal.ofReal x ^ β) ^ n) * G.strataSum P s n β := by
  rw [strataSum_eq, strataSum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  split_ifs with hn
  · rw [prob_sizeTiltRows_of_ne_top hP hx τ hZ, hn]
    set Z := (BranchingGap.sizeTransform G P x s).toReal
    have hp := Derivation.prob_nonneg hP τ
    have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    rw [show x ^ n * τ.prob P / Z = Z⁻¹ * (x ^ n * τ.prob P) by ring,
      ENNReal.ofReal_mul hZ0, ENNReal.ofReal_mul (pow_nonneg hx.le n), ENNReal.ofReal_pow hx.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (n : ℝ) β, ENNReal.rpow_mul,
      ENNReal.rpow_natCast]
    ring
  · rw [mul_zero]

/-- **The size tilt adds a linear term to the pressure**: at nonnegative rows, a positive `x`
and a finite, nonzero transform `Z^x_s`, `𝒫_{P^{(x)}}(β) = 𝒫_P(β) + β·ln x` at every real order. -/
theorem pressure_sizeTiltRows {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p)
    {x : ℝ} (hx : 0 < x) {s : V} (hZ : BranchingGap.sizeTransform G P x s ≠ ⊤)
    (hZ0 : BranchingGap.sizeTransform G P x s ≠ 0) (β : ℝ) :
    G.pressure (G.sizeTiltRows P x) s β = G.pressure P s β + ((β * Real.log x : ℝ) : EReal) := by
  have hZpos : 0 < (BranchingGap.sizeTransform G P x s).toReal⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos hZ0 hZ)
  have hC0 : ENNReal.ofReal ((BranchingGap.sizeTransform G P x s).toReal⁻¹) ^ β ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos hZpos]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hZpos β)).ne'
  have hCt : ENNReal.ofReal ((BranchingGap.sizeTransform G P x s).toReal⁻¹) ^ β ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos hZpos]
    exact ENNReal.ofReal_ne_top
  set C := ENNReal.ofReal ((BranchingGap.sizeTransform G P x s).toReal⁻¹) ^ β
  have hz0 : ENNReal.ofReal x ^ β ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx β)).ne'
  have hzt : ENNReal.ofReal x ^ β ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_top
  have hfun : (fun n => G.strataSum (G.sizeTiltRows P x) s n β)
      = fun n => C * (G.strataSum P s n β * (ENNReal.ofReal x ^ β) ^ n) := by
    funext n
    rw [strataSum_sizeTiltRows hP hx hZ n β]
    ring
  rw [pressure_eq, hfun, ExpGrowth.expGrowthSup_const_mul hC0 hCt,
    ExpGrowth.expGrowthSup_mul_pow hz0 hzt, ← pressure_eq, ENNReal.log_rpow,
    ENNReal.log_ofReal_of_pos hx, ← EReal.coe_mul, add_comm]

/-! ### Finiteness and convexity of the pressure -/

/-- **The pressure of a proper strictly positive law is finite and convex** wherever the strata
from `s` are nonempty infinitely often: it is real at every order and its real reading is convex on
the line. -/
theorem pressure_finite_and_convexOn {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {s : V} (hne : ∃ᶠ n in atTop, Nonempty (Stratum G n s)) :
    (∀ β : ℝ, G.pressure Q s β ≠ ⊥ ∧ G.pressure Q s β ≠ ⊤) ∧
      ConvexOn ℝ Set.univ (G.realPressure Q s) := by
  obtain ⟨c, hc0, hc1, hc⟩ := G.exists_pos_le_of_pos hpos
  have hfloor : ∀ (T : V) (p : G.Production T),
      ENNReal.ofReal c ≤ (G.rowsLaw Q hQ).productionLaw T p := fun T p => by
    rw [Skeleton.rowsLaw_productionLaw_apply]
    exact ENNReal.ofReal_le_ofReal (hc T p)
  have hbot : ∀ β : ℝ, gradedPressure (G.rowsLaw Q hQ) β s ≠ ⊥ := fun β =>
    PressureWeightForm.gradedPressure_ne_bot_of_floor _ hfloor hc0 hc1 β hne
  have htop : ∀ β : ℝ, gradedPressure (G.rowsLaw Q hQ) β s ≠ ⊤ := fun β =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (PressureWeightForm.gradedPressure_le_coe _ hfloor hc0 hc1 β s)
  refine ⟨fun β => by rw [pressure_eq_gradedPressure Q hQ]; exact ⟨hbot β, htop β⟩, ?_⟩
  have hconv := PressureWeightForm.convexOn_skeletonPressure_univ (G.rowsLaw Q hQ) hfloor
    (ENNReal.ofReal_pos.2 hc0).ne' hbot htop
  have heq : G.realPressure Q s = PressureFiniteness.skeletonPressure (G.rowsLaw Q hQ) s := by
    funext β
    rw [realPressure_apply, pressure_eq_gradedPressure Q hQ]
    rfl
  rwa [heq]

/-- **Strata that are eventually empty give the pressure `⊥` at every order**, for all rows. -/
theorem pressure_eq_bot_of_not_frequently {s : V}
    (hne : ¬ ∃ᶠ n in atTop, Nonempty (Stratum G n s)) (Q : G.ProdFun) (β : ℝ) :
    G.pressure Q s β = ⊥ := by
  have hev : ∀ᶠ n in atTop, IsEmpty (Stratum G n s) := by
    filter_upwards [not_frequently.1 hne] with n hn
    exact not_nonempty_iff.1 hn
  have hzero : (fun n => G.strataSum Q s n β) =ᶠ[atTop] 0 := by
    filter_upwards [hev] with n hn
    rw [strataSum_eq, Pi.zero_apply]
    exact ENNReal.tsum_eq_zero.2 fun τ => if_neg fun h => hn.false ⟨τ, h⟩
  rw [pressure_eq, ExpGrowth.expGrowthSup_congr hzero, ExpGrowth.expGrowthSup_zero]

/-- **The size tilt keeps the left tangent intercept.** At strictly positive rows on a productive
skeleton, a positive `x` with a finite transform `Z^x_s`: the real pressure of the
tilt is the real pressure of `P` plus `β·ln x`, a linear term, and the pressure of the tilt is
convex (the tilt is a proper law on every rule the start reaches), so `h_−` is the same. -/
theorem leftTangentIntercept_sizeTiltRows (hprod : G.Productive)
    {P : G.ProdFun} (hPpos : G.IsPositiveLaw P) {x : ℝ} (hx : 0 < x) {s : V}
    (hZ : BranchingGap.sizeTransform G P x s ≠ ⊤) :
    G.leftTangentIntercept (G.sizeTiltRows P x) s = G.leftTangentIntercept P s := by
  classical
  have hP : ∀ R (p : G.Production R), 0 ≤ P R p := fun R p => (hPpos R p).le
  have hZ0 : ∀ T, BranchingGap.sizeTransform G P x T ≠ 0 := fun T =>
    (BranchingGap.sizeTransform_pos hprod hPpos hx T).ne'
  have hshift := pressure_sizeTiltRows hP hx hZ (hZ0 s)
  by_cases hfreq : ∃ᶠ n in atTop, Nonempty (Stratum G n s)
  · let D : V → Prop := fun T => BranchingGap.sizeTransform G P x T ≠ ⊤
    have hDcl : ∀ T, D T → ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → D S :=
      fun T hT p S hm => BranchingGap.sizeTransform_ne_top_of_mult hprod hPpos hx p hm hT
    let Q' : G.ProdFun := fun R p => if D R then G.sizeTiltRows P x R p else (G.n R : ℝ)⁻¹
    have htilt : ∀ T, D T → ∀ p : G.Production T, 0 < G.sizeTiltRows P x T p := by
      intro T hT p
      rw [sizeTiltRows_apply]
      refine div_pos (mul_pos (mul_pos (hPpos T p) hx) (Finset.prod_pos fun S _ => ?_))
        (ENNReal.toReal_pos (hZ0 T) hT)
      by_cases hm : G.mult T p S = 0
      · rw [hm, pow_zero]
        exact one_pos
      · exact pow_pos (ENNReal.toReal_pos (hZ0 S) (hDcl T hT p S hm)) _
    have hQ'pos : G.IsPositiveLaw Q' := by
      intro T p
      by_cases hT : D T
      · simp only [Q', if_pos hT]
        exact htilt T hT p
      · simp only [Q', if_neg hT]
        exact inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero T)))
    have hQ' : G.IsProperLaw Q' := by
      refine ⟨fun T p => (hQ'pos T p).le, fun T => ?_⟩
      by_cases hT : D T
      · simp only [Q', if_pos hT]
        exact sum_sizeTiltRows hP hx.le hT (hZ0 T)
      · simp only [Q', if_neg hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (G.n_ne_zero T))
    have hpress : ∀ β, G.pressure (G.sizeTiltRows P x) s β = G.pressure Q' s β := by
      intro β
      rw [pressure_eq, pressure_eq]
      congr 1
      funext n
      rw [strataSum_eq, strataSum_eq]
      refine tsum_congr fun τ => ?_
      rw [prob_congr_of_closed (D := D) (fun T hT p _ S hm => hDcl T hT p S hm)
        (fun T hT p => (if_pos hT).symm) τ hZ]
    obtain ⟨hfin, hconv⟩ := pressure_finite_and_convexOn hQ' hQ'pos hfreq
    have hreal : G.realPressure (G.sizeTiltRows P x) s = G.realPressure Q' s := by
      funext β
      rw [realPressure_apply, realPressure_apply, hpress β]
    have hPreal : G.realPressure P s
        = fun β => G.realPressure (G.sizeTiltRows P x) s β + β * (-Real.log x) := by
      funext β
      have hb := (hfin β).1
      have ht := (hfin β).2
      rw [← hpress β, hshift β] at hb ht
      have hPb : G.pressure P s β ≠ ⊥ := fun h => hb (by rw [h, EReal.bot_add])
      have hPt : G.pressure P s β ≠ ⊤ := fun h => ht (by rw [h, EReal.top_add_coe])
      rw [realPressure_apply, realPressure_apply, hshift β,
        EReal.toReal_add hPt hPb (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
      ring
    rw [leftTangentIntercept_eq, leftTangentIntercept_eq, hPreal,
      ConvexPressure.gapLeft_add_mul (hreal ▸ hconv)]
  · have h1 : G.realPressure (G.sizeTiltRows P x) s = G.realPressure P s := by
      funext β
      rw [realPressure_apply, realPressure_apply, pressure_eq_bot_of_not_frequently hfreq,
        pressure_eq_bot_of_not_frequently hfreq]
    rw [leftTangentIntercept_eq, leftTangentIntercept_eq, h1]

/-! ### Derivation probabilities decay geometrically in the size -/

/-- A finite family of reals bounded by one has a bound `θ ∈ (0, 1)` on its values different
from one. -/
private theorem exists_lt_one_forall_ne_one_le {ι : Type*} [Finite ι] {f : ι → ℝ}
    (hf : ∀ i, f i ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ i, f i ≠ 1 → f i ≤ θ := by
  classical
  have := Fintype.ofFinite ι
  set S := (Finset.univ : Finset ι).filter fun i => f i ≠ 1
  by_cases hS : S.Nonempty
  · obtain ⟨x0, hx0, hmax⟩ := S.exists_max_image f hS
    refine ⟨max (1 / 2) (f x0), by positivity,
      max_lt (by norm_num) ((hf _).lt_of_ne (Finset.mem_filter.1 hx0).2), fun i hi => ?_⟩
    exact le_max_of_le_right (hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  · refine ⟨1 / 2, by norm_num, by norm_num, fun i hi => absurd ?_ hS⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩

/-- **A rule with a derivation of positive probability lies on no cycle of forced references.** At
a proper law it does not reach itself by steps from a rule, through a production of probability
one, to a rule that the production references. -/
private theorem not_transGen_forced_self {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {T : V}
    (τ : G.Derivation T) (hτ : 0 < τ.prob Q) :
    ¬ Relation.TransGen (fun A B => ∃ p : G.Production A, Q A p = 1 ∧ G.mult A p B ≠ 0) T T := by
  classical
  induction τ with
  | @node T p ch ih =>
    intro hT
    obtain ⟨T1, ⟨q, hq1, hq⟩, hrest⟩ := Relation.TransGen.head'_iff.1 hT
    have hchnn : ∀ c : (Σ S : V, Fin (G.mult T p S)), 0 ≤ (ch c.1 c.2).prob Q :=
      fun c => Derivation.prob_nonneg hQ.1 _
    rw [Derivation.prob_node] at hτ
    have hp0 : 0 < Q T p := (hQ.1 T p).lt_of_ne fun h => by simp [← h] at hτ
    have hpq : p = q := by
      by_contra hne
      have hpair : Q T p + Q T q ≤ ∑ r, Q T r := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun r _ _ => hQ.1 T r
      rw [hQ.2 T] at hpair
      linarith
    subst hpq
    have hc : 0 < (ch T1 ⟨0, Nat.pos_of_ne_zero hq⟩).prob Q := by
      refine (hchnn ⟨T1, ⟨0, Nat.pos_of_ne_zero hq⟩⟩).lt_of_ne fun h => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ
        (⟨T1, ⟨0, Nat.pos_of_ne_zero hq⟩⟩ : Σ S : V, Fin (G.mult T p S))) h.symm,
        mul_zero] at hτ
      exact lt_irrefl _ hτ
    exact ih T1 _ hc (Relation.TransGen.tail' hrest ⟨p, hq1, hq⟩)

/-- **Derivation probabilities decay geometrically in the size** at every proper law at which each
rule has a derivation of positive probability: there are `D > 0` and `η ∈ (0, 1)` with
`P(τ) ≤ D·η^{|τ|}` for every derivation from every rule. A production of probability below one has
probability at most some `θ < 1`; a rule that applies one production with certainty applies it in
every derivation of positive probability, so such rules form no cycle of forced references, and the
nodes at them are a bounded multiple of the others. -/
theorem exists_prob_le_mul_pow_nodeCount_of_exists_prob_pos {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hfin : ∀ R, ∃ τ : G.Derivation R, 0 < τ.prob Q) :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ η < 1 ∧
      ∀ (R : V) (τ : G.Derivation R), τ.prob Q ≤ D * η ^ nodeCount τ := by
  classical
  have hle1 : ∀ R (p : G.Production R), Q R p ≤ 1 := fun R p => by
    rw [← hQ.2 R]
    exact Finset.single_le_sum (fun r _ => hQ.1 R r) (Finset.mem_univ p)
  -- a uniform bound `θ < 1` on the probabilities below one
  obtain ⟨θ, hθ0, hθ1, hθ'⟩ := exists_lt_one_forall_ne_one_le
    (f := fun x : (Σ R, G.Production R) => Q x.1 x.2) fun x => hle1 x.1 x.2
  have hθ : ∀ R (p : G.Production R), Q R p ≠ 1 → Q R p ≤ θ := fun R p h => hθ' ⟨R, p⟩ h
  -- the number of children of a production is at most `M`
  set M : ℝ := ∑ x : (Σ R, G.Production R), ∑ S, (G.mult x.1 x.2 S : ℝ) with hMdef
  have hM : ∀ R (p : G.Production R), (∑ S, (G.mult R p S : ℝ)) ≤ M := fun R p => by
    have h := Finset.single_le_sum
      (f := fun x : (Σ R, G.Production R) => ∑ S, (G.mult x.1 x.2 S : ℝ))
      (fun x _ => Finset.sum_nonneg fun S _ => Nat.cast_nonneg _) (Finset.mem_univ ⟨R, p⟩)
    exact h
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
  have hcard : ∀ R (p : G.Production R),
      (Fintype.card (Σ U : V, Fin (G.mult R p U)) : ℝ) ≤ M := fun R p => by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Nat.cast_sum] using hM R p
  -- the exponents
  set e : ℕ → ℝ := fun m => (2 + M) ^ m with hedef
  have he1 : ∀ m, 1 ≤ e m := fun m => one_le_pow₀ (by linarith)
  set K : ℝ := 1 + M * e (Fintype.card V) with hKdef
  have hK : 0 < K := by have := he1 (Fintype.card V); positivity
  set lam : ℝ := θ⁻¹ ^ (1 / K) with hlamdef
  have hθinv : 1 < θ⁻¹ := one_lt_inv₀ hθ0 |>.2 hθ1
  have hlam1 : 1 < lam := Real.one_lt_rpow hθinv (by positivity)
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hlamK : θ * lam ^ K = 1 := by
    rw [hlamdef, ← Real.rpow_mul (by positivity), one_div_mul_cancel hK.ne', Real.rpow_one,
      mul_inv_cancel₀ hθ0.ne']
  -- forced references: a rule, through a production of probability one, to a referenced rule
  let F : V → V → Prop := fun T T' => ∃ p : G.Production T, Q T p = 1 ∧ G.mult T p T' ≠ 0
  have hacyc : ∀ T, ¬ Relation.TransGen F T T := fun T =>
    (hfin T).elim fun τ hτ => not_transGen_forced_self hQ τ hτ
  -- the weighted probability `P(τ)·λ^{|τ|}` is bounded along forced chains
  have key : ∀ (R : V) (τ : G.Derivation R) (U : Finset V),
      (∀ T ∈ U, Relation.TransGen F T R) →
        τ.prob Q * lam ^ nodeCount τ ≤ lam ^ e (Fintype.card V - U.card) := by
    intro R τ
    induction τ with
    | @node R p ch ih =>
      intro U hU
      have hRU : R ∉ U := fun h => hacyc R (hU R h)
      have hprodc : ∀ c : (Σ S : V, Fin (G.mult R p S)), 0 ≤ (ch c.1 c.2).prob Q :=
        fun c => Derivation.prob_nonneg hQ.1 _
      have hsplit : (Derivation.node p ch).prob Q * lam ^ nodeCount (Derivation.node p ch)
          = Q R p * lam * ∏ c : (Σ S : V, Fin (G.mult R p S)),
              ((ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2)) := by
        rw [Derivation.prob_node, nodeCount_node, pow_add, pow_one, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
        ring
      have hmult : ∀ c : (Σ S : V, Fin (G.mult R p S)), G.mult R p c.1 ≠ 0 := fun c =>
        Nat.pos_iff_ne_zero.1 (Fin.pos c.2)
      set k : ℕ := Fintype.card (Σ S : V, Fin (G.mult R p S))
      have hk : (k : ℝ) ≤ M := hcard R p
      have hbound : ∀ (a : ℝ), 0 ≤ a →
          (∀ c : (Σ S : V, Fin (G.mult R p S)),
            (ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2) ≤ lam ^ a) →
          ∏ c : (Σ S : V, Fin (G.mult R p S)),
              ((ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2)) ≤ lam ^ (M * a) := by
        intro a ha hc
        calc ∏ c : (Σ S : V, Fin (G.mult R p S)),
              ((ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2))
            ≤ ∏ _c : (Σ S : V, Fin (G.mult R p S)), lam ^ a :=
              Finset.prod_le_prod (fun c _ => mul_nonneg (hprodc c) (by positivity))
                fun c _ => hc c
          _ = lam ^ ((k : ℝ) * a) := by
              rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul
                hlam0.le, mul_comm]
          _ ≤ lam ^ (M * a) := Real.rpow_le_rpow_of_exponent_le hlam1.le
              (mul_le_mul_of_nonneg_right hk ha)
      rw [hsplit]
      by_cases h1 : Q R p = 1
      · -- a forced rule: its children inherit the chain
        have hcard1 : (insert R U).card = U.card + 1 := Finset.card_insert_of_notMem hRU
        have hle : (insert R U).card ≤ Fintype.card V := Finset.card_le_univ _
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card V - U.card = m + 1 := ⟨Fintype.card V - U.card - 1,
          by omega⟩
        have hchild : ∀ c : (Σ S : V, Fin (G.mult R p S)),
            (ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2) ≤ lam ^ e m := by
          intro c
          have h := ih c.1 c.2 (insert R U) (fun T hT => by
            rcases Finset.mem_insert.1 hT with rfl | hT
            · exact Relation.TransGen.single ⟨p, h1, hmult c⟩
            · exact Relation.TransGen.tail (hU T hT) ⟨p, h1, hmult c⟩)
          rwa [hcard1, show Fintype.card V - (U.card + 1) = m by omega] at h
        have hpr := hbound (e m) (by linarith [he1 m]) hchild
        rw [hm]
        calc Q R p * lam * ∏ c : (Σ S : V, Fin (G.mult R p S)),
              ((ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2))
            ≤ 1 * lam * lam ^ (M * e m) := by
              rw [h1]
              gcongr
          _ = lam ^ (1 + M * e m) := by rw [one_mul, Real.rpow_add hlam0, Real.rpow_one]
          _ ≤ lam ^ e (m + 1) := by
              refine Real.rpow_le_rpow_of_exponent_le hlam1.le ?_
              simp only [hedef, pow_succ]
              nlinarith [he1 m]
      · -- a production of probability below one: the chain restarts
        have hchild : ∀ c : (Σ S : V, Fin (G.mult R p S)),
            (ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2) ≤ lam ^ e (Fintype.card V) := by
          intro c
          have h := ih c.1 c.2 ∅ (fun T hT => absurd hT (Finset.notMem_empty T))
          rwa [Finset.card_empty, Nat.sub_zero] at h
        have hpr := hbound (e (Fintype.card V)) (by linarith [he1 (Fintype.card V)]) hchild
        calc Q R p * lam * ∏ c : (Σ S : V, Fin (G.mult R p S)),
              ((ch c.1 c.2).prob Q * lam ^ nodeCount (ch c.1 c.2))
            ≤ θ * lam * lam ^ (M * e (Fintype.card V)) := by
              gcongr
              · exact Finset.prod_nonneg fun c _ => mul_nonneg (hprodc c) (by positivity)
              · exact hθ R p h1
          _ = θ * lam ^ K := by rw [mul_assoc, ← Real.rpow_one_add' hlam0.le (by positivity)]
          _ = 1 := hlamK
          _ ≤ lam ^ e (Fintype.card V - U.card) :=
              Real.one_le_rpow hlam1.le (by linarith [he1 (Fintype.card V - U.card)])
  refine ⟨lam ^ e (Fintype.card V), lam⁻¹, by positivity, by positivity,
    inv_lt_one_of_one_lt₀ hlam1, fun R τ => ?_⟩
  have h := key R τ ∅ (fun T hT => absurd hT (Finset.notMem_empty T))
  rw [Finset.card_empty, Nat.sub_zero] at h
  have hpow : 0 < lam ^ nodeCount τ := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow]
  exact h

/-- **Derivation probabilities decay geometrically in the size** at proper, strictly positive rows
on a productive skeleton: there are `D > 0` and `η ∈ (0, 1)` with `P(τ) ≤ D·η^{|τ|}` for every
derivation from every rule. On such a skeleton every rule has a derivation, and it has
positive probability at positive rows, so this is
`Skeleton.exists_prob_le_mul_pow_nodeCount_of_exists_prob_pos`. -/
theorem exists_prob_le_mul_pow_nodeCount (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ η < 1 ∧
      ∀ (R : V) (τ : G.Derivation R), τ.prob Q ≤ D * η ^ nodeCount τ := by
  refine exists_prob_le_mul_pow_nodeCount_of_exists_prob_pos hQ fun R => ?_
  obtain ⟨τ⟩ : Nonempty (G.Derivation R) := by
    induction hprod R with
    | @step R p _ ih => exact ⟨.node p fun S i => (ih S (Fin.pos i).ne').some⟩
  exact ⟨τ, RootConditioning.prob_pos hpos τ⟩

/-! ### A lower bound on the pressure below order one -/

/-- **Below order one the pressure rises at least linearly**: at proper, strictly positive rows on
a productive skeleton there is `c > 0` with `𝒫(β) ≥ 𝒫(1) + c·(1 − β)` at every order `β ≤ 1`,
since every derivation of size `n` has probability at most `D·η^n` with `η < 1`. -/
theorem exists_pos_mul_add_pressure_one_le (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) (s : V) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, β ≤ 1 →
      ((c * (1 - β) : ℝ) : EReal) + G.pressure Q s 1 ≤ G.pressure Q s β := by
  obtain ⟨D, η, hD, hη0, hη1, hdecay⟩ := exists_prob_le_mul_pow_nodeCount hprod hQ hpos
  refine ⟨-Real.log η, neg_pos.2 (Real.log_neg hη0 hη1), fun β hβ => ?_⟩
  have hDb : 0 < D ^ (β - 1) := Real.rpow_pos_of_pos hD _
  have hηb : 0 < η ^ (β - 1) := Real.rpow_pos_of_pos hη0 _
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (D ^ (β - 1)) * (G.strataSum Q s n 1 * ENNReal.ofReal (η ^ (β - 1)) ^ n)
        ≤ G.strataSum Q s n β := by
    intro n
    rw [strataSum_eq, strataSum_eq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs with hn
    · have hp : 0 < τ.prob Q :=
        Derivation.prob_pos_of_useCount fun T p _ => hpos T p
      rw [ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_pow hηb.le,
        ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hDb.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : τ.prob Q ≤ D * η ^ n := hn ▸ hdecay s τ
      have hpow : (D * η ^ n) ^ (β - 1) ≤ τ.prob Q ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hp hle (by linarith)
      rw [Real.mul_rpow hD.le (pow_nonneg hη0.le n), ← Real.rpow_natCast,
        ← Real.rpow_mul hη0.le, mul_comm (n : ℝ) (β - 1), Real.rpow_mul hη0.le,
        Real.rpow_natCast] at hpow
      calc D ^ (β - 1) * (τ.prob Q * (η ^ (β - 1)) ^ n)
          = τ.prob Q * (D ^ (β - 1) * (η ^ (β - 1)) ^ n) := by ring
        _ ≤ τ.prob Q * τ.prob Q ^ (β - 1) := mul_le_mul_of_nonneg_left hpow hp.le
        _ = τ.prob Q ^ β := by
            conv_rhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hp, Real.rpow_one]
    · simp
  have hC0 : ENNReal.ofReal (D ^ (β - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hDb).ne'
  have hz0 : ENNReal.ofReal (η ^ (β - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hηb).ne'
  calc ((-Real.log η * (1 - β) : ℝ) : EReal) + G.pressure Q s 1
      = ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal (D ^ (β - 1)) *
          (G.strataSum Q s n 1 * ENNReal.ofReal (η ^ (β - 1)) ^ n)) := by
        rw [ExpGrowth.expGrowthSup_const_mul hC0 ENNReal.ofReal_ne_top,
          ExpGrowth.expGrowthSup_mul_pow hz0 ENNReal.ofReal_ne_top, ← pressure_eq,
          ENNReal.log_ofReal_of_pos hηb, Real.log_rpow hη0]
        congr 2
        ring
    _ ≤ G.pressure Q s β := ExpGrowth.expGrowthSup_monotone hterm

/-! ### The pressure of a critical law -/

/-- **The pressure of a critical law.** At proper, strictly positive rows whose mean matrix has
spectral radius exactly one, on a productive skeleton preconditioned at `s`:
`𝒫(1) = 0` (every derivation finishes and the radius of convergence of the size transform is one),
the discovery exponent is one, the pressure is at least a positive multiple of `1 − β` on `[0, 1]`,
and the left tangent intercept `h_−` is positive. -/
theorem pressure_of_realRadius_eq_one [DecidableEq V] (hprod : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius = 1) :
    G.pressure Q s 1 = 0 ∧ G.discoveryExponent Q s = 1 ∧
      (∃ c : ℝ, 0 < c ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1, ((c * (1 - β) : ℝ) : EReal) ≤ G.pressure Q s β) ∧
      0 < G.leftTangentIntercept Q s := by
  have hW := sizeWall_eq_one_of_realRadius_eq_one hprod hpre hQ hpos hρ
  have h1 : G.pressure Q s 1 = 0 := by
    rw [pressure_one_eq_neg_log_of_sizeWall_eq one_pos (by rw [hW, ENNReal.ofReal_one]),
      Real.log_one, neg_zero, EReal.coe_zero]
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_add_pressure_one_le hprod hQ hpos s
  have hlow' : ∀ β, β ≤ 1 → ((c * (1 - β) : ℝ) : EReal) ≤ G.pressure Q s β := fun β hβ => by
    simpa [h1] using hlow β hβ
  have hpos0 : ∀ β, β < 1 → 0 < G.pressure Q s β := fun β hβ =>
    lt_of_lt_of_le (EReal.coe_pos.2 (mul_pos hc (by linarith))) (hlow' β hβ.le)
  refine ⟨h1, ?_, ⟨c, hc, fun β hβ => hlow' β hβ.2⟩, ?_⟩
  · have hone : G.poweredSum Q 1 s ≠ ⊤ := by
      rw [CensusPressure.poweredSum_eq_tsum_strataSum]
      have h := sizeTransform_one_eq_one_of_realRadius_le_one hprod hQ hpos hρ.le s
      rw [BranchingGap.sizeTransform_eq_tsum_strataSum] at h
      simp only [ENNReal.ofReal_one, one_pow, one_mul] at h
      rw [h]
      exact ENNReal.one_ne_top
    rw [discoveryExponent_eq]
    refine IsLeast.csInf_eq ⟨⟨zero_le_one, hone⟩, fun β hβ => ?_⟩
    by_contra hlt
    exact hβ.2 (poweredSum_eq_top_of_zero_lt_pressure (hpos0 β (not_le.1 hlt)))
  · have hfreq : ∃ᶠ n in atTop, Nonempty (Stratum G n s) := by
      refine PressureFiniteness.frequently_nonempty_stratum (G.rowsLaw Q hQ) ?_
      rw [← pressure_eq_gradedPressure Q hQ]
      exact hpos0 0 one_pos
    obtain ⟨hfin, hconv⟩ := pressure_finite_and_convexOn hQ hpos hfreq
    have hf1 : G.realPressure Q s 1 = 0 := by
      rw [realPressure_apply, h1, EReal.toReal_zero]
    have hfβ : ∀ β, β ≤ 1 → c * (1 - β) ≤ G.realPressure Q s β := fun β hβ => by
      have h := hlow' β hβ
      rw [← EReal.coe_toReal (hfin β).2 (hfin β).1] at h
      exact EReal.coe_le_coe_iff.1 h
    have hd := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior (x := 1) (by simp)
    have hslope : derivWithin (G.realPressure Q s) (Set.Iio 1) 1 ≤ -c := by
      have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd
      rw [Set.sdiff_singleton_eq_self (fun h => lt_irrefl _ (Set.mem_Iio.1 h))] at ht
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
      rw [slope_def_field, hf1, sub_zero, div_le_iff_of_neg (by linarith [hβ.2])]
      have := hfβ β hβ.2.le
      linarith
    rw [leftTangentIntercept_eq, ConvexPressure.gapLeft, ConvexPressure.leftDeriv, hf1]
    linarith

/-! ### The size tilt at and below the radius of convergence -/

/-- **The size tilt adds a linear term and keeps `h_−`.** At strictly positive rows on a
productive skeleton and a positive `x` below the radius of convergence `x_P` from `s`,
or at `x_P` where `Z^{x_P}_s < ∞`: `𝒫_{P^{(x)}}(β) = 𝒫_P(β) + β·ln x` at every order, and the left
tangent intercepts of `P` and of its tilt agree. -/
theorem pressure_and_leftTangentIntercept_sizeTiltRows (hprod : G.Productive)
    (s : V) {P : G.ProdFun} (hPpos : G.IsPositiveLaw P) {x : ℝ} (hx : 0 < x)
    (hxP : ENNReal.ofReal x < G.sizeWall P s ∨
      (ENNReal.ofReal x = G.sizeWall P s ∧ BranchingGap.sizeTransform G P x s ≠ ⊤)) :
    (∀ β : ℝ,
      G.pressure (G.sizeTiltRows P x) s β = G.pressure P s β + ((β * Real.log x : ℝ) : EReal)) ∧
      G.leftTangentIntercept (G.sizeTiltRows P x) s = G.leftTangentIntercept P s := by
  have hZ : BranchingGap.sizeTransform G P x s ≠ ⊤ :=
    hxP.elim sizeTransform_ne_top_of_lt_sizeWall And.right
  exact ⟨pressure_sizeTiltRows (fun R p => (hPpos R p).le) hx hZ
    (BranchingGap.sizeTransform_pos hprod hPpos hx s).ne',
    leftTangentIntercept_sizeTiltRows hprod hPpos hx hZ⟩

/-- **The tilt at the radius of convergence.** At strictly positive rows on a productive skeleton,
with the radius of convergence of the size transform from `s` at a real `x_P` and
`Z^{x_P}_s < ∞`: `𝒫_P(1) = −ln x_P`, and the tilt at `x_P` has pressure `𝒫_P(β) − β·𝒫_P(1)`. -/
theorem realPressure_one_and_pressure_sizeTiltRows_wall (hprod : G.Productive)
    (s : V) {P : G.ProdFun} (hPpos : G.IsPositiveLaw P) {xP : ℝ}
    (hW : G.sizeWall P s = ENNReal.ofReal xP)
    (hZ : BranchingGap.sizeTransform G P xP s ≠ ⊤) :
    G.realPressure P s 1 = -Real.log xP ∧
      ∀ β : ℝ, G.pressure (G.sizeTiltRows P xP) s β =
        G.pressure P s β - ((β * G.realPressure P s 1 : ℝ) : EReal) := by
  have hP : ∀ R (p : G.Production R), 0 ≤ P R p := fun R p => (hPpos R p).le
  have hxP : 0 < xP := by
    have h := sizeWall_pos hP s
    rw [hW] at h
    exact ENNReal.ofReal_pos.1 h
  have h1 : G.realPressure P s 1 = -Real.log xP := by
    rw [realPressure_apply, pressure_one_eq_neg_log_of_sizeWall_eq hxP hW, EReal.toReal_coe]
  refine ⟨h1, fun β => ?_⟩
  rw [(pressure_and_leftTangentIntercept_sizeTiltRows hprod s hPpos hxP
    (Or.inr ⟨hW.symm, hZ⟩)).1 β, h1, sub_eq_add_neg, ← EReal.coe_neg]
  congr 2
  ring

/-- **A finite transform at the radius of convergence makes `h_−` positive.** At proper, strictly
positive, subcritical rows on a productive skeleton preconditioned at `s`, with the
radius of convergence at a real `x_P` and `Z^{x_P}_s < ∞`: the tilt at `x_P` is a strictly positive
critical law, whose `h_−` is positive and equal to that of `P`; and where the census grows
exponentially the discovery exponent is at least `h_−/(h_− + r)` with `r = −𝒫(1)`. -/
theorem leftTangentIntercept_pos_of_sizeTransform_wall_ne_top [DecidableEq V]
    (hprod : G.Productive) {s : V} (hpre : G.IsPreconditioned s)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {xP : ℝ} (hW : G.sizeWall P s = ENNReal.ofReal xP)
    (hZ : BranchingGap.sizeTransform G P xP s ≠ ⊤) :
    0 < G.leftTangentIntercept P s ∧
      (0 < G.censusGrowth P s →
        G.leftTangentIntercept P s / (G.leftTangentIntercept P s + -G.realPressure P s 1) ≤
          G.discoveryExponent P s) := by
  have hxP : 0 < xP := by
    have h := one_le_sizeWall hPp hPsub s
    rw [hW] at h
    exact zero_lt_one.trans_le (ENNReal.one_le_ofReal.1 h)
  have hZall := sizeTransform_ne_top_of_start hprod hpre hPpos hxP hZ
  have hZ0 : ∀ R, BranchingGap.sizeTransform G P xP R ≠ 0 := fun R =>
    (BranchingGap.sizeTransform_pos hprod hPpos hxP R).ne'
  obtain ⟨hTp, hTρ⟩ :=
    spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq hprod hpre hPpos hxP hW hZ
  have hTpos := isPositiveLaw_sizeTiltRows hPpos hxP hZall hZ0
  have hTr : (G.meanMatrix (G.sizeTiltRows P xP)).realRadius = 1 := by
    rw [Matrix.realRadius, hTρ, ENNReal.toReal_one]
  have hT := (pressure_of_realRadius_eq_one hprod hpre hTp hTpos hTr).2.2.2
  have hpos : 0 < G.leftTangentIntercept P s := by
    rwa [leftTangentIntercept_sizeTiltRows hprod hPpos hxP hZ] at hT
  refine ⟨hpos, fun hb => ?_⟩
  have : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  exact le_discoveryExponent_of_leftTangentIntercept_nonneg
    (isDrawnRows_of_laws hPp hPpos hPsub) hb hpos.le

/-! ### A law and its law conditioned on finishing -/

/-- **A law and its law conditioned on finishing have the same pressure.** At proper rows `Q` on
a skeleton with a positive finishing probability `q_s` from `s`, every derivation has
`Q(τ) = q_s·Q_fin(τ)`, so `S^Q_n(β) = q_s^β·S^{Q_fin}_n(β)` at every size and order; the constant
factor leaves the pressure, the discovery exponent, the tangent intercepts and `h_−` unchanged. -/
theorem strataSum_and_pressure_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq : 0 < G.extinctionVector Q s) :
    (∀ (n : ℕ) (β : ℝ), G.strataSum Q s n β =
      ENNReal.ofReal (G.extinctionVector Q s) ^ β *
        G.strataSum (G.extinctionDualRows Q) s n β) ∧
    (∀ β : ℝ, G.pressure Q s β = G.pressure (G.extinctionDualRows Q) s β) ∧
    G.discoveryExponent Q s = G.discoveryExponent (G.extinctionDualRows Q) s ∧
    (∀ β : ℝ, G.tangentIntercept Q s β = G.tangentIntercept (G.extinctionDualRows Q) s β) ∧
    G.leftTangentIntercept Q s = G.leftTangentIntercept (G.extinctionDualRows Q) s := by
  set q := G.extinctionVector Q s
  have hstrata : ∀ (n : ℕ) (β : ℝ), G.strataSum Q s n β =
      ENNReal.ofReal q ^ β * G.strataSum (G.extinctionDualRows Q) s n β := by
    intro n β
    rw [strataSum_eq, strataSum_eq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    split_ifs
    · rw [show τ.prob Q = q * τ.prob (G.extinctionDualRows Q) by
          rw [prob_extinctionDualRows hQ τ, mul_div_cancel₀ _ hq.ne'],
        ENNReal.ofReal_mul hq.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    · rw [mul_zero]
  have hc0 : ∀ β : ℝ, ENNReal.ofReal q ^ β ≠ 0 := fun β => by
    rw [ENNReal.ofReal_rpow_of_pos hq]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hq β)).ne'
  have hct : ∀ β : ℝ, ENNReal.ofReal q ^ β ≠ ⊤ := fun β => by
    rw [ENNReal.ofReal_rpow_of_pos hq]
    exact ENNReal.ofReal_ne_top
  have hpress : ∀ β : ℝ, G.pressure Q s β = G.pressure (G.extinctionDualRows Q) s β := by
    intro β
    rw [pressure_eq, pressure_eq, show (fun n => G.strataSum Q s n β) = fun n =>
      ENNReal.ofReal q ^ β * G.strataSum (G.extinctionDualRows Q) s n β from
        funext fun n => hstrata n β]
    exact ExpGrowth.expGrowthSup_const_mul (hc0 β) (hct β)
  have hreal : G.realPressure Q s = G.realPressure (G.extinctionDualRows Q) s := by
    funext β
    rw [realPressure_apply, realPressure_apply, hpress β]
  refine ⟨hstrata, hpress, ?_, fun β => by rw [tangentIntercept_eq, tangentIntercept_eq, hreal],
    by rw [leftTangentIntercept_eq, leftTangentIntercept_eq, hreal]⟩
  rw [discoveryExponent_eq, discoveryExponent_eq]
  congr 1
  ext β
  simp only [Set.mem_ofPred_eq, CensusPressure.poweredSum_eq_tsum_strataSum, hstrata,
    ENNReal.tsum_mul_left, ne_eq, ENNReal.mul_eq_top, hc0 β, hct β, false_and, true_and,
    or_false, not_false_eq_true]

end Skeleton

end PricedGrammars
