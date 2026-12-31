/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PricedGrammars.Countable.SolvedChargeAnalytic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.LocallyUniformLimit
import PricedGrammars.Classical.Analysis.PositiveRealPartLimit
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The solved charge is analytic in the charge

On a countable skeleton, scale the charge of every production by `1 + t·η_p`, with `η` bounded over
all productions. At a positive charge with a positive rule floor and unnormalised shares, the least
fixed point at a rule where it is finite is a real-analytic function of `t` near zero, and so is the
pricing output where the least fixed point is finite at every rule. Nothing is asked of the solver
Jacobian, nor of the size of the solved charge over the rules.

## Main definitions

* `CountableSkeleton.complexIterate` — value iteration from zero at complex charges.

## Main results

* `CountableSkeleton.analyticAt_chargedLfp_scaledCharge` — the least fixed point at a rule is
  analytic along every bounded change of the charge.
* `CountableSkeleton.analyticAt_pricingOutput_scaledCharge` — and so is the pricing output.
* `CountableSkeleton.chargedLfp_scaledCharge_le` — a charge at most `c` times larger, `c ≥ 1`, has a
  least fixed point at most `c` times larger.

## Modeling decisions

* The change is one-parameter: `t ↦ γ·(1 + t·η)` at a fixed bounded table `η`.
* The proof runs value iteration at complex charges of positive real part: a weighted harmonic mean
  of numbers of positive real part has positive real part, so the iterates are holomorphic near
  zero with nonnegative real part, and their limit is analytic on the real axis.

## Scope

The shares are held. Analyticity is along each bounded direction; no statement is made about the
least fixed point as a map on the space of bounded changes of the charge.

## Tags

countable skeleton, solved charge, charge, real-analytic, value iteration, pricing output
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {η : (Σ R, G.Production R) → ℝ} {B : ℝ}

/-- **Scaling the charge by at most `c ≥ 1` scales the least fixed point by at most `c`**: if
`1 + h_p ≤ c` at every production, the least fixed point at the charge `γ·(1 + h)` is at most `c`
times that at `γ`. -/
theorem chargedLfp_scaledCharge_le {h : (Σ R, G.Production R) → ℝ} {c : ℝ≥0} (hc : 1 ≤ c)
    (hh : ∀ i, 1 + h i ≤ c) (R : V) :
    G.chargedLfp (scaledCharge γ h) m R ≤ c * G.chargedLfp γ m R := by
  have hs : G.IsSupersolution (scaledCharge γ h) m fun S => (c : ℝ≥0∞) * G.chargedLfp γ m S := by
    intro S
    have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (one_pos.trans_le hc).ne'
    have hle : ∀ p : G.Production S, G.prodCharge (scaledCharge γ h)
        (fun S => (c : ℝ≥0∞) * G.chargedLfp γ m S) p ≤ c * G.prodCharge γ (G.chargedLfp γ m) p := by
      intro p
      rw [prodCharge_eq_tsum, prodCharge_eq_tsum, mul_add, ← ENNReal.tsum_mul_left]
      refine add_le_add ?_ (ENNReal.tsum_le_tsum fun T => (mul_left_comm _ _ _).le)
      rw [← ENNReal.coe_mul]
      refine ENNReal.coe_le_coe.2 ((mul_comm _ _).trans_le (mul_le_mul_left ?_ _))
      exact Real.toNNReal_le_iff_le_coe.2 (hh _)
    rw [chargedPhiAtShares_apply]
    calc (∑' p, m S p / G.prodCharge (scaledCharge γ h)
          (fun S => (c : ℝ≥0∞) * G.chargedLfp γ m S) p)⁻¹
        ≤ ((c : ℝ≥0∞)⁻¹ * ∑' p, m S p / G.prodCharge γ (G.chargedLfp γ m) p)⁻¹ := by
          refine ENNReal.inv_le_inv.2 ?_
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun p => ?_
          calc (c : ℝ≥0∞)⁻¹ * (m S p / G.prodCharge γ (G.chargedLfp γ m) p)
              = m S p / (c * G.prodCharge γ (G.chargedLfp γ m) p) := by
                rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0)
                  (Or.inl ENNReal.coe_ne_top)]
                ring
            _ ≤ _ := ENNReal.div_le_div_left (hle p) _
      _ = c * G.chargedLfp γ m S := by
          rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top))
            (Or.inl (ENNReal.inv_ne_top.mpr hc0)), inv_inv, ← chargedPhiAtShares_apply,
            chargedPhiAtShares_chargedLfp]
  exact chargedLfp_le_of_isSupersolution hs R

/-- **Value iteration from zero at complex charges** `γ(p)·(1 + z·η_p)`. JUNK VALUES: an infinite
share is read as `0`, a series with no sum as `0`, and `0⁻¹` as `0`. -/
def complexIterate (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (η : (Σ R, G.Production R) → ℝ) : ℕ → ℂ → V → ℂ
  | 0, _, _ => 0
  | n + 1, z, R => (∑' p : G.Production R, ((m R p).toReal : ℂ) /
      ((γ R p : ℂ) * (1 + z * η ⟨R, p⟩) +
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℂ) * complexIterate γ m η n z S))⁻¹

/-- The real part of `1 + z·e` is at least one half where `|z| |e| ≤ 1/2`. -/
theorem half_le_re_one_add_mul {z : ℂ} {e : ℝ} (h : ‖z‖ * |e| ≤ 1 / 2) :
    1 / 2 ≤ (1 + z * (e : ℂ)).re := by
  have h1 : |(z * (e : ℂ)).re| ≤ 1 / 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rwa [norm_mul, Complex.norm_real]
  have := (abs_le.1 h1).1
  rw [Complex.add_re, Complex.one_re]
  linarith

/-- One step of value iteration at finite values, read in the real numbers, at a positive charge and
unnormalised shares. -/
theorem toReal_chargedPhiAtShares (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {a : V → ℝ≥0∞} (ha : ∀ S, a S ≠ ⊤) (R : V) :
    G.chargedPhiAtShares γ m a R ≠ ⊤ ∧ (G.chargedPhiAtShares γ m a R).toReal =
      (∑' p : G.Production R, (m R p).toReal / ((γ R p : ℝ) +
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * (a S).toReal))⁻¹ := by
  have hW : ∀ p : G.Production R, (G.prodCharge γ a p).toReal = (γ R p : ℝ) +
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) * (a S).toReal := fun p => by
    have h1 : ∀ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * a S ≠ ⊤ := fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ha S)
    rw [prodCharge, ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 h1),
      ENNReal.toReal_sum h1]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  have hterm : ∀ p : G.Production R, m R p / G.prodCharge γ a p ≠ ⊤ := fun p =>
    ENNReal.div_ne_top (hm R p).2 (prodCharge_ne_zero_of_isPositiveCharge hγ a p)
  constructor
  · rw [chargedPhiAtShares_apply, Ne, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero]
    intro h
    obtain ⟨p⟩ := G.nonempty R
    exact (ENNReal.div_pos (hm R p).1.ne' (prodCharge_ne_top γ ha p)).ne' (h p)
  · rw [chargedPhiAtShares_apply, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq hterm]
    refine congrArg _ (tsum_congr fun p => ?_)
    rw [ENNReal.toReal_div, hW]

theorem mul_abs_le_half (hB : 0 ≤ B) (hη : ∀ i, |η i| ≤ B) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / (2 * (B + 1)))) (i : Σ R, G.Production R) :
    ‖z‖ * |η i| ≤ 1 / 2 := by
  have h1 : ‖z‖ ≤ 1 / (2 * (B + 1)) := (mem_ball_zero_iff.1 hz).le
  calc ‖z‖ * |η i| ≤ 1 / (2 * (B + 1)) * (B + 1) := by
        gcongr
        exact (hη i).trans (by linarith)
    _ = 1 / 2 := by field_simp

/-- **The complex iterates** are holomorphic near zero, have nonnegative real part there, and at
real points are the iterates of the charged operator. Here the charge is positive, the shares are
unnormalised with a positive rule floor, and `η` is bounded over the productions. -/
theorem complexIterate_spec (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (hB : 0 ≤ B) (hη : ∀ i, |η i| ≤ B) (n : ℕ) :
    (∀ R, DifferentiableOn ℂ (fun z => complexIterate γ m η n z R)
      (ball 0 (1 / (2 * (B + 1))))) ∧
    (∀ z ∈ ball (0 : ℂ) (1 / (2 * (B + 1))), ∀ R, 0 ≤ (complexIterate γ m η n z R).re) ∧
    ∀ x : ℝ, |x| < 1 / (2 * (B + 1)) → ∀ R,
      (G.chargedPhiAtShares (scaledCharge γ fun i => x * η i) m)^[n] 0 R ≠ ⊤ ∧
      complexIterate γ m η n x R =
        (((G.chargedPhiAtShares (scaledCharge γ fun i => x * η i) m)^[n] 0 R).toReal : ℂ) := by
  induction n with
  | zero => exact ⟨fun R => differentiableOn_const _, fun z _ R => le_rfl, fun x _ R => by
      simp [complexIterate]⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    set W : ∀ R, G.Production R → ℂ → ℂ := fun R p z => (γ R p : ℂ) * (1 + z * η ⟨R, p⟩) +
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℂ) * complexIterate γ m η n z S with hWd
    have hWre : ∀ z ∈ ball (0 : ℂ) (1 / (2 * (B + 1))), ∀ R (p : G.Production R),
        (γ R p : ℝ) / 2 ≤ (W R p z).re := fun z hz R p => by
      have h1 := half_le_re_one_add_mul (mul_abs_le_half hB hη hz ⟨R, p⟩)
      have h2 : 0 ≤ (∑ S ∈ (G.mult R p).support,
          (G.mult R p S : ℂ) * complexIterate γ m η n z S).re := by
        rw [Complex.re_sum]
        refine Finset.sum_nonneg fun S _ => ?_
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (ih2 z hz S)
      have h3 : ((γ R p : ℂ) * (1 + z * η ⟨R, p⟩)).re = (γ R p : ℝ) * (1 + z * η ⟨R, p⟩).re :=
        Complex.re_ofReal_mul _ _
      rw [hWd]
      dsimp only
      rw [Complex.add_re, h3]
      have h4 : (0 : ℝ) ≤ γ R p := (γ R p).2
      nlinarith
    have hγ0 : ∀ R (p : G.Production R), (0 : ℝ) < γ R p := fun R p => hγ R p
    have hW0 : ∀ z ∈ ball (0 : ℂ) (1 / (2 * (B + 1))), ∀ R (p : G.Production R), W R p z ≠ 0 :=
      fun z hz R p h => by
        have := hWre z hz R p
        rw [h, Complex.zero_re] at this
        linarith [hγ0 R p]
    have hu : ∀ R, Summable fun p : G.Production R => 2 * ((m R p).toReal / (γ R p : ℝ)) :=
      fun R => by
        have := (ENNReal.summable_toReal (hRF R)).mul_left 2
        simpa only [ENNReal.toReal_div, ENNReal.coe_toReal] using this
    have hle : ∀ R (p : G.Production R), ∀ z ∈ ball (0 : ℂ) (1 / (2 * (B + 1))),
        ‖((m R p).toReal : ℂ) / W R p z‖ ≤ 2 * ((m R p).toReal / (γ R p : ℝ)) := fun R p z hz => by
      have h1 : (γ R p : ℝ) / 2 ≤ ‖W R p z‖ :=
        (hWre z hz R p).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      calc (m R p).toReal / ‖W R p z‖ ≤ (m R p).toReal / ((γ R p : ℝ) / 2) := by
            gcongr
            have := hγ0 R p
            positivity
        _ = _ := by field_simp
    have hWd1 : ∀ R (p : G.Production R),
        DifferentiableOn ℂ (W R p) (ball 0 (1 / (2 * (B + 1)))) := fun R p => by
      refine DifferentiableOn.add (by fun_prop) (DifferentiableOn.fun_sum fun S _ => ?_)
      exact (ih1 S).const_mul _
    have hsd : ∀ R, DifferentiableOn ℂ
        (fun z => ∑' p : G.Production R, ((m R p).toReal : ℂ) / W R p z)
        (ball 0 (1 / (2 * (B + 1)))) := fun R =>
      Complex.differentiableOn_tsum_of_summable_norm (hu R)
        (fun p => (differentiableOn_const _).div (hWd1 R p) fun z hz => hW0 z hz R p) isOpen_ball
        (hle R)
    have hsre : ∀ z ∈ ball (0 : ℂ) (1 / (2 * (B + 1))), ∀ R,
        0 < (∑' p : G.Production R, ((m R p).toReal : ℂ) / W R p z).re := fun z hz R => by
      have hs : Summable fun p : G.Production R => ((m R p).toReal : ℂ) / W R p z :=
        Summable.of_norm_bounded (hu R) fun p => hle R p z hz
      have hpos : ∀ p : G.Production R, 0 < (((m R p).toReal : ℂ) / W R p z).re := fun p => by
        rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
        refine mul_pos (ENNReal.toReal_pos (hm R p).1.ne' (hm R p).2)
          (div_pos ?_ (Complex.normSq_pos.2 (hW0 z hz R p)))
        have := hWre z hz R p
        linarith [hγ0 R p]
      rw [Complex.re_tsum hs]
      obtain ⟨p⟩ := G.nonempty R
      exact (Complex.hasSum_re hs.hasSum).summable.tsum_pos (fun p => (hpos p).le) p (hpos p)
    have hsucc : ∀ z R, complexIterate γ m η (n + 1) z R =
        (∑' p : G.Production R, ((m R p).toReal : ℂ) / W R p z)⁻¹ := fun z R => rfl
    refine ⟨fun R => ?_, fun z hz R => ?_, fun x hx R => ?_⟩
    · refine ((hsd R).inv fun z hz h => ?_).congr fun z _ => hsucc z R
      have := hsre z hz R
      rw [h, Complex.zero_re] at this
      exact lt_irrefl _ this
    · rw [hsucc, Complex.inv_re]
      exact div_nonneg (hsre z hz R).le (Complex.normSq_nonneg _)
    · have hxb : (x : ℂ) ∈ ball (0 : ℂ) (1 / (2 * (B + 1))) := by
        rwa [mem_ball_zero_iff, Complex.norm_real]
      have hpx : ∀ i, 0 < 1 + x * η i := fun i => by
        have h := half_le_re_one_add_mul (mul_abs_le_half hB hη hxb i)
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_re] at h
        linarith
      obtain ⟨h1, h2⟩ := toReal_chargedPhiAtShares
        (isPositiveCharge_scaledCharge hγ hpx) hm (fun S => (ih3 x hx S).1) R
      rw [Function.iterate_succ_apply']
      refine ⟨h1, ?_⟩
      rw [hsucc, h2, Complex.ofReal_inv, Complex.ofReal_tsum]
      refine congrArg _ (tsum_congr fun p => ?_)
      rw [hWd, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sum]
      dsimp only
      congr 2
      · rw [scaledCharge, NNReal.coe_mul, Real.coe_toNNReal _ (hpx _).le]
        push_cast
        rfl
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [(ih3 x hx S).2]
        push_cast
        rfl

/-- **The solved charge is analytic in the charge.** At a positive charge `γ` with a positive rule
floor and unnormalised shares, for every table `η` bounded over the productions, at every rule where
the least fixed point is finite, the least fixed point at the charge `γ·(1 + t·η)` is a
real-analytic function of `t` at zero. -/
theorem analyticAt_chargedLfp_scaledCharge (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) (hη : ∀ i, |η i| ≤ B)
    {R : V} (hR : G.chargedLfp γ m R ≠ ⊤) :
    AnalyticAt ℝ (fun t : ℝ => (G.chargedLfp (scaledCharge γ fun i => t * η i) m R).toReal) 0 := by
  obtain ⟨p₀⟩ := G.nonempty R
  have hB : 0 ≤ B := (abs_nonneg _).trans (hη ⟨R, p₀⟩)
  have hspec := complexIterate_spec hγ hm hRF hB hη
  have hr : 0 < 1 / (2 * (B + 1)) := by positivity
  have hzero : (scaledCharge γ fun i => 0 * η i) = γ := by
    funext R p
    simp [scaledCharge]
  refine Complex.analyticAt_of_tendsto_of_re_nonneg (f := fun n z => complexIterate γ m η n z R)
    (M := (G.chargedLfp γ m R).toReal) hr (fun n => (hspec n).1 R)
    (fun n z hz => (hspec n).2.1 z hz R) (fun n => ?_) fun x hx => ?_
  · have h := ((hspec n).2.2 0 (by simpa using hr) R).2
    rw [Complex.ofReal_zero] at h
    rw [h, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, hzero]
    refine ENNReal.toReal_mono hR ?_
    rw [chargedLfp_eq_iSup_iterate hRF, iSup_apply]
    exact le_iSup (fun n => (G.chargedPhiAtShares γ m)^[n] 0 R) n
  · have hxb : (x : ℂ) ∈ ball (0 : ℂ) (1 / (2 * (B + 1))) := by
      rwa [mem_ball_zero_iff, Complex.norm_real]
    have hab : ∀ i, |x * η i| ≤ 1 / 2 := fun i => by
      have := mul_abs_le_half hB hη hxb i
      rwa [Complex.norm_real, Real.norm_eq_abs, ← abs_mul] at this
    have hRF' : G.HasPositiveRuleFloor (scaledCharge γ fun i => x * η i) m := fun S => by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) (hRF S)) ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun p => ?_
      have h2 : (2 : ℝ≥0∞)⁻¹ ≤ ((Real.toNNReal (1 + x * η ⟨S, p⟩) : ℝ≥0) : ℝ≥0∞) := by
        have h3 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        rw [h3]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hab ⟨S, p⟩)).1])
      have h4 : ((γ S p : ℝ≥0∞))  ≠ 0 := ENNReal.coe_ne_zero.2 (hγ S p).ne'
      rw [scaledCharge, ENNReal.coe_mul, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl h4) (Or.inl ENNReal.coe_ne_top)]
      calc m S p * ((γ S p : ℝ≥0∞)⁻¹ * ((Real.toNNReal (1 + x * η ⟨S, p⟩) : ℝ≥0) : ℝ≥0∞)⁻¹)
          ≤ m S p * ((γ S p : ℝ≥0∞)⁻¹ * 2) := by
            gcongr
            exact ENNReal.inv_le_iff_inv_le.1 h2
        _ = _ := by ring
    have hfin : G.chargedLfp (scaledCharge γ fun i => x * η i) m R ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hR)
        (chargedLfp_scaledCharge_le (c := 2) one_le_two (fun i => by
          have := (abs_le.1 (hab i)).2
          push_cast
          linarith) R)
    have h1 := (ENNReal.tendsto_toReal hfin).comp (tendsto_iterate_zero_chargedLfp hRF' R)
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    exact h2.congr fun n => ((hspec n).2.2 x hx R).2.symm

/-- **The pricing output is analytic in the charge**, at a positive charge with a positive rule
floor and unnormalised shares, for every table `η` bounded over the productions, at every production
of every rule when the least fixed point is finite at every rule. -/
theorem analyticAt_pricingOutput_scaledCharge (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) (hη : ∀ i, |η i| ≤ B)
    (hfin : ∀ S, G.chargedLfp γ m S ≠ ⊤) (R : V) (p : G.Production R) :
    AnalyticAt ℝ (fun t : ℝ => (G.pricingOutput (scaledCharge γ fun i => t * η i) m
      (G.chargedLfp (scaledCharge γ fun i => t * η i) m) R p).toReal) 0 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hη ⟨R, p⟩)
  have hr : 0 < 1 / (2 * (B + 1)) := by positivity
  have hΓ := fun S => analyticAt_chargedLfp_scaledCharge hγ hm hRF hη (hfin S)
  have hWa : AnalyticAt ℝ (fun t : ℝ => (γ R p : ℝ) * (1 + t * η ⟨R, p⟩) +
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) *
        (G.chargedLfp (scaledCharge γ fun i => t * η i) m S).toReal) 0 :=
    (analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul analyticAt_const))).add
      (Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.mul (hΓ S))
  have hW0 : (γ R p : ℝ) * (1 + 0 * η ⟨R, p⟩) + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) *
        (G.chargedLfp (scaledCharge γ fun i => 0 * η i) m S).toReal ≠ 0 := by
    have h1 : (0 : ℝ) < γ R p := hγ R p
    have h2 : 0 ≤ ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ) *
        (G.chargedLfp (scaledCharge γ fun i => 0 * η i) m S).toReal :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    rw [zero_mul, add_zero, mul_one]
    exact (add_pos_of_pos_of_nonneg h1 h2).ne'
  refine ((analyticAt_const.mul (hΓ R)).fun_div hWa hW0).congr (f := fun t : ℝ => (m R p).toReal *
    (G.chargedLfp (scaledCharge γ fun i => t * η i) m R).toReal / _) ?_
  filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds hr)]
    with x hx
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) (1 / (2 * (B + 1))) := by
    rwa [mem_ball_zero_iff, Complex.norm_real]
  have hab : ∀ i, |x * η i| ≤ 1 / 2 := fun i => by
    have := mul_abs_le_half hB hη hxb i
    rwa [Complex.norm_real, Real.norm_eq_abs, ← abs_mul] at this
  have hf : ∀ S, G.chargedLfp (scaledCharge γ fun i => x * η i) m S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin S))
      (chargedLfp_scaledCharge_le (c := 2) one_le_two (fun i => by
        have := (abs_le.1 (hab i)).2
        push_cast
        linarith) S)
  have h1 : ∀ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) *
      G.chargedLfp (scaledCharge γ fun i => x * η i) m S ≠ ⊤ := fun S _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hf S)
  rw [pricingOutput_apply, ENNReal.toReal_div, ENNReal.toReal_mul, prodCharge,
    ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 h1), ENNReal.toReal_sum h1]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  rw [scaledCharge, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [(abs_le.1 (hab ⟨R, p⟩)).1])]

end CountableSkeleton

end PricedGrammars
