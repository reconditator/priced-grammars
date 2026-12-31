/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.DualWeights
import PricedGrammars.DerivationLaw.Moments.VarianceReal

/-!
# A positive chance of never dying out

`PricedGrammars.DerivationLaw.BranchingProcess.Extinction` proves one half of the
extinction dichotomy:
when the expected generation-`n` population dies away, the complete derivations carry total
probability one. This module proves the other half for an arbitrary offspring law `L` — **the
extinction mass `mass L R` is strictly below one as soon as the real mean matrix expands some
nonnegative direction seen from `R`**.

## Main results

* `productionLaw_eq_ofReal`, `mass_le_of_massAt_le` — the `ℝ≥0∞` production probability is the
  image of the real one; a bound on every height truncation `massAt L n R` bounds `mass L R`.
* `mass_lt_one_of_mulVec_ge` — **the certificate**: for `v ≥ 0`, `r > 1` and
  `r · v ≤ M ·ᵥ v` pointwise, with `M = meanMatrix (prodProb L)`, `mass L R₀ < 1` at every
  `R₀` with `v R₀ > 0`.
* `sum_prodProb_mul_prod_le` — at every rule `𝟙 − ε·v` is a supersolution of the offspring
  polynomial when `v ≥ 0`, `r · v ≤ M ·ᵥ v`, and `ε > 0` keeps `ε·v ≤ 1` and meets the quadratic
  budget against `r − 1`.

The product bound it reads — for a finite family in `[0,1]`,
`Π (1 − aᵢ) ≤ 1 − Σ aᵢ + (Σ aᵢ)²/2` (`Finset.prod_one_sub_le`), and its height-product form for
`v ≥ 0`, `t ≥ 0` and `t·v ≤ 1` (`Finset.prod_pow_one_sub_le`) — is proved in
`PricedGrammars.Classical.Order.MonomialBounds`.

## Modeling decisions

* The law is a `ProperLaw` (a probability distribution on the productions of each rule), with no
  subcriticality or positivity assumption. `M` is its real mean matrix `meanMatrix (prodProb L)`;
  `mass L R` is the `ℝ≥0∞` total probability of the complete derivations from `R` (the extinction
  probability), and `massReal` its real value.
* The statement is a certificate, not a spectral hypothesis. Nothing beyond `v ≥ 0`, `r > 1`
  and the expansion inequality is assumed: no irreducibility, no connectivity, no positivity of
  `v` away from the coordinates the conclusion speaks about.
* The route: `massAt L n`, the mass of derivations of height at most `n`, starts at `0`
  and is pushed forward by the offspring polynomial, and for small enough `ε > 0` the
  vector `𝟙 − ε·v` stays above it (`sum_prodProb_mul_prod_le`), the expansion factor `r − 1`
  absorbing the quadratic remainder of `Finset.prod_one_sub_le`.

## Scope

* The survival statement `mass_lt_one_of_mulVec_ge` is about the supercritical regime: its
  conclusion is that extinction is not certain. No lower bound on `mass` is given. The remaining
  results are the auxiliary bounds and bridges.
* The certificate gives a strict inequality only; no quantitative bound on `1 − mass L R₀` is
  stated.
* No spectral reading is stated: a spectral radius above one is not converted into a
  certificate here, and a vector `v` must be exhibited.

## Tags

extinction, survival probability, mean matrix, spectral radius, certificate,
branching process
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix

open PricedGrammars PricedGrammars.Skeleton

namespace PricedGrammars

namespace MonomialBounds

/-! ### The second-order upper bound -/

variable {ι : Type*} [Fintype ι]

end MonomialBounds

end PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Two bridges -/

omit [DecidableEq V] in
/-- The `ℝ≥0∞` offspring probability is the image of the real offspring probability. -/
theorem productionLaw_eq_ofReal (L : ProperLaw G) (R : V) (p : G.Production R) :
    L.productionLaw R p = ENNReal.ofReal (prodProb L R p) := by
  rw [prodProb_eq_toReal, ENNReal.ofReal_toReal (PMF.apply_ne_top (L.productionLaw R) p)]

omit [DecidableEq V] in
/-- **Height exhausts the derivations.** Any bound holding for every truncation
bounds the total mass. `mass_le_one` is the instance at the constant `1`. -/
theorem mass_le_of_massAt_le (L : ProperLaw G) {R : V} {c : ℝ≥0∞}
    (h : ∀ n, massAt L n R ≤ c) : mass L R ≤ c := by
  classical
  rw [mass, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ w ∈ s, derivMass L w
      = ∑ w ∈ s, (if height w ≤ s.sup height then derivMass L w else 0) :=
        Finset.sum_congr rfl fun w hw => (if_pos (Finset.le_sup hw)).symm
    _ ≤ massAt L (s.sup height) R := ENNReal.sum_le_tsum s
    _ ≤ c := h _

/-! ### The certificate -/

section Certificate

variable (L : ProperLaw G) {v : V → ℝ} {r : ℝ}

omit [DecidableEq V] in
/-- **One step of the offspring polynomial against the certificate.** At every rule the perturbed
vector `𝟙 − ε·v` is a supersolution, provided `ε` respects the two budgets: it keeps `ε·v` inside
`[0,1]` and it is small enough that the expansion `r − 1` pays for the quadratic remainder. The
expansion hypothesis `r > 1` is not needed here — the budget already carries it. Here `v ≥ 0`,
`r · v ≤ M ·ᵥ v` with `M` the real mean matrix of `L`, and `ε > 0`. -/
theorem sum_prodProb_mul_prod_le (hv : ∀ S, 0 ≤ v S)
    (hsup : ∀ R, r * v R ≤ (G.meanMatrix (prodProb L) *ᵥ v) R)
    {ε : ℝ} (hε : 0 < ε) (hεv : ∀ S, ε * v S ≤ 1)
    (hquad : ∀ R : V, 0 < v R →
      ε * (∑ p : G.Production R, prodProb L R p * (∑ S, (G.mult R p S : ℝ) * v S) ^ 2)
        ≤ 2 * (r - 1) * v R)
    {R : V} :
    (∑ p : G.Production R, prodProb L R p * ∏ S, (1 - ε * v S) ^ (G.mult R p S))
      ≤ 1 - ε * v R := by
  classical
  have hP0 : ∀ p : G.Production R, 0 ≤ prodProb L R p :=
    fun p => DerivationLaw.prodProb_nonneg L R p
  have hPsum : ∑ p : G.Production R, prodProb L R p = 1 := DualWeights.sum_prodProb L
  have hfac : ∀ p : G.Production R, ∏ S, (1 - ε * v S) ^ (G.mult R p S) ≤ 1 := by
    intro p
    refine Finset.prod_le_one (fun S _ => pow_nonneg (by linarith [hεv S]) _)
      (fun S _ => pow_le_one₀ (by linarith [hεv S]) (by nlinarith [hv S]))
  by_cases hvR : 0 < v R
  · -- the expansion, with the quadratic remainder paid for
    set T : G.Production R → ℝ := fun p => ∑ S, (G.mult R p S : ℝ) * v S with hT
    have hTnn : ∀ p, 0 ≤ T p := fun p =>
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S)
    have hstep : ∀ p : G.Production R,
        prodProb L R p * ∏ S, (1 - ε * v S) ^ (G.mult R p S)
          ≤ prodProb L R p * (1 - ε * T p + (ε * T p) ^ 2 / 2) :=
      fun p => mul_le_mul_of_nonneg_left
        (Finset.prod_pow_one_sub_le hv (G.mult R p) hε.le hεv) (hP0 p)
    have hlin : (∑ p : G.Production R, prodProb L R p * T p)
        = (G.meanMatrix (prodProb L) *ᵥ v) R :=
      DualWeights.sum_assign_mul_sum_mult (prodProb L) v R
    have hexpand :
        (∑ p : G.Production R, prodProb L R p * (1 - ε * T p + (ε * T p) ^ 2 / 2))
          = (∑ p : G.Production R, prodProb L R p)
            - ε * (∑ p : G.Production R, prodProb L R p * T p)
            + ε ^ 2 / 2 * ∑ p : G.Production R, prodProb L R p * (T p) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    refine (Finset.sum_le_sum fun p _ => hstep p).trans ?_
    rw [hexpand, hPsum, hlin]
    have hbudget := hquad R hvR
    have hMv := hsup R
    nlinarith [hε,
      Finset.sum_nonneg (fun p (_ : p ∈ (Finset.univ : Finset (G.Production R))) =>
        mul_nonneg (hP0 p) (sq_nonneg (T p)))]
  · -- the certificate says nothing here, and nothing is needed
    have hv0 : v R = 0 := le_antisymm (not_lt.mp hvR) (hv R)
    rw [hv0, mul_zero, sub_zero]
    calc (∑ p : G.Production R, prodProb L R p * ∏ S, (1 - ε * v S) ^ (G.mult R p S))
        ≤ ∑ p : G.Production R, prodProb L R p * 1 :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hfac p) (hP0 p)
      _ = 1 := by simpa using hPsum

omit [DecidableEq V] in
/-- **The survival theorem.** If the mean matrix expands some nonnegative
direction — `r · v ≤ M ·ᵥ v` pointwise with `r > 1` — then the population
started at any rule the direction sees survives with positive probability: the
complete derivations from `R₀` carry total probability strictly below one. -/
theorem mass_lt_one_of_mulVec_ge (hv : ∀ S, 0 ≤ v S) (hr : 1 < r)
    (hsup : ∀ R, r * v R ≤ (G.meanMatrix (prodProb L) *ᵥ v) R)
    {R₀ : V} (hR₀ : 0 < v R₀) :
    mass L R₀ < 1 := by
  classical
  have : Nonempty V := ⟨R₀⟩
  -- the per-rule quadratic budget
  set D : V → ℝ := fun R =>
    ∑ p : G.Production R, prodProb L R p * (∑ S, (G.mult R p S : ℝ) * v S) ^ 2 with hD
  have hD0 : ∀ R, 0 ≤ D R := fun R =>
    Finset.sum_nonneg fun p _ =>
      mul_nonneg (DerivationLaw.prodProb_nonneg L R p) (sq_nonneg _)
  -- the scale: small enough for the quadratic budget at every live coordinate
  set g : V → ℝ := fun R => if 0 < v R then v R / (1 + D R) else 1 with hg
  have hgpos : ∀ R, 0 < g R := by
    intro R
    simp only [hg]
    split_ifs with h
    · exact div_pos h (by linarith [hD0 R])
    · exact one_pos
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset V) g ⟨R₀, Finset.mem_univ R₀⟩
  obtain ⟨j₀, -, hj₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) v ⟨R₀, Finset.mem_univ R₀⟩
  set ε : ℝ := min (2 * (r - 1) * g i₀) (1 / (1 + v j₀)) with hεdef
  have hvj₀ : 0 ≤ v j₀ := hv j₀
  have hε : 0 < ε := by
    refine lt_min ?_ ?_
    · have := hgpos i₀
      nlinarith [hr]
    · positivity
  have hεv : ∀ S, ε * v S ≤ 1 := by
    intro S
    have h1 : ε ≤ 1 / (1 + v j₀) := min_le_right _ _
    have h2 : v S ≤ v j₀ := hj₀ S (Finset.mem_univ S)
    have h3 : ε * v S ≤ (1 / (1 + v j₀)) * v j₀ :=
      mul_le_mul h1 h2 (hv S) (by positivity)
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  have hquad : ∀ R : V, 0 < v R → ε * D R ≤ 2 * (r - 1) * v R := by
    intro R hvR
    have h1 : ε ≤ 2 * (r - 1) * g i₀ := min_le_left _ _
    have h2 : g i₀ ≤ g R := hi₀ R (Finset.mem_univ R)
    have hgR : g R = v R / (1 + D R) := by simp only [hg]; exact if_pos hvR
    have h3 : ε ≤ 2 * (r - 1) * (v R / (1 + D R)) := by
      refine h1.trans ?_
      rw [← hgR]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : ε * D R ≤ (2 * (r - 1) * (v R / (1 + D R))) * D R :=
      mul_le_mul_of_nonneg_right h3 (hD0 R)
    refine h4.trans ?_
    have hden : (0 : ℝ) < 1 + D R := by linarith [hD0 R]
    have key : v R / (1 + D R) * D R ≤ v R := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [hD0 R, hvR.le]
    calc 2 * (r - 1) * (v R / (1 + D R)) * D R
        = 2 * (r - 1) * (v R / (1 + D R) * D R) := by ring
      _ ≤ 2 * (r - 1) * v R := mul_le_mul_of_nonneg_left key (by linarith)
  -- the perturbed vector is a supersolution of the truncated recursion
  have hs0 : ∀ S, 0 ≤ 1 - ε * v S := fun S => by linarith [hεv S]
  have hmassAt : ∀ (n : ℕ) (R : V),
      massAt L n R ≤ ENNReal.ofReal (1 - ε * v R) := by
    intro n
    induction n with
    | zero =>
        intro R
        rw [massAt_zero L]; exact zero_le
    | succ n ih =>
        intro R
        rw [massAt_succ L]
        have hstep : ∀ p : G.Production R,
            L.productionLaw R p * ∏ S : V, (massAt L n S) ^ (G.mult R p S)
              ≤ ENNReal.ofReal
                  (prodProb L R p * ∏ S, (1 - ε * v S) ^ (G.mult R p S)) := by
          intro p
          rw [ENNReal.ofReal_mul (DerivationLaw.prodProb_nonneg L R p),
            ENNReal.ofReal_prod_of_nonneg
              (fun S _ => pow_nonneg (hs0 S) _),
            ← productionLaw_eq_ofReal]
          refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun S _ => ?_)
          rw [ENNReal.ofReal_pow (hs0 S)]
          exact pow_le_pow_left' (ih S) _
        refine (Finset.sum_le_sum fun p _ => hstep p).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ =>
          mul_nonneg (DerivationLaw.prodProb_nonneg L R p)
            (Finset.prod_nonneg fun S _ => pow_nonneg (hs0 S) _))]
        exact ENNReal.ofReal_le_ofReal
          (sum_prodProb_mul_prod_le L hv hsup hε hεv hquad)
  refine lt_of_le_of_lt (mass_le_of_massAt_le L fun n => hmassAt n R₀) ?_
  refine ENNReal.ofReal_lt_one.mpr ?_
  nlinarith [mul_pos hε hR₀]

end Certificate

end PricedGrammars.DerivationLaw
