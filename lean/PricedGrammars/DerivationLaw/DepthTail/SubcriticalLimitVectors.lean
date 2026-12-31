/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
public import PricedGrammars.DerivationLaw.Growth.OwnOrder
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.ReachedSystem
import PricedGrammars.Classical.PolynomialSystem.RowSupportRemainder
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.DerivationLaw.DepthTail.NearLinearOrbitLimits
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrder
import PricedGrammars.DerivationLaw.Growth.LeadingClasses

/-!
# The limit vectors of a subcritical depth tail along the residue classes

Let `F` be a probabilistic system with mean matrix `M` and `R` a rule whose own rate `σ`, the radius
of `M` cut down to `R` and the rules it reaches, satisfies `0 < σ < 1`. Let `d` be the own height
of `R` and `H ≥ 1` a common multiple of the periods of the classes of radius `σ` below `R`. For
every start `s` in the unit cube, `(1 - 𝔉^n(s)_S) / (n ^ (d - 1) σ ^ n)` converges along each
residue class of `n` modulo `H`, at `R` and at every rule `S` it reaches. The limits form one vector
for each residue; `M` carries the vector of a residue to `σ` times the vector of the next. At
`s = 0` they are the limits of the depth tail, positive exactly at the rules with the own rate and
the own height of `R`.

## Main definitions

* `MonotonePolySystem.ownScale` — the scale `n ^ (d - 1) σ ^ n` of a rule.
* `PricedGrammars.DepthTail.IsResidueTailFamily` — the limit vectors at a start `s`, one for each
  residue.

## Main results

* `PricedGrammars.DepthTail.exists_isResidueTailFamily` — they exist at every start in the unit
  cube, and are nonnegative.
* `PricedGrammars.DepthTail.IsResidueTailFamily.pos_iff` — where they are positive at `s = 0`.
* `PricedGrammars.DepthTail.IsResidueTailFamily.pow_mulVec_apply` — `M ^ m κ^r = σ ^ m κ^{r + m}` at
  the rules reached.
* `PricedGrammars.DepthTail.IsResidueTailFamily.tendsto_one_sub_prod_pow` — the same limit for a
  product over a vector of counts.
* `PricedGrammars.DepthTail.exists_tendsto_pow_mulVec_one_div_ownScale` — the row sums of `M ^ n` at
  the same scale, and the bound of the limit at `s` by the greatest `1 - s_S`.

## Modeling decisions

* The own rate is `Matrix.ownRate`, the own height `PricedGrammars.DepthTail.ownHeight`; `R` counts
  among the rules it reaches (`Matrix.reachFinset`).
* A residue class is run through as `H m + r`, for every natural number `r`; the vectors at `r` and
  at `r + H` are equal (`IsResidueTailFamily.add_period`).
* The vectors are set to zero at the rules not reached.

## Scope

* Finite systems, a rule of own rate strictly between zero and one. The other rules are not
  restricted.
* The limits are not computed, and no rate of convergence is given.

## Tags

subcritical branching, depth tail, period, residue class, spectral radius
-/

@[expose] public section

open Filter MonotonePolySystem Matrix
open scoped Topology

namespace Matrix

variable {V : Type*} [Fintype V]

/-- The row support sum is monotone in the vector. -/
theorem rowSupportSum_mono {M : Matrix V V ℝ} {x y : V → ℝ} (h : ∀ S, x S ≤ y S) (R : V) :
    rowSupportSum M x R ≤ rowSupportSum M y R :=
  Finset.sum_le_sum fun S _ => by split_ifs; exacts [le_rfl, h S]

variable [DecidableEq V]

/-- The sum of a near-linear orbit and of the orbit of a nonnegative vector is a near-linear
orbit. -/
theorem IsNearLinearOrbit.add_pow_mulVec {A : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit A w K θ) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    IsNearLinearOrbit A (fun n S => w n S + (A ^ n *ᵥ x) S) K θ := by
  have h0 := (isNearLinearOrbit_pow_mulVec hD.nonneg hx).w_nonneg
  have e : ∀ n R, (A *ᵥ fun S => w n S + (A ^ n *ᵥ x) S) R =
      (A *ᵥ w n) R + (A ^ (n + 1) *ᵥ x) R := fun n R => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add]
    rfl
  refine ⟨hD.nonneg, fun n S => add_nonneg (hD.w_nonneg n S) (h0 n S), fun n R => ?_, hD.K_nonneg,
    hD.θ_pos, hD.θ_lt, fun n R => ?_⟩
  · rw [e]
    exact add_le_add (hD.up n R) le_rfl
  · rw [e, add_sub_add_right_eq_sub]
    refine (hD.low n R).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (rowSupportSum_nonneg (hD.w_nonneg n) R) (rowSupportSum_mono (fun S =>
        le_add_of_nonneg_right (h0 n S)) R) 2) (mul_nonneg hD.K_nonneg
          (pow_nonneg hD.θ_pos.le n)))

end Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V]

/-- **The survival from a start `s`, over `ρ ^ n`, follows `ρ⁻¹ M`** up to a geometric defect: the
statement of `isNearLinearOrbit_depthTail_div_pow` at every start in the unit cube. Here the system
is probabilistic, `M` is its mean matrix and `0 < ρ < 1`. -/
theorem isNearLinearOrbit_one_sub_iterate_div_pow {F : MonotonePolySystem V}
    (hF : F.IsProbabilistic) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {s : V → ℝ} (hs0 : ∀ S, 0 ≤ s S)
    (hs1 : ∀ S, s S ≤ 1) :
    ∃ K : ℝ, IsNearLinearOrbit (ρ⁻¹ • F.meanMatrix) (fun n R => (1 - F.evalReal^[n] s R) / ρ ^ n) K
      ρ := by
  obtain ⟨K, hK0, hK⟩ := F.exists_mulVec_sub_one_sub_evalReal_le_rowSupportSum hF
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hF0 := fun n => (iterate_mem_Icc hF hs0 hs1 n).1
  have hF1 := fun n => (iterate_mem_Icc hF hs0 hs1 n).2
  have e : ∀ n R, ((ρ⁻¹ • F.meanMatrix) *ᵥ fun S => (1 - F.evalReal^[n] s S) / ρ ^ n) R =
      (F.meanMatrix *ᵥ (1 - F.evalReal^[n] s)) R / ρ ^ (n + 1) := fun n R => by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.one_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    have := (pow_pos hρ0 n).ne'
    rw [pow_succ]
    field_simp
  refine ⟨K / ρ, ⟨fun i j => ?_, fun n S => div_nonneg (sub_nonneg.2 (hF1 n S))
    (pow_nonneg hρ0.le n), fun n R => ?_, div_nonneg hK0 hρ0.le, hρ0, hρ1, fun n R => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hi.le (F.meanMatrix_nonneg i j)
  · rw [e, Function.iterate_succ_apply']
    exact div_le_div_of_nonneg_right (F.one_sub_evalReal_le hF (hF0 n) (hF1 n) R)
      (pow_nonneg hρ0.le _)
  · show ((ρ⁻¹ • F.meanMatrix) *ᵥ fun S => (1 - F.evalReal^[n] s S) / ρ ^ n) R -
      (1 - F.evalReal^[n + 1] s R) / ρ ^ (n + 1) ≤ K / ρ * ρ ^ n *
        rowSupportSum (ρ⁻¹ • F.meanMatrix) (fun S => (1 - F.evalReal^[n] s S) / ρ ^ n) R ^ 2
    have h1 := hK (1 - F.evalReal^[n] s) (fun S => sub_nonneg.2 (hF1 n S))
      (fun S => sub_le_self 1 (hF0 n S)) R
    have h3 : (1 - (1 - F.evalReal^[n] s) : V → ℝ) = F.evalReal^[n] s := sub_sub_cancel _ _
    have h4 : rowSupportSum F.meanMatrix (1 - F.evalReal^[n] s) R = ρ ^ n *
        rowSupportSum (ρ⁻¹ • F.meanMatrix) (fun S => (1 - F.evalReal^[n] s S) / ρ ^ n) R := by
      rw [rowSupportSum, rowSupportSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
      have := (pow_pos hρ0 n).ne'
      by_cases hM0 : F.meanMatrix R S = 0
      · rw [if_pos hM0, hM0, mul_zero, if_pos rfl, mul_zero]
      · rw [if_neg hM0, if_neg (mul_ne_zero hi.ne' hM0)]
        field_simp
    rw [h3, h4] at h1
    rw [e, Function.iterate_succ_apply', ← sub_div, div_le_iff₀ (pow_pos hρ0 (n + 1))]
    have e2 : ∀ a : ℝ, K / ρ * ρ ^ n * a ^ 2 * ρ ^ (n + 1) = K * (ρ ^ n * a) ^ 2 := fun a => by
      have := hρ0.ne'
      rw [pow_succ ρ n]
      field_simp
    rw [e2]
    linarith

variable [DecidableEq V]

/-- **A near-linear orbit has limits along the residue classes at the scale `n ^ k`**, at every rule
of critical height at most `k + 1`, with no lower bound on the orbit: `H ≥ 1` is a common multiple
of the periods of the critical classes of `A`, whose radius is at most one. The limit is zero at
critical height at most `k`; at critical height `k + 1` it is positive if the orbit is bounded below
by a positive number at each rule of a critical class. -/
theorem IsPeriodMultiple.exists_tendsto_div_pow {A : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit A w K θ) (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ}
    (hH : 0 < H) (hP : IsPeriodMultiple A H) {k : ℕ} {S : V} (hS : ruleHeight A S ≤ k + 1)
    (r : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun m : ℕ => w (H * m + r) S / ((H * m + r : ℕ) : ℝ) ^ k) atTop
        (𝓝 c) ∧ (ruleHeight A S ≤ k → c = 0) ∧
      ((∀ C, IsCriticalClass A C → ∀ c ∈ C, ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ w n c) →
        ruleHeight A S = k + 1 → 0 < c) := by
  have hw : ∀ n : ℕ, 0 ≤ w n S / (n : ℝ) ^ k := fun n =>
    div_nonneg (hD.w_nonneg n S) (pow_nonneg (Nat.cast_nonneg n) k)
  -- a limit at the binomial scale is a limit at the scale `n ^ k`
  have hscale : ∀ {j : ℕ} {c : ℝ}, j ≤ k →
      Tendsto (fun m => w (H * m + r) S / Real.binomScale j m) atTop (𝓝 c) →
      ∃ b : ℝ, (j < k → b = 0) ∧ (j = k → 0 < b) ∧
        Tendsto (fun m : ℕ => w (H * m + r) S / ((H * m + r : ℕ) : ℝ) ^ k) atTop
          (𝓝 (c * b)) := fun {j c} hjk hc => by
    obtain ⟨b, hb0, hb1, hb⟩ : ∃ b : ℝ, (j < k → b = 0) ∧ (j = k → 0 < b) ∧
        Tendsto (fun m : ℕ => Real.binomScale j m / Real.powScale k (H * m + r)) atTop
          (𝓝 b) := by
      rcases hjk.lt_or_eq with h | rfl
      · exact ⟨0, fun _ => rfl, fun e => absurd e h.ne,
          Real.tendsto_binomScale_div_powScale_zero h hH r⟩
      · exact ⟨_, fun e => absurd e (lt_irrefl _), fun _ => mul_pos (by positivity)
          (pow_pos (inv_pos.2 (Nat.cast_pos.2 hH)) j),
          Real.tendsto_binomScale_div_powScale_residue j hH r⟩
    refine ⟨b, hb0, hb1, ?_⟩
    have h := (hc.mul hb).mul (Real.tendsto_powScale_div_pow_residue k hH r)
    rw [mul_one] at h
    refine h.congr fun m => ?_
    rw [div_mul_div_cancel₀ (Real.binomScale_pos j m).ne',
      div_mul_div_cancel₀ (Real.powScale_pos k _).ne']
  rcases Nat.eq_zero_or_pos (ruleHeight A S) with h0 | h0
  · obtain ⟨K₁, q, hK₁, hq0, hq1, hgeo⟩ := IsNearLinearOrbit.exists_le_geometric hD hrad
    refine ⟨0, le_rfl, ?_, fun _ => rfl, fun _ h => by omega⟩
    have h1 : Tendsto (fun m : ℕ => K₁ * q ^ (H * m + r)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
        (tendsto_mul_add_const_atTop hH r)).const_mul K₁
      rwa [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun m => hw _) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hN : 1 ≤ H * m + r := Nat.succ_le_of_lt (Nat.add_pos_left (Nat.mul_pos hH hm) r)
    exact (div_le_self (hD.w_nonneg _ S) (one_le_pow₀ (Nat.one_le_cast.2 hN))).trans
      (hgeo _ S h0.le)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h0
    have hx : ∀ T : V, 0 < (fun _ => 1 : V → ℝ) T := fun _ => one_pos
    have hO := isNearLinearOrbit_pow_mulVec hD.nonneg fun T => (hx T).le
    have hOpos := fun C (hC : IsCriticalClass A C) c (hc : c ∈ C) =>
      exists_pos_le_pow_mulVec_of_critical hD.nonneg hx hC hc
    obtain ⟨a, -, ha⟩ := (hP.nearLinearOrbit_limits hO hrad hOpos hH S).2 j hj r
    obtain ⟨b, -, hb⟩ := (hP.nearLinearOrbit_limits (hD.add_pow_mulVec fun T => (hx T).le) hrad
      (fun C hC c hc => by
        obtain ⟨δ, hδ, h⟩ := hOpos C hC c hc
        exact ⟨δ, hδ, fun n => (h n).trans (le_add_of_nonneg_left (hD.w_nonneg n c))⟩) hH S).2
          j hj r
    have hsub : Tendsto (fun m => w (H * m + r) S / Real.binomScale j m) atTop (𝓝 (b - a)) :=
      (hb.sub ha).congr fun m => by rw [← sub_div, add_sub_cancel_right]
    obtain ⟨b', hb0, hb1, hlim⟩ := hscale (by omega) hsub
    refine ⟨_, ge_of_tendsto' hlim fun m => hw _, hlim, fun h => by
      rw [hb0 (by omega), mul_zero], fun hpos h => mul_pos ?_ (hb1 (by omega))⟩
    obtain ⟨c, hc, ht⟩ := (hP.nearLinearOrbit_limits hD hrad hpos hH S).2 j hj r
    exact tendsto_nhds_unique ht hsub ▸ hc

end PricedGrammars.DepthTail

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The scale of a rule**: `n ^ (d - 1) σ ^ n`, with `σ` the own rate of the rule `R` in the
matrix `M` and `d` its own height. -/
noncomputable def ownScale (M : Matrix V V ℝ) (R : V) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (PricedGrammars.DepthTail.ownHeight M R - 1) * ownRate M R ^ n

/-- The scale is positive at every positive depth, at a rule of positive own rate. -/
theorem ownScale_pos {M : Matrix V V ℝ} {R : V} (hσ : 0 < ownRate M R) {n : ℕ} (hn : 0 < n) :
    0 < ownScale M R n :=
  mul_pos (pow_pos (Nat.cast_pos.2 hn) _) (pow_pos hσ n)

/-- The scale tends to zero at a rule of own rate below one. -/
theorem tendsto_ownScale {M : Matrix V V ℝ} {R : V} (hσ : ownRate M R < 1) :
    Tendsto (ownScale M R) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one _ (ownRate_nonneg M R) hσ

/-- The scale at `n + m` over the scale at `n` tends to `σ ^ m` at a rule of positive own rate `σ`.
-/
theorem tendsto_ownScale_add_div {M : Matrix V V ℝ} {R : V} (hσ : 0 < ownRate M R) (m : ℕ) :
    Tendsto (fun n => ownScale M R (n + m) / ownScale M R n) atTop (𝓝 (ownRate M R ^ m)) := by
  have h1 : Tendsto (fun n : ℕ => ((n + m : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).const_add 1
    rw [add_zero] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    push_cast
    field_simp
  have h2 := (h1.pow (PricedGrammars.DepthTail.ownHeight M R - 1)).mul_const (ownRate M R ^ m)
  rw [one_pow, one_mul] at h2
  refine h2.congr fun n => ?_
  have := (pow_pos hσ n).ne'
  rw [ownScale, ownScale, mul_div_mul_comm, div_pow, pow_add, mul_div_cancel_left₀ _ this]

end MonotonePolySystem

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limit vectors of the rule `R` at the start `s`, one for each residue modulo `H`.** At `R`
and at every rule `S` it reaches, `(1 - 𝔉^n(s)_S) / (n ^ (d - 1) σ ^ n)` tends to `κ r S` along
`n = H m + r`, with `σ` the own rate and `d` the own height of `R` in the mean matrix of the system
`𝔉`; at the other rules the vectors are zero. At `s = 0` the quotient is that of the depth tail. -/
structure IsResidueTailFamily (F : MonotonePolySystem V) (R : V) (H : ℕ) (s : V → ℝ)
    (κ : ℕ → V → ℝ) : Prop where
  /-- The limits at `R` and at the rules it reaches. -/
  tendsto : ∀ r, ∀ S ∈ F.meanMatrix.reachFinset R, Tendsto (fun m : ℕ =>
    (1 - F.evalReal^[H * m + r] s S) / ownScale F.meanMatrix R (H * m + r)) atTop (𝓝 (κ r S))
  /-- The vectors are zero at the other rules. -/
  eq_zero : ∀ r, ∀ S, S ∉ F.meanMatrix.reachFinset R → κ r S = 0

variable {F : MonotonePolySystem V} {R : V} {H : ℕ} {s : V → ℝ} {κ : ℕ → V → ℝ}

/-- The limit vectors of a rule at a start are unique. -/
theorem IsResidueTailFamily.unique {κ' : ℕ → V → ℝ} (h : IsResidueTailFamily F R H s κ)
    (h' : IsResidueTailFamily F R H s κ') : κ = κ' := by
  funext r S
  by_cases hS : S ∈ F.meanMatrix.reachFinset R
  · exact tendsto_nhds_unique (h.tendsto r S hS) (h'.tendsto r S hS)
  · rw [h.eq_zero r S hS, h'.eq_zero r S hS]

/-- The vectors depend on the residue only: those at `r + H` and at `r` are equal. -/
theorem IsResidueTailFamily.add_period (h : IsResidueTailFamily F R H s κ) (r : ℕ) :
    κ (r + H) = κ r := by
  funext S
  by_cases hS : S ∈ F.meanMatrix.reachFinset R
  · refine tendsto_nhds_unique (h.tendsto (r + H) S hS)
      (((h.tendsto r S hS).comp (tendsto_add_atTop_nat 1)).congr fun m => ?_)
    have e : H * (m + 1) + r = H * m + (r + H) := by ring
    simp only [Function.comp_apply, e]
  · rw [h.eq_zero _ S hS, h.eq_zero r S hS]

/-- The limit vectors are nonnegative, at a start in the unit cube of a probabilistic system. -/
theorem IsResidueTailFamily.nonneg (h : IsResidueTailFamily F R H s κ) (hF : F.IsProbabilistic)
    (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1) (r : ℕ) (S : V) : 0 ≤ κ r S := by
  by_cases hS : S ∈ F.meanMatrix.reachFinset R
  · exact ge_of_tendsto' (h.tendsto r S hS) fun m => div_nonneg
      (sub_nonneg.2 ((iterate_mem_Icc hF hs0 hs1 _).2 S))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (ownRate_nonneg _ R) _))
  · exact (h.eq_zero r S hS).ge

/-- The iterates from a start tend to one at `R` and at the rules it reaches. Here the start has a
family of limit vectors for `R`, one for each residue modulo `H`, `H ≥ 1` and the own rate of `R`
lies strictly between zero and one. -/
theorem IsResidueTailFamily.tendsto_iterate (h : IsResidueTailFamily F R H s κ)
    (hσ0 : 0 < ownRate F.meanMatrix R) (hσ1 : ownRate F.meanMatrix R < 1) (hH : 0 < H) (r : ℕ)
    {S : V} (hS : S ∈ F.meanMatrix.reachFinset R) :
    Tendsto (fun m : ℕ => F.evalReal^[H * m + r] s S) atTop (𝓝 1) := by
  have hg := tendsto_mul_add_const_atTop hH r
  have h1 := (h.tendsto r S hS).mul ((tendsto_ownScale hσ1).comp hg)
  rw [mul_zero] at h1
  have h2 := h1.const_sub 1
  rw [sub_zero] at h2
  refine h2.congr' ((hg.eventually (eventually_gt_atTop 0)).mono fun m hm => ?_)
  rw [Function.comp_apply, div_mul_cancel₀ _ (ownScale_pos hσ0 hm).ne', sub_sub_cancel]

/-- **The limit at a vector of counts.** If the vector `j` counts only `R` and rules it reaches,
`(1 - Π_S (𝔉^n(s)_S) ^ j_S) / (n ^ (d - 1) σ ^ n)` tends to `⟨j, κ^r⟩` along `n = H m + r`. Here
`κ^r` is the family of limit vectors of `R` at the start `s`, `σ` is the own rate of `R`, strictly
between zero and one, `d` its own height and `H ≥ 1`. -/
theorem IsResidueTailFamily.tendsto_one_sub_prod_pow (h : IsResidueTailFamily F R H s κ)
    (hσ0 : 0 < ownRate F.meanMatrix R) (hσ1 : ownRate F.meanMatrix R < 1) (hH : 0 < H) (r : ℕ)
    {j : V → ℕ} (hj : ∀ S, j S ≠ 0 → S ∈ F.meanMatrix.reachFinset R) :
    Tendsto (fun m : ℕ => (1 - ∏ S, F.evalReal^[H * m + r] s S ^ j S) /
      ownScale F.meanMatrix R (H * m + r)) atTop (𝓝 (∑ S, (j S : ℝ) * κ r S)) :=
  Finset.tendsto_one_sub_prod_pow_div (y := fun S m => F.evalReal^[H * m + r] s S)
    (s := fun m => ownScale F.meanMatrix R (H * m + r)) (g := κ r) Finset.univ j
    (fun S _ hS => h.tendsto_iterate hσ0 hσ1 hH r (hj S hS)) fun S _ hS => h.tendsto r S (hj S hS)

/-- **The mean matrix carries the vector of a residue to `σ` times the vector of the next**: at `R`
and at every rule it reaches, `(M κ^r)_S = σ κ^{r + 1}_S`. Here the system is probabilistic, `κ^r`
is the family of limit vectors of `R` at a start `s`, `σ` is the own rate of `R`, strictly between
zero and one, and `H ≥ 1`. -/
theorem IsResidueTailFamily.mulVec_apply (h : IsResidueTailFamily F R H s κ)
    (hF : F.IsProbabilistic) (hσ0 : 0 < ownRate F.meanMatrix R)
    (hσ1 : ownRate F.meanMatrix R < 1) (hH : 0 < H) (r : ℕ) {S : V}
    (hS : S ∈ F.meanMatrix.reachFinset R) :
    (F.meanMatrix *ᵥ κ r) S = ownRate F.meanMatrix R * κ (r + 1) S := by
  have h1 : Tendsto (fun m : ℕ => (1 - F.evalReal^[H * m + r + 1] s S) /
      ownScale F.meanMatrix R (H * m + r)) atTop
      (𝓝 (∑ p, F.coeff S p * ∑ T, (F.exponent S p T : ℝ) * κ r T)) := by
    have h2 : ∀ p, Tendsto (fun m : ℕ => F.coeff S p *
        ((1 - ∏ T, F.evalReal^[H * m + r] s T ^ F.exponent S p T) /
          ownScale F.meanMatrix R (H * m + r))) atTop
        (𝓝 (F.coeff S p * ∑ T, (F.exponent S p T : ℝ) * κ r T)) := fun p => by
      rcases (F.coeff_nonneg S p).eq_or_lt with h0 | h0
      · simp only [← h0, zero_mul]
        exact tendsto_const_nhds
      · exact (h.tendsto_one_sub_prod_pow hσ0 hσ1 hH r fun T hT =>
          F.mem_reachFinset_of_meanMatrix_ne_zero R
          S hS T (meanMatrix_pos_of_exponent_ne_zero h0 hT).ne').const_mul _
    refine (tendsto_finsetSum Finset.univ fun p _ => h2 p).congr fun m => ?_
    have e : ∀ y, 1 - F.evalReal y S =
        ∑ p, F.coeff S p * (1 - ∏ T, y T ^ F.exponent S p T) := fun y => by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, IsProbabilistic.sum_coeff_eq_one hF S,
        evalReal]
    rw [Function.iterate_succ_apply', e, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => (mul_div_assoc _ _ _).symm
  have hg := tendsto_mul_add_const_atTop hH r
  have h3 := (h.tendsto (r + 1) S hS).mul ((tendsto_ownScale_add_div hσ0 1).comp hg)
  rw [pow_one] at h3
  have h4 := tendsto_nhds_unique h1 (h3.congr fun m => by
    simp only [Function.comp_apply, ← Nat.add_assoc]
    rw [div_mul_div_cancel₀ (ownScale_pos hσ0 (Nat.succ_pos _)).ne'])
  rw [mul_comm, ← h4]
  simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T _ => by ring

/-- **The powers of the mean matrix on the limit vectors**: `(M ^ m κ^r)_S = σ ^ m κ^{r + m}_S` at
`R` and at every rule it reaches. Here the system is probabilistic, `κ^r` is the family of limit
vectors of `R` at a start `s`, `σ` is the own rate of `R`, strictly between zero and one, and
`H ≥ 1`. -/
theorem IsResidueTailFamily.pow_mulVec_apply (h : IsResidueTailFamily F R H s κ)
    (hF : F.IsProbabilistic) (hσ0 : 0 < ownRate F.meanMatrix R)
    (hσ1 : ownRate F.meanMatrix R < 1) (hH : 0 < H) (r m : ℕ) {S : V}
    (hS : S ∈ F.meanMatrix.reachFinset R) :
    (F.meanMatrix ^ m *ᵥ κ r) S = ownRate F.meanMatrix R ^ m * κ (r + m) S := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have e : (F.meanMatrix *ᵥ (F.meanMatrix ^ m *ᵥ κ r)) S =
        ownRate F.meanMatrix R ^ m * (F.meanMatrix *ᵥ κ (r + m)) S := by
      simp only [Matrix.mulVec, dotProduct] at ih ⊢
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rcases (F.meanMatrix_nonneg S T).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul, mul_zero]
      · rw [ih (F.mem_reachFinset_of_meanMatrix_ne_zero R S hS T h0.ne')]
        ring
    rw [e, h.mulVec_apply hF hσ0 hσ1 hH _ hS, pow_succ, Nat.add_assoc]
    ring

/-! ### Existence -/

section

variable (hF : F.IsProbabilistic) (hσ0 : 0 < ownRate F.meanMatrix R)
  (hσ1 : ownRate F.meanMatrix R < 1) (hH : 0 < H)
  (hP : IsPeriodMultiple ((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R) H)

/-- At the own rate `σ > 0` of `R` in a nonnegative matrix, a rule it reaches has critical height at
most the own height of `R`. -/
theorem ruleHeight_smul_reachedMatrix_le {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hσ0 : 0 < ownRate M R) {S : V} (hS : S ∈ M.reachFinset R) :
    ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) S ≤ ownHeight M R - 1 + 1 := by
  rw [Nat.sub_add_cancel (one_le_ownHeight hM hσ0), ruleHeight_smul_reachedMatrix hM hS]
  rcases Matrix.mem_reachFinset.1 hS with rfl | h
  · exact le_rfl
  · exact ruleHeight_le_of_reachable (inv_smul_apply_nonneg hM hσ0)
      ((reachable_smul_iff (inv_pos.2 hσ0)).2 h)

/-- At the own rate `σ > 0` of `R` in a nonnegative matrix, a rule it reaches has critical height
`d`, the own height of `R`, exactly when its own rate and its own height are those of `R`. -/
theorem ruleHeight_smul_reachedMatrix_eq_iff {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hσ0 : 0 < ownRate M R) {S : V} (hS : S ∈ M.reachFinset R) :
    ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) S = ownHeight M R - 1 + 1 ↔
      ownRate M S = ownRate M R ∧ ownHeight M S = ownHeight M R := by
  have h1 := one_le_ownHeight hM hσ0
  have hle : ownRate M S ≤ ownRate M R := by
    rcases Matrix.mem_reachFinset.1 hS with rfl | h
    exacts [le_rfl, ownRate_le_of_reachable hM h]
  rw [Nat.sub_add_cancel h1, ruleHeight_smul_reachedMatrix hM hS]
  constructor
  · intro h
    have e := (one_le_ruleHeight_iff_ownRate hM hσ0 hle).1 (h ▸ h1)
    exact ⟨e, by rw [← h, ownHeight, e]⟩
  · rintro ⟨e, h⟩
    rw [← h, ownHeight, e]

include hF hσ0 hσ1 hH hP

/-- **The limit vectors exist at every start in the unit cube.** `F` is probabilistic, the own rate
`σ` of `R` lies strictly between zero and one, and `H ≥ 1` is a common multiple of the periods of
the classes of radius `σ` that `R` reaches. -/
theorem exists_isResidueTailFamily (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1) :
    ∃ κ, IsResidueTailFamily F R H s κ := by
  have hE : (reachedSystem F R).IsProbabilistic := isProbabilistic_stopOutside F _ hF
  have hM := meanMatrix_reachedSystem F R
  have hB : ∀ i j, 0 ≤ reachedMatrix F.meanMatrix R i j := rowsOn_nonneg F.meanMatrix_nonneg _
  obtain ⟨K, hD⟩ := isNearLinearOrbit_one_sub_iterate_div_pow hE hσ0 hσ1 hs0 hs1
  rw [hM] at hD
  have key : ∀ r S, ∃ c, (S ∈ F.meanMatrix.reachFinset R → Tendsto (fun m : ℕ =>
      (1 - F.evalReal^[H * m + r] s S) / ownScale F.meanMatrix R (H * m + r)) atTop (𝓝 c)) ∧
      (S ∉ F.meanMatrix.reachFinset R → c = 0) := fun r S => by
    by_cases hS : S ∈ F.meanMatrix.reachFinset R
    · obtain ⟨c, -, hc, -⟩ := hP.exists_tendsto_div_pow hD
        (spectralRadius_inv_smul_le_one hB hσ0 le_rfl) hH
        (ruleHeight_smul_reachedMatrix_le F.meanMatrix_nonneg hσ0 hS) r
      refine ⟨c, fun _ => hc.congr fun m => ?_, fun h => absurd hS h⟩
      rw [iterate_evalReal_stopOutside F (mem_reachFinset_of_meanMatrix_ne_zero F R) s _ S
        (Finset.mem_coe.2 hS), div_div, ownScale, mul_comm (ownRate _ _ ^ _)]
    · exact ⟨0, fun h => absurd h hS, fun _ => rfl⟩
  choose κ h1 h2 using key
  exact ⟨κ, h1, h2⟩

/-- **Where the limits of the depth tail are positive**: at the start `s = 0`, exactly at `R` and
the rules it reaches that have the own rate and the own height of `R`, at every residue. Here the
system is probabilistic, the own rate `σ` of `R` lies strictly between zero and one, the limits are
the family of limit vectors of `R` at the start `0`, and `H ≥ 1` is a common multiple of the periods
of the classes of radius `σ` that `R` reaches. -/
theorem IsResidueTailFamily.pos_iff (h : IsResidueTailFamily F R H 0 κ) (r : ℕ) (S : V) :
    0 < κ r S ↔ S ∈ F.meanMatrix.reachFinset R ∧
      ownRate F.meanMatrix S = ownRate F.meanMatrix R ∧
      ownHeight F.meanMatrix S = ownHeight F.meanMatrix R := by
  by_cases hS : S ∈ F.meanMatrix.reachFinset R
  · have hE : (reachedSystem F R).IsProbabilistic := isProbabilistic_stopOutside F _ hF
    have hM := meanMatrix_reachedSystem F R
    have hB : ∀ i j, 0 ≤ reachedMatrix F.meanMatrix R i j := rowsOn_nonneg F.meanMatrix_nonneg _
    obtain ⟨K, hD⟩ := isNearLinearOrbit_depthTail_div_pow hE hσ0 hσ1
    rw [hM] at hD
    obtain ⟨c, -, hc, hc0, hc1⟩ := hP.exists_tendsto_div_pow hD
      (spectralRadius_inv_smul_le_one hB hσ0 le_rfl) hH
      (ruleHeight_smul_reachedMatrix_le F.meanMatrix_nonneg hσ0 hS) r
    have e : κ r S = c := tendsto_nhds_unique (h.tendsto r S hS) (hc.congr fun m => by
      rw [iterate_evalReal_stopOutside F (mem_reachFinset_of_meanMatrix_ne_zero F R) 0 _ S
        (Finset.mem_coe.2 hS), div_div, ownScale, mul_comm (ownRate _ _ ^ _)])
    rw [and_iff_right hS, ← ruleHeight_smul_reachedMatrix_eq_iff F.meanMatrix_nonneg hσ0 hS, e]
    refine ⟨fun hpos => ?_, fun hh => hc1 (fun C hC c hc => ?_) hh⟩
    · by_contra hne
      exact hpos.ne' (hc0 (Nat.le_of_lt_succ (lt_of_le_of_ne
        (ruleHeight_smul_reachedMatrix_le F.meanMatrix_nonneg hσ0 hS) hne)))
    · rw [← hM] at hC
      obtain ⟨hcl, u, hu, hu0, hum⟩ := IsCriticalClass.exists_left_perron_of_inv_smul
        (reachedSystem F R).meanMatrix_nonneg hσ0 hC
      exact exists_pos_le_one_sub_iterate_div_pow hE hσ0 hσ1 hcl hu hu0 hum hc
  · rw [h.eq_zero r S hS]
    exact iff_of_false (lt_irrefl 0) fun h' => hS h'.1

/-- The limit of the depth tail at `R` itself is positive, at every residue. Here the system is
probabilistic, the own rate `σ` of `R` lies strictly between zero and one, the limits are the family
of limit vectors of `R` at the start `0`, and `H ≥ 1` is a common multiple of the periods of the
classes of radius `σ` that `R` reaches. -/
theorem IsResidueTailFamily.pos_self (h : IsResidueTailFamily F R H 0 κ) (r : ℕ) : 0 < κ r R :=
  (h.pos_iff hF hσ0 hσ1 hH hP r R).2 ⟨Matrix.self_mem_reachFinset _ R, rfl, rfl⟩

omit hσ1 in
/-- **The row sums of the powers of the mean matrix at the same scale.** At `R`, along
`n = H m + r`, the row sum of `M ^ n` over `n ^ (d - 1) σ ^ n` has a limit `c r`, and the limit of
`(1 - 𝔉^n(s)_R) / (n ^ (d - 1) σ ^ n)` is at most `δ c r` at every start `s` in the unit cube with
`1 - s_S ≤ δ` at every rule `S`. Here the system is probabilistic, `M` is its mean matrix, `σ > 0`
the own rate of `R`, `d` its own height, `H ≥ 1` a common multiple of the periods of the classes of
radius `σ` that `R` reaches, and the limit at `s` is that of the limit vectors, where they exist. -/
theorem exists_tendsto_pow_mulVec_one_div_ownScale :
    ∃ c : ℕ → ℝ, (∀ r, Tendsto (fun m : ℕ => (F.meanMatrix ^ (H * m + r) *ᵥ fun _ => 1) R /
        ownScale F.meanMatrix R (H * m + r)) atTop (𝓝 (c r))) ∧
      ∀ (s : V → ℝ) (κ : ℕ → V → ℝ) (δ : ℝ), (∀ S, 0 ≤ s S) → (∀ S, s S ≤ 1) →
        (∀ S, 1 - s S ≤ δ) → IsResidueTailFamily F R H s κ → ∀ r, κ r R ≤ δ * c r := by
  have hB : ∀ i j, 0 ≤ reachedMatrix F.meanMatrix R i j := rowsOn_nonneg F.meanMatrix_nonneg _
  have hD := isNearLinearOrbit_pow_mulVec (inv_smul_apply_nonneg hB hσ0)
    (x := fun _ : V => (1 : ℝ)) fun _ => zero_le_one
  have hself := Matrix.self_mem_reachFinset F.meanMatrix R
  have key : ∀ r, ∃ c, Tendsto (fun m : ℕ => (F.meanMatrix ^ (H * m + r) *ᵥ fun _ => 1) R /
      ownScale F.meanMatrix R (H * m + r)) atTop (𝓝 c) := fun r => by
    obtain ⟨c, -, hc, -⟩ := hP.exists_tendsto_div_pow hD
      (spectralRadius_inv_smul_le_one hB hσ0 le_rfl) hH
      (ruleHeight_smul_reachedMatrix_le F.meanMatrix_nonneg hσ0 hself) r
    refine ⟨c, hc.congr fun m => ?_⟩
    have e : (((ownRate F.meanMatrix R)⁻¹ • reachedMatrix F.meanMatrix R) ^ (H * m + r) *ᵥ
        fun _ => 1) R = (F.meanMatrix ^ (H * m + r) *ᵥ fun _ => 1) R /
          ownRate F.meanMatrix R ^ (H * m + r) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [inv_smul_pow_apply, reachedMatrix_pow_apply F.meanMatrix_nonneg R _ R hself, mul_one,
        mul_one]
    rw [e, div_div, ownScale, mul_comm (ownRate _ _ ^ _)]
  choose c hc using key
  refine ⟨c, hc, fun s κ δ hs0 hs1 hδ h r => le_of_tendsto_of_tendsto (h.tendsto r R hself)
    ((hc r).const_mul δ) (Eventually.of_forall fun m => ?_)⟩
  simp only
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((one_sub_iterate_le_pow_mulVec hF hs0 hs1 _ R).trans ?_)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (ownRate_nonneg _ R) _))
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [mul_one, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hδ T) (Matrix.pow_apply_nonneg F.meanMatrix_nonneg _ R T)

end

end PricedGrammars.DepthTail
