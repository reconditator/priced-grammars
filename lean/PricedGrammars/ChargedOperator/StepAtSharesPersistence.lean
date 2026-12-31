/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Productivity
public import PricedGrammars.ChargedOperator.StepAtShares
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.Divergence
import PricedGrammars.ChargedOperator.StepProductionChargeBounds

/-! # What persists at unnormalised shares: the operator at shares

What survives putting strictly positive per-production unnormalised shares `m` inside the harmonic
mean (the operator `Φ_m = PhiAtShares m` of `PricedGrammars.ChargedOperator.StepAtShares`):
monotonicity of `Φ_m` on the nonnegative orthant, the monotone trajectory from `0`, and, on
productive skeletons, boundedness via a geometric envelope and convergence to a nonnegative fixed
point; every update of a nonnegative state is `≥ n_R/Σ m_p`. Under the mass condition
`Σ_p m_p ≤ n_R` at every non-productive rule, divergence at non-productive rules is
restored, and with it the convergence-iff-productivity equivalence.

## Main definitions

* `minMult` — the smallest unnormalised share (`1` if the skeleton has no productions).
* `gBoundAtShares`, `bBoundAtShares` — the geometric envelope for `Φ_m` and the per-rule bound
  `bBoundAtShares R = gBoundAtShares (depth R)` obtained from it.
* `stepChargedLfpAtShares` — the from-zero solve, the coordinatewise supremum of
  the trajectory `Φ_m^[k] 0`.

## Main results

All results below assume strictly positive unnormalised shares (`hm : ∀ R p, 0 < m R p`).

* `PhiAtShares_mono` — `Φ_m` is monotone on the nonnegative orthant.
* `n_div_sum_le_PhiAtShares` — every update of a nonnegative state is `≥ n_R / Σ_p m_p`.
* `PhiAtShares_bBoundAtShares_le` — on productive skeletons `bBoundAtShares` is a post-fixed point
  of `Φ_m`.
* `tendsto_iterAtShares` — on productive skeletons the trajectory converges to
  `stepChargedLfpAtShares`.
* `isFixedPointAtShares_stepChargedLfpAtShares` — on productive skeletons
  `stepChargedLfpAtShares` is a fixed point of `Φ_m`.
* `tendsto_iterAtShares_atTop_of_not_isProductive` — under `Σ_p m_p ≤ n_R` at every
  non-productive rule, the trajectory diverges to `+∞` at each non-productive rule.
* `productive_iff_forall_exists_limAtShares` — under that same condition, productivity is
  equivalent to pointwise convergence at every rule.

## Modeling decisions

* `m : ∀ R, G.Production R → ℝ` is a per-production unnormalised share in the position a share
  vector occupies in the pricing formula; it is a free parameter of every statement. Strict
  positivity (`hm : ∀ R p, 0 < m R p`) is carried as an explicit hypothesis on each statement rather
  than as a section variable; no normalisation of `m` against `n_R` is assumed except in the
  divergence results, where the mass condition `Σ_p m_p ≤ n_R` is a hypothesis.
* The production charge is `Skeleton.stepProdCharge`, the step charge `1 + cost` plus
  the children's values, at an arbitrary nonnegative cost; the bound `γ ≥ 1` this gives is
  what produces `n_R/Σ m_p` as a floor.
* The trajectory always starts at `0`; `stepChargedLfpAtShares` is defined as its
  coordinatewise supremum (`⨆` in `ℝ`, a junk value when the trajectory is unbounded).
* The envelope `gBoundAtShares` is the envelope `gBound` of
  `PricedGrammars.ChargedOperator.Productivity` with an extra factor `1/minMult`;
  `minMult` is `1`
  on a skeleton with no productions.

## Scope

* Positivity of every share is assumed throughout and not dropped; zero or negative
  shares are not covered.
* Convergence and the fixed-point property are proved for productive skeletons only
  (`G.Productive`); off productive skeletons the supremum is not shown to be finite. Neither a floor
  on the limit beyond nonnegativity (`zero_le_stepChargedLfpAtShares`) nor its leastness among
  nonnegative fixed points is stated here.
* The divergence and the restored equivalence need the mass condition at every
  non-productive rule. That the equivalence fails without it is not stated here, and whether
  a weaker condition suffices is not addressed.
* Nothing here identifies `stepChargedLfpAtShares` with an expected derivation size or shows
  the induced branching process is subcritical.
* The envelope bound is an upper bound only and is not claimed sharp.

## Tags

skeleton, weighted harmonic mean, unnormalised shares, fixed point
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars
namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable (m : ∀ R, G.Production R → ℝ)

/-- The denominator `Σ_p m_p·γ_x(p)⁻¹` is positive,
for positive unnormalised shares and a nonnegative state. -/
lemma sum_mul_inv_stepProdCharge_pos (hm : ∀ R p, 0 < m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    {R : V} : 0 < ∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹
        := by
  refine Finset.sum_pos (fun p _ => ?_) Finset.univ_nonempty
  exact mul_pos (hm R p) (inv_pos.mpr (G.stepProdCharge_pos hx p))

/-- `Φ_m` maps the nonnegative orthant into itself. Here the shares `m`, normalised or not, are
strictly positive. -/
lemma PhiAtShares_nonneg (hm : ∀ R p, 0 < m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    0 ≤ G.PhiAtShares m x R := by
  unfold PhiAtShares
  refine div_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  exact mul_nonneg (hm R p).le (inv_nonneg.mpr (G.stepProdCharge_pos hx p).le)

/-- Monotonicity for `Φ_m` (m fixed): monotone on the nonnegative orthant. Here the shares `m`,
normalised or not, are strictly positive. -/
lemma PhiAtShares_mono (hm : ∀ R p, 0 < m R p) {x y : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    (hxy : ∀ S, x S ≤ y S) (R : V) : G.PhiAtShares m x R ≤ G.PhiAtShares m y R := by
  have hy : ∀ S, 0 ≤ y S := fun S => le_trans (hx S) (hxy S)
  unfold PhiAtShares
  -- each `m·γ⁻¹` term is non-increasing since `γ_x ≤ γ_y`
  have hSy : 0 < ∑ p : G.Production R, m R p * (G.stepProdCharge y p)⁻¹ :=
      G.sum_mul_inv_stepProdCharge_pos m hm hy
  have hle : ∑ p : G.Production R, m R p * (G.stepProdCharge y p)⁻¹ ≤ ∑ p : G.Production
      R,
      m R p * (G.stepProdCharge x p)⁻¹ := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (G.stepProdCharge_pos hx p)
        (G.stepProdCharge_mono hxy p)) (hm R p).le
  exact div_le_div_of_nonneg_left (by positivity) hSy hle

/-- Every update of a nonnegative state is `≥ n_R/Σ_p m_p`: each value through a production is
`≥ 1`. Here the shares `m`, normalised or not, are strictly positive. -/
lemma n_div_sum_le_PhiAtShares (hm : ∀ R p, 0 < m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    {R : V} :
    (G.n R : ℝ) / ∑ p : G.Production R, m R p ≤ G.PhiAtShares m x R := by
  have hpos : 0 < ∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹ :=
      G.sum_mul_inv_stepProdCharge_pos m hm hx
  have hle : ∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹ ≤ ∑ p : G.Production R,
      m R p := by
    refine Finset.sum_le_sum fun p _ => ?_
    have h1 : (G.stepProdCharge x p)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (G.one_le_stepProdCharge hx p)
    calc m R p * (G.stepProdCharge x p)⁻¹ ≤ m R p * 1 :=
        mul_le_mul_of_nonneg_left h1 (hm R p).le
      _ = m R p := mul_one _
  unfold PhiAtShares
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle

/-- `Φ_m^[k] 0` is nonnegative. -/
lemma zero_le_iterAtShares (hm : ∀ R p, 0 < m R p) (k : ℕ) (R : V) :
    0 ≤ ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact G.PhiAtShares_nonneg m hm (fun S => ih S) R

/-- Trajectory monotonicity for `Φ_m` (Jacobi): the iteration from `0` is monotone. Here the shares
`m`, normalised or not, are strictly positive. -/
lemma iterAtShares_le_succ (hm : ∀ R p, 0 < m R p) (k : ℕ) (R : V) :
    ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R ≤ ((G.PhiAtShares m)^[k+1] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero =>
      simp only [Function.iterate_zero, id]
      exact G.PhiAtShares_nonneg m hm (fun _ => le_refl 0) R
  | succ k ih =>
      conv_lhs => rw [Function.iterate_succ_apply' (n := k)]
      conv_rhs => rw [Function.iterate_succ_apply' (n := k+1)]
      exact G.PhiAtShares_mono m hm (fun S => G.zero_le_iterAtShares m hm k S) (fun S => ih S) R

/-- The trajectory `Φ_m^[k] 0` is nondecreasing in `k` at every rule. Here the shares `m`,
normalised or not, are strictly positive. -/
lemma iterAtShares_monotone (hm : ∀ R p, 0 < m R p) (R : V) :
    Monotone (fun k => ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R) :=
  monotone_nat_of_le_succ (fun k => G.iterAtShares_le_succ m hm k R)

/-- Boundedness for `Φ_m`, abstracted: the trajectory stays below any nonneg post-fixed point. Here
the shares `m`, normalised or not, are strictly positive. -/
lemma iterAtShares_le_postfixed (hm : ∀ R p, 0 < m R p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hΦb : ∀ R, G.PhiAtShares m b R ≤ b R) (k : ℕ) (R : V) :
    ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R ≤ b R := by
  induction k generalizing R with
  | zero => simpa using hb R
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans
        (G.PhiAtShares_mono m hm (fun S => G.zero_le_iterAtShares m hm k S) (fun S =>
            ih S) R) (hΦb R)

/-- The smallest unnormalised share (1 when the skeleton has no productions at all). -/
noncomputable def minMult : ℝ :=
  if h : (Finset.univ : Finset ((R : V) × G.Production R)).Nonempty
  then Finset.univ.inf' h (fun q => m q.1 q.2) else 1

/-- The smallest unnormalised share is positive when every share is. -/
lemma minMult_pos (hm : ∀ R p, 0 < m R p) : 0 < G.minMult m := by
  unfold minMult
  split_ifs with h
  · exact (Finset.lt_inf'_iff h).mpr fun q _ => hm q.1 q.2
  · exact one_pos

/-- `minMult` is a lower bound for every individual share. -/
lemma minMult_le {R : V} (p : G.Production R) :
    G.minMult m ≤ m R p := by
  unfold minMult
  have hne : (Finset.univ : Finset ((R : V) × G.Production R)).Nonempty :=
    ⟨⟨R, p⟩, Finset.mem_univ _⟩
  rw [dif_pos hne]
  exact Finset.inf'_le (f := fun q : (R : V) × G.Production R => m q.1 q.2)
    (Finset.mem_univ (⟨R, p⟩ : (R : V) × G.Production R))

/-- The geometric envelope for `Φ_m`: the envelope `gBound` of
`PricedGrammars.ChargedOperator.Productivity` with the extra factor `1/minMult`. Through
`bBoundAtShares` it gives a nonnegative post-fixed point on productive skeletons at strictly
positive unnormalised shares (`PhiAtShares_bBoundAtShares_le`). JUNK VALUE: `0` where `minMult = 0`.
-/
noncomputable def gBoundAtShares : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((G.maxDeg : ℝ) / G.minMult m)
      * (1 + G.totalCost + (G.maxMult : ℝ) * gBoundAtShares k)

/-- Unfolding equation for `gBoundAtShares` at a successor. -/
lemma gBoundAtShares_succ (k : ℕ) :
    G.gBoundAtShares m (k + 1)
      = ((G.maxDeg : ℝ) / G.minMult m)
        * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBoundAtShares m k) := rfl

/-- `gBoundAtShares` is nonnegative. Here the shares `m`, normalised or not, are strictly positive.
-/
lemma gBoundAtShares_nonneg (hm : ∀ R p, 0 < m R p) (k : ℕ) : 0 ≤ G.gBoundAtShares m k := by
  induction k with
  | zero => simp [gBoundAtShares]
  | succ k ih =>
      rw [gBoundAtShares_succ]
      have hfrac : 0 ≤ (G.maxDeg : ℝ) / G.minMult m :=
        div_nonneg (Nat.cast_nonneg _) (G.minMult_pos m hm).le
      exact mul_nonneg hfrac
        (add_nonneg (add_nonneg zero_le_one G.totalCost_nonneg)
          (mul_nonneg (Nat.cast_nonneg _) ih))

/-- `gBoundAtShares` is monotone. Here the shares `m`, normalised or not, are strictly positive. -/
lemma gBoundAtShares_mono (hm : ∀ R p, 0 < m R p) : Monotone (G.gBoundAtShares m) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero =>
      have h0 : G.gBoundAtShares m 0 = 0 := rfl
      rw [h0]
      exact G.gBoundAtShares_nonneg m hm 1
  | succ k ih =>
      have hfrac : 0 ≤ (G.maxDeg : ℝ) / G.minMult m :=
        div_nonneg (Nat.cast_nonneg _) (G.minMult_pos m hm).le
      have hM : (G.maxMult : ℝ) * G.gBoundAtShares m k ≤ (G.maxMult : ℝ)
          * G.gBoundAtShares m (k + 1) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      calc G.gBoundAtShares m (k + 1)
          = ((G.maxDeg : ℝ) / G.minMult m)
              * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBoundAtShares m k) :=
                  G.gBoundAtShares_succ m k
        _ ≤ ((G.maxDeg : ℝ) / G.minMult m)
              * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBoundAtShares m (k + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hfrac
        _ = G.gBoundAtShares m (k + 1 + 1) := (G.gBoundAtShares_succ m (k + 1)).symm

/-- The per-rule geometric-envelope bound for the operator at shares: `bBoundAtShares R =
gBoundAtShares m (depth R)`, the envelope `gBoundAtShares m` evaluated at the rule's admission depth
(its productive depth). On a productive skeleton, at strictly positive shares, it is a nonnegative
post-fixed point of `Φ_m` (`PhiAtShares_bBoundAtShares_le`), hence an upper bound for the
trajectory. -/
noncomputable def bBoundAtShares : V → ℝ := fun R => G.gBoundAtShares m (G.depth R)

/-- The geometric-envelope bound `bBoundAtShares` is nonnegative. Here the shares `m`, normalised or
not, are strictly positive. -/
lemma bBoundAtShares_nonneg (hm : ∀ R p, 0 < m R p) (R : V) : 0 ≤ G.bBoundAtShares m R :=
  G.gBoundAtShares_nonneg m hm _

/-- One production bounds the operator: for any production `p` at `R`,
`Φ_m(x)(R) ≤ (n_R / m_p)·γ_x(p)` (the analogue of `Phi_le_n_mul_stepProdCharge`). Here the shares
`m`, normalised or not, are strictly positive and the state `x` is nonnegative. -/
lemma PhiAtShares_le_n_div_m_mul_stepProdCharge (hm : ∀ R p, 0 < m R p) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    G.PhiAtShares m x R ≤ ((G.n R : ℝ) / m R p) * G.stepProdCharge x p := by
  have hwp : 0 < G.stepProdCharge x p := G.stepProdCharge_pos hx p
  have hmp : 0 < m R p := hm R p
  have hsum_ge : m R p * (G.stepProdCharge x p)⁻¹ ≤ ∑ q : G.Production R,
      m R q * (G.stepProdCharge x q)⁻¹ :=
    Finset.single_le_sum
      (fun q _ => mul_nonneg (hm R q).le (inv_nonneg.mpr (G.stepProdCharge_pos hx q).le))
      (Finset.mem_univ p)
  have hpos : 0 < ∑ q : G.Production R, m R q * (G.stepProdCharge x q)⁻¹ :=
    lt_of_lt_of_le (mul_pos hmp (inv_pos.mpr hwp)) hsum_ge
  rw [PhiAtShares, div_le_iff₀ hpos]
  have hkey : (G.n R : ℝ)
      = ((G.n R : ℝ) / m R p * G.stepProdCharge x p) * (m R p
          * (G.stepProdCharge x p)⁻¹) := by
    field_simp
  calc (G.n R : ℝ)
      = ((G.n R : ℝ) / m R p * G.stepProdCharge x p) * (m R p
          * (G.stepProdCharge x p)⁻¹) := hkey
    _ ≤ ((G.n R : ℝ) / m R p * G.stepProdCharge x p) * ∑ q : G.Production R,
        m R q * (G.stepProdCharge x q)⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_ge
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hmp.le) hwp.le)

/-- **The post-fixed point at shares.** On a productive skeleton `bBoundAtShares` satisfies
`Φ_m bBoundAtShares ≤ bBoundAtShares`. Here the shares `m`, normalised or not, are strictly
positive. -/
theorem PhiAtShares_bBoundAtShares_le (hm : ∀ R p, 0 < m R p) (hG : G.Productive) (R : V) :
    G.PhiAtShares m (G.bBoundAtShares m) R ≤ G.bBoundAtShares m R := by
  obtain ⟨p, hp⟩ := G.exists_witness_production (hG R)
  obtain ⟨k, hk⟩ : ∃ k, G.depth R = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hmem := G.mem_prodStage_depth (hG R)
      rw [h0] at hmem
      simp [prodStage] at hmem
  have hb : ∀ S, 0 ≤ G.bBoundAtShares m S := G.bBoundAtShares_nonneg m hm
  have hsum : ∑ S, (G.mult R p S : ℝ) * G.bBoundAtShares m S
      ≤ (G.maxMult : ℝ) * G.gBoundAtShares m k := by
    calc ∑ S, (G.mult R p S : ℝ) * G.bBoundAtShares m S
        ≤ ∑ S, (G.mult R p S : ℝ) * G.gBoundAtShares m k := by
          refine Finset.sum_le_sum fun S _ => ?_
          rcases eq_or_ne (G.mult R p S) 0 with hS | hS
          · simp [hS]
          · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hlt := hp S hS
            exact G.gBoundAtShares_mono m hm (by omega : G.depth S ≤ k)
      _ = (∑ S, (G.mult R p S : ℝ)) * G.gBoundAtShares m k := by rw [Finset.sum_mul]
      _ ≤ (G.maxMult : ℝ) * G.gBoundAtShares m k := by
          refine mul_le_mul_of_nonneg_right ?_ (G.gBoundAtShares_nonneg m hm k)
          exact_mod_cast G.sum_mult_le_maxMult p
  have hw_le : G.stepProdCharge (G.bBoundAtShares m) p
      ≤ 1 + G.totalCost + (G.maxMult : ℝ) * G.gBoundAtShares m k := by
    have hc := G.cost_le_totalCost p
    simp only [stepProdCharge]
    linarith
  have hw0 : 0 ≤ G.stepProdCharge (G.bBoundAtShares m) p :=
      le_trans zero_le_one (G.one_le_stepProdCharge hb p)
  have hnmp : (G.n R : ℝ) / m R p ≤ (G.maxDeg : ℝ) / G.minMult m :=
    div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast G.n_le_maxDeg R)
      (G.minMult_pos m hm) (G.minMult_le m p)
  calc G.PhiAtShares m (G.bBoundAtShares m) R
      ≤ ((G.n R : ℝ) / m R p) * G.stepProdCharge (G.bBoundAtShares m) p :=
          G.PhiAtShares_le_n_div_m_mul_stepProdCharge m hm hb p
    _ ≤ ((G.maxDeg : ℝ) / G.minMult m)
          * (1 + G.totalCost + (G.maxMult : ℝ) * G.gBoundAtShares m k) :=
        mul_le_mul hnmp hw_le hw0
          (div_nonneg (Nat.cast_nonneg _) (G.minMult_pos m hm).le)
    _ = G.gBoundAtShares m (k + 1) := (G.gBoundAtShares_succ m k).symm
    _ = G.bBoundAtShares m R := by rw [bBoundAtShares, hk]

/-- The from-zero solve: the coordinatewise supremum of the trajectory `Φ_m^[k] 0` of the operator
at shares. JUNK VALUE: `0` at a rule where the trajectory is unbounded. -/
noncomputable def stepChargedLfpAtShares : V → ℝ := fun R => ⨆ k,
    ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R

/-- On a productive skeleton the trajectory is bounded above, by `bBoundAtShares`. Here the shares
`m`, normalised or not, are strictly positive. -/
lemma bddAbove_iterAtShares (hm : ∀ R p, 0 < m R p) (hG : G.Productive) (R : V) :
    BddAbove (Set.range (fun k => ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R)) :=
  ⟨G.bBoundAtShares m R, by
    rintro _ ⟨k, rfl⟩
    exact G.iterAtShares_le_postfixed m hm (G.bBoundAtShares_nonneg m hm)
        (G.PhiAtShares_bBoundAtShares_le m hm hG) k R⟩

/-- On a productive skeleton the trajectory `Φ_m^[k] 0` converges pointwise to the from-zero solve
`stepChargedLfpAtShares`. Here the shares `m`, normalised or not, are strictly positive. -/
theorem tendsto_iterAtShares (hm : ∀ R p, 0 < m R p) (hG : G.Productive) (R : V) :
    Filter.Tendsto (fun k => ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R) Filter.atTop
      (𝓝 (G.stepChargedLfpAtShares m R)) := by
  have := tendsto_atTop_ciSup (G.iterAtShares_monotone m hm R) (G.bddAbove_iterAtShares m hm hG R)
  simpa [stepChargedLfpAtShares] using this

/-- The limit vector `stepChargedLfpAtShares` is nonnegative. Here the shares `m`, normalised or
not, are strictly positive. -/
lemma zero_le_stepChargedLfpAtShares (hm : ∀ R p, 0 < m R p) (R : V) :
    0 ≤ G.stepChargedLfpAtShares m R :=
  Real.iSup_nonneg fun k => G.zero_le_iterAtShares m hm k R

/-- On a productive skeleton the limit vector `stepChargedLfpAtShares` is a fixed point of the
operator at shares `Φ_m`. Here the shares `m`, normalised or not, are strictly positive. -/
theorem isFixedPointAtShares_stepChargedLfpAtShares (hm : ∀ R p,
    0 < m R p) (hG : G.Productive) :
    ∀ R, G.PhiAtShares m (G.stepChargedLfpAtShares m) R = G.stepChargedLfpAtShares m R := by
  intro R
  have hconv := G.tendsto_iterAtShares m hm hG
  have hptwise : ∀ S, Filter.Tendsto (fun k => ((G.PhiAtShares m)^[k] (0 : V → ℝ)) S)
      Filter.atTop (𝓝 (G.stepChargedLfpAtShares m S)) := fun S => hconv S
  have hw : ∀ (p : G.Production R), Filter.Tendsto
      (fun k =>
          G.stepProdCharge ((G.PhiAtShares m)^[k] (0 : V
              → ℝ)) p) Filter.atTop (𝓝 (G.stepProdCharge (G.stepChargedLfpAtShares
                  m) p)) := by
    intro p
    unfold stepProdCharge
    refine Filter.Tendsto.const_add _ ?_
    refine tendsto_finsetSum _ (fun S _ => ?_)
    exact (hptwise S).const_mul _
  have hwpos : ∀ p : G.Production R, G.stepProdCharge (G.stepChargedLfpAtShares m) p ≠ 0
      :=
    fun p => ne_of_gt (G.stepProdCharge_pos (fun S =>
        G.zero_le_stepChargedLfpAtShares m hm S) p)
  have hinv : ∀ p : G.Production R, Filter.Tendsto
      (fun k => (G.stepProdCharge ((G.PhiAtShares m)^[k] (0 : V → ℝ)) p)⁻¹)
      Filter.atTop (𝓝 (G.stepProdCharge (G.stepChargedLfpAtShares m) p)⁻¹) :=
    fun p => (hw p).inv₀ (hwpos p)
  have hmterm : ∀ p : G.Production R, Filter.Tendsto
      (fun k => m R p * (G.stepProdCharge ((G.PhiAtShares m)^[k] (0 : V → ℝ)) p)⁻¹)
      Filter.atTop (𝓝 (m R p * (G.stepProdCharge (G.stepChargedLfpAtShares m) p)⁻¹)) :=
    fun p => (hinv p).const_mul _
  have hsum : Filter.Tendsto
      (fun k => ∑ p : G.Production R,
          m R p * (G.stepProdCharge ((G.PhiAtShares m)^[k] (0 : V → ℝ)) p)⁻¹)
      Filter.atTop (𝓝 (∑ p : G.Production R,
          m R p * (G.stepProdCharge (G.stepChargedLfpAtShares m) p)⁻¹)) :=
    tendsto_finsetSum _ (fun p _ => hmterm p)
  have hden : (∑ p : G.Production R,
      m R p * (G.stepProdCharge (G.stepChargedLfpAtShares m) p)⁻¹) ≠ 0 :=
    ne_of_gt (G.sum_mul_inv_stepProdCharge_pos m hm (fun S =>
        G.zero_le_stepChargedLfpAtShares m hm S))
  have hΦseq : Filter.Tendsto (fun k => G.PhiAtShares m ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R)
      Filter.atTop (𝓝 (G.PhiAtShares m (G.stepChargedLfpAtShares m) R)) :=
    (tendsto_const_nhds (x := (G.n R : ℝ))).div hsum hden
  have hshift : Filter.Tendsto (fun k => G.PhiAtShares m ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R)
      Filter.atTop (𝓝 (G.stepChargedLfpAtShares m R)) := by
    have h2 : (fun k => G.PhiAtShares m ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R)
        = fun k => ((G.PhiAtShares m)^[k+1] (0 : V → ℝ)) R := by
      funext k; rw [Function.iterate_succ_apply']
    rw [h2]
    exact (hconv R).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hΦseq hshift

/-- **Divergence restored, one step**: under `Σ_p m_p ≤ n_R` at every non-productive rule, an update
of a nonnegative state that is `≥ μ ≥ 0` on the non-productive set is `≥ 1 + μ` at each
non-productive rule. Here the shares `m`, normalised or not, are strictly positive. -/
lemma one_add_le_PhiAtShares (hm : ∀ R p, 0 < m R p)
    (hcond : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    {x : V → ℝ} {μ : ℝ} (hx : ∀ S, 0 ≤ x S) (hμ : 0 ≤ μ)
    (hD : ∀ S, ¬ G.IsProductive S → μ ≤ x S) {R : V} (hR : ¬ G.IsProductive R) :
    1 + μ ≤ G.PhiAtShares m x R := by
  have hm1 : (0 : ℝ) < 1 + μ := by linarith
  have hw : ∀ p : G.Production R, 1 + μ ≤ G.stepProdCharge x p := by
    intro p
    obtain ⟨S, hS, hSD⟩ := G.exists_unproductive_reference hR p
    have hwS := G.one_add_le_stepProdCharge hx hS
    have hmS := hD S hSD
    linarith
  have hpos := G.sum_mul_inv_stepProdCharge_pos m hm hx (R := R)
  have hsum : ∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹
      ≤ (∑ p : G.Production R, m R p) * (1 + μ)⁻¹ := by
    calc ∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹
        ≤ ∑ p : G.Production R, m R p * (1 + μ)⁻¹ :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (inv_anti₀ hm1 (hw p)) (hm R p).le
      _ = (∑ p : G.Production R, m R p) * (1 + μ)⁻¹ := by rw [Finset.sum_mul]
  have hcondR := hcond R hR
  rw [PhiAtShares, le_div_iff₀ hpos]
  calc (1 + μ) * ∑ p : G.Production R, m R p * (G.stepProdCharge x p)⁻¹
      ≤ (1 + μ) * ((∑ p : G.Production R, m R p) * (1 + μ)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hm1.le
    _ = (∑ p : G.Production R, m R p) * ((1 + μ) * (1 + μ)⁻¹) := by ring
    _ = ∑ p : G.Production R, m R p := by rw [mul_inv_cancel₀ hm1.ne', mul_one]
    _ ≤ (G.n R : ℝ) := hcondR

/-- The iterate `Φ_m^[k] 0` dominates `k` on the non-productive set, at strictly positive shares
with `Σ_p m_p ≤ n_R` at every non-productive rule. -/
lemma natCast_le_iterAtShares (hm : ∀ R p, 0 < m R p)
    (hcond : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    (k : ℕ) {R : V} (hR : ¬ G.IsProductive R) :
    (k : ℝ) ≤ ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := G.one_add_le_PhiAtShares m hm hcond (fun S => G.zero_le_iterAtShares m hm k S)
        (Nat.cast_nonneg k) (fun S hS => ih hS) hR
      push_cast
      linarith

/-- Under the mass condition `Σ_p m_p ≤ n_R` at non-productive rules, the trajectory `Φ_m^[k] 0`
diverges to `+∞` at every non-productive rule. Here the shares `m`, normalised or not, are strictly
positive. -/
theorem tendsto_iterAtShares_atTop_of_not_isProductive (hm : ∀ R p, 0 < m R p)
    (hcond : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    {R : V} (hR : ¬ G.IsProductive R) :
    Filter.Tendsto (fun k => ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R) Filter.atTop
      Filter.atTop :=
  Filter.tendsto_atTop_mono (fun k => G.natCast_le_iterAtShares m hm hcond k hR)
    tendsto_natCast_atTop_atTop

/-- Under the same mass condition, productivity is equivalent to pointwise
convergence of the trajectory of `Φ_m` at every rule — the
convergence-iff-productivity equivalence, restored for positive unnormalised shares. -/
theorem productive_iff_forall_exists_limAtShares (hm : ∀ R p, 0 < m R p)
    (hcond : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) :
    G.Productive ↔ ∀ R, ∃ L : ℝ,
      Filter.Tendsto (fun k => ((G.PhiAtShares m)^[k] (0 : V → ℝ)) R) Filter.atTop
        (𝓝 L) := by
  constructor
  · intro hG R
    exact ⟨G.stepChargedLfpAtShares m R, G.tendsto_iterAtShares m hm hG R⟩
  · intro h R
    by_contra hR
    obtain ⟨L, hL⟩ := h R
    exact not_tendsto_nhds_of_tendsto_atTop
      (G.tendsto_iterAtShares_atTop_of_not_isProductive m hm hcond hR) L hL

end Skeleton
end PricedGrammars
