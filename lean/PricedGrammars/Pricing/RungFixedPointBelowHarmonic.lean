/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Topology.BrouwerCube
import PricedGrammars.Pricing.RungFixedPointExistence

/-!
# Existence of a rung fixed point below the harmonic rung, by Brouwer's theorem

The rung operator `Skeleton.rungOp` at equal shares averages a rule's production charges
`u_p = γ_x(p)` by the Lehmer average `Σ_p u_p^{r+1} / Σ_p u_p^r`. Below the harmonic rung (`r < −1`)
the operator need not be monotone (`Skeleton.rungOp_mono_bounded_iff`), so the order-theoretic route
of `PricedGrammars.Pricing.RungFixedPointExistence` does not apply. This file builds a box of states
that the operator maps into itself and on which it is continuous, and derives a nonnegative fixed
point from Brouwer's fixed-point theorem, on a productive skeleton at every charge positive on every
production. Brouwer's theorem is stated as the proposition `BrouwerCube` (the cube form over every
finite index type of a universe) and proved once from `ContinuousOn.exists_fixedPoint_Icc` of
`PricedGrammars.Classical.Topology.BrouwerCube`; the equal-share existence theorems are stated both
with `BrouwerCube` as an explicit hypothesis and unconditionally. The last section proves the fixed
point at every `r < 0` for any positive shares `m`, where the operator averages by
`Σ_p m_p u_p^{r+1} / Σ_p m_p u_p^r`.

## Main definitions

* `PricedGrammars.BrouwerCube` — Brouwer's fixed-point theorem for boxes of `ι → ℝ`
  over every finite index type in a universe, as a proposition.
* `Skeleton.rungBoxLadder` — the ladder `b₀ = 0`, `b_{d+1} = c·(c·(1 + b_d))`.
* `Skeleton.rungBoxConst` — a constant which at a positive charge dominates every production count,
  every charge and every total multiplicity.
* `Skeleton.rungBox` — the box's upper corner, `rungBoxLadder c (depth S)` at `S`.

## Main results

* `Skeleton.le_rungOp_of_forall_le`, `Skeleton.exists_min_prodCharge_le_rungOp` — at a positive
  charge, a nonnegative state and a rule, every rung average (any real `r`) is at least the smallest
  production charge, which is at least that production's charge.
* `Skeleton.rungOp_le_n_mul` — at a positive charge, a nonnegative state and `r ≤ −1`,
  the rung operator at a rule is at most `n_R` times every production charge of the rule.
* `Skeleton.rungOp_mapsTo_rungBox` — on a productive skeleton, at a positive
  charge and `r ≤ −1`, the rung operator maps `[0, rungBox γ]` into itself.
* `Skeleton.continuousOn_rungOp` — on a skeleton, at a positive charge and
  every `r`, the rung operator is continuous on the nonnegative states.
* `brouwerCube` — `BrouwerCube` holds, by `ContinuousOn.exists_fixedPoint_Icc` of
  `PricedGrammars.Classical.Topology.BrouwerCube`.
* `Skeleton.exists_rungOp_fixedPoint_of_lt_neg_one` — on a productive skeleton,
  at a positive charge and `r < −1`, a nonnegative fixed point of the equal-share rung
  operator; `Skeleton.exists_rungOp_fixedPoint_of_lt_neg_one_of_brouwerCube` is the same
  with `BrouwerCube` as an explicit hypothesis.
* `Skeleton.exists_rungOp_fixedPoint_of_neg` — the same for every `r < 0` (for
  `r ∈ [−1, 0)` it is `Skeleton.exists_rungOp_fixedPoint`); with the explicit hypothesis,
  `Skeleton.exists_rungOp_fixedPoint_of_neg_of_brouwerCube`. With
  `Skeleton.branchingSelfLoop_rungOp_no_fixedPoint` (no fixed point at `r ≥ 0` on the branching
  witness `R → t | ⟨R⟩⟨R⟩` at every positive charge), `r < 0` is exactly the range of exponents at
  which every productive skeleton has a nonnegative fixed point of the equal-share rung
  operator at every positive charge; at each `r ≥ 0` the branching witness has none, while other
  skeletons may.
* `Skeleton.exists_rungOp_fixedPoint_of_neg_shares` — a nonnegative fixed point at every `r < 0` for
  positive unnormalised shares (share vectors and equal shares included), on a productive skeleton
  at a positive charge.
* `Skeleton.exists_rungOp_mapsTo_box`, `Skeleton.continuousOn_rungOp_shares`,
  `Skeleton.rungOp_nonneg_shares`, `Skeleton.sum_mul_rpow_prodCharge_pos` — at such shares and
  `r < 0` a box `[0, y]` mapped into itself; at every `r`, continuity on the nonnegative states, a
  nonnegative value and a positive denominator.
* `Skeleton.rungOp_le_mul_prodCharge`, `Skeleton.exists_shareRatio_le` — at `r ≤ −1` the operator at
  a rule is at most `c` times every production charge of the rule, for `c` at least every ratio
  `Σ_p m_p / m_q`; such a constant exists.

## Modeling decisions

* The operator is `rungOp γ equalShares r`, the mean-shape operator at the power shape
  `u ↦ u^r` with every share one, and `rungOp γ m r` in the last section; the charge `γ` is general,
  positive on every production.
* Brouwer's theorem is the cube form: a self-map of a box `[a, b]` in `ι → ℝ`, continuous on
  the box, has a fixed point in it. `BrouwerCube` quantifies it over every finite index type in
  the universe of the rule type, so that it applies to the state space `V → ℝ`; it is proved by
  the box form in `PricedGrammars.Classical.Topology.BrouwerCube`, whose index type is any
  `Finite` type.
* The box is `[0, rungBox γ]`: at a nonnegative state every production charge is at least its
  charge, hence positive, which makes the operator continuous there and keeps it nonnegative; the
  upper corner is built by productive depth (`Skeleton.depth`) through the witness
  production of `Skeleton.exists_witness_production`, whose referenced rules lie at smaller
  productive depth, together with the `n·min` bound.

## Scope

* Existence only: no uniqueness, no minimality and no convergence of an iteration is claimed.
* The shares are positive; where a share is zero nothing is stated.
* The box is a crude explicit bound, exponential in the productive depth; nothing is claimed about
  its sharpness.
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

universe u

/-- **Brouwer's fixed-point theorem in cube form**: on every finite index type in universe `u`, a
map continuous on the box `[a, b]` of `ι → ℝ` and mapping it into itself has a fixed point in it.
This is the proposition; `brouwerCube` proves it. -/
def BrouwerCube : Prop :=
  ∀ (ι : Type u) [Fintype ι] (a b : ι → ℝ), a ≤ b → ∀ f : (ι → ℝ) → (ι → ℝ),
    ContinuousOn f (Set.Icc a b) → Set.MapsTo f (Set.Icc a b) (Set.Icc a b) →
      ∃ x ∈ Set.Icc a b, f x = x

namespace Skeleton

variable {V : Type u} [Fintype V] (G : Skeleton V)

/-- **The rung average is at least every lower bound of the production charges.** At a positive
charge and a nonnegative state, at a rule, if `a ≤ γ_x(p)` for every production `p`, then `a` is at
most the equal-share rung-`r` operator at the rule, for every `r`. -/
theorem le_rungOp_of_forall_le {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (r : ℝ) {x : V → ℝ}
    (hx : 0 ≤ x) {R : V} {a : ℝ}
    (ha : ∀ p : G.Production R, a ≤ G.prodCharge γ x p) : a ≤ G.rungOp γ G.equalShares r x R := by
  have hu := G.prodChargeFun_pos_of_nonneg hγ hx R
  have hne : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
  obtain ⟨q⟩ := hne
  have hD : 0 < ∑ p : G.Production R, G.equalShares R p * G.prodCharge γ x p ^ r :=
    Finset.sum_pos (fun p _ => mul_pos one_pos (Real.rpow_pos_of_pos (hu p) r))
      ⟨q, Finset.mem_univ _⟩
  rw [rungOp_apply, le_div_iff₀ hD, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [show G.equalShares R p = 1 from rfl, one_mul, one_mul]
  exact mul_le_mul_of_nonneg_right (ha p) (Real.rpow_pos_of_pos (hu p) r).le

/-- **The rung average lies above the smallest production charge, which lies above its charge.** At
a positive charge and a nonnegative state, at a rule, some production `q` carries the smallest
production charge `γ_x(q)`, and `0 < γ(q) ≤ γ_x(q) ≤` the equal-share rung-`r` operator at the rule,
for every `r`. -/
theorem exists_min_prodCharge_le_rungOp {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (r : ℝ)
    {x : V → ℝ} (hx : 0 ≤ x) {R : V} :
    ∃ q : G.Production R, (∀ p : G.Production R, G.prodCharge γ x q ≤ G.prodCharge γ x p) ∧ 0 < γ R
        q ∧
      γ R q ≤ G.prodCharge γ x q ∧ G.prodCharge γ x q ≤ G.rungOp γ G.equalShares r x R := by
  have hne : (Finset.univ : Finset (G.Production R)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R)))
  obtain ⟨q, -, hq⟩ := Finset.exists_min_image Finset.univ (fun p => G.prodCharge γ x p) hne
  have hmin : ∀ p, G.prodCharge γ x q ≤ G.prodCharge γ x p := fun p => hq p (Finset.mem_univ p)
  refine ⟨q, hmin, hγ R q, ?_, G.le_rungOp_of_forall_le hγ r hx hmin⟩
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))

/-- **The `n·min` bound at and below the harmonic rung.** At a positive charge, a nonnegative state
and `r ≤ −1`, the equal-share rung-`r` operator at a rule `R` is at most its number `n_R` of
productions times the production charge `γ_x(q)` of every production `q` of the rule. -/
theorem rungOp_le_n_mul {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr : r ≤ -1)
    {x : V → ℝ} (hx : 0 ≤ x) {R : V} (q : G.Production R) :
    G.rungOp γ G.equalShares r x R ≤ (G.n R : ℝ) * G.prodCharge γ x q := by
  have hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p :=
    G.prodChargeFun_pos_of_nonneg hγ hx R
  obtain ⟨p₀, hmin, -, -, -⟩ := G.exists_min_prodCharge_le_rungOp hγ r hx
  have hD : 0 < ∑ p : G.Production R, G.equalShares R p * G.prodCharge γ x p ^ r :=
    Finset.sum_pos (fun p _ => mul_pos one_pos (Real.rpow_pos_of_pos (hu p) r))
      ⟨q, Finset.mem_univ _⟩
  set D := ∑ p : G.Production R, G.equalShares R p * G.prodCharge γ x p ^ r with hD_def
  have hterm : ∀ p : G.Production R, G.equalShares R p * G.prodCharge γ x p * G.prodCharge γ x p ^ r
      ≤
      G.prodCharge γ x p₀ * D := fun p => by
    rw [show G.equalShares R p = 1 from rfl, one_mul, mul_comm, ← Real.rpow_add_one (hu p).ne']
    calc G.prodCharge γ x p ^ (r + 1) ≤ G.prodCharge γ x p₀ ^ (r + 1) :=
          Real.rpow_le_rpow_of_nonpos (hu p₀) (hmin p) (by linarith)
      _ = G.prodCharge γ x p₀ * G.prodCharge γ x p₀ ^ r := by
          rw [Real.rpow_add_one (hu p₀).ne', mul_comm]
      _ ≤ G.prodCharge γ x p₀ * D := by
          refine mul_le_mul_of_nonneg_left ?_ (hu p₀).le
          refine (le_of_eq (one_mul _).symm).trans (Finset.single_le_sum (f := fun p =>
            G.equalShares R p * G.prodCharge γ x p ^ r) (fun p _ => ?_) (Finset.mem_univ p₀))
          exact mul_nonneg zero_le_one (Real.rpow_pos_of_pos (hu p) r).le
  rw [rungOp_apply, ← hD_def, div_le_iff₀ hD]
  calc _ ≤ ∑ _p : G.Production R, G.prodCharge γ x p₀ * D := Finset.sum_le_sum fun p _ => hterm p
    _ = (G.n R : ℝ) * G.prodCharge γ x p₀ * D := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]; rfl
    _ ≤ (G.n R : ℝ) * G.prodCharge γ x q * D := by
        gcongr
        exact hmin q

/-- **The box ladder**: `b₀ = 0` and `b_{d+1} = c·(c·(1 + b_d))`, the value the invariant box of
the rung operator takes at productive depth `d`, for a constant `c` dominating every production
count, charge and total multiplicity. -/
def rungBoxLadder (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => c * (c * (1 + rungBoxLadder c d))

theorem rungBoxLadder_succ (c : ℝ) (d : ℕ) :
    rungBoxLadder c (d + 1) = c * (c * (1 + rungBoxLadder c d)) := rfl

/-- The box ladder is nonnegative and nondecreasing in the depth, for `c ≥ 1`. -/
theorem rungBoxLadder_nonneg_monotone {c : ℝ} (hc : 1 ≤ c) :
    (∀ d, 0 ≤ rungBoxLadder c d) ∧ Monotone (rungBoxLadder c) := by
  have hnn : ∀ d, 0 ≤ rungBoxLadder c d := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih => rw [rungBoxLadder_succ]; positivity
  refine ⟨hnn, monotone_nat_of_le_succ fun d => ?_⟩
  have hcc : 1 ≤ c * c := one_le_mul_of_one_le_of_one_le hc hc
  calc rungBoxLadder c d ≤ 1 * (1 + rungBoxLadder c d) := by linarith
    _ ≤ c * c * (1 + rungBoxLadder c d) :=
        mul_le_mul_of_nonneg_right hcc (by linarith [hnn d])
    _ = rungBoxLadder c (d + 1) := by rw [rungBoxLadder_succ, mul_assoc]

/-- **The box constant** `1 + Σ_R (n_R + Σ_p (γ(p) + Σ_S c_p(S)))`, which dominates every production
count, every charge and every total multiplicity at a positive charge. Here `n_R` is the number of
productions of `R` and `c_p(S)` the number of references of `p` to `S`. -/
def rungBoxConst (γ : G.ProdFun) : ℝ :=
  1 + ∑ R, ((G.n R : ℝ) + ∑ p : G.Production R, (γ R p + ∑ S, (G.mult R p S : ℝ)))

/-- At a positive charge the box constant is at least `1`, at least every production count, and at
least the charge plus the number of references, `γ(p) + Σ_S c_p(S)`, of every production `p`. -/
theorem rungBoxConst_bounds {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    1 ≤ G.rungBoxConst γ ∧ (∀ R, (G.n R : ℝ) ≤ G.rungBoxConst γ) ∧
      ∀ R (p : G.Production R), γ R p + ∑ S, (G.mult R p S : ℝ) ≤ G.rungBoxConst γ := by
  have hterm : ∀ R, 0 ≤ (G.n R : ℝ) + ∑ p : G.Production R, (γ R p + ∑ S, (G.mult R p S : ℝ)) :=
    fun R => add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ =>
      add_nonneg (hγ R p).le (Finset.sum_nonneg fun S _ => Nat.cast_nonneg _))
  have hrow : ∀ R, (G.n R : ℝ) + ∑ p : G.Production R, (γ R p + ∑ S, (G.mult R p S : ℝ)) ≤
      G.rungBoxConst γ := fun R => by
    have := Finset.single_le_sum (fun R _ => hterm R) (Finset.mem_univ R)
    rw [rungBoxConst]
    linarith
  have hpnn : ∀ R (p : G.Production R), 0 ≤ γ R p + ∑ S, (G.mult R p S : ℝ) := fun R p =>
    add_nonneg (hγ R p).le (Finset.sum_nonneg fun S _ => Nat.cast_nonneg _)
  refine ⟨?_, fun R => ?_, fun R p => ?_⟩
  · rw [rungBoxConst]
    linarith [Finset.sum_nonneg fun R (_ : R ∈ Finset.univ) => hterm R]
  · linarith [hrow R, Finset.sum_nonneg fun p (_ : p ∈ (Finset.univ : Finset (G.Production R))) =>
      hpnn R p]
  · have h2 := Finset.single_le_sum (f := fun p : G.Production R => γ R p + ∑ S, (G.mult R p S : ℝ))
      (fun p _ => hpnn R p) (Finset.mem_univ p)
    linarith [hrow R, (Nat.cast_nonneg (G.n R) : (0 : ℝ) ≤ _)]

/-- **The invariant box** of the rung operator below the harmonic rung: the state valued
`rungBoxLadder c (depth S)` at `S`, with `c` the box constant. At an unproductive rule the depth is
`0`, and so is the value. -/
def rungBox (γ : G.ProdFun) : V → ℝ := fun S => rungBoxLadder (G.rungBoxConst γ) (G.depth S)

theorem rungBox_nonneg {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) : 0 ≤ G.rungBox γ :=
  fun _ => (rungBoxLadder_nonneg_monotone (G.rungBoxConst_bounds hγ).1).1 _

/-- **The box is invariant at and below the harmonic rung.** On a productive skeleton,
at a positive charge and `r ≤ −1`, the equal-share rung operator maps the box
`[0, rungBox γ]` into itself. -/
theorem rungOp_mapsTo_rungBox (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr : r ≤ -1) :
    Set.MapsTo (G.rungOp γ G.equalShares r) (Set.Icc 0 (G.rungBox γ))
      (Set.Icc 0 (G.rungBox γ)) := by
  intro x hx
  obtain ⟨hc1, hn, hprod⟩ := G.rungBoxConst_bounds hγ
  obtain ⟨hnn, hmono⟩ := rungBoxLadder_nonneg_monotone hc1
  set c := G.rungBoxConst γ with hc_def
  refine ⟨fun R => ?_, fun R => ?_⟩
  · obtain ⟨q, -, hq0, hq1, hq2⟩ := G.exists_min_prodCharge_le_rungOp hγ r hx.1
    simp only [Pi.zero_apply]
    linarith
  · obtain ⟨d, hd⟩ : ∃ d, G.depth R = d + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have hmem := G.mem_prodStage_depth (hG R)
        rw [h0] at hmem
        simp [prodStage] at hmem
    obtain ⟨q, hq⟩ := G.exists_witness_production (hG R)
    have hs : ∑ S, (G.mult R q S : ℝ) * x S ≤ (∑ S, (G.mult R q S : ℝ)) * rungBoxLadder c d := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : G.mult R q S = 0
      · simp [hS]
      · exact mul_le_mul_of_nonneg_left ((hx.2 S).trans
          (hmono (by have := hq S hS; omega))) (Nat.cast_nonneg _)
    have hm : (0 : ℝ) ≤ ∑ S, (G.mult R q S : ℝ) := Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
    have hpq := hprod R q
    have hγc : γ R q ≤ c := by linarith
    have hmc : ∑ S, (G.mult R q S : ℝ) ≤ c := by linarith [(hγ R q).le]
    have huq : G.prodCharge γ x q ≤ c * (1 + rungBoxLadder c d) := by
      change γ R q + ∑ S, (G.mult R q S : ℝ) * x S ≤ c * (1 + rungBoxLadder c d)
      nlinarith [hnn d]
    have hu : 0 < G.prodCharge γ x q := G.prodChargeFun_pos_of_nonneg hγ hx.1 R q
    calc G.rungOp γ G.equalShares r x R ≤ (G.n R : ℝ) * G.prodCharge γ x q :=
          G.rungOp_le_n_mul hγ hr hx.1 q
      _ ≤ c * (c * (1 + rungBoxLadder c d)) :=
          mul_le_mul (hn R) huq hu.le (by linarith)
      _ = G.rungBox γ R := by rw [rungBox, hd, rungBoxLadder_succ]

/-- **Continuity of the rung operator on nonnegative states.** At a positive
charge, the equal-share rung-`r` operator is continuous on the nonnegative orthant, for
every `r`. -/
theorem continuousOn_rungOp {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (r : ℝ) : ContinuousOn (G.rungOp γ G.equalShares r) {x | 0 ≤ x} := by
  refine continuousOn_pi.mpr fun R => ?_
  have hcm : ∀ p : G.Production R, Continuous fun x : V → ℝ => G.prodCharge γ x p := fun p =>
    continuous_const.add (continuous_finsetSum _ fun S _ =>
      continuous_const.mul (continuous_apply S))
  have hpow : ∀ p : G.Production R, ContinuousOn (fun x : V → ℝ => G.prodCharge γ x p ^ r)
      {x | 0 ≤ x} := fun p =>
    (hcm p).continuousOn.rpow_const fun x hx =>
      Or.inl (G.prodChargeFun_pos_of_nonneg hγ hx R p).ne'
  simp only [rungOp_apply]
  refine ContinuousOn.div ?_ ?_ fun x hx => ?_
  · exact continuousOn_finsetSum _ fun p _ =>
      (continuousOn_const.mul (hcm p).continuousOn).mul (hpow p)
  · exact continuousOn_finsetSum _ fun p _ => continuousOn_const.mul (hpow p)
  · obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (G.n_pos R)
    exact (Finset.sum_pos (fun p _ => mul_pos one_pos (Real.rpow_pos_of_pos
      (G.prodChargeFun_pos_of_nonneg hγ hx R p) r)) ⟨q, Finset.mem_univ _⟩).ne'

/-- **A rung fixed point below the harmonic rung, given Brouwer.** Assuming Brouwer's theorem in
cube form, on a productive skeleton, at a charge positive on every production and
every `r < −1`, the equal-share rung operator has a nonnegative fixed point. -/
theorem exists_rungOp_fixedPoint_of_lt_neg_one_of_brouwerCube (hB : BrouwerCube.{u})
    (hG : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr : r < -1) :
    ∃ x : V → ℝ, 0 ≤ x ∧ G.rungOp γ G.equalShares r x = x := by
  obtain ⟨x, hx, hfix⟩ := hB V 0 (G.rungBox γ) (G.rungBox_nonneg hγ)
    (G.rungOp γ G.equalShares r)
    ((G.continuousOn_rungOp hγ r).mono fun x hx => hx.1)
    (G.rungOp_mapsTo_rungBox hG hγ hr.le)
  exact ⟨x, hx.1, hfix⟩

/-- **A rung fixed point at every negative rung, given Brouwer.** Assuming Brouwer's theorem in
cube form, on a productive skeleton, at a charge positive on every production and
every `r < 0`, the equal-share rung operator has a nonnegative fixed point. -/
theorem exists_rungOp_fixedPoint_of_neg_of_brouwerCube (hB : BrouwerCube.{u})
    (hG : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr : r < 0) :
    ∃ x : V → ℝ, 0 ≤ x ∧ G.rungOp γ G.equalShares r x = x := by
  rcases lt_or_ge r (-1) with h | h
  · exact G.exists_rungOp_fixedPoint_of_lt_neg_one_of_brouwerCube hB hG hγ h
  · exact G.exists_rungOp_fixedPoint hG hγ h hr

end Skeleton

/-- **Brouwer's theorem in cube form holds**, by the general theorem
`ContinuousOn.exists_fixedPoint_Icc` of `PricedGrammars.Classical.Topology.BrouwerCube` (Kuhn's
cubical lemma). -/
theorem brouwerCube : BrouwerCube.{u} :=
  fun _ _ _ _ hab _ hf hm => ContinuousOn.exists_fixedPoint_Icc hab hf hm

namespace Skeleton

variable {V : Type u} [Fintype V] (G : Skeleton V)

/-- **A rung fixed point below the harmonic rung.** On a productive skeleton, at a
charge positive on every production and every `r < −1`, the equal-share rung operator has a
nonnegative fixed point. -/
theorem exists_rungOp_fixedPoint_of_lt_neg_one (hG : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr : r < -1) :
    ∃ x : V → ℝ, 0 ≤ x ∧ G.rungOp γ G.equalShares r x = x :=
  G.exists_rungOp_fixedPoint_of_lt_neg_one_of_brouwerCube brouwerCube hG hγ hr

/-- **A rung fixed point at every negative rung.** On a productive skeleton, at a
charge positive on every production and every `r < 0`, the equal-share rung operator has a
nonnegative fixed point. -/
theorem exists_rungOp_fixedPoint_of_neg (hG : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr : r < 0) :
    ∃ x : V → ℝ, 0 ≤ x ∧ G.rungOp γ G.equalShares r x = x :=
  G.exists_rungOp_fixedPoint_of_neg_of_brouwerCube brouwerCube hG hγ hr

end Skeleton

end PricedGrammars

namespace PricedGrammars.Skeleton

/-! ### Any positive shares -/

section Shares

universe u

variable {V : Type u} [Fintype V] (G : Skeleton V) {γ m : G.ProdFun}

/-- The denominator of the rung operator is positive, at a positive charge, positive unnormalised
shares and a nonnegative state. -/
theorem sum_mul_rpow_prodCharge_pos (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (r : ℝ) {x : V → ℝ} (hx : 0 ≤ x) (R : V) :
    0 < ∑ p : G.Production R, m R p * G.prodCharge γ x p ^ r := by
  obtain ⟨q⟩ : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (G.n_pos R)
  exact Finset.sum_pos (fun p _ => mul_pos (hm R p) (Real.rpow_pos_of_pos
    (G.prodChargeFun_pos_of_nonneg hγ hx R p) r)) ⟨q, Finset.mem_univ _⟩

/-- The rung operator at positive unnormalised shares keeps the nonnegative states, at a positive
charge. -/
theorem rungOp_nonneg_shares (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (r : ℝ)
    {x : V → ℝ} (hx : 0 ≤ x) : 0 ≤ G.rungOp γ m r x := fun R => by
  have hu := G.prodChargeFun_pos_of_nonneg hγ hx R
  rw [rungOp_apply]
  exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hm R p).le (hu p).le)
    (Real.rpow_pos_of_pos (hu p) r).le) (G.sum_mul_rpow_prodCharge_pos hγ hm r hx R).le

/-- **An upper bound at and below the harmonic rung.** At a positive charge, positive unnormalised
shares, a nonnegative state and `r ≤ −1`, if `Σ_p m_p ≤ c · m_q` for every production `q` of the
rule `R`, then the rung operator at `R` is at most `c` times the production charge of every
production of `R`. -/
theorem rungOp_le_mul_prodCharge (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {r : ℝ} (hr : r ≤ -1) {x : V → ℝ} (hx : 0 ≤ x) {R : V} {c : ℝ}
    (hc : ∀ q, ∑ p, m R p ≤ c * m R q) (q : G.Production R) :
    G.rungOp γ m r x R ≤ c * G.prodCharge γ x q := by
  have hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p := G.prodChargeFun_pos_of_nonneg hγ hx R
  have hD := G.sum_mul_rpow_prodCharge_pos hγ hm r hx R
  have hc0 : 0 ≤ c := by
    have h := (Finset.sum_nonneg fun p _ => (hm R p).le).trans (hc q)
    exact nonneg_of_mul_nonneg_left h (hm R q)
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ (fun p => G.prodCharge γ x p)
    ⟨q, Finset.mem_univ q⟩
  have hmin : ∀ p, G.prodCharge γ x p₀ ≤ G.prodCharge γ x p := fun p => hp₀ p (Finset.mem_univ p)
  have hr0 := Real.rpow_pos_of_pos (hu p₀) r
  rw [rungOp_apply, div_le_iff₀ hD]
  calc ∑ p, m R p * G.prodCharge γ x p * G.prodCharge γ x p ^ r
      ≤ ∑ p, m R p * (G.prodCharge γ x p₀ * G.prodCharge γ x p₀ ^ r) :=
        Finset.sum_le_sum fun p _ => by
          rw [mul_assoc, mul_comm (G.prodCharge γ x p), mul_comm (G.prodCharge γ x p₀),
            ← Real.rpow_add_one (hu p).ne', ← Real.rpow_add_one (hu p₀).ne']
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hu p₀) (hmin p)
            (by linarith)) (hm R p).le
    _ = (∑ p, m R p) * (G.prodCharge γ x p₀ * G.prodCharge γ x p₀ ^ r) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ c * m R p₀ * (G.prodCharge γ x p₀ * G.prodCharge γ x p₀ ^ r) :=
        mul_le_mul_of_nonneg_right (hc p₀) (mul_pos (hu p₀) hr0).le
    _ = c * G.prodCharge γ x p₀ * (m R p₀ * G.prodCharge γ x p₀ ^ r) := by ring
    _ ≤ c * G.prodCharge γ x q * ∑ p, m R p * G.prodCharge γ x p ^ r :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hmin q) hc0)
          (Finset.single_le_sum (f := fun p => m R p * G.prodCharge γ x p ^ r) (fun p _ =>
            (mul_pos (hm R p) (Real.rpow_pos_of_pos (hu p) r)).le) (Finset.mem_univ p₀))
          (mul_pos (hm R p₀) hr0).le (mul_nonneg hc0 (hu q).le)

/-- A constant `c ≥ 1` dominating the ratios `Σ_p m_p / m_q` and the numbers `γ(q) + Σ_S c_q(S)`,
at positive unnormalised shares. -/
theorem exists_shareRatio_le (γ : G.ProdFun) (hm : G.IsUnnormalizedShares m) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ R (q : G.Production R), ∑ p, m R p ≤ c * m R q ∧
      γ R q + ∑ S, (G.mult R q S : ℝ) ≤ c := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun e : (Σ R : V, G.Production R) =>
    max ((∑ p, m e.1 p) / m e.1 e.2) (γ e.1 e.2 + ∑ S, (G.mult e.1 e.2 S : ℝ))).bddAbove
  refine ⟨max 1 b, le_max_left _ _, fun R q => ?_⟩
  have h := (hb ⟨⟨R, q⟩, rfl⟩).trans (le_max_right 1 b)
  have h1 := (le_max_left _ _).trans h
  exact ⟨(div_le_iff₀ (hm R q)).1 h1, (le_max_right _ _).trans h⟩

/-- **An invariant box.** On a productive skeleton, at a charge positive on every production,
positive unnormalised shares and every `r < 0`, some nonnegative state `y` has its box `[0, y]`
mapped into itself by the rung operator. -/
theorem exists_rungOp_mapsTo_box (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {r : ℝ} (hr : r < 0) :
    ∃ y : V → ℝ, 0 ≤ y ∧ Set.MapsTo (G.rungOp γ m r) (Set.Icc 0 y) (Set.Icc 0 y) := by
  obtain ⟨c, hc1, hc⟩ := G.exists_shareRatio_le γ hm
  have hc0 : 0 < c := one_pos.trans_le hc1
  -- a production charge is at most `c (1 + b)` where the referenced states are at most `b ≥ 0`
  have hcharge : ∀ {x : V → ℝ} {R : V} (p : G.Production R) {b : ℝ}, 0 ≤ b →
      (∀ S, G.mult R p S ≠ 0 → x S ≤ b) → G.prodCharge γ x p ≤ c * (1 + b) := by
    intro x R p b hb hx
    have hs : ∑ S, (G.mult R p S : ℝ) * x S ≤ (∑ S, (G.mult R p S : ℝ)) * b := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · exact mul_le_mul_of_nonneg_left (hx S hS) (Nat.cast_nonneg _)
    have hs0 : (0 : ℝ) ≤ ∑ S, (G.mult R p S : ℝ) := Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
    have h1 := (hc R p).2
    have h2 := (hγ R p).le
    change γ R p + ∑ S, (G.mult R p S : ℝ) * x S ≤ c * (1 + b)
    have h3 : (∑ S, (G.mult R p S : ℝ)) * b ≤ c * b := mul_le_mul_of_nonneg_right (by linarith) hb
    linarith
  have hdepth : ∀ R, ∃ d, G.depth R = d + 1 := fun R =>
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hmem := G.mem_prodStage_depth (hG R)
      rw [h0] at hmem
      simp [prodStage] at hmem
  rcases le_total r (-1) with hr1 | hr1
  · obtain ⟨hnn, hmono⟩ := rungBoxLadder_nonneg_monotone hc1
    refine ⟨fun S => rungBoxLadder c (G.depth S), fun S => hnn _, fun x hx =>
      ⟨G.rungOp_nonneg_shares hγ hm r hx.1, fun R => ?_⟩⟩
    obtain ⟨d, hd⟩ := hdepth R
    obtain ⟨q, hq⟩ := G.exists_witness_production (hG R)
    refine (G.rungOp_le_mul_prodCharge hγ hm hr1 hx.1 (fun q => (hc R q).1) q).trans ?_
    change _ ≤ rungBoxLadder c (G.depth R)
    rw [hd, rungBoxLadder_succ]
    exact mul_le_mul_of_nonneg_left (hcharge q (hnn d) fun S hS =>
      (hx.2 S).trans (hmono (by have := hq S hS; omega))) hc0.le
  · obtain ⟨t, ht, htD⟩ := exists_rungLadder_le hc0 hr (Fintype.card V)
    obtain ⟨hnn, hmono⟩ := rungLadder_nonneg_monotone hc0 ht hr.le
    refine ⟨fun S => rungLadder c r t (G.depth S), fun S => hnn _, fun x hx =>
      ⟨G.rungOp_nonneg_shares hγ hm r hx.1, fun R => ?_⟩⟩
    obtain ⟨d, hd⟩ := hdepth R
    obtain ⟨q, hq⟩ := G.exists_witness_production (hG R)
    have hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p :=
      G.prodChargeFun_pos_of_nonneg hγ hx.1 R
    have hup : ∀ p : G.Production R, G.prodCharge γ x p ≤ c * (1 + t) := fun p =>
      hcharge p ht fun S _ => (hx.2 S).trans ((hmono (G.depth_le_card (hG S))).trans htD)
    have huq : G.prodCharge γ x q ≤ c * (1 + rungLadder c r t d) :=
      hcharge q (hnn d) fun S hS => (hx.2 S).trans (hmono (by have := hq S hS; omega))
    have hA : 0 < c * (1 + t) := mul_pos hc0 (by linarith)
    have hB : 0 < c * (1 + rungLadder c r t d) := mul_pos hc0 (by linarith [hnn d])
    have hA' := Real.rpow_nonneg hA.le (r + 1)
    have hB' := Real.rpow_pos_of_pos hB r
    change _ ≤ rungLadder c r t (G.depth R)
    rw [hd, rungLadder_succ, rungOp_apply, div_le_div_iff₀
      (G.sum_mul_rpow_prodCharge_pos hγ hm r hx.1 R) hB']
    have hnum : ∑ p, m R p * G.prodCharge γ x p * G.prodCharge γ x p ^ r ≤
        c * m R q * (c * (1 + t)) ^ (r + 1) :=
      calc _ ≤ ∑ p, m R p * (c * (1 + t)) ^ (r + 1) := Finset.sum_le_sum fun p _ => by
              rw [mul_assoc, mul_comm (G.prodCharge γ x p), ← Real.rpow_add_one (hu p).ne']
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu p).le (hup p) (by linarith))
                (hm R p).le
        _ = (∑ p, m R p) * (c * (1 + t)) ^ (r + 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hc R q).1 hA'
    have hden : m R q * (c * (1 + rungLadder c r t d)) ^ r ≤
        ∑ p, m R p * G.prodCharge γ x p ^ r :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hu q) huq hr.le) (hm R q).le).trans
        (Finset.single_le_sum (f := fun p => m R p * G.prodCharge γ x p ^ r) (fun p _ =>
          (mul_pos (hm R p) (Real.rpow_pos_of_pos (hu p) r)).le) (Finset.mem_univ q))
    calc _ ≤ c * m R q * (c * (1 + t)) ^ (r + 1) * (c * (1 + rungLadder c r t d)) ^ r :=
          mul_le_mul_of_nonneg_right hnum hB'.le
      _ = c * (c * (1 + t)) ^ (r + 1) * (m R q * (c * (1 + rungLadder c r t d)) ^ r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (mul_nonneg hc0.le hA')

/-- **Continuity on the nonnegative states**: at a positive charge and positive unnormalised shares
the rung operator is continuous on the nonnegative orthant, for every `r`. -/
theorem continuousOn_rungOp_shares (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (r : ℝ) : ContinuousOn (G.rungOp γ m r) {x | 0 ≤ x} := by
  refine continuousOn_pi.mpr fun R => ?_
  have hcm : ∀ p : G.Production R, Continuous fun x : V → ℝ => G.prodCharge γ x p := fun p =>
    continuous_const.add (continuous_finsetSum _ fun S _ =>
      continuous_const.mul (continuous_apply S))
  have hpow : ∀ p : G.Production R, ContinuousOn (fun x : V → ℝ => G.prodCharge γ x p ^ r)
      {x | 0 ≤ x} := fun p =>
    (hcm p).continuousOn.rpow_const fun x hx =>
      Or.inl (G.prodChargeFun_pos_of_nonneg hγ hx R p).ne'
  simp only [rungOp_apply]
  refine ContinuousOn.div ?_ ?_ fun x hx => (G.sum_mul_rpow_prodCharge_pos hγ hm r hx R).ne'
  · exact continuousOn_finsetSum _ fun p _ =>
      (continuousOn_const.mul (hcm p).continuousOn).mul (hpow p)
  · exact continuousOn_finsetSum _ fun p _ => continuousOn_const.mul (hpow p)

/-- **A rung fixed point at every negative rung, at general shares.** On a productive skeleton, at a
charge positive on every production, positive unnormalised shares and every `r < 0`, the rung
operator has a nonnegative fixed point. -/
theorem exists_rungOp_fixedPoint_of_neg_shares (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {r : ℝ} (hr : r < 0) :
    ∃ x : V → ℝ, 0 ≤ x ∧ G.rungOp γ m r x = x := by
  obtain ⟨y, hy, hmap⟩ := G.exists_rungOp_mapsTo_box hG hγ hm hr
  obtain ⟨x, hx, hfix⟩ := brouwerCube V 0 y hy (G.rungOp γ m r)
    ((G.continuousOn_rungOp_shares hγ hm r).mono fun x hx => hx.1) hmap
  exact ⟨x, hx.1, hfix⟩

end Shares

end PricedGrammars.Skeleton
