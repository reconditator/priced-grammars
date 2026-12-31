/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.Divergence

/-!
# Divergence off the productive set, at a general charge and general shares

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`
(`Skeleton.chargedPhiAtShares`, production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`) is
iterated along a schedule by `Skeleton.chargedIter`. This file shows that a single
non-productive rule rules out every nonnegative fixed point, and that at every non-productive rule
the scheduled iteration from any nonnegative start tends to `+∞`, under every fair schedule, at
every positive charge and every share vector.

## Main results

* `Skeleton.add_le_chargedPhiAtShares_of_not_isProductive` — the quantitative step: if
  `x ≥ 0` everywhere and `x ≥ a ≥ 0` on the non-productive rules, then `Φ_{γ,m}(x) ≥ c + a`
  at every non-productive rule, for a charge floor `c > 0` and positive unnormalised shares with
  `Σ_p m_p ≤ n_R`.
* `Skeleton.exists_le_chargedIter_of_sum_le` — under a fair schedule, for every `k`, beyond some
  time every non-productive coordinate is at least `k·c`.
* `Skeleton.tendsto_chargedIter_atTop_of_sum_le`,
  `Skeleton.tendsto_chargedIter_atTop_of_not_isProductive` — divergence to `+∞` at every
  non-productive rule, under every fair schedule, from every nonnegative start.
* `Skeleton.not_exists_isNonnegFixedPoint_of_sum_le`,
  `Skeleton.not_exists_isNonnegFixedPoint_of_not_isProductive` — a non-productive rule
  excludes every nonnegative fixed point.

## Modeling decisions

* **No monotonicity of the iteration is used.** The start is an arbitrary nonnegative state,
  so the orbit need not be monotone; the proof carries instead the invariant "from some time
  on, every non-productive coordinate is at least `k·c`", advanced by one charge floor `c` per
  fairness window. A fixed point then yields a constant orbit, which contradicts divergence;
  no separate minimum argument is needed.
* **Shares enter only through `Σ_p m_p ≤ n_R` at non-productive rules and positivity.** The
  `_of_sum_le` forms carry exactly these; the `_of_not_isProductive` forms read them off a share
  vector (`Skeleton.IsShareVector`), where the sum is the out-degree.
* **The charge enters only through a positive floor**, obtained from positivity by
  `Skeleton.IsPositiveCharge.exists_floor`; the `cost` field is never read.

## Scope

Only the non-productive side is treated: nothing here is claimed about convergence, fixed
points or bounds at a productive skeleton. The results hold at every rule type, every positive
charge, every positive unnormalised share vector with `Σ_p m_p ≤ n_R` at non-productive rules (so
every share vector), every fair schedule and every nonnegative start. No probability row is formed.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The quantitative step -/

/-- **The quantitative step at a non-productive rule.** Let `c > 0` bound the charge of every
production of `R` from below, let the unnormalised shares be positive with `Σ_p m_p ≤ n_R`, and let
`x` be nonnegative with `x ≥ a ≥ 0` on the non-productive rules. Then `c + a ≤ Φ_{γ,m}(x)(R)` at the
non-productive rule `R`. -/
lemma add_le_chargedPhiAtShares_of_not_isProductive {γ m : ∀ R, G.Production R → ℝ}
    (hm : ∀ R p, 0 < m R p) {R : V} (hsum : ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) {c a : ℝ}
    (hc : 0 < c) (hγ : ∀ p : G.Production R, c ≤ γ R p) (ha : 0 ≤ a) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (hD : ∀ S, ¬ G.IsProductive S → a ≤ x S)
    (hR : ¬ G.IsProductive R) : c + a ≤ G.chargedPhiAtShares γ m x R := by
  have hb : 0 < c + a := by linarith
  have hw : ∀ p : G.Production R, c + a ≤ G.prodCharge γ x p := by
    intro p
    obtain ⟨S, hS, hSD⟩ := G.exists_unproductive_reference hR p
    have h1 := add_le_prodCharge hx (hγ p) hS
    have h2 := hD S hSD
    linarith
  have hwpos : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p => lt_of_lt_of_le hb (hw p)
  have hD0 := sum_mul_inv_prodCharge_pos (G := G) (γ := γ) (x := x) hm hwpos
  have hle : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ ≤ (G.n R : ℝ) * (c + a)⁻¹ := by
    calc ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
        ≤ ∑ p : G.Production R, m R p * (c + a)⁻¹ :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (inv_anti₀ hb (hw p)) (hm R p).le
      _ = (∑ p : G.Production R, m R p) * (c + a)⁻¹ := by rw [Finset.sum_mul]
      _ ≤ (G.n R : ℝ) * (c + a)⁻¹ :=
          mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hb.le)
  rw [chargedPhiAtShares_apply, le_div_iff₀ hD0]
  calc (c + a) * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ (c + a) * ((G.n R : ℝ) * (c + a)⁻¹) := mul_le_mul_of_nonneg_left hle hb.le
    _ = (G.n R : ℝ) := by field_simp

/-- **The rise at a non-productive rule, at unnormalised shares**: at a positive charge and positive
unnormalised shares with `Σ_p m_p ≤ n_R` at the non-productive rule `R`, if `x ≥ 0` and `μ` bounds
`x` from below on the non-productive rules, then `Φ_{γ,m}(x)(R) ≥ μ + n_R·γ_min / Σ_p m_p`, with
`γ_min` the least charge. -/
theorem add_mul_leastCharge_div_sum_le_chargedPhiAtShares {γ m : ∀ R, G.Production R → ℝ}
    [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 < m R p) {R : V}
    (hsum : ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {μ : ℝ}
    (hμ : ∀ S, ¬ G.IsProductive S → μ ≤ x S) (hR : ¬ G.IsProductive R) :
    μ + (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤ G.chargedPhiAtShares γ m x R
        := by
  have := G.nonempty R
  have hM : 0 < ∑ p : G.Production R, m R p :=
    Finset.sum_pos (fun p _ => hm R p) Finset.univ_nonempty
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have ha : 0 ≤ max μ 0 := le_max_right _ _
  have hfloor := mul_div_sum_le_chargedPhiAtShares (γ := γ) (x := x) hm
    (L := G.leastCharge γ + max μ 0) (add_pos_of_pos_of_nonneg hc ha) fun p => by
      obtain ⟨S, hS, hSnp⟩ := G.exists_unproductive_reference hR p
      have h1 := add_le_prodCharge hx (leastCharge_le γ R p) hS
      have h2 : max μ 0 ≤ x S := max_le (hμ S hSnp) (hx S)
      linarith
  have hna : max μ 0 ≤ (G.n R : ℝ) * max μ 0 / ∑ p : G.Production R, m R p := by
    rw [le_div_iff₀ hM, mul_comm]
    exact mul_le_mul_of_nonneg_right hsum ha
  calc μ + (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p)
      ≤ (G.n R : ℝ) * max μ 0 / (∑ p : G.Production R, m R p)
          + (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) := by
        have := le_max_left μ 0
        linarith
    _ = (G.n R : ℝ) * (G.leastCharge γ + max μ 0) / (∑ p : G.Production R, m R p) := by ring
    _ ≤ G.chargedPhiAtShares γ m x R := hfloor

/-! ### The scheduled iteration -/

section Iteration

variable [DecidableEq V] {γ m : ∀ R, G.Production R → ℝ}

/-- **One fairness window advances the floor by the charge floor.** If from time `T` on every
non-productive coordinate is at least `a ≥ 0`, and the non-productive rule `R` is scheduled at a
time `s ≥ T`, then from time `s + 1` on the coordinate `R` is at least `c + a`. Here `c > 0` bounds
the charge from below, the shares are positive with `Σ_p m_p ≤ n_R` at non-productive rules, and the
start is nonnegative. -/
lemma add_le_chargedIter_of_mem (hm : ∀ R p, 0 < m R p)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) {c a : ℝ}
    (hc : 0 < c) (hγ : ∀ R (p : G.Production R), c ≤ γ R p) (ha : 0 ≤ a) (U : ℕ → Finset V)
    {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) {T : ℕ}
    (hT : ∀ t, T ≤ t → ∀ S, ¬ G.IsProductive S → a ≤ G.chargedIter γ m U x₀ t S)
    {R : V} (hR : ¬ G.IsProductive R) {s : ℕ} (hs : T ≤ s) (hRs : R ∈ U s) :
    ∀ t, s + 1 ≤ t → c + a ≤ G.chargedIter γ m U x₀ t R := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => hc.le.trans (hγ R p)
  have hstep : ∀ t, T ≤ t → c + a ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R :=
    fun t ht => add_le_chargedPhiAtShares_of_not_isProductive hm (hsum R hR) hc (hγ R) ha
      (chargedIter_nonneg (fun R p => (hm R p).le) hγ0 U hx₀ t) (hT t ht) hR
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
      rw [chargedIter_succ, if_pos hRs]
      exact hstep s hs
  | succ t ht ih =>
      rw [chargedIter_succ]
      split_ifs
      · exact hstep t (by omega)
      · exact ih

/-- **The floor grows without bound.** At a charge floor `c > 0`, positive unnormalised shares with
`Σ_p m_p ≤ n_R` at non-productive rules, a fair schedule and a nonnegative start, for every `k`
there is a time beyond which every non-productive coordinate is at least `k·c`. -/
theorem exists_le_chargedIter_of_sum_le (hm : ∀ R p, 0 < m R p)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) {c : ℝ}
    (hc : 0 < c) (hγ : ∀ R (p : G.Production R), c ≤ γ R p) {U : ℕ → Finset V} (hU : IsFair U)
    {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) (k : ℕ) :
    ∃ T, ∀ t, T ≤ t → ∀ R, ¬ G.IsProductive R → (k : ℝ) * c ≤ G.chargedIter γ m U x₀ t R := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => hc.le.trans (hγ R p)
  induction k with
  | zero =>
      refine ⟨0, fun t _ R _ => ?_⟩
      rw [Nat.cast_zero, zero_mul]
      exact chargedIter_nonneg (fun R p => (hm R p).le) hγ0 U hx₀ t R
  | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      choose f hf using fun R => hU R T
      refine ⟨Finset.univ.sup fun R => f R + 1, fun t ht R hR => ?_⟩
      have hle : f R + 1 ≤ t :=
        le_trans (Finset.le_sup (f := fun R => f R + 1) (Finset.mem_univ R)) ht
      have h := add_le_chargedIter_of_mem hm hsum hc hγ
        (mul_nonneg (Nat.cast_nonneg k) hc.le) U hx₀ hT hR (hf R).1 (hf R).2 t hle
      push_cast
      linarith

/-- **Divergence for fair schedules, at a general charge.** At a positive charge, positive
unnormalised shares with `Σ_p m_p ≤ n_R` at non-productive rules, a fair schedule and a nonnegative
start, the scheduled iteration tends to `+∞` at every non-productive rule. -/
theorem tendsto_chargedIter_atTop_of_sum_le (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R p, 0 < m R p)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    {U : ℕ → Finset V} (hU : IsFair U) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) {R : V}
    (hR : ¬ G.IsProductive R) :
    Tendsto (fun t => G.chargedIter γ m U x₀ t R) atTop atTop := by
  obtain ⟨c, hc, hcγ⟩ := hγ.exists_floor
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (b / c)
  obtain ⟨T, hT⟩ := exists_le_chargedIter_of_sum_le hm hsum hc hcγ hU hx₀ k
  refine eventually_atTop.mpr ⟨T, fun t ht => ?_⟩
  have hbk : b ≤ (k : ℝ) * c := (div_le_iff₀ hc).mp hk
  exact hbk.trans (hT t ht R hR)

/-- **Divergence for fair schedules, at a share vector.** At a positive charge and a share
vector, the scheduled iteration from a nonnegative start tends to `+∞` at every non-productive
rule, under every fair schedule. -/
theorem tendsto_chargedIter_atTop_of_not_isProductive (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {U : ℕ → Finset V} (hU : IsFair U) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) {R : V} (hR : ¬ G.IsProductive R) :
    Tendsto (fun t => G.chargedIter γ m U x₀ t R) atTop atTop :=
  tendsto_chargedIter_atTop_of_sum_le hγ hm.1
    (fun S _ => (hm.2 S).le) hU hx₀ hR

end Iteration

/-! ### Fixed points -/

section FixedPoint

variable {γ m : ∀ R, G.Production R → ℝ}

/-- **No fixed point off the productive set, at a general charge.** At a positive charge and
positive unnormalised shares with `Σ_p m_p ≤ n_R` at non-productive rules, a skeleton with a
non-productive rule has no nonnegative fixed point of `Φ_{γ,m}`. -/
theorem not_exists_isNonnegFixedPoint_of_sum_le (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R p, 0 < m R p)
    (hsum : ∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) {R : V}
    (hR : ¬ G.IsProductive R) : ¬ ∃ Γ, G.IsNonnegFixedPoint γ m Γ := by
  classical
  rintro ⟨Γ, hΓ⟩
  have h := tendsto_chargedIter_atTop_of_sum_le hγ hm hsum
    (isFair_const_univ (V := V)) hΓ.1 hR
  simp only [chargedIter_of_isNonnegFixedPoint hΓ] at h
  exact not_tendsto_const_atTop (Γ R) atTop h

/-- **No fixed point off the productive set, at a share vector.** At a positive charge and a
share vector, a skeleton with a non-productive rule has no nonnegative fixed point of
`Φ_{γ,m}`. -/
theorem not_exists_isNonnegFixedPoint_of_not_isProductive (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {R : V} (hR : ¬ G.IsProductive R) :
    ¬ ∃ Γ, G.IsNonnegFixedPoint γ m Γ :=
  not_exists_isNonnegFixedPoint_of_sum_le hγ hm.1
    (fun S _ => (hm.2 S).le) hR

end FixedPoint

end Skeleton

end PricedGrammars
