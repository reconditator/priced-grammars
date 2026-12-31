/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.TangentCalculus
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# Newton–policy iteration on a countable skeleton

On a countable skeleton, at a charge `γ` and unnormalised shares `m`, the *Newton–policy step* at
a vector `x` is `x⁺ = Σ_k D_x^k Φ^lin_x(0)`: the solution of the tangent linearisation
`z = Φ^lin_x(z)` with `(I − D_x)⁻¹` read as the Neumann series, i.e. the potential of the tangent
constant under the tangent map (`PricedGrammars/Countable/TangentCalculus.lean`). At every
supersolution `x` finite at every rule the series converges and `x⁺ ≤ Φ_m(x) ≤ x`; the step is again
a supersolution (by the envelope `Φ_m ≤ Φ^lin_x` at the rules where `Φ_m(x)` is positive, by
monotonicity where it vanishes), so the least fixed point lies below it with no uniqueness used.
From such an `x` the iterates `x_{j+1} = x_j⁺` decrease to a fixed point, which under a charge
floor at share scale at most one is the least fixed point `Γ̄_m`. At a charge positive on every
production and where `Γ̄_m` is finite at every rule, the error of a step is exact,
`x⁺ = Γ̄_m + Σ_k D_x^k src_x` with the error source `src_x`; and the cut-open bracket
`Σ_{k<N} D_x^k Φ^lin_x(0) + D_x^N x` is a supersolution at every depth `N`.

## Main definitions

* `CountableSkeleton.newtonStep` — the Newton–policy step `x⁺ = Σ_k D_x^k Φ^lin_x(0)`.
* `CountableSkeleton.newtonIter` — the Newton–policy iteration `x_j`.
* `CountableSkeleton.errorSource` — the error source `src_x` of `x` against a reference `Γ`.

## Main results

Every statement is at unnormalised shares (positive and finite at every production).

* `CountableSkeleton.newtonStep_le_chargedPhiAtShares`, `CountableSkeleton.newtonStep_le_self` —
  at a supersolution `x` finite at every rule, `x⁺ ≤ Φ_m(x) ≤ x`.
* `CountableSkeleton.isSupersolution_newtonStep` — under the same hypotheses `Φ_m(x⁺) ≤ x⁺`.
* `CountableSkeleton.chargedLfp_le_newtonStep` — under the same hypotheses `Γ̄_m ≤ x⁺`.
* `CountableSkeleton.tendsto_tangentMap_pow_smul_newtonStep` — under the same hypotheses
  `(D_x^n x⁺)(R) → 0` at every rule.
* `CountableSkeleton.newtonIter_succ_le`, `CountableSkeleton.antitone_newtonIter`,
  `CountableSkeleton.chargedLfp_le_newtonIter` — from a supersolution finite at every
  rule the iterates decrease, `x_{j+1} ≤ Φ_m(x_j) ≤ x_j`, and stay above `Γ̄_m`.
* `CountableSkeleton.newtonIter_tendsto_fixed` — under the same hypotheses the iterates converge
  at every rule to `⨅_j x_j`, a fixed point of the charged operator, finite and above `Γ̄_m`.
* `CountableSkeleton.iInf_newtonIter_eq_chargedLfp` — from a supersolution finite at every rule,
  under a charge floor and share scale at most one at every rule (every share profile among them),
  `⨅_j x_j = Γ̄_m`.
* `CountableSkeleton.tangentAffine_eq_chargedPhiAtShares_add_tsum` — at a charge positive on
  every production, `y`, `z` finite and `Φ_m(y)(R) ≠ 0`: the exact gap
  `Φ^lin_y(z)(R) = Φ_m(z)(R) + Σ_p m_p·γ_z(p)·|Φ_m(y)(R)/γ_y(p) − Φ_m(z)(R)/γ_z(p)|²`.
* `CountableSkeleton.tangentAffine_eq_add_errorSource` — its reading at a finite fixed point `Γ`:
  `Φ^lin_x(Γ)(R) = Γ(R) + src_x(R)`.
* `CountableSkeleton.newtonStep_eq_add_potential_errorSource` — the exact error: at a charge
  positive on every production, a supersolution `x` finite at every rule and `Γ̄_m` finite at
  every rule, `x⁺ = Γ̄_m + Σ_k D_x^k src_x`.
* `CountableSkeleton.iterate_tangentAffine`,
  `CountableSkeleton.isSupersolution_iterate_tangentAffine` — the cut-open bracket
  `(Φ^lin_x)^N(x) = Σ_{k<N} D_x^k Φ^lin_x(0) + D_x^N x` is, at a supersolution `x` finite at every
  rule, a supersolution decreasing in `N`, between `x⁺` and `x`.

## Modeling decisions

* **The inverse as a Neumann series.** `(I − D_x)⁻¹ Φ^lin_x(0)` is the potential of `Φ^lin_x(0)`
  under the kernel `D_x`, a series in `[0, ∞]` defined at every `x`; at a finite supersolution it
  is finite because it lies below `x`. This replaces the spectral bound of the finite solver,
  which reads a least charge and a largest value over the rules.
* **Supersolutions** are `CountableSkeleton.IsSupersolution` (`Φ_m(x) ≤ x`), with finiteness at
  every rule a separate hypothesis.
* **The error source** is defined at every `x` and reference `Γ`, the squared distance written in
  `[0, ∞]` as `(a − b)² + (b − a)²` with truncated subtraction (one term vanishes); it is the
  error of the step when `Γ` is the least fixed point.
* **The limit of the iteration** is the infimum `⨅_j x_j` in `[0, ∞]^V`; that it is a fixed point
  uses continuity of the charged operator along decreasing sequences, which holds with no
  hypothesis.

## Scope

* The limit of the iteration is shown to be the least fixed point only under a charge floor at share
  scale at most one (where the greatest fixed point is the least); without these it is shown only to
  be a fixed point above `Γ̄_m`.
* The rate is not proved here: at a positive charge, from a supersolution between the solved charge
  and a finite multiple of it, each step at least halves the relative error
  (`CountableSkeleton.newtonStep_le_one_add_sq_div_smul`).
* The exact gap, the error source identity and the exact error assume a charge positive on every
  production; the remaining statements do not.
* That the cut-open bracket reads finitely many rows at each rule on a skeleton with finitely many
  productions at every rule is proved in `PricedGrammars/Countable/NewtonBracketLocality.lean`.

## Tags

countable skeleton, charged operator, Newton's method, policy iteration, Neumann series, potential,
supersolution, error source, monotone convergence
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The Newton–policy step** `x⁺ = Σ_k D_x^k Φ^lin_x(0)` at a vector `x`: the potential of the
tangent constant under the tangent map, the least solution of `z = Φ^lin_x(z)`; it is
`(I − D_x)⁻¹ Φ^lin_x(0)` with the inverse read as the Neumann series. -/
def newtonStep (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  (G.tangentMap γ m x).potential (G.tangentConst γ m x)

/-- **The Newton–policy iteration** from `x₀`: `x_{j+1} = x_j⁺`. -/
def newtonIter (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x₀ : V → ℝ≥0∞) (j : ℕ) : V → ℝ≥0∞ :=
  (G.newtonStep γ m)^[j] x₀

/-- **The error source** of a vector `x` against a reference `Γ`:
`src_x(R) = Σ_p m_p·γ_Γ(p)·|Φ_m(x)(R)/γ_x(p) − Γ(R)/γ_Γ(p)|²`, the squared distance written in
`[0, ∞]` as `(a − b)² + (b − a)²` with truncated subtraction (one of the two terms is zero). -/
def errorSource (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (Γ x : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, m R p * G.prodCharge γ Γ p *
    ((G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2 +
      (Γ R / G.prodCharge γ Γ p - G.chargedPhiAtShares γ m x R / G.prodCharge γ x p) ^ 2)

variable {G}

theorem newtonStep_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : G.newtonStep γ m x = (G.tangentMap γ m x).potential (G.tangentConst γ m x) :=
  rfl

theorem newtonIter_zero (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x₀ : V → ℝ≥0∞) : G.newtonIter γ m x₀ 0 = x₀ := rfl

theorem newtonIter_succ (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x₀ : V → ℝ≥0∞) (j : ℕ) :
    G.newtonIter γ m x₀ (j + 1) = G.newtonStep γ m (G.newtonIter γ m x₀ j) :=
  Function.iterate_succ_apply' _ _ _

/-- The Newton–policy step solves its tangent linearisation: `x⁺ = Φ^lin_x(x⁺)`. -/
theorem tangentAffine_newtonStep (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) :
    G.tangentAffine γ m x (G.newtonStep γ m x) = G.newtonStep γ m x :=
  (NonnegKernel.potential_eq _ _).symm

section Supersolution

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- At unnormalised shares the charged operator is finite at a vector finite at every rule. -/
theorem chargedPhiAtShares_ne_top (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hfin : ∀ S, x S ≠ ⊤) (R : V) : G.chargedPhiAtShares γ m x R ≠ ⊤ := by
  obtain ⟨p⟩ := G.nonempty R
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (prodCharge_ne_top γ hfin p) (hm R p).1.ne')
    (chargedPhiAtShares_apply_le_prodCharge_div γ x (hm R p).1.ne' (hm R p).2)

/-- **The Newton–policy step lies below the charged operator**: at unnormalised shares and a
supersolution `x` finite at every rule, `x⁺ ≤ Φ_m(x)`; in particular the Neumann series
`Σ_k D_x^k Φ^lin_x(0)` converges, below `x`. -/
theorem newtonStep_le_chargedPhiAtShares (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) :
    G.newtonStep γ m x ≤ G.chargedPhiAtShares γ m x := by
  refine NonnegKernel.potential_le_of_le _ ?_
  calc G.tangentConst γ m x + G.tangentMap γ m x • G.chargedPhiAtShares γ m x
      ≤ G.tangentAffine γ m x x := add_le_add le_rfl (NonnegKernel.smul_mono_right _ hx)
    _ = G.chargedPhiAtShares γ m x := tangentAffine_self hm (chargedPhiAtShares_ne_top hm hfin)

/-- **The Newton–policy step lies below the supersolution**: `x⁺ ≤ x`, through `x⁺ ≤ Φ_m(x)`
(`CountableSkeleton.newtonStep_le_chargedPhiAtShares`). Here `m` is unnormalised shares and `x` is a
supersolution finite at every rule. -/
theorem newtonStep_le_self (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) : G.newtonStep γ m x ≤ x :=
  (newtonStep_le_chargedPhiAtShares hm hx hfin).trans hx

/-- The Newton–policy step of a finite supersolution is finite at every rule, at unnormalised
shares. -/
theorem newtonStep_ne_top (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) (R : V) : G.newtonStep γ m x R ≠ ⊤ :=
  ne_top_of_le_ne_top (hfin R) (newtonStep_le_self hm hx hfin R)

/-- **The Newton–policy step is a supersolution**: at unnormalised shares and a supersolution `x`
finite at every rule, `Φ_m(x⁺) ≤ x⁺`, by the envelope `Φ_m ≤ Φ^lin_x`. -/
theorem isSupersolution_newtonStep (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) :
    G.IsSupersolution γ m (G.newtonStep γ m x) := by
  intro R
  by_cases h0 : G.chargedPhiAtShares γ m x R = 0
  · calc G.chargedPhiAtShares γ m (G.newtonStep γ m x) R ≤ G.chargedPhiAtShares γ m x R :=
          (G.chargedPhiAtShares γ m).monotone (newtonStep_le_self hm hx hfin) R
      _ = 0 := h0
      _ ≤ _ := zero_le
  · have h := chargedPhiAtShares_le_tangentAffine hm h0 (chargedPhiAtShares_ne_top hm hfin R)
      (G.newtonStep γ m x)
    rwa [tangentAffine_newtonStep] at h

/-- **The least fixed point lies below the Newton–policy step**: at unnormalised shares and a
supersolution `x` finite at every rule, `Γ̄_m ≤ x⁺`; no uniqueness is used. -/
theorem chargedLfp_le_newtonStep (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) :
    G.chargedLfp γ m ≤ G.newtonStep γ m x :=
  chargedLfp_le_of_isSupersolution (isSupersolution_newtonStep hm hx hfin)

/-- **The tangent map dissipates the Newton–policy step**: at unnormalised shares and a
supersolution `x` finite at every rule, `(D_x^n x⁺)(R) → 0` at every rule. -/
theorem tendsto_tangentMap_pow_smul_newtonStep (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) (R : V) :
    Tendsto (fun n => (G.tangentMap γ m x ^ n • G.newtonStep γ m x) R) atTop (𝓝 0) := by
  have hsol := NonnegKernel.potential_eq (G.tangentMap γ m x) (G.tangentConst γ m x)
  have hzero := (NonnegKernel.harmonicPart_eq_zero_iff_eq_potential hsol
    (newtonStep_ne_top hm hx hfin)).mpr rfl
  exact (NonnegKernel.harmonicPart_eq_zero_iff_tendsto
    (NonnegKernel.isExcessive_of_eq hsol)).mp hzero R

end Supersolution

/-! ### The iteration -/

section Iteration

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- Along the Newton–policy iteration from a supersolution `x₀` finite at every rule, at
unnormalised shares, every iterate is a supersolution finite at every rule. -/
theorem isSupersolution_newtonIter (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ≥0∞}
    (hx₀ : G.IsSupersolution γ m x₀) (hfin : ∀ S, x₀ S ≠ ⊤) (j : ℕ) :
    G.IsSupersolution γ m (G.newtonIter γ m x₀ j) ∧ ∀ S, G.newtonIter γ m x₀ j S ≠ ⊤ := by
  induction j with
  | zero => exact ⟨hx₀, hfin⟩
  | succ j ih =>
    rw [newtonIter_succ]
    exact ⟨isSupersolution_newtonStep hm ih.1 ih.2, newtonStep_ne_top hm ih.1 ih.2⟩

/-- **The Newton–policy iterates decrease**: at unnormalised shares, from a supersolution finite
at every rule, `x_{j+1} ≤ Φ_m(x_j) ≤ x_j`. -/
theorem newtonIter_succ_le (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ≥0∞}
    (hx₀ : G.IsSupersolution γ m x₀) (hfin : ∀ S, x₀ S ≠ ⊤) (j : ℕ) :
    G.newtonIter γ m x₀ (j + 1) ≤ G.chargedPhiAtShares γ m (G.newtonIter γ m x₀ j) ∧
      G.chargedPhiAtShares γ m (G.newtonIter γ m x₀ j) ≤ G.newtonIter γ m x₀ j := by
  have h := isSupersolution_newtonIter hm hx₀ hfin j
  rw [newtonIter_succ]
  exact ⟨newtonStep_le_chargedPhiAtShares hm h.1 h.2, h.1⟩

/-- The Newton–policy iterates form an antitone sequence. Here `m` is unnormalised shares and `x₀`
is a supersolution finite at every rule. -/
theorem antitone_newtonIter (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ≥0∞}
    (hx₀ : G.IsSupersolution γ m x₀) (hfin : ∀ S, x₀ S ≠ ⊤) :
    Antitone (G.newtonIter γ m x₀) :=
  antitone_nat_of_succ_le fun j =>
    let h := newtonIter_succ_le hm hx₀ hfin j
    h.1.trans h.2

/-- **Every Newton–policy iterate lies above the least fixed point**: `Γ̄_m ≤ x_j`. Here `m` is
unnormalised shares and `x₀` is a supersolution finite at every rule. -/
theorem chargedLfp_le_newtonIter (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ≥0∞}
    (hx₀ : G.IsSupersolution γ m x₀) (hfin : ∀ S, x₀ S ≠ ⊤) (j : ℕ) :
    G.chargedLfp γ m ≤ G.newtonIter γ m x₀ j :=
  chargedLfp_le_of_isSupersolution (isSupersolution_newtonIter hm hx₀ hfin j).1

/-- **The Newton–policy iterates converge to a fixed point**: at unnormalised shares, from a
supersolution `x₀` finite at every rule, the limit `x_∞ = ⨅_j x_j` is a fixed point of the charged
operator, finite at every rule, above `Γ̄_m`, and `x_j(R) → x_∞(R)` at every rule. -/
theorem newtonIter_tendsto_fixed (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ≥0∞}
    (hx₀ : G.IsSupersolution γ m x₀) (hfin : ∀ S, x₀ S ≠ ⊤) :
    G.chargedPhiAtShares γ m (⨅ j, G.newtonIter γ m x₀ j) = ⨅ j, G.newtonIter γ m x₀ j ∧
      (∀ S, (⨅ j, G.newtonIter γ m x₀ j) S ≠ ⊤) ∧
      G.chargedLfp γ m ≤ ⨅ j, G.newtonIter γ m x₀ j ∧
      ∀ R, Tendsto (fun j => G.newtonIter γ m x₀ j R) atTop
        (𝓝 ((⨅ j, G.newtonIter γ m x₀ j) R)) := by
  have hanti := antitone_newtonIter hm hx₀ hfin
  refine ⟨le_antisymm ?_ ?_, fun S => ?_, le_iInf (chargedLfp_le_newtonIter hm hx₀ hfin),
    fun R => ?_⟩
  · exact le_iInf fun j => ((G.chargedPhiAtShares γ m).monotone (iInf_le _ j)).trans
      (newtonIter_succ_le hm hx₀ hfin j).2
  · rw [chargedPhiAtShares_iInf γ m hanti]
    exact le_iInf fun j => (iInf_le _ (j + 1)).trans (newtonIter_succ_le hm hx₀ hfin j).1
  · exact ne_top_of_le_ne_top (hfin S) (iInf_le (fun j => G.newtonIter γ m x₀ j) 0 S)
  · rw [iInf_apply]
    exact tendsto_atTop_iInf fun _ _ hab => hanti hab R

/-- **Under a charge floor the Newton–policy iteration converges to the least fixed point**: at
unnormalised shares of share scale at most one at every rule (every share profile among them),
from a supersolution `x₀` finite at every rule, `⨅_j x_j = Γ̄_m`: the limit is a fixed point
above `Γ̄_m` and below the greatest fixed point, which is `Γ̄_m` under a charge floor. -/
theorem iInf_newtonIter_eq_chargedLfp (hm : G.IsUnnormalizedShares m)
    (hfl : G.HasChargeFloor γ) (hms : ∀ R, G.shareScale m R ≤ 1) {x₀ : V → ℝ≥0∞}
    (hx₀ : G.IsSupersolution γ m x₀) (hfin : ∀ S, x₀ S ≠ ⊤) :
    ⨅ j, G.newtonIter γ m x₀ j = G.chargedLfp γ m := by
  obtain ⟨hfix, -, hle, -⟩ := newtonIter_tendsto_fixed hm hx₀ hfin
  exact le_antisymm (((G.chargedPhiAtShares γ m).le_gfp hfix.ge).trans
    (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms).le) hle

end Iteration

/-! ### The exact gap and the exact error -/

section ExactError

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The exact gap between a tangent linearisation and the charged operator**: at a charge positive
on every production and unnormalised shares, for vectors `y`, `z` finite at every rule and a rule
where `Φ_m(y)(R) ≠ 0`,
`Φ^lin_y(z)(R) = Φ_m(z)(R) + Σ_p m_p·γ_z(p)·|Φ_m(y)(R)/γ_y(p) − Φ_m(z)(R)/γ_z(p)|²`. -/
theorem tangentAffine_eq_chargedPhiAtShares_add_tsum (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y z : V → ℝ≥0∞} (hy : ∀ S, y S ≠ ⊤)
    (hz : ∀ S, z S ≠ ⊤) {R : V} (h0 : G.chargedPhiAtShares γ m y R ≠ 0) :
    G.tangentAffine γ m y z R = G.chargedPhiAtShares γ m z R +
      ∑' p, m R p * G.prodCharge γ z p *
        ((G.chargedPhiAtShares γ m y R / G.prodCharge γ y p -
            G.chargedPhiAtShares γ m z R / G.prodCharge γ z p) ^ 2 +
          (G.chargedPhiAtShares γ m z R / G.prodCharge γ z p -
            G.chargedPhiAtShares γ m y R / G.prodCharge γ y p) ^ 2) := by
  set A := G.chargedPhiAtShares γ m y R with hA
  set B := G.chargedPhiAtShares γ m z R with hB
  have hAt : A ≠ ⊤ := chargedPhiAtShares_ne_top hm hy R
  have hBt : B ≠ ⊤ := chargedPhiAtShares_ne_top hm hz R
  have hsumY : ∑' p, m R p / G.prodCharge γ y p = A⁻¹ := by
    rw [hA, chargedPhiAtShares_apply, inv_inv]
  have hsumZ : ∑' p, m R p / G.prodCharge γ z p = B⁻¹ := by
    rw [hB, chargedPhiAtShares_apply, inv_inv]
  have hY0 : ∀ p : G.Production R, G.prodCharge γ y p ≠ 0 := fun p =>
    (prodCharge_pos y (hγ R p)).ne'
  have hZ0 : ∀ p : G.Production R, G.prodCharge γ z p ≠ 0 := fun p =>
    (prodCharge_pos z (hγ R p)).ne'
  have hZt : ∀ p : G.Production R, G.prodCharge γ z p ≠ ⊤ := prodCharge_ne_top γ hz
  -- the three sums
  have T1 : ∑' p, m R p * G.prodCharge γ z p * (A / G.prodCharge γ y p) ^ 2 =
      G.tangentAffine γ m y z R := by
    rw [tangentAffine_apply_eq_tsum]
    refine tsum_congr fun p => ?_
    simp only [div_eq_mul_inv, ENNReal.inv_pow]
    ring
  have T2 : ∑' p, m R p * G.prodCharge γ z p * (B / G.prodCharge γ z p) ^ 2 = B := by
    have : ∀ p, m R p * G.prodCharge γ z p * (B / G.prodCharge γ z p) ^ 2 =
        B ^ 2 * (m R p / G.prodCharge γ z p) := fun p => by
      simp only [div_eq_mul_inv]
      calc m R p * G.prodCharge γ z p * (B * (G.prodCharge γ z p)⁻¹) ^ 2
          = B ^ 2 * (m R p * (G.prodCharge γ z p)⁻¹) *
            (G.prodCharge γ z p * (G.prodCharge γ z p)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (hZ0 p) (hZt p), mul_one]
    rw [tsum_congr this, ENNReal.tsum_mul_left, hsumZ]
    rcases eq_or_ne B 0 with h | h
    · rw [h]; simp
    · rw [sq, mul_assoc, ENNReal.mul_inv_cancel h hBt, mul_one]
  have T3 : ∑' p, m R p * G.prodCharge γ z p * (A / G.prodCharge γ y p) *
      (B / G.prodCharge γ z p) = B := by
    have : ∀ p, m R p * G.prodCharge γ z p * (A / G.prodCharge γ y p) *
        (B / G.prodCharge γ z p) = B * A * (m R p / G.prodCharge γ y p) := fun p => by
      simp only [div_eq_mul_inv]
      calc m R p * G.prodCharge γ z p * (A * (G.prodCharge γ y p)⁻¹) *
            (B * (G.prodCharge γ z p)⁻¹)
          = B * A * (m R p * (G.prodCharge γ y p)⁻¹) *
            (G.prodCharge γ z p * (G.prodCharge γ z p)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (hZ0 p) (hZt p), mul_one]
    rw [tsum_congr this, ENNReal.tsum_mul_left, hsumY, mul_assoc,
      ENNReal.mul_inv_cancel h0 hAt, mul_one]
  have key : G.tangentAffine γ m y z R + B = (∑' p, m R p * G.prodCharge γ z p *
      ((A / G.prodCharge γ y p - B / G.prodCharge γ z p) ^ 2 +
        (B / G.prodCharge γ z p - A / G.prodCharge γ y p) ^ 2)) + B + B := by
    calc G.tangentAffine γ m y z R + B
        = ∑' p, (m R p * G.prodCharge γ z p * (A / G.prodCharge γ y p) ^ 2 +
            m R p * G.prodCharge γ z p * (B / G.prodCharge γ z p) ^ 2) := by
          rw [ENNReal.tsum_add, T1, T2]
      _ = ∑' p, (m R p * G.prodCharge γ z p *
            ((A / G.prodCharge γ y p - B / G.prodCharge γ z p) ^ 2 +
              (B / G.prodCharge γ z p - A / G.prodCharge γ y p) ^ 2) +
            2 * (m R p * G.prodCharge γ z p * (A / G.prodCharge γ y p) *
              (B / G.prodCharge γ z p))) := by
          refine tsum_congr fun p => ?_
          rw [← mul_add, ENNReal.sq_add_sq_eq_tsub_sq_add_tsub_sq_add
            (ENNReal.div_ne_top hAt (hY0 p)) (ENNReal.div_ne_top hBt (hZ0 p))]
          ring
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, T3, two_mul, add_assoc]
  rw [add_comm B]
  exact (ENNReal.add_left_inj hBt).mp key

/-- **The tangent linearisation at `x` evaluated at a fixed point exceeds it by the error
source**: at a charge positive on every production and unnormalised shares, for `x` finite at
every rule and a fixed point `Γ` of the charged operator finite at every rule, at a rule where
`Φ_m(x)(R) ≠ 0`, `Φ^lin_x(Γ)(R) = Γ(R) + src_x(R)`. -/
theorem tangentAffine_eq_add_errorSource (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x Γ : V → ℝ≥0∞} (hx : ∀ S, x S ≠ ⊤)
    (hΓfix : G.chargedPhiAtShares γ m Γ = Γ) (hΓ : ∀ S, Γ S ≠ ⊤) {R : V}
    (h0 : G.chargedPhiAtShares γ m x R ≠ 0) :
    G.tangentAffine γ m x Γ R = Γ R + G.errorSource γ m Γ x R := by
  rw [tangentAffine_eq_chargedPhiAtShares_add_tsum hγ hm hx hΓ h0, hΓfix, errorSource]

/-- **The exact error of the Newton–policy step, with the Neumann series**: at a charge positive
on every production and unnormalised shares, at a supersolution `x` finite at every rule, where
`Γ̄_m` is finite at every rule, `x⁺ = Γ̄_m + Σ_k D_x^k src_x`, with `src_x` the error source of
`x` against `Γ̄_m`. -/
theorem newtonStep_eq_add_potential_errorSource (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} (hx : G.IsSupersolution γ m x)
    (hfin : ∀ S, x S ≠ ⊤) (hΓ : ∀ S, G.chargedLfp γ m S ≠ ⊤) :
    G.newtonStep γ m x = G.chargedLfp γ m +
      (G.tangentMap γ m x).potential (G.errorSource γ m (G.chargedLfp γ m) x) := by
  set Γ := G.chargedLfp γ m with hΓdef
  set D := G.tangentMap γ m x
  set s := G.errorSource γ m Γ x
  have hfix : G.chargedPhiAtShares γ m Γ = Γ := chargedPhiAtShares_chargedLfp γ m
  have hΓx : Γ ≤ x := chargedLfp_le_of_isSupersolution hx
  -- the tangent linearisation at `x` sends `Γ̄` to `Γ̄ + src_x`
  have hgap : G.tangentConst γ m x + D • Γ = Γ + s := by
    funext R
    by_cases h0 : G.chargedPhiAtShares γ m x R = 0
    · have hΓR : Γ R = 0 := by
        have := (G.chargedPhiAtShares γ m).monotone hΓx R
        rw [hfix, h0] at this
        exact le_antisymm this zero_le
      simp only [Pi.add_apply, tangentConst_apply, NonnegKernel.smul_apply, h0, hΓR, s,
        errorSource]
      have hD : ∀ S, D R S = 0 := fun S => by simp [D, tangentMap_apply, h0]
      simp [hD]
    · exact tangentAffine_eq_add_errorSource hγ hm hfin hfix hΓ h0
  have hle : Γ ≤ G.newtonStep γ m x := chargedLfp_le_newtonStep hm hx hfin
  refine le_antisymm ?_ ?_
  · refine NonnegKernel.potential_le_of_le _ (le_of_eq ?_)
    rw [smul_add, ← add_assoc, hgap, add_assoc, ← NonnegKernel.potential_eq]
  · -- the excess `w = x⁺ − Γ̄` solves `w = src_x + D_x w`
    set w := G.newtonStep γ m x - Γ
    have hw : G.newtonStep γ m x = Γ + w :=
      funext fun R => (add_tsub_cancel_of_le (hle R)).symm
    have hws : w = s + D • w := by
      funext R
      have h1 : G.newtonStep γ m x = G.tangentConst γ m x + D • G.newtonStep γ m x :=
        NonnegKernel.potential_eq _ _
      rw [hw, smul_add, ← add_assoc, hgap, add_assoc] at h1
      have h1R := congrFun h1 R
      simp only [Pi.add_apply] at h1R
      exact (ENNReal.add_right_inj (hΓ R)).mp h1R
    rw [hw]
    exact add_le_add le_rfl (NonnegKernel.potential_le_of_le _ hws.symm.le)

end ExactError

/-! ### The cut-open bracket -/

section Bracket

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The iterates of the tangent linearisation from a vector `z`:
`(Φ^lin_x)^N(z) = Σ_{k<N} D_x^k Φ^lin_x(0) + D_x^N z`. -/
theorem iterate_tangentAffine (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x z : V → ℝ≥0∞) (N : ℕ) :
    (G.tangentAffine γ m x)^[N] z =
      ∑ k ∈ Finset.range N, G.tangentMap γ m x ^ k • G.tangentConst γ m x +
        G.tangentMap γ m x ^ N • z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, tangentAffine_apply, smul_add, Finset.smul_sum,
      Finset.sum_range_succ', pow_zero, one_smul, ← mul_smul, ← pow_succ']
    simp only [← mul_smul, ← pow_succ']
    abel

/-- **The cut-open bracket is a supersolution**: at unnormalised shares and a supersolution `x`
finite at every rule, for every `N` the vector `Σ_{k<N} D_x^k Φ^lin_x(0) + D_x^N x` is a
supersolution of the charged operator (its defect is nonnegative), it decreases in `N`, and it lies
above the Newton–policy step `x⁺` and below `x`. -/
theorem isSupersolution_iterate_tangentAffine (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSupersolution γ m x) (hfin : ∀ S, x S ≠ ⊤) (N : ℕ) :
    G.IsSupersolution γ m ((G.tangentAffine γ m x)^[N] x) ∧
      (G.tangentAffine γ m x)^[N + 1] x ≤ (G.tangentAffine γ m x)^[N] x ∧
      G.newtonStep γ m x ≤ (G.tangentAffine γ m x)^[N] x ∧
      (G.tangentAffine γ m x)^[N] x ≤ x := by
  set T := G.tangentAffine γ m x
  have hT : T x ≤ x := (tangentAffine_self hm (chargedPhiAtShares_ne_top hm hfin)).le.trans hx
  have hanti : Antitone fun n => T^[n] x := T.monotone.antitone_iterate_of_map_le hT
  have hbelow : ∀ n, T^[n] x ≤ x := fun n => hanti (Nat.zero_le n)
  have habove : ∀ n, G.newtonStep γ m x ≤ T^[n] x := fun n => by
    have h := T.monotone.iterate n (newtonStep_le_self hm hx hfin)
    have hfixT : ∀ k, T^[k] (G.newtonStep γ m x) = G.newtonStep γ m x := fun k =>
      Function.iterate_fixed (tangentAffine_newtonStep γ m x) k
    rwa [hfixT] at h
  refine ⟨fun R => ?_, hanti (Nat.le_succ N), habove N, hbelow N⟩
  by_cases h0 : G.chargedPhiAtShares γ m x R = 0
  · calc G.chargedPhiAtShares γ m (T^[N] x) R ≤ G.chargedPhiAtShares γ m x R :=
          (G.chargedPhiAtShares γ m).monotone (hbelow N) R
      _ = 0 := h0
      _ ≤ _ := zero_le
  · calc G.chargedPhiAtShares γ m (T^[N] x) R ≤ T (T^[N] x) R :=
          chargedPhiAtShares_le_tangentAffine hm h0 (chargedPhiAtShares_ne_top hm hfin R) _
      _ = T^[N + 1] x R := by rw [Function.iterate_succ_apply']
      _ ≤ T^[N] x R := hanti (Nat.le_succ N) R

end Bracket

end CountableSkeleton

end PricedGrammars

end
