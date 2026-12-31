/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Solver.ChargedNewton

/-!
# A supersolution carries a law that finishes within it

At a positive charge and positive unnormalised shares of share scale at most one at every rule, a
solve from above can stop at any state `y ≥ 0` with `Φ(y) ≤ y`. The rows read at `y`,
`Q_y(p|R) = m_p·Φ(y)(R)/(n_R·γ_y(p))`, then form a proper law whose derivations finish at an
expected charge of at most `Φ(y)`, hence at most `y`: the state bounds the expected charge of its
own law. At a share vector the solved charge is at most `Φ(y)` as well
(`Skeleton.le_chargedPhiAtShares_of_isSupersolution`), but `y` need not certify the pricing output:
one step of the pricing output can raise `y` in expectation
(`SupersolutionWitness.pricingOutput_raises_supersolution`).

## Main definitions

* `Skeleton.stateLaw` — the law read at a state, `Q_y(p|R) = m_p·Φ(y)(R)/(n_R·γ_y(p))`.

## Main results

At a positive charge and positive unnormalised shares:

* `Skeleton.isProperLaw_stateLaw` — at a nonnegative state the law is proper and strictly positive;
  `Skeleton.stateLaw_eq_pricingOutput` — at a nonnegative fixed point it is the pricing output.
* `Skeleton.sum_stateLaw_mul_prodCharge` — `Σ_p Q_y(p|R)·γ_y(p)` is `Φ(y)(R)` times the share
  scale of `R`, at every nonnegative state.
* `Skeleton.isSubcriticalLaw_stateLaw`, `Skeleton.expectedCharge_stateLaw_le` — at share scale at
  most one and a supersolution `y`, the law read at `y` is subcritical and its expected charge is at
  most `Φ(y)`.
* `Skeleton.newtonIter_stateLaw` — at share scale at most one, every Newton iterate from a
  supersolution carries a proper, strictly positive, subcritical law whose expected charge is at
  most the iterate.

## Modeling decisions

* The law is `Skeleton.stateLaw`, normalised by `Φ(y)(R)`; at the solved charge it is the pricing
  output (`Skeleton.stateLaw_eq_pricingOutput`).
* Shares are positive. The statements at a supersolution ask in addition that the share scale be at
  most one at every rule, so share vectors are covered; the share scale is the factor by which a
  step of the law differs from the pricing map. Productivity is not assumed: a supersolution
  supplies what the proofs use.

## Scope

* The law read at a supersolution is a reading of the state; it is not the pricing output unless the
  state is solved.
* No comparison is made between the expected charge of that law and the solved charge.

## Tags

supersolution, expected charge, subcritical law, Newton iteration, pricing output
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-- **The law read at a state** `x`: `Q_x(p|R) = m_p·Φ(x)(R)/(n_R·γ_x(p))`, the formula of the
pricing output evaluated at `x` and normalised by the value of the pricing map. JUNK VALUE: `0`
where `γ_x(p) = 0`. -/
noncomputable def stateLaw (γ m : G.ProdFun) (x : V → ℝ) : G.ProdFun :=
  fun R p => m R p * G.chargedPhiAtShares γ m x R / ((G.n R : ℝ) * G.prodCharge γ x p)

/-- At a nonnegative fixed point the law read at the state is the pricing output. -/
theorem stateLaw_eq_pricingOutput {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    stateLaw γ m Γ = G.pricingOutput γ m Γ := by
  funext R p
  rw [stateLaw, pricingOutput_apply, hΓ.2 R]

/-- The law read at a nonnegative state is a table of positive rows summing to one, at a positive
charge and positive unnormalised shares. -/
theorem isProperLaw_stateLaw (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    G.IsProperLaw (stateLaw γ m x) ∧ G.IsPositiveLaw (stateLaw γ m x) := by
  have hpc : ∀ {R} (p : G.Production R), 0 < G.prodCharge γ x p := fun p =>
    prodCharge_pos_of_pos_charge hγ hx p
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => by
    exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hpos : G.IsPositiveLaw (stateLaw γ m x) := fun R p =>
    div_pos (mul_pos (hm R p) (chargedPhiAtShares_pos hm fun q => hpc q))
      (mul_pos (hn R) (hpc p))
  refine ⟨⟨fun R p => (hpos R p).le, fun R => ?_⟩, hpos⟩
  have hD := sum_mul_inv_prodCharge_pos hm (γ := γ) (x := x) (R := R) fun p => hpc p
  have h : ∀ p : G.Production R, stateLaw γ m x R p =
      G.chargedPhiAtShares γ m x R / (G.n R : ℝ) * (m R p * (G.prodCharge γ x p)⁻¹) := fun p => by
    rw [stateLaw]
    have := (hpc p).ne'
    have := (hn R).ne'
    field_simp
  rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.mul_sum, chargedPhiAtShares_apply,
    div_div, mul_comm (∑ p, m R p * (G.prodCharge γ x p)⁻¹) (G.n R : ℝ), ← div_div,
    div_self (hn R).ne', one_div, inv_mul_cancel₀ hD.ne']

/-- **One step of the law read at a state** has the expected charge `Σ_p Q_y(p|R)·γ_y(p)`, which is
the share scale of `R` times `Φ(y)(R)`. Here the charge is positive, the state `y` is nonnegative
and `Q_y` is the law read at it. -/
theorem sum_stateLaw_mul_prodCharge (hγ : G.IsPositiveCharge γ) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (R : V) : ∑ p, stateLaw γ m y R p * G.prodCharge γ y p =
      G.shareScale m R * G.chargedPhiAtShares γ m y R := by
  have h : ∀ p : G.Production R, stateLaw γ m y R p * G.prodCharge γ y p =
      m R p * (G.chargedPhiAtShares γ m y R / G.n R) := fun p => by
    have := (prodCharge_pos_of_pos_charge hγ hy p).ne'
    have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
    rw [stateLaw]
    field_simp
  rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.sum_mul, shareScale_apply]
  ring

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  (hms : ∀ R, G.shareScale m R ≤ 1) {y : V → ℝ} (hy : G.IsSupersolution γ m y)

include hγ hm hms hy

/-- The value of the pricing map at a supersolution bounds one step of its law, read at that value.
Here the charge is positive, and the unnormalised shares are positive and of share scale at most one
at every rule. -/
theorem sum_stateLaw_mul_prodChargeFun_le (R : V) :
    ∑ p, stateLaw γ m y R p * G.prodChargeFun γ (G.chargedPhiAtShares γ m y) R p ≤
      G.chargedPhiAtShares γ m y R := by
  have hQ := (isProperLaw_stateLaw hγ hm hy.1).1
  have h0 : 0 ≤ G.chargedPhiAtShares γ m y R :=
    (chargedPhiAtShares_pos hm fun q => prodCharge_pos_of_pos_charge hγ hy.1 q).le
  calc ∑ p, stateLaw γ m y R p * G.prodChargeFun γ (G.chargedPhiAtShares γ m y) R p
      ≤ ∑ p, stateLaw γ m y R p * G.prodCharge γ y p := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hQ.1 R p)
        rw [prodChargeFun, prodCharge, prodCharge]
        gcongr
        exact hy.2 _
    _ = G.shareScale m R * G.chargedPhiAtShares γ m y R := sum_stateLaw_mul_prodCharge hγ hy.1 R
    _ ≤ 1 * G.chargedPhiAtShares γ m y R := by gcongr; exact hms R
    _ = _ := one_mul _

/-- **The law read at a supersolution is subcritical**: the spectral radius of its mean matrix is
below one. Here the charge is positive, and the unnormalised shares are positive and of share scale
at most one at every rule. -/
theorem isSubcriticalLaw_stateLaw [DecidableEq V] : G.IsSubcriticalLaw (stateLaw γ m y) :=
  G.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ (isProperLaw_stateLaw hγ hm hy.1).1
    (fun _ => (chargedPhiAtShares_pos hm fun q => prodCharge_pos_of_pos_charge hγ hy.1 q).le)
    (sum_stateLaw_mul_prodChargeFun_le hγ hm hms hy)

/-- **A supersolution bounds the expected charge of its own law**: `Γ̄^γ_{Q_y} ≤ Φ(y) ≤ y`, with
`Q_y` the law read at the supersolution `y`. Here the charge is positive, and the unnormalised
shares are positive and of share scale at most one at every rule. -/
theorem expectedCharge_stateLaw_le [DecidableEq V] (R : V) :
    G.expectedCharge γ (stateLaw γ m y) R ≤ G.chargedPhiAtShares γ m y R ∧
      G.expectedCharge γ (stateLaw γ m y) R ≤ y R := by
  have h := G.expectedCharge_le_of_sum_mul_prodChargeFun_le hγ
    (isProperLaw_stateLaw hγ hm hy.1).1
    (fun _ => (chargedPhiAtShares_pos hm fun q => prodCharge_pos_of_pos_charge hγ hy.1 q).le)
    (sum_stateLaw_mul_prodChargeFun_le hγ hm hms hy) R
  exact ⟨h, h.trans (hy.2 R)⟩

/-- **Stopping Newton's iteration from above anywhere**: from a supersolution every iterate carries
a proper, strictly positive, subcritical law whose expected charge is at most the iterate, and the
solved charge is at most the iterate too. Here the charge is positive, and the unnormalised shares
are positive and of share scale at most one at every rule. -/
theorem newtonIter_stateLaw [DecidableEq V] (j : ℕ) :
    G.IsProperLaw (stateLaw γ m (G.newtonIter γ m y j)) ∧
      G.IsPositiveLaw (stateLaw γ m (G.newtonIter γ m y j)) ∧
      G.IsSubcriticalLaw (stateLaw γ m (G.newtonIter γ m y j)) ∧
      ∀ R, G.expectedCharge γ (stateLaw γ m (G.newtonIter γ m y j)) R ≤ G.newtonIter γ m y j R ∧
        G.chargedLfp γ m R ≤ G.newtonIter γ m y j R := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp_of_isSupersolution hγ hm hy
  have hj := isSupersolution_newtonIter hγ hm hΓ hy j
  have hQ := isProperLaw_stateLaw hγ hm hj.1
  exact ⟨hQ.1, hQ.2, isSubcriticalLaw_stateLaw hγ hm hms hj, fun R =>
    ⟨(expectedCharge_stateLaw_le hγ hm hms hj R).2, le_newtonIter hγ hm hΓ hy j R⟩⟩

end Skeleton

end PricedGrammars
