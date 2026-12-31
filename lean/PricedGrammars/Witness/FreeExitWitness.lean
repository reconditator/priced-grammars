/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Witness.DiversityStayExitWitnesses
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.PathClassSafety
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A witness: with the exit uncharged the charged operator has no fixed point

On the stay-exit skeleton `A → a⟨A⟩ | b` (`DiversityDivergence.stayExitGraph`; production `0` the
stay `a⟨A⟩`, production `1` the exit `b`) two nonnegative functions in place of the charge are
compared.

* With the exit uncharged (`1` on the stay and `0` on the exit in place of the charge), the
  charged operator at shares has no fixed point in the nonnegative orthant at any share vector, so
  there is no fixed point of the charged operator at which to read a pricing output.
* With the stay uncharged and the exit charged (`0` on the stay and `1` on the exit), the
  constant `1` is the only fixed point at every share vector, and the pricing output there, the
  row `m_p / 2`, is a proper, strictly positive, subcritical law.

## Main definitions

* `FreeExitWitness.exitFreeFun` — the exit-free function: `1` on the stay, `0` on the exit.
* `FreeExitWitness.stayFreeFun` — the stay-free function: `0` on the stay, `1` on the exit.

## Main results

* `FreeExitWitness.isShareVector_iff` — the share vectors of the skeleton are the pairs of
  positive shares summing to `2`.
* `FreeExitWitness.not_exists_fixedPoint_exitFree` — for shares with `0 < m_stay ≤ 2` the charged
  operator at the exit-free function has no fixed point; and
  `FreeExitWitness.not_exists_fixedPoint_exitFree_of_isShareVector` — at every share vector.
* `FreeExitWitness.isNonnegFixedPoint_stayFree_iff` — for shares with a nonzero exit
  share summing to `2`, the fixed points at the stay-free function are exactly the constant `1`.
* `FreeExitWitness.pricingOutput_stayFree`,
  `FreeExitWitness.isProperLaw_pricingOutput_stayFree`,
  `FreeExitWitness.isPositiveLaw_pricingOutput_stayFree`,
  `FreeExitWitness.isSubcriticalLaw_pricingOutput_stayFree` — at every share vector the pricing
  output at that fixed point is the row `m_p / 2`, proper, strictly positive and subcritical.

## Modeling decisions

* The charged operator is `Skeleton.chargedPhiAtShares`, `Φ(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`, with
  Lean's convention `0⁻¹ = 0`. At the exit-free function the production charge of the exit is `0`
  at every state, so its term drops out of the sum and `Φ(x)(A) = 2(1 + x(A))/m_stay`; a fixed
  point would solve `x = 2(1 + x)/m_stay`, which has no nonnegative solution when
  `0 < m_stay ≤ 2`. The statement proved is the absence of a nonnegative fixed point
  (`Skeleton.IsNonnegFixedPoint`); no value of the operator at the zero state is stated.
* The fixed point at the stay-free function is `Γ̄ ≡ 1`; the output is
  `Skeleton.pricingOutput` read there.
* Shares are real families on productions; a share vector is `Skeleton.IsShareVector`.

## Scope

* One labelled witness skeleton with two nonnegative functions in place of the charge. Every
  admissible grammar carries a charge positive on every active production; neither function here
  is positive, and nothing here widens the grammars that are admissible.
* At the second function, zero on the production with a reference, the constant `1` is the only
  fixed point at every share vector and the pricing output there is proper, strictly positive and
  subcritical (`FreeExitWitness.isNonnegFixedPoint_stayFree_iff`,
  `FreeExitWitness.isSubcriticalLaw_pricingOutput_stayFree`). The general statement, for a
  nonnegative function in place of the charge positive on the productions that reference no rule
  on a productive skeleton, is not proved here; it is
  `Skeleton.existsUnique_pos_isNonnegFixedPoint_of_nonneg`.

## Tags

witness, charge, fixed point, stay-exit skeleton
-/

@[expose] public section

namespace PricedGrammars

namespace FreeExitWitness

open Skeleton DiversityDivergence

/-- The **exit-free function** in place of the charge on `A → a⟨A⟩ | b`: `1` on the stay `a⟨A⟩`,
`0` on the exit `b`. -/
abbrev exitFreeFun : stayExitGraph.ProdFun := fun _ p => if p = 0 then 1 else 0

/-- The **stay-free function** in place of the charge on `A → a⟨A⟩ | b`: `0` on the stay `a⟨A⟩`,
`1` on the exit `b`. -/
abbrev stayFreeFun : stayExitGraph.ProdFun := fun _ p => if p = 0 then 0 else 1

/-- The share vectors of `A → a⟨A⟩ | b` are the pairs of positive shares summing to `2`. -/
theorem isShareVector_iff (m : stayExitGraph.ProdFun) :
    stayExitGraph.IsShareVector m ↔ 0 < m 0 0 ∧ 0 < m 0 1 ∧ m 0 0 + m 0 1 = 2 := by
  constructor
  · rintro ⟨hpos, hnorm⟩
    refine ⟨hpos 0 0, hpos 0 1, ?_⟩
    simpa [Fin.sum_univ_two, Skeleton.n] using hnorm 0
  · rintro ⟨h0, h1, hsum⟩
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · fin_cases R
      fin_cases p
      exacts [h0, h1]
    · fin_cases R
      simpa [Fin.sum_univ_two, Skeleton.n] using hsum

/-- **No fixed point at the exit-free function in place of the charge.** For shares with
`0 < m_stay ≤ 2` (whatever the exit share), the charged operator at `1` on the stay and `0` on the
exit has no fixed point in the nonnegative orthant. -/
theorem not_exists_fixedPoint_exitFree (m : stayExitGraph.ProdFun) (hs : 0 < m 0 0)
    (h2 : m 0 0 ≤ 2) : ¬ ∃ Γ, stayExitGraph.IsNonnegFixedPoint exitFreeFun m Γ := by
  rintro ⟨Γ, h0, hfix⟩
  have h : 2 / (m 0 0 * (1 + Γ 0)⁻¹) = Γ 0 := by
    simpa [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n, exitFreeFun]
      using hfix 0
  have hpos : 0 < 1 + Γ 0 := by linarith [h0 0]
  rw [div_eq_iff (by positivity)] at h
  field_simp at h
  nlinarith [h0 0]

/-- **No fixed point at the exit-free function in place of the charge, at every share vector.** -/
theorem not_exists_fixedPoint_exitFree_of_isShareVector {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    ¬ ∃ Γ, stayExitGraph.IsNonnegFixedPoint exitFreeFun m Γ := by
  obtain ⟨h0, h1, hsum⟩ := (isShareVector_iff m).1 hm
  exact not_exists_fixedPoint_exitFree m h0 (by linarith)

/-- **The fixed point at the stay-free function in place of the charge.** For shares with a
nonzero exit share summing to `2`, the fixed points of the charged operator at `0` on the stay and
`1` on the exit are exactly the constant `1`. -/
theorem isNonnegFixedPoint_stayFree_iff {m : stayExitGraph.ProdFun} (h1 : m 0 1 ≠ 0)
    (hsum : m 0 0 + m 0 1 = 2) (Γ : Fin 1 → ℝ) :
    stayExitGraph.IsNonnegFixedPoint stayFreeFun m Γ ↔ Γ = fun _ => 1 := by
  have hphi : ∀ x : Fin 1 → ℝ,
      stayExitGraph.chargedPhiAtShares stayFreeFun m x 0 = 2 / (m 0 0 * (x 0)⁻¹ + m 0 1) := by
    intro x
    simp [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n, stayFreeFun]
  constructor
  · rintro ⟨-, hfix⟩
    have h := hfix 0
    rw [hphi] at h
    have hx0 : Γ 0 ≠ 0 := by
      intro hz
      rw [hz, inv_zero, mul_zero, zero_add] at h
      exact h1 ((div_eq_zero_iff.1 h).resolve_left two_ne_zero)
    have hd : m 0 0 * (Γ 0)⁻¹ + m 0 1 ≠ 0 := by
      intro hd
      rw [hd, div_zero] at h
      exact hx0 h.symm
    rw [div_eq_iff hd, mul_add, ← mul_assoc, mul_comm (Γ 0) (m 0 0), mul_assoc,
      mul_inv_cancel₀ hx0, mul_one] at h
    have h' : m 0 1 * Γ 0 = m 0 1 * 1 := by linarith
    have hΓ : Γ 0 = 1 := mul_left_cancel₀ h1 h'
    funext R
    rw [Subsingleton.elim R 0, hΓ]
  · rintro rfl
    refine ⟨fun _ => zero_le_one, fun R => ?_⟩
    rw [Subsingleton.elim R 0, hphi, inv_one, mul_one, hsum, div_self two_ne_zero]

/-- **The pricing output at the stay-free function in place of the charge** and the state
`1` is the row `m_p / 2`, at any shares. -/
theorem pricingOutput_stayFree (m : stayExitGraph.ProdFun) :
    stayExitGraph.pricingOutput stayFreeFun m (fun _ => 1) = fun R p => m R p / 2 := by
  funext R p
  fin_cases R
  fin_cases p <;> simp [prodCharge, Skeleton.n, stayFreeFun]

/-- At every share vector the pricing output at the stay-free function in place of the charge is
a proper law. -/
theorem isProperLaw_pricingOutput_stayFree {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    stayExitGraph.IsProperLaw (stayExitGraph.pricingOutput stayFreeFun m (fun _ => 1)) := by
  obtain ⟨h0, h1, hsum⟩ := (isShareVector_iff m).1 hm
  rw [pricingOutput_stayFree]
  refine ⟨fun R p => div_nonneg (hm.1 R p).le zero_le_two, fun R => ?_⟩
  fin_cases R
  simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.isValue]
  linarith

/-- At every share vector the pricing output at the stay-free function in place of the charge is
strictly positive. -/
theorem isPositiveLaw_pricingOutput_stayFree {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    stayExitGraph.IsPositiveLaw (stayExitGraph.pricingOutput stayFreeFun m (fun _ => 1)) := by
  rw [pricingOutput_stayFree]
  exact fun R p => div_pos (hm.1 R p) two_pos

/-- At every share vector the pricing output at the stay-free function in place of the charge is
subcritical: the skeleton is in the path class from its one rule. -/
theorem isSubcriticalLaw_pricingOutput_stayFree {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    stayExitGraph.IsSubcriticalLaw
      (stayExitGraph.pricingOutput stayFreeFun m (fun _ => 1)) := by
  refine isSubcriticalLaw_of_isPathClassFrom (s := 0)
    stayExitGraph_productive (fun R => ?_) (fun R _ p => ?_)
    (isProperLaw_pricingOutput_stayFree hm) (isPositiveLaw_pricingOutput_stayFree hm)
  · exact (stayExitGraph.reach_iff_eq_or_reach).2 (Or.inl (Subsingleton.elim R 0))
  · fin_cases R
    fin_cases p <;> simp

end FreeExitWitness

end PricedGrammars
