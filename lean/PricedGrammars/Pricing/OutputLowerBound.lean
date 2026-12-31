/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.StepAtSharesPersistence
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.PricedRadiusMargin
import PricedGrammars.Solver.ChargedNewtonSchedule

/-!
# A lower bound on the pricing output in the skeleton's structural quantities

On a finite, productive skeleton, at a positive charge `γ` and a share vector `m`,
every probability of the pricing output is bounded below by a number read off the charge, the
shares and the skeleton alone:

`P(p|R) ≥ m_p·γ_min / (n_R·γ_max·(1 + |c|_max·K^{depth_max}))`,
`K = n_max·(1 + |c|_max)/m_min`.

The route: the solved charge lies below the structural bound, which is at most `γ_max·K^{depth_max}`
(`Skeleton.structuralBound_le_maxCharge_mul_pow`); a production's solved charge
`γ(p) + Σ_S c_p(S)·Γ̄(S)`, `c_p(S)` the number of occurrences of `S` in `p`, is then at most
`γ_max·(1 + |c|_max·K^{depth_max})`; and the output is at least `m_p·γ_min/(n_R·max_q Γ̄(q))`
(`Skeleton.PricedGrammar.shares_mul_leastCharge_div_le_output`).

## Main results

* `Skeleton.PricedGrammar.solvedCharge_le_maxCharge_mul_pow` — on a productive
  skeleton, `Γ̄(R) ≤ γ_max·K^{depth_max}` at every rule.
* `Skeleton.PricedGrammar.prodSolvedCharge_le_maxCharge_mul` — on a productive
  skeleton, `Γ̄(p) ≤ γ_max·(1 + |c|_max·K^{depth_max})` at every production.
* `Skeleton.PricedGrammar.shares_mul_leastCharge_div_le_output_of_depth` — the lower bound on
  every output probability, `P(p|R) ≥ m_p·γ_min / (n_R·γ_max·(1 + |c|_max·K^{depth_max}))`.

## Modeling decisions

* The grammar is a priced grammar (`Skeleton.PricedGrammar`): a positive charge, a share vector
  and its nonnegative fixed point as fields. The output is `Skeleton.PricedGrammar.output`.
* `γ_min`, `γ_max` are `Skeleton.leastCharge` and `Skeleton.maxCharge`; `n_max`, `|c|_max`,
  `m_min` and the exponent, the largest productive depth, are `Skeleton.maxDeg`, `Skeleton.maxMult`,
  `Skeleton.minMult` and `Skeleton.depthMax`, respectively: the quantities of the structural
  start of the tangent iteration.
* The bound is stated with real numbers in the quantities above; no bit size of the data is
  formalised.

## Scope

Finite skeletons only, with every rule productive. The bound is one-sided and no
sharpness is claimed. Nothing is said about the size of the bound in a bit model of the data, nor
about grammars presented by a program.

## Tags

pricing output, lower bound, structural bound, productive depth
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace PricedGrammar

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The solved charge below a geometric factor in the productive depth.** On a
productive skeleton, `Γ̄(R) ≤ γ_max·(n_max(1 + |c|_max)/m_min)^{depth_max}` at every rule. -/
theorem solvedCharge_le_maxCharge_mul_pow (hG : G.Productive)
    (P : G.PricedGrammar) (R : V) :
    P.solvedCharge R ≤ G.maxCharge P.charge
      * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax :=
  (ChargedSolveDynamics.le_of_isSupersolution P.charge_pos P.isShareVector.1 P.isFixedPoint
      (ChargedSolveBracket.isSupersolution_structuralBound hG P.charge_pos
        P.isShareVector.1) R).trans
    (structuralBound_le_maxCharge_mul_pow hG P.charge_pos P.isShareVector R)

/-- **A production's solved charge below the structural quantities.** On a productive skeleton,
`Γ̄(p) = γ(p) + Σ_S c_p(S)·Γ̄(S) ≤ γ_max·(1 + |c|_max·K^{depth_max})` with
`K = n_max(1 + |c|_max)/m_min`, at a priced grammar (a positive charge and a share vector). Here
`c_p(S)` is the number of references of `p` to `S`, `γ_max` the largest charge, `n_max` the most
productions of a rule, `|c|_max` the most references of a production, `m_min` the smallest share and
the exponent of `K` the largest productive depth. -/
theorem prodSolvedCharge_le_maxCharge_mul (hG : G.Productive)
    (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.prodSolvedCharge R p ≤ G.maxCharge P.charge * (1 + (G.maxMult : ℝ)
      * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax) := by
  set B := G.maxCharge P.charge
    * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax with hB
  have hsum : ∑ S, (G.mult R p S : ℝ) * P.solvedCharge S ≤ (G.maxMult : ℝ) * B := by
    calc ∑ S, (G.mult R p S : ℝ) * P.solvedCharge S
        ≤ ∑ S, (G.mult R p S : ℝ) * B :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (solvedCharge_le_maxCharge_mul_pow hG P S)
              (Nat.cast_nonneg _)
      _ = ((∑ S, G.mult R p S : ℕ) : ℝ) * B := by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ (G.maxMult : ℝ) * B := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast G.sum_mult_le_maxMult p) ?_
          exact (P.isFixedPoint.1 R).trans (solvedCharge_le_maxCharge_mul_pow hG P R)
  rw [prodSolvedCharge_eq, prodChargeFun_apply]
  have hγ := G.le_maxCharge P.charge R p
  nlinarith

/-- **No output probability below the structural floor.** On a productive skeleton, at every
positive charge and share vector, every probability of the pricing output satisfies
`P(p|R) ≥ m_p·γ_min / (n_R·γ_max·(1 + |c|_max·K^{depth_max}))` with `K = n_max(1 + |c|_max)/m_min`.
Here `n_R` is the number of productions of `R`, `γ_min` and `γ_max` the least and the largest
charge, `n_max` the most productions of a rule, `|c|_max` the most references of a production,
`m_min` the smallest share and the exponent of `K` the largest productive depth. -/
theorem shares_mul_leastCharge_div_le_output_of_depth [Nonempty ((R : V) × G.Production R)]
    (hG : G.Productive) (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.shares R p * G.leastCharge P.charge / ((G.n R : ℝ) * (G.maxCharge P.charge
      * (1 + (G.maxMult : ℝ)
        * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax)))
      ≤ P.output R p := by
  refine le_trans ?_ (P.shares_mul_leastCharge_div_le_output R p)
  have hnum : 0 ≤ P.shares R p * G.leastCharge P.charge :=
    mul_nonneg (P.isShareVector.1 R p).le ((leastCharge_pos_iff P.charge).2 P.charge_pos).le
  have hn : (0 : ℝ) < G.n R := by
    have := G.n_ne_zero R
    exact_mod_cast Nat.pos_of_ne_zero this
  have hq : 0 < ⨆ q : G.Production R, P.prodSolvedCharge R q :=
    lt_of_lt_of_le (P.charge_pos R p |>.trans_le (by
      rw [prodSolvedCharge_eq, prodChargeFun_apply]
      have : 0 ≤ ∑ S, (G.mult R p S : ℝ) * P.solvedCharge S :=
        Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (P.isFixedPoint.1 S)
      linarith)) (le_ciSup (Set.finite_range _).bddAbove p)
  refine div_le_div_of_nonneg_left hnum (mul_pos hn hq) ?_
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  have : Nonempty (G.Production R) := ⟨p⟩
  exact ciSup_le fun q => prodSolvedCharge_le_maxCharge_mul hG P R q

end PricedGrammar

end Skeleton

end PricedGrammars
