/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail

/-!
# Graded strata of an offspring law and their growth rate

The *graded* strata of an offspring law — the total `β`-power mass carried by the complete
derivations of a fixed total progeny, that is the coefficients `[zⁿ]` of the powered size series
`Σ_τ P(τ)^β z^{|τ|}` — and their exponential growth rate, the graded pressure. The
file also builds a one-rule witness whose single production has no offspring, on which the
total-progeny generating function is the variable `z` itself rather than `1`.

## Main definitions

* `gradedSum` — the total `β`-power mass carried by the derivations of a fixed total
  progeny.
* `gradedPressure` — the `EReal`-valued exponential growth rate of the graded
  strata.
* `unitAcyclic`, `unitAcyclicDeriv`, `unitAcyclicLaw` — a one-rule skeleton whose single
  production has no offspring, its unique complete derivation, and its only offspring law.

## Main results

* `weight_le_one` — for every law, no complete derivation has mass above one.
* `gradedSum_one_le_mass` — for every law, a grade's census at exponent one is at most the
  total mass `mass L R`.
* `gradedPressure_eq_limsup` — the pressure as the `limsup` of the normalized
  census logarithms, the definition unfolded once.
* `unitAcyclic_mgf` — on the witness, the total-progeny generating function at `z` is `z`;
  `weight_unitAcyclicDeriv` and `nodeCount_unitAcyclicDeriv` give its single derivation weight `1`
  and size `1`.

## Modeling decisions

* `gradedSum` uses `ENNReal.rpow`, so the strata are defined for every real exponent `β`
  with no finiteness condition.
* `gradedPressure` is the `EReal`-valued `limsup` of `(1 / n) · log (gradedSum L β n R)`:
  vanishing strata give `⊥` and infinite ones `⊤`, so no hypothesis on the strata is needed.
* The witness rule carries one production
  with no offspring, so its unique complete derivation expands exactly one node.

## Scope

* No relation between the graded strata of two different laws is stated here.
* The witness `unitAcyclic` has only one complete derivation, of size `1`
  (`nodeCount_unitAcyclicDeriv`), so its graded strata vanish for every `n ≠ 1`; a witness with a
  finite growth rate needs complete derivations of unbounded size, which this file does not
  construct.
* The pressure is a `limsup`; no existence of the limit is claimed.

## Tags

witness, branching process, graded strata, pressure, large deviations
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Unfolding lemmas for `derivMass` -/

omit [DecidableEq V] in
/-- The weight of a node is the weight of the chosen production times the weights of
its offspring. -/
lemma weight_node (L : ProperLaw G) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivMass L (.node p ch)
      = L.productionLaw R p * ∏ c : Σ S : V, Fin (G.mult R p S), derivMass L (ch c.1 c.2) :=
  rfl

omit [DecidableEq V] in
/-- **No complete derivation has mass above one**, under every offspring law: its mass is a product
of production probabilities. -/
theorem weight_le_one (L : ProperLaw G) {R : V} (w : G.Derivation R) :
    derivMass L w ≤ 1 := by
  induction w with
  | @node R p ch ih =>
      rw [weight_node]
      exact mul_le_one' (PMF.coe_le_one _ p) (Finset.prod_le_one' fun c _ => ih c.1 c.2)

/-! ### The graded strata -/

/-- The **graded stratum** of exponent `β` and size `n`: the total `β`-power mass
carried by the complete derivations from `R` whose total progeny is exactly `n`. The
power is `ENNReal.rpow`. -/
noncomputable def gradedSum (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, if nodeCount w = n then (derivMass L w) ^ β else 0

/-! ### The exponential growth rate of the graded strata

`ExpGrowth.expGrowthSup u = limsup (log (u n) / n)` is computed in `EReal`, so a
stratum that vanishes contributes `⊥` and one that is infinite contributes `⊤`
— no finiteness or nonvanishing of the strata themselves is assumed. -/

/-- The **exponential growth rate of the graded strata**: the `limsup` of
`(1 / n) · log (gradedSum L β n R)`, computed in `EReal` so that vanishing and
infinite strata are handled without hypotheses. -/
noncomputable def gradedPressure (L : ProperLaw G) (β : ℝ) (R : V) : EReal :=
  ExpGrowth.expGrowthSup (fun n => gradedSum L β n R)

/-! ### Non-vacuity -/

omit [DecidableEq V] in
/-- **A grade's census is under the total mass.** -/
theorem gradedSum_one_le_mass (L : ProperLaw G) (n : ℕ) (R : V) :
    gradedSum L 1 n R ≤ mass L R := by
  rw [gradedSum, mass]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw : nodeCount w = n
  · simp [hw]
  · simp [hw]

omit [DecidableEq V] in
/-- The pressure is the `limsup` of the normalized census logarithms. -/
theorem gradedPressure_eq_limsup (L : ProperLaw G) (β : ℝ) (R : V) :
    gradedPressure L β R
      = Filter.limsup (fun n : ℕ => ENNReal.log (gradedSum L β n R) / (n : EReal))
        Filter.atTop := by
  rw [gradedPressure, ExpGrowth.expGrowthSup]

/-! #### A witness with a potential that is not identically one

One rule, one production, no offspring. The
generating function of the total progeny there is `z` — not `1`. The graded
strata are `1` at `n = 1` and `0` elsewhere. -/

/-- One rule with a single production that has no offspring. -/
def unitAcyclic : Skeleton (Fin 1) where
  Production := fun _ => Unit
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ _ _ => 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_rfl

/-- The single complete derivation of `unitAcyclic`: expand once, and stop. -/
def unitAcyclicDeriv : unitAcyclic.Derivation 0 := .node () (fun _ i => i.elim0)

/-- `unitAcyclicDeriv` is the only complete derivation of `unitAcyclic`: the single
production has no offspring, so the tree cannot branch. -/
instance : Unique (unitAcyclic.Derivation 0) where
  default := unitAcyclicDeriv
  uniq w := by
    cases w with
    | node p ch =>
        cases p
        have hch : ch = fun _ i => i.elim0 := funext fun S => funext fun i => i.elim0
        rw [hch]
        rfl

/-- The uniform law on `unitAcyclic`: its one production has probability one. -/
noncomputable def unitAcyclicLaw : ProperLaw unitAcyclic where
  productionLaw _ := PMF.ofFintype (fun _ => 1) (by
    change ∑ _ : Unit, (1 : ℝ≥0∞) = 1
    simp)

/-- The one production of `unitAcyclic` carries weight `1` under the uniform
law. -/
lemma productionLaw_unitAcyclicLaw (R : Fin 1) (p : unitAcyclic.Production R) :
    unitAcyclicLaw.productionLaw R p = 1 := by
  rfl

/-- The unique complete derivation of `unitAcyclic` has weight `1` under the uniform law. -/
@[simp] lemma weight_unitAcyclicDeriv : derivMass unitAcyclicLaw unitAcyclicDeriv = 1 := by
  have key : ∀ (p : unitAcyclic.Production 0)
      (ch : ∀ S, Fin (unitAcyclic.mult 0 p S) → unitAcyclic.Derivation S),
      derivMass unitAcyclicLaw (.node p ch) = 1 := by
    intro p ch
    rw [weight_node, productionLaw_unitAcyclicLaw, one_mul]
    exact Finset.prod_eq_one fun c _ => absurd c.2.isLt (by simp [unitAcyclic])
  exact key _ _

/-- The unique complete derivation of `unitAcyclic` expands exactly one node. -/
@[simp] lemma nodeCount_unitAcyclicDeriv : nodeCount unitAcyclicDeriv = 1 := by
  have key : ∀ (p : unitAcyclic.Production 0)
      (ch : ∀ S, Fin (unitAcyclic.mult 0 p S) → unitAcyclic.Derivation S),
      nodeCount (.node p ch) = 1 := by
    intro p ch
    rw [nodeCount_node,
      Finset.sum_eq_zero fun c _ => absurd c.2.isLt (by simp [unitAcyclic]), add_zero]
  exact key _ _

/-- The total-progeny generating function of the uniform law on `unitAcyclic` is the variable
itself: `mgf unitAcyclicLaw z = z`, so it is `1` only when `z` is. -/
@[simp] lemma unitAcyclic_mgf (z : ℝ≥0∞) (R : Fin 1) : mgf unitAcyclicLaw z R = z := by
  obtain rfl : R = 0 := Subsingleton.elim _ _
  rw [mgf, tsum_eq_single unitAcyclicDeriv fun w hw => absurd (Subsingleton.elim w _) hw,
    weight_unitAcyclicDeriv, nodeCount_unitAcyclicDeriv, one_mul, pow_one]

end PricedGrammars.DerivationLaw
