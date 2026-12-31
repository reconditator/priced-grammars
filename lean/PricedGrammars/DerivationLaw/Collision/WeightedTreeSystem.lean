/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.DerivationLaw.Census.GradedMass
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.DerivationLaw.Moments.ScoreTransform

/-!
# The tree system at a general per-production coefficient

A *tree operator* on a skeleton sends a vector `Z : V → ℝ` to

  `(coef, Z) ↦ Σ_p coef(p∣R) · Π_S Z(S)^{c_p(S)}`

at every rule `R`. The
coefficient `coef` is a free per-production real: the system is one operator,
and several tree systems of the library are its instances. The operator is
the library's tilt operator at parameter one, with the parameter absorbed into the
coefficient (`weightedTreeOp_eq_tiltOp_one`), so the fixed-point and bound results
for that operator transfer here by one equation.

The module also holds the down closure of a set of rules, the monotonicity of the
size gauge in its parameter, and the diversity ladder: the graded mass of a
probability law raised to a power, its bound by one at a subcritical law, its closure
equation at whole-number exponents, and its reading as Rényi and collision diversities.

## Main definitions

* `PricedGrammars.DerivationLaw.weightedTreeOp` — the tree operator at
  a free per-production coefficient.
* `PricedGrammars.DerivationLaw.weightedTreeStar` — its solve, the
  supremum of the iterates started at the zero vector.
* `PricedGrammars.Skeleton.downClosure` — a set of rules together
  with everything reachable from it in the dependency graph.
* `PricedGrammars.DerivationLaw.renyiDiversity`,
  `PricedGrammars.DerivationLaw.collisionDiversity` — the ladder's
  rungs, read as diversities.

## Main results

* `PricedGrammars.DerivationLaw.weightedTreeOp_eq_tiltOp_one`,
  `PricedGrammars.DerivationLaw.weightedTreeStar_eq_tiltStar_one` —
  the operator and its solve are the tilt operator and its solve at
  parameter one.
* `PricedGrammars.DerivationLaw.weightedTreeStar_le_of_postfixed`,
  `PricedGrammars.DerivationLaw.weightedTreeStar_nonneg_of_postfixed`,
  `PricedGrammars.DerivationLaw.weightedTreeOp_weightedTreeStar` — for a
  nonnegative coefficient: a nonnegative postfixed point bounds the solve; once one
  exists the solve is nonnegative and solves the system.
* `PricedGrammars.Skeleton.mem_downClosure_of_refs`,
  `PricedGrammars.Skeleton.mem_downClosure_of_mult_ne_zero` — the down
  closure is closed under reference.
* `PricedGrammars.DerivationLaw.mgf_mono` — the size gauge is monotone in its
  parameter.
* `PricedGrammars.DerivationLaw.derivMass_le_one` — at a subcritical
  offspring law, the ladder's rungs at every exponent `β ≥ 1` are at most one.
* `PricedGrammars.DerivationLaw.derivMass_natCast` — the
  ladder's closure equation at a whole-number exponent, at a rule with productions.
* `PricedGrammars.DerivationLaw.renyiDiversity_two_eq_collisionDiversity` —
  the collision diversity is the rung of order two.

## Modeling decisions

* The coefficient of `weightedTreeOp` is an arbitrary real per production; side
  conditions (nonnegativity) are hypotheses of the individual theorems.
* `weightedTreeStar` is the supremum of the iterates started at the **zero**
  vector; a descending iteration started elsewhere need not reach it, so the start
  vector is part of the definition.
* The ladder's coefficients are a probability law's weights raised to a power, computed
  from the law; they are coefficients of generating functions of derivation statistics,
  not the pricing output of a charge and a share vector, and no theorem here installs
  one as a law.
* The size gauge `mgf` and the graded mass `derivMass` live in `ℝ≥0∞` and are read from
  their own modules; the diversities are valued in `ℝ≥0∞`.
* The down closure uses the reachability relation `Condensation.ReachByStep` of the
  dependency graph.
* Everything is declared in the namespaces `PricedGrammars.DerivationLaw` and
  `PricedGrammars.Skeleton`, including the results valued in the extended
  nonnegative reals.

## Scope

* The solve's bound, nonnegativity and fixed-point statements need a nonnegative
  coefficient and a nonnegative postfixed point. With an arbitrary real coefficient only
  the identification with the tilt operator (`weightedTreeOp_eq_tiltOp_one`,
  `weightedTreeStar_eq_tiltStar_one`) and the unfolding of the operator
  (`weightedTreeOp_apply`) are stated.
  Leastness of the solve among fixed points is not proved here.
* No scored instance, no bridge between the real solve and a score gauge, no critical
  score and no finiteness boundary of the size gauge is treated here; of the size
  gauge only monotonicity in the parameter is proved.
* `derivMass_le_one` needs a subcritical offspring law; the closure equation of the
  ladder is proved only at whole-number exponents. No lower bound on a diversity, and no
  statement on the size of the log-diversity, is proved here.

## Tags

skeleton, tree operator, supersolution, generating function, partition function,
Rényi diversity, collision diversity
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace DerivationLaw

open ScoreTransform GradedMass
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The tree operator at a free coefficient, and its solve -/

/-- **The weighted tree operator.** It sends a vector
`Z` to `Σ_p coef(p∣R)·Π_S Z(S)^{c_p(S)}`, the coefficient-weighted total over
the rule's productions of the product of the references' values with the
production's multiplicities as exponents. The coefficient is a free per-production real with no side
condition. -/
noncomputable def weightedTreeOp (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (Z : V → ℝ) (R : V) : ℝ :=
  ∑ p : G.Production R, coef R p * ∏ S : V, (Z S) ^ (G.mult R p S)

omit [DecidableEq V] in
/-- At a rule with productions the operator is the coefficient-weighted total. -/
theorem weightedTreeOp_apply (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (Z : V → ℝ) {R : V} :
    weightedTreeOp G coef Z R
      = ∑ p : G.Production R, coef R p * ∏ S : V, (Z S) ^ (G.mult R p S) := rfl

omit [DecidableEq V] in
/-- **The operator is the tilt operator at parameter one.** A scalar factor
common to a rule's productions is a special case of a free per-production
coefficient, so the general operator is the one with the factor
absorbed. Every result about the operator transfers along this
equation. -/
theorem weightedTreeOp_eq_tiltOp_one (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (Z : V → ℝ) (R : V) :
    weightedTreeOp G coef Z R = G.tiltOp coef 1 Z R := by
  rw [weightedTreeOp, Skeleton.tiltOp]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_one]

/-- **The solve of the weighted tree system**: the supremum of the iterates of the operator started
at the zero vector. The iteration starts at zero (see the modeling decisions in the module
docstring). JUNK VALUE: `0` where the iterates are unbounded. -/
noncomputable def weightedTreeStar (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (R : V) : ℝ :=
  ⨆ k : ℕ, ((weightedTreeOp G coef)^[k] (0 : V → ℝ)) R

omit [DecidableEq V] in
/-- The solve is the tilt solve at parameter one. -/
theorem weightedTreeStar_eq_tiltStar_one (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (R : V) :
    weightedTreeStar G coef R = G.tiltStar coef 1 R := by
  have hop : weightedTreeOp G coef = G.tiltOp coef 1 := by
    funext Z S
    exact weightedTreeOp_eq_tiltOp_one G coef Z S
  rw [weightedTreeStar, Skeleton.tiltStar, hop]

omit [DecidableEq V] in
/-- **A nonnegative postfixed point bounds the solve.** Here the coefficients are nonnegative. -/
theorem weightedTreeStar_le_of_postfixed (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (hcoef : ∀ R p, 0 ≤ coef R p) {b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S) (hTb : ∀ R, weightedTreeOp G coef b R ≤ b R) (R : V) :
    weightedTreeStar G coef R ≤ b R := by
  rw [weightedTreeStar_eq_tiltStar_one]
  exact G.tiltStar_le hcoef zero_le_one hb
    (fun S => by rw [← weightedTreeOp_eq_tiltOp_one]; exact hTb S) R

omit [DecidableEq V] in
/-- **The solve is nonnegative** once a nonnegative postfixed point exists. Here the coefficients
are nonnegative. -/
theorem weightedTreeStar_nonneg_of_postfixed (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (hcoef : ∀ R p, 0 ≤ coef R p) {b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S) (hTb : ∀ R, weightedTreeOp G coef b R ≤ b R) (R : V) :
    0 ≤ weightedTreeStar G coef R := by
  rw [weightedTreeStar_eq_tiltStar_one]
  exact G.tiltStar_nonneg hcoef zero_le_one hb
    (fun S => by rw [← weightedTreeOp_eq_tiltOp_one]; exact hTb S) R

omit [DecidableEq V] in
/-- **The solve solves the system** once a nonnegative postfixed point exists. Here the coefficients
are nonnegative. -/
theorem weightedTreeOp_weightedTreeStar (G : Skeleton V)
    (coef : ∀ R : V, G.Production R → ℝ) (hcoef : ∀ R p, 0 ≤ coef R p) {b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S) (hTb : ∀ R, weightedTreeOp G coef b R ≤ b R) (R : V) :
    weightedTreeOp G coef (weightedTreeStar G coef) R
      = weightedTreeStar G coef R := by
  have hstar : weightedTreeStar G coef = G.tiltStar coef 1 := by
    funext S
    exact weightedTreeStar_eq_tiltStar_one G coef S
  rw [weightedTreeOp_eq_tiltOp_one, hstar]
  exact G.tiltOp_tiltStar hcoef zero_le_one hb
    (fun S => by rw [← weightedTreeOp_eq_tiltOp_one]; exact hTb S) R

end DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The down closure -/

open Classical in
/-- **The down closure of a set of rules**: the set itself together with every
rule reachable from one of its members in the dependency graph. -/
noncomputable def downClosure (G : Skeleton V) (C : Finset V) : Finset V :=
  Finset.univ.filter (fun S => S ∈ C ∨ ∃ R ∈ C, Condensation.ReachByStep G R S)

/-- Membership in the down closure, unfolded. -/
theorem mem_downClosure_iff (G : Skeleton V) (C : Finset V) (S : V) :
    S ∈ downClosure G C ↔ S ∈ C ∨ ∃ R ∈ C, Condensation.ReachByStep G R S := by
  classical
  simp only [downClosure, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The down closure is closed under reference.** -/
theorem mem_downClosure_of_refs (G : Skeleton V) (C : Finset V) {R S : V}
    (hR : R ∈ downClosure G C) (hRS : Condensation.Refs G R S) :
    S ∈ downClosure G C := by
  rw [mem_downClosure_iff] at hR ⊢
  rcases hR with hR | ⟨T, hT, hTR⟩
  · exact Or.inr ⟨R, hR, Relation.TransGen.single hRS⟩
  · exact Or.inr ⟨T, hT, hTR.tail hRS⟩

/-- Closure under reference, in the form the operator's height products use. -/
theorem mem_downClosure_of_mult_ne_zero (G : Skeleton V) (C : Finset V)
    {R : V} (hR : R ∈ downClosure G C) (p : G.Production R) {S : V}
    (h : G.mult R p S ≠ 0) : S ∈ downClosure G C :=
  mem_downClosure_of_refs G C hR ⟨p, h⟩

end Skeleton

namespace DerivationLaw

open ScoreTransform GradedMass

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : Skeleton V}

/-! ### Monotonicity of the size gauge -/

omit [DecidableEq V] in
/-- **The size gauge is monotone in its parameter**, being a total of terms
each monotone in it. -/
theorem mgf_mono (L : ProperLaw G) {z z' : ℝ≥0∞} (h : z ≤ z') (R : V) :
    mgf L z R ≤ mgf L z' R := by
  rw [← scoreMgf_const L z R, ← scoreMgf_const L z' R]
  exact scoreMgf_mono L (fun _ _ => h) R

/-! ### The ladder -/

omit [DecidableEq V] in
/-- At exponent one the graded mass is the total mass. -/
theorem derivMass_one_eq_mass (L : ProperLaw G) (R : V) :
    GradedMass.derivMass L 1 R = mass L R := by
  rw [GradedMass.derivMass, mass]
  exact tsum_congr fun w => ENNReal.rpow_one _

/-- **The ladder's rungs are bounded by one**, at every exponent at least one and with no finiteness
hypothesis anywhere: the rungs are non-increasing in the exponent and the rung at exponent one is
the total mass. This is the sense in which the ladder has no finiteness boundary. Here `L` is
subcritical. -/
theorem derivMass_le_one (L : ProperLaw G) (hsub : IsSubcritical L) {β : ℝ}
    (hβ : 1 ≤ β) (R : V) : GradedMass.derivMass L β R ≤ 1 := by
  have h := derivMass_antitone (R := R) L hβ
  have hle : GradedMass.derivMass L β R ≤ GradedMass.derivMass L 1 R := h
  rwa [derivMass_one_eq_mass, mass_eq_one L hsub] at hle

omit [DecidableEq V] in
/-- At a whole-number exponent the graded mass is the plain power total. -/
theorem derivMass_natCast_eq_tsum_pow (L : ProperLaw G) (k : ℕ) (R : V) :
    GradedMass.derivMass L (k : ℝ) R = ∑' w : G.Derivation R, (DerivationLaw.derivMass L w) ^ k
        := by
  rw [GradedMass.derivMass]
  exact tsum_congr fun w => ENNReal.rpow_natCast _ k

omit [DecidableEq V] in
/-- **The ladder's closure equation at a whole-number exponent**: the same
one-step recursion the size gauge satisfies, with the production's weight
raised to the exponent as its coefficient. Raising to a whole-number power
distributes over the product over the offspring, which is the whole content. -/
theorem derivMass_natCast (L : ProperLaw G) (k : ℕ) {R : V}
    :
    GradedMass.derivMass L (k : ℝ) R
      = ∑ p : G.Production R, (L.productionLaw R p) ^ k
          * ∏ S : V, (GradedMass.derivMass L (k : ℝ) S) ^ (G.mult R p S) := by
  have key : ∑' w : G.Derivation R, (DerivationLaw.derivMass L w) ^ k
      = ∑ p : G.Production R, (L.productionLaw R p) ^ k
          * ∏ S : V, (∑' w : G.Derivation S, (DerivationLaw.derivMass L w) ^ k) ^ (G.mult R p S)
              := by
    refine tsum_derivation _ (fun _ w => (DerivationLaw.derivMass L w) ^ k)
      (fun p => (L.productionLaw R p) ^ k) ?_
    intro p ch
    change (L.productionLaw R p
      * ∏ c : Σ U : V, Fin (G.mult R p U), DerivationLaw.derivMass L (ch c.1 c.2)) ^ k = _
    rw [mul_pow, Finset.prod_pow]
  rw [derivMass_natCast_eq_tsum_pow, key]
  exact Finset.sum_congr rfl fun p _ => congrArg _
    (Finset.prod_congr rfl fun S _ => by rw [derivMass_natCast_eq_tsum_pow])

/-- **The diversity of order `k`**: the ladder's rung read as an effective
number of derivations. VALUE `1` at `k = 1` on every grammar (the exponent `1 / (1 - 1)` is `0`):
the diversity at order one is not this value but that of `DerivationLaw.renyiOrder` and
`Skeleton.renyiDiversity`. -/
noncomputable def renyiDiversity (L : ProperLaw G) (k : ℝ) (R : V) : ℝ≥0∞ :=
  (GradedMass.derivMass L k R) ^ (1 / (1 - k))

/-- **The collision diversity**: the reciprocal of the probability that two
independent derivations from a rule coincide. -/
noncomputable def collisionDiversity (L : ProperLaw G) (R : V) : ℝ≥0∞ :=
  (GradedMass.derivMass L 2 R)⁻¹

omit [DecidableEq V] in
/-- The collision diversity is the ladder's rung of order two. -/
theorem renyiDiversity_two_eq_collisionDiversity (L : ProperLaw G) (R : V) :
    renyiDiversity L 2 R = collisionDiversity L R := by
  rw [renyiDiversity, collisionDiversity, show (1 : ℝ) / (1 - 2) = -1 by norm_num,
    ENNReal.rpow_neg_one]

end DerivationLaw

end PricedGrammars
