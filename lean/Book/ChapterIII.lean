/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PricedGrammars
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Statements — Chapter III: Computing the pricing

This file states, as one Lean theorem per clause, the results labelled III.1, … of *Stochastic
Context-Free Grammars and the Harmonic Mean*. Each theorem's docstring opens with its label and the
statement. Each theorem is proved by `exact` with a term that names declarations of the library
`PricedGrammars`, so the theorem is the library's result assembled into the statement. Each
theorem's name says what the theorem proves, in the library's words; where the theorem restates one
theorem of the library it carries that theorem's name, with a word added where the bare name would
mislead or would repeat another statement's name. A statement about a witness grammar has a name
that begins `witness_` and names the grammar. The docstring head carries a key, such as E-III-1, and
a label, III.1, by which these docstrings cite the statement; the printed book numbers its results
by their place in its chapters. Two paragraphs recur in the docstrings. `Reading:` says how the
binders encode the sentence: which Lean object each symbol is, and how a quantifier or hypothesis is
carried. `Widened:` says where the theorem is more general than its clause in the chapter's usual
setting: a hypothesis it does not use, a wider range, or a fact it adds; the clause in that setting
follows. `*Name:*` gives the name a theorem has in the literature, or a descriptive one. A name in
backticks beside a hypothesis that is not read, such as `hΓ`, is only a name for it; the theorem has
no such binder. The clause is the statement a label names; words in quotation marks after a label,
or set beside the clause, are the wording the theorem formalises. Other labels name other things:
`W-III.8` a witness grammar of III.8, `III.M1` a theorem of the supporting mathematics, `III.D7` a
definition (listed under `Modeling decisions`), and `III.19(e)′`, with a prime, a supplement to
III.19(e). A label of another chapter, such as I.10, is stated in that chapter's file, under the key
E-I-10.

## Main results

* `realRadius_tangentMap_le_of_isNonnegFixedPoint`, `tangentMap_meanMat_comparison` (III.2, III.3):
  at the fixed point the solver Jacobian has `ρ(J) ≤ 1 − γ_min/Γ̄_max`, and is bounded by a multiple
  of the mean matrix's radius whose constant the witness
  `witness_hub_tangentMap_meanMat_comparison_eq` shows cannot be improved.
* the clauses E-III-6(a)–(e) (III.6): a global linear rate `1 − υ_min` with `υ_min ≥ γ_min/Γ̄_max`,
  from zero, from above and from a warm start, under every fair schedule; a bound on `υ_min` is
  computable from the structural bound before solving.
* the clauses E-III-7(i)–(vi) (III.7): a residual bounds the error, a subsolution with subcritical
  tangent yields a bracket, and a bracket on the solved charges certifies subcriticality of the
  output without the fixed point.
* `chargedIter_zero_isSubsolution_newtonBracket` (III.8): every iterate from `0` is a subsolution
  and supplies a bracket wherever its tangent map has spectral radius below one;
  `witness_abstention_one_lt_realRadius_tangentMap_zero` shows this can fail at the start.
* the clauses E-III-9(a)–(f) (III.9): from every supersolution the Newton–policy step is defined,
  stays a supersolution and decreases to the fixed point, with an exact error formula.
* `isProperLaw_stateLaw`, `stateLaw_eq_pricingOutput`, `isSubcriticalLaw_stateLaw`,
  `expectedCharge_stateLaw_le`, `newtonIter_stateLaw`,
  `witness_twoRules_pricingOutput_raises_supersolution` (III.9(g), the law read at a state): at a
  positive charge and positive shares, the law read at a nonnegative state is proper and strictly
  positive, at a supersolution (share scale at most one) and at Newton's iterates from it
  subcritical with expected charge at most the state, and is the pricing output at the solved
  charge; a witness shows the pricing output can raise a supersolution.
* the clauses E-III-10(a)–(d), `exists_sharp_overshoot` (III.10, III.11): each Newton–policy step
  gains at least one bit in the relative error, the step count from the structural start is doubly
  logarithmic in the tolerance, and the one-bit envelope is sharp.
* `isInexactSolve_sub_newtonStep_eq` (III.12): the step under an inexact inner solve is off by `(I −
  D_x)⁻¹v` exactly.
* `exists_charged_bounded_depth_defeated`, `exists_charged_depth_two_defeated` (III.14): no
  certificate of bounded depth certifies the one-bit bound on every admissible grammar; depth two
  already fails on a two-rule grammar.
* the clauses E-III-16(a)–(d) (III.16): pricing masked productions out has a convergent and a
  divergent regime, the second with a proper, strictly positive, subcritical limit law.
* the clauses E-III-17(a)–(c) (III.17): the charge ceiling is the radius of the reference matrix,
  and the selection bound, when each production references at most one rule; on one grammar it lies
  strictly above its value at every corner, and on another no single ray of charges approaches it
  and it lies strictly below the selection bound.
* the clauses E-III-18(a)–(d), the clauses E-III-19(a)–(e),
  `isSupersolution_inflated_shareStepPredictor_of_radius` (III.18, III.19, III.19(e)′): a layer
  inherits the rate; after a change of grammar, the rules that reach no changed rule keep their
  values and every fair iteration from the carried state converges to the new fixed point.
* `fderiv_chargedLfp_eq_inv_one_sub_solverJacobian` (III.20): the derivative of the solve is one
  linear solve in `I − J`.
* the clauses E-III-22(a) (III.22(a)): off the path class no sign holds for the gap
  `𝒫(β) − ln ρ(M_β)`; on `A → ⟨A⟩^k | ε` it changes sign exactly once, at every pricing.
* `sqrtPrimeChainWitness_exists_degree_two_pow`, `exp_neg_pressure_isLUB_tiltJacobian`,
  `certifiedPressure_enclosure` (III.21, III.22): the algebraic degree of the solved charges at
  rational charge and shares is not bounded by a polynomial in the grammar's size; the pressure is
  enclosed on the path class from a certified bracket.
* `finrank_adjoin_chargedLfp_le`, `finrank_adjoin_chargedLfp_le_of_isClosedShare` (III.21(e), the
  degree of the solved charges): over a field that holds the charge and the shares, the solved
  charges, and at a closed share vector the least fixed points on a productive support, generate an
  extension of degree at most `(1 + Σ_R n_R)^|V|`.
* `exists_quadGrammar_chargedLfp_eq_distinct_bodies` (III.24(b)): at a positive charge and
  unnormalised shares of rational values, every positive real root of a nonzero rational polynomial
  of degree at most two, and every positive rational, is a solved charge of a grammar in which no
  two productions of a rule have the same body.
* `hasFDerivAt_reciprocalPhi`, `reciprocalTangentMap_eq`, `witness_stayRule_one_lt_realRadius`,
  `witness_stayRule_newtonStepBelow_neg`, `not_isSubsolution_const_of_lt_sum` (III.25, the
  reciprocal pricing map): the matrix `K_x` is the derivative of the reciprocal pricing map and
  differs from the tangent map by diagonal factors, and witnesses show that above share scale one it
  can be supercritical, its step negative and the constant start no subsolution.
* `realRadius_reciprocalTangentMap_lt_one`, `isSubsolution_newtonStepBelow`,
  `chargedPhiAtShares_le_newtonStepBelow`, `newtonStepBelow_le`, `newtonStepBelow_eq_self_iff`,
  `inv_newtonStepBelow_eq_sub`, `newtonStepBelow_pos_of_realRadius_lt_one`,
  `isSubsolution_newtonStepBelow_of_realRadius_lt_one`, `newtonStepBelow_le_of_realRadius_lt_one`,
  `realRadius_reciprocalTangentMap_lt_one_of_shareScale_le_one` (III.25(a), (b), Newton's step from
  below): at a subsolution, or at a nonnegative state with `ρ(K_x) < 1`, which holds at every such
  state at share scale at most one, Newton's step from below is a subsolution below the solved
  charge, and from a subsolution it gains at least one operator step and stands still only at the
  solved charge.
* `relError_newtonStepBelow_le_onebitEnvelope`, `errorNorm_newtonStepBelow_le_and_le_min`,
  `errorNorm_newtonIterBelow_le_inv_pow`, `errorNorm_newtonIterBelow_le_of_stepCount_le`,
  `tendsto_newtonIterBelow`, `newtonStepBelow_zero`, `isSubsolution_chargedPhiAtShares_zero`,
  `errorNorm_newtonIterBelow_leastCharge_le` (III.25(c), (d), rate and convergence from below): the
  step from below gains at least a bit in the relative error and converges doubly exponentially, and
  the iteration converges from every subsolution; from the state zero its first step is the pricing
  map at zero, a strictly positive subsolution, and from the least charge a step count holds at a
  share vector.
* `newtonIter_bracket`, `newtonIter_le_mul_newtonIterBelow`, `statePolicy_eq_solvedPolicy`,
  `conductance_statePolicy`, `energy_stateLaw`, `inv_conductance_le_and_le_energy` (III.25(e), (f),
  the bracket): the iterations from below and from above bracket the solved charge and converge to
  it, the step from below being the reciprocal of a conductance and the step from above an energy.
* the clauses E-III-40(a)–(d) (III.40): at a positive charge of rational values and nonnegative
  shares of rational values with a productive support, whether a solved charge or an output
  probability is at most a rational number, and every other comparison of them by a rational
  polynomial, is decided.
* `finrank_adjoin_sqrt_primes` (III.M1, supporting mathematics, no grammar): the square roots of
  a finite set of primes generate over `ℚ` a field of degree `2^{|S|}`.
* the clauses E-III-M2(a)–(g), E-III-M3(a)–(c) (III.M2, III.M3, supporting mathematics, no
  grammar): an irreducible quintic with two to four real roots, with the criteria it stands on; a
  partial-fraction form with positive rational coefficients.
* the clauses E-III-M80(a), (b) (III.M80, supporting mathematics, no grammar): finitely many real
  algebraic numbers are rational polynomials in one bracketed root; a common zero with algebraic
  coordinates is found by search.

## Modeling decisions

Each theorem's `Reading:` paragraph repeats the conventions below that it uses.

* **Skeleton.** A skeleton is `G : Skeleton V` over a finite rule type, every rule has a production
  (`n_R ≥ 1`) and the skeleton is productive (`hG : G.Productive`). A theorem carries only the
  binders its statement shows: where a proof needs no `hG` (or another standing hypothesis), the
  binder is absent and the docstring says so in a `Widened:` line.
* **Admissibility.** An admissible grammar is `G.IsAdmissibleGrammar s γ`: preconditioned
  at the start rule `s`, productive, and the charge positive on every active production; nothing
  else is assumed. On a preconditioned skeleton every rule is reachable, so "positive on every
  active production" is positivity everywhere; the general statements of this chapter are
  therefore stated on `G.Productive` and `hγ : G.IsPositiveCharge γ`, which is strictly
  wider than admissibility (it drops preconditioning, so it also covers grammars with unreachable
  rules) and so covers every admissible grammar at every positive charge.
  `G.IsAdmissibleGrammar s γ` itself appears only where a statement asserts that a grammar is
  admissible — the witnesses, and III.22, whose objects are read on the reach of a start.
* **Charge.** A charge is a separate production function `γ : G.ProdFun`, never the `cost` field.
  The least charge `γ_min` is `G.leastCharge γ`, which needs a production: the instance
  `[Nonempty ((R : V) × G.Production R)]` is carried only by theorems that mention `γ_min` (it
  excludes only the skeleton with no rule, which is never admissible); III.7(vi), whose certificate
  clause reads a free certified bound `ρ^hi`, carries `[Nonempty V]` for the same reason. `γ_max`
  is `G.maxCharge γ`, `n_max` (III.D1) is `G.maxDeg`, `depth_max` (the largest productive depth)
  is `G.depthMax`, `|c|_max` is `G.maxMult`, `m_min` is `G.minMult m`.
* **Shares.** The standing setting (III.D1) is a share vector, `hm : G.IsShareVector m`; the
  statements made at unnormalised shares (`m > 0`: III.1, III.7(i), (vi), III.9(b), (e), (f), (g),
  III.10(a)–(c), (e), III.20, III.21(c)–(e), III.24(a), (c), (d) and the form of (b) with
  different bodies, III.25 except its step count from the least charge) take
  `hm : G.IsUnnormalizedShares m`. Equal shares and the unit charge in witnesses are `G.equalShares`
  and `G.unitCharge`.
* **The fixed point.** `Γ̄` is a given nonnegative fixed point `Γ`, `hΓ : G.IsNonnegFixedPoint γ m
  Γ` (unique in this setting, I.10), never the from-zero solve `G.chargedLfp` (which has a junk
  value, a default without meaning, where the iteration does not converge), except where an object
  of the library is stated at `chargedLfp` (III.9(g), the first-order predictor, III.19(e), III.20)
  — each a checked property that holds whatever that object's value — in III.20, where the map
  `(γ, m) ↦ Γ̄_{γ,m}` is exactly that one, and in III.21(e), which is stated on a productive
  skeleton or on the least fixed points. `Γ̄_max` is `Real.vectorMax Γ`.
* **Solver objects (III.D2–D15).** `Φ_{γ,m}` is `G.chargedPhiAtShares γ m`; the production charge
  `γ_x(p)` is `G.prodCharge γ x p`; the residual `e_x` is `G.residual γ m x`; the error `ξ_x` is
  `errorVec Γ x`, its norm `ξ^rel_∞ = ‖x − Γ̄‖_{Γ̄}` is `errorNorm Γ x`, the solved-charge norm
  is `Matrix.weightedSupNorm Γ`, `ξ^rel_R` is `relError Γ x R`; the ratios `t_p`, `υ_R` are
  `G.prodRatio γ Γ x p`, `G.ruleRatio γ m Γ x R`; the tangent map `D_x` is `G.tangentMap γ m x`
  (so `J` is `G.tangentMap γ m Γ`), `Φ^lin_x(0)` is `G.tangentConst γ m x`, `Φ^lin_y(z)` is
  `G.tangentAffine γ m y z`; the remainder `rem_x` is `G.remainder γ m Γ x` and the error source
  `src_x` is `G.errorSource γ m Γ x`; the Newton–policy step `x⁺` is `G.newtonStep γ m x` and its
  iterates `G.newtonIter γ m x j`; `υ_min` is `G.chargedFloorModulus γ m Γ`; `bnd` is
  `G.structuralBound γ m`; the one-bit envelope `Env_{ξ^rel_∞}(u)` is `onebitEnvelope μ η`;
  `steps` is `stepCount`; `‖(I − D_x)⁻¹‖_{Γ̄}` is `G.newtonLipschitz γ m Γ x`; the output `P` and
  mean matrix `M` are `G.pricingOutput γ m Γ` and `G.meanMat γ m Γ`; the priced average `⟨f⟩_R`
  (II.D1) is `G.pricedAvg (G.pricingOutput γ m Γ) R f`; spectral radii are `Matrix.realRadius`;
  `(I − A)⁻¹` is Mathlib's matrix inverse.
* **Newton steps.** `G.newtonStep` uses the unguarded matrix inverse (junk `0` where `I − D_x` is
  singular). Every clause about a Newton step is either at a supersolution (where III.9(a) gives
  `ρ(D_x) < 1`) or carries the hypothesis `Matrix.realRadius (G.tangentMap γ m x) < 1` (III.7(iii),
  III.8, III.9(f), III.19(c),(e)); III.9(e) is read under invertibility of `I − D_x`, the domain of
  both steps.
* **Iterations.** The scheduled iteration is `G.chargedIter γ m U x₀`, fairness
  `Skeleton.IsFair U`, epochs `Epochs.IsEpoch G U a b`, the
  one-epoch check is `G.IsSupersolution` / `G.IsSubsolution` (III.D7).
* **Frame, ceiling, masks, layers, changes.** The certificate frame (III.D10) is
  `G.chargedCertProfile` (`Ψ₂`), `G.chargedTruncSum` (`𝒮_K`), `G.IsChargedFeasibleProfile`,
  `G.chargedDepthOp`, `G.chargedDepthSlack`, `G.ChargedDepthRuleAt`, `G.ChargedMixedDepthRule`,
  `IsDepthAssignment`, `IsCertificateOfDepthAt`, `G.chargedDepthOneDefect` (`Ψ_def`),
  `G.chargedCertTotal` (`tot`). The ceiling objects (III.D11) are `G.witnessShare m` (`m^wit_m`),
  `G.referenceMatrix m` (`E^m_D`), `G.selectionBound m` (`ρ_sel`), `G.ceilingConst m` (`κ`) with its
  reading as a bound `G.CeilingBoundedBy m` and `G.ceilingMeanMatrix γ m` (`M_{γ,m}`). The
  production-count-kept masked operator (III.D12) is `G.productionCountKeptPhi γ m A` with kept set
  `A : G.KeptSet` (one spelling in every clause of III.16), its from-zero solve
  `G.productionCountKeptChargedLfp γ m A` and law `G.productionCountKeptLaw γ m A`; `Prod(G_A)` is
  `(G.maskSub A).IsProductive`. The layer (III.D9) is `G.layerSkeleton Vsol` with charge
  `G.layerCharge Vsol γ u`, shares `G.layerShares Vsol m`, restriction
  `Skeleton.layerRestrict Vsol`; a change of grammar is `chg : GrammarChange G G'` with
  `chg.changedRules`, `chg.unaffectedRules` (`V_sol`), `chg.carriedState` (the carried state: `Γ̄`
  extended by any nonnegative values on new rules). The sensitivities (III.D15) are
  `G.chargePartial`, `G.sharePartial` and their differentials `G.chargeDifferential`,
  `G.shareDifferential`. Definitions of other chapters: I.D13 a mask and its shares, I.D14 the
  component systems and the effective charge, II.D1 the priced averages, II.D8 the census and the
  pressure.
* **Pressure objects (III.D13, from Chapter II).** `M_β` is `G.poweredMatrix Q β` at a law `Q`,
  `𝒫` is `G.realPressure Q s`, `r` is `G.sizeDecayRate Q s`; the path class is
  `Condensation.IsPathClassFrom G s`. This file defines none of them.
* **Witnesses.** The skeletons `hub` and `abstention` are defined here; the witnesses of III.9(g),
  III.15(c), III.17, III.21, III.22(b), III.24 and III.25 are skeletons of the library, and some
  statements (III.11, III.14(a), (b), and clauses of III.21 and III.24) assert that a grammar exists
  over a finite rule type.
* **The pricing output.** `P` always denotes the pricing output: it is enclosed from bracketing
  states (III.7(vi)), powered into `M_β` (III.22) and read in the masked limits (III.16).
* **Steps from below and laws read at a state (III.9(g), III.25).** Newton's step from below is
  `newtonStepBelow`, its iterates `newtonIterBelow`, the reciprocal pricing map and its tangent map
  `reciprocalPhi` and `reciprocalTangentMap`, the law and the policy read at a state `stateLaw` and
  `statePolicy`. The energy and the conductance are those of II.63, in `ℝ≥0∞`.
* **The field of the data (III.21(e)).** The charge and the shares take values in the image of any
  field with a ring map to `ℝ`; the rational numbers are the first case.

## Scope

This file proves nothing new: every theorem is `exact` of a term over the library. The claim of each
theorem is its type; a `Reading:` paragraph explains how the type encodes the sentence and adds
nothing to it. Besides the theorems, the file defines the witness skeletons `hub` and `abstention`
and the tangent margin `tangentMargin` of III.19(e)′; the facts about the witnesses are proved in
the library. The explicit radius III.19(e)′ is stated as
`isSupersolution_inflated_shareStepPredictor_of_radius`. No open
question is stated here.
-/

@[expose] public section

open Filter Topology Asymptotics
open scoped BigOperators Matrix

namespace PricedGrammars.Book.ChapterIII

open PricedGrammars Skeleton

/-! ### Witness skeletons -/

/-- **Witness W-III.3** (the hub; III.3, reused by III.6(e)): one rule with `k + 1`
productions, the first `k` referencing the rule once, the last terminal. At the unit charge and
equal shares its solved charge is `√(k+1)`. -/
abbrev hub (k : ℕ) : Skeleton Unit where
  Production _ := Fin (k + 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) < k then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **Witness W-III.8** (III.8, reused by III.9(f)): one rule with two productions,
`⟨R⟩⟨R⟩⟨R⟩` (production `0`) and a terminal one (production `1`). At the unit charge and equal
shares the tangent map at the start state `0` is the `1 × 1` matrix `3/2`. -/
abbrev abstention : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 3 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-! ### III.1 — tangent envelope; exact expansion; floors -/

/-- **E-III-1** (III.1). For all trial states `y, z` and every `m > 0`: (a)
`Φ^lin_y(y) = Φ(y)`, and `Φ` is smooth near the state space with `DΦ(y) = D_y`; (b)
`Φ^lin_y(z)(R) − Φ(z)(R) = (1/n_R) Σ_p m_p γ_z(p)(Φ(y)(R)/γ_y(p) − Φ(z)(R)/γ_z(p))² ≥ 0`;
(c) hence `Φ(z) = min_y Φ^lin_y(z)`,
attained at `y = z`: `Φ` is the lower envelope of its tangent maps; (d) at a share vector,
`Φ^lin_y(0) ≥ γ_min 𝟙`.

Reading: at unnormalised shares (`m > 0`); `Φ^lin_y(z)` is `G.tangentAffine γ m y z`, `γ_x(p)` is
`G.prodCharge γ x p`. "Smooth on a neighbourhood of `[0,∞)^V`" is `ContDiffAt ℝ ⊤` at every trial
state (a `ContDiffAt` statement is already a statement about a neighbourhood), and `DΦ(y) = D_y` is
`HasFDerivAt` with the linear map of `G.tangentMap γ m y`. "(c) `min`" is `IsLeast` of the set of
values `Φ^lin_y(z)(R)` over trial states `y`, whose membership clause is the attainment at `y = z`
through (a). (d) carries its own extra hypothesis `hm' : G.IsShareVector m`.
Widened: productivity of `G` is not read. -/
theorem chargedPhiAtShares_isLeast_tangentAffine {V : Type*} [Fintype V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ y : V → ℝ, IsTrialState y →
      G.tangentAffine γ m y y = G.chargedPhiAtShares γ m y ∧
      ContDiffAt ℝ ⊤ (G.chargedPhiAtShares γ m) y ∧
      HasFDerivAt (G.chargedPhiAtShares γ m)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (G.tangentMap γ m y))) y) ∧
    (∀ y z : V → ℝ, IsTrialState y → IsTrialState z → ∀ R : V,
      G.tangentAffine γ m y z R - G.chargedPhiAtShares γ m z R =
        1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ z p *
          (G.chargedPhiAtShares γ m y R / G.prodCharge γ y p -
            G.chargedPhiAtShares γ m z R / G.prodCharge γ z p) ^ 2 ∧
      0 ≤ G.tangentAffine γ m y z R - G.chargedPhiAtShares γ m z R) ∧
    (∀ z : V → ℝ, IsTrialState z → ∀ R : V,
      IsLeast {t : ℝ | ∃ y : V → ℝ, IsTrialState y ∧ G.tangentAffine γ m y z R = t}
        (G.chargedPhiAtShares γ m z R)) ∧
    (G.IsShareVector m → ∀ y : V → ℝ, IsTrialState y → ∀ R : V,
      G.leastCharge γ ≤ G.tangentConst γ m y R) := by
  exact ⟨fun _ hy => ⟨tangentAffine_self γ m _, contDiffAt_chargedPhiAtShares hγ hm hy,
      ChargedSolveAnalytic.hasFDerivAt_chargedPhiAtShares hγ hm hy⟩,
    fun _ _ hy hz R => ⟨tangentAffine_sub_chargedPhiAtShares_eq hγ hm hy hz R,
      sub_nonneg_of_le (chargedPhiAtShares_le_tangentAffine hγ hm hy hz R)⟩,
    fun _ hz R => isLeast_tangentAffine hγ hm hz R,
    fun hm' _ hy R => leastCharge_le_tangentConst hγ hm' hy R⟩

/-! ### III.2 — the Jacobian at the fixed point -/

/-- **E-III-2** (III.2). At the fixed point, `Γ̄ = Φ^lin_{Γ̄}(0) + JΓ̄`
and `ρ(J) ≤ 1 − γ_min/Γ̄_max`.

Reading: `J = D_{Γ̄}` is `G.tangentMap γ m Γ`, `Φ^lin_{Γ̄}(0)` is `G.tangentConst γ m Γ`,
`γ_min` is `G.leastCharge γ`, `Γ̄_max` is `Real.vectorMax Γ`, `ρ` is `Matrix.realRadius`.
That `J = DΦ(Γ̄)`, `ρ(J) < 1` and `I − J` is invertible is I.21(c), not restated here. Widened:
productivity of `G` is not read. -/
theorem realRadius_tangentMap_le_of_isNonnegFixedPoint {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    Γ = G.tangentConst γ m Γ + G.tangentMap γ m Γ *ᵥ Γ ∧
      Matrix.realRadius (G.tangentMap γ m Γ) ≤ 1 - G.leastCharge γ / Real.vectorMax Γ := by
  exact ⟨Skeleton.eq_tangentConst_add_tangentMap_mulVec hΓ,
    Skeleton.realRadius_tangentMap_le_one_sub_leastCharge_div hγ hm hΓ.isSupersolution⟩

/-! ### III.3 — spectral comparison with the mean matrix -/

/-- **E-III-3** (III.3, the two inequalities). At the fixed point, entrywise
`J[R,S]·(γ_min + Γ̄(S)) ≤ Γ̄(R)·M[R,S]`; hence `ρ(J) ≤ (Γ̄_max/(γ_min + Γ̄_max))·ρ(M)`.

Reading: `M` is `G.meanMat γ m Γ` (the mean matrix of the pricing output at `Γ̄`); `J`, `γ_min`,
`Γ̄_max`, `ρ` as in E-III-2. The sharpness sentence is
`witness_hub_tangentMap_meanMat_comparison_eq`. Widened: productivity of
`G` is not read. -/
theorem tangentMap_meanMat_comparison {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ R S, G.tangentMap γ m Γ R S * (G.leastCharge γ + Γ S) ≤ Γ R * G.meanMat γ m Γ R S) ∧
      Matrix.realRadius (G.tangentMap γ m Γ) ≤
        Real.vectorMax Γ / (G.leastCharge γ + Real.vectorMax Γ) * Matrix.realRadius
            (G.meanMat γ m Γ)
            := by
  exact PricedGrammars.Skeleton.tangentMap_meanMat_comparison hγ hm hΓ

/-- **E-III-3, witness** (III.3, sharpness sentence and W-III.3). The
constant cannot be improved: there are admissible grammars with `Γ̄_max/γ_min` arbitrarily large on
which both inequalities of E-III-3 are equalities — the hub `hub k` at the unit
charge and equal shares, whose solved charge is `√(k+1)`.

Reading: witness grammar. "Arbitrarily large" is carried by `Γ̄_max/γ_min = √(k+1)` for every `k`;
the grammar is admissible at its one rule, at the unit charge (`IsAdmissibleGrammar`:
preconditioned, productive, positive charge). The witness values `ρ(M) = (Γ̄−1)/Γ̄`, `ρ(J) =
(Γ̄−1)/(Γ̄+1)` are not stated. -/
theorem witness_hub_tangentMap_meanMat_comparison_eq (k : ℕ) :
    (hub k).IsAdmissibleGrammar () (hub k).unitCharge ∧
      (hub k).IsShareVector (hub k).equalShares ∧
      (hub k).IsNonnegFixedPoint (hub k).unitCharge
        (hub k).equalShares (fun _ => Real.sqrt (k + 1)) ∧
      Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1)) /
          (hub k).leastCharge (hub k).unitCharge = Real.sqrt (k + 1) ∧
      (∀ R S, (hub k).tangentMap (hub k).unitCharge
            (hub k).equalShares (fun _ => Real.sqrt (k + 1)) R S *
          ((hub k).leastCharge (hub k).unitCharge + Real.sqrt (k + 1)) =
        Real.sqrt (k + 1) * (hub k).meanMat (hub k).unitCharge
            (hub k).equalShares (fun _ => Real.sqrt (k + 1)) R S) ∧
      Matrix.realRadius ((hub k).tangentMap (hub k).unitCharge
          (hub k).equalShares (fun _ => Real.sqrt (k + 1))) =
        Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1)) /
            ((hub k).leastCharge (hub k).unitCharge +
              Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1))) *
          Matrix.realRadius ((hub k).meanMat (hub k).unitCharge
            (hub k).equalShares (fun _ => Real.sqrt (k + 1))) := by
  exact ⟨PricedGrammars.HubWitness.hub_isAdmissibleGrammar k, isShareVector_equalShares,
      PricedGrammars.HubWitness.hub_isNonnegFixedPoint k,
      PricedGrammars.HubWitness.hub_vectorMax_div_leastCharge k,
      PricedGrammars.HubWitness.hub_tangentMap_mul_eq k,
      PricedGrammars.HubWitness.hub_realRadius_tangentMap_eq k⟩

/-! ### III.4 — master identity; the error source is a variance -/

/-- **E-III-4** (III.4). For every trial state `x`: `Φ(x) = Γ̄ + J(x − Γ̄) − rem_x` with
`rem_x ≥ 0`. For a supersolution `x`: `e_x = (I − J)ξ + rem_x`; `src_x ≤ rem_x ≤ (1+ξ^rel_∞)src_x`;
`src_x(R) = Γ̄(R)·⟨(υ_R t − 1)²⟩_R` with `⟨υ_R t⟩_R = 1` and
`υ_R t_p ∈ [1/(1+ξ^rel_∞), 1+ξ^rel_∞]`; so `‖src_x‖_{Γ̄} ≤ (ξ^rel_∞)²/(1+ξ^rel_∞)`.

Reading: `rem_x` is `G.remainder γ m Γ x`, `src_x` is `G.errorSource γ m Γ x`, `ξ` is `errorVec Γ
x`, `ξ^rel_∞` is `errorNorm Γ x`, `υ_R` is `G.ruleRatio γ m Γ x R`, `t_p` is `G.prodRatio γ Γ x p`,
`⟨f⟩_R` is `G.pricedAvg (G.pricingOutput γ m Γ) R f`, `‖·‖_{Γ̄}` is `Matrix.weightedSupNorm Γ`. The
first sentence is at every trial state, the rest at every supersolution.
Widened: productivity of `G` is not read. -/
theorem chargedPhiAtShares_eq_tangentMap_sub_remainder {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ x : V → ℝ, IsTrialState x →
      G.chargedPhiAtShares γ m x = Γ + G.tangentMap γ m Γ *ᵥ errorVec Γ x - G.remainder γ m Γ x ∧
      ∀ R, 0 ≤ G.remainder γ m Γ x R) ∧
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      G.residual γ m x = errorVec Γ x - G.tangentMap γ m Γ *ᵥ errorVec Γ x +
          G.remainder γ m Γ x ∧
      (∀ R, G.errorSource γ m Γ x R ≤ G.remainder γ m Γ x R) ∧
      (∀ R, G.remainder γ m Γ x R ≤ (1 + errorNorm Γ x) * G.errorSource γ m Γ x R) ∧
      (∀ R, G.errorSource γ m Γ x R = Γ R * G.pricedAvg (G.pricingOutput γ m Γ) R
        (fun p => (G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p - 1) ^ 2)) ∧
      (∀ R, G.pricedAvg (G.pricingOutput γ m Γ) R
        (fun p => G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p) = 1) ∧
      (∀ (R : V) (p : G.Production R), 1 / (1 + errorNorm Γ x) ≤
          G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p ∧
        G.ruleRatio γ m Γ x R * G.prodRatio γ Γ x p ≤ 1 + errorNorm Γ x) ∧
      Matrix.weightedSupNorm Γ (G.errorSource γ m Γ x) ≤ errorNorm Γ x ^ 2 / (1 + errorNorm Γ x)
          := by
  exact ⟨fun x hx => ⟨chargedPhiAtShares_eq_add_mulVec_sub_remainder hγ hm.1 hΓ hx,
      remainder_nonneg_of_isPositiveCharge hγ hm Γ hx⟩, fun x hx =>
      ⟨residual_eq_errorVec_sub_add_remainder hγ hm hΓ hx,
      errorSource_le_remainder hγ hm hΓ hx,
      remainder_le_one_add_errorNorm_mul_errorSource hγ hm hΓ hx,
      errorSource_eq_mul_pricedAvg_sq hγ hm hΓ hx,
      pricedAvg_ruleRatio_mul_prodRatio_eq_one
      hγ hm hΓ hx, ruleRatio_mul_prodRatio_mem_window hγ hm hΓ hx,
      weightedSupNorm_errorSource_le hγ hm hΓ hx⟩⟩

/-! ### III.5 — what the solver adds to I.2: the Newton rescale -/

/-- **E-III-5** (III.5, rescale, solver clause). For `λ > 0`:
`D^{λγ}_{λx} = D^γ_x`, `Φ^{lin,λγ}_{λx}(0) = λ Φ^{lin,γ}_x(0)` and
`(λx)⁺` at `λγ` equals `λx⁺` step for step, and
`e`, `ξ`, `src_x`, `rem_x` scale by `λ`, so `ξ^rel_∞`, `ξ^rel` and `‖e_x‖_{Γ̄}` are invariant.

Reading: the rescale of iterations, stopping tolerances, super- and subsolutions and `bnd` is I.18,
cited, not restated here. `λγ` is `fun R p => lam * γ R p` and `λx` is `fun R => lam * x R`; the
reference `Γ` (the clause's `Γ̄`, here any vector) is rescaled with the state (at the fixed point,
`λΓ̄` is the fixed point at `λγ`, I.18). `γ` and `m` are arbitrary. "Step for step" is the identity
at every iterate `G.newtonIter`. "Every bound of III.6–III.14 is invariant; every statement proved
in the step family transfers to every charge" is what these identities are used for, not a further
claim.
Widened: the trial-state premise `IsTrialState x`, productivity
of `G`, positivity of `γ` (`hγ`), the share-vector property of `m` (`hm`) and the fixed-point
property of `Γ` (`hΓ`) are not read. -/
theorem solverCalculus_smul_smul {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun) (Γ : V → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    ∀ x : V → ℝ,
      G.tangentMap (fun R p => lam * γ R p) m (fun R => lam * x R) = G.tangentMap γ m x ∧
      G.tangentConst (fun R p => lam * γ R p) m (fun R => lam * x R) =
        (fun R => lam * G.tangentConst γ m x R) ∧
      (∀ j : ℕ, G.newtonIter (fun R p => lam * γ R p) m (fun R => lam * x R) j =
        (fun R => lam * G.newtonIter γ m x j R)) ∧
      G.residual (fun R p => lam * γ R p) m (fun R => lam * x R) =
        (fun R => lam * G.residual γ m x R) ∧
      errorVec (fun R => lam * Γ R) (fun R => lam * x R) = (fun R => lam * errorVec Γ x R) ∧
      G.errorSource (fun R p => lam * γ R p) m (fun R => lam * Γ R) (fun R => lam * x R) =
        (fun R => lam * G.errorSource γ m Γ x R) ∧
      G.remainder (fun R p => lam * γ R p) m (fun R => lam * Γ R) (fun R => lam * x R) =
        (fun R => lam * G.remainder γ m Γ x R) ∧
      errorNorm (fun R => lam * Γ R) (fun R => lam * x R) = errorNorm Γ x ∧
      (∀ R, relError (fun R => lam * Γ R) (fun R => lam * x R) R = relError Γ x R) ∧
      Matrix.weightedSupNorm (fun R => lam * Γ R)
          (G.residual (fun R p => lam * γ R p) m (fun R => lam * x R)) =
        Matrix.weightedSupNorm Γ (G.residual γ m x) := by
  exact ChargeRescale.solverCalculus_smul_smul G γ m Γ hlam

/-! ### III.6 — global two-sided linear rate; warm starts -/

/-- **E-III-6(a)** (III.6(a)). On an admissible grammar at `(γ, m)`:
`υ_min ∈ (0,1]`, `υ_min ≥ γ_min/Γ̄_max`, and `υ_min ≥ γ_min/max_R bnd(R)` (computable before
solving).

Reading: `υ_min = min_R Φ(0)(R)/Γ̄(R)` is `G.chargedFloorModulus γ m Γ`; `max_R bnd(R)` is
`Real.vectorMax (G.structuralBound γ m)`. The statement does not ask that `G` be productive: at a
positive charge and a share vector a nonnegative fixed point exists only on a productive skeleton
(I.10(a), `exists_isNonnegFixedPoint_iff_and_unique`), so `hΓ` gives it. -/
theorem floorModulus_bounds {V : Type*} [Fintype V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    0 < G.chargedFloorModulus γ m Γ ∧ G.chargedFloorModulus γ m Γ ≤ 1 ∧
      G.leastCharge γ / Real.vectorMax Γ ≤ G.chargedFloorModulus γ m Γ ∧
      G.leastCharge γ / Real.vectorMax (G.structuralBound γ m) ≤ G.chargedFloorModulus γ m Γ
          := by
  exact ChargedRate.floorModulus_bounds G
    (ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ hm hΓ) γ m hγ hm Γ hΓ

/-- **E-III-6(b)** (III.6(b)). Synchronous iteration:
`Γ̄ − Φ^{[j]}(0) ≤ (1−υ_min)^j Γ̄` and `Φ^{[j]}(aΓ̄) − Γ̄ ≤ (1−υ_min)^j (a−1) Γ̄` for `a ≥ 1`.

Reading: `Φ^{[j]}` is the `j`-fold iterate `(G.chargedPhiAtShares γ m)^[j]`; inequalities are
entrywise. That `G` is productive follows from the fixed point, as in E-III-6(a). -/
theorem iterate_envelopes {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ (j : ℕ) (R : V), Γ R - (G.chargedPhiAtShares γ m)^[j] 0 R ≤
        (1 - G.chargedFloorModulus γ m Γ) ^ j * Γ R) ∧
      ∀ a : ℝ, 1 ≤ a → ∀ (j : ℕ) (R : V),
        (G.chargedPhiAtShares γ m)^[j] (fun S => a * Γ S) R - Γ R ≤
          (1 - G.chargedFloorModulus γ m Γ) ^ j * (a - 1) * Γ R := by
  exact ChargedRate.iterate_envelopes G γ m hγ hm Γ hΓ

/-- **E-III-6(c)** (III.6(c)). For every schedule and every sequence of
epochs, the state after `j` epochs obeys the same two envelopes as E-III-6(b), from `0` and from
`aΓ̄`.

Reading: a sequence of epochs is `b : ℕ → ℕ` with `[b j, b (j+1))` an epoch for every `j`; "the
state after `j` epochs" is the state at time `b j` (steps before `b 0` are allowed; they only help,
the runs being monotone). A schedule with a sequence of epochs is fair, so fairness is not asked
beside it. That `G` is productive follows from the fixed point, as in E-III-6(a). -/
theorem epoch_envelopes {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ U : ℕ → Finset V, ∀ b : ℕ → ℕ,
      (∀ j, Epochs.IsEpoch G U (b j) (b (j + 1))) → ∀ (j : ℕ) (R : V),
        Γ R - G.chargedIter γ m U 0 (b j) R ≤ (1 - G.chargedFloorModulus γ m Γ) ^ j * Γ R ∧
        ∀ a : ℝ, 1 ≤ a →
          G.chargedIter γ m U (fun S => a * Γ S) (b j) R - Γ R ≤
            (1 - G.chargedFloorModulus γ m Γ) ^ j * (a - 1) * Γ R := by
  exact ChargedRate.epoch_envelopes G γ m hγ hm Γ hΓ

/-- **E-III-6(d)** (III.6(d), warm start). For every trial state `x₀ ≤ aΓ̄` (`a ≥ 1`) and every
schedule, after `j` epochs
`−(1−υ_min)^j Γ̄ ≤ x − Γ̄ ≤ (1−υ_min)^j (a−1) Γ̄`.

Reading: a trial state is `IsTrialState x₀` (`x₀ ≥ 0`); epochs and "after `j` epochs" as in
E-III-6(c). That `G` is productive follows from the fixed point, as in E-III-6(a). -/
theorem warmStart_envelopes {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ (x₀ : V → ℝ) (a : ℝ), 1 ≤ a → IsTrialState x₀ → (∀ R, x₀ R ≤ a * Γ R) →
      ∀ U : ℕ → Finset V, ∀ b : ℕ → ℕ,
        (∀ j, Epochs.IsEpoch G U (b j) (b (j + 1))) → ∀ (j : ℕ) (R : V),
          -((1 - G.chargedFloorModulus γ m Γ) ^ j * Γ R) ≤ G.chargedIter γ m U x₀ (b j) R - Γ R ∧
          G.chargedIter γ m U x₀ (b j) R - Γ R ≤
            (1 - G.chargedFloorModulus γ m Γ) ^ j * (a - 1) * Γ R := by
  exact ChargedRate.warmStart_envelopes G γ m hγ hm Γ hΓ

/-- **E-III-6(e)** (III.6(e)). The floor `υ_min = γ_min/Γ̄_max` is attained on
admissible grammars with `Γ̄_max/γ_min` arbitrarily large: W-III.3's hub `hub k` at the
unit charge and equal shares.

Reading: witness grammar; "arbitrarily large" is `Γ̄_max/γ_min = √(k+1)` for every `k`;
admissibility as in `witness_hub_tangentMap_meanMat_comparison_eq`. -/
theorem witness_hub_chargedFloorModulus_eq (k : ℕ) :
    (hub k).IsAdmissibleGrammar () (hub k).unitCharge ∧
      (hub k).IsShareVector (hub k).equalShares ∧
      (hub k).IsNonnegFixedPoint (hub k).unitCharge
        (hub k).equalShares (fun _ => Real.sqrt (k + 1)) ∧
      (hub k).chargedFloorModulus (hub k).unitCharge
          (hub k).equalShares (fun _ => Real.sqrt (k + 1)) =
        (hub k).leastCharge (hub k).unitCharge /
          Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1)) ∧
      Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1)) /
          (hub k).leastCharge (hub k).unitCharge = Real.sqrt (k + 1) := by
  exact ⟨HubWitness.hub_isAdmissibleGrammar k, isShareVector_equalShares,
      HubWitness.hub_isNonnegFixedPoint k, HubWitness.hub_chargedFloorModulus k,
      HubWitness.hub_vectorMax_div_leastCharge k⟩

/-! ### III.7 — residual certificates; brackets; propose and check -/

/-- **E-III-7(i)** (III.7(i)). For every trial
state `x`: `x − Γ̄ ≤ (I − J)⁻¹ e_x`.

Reading: at unnormalised shares; `(I − J)⁻¹` is the matrix inverse of `1 − G.tangentMap γ m Γ`
(invertible here, I.21(c), so the junk value does not fire); inequality entrywise.
Widened: productivity of `G` is not read. -/
theorem sub_fixedPoint_le_inv_one_sub_tangentMap_mulVec_residual {V : Type*} [Fintype V]
    [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, IsTrialState x → ∀ R,
      x R - Γ R ≤ ((1 - G.tangentMap γ m Γ)⁻¹ *ᵥ G.residual γ m x) R := by
  exact fun x hx R =>
    Skeleton.sub_fixedPoint_le_inv_one_sub_tangentMap_mulVec_residual hγ hm hΓ hx R

/-- **E-III-7(ii)** (III.7(ii)). For a supersolution `x`:
`ξ(R) ≤ (Γ̄(R)/γ_min)·max_S e_x(S)` and `‖ξ‖_{Γ̄} ≤ (Γ̄_max/γ_min)·‖e_x‖_{Γ̄}`.

Reading: `ξ(R) = x(R) − Γ̄(R)`; `max_S e_x(S)` is `Real.vectorMax (G.residual γ m x)`;
`‖ξ‖_{Γ̄}`
is
`errorNorm Γ x`, `‖e_x‖_{Γ̄}` is `Matrix.weightedSupNorm Γ (G.residual γ m x)`.
Widened: productivity of `G` is not read. -/
theorem sub_fixedPoint_le_div_leastCharge_mul_residual {V : Type*} [Fintype V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (∀ R, x R - Γ R ≤ Γ R / G.leastCharge γ * Real.vectorMax (G.residual γ m x)) ∧
      errorNorm Γ x ≤ Real.vectorMax Γ / G.leastCharge γ * Matrix.weightedSupNorm Γ
          (G.residual γ m
          x) := by
  exact fun x hx =>
    ⟨fun R =>
      Skeleton.sub_fixedPoint_le_div_leastCharge_mul_vectorMax_residual hγ hm hΓ
          hx R,
     Skeleton.errorNorm_le_vectorMax_div_leastCharge_mul_weightedSupNorm_residual
         hγ hm hΓ hx⟩

/-- **E-III-7(iii)** (III.7(iii)). For a subsolution `y` with `ρ(D_y) < 1`:
`y ≤ Γ̄ ≤ y⁺`, `y⁺` a supersolution (III.9(f)), and `Γ̄ − y ≤ (I − D_y)⁻¹(Φ(y) − y)`.

Reading: the spectral hypothesis is `Matrix.realRadius (G.tangentMap γ m y) < 1`; `y⁺` is
`G.newtonStep γ m y`. That the hypothesis can fail is
`witness_abstention_one_lt_realRadius_tangentMap_zero` (III.8); that it cannot be dropped is
`witness_abstention_not_isSupersolution_newtonStep` (III.9(f)). Widened: productivity of `G` is not
read. -/
theorem newtonBracket_of_isSubsolution {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ y : V → ℝ, G.IsSubsolution γ m y → Matrix.realRadius (G.tangentMap γ m y) < 1 →
      (∀ R, y R ≤ Γ R) ∧ (∀ R, Γ R ≤ G.newtonStep γ m y R) ∧
      G.IsSupersolution γ m (G.newtonStep γ m y) ∧
      ∀ R, Γ R - y R ≤ ((1 - G.tangentMap γ m y)⁻¹ *ᵥ (G.chargedPhiAtShares γ m y - y)) R := by
  exact fun y hy hρ =>
    ⟨fun R =>
      ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hy hΓ.isSupersolution R,
     fun R => Skeleton.le_newtonStep hγ hm.1 hΓ hy.1 hρ R,
     Skeleton.isSupersolution_newtonStep hγ hm.1 hΓ hy.1 hρ,
     fun R =>
      Skeleton.fixedPoint_sub_le_inv_one_sub_tangentMap_mulVec_gap hγ hm.1 hΓ hy.1 hρ R⟩

/-- **E-III-7(iv)** (III.7(iv), propose and check). Any proposed trial state,
however produced, that passes the one-epoch check `Φ(x) ≤ x` is a certified upper bound of `Γ̄`;
passing `Φ(x) ≥ x` it is a certified lower bound.

Reading: the one-epoch check is `G.IsSupersolution γ m x` / `G.IsSubsolution γ m x` (III.D7).
"With every conclusion of III.9–III.12 in force" (resp. "(iii) in force") is not restated: those
statements are stated for every supersolution (resp. subsolution), i.e. for every state passing the
check, however produced.
Widened: productivity of `G` is not read. -/
theorem isNonnegFixedPoint_le_of_isSupersolution {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, (G.IsSupersolution γ m x → ∀ R, Γ R ≤ x R) ∧
      (G.IsSubsolution γ m x → ∀ R, x R ≤ Γ R) := by
  exact fun x =>
    ⟨fun hx R =>
      ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hΓ.isSubsolution hx R,
     fun hx R =>
      ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hx hΓ.isSupersolution R⟩

/-- **E-III-7(v)** (III.7(v), linear certificate). For `M' ≥ 0`
and every `d'`: if `ρ(M') < 1`, then `(I − M')⁻¹d' = x − (I − M')⁻¹(x − d' − M'x)` for every
`x`, so a linear supersolution (`d' + M'x ≤ x`) bounds the solution, with shortfall exactly the
Neumann solve of its residual; if `d' ≥ c'𝟙`, `c' > 0`, and some `x ≥ 0` has `d' + M'x ≤ x`, then
`ρ(M') < 1`.

Reading: a statement about nonnegative real matrices on a finite index type (no grammar);
`(I − M')⁻¹` is the matrix inverse (invertible under `ρ(M') < 1`); "bounds the solution" is
`(I − M')⁻¹d' ≤ x` entrywise.
Widened: nonnegativity of `d'` (`hd'`) is not read. -/
theorem inv_one_sub_mulVec_linear_certificate {V : Type*} [Fintype V] [DecidableEq V] (M' : Matrix V
    V ℝ) (d' : V → ℝ)
    (hM' : ∀ R S, 0 ≤ M' R S) :
    (Matrix.realRadius M' < 1 →
      (∀ x : V → ℝ, (1 - M')⁻¹ *ᵥ d' = x - (1 - M')⁻¹ *ᵥ (x - d' - M' *ᵥ x)) ∧
      ∀ x : V → ℝ, (∀ R, d' R + (M' *ᵥ x) R ≤ x R) → ∀ R, ((1 - M')⁻¹ *ᵥ d') R ≤ x R) ∧
    ∀ c' : ℝ, 0 < c' → (∀ R, c' ≤ d' R) →
      (∃ x : V → ℝ, (∀ R, 0 ≤ x R) ∧ ∀ R, d' R + (M' *ᵥ x) R ≤ x R) → Matrix.realRadius M' < 1 := by
  exact ⟨fun hρ =>
      ⟨fun x => Matrix.inv_one_sub_mulVec_eq_sub_inv_one_sub_mulVec_defect hρ d' x,
       fun x hx R => Matrix.inv_one_sub_mulVec_le_of_affine_le hM' hρ hx R⟩,
    fun c' hc' hcd hex => Matrix.realRadius_lt_one_of_exists_affine_le hM' hc' hcd hex⟩

/-- **E-III-7(vi)** (III.7(vi), subcriticality from a bracket). If
`y ≤ Γ ≤ x` for a vector `Γ` (the clause's `Γ̄`), then entrywise
`m_p y(R)/(n_R γ_x(p)) ≤ P(p|R) ≤ m_p x(R)/(n_R γ_y(p))`; the matrix
`M_x` built from the right-hand side dominates `M`, so `ρ(M) ≤ ρ(M_x)`, and any `z > 0` with
`M_x z ≤ ρ^hi z` certifies `ρ(M) ≤ ρ^hi` without `Γ̄`.

Reading: at unnormalised shares; `y` is a trial state (`y ≥ 0`, needed for `γ_y > 0`); the
enclosures are `G.bracketLower γ m y x` and `G.bracketUpper γ m y x`, `P` is `G.pricingOutput γ m
Γ`, `M_x` is `G.bracketMatrix γ m y x`, `M` is `G.meanMat γ m Γ`; `ρ^hi` is the certified bound on
the radius. The case at `Γ̄` itself is I.13(c). The instance `[Nonempty V]` is the chapter's setting
(III.D1: an admissible grammar has a start rule); it excludes only the skeleton with no rule, on
which the last clause would read `0 ≤ ρ^hi` for every `ρ^hi`. Widened: productivity of `G`, and the
fixed-point property of `Γ` (`hΓ`), are not read: `Γ` enters only through the bracket `y ≤ Γ ≤ x`.
-/
theorem realRadius_meanMat_le_of_bracketMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (x y : V → ℝ) (hy : IsTrialState y)
    (hyΓ : ∀ R, y R ≤ Γ R) (hΓx : ∀ R, Γ R ≤ x R) :
    (∀ (R : V) (p : G.Production R), G.bracketLower γ m y x R p ≤ G.pricingOutput γ m Γ R p ∧
      G.pricingOutput γ m Γ R p ≤ G.bracketUpper γ m y x R p) ∧
    (∀ R S, G.meanMat γ m Γ R S ≤ G.bracketMatrix γ m y x R S) ∧
    Matrix.realRadius (G.meanMat γ m Γ) ≤ Matrix.realRadius (G.bracketMatrix γ m y x) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → (∀ R, (G.bracketMatrix γ m y x *ᵥ z) R ≤ ϑ * z R) →
      Matrix.realRadius (G.meanMat γ m Γ) ≤ ϑ := by
  exact ⟨fun R p =>
      ⟨Skeleton.bracketLower_le_pricingOutput hγ hm hy hyΓ hΓx R p,
       Skeleton.pricingOutput_le_bracketUpper hγ hm hy hyΓ hΓx R p⟩,
    fun R S => Skeleton.meanMat_le_bracketMatrix hγ hm hy hyΓ hΓx R S,
    Skeleton.realRadius_meanMat_le_realRadius_bracketMatrix hγ hm hy hyΓ hΓx,
    fun z ϑ hz hbz =>
      Skeleton.realRadius_meanMat_le_of_bracketMatrix_mulVec_le hγ hm hy hyΓ hΓx z ϑ hz hbz⟩

/-! ### III.8 — the from-below run brackets itself; it can abstain -/

/-- **E-III-8** (III.8, first sentence). Every iterate `y` of
a scheduled iteration from `0`, under any schedule, is a subsolution; whenever `ρ(D_y) < 1` at such
an iterate, III.7(iii) returns a certified bracket `y ≤ Γ̄ ≤ y⁺` with
`Γ̄ − y ≤ (I − D_y)⁻¹(Φ(y) − y)` and a supersolution `y⁺` from which III.9 applies.

Reading: the iterate at time `t` is `G.chargedIter γ m U 0 t`; the spectral hypothesis is
`Matrix.realRadius (G.tangentMap γ m y) < 1`; "from which III.9 applies" is carried by E-III-9 being
stated for every supersolution. The abstention sentence is
`witness_abstention_one_lt_realRadius_tangentMap_zero`. Widened:
productivity of `G`, and fairness of the schedule `U` (`Skeleton.IsFair U`), are not read. -/
theorem chargedIter_zero_isSubsolution_newtonBracket {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ U : ℕ → Finset V, ∀ t : ℕ,
      G.IsSubsolution γ m (G.chargedIter γ m U 0 t) ∧
      (Matrix.realRadius (G.tangentMap γ m (G.chargedIter γ m U 0 t)) < 1 →
        (∀ R, G.chargedIter γ m U 0 t R ≤ Γ R) ∧
        (∀ R, Γ R ≤ G.newtonStep γ m (G.chargedIter γ m U 0 t) R) ∧
        G.IsSupersolution γ m (G.newtonStep γ m (G.chargedIter γ m U 0 t)) ∧
        ∀ R, Γ R - G.chargedIter γ m U 0 t R ≤
          ((1 - G.tangentMap γ m (G.chargedIter γ m U 0 t))⁻¹ *ᵥ
            (G.chargedPhiAtShares γ m (G.chargedIter γ m U 0 t) - G.chargedIter γ m U 0 t)) R) := by
  exact fun U t =>
    ⟨Skeleton.isSubsolution_chargedIter_zero hγ hm.1 U t,
      Skeleton.newtonBracket_chargedIter_zero hγ hm.1 hΓ U t⟩

/-- **E-III-8, witness** (III.8, abstention sentence and W-III.8). The
abstention is real: `ρ(D_y) < 1` fails on some admissible grammar at the start state `0` of the
from-below run — one rule with productions `⟨R⟩⟨R⟩⟨R⟩` and a terminal one, unit charge, equal
shares: `ρ(D_0) = 3/2`.

Reading: the witness grammar `abstention`; the state is the start state `0` of the from-below run;
the grammar is admissible at its one rule, at the unit charge. -/
theorem witness_abstention_one_lt_realRadius_tangentMap_zero :
    abstention.IsAdmissibleGrammar () abstention.unitCharge ∧
      abstention.IsShareVector abstention.equalShares ∧
      Matrix.realRadius (abstention.tangentMap abstention.unitCharge abstention.equalShares
        0) = 3 / 2 := by
  exact ⟨AbstentionWitness.abstention_isAdmissibleGrammar,
    Skeleton.isShareVector_equalShares,
    AbstentionWitness.realRadius_tangentMap_abstention_zero⟩

/-! ### III.9 — Newton–policy iteration -/

/-- **E-III-9(a)** (III.9(a)). For every supersolution `x`:
`D_x x = Φ(x) − Φ^lin_x(0)`, and `ρ(D_x) ≤ 1 − γ_min/max_R x(R) < 1`; so `x⁺` is defined and
`(I − D_x)⁻¹ = Σ_k D_x^k ≥ 0`.

Reading: `max_R x(R)` is `Real.vectorMax x`; "`x⁺` is defined" is carried by
    the Neumann series summing
to the matrix inverse (so `newtonStep`'s junk value does not fire); `Σ_k` is `HasSum` in the
entrywise topology of matrices.
Widened: productivity of `G`, the reference state `Γ` and its fixed-point property
(`hΓ`) are not read. -/
theorem realRadius_tangentMap_le_of_isSupersolution {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      G.tangentMap γ m x *ᵥ x = G.chargedPhiAtShares γ m x - G.tangentConst γ m x ∧
      Matrix.realRadius (G.tangentMap γ m x) ≤ 1 - G.leastCharge γ / Real.vectorMax x ∧
      1 - G.leastCharge γ / Real.vectorMax x < 1 ∧
      HasSum (fun k : ℕ => G.tangentMap γ m x ^ k) (1 - G.tangentMap γ m x)⁻¹ ∧
      ∀ R S, 0 ≤ (1 - G.tangentMap γ m x)⁻¹ R S := by
  exact fun x hx =>
    ⟨tangentMap_mulVec_eq_sub γ m x,
      realRadius_tangentMap_le_one_sub_leastCharge_div hγ hm hx,
      one_sub_leastCharge_div_vectorMax_lt_one hγ hm hx,
      hasSum_pow_tangentMap (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx),
      fun R S => inv_one_sub_tangentMap_nonneg hm.1
        (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx) R S⟩

/-- **E-III-9(b)** (III.9(b)). At a positive charge and unnormalised shares `m > 0`, for every
supersolution `x`: `Γ̄ ≤ x⁺ ≤ Φ(x) ≤ x` and `x⁺` is a supersolution.

Reading: entrywise; `x⁺` is `G.newtonStep γ m x`; unnormalised shares are
`G.IsUnnormalizedShares m`; `Γ̄` is any nonnegative fixed point `Γ` (`hΓ`).
Widened: productivity of `G` is not read. -/
theorem le_newtonStep_le_chargedPhiAtShares_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (∀ R, Γ R ≤ G.newtonStep γ m x R) ∧ (∀ R,
          G.newtonStep γ m x R ≤ G.chargedPhiAtShares γ m x R) ∧
      (∀ R, G.chargedPhiAtShares γ m x R ≤ x R) ∧ G.IsSupersolution γ m (G.newtonStep γ m x) := by
  exact fun x hx =>
    ⟨fun R => le_newtonStep hγ hm hΓ hx.1
        (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx) R,
      fun R => newtonStep_le_chargedPhiAtShares hm hx
        (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx) R,
      hx.2,
      isSupersolution_newtonStep hγ hm hΓ hx.1
        (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx)⟩

/-- **E-III-9(c)** (III.9(c)). From every supersolution (in particular the
certified starts of I.11(c) and every checked proposal, III.7(iv)) the Newton–policy iteration
decreases monotonically to `Γ̄`.

Reading: the iteration is `G.newtonIter γ m x`; "decreases monotonically" is `Antitone` in the
entrywise order, "to `Γ̄`" is convergence in the product topology. The parenthetical instances are
supersolutions, hence covered.
Widened: productivity of `G` is not read. -/
theorem antitone_tendsto_newtonIter {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      Antitone (G.newtonIter γ m x) ∧ Tendsto (G.newtonIter γ m x) atTop (𝓝 Γ) := by
  exact fun x hx =>
    ⟨antitone_newtonIter hγ hm.1 hΓ hx,
      tendsto_newtonIter hγ hm.1 hΓ hx⟩

/-- **E-III-9(d)** (III.9(d), exact error). For every supersolution `x`:
`x⁺ − Γ̄ = (I − D_x)⁻¹ src_x`.

Reading: `src_x` is the fixed-point-weighted error source `G.errorSource γ m Γ x` (III.D5).
Widened: productivity of `G` is not read. -/
theorem newtonStep_sub_eq_errorSource_of_isSupersolution {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      G.newtonStep γ m x - Γ = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.errorSource γ m Γ x := by
  exact fun x hx =>
    newtonStep_sub_eq_inv_one_sub_mulVec_errorSource hγ hm.1 hΓ hx.1
      (isUnit_det_one_sub_tangentMap
        (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hx))

/-- **E-III-9(e)** (III.9(e)). The Newton step for `x ↦ x − Φ(x)` and the
tangent (policy) step coincide wherever either is defined.

Reading: at unnormalised shares, at every trial state `x`. The Newton step of `F(x) = x − Φ(x)` is
`x − DF(x)⁻¹F(x)`; the clause is stated as: `F` has derivative `I − D_x` at `x`, and, where
`I − D_x` is invertible (`IsUnit` of its determinant — the domain of the Newton step, containing
the domain `ρ(D_x) < 1` of the tangent step, III.D6), `x⁺ = x − (I − D_x)⁻¹ e_x`.
Widened: productivity of `G`, the reference state `Γ` and its
fixed-point property (`hΓ`) are not read. -/
theorem hasFDerivAt_residual_newtonStep_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    ∀ x : V → ℝ, IsTrialState x →
      HasFDerivAt (fun y : V → ℝ => y - G.chargedPhiAtShares γ m y)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - G.tangentMap γ m x))) x ∧
      (IsUnit (1 - G.tangentMap γ m x).det →
        G.newtonStep γ m x = x - (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x) := by
  exact fun x hx =>
    ⟨ChargedSolveAnalytic.hasFDerivAt_residual hγ hm hx,
      fun hdet => newtonStep_eq_sub_inv_one_sub_mulVec_residual hdet⟩

/-- **E-III-9(f)** (III.9(f), any trial state). For every trial state `x`
with `ρ(D_x) < 1`: `x⁺` is a supersolution, `x⁺ − Γ̄ = (I − D_x)⁻¹src_x ≥ 0`, and (c) applies
from `x⁺`. The necessity of the hypothesis is `witness_abstention_not_isSupersolution_newtonStep`.

Reading: at unnormalised shares; the spectral hypothesis is `Matrix.realRadius (G.tangentMap γ m x)
< 1`; "(c) applies from `x⁺`" is the monotone convergence of `G.newtonIter γ m (G.newtonStep γ m
x)`. Widened: productivity of `G` is not read. -/
theorem isSupersolution_newtonStep_of_realRadius_lt_one {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, IsTrialState x → Matrix.realRadius (G.tangentMap γ m x) < 1 →
      G.IsSupersolution γ m (G.newtonStep γ m x) ∧
      G.newtonStep γ m x - Γ = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.errorSource γ m Γ x ∧
      (∀ R, 0 ≤ ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.errorSource γ m Γ x) R) ∧
      Antitone (G.newtonIter γ m (G.newtonStep γ m x)) ∧
      Tendsto (G.newtonIter γ m (G.newtonStep γ m x)) atTop (𝓝 Γ) := by
  exact fun x hx hρ =>
    ⟨isSupersolution_newtonStep hγ hm hΓ hx hρ,
      newtonStep_sub_eq_inv_one_sub_mulVec_errorSource hγ hm hΓ hx
        (isUnit_det_one_sub_tangentMap hρ),
      fun R => inv_one_sub_tangentMap_mulVec_errorSource_nonneg hγ hm hΓ hρ R,
      antitone_newtonIter hγ hm hΓ (isSupersolution_newtonStep hγ hm hΓ hx hρ),
      tendsto_newtonIter hγ hm hΓ
        (isSupersolution_newtonStep hγ hm hΓ hx hρ)⟩

/-- **E-III-9(f), witness** (III.9(f), last sentence, via W-III.8). Where
`ρ(D_x) ≥ 1` the step is undefined, which happens at the start state `0` of an admissible grammar's
from-below run: the hypothesis of (f) cannot be dropped.

Reading: the witness grammar `abstention` at `x = 0` (unit charge, equal shares). "Undefined" is
read as the failure of the conclusion: `ρ(D_0) ≥ 1` and the matrix-inverse step `0⁺ = −2` is
not a supersolution. -/
theorem witness_abstention_not_isSupersolution_newtonStep :
    abstention.IsAdmissibleGrammar () abstention.unitCharge ∧
      abstention.IsShareVector abstention.equalShares ∧
      1 ≤ Matrix.realRadius (abstention.tangentMap abstention.unitCharge
        abstention.equalShares 0) ∧
      ¬ abstention.IsSupersolution abstention.unitCharge abstention.equalShares
        (abstention.newtonStep abstention.unitCharge abstention.equalShares 0) := by
  exact ⟨AbstentionWitness.abstention_isAdmissibleGrammar, isShareVector_equalShares,
    AbstentionWitness.one_le_realRadius_tangentMap_abstention_zero,
    AbstentionWitness.not_isSupersolution_newtonStep_abstention_zero⟩

section StatementsIII9

open MeasureTheory ProbabilityTheory Matrix StoppedPath
open scoped ENNReal NNReal

/-! #### III.9(g) — the law read at a supersolution -/

/-- **E-III-9(g), the law read at a state is proper and strictly positive** (III.9(g)), at every
state `y ≥ 0`, a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the law read at a state is
`stateLaw γ m`. -/
theorem isProperLaw_stateLaw {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    G.IsProperLaw (stateLaw γ m x) ∧ G.IsPositiveLaw (stateLaw γ m x) := by
  exact PricedGrammars.Skeleton.isProperLaw_stateLaw hγ hm hx

/-- **E-III-9(g), at the solved charge the law read at the state is the pricing output** (III.9(g)).

Reading: the pricing output `P` is `G.pricingOutput γ m` at the solved charge; the law read at a
state is `stateLaw γ m`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing
map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the pricing
equation, which on a productive skeleton is the solved charge. -/
theorem stateLaw_eq_pricingOutput {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    stateLaw γ m Γ = G.pricingOutput γ m Γ := by
  exact PricedGrammars.Skeleton.stateLaw_eq_pricingOutput hΓ

/-- **E-III-9(g), the law read at a supersolution is subcritical** (III.9(g)). At a positive charge
and positive unnormalised shares of share scale at most one at every rule, the law read at a
supersolution is subcritical: its mean matrix has spectral radius below one.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the law read at a state is
`stateLaw γ m`; a supersolution `y ≥ 0` has `Φ(y) ≤ y`. -/
theorem isSubcriticalLaw_stateLaw {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1)
    {y : V → ℝ} (hy : G.IsSupersolution γ m y) [DecidableEq V] :
    G.IsSubcriticalLaw (stateLaw γ m y) := by
  exact PricedGrammars.Skeleton.isSubcriticalLaw_stateLaw hγ hm hms hy

/-- **E-III-9(g), a supersolution bounds the expected charge of its own law** (III.9(g)). At a
positive charge and positive unnormalised shares of share scale at most one at every rule, for a
supersolution `y`: the expected charge of the law `Q_y` read at `y` is at most `Φ(y)`, and at most
`y`, at every rule.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the law read at a state is
`stateLaw γ m`; a supersolution `y ≥ 0` has `Φ(y) ≤ y`. -/
theorem expectedCharge_stateLaw_le {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1)
    {y : V → ℝ} (hy : G.IsSupersolution γ m y) [DecidableEq V] (R : V) :
    G.expectedCharge γ (stateLaw γ m y) R ≤ G.chargedPhiAtShares γ m y R ∧
      G.expectedCharge γ (stateLaw γ m y) R ≤ y R := by
  exact PricedGrammars.Skeleton.expectedCharge_stateLaw_le hγ hm hms hy R

/-- **E-III-9(g), stopping the iteration from above anywhere** (III.9(g)). At a positive charge and
positive unnormalised shares of share scale at most one at every rule, every iterate from a
supersolution carries a proper, strictly positive, subcritical law whose expected charge is at most
the iterate, and the solved charge is at most the iterate too.

Reading: `Γ̄` is `G.chargedLfp γ m`; positive unnormalised shares are `G.IsUnnormalizedShares`; the
law read at a state is `stateLaw γ m`; the iteration from above is `G.newtonIter γ m y`; a
supersolution `y ≥ 0` has `Φ(y) ≤ y`. -/
theorem newtonIter_stateLaw {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1)
    {y : V → ℝ} (hy : G.IsSupersolution γ m y) [DecidableEq V] (j : ℕ) :
    G.IsProperLaw (stateLaw γ m (G.newtonIter γ m y j)) ∧
      G.IsPositiveLaw (stateLaw γ m (G.newtonIter γ m y j)) ∧
      G.IsSubcriticalLaw (stateLaw γ m (G.newtonIter γ m y j)) ∧
      ∀ R, G.expectedCharge γ (stateLaw γ m (G.newtonIter γ m y j)) R ≤ G.newtonIter γ m y j R ∧
        G.chargedLfp γ m R ≤ G.newtonIter γ m y j R := by
  exact PricedGrammars.Skeleton.newtonIter_stateLaw hγ hm hms hy j

open SupersolutionWitness in
/-- **E-III-9(g), a supersolution the pricing output raises** (III.9(g)). On `R → ⟨A⟩ | b`,
`A → a | c` at the unit charge and equal shares, `y = (2, 100)` is a supersolution, and one step of
the pricing output from `R` costs `Σ_p P(p|R)·γ_y(p) = 103/3`, above `y(R) = 2`.

Reading: the grammar is `twoRules`, `R` is `0` and `A` is `1`; the pricing output `P` is
`G.pricingOutput γ m` at the solved charge; the charge `γ_x(p)` of a production at a state `x` is
`G.prodCharge` (`G.prodChargeFun`), and at the solved charge it is `Γ̄(p)`; a supersolution `y ≥ 0`
has `Φ(y) ≤ y`. -/
theorem witness_twoRules_pricingOutput_raises_supersolution :
    twoRules.IsShareVector (fun _ _ => 1) ∧
      twoRules.IsSupersolution (fun _ _ => 1) (fun _ _ => 1) ![2, 100] ∧
      ∑ p, twoRules.pricingOutput (fun _ _ => 1) (fun _ _ => 1)
          (twoRules.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) 0 p *
        twoRules.prodCharge (fun _ _ => 1) ![2, 100] p = 103 / 3 := by
  exact PricedGrammars.SupersolutionWitness.pricingOutput_raises_supersolution

end StatementsIII9

/-! ### III.10 — one bit per iteration; graded; step count -/

/-- **E-III-10(a)** (III.10(a)). With
`Env_{ξ^rel_∞}(u) := u(2ξ^rel_∞ − u)/(2ξ^rel_∞+1)`, at a positive charge and unnormalised shares
`m > 0`, for every supersolution `x` with `ξ^rel_∞ = ‖x − Γ̄‖_{Γ̄}`:
`x⁺(R) − Γ̄(R) ≤ Env_{ξ^rel_∞}(ξ^rel_R)·Γ̄(R)` at every rule.

Reading: `Env_{ξ^rel_∞}` is `onebitEnvelope μ`, `ξ^rel_R` is `relError Γ x R`; unnormalised
shares are `G.IsUnnormalizedShares m`.
Widened: productivity of `G` is not read. -/
theorem newtonStep_sub_le_onebitEnvelope {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x → ∀ R,
      G.newtonStep γ m x R - Γ R ≤ onebitEnvelope (errorNorm Γ x) (relError Γ x R) * Γ R := by
  exact fun x hx R => Skeleton.newtonStep_sub_le_onebitEnvelope hγ hm hΓ hx R

/-- **E-III-10(b)** (III.10(b)). At a positive charge and unnormalised shares `m > 0`, for every
supersolution `x`: `‖x⁺ − Γ̄‖_{Γ̄} ≤ (ξ^rel_∞)²/(2ξ^rel_∞+1) ≤ min(ξ^rel_∞/2, (ξ^rel_∞)²)`, the
first link strictly below `ξ^rel_∞/2` when `ξ^rel_∞ > 0`.

Reading: `ξ^rel_∞ = errorNorm Γ x`; "the first link strictly below `ξ^rel_∞/2`" is read on the
constant `(ξ^rel_∞)²/(2ξ^rel_∞+1) < ξ^rel_∞/2` (the inequality chain's first bound); unnormalised
shares are `G.IsUnnormalizedShares m`.
Widened: productivity of `G` is not read. -/
theorem errorNorm_newtonStep_le_and_le_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      errorNorm Γ (G.newtonStep γ m x) ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ∧
      errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ≤ min (errorNorm Γ x / 2) (errorNorm Γ x ^ 2) ∧
      (0 < errorNorm Γ x → errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) < errorNorm Γ x / 2) := by
  exact fun x hx => Skeleton.errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx

/-- **E-III-10(c)** (III.10(c)). At a positive charge and unnormalised shares `m > 0`, along the
iteration from a supersolution `x_0`, `ξ^rel_{∞,j} ≤ [(1 + 1/ξ^rel_{∞,0})^{2^j} − 1]⁻¹`, and
`ξ^rel_{∞,j} ≤ ε` once `j ≥ steps(ξ^rel_{∞,0}, ε)`; for `ε ≤ 1/2`,
`steps(ξ^rel_{∞,0}, ε) ≤ log₂⁺ ξ^rel_{∞,0} + log₂ ln(1/ε) + 3`,
and for `ξ^rel_{∞,0} ≥ 1` also `steps(ξ^rel_{∞,0}, ε) ≥ log₂ ξ^rel_{∞,0} + log₂ ln(1/ε)`.

Reading: `x_j = G.newtonIter γ m x j`, `ξ^rel_{∞,j} = errorNorm Γ x_j`; `steps` is `stepCount`,
`log₂` is `Real.logb 2`, `ln` is `Real.log`, `log₂⁺ t = max 0 (log₂ t)`; `ε > 0` throughout. At
`ξ^rel_{∞,0} = 0` Lean's `1/0 = 0` gives the bound `0`, which holds (`x_0 = Γ̄`). Unnormalised
shares are `G.IsUnnormalizedShares m`. That a trial state with `ρ(D_x) < 1` which is not a
supersolution reaches one in one step is E-III-9(f). Widened: productivity of `G` is not read. -/
theorem errorNorm_newtonIter_stepCount_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (∀ j : ℕ, errorNorm Γ (G.newtonIter γ m x j) ≤
        ((1 + 1 / errorNorm Γ x) ^ (2 ^ j) - 1)⁻¹) ∧
      ∀ ε : ℝ, 0 < ε →
        (∀ j : ℕ, stepCount (errorNorm Γ x) ε ≤ j → errorNorm Γ (G.newtonIter γ m x j) ≤ ε) ∧
        (ε ≤ 1 / 2 →
          (stepCount (errorNorm Γ x) ε : ℝ) ≤
            max 0 (Real.logb 2 (errorNorm Γ x)) + Real.logb 2 (Real.log (1 / ε)) + 3 ∧
          (1 ≤ errorNorm Γ x →
            Real.logb 2 (errorNorm Γ x) + Real.logb 2 (Real.log (1 / ε)) ≤
              stepCount (errorNorm Γ x) ε)) := by
  exact fun x hx =>
    ⟨errorNorm_newtonIter_le_inv_pow hγ hm hΓ hx, fun ε hε =>
      ⟨fun j hj => errorNorm_newtonIter_le_of_stepCount_le hγ hm hΓ hx hε hj,
        fun hε2 =>
          ⟨stepCount_errorNorm_le_logbPos_add Γ x hε hε2,
            fun h1 => IterationCount.logb_add_logb_le_iterCount h1 hε hε2⟩⟩⟩

/-- **E-III-10(d)** (III.10(d), polynomial count from the structural start). From `x_0 = bnd`:
`ξ^rel_{∞,0} ≤ max_R bnd(R)/γ_min ≤
(γ_max/γ_min)·(n_max(1 + |c|_max)/m_min)^{depth_max}`;
hence, for `ε ≤ 1/2`, `ξ^rel_{∞,j} ≤ ε` after at most
`depth_max·log₂(n_max(1 + |c|_max)/m_min) + log₂(γ_max/γ_min) + log₂ ln(1/ε) + 3` steps.

Reading: `bnd` is `G.structuralBound γ m`; `n_max` (III.D1) is `G.maxDeg`,
`|c|_max = max_p Σ_S c_p(S)` is `G.maxMult`, `m_min` is `G.minMult m`, `depth_max` (the largest
productive depth) is `G.depthMax`, `γ_max` is `G.maxCharge γ`; "after at most `N` steps" is: every
`j ≥ N` has `ξ^rel_{∞,j} ≤ ε` (the bound
is monotone along the iteration). "Each one linear solve" describes the step and is not a claim. -/
theorem newtonIter_structuralBound_errorNorm_le {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    errorNorm Γ (G.structuralBound γ m) ≤ Real.vectorMax (G.structuralBound γ m)
        / G.leastCharge
        γ ∧
    Real.vectorMax (G.structuralBound γ m) / G.leastCharge γ ≤
      G.maxCharge γ / G.leastCharge γ *
        ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ j : ℕ,
      (G.depthMax : ℝ) * Real.logb 2 ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) +
          Real.logb 2 (G.maxCharge γ / G.leastCharge γ) + Real.logb 2 (Real.log (1 / ε)) + 3 ≤
        (j : ℝ) →
      errorNorm Γ (G.newtonIter γ m (G.structuralBound γ m) j) ≤ ε := by
  exact ⟨errorNorm_structuralBound_le_vectorMax_div_leastCharge hG hγ hm hΓ,
    vectorMax_structuralBound_div_leastCharge_le hG hγ hm,
    fun ε hε hε2 j hj => errorNorm_newtonIter_structuralBound_le hG hγ hm hΓ hε hε2 hj⟩

/-- **E-III-10(e)(i)** (III.10(e)(i), the rounded iterates are supersolutions). Let the skeleton be
finite, the charge positive and the shares unnormalised (real values), `Γ̄` the solved charge,
`x_0` a supersolution, `k ≥ 0`, `δ = 2^{-k-3}`, `z_0 = x_0`, `y_n` the exact Newton step from `z_n`
and `z_{n+1}` an entry-wise round-up of `(1 + δ)·y_n` of relative step `ε_n = δ·κ(y_n)/2`. Every
`z_n` and every `y_n` is a supersolution, with `Γ̄ ≤ y_n ≤ z_n`, and `κ(y_n) ≥ κ_0` at every `n`,
where `κ_0 = κ((1 + max(ξ_0, 1))·x_0)`.

Reading: `Γ` is `hΓ : G.IsNonnegFixedPoint γ m Γ` (the solved charge, unique there); `y_n` is
`G.newtonStep γ m (z n)`; `κ` is `chargeSlack G γ`; `ξ_0` is `errorNorm Γ x₀`; the rounding is read
through its window: `hz1`, `hz2` say `(1 + δ)·y_n ≤ z_{n+1} ≤ (1 + ε_n)·(1 + δ)·y_n`, which the
dyadic round-up satisfies.
Widened: the rounding is any `z_{n+1}` in that window, not only the dyadic grid.
-/
theorem roundedNewton_isSupersolution_chargeSlack_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (x₀ : V → ℝ) (hx₀ : G.IsSupersolution γ m x₀) (δ : ℝ) (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3))
    (z : ℕ → V → ℝ) (hz0 : z 0 = x₀)
    (hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S)
    (hz2 : ∀ n S, z (n + 1) S ≤ (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
      ((1 + δ) * G.newtonStep γ m (z n) S)) :
    (∀ n, G.IsSupersolution γ m (z n) ∧ G.IsSupersolution γ m (G.newtonStep γ m (z n)) ∧
      (∀ S, Γ S ≤ G.newtonStep γ m (z n) S) ∧ (∀ S, G.newtonStep γ m (z n) S ≤ z n S)) ∧
    ∀ n, chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) ≤
      chargeSlack G γ (G.newtonStep γ m (z n)) := by
  exact ⟨(roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2).1,
    chargeSlack_newtonStep_ge hγ hm hΓ hx₀ k hδ hz0 hz1 hz2⟩

/-- **E-III-10(e)(ii)** (III.10(e)(ii), error recursion). In the setting of (e)(i),
`ξ(z_{n+1}) ≤ (1/2 + δ)·ξ(z_n) + 2δ`, and `ξ(z_n) ≤ max(ξ_0, 1)` at every `n`.

Reading: as in E-III-10(e)(i); `ξ(z)` is `errorNorm Γ z`.
Widened: the rounding is any `z_{n+1}` in the window of E-III-10(e)(i). -/
theorem roundedNewton_errorNorm_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (x₀ : V → ℝ) (hx₀ : G.IsSupersolution γ m x₀) (δ : ℝ) (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3))
    (z : ℕ → V → ℝ) (hz0 : z 0 = x₀)
    (hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S)
    (hz2 : ∀ n S, z (n + 1) S ≤ (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
      ((1 + δ) * G.newtonStep γ m (z n) S)) :
    (∀ n, errorNorm Γ (z (n + 1)) ≤ (1 / 2 + δ) * errorNorm Γ (z n) + 2 * δ) ∧
    ∀ n, errorNorm Γ (z n) ≤ max (errorNorm Γ x₀) 1 := by
  exact ⟨(roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2).2.1,
    (roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2).2.2.1⟩

/-- **E-III-10(e)(iii)** (III.10(e)(iii), step count). In the setting of (e)(i),
`ξ(z_n) ≤ 2^{−k}` at every `n ≥ (k + 2 + log₂ max(ξ_0, 1)) / log₂(8/5)`, for every `k ≥ 0`. For
`k ≥ 1` the count with `log₂(16/9)` in place of `log₂(8/5)` also holds.

Reading: as in E-III-10(e)(i), (e)(ii); `log₂` is `Real.logb 2`.
Widened: the rounding is any `z_{n+1}` in the window of E-III-10(e)(i). -/
theorem errorNorm_le_of_recursion_roundedNewton {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (x₀ : V → ℝ) (hx₀ : G.IsSupersolution γ m x₀) (δ : ℝ) (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3))
    (z : ℕ → V → ℝ) (hz0 : z 0 = x₀)
    (hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S)
    (hz2 : ∀ n S, z (n + 1) S ≤ (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
      ((1 + δ) * G.newtonStep γ m (z n) S)) :
    (∀ n : ℕ, (k + 2 + Real.logb 2 (max (errorNorm Γ x₀) 1)) / Real.logb 2 (8 / 5) ≤ n →
      errorNorm Γ (z n) ≤ (1 / 2) ^ k) ∧
    (1 ≤ k → ∀ n : ℕ, (k + 2 + Real.logb 2 (max (errorNorm Γ x₀) 1)) / Real.logb 2 (16 / 9) ≤ n →
      errorNorm Γ (z n) ≤ (1 / 2) ^ k) := by
  exact ⟨fun n hn => errorNorm_le_of_recursion k hδ (e := fun n => errorNorm Γ (z n))
      (fun _ => Matrix.weightedSupNorm_nonneg _ _)
      (roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2).2.1 (le_max_right _ _)
      (hz0 ▸ le_max_left _ _) n hn,
    (roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2).2.2.2⟩

/-- **E-III-10(e)(iv)** (III.10(e)(iv), bit length). Let `z_{n+1}` be the dyadic round-up of
`(1 + δ)·y_n` at the relative step `ε_n = δ·κ(y_n)/2`: an entry `a > 0` goes to `c·2^e` with
`e = ⌊log₂(ε_n·a)⌋`, `c = ⌈a/2^e⌉`. The entry of `z_{n+1}` at a rule `S` is `c·2^e` with
`δ·κ_0·Γ̄(S)/4 < 2^e ≤ (1 + max(ξ_0, 1))·x_0(S)` and `c·κ_0 < 2^{k+6}`, so
`c < 2^{k + 6 + ⌈log₂(1/κ_0)⌉}`. With `L` the least charge of a production,
`Γ̄(S) ≥ n_S·L/Σ_{p ∈ S} m_p`.

Reading: setting of E-III-10(e)(i); `κ_0` is `chargeSlack G γ ((1 + max ξ_0 1)·x_0)`; the rounding
is `dyadicRoundUp ε a`, with mantissa `⌈a/2^e⌉` and exponent `⌊log₂(ε a)⌋`; `κ_0 > 0` is part of
the conclusion; `L` is a positive lower bound of the charge.
Widened: `L` is any positive lower bound of the charge, the least charge being one. The last
conjunct says that at a share vector (`Σ_p m_p = n_S`) `L ≤ Γ̄(S)`. -/
theorem roundedNewton_dyadic_bitLength {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (x₀ : V → ℝ) (hx₀ : G.IsSupersolution γ m x₀) (δ : ℝ) (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3))
    (z : ℕ → V → ℝ) (hz0 : z 0 = x₀)
    (hzd : ∀ n S, z (n + 1) S = dyadicRoundUp (δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2)
      ((1 + δ) * G.newtonStep γ m (z n) S))
    (L : ℝ) (hL : 0 < L) (hLγ : ∀ R (p : G.Production R), L ≤ γ R p) :
    (∀ n S, ∃ (mant : ℕ) (e : ℤ), z (n + 1) S = mant * (2 : ℝ) ^ e ∧
      0 < chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) ∧
      (mant : ℝ) * chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) < 2 ^ (k + 6) ∧
      (mant : ℝ) < 2 ^ (k + 6 + ⌈Real.logb 2
        (1 / chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S))⌉₊) ∧
      (2 : ℝ) ^ e ≤ (1 + max (errorNorm Γ x₀) 1) * x₀ S ∧
      δ * chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) * Γ S <
        4 * (2 : ℝ) ^ e) ∧
    (∀ S, (G.n S : ℝ) * L / (∑ p : G.Production S, m S p) ≤ Γ S) ∧
    (G.IsShareVector m → ∀ S, L ≤ Γ S) := by
  exact ⟨(roundedNewton_dyadic hγ hm hΓ hx₀ k hδ hz0 hzd hL hLγ).2.2.2.1,
    (roundedNewton_dyadic hγ hm hΓ hx₀ k hδ hz0 hzd hL hLγ).2.2.2.2,
    fun hs => le_fixedPoint_of_isShareVector hs hΓ hL hLγ⟩

/-- **E-III-10(f)** (III.10(f), the structural bound in the structural quantities). On a
productive skeleton, at a positive charge `γ` and a share vector `m`, at every rule `R`,
`bnd(R) ≤ γ_max·(n_max(1 + |c|_max)/m_min)^{depth_max}`.

Reading: `bnd` is `G.structuralBound γ m`; `γ_max` is `G.maxCharge γ`, `n_max` (III.D1) is
`G.maxDeg`, `|c|_max = max_p Σ_S c_p(S)` is `G.maxMult`, `m_min` is `G.minMult m`, `depth_max`
(the largest productive depth) is `G.depthMax`. -/
theorem structuralBound_le_maxCharge_mul_pow_depthMax {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (R : V) :
    G.structuralBound γ m R ≤
      G.maxCharge γ * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax := by
  exact Skeleton.structuralBound_le_maxCharge_mul_pow hG hγ hm R

/-! ### III.11 — the one-bit constant is sharp -/

/-- **E-III-11** (III.11). For every
`ξ^rel_∞ > 0` and `ε > 0` there are an admissible grammar, a positive charge and a supersolution `x`
with `‖x − Γ̄‖_{Γ̄} = ξ^rel_∞` such that `‖x⁺ − Γ̄‖_{Γ̄} ≥ (ξ^rel_∞/(2ξ^rel_∞+1) − ε)·ξ^rel_∞`. The
grammar may be taken at the
unit charge `γ ≡ 1` and at equal shares, so the constant is sharp inside the step family as well.

Reading: one existential at the unit charge and equal shares (the clause's second sentence),
which implies the first; the grammar is admissible at some start `s`
(`G.IsAdmissibleGrammar s G.unitCharge`); `Γ` is its fixed point (predicate form). The grammar and
the state are written out at `witness_towerHub_newtonStep_overshoot`. No per-shape extremal constant
is stated. -/
theorem exists_sharp_overshoot :
    ∀ μ ε : ℝ, 0 < μ → 0 < ε →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Skeleton V) (s : V)
        (Γ x : V → ℝ),
        G.IsAdmissibleGrammar s G.unitCharge ∧
        G.IsNonnegFixedPoint G.unitCharge G.equalShares Γ ∧
        G.IsSupersolution G.unitCharge G.equalShares x ∧ errorNorm Γ x = μ ∧
        (μ / (2 * μ + 1) - ε) * μ ≤ errorNorm Γ (G.newtonStep G.unitCharge G.equalShares x) := by
  exact PricedGrammars.TowerHubSharpness.exists_sharp_overshoot

/-- **E-III-11, witness W-III.11** (III.11, the tower hub). At the unit charge and equal shares:
the hub rule has `k + 2` productions each referencing the hub once and one production with
`k² + 3k + 1` references to a leaf rule. The grammar is admissible, its solved charge is
`(k + 1)(k + 3)` at the hub and `1` at the leaf, and the state raised by the factor `1 + μ` at the
hub only is a supersolution with `‖x − Γ̄‖_{Γ̄} = μ`; for every `ε > 0`, once `k ≥ 9(μ + 2)²/ε`,
`‖x⁺ − Γ̄‖_{Γ̄} ≥ (μ/(2μ + 1) − ε)·μ`.

Reading: `μ` is the clause's `ξ^rel_∞`; the skeleton is the library `TowerHubSharpness.towerHub k`
(rule `0` the hub, rule `1` the leaf, whose productions reference nothing), the solved charge
`towerSolvedCharge k`, the state `towerX k μ`; the counts of references are the second conjunct. -/
theorem witness_towerHub_newtonStep_overshoot (k : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    (TowerHubSharpness.towerHub k).IsAdmissibleGrammar 0
      (TowerHubSharpness.towerHub k).unitCharge ∧
    ((∀ (p : Fin (k + 2 + 1)) (S : Fin 2), (TowerHubSharpness.towerHub k).mult 0 p S =
        if (p : ℕ) < k + 2 then (if S = 0 then 1 else 0)
        else (if S = 1 then k * k + 3 * k + 1 else 0)) ∧
      ∀ (p : (TowerHubSharpness.towerHub k).Production 1) (S : Fin 2),
        (TowerHubSharpness.towerHub k).mult 1 p S = 0) ∧
    (TowerHubSharpness.towerHub k).IsNonnegFixedPoint (TowerHubSharpness.towerHub k).unitCharge
      (TowerHubSharpness.towerHub k).equalShares (TowerHubSharpness.towerSolvedCharge k) ∧
    (TowerHubSharpness.towerSolvedCharge k 0 = ((k : ℝ) + 1) * ((k : ℝ) + 3) ∧
      TowerHubSharpness.towerSolvedCharge k 1 = 1 ∧
      TowerHubSharpness.towerX k μ 0 = (1 + μ) * (((k : ℝ) + 1) * ((k : ℝ) + 3)) ∧
      TowerHubSharpness.towerX k μ 1 = 1) ∧
    (TowerHubSharpness.towerHub k).IsSupersolution (TowerHubSharpness.towerHub k).unitCharge
      (TowerHubSharpness.towerHub k).equalShares (TowerHubSharpness.towerX k μ) ∧
    errorNorm (TowerHubSharpness.towerSolvedCharge k) (TowerHubSharpness.towerX k μ) = μ ∧
    ∀ ε : ℝ, 0 < ε → 9 * (μ + 2) ^ 2 / ε ≤ k →
      (μ / (2 * μ + 1) - ε) * μ ≤ errorNorm (TowerHubSharpness.towerSolvedCharge k)
        ((TowerHubSharpness.towerHub k).newtonStep (TowerHubSharpness.towerHub k).unitCharge
          (TowerHubSharpness.towerHub k).equalShares (TowerHubSharpness.towerX k μ)) := by
  exact ⟨TowerHubSharpness.towerHub_isAdmissibleGrammar k,
    ⟨fun _ _ => rfl, TowerHubSharpness.towerHub_mult_one k⟩,
    TowerHubSharpness.towerHub_isNonnegFixedPoint k,
    ⟨TowerHubSharpness.towerSolvedCharge_zero k, TowerHubSharpness.towerSolvedCharge_one k,
      TowerHubSharpness.towerX_zero k μ, TowerHubSharpness.towerX_one k μ⟩,
    TowerHubSharpness.towerHub_isSupersolution k hμ.le, TowerHubSharpness.errorNorm_towerX k hμ.le,
    fun _ hε hk => (TowerHubSharpness.le_overshoot k hμ hε hk).trans
      (TowerHubSharpness.overshoot_le_errorNorm_newtonStep k hμ.le)⟩

/-! ### III.12 — inexact inner solves -/

/-- **E-III-12** (III.12). For a supersolution `x` and an
inner solve with defect `v`: `x⁺_v − x⁺ = (I − D_x)⁻¹v` exactly (either sign of `v`); if
`v ≥ 0`, `x⁺_v` is a supersolution.
`‖x⁺_v − Γ̄‖_{Γ̄} ≤ (ξ^rel_∞)²/(2ξ^rel_∞+1) + ‖(I − D_x)⁻¹‖_{Γ̄}‖v‖_{Γ̄}` with
`‖(I − D_x)⁻¹‖_{Γ̄} ≤ (Γ̄_max/γ_min)(1+ξ^rel_∞)`; one bit survives
`‖v‖_{Γ̄} ≤ ξ^rel_∞/(2(2ξ^rel_∞+1)‖(I − D_x)⁻¹‖_{Γ̄})`, and the quadratic bound loses at most a
factor two under `‖v‖_{Γ̄} ≤ (ξ^rel_∞)²/((2ξ^rel_∞+1)‖(I − D_x)⁻¹‖_{Γ̄})`.

Reading: the inner solve is `G.IsInexactSolve γ m x xp v` (`xp = Φ^lin_x(0) + D_x xp + v`); `‖(I −
D_x)⁻¹‖_{Γ̄}` is `G.newtonLipschitz γ m Γ x`; "one bit survives" is `‖x⁺_v − Γ̄‖_{Γ̄} ≤ ξ^rel_∞/2`,
"loses at most a factor two" is `‖x⁺_v − Γ̄‖_{Γ̄} ≤ 2(ξ^rel_∞)²/(2ξ^rel_∞+1)`; the two conditions on
`‖v‖_{Γ̄}` are stated for one step at a supersolution `x`, so they apply at each step of an inexact
iteration that stays a supersolution. For a `v` of another sign, whether `x⁺_v` is a supersolution
is what the one-epoch check decides (III.7(iv)). Widened: productivity of `G` is not read. -/
theorem isInexactSolve_sub_newtonStep_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (x : V → ℝ) (hx : G.IsSupersolution γ m x)
    (xp v : V → ℝ) (hsolve : G.IsInexactSolve γ m x xp v) :
    xp - G.newtonStep γ m x = (1 - G.tangentMap γ m x)⁻¹ *ᵥ v ∧
    ((∀ R, 0 ≤ v R) → G.IsSupersolution γ m xp) ∧
    errorNorm Γ xp ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) +
      G.newtonLipschitz γ m Γ x * Matrix.weightedSupNorm Γ v ∧
    G.newtonLipschitz γ m Γ x ≤ Real.vectorMax Γ / G.leastCharge γ * (1 + errorNorm Γ x) ∧
    (Matrix.weightedSupNorm Γ v ≤
        errorNorm Γ x / (2 * (2 * errorNorm Γ x + 1) * G.newtonLipschitz γ m Γ x) →
      errorNorm Γ xp ≤ errorNorm Γ x / 2) ∧
    (Matrix.weightedSupNorm Γ v ≤
        errorNorm Γ x ^ 2 / ((2 * errorNorm Γ x + 1) * G.newtonLipschitz γ m Γ x) →
      errorNorm Γ xp ≤ 2 * (errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1))) := by
  exact ⟨sub_newtonStep_eq_of_isSupersolution hγ hm hx hsolve, fun hv =>
      isSupersolution_of_isInexactSolve_of_isSupersolution hγ hm hΓ hx hsolve hv,
      errorNorm_le_add_newtonLipschitz_mul hγ hm.1 hΓ hx hsolve,
      newtonLipschitz_le_vectorMax_div_mul hγ hm hΓ hx, fun hv =>
      errorNorm_le_half_of_weightedSupNorm_le hγ hm.1 hΓ hx hsolve hv, fun hv =>
      errorNorm_le_two_mul_of_weightedSupNorm_le hγ hm.1 hΓ hx hsolve hv⟩

/-! ### III.13 — the certificate frame is sound; depth one -/

/-- **E-III-13(a)** (III.13(a)). At every supersolution, every positive charge and every
share vector: `x − x⁺ = ξ − (x⁺ − Γ̄) = (I − D_x)⁻¹ e_x` is the least fixed point of
`Ψ ↦ e_x + D_xΨ`; every feasible profile is `≤ ξ − (x⁺ − Γ̄)`.

Reading: `ξ` is `errorVec Γ x`, `e_x` is `G.residual γ m x`, `D_x` is `G.tangentMap γ m x`;
"least fixed point" is `IsLeast` in the entrywise order on `V → ℝ` (its membership clause is that
`x − x⁺` is a fixed point); a feasible profile is `G.IsChargedFeasibleProfile γ m x` (III.D10:
`Ψ ≥ 0`, `Ψ ≤ e_x + D_xΨ`). Widened: productivity of `G` is not read, and `Γ` is any vector (no
fixed-point hypothesis is read). -/
theorem sub_newtonStep_isLeast_chargedFixedPoint {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      x - G.newtonStep γ m x = errorVec Γ x - (G.newtonStep γ m x - Γ) ∧
      x - G.newtonStep γ m x = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x ∧
      IsLeast {Ψ : V → ℝ | Ψ = G.residual γ m x + G.tangentMap γ m x *ᵥ Ψ}
        (x - G.newtonStep γ m x) ∧
      ∀ Ψ : V → ℝ, G.IsChargedFeasibleProfile γ m x Ψ →
        ∀ R, Ψ R ≤ errorVec Γ x R - (G.newtonStep γ m x R - Γ R) := by
  exact Skeleton.sub_newtonStep_isLeast_chargedFixedPoint hγ hm.1 Γ

/-- **E-III-13(b)** (III.13(b)). At every supersolution: `x⁺ − Γ̄ ≤ Jξ`;
`0 ≤ Ψ_2 ≤ ξ`; if `Ψ_2` is feasible then `2(x⁺ − Γ̄) ≤ ξ^rel_∞ Γ̄`.

Reading: `Ψ_2` is `G.chargedCertProfile γ m Γ x` (III.D10), `J` is `G.tangentMap γ m Γ`,
`ξ^rel_∞` is `errorNorm Γ x`; feasibility of `Ψ_2` is `G.IsChargedFeasibleProfile γ m x Ψ_2`,
equivalently the depth-one test at every rule.
Widened: productivity of `G` is not read. -/
theorem chargedCertProfile_frame_bounds {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (∀ R, G.newtonStep γ m x R - Γ R ≤ (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) ∧
      (∀ R, 0 ≤ G.chargedCertProfile γ m Γ x R) ∧
      (∀ R, G.chargedCertProfile γ m Γ x R ≤ errorVec Γ x R) ∧
      (G.IsChargedFeasibleProfile γ m x (G.chargedCertProfile γ m Γ x) →
        ∀ R, 2 * (G.newtonStep γ m x R - Γ R) ≤ errorNorm Γ x * Γ R) := by
  exact Skeleton.chargedCertProfile_frame_bounds hγ hm.1 hΓ

/-- **E-III-13(c)** (III.13(c)). At every state (supersolution or not):
`𝒮_K Ψ_def = Ψ_2 − 𝒮_K e_x − D_x^K Ψ_2`, so the depth-`K` test holds at `R` iff
`(𝒮_K Ψ_def)(R) ≤ 0`.

Reading: `𝒮_K` is `G.chargedTruncSum γ m x K`, `Ψ_def` is `G.chargedDepthOneDefect γ m Γ x`,
`Ψ_2` is `G.chargedCertProfile γ m Γ x`, the depth-`K` test is `G.ChargedDepthRuleAt γ m Γ x K R`.
Widened: a pure identity — it holds at every state `x` and depth `K`, at every `γ`
and `m`; no supersolution, productivity, charge-positivity, share-vector or
fixed-point hypothesis is read. -/
theorem chargedTruncSum_mulVec_chargedDepthOneDefect_eq {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ m : G.ProdFun) (Γ : V → ℝ) :
    ∀ x : V → ℝ, ∀ K : ℕ,
      G.chargedTruncSum γ m x K *ᵥ G.chargedDepthOneDefect γ m Γ x =
        G.chargedCertProfile γ m Γ x - G.chargedTruncSum γ m x K *ᵥ G.residual γ m x -
          G.tangentMap γ m x ^ K *ᵥ G.chargedCertProfile γ m Γ x ∧
      ∀ R, G.ChargedDepthRuleAt γ m Γ x K R ↔
        (G.chargedTruncSum γ m x K *ᵥ G.chargedDepthOneDefect γ m Γ x) R ≤ 0 := by
  exact fun x K => ⟨Skeleton.chargedTruncSum_mulVec_chargedDepthOneDefect γ m Γ x K,
      Skeleton.chargedDepthRuleAt_iff_chargedTruncSum_mulVec_nonpos γ m Γ x K⟩

/-- **E-III-13(d)** (III.13(d)). At every supersolution:
`Σ_k D_x^k Ψ_def = Ψ_2 − (ξ − (x⁺ − Γ̄)) ≤ 0`, with equality at `R` iff `ξ(R) = 0` or
`x⁺(R) − Γ̄(R) = (Jξ)(R)`.

Reading: `Σ_k D_x^k` is `(I − D_x)⁻¹` (the Neumann sum of III.9(a)); the equality clause is
stated entrywise as an `↔`.
Widened: productivity of `G` is not read. -/
theorem chargedDepthOneDefect_inv_one_sub_mulVec_nonpos {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x =
        G.chargedCertProfile γ m Γ x - (errorVec Γ x - (G.newtonStep γ m x - Γ)) ∧
      (∀ R, ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x) R ≤ 0) ∧
      ∀ R, ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x) R = 0 ↔
        (errorVec Γ x R = 0 ∨
          G.newtonStep γ m x R - Γ R = (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) := by
  exact fun x hx => ⟨Skeleton.inv_one_sub_mulVec_chargedDepthOneDefect hγ hm.1 Γ hx,
      Skeleton.inv_one_sub_mulVec_chargedDepthOneDefect_nonpos hγ hm.1 hΓ hx,
      Skeleton.inv_one_sub_mulVec_chargedDepthOneDefect_eq_zero_iff hγ hm.1 hΓ hx⟩

/-- **E-III-13(e)** (III.13(e)). At every supersolution, every mixed-depth operator is
monotone with unique fixed point `ξ − (x⁺ − Γ̄)` and contracts `max_R |v(R)|/tot(R)`,
`tot := (I − D_x)⁻¹𝟙`, by `max_R(1 − 1/tot(R)) < 1`; so every mixed-depth test that holds
everywhere certifies the one-bit target.

Reading: a mixed-depth operator is `G.chargedDepthOp γ m x dep` at a depth assignment
`IsDepthAssignment dep` (III.D10); "unique fixed point" is two conjuncts: the operator fixes
`ξ − (x⁺ − Γ̄)`, and every fixed point equals it; `tot` is `G.chargedCertTotal γ m x`; the
contraction is stated on the weighted sup-norm `⨆ R, |u R − v R| / tot R` with factor
`⨆ R, (1 − 1/tot R)`;
"certifies the one-bit target" is the conclusion of (b), `2(x⁺ − Γ̄) ≤ ξ^rel_∞ Γ̄`.
Widened: productivity of `G` is not read, and `Γ` is any vector (no
fixed-point
hypothesis is read). -/
theorem chargedDepthOp_contraction_newtonGap {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton
    V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x → ∀ dep : V → ℕ, IsDepthAssignment dep →
      Monotone (G.chargedDepthOp γ m x dep) ∧
      (∀ R, 0 < G.chargedCertTotal γ m x R) ∧
      (⨆ R, (1 - 1 / G.chargedCertTotal γ m x R)) < 1 ∧
      (∀ u v : V → ℝ,
        (⨆ R, |G.chargedDepthOp γ m x dep u R - G.chargedDepthOp γ m x dep v R| /
            G.chargedCertTotal γ m x R) ≤
          (⨆ R, (1 - 1 / G.chargedCertTotal γ m x R)) *
            ⨆ R, |u R - v R| / G.chargedCertTotal γ m x R) ∧
      G.chargedDepthOp γ m x dep (errorVec Γ x - (G.newtonStep γ m x - Γ)) =
        errorVec Γ x - (G.newtonStep γ m x - Γ) ∧
      (∀ u : V → ℝ, G.chargedDepthOp γ m x dep u = u →
        u = errorVec Γ x - (G.newtonStep γ m x - Γ)) ∧
      (G.ChargedMixedDepthRule γ m Γ x dep →
        ∀ R, 2 * (G.newtonStep γ m x R - Γ R) ≤ errorNorm Γ x * Γ R) := by
  exact fun x hx dep hdep => ⟨chargedDepthOp_monotone hm.1 x dep,
      chargedCertTotal_pos hγ hm.1
      hx, iSup_one_sub_one_div_chargedCertTotal_lt_one hγ hm hx,
      chargedDepthOp_contraction
      hγ hm.1 hx hdep, chargedDepthOp_newtonGap hγ hm.1 Γ hx dep,
      eq_newtonGap_of_chargedDepthOp_eq hγ hm.1 Γ hx hdep,
      two_mul_newtonStep_sub_le_of_chargedMixedDepthRule hγ hm.1 Γ hx hdep⟩

/-- **E-III-13(f)** (III.13(f)). At every supersolution: the depth-one test can fail at
`R` only where `υ_R > 1 + ξ^rel_∞/2`, and `Ψ_def(R) ≤ (ξ^rel_∞)²/(16(1+ξ^rel_∞))·Γ̄(R)` at every
rule.

Reading: `υ_R` is `G.ruleRatio γ m Γ x R` (III.D3), `ξ^rel_∞` is `errorNorm Γ x`, `Ψ_def` is
`G.chargedDepthOneDefect γ m Γ x`; "can fail only where" is the contrapositive: if
`υ_R ≤ 1 + ξ^rel_∞/2` then the depth-one test holds at `R`.
Widened: productivity of `G` is not read. -/
theorem chargedDepthRuleAt_one_and_chargedDepthOneDefect_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (∀ R, G.ruleRatio γ m Γ x R ≤ 1 + errorNorm Γ x / 2 →
        G.ChargedDepthRuleAt γ m Γ x 1 R) ∧
      ∀ R, G.chargedDepthOneDefect γ m Γ x R ≤
        errorNorm Γ x ^ 2 / (16 * (1 + errorNorm Γ x)) * Γ R := by
  exact fun x hx => ⟨fun R hR => Skeleton.chargedDepthRuleAt_one_of_ruleRatio_le hγ hm.1
      hΓ hx hR, Skeleton.chargedDepthOneDefect_le_errorNorm_sq hγ hm.1 hΓ hx⟩

/-! ### III.14 — no bounded-depth certificate certifies one bit -/

/-- **E-III-14(a)** (III.14(a)). For every
`K ≥ 1` there are an admissible grammar, a positive charge, equal shares and a strict supersolution
`x` with `‖x − Γ̄‖_{Γ̄} = 1` such that at some rule every certificate of depth at most `K` fails, by
a margin at least `0.011·Γ̄` there: the one-bit bound holds and no depth-`≤ K` test certifies it.

Reading: a certificate of depth at most `K` at `R` is a depth assignment `dep` with
`IsCertificateOfDepthAt K dep R`; it fails at `R` by margin `ℓ` when the slack of its rule there,
`G.chargedDepthSlack γ m Γ x (dep R) R`, is `≤ −ℓ`; "the one-bit bound holds" is III.10(b)'s
bound `‖x⁺ − Γ̄‖_{Γ̄} ≤ (ξ^rel_∞)²/(2ξ^rel_∞+1)` at this witness (`ξ^rel_∞ = 1`). The grammar is
admissible at some start at its charge (`G.IsAdmissibleGrammar s γ`); it is written out at
`witness_clusterFamily_bounded_depth_defeated`. -/
theorem exists_charged_bounded_depth_defeated :
    ∀ K : ℕ, 1 ≤ K →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Skeleton V) (s : V)
        (γ : G.ProdFun) (Γ x : V → ℝ),
        G.IsAdmissibleGrammar s γ ∧ G.IsNonnegFixedPoint γ G.equalShares Γ ∧
        G.IsStrictSupersolution γ G.equalShares x ∧ errorNorm Γ x = 1 ∧
        errorNorm Γ (G.newtonStep γ G.equalShares x) ≤
          errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ∧
        ∃ R : V, ∀ dep : V → ℕ, IsDepthAssignment dep → IsCertificateOfDepthAt K dep R →
          G.chargedDepthSlack γ G.equalShares Γ x (dep R) R ≤ -(0.011 * Γ R) := by
  exact ClusterFamilyWitness.exists_charged_bounded_depth_defeated

/-- **E-III-14(a), witness W-III.14(a)** (III.14(a)). For `K ≥ 1`: a root with `700` references to
`Y₁`, `300` to `Y₂` and one exit, each `Y_i` with `61K` self-references and one exit, unit charge on
the recursive productions and exit charges that make the solved charge `Γ̄ ≡ 1000·61K` at equal
shares. At the state `x = (1 + ξ^rel)Γ̄`, `ξ^rel = (17/20, 1, 1/2)`, a strict supersolution of error
norm `1`, the one-bit bound holds and every certificate of depth at most `K` fails at the root by at
least `0.011·Γ̄`.

Reading: the skeleton is the library `ClusterFamilyWitness.famGraph N` at `N = 61(K − 1)` (rule `0`
the root, `1`, `2` the rules `Y₁`, `Y₂`; the first `700` productions of the root reference `Y₁` once
each, the next `300` reference `Y₂`), at its charge `stepCharge` (`1` on the recursive productions,
one plus the exit's `cost` on an exit) and equal shares; `Γ̄` is `famSolvedCharge N`, `x` is
`famx N`; certificates and their slack as in `exists_charged_bounded_depth_defeated`. -/
theorem witness_clusterFamily_bounded_depth_defeated (K : ℕ) (hK : 1 ≤ K) :
    (ClusterFamilyWitness.famGraph (61 * (K - 1))).IsAdmissibleGrammar 0
      (ClusterFamilyWitness.famGraph (61 * (K - 1))).stepCharge ∧
    (ClusterFamilyWitness.famGraph (61 * (K - 1))).IsNonnegFixedPoint
      (ClusterFamilyWitness.famGraph (61 * (K - 1))).stepCharge
      (ClusterFamilyWitness.famGraph (61 * (K - 1))).equalShares
      (ClusterFamilyWitness.famSolvedCharge (61 * (K - 1))) ∧
    (∀ R, ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)) R = 1000 * (61 * K)) ∧
    (ClusterFamilyWitness.famGraph (61 * (K - 1))).IsStrictSupersolution
      (ClusterFamilyWitness.famGraph (61 * (K - 1))).stepCharge
      (ClusterFamilyWitness.famGraph (61 * (K - 1))).equalShares
      (ClusterFamilyWitness.famx (61 * (K - 1))) ∧
    (ClusterFamilyWitness.famx (61 * (K - 1)) 0 =
        (1 + 17 / 20) * ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)) 0 ∧
      ClusterFamilyWitness.famx (61 * (K - 1)) 1 =
        (1 + 1) * ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)) 1 ∧
      ClusterFamilyWitness.famx (61 * (K - 1)) 2 =
        (1 + 1 / 2) * ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)) 2) ∧
    errorNorm (ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)))
      (ClusterFamilyWitness.famx (61 * (K - 1))) = 1 ∧
    errorNorm (ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)))
        ((ClusterFamilyWitness.famGraph (61 * (K - 1))).newtonStep
          (ClusterFamilyWitness.famGraph (61 * (K - 1))).stepCharge
          (ClusterFamilyWitness.famGraph (61 * (K - 1))).equalShares
          (ClusterFamilyWitness.famx (61 * (K - 1)))) ≤
      errorNorm (ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)))
          (ClusterFamilyWitness.famx (61 * (K - 1))) ^ 2 /
        (2 * errorNorm (ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)))
          (ClusterFamilyWitness.famx (61 * (K - 1))) + 1) ∧
    ∀ dep : Fin 3 → ℕ, IsDepthAssignment dep → IsCertificateOfDepthAt K dep 0 →
      (ClusterFamilyWitness.famGraph (61 * (K - 1))).chargedDepthSlack
        (ClusterFamilyWitness.famGraph (61 * (K - 1))).stepCharge
        (ClusterFamilyWitness.famGraph (61 * (K - 1))).equalShares
        (ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)))
        (ClusterFamilyWitness.famx (61 * (K - 1))) (dep 0) 0 ≤
          -(0.011 * ClusterFamilyWitness.famSolvedCharge (61 * (K - 1)) 0) := by
  exact ClusterFamilyWitness.famGraph_bounded_depth_defeated hK

/-- **E-III-14(b)** (III.14(b)). At equal shares, depth two is already
defeated on a two-rule grammar (depths one and two fail at `ξ^rel_∞ = 2`).

Reading: "defeated" is: at one rule both the depth-one and the depth-two tests fail (so no
certificate of depth at most two certifies); the frame of (a) — a positive charge, equal shares,
the grammar admissible at some start at its charge — with a supersolution at `ξ^rel_∞ = 2`. The
grammar is written out at `witness_clusterGrammar_depth_two_defeated`. -/
theorem exists_charged_depth_two_defeated :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Skeleton V) (s : V)
      (γ : G.ProdFun) (Γ x : V → ℝ),
      Fintype.card V = 2 ∧ G.IsAdmissibleGrammar s γ
          ∧ G.IsNonnegFixedPoint γ G.equalShares Γ ∧
      G.IsSupersolution γ G.equalShares x ∧ errorNorm Γ x = 2 ∧
      ∃ R : V, ¬ G.ChargedDepthRuleAt γ G.equalShares Γ x 1 R ∧
        ¬ G.ChargedDepthRuleAt γ G.equalShares Γ x 2 R := by
  exact ClusterWitness.exists_charged_depth_two_defeated

/-- **E-III-14(b), witness W-III.14(b)** (III.14(b)). `X` with twenty productions `⟨X⟩`, ten `⟨Y⟩`
and one exit, `Y` with a hundred `⟨Y⟩` and one exit, unit charge on the recursive productions and
exit charges that make the solved charge `Γ̄ ≡ 10⁶` at equal shares. At the state
`x = (1 + ξ^rel)Γ̄`, `ξ^rel = (2, 1)`, a supersolution of error norm `2`, the depth-one and the
depth-two tests both fail at `X`.

Reading: the skeleton is the library `ClusterWitness.clusterG` (rules `true = X`, `false = Y`) at
its charge `stepCharge` (one plus the exit's `cost`) and equal shares; `Γ̄` is
`clusterSolvedCharge`, `x` is `clusterx`. -/
theorem witness_clusterGrammar_depth_two_defeated :
    ClusterWitness.clusterG.IsAdmissibleGrammar true ClusterWitness.clusterG.stepCharge ∧
    ClusterWitness.clusterG.IsNonnegFixedPoint ClusterWitness.clusterG.stepCharge
      ClusterWitness.clusterG.equalShares ClusterWitness.clusterSolvedCharge ∧
    (∀ R, ClusterWitness.clusterSolvedCharge R = 10 ^ 6) ∧
    ClusterWitness.clusterG.IsSupersolution ClusterWitness.clusterG.stepCharge
      ClusterWitness.clusterG.equalShares ClusterWitness.clusterx ∧
    (ClusterWitness.clusterx true = (1 + 2) * ClusterWitness.clusterSolvedCharge true ∧
      ClusterWitness.clusterx false = (1 + 1) * ClusterWitness.clusterSolvedCharge false) ∧
    errorNorm ClusterWitness.clusterSolvedCharge ClusterWitness.clusterx = 2 ∧
    ¬ ClusterWitness.clusterG.ChargedDepthRuleAt ClusterWitness.clusterG.stepCharge
        ClusterWitness.clusterG.equalShares ClusterWitness.clusterSolvedCharge
        ClusterWitness.clusterx 1 true ∧
    ¬ ClusterWitness.clusterG.ChargedDepthRuleAt ClusterWitness.clusterG.stepCharge
        ClusterWitness.clusterG.equalShares ClusterWitness.clusterSolvedCharge
        ClusterWitness.clusterx 2 true := by
  exact ClusterWitness.clusterG_depth_two_defeated

/-- **E-III-14(c)** (III.14(c), one rule does not suffice). For every admissible grammar, positive
charge, share vector and supersolution: at any rule all of whose productions reference only that
rule (any multiplicity) or nothing, `Ψ_def(R) ≤ 0`; and `Ψ_def(R) < 0` once `ξ^rel_∞ > 0`,
`ξ^rel_R = ξ^rel_∞` and some production of the rule references it. Both provisos are needed: at a
rule all of whose productions are terminal `Ψ_def(R) = 0` at every supersolution, those with
`ξ^rel_R = ξ^rel_∞` among them; where `ξ(R) = 0`, `Ψ_def(R) = 0`, self-referencing rule or not, and
such a supersolution exists at every `ξ^rel_∞ > 0` whenever the grammar has a second rule.

Reading: `Ψ_def` is `G.chargedDepthOneDefect γ m Γ x`; "references only that rule or nothing" is
`∀ p S, G.mult R p S ≠ 0 → S = R`; "references it" is `G.mult R p R ≠ 0`; "terminal" is
`G.mult R p S = 0` for all `S`; `ξ(R) = 0` is `x R = Γ R`; "a second rule" is `∃ S, S ≠ R`. -/
theorem chargedDepthOneDefect_nonpos_at_onlySelfRefs {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V)
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    (∀ x : V → ℝ, G.IsSupersolution γ m x →
      G.chargedDepthOneDefect γ m Γ x R ≤ 0 ∧
      (0 < errorNorm Γ x → relError Γ x R = errorNorm Γ x → (∃ p : G.Production R, G.mult R p R ≠ 0)
          →
        G.chargedDepthOneDefect γ m Γ x R < 0) ∧
      ((∀ (p : G.Production R) (S : V), G.mult R p S = 0) →
        G.chargedDepthOneDefect γ m Γ x R = 0) ∧
      (x R = Γ R →
        G.chargedDepthOneDefect γ m Γ x R = 0)) ∧
    ((∃ S : V, S ≠ R) → ∀ μ : ℝ, 0 < μ →
      ∃ x : V → ℝ, G.IsSupersolution γ m x ∧ errorNorm Γ x = μ ∧ x R = Γ R) := by
  exact ⟨fun _ hx => ⟨chargedDepthOneDefect_nonpos_of_onlySelfRefs hγ hm.1 hΓ hx hR,
      fun hμ hη
      hself
      => chargedDepthOneDefect_neg_of_onlySelfRefs hγ hm.1 hΓ hx hR hμ hη hself,
      fun hterm =>
      chargedDepthOneDefect_eq_zero_of_terminal hγ hm.1 hΓ hx hterm, fun hxΓ =>
      chargedDepthOneDefect_eq_zero_of_eq hΓ hR hxΓ⟩, fun hS _ hμ =>
      exists_isSupersolution_errorNorm_eq_of_ne hγ hm.1 hΓ hR hS hμ⟩

/-! ### III.15 — explicit ceiling bounds at every share vector -/

/-- **E-III-15(a)** (III.15(a)). For every productive grammar and every share vector `m`:
`ρ(M_{γ,m}) ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}` at every positive `γ`, and
`ρ_sel(G, m) ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}`.

Reading: `m^wit_m` is `G.witnessShare m` (III.D11), `M_{γ,m}` is `G.ceilingMeanMatrix γ m` (the mean
matrix of the pricing output at the from-zero solve), `ρ_sel` is `G.selectionBound m`, `|V|` is
`Fintype.card V`; the exponent `1/|V|` is a real power. "At every positive `γ`" is the junk-free
reading `G.CeilingBoundedBy m` (the supremum `G.ceilingConst` carries a junk value where the radii
are unbounded, so the per-charge bound is stated directly). The only hypothesis on the grammar is
that it is productive. -/
theorem shareCeilingFence_ceiling_explicit {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (m : G.ProdFun) (hm : G.IsShareVector m) :
    G.CeilingBoundedBy m
        ((1 - G.witnessShare m ^ Fintype.card V) ^ ((Fintype.card V : ℝ)⁻¹)) ∧
      G.selectionBound m ≤
        (1 - G.witnessShare m ^ Fintype.card V) ^ ((Fintype.card V : ℝ)⁻¹) := by
  exact ShareCeilingFence.ceiling_explicit G hG m hm

/-- **E-III-15(b)** (III.15(b)). At `m ≡ 1`, `m^wit_𝟙 ≥ 1/n_max`, so
`κ(G) ≤ (1 − n_max^{−|V|})^{1/|V|}`, a constant of the skeleton alone.

Reading: `m ≡ 1` is `G.equalShares`; `n_max` (III.D1) is `G.maxDeg`; `κ(G)` is the ceiling at
equal shares, stated both as the junk-free `G.CeilingBoundedBy G.equalShares` and on the
supremum `G.ceilingConst G.equalShares`. "A constant of the skeleton alone" is carried by the
bound mentioning no charge. -/
theorem shareCeilingFence_ceiling_explicit_equalShares {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) :
    1 / (G.maxDeg : ℝ) ≤ G.witnessShare G.equalShares ∧
      G.CeilingBoundedBy G.equalShares
        ((1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹)) ∧
      G.ceilingConst G.equalShares ≤
        (1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹) := by
  exact ShareCeilingFence.ceiling_explicit_equalShares G hG

/-- **E-III-15(c)** (III.15(c), the pricing in the structural quantities). With `n_max`,
`|c|_max`, `m_min` and `depth_max` as in III.10(d) and `K := n_max(1 + |c|_max)/m_min`:
`Γ̄(R) ≤ γ_max K^{depth_max}` at every rule, `Γ̄(p) ≤ γ_max(1 + |c|_max K^{depth_max})` at every
production, and every output probability has
`P(p|R) ≥ m_p γ_min/(n_R γ_max (1 + |c|_max K^{depth_max}))`.

Reading: the standing setting (III.D1) is a priced grammar `P : G.PricedGrammar` — a positive
charge `P.charge` (`γ`), a share vector `P.shares` (`m`) and the nonnegative fixed point
`P.solvedCharge` (`Γ̄`, unique, I.10) — on a productive skeleton (`hG`);
`Γ̄(p)` is `P.prodSolvedCharge R p`, `P(p|R)` is `P.output R p`; `n_max`, `|c|_max`, `m_min`,
`depth_max`, `γ_max`, `γ_min` are `G.maxDeg`, `G.maxMult`, `G.minMult P.shares`, `G.depthMax`,
`G.maxCharge P.charge`, `G.leastCharge P.charge`; `K` is written out. The instance
`[Nonempty ((R : V) × G.Production R)]` is carried for `γ_min` (it excludes only the skeleton with
no rule). -/
theorem solvedCharge_le_maxCharge_and_le_output {V : Type*} [Fintype V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (hG : G.Productive)
    (P : G.PricedGrammar) :
    (∀ R : V, P.solvedCharge R ≤ G.maxCharge P.charge *
      ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax) ∧
    (∀ (R : V) (p : G.Production R), P.prodSolvedCharge R p ≤ G.maxCharge P.charge *
      (1 + (G.maxMult : ℝ) *
        ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax)) ∧
    ∀ (R : V) (p : G.Production R),
      P.shares R p * G.leastCharge P.charge /
          ((G.n R : ℝ) * (G.maxCharge P.charge * (1 + (G.maxMult : ℝ) *
            ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult P.shares) ^ G.depthMax))) ≤
        P.output R p := by
  exact ⟨PricedGrammar.solvedCharge_le_maxCharge_mul_pow hG P,
    PricedGrammar.prodSolvedCharge_le_maxCharge_mul hG P,
    PricedGrammar.shares_mul_leastCharge_div_le_output_of_depth hG P⟩

/-- **E-III-15(c)** (III.15(c), in powers of two). On a productive skeleton, if
`2^{−L} ≤ γ(p) ≤ 2^L` and `m_p ≥ 2^{−L}` at every production (`L ≥ 1`), `n_max ≤ 2^L` and
`|c|_max < 2^L`, then every output probability has `P(p|R) ≥ 2^{−6L(|V|+1)}`.

Reading: the charge, shares and solved charge are a priced grammar `P : G.PricedGrammar`, as in
`solvedCharge_le_maxCharge_and_le_output`; `L ≥ 1` is `0 < L` on a natural `L`; `n_max` is
`G.maxDeg`, `|c|_max` is `G.maxMult`, `|V|` is `Fintype.card V`; `2^{−x}` is `(2 ^ x)⁻¹`. -/
theorem inv_two_pow_le_output {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive) (P : G.PricedGrammar) {L : ℕ} (hL : 0 < L)
    (hγlo : ∀ (R : V) (p : G.Production R), ((2 : ℝ) ^ L)⁻¹ ≤ P.charge R p)
    (hγhi : ∀ (R : V) (p : G.Production R), P.charge R p ≤ 2 ^ L)
    (hm : ∀ (R : V) (p : G.Production R), ((2 : ℝ) ^ L)⁻¹ ≤ P.shares R p)
    (hdeg : G.maxDeg ≤ 2 ^ L) (hmult : G.maxMult < 2 ^ L) (R : V) (p : G.Production R) :
    ((2 : ℝ) ^ (6 * L * (Fintype.card V + 1)))⁻¹ ≤ P.output R p := by
  exact PricedGrammar.inv_two_pow_le_output hG P hL hγlo hγhi hm hdeg hmult R p

open BottleneckWitness in
/-- **E-III-15(c), witness W-III.15(c)** (no bound on `Γ̄` by the charge and the skeleton
alone). One rule `R → a | ⟨R⟩` at the unit charge and the share vector `(u, 2 − u)`, `0 < u < 2`:
`Γ̄(R) = √(2/u)` and the exit's output probability is `√(u/2)`; at `u = 2^{−L}` they are
`2^{(L+1)/2}` and `2^{−(L+1)/2}`.

Reading: the skeleton is the library `BottleneckWitness.loopExit` (one rule `()`, productions
`Bool`, `true` the exit `a`, `false` the stay `⟨R⟩`), productive, and the unit
charge is positive (the hypotheses of III.15(c), first three conjuncts); the shares are
`LoopExitWallWitness.shares u` (`u` on the exit, `2 − u` on the stay). `√(2/u)` is the nonnegative
fixed point (unique, I.10), and the from-zero solve `chargedLfp` takes that value; the output is
the pricing output at it. `2^{(L+1)/2}` is `√(2^{L+1})` and `2^{−(L+1)/2}` is `1/√(2^{L+1})`. -/
theorem witness_loopExit_chargedLfp_eq_sqrt :
    loopExit.Productive ∧ loopExit.IsPositiveCharge loopExit.unitCharge ∧
    (∀ u : ℝ, 0 < u → u < 2 →
      loopExit.IsShareVector (LoopExitWallWitness.shares u) ∧
      loopExit.IsNonnegFixedPoint loopExit.unitCharge (LoopExitWallWitness.shares u)
        (fun _ => √(2 / u)) ∧
      loopExit.chargedLfp loopExit.unitCharge (LoopExitWallWitness.shares u) () = √(2 / u) ∧
      loopExit.pricingOutput loopExit.unitCharge (LoopExitWallWitness.shares u)
          (loopExit.chargedLfp loopExit.unitCharge (LoopExitWallWitness.shares u)) ()
          (show loopExit.Production () from true) = √(u / 2)) ∧
    ∀ L : ℕ,
      loopExit.chargedLfp loopExit.unitCharge (LoopExitWallWitness.shares ((2 : ℝ) ^ L)⁻¹) () =
          √(2 ^ (L + 1)) ∧
      loopExit.pricingOutput loopExit.unitCharge (LoopExitWallWitness.shares ((2 : ℝ) ^ L)⁻¹)
          (loopExit.chargedLfp loopExit.unitCharge
            (LoopExitWallWitness.shares ((2 : ℝ) ^ L)⁻¹)) ()
          (show loopExit.Production () from true) = 1 / √(2 ^ (L + 1)) := by
  exact ⟨loopExit_productive, Skeleton.isPositiveCharge_unitCharge loopExit,
    fun _ h0 h2 => ⟨LoopExitWallWitness.shares_isShareVector h0 h2,
    LoopExitWallWitness.isNonnegFixedPoint_sqrt h0 h2, LoopExitWallWitness.chargedLfp_eq h0 h2,
    LoopExitWallWitness.pricingOutput_exit h0 h2⟩, fun L =>
    ⟨LoopExitWallWitness.chargedLfp_two_pow L, LoopExitWallWitness.pricingOutput_exit_two_pow L⟩⟩

/-! ### III.16 — masked limits: two regimes -/

/-- **E-III-16(a)** (III.16(a), the convergent regime). Fix a mask with kept set `A` and
send `γ_p → ∞` on every production outside `A`, charges on `A` fixed, at a fixed share vector.
With `F := Prod(G_A)` and `V_div := V ∖ F`: if `V_div = ∅`, then `Γ̄` increases to the fixed
point `Γ̄^A` of the production-count-kept operator `Φ^A`, and every production has
`P(p|R) = O(1/γ_p)` (the clause's claim is for the productions outside `A`).

Reading: the kept set is `A : G.KeptSet` (I.D13); `Prod(G_A)` is the productive
set of the restricted skeleton, `(G.maskSub A).IsProductive`, so `V_div = ∅` is
`∀ S, (G.maskSub A).IsProductive S`. The limit is read along a family of charges
`γg : ℝ → G.ProdFun` that is monotone, positive, equal to `γ` on `A` and tends to `+∞` on every
production outside `A`; `Γg g` is a fixed point at `(γg g, m)`. `Φ^A` is
`G.productionCountKeptPhi γ m A` (III.D12, the production-count-kept convention of I.D13, not a
share-vector mask)
and `Γ̄^A` is `G.productionCountKeptChargedLfp γ m A`; convergence is in the product topology.
`O(1/γ_p)` is `IsBigO` along `atTop`. Widened: productivity of `G` is not read, nor the premise
`p ∉ A R` of the last clause (the bound holds at every production). -/
theorem monotone_tendsto_productionCountKeptChargedLfp {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γg : ℝ → G.ProdFun) (hγgpos : ∀ g, G.IsPositiveCharge (γg g)) (hγgmono : Monotone γg)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g))
    (hdiv : ∀ S : V, (G.maskSub A).IsProductive S) :
    Monotone Γg ∧
    G.productionCountKeptPhi γ m A (G.productionCountKeptChargedLfp γ m A)
        = G.productionCountKeptChargedLfp γ m A ∧
    Tendsto Γg atTop (𝓝 (G.productionCountKeptChargedLfp γ m A)) ∧
    ∀ (R : V) (p : G.Production R),
      (fun g => G.pricingOutput (γg g) m (Γg g) R p) =O[atTop] fun g => (γg g R p)⁻¹ := by
  exact ⟨MaskChargeLimit.monotone hm.1 hγgpos hγgmono hΓg,
    MaskChargeLimit.productionCountKeptPhi_productionCountKeptChargedLfp hγ hm.1 hdiv,
    MaskChargeLimit.tendsto_productionCountKeptChargedLfp hγ hm.1 hγgpos hγgmono hγgkeep
        hγgoff hΓg hdiv,
    MaskChargeLimit.isBigO_pricingOutput_inv hγ hm.1 hγgpos hγgkeep hΓg hdiv⟩

/-- **E-III-16(b)** (III.16(b), the divergent regime). In the same limit, whether or
not `V_div` is empty: solved charges on `F` stay bounded, solved charges on `V_div` diverge
(none below `g₀` once the charges outside `A` are `≥ g₀`),
`P(p|R)·n_R Σ_S c_p(S)Γ̄(S)/(m_p Γ̄(R)) → 1` at the kept productions of rules of `V_div`, and
productions of `F` referencing `V_div` lose all mass.

Reading: the family `γg`, `Γg` and `F`, `V_div` as in E-III-16(a), except that `γg` need not be
monotone; "once the charges outside `A` are `≥ g₀`" is a hypothesis on the parameter,
so the floor is stated at every parameter whose off-`A` charges are at least `g₀`. "Lose all mass"
is convergence of the output to `0`. Widened: productivity of `G`, positivity of `γ` (`hγ`) and the
divergent-regime hypothesis `V_div ≠ ∅` (`hdiv`) are not read. -/
theorem tendsto_atTop_of_not_isProductive_maskSub {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γg : ℝ → G.ProdFun) (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) :
    (∀ S : V, (G.maskSub A).IsProductive S → ∃ C : ℝ, ∀ g : ℝ, Γg g S ≤ C) ∧
    (∀ S : V, ¬ (G.maskSub A).IsProductive S → Tendsto (fun g => Γg g S) atTop atTop) ∧
    (∀ (g g₀ : ℝ), (∀ (R : V) (p : G.Production R), p ∉ A R → g₀ ≤ γg g R p) →
      ∀ S : V, ¬ (G.maskSub A).IsProductive S → g₀ ≤ Γg g S) ∧
    (∀ (R : V), ¬ (G.maskSub A).IsProductive R → ∀ p ∈ A R,
      Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p * (G.n R : ℝ) *
        (∑ S : V, (G.mult R p S : ℝ) * Γg g S) / (m R p * Γg g R)) atTop (𝓝 1)) ∧
    ∀ (R : V), (G.maskSub A).IsProductive R → ∀ p : G.Production R,
      (∃ S : V, ¬ (G.maskSub A).IsProductive S ∧ G.mult R p S ≠ 0) →
      Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p) atTop (𝓝 0) := by
  exact ⟨fun S hS =>
    MaskChargeLimit.exists_bound_of_isProductive hm.1 hγgpos hγgkeep hΓg hS,
    fun S hS => MaskChargeLimit.tendsto_atTop_of_not_isProductive hm hγgpos hγgoff hΓg
      (fun h => hS ((G.isProductive_maskSub_iff A).2 h)),
    fun g g₀ hoff S hS =>
      MaskChargeLimit.charge_floor_le hm hγgpos hΓg g g₀ hoff
        (fun h => hS ((G.isProductive_maskSub_iff A).2 h)),
    fun R hR p hp => MaskChargeLimit.tendsto_pricingOutput_mul_refCharge_div hm hγgpos hγgkeep
      hγgoff hΓg (fun h => hR ((G.isProductive_maskSub_iff A).2 h)) hp,
    fun R hR p hex =>
      MaskChargeLimit.tendsto_pricingOutput_zero hm hγgpos hγgkeep hγgoff hΓg hR p hex⟩

/-- **E-III-16(c)** (III.16(c)). On one-reference grammars (every production references
at most one distinct rule), when `A` is exactly the set of non-terminal productions (every terminal
production masked, every non-terminal one kept), `ρ(M) → ρ(E^m_D)`.

Reading: one-reference is `Skeleton.OneReference G`; "`A` exactly the non-terminal productions" is
the hypothesis `∀ R p, p ∈ A R ↔ ∃ S, G.mult R p S ≠ 0`; `E^m_D` is `G.referenceMatrix m` (III.D11);
`M` at the parameter is `G.meanMat (γg g) m (Γg g)`; the family `γg`, `Γg` is that of E-III-16(a)
without its monotonicity, which is not needed. For other kept sets, the limit of the rows at the
rules that cannot finish on the kept productions is `maskLimitOperator_tendsto_pricingOutput`
(III.16(d)); keeping one of two stays gives a limit below `ρ(E^m_D)`,
`witness_twoStays_one_kept_limit`. Widened: productivity of `G` and positivity of `γ` (`hγ`) are not
read. -/
theorem maskChargeRadius_tendsto_realRadius_meanMat {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (γ m : G.ProdFun)
    (hm : G.IsShareVector m)
    (hone : Skeleton.OneReference G)
    (A : G.KeptSet)
    (hAnonterm : ∀ (R : V) (p : G.Production R), p ∈ A R ↔ ∃ S : V, G.mult R p S ≠ 0)
    (γg : ℝ → G.ProdFun) (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) :
    Tendsto (fun g => Matrix.realRadius (G.meanMat (γg g) m (Γg g))) atTop
      (𝓝 (Matrix.realRadius (G.referenceMatrix m))) := by
  exact MaskChargeRadius.tendsto_realRadius_meanMat hm hone A.2 hAnonterm hγgpos
    hγgkeep hγgoff hΓg

/-! ### III.17 — where the charge ceiling sits

`κ(G, m)` is `G.ceilingConst m` and `ρ(M_{γ,m})` is `(G.ceilingMeanMatrix γ m).realRadius`, as in
III.15. The two witnesses are library skeletons over `Fin 2`, `A = 0` and `B = 1`, each rule with
two productions; a charge is written by its four values `γ R p`. -/

/-- **E-III-17(a), the ceiling** (III.17(a)). On a productive skeleton whose productions each
reference at most one distinct rule, at every share vector, `κ(G, m) = ρ(E^m_D)`.

Reading: "at most one distinct rule" is `Skeleton.OneReference G`, `E^m_D` is
`G.referenceMatrix m` (III.D11). A production may reference its one rule several times. The radii
are bounded by `ρ(E^m_D)`, so the real supremum `G.ceilingConst m` is not at its value for unbounded
families. -/
theorem ceilingConst_eq_realRadius_referenceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {m : G.ProdFun} (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) : G.ceilingConst m = (G.referenceMatrix m).realRadius := by
  exact Skeleton.ceilingConst_eq_realRadius_referenceMatrix hG hone hm

/-- **E-III-17(a), the selection bound** (III.17(a)). On a productive skeleton whose productions
each reference at most one distinct rule, at every share vector, `κ(G, m) = ρ_sel(G, m)`.

Reading: `ρ_sel(G, m)` is `G.selectionBound m` (I.D15), which bounds the ceiling on every admissible
grammar (I.19(b)); on this class the two are equal. -/
theorem ceilingConst_eq_selectionBound {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {m : G.ProdFun} (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) : G.ceilingConst m = G.selectionBound m := by
  exact Skeleton.ceilingConst_eq_selectionBound hG hone hm

/-- **E-III-17(a), not attained** (III.17(a)). On such a skeleton with a cyclic component the radius
is positive and strictly below the ceiling at every positive charge.

Reading: "with a cyclic component" is `(Condensation.cycComponents G).Nonempty`. -/
theorem realRadius_ceilingMeanMatrix_lt_ceilingConst {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {m : G.ProdFun} (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) (hcyc : (Condensation.cycComponents G).Nonempty) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    0 < (G.ceilingMeanMatrix γ m).realRadius ∧
      (G.ceilingMeanMatrix γ m).realRadius < G.ceilingConst m := by
  exact Skeleton.realRadius_ceilingMeanMatrix_lt_ceilingConst hG hone hm hcyc hγ

/-- **E-III-17(a), where it is approached** (III.17(a)). On such a skeleton, at a positive charge at
most `a` on every production with a reference and at least `t > a` on every production without one,
the radius is at least `(1 − a/t) ρ(E^m_D)`. -/
theorem mul_realRadius_referenceMatrix_le_realRadius {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {m : G.ProdFun} (hG : G.Productive) (hone : G.OneReference)
    (hm : G.IsShareVector m) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {a t : ℝ} (ha : 0 < a)
    (hat : a < t) (href : ∀ (R : V) (p : G.Production R) (S : V), G.mult R p S ≠ 0 → γ R p ≤ a)
    (hterm : ∀ (R : V) (p : G.Production R), (∀ S, G.mult R p S = 0) → t ≤ γ R p) :
    (1 - a / t) * (G.referenceMatrix m).realRadius ≤ (G.ceilingMeanMatrix γ m).realRadius := by
  exact Skeleton.mul_realRadius_referenceMatrix_le_realRadius hG hone hm hγ ha hat href hterm

/-- **E-III-17(a), no cycle** (III.17(a)). On a productive skeleton without a cyclic component, at
every share vector, the radius is zero at every positive charge, and the ceiling is zero.

Widened: no bound on the number of references in a production is asked. -/
theorem ceiling_eq_zero_of_cycComponents_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {m : G.ProdFun} (hG : G.Productive) (hm : G.IsShareVector m)
    (hcyc : Condensation.cycComponents G = ∅) :
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ → (G.ceilingMeanMatrix γ m).realRadius = 0) ∧
      G.ceilingConst m = 0 := by
  exact ⟨fun _ hγ => Skeleton.realRadius_ceilingMeanMatrix_eq_zero hG hm hcyc hγ,
    Skeleton.ceilingConst_eq_zero hG hm hcyc⟩

/-- **E-III-17(b), witness: the ceiling above every corner** (III.17(b)). On `A → ⟨B⟩ | ⟨A⟩⟨A⟩⟨B⟩`,
`B → ε | ⟨A⟩⟨B⟩⁸` at the shares `(11/10, 9/10)`, `(3/2, 1/2)`: the skeleton is an admissible grammar
at `A` at every positive charge, `κ ≥ 93/200 = 0.465`, and the radius is at most `23/50 = 0.46` at
every positive charge at which the charges of `A → ⟨B⟩` and `B → ε` differ by a factor `100` either
way, or the charge of `⟨A⟩⟨A⟩⟨B⟩` is at least `100` times their sum, or that of `⟨A⟩⟨B⟩⁸` at least
`100` times the charge of `B → ε`.

Reading: `γ 0 0`, `γ 0 1`, `γ 1 0`, `γ 1 1` are the charges of `A → ⟨B⟩`, `A → ⟨A⟩⟨A⟩⟨B⟩`, `B → ε`,
`B → ⟨A⟩⟨B⟩⁸`. -/
theorem witness_ceilingCorner_le_ceilingConst :
    (∀ γ, CeilingCornerWitness.skeleton.IsPositiveCharge γ →
      CeilingCornerWitness.skeleton.IsAdmissibleGrammar 0 γ) ∧
    CeilingCornerWitness.skeleton.IsShareVector CeilingCornerWitness.shares ∧
    (93 : ℝ) / 200 ≤ CeilingCornerWitness.skeleton.ceilingConst CeilingCornerWitness.shares ∧
    ∀ γ : CeilingCornerWitness.skeleton.ProdFun, CeilingCornerWitness.skeleton.IsPositiveCharge γ →
      (100 * γ 1 0 ≤ γ 0 0 ∨ 100 * γ 0 0 ≤ γ 1 0 ∨ 100 * (γ 0 0 + γ 1 0) ≤ γ 0 1 ∨
        100 * γ 1 0 ≤ γ 1 1) →
      (CeilingCornerWitness.skeleton.ceilingMeanMatrix γ CeilingCornerWitness.shares).realRadius
        ≤ 23 / 50 := by
  exact ⟨fun _ hγ => CeilingCornerWitness.isAdmissibleGrammar hγ,
    CeilingCornerWitness.isShareVector_shares, CeilingCornerWitness.le_ceilingConst,
    fun _ hγ h => CeilingCornerWitness.radius_le_of_separated hγ h⟩

/-- **E-III-17(b), witness: the limits** (III.17(b)). On the same skeleton and shares. Along any
family of positive charges on which the ratio of the charges of `A → ⟨B⟩` and `B → ε` tends to
infinity or to zero, the radius is eventually at most `23/50`. Multiply the charges of a non-empty
set of productions by `g`, from any positive charge: for all large `g` the radius is at most `23/50`
when the set does not hold both `A → ⟨B⟩` and `B → ε`. When the set holds exactly these two, from
some positive charge the radius is at least `93/200` at every `g ≥ 1`.

Reading: the family is indexed by any type with any filter `l`; a corner, a limit along which the
ratio of any two charges tends to zero or to infinity, meets the hypothesis. -/
theorem witness_ceilingCorner_eventually_radius_le :
    (∀ {ι : Type*} {l : Filter ι} (γ : ι → CeilingCornerWitness.skeleton.ProdFun),
      (∀ i, CeilingCornerWitness.skeleton.IsPositiveCharge (γ i)) →
      (Tendsto (fun i => γ i 0 0 / γ i 1 0) l atTop ∨
        Tendsto (fun i => γ i 1 0 / γ i 0 0) l atTop) →
      ∀ᶠ i in l, (CeilingCornerWitness.skeleton.ceilingMeanMatrix (γ i)
        CeilingCornerWitness.shares).realRadius ≤ 23 / 50) ∧
    (∀ γ : CeilingCornerWitness.skeleton.ProdFun, CeilingCornerWitness.skeleton.IsPositiveCharge γ →
      ∀ (mask : Fin 2 → Fin 2 → Prop) [∀ R p, Decidable (mask R p)], (∃ R p, mask R p) →
      ¬ (mask 0 0 ∧ mask 1 0) →
      ∀ᶠ g : ℝ in atTop, (CeilingCornerWitness.skeleton.ceilingMeanMatrix
        (fun R p => if mask R p then g * γ R p else γ R p)
        CeilingCornerWitness.shares).realRadius ≤ 23 / 50) ∧
    ∃ γ : CeilingCornerWitness.skeleton.ProdFun, CeilingCornerWitness.skeleton.IsPositiveCharge γ ∧
      ∀ g : ℝ, 1 ≤ g → (93 : ℝ) / 200 ≤ (CeilingCornerWitness.skeleton.ceilingMeanMatrix
        (fun R p => if p = 0 then g * γ R p else γ R p)
        CeilingCornerWitness.shares).realRadius := by
  exact ⟨fun γ hγ h => CeilingCornerWitness.eventually_radius_le_corner γ hγ h,
    fun _ hγ mask _ hne hnot => CeilingCornerWitness.eventually_radius_le_masked hγ mask hne hnot,
    CeilingCornerWitness.peak, CeilingCornerWitness.peak_pos,
    fun _ hg => CeilingCornerWitness.le_radius_peakMask hg⟩

/-- **E-III-17(b), witness: a peak inside a face** (III.17(b)). On the same skeleton and shares,
hold the charge `783/5120` on `B → ε` and any positive charges `u, v ≤ 1/100` on the two branching
productions, and move the charge `a` of `A → ⟨B⟩` alone. The radius is at least `93/200` at `a =
157/320`, and at most `23/50` at every `a` at least `100` times, or at most a hundredth of, the
charge of `B → ε`.

Reading: `CeilingCornerWitness.line a u v` is the charge with these four values. -/
theorem witness_ceilingCorner_radius_line_interior_peak {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu1 : u ≤ 1 / 100) (hv1 : v ≤ 1 / 100) :
    (93 : ℝ) / 200 ≤ (CeilingCornerWitness.skeleton.ceilingMeanMatrix
      (CeilingCornerWitness.line (157 / 320) u v) CeilingCornerWitness.shares).realRadius ∧
    ∀ a : ℝ, 0 < a → (100 * (783 / 5120) ≤ a ∨ 100 * a ≤ 783 / 5120) →
      (CeilingCornerWitness.skeleton.ceilingMeanMatrix
        (CeilingCornerWitness.line a u v) CeilingCornerWitness.shares).realRadius ≤ 23 / 50 := by
  exact CeilingCornerWitness.radius_line_interior_peak hu hv hu1 hv1

/-- **E-III-17(c), witness: the ceiling along no ray** (III.17(c)). On `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨A⟩ |
ε` at the shares `(3/4, 5/4)`, `(8/5, 2/5)`: the skeleton is an admissible grammar at `A` at every
positive charge, and `κ = 1/2`. For every positive charge `γ` and every `d ≥ 0` some `ε > 0` has the
radius at `γ + g·d` at most `1/2 − ε` at every `g ≥ 0`. At the charge `1` on the two productions
with a reference, `t > 4` on `A → ε` and any `b ≥ t²` on `B → ε`, the radius is at least `1/2 −
2/t`. The spectral radius of the reference matrix is at least `3/4`, so the formula of (a) fails.

Reading: production `0` of each rule references and production `1` is `ε`. -/
theorem witness_ceilingRay_ceilingConst_eq_half :
    (∀ γ, CeilingRayWitness.skeleton.IsPositiveCharge γ →
      CeilingRayWitness.skeleton.IsAdmissibleGrammar 0 γ) ∧
    CeilingRayWitness.skeleton.IsShareVector CeilingRayWitness.shares ∧
    CeilingRayWitness.skeleton.ceilingConst CeilingRayWitness.shares = 1 / 2 ∧
    (∀ γ : CeilingRayWitness.skeleton.ProdFun, CeilingRayWitness.skeleton.IsPositiveCharge γ →
      ∀ d : CeilingRayWitness.skeleton.ProdFun, (∀ R p, 0 ≤ d R p) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ, 0 ≤ g → (CeilingRayWitness.skeleton.ceilingMeanMatrix
        (fun R p => γ R p + g * d R p) CeilingRayWitness.shares).realRadius ≤ 1 / 2 - ε) ∧
    (∀ t b : ℝ, 4 < t → t ^ 2 ≤ b →
      1 / 2 - 2 / t ≤ (CeilingRayWitness.skeleton.ceilingMeanMatrix
        (fun R p => if p = 0 then 1 else if R = 0 then t else b)
        CeilingRayWitness.shares).realRadius) ∧
    (3 : ℝ) / 4 ≤
      (CeilingRayWitness.skeleton.referenceMatrix CeilingRayWitness.shares).realRadius := by
  exact ⟨fun _ hγ => CeilingRayWitness.isAdmissibleGrammar hγ,
    CeilingRayWitness.isShareVector_shares, CeilingRayWitness.ceilingConst_eq,
    fun _ hγ _ hd => CeilingRayWitness.exists_radius_le_along_ray hγ hd,
    fun _ _ ht hb => CeilingRayWitness.le_radius_of_sq_le ht hb,
    CeilingRayWitness.le_realRadius_referenceMatrix⟩

/-- **E-III-17(c), witness: the ceiling below the selection bound** (III.17(c)). On the same
skeleton and shares the selection bound is `√(3/10) = 0.547…`, and the ceiling, `1/2`, lies strictly
below it.

Reading: `ρ_sel(G, m)` is `selectionBound`, as in `ceilingConst_eq_selectionBound`. -/
theorem witness_ceilingRay_ceilingConst_lt_selectionBound :
    CeilingRayWitness.skeleton.selectionBound CeilingRayWitness.shares = √(3 / 10) ∧
    CeilingRayWitness.skeleton.ceilingConst CeilingRayWitness.shares <
      CeilingRayWitness.skeleton.selectionBound CeilingRayWitness.shares := by
  exact ⟨CeilingRayWitness.selectionBound_eq, CeilingRayWitness.ceilingConst_lt_selectionBound⟩

/-! ### III.18 — layered solves: rate and tolerance propagation -/

/-- **E-III-18(a)** (III.18(a), the layer).
For every set `V_sol` of rules, III.6 holds on the layer over `V_sol` at `u = Γ̄`, with
modulus `υ^layer_min ≥ υ_min` restricted to its rules; a layer with no in-layer reference is solved
exactly by one application of its operator.

Reading: the layer is `G.layerSkeleton Vsol` with charge `G.layerCharge Vsol γ Γ`, shares
`G.layerShares Vsol m`, fixed point `layerRestrict Vsol Γ` (I.26(a), I.10(a), cited); `υ^layer_min`
is its floor modulus; "`υ_min` restricted to its rules" is `min_{R ∉ V_sol} Φ(0)(R)/Γ̄(R)`. "III.6
holds on the layer" is stated as III.6(a) and III.6(d) on the layer; (d) with `x₀ = 0`, `x₀ = aΓ̄`
and the constant schedule gives (b), (c). A schedule with a sequence of epochs is fair, so fairness
is not asked beside it. The layer is assumed to have a production (instance). The modulus of a
component system is treated in `effectiveCharge_iInf_div_le_componentFloorModulus`. Widened: closure
of `V_sol` under references (`hVsol`) is not read. -/
theorem layer_rate {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    [Nonempty ((R : {R : V // R ∉ Vsol}) × (G.layerSkeleton Vsol).Production R)] :
    (⨅ R : {R : V // R ∉ Vsol}, G.chargedPhiAtShares γ m 0 R.1 / Γ R.1) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ∧
    0 < (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
        (G.layerShares Vsol m) (layerRestrict Vsol Γ) ∧
    (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ≤ 1 ∧
    (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ Γ) / Real.vectorMax
        (layerRestrict
        Vsol Γ) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ∧
    (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ Γ) /
        Real.vectorMax ((G.layerSkeleton Vsol).structuralBound (G.layerCharge Vsol γ Γ)
          (G.layerShares Vsol m)) ≤
      (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
        (layerRestrict Vsol Γ) ∧
    (∀ (x₀ : {R : V // R ∉ Vsol} → ℝ) (a : ℝ), 1 ≤ a → IsTrialState x₀ →
      (∀ R, x₀ R ≤ a * layerRestrict Vsol Γ R) →
      ∀ U : ℕ → Finset {R : V // R ∉ Vsol}, ∀ b : ℕ → ℕ,
        (∀ j, Epochs.IsEpoch (G.layerSkeleton Vsol) U (b j) (b (j + 1))) →
        ∀ (j : ℕ) (R : {R : V // R ∉ Vsol}),
          -((1 - (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
                (G.layerShares Vsol m) (layerRestrict Vsol Γ)) ^ j * Γ R.1) ≤
            (G.layerSkeleton Vsol).chargedIter (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
              U x₀ (b j) R - Γ R.1 ∧
          (G.layerSkeleton Vsol).chargedIter (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
              U x₀ (b j) R - Γ R.1 ≤
            (1 - (G.layerSkeleton Vsol).chargedFloorModulus (G.layerCharge Vsol γ Γ)
                (G.layerShares Vsol m) (layerRestrict Vsol Γ)) ^ j * (a - 1) * Γ R.1) ∧
    (G.HasNoInLayerRef Vsol → ∀ x : {R : V // R ∉ Vsol} → ℝ,
      G.layerPhiAtShares Vsol γ m Γ x = layerRestrict Vsol Γ) := by
  exact ChargedLayer.layer_rate hG γ m hγ hm hΓ Vsol

/-- **E-III-18(a), component systems** (III.18(a), component clause). On a
component system, `υ^C_min ≥ min_{p∈C} γ_C(p) / max_C Γ̄` (I.D14's effective charge).

Reading: the component `C` is the component `Condensation.component G R₀` of a rule; its system is
`G.componentSkeleton C` (the layer over `Cᶜ` at `Γ̄`) with charge `G.layerCharge Cᶜ γ Γ`, which
is the effective charge `G.effectiveCharge γ Γ C` on its productions; `υ^C_min` is that system's
floor modulus against `layerRestrict Cᶜ Γ`; `min_{p∈C}` ranges over the productions of the rules of
`C`, `max_C Γ̄` over the rules of `C` (real infimum and supremum over finite nonempty types). -/
theorem effectiveCharge_iInf_div_le_componentFloorModulus {V : Type*} [Fintype V] [DecidableEq V] (G
    : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R₀ : V) :
    (⨅ q : (R : {R : V // R ∉ (Condensation.component G R₀)ᶜ}) ×
          (G.componentSkeleton (Condensation.component G R₀)).Production R,
        G.effectiveCharge γ Γ (Condensation.component G R₀) q.1.1 q.2) /
      (⨆ R : {R : V // R ∉ (Condensation.component G R₀)ᶜ}, Γ R.1) ≤
    (G.componentSkeleton (Condensation.component G R₀)).chargedFloorModulus
      (G.layerCharge (Condensation.component G R₀)ᶜ γ Γ) (G.layerShares (Condensation.component G
          R₀)ᶜ m)
      (layerRestrict (Condensation.component G R₀)ᶜ Γ) := by
  exact ChargedLayer.effectiveCharge_iInf_div_le_componentFloorModulus hG γ m hγ hm hΓ R₀

/-- **E-III-18(b)** (III.18(b), tolerance, one layer). If
`(1−ε)Γ̄ ≤ u ≤ (1+ε)Γ̄` on `V_sol`, `0 ≤ ε < 1`, then the layer's fixed point lies in
`[(1−ε)Γ̄, (1+ε)Γ̄]` off `V_sol` — propagation constant one, no spectral condition.

Reading: `ε` is a relative accuracy, `0 ≤ ε` (without it the claim fails at `V_sol = ∅`); "the
layer's fixed point" is read in predicate form: the layer at priced-in values `u` has a fixed
point, and every fixed point lies in the band.
Widened: closure of `V_sol` under references (`hVsol`)
is not read. -/
theorem layer_band {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    (u : V → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hu : ∀ S ∈ Vsol, (1 - ε) * Γ S ≤ u S ∧ u S ≤ (1 + ε) * Γ S) :
    (∃ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
      (G.layerCharge Vsol γ u) (G.layerShares Vsol m) Γl) ∧
    ∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
        (G.layerCharge Vsol γ u) (G.layerShares Vsol m) Γl →
      ∀ R, (1 - ε) * Γ R.1 ≤ Γl R ∧ Γl R ≤ (1 + ε) * Γ R.1 := by
  exact ChargedLayer.layer_band hG γ m hγ hm hΓ Vsol u hε₀ hε₁ hu

/-- **E-III-18(b), chains** (III.18(b), second sentence). Along a chain of
layers solved to relative accuracies `ε_i`, level `k` lies in
`[Π_{i≤k}(1−ε_i)Γ̄, Π_{i≤k}(1+ε_i)Γ̄]`, and in `[Π_{i≤k}(1−ε_i)Γ̄, Γ̄]` when every priced-in value
is a certified lower bound.

Reading: a chain of layers is any level function `lev` (references need not stay level); level
`k`'s layer is the layer over the rules of level `< k` with priced-in values the computed values
`x`; "solved to relative accuracy `ε_k`" is: at level `k`, `x` lies within `(1 ± ε_k)` of that
layer's fixed point (every fixed point, predicate form), `0 ≤ ε_k < 1`; "every priced-in value is
a certified lower bound" is: at every level `x` lies below that layer's fixed point. Products run
over `i = 0, …, lev R`.
Widened: the level hypothesis `hlev` (no reference goes
up a level) is not read. -/
theorem chain_band {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (lev : V → ℕ)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i ∧ ε i < 1) (x : V → ℝ)
    (hx : ∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γ x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
      ∀ R, lev R.1 = k → (1 - ε k) * Γl R ≤ x R.1 ∧ x R.1 ≤ (1 + ε k) * Γl R) :
    (∀ R : V, (∏ i ∈ Finset.range (lev R + 1), (1 - ε i)) * Γ R ≤ x R ∧
      x R ≤ (∏ i ∈ Finset.range (lev R + 1), (1 + ε i)) * Γ R) ∧
    ((∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γ x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
      ∀ R, lev R.1 = k → x R.1 ≤ Γl R) → ∀ R : V, x R ≤ Γ R) := by
  exact ChargedLayer.chain_band hG γ m hγ hm hΓ lev ε hε x hx

/-- **E-III-18(c)** (III.18(c)). III.7's certificates and III.9–III.12
apply layer by layer, with the layer's least charge `≥ γ_min`; every constant dividing by `γ_min` is
finite at every positive charge.

Reading: "apply layer by layer" is stated as: the layer over `V_sol` at any nonnegative priced-in
values `u` satisfies the standing hypotheses of those statements (productive, positive
charge,
share vector), so they instantiate on it (its fixed point is supplied by I.10 / I.26(a));
"least charge `≥ γ_min`" is `γ_min ≤ γ^layer_min` when the layer has a production; "finite"
is `0 < γ^layer_min`.
Widened: closure of `V_sol` under references (`hVsol`) is not read. -/
theorem layer_standing {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    [Nonempty ((R : V) × G.Production R)] (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Vsol : Finset V)
    (u : V → ℝ) (hu : ∀ S, 0 ≤ u S) :
    (G.layerSkeleton Vsol).Productive ∧
    (G.layerSkeleton Vsol).IsPositiveCharge (G.layerCharge Vsol γ u) ∧
    (G.layerSkeleton Vsol).IsShareVector (G.layerShares Vsol m) ∧
    ∀ [Nonempty ((R : {R : V // R ∉ Vsol}) × (G.layerSkeleton Vsol).Production R)],
      G.leastCharge γ ≤ (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ u) ∧
      0 < (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ u) := by
  exact ChargedLayer.layer_standing hG γ m hγ hm Vsol u hu

/-- **E-III-18(d), the fixed point** (III.18(d), first sentence). Let the layer's charge be
supplied as `γ̂` with `(1−ε)γ ≤ γ̂ ≤ (1+ε)γ` on
the layer's productions and the priced-in values as `u` with `(1−ε)Γ̄ ≤ u ≤ (1+ε)Γ̄` on `V_sol`,
`0 ≤ ε < 1`. Then the layer's fixed point at `(γ̂, u)` lies in `[(1−ε)Γ̄, (1+ε)Γ̄]` off `V_sol`.

Reading: the layer at `(γ̂, u)` is `G.layerSkeleton Vsol` with charge `G.layerCharge Vsol γ̂ u` and
shares `G.layerShares Vsol m`; "the layer's productions" are the productions of the rules off
`V_sol` (the values of `γ̂` on rules of `V_sol` are never read and are left free); "the layer's
fixed point" is read in predicate form as in E-III-18(b): one exists and every one lies in the band.
`0 ≤ ε` as in E-III-18(b). At `γ̂ = γ` this is E-III-18(b). Widened: the closure of `V_sol` under
references is not assumed.
-/
theorem layer_band_supplied {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    (γh : G.ProdFun) (u : V → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hγh : ∀ (R : V), R ∉ Vsol → ∀ p : G.Production R,
      (1 - ε) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + ε) * γ R p)
    (hu : ∀ S ∈ Vsol, (1 - ε) * Γ S ≤ u S ∧ u S ≤ (1 + ε) * Γ S) :
    (∃ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
      (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl) ∧
    ∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
        (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl →
      ∀ R, (1 - ε) * Γ R.1 ≤ Γl R ∧ Γl R ≤ (1 + ε) * Γ R.1 := by
  exact ChargedLayer.layer_band_supplied hG γ m hγ hm Γ hΓ Vsol γh u ε hε₀ hε₁ hγh hu

/-- **E-III-18(d), the rows** (III.18(d), second clause). In the setting of
E-III-18(d) the layer's rows at `(γ̂, u)` lie within the factor `(1+ε)/(1−ε)` of the exact rows,
and only the spread of the supplied data moves a row: a common factor moves none.

Reading: "the exact rows" of a rule `R` off `V_sol` are the pricing output `P(p|R)` of the whole
grammar at `(γ, m, Γ̄)`; the supplied rows are the pricing output of the layer at `(G.layerCharge
Vsol γ̂ u, G.layerShares Vsol m)` and any of its fixed points `Ŵ` (predicate form), the layer's
productions being the ambient ones. "Within the factor `κ`" is two-sided and written
without division: `P ≤ κ·P̂` and `P̂ ≤ κ·P`, here multiplied through by `1−ε`. "Only the spread
moves a row" is stated as the second conjunct: if the supplied charge on the layer's productions
and the priced-in values on `V_sol` both lie in `[a, a·κ]` times their exact values (`a > 0`, `κ ≥
1`, any supplied data `γ̃`, `ũ`), every row lies within the factor `κ`; at `κ =
1` (a common factor `a`, any `a > 0`) every row is the exact row. The clause's wording "the spread
of `γ̂/γ` across a rule's productions" is read as the spread over the whole supplied input (the
layer's charges and the priced-in values together): a factor common to one rule's productions alone
can move that rule's row, because the part of a production charge that comes from its references is
not scaled. The first conjunct is the second at `a = 1−ε`, `κ = (1+ε)/(1−ε)`, stated separately as
the clause does. Widened: neither productivity nor the closure of `V_sol` under references is
assumed. -/
theorem layer_rows_supplied {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V)
    (γh : G.ProdFun) (u : V → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hγh : ∀ (R : V), R ∉ Vsol → ∀ p : G.Production R,
      (1 - ε) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + ε) * γ R p)
    (hu : ∀ S ∈ Vsol, (1 - ε) * Γ S ≤ u S ∧ u S ≤ (1 + ε) * Γ S) :
    (∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
        (G.layerCharge Vsol γh u) (G.layerShares Vsol m) Γl →
      ∀ (R : {R : V // R ∉ Vsol}) (p : G.Production R.1),
        (1 - ε) * G.pricingOutput γ m Γ R.1 p ≤
            (1 + ε) * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γh u)
              (G.layerShares Vsol m) Γl R p ∧
          (1 - ε) * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γh u)
              (G.layerShares Vsol m) Γl R p ≤
            (1 + ε) * G.pricingOutput γ m Γ R.1 p) ∧
    ∀ (a κ : ℝ), 0 < a → 1 ≤ κ → ∀ (γt : G.ProdFun) (ut : V → ℝ),
      (∀ (R : V), R ∉ Vsol → ∀ p : G.Production R, a * γ R p ≤ γt R p ∧ γt R p ≤ a * κ * γ R p) →
      (∀ S ∈ Vsol, a * Γ S ≤ ut S ∧ ut S ≤ a * κ * Γ S) →
      ∀ Γl : {R : V // R ∉ Vsol} → ℝ, (G.layerSkeleton Vsol).IsNonnegFixedPoint
          (G.layerCharge Vsol γt ut) (G.layerShares Vsol m) Γl →
        ∀ (R : {R : V // R ∉ Vsol}) (p : G.Production R.1),
          G.pricingOutput γ m Γ R.1 p ≤
              κ * (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γt ut)
                (G.layerShares Vsol m) Γl R p ∧
            (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γt ut)
                (G.layerShares Vsol m) Γl R p ≤
              κ * G.pricingOutput γ m Γ R.1 p := by
  exact ChargedLayer.layer_rows_supplied γ m hγ hm Γ hΓ Vsol γh u ε hε₀ hε₁ hγh hu

/-- **E-III-18(d), chains** (III.18(d), last clause). Along a chain of layers
whose charge is supplied with error, the factors multiply as in E-III-18(b): if level `i`'s charge
is supplied within `(1 ± η_i)` and level `i` is solved to relative accuracy `ε_i`, level `k` lies in
`[Π_{i≤k}(1−η_i)(1−ε_i)Γ̄, Π_{i≤k}(1+η_i)(1+ε_i)Γ̄]`; and in `[·, Γ̄]` when the supplied charge
is nowhere above `γ` and every priced-in value is a certified lower bound.

Reading: the chain is E-III-18(b)'s (a level function `lev` along which references never go up;
level `k`'s layer prices in the rules of level `< k` at the computed values `x`), now at one
supplied charge `γ̂` whose relative error on the productions of a rule of level `i` is at most `η_i`
(`0 ≤ η_i < 1`); "solved to relative accuracy `ε_k`" is: at level `k`, `x` lies within `(1 ± ε_k)`
of every fixed point of that layer at the supplied charge. The charge error and the solve error are
kept as separate sequences (the clause's single `ε` is `η = ε_charge`, and E-III-18(b) is `η = 0`);
the certified-lower-bound clause needs the supplied charge `≤ γ` (an upward charge error can lift a
level above `Γ̄`), stated as its hypothesis. -/
theorem chain_band_supplied {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (lev : V → ℕ)
    (hlev : ∀ (R : V) (p : G.Production R) (S : V), G.mult R p S ≠ 0 → lev S ≤ lev R)
    (γh : G.ProdFun) (η : ℕ → ℝ) (hη : ∀ i, 0 ≤ η i ∧ η i < 1)
    (hγh : ∀ (R : V) (p : G.Production R),
      (1 - η (lev R)) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + η (lev R)) * γ R p)
    (ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i ∧ ε i < 1) (x : V → ℝ)
    (hx : ∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
      (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
        (G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x)
        (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
      ∀ R, lev R.1 = k → (1 - ε k) * Γl R ≤ x R.1 ∧ x R.1 ≤ (1 + ε k) * Γl R) :
    (∀ R : V, (∏ i ∈ Finset.range (lev R + 1), (1 - η i) * (1 - ε i)) * Γ R ≤ x R ∧
      x R ≤ (∏ i ∈ Finset.range (lev R + 1), (1 + η i) * (1 + ε i)) * Γ R) ∧
    ((∀ (R : V) (p : G.Production R), γh R p ≤ γ R p) →
      (∀ (k : ℕ) (Γl : {R : V // R ∉ Finset.univ.filter (fun S => lev S < k)} → ℝ),
        (G.layerSkeleton (Finset.univ.filter fun S => lev S < k)).IsNonnegFixedPoint
          (G.layerCharge (Finset.univ.filter fun S => lev S < k) γh x)
          (G.layerShares (Finset.univ.filter fun S => lev S < k) m) Γl →
        ∀ R, lev R.1 = k → x R.1 ≤ Γl R) → ∀ R : V, x R ≤ Γ R) := by
  exact ChargedLayer.chain_band_supplied hG γ m hγ hm Γ hΓ lev hlev γh η hη hγh ε hε x hx

/-! ### III.19 — re-solving after a change of skeleton, charge or shares -/

/-- **E-III-19(a)** (III.19(a), first sentence). Let a grammar at
`(γ, m)` with fixed point `Γ̄` be changed into a grammar at a positive charge `γ′` and share vector
`m′` with fixed point `Γ̄′`, and let `V_sol` be the rules that reach no changed rule. Then `V_sol`
is closed under references and `Γ̄′ = Γ̄` on `V_sol`; the rest re-solves on the layer over `V_sol`.

Reading: the change is `chg : GrammarChange G G'`; "changed" is `chg.IsChangedRule` (a new rule, or
productions, charges, shares or references not matched to its origin's), `V_sol` is
`chg.unaffectedRules γ m γ' m'`; `Γ̄′ = Γ̄` on `V_sol` is read through the origin map; "the rest
re-solves on the layer over `V_sol`" is: the layer of the new grammar over `V_sol`, priced in at the
carried state (any nonnegative values `v` on new rules), has the new grammar's values `Γ̄′` as a
fixed point off `V_sol`. A change of the shares alone, on the same skeleton at the same charge,
changes only rules whose shares differ (`GrammarChange.changedRules_refl_subset`). Widened:
productivity of `G` and of `G'`, positivity of `γ` (`hγ`) and the share-vector property of `m`
(`hm`) are not read. -/
theorem unaffectedRules_resolve {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V') (chg : GrammarChange G G')
    (γ m : G.ProdFun) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (γ' m' : G'.ProdFun)
    (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsShareVector m') (Γ' : V' → ℝ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    G'.IsRefClosed (chg.unaffectedRules γ m γ' m') ∧
    (∀ R' ∈ chg.unaffectedRules γ m γ' m', ∀ R : V, chg.origin R' = some R → Γ' R' = Γ R) ∧
    ∀ v : V' → ℝ,
      (G'.layerSkeleton (chg.unaffectedRules γ m γ' m')).IsNonnegFixedPoint
        (G'.layerCharge (chg.unaffectedRules γ m γ' m') γ' (chg.carriedState Γ v))
        (G'.layerShares (chg.unaffectedRules γ m γ' m') m')
        (layerRestrict (chg.unaffectedRules γ m γ' m') Γ') := by
  exact chg.unaffectedRules_resolve hΓ hγ' hm'.1 hΓ'

/-- **E-III-19(a), cut pricings** (III.19(a), second sentence). At a cut
pricing at a frozen supplied charge, reach is read in `G_cut`: a share change on a component `C`
re-solves the component system of `C` alone.

Reading: the cut pricing is a fixed point of `Condensation.cutGraph G` at the frozen charge `γ`
(before: shares `m`, fixed point `Γ` of the charged operator; after: shares `m'`, fixed point `Γ'`
of the charged operator); a share change on the component `C = Condensation.component G R₀` changes
the shares only on the rules of `C`. "Reach is read in `G_cut`" is: every rule outside `C` is
unaffected in the cut reading (`(GrammarChange.refl G).cutUnaffectedRules`); "re-solves the
component system of `C` alone" is: the fixed point off `C` is unchanged, and on `C` the new values
are a fixed point of the cut skeleton's system on `C` priced in at the old fixed point.
Widened: productivity of `G` and the share-vector property of
`m` (`hm`) are not read. -/
theorem cutShareStep_resolve {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m m' : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm' : G.IsShareVector m') (R₀ : V)
    (hshares : ∀ R : V, R ∉ Condensation.component G R₀ → ∀ p : G.Production R, m' R p = m R p)
    (Γ Γ' : V → ℝ) (hΓ : (Condensation.cutGraph G).IsNonnegFixedPoint γ m Γ)
    (hΓ' : (Condensation.cutGraph G).IsNonnegFixedPoint γ m' Γ') :
    (Condensation.component G R₀)ᶜ ⊆ (GrammarChange.refl G).cutUnaffectedRules γ m γ m' ∧
    (∀ R : V, R ∉ Condensation.component G R₀ → Γ' R = Γ R) ∧
    ((Condensation.cutGraph G).layerSkeleton (Condensation.component G
        R₀)ᶜ).IsNonnegFixedPoint
      ((Condensation.cutGraph G).layerCharge (Condensation.component G R₀)ᶜ γ Γ)
      ((Condensation.cutGraph G).layerShares (Condensation.component G R₀)ᶜ m')
      (layerRestrict (Condensation.component G R₀)ᶜ Γ') := by
  exact Skeleton.cutShareStep_resolve G hγ hm'.1 R₀ hshares hΓ hΓ'

/-- **E-III-19(b)** (III.19(b)). From the carried state (the old fixed
point extended by any nonnegative values on new rules), every fair iteration converges to `Γ̄′`; if
the start is `≤ aΓ̄′` the envelope of III.6(d) applies with the new modulus `υ′_min`.

Reading: the start is `chg.carriedState Γ v` with `v ≥ 0`; convergence is in the product
topology along `G'.chargedIter γ' m' U`; `υ′_min` is `G'.chargedFloorModulus γ' m' Γ'`; epochs
as in E-III-6(c).
Widened: productivity of `G`, positivity of `γ` (`hγ`) and the
share-vector property of `m` (`hm`) are not read; that `G'` is productive follows from its fixed
point `Γ'`, as in E-III-6(a). -/
theorem carriedState_resolve_tendsto {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V') (chg : GrammarChange G G')
    (γ m : G.ProdFun) (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (γ' m' : G'.ProdFun)
    (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsShareVector m') (Γ' : V' → ℝ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    ∀ v : V' → ℝ, (∀ R, 0 ≤ v R) →
      (∀ U : ℕ → Finset V', Skeleton.IsFair U →
        Tendsto (G'.chargedIter γ' m' U (chg.carriedState Γ v)) atTop (𝓝 Γ')) ∧
      ∀ a : ℝ, 1 ≤ a → (∀ R, chg.carriedState Γ v R ≤ a * Γ' R) →
        ∀ U : ℕ → Finset V', ∀ b : ℕ → ℕ,
          (∀ j, Epochs.IsEpoch G' U (b j) (b (j + 1))) → ∀ (j : ℕ) (R : V'),
            -((1 - G'.chargedFloorModulus γ' m' Γ') ^ j * Γ' R) ≤
              G'.chargedIter γ' m' U (chg.carriedState Γ v) (b j) R - Γ' R ∧
            G'.chargedIter γ' m' U (chg.carriedState Γ v) (b j) R - Γ' R ≤
              (1 - G'.chargedFloorModulus γ' m' Γ') ^ j * (a - 1) * Γ' R := by
  exact chg.carriedState_resolve_tendsto hΓ.1 hγ' hm' hΓ'

/-- **E-III-19(c)** (III.19(c)). The carried state is `Γ̄` extended by any nonnegative values on new
rules. A carried state that passes the one-epoch check at `(γ′, m′)` is a certified supersolution
and Newton–policy iteration from it has III.10's count with `ξ^rel_{∞,0} = ‖x_0 − Γ̄′‖_{Γ̄′}`;
otherwise `bnd′`, or the tangent bracket of the from-below run, supplies a certified start.

Reading: the carried state is `chg.carriedState Γ v` at any values `v` on new rules and any old
values `Γ` (the clause's named object is the case `v ≥ 0`, `Γ = Γ̄`); "certified supersolution" is
`Γ̄′ ≤ x_0`; "III.10's count" is `ξ^rel_{∞,j} ≤ ε` once `j ≥ steps(ξ^rel_{∞,0}, ε)`; "otherwise
`bnd′` supplies a certified start" is: the checked start with fallback `bnd′`
(`G'.boundStart γ' m'`) is a supersolution; "or the tangent bracket" is: at every iterate `y` of a
from-below run, under any schedule, at `(γ', m')` that does not abstain
(`¬ G'.BracketAbstains γ' m' y`, i.e. `ρ(D_y) < 1`), the checked start with fallback `y⁺` is a
supersolution. Widened: the old grammar's charge and shares `γ, m` and every hypothesis on the old
grammar (`hG hγ hm hΓ`: `Γ` enters only as the carried values) and nonnegativity of the new-rule
values `v` are not read; that `G'` is productive follows from its fixed point `Γ'`, as in
E-III-6(a). -/
theorem checkedStarts_of_carriedState {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V') (chg : GrammarChange G G')
    (Γ : V → ℝ)
    (γ' m' : G'.ProdFun)
    (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsShareVector m') (Γ' : V' → ℝ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    ∀ v : V' → ℝ,
      (G'.IsSupersolution γ' m' (chg.carriedState Γ v) →
        (∀ R, Γ' R ≤ chg.carriedState Γ v R) ∧
        ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, stepCount (errorNorm Γ' (chg.carriedState Γ v)) ε ≤ j →
          errorNorm Γ' (G'.newtonIter γ' m' (chg.carriedState Γ v) j) ≤ ε) ∧
      G'.IsSupersolution γ' m' (G'.boundStart γ' m' (chg.carriedState Γ v)) ∧
      ∀ U : ℕ → Finset V', ∀ t : ℕ,
        ¬ G'.BracketAbstains γ' m' (G'.chargedIter γ' m' U 0 t) →
        G'.IsSupersolution γ' m' (G'.checkedStart γ' m' (chg.carriedState Γ v)
          (G'.newtonStep γ' m' (G'.chargedIter γ' m' U 0 t))) := by
  exact fun v =>
    Skeleton.checkedStarts_of_isNonnegFixedPoint G'
      (ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ' hm' hΓ') hγ' hm'.1 hΓ'
      (chg.carriedState Γ v)

/-- **E-III-19(d)** (III.19(d)). The carried state need not be a
supersolution: whenever a change raises any solved charge (`Γ̄′ ≰ Γ̄` on the carried rules), every
carried state fails the one-epoch check at `(γ′, m′)`.

Reading: "the carried rules" are the new rules with an origin; "raises a solved charge" is
`Γ R < Γ' R'` at some rule `R'` with origin `R`; "fails the check" is
`¬ G'.IsSupersolution γ' m' (chg.carriedState Γ v)` for every choice `v` on new rules.
Widened: the old grammar's charge and shares `γ, m` and every hypothesis on the
old grammar (`hG hγ hm hΓ`: `Γ` enters only as the carried values) and productivity of `G'`
(`hG'`) are not read. -/
theorem not_isSupersolution_carriedState {V V' : Type*} [Fintype V] [Fintype V']
    (G : Skeleton V) (G' : Skeleton V') (chg : GrammarChange G G')
    (Γ : V → ℝ)
    (γ' m' : G'.ProdFun)
    (hγ' : G'.IsPositiveCharge γ') (hm' : G'.IsShareVector m') (Γ' : V' → ℝ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    (∃ (R' : V') (R : V), chg.origin R' = some R ∧ Γ R < Γ' R') →
      ∀ v : V' → ℝ, ¬ G'.IsSupersolution γ' m' (chg.carriedState Γ v) := by
  exact chg.not_isSupersolution_carriedState hγ' hm'.1 hΓ'

/-- **E-III-19(e)** (III.19(e), warm start across a share step). For a share
step `m → m′` at a fixed charge, the first-order predictor `x_pred := Γ̄ + dΓ̄` is offered to the
one-epoch check: if it passes, it is a certified start for (c); if it fails, the start is `bnd′`,
or the from-below bracket when it does not abstain. The predictor needs no certificate to be
proposed.

Reading: same skeleton and charge; `x_pred` is `G.shareStepPredictor γ m m'` (`dΓ̄` is one linear
solve with `I − J`, III.20, built on the from-zero solve; the clause is a checked property, true
whatever the predictor's value); the checked start is `G.shareStepWarmStart γ m m' fallback`;
"certified start for (c)" is `Γ̄′ ≤ x_pred` with III.10's count; the bracket fallback is `y⁺` at a
non-abstaining iterate `y` of a from-below run at `(γ, m′)`, under any schedule. "Needs no
certificate to be proposed" is carried by the predictor being a plain vector. That every inflation
of the predictor passes for small enough steps is E-III-19(e)'s inflated clause
(`eventually_isSupersolution_inflated_shareStepPredictor`); the explicit radius is III.19(e)′
(`isSupersolution_inflated_shareStepPredictor_of_radius`). Widened: the share-vector property of `m`
(`hm`), the old solved charges `Γ` and their fixed-point property (`hΓ`) are not read; that `G` is
productive follows from the new fixed point `Γ'`, as in E-III-6(a). -/
theorem checkedStarts_of_isNonnegFixedPoint {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m m' : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm' : G.IsShareVector m')
    (Γ' : V → ℝ) (hΓ' : G.IsNonnegFixedPoint γ m' Γ') :
    (G.IsSupersolution γ m' (G.shareStepPredictor γ m m') →
      (∀ R, Γ' R ≤ G.shareStepPredictor γ m m' R) ∧
      ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, stepCount (errorNorm Γ' (G.shareStepPredictor γ m m')) ε ≤ j →
        errorNorm Γ' (G.newtonIter γ m' (G.shareStepPredictor γ m m') j) ≤ ε) ∧
    G.IsSupersolution γ m' (G.shareStepWarmStart γ m m' (G.structuralBound γ m')) ∧
    ∀ U : ℕ → Finset V, ∀ t : ℕ,
      ¬ G.BracketAbstains γ m' (G.chargedIter γ m' U 0 t) →
      G.IsSupersolution γ m' (G.shareStepWarmStart γ m m'
        (G.newtonStep γ m' (G.chargedIter γ m' U 0 t))) := by
  exact Skeleton.checkedStarts_of_isNonnegFixedPoint G
    (ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ hm' hΓ') hγ hm'.1 hΓ'
    (G.shareStepPredictor γ m m')

/-- **E-III-19(e), inflated predictor** (III.19(e), "every inflation passes for small steps"). For
every `a > 0` there is a neighbourhood of the shares `m` such that for
every `m′` in it the inflated first-order predictor `(1 + a)·x_pred` passes the one-epoch check at
`(γ, m′)`.

Reading: same skeleton and charge as E-III-19(e); `x_pred` is `G.shareStepPredictor γ m m'`
(`Γ̄ + dΓ̄` along `dm = m′ − m`, III.20, built on the from-zero solve
`G.chargedLfp γ m`, the fixed point `Γ̄` at `(γ, m)`); "a neighbourhood of `m` among the
share vectors" is read through the filter `𝓝 m` on production functions; "passes the one-epoch
check `Φ_{γ,m′}(x) ≤ x`" is `G.IsSupersolution γ m'` (I.11(a); it also asks `x ≥ 0`, true near `m`
as `Γ̄ > 0`). This clause states no radius; an explicit one is
`isSupersolution_inflated_shareStepPredictor_of_radius` (III.19(e)′). Widened: `m'` ranges over all
production functions near `m`, not only the share vectors (no normalisation of `m'` is assumed);
near `m` every `m'` is positive, and the argument uses only continuity in `m'`. The share-vector
clause is the restriction to `IsShareVector m'`. -/
theorem eventually_isSupersolution_inflated_shareStepPredictor {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ m' in 𝓝 m,
      G.IsSupersolution γ m' (fun R => (1 + a) * G.shareStepPredictor γ m m' R) := by
  exact InflatedPredictor.eventually_isSupersolution_inflated_shareStepPredictor hG hγ hm
    ha

/-- The tangent margin `θ` of III.19(e)′: `min_R k(R)/Γ̄(R)`, with `k` the solver constant. JUNK
VALUES: `0` on a skeleton with no rule, and the quotient is `0` where `Γ̄(R)` reads `0`. -/
noncomputable def tangentMargin {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (γ m : G.ProdFun) : ℝ :=
  ⨅ R, G.solverConst γ m R / G.chargedLfp γ m R

/-- **E-III-19(e)′, the explicit radius** (III.19(e)′). Let `θ` be the tangent
margin at `(γ, m)` and let the step change each share by at most the fraction `r`. Whenever
`64 (1 + a) r² ≤ a θ²`, the inflated predictor `(1 + a)·x_pred` passes the one-epoch check at
`(γ, m′)`; and `θ ≥ υ_min`, so the same radius holds with the floor modulus in place of `θ`.

Reading: `θ` is `tangentMargin G γ m` (`min_R k(R)/Γ̄(R)`, `k = G.solverConst γ m` the tangent
constant at `Γ̄ = G.chargedLfp γ m`); that `0 < θ ≤ 1` and `θ = 1 − ‖J‖` is
`tangentMargin_eq_one_sub_solvedChargeOpNorm`; `υ_min` is `G.chargedFloorModulus γ m Γ̄`. The step
is relative, production by production: `|m′_p − m_p| ≤ r·m_p`. `m′` need not be normalised (as in
E-III-19(e)'s inflated clause, no `IsShareVector m'` assumed). `θ` reads `Γ̄`, so the radius is
known only once `Γ̄` is. "Passes the one-epoch check" is `G.IsSupersolution γ m'`. -/
theorem isSupersolution_inflated_shareStepPredictor_of_radius {V : Type*} [Fintype V] [DecidableEq
    V] (G : Skeleton V)
    (hG : G.Productive) (γ m m' : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (a r : ℝ) (ha : 0 < a)
    (hstep : ∀ R (p : G.Production R), |m' R p - m R p| ≤ r * m R p)
    (hrad : 64 * (1 + a) * r ^ 2 ≤ a * (tangentMargin G γ m) ^ 2) :
    G.IsSupersolution γ m' (fun R => (1 + a) * G.shareStepPredictor γ m m' R) ∧
      G.chargedFloorModulus γ m (G.chargedLfp γ m) ≤ tangentMargin G γ m := by
  exact ShareStepExplicitRadius.isSupersolution_inflated_shareStepPredictor_of_radius hG hγ
      hm ha
    hstep hrad

/-- **E-III-19(e)′, the tangent margin** (III.19(e), "`θ = 1 − ‖J‖` in the `Γ̄`-weighted sup norm").
On a productive skeleton with a rule, at a positive charge and a share vector, the tangent margin
`θ = min_R k(R)/Γ̄(R)` lies in `(0, 1]` and equals `1 − ‖J‖_{Γ̄}`, `J` the solver Jacobian at `Γ̄`.

Reading: `θ` is `tangentMargin G γ m`; `‖A‖_{Γ̄} = max_R Σ_S |A(R,S)| Γ̄(S)/Γ̄(R)` (III.D2) is
`solvedChargeOpNorm`; `J` is `G.solverJacobian γ m`. The instance `[Nonempty V]` excludes only the
skeleton with no rule, where `tangentMargin` reads `0`. -/
theorem tangentMargin_eq_one_sub_solvedChargeOpNorm {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : Skeleton V) (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    0 < tangentMargin G γ m ∧ tangentMargin G γ m ≤ 1 ∧
      tangentMargin G γ m = 1 - solvedChargeOpNorm (G.chargedLfp γ m) (G.solverJacobian γ m) := by
  exact ShareStepExplicitRadius.iInf_solverConst_div_eq_one_sub hG hγ hm.1

/-! ### III.20 — sensitivity of the solve: the differential formula -/

/-- **E-III-20** (III.20). On positive charges × unnormalised shares `m > 0`:
`dΓ̄ = (I − J)⁻¹(∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)` with the partials of III.D15. Consequently: `Γ̄` is
nondecreasing in every charge coordinate and nonincreasing in every unnormalised-share coordinate
(unconstrained); along every direction `dm` of the unnormalised shares (in particular a share
direction, `Σ_{p∈R} dm_p = 0`), `dΓ̄` is one linear solve with the Newton matrix at `Γ̄`; the
first-order predictor `Γ̄ + dΓ̄` is the proposal of III.19(e).

Reading: `(γ, m) ↦ Γ̄_{γ,m}` is `fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2`, and `dΓ̄`
is its Fréchet derivative there (that it is C¹ and real-analytic with `I − J` invertible is I.21(c),
not restated here; the object here is the solution map, so `G.chargedLfp` and not a supplied fixed
point appears); `∂_γΦ(Γ̄)·dγ` and `∂_mΦ(Γ̄)·dm` are `G.chargeDifferential` and `G.shareDifferential`
(III.D15); `J` is the tangent map at `G.chargedLfp γ m`, i.e. `G.solverJacobian γ m`. "Nondecreasing
/ nonincreasing" is read on the map itself, over the whole domain (positive charges × unnormalised
shares), not only on the derivative. The predictor is `G.shareStepPredictor γ m m'`. Widened: the
share-direction premise `Σ_{p∈R} dm_p = 0` of the fourth clause is not read (the formula holds along
every direction `dm` of the unnormalised shares). -/
theorem fderiv_chargedLfp_eq_inv_one_sub_solverJacobian {V : Type*} [Fintype V] [DecidableEq V] (G :
    Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ dγ dm : G.ProdFun,
      fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m) (dγ, dm) =
        (1 - G.solverJacobian γ m)⁻¹ *ᵥ
          (G.chargeDifferential γ m (G.chargedLfp γ m) dγ +
            G.shareDifferential γ m (G.chargedLfp γ m) dm)) ∧
    (∀ γ' : G.ProdFun, G.IsPositiveCharge γ' → (∀ (R : V) (p : G.Production R), γ R p ≤ γ' R p) →
      ∀ R, G.chargedLfp γ m R ≤ G.chargedLfp γ' m R) ∧
    (∀ m'' : G.ProdFun, G.IsUnnormalizedShares m'' → (∀ (R : V) (p : G.Production R), m R p ≤ m'' R
        p) →
      ∀ R, G.chargedLfp γ m'' R ≤ G.chargedLfp γ m R) ∧
    (∀ dm : G.ProdFun,
      fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m) (0, dm) =
        (1 - G.solverJacobian γ m)⁻¹ *ᵥ G.shareDifferential γ m (G.chargedLfp γ m) dm) ∧
    ∀ m' : G.ProdFun, G.shareStepPredictor γ m m' = G.chargedLfp γ m +
      fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m)
        (0, fun R p => m' R p - m R p) := by
  exact ⟨fun dγ dm => SolveSensitivity.fderiv_chargedLfp_apply hG hγ hm dγ dm,
    fun γ' hγ' hle R => SolveSensitivity.chargedLfp_mono_charge hG hγ hγ' hm hle R,
    fun m'' hm'' hle R => SolveSensitivity.chargedLfp_anti_mult hG hγ hm hm'' hle R,
    SolveSensitivity.fderiv_chargedLfp_share hG hγ hm,
    fun m' => SolveSensitivity.shareStepPredictor_eq_add_fderiv hG hγ hm m'⟩

/-! ### III.21 — exact solution is not polynomial-size -/

/-- **E-III-21** (III.21, the degree claim with the witness's size). The degree over `ℚ` of
the field generated by the solved charges of an admissible grammar with rational charge and
shares is not bounded by any polynomial in the grammar's size: for every `n` there is an
admissible grammar at the unit charge with `n + 1` rules, `2n + 2` productions and rational shares
of `O(n)` bits each (`O(n²)` in all) whose solved charges generate a field of degree `2^n`.

Reading: the rules are `Fin (n + 1)`; "admissible" is `G.IsAdmissibleGrammar s G.unitCharge` at some
start `s` (the unit charge is rational); the production count is `∑_R n_R = 2n + 2`; "rational
shares of `O(n)` bits each" is read with an explicit constant: every share is `a / b` with naturals
`a`, `b` and `0 < b ≤ 2^(n+1)` (with shares summing to `n_R = 2`, `a ≤ 2b`, so both fit in
`n + 3` bits); the solved
charges are a nonnegative fixed point `Γ` of `Φ` (unique, I.10), the field they generate is
`IntermediateField.adjoin ℚ (Set.range Γ)` inside `ℝ`, its degree `Module.finrank ℚ`. "Not bounded
by any polynomial in the size" is the consequence of the family (size `O(n²)` bits, degree `2^n`)
and is not stated separately. "Certified iteration (III.10(d)) is polynomial in steps" is
III.10(d), cited, not restated. -/
theorem sqrtPrimeChainWitness_exists_degree_two_pow (n : ℕ) :
    ∃ (G : Skeleton (Fin (n + 1))) (s : Fin (n + 1)) (m : G.ProdFun)
      (Γ : Fin (n + 1) → ℝ),
      G.IsAdmissibleGrammar s G.unitCharge ∧ G.IsShareVector m ∧
      (∀ (R : Fin (n + 1)) (p : G.Production R), ∃ a b : ℕ, 0 < b ∧ b ≤ 2 ^ (n + 1) ∧
        m R p = (a : ℝ) / b) ∧
      ∑ R : Fin (n + 1), G.n R = 2 * n + 2 ∧
      G.IsNonnegFixedPoint G.unitCharge m Γ ∧
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ (Set.range Γ)) = 2 ^ n := by
  exact PricedGrammars.SqrtPrimeChainWitness.exists_degree_two_pow n

/-- **E-III-21, witness W-III.21** (III.21). `X_0 → ε | ε` at shares `(1, 1)`;
`X_i → ⟨X_i⟩⟨X_{i−1}⟩ | ⟨X_{i−1}⟩` at shares `(2 − 2/q_i, 2/q_i)`, `q_i` the `i`-th prime, at the
unit charge: the solved charges are `Γ̄(X_0) = 1` and `Γ̄(X_i) = √q_i·(1 + Γ̄(X_{i−1}))`, and they
generate over `ℚ` the field `ℚ(√q_1, …, √q_n)`, of degree `2^n`.

Reading: the skeleton is the library `SqrtPrimeChainWitness.graph n` (rule `i` is `X_i`, start
`Fin.last n`) with shares `shares n`; `q_i` is `primeLadder i` (`primeLadder 0 = 1` is no prime and
is read by no share), each step the least prime above the last (the last conjunct but two); the
solved charge at `X_i` is `chainSolvedCharge i`, a nonnegative fixed point, unique by I.10. -/
theorem witness_sqrtPrimeChain_solvedCharge (n : ℕ) :
    (SqrtPrimeChainWitness.graph n).IsAdmissibleGrammar (Fin.last n)
      (SqrtPrimeChainWitness.graph n).unitCharge ∧
    (SqrtPrimeChainWitness.graph n).IsShareVector (SqrtPrimeChainWitness.shares n) ∧
    (SqrtPrimeChainWitness.graph n).IsNonnegFixedPoint (SqrtPrimeChainWitness.graph n).unitCharge
      (SqrtPrimeChainWitness.shares n) (fun i => SqrtPrimeChainWitness.chainSolvedCharge i) ∧
    (SqrtPrimeChainWitness.chainSolvedCharge 0 = 1 ∧
      ∀ i : ℕ, SqrtPrimeChainWitness.chainSolvedCharge (i + 1) =
        √(SqrtPrimeChainWitness.primeLadder (i + 1) : ℝ) *
          (1 + SqrtPrimeChainWitness.chainSolvedCharge i)) ∧
    (SqrtPrimeChainWitness.primeLadder 0 = 1 ∧
      ∀ i : ℕ, (SqrtPrimeChainWitness.primeLadder (i + 1)).Prime ∧
        SqrtPrimeChainWitness.primeLadder i < SqrtPrimeChainWitness.primeLadder (i + 1) ∧
        ∀ p : ℕ, p.Prime → SqrtPrimeChainWitness.primeLadder i < p →
          SqrtPrimeChainWitness.primeLadder (i + 1) ≤ p) ∧
    IntermediateField.adjoin ℚ
        (Set.range fun j : Fin (n + 1) => SqrtPrimeChainWitness.chainSolvedCharge j) =
      IntermediateField.adjoin ℚ ((fun p : ℕ => √(p : ℝ)) ''
        (((Finset.Icc 1 n).image SqrtPrimeChainWitness.primeLadder : Finset ℕ) : Set ℕ)) ∧
    Module.finrank ℚ (IntermediateField.adjoin ℚ
      (Set.range fun j : Fin (n + 1) => SqrtPrimeChainWitness.chainSolvedCharge j)) = 2 ^ n := by
  exact ⟨SqrtPrimeChainWitness.graph_isAdmissibleGrammar n,
    SqrtPrimeChainWitness.shares_isShareVector n,
    SqrtPrimeChainWitness.isNonnegFixedPoint_chainSolvedCharge n, ⟨rfl, fun _ => rfl⟩,
    ⟨rfl, fun i => ⟨(SqrtPrimeChainWitness.primeLadder_succ_spec i).2,
      (SqrtPrimeChainWitness.primeLadder_succ_spec i).1,
      fun _ hp h => SqrtPrimeChainWitness.primeLadder_succ_le_of_prime i hp h⟩⟩,
    SqrtPrimeChainWitness.adjoin_range_chainSolvedCharge n,
    SqrtPrimeChainWitness.finrank_adjoin_range_chainSolvedCharge n⟩

/-- **E-III-21(b)** (III.21(b), a rational solved charge can be long). For every `n` there is an
acyclic admissible grammar with `n + 1` rules and `2n + 2` productions, at equal shares and charges
`1` and `2`, whose solved charge at its start, the top rule, is a rational number at most
`2(n + 1)` whose denominator in lowest terms is at least `3^{2^n}`.

Reading: the rules are `Fin (n + 1)`, the start (the top rule) is `Fin.last n`; "admissible" is
`G.IsAdmissibleGrammar (Fin.last n) γ`; the production count is `∑_R n_R = 2n + 2`; "charges `1`
and `2`" is every charge value being `1` or `2`; equal shares are `G.equalShares`; the solved
charge is the from-zero solve `G.chargedLfp γ G.equalShares` (on an admissible grammar at a share
vector it is the solved charge, I.10); the rational is `r : ℚ`, its denominator in lowest terms
`r.den`. -/
theorem exists_den_ge_three_pow_two_pow (n : ℕ) :
    ∃ (G : Skeleton (Fin (n + 1))) (γ : G.ProdFun) (r : ℚ),
      G.IsAcyclic ∧ G.IsAdmissibleGrammar (Fin.last n) γ ∧ ∑ R, G.n R = 2 * n + 2 ∧
      (∀ (R : Fin (n + 1)) (p : G.Production R), γ R p = 1 ∨ γ R p = 2) ∧
      G.chargedLfp γ G.equalShares (Fin.last n) = r ∧ r ≤ 2 * ((n : ℚ) + 1) ∧
      3 ^ 2 ^ n ≤ r.den := by
  exact LongDenominatorChainWitness.exists_den_ge_three_pow_two_pow n

open LongDenominatorChainWitness in
/-- **E-III-21(b), witness W-III.21(b)** (III.21(b)). `X_0 → ε | ε` and
`X_i → ⟨X_{i−1}⟩ | ⟨X_{i−1}⟩` (`1 ≤ i ≤ n`), each pair charged `(1, 2)`, equal shares:
`Γ̄(X_i)` is the harmonic mean of `1 + Γ̄(X_{i−1})` and `2 + Γ̄(X_{i−1})`; each value has an odd
denominator in lowest terms, and one step takes a denominator in lowest terms to at least three
times its square.

Reading: the skeleton is the library `LongDenominatorChainWitness.graph n` (rule `i` is `X_i`,
start `Fin.last n`) with charge `charge n` (the pair `(1, 2)` at every rule), acyclic and
admissible; the solved charge at `X_i` is `chainValue (i + 1)`, where `chainValue` iterates
`meanStep y = 2(1 + y)(2 + y)/(3 + 2y)` from `chainValue 0 = 0`. The harmonic mean of `a` and `b`
is `2 / (a⁻¹ + b⁻¹)`; `X_i` for `1 ≤ i ≤ n` is the rule `j.succ` for `j : Fin n`, and `X_{i−1}`
is `j.castSucc`.

Widened: the step on denominators is stated for every `y ≥ 0` with odd
denominator, not only along the chain. -/
theorem witness_longDenominatorChain_chargedLfp_eq_chainValue (n : ℕ) :
    (graph n).IsAcyclic ∧ (graph n).IsAdmissibleGrammar (Fin.last n) (charge n) ∧
    (∀ i : Fin (n + 1), (graph n).chargedLfp (charge n) (graph n).equalShares i =
      ((chainValue ((i : ℕ) + 1) : ℚ) : ℝ)) ∧
    (∀ j : Fin n, (graph n).chargedLfp (charge n) (graph n).equalShares j.succ =
      2 / ((1 + (graph n).chargedLfp (charge n) (graph n).equalShares j.castSucc)⁻¹ +
        (2 + (graph n).chargedLfp (charge n) (graph n).equalShares j.castSucc)⁻¹)) ∧
    (∀ y : ℚ, 0 ≤ y → Odd y.den → Odd (meanStep y).den ∧ 3 * y.den ^ 2 ≤ (meanStep y).den) ∧
    ∀ k : ℕ, Odd (chainValue k).den := by
  exact ⟨graph_isAcyclic n, graph_isAdmissibleGrammar n, chargedLfp_eq_chainValue n,
    chargedLfp_succ_eq_harmonicMean n,
    fun _ hy hodd => odd_den_meanStep_and_le hy hodd, odd_den_chainValue⟩

open SquareRootsGrammarWitness in
/-- **E-III-21(c)** (III.21(c), first sentence: comparing a solved charge is comparing sums of
square roots). For integers `d_1, …, d_n ≥ 2` there is an admissible grammar at the unit charge
whose solved charge at its start is `1 + Σ_i √d_i`, so that `Γ̄(S) ≤ 1 + k` holds exactly when
`Σ_i √d_i ≤ k`.

Reading: the grammar is the library's W-III.21(c) grammar `SquareRootsGrammarWitness.graph n`
(rule `0` is `S`, rule `i ≥ 1` is `A_i`) at the share vector `shares n d`, which gives the
existence the sentence asserts; `d : ℕ → ℕ` with `2 ≤ d i` for every `i` (only `d 1, …, d n` are
read, so any `d_1, …, d_n ≥ 2` are carried by extending them by `2`); `Σ_i √d_i` is the sum over
`j : Fin (n + 1)` with the term at `j = 0` zero; the solved charge is the from-zero solve
`chargedLfp` (the solved charge on an admissible grammar at a share vector, I.10); `k` is real. -/
theorem witness_squareRootsGrammar_chargedLfp_start_le_iff (n : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i) :
    (graph n).IsAdmissibleGrammar 0 (graph n).unitCharge ∧
    (graph n).IsShareVector (shares n d) ∧
    (graph n).chargedLfp (graph n).unitCharge (shares n d) 0 =
      1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) ∧
    ∀ k : ℝ, (graph n).chargedLfp (graph n).unitCharge (shares n d) 0 ≤ 1 + k ↔
      (∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) ≤ k := by
  exact ⟨graph_isAdmissibleGrammar hd, shares_isShareVector hd, chargedLfp_start hd,
    chargedLfp_start_le_iff hd⟩

open SquareRootsOutputWitness in
/-- **E-III-21(c)** (III.21(c), the output probability and its comparison). With one rule more
above it, an output probability is `(2 + Σ_i √d_i)/(3 + Σ_i √d_i)`, and one such probability is
at most another exactly when its sum is at most the other's.

Reading: the grammar is the library's `SquareRootsOutputWitness.graph n` on `Option (Fin (n + 1))`:
the rule `none` is `T → ⟨S⟩ | b`, start of the grammar, above the rules `some i` of the square-roots
grammar, at the share vector `shares n d`, unit charge, admissible; the probability is the pricing
output of `b` (production `false`) at `T`, at the from-zero solve (the solved charge, I.10).
"Another" is the same construction at any `n'`, `d'` with `2 ≤ d' i`. Sums of square roots are read
as in `witness_squareRootsGrammar_chargedLfp_start_le_iff`. -/
theorem witness_squareRootsOutput_pricingOutput_stop_le_iff (n : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i) :
    (graph n).IsAdmissibleGrammar none (graph n).unitCharge ∧
    (graph n).IsShareVector (shares n d) ∧
    (graph n).pricingOutput (graph n).unitCharge (shares n d)
        ((graph n).chargedLfp (graph n).unitCharge (shares n d)) none
        (show (graph n).Production none from false) =
      (2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) /
        (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) ∧
    ∀ (n' : ℕ) (d' : ℕ → ℕ), (∀ i, 2 ≤ d' i) →
      ((graph n).pricingOutput (graph n).unitCharge (shares n d)
          ((graph n).chargedLfp (graph n).unitCharge (shares n d)) none
          (show (graph n).Production none from false) ≤
        (graph n').pricingOutput (graph n').unitCharge (shares n' d')
          ((graph n').chargedLfp (graph n').unitCharge (shares n' d')) none
          (show (graph n').Production none from false) ↔
        ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) ≤
          ∑ j : Fin (n' + 1), (if (j : ℕ) = 0 then 0 else √(d' j : ℝ))) := by
  exact ⟨graph_isAdmissibleGrammar hd, shares_isShareVector hd, pricingOutput_stop hd,
    fun _ _ hd' => pricingOutput_stop_le_iff hd hd'⟩

open SquareRootsEqualSharesWitness in
/-- **E-III-21(c)** (III.21(c), equal shares and rational charges). At equal shares and rational
charges the solved charge at the start is a rational number plus `Σ_i 2t_i √d_i`, and it is at
most that rational plus `k` exactly when `Σ_i 2t_i √d_i ≤ k`, for positive rationals `t_i` with
`1 < d_i t_i² < 9`, which exist for every positive rational `d_i`.

Reading: the grammar is the library's `SquareRootsEqualSharesWitness.graph n` (rule `0` is `S`,
rule `i ≥ 1` is `A_i → ⟨A_i⟩⟨A_i⟩ | a`) at `G.equalShares` and the charge `charge n d t` (`1` at
`S`, `9 − d_i t_i²` on the loop and `d_i t_i² − 1` on the exit of `A_i`), admissible, with
rational values (the first conjunct); `d t : ℕ → ℚ` carry the window `0 < t_i`,
`1 < d_i t_i² < 9` at every index (only `1, …, n` are read); the rational is
`1 + Σ_i (d_i t_i² − 3)`; sums over `j : Fin (n + 1)` have a zero term at `j = 0`; the solved
charge is the from-zero solve `chargedLfp` (I.10); `k` is real. The last clause is stated for
every positive rational `d`. -/
theorem witness_squareRootsEqualShares_chargedLfp_start_le_iff (n : ℕ) (d t : ℕ → ℚ)
    (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (∀ R (p : (graph n).Production R), ∃ q : ℚ, charge n d t R p = q) ∧
    (graph n).IsAdmissibleGrammar 0 (charge n d t) ∧
    (graph n).chargedLfp (charge n d t) (graph n).equalShares 0 =
      (((1 + ∑ j : Fin (n + 1), if (j : ℕ) = 0 then 0 else d j * t j ^ 2 - 3 : ℚ)) : ℝ) +
        ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else 2 * (t j : ℝ) * √(d j : ℝ)) ∧
    (∀ k : ℝ, (graph n).chargedLfp (charge n d t) (graph n).equalShares 0 ≤
        (((1 + ∑ j : Fin (n + 1), if (j : ℕ) = 0 then 0 else d j * t j ^ 2 - 3 : ℚ)) : ℝ) + k ↔
      (∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else 2 * (t j : ℝ) * √(d j : ℝ))) ≤ k) ∧
    ∀ e : ℚ, 0 < e → ∃ s : ℚ, 0 < s ∧ 1 < e * s ^ 2 ∧ e * s ^ 2 < 9 := by
  exact ⟨charge_rat n d t, graph_isAdmissibleGrammar hdt, chargedLfp_start hdt,
    chargedLfp_start_le_iff hdt, fun _ he => exists_rat_window he⟩

open SquareRootsGrammarWitness in
/-- **E-III-21(c), witness W-III.21(c)** (unequal shares and the rule above).
`S → ⟨A_1⟩…⟨A_n⟩ | ⟨A_1⟩…⟨A_n⟩` at shares `(1, 1)` and `A_i → ⟨A_i⟩ | a` at
`(2 − 2/d_i, 2/d_i)`, unit charge: `Γ̄(A_i) = √d_i`, the exit's output probability `1/√d_i`,
`Γ̄(S) = 1 + σ` with `σ := Σ_i √d_i`; above it `T → ⟨S⟩ | b` at `(1, 1)`:
`Γ̄(T) = 2(2 + σ)/(3 + σ)`, `P(b|T) = (2 + σ)/(3 + σ)`.

Reading: the grammars, shares, `d` and `σ` are as in
`witness_squareRootsGrammar_chargedLfp_start_le_iff` and
`witness_squareRootsOutput_pricingOutput_stop_le_iff` (admissibility and the share vectors are
stated there); production `false` of `A_i` is the exit `a`, of `T` (rule `none` of
`SquareRootsOutputWitness.graph n`) is `b`; solved charges are the from-zero solve `chargedLfp`
(I.10). -/
theorem witness_squareRoots_unequalShares_values (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i, 2 ≤ d i) :
    (∀ i : Fin (n + 1), (i : ℕ) ≠ 0 →
      (graph n).chargedLfp (graph n).unitCharge (shares n d) i = √(d i : ℝ) ∧
      (graph n).pricingOutput (graph n).unitCharge (shares n d)
          ((graph n).chargedLfp (graph n).unitCharge (shares n d)) i
          (show (graph n).Production i from false) = 1 / √(d i : ℝ)) ∧
    (graph n).chargedLfp (graph n).unitCharge (shares n d) 0 =
      1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) ∧
    (SquareRootsOutputWitness.graph n).chargedLfp (SquareRootsOutputWitness.graph n).unitCharge
        (SquareRootsOutputWitness.shares n d) none =
      2 * (2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) /
        (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) ∧
    (SquareRootsOutputWitness.graph n).pricingOutput
        (SquareRootsOutputWitness.graph n).unitCharge (SquareRootsOutputWitness.shares n d)
        ((SquareRootsOutputWitness.graph n).chargedLfp
          (SquareRootsOutputWitness.graph n).unitCharge (SquareRootsOutputWitness.shares n d))
        none (show (SquareRootsOutputWitness.graph n).Production none from false) =
      (2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) /
        (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) := by
  exact ⟨fun i hi => ⟨chargedLfp_succ hd i hi, pricingOutput_exit hd i hi⟩,
    chargedLfp_start hd, SquareRootsOutputWitness.chargedLfp_start hd,
    SquareRootsOutputWitness.pricingOutput_stop hd⟩

open SquareRootsEqualSharesWitness BranchingDivergence in
/-- **E-III-21(c), witness W-III.21(c)** (equal shares, and the one rule `A → ⟨A⟩⟨A⟩ | a`). At
equal shares, `A_i → ⟨A_i⟩⟨A_i⟩ | a` with the loop charged `9 − d_i t_i²` and the exit
`d_i t_i² − 1`, `S` charged `1`: `Γ̄(A_i) = (d_i t_i² − 3) + 2t_i √d_i` and
`Γ̄(S) = 1 + Σ_i (d_i t_i² − 3) + Σ_i 2t_i √d_i`. On the one rule `A → ⟨A⟩⟨A⟩ | a`, at every
positive charge (`γ_l` on the loop, `γ_a` on the exit) and positive shares `(m_l, m_a)`,
`Γ̄(A) = (−B + √(B² + 16 m_a γ_a γ_l))/(4 m_a)` with `B := m_a γ_l + m_l γ_a − 4γ_a`; at equal
shares `((3γ_a − γ_l) + √(γ_l² + 10γ_a γ_l + 9γ_a²))/4`.

Reading: the grammar, `d`, `t` and the window are as in
`witness_squareRootsEqualShares_chargedLfp_start_le_iff`; the one rule is the library
`BranchingDivergence.treeSkeleton` (rule `()`, production `true` the loop `⟨A⟩⟨A⟩`, `false` the exit
`a`), so `γ_a = γ () false`, `γ_l = γ () true`, `m_a = m () false`, `m_l = m () true`; "positive
shares" is `IsUnnormalizedShares`; solved charges are the from-zero solve `chargedLfp` (I.10). -/
theorem witness_squareRootsEqualShares_values (n : ℕ) (d t : ℕ → ℚ)
    (hdt : ∀ i, 0 < t i ∧ 1 < d i * t i ^ 2 ∧ d i * t i ^ 2 < 9) :
    (∀ i : Fin (n + 1), (i : ℕ) ≠ 0 →
      (graph n).chargedLfp (charge n d t) (graph n).equalShares i =
        ((d i * t i ^ 2 - 3 : ℚ) : ℝ) + 2 * (t i : ℝ) * √(d i : ℝ)) ∧
    (graph n).chargedLfp (charge n d t) (graph n).equalShares 0 =
      (((1 + ∑ j : Fin (n + 1), if (j : ℕ) = 0 then 0 else d j * t j ^ 2 - 3 : ℚ)) : ℝ) +
        ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else 2 * (t j : ℝ) * √(d j : ℝ)) ∧
    (∀ γ m : treeSkeleton.ProdFun, treeSkeleton.IsPositiveCharge γ →
      treeSkeleton.IsUnnormalizedShares m →
      treeSkeleton.chargedLfp γ m () =
        (-(m () false * γ () true + m () true * γ () false - 4 * γ () false) +
          √((m () false * γ () true + m () true * γ () false - 4 * γ () false) ^ 2 +
            16 * m () false * γ () false * γ () true)) / (4 * m () false)) ∧
    ∀ γ : treeSkeleton.ProdFun, treeSkeleton.IsPositiveCharge γ →
      treeSkeleton.chargedLfp γ treeSkeleton.equalShares () =
        (3 * γ () false - γ () true +
          √(γ () true ^ 2 + 10 * γ () false * γ () true + 9 * γ () false ^ 2)) / 4 := by
  exact ⟨fun i hi => chargedLfp_succ hdt i hi, chargedLfp_start hdt,
    fun _ _ hγ hm => chargedLfp_treeSkeleton_eq_closedForm hγ hm,
    fun _ hγ => chargedLfp_treeSkeleton_equalShares hγ⟩

open SquareRootsGrammarWitness IntermediateField in
/-- **E-III-21(c), witness W-III.21(c)** (the degree of the start value). For distinct `d_i` the
start value `1 + σ` alone generates over `ℚ` the field of all the solved charges, of degree `2^n`
when the `d_i` are primes (III.M1): on these `n + 1` rules the minimal polynomial of the start
value has degree `2^n`.

Reading: the grammar and shares are as in `witness_squareRootsGrammar_chargedLfp_start_le_iff`;
"distinct `d_i`" is `d` injective on `{1, …, n}`; "the `d_i` are primes" is `(d i).Prime` at the
indices `1, …, n`, and the first clause alone assumes `2 ≤ d i`, at the same indices; the field of
all the solved charges is `IntermediateField.adjoin ℚ` of the range of the solve, `ℚ⟮x⟯` the field
generated by `x`; the degree is `Module.finrank ℚ` and that of the minimal polynomial
`natDegree`. -/
theorem witness_squareRootsGrammar_chargedLfp_start_degree (n : ℕ) (d : ℕ → ℕ)
    (hinj : Set.InjOn d (Finset.Icc 1 n : Set ℕ)) :
    ((∀ i ∈ Finset.Icc 1 n, 2 ≤ d i) →
      ℚ⟮(graph n).chargedLfp (graph n).unitCharge (shares n d) 0⟯ =
      IntermediateField.adjoin ℚ (Set.range ((graph n).chargedLfp (graph n).unitCharge
        (shares n d)))) ∧
    ((∀ i ∈ Finset.Icc 1 n, (d i).Prime) →
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range ((graph n).chargedLfp
        (graph n).unitCharge (shares n d)))) = 2 ^ n ∧
      (minpoly ℚ ((graph n).chargedLfp (graph n).unitCharge (shares n d) 0)).natDegree =
        2 ^ n) := by
  exact ⟨fun hd => adjoin_simple_chargedLfp_start_eq hd hinj, fun hp =>
    ⟨finrank_adjoin_range_chargedLfp hp hinj, natDegree_minpoly_chargedLfp_start hp hinj⟩⟩

/-- **E-III-21(d)(i)** (III.21(d)(i), algebraic at algebraic data). Let `𝕂` be a commutative ring
with a ring map to `ℝ` (`ℚ` is the first case), and let the charge be positive with values in the
image of `𝕂`. On a productive skeleton at unnormalised shares with values in the image of `𝕂`, the
solved charge at every rule and every probability of the pricing output are algebraic over `𝕂`; at a
share vector, so is the expected charge of the pricing output at every rule.

Reading: `𝕂` is `K` with `[CommRing K] [Algebra K ℝ]`; "values in the image of `𝕂`" is membership
in `Set.range (algebraMap K ℝ)` at every production; the solved charge is the from-zero solve
`G.chargedLfp γ m` (finite and the unique nonnegative fixed point here, I.10); the pricing output
is `G.chart γ m` (the pricing output at that solve); the expected charge is
`G.expectedCharge γ (G.chart γ m)`. The case `𝕂 = ℚ` is the rational one (the library's `_of_rat`
forms state it with `∃ q : ℚ`). -/
theorem isAlgebraic_chargedLfp_chart_of_mem_range {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [CommRing K] [Algebra K ℝ] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγK : ∀ (R : V) (p : G.Production R), γ R p ∈ Set.range (algebraMap K ℝ))
    (hmK : ∀ (R : V) (p : G.Production R), m R p ∈ Set.range (algebraMap K ℝ))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ R : V, IsAlgebraic K (G.chargedLfp γ m R)) ∧
    (∀ (R : V) (p : G.Production R), IsAlgebraic K (G.chart γ m R p)) ∧
    (G.IsShareVector m → ∀ R : V, IsAlgebraic K (G.expectedCharge γ (G.chart γ m) R)) := by
  exact ⟨isAlgebraic_chargedLfp_of_mem_range hG hγK hmK hγ hm,
    isAlgebraic_chart_of_mem_range hG hγK hmK hγ hm,
    fun hsv => isAlgebraic_expectedCharge_chart_of_mem_range hG hγK hmK hγ hsv⟩

/-- **E-III-21(d)(ii)** (III.21(d)(ii), at a closed share vector). At a closed share vector with
values in the image of `𝕂`, zeros allowed, with support `A` and nothing asked of `G_A`: at every
rule productive in `G_A` the least fixed point is finite (I.24(d)) and algebraic over `𝕂`. When
`G_A` is productive, every probability of the pricing output and its expected charge at every rule
(the solved charge, I.24(e)) are algebraic over `𝕂`.

Reading: `𝕂`, the image, the skeleton and the positive charge are as in (i); the closed
share vector is `hm : G.IsClosedShare m`; `G_A` is `G.maskSub hm.support` (the support of a
closed share, a kept set); "productive in
`G_A`" is `(G.maskSub hm.support).IsProductive R`, "`G_A` productive" its `Productive`; the
least fixed point is the from-zero solve `G.chargedLfp γ m`, the pricing output `G.chart γ m`, its
expected charge `G.expectedCharge γ (G.chart γ m)`. Finiteness is I.24(d), cited, not restated
(the solve here is real-valued). -/
theorem isAlgebraic_chargedLfp_chart_of_isClosedShare_of_mem_range {V : Type*} [Fintype V]
    [DecidableEq V] {K : Type*} [CommRing K] [Algebra K ℝ] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγK : ∀ (R : V) (p : G.Production R), γ R p ∈ Set.range (algebraMap K ℝ))
    (hmK : ∀ (R : V) (p : G.Production R), m R p ∈ Set.range (algebraMap K ℝ))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) :
    (∀ R : V, (G.maskSub hm.support).IsProductive R →
      IsAlgebraic K (G.chargedLfp γ m R)) ∧
    ((G.maskSub hm.support).Productive →
      (∀ (R : V) (p : G.Production R), IsAlgebraic K (G.chart γ m R p)) ∧
      ∀ R : V, IsAlgebraic K (G.expectedCharge γ (G.chart γ m) R)) := by
  exact ⟨fun _ hR =>
      isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_mem_range hγK hmK hγ hm
        hR,
    fun hA => ⟨isAlgebraic_chart_of_isClosedShare_of_mem_range hγK hmK hγ hm hA,
      isAlgebraic_expectedCharge_chart_of_isClosedShare_of_mem_range hγK hmK hγ hm hA⟩⟩

/-- **E-III-21(d)(iii)** (III.21(d)(iii), algebraic data in, algebraic out: (i)). Let `𝔽` be a
field with a ring map to `ℝ`. At a charge and shares with values algebraic over `𝔽`, (i) holds
with "algebraic over `𝔽`": on a productive skeleton at a positive charge and
unnormalised shares, the solved charge at every rule and every probability of the pricing output
are algebraic over `𝔽`; at a share vector, so is the expected charge of the pricing output.

Reading: `𝔽` is `F` with `[Field F] [Algebra F ℝ]`; values algebraic over `𝔽` is `IsAlgebraic F`
at every production; the objects are read as in (i). -/
theorem isAlgebraic_chargedLfp_chart_of_isAlgebraic {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [Field F] [Algebra F ℝ] (G : Skeleton V) (hG : G.Productive)
    (γ m : G.ProdFun) (hγF : ∀ (R : V) (p : G.Production R), IsAlgebraic F (γ R p))
    (hmF : ∀ (R : V) (p : G.Production R), IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ R : V, IsAlgebraic F (G.chargedLfp γ m R)) ∧
    (∀ (R : V) (p : G.Production R), IsAlgebraic F (G.chart γ m R p)) ∧
    (G.IsShareVector m → ∀ R : V, IsAlgebraic F (G.expectedCharge γ (G.chart γ m) R)) := by
  exact ⟨isAlgebraic_chargedLfp_of_isAlgebraic hG hγF hmF hγ hm,
    isAlgebraic_chart_of_isAlgebraic hG hγF hmF hγ hm,
    fun hsv => isAlgebraic_expectedCharge_chart_of_isAlgebraic hG hγF hmF hγ hsv⟩

/-- **E-III-21(d)(iii)** (III.21(d)(iii), algebraic data in, algebraic out: (ii)). At a charge
and shares with values algebraic over a field `𝔽` with a ring map to `ℝ`, (ii) holds with
"algebraic over `𝔽`": at a closed share vector the least fixed point at every rule productive in
`G_A` is algebraic over `𝔽`, nothing asked of `G_A`; when `G_A` is productive, every probability of
the pricing output and its expected charge at every rule are algebraic over `𝔽`.

Reading: `𝔽` as in `isAlgebraic_chargedLfp_chart_of_isAlgebraic`; the closed share vector, `G_A` and
the objects as in (ii). -/
theorem isAlgebraic_chargedLfp_chart_of_isClosedShare_of_isAlgebraic {V : Type*} [Fintype V]
    [DecidableEq V] {F : Type*} [Field F] [Algebra F ℝ] (G : Skeleton V)
    (γ m : G.ProdFun) (hγF : ∀ (R : V) (p : G.Production R), IsAlgebraic F (γ R p))
    (hmF : ∀ (R : V) (p : G.Production R), IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) :
    (∀ R : V, (G.maskSub hm.support).IsProductive R →
      IsAlgebraic F (G.chargedLfp γ m R)) ∧
    ((G.maskSub hm.support).Productive →
      (∀ (R : V) (p : G.Production R), IsAlgebraic F (G.chart γ m R p)) ∧
      ∀ R : V, IsAlgebraic F (G.expectedCharge γ (G.chart γ m) R)) := by
  exact ⟨fun _ hR =>
      isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_isAlgebraic hγF hmF hγ hm
        hR,
    fun hA => ⟨isAlgebraic_chart_of_isClosedShare_of_isAlgebraic hγF hmF hγ hm hA,
      isAlgebraic_expectedCharge_chart_of_isClosedShare_of_isAlgebraic hγF hmF hγ hm hA⟩⟩

/-- **E-III-21(e), the degree is bounded in the size of the grammar** (III.21(e)). Let `𝔽` be a
field with a ring map to `ℝ`, and let the charge be positive and the shares unnormalised, both
with values in the image of `𝔽`, on a productive skeleton. The solved charges of all rules generate
over `𝔽` a field of degree at most `(1 + Σ_R n_R)^|V|`; every solved charge and every probability
of the pricing output has a minimal polynomial of degree at most that.

Reading: `𝔽` is `K` with `[Field K] [Algebra K ℝ]`; the field generated is
`IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))`; `n_R` is `G.n R`. -/
theorem finrank_adjoin_chargedLfp_le {V : Type*} [Fintype V] {K : Type*} [Field K] [Algebra K ℝ]
    (G : Skeleton V) (hG : G.Productive) (γ m : G.ProdFun)
    (hγK : ∀ (R : V) (p : G.Production R), γ R p ∈ Set.range (algebraMap K ℝ))
    (hmK : ∀ (R : V) (p : G.Production R), m R p ∈ Set.range (algebraMap K ℝ))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (FiniteDimensional K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ∧
      Module.finrank K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ≤
        (1 + ∑ R, G.n R) ^ Fintype.card V) ∧
    (∀ R : V, (minpoly K (G.chargedLfp γ m R)).natDegree ≤ (1 + ∑ R, G.n R) ^ Fintype.card V) ∧
    ∀ (R : V) (p : G.Production R),
      (minpoly K (G.chart γ m R p)).natDegree ≤ (1 + ∑ R, G.n R) ^ Fintype.card V := by
  exact ⟨Skeleton.finrank_adjoin_chargedLfp_le hG hγK hmK hγ hm,
    natDegree_minpoly_chargedLfp_le hG hγK hmK hγ hm,
    natDegree_minpoly_chart_le hG hγK hmK hγ hm⟩

/-- **E-III-21(e), at a closed share vector** (III.21(e)). At a closed share vector with values in
the image of `𝔽`, zeros allowed, with support `A`: every rule productive in `G_A` has a least fixed
point of degree at most `(1 + Σ_R n_R)^|V|` over `𝔽`, nothing asked of `G_A`. When `G_A` is
productive, the least fixed points of all rules generate a field of degree at most that.

Reading: the degree at one rule is that of `minpoly`, zero at a number that is not algebraic; that
it is algebraic is `isAlgebraic_chargedLfp_chart_of_isClosedShare_of_isAlgebraic`. The rest as in
`finrank_adjoin_chargedLfp_le`; `G_A` is `G.maskSub hm.support`. -/
theorem finrank_adjoin_chargedLfp_le_of_isClosedShare {V : Type*} [Fintype V] {K : Type*} [Field K]
    [Algebra K ℝ] (G : Skeleton V) (γ m : G.ProdFun)
    (hγK : ∀ (R : V) (p : G.Production R), γ R p ∈ Set.range (algebraMap K ℝ))
    (hmK : ∀ (R : V) (p : G.Production R), m R p ∈ Set.range (algebraMap K ℝ))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) :
    (∀ R : V, (G.maskSub hm.support).IsProductive R →
      (minpoly K (G.chargedLfp γ m R)).natDegree ≤ (1 + ∑ R, G.n R) ^ Fintype.card V) ∧
    ((G.maskSub hm.support).Productive →
      FiniteDimensional K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ∧
      Module.finrank K (IntermediateField.adjoin K (Set.range (G.chargedLfp γ m))) ≤
        (1 + ∑ R, G.n R) ^ Fintype.card V) := by
  exact ⟨fun _ hR => natDegree_minpoly_chargedLfp_le_of_isClosedShare_of_isProductive hγK hmK hγ
      hm hR,
    Skeleton.finrank_adjoin_chargedLfp_le_of_isClosedShare hγK hmK hγ hm⟩

/-! ### III.22 — computing the pressure objects -/

/-- **E-III-22(c)** (III.22(c), certified computation). From a certified bracket
`y ≤ Γ̄ ≤ x`, let `M̲_β ≤ M_β ≤ M̄_β` be built entrywise from III.7(vi)'s enclosures of `P` raised
to `β ≥ 0`. On the path class, `ln ρ(M̲_β) ≤ 𝒫(β) ≤ ln ρ(M̄_β)`, and the enclosure shrinks to
`𝒫(β)` as `x − y → 0`; in particular `r` is enclosed. On an irreducible branching reach,
`−ln ρ(M̲_1)` is a certified strict upper bound on `r`, not an enclosure.

Reading: `M̲_β` and `M̄_β` are `G.poweredMatrix (G.bracketLower γ m y x) β` and
`G.poweredMatrix (G.bracketUpper γ m y x) β` (the enclosures of III.7(vi) raised to `β`, which is
what "built entrywise" means); the path class is `Condensation.IsPathClassFrom G s`; `r` is
`G.sizeDecayRate Q s` (an `EReal`) and `r = −𝒫(1)`; "shrinks to `𝒫(β)`" is stated along any
sequence of brackets whose width tends to `0`; "an irreducible branching reach" is II.26(b)'s
hypothesis — `M` irreducible and some production carrying at least two references. "Each end
certified by Collatz–Wielandt vectors" is the route, not a further claim. The clause reads
`ln 0 = −∞`, so the ends are stated in `EReal` through `ENNReal.log` (`log 0 = ⊥`) of the radius,
against the extended pressure `G.pressure Q s β` (`𝒫`, `⊥` when no cyclic component is reachable)
and `r`: no guard is needed, and `y = 0` or an acyclic reach give the clause's `±∞` ends. -/
theorem certifiedPressure_enclosure {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (x y : V → ℝ) (hy : IsTrialState y)
    (hyΓ : ∀ R, y R ≤ Γ R) (hΓx : ∀ R, Γ R ≤ x R) :
    (∀ β : ℝ, 0 ≤ β → ∀ R S : V,
      G.poweredMatrix (G.bracketLower γ m y x) β R S ≤
          G.poweredMatrix (G.pricingOutput γ m Γ) β R S ∧
        G.poweredMatrix (G.pricingOutput γ m Γ) β R S ≤
          G.poweredMatrix (G.bracketUpper γ m y x) β R S) ∧
    (Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
      ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x) β)))
          ≤
          G.pressure (G.pricingOutput γ m Γ) s β ∧
        G.pressure (G.pricingOutput γ m Γ) s β ≤
          ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketUpper γ m y x)
              β)))) ∧
    (Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
      ∀ yk xk : ℕ → V → ℝ, (∀ k, IsTrialState (yk k)) → (∀ (k : ℕ) (R : V), yk k R ≤ Γ R) →
        (∀ (k : ℕ) (R : V), Γ R ≤ xk k R) →
        Tendsto (fun k => fun R => xk k R - yk k R) atTop (𝓝 0) →
        Tendsto (fun k => ENNReal.log (ENNReal.ofReal (Matrix.realRadius
            (G.poweredMatrix (G.bracketLower γ m (yk k) (xk k)) β)))) atTop
            (𝓝 (G.pressure (G.pricingOutput γ m Γ) s β)) ∧
          Tendsto (fun k => ENNReal.log (ENNReal.ofReal (Matrix.realRadius
            (G.poweredMatrix (G.bracketUpper γ m (yk k) (xk k)) β)))) atTop
            (𝓝 (G.pressure (G.pricingOutput γ m Γ) s β))) ∧
    (Condensation.IsPathClassFrom G s →
      -ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketUpper γ m y x) 1)))
          ≤
          G.sizeDecayRate (G.pricingOutput γ m Γ) s ∧
        G.sizeDecayRate (G.pricingOutput γ m Γ) s ≤
          -ENNReal.log (ENNReal.ofReal (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x)
              1)))) ∧
    ((G.meanMat γ m Γ).IsIrreducible →
      (∃ (R : V) (p : G.Production R), 2 ≤ ∑ S : V, G.mult R p S) →
      G.sizeDecayRate (G.pricingOutput γ m Γ) s <
        -ENNReal.log (ENNReal.ofReal
          (Matrix.realRadius (G.poweredMatrix (G.bracketLower γ m y x) 1)))) := by
  exact Skeleton.certifiedPressure_enclosure G s γ m hadm hm Γ hΓ x y hy hyΓ hΓx

/-- **E-III-22(b)** (III.22(b), the dressed reading, on every reach). With
`a(p) = P(p|R)^β` and a variable `z > 0` of the census series, the dressed matrix `D(z)` is the
Jacobian of the powered census system at `z` (II.26) at its least solution; its radius is the
largest of its component blocks' radii, and `e^{−𝒫(β)}` is the least upper bound of the `z` at which
that solution is finite and `ρ(D(z)) < 1` (at `z = 1` it is similar to the mean matrix of the escort
rows of II.38, by the diagonal of the solution).

Reading: `P` is the pricing output `G.pricingOutput γ m Γ` at the fixed point `Γ` (as in
E-III-22(c)); the orders are `β ≥ 0` (II.D8's range, as in E-II-38); the powered census
system at `z` is the library `G.tiltOp a z` (`Z(R) = Σ_p a(p)·z·Π_S Z(S)^{c_p(S)}`, `z` counting
every production, the grading of `𝒫`), its least solution the Kleene limit `G.tiltStar a z`, and
`D(z)` is `Skeleton.tiltJacobian G a z (G.tiltStar a z)`, the system's Jacobian there.
"The solution is finite" is the existence of a finite nonnegative post-fixed point
`T_z(Z) ≤ Z`, which bounds the Kleene iterates (`tiltStar` is a real supremum, junk where they are
unbounded). The component blocks are `blockOn` of the strongly connected classes
`Matrix.sccClass` of `D(z)`; radii are `spectralRadius ℂ` in `ℝ≥0∞`. "On every reach": `𝒫` is the
extended pressure `G.pressure P s β` in `EReal` and `e^{−𝒫}` is `EReal.exp` in `ℝ≥0∞`, so an acyclic
reach (`𝒫 = −∞`) gives `+∞`, the set being unbounded; the least upper bound is taken of the image
of the set under `ENNReal.ofReal`. The rules are read on the reach of `s`, which under admissibility
(preconditioning) is every rule. The similarity at `z = 1` is stated entrywise,
`D(1)(R,S)·Y(S) = Y(R)·M_esc(R,S)` with `Y = Y_β` (real readings of `G.poweredSum P β`) and `M_esc`
the escort's mean matrix `G.meanMatrix (escortRows G P β)`, where `Y_β(s)` is finite, the escort's
domain. -/
theorem exp_neg_pressure_isLUB_tiltJacobian {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (Γ : V → ℝ) (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ β : ℝ, 0 ≤ β →
      let a : G.ProdFun := fun R p => G.pricingOutput γ m Γ R p ^ β
      let D : ℝ → Matrix V V ℝ := fun z => Skeleton.tiltJacobian G a z (G.tiltStar a z)
      (∀ z : ℝ, 0 < z → spectralRadius ℂ ((D z).map Complex.ofReal) =
        ⨆ x : V, spectralRadius ℂ (((D z).blockOn ((D z).sccClass x)).map Complex.ofReal)) ∧
      IsLUB (ENNReal.ofReal '' {z : ℝ | 0 < z ∧
          (∃ Z : V → ℝ, (∀ S, 0 ≤ Z S) ∧ ∀ R, G.tiltOp a z Z R ≤ Z R) ∧
          spectralRadius ℂ ((D z).map Complex.ofReal) < 1})
        (EReal.exp (-G.pressure (G.pricingOutput γ m Γ) s β)) ∧
      (G.poweredSum (G.pricingOutput γ m Γ) β s ≠ ⊤ → ∀ R S : V,
        D 1 R S * (G.poweredSum (G.pricingOutput γ m Γ) β S).toReal =
          (G.poweredSum (G.pricingOutput γ m Γ) β R).toReal *
            G.meanMatrix (escortRows G (G.pricingOutput γ m Γ) β) R S) := by
  exact fun β hβ => ⟨Skeleton.spectralRadius_tiltJacobian_eq_iSup_sccClass hadm hm hΓ β,
      Skeleton.isLUB_exp_neg_pressure_tiltJacobian hadm hm hΓ β hβ,
      Skeleton.tiltJacobian_mul_poweredSum_eq_escort hadm hm hΓ β hβ⟩

/-- **E-III-22(b), witness W-III.22(b)** (III.22(b): branching, reducible, the gap
`𝒫(β) − ln ρ(M_β)` takes both signs). The skeleton `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε` at the output
`(4/5, 1/5; 1/2, 1/2)` has gap `≈ +0.151` at `β = 1` and `≈ −0.162` at `β = 2`; at equal shares the
gap is positive at every `β ≥ 0`.

Reading: the skeleton is the library `CensusGapPositive.branch2` (rule `0` = `A`, `1` = `B`;
production `branch2E R 0` the recursive one, `branch2E R 1` the `ε`), start `A`, unit charge; it is
admissible, branching (a production with two references) and reducible (`¬ IsIrreducible` of the
mean matrix). "At the output" is a priced grammar at the unit charge whose pricing output is those
rows (its share vector is `(128/65, 2/65; 3/2, 1/2)` and `Γ̄ = (13, 2)`); the gap at a priced
grammar `P` is `P.realPressure 0 β − Real.log (Matrix.realRadius (P.poweredMatrix β))`, as in
E-III-22(c) (a cyclic component is reachable, so `𝒫` is finite). The theorem states the signs; the
values are `witness_branch2_census_gap_values`. "At equal shares": the priced grammar at the unit
charge and `G.equalShares` exists, and at every such priced grammar the gap is positive at every
`β ≥ 0`. -/
theorem witness_branch2_census_gap_both_signs :
    CensusGapPositive.branch2.IsAdmissibleGrammar 0 CensusGapPositive.branch2.unitCharge ∧
    (∃ (R : Fin 2) (p : CensusGapPositive.branch2.Production R),
      2 ≤ ∑ S : Fin 2, CensusGapPositive.branch2.mult R p S) ∧
    (∃ P : CensusGapPositive.branch2.PricedGrammar,
      P.charge = CensusGapPositive.branch2.unitCharge ∧
      P.output 0 (CensusGapPositive.branch2E 0 0) = 4 / 5 ∧
      P.output 0 (CensusGapPositive.branch2E 0 1) = 1 / 5 ∧
      (∀ p : CensusGapPositive.branch2.Production 1, P.output 1 p = 1 / 2) ∧
      ¬ P.meanMat.IsIrreducible ∧
      0 < P.realPressure 0 1 - Real.log (Matrix.realRadius (P.poweredMatrix 1)) ∧
      P.realPressure 0 2 - Real.log (Matrix.realRadius (P.poweredMatrix 2)) < 0) ∧
    (∃ P : CensusGapPositive.branch2.PricedGrammar,
      P.charge = CensusGapPositive.branch2.unitCharge ∧
      P.shares = CensusGapPositive.branch2.equalShares) ∧
    ∀ P : CensusGapPositive.branch2.PricedGrammar,
      P.charge = CensusGapPositive.branch2.unitCharge →
      P.shares = CensusGapPositive.branch2.equalShares →
      ∀ β : ℝ, 0 ≤ β → 0 < P.realPressure 0 β - Real.log (Matrix.realRadius (P.poweredMatrix β))
          := by
  exact CensusGapSigns.census_gap_both_signs

/-- **E-III-22(b), witness W-III.22(b), the values** (III.22(b)). At every priced grammar on
`A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε` with the output `(4/5, 1/5; 1/2, 1/2)`: the gap
`𝒫(β) − ln ρ(M_β)` is `ln((5 + √185)/16)` (`≈ +0.151`) at `β = 1` and `ln(5(5 + √281)/128)`
(`≈ −0.162`) at `β = 2`; the pressures are `ln((5 + √185)/20)` and `ln((5 + √281)/40)`, the radii of
the powered matrices `4/5` and `16/25`.

Reading: the skeleton and the gap as in `witness_branch2_census_gap_both_signs`; the decimals are
the values of the closed forms, rounded. -/
theorem witness_branch2_census_gap_values (P : CensusGapPositive.branch2.PricedGrammar)
    (hA : P.output 0 (CensusGapPositive.branch2E 0 0) = 4 / 5)
    (hB : ∀ p : CensusGapPositive.branch2.Production 1, P.output 1 p = 1 / 2) :
    P.realPressure 0 1 = Real.log ((5 + √185) / 20) ∧
    P.realPressure 0 2 = Real.log ((5 + √281) / 40) ∧
    Matrix.realRadius (P.poweredMatrix 1) = 4 / 5 ∧
    Matrix.realRadius (P.poweredMatrix 2) = 16 / 25 ∧
    P.realPressure 0 1 - Real.log (Matrix.realRadius (P.poweredMatrix 1)) =
      Real.log ((5 + √185) / 16) ∧
    P.realPressure 0 2 - Real.log (Matrix.realRadius (P.poweredMatrix 2)) =
      Real.log (5 * (5 + √281) / 128) := by
  exact CensusGapSigns.census_gap_values P hA hB

/-- **E-III-22(a), witness W-III.22(a1), the values** (III.22(a)). At every priced grammar on
`A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε` at the unit charge and equal shares: the solved charges are
`Γ̄(A) = (√(10 + 8√2) − √2)/2` and `Γ̄(B) = √2`, and at every `β ≥ 0` the gap is
`𝒫(β) − ln ρ(M_β) = ln((1 + √(1 + 4c^β))/2)` with `c = (4 + 3√2)(4 + √2 − √(10 + 8√2))/4`; it is at
least `0.62` at `β = 1`.

Reading: the skeleton is `CensusGapPositive.branch2`, `A = 0`, `B = 1`, and the gap is read in the
reals, as in `witness_branch2_census_gap_both_signs`, which states that such a priced grammar exists
and that the gap is positive. -/
theorem witness_branch2_census_gap_equalShares (P : CensusGapPositive.branch2.PricedGrammar)
    (hc : P.charge = CensusGapPositive.branch2.unitCharge)
    (hs : P.shares = CensusGapPositive.branch2.equalShares) :
    P.solvedCharge 0 = (√(10 + 8 * √2) - √2) / 2 ∧ P.solvedCharge 1 = √2 ∧
    (∀ β : ℝ, 0 ≤ β →
      P.realPressure 0 β - Real.log (Matrix.realRadius (P.poweredMatrix β)) =
        Real.log ((1 + √(1 + 4 * ((4 + 3 * √2) * (4 + √2 - √(10 + 8 * √2)) / 4) ^ β)) / 2)) ∧
    0.62 ≤ P.realPressure 0 1 - Real.log (Matrix.realRadius (P.poweredMatrix 1)) := by
  exact ⟨(CensusGapSigns.solvedCharge_of_equalShares P hc hs).1,
    (CensusGapSigns.solvedCharge_of_equalShares P hc hs).2,
    fun _ hβ => CensusGapSigns.gap_eq_of_equalShares P hc hs hβ,
    CensusGapSigns.le_gap_one_of_equalShares P hc hs⟩

open PathRuleSpreadWitness in
/-- **E-III-22(a), witness W-III.22(a2), the closed form** (III.22(a), no sign law off the path
class). On the one-rule skeleton `A → ⟨A⟩^k | ε` with `k ≥ 2`, at any table `Q` of strictly positive
rows and every real `β`: the radius of the powered matrix is `ρ(M_β) = k·Q(⟨A⟩^k)^β`, positive; the
pressure from `A` is
`𝒫(β) = ln ρ(M_β) + ((k − 1)/k)·(β·ln(Q(ε)/Q(⟨A⟩^k)) − ln(k − 1))`; so the gap, read in the
reals, is `𝒫(β) − ln ρ(M_β) = ((k − 1)/k)·(β·ln(Q(ε)/Q(⟨A⟩^k)) − ln(k − 1))`.

Reading: the skeleton is `PathRuleSpreadWitness.stayRule k`; `A` is `()`, the production `⟨A⟩^k` is
`true` and `ε` is `false`. `M_β` is `poweredMatrix Q β`, its radius `Matrix.realRadius`; `𝒫` is
`pressure`, in the extended reals, and `realPressure` its value. Widened: the rows need not be a
pricing output, and `β` may be negative. -/
theorem witness_stayRule_census_gap_eq {k : ℕ} (hk : 2 ≤ k) {Q : (stayRule k).ProdFun}
    (hQ : ∀ R p, 0 < Q R p) (β : ℝ) :
    ((stayRule k).poweredMatrix Q β).realRadius = k * Q () true ^ β ∧
    0 < ((stayRule k).poweredMatrix Q β).realRadius ∧
    (stayRule k).pressure Q () β = ((Real.log ((stayRule k).poweredMatrix Q β).realRadius +
      ((k : ℝ) - 1) / k * (β * Real.log (Q () false / Q () true) - Real.log ((k : ℝ) - 1)) : ℝ) :
        EReal) ∧
    (stayRule k).realPressure Q () β - Real.log ((stayRule k).poweredMatrix Q β).realRadius =
      ((k : ℝ) - 1) / k * (β * Real.log (Q () false / Q () true) - Real.log ((k : ℝ) - 1)) := by
  exact ⟨(CensusGapOneRule.pressure_eq hk hQ β).1, (CensusGapOneRule.pressure_eq hk hQ β).2.1,
    (CensusGapOneRule.pressure_eq hk hQ β).2.2, CensusGapOneRule.gap_eq hk hQ β⟩

open PathRuleSpreadWitness in
/-- **E-III-22(a), witness W-III.22(a2), the sign** (III.22(a)). The skeleton `A → ⟨A⟩^k | ε` is
admissible with start `A` at every positive charge. For `k ≥ 2`, at every positive charge and every
share vector there is an order `β₀` with `0 ≤ β₀ < 1`, and `β₀ > 0` when `k ≥ 3`, such that the gap
`𝒫(β) − ln ρ(M_β)` is negative at every real `β < β₀`, zero at `β₀` and positive at every `β > β₀`;
and the gap at the order zero is `−((k − 1)/k)·ln(k − 1)`, whatever the pricing.

Reading: as in `witness_stayRule_census_gap_eq`; a pricing is a `Skeleton.PricedGrammar`, whose
charge is positive on every production and whose shares are any share vector. -/
theorem witness_stayRule_exists_census_gap_sign_change (k : ℕ) :
    (∀ γ : (stayRule k).ProdFun, (stayRule k).IsPositiveCharge γ →
      (stayRule k).IsAdmissibleGrammar () γ) ∧
    (2 ≤ k → ∀ P : (stayRule k).PricedGrammar,
      (∃ β₀ : ℝ, 0 ≤ β₀ ∧ β₀ < 1 ∧ (3 ≤ k → 0 < β₀) ∧
        (∀ β < β₀, P.realPressure () β - Real.log (P.poweredMatrix β).realRadius < 0) ∧
        P.realPressure () β₀ - Real.log (P.poweredMatrix β₀).realRadius = 0 ∧
        ∀ β > β₀, 0 < P.realPressure () β - Real.log (P.poweredMatrix β).realRadius) ∧
      P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius =
        -(((k : ℝ) - 1) / k * Real.log ((k : ℝ) - 1))) := by
  exact ⟨fun _ => CensusGapOneRule.isAdmissibleGrammar_stayRule k,
    CensusGapOneRule.exists_gap_sign_change⟩

open PathRuleSpreadWitness in
/-- **E-III-22(a), witness W-III.22(a2), ten references** (III.22(a)). At every positive charge and
every share vector of `A → ⟨A⟩^10 | ε` the gap `𝒫(β) − ln ρ(M_β)` is `−(9/10)·ln 9` at `β = 0`,
which is at most `−1.9`, and it is positive at `β = 1`.

Reading: as in `witness_stayRule_exists_census_gap_sign_change`, at `k = 10`. -/
theorem witness_stayRule_ten_census_gap (P : (stayRule 10).PricedGrammar) :
    P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius = -(9 / 10 * Real.log 9) ∧
    P.realPressure () 0 - Real.log (P.poweredMatrix 0).realRadius ≤ -1.9 ∧
    0 < P.realPressure () 1 - Real.log (P.poweredMatrix 1).realRadius := by
  exact CensusGapOneRule.gap_ten P

/-! ### III.23 — the solve's sensitivity in emphasis coordinates -/

open Classical in
/-- **E-III-23** (III.23). At a positive charge `γ` and an
emphasis `h`, write `γ̃ := γ·e^h`; at `(γ̃, m)`, with `(I − J)⁻¹` as in III.20:
`∂Γ̄(S)/∂h_p = ((I − J)⁻¹)_{S,R}·Γ̄(R)P(p|R)γ̃(p)/Γ̄(p)` for `p ∈ R` (III.20 along `dγ = γ̃·dh`).
Every `Γ̄(S)` is nondecreasing in every emphasis coordinate; the directions `dh` along which the
law's first-order change vanishes are exactly `dh = γ^m_dir/γ̃` for `dir ∈ ℝ^V`, with
`γ^m_dir(p) := m_p dir(R)/(n_RP(p|R)) − Σ_S c_p(S) dir(S)`: the tangent of the cone of charges
pricing the
law at the current shares, divided by the charge to read it in emphasis coordinates — one
dimension per rule.

Reading: `γ̃` is the library re-charge `Recharge.rechargedCharge γ h` (`γ·e^h`); the emphasis `h` is
any real production function. As in E-III-20, the clause's object is the solution map
`h ↦ Γ̄_{γe^h, m}`, here `fun h' => G.chargedLfp (Recharge.rechargedCharge γ h') m`, and
`∂Γ̄(S)/∂h_p` is Mathlib's `fderiv` of that map at `h` along the coordinate direction
`G.prodBasis ⟨R, p⟩`, read at `S`. At `(γ̃, m)`: `Γ̄` is `G.chargedLfp γ̃ m`, `P` is `G.chart γ̃ m`
(the pricing output at that solution), `Γ̄(·)` is `G.prodChargeFun γ̃` at that solution, `J` is
`G.solverJacobian γ̃ m`. That the solve is differentiable is I.21(c), not restated here. Standing
setting (III.D1): `m` is a share vector; the grammar is `G.Productive` and the charge positive,
which is wider than admissibility. "Nondecreasing in every emphasis coordinate" is read on the map
itself over all emphases, as E-III-20 reads charge monotonicity: `h₁ ≤ h₂` entrywise gives
`Γ̄_{γe^{h₁}} ≤ Γ̄_{γe^{h₂}}` at every rule. "The law" is the pricing-output rows
`G.chart (γ·e^{h'}) m` at every rule, and "the directions along which the law's first-order change
vanishes" are the kernel of its `fderiv` in the emphasis at `h` (a first-order statement: the law is
not constant along the line `h + t·dh`); "divided by the charge" is the entrywise quotient by `γ̃`.
"The tangent of the cone of charges pricing the law at the current shares" is Mathlib's
`tangentConeAt` at `γ̃` of the set of positive charges `γ'` with `G.chart γ' m = G.chart γ̃ m`,
stated equal to `{γ^m_dir : dir ∈ ℝ^V}`. "One dimension per rule" is `finrank` of the kernel equal
to the number of rules. The formula for `γ^m_dir` is that of II.31(a), stated there at equal shares,
read at the shares `m`. Decidable equality of productions is classical. -/
theorem emphasis_sensitivity {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m h : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    (∀ (R : V) (p : G.Production R) (S : V),
      fderiv ℝ (fun h' : G.ProdFun => G.chargedLfp (Recharge.rechargedCharge γ h') m) h
          (G.prodBasis ⟨R, p⟩) S =
        (1 - G.solverJacobian (Recharge.rechargedCharge γ h) m)⁻¹ S R *
          (G.chargedLfp (Recharge.rechargedCharge γ h) m R *
              G.chart (Recharge.rechargedCharge γ h) m R p *
              Recharge.rechargedCharge γ h R p /
            G.prodChargeFun (Recharge.rechargedCharge γ h)
              (G.chargedLfp (Recharge.rechargedCharge γ h) m) R p)) ∧
    (∀ h₁ h₂ : G.ProdFun, (∀ (R : V) (p : G.Production R), h₁ R p ≤ h₂ R p) →
      ∀ S : V, G.chargedLfp (Recharge.rechargedCharge γ h₁) m S ≤
        G.chargedLfp (Recharge.rechargedCharge γ h₂) m S) ∧
    {dh : G.ProdFun |
        fderiv ℝ (fun h' : G.ProdFun => G.chart (Recharge.rechargedCharge γ h') m) h dh = 0} =
      Set.range (fun E : V → ℝ => fun (R : V) (p : G.Production R) =>
        (m R p * E R / ((G.n R : ℝ) * G.chart (Recharge.rechargedCharge γ h) m R p) -
            ∑ S : V, (G.mult R p S : ℝ) * E S) /
          Recharge.rechargedCharge γ h R p) ∧
    tangentConeAt ℝ {γ' : G.ProdFun | G.IsPositiveCharge γ' ∧
        G.chart γ' m = G.chart (Recharge.rechargedCharge γ h) m}
        (Recharge.rechargedCharge γ h) =
      Set.range (fun E : V → ℝ => fun (R : V) (p : G.Production R) =>
        m R p * E R / ((G.n R : ℝ) * G.chart (Recharge.rechargedCharge γ h) m R p) -
          ∑ S : V, (G.mult R p S : ℝ) * E S) ∧
    Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ (fun h' : G.ProdFun => G.chart (Recharge.rechargedCharge γ h') m) h :
          G.ProdFun →ₗ[ℝ] G.ProdFun)) =
      Fintype.card V := by
  exact EmphasisSensitivity.emphasis_sensitivity G hG γ m h hγ hm

open RadicalsWitness in
/-- **E-III-24(a)** (III.24(a), not always by radicals). There is a grammar on two rules,
productive, at a positive charge and unnormalised shares of integer values, whose solved
charge at a rule is not expressible by radicals over `ℚ`, as a real number or as a complex one;
the same holds of the value at that rule of every nonnegative fixed point of its charged operator.

Reading: the grammar is the library's W-III.24(a) skeleton `RadicalsWitness.radicalsWitness` on
`Fin 2` (rule `0` is `R`, rule `1` is `S`) with charge `radicalsWitnessCharge` (`(1, 2, 3)`,
`(3, 2, 1)`) and shares `radicalsWitnessShares` (`(1, 1, 1)`, `(2, 2, 1)`); "of integer values"
is the first two conjuncts, `∃ z : ℤ` at every production; the solved charge is the from-zero
solve `chargedLfp` (I.10); "by radicals over `ℚ`" is membership in `solvableByRad ℚ ℝ`, resp. of
its image in `solvableByRad ℚ ℂ`. -/
theorem witness_radicalsWitness_notMem_solvableByRad :
    ((∀ R (p : radicalsWitness.Production R), ∃ z : ℤ, radicalsWitnessCharge R p = z) ∧
      (∀ R (p : radicalsWitness.Production R), ∃ z : ℤ, radicalsWitnessShares R p = z) ∧
      radicalsWitness.Productive ∧
      radicalsWitness.IsPositiveCharge radicalsWitnessCharge ∧
      radicalsWitness.IsUnnormalizedShares radicalsWitnessShares ∧
      ((radicalsWitness.chargedLfp radicalsWitnessCharge radicalsWitnessShares 0 : ℝ) : ℂ) ∉
        solvableByRad ℚ ℂ ∧
      radicalsWitness.chargedLfp radicalsWitnessCharge radicalsWitnessShares 0 ∉
        solvableByRad ℚ ℝ) ∧
    ∀ Γ : Fin 2 → ℝ,
      radicalsWitness.IsNonnegFixedPoint radicalsWitnessCharge radicalsWitnessShares Γ →
      ((Γ 0 : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ ∧ Γ 0 ∉ solvableByRad ℚ ℝ := by
  exact ⟨⟨radicalsWitnessCharge_int, radicalsWitnessShares_int,
    chargedLfp_notMem_solvableByRad⟩,
    fun _ hΓ => notMem_solvableByRad_of_isNonnegFixedPoint hΓ⟩

open RadicalsWitness in
/-- **E-III-24(a), witness W-III.24(a)** (III.24(a)). `R → a | ⟨R⟩ | ⟨S⟩⟨S⟩` charged `(1, 2, 3)`
at shares `(1, 1, 1)`, `S → b | ⟨R⟩ | ⟨S⟩` charged `(3, 2, 1)` at shares `(2, 2, 1)`: at every
nonnegative fixed point the value at `R` is a root of
`7X⁵ + 38X⁴ − 4X³ − 236X² − 138X + 270`, which is irreducible over `ℚ` and has exactly three real
roots among its five complex ones, so it is not expressible by radicals (III.M2).

Reading: the grammar is as in `witness_radicalsWitness_notMem_solvableByRad`; the quintic is
`RadicalsWitness.radicalsWitnessPoly` over `ℚ`, its values displayed at every real `x`; "three real
roots among its five complex ones" is the number of distinct roots in `ℝ` and in `ℂ`; "not
expressible by radicals" is `witness_radicalsWitness_notMem_solvableByRad`.
-/
theorem witness_radicalsWitness_quintic :
    (∀ Γ : Fin 2 → ℝ,
      radicalsWitness.IsNonnegFixedPoint radicalsWitnessCharge radicalsWitnessShares Γ →
      Polynomial.aeval (Γ 0) radicalsWitnessPoly = 0) ∧
    (∀ x : ℝ, Polynomial.aeval x radicalsWitnessPoly =
      7 * x ^ 5 + 38 * x ^ 4 - 4 * x ^ 3 - 236 * x ^ 2 - 138 * x + 270) ∧
    Irreducible radicalsWitnessPoly ∧ radicalsWitnessPoly.natDegree = 5 ∧
    Fintype.card (radicalsWitnessPoly.rootSet ℝ) = 3 ∧
    Fintype.card (radicalsWitnessPoly.rootSet ℂ) = 5 := by
  exact ⟨fun _ hΓ => aeval_radicalsWitnessPoly_of_isNonnegFixedPoint hΓ, aeval_radicalsWitnessPoly,
    irreducible_radicalsWitnessPoly, natDegree_radicalsWitnessPoly,
    card_rootSet_radicalsWitnessPoly⟩

/-- **E-III-24(a), witness W-III.24(a)** (last sentence: why two rules). On one rule every
conjugate of a solved charge at rational data is real, and III.M2 does not apply there.

Reading: "one rule" is `[Subsingleton V]`; the skeleton is productive, the charge
is positive and the shares unnormalised, with rational values at the rule `R` (on one rule, all
the data); the solved charge is the from-zero solve `chargedLfp` (I.10); its conjugates are the
complex roots `z` of its minimal polynomial over `ℚ`, and "real" is `z.im = 0`. "III.M2 does not
apply" (it needs two non-real roots) is the consequence, not stated separately. -/
theorem im_eq_zero_of_aeval_minpoly_chargedLfp_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V)
    (hγQ : ∀ p : G.Production R, ∃ q : ℚ, γ R p = q)
    (hmQ : ∀ p : G.Production R, ∃ q : ℚ, m R p = q) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℚ (G.chargedLfp γ m R)) = 0) : z.im = 0 := by
  exact Skeleton.im_eq_zero_of_aeval_minpoly_chargedLfp_of_subsingleton hγ hm hG R hγQ hmQ
    hz

open TotallyRealShareVectorWitness in
/-- **E-III-24(b)** (III.24(b), every number all of whose conjugates are real, at a share vector).
Every positive real algebraic number whose minimal polynomial over `ℚ` has only real roots is the
solved charge at the start of an admissible grammar on two rules at a positive charge of rational
values and a share vector of rational values (two productions of a rule may have the same body).

Reading: "algebraic" is `IsIntegral ℚ y`; "only real roots" is `z.im = 0` at every complex root
`z` of `minpoly ℚ y`; the two rules are `Fin 2`, the start `0`; "rational values" is `∃ q : ℚ` at
every production; the solved charge is the from-zero solve `chargedLfp` (I.10); a share vector is
`G.IsShareVector m`. The clause on positive rationals and positive real roots of rational
quadratics is the second and third conjuncts: `P ≠ 0` is `P : ℚ[X]` nonzero, "degree two" is
`natDegree ≤ 2`, a root is `aeval y P = 0`. -/
theorem exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq :
    (∀ y : ℝ, 0 < y → IsIntegral ℚ y →
      (∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0) →
      ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
        G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ∧
    (∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree ≤ 2 → ∀ y : ℝ, 0 < y → Polynomial.aeval y P = 0 →
      ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
        G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ∧
    (∀ q : ℚ, 0 < q →
      ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
        G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧
        G.chargedLfp γ m 0 = (q : ℝ)) := by
  exact
    TotallyRealShareVectorWitness.exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_three

/-- **E-III-24(b), bodies that differ** (III.24(b), at unnormalised shares). At a positive charge
and unnormalised shares of rational values, every positive real root of a nonzero rational
polynomial of degree at most two, and every positive rational, is the solved charge at the start of
an admissible grammar on two rules in which no two productions of a rule have the same body.

Reading: the grammar is the library's `QuadraticSolvedChargeWitness.quadGrammar`,
`R → a | ⟨S⟩`, `S → a | ⟨S⟩⟨S⟩` (rule `0` is `R`, the start); a body is the references `mult R p`,
so "no two have the same body" is that `mult R` is injective at every rule; `natDegree ≤ 2` covers
degree two; the shares need not sum to the production count. -/
theorem exists_quadGrammar_chargedLfp_eq_distinct_bodies :
    (∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree ≤ 2 → ∀ y : ℝ, 0 < y → Polynomial.aeval y P = 0 →
      (∀ R, Function.Injective (QuadraticSolvedChargeWitness.quadGrammar.mult R)) ∧
      ∃ γ m : QuadraticSolvedChargeWitness.quadGrammar.ProdFun,
        QuadraticSolvedChargeWitness.quadGrammar.IsAdmissibleGrammar 0 γ ∧
        QuadraticSolvedChargeWitness.quadGrammar.IsPositiveCharge γ ∧
        QuadraticSolvedChargeWitness.quadGrammar.IsUnnormalizedShares m ∧
        (∀ R p, ∃ q : ℚ, γ R p = q) ∧ (∀ R p, ∃ q : ℚ, m R p = q) ∧
        QuadraticSolvedChargeWitness.quadGrammar.chargedLfp γ m 0 = y) ∧
    (∀ q : ℚ, 0 < q →
      (∀ R, Function.Injective (QuadraticSolvedChargeWitness.quadGrammar.mult R)) ∧
      ∃ γ m : QuadraticSolvedChargeWitness.quadGrammar.ProdFun,
        QuadraticSolvedChargeWitness.quadGrammar.IsAdmissibleGrammar 0 γ ∧
        QuadraticSolvedChargeWitness.quadGrammar.IsPositiveCharge γ ∧
        QuadraticSolvedChargeWitness.quadGrammar.IsUnnormalizedShares m ∧
        (∀ R p, ∃ q : ℚ, γ R p = q) ∧ (∀ R p, ∃ q : ℚ, m R p = q) ∧
        QuadraticSolvedChargeWitness.quadGrammar.chargedLfp γ m 0 = q) := by
  exact ⟨fun _ hP hdeg _ hy hroot =>
    QuadraticSolvedChargeWitness.exists_quadGrammar_chargedLfp_eq_of_natDegree_le_two hy hP hdeg
      hroot, fun _ hq => QuadraticSolvedChargeWitness.exists_quadGrammar_chargedLfp_eq_ratCast hq⟩

/-- **E-III-24(c)** (III.24(c), on one rule, exactly). A real number `y` is the solved charge of an
admissible grammar on one rule at a positive charge of rational values and a share vector of
rational values exactly when `y > 0`, `y` is algebraic over `ℚ`, and every root of its minimal
polynomial over `ℚ` other than `y` is real and negative.

Reading: one rule is `Skeleton (Fin 1)`, the start `0`; "algebraic" is `IsIntegral ℚ y`; the
roots are the complex roots `z` of `minpoly ℚ y`, "real" is `z.im = 0`, "negative" is `z.re < 0`,
and "other than `y`" is the disjunction `z.re < 0 ∨ z = y`. -/
theorem exists_oneRule_isShareVector_chargedLfp_eq_iff {y : ℝ} :
    (∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
      (∀ (R : Fin 1) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
      (∀ (R : Fin 1) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ↔
    0 < y ∧ IsIntegral ℚ y ∧
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y) := by
  exact TotallyRealShareVectorWitness.exists_oneRule_isShareVector_chargedLfp_eq_iff

/-- **E-III-24(c), the grammar** (III.24(c), second sentence). If `y > 0` is algebraic over `ℚ` and
every root of its minimal polynomial over `ℚ` other than `y` is real and negative, the grammar of
`exists_oneRule_isShareVector_chargedLfp_eq_iff` may be taken with one production without references
and `d − 1` productions `S → ⟨S⟩`, `d` the degree of the minimal polynomial.

Reading: the grammar is `oneRuleGrammar k` (one terminal production, `k` productions referring to
the rule once), with `k + 1 = d`; the data are as in
`exists_oneRule_isShareVector_chargedLfp_eq_iff`. -/
theorem exists_oneRule_isShareVector_chargedLfp_eq_card {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (k : ℕ) (γ m : (TotallyRealSolvedChargeWitness.oneRuleGrammar k).ProdFun),
      k + 1 = (minpoly ℚ y).natDegree ∧
      (TotallyRealSolvedChargeWitness.oneRuleGrammar k).IsAdmissibleGrammar 0 γ ∧
      (TotallyRealSolvedChargeWitness.oneRuleGrammar k).IsPositiveCharge γ ∧
      (TotallyRealSolvedChargeWitness.oneRuleGrammar k).IsShareVector m ∧
      (∀ R p, ∃ q : ℚ, γ R p = q) ∧ (∀ R p, ∃ q : ℚ, m R p = q) ∧
      (TotallyRealSolvedChargeWitness.oneRuleGrammar k).chargedLfp γ m 0 = y := by
  exact TotallyRealShareVectorWitness.exists_oneRule_isShareVector_chargedLfp_eq_card hy hint hconj

/-- **E-III-24(c), the cleared pricing polynomial** (III.24(c), third sentence). On one rule, the
cleared pricing polynomial `n·Π_p (γ_p + k_p X) − X·Σ_p m_p·Π_{q ≠ p} (γ_q + k_q X)` splits over
`ℝ`, does not vanish at `0`, has the solved charge as a root, and the solved charge is its only
nonnegative root.

Reading: one rule is `[Subsingleton V]`; the polynomial is `G.rulePricingPoly γ m R`, with `k_p` the
number of references of `p` to the rule (`G.mult R p R`); "splits over `ℝ`" is `Polynomial.Splits`.
Widened: the charge is any positive charge, the shares any unnormalised shares,
and no rational values are read; the rule need not be preconditioned. -/
theorem clearedEquation_roots {V : Type*} [Fintype V] [Subsingleton V] (G : Skeleton V)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (R : V) :
    (G.rulePricingPoly γ m R).Splits ∧ ¬ (G.rulePricingPoly γ m R).IsRoot 0 ∧
    (G.rulePricingPoly γ m R).IsRoot (G.chargedLfp γ m R) ∧
    ∀ z : ℝ, 0 ≤ z → (G.rulePricingPoly γ m R).IsRoot z → z = G.chargedLfp γ m R := by
  exact (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (Skeleton.clearedEquation_roots hγ hm hG R)

/-- **E-III-24(c), the factored form** (III.24(c), third sentence). Away from the zeros of the
factors `γ_p + k_p X`, the cleared pricing polynomial at a rule is
`Π_p (γ_p + k_p X)·(n − X·Σ_p m_p/(γ_p + k_p X))`.

Reading: the polynomial is that of `clearedEquation_roots`, evaluated at a real `z` at which no
factor vanishes. Widened: at every rule of every skeleton, read on the rule's references to itself,
at any charge and shares. -/
theorem aeval_rulePricingPoly_eq_prod_mul {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun) (R : V) (z : ℝ)
    (hz : ∀ p : G.Production R, γ R p + (G.mult R p R : ℝ) * z ≠ 0) :
    Polynomial.aeval z (G.rulePricingPoly γ m R) =
      (∏ p : G.Production R, (γ R p + (G.mult R p R : ℝ) * z)) *
        ((G.n R : ℝ) - z * ∑ p : G.Production R,
          m R p * (γ R p + (G.mult R p R : ℝ) * z)⁻¹) := by
  exact Skeleton.aeval_rulePricingPoly R hz

/-- **E-III-24(c), witness W-III.24(c)** (III.24(c), two rules are the least number). The number
`(3 + √5)/2` is the solved charge at the start of an admissible grammar on two rules at a positive
charge of rational values and a share vector of rational values, and of no admissible grammar on
one rule at such data: its conjugate `(3 − √5)/2` is positive.

Reading: the grammars are on `Fin 2` and `Fin 1`, the start `0`; the solved charge is `chargedLfp`.
-/
theorem witness_goldenSquare_two_rules_needed :
    (∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
      (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
      (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧
      G.chargedLfp γ m 0 = (3 + √5) / 2) ∧
    ¬ ∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
      (∀ (R : Fin 1) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
      (∀ (R : Fin 1) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧
      G.chargedLfp γ m 0 = (3 + √5) / 2 := by
  exact TotallyRealShareVectorWitness.goldenSquare_two_rules_needed

/-- **E-III-24(d)(i)** (III.24(d)(i), parity). A separable polynomial over `ℚ` has a number of real
roots congruent to its degree modulo two. So at a productive grammar, a positive charge of rational
values and unnormalised shares of rational values, if the minimal polynomial over `ℚ` of the solved
charge at a rule has even degree, it has a real root other than the solved charge.

Reading: the real roots of `f` are `f.rootSet ℝ`; the solved charge is `chargedLfp`; "real root
other than the solved charge" is a `z : ℝ` with `z ≠ chargedLfp γ m R` and
`aeval z (minpoly ℚ (chargedLfp γ m R)) = 0`. -/
theorem card_rootSet_real_modEq_and_exists_ne_real_root {V : Type*} [Fintype V]
    (G : Skeleton V) (hG : G.Productive) (γ m : G.ProdFun)
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∀ f : Polynomial ℚ, f.Separable → Fintype.card (f.rootSet ℝ) ≡ f.natDegree [MOD 2]) ∧
    ∀ R : V, Even (minpoly ℚ (G.chargedLfp γ m R)).natDegree →
      ∃ z : ℝ, z ≠ G.chargedLfp γ m R ∧
        Polynomial.aeval z (minpoly ℚ (G.chargedLfp γ m R)) = 0 := by
  exact ⟨fun _ hf => Polynomial.card_rootSet_real_modEq_natDegree hf,
    fun R hd => Skeleton.exists_ne_real_root_minpoly_chargedLfp_of_rat hG hγq hmq hγ hm R hd⟩

/-- **E-III-24(d)(ii), embedding form** (III.24(d)(ii)). Suppose every cyclic component has a cut
rule. At a productive grammar, a positive charge of rational values and unnormalised shares of
rational values: for a set `Z` of rules closed under references and a component `C ⊆ Z`, every
`ℚ`-algebra map into `ℂ` of the field generated over `ℚ` by the solved charges at the rules of `Z`,
that is the identity on the field generated over `ℚ` by the solved charges at the rules of
`Z ∖ C`, takes only real values.

Reading: a cut rule of a component is a rule that lies on every cycle of references inside it, and
"every cyclic component has a cut rule" is `CycleCutRule G`; the component `C` is
`Condensation.component G R` of a rule `R`; "closed under references" is `hZ`; `C ⊆ Z` is `hCZ`; the
field is `chargeField G γ m Z`, and the identity on the subfield is `hσ`. -/
theorem im_embedding_chargeField_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hG : G.Productive) (γ m : G.ProdFun)
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hcut : CycleCutRule G)
    (R : V) (Z : Finset V) (hZ : ∀ S ∈ Z, ∀ T, Condensation.Refs G S T → T ∈ Z)
    (hCZ : ∀ S ∈ Condensation.component G R, S ∈ Z) (σ : chargeField G γ m Z →ₐ[ℚ] ℂ)
    (hσ : ∀ y : chargeField G γ m Z,
      (y : ℝ) ∈ chargeField G γ m (Z.filter (· ∉ Condensation.component G R)) →
        σ y = (y : ℝ))
    (y : chargeField G γ m Z) : (σ y).im = 0 := by
  exact Skeleton.im_embedding_chargeField_eq_zero hG hγq hmq hγ hm hcut R hZ hCZ σ hσ y

/-- **E-III-24(d)(ii), field form** (III.24(d)(ii)). Suppose every cyclic component has a cut rule.
At a productive grammar, a positive charge of rational values and unnormalised shares of rational
values, the minimal polynomial over `ℚ` of every irrational element of the field generated over `ℚ`
by all the solved charges has at least two distinct real roots.

Reading: "every cyclic component has a cut rule" is `CycleCutRule G`, as in
`im_embedding_chargeField_eq_zero`; the field is
`IntermediateField.adjoin ℚ (Set.range (G.chargedLfp γ m))`; "irrational" is outside the range of
`ℚ → ℝ`; "two distinct real roots" are `z₁ ≠ z₂` with `aeval zᵢ (minpoly ℚ α) = 0`. -/
theorem exists_two_real_roots_of_mem_adjoin_chargedLfp {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hG : G.Productive) (γ m : G.ProdFun)
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hcut : CycleCutRule G)
    (α : ℝ) (hα : α ∈ IntermediateField.adjoin ℚ (Set.range (G.chargedLfp γ m)))
    (hirr : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ z₁ z₂ : ℝ, z₁ ≠ z₂ ∧ Polynomial.aeval z₁ (minpoly ℚ α) = 0 ∧
      Polynomial.aeval z₂ (minpoly ℚ α) = 0 := by
  exact Skeleton.exists_two_real_roots_of_mem_adjoin_chargedLfp hG hγq hmq hγ hm hcut hα hirr

/-- **E-III-24(d)(ii), which grammars have cut rules** (III.24(d)(ii): "every grammar without cycles
and every grammar whose cyclic components are single rules are of this kind"). If every cyclic
component is a single rule, every component has a cut rule; a grammar without cycles is a case.

Reading: "cyclic" is `¬ Condensation.IsAcyclicComponent G R`; "a single rule" is
`Condensation.component G R = {R}`; "every component has a cut rule" is `CycleCutRule G`. -/
theorem cycleCutRule_of_component_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) :
    ((∀ R : V, ¬ Condensation.IsAcyclicComponent G R → Condensation.component G R = {R}) →
      CycleCutRule G) ∧
    ((∀ R : V, Condensation.IsAcyclicComponent G R) → CycleCutRule G) := by
  exact ⟨Skeleton.cycleCutRule_of_component_eq_singleton,
    Skeleton.cycleCutRule_of_forall_isAcyclicComponent⟩

/-- **E-III-24(e)** (III.24(e), not by radicals at equal shares). There is an admissible grammar on
two rules whose solved charge at each of its rules is not expressible by radicals over `ℚ`, as a
real number or as a complex one, at equal shares (the share vector `m ≡ 1`) and a positive charge
of integer values.

Reading: the two rules are `Fin 2`, the start `0`; "not expressible by radicals" is
`∉ solvableByRad ℚ ℝ` and, for the complex embedding, `∉ solvableByRad ℚ ℂ`; "integer values" is
`∃ z : ℤ` at every production. -/
theorem exists_isAdmissibleGrammar_chargedLfp_notMem_solvableByRad :
    ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ (∀ (R : Fin 2) (p : G.Production R), m R p = 1) ∧
      (∀ (R : Fin 2) (p : G.Production R), ∃ z : ℤ, γ R p = z) ∧
      ∀ R : Fin 2, G.chargedLfp γ m R ∉ solvableByRad ℚ ℝ ∧
        ((G.chargedLfp γ m R : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ := by
  exact ⟨NonRadical.nonRadicalGrammar, NonRadical.nonRadicalCharge, NonRadical.nonRadicalShares,
    NonRadical.nonRadical_admissible.1, NonRadical.nonRadical_admissible.2.1,
    NonRadical.nonRadical_admissible.2.2.1,
    NonRadical.nonRadical_chargedLfp_notMem_solvableByRad.2.2.1,
    NonRadical.nonRadical_admissible.2.2.2.1,
    Fin.forall_fin_two.mpr
      ⟨NonRadical.nonRadical_chargedLfp_notMem_solvableByRad.2.2.2.2.2.2.1,
        NonRadical.nonRadical_chargedLfp_notMem_solvableByRad.2.2.2.2.2.2.2⟩⟩

open NonRadical in
/-- **E-III-24(e), witness W-III.24(e)** (III.24(e)). `R → a | ⟨R⟩⟨S⟩` charged `(4, 1)`,
`S → b | ⟨R⟩ | ⟨S⟩` charged `(2, 2, 2)`, at equal shares: the grammar is admissible; the solved
charge at `R` is the unique positive root `α` of `X⁵ − 65X³ + 220X² − 1280`, which is irreducible
over `ℚ` and has exactly three real roots among its five complex ones, with
`2899367/500000 < α < 1159747/200000`. The solved charge at `S` is `(8 + 3α − α²)/(α − 8)`, an
irrational number between `3.7383` and `3.7384`.

Reading: the grammar is `NonRadical.nonRadicalGrammar` with charge `nonRadicalCharge` and shares
`nonRadicalShares` (`m ≡ 1`); the quintic is `NonRadical.nonRadicalPoly`, stated by its values;
"irrational" is outside the range of `ℚ → ℝ`; the Galois group is in
`witness_nonRadicalPoly_unitPoly_gal_equiv_perm`. -/
theorem witness_nonRadicalGrammar_quintic :
    (nonRadicalGrammar.IsAdmissibleGrammar 0 nonRadicalCharge ∧
      nonRadicalGrammar.IsPositiveCharge nonRadicalCharge ∧
      nonRadicalGrammar.IsShareVector nonRadicalShares ∧
      (∀ R p, ∃ z : ℤ, nonRadicalCharge R p = z) ∧ (∀ R p, ∃ z : ℤ, nonRadicalShares R p = z)) ∧
    (∀ x : ℝ, Polynomial.aeval x nonRadicalPoly = x ^ 5 - 65 * x ^ 3 + 220 * x ^ 2 - 1280) ∧
    Irreducible nonRadicalPoly ∧
    Fintype.card (nonRadicalPoly.rootSet ℝ) = 3 ∧ Fintype.card (nonRadicalPoly.rootSet ℂ) = 5 ∧
    (let α := nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 0
     let β := nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 1
     Polynomial.aeval α nonRadicalPoly = 0 ∧ 2899367 / 500000 < α ∧ α < 1159747 / 200000 ∧
      (∀ x : ℝ, 0 < x → Polynomial.aeval x nonRadicalPoly = 0 → x = α) ∧
      β = (8 + 3 * α - α ^ 2) / (α - 8) ∧ 37383 / 10000 < β ∧ β < 37384 / 10000 ∧
      β ∉ Set.range ((↑) : ℚ → ℝ)) := by
  exact ⟨nonRadical_admissible, aeval_nonRadicalPoly, irreducible_nonRadicalPoly,
    card_rootSet_nonRadicalPoly.1, card_rootSet_nonRadicalPoly.2, nonRadical_chargedLfp⟩

/-- **E-III-24(e)/(f), witness: Galois group** (III.24(e), W-III.24(e) and W-III.24(f)). The
quintics `X⁵ − 65X³ + 220X² − 1280` and `X⁵ + 3X⁴ − 9X³ − X² + 8X − 4` over `ℚ` have Galois group
the symmetric group on five letters.

Reading: the groups are `Polynomial.Gal` of `NonRadical.nonRadicalPoly` and `NonRadical.unitPoly`,
and "the symmetric group on five letters" is `Equiv.Perm (Fin 5)`, as a group isomorphism. -/
theorem witness_nonRadicalPoly_unitPoly_gal_equiv_perm :
    Nonempty (NonRadical.nonRadicalPoly.Gal ≃* Equiv.Perm (Fin 5)) ∧
    Nonempty (NonRadical.unitPoly.Gal ≃* Equiv.Perm (Fin 5)) := by
  exact ⟨NonRadical.nonRadicalPoly_gal_equiv_perm, NonRadical.unitPoly_gal_equiv_perm⟩

open NonRadical in
/-- **E-III-24(f)** (III.24(f), not by radicals at the unit charge). The grammar of W-III.24(e) at
equal shares and the charge `1` on every production is admissible, and its solved charge at each
rule is not expressible by radicals over `ℚ`, as a real number or as a complex one.

Reading: the grammar is `NonRadical.nonRadicalGrammar`, the charge `1` is `NonRadical.unitCharge`,
the equal shares are `NonRadical.nonRadicalShares` (`m ≡ 1`); "not expressible by radicals" is
`∉ solvableByRad ℚ ℝ` and, for the complex embedding, `∉ solvableByRad ℚ ℂ`. -/
theorem unit_chargedLfp_notMem_solvableByRad :
    nonRadicalGrammar.IsAdmissibleGrammar 0 unitCharge ∧
      nonRadicalGrammar.IsShareVector nonRadicalShares ∧ (∀ R p, unitCharge R p = 1) ∧
      (∀ R p, nonRadicalShares R p = 1) ∧
      ∀ R : Fin 2, nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares R ∉
          solvableByRad ℚ ℝ ∧
        ((nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares R : ℝ) : ℂ) ∉
          solvableByRad ℚ ℂ := by
  exact ⟨NonRadical.unit_chargedLfp_notMem_solvableByRad.1,
    NonRadical.unit_chargedLfp_notMem_solvableByRad.2.1,
    NonRadical.unit_chargedLfp_notMem_solvableByRad.2.2.1,
    NonRadical.nonRadical_chargedLfp_notMem_solvableByRad.2.2.1,
    Fin.forall_fin_two.mpr
      ⟨NonRadical.unit_chargedLfp_notMem_solvableByRad.2.2.2.2.2.2.1,
        NonRadical.unit_chargedLfp_notMem_solvableByRad.2.2.2.2.2.2.2⟩⟩

open NonRadical in
/-- **E-III-24(f), witness W-III.24(f)** (III.24(f)). At the unit charge, the solved charge at `R`
is the unique positive root `α` of `X⁵ + 3X⁴ − 9X³ − X² + 8X − 4`, which is irreducible over `ℚ`
and has exactly three real roots among its five complex ones, with
`1625509/1000000 < α < 162551/100000`. The solved charge at `S` is `(2 − α²)/(α − 2)`, irrational,
and the polynomial's Galois group is the symmetric group on five letters, so `α` is not expressible
by radicals; the value at `S` is also not expressible by radicals.

Reading: the grammar and shares are as in E-III-24(f), the quintic is `NonRadical.unitPoly`, stated
by its values; the Galois group is in `witness_nonRadicalPoly_unitPoly_gal_equiv_perm`; "not
expressible by radicals" at both rules is in `unit_chargedLfp_notMem_solvableByRad`. -/
theorem witness_unitCharge_quintic :
    (∀ x : ℝ, Polynomial.aeval x unitPoly = x ^ 5 + 3 * x ^ 4 - 9 * x ^ 3 - x ^ 2 + 8 * x - 4) ∧
    Irreducible unitPoly ∧
    Fintype.card (unitPoly.rootSet ℝ) = 3 ∧ Fintype.card (unitPoly.rootSet ℂ) = 5 ∧
    (let α := nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 0
     let β := nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 1
     Polynomial.aeval α unitPoly = 0 ∧ 1625509 / 1000000 < α ∧ α < 162551 / 100000 ∧
      (∀ x : ℝ, 0 < x → Polynomial.aeval x unitPoly = 0 → x = α) ∧
      β = (2 - α ^ 2) / (α - 2) ∧ β ∉ Set.range ((↑) : ℚ → ℝ)) := by
  exact ⟨aeval_unitPoly, irreducible_unitPoly, card_rootSet_unitPoly.1, card_rootSet_unitPoly.2,
    unit_chargedLfp⟩

/-! ### III.40 — comparisons at rational data are decided -/

/-- **E-III-40, the data** (III.40, its first paragraph). On a finite skeleton at a positive charge
and nonnegative shares, zeros allowed, with a productive support, the solved charge is a nonnegative
solution of the pricing equation, and every nonnegative solution is the solved charge. Whether the
data a code names are of this kind is decided.

Reading: a productive support is `Skeleton.HasProductiveSupport`: every rule has a production of
positive share, and the productions of positive share form a productive skeleton; a nonnegative
solution is `Skeleton.IsNonnegFixedPoint` and the solved charge is `Skeleton.chargedLfp`. The codes
are those of (a), and "decided" is `ComputablePred` over all codes.
Widened: the first two clauses read no rationality. -/
theorem hasProductiveSupport_existsUnique_and_computablePred {V : Type*} [Fintype V]
    {G : Skeleton V} {γ m : G.ProdFun} (h : G.HasProductiveSupport m) (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R p, 0 ≤ m R p) :
    G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) ∧
      (∀ y : V → ℝ, G.IsNonnegFixedPoint γ m y → G.chargedLfp γ m = y) ∧
      ComputablePred fun c : PricingCode ↦ ∃ h : LawCode.NoEmptyRow c.1,
        (LawCode.skeleton c.1 h).IsPositiveCharge (c.charge h) ∧
          (LawCode.skeleton c.1 h).HasProductiveSupport (c.shares h) := by
  exact ⟨h.isNonnegFixedPoint_chargedLfp hγ hm,
    fun _ hy ↦ h.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hy,
    PricingCode.computablePred_isPositiveCharge_and_hasProductiveSupport⟩

/-- **E-III-40, the data: why the support is productive** (III.40, "why the kind is part of the
question"). At a positive charge and a closed share vector, nonnegative shares that sum to the
production count at every rule, some vector of finite nonnegative values solves the pricing equation
if and only if the support is productive.

Reading: a closed share vector is `Skeleton.IsClosedShare`, a solution is
`Skeleton.IsNonnegFixedPoint`, and the support is read as in the statement before.
Widened: no rationality is read. -/
theorem exists_isNonnegFixedPoint_iff_hasProductiveSupport {V : Type*} [Fintype V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) :
    (∃ y : V → ℝ, G.IsNonnegFixedPoint γ m y) ↔ G.HasProductiveSupport m := by
  exact hm.exists_isNonnegFixedPoint_iff hγ

/-- **E-III-40(a)** (III.40(a), a solved charge against a rational number). Whether the solved
charge at a rule is at most a given rational number is decided, one algorithm at every finite
grammar with a positive charge of rational values and nonnegative shares of rational values with a
productive support, every rule and every rational number.

Reading: the data are a code `c : PricingCode`: `c.1`, a `LawCode`, lists for the rules numbered
`0, …, k − 1` the productions of each rule, each with the list of rules it references and a pair
`(a, b)` naming the share `a / (b + 1)`; `c.2` lists the pairs naming the charges, one that is
missing being read as `0`. The skeleton `LawCode.skeleton c.1 h`, the shares `c.shares h` and the
charge `c.charge h` are read at a proof `h` that every rule has a production
(`LawCode.NoEmptyRow c.1`). A productive support is `Skeleton.HasProductiveSupport`: every rule has
a production of positive share, and the productions of positive share form a productive skeleton.
The rational number is a triple `(a, b, d)` naming `(a − b) / (d + 1)` (`SignedFracCode.toRat`).
The solved charge is `Skeleton.chargedLfp`. "Decided" is `ComputablePred` over all codes: the
predicate carries its hypotheses, so at a code without them, and at a number of no rule, the answer
is "no". -/
theorem computablePred_chargedLfp_le :
    ComputablePred fun x : PricingCode × ℕ × SignedFracCode ↦ ∃ h : LawCode.NoEmptyRow x.1.1,
      ((LawCode.skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (LawCode.skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        ∃ hi : x.2.1 < x.1.1.length,
          (LawCode.skeleton x.1.1 h).chargedLfp (x.1.charge h) (x.1.shares h) ⟨x.2.1, hi⟩ ≤
            x.2.2.toRat := by
  exact PricingCode.computablePred_chargedLfp_le

/-- **E-III-40(b)** (III.40(b), output probabilities). At the data of (a), whether an output
probability is at most a given rational number is decided, and so is whether one output probability
is at most another.

Reading: as in (a); the output probabilities are `Skeleton.chart` at the charge and the shares, and
a production is named by the number of its rule and its place, from `0`, on the list of the rule.
At numbers of no production the answer is "no". -/
theorem computablePred_chart_le_and_chart_le_chart :
    (ComputablePred fun x : PricingCode × (ℕ × ℕ) × SignedFracCode ↦
      ∃ h : LawCode.NoEmptyRow x.1.1,
        ((LawCode.skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
          (LawCode.skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
          ∃ (hi : x.2.1.1 < x.1.1.length) (hp : x.2.1.2 < (x.1.1.row x.2.1.1).length),
            (LawCode.skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.1.1, hi⟩
              ⟨x.2.1.2, hp⟩ ≤ x.2.2.toRat) ∧
    ComputablePred fun x : PricingCode × (ℕ × ℕ) × (ℕ × ℕ) ↦ ∃ h : LawCode.NoEmptyRow x.1.1,
      ((LawCode.skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (LawCode.skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        ∃ (hi : x.2.1.1 < x.1.1.length) (hp : x.2.1.2 < (x.1.1.row x.2.1.1).length)
          (hj : x.2.2.1 < x.1.1.length) (hq : x.2.2.2 < (x.1.1.row x.2.2.1).length),
          (LawCode.skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.1.1, hi⟩
              ⟨x.2.1.2, hp⟩ ≤
            (LawCode.skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.2.1, hj⟩
              ⟨x.2.2.2, hq⟩ := by
  exact ⟨PricingCode.computablePred_chart_le, PricingCode.computablePred_chart_le_chart⟩

/-- **E-III-40(c)** (III.40(c), every polynomial comparison). At the data of (a), whether a given
polynomial with rational coefficients is at most zero at the solved charges and the output
probabilities is decided, one algorithm at all data and all polynomials.

Reading: as in (a) and (b); the polynomial is a code `g : RatPolyCode`, a list of terms, each a code
of its coefficient with the list of the numbers of its variables, and `g.toMvPolynomial` is the
polynomial it names in the variables `X 0, X 1, …`. The assignment `c.reading h` gives `X (2 i)` the
solved charge of rule `i` and `X (2 k + 1)`, at `k = Nat.pair i p`, the output probability of
production `p` of rule `i`; a variable that names no rule and no production is given `0`. -/
theorem computablePred_aeval_reading_nonpos :
    ComputablePred fun x : PricingCode × RatPolyCode ↦ ∃ h : LawCode.NoEmptyRow x.1.1,
      ((LawCode.skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (LawCode.skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial ≤ 0 := by
  exact PricingCode.computablePred_aeval_reading_nonpos

/-- **E-III-40(c), strict inequality and equality** (III.40(c), last sentence). At the data of (a),
whether a given polynomial with rational coefficients is negative at the solved charges and the
output probabilities is decided, and so is whether it is zero.

Reading: as in (c). -/
theorem computablePred_aeval_reading_neg_and_eq_zero :
    (ComputablePred fun x : PricingCode × RatPolyCode ↦ ∃ h : LawCode.NoEmptyRow x.1.1,
      ((LawCode.skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (LawCode.skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial < 0) ∧
    ComputablePred fun x : PricingCode × RatPolyCode ↦ ∃ h : LawCode.NoEmptyRow x.1.1,
      ((LawCode.skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (LawCode.skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial = 0 := by
  exact PricingCode.computablePred_aeval_reading_neg_and_eq_zero

/-- **E-III-40(d)** (III.40(d), every grammar has a code). Every finite skeleton with a nonnegative
charge and nonnegative shares, both of rational values, has a code: up to a relabelling of the rules
and of the productions of each rule the code has the same references, charge and shares; its charge
is positive exactly when the given one is, and its shares have a productive support exactly when the
given ones do. When both hold, the solved charges and the output probabilities are the same too.

Reading: the relabelling is the bijection `e` of the rules with, at each rule `R`, the bijection
`ι R` of its productions; rational values are `∃ q : ℚ, (q : ℝ) = …`; the solved charge is
`Skeleton.chargedLfp` and the output probabilities are `Skeleton.chart`. The theorem gives these two
equalities at all its data. Where the charge is not positive or the support not productive,
`chargedLfp` need not be a solution of the pricing equation: it is the supremum of the iterates of
the operator from zero, read as `0` at a rule where they are unbounded, and the operator divides by
a production charge `0` with the value `0`; there the equalities compare these default values. The
surcharge of the skeleton is not coded, and the pricing does not read it. -/
theorem exists_pricingCode {V : Type*} [Fintype V] (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p) (hγq : ∀ R p, ∃ q : ℚ, (q : ℝ) = γ R p)
    (hmq : ∀ R p, ∃ q : ℚ, (q : ℝ) = m R p) :
    ∃ c : PricingCode, ∃ h : LawCode.NoEmptyRow c.1, ∃ e : V ≃ Fin c.1.length,
      ∃ ι : ∀ R, G.Production R ≃ (LawCode.skeleton c.1 h).Production (e R),
        (∀ R p S, (LawCode.skeleton c.1 h).mult (e R) (ι R p) (e S) = G.mult R p S) ∧
        (∀ R p, c.charge h (e R) (ι R p) = γ R p) ∧ (∀ R p, c.shares h (e R) (ι R p) = m R p) ∧
        (∀ R, (LawCode.skeleton c.1 h).chargedLfp (c.charge h) (c.shares h) (e R) =
          G.chargedLfp γ m R) ∧
        (∀ R p, (LawCode.skeleton c.1 h).chart (c.charge h) (c.shares h) (e R) (ι R p) =
          G.chart γ m R p) ∧
        ((LawCode.skeleton c.1 h).IsPositiveCharge (c.charge h) ↔ G.IsPositiveCharge γ) ∧
        ((LawCode.skeleton c.1 h).HasProductiveSupport (c.shares h) ↔
          G.HasProductiveSupport m) := by
  exact PricingCode.exists_pricingCode G γ m hγ hm hγq hmq

/-- **E-III-40(d), numbers and polynomials** (III.40(d), last sentence). Every rational number and
every polynomial with rational coefficients has a code.

Reading: as in (a) and (c): `SignedFracCode.toRat` and `RatPolyCode.toMvPolynomial` read the
codes; the polynomials are in the variables `X 0, X 1, …`. -/
theorem exists_toRat_eq_and_exists_toMvPolynomial_eq :
    (∀ q : ℚ, ∃ s : SignedFracCode, s.toRat = q) ∧
      ∀ P : MvPolynomial ℕ ℚ, ∃ f : RatPolyCode, f.toMvPolynomial = P := by
  exact ⟨SignedFracCode.exists_toRat_eq, RatPolyCode.exists_toMvPolynomial_eq⟩

/-! ### III.16(d) — the law from `V_div` in the limit -/

/-- **E-III-16(d), the limit fixed point** (III.16(d), the limit operator). Fix a mask
with kept set `A`, `F := Prod(G_A)`, `V_div := V ∖ F`, and the limit function `γ̄` in place of the
charge: the charges `γ_p` outside `A`, zero on the kept productions. Every kept production of a rule
of `V_div` references a rule of `V_div`; `0` is a fixed point of the limit operator (with `Γ̄ = 0`
on `F`); and the limit operator has a largest fixed point `Γ̄^lim`, which is zero on `F`, strictly
positive on every rule of `V_div` and satisfies the harmonic fixed-point equation there.

Reading: `F` is the productive set of the restricted skeleton,
`(G.maskSub A).IsProductive`; the limit function in place of the charge is a production
function `γlim` with `γlim = 0` on `A` and `γlim = γ` off `A` (`hlimKeep`, `hlimOff`; this
determines it). The limit operator at the rules
of `V_div` is the charged operator `G.chargedPhiAtShares γlim m` (III.D2) read at a state that is
`0` on `F`, so its production charge `γlim_p + Σ_S c_p(S) y(S)` is the clause's (`Γ̄ = 0` on `F`).
Because the limit function vanishes on kept productions, a production charge can be `0`; there the
clause's `1/0 = +∞` makes the operator `0`, and Lean's `1/0 = 0` would not. So "a fixed point of the
limit operator" is written out: at a rule `R` of `V_div`, either some production of `R` has
production charge `0` and `y(R) = 0`, or every production charge at `R` is nonzero and
`Φ_{γ̄,m}(y)(R) = y(R)`. A fixed point of the limit operator is a nonnegative state, zero on `F`,
satisfying this at every rule of `V_div`; "largest" is the entrywise order over all such states.

Kept, though the proof does not read it: that `R` lies in `V_div`, in the clause that `0` is a fixed
point. The limit operator acts on the rules of `V_div`, and a fixed point is asked to solve the
equation there. -/
theorem maskLimitOperator_limit_fixedPoint {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p) :
    (∀ (R : V), ¬ (G.maskSub A).IsProductive R → ∀ p ∈ A R,
      ∃ S : V, ¬ (G.maskSub A).IsProductive S ∧ G.mult R p S ≠ 0) ∧
    (∀ R : V, ¬ (G.maskSub A).IsProductive R →
      ((∃ p : G.Production R, G.prodCharge γlim (0 : V → ℝ) p = 0) ∧ (0 : V → ℝ) R = 0) ∨
      ((∀ p : G.Production R, G.prodCharge γlim (0 : V → ℝ) p ≠ 0) ∧
        G.chargedPhiAtShares γlim m (0 : V → ℝ) R = (0 : V → ℝ) R)) ∧
    ∃ Γlim : V → ℝ,
      (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub A).IsProductive S → Γlim S = 0) ∧
      (∀ R : V, ¬ (G.maskSub A).IsProductive R → 0 < Γlim R) ∧
      (∀ R : V, ¬ (G.maskSub A).IsProductive R →
        (∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
        G.chargedPhiAtShares γlim m Γlim R = Γlim R) ∧
      ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
        (∀ S : V, (G.maskSub A).IsProductive S → y S = 0) →
        (∀ R : V, ¬ (G.maskSub A).IsProductive R →
          ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
          ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
            G.chargedPhiAtShares γlim m y R = y R)) →
        ∀ S : V, y S ≤ Γlim S := by
  exact MaskLimitOperator.limit_fixedPoint G hG γ m hγ hm A A.2 γlim hlimKeep hlimOff

/-- **E-III-16(d), convergence of the rescaled solved charges** (III.16(d)). Let the
charges outside `A` be `g·γ_p` with `g → ∞`, charges on `A` fixed, at a fixed share vector.
Divided by `g`, the solved charges converge at every rule to the largest fixed point `Γ̄^lim` of
the limit operator of E-III-16(d)'s fixed-point clause.

Reading: the charge family is `γg : ℝ → G.ProdFun` with `γg g = γ` on `A` and `γg g = g·γ` off `A`
(`hγgkeep`, `hγgoff`); it is a positive charge at every `g > 0`, and `Γg g` is the fixed point at
`(γg g, m)` for `g > 0` (`hΓg`, unique by I.10). `γlim` is the limit function in place of the charge
(`0` on `A`, `γ` off `A`); `Γlim` is given by its defining properties: a fixed point of the limit
operator, written out as in E-III-16(d)'s fixed-point clause (`hΓlim`) that dominates every such
fixed point (`hΓlimMax`) — the largest fixed point, unique when it exists (existence is that
clause). The convergence is along `atTop` at every rule: at the rules of `V_div`, and at those of
`F`, where the solved charges stay bounded and the limit is `Γ̄^lim = 0`. Widened: productivity is
not assumed (the family fixed points `Γg` are given, and the proof reads nothing else of the
grammar). -/
theorem maskLimitOperator_tendsto_div {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γg : ℝ → G.ProdFun)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (Γlim : V → ℝ)
    (hΓlim : (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub A).IsProductive S → Γlim S = 0) ∧
      ∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim Γlim p = 0) ∧ Γlim R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
          G.chargedPhiAtShares γlim m Γlim R = Γlim R))
    (hΓlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub A).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γlim S) :
    ∀ R : V, Tendsto (fun g => Γg g R / g) atTop (𝓝 (Γlim R)) := by
  exact fun R =>
    MaskLimitOperator.tendsto_div G γ m hγ hm A A.2 γg hγgkeep hγgoff Γg hΓg γlim
    hlimKeep hlimOff Γlim ⟨hΓlim.1,
      fun S hS => hΓlim.2.1 S ((G.isProductive_maskSub_iff A).2 hS),
      fun R hR => hΓlim.2.2 R (fun h => hR ((G.isProductive_maskSub_iff A).1 h))⟩
    hΓlimMax R

/-- **E-III-16(d), convergence of the rows** (III.16(d)). In the limit of
E-III-16(d)'s convergence clause, the pricing output at the rules of `V_div` converges to the
pricing of the largest fixed point of the limit operator, `m_p Γ̄^lim(R)/(n_R γ̄_{Γ̄^lim}(p))`, at
every production, the priced-out ones included.

Reading: the family `γg`, `Γg`, the limit function `γlim` in place of the charge and the largest
fixed point `Γlim` exactly as in E-III-16(d)'s convergence clause. "The pricing of that fixed point"
is the library's pricing formula `G.pricingOutput γlim m Γlim` read at the rules of `V_div`, where
its denominators are positive (`Γlim > 0` on `V_div`, every kept production referencing `V_div`), so
no junk value is read. Widened: productivity is not assumed (the family fixed points `Γg` are given,
and the proof reads nothing else of the grammar). -/
theorem maskLimitOperator_tendsto_pricingOutput {V : Type*} [Fintype V] (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γg : ℝ → G.ProdFun)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (Γlim : V → ℝ)
    (hΓlim : (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub A).IsProductive S → Γlim S = 0) ∧
      ∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim Γlim p = 0) ∧ Γlim R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
          G.chargedPhiAtShares γlim m Γlim R = Γlim R))
    (hΓlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub A).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γlim S) :
    ∀ R : V, ¬ (G.maskSub A).IsProductive R → ∀ p : G.Production R,
      Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p) atTop
        (𝓝 (G.pricingOutput γlim m Γlim R p)) := by
  exact MaskLimitOperator.tendsto_pricingOutput G γ m hγ hm A A.2 γg hγgkeep hγgoff Γg hΓg
    γlim
    hlimKeep hlimOff Γlim ⟨hΓlim.1,
      fun S hS => hΓlim.2.1 S ((G.isProductive_maskSub_iff A).2 hS),
      fun R hR => hΓlim.2.2 R (fun h => hR ((G.isProductive_maskSub_iff A).1 h))⟩
    hΓlimMax

/-- **E-III-16(d), the limit law is proper** (III.16(d)). The pricing of the largest
fixed point of the limit operator is a proper law at the rules of `V_div`: nonnegative, each row
summing to one.

Reading: `γlim`, `Γlim` as in E-III-16(d)'s convergence clause (the largest fixed point of the
limit operator, by its defining properties); the law is `G.pricingOutput γlim m Γlim` read at the
rules of `V_div` only (at the rules of `F` the limit is the law of E-III-16(a)–(b), not this one;
the clause is about the rules of `V_div`). The row sum is over all productions of the
rule, the priced-out ones included. -/
theorem maskLimitOperator_limit_proper {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (Γlim : V → ℝ)
    (hΓlim : (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub A).IsProductive S → Γlim S = 0) ∧
      ∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim Γlim p = 0) ∧ Γlim R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
          G.chargedPhiAtShares γlim m Γlim R = Γlim R))
    (hΓlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub A).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γlim S) :
    ∀ R : V, ¬ (G.maskSub A).IsProductive R →
      (∀ p : G.Production R, 0 ≤ G.pricingOutput γlim m Γlim R p) ∧
      ∑ p : G.Production R, G.pricingOutput γlim m Γlim R p = 1 := by
  exact MaskLimitOperator.limit_proper G hG γ m hγ hm A A.2 γlim hlimKeep hlimOff Γlim
    ⟨hΓlim.1, fun S hS => hΓlim.2.1 S ((G.isProductive_maskSub_iff A).2 hS),
      fun R hR => hΓlim.2.2 R (fun h => hR ((G.isProductive_maskSub_iff A).1 h))⟩
    hΓlimMax

/-- **E-III-16(d), the limit law is strictly positive** (III.16(d)). The pricing of the
largest fixed point of the limit operator is strictly positive on every production of a rule of
`V_div`, the priced-out ones included: pricing a production out does not suppress it at a rule
that cannot finish without it.

Reading: `γlim`, `Γlim` and the law as in E-III-16(d)'s properness clause. "The priced-out ones
included" is carried by the quantifier over every production of the rule. -/
theorem maskLimitOperator_limit_pos {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (Γlim : V → ℝ)
    (hΓlim : (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub A).IsProductive S → Γlim S = 0) ∧
      ∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim Γlim p = 0) ∧ Γlim R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
          G.chargedPhiAtShares γlim m Γlim R = Γlim R))
    (hΓlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub A).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γlim S) :
    ∀ R : V, ¬ (G.maskSub A).IsProductive R → ∀ p : G.Production R,
      0 < G.pricingOutput γlim m Γlim R p := by
  exact MaskLimitOperator.limit_pos G hG γ m hγ hm A A.2 γlim hlimKeep hlimOff Γlim
    ⟨hΓlim.1, fun S hS => hΓlim.2.1 S ((G.isProductive_maskSub_iff A).2 hS),
      fun R hR => hΓlim.2.2 R (fun h => hR ((G.isProductive_maskSub_iff A).1 h))⟩
    hΓlimMax

/-- **E-III-16(d), the limit law is subcritical** (III.16(d)). The pricing of the largest
fixed point of the limit operator, read as a law on the rules of `V_div` (a reference into `F`
leaves `V_div`, where the derivation continues under the law of E-III-16(a)–(b)), is
subcritical.

Reading: `γlim`, `Γlim` and the law as in E-III-16(d)'s properness clause. The rules of `V_div` with
their references into `F` deleted are the library layer skeleton `G.layerSkeleton Fset` (III.D9)
over the finite set `Fset` of the rules of `F` (`hF`; `Fset` is a binder so that no decidability
of productivity is assumed); the law on it is the pricing output read at its rules, and
"subcritical" is the library `IsSubcriticalLaw` of that skeleton (spectral radius of the mean matrix
below one). -/
theorem maskLimitOperator_limit_subcritical {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (Fset : Finset V) (hF : ∀ S : V, S ∈ Fset ↔ (G.maskSub A).IsProductive S)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (Γlim : V → ℝ)
    (hΓlim : (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub A).IsProductive S → Γlim S = 0) ∧
      ∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim Γlim p = 0) ∧ Γlim R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
          G.chargedPhiAtShares γlim m Γlim R = Γlim R))
    (hΓlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub A).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub A).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γlim S) :
    (G.layerSkeleton Fset).IsSubcriticalLaw
      (fun (R : {R : V // R ∉ Fset}) (p : (G.layerSkeleton Fset).Production R) =>
        G.pricingOutput γlim m Γlim R.1 p) := by
  exact MaskLimitOperator.limit_subcritical G hG γ m hγ hm A A.2 Fset hF γlim hlimKeep
    hlimOff Γlim ⟨hΓlim.1, fun S hS => hΓlim.2.1 S ((G.isProductive_maskSub_iff A).2 hS),
      fun R hR => hΓlim.2.2 R (fun h => hR ((G.isProductive_maskSub_iff A).1 h))⟩
    hΓlimMax

/-- **E-III-16(d), independence of the kept charges** (III.16(d)). The limits of the
rescaled solved charges and of the rows at the rules of `V_div` do not depend on the charges on
`A`: two positive charges that agree outside `A` give, along their families `g ↦ (γ on A,
g·γ off A)`, the same limit of the rescaled solved charges and the same limit rows at every
rule of `V_div`.

Reading: two positive charges `γ`, `γ'` with `γ = γ'` off `A` (`hagree`) and arbitrary on `A`;
their families `Γ`, `Γ'` and fixed points `Γg`, `Γg'` as in E-III-16(d)'s convergence clause, at the
same shares `m` and the same kept set (so the same `F` and `V_div`). "The same limit" is stated as
the existence of one vector `w` and one assignment `Q` that both families converge to, at every
rule of `V_div` (rescaled solved charges) and every production of such a rule (rows), so the
existence of the limits is part of the clause. -/
theorem maskLimitOperator_limit_indep {V : Type*} [Fintype V] (G : Skeleton V)
    (hG : G.Productive) (γ γ' m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    (A : G.KeptSet)
    (hagree : ∀ (R : V) (p : G.Production R), p ∉ A R → γ R p = γ' R p)
    (Γ Γ' : ℝ → G.ProdFun)
    (hΓkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → Γ g R p = γ R p)
    (hΓoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → Γ g R p = g * γ R p)
    (hΓkeep' : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → Γ' g R p = γ' R p)
    (hΓoff' : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → Γ' g R p = g * γ' R p)
    (Γg Γg' : ℝ → V → ℝ)
    (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (Γ g) m (Γg g))
    (hΓg' : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (Γ' g) m (Γg' g)) :
    ∃ (w : V → ℝ) (Q : G.ProdFun), ∀ R : V, ¬ (G.maskSub A).IsProductive R →
      Tendsto (fun g => Γg g R / g) atTop (𝓝 (w R)) ∧
      Tendsto (fun g => Γg' g R / g) atTop (𝓝 (w R)) ∧
      ∀ p : G.Production R,
        Tendsto (fun g => G.pricingOutput (Γ g) m (Γg g) R p) atTop (𝓝 (Q R p)) ∧
        Tendsto (fun g => G.pricingOutput (Γ' g) m (Γg' g) R p) atTop (𝓝 (Q R p)) := by
  exact MaskLimitOperator.limit_indep G hG γ γ' m hγ hγ' hm A A.2 hagree Γ Γ' hΓkeep hΓoff
    hΓkeep'
    hΓoff' Γg Γg' hΓg hΓg'

/-- **E-III-16(d), witness: one of two stays kept** (III.16(d), and the parenthesis of III.16(c)).
On `R → ⟨R⟩ | ⟨R⟩ | ε` at equal shares, with one stay kept at any charge `a > 0` and the other stay
and the exit priced at `g → ∞`: the rows tend to `(1/3, √2/(3(1 + √2)), √2/3)` and `ρ(M)` to
`1/3 + √2/(3(1 + √2))` (`0.5286…`), below the `2/3` of the reference matrix.

Reading: the skeleton is the library `SlopeGapWitness.skeleton` (productions `0`, `1` the stays, `2`
the exit), the charge `MaskLimitRows.staySplit a g` (`a` on production `0`, `g` on the others); `Γg`
is any family of nonnegative fixed points; `ρ(M)` is `Matrix.realRadius` of the mean matrix of the
output. -/
theorem witness_twoStays_one_kept_limit {a : ℝ} (ha : 0 < a) (Γg : ℝ → Unit → ℝ)
    (hΓg : ∀ g : ℝ, 0 < g → SlopeGapWitness.skeleton.IsNonnegFixedPoint
      (MaskLimitRows.staySplit a g) SlopeGapWitness.skeleton.equalShares (Γg g)) :
    Tendsto (fun g => SlopeGapWitness.skeleton.pricingOutput (MaskLimitRows.staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g) () (0 : Fin 3)) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun g => SlopeGapWitness.skeleton.pricingOutput (MaskLimitRows.staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g) () (1 : Fin 3)) atTop
        (𝓝 (√2 / (3 * (1 + √2)))) ∧
    Tendsto (fun g => SlopeGapWitness.skeleton.pricingOutput (MaskLimitRows.staySplit a g)
      SlopeGapWitness.skeleton.equalShares (Γg g) () (2 : Fin 3)) atTop (𝓝 (√2 / 3)) ∧
    Tendsto (fun g => Matrix.realRadius (SlopeGapWitness.skeleton.meanMat
      (MaskLimitRows.staySplit a g) SlopeGapWitness.skeleton.equalShares (Γg g))) atTop
        (𝓝 (1 / 3 + √2 / (3 * (1 + √2)))) ∧
    1 / 3 + √2 / (3 * (1 + √2)) < 2 / 3 := by
  exact MaskLimitRows.tendsto_oneStay_rows ha Γg hΓg

/-- **E-III-16(d), witness: the branching production kept** (III.16(d)). On `R → ⟨R⟩⟨R⟩ | ε` at
equal shares, with the branching production kept at any charge `a > 0` and the exit priced at
`g → ∞`, the rows tend to `(1/4, 3/4)`.

Reading: the skeleton is the library `BranchingDivergence.treeSkeleton` (production `true` the
branching one, `false` the exit), the charge `MaskLimitRows.branchSplit a g`; `Γg` as in
`witness_twoStays_one_kept_limit`. -/
theorem witness_treeSkeleton_branching_kept_limit {a : ℝ} (ha : 0 < a) (Γg : ℝ → Unit → ℝ)
    (hΓg : ∀ g : ℝ, 0 < g → BranchingDivergence.treeSkeleton.IsNonnegFixedPoint
      (MaskLimitRows.branchSplit a g) BranchingDivergence.treeSkeleton.equalShares (Γg g)) :
    Tendsto (fun g => BranchingDivergence.treeSkeleton.pricingOutput
      (MaskLimitRows.branchSplit a g) BranchingDivergence.treeSkeleton.equalShares (Γg g) () true)
        atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun g => BranchingDivergence.treeSkeleton.pricingOutput
      (MaskLimitRows.branchSplit a g) BranchingDivergence.treeSkeleton.equalShares (Γg g) () false)
        atTop (𝓝 (3 / 4)) := by
  exact MaskLimitRows.tendsto_branching_rows ha Γg hΓg

section StatementsIII25

open MeasureTheory ProbabilityTheory Matrix StoppedPath
open scoped ENNReal NNReal

/-! ### III.25 — the Newton step from below -/

/-- **E-III-25, the matrix `K_x` is the derivative of the reciprocal pricing map** (III.25) at
`1/x`, for a positive state `x` and a positive charge.

Reading: the reciprocal pricing map is `reciprocalPhi γ m`; the matrix `K_x` is
`reciprocalTangentMap γ m x`. -/
theorem hasFDerivAt_reciprocalPhi {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {x : V → ℝ} (hx0 : ∀ S, 0 < x S) :
    HasFDerivAt (reciprocalPhi γ m)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (reciprocalTangentMap γ m x)))
      (fun S => (x S)⁻¹) := by
  exact PricedGrammars.Skeleton.hasFDerivAt_reciprocalPhi hγ hx0

/-- **E-III-25, the two tangent maps differ by diagonal factors** (III.25). At a positive charge and
positive unnormalised shares, `K_x(R,S) = Φ(x)(R)⁻²·D_x(R,S)·x(S)²`, with `D_x` the tangent map of
the pricing map at a nonnegative state `x`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the matrix `K_x` is
`reciprocalTangentMap γ m x`. -/
theorem reciprocalTangentMap_eq {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S)
    (R S : V) :
    reciprocalTangentMap γ m x R S =
      (G.chargedPhiAtShares γ m x R ^ 2)⁻¹ * G.tangentMap γ m x R S * x S ^ 2 := by
  exact PricedGrammars.Skeleton.reciprocalTangentMap_eq hγ hm hx0 R S

/-- **E-III-25(a), the reciprocal tangent map at a subsolution is subcritical** (III.25(a)):
`ρ(K_x) < 1` whenever `0 ≤ x ≤ Φ(x)`, at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the matrix `K_x` is
`reciprocalTangentMap γ m x`; spectral radii are `Matrix.realRadius`; a subsolution `x ≥ 0` has
`x ≤ Φ(x)`. -/
theorem realRadius_reciprocalTangentMap_lt_one {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSubsolution γ m x) :
    Matrix.realRadius (reciprocalTangentMap γ m x) < 1 := by
  exact PricedGrammars.Skeleton.realRadius_reciprocalTangentMap_lt_one hγ hm hx

/-- **E-III-25(a), newton's step from below is again a subsolution** (III.25(a)), at every
subsolution, at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the Newton step from below `x⁻`
is `newtonStepBelow γ m x`; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. -/
theorem isSubsolution_newtonStepBelow {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSubsolution γ m x) :
    G.IsSubsolution γ m (newtonStepBelow γ m x) := by
  exact PricedGrammars.Skeleton.isSubsolution_newtonStepBelow hγ hm hx

/-- **E-III-25(a), one operator step lands below Newton's step from below** (III.25(a)): `Φ(x) ≤ x⁻`
at every subsolution `x`, at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the Newton step from below `x⁻`
is `newtonStepBelow γ m x`; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. -/
theorem chargedPhiAtShares_le_newtonStepBelow {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSubsolution γ m x) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ newtonStepBelow γ m x R := by
  exact PricedGrammars.Skeleton.chargedPhiAtShares_le_newtonStepBelow hγ hm hx R

/-- **E-III-25(a), newton's step from below stays below the solved charge** (III.25(a)): `x⁻ ≤ Γ`,
for a nonnegative fixed point `Γ`, at every subsolution `x`, at a positive charge and positive
unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the Newton step from below `x⁻`
is `newtonStepBelow γ m x`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing
map; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem newtonStepBelow_le {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSubsolution γ m x) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    newtonStepBelow γ m x R ≤ Γ R := by
  exact PricedGrammars.Skeleton.newtonStepBelow_le hγ hm hx hΓ R

/-- **E-III-25(a), the step stands still only at the solved charge** (III.25(a)): at a subsolution
`x`, at a positive charge and positive unnormalised shares, `x⁻ = x` exactly when `x = Γ`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the Newton step from below `x⁻`
is `newtonStepBelow γ m x`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing
map; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem newtonStepBelow_eq_self_iff {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSubsolution γ m x) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    newtonStepBelow γ m x = x ↔ x = Γ := by
  exact PricedGrammars.Skeleton.newtonStepBelow_eq_self_iff hγ hm hx hΓ

/-- **E-III-25(a), the Newton form** (III.25(a)). At a positive charge and positive unnormalised
shares, at a subsolution `x`, with `u = 1/x` (an entry `x(S) = 0` read as `u(S) = 0`):
`1/x⁻ = u − (1 − K_x)⁻¹·(u − G(u))`, `G` the reciprocal pricing map.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the reciprocal pricing map is
`reciprocalPhi γ m`; the matrix `K_x` is `reciprocalTangentMap γ m x`; the Newton step from below
`x⁻` is `newtonStepBelow γ m x`; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. -/
theorem inv_newtonStepBelow_eq_sub {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSubsolution γ m x) (R : V) :
    (newtonStepBelow γ m x R)⁻¹ = (x R)⁻¹ - ((1 - reciprocalTangentMap γ m x)⁻¹ *ᵥ
      fun S => (x S)⁻¹ - reciprocalPhi γ m (fun T => (x T)⁻¹) S) R := by
  exact PricedGrammars.Skeleton.inv_newtonStepBelow_eq_sub hγ hm hx R

/-- **E-III-25(b), where `ρ(K_x) < 1` the step from below is positive at every rule** (III.25(b)),
at every state `x ≥ 0`, at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the matrix `K_x` is
`reciprocalTangentMap γ m x`; the Newton step from below `x⁻` is `newtonStepBelow γ m x`; spectral
radii are `Matrix.realRadius`. -/
theorem newtonStepBelow_pos_of_realRadius_lt_one {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S) (hρ : (reciprocalTangentMap γ m x).realRadius < 1) (R : V) :
    0 < newtonStepBelow γ m x R := by
  exact PricedGrammars.Skeleton.newtonStepBelow_pos_of_realRadius_lt_one hγ hm hx0 hρ R

/-- **E-III-25(b), newton's step from below is a subsolution** (III.25(b)) at every nonnegative
state with `ρ(K_x) < 1`, at a positive charge and positive unnormalised shares. The state itself
need not be a subsolution.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the matrix `K_x` is
`reciprocalTangentMap γ m x`; the Newton step from below `x⁻` is `newtonStepBelow γ m x`; spectral
radii are `Matrix.realRadius`; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. -/
theorem isSubsolution_newtonStepBelow_of_realRadius_lt_one {V : Type*} [Fintype V]
    {G : Skeleton V} {γ m : G.ProdFun} [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S)
    (hρ : (reciprocalTangentMap γ m x).realRadius < 1) :
    G.IsSubsolution γ m (newtonStepBelow γ m x) := by
  exact PricedGrammars.Skeleton.isSubsolution_newtonStepBelow_of_realRadius_lt_one hγ hm hx0 hρ

/-- **E-III-25(b), newton's step from below stays below the solved charge** (III.25(b)) from every
nonnegative state `x` with `ρ(K_x) < 1`, at a positive charge and positive unnormalised shares:
`x⁻ ≤ Γ` for a nonnegative fixed point `Γ`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the matrix `K_x` is
`reciprocalTangentMap γ m x`; the Newton step from below `x⁻` is `newtonStepBelow γ m x`; spectral
radii are `Matrix.realRadius`; the solved charge enters as a nonnegative fixed point `Γ` of the
pricing map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the
pricing equation, which on a productive skeleton is the solved charge. -/
theorem newtonStepBelow_le_of_realRadius_lt_one {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S) (hρ : (reciprocalTangentMap γ m x).realRadius < 1)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    newtonStepBelow γ m x R ≤ Γ R := by
  exact PricedGrammars.Skeleton.newtonStepBelow_le_of_realRadius_lt_one hγ hm hx0 hρ hΓ R

/-- **E-III-25(b), at share scale at most one the reciprocal tangent map is subcritical at every
nonnegative state** (III.25(b)), subsolution or not: `ρ(K_x) < 1` for `x ≥ 0`, at a positive charge
and positive unnormalised shares whose share scale is at most one at every rule.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the matrix `K_x` is
`reciprocalTangentMap γ m x`; spectral radii are `Matrix.realRadius`. -/
theorem realRadius_reciprocalTangentMap_lt_one_of_shareScale_le_one {V : Type*} [Fintype V]
    {G : Skeleton V} {γ m : G.ProdFun} [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hms : ∀ R, G.shareScale m R ≤ 1)
    (hx0 : ∀ S, 0 ≤ x S) :
    Matrix.realRadius (reciprocalTangentMap γ m x) < 1 := by
  exact PricedGrammars.Skeleton.realRadius_reciprocalTangentMap_lt_one_of_shareScale_le_one hγ hm
    hms hx0

/-- **E-III-25(c), the envelope of the step from below, at each rule** (III.25(c)). With
`ξ^bel_R = Γ(R)/x(R) − 1` and `ξ^bel_∞ = max_R ξ^bel_R`, the relative error `Γ(R)/x⁻(R) − 1` is at
most `ξ^bel_R(2ξ^bel_∞ − ξ^bel_R)/(2ξ^bel_∞ + 1)`, for a positive subsolution `x`, at a positive
charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the Newton step from below `x⁻`
is `newtonStepBelow γ m x`; the greatest relative error seen from below, `max_R (Γ(R)/x(R) − 1)`, is
`errorNorm x Γ`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing map; a
subsolution `x ≥ 0` has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem relError_newtonStepBelow_le_onebitEnvelope {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x)
    (hx0 : ∀ S, 0 < x S) (R : V) :
    relError (newtonStepBelow γ m x) Γ R ≤ onebitEnvelope (errorNorm x Γ) (relError x Γ R) := by
  exact PricedGrammars.Skeleton.relError_newtonStepBelow_le_onebitEnvelope hγ hm hΓ hx hx0 R

/-- **E-III-25(c), the rate of the step from below** (III.25(c)): with `ξ^bel_∞` the greatest
relative error of a positive subsolution seen from below, the error after the step is at most
`(ξ^bel_∞)²/(2ξ^bel_∞ + 1)`, which is at most `min(ξ^bel_∞/2, (ξ^bel_∞)²)` and strictly below
`ξ^bel_∞/2` when `ξ^bel_∞ > 0`. The charge is positive and the shares are positive and unnormalised.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the Newton step from below `x⁻`
is `newtonStepBelow γ m x`; the greatest relative error seen from below, `max_R (Γ(R)/x(R) − 1)`, is
`errorNorm x Γ`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing map; a
subsolution `x ≥ 0` has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem errorNorm_newtonStepBelow_le_and_le_min {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x)
    (hx0 : ∀ S, 0 < x S) :
    errorNorm (newtonStepBelow γ m x) Γ ≤ errorNorm x Γ ^ 2 / (2 * errorNorm x Γ + 1) ∧
      errorNorm x Γ ^ 2 / (2 * errorNorm x Γ + 1) ≤ min (errorNorm x Γ / 2) (errorNorm x Γ ^ 2) ∧
      (0 < errorNorm x Γ →
        errorNorm x Γ ^ 2 / (2 * errorNorm x Γ + 1) < errorNorm x Γ / 2) := by
  exact PricedGrammars.Skeleton.errorNorm_newtonStepBelow_le_and_le_min hγ hm hΓ hx hx0

/-- **E-III-25(c), the error of the iteration from below** (III.25(c)) after `j` steps from a
positive subsolution is at most `((1 + 1/ξ^bel_∞)^{2^j} − 1)⁻¹`, `ξ^bel_∞` the error at the start,
at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the iteration from below is
`newtonIterBelow γ m x`; the greatest relative error seen from below, `max_R (Γ(R)/x(R) − 1)`, is
`errorNorm x Γ`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing map; a
subsolution `x ≥ 0` has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem errorNorm_newtonIterBelow_le_inv_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x)
    (hx0 : ∀ S, 0 < x S) (j : ℕ) :
    errorNorm (newtonIterBelow γ m x j) Γ ≤ ((1 + 1 / errorNorm x Γ) ^ (2 ^ j) - 1)⁻¹ := by
  exact PricedGrammars.Skeleton.errorNorm_newtonIterBelow_le_inv_pow hγ hm hΓ hx hx0 j

/-- **E-III-25(c), the step count of the iteration from below** (III.25(c)): from a positive
subsolution with error `ξ^bel_∞`, every index at least `steps(ξ^bel_∞, ε)` has error at most
`ε > 0`, at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the iteration from below is
`newtonIterBelow γ m x`; the greatest relative error seen from below, `max_R (Γ(R)/x(R) − 1)`, is
`errorNorm x Γ`; the step count `steps(ξ^bel_∞, ε)` is `stepCount` at the greatest error and `ε`;
the solved charge enters as a nonnegative fixed point `Γ` of the pricing map; a subsolution `x ≥ 0`
has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of
the pricing equation, which on a productive skeleton is the solved charge. -/
theorem errorNorm_newtonIterBelow_le_of_stepCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x)
    (hx0 : ∀ S, 0 < x S) {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : stepCount (errorNorm x Γ) ε ≤ j) :
    errorNorm (newtonIterBelow γ m x j) Γ ≤ ε := by
  exact PricedGrammars.Skeleton.errorNorm_newtonIterBelow_le_of_stepCount_le hγ hm hΓ hx hx0 hε hj

/-- **E-III-25(d), the iteration from below converges to the solved charge** (III.25(d)), from every
subsolution, the state `0` included, at a positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the iteration from below is
`newtonIterBelow γ m x`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing
map; a subsolution `x ≥ 0` has `x ≤ Φ(x)`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem tendsto_newtonIterBelow {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x) :
    Tendsto (newtonIterBelow γ m x) atTop (𝓝 Γ) := by
  exact PricedGrammars.Skeleton.tendsto_newtonIterBelow hγ hm hΓ hx

/-- **E-III-25(d), the step from the state `0` is one operator step** (III.25(d)). At a positive
charge `0⁻ = Φ(0)`; no sign is asked of the shares.

Reading: the Newton step from below `x⁻` is `newtonStepBelow γ m x`. -/
theorem newtonStepBelow_zero {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    newtonStepBelow γ m (0 : V → ℝ) = G.chargedPhiAtShares γ m 0 := by
  exact PricedGrammars.Skeleton.newtonStepBelow_zero hγ

/-- **E-III-25(d), a start at unnormalised shares** (III.25(d)). At a positive charge and positive
unnormalised shares, `Φ(0)`, the pricing map read at zero solved charges, is a positive subsolution.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; a subsolution `x ≥ 0` has
`x ≤ Φ(x)`. -/
theorem isSubsolution_chargedPhiAtShares_zero {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    G.IsSubsolution γ m (G.chargedPhiAtShares γ m 0) ∧ ∀ R, 0 < G.chargedPhiAtShares γ m 0 R := by
  exact PricedGrammars.Skeleton.isSubsolution_chargedPhiAtShares_zero hγ hm

/-- **E-III-25(d), the step count from the least charge** (III.25(d)). On a productive skeleton with
at least one production, at a positive charge and a share vector, start the iteration from below at
the constant state of the least charge. At a tolerance `0 < ε ≤ 1/2`, every index at least
`depth_max·log₂(n_max(1 + |c|_max)/m_min) + log₂(γ_max/γ_min) + log₂ ln(1/ε) + 3` has relative error
at most `ε`, seen from below.

Reading: `depth_max` is the greatest productive depth, `n_max` the greatest number of productions of
a rule, `|c|_max` the greatest number of references of a production, `m_min` the least share, and
`γ_max`, `γ_min` the greatest and the least charge; the iteration from below is
`newtonIterBelow γ m x`; the greatest relative error seen from below, `max_R (Γ(R)/x(R) − 1)`, is
`errorNorm x Γ`; the solved charge enters as a nonnegative fixed point `Γ` of the pricing map. -/
theorem errorNorm_newtonIterBelow_leastCharge_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} [Nonempty ((R : V) × G.Production R)] (hG : G.Productive)
    (hm : G.IsShareVector m) (hγ : G.IsPositiveCharge γ) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {j : ℕ}
    (hj : ↑G.depthMax * Real.logb 2 (↑G.maxDeg * (1 + ↑G.maxMult) / G.minMult m) +
      Real.logb 2 (G.maxCharge γ / G.leastCharge γ) + Real.logb 2 (Real.log (1 / ε)) + 3 ≤ ↑j) :
    errorNorm (newtonIterBelow γ m (fun _ => G.leastCharge γ) j) Γ ≤ ε := by
  exact PricedGrammars.Skeleton.errorNorm_newtonIterBelow_leastCharge_le hG hm hγ hΓ hε hε2 hj

/-- **E-III-25(e), the two-sided bracket of the solved charge** (III.25(e)). From a subsolution `x`
and a supersolution `y` the two iterations of Newton's step satisfy `x_j ≤ Γ ≤ y_k` at every pair of
indices, the left side increases, the right side decreases, and both converge to `Γ`. The charge is
positive and the shares are positive and unnormalised.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the iteration from below is
`newtonIterBelow γ m x`; the iteration from above is `G.newtonIter γ m y`; the solved charge enters
as a nonnegative fixed point `Γ` of the pricing map; a subsolution `x ≥ 0` has `x ≤ Φ(x)`; a
supersolution `y ≥ 0` has `Φ(y) ≤ y`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem newtonIter_bracket {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x y : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x) (hy : G.IsSupersolution γ m y) :
    (∀ j k, newtonIterBelow γ m x j ≤ Γ ∧ Γ ≤ G.newtonIter γ m y k) ∧
      Monotone (newtonIterBelow γ m x) ∧ Antitone (G.newtonIter γ m y) ∧
      Tendsto (newtonIterBelow γ m x) atTop (𝓝 Γ) ∧ Tendsto (G.newtonIter γ m y) atTop (𝓝 Γ) := by
  exact PricedGrammars.Skeleton.newtonIter_bracket hγ hm hΓ hx hy

/-- **E-III-25(e), the width of the bracket** (III.25(e)). At a positive charge and positive
unnormalised shares, from a positive subsolution `x` and a supersolution `y`: once each side has
made its step count for `ε > 0`, `y_k ≤ (1 + ε)²·x_j` at every rule.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the iteration from below is
`newtonIterBelow γ m x`; the iteration from above is `G.newtonIter γ m y`; the greatest relative
error seen from below, `max_R (Γ(R)/x(R) − 1)`, is `errorNorm x Γ`; the greatest relative error of
`y`, `max_R (y(R)/Γ(R) − 1)`, is `errorNorm Γ y`; the step count of a side is `stepCount` at its
greatest error at the start and `ε`; the solved charge enters as a nonnegative fixed point `Γ` of
the pricing map; a subsolution `x ≥ 0` has `x ≤ Φ(x)`; a supersolution `y ≥ 0` has `Φ(y) ≤ y`.
Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the pricing
equation, which on a productive skeleton is the solved charge. -/
theorem newtonIter_le_mul_newtonIterBelow {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x y : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x) (hy : G.IsSupersolution γ m y)
    (hx0 : ∀ S, 0 < x S) {ε : ℝ} (hε : 0 < ε) {j k : ℕ} (hj : stepCount (errorNorm x Γ) ε ≤ j)
    (hk : stepCount (errorNorm Γ y) ε ≤ k) (R : V) :
    G.newtonIter γ m y k R ≤ (1 + ε) ^ 2 * newtonIterBelow γ m x j R := by
  exact PricedGrammars.Skeleton.newtonIter_le_mul_newtonIterBelow hγ hm hΓ hx hy hx0 hε hj hk R

/-- **E-III-25(f), at the solved charge the policy read at the state is the solved policy**
(III.25(f)), at a positive charge.

Reading: the solved policy `θ*` is `solvedPolicy γ hγ` at the solved charge; the policy of descents
read at a state is `statePolicy`; the solved charge enters as a nonnegative fixed point `Γ` of the
pricing map. Widened: the skeleton need not be productive; `Γ` is any nonnegative fixed point of the
pricing equation, which on a productive skeleton is the solved charge. -/
theorem statePolicy_eq_solvedPolicy {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    statePolicy hγ hΓ.1 = solvedPolicy γ hγ hΓ := by
  exact PricedGrammars.Skeleton.statePolicy_eq_solvedPolicy hγ hΓ

/-- **E-III-25(f), the step from below is the reciprocal of a conductance** (III.25(f)): at a
subsolution `x`, the conductance of the policy of descents read at `x` is `1/x⁻`, at a positive
charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the conductance `C_θ` is
`G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; the policy of descents read at
a state is `statePolicy`; the Newton step from below `x⁻` is `newtonStepBelow γ m x`; a subsolution
`x ≥ 0` has `x ≤ Φ(x)`. -/
theorem conductance_statePolicy {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSubsolution γ m x) (R : V) :
    G.conductance γ m (statePolicy hγ hx.1) R = ENNReal.ofReal ((newtonStepBelow γ m x R)⁻¹) := by
  exact PricedGrammars.Skeleton.conductance_statePolicy hγ hm hx R

/-- **E-III-25(f), the Newton step from above is an energy** (III.25(f)): at a nonnegative state `x`
whose tangent map has spectral radius below one, the energy of the law read at `x` is `x⁺`, at a
positive charge and positive unnormalised shares.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the energy `E_Q` is
`G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`; the law read at a state is
`stateLaw γ m`; spectral radii are `Matrix.realRadius`. -/
theorem energy_stateLaw {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    [DecidableEq V] (hρ : (G.tangentMap γ m x).realRadius < 1) (R : V) :
    G.energy (stateLaw γ m x) γ m R = ENNReal.ofReal (G.newtonStep γ m x R) := by
  exact PricedGrammars.Skeleton.energy_stateLaw hγ hm hx hρ R

/-- **E-III-25(f), the bracket of one step on each side, as a conductance and an energy**
(III.25(f)). At a positive charge and positive unnormalised shares, at a subsolution `x` and a
supersolution `y`, `Φ(x) ≤ 1/C_{θ_x} ≤ Γ ≤ E_{Q_y} ≤ Φ(y)`, with `θ_x` the policy of descents read
at `x` and `Q_y` the law read at `y`.

Reading: positive unnormalised shares are `G.IsUnnormalizedShares`; the energy `E_Q` is
`G.energy Q γ m`, the least solution of the energy system in `[0, ∞]`; the conductance `C_θ` is
`G.conductance γ m θ`, the least solution of its system in `[0, ∞]`; the law read at a state is
`stateLaw γ m`; the policy of descents read at a state is `statePolicy`; the solved charge enters as
a nonnegative fixed point `Γ` of the pricing map; a subsolution `x ≥ 0` has `x ≤ Φ(x)`; a
supersolution `y ≥ 0` has `Φ(y) ≤ y`. Widened: the skeleton need not be productive; `Γ` is any
nonnegative fixed point of the pricing equation, which on a productive skeleton is the solved
charge. -/
theorem inv_conductance_le_and_le_energy {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x y : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSubsolution γ m x) (hy : G.IsSupersolution γ m y)
    (R : V) :
    ENNReal.ofReal (G.chargedPhiAtShares γ m x R) ≤
        (G.conductance γ m (statePolicy hγ hx.1) R)⁻¹ ∧
      (G.conductance γ m (statePolicy hγ hx.1) R)⁻¹ ≤ ENNReal.ofReal (Γ R) ∧
      ENNReal.ofReal (Γ R) ≤ G.energy (stateLaw γ m y) γ m R ∧
      G.energy (stateLaw γ m y) γ m R ≤ ENNReal.ofReal (G.chargedPhiAtShares γ m y R) := by
  exact PricedGrammars.Skeleton.inv_conductance_le_and_le_energy hγ hm hΓ hx hy R

open NewtonFromBelowWitness PathRuleSpreadWitness in
/-- **E-III-25, witness W-III.25: above share scale one the reciprocal tangent map can be
supercritical** (III.25, W-III.25). On `A → ⟨A⟩ | ε` at the unit charge, both shares `4`:
`ρ(K_x) > 1` at the state `x = 9`.

Reading: the grammar is `stayRule 1`, with the constant functions `charge`, `shares` and `state`;
the matrix `K_x` is `reciprocalTangentMap γ m x`; spectral radii are `Matrix.realRadius`. -/
theorem witness_stayRule_one_lt_realRadius :
    1 < (reciprocalTangentMap charge shares state).realRadius := by
  exact PricedGrammars.NewtonFromBelowWitness.one_lt_realRadius

open NewtonFromBelowWitness PathRuleSpreadWitness in
/-- **E-III-25, witness W-III.25: the step from such a state can be negative** (III.25, W-III.25).
On `A → ⟨A⟩ | ε` at the unit charge, both shares `4`: `x⁻ < 0` at the state `x = 9`.

Reading: the grammar is `stayRule 1`, with the constant functions `charge`, `shares` and `state`;
the Newton step from below `x⁻` is `newtonStepBelow γ m x`. -/
theorem witness_stayRule_newtonStepBelow_neg :
    newtonStepBelow charge shares state () < 0 := by
  exact PricedGrammars.NewtonFromBelowWitness.newtonStepBelow_neg

/-- **E-III-25, witness W-III.25′: where the constant start fails** (III.25, W-III.25′). At a rule
without references whose shares sum to more than its number of productions and whose productions all
carry the charge `c > 0`, the constant state `c` is not a subsolution.

Reading: a subsolution `x ≥ 0` has `x ≤ Φ(x)`. -/
theorem not_isSubsolution_const_of_lt_sum {V : Type*} [Fintype V] {G : Skeleton V}
    {γ m : G.ProdFun} {R : V} {c : ℝ} (hc : 0 < c)
    (href : ∀ (p : G.Production R) (S : V), G.mult R p S = 0)
    (hcR : ∀ (p : G.Production R), γ R p = c) (hsum : (G.n R : ℝ) < ∑ p, m R p) :
    ¬ G.IsSubsolution γ m fun _ => c := by
  exact PricedGrammars.Skeleton.not_isSubsolution_const_of_lt_sum hc href hcR hsum

end StatementsIII25

/-! ### III.M1 — supporting mathematics: the square roots of distinct primes -/

/-- **E-III-M1** (III.M1, the square roots of distinct primes). For a finite set `S` of primes,
the subfield of `ℝ` generated over `ℚ` by the square roots `√p`, `p ∈ S`, has degree `2^{|S|}`
over `ℚ`.

Reading: `S` is a `Finset ℕ` whose members are prime (`hS`); the subfield is the intermediate
field `IntermediateField.adjoin ℚ` of `ℝ` over `ℚ` generated by the image of `S` under
`p ↦ √p`, and its degree is `Module.finrank ℚ`. -/
theorem finrank_adjoin_sqrt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Module.finrank ℚ
        (IntermediateField.adjoin ℚ ((fun p : ℕ => √(p : ℝ)) '' (S : Set ℕ))) = 2 ^ S.card := by
  exact IntermediateField.finrank_adjoin_sqrt_primes S hS

open IntermediateField in
/-- **E-III-M1(b)** (III.M1(b), the sum is a primitive element). For every finite set `S` of
natural numbers, `Σ_{p∈S} √p` generates over `ℚ` the field generated by the `√p`, `p ∈ S`; when
`S` is a set of primes its minimal polynomial over `ℚ` has degree `2^{|S|}`.

Reading: `S` is a `Finset ℕ`; the fields are intermediate fields of `ℝ` over `ℚ`, `ℚ⟮x⟯` the field
generated by `x` and `IntermediateField.adjoin ℚ` the field generated by the image of `S` under
`p ↦ √p`; the degree of the minimal polynomial is its `natDegree`. -/
theorem adjoin_simple_sum_sqrt_natDegree_minpoly (S : Finset ℕ) :
    ℚ⟮∑ p ∈ S, √(p : ℝ)⟯ =
        IntermediateField.adjoin ℚ ((fun p : ℕ => √(p : ℝ)) '' (S : Set ℕ)) ∧
      ((∀ p ∈ S, p.Prime) → (minpoly ℚ (∑ p ∈ S, √(p : ℝ))).natDegree = 2 ^ S.card) := by
  exact ⟨IntermediateField.adjoin_simple_sum_sqrt S, minpoly.natDegree_sum_sqrt_primes S⟩

/-- **E-III-M2(a)** (III.M2(a), an irreducible quintic with two to four real roots). Let `Ψ` be a
polynomial over `ℚ`, irreducible, of degree five, with at least two and at most four real roots.
In every field containing `ℚ`, no root of `Ψ` is expressible by radicals over `ℚ`.

Reading: `Ψ` is `q : Polynomial ℚ`; "real roots" counts the distinct roots in `ℝ`,
`Fintype.card (q.rootSet ℝ)`; a field containing `ℚ` is `E` with `[Field E] [Algebra ℚ E]`; a root
is `x : E` with `aeval x q = 0`; "by radicals" is membership in `solvableByRad ℚ E`. -/
theorem notMem_solvableByRad_of_natDegree_eq_five {q : Polynomial ℚ} (hq : Irreducible q)
    (h5 : q.natDegree = 5) (h2 : 2 ≤ Fintype.card (q.rootSet ℝ))
    (h4 : Fintype.card (q.rootSet ℝ) ≤ 4) {E : Type*} [Field E] [Algebra ℚ E] {x : E}
    (hx : Polynomial.aeval x q = 0) : x ∉ solvableByRad ℚ E := by
  exact Polynomial.notMem_solvableByRad_of_natDegree_eq_five hq h5 h2 h4 hx

/-- **E-III-M2(b)** (III.M2(b), real roots by derivatives). Let `Ψ` have coefficients in a
commutative ring with a ring map to `ℝ`. For every `k`, the number of distinct real roots of `Ψ`
is at most the number of distinct real roots of its `k`-th derivative plus `k`; it is at most `k`
when the `k`-th derivative has no real root.

Reading: the ring is `F` with `[CommRing F] [Algebra F ℝ]`, `Ψ` is `q : Polynomial F`; the number
of distinct real roots is `Fintype.card (q.rootSet ℝ)`; the `k`-th derivative is
`Polynomial.derivative^[k] q`; "no real root" is a nonzero value at every real `x`. -/
theorem card_rootSet_le_iterate_derivative {F : Type*} [CommRing F] [Algebra F ℝ]
    (q : Polynomial F) (k : ℕ) :
    Fintype.card (q.rootSet ℝ) ≤
        Fintype.card ((Polynomial.derivative^[k] q).rootSet ℝ) + k ∧
      ((∀ x : ℝ, Polynomial.aeval x (Polynomial.derivative^[k] q) ≠ 0) →
        Fintype.card (q.rootSet ℝ) ≤ k) := by
  exact ⟨Polynomial.card_rootSet_le_card_rootSet_iterate_derivative_add q k,
    Polynomial.card_rootSet_le_of_forall_aeval_iterate_derivative_ne_zero q k⟩

/-- **E-III-M2(c)** (III.M2(c), the prime-degree symmetric-group criterion). Let `Ψ` be a
polynomial over `ℚ`, irreducible, of prime degree, with at least one and at most three non-real
complex roots. Then the Galois group of
`Ψ` acts on the complex roots of `Ψ` as the full symmetric group.

Reading: `Ψ` is `q : Polynomial ℚ`; the counts of distinct real and complex roots are
`Fintype.card (q.rootSet ℝ)` and `Fintype.card (q.rootSet ℂ)`, so "between one and three non-real
roots" is `card ℝ + 1 ≤ card ℂ ≤ card ℝ + 3`; "acts as the full symmetric group" is the
bijectivity of the action map `Polynomial.Gal.galActionHom q ℂ` from the Galois group to the
permutations of the complex roots, at Mathlib's splitting instance `Polynomial.Gal.splits_ℚ_ℂ`
(named explicitly in the statement).

*Name:* prime-degree symmetric-group criterion. -/
theorem galActionHom_bijective_of_prime_degree {q : Polynomial ℚ} (hq : Irreducible q)
    (hdeg : q.natDegree.Prime)
    (h1 : Fintype.card (q.rootSet ℝ) + 1 ≤ Fintype.card (q.rootSet ℂ))
    (h3 : Fintype.card (q.rootSet ℂ) ≤ Fintype.card (q.rootSet ℝ) + 3) :
    Function.Bijective (@Polynomial.Gal.galActionHom ℚ _ q ℂ _ _ Polynomial.Gal.splits_ℚ_ℂ) := by
  exact Polynomial.Gal.galActionHom_bijective_of_prime_degree' hq hdeg h1 h3

/-- **E-III-M2(d)** (III.M2(d), from radicals to a solvable group). Let `E` be a field containing
the field `F`, let `x ∈ E` be expressible by radicals over `F`, and let `Ψ` be a polynomial over
`F`, irreducible, with `x` as a root. Then the Galois group of `Ψ` over `F` is solvable.

Reading: a field containing `F` is `E` with `[Field E] [Algebra F E]`; "expressible by radicals
over `F`" is membership in `solvableByRad F E`; `Ψ` is `q : Polynomial F`; its Galois group is
`q.Gal`.

*Name:* Galois's theorem, in its direction from radicals to a solvable group. -/
theorem isSolvable_gal_of_irreducible {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E}
    (hx : x ∈ solvableByRad F E) {q : Polynomial F} (hq : Irreducible q)
    (hroot : Polynomial.aeval x q = 0) : Group.IsSolvable q.Gal := by
  exact _root_.isSolvable_gal_of_irreducible hx hq hroot

/-- **E-III-M2(e)** (III.M2(e), real roots and the derivative). Let `Ψ` have coefficients in a
commutative ring with a ring map to `ℝ`. The number of distinct real roots of `Ψ` is at most the
number of distinct real roots of its derivative plus one.

Reading: the ring is `F` with `[CommRing F] [Algebra F ℝ]`, `Ψ` is `q : Polynomial F`; the number of
distinct real roots is `Fintype.card (q.rootSet ℝ)`; the derivative is `Polynomial.derivative q`.

*Name:* Rolle's theorem, in its root-count form. -/
theorem card_rootSet_le_derivative {F : Type*} [CommRing F] [Algebra F ℝ] (q : Polynomial F) :
    Fintype.card (q.rootSet ℝ) ≤ Fintype.card ((Polynomial.derivative q).rootSet ℝ) + 1 := by
  exact Polynomial.card_rootSet_le_derivative q

/-- **E-III-M2(f)** (III.M2(f), irreducibility at a prime ideal). Let `Ψ` be a polynomial of
positive degree over an integral domain `A`, primitive, and let `𝔭` be a prime ideal of `A` that
does not contain the leading coefficient of `Ψ`, contains every other coefficient, and whose square
does not contain the constant coefficient. Then `Ψ` is irreducible over `A`.

Reading: `A` is `R` with `[CommRing R] [IsDomain R]`, `Ψ` is `f : Polynomial R`, `𝔭` is
`P : Ideal R`; "every other coefficient" is `f.coeff n` at every `n` below the degree; "primitive"
is `f.IsPrimitive` (the only constants dividing `f` are units).

*Name:* Eisenstein's criterion. -/
theorem irreducible_of_eisenstein_criterion {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} {P : Ideal R} (hP : P.IsPrime) (hlead : f.leadingCoeff ∉ P)
    (hcoeff : ∀ n : ℕ, (n : WithBot ℕ) < f.degree → f.coeff n ∈ P) (hdeg : 0 < f.degree)
    (h0 : f.coeff 0 ∉ P ^ 2) (hprim : f.IsPrimitive) : Irreducible f := by
  exact Polynomial.irreducible_of_eisenstein_criterion hP hlead hcoeff hdeg h0 hprim

/-- **E-III-M2(g)** (III.M2(g), from the integers to the rationals). Let `Ψ` be a primitive
polynomial with integer coefficients. Then `Ψ` is irreducible over `ℤ` if and only if it is
irreducible over `ℚ`.

Reading: `Ψ` is `p : Polynomial ℤ`, primitive (`p.IsPrimitive`); `Ψ` over `ℚ` is its image
`p.map (Int.castRingHom ℚ)`.

*Name:* Gauss's lemma. -/
theorem irreducible_iff_irreducible_map_cast {p : Polynomial ℤ} (hp : p.IsPrimitive) :
    Irreducible p ↔ Irreducible (p.map (Int.castRingHom ℚ)) := by
  exact Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp

/-- **E-III-M3(a)** (III.M3(a), a partial-fraction form with positive rational coefficients). Let
`Ψ` be a polynomial over `ℚ` that factors over `ℝ` as `ℓ (X − z) Π_i (X − ζ_i)`, with `ℓ ≠ 0`
rational, `z > 0`, and finitely many `ζ_i`, distinct and negative. Then there are rationals
`a_0 > 0`, `b_i > 0` and `e_i > 0` with `Σ_i e_i < 1` and `1/z = a_0 + Σ_i e_i/(z + b_i)`.

Reading: `Ψ` is `P : Polynomial ℚ`, `ℓ` is `L : ℚ`; the `ζ_i` are `t : ι → ℝ` over a
finite type `ι`, distinct (`t` injective) and negative; the factorisation is that of `P` mapped to
`ℝ`; `a_0`, `b_i`, `e_i` are `c : ℚ`, `β i`, `w i`. -/
theorem exists_rat_inv_eq_add_sum_div_add_sum_lt_one {ι : Type*} [Fintype ι] {P : Polynomial ℚ}
    {L : ℚ} (hL : L ≠ 0) {z : ℝ} (hz : 0 < z) {t : ι → ℝ} (ht : Function.Injective t)
    (hneg : ∀ i, t i < 0)
    (hP : P.map (algebraMap ℚ ℝ) = Polynomial.C (L : ℝ) *
      ((Polynomial.X - Polynomial.C z) * ∏ i, (Polynomial.X - Polynomial.C (t i)))) :
    ∃ (c : ℚ) (β w : ι → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧
      z⁻¹ = c + ∑ i, (w i : ℝ) / (z + β i) := by
  exact Polynomial.exists_rat_inv_eq_add_sum_div_add_sum_lt_one hL hz ht hneg hP

/-- **E-III-M3(b)** (III.M3(b), from the minimal polynomial, with the count of poles). Let `y > 0`
be a real number algebraic over `ℚ`, `Ψ` its minimal polynomial over `ℚ`, and let every complex
root of `Ψ` be real and either negative or `y` itself. Then, with `k + 1` the degree of `Ψ`, there
are rationals `a_0 > 0`, `b_i > 0` and `e_i > 0` (`i < k`) with `Σ_i e_i < 1` and
`1/y = a_0 + Σ_i e_i/(y + b_i)`.

Reading: algebraic over `ℚ` is `IsIntegral ℚ y`; `Ψ` is `minpoly ℚ y`, its degree `natDegree`; a
complex root is a `z : ℂ` with `aeval z Ψ = 0`, real is `z.im = 0`, negative is `z.re < 0`, and `y`
itself is `z = ↑y`; `a_0`, `b_i`, `e_i` are `c : ℚ`, `β i`, `w i` over `Fin k`. -/
theorem exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly_card {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 →
      z.im = 0 ∧ (z.re < 0 ∨ z = (y : ℂ))) :
    ∃ (k : ℕ) (c : ℚ) (β w : Fin k → ℚ), k + 1 = (minpoly ℚ y).natDegree ∧ 0 < c ∧
      (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧
      y⁻¹ = c + ∑ i, (w i : ℝ) / (y + β i) := by
  exact Polynomial.exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly_card hy hint hconj

/-- **E-III-M3(c)** (III.M3(c), every root real: after a rational Möbius map). Let `y > 0` be a
real number algebraic over `ℚ` whose minimal polynomial over `ℚ` has only real complex roots. Then
there are rationals `0 < p < q` and a real `z > 0` with `y = (q z + p)/(z + 1)`, and rationals
`a_0 > 0`, `b_i > 0` and `e_i > 0` (finitely many `i`) with `Σ_i e_i < 1` and
`1/z = a_0 + Σ_i e_i/(z + b_i)`.

Reading: as in (b); the finitely many `i` are `Fin k` for some `k`. -/
theorem exists_rat_mobius_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly {y : ℝ} (hy : 0 < y)
    (hint : IsIntegral ℚ y)
    (hreal : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0) :
    ∃ (p q : ℚ) (z : ℝ), 0 < p ∧ p < q ∧ 0 < z ∧ y = (q * z + p) / (z + 1) ∧
      ∃ (k : ℕ) (c : ℚ) (β w : Fin k → ℚ), 0 < c ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i < 1 ∧ z⁻¹ = c + ∑ i, (w i : ℝ) / (z + β i) := by
  exact Polynomial.exists_rat_mobius_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly hy hint hreal

/-! ### III.M80 — supporting mathematics: a common algebraic zero is found by search -/

/-- **E-III-M80(a)** (III.M80(a), one bracketed root). For a finite set `T` of real numbers
algebraic over `ℚ` there are a real `θ` with `0 < θ < 1` and a rational polynomial `p` with
`p(0) < 0 < p(1)` and `p(θ) = 0` that divides every rational polynomial vanishing at `θ`, such that
every number of `T` is the value at `θ` of a rational polynomial.

Reading: algebraic is `IsAlgebraic ℚ`; the value of a rational polynomial at a real number is
`Polynomial.aeval`. -/
theorem exists_bracketed_root_of_isAlgebraic (T : Finset ℝ) (hT : ∀ x ∈ T, IsAlgebraic ℚ x) :
    ∃ (θ : ℝ) (p : Polynomial ℚ), (0 < θ ∧ θ < 1) ∧ p.eval 0 < 0 ∧ 0 < p.eval 1 ∧
      Polynomial.aeval θ p = 0 ∧
      (∀ f : Polynomial ℚ, Polynomial.aeval θ f = 0 → p ∣ f) ∧
        ∀ x ∈ T, ∃ f : Polynomial ℚ, Polynomial.aeval θ f = x := by
  exact Polynomial.exists_bracketed_root_of_isAlgebraic T hT

/-- **E-III-M80(b)** (III.M80(b), a common zero is found by search). "The polynomials on the list
have a common real zero all of whose coordinates are algebraic over `ℚ`" is semi-decided: a machine
stops exactly at the finite lists of polynomials with rational coefficients that have one.

Reading: a polynomial is a code `f : RatPolyCode`, a list of terms, each a code of its coefficient
with the list of the numbers of its variables; a zero is an assignment `x : ℕ → ℝ` of the variables
`X 0, X 1, …`; "semi-decided" is Mathlib's `REPred` over all lists. -/
theorem rePred_exists_isAlgebraic_zero : REPred fun E : List RatPolyCode ↦
    ∃ x : ℕ → ℝ, (∀ i, IsAlgebraic ℚ (x i)) ∧
      ∀ f ∈ E, MvPolynomial.aeval x f.toMvPolynomial = 0 := by
  exact RatPolyCode.rePred_exists_isAlgebraic_zero

end PricedGrammars.Book.ChapterIII
