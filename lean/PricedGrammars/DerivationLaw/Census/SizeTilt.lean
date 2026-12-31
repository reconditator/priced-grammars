/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct
import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The size tilt, the Boltzmann law and its tuned parameter, over the normalised rows of a positive
  weighting

For rows `Q` on a grammar and a parameter `x > 0`, the *size transform* `Z^x_R = Σ_τ x^{|τ|}·Q(τ)`
(`BranchingGap.sizeTransform`, `|τ|` the number of production applications) is the normaliser of the
*size tilt*: the law on the derivations from `R` giving `τ` the mass `x^{|τ|}·Q(τ)/Z^x_R`. Its rows
are `Q(p|R)·x·Π_S (Z^x_S)^{c_p(S)}/Z^x_R`. At the unit charge (`Q ≡ 1`) the transform is the
counting series `C_R(x) = Σ_τ x^{|τ|}`, and the size tilt is the Boltzmann law at parameter `x`:
every derivation of a given size equally likely. This module names the objects a statement about the
size tilt reads, and certifies that they mean what they say.

* The *normalised rows* `ω(p) / Σ_{q ∈ R} ω(q)` of a weighted grammar (`normalizeRows`), which
  attaches a positive number `ω(p)` to every production with no requirement that the numbers of a
  rule sum to one: at positive weights they are a proper, strictly positive law, the hypothesis
  under which the chart reads off the share vector of an external law (and refuses the law when it
  is not subcritical).

* The *radius of convergence* of the size transform of `Q` from `s` (the wall): the supremum of the
  positive parameters at which the transform from `s` is finite (at the unit charge, the singular
  point of the counting series).
* The *size-tilt rows* and the *expected size* of the size tilt, in `[0, ∞]`, meaningful at the
  radius of convergence itself.
* The *named rows* of a nonnegative weighted grammar `ω`: `ω(p)·Π_S Z_S^{c_p(S)}/Z_R`
  with `Z_R = Σ_τ Π ω` the weighted series (the size transform at parameter one).
* The *tuned Boltzmann parameter*: the parameter, at most the singular point, whose Boltzmann law
  has expected size the smaller of the expected size of the equal-share pricing at the unit charge
  and the supremum of the Boltzmann expected sizes below the singular point; and its share vector,
  read off by the chart from the Boltzmann rows at that parameter, at the unit charge.
* *Agreement within sizes*: rows `Q` agree with rows `P` within every size from `R` when the ratio
  of their derivation likelihoods depends on the size alone.

## Main definitions

* `Skeleton.sizeWall` — the radius of convergence (the wall) of the size transform of rows from a
  rule, in `[0, ∞]`.
* `Skeleton.sizeTiltRows` — the size-tilt rows.
* `Skeleton.sizeTiltExpectedSize` — the expected size of the size tilt, in `[0, ∞]`.
* `Skeleton.namedRows` — the rows of the named law of a weighted grammar.
* `Skeleton.boltzmannTargetSize` — the target expected size of the Boltzmann tuning.
* `Skeleton.boltzmannParameter` — the tuned Boltzmann parameter.
* `Skeleton.boltzmannShares` — its share vector at the unit charge.
* `Skeleton.AgreeWithinSizes` — agreement of two row assignments within every size.

## Main results

### Normalised rows of a positive weighting

* `Skeleton.isProperLaw_normalizeRows`, `Skeleton.isPositiveLaw_normalizeRows` — the
  normalised rows of positive weights are a proper, strictly positive law.

### The size transform and the size tilt

* `Skeleton.Derivation.prob_unitCharge` — every derivation has likelihood one under the unit charge;
  `BranchingGap.sizeTransform_unitCharge` — the size transform at the unit charge is the counting
  series `Σ_τ x^{|τ|}`; `Skeleton.accumulatedCharge_unitCharge` — the accumulated unit charge of a
  derivation is its size.
* `BranchingGap.sizeTransform_one` — the size transform at parameter one is the weighted series
  `Σ_τ Π ω`; `BranchingGap.sizeTransform_const_mul` — scaling the rows is scaling the parameter;
  `BranchingGap.sizeTransform_le_of_supersolution` — the transform is the least supersolution of its
  root split, so the weighted series is the least solution of `Z_R = Σ_p ω(p)·Π_S Z_S^{c_p(S)}`;
  `BranchingGap.sizeTransform_eq_mgf` — at proper rows it is the size generating function of the
  rows' law.
* `Skeleton.Derivation.prob_tiltProb` — the likelihood of a derivation under tilted rows
  telescopes to `z^{|τ|}·prob(τ)/Z_R`; `Skeleton.prob_sizeTiltRows`,
  `Skeleton.prob_namedRows`, `Skeleton.prob_sizeTiltRows_unitCharge` — the
  derivation masses of the size tilt, of the named-law reading and of the Boltzmann law.
* `Skeleton.prob_sizeTiltRows_of_ne_top`,
  `Skeleton.tsum_ofReal_prob_sizeTiltRows_of_ne_top` — at nonnegative rows and `x > 0`, the
  derivation masses of the size tilt from a rule of finite transform, with no hypothesis at the
  other rules; they sum to one where the transform is also nonzero.
* `Skeleton.sizeTiltRows_eq_zero_of_eq_zero` — the size tilt vanishes where its rows do.
* `Skeleton.sum_sizeTiltRows` — on a grammar the size-tilt rows sum to one
  wherever the transform is finite and nonzero.
* `Skeleton.sizeTiltRows_eq_namedRows`,
  `Skeleton.sizeTiltRows_unitCharge_eq_namedRows` — the size tilt at `x` is the
  named law of the rows scaled by `x`; the Boltzmann rows at `x` are the reading
  of the constant weight `x`.
* `Skeleton.sizeTransform_ne_top_of_lt_sizeWall`,
  `Skeleton.sizeTransform_eq_top_of_sizeWall_lt` — the two sides of the radius of convergence.
* `Skeleton.sizeTiltExpectedSize_eq_tsum` — the expected size is the mean size under the
  derivation masses of the size-tilt rows; `Skeleton.sizeTiltExpectedSize_of_eq_top` — its
  junk value beyond the radius of convergence.
### The Boltzmann law and its tuned parameter

* `Skeleton.boltzmannParameter_spec`, `Skeleton.boltzmannParameter_of_subsingleton`,
  `Skeleton.boltzmannParameter_pos` — what the tuned parameter is.
* `Skeleton.one_lt_sizeWall` — the radius of convergence of a proper subcritical law is above one;
  `Skeleton.one_le_sizeWall` — it is at least one.
* `Skeleton.sizeTransform_ne_top_of_start` — on a productive grammar, preconditioned at the start, a
  transform of strictly positive rows finite at the start is finite at every rule, at a positive
  parameter.
* `Skeleton.sizeTransform_sizeTiltRows` — where the transform is finite and nonzero at every rule,
  the transform of the size tilt at `z` is `Z(x·z)/Z(x)`.
* `Skeleton.isProperLaw_sizeTiltRows`, `Skeleton.isPositiveLaw_sizeTiltRows`,
  `Skeleton.tsum_ofReal_prob_sizeTiltRows` — at strictly positive rows and a positive parameter,
  where the transform is finite and nonzero at every rule, the size tilt is a proper, strictly
  positive law of total mass one.
* `Skeleton.not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq` — on a productive grammar
  preconditioned at the start, at strictly positive rows whose radius of convergence is positive and
  whose transform from the start is finite there, the size tilt at the radius of convergence is not
  subcritical.
* `Skeleton.sizeWall_unitCharge_pos`, `Skeleton.sizeWall_eq_top_of_subsingleton`,
  `Skeleton.finite_derivation_of_sizeWall_eq_top` — the singular point of the counting
  series is positive, infinite when the derivations from the start have one size, and infinite
  only when they are finitely many.
* `Skeleton.not_safe_sizeTiltRows_of_sizeWall_eq`,
  `Skeleton.not_safe_sizeTiltRows_unitCharge_of_sizeWall_eq` — on a productive skeleton
  preconditioned at the start, the size tilt at the radius of convergence is not both subcritical
  and of finite transform from the start, at proper strictly positive subcritical rows and at the
  unit charge.
* `Skeleton.namedRows_const_eq_sizeTiltRows_unitCharge` — the size tilt of the unit charge
  at a positive parameter is the named law of the constant weight.
* `Skeleton.sizeTransform_ne_top_of_lt_sizeWall_of_isPositiveLaw` — below the radius of convergence
  of a strictly positive law, the transform is finite at every rule.

## Modeling decisions

* **Parameter units, `[0, ∞]` values.** Every parameter is the real `x` (not its logarithm), read
  through `ENNReal.ofReal`, so a nonpositive `x` behaves as `0`. The radius of convergence, the
  transforms and the expected size live in `[0, ∞]` and carry `∞` honestly; the size-tilt rows read
  the transforms through `toReal`, so they are meaningful exactly where the transforms are finite.
* **Rows name a law; the share vector is what is installed.** The size-tilt rows, the Boltzmann rows
  and the named rows are formed from other rows only to NAME a target law. The object
  the pricing installs is the share vector `chartInv γ` of those rows at a charge `γ` (for the tuned
  Boltzmann law, `boltzmannShares`, at the unit charge), whose pricing outputs the named law when
  that law is proper, strictly positive and subcritical (the chart theorems); no row of a
  pricing is edited here.
* **A weighted input is read, never installed.** The weights `ω` are an external datum; the
  objects of the pricing are the charge, the shares and the solved charges. The normalised rows
  are handed to the chart, which reads off their shares, and the law reappears only as the pricing
  output at those shares. Positivity is a hypothesis on `ω`, `∀ R p, 0 < ω R p`: the normalised
  rows are then strictly positive, so the support of the read law is the whole skeleton and no
  preconditioning of a support is needed. Two weighted inputs that differ by a positive factor on
  each rule have the same normalised rows by the formula.
* **Subcriticality is the predicate** `IsSubcriticalLaw` (spectral radius of the mean matrix below
  one, read in the complexification).
* **The tuned parameter is chosen, not solved.** `boltzmannParameter` returns the value `1` when
  every derivation from the start has one size (every parameter then gives the same law), and
  otherwise a parameter in `(0, ρ]` whose Boltzmann expected size is the target, when one
  exists. Existence and uniqueness are theorems about the grammar, not part of the definition.
* **Agreement within sizes is read on likelihoods.** `AgreeWithinSizes P Q R` asks for one factor
  per size with `Q(τ) = f_{|τ|}·P(τ)` on every derivation from `R`; at proper strictly positive
  rows this is agreement of the within-size conditional laws.

## Scope

* At strictly positive rows and a positive parameter, where the transform is finite and nonzero at
  every rule, the size tilt is proved proper, strictly positive and of total mass one, and at the
  radius of convergence it is proved not subcritical; finiteness at every rule is read off
  finiteness at the start only on a productive grammar, preconditioned at the start. The row sums
  are proved only where the transform is finite and nonzero. From a single rule, at nonnegative rows
  and `x > 0`, the derivation masses need finiteness there only and their total one needs finiteness
  and nonvanishing there only.
* Nothing here proves that the size tilt is subcritical below the radius of convergence, that the
  expected size is continuous or increasing in the parameter, that the expected size equals
  `x·Z'(x)/Z(x)`, or that the tuned parameter exists or is unique. No identity of the radius of
  convergence with a critical parameter of the rows' law is stated here.
* The expected size is read from derivation masses, not from a derivation measure: at the radius of
  convergence the size tilt may be critical, where the derivation measure is the zero measure.
* For a weighted input the content is that normalisation produces a proper, strictly positive
  law; the reading and the refusal of external laws are not instantiated here at the normalised
  rows, invariance under a per-rule rescaling is not stated as a theorem, and deciding whether the
  normalised rows are subcritical is the linear-solve criterion, not restated here. A weighted
  input with a zero or negative weight is not covered (its support reading is built elsewhere for
  laws with zeros).

## Tags

size tilt, Boltzmann law, Boltzmann sampler, counting series, singular point, partition function,
weighted grammar, expected size, row normalisation, external law, chart read-off, share vector,
radius of convergence
-/

@[expose] public section
section NormalizedWeights

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A row of weights positive on every production has a positive sum at every rule. -/
private theorem rowSum_pos {ω : G.ProdFun} (hω : ∀ R (p : G.Production R), 0 < ω R p) {R : V}
    : 0 < ∑ q : G.Production R, ω R q :=
  have := G.nonempty R
  Finset.sum_pos (fun q _ => hω R q) Finset.univ_nonempty

/-- **The normalised rows of positive weights are strictly positive** on every production. -/
theorem isPositiveLaw_normalizeRows {ω : G.ProdFun} (hω : ∀ R (p : G.Production R), 0 < ω R p) :
    G.IsPositiveLaw (G.normalizeRows ω) := fun R p => by
  rw [normalizeRows_apply]
  exact div_pos (hω R p) (rowSum_pos hω)

/-- **The normalised rows of positive weights are a proper law**: nonnegative, with rows summing to
one at every rule. -/
theorem isProperLaw_normalizeRows {ω : G.ProdFun} (hω : ∀ R (p : G.Production R), 0 < ω R p) :
    G.IsProperLaw (G.normalizeRows ω) := by
  refine ⟨fun R p => (isPositiveLaw_normalizeRows hω R p).le, fun R => ?_⟩
  simp only [normalizeRows_apply]
  rw [← Finset.sum_div]
  exact div_self (rowSum_pos hω).ne'

end Skeleton

end PricedGrammars

end NormalizedWeights

section SizeTiltBoltzmann

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V]

/-! ### Likelihoods at the unit charge and at scaled rows -/

namespace Derivation

variable {G : Skeleton V}

/-- **Every derivation has likelihood one under the unit charge**: the product of the constant
row `1` over its applications. -/
@[simp]
theorem prob_unitCharge {R : V} (τ : G.Derivation R) : τ.prob G.unitCharge = 1 := by
  rw [prob_eq]
  simp [unitCharge]

/-- **Scaling the rows by a constant scales the likelihood by its power at the size**:
`(a·Q)(τ) = a^{|τ|}·Q(τ)`. -/
theorem prob_const_mul (a : ℝ) (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.prob (fun T q => a * Q T q) = a ^ nodeCount τ * τ.prob Q := by
  rw [prob_eq, prob_eq, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    card_uses]

/-- **The likelihood under tilted rows telescopes**: with `Z` nonzero everywhere,
the rows `prob(p|R)·z·Π_S Z_S^{c_p(S)}/Z_R` give a derivation from `R` the likelihood
`z^{|τ|}·prob(τ)/Z_R`. -/
theorem prob_tiltProb {prob : ∀ R, G.Production R → ℝ} {z : ℝ} {Z : V → ℝ} (hZ : ∀ S, Z S ≠ 0)
    :
    ∀ {R : V} (τ : G.Derivation R),
      τ.prob (G.tiltProb prob z Z) = z ^ nodeCount τ * τ.prob prob / Z R
  | R, .node p ch => by
      have hchild : ∀ c : Σ S : V, Fin (G.mult R p S),
          (ch c.1 c.2).prob (G.tiltProb prob z Z)
            = z ^ nodeCount (ch c.1 c.2) * (ch c.1 c.2).prob prob / Z c.1 :=
        fun c => prob_tiltProb hZ (ch c.1 c.2)
      rw [prob_node, prob_node, Finset.prod_congr rfl fun c _ => hchild c, nodeCount_node,
        tiltProb, OffspringProduct.prod_pow_mult, Finset.prod_div_distrib,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hprod : (∏ c : Σ S : V, Fin (G.mult R p S), Z c.1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun c _ => hZ c.1
      have hR : Z R ≠ 0 := hZ R
      field_simp
      ring

end Derivation

/-- **The accumulated unit charge of a derivation is its size.** -/
theorem accumulatedCharge_unitCharge (G : Skeleton V) {R : V} (τ : G.Derivation R) :
    G.accumulatedCharge G.unitCharge R τ = (nodeCount τ : ℝ≥0∞) := by
  rw [accumulatedCharge_apply, AccumulatedRewardMoments.derivTotalStat_eq_derivAccum]
  have hone : DerivationLaw.chargeStat (G := G) G.unitCharge = fun _ _ => 1 := by
    funext T q
    simp [DerivationLaw.chargeStat, unitCharge]
  rw [hone, ProgenyMoments.derivAccum_const_one_eq_nodeCount]

end Skeleton

/-! ### The size transform: counting series, weighted series, monotonicity -/

namespace BranchingGap

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V]

/-- **The size transform at the unit charge is the counting series** `C_R(x) = Σ_τ x^{|τ|}`. -/
theorem sizeTransform_unitCharge (G : Skeleton V) (x : ℝ) (R : V) :
    sizeTransform G G.unitCharge x R
      = ∑' τ : G.Derivation R, ENNReal.ofReal x ^ nodeCount τ := by
  simp [sizeTransform]

/-- **The size transform at parameter one is the weighted series** `Σ_τ Π_{u ∈ τ} ω(p_u)`: the
tree total of the weighted grammar `ω`. -/
theorem sizeTransform_one (G : Skeleton V) (ω : G.ProdFun) (R : V) :
    sizeTransform G ω 1 R = ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob ω) := by
  simp [sizeTransform]

/-- **Scaling the rows is scaling the parameter**: at `a ≥ 0` the transform of the rows `a·Q`
at `z` is the transform of `Q` at `a·z`. -/
theorem sizeTransform_const_mul (G : Skeleton V) (Q : G.ProdFun) {a : ℝ} (ha : 0 ≤ a)
    (z : ℝ) (R : V) :
    sizeTransform G (fun T q => a * Q T q) z R = sizeTransform G Q (a * z) R := by
  unfold sizeTransform
  refine tsum_congr fun τ => ?_
  rw [Derivation.prob_const_mul, ENNReal.ofReal_mul (pow_nonneg ha _), ENNReal.ofReal_pow ha,
    ENNReal.ofReal_mul ha, mul_pow]
  ring

/-- **The size transform is monotone in the parameter.** -/
theorem sizeTransform_mono (G : Skeleton V) (Q : G.ProdFun) {x y : ℝ} (hxy : x ≤ y)
    (R : V) : sizeTransform G Q x R ≤ sizeTransform G Q y R := by
  unfold sizeTransform
  refine ENNReal.tsum_le_tsum fun τ => ?_
  gcongr

/-- **The size transform is the size generating function of the rows' law**:
`Z^x_R = 𝔼[x^{|τ|}]` under the offspring law of proper rows. -/
theorem sizeTransform_eq_mgf (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (x : ℝ) (R : V) :
    sizeTransform G Q x R = DerivationLaw.mgf (G.rowsLaw Q hQ) (ENNReal.ofReal x) R := by
  unfold sizeTransform DerivationLaw.mgf
  refine tsum_congr fun τ => ?_
  rw [weight_rowsLaw, mul_comm]

/-- **The size transform is the least supersolution of its root split**: at nonnegative rows and a
nonnegative parameter, every `y : V → [0, ∞]` that satisfies
`Σ_p z·Q(p|R)·Π_S y_S^{c_p(S)} ≤ y_R` at every rule dominates the transform. At `z = 1` this
is the least-solution property of the weighted series of `Q`. -/
theorem sizeTransform_le_of_supersolution (G : Skeleton V) {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {z : ℝ} (hz : 0 ≤ z) {y : V → ℝ≥0∞}
    (hsup : ∀ R, ∑ p : G.Production R,
        ENNReal.ofReal z * ENNReal.ofReal (Q R p) * ∏ S, y S ^ G.mult R p S ≤ y R)
    (R : V) : sizeTransform G Q z R ≤ y R := by
  have hU : G.IsProperLaw (G.normalizeRows G.unitCharge) :=
    isProperLaw_normalizeRows fun _ _ => one_pos
  set L := G.rowsLaw _ hU with hL
  set ζ : ∀ T : V, G.Production T → ℝ≥0∞ := fun T q => ENNReal.ofReal (G.n T * (z * Q T q))
  have hkey : ∀ T (q : G.Production T),
      L.productionLaw T q * ζ T q = ENNReal.ofReal z * ENNReal.ofReal (Q T q) := by
    intro T q
    have hn : (0 : ℝ) < G.n T := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨q⟩
    have hsum : ∑ q' : G.Production T, G.unitCharge T q' = G.n T := by
      simp [unitCharge, Skeleton.n]
    have hunit : G.unitCharge T q = 1 := rfl
    rw [hL, rowsLaw_productionLaw_apply, normalizeRows_apply, hsum, hunit,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hn.le), ← ENNReal.ofReal_mul hz]
    congr 1
    field_simp
  have hwalk : ∀ {T : V} (w : G.Derivation T), derivMass L w * ScoreTransform.derivFactor ζ w
      = ENNReal.ofReal z ^ nodeCount w * ENNReal.ofReal (w.prob Q) := by
    intro T w
    induction w with
    | node p ch ih =>
      rw [weight_node, ScoreTransform.derivFactor_node, nodeCount_node, Derivation.prob_node,
        ENNReal.ofReal_mul (hQ _ p),
        ENNReal.ofReal_prod_of_nonneg (fun c _ => Derivation.prob_nonneg hQ (ch c.1 c.2)),
        pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
      have hprod : (∏ c : Σ S : V, Fin (G.mult _ p S), derivMass L (ch c.1 c.2))
          * ∏ c : Σ S : V, Fin (G.mult _ p S), ScoreTransform.derivFactor ζ (ch c.1 c.2)
          = ∏ c : Σ S : V, Fin (G.mult _ p S),
              ENNReal.ofReal z ^ nodeCount (ch c.1 c.2) * ENNReal.ofReal ((ch c.1 c.2).prob Q) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c _ => ih c.1 c.2
      calc L.productionLaw _ p * (∏ c : Σ S : V, Fin (G.mult _ p S), derivMass L (ch c.1 c.2))
            * (ζ _ p * ∏ c : Σ S : V, Fin (G.mult _ p S),
                ScoreTransform.derivFactor ζ (ch c.1 c.2))
          = (L.productionLaw _ p * ζ _ p)
            * ((∏ c : Σ S : V, Fin (G.mult _ p S), derivMass L (ch c.1 c.2))
              * ∏ c : Σ S : V, Fin (G.mult _ p S), ScoreTransform.derivFactor ζ (ch c.1 c.2)) := by
            ring
        _ = _ := by
            rw [hkey, hprod, Finset.prod_mul_distrib]
            ring
  have heq : sizeTransform G Q z R = ScoreTransform.scoreMgf L ζ R := by
    unfold sizeTransform ScoreTransform.scoreMgf
    exact tsum_congr fun w => (hwalk w).symm
  rw [heq]
  refine ScoreTransform.scoreMgf_le L ζ (fun T => ?_) R
  simp only [hkey]
  exact hsup T

end BranchingGap

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The radius of convergence of the size transform -/

/-- **The radius of convergence (the wall)** of the size transform of rows `Q` from a rule `s`: the
supremum, in `[0, ∞]`, of the positive parameters `x` at which the size transform `Σ_τ x^{|τ|}·Q(τ)`
from `s` is finite. At the unit rows (`Q = G.unitCharge`) it is the singular point of the counting
series `Σ_τ x^{|τ|}` from `s`; at a proper law `P` it is the radius of convergence of the size
generating function of `P`, `sup {x : Σ_n P(|τ| = n)·x^n < ∞}`.
JUNK VALUE: `0`
when the transform from `s` is infinite at every positive parameter. -/
noncomputable def sizeWall (Q : G.ProdFun) (s : V) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : 0 < x) (_ : sizeTransform G Q x s ≠ ⊤), ENNReal.ofReal x

variable {G}

/-- A positive parameter at which the transform is finite is at most the radius of convergence. -/
theorem ofReal_le_sizeWall {Q : G.ProdFun} {s : V} {x : ℝ} (hx : 0 < x)
    (h : sizeTransform G Q x s ≠ ⊤) : ENNReal.ofReal x ≤ G.sizeWall Q s :=
  le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le h le_rfl))

/-- **Below the radius of convergence the transform is finite.** -/
theorem sizeTransform_ne_top_of_lt_sizeWall {Q : G.ProdFun} {s : V} {x : ℝ}
    (h : ENNReal.ofReal x < G.sizeWall Q s) : sizeTransform G Q x s ≠ ⊤ := by
  obtain ⟨y, hy⟩ := lt_iSup_iff.1 h
  obtain ⟨-, hy'⟩ := lt_iSup_iff.1 hy
  obtain ⟨hfin, hlt⟩ := lt_iSup_iff.1 hy'
  have hxy : x ≤ y := by
    by_contra hc
    exact absurd hlt (not_lt.2 (ENNReal.ofReal_le_ofReal (le_of_lt (not_le.1 hc))))
  exact ne_top_of_le_ne_top hfin (sizeTransform_mono G Q hxy s)

/-- **Beyond the radius of convergence the transform is infinite.** -/
theorem sizeTransform_eq_top_of_sizeWall_lt {Q : G.ProdFun} {s : V} {x : ℝ}
    (h : G.sizeWall Q s < ENNReal.ofReal x) : sizeTransform G Q x s = ⊤ := by
  by_contra hne
  have hx : 0 < x := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le h)
  exact absurd (ofReal_le_sizeWall hx hne) (not_le.2 h)

/-- Finiteness of the transform spreads along the references at positive rows and a positive
parameter on a productive grammar. -/
theorem sizeTransform_ne_top_of_reach (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {x : ℝ} (hx : 0 < x) {R S : V} (hRS : Condensation.ReachByStep G R S)
    (h : sizeTransform G Q x R ≠ ⊤) : sizeTransform G Q x S ≠ ⊤ := by
  induction hRS with
  | single hab =>
    obtain ⟨p, hp⟩ := hab
    exact sizeTransform_ne_top_of_mult hprod hQ hx p hp h
  | tail _ hbc ih =>
    obtain ⟨p, hp⟩ := hbc
    exact sizeTransform_ne_top_of_mult hprod hQ hx p hp ih

/-! ### The size-tilt rows and the named rows -/

variable (G) in
/-- **The size-tilt rows** of rows `Q` at a parameter `x`: `Q(p|R)·x·Π_S (Z^x_S)^{c_p(S)}/Z^x_R`
with `Z = sizeTransform G Q x` read through `toReal`. They give a derivation from `R` the likelihood
`x^{|τ|}·Q(τ)/Z^x_R` (`prob_sizeTiltRows`): the law that keeps `Q`'s likelihoods within every size,
multiplied at size `n` by `x^n` and normalised at the root by `Z^x_R`. At the unit rows they are the
Boltzmann rows at parameter `x`, `x·Π_S C_S(x)^{c_p(S)}/C_R(x)`. These rows only NAME a target law;
the object the pricing installs for it is the share vector `chartInv γ (sizeTiltRows Q x)` at a
charge `γ`, never these rows. JUNK VALUE: `0` at a rule whose transform is zero or infinite (`toReal
⊤ = 0` and division by zero is zero), and the values inherit the junk of `toReal` at a reference
whose transform is infinite. -/
noncomputable def sizeTiltRows (Q : G.ProdFun) (x : ℝ) : G.ProdFun :=
  G.tiltProb Q x fun R => (sizeTransform G Q x R).toReal

/-- Unfolding the size-tilt rows. -/
theorem sizeTiltRows_apply (Q : G.ProdFun) (x : ℝ) (R : V) (p : G.Production R) :
    G.sizeTiltRows Q x R p
      = Q R p * x * (∏ S, (sizeTransform G Q x S).toReal ^ G.mult R p S)
          / (sizeTransform G Q x R).toReal := rfl

/-- The size-tilt rows of nonnegative rows at a nonnegative parameter are nonnegative. -/
theorem sizeTiltRows_nonneg {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x : ℝ}
    (hx : 0 ≤ x) (R : V) (p : G.Production R) : 0 ≤ G.sizeTiltRows Q x R p :=
  G.tiltProb_nonneg hQ hx (fun _ => ENNReal.toReal_nonneg) p

/-- **The size tilt vanishes where its rows do.** For real row weights `P`, a real `x` and a
production `p` of `R` with `P(p|R) = 0`, the tilt of `P` at `x` is `0` at `p`. -/
theorem sizeTiltRows_eq_zero_of_eq_zero {P : G.ProdFun} {x : ℝ} {R : V} {p : G.Production R}
    (h : P R p = 0) : G.sizeTiltRows P x R p = 0 := by
  rw [sizeTiltRows_apply, h]
  simp

/-- **The likelihood of a derivation under the size tilt** is `x^{|τ|}·Q(τ)/Z^x_R`, wherever the
transform is finite and nonzero. -/
theorem prob_sizeTiltRows {Q : G.ProdFun} {x : ℝ} (hfin : ∀ S, sizeTransform G Q x S ≠ ⊤)
    (hne : ∀ S, sizeTransform G Q x S ≠ 0) {R : V} (τ : G.Derivation R) :
    τ.prob (G.sizeTiltRows Q x) = x ^ nodeCount τ * τ.prob Q / (sizeTransform G Q x R).toReal :=
  Derivation.prob_tiltProb (fun S => (ENNReal.toReal_pos (hne S) (hfin S)).ne') τ

/-- **The Boltzmann law gives every derivation of a size the same likelihood**: `x^{|τ|}/C_R(x)`.
Here the Boltzmann law is the size tilt of the unit charge at `x`, and the counting series `C_S(x)`
is finite and nonzero at every rule `S`. -/
theorem prob_sizeTiltRows_unitCharge {x : ℝ} (hfin : ∀ S, sizeTransform G G.unitCharge x S ≠ ⊤)
    (hne : ∀ S, sizeTransform G G.unitCharge x S ≠ 0) {R : V} (τ : G.Derivation R) :
    τ.prob (G.sizeTiltRows G.unitCharge x)
      = x ^ nodeCount τ / (sizeTransform G G.unitCharge x R).toReal := by
  rw [prob_sizeTiltRows hfin hne, Derivation.prob_unitCharge, mul_one]

/-- **The likelihood of the size tilt from a rule of finite transform** is `x^{|τ|}·Q(τ)/Z^x_R`
at nonnegative rows and a positive parameter, with no hypothesis at the other rules. -/
theorem prob_sizeTiltRows_of_ne_top {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {x : ℝ} (hx : 0 < x) :
    ∀ {R : V} (τ : G.Derivation R), sizeTransform G Q x R ≠ ⊤ →
      τ.prob (G.sizeTiltRows Q x) =
        x ^ nodeCount τ * τ.prob Q / (sizeTransform G Q x R).toReal := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR
    rw [Derivation.prob_node, Derivation.prob_node, sizeTiltRows_apply, nodeCount_node]
    by_cases hc : ∃ S, G.mult R p S ≠ 0 ∧ sizeTransform G Q x S = 0
    · obtain ⟨S, hm, h0⟩ := hc
      have hprod : ∏ T, (sizeTransform G Q x T).toReal ^ G.mult R p T = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ S) (by rw [h0, ENNReal.toReal_zero, zero_pow hm])
      have hch : ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob Q = 0 :=
        Finset.prod_eq_zero (i := (⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩ : Σ S : V, Fin (G.mult R p S)))
          (Finset.mem_univ _) (prob_eq_zero_of_sizeTransform_eq_zero hQ hx h0 _)
      rw [hprod, hch]
      simp
    · push Not at hc
      rcases (hQ R p).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp
      · have hfin : ∀ S, G.mult R p S ≠ 0 → sizeTransform G Q x S ≠ ⊤ := fun S hm hS =>
          hR (sizeTransform_eq_top_of_mult hQ hx hpos hm hS hc)
        have hR0 : sizeTransform G Q x R ≠ 0 := by
          refine (lt_of_lt_of_le ?_ (mul_prod_le_sizeTransform hQ x p)).ne'
          refine ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hx).ne'
            (ENNReal.ofReal_pos.2 hpos).ne').ne' (Finset.prod_ne_zero_iff.2 fun T _ => ?_)
          by_cases hT : G.mult R p T = 0
          · rw [hT, pow_zero]; exact one_ne_zero
          · exact pow_ne_zero _ (hc T hT)
        have hmc : ∀ c : Σ S : V, Fin (G.mult R p S), G.mult R p c.1 ≠ 0 :=
          fun c => Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt c.2.2)
        rw [Finset.prod_congr rfl fun c _ => ih c.1 c.2 (hfin c.1 (hmc c)),
          OffspringProduct.prod_pow_mult, Finset.prod_div_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
        have hprod : (∏ c : Σ S : V, Fin (G.mult R p S), (sizeTransform G Q x c.1).toReal) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun c _ =>
            (ENNReal.toReal_pos (hc c.1 (hmc c)) (hfin c.1 (hmc c))).ne'
        have hRt : (sizeTransform G Q x R).toReal ≠ 0 := (ENNReal.toReal_pos hR0 hR).ne'
        field_simp
        ring

/-- **The size-tilt masses from a rule of finite nonzero transform sum to one.** Here the rows are
nonnegative and the parameter is positive. -/
theorem tsum_ofReal_prob_sizeTiltRows_of_ne_top {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {x : ℝ} (hx : 0 < x) {R : V}
    (hfin : sizeTransform G Q x R ≠ ⊤) (hne : sizeTransform G Q x R ≠ 0) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) = 1 := by
  have hpos := ENNReal.toReal_pos hne hfin
  have hterm : ∀ τ : G.Derivation R, ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) =
      (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) *
        (sizeTransform G Q x R)⁻¹ := fun τ => by
    rw [prob_sizeTiltRows_of_ne_top hQ hx τ hfin, ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (pow_nonneg hx.le _),
      ENNReal.ofReal_pow hx.le, div_eq_mul_inv]
  rw [tsum_congr hterm, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel hne hfin

/-- **The size-tilt rows sum to one** at every rule, on a grammar, at nonnegative
rows and parameter, wherever the transform is finite and nonzero at the rule. -/
theorem sum_sizeTiltRows {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R
    p)
    {x : ℝ} (hx : 0 ≤ x) {R : V} (hR : sizeTransform G Q x R ≠ ⊤)
    (hR0 : sizeTransform G Q x R ≠ 0) :
    ∑ p : G.Production R, G.sizeTiltRows Q x R p = 1 := by
  have hnode := sizeTransform_node hQ x R
  have hterm : ∀ p ∈ (Finset.univ : Finset (G.Production R)),
      ENNReal.ofReal x * ENNReal.ofReal (Q R p) * ∏ S, sizeTransform G Q x S ^ G.mult R p S
        ≠ ⊤ := fun p _ => by
    refine ne_top_of_le_ne_top hR ?_
    rw [hnode]
    exact Finset.single_le_sum (f := fun q => ENNReal.ofReal x * ENNReal.ofReal (Q R q)
      * ∏ S, sizeTransform G Q x S ^ G.mult R q S) (fun q _ => zero_le) (Finset.mem_univ p)
  have hreal : (sizeTransform G Q x R).toReal
      = ∑ p : G.Production R, Q R p * x * ∏ S, (sizeTransform G Q x S).toReal ^ G.mult R p S := by
    rw [hnode, ENNReal.toReal_sum hterm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
      ENNReal.toReal_ofReal (hQ R p), ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_pow]
    ring
  have hpos : (sizeTransform G Q x R).toReal ≠ 0 := (ENNReal.toReal_pos hR0 hR).ne'
  simp only [sizeTiltRows_apply]
  rw [← Finset.sum_div, ← hreal, div_self hpos]

variable (G) in
/-- **The named rows** of a nonnegative weighted grammar `ω` (weights multiplying along a
derivation): `ω(p)·Π_S Z_S^{c_p(S)}/Z_R` with `Z_R = Σ_τ Π ω` the weighted series from `R`, the size
transform of `ω` at parameter one (`BranchingGap.sizeTransform_one`), which satisfies the root split
`Z_R = Σ_p ω(p)·Π_S Z_S^{c_p(S)}` (`BranchingGap.sizeTransform_node`) and is its least solution
(`BranchingGap.sizeTransform_le_of_supersolution`). Where every `Z_R` is finite and nonzero they
give a derivation from `R` the likelihood `Π ω/Z_R` (`prob_namedRows`). These rows are a READING of
the input weights: the input is never installed, and the object the pricing installs is the share
vector `chartInv γ (namedRows ω)` at a charge `γ`. JUNK VALUE: the junk of `sizeTiltRows` at
parameter one (`0` at a rule whose weighted series is infinite). -/
noncomputable def namedRows (ω : G.ProdFun) : G.ProdFun :=
  G.sizeTiltRows ω 1

/-- Unfolding the named rows. -/
theorem namedRows_apply (ω : G.ProdFun) (R : V) (p : G.Production R) :
    G.namedRows ω R p
      = ω R p * (∏ S, (sizeTransform G ω 1 S).toReal ^ G.mult R p S)
          / (sizeTransform G ω 1 R).toReal := by
  rw [namedRows, sizeTiltRows_apply, mul_one]

/-- **The named law of a derivation is `Π ω/Z_R`**, wherever the weighted series is finite and
nonzero at every rule. -/
theorem prob_namedRows {ω : G.ProdFun} (hfin : ∀ S, sizeTransform G ω 1 S ≠ ⊤)
    (hne : ∀ S, sizeTransform G ω 1 S ≠ 0) {R : V} (τ : G.Derivation R) :
    τ.prob (G.namedRows ω) = τ.prob ω / (sizeTransform G ω 1 R).toReal := by
  rw [namedRows, prob_sizeTiltRows hfin hne, one_pow, one_mul]

/-- **The size tilt is the named law of the scaled rows**: at `x ≥ 0` the
size-tilt rows of `Q` at `x` are the rows of the named law of the weights `x·Q`. -/
theorem sizeTiltRows_eq_namedRows (Q : G.ProdFun) {x : ℝ} (hx : 0 ≤ x) :
    G.sizeTiltRows Q x = G.namedRows (fun R p => x * Q R p) := by
  funext R p
  have hZ : ∀ S, sizeTransform G (fun R p => x * Q R p) 1 S = sizeTransform G Q x S := fun S => by
    rw [sizeTransform_const_mul G Q hx 1, mul_one]
  rw [namedRows_apply, sizeTiltRows_apply]
  simp only [hZ]
  ring

/-- **The Boltzmann rows at `x ≥ 0` are the named law of the constant weight `x`.** Here the
Boltzmann rows are the size-tilt rows of the unit charge. -/
theorem sizeTiltRows_unitCharge_eq_namedRows {x : ℝ} (hx : 0 ≤ x) :
    G.sizeTiltRows G.unitCharge x = G.namedRows (fun _ _ => x) := by
  rw [sizeTiltRows_eq_namedRows G.unitCharge hx]
  simp [unitCharge]

/-! ### The expected size of the size tilt -/

variable (G) in
/-- **The expected size of the size tilt** of rows `Q` at a parameter `x` from a rule `R`, in
`[0, ∞]`: `Σ_τ |τ|·x^{|τ|}·Q(τ) / Z^x_R`. It is read from the derivation masses, not from a
derivation measure, so it stays meaningful at the radius of convergence, where the size tilt may be
critical: it is finite there exactly when the size-weighted series converges. At the unit charge it
is the expected size `ℓ_R(x)` of the Boltzmann law at `x`; `sizeTiltExpectedSize_eq_tsum` identifies
it with the mean size under the masses of `sizeTiltRows Q x` where the transform is finite and
nonzero at every rule. JUNK VALUE: `0` where the transform `Z^x_R` is infinite
(`sizeTiltExpectedSize_of_eq_top`). -/
noncomputable def sizeTiltExpectedSize (Q : G.ProdFun) (x : ℝ) (R : V) : ℝ≥0∞ :=
  (∑' τ : G.Derivation R, (nodeCount τ : ℝ≥0∞) *
      (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q))) / sizeTransform G Q x R

/-- **The junk value beyond the radius of convergence**: where the transform is infinite the
expected size reads `0`. -/
theorem sizeTiltExpectedSize_of_eq_top {Q : G.ProdFun} {x : ℝ} {R : V}
    (h : sizeTransform G Q x R = ⊤) : G.sizeTiltExpectedSize Q x R = 0 := by
  rw [sizeTiltExpectedSize, h, ENNReal.div_top]

/-- **The expected size is the mean size under the size-tilt masses**, wherever the transform is
finite and nonzero at every rule, at a nonnegative parameter. -/
theorem sizeTiltExpectedSize_eq_tsum {Q : G.ProdFun} {x : ℝ} (hx : 0 ≤ x)
    (hfin : ∀ S, sizeTransform G Q x S ≠ ⊤) (hne : ∀ S, sizeTransform G Q x S ≠ 0) (R : V) :
    G.sizeTiltExpectedSize Q x R
      = ∑' τ : G.Derivation R,
          (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) := by
  rw [sizeTiltExpectedSize, ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [prob_sizeTiltRows hfin hne, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (hne R) (hfin R)),
    ENNReal.ofReal_toReal (hfin R), ENNReal.ofReal_mul (pow_nonneg hx _), ENNReal.ofReal_pow hx,
    ENNReal.div_eq_inv_mul]
  ring

/-! ### The tuned Boltzmann parameter and its share vector -/

variable (G) in
/-- **The target expected size of the Boltzmann tuning** from the start `s`: the smaller of the
expected size of the equal-share pricing at the unit charge (its from-zero solve
`chargedLfp unitCharge equalShares s`, read in `[0, ∞]`) and the supremum of the expected sizes of
the Boltzmann laws at the parameters strictly between `0` and the singular point. On a productive
grammar the target is the first of the two (`boltzmannTargetSize_eq`, module `SizeTiltAtWall`): the
supremum is infinite at a finite singular point (`iSup_sizeTiltExpectedSize_unitCharge_eq_top`).
JUNK VALUE: it inherits the junk value `0` of `chargedLfp` on an unbounded iteration. -/
noncomputable def boltzmannTargetSize (s : V) : ℝ≥0∞ :=
  min (ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s))
    (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
      G.sizeTiltExpectedSize G.unitCharge y s)

open Classical in
variable (G) in
/-- **The tuned Boltzmann parameter** from the start `s`: a parameter `x` in `(0, ρ]`, `ρ` the
singular point of the counting series from `s` (`sizeWall G.unitCharge s`), whose Boltzmann law has
expected size the target `boltzmannTargetSize s`, the smaller of the expected size of the
equal-share pricing at the unit charge and the supremum of the Boltzmann expected sizes below the
singular point. The law it names is installed through its share vector `boltzmannShares`, never
through its rows. JUNK VALUE: `1` when every derivation from `s` has one size (`attainableSizes s` a
subsingleton; every parameter then gives the same law), and `1` when no parameter in `(0, ρ]` meets
the target. Existence and uniqueness of the parameter are theorems about the grammar, not part of
this definition. -/
noncomputable def boltzmannParameter (s : V) : ℝ :=
  if (G.attainableSizes s).Subsingleton then 1
  else if h : ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x ≤ G.sizeWall G.unitCharge s ∧
      G.sizeTiltExpectedSize G.unitCharge x s = G.boltzmannTargetSize s then h.choose
  else 1

/-- **The one-size case**: when every derivation from `s` has one size the tuned parameter is
`1`. -/
theorem boltzmannParameter_of_subsingleton {s : V} (h : (G.attainableSizes s).Subsingleton) :
    G.boltzmannParameter s = 1 := by
  rw [boltzmannParameter, if_pos h]

/-- **What the tuned parameter is**: outside the one-size case, when some parameter in `(0, ρ]` has
Boltzmann expected size the target, the tuned parameter is such a parameter. Here the Boltzmann
expected sizes and the singular point are those of the unit charge. -/
theorem boltzmannParameter_spec {s : V} (hs : ¬ (G.attainableSizes s).Subsingleton)
    (hex : ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x ≤ G.sizeWall G.unitCharge s ∧
      G.sizeTiltExpectedSize G.unitCharge x s = G.boltzmannTargetSize s) :
    0 < G.boltzmannParameter s ∧
      ENNReal.ofReal (G.boltzmannParameter s) ≤ G.sizeWall G.unitCharge s ∧
      G.sizeTiltExpectedSize G.unitCharge (G.boltzmannParameter s) s
        = G.boltzmannTargetSize s := by
  classical
  rw [boltzmannParameter, if_neg hs, dif_pos hex]
  exact hex.choose_spec

/-- The tuned parameter is positive. -/
theorem boltzmannParameter_pos (s : V) : 0 < G.boltzmannParameter s := by
  classical
  unfold boltzmannParameter
  split_ifs with h1 h2
  · exact one_pos
  · exact h2.choose_spec.1
  · exact one_pos

section Shares

variable [DecidableEq V]

variable (G) in
/-- **The share vector of the tuned Boltzmann law**: the share vector the chart reads off, at the
unit charge, the Boltzmann rows at the tuned parameter, `chartInv unitCharge (sizeTiltRows
unitCharge x)`. This share vector, priced at the unit charge, is the object installed for the tuned
Boltzmann law; the rows only name the target. JUNK
VALUE: the junk of `chartInv` (`0` where the target law's expected charge vanishes) and
of the rows. -/
noncomputable def boltzmannShares (s : V) : G.ProdFun :=
  G.chartInv G.unitCharge (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s))

/-- Unfolding the share vector of the tuned Boltzmann law: the chart at the unit charge of the
size-tilt rows of the unit charge at the tuned parameter. -/
theorem boltzmannShares_eq (s : V) :
    G.boltzmannShares s
      = G.chartInv G.unitCharge (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) := rfl

end Shares

/-! ### Agreement within sizes -/

variable (G) in
/-- **Agreement within every size**: rows `Q` agree with rows `P` within every size from `R` when
one factor per size carries `P`'s likelihoods to `Q`'s, `Q(τ) = f_{|τ|}·P(τ)` for every derivation
`τ` from `R`. At proper strictly positive rows this says the two laws have the same conditional law
within every size; the factors then are positive on the realised sizes. -/
def AgreeWithinSizes (P Q : G.ProdFun) (R : V) : Prop :=
  ∃ f : ℕ → ℝ, ∀ τ : G.Derivation R, τ.prob Q = f (nodeCount τ) * τ.prob P

open Filter Topology MeasureTheory in
open scoped Matrix in
/-- The real value of the counting series of the unit charge is the real series `Σ_τ x^{|τ|}`, at
`x ≥ 0`. -/
theorem toReal_sizeTransform_unitCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {x : ℝ} (hx : (0 : ℝ) ≤ x) (R : V) :
    (PricedGrammars.BranchingGap.sizeTransform G G.unitCharge x R).toReal = ∑' (τ :
    G.Derivation R), x ^ PricedGrammars.DerivationLaw.nodeCount τ := by
  rw [sizeTransform_unitCharge, ENNReal.tsum_toReal_eq (fun τ => by simp)]
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal hx]

open Filter Topology MeasureTheory in
/-- **An infinite singular point leaves finitely many derivations**: at `ρ = ∞`, `ρ` the singular
point of the counting series of the unit charge, the series converges at `1`, where it counts the
derivations. -/
theorem finite_derivation_of_sizeWall_eq_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (h : G.sizeWall G.unitCharge s = ⊤) :
    Finite (G.Derivation s) := by
  have h1 : sizeTransform G G.unitCharge 1 s ≠ ⊤ :=
    sizeTransform_ne_top_of_lt_sizeWall (by rw [h]; exact ENNReal.ofReal_lt_top)
  rw [sizeTransform_unitCharge] at h1
  simp only [ENNReal.ofReal_one, one_pow] at h1
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  exact h1 (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)

open Filter Topology MeasureTheory in
/-- **The radius of convergence of a proper subcritical law is at least one**: at parameter one the
transform is the total derivation mass, which is one. -/
theorem one_le_sizeWall {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    [DecidableEq V] {P : G.ProdFun} (hP : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (s : V) : (1
    : ENNReal) ≤ G.sizeWall P s := by
  have h := ofReal_le_sizeWall (G := G) (Q := P) (s := s) one_pos (by
    rw [sizeTransform_one, tsum_ofReal_prob_eq_one hP hPs s]
    exact ENNReal.one_ne_top)
  rwa [ENNReal.ofReal_one] at h

open Filter Topology MeasureTheory in
open scoped Matrix in
/-- **The singular point of the counting series of the unit charge is positive**: a constant
supersolution of the root split bounds the counting series at every rule at a small positive
parameter. -/
theorem sizeWall_unitCharge_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (s : V) : (0 : ENNReal) < G.sizeWall G.unitCharge
    s := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ R, ∑ p : G.Production R, (2 : ℝ) ^ (∑ S, G.mult R p S) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ =>
    pow_nonneg zero_le_two _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (N + 1) := ⟨_, rfl⟩
  have hxpos : 0 < x := hx ▸ div_pos one_pos (by linarith)
  have hbound : ∀ R, sizeTransform G G.unitCharge x R ≤ 2 := by
    refine sizeTransform_le_of_supersolution G (fun _ _ => zero_le_one) hxpos.le
      (fun R => ?_)
    have hterm : ∀ p : G.Production R, ENNReal.ofReal x * ENNReal.ofReal 1
        * ∏ S, (2 : ℝ≥0∞) ^ G.mult R p S
          = ENNReal.ofReal (x * (2 : ℝ) ^ (∑ S, G.mult R p S)) := by
      intro p
      rw [ENNReal.ofReal_mul hxpos.le, ENNReal.ofReal_pow (by norm_num),
        Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat]
    rw [Finset.sum_congr rfl fun p _ => hterm p,
      ← ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity), ← Finset.mul_sum]
    have hle : ∑ p : G.Production R, (2 : ℝ) ^ (∑ S, G.mult R p S) ≤ N := hN ▸
      Finset.single_le_sum (f := fun R => ∑ p : G.Production R, (2 : ℝ) ^ (∑ S, G.mult R p S))
        (fun R _ => Finset.sum_nonneg fun p _ => pow_nonneg zero_le_two _) (Finset.mem_univ R)
    have h1 : x * ∑ p : G.Production R, (2 : ℝ) ^ (∑ S, G.mult R p S) ≤ 1 := by
      rw [hx, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
      linarith
    calc ENNReal.ofReal (x * ∑ p : G.Production R, (2 : ℝ) ^ (∑ S, G.mult R p S))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h1
      _ ≤ 2 := by rw [ENNReal.ofReal_one]; exact one_le_two
  have hfin : sizeTransform G G.unitCharge x s ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (hbound s)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hxpos) (ofReal_le_sizeWall hxpos hfin)

open Filter Topology MeasureTheory in
open scoped Matrix in
/-- On a productive grammar the counting series of the unit charge never vanishes at a positive
parameter. -/
theorem sizeTransform_unitCharge_ne_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {x : ℝ} (hx : (0 : ℝ) < x)
    (R : V) : PricedGrammars.BranchingGap.sizeTransform G G.unitCharge x R ≠ (0 : ENNReal)
    :=
    by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive (hG R)
  rw [sizeTransform_unitCharge]
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hx) _)
    (ENNReal.le_tsum τ))

open Filter Topology MeasureTheory in
/-- **Finiteness at the start spreads to every rule** of a preconditioned productive grammar,
at strictly positive rows and a positive parameter. -/
theorem sizeTransform_ne_top_of_start {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {x : ℝ}
    (hx : (0 : ℝ) < x) (hs : PricedGrammars.BranchingGap.sizeTransform G Q x s ≠ ⊤) (R : V)
    :
    PricedGrammars.BranchingGap.sizeTransform G Q x R ≠ ⊤ := by
  rcases (G.reach_iff_eq_or_reach).1 (hpre R) with rfl | h
  · exact hs
  · exact sizeTransform_ne_top_of_reach hG hQ hx h hs

open Filter Topology MeasureTheory in
/-- **The transform of the size tilt**: where the transform of `Q` at `x ≥ 0` is finite and
nonzero at every rule, the transform of the size-tilt rows at `z ≥ 0` is `Z^{x·z}_R/Z^x_R`. -/
theorem sizeTransform_sizeTiltRows {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {x : ℝ} (hx : (0 : ℝ) ≤ x)
    (hfin : ∀ (S : V), PricedGrammars.BranchingGap.sizeTransform G Q x S ≠ ⊤)
    (hne : ∀ (S : V), PricedGrammars.BranchingGap.sizeTransform G Q x S ≠ (0 : ENNReal))
    {z : ℝ} (R : V) : PricedGrammars.BranchingGap.sizeTransform G (G.sizeTiltRows Q x) z R
    = PricedGrammars.BranchingGap.sizeTransform G Q (x * z) R /
    PricedGrammars.BranchingGap.sizeTransform G Q x R := by
  have hC := ENNReal.toReal_pos (hne R) (hfin R)
  have h1 : sizeTransform G (G.sizeTiltRows Q x) z R = ∑' τ : G.Derivation R,
      ENNReal.ofReal z ^ nodeCount τ * ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) := rfl
  have h2 : sizeTransform G Q (x * z) R = ∑' τ : G.Derivation R,
      ENNReal.ofReal (x * z) ^ nodeCount τ * ENNReal.ofReal (τ.prob Q) := rfl
  rw [h1, h2, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [prob_sizeTiltRows hfin hne, ENNReal.ofReal_div_of_pos hC, ENNReal.ofReal_toReal (hfin R),
    ENNReal.ofReal_mul (pow_nonneg hx _), ENNReal.ofReal_pow hx, ENNReal.ofReal_mul hx, mul_pow,
    div_eq_mul_inv]
  ring

open Filter Topology MeasureTheory in
/-- **The size tilt is proper** where the transform is finite and nonzero at every rule, on a
grammar, at nonnegative rows and parameter. -/
theorem isProperLaw_sizeTiltRows {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) {x : ℝ} (hx : (0 : ℝ) ≤ x)
    (hfin : ∀ (R : V), PricedGrammars.BranchingGap.sizeTransform G Q x R ≠ ⊤)
    (hne : ∀ (R : V), PricedGrammars.BranchingGap.sizeTransform G Q x R ≠ (0 : ENNReal)) :
    G.IsProperLaw (G.sizeTiltRows Q x) :=
  ⟨sizeTiltRows_nonneg hQ hx, fun _ => sum_sizeTiltRows hQ hx (hfin _) (hne _)⟩

open Filter Topology MeasureTheory in
/-- **The size tilt is strictly positive** at strictly positive rows and a positive parameter,
where the transform is finite and nonzero at every rule. -/
theorem isPositiveLaw_sizeTiltRows {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {x : ℝ}
    (hx : (0 : ℝ) < x)
    (hfin : ∀ (R : V), PricedGrammars.BranchingGap.sizeTransform G Q x R ≠ ⊤)
    (hne : ∀ (R : V), PricedGrammars.BranchingGap.sizeTransform G Q x R ≠ (0 : ENNReal)) :
    G.IsPositiveLaw (G.sizeTiltRows Q x) := fun _ p =>
  G.tiltProb_pos hQ hx (fun S => ENNReal.toReal_pos (hne S) (hfin S)) p

open Filter Topology MeasureTheory in
/-- **The masses of the size tilt sum to one** from every rule, at a nonnegative parameter where the
transform is finite and nonzero at every rule. -/
theorem tsum_ofReal_prob_sizeTiltRows {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {x : ℝ} (hx : (0 : ℝ) ≤ x)
    (hfin : ∀ (S : V), PricedGrammars.BranchingGap.sizeTransform G Q x S ≠ ⊤)
    (hne : ∀ (S : V), PricedGrammars.BranchingGap.sizeTransform G Q x S ≠ (0 : ENNReal))
    (R : V) : ∑' (τ : G.Derivation R), ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob (G.sizeTiltRows Q x) τ) = (1 :
    ENNReal) := by
  have h := sizeTransform_sizeTiltRows hx hfin hne (z := 1) R
  rwa [mul_one, ENNReal.div_self (hne R) (hfin R), sizeTransform_one] at h

open Filter Topology MeasureTheory in
/-- **The size tilt at the radius of convergence is not subcritical.** At strictly positive rows on
a preconditioned productive grammar, with the radius of convergence at a positive `x`
and the transform from the start finite there: a subcritical tilt would have a finite size
generating function at some `z > 1`, which is `Z(x·z)/Z(x)`, so the transform would be finite beyond
the radius of convergence. -/
theorem not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {x : ℝ} (hx : (0 : ℝ) < x) (hW : G.sizeWall Q s = ENNReal.ofReal x)
    (hs : PricedGrammars.BranchingGap.sizeTransform G Q x s ≠ ⊤) : ¬G.IsSubcriticalLaw
    (G.sizeTiltRows Q x) := by
  intro hsub
  have hfin := sizeTransform_ne_top_of_start hG hpre hQ hx hs
  have hne : ∀ S, sizeTransform G Q x S ≠ 0 := fun S => (sizeTransform_pos hG hQ hx S).ne'
  have hP := isProperLaw_sizeTiltRows (fun R p => (hQ R p).le) hx.le hfin hne
  obtain ⟨z, hz, hmgf⟩ := exists_mgf_rowsLaw_ne_top hP hsub
  have hZ : sizeTransform G (G.sizeTiltRows Q x) z s ≠ ⊤ := by
    rw [sizeTransform_eq_mgf G _ hP]
    exact hmgf s
  rw [sizeTransform_sizeTiltRows hx.le hfin hne s] at hZ
  have hbeyond : sizeTransform G Q (x * z) s = ⊤ := by
    refine sizeTransform_eq_top_of_sizeWall_lt ?_
    rw [hW]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hx (zero_lt_one.trans hz))).2
      (lt_mul_of_one_lt_right hx hz)
  rw [hbeyond] at hZ
  exact hZ (ENNReal.div_eq_top.2 (Or.inr ⟨rfl, hfin s⟩))

open Filter Topology MeasureTheory in
open scoped Matrix in
/-- **Finiteness at the start spreads to every rule** of a preconditioned productive grammar, for
the counting series of the unit charge at a positive parameter. -/
theorem sizeTransform_unitCharge_ne_top_of_start {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x : ℝ} (hx : (0 : ℝ) < x)
    (hs : PricedGrammars.BranchingGap.sizeTransform G G.unitCharge x s ≠ ⊤) (R : V) :
    PricedGrammars.BranchingGap.sizeTransform G G.unitCharge x R ≠ ⊤ := by
  rcases (G.reach_iff_eq_or_reach).1 (hpre R) with rfl | h
  · exact hs
  · exact sizeTransform_ne_top_of_reach hG (fun _ _ => one_pos) hx h hs

section

open Filter Topology MeasureTheory
open scoped Matrix
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- Where the counting series of the unit charge is finite, at a parameter `x ≥ 0`, it is a summable
real series. -/
theorem summable_pow_nodeCount {x : ℝ} (hx : 0 ≤ x) {R : V}
    (h : sizeTransform G G.unitCharge x R ≠ ⊤) :
    Summable fun τ : G.Derivation R => x ^ nodeCount τ := by
  rw [sizeTransform_unitCharge] at h
  have := ENNReal.summable_toReal h
  simpa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hx] using this

/-- **The expected size of the Boltzmann law**, the size tilt of the unit charge, is
`Σ_τ |τ|·x^{|τ|}` over the counting series. -/
theorem sizeTiltExpectedSize_unitCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (x : ℝ) (R : V) : G.sizeTiltExpectedSize
    G.unitCharge x R = (∑' (τ : G.Derivation R),
    (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ENNReal) * ENNReal.ofReal x ^
    PricedGrammars.DerivationLaw.nodeCount τ) /
    PricedGrammars.BranchingGap.sizeTransform G G.unitCharge x R := by
  simp [sizeTiltExpectedSize]

/-- **When every derivation from `s` has one size, the singular point of the unit charge is at
infinity**: the counting series is then a monomial. -/
theorem sizeWall_eq_top_of_subsingleton {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (h : (G.attainableSizes
        s).Subsingleton) :
    G.sizeWall G.unitCharge s = ⊤ := by
  have hfin : ∀ y : ℝ, sizeTransform G G.unitCharge y s ≠ ⊤ := by
    intro y
    by_cases hne : (G.attainableSizes s).Nonempty
    · obtain ⟨m, hm⟩ := hne
      rw [sizeTransform_unitCharge,
        RigidDiscoveryExponent.tsum_of_nodeCount G s (fun n => ENNReal.ofReal y ^ n),
        tsum_eq_single m]
      · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      · intro n hn
        have h0 : DerivationSizeCount.exactCount G s n = 0 := by
          rw [DerivationSizeCount.exactCount, Nat.card_eq_zero]
          exact Or.inl ⟨fun ⟨τ, hτ⟩ => hn (h ⟨τ, hτ⟩ hm)⟩
        simp [h0]
    · have : IsEmpty (G.Derivation s) := ⟨fun τ => hne ⟨_, τ, rfl⟩⟩
      rw [sizeTransform_unitCharge, tsum_empty]
      exact ENNReal.zero_ne_top
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hpos : (0 : ℝ) < r + 1 := by positivity
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ G.sizeWall G.unitCharge s := ofReal_le_sizeWall hpos (hfin _)

/-- **A proper subcritical law has a size transform finite past one**: some `y > 1` keeps
`Σ_τ y^{|τ|} P(τ)` finite from every rule. -/
theorem exists_sizeTransform_ne_top_of_isSubcriticalLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) : ∃ y, (1 : ℝ) < y ∧ ∀ (T : V),
    PricedGrammars.BranchingGap.sizeTransform G P y T ≠ ⊤ := by
  obtain ⟨y, hy, h⟩ := exists_mgf_rowsLaw_ne_top hPp hPs
  exact ⟨y, hy, fun T => by rw [sizeTransform_eq_mgf G P hPp]; exact h T⟩

/-- **The radius of convergence of a proper subcritical law is above one**: the size transform is
finite at some parameter past one. -/
theorem one_lt_sizeWall {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (s : V) :
    (1 : ℝ≥0∞) < G.sizeWall P s := by
  obtain ⟨y, hy, hfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hP hPs
  have hy0 : 0 < y := one_pos.trans hy
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal y := (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
    _ ≤ G.sizeWall P s := ofReal_le_sizeWall hy0 (hfin s)

open PricedGrammars.BatchCollision in
/-- At proper strictly positive subcritical rows on a productive skeleton preconditioned at the
start, the size tilt at a finite radius of convergence is not both subcritical and of finite
transform from the start there. -/
theorem not_safe_sizeTiltRows_of_sizeWall_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {xP : ℝ}
    (hW : G.sizeWall P s = ENNReal.ofReal xP) : ¬(PricedGrammars.BranchingGap.sizeTransform
    G P xP s ≠ ⊤ ∧ G.IsSubcriticalLaw (G.sizeTiltRows P xP)) :=
  fun ⟨hs, hsub⟩ => not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq hG hpre hPpos
    (ENNReal.ofReal_pos.1 (hW ▸ zero_lt_one.trans_le (one_le_sizeWall hPp hPsub s))) hW hs hsub

open PricedGrammars.BatchCollision in
/-- On a productive skeleton preconditioned at the start, at a finite singular point of the counting
series of the unit charge the Boltzmann law is not both subcritical and of finite transform from the
start. -/
theorem not_safe_sizeTiltRows_unitCharge_of_sizeWall_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {ρ : ℝ} (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) :
    ¬(PricedGrammars.BranchingGap.sizeTransform G G.unitCharge ρ s ≠ ⊤ ∧
    G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge ρ)) :=
  fun ⟨hs, hsub⟩ => not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq hG hpre
    (fun _ _ => one_pos) (ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)) hW hs hsub

/-- At a positive parameter the named law of the constant weight is the size tilt
of the unit charge. -/
theorem namedRows_const_eq_sizeTiltRows_unitCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {x : ℝ} (hx : (0 : ℝ) < x) : (G.namedRows
        fun _
    _ ↦ x) = G.sizeTiltRows G.unitCharge x :=
  (sizeTiltRows_unitCharge_eq_namedRows hx.le).symm

/-- On a productive skeleton preconditioned at the start, below the radius of
convergence of a strictly positive law, the transform is finite at every rule. -/
theorem sizeTransform_ne_top_of_lt_sizeWall_of_isPositiveLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {x : ℝ}
    (hx : (0 : ℝ) < x) (hxQ : ENNReal.ofReal x < G.sizeWall Q s) (R : V) :
    PricedGrammars.BranchingGap.sizeTransform G Q x R ≠ ⊤ :=
  sizeTransform_ne_top_of_start hG hpre hQ hx (sizeTransform_ne_top_of_lt_sizeWall hxQ) R

end

end Skeleton

end PricedGrammars

end SizeTiltBoltzmann
