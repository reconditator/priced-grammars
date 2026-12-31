/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.TreeTransform
public import PricedGrammars.Countable.ChargeTiltBeyondOne
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FixedPointConditionedLawOn
public import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Countable.ChargeTiltReading

/-!
# The fixed points of the tree system as multiplicative functionals of the derivation tree

Let `Q` be a proper law on a countable skeleton with countably many rules, and `fx` a fixed point
of its tree system `T_Q` in `[0, 1]^V` (`CountableSkeleton.IsTreeSystemFixedPoint`). Read on the
law of the derivation tree (`CountableSkeleton.ProperLaw.productionArrayLaw`, the derivation from
`R` being the tree read from the production array from `R`, finished or not), the product of `fx`
over the rules at depth `n` is a martingale whose limit `F` is a multiplicative functional
with `𝔼_R F = fx(R)`; conversely every multiplicative functional with values in `[0, 1]` has means
forming a fixed point, and two with the same means agree almost surely
(`MarkedGaltonWatson.IsMultiplicative.ae_eq_of_lintegral_eq`, read at the production array). The
conditioned law `Q_fx` of `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn`, a law on the
rules where `fx > 0`, is then read on derivation trees: the law of its derivation tree from `R` is
the law of the derivation tree of `Q` from `R` with density `F / fx(R)`. At the finishing
probabilities `F` is the indicator of finishing and `Q_q` is `Q` conditioned on finishing; at the
local extinction probability at `A` it is `Q` conditioned on meeting `A` at finitely many
depths.

## Main results

Throughout: countably many rules (`[Countable V]`), `Q` a proper law, `fx` a fixed point of `T_Q`
in `[0, 1]^V`; no irreducibility, positivity or finishing hypothesis.

* `CountableSkeleton.IsTreeSystemFixedPoint.martingale_prod_generation` — the product of `fx`
  over generation `n` is a martingale for the filtration by depth.
* `CountableSkeleton.IsTreeSystemFixedPoint.ae_tendsto_prodGenerationLimit`,
  `CountableSkeleton.IsTreeSystemFixedPoint.isMultiplicative_prodGenerationLimit`,
  `CountableSkeleton.IsTreeSystemFixedPoint.lintegral_prodGenerationLimit` — its almost-sure limit
  `F` is multiplicative, with `𝔼_R F = fx(R)`.
* `CountableSkeleton.isTreeSystemFixedPoint_lintegral_of_isMultiplicative` — the means of a
  measurable multiplicative functional with values in `[0, 1]` form a fixed point of `T_Q`.
* `CountableSkeleton.prodGenerationLimit_extinctionVector_ae_eq`,
  `CountableSkeleton.prodGenerationLimit_localExtinctionProb_ae_eq` — at the finishing probabilities
  `F` is the indicator of finishing; at the local extinction probability at `A`, the indicator of
  meeting `A` at finitely many depths; almost surely.
* `CountableSkeleton.ProperLaw.map_extendTree_treeLaw_fixedPointConditionedLawOn` — for `R` with
  `fx(R) > 0`, the law of the derivation tree from `R` of `Q_fx`, read over all rules, is the law
  of the derivation tree from `R` of `Q` with density `F / fx(R)`.
* `CountableSkeleton.ProperLaw.map_extendTree_treeLaw_fixedPointConditionedLawOn_eq_cond`,
  `CountableSkeleton.ProperLaw.map_extendTree_treeLaw_extinctionVector_eq_cond`,
  `CountableSkeleton.ProperLaw.map_extendTree_treeLaw_localExtinctionProb_eq_cond` — when `F` is
  the indicator of an event, the tree law of `Q_fx` is the tree law of `Q` conditioned on the
  event; in particular at `q` (finishing) and at `q(·, A)` (local extinction at `A`).
* `CountableSkeleton.chargeTiltRows_eq_fixedPointDualRows` — the charge tilt's rows are the rows of
  the charge table `Q(p|R)·x^{γ(p)}` conditioned by `L_x`;
  `CountableSkeleton.ProperLaw.chargeTiltLaw_productionArrayLaw_tree_eq_toTree`,
  `CountableSkeleton.ProperLaw.chargeTiltLaw_productionArrayLaw_extinct` — for `x ≤ 1` and
  `L_x > 0`, the derivation tree of the tilted law is finite almost surely and is the finished
  derivation `τ` with probability `Q(τ)·x^{Γ(τ)}/L_x(R)`.
* `CountableSkeleton.ProperLaw.treeLaw_chargeTiltLawOfNeTop`,
  `CountableSkeleton.ProperLaw.treeLaw_chargeTiltLaw` — the tree law of the tilted law `Q^{(x)}`
  is the tree law of `Q` with density `x^{Γ(τ)}/L_x(R)` on the finished derivations and `0` on
  the infinite trees: for every `x` with `L_x` positive and finite at every rule (`x > 1`
  included), and at `x ≤ 1` with `L_x > 0`; through
  `CountableSkeleton.ProperLaw.treeLaw_eq_map_withDensity_finishedDerivation` (a finishing law
  whose derivation masses have a density against those of `Q`).

## Modeling decisions

* **Two given laws, compared.** Both sides of the identity are laws read from given objects: the
  tree law of the conditioned law `Q_fx` (built from `Q` and `fx` by
  `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn`) and the tree law of `Q`. The theorem
  says the first has density `F / fx(R)` with respect to the second; nothing installs a law.
* **The rules where `fx > 0`.** `Q_fx` is a law on the system of `{R | fx(R) > 0}`, whose trees
  live over that set of rules; `MarkedGaltonWatson.extendTree` reads them over all rules. Under
  `Q_fx` a production referencing a rule with `fx = 0` has probability zero, so the references
  the system on `{fx > 0}` cuts carry no mass.
* **Functionals of the production array.** A multiplicative functional is a function of the
  production array (`MarkedGaltonWatson.IsMultiplicative`), multiplicative almost surely;
  functionals of the derivation tree are among them. `F` itself is a function of the nodes at every
  depth.
* The charge table `Q·x^γ` (substochastic at `x ≤ 1`) is never read as a tree law; the tilted law
  `Q^{(x)}` (a proper law for `x ≤ 1`) is, and its tree is read through the finished derivations.

## Scope

* Countably many rules are assumed (the events of infinitely many generations are measurable
  through the fibres of the maps to the nodes at each depth).
* The density identity through the limit of the product martingale is proved for fixed points
  of the unweighted tree system `T_Q`; the charge tilt's density is stated on the finished
  derivations (the tilt finishes), where `L_x` is positive and finite at every rule; no statement
  is made where `L_x` vanishes or is infinite at some rule.
* Which fixed points exist, and which conditioned laws are safe, is not treated.

## Tags

countable skeleton, derivation tree, fixed point, multiplicative functional, conditioned law,
Doob transform
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V} {Q : G.ProperLaw} {fx : V → ℝ≥0∞}

/-- A fixed point of the tree system `T_Q` is a fixed point of the tree system of the production
array. -/
theorem IsTreeSystemFixedPoint.weightedGenFun_mult_eq (hfx : G.IsTreeSystemFixedPoint Q.rows fx) :
    weightedGenFun G.mult Q.productionMeasure 1 fx = fx := by
  rw [weightedGenFun_mult_one]
  exact hfx.2

/-! ### Fixed points as multiplicative functionals -/

/-- **The product martingale of a fixed point**: for a fixed point `fx` of `T_Q` in `[0, 1]^V`, the
product of `fx` over the rules at depth `n` of the derivation from `R` is a martingale for
the filtration by depth. -/
theorem IsTreeSystemFixedPoint.martingale_prod_generation [Countable V]
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (R : V) :
    Martingale (fun n ω => ∏ u ∈ generation G.mult n R ω, (fx (typeAt R u)).toReal) filtration
      Q.productionArrayLaw :=
  martingale_prod_generation_of_fixedPoint Q.productionMeasure measurableChildren_mult R
    (fun _ => ENNReal.toReal_nonneg)
    (fun S => (ENNReal.toReal_mono ENNReal.one_ne_top (hfx.1 S)).trans_eq ENNReal.toReal_one)
    (integral_finsuppProd_toReal Q.productionMeasure measurableChildren_mult hfx.1
      hfx.weightedGenFun_mult_eq)

/-- **The product martingale of a fixed point converges**: for a fixed point `fx` of `T_Q` in
`[0, 1]^V`, almost surely the product of `fx` over the rules at depth `n` of the derivation
from `R` tends to `F = prodGenerationLimit G.mult fx R`. -/
theorem IsTreeSystemFixedPoint.ae_tendsto_prodGenerationLimit [Countable V]
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, Tendsto
      (fun n => ∏ u ∈ generation G.mult n R ω, fx (typeAt R u)) atTop
      (𝓝 (prodGenerationLimit G.mult fx R ω)) :=
  MarkedGaltonWatson.ae_tendsto_prodGenerationLimit Q.productionMeasure measurableChildren_mult
    hfx.1 hfx.weightedGenFun_mult_eq R

/-- **The limit is multiplicative**: almost surely `F` at the derivation from `R` is the product of
`F` at the subderivations of the root production's references. Here `F` is the limit of the product
martingale of a fixed point `fx` of `T_Q` in `[0, 1]^V`. -/
theorem IsTreeSystemFixedPoint.isMultiplicative_prodGenerationLimit [Countable V]
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) :
    IsMultiplicative G.mult Q.productionMeasure (prodGenerationLimit G.mult fx) :=
  MarkedGaltonWatson.isMultiplicative_prodGenerationLimit Q.productionMeasure
    measurableChildren_mult hfx.1 hfx.weightedGenFun_mult_eq

/-- **The mean of the limit is the fixed point**: `𝔼_R F = fx(R)`. Here `F` is the limit of the
product martingale of a fixed point `fx` of `T_Q` in `[0, 1]^V`. -/
theorem IsTreeSystemFixedPoint.lintegral_prodGenerationLimit [Countable V]
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (R : V) :
    ∫⁻ ω, prodGenerationLimit G.mult fx R ω ∂Q.productionArrayLaw = fx R :=
  MarkedGaltonWatson.lintegral_prodGenerationLimit Q.productionMeasure measurableChildren_mult
    hfx.1 hfx.weightedGenFun_mult_eq R

/-- **Every multiplicative functional with values in `[0, 1]` gives a fixed point**: the means
`R ↦ 𝔼_R F` form a fixed point of `T_Q` in `[0, 1]^V`. -/
theorem isTreeSystemFixedPoint_lintegral_of_isMultiplicative [Countable V]
    {F : V → Sample G.Production → ℝ≥0∞} (hF : IsMultiplicative G.mult Q.productionMeasure F)
    (hFm : ∀ R, Measurable (F R)) (hF1 : ∀ R ω, F R ω ≤ 1) :
    G.IsTreeSystemFixedPoint Q.rows fun R => ∫⁻ ω, F R ω ∂Q.productionArrayLaw := by
  refine ⟨fun R => lintegral_le_one_of_le_one Q.productionMeasure (hF1 R), ?_⟩
  rw [← weightedGenFun_mult_one]
  exact hF.weightedGenFun_lintegral Q.productionMeasure measurableChildren_mult hFm

/-- **The finishing probabilities are the fixed point of the indicator of finishing**: `F =
𝟙_{finite}` is the limit of the product martingale of `q`, almost surely. -/
theorem prodGenerationLimit_extinctionVector_ae_eq [Countable V] (Q : G.ProperLaw) (R : V) :
    prodGenerationLimit G.mult (G.extinctionVector Q.rows) R =ᵐ[Q.productionArrayLaw]
      (Extinct G.mult R).indicator 1 := by
  have h := ae_eq_prodGenerationLimit_extinct Q.productionMeasure measurableChildren_mult R
  rw [show (fun S => markArrayLaw Q.productionMeasure (Extinct G.mult S)) =
    G.extinctionVector Q.rows from funext fun S => productionArrayLaw_extinct Q S] at h
  exact h.symm

/-- **The local extinction probability at `A` is the fixed point of the indicator of local
extinction at `A`**: `F = 𝟙_{A met at finitely many depths}` is the limit of the product
martingale of `q(·, A)`, almost surely. -/
theorem prodGenerationLimit_localExtinctionProb_ae_eq [Countable V] (Q : G.ProperLaw)
    (A : Set V) (R : V) :
    prodGenerationLimit G.mult (G.localExtinctionProb Q.rows A) R =ᵐ[Q.productionArrayLaw]
      (LocallyExtinct G.mult A R).indicator 1 := by
  have h := ae_eq_prodGenerationLimit_locallyExtinct Q.productionMeasure measurableChildren_mult
    A R
  rw [show (fun S => markArrayLaw Q.productionMeasure (LocallyExtinct G.mult A S)) =
    G.localExtinctionProb Q.rows A from
      funext fun S => productionArrayLaw_locallyExtinct Q A S] at h
  exact h.symm

/-! ### The tree law of the conditioned law of a fixed point -/

/-- **The tree law of the conditioned law of a fixed point** (a reading of two given laws): for a
fixed point `fx` of `T_Q` in `[0, 1]^V` and a rule `R` with `fx(R) > 0`, the law of the
derivation tree from `R` of the conditioned law `Q_fx` (a law on the rules where `fx > 0`, its
trees read as trees over all rules) is the law of the derivation tree from `R` of `Q` with density
`F / fx(R)`, `F` the limit of the product martingale of `fx`. -/
theorem ProperLaw.map_extendTree_treeLaw_fixedPointConditionedLawOn [Countable V]
    (Q : G.ProperLaw) (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (R : {R | 0 < fx R}) :
    ((Q.fixedPointConditionedLawOn fx hfx).treeLaw R).map (extendTree {R | 0 < fx R}) =
      (Q.productionArrayLaw.withDensity fun ω =>
        (fx R.1)⁻¹ * prodGenerationLimit G.mult fx R.1 ω).map (tree G.mult R.1) := by
  classical
  set μ' : ∀ R, Measure (G.Production R) := fun R =>
    if h : 0 < fx R then (Q.fixedPointConditionedLawOn fx hfx).productionMeasure ⟨R, h⟩
    else Q.productionMeasure R with hμ'_def
  have hprob : ∀ R, IsProbabilityMeasure (μ' R) := fun R => by
    simp only [hμ'_def]
    split_ifs <;> infer_instance
  have hfx1 : ∀ S, fx S ≤ 1 := hfx.1
  have hfix := hfx.weightedGenFun_mult_eq
  have hpos : ∀ S, 0 < fx S → fx S • μ' S =
      (Q.productionMeasure S).withDensity fun p => (G.mult S p).prod fun T k => fx T ^ k := by
    intro S hS
    rw [Measure.ext_iff_singleton]
    intro p
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton p),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      ProperLaw.productionMeasure_singleton]
    simp only [hμ'_def, dif_pos hS, ProperLaw.productionMeasure_singleton,
      ProperLaw.fixedPointConditionedLawOn_rows, fixedPointDualRows_apply]
    rw [ENNReal.mul_div_cancel hS.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (hfx1 S)),
      smul_eq_mul, mul_comm]
  have hA : ∀ R : {R | 0 < fx R}, ∀ᵐ p ∂μ' R.1, ∀ S, G.mult R.1 p S ≠ 0 → S ∈ {R | 0 < fx R} := by
    intro R
    rw [ae_iff]
    simp only [hμ'_def]
    rw [dif_pos (show 0 < fx R.1 from R.2), ProperLaw.productionMeasure,
      PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    refine Set.disjoint_left.2 fun p hp hbad => ?_
    push Not at hbad
    obtain ⟨S, hS, hSA⟩ := hbad
    have h0 : fx S = 0 := by
      simpa using hSA
    exact hp (ProperLaw.fixedPointConditionedLawOn_rows_eq_zero hfx R p hS h0)
  have hlaw : (Q.fixedPointConditionedLawOn fx hfx).treeLaw R =
      MarkedGaltonWatson.treeLaw (restrictChildren G.mult {R | 0 < fx R})
        (fun R : {R | 0 < fx R} => μ' R.1) R := by
    rw [ProperLaw.treeLaw]
    congr 1
    funext R'
    simp only [hμ'_def]
    rw [dif_pos (show 0 < fx R'.1 from R'.2)]
  have h1 := map_extendTree_treeLaw {R | 0 < fx R} μ' measurableChildren_mult hA R
  have h2 := smul_treeLaw_eq_map_withDensity Q.productionMeasure μ' measurableChildren_mult hfx1
    hfix hpos R.1
  have hne : fx R.1 ≠ 0 := R.2.ne'
  have hne' : fx R.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hfx1 R.1)
  rw [hlaw, h1, show (fun ω => (fx R.1)⁻¹ * prodGenerationLimit G.mult fx R.1 ω) =
    (fx R.1)⁻¹ • prodGenerationLimit G.mult fx R.1 from rfl,
    withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hne), Measure.map_smul, ← h2, smul_smul,
    ENNReal.inv_mul_cancel hne hne', one_smul]

/-- **When the limit is the indicator of an event, the conditioned law is `Q` conditioned on the
event**: if the limit `F` of the product martingale of a fixed point `fx` is almost surely the
indicator of an event `E` of the derivation from `R` (`fx(R) > 0`), then the law of the derivation
tree from `R` of `Q_fx` is the law of the derivation tree from `R` of `Q` conditioned on `E`. -/
theorem ProperLaw.map_extendTree_treeLaw_fixedPointConditionedLawOn_eq_cond [Countable V]
    (Q : G.ProperLaw) (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (R : {R | 0 < fx R})
    {E : Set (Sample G.Production)} (hE : MeasurableSet E)
    (hF : prodGenerationLimit G.mult fx R.1 =ᵐ[Q.productionArrayLaw] E.indicator 1) :
    ((Q.fixedPointConditionedLawOn fx hfx).treeLaw R).map (extendTree {R | 0 < fx R}) =
      (ProbabilityTheory.cond Q.productionArrayLaw E).map (tree G.mult R.1) := by
  have hmass : Q.productionArrayLaw E = fx R.1 := by
    rw [← lintegral_indicator_one hE, ← lintegral_congr_ae hF,
      hfx.lintegral_prodGenerationLimit R.1]
  rw [Q.map_extendTree_treeLaw_fixedPointConditionedLawOn hfx R, ProbabilityTheory.cond, hmass]
  congr 1
  have e : (fun ω => (fx R.1)⁻¹ * prodGenerationLimit G.mult fx R.1 ω) =ᵐ[Q.productionArrayLaw]
      E.indicator fun _ => (fx R.1)⁻¹ := by
    filter_upwards [hF] with ω h
    rw [h]
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [withDensity_congr_ae e, withDensity_indicator hE, withDensity_const]

/-- **The conditioned law at the finishing probabilities is `Q` conditioned on finishing**: at a
rule with `q(R) > 0`, the law of the derivation tree from `R` of `Q_q` (`Q_fin`) is the law of the
derivation tree from `R` of `Q` conditioned on the derivation being finite. -/
theorem ProperLaw.map_extendTree_treeLaw_extinctionVector_eq_cond [Countable V] (Q : G.ProperLaw)
    (R : {R | 0 < G.extinctionVector Q.rows R}) :
    ((Q.fixedPointConditionedLawOn (G.extinctionVector Q.rows)
      (isTreeSystemFixedPoint_extinctionVector Q)).treeLaw R).map
        (extendTree {R | 0 < G.extinctionVector Q.rows R}) =
      (ProbabilityTheory.cond Q.productionArrayLaw (Extinct G.mult R.1)).map
        (tree G.mult R.1) :=
  Q.map_extendTree_treeLaw_fixedPointConditionedLawOn_eq_cond _ R
    (measurableSet_extinct measurableChildren_mult R.1)
    (prodGenerationLimit_extinctionVector_ae_eq Q R.1)

/-- **The conditioned law at the local extinction probability is `Q` conditioned on local
extinction**: at a rule with `q(R, A) > 0`, the law of the derivation tree from `R` of the law
conditioned by `q(·, A)` is the law of the derivation tree from `R` of `Q` conditioned on `A`
being met at finitely many depths. -/
theorem ProperLaw.map_extendTree_treeLaw_localExtinctionProb_eq_cond [Countable V]
    (Q : G.ProperLaw) (A : Set V) (R : {R | 0 < G.localExtinctionProb Q.rows A R}) :
    ((Q.fixedPointConditionedLawOn (G.localExtinctionProb Q.rows A)
      ⟨fun R => localExtinctionProb_le_one Q A R, generatingMap_localExtinctionProb Q A⟩).treeLaw
        R).map
        (extendTree {R | 0 < G.localExtinctionProb Q.rows A R}) =
      (ProbabilityTheory.cond Q.productionArrayLaw (LocallyExtinct G.mult A R.1)).map
        (tree G.mult R.1) :=
  Q.map_extendTree_treeLaw_fixedPointConditionedLawOn_eq_cond _ R
    (measurableSet_locallyExtinct measurableChildren_mult A R.1)
    (prodGenerationLimit_localExtinctionProb_ae_eq Q A R.1)

/-- **The charge tilt is the conditioned rows construction at the charge table**: its rows are the
rows of the table `Q(p|R)·x^{γ(p)}` conditioned by the vector `L_x`, the charge transform. -/
theorem chargeTiltRows_eq_fixedPointDualRows (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (x : ℝ≥0∞) :
    G.chargeTiltRows γ Q x =
      G.fixedPointDualRows (fun R p => Q R p * x ^ (γ R p : ℝ)) (G.chargeTransform γ Q x) :=
  rfl

/-- **The derivation tree of the charge tilt**: for `x ≤ 1` and `L_x > 0` at every rule, the tree
from `R` of the tilted law `Q^{(x)}` is the finished derivation `τ` with probability
`Q(τ)·x^{Γ(τ)}/L_x(R)`. -/
theorem ProperLaw.chargeTiltLaw_productionArrayLaw_tree_eq_toTree (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {x : ℝ≥0∞} (hx : x ≤ 1) (hL : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    {R : V} (τ : G.Derivation R) :
    (Q.chargeTiltLaw γ hx hL).productionArrayLaw {ω | tree G.mult R ω = τ.toTree} =
      G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal /
        G.chargeTransform γ Q.rows x R := by
  rw [productionArrayLaw_tree_eq_toTree, ProperLaw.chargeTiltLaw_rows,
    derivMass_chargeTiltRows γ (fun R => (hL R).ne') fun R => ne_top_of_le_ne_top
      (extinctionVector_ne_top Q R) (chargeTransform_le_extinctionVector γ Q.rows hx R)]

/-- **The derivation tree of the charge tilt is finite almost surely**: for `x ≤ 1` and `L_x > 0`
at every rule. -/
theorem ProperLaw.chargeTiltLaw_productionArrayLaw_extinct (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {x : ℝ≥0∞} (hx : x ≤ 1) (hL : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (R : V) : (Q.chargeTiltLaw γ hx hL).productionArrayLaw (Extinct G.mult R) = 1 := by
  rw [productionArrayLaw_extinct, ProperLaw.chargeTiltLaw_rows,
    isFinishing_chargeTiltRows γ (fun R => (hL R).ne') fun R => ne_top_of_le_ne_top
      (extinctionVector_ne_top Q R) (chargeTransform_le_extinctionVector γ Q.rows hx R)]
  rfl

/-- **A finishing law whose finished derivations have a density reads as a density**: if the
derivation of `Q'` from `R` finishes almost surely and every finished derivation `τ` has mass
`Q'(τ) = Q(τ)·D(τ)`, then the law of the derivation tree of `Q'` from `R` is the law of the
derivation tree of `Q` from `R` with density `D` on the finished derivations and `0` on the
infinite trees. -/
theorem ProperLaw.treeLaw_eq_map_withDensity_finishedDerivation [Countable V]
    (Q Q' : G.ProperLaw) (R : V) (hfin : Q'.productionArrayLaw (Extinct G.mult R) = 1)
    (D : G.Derivation R → ℝ≥0∞)
    (hmass : ∀ τ : G.Derivation R, G.derivMass Q'.rows τ = G.derivMass Q.rows τ * D τ) :
    Q'.treeLaw R = (Q.productionArrayLaw.withDensity fun ω =>
      (finishedDerivation R ω).elim 0 D).map (tree G.mult R) := by
  have hT := measurable_tree (P := G.Production) measurableChildren_mult R
  ext B hB
  have hS : MeasurableSet (tree G.mult R ⁻¹' B) := hT hB
  rw [Measure.map_apply hT hB, ProperLaw.treeLaw, MarkedGaltonWatson.treeLaw,
    Measure.map_apply hT hB, withDensity_apply' _ (tree G.mult R ⁻¹' B),
    ← lintegral_indicator hS, ← lintegral_indicator_one hS]
  have hae : (tree G.mult R ⁻¹' B).indicator (1 : Sample G.Production → ℝ≥0∞)
      =ᵐ[Q'.productionArrayLaw] fun ω => (finishedDerivation R ω).elim 0 fun τ =>
        B.indicator (1 : (Address V → Option (Σ R, G.Production R)) → ℝ≥0∞) τ.toTree := by
    have h0 : Q'.productionArrayLaw (Extinct G.mult R)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_extinct measurableChildren_mult R)).2 hfin
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    have hω' : ω ∈ Extinct G.mult R := by simpa using hω
    cases h : finishedDerivation R ω with
    | none => exact absurd hω' (finishedDerivation_eq_none_iff.1 h)
    | some τ =>
      rw [Option.elim_some, ← finishedDerivation_eq_some_iff.1 h]
      rfl
  have hpt : ∀ ω, (tree G.mult R ⁻¹' B).indicator (fun ω => (finishedDerivation R ω).elim 0 D) ω =
      (finishedDerivation R ω).elim 0 fun τ => B.indicator 1 τ.toTree * D τ := by
    intro ω
    cases h : finishedDerivation R ω with
    | none => simp [h]
    | some τ =>
      have h' := finishedDerivation_eq_some_iff.1 h
      by_cases hB' : τ.toTree ∈ B
      · have : ω ∈ tree G.mult R ⁻¹' B := by simpa [Set.mem_preimage, h'] using hB'
        simp [Set.indicator_of_mem this, h, Set.indicator_of_mem hB']
      · have : ω ∉ tree G.mult R ⁻¹' B := by simpa [Set.mem_preimage, h'] using hB'
        simp [Set.indicator_of_notMem this, Set.indicator_of_notMem hB']
  rw [lintegral_congr_ae hae, lintegral_finishedDerivation, lintegral_congr fun ω => hpt ω,
    lintegral_finishedDerivation]
  refine tsum_congr fun τ => ?_
  rw [hmass, mul_assoc, mul_comm (D τ)]

/-- **The tree law of the charge tilt has density `x^Γ/L_x(R)` on the finished trees**: for any
`x` with `L_x` positive and finite at every rule (`x > 1` included), the law of the derivation
tree from `R` of the tilted law `Q^{(x)}` is the law of the derivation tree from `R` of `Q` with
density `x^{Γ(τ)}/L_x(R)` at a finished derivation `τ` and `0` on the infinite trees. -/
theorem ProperLaw.treeLaw_chargeTiltLawOfNeTop [Countable V] (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) (x : ℝ≥0∞) (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) (R : V) :
    (Q.chargeTiltLawOfNeTop γ x h0 htop).treeLaw R =
      (Q.productionArrayLaw.withDensity fun ω => (finishedDerivation R ω).elim 0 fun τ =>
        x ^ (τ.accumulatedCharge γ).toReal / G.chargeTransform γ Q.rows x R).map
          (tree G.mult R) := by
  refine Q.treeLaw_eq_map_withDensity_finishedDerivation _ R ?_ _ fun τ => ?_
  · rw [productionArrayLaw_extinct, ProperLaw.chargeTiltLawOfNeTop_rows,
      isFinishing_chargeTiltRows γ (fun R => (h0 R).ne') htop]
    rfl
  · rw [ProperLaw.chargeTiltLawOfNeTop_rows, derivMass_chargeTiltRows γ (fun R => (h0 R).ne') htop,
      mul_div_assoc]

/-- **The tree law of the charge tilt at `x ≤ 1`** (`L_x > 0` at every rule): the law of the
derivation tree from `R` of `Q^{(x)}` is the law of the derivation tree from `R` of `Q` with
density `x^{Γ(τ)}/L_x(R)` at a finished derivation `τ` and `0` on the infinite trees. -/
theorem ProperLaw.treeLaw_chargeTiltLaw [Countable V] (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {x : ℝ≥0∞} (hx : x ≤ 1) (hL : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (R : V) :
    (Q.chargeTiltLaw γ hx hL).treeLaw R =
      (Q.productionArrayLaw.withDensity fun ω => (finishedDerivation R ω).elim 0 fun τ =>
        x ^ (τ.accumulatedCharge γ).toReal / G.chargeTransform γ Q.rows x R).map
          (tree G.mult R) :=
  Q.treeLaw_chargeTiltLawOfNeTop γ x hL (fun R => ne_top_of_le_ne_top
    (extinctionVector_ne_top Q R) (chargeTransform_le_extinctionVector γ Q.rows hx R)) R

end CountableSkeleton

end PricedGrammars
