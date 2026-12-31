/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
import PricedGrammars.Countable.Finishing

/-!
# The dial on countable skeletons: dial vectors and the least share scale over a class of charges

For a row function `Q` (the rows of a law), a nonnegative function `γ` in place of the charge and a
share scale `𝔰`, a *dial vector* is a vector `y`, finite and positive at every rule, with
`d^γ_Q + M_Q y ≤ 𝔰 y`: by the family of a law, a point `(sp^y, y)` whose share scale is at most `𝔰`
at every rule. Over a class `𝒞` of charges, or over the class `≥0` beside them, the *least share
scale* is `𝔰*_𝒞(Q) = inf {𝔰 ∈ (0, ∞) : a dial vector at 𝔰 for some γ ∈ 𝒞}`, *attained* when the
infimum is itself such a share scale. The five classes are the class `≥0` of the nonnegative
functions in place of the charge, a reading outside the admissible charges, and four classes of
charges: the positive charges (`>0`), the floored charges (`fl`), the charges in `[γ_min, γ_max]`
with a bounded vector (`bd`) and the path-divergent charges (`PD`). The module also gives the total
of the rows of the read-off at share scale `𝔰` (`CountableSkeleton.shareScaleReadOff`).

## Main definitions

* `CountableSkeleton.ChargeClass` — a class of charges, or the class `≥0`, read on pairs of a
  nonnegative function in place of the charge and a vector.
* `CountableSkeleton.IsDialVector` — a dial vector at a share scale.
* `CountableSkeleton.leastShareScale`, `CountableSkeleton.IsLeastShareScaleAttained` — the least
  share scale of a row function over a class of charges, and its attainment.
* `CountableSkeleton.nonnegFunClass`, `CountableSkeleton.positiveChargeClass`,
  `CountableSkeleton.flooredChargeClass`, `CountableSkeleton.boundedChargeClass`,
  `CountableSkeleton.pathDivergentChargeClass` — the five classes.

## Main results

* `CountableSkeleton.tsum_shareScaleReadOff` — for a law and `𝔰 ∈ (0, ∞)`, the read-off at share
  scale `𝔰` totals one at every rule where `Γ̄^{γ,𝔰}_Q` is finite and positive.
* `CountableSkeleton.hasPositiveRuleFloor_lawFamily_of_hasFiniteProductions` — where every rule has
  finitely many productions, at a positive charge, the family of a law at a finite positive vector
  satisfies the positive rule floor (RF).
* `CountableSkeleton.isDialVector_one_iff` — a dial vector at share scale one is a Park
  certificate; `CountableSkeleton.IsDialVector.mono` — a dial vector stays one at a larger share
  scale.
* `CountableSkeleton.leastShareScale_le`, `CountableSkeleton.le_leastShareScale` — the infimum
  property; `CountableSkeleton.leastShareScale_mono` — a smaller class has a larger least share
  scale.
* `CountableSkeleton.positiveChargeClass_le_nonnegFunClass`,
  `CountableSkeleton.flooredChargeClass_le_positiveChargeClass`,
  `CountableSkeleton.boundedChargeClass_le_flooredChargeClass`,
  `CountableSkeleton.pathDivergentChargeClass_le_positiveChargeClass` — the inclusions of the
  classes.

## Modeling decisions

* **A class of charges is read on pairs.** A class is a predicate on the function `γ` in place of
  the charge and a vector, so that the class `bd` (charges in `[γ_min, γ_max]` with a bounded
  vector) is one object with the others; the other four classes ignore the vector.
* **Share scales in `(0, ∞)`.** The infimum runs over finite positive share scales, as the dial
  reads them; it is `⊤` when no share scale qualifies.
* **The path-divergent class** is a positive charge whose sum along every infinite production path
  is infinite: the charge half of path divergence (PD). The other half of (PD), (RF), is a condition
  on shares; at the family's shares at a finite positive vector, on a skeleton with finitely many
  productions at every rule with a positive charge it holds
  (`hasPositiveRuleFloor_lawFamily_of_hasFiniteProductions`), so where every rule has finitely many
  productions this is the class of (PD).
* **Row functions.** As the mean matrix and the charge per node, the dial objects read a row
  function; a law enters through `CountableSkeleton.ProperLaw.rows`.

## Scope

Nothing here identifies a least share scale with a rate; those are statements about these
objects. The discounted expected charge and the read-off at share scale `𝔰` are
`CountableSkeleton.discountedExpectedCharge` and `CountableSkeleton.shareScaleReadOff`.

## Tags

countable skeleton, dial, share scale, least share scale, discounted expected charge, read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **A class of charges**, read on a charge and a vector (so that a class may also constrain the
vector, as `bd` does). -/
abbrev ChargeClass : Type _ := (∀ R, G.Production R → ℝ≥0) → (V → ℝ≥0∞) → Prop

/-- A **dial vector** at share scale `𝔰` for a row function `Q` and a charge `γ`: a vector `y`,
finite and positive at every rule, with `d^γ_Q + M_Q y ≤ 𝔰 y`. -/
def IsDialVector (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞)
    (y : V → ℝ≥0∞) : Prop :=
  (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧ G.chargePerNode γ Q + G.meanMatrix Q • y ≤ s • y

/-- **The least share scale** `𝔰*_𝒞(Q)` of a row function over a class `𝒞` of charges (a predicate
on a charge and a vector): the infimum of the share scales `𝔰 ∈ (0, ∞)` at which a dial vector
exists for some charge of the class. -/
def leastShareScale (C : G.ChargeClass)
    (Q : ∀ R, G.Production R → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {s | 0 < s ∧ s ≠ ⊤ ∧ ∃ γ y, C γ y ∧ G.IsDialVector γ Q s y}

/-- The least share scale is **attained** when it is itself a share scale in `(0, ∞)` with a dial
vector for some charge of the class. -/
def IsLeastShareScaleAttained (C : G.ChargeClass)
    (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  0 < G.leastShareScale C Q ∧ G.leastShareScale C Q ≠ ⊤ ∧
    ∃ γ y, C γ y ∧ G.IsDialVector γ Q (G.leastShareScale C Q) y

/-- **The class `≥0`**: every nonnegative function in place of the charge, zeros included. -/
def nonnegFunClass : G.ChargeClass :=
  fun _ _ => True

/-- **The class `>0`**: the charges positive on every production. -/
def positiveChargeClass : G.ChargeClass :=
  fun γ _ => G.IsPositiveCharge γ

/-- **The class `fl`**: the charges with a charge floor, with or without a ceiling. -/
def flooredChargeClass : G.ChargeClass :=
  fun γ _ => G.HasChargeFloor γ

/-- **The class `bd`**: a charge in `[γ_min, γ_max]` (a floor and a ceiling) with a bounded
vector. -/
def boundedChargeClass : G.ChargeClass :=
  fun γ y => G.HasChargeFloor γ ∧ G.IsBoundedCharge γ ∧ ∃ c : ℝ≥0, ∀ R, y R ≤ c

/-- **The class `PD`**: a positive charge whose sum along every infinite production path (each
production referencing the rule of the next) is infinite. This is the charge half of path divergence
(PD); its share half, the positive rule floor (RF) at the family's shares at a finite positive
vector, holds on a skeleton with finitely many productions at every rule at a positive charge
(`hasPositiveRuleFloor_lawFamily_of_hasFiniteProductions`), so there this class is the class of
(PD). -/
def pathDivergentChargeClass : G.ChargeClass :=
  fun γ _ => G.IsPositiveCharge γ ∧ ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)),
    G.IsProductionPath R p → ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤

variable {G}

/-! ### The read-off at share scale `𝔰` -/

/-- **The read-off at share scale `𝔰` totals one** at a rule where the discounted expected charge
is finite and positive, for `𝔰 ∈ (0, ∞)`. -/
theorem tsum_shareScaleReadOff (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hs : s ≠ ⊤) {R : V} (h0 : G.discountedExpectedCharge γ Q.rows s R ≠ 0)
    (htop : G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) :
    ∑' p, G.shareScaleReadOff γ s Q R p = 1 := by
  have hy := congrFun (isLeast_discountedExpectedCharge γ Q.rows hs0 hs).1 R
  rw [chargePerNode_add_meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul] at hy
  have hrow : ∀ p, G.shareScaleReadOff γ s Q R p =
      Q.rows R p * G.prodCharge γ (G.discountedExpectedCharge γ Q.rows s) p *
        ((G.discountedExpectedCharge γ Q.rows s R)⁻¹ * s⁻¹) := fun p => by
    simp only [shareScaleReadOff, lawFamily_apply, ProperLaw.rows_apply, div_eq_mul_inv, mul_assoc]
  simp_rw [hrow]
  rw [ENNReal.tsum_mul_right, hy, mul_comm s, mul_mul_mul_comm, ENNReal.mul_inv_cancel h0 htop,
    ENNReal.mul_inv_cancel hs0 hs, one_mul]

/-- **The positive rule floor (RF) at the family's shares where every rule has finitely many
productions**: on a skeleton with finitely many productions at every rule, at a charge positive on
every production and a vector finite and positive at every rule, the family of a law satisfies (RF).
-/
theorem hasPositiveRuleFloor_lawFamily_of_hasFiniteProductions (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw)
    {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) :
    G.HasPositiveRuleFloor γ (G.lawFamily γ Q y) := fun R => by
  have := hrow R
  have : Fintype (G.Production R) := Fintype.ofFinite _
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.mpr fun p _ => ENNReal.div_ne_top ?_ (ENNReal.coe_ne_zero.mpr
    (hγ R p).ne')
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (prodCharge_ne_top γ hfin p)) (hpos R).ne'

/-! ### Dial vectors -/

/-- **A dial vector at share scale one is a Park certificate** of finite expected charge. -/
theorem isDialVector_one_iff {γ : ∀ R, G.Production R → ℝ≥0} {Q : ∀ R, G.Production R → ℝ≥0∞}
    {y : V → ℝ≥0∞} : G.IsDialVector γ Q 1 y ↔ G.IsParkCertificate γ Q y := by
  rw [IsDialVector, one_smul]
  exact ⟨fun ⟨h0, h1, h2⟩ => ⟨h0, h1, h2⟩, fun h => ⟨h.pos, h.ne_top, h.le⟩⟩

/-- A dial vector at a share scale is a dial vector at every larger share scale. -/
theorem IsDialVector.mono {γ : ∀ R, G.Production R → ℝ≥0} {Q : ∀ R, G.Production R → ℝ≥0∞}
    {s t : ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsDialVector γ Q s y) (hst : s ≤ t) :
    G.IsDialVector γ Q t y :=
  ⟨h.1, h.2.1, h.2.2.trans fun R => by
    simp only [Pi.smul_apply, smul_eq_mul]
    gcongr⟩

/-! ### The least share scale -/

/-- **The least share scale is at most** every finite positive share scale with a dial vector for a
charge of the class. -/
theorem leastShareScale_le {C : G.ChargeClass}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞} (hs0 : 0 < s) (hs : s ≠ ⊤)
    {γ : ∀ R, G.Production R → ℝ≥0} {y : V → ℝ≥0∞} (hC : C γ y) (hy : G.IsDialVector γ Q s y) :
    G.leastShareScale C Q ≤ s :=
  sInf_le ⟨hs0, hs, γ, y, hC, hy⟩

/-- **The least share scale is the greatest lower bound**: a value that is at most every finite
positive share scale with a dial vector for a charge of the class is at most it. -/
theorem le_leastShareScale {C : G.ChargeClass}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ s, 0 < s → s ≠ ⊤ → ∀ γ y, C γ y → G.IsDialVector γ Q s y → a ≤ s) :
    a ≤ G.leastShareScale C Q :=
  le_sInf fun _ ⟨hs0, hs, γ, y, hC, hy⟩ => h _ hs0 hs γ y hC hy

/-- **A smaller class has a larger least share scale.** -/
theorem leastShareScale_mono {C C' : G.ChargeClass}
    (hCC' : ∀ γ y, C γ y → C' γ y) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.leastShareScale C' Q ≤ G.leastShareScale C Q :=
  sInf_le_sInf fun _ ⟨hs0, hs, γ, y, hC, hy⟩ => ⟨hs0, hs, γ, y, hCC' γ y hC, hy⟩

/-! ### The inclusions of the classes -/

/-- **The class `>0` lies in the class `≥0`.**

Kept, though the proof does not read it: that `γ` is positive. The lemma is the inclusion of one
class in another, and the larger one holds every nonnegative function. -/
theorem positiveChargeClass_le_nonnegFunClass (γ : ∀ R, G.Production R → ℝ≥0)
    (y : V → ℝ≥0∞) : G.positiveChargeClass γ y → G.nonnegFunClass γ y :=
  fun _ => trivial

/-- **The class `fl` lies in the class `>0`**: a charge with a charge floor is positive on every
production. -/
theorem flooredChargeClass_le_positiveChargeClass (γ : ∀ R, G.Production R → ℝ≥0)
    (y : V → ℝ≥0∞) : G.flooredChargeClass γ y → G.positiveChargeClass γ y :=
  fun h => h.hasPerRuleChargeFloor.isPositiveCharge

/-- **The class `bd` lies in the class `fl`**: a charge in `[γ_min, γ_max]` with a bounded vector
has a charge floor. -/
theorem boundedChargeClass_le_flooredChargeClass (γ : ∀ R, G.Production R → ℝ≥0)
    (y : V → ℝ≥0∞) : G.boundedChargeClass γ y → G.flooredChargeClass γ y :=
  fun h => h.1

/-- **The class `PD` lies in the class `>0`**: a path-divergent charge is positive on every
production. -/
theorem pathDivergentChargeClass_le_positiveChargeClass (γ : ∀ R, G.Production R → ℝ≥0)
    (y : V → ℝ≥0∞) : G.pathDivergentChargeClass γ y → G.positiveChargeClass γ y :=
  fun h => h.1

end CountableSkeleton

end PricedGrammars

end
