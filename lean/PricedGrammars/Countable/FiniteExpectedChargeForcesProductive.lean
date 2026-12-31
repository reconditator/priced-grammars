/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Escort
public import PricedGrammars.Countable.GeometricMixture
import PricedGrammars.Countable.BoundedChargeChart
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ForcedProductiveSkeleton
import PricedGrammars.Countable.WidenedChart

/-!
# A law of finite expected charge forces a productive skeleton under a charge floor

Under a charge floor `c ≤ γ`, the expected charge of a law from a rule is at least `c` times its
expected size there; so a law of finite expected charge from a rule has finite expected size from
it, its derivations from that rule finish with probability one, and the rule is productive. A law
of finite expected charge from every rule therefore exists only on a productive skeleton. So does
a share profile whose chart is a law (`CountableSkeleton.productive_of_tsum_chart_eq_one`) or
whose least fixed point is bounded over the rules. The statements of the chart that assume a
productive skeleton beside such a hypothesis hold without it; they are stated here.

## Main results

* `CountableSkeleton.isProductive_of_expectedCharge_ne_top` — under a charge floor, a law whose
  expected charge from a rule is finite makes that rule productive.
* `CountableSkeleton.productive_of_hasFiniteExpectedCharge`,
  `CountableSkeleton.productive_of_mem_lawsOfFiniteExpectedCharge` — under a charge floor, a law of
  finite expected charge from every rule forces a productive skeleton.
* `CountableSkeleton.productive_of_mem_boundedChargeProfiles` — under a charge floor, a share
  profile whose least fixed point is bounded forces a productive skeleton.
* `CountableSkeleton.productive_of_chart_eq_rows` — under a charge floor, a share profile whose
  chart is the rows of a law forces a productive skeleton.
* Under a charge floor, with no productive skeleton:
  `CountableSkeleton.harmonicPart_fibre_eq_of_hasChargeFloor` (the fibre over a law of finite
  expected charge is the cone of finite harmonic vectors),
  `CountableSkeleton.isExactProfile_iff_eq_chartInv_of_hasChargeFloor` (a profile pricing a law is
  exact exactly at the read-off),
  `CountableSkeleton.chartInv_eq_of_isExactProfile_of_hasChargeFloor`,
  `CountableSkeleton.eq_lawFamily_add_harmonicPart_of_hasChargeFloor`,
  `CountableSkeleton.existsUnique_isExactProfile_chart_eq_of_hasChargeFloor`,
  `CountableSkeleton.existsUnique_mem_boundedChargeProfiles_chart_eq_of_hasChargeFloor`,
  `CountableSkeleton.bijOn_chart_boundedChargeProfiles_of_hasChargeFloor` (the bounded-charge
  chart, both sides empty off a productive skeleton),
  `CountableSkeleton.exists_mem_lawsOfFiniteExpectedCharge_geometricMixtureRows_of_hasChargeFloor`
  and `CountableSkeleton.exists_mem_lawsOfFiniteExpectedCharge_escortRows_of_hasChargeFloor`.

## Modeling decisions

* **The vacuity route.** Each statement after the five forcing lemmas is the library statement of
  the same name without the suffix `_of_hasChargeFloor` (in `PricedGrammars.Countable.WidenedChart`,
  `PricedGrammars.Countable.Chart`, `PricedGrammars.Countable.BoundedChargeChart`,
  `PricedGrammars.Countable.GeometricMixture`, `PricedGrammars.Countable.Escort`), with the
  productive skeleton dropped and every other hypothesis kept; for the last two a charge floor is
  added in its place. The productive skeleton is derived from the other hypotheses: a law of finite
  expected charge, a chart equal to the rows of a law (the rows sum to one), or a bounded least
  fixed point.
* **The floor.** A charge floor is a single `c > 0` at most the charge of every production
  (`CountableSkeleton.HasChargeFloor`); it bounds the expected size by the expected charge
  (`CountableSkeleton.mul_expectedSize_le_expectedCharge`), and finite expected size from a rule
  gives finishing with probability one there
  (`CountableSkeleton.extinctionVector_eq_one_of_expectedSize_ne_top`).

## Scope

* The charge floor is assumed throughout; this module proves nothing without it. (On the chain of
  `PricedGrammars.Witness.CountableNonProductiveFixedPointWitness`, which has no floor, no rule is
  productive; its one law at the charge `2^{-n}` is not treated here.)
* The bijections of the chart onto the laws of finite expected charge are not stated here: on a
  skeleton that is not productive the profiles exist while no law has finite expected charge (the
  loop of `PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness`), so they need a
  productive skeleton.
* Whether the other hypotheses of each statement are all needed is not decided here.

## Tags

countable skeleton, productive, charge floor, law of finite expected charge, chart, harmonic
part, bounded charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-- **A finite expected charge from a rule makes it productive** under a charge floor: the expected
size there is at most the expected charge divided by the floor, so the law's derivations from the
rule finish with probability one. -/
theorem isProductive_of_expectedCharge_ne_top (hfl : G.HasChargeFloor γ) (Q : G.ProperLaw)
    {R : V} (hR : G.expectedCharge γ Q.rows R ≠ ⊤) : G.IsProductive R := by
  obtain ⟨c, hc, hcγ⟩ := hfl
  have hsize : G.expectedSize Q.rows R ≠ ⊤ := fun h => by
    have := mul_expectedSize_le_expectedCharge Q hcγ R
    rw [h, ENNReal.mul_top (by exact_mod_cast hc.ne')] at this
    exact hR (top_le_iff.1 this)
  apply isProductive_of_extinctionVector_ne_zero (Q := Q.rows)
  rw [extinctionVector_eq_one_of_expectedSize_ne_top Q hsize]
  exact one_ne_zero

/-- **A law of finite expected charge forces a productive skeleton** under a charge floor. -/
theorem productive_of_hasFiniteExpectedCharge (hfl : G.HasChargeFloor γ) (Q : G.ProperLaw)
    (hQ : G.HasFiniteExpectedCharge γ Q.rows) : G.Productive := fun R =>
  isProductive_of_expectedCharge_ne_top hfl Q (hQ R)

/-- **A member of `Lfc_γ`, a strictly positive law of finite expected charge, forces a productive
skeleton** under a charge floor. -/
theorem productive_of_mem_lawsOfFiniteExpectedCharge (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) : G.Productive :=
  productive_of_hasFiniteExpectedCharge hfl Q hQ.2

/-- **A bounded-charge profile forces a productive skeleton** under a charge floor: its least fixed
point is a supersolution finite at every rule. -/
theorem productive_of_mem_boundedChargeProfiles (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) : G.Productive :=
  productive_of_isSupersolution_ne_top hfl (fun R => (hm.1.2 R).le)
    (chargedPhiAtShares_chargedLfp γ m).le fun R =>
      ne_top_of_le_ne_top hm.2.ne (le_iSup (G.chargedLfp γ m) R)

/-- **A profile whose chart is a law forces a productive skeleton** under a charge floor. -/
theorem productive_of_chart_eq_rows (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsShareProfile m) {Q : G.ProperLaw} (hQ : G.chart γ m = Q.rows) : G.Productive :=
  productive_of_tsum_chart_eq_one hfl (fun R => (hm.2 R).le) fun R => by
    rw [hQ]; exact Q.tsum_rows R

/-- **The fibre over a law of finite expected charge**, with no productive skeleton: under a charge
floor, the harmonic parts of the profiles pricing `Q ∈ Lfc_γ` are exactly the finite `M_Q`-harmonic
vectors. The class `Lfc_γ` is that of the strictly positive laws of finite expected charge. -/
theorem harmonicPart_fibre_eq_of_hasChargeFloor (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw}
    (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) :
    {h | ∃ m, G.IsShareProfile m ∧ G.chart γ m = Q.rows ∧
        G.harmonicPart γ m (G.chargedLfp γ m) = h} =
      {h | (G.meanMatrix Q.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} :=
  harmonicPart_fibre_eq (productive_of_mem_lawsOfFiniteExpectedCharge hfl hQ) hfl hQ

/-- **Exact exactly at the read-off**, with no productive skeleton: under a charge floor, a share
profile whose chart is a law `Q` is exact iff it is the exact read-off of `Q`. -/
theorem isExactProfile_iff_eq_chartInv_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) {Q : G.ProperLaw}
    (hQ : G.chart γ m = Q.rows) : G.IsExactProfile γ m ↔ m = G.chartInv γ Q :=
  isExactProfile_iff_eq_chartInv (productive_of_chart_eq_rows hfl hm hQ) hfl hm hQ

/-- **The read-off inverts the chart at an exact profile**, with no productive skeleton: under a
charge floor, an exact share profile whose chart is a law `Q` is the exact read-off of `Q`. -/
theorem chartInv_eq_of_isExactProfile_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (hex : G.IsExactProfile γ m)
    {Q : G.ProperLaw} (hQ : G.chart γ m = Q.rows) : G.chartInv γ Q = m :=
  chartInv_eq_of_isExactProfile (productive_of_chart_eq_rows hfl hm hQ) hfl hm hex hQ

/-- **Every profile is a family point of its output**, with no productive skeleton: under a charge
floor, a share profile whose chart is a law `Q` is the family point of `Q` at the expected charge
plus its harmonic part. -/
theorem eq_lawFamily_add_harmonicPart_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) {Q : G.ProperLaw}
    (hQ : G.chart γ m = Q.rows) :
    m = G.lawFamily γ Q (G.expectedCharge γ Q.rows + G.harmonicPart γ m (G.chargedLfp γ m)) :=
  eq_lawFamily_add_harmonicPart (productive_of_chart_eq_rows hfl hm hQ) hfl hm hQ

/-- **One exact profile per law of finite expected charge**, with no productive skeleton: under a
charge floor, exactly one exact share profile prices `Q ∈ Lfc_γ`. The class `Lfc_γ` is that of the
strictly positive laws of finite expected charge. -/
theorem existsUnique_isExactProfile_chart_eq_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    {Q : G.ProperLaw} (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) :
    ∃! m, (G.IsShareProfile m ∧ G.IsExactProfile γ m) ∧ G.chart γ m = Q.rows :=
  existsUnique_isExactProfile_chart_eq (productive_of_mem_lawsOfFiniteExpectedCharge hfl hQ) hfl hQ

/-- **One bounded-charge profile per law of bounded expected charge**, with no productive skeleton:
under a charge floor, a strictly positive law whose expected charge is bounded over the rules is
priced by exactly one bounded-charge profile. -/
theorem existsUnique_mem_boundedChargeProfiles_chart_eq_of_hasChargeFloor
    (hfl : G.HasChargeFloor γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hX : ⨆ R, G.expectedCharge γ Q.rows R ≠ ⊤) :
    ∃! m, m ∈ G.boundedChargeProfiles γ ∧ G.chart γ m = Q.rows :=
  existsUnique_mem_boundedChargeProfiles_chart_eq
    (productive_of_hasFiniteExpectedCharge hfl Q fun R =>
      ne_top_of_le_ne_top hX (le_iSup (G.expectedCharge γ Q.rows) R)) hfl hQ hX

/-- **The bounded-charge chart**, with no productive skeleton: under a charge floor and a bounded
charge, the chart is a bijection from the bounded-charge profiles `𝔗_γ` onto the strictly positive
laws with `‖M_Q‖_∞ < ∞` and `ρ_∞(M_Q) < 1`. Off a productive skeleton both sides are empty. -/
theorem bijOn_chart_boundedChargeProfiles_of_hasChargeFloor (hfl : G.HasChargeFloor γ)
    (hb : G.IsBoundedCharge γ) :
    Set.BijOn (G.chart γ) (G.boundedChargeProfiles γ)
      (ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).linftyNorm ≠ ⊤ ∧
        (G.meanMatrix Q.rows).linftySpectralRadius < 1}) := by
  by_cases hG : G.Productive
  · exact bijOn_chart_boundedChargeProfiles hG hfl hb
  refine ⟨fun m hm => (hG (productive_of_mem_boundedChargeProfiles hfl hm)).elim,
    fun m hm => (hG (productive_of_mem_boundedChargeProfiles hfl hm)).elim, ?_⟩
  rintro _ ⟨Q, ⟨-, hQ⟩, rfl⟩
  have hX := (iSup_expectedCharge_ne_top_iff hfl hb Q).2 hQ
  exact (hG (productive_of_hasFiniteExpectedCharge hfl Q fun R =>
    ne_top_of_le_ne_top hX (le_iSup (G.expectedCharge γ Q.rows) R))).elim

/-- **Geometric mixtures stay in `Lfc_γ`** under a charge floor, with no productive skeleton: for
`P, Q ∈ Lfc_γ` and `α ∈ [0, 1]` the geometric mixture of their rows is a law of `Lfc_γ`. The class
`Lfc_γ` is that of the strictly positive laws of finite expected charge. -/
theorem exists_mem_lawsOfFiniteExpectedCharge_geometricMixtureRows_of_hasChargeFloor
    (hfl : G.HasChargeFloor γ) {P Q : G.ProperLaw} (hP : P ∈ G.lawsOfFiniteExpectedCharge γ)
    (hQ : Q ∈ G.lawsOfFiniteExpectedCharge γ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ L ∈ G.lawsOfFiniteExpectedCharge γ, L.rows = G.geometricMixtureRows P.rows Q.rows α :=
  exists_mem_lawsOfFiniteExpectedCharge_geometricMixtureRows γ
    (productive_of_mem_lawsOfFiniteExpectedCharge hfl hP) hP hQ hα0 hα1

/-- **Escorts stay in `Lfc_γ`** under a charge floor, with no productive skeleton: for `P ∈ Lfc_γ`
and `β ≥ 1` the escort of its rows is a law of `Lfc_γ`. The class `Lfc_γ` is that of the strictly
positive laws of finite expected charge. -/
theorem exists_mem_lawsOfFiniteExpectedCharge_escortRows_of_hasChargeFloor
    (hfl : G.HasChargeFloor γ) {P : G.ProperLaw} (hP : P ∈ G.lawsOfFiniteExpectedCharge γ)
    {β : ℝ} (hβ : 1 ≤ β) :
    ∃ L ∈ G.lawsOfFiniteExpectedCharge γ, L.rows = G.escortRows P.rows β :=
  exists_mem_lawsOfFiniteExpectedCharge_escortRows γ
    (productive_of_mem_lawsOfFiniteExpectedCharge hfl hP) hP hβ

end CountableSkeleton

end PricedGrammars

end
