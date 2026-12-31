/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.FlowsAndUses
import PricedGrammars.Countable.SpineRootChoice
import PricedGrammars.Countable.WidenedChart

/-!
# Tree-law visitation, tree-law expected uses and identification, each as one statement

Statements about measuring a law on a countable skeleton, each a conjunction of facts proved in
`PricedGrammars/Countable/Visitation.lean`, `PricedGrammars/Countable/FlowsAndUses.lean`,
`PricedGrammars/Countable/DerivationLawIdentification.lean` and the widened chart, stated here
whole.

## Main results

* `CountableSkeleton.additiveContract_treeLaw` — under the law of the derivation tree of every
  proper law, the expected total of a statistic over all generations is `Σ_R Gr_Q(s, R)·⟨f⟩_R`, the
  tree-law visitation is `Gr_Q(s, ·)` and the tree-law expected uses are `Gr_Q(s, R)·Q(p|R)`, in
  `[0, ∞]`.
* `CountableSkeleton.additiveContract_finished` — the same three readings over the finished
  derivations at a law that finishes from `s`.
* `CountableSkeleton.treeLawVisitationSolutions` — every finite solution of `v = 𝟙_s + M_Qᵀ v` is
  `Gr_Q(s, ·) + ϰ` with `ϰ` a finite invariant measure; where `Gr_Q(s, ·)` is finite, the finite
  solutions are exactly these; and `Gr_Q(s, ·)` is the least solution.
* `CountableSkeleton.treeLawExpectedUsesCharacterization` — a vector with the rows of `Q` and finite
  rule masses is some law's expected uses under the tree law iff it conserves flow and its rule
  masses are `Gr_Q(s, ·)`; and, where every rule mass is nonzero, it is so on the finished
  derivations iff moreover `Q` finishes from `s`.
* `CountableSkeleton.visitedRowsIdentified` — two laws, the first finishing from `s`, have the
  same derivation masses iff their rows agree on the rules the first visits; and, on a productive
  skeleton under a charge floor, the profiles are in bijection with the pairs (law of finite
  expected charge, finite harmonic function).
* `CountableSkeleton.exactProfilesIdentified` — two exact closed profiles at a positive charge whose
  priced laws, taken at solved charges, have the same derivation masses from `s`, the first
  finishing from `s`, agree on every rule it visits; and on a productive skeleton a share profile is
  the read-off of its own priced law iff it is exact, exactness being no hypothesis there.

## Modeling decisions

* Each statement keeps the hypotheses of its parts where they stand (as implications inside the
  conjunction where they apply to one part only).

## Scope

* Nothing new is proved here; the content is that of the parts named above.

## Tags

countable skeleton, tree-law visitation, expected uses, flow conservation, identification, exact
profile
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
/-- **The additive contract under the tree law**: for every proper law `Q` and start `s`, the
expected total over all generations of a statistic `f` of the productions is
`Σ_R Gr_Q(s, R)·Σ_p Q(p|R) f(p)`, the tree-law visitation at `R` is `Gr_Q(s, R)` and the tree-law
expected uses of `p` are `Gr_Q(s, R)·Q(p|R)`, in `[0, ∞]`, whether or not the law finishes. -/
theorem additiveContract_treeLaw [Countable V] (Q : G.ProperLaw) (s : V) :
    (∀ f : ∀ R, G.Production R → ℝ≥0∞,
      ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n s ω, f (typeAt s u) (markAt s ω u)
          ∂Q.productionArrayLaw =
        ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * f R p) ∧
    (∀ R : V,
      ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n s ω, (if typeAt s u = R then 1 else 0 : ℝ≥0∞)
          ∂Q.productionArrayLaw =
        G.treeLawVisitation Q.rows s R) ∧
    ∀ (R : V) (p : G.Production R),
      ∫⁻ ω, ∑' n, ∑ u ∈ generation G.mult n s ω,
          (if (⟨typeAt s u, markAt s ω u⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0 : ℝ≥0∞)
          ∂Q.productionArrayLaw =
        G.treeLawExpectedUses Q.rows s R p :=
  ⟨fun f => lintegral_tsum_sum_generation_eq_tsum_treeLawVisitation_mul Q f s,
    fun R => lintegral_tsum_visits_eq_treeLawVisitation Q s R,
    fun _ p => lintegral_tsum_uses_eq_treeLawExpectedUses Q s p⟩

/-- **The additive contract on the finished derivations**: at a law `Q` that finishes from `s`,
the expected statistic sum over the finished derivations is `Σ_R Gr_Q(s, R)·Σ_p Q(p|R) f(p)`, the
expected visits are `Gr_Q(s, ·)` and the expected uses are `Gr_Q(s, R)·Q(p|R)`, in `[0, ∞]`. -/
theorem additiveContract_finished (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) :
    (∀ f : ∀ R, G.Production R → ℝ≥0∞,
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.statisticSum f =
        ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * f R p) ∧
    (∀ R : V, ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.visitCount R =
      G.treeLawVisitation Q.rows s R) ∧
    ∀ (R : V) (p : G.Production R),
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.useCount p = G.treeLawExpectedUses Q.rows s R
          p :=
  ⟨fun f => tsum_derivMass_mul_statisticSum_eq Q f hs,
    fun R => tsum_derivMass_mul_visitCount_eq Q hs R,
    fun _ p => tsum_derivMass_mul_useCount_eq Q hs p⟩

/-- **Tree-law visitation is the least solution, and the others are invariant measures added to
it**: for any rows `Q` and start `s`, every finite solution of `v = 𝟙_s + M_Qᵀ v` is
`Gr_Q(s, ·) + ϰ` with `ϰ` a finite invariant measure of `M_Q`; when `Gr_Q(s, ·)` is finite, the
finite solutions are exactly these; and `Gr_Q(s, ·)` is the least solution in `[0, ∞]^V`. -/
theorem treeLawVisitationSolutions [DecidableEq V] (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    (∀ v : V → ℝ≥0∞, v = Pi.single s 1 + (G.meanMatrix Q).transpose • v → (∀ R, v R ≠ ⊤) →
      ∃ ϰ ∈ G.invariantMeasureCone Q, v = G.treeLawVisitation Q s + ϰ) ∧
    ((∀ R, G.treeLawVisitation Q s R ≠ ⊤) →
      (G.treeLawVisitation Q s + ·) '' G.invariantMeasureCone Q =
        {v | v = Pi.single s 1 + (G.meanMatrix Q).transpose • v ∧ ∀ R, v R ≠ ⊤}) ∧
    IsLeast {v | v = Pi.single s 1 + (G.meanMatrix Q).transpose • v} (G.treeLawVisitation Q s) :=
  ⟨fun _ hv hfin => exists_mem_invariantMeasureCone_eq_treeLawVisitation_add hv hfin,
    fun hfin => image_treeLawVisitation_add_invariantMeasureCone hfin, isLeast_treeLawVisitation Q
        s⟩

/-- **Which vectors are expected uses**: for a vector `N` with the rows of a law `Q`
(`N(p) = N(R)·Q(p|R)`) and finite rule masses, `N` is some law's expected uses under the tree law
iff it conserves flow with root mass `𝟙_s` and its rule masses are the tree-law visitation
`Gr_Q(s, ·)` of `Q`; and, with every rule mass nonzero, `N` is some law's expected uses over the
finished derivations of a law finishing from `s` iff moreover `Q` finishes from `s`. -/
theorem treeLawExpectedUsesCharacterization [DecidableEq V] {Q : G.ProperLaw} {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hfin : ∀ R, G.ruleMass N R ≠ ⊤) :
    ((∃ Q' : G.ProperLaw, ∀ R p, G.treeLawExpectedUses Q'.rows s R p = N R p) ↔
      G.ConservesFlow N (Pi.single s 1) ∧ G.ruleMass N = G.treeLawVisitation Q.rows s) ∧
    ((∀ R, G.ruleMass N R ≠ 0) →
      ((∃ Q' : G.ProperLaw, G.extinctionVector Q'.rows s = 1 ∧
          ∀ R (p : G.Production R),
            ∑' τ : G.Derivation s, G.derivMass Q'.rows τ * τ.useCount p = N R p) ↔
        G.ConservesFlow N (Pi.single s 1) ∧ G.extinctionVector Q.rows s = 1 ∧
          G.ruleMass N = G.treeLawVisitation Q.rows s)) :=
  ⟨exists_treeLawExpectedUses_eq_iff hN hfin,
    fun hpos => exists_tsum_derivMass_mul_useCount_eq_iff hN hpos hfin⟩

/-- **A derivation law fixes its rows on the visited rules, and the harmonic part is invisible**:
two laws, the first finishing from `s`, have the same derivation masses from `s` iff their rows
agree at every rule the first visits; and on a productive skeleton under a charge floor the profiles
are in bijection, through the chart and the harmonic part, with the pairs (law of finite expected
charge, finite harmonic function of its mean matrix), so the profiles of one fibre price one law and
differ only in the harmonic part. -/
theorem visitedRowsIdentified (Q Q' : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) (γ : ∀ R, G.Production R → ℝ≥0) :
    ((∀ τ : G.Derivation s, G.derivMass Q.rows τ = G.derivMass Q'.rows τ) ↔
      ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Q.rows R = Q'.rows R) ∧
    (G.Productive → G.HasChargeFloor γ →
      Set.BijOn (fun m => (G.chart γ m, G.harmonicPart γ m (G.chargedLfp γ m)))
        {m | G.IsShareProfile m}
        {Ph | (∃ Q ∈ G.lawsOfFiniteExpectedCharge γ, Q.rows = Ph.1) ∧ (∀ R, Ph.2 R ≠ ⊤) ∧
          (G.meanMatrix Ph.1).IsHarmonic Ph.2}) :=
  ⟨derivMass_eq_iff_rows_eq_on_visited Q Q' hs,
    fun hG hfl => bijOn_chart_harmonicPart hG hfl⟩

/-- **The data identify a profile exactly when it is exact**: two exact closed profiles whose priced
laws have the same derivation masses from `s` (the first finishing from `s`) agree at every rule it
visits; and on a productive skeleton a share profile is the read-off of its own priced law iff it is
exact, its exactness being no hypothesis there. Here `γ` is a positive charge and each profile is
priced at a solved charge of its own. -/
theorem exactProfilesIdentified {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) :
    (G.IsClosedShareProfile m → G.IsExactAt γ m x →
      ∀ (m' : ∀ R, G.Production R → ℝ≥0∞) (x' : V → ℝ≥0∞), G.IsClosedShareProfile m' →
      ∀ hx' : G.IsSolvedCharge γ m' x', G.IsExactAt γ m' x' →
      ∀ s : V, G.extinctionVector hx.pricedLaw.rows s = 1 →
      (∀ τ : G.Derivation s,
        G.derivMass hx.pricedLaw.rows τ = G.derivMass hx'.pricedLaw.rows τ) →
      ∀ R, G.treeLawVisitation hx.pricedLaw.rows s R ≠ 0 → m R = m' R) ∧
    (G.Productive → G.IsShareProfile m → (hx.readOffPricedLaw = m ↔ G.IsExactAt γ m x)) :=
  ⟨fun hm hex _ _ hm' hx' hex' _ hs hmass _ hR =>
      eq_of_isExactAt_of_derivMass_eq hγ hm hm' hx hx' hex hex' hs hmass hR,
    fun hG hsp => IsSolvedCharge.readOffPricedLaw_eq_iff_isExactAt hG hγ hsp hx⟩

end CountableSkeleton

end PricedGrammars
