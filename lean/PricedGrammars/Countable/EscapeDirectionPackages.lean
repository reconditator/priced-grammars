/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EscapeBarycentre
import PricedGrammars.Countable.ProfileStopEscape
import PricedGrammars.Countable.StopEscapeSplit

/-!
# The escaping spine and the barycentre over the minimal Martin boundary: the statements whole

At a solved charge `x` of a closed share profile `sp`, with `P = P_x` the pricing output, `M` its
mean matrix, `y` the expected charge of `P`, `𝔥 = x − y` the harmonic part and `esc(R) = 𝔥(R)/x(R)`
the escape probability, let `s` be a rule from which `M` reaches every rule (`Gr_M(s, R) ≠ 0` for
every rule `R`) and whose tree-law visitation is finite. This module states the readings of the
spine's path law, of its escape law and of the barycentre whole, one theorem per statement, from the
parts proved beside the objects. The barycentre at a finite tree-law visitation rests on the
stop–escape split of the shares at a solved charge at every charge
(`CountableSkeleton.IsSolvedCharge.eq_stop_add_escape_of_any_charge`).

## Main results

* `CountableSkeleton.IsSolvedCharge.eq_stop_add_lintegral_escapeLaw_of_treeLawVisitation_ne_top` —
  the barycentre over the minimal Martin boundary with the spine's escape law as coefficients, at a
  solved charge of a closed share profile, reach from `s` and a finite tree-law visitation from `s`
  (any charge).
* `CountableSkeleton.IsSolvedCharge.spinePath_escape_and_map_cond_of_treeLawVisitation_ne_top` —
  reach and a finite tree-law visitation from `s`: from every rule the escaping spine converges to a
  point of the minimal boundary, its escape law (density, mass, carrier), the law from `s`, and the
  law of the limit given escape from `s`;
  `CountableSkeleton.IsSolvedCharge.spinePath_escape_and_map_cond` — the same at a charge positive
  on every production, with reach only.
* `IsSolvedCharge.harmonicCone_barycentre_minimalMartinBoundary_of_treeLawVisitation_ne_top`
  — reach and a finite tree-law visitation from `s` (any charge): the cone of finite nonnegative
  harmonic functions of `M` as the finite measures on its minimal boundary, the barycentre, and the
  escape law carried by the minimal boundary;
  `CountableSkeleton.IsSolvedCharge.harmonicCone_barycentre_minimalMartinBoundary` — the same at a
  charge positive on every production, with reach only.
* `CountableSkeleton.lawFamily_barycentre_minimalMartinBoundary` — at a charge positive on every
  production, a proper law `Q` of finite expected charge, `𝔥` finite harmonic for its mean matrix
  and reach from `s`: the barycentre at the family point `x = Γ̄^γ_Q + 𝔥`, and the escape law at
  that solved charge carried by the minimal boundary.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_escape_stop_harmonic` — countably many rules, a
  solved charge of a closed share profile (any charge): the spine's path escapes with probability
  `esc(s)`, stops with probability `y(s)/x(s)`, stops from each rule, is alive after `n` steps with
  the geometric bound, and a harmonic function of the spine kernel finite at `s` is a martingale
  along the path that converges almost surely to a finite limit.

## Modeling decisions

* **Packaging.** Each packaged theorem is the conjunction of statements proved beside their
  objects, in the order of the sentence it states; the hypotheses are the union of what the
  conjuncts use.
* **The frame.** Reach from `s` is `Gr_M(s, R) ≠ 0` for every rule; the finite tree-law visitation
  is `Gr_M(s, R) ≠ ⊤` for every rule. Together they make the point mass at `s` a Martin reference. A
  charge positive on every production gives the finite tree-law visitation at a solved charge of a
  closed share profile (`CountableSkeleton.IsSolvedCharge.treeLawVisitation_ne_top`) and at a law of
  finite expected charge (`CountableSkeleton.treeLawVisitation_ne_top`); the forms at a positive
  charge are corollaries.
* **The family point.** At `x = Γ̄^γ_Q + 𝔥` and `sp = lawFamily γ Q x` the escape law is taken at
  the pricing output of the family at `x`, which is `Q`
  (`CountableSkeleton.isSolvedCharge_lawFamily_expectedCharge_add`, at a positive charge, for `Q` of
  finite expected charge and `𝔥` finite harmonic).
* Values are in `[0, ∞]`; `1 − esc(R)` is truncated subtraction.

## Scope

* Reach from one rule is assumed; when no rule reaches every rule nothing is claimed here.
* The family-point form is stated at a charge positive on every production, which makes
  `x = Γ̄^γ_Q + 𝔥` a solved charge whose pricing output is `Q`; at a finite tree-law visitation
  without a positive charge it is not treated.
* The path facts of `CountableSkeleton.IsSolvedCharge.spinePathLaw_escape_stop_harmonic` carry
  `[Countable V]`; under reach it follows from the skeleton
  (`CountableSkeleton.countable_of_forall_treeLawVisitation_ne_zero`).

## References

R. S. Martin, *Minimal positive harmonic functions*, Trans. Amer. Math. Soc. 49 (1941) 137–172;
G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960) 313–340;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

countable skeleton, spine, path law, escape law, escape probability, minimal Martin boundary,
barycentre, stop–escape decomposition, harmonic cone
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology NonnegKernel
open MeasureTheory ProbabilityTheory Filter
open NonnegKernel (MartinCompactification martinKernelAt minimalMartinBoundary martinLimit)
open NonnegKernel.MartinCompactification (ofIndex)

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### The barycentre at a finite tree-law visitation -/

/-- **The shares are a barycentre over the minimal Martin boundary, at a finite tree-law
visitation** (any charge, no irreducibility): at a solved charge `x` of a closed share profile `sp`
and a rule `s` whose tree-law visitation of the pricing output is nonzero and finite at every rule,
at every rule `R` and production `p`,
`sp(p|R) = (1 − esc(R))·rd(P_x)(p|R) + ∫⁻ ξ, P_x^sb_ξ(p|R) d(escape law from R)`; the escape law
from `R` has total mass `esc(R)`; and the size-biased law at a point of the minimal boundary with
`Mk(R, ξ) ≠ 0` is a probability vector. -/
theorem IsSolvedCharge.eq_stop_add_lintegral_escapeLaw_of_treeLawVisitation_ne_top [DecidableEq V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) :
    (∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R) ∧
    (∀ R, G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) →
        martinKernelAt R ξ ≠ 0 → ∑' p, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p = 1 := by
  refine ⟨fun R p => ?_, hx.escapeLaw_univ hm hs, fun R ξ hξ h0 => tsum_sizeBiasedAt_eq_one hξ h0⟩
  rw [hx.lintegral_sizeBiasedAt_escapeLaw hm hs ht R p]
  exact hx.eq_stop_add_escape_of_any_charge hm R p

/-- The positive-charge barycentre
`CountableSkeleton.IsSolvedCharge.eq_stop_add_lintegral_escapeLaw` read from the form
at a finite tree-law visitation. -/
example [DecidableEq V] (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp)
    (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    (∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R) ∧
    (∀ R, G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) →
        martinKernelAt R ξ ≠ 0 → ∑' p, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p = 1 :=
  hx.eq_stop_add_lintegral_escapeLaw_of_treeLawVisitation_ne_top hm hs (hx.treeLawVisitation_ne_top
      hγ hm s)

/-! ### The escaping spine, with the law of its limit given escape -/

/-- **The escaping spine converges, the law of its limit, and that law given escape** (no
irreducibility): at a solved charge `x` of a closed share profile and a rule `s` with the tree-law
visitation of the pricing output nonzero and finite at every rule, from every rule `R`:
almost surely on the event that the spine's path never stops, it converges in the Martin
compactification of that mean matrix at `Pi.single s 1` to a point of the minimal Martin boundary;
the escape law from `R` is the escape measure of the harmonic part with density `Mk(R, ·)/x(R)`, has
mass `esc(R)` and is carried by the minimal boundary; from `s` it is the escape measure divided by
`x(s)`; and the law of the limit of the path from `s`, given that it never stops, is the escape
measure divided by `𝔥(s)`. -/
theorem IsSolvedCharge.spinePath_escape_and_map_cond_of_treeLawVisitation_ne_top [DecidableEq V]
    [Nonempty V]
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) :
    (∀ R, (∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
        ∃ ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1),
          ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)
              (y n)) atTop (𝓝 ξ)) ∧
      G.escapeLaw γ sp x s R =
        (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
          (fun ξ => martinKernelAt R ξ / x R) ∧
      G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R ∧
      G.escapeLaw γ sp x s R
        (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0) ∧
    G.escapeLaw γ sp x s s =
      (x s)⁻¹ • G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) ∧
    (G.spinePathLaw γ sp x s)[|{ω | ∀ n, ω n ≠ none}].map
        (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)) =
      (G.harmonicPart γ sp x s)⁻¹ •
        G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) :=
  ⟨(hx.spinePath_escape_of_treeLawVisitation_ne_top hm hs ht).1,
    (hx.spinePath_escape_of_treeLawVisitation_ne_top hm hs ht).2,
    hx.map_cond_spinePathLaw_martinLimit hm hs ht⟩

/-- **The escaping spine converges, the law of its limit, and that law given escape, at a positive
charge**: the conclusion of
`CountableSkeleton.IsSolvedCharge.spinePath_escape_and_map_cond_of_treeLawVisitation_ne_top` at a
charge positive on every production, which makes the tree-law visitation from `s` finite. Here `sp`
is a closed share profile, `x` is a solved charge at `sp` and the mean matrix of the pricing output
reaches every rule from `s`. -/
theorem IsSolvedCharge.spinePath_escape_and_map_cond [DecidableEq V] [Nonempty V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    {s : V} (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    (∀ R, (∀ᵐ ω ∂G.spinePathLaw γ sp x R, (∀ n, ω n ≠ none) →
        ∃ ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1),
          ∀ y : ℕ → V, (∀ n, ω n = some (y n)) →
            Tendsto (fun n => ofIndex (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)
              (y n)) atTop (𝓝 ξ)) ∧
      G.escapeLaw γ sp x s R =
        (G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x)).withDensity
          (fun ξ => martinKernelAt R ξ / x R) ∧
      G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R ∧
      G.escapeLaw γ sp x s R
        (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0) ∧
    G.escapeLaw γ sp x s s =
      (x s)⁻¹ • G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) ∧
    (G.spinePathLaw γ sp x s)[|{ω | ∀ n, ω n ≠ none}].map
        (martinLimit (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)) =
      (G.harmonicPart γ sp x s)⁻¹ •
        G.escapeMeasure (G.pricingOutput γ sp x) s (G.harmonicPart γ sp x) :=
  hx.spinePath_escape_and_map_cond_of_treeLawVisitation_ne_top hm hs (hx.treeLawVisitation_ne_top hγ
      hm s)

/-! ### The cone and the barycentre at a solved charge -/

/-- **The cone as measures on the minimal Martin boundary, and the shares as a barycentre over it**
(any charge, no irreducibility): at a solved charge `x` of a closed share profile `sp` and a rule
`s` whose tree-law visitation of the pricing output is nonzero and finite at every rule:
the finite nonnegative harmonic functions of that mean matrix correspond one to one, additively and
homogeneously, to the finite measures carried by its minimal Martin boundary at `Pi.single s 1`,
by `ν ↦ (R ↦ ∫⁻ ξ, Mk(R, ξ) ∂ν)`, the mass of the measure being the value at `s`; the shares are the
barycentre `(1 − esc(R))·rd(P_x) + ∫⁻ ξ, P_x^sb_ξ d(escape law from R)` at every rule, the escape
law from `R` having mass `esc(R)` and the size-biased laws being probability vectors on the minimal
boundary where `Mk(R, ξ) ≠ 0`; and the escape law from every rule is carried by the minimal
boundary. -/
theorem IsSolvedCharge.harmonicCone_barycentre_minimalMartinBoundary_of_treeLawVisitation_ne_top
    [DecidableEq V] (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ ⊤) :
    (Set.BijOn (fun (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) R => ∫⁻ ξ, martinKernelAt R ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧
        ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0}
      {𝔥 | (G.meanMatrix (G.pricingOutput γ sp x)).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt R ξ ∂ν + ∫⁻ ξ, martinKernelAt R ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt R ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1)),
      ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν) ∧
    ((∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R) ∧
    (∀ R, G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) →
        martinKernelAt R ξ ≠ 0 → ∑' p, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p = 1) ∧
    ∀ R, G.escapeLaw γ sp x s R
      (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 :=
  ⟨harmonicCone_martinRepresentation_of_treeLawVisitation_ne_top _ hs ht,
    hx.eq_stop_add_lintegral_escapeLaw_of_treeLawVisitation_ne_top hm hs ht,
    hx.escapeLaw_compl_minimalMartinBoundary hm hs ht⟩

/-- **The cone and the barycentre at a positive charge**: the conclusion of
`IsSolvedCharge.harmonicCone_barycentre_minimalMartinBoundary_of_treeLawVisitation_ne_top` at a
charge positive on every production, which makes the tree-law visitation from `s` finite. Here `sp`
is a closed share profile, `x` is a solved charge at `sp` and the mean matrix of the pricing output
reaches every rule from `s`. -/
theorem IsSolvedCharge.harmonicCone_barycentre_minimalMartinBoundary [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x)
    {s : V} (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    (Set.BijOn (fun (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) R => ∫⁻ ξ, martinKernelAt R ξ ∂ν)
      {ν | IsFiniteMeasure ν ∧
        ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0}
      {𝔥 | (G.meanMatrix (G.pricingOutput γ sp x)).IsHarmonic 𝔥 ∧ ∀ R, 𝔥 R ≠ ⊤} ∧
    (∀ (ν ν' : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(ν + ν') =
        ∫⁻ ξ, martinKernelAt R ξ ∂ν + ∫⁻ ξ, martinKernelAt R ξ ∂ν') ∧
    (∀ (c : ℝ≥0∞) (ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1))) (R : V),
      ∫⁻ ξ, martinKernelAt R ξ ∂(c • ν) = c * ∫⁻ ξ, martinKernelAt R ξ ∂ν) ∧
    ∀ ν : Measure (MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x))
        (Pi.single s 1)),
      ν (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 →
        ν Set.univ = ∫⁻ ξ, martinKernelAt s ξ ∂ν) ∧
    ((∀ R (p : G.Production R), sp R p =
      (1 - G.escapeProbability γ sp x R) * hx.readOffPricedLaw R p +
        ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p ∂G.escapeLaw γ sp x s R) ∧
    (∀ R, G.escapeLaw γ sp x s R Set.univ = G.escapeProbability γ sp x R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) →
        martinKernelAt R ξ ≠ 0 → ∑' p, G.sizeBiasedAt (G.pricingOutput γ sp x) ξ R p = 1) ∧
    ∀ R, G.escapeLaw γ sp x s R
      (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1))ᶜ = 0 :=
  hx.harmonicCone_barycentre_minimalMartinBoundary_of_treeLawVisitation_ne_top hm hs
    (hx.treeLawVisitation_ne_top hγ hm s)

/-! ### The barycentre at the family point of a law -/

/-- **The shares at the family point of a law as a barycentre over the minimal Martin boundary,
with the escape law carried by it**: at a charge positive on every production, a proper law `Q` of
finite expected charge `y`, `𝔥` harmonic for its mean matrix and finite, and a rule `s` from which
the mean matrix of `Q` reaches every rule, at the family point `x = y + 𝔥` (a solved charge of the
closed share profile `lawFamily γ Q x`, whose pricing output is `Q`): the shares are, at every rule
`R`, `(1 − esc(R))` times the exact read-off `chartInv γ Q` plus the integral of the size-biased law
at a point against the spine's escape law from `R`; the escape law has mass `esc(R)`; the
size-biased laws are probability vectors on the minimal boundary where `Mk(R, ξ) ≠ 0`; and the
escape law from every rule is carried by the minimal Martin boundary. -/
theorem lawFamily_barycentre_minimalMartinBoundary [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hΓ : G.HasFiniteExpectedCharge γ Q.rows) {𝔥 : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic 𝔥) (hfin : ∀ R, 𝔥 R ≠ ⊤) {s : V}
    (hs : ∀ R, (G.meanMatrix Q.rows).green s R ≠ 0) :
    ((∀ R (p : G.Production R),
      G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥) R p =
        (1 - G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
            (G.expectedCharge γ Q.rows + 𝔥) R) * G.chartInv γ Q R p +
          ∫⁻ ξ, G.sizeBiasedAt (G.pricingOutput γ (G.lawFamily γ Q
              (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) ξ R p
            ∂G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
              (G.expectedCharge γ Q.rows + 𝔥) s R) ∧
    (∀ R, G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) s R Set.univ =
      G.escapeProbability γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) R) ∧
    ∀ (R : V) (ξ : MartinCompactification (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1)),
      ξ ∈ minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1) →
      martinKernelAt R ξ ≠ 0 →
        ∑' p, G.sizeBiasedAt (G.pricingOutput γ (G.lawFamily γ Q
          (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)) ξ R p = 1) ∧
    ∀ R, G.escapeLaw γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥))
        (G.expectedCharge γ Q.rows + 𝔥) s R
      (minimalMartinBoundary (G.meanMatrix (G.pricingOutput γ
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥)))
        (Pi.single s 1))ᶜ = 0 := by
  obtain ⟨hx, hm, hP, -⟩ := isSolvedCharge_lawFamily_expectedCharge_add hγ hΓ hh hfin
  have hs' : ∀ R, (G.meanMatrix (G.pricingOutput γ (G.lawFamily γ Q
      (G.expectedCharge γ Q.rows + 𝔥)) (G.expectedCharge γ Q.rows + 𝔥))).green s R ≠ 0 := by
    rw [hP]; exact hs
  exact ⟨lawFamily_eq_stop_add_lintegral_escapeLaw hγ hΓ hh hfin hs,
    hx.escapeLaw_compl_minimalMartinBoundary hm hs' (hx.treeLawVisitation_ne_top hγ hm s)⟩

/-! ### The spine's path law -/

/-- **The spine's path: escape, stops, and harmonic functions along it**: with countably many
rules, at a solved charge `x` of a closed share profile (any charge), the spine's path from `s`
never stops with probability `esc(s) = 𝔥(s)/x(s)`, stops with probability `y(s)/x(s)`, stops from
each rule `R` with probability `Gr_{P_x}(s, R)·d_x(R)/x(s)`, and is alive after `n` steps with
probability `Σ_S 𝔎_x^n(s, S) ≤ (1 − 𝔨_x)^n`; and every harmonic function `u` of the spine kernel
finite at `s`, read along the path (zero once it stops), is a martingale that converges almost
surely to a finite limit. -/
theorem IsSolvedCharge.spinePathLaw_escape_stop_harmonic [Countable V]
    (hx : G.IsSolvedCharge γ sp x) (hm : G.IsClosedShareProfile sp) (s : V) :
    (G.spinePathLaw γ sp x s {ω | ∀ n, ω n ≠ none} = G.escapeProbability γ sp x s ∧
      G.spinePathLaw γ sp x s {ω | ∃ n, ω n = none} =
        G.expectedCharge γ (G.pricingOutput γ sp x) s / x s ∧
      (∀ R, G.spinePathLaw γ sp x s {ω | ∃ n, ω n = some R ∧ ω (n + 1) = none} =
        (G.meanMatrix (G.pricingOutput γ sp x)).green s R *
          G.chargePerNode γ (G.pricingOutput γ sp x) R / x s) ∧
      ∀ n, G.spinePathLaw γ sp x s {ω | ω n ≠ none} = ∑' S, (G.spineKernel γ sp x ^ n) s S ∧
        ∑' S, (G.spineKernel γ sp x ^ n) s S ≤ (1 - G.leastSpineKilling γ sp x) ^ n) ∧
    ∀ u : V → ℝ≥0∞, (G.spineKernel γ sp x).IsHarmonic u → u s ≠ ⊤ →
      Martingale (fun n (ω : ℕ → Option V) => ((ω n).elim 0 u).toReal) Filtration.piLE
          (G.spinePathLaw γ sp x s) ∧
        ∀ᵐ ω ∂G.spinePathLaw γ sp x s,
          ∃ c, c ≠ ⊤ ∧ Tendsto (fun n => (ω n).elim 0 u) atTop (𝓝 c) :=
  ⟨hx.spinePathLaw_escape_stop hm s, fun _ hu hus => hx.spinePathLaw_harmonic hm hu hus⟩

end CountableSkeleton

end PricedGrammars
