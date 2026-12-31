/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Solver.BracketVisitation
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
import PricedGrammars.DerivationLaw.Visitation.PointedDerivations
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Solver.BracketIntervalCertificate
import PricedGrammars.Solver.BracketVisitationEnclosure

/-!
# Visitations and additive functionals under a bracket of the pricing equation

A subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of a priced grammar's charge system give row
bounds `P̲ ≤ P ≤ P̄` at every production (`PricedGrammar.rowLo`, `PricedGrammar.rowHi`), and a
checked vector `z > 0`, `ϑ < 1` with `M̄ z ≤ ϑ z` makes the tree-law visitations `v̲_s`, `v̄_s` of
the row bounds enclose the true visitation `v_s`. The module first reads this visitation enclosure
at a cut pricing, then encloses a general visit-weighted sum and two functionals.

A cut pricing is a priced grammar of the cut skeleton (`G`'s rules and productions with every
reference outside the rule's own component deleted); its output, read on the productions of `G`,
is the row assignment it draws (`CutPricing.drawnRows`). A bracket of the charged operator of the
cut skeleton, at the cut pricing's charge and shares, gives row bounds `P̲ ≤ P^cut ≤ P̄`; the
visitation of the drawn rows is read on the full skeleton from them, with the mean matrices `M̲`,
`M̄` built with every reference of `G` (those leaving a component included) and the Neumann solves
taken on `G`. This is the row-assignment enclosure of `BracketVisitationEnclosure` read at
`lo = P̲`, `Q = P^cut`, `hi = P̄`.

Every functional is a visit-weighted sum `Σ_R v_s(R)·φ_R` of a row reading `φ_R`, and an enclosure
of the row reading gives an enclosure of the total between the two ends `encloseLo`, `encloseHi`
built from `v̲_s`, `v̄_s` and the row ends. The module states this for any row reading, and applies
it to two functionals: the divergence from a second law to the bracketed law, whose row ends also
converge as the bracket closes along any filter, and the total mass of the pointed derivations. Each
is first stated at an arbitrary law bracketed entrywise by rows `lo`, `hi` (the `…_of_row_bounds`
statements); the statements at a priced grammar read it at `lo = P̲`, `hi = P̄` around `P.output`,
and those at a cut pricing read it at the cut pricing's row bounds and its drawn rows on the full
skeleton. The mean of a statistic, the entropy, the divergence with the bracketed law drawing and
the expected charge of a second production function are in `BracketRowsUnconditional`.

## Main results

### The visitation of the drawn rows of a cut pricing

* `Skeleton.CutPricing.visits_bracket_enclosure`: under a bracket of the cut solve, the lower
  Neumann series converges, the visitation `v_s` of the drawn rows is finite and `0 ≤ v̲_s ≤ v_s`,
  `ρ(M) ≤ ρ(M̄)`, and a checked vector `z > 0`, `ϑ < 1`, `M̄ z ≤ ϑ z` gives `ρ(M̄) ≤ ϑ`, the
  convergence of the upper Neumann series and `v_s ≤ v̄_s`.
* `Skeleton.CutPricing.visits_bracket_affine_checks`: the same hypotheses; `v_s` is
  finite, any `x ≥ 0` with `e_s + M̄ᵀ x ≤ x` lies above it and any `y ≥ 0` with
  `y ≤ e_s + M̲ᵀ y` lies below it.
* `Skeleton.CutPricing.bracket_treeLawVisitation_mono`: the same hypotheses at two brackets, the
  second narrower; the row bounds narrow, the lower tree-law visitation grows, and a checked vector
  of the wider bracket is one of the narrower bracket, with a smaller upper visitation.

### Row enclosures

* `tendsto_signed_row_ends`: both ends of the signed row enclosure `Real.sum_signed_row_enclosure`
  tend to `Σ q·g` when `lo`, `hi` tend to `q`. The enclosure itself and the interval ends of
  `−t ln t` (`Real.negMulLogLo_le_negMulLog`, `Real.tendsto_negMulLogLo_negMulLogHi`) are in
  `PricedGrammars.Classical.InformationTheory.NegMulLogEnclosure`.

### The functionals at a bracketed law

* `Skeleton.sum_visits_mul_enclosure_of_row_bounds`: at a proper law `Q` of spectral radius
  below one with `0 ≤ lo ≤ Q ≤ hi` and a checked vector of `hi`, every visit-weighted sum
  `Σ_R v_s(R)·φ_R` with `φ̲ ≤ φ ≤ φ̄` lies between `encloseLo v̲_s v̄_s φ̲` and
  `encloseHi v̲_s v̄_s φ̄`.
* `Skeleton.nodeCountMass_enclosure_of_row_bounds`: under the same hypotheses, the exact row value
  `1` and the total mass of the pointed derivations between the two ends.
* `Skeleton.treeDivergence_ref_enclosure_of_row_bounds`: the divergence `KL_s(Q ‖ P)` from a
  proper law `Q` of spectral radius below one to rows `P` bracketed by `0 < lo ≤ P ≤ hi`, weighted
  by the visitation of `Q`, with no checked vector.

### At a priced grammar and at a cut pricing

* `Skeleton.PricedGrammar.treeDivergence_ref_bracket_enclosure`,
  `Skeleton.PricedGrammar.nodeCountMass_bracket_enclosure`: the two at every priced grammar and
  bracket of its charge system: the divergence at `Γ̄^lo > 0` against a second law that is proper
  with a mean matrix of spectral radius below one, pointing under a checked vector of `M̄`.
* `Skeleton.CutPricing.treeDivergence_ref_bracket_enclosure`,
  `Skeleton.CutPricing.nodeCountMass_bracket_enclosure`: the same at the drawn rows on `G` of every
  cut pricing and bracket of the cut solve, with the mean matrices built with every reference of `G`
  and the tree-law visitations read on the full skeleton.
* `Skeleton.PricedGrammar.rowLo_pos`: the lower row bound is positive when `Γ̄^lo > 0` and `Γ̄^hi`
  is a supersolution.

## Modeling decisions

* The row bounds are read from the charge, the share vector and the bracket; they are bounds on
  the pricing output (or on the drawn rows of a cut pricing), never rows of a law the grammar is
  given. The second law of the divergence is any proper law of spectral radius below one; it is
  read, never built from an edited row.
* At a cut pricing the bracket is a bracket of the cut operator (sub- and supersolutions on the cut
  skeleton), so the row bounds are read with the production charges of the productions on the
  cut skeleton; the mean matrices and tree-law visitations that use them are read on `G`. The cut
  skeleton has the productions of `G`, so a row assignment of the one is a row assignment of the
  other.
* The true visitation of the drawn rows is `LawVisitation.visits` on `G`, read in `ℝ` through
  `ENNReal.toReal` beside its finiteness; the tree-law visitations of the row bounds are
  `Skeleton.treeLawVisitation` on `G`, with junk value `0` off summability.
* The row readings are those of the functionals' additive identities: `VisitKL.rowKL` for the
  divergence, the averaged law first, and the unit row value for pointing. The totals are
  `VisitKL.treeDivergence` and the real sum `Σ_τ Q(τ)·|τ|`, each beside the summability that makes
  it a true value rather than a junk default.
* A signed row reading is split as `g = g⁺ − g⁻` with `g⁺ = max g 0`, `g⁻ = max (−g) 0`; its row
  ends weight `g⁺` and `g⁻` by the opposite row bounds, so no sign condition is needed.
* In the reference slot, `ln` is monotone on positive numbers, so the bracket must give `P̲ > 0`;
  this is read from `Γ̄^lo > 0`. The total there is weighted by the second law's own visitation,
  known exactly, so no checked vector enters.

## Scope

* Every upper tree-law visitation bound and every enclosure of a total that uses `v̄_s` is stated
  under a checked vector `M̄ z ≤ ϑ z`; the statements do not produce one. That one exists for every
  narrow enough bracket, and that the totals' ends then close, is
  `Skeleton.PricedGrammar.bracket_enclosures_close` (and its cut form) applied to the row
  ends shown here to converge; it is not restated.
* The closing statements are qualitative: no rate is given.
* The reference-slot divergence needs `Γ̄^lo > 0`; at a bracket with `Γ̄^lo(R) = 0` somewhere the
  lower row bound vanishes and its logarithm carries no information. Its totals are weighted by the
  second law's visitation, not enclosed from `v̲_s`, `v̄_s`.
* Pointing has no closing statement: its row value `1` is exact.
* Second and higher cumulants of a statistic are not treated here.

## Tags

bracket, subsolution, supersolution, visitation, Neumann series, cut pricing, entropy, divergence,
additive functional, enclosure

-/

@[expose] public section
noncomputable section DrawnRowVisitation

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

namespace CutPricing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The visitation under a bracket of the cut solve**, on the full skeleton: with row bounds
`P̲ ≤ P^cut ≤ P̄` read from a subsolution and a supersolution of the cut operator, the lower Neumann
series on `G` converges, the visitation `v_s` of the drawn rows is finite and `0 ≤ v̲_s ≤ v_s`,
`ρ(M) ≤ ρ(M̄)`, and a checked vector `z > 0`, `ϑ < 1`, `M̄ z ≤ ϑ z` gives `ρ(M̄) ≤ ϑ`, the
convergence of the upper Neumann series and `v_s ≤ v̄_s`. Here `P^cut` is the drawn rows, `v̲_s` and
`v̄_s` are the tree-law visitations of `P̲` and `P̄`, `M` and `M̄` are the mean matrices of `P^cut`
and `P̄` on `G`, and `ρ` is the spectral radius. -/
theorem visits_bracket_enclosure (cp : G.CutPricing) (s : V)
    (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi) :
    (HasSum (fun k : ℕ => ((G.meanMatrix (cp.rowLo Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
        (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) ∧
      ∀ R : V, LawVisitation.visits cp.drawnRows s R ≠ ⊤ ∧
        0 ≤ G.treeLawVisitation (cp.rowLo Γlo Γhi) s R ∧
        G.treeLawVisitation (cp.rowLo Γlo Γhi) s R ≤ (LawVisitation.visits cp.drawnRows s R).toReal)
            ∧
    spectralRadius ℂ ((G.meanMatrix cp.drawnRows).map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix (cp.rowHi Γlo Γhi)).map Complex.ofReal) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      spectralRadius ℂ ((G.meanMatrix (cp.rowHi Γlo Γhi)).map Complex.ofReal) ≤
          ENNReal.ofReal ϑ ∧
        HasSum
          (fun k : ℕ => ((G.meanMatrix (cp.rowHi Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
          (G.treeLawVisitation (cp.rowHi Γlo Γhi) s) ∧
        ∀ R : V,
          (LawVisitation.visits cp.drawnRows s R).toReal ≤
            G.treeLawVisitation (cp.rowHi Γlo Γhi) s R :=
  visits_enclosure_of_row_bounds cp.drawnRows_isProperLaw (isSubcriticalLaw_drawnRows cp)
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).1)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).2) s

/-- **The affine checks under a bracket of the cut solve**, on the full skeleton: the visitation
`v_s` of the drawn rows is finite, any `x ≥ 0` with `e_s + M̄ᵀ x ≤ x` lies above it and any `y ≥ 0`
with `y ≤ e_s + M̲ᵀ y` lies below it. Here a bracket of the cut solve pairs a subsolution with a
supersolution of the cut skeleton's charged operator at the cut pricing's charge and shares, `M̲`
and `M̄` are the mean matrices on `G` of its lower and upper row bounds, and `e_s` is the unit
vector of the start `s`. -/
theorem visits_bracket_affine_checks (cp : G.CutPricing) (s : V)
    (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi) :
    (∀ R : V, LawVisitation.visits cp.drawnRows s R ≠ ⊤) ∧
    (∀ x : V → ℝ, (∀ R, 0 ≤ x R) →
      (∀ R, (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (cp.rowHi Γlo Γhi))ᵀ *ᵥ x) R ≤ x R) →
      ∀ R, (LawVisitation.visits cp.drawnRows s R).toReal ≤ x R) ∧
    ∀ y : V → ℝ, (∀ R, 0 ≤ y R) →
      (∀ R, y R ≤ (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (cp.rowLo Γlo Γhi))ᵀ *ᵥ y) R) →
      ∀ R, y R ≤ (LawVisitation.visits cp.drawnRows s R).toReal :=
  visits_affine_checks_of_row_bounds cp.drawnRows_isProperLaw
    (isSubcriticalLaw_drawnRows cp)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).1)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).2) s

/-- **The tree-law visitation bounds are monotone in the bracket of the cut solve**, on the full
skeleton: for two brackets of the cut operator with
the second narrower (`Γ̄^lo ≤ Γ̄^lo′`, `Γ̄^hi′ ≤ Γ̄^hi`), the row bounds narrow, the lower tree-law
visitation grows, and a checked vector of the wider bracket is one of the narrower bracket, with
`v̄′_s ≤ v̄_s`. -/
theorem bracket_treeLawVisitation_mono (cp : G.CutPricing) (s : V)
    (Γlo Γhi Γlo' Γhi' : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (hlo' : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo')
    (hhi' : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi')
    (hl : ∀ R, Γlo R ≤ Γlo' R) (hh : ∀ R, Γhi' R ≤ Γhi R) :
    (∀ (R : V) (p : G.Production R), cp.rowLo Γlo Γhi R p ≤ cp.rowLo Γlo' Γhi' R p ∧
      cp.rowHi Γlo' Γhi' R p ≤ cp.rowHi Γlo Γhi R p) ∧
    (∀ R : V, G.treeLawVisitation (cp.rowLo Γlo Γhi) s R ≤ G.treeLawVisitation (cp.rowLo Γlo' Γhi')
        s R) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo' Γhi') *ᵥ z) R ≤ ϑ * z R) ∧
      ∀ R : V,
        G.treeLawVisitation (cp.rowHi Γlo' Γhi') s R ≤ G.treeLawVisitation (cp.rowHi Γlo Γhi) s R :=
  ⟨PricedGrammar.rowBounds_mono cp hlo hhi hlo' hhi' hl hh,
    treeLawVisitation_mono_of_row_bounds (isSubcriticalLaw_drawnRows cp)
      (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
      (fun R p => (PricedGrammar.rowBounds_mono cp hlo hhi hlo' hhi' hl hh R p).1)
      (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo' Γhi' hlo' hhi' R p).1)
      (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo' Γhi' hlo' hhi' R p).2)
      (fun R p => (PricedGrammar.rowBounds_mono cp hlo hhi hlo' hhi' hl hh R p).2) s⟩

end CutPricing

end Skeleton

end PricedGrammars

end DrawnRowVisitation

noncomputable section BracketFunctionals

open Filter MeasureTheory
open scoped Matrix Topology

namespace PricedGrammars

section Rows

variable {α : Type*} [Fintype α]

/-- **The signed row ends close.** If `lo i → q` and `hi i → q` entrywise along a filter, both
ends `Σ (lo i·g⁺ − hi i·g⁻)` and `Σ (hi i·g⁺ − lo i·g⁻)` tend to `Σ q·g`. -/
theorem tendsto_signed_row_ends {ι : Type*} {l : Filter ι} {lo hi : ι → α → ℝ} {q g : α → ℝ}
    (hlo : ∀ a, Tendsto (fun i => lo i a) l (𝓝 (q a)))
    (hhi : ∀ a, Tendsto (fun i => hi i a) l (𝓝 (q a))) :
    Tendsto (fun i => ∑ a, (lo i a * max (g a) 0 - hi i a * max (-g a) 0)) l
        (𝓝 (∑ a, q a * g a)) ∧
      Tendsto (fun i => ∑ a, (hi i a * max (g a) 0 - lo i a * max (-g a) 0)) l
        (𝓝 (∑ a, q a * g a)) := by
  have e : ∀ a, q a * g a = q a * max (g a) 0 - q a * max (-g a) 0 := fun a => by
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  simp only [e]
  exact ⟨tendsto_finsetSum _ fun a _ =>
      ((hlo a).mul_const _).sub ((hhi a).mul_const _),
    tendsto_finsetSum _ fun a _ => ((hhi a).mul_const _).sub ((hlo a).mul_const _)⟩

end Rows

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A visit-weighted sum lies between the ends read from row bounds.** Let `Q` be a proper law of
spectral radius below one, `0 ≤ lo ≤ Q ≤ hi` entrywise, and `z > 0`, `ϑ < 1` with `M_hi z ≤ ϑ z`,
`M_hi` the mean matrix of `hi`. For row values `φ̲ ≤ φ ≤ φ̄` (either sign), the visit-weighted sum
`Σ_R v_s(R)·φ(R)` lies between `encloseLo v̲_s v̄_s φ̲` and `encloseHi v̲_s v̄_s φ̄`, with `v_s` the
visitation of `Q` from `s` and `v̲_s`, `v̄_s` the tree-law visitations of `lo` and `hi`. -/
theorem sum_visits_mul_enclosure_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hlo : ∀ R (p : G.Production R), lo R p ≤ Q R p) (hhi : ∀ R (p : G.Production R), Q R p ≤ hi R
        p)
    (s : V) {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) {φ φlo φhi : V → ℝ}
    (hφ : ∀ R, φlo R ≤ φ R ∧ φ R ≤ φhi R) :
    encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s) φlo ≤
        ∑ R, (LawVisitation.visits Q s R).toReal * φ R ∧
      ∑ R, (LawVisitation.visits Q s R).toReal * φ R ≤
        encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s) φhi := by
  obtain ⟨⟨-, hv⟩, -, hup⟩ := visits_enclosure_of_row_bounds hQ hsub h0 hlo hhi s
  obtain ⟨-, -, hup⟩ := hup z ϑ hz hϑ hcert
  exact encloseLo_le_sum_mul_le_encloseHi hφ fun R => ⟨(hv R).2.1, (hv R).2.2, hup R⟩

/-- **Pointing under row bounds.** Let `Q` be a proper law of spectral radius below one,
`0 ≤ lo ≤ Q ≤ hi` entrywise, and `z > 0`, `ϑ < 1` with `M_hi z ≤ ϑ z`, `M_hi` the mean matrix of
`hi`. The row value `⟨𝟙⟩_R = 1` of the unit charge is exact; the total mass `Σ_τ Q(τ)·|τ|` of the
pointed derivations from `s` is finite and lies between the two visit-weighted ends built from the
tree-law visitations of `lo`, `hi` at the row value `1`. -/
theorem nodeCountMass_enclosure_of_row_bounds {Q lo hi : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hlo : ∀ R (p : G.Production R), lo R p ≤ Q R p) (hhi : ∀ R (p : G.Production R), Q R p ≤ hi R
        p)
    (s : V) {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) :
    (∀ R : V, G.pricedAvg Q R (G.unitCharge R) = 1) ∧
    Summable (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) ∧
    encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s) (fun _ => 1) ≤
      ∑' τ : G.Derivation s, τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) ∧
    ∑' τ : G.Derivation s, τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) ≤
      encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s) (fun _ => 1) := by
  have hS := hasSum_prob_mul_nodeCount hQ hsub s
  have heq : ∑ R, G.treeLawVisitation Q s R = ∑ R, (LawVisitation.visits Q s R).toReal * 1 := by
    simp only [mul_one, LawVisitation.toReal_visits_eq_treeLawVisitation hQ hsub s]
  have hends := sum_visits_mul_enclosure_of_row_bounds hQ hsub h0 hlo hhi s hz hϑ hcert
    (φ := fun _ => 1) (φlo := fun _ => 1) (φhi := fun _ => 1) fun _ => ⟨le_rfl, le_rfl⟩
  rw [hS.tsum_eq, heq]
  exact ⟨(LawVisitation.tsum_prob_mul_nodeCount_eq_sum_visits hQ s).1, hS.summable,
    hends.1, hends.2⟩

omit [DecidableEq V] in
/-- The row divergence `Σ_p P ln (P / Q)` against a strictly positive `Q` is
`Σ_p (P ln P − P ln Q)`, written with `P ln P = −negMulLog P`. -/
theorem rowKL_eq_sum_neg_negMulLog_sub {P Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (R : V) :
    VisitKL.rowKL G P Q R =
      ∑ p : G.Production R, (-Real.negMulLog (P R p) - P R p * Real.log (Q R p)) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases eq_or_ne (P R p) 0 with h | h
  · simp [h]
  · rw [Real.log_div h (hQ R p).ne', Real.negMulLog]
    ring

omit [DecidableEq V] in
/-- The row divergence `Σ_p Q ln (Q / P)` against a strictly positive `P` is
`Σ_p (Q ln Q − Q ln P)`. -/
theorem rowKL_eq_sum_mul_log_sub {P Q : G.ProdFun} (hP : G.IsPositiveLaw P) (R : V) :
    VisitKL.rowKL G Q P R =
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (P R p)) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases eq_or_ne (Q R p) 0 with h | h
  · simp [h]
  · rw [Real.log_div h (hP R p).ne']
    ring

/-- **The divergence to a second law under row bounds, the bracketed law as the reference.** Let
`Q` be a proper law of spectral radius below one, and `0 < lo ≤ P ≤ hi` entrywise. Per row, the
row divergence `KL_R(Q ‖ P)` lies between `Σ_p (Q ln Q − Q ln hi)` and `Σ_p (Q ln Q − Q ln lo)`;
the visitation `v^Q_s` of `Q` is finite; the divergence `KL_s(Q ‖ P)` of the laws of derivations
from `s` is a convergent sum and, weighted by `v^Q_s`, lies between the two visit-weighted row
ends; and for row assignments `Plo i`, `Phi i` tending to `P` along a filter, both row ends tend
to `KL_R(Q ‖ P)`. -/
theorem treeDivergence_ref_enclosure_of_row_bounds {P lo hi Q : G.ProdFun}
    (hpos : ∀ R (p : G.Production R), 0 < lo R p) (hlo : ∀ R (p : G.Production R), lo R p ≤ P R p)
    (hhi : ∀ R (p : G.Production R), P R p ≤ hi R p) (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (hPlo : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (P R p)))
    (hPhi : ∀ R (p : G.Production R), Tendsto (fun i => Phi i R p) l (𝓝 (P R p))) :
    (∀ R : V,
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (hi R p)) ≤
        VisitKL.rowKL G Q P R ∧
      VisitKL.rowKL G Q P R ≤
        ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (lo R p))) ∧
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob Q * (Real.log (τ.prob Q) - Real.log (τ.prob P))) ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (hi R p)) ≤
      VisitKL.treeDivergence G s Q P ∧
    VisitKL.treeDivergence G s Q P ≤
      ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (lo R p)) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (Phi i R p))) l
        (𝓝 (VisitKL.rowKL G Q P R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (Plo i R p))) l
        (𝓝 (VisitKL.rowKL G Q P R)) := by
  have hPpos : G.IsPositiveLaw P := fun R p => (hpos R p).trans_le (hlo R p)
  have hrow : ∀ R : V,
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (hi R p)) ≤
        VisitKL.rowKL G Q P R ∧
      VisitKL.rowKL G Q P R ≤
        ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (lo R p)) := by
    intro R
    rw [rowKL_eq_sum_mul_log_sub hPpos R]
    refine ⟨Finset.sum_le_sum fun p _ => ?_, Finset.sum_le_sum fun p _ => ?_⟩
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (Real.log_le_log (hPpos R p) (hhi R p)) (hQ.1 R p)) _
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (Real.log_le_log (hpos R p) (hlo R p)) (hQ.1 R p)) _
  obtain ⟨hfin, hsum, -, heq⟩ := LawVisitation.treeDivergence_eq_sum_visits_rowKL hQ hsub hPpos s
  rw [heq]
  refine ⟨hrow, hfin, hsum, Finset.sum_le_sum fun R _ =>
      mul_le_mul_of_nonneg_left (hrow R).1 ENNReal.toReal_nonneg,
    Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hrow R).2 ENNReal.toReal_nonneg,
    fun R => ?_⟩
  rw [rowKL_eq_sum_mul_log_sub hPpos R]
  have hl : ∀ {F : ι → G.ProdFun}, (∀ p : G.Production R, Tendsto (fun i => F i R p) l (𝓝 (P R p)))
      →
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (F i R p))) l
        (𝓝 (∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (P R p)))) :=
    fun hF => tendsto_finsetSum _ fun p _ => tendsto_const_nhds.sub
      (((Real.continuousAt_log (hPpos R p).ne').tendsto.comp (hF p)).const_mul _)
  exact ⟨hl (hPhi R), hl (hPlo R)⟩

namespace PricedGrammar

omit [DecidableEq V] in
/-- **The lower row bound is positive at a positive lower bracket end**: at a priced grammar of
any skeleton, a supersolution `Γ̄^hi` and any `Γ̄^lo > 0` give `P̲ > 0` at every production. -/
theorem rowLo_pos (P : G.PricedGrammar) {Γlo Γhi : V → ℝ}
    (hhi : G.IsSupersolution P.charge P.shares Γhi) (hpos : ∀ R, 0 < Γlo R) (R : V)
    (p : G.Production R) : 0 < P.rowLo Γlo Γhi R p :=
  div_pos (mul_pos (P.isShareVector.1 R p) (hpos R))
    (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩))
      (prodCharge_pos_of_pos_charge P.charge_pos hhi.1 p))

/-- **The divergence from a second law under a bracket, the bracketed law as the reference**, at a
priced grammar of any skeleton, for any proper law `Q` of spectral radius below one and a bracket
with `Γ̄^lo > 0`. Per row, `KL_R(Q ‖ P)` lies between `Σ_p (Q ln Q − Q ln P̄)` and `Σ_p (Q ln Q − Q
ln P̲)`; the visitation `v^Q_s` of `Q` is finite; `KL_s(Q ‖ P)` is a convergent sum and, weighted by
`v^Q_s`, lies between the two visit-weighted row ends; along any brackets closing along a filter,
both row ends tend to `KL_R(Q ‖ P)`. Here a bracket pairs a subsolution with a supersolution of the
charged operator at the grammar's charge and shares. -/
theorem treeDivergence_ref_bracket_enclosure (P : G.PricedGrammar) (s : V) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q) {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (hpos : ∀ R, 0 < Γlo R)
    {ι : Type*} {l : Filter ι} {Γl Γh : ι → V → ℝ}
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowHi Γlo Γhi R p)) ≤
        VisitKL.rowKL G Q P.output R ∧
      VisitKL.rowKL G Q P.output R ≤
        ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowLo Γlo Γhi R p))) ∧
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob Q * (Real.log (τ.prob Q) - Real.log (τ.prob P.output))) ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowHi Γlo Γhi R p)) ≤
      VisitKL.treeDivergence G s Q P.output ∧
    VisitKL.treeDivergence G s Q P.output ≤
      ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowLo Γlo Γhi R p)) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowHi (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q P.output R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (P.rowLo (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q P.output R)) :=
  treeDivergence_ref_enclosure_of_row_bounds (P.rowLo_pos hhi hpos)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).1)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).2) hQ hQs s
    (Plo := fun i => P.rowLo (Γl i) (Γh i)) (Phi := fun i => P.rowHi (Γl i) (Γh i))
    (fun R p => (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose R p).1)
    (fun R p => (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose R p).2)

/-- **Pointing under a bracket**, at a priced grammar on a skeleton. The row value `⟨𝟙⟩_R = 1` of
the unit charge is exact; under a checked vector the total mass `Σ_τ P(τ)·|τ|` of the pointed
derivations from `s` is finite and lies between the two ends built from `v̲_s`, `v̄_s` at the row
value `1`. Here a bracket pairs a subsolution with a supersolution of the charged operator at the
grammar's charge and shares, `v̲_s` and `v̄_s` are the tree-law visitations of its lower and upper
row bounds, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean
matrix of the upper rows. -/
theorem nodeCountMass_bracket_enclosure (P : G.PricedGrammar) (s : V)
    {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    (∀ R : V, G.pricedAvg P.output R (G.unitCharge R) = 1) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ)) ∧
    encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
        (fun _ => 1) ≤
      ∑' τ : G.Derivation s, τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) ∧
    ∑' τ : G.Derivation s, τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) ≤
      encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
        (fun _ => 1) :=
  nodeCountMass_enclosure_of_row_bounds P.output_isProperLaw
    (P.isSubcriticalLaw_output)
    (P.bracket_lower_row_nonneg hlo hhi)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).1)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).2) s hz hϑ hcert

end PricedGrammar

namespace CutPricing

/-- **The divergence from a second law under a bracket of the cut solve, the drawn rows as the
reference**, for any proper law `Q` of spectral radius below one and a bracket of the cut solve with
`Γ̄^lo > 0`: the statement of `PricedGrammar.treeDivergence_ref_bracket_enclosure` at the drawn rows
on `G`, the row bounds read at the cut triple. Here a bracket of the cut solve pairs a subsolution
with a supersolution of the cut skeleton's charged operator at the cut pricing's charge and shares,
and the row ends close along brackets of the cut solve whose two ends come together. -/
theorem treeDivergence_ref_bracket_enclosure (cp : G.CutPricing) (s : V) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q) {Γlo Γhi : V → ℝ}
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (hpos : ∀ R, 0 < Γlo R)
    {ι : Type*} {l : Filter ι} {Γl Γh : ι → V → ℝ}
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowHi Γlo Γhi R p)) ≤
        VisitKL.rowKL G Q cp.drawnRows R ∧
      VisitKL.rowKL G Q cp.drawnRows R ≤
        ∑ p : G.Production R, (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowLo Γlo Γhi R p)))
            ∧
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob Q * (Real.log (τ.prob Q) - Real.log (τ.prob cp.drawnRows))) ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowHi Γlo Γhi R p)) ≤
      VisitKL.treeDivergence G s Q cp.drawnRows ∧
    VisitKL.treeDivergence G s Q cp.drawnRows ≤
      ∑ R, (LawVisitation.visits Q s R).toReal * ∑ p : G.Production R,
        (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowLo Γlo Γhi R p)) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowHi (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q cp.drawnRows R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Q R p * Real.log (Q R p) - Q R p * Real.log (cp.rowLo (Γl i) (Γh i) R p))) l
        (𝓝 (VisitKL.rowKL G Q cp.drawnRows R)) :=
  treeDivergence_ref_enclosure_of_row_bounds (P := cp.drawnRows)
    (PricedGrammar.rowLo_pos cp hhi hpos)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).1)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).2) hQ hQs s
    (Plo := fun i => cp.rowLo (Γl i) (Γh i)) (Phi := fun i => cp.rowHi (Γl i) (Γh i))
    (fun R p => (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose R p).1)
    (fun R p => (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose R p).2)

/-- **Pointing under a bracket of the cut solve**, at the drawn rows on `G` of a cut pricing: the
statement of `PricedGrammar.nodeCountMass_bracket_enclosure` with the row bounds read at the cut
triple and the visitation read on the full skeleton. Here a bracket of the cut solve pairs a
subsolution with a supersolution of the cut skeleton's charged operator at the cut pricing's charge
and shares, the row value `1` is that of the unit charge, the total is enclosed under a checked
vector, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix
of the upper rows on `G`. -/
theorem nodeCountMass_bracket_enclosure (cp : G.CutPricing) (s : V)
    {Γlo Γhi : V → ℝ}
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    (∀ R : V, G.pricedAvg cp.drawnRows R (G.unitCharge R) = 1) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob cp.drawnRows * (DerivationLaw.nodeCount τ : ℝ)) ∧
    encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi) s)
        (fun _ => 1) ≤
      ∑' τ : G.Derivation s, τ.prob cp.drawnRows * (DerivationLaw.nodeCount τ : ℝ) ∧
    ∑' τ : G.Derivation s, τ.prob cp.drawnRows * (DerivationLaw.nodeCount τ : ℝ) ≤
      encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
        (fun _ => 1) :=
  nodeCountMass_enclosure_of_row_bounds cp.drawnRows_isProperLaw
    (isSubcriticalLaw_drawnRows cp)
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).1)
    (fun R p => (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi R p).2) s hz hϑ hcert

end CutPricing

end Skeleton

end PricedGrammars

end BracketFunctionals
