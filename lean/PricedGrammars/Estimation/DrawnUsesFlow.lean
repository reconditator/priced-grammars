/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Expected uses of a priced law as flows

At an admissible grammar `G` with start `s`, a charge `γ` and a share vector `m`, on either arm, the
expected uses `t^m_s(p) = v_s(R)·P_{γ,m}(p|R)` (`Skeleton.drawnUses`) are the expected
production counts of the law at `(γ, m)` from `s`; they conserve flow with root mass `𝟙_s` and are
anchored there.

## Main results

* `Skeleton.lintegral_useCount_shareLaw` — at an admissible grammar and a share vector, on
  either arm, the expected number of uses of every production under the law at `(γ, m)` is
  `drawnUses cut γ m s R p`;
* `Skeleton.expectedCountsUnder_shareLaw` — the same, read as the expected counts of the law;
* `Skeleton.conservesFlow_drawnUses`, `Skeleton.isAnchored_drawnUses` — under the same
  hypotheses the expected uses conserve flow on `G` with root mass `𝟙_s` and are anchored there.

## Modeling decisions

* The expected uses are read as lower integrals of `useCount` in `ℝ≥0∞` and, through
  `expectedCountsUnder`, as real expected counts; both agree because the expected uses are finite
  and nonnegative.
* The root mass of a law on derivations from `s` is `𝟙_s = Pi.single s 1`.
* Flow conservation and anchoring are the predicates `Skeleton.ConservesFlow` and
  `Skeleton.IsAnchored` of module `CorpusCounts`, which also carries their stability under
  scaling (`Skeleton.ConservesFlow.const_mul`, `Skeleton.IsAnchored.const_mul`).

## Scope

The identities for the expected uses need an admissible grammar and a share vector: there the drawn
rows are proper, positive and subcritical. Nothing is claimed at a closed share vector with zero
entries, nor for an arbitrary law.

## Tags

expected uses, flow conservation, anchoring, priced law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {G : Skeleton V}

/-- **The expected uses are the expected production counts** of the law at `(γ, m)`: from the start
`s`, at an admissible grammar with charge `γ` and a share vector `m`, on either arm. -/
theorem lintegral_useCount_shareLaw {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
      ENNReal.ofReal (G.drawnUses cut γ m s R p) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ,
    VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p, drawnUses_apply,
    drawnTreeLawVisitation_eq]

/-- The expected counts of the law at `(γ, m)` are its expected uses, from the start `s`, at an
admissible grammar with charge `γ` and a share vector `m`, on either arm. -/
theorem expectedCountsUnder_shareLaw {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.expectedCountsUnder (G.shareLaw cut γ m s) = G.drawnUses cut γ m s := by
  funext R p
  rw [expectedCountsUnder_apply]
  have hc : ∀ τ : G.Derivation s, DerivationLaw.derivProductionCount G p τ =
      ((Derivation.useCount ⟨R, p⟩ τ : ℕ) : ℝ≥0∞) := fun τ =>
    (VisitationNeumann.useCount_cast p τ).symm
  simp only [hc]
  rw [lintegral_useCount_shareLaw hadm cut hm R p,
    ENNReal.toReal_ofReal (drawnUses_pos hadm cut hm R p).le]

/-- **The expected uses conserve flow** on `G` with root mass `𝟙_s`, at an admissible grammar with
start `s` and a share vector, on either arm. -/
theorem conservesFlow_drawnUses {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.ConservesFlow (G.drawnUses cut γ m s) (Pi.single s 1) :=
  conservesFlow_of_shareLaw hadm cut hm (fun R p => (drawnUses_pos hadm cut hm R p).le)
    (lintegral_useCount_shareLaw hadm cut hm)

/-- **The expected uses are anchored** at `𝟙_s`, at an admissible grammar with start `s` and a share
vector, on either arm. -/
theorem isAnchored_drawnUses {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.IsAnchored (G.drawnUses cut γ m s) (Pi.single s 1) :=
  isAnchored_of_isCountTarget hadm (drawnUses_pos hadm cut hm)

end Skeleton

end PricedGrammars
