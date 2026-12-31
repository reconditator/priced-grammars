/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionPowLimit
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.FixedPointTreeLaw

/-!
# A continuum of fixed points between the finishing probabilities and local extinction

For a proper law `Q` on a countable skeleton and a set `A` of rules such that every production of a
rule outside `A` has at most one reference, on the event that the derivation from `R` visits `A` at
finitely many depths its generation sizes are eventually constant: the number `N_∞` of lines that
never stop exists. For every `s ∈ [0, 1]` the mean `s_s(R) = 𝔼_R[𝟙_{A finitely} · s^{N_∞}]` is a
fixed point of the tree system; `s_0` is `q`, the finishing probabilities, `s_1` the local
extinction probability `q(·, A)`, and `s ↦ s_s(R)` is continuous and nondecreasing on `[0, 1]`,
strictly increasing when `q(R) < q(R, A)`. So the values `s_s(R)`, `s ∈ [0, 1]`, fill the interval
`[q(R), q(R, A)]`.

## Main results

* `PricedGrammars.CountableSkeleton.isTreeSystemFixedPoint_lintegral_localExtinctionPowLimit` —
  `s_s` is a fixed point of the tree system for every `s ≤ 1`.
* `PricedGrammars.CountableSkeleton.lintegral_localExtinctionPowLimit_zero`,
  `PricedGrammars.CountableSkeleton.lintegral_localExtinctionPowLimit_one` — `s_0 = q`,
  `s_1 = q(·, A)` (the second for every `A`).
* `PricedGrammars.CountableSkeleton.strictMonoOn_lintegral_localExtinctionPowLimit` — strictly
  increasing on `[0, 1]` at a rule with `q(R) < q(R, A)`.
* `PricedGrammars.CountableSkeleton.image_lintegral_localExtinctionPowLimit` — the values on
  `[0, 1]` fill `[q(R), q(R, A)]`.

## Modeling decisions

* The derivation tree is read on the law of the production array
  (`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`); `s^{N_∞}` on local extinction
  is `MarkedGaltonWatson.localExtinctionPowLimit`. Laws are read, never formed.
* The hypothesis "at most one reference outside `A`" is on the skeleton: every production of a rule
  outside `A` has at most one reference.

## Scope

* No properness of the rows beyond a law, no positivity, irreducibility or finitely many productions
  at every rule is used.
* Whether these are all the fixed points between `q` and `q(·, A)` is not addressed.

## Tags

countable skeleton, tree system, fixed point, local extinction, multiplicative functional
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V} [Countable V] (Q : G.ProperLaw) {A : Set V}

/-- **A fixed point for every `s`**: if every production of a rule outside `A` has at most one
reference, then for `s ≤ 1` the mean `R ↦ 𝔼_R[𝟙_{A finitely} · s^{N_∞}]` is a fixed point of the
tree system. -/
theorem isTreeSystemFixedPoint_lintegral_localExtinctionPowLimit
    (hA : ∀ R ∉ A, ∀ p : G.Production R, G.refCount p ≤ 1) {s : ℝ≥0∞} (hs : s ≤ 1) :
    G.IsTreeSystemFixedPoint Q.rows
      fun R => ∫⁻ ω, localExtinctionPowLimit G.mult A s R ω ∂Q.productionArrayLaw :=
  isTreeSystemFixedPoint_lintegral_of_isMultiplicative
    (isMultiplicative_localExtinctionPowLimit Q.productionMeasure hA hs)
    (fun R => measurable_localExtinctionPowLimit measurableChildren_mult R)
    (fun R ω => localExtinctionPowLimit_le_one hs R ω)

/-- **At `s = 0` the fixed point is the vector of finishing probabilities**, when every production
of a rule outside `A` has at most one reference. -/
theorem lintegral_localExtinctionPowLimit_zero
    (hA : ∀ R ∉ A, ∀ p : G.Production R, G.refCount p ≤ 1) (R : V) :
    ∫⁻ ω, localExtinctionPowLimit G.mult A 0 R ω ∂Q.productionArrayLaw =
      G.extinctionVector Q.rows R := by
  rw [localExtinctionPowLimit_zero hA R,
    lintegral_indicator_one (measurableSet_extinct measurableChildren_mult R),
    productionArrayLaw_extinct]

/-- **At `s = 1` the fixed point is the local extinction probability at `A`**, for every set
`A`. -/
theorem lintegral_localExtinctionPowLimit_one (R : V) :
    ∫⁻ ω, localExtinctionPowLimit G.mult A 1 R ω ∂Q.productionArrayLaw =
      G.localExtinctionProb Q.rows A R := by
  rw [localExtinctionPowLimit_one R,
    lintegral_indicator_one (measurableSet_locallyExtinct measurableChildren_mult A R),
    productionArrayLaw_locallyExtinct]

/-- **Strictly increasing on `[0, 1]`** at a rule with `q(R) < q(R, A)`, when every production of a
rule outside `A` has at most one reference. -/
theorem strictMonoOn_lintegral_localExtinctionPowLimit
    (hA : ∀ R ∉ A, ∀ p : G.Production R, G.refCount p ≤ 1) {R : V}
    (hq : G.extinctionVector Q.rows R < G.localExtinctionProb Q.rows A R) :
    StrictMonoOn (fun s => ∫⁻ ω, localExtinctionPowLimit G.mult A s R ω ∂Q.productionArrayLaw)
      (Set.Iic 1) := by
  have hpos : Q.productionArrayLaw (LocallyExtinct G.mult A R \ Extinct G.mult R) ≠ 0 := by
    intro h0
    have e := productionArrayLaw_locallyExtinct_diff_extinct_add Q A R
    rw [h0, zero_add] at e
    exact hq.ne e
  intro t _ t' ht' htt
  exact lintegral_localExtinctionPowLimit_lt Q.productionMeasure measurableChildren_mult hA hpos
    htt ht'

/-- **The fixed points fill the interval** `[q(R), q(R, A)]`: when every production of a rule
outside `A` has at most one reference, the values `𝔼_R[𝟙_{A finitely} · s^{N_∞}]`, `s ∈ [0, 1]`, are
exactly the points of `[q(R), q(R, A)]`. -/
theorem image_lintegral_localExtinctionPowLimit
    (hA : ∀ R ∉ A, ∀ p : G.Production R, G.refCount p ≤ 1) (R : V) :
    (fun s => ∫⁻ ω, localExtinctionPowLimit G.mult A s R ω ∂Q.productionArrayLaw) ''
        Set.Icc 0 1 =
      Set.Icc (G.extinctionVector Q.rows R) (G.localExtinctionProb Q.rows A R) := by
  have hcont := (continuousOn_lintegral_localExtinctionPowLimit Q.productionMeasure
    measurableChildren_mult hA R).mono (Set.Icc_subset_Iic_self (a := (0 : ℝ≥0∞)))
  have hmono := fun t t' (h : t ≤ t') =>
    lintegral_localExtinctionPowLimit_mono Q.productionMeasure hA (A := A) R h
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← lintegral_localExtinctionPowLimit_zero Q hA R]; exact hmono _ _ ht.1
    · rw [← lintegral_localExtinctionPowLimit_one Q R]; exact hmono _ _ ht.2
  · have h := intermediate_value_Icc (zero_le_one' ℝ≥0∞) hcont
    rwa [lintegral_localExtinctionPowLimit_zero Q hA R,
      lintegral_localExtinctionPowLimit_one Q R] at h

end CountableSkeleton

end PricedGrammars
