/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws

/-!
# Laws agreeing with a base within every class keep uniformity within sizes

Let `P` be a law on a set with measurable singletons and `sz` a size map. Call a law `Q`
*uniform within every size* when any two outcomes of the same size carry the same point mass:
`sz τ = sz τ' → Q{τ} = Q{τ'}`. If a class map `cls` reads only the size (outcomes of one size lie
in one class), every law `Q{τ} = Z_f⁻¹·f(cls τ)·P{τ}` of a class factor is the base times one
constant on each size, so it is uniform within every size whenever `P` is.

## Main results

* `ClassInvariantLaw.factorLaw_singleton_eq_of_sizeUniform` — the law of a class factor over a
  class map reading only the size is uniform within every size when its base is.
* `ClassInvariantLaw.IsClosureMember.singleton_eq_of_sizeUniform`,
  `ClassInvariantLaw.IsMember.singleton_eq_of_sizeUniform` — the same for every member of the
  family and of its closure.
* `ClassInvariantLaw.truncatedSize_eq_of_eq` — the size truncated at a level reads only the size.

## Modeling decisions

* **Uniform within every size, inline.** The property is the implication on point masses; no
  predicate is introduced. "Reads only the size" is the hypothesis
  `sz τ = sz τ' → cls τ = cls τ'`.
* **No hypothesis on the factor.** The factor law is read through its point-mass formula, which
  holds at every factor.

## Scope

Point masses only; nothing is said about the class masses, which the factor moves. Uniformity is
carried from the base, never produced.

## Tags

class-invariant law, size family, uniform within every size
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] {ι : Type*}

/-- **A class factor over a class map reading only the size keeps uniformity within sizes**: if
the class of an outcome depends only on its size and the base is uniform within every size, so is
the law of every class factor. -/
theorem factorLaw_singleton_eq_of_sizeUniform {P : Measure T} {sz : T → ℕ} {cls : T → ι}
    (hcls : ∀ τ τ', sz τ = sz τ' → cls τ = cls τ')
    (hP : ∀ τ τ', sz τ = sz τ' → P {τ} = P {τ'}) (f : ι → ℝ≥0) {τ τ' : T}
    (h : sz τ = sz τ') : factorLaw P cls f {τ} = factorLaw P cls f {τ'} := by
  rw [factorLaw_singleton, factorLaw_singleton, hcls τ τ' h, hP τ τ' h]

/-- A member of the closure of the family over a class map reading only the size is uniform within
every size when its base is. -/
theorem IsClosureMember.singleton_eq_of_sizeUniform {P Q : Measure T} {sz : T → ℕ}
    {cls : T → ι} (hQ : IsClosureMember P cls Q) (hcls : ∀ τ τ', sz τ = sz τ' → cls τ = cls τ')
    (hP : ∀ τ τ', sz τ = sz τ' → P {τ} = P {τ'}) {τ τ' : T} (h : sz τ = sz τ') :
    Q {τ} = Q {τ'} := by
  obtain ⟨f, -, -, rfl⟩ := hQ
  exact factorLaw_singleton_eq_of_sizeUniform hcls hP f h

/-- A member of the family over a class map reading only the size is uniform within every size
when its base is. -/
theorem IsMember.singleton_eq_of_sizeUniform {P Q : Measure T} {sz : T → ℕ} {cls : T → ι}
    (hQ : IsMember P cls Q) (hcls : ∀ τ τ', sz τ = sz τ' → cls τ = cls τ')
    (hP : ∀ τ τ', sz τ = sz τ' → P {τ} = P {τ'}) {τ τ' : T} (h : sz τ = sz τ') :
    Q {τ} = Q {τ'} := by
  obtain ⟨f, -, -, rfl⟩ := hQ
  exact factorLaw_singleton_eq_of_sizeUniform hcls hP f h

omit [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- The size truncated at a level reads only the size. -/
theorem truncatedSize_eq_of_eq {sz : T → ℕ} (J : ℕ∞) {τ τ' : T} (h : sz τ = sz τ') :
    truncatedSize sz J τ = truncatedSize sz J τ' := by
  rw [truncatedSize_eq, truncatedSize_eq, h]

end ClassInvariantLaw
