/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SizeEnumeration
import PricedGrammars.Classical.Order.RankRange
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The range of the global index of the derivations

The global index numbers the derivations from a start rule by size first and canonically within a
size (`SizeEnumeration.globalIndex`). The global unrank reads the numbering back, a shorter
derivation has a smaller index, and the range of the index is downward closed (all proved with
the definitions). This file shows that the numbering has no gaps: its range is the initial segment
`{0, …, |Der(s)| − 1}` when the derivations are finitely many and all of `ℕ` when they are
infinitely many, which happens in particular when a rule on a cycle lies below the start of a
productive grammar (the converse is not stated here).

## Main results

* `SizeEnumeration.range_globalIndex_eq_Iio` — with finitely many derivations, the range is
  `Set.Iio (Nat.card (G.Derivation s))`.
* `SizeEnumeration.surjective_globalIndex`,
  `SizeEnumeration.surjective_globalIndex_of_not_isAcyclicBelow` — with infinitely many
  derivations (in particular when a rule on a cycle lies below the start of a productive grammar),
  the global index is onto `ℕ`.

## Modeling decisions

* **The count of all derivations is `Nat.card`** of the derivation type, used only when that type
  is finite.
* **"A cycle below the start" is `¬ Condensation.IsAcyclicBelow G s`**; the passage to infinitely
  many derivations uses productivity (every rule has a derivation).

## Scope

* Nothing here computes the exact counts; the statements hold for every order data.
* The probability order of `SizeEnumeration` is not treated here.

## Tags

global index, enumeration, unranking, initial segment, derivation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SizeEnumeration

open DerivationLaw DerivationSizeCount

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- **With finitely many derivations, the global index runs over `{0, …, |Der(s)| − 1}`.** -/
theorem range_globalIndex_eq_Iio (o : EnumOrder G) (s : V) [Finite (G.Derivation s)] :
    Set.range (globalIndex o : G.Derivation s → ℕ) = Set.Iio (Nat.card (G.Derivation s)) :=
  Order.range_eq_Iio_natCard (globalIndex_injective o s) (isLowerSet_range_globalIndex o s)

/-- **With infinitely many derivations, the global index is onto `ℕ`.** -/
theorem surjective_globalIndex (o : EnumOrder G) (s : V) [Infinite (G.Derivation s)] :
    Function.Surjective (globalIndex o : G.Derivation s → ℕ) :=
  Order.surjective_of_isLowerSet_range (globalIndex_injective o s)
    (isLowerSet_range_globalIndex o s)

/-- **A cycle below the start makes the global index onto `ℕ`.** On a productive grammar, when a
rule on a cycle lies below the start `s`, the derivations from `s` are infinitely many and the
global index is surjective. -/
theorem surjective_globalIndex_of_not_isAcyclicBelow (o : EnumOrder G) {s : V}
    (hG : G.Productive) (h : ¬ Condensation.IsAcyclicBelow G s) :
    Function.Surjective (globalIndex o : G.Derivation s → ℕ) :=
  have : Infinite (G.Derivation s) :=
    DerivationCount.infinite_derivation_of_not_acyclicBelow
      ((Skeleton.absorbing_iff_productive G).mpr hG)
      fun h' => h ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).mpr h')
  surjective_globalIndex o s

end SizeEnumeration

end PricedGrammars
