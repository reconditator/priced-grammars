/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts

/-!
# The entropy of a countable derivation law

On a finite set of derivations every quantity in an information divergence is a real number. The
countable carrier — the full derivation set of a grammar with a self-embedding rule — is different:
masses, entropies and divergence terms are read in `ℝ≥0∞`. This module supplies the entropy of a
countable law on complete derivations.

## Main definitions

* `treeEntropy` — the entropy of a countable law on complete derivations from `s`.

## Main results

* `tsum_mul_log` — for a law of total mass one, `Σ_t ν t · log (ν t)` is minus the real reading
  of `treeEntropy`.

## Modeling decisions

* **The law is any countable law on complete derivations** from `s`, `ℝ≥0∞`-valued.
* **Finiteness is explicit.** Total mass one appears as a hypothesis exactly where used.

## Scope

Only the entropy and the elementary facts about it are stated. No divergence
between a law and a derivation law, no decomposition and no projection inequality is made here.
`tsum_mul_log` reads the entropy on the reals through `ENNReal.toReal`, which is `0` when the
entropy is `⊤`; no finiteness of the entropy is assumed or proved.

## Tags

entropy, countable support, skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableResidual

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ExpectedCounts
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-! ### The entropy of a countable law -/

/-- **The entropy of a countably supported derivation law**, in `ℝ≥0∞`. For a
law of total mass one the integrand is nonnegative (`negMulLog_toReal_nonneg`); the value
`⊤` is allowed. -/
noncomputable def treeEntropy (G : Skeleton V) {s : V}
    (ν : G.Derivation s → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : G.Derivation s, ENNReal.ofReal (Real.negMulLog (ν t).toReal)

/-! ### The finiteness bookkeeping -/

variable {ν : G.Derivation s → ℝ≥0∞}

/-- Each derivation of a law of total mass `1` carries mass at most `1`. -/
theorem toReal_le_one_of_totalMass (htot : totalMass G ν = 1) (t : G.Derivation s) :
    (ν t).toReal ≤ 1 := by
  have hle : ν t ≤ 1 := by
    rw [← htot, totalMass]
    exact ENNReal.le_tsum t
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- `negMulLog` is nonnegative on the masses of a law of total mass `1`, so the
entropy sum has nonnegative terms. -/
theorem negMulLog_toReal_nonneg (htot : totalMass G ν = 1) (t : G.Derivation s) :
    0 ≤ Real.negMulLog (ν t).toReal :=
  Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_le_one_of_totalMass htot t)

/-- For a law `ν` of total mass one, the real sum `Σ_t ν t · log (ν t)` is `−H(ν)`: the entropy read
on the reals. -/
theorem tsum_mul_log (htot : totalMass G ν = 1) :
    (∑' t : G.Derivation s, (ν t).toReal * Real.log (ν t).toReal)
      = -(treeEntropy G ν).toReal := by
  have hval : (treeEntropy G ν).toReal
      = ∑' t : G.Derivation s, Real.negMulLog (ν t).toReal := by
    rw [treeEntropy, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun t => ENNReal.toReal_ofReal (negMulLog_toReal_nonneg htot t)
  rw [hval, ← tsum_neg]
  exact tsum_congr fun t => by rw [Real.negMulLog]; ring

variable [DecidableEq V]

end CountableResidual

end PricedGrammars
