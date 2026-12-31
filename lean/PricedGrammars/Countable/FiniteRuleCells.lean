/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.DialCopyLevels
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.FiniteRuleOpenBlock
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.OpenBlockZeroOne
import PricedGrammars.Countable.PhaseCells

/-!
# The cells of an irreducible law on finitely many rules

On finitely many rules an irreducible mean matrix has one rate: the local rate, the threshold rate
`ρ_1c` and the global rate are equal, with any number of productions at a rule (an infinite entry of
the mean matrix makes all three infinite). A finite rate is not attained: at an attained rate the
unit charge has a finite solved charge at that share scale, bounded on finitely many rules, and the
bounded spectral radius then lies strictly below it. On a productive skeleton a strictly positive
law finishes exactly at a rate of at most one, and no block is open. So the law is in cell 1, 3 or
7s, as the rate is below, at or above one: the safe, the critical and the supercritical laws.

## Main results

* `NonnegKernel.IsIrreducible.rowGrowthRate_eq_convergenceNorm_of_finite` — one rate at an
  irreducible kernel on a finite index set, infinite entries included.
* `CountableSkeleton.not_isGlobalRateAttained_of_finite` — a finite global rate is not attained.
* `CountableSkeleton.isCell_iff_localRate_of_finite` — the three cells.

## Modeling decisions

* The rate is read as `localRate` at one rule, a value in `[0, ∞]`; at finite means it is the
  spectral radius of the mean matrix
  (`NonnegKernel.IsIrreducible.convergenceNorm_eq_realRadius`).

## Scope

An irreducible mean matrix. On a skeleton that is not productive the conclusion can fail: the loop
with one production (`CountableSkeleton.LocalExtinctionCertificateWitness.loop`) has rate one and
does not finish.

## Tags

countable skeleton, finite skeleton, phase, cell, local rate, global rate, irreducible kernel
-/

@[expose] public section

noncomputable section

open Filter Topology NonnegKernel

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*}

/-- An infinite entry of an irreducible kernel makes the convergence norm infinite. -/
theorem IsIrreducible.convergenceNorm_eq_top_of_apply_eq_top {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {a b : ι} (hab : K a b = ⊤) (i : ι) : convergenceNorm K i = ⊤ := by
  rw [hK.convergenceNorm_eq i a]
  obtain ⟨k, hk⟩ := hK.exists_pow_apply_ne_zero b a
  have h1 : (K ^ (k + 1)) a a = ⊤ := by
    rw [pow_succ', mul_apply]
    refine top_le_iff.1 (le_trans ?_ (ENNReal.le_tsum b))
    rw [hab, ENNReal.top_mul hk]
  have hpow : ∀ j : ℕ, (K ^ ((k + 1) * (j + 1))) a a = ⊤ := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      rw [show (k + 1) * (j + 1 + 1) = (k + 1) * (j + 1) + (k + 1) by ring, pow_add, mul_apply]
      refine top_le_iff.1 (le_trans ?_ (ENNReal.le_tsum a))
      rw [ih, h1, ENNReal.top_mul_top]
  rw [convergenceNorm, limsup_eq_iInf_iSup_of_nat']
  refine iInf_eq_top.2 fun N => top_le_iff.1 ?_
  have hN : N ≤ (k + 1) * (N + 1) := by nlinarith
  refine le_iSup_of_le ((k + 1) * (N + 1) - N) ?_
  rw [Nat.sub_add_cancel hN, hpow]
  have : 0 < (k + 1) * (N + 1) := by positivity
  rw [ENNReal.top_rpow_of_pos (by positivity)]

/-- **On a finite index set an irreducible kernel has one rate**: the row growth rate is the
convergence norm, infinite entries included. -/
theorem IsIrreducible.rowGrowthRate_eq_convergenceNorm_of_finite [Finite ι] {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (i : ι) : rowGrowthRate K i = convergenceNorm K i := by
  classical
  have := Fintype.ofFinite ι
  by_cases hfin : ∀ a b, K a b ≠ ⊤
  · rw [(hK.rowGrowthRate_eq_realRadius hfin i).1, hK.convergenceNorm_eq_realRadius hfin i]
  · push Not at hfin
    obtain ⟨a, b, hab⟩ := hfin
    have h := hK.convergenceNorm_eq_top_of_apply_eq_top hab i
    exact le_antisymm (h ▸ le_top) (convergenceNorm_le_rowGrowthRate K i)

end NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **On finitely many rules a finite global rate is not attained**, at a law with an irreducible
mean matrix. -/
theorem not_isGlobalRateAttained_of_finite [Finite V] (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hρ : G.globalRate Q.rows o ≠ ⊤) :
    ¬ G.IsGlobalRateAttained Q.rows o := by
  intro hatt
  have hy := (isDialVector_unitCharge_globalRate_of_isGlobalRateAttained Q hirr hρ hatt).1
  have hρ0 : G.globalRate Q.rows o ≠ 0 := fun h0 =>
    hirr.convergenceNorm_ne_zero o (le_antisymm (h0 ▸ convergenceNorm_le_rowGrowthRate _ o) bot_le)
  have hC : G.boundedChargeClass G.unitCharge
      (G.discountedExpectedCharge G.unitCharge Q.rows (G.globalRate Q.rows o)) := by
    have := Fintype.ofFinite V
    refine ⟨hasChargeFloor_unitCharge, ⟨1, fun _ _ => le_rfl⟩, ?_⟩
    refine ⟨∑ R,
      (G.discountedExpectedCharge G.unitCharge Q.rows (G.globalRate Q.rows o) R).toNNReal,
      fun R => ?_⟩
    rw [← ENNReal.coe_toNNReal (hy.2.1 R)]
    exact_mod_cast Finset.single_le_sum (f := fun R =>
      (G.discountedExpectedCharge G.unitCharge Q.rows (G.globalRate Q.rows o) R).toNNReal)
      (fun _ _ => zero_le) (Finset.mem_univ R)
  exact absurd (boundedSpectralRadius_lt_of_isDialVector Q hC hρ0 hρ hy)
    (not_lt.2 (rowGrowthRate_le_boundedSpectralRadius _ o))

/-- **The cells on finitely many rules**: on a productive skeleton with finitely many rules, any
number of productions at a rule, a strictly positive law with an irreducible mean matrix has one
rate `ρ_loc(o) = ρ_1c(o) = ρ_glob(o)`, and is in cell 1, 3 or 7s as that rate is below, at or above
one. -/
theorem isCell_iff_localRate_of_finite [Finite V] (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.boundedCollatzWielandt Q.rows o = G.localRate Q.rows o ∧
      G.globalRate Q.rows o = G.localRate Q.rows o ∧
      (G.IsCell1 Q.rows ↔ G.localRate Q.rows o < 1) ∧
      (G.IsCell3 Q.rows ↔ G.localRate Q.rows o = 1) ∧
      (G.IsCell7s Q.rows ↔ 1 < G.localRate Q.rows o) := by
  have hglob : ∀ R, G.globalRate Q.rows R = G.localRate Q.rows o := fun R => by
    rw [globalRate_eq, localRate_eq, hirr.rowGrowthRate_eq R o,
      hirr.rowGrowthRate_eq_convergenceNorm_of_finite o]
  have hloc : ∀ R, G.localRate Q.rows R = G.localRate Q.rows o := fun R => by
    rw [localRate_eq, localRate_eq, hirr.convergenceNorm_eq R o]
  have hfin := isFinishing_iff_forall_localRate_le_one hG hQ
  have h1c := localRate_le_boundedCollatzWielandt_le_globalRate Q.rows o
  refine ⟨le_antisymm (h1c.2.trans_eq (hglob o)) h1c.1, hglob o,
    ⟨fun h => (hglob o) ▸ h o, fun h R => (hglob R).trans_lt h⟩,
    ⟨fun h => (hglob o) ▸ (h.1 o).1, fun h => ⟨fun R => ⟨(hglob R).trans h,
      not_isGlobalRateAttained_of_finite Q hirr (by rw [hglob R, h]; exact ENNReal.one_ne_top)⟩,
      hfin.2 fun R => (hloc R).trans_le h.le⟩⟩,
    ⟨fun h => h.1 o, fun h => ?_⟩⟩
  have h7 : G.IsCell7 Q.rows := fun R => by rw [hloc R]; exact h
  exact (isCell7s_iff_not_hasOpenBlock hirr (hQ.productive_iff_forall_extinctionVector_pos.1 hG)
    (V₀ := {o}) ⟨Set.finite_singleton o, Set.singleton_nonempty o⟩ h7).2
    (not_hasOpenBlock_of_isIrreducible hQ hirr (Set.singleton_nonempty o))

end CountableSkeleton

end PricedGrammars

end
