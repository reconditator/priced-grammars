/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterRates
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.GlobalRateFactorization

/-!
# The block rate of a one-counter law

On the one-counter pattern at one rule per level, at a law whose rows agree at every interior level
and whose mean matrix is irreducible, the mean number of nodes reached from a rule without passing
through it again grows at least at the least interior mean `mp_min`: a path climbs above the rule
and stays above it. With the rate formula `ρ_glob = max(ρ_loc, mp_min)` the block rate is `mp_min`
wherever `mp_min` is at least the local rate.

## Main results

* `OneCounterPattern.ofReal_interiorMeanMin_le_blockGrowthRate` — `mp_min ≤ ρ_blk(o)` at every
  rule.
* `OneCounterPattern.blockGrowthRate_eq_ofReal_interiorMeanMin` — `ρ_blk(o) = mp_min` where
  `ρ_loc(o) ≤ mp_min`.

## Modeling decisions

* The rates are read in `[0, ∞]`, so `mp_min` enters as `ENNReal.ofReal`.

## Scope

* One rule per level.

## Tags

one-counter pattern, block growth rate, local rate, global rate, mean matrix
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern Unit} {Q : (oneCounter O).ProperLaw}

/-- **Above a rule the paths that avoid it hold the interior walk**: from the interior rule `s + i`,
where every interior rule from `s` on differs from `o`, `(H^n 𝟙)(i) ≤ (M_{∖o}^n 𝟙)(R_{n_∂+s+i})`,
`H` the half-line kernel of the interior step. Here there is one rule per level and `Q` is
law-homogeneous. -/
theorem pow_halfLineKernel_smul_one_le_taboo (hQ : O.IsLawHomogeneous Q) {o : ℕ × Unit} {s : ℕ}
    (hs : ∀ k, O.interiorRule (s + k) ≠ o) (n i : ℕ) :
    (halfLineKernel (O.interiorStep Q.rows) ^ n • fun _ => (1 : ℝ≥0∞)) i ≤
      (taboo ((oneCounter O).meanMatrix Q.rows) {o} ^ n • fun _ => (1 : ℝ≥0∞))
        (O.interiorRule (s + i)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul _ n _).2, (pow_succ_smul _ n _).2, smul_apply, smul_apply]
    have hinj : Function.Injective fun k => O.interiorRule (s + k) :=
      O.interiorRule_injective.comp (add_right_injective s)
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun T =>
        taboo ((oneCounter O).meanMatrix Q.rows) {o} (O.interiorRule (s + i)) T *
          (taboo ((oneCounter O).meanMatrix Q.rows) {o} ^ n • fun _ => (1 : ℝ≥0∞)) T)
    refine mul_le_mul' (le_of_eq ?_) (ih k)
    rw [taboo_apply_of_notMem _ (show O.interiorRule (s + k) ∉ ({o} : Set (ℕ × Unit)) from hs k),
      meanMatrix_interiorRule hQ, halfLineKernel_apply, halfLineKernel_apply]
    congr 2
    push_cast
    ring

/-- **The block rate is at least the least interior mean**: at one rule per level, for a
law-homogeneous law whose mean matrix is irreducible, `mp_min ≤ ρ_blk(o)` at every rule `o`. -/
theorem ofReal_interiorMeanMin_le_blockGrowthRate (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) (o : ℕ × Unit) :
    ENNReal.ofReal (O.interiorMeanMin Q.rows ()) ≤ (oneCounter O).blockGrowthRate Q.rows o := by
  rw [ofReal_interiorMeanMin, ← rowGrowthRate_halfLineKernel _ 0]
  have hs : ∀ k, O.interiorRule (o.1 + 1 + k) ≠ o := fun k h => by
    have h1 := congrArg Prod.fst h
    simp only [interiorRule] at h1
    omega
  obtain ⟨a, ha⟩ := hirr.exists_taboo_pow_ne_zero o (O.interiorRule (o.1 + 1 + 0))
  refine ENNReal.limsup_rpow_le_of_le_shift ha a fun n => ⟨a, le_rfl, ?_⟩
  rw [coeff_tabooRowSumSeries]
  exact (mul_le_mul' le_rfl (pow_halfLineKernel_smul_one_le_taboo hQ hs n 0)).trans
    (pow_apply_mul_le_pow_add_smul _ _ a n _ _)

/-- **The block rate of a one-counter law is the least interior mean** wherever that is at least the
local rate: at one rule per level, for a law-homogeneous law whose mean matrix is irreducible, if
`ρ_loc(o) ≤ mp_min` then `ρ_blk(o) = mp_min`. -/
theorem blockGrowthRate_eq_ofReal_interiorMeanMin (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) {o : ℕ × Unit}
    (hloc : (oneCounter O).localRate Q.rows o ≤ ENNReal.ofReal (O.interiorMeanMin Q.rows ())) :
    (oneCounter O).blockGrowthRate Q.rows o = ENNReal.ofReal (O.interiorMeanMin Q.rows ()) := by
  refine le_antisymm ?_ (ofReal_interiorMeanMin_le_blockGrowthRate hQ hirr o)
  refine (le_max_right _ _).trans
    ((max_localRate_blockGrowthRate_le_globalRate Q.rows o).trans ?_)
  rw [globalRate_oneCounter_eq_max hQ hirr o, max_eq_right hloc]

end OneCounterPattern

end PricedGrammars

end

end
