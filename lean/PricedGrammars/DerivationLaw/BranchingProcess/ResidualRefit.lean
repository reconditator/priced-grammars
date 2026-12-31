/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
import PricedGrammars.DerivationLaw.BranchingProcess.Extinction

/-!
# Total derivation likelihood at most one, through a dominating offspring law

`PricedGrammars.DerivationLaw.Entropy.ResidualLedger` supplies the entropy toolkit, the
derivation counts and the likelihood `treeProb`. This file reads a row table as an offspring
law that dominates it, and concludes that for a nonnegative table whose every live row is a
distribution or identically zero, the derivation likelihoods of any finite set of distinct complete
derivations sum to at most one.

## Main definitions

* `rowLaw`, `lawOf` — a row of a table read as a distribution, and the offspring law the table
  induces.

## Main results

* `ofReal_le_productionLaw`, `ofReal_treeProb_le_weight` — the induced law dominates the table and
  the derivation likelihood.
* `sum_treeProb_le_one` — **the derivations carry total probability at most one**, for a
  nonnegative table whose every live row sums to one or vanishes; proved by transporting to
  `DerivationLaw.mass_le_one`.

## Modeling decisions

* `lawOf` is computed from its input table: a row that sums to one is read as it stands, and a row
  that does not is replaced by the uniform row in `rowLaw`. It is not the pricing output of a
  charge and a share vector; it serves only as a dominating law in the bound. The domination
  lemmas therefore assume every row is either a distribution or identically zero.
* Sums run over a `Finset` of distinct complete derivations, so every sum is finite.

## Scope

Only the domination lemmas and the bound on a finite sum of likelihoods are proved. No count-ratio
assignment, divergence ledger or information projection is defined or proved in this module, and
the bound is not stated for an infinite set of derivations.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006

## Tags

derivation likelihood, offspring law, row table, skeleton
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

namespace PricedGrammars

namespace ResidualLedger

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V]

/-! ### Total derivation probability is at most one -/

/-- A row of an assignment, its negative entries read as `0`, as a distribution when it then sums to
one; the uniform row otherwise. -/
noncomputable def rowLaw (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ)
    (R : V) : PMF (G.Production R) :=
  if hs : ∑ p : G.Production R, ENNReal.ofReal (P R p) = 1 then PMF.ofFintype _ hs
  else @PMF.uniformOfFintype (G.Production R) _ (G.nonempty R)

/-- The offspring law read off an assignment through `rowLaw`: a row whose entries, negative ones
read as `0`, sum to one is kept, and any other row is replaced by the uniform row. It dominates the
assignment where every row is a distribution or identically zero. -/
noncomputable def lawOf (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ) :
    ProperLaw G where
  productionLaw := fun R => rowLaw G P R

/-- Where every row of a nonnegative assignment is a distribution or identically zero, the
constructed law dominates it. -/
theorem ofReal_le_productionLaw (G : Skeleton V) {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p)
    (hrow : ∀ R : V, (∑ p : G.Production R, P R p = 1) ∨ (∀ p : G.Production R, P R p = 0))
    {R : V} (p : G.Production R) :
    ENNReal.ofReal (P R p) ≤ (lawOf G P).productionLaw R p := by
  change ENNReal.ofReal (P R p) ≤ rowLaw G P R p
  rw [rowLaw]
  split_ifs with hs
  · rw [PMF.ofFintype_apply]
  · rcases hrow R with hone | hzero
    · exact absurd (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p' _ => hP R p', hone,
          ENNReal.ofReal_one]) hs
    · rw [hzero p, ENNReal.ofReal_zero]
      exact zero_le

/-- The derivation likelihood is dominated by the constructed law's weight. Here the assignment is
nonnegative and every row of it is a distribution or identically zero. -/
theorem ofReal_treeProb_le_weight (G : Skeleton V) {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p)
    (hrow : ∀ R : V, (∑ p : G.Production R, P R p = 1) ∨ (∀ p : G.Production R, P R p = 0))
    {R : V} (t : G.Derivation R) :
    ENNReal.ofReal (treeProb G P t) ≤ derivMass (lawOf G P) t := by
  induction t with
  | @node R' p ch ih =>
      rw [treeProb, derivMass,
        ENNReal.ofReal_mul (hP R' p),
        ENNReal.ofReal_prod_of_nonneg
          fun c _ => treeProb_nonneg G hP (ch c.1 c.2)]
      exact mul_le_mul' (ofReal_le_productionLaw G hP hrow p)
        (Finset.prod_le_prod' fun c _ => ih c.1 c.2)

/-- **The derivations carry total probability at most one.** For a nonnegative
assignment whose every live row sums to one or vanishes, any finite set of distinct
complete derivations has total likelihood at most one. -/
theorem sum_treeProb_le_one (G : Skeleton V) {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p)
    (hrow : ∀ R : V, (∑ p : G.Production R, P R p = 1) ∨ (∀ p : G.Production R, P R p = 0))
    {R : V} (τ : Finset (G.Derivation R)) :
    ∑ t ∈ τ, treeProb G P t ≤ 1 := by
  rw [← ENNReal.ofReal_le_one,
    ENNReal.ofReal_sum_of_nonneg fun t _ => treeProb_nonneg G hP t]
  calc ∑ t ∈ τ, ENNReal.ofReal (treeProb G P t)
      ≤ ∑ t ∈ τ, derivMass (lawOf G P) t :=
        Finset.sum_le_sum fun t _ => ofReal_treeProb_le_weight G hP hrow t
    _ ≤ ∑' t : G.Derivation R, derivMass (lawOf G P) t := ENNReal.sum_le_tsum τ
    _ ≤ 1 := mass_le_one (lawOf G P) R

end ResidualLedger

end PricedGrammars
