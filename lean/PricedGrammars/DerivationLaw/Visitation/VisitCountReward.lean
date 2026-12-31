/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.Variance
import Mathlib.Algebra.CharP.Defs

/-!
# The derivation size and the visit counts as accumulated charges

On a skeleton, this module defines an elementary object for second moments of fringe
totals (the fringe decomposition of `PricedGrammars.DerivationLaw.BranchingProcess.Fringe`)
and proves three per-derivation identities. The derivation size is the accumulated constant charge
`1`; the nonnegative function in place of the charge paying one unit at every expansion of a fixed
rule and zero elsewhere accumulates to the visit count; and a rule-indexed nonnegative function in
place of the charge accumulates the total census. These identities put the derivation
size and the visit counts inside the node-additive second-moment machinery.

## Main definitions

* `VisitCountReward.visitStat` — the nonnegative function in place of the charge paying one unit
  at every expansion of a fixed rule and zero elsewhere; its accumulation is the visit count.

## Main results

* `VisitCountReward.derivSize_eq_derivAccum_const_one` — the size of a complete derivation is the
  accumulated constant-`1` charge: one unit per expansion.
* `VisitCountReward.derivVisits_eq_derivAccum`,
  `VisitCountReward.derivAccum_const_eq_derivTotalCensus` — visit counts
  are accumulated charges, and a rule-indexed nonnegative function in place of the charge
  accumulates the total census.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type; a derivation is a finite tree of
  productions from a rule. No law enters: every result holds derivation by derivation.
* **Statistics in `ℝ≥0∞`.** Nonnegative functions in place of the charge
  (any `ℝ≥0∞`-valued function of the production, zero allowed) and per-tree statistics
  (`derivVisits`, `derivAccum`) take values in `ℝ≥0∞` and are stated per derivation.
* The visit-count identities are stated at every rule.

## Scope

* The results are deterministic identities on derivations. No moment is defined or computed here: no
  cross moment, nested moment, covariance system or Neumann solution of fringe totals is stated.
  The influence functions, their centring, the covariance matrix `Ω^{EE}`, its symmetry and
  positive semidefiniteness, its identification with the fringe second moments and any central
  limit theorem are not defined or proved here.

## Tags

branching process, visit count, accumulated charge, census, fringe total, derivation size
-/

@[expose] public section
section OffspringSums

open scoped ENNReal Matrix
open PricedGrammars

namespace PricedGrammars

namespace VisitCountReward

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The derivation size as an accumulated charge -/

/-- The derivation size is the accumulated constant-`1` charge: one unit per
expansion. -/
theorem derivSize_eq_derivAccum_const_one {R : V} (w : G.Derivation R) :
    derivSize G w = derivAccum (fun _ _ => (1 : ℝ≥0∞)) w := by
  induction w with
  | @node R' p ch ih =>
      rw [derivSize, derivTotalCensus,
        tsum_eq_zero_add' ENNReal.summable]
      have h0 : (∑ S : V,
          ((derivCensus (.node p ch : G.Derivation R') 0 S : ℕ) : ℝ≥0∞)
            * 1) = 1 := by
        rw [derivCensus_zero]
        have hterm : ∀ S : V, ((single R' S : ℕ) : ℝ≥0∞) * 1
            = if S = R' then 1 else 0 := by
          intro S
          rw [single]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun S _ => hterm S,
          Finset.sum_ite_eq' Finset.univ R' (fun S => (1 : ℝ≥0∞)),
          if_pos (Finset.mem_univ R')]
      have hsucc : ∀ k : ℕ, (∑ S : V,
          ((derivCensus (.node p ch : G.Derivation R') (k + 1) S : ℕ) : ℝ≥0∞)
            * 1)
          = ∑ c : Σ U : V, Fin (G.mult R' p U),
              ∑ S : V, ((derivCensus (ch c.1 c.2) k S : ℕ) : ℝ≥0∞)
                * 1 := by
        intro k
        rw [Finset.sum_congr rfl fun S _ => by
          rw [derivCensus_node_succ_cast p ch k S, Finset.sum_mul]]
        exact Finset.sum_comm
      rw [h0, tsum_congr hsucc, tsum_finsetSum]
      have hnode : derivAccum (fun _ _ => (1 : ℝ≥0∞))
          (.node p ch : G.Derivation R')
          = 1 + ∑ c : Σ U : V, Fin (G.mult R' p U),
              derivAccum (fun _ _ => (1 : ℝ≥0∞)) (ch c.1 c.2) := rfl
      rw [hnode]
      congr 1
      exact Finset.sum_congr rfl fun c _ => ih c.1 c.2

end VisitCountReward

end PricedGrammars

end OffspringSums

section VisitRewards

open scoped ENNReal Matrix
open PricedGrammars MeasureTheory

namespace PricedGrammars

namespace VisitCountReward

open VisitCountReward
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Visit counts as accumulated charges

`derivAccum` collects a per-production nonnegative function in place of the charge at every
*expanding* node, so such a function that depends only on the rule accumulates the rule census
in full. This is the bridge that puts the visit counts — the denominators
of the estimator — inside the node-additive second-moment machinery. -/

/-- The nonnegative function in place of the charge that pays one unit at every expansion of `T`
and nothing elsewhere. Its accumulation is the visit count of `T`. -/
noncomputable def visitStat (T : V) : ∀ U : V, G.Production U → ℝ≥0∞ :=
  fun U _ => if U = T then 1 else 0

/-- **A rule-indexed nonnegative function in place of the charge accumulates the total census.**
Here `y` is that function of the rule; at `y ≡ 1` the accumulation is the derivation size
(`derivSize_eq_derivAccum_const_one`). -/
theorem derivAccum_const_eq_derivTotalCensus (y : V → ℝ≥0∞) {R : V}
    (w : G.Derivation R) :
    derivAccum (fun U _ => y U) w
      = derivTotalCensus G w y := by
  induction w with
  | @node R' p ch ih =>
      rw [derivTotalCensus, tsum_eq_zero_add' ENNReal.summable]
      have h0 : (∑ S : V,
          ((derivCensus (.node p ch : G.Derivation R') 0 S : ℕ) : ℝ≥0∞)
            * y S) = y R' := by
        rw [derivCensus_zero]
        have hterm : ∀ S : V, ((single R' S : ℕ) : ℝ≥0∞) * y S
            = if S = R' then y S else 0 := by
          intro S
          rw [single]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun S _ => hterm S,
          Finset.sum_ite_eq' Finset.univ R' (fun S => y S),
          if_pos (Finset.mem_univ R')]
      have hsucc : ∀ k : ℕ, (∑ S : V,
          ((derivCensus (.node p ch : G.Derivation R') (k + 1) S : ℕ) : ℝ≥0∞)
            * y S)
          = ∑ c : Σ U : V, Fin (G.mult R' p U),
              ∑ S : V, ((derivCensus (ch c.1 c.2) k S : ℕ) : ℝ≥0∞)
                * y S := by
        intro k
        rw [Finset.sum_congr rfl fun S _ => by
          rw [derivCensus_node_succ_cast p ch k S, Finset.sum_mul]]
        exact Finset.sum_comm
      rw [h0, tsum_congr hsucc, tsum_finsetSum]
      have hnode : derivAccum (fun U _ => y U)
          (.node p ch : G.Derivation R')
          = y R' + ∑ c : Σ U : V, Fin (G.mult R' p U),
              derivAccum (fun U _ => y U) (ch c.1 c.2) := rfl
      rw [hnode]
      congr 1
      exact Finset.sum_congr rfl fun c _ => ih c.1 c.2

/-- **The visit count is an accumulated charge** at every rule. -/
theorem derivVisits_eq_derivAccum {T : V} {R : V}
    (w : G.Derivation R) :
    derivVisits G w T = derivAccum (visitStat T) w := by
  change derivVisits G w T = derivAccum (fun U _ => if U = T then 1 else 0) w
  rw [derivAccum_const_eq_derivTotalCensus (fun U => if U = T then 1 else 0) w,
    derivVisits]
  congr 1
  funext U
  by_cases hU : U = T
  · subst hU
    simp
  · simp [hU]

end VisitCountReward

end PricedGrammars

end VisitRewards
