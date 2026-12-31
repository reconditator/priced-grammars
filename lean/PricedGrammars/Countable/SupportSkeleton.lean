/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalIrreducible
import PricedGrammars.Countable.OpenBlockMoments

/-!
# The support of a law, and local rate at most one where every rule can finish

The support skeleton of a proper law `Q` keeps, at every rule, only the productions `Q` charges; the
restricted law is strictly positive on it. Its tree system, finishing probabilities, avoidance
probabilities, local extinction probabilities, mean matrix and rates are those of `Q`, and the
open-block bit is the same (`CountableSkeleton.hasOpenBlock_iff_of_generatingMap_eq`). Where every
rule can finish (`q > 0`) the support skeleton is productive. Hence the theorems at local rate at
most one proved for strictly positive laws with irreducible mean matrix on productive skeletons hold
where every rule can finish, without strict positivity or productivity: every finite set of rules is
visited at finitely many depths almost surely, the law finishes iff it has no open block at a core
rule set, and the cells 3 | 4 and 5 | 6 are told apart by the open-block bit.

## Main definitions

* `CountableSkeleton.ProperLaw.supportSkeleton` — the skeleton of the productions `Q` charges.
* `CountableSkeleton.ProperLaw.supportLaw` — `Q` restricted to it.

## Main results

* `CountableSkeleton.ProperLaw.generatingMap_supportLaw`, `meanMatrix_supportLaw`,
  `isPositiveLaw_supportLaw` — same tree system, same mean matrix, strictly positive.
* `CountableSkeleton.localExtinctionProb_eq_one_of_forall_extinctionVector_pos` — `q > 0`,
  `M_Q` irreducible, `ρ_loc(o) ≤ 1`, `A` finite: `q(R, A) = 1` at every rule.
* `CountableSkeleton.productionArrayLaw_locallyExtinct_eq_one_of_forall_extinctionVector_pos` — the
  same as an event of the tree law.
* `CountableSkeleton.isFinishing_iff_not_hasOpenBlock_of_forall_extinctionVector_pos` — where
  `q > 0`, `M_Q` is irreducible and `ρ_loc(o) ≤ 1`, the law finishes iff it has no open block at a
  core rule set.
* `CountableSkeleton.isCell_iff_hasOpenBlock_of_forall_extinctionVector_pos` — under the same three
  hypotheses, cells 3 | 4 and 5 | 6 by the open-block bit.

## Modeling decisions

* The productions of `supportSkeleton` at `R` are the support of the row `Q(·|R)`, with the
  reference multisets of `G`; the restricted rows are a law because `Q` vanishes off its support.

## Scope

* `M_Q` irreducible and `ρ_loc(o) ≤ 1` at one rule, as in the strictly positive theorems; at local
  rate above one see `CountableSkeleton.isCell7n_iff_hasOpenBlock`.

## Tags

countable skeleton, support, every rule can finish, local extinction, open block, cells
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace ProperLaw

/-- **The support skeleton of a law**: at every rule only the productions the law charges, with
their reference multisets in `G`. -/
def supportSkeleton (Q : G.ProperLaw) : CountableSkeleton V where
  Production R := (Q.productionLaw R).support
  countable R := by
    have := G.countable R
    infer_instance
  nonempty R := (Q.productionLaw R).support_nonempty.to_subtype
  mult R p := G.mult R p.1

/-- **The law restricted to its support**, a law on `supportSkeleton Q`. -/
def supportLaw (Q : G.ProperLaw) : Q.supportSkeleton.ProperLaw where
  productionLaw R := ⟨fun p => Q.productionLaw R p.1,
    hasSum_subtype_support.2 (Q.productionLaw R).hasSum_coe_one⟩

variable (Q : G.ProperLaw)

theorem supportLaw_rows (R : V) (p : Q.supportSkeleton.Production R) :
    Q.supportLaw.rows R p = Q.rows R p.1 := by
  rw [rows_apply, rows_apply]; rfl

/-- The law restricted to its support is strictly positive. -/
theorem isPositiveLaw_supportLaw : IsPositiveLaw Q.supportLaw := fun _ p =>
  pos_iff_ne_zero.2 p.2

theorem tsum_supportSkeleton {R : V} (f : G.Production R → ℝ≥0∞)
    (hf : ∀ p, Q.rows R p = 0 → f p = 0) :
    ∑' p : Q.supportSkeleton.Production R, f p.1 = ∑' p, f p :=
  tsum_subtype_eq_of_support_subset fun p hp => by
    by_contra h
    exact hp (hf p (by rw [rows_apply]; exact PMF.apply_eq_zero_iff _ _ |>.2 h))

/-- **A law `Q` restricted to its support has the tree system of `Q`.** -/
theorem generatingMap_supportLaw :
    Q.supportSkeleton.generatingMap Q.supportLaw.rows = G.generatingMap Q.rows := by
  ext s R
  change ∑' p, _ = ∑' p, _
  simp_rw [supportLaw_rows]
  exact tsum_supportSkeleton Q (fun p => Q.rows R p * (G.mult R p).prod fun S k => s S ^ k)
    fun p hp => by rw [hp, zero_mul]

/-- **A law `Q` restricted to its support has the mean matrix of `Q`.** -/
theorem meanMatrix_supportLaw :
    Q.supportSkeleton.meanMatrix Q.supportLaw.rows = G.meanMatrix Q.rows := by
  ext R S
  rw [meanMatrix_apply, meanMatrix_apply]
  simp_rw [supportLaw_rows]
  exact tsum_supportSkeleton Q (fun p => Q.rows R p * (G.mult R p S : ℝ≥0∞))
    fun p hp => by rw [hp, zero_mul]

theorem extinctionVector_supportLaw :
    Q.supportSkeleton.extinctionVector Q.supportLaw.rows = G.extinctionVector Q.rows := by
  unfold extinctionVector; rw [generatingMap_supportLaw]

theorem localExtinctionProb_supportLaw (A : Set V) :
    Q.supportSkeleton.localExtinctionProb Q.supportLaw.rows A =
      G.localExtinctionProb Q.rows A := by
  have h1 : Q.supportSkeleton.avoidanceMap Q.supportLaw.rows A = G.avoidanceMap Q.rows A := by
    ext s R; simp only [avoidanceMap, OrderHom.coe_mk, generatingMap_supportLaw]; rfl
  funext R
  simp only [localExtinctionProb, avoidanceVector, h1, generatingMap_supportLaw]

/-- Where every rule can finish, the support skeleton is productive. -/
theorem productive_supportSkeleton (hq : ∀ R, 0 < G.extinctionVector Q.rows R) :
    Q.supportSkeleton.Productive :=
  productive_of_forall_extinctionVector_ne_zero fun R => by
    rw [extinctionVector_supportLaw]; exact (hq R).ne'

end ProperLaw

/-- **Local rate at most one, every rule can finish: every finite set is visited finitely often.**
Where every rule can finish, `M_Q` is irreducible and `ρ_loc(o) ≤ 1` at one rule, the probability
of visiting a finite set `A` at finitely many depths is one from every rule. -/
theorem localExtinctionProb_eq_one_of_forall_extinctionVector_pos {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {o : V} (ho : G.localRate Q.rows o ≤ 1) {A : Set V} (hA : A.Finite) (R : V) :
    G.localExtinctionProb Q.rows A R = 1 := by
  rw [← Q.localExtinctionProb_supportLaw]
  exact localExtinctionProb_eq_one_of_finite (Q.productive_supportSkeleton hq)
    Q.isPositiveLaw_supportLaw (by rw [Q.meanMatrix_supportLaw]; exact hirr)
    (o := o) (by unfold localRate; rw [Q.meanMatrix_supportLaw]; exact ho) hA R

/-- **The same as an event of the tree law**: almost surely a finite set is visited at finitely many
depths. Here `G.meanMatrix Q.rows` is irreducible, every rule finishes with positive probability
under `Q`, and the local rate at `o` is at most one. -/
theorem productionArrayLaw_locallyExtinct_eq_one_of_forall_extinctionVector_pos [Countable V]
    {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (ho : G.localRate Q.rows o ≤ 1)
    {A : Set V} (hA : A.Finite) (R : V) :
    Q.productionArrayLaw (MarkedGaltonWatson.LocallyExtinct G.mult A R) = 1 :=
  (productionArrayLaw_locallyExtinct Q A R).trans
    (localExtinctionProb_eq_one_of_forall_extinctionVector_pos hq hirr ho hA R)

/-- **Local rate at most one, every rule can finish: finishing is the absence of an open block.**
Here `G.meanMatrix Q.rows` is irreducible and `V₀` is a finite nonempty set of rules. -/
theorem isFinishing_iff_not_hasOpenBlock_of_forall_extinctionVector_pos {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {o : V} (ho : G.localRate Q.rows o ≤ 1) {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) :
    G.IsFinishing Q.rows ↔ ¬G.HasOpenBlock Q.rows V₀ := by
  have h := isFinishing_iff_not_hasOpenBlock (Q.productive_supportSkeleton hq)
    Q.isPositiveLaw_supportLaw (by rw [Q.meanMatrix_supportLaw]; exact hirr)
    (o := o) (by unfold localRate; rw [Q.meanMatrix_supportLaw]; exact ho) hV₀
  rwa [IsFinishing, Q.extinctionVector_supportLaw,
    hasOpenBlock_iff_of_generatingMap_eq Q.generatingMap_supportLaw] at h

/-- **Local rate at most one, every rule can finish: the cells by the open-block bit.** Where every
rule can finish, `M_Q` is irreducible and `ρ_loc(o) ≤ 1`, at a core rule set: where the global rate
is one and attained at no rule, cell 3 iff no open block; where it is one, cell 4 iff an open block;
where it is above one, cell 5 iff no open block and cell 6 iff an open block. -/
theorem isCell_iff_hasOpenBlock_of_forall_extinctionVector_pos {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {o : V} (ho : G.localRate Q.rows o ≤ 1) {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) :
    ((∀ R, G.globalRate Q.rows R = 1 ∧ ¬G.IsGlobalRateAttained Q.rows R) →
        (G.IsCell3 Q.rows ↔ ¬G.HasOpenBlock Q.rows V₀)) ∧
      ((∀ R, G.globalRate Q.rows R = 1) → (G.IsCell4 Q.rows ↔ G.HasOpenBlock Q.rows V₀)) ∧
      ((∀ R, 1 < G.globalRate Q.rows R) → (G.IsCell5 Q.rows ↔ ¬G.HasOpenBlock Q.rows V₀)) ∧
      ((∀ R, 1 < G.globalRate Q.rows R) → (G.IsCell6 Q.rows ↔ G.HasOpenBlock Q.rows V₀)) := by
  have hfin := isFinishing_iff_not_hasOpenBlock_of_forall_extinctionVector_pos hq hirr ho hV₀
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [IsCell3, hfin]; exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rw [IsCell4, hfin, not_not]; exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rw [IsCell5, hfin]; exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · rw [IsCell6, hfin, not_not]
    refine ⟨fun h' => h'.2.1, fun h' => ⟨h, h', fun R => ?_⟩⟩
    rw [localRate, hirr.convergenceNorm_eq R o]; exact ho

end CountableSkeleton

end PricedGrammars
