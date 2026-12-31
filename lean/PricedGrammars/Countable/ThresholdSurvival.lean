/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates

/-!
# Finishing and the threshold rate: Maillard–Tough's survival theorem on a countable skeleton

The tree system of a row function is the generating map of the marked offspring rows whose marks
are the productions and whose children are the reference multisets, and its mean matrix is theirs
(`CountableSkeleton.generatingMap_eq_markGenFun`, `CountableSkeleton.meanMatrix_eq_markMeanMatrix`,
both definitional). Through this identification the survival theorem of
`MultitypeGaltonWatson.one_le_boundedCollatzWielandt_of_lfp_lt_one` and
`MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt` reads on every
countable skeleton: for a law, survival from a rule forces the threshold rate `ρ_1c` (the bounded
Collatz–Wielandt number of the mean matrix) at that rule up to one; with boundedly many references
per production a threshold rate above one forces survival; so with boundedly many references per
production the mean matrix decides finishing from a rule wherever `ρ_1c ≠ 1` there. Applied to the
killed region at a set `V₀` of rules (same rows, every reference into `V₀` cut), the same reads
whether the unfinished mass at `V₀` vanishes.

## Main results

* `CountableSkeleton.one_le_boundedCollatzWielandt_of_extinctionVector_lt_one` — every law, no
  further hypothesis: `q(R) < 1 ⇒ ρ_1c(R) ≥ 1`.
* `CountableSkeleton.extinctionVector_lt_one_of_one_lt_boundedCollatzWielandt` — at most `bd`
  references per production: `ρ_1c(R) > 1 ⇒ q(R) < 1`.
* `CountableSkeleton.extinctionVector_lt_one_iff_one_lt_boundedCollatzWielandt` — at most `bd`
  references per production, `ρ_1c(R) ≠ 1`: `q(R) < 1 ⇔ ρ_1c(R) > 1`.
* `CountableSkeleton.extinctionVector_eq_one_iff_of_meanMatrix_eq` — two laws with boundedly many
  references per production and one mean matrix finish from the same rules among those with `ρ_1c ≠
  1`.
* `CountableSkeleton.exists_extinctionVector_le_one_sub_smul`,
  `CountableSkeleton.exists_extinctionVector_le_one_sub_smul_of_hasBoundedRefCountSecondMoment` —
  `q ≤ 1 − δu` for some `δ > 0`, for a bounded `u` with `ρ u ≤ M_Q u`, `ρ > 1`, under boundedly many
  references per production, or under a bounded second moment of the number of references with `u`
  bounded below by a positive constant.
* `CountableSkeleton.extinctionVector_lt_one_of_boundedPerronVector` — a bounded Perron vector with
  eigenvalue `ρ_pf > 1` and boundedly many references per production or a bounded second moment of
  the number of references: `q < 1` at every rule.
* `CountableSkeleton.one_le_boundedCollatzWielandt_killedRegion_of_unfinishedMass_ne_zero`,
  `CountableSkeleton.unfinishedMass_ne_zero_of_one_lt_boundedCollatzWielandt_killedRegion`,
  `CountableSkeleton.unfinishedMass_eq_zero_iff_boundedCollatzWielandt_killedRegion_lt_one` —
  the same three statements for the unfinished mass at `V₀` and the killed region's mean matrix
  (at most `bd` references per production for the last two).

## Modeling decisions

* "Survival from `R` with positive probability" is `extinctionVector Q.rows R < 1` and "finishes
  from `R`" is `extinctionVector Q.rows R = 1`: the finishing probabilities are the least solution
  of the tree system, and no law on infinite derivations is used.
* The threshold rate is read per rule (`CountableSkeleton.boundedCollatzWielandt` at `R`); no
  statement here needs it to be one number over the rules.
* The killed region's mean matrix is `(G.killedRegion V₀).meanMatrix Q.rows`, which is the taboo
  kernel of the mean matrix at `V₀` (`CountableSkeleton.meanMatrix_killedRegion`); the unfinished
  mass is `1 − rm_{V₀}` with `rm_{V₀}` the killed region's finishing probabilities.
* Boundedly many references per production on the killed region follow from boundedly many
  references per production on the skeleton (`CountableSkeleton.RefsBoundedBy.killedRegion`).

## Scope

* At `ρ_1c(R) = 1` a law may finish or not, and one that does not need not have one-child
  probabilities near one (`PricedGrammars.Witness.CountableOneChildProbabilityWitness`); the
  witnesses that the mean matrix does not decide finishing there, and that without boundedly many
  references per production `ρ_1c > 1` does not force survival, are not in this module
  (`PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness`,
  `PricedGrammars.Witness.CountableUnboundedRefsWitness`).
* The lower bound `ρ_1c ≥ 1` is stated for laws; the survival direction is stated for laws, though
  its classical form holds for rows of mass at most one.
* No rule-independence of `ρ_1c` and no statement about the start rule of a whole derivation is
  made.

## References

* P. Maillard, O. Tough, arXiv:2505.12127 (2025), Thm 2.4 (1), (3).

## Tags

countable skeleton, finishing, survival, threshold rate, boundedly many references per production,
killed region, unfinished mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The tree system as a generating map of marked offspring rows -/

/-- The tree system of a row function is the generating map of the marked offspring rows whose
marks are the productions and whose children are the reference multisets. -/
theorem generatingMap_eq_markGenFun (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.generatingMap Q = MultitypeGaltonWatson.markGenFun Q G.mult := rfl

/-- The mean matrix of a row function is the mean matrix of its marked offspring rows. -/
theorem meanMatrix_eq_markMeanMatrix (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.meanMatrix Q = MultitypeGaltonWatson.markMeanKernel Q G.mult := rfl

/-- Boundedly many references per production stay bounded on the killed region: cutting references
shrinks every reference multiset. -/
theorem RefsBoundedBy.killedRegion {bd : ℕ} (h : G.RefsBoundedBy bd) (V₀ : Set V) :
    (G.killedRegion V₀).RefsBoundedBy bd := by
  intro R p
  refine le_trans ?_ (h R p)
  simp only [refCount, Finsupp.degree_apply]
  classical
  rw [Finsupp.support_filter]
  refine (Finset.sum_le_sum fun S hS => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  simp [(Finset.mem_filter.mp hS).2]

/-! ### Survival and the bounded Collatz–Wielandt number -/

/-- **Survival from `R` forces `ρ_1c(R) ≥ 1`**, for every law and with no further hypothesis: if
the finishing probabilities are below one at `R`, the bounded Collatz–Wielandt number of the mean
matrix at `R` is at least one (Maillard–Tough, Thm 2.4(1)). -/
theorem one_le_boundedCollatzWielandt_of_extinctionVector_lt_one (Q : G.ProperLaw) {R : V}
    (h : G.extinctionVector Q.rows R < 1) : 1 ≤ G.boundedCollatzWielandt Q.rows R :=
  MultitypeGaltonWatson.one_le_boundedCollatzWielandt_of_lfp_lt_one Q.tsum_rows h

/-- **With boundedly many references per production, `ρ_1c(R) > 1` forces survival from `R`**: for a
law on a skeleton with at most `bd` references per production, if the bounded Collatz–Wielandt
number of the mean matrix at `R` exceeds one, the finishing probabilities are below one at `R`
(Maillard–Tough, Thm 2.4(3)). -/
theorem extinctionVector_lt_one_of_one_lt_boundedCollatzWielandt {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) {R : V}
    (h : 1 < G.boundedCollatzWielandt Q.rows R) : G.extinctionVector Q.rows R < 1 :=
  MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt hbd
    (fun R => (Q.tsum_rows R).le) h

/-- **With boundedly many references per production the mean matrix decides survival off `ρ_1c =
1`**: for a law on a skeleton with at most `bd` references per production, at a rule `R` where the
bounded Collatz–Wielandt number of the mean matrix is not one, the finishing probabilities are below
one at `R` exactly when that number exceeds one. -/
theorem extinctionVector_lt_one_iff_one_lt_boundedCollatzWielandt {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) {R : V}
    (h : G.boundedCollatzWielandt Q.rows R ≠ 1) :
    G.extinctionVector Q.rows R < 1 ↔ 1 < G.boundedCollatzWielandt Q.rows R :=
  MultitypeGaltonWatson.lfp_markGenFun_lt_one_iff_one_lt_boundedCollatzWielandt hbd Q.tsum_rows h

/-- **Off `ρ_1c = 1` finishing is a function of the mean matrix**: two laws, on skeletons over the
same rules with at most `bd` and `bd'` references per production, with the same mean matrix. At a
rule where the bounded Collatz–Wielandt number of that kernel is not one, one law finishes from `R`
exactly when the other does. -/
theorem extinctionVector_eq_one_iff_of_meanMatrix_eq {G' : CountableSkeleton V} {bd bd' : ℕ}
    (hbd : G.RefsBoundedBy bd) (hbd' : G'.RefsBoundedBy bd') (Q : G.ProperLaw)
    (Q' : G'.ProperLaw) (hM : G.meanMatrix Q.rows = G'.meanMatrix Q'.rows) {R : V}
    (h : G.boundedCollatzWielandt Q.rows R ≠ 1) :
    G.extinctionVector Q.rows R = 1 ↔ G'.extinctionVector Q'.rows R = 1 := by
  have h' : G'.boundedCollatzWielandt Q'.rows R ≠ 1 := by
    rwa [boundedCollatzWielandt_eq, ← hM, ← boundedCollatzWielandt_eq]
  have e1 := extinctionVector_lt_one_iff_one_lt_boundedCollatzWielandt hbd Q h
  have e2 := extinctionVector_lt_one_iff_one_lt_boundedCollatzWielandt hbd' Q' h'
  rw [boundedCollatzWielandt_eq, hM, ← boundedCollatzWielandt_eq] at e1
  constructor <;> intro hq <;> by_contra hne
  · exact (e1.mpr (e2.mp (lt_of_le_of_ne (extinctionVector_le_one Q' R) hne))).ne hq
  · exact (e2.mpr (e1.mp (lt_of_le_of_ne (extinctionVector_le_one Q R) hne))).ne hq

/-- **A bounded Perron vector above one forces survival from every rule** (T1 and T2 suffice): for
a law whose mean matrix has a bounded Perron vector with eigenvalue `ρ_pf > 1`, and with boundedly
many references per production or a bounded second moment of the number of references, the finishing
probabilities are below one at every rule. -/
theorem extinctionVector_lt_one_of_boundedPerronVector (Q : G.ProperLaw)
    (v : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < v.radius)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) (R : V) :
    G.extinctionVector Q.rows R < 1 :=
  MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_boundedPerronVector
    (fun R => (Q.tsum_rows R).le) v h1 hT2 R

/-- **The quantitative survival bound under boundedly many references per production**: for a law on
a skeleton with at most `bd` references per production, and a bounded `u` with `ρ u ≤ M_Q u` for
some `ρ > 1`, the finishing probabilities are at most `1 − δu` for some `δ > 0`. -/
theorem exists_extinctionVector_le_one_sub_smul {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) {u : V → ℝ≥0∞} (hu : ⨆ S, u S ≠ ⊤) {ρ : ℝ≥0∞} (hρ : 1 < ρ)
    (hMu : ρ • u ≤ G.meanMatrix Q.rows • u) :
    ∃ δ : ℝ≥0, 0 < δ ∧ G.extinctionVector Q.rows ≤ 1 - (δ : ℝ≥0∞) • u := by
  obtain ⟨δ, hδ, -, hsup⟩ := MultitypeGaltonWatson.exists_markGenFun_one_sub_smul_le hbd
    (fun R => (Q.tsum_rows R).le) hu hρ hMu
  exact ⟨δ, hδ, extinctionVector_le_of_generatingMap_le hsup⟩

/-- **The quantitative survival bound under a bounded second moment**: for a law with a bounded
second moment of the number of references, and `u` bounded above and below by positive constants
with `ρ u ≤ M_Q u` for some `ρ > 1`, the finishing probabilities are at most `1 − δu` for some `δ >
0`. -/
theorem exists_extinctionVector_le_one_sub_smul_of_hasBoundedRefCountSecondMoment (Q : G.ProperLaw)
    (hB : G.HasBoundedRefCountSecondMoment Q.rows) {u : V → ℝ≥0∞} (hu : ⨆ S, u S ≠ ⊤)
    (hlow : ∃ a : ℝ≥0, 0 < a ∧ ∀ S, (a : ℝ≥0∞) ≤ u S) {ρ : ℝ≥0∞} (hρ : 1 < ρ)
    (hMu : ρ • u ≤ G.meanMatrix Q.rows • u) :
    ∃ δ : ℝ≥0, 0 < δ ∧ G.extinctionVector Q.rows ≤ 1 - (δ : ℝ≥0∞) • u := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨δ, hδ, -, hsup⟩ := MultitypeGaltonWatson.exists_markGenFun_one_sub_smul_le_of_secondMoment
    (fun R => (Q.tsum_rows R).le) hB hu hlow hρ hMu
  exact ⟨δ, hδ, extinctionVector_le_of_generatingMap_le hsup⟩

/-! ### The unfinished mass at a core rule set and the killed region's means -/

/-- **Unfinished mass forces the killed region's `ρ_1c` up to one**, for every law and every set
`V₀` of rules: if the unfinished mass at `V₀` is positive at `R`, the bounded Collatz–Wielandt
number of the killed region's mean matrix at `R` is at least one. -/
theorem one_le_boundedCollatzWielandt_killedRegion_of_unfinishedMass_ne_zero (Q : G.ProperLaw)
    (V₀ : Set V) {R : V} (h : G.unfinishedMass Q.rows V₀ R ≠ 0) :
    1 ≤ (G.killedRegion V₀).boundedCollatzWielandt Q.rows R := by
  refine one_le_boundedCollatzWielandt_of_extinctionVector_lt_one (Q.toKilledRegion V₀) ?_
  rw [ProperLaw.toKilledRegion_rows, ← rowMass_eq_extinctionVector]
  exact lt_of_not_ge fun hle => h (tsub_eq_zero_of_le hle)

/-- **With boundedly many references per production, the killed region's `ρ_1c` above one forces
unfinished mass**: for a law on a skeleton with at most `bd` references per production and every set
`V₀` of rules, if the bounded Collatz–Wielandt number of the killed region's mean matrix at `R`
exceeds one, the unfinished mass at `V₀` is positive at `R`. -/
theorem unfinishedMass_ne_zero_of_one_lt_boundedCollatzWielandt_killedRegion {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) (V₀ : Set V) {R : V}
    (h : 1 < (G.killedRegion V₀).boundedCollatzWielandt Q.rows R) :
    G.unfinishedMass Q.rows V₀ R ≠ 0 := by
  have hlt := extinctionVector_lt_one_of_one_lt_boundedCollatzWielandt (hbd.killedRegion V₀)
    (Q.toKilledRegion V₀) h
  rw [ProperLaw.toKilledRegion_rows, ← rowMass_eq_extinctionVector] at hlt
  exact (tsub_pos_of_lt hlt).ne'

/-- **With boundedly many references per production, whether the unfinished mass vanishes is read
off the killed region's means away from `ρ_1c = 1`**: for a law on a skeleton with at most `bd`
references per production, every set `V₀` of rules and a rule `R` where the bounded Collatz–Wielandt
number of the killed region's mean matrix is not one, the unfinished mass at `V₀` vanishes at `R`
exactly when that number is below one. -/
theorem unfinishedMass_eq_zero_iff_boundedCollatzWielandt_killedRegion_lt_one {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) (V₀ : Set V) {R : V}
    (h : (G.killedRegion V₀).boundedCollatzWielandt Q.rows R ≠ 1) :
    G.unfinishedMass Q.rows V₀ R = 0 ↔ (G.killedRegion V₀).boundedCollatzWielandt Q.rows R < 1 := by
  constructor
  · intro h0
    refine lt_of_le_of_ne (not_lt.mp fun h1 => ?_) h
    exact unfinishedMass_ne_zero_of_one_lt_boundedCollatzWielandt_killedRegion hbd Q V₀ h1 h0
  · intro hlt
    by_contra h0
    exact (one_le_boundedCollatzWielandt_killedRegion_of_unfinishedMass_ne_zero Q V₀ h0).not_gt hlt

end CountableSkeleton

end PricedGrammars
