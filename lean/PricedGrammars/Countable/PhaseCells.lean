/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.CollatzWielandtBracket
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.PotentialGrowthRate
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalIrreducible
import PricedGrammars.Countable.ThresholdSurvival

/-!
# The cells: implications between the classes, the partition, and the joint readings

For a proper law on a countable skeleton the eight cells (`CountableSkeleton.IsCell1`, …,
`CountableSkeleton.IsCell7n`) are read from the global rate `ρ_glob` with its attainment, the local
rate `ρ_loc` and finishing. This module proves the implications between these readings (finite
expected size, finishing, the threshold rate `ρ_1c`), that the cells partition the strictly
positive laws with irreducible mean matrix, that they are a joint reading of finishing and the two
thresholds, that the thresholds alone read five classes, and how the cells read at one core rule
`o` through the first-return mass, the unfinished mass at `{o}`, the block growth rate and the
block series.

## Main results

* `CountableSkeleton.expectedSize_ne_top_iff_globalRate` — finitely many productions at every rule:
  finite expected size at `R` iff `ρ_glob(R) < 1` or `ρ_glob(R) = 1` attained.
* `CountableSkeleton.localRate_le_boundedCollatzWielandt_le_globalRate` — every row function:
  `ρ_loc ≤ ρ_1c ≤ ρ_glob` at every rule.
* `CountableSkeleton.one_le_boundedCollatzWielandt_of_not_isFinishing`,
  `CountableSkeleton.one_le_globalRate_of_not_isFinishing` — irreducible mean matrix: a law that
  does not finish has `ρ_1c ≥ 1` and `ρ_glob ≥ 1` at every rule.
* `CountableSkeleton.not_isFinishing_of_one_lt_boundedCollatzWielandt` (at most `bd` references per
  production), `CountableSkeleton.not_isFinishing_of_one_lt_localRate` (productive, strictly
  positive, irreducible) — `ρ_1c > 1`, resp. `ρ_loc > 1`, at a rule forces the law not to finish;
  `CountableSkeleton.IsPositiveLaw.not_isFinishing_of_one_lt_localRate` — the same for `ρ_loc` on
  any skeleton (strictly positive, irreducible; no productivity).
* `CountableSkeleton.boundedCollatzWielandt_eq_one_of_isCell4` — irreducible: `ρ_1c ≡ 1` in cell 4.
* `CountableSkeleton.boundedCollatzWielandt_eq_one_of_meanMatrix_eq`,
  `CountableSkeleton.boundedCollatzWielandt_eq_one_of_meanMatrix_eq_of_not_isFinishing` — a
  finishing law with at most `bd` references per production and a law with the same mean matrix that
  survives sit at `ρ_1c = 1` (per rule; at every rule when the kernel is irreducible).
* `CountableSkeleton.IsPositiveLaw.isCell_partition` — any skeleton with a rule, strictly
  positive, irreducible: the eight cells exhaust these laws and are pairwise disjoint.
* `CountableSkeleton.IsPositiveLaw.isCell_iff_finishing_and_rates` — the same hypotheses: each
  cell as a combination of finishing, `ρ_glob` with attainment and `ρ_loc`, and the empty
  combinations.
* `CountableSkeleton.IsPositiveLaw.isCell_iff_rates` — the same hypotheses: the thresholds read
  cell 1, cell 2, cells 3–4, cells 5–6 and cell 7.
* `CountableSkeleton.isCell_iff_coreRule` — productive, finitely many productions at every rule,
  strictly positive, irreducible: the seven formulas at a one-rule core rule set `{o}`.
* `CountableSkeleton.unfinishedMass_singleton_ne_zero_iff_hasOpenBlock` — productive, strictly
  positive, irreducible: at `ρ_loc ≤ 1` the unfinished mass at `{o}` is positive iff there is an
  open block at `{o'}`, for any `o`, `o'`.

## Modeling decisions

* The cells are the existing predicates: each rate condition is asked at every rule, finishing is
  `CountableSkeleton.IsFinishing`. Where the mean matrix is irreducible the rates and the
  attainment are the same at every rule (`CountableSkeleton.isCell_iff_of_isIrreducible`), so the
  statements read them at any one rule `R`.
* `ρ_1c` is `CountableSkeleton.boundedCollatzWielandt`, read per rule; no statement here needs it
  to be one number except through irreducibility.
* The partition carries `[Nonempty V]`: on an empty rule type every cell condition holds
  vacuously.
* The productive skeleton enters the cell readings only through "`ρ_loc > 1` forces the law not to
  finish"; on a skeleton that is not productive some rule has no finite derivation, so the law
  does not finish, and the general forms need no productivity. The productive-skeleton forms keep
  their hypothesis `hG` and are read from the general ones.

## Scope

* Nonemptiness of the cells is not stated here (it is carried by witness grammars elsewhere); the
  split of cell 7 into cell 7s and cell 7n is used only as a split, and nothing is claimed about
  which laws are in cell 7s.
* The general forms keep strict positivity and irreducibility; whether `ρ_loc > 1` forces the law
  not to finish without them is not addressed here.
* The cells read at one core rule (`CountableSkeleton.isCell_iff_coreRule`) need a productive
  skeleton: the one-rule loop
  (`CountableSkeleton.LocalExtinctionCertificateWitness.loop_cell3_coreRule_not_isCell3`) refutes
  them without it.
* The light-block sentence (only cell 1, cell 3 and cell 7 on a light-block law) is not stated
  here.

## Tags

countable skeleton, cells, finishing, global rate, local rate, threshold rate, core rule set,
open block
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Finishing at one rule, and the rates at every rule -/

/-- **At an irreducible mean matrix a strictly positive law finishes once it finishes from one
rule.** -/
theorem isFinishing_iff_extinctionVector_eq_one {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.IsFinishing Q.rows ↔ G.extinctionVector Q.rows o = 1 := by
  refine ⟨fun h => congrFun h o, fun h => funext fun T => ?_⟩
  obtain ⟨n, hn⟩ := hirr.exists_pow_apply_ne_zero o T
  exact extinctionVector_eq_one_of_reach hpos (reach_of_meanMatrix_pow_ne_zero _ hn) h

/-- A law that does not finish has a rule from which it survives. -/
theorem exists_extinctionVector_lt_one_of_not_isFinishing (Q : G.ProperLaw)
    (h : ¬ G.IsFinishing Q.rows) : ∃ R, G.extinctionVector Q.rows R < 1 := by
  by_contra hne
  simp only [not_exists, not_lt] at hne
  exact h (funext fun R => le_antisymm (extinctionVector_le_one Q R) (hne R))

/-! ### The implications between the classes -/

/-- **Finite expected size is a global rate below one, or one and attained**: on a skeleton
with finitely many productions at every rule, for a law and at every rule `R`, the expected size
from `R` is finite exactly when `ρ_glob(R) < 1`, or `ρ_glob(R) = 1` and the global rate is attained
at `R`. -/
theorem expectedSize_ne_top_iff_globalRate (hfr : G.HasFiniteProductions) (Q : G.ProperLaw) (R : V)
    :
    G.expectedSize Q.rows R ≠ ⊤ ↔
      G.globalRate Q.rows R < 1 ∨
        (G.globalRate Q.rows R = 1 ∧ G.IsGlobalRateAttained Q.rows R) :=
  NonnegKernel.potential_one_ne_top_iff_rowGrowthRate _ R
    fun n => pow_smul_one_ne_top_of_hasFiniteProductions hfr Q n R

/-- **The three rates in order**: for every row function and at every rule,
`ρ_loc(R) ≤ ρ_1c(R) ≤ ρ_glob(R)`. -/
theorem localRate_le_boundedCollatzWielandt_le_globalRate (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) :
    G.localRate Q R ≤ G.boundedCollatzWielandt Q R ∧
      G.boundedCollatzWielandt Q R ≤ G.globalRate Q R :=
  ⟨NonnegKernel.convergenceNorm_le_boundedCollatzWielandt _ R,
    (NonnegKernel.boundedCollatzWielandt_le_lowerRowGrowthRate _ R).trans
      (NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate _ R)⟩

/-- **A law that does not finish has `ρ_1c ≥ 1` at every rule** when its mean matrix is
irreducible. -/
theorem one_le_boundedCollatzWielandt_of_not_isFinishing (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (h : ¬ G.IsFinishing Q.rows) (R : V) :
    1 ≤ G.boundedCollatzWielandt Q.rows R := by
  obtain ⟨R₀, hR₀⟩ := exists_extinctionVector_lt_one_of_not_isFinishing Q h
  have h₀ := one_le_boundedCollatzWielandt_of_extinctionVector_lt_one Q hR₀
  rwa [boundedCollatzWielandt_eq, hirr.boundedCollatzWielandt_eq R₀ R,
    ← boundedCollatzWielandt_eq] at h₀

/-- **A law that does not finish has `ρ_glob ≥ 1` at every rule** when its mean matrix is
irreducible. -/
theorem one_le_globalRate_of_not_isFinishing (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (h : ¬ G.IsFinishing Q.rows) (R : V) :
    1 ≤ G.globalRate Q.rows R :=
  (one_le_boundedCollatzWielandt_of_not_isFinishing Q hirr h R).trans
    (localRate_le_boundedCollatzWielandt_le_globalRate Q.rows R).2

/-- **With boundedly many references per production, `ρ_1c > 1` at a rule forces the law not to
finish.** -/
theorem not_isFinishing_of_one_lt_boundedCollatzWielandt {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) {R : V} (h : 1 < G.boundedCollatzWielandt Q.rows R) :
    ¬ G.IsFinishing Q.rows := fun hfin =>
  (extinctionVector_lt_one_of_one_lt_boundedCollatzWielandt hbd Q h).ne (congrFun hfin R)

/-- **`ρ_loc > 1` at a rule forces the law not to finish**: on a productive skeleton, for a
strictly positive law with irreducible mean matrix. -/
theorem not_isFinishing_of_one_lt_localRate (hG : G.Productive) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (h : 1 < G.localRate Q.rows o) : ¬ G.IsFinishing Q.rows := fun hfin =>
  (extinctionVector_lt_one_of_one_lt_localRate hG hpos hirr h o).ne (congrFun hfin o)

/-- **`ρ_loc > 1` at a rule forces the law not to finish, on any skeleton**: for a strictly
positive law with irreducible mean matrix. -/
theorem IsPositiveLaw.not_isFinishing_of_one_lt_localRate {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (h : 1 < G.localRate Q.rows o) : ¬ G.IsFinishing Q.rows := by
  by_cases hG : G.Productive
  · exact CountableSkeleton.not_isFinishing_of_one_lt_localRate hG hpos hirr h
  · intro hfin
    obtain ⟨R, hR⟩ := not_forall.mp hG
    have hE : IsEmpty (G.Derivation R) := not_nonempty_iff.mp fun hn =>
      hR ((nonempty_derivation_iff G R).mp hn)
    have h1 : G.extinctionVector Q.rows R = 1 := congrFun hfin R
    rw [← tsum_derivMass, tsum_empty] at h1
    exact zero_ne_one h1

/-- **In cell 4, `ρ_1c = 1` at every rule** (irreducible mean matrix). -/
theorem boundedCollatzWielandt_eq_one_of_isCell4 (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (h : G.IsCell4 Q.rows) (R : V) :
    G.boundedCollatzWielandt Q.rows R = 1 :=
  le_antisymm ((localRate_le_boundedCollatzWielandt_le_globalRate Q.rows R).2.trans (h.1 R).le)
    (one_le_boundedCollatzWielandt_of_not_isFinishing Q hirr h.2 R)

/-! ### Splits that the mean matrix does not decide sit at `ρ_1c = 1` -/

/-- **A finishing law with boundedly many references per production and a law with the same mean
matrix sit at `ρ_1c = 1`** at every rule from which the second survives (the second law needs no
bound on its references). -/
theorem boundedCollatzWielandt_eq_one_of_meanMatrix_eq {G' : CountableSkeleton V} {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    (Q' : G'.ProperLaw) (hM : G.meanMatrix Q.rows = G'.meanMatrix Q'.rows)
    (hfin : G.IsFinishing Q.rows) {R : V} (hR : G'.extinctionVector Q'.rows R < 1) :
    G.boundedCollatzWielandt Q.rows R = 1 := by
  refine le_antisymm (not_lt.mp fun h => ?_) ?_
  · exact not_isFinishing_of_one_lt_boundedCollatzWielandt hbd Q h hfin
  · have h' := one_le_boundedCollatzWielandt_of_extinctionVector_lt_one Q' hR
    rwa [boundedCollatzWielandt_eq, ← hM, ← boundedCollatzWielandt_eq] at h'

/-- **A finishing law with boundedly many references per production and a law that does not finish,
with one irreducible mean matrix, sit at `ρ_1c = 1` at every rule**: so a pair with boundedly many
references per production splitting cell 3 | cell 4 or cell 5 | cell 6 has `ρ_1c ≡ 1` (only the
finishing law's number of references per production needs a bound). -/
theorem boundedCollatzWielandt_eq_one_of_meanMatrix_eq_of_not_isFinishing
    {G' : CountableSkeleton V} {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) (Q' : G'.ProperLaw)
    (hM : G.meanMatrix Q.rows = G'.meanMatrix Q'.rows)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (hfin : G.IsFinishing Q.rows)
    (hfin' : ¬ G'.IsFinishing Q'.rows) (R : V) : G.boundedCollatzWielandt Q.rows R = 1 := by
  obtain ⟨R₀, hR₀⟩ := exists_extinctionVector_lt_one_of_not_isFinishing Q' hfin'
  have h₀ := boundedCollatzWielandt_eq_one_of_meanMatrix_eq hbd Q Q' hM hfin hR₀
  rwa [boundedCollatzWielandt_eq, hirr.boundedCollatzWielandt_eq R₀ R,
    ← boundedCollatzWielandt_eq] at h₀

/-! ### The cells read at one rule -/

/-- **At an irreducible mean matrix every cell reads its rates at any one rule**: with `g`, `D`
and `l` the global rate, its attainment and the local rate at a rule `R`, cell 1 is `g < 1`, cell 2
is `g = 1 ∧ D`, cell 3 is `g = 1 ∧ ¬D ∧ Fin`, cell 4 is `g = 1 ∧ ¬Fin`, cell 5 is `1 < g ∧ Fin`,
cell 6 is `1 < g ∧ ¬Fin ∧ l ≤ 1` and cell 7 is `1 < l`. -/
theorem isCell_iff_of_isIrreducible {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) (R : V) :
    (G.IsCell1 Q ↔ G.globalRate Q R < 1) ∧
    (G.IsCell2 Q ↔ G.globalRate Q R = 1 ∧ G.IsGlobalRateAttained Q R) ∧
    (G.IsCell3 Q ↔ (G.globalRate Q R = 1 ∧ ¬ G.IsGlobalRateAttained Q R) ∧ G.IsFinishing Q) ∧
    (G.IsCell4 Q ↔ G.globalRate Q R = 1 ∧ ¬ G.IsFinishing Q) ∧
    (G.IsCell5 Q ↔ 1 < G.globalRate Q R ∧ G.IsFinishing Q) ∧
    (G.IsCell6 Q ↔ 1 < G.globalRate Q R ∧ ¬ G.IsFinishing Q ∧ G.localRate Q R ≤ 1) ∧
    (G.IsCell7 Q ↔ 1 < G.localRate Q R) := by
  have hg : ∀ S, G.globalRate Q S = G.globalRate Q R := fun S => hirr.rowGrowthRate_eq S R
  have hl : ∀ S, G.localRate Q S = G.localRate Q R := fun S => hirr.convergenceNorm_eq S R
  have hD : ∀ S, G.IsGlobalRateAttained Q S ↔ G.IsGlobalRateAttained Q R := fun S =>
    hirr.isRowGrowthRateAttained_iff S R
  simp only [IsCell1, IsCell2, IsCell3, IsCell4, IsCell5, IsCell6, IsCell7, hg, hl, hD]
  exact ⟨⟨fun h => h R, fun h _ => h⟩, ⟨fun h => h R, fun h _ => h⟩,
    ⟨fun h => ⟨h.1 R, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩,
    ⟨fun h => ⟨h.1 R, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩,
    ⟨fun h => ⟨h.1 R, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩,
    ⟨fun h => ⟨h.1 R, h.2.1, h.2.2 R⟩, fun h => ⟨fun _ => h.1, h.2.1, fun _ => h.2.2⟩⟩,
    ⟨fun h => h R, fun h _ => h⟩⟩

/-- The rate facts behind the joint reading: at an irreducible mean matrix, `ρ_glob(R) < 1` forces
finishing, and `ρ_glob(R) = 1` attained forces finishing (`ρ_loc(R) ≤ ρ_glob(R)` is in
`CountableSkeleton.localRate_le_boundedCollatzWielandt_le_globalRate`). -/
theorem isFinishing_of_globalRate (Q : G.ProperLaw) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    (R : V) :
    (G.globalRate Q.rows R < 1 → G.IsFinishing Q.rows) ∧
    (G.globalRate Q.rows R = 1 → G.IsGlobalRateAttained Q.rows R → G.IsFinishing Q.rows) := by
  refine ⟨fun h => by_contra fun hF =>
    (one_le_globalRate_of_not_isFinishing Q hirr hF R).not_gt h, fun h1 hD => ?_⟩
  refine isFinishing_of_hasFiniteExpectedSize Q fun S => ?_
  have hDS : G.IsGlobalRateAttained Q.rows S := (hirr.isRowGrowthRateAttained_iff S R).mpr hD
  have h1S : G.globalRate Q.rows S = 1 := (hirr.rowGrowthRate_eq S R).trans h1
  rw [isGlobalRateAttained_iff, NonnegKernel.isRowGrowthRateAttained_iff, ← globalRate_eq, h1S,
    inv_one, ← NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries] at hDS
  exact hDS

/-- **The cells as a joint reading of finishing and the two thresholds**: on any skeleton,
for a strictly positive law with irreducible mean matrix, with the rates read at any rule `R`:
cell 1 is (finishes, `ρ_glob < 1`); cell 2 (finishes, `ρ_glob = 1` attained); cell 3 (finishes,
`ρ_glob = 1` not attained); cell 4 (does not finish, `ρ_glob = 1` not attained); cell 5 (finishes,
`ρ_glob > 1`); cell 6 (does not finish, `ρ_glob > 1`, `ρ_loc ≤ 1`); cell 7 (does not finish,
`ρ_loc > 1`). Every other combination is empty: not finishing with `ρ_glob < 1` or with
`ρ_glob = 1` attained, finishing with `ρ_loc > 1`, and `ρ_loc > 1` with `ρ_glob ≤ 1`. -/
theorem IsPositiveLaw.isCell_iff_finishing_and_rates {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    (G.IsCell1 Q.rows ↔ G.IsFinishing Q.rows ∧ G.globalRate Q.rows R < 1) ∧
    (G.IsCell2 Q.rows ↔ G.IsFinishing Q.rows ∧ G.globalRate Q.rows R = 1 ∧
      G.IsGlobalRateAttained Q.rows R) ∧
    (G.IsCell3 Q.rows ↔ G.IsFinishing Q.rows ∧ G.globalRate Q.rows R = 1 ∧
      ¬ G.IsGlobalRateAttained Q.rows R) ∧
    (G.IsCell4 Q.rows ↔ ¬ G.IsFinishing Q.rows ∧ G.globalRate Q.rows R = 1 ∧
      ¬ G.IsGlobalRateAttained Q.rows R) ∧
    (G.IsCell5 Q.rows ↔ G.IsFinishing Q.rows ∧ 1 < G.globalRate Q.rows R) ∧
    (G.IsCell6 Q.rows ↔ ¬ G.IsFinishing Q.rows ∧ 1 < G.globalRate Q.rows R ∧
      G.localRate Q.rows R ≤ 1) ∧
    (G.IsCell7 Q.rows ↔ ¬ G.IsFinishing Q.rows ∧ 1 < G.localRate Q.rows R) ∧
    ¬ (¬ G.IsFinishing Q.rows ∧ G.globalRate Q.rows R < 1) ∧
    ¬ (¬ G.IsFinishing Q.rows ∧ G.globalRate Q.rows R = 1 ∧ G.IsGlobalRateAttained Q.rows R) ∧
    ¬ (G.IsFinishing Q.rows ∧ 1 < G.localRate Q.rows R) ∧
    ¬ (1 < G.localRate Q.rows R ∧ G.globalRate Q.rows R ≤ 1) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := isCell_iff_of_isIrreducible hirr R
  obtain ⟨f1, f2⟩ := isFinishing_of_globalRate Q hirr R
  have f3 : 1 < G.localRate Q.rows R → ¬ G.IsFinishing Q.rows :=
    fun h => hpos.not_isFinishing_of_one_lt_localRate hirr h
  have hlg : G.localRate Q.rows R ≤ G.globalRate Q.rows R :=
    NonnegKernel.convergenceNorm_le_rowGrowthRate _ R
  rw [c1, c2, c3, c4, c5, c6, c7]
  set g := G.globalRate Q.rows R
  set l := G.localRate Q.rows R
  have o1 : 1 < l → 1 < g := fun h => h.trans_le hlg
  have o2 : g < 1 → ¬ g = 1 := ne_of_lt
  have o3 : 1 < g → ¬ g = 1 := fun h => (ne_of_lt h).symm
  have o4 : g < 1 → ¬ 1 < g := fun h h' => (h.trans h').false
  have tri : g < 1 ∨ g = 1 ∨ 1 < g := lt_trichotomy g 1
  have f2' := f2
  rw [show (g ≤ 1) = ¬ 1 < g from propext not_lt.symm,
    show (l ≤ 1) = ¬ 1 < l from propext not_lt.symm]
  generalize (g < 1) = A at *
  generalize (g = 1) = B at *
  generalize (1 < g) = C at *
  generalize (1 < l) = L at *
  generalize (G.IsGlobalRateAttained Q.rows R) = D at *
  generalize (G.IsFinishing Q.rows) = F at *
  clear c1 c2 c3 c4 c5 c6 c7 f2' hlg
  rcases tri with h | h | h <;> by_cases hD : D <;> by_cases hF : F <;> by_cases hL : L <;>
    simp_all

/-- **The eight cells partition the laws**: on any skeleton with a rule, every strictly
positive law with irreducible mean matrix lies in exactly one of cell 1, …, cell 6, cell 7s,
cell 7n: they exhaust these laws and are pairwise disjoint. -/
theorem IsPositiveLaw.isCell_partition [Nonempty V] {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) :
    (G.IsCell1 Q.rows ∨ G.IsCell2 Q.rows ∨ G.IsCell3 Q.rows ∨ G.IsCell4 Q.rows ∨
      G.IsCell5 Q.rows ∨ G.IsCell6 Q.rows ∨ G.IsCell7s Q.rows ∨ G.IsCell7n Q.rows) ∧
    List.Pairwise (fun a b : Prop => ¬ (a ∧ b))
      [G.IsCell1 Q.rows, G.IsCell2 Q.rows, G.IsCell3 Q.rows, G.IsCell4 Q.rows, G.IsCell5 Q.rows,
        G.IsCell6 Q.rows, G.IsCell7s Q.rows, G.IsCell7n Q.rows] := by
  obtain ⟨R⟩ := ‹Nonempty V›
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, e1, e2, e3, e4⟩ :=
    hpos.isCell_iff_finishing_and_rates hirr R
  simp only [IsCell7s, IsCell7n, j1, j2, j3, j4, j5, j6, j7, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  have tri := lt_trichotomy (G.globalRate Q.rows R) 1
  have o2 : G.globalRate Q.rows R < 1 → ¬ (G.globalRate Q.rows R = 1) := ne_of_lt
  have o3 : 1 < G.globalRate Q.rows R → ¬ (G.globalRate Q.rows R = 1) :=
    fun h => (ne_of_lt h).symm
  have o4 := fun (h : G.globalRate Q.rows R < 1)
    (h' : 1 < G.globalRate Q.rows R) => (h.trans h').false
  rw [show (G.globalRate Q.rows R ≤ 1) =
      ¬ 1 < G.globalRate Q.rows R from propext not_lt.symm,
    show (G.localRate Q.rows R ≤ 1) =
      ¬ 1 < G.localRate Q.rows R from propext not_lt.symm] at *
  generalize (G.globalRate Q.rows R < 1) = A at *
  generalize (G.globalRate Q.rows R = 1) = B at *
  generalize (1 < G.globalRate Q.rows R) = C at *
  generalize (1 < G.localRate Q.rows R) = L at *
  generalize (G.IsGlobalRateAttained Q.rows R) = D at *
  generalize (G.IsFinishing Q.rows) = F at *
  generalize (G.HasStrongLocalSurvival Q.rows) = S at *
  rcases tri with h | h | h <;> by_cases hD : D <;> by_cases hF : F <;> by_cases hL : L <;>
    by_cases hS : S <;> simp_all

/-- **What the two thresholds read**: on any skeleton, for a strictly positive law with
irreducible mean matrix, with the rates read at any rule `R`, the global rate with its attainment
and the local rate read exactly the five classes cell 1 (`ρ_glob < 1`), cell 2 (`ρ_glob = 1`
attained), cell 3 or cell 4 (`ρ_glob = 1` not attained), cell 5 or cell 6 (`ρ_glob > 1`,
`ρ_loc ≤ 1`), cell 7 (`ρ_loc > 1`). -/
theorem IsPositiveLaw.isCell_iff_rates {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    (G.IsCell1 Q.rows ↔ G.globalRate Q.rows R < 1) ∧
    (G.IsCell2 Q.rows ↔ G.globalRate Q.rows R = 1 ∧ G.IsGlobalRateAttained Q.rows R) ∧
    (G.IsCell3 Q.rows ∨ G.IsCell4 Q.rows ↔
      G.globalRate Q.rows R = 1 ∧ ¬ G.IsGlobalRateAttained Q.rows R) ∧
    (G.IsCell5 Q.rows ∨ G.IsCell6 Q.rows ↔
      1 < G.globalRate Q.rows R ∧ G.localRate Q.rows R ≤ 1) ∧
    (G.IsCell7 Q.rows ↔ 1 < G.localRate Q.rows R) := by
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, e1, e2, e3, e4⟩ :=
    hpos.isCell_iff_finishing_and_rates hirr R
  rw [j1, j2, j3, j4, j5, j6, j7]
  have tri := lt_trichotomy (G.globalRate Q.rows R) 1
  have o2 : G.globalRate Q.rows R < 1 → ¬ (G.globalRate Q.rows R = 1) := ne_of_lt
  have o3 : 1 < G.globalRate Q.rows R → ¬ (G.globalRate Q.rows R = 1) :=
    fun h => (ne_of_lt h).symm
  have o4 := fun (h : G.globalRate Q.rows R < 1) (h' : 1 < G.globalRate Q.rows R) =>
    (h.trans h').false
  rw [show (G.globalRate Q.rows R ≤ 1) = ¬ 1 < G.globalRate Q.rows R from propext not_lt.symm,
    show (G.localRate Q.rows R ≤ 1) = ¬ 1 < G.localRate Q.rows R from propext not_lt.symm] at *
  generalize (G.globalRate Q.rows R < 1) = A at *
  generalize (G.globalRate Q.rows R = 1) = B at *
  generalize (1 < G.globalRate Q.rows R) = C at *
  generalize (1 < G.localRate Q.rows R) = L at *
  generalize (G.IsGlobalRateAttained Q.rows R) = D at *
  generalize (G.IsFinishing Q.rows) = F at *
  rcases tri with h | h | h <;> by_cases hD : D <;> by_cases hF : F <;> by_cases hL : L <;>
    simp_all

/-! ### The cells read on a one-rule core rule set -/

/-- **The cells read at one core rule** `o`: on a productive skeleton with finitely many productions
at every rule, for a strictly positive law with irreducible mean matrix, with `frm = frm_o(1)`, `em
= em_{{o}}(o)`, `ρ_blk = ρ_blk(o)` and `bg = bg_o(1)`: cell 1 iff `ρ_loc < 1` and `ρ_blk < 1`; cell
2 iff `max(ρ_loc, ρ_blk) = 1`, `frm < 1` and `bg < ∞`; cell 3 iff `max(ρ_loc, ρ_blk) = 1`,
`frm = 1` or `bg = ∞`, and `em = 0`; cell 4 iff `frm ≤ 1`, `em > 0` and `ρ_blk = 1`; cell 5 iff
`frm ≤ 1`, `em = 0` and `ρ_blk > 1`; cell 6 iff `frm ≤ 1`, `em > 0` and `ρ_blk > 1`; cell 7 iff
`frm > 1`. -/
theorem isCell_iff_coreRule (hG : G.Productive) (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    (G.IsCell1 Q.rows ↔ G.localRate Q.rows o < 1 ∧ G.blockGrowthRate Q.rows o < 1) ∧
    (G.IsCell2 Q.rows ↔ max (G.localRate Q.rows o) (G.blockGrowthRate Q.rows o) = 1 ∧
      G.firstReturnMass Q.rows o < 1 ∧
      ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 ≠ ⊤) ∧
    (G.IsCell3 Q.rows ↔ max (G.localRate Q.rows o) (G.blockGrowthRate Q.rows o) = 1 ∧
      (G.firstReturnMass Q.rows o = 1 ∨
        ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 = ⊤) ∧
      G.unfinishedMass Q.rows {o} o = 0) ∧
    (G.IsCell4 Q.rows ↔ G.firstReturnMass Q.rows o ≤ 1 ∧ G.unfinishedMass Q.rows {o} o ≠ 0 ∧
      G.blockGrowthRate Q.rows o = 1) ∧
    (G.IsCell5 Q.rows ↔ G.firstReturnMass Q.rows o ≤ 1 ∧ G.unfinishedMass Q.rows {o} o = 0 ∧
      1 < G.blockGrowthRate Q.rows o) ∧
    (G.IsCell6 Q.rows ↔ G.firstReturnMass Q.rows o ≤ 1 ∧ G.unfinishedMass Q.rows {o} o ≠ 0 ∧
      1 < G.blockGrowthRate Q.rows o) ∧
    (G.IsCell7 Q.rows ↔ 1 < G.firstReturnMass Q.rows o) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := isCell_iff_of_isIrreducible hirr o
  have hmax : G.globalRate Q.rows o = max (G.localRate Q.rows o) (G.blockGrowthRate Q.rows o) :=
    globalRate_eq_max_of_pow_smul_ne_top _ fun n => pow_smul_one_ne_top_of_hasFiniteProductions hfr
        Q n o
  have hfl : G.firstReturnMass Q.rows o ≤ 1 ↔ G.localRate Q.rows o ≤ 1 :=
    firstReturnMass_le_one_iff_localRate_le_one _ o
  have hfin : G.IsFinishing Q.rows ↔
      G.unfinishedMass Q.rows {o} o = 0 ∧ G.firstReturnMass Q.rows o ≤ 1 :=
    (isFinishing_iff_extinctionVector_eq_one hpos hirr o).trans
      (extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hG hpos o)
  have hblk : G.unfinishedMass Q.rows {o} o ≠ 0 → 1 ≤ G.blockGrowthRate Q.rows o :=
    one_le_blockGrowthRate Q
  have hatt : G.globalRate Q.rows o = 1 → (G.IsGlobalRateAttained Q.rows o ↔
      G.firstReturnMass Q.rows o < 1 ∧
        ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1 ≠ ⊤) := fun h1 => by
    rw [isGlobalRateAttained_iff_lt_one_and_ne_top, h1, inv_one, firstReturnMass_eq]
  rw [c1, c2, c3, c4, c5, c6, c7, hmax, max_lt_iff]
  rw [hmax] at hatt
  set l := G.localRate Q.rows o
  set b := G.blockGrowthRate Q.rows o
  set f := G.firstReturnMass Q.rows o
  set e := G.unfinishedMass Q.rows {o} o
  set B := ((G.meanMatrix Q.rows).tabooRowSumSeries o).evalENNReal 1
  have hlf : 1 < l ↔ 1 < f := by rw [← not_le, ← not_le, hfl]
  refine ⟨Iff.rfl, ⟨fun h => ⟨h.1, (hatt h.1).mp h.2⟩, fun h => ⟨h.1, (hatt h.1).mpr h.2⟩⟩,
    ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩, hlf⟩
  · -- cell 3, forward
    obtain ⟨⟨hm, hD⟩, hF⟩ := h
    have hf1 : f ≤ 1 := hfl.mpr (hm ▸ le_max_left l b)
    refine ⟨hm, ?_, (hfin.mp hF).1⟩
    rw [hatt hm, not_and_or, not_lt, not_not] at hD
    exact hD.imp (fun h' => le_antisymm hf1 h') id
  · -- cell 3, backward
    obtain ⟨hm, hfB, he⟩ := h
    have hf1 : f ≤ 1 := hfl.mpr (hm ▸ le_max_left l b)
    refine ⟨⟨hm, ?_⟩, hfin.mpr ⟨he, hf1⟩⟩
    rw [hatt hm, not_and_or, not_lt, not_not]
    exact hfB.imp (fun h' => h'.symm.le) id
  · -- cell 4, forward
    obtain ⟨hm, hF⟩ := h
    have hf1 : f ≤ 1 := hfl.mpr (hm ▸ le_max_left l b)
    have he : e ≠ 0 := fun he => hF (hfin.mpr ⟨he, hf1⟩)
    exact ⟨hf1, he, le_antisymm (hm ▸ le_max_right l b) (hblk he)⟩
  · -- cell 4, backward
    obtain ⟨hf1, he, hb⟩ := h
    refine ⟨?_, fun hF => he (hfin.mp hF).1⟩
    rw [hb]
    exact max_eq_right (hfl.mp hf1)
  · -- cell 5, forward
    obtain ⟨hg, hF⟩ := h
    obtain ⟨he, hf1⟩ := hfin.mp hF
    refine ⟨hf1, he, ?_⟩
    exact (lt_max_iff.mp hg).resolve_left (not_lt.mpr (hfl.mp hf1))
  · -- cell 5, backward
    obtain ⟨hf1, he, hb⟩ := h
    exact ⟨lt_max_of_lt_right hb, hfin.mpr ⟨he, hf1⟩⟩
  · -- cell 6, forward
    obtain ⟨hg, hF, hl⟩ := h
    have hf1 : f ≤ 1 := hfl.mpr hl
    exact ⟨hf1, fun he => hF (hfin.mpr ⟨he, hf1⟩),
      (lt_max_iff.mp hg).resolve_left (not_lt.mpr hl)⟩
  · -- cell 6, backward
    obtain ⟨hf1, he, hb⟩ := h
    exact ⟨lt_max_of_lt_right hb, fun hF => he (hfin.mp hF).1, hfl.mp hf1⟩

/-- **At `ρ_loc ≤ 1` the unfinished mass at one core rule is the open-block bit, at any rule**: on
a productive skeleton, for a strictly positive law with irreducible mean matrix and `ρ_loc ≤ 1`,
the unfinished mass at `{o}` is positive at `o` exactly when the law has an open block at `{o'}`,
for any two rules `o`, `o'`. -/
theorem unfinishedMass_singleton_ne_zero_iff_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hl : G.localRate Q.rows o ≤ 1) (o' : V) :
    G.unfinishedMass Q.rows {o} o ≠ 0 ↔ G.HasOpenBlock Q.rows {o'} := by
  have hl' : G.localRate Q.rows o' ≤ 1 := (hirr.convergenceNorm_eq o' o).trans_le hl
  have hf1 : G.firstReturnMass Q.rows o ≤ 1 :=
    (firstReturnMass_le_one_iff_localRate_le_one _ o).mpr hl
  rw [← not_iff_not, not_not, ← isFinishing_iff_not_hasOpenBlock_singleton hG hpos hirr hl',
    isFinishing_iff_extinctionVector_eq_one hpos hirr o,
    extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hG hpos o]
  exact ⟨fun h => ⟨h, hf1⟩, fun h => h.1⟩

end CountableSkeleton

end PricedGrammars
