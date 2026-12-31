/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.OneCounterRates
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import PricedGrammars.Classical.NonnegKernel.HalfLineKernelKilling
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LinearComponentFinishing
import PricedGrammars.Countable.OneCounterSpine

/-!
# One-counter laws: the finishing criterion at one rule per level

A law-homogeneous law on a one-counter pattern with one rule per level reads above the boundary as
the branching walk on `ℕ` killed below zero (`KilledBranchingWalk`) with offspring probabilities the
interior row and displacements the shifts of the interior productions. This module proves the
finishing criterion: on a productive pattern, at a strictly positive law with an irreducible mean
matrix, the law finishes iff the local rate is at most one and the killed walk dies. With a
nondegenerate interior (some interior production with a number of references other than one) the
killed walk dies iff `mp_min ≤ 1`, so the law finishes iff `ρ_glob = max(ρ_loc, mp_min) ≤ 1`
(`OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior` of
`PricedGrammars.Countable.OneCounterNondegenerateProductive`); with a degenerate interior it dies
iff the interior drift `mp′(1)` is at most zero; the one failure of
"finishes iff `ρ_glob ≤ 1`" is a degenerate interior of positive drift with `ρ_loc ≤ 1`, where
`ρ_glob = mp_min = 1` and the law does not finish.

## Main results

* `OneCounterPattern.extinctionVector_interiorRule_le`,
  `OneCounterPattern.extinctionVector_le_rowMass_interiorRule` — the finishing probability at
  `R_{n_∂+i}` lies below the killed walk's, which lies below the row mass at the boundary, at a
  law-homogeneous law.
* `OneCounterPattern.isFinishing_oneCounter_iff` — productive, strictly positive,
  law-homogeneous, irreducible: finishes iff `ρ_loc ≤ 1` and the killed walk dies.
* `OneCounterPattern.isFinishing_oneCounter_of_degenerate` — the same hypotheses and a
  degenerate interior: finishes iff `ρ_loc ≤ 1` and `mp′(1) ≤ 0`; "finishes iff `ρ_glob ≤ 1`"
  fails exactly at positive drift with `ρ_loc ≤ 1`, where `ρ_glob = mp_min = 1` and the law does
  not finish.
* `OneCounterPattern.interiorMeanMin_le_one_iff` — at an irreducible mean matrix of a
  law-homogeneous law, `mp_min ≤ 1` iff some `𝔷 ≥ 1` has `mp(𝔷) ≤ 1`.

## Modeling decisions

* **One rule per level** (index type `Unit`), as for the rate formula
  `OneCounterPattern.globalRate_oneCounter_eq_max`.
* **The killed walk is the classical object** `KilledBranchingWalk.extinctionVector` at the interior
  weights and counts; the bridge is a comparison of least fixed points in both directions (the
  pattern's finishing probabilities lie below the walk's; the walk's lies below the row mass of the
  blocks at the boundary).
* **Finishing at the boundary** is read through the core rule set of the boundary rules: rows of
  mass one there and a first-entrance kernel of local rate at most one, the latter equivalent to
  `ρ_loc ≤ 1` at an irreducible mean matrix.
* **Nondegenerate** is the negation of `OneCounterPattern.IsDegenerateInterior`; at a strictly
  positive law it is the nondegeneracy of the walk's total offspring.

## Scope

* One rule per level only; several rules per level are not treated.
* The criterion is stated at a productive pattern and a strictly positive law; at a degenerate
  interior the two witnesses of `PricedGrammars.OneCounterPattern.OneCounterFinishingWitness` show
  that neither can be dropped. At a nondegenerate interior productivity is not needed:
  `OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior` states the
  criterion `ρ_glob ≤ 1` there with no productivity hypothesis.
* No decision procedure is built: the half "`ρ_loc ≤ 1`" of the criterion is not reduced to a
  finite system of polynomial inequalities here.

## Tags

one-counter pattern, finishing, extinction, branching random walk, killed, barrier
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology NonnegKernel

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-! ### The tree system above the boundary -/

/-- The product over the references of an interior production at level `n ≥ n_∂`, read at relative
levels. -/
theorem prod_interiorMultAt {n : ℕ} (hn : O.nBd ≤ n) (p : O.InteriorProduction ())
    (s : ℕ × Unit → ℝ≥0∞) :
    (O.interiorMultAt n p).prod (fun S k => s S ^ k) =
      ∏ y ∈ (O.interiorMult () p).support,
        s (((n : ℤ) + y.1).toNat, y.2) ^ O.interiorMult () p y := by
  rw [Finsupp.prod, interiorMultAt, Finsupp.comapDomain_support]
  refine (Finset.prod_congr rfl fun S _ => ?_).trans (Finset.prod_preimage (relPos n) _ _
    (fun y => s (((n : ℤ) + y.1).toNat, y.2) ^ O.interiorMult () p y) ?_)
  · simp [relPos]
  · intro y hy hr
    exfalso
    apply hr
    refine ⟨(((n : ℤ) + y.1).toNat, y.2), ?_⟩
    have := O.toNat_add_shift hn (Finsupp.mem_support_iff.mp hy)
    simp only [relPos, this, add_sub_cancel_left]

theorem sum_interiorWeight (Q : (oneCounter O).ProperLaw) :
    ∑ p, O.interiorWeight Q.rows p = 1 := by
  have h := Q.tsum_rows (O.nBd, ())
  rw [← (O.interiorEquiv le_rfl ()).tsum_eq, tsum_fintype] at h
  rw [← ENNReal.coe_eq_one, ENNReal.ofNNReal_finsetSum]
  simp only [coe_interiorWeight]
  exact h

theorem interiorWeight_ne_zero (hpos : IsPositiveLaw Q) (p : O.InteriorProduction ()) :
    O.interiorWeight Q.rows p ≠ 0 :=
  (ENNReal.toNNReal_pos (hpos _ _).ne' (PMF.apply_ne_top _ _)).ne'

/-- **The tree system at an interior rule** is the killed walk's, for a vector equal to one at the
boundary rules. Here there is one rule per level and `Q` is law-homogeneous. -/
theorem generatingMap_interiorRule (hQ : O.IsLawHomogeneous Q) (s : ℕ × Unit → ℝ≥0∞)
    (hs : ∀ T : ℕ × Unit, T.1 < O.nBd → s T = 1) (i : ℕ) :
    (oneCounter O).generatingMap Q.rows s (O.interiorRule i) =
      KilledBranchingWalk.generatingMap (O.interiorWeight Q.rows) O.interiorCount
        (fun k => s (O.interiorRule k)) i := by
  have hn : O.nBd ≤ i + O.nBd := Nat.le_add_left _ _
  rw [generatingMap_apply, interiorRule, ← (O.interiorEquiv hn ()).tsum_eq, tsum_fintype,
    KilledBranchingWalk.generatingMap_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interiorEquiv_apply, coe_interiorWeight]
  congr 1
  · exact hQ _ hn () p
  · rw [mult_interiorProd, prod_interiorMultAt hn]
    have h := Finsupp.prod_mapDomain_index_inj (f := Prod.fst) (s := O.interiorMult () p)
      (h := fun j k => KilledBranchingWalk.extendOne (fun k => s (O.interiorRule k)) (i + j) ^ k)
      fst_injective_unit
    simp only [Finsupp.prod] at h
    refine Eq.trans ?_ h.symm
    refine Finset.prod_congr rfl fun y _ => ?_
    obtain ⟨j, ⟨⟩⟩ := y
    congr 1
    unfold KilledBranchingWalk.extendOne
    split_ifs with hj
    · simp only at hj
      refine congrArg s (Prod.ext ?_ rfl)
      simp only [interiorRule]
      push_cast
      omega
    · simp only at hj
      have := O.one_le_nBd
      rw [hs]
      simp only
      push_cast
      omega

/-- A reference of the killed region at the boundary rules lies outside the boundary. -/
theorem notMem_boundaryRules_of_mem_support_killedRegion {R : ℕ × Unit}
    {t : (oneCounter O).Production R} {T : ℕ × Unit}
    (hT : T ∈ (((oneCounter O).killedRegion O.boundaryRules).mult R t).support) :
    T ∉ (O.boundaryRules : Set (ℕ × Unit)) := by
  intro hB
  have := Finsupp.mem_support_iff.1 hT
  rw [killedRegion_mult_apply, if_pos hB] at this
  exact this rfl

open Classical in
/-- The tree system of the killed region at the boundary rules is the tree system read with the
value one at the boundary rules. -/
theorem generatingMap_killedRegion (s : ℕ × Unit → ℝ≥0∞) (R : ℕ × Unit) :
    ((oneCounter O).killedRegion O.boundaryRules).generatingMap Q.rows s R =
      (oneCounter O).generatingMap Q.rows
        (fun T => if T ∈ (O.boundaryRules : Set (ℕ × Unit)) then 1 else s T) R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun t => ?_
  congr 1
  have hsub : (((oneCounter O).killedRegion O.boundaryRules).mult R t).support ⊆
      ((oneCounter O).mult R t).support := fun T hT => by
    have hT' := notMem_boundaryRules_of_mem_support_killedRegion hT
    rw [Finsupp.mem_support_iff] at hT ⊢
    rwa [killedRegion_mult_apply, if_neg hT'] at hT
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_subset hsub fun T hT hT' => ?_]
  · refine Finset.prod_congr rfl fun T hT => ?_
    have hT' := notMem_boundaryRules_of_mem_support_killedRegion hT
    rw [killedRegion_mult_apply, if_neg hT', if_neg hT']
  · have hB : T ∈ (O.boundaryRules : Set (ℕ × Unit)) := by
      by_contra hB
      apply hT'
      rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_neg hB]
      exact Finsupp.mem_support_iff.1 hT
    rw [if_pos hB, one_pow]

/-- The killed region's tree system at an interior rule is the killed walk's. Here there is one rule
per level and `Q` is law-homogeneous. -/
theorem generatingMap_killedRegion_interiorRule (hQ : O.IsLawHomogeneous Q)
    (s : ℕ × Unit → ℝ≥0∞) (i : ℕ) :
    ((oneCounter O).killedRegion O.boundaryRules).generatingMap Q.rows s (O.interiorRule i) =
      KilledBranchingWalk.generatingMap (O.interiorWeight Q.rows) O.interiorCount
        (fun k => s (O.interiorRule k)) i := by
  classical
  rw [generatingMap_killedRegion, generatingMap_interiorRule hQ _ fun T hT => by
    rw [if_pos (by rwa [Finset.mem_coe, mem_boundaryRules])]]
  have h : (fun k => if O.interiorRule k ∈ (O.boundaryRules : Set (ℕ × Unit)) then 1
      else s (O.interiorRule k)) = fun k => s (O.interiorRule k) :=
    funext fun k => if_neg (by rw [Finset.mem_coe]; exact interiorRule_notMem_boundaryRules k)
  rw [h]

/-- A row function of row mass one gives a tree system at most one on vectors at most one. -/
theorem generatingMap_le_one {s : ℕ × Unit → ℝ≥0∞} (hs : s ≤ 1) (R : ℕ × Unit) :
    (oneCounter O).generatingMap Q.rows s R ≤ 1 := by
  rw [generatingMap_apply, ← Q.tsum_rows R]
  refine ENNReal.tsum_le_tsum fun t => mul_le_of_le_one_right' ?_
  exact Finset.prod_le_one' fun T _ => pow_le_one' (hs T) _

/-! ### The comparison with the killed walk -/

/-- **The finishing probability lies below the killed walk's**: `q(R_{n_∂+i}) ≤ q_killed(i)`. Here
there is one rule per level and `Q` is law-homogeneous. -/
theorem extinctionVector_interiorRule_le (hQ : O.IsLawHomogeneous Q) (i : ℕ) :
    (oneCounter O).extinctionVector Q.rows (O.interiorRule i) ≤
      KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount i := by
  set qK := KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount
  have hqK1 : qK ≤ 1 := KilledBranchingWalk.extinctionVector_le_one _ _ (sum_interiorWeight Q)
  set v : ℕ × Unit → ℝ≥0∞ := fun T => if T.1 < O.nBd then 1 else qK (T.1 - O.nBd)
  have hv1 : v ≤ 1 := fun T => by
    simp only [v]; split_ifs
    · exact le_rfl
    · exact hqK1 _
  have hve : (fun k => v (O.interiorRule k)) = qK := by
    funext k
    simp [v, interiorRule]
  have hfix : (oneCounter O).generatingMap Q.rows v ≤ v := by
    intro T
    by_cases hT : T.1 < O.nBd
    · simpa [v, hT] using generatingMap_le_one hv1 T
    · obtain ⟨k, rfl⟩ := exists_interiorRule_eq (not_lt.1 hT)
      rw [generatingMap_interiorRule hQ v (fun T hT => by simp [v, hT]), hve,
        show v (O.interiorRule k) = qK k from congrFun hve k]
      exact le_of_eq (congrFun (OrderHom.map_lfp _) k)
  have h := OrderHom.lfp_le _ hfix
  calc (oneCounter O).extinctionVector Q.rows (O.interiorRule i) ≤ v (O.interiorRule i) := h _
    _ = qK i := congrFun hve i

/-- **The killed walk's finishing probability lies below the row mass at the boundary rules**:
`q_killed(i) ≤ rm(R_{n_∂+i})`. Here there is one rule per level and `Q` is law-homogeneous. -/
theorem extinctionVector_le_rowMass_interiorRule (hQ : O.IsLawHomogeneous Q) (i : ℕ) :
    KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount i ≤
      (oneCounter O).rowMass Q.rows O.boundaryRules (O.interiorRule i) := by
  rw [rowMass_eq_extinctionVector]
  set u := ((oneCounter O).killedRegion O.boundaryRules).extinctionVector Q.rows
  have h : KilledBranchingWalk.generatingMap (O.interiorWeight Q.rows) O.interiorCount
      (fun k => u (O.interiorRule k)) ≤ fun k => u (O.interiorRule k) := fun k => by
    rw [← generatingMap_killedRegion_interiorRule hQ]
    exact le_of_eq (congrFun (generatingMap_extinctionVector
      (G := (oneCounter O).killedRegion O.boundaryRules) Q.rows) _)
  exact OrderHom.lfp_le _ h i

/-! ### The criterion -/

/-- **The finishing criterion of a one-counter law**: on a productive pattern, at a strictly
positive law-homogeneous law whose mean matrix is irreducible, the law finishes iff
`ρ_loc(o) ≤ 1` (at any rule `o`) and the killed walk of its interior dies. -/
theorem isFinishing_oneCounter_iff (hG : (oneCounter O).Productive) (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible)
    (o : ℕ × Unit) :
    (oneCounter O).IsFinishing Q.rows ↔ (oneCounter O).localRate Q.rows o ≤ 1 ∧
      KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount = 1 := by
  have hB0 : ((0 : ℕ), ()) ∈ (O.boundaryRules : Set (ℕ × Unit)) := by
    rw [Finset.mem_coe, mem_boundaryRules]; exact O.one_le_nBd
  have hon := extinctionVector_eq_one_on_iff hG hpos (O.boundaryRules : Set (ℕ × Unit))
  have hcore := convergenceNorm_firstEntranceKernel_le_one_iff hirr
    (O.boundaryRules : Set (ℕ × Unit))
  constructor
  · intro hfin
    have hq1 : ∀ R, (oneCounter O).extinctionVector Q.rows R = 1 := fun R => congrFun hfin R
    refine ⟨(hcore ⟨_, hB0⟩ o).1 ((hon.1 fun R _ => hq1 R).2 ⟨_, hB0⟩), ?_⟩
    funext i
    exact le_antisymm (KilledBranchingWalk.extinctionVector_le_one _ _ (sum_interiorWeight Q) i)
      ((hq1 _).symm.le.trans (extinctionVector_interiorRule_le hQ i))
  · rintro ⟨hloc, hK⟩
    have hrm : ∀ R ∈ (O.boundaryRules : Set (ℕ × Unit)),
        (oneCounter O).rowMass Q.rows O.boundaryRules R = 1 := by
      intro R _
      have hu1 : ∀ k, (oneCounter O).rowMass Q.rows O.boundaryRules (O.interiorRule k) = 1 :=
        fun k => le_antisymm (rowMass_le_one Q _ _)
          (by simpa [hK] using extinctionVector_le_rowMass_interiorRule hQ k)
      rw [rowMass_eq_extinctionVector] at hu1 ⊢
      rw [← generatingMap_extinctionVector, generatingMap_apply, ← Q.tsum_rows R]
      refine tsum_congr fun t => ?_
      have hprod : (((oneCounter O).killedRegion O.boundaryRules).mult R t).prod
          (fun S k => ((oneCounter O).killedRegion O.boundaryRules).extinctionVector Q.rows S ^ k)
          = 1 := by
        refine Finset.prod_eq_one fun T hT => ?_
        have hT' := notMem_boundaryRules_of_mem_support_killedRegion hT
        rw [Finset.mem_coe, mem_boundaryRules] at hT'
        obtain ⟨k, rfl⟩ := exists_interiorRule_eq (not_lt.1 hT')
        dsimp only
        rw [hu1 k, one_pow]
      rw [hprod, mul_one]
    have hB : ∀ R ∈ (O.boundaryRules : Set (ℕ × Unit)),
        (oneCounter O).extinctionVector Q.rows R = 1 :=
      hon.2 ⟨hrm, fun R => (hcore R o).2 hloc⟩
    funext R
    exact extinctionVector_eq_one_of_reach hpos
      ((isIrreducible_meanMatrix_iff hpos).mp hirr _ R).to_reflTransGen (hB _ hB0)

/-! ### The nondegenerate interior -/

/-- **The finite reading of `mp_min ≤ 1`**: at an irreducible mean matrix of a law-homogeneous
law, `mp_min ≤ 1` iff `mp(𝔷) ≤ 1` at some `𝔷 ≥ 1` (the infimum is attained, the interior having a
step up). -/
theorem interiorMeanMin_le_one_iff (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    O.interiorMeanMin Q.rows () ≤ 1 ↔ ∃ z, 1 ≤ z ∧ O.interiorMean Q.rows () z ≤ 1 := by
  refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => (O.interiorMeanMin_le Q.rows () hz).trans h⟩
  obtain ⟨u, hu, hau⟩ := exists_interiorStep_pos_of_isIrreducible hQ hirr
  rw [interiorStep, KilledBranchingWalk.meanStep_apply] at hau
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hau
  have hup : ∃ (p : O.InteriorProduction ()) (y : ℤ × Unit),
      0 < (O.interiorRow Q.rows () p).toReal ∧ O.interiorMult () p y ≠ 0 ∧ 0 < y.1 := by
    refine ⟨p, ((u : ℤ), ()), ?_, ?_, show (0 : ℤ) < u by exact_mod_cast hu⟩
    · rw [← ENNReal.coe_toNNReal_eq_toReal]
      exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 (left_ne_zero_of_mul hp))
    · rw [← interiorCount_apply]
      exact_mod_cast right_ne_zero_of_mul hp
  obtain ⟨z, hz, heq⟩ := O.exists_interiorMean_eq_interiorMeanMin Q.rows hup
  exact ⟨z, hz, heq ▸ h⟩

/-! ### The degenerate interior -/

/-- **Bernoulli's inequality at integer exponents**: `1 + j(𝔷 − 1) ≤ 𝔷^j` at `𝔷 > 0`. -/
theorem one_add_mul_sub_one_le_zpow {z : ℝ} (hz : 0 < z) (j : ℤ) :
    1 + j * (z - 1) ≤ z ^ j := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have := one_add_mul_le_pow (show (-2 : ℝ) ≤ z - 1 by linarith) n
    simpa using this
  · have hinv : 1 - z ≤ z⁻¹ - 1 := by
      have : z⁻¹ - 1 - (1 - z) = (z - 1) ^ 2 / z := by field_simp; ring
      have h2 : 0 ≤ (z - 1) ^ 2 / z := div_nonneg (sq_nonneg _) hz.le
      linarith
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ z⁻¹ - 1 by
      have := inv_pos.2 hz; linarith) n
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    simp only [add_sub_cancel] at h1
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left hinv hn]

/-- At a degenerate interior every interior production is one reference. -/
theorem exists_eq_single_of_degenerate (hdeg : O.IsDegenerateInterior)
    (p : O.InteriorProduction ()) : ∃ y, O.interiorMult () p = Finsupp.single y 1 :=
  (Finsupp.sum_eq_one_iff _).1 (hdeg () p)

theorem sum_toReal_interiorRow (Q : (oneCounter O).ProperLaw) :
    ∑ p, (O.interiorRow Q.rows () p).toReal = 1 := by
  have := congrArg ((↑) : ℝ≥0 → ℝ) (sum_interiorWeight Q)
  rw [NNReal.coe_sum, NNReal.coe_one] at this
  simpa [interiorWeight, ENNReal.coe_toNNReal_eq_toReal] using this

/-- **The tangent line at `𝔷 = 1` at a degenerate interior**: `mp(1) = 1` and
`1 + mp′(1)(𝔷 − 1) ≤ mp(𝔷)` at `𝔷 > 0`. -/
theorem interiorMean_degenerate (hdeg : O.IsDegenerateInterior) (Q : (oneCounter O).ProperLaw) :
    O.interiorMean Q.rows () 1 = 1 ∧ ∀ z, 0 < z →
      1 + O.interiorDrift Q.rows () * (z - 1) ≤ O.interiorMean Q.rows () z := by
  have hsp : ∀ p z, O.shiftPolynomial p z = z ^ (O.interiorShift p) ∧
      ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) * y.1 =
        O.interiorShift p := fun p z => by
    obtain ⟨y, hy⟩ := exists_eq_single_of_degenerate hdeg p
    have hj : O.interiorShift p = y.1 := by simp [interiorShift, hy]
    rw [hj, shiftPolynomial, hy, Finsupp.support_single _ one_ne_zero]
    simp
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [interiorMean, (hsp _ 1).1, one_zpow, mul_one]
    exact sum_toReal_interiorRow Q
  · simp only [interiorMean, interiorDrift, (hsp _ _).1, (hsp _ 0).2]
    have hS := sum_toReal_interiorRow Q
    calc _ = ∑ p, (O.interiorRow Q.rows () p).toReal *
          (1 + (O.interiorShift p : ℝ) * (z - 1)) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, hS, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (one_add_mul_sub_one_le_zpow hz _) ENNReal.toReal_nonneg

/-- The mean matrix of the killed walk acting on a function vanishing below zero, read production
by production. -/
theorem smul_halfLineKernel_meanStep {P : Type*} [Fintype P] (w : P → ℝ≥0) (c : P → ℤ →₀ ℕ)
    {F : ℤ → ℝ≥0∞} (hF : ∀ l < 0, F l = 0) (n : ℕ) :
    (halfLineKernel (KilledBranchingWalk.meanStep w c) • fun k : ℕ => F k) n =
      ∑ p, (w p : ℝ≥0∞) * ∑ j ∈ (c p).support, (c p j : ℝ≥0∞) * F (n + j) := by
  classical
  rw [smul_halfLineKernel_apply _ hF]
  set U := Finset.univ.biUnion fun p => (c p).support
  have hL : ∀ p, ∑ j ∈ (c p).support, (c p j : ℝ≥0∞) * F (n + j) =
      ∑ j ∈ U, (c p j : ℝ≥0∞) * F (n + j) := fun p =>
    Finset.sum_subset (fun j hj => Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, hj⟩)
      fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj]; simp
  have hR : ∑ j ∈ (KilledBranchingWalk.meanStep w c).support,
      (KilledBranchingWalk.meanStep w c j : ℝ≥0∞) * F (n + j) =
      ∑ j ∈ U, (KilledBranchingWalk.meanStep w c j : ℝ≥0∞) * F (n + j) := by
    refine Finset.sum_subset (fun j hj => ?_) fun j _ hj => by
      rw [Finsupp.notMem_support_iff.1 hj]; simp
    rw [Finsupp.mem_support_iff, KilledBranchingWalk.meanStep_apply] at hj
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      Finsupp.mem_support_iff.2 fun h => hp (by simp [h])⟩
  simp_rw [hL, hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [KilledBranchingWalk.meanStep_apply, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by push_cast; ring

/-- **A positive interior drift at a degenerate interior lets the killed walk escape**: some
line survives with positive probability. -/
theorem exists_extinctionVector_lt_one_of_degenerate
    (hdeg : O.IsDegenerateInterior) (hd : 0 < O.interiorDrift Q.rows ()) :
    ∃ i, KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount i < 1 := by
  set w := O.interiorWeight Q.rows
  set c := O.interiorCount
  set a := O.interiorStep Q.rows
  set H := halfLineKernel a
  have hm1 : stepGenFun a 1 = 1 := by
    rw [stepGenFun_interiorStep]; exact (interiorMean_degenerate hdeg Q).1
  -- a point `s < 1` with `mp(s) < mp(1)`
  obtain ⟨s, hs0, hs1, hslt⟩ : ∃ s, 0 < s ∧ s < 1 ∧
      O.interiorMean Q.rows () s < O.interiorMean Q.rows () 1 := by
    have ht := (O.hasDerivAt_interiorMean_one Q.rows ()).tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        0 < t⁻¹ • (O.interiorMean Q.rows () (1 + t) - O.interiorMean Q.rows () 1) ∧
          t ∈ Set.Ioo (-1 : ℝ) 0 :=
      (ht.eventually (lt_mem_nhds hd)).and (Ioo_mem_nhdsLT (by norm_num))
    obtain ⟨t, h1, h2⟩ := hev.exists
    rw [smul_eq_mul] at h1
    refine ⟨1 + t, by linarith [h2.1], by linarith [h2.2], ?_⟩
    have := neg_of_mul_pos_right h1 (inv_lt_zero.2 h2.2).le
    linarith
  have hφs : stepGenFun a s ≤ stepGenFun a 1 := by
    rw [stepGenFun_interiorStep, stepGenFun_interiorStep]; exact hslt.le
  -- the harmonic part of the killed walk at `1`
  set h := harmonicPart H 1 with hdef
  have hH1 : H • (1 : ℕ → ℝ≥0∞) ≤ 1 := fun k =>
    (halfLineKernel_smul_one_le a k).trans (le_of_eq (by rw [hm1, ENNReal.ofReal_one]; rfl))
  have hharm : H • h = h :=
    isHarmonic_harmonicPart hH1 fun k => ne_top_of_le_ne_top ENNReal.one_ne_top (hH1 k)
  have hh1 : h ≤ 1 := fun k => by
    rw [hdef, NonnegKernel.harmonicPart_apply]
    exact iInf_le_of_le 0 (by simp)
  have hh0 : ENNReal.ofReal (1 - s) ≤ h 0 := by
    rw [hdef, NonnegKernel.harmonicPart_apply]
    refine le_iInf fun n => ?_
    have := ofReal_le_pow_halfLineKernel_smul_one hs0 hs1 hφs n 0
    rw [hm1, one_pow, one_mul] at this
    norm_num at this
    exact this
  -- the vector `1 - h` is a fixed point of the tree system
  set F : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then h l.toNat else 0
  have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
  have hFh : (fun k : ℕ => F k) = h := funext fun k => by simp [F]
  have hext : ∀ l, KilledBranchingWalk.extendOne (1 - h) l = 1 - F l := fun l => by
    simp only [KilledBranchingWalk.extendOne, F]
    split_ifs <;> simp
  have hfix : KilledBranchingWalk.generatingMap w c (1 - h) ≤ 1 - h := by
    intro n
    have hsing : ∀ p, ∃ j, c p = Finsupp.single j 1 := fun p => by
      obtain ⟨y, hy⟩ := exists_eq_single_of_degenerate hdeg p
      exact ⟨y.1, by simp only [c, interiorCount, hy, Finsupp.mapDomain_single]⟩
    choose j hj using hsing
    have hT : KilledBranchingWalk.generatingMap w c (1 - h) n =
        ∑ p, (w p : ℝ≥0∞) * (1 - F (n + j p)) := by
      rw [KilledBranchingWalk.generatingMap_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hj p, Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
        Finsupp.single_eq_same, pow_one, hext]
    have hHh : h n = ∑ p, (w p : ℝ≥0∞) * F (n + j p) := by
      have h2 : (H • h) n =
          ∑ p, (w p : ℝ≥0∞) * ∑ j ∈ (c p).support, (c p j : ℝ≥0∞) * F (n + j) := by
        rw [← hFh]
        exact smul_halfLineKernel_meanStep w c hF n
      rw [← congrFun hharm n, h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hj p, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
        Finsupp.single_eq_same, Nat.cast_one, one_mul]
    have hFle : ∀ l, F l ≤ 1 := fun l => by
      simp only [F]; split_ifs
      · exact hh1 _
      · exact zero_le_one
    have hsum : ∑ p, (w p : ℝ≥0∞) * (1 - F (n + j p)) + ∑ p, (w p : ℝ≥0∞) * F (n + j p) = 1 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← mul_add, tsub_add_cancel_of_le (hFle _), mul_one]
      rw [← ENNReal.ofNNReal_finsetSum, sum_interiorWeight Q, ENNReal.coe_one]
    rw [hT, Pi.sub_apply, Pi.one_apply, hHh]
    exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (hHh ▸ hh1 n)) hsum).le
  refine ⟨0, (OrderHom.lfp_le _ hfix 0).trans_lt ?_⟩
  rw [Pi.sub_apply, Pi.one_apply]
  have hpos : 0 < ENNReal.ofReal (1 - s) := ENNReal.ofReal_pos.2 (by linarith)
  calc 1 - h 0 ≤ 1 - ENNReal.ofReal (1 - s) := tsub_le_tsub_left hh0 _
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'

/-- **The killed walk of a degenerate interior dies iff the interior drift is at most zero**, at an
irreducible mean matrix. Here there is one rule per level and `Q` is law-homogeneous. -/
theorem extinctionVector_eq_one_iff_of_degenerate (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) (hdeg : O.IsDegenerateInterior) :
    KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows) O.interiorCount = 1 ↔
      O.interiorDrift Q.rows () ≤ 0 := by
  constructor
  · intro hK
    by_contra hd
    obtain ⟨i, hi⟩ := exists_extinctionVector_lt_one_of_degenerate hdeg (not_le.1 hd)
    rw [hK] at hi
    exact lt_irrefl _ hi
  · intro hd
    obtain ⟨d, hd0, had⟩ := exists_interiorStep_neg_of_isIrreducible hQ hirr
    have hm1 : stepGenFun (O.interiorStep Q.rows) 1 ≤ 1 := by
      rw [stepGenFun_interiorStep, (interiorMean_degenerate hdeg Q).1]
    have hdr : stepDrift (O.interiorStep Q.rows) 1 ≤ 0 := by
      rw [stepDrift_interiorStep_one]; exact hd
    have hzero := harmonicPart_halfLineKernel_one_eq_zero hm1 hdr hd0 had
    funext i
    refine le_antisymm (KilledBranchingWalk.extinctionVector_le_one _ _ (sum_interiorWeight Q) i)
      ?_
    have h1 : 1 ≤ KilledBranchingWalk.extinctionVector (O.interiorWeight Q.rows)
        O.interiorCount i + harmonicPart (halfLineKernel (O.interiorStep Q.rows)) 1 i := by
      rw [NonnegKernel.harmonicPart_apply, ENNReal.add_iInf]
      exact le_iInf fun n => KilledBranchingWalk.one_le_extinctionVector_add
        (sum_interiorWeight Q) n i
    rwa [hzero, Pi.zero_apply, add_zero] at h1

/-- **The finishing criterion at a degenerate interior, and the one failure of "finishes iff
`ρ_glob ≤ 1`"**: on a productive pattern, at a strictly positive law-homogeneous law with an
irreducible mean matrix and every interior production one reference,
(i) the law finishes iff `ρ_loc ≤ 1` and `mp′(1) ≤ 0`;
(ii) "finishes iff `ρ_glob ≤ 1`" holds iff not (`mp′(1) > 0` and `ρ_loc ≤ 1`);
(iii) at `mp′(1) > 0` and `ρ_loc ≤ 1`: `ρ_glob = 1`, `mp_min = 1`, and the law does not finish. -/
theorem isFinishing_oneCounter_of_degenerate (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) (hdeg : O.IsDegenerateInterior)
    (o : ℕ × Unit) :
    ((oneCounter O).IsFinishing Q.rows ↔
        (oneCounter O).localRate Q.rows o ≤ 1 ∧ O.interiorDrift Q.rows () ≤ 0) ∧
      (((oneCounter O).IsFinishing Q.rows ↔ (oneCounter O).globalRate Q.rows o ≤ 1) ↔
        ¬ (0 < O.interiorDrift Q.rows () ∧ (oneCounter O).localRate Q.rows o ≤ 1)) ∧
      (0 < O.interiorDrift Q.rows () → (oneCounter O).localRate Q.rows o ≤ 1 →
        (oneCounter O).globalRate Q.rows o = 1 ∧ O.interiorMeanMin Q.rows () = 1 ∧
          ¬ (oneCounter O).IsFinishing Q.rows) := by
  have hfin : (oneCounter O).IsFinishing Q.rows ↔
      (oneCounter O).localRate Q.rows o ≤ 1 ∧ O.interiorDrift Q.rows () ≤ 0 := by
    rw [isFinishing_oneCounter_iff hG hpos hQ hirr o,
      extinctionVector_eq_one_iff_of_degenerate hQ hirr hdeg]
  have hmean := interiorMean_degenerate hdeg Q
  have hmin_le : O.interiorMeanMin Q.rows () ≤ 1 :=
    (O.interiorMeanMin_le Q.rows () le_rfl).trans hmean.1.le
  have hmin_eq : 0 ≤ O.interiorDrift Q.rows () → O.interiorMeanMin Q.rows () = 1 := fun hd =>
    le_antisymm hmin_le (O.le_interiorMeanMin Q.rows () fun z hz =>
      le_trans (by nlinarith) (hmean.2 z (zero_lt_one.trans_le hz)))
  have hrate := globalRate_oneCounter_eq_max hQ hirr o
  refine ⟨hfin, ?_, fun hd hloc => ?_⟩
  · by_cases hd : O.interiorDrift Q.rows () ≤ 0
    · have : (oneCounter O).globalRate Q.rows o ≤ 1 ↔ (oneCounter O).localRate Q.rows o ≤ 1 := by
        rw [hrate, max_le_iff]
        exact and_iff_left (ENNReal.ofReal_le_one.2 hmin_le)
      simp only [hfin, hd, and_true, this, not_lt.2 hd, false_and, not_false_eq_true]
    · have hd' := not_le.1 hd
      rw [hrate, hmin_eq hd'.le, ENNReal.ofReal_one, max_le_iff]
      simp [hfin, hd, hd']
  · refine ⟨?_, hmin_eq hd.le, fun h => not_le.2 hd (hfin.1 h).2⟩
    rw [hrate, hmin_eq hd.le, ENNReal.ofReal_one]
    exact max_eq_right hloc

end OneCounterPattern

end PricedGrammars

end
