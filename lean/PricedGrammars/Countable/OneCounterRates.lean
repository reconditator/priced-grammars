/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FiniteSetLastExit
public import PricedGrammars.Classical.Probability.GaltonWatson.KilledBranchingWalk
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# One-counter laws at one rule per level: the global rate is the larger of `ρ_loc` and `mp_min`

On a one-counter pattern with one rule per level (index type `Unit`), a law-homogeneous law reads
above the boundary as a branching walk on the levels: an interior production `p` of probability
`Q(p)` puts `c_p(j)` children at the shift `j`. Its *interior step measure* `a_j = Σ_p Q(p) c_p(j)`
has step generating function `mp(𝔷) = Σ_j a_j 𝔷^j` (the interior mean of the pattern), and the mean
matrix between interior rules is the half-line kernel of `a` killed below the boundary. This module
proves that at an irreducible mean matrix the global rate is
`ρ_glob = max(ρ_loc, mp_min)`, `mp_min = inf_{𝔷 ≥ 1} mp(𝔷)`: the paths that avoid the boundary grow
at the rate `mp_min` (the row growth rate of the half-line kernel), and a path from a rule splits
at its last visit to the finitely many boundary rules.

## Main definitions

* `OneCounterPattern.interiorWeight`, `OneCounterPattern.interiorCount` — the interior row as
  offspring probabilities, and the shifts of the references of an interior production.
* `OneCounterPattern.interiorStep` — the interior step measure `a_j = Σ_p Q(p) c_p(j)`.
* `OneCounterPattern.interiorRule`, `OneCounterPattern.boundaryRules` — the interior rule
  `R_{n_∂ + i}` and the finite set of boundary rules.

## Main results

* `OneCounterPattern.stepGenFun_interiorStep`, `OneCounterPattern.stepDrift_interiorStep_one`,
  `OneCounterPattern.ofReal_interiorMeanMin` — the step generating function of the interior step
  measure is `mp`, its drift at `1` is `mp′(1)`, and `mp_min` is the infimum of `mp` over `𝔷 ≥ 1`
  read in `[0, ∞]`.
* `OneCounterPattern.meanMatrix_interior_apply` — at a law-homogeneous law, the mean matrix at an
  interior rule `R_n` is `M(R_n, R_m) = a_{m − n}`.
* `OneCounterPattern.taboo_pow_smul_interiorRule` — the mean matrix with the transitions into the
  boundary deleted acts on the interior rules as the half-line kernel of `a`.
* `OneCounterPattern.exists_interiorStep_pos_of_isIrreducible`,
  `OneCounterPattern.exists_interiorStep_neg_of_isIrreducible` — at an irreducible mean matrix the
  interior has a step up and a step down of positive mass.
* `OneCounterPattern.globalRate_oneCounter_eq_max` — law-homogeneous, irreducible mean matrix, one
  rule per level: `ρ_glob(o) = max(ρ_loc(o), mp_min)` at every rule `o`.
* `OneCounterPattern.hasFiniteProductions` — the skeleton of a one-counter pattern has finitely many
  productions at every rule; this one statement is for every index type.

## Modeling decisions

* **One rule per level.** The index type is `Unit`: with several rules per level `mp` is a matrix
  over the indices and `mp_min` is not a number; the scalar series of the pattern are read at the
  index `()`.
* **The law enters through its rows.** The interior weights are the interior row of the law
  (finite, as every entry of a law is at most one); `mp`, `mp_min` and the drift are the pattern's
  `OneCounterPattern.interiorMean`, `OneCounterPattern.interiorMeanMin`,
  `OneCounterPattern.interiorDrift`, read in `[0, ∞]` through `ENNReal.ofReal`.
* **No nondegeneracy.** The rate formula holds at a degenerate interior (every interior production
  with exactly one reference) as well: nothing in the proof reads the number of references.

## Scope

* One rule per level only, `OneCounterPattern.hasFiniteProductions` apart; the several-rule form
  (the Perron root of the matrix over the indices in place of `mp`) is not built.
* The law is law-homogeneous and its mean matrix irreducible; the boundary rows are free.
* The block rate is `mp_min` wherever `mp_min ≥ ρ_loc`
  (`OneCounterPattern.blockGrowthRate_eq_ofReal_interiorMeanMin`, proved in another module).

## Tags

one-counter pattern, global rate, local rate, branching random walk, half-line, last exit
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter NonnegKernel

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable (O : OneCounterPattern.{u} Unit)

/-! ### The interior step measure -/

/-- **The interior weights** of a row function at one rule per level: the interior row read as
offspring probabilities (finite entries in `[0, ∞)`). An infinite entry reads `0`; a law has none.
-/
def interiorWeight (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞)
    (p : O.InteriorProduction ()) : ℝ≥0 :=
  (O.interiorRow Q () p).toNNReal

/-- **The interior counts** of an interior production: `c_p(j)` references at the shift `j` (the
index within the level forgotten, there being one). -/
def interiorCount (p : O.InteriorProduction ()) : ℤ →₀ ℕ :=
  (O.interiorMult () p).mapDomain Prod.fst

/-- **The interior step measure** `a_j = Σ_p Q(p)·c_p(j)` of a row function: the mean number of
references at the shift `j` of one interior step. An infinite entry of the row is read as `0`. -/
def interiorStep (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) : ℤ →₀ ℝ≥0 :=
  KilledBranchingWalk.meanStep (O.interiorWeight Q) O.interiorCount

/-- **The interior rule** `R_{n_∂ + i}`: the position `i` of the walk above the boundary. -/
def interiorRule (i : ℕ) : ℕ × Unit := (i + O.nBd, ())

/-- **The boundary rules** `R_n`, `n < n_∂`. -/
def boundaryRules : Finset (ℕ × Unit) :=
  (Finset.range O.nBd).map ⟨fun n => (n, ()), fun _ _ h => by simpa using h⟩

variable {O}

theorem fst_injective_unit : Function.Injective (Prod.fst : ℤ × Unit → ℤ) :=
  fun _ _ h => Prod.ext h (Subsingleton.elim _ _)

theorem interiorCount_apply (p : O.InteriorProduction ()) (j : ℤ) :
    O.interiorCount p j = O.interiorMult () p (j, ()) :=
  Finsupp.mapDomain_apply fst_injective_unit _ (j, ())

theorem interiorRule_injective : Function.Injective O.interiorRule := by
  intro i k h
  simpa [interiorRule] using h

theorem mem_boundaryRules {S : ℕ × Unit} : S ∈ O.boundaryRules ↔ S.1 < O.nBd := by
  obtain ⟨n, ⟨⟩⟩ := S
  simp only [boundaryRules, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨a, h, he⟩ => ?_, fun h => ⟨n, h, rfl⟩⟩
  have : a = n := congrArg Prod.fst he
  exact this ▸ h

theorem interiorRule_notMem_boundaryRules (i : ℕ) : O.interiorRule i ∉ O.boundaryRules := by
  rw [mem_boundaryRules]
  simp [interiorRule]

/-- A rule outside the boundary is an interior rule. -/
theorem exists_interiorRule_eq {S : ℕ × Unit} (hS : O.nBd ≤ S.1) :
    ∃ i, O.interiorRule i = S := by
  obtain ⟨n, ⟨⟩⟩ := S
  exact ⟨n - O.nBd, by simp only [interiorRule]; congr 1; simp at hS; omega⟩

theorem coe_interiorWeight (Q : (oneCounter O).ProperLaw) (p : O.InteriorProduction ()) :
    (O.interiorWeight Q.rows p : ℝ≥0∞) = O.interiorRow Q.rows () p :=
  ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)

/-- The entries of the interior step measure of a law, in `[0, ∞]`. -/
theorem coe_interiorStep_apply (Q : (oneCounter O).ProperLaw) (j : ℤ) :
    (O.interiorStep Q.rows j : ℝ≥0∞) =
      ∑ p, O.interiorRow Q.rows () p * (O.interiorMult () p (j, ()) : ℝ≥0∞) := by
  rw [interiorStep, KilledBranchingWalk.meanStep_apply, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.coe_mul, coe_interiorWeight, interiorCount_apply]
  simp

/-- **The step generating function of the interior step measure is `mp`.** -/
theorem stepGenFun_interiorStep (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (z : ℝ) :
    stepGenFun (O.interiorStep Q) z = O.interiorMean Q () z := by
  rw [stepGenFun_apply, interiorStep,
    ← KilledBranchingWalk.sum_mul_sum_eq_sum_meanStep _ _ fun j => z ^ j]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interiorWeight, ENNReal.coe_toNNReal_eq_toReal, shiftPolynomial]
  congr 1
  change (O.interiorCount p).sum (fun j k => (k : ℝ) * z ^ j) =
    (O.interiorMult () p).sum fun y k => (k : ℝ) * z ^ y.1
  rw [interiorCount, Finsupp.sum_mapDomain_index_inj fst_injective_unit]

/-- **The drift of the interior step measure at `1` is the interior drift `mp′(1)`.** -/
theorem stepDrift_interiorStep_one (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) :
    stepDrift (O.interiorStep Q) 1 = O.interiorDrift Q () := by
  have h := KilledBranchingWalk.sum_mul_sum_eq_sum_meanStep (O.interiorWeight Q)
    O.interiorCount fun j => (j : ℝ)
  rw [stepDrift_apply, interiorStep]
  simp only [one_zpow, mul_one]
  rw [show ∑ j ∈ (KilledBranchingWalk.meanStep (O.interiorWeight Q) O.interiorCount).support,
      (j : ℝ) * (KilledBranchingWalk.meanStep (O.interiorWeight Q) O.interiorCount j : ℝ) =
      ∑ j ∈ (KilledBranchingWalk.meanStep (O.interiorWeight Q) O.interiorCount).support,
      (KilledBranchingWalk.meanStep (O.interiorWeight Q) O.interiorCount j : ℝ) * j from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interiorWeight, ENNReal.coe_toNNReal_eq_toReal]
  congr 1
  change (O.interiorCount p).sum (fun j k => (k : ℝ) * j) =
    (O.interiorMult () p).sum fun y k => (k : ℝ) * y.1
  rw [interiorCount, Finsupp.sum_mapDomain_index_inj fst_injective_unit]

/-- **`mp_min` read in `[0, ∞]`**: `ofReal mp_min = inf_{𝔷 ≥ 1} ofReal mp(𝔷)`. -/
theorem ofReal_interiorMeanMin (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) :
    ENNReal.ofReal (O.interiorMeanMin Q ()) =
      ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun (O.interiorStep Q) z) := by
  have : Nonempty (Set.Ici (1 : ℝ)) := ⟨⟨1, Set.mem_Ici.2 le_rfl⟩⟩
  simp_rw [stepGenFun_interiorStep]
  exact Monotone.map_ciInf_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    ENNReal.ofReal_mono ⟨0, by
      rintro _ ⟨w, rfl⟩
      exact O.interiorMean_nonneg Q () (zero_lt_one.trans_le w.2)⟩

/-! ### The mean matrix above the boundary -/

variable {Q : (oneCounter O).ProperLaw}

/-- **The mean matrix at an interior rule** of a law-homogeneous law at one rule per level:
`M(R_n, R_m) = a_{m − n}` for `n ≥ n_∂`. -/
theorem meanMatrix_interior_apply (hQ : O.IsLawHomogeneous Q) {n : ℕ} (hn : O.nBd ≤ n)
    (T : ℕ × Unit) :
    (oneCounter O).meanMatrix Q.rows (n, ()) T = O.interiorStep Q.rows ((T.1 : ℤ) - n) := by
  rw [meanMatrix_apply, ← (O.interiorEquiv hn ()).tsum_eq, tsum_fintype, coe_interiorStep_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interiorEquiv_apply]
  rw [hQ n hn () p, mult_interiorProd_apply]

/-- **Between interior rules the mean matrix is the half-line kernel** of the interior step measure.
Here there is one rule per level and the law is law-homogeneous. -/
theorem meanMatrix_interiorRule (hQ : O.IsLawHomogeneous Q) (i k : ℕ) :
    (oneCounter O).meanMatrix Q.rows (O.interiorRule i) (O.interiorRule k) =
      halfLineKernel (O.interiorStep Q.rows) i k := by
  rw [interiorRule, meanMatrix_interior_apply hQ (Nat.le_add_left _ _), halfLineKernel_apply]
  congr 2
  simp [interiorRule]

/-- One step of the mean matrix with the transitions into the boundary deleted, at an interior rule:
the half-line kernel acting on the interior values. Here there is one rule per level and the law is
law-homogeneous. -/
theorem taboo_smul_interiorRule (hQ : O.IsLawHomogeneous Q) (f : ℕ × Unit → ℝ≥0∞) (i : ℕ) :
    (taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules • f) (O.interiorRule i) =
      (halfLineKernel (O.interiorStep Q.rows) • fun k => f (O.interiorRule k)) i := by
  rw [smul_apply, smul_apply, ← interiorRule_injective.tsum_eq (f := fun T =>
    taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules (O.interiorRule i) T * f T)]
  swap
  · intro T hT
    by_contra hr
    apply hT
    have hB : T ∈ (O.boundaryRules : Set (ℕ × Unit)) := by
      rw [Finset.mem_coe, mem_boundaryRules]
      by_contra h
      exact hr (exists_interiorRule_eq (not_lt.1 h))
    simp only [Function.mem_support, taboo_apply_of_mem _ hB, zero_mul, ne_eq,
      not_true_eq_false] at hT
  · refine tsum_congr fun k => ?_
    simp only [taboo, Set.indicator_of_mem (show O.interiorRule k ∈
      (↑O.boundaryRules : Set (ℕ × Unit))ᶜ from interiorRule_notMem_boundaryRules k),
      meanMatrix_interiorRule hQ]

/-- **The boundary-avoiding mean matrix at the interior rules is the half-line kernel**:
`(M_{∖∂}^n f)(R_{n_∂+i}) = (H^n (f ∘ R_{n_∂+·}))(i)`. Here there is one rule per level and the law
is law-homogeneous. -/
theorem taboo_pow_smul_interiorRule (hQ : O.IsLawHomogeneous Q) (n : ℕ)
    (f : ℕ × Unit → ℝ≥0∞) (i : ℕ) :
    (taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules ^ n • f) (O.interiorRule i) =
      (halfLineKernel (O.interiorStep Q.rows) ^ n • fun k => f (O.interiorRule k)) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul _ n f).2, (pow_succ_smul _ n _).2, taboo_smul_interiorRule hQ]
    simp only [ih]

/-- **The interior walk bounds the generation means from below**: `(H^n 𝟙)(i) ≤ (M^n 𝟙)(R_{n_∂+i})`.
Here there is one rule per level and the law is law-homogeneous. -/
theorem pow_halfLineKernel_smul_one_le (hQ : O.IsLawHomogeneous Q) (n i : ℕ) :
    (halfLineKernel (O.interiorStep Q.rows) ^ n • fun _ => (1 : ℝ≥0∞)) i ≤
      ((oneCounter O).meanMatrix Q.rows ^ n • fun _ => (1 : ℝ≥0∞)) (O.interiorRule i) := by
  rw [← taboo_pow_smul_interiorRule hQ n (fun _ => 1) i]
  exact smul_mono_left (pow_le_pow_of_le (taboo_le _ _) n) _ _

/-- The row growth rate of the interior walk is at most the global rate at an interior rule. Here
there is one rule per level and the law is law-homogeneous. -/
theorem rowGrowthRate_halfLineKernel_le_globalRate (hQ : O.IsLawHomogeneous Q) (i : ℕ) :
    rowGrowthRate (halfLineKernel (O.interiorStep Q.rows)) i ≤
      (oneCounter O).globalRate Q.rows (O.interiorRule i) :=
  limsup_le_limsup (Eventually.of_forall fun n =>
    ENNReal.rpow_le_rpow (pow_halfLineKernel_smul_one_le hQ n i) (by positivity))

/-! ### Steps up and down at an irreducible mean matrix -/

/-- A nonzero entry of the mean matrix comes from a production of positive mass referencing the
target. -/
theorem exists_rows_ne_zero_of_meanMatrix_ne_zero {S T : ℕ × Unit}
    (h : (oneCounter O).meanMatrix Q.rows S T ≠ 0) :
    ∃ s, Q.rows S s ≠ 0 ∧ (oneCounter O).mult S s T ≠ 0 := by
  rw [meanMatrix_apply] at h
  obtain ⟨s, hs⟩ : ∃ s, Q.rows S s * ((oneCounter O).mult S s T : ℝ≥0∞) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (ENNReal.tsum_eq_zero.2 hc)
  exact ⟨s, left_ne_zero_of_mul hs, by exact_mod_cast right_ne_zero_of_mul hs⟩

/-- The boundary references lie at bounded levels. Here there is one rule per level. -/
theorem exists_boundary_level_le :
    ∃ L : ℕ, ∀ n < O.nBd, ∀ (b : O.BoundaryProduction n ()) (S : ℕ × Unit),
      O.boundaryMult n () b S ≠ 0 → S.1 ≤ L := by
  have hfin : (⋃ n : Fin O.nBd, ⋃ b : O.BoundaryProduction n (),
      (((O.boundaryMult n () b).support.image Prod.fst : Finset ℕ) : Set ℕ)).Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Finset.finite_toSet _
  obtain ⟨L, hL⟩ := hfin.bddAbove
  refine ⟨L, fun n hn b S hS => hL ?_⟩
  simp only [Set.mem_iUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finsupp.mem_support_iff]
  exact ⟨⟨n, hn⟩, b, S, hS, rfl⟩

theorem level_le_of_meanMatrix_ne_zero_of_lt {L : ℕ}
    (hL : ∀ n < O.nBd, ∀ (b : O.BoundaryProduction n ()) (S : ℕ × Unit),
      O.boundaryMult n () b S ≠ 0 → S.1 ≤ L) {S T : ℕ × Unit} (hS : S.1 < O.nBd)
    (h : (oneCounter O).meanMatrix Q.rows S T ≠ 0) : T.1 ≤ L := by
  obtain ⟨⟨s, hs⟩, -, hb⟩ := exists_rows_ne_zero_of_meanMatrix_ne_zero h
  rcases s with b | p
  · exact hL S.1 hS b T hb
  · exact absurd (hs.2 hS) (by simp)

/-- **Irreducibility forces an interior step up** of positive mass: `a_u ≠ 0` for some `u > 0`. Here
there is one rule per level, the law is law-homogeneous and its mean matrix is irreducible. -/
theorem exists_interiorStep_pos_of_isIrreducible (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    ∃ u : ℕ, 0 < u ∧ O.interiorStep Q.rows u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨L, hL⟩ := O.exists_boundary_level_le
  set N := max L O.nBd
  have key : ∀ T, Relation.TransGen (fun a b => (oneCounter O).meanMatrix Q.rows a b ≠ 0)
      ((0 : ℕ), ()) T → T.1 ≤ N := by
    have step : ∀ S T : ℕ × Unit, S.1 ≤ N → (oneCounter O).meanMatrix Q.rows S T ≠ 0 →
        T.1 ≤ N := by
      intro S T hS h
      by_cases hSb : S.1 < O.nBd
      · exact (level_le_of_meanMatrix_ne_zero_of_lt hL hSb h).trans (le_max_left _ _)
      · obtain ⟨n, ⟨⟩⟩ := S
        rw [meanMatrix_interior_apply hQ (not_lt.1 hSb)] at h
        have : ((T.1 : ℤ) - n) ≤ 0 := by
          by_contra hpos
          exact (ENNReal.coe_ne_zero.1 h) (by
            have := hcon ((T.1 : ℤ) - n).toNat (by omega)
            rwa [Int.toNat_of_nonneg (by omega)] at this)
        exact le_trans (by simp at hS ⊢; omega) hS
    intro T hT
    induction hT with
    | single h => exact step _ _ (by simp) h
    | tail _ h ih => exact step _ _ ih h
  have := key _ (hirr ((0 : ℕ), ()) (N + 1, ()))
  simp at this

/-- **Irreducibility forces an interior step down** of positive mass: `a_{−d} ≠ 0` for some `d > 0`.
Here there is one rule per level, the law is law-homogeneous and its mean matrix is irreducible. -/
theorem exists_interiorStep_neg_of_isIrreducible (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    ∃ d : ℕ, 0 < d ∧ O.interiorStep Q.rows (-(d : ℤ)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ T, Relation.TransGen (fun a b => (oneCounter O).meanMatrix Q.rows a b ≠ 0)
      (O.nBd, ()) T → O.nBd ≤ T.1 := by
    have step : ∀ S T : ℕ × Unit, O.nBd ≤ S.1 → (oneCounter O).meanMatrix Q.rows S T ≠ 0 →
        O.nBd ≤ T.1 := by
      intro S T hS h
      obtain ⟨n, ⟨⟩⟩ := S
      rw [meanMatrix_interior_apply hQ hS] at h
      have : 0 ≤ ((T.1 : ℤ) - n) := by
        by_contra hneg
        exact (ENNReal.coe_ne_zero.1 h) (by
          have := hcon (n - T.1) (by omega)
          rwa [show (-((n - T.1 : ℕ) : ℤ)) = (T.1 : ℤ) - n by omega] at this)
      simp at hS
      omega
    intro T hT
    induction hT with
    | single h => exact step _ _ le_rfl h
    | tail _ h ih => exact step _ _ ih h
  have := key _ (hirr (O.nBd, ()) ((0 : ℕ), ()))
  have := O.one_le_nBd
  simp at *
  omega

/-! ### The upper bound by the last exit from the boundary -/

/-- **A one-counter pattern has finitely many productions at every rule**: every rule of its
skeleton has finitely many productions, whatever the index type. -/
theorem hasFiniteProductions.{w, v} {Φ : Type v} (O : OneCounterPattern.{w, v} Φ) :
    (oneCounter O).HasFiniteProductions := fun _ ↦ inferInstance

theorem hasFiniteProductions_oneCounter : (oneCounter O).HasFiniteProductions := fun _
    => inferInstance

theorem stepGenFun_interiorStep_pos (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) {z : ℝ} (hz : 0 < z) :
    0 < stepGenFun (O.interiorStep Q.rows) z := by
  obtain ⟨u, -, hu⟩ := exists_interiorStep_pos_of_isIrreducible hQ hirr
  rw [stepGenFun_apply]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (NNReal.coe_nonneg _) (zpow_pos hz _).le)
    ⟨u, Finsupp.mem_support_iff.2 hu, mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu))
      (zpow_pos hz _)⟩

/-- A finite vector has finite image under the mean matrix on the one-counter pattern (finitely many
productions at every rule). -/
theorem meanMatrix_smul_ne_top {f : ℕ × Unit → ℝ≥0∞} (hf : ∀ S, f S ≠ ⊤) (R : ℕ × Unit) :
    ((oneCounter O).meanMatrix Q.rows • f) R ≠ ⊤ := by
  rw [meanMatrix_smul_apply]
  have : Fintype ((oneCounter O).Production R) := Fintype.ofFinite _
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hf S))

/-- **The boundary-avoiding paths grow at most at the rate `mp(𝔷)`**, at every `𝔷 ≥ 1` and every
start. Here `(oneCounter O).meanMatrix Q.rows` is irreducible and the rows of `Q` are the same at
every interior level. -/
theorem coeffGrowthRate_tabooSetRowSumSeries_le (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) {z : ℝ} (hz : 1 ≤ z)
    (x : ℕ × Unit) :
    PowerSeries.coeffGrowthRate (tabooSetRowSumSeries ((oneCounter O).meanMatrix Q.rows)
      O.boundaryRules x) ≤ ENNReal.ofReal (stepGenFun (O.interiorStep Q.rows) z) := by
  set M := (oneCounter O).meanMatrix Q.rows
  set r := ENNReal.ofReal (stepGenFun (O.interiorStep Q.rows) z)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hr0 : r ≠ 0 := by
    simpa [r] using stepGenFun_interiorStep_pos hQ hirr hz0
  have hrT : r ≠ ⊤ := ENNReal.ofReal_ne_top
  set e : ℕ × Unit → ℝ≥0∞ := fun T => ENNReal.ofReal (z ^ (T.1 - O.nBd))
  have he : ∀ T, e T ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  set D : ℝ≥0∞ := O.boundaryRules.sup fun T => (M • e) T
  have hD : D ≠ ⊤ := by
    simp only [D, ne_eq, Finset.sup_eq_top_iff, not_exists, not_and]
    exact fun T _ => meanMatrix_smul_ne_top he T
  set C : ℝ≥0∞ := max 1 (D / r)
  set g : ℕ × Unit → ℝ≥0∞ := fun T => if T.1 < O.nBd then C else e T
  have hCT : C ≠ ⊤ := max_ne_top ENNReal.one_ne_top (ENNReal.div_ne_top hD hr0)
  have hgT : ∀ T, g T ≠ ⊤ := fun T => by
    simp only [g]; split_ifs
    · exact hCT
    · exact he T
  have hg1 : ∀ T, 1 ≤ g T := fun T => by
    simp only [g]; split_ifs
    · exact le_max_left _ _
    · exact ENNReal.one_le_ofReal.2 (one_le_pow₀ hz)
  have hge : ∀ i, g (O.interiorRule i) = expTest z i := fun i => by
    simp [g, interiorRule, e, expTest_natCast]
  have hstep : taboo M O.boundaryRules • g ≤ r • g := by
    intro T
    by_cases hT : T.1 < O.nBd
    · have h1 : (taboo M O.boundaryRules • g) T ≤ (M • e) T := by
        rw [smul_apply, smul_apply]
        refine ENNReal.tsum_le_tsum fun U => ?_
        by_cases hU : U ∈ (O.boundaryRules : Set (ℕ × Unit))
        · simp [taboo_apply_of_mem _ hU]
        · have hU' : ¬ U.1 < O.nBd := by
            rwa [Finset.mem_coe, mem_boundaryRules] at hU
          simp only [taboo, Set.indicator_of_mem (Set.mem_compl hU), g, if_neg hU', le_refl]
      have h2 : (M • e) T ≤ D :=
        Finset.le_sup (f := fun T => (M • e) T) (mem_boundaryRules.2 hT)
      calc (taboo M O.boundaryRules • g) T ≤ D := h1.trans h2
        _ = r * (D / r) := (ENNReal.mul_div_cancel hr0 hrT).symm
        _ ≤ r * g T := by
          gcongr
          simp only [g, if_pos hT]
          exact le_max_right _ _
        _ = (r • g) T := rfl
    · obtain ⟨i, rfl⟩ := exists_interiorRule_eq (not_lt.1 hT)
      rw [taboo_smul_interiorRule hQ, Pi.smul_apply, smul_eq_mul, hge]
      simp_rw [hge]
      exact smul_expTest_le _ hz0 i
  refine PowerSeries.coeffGrowthRate_le_of_coeff_le_mul_pow (hgT x) fun m => ?_
  rw [coeff_tabooSetRowSumSeries]
  calc (taboo M O.boundaryRules ^ m • fun _ => (1 : ℝ≥0∞)) x
      ≤ (taboo M O.boundaryRules ^ m • g) x := smul_mono_right _ hg1 x
    _ ≤ (r ^ m • g) x := pow_smul_le_pow_smul_of_smul_le hstep m x
    _ = g x * r ^ m := by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **The upper bound**: `ρ_glob(o) ≤ max(ρ_loc(o), mp(𝔷))` at every `𝔷 ≥ 1`. Here `(oneCounter
O).meanMatrix Q.rows` is irreducible and the rows of `Q` are the same at every interior level. -/
theorem globalRate_le_max_stepGenFun (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) {z : ℝ} (hz : 1 ≤ z)
    (o : ℕ × Unit) :
    (oneCounter O).globalRate Q.rows o ≤
      max ((oneCounter O).localRate Q.rows o)
        (ENNReal.ofReal (stepGenFun (O.interiorStep Q.rows) z)) := by
  set M := (oneCounter O).meanMatrix Q.rows
  have hfin : ∀ n, (M ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤ :=
    fun n => pow_smul_one_ne_top_of_hasFiniteProductions hasFiniteProductions_oneCounter Q n o
  have hT : ∀ b ∈ O.boundaryRules, ∀ m,
      (taboo M O.boundaryRules ^ m • fun _ => (1 : ℝ≥0∞)) b ≠ ⊤ := fun b _ m =>
    ne_top_of_le_ne_top (pow_smul_one_ne_top_of_hasFiniteProductions hasFiniteProductions_oneCounter
        Q m b)
      (smul_mono_left (pow_le_pow_of_le (taboo_le _ _) m) _ b)
  refine (hirr.rowGrowthRate_le_max_finset O.boundaryRules hfin hT).trans (max_le_max le_rfl ?_)
  exact max_le (coeffGrowthRate_tabooSetRowSumSeries_le hQ hirr hz o)
    (Finset.sup_le fun b _ => coeffGrowthRate_tabooSetRowSumSeries_le hQ hirr hz b)

/-! ### The rate formula -/

/-- **The dial's rate on a one-counter law**: at one rule per level, for a law-homogeneous law whose
mean matrix is irreducible, `ρ_glob(o) = max(ρ_loc(o), mp_min)` at every rule `o`, with
`mp_min = inf_{𝔷 ≥ 1} mp(𝔷)` the least interior mean. No nondegeneracy is assumed. -/
theorem globalRate_oneCounter_eq_max (hQ : O.IsLawHomogeneous Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) (o : ℕ × Unit) :
    (oneCounter O).globalRate Q.rows o =
      max ((oneCounter O).localRate Q.rows o) (ENNReal.ofReal (O.interiorMeanMin Q.rows ())) := by
  rw [ofReal_interiorMeanMin]
  refine le_antisymm ?_ (max_le (convergenceNorm_le_rowGrowthRate _ o) ?_)
  · by_cases h : (oneCounter O).globalRate Q.rows o ≤ (oneCounter O).localRate Q.rows o
    · exact le_max_of_le_left h
    · refine le_max_of_le_right (le_iInf fun z => ?_)
      have := globalRate_le_max_stepGenFun hQ hirr z.2 o
      rcases le_max_iff.1 this with h' | h'
      · exact absurd h' h
      · exact h'
  · rw [← rowGrowthRate_halfLineKernel _ 0, globalRate_eq,
      hirr.rowGrowthRate_eq o (O.interiorRule 0)]
    exact rowGrowthRate_halfLineKernel_le_globalRate hQ 0

end OneCounterPattern

end PricedGrammars

end
