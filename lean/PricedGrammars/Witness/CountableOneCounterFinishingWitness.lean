/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.OneCounterRates
public import PricedGrammars.Witness.CountableOneCounterWalkWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.OneCounterFinishing
import PricedGrammars.Countable.OneCounterLinear

/-!
# Witnesses for the finishing criterion of one-counter laws

One-counter patterns with one rule per level, boundary `n_∂ = 1` and the interior
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at the rows `(u, 1 − u)`; the boundary rule `R_0` has its own list.

* **Productivity cannot be dropped.** `R_0 → ⟨R_1⟩`, interior at `(3/10, 7/10)`: a strictly
  positive, law-homogeneous law with an irreducible mean matrix, a degenerate interior, local rate
  at most one and drift `−2/5`, on a skeleton that is not productive; nothing finishes.
* **Strict positivity cannot be dropped.** The killed-walk pattern `R_0 → ⟨R_1⟩ | a` at the
  boundary row `(1, 0)`, interior at `(3/10, 7/10)`: productive skeleton, irreducible mean matrix,
  local rate at most one, drift `−2/5`, and nothing finishes.
* **The degenerate laws** (interior at `(3/10, 7/10)` or `(7/10, 3/10)`): with the boundary
  `R_0 → ⟨R_1⟩⟨R_1⟩ | a` at `(9/10, 1/10)` and interior `(3/10, 7/10)` the finishing probability at
  `R_0` is `1/9`, the law does not finish at drift `−2/5` (its local rate exceeds one), and
  `63/50 ≤ ρ_loc²`, `ρ_loc ≤ 31/25`, `ρ_glob = ρ_loc`; with the boundary `R_0 → ⟨R_1⟩ | a` at
  `(1/2, 1/2)` and interior `(3/10, 7/10)` the law finishes and `ρ_glob = mp_min = √21/5`; with the
  same boundary and interior `(7/10, 3/10)` the finishing probability at `R_0` is `7/11`,
  `ρ_glob = mp_min = 1`, and the law does not finish.

## Main definitions

* `OneCounterPattern.OneCounterFinishingWitness.pmPattern` — boundary `1`, boundary lists `B n`
  with reference multisets `bb n`, interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`; the killed-walk pattern
  `OneCounterPattern.OneCounterWalkWitness.killedWalkPattern` is one of them.
* `OneCounterPattern.OneCounterFinishingWitness.pmLaw` — boundary rows `r n`, interior rows
  `(u, 1 − u)`.
* `OneCounterPattern.OneCounterFinishingWitness.upPattern`,
  `OneCounterPattern.OneCounterFinishingWitness.doublePattern` — `R_0 → ⟨R_1⟩` and
  `R_0 → ⟨R_1⟩⟨R_1⟩ | a`.

## Main results

* `OneCounterPattern.OneCounterFinishingWitness.productive_needed_witness`
* `OneCounterPattern.OneCounterFinishingWitness.positive_needed_witness`
* `OneCounterPattern.OneCounterFinishingWitness.doubleBoundary_witness` — the first degenerate law.
* `OneCounterPattern.OneCounterFinishingWitness.downDrift_witness` — the finishing one.
* `OneCounterPattern.OneCounterFinishingWitness.upDrift_witness` — the failure case.

## Modeling decisions

* One constructor for the five laws; the killed-walk pattern is literally its instance
  (`OneCounterPattern.OneCounterFinishingWitness.killedWalkPattern_eq`), so no grammar is built a
  second time.
* Rates are bracketed by test functions (`NonnegKernel.convergenceNorm_le_of_smul_le`) and by a
  return mass (`NonnegKernel.pow_apply_self_le_convergenceNorm_pow`); finishing probabilities are
  computed from the two-term recurrence of the interior.

## Scope

* Witnesses only. The local rate of the first degenerate law is bracketed, not computed.

## Tags

one-counter pattern, finishing, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterFinishingWitness

open CountableSkeleton OneCounterWalkWitness

/-! ### The patterns and the laws -/

/-- **The pattern with boundary lists `B n` and the interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`**:
boundary `1`, one rule per level; the boundary production `b` of level `n` has the reference
multiset `bb n b` (levels), read at `n = 0` only. -/
abbrev pmPattern (B : ℕ → Type) [∀ n, Finite (B n)] [∀ n, Nonempty (B n)]
    (bb : ∀ n, B n → ℕ →₀ ℕ) : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction n _ := B n
  InteriorProduction _ := Fin 2
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult n _ p := (bb n p).mapDomain fun m => (m, ())
  interiorMult _ p := Finsupp.single (killedShift p, ()) 1
  neg_nBd_le_shift _ p y hy := by
    rw [Finsupp.single_apply_ne_zero] at hy
    rw [hy.1]
    fin_cases p <;> simp [killedShift]

/-- **The killed-walk pattern is an instance** of `pmPattern`. -/
theorem killedWalkPattern_eq :
    killedWalkPattern = pmPattern (fun _ => Fin 2) KilledLinearWalkWitness.mult := rfl

variable {B : ℕ → Type} [∀ n, Finite (B n)] [∀ n, Nonempty (B n)] {bb : ∀ n, B n → ℕ →₀ ℕ}

/-- The rows of `pmLaw`: `r n` at the boundary, `(u, 1 − u)` in the interior. Here `1 − u` is read
as `0` at `u > 1`. -/
def pmRows (r : ∀ n, PMF (B n)) (u : ℝ≥0) :
    ∀ R, (oneCounter (pmPattern B bb)).Production R → ℝ≥0∞ :=
  fun R s => Sum.elim (fun b => r R.1 b) (fun p => ((![u, 1 - u] : Fin 2 → ℝ≥0) p : ℝ≥0∞)) s.1

theorem tsum_pmRows (r : ∀ n, PMF (B n)) {u : ℝ≥0} (hu : u ≤ 1) (R : ℕ × Unit) :
    ∑' s, pmRows (bb := bb) r u R s = 1 := by
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases hn : n < 1
  · rw [← ((pmPattern B bb).boundaryEquiv hn ()).tsum_eq]
    exact (r n).tsum_coe
  · rw [← ((pmPattern B bb).interiorEquiv (not_lt.1 hn) ()).tsum_eq, tsum_fintype,
      Fin.sum_univ_two]
    change ((u : ℝ≥0∞) + ((1 - u : ℝ≥0) : ℝ≥0∞)) = 1
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hu, ENNReal.coe_one]

/-- **The law** with boundary rows `r n` and interior rows `(u, 1 − u)`. -/
def pmLaw (r : ∀ n, PMF (B n)) (u : ℝ≥0) (hu : u ≤ 1) :
    (oneCounter (pmPattern B bb)).ProperLaw where
  productionLaw R := ⟨pmRows r u R, ENNReal.summable.hasSum_iff.mpr (tsum_pmRows r hu R)⟩

variable {r : ∀ n, PMF (B n)} {u : ℝ≥0} {hu : u ≤ 1}

theorem pmLaw_rows (R : ℕ × Unit) (s : (oneCounter (pmPattern B bb)).Production R) :
    (pmLaw r u hu).rows R s = pmRows r u R s := rfl

theorem isLawHomogeneous_pmLaw : (pmPattern B bb).IsLawHomogeneous (pmLaw r u hu) :=
  fun _ _ _ _ => rfl

theorem isDegenerateInterior_pm : (pmPattern B bb).IsDegenerateInterior := fun _ _ => by
  simp [Finsupp.degree_apply]

theorem isPositiveLaw_pmLaw (hr : ∀ n b, r n b ≠ 0) (h0 : 0 < u) (h1 : u < 1) :
    IsPositiveLaw (pmLaw (bb := bb) r u h1.le) := by
  rintro R ⟨s, hs⟩
  change 0 < pmRows r u R ⟨s, hs⟩
  rcases s with b | p
  · exact pos_iff_ne_zero.2 (hr _ b)
  · fin_cases p
    · simpa [pmRows] using h0
    · simpa [pmRows] using h1

theorem interiorRow_pmLaw_zero :
    (pmPattern B bb).interiorRow (pmLaw r u hu).rows () (0 : Fin 2) = u := rfl

theorem interiorRow_pmLaw_one :
    (pmPattern B bb).interiorRow (pmLaw r u hu).rows () (1 : Fin 2) = ((1 - u : ℝ≥0) : ℝ≥0∞) :=
  rfl

theorem interiorMultAt_pm (n : ℕ) :
    (pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (0 : Fin 2) = Finsupp.single (n + 2, ()) 1 ∧
      (pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (1 : Fin 2) = Finsupp.single (n, ()) 1 := by
  constructor <;> ext ⟨m, ⟨⟩⟩ <;>
    simp only [interiorMultAt_apply, Finsupp.single_apply, Prod.mk.injEq, and_true] <;>
    simp only [killedShift, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [show (1 = (m : ℤ) - ((n + 1 : ℕ) : ℤ)) ↔ (n + 2 = m) by omega]
  · simp only [show (-1 = (m : ℤ) - ((n + 1 : ℕ) : ℤ)) ↔ (n = m) by omega]

theorem coe_interiorStep_pmLaw (j : ℤ) :
    ((pmPattern B bb).interiorStep (pmLaw r u hu).rows j : ℝ≥0∞) =
      (if j = 1 then (u : ℝ≥0∞) else 0) + if j = -1 then ((1 - u : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [coe_interiorStep_apply, Fin.sum_univ_two, interiorRow_pmLaw_zero, interiorRow_pmLaw_one]
  change (u : ℝ≥0∞) * ((Finsupp.single ((1 : ℤ), ()) 1 (j, ()) : ℕ) : ℝ≥0∞) +
    ((1 - u : ℝ≥0) : ℝ≥0∞) * ((Finsupp.single ((-1 : ℤ), ()) 1 (j, ()) : ℕ) : ℝ≥0∞) = _
  by_cases h1 : j = 1
  · subst h1; simp
  · by_cases h2 : j = -1
    · subst h2; simp
    · simp [h1, h2]

/-- The mean matrix one level up and one level down in the interior. Here the law `pmLaw`, on the
pattern `pmPattern`, has interior rows `(u, 1 − u)` with `u ≤ 1`. -/
theorem meanMatrix_pmLaw_succ (n : ℕ) :
    (oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows (n + 1, ()) (n + 2, ()) = u ∧
      (oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows (n + 1, ()) (n, ()) =
        ((1 - u : ℝ≥0) : ℝ≥0∞) := by
  constructor
  · rw [meanMatrix_interior_apply isLawHomogeneous_pmLaw (Nat.le_add_left 1 n),
      coe_interiorStep_pmLaw]
    simp
  · rw [meanMatrix_interior_apply isLawHomogeneous_pmLaw (Nat.le_add_left 1 n),
      coe_interiorStep_pmLaw]
    simp

/-- **The mean matrix acting at an interior rule**:
`(M f)(R_{n+1}) = u f(R_{n+2}) + (1 − u) f(R_n)`. Here the law `pmLaw`, on the pattern `pmPattern`,
has interior rows `(u, 1 − u)` with `u ≤ 1`. -/
theorem meanMatrix_smul_pmLaw_succ (f : ℕ × Unit → ℝ≥0∞) (n : ℕ) :
    ((oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows • f) (n + 1, ()) =
      u * f (n + 2, ()) + ((1 - u : ℝ≥0) : ℝ≥0∞) * f (n, ()) := by
  rw [meanMatrix_smul_apply,
    ← ((pmPattern B bb).interiorEquiv (Nat.le_add_left 1 n) ()).tsum_eq, tsum_fintype,
    Fin.sum_univ_two]
  change (u : ℝ≥0∞) * ∑ S ∈ ((pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (0 : Fin 2)).support,
      (((pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (0 : Fin 2)) S : ℝ≥0∞) * f S +
    ((1 - u : ℝ≥0) : ℝ≥0∞) *
      ∑ S ∈ ((pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (1 : Fin 2)).support,
      (((pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (1 : Fin 2)) S : ℝ≥0∞) * f S = _
  rw [(interiorMultAt_pm n).1, (interiorMultAt_pm n).2]
  simp

/-- **The tree system at an interior rule**: `T(s)(R_{n+1}) = u s(R_{n+2}) + (1 − u) s(R_n)`. Here
the law `pmLaw`, on the pattern `pmPattern`, has interior rows `(u, 1 − u)` with `u ≤ 1`. -/
theorem generatingMap_pmLaw_succ (s : ℕ × Unit → ℝ≥0∞) (n : ℕ) :
    (oneCounter (pmPattern B bb)).generatingMap (pmLaw r u hu).rows s (n + 1, ()) =
      u * s (n + 2, ()) + ((1 - u : ℝ≥0) : ℝ≥0∞) * s (n, ()) := by
  rw [generatingMap_apply,
    ← ((pmPattern B bb).interiorEquiv (Nat.le_add_left 1 n) ()).tsum_eq, tsum_fintype,
    Fin.sum_univ_two]
  change (u : ℝ≥0∞) * ((pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (0 : Fin 2)).prod
      (fun S k => s S ^ k) +
    ((1 - u : ℝ≥0) : ℝ≥0∞) * ((pmPattern B bb).interiorMultAt (n + 1) (φ := ()) (1 : Fin 2)).prod
      (fun S k => s S ^ k) = _
  rw [(interiorMultAt_pm n).1, (interiorMultAt_pm n).2]
  simp

/-- A kernel on the levels with every step up and every step down nonzero is irreducible. -/
theorem isIrreducible_of_adjacent {K : NonnegKernel (ℕ × Unit)}
    (hup : ∀ n, K (n, ()) (n + 1, ()) ≠ 0) (hdn : ∀ n, K (n + 1, ()) (n, ()) ≠ 0) :
    K.IsIrreducible := by
  have up : ∀ n k, Relation.TransGen (fun a b => K a b ≠ 0) (n, ()) (n + k + 1, ()) := by
    intro n k
    induction k with
    | zero => exact .single (hup n)
    | succ k ih => exact .tail ih (by simpa [add_assoc] using hup (n + k + 1))
  have dn : ∀ n k, Relation.TransGen (fun a b => K a b ≠ 0) (n + k + 1, ()) (n, ()) := by
    intro n k
    induction k with
    | zero => exact .single (hdn n)
    | succ k ih => exact .head (by simpa [add_assoc] using hdn (n + k + 1)) ih
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact up i k
  · exact .trans (up i 0) (dn i 0)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact dn j k

theorem isIrreducible_pmLaw (h0 : u ≠ 0) (h1 : u < 1)
    (hb : (oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows (0, ()) (1, ()) ≠ 0) :
    ((oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows).IsIrreducible := by
  refine isIrreducible_of_adjacent (fun n => ?_) fun n => ?_
  · rcases n with _ | n
    · exact hb
    · rw [(meanMatrix_pmLaw_succ n).1]; exact_mod_cast h0
  · rw [(meanMatrix_pmLaw_succ n).2]
    exact_mod_cast (tsub_pos_of_lt h1).ne'

theorem interiorDrift_pmLaw :
    (pmPattern B bb).interiorDrift (pmLaw r u hu).rows () = 2 * (u : ℝ) - 1 := by
  simp only [interiorDrift, Fin.sum_univ_two, interiorRow_pmLaw_zero, interiorRow_pmLaw_one,
    ENNReal.coe_toReal, NNReal.coe_sub hu, NNReal.coe_one]
  simp [killedShift]
  ring

theorem interiorMean_pmLaw {z : ℝ} :
    (pmPattern B bb).interiorMean (pmLaw r u hu).rows () z = u * z + (1 - u) * z⁻¹ := by
  simp only [interiorMean, Fin.sum_univ_two, interiorRow_pmLaw_zero, interiorRow_pmLaw_one,
    shiftPolynomial, ENNReal.coe_toReal, NNReal.coe_sub hu, NNReal.coe_one]
  simp [killedShift]

/-! ### The boundary rule `R_0` -/

theorem three_tenths_le_one : (3 / 10 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]; norm_num

theorem fst_mk_injective : Function.Injective fun m : ℕ => (m, ()) :=
  fun _ _ h => by simpa using h

/-- The mean matrix from `R_0`: `M(R_0, R_m) = Σ_b r_0(b)·c_b(m)`. Here the law is `pmLaw` on the
pattern `pmPattern`, `r_0` is its boundary row at `R_0` and `c_b(m)` the number of references of its
production `b` to `R_m`. -/
theorem meanMatrix_pmLaw_zero (m : ℕ) :
    (oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows (0, ()) (m, ()) =
      ∑' b, r 0 b * (bb 0 b m : ℝ≥0∞) := by
  rw [meanMatrix_apply, ← ((pmPattern B bb).boundaryEquiv (n := 0) zero_lt_one ()).tsum_eq]
  refine tsum_congr fun b => ?_
  change r 0 b * ((((bb 0 b).mapDomain fun m => (m, ())) (m, ()) : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.mapDomain_apply fst_mk_injective]

/-- The mean matrix acting at `R_0`. Here the law `pmLaw`, on the pattern `pmPattern`, has boundary
rows `r n` and interior rows `(u, 1 − u)` with `u ≤ 1`. -/
theorem meanMatrix_smul_pmLaw_zero (f : ℕ × Unit → ℝ≥0∞) :
    ((oneCounter (pmPattern B bb)).meanMatrix (pmLaw r u hu).rows • f) (0, ()) =
      ∑' b, r 0 b * ∑ m ∈ (bb 0 b).support, (bb 0 b m : ℝ≥0∞) * f (m, ()) := by
  rw [meanMatrix_smul_apply, ← ((pmPattern B bb).boundaryEquiv (n := 0) zero_lt_one ()).tsum_eq]
  refine tsum_congr fun b => ?_
  change r 0 b * ((bb 0 b).mapDomain fun m => (m, ())).sum (fun S k => (k : ℝ≥0∞) * f S) = _
  rw [Finsupp.sum_mapDomain_index_inj fst_mk_injective]
  rfl

/-- The tree system at `R_0`. Here the law `pmLaw`, on the pattern `pmPattern`, has boundary rows
`r n` and interior rows `(u, 1 − u)` with `u ≤ 1`.
-/
theorem generatingMap_pmLaw_zero (s : ℕ × Unit → ℝ≥0∞) :
    (oneCounter (pmPattern B bb)).generatingMap (pmLaw r u hu).rows s (0, ()) =
      ∑' b, r 0 b * (bb 0 b).prod fun m k => s (m, ()) ^ k := by
  rw [generatingMap_apply, ← ((pmPattern B bb).boundaryEquiv (n := 0) zero_lt_one ()).tsum_eq]
  refine tsum_congr fun b => ?_
  change r 0 b * ((bb 0 b).mapDomain fun m => (m, ())).prod (fun S k => s S ^ k) = _
  rw [Finsupp.prod_mapDomain_index_inj fst_mk_injective]

theorem refsBoundedBy_one_pm (h : ∀ n b, (bb n b).degree ≤ 1) :
    (oneCounter (pmPattern B bb)).RefsBoundedBy 1 := by
  rintro ⟨n, ⟨⟩⟩ ⟨s, hs⟩
  rcases s with b | p
  · change ((bb n b).mapDomain fun m => (m, ())).sum (fun _ k => k) ≤ 1
    rw [Finsupp.sum_mapDomain_index_inj fst_mk_injective]
    have := h n b
    rwa [Finsupp.degree_apply] at this
  · change ((pmPattern B bb).interiorMultAt n p).sum (fun _ k => k) ≤ 1
    have h2 := (pmPattern B bb).sum_interiorMultAt (n := n)
      (Nat.one_le_iff_ne_zero.2 (by simpa using hs)) p (fun _ => 1)
    simp only [mul_one] at h2
    have h3 : (((pmPattern B bb).interiorMultAt n p).sum (fun _ k => k) : ℝ≥0∞) = 1 := by
      rw [Finsupp.sum]
      push_cast
      rw [h2]
      simp
    exact_mod_cast h3.le

/-! ### Productivity and strict positivity cannot be dropped -/

/-- **`R_0 → ⟨R_1⟩`** with the interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`: no terminal production. -/
abbrev upPattern : OneCounterPattern.{0} Unit :=
  pmPattern (fun _ => Unit) fun _ _ => Finsupp.single 1 1

/-- The law `1` at `R_0`, `(3/10, 7/10)` in the interior. -/
def upLaw : (oneCounter upPattern).ProperLaw :=
  pmLaw (fun _ => PMF.pure ()) (3 / 10) three_tenths_le_one

/-- **Productivity cannot be dropped from the finishing criterion**: on `R_0 → ⟨R_1⟩`,
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at `(3/10, 7/10)` the law is strictly positive and law-homogeneous
with an irreducible mean matrix, the interior is degenerate, `ρ_loc ≤ 1` at every rule and the
drift is `−2/5`; the skeleton is not productive and the finishing probabilities are zero. -/
theorem productive_needed_witness :
    ¬ (oneCounter upPattern).Productive ∧ IsPositiveLaw upLaw ∧
      upPattern.IsLawHomogeneous upLaw ∧
      ((oneCounter upPattern).meanMatrix upLaw.rows).IsIrreducible ∧
      upPattern.IsDegenerateInterior ∧ (∀ o, (oneCounter upPattern).localRate upLaw.rows o ≤ 1) ∧
      upPattern.interiorDrift upLaw.rows () = -2 / 5 ∧
      (oneCounter upPattern).extinctionVector upLaw.rows = 0 := by
  have hq : (oneCounter upPattern).extinctionVector upLaw.rows = 0 := by
    refine extinctionVector_eq_zero_of_mult_ne_zero fun R ⟨s, hs⟩ _ => ?_
    rcases s with b | p
    · change (Finsupp.single 1 1 : ℕ →₀ ℕ).mapDomain (fun m => (m, ())) ≠ 0
      simp
    · intro h0
      have := congrArg (fun f : (ℕ × Unit) →₀ ℕ => f.degree) h0
      have h1 := (isDegenerateInterior_pm (B := fun _ => Unit)
        (bb := fun _ _ => Finsupp.single 1 1)) () p
      have h2 := (pmPattern (fun _ => Unit) fun _ _ => Finsupp.single 1 1).sum_interiorMultAt
        (n := R.1) (Nat.one_le_iff_ne_zero.2 (by simpa using hs)) p (fun _ => 1)
      simp only [mul_one] at h2
      change ((pmPattern (fun _ => Unit) fun _ _ => Finsupp.single 1 1).interiorMultAt R.1 p) = 0
        at h0
      rw [h0] at h2
      rw [Finsupp.degree_apply] at h1
      simp only [Finsupp.support_zero, Finset.sum_empty] at h2
      have : ((∑ y ∈ (Finsupp.single ((killedShift p), ()) 1 : ℤ × Unit →₀ ℕ).support,
        (Finsupp.single ((killedShift p), ()) 1 : ℤ × Unit →₀ ℕ) y : ℕ) : ℝ≥0∞) = 1 := by
        exact_mod_cast h1
      push_cast at this
      rw [← h2] at this
      exact zero_ne_one this
  have hpos : IsPositiveLaw upLaw :=
    isPositiveLaw_pmLaw (fun _ _ => by simp) (by norm_num) (by norm_num)
  refine ⟨fun hG => ?_, hpos, isLawHomogeneous_pmLaw, isIrreducible_pmLaw (by norm_num)
    (by norm_num) ?_, isDegenerateInterior_pm,
    localRate_le_one_of_refsBoundedBy_one (refsBoundedBy_one_pm fun _ _ => by simp) upLaw,
    ?_, hq⟩
  · have := extinctionVector_pos (Q := upLaw.rows) (fun R p => (hpos R p).ne') (hG (0, ()))
    rw [hq] at this
    exact lt_irrefl _ this
  · rw [meanMatrix_pmLaw_zero]
    simp
  · simp only [upLaw, interiorDrift_pmLaw]
    norm_num

/-- The killed-walk pattern's laws: boundary row `r` at `R_0` (up, stop), interior `(u, 1 − u)`. -/
abbrev walkLaw (r : PMF (Fin 2)) (u : ℝ≥0) (hu : u ≤ 1) :
    (oneCounter killedWalkPattern).ProperLaw :=
  pmLaw (B := fun _ => Fin 2) (bb := KilledLinearWalkWitness.mult) (fun _ => r) u hu

theorem productive_killedWalkPattern : (oneCounter killedWalkPattern).Productive := by
  have h := killedWalkPattern_facts.2.1 (pw := 1 / 2) KilledLinearWalkWitness.half_le_one
    (by norm_num) le_rfl
  exact productive_of_forall_extinctionVector_ne_zero (Q := rowPattern (1 / 2)) fun R => by
    rw [show (oneCounter killedWalkPattern).extinctionVector (rowPattern (1 / 2)) R = 1 from
      congrFun h R]
    exact one_ne_zero

theorem refsBoundedBy_one_killedWalkPattern :
    (oneCounter killedWalkPattern).RefsBoundedBy 1 :=
  refsBoundedBy_one_pm fun n b => by
    unfold KilledLinearWalkWitness.mult
    split_ifs <;> simp

/-- **Strict positivity cannot be dropped from the finishing criterion**: on the killed-walk
pattern `R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`, the law `(1, 0)` at `R_0` and
`(3/10, 7/10)` in the interior: a productive skeleton, a law-homogeneous law with an irreducible
mean matrix, a degenerate interior, `ρ_loc ≤ 1` at every rule, drift `−2/5`; the law is not strictly
positive and its finishing probabilities are zero. -/
theorem positive_needed_witness :
    (oneCounter killedWalkPattern).Productive ∧
      ¬ IsPositiveLaw (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one) ∧
      killedWalkPattern.IsLawHomogeneous (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one) ∧
      ((oneCounter killedWalkPattern).meanMatrix
        (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows).IsIrreducible ∧
      killedWalkPattern.IsDegenerateInterior ∧
      (∀ o, (oneCounter killedWalkPattern).localRate
        (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows o ≤ 1) ∧
      killedWalkPattern.interiorDrift (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows () =
        -2 / 5 ∧
      (oneCounter killedWalkPattern).extinctionVector
        (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows = 0 := by
  refine ⟨productive_killedWalkPattern, fun hpos => ?_, isLawHomogeneous_pmLaw,
    isIrreducible_pmLaw (by norm_num) (by norm_num) ?_, isDegenerateInterior_pm,
    localRate_le_one_of_refsBoundedBy_one refsBoundedBy_one_killedWalkPattern _, ?_, ?_⟩
  · have := hpos (0, ()) (killedWalkPattern.boundaryEquiv (n := 0) zero_lt_one () 1)
    change 0 < (PMF.pure (0 : Fin 2)) 1 at this
    simp at this
  · rw [meanMatrix_pmLaw_zero]
    simp [KilledLinearWalkWitness.mult]
  · simp only [walkLaw, interiorDrift_pmLaw]
    norm_num
  · refine extinctionVector_eq_zero_of_mult_ne_zero fun R ⟨s, hs⟩ hq => ?_
    rcases s with b | p
    · have hR : R.1 = 0 := by simpa using hs
      change (PMF.pure (0 : Fin 2)) b ≠ 0 at hq
      have hb : b = 0 := by simpa [PMF.pure_apply] using hq
      subst hb
      change (KilledLinearWalkWitness.mult R.1 0).mapDomain (fun m => (m, ())) ≠ 0
      simp [KilledLinearWalkWitness.mult]
    · change ((pmPattern (fun _ => Fin 2) KilledLinearWalkWitness.mult).interiorMultAt R.1 p) ≠ 0
      intro h0
      have h2 := (pmPattern (fun _ => Fin 2) KilledLinearWalkWitness.mult).sum_interiorMultAt
        (n := R.1) (Nat.one_le_iff_ne_zero.2 (by simpa using hs)) p (fun _ => 1)
      rw [h0] at h2
      fin_cases p <;> simp [killedShift] at h2

/-! ### Real arithmetic for the degenerate laws -/

/-- `↑u·ofReal a + ↑(1 − u)·ofReal b = ofReal (u a + (1 − u) b)` for `a, b ≥ 0`, `u ≤ 1`. -/
theorem coe_mul_ofReal_add (hu : u ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (u : ℝ≥0∞) * ENNReal.ofReal a + ((1 - u : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal b =
      ENNReal.ofReal (u * a + (1 - u) * b) := by
  have h1 : ((1 - u : ℝ≥0) : ℝ) = 1 - u := by rw [NNReal.coe_sub hu, NNReal.coe_one]
  have hu' : (u : ℝ) ≤ 1 := hu
  have hu0 : (0 : ℝ) ≤ u := u.2
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := 1 - u), h1,
    ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) hb)]

/-- **A sequence with values in `[0, 1]` whose increments satisfy
`q_{n+2} − q_{n+1} = b (q_{n+1} − q_n)` with `b > 1` is constant** (the increments grow
geometrically). -/
theorem eq_apply_zero_of_increment_recurrence {q : ℕ → ℝ} {b : ℝ} (hb : 1 < b)
    (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (hrec : ∀ n, q (n + 2) - q (n + 1) = b * (q (n + 1) - q n)) :
    ∀ n, q n = q 0 := by
  have hd : ∀ n, q (n + 1) - q n = b ^ n * (q 1 - q 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hrec, ih, pow_succ]; ring
  have h0 : q 1 - q 0 = 0 := by
    by_contra hne
    have hpos : 0 < |q 1 - q 0| := abs_pos.2 hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / |q 1 - q 0|) hb
    have h1 : |q (n + 1) - q n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hq n, hq (n + 1)]
    rw [hd, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hb) n)] at h1
    have := (div_lt_iff₀ hpos).1 hn
    linarith
  intro n
  induction n with
  | zero => rfl
  | succ n ih => have := hd n; rw [h0, mul_zero] at this; linarith

/-- **A solution of `q_{n+1} = (7/10) q_{n+2} + (3/10) q_n` squeezed between `0` and `C(3/7)^n`
has `q_1 = (3/7) q_0`.** -/
theorem eq_of_recurrence_of_le_pow {q : ℕ → ℝ} {C : ℝ} (h0 : ∀ n, 0 ≤ q n)
    (hup : ∀ n, q n ≤ C * (3 / 7) ^ n)
    (hrec : ∀ n, q (n + 1) = 7 / 10 * q (n + 2) + 3 / 10 * q n) : q 1 = 3 / 7 * q 0 := by
  set e := q 1 - 3 / 7 * q 0
  have he : ∀ n, q (n + 1) = 3 / 7 * q n + e := by
    intro n
    induction n with
    | zero => simp [e]
    | succ n ih => have := hrec n; linarith
  have hC : 0 ≤ C := by have := (h0 0).trans (hup 0); simpa using this
  have small : ∀ ε > 0, ∃ n, C * (3 / 7) ^ (n + 1) < ε := fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity)
      (show (3 / 7 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    have h1 : (3 / 7 : ℝ) ^ (n + 1) ≤ (3 / 7) ^ n := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (Nat.le_succ n)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).1 hn
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 7 by norm_num) (n + 1)]
  rcases lt_trichotomy e 0 with hneg | hzero | hpos
  · obtain ⟨n, hn⟩ := small (-e) (by linarith)
    have h1 := he n
    have h2 := hup n
    have h3 := h0 (n + 1)
    have h4 : 3 / 7 * (C * (3 / 7) ^ n) = C * (3 / 7) ^ (n + 1) := by ring
    nlinarith
  · simp only [e] at hzero; linarith
  · obtain ⟨n, hn⟩ := small e hpos
    have h1 := he n
    have h2 := hup (n + 1)
    have h3 := h0 n
    linarith

/-- The finishing probabilities of a `pmLaw`, on the pattern `pmPattern` with boundary lists `B n`
and the interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`, read in the reals at an interior rule. -/
theorem toReal_extinctionVector_pmLaw_succ (n : ℕ) :
    ((oneCounter (pmPattern B bb)).extinctionVector (pmLaw r u hu).rows (n + 1, ())).toReal =
      u * ((oneCounter (pmPattern B bb)).extinctionVector (pmLaw r u hu).rows (n + 2, ())).toReal
        + (1 - u) *
          ((oneCounter (pmPattern B bb)).extinctionVector (pmLaw r u hu).rows (n, ())).toReal := by
  have hfix := congrFun (generatingMap_extinctionVector (G := oneCounter (pmPattern B bb))
    (pmLaw r u hu).rows) (n + 1, ())
  rw [generatingMap_pmLaw_succ] at hfix
  have hT : ∀ S, (oneCounter (pmPattern B bb)).extinctionVector (pmLaw r u hu).rows S ≠ ⊤ :=
    fun S => ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one _ S)
  rw [← hfix, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hT _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hT _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hu, NNReal.coe_one]

/-- `mp_min = √21/5` for the interior rows `(3/10, 7/10)`. Here `mp_min` is the least interior mean
of the law `pmLaw` on the pattern `pmPattern`, with any boundary rows. -/
theorem interiorMeanMin_pmLaw_threeTenths :
    (pmPattern B bb).interiorMeanMin (pmLaw r (3 / 10) three_tenths_le_one).rows () =
      √21 / 5 := by
  have ht : √21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < √21 := by positivity
  have hmean : ∀ z, (pmPattern B bb).interiorMean
      (pmLaw r (3 / 10) three_tenths_le_one).rows () z = 3 / 10 * z + 7 / 10 * z⁻¹ := by
    intro z; rw [interiorMean_pmLaw]; norm_num
  refine le_antisymm ?_ (le_interiorMeanMin _ _ () fun z hz => ?_)
  · have h3 : 1 ≤ √21 / 3 := by nlinarith
    refine (interiorMeanMin_le _ _ () h3).trans (le_of_eq ?_)
    rw [hmean]
    field_simp
    nlinarith
  · rw [hmean]
    have hz0 : 0 < z := zero_lt_one.trans_le hz
    rw [show 3 / 10 * z + 7 / 10 * z⁻¹ = (3 * z ^ 2 + 7) / (10 * z) by field_simp,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (3 * z - √21)]

/-! ### The degenerate laws -/

/-- The row `(1/2, 1/2)`. -/
def halfRow : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- The row `(9/10, 1/10)`. -/
def tenthRow : PMF (Fin 2) :=
  PMF.ofFintype (fun i => ![ENNReal.ofReal (9 / 10), ENNReal.ofReal (1 / 10)] i) (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- **`R_0 → ⟨R_1⟩⟨R_1⟩ | a`** with the interior `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`. -/
abbrev doublePattern : OneCounterPattern.{0} Unit :=
  pmPattern (fun _ => Fin 2) fun _ => ![Finsupp.single 1 2, 0]

/-- The first degenerate law: `(9/10, 1/10)` at `R_0`, `(3/10, 7/10)` in the interior. -/
abbrev doubleLaw : (oneCounter doublePattern).ProperLaw :=
  pmLaw (fun _ => tenthRow) (3 / 10) three_tenths_le_one

/-- The second degenerate law: `(1/2, 1/2)` at `R_0`, `(3/10, 7/10)` in the interior. -/
abbrev downLaw : (oneCounter killedWalkPattern).ProperLaw :=
  walkLaw halfRow (3 / 10) three_tenths_le_one

/-- The third degenerate law: `(1/2, 1/2)` at `R_0`, `(7/10, 3/10)` in the interior. -/
abbrev upDriftLaw : (oneCounter killedWalkPattern).ProperLaw :=
  walkLaw halfRow (7 / 10) KilledLinearWalkWitness.seven_tenths_le_one

theorem halfRow_apply (b : Fin 2) : halfRow b = ENNReal.ofReal (1 / 2) := rfl

theorem halfRow_ne_zero (b : Fin 2) : halfRow b ≠ 0 := by
  rw [halfRow_apply]; norm_num

/-- The tree system of a killed-walk law at `R_0`: `T(s)(R_0) = r(up) s(R_1) + r(stop)`. -/
theorem generatingMap_walkLaw_zero {r : PMF (Fin 2)} {u : ℝ≥0} {hu : u ≤ 1}
    (s : ℕ × Unit → ℝ≥0∞) :
    (oneCounter killedWalkPattern).generatingMap (walkLaw r u hu).rows s (0, ()) =
      r 0 * s (1, ()) + r 1 := by
  rw [generatingMap_pmLaw_zero, tsum_fintype, Fin.sum_univ_two]
  simp [KilledLinearWalkWitness.mult, Finsupp.prod_single_index]

/-- The mean matrix of a killed-walk law at `R_0`: `(M f)(R_0) = r(up) f(R_1)`. -/
theorem meanMatrix_smul_walkLaw_zero {r : PMF (Fin 2)} {u : ℝ≥0} {hu : u ≤ 1}
    (f : ℕ × Unit → ℝ≥0∞) :
    ((oneCounter killedWalkPattern).meanMatrix (walkLaw r u hu).rows • f) (0, ()) =
      r 0 * f (1, ()) := by
  rw [meanMatrix_smul_pmLaw_zero, tsum_fintype, Fin.sum_univ_two]
  simp [KilledLinearWalkWitness.mult]

theorem isPositiveLaw_walkLaw_half {u : ℝ≥0} (h0 : 0 < u) (h1 : u < 1) :
    IsPositiveLaw (walkLaw halfRow u h1.le) :=
  isPositiveLaw_pmLaw (fun _ b => halfRow_ne_zero b) h0 h1

theorem isIrreducible_walkLaw_half {u : ℝ≥0} (h0 : 0 < u) (h1 : u < 1) :
    ((oneCounter killedWalkPattern).meanMatrix (walkLaw halfRow u h1.le).rows).IsIrreducible :=
  isIrreducible_pmLaw h0.ne' h1 (by
    rw [meanMatrix_pmLaw_zero, tsum_fintype, Fin.sum_univ_two]
    simp [KilledLinearWalkWitness.mult, halfRow_apply])

theorem seven_tenths_pos : (0 : ℝ≥0) < 7 / 10 := by norm_num

theorem seven_tenths_lt_one : (7 / 10 : ℝ≥0) < 1 := by
  rw [← NNReal.coe_lt_coe]; norm_num

theorem three_tenths_pos : (0 : ℝ≥0) < 3 / 10 := by norm_num

theorem three_tenths_lt_one : (3 / 10 : ℝ≥0) < 1 := by
  rw [← NNReal.coe_lt_coe]; norm_num

theorem sqrt_twentyOne_div_five_lt_one : √21 / 5 < 1 := by
  have : √21 < 5 := by
    rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **The failure case**: on the killed-walk pattern, `(1/2, 1/2)` at `R_0` and
`(7/10, 3/10)` in the interior: the finishing probability at `R_0` is `7/11`, the law does not
finish, the drift is `2/5`, `mp_min = 1`, and at every rule `ρ_glob = 1` while `ρ_loc ≤ √21/5 <
1`. -/
theorem upDrift_witness :
    (oneCounter killedWalkPattern).extinctionVector upDriftLaw.rows (0, ()) =
        ENNReal.ofReal (7 / 11) ∧
      ¬ (oneCounter killedWalkPattern).IsFinishing upDriftLaw.rows ∧
      killedWalkPattern.interiorDrift upDriftLaw.rows () = 2 / 5 ∧
      killedWalkPattern.interiorMeanMin upDriftLaw.rows () = 1 ∧
      ∀ o, (oneCounter killedWalkPattern).globalRate upDriftLaw.rows o = 1 ∧
        (oneCounter killedWalkPattern).localRate upDriftLaw.rows o ≤ ENNReal.ofReal (√21 / 5) := by
  have hdrift : killedWalkPattern.interiorDrift upDriftLaw.rows () = 2 / 5 := by
    simp only [upDriftLaw, walkLaw, interiorDrift_pmLaw]; norm_num
  have hloc := localRate_le_one_of_refsBoundedBy_one refsBoundedBy_one_killedWalkPattern
    upDriftLaw
  have hirr := isIrreducible_walkLaw_half seven_tenths_pos seven_tenths_lt_one
  have hfail := (isFinishing_oneCounter_of_degenerate productive_killedWalkPattern
    (isPositiveLaw_walkLaw_half seven_tenths_pos seven_tenths_lt_one) isLawHomogeneous_pmLaw
    hirr isDegenerateInterior_pm (0, ())).2.2 (by rw [hdrift]; norm_num) (hloc _)
  have ht : √21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < √21 := by positivity
  have hlocρ : ∀ o, (oneCounter killedWalkPattern).localRate upDriftLaw.rows o ≤
      ENNReal.ofReal (√21 / 5) := by
    set z := √21 / 7
    set ρ := √21 / 5
    have hz0 : 0 < z := by positivity
    have hz2 : z ^ 2 = 3 / 7 := by simp only [z]; rw [div_pow, ht]; norm_num
    have hρz : ρ * z = 3 / 5 := by
      simp only [ρ, z]; rw [div_mul_div_comm, ← pow_two, ht]; norm_num
    intro o
    refine convergenceNorm_le_of_smul_le (x := fun S => ENNReal.ofReal (z ^ S.1))
      (fun T => ?_) (by simpa using pow_pos hz0 o.1) ENNReal.ofReal_ne_top
    obtain ⟨n, ⟨⟩⟩ := T
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    rcases n with _ | n
    · rw [meanMatrix_smul_walkLaw_zero, halfRow_apply, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [pow_one, pow_zero, mul_one, z, ρ]
      linarith
    · rw [meanMatrix_smul_pmLaw_succ,
        coe_mul_ofReal_add KilledLinearWalkWitness.seven_tenths_le_one (by positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      linear_combination (7 / 10 * z ^ n) * hz2 - z ^ n * hρz
  refine ⟨?_, hfail.2.2, hdrift, hfail.2.1, fun o => ⟨?_, hlocρ o⟩⟩
  · set qE := (oneCounter killedWalkPattern).extinctionVector upDriftLaw.rows
    have hT : ∀ S, qE S ≠ ⊤ :=
      fun S => ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one _ S)
    set σ : ℕ → ℝ := fun n => 7 / 11 * (3 / 7) ^ n
    have hσ : ∀ n, 0 ≤ σ n := fun n => by positivity
    have hsup : (oneCounter killedWalkPattern).generatingMap upDriftLaw.rows
        (fun S => ENNReal.ofReal (σ S.1)) ≤ fun S => ENNReal.ofReal (σ S.1) := by
      rintro ⟨n, ⟨⟩⟩
      rcases n with _ | n
      · rw [generatingMap_walkLaw_zero, halfRow_apply, halfRow_apply,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by simp only [σ]; norm_num)
      · rw [generatingMap_pmLaw_succ,
          coe_mul_ofReal_add KilledLinearWalkWitness.seven_tenths_le_one (hσ _) (hσ _)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        simp only [σ]
        push_cast
        ring
    have hle : ∀ n, (qE (n, ())).toReal ≤ σ n := fun n =>
      ENNReal.toReal_le_of_le_ofReal (hσ n) (OrderHom.lfp_le _ hsup (n, ()))
    have hrec : ∀ n, (qE (n + 1, ())).toReal =
        7 / 10 * (qE (n + 2, ())).toReal + 3 / 10 * (qE (n, ())).toReal := fun n => by
      have := toReal_extinctionVector_pmLaw_succ (B := fun _ => Fin 2)
        (bb := KilledLinearWalkWitness.mult) (r := fun _ => halfRow)
        (hu := KilledLinearWalkWitness.seven_tenths_le_one) n
      push_cast at this
      linarith
    have h1 := eq_of_recurrence_of_le_pow (q := fun n => (qE (n, ())).toReal) (C := 7 / 11)
      (fun _ => ENNReal.toReal_nonneg) hle hrec
    have hb := congrFun (generatingMap_extinctionVector (G := oneCounter killedWalkPattern)
      upDriftLaw.rows) (0, ())
    rw [generatingMap_walkLaw_zero, halfRow_apply, halfRow_apply] at hb
    change ENNReal.ofReal (1 / 2) * qE (1, ()) + ENNReal.ofReal (1 / 2) = qE (0, ()) at hb
    have hb' : (qE (0, ())).toReal = 1 / 2 * (qE (1, ())).toReal + 1 / 2 := by
      rw [← hb, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT _))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    rw [← ENNReal.ofReal_toReal (hT (0, ()))]
    congr 1
    linarith
  · rw [globalRate_oneCounter_eq_max isLawHomogeneous_pmLaw hirr, hfail.2.1, ENNReal.ofReal_one]
    exact max_eq_right (hloc o)

/-- **The finishing degenerate law**: on the killed-walk pattern, `(1/2, 1/2)` at `R_0`
and `(3/10, 7/10)` in the interior: the law finishes, the drift is `−2/5`, `mp_min = √21/5`
(`= √0.84`), and `ρ_glob = √21/5` with `ρ_loc ≤ √21/5` at every rule. -/
theorem downDrift_witness :
    (oneCounter killedWalkPattern).IsFinishing downLaw.rows ∧
      killedWalkPattern.interiorDrift downLaw.rows () = -2 / 5 ∧
      killedWalkPattern.interiorMeanMin downLaw.rows () = √21 / 5 ∧
      ∀ o, (oneCounter killedWalkPattern).globalRate downLaw.rows o = ENNReal.ofReal (√21 / 5) ∧
        (oneCounter killedWalkPattern).localRate downLaw.rows o ≤ ENNReal.ofReal (√21 / 5) := by
  have hdrift : killedWalkPattern.interiorDrift downLaw.rows () = -2 / 5 := by
    simp only [downLaw, walkLaw, interiorDrift_pmLaw]; norm_num
  have hloc1 := localRate_le_one_of_refsBoundedBy_one refsBoundedBy_one_killedWalkPattern
    downLaw
  have hirr := isIrreducible_walkLaw_half three_tenths_pos three_tenths_lt_one
  have hmin : killedWalkPattern.interiorMeanMin downLaw.rows () = √21 / 5 :=
    interiorMeanMin_pmLaw_threeTenths
  have ht : √21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < √21 := by positivity
  set z := √21 / 3
  set ρ := √21 / 5
  have hz0 : 0 < z := by positivity
  have hz2 : z ^ 2 = 7 / 3 := by simp only [z]; rw [div_pow, ht]; norm_num
  have hρz : ρ * z = 7 / 5 := by
    simp only [ρ, z]; rw [div_mul_div_comm, ← pow_two, ht]; norm_num
  have hloc : ∀ o, (oneCounter killedWalkPattern).localRate downLaw.rows o ≤ ENNReal.ofReal ρ := by
    intro o
    refine convergenceNorm_le_of_smul_le (x := fun S => ENNReal.ofReal (z ^ S.1))
      (fun T => ?_) (by simpa using pow_pos hz0 o.1) ENNReal.ofReal_ne_top
    obtain ⟨n, ⟨⟩⟩ := T
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    rcases n with _ | n
    · rw [meanMatrix_smul_walkLaw_zero, halfRow_apply, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [pow_one, pow_zero, mul_one, z, ρ]
      linarith
    · rw [meanMatrix_smul_pmLaw_succ, coe_mul_ofReal_add three_tenths_le_one (by positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      linear_combination (3 / 10 * z ^ n) * hz2 - z ^ n * hρz
  refine ⟨?_, hdrift, hmin, fun o => ⟨?_, hloc o⟩⟩
  · exact (isFinishing_oneCounter_of_degenerate productive_killedWalkPattern
      (isPositiveLaw_walkLaw_half three_tenths_pos three_tenths_lt_one) isLawHomogeneous_pmLaw
      hirr isDegenerateInterior_pm (0, ())).1.2 ⟨hloc1 _, by rw [hdrift]; norm_num⟩
  · rw [globalRate_oneCounter_eq_max isLawHomogeneous_pmLaw hirr, hmin]
    exact max_eq_right (hloc o)

theorem tenthRow_zero : tenthRow 0 = ENNReal.ofReal (9 / 10) := rfl

theorem tenthRow_one : tenthRow 1 = ENNReal.ofReal (1 / 10) := rfl

/-- The tree system of the first degenerate law at `R_0`: `T(s)(R_0) = (9/10) s(R_1)² + 1/10`. -/
theorem generatingMap_doubleLaw_zero (s : ℕ × Unit → ℝ≥0∞) :
    (oneCounter doublePattern).generatingMap doubleLaw.rows s (0, ()) =
      ENNReal.ofReal (9 / 10) * s (1, ()) ^ 2 + ENNReal.ofReal (1 / 10) := by
  rw [generatingMap_pmLaw_zero, tsum_fintype, Fin.sum_univ_two, tenthRow_zero, tenthRow_one]
  simp [Finsupp.prod_single_index]

/-- The mean matrix of the first degenerate law at `R_0`: `(M f)(R_0) = (9/10)·2 f(R_1)`. -/
theorem meanMatrix_smul_doubleLaw_zero (f : ℕ × Unit → ℝ≥0∞) :
    ((oneCounter doublePattern).meanMatrix doubleLaw.rows • f) (0, ()) =
      ENNReal.ofReal (9 / 10) * (2 * f (1, ())) := by
  rw [meanMatrix_smul_pmLaw_zero, tsum_fintype, Fin.sum_univ_two, tenthRow_zero, tenthRow_one]
  simp

/-- **The first degenerate law**: on `R_0 → ⟨R_1⟩⟨R_1⟩ | a` at `(9/10, 1/10)` with the interior
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at `(3/10, 7/10)`: a strictly positive law with an irreducible mean
matrix whose finishing probability at `R_0` is `1/9`; it does not finish although the drift is
`−2/5` (through its boundary); at every rule `63/50 ≤ ρ_loc²`, `ρ_loc ≤ 31/25`, and
`ρ_glob = ρ_loc`. -/
theorem doubleBoundary_witness :
    IsPositiveLaw doubleLaw ∧ ((oneCounter doublePattern).meanMatrix doubleLaw.rows).IsIrreducible ∧
      (oneCounter doublePattern).extinctionVector doubleLaw.rows (0, ()) =
        ENNReal.ofReal (1 / 9) ∧
      ¬ (oneCounter doublePattern).IsFinishing doubleLaw.rows ∧
      doublePattern.interiorDrift doubleLaw.rows () = -2 / 5 ∧
      ∀ o, ENNReal.ofReal (63 / 50) ≤ (oneCounter doublePattern).localRate doubleLaw.rows o ^ 2 ∧
        (oneCounter doublePattern).localRate doubleLaw.rows o ≤ ENNReal.ofReal (31 / 25) ∧
        (oneCounter doublePattern).globalRate doubleLaw.rows o =
          (oneCounter doublePattern).localRate doubleLaw.rows o := by
  have hM01 : (oneCounter doublePattern).meanMatrix doubleLaw.rows (0, ()) (1, ()) =
      ENNReal.ofReal (9 / 5) := by
    rw [meanMatrix_pmLaw_zero, tsum_fintype, Fin.sum_univ_two, tenthRow_zero, tenthRow_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.single_eq_same,
      Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
    rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hirr : ((oneCounter doublePattern).meanMatrix doubleLaw.rows).IsIrreducible :=
    isIrreducible_pmLaw (by norm_num) three_tenths_lt_one (by rw [hM01]; norm_num)
  have hpos : IsPositiveLaw doubleLaw := isPositiveLaw_pmLaw (fun _ b => by
    fin_cases b <;> simp [tenthRow_zero, tenthRow_one]) three_tenths_pos three_tenths_lt_one
  -- the finishing probabilities
  set qE := (oneCounter doublePattern).extinctionVector doubleLaw.rows
  have hT : ∀ S, qE S ≠ ⊤ :=
    fun S => ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one _ S)
  have hsup : (oneCounter doublePattern).generatingMap doubleLaw.rows
      (fun _ => ENNReal.ofReal (1 / 9)) ≤ fun _ => ENNReal.ofReal (1 / 9) := by
    rintro ⟨n, ⟨⟩⟩
    rcases n with _ | n
    · rw [generatingMap_doubleLaw_zero, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [generatingMap_pmLaw_succ, coe_mul_ofReal_add three_tenths_le_one (by norm_num)
        (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by push_cast; norm_num)
  have hle : (qE (0, ())).toReal ≤ 1 / 9 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (OrderHom.lfp_le _ hsup (0, ()))
  have hconst := eq_apply_zero_of_increment_recurrence (q := fun n => (qE (n, ())).toReal)
    (b := 7 / 3) (by norm_num) (fun n => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal
      zero_le_one (by simpa using extinctionVector_le_one doubleLaw (n, ()))⟩) (fun n => by
      have := toReal_extinctionVector_pmLaw_succ (B := fun _ => Fin 2)
        (bb := fun _ => ![Finsupp.single 1 2, 0]) (r := fun _ => tenthRow)
        (hu := three_tenths_le_one) n
      push_cast at this
      linarith)
  have hb := congrFun (generatingMap_extinctionVector (G := oneCounter doublePattern)
    doubleLaw.rows) (0, ())
  rw [generatingMap_doubleLaw_zero] at hb
  change ENNReal.ofReal (9 / 10) * qE (1, ()) ^ 2 + ENNReal.ofReal (1 / 10) = qE (0, ()) at hb
  have hb' : (qE (0, ())).toReal = 9 / 10 * (qE (1, ())).toReal ^ 2 + 1 / 10 := by
    rw [← hb, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (hT _))) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have h1 : (qE (1, ())).toReal = (qE (0, ())).toReal := hconst 1
  have hq0 : (qE (0, ())).toReal = 1 / 9 := by
    rw [h1] at hb'
    nlinarith [ENNReal.toReal_nonneg (a := qE (0, ()))]
  have hq : qE (0, ()) = ENNReal.ofReal (1 / 9) := by
    rw [← ENNReal.ofReal_toReal (hT (0, ())), hq0]
  -- the local rate
  have hlow : ∀ o, ENNReal.ofReal (63 / 50) ≤
      (oneCounter doublePattern).localRate doubleLaw.rows o ^ 2 := by
    intro o
    rw [localRate_eq, hirr.convergenceNorm_eq o (0, ())]
    refine le_trans ?_ (pow_apply_self_le_convergenceNorm_pow _ (0, ()) 2)
    rw [pow_two, mul_apply]
    refine le_trans ?_ (ENNReal.le_tsum (1, ()))
    rw [hM01, (meanMatrix_pmLaw_succ 0).2, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [NNReal.coe_sub three_tenths_le_one]
    push_cast
    norm_num
  set σ : ℕ → ℝ := fun n => if n = 0 then 51 / 50 else (7 / 10) ^ n
  have hσ : ∀ n, 0 ≤ σ n := fun n => by simp only [σ]; split_ifs <;> positivity
  have hup : ∀ o, (oneCounter doublePattern).localRate doubleLaw.rows o ≤
      ENNReal.ofReal (31 / 25) := by
    intro o
    refine convergenceNorm_le_of_smul_le (x := fun S => ENNReal.ofReal (σ S.1))
      (fun T => ?_) (by
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, σ]
        split_ifs <;> positivity) ENNReal.ofReal_ne_top
    obtain ⟨n, ⟨⟩⟩ := T
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
    rcases n with _ | n
    · rw [meanMatrix_smul_doubleLaw_zero, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by simp only [σ]; norm_num)
    · rw [meanMatrix_smul_pmLaw_succ, coe_mul_ofReal_add three_tenths_le_one (hσ _) (hσ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rcases n with _ | n
      · simp only [σ]; norm_num
      · simp only [σ, show n + 1 + 2 ≠ 0 by omega, show n + 1 ≠ 0 by omega,
          show n + 1 + 1 ≠ 0 by omega, if_false]
        have hp : (0 : ℝ) ≤ (7 / 10) ^ (n + 1) := by positivity
        have e1 : ((7 : ℝ) / 10) ^ (n + 1 + 2) = (7 / 10) ^ (n + 1) * (49 / 100) := by ring
        have e2 : ((7 : ℝ) / 10) ^ (n + 1 + 1) = (7 / 10) ^ (n + 1) * (7 / 10) := by ring
        rw [e1, e2]
        nlinarith
  refine ⟨hpos, hirr, hq, fun hfin => ?_, ?_, fun o => ⟨hlow o, hup o, ?_⟩⟩
  · have := congrFun hfin (0, ())
    rw [Pi.one_apply] at this
    change qE (0, ()) = 1 at this
    rw [hq] at this
    norm_num at this
  · simp only [doubleLaw, interiorDrift_pmLaw]; norm_num
  · rw [globalRate_oneCounter_eq_max isLawHomogeneous_pmLaw hirr,
      interiorMeanMin_pmLaw_threeTenths]
    refine max_eq_left (le_trans (ENNReal.ofReal_le_one.2 sqrt_twentyOne_div_five_lt_one.le) ?_)
    by_contra hlt
    have h2 := pow_le_one' (not_le.1 hlt).le 2
    have := (hlow o).trans h2
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
    norm_num at this

end OneCounterFinishingWitness

end OneCounterPattern

end PricedGrammars

end
