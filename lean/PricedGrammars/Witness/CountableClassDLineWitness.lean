/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# A line with returns in class D: unbounded harmonic vectors, and an unbounded Kesten ratio

Rules `R_i` (`i ≥ 0`), productions `R_i → ⟨R_{i+1}⟩ | ⟨R_0⟩ | ε`, at the law
`(pa, pb, 1 − pa − pb)` with `pa, pb > 0` and `pa + pb < 1`. The mean matrix is
`M(R_i, R_{i+1}) = pa`, `M(R_i, R_0) = pb`; it is irreducible, `𝟙` is a bounded Perron vector at
`pa + pb`, productions have at most one reference, the stop `1 − pa − pb` is a finishing floor at
height one, and `M(R_i, R_0) = pb` is a Doeblin condition at the hub `R_0`: the law is in class D.
It carries unbounded positive harmonic vectors: `h(i) = c + (1 − c)·pa^{−i}`, `c = pb/(1 − pa) < 1`,
solves `M h = h`.

At `pa = pb` Kesten's kernel (by `𝟙` at `2pa`) moves up or back to `R_0` with probability `1/2`
each, so `Kes^n(R_i, R_{i+n}) = 2^{−n}`; the law `𝔦(i) = 2^{−(i+1)}` is invariant, and
`Kes^n(R_i, R_{i+n})/𝔦(i+n) = 2^{i+1}` is unbounded in `i` at every `n`.

## Main definitions

* `CountableSkeleton.ClassDLineWitness.returnLine` — the skeleton.
* `CountableSkeleton.ClassDLineWitness.returnLineRow`,
  `CountableSkeleton.ClassDLineWitness.returnLineLaw` — the rows and the law.
* `CountableSkeleton.ClassDLineWitness.unitPerronVector` — `𝟙` as a bounded Perron vector at
  `pa + pb`.
* `CountableSkeleton.ClassDLineWitness.harmonicProfile` — `h(i) = c + (1 − c)·pa^{−i}`.
* `CountableSkeleton.ClassDLineWitness.invariantLaw` — `𝔦(i) = 2^{−(i+1)}`.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.ClassDLineWitness`.

* `isClassD_returnLineLaw` — the law is in class D.
* `isHarmonic_harmonicProfile`, `harmonicProfile_pos`, `harmonicProfile_ne_top`,
  `not_bddAbove_harmonicProfile` — `h` is a positive finite harmonic vector, unbounded.
* `kestenKernel_pow_apply_add` — at `pa = pb`, `Kes^n(R_i, R_{i+n}) = 2^{−n}`.
* `transpose_kestenKernel_smul_invariantLaw`, `tsum_invariantLaw` — `𝔦` is an invariant law of
  Kesten's kernel.
* `kestenKernel_pow_apply_add_div_invariantLaw`, `not_bddAbove_kestenRatio` — the ratio is
  `2^{i+1}`, unbounded in `i` at every `n`.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; nothing is priced here (a
  read law).
* Kesten's kernel is `NonnegKernel.kestenKernel` at the bounded Perron vector `𝟙`; a measure acts
  through the transpose.

## Scope

A witness. That `𝔦` is the unique invariant law of Kesten's kernel is not proved here; nor are
the profiles that the unbounded harmonic vectors define.

## Tags

witness, countable skeleton, class D, harmonic vector, Kesten kernel, Doeblin, invariant law
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ClassDLineWitness

/-- **The line with returns** `R_i → ⟨R_{i+1}⟩ | ⟨R_0⟩ | ε`: rules `ℕ`, productions `Fin 3`. -/
abbrev returnLine : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult i := ![Finsupp.single (i + 1) 1, Finsupp.single 0 1, 0]

variable {pa pb : ℝ}

/-- The rows `(pa, pb, 1 − pa − pb)`. -/
def returnLineRow (pa pb : ℝ) : Fin 3 → ℝ := ![pa, pb, 1 - pa - pb]

/-- **The law** `(pa, pb, 1 − pa − pb)` at every rule. -/
def returnLineLaw (pa pb : ℝ) (ha : 0 ≤ pa) (hb : 0 ≤ pb) (hab : pa + pb ≤ 1) :
    returnLine.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun p => ENNReal.ofReal (returnLineRow pa pb p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by
      fin_cases p <;> simp only [returnLineRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;> linarith]
    rw [Fin.sum_univ_three]
    simp only [returnLineRow, Matrix.cons_val]
    norm_num)

variable {ha : 0 ≤ pa} {hb : 0 ≤ pb} {hab : pa + pb ≤ 1}

theorem returnLineLaw_rows (i : ℕ) (p : Fin 3) :
    (returnLineLaw pa pb ha hb hab).rows i p = ENNReal.ofReal (returnLineRow pa pb p) := rfl

/-- **The mean matrix**: `M(R_i, R_{i+1}) = pa`, `M(R_i, R_0) = pb`. -/
theorem meanMatrix_returnLine (i S : ℕ) :
    returnLine.meanMatrix (returnLineLaw pa pb ha hb hab).rows i S =
      (if S = i + 1 then ENNReal.ofReal pa else 0) + if S = 0 then ENNReal.ofReal pb else 0 := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three]
  change ENNReal.ofReal pa * ((Finsupp.single (i + 1) 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal pb * ((Finsupp.single 0 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 - pa - pb) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  simp only [Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero,
    add_zero]
  rcases eq_or_ne S (i + 1) with rfl | h1
  · simp
  · rcases eq_or_ne S 0 with rfl | h0
    · simp
    · simp [h1, h0, Ne.symm h1, Ne.symm h0]

/-- The mean matrix acting on a vector: `(M y)(R_i) = pa·y(R_{i+1}) + pb·y(R_0)`. -/
theorem meanMatrix_returnLine_smul (y : ℕ → ℝ≥0∞) (i : ℕ) :
    (returnLine.meanMatrix (returnLineLaw pa pb ha hb hab).rows • y) i =
      ENNReal.ofReal pa * y (i + 1) + ENNReal.ofReal pb * y 0 := by
  rw [NonnegKernel.smul_apply]
  simp only [meanMatrix_returnLine, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

/-! ### Class D -/

theorem isPositiveLaw_returnLineLaw (hpa : 0 < pa) (hpb : 0 < pb) (hlt : pa + pb < 1) :
    IsPositiveLaw (returnLineLaw pa pb ha hb hab) := fun _ p => by
  change 0 < ENNReal.ofReal (returnLineRow pa pb p)
  rw [ENNReal.ofReal_pos]
  fin_cases p <;> simp only [returnLineRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> linarith

theorem isIrreducible_returnLineLaw (hpa : 0 < pa) (hpb : 0 < pb) (hlt : pa + pb < 1) :
    (returnLine.meanMatrix (returnLineLaw pa pb ha hb hab).rows).IsIrreducible := by
  have hz : ∀ R, returnLine.Refs R 0 := fun R => ⟨(1 : Fin 3), by simp⟩
  have hs : ∀ R, returnLine.Refs R (R + 1) := fun R => ⟨(0 : Fin 3), by simp⟩
  have hr : ∀ S, returnLine.Reach 0 S := fun S => by
    induction S with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih => exact ih.tail (hs k)
  exact (isIrreducible_meanMatrix_iff (isPositiveLaw_returnLineLaw hpa hpb hlt)).2 fun R S =>
    Relation.TransGen.head' (hz R) (hr S)

/-- **`𝟙` is a bounded Perron vector at `pa + pb`.** -/
def unitPerronVector (pa pb : ℝ) (ha : 0 ≤ pa) (hb : 0 ≤ pb) (hab : pa + pb ≤ 1) :
    (returnLine.meanMatrix (returnLineLaw pa pb ha hb hab).rows).BoundedPerronVector where
  radius := ENNReal.ofReal (pa + pb)
  vec := fun _ => 1
  eq := by
    funext i
    rw [meanMatrix_returnLine_smul, Pi.smul_apply, smul_eq_mul, mul_one, mul_one, mul_one,
      ENNReal.ofReal_add ha hb]
  lower := ⟨1, one_pos, fun _ => by simp⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **The law is in class D**: irreducible, the bounded Perron vector `𝟙`, at most one reference per
production, a finishing floor `1 − pa − pb` at height one, and the Doeblin condition at the hub
`R_0`. Here `pa` and `pb` are positive and `pa + pb < 1`. -/
theorem isClassD_returnLineLaw (hpa : 0 < pa) (hpb : 0 < pb) (hlt : pa + pb < 1) :
    returnLine.IsClassD (returnLineLaw pa pb ha hb hab).rows := by
  refine ⟨isIrreducible_returnLineLaw hpa hpb hlt, ⟨unitPerronVector pa pb ha hb hab⟩,
    ⟨1, fun i p => ?_⟩, ⟨1, ENNReal.ofReal (1 - pa - pb), ENNReal.ofReal_pos.2 (by linarith),
      fun i => ?_⟩, 1, ENNReal.ofReal pb, PMF.pure 0, ?_⟩
  · fin_cases p <;> simp [refCount]
  · rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply, tsum_fintype,
      Fin.sum_univ_three]
    refine le_trans (le_of_eq ?_) le_add_self
    change _ = ENNReal.ofReal (returnLineRow pa pb 2) * (0 : ℕ →₀ ℕ).prod _
    simp [returnLineRow]
  · rw [NonnegKernel.isDoeblin_pure_iff]
    refine ⟨le_rfl, ENNReal.ofReal_pos.2 hpb, fun i => ?_⟩
    rw [pow_one, meanMatrix_returnLine, if_neg (by omega), if_pos rfl, zero_add]

/-! ### Unbounded positive harmonic vectors -/

/-- **The harmonic profile** `h(i) = c + (1 − c)·pa^{−i}`, `c = pb/(1 − pa)`. A quotient by zero is
read as `0`, and a negative value of `h` as `0`. -/
def harmonicProfile (pa pb : ℝ) (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (pb / (1 - pa) + (1 - pb / (1 - pa)) / pa ^ i)

/-- **The harmonic profile `h` is finite** at every rule. -/
theorem harmonicProfile_ne_top (i : ℕ) : harmonicProfile pa pb i ≠ ⊤ := ENNReal.ofReal_ne_top

theorem one_sub_div_pos (hpb : 0 < pb) (hlt : pa + pb < 1) : 0 < 1 - pb / (1 - pa) := by
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

/-- **The harmonic profile `h` is positive** at every rule. Here `pa` and `pb` are positive and
`pa + pb < 1`. -/
theorem harmonicProfile_pos (hpa : 0 < pa) (hpb : 0 < pb) (hlt : pa + pb < 1) (i : ℕ) :
    0 < harmonicProfile pa pb i := by
  have := one_sub_div_pos hpb hlt
  have : 0 < pb / (1 - pa) := div_pos hpb (by linarith)
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- **`h` is harmonic**: `pa·h(i+1) + pb·h(0) = h(i)`. Here `pa` and `pb` are positive and
`pa + pb < 1`. -/
theorem isHarmonic_harmonicProfile (hpa : 0 < pa) (hpb : 0 < pb) (hlt : pa + pb < 1) :
    (returnLine.meanMatrix (returnLineLaw pa pb ha hb hab).rows).IsHarmonic
      (harmonicProfile pa pb) := by
  have hc := one_sub_div_pos hpb hlt
  have hc0 : 0 < pb / (1 - pa) := div_pos hpb (by linarith)
  funext i
  rw [meanMatrix_returnLine_smul, harmonicProfile, harmonicProfile, harmonicProfile,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
  congr 1
  have h1 : (1 : ℝ) - pa ≠ 0 := by linarith
  field_simp
  ring

/-- **`h` is unbounded.** Here `pa` and `pb` are positive and `pa + pb < 1`. -/
theorem not_bddAbove_harmonicProfile (hpa : 0 < pa) (hpb : 0 < pb) (hlt : pa + pb < 1)
    {b : ℝ≥0∞} (hb' : b ≠ ⊤) : ∃ i, b < harmonicProfile pa pb i := by
  have hc := one_sub_div_pos hpb hlt
  have hc0 : 0 < pb / (1 - pa) := div_pos hpb (by linarith)
  have hlim : Tendsto (fun i : ℕ => (1 - pb / (1 - pa)) / pa ^ i) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hpa |>.2 (by linarith))
    refine (h.const_mul_atTop hc).congr fun i => ?_
    rw [inv_pow]
    exact (div_eq_mul_inv _ _).symm
  obtain ⟨i, hi⟩ := (hlim.eventually_gt_atTop b.toReal).exists
  refine ⟨i, ?_⟩
  rw [harmonicProfile, ← ENNReal.ofReal_toReal hb']
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-! ### Kesten's kernel at `pa = pb` -/

/-- Kesten's kernel at `pa = pb`: up and back to `R_0`, each with probability `1/2`. Here `pa` is
positive and `2pa ≤ 1`. -/
theorem kestenKernel_returnLine_apply (hpa : 0 < pa) {hb' : 0 ≤ pa} {hab' : pa + pa ≤ 1}
    (i S : ℕ) :
    NonnegKernel.kestenKernel (returnLine.meanMatrix (returnLineLaw pa pa ha hb' hab').rows)
        (ENNReal.ofReal (pa + pa)) (fun _ => 1) i S =
      (if S = i + 1 then 2⁻¹ else 0) + if S = 0 then 2⁻¹ else 0 := by
  have hh : (ENNReal.ofReal (pa + pa))⁻¹ * ENNReal.ofReal pa = 2⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
      show (pa + pa)⁻¹ * pa = 2⁻¹ by field_simp; ring, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  simp only [NonnegKernel.kestenKernel_apply, div_one, mul_one, meanMatrix_returnLine]
  rw [mul_add]
  split_ifs <;> simp [hh]

/-- **`Kes^n(R_i, R_{i+n}) = 2^{−n}`** at `pa = pb`. Here `pa` is positive and `2pa ≤ 1`. -/
theorem kestenKernel_pow_apply_add (hpa : 0 < pa) {hb' : 0 ≤ pa} {hab' : pa + pa ≤ 1}
    (n i : ℕ) :
    (NonnegKernel.kestenKernel (returnLine.meanMatrix (returnLineLaw pa pa ha hb' hab').rows)
        (ENNReal.ofReal (pa + pa)) (fun _ => 1) ^ n) i (i + n) = 2⁻¹ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, add_zero, NonnegKernel.one_apply_self]
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single (i + n) fun T hT => by
      rw [kestenKernel_returnLine_apply hpa, if_neg (by omega), if_neg (by omega), add_zero,
        mul_zero], ih, kestenKernel_returnLine_apply hpa, if_pos (by omega), if_neg (by omega),
      add_zero, pow_succ]

/-- **The invariant law** `𝔦(i) = 2^{−(i+1)}`. -/
def invariantLaw (i : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (i + 1)

/-- **The invariant law `𝔦` has total mass one.** -/
theorem tsum_invariantLaw : ∑' i, invariantLaw i = 1 := by
  simp only [invariantLaw, pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **`𝔦` is invariant for Kesten's kernel** at `pa = pb`. Here `pa` is positive and `2pa ≤ 1`. -/
theorem transpose_kestenKernel_smul_invariantLaw (hpa : 0 < pa) {hb' : 0 ≤ pa}
    {hab' : pa + pa ≤ 1} :
    (NonnegKernel.kestenKernel (returnLine.meanMatrix (returnLineLaw pa pa ha hb' hab').rows)
        (ENNReal.ofReal (pa + pa)) (fun _ => 1)).transpose • invariantLaw = invariantLaw := by
  funext j
  rw [NonnegKernel.smul_apply]
  simp only [NonnegKernel.transpose_apply, kestenKernel_returnLine_apply hpa, add_mul, ite_mul,
    zero_mul]
  rw [ENNReal.tsum_add]
  rcases j with _ | j
  · have h0 : ∀ a : ℕ, (if (0 : ℕ) = a + 1 then 2⁻¹ * invariantLaw a else 0) = 0 :=
      fun a => if_neg (by omega)
    simp only [h0, tsum_zero, zero_add, if_true]
    rw [ENNReal.tsum_mul_left, tsum_invariantLaw, mul_one, invariantLaw, zero_add, pow_one]
  · have h0 : ∀ a : ℕ, (if j + 1 = 0 then 2⁻¹ * invariantLaw a else 0) = 0 :=
      fun a => if_neg (by omega)
    simp only [h0, tsum_zero, add_zero, Nat.add_right_cancel_iff]
    rw [tsum_eq_single j fun a ha => if_neg (Ne.symm ha), if_pos rfl, invariantLaw,
      invariantLaw, pow_succ _ (j + 1)]
    ring

/-- **The Kesten ratio** `Kes^n(R_i, R_{i+n})/𝔦(i+n) = 2^{i+1}` at `pa = pb`. Here `pa` is positive
and `2pa ≤ 1`. -/
theorem kestenKernel_pow_apply_add_div_invariantLaw (hpa : 0 < pa) {hb' : 0 ≤ pa}
    {hab' : pa + pa ≤ 1} (n i : ℕ) :
    (NonnegKernel.kestenKernel (returnLine.meanMatrix (returnLineLaw pa pa ha hb' hab').rows)
        (ENNReal.ofReal (pa + pa)) (fun _ => 1) ^ n) i (i + n) / invariantLaw (i + n) =
      2 ^ (i + 1) := by
  rw [kestenKernel_pow_apply_add hpa, invariantLaw, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow,
    inv_inv, show i + n + 1 = (i + 1) + n by ring, pow_add, mul_assoc, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- **The Kesten ratio is unbounded in `i`** at every `n`, at `pa = pb`. Here `pa` is positive and
`2pa ≤ 1`. -/
theorem not_bddAbove_kestenRatio (hpa : 0 < pa) {hb' : 0 ≤ pa} {hab' : pa + pa ≤ 1} (n : ℕ)
    {b : ℝ≥0∞} (hb'' : b ≠ ⊤) : ∃ i,
      b < (NonnegKernel.kestenKernel (returnLine.meanMatrix (returnLineLaw pa pa ha hb' hab').rows)
        (ENNReal.ofReal (pa + pa)) (fun _ => 1) ^ n) i (i + n) / invariantLaw (i + n) := by
  obtain ⟨i, hi⟩ := ENNReal.exists_nat_gt hb''
  refine ⟨i, ?_⟩
  rw [kestenKernel_pow_apply_add_div_invariantLaw hpa]
  refine hi.trans_le ?_
  have h : (i : ℝ≥0∞) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))

end ClassDLineWitness

end CountableSkeleton

end PricedGrammars
