/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Computability.RE
public import PricedGrammars.Classical.Computability.FractionCode
import PricedGrammars.Classical.Computability.RefutableProjection
import PricedGrammars.Classical.NonnegMatrix.RationalRadiusCertificates

/-!
# "The spectral radius is below one" is decidable on codes of nonnegative rational matrices

A code of a square matrix of nonnegative rationals is a list of rows, each row a list of pairs
of naturals `(a, b)` read as `a / (b + 1)`; the matrix has as many rows and columns as the code
has rows, and an entry missing from a row reads as `0`. The codes whose matrix has spectral
radius below one form a computable predicate. The decision runs two searches side by side: one
for a rational solution of `y = 1 + M y` positive at every coordinate, one for a rational
certificate of the contrary (a nonzero rational `w = M w`, or a rational solution of
`y = 1 + M y` with a coordinate at most `0`); exactly one of them succeeds, and each candidate
is checked by a primitive recursive test.

## Main definitions

* `RatMatrixCode.entry`, `RatMatrixCode.toMatrix`, `RatMatrixCode.toVec` — the rational a
  pair names at a position of a row, the matrix of a code, the vector of length `n` of a row.
* `RatMatrixCode.solvesCheck` — the test that two nonnegative rows `u⁺`, `u⁻` give a solution
  `u⁺ - u⁻` of `w = t + M w`, for a natural constant `t`.
* `RatMatrixCode.belowOneCheck`, `RatMatrixCode.notBelowOneCheck` — the tests of a candidate
  certificate of "below one" and of "not below one".

## Main results

* `RatMatrixCode.computablePred_spectralRadius_lt_one` — the codes whose matrix has spectral
  radius below one form a computable predicate. No hypothesis: every code names a matrix of
  nonnegative rationals.
* `RatMatrixCode.exists_belowOneCheck_iff`, `RatMatrixCode.exists_notBelowOneCheck_iff` — a
  code passes the first test at some candidate exactly when its matrix has a positive rational
  solution of `y = 1 + M y`, and the second exactly when it has a certificate of the contrary.
* `RatMatrixCode.primrec_belowOneCheck`, `RatMatrixCode.primrec_notBelowOneCheck` — both
  tests are primitive recursive.
* `RatMatrixCode.exists_toMatrix_eq` — every square matrix of nonnegative rationals indexed by
  `Fin n` is the matrix of a code with `n` rows.
* `ComputablePred.of_exists_of_exists_not` — a predicate whose truth and whose falsity are
  each the success of a search with a computable test is computable.

## Modeling decisions

* Codes are `List (List (ℕ × ℕ))`, under Mathlib's `Primcodable` instances; a pair `(a, b)`
  names `a / (b + 1)`, as a fraction code `some (a, b)` does, so the denominator is never `0`.
  Entries beyond the number of rows are ignored and missing entries read as `0`: every code
  names a matrix, and every matrix of nonnegative rationals has a code.
* Signed rational vectors are searched as two nonnegative rows `u⁺`, `u⁻` and read as
  `u⁺ - u⁻`; the equation `w = t + M w` is tested in the form
  `u⁺ + M u⁻ = t + u⁻ + M u⁺`, between nonnegative quantities, with the arithmetic of
  `FracCode` in `[0, ∞]`.
* The spectral radius is that of the matrix read in `ℂ` through `ℝ`, as in
  `Matrix.spectralRadius_ratCast_lt_one_iff_exists_pos`, on which the correctness rests.

## Scope

* The decision is by unbounded search: no bound on its running time, and no bound on the size
  of a certificate, is stated here.
* The direct form by the determinant (`Matrix.spectralRadius_ratCast_lt_one_iff_det_ne_zero`)
  is not turned into an algorithm here; the computable predicate rests on the two searches.
* Only matrices of rationals given by codes are treated; nothing here concerns real entries.

## Tags

spectral radius, computable predicate, rational matrix, certificate search
-/

@[expose] public section

noncomputable section

open scoped ENNReal

/-- **Two searches decide a predicate.** If a predicate holds exactly when a computable test
succeeds at some candidate, and fails exactly when a second computable test succeeds at some
candidate, the predicate is computable. -/
theorem ComputablePred.of_exists_of_exists_not {α β γ : Type*} [Primcodable α]
    [Primcodable β] [Primcodable γ] {p : α → Prop} (f : α × β → Bool) (g : α × γ → Bool)
    (hf : Computable f) (hg : Computable g)
    (h1 : ∀ a, p a ↔ ∃ b, f (a, b) = true) (h2 : ∀ a, ¬ p a ↔ ∃ c, g (a, c) = true) :
    ComputablePred p := by
  have r1 : REPred fun x : α × β ↦ f (x.1, x.2) = true :=
    (ComputablePred.computable_iff.2 ⟨f, hf, rfl⟩).to_re
  have r2 : REPred fun x : α × γ ↦ g (x.1, x.2) = true :=
    (ComputablePred.computable_iff.2 ⟨g, hg, rfl⟩).to_re
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · exact (REPred.exists_of_prod (p := fun a b ↦ f (a, b) = true) r1).of_eq fun a ↦ (h1 a).symm
  · exact (REPred.exists_of_prod (p := fun a c ↦ g (a, c) = true) r2).of_eq fun a ↦ (h2 a).symm

namespace RatMatrixCode

/-! ### Codes and what they name -/

/-- The nonnegative rational named at position `j` of a row: `a / (b + 1)` for the pair
`(a, b)` there, and `0` past the end of the row. -/
def entry (r : List (ℕ × ℕ)) (j : ℕ) : ℚ :=
  ((r.getD j (0, 0)).1 : ℚ) / ((r.getD j (0, 0)).2 + 1)

/-- The square matrix of nonnegative rationals a code names: as many rows and columns as the
code has rows, the entry `(i, j)` read at position `j` of row `i`. -/
def toMatrix (c : List (List (ℕ × ℕ))) : Matrix (Fin c.length) (Fin c.length) ℚ :=
  fun i j ↦ entry (c.getD i []) j

/-- The rational vector of length `n` a row names. -/
def toVec (n : ℕ) (u : List (ℕ × ℕ)) : Fin n → ℚ := fun j ↦ entry u j

/-- Every entry a row names is a nonnegative rational. -/
theorem entry_nonneg (r : List (ℕ × ℕ)) (j : ℕ) : 0 ≤ entry r j := by
  unfold entry; positivity

/-- Every code names a matrix of nonnegative rationals. -/
theorem toMatrix_nonneg (c : List (List (ℕ × ℕ))) (i j : Fin c.length) :
    0 ≤ toMatrix c i j :=
  entry_nonneg _ _

/-- The empty row names `0` at every position. -/
@[simp]
theorem entry_nil (j : ℕ) : entry [] j = 0 := by simp [entry]

/-- The pair coding a nonnegative rational: numerator, and denominator less one. A negative rational
is given the numerator `0`. -/
def pairOf (q : ℚ) : ℕ × ℕ := (q.num.toNat, q.den - 1)

/-- The row of a vector of nonnegative rationals. A negative coordinate is given a pair naming `0`.
-/
def rowOf {n : ℕ} (v : Fin n → ℚ) : List (ℕ × ℕ) := List.ofFn fun i ↦ pairOf (v i)

/-- The row of a vector of nonnegative rationals names, at each position, that coordinate. -/
theorem entry_rowOf {n : ℕ} (v : Fin n → ℚ) (hv : ∀ i, 0 ≤ v i) (j : Fin n) :
    entry (rowOf v) j = v j := by
  have h2 : (v j).den - 1 + 1 = (v j).den := Nat.sub_add_cancel (v j).den_pos
  have h3 : (((v j).num.toNat : ℕ) : ℚ) = ((v j).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hv j))
  simp only [entry, rowOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
    pairOf, dite_true, Option.getD_some, Fin.eta]
  rw [h3, ← Nat.cast_add_one, h2]
  exact Rat.num_div_den (v j)

/-- The row of a vector of nonnegative rationals names that vector. -/
theorem toVec_rowOf {n : ℕ} (v : Fin n → ℚ) (hv : ∀ i, 0 ≤ v i) : toVec n (rowOf v) = v :=
  funext fun j ↦ entry_rowOf v hv j

/-- The empty row names the zero vector. -/
@[simp]
theorem toVec_nil (n : ℕ) : toVec n [] = 0 := funext fun j ↦ by simp [toVec]

/-! ### The tests, on fraction codes -/

/-- The fraction code of the entry at position `j` of a row. -/
def entryCode (r : List (ℕ × ℕ)) (j : ℕ) : FracCode := some (r.getD j (0, 0))

/-- The fraction code of the sum `∑_{j < n} r_j u_j` of two rows over the first `n`
positions. -/
def dotCode (n : ℕ) (r u : List (ℕ × ℕ)) : FracCode :=
  FracCode.sum ((List.range n).map fun j ↦ FracCode.mul (entryCode r j) (entryCode u j))

/-- The test that two fraction codes name the same point of `[0, ∞]`. -/
def eqCode (a b : FracCode) : Bool := FracCode.ble a b && FracCode.ble b a

/-- The test that `f i` holds at every `i < n`. -/
def allBelow (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).foldr (fun i b ↦ f i && b) true

/-- The test that `f i` holds at some `i < n`. -/
def anyBelow (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).foldr (fun i b ↦ f i || b) false

/-- The test of row `i` of `u⁺ + M u⁻ = t + u⁻ + M u⁺`, for the matrix of the code `c`. -/
def rowCheck (c : List (List (ℕ × ℕ))) (t : ℕ) (up um : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  eqCode (FracCode.add (entryCode up i) (dotCode c.length (c.getD i []) um))
    (FracCode.add (FracCode.ofNat t)
      (FracCode.add (entryCode um i) (dotCode c.length (c.getD i []) up)))

/-- The test that the rows `u⁺`, `u⁻` give a solution `u⁺ - u⁻` of `w = t + M w`, for the
matrix `M` of the code `c` and the constant vector `t`. -/
def solvesCheck (c : List (List (ℕ × ℕ))) (t : ℕ) (up um : List (ℕ × ℕ)) : Bool :=
  allBelow c.length (rowCheck c t up um)

/-- The test of a candidate certificate of "below one": the row `y` solves `y = 1 + M y` and
is positive at every coordinate. -/
def belowOneCheck (x : List (List (ℕ × ℕ)) × List (ℕ × ℕ)) : Bool :=
  solvesCheck x.1 1 x.2 [] &&
    allBelow x.1.length fun i ↦ FracCode.blt (FracCode.ofNat 0) (entryCode x.2 i)

/-- The test of a candidate certificate of "not below one", tagged by a Boolean: at `false`,
`u⁺ - u⁻` is a nonzero solution of `w = M w`; at `true`, it solves `y = 1 + M y` and is at
most `0` at some coordinate. -/
def notBelowOneCheck
    (x : List (List (ℕ × ℕ)) × Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  solvesCheck x.1 (bif x.2.1 then 1 else 0) x.2.2.1 x.2.2.2 &&
    anyBelow x.1.length fun i ↦
      bif x.2.1 then FracCode.ble (entryCode x.2.2.1 i) (entryCode x.2.2.2 i)
      else !eqCode (entryCode x.2.2.1 i) (entryCode x.2.2.2 i)

/-! ### What the tests decide -/

/-- `allBelow n f` holds exactly when `f i` holds at every `i < n`. -/
theorem allBelow_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    allBelow n f = true ↔ ∀ i : Fin n, f i = true := by
  have : ∀ l : List ℕ, l.foldr (fun i b ↦ f i && b) true = true ↔ ∀ i ∈ l, f i = true := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [allBelow, this]
  exact ⟨fun h i ↦ h i (List.mem_range.2 i.2), fun h i hi ↦ h ⟨i, List.mem_range.1 hi⟩⟩

/-- `anyBelow n f` holds exactly when `f i` holds at some `i < n`. -/
theorem anyBelow_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    anyBelow n f = true ↔ ∃ i : Fin n, f i = true := by
  have : ∀ l : List ℕ, l.foldr (fun i b ↦ f i || b) false = true ↔ ∃ i ∈ l, f i = true := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [anyBelow, this]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, List.mem_range.1 hi⟩, h⟩,
    fun ⟨i, h⟩ ↦ ⟨i, List.mem_range.2 i.2, h⟩⟩

/-- The fraction code of an entry names, in `[0, ∞]`, the rational of that entry. -/
theorem ofFracCode_entryCode (r : List (ℕ × ℕ)) (j : ℕ) :
    ENNReal.ofFracCode (entryCode r j) = ENNReal.ofReal (entry r j) := by
  rw [entryCode, ENNReal.ofFracCode_some, entry]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
  simp

/-- The fraction code of the sum of products of two rows over `n` positions names the
rational sum `∑_{j < n} r_j u_j`. -/
theorem ofFracCode_dotCode (n : ℕ) (r u : List (ℕ × ℕ)) :
    ENNReal.ofFracCode (dotCode n r u) =
      ENNReal.ofReal (∑ j : Fin n, entry r j * entry u j : ℚ) := by
  have hl : ∀ f : ℕ → ℝ≥0∞, ((List.range n).map f).sum = ∑ j : Fin n, f j := by
    intro f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
      simp
  rw [dotCode, ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, hl]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
    exact_mod_cast mul_nonneg (entry_nonneg r j) (entry_nonneg u j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofFracCode_mul, ofFracCode_entryCode, ofFracCode_entryCode,
    ← ENNReal.ofReal_mul (by exact_mod_cast entry_nonneg r j)]

/-- The equality test of two fraction codes decides equality of the points they name. -/
theorem eqCode_eq_true_iff (a b : FracCode) :
    eqCode a b = true ↔ ENNReal.ofFracCode a = ENNReal.ofFracCode b := by
  rw [eqCode, Bool.and_eq_true, FracCode.ble_iff, FracCode.ble_iff, le_antisymm_iff]

/-- The sum of two nonnegative rationals, read in `[0, ∞]`. -/
theorem ofReal_ratCast_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) = ENNReal.ofReal ((a + b : ℚ) : ℝ) := by
  rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

/-- Row `i` of the test reads the rational equation of row `i`:
`u⁺_i + (M u⁻)_i = t + u⁻_i + (M u⁺)_i`. -/
theorem rowCheck_eq_true_iff (c : List (List (ℕ × ℕ))) (t : ℕ) (up um : List (ℕ × ℕ))
    (i : Fin c.length) :
    rowCheck c t up um i = true ↔
      toVec c.length up i + (toMatrix c).mulVec (toVec c.length um) i =
        t + (toVec c.length um i + (toMatrix c).mulVec (toVec c.length up) i) := by
  have hd : ∀ v : List (ℕ × ℕ), 0 ≤ (toMatrix c).mulVec (toVec c.length v) i :=
    fun v ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (toMatrix_nonneg c i j) (entry_nonneg v j)
  have hm : ∀ v : List (ℕ × ℕ), (toMatrix c).mulVec (toVec c.length v) i =
      ∑ j : Fin c.length, entry (c.getD i []) j * entry v j := fun v ↦ rfl
  rw [rowCheck, eqCode_eq_true_iff, ENNReal.ofFracCode_add, ENNReal.ofFracCode_add,
    ENNReal.ofFracCode_add, ENNReal.ofFracCode_ofNat, ofFracCode_entryCode,
    ofFracCode_entryCode, ofFracCode_dotCode, ofFracCode_dotCode, ← hm, ← hm,
    ofReal_ratCast_add (entry_nonneg _ _) (hd um), ofReal_ratCast_add (entry_nonneg _ _) (hd up),
    ← ENNReal.ofReal_natCast, ← Rat.cast_natCast,
    ofReal_ratCast_add (Nat.cast_nonneg t) (add_nonneg (entry_nonneg _ _) (hd up)),
    ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast add_nonneg (entry_nonneg _ _) (hd um))
      (by exact_mod_cast add_nonneg (Nat.cast_nonneg t) (add_nonneg (entry_nonneg _ _) (hd up))),
    Rat.cast_inj]
  rfl

/-- **The solution test.** The rows `u⁺`, `u⁻` pass the test exactly when `w = u⁺ - u⁻` solves
`w = t + M w` for the matrix `M` of the code. -/
theorem solvesCheck_eq_true_iff (c : List (List (ℕ × ℕ))) (t : ℕ) (up um : List (ℕ × ℕ)) :
    solvesCheck c t up um = true ↔
      toVec c.length up - toVec c.length um =
        (fun _ ↦ (t : ℚ)) + (toMatrix c).mulVec (toVec c.length up - toVec c.length um) := by
  rw [solvesCheck, allBelow_eq_true_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [rowCheck_eq_true_iff, Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- The order test between two entries decides the order of the rationals they name. -/
theorem ble_entryCode_eq_true_iff (r u : List (ℕ × ℕ)) (i : ℕ) :
    FracCode.ble (entryCode r i) (entryCode u i) = true ↔ entry r i ≤ entry u i := by
  rw [FracCode.ble_iff, ofFracCode_entryCode, ofFracCode_entryCode,
    ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast entry_nonneg u i), Rat.cast_le]

/-- The equality test between two entries decides equality of the rationals they name. -/
theorem eqCode_entryCode_eq_true_iff (r u : List (ℕ × ℕ)) (i : ℕ) :
    eqCode (entryCode r i) (entryCode u i) = true ↔ entry r i = entry u i := by
  rw [eqCode, Bool.and_eq_true, ble_entryCode_eq_true_iff, ble_entryCode_eq_true_iff,
    le_antisymm_iff]

/-- The positivity test of an entry decides positivity of the rational it names. -/
theorem blt_zero_entryCode_eq_true_iff (r : List (ℕ × ℕ)) (i : ℕ) :
    FracCode.blt (FracCode.ofNat 0) (entryCode r i) = true ↔ 0 < entry r i := by
  rw [FracCode.blt_iff, ofFracCode_entryCode, ENNReal.ofFracCode_ofNat, Nat.cast_zero,
    ENNReal.ofReal_pos, Rat.cast_pos]

/-- **The search for "below one" is complete and sound.** Some row passes `belowOneCheck`
against the code `c` exactly when the matrix of `c` has a rational solution of `y = 1 + M y`
positive at every coordinate. -/
theorem exists_belowOneCheck_iff (c : List (List (ℕ × ℕ))) :
    (∃ y, belowOneCheck (c, y) = true) ↔
      ∃ y : Fin c.length → ℚ, (∀ i, 0 < y i) ∧ y = 1 + (toMatrix c).mulVec y := by
  have hone : (fun _ ↦ ((1 : ℕ) : ℚ)) = (1 : Fin c.length → ℚ) := funext fun _ ↦ by simp
  constructor
  · rintro ⟨y, hy⟩
    rw [belowOneCheck, Bool.and_eq_true, solvesCheck_eq_true_iff, allBelow_eq_true_iff] at hy
    simp only [toVec_nil, sub_zero, hone] at hy
    exact ⟨toVec c.length y, fun i ↦ (blt_zero_entryCode_eq_true_iff y i).1 (hy.2 i), hy.1⟩
  · rintro ⟨y, hpos, hy⟩
    have hy0 : ∀ i, 0 ≤ y i := fun i ↦ (hpos i).le
    refine ⟨rowOf y, ?_⟩
    rw [belowOneCheck, Bool.and_eq_true, solvesCheck_eq_true_iff, allBelow_eq_true_iff]
    simp only [toVec_nil, sub_zero, hone, toVec_rowOf y hy0]
    refine ⟨hy, fun i ↦ (blt_zero_entryCode_eq_true_iff _ _).2 ?_⟩
    rw [entry_rowOf y hy0]
    exact hpos i

/-- A rational vector as the difference of the rows of its positive and its negative part. -/
theorem toVec_rowOf_max_sub {n : ℕ} (w : Fin n → ℚ) :
    toVec n (rowOf fun i ↦ max (w i) 0) - toVec n (rowOf fun i ↦ max (-w i) 0) = w := by
  rw [toVec_rowOf _ fun i ↦ le_max_right _ _, toVec_rowOf _ fun i ↦ le_max_right _ _]
  exact funext fun i ↦ max_zero_sub_max_neg_zero_eq_self (w i)

/-- **The search for "not below one" is complete and sound.** Some tagged pair of rows passes
`notBelowOneCheck` against the code `c` exactly when the matrix of `c` has a nonzero rational
`w = M w`, or a rational solution of `y = 1 + M y` with a coordinate at most `0`. -/
theorem exists_notBelowOneCheck_iff (c : List (List (ℕ × ℕ))) :
    (∃ x, notBelowOneCheck (c, x) = true) ↔
      (∃ w : Fin c.length → ℚ, w ≠ 0 ∧ w = (toMatrix c).mulVec w) ∨
        (∃ y : Fin c.length → ℚ, y = 1 + (toMatrix c).mulVec y ∧ ∃ i, y i ≤ 0) := by
  have hone : (fun _ ↦ ((1 : ℕ) : ℚ)) = (1 : Fin c.length → ℚ) := funext fun _ ↦ by simp
  have hzero : (fun _ ↦ ((0 : ℕ) : ℚ)) = (0 : Fin c.length → ℚ) := funext fun _ ↦ by simp
  constructor
  · rintro ⟨⟨b, up, um⟩, h⟩
    rw [notBelowOneCheck, Bool.and_eq_true, solvesCheck_eq_true_iff,
      anyBelow_eq_true_iff] at h
    obtain ⟨hs, i, hi⟩ := h
    cases b with
    | false =>
      simp only [cond_false, hzero, zero_add, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq] at hs hi
      refine Or.inl ⟨_, fun h0 ↦ hi ?_, hs⟩
      rw [eqCode_entryCode_eq_true_iff]
      exact sub_eq_zero.1 (congrFun h0 i)
    | true =>
      simp only [cond_true, hone] at hs hi
      refine Or.inr ⟨_, hs, i, ?_⟩
      exact sub_nonpos.2 ((ble_entryCode_eq_true_iff _ _ _).1 hi)
  · rintro (⟨w, hw0, hw⟩ | ⟨y, hy, i, hi⟩)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      refine ⟨⟨false, rowOf fun i ↦ max (w i) 0, rowOf fun i ↦ max (-w i) 0⟩, ?_⟩
      rw [notBelowOneCheck, Bool.and_eq_true, solvesCheck_eq_true_iff,
        anyBelow_eq_true_iff, toVec_rowOf_max_sub]
      refine ⟨by simp only [cond_false, hzero, zero_add]; exact hw, i, ?_⟩
      simp only [cond_false, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        eqCode_entryCode_eq_true_iff]
      intro he
      apply hi
      have := congrFun (toVec_rowOf_max_sub w) i
      simp only [Pi.sub_apply, toVec, he, sub_self] at this
      exact this.symm
    · refine ⟨⟨true, rowOf fun i ↦ max (y i) 0, rowOf fun i ↦ max (-y i) 0⟩, ?_⟩
      rw [notBelowOneCheck, Bool.and_eq_true, solvesCheck_eq_true_iff,
        anyBelow_eq_true_iff, toVec_rowOf_max_sub]
      refine ⟨by simp only [cond_true, hone]; exact hy, i, ?_⟩
      simp only [cond_true, ble_entryCode_eq_true_iff]
      have := congrFun (toVec_rowOf_max_sub y) i
      simp only [Pi.sub_apply, toVec] at this
      linarith

/-! ### The tests are primitive recursive -/

section Primrec

open Primrec

/-- The fraction code of an entry is a primitive recursive function of the row and the
position. -/
theorem primrec₂_entryCode : Primrec₂ entryCode :=
  option_some.comp₂ (list_getD (0, 0))

/-- The fraction code of the sum of products of two rows is primitive recursive. -/
theorem primrec_dotCode :
    Primrec fun x : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ↦ dotCode x.1 x.2.1 x.2.2 :=
  FracCode.primrec_sum.comp <| list_map (list_range.comp fst) <|
    (FracCode.primrec₂_mul.comp (primrec₂_entryCode.comp (fst.comp (snd.comp fst)) snd)
      (primrec₂_entryCode.comp (snd.comp (snd.comp fst)) snd)).to₂

/-- The equality test of two fraction codes is primitive recursive. -/
theorem primrec₂_eqCode : Primrec₂ eqCode :=
  Primrec.and.comp₂ FracCode.primrec₂_ble (FracCode.primrec₂_ble.comp snd fst).to₂

/-- A bounded universal test with a primitive recursive bound and body is primitive
recursive. -/
theorem primrec_allBelow {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → ℕ → Bool}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a ↦ allBelow (f a) (g a) :=
  list_foldr (list_range.comp hf) (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂

/-- A bounded existential test with a primitive recursive bound and body is primitive
recursive. -/
theorem primrec_anyBelow {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → ℕ → Bool}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a ↦ anyBelow (f a) (g a) :=
  list_foldr (list_range.comp hf) (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂

/-- The solution test is a primitive recursive function of the code, the constant and the
two rows. -/
theorem primrec_solvesCheck :
    Primrec fun x : List (List (ℕ × ℕ)) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ↦
      solvesCheck x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hrow : Primrec₂ fun (x : List (List (ℕ × ℕ)) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))
      (i : ℕ) ↦ rowCheck x.1 x.2.1 x.2.2.1 x.2.2.2 i := by
    have hc : Primrec fun y : (List (List (ℕ × ℕ)) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
        y.1.1 := fst.comp fst
    have hr : Primrec fun y : (List (List (ℕ × ℕ)) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
        y.1.1.getD y.2 [] := (list_getD []).comp hc snd
    have hup : Primrec fun y : (List (List (ℕ × ℕ)) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
        y.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
    have hum : Primrec fun y : (List (List (ℕ × ℕ)) × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
        y.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
    have hn := list_length.comp hc
    refine Primrec₂.mk ?_
    exact primrec₂_eqCode.comp
      (FracCode.primrec₂_add.comp (primrec₂_entryCode.comp hup snd)
        (primrec_dotCode.comp (Primrec.pair hn (Primrec.pair hr hum))))
      (FracCode.primrec₂_add.comp (FracCode.primrec_ofNat.comp (fst.comp (snd.comp fst)))
        (FracCode.primrec₂_add.comp (primrec₂_entryCode.comp hum snd)
          (primrec_dotCode.comp (Primrec.pair hn (Primrec.pair hr hup)))))
  exact primrec_allBelow (list_length.comp fst) hrow

/-- The test of a candidate certificate of "below one" is primitive recursive. -/
theorem primrec_belowOneCheck : Primrec belowOneCheck :=
  Primrec.and.comp
    (primrec_solvesCheck.comp (Primrec.pair fst (Primrec.pair (const 1)
      (Primrec.pair snd (const [])))))
    (primrec_allBelow (list_length.comp fst)
      (FracCode.primrec₂_blt.comp (const (FracCode.ofNat 0))
        (primrec₂_entryCode.comp (snd.comp fst) snd)).to₂)

/-- The test of a candidate certificate of "not below one" is primitive recursive. -/
theorem primrec_notBelowOneCheck : Primrec notBelowOneCheck := by
  have hb : Primrec fun y : (List (List (ℕ × ℕ)) × Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
      y.1.2.1 := fst.comp (snd.comp fst)
  have hup : Primrec fun y : (List (List (ℕ × ℕ)) × Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
      y.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hum : Primrec fun y : (List (List (ℕ × ℕ)) × Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) × ℕ ↦
      y.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  refine Primrec.and.comp
    (primrec_solvesCheck.comp (Primrec.pair fst (Primrec.pair
      (Primrec.cond (fst.comp snd) (const 1) (const 0))
      (Primrec.pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))))
    (primrec_anyBelow (list_length.comp fst) (Primrec.cond hb
      (FracCode.primrec₂_ble.comp (primrec₂_entryCode.comp hup snd)
        (primrec₂_entryCode.comp hum snd))
      (Primrec.not.comp (primrec₂_eqCode.comp (primrec₂_entryCode.comp hup snd)
        (primrec₂_entryCode.comp hum snd)))).to₂)

end Primrec

/-! ### The decision -/

/-- **Every matrix of nonnegative rationals has a code.** A square matrix of nonnegative
rationals indexed by `Fin n` is the matrix of a code with `n` rows, read along the identity
of `Fin n`. -/
theorem exists_toMatrix_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, 0 ≤ M i j) :
    ∃ c : List (List (ℕ × ℕ)), ∃ h : c.length = n,
      ∀ i j, toMatrix c i j = M (Fin.cast h i) (Fin.cast h j) := by
  refine ⟨List.ofFn fun i ↦ rowOf (M i), List.length_ofFn, fun i j ↦ ?_⟩
  have hi : (List.ofFn fun i ↦ rowOf (M i)).getD i [] =
      rowOf (M (Fin.cast List.length_ofFn i)) := by
    have hlt : (i : ℕ) < n := (Fin.cast List.length_ofFn i).2
    simp [List.getD_eq_getElem?_getD, hlt]
    rfl
  rw [toMatrix, hi]
  exact entry_rowOf _ (hM _) (Fin.cast List.length_ofFn j)

/-- **"The spectral radius is below one" is decidable on codes.** The codes of square
matrices of nonnegative rationals whose matrix, read in `ℂ` through `ℝ`, has spectral radius
below one form a computable predicate. -/
theorem computablePred_spectralRadius_lt_one :
    ComputablePred fun c : List (List (ℕ × ℕ)) ↦
      spectralRadius ℂ (((toMatrix c).map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 :=
  ComputablePred.of_exists_of_exists_not belowOneCheck notBelowOneCheck
    primrec_belowOneCheck.to_comp primrec_notBelowOneCheck.to_comp
    (fun c ↦ (Matrix.spectralRadius_ratCast_lt_one_iff_exists_pos _ (toMatrix_nonneg c)).trans
      (exists_belowOneCheck_iff c).symm)
    (fun c ↦ (Matrix.not_spectralRadius_ratCast_lt_one_iff _ (toMatrix_nonneg c)).trans
      (exists_notBelowOneCheck_iff c).symm)

end RatMatrixCode
