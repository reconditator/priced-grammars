/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.RatMatrixRadiusDecidable
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.Computability.RatMatrixRealRadiusDecidable

/-!
# The radius of a diagonal block is decidable on codes of nonnegative rational matrices

On the codes `RatMatrixCode.toMatrix` reads, paired with a list of indices naming a set of
coordinates, the radius of the diagonal block on that set (`Matrix.componentRadius`) is compared
with one by a computable procedure: "at most one", "below one" and "equal to one" are computable
predicates of the pair.

## Main definitions

* `RatMatrixCode.blockCode` — the code of the matrix with every entry outside the rows and the
  columns a list names replaced by `0`.
* `RatMatrixCode.listedSet` — the set of coordinates a list of natural numbers names.

## Main results

* `RatMatrixCode.toMatrix_blockCode` — the block code names the block of the matrix.
* `RatMatrixCode.realRadius_blockCode` — the real spectral radius of the block code's matrix is
  the radius of the diagonal block of the code's matrix on the listed set.
* `RatMatrixCode.computablePred_componentRadius_le_one`,
  `RatMatrixCode.computablePred_componentRadius_lt_one`,
  `RatMatrixCode.computablePred_componentRadius_eq_one` — the three comparisons with one are
  computable predicates of a list and a code. No hypothesis: every code names a matrix of
  nonnegative rationals, and every list names a set (indices past the size are ignored).

## Modeling decisions

* Codes and the reading of pairs are those of `RatMatrixCode`. A set of coordinates is given by
  a list of natural numbers: the coordinate `i` is in the set when `(i : ℕ)` occurs on the list.
* The radius of a block is the library's `Matrix.componentRadius`, the real spectral radius of
  `Matrix.blockOn`; nothing requires the set to be a strongly connected class.

## Scope

* Whether a listed set is a strongly connected class of the matrix is not decided here.
* The decisions are by unbounded search: no bound on their running time is stated here.

## Tags

spectral radius, diagonal block, computable predicate, rational matrix
-/

@[expose] public section

noncomputable section

namespace RatMatrixCode

/-- The code of the block of a code's matrix on the coordinates a list names: the entries outside
the listed rows and columns are replaced by the pair naming `0`. -/
def blockCode (l : List ℕ) (c : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  (List.range c.length).map fun i ↦ (List.range c.length).map fun j ↦
    if i ∈ l ∧ j ∈ l then (c.getD i []).getD j (0, 0) else (0, 0)

/-- The set of coordinates of `Fin n` a list of natural numbers names. -/
def listedSet (l : List ℕ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (i : ℕ) ∈ l

/-- The block code has as many rows as the code. -/
theorem length_blockCode (l : List ℕ) (c : List (List (ℕ × ℕ))) :
    (blockCode l c).length = c.length := by
  simp [blockCode]

/-- **The block code names the block**: entry `(i, j)` is the entry of the code's matrix when
both `i` and `j` are listed, and `0` otherwise. -/
theorem toMatrix_blockCode (l : List ℕ) (c : List (List (ℕ × ℕ)))
    (i j : Fin (blockCode l c).length) :
    toMatrix (blockCode l c) i j = if (i : ℕ) ∈ l ∧ (j : ℕ) ∈ l then
      toMatrix c (Fin.cast (length_blockCode l c) i) (Fin.cast (length_blockCode l c) j)
      else 0 := by
  have hi : (i : ℕ) < c.length := length_blockCode l c ▸ i.2
  have hj : (j : ℕ) < c.length := length_blockCode l c ▸ j.2
  unfold toMatrix entry
  by_cases h : (i : ℕ) ∈ l ∧ (j : ℕ) ∈ l
  · simp [blockCode, List.getD_eq_getElem?_getD, hi, hj, h]
    rfl
  · simp [blockCode, List.getD_eq_getElem?_getD, hi, hj, h]

/-- **The block code reads the radius of the block**: the real spectral radius of its matrix is
the radius of the diagonal block of the code's matrix on the listed set. -/
theorem realRadius_blockCode (l : List ℕ) (c : List (List (ℕ × ℕ))) :
    ((toMatrix (blockCode l c)).map ((↑) : ℚ → ℝ)).realRadius =
      ((toMatrix c).map ((↑) : ℚ → ℝ)).componentRadius (listedSet l c.length) := by
  rw [Matrix.componentRadius_eq]
  let Q : Matrix (Fin c.length) (Fin c.length) ℚ :=
    Matrix.of fun i j ↦ if (i : ℕ) ∈ l ∧ (j : ℕ) ∈ l then toMatrix c i j else 0
  have hQ : Q.map ((↑) : ℚ → ℝ) =
      ((toMatrix c).map ((↑) : ℚ → ℝ)).blockOn (listedSet l c.length : Set (Fin c.length)) := by
    ext i j
    by_cases h : (i : ℕ) ∈ l ∧ (j : ℕ) ∈ l <;> simp [Q, Matrix.blockOn, listedSet, h]
  unfold Matrix.realRadius
  rw [spectralRadius_eq_of_fin_cast (length_blockCode l c) _ Q
    fun i j ↦ by rw [toMatrix_blockCode]; rfl, hQ]

/-- The block code is primitive recursive in the list and the code. -/
theorem primrec_blockCode :
    Primrec fun x : List ℕ × List (List (ℕ × ℕ)) ↦ blockCode x.1 x.2 := by
  open Primrec in
  have hmem : PrimrecRel fun (b : ℕ) (L : List ℕ) ↦ b ∈ L :=
    (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun x ↦ by simp
  have hin : PrimrecPred fun y : ((List ℕ × List (List (ℕ × ℕ))) × ℕ) × ℕ ↦
      y.1.2 ∈ y.1.1.1 ∧ y.2 ∈ y.1.1.1 :=
    (hmem.comp (snd.comp fst) (fst.comp (fst.comp fst))).and
      (hmem.comp snd (fst.comp (fst.comp fst)))
  have hent : Primrec fun y : ((List ℕ × List (List (ℕ × ℕ))) × ℕ) × ℕ ↦
      ((y.1.1.2.getD y.1.2 []).getD y.2 (0, 0)) :=
    (list_getD (0, 0)).comp ((list_getD []).comp (snd.comp (fst.comp fst)) (snd.comp fst)) snd
  exact list_map (list_range.comp (list_length.comp snd))
    (list_map (list_range.comp (list_length.comp (snd.comp fst)))
      (Primrec.ite hin hent (const (0, 0))).to₂).to₂

/-- **"The radius of the block is at most one" is decidable** on a list and a code. -/
theorem computablePred_componentRadius_le_one :
    ComputablePred fun x : List ℕ × List (List (ℕ × ℕ)) ↦
      ((toMatrix x.2).map ((↑) : ℚ → ℝ)).componentRadius (listedSet x.1 x.2.length) ≤ 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_realRadius_le_one
  refine ComputablePred.computable_iff.2 ⟨fun x ↦ f (blockCode x.1 x.2),
    hf.comp primrec_blockCode.to_comp, ?_⟩
  funext x
  rw [← realRadius_blockCode]
  exact congrFun hfeq _

/-- **"The radius of the block is below one" is decidable** on a list and a code. -/
theorem computablePred_componentRadius_lt_one :
    ComputablePred fun x : List ℕ × List (List (ℕ × ℕ)) ↦
      ((toMatrix x.2).map ((↑) : ℚ → ℝ)).componentRadius (listedSet x.1 x.2.length) < 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_spectralRadius_lt_one
  refine ComputablePred.computable_iff.2 ⟨fun x ↦ f (blockCode x.1 x.2),
    hf.comp primrec_blockCode.to_comp, ?_⟩
  funext x
  rw [← realRadius_blockCode, Matrix.realRadius_lt_one_iff]
  exact congrFun hfeq _

/-- **"The radius of the block is one" is decidable** on a list and a code. -/
theorem computablePred_componentRadius_eq_one :
    ComputablePred fun x : List ℕ × List (List (ℕ × ℕ)) ↦
      ((toMatrix x.2).map ((↑) : ℚ → ℝ)).componentRadius (listedSet x.1 x.2.length) = 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_componentRadius_le_one
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.1 computablePred_componentRadius_lt_one
  refine ComputablePred.computable_iff.2 ⟨fun x ↦ f x && !g x,
    Primrec.and.to_comp.comp hf (Primrec.not.to_comp.comp hg), ?_⟩
  funext x
  have h1 := congrFun hfeq x
  have h2 := congrFun hgeq x
  refine propext ((eq_iff_le_not_lt (α := ℝ)).trans ?_)
  rw [h1, h2]
  simp

end RatMatrixCode
