/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.RatMatrixRadiusDecidable
public import PricedGrammars.Pricing.PricingOutput

/-!
# "This law is safe" is decidable on codes of finite grammars with rational rows

A law is safe when it is proper (every row of a rule with productions sums to one), strictly
positive and subcritical (the mean matrix has spectral radius below one). On a finite grammar
whose law has rational rows, each of the three is decided from a finite code of the grammar and
its law, uniformly in the code. Subcriticality is read off a code of the mean matrix, computed
from the law's code by a primitive recursive map, and decided by
`RatMatrixCode.computablePred_spectralRadius_lt_one`; properness and strict positivity are
primitive recursive tests on the rows. A code names a skeleton only when it passes the row check
(no rule of the code has an empty list of productions), itself a primitive recursive test; every
decision below includes it. Every finite skeleton, with a law of nonnegative
rational rows, is, after a relabelling of its rules and productions, the skeleton and law of a
code, with the same mean matrix up to the relabelling.

## Main definitions

* `PricedGrammars.LawCode` — a code of a finite grammar with a law of rational rows.
* `PricedGrammars.LawCode.NoEmptyRow` — the row check: every rule of the code has a production.
* `PricedGrammars.LawCode.skeleton`, `PricedGrammars.LawCode.law` — the skeleton on
  `Fin c.length` and the law a code that passes the row check names.
* `PricedGrammars.LawCode.matrixCode` — the code of the mean matrix, in the matrix codes of
  `RatMatrixCode`.
* `PricedGrammars.LawCode.RowsCheck` — the test of properness and strict positivity on the
  rows of a code.

## Main results

* `PricedGrammars.LawCode.computablePred_isSubcriticalLaw` — the codes that pass the row check
  and whose law is subcritical form a computable predicate. Zero entries are allowed, and the
  law need not be proper.
* `PricedGrammars.LawCode.computablePred_isSafe` — the codes that pass the row check and whose
  law is proper, strictly positive and subcritical form a computable predicate.
* `PricedGrammars.LawCode.primrecPred_noEmptyRow` — the row check is primitive recursive.
* `PricedGrammars.LawCode.primrec_matrixCode` — the code of the mean matrix is primitive
  recursive in the law's code;
  `PricedGrammars.LawCode.isSubcriticalLaw_iff_spectralRadius_toMatrix_lt_one` — the law of
  a code is subcritical exactly when the matrix of `matrixCode` has spectral radius below one.
* `PricedGrammars.LawCode.exists_lawCode`, `PricedGrammars.LawCode.exists_lawCode_iff` — every
  skeleton on a finite type of rules with a law of nonnegative rational entries
  has a code passing the row check: a
  bijection of the rules and, rule by rule, of the productions carries multiplicities and the
  law onto those of the code, the mean matrix is the reindexed one, and the law is proper,
  strictly positive, subcritical exactly when the code's law is.
* `PricedGrammars.Skeleton.isSubcriticalLaw_iff_of_equiv`,
  `PricedGrammars.Skeleton.isProperLaw_iff_of_equiv`,
  `PricedGrammars.Skeleton.isPositiveLaw_iff_of_equiv` — the three clauses of safety do not
  see a relabelling of rules and productions keeping multiplicities and the law;
  `Matrix.spectralRadius_reindex` — nor does the spectral radius.

## Modeling decisions

* A code is a `List (List (List ℕ × (ℕ × ℕ)))`: the rules are the positions `0, …, n - 1` of
  the outer list, and the productions of rule `i` the entries of its list, each a list of
  references and a pair `(a, b)` naming the probability `a / (b + 1)`, so zero is allowed.
  The multiplicity of rule `j` in a production is the number of times `j` occurs on its list
  of references; a reference at or past `n` names no rule and is not counted.
* The skeleton of a code is formed under the proof of the row check, so it has no rule without
  productions; a code with an empty list names no skeleton, and the decisions on codes read
  "the code passes the row check and its law is …" (`∃ h : NoEmptyRow c, …`).
* Charges and surcharges play no part in safety; the skeleton of a code carries surcharge `0`
  at every production.
* The law of a code is any array of nonnegative rationals: properness is a clause of the
  safe test, not a condition on codes. In the bridge the law's entries are nonnegative (the
  first clause of `Skeleton.IsProperLaw`), since a code names only nonnegative rationals.
* Computability is that of Mathlib's `ComputablePred` on the `Primcodable` instance of lists.

## Scope

* The decision of subcriticality is by unbounded search
  (`RatMatrixCode.computablePred_spectralRadius_lt_one`): no bound on its running time is
  stated here.
* Only laws with rational entries are treated; real entries are not treated here.
* Finishing and criticality (spectral radius exactly one) are not decided here.

## Tags

subcritical law, safe law, computable predicate, rational law, mean matrix
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Matrix

/-- **The spectral radius does not see a relabelling of the indices.** -/
theorem spectralRadius_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℂ) :
    spectralRadius ℂ (M.reindex e e) = spectralRadius ℂ M := by
  unfold spectralRadius
  rw [show M.reindex e e = Matrix.reindexAlgEquiv ℂ ℂ e M from rfl, AlgEquiv.spectrum_eq]

end Matrix

namespace PricedGrammars

namespace Skeleton

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **The mean matrix is read through a relabelling of rules and productions**: along a
bijection of the rules and, rule by rule, of the productions keeping multiplicities and the
law, the mean matrix is the reindexed one. -/
theorem meanMatrix_eq_reindex_of_equiv {G : Skeleton V} {H : Skeleton W} (e : V ≃ W)
    (ι : ∀ R, G.Production R ≃ H.Production (e R))
    (hmult : ∀ R (p : G.Production R) S, H.mult (e R) (ι R p) (e S) = G.mult R p S)
    (Q : G.ProdFun) (Q' : H.ProdFun) (hQ : ∀ R (p : G.Production R), Q' (e R) (ι R p) = Q R p) :
    H.meanMatrix Q' = (G.meanMatrix Q).reindex e e := by
  ext R' S'
  obtain ⟨R, rfl⟩ := e.surjective R'
  obtain ⟨S, rfl⟩ := e.surjective S'
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
    meanMatrix_apply, meanMatrix_apply, ← (ι R).sum_comp]
  simp only [hQ, hmult]

/-- **A law is subcritical exactly when its relabelling is**, along a bijection of the rules
and, rule by rule, of the productions keeping multiplicities and the law. -/
theorem isSubcriticalLaw_iff_of_equiv [DecidableEq V] [DecidableEq W] {G : Skeleton V}
    {H : Skeleton W} (e : V ≃ W) (ι : ∀ R, G.Production R ≃ H.Production (e R))
    (hmult : ∀ R (p : G.Production R) S, H.mult (e R) (ι R p) (e S) = G.mult R p S)
    (Q : G.ProdFun) (Q' : H.ProdFun) (hQ : ∀ R (p : G.Production R), Q' (e R) (ι R p) = Q R p) :
    H.IsSubcriticalLaw Q' ↔ G.IsSubcriticalLaw Q := by
  unfold IsSubcriticalLaw
  rw [meanMatrix_eq_reindex_of_equiv e ι hmult Q Q' hQ,
    show ((G.meanMatrix Q).reindex e e).map Complex.ofReal =
      ((G.meanMatrix Q).map Complex.ofReal).reindex e e from rfl,
    Matrix.spectralRadius_reindex]

/-- **A law is proper exactly when its relabelling is**, along a bijection of the rules and,
rule by rule, of the productions carrying the law. -/
theorem isProperLaw_iff_of_equiv {G : Skeleton V} {H : Skeleton W} (e : V ≃ W)
    (ι : ∀ R, G.Production R ≃ H.Production (e R)) (Q : G.ProdFun) (Q' : H.ProdFun)
    (hQ : ∀ R (p : G.Production R), Q' (e R) (ι R p) = Q R p) :
    H.IsProperLaw Q' ↔ G.IsProperLaw Q := by
  have hsum : ∀ R, ∑ p, Q' (e R) p = ∑ p, Q R p := fun R ↦ by
    rw [← (ι R).sum_comp]
    simp only [hQ]
  have hall : ∀ P : ℝ → Prop, (∀ R (p : H.Production (e R)), P (Q' (e R) p)) ↔
      ∀ R p, P (Q R p) := fun P ↦ forall_congr' fun R ↦ by
    rw [(ι R).surjective.forall]
    simp only [hQ]
  unfold IsProperLaw
  simp only [e.surjective.forall, hsum]
  rw [hall (0 ≤ ·)]

/-- **A law is strictly positive exactly when its relabelling is**, along a bijection of the
rules and, rule by rule, of the productions carrying the law. -/
theorem isPositiveLaw_iff_of_equiv {G : Skeleton V} {H : Skeleton W} (e : V ≃ W)
    (ι : ∀ R, G.Production R ≃ H.Production (e R)) (Q : G.ProdFun) (Q' : H.ProdFun)
    (hQ : ∀ R (p : G.Production R), Q' (e R) (ι R p) = Q R p) :
    H.IsPositiveLaw Q' ↔ G.IsPositiveLaw Q := by
  unfold IsPositiveLaw
  rw [e.surjective.forall]
  exact forall_congr' fun R ↦ by
    rw [(ι R).surjective.forall]
    simp only [hQ]

end Skeleton

/-- A **code of a finite grammar with a law of rational rows**: a list of rules, each a list of
productions, each production a list of references and a pair `(a, b)` naming the probability
`a / (b + 1)`. -/
abbrev LawCode : Type := List (List (List ℕ × (ℕ × ℕ)))

namespace LawCode

open RatMatrixCode

/-- The productions of rule `i` a code names: the list at position `i`, empty past the end. -/
def row (c : LawCode) (i : ℕ) : List (List ℕ × (ℕ × ℕ)) := c.getD i []

/-- The nonnegative rational `a / (b + 1)` a pair `(a, b)` names. -/
def prob (t : ℕ × ℕ) : ℚ := (t.1 : ℚ) / (t.2 + 1)

/-- **The row check**: every rule of the code has at least one production. -/
def NoEmptyRow (c : LawCode) : Prop := ∀ i ∈ List.range c.length, c.row i ≠ []

/-- The row check is a primitive recursive predicate of codes. -/
theorem primrecPred_noEmptyRow : PrimrecPred NoEmptyRow := by
  have hrow : Primrec fun x : ℕ × LawCode ↦ x.2.row x.1 :=
    (Primrec.list_getD []).comp Primrec.snd Primrec.fst
  have hR : PrimrecRel fun (i : ℕ) (c : LawCode) ↦ c.row i ≠ [] :=
    (Primrec.eq.comp hrow (Primrec.const [])).not
  exact (hR.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length) Primrec.id).of_eq
    fun c ↦ Iff.rfl

/-- **The skeleton a code names**, on the rules `Fin c.length`, formed on a code that passes
the row check: the productions of rule `i` are the positions of its list, the multiplicity of
rule `j` in a production is the number of times `j` occurs on its list of references, and every
surcharge is `0`. -/
def skeleton (c : LawCode) (_h : NoEmptyRow c) : Skeleton (Fin c.length) where
  Production i := Fin (c.row i).length
  eFin _ := inferInstance
  nonempty i := ⟨⟨0, List.length_pos_iff.2 (_h i (List.mem_range.2 i.2))⟩⟩
  mult i p j := ((c.row i).get p).1.count (j : ℕ)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law a code names**: at each production, the rational its pair names. -/
def law (c : LawCode) (h : NoEmptyRow c) : (skeleton c h).ProdFun :=
  fun i p ↦ (prob ((c.row i).get p).2 : ℝ)

/-- The fraction code of the mean-matrix entry `(i, j)`: the sum over the productions of
rule `i` of the probability times the number of times `j` occurs among the references. -/
def meanEntryCode (c : LawCode) (i j : ℕ) : FracCode :=
  FracCode.sum ((c.row i).map fun t ↦ FracCode.mul (some t.2) (FracCode.ofNat (t.1.count j)))

/-- **The code of the mean matrix** of a code's law, a square matrix code with as many rows
as the law's code. -/
def matrixCode (c : LawCode) : List (List (ℕ × ℕ)) :=
  (List.range c.length).map fun i ↦
    (List.range c.length).map fun j ↦ (meanEntryCode c i j).getD (0, 0)

/-- The code of the mean matrix has as many rows as the law's code. -/
theorem length_matrixCode (c : LawCode) : (matrixCode c).length = c.length := by
  simp [matrixCode]

/-- The fraction code of a pair names the rational the pair names. -/
theorem ofFracCode_some_eq_ofReal (p : ℕ × ℕ) :
    ENNReal.ofFracCode (some p) = ENNReal.ofReal (prob p) := by
  have := ofFracCode_entryCode [p] 0
  simpa [entryCode, entry, prob] using this

/-- The fraction code of a mean-matrix entry names the rational sum it codes. -/
theorem ofFracCode_meanEntryCode (c : LawCode) (i j : ℕ) :
    ENNReal.ofFracCode (meanEntryCode c i j) =
      ENNReal.ofReal (((c.row i).map fun t ↦ prob t.2 * t.1.count j).sum : ℚ) := by
  rw [meanEntryCode, ENNReal.ofFracCode_sum, List.map_map]
  induction c.row i with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih, ENNReal.ofFracCode_mul, ofFracCode_some_eq_ofReal, ENNReal.ofFracCode_ofNat]
    have hp : 0 ≤ prob t.2 := by unfold prob; positivity
    have hs : 0 ≤ (l.map fun t ↦ prob t.2 * (t.1.count j : ℚ)).sum :=
      List.sum_nonneg (by
        simp only [List.mem_map]
        rintro _ ⟨u, -, rfl⟩
        unfold prob
        positivity)
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      ENNReal.ofReal_add (by exact_mod_cast mul_nonneg hp (Nat.cast_nonneg _))
      (by exact_mod_cast hs), ENNReal.ofReal_mul (by exact_mod_cast hp), ENNReal.ofReal_natCast]

/-- The fraction code of a mean-matrix entry is never the code of `∞`. -/
theorem meanEntryCode_ne_none (c : LawCode) (i j : ℕ) : meanEntryCode c i j ≠ none := by
  intro h
  have h' := congrArg ENNReal.ofFracCode h
  rw [ofFracCode_meanEntryCode, ENNReal.ofFracCode_none] at h'
  exact ENNReal.ofReal_ne_top h'

/-- The mean-matrix entry `(i, j)` of a code's law is the rational sum over the productions of rule
`i` of the probability times the number of references to `j`. Here the code passes the row check. -/
theorem meanMatrix_skeleton_apply (c : LawCode) (h : NoEmptyRow c) (i j : Fin c.length) :
    (skeleton c h).meanMatrix (law c h) i j =
      (((c.row i).map fun t ↦ prob t.2 * t.1.count (j : ℕ)).sum : ℚ) := by
  rw [Skeleton.meanMatrix_apply]
  have hs := Fin.sum_univ_fun_getElem (c.row i)
    (fun t ↦ (prob t.2 : ℝ) * (t.1.count (j : ℕ) : ℝ))
  rw [Rat.cast_list_sum, List.map_map]
  refine hs.trans (congrArg List.sum (List.map_congr_left fun t _ ↦ ?_))
  simp

/-- The matrix of `matrixCode` holds at `(i, j)` the rational sum over the productions of rule `i`
of the probability times the number of references to `j`. -/
theorem toMatrix_matrixCode_apply (c : LawCode) (i j : Fin (matrixCode c).length) :
    toMatrix (matrixCode c) i j =
      ((c.row i).map fun t ↦ prob t.2 * t.1.count (j : ℕ)).sum := by
  have hi : (i : ℕ) < c.length := length_matrixCode c ▸ i.2
  have hj : (j : ℕ) < c.length := length_matrixCode c ▸ j.2
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (meanEntryCode_ne_none c i j)
  have hrow : (matrixCode c).getD i [] = (List.range c.length).map fun j ↦
      (meanEntryCode c i j).getD (0, 0) := by
    simp [matrixCode, List.getD_eq_getElem?_getD, hi]
  have hent : entry ((matrixCode c).getD i []) j = prob p := by
    rw [hrow]
    simp [entry, List.getD_eq_getElem?_getD, hj, hp, prob]
  rw [toMatrix, hent]
  have h := ofFracCode_meanEntryCode c i j
  rw [hp, ofFracCode_some_eq_ofReal, ENNReal.ofReal_eq_ofReal_iff (by unfold prob; positivity)
    (by exact_mod_cast List.sum_nonneg (by
        simp only [List.mem_map]
        rintro _ ⟨u, -, rfl⟩
        unfold prob
        positivity))] at h
  exact_mod_cast h

/-- **The law of a code is subcritical exactly when the matrix of `matrixCode` has spectral radius
below one.** Here the code passes the row check. -/
theorem isSubcriticalLaw_iff_spectralRadius_toMatrix_lt_one (c : LawCode) (h : NoEmptyRow c) :
    (skeleton c h).IsSubcriticalLaw (law c h) ↔
        spectralRadius ℂ (((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).map Complex.ofReal) <
        1 := by
  have hM : (skeleton c h).meanMatrix (law c h) = ((toMatrix (matrixCode c)).map
      ((↑) : ℚ → ℝ)).reindex (finCongr (length_matrixCode c)) (finCongr (length_matrixCode c)) := by
    ext i j
    rw [meanMatrix_skeleton_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      toMatrix_matrixCode_apply]
    rfl
  unfold Skeleton.IsSubcriticalLaw
  rw [hM, show (((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).reindex
      (finCongr (length_matrixCode c)) (finCongr (length_matrixCode c))).map Complex.ofReal =
      ((((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ))).map Complex.ofReal).reindex
      (finCongr (length_matrixCode c)) (finCongr (length_matrixCode c)) from rfl,
    Matrix.spectralRadius_reindex]

section Primrec

open Primrec

/-- The number of occurrences of a natural number on a list is primitive recursive. -/
theorem primrec₂_count : Primrec₂ fun (l : List ℕ) (j : ℕ) ↦ l.count j := by
  have h : Primrec fun x : List ℕ × ℕ ↦
      x.1.foldr (fun b n ↦ if b = x.2 then n + 1 else n) 0 :=
    list_foldr fst (const 0)
      (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst)) (succ.comp (snd.comp snd))
        (snd.comp snd)).to₂
  refine h.of_eq fun x ↦ ?_
  obtain ⟨l, j⟩ := x
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons] at ih ⊢
    rw [ih, List.count_cons]
    by_cases hb : b = j <;> simp [hb]

/-- The fraction code of a mean-matrix entry is primitive recursive in the code and the entry. -/
theorem primrec_meanEntryCode :
    Primrec fun x : LawCode × ℕ × ℕ ↦ meanEntryCode x.1 x.2.1 x.2.2 :=
  FracCode.primrec_sum.comp (list_map ((list_getD []).comp fst (fst.comp snd))
    (FracCode.primrec₂_mul.comp (option_some.comp (snd.comp snd))
      (FracCode.primrec_ofNat.comp (primrec₂_count.comp (fst.comp snd)
        (snd.comp (snd.comp fst))))).to₂)

/-- **The code of the mean matrix is primitive recursive in the law's code.** -/
theorem primrec_matrixCode : Primrec matrixCode :=
  list_map (list_range.comp list_length)
    (list_map (list_range.comp (list_length.comp fst))
      (option_getD.comp (primrec_meanEntryCode.comp
        (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp fst) snd))) (const (0, 0))).to₂).to₂

end Primrec

/-- **"The law is subcritical" is decidable on codes.** The codes that pass the row check and
whose law has a mean matrix of spectral radius below one form a computable predicate. -/
theorem computablePred_isSubcriticalLaw :
    ComputablePred fun c : LawCode ↦
      ∃ h : NoEmptyRow c, (skeleton c h).IsSubcriticalLaw (law c h) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_spectralRadius_lt_one
  obtain ⟨_, hg⟩ := primrecPred_noEmptyRow
  refine ComputablePred.computable_iff.2 ⟨fun c ↦ decide (NoEmptyRow c) && f (matrixCode c),
    Primrec.and.to_comp.comp hg.to_comp (hf.comp primrec_matrixCode.to_comp), ?_⟩
  funext c
  apply propext
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← congrFun hfeq (matrixCode c)]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨h, (isSubcriticalLaw_iff_spectralRadius_toMatrix_lt_one c h).1 hs⟩,
    fun ⟨h, hs⟩ ↦ ⟨h, (isSubcriticalLaw_iff_spectralRadius_toMatrix_lt_one c h).2 hs⟩⟩

/-- The fraction code of the sum of the probabilities of the productions of rule `i`. -/
def rowSumCode (c : LawCode) (i : ℕ) : FracCode :=
  FracCode.sum ((c.row i).map fun t ↦ some t.2)

/-- **The test on the rows** of a code: at every rule, every probability is positive, and the
probabilities sum to one unless the rule has no production. -/
def RowsCheck (c : LawCode) : Prop :=
  ∀ i ∈ List.range c.length, (∀ t ∈ c.row i, t.2.1 ≠ 0) ∧
    (c.row i = [] ∨ eqCode (rowSumCode c i) (FracCode.ofNat 1) = true)

/-- The rational a pair names is nonnegative. -/
theorem prob_nonneg (t : ℕ × ℕ) : 0 ≤ prob t := by unfold prob; positivity

/-- The rational a pair names is positive exactly when its numerator is not `0`. -/
theorem prob_pos_iff (t : ℕ × ℕ) : 0 < prob t ↔ t.1 ≠ 0 := by
  unfold prob
  rw [div_pos_iff_of_pos_right (by positivity)]
  exact_mod_cast Nat.pos_iff_ne_zero

/-- The fraction code of a row sum names the rational sum of the row's probabilities. -/
theorem ofFracCode_rowSumCode (c : LawCode) (i : ℕ) :
    ENNReal.ofFracCode (rowSumCode c i) =
      ENNReal.ofReal (((c.row i).map fun t ↦ prob t.2).sum : ℚ) := by
  rw [rowSumCode, ENNReal.ofFracCode_sum, List.map_map]
  induction c.row i with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih, ofFracCode_some_eq_ofReal, Rat.cast_add, ENNReal.ofReal_add
      (by exact_mod_cast prob_nonneg _)
      (by exact_mod_cast List.sum_nonneg (by
        simp only [List.mem_map]
        rintro _ ⟨u, -, rfl⟩
        exact prob_nonneg _))]

/-- The sum of the law of a code over the productions of a rule is the row's rational sum. Here the
code passes the row check. -/
theorem sum_law (c : LawCode) (h : NoEmptyRow c) (i : Fin c.length) :
    ∑ p : (skeleton c h).Production i, law c h i p =
      (((c.row i).map fun t ↦ prob t.2).sum : ℚ) := by
  rw [Rat.cast_list_sum, List.map_map]
  exact Fin.sum_univ_fun_getElem (c.row i) (fun t ↦ (prob t.2 : ℝ))

/-- **The test on the rows holds exactly when the law of the code is proper and strictly positive.**
Here the code passes the row check. -/
theorem rowsCheck_iff (c : LawCode) (h : NoEmptyRow c) :
    RowsCheck c ↔
      (skeleton c h).IsProperLaw (law c h) ∧ (skeleton c h).IsPositiveLaw (law c h) := by
  have hpos : ∀ i : Fin c.length, (∀ t ∈ c.row i, t.2.1 ≠ 0) ↔
      ∀ p : (skeleton c h).Production i, 0 < law c h i p := by
    intro i
    simp only [law, Rat.cast_pos, prob_pos_iff]
    exact ⟨fun h' p ↦ h' _ (List.get_mem _ _), fun h' t ht ↦ by
      obtain ⟨p, rfl⟩ := List.get_of_mem ht
      exact h' p⟩
  have hsum : ∀ i : Fin c.length, eqCode (rowSumCode c i) (FracCode.ofNat 1) = true ↔
      ∑ p : (skeleton c h).Production i, law c h i p = 1 := by
    intro i
    rw [eqCode_eq_true_iff, ofFracCode_rowSumCode, ENNReal.ofFracCode_ofNat, Nat.cast_one,
      ENNReal.ofReal_eq_one, sum_law]
  constructor
  · intro hc
    refine ⟨⟨fun i p ↦ Rat.cast_nonneg.2 (prob_nonneg _), fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · obtain ⟨-, h2⟩ := hc i (List.mem_range.2 i.2)
      exact (hsum i).1 (h2.resolve_left (h i (List.mem_range.2 i.2)))
    · exact (hpos i).1 (hc i (List.mem_range.2 i.2)).1
  · rintro ⟨⟨-, hpr⟩, hps⟩ i hi
    have hi' := List.mem_range.1 hi
    exact ⟨(hpos ⟨i, hi'⟩).2 (hps _), Or.inr ((hsum ⟨i, hi'⟩).2 (hpr _))⟩

/-- The test on the rows is a primitive recursive predicate of codes. -/
theorem primrecPred_rowsCheck : PrimrecPred RowsCheck := by
  have hrow : Primrec fun x : ℕ × LawCode ↦ x.2.row x.1 :=
    (Primrec.list_getD []).comp Primrec.snd Primrec.fst
  have hpos : PrimrecPred fun t : List ℕ × (ℕ × ℕ) ↦ t.2.1 ≠ 0 :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).not
  have hsum : Primrec fun x : ℕ × LawCode ↦ rowSumCode x.2 x.1 :=
    FracCode.primrec_sum.comp (Primrec.list_map hrow
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)).to₂)
  have hR : PrimrecRel fun (i : ℕ) (c : LawCode) ↦ (∀ t ∈ c.row i, t.2.1 ≠ 0) ∧
      (c.row i = [] ∨ eqCode (rowSumCode c i) (FracCode.ofNat 1) = true) :=
    (hpos.forall_mem_list.comp hrow).and
      ((Primrec.eq.comp hrow (Primrec.const [])).or
        (Primrec.eq.comp (primrec₂_eqCode.comp hsum (Primrec.const (FracCode.ofNat 1)))
          (Primrec.const true)))
  exact (hR.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length) Primrec.id).of_eq
    fun c ↦ Iff.rfl

/-- The pair coding a nonnegative rational names that rational. -/
theorem prob_pairOf {q : ℚ} (hq : 0 ≤ q) : prob (pairOf q) = q := by
  have h := entry_rowOf ![q] (fun _ ↦ by simpa using hq) 0
  simpa [rowOf, entry, prob] using h

/-- **Every finite skeleton, with a law of nonnegative rational entries, has a
code.** The code passes the row check, and a bijection of the rules onto those of the code and,
rule by rule, of the productions carries every multiplicity and every entry of the law onto those
of the code. -/
theorem exists_lawCode {V : Type*} [Fintype V] (G : Skeleton V) (Q : G.ProdFun)
    (hQ : ∀ R p, 0 ≤ Q R p) (hrat : ∀ R p, ∃ q : ℚ, (q : ℝ) = Q R p) :
    ∃ c : LawCode, ∃ h : NoEmptyRow c, ∃ e : V ≃ Fin c.length,
      ∃ ι : ∀ R, G.Production R ≃ (skeleton c h).Production (e R),
        (∀ R p S, (skeleton c h).mult (e R) (ι R p) (e S) = G.mult R p S) ∧
          ∀ R p, law c h (e R) (ι R p) = Q R p := by
  classical
  choose q hq using hrat
  set n := Fintype.card V
  set e0 := Fintype.equivFin V
  let entryOf : ∀ R, G.Production R → List ℕ × (ℕ × ℕ) := fun R p ↦
    ((List.finRange n).flatMap fun j ↦ List.replicate (G.mult R p (e0.symm j)) (j : ℕ),
      pairOf (q R p))
  let rowFor : V → List (List ℕ × (ℕ × ℕ)) := fun R ↦
    List.ofFn fun a : Fin (Fintype.card (G.Production R)) ↦
      entryOf R ((Fintype.equivFin (G.Production R)).symm a)
  let c : LawCode := List.ofFn fun i : Fin n ↦ rowFor (e0.symm i)
  have hlen : c.length = n := List.length_ofFn
  let e : V ≃ Fin c.length := e0.trans (finCongr hlen.symm)
  have hrow : ∀ R, c.row (e R) = rowFor R := by
    intro R
    have h1 : ((e R : Fin c.length) : ℕ) = (e0 R : ℕ) := rfl
    simp only [row, List.getD_eq_getElem?_getD, h1, c, List.getElem?_ofFn, Fin.eta,
      Equiv.symm_apply_apply]
    rw [dif_pos (e0 R).2]
    rfl
  have hlenR : ∀ R, (c.row (e R)).length = Fintype.card (G.Production R) := by
    intro R
    rw [hrow]
    simp [rowFor]
  have hne : NoEmptyRow c := by
    intro i hi
    obtain ⟨R, hR⟩ := e.surjective ⟨i, List.mem_range.1 hi⟩
    have hci : c.row i = c.row (e R) := by rw [hR]
    rw [hci, ← List.length_pos_iff, hlenR]
    exact Nat.pos_of_ne_zero (G.n_ne_zero R)
  let ι : ∀ R, G.Production R ≃ Fin (c.row (e R)).length := fun R ↦
    (Fintype.equivFin (G.Production R)).trans (finCongr (hlenR R).symm)
  have hget : ∀ R (p : G.Production R),
      (c.row (e R)).get (ι R p) = entryOf R p := by
    intro R p
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq (hrow R)]
    simp [rowFor, ι]
  refine ⟨c, hne, e, ι, fun R p S ↦ ?_, fun R p ↦ ?_⟩
  · change ((c.row (e R)).get (ι R p)).1.count ((e S : Fin c.length) : ℕ) = G.mult R p S
    rw [hget]
    change List.count ((e0 S : ℕ)) ((List.finRange n).flatMap fun j ↦
      List.replicate (G.mult R p (e0.symm j)) (j : ℕ)) = G.mult R p S
    rw [List.count_flatMap, ← Fin.sum_univ_def]
    simp [List.count_replicate, Fin.val_inj]
  · change (prob ((c.row (e R)).get (ι R p)).2 : ℝ) = Q R p
    rw [hget, ← hq R p]
    exact congrArg _ (prob_pairOf (by exact_mod_cast (hq R p).symm ▸ hQ R p))

/-- **The code of a finite skeleton reads its law's safety.**
For a law of nonnegative rational entries, the code of `exists_lawCode` passes the
row check, has the mean matrix reindexed along the bijection of the rules, and its law is
proper, strictly positive, subcritical exactly when the given law is. -/
theorem exists_lawCode_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (hrat : ∀ R p, ∃ q : ℚ, (q : ℝ) = Q R p) :
    ∃ c : LawCode, ∃ h : NoEmptyRow c, ∃ e : V ≃ Fin c.length,
      (skeleton c h).meanMatrix (law c h) = (G.meanMatrix Q).reindex e e ∧
      ((skeleton c h).IsProperLaw (law c h) ↔ G.IsProperLaw Q) ∧
      ((skeleton c h).IsPositiveLaw (law c h) ↔ G.IsPositiveLaw Q) ∧
      ((skeleton c h).IsSubcriticalLaw (law c h) ↔ G.IsSubcriticalLaw Q) := by
  obtain ⟨c, h, e, ι, hmult, hlaw⟩ := exists_lawCode G Q hQ hrat
  exact ⟨c, h, e, Skeleton.meanMatrix_eq_reindex_of_equiv e ι hmult Q (law c h) hlaw,
    Skeleton.isProperLaw_iff_of_equiv e ι Q (law c h) hlaw,
    Skeleton.isPositiveLaw_iff_of_equiv e ι Q (law c h) hlaw,
    Skeleton.isSubcriticalLaw_iff_of_equiv e ι hmult Q (law c h) hlaw⟩

/-- **"The law is safe" is decidable on codes.** The codes that pass the row check and whose law
is proper, strictly positive and subcritical form a computable predicate. -/
theorem computablePred_isSafe :
    ComputablePred fun c : LawCode ↦ ∃ h : NoEmptyRow c, (skeleton c h).IsProperLaw (law c h) ∧
      (skeleton c h).IsPositiveLaw (law c h) ∧ (skeleton c h).IsSubcriticalLaw (law c h) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_isSubcriticalLaw
  obtain ⟨_, hg⟩ := primrecPred_rowsCheck
  refine ComputablePred.computable_iff.2 ⟨fun c ↦ decide (RowsCheck c) && f c,
    Primrec.and.to_comp.comp hg.to_comp hf, ?_⟩
  funext c
  apply propext
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← congrFun hfeq c]
  exact ⟨fun ⟨h, hp, hq, hs⟩ ↦ ⟨(rowsCheck_iff c h).2 ⟨hp, hq⟩, h, hs⟩,
    fun ⟨hr, h, hs⟩ ↦ ⟨h, ((rowsCheck_iff c h).1 hr).1, ((rowsCheck_iff c h).1 hr).2, hs⟩⟩

end LawCode

end PricedGrammars
