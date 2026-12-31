/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.RatMatrixBlockRadiusDecidable
public import PricedGrammars.Pricing.SubcriticalLawDecidable
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.Computability.RatMatrixRealRadiusDecidable
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion

/-!
# "The law is finishing" and "the law is critical" are decidable on codes

On the codes of finite skeletons with rational laws (`LawCode`), the codes whose law is proper,
strictly positive and finishing (a derivation from every rule finishes almost
surely) form a computable predicate, and so do the codes whose law is moreover critical:
finishing and not safe.

## Main definitions

* `LawCode.emptyRowCode`, `LawCode.prodRound` — the stages of the productive set of a code's
  skeleton, as lists of Booleans: the empty rows, and one round of admission.
* `LawCode.ProductiveCheck` — the test on a code that its skeleton is productive.
* `LawCode.IsFinishingLaw` — the code passes the row check (`LawCode.NoEmptyRow`: no rule without
  a production), and its law is proper, strictly positive, and a derivation from every rule
  finishes almost surely.
* `LawCode.IsCriticalLaw` — the law of a code is finishing and not safe.

## Main results

* `Skeleton.extinctionVector_eq_zero_of_not_isProductive` — on every finite skeleton and for every
  production function, the finishing probability of a rule that is not productive is zero.
* `Skeleton.forall_extinctionVector_eq_one_iff_productive` — at a proper strictly positive law on
  a finite skeleton, a derivation from every rule finishes almost surely exactly
  when the skeleton is productive and the mean matrix has real spectral radius at most one; no
  productivity hypothesis.
* `Skeleton.productive_iff_forall_mem_prodStage` — a finite skeleton is productive exactly when
  every rule lies in the stage of the productive set indexed by the number of rules.
* `LawCode.productiveCheck_iff` — on a code that passes the row check, the test reads
  productivity of the code's skeleton.
* `LawCode.realRadius_meanMatrix_eq` — on a code that passes the row check, the mean matrix of
  the code's law has the real spectral radius of the matrix of `matrixCode`.
* `LawCode.isFinishingLaw_iff` — a code's law is finishing exactly when the rows pass the test of
  `RowsCheck`, the code passes the row check `NoEmptyRow`, the productivity test
  `ProductiveCheck` holds, and the matrix of `matrixCode` has real spectral radius at most one.
* `LawCode.computablePred_isFinishingLaw` — **"the law is finishing" is decidable on codes.**
* `LawCode.isCriticalLaw_iff` — on a code that passes the row check, a finishing law is critical
  exactly when its mean matrix has real spectral radius one.
* `LawCode.computablePred_isCriticalLaw` — **"the law is critical" is decidable on codes.**
* `LawCode.componentRadius_meanMatrix_eq` — on a code that passes the row check, the diagonal
  block of the mean matrix on a listed set of rules has the radius of the block of the matrix of
  `matrixCode` on the same list.
* `LawCode.computablePred_componentRadius_meanMatrix_eq_one` — "the code passes the row check and
  the diagonal block of the mean matrix on the listed rules has radius one" is decidable on pairs
  of a code and a list; no hypothesis on the code or on the list.

## Modeling decisions

* A code, its skeleton and its law are those of `LawCode`: rule `i` is the `i`-th entry of the
  outer list, its productions the entries of that list, each with its references and a pair
  naming a nonnegative rational probability; a reference at or past the number of rules names
  no rule. A rule with no production is an empty row; the skeleton and the law are formed on a code
  that passes the row check `NoEmptyRow`, and a statement about them takes that proof
  or, as a predicate on every code, reads "the code passes the row check and …"
  (`∃ h : NoEmptyRow c, …`).
* "Finishing" is `∀ R, (skeleton c h).extinctionVector (law c h) R = 1`: the finishing
  probability of the library's finite skeletons, the supremum of the iterates of the generating
  map from `0`. The predicate `IsFinishingLaw` carries the standing hypotheses of the library's
  finishing criterion `Skeleton.forall_extinctionVector_eq_one_iff` that are tests on the code —
  the row check (under which the skeleton is formed), a proper, strictly positive law —
  as clauses, so that it is a predicate on every code; the
  productivity of the skeleton, also a hypothesis of that criterion, is not assumed: it follows
  from finishing (`Skeleton.extinctionVector_eq_zero_of_not_isProductive`).
* "Safe" is the predicate of `LawCode.computablePred_isSafe`: the row check passed, and the law
  proper, strictly positive, subcritical. "Critical" is finishing and not safe; for a finishing
  law this is the real spectral radius one (`isCriticalLaw_iff`).
* Productivity on a code is decided by the stages of the productive set: the empty rows, then one
  round of admission per rule of the skeleton; the stage after as many rounds as there are rules
  is the productive set (`Skeleton.depth_le_card`).
* A set of rules is given by a list of natural numbers (`RatMatrixCode.listedSet`); a class is
  critical when the diagonal block of the mean matrix on it has radius one.
* Decidability is `ComputablePred` over the `Primcodable` structure of nested lists of natural
  numbers; the radius test is `RatMatrixCode.computablePred_realRadius_le_one`.

## Scope

* A code with a rule without a production forms no skeleton and is outside both predicates.
* A law with a zero probability is outside both predicates (the strictly positive clause); the
  finishing probabilities of such a law are not treated here.
* Whether a listed set of rules is a strongly connected class of the mean matrix is not decided
  here: the decision on a listed set is that of its block radius being one, for every listed set.
* The decisions are existence statements of computable procedures; no bound on their running
  time is stated here.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- At a rule that is not productive every iterate of the generating map from `0` is zero. -/
theorem generatingMap_iterate_eq_zero_of_not_isProductive (Q : G.ProdFun) (k : ℕ) {R : V}
    (hR : ¬ G.IsProductive R) : (G.generatingMap Q)^[k] 0 R = 0 := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      generatingMap_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    obtain ⟨S, hm, hS⟩ : ∃ S, G.mult R p S ≠ 0 ∧ ¬ G.IsProductive S := by
      by_contra h
      push Not at h
      exact hR (.step p h)
    rw [Finset.prod_eq_zero (Finset.mem_univ S) (by rw [ih hS, zero_pow hm]), mul_zero]

/-- **A rule that is not productive does not finish**: for every production function its
finishing probability is zero. -/
theorem extinctionVector_eq_zero_of_not_isProductive (Q : G.ProdFun) {R : V}
    (hR : ¬ G.IsProductive R) : G.extinctionVector Q R = 0 := by
  rw [extinctionVector_apply]
  simp only [generatingMap_iterate_eq_zero_of_not_isProductive Q _ hR, ciSup_const]

/-- **A finite skeleton is productive exactly when every rule lies in the stage indexed by the
number of rules.** -/
theorem productive_iff_forall_mem_prodStage :
    G.Productive ↔ ∀ R, R ∈ G.prodStage (Fintype.card V) :=
  ⟨fun h R ↦ G.prodStage_mono (G.depth_le_card (h R)) (G.mem_prodStage_depth (h R)),
    fun h R ↦ G.isProductive_of_mem_prodStage (h R)⟩

variable [DecidableEq V]

/-- **The finishing criterion without a productivity hypothesis.** At a proper strictly positive
law on a finite skeleton, a derivation from every rule finishes almost surely
exactly when the skeleton is productive and the mean matrix has real spectral radius at most
one. -/
theorem forall_extinctionVector_eq_one_iff_productive {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    (∀ R, G.extinctionVector Q R = 1) ↔ G.Productive ∧ (G.meanMatrix Q).realRadius ≤ 1 := by
  constructor
  · intro h
    have hG : G.Productive := fun R ↦ by
      by_contra hR
      have h1 := h R
      rw [extinctionVector_eq_zero_of_not_isProductive Q hR] at h1
      exact zero_ne_one h1
    exact ⟨hG, (forall_extinctionVector_eq_one_iff hG hQ hQpos).1 h⟩
  · rintro ⟨hG, hρ⟩
    exact (forall_extinctionVector_eq_one_iff hG hQ hQpos).2 hρ

end Skeleton

namespace LawCode

open RatMatrixCode

/-! ### The stages of the productive set on a code -/

/-- The empty rows of a code as a list of Booleans: entry `i` says that rule `i` has no
production. -/
def emptyRowCode (c : LawCode) : List Bool :=
  (List.range c.length).map fun i ↦ decide (c.row i = [])

/-- One round of admission into the productive set on a code: entry `i` says that rule `i` was
admitted already or has a production all of whose references to rules were admitted. -/
def prodRound (c : LawCode) (S : List Bool) : List Bool :=
  (List.range c.length).map fun i ↦ decide (S.getD i false = true ∨
    ∃ t ∈ c.row i, ∀ r ∈ t.1, c.length ≤ r ∨ S.getD r false = true)

/-- The test that the skeleton of a code is productive: every rule is admitted after as many
rounds as there are rules. -/
def ProductiveCheck (c : LawCode) : Prop :=
  ∀ i ∈ List.range c.length, ((prodRound c)^[c.length] (emptyRowCode c)).getD i false = true

/-- The entry of a list of Booleans built rule by rule, read at a rule. -/
theorem getD_map_range {n i : ℕ} (hi : i < n) (f : ℕ → Bool) :
    ((List.range n).map f).getD i false = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **The Boolean stages are the stages of the productive set** of the code's skeleton. Here the
code `c` passes the row check. -/
theorem getD_prodRound_iterate (c : LawCode) (h : NoEmptyRow c) (k : ℕ) (i : Fin c.length) :
    ((prodRound c)^[k] (emptyRowCode c)).getD i false = true ↔ i ∈ (skeleton c h).prodStage k := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, emptyRowCode, getD_map_range i.2,
      decide_eq_true_eq, Skeleton.prodStage]
    exact ⟨fun h' => absurd h' (h i (List.mem_range.2 i.2)),
      fun h' => absurd h' (Set.notMem_empty _)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', prodRound, getD_map_range i.2, decide_eq_true_eq, ih,
      Skeleton.prodStage, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨t, ht, ht'⟩
      obtain ⟨p, rfl⟩ := List.get_of_mem ht
      refine ⟨p, fun S hS ↦ ?_⟩
      have hmem : (S : ℕ) ∈ ((c.row i).get p).1 := List.count_pos_iff.1 (Nat.pos_of_ne_zero hS)
      rcases ht' S hmem with h1 | h1
      · exact absurd S.2 (not_lt.2 h1)
      · exact (ih S).1 h1
    · rintro ⟨p, hp⟩
      refine ⟨(c.row i).get p, List.get_mem _ _, fun r hr ↦ ?_⟩
      by_cases hrn : c.length ≤ r
      · exact Or.inl hrn
      · refine Or.inr ((ih ⟨r, not_le.1 hrn⟩).2 (hp _ ?_))
        exact (List.count_pos_iff.2 hr).ne'

/-- **The productivity test reads productivity**: on a code that passes the row check, it holds
exactly when the code's skeleton is productive. -/
theorem productiveCheck_iff (c : LawCode) (h : NoEmptyRow c) :
    ProductiveCheck c ↔ (skeleton c h).Productive := by
  rw [Skeleton.productive_iff_forall_mem_prodStage, Fintype.card_fin]
  constructor
  · intro hp i
    exact (getD_prodRound_iterate c h _ i).1 (hp i (List.mem_range.2 i.2))
  · intro hp i hi
    exact (getD_prodRound_iterate c h _ ⟨i, List.mem_range.1 hi⟩).2 (hp _)

/-! ### The radius of the mean matrix on a code -/

/-- The mean matrix of a code's law is the matrix of `matrixCode` reindexed along the equality of
the numbers of rules. Here the code `c` passes the row check. -/
theorem meanMatrix_eq_reindex_toMatrix (c : LawCode) (h : NoEmptyRow c) :
    (skeleton c h).meanMatrix (law c h) = ((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).reindex
      (finCongr (length_matrixCode c)) (finCongr (length_matrixCode c)) := by
  ext i j
  rw [meanMatrix_skeleton_apply c h, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
    toMatrix_matrixCode_apply]
  rfl

/-- **The mean matrix of a code's law has the real spectral radius of the matrix of `matrixCode`.**
Here the code `c` passes the row check. -/
theorem realRadius_meanMatrix_eq (c : LawCode) (h : NoEmptyRow c) :
    ((skeleton c h).meanMatrix (law c h)).realRadius =
      ((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).realRadius := by
  rw [meanMatrix_eq_reindex_toMatrix c h]
  unfold Matrix.realRadius
  rw [show (((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).reindex
      (finCongr (length_matrixCode c)) (finCongr (length_matrixCode c))).map Complex.ofReal =
      ((((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ))).map Complex.ofReal).reindex
      (finCongr (length_matrixCode c)) (finCongr (length_matrixCode c)) from rfl,
    Matrix.spectralRadius_reindex]

/-- The diagonal block of the mean matrix of a code's law on the rules a list names is the matrix of
the block code of `matrixCode` on that list, reindexed along the equality of the numbers of rules.
Here the code `c` passes the row check. -/
theorem blockOn_meanMatrix_eq_reindex (c : LawCode) (h : NoEmptyRow c) (l : List ℕ) :
    ((skeleton c h).meanMatrix (law c h)).blockOn (listedSet l c.length : Set (Fin c.length)) =
      ((toMatrix (blockCode l (matrixCode c))).map ((↑) : ℚ → ℝ)).reindex
        (finCongr ((length_blockCode l _).trans (length_matrixCode c)))
        (finCongr ((length_blockCode l _).trans (length_matrixCode c))) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, toMatrix_blockCode]
  simp only [Matrix.blockOn, Matrix.of_apply, listedSet, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq, finCongr_symm, finCongr_apply, Fin.val_cast]
  split_ifs
  · rw [meanMatrix_skeleton_apply c h, toMatrix_matrixCode_apply]
    rfl
  · simp

/-- **The block of the mean matrix of a code's law on a listed set of rules has the radius of the
block of the matrix of `matrixCode` on the same list.** Here the code `c` passes the row check. -/
theorem componentRadius_meanMatrix_eq (c : LawCode) (h : NoEmptyRow c) (l : List ℕ) :
    ((skeleton c h).meanMatrix (law c h)).componentRadius (listedSet l c.length) =
      ((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).componentRadius
        (listedSet l (matrixCode c).length) := by
  rw [← realRadius_blockCode, Matrix.componentRadius_eq, blockOn_meanMatrix_eq_reindex c h]
  unfold Matrix.realRadius
  rw [show (((toMatrix (blockCode l (matrixCode c))).map ((↑) : ℚ → ℝ)).reindex
      (finCongr ((length_blockCode l _).trans (length_matrixCode c)))
      (finCongr ((length_blockCode l _).trans (length_matrixCode c)))).map Complex.ofReal =
      ((((toMatrix (blockCode l (matrixCode c))).map ((↑) : ℚ → ℝ))).map Complex.ofReal).reindex
      (finCongr ((length_blockCode l _).trans (length_matrixCode c)))
      (finCongr ((length_blockCode l _).trans (length_matrixCode c))) from rfl,
    Matrix.spectralRadius_reindex]

/-- **"The block of the listed rules has radius one" is decidable on codes.** The pairs of a code
that passes the row check and a list of rules whose diagonal block of the mean matrix has radius
one form a computable predicate. At a finishing law and a strongly connected class, this is the
class being critical. -/
theorem computablePred_componentRadius_meanMatrix_eq_one :
    ComputablePred fun x : LawCode × List ℕ ↦ ∃ h : NoEmptyRow x.1,
      ((skeleton x.1 h).meanMatrix (law x.1 h)).componentRadius (listedSet x.2 x.1.length) = 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_componentRadius_eq_one
  obtain ⟨_, hg⟩ := primrecPred_noEmptyRow
  refine ComputablePred.computable_iff.2 ⟨fun x ↦
    decide (NoEmptyRow x.1) && f (x.2, matrixCode x.1),
    Primrec.and.to_comp.comp (hg.comp Primrec.fst).to_comp
      (hf.comp (Primrec.pair Primrec.snd (primrec_matrixCode.comp Primrec.fst)).to_comp), ?_⟩
  funext x
  apply propext
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← congrFun hfeq (x.2, matrixCode x.1)]
  exact ⟨fun ⟨h, hr⟩ ↦ ⟨h, by rwa [componentRadius_meanMatrix_eq x.1 h] at hr⟩,
    fun ⟨h, hr⟩ ↦ ⟨h, by rwa [componentRadius_meanMatrix_eq x.1 h]⟩⟩

/-! ### Finishing and critical laws -/

/-- **The law of a code is finishing**: the code passes the row check (its skeleton is formed),
and its law is proper, strictly positive, and a derivation from every rule finishes almost
surely. -/
def IsFinishingLaw (c : LawCode) : Prop :=
  ∃ h : NoEmptyRow c, (skeleton c h).IsProperLaw (law c h) ∧
    (skeleton c h).IsPositiveLaw (law c h) ∧ ∀ R, (skeleton c h).extinctionVector (law c h) R = 1

/-- **The law of a code is critical**: finishing and not safe (not: the row check passed and the
law proper, strictly positive and subcritical together). -/
def IsCriticalLaw (c : LawCode) : Prop :=
  IsFinishingLaw c ∧ ¬ ∃ h : NoEmptyRow c, (skeleton c h).IsProperLaw (law c h) ∧
    (skeleton c h).IsPositiveLaw (law c h) ∧ (skeleton c h).IsSubcriticalLaw (law c h)

/-- **Finishing read from rational data**: a code's law is finishing exactly when its rows pass
the test of `RowsCheck`, it passes the row check `NoEmptyRow`, its skeleton passes the
productivity test, and the matrix of `matrixCode` has real spectral radius at most one. -/
theorem isFinishingLaw_iff (c : LawCode) :
    IsFinishingLaw c ↔ RowsCheck c ∧ NoEmptyRow c ∧ ProductiveCheck c ∧
      ((toMatrix (matrixCode c)).map ((↑) : ℚ → ℝ)).realRadius ≤ 1 := by
  constructor
  · rintro ⟨h, hQ, hQpos, hf⟩
    have hρ := (Skeleton.forall_extinctionVector_eq_one_iff_productive
      hQ hQpos).1 hf
    rw [realRadius_meanMatrix_eq c h] at hρ
    exact ⟨(rowsCheck_iff c h).2 ⟨hQ, hQpos⟩, h, (productiveCheck_iff c h).2 hρ.1, hρ.2⟩
  · rintro ⟨hr, h, hp, hρ⟩
    obtain ⟨hQ, hQpos⟩ := (rowsCheck_iff c h).1 hr
    rw [← realRadius_meanMatrix_eq c h] at hρ
    exact ⟨h, hQ, hQpos, (Skeleton.forall_extinctionVector_eq_one_iff_productive
      hQ hQpos).2 ⟨(productiveCheck_iff c h).1 hp, hρ⟩⟩

/-- **A finishing law is critical exactly when its mean matrix has real spectral radius one**, on
a code that passes the row check. -/
theorem isCriticalLaw_iff (c : LawCode) (h : NoEmptyRow c) :
    IsCriticalLaw c ↔ IsFinishingLaw c ∧ ((skeleton c h).meanMatrix (law c h)).realRadius = 1 := by
  refine and_congr_right fun hf ↦ ?_
  obtain ⟨_, hQ, hQpos, he⟩ := hf
  have hρ := (Skeleton.forall_extinctionVector_eq_one_iff_productive
    hQ hQpos).1 he
  constructor
  · intro hn
    refine le_antisymm hρ.2 (not_lt.1 fun hl ↦ hn ⟨h, hQ, hQpos, ?_⟩)
    unfold Skeleton.IsSubcriticalLaw
    rwa [← Matrix.realRadius_lt_one_iff]
  · rintro hr ⟨_, -, -, hl⟩
    unfold Skeleton.IsSubcriticalLaw at hl
    rw [← Matrix.realRadius_lt_one_iff] at hl
    exact hl.ne hr

section Primrec

open Primrec

/-- The empty rows of a code, as a list of Booleans, are primitive recursive in the code. -/
theorem primrec_emptyRowCode : Primrec emptyRowCode :=
  list_map (list_range.comp list_length)
    (PrimrecPred.decide (Primrec.eq.comp ((list_getD []).comp fst snd) (const []))).to₂

/-- One round of admission is primitive recursive in the code and the stage. -/
theorem primrec₂_prodRound : Primrec₂ prodRound := by
  have hin : PrimrecRel fun (r : ℕ) (x : LawCode × List Bool) ↦
      x.1.length ≤ r ∨ x.2.getD r false = true :=
    (Primrec.nat_le.comp (list_length.comp (fst.comp snd)) fst).or
      (Primrec.eq.comp ((list_getD false).comp (snd.comp snd) fst) (const true))
  have hprod : PrimrecRel fun (t : List ℕ × (ℕ × ℕ)) (x : LawCode × List Bool) ↦
      ∀ r ∈ t.1, x.1.length ≤ r ∨ x.2.getD r false = true :=
    hin.forall_mem_list.comp (fst.comp fst) snd
  have hrow : PrimrecRel fun (i : ℕ) (x : LawCode × List Bool) ↦
      x.2.getD i false = true ∨
        ∃ t ∈ x.1.row i, ∀ r ∈ t.1, x.1.length ≤ r ∨ x.2.getD r false = true :=
    (Primrec.eq.comp ((list_getD false).comp (snd.comp snd) fst) (const true)).or
      (hprod.exists_mem_list.comp ((list_getD []).comp (fst.comp snd) fst) snd)
  exact (list_map (list_range.comp (list_length.comp fst))
    (PrimrecPred.decide (hrow.comp snd fst)).to₂).to₂.of_eq fun c S ↦ rfl

/-- The productivity test is a primitive recursive predicate of codes. -/
theorem primrecPred_productiveCheck : PrimrecPred ProductiveCheck := by
  have hit : Primrec fun c : LawCode ↦ (prodRound c)^[c.length] (emptyRowCode c) :=
    nat_iterate list_length primrec_emptyRowCode primrec₂_prodRound
  have h : PrimrecRel fun (i : ℕ) (c : LawCode) ↦
      ((prodRound c)^[c.length] (emptyRowCode c)).getD i false = true :=
    Primrec.eq.comp ((list_getD false).comp (hit.comp snd) fst) (const true)
  exact (h.forall_mem_list.comp (list_range.comp list_length) Primrec.id).of_eq fun c ↦ Iff.rfl

end Primrec

/-- **"The law is finishing" is decidable on codes.** The codes that pass the row check
and whose law is proper, strictly positive, and finishes almost surely from every rule form a
computable predicate. -/
theorem computablePred_isFinishingLaw : ComputablePred IsFinishingLaw := by
  classical
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_realRadius_le_one
  have hr := primrecPred_rowsCheck.decide
  have hs := primrecPred_noEmptyRow.decide
  have hp := primrecPred_productiveCheck.decide
  refine ComputablePred.computable_iff.2 ⟨fun c ↦ decide (RowsCheck c) &&
    (decide (NoEmptyRow c) && (decide (ProductiveCheck c) && f (matrixCode c))),
    Primrec.and.to_comp.comp hr.to_comp (Primrec.and.to_comp.comp hs.to_comp
      (Primrec.and.to_comp.comp hp.to_comp (hf.comp primrec_matrixCode.to_comp))), ?_⟩
  funext c
  rw [propext (isFinishingLaw_iff c), congrFun hfeq (matrixCode c)]
  simp

/-- **"The law is critical" is decidable on codes.** The codes whose law is finishing and not
safe form a computable predicate. -/
theorem computablePred_isCriticalLaw : ComputablePred IsCriticalLaw := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_isFinishingLaw
  obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.1 computablePred_isSafe
  refine ComputablePred.computable_iff.2 ⟨fun c ↦ f c && !g c,
    Primrec.and.to_comp.comp hf (Primrec.not.to_comp.comp hg), ?_⟩
  funext c
  rw [IsCriticalLaw, congrFun hfeq c, congrFun hgeq c]
  simp

end LawCode

end PricedGrammars
