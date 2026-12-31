/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.RatMatrixRadiusDecidable
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.RationalSubinvariantCertificates

/-!
# "The real spectral radius is at most one" is decidable on codes of nonnegative rational matrices

On the codes `RatMatrixCode.toMatrix` reads, the codes whose matrix, read in `ℝ`, has real
spectral radius at most one form a computable predicate. Two searches run side by side: one for a
positive rational vector and a level certifying "at most one"
(`Matrix.realRadius_ratCast_le_one_iff_exists_level`), one for a rational `0 < s < 1` with `s • M`
not of spectral radius below one (`Matrix.one_lt_realRadius_ratCast_iff`), the latter tested by
the decision `RatMatrixCode.computablePred_spectralRadius_lt_one`.

## Main definitions

* `RatMatrixCode.maskRow` — a row with the entries off a given level replaced by `0`.
* `RatMatrixCode.levelCheck` — the primitive recursive test of a candidate certificate of
  "at most one": a row `y` and a list of levels.
* `RatMatrixCode.scaleCode` — the code of the matrix scaled by the rational a pair names.

## Main results

* `RatMatrixCode.computablePred_realRadius_le_one` — the codes whose matrix has real spectral
  radius at most one form a computable predicate. No hypothesis: every code names a matrix of
  nonnegative rationals.
* `RatMatrixCode.exists_levelCheck_iff` — some candidate passes `levelCheck` exactly when the
  matrix has a level certificate.
* `RatMatrixCode.toMatrix_scaleCode` — the scaled code names the scaled matrix.

## Modeling decisions

* Codes and the reading of pairs are those of `RatMatrixCode`; a list of levels reads `0` past
  its end. The radius is the library's `Matrix.realRadius` of the matrix read in `ℝ`.

## Scope

* The decision is by unbounded search: no bound on its running time, and no bound on the size
  of a certificate, is stated here.

## Tags

spectral radius, computable predicate, rational matrix, certificate search
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace RatMatrixCode

/-- The row `r` read over its first `n` positions, with the entry at position `j` replaced by
`0` unless the level `ls` gives `j` the level `k`. -/
def maskRow (n : ℕ) (r : List (ℕ × ℕ)) (ls : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun j ↦ bif ls.getD j 0 == k then r.getD j (0, 0) else (0, 0)

/-- **The test of a candidate certificate of "at most one"**: at every row `i`, the entry of `y`
is positive; every positive entry `(i, j)` has the level of `j` at most that of `i`; and the sum
of `M i j * y j` over the `j` of the level of `i` is at most `y i`. -/
def levelCheck (x : List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) : Bool :=
  allBelow x.1.length fun i ↦
    FracCode.blt (FracCode.ofNat 0) (entryCode x.2.1 i) &&
      allBelow x.1.length (fun j ↦ FracCode.ble (entryCode (x.1.getD i []) j) (FracCode.ofNat 0) ||
        decide (x.2.2.getD j 0 ≤ x.2.2.getD i 0)) &&
      FracCode.ble (dotCode x.1.length (maskRow x.1.length (x.1.getD i []) x.2.2 (x.2.2.getD i 0))
        x.2.1) (entryCode x.2.1 i)

/-- The code of the matrix scaled by the rational `s.1 / (s.2 + 1)`. -/
def scaleCode (s : ℕ × ℕ) (c : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  c.map fun r ↦ r.map fun p ↦ (p.1 * s.1, (p.2 + 1) * (s.2 + 1) - 1)

/-- The masked row names, at a position `j < n`, the entry of `r` where the level of `j` is `k`, and
`0` where it is not. -/
theorem entry_maskRow {n : ℕ} (r : List (ℕ × ℕ)) (ls : List ℕ) (k : ℕ) {j : ℕ} (hj : j < n) :
    entry (maskRow n r ls k) j = if ls.getD j 0 = k then entry r j else 0 := by
  simp only [entry, maskRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  by_cases h : (ls[j]?.getD 0) = k
  · simp [h]
  · have hb : (ls[j]?.getD 0 == k) = false := by simpa using h
    simp [h, hb]

/-- **The search for "at most one" is complete and sound.** -/
theorem exists_levelCheck_iff (c : List (List (ℕ × ℕ))) :
    (∃ x, levelCheck (c, x) = true) ↔
      ∃ (y : Fin c.length → ℚ) (ℓ : Fin c.length → ℕ), (∀ i, 0 < y i) ∧
        (∀ i j, 0 < toMatrix c i j → ℓ j ≤ ℓ i) ∧
        ∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ ℓ j = ℓ i), toMatrix c i j * y j ≤ y i := by
  have hrow : ∀ (ls : List ℕ) (y : List (ℕ × ℕ)) (i : Fin c.length),
      FracCode.ble (dotCode c.length (maskRow c.length (c.getD i []) ls (ls.getD i 0)) y)
        (entryCode y i) = true ↔
      ∑ j ∈ Finset.univ.filter (fun j : Fin c.length ↦ ls.getD j 0 = ls.getD i 0),
        toMatrix c i j * toVec c.length y j ≤ toVec c.length y i := by
    intro ls y i
    rw [FracCode.ble_iff, ofFracCode_dotCode, ofFracCode_entryCode,
      ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast entry_nonneg _ _), Rat.cast_le,
      Finset.sum_filter]
    refine iff_of_eq (congrArg (· ≤ _) (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [entry_maskRow _ _ _ j.2]
    split_ifs <;> simp [toMatrix, toVec]
  have hlev : ∀ (ls : List ℕ) (i j : Fin c.length),
      (FracCode.ble (entryCode (c.getD i []) j) (FracCode.ofNat 0) ||
        decide (ls.getD j 0 ≤ ls.getD i 0)) = true ↔
      (0 < toMatrix c i j → ls.getD j 0 ≤ ls.getD i 0) := by
    intro ls i j
    rw [Bool.or_eq_true, FracCode.ble_iff, ofFracCode_entryCode, ENNReal.ofFracCode_ofNat,
      Nat.cast_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, decide_eq_true_iff, imp_iff_not_or]
    simp only [Rat.cast_nonpos, not_lt, toMatrix]
  constructor
  · rintro ⟨⟨y, ls⟩, h⟩
    simp only [levelCheck, allBelow_eq_true_iff, Bool.and_eq_true] at h
    refine ⟨toVec c.length y, fun j ↦ ls.getD j 0, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · exact (blt_zero_entryCode_eq_true_iff y i).1 (h i).1.1
    · exact (hlev ls i j).1 ((h i).1.2 j)
    · exact (hrow ls y i).1 (h i).2
  · rintro ⟨y, ℓ, hy, hℓ, hs⟩
    have hy0 : ∀ i, 0 ≤ y i := fun i ↦ (hy i).le
    have hls : ∀ j : Fin c.length, (List.ofFn ℓ).getD j 0 = ℓ j := fun j ↦ by
      simp [List.getD_eq_getElem?_getD]
    refine ⟨⟨rowOf y, List.ofFn ℓ⟩, ?_⟩
    simp only [levelCheck, allBelow_eq_true_iff, Bool.and_eq_true]
    refine fun i ↦ ⟨⟨?_, fun j ↦ (hlev _ i j).2 ?_⟩, (hrow _ _ i).2 ?_⟩
    · rw [blt_zero_entryCode_eq_true_iff, entry_rowOf y hy0]
      exact hy i
    · rw [hls, hls]
      exact hℓ i j
    · simp only [hls, toVec_rowOf y hy0]
      exact hs i

/-- The scaled code has as many rows as the code. -/
theorem length_scaleCode (s : ℕ × ℕ) (c : List (List (ℕ × ℕ))) :
    (scaleCode s c).length = c.length := List.length_map _

/-- **The scaled code names the scaled matrix**: entry `(i, j)` is `s.1 / (s.2 + 1)` times the
entry of the code. -/
theorem toMatrix_scaleCode (s : ℕ × ℕ) (c : List (List (ℕ × ℕ)))
    (i j : Fin (scaleCode s c).length) :
    toMatrix (scaleCode s c) i j = ((s.1 : ℚ) / (s.2 + 1)) * toMatrix c
      (Fin.cast (length_scaleCode s c) i) (Fin.cast (length_scaleCode s c) j) := by
  have hrow : (scaleCode s c).getD i [] =
      (c.getD i []).map fun p ↦ (p.1 * s.1, (p.2 + 1) * (s.2 + 1) - 1) := by
    simp only [scaleCode, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c[(i : ℕ)]? <;> simp
  simp only [toMatrix, Fin.val_cast, hrow, entry, List.getD_eq_getElem?_getD, List.getElem?_map]
  generalize (c[(i : ℕ)]?.getD [])[(j : ℕ)]? = o
  cases o with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have h1 : 1 ≤ (p.2 + 1) * (s.2 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [Nat.cast_sub h1]
    push_cast
    field_simp
    ring

/-- Two square rational matrices whose entries agree along a cast of `Fin` have the same spectral
radius, read in `ℂ` through `ℝ`. -/
theorem spectralRadius_eq_of_fin_cast {m k : ℕ} (h : m = k) (P : Matrix (Fin m) (Fin m) ℚ)
    (Q : Matrix (Fin k) (Fin k) ℚ) (H : ∀ i j, P i j = Q (Fin.cast h i) (Fin.cast h j)) :
    spectralRadius ℂ ((P.map ((↑) : ℚ → ℝ)).map Complex.ofReal) =
      spectralRadius ℂ ((Q.map ((↑) : ℚ → ℝ)).map Complex.ofReal) := by
  subst h
  have : P = Q := by ext i j; simpa using H i j
  rw [this]

/-- **"The real spectral radius is at most one" is decidable on codes.** The codes whose matrix,
read in `ℝ`, has real spectral radius at most one form a computable predicate. -/
theorem computablePred_realRadius_le_one :
    ComputablePred fun c : List (List (ℕ × ℕ)) ↦
      ((toMatrix c).map ((↑) : ℚ → ℝ)).realRadius ≤ 1 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_spectralRadius_lt_one
  have hscale : Primrec fun x : List (List (ℕ × ℕ)) × (ℕ × ℕ) ↦ scaleCode x.2 x.1 := by
    have hin : Primrec₂ fun (y : (List (List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × ℕ))
        (p : ℕ × ℕ) ↦ (p.1 * y.1.2.1, (p.2 + 1) * (y.1.2.2 + 1) - 1) :=
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp
        Primrec.snd)) (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.fst.comp Primrec.fst))))) (Primrec.const 1))).to₂
    exact Primrec.list_map Primrec.fst (Primrec.list_map Primrec.snd hin).to₂
  have hlevel : Primrec levelCheck := by
    have hc : Primrec fun z : (List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) × ℕ ↦ z.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hy : Primrec fun z : (List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) × ℕ ↦ z.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hl : Primrec fun z : (List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) × ℕ ↦ z.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hr : Primrec fun z : (List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) × ℕ ↦
        z.1.1.getD z.2 [] := (Primrec.list_getD []).comp hc Primrec.snd
    have hli : Primrec fun z : (List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) × ℕ ↦
        z.1.2.2.getD z.2 0 := (Primrec.list_getD 0).comp hl Primrec.snd
    have hmask : Primrec fun w : ℕ × List (ℕ × ℕ) × List ℕ × ℕ ↦
        maskRow w.1 w.2.1 w.2.2.1 w.2.2.2 := by
      refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
      refine (Primrec.cond (Primrec.beq.comp ((Primrec.list_getD 0).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        ((Primrec.list_getD (0, 0)).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd) (Primrec.const (0, 0))).to₂
    have hinner : Primrec₂ fun (z : (List (List (ℕ × ℕ)) × List (ℕ × ℕ) × List ℕ) × ℕ)
        (j : ℕ) ↦ FracCode.ble (entryCode (z.1.1.getD z.2 []) j) (FracCode.ofNat 0) ||
          decide (z.1.2.2.getD j 0 ≤ z.1.2.2.getD z.2 0) :=
      (Primrec.or.comp (FracCode.primrec₂_ble.comp (primrec₂_entryCode.comp
        (hr.comp Primrec.fst) Primrec.snd) (Primrec.const (FracCode.ofNat 0)))
        (Primrec.nat_le.decide.comp ((Primrec.list_getD 0).comp (hl.comp Primrec.fst)
          Primrec.snd) (hli.comp Primrec.fst))).to₂
    refine primrec_allBelow (Primrec.list_length.comp Primrec.fst) (Primrec.and.comp
      (Primrec.and.comp (FracCode.primrec₂_blt.comp (Primrec.const (FracCode.ofNat 0))
        (primrec₂_entryCode.comp hy Primrec.snd))
        (primrec_allBelow (Primrec.list_length.comp hc) hinner))
      (FracCode.primrec₂_ble.comp (primrec_dotCode.comp (Primrec.pair
        (Primrec.list_length.comp hc) (Primrec.pair (hmask.comp (Primrec.pair
          (Primrec.list_length.comp hc) (Primrec.pair hr (Primrec.pair hl hli)))) hy)))
        (primrec₂_entryCode.comp hy Primrec.snd))).to₂
  refine ComputablePred.of_exists_of_exists_not levelCheck
    (fun x : List (List (ℕ × ℕ)) × (ℕ × ℕ) ↦
      (decide (0 < x.2.1) && decide (x.2.1 < x.2.2 + 1)) && !f (scaleCode x.2 x.1))
    hlevel.to_comp ?_ (fun c ↦ ?_) (fun c ↦ ?_)
  · have h1 : Primrec fun x : List (List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        decide (0 < x.2.1) && decide (x.2.1 < x.2.2 + 1) :=
      Primrec.and.comp
        (Primrec.nat_lt.decide.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    exact Primrec.and.to_comp.comp h1.to_comp (Primrec.not.to_comp.comp (hf.comp hscale.to_comp))
  · rw [Matrix.realRadius_ratCast_le_one_iff_exists_level _ (toMatrix_nonneg c),
      exists_levelCheck_iff]
  · rw [not_le, Matrix.one_lt_realRadius_ratCast_iff _ (toMatrix_nonneg c)]
    have hf' : ∀ d, f d = false ↔
        ¬ spectralRadius ℂ (((toMatrix d).map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 := by
      intro d
      rw [← Bool.not_eq_true, ← congrFun hfeq d]
    constructor
    · rintro ⟨s, hs0, hs1, hns⟩
      refine ⟨pairOf s, ?_⟩
      have hp : ((pairOf s).1 : ℚ) / ((pairOf s).2 + 1) = s := by
        simpa [entry, rowOf] using entry_rowOf ![s] (fun _ ↦ by simpa using hs0.le) 0
      have hpos : 0 < (pairOf s).1 := by
        rcases Nat.eq_zero_or_pos (pairOf s).1 with h | h
        · rw [h, Nat.cast_zero, zero_div] at hp; exact (hs0.ne hp).elim
        · exact h
      have hlt : (pairOf s).1 < (pairOf s).2 + 1 := by
        have : ((pairOf s).1 : ℚ) < (pairOf s).2 + 1 := by
          rw [← div_lt_one (by positivity), hp]; exact hs1
        exact_mod_cast this
      simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true']
      refine ⟨⟨hpos, hlt⟩, (hf' _).2 ?_⟩
      rwa [spectralRadius_eq_of_fin_cast (length_scaleCode _ c) (toMatrix (scaleCode _ c))
        (s • toMatrix c)
        fun i j ↦ by rw [toMatrix_scaleCode, hp]; rfl]
    · rintro ⟨p, hp⟩
      simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at hp
      obtain ⟨⟨hpos, hlt⟩, hfp⟩ := hp
      refine ⟨(p.1 : ℚ) / (p.2 + 1), by positivity, ?_, ?_⟩
      · rw [div_lt_one (by positivity)]; exact_mod_cast hlt
      · rw [← spectralRadius_eq_of_fin_cast (length_scaleCode p c) (toMatrix (scaleCode p c)) _
          fun i j ↦ by rw [toMatrix_scaleCode]; rfl]
        exact (hf' _).1 hfp

end RatMatrixCode
