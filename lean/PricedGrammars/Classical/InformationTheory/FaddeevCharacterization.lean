/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.Tuple.Basic
public import PricedGrammars.Classical.InformationTheory.RelativeEntropy
import PricedGrammars.Classical.InformationTheory.EntropyCharacterization

/-!
# A Faddeev-type characterisation of the entropy, under calibration at every arity

An *index* of finite probability vectors is a family `ψ n : (Fin n → ℝ) → ℝ`.
`PricedGrammars.Classical.InformationTheory.EntropyCharacterization` proves that a
block-splitting clause at every
arity, taken as a hypothesis with continuity and the calibration `ψ n (uniform) = log n`, forces
the entropy (`Faddeev.eq_entropy_of_uniformGrouping`).

This file carries a Faddeev-type list. `SatisfiesFaddeevAxioms` asks for
permutation invariance, continuity, the **pairwise recursion at every arity** —
merging the last two outcomes of a probability vector costs the merged vector's
index plus the merged mass times a two-outcome index — and the same
calibration `ψ n (uniform) = log n` at EVERY arity `n > 0`. Faddeev's theorem assumes the
calibration at two outcomes only and derives the rest; that derivation is not proved here, so
the list below is stronger than Faddeev's. The list forces the entropy at every probability vector
(`entropy_eq_of_faddeevAxioms`). The same conclusion holds when symmetry and continuity are
asked only on the probability simplex of each arity
(`eq_sum_negMulLog_of_faddeev_on_simplex`), so an index defined or continuous on laws alone is
covered.

## The route

The recursion merges two coordinates at a time; the block-splitting clause
merges a whole block at once. `blockGrouping_of_faddeev` bridges them by
induction on the block's size: peeling the block's last entry with the
recursion, then folding the peeled pair back in at the block's own arity, leaves
exactly the block identity. `appendGrouping_of_faddeev` then walks a run of
equal coordinates, one block at a time, into a vector of block masses;
permutation invariance is what lets a freshly merged block change places with
the coordinates still to be merged, and since those are all equal a single
transposition does it. At the uniform law that is the block-splitting clause
(`uniformGrouping_of_faddeev`), and
`Faddeev.eq_entropy_of_uniformGrouping` finishes.

## Main definitions

* `SatisfiesFaddeevAxioms` — permutation invariance, continuity, the pairwise
  recursion at every arity, and the uniform calibration.
* `Faddeev.simplexRetraction` — a continuous map of `Fin n → ℝ` into the probability
  simplex (for `n > 0`) that fixes every probability vector and commutes with every permutation
  of the coordinates.

## Main results

* `blockGrouping_of_faddeev` — **the pairwise recursion merges a whole block** of positive entries,
  given only that the one-outcome law scores zero (no calibration beyond arity one).
* `appendGrouping_of_faddeev` — and, under permutation invariance too, a run of equal positive
  coordinates splits into any table of positive block sizes adding up to its length.
* `uniformGrouping_of_faddeev` — **the block-splitting clause, derived**: the
  clause `EntropyCharacterization` had to assume.
* `entropy_eq_of_faddeevAxioms` — **the characterization**: an index meeting the
  list, the calibration at every arity included, is the entropy at every probability vector.
* `Faddeev.simplexRetraction_mem` — for `n > 0` the retraction lands in the simplex;
  `Faddeev.simplexRetraction_of_mem` — it fixes every probability vector;
  `Faddeev.simplexRetraction_comp_perm` — it commutes with permutations;
  `Faddeev.continuous_simplexRetraction` — it is continuous.
* `Faddeev.eq_sum_negMulLog_of_faddeev_on_simplex` — **the characterization on the
  simplex**: an index symmetric and continuous on the simplex of each arity, obeying the pairwise
  recursion and worth `log n` on the uniform law of arity `n`, is the entropy at every
  probability vector of every arity.

## Modeling decisions

* **An index is any family of real functions** `ψ n : (Fin n → ℝ) → ℝ`, defined on all of
  `Fin n → ℝ`, not only on the simplex. The entropy is `InformationTheory.entropy`, in natural
  logarithms, matching the calibration `ψ n (uniform) = log n`.
* **Where the requirements are asked.** In `SatisfiesFaddeevAxioms` continuity is asked of every
  `ψ n` on the whole space; the recursion only at probability vectors whose merged pair has
  positive mass. In `eq_sum_negMulLog_of_faddeev_on_simplex` continuity is `ContinuousOn` the
  simplex `{p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}` and symmetry is asked only at its points: the
  classical reading of the list.
* **The reduction to the whole-space list.** The index read through `simplexRetraction` (the
  positive parts rescaled, with any missing mass spread evenly) agrees with the given index on
  the simplex and meets `SatisfiesFaddeevAxioms`, whose characterization then applies.
* **Finite probability vectors.** The module is about finite probability vectors only.

## Scope

This module is the Faddeev-type characterisation under calibration at every arity, not Faddeev's
theorem. Faddeev assumes `ψ 2 (½, ½) = log 2` and continuity of the two-outcome index only and
derives the rest; that derivation is not in this module: `FaddeevUniformLaw` shows
`n ↦ ψ n (uniform)` additive and slowly varying, `ErdosAdditive` (Erdős's lemma) makes it a multiple
of `log n` (the fair coin fixes the multiple), `FaddeevTwoOutcome` carries two-outcome entropy to
every arity, and `FaddeevTheorem` assembles Faddeev's theorem, of which the results here are the
instance calibrated at every arity. The characterization here fixes an index only at probability
vectors; off the simplex nothing is said. No witness here shows any of the requirements
indispensable, and that the entropy itself meets the list is not stated here.

## Implementation notes

### Why the recursion is stated at the last two coordinates

`Fin.append u v` lives on `Fin (m + n)`, and `Fin.snoc` extends its right
factor without an associativity cast, while `Fin.cons` on its left factor needs
one. Merging the *last* two coordinates therefore keeps every arity in this
file definitionally equal to the one the goal wants, which is why the recursion
is written `ψ (n + 2) (Fin.snoc (Fin.snoc r x) y) = …`. Permutation invariance
is one of the requirements, so the choice of which adjacent pair to merge is
immaterial.

### The side conditions on the recursion

The clause is asked only at probability vectors, and only where the merged pair
carries positive mass — without that the two-outcome factor `ψ 2 (x / (x + y),
y / (x + y))` is evaluated at a division by zero and the requirement would be a
statement about a convention rather than about the index. Both side conditions
are the classical ones. At arity two the clause says only that `ψ 1` vanishes at
the one-outcome law, which the calibration at arity one already gives; it is left
in because excluding it would cost a case split and buy nothing. The three block
lemmas ask for no more of the calibration than that: the one-outcome law scores
zero.

### The tuple lemmas

`append_apply_of_lt`, `append_apply_of_le`, `snoc_apply_of_lt` and
`snoc_apply_of_eq` read a concatenation or an extension at an index described by
its numerical value rather than by `Fin.castAdd` / `Fin.natAdd` /
`Fin.castSucc`. Every reindexing in this file is checked coordinate by
coordinate against a numerical comparison, and these four are what make that a
matter of arithmetic.

## References

* D. K. Faddeev, *On the concept of entropy of a finite probabilistic scheme*, Uspekhi Mat. Nauk
  11 (1956), no. 1, 227–231 (the theorem with calibration at two outcomes).
* A. Rényi, *On measures of entropy and information*, Proc. Fourth Berkeley Symp. Math. Statist.
  Probab., Vol. 1, University of California Press, 1961, 547–561.
* J. Aczél and Z. Daróczy, *On Measures of Information and Their Characterizations*, Academic
  Press, 1975.

## Tags

entropy, Faddeev, grouping axiom, recursion, characterization, uniqueness,
negMulLog
-/

@[expose] public section

open scoped BigOperators

namespace Faddeev

/-! ### Reading a concatenation and an extension at a numbered coordinate -/

variable {α : Type*}

/-- A concatenation below the join is its left factor. -/
theorem append_apply_of_lt {j M : ℕ} (u : Fin j → α) (v : Fin M → α) (i : Fin (j + M))
    (k : Fin j) (h : (i : ℕ) = (k : ℕ)) : Fin.append u v i = u k := by
  rw [show i = Fin.castAdd M k from Fin.ext (by simpa using h), Fin.append_left]

/-- A concatenation at or above the join is its right factor. -/
theorem append_apply_of_le {j M : ℕ} (u : Fin j → α) (v : Fin M → α) (i : Fin (j + M))
    (k : Fin M) (h : (i : ℕ) = j + (k : ℕ)) : Fin.append u v i = v k := by
  rw [show i = Fin.natAdd j k from Fin.ext (by simpa using h), Fin.append_right]

/-- An extension below its last coordinate is the tuple it extends. -/
theorem snoc_apply_of_lt {n : ℕ} (u : Fin n → α) (x : α) (i : Fin (n + 1)) (k : Fin n)
    (h : (i : ℕ) = (k : ℕ)) : (Fin.snoc u x : Fin (n + 1) → α) i = u k := by
  rw [show i = k.castSucc from Fin.ext (by simpa using h), Fin.snoc_castSucc]

/-- An extension at its last coordinate is the value appended. -/
theorem snoc_apply_of_eq {n : ℕ} (u : Fin n → α) (x : α) (i : Fin (n + 1))
    (h : (i : ℕ) = n) : (Fin.snoc u x : Fin (n + 1) → α) i = x := by
  rw [show i = Fin.last n from Fin.ext (by simpa using h), Fin.snoc_last]

/-- The total of an extended tuple. -/
theorem sum_snoc {n : ℕ} (u : Fin n → ℝ) (x : ℝ) :
    ∑ i, (Fin.snoc u x : Fin (n + 1) → ℝ) i = (∑ i, u i) + x := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- The total of a concatenation. -/
theorem sum_append {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    ∑ i, Fin.append u v i = (∑ i, u i) + ∑ i, v i := by
  rw [Fin.sum_univ_add]
  simp

/-- Rescaling an extended tuple extends the rescaled tuple. -/
theorem snoc_div {n : ℕ} (u : Fin n → ℝ) (x t : ℝ) :
    (fun i => (Fin.snoc u x : Fin (n + 1) → ℝ) i / t)
      = Fin.snoc (fun i => u i / t) (x / t) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-! ### The classical list -/

/-- **The classical list of requirements on an index of finite probability vectors.** Permutation
invariance, continuity, the pairwise recursion at every arity (at probability vectors whose merged
pair has positive mass), and the calibration that the uniform law on `n > 0` outcomes is worth the
logarithm of `n`. -/
def SatisfiesFaddeevAxioms (ψ : ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop :=
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), ψ n (p ∘ σ) = ψ n p) ∧
  (∀ n : ℕ, Continuous (ψ n)) ∧
  (∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y → 0 < x + y →
    (∑ i, r i) + (x + y) = 1 →
    ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
      = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)]) ∧
  (∀ n : ℕ, 0 < n → ψ n (fun _ => ((n : ℝ))⁻¹) = Real.log n)

/-! ### From the pairwise recursion to the block-splitting clause -/

variable {ψ : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

/-- **A permutation-invariant index takes one value at two tuples matched by a bijection.** The
arities are then equal, and the bijection is a permutation. -/
theorem eq_of_symm_of_equiv
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), ψ n (p ∘ σ) = ψ n p)
    {n m : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) (e : Fin n ≃ Fin m)
    (h : ∀ i, p i = q (e i)) : ψ n p = ψ m q := by
  have hnm : n = m := Fin.equiv_iff_eq.mp ⟨e⟩
  subst hnm
  rw [show p = q ∘ e from funext h]
  exact hsym n e q

/-- Two runs of equal coordinates after a tuple are one run. Here the index is permutation
invariant. -/
theorem append_const_add_of_symm
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), ψ n (p ∘ σ) = ψ n p)
    {j M K : ℕ} (b : Fin j → ℝ) (c : ℝ) :
    ψ (j + M + K) (Fin.append (Fin.append b (fun _ : Fin M => c)) (fun _ : Fin K => c))
      = ψ (j + (M + K)) (Fin.append b (fun _ : Fin (M + K) => c)) := by
  refine eq_of_symm_of_equiv hsym _ _ (finCongr (Nat.add_assoc j M K)) fun i => ?_
  have hi := i.isLt
  by_cases h1 : (i : ℕ) < j
  · rw [append_apply_of_lt _ _ i (Fin.castAdd M ⟨(i : ℕ), h1⟩) (by simp),
      append_apply_of_lt _ _ (Fin.castAdd M ⟨(i : ℕ), h1⟩) ⟨(i : ℕ), h1⟩ (by simp),
      append_apply_of_lt _ _ _ ⟨(i : ℕ), h1⟩ (by simp)]
  · by_cases h2 : (i : ℕ) < j + M
    · rw [append_apply_of_lt _ _ i (Fin.natAdd j ⟨(i : ℕ) - j, by omega⟩) (by simp; omega),
        append_apply_of_le _ _ (Fin.natAdd j ⟨(i : ℕ) - j, by omega⟩)
          ⟨(i : ℕ) - j, by omega⟩ (by simp),
        append_apply_of_le _ _ _ ⟨(i : ℕ) - j, by omega⟩ (by simp; omega)]
    · rw [append_apply_of_le _ _ i ⟨(i : ℕ) - (j + M), by omega⟩ (by simp; omega),
        append_apply_of_le _ _ _ ⟨(i : ℕ) - j, by omega⟩ (by simp; omega)]

/-- **A merged block changes places with the run still to be merged.** The run's coordinates are all
equal, so the two readings differ by one transposition. Here the index is permutation invariant. -/
theorem append_snoc_const_of_symm
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), ψ n (p ∘ σ) = ψ n p)
    {j M : ℕ} (b : Fin j → ℝ) (c x : ℝ) :
    ψ (j + M + 1) (Fin.snoc (Fin.append b (fun _ : Fin M => c)) x)
      = ψ (j + 1 + M) (Fin.append (Fin.snoc b x) (fun _ : Fin M => c)) := by
  have hj : j < j + M + 1 := by omega
  have hjM : j + M < j + M + 1 := by omega
  set e : Fin (j + M + 1) ≃ Fin (j + 1 + M) :=
    (Equiv.swap (⟨j, hj⟩ : Fin (j + M + 1)) ⟨j + M, hjM⟩).trans
      (finCongr (by omega : j + M + 1 = j + 1 + M)) with he
  refine eq_of_symm_of_equiv hsym _ _ e fun i => ?_
  have hval : ((e i : Fin (j + 1 + M)) : ℕ)
      = if (i : ℕ) = j then j + M else if (i : ℕ) = j + M then j else (i : ℕ) := by
    rw [he]
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff]
  have hi := i.isLt
  by_cases hB : (i : ℕ) = j + M
  · have hev : ((e i : Fin (j + 1 + M)) : ℕ) = j := by
      rw [hval]
      split_ifs <;> omega
    rw [snoc_apply_of_eq _ _ i hB,
      append_apply_of_lt _ _ _ ⟨j, by omega⟩ (by rw [hev]),
      snoc_apply_of_eq _ _ ⟨j, by omega⟩ rfl]
  · by_cases hA : (i : ℕ) < j
    · have hev : ((e i : Fin (j + 1 + M)) : ℕ) = (i : ℕ) := by
        rw [hval, if_neg (by omega), if_neg hB]
      rw [snoc_apply_of_lt _ _ i ⟨(i : ℕ), by omega⟩ rfl,
        append_apply_of_lt _ _ ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ), hA⟩ rfl,
        append_apply_of_lt _ _ _ ⟨(i : ℕ), by omega⟩ (by rw [hev]),
        snoc_apply_of_lt _ _ ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ), hA⟩ rfl]
    · by_cases hC : (i : ℕ) = j
      · have hev : ((e i : Fin (j + 1 + M)) : ℕ) = j + M := by rw [hval, if_pos hC]
        rw [snoc_apply_of_lt _ _ i ⟨(i : ℕ), by omega⟩ rfl,
          append_apply_of_le _ _ ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ) - j, by omega⟩ (by simp; omega),
          append_apply_of_le _ _ _ ⟨M - 1, by omega⟩ (by rw [hev]; simp; omega)]
      · have hev : ((e i : Fin (j + 1 + M)) : ℕ) = (i : ℕ) := by
          rw [hval, if_neg hC, if_neg hB]
        rw [snoc_apply_of_lt _ _ i ⟨(i : ℕ), by omega⟩ rfl,
          append_apply_of_le _ _ ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ) - j, by omega⟩ (by simp; omega),
          append_apply_of_le _ _ _ ⟨(i : ℕ) - (j + 1), by omega⟩ (by rw [hev]; simp; omega)]

/-- **The pairwise recursion merges a whole block.** A tuple followed by a block of positive entries
reads as the tuple followed by the block's total, plus that total times the index of the block's own
proportions. The induction peels the block's last entry with the recursion and folds the same pair
back in at the block's own arity, where the recursion applies again. Here the one-outcome law scores
zero, the block is nonempty, the coordinates before it are nonnegative, and the whole is a
probability vector. -/
theorem blockGrouping_of_faddeev
    (hone : ψ 1 (fun _ => (1 : ℝ)) = 0)
    (hrec : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y))
          + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    {m n : ℕ} (hm : 0 < m) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (hsum : (∑ i, q i) + ∑ i, b i = 1) :
    ψ (n + m) (Fin.append q b)
      = ψ (n + 1) (Fin.snoc q (∑ i, b i))
        + (∑ i, b i) * ψ m (fun i => b i / ∑ i', b i') := by
  have key : ∀ (k : ℕ) (b : Fin (k + 1) → ℝ), (∀ i, 0 < b i) →
      (∑ i, q i) + ∑ i, b i = 1 →
      ψ (n + (k + 1)) (Fin.append q b)
        = ψ (n + 1) (Fin.snoc q (∑ i, b i))
          + (∑ i, b i) * ψ (k + 1) (fun i => b i / ∑ i', b i') := by
    intro k
    induction k with
    | zero =>
      intro b hb _
      have hb0 : ∑ i, b i = b 0 := Fin.sum_univ_one b
      have hzero : ψ 1 (fun i => b i / ∑ i', b i') = 0 := by
        have hcst : (fun i : Fin 1 => b i / ∑ i', b i') = fun _ => (1 : ℝ) := by
          funext i
          rw [Subsingleton.elim i 0, hb0, div_self (ne_of_gt (hb 0))]
        rw [hcst, hone]
      rw [Fin.append_right_eq_snoc q b, hzero, hb0, mul_zero, add_zero]
    | succ k ih =>
      intro b hb hsum
      have hbs : (Fin.snoc (Fin.snoc (Fin.init (Fin.init b)) (Fin.init b (Fin.last k)))
          (b (Fin.last (k + 1))) : Fin (k + 2) → ℝ) = b := by
        rw [Fin.snoc_init_self (Fin.init b), Fin.snoc_init_self b]
      set r : Fin k → ℝ := Fin.init (Fin.init b) with hrdef
      set w : ℝ := Fin.init b (Fin.last k) with hwdef
      set y : ℝ := b (Fin.last (k + 1)) with hydef
      have hw : 0 < w := hb _
      have hy : 0 < y := hb _
      have hrpos : ∀ i, 0 < r i := fun i => hb _
      have hsr : ∑ i, b i = (∑ i, r i) + w + y := by
        rw [← hbs, sum_snoc, sum_snoc]
      have ht : 0 < ∑ i, b i := by
        rw [hsr]
        have hnn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hrpos i).le)
        linarith
      have happ : (Fin.snoc (Fin.snoc (Fin.append q r) w) y : Fin (n + k + 1 + 1) → ℝ)
          = Fin.append q b := by
        rw [← Fin.append_snoc, ← Fin.append_snoc, hbs]
      have hqr : ∀ i, 0 ≤ Fin.append q r i := by
        intro i
        refine Fin.addCases (fun l => ?_) (fun s => ?_) i
        · rw [Fin.append_left]
          exact hq l
        · rw [Fin.append_right]
          exact (hrpos s).le
      have hsumqr : (∑ i, Fin.append q r i) + (w + y) = 1 := by
        rw [sum_append]
        rw [hsr] at hsum
        linarith
      have h1 := hrec (n + k) (Fin.append q r) w y hqr hw.le hy.le (by linarith) hsumqr
      have h2 : (Fin.snoc (Fin.append q r) (w + y) : Fin (n + k + 1) → ℝ)
          = Fin.append q (Fin.snoc r (w + y)) := (Fin.append_snoc q r (w + y)).symm
      have hb2 : ∀ i, 0 < (Fin.snoc r (w + y) : Fin (k + 1) → ℝ) i := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          linarith
        · intro j
          rw [Fin.snoc_castSucc]
          exact hrpos j
      have hsum2 : ∑ i, (Fin.snoc r (w + y) : Fin (k + 1) → ℝ) i = ∑ i, b i := by
        rw [sum_snoc, hsr]
        ring
      have h3 := ih (Fin.snoc r (w + y)) hb2 (by rw [hsum2]; exact hsum)
      have hne : (∑ i, b i) ≠ 0 := ne_of_gt ht
      have h4 := hrec k (fun i => r i / ∑ i', b i') (w / ∑ i', b i') (y / ∑ i', b i')
        (fun i => div_nonneg (hrpos i).le ht.le) (div_nonneg hw.le ht.le)
        (div_nonneg hy.le ht.le) (by positivity)
        (by
          rw [← Finset.sum_div, ← add_div, ← add_div, ← add_assoc, ← hsr]
          exact div_self hne)
      have harg : (fun i => b i / ∑ i', b i')
          = Fin.snoc (Fin.snoc (fun i => r i / ∑ i', b i') (w / ∑ i', b i'))
            (y / ∑ i', b i') := by
        rw [← snoc_div, ← snoc_div, hbs]
      have harg2 : (fun i => (Fin.snoc r (w + y) : Fin (k + 1) → ℝ) i / ∑ i', b i')
          = Fin.snoc (fun i => r i / ∑ i', b i') ((w + y) / ∑ i', b i') := by
        rw [← snoc_div]
      have hp1 : (w / ∑ i', b i') / (w / (∑ i', b i') + y / ∑ i', b i') = w / (w + y) := by
        rw [← add_div, div_div_div_cancel_right₀ hne]
      have hp2 : (y / ∑ i', b i') / (w / (∑ i', b i') + y / ∑ i', b i') = y / (w + y) := by
        rw [← add_div, div_div_div_cancel_right₀ hne]
      have h1' : ψ (n + (k + 1 + 1)) (Fin.append q b)
          = ψ (n + (k + 1)) (Fin.append q (Fin.snoc r (w + y)))
            + (w + y) * ψ 2 ![w / (w + y), y / (w + y)] := by
        rw [← happ, ← h2]
        exact h1
      have h4' : ψ (k + 1 + 1) (fun i => b i / ∑ i', b i')
          = ψ (k + 1) (fun i => (Fin.snoc r (w + y) : Fin (k + 1) → ℝ) i / ∑ i', b i')
            + ((w + y) / ∑ i', b i') * ψ 2 ![w / (w + y), y / (w + y)] := by
        rw [harg, harg2, add_div, ← hp1, ← hp2]
        exact h4
      rw [h1', h3, hsum2, h4']
      field_simp
      ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k b hb hsum

/-- **A run of equal coordinates splits into any table of block sizes.** The blocks are merged one
at a time, each of them at the end of the run, and each is then moved past what is left of it. Here
the index is permutation invariant, obeys the pairwise recursion and gives the one-outcome law zero;
the block sizes are positive and add up to the run's length, the common value of the run is
positive, the coordinates before it are nonnegative, and the whole is a probability vector. -/
theorem appendGrouping_of_faddeev
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), ψ n (p ∘ σ) = ψ n p)
    (hone : ψ 1 (fun _ => (1 : ℝ)) = 0)
    (hrec : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y))
          + (x + y) * ψ 2 ![x / (x + y), y / (x + y)]) :
    ∀ (l j M : ℕ) (a : Fin l → ℕ) (b : Fin j → ℝ) (c : ℝ), (∀ i, 0 < a i) →
      (∀ i, 0 ≤ b i) → 0 < c → ∑ i, a i = M → (∑ i, b i) + (M : ℝ) * c = 1 →
      ψ (j + M) (Fin.append b (fun _ : Fin M => c))
        = ψ (j + l) (Fin.append b (fun i => (a i : ℝ) * c))
          + ∑ i, ((a i : ℝ) * c) * ψ (a i) (fun _ => ((a i : ℝ))⁻¹) := by
  intro l
  induction l with
  | zero =>
    intro j M a b c _ _ _ hM _
    have hMzero : M = 0 := by
      rw [← hM]
      simp
    subst hMzero
    rw [show (fun _ : Fin 0 => c) = (fun i : Fin 0 => (a i : ℝ) * c) from
      funext fun i => i.elim0]
    simp
  | succ l ih =>
    intro j M a b c ha hb hc hM hsum
    have hsplit : M = (∑ i : Fin l, a i.succ) + a 0 := by
      rw [← hM, Fin.sum_univ_succ]
      omega
    subst hsplit
    have hcst : ∀ K : ℕ, ∑ _i : Fin K, c = (K : ℝ) * c := by
      intro K
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcne : c ≠ 0 := ne_of_gt hc
    have hqnn : ∀ i, 0 ≤ Fin.append b (fun _ : Fin (∑ i : Fin l, a i.succ) => c) i := by
      intro i
      refine Fin.addCases (fun s => ?_) (fun s => ?_) i
      · rw [Fin.append_left]
        exact hb s
      · rw [Fin.append_right]
        exact hc.le
    have hsumq : (∑ i, Fin.append b (fun _ : Fin (∑ i : Fin l, a i.succ) => c) i)
        + ∑ _i : Fin (a 0), c = 1 := by
      rw [sum_append, hcst, hcst]
      push_cast at hsum ⊢
      linarith
    have hblk := blockGrouping_of_faddeev hone hrec (ha 0)
      (Fin.append b (fun _ : Fin (∑ i : Fin l, a i.succ) => c)) hqnn (fun _ : Fin (a 0) => c)
      (fun _ => hc) hsumq
    rw [hcst] at hblk
    have hunif : (fun _ : Fin (a 0) => c / ((a 0 : ℝ) * c)) = fun _ => ((a 0 : ℝ))⁻¹ := by
      funext i
      rw [mul_comm, ← div_div, div_self hcne, one_div]
    rw [hunif] at hblk
    have hmove := append_snoc_const_of_symm hsym b c ((a 0 : ℝ) * c)
      (M := ∑ i : Fin l, a i.succ)
    have hih := ih (j + 1) (∑ i : Fin l, a i.succ) (fun i => a i.succ)
      (Fin.snoc b ((a 0 : ℝ) * c)) c (fun i => ha i.succ)
      (by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          positivity
        · intro s
          rw [Fin.snoc_castSucc]
          exact hb s)
      hc rfl
      (by
        rw [sum_snoc]
        push_cast at hsum ⊢
        linarith)
    have hcons : ψ (j + 1 + l) (Fin.append (Fin.snoc b ((a 0 : ℝ) * c))
          (fun i => ((a i.succ : ℕ) : ℝ) * c))
        = ψ (j + (l + 1)) (Fin.append b (fun i => ((a i : ℕ) : ℝ) * c)) := by
      refine eq_of_symm_of_equiv hsym _ _
        (finCongr (Nat.succ_add_eq_add_succ j l)) fun i => ?_
      have hfun : (Fin.cons ((a 0 : ℝ) * c) (fun i => ((a i.succ : ℕ) : ℝ) * c)
          : Fin (l + 1) → ℝ) = fun i => ((a i : ℕ) : ℝ) * c := by
        funext s
        refine Fin.cases ?_ ?_ s
        · rw [Fin.cons_zero]
        · intro t
          rw [Fin.cons_succ]
      rw [Fin.append_left_snoc, hfun]
      rfl
    rw [← append_const_add_of_symm hsym b c, hblk, hmove, hih, hcons, Fin.sum_univ_succ]
    ring

/-- **The block-splitting clause, derived from the classical list.** Reading the uniform law on `N`
outcomes as `l` blocks of sizes `a i` costs the index of the block proportions plus the
proportion-weighted total of the blocks' own indices. This is exactly the hypothesis
`Faddeev.eq_entropy_of_uniformGrouping` carries, so the classical list supplies it. Here the index
is permutation invariant, obeys the pairwise recursion and gives the one-outcome law zero, and the
block sizes `a i` are positive and add up to `N`. -/
theorem uniformGrouping_of_faddeev
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), ψ n (p ∘ σ) = ψ n p)
    (hone : ψ 1 (fun _ => (1 : ℝ)) = 0)
    (hrec : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y))
          + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (l N : ℕ) (a : Fin l → ℕ) (ha : ∀ i, 0 < a i) (hN : ∑ i, a i = N) :
    ψ N (fun _ => ((N : ℝ))⁻¹)
      = ψ l (fun i => (a i : ℝ) / (N : ℝ))
        + ∑ i, ((a i : ℝ) / (N : ℝ)) * ψ (a i) (fun _ => ((a i : ℝ))⁻¹) := by
  rcases Nat.eq_zero_or_pos N with hNzero | hpos
  · have hlzero : l = 0 := by
      by_contra hl
      have hlt : 0 < ∑ i, a i :=
        Finset.sum_pos (fun i _ => ha i) ⟨⟨0, Nat.pos_of_ne_zero hl⟩, Finset.mem_univ _⟩
      rw [hN, hNzero] at hlt
      exact absurd hlt (lt_irrefl 0)
    subst hlzero
    subst hNzero
    rw [show (fun _ : Fin 0 => (((0 : ℕ) : ℝ))⁻¹)
      = (fun i : Fin 0 => (a i : ℝ) / (((0 : ℕ) : ℝ))) from funext fun i => i.elim0]
    simp
  · have hNne : ((N : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hmain := appendGrouping_of_faddeev hsym hone hrec l 0 N a Fin.elim0 ((N : ℝ))⁻¹
      ha (fun i => i.elim0) (by positivity) hN (by simp [mul_inv_cancel₀ hNne])
    rw [Fin.elim0_append, Fin.elim0_append] at hmain
    have e1 : ψ (0 + N) ((fun _ : Fin N => ((N : ℝ))⁻¹) ∘ Fin.cast (Nat.zero_add N))
        = ψ N (fun _ => ((N : ℝ))⁻¹) :=
      eq_of_symm_of_equiv hsym _ _ (finCongr (Nat.zero_add N)) fun _ => rfl
    have e2 : ψ (0 + l) ((fun i => (a i : ℝ) * ((N : ℝ))⁻¹) ∘ Fin.cast (Nat.zero_add l))
        = ψ l (fun i => (a i : ℝ) / (N : ℝ)) :=
      eq_of_symm_of_equiv hsym _ _ (finCongr (Nat.zero_add l)) fun _ => by
        simp [div_eq_mul_inv]
    rw [e1, e2] at hmain
    rw [hmain]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [div_eq_mul_inv]

/-! ### The characterization -/

/-- **An index meeting the classical list is the entropy.** The recursion at
every arity gives the block-splitting clause, that clause and the calibration
force the value at every vector of ratios, those are dense in the simplex, and
continuity carries the value everywhere. -/
theorem entropy_eq_of_faddeevAxioms (hax : SatisfiesFaddeevAxioms ψ) (n : ℕ)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = InformationTheory.entropy Finset.univ p := by
  have hone : ψ 1 (fun _ => (1 : ℝ)) = 0 := by
    simpa using hax.2.2.2 1 Nat.one_pos
  exact eq_entropy_of_uniformGrouping (hax.2.1 n) hax.2.2.2
    (fun l N a ha hN => uniformGrouping_of_faddeev hax.1 hone hax.2.2.1 l N a ha hN)
    p hp hsum

/-! ### The characterization with symmetry and continuity on the simplex -/

noncomputable section

open Finset

/-- **A permutation-equivariant continuous retraction onto the probability simplex.** The
positive parts of the coordinates are kept, any mass short of one is spread evenly over the
coordinates, and the result is divided by the larger of the positive mass and one. -/
def simplexRetraction {n : ℕ} (p : Fin n → ℝ) : Fin n → ℝ := fun i =>
  (max (p i) 0 + max (1 - ∑ j, max (p j) 0) 0 / n) / max (∑ j, max (p j) 0) 1

/-- At positive arity the retraction lands in the probability simplex. -/
theorem simplexRetraction_mem {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) :
    (∀ i, 0 ≤ simplexRetraction p i) ∧ ∑ i, simplexRetraction p i = 1 := by
  set S := ∑ j, max (p j) 0
  have hM : 0 < max S 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun i => ?_, ?_⟩
  · unfold simplexRetraction
    positivity
  · unfold simplexRetraction
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', div_eq_one_iff_eq hM.ne']
    rcases le_total S 1 with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]
      ring
    · rw [max_eq_right (by linarith), max_eq_left h, add_zero]

/-- The retraction fixes every probability vector. -/
theorem simplexRetraction_of_mem {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : simplexRetraction p = p := by
  have hS : ∑ j, max (p j) 0 = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => max_eq_left (hp j)
  funext i
  simp [simplexRetraction, hS, max_eq_left (hp i)]

/-- The retraction commutes with every permutation of the coordinates. -/
theorem simplexRetraction_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    simplexRetraction (p ∘ σ) = simplexRetraction p ∘ σ := by
  have hS : ∑ j, max (p (σ j)) 0 = ∑ j, max (p j) 0 :=
    Equiv.sum_comp σ (fun j => max (p j) 0)
  funext i
  simp only [simplexRetraction, Function.comp_apply, hS]

/-- The retraction is continuous. -/
theorem continuous_simplexRetraction (n : ℕ) :
    Continuous (simplexRetraction : (Fin n → ℝ) → Fin n → ℝ) := by
  have hS : Continuous fun p : Fin n → ℝ => ∑ j, max (p j) 0 :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).max continuous_const
  refine continuous_pi fun i => ?_
  refine Continuous.div (((continuous_apply i).max continuous_const).add
    (((continuous_const.sub hS).max continuous_const).div_const _)) (hS.max continuous_const)
    fun p => ?_
  exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

/-- **The classical characterization, with symmetry and continuity asked on the simplex only.**
An index symmetric at probability vectors, continuous on the simplex of each arity, obeying the
pairwise recursion at probability vectors and worth `log n` on the uniform law of arity `n > 0`
equals `Σ_i −p_i log p_i` at every probability vector. -/
theorem eq_sum_negMulLog_of_faddeev_on_simplex (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ∀ n : ℕ, ContinuousOn (ψ n) {p : Fin n → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (hcal : ∀ n : ℕ, 0 < n → ψ n (fun _ => ((n : ℝ))⁻¹) = Real.log n)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = ∑ i, Real.negMulLog (p i) := by
  set ψ' : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n q => ψ n (simplexRetraction q) with hψ'
  have hfix : ∀ {m : ℕ} (q : Fin m → ℝ), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ψ' m q = ψ m q :=
    fun q hq hs => by simp only [hψ', simplexRetraction_of_mem hq hs]
  have hax : SatisfiesFaddeevAxioms ψ' := by
    refine ⟨fun m σ q => ?_, fun m => ?_, fun m r x y hr hx hy hxy hs => ?_, fun m hm => ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact congrArg _ (Subsingleton.elim _ _)
      · obtain ⟨h0, h1⟩ := simplexRetraction_mem hm q
        simp only [hψ', simplexRetraction_comp_perm]
        exact hsym m σ _ h0 h1
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : ψ' 0 = fun _ => ψ' 0 0 := funext fun q => congrArg _ (Subsingleton.elim _ _)
        rw [this]
        exact continuous_const
      · exact (hcont m).comp_continuous (continuous_simplexRetraction m)
          fun q => simplexRetraction_mem hm q
    · have hsr : ∑ i, r i ≥ 0 := Finset.sum_nonneg fun i _ => hr i
      rw [hfix _ ?_ ?_, hfix _ ?_ ?_, hfix _ ?_ ?_]
      · exact hgroup m r x y hr hx hy hxy hs
      · intro i
        fin_cases i <;> simp [div_nonneg, hx, hy, hxy.le]
      · simp [Fin.sum_univ_two, ← add_div, div_self hxy.ne']
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hxy.le]
        · simp [hr j]
      · rw [sum_snoc]
        exact hs
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hy]
        · refine Fin.lastCases ?_ (fun k => ?_) j
          · simp [hx]
          · simp [hr k]
      · rw [sum_snoc, sum_snoc]
        linarith
    · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [hfix _ (fun _ => inv_nonneg.mpr hm'.le) (by simp [hm'.ne'])]
      exact hcal m hm
  rw [← hfix p hp hsum, entropy_eq_of_faddeevAxioms hax n p hp hsum]
  rfl

end

end Faddeev
