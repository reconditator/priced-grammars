/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
import Mathlib.InformationTheory.Coding.KraftMcMillan
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# Kraft's inequality and Shannon's code at countably many codewords

A code over a finite alphabet of `D` letters assigns words to the points of an index set. Mathlib
proves the Kraft–McMillan inequality `Σ_w D^{−|w|} ≤ 1` for a FINITE uniquely decodable set of
words. This module carries it to every uniquely decodable set, finite or infinite, and to prefix
codes; proves the converse at countably many codewords (lengths with Kraft sum at most one are the
lengths of a prefix code); and reads both against the entropy of a law: every uniquely decodable or
prefix code has mean length at least the entropy in `D`-ary units, and Shannon's code, the prefix
code with lengths `⌈log_D (1/p_i)⌉`, has mean length at most the entropy plus one, and below it when
the entropy is finite.

## Main definitions

* `InformationTheory.IsPrefixFree` — no word of the set is a prefix of another.
* `InformationTheory.wordValue`, `InformationTheory.valueWord` — the number a word spells in base
  `D`, and the word of a given length spelling a number.

## Main results

* `InformationTheory.kraft_mcmillan_inequality_tsum` — a uniquely decodable set of words over an
  alphabet of `D` letters has `Σ_w D^{−|w|} ≤ 1`;
  `InformationTheory.IsPrefixFree.kraft_inequality_tsum` — the same for a prefix-free set (the
  empty word allowed); `InformationTheory.kraft_mcmillan_inequality_tsum_of_injective` and
  `InformationTheory.IsPrefixFree.kraft_inequality_tsum_of_injective` — the same for an injective
  coding map.
* `InformationTheory.IsPrefixFree.uniquelyDecodable` — a prefix-free set without the empty word is
  uniquely decodable.
* `InformationTheory.exists_isPrefixFree_length_eq` — the converse: on a countable index set,
  lengths with `Σ_i D^{−ℓ_i} ≤ 1` are the lengths of an injective prefix code.
* `InformationTheory.tsum_negMulLog_le_log_mul_tsum_length` — for a law `p` and lengths with Kraft
  sum at most one, `Σ_i −p_i ln p_i ≤ ln D · Σ_i p_i ℓ_i` in `[0, ∞]`; its code forms
  `InformationTheory.tsum_negMulLog_le_log_mul_tsum_length_of_uniquelyDecodable` and
  `InformationTheory.IsPrefixFree.tsum_negMulLog_le_log_mul_tsum_length`.
* `InformationTheory.exists_shannonCode` — over `D ≥ 2` letters, a law with no zero entry on a
  countable set has a prefix code at the Shannon lengths, with
  `ln D · Σ_i p_i |c i| ≤ H(p) + ln D`, strictly when `H(p)` is finite.

## Modeling decisions

* Words are `List α` over a `Fintype` alphabet `α`, `D = Fintype.card α`. Unique decodability is
  Mathlib's `InformationTheory.UniquelyDecodable`.
* A law is a function `p : ι → ℝ≥0∞` with `Σ_i p_i = 1`, so no summability side condition is
  carried; its entropy is the series `Σ_i ENNReal.ofReal (−p_i ln p_i)` in `[0, ∞]`, natural
  logarithms throughout, and a `D`-ary length is compared with it through the factor `ln D`.
* The Shannon length is the least `ℓ` with `D^{−ℓ} ≤ p_i`, stated without logarithms; it is
  `⌈log_D (1/p_i)⌉`.
* The converse builds the codewords explicitly: in the order of increasing length, ties broken by
  an injection of the index set into `ℕ`, each codeword spells in base `D` the integer
  `Σ_{j before i} D^{ℓ_i − ℓ_j}`.

## Scope

* Shannon's code is stated for laws with no zero entry; a law with zeros is coded on its support
  (a point of zero mass has no finite Shannon length).
* The converse of Kraft's inequality is stated for countable index sets (every index set carrying
  a code over a finite alphabet is countable).
* Optimal (Huffman) codes, the strict Kraft inequality, and arithmetic coding are not treated.

## References

* L. G. Kraft, *A device for quantizing, grouping, and coding amplitude-modulated pulses*, MIT,
  1949.
* B. McMillan, *Two inequalities implied by unique decipherability*, IRE Trans. Inform. Theory 2
  (1956), 115–116.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, ch. 5.

## Tags

Kraft inequality, McMillan, prefix code, Shannon code, source coding, entropy
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Real

namespace InformationTheory

variable {α : Type*}

/-- A set of words is **prefix-free** when no word of the set is a prefix of another word of the
set. -/
def IsPrefixFree (S : Set (List α)) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u <+: v → u = v

/-- A subset of a uniquely decodable set of words is uniquely decodable. -/
theorem UniquelyDecodable.mono {S T : Set (List α)} (h : UniquelyDecodable S) (hTS : T ⊆ S) :
    UniquelyDecodable T :=
  fun L₁ L₂ h₁ h₂ hf => h L₁ L₂ (fun w hw => hTS (h₁ w hw)) (fun w hw => hTS (h₂ w hw)) hf

/-- **A prefix-free code is uniquely decodable**, once the empty word is excluded. -/
theorem IsPrefixFree.uniquelyDecodable {S : Set (List α)} (h : IsPrefixFree S) (hε : [] ∉ S) :
    UniquelyDecodable S := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ h₂ hf
    cases L₂ with
    | nil => rfl
    | cons w L₂ =>
      exfalso
      have hw := h₂ w (by simp)
      simp only [List.flatten_nil, List.flatten_cons] at hf
      have : w = [] := List.append_eq_nil_iff.mp hf.symm |>.1
      exact hε (this ▸ hw)
  | cons w₁ L₁ ih =>
    intro L₂ h₁ h₂ hf
    cases L₂ with
    | nil =>
      exfalso
      have hw := h₁ w₁ (by simp)
      simp only [List.flatten_nil, List.flatten_cons] at hf
      exact hε ((List.append_eq_nil_iff.mp hf).1 ▸ hw)
    | cons w₂ L₂ =>
      simp only [List.flatten_cons] at hf
      have hw₁ := h₁ w₁ (by simp)
      have hw₂ := h₂ w₂ (by simp)
      have hp₁ : w₁ <+: w₁ ++ L₁.flatten := List.prefix_append _ _
      have hp₂ : w₂ <+: w₁ ++ L₁.flatten := hf ▸ List.prefix_append _ _
      have hw : w₁ = w₂ := by
        rcases List.prefix_or_prefix_of_prefix hp₁ hp₂ with h' | h'
        · exact h hw₁ hw₂ h'
        · exact (h hw₂ hw₁ h').symm
      subst hw
      rw [ih L₂ (fun w hw => h₁ w (by simp [hw])) (fun w hw => h₂ w (by simp [hw]))
        (List.append_cancel_left hf)]

section Kraft

variable [Fintype α] [Nonempty α]

/-- **The Kraft–McMillan inequality at countably many codewords.** Over a finite alphabet of `D`
letters, every uniquely decodable set of words, finite or infinite, has `Σ_w D^{−|w|} ≤ 1`. -/
theorem kraft_mcmillan_inequality_tsum {S : Set (List α)} (h : UniquelyDecodable S) :
    ∑' w : S, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (w : List α).length ≤ 1 := by
  have hD : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  set F : Finset (List α) := s.map (Function.Embedding.subtype _) with hF
  have hFS : (F : Set (List α)) ⊆ S := by
    intro w hw
    simp only [hF, Finset.coe_map, Function.Embedding.subtype_apply, Set.mem_image,
      Finset.mem_coe] at hw
    obtain ⟨x, _, rfl⟩ := hw
    exact x.2
  have hK := kraft_mcmillan_inequality (h.mono hFS)
  have heq : ∑ w ∈ s, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (w : List α).length =
      ENNReal.ofReal (∑ w ∈ F, (1 / Fintype.card α : ℝ) ^ w.length) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hF, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Function.Embedding.subtype_apply, ENNReal.ofReal_pow (by positivity), one_div,
      ENNReal.ofReal_inv_of_pos hD, ENNReal.ofReal_natCast]
  rw [heq]
  exact ENNReal.ofReal_le_one.mpr hK

/-- **Kraft's inequality for a prefix-free set of words**, finite or infinite: `Σ_w D^{−|w|} ≤ 1`
over an alphabet of `D` letters. -/
theorem IsPrefixFree.kraft_inequality_tsum {S : Set (List α)} (h : IsPrefixFree S) :
    ∑' w : S, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (w : List α).length ≤ 1 := by
  by_cases hε : [] ∈ S
  · have hS : S = {[]} := by
      ext v
      refine ⟨fun hv => (h hε hv (List.nil_prefix)).symm, fun hv => ?_⟩
      rw [Set.mem_singleton_iff.mp hv]
      exact hε
    subst hS
    rw [tsum_singleton [] (fun w : List α => ((Fintype.card α : ℝ≥0∞)⁻¹) ^ w.length)]
    simp
  · exact kraft_mcmillan_inequality_tsum (h.uniquelyDecodable hε)

/-- **Kraft–McMillan for a code**: an injective coding map `c` of any index set whose codewords form
a uniquely decodable set has `Σ_i D^{−|c i|} ≤ 1`. -/
theorem kraft_mcmillan_inequality_tsum_of_injective {ι : Type*} {c : ι → List α}
    (hc : Function.Injective c) (h : UniquelyDecodable (Set.range c)) :
    ∑' i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (c i).length ≤ 1 := by
  rw [← tsum_range (fun w : List α => ((Fintype.card α : ℝ≥0∞)⁻¹) ^ w.length) hc]
  exact kraft_mcmillan_inequality_tsum h

/-- **Kraft for a prefix code**: an injective coding map whose codewords form a prefix-free set
has `Σ_i D^{−|c i|} ≤ 1`. -/
theorem IsPrefixFree.kraft_inequality_tsum_of_injective {ι : Type*} {c : ι → List α}
    (hc : Function.Injective c) (h : IsPrefixFree (Set.range c)) :
    ∑' i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (c i).length ≤ 1 := by
  rw [← tsum_range (fun w : List α => ((Fintype.card α : ℝ≥0∞)⁻¹) ^ w.length) hc]
  exact h.kraft_inequality_tsum

end Kraft

section Words

variable [Fintype α]

/-- **The number a word spells** in base `D = |α|`, most significant letter first, the letters
numbered by `Fintype.equivFin`. -/
def wordValue (w : List α) : ℕ :=
  w.foldl (fun acc a => acc * Fintype.card α + (Fintype.equivFin α a : ℕ)) 0

theorem foldl_wordValue (a : ℕ) (t : List α) :
    t.foldl (fun acc a => acc * Fintype.card α + (Fintype.equivFin α a : ℕ)) a =
      a * Fintype.card α ^ t.length + wordValue t := by
  induction t generalizing a with
  | nil => simp [wordValue]
  | cons x t ih =>
    simp only [List.foldl_cons, wordValue, List.length_cons]
    rw [ih, ih (0 * _ + _)]
    simp only [zero_mul, zero_add, pow_succ]
    ring

/-- The number spelt by `u ++ t` is `value(u)·D^{|t|} + value(t)`. -/
theorem wordValue_append (u t : List α) :
    wordValue (u ++ t) = wordValue u * Fintype.card α ^ t.length + wordValue t := by
  rw [wordValue, List.foldl_append, foldl_wordValue]
  rfl

theorem wordValue_singleton (x : α) : wordValue [x] = Fintype.equivFin α x := by
  simp [wordValue]

/-- A word of length `n` spells a number below `D^n`. -/
theorem wordValue_lt (t : List α) : wordValue t < Fintype.card α ^ t.length := by
  induction t using List.reverseRecOn with
  | nil => simp [wordValue]
  | append_singleton t x ih =>
    rw [wordValue_append, List.length_append, List.length_singleton, pow_succ,
      wordValue_singleton]
    have hx := (Fintype.equivFin α x).isLt
    calc wordValue t * Fintype.card α ^ 1 + ↑(Fintype.equivFin α x)
        < (wordValue t + 1) * Fintype.card α := by rw [pow_one, add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

variable [Nonempty α]

/-- **The word of length `ℓ` spelling `k mod D^ℓ`** in base `D = |α|`, most significant letter
first. -/
def valueWord : ℕ → ℕ → List α
  | 0, _ => []
  | ℓ + 1, k => valueWord ℓ (k / Fintype.card α) ++
      [(Fintype.equivFin α).symm ⟨k % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩]

@[simp]
theorem length_valueWord (ℓ k : ℕ) : (valueWord ℓ k : List α).length = ℓ := by
  induction ℓ generalizing k with
  | zero => rfl
  | succ ℓ ih => simp [valueWord, ih]

/-- The word of length `ℓ` built from `k` spells `k mod D^ℓ`. -/
theorem wordValue_valueWord (ℓ k : ℕ) :
    wordValue (valueWord ℓ k : List α) = k % Fintype.card α ^ ℓ := by
  induction ℓ generalizing k with
  | zero => simp [valueWord, wordValue, Nat.mod_one]
  | succ ℓ ih =>
    rw [valueWord, wordValue_append, ih, wordValue_singleton, Equiv.apply_symm_apply,
      List.length_singleton, pow_one, pow_succ', Nat.mod_mul]
    ring

end Words

section Converse

variable [Fintype α] [Nonempty α]

/-- At a finite nonzero base, `x^(L − ℓ) = x^L·(x⁻¹)^ℓ` for `ℓ ≤ L`. -/
theorem _root_.ENNReal.pow_sub_eq_mul_inv_pow {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) {L ℓ : ℕ}
    (h : ℓ ≤ L) : x ^ (L - ℓ) = x ^ L * x⁻¹ ^ ℓ := by
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel h0 ht, one_pow, mul_one]

/-- **Kraft's sum counted at a common length.** If `Σ_i D^{−ℓ_i} ≤ 1`, then, for `D ≠ 0` and every
finite set `F` of indices with lengths at most `L`, `Σ_{j ∈ F} D^{L − ℓ_j} ≤ D^L`. -/
theorem sum_pow_sub_le_of_tsum_inv_pow_le_one {ι : Type*} {D : ℕ} (hD : D ≠ 0) {ℓ : ι → ℕ}
    (h : ∑' i, ((D : ℝ≥0∞)⁻¹) ^ ℓ i ≤ 1) (F : Finset ι) (L : ℕ)
    (hF : ∀ j ∈ F, ℓ j ≤ L) :
    ∑ j ∈ F, D ^ (L - ℓ j) ≤ D ^ L := by
  have : ((∑ j ∈ F, D ^ (L - ℓ j) : ℕ) : ℝ≥0∞) ≤ ((D ^ L : ℕ) : ℝ≥0∞) := by
    push_cast
    rw [Finset.sum_congr rfl fun j hj => ENNReal.pow_sub_eq_mul_inv_pow
      (by exact_mod_cast hD) (ENNReal.natCast_ne_top D) (hF j hj), ← Finset.mul_sum]
    calc _ ≤ (D : ℝ≥0∞) ^ L * 1 := mul_le_mul_right ((ENNReal.sum_le_tsum F).trans h) _
      _ = _ := mul_one _
  exact_mod_cast this

/-- **The converse of Kraft's inequality at countably many codewords.** Over a finite alphabet of
`D` letters, lengths `ℓ_i` on a countable index set with `Σ_i D^{−ℓ_i} ≤ 1` are the lengths of an
injective code whose codewords form a prefix-free set. The codewords are assigned in the order of
increasing length (ties broken by an enumeration), each the `D`-ary expansion of the Kraft sum of
the codewords before it. -/
theorem exists_isPrefixFree_length_eq {ι : Type*} [Countable ι] (ℓ : ι → ℕ)
    (h : ∑' i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ ℓ i ≤ 1) :
    ∃ c : ι → List α, Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      ∀ i, (c i).length = ℓ i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set D := Fintype.card α with hD
  have hDpos : 0 < D := Fintype.card_pos
  let r : ι → ι → Prop := fun j i => ℓ j < ℓ i ∨ (ℓ j = ℓ i ∧ e j < e i)
  have hr_le : ∀ {j i}, r j i → ℓ j ≤ ℓ i := by
    intro j i hji; rcases hji with h1 | h1
    · exact h1.le
    · exact h1.1.le
  have hr_irrefl : ∀ i, ¬ r i i := by
    intro i hi; rcases hi with h1 | h1
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h1.2
  have hr_trans : ∀ {a b c}, r a b → r b c → r a c := by
    intro a b c hab hbc
    rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2.1 ▸ h1)
    · exact Or.inl (h1.1 ▸ h2)
    · exact Or.inr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hfin : ∀ i, {j | r j i}.Finite := by
    intro i
    have hne : ((D : ℝ≥0∞)⁻¹) ^ ℓ i ≠ 0 :=
      pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    refine (ENNReal.finite_const_le_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top h) hne).subset fun j hj => ?_
    have hD1 : (D : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast hDpos)
    exact pow_le_pow_of_le_one (zero_le) hD1 (hr_le hj)
  let B : ι → Finset ι := fun i => (hfin i).toFinset
  have hB : ∀ {j i}, j ∈ B i ↔ r j i := by
    intro j i; simp [B]
  let k : ι → ℕ := fun i => ∑ j ∈ B i, D ^ (ℓ i - ℓ j)
  have hk_lt : ∀ i, k i < D ^ ℓ i := by
    intro i
    have hi : i ∉ B i := fun h' => hr_irrefl i (hB.mp h')
    have := sum_pow_sub_le_of_tsum_inv_pow_le_one hDpos.ne' h (insert i (B i)) (ℓ i) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact hr_le (hB.mp hj))
    rw [Finset.sum_insert hi, Nat.sub_self, pow_zero] at this
    change 1 + k i ≤ D ^ ℓ i at this
    omega
  have hk_step : ∀ {i j}, r i j → (k i + 1) * D ^ (ℓ j - ℓ i) ≤ k j := by
    intro i j hij
    have hi : i ∉ B i := fun h' => hr_irrefl i (hB.mp h')
    have hsub : insert i (B i) ⊆ B j := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hB.mpr hij
      · exact hB.mpr (hr_trans (hB.mp hm) hij)
    calc (k i + 1) * D ^ (ℓ j - ℓ i)
        = ∑ m ∈ insert i (B i), D ^ (ℓ j - ℓ m) := by
          rw [Finset.sum_insert hi, add_mul, one_mul, add_comm]
          congr 1
          change (∑ m ∈ B i, D ^ (ℓ i - ℓ m)) * _ = _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [← pow_add]
          congr 1
          have h1 := hr_le (hB.mp hm)
          have h2 := hr_le hij
          omega
      _ ≤ k j := Finset.sum_le_sum_of_subset hsub
  let c : ι → List α := fun i => valueWord (ℓ i) (k i)
  have hcv : ∀ i, wordValue (c i) = k i := fun i => by
    simp only [c, wordValue_valueWord]
    exact Nat.mod_eq_of_lt (hk_lt i)
  have hpre : ∀ {i j}, c i <+: c j → i = j := by
    intro i j hij
    obtain ⟨t, ht⟩ := hij
    have hlen : ℓ i + t.length = ℓ j := by
      have := congrArg List.length ht
      simpa [c] using this
    have hval : k j = k i * D ^ t.length + wordValue t := by
      rw [← hcv j, ← ht, wordValue_append, hcv]
    have htlt := wordValue_lt t
    by_contra hne
    have hor : r i j ∨ r j i := by
      rcases lt_trichotomy (ℓ i) (ℓ j) with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_or_gt_of_ne (fun h' => hne (he h')) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · omega
    rcases hor with h1 | h1
    · have := hk_step h1
      rw [show ℓ j - ℓ i = t.length by omega, hval, add_mul, one_mul] at this
      linarith
    · have := hk_step h1
      have h0 : t.length = 0 := by have := hr_le h1; omega
      rw [h0, pow_zero, mul_one] at hval
      rw [h0, pow_zero] at htlt
      rw [show ℓ i - ℓ j = 0 by omega, pow_zero, mul_one] at this
      omega
  refine ⟨c, fun i j h' => hpre (h' ▸ List.prefix_refl _), ?_, fun i => by simp [c]⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  rw [hpre hij]

end Converse

/-- **The source-coding lower bound from Kraft's sum.** For a number of letters `D > 0`, a law `p`
on any index set and lengths `ℓ` with `Σ_i D^{−ℓ_i} ≤ 1`, the entropy `Σ_i −p_i ln p_i` in `[0, ∞]`
is at most `ln D` times the mean length `Σ_i p_i ℓ_i`: in `D`-ary units, the mean length is at least
the entropy. -/
theorem tsum_negMulLog_le_log_mul_tsum_length {ι : Type*} (D : ℕ) (hD : 0 < D)
    (p : ι → ℝ≥0∞) (hp : ∑' i, p i = 1) (ℓ : ι → ℕ)
    (h : ∑' i, ((D : ℝ≥0∞)⁻¹) ^ ℓ i ≤ 1) :
    ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) ≤
      ENNReal.ofReal (Real.log D) * ∑' i, p i * ℓ i := by
  have hpt : ∀ i, p i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hp ▸ ENNReal.le_tsum i)
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have hterm : ∀ i, ENNReal.ofReal (negMulLog (p i).toReal) + p i ≤
      ENNReal.ofReal (Real.log D) * (p i * ℓ i) + ((D : ℝ≥0∞)⁻¹) ^ ℓ i := by
    intro i
    have hx : 0 ≤ (p i).toReal := ENNReal.toReal_nonneg
    have hx1 : (p i).toReal ≤ 1 := by
      have : p i ≤ 1 := hp ▸ ENNReal.le_tsum i
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have hnn : 0 ≤ negMulLog (p i).toReal := negMulLog_nonneg hx hx1
    have hr : negMulLog (p i).toReal + (p i).toReal ≤
        (p i).toReal * (ℓ i * Real.log D) + ((D : ℝ)⁻¹) ^ ℓ i := by
      have h' := negMulLog_le_sub_sub_mul_log hx (by positivity : 0 < ((D : ℝ)⁻¹) ^ ℓ i)
      rw [Real.log_pow, Real.log_inv] at h'
      linarith
    have hq : ((D : ℝ≥0∞)⁻¹) ^ ℓ i = ENNReal.ofReal (((D : ℝ)⁻¹) ^ ℓ i) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hD),
        ENNReal.ofReal_natCast]
    have hpl : ENNReal.ofReal (Real.log D) * (p i * ℓ i) =
        ENNReal.ofReal ((p i).toReal * (ℓ i * Real.log D)) := by
      rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hpt i),
        ENNReal.ofReal_natCast]
      ring
    rw [hq, hpl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ENNReal.ofReal (negMulLog (p i).toReal) + p i
        = ENNReal.ofReal (negMulLog (p i).toReal + (p i).toReal) := by
          rw [ENNReal.ofReal_add hnn hx, ENNReal.ofReal_toReal (hpt i)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hr
  have hsum := ENNReal.tsum_le_tsum hterm
  rw [ENNReal.tsum_add, ENNReal.tsum_add, hp, ENNReal.tsum_mul_left] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    (hsum.trans (add_le_add_right h _))

section SourceCoding

variable [Fintype α] [Nonempty α]

/-- **Shannon's lower bound for a uniquely decodable code** at countably many codewords: the mean
codeword length in `D`-ary units is at least the entropy, `H(p) ≤ ln D · Σ_i p_i |c i|`. Here `c` is
an injective coding map with uniquely decodable codewords over `D` letters and `p` a law on its
index set. -/
theorem tsum_negMulLog_le_log_mul_tsum_length_of_uniquelyDecodable {ι : Type*}
    {c : ι → List α} (hc : Function.Injective c) (h : UniquelyDecodable (Set.range c))
    (p : ι → ℝ≥0∞) (hp : ∑' i, p i = 1) :
    ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) ≤
      ENNReal.ofReal (Real.log (Fintype.card α)) * ∑' i, p i * (c i).length :=
  tsum_negMulLog_le_log_mul_tsum_length _ Fintype.card_pos p hp _
    (kraft_mcmillan_inequality_tsum_of_injective hc h)

/-- **Shannon's lower bound for a prefix code** at countably many codewords:
`H(p) ≤ ln D · Σ_i p_i |c i|`. Here `c` is an injective coding map with prefix-free codewords over
`D` letters and `p` a law on its index set. -/
theorem IsPrefixFree.tsum_negMulLog_le_log_mul_tsum_length {ι : Type*}
    {c : ι → List α} (hc : Function.Injective c) (h : IsPrefixFree (Set.range c))
    (p : ι → ℝ≥0∞) (hp : ∑' i, p i = 1) :
    ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) ≤
      ENNReal.ofReal (Real.log (Fintype.card α)) * ∑' i, p i * (c i).length :=
  InformationTheory.tsum_negMulLog_le_log_mul_tsum_length _ Fintype.card_pos p hp _
    (h.kraft_inequality_tsum_of_injective hc)

/-- **Shannon's code for a law on a countable set.** Over an alphabet of `D ≥ 2` letters, a law `p`
with no zero entry on a countable set has an injective prefix code whose codeword at `i` has the
Shannon length, the least `ℓ` with `D^{−ℓ} ≤ p_i` (that is `⌈log_D (1/p_i)⌉`). Its mean length
satisfies `ln D · Σ_i p_i |c i| ≤ H(p) + ln D` in `[0, ∞]`, strictly when the entropy is finite:
fewer than `H_D(p) + 1` letters per symbol. -/
theorem exists_shannonCode (hα : 1 < Fintype.card α) {ι : Type*} [Countable ι]
    (p : ι → ℝ≥0∞) (hp : ∑' i, p i = 1) (hp0 : ∀ i, p i ≠ 0) :
    ∃ c : ι → List α, Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      (∀ i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (c i).length ≤ p i ∧
        ∀ m < (c i).length, p i < ((Fintype.card α : ℝ≥0∞)⁻¹) ^ m) ∧
      ENNReal.ofReal (Real.log (Fintype.card α)) * ∑' i, p i * (c i).length ≤
        ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) +
          ENNReal.ofReal (Real.log (Fintype.card α)) ∧
      (∑' i, ENNReal.ofReal (negMulLog (p i).toReal) ≠ ⊤ →
        ENNReal.ofReal (Real.log (Fintype.card α)) * ∑' i, p i * (c i).length <
          ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) +
            ENNReal.ofReal (Real.log (Fintype.card α))) := by
  classical
  set D := Fintype.card α with hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast Fintype.card_pos
  have hD1 : (1 : ℝ) < D := by exact_mod_cast hα
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hpt : ∀ i, p i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hp ▸ ENNReal.le_tsum i)
  have hinv : ((D : ℝ≥0∞)⁻¹) = ENNReal.ofReal ((D : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hD0, ENNReal.ofReal_natCast]
  have hex : ∀ i, ∃ ℓ : ℕ, ((D : ℝ≥0∞)⁻¹) ^ ℓ ≤ p i := by
    intro i
    have hx : 0 < (p i).toReal := ENNReal.toReal_pos (hp0 i) (hpt i)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (inv_lt_one_of_one_lt₀ hD1)
    refine ⟨n, ?_⟩
    rw [hinv, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_toReal (hpt i)]
    exact ENNReal.ofReal_le_ofReal hn.le
  let ℓ : ι → ℕ := fun i => Nat.find (hex i)
  have hle : ∀ i, ((D : ℝ≥0∞)⁻¹) ^ ℓ i ≤ p i := fun i => Nat.find_spec (hex i)
  have hmin : ∀ i, ∀ m < ℓ i, p i < ((D : ℝ≥0∞)⁻¹) ^ m := fun i m hm =>
    not_le.mp (Nat.find_min (hex i) hm)
  obtain ⟨c, hc, hpf, hlen⟩ :=
    exists_isPrefixFree_length_eq (α := α) ℓ ((ENNReal.tsum_le_tsum hle).trans hp.le)
  -- the strict termwise bound
  have hterm : ∀ i, ENNReal.ofReal (Real.log D) * (p i * (c i).length) <
      ENNReal.ofReal (negMulLog (p i).toReal) + ENNReal.ofReal (Real.log D) * p i := by
    intro i
    set x := (p i).toReal with hxdef
    have hx : 0 < x := ENNReal.toReal_pos (hp0 i) (hpt i)
    have hx1 : x ≤ 1 := by
      have : p i ≤ 1 := hp ▸ ENNReal.le_tsum i
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have hreal : x * ((c i).length * Real.log D) < negMulLog x + x * Real.log D := by
      rw [hlen i]
      rcases Nat.eq_zero_or_eq_succ_pred (ℓ i) with h0 | hs
      · rw [h0]
        have := negMulLog_nonneg hx.le hx1
        simp only [Nat.cast_zero, zero_mul, mul_zero]
        nlinarith
      · set m := (ℓ i).pred
        have hm := hmin i m (by omega)
        rw [hinv, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_toReal (hpt i),
          ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hm
        have hlog : Real.log x < -(m * Real.log D) := by
          have := Real.log_lt_log hx hm
          rwa [Real.log_pow, Real.log_inv, mul_neg] at this
        rw [hs, Nat.cast_succ, negMulLog]
        nlinarith
    have hl : ENNReal.ofReal (Real.log D) * (p i * (c i).length) =
        ENNReal.ofReal (x * ((c i).length * Real.log D)) := by
      rw [ENNReal.ofReal_mul hx.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (hpt i), ENNReal.ofReal_natCast]
      ring
    have hr : ENNReal.ofReal (negMulLog x) + ENNReal.ofReal (Real.log D) * p i =
        ENNReal.ofReal (negMulLog x + x * Real.log D) := by
      rw [ENNReal.ofReal_add (negMulLog_nonneg hx.le hx1) (by positivity),
        ENNReal.ofReal_mul hx.le, ENNReal.ofReal_toReal (hpt i), mul_comm]
    rw [hl, hr, ENNReal.ofReal_lt_ofReal_iff (by nlinarith [negMulLog_nonneg hx.le hx1])]
    exact hreal
  have hsum : ∑' i, (ENNReal.ofReal (negMulLog (p i).toReal) +
      ENNReal.ofReal (Real.log D) * p i) =
      ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) + ENNReal.ofReal (Real.log D) := by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hp, mul_one]
  refine ⟨c, hc, hpf, fun i => ⟨hlen i ▸ hle i, hlen i ▸ hmin i⟩, ?_, fun hH => ?_⟩
  · rw [← ENNReal.tsum_mul_left, ← hsum]
    exact ENNReal.tsum_le_tsum fun i => (hterm i).le
  · have hne : Nonempty ι := by
      by_contra h'
      rw [not_nonempty_iff] at h'
      simp at hp
    obtain ⟨i⟩ := hne
    rw [← ENNReal.tsum_mul_left, ← hsum]
    have htop : ∑' i, (ENNReal.ofReal (negMulLog (p i).toReal) +
        ENNReal.ofReal (Real.log D) * p i) ≠ ⊤ := by
      rw [hsum]
      exact ENNReal.add_ne_top.mpr ⟨hH, ENNReal.ofReal_ne_top⟩
    exact ENNReal.tsum_lt_tsum (i := i)
      (ne_top_of_le_ne_top htop (ENNReal.tsum_le_tsum fun i => (hterm i).le))
      (fun i => (hterm i).le) (hterm i)

end SourceCoding

end InformationTheory
