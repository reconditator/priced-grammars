/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.FaddeevCharacterization
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The uniform values of a Faddeev index: completely additive, with increments tending to zero

An *index* of finite probability vectors is a family `ψ n : (Fin n → ℝ) → ℝ`. Faddeev's list asks
it to be symmetric at probability vectors, to obey the pairwise recursion (merging the last two
outcomes, of positive merged mass, costs the merged vector's index plus the merged mass times a
two-outcome index), and to be continuous at two outcomes. This file proves, from that list alone
and with no calibration at any arity, the two properties of the uniform values
`uniformValue ψ n = ψ n (1/n, …, 1/n)` on which the classical argument rests: they are completely
additive, and their increments tend to zero. These are the hypotheses of a lemma of Erdős on
additive functions, which is not proved here.

## Main definitions

* `Faddeev.uniformValue` — the index at the uniform law on `n` outcomes.

## Main results

* `Faddeev.one_eq_zero` — from the recursion alone, the one-outcome law scores zero.
* `Faddeev.two_one_zero_eq_zero` — from the recursion and symmetry at probability vectors, the
  two-outcome law `(1, 0)` scores zero.
* `Faddeev.uniformValue_mul` — **complete additivity**: for `0 < m` and `0 < n`,
  `uniformValue ψ (m * n) = uniformValue ψ m + uniformValue ψ n` (symmetry and recursion only).
* `Faddeev.uniformValue_succ` — the one-step identity
  `uniformValue ψ (n + 1) = ψ 2 (n / (n + 1), 1 / (n + 1)) + n / (n + 1) · uniformValue ψ n`, at
  every `n` (symmetry and recursion only).
* `Faddeev.tendsto_pair_natCast_div` — the two-outcome index at `(n / (n + 1), 1 / (n + 1))`
  tends to zero (continuity at two outcomes used here).
* `Faddeev.tendsto_uniformValue_succ_sub` — **slow variation**:
  `uniformValue ψ (n + 1) − uniformValue ψ n → 0` (symmetry, recursion, continuity at two
  outcomes).
* `Faddeev.comp_simplexRetraction_perm`, `Faddeev.comp_simplexRetraction_group` — the index read
  through `Faddeev.simplexRetraction` is symmetric on all of `Fin n → ℝ` and keeps the recursion;
  `Faddeev.simplexRetraction_uniform` — the retraction fixes the uniform law;
  `Faddeev.pair_comm` — symmetry at two outcomes.

## Modeling decisions

* **The hypotheses are Faddeev's, read at probability vectors.** Symmetry (`hsym`) is asked only at
  probability vectors, the recursion (`hgroup`) only at probability vectors whose merged pair has
  positive mass, and continuity (`hcont`) only of `ψ 2`, on the two-outcome simplex. Each theorem
  carries exactly the ones it uses, in the same binder form.
* **No calibration.** Neither `ψ 2 (½, ½) = log 2` nor any value at a uniform law is assumed; the
  one-outcome value `ψ 1 (1) = 0`, which the block lemmas of
  `PricedGrammars.Classical.InformationTheory.FaddeevCharacterization` need, is derived
  (`one_eq_zero`).
* **Hypotheses everywhere through the retraction.** The block lemma
  `Faddeev.uniformGrouping_of_faddeev` asks for symmetry on all of `Fin n → ℝ`, and
  `Faddeev.blockGrouping_of_faddeev` for the recursion in its own form. Both are applied to the
  index read through `Faddeev.simplexRetraction`, which is symmetric everywhere, obeys the
  recursion, and agrees with the given index at every probability vector, so every conclusion
  is about the given index.
* `uniformValue ψ 0` is the index at the empty vector; no statement constrains it, and the
  slow-variation statement holds whatever it is.

## Scope

The file stops at the two properties of the uniform values; it does not prove that they are a
multiple of the logarithm (that is Erdős's lemma), nor that the index is the entropy. Additivity
is stated for positive `m` and `n` only. Only the two limit theorems take `hcont`, the continuity
of `ψ 2` on the two-outcome simplex. Nothing here says anything about the index off the
probability vectors.

## References

* D. K. Faddeev, *On the concept of entropy of a finite probabilistic scheme*, Uspekhi Mat. Nauk
  11 (1956), no. 1, 227–231 (the theorem with calibration at two outcomes).
* P. Erdős, *On the distribution function of additive functions*, Ann. of Math. 47 (1946), 1–20.

## Tags

entropy, Faddeev, grouping axiom, uniform law, additive function, slow variation
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Faddeev

noncomputable section

/-- The value of an index `ψ` at the uniform law on `n` outcomes; at `n = 0` it is the index at the
empty vector. -/
def uniformValue (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ) (n : ℕ) : ℝ :=
  ψ n (fun _ => ((n : ℝ))⁻¹)

variable {ψ : (n : ℕ) → (Fin n → ℝ) → ℝ}

/-- **The one-outcome law scores zero.** The pairwise recursion at the vector `(1, 0)` reads
`ψ 2 (1, 0) = ψ 1 (1) + ψ 2 (1, 0)`. -/
theorem one_eq_zero
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)]) :
    ψ 1 (fun _ => (1 : ℝ)) = 0 := by
  have h := hgroup 0 Fin.elim0 1 0 (fun i => i.elim0) zero_le_one le_rfl (by norm_num)
    (by simp)
  have e1 : (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) 1) 0 : Fin 2 → ℝ) = ![1, 0] := by
    funext i; fin_cases i <;> rfl
  have e2 : (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) (1 + 0) : Fin 1 → ℝ) = fun _ => 1 := by
    funext i
    fin_cases i; simp [Fin.snoc]
  rw [e1, e2] at h
  norm_num at h
  linarith

/-- **The two-outcome law `(1, 0)` scores zero**, from the recursion and symmetry at
probability vectors alone: merging `(½, ½, 0)` and `(0, ½, ½)`, which differ by a rotation,
gives `½ · ψ 2 (1, 0) = ψ 2 (1, 0)`. -/
theorem two_one_zero_eq_zero
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)]) :
    ψ 2 ![1, 0] = 0 := by
  have hA := hgroup 1 ![1 / 2] (1 / 2) 0 (fun i => by fin_cases i; norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num)
  have hB := hgroup 1 ![0] (1 / 2) (1 / 2) (fun i => by fin_cases i; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have e3 : ψ 3 (Fin.snoc (Fin.snoc ![(0 : ℝ)] (1 / 2)) (1 / 2))
      = ψ 3 (Fin.snoc (Fin.snoc ![(1 / 2 : ℝ)] (1 / 2)) 0) := by
    have hv : (Fin.snoc (Fin.snoc ![(1 / 2 : ℝ)] (1 / 2)) 0 : Fin 3 → ℝ)
        = (Fin.snoc (Fin.snoc ![(0 : ℝ)] (1 / 2)) (1 / 2) : Fin 3 → ℝ) ∘ finRotate 3 := by
      funext i; fin_cases i <;> rfl
    rw [hv, hsym 3 (finRotate 3) _ (fun i => by fin_cases i <;> simp [Fin.snoc])
      (by simp [Fin.sum_univ_succ, Fin.snoc])]
  have e2 : ψ 2 ![0, 1] = ψ 2 ![1, 0] := by
    have hv : (![1, 0] : Fin 2 → ℝ) = ![0, 1] ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> simp
    rw [hv, hsym 2 (Equiv.swap 0 1) _ (fun i => by fin_cases i <;> simp) (by simp)]
  have s1 : (Fin.snoc ![(1 / 2 : ℝ)] (1 / 2 + 0) : Fin 2 → ℝ) = ![1 / 2, 1 / 2] := by
    funext i; fin_cases i <;> simp [Fin.snoc]
  have s2 : (Fin.snoc ![(0 : ℝ)] (1 / 2 + 1 / 2) : Fin 2 → ℝ) = ![0, 1] := by
    funext i; fin_cases i <;> simp [Fin.snoc]; norm_num
  rw [s1] at hA
  rw [s2, e3, e2] at hB
  norm_num at hA hB
  linarith

/-! ### The index read through the retraction onto the simplex -/

/-- **Read through the retraction, an index symmetric at probability vectors is symmetric
everywhere.** -/
theorem comp_simplexRetraction_perm
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (q : Fin n → ℝ) :
    ψ n (simplexRetraction (q ∘ σ)) = ψ n (simplexRetraction q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact congrArg _ (Subsingleton.elim _ _)
  · obtain ⟨h0, h1⟩ := simplexRetraction_mem hn q
    rw [simplexRetraction_comp_perm]
    exact hsym n σ _ h0 h1

/-- **Read through the retraction, an index keeps the pairwise recursion** at probability
vectors whose merged pair has positive mass. -/
theorem comp_simplexRetraction_group
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (n : ℕ) (r : Fin n → ℝ) (x y : ℝ) (hr : ∀ i, 0 ≤ r i) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x + y) (hs : (∑ i, r i) + (x + y) = 1) :
    ψ (n + 2) (simplexRetraction (Fin.snoc (Fin.snoc r x) y))
      = ψ (n + 1) (simplexRetraction (Fin.snoc r (x + y)))
        + (x + y) * ψ 2 (simplexRetraction ![x / (x + y), y / (x + y)]) := by
  rw [simplexRetraction_of_mem, simplexRetraction_of_mem, simplexRetraction_of_mem]
  · exact hgroup n r x y hr hx hy hxy hs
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

/-- The uniform law of positive arity is a probability vector, so the retraction fixes it. -/
theorem simplexRetraction_uniform {n : ℕ} (hn : 0 < n) :
    simplexRetraction (fun _ : Fin n => ((n : ℝ))⁻¹) = fun _ => ((n : ℝ))⁻¹ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact simplexRetraction_of_mem (fun _ => inv_nonneg.mpr hn'.le) (by simp [hn'.ne'])

/-! ### Additivity -/

/-- **The uniform values are completely additive**: splitting the uniform law on `m * n` outcomes
into `m` blocks of `n` gives `ψ (m n) (uniform) = ψ m (uniform) + ψ n (uniform)`. Here the index is
symmetric at probability vectors and obeys the pairwise recursion, and `m` and `n` are positive. -/
theorem uniformValue_mul
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    uniformValue ψ (m * n) = uniformValue ψ m + uniformValue ψ n := by
  set χ : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n q => ψ n (simplexRetraction q) with hχ
  have hone : χ 1 (fun _ => (1 : ℝ)) = 0 := by
    have h := simplexRetraction_uniform (n := 1) one_pos
    simp only [Nat.cast_one, inv_one] at h
    simp only [hχ, h]
    exact one_eq_zero hgroup
  have h := uniformGrouping_of_faddeev (ψ := χ) (comp_simplexRetraction_perm hsym) hone
    (comp_simplexRetraction_group hgroup) m (m * n) (fun _ => n) (fun _ => hn) (by simp)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hblock : (fun _ : Fin m => (n : ℝ) / ((m * n : ℕ) : ℝ)) = fun _ => ((m : ℝ))⁻¹ := by
    funext i
    push_cast
    field_simp
  simp only [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [hχ, simplexRetraction_uniform hm, simplexRetraction_uniform hn,
    simplexRetraction_uniform (Nat.mul_pos hm hn)] at h
  rw [uniformValue, uniformValue, uniformValue, h]
  push_cast
  field_simp

/-! ### The one-step identity -/

/-- Symmetry at two outcomes: a two-outcome probability vector and its reversal score alike. -/
theorem pair_comm
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : ψ 2 ![a, b] = ψ 2 ![b, a] := by
  have hv : (![a, b] : Fin 2 → ℝ) = ![b, a] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> simp
  rw [hv, hsym 2 (Equiv.swap 0 1) _ (fun i => by fin_cases i <;> simp [ha, hb])
    (by simp [Fin.sum_univ_two]; linarith)]

/-- **The one-step identity.** Merging `n` of the `n + 1` outcomes of the uniform law into one
block: `ψ (n + 1) (uniform) = ψ 2 (n / (n + 1), 1 / (n + 1)) + n / (n + 1) · ψ n (uniform)`. Here
the index is symmetric at probability vectors and obeys the pairwise recursion. -/
theorem uniformValue_succ
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (n : ℕ) :
    uniformValue ψ (n + 1)
      = ψ 2 ![(n : ℝ) / (n + 1), 1 / (n + 1)] + ((n : ℝ) / (n + 1)) * uniformValue ψ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := one_eq_zero hgroup
    have h2 := two_one_zero_eq_zero hsym hgroup
    rw [pair_comm hsym (by norm_num) (by norm_num) (by norm_num)] at h2
    simp only [uniformValue, Nat.cast_zero, zero_add, Nat.cast_one, inv_one, div_one,
      zero_mul, add_zero]
    rw [h1, h2]
  set χ : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n q => ψ n (simplexRetraction q) with hχ
  have hone : χ 1 (fun _ => (1 : ℝ)) = 0 := by
    have h := simplexRetraction_uniform (n := 1) one_pos
    simp only [Nat.cast_one, inv_one] at h
    simp only [hχ, h]
    exact one_eq_zero hgroup
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := ((n : ℝ) + 1)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hsumb : ∑ _i : Fin n, c = n * c := by simp
  have h := blockGrouping_of_faddeev (ψ := χ) hone (comp_simplexRetraction_group hgroup)
    (m := n) (n := 1) hn (fun _ => c) (fun _ => hcpos.le) (fun _ => c) (fun _ => hcpos)
    (by rw [hsumb]; simp [hc]; field_simp; ring)
  have happ : (Fin.append (fun _ : Fin 1 => c) (fun _ : Fin n => c)) = fun _ => c := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have hsnoc : (Fin.snoc (fun _ : Fin 1 => c) (∑ _i : Fin n, c) : Fin 2 → ℝ)
      = ![c, n * c] := by
    funext i; fin_cases i <;> simp [Fin.snoc]
  have hdiv : (fun _ : Fin n => c / ∑ _i : Fin n, c) = fun _ => ((n : ℝ))⁻¹ := by
    funext i
    rw [hsumb]
    field_simp
  rw [happ, hsnoc, hdiv, hsumb] at h
  have hl : χ (1 + n) (fun _ => c) = uniformValue ψ (n + 1) := by
    rw [uniformValue, show ((n + 1 : ℕ) : ℝ)⁻¹ = c by push_cast; rfl]
    have := simplexRetraction_uniform (n := n + 1) (Nat.succ_pos n)
    rw [show ((n + 1 : ℕ) : ℝ)⁻¹ = c by push_cast; rfl] at this
    rw [← this]
    exact eq_of_symm_of_equiv (comp_simplexRetraction_perm hsym) _ _
      (finCongr (Nat.add_comm 1 n)) fun _ => rfl
  have hr1 : χ (1 + 1) ![c, n * c] = ψ 2 ![(n : ℝ) / (n + 1), 1 / (n + 1)] := by
    have hmem : (∀ i, 0 ≤ (![c, n * c] : Fin 2 → ℝ) i) ∧ ∑ i, (![c, n * c] : Fin 2 → ℝ) i = 1 := by
      refine ⟨fun i => by fin_cases i <;> simp [hcpos.le, mul_nonneg hn'.le hcpos.le], ?_⟩
      simp [Fin.sum_univ_two, hc]
      field_simp
      ring
    simp only [hχ, simplexRetraction_of_mem hmem.1 hmem.2]
    change ψ 2 ![c, n * c] = _
    rw [pair_comm hsym hcpos.le (by positivity) (by simpa [Fin.sum_univ_two] using hmem.2)]
    congr 1
    funext i; fin_cases i <;> simp [hc, div_eq_mul_inv]
  have hr2 : χ n (fun _ => ((n : ℝ))⁻¹) = uniformValue ψ n := by
    simp only [hχ, simplexRetraction_uniform hn, uniformValue]
  rw [hl, hr1, hr2] at h
  rw [h, hc, div_eq_mul_inv]

/-! ### Slow variation -/

/-- **The two-outcome index tends to zero along `(n / (n + 1), 1 / (n + 1))`**, by continuity at
`(1, 0)`, where it vanishes (`two_one_zero_eq_zero`). Here the index is symmetric at probability
vectors, obeys the pairwise recursion and is continuous on the two-outcome simplex. -/
theorem tendsto_pair_natCast_div
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ContinuousOn (ψ 2) {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)]) :
    Tendsto (fun n : ℕ => ψ 2 ![(n : ℝ) / (n + 1), 1 / (n + 1)]) atTop (𝓝 0) := by
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈ {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} :=
    ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
  have hv : Tendsto (fun n : ℕ => (![(n : ℝ) / (n + 1), 1 / (n + 1)] : Fin 2 → ℝ)) atTop
      (𝓝[{p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}] ![1, 0]) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i => ?_,
      Eventually.of_forall fun n => ⟨fun i => ?_, ?_⟩⟩
    · fin_cases i
      · simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> positivity
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp
  have h := (hcont _ hmem).tendsto.comp hv
  rwa [two_one_zero_eq_zero hsym hgroup] at h

/-- **The uniform values vary slowly**: `ψ (n + 1) (uniform) − ψ n (uniform) → 0`. By the one-step
identity the increment is the two-outcome index at `(n / (n + 1), 1 / (n + 1))`, which tends to
zero, minus `ψ n (uniform) / (n + 1)`, which a Cesàro bound sends to zero. Here the index is
symmetric at probability vectors, obeys the pairwise recursion and is continuous on the two-outcome
simplex. -/
theorem tendsto_uniformValue_succ_sub
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ContinuousOn (ψ 2) {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)]) :
    Tendsto (fun n : ℕ => uniformValue ψ (n + 1) - uniformValue ψ n) atTop (𝓝 0) := by
  set d : ℕ → ℝ := fun n => ψ 2 ![(n : ℝ) / (n + 1), 1 / (n + 1)] with hd_def
  set u : ℕ → ℝ := uniformValue ψ with hu_def
  have hd : Tendsto d atTop (𝓝 0) := tendsto_pair_natCast_div hsym hcont hgroup
  have hstep : ∀ n : ℕ, u (n + 1) = d n + ((n : ℝ) / (n + 1)) * u n :=
    uniformValue_succ hsym hgroup
  have hbound : ∀ n : ℕ, |u (n + 1)| ≤ ∑ k ∈ Finset.range (n + 1), |d k| := by
    intro n
    induction n with
    | zero => simp [hstep 0]
    | succ n ih =>
      have ht0 : 0 ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) := by positivity
      have ht1 : ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      rw [hstep (n + 1), Finset.sum_range_succ]
      calc |d (n + 1) + ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * u (n + 1)|
          ≤ |d (n + 1)| + |((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * u (n + 1)| :=
            abs_add_le _ _
        _ ≤ |d (n + 1)| + |u (n + 1)| := by
            rw [abs_mul, abs_of_nonneg ht0]
            gcongr
            exact mul_le_of_le_one_left (abs_nonneg _) ht1
        _ ≤ (∑ k ∈ Finset.range (n + 1), |d k|) + |d (n + 1)| := by linarith
  have hces : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |d k|)
      atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr (hd.abs.cesaro)
    simpa using h
  have hq : Tendsto (fun n : ℕ => u (n + 1) / ((n + 1 : ℕ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hces
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ) + 1),
      inv_mul_eq_div]
    calc |u (n + 1)| / ((n + 1 : ℕ) + 1) ≤ |u (n + 1)| / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hpos (by linarith)
      _ ≤ (∑ k ∈ Finset.range (n + 1), |d k|) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hbound n) hpos.le
  have hd1 : Tendsto (fun n : ℕ => d (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hd
  have hmain : Tendsto (fun n : ℕ => u (n + 1 + 1) - u (n + 1)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => u (n + 1 + 1) - u (n + 1))
        = fun n : ℕ => d (n + 1) - u (n + 1) / ((n + 1 : ℕ) + 1) := by
      funext n
      rw [hstep (n + 1)]
      field_simp
      ring
    rw [heq]
    simpa using hd1.sub hq
  exact (tendsto_add_atTop_iff_nat 1).mp hmain

end

end Faddeev
