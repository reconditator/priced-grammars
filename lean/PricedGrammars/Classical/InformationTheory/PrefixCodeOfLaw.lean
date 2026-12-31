/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.CountableKraft

/-!
# A prefix code within two letters of the entropy, for every law

Shannon's code (`InformationTheory.exists_shannonCode`) codes a law on a countable set with no zero
entry at mean length below `H/ln D + 1` (when the entropy `H` is finite). A law with zero entries
still has a prefix code of every point within two letters of its entropy: code the points of
positive mass by Shannon's code with one more letter, and the points of mass zero by words of
lengths `n + 2` along an injection into the natural numbers. The two halves have Kraft sums at most
`1/2` each.

## Main results

* `InformationTheory.exists_isPrefixFree_tsum_mul_length_le` — over an alphabet of `D ≥ 2` letters,
  every law `p` on a countable set (zero entries allowed) has an injective prefix code with
  `ln D · Σ_i p_i|c(i)| ≤ H(p) + 2 ln D`, in `[0, ∞]`.

## Modeling decisions

* Laws are `ℝ≥0∞`-valued with total one; the entropy is `Σ_i negMulLog(p_i)` read in `[0, ∞]`,
  as in `InformationTheory.exists_shannonCode`.

## Scope

* The constant `2 ln D` is not claimed to be optimal; the bound is used only to read finiteness of
  mean code lengths off finiteness of entropy. Strictness and the Shannon lengths of the support are
  not stated here (they are `InformationTheory.exists_shannonCode`'s at a law with no zero entry).

## Tags

prefix code, Kraft inequality, Shannon code, entropy, countable alphabet
-/

@[expose] public section

noncomputable section

open Real
open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **A prefix code within two letters of the entropy, for every law.** Over an alphabet of at
least two letters, every law `p` on a countable set — zero entries allowed — has an injective
prefix code with `ln D · Σ_i p_i |c(i)| ≤ H(p) + 2 ln D`. -/
theorem exists_isPrefixFree_tsum_mul_length_le (hα : 1 < Fintype.card α) {ι : Type*}
    [Countable ι] (p : ι → ℝ≥0∞) (hp : ∑' i, p i = 1) :
    ∃ c : ι → List α, Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      ENNReal.ofReal (Real.log (Fintype.card α)) * ∑' i, p i * (c i).length ≤
        ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) +
          2 * ENNReal.ofReal (Real.log (Fintype.card α)) := by
  classical
  set P : Set ι := {i | p i ≠ 0} with hPdef
  have hsupp : ∀ f : ι → ℝ≥0∞, (∀ i, p i = 0 → f i = 0) →
      Function.support f ⊆ Set.range ((↑) : P → ι) := fun f hf i hi =>
    ⟨⟨i, fun h => hi (hf i h)⟩, rfl⟩
  have hP : ∑' x : P, p x = 1 := by
    rw [Function.Injective.tsum_eq Subtype.val_injective (hsupp p fun _ h => h)]
    exact hp
  obtain ⟨c₁, -, -, hc₁, hmean, -⟩ :=
    exists_shannonCode hα (fun x : P => p x) hP (fun x => x.2)
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat ι
  let ℓ : ι → ℕ := fun i => if h : p i ≠ 0 then (c₁ ⟨i, h⟩).length + 1 else n i + 2
  have hD : ((Fintype.card α : ℝ≥0∞))⁻¹ ≤ 2⁻¹ :=
    ENNReal.inv_le_inv.2 (by exact_mod_cast hα)
  have hterm : ∀ i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ ℓ i ≤ 2⁻¹ * p i + 2⁻¹ ^ (n i + 2) := by
    intro i
    by_cases h : p i ≠ 0
    · simp only [ℓ, dif_pos h]
      rw [pow_succ, mul_comm]
      exact le_add_right (mul_le_mul' hD (hc₁ ⟨i, h⟩).1)
    · simp only [ℓ, dif_neg h]
      exact le_add_left (pow_le_pow_left₀ zero_le hD _)
  have hkraft : ∑' i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ ℓ i ≤ 1 := by
    calc ∑' i, ((Fintype.card α : ℝ≥0∞)⁻¹) ^ ℓ i
        ≤ ∑' i, (2⁻¹ * p i + 2⁻¹ ^ (n i + 2)) := ENNReal.tsum_le_tsum hterm
      _ = 2⁻¹ * 1 + ∑' i, (2⁻¹ : ℝ≥0∞) ^ (n i + 2) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hp]
      _ ≤ 2⁻¹ * 1 + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) := by
          gcongr
          exact ENNReal.tsum_comp_le_tsum_of_injective hn fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 2)
      _ = 1 := by
          simp_rw [pow_add]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
            mul_one, pow_two, ← mul_assoc,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
            ENNReal.inv_two_add_inv_two]
  obtain ⟨c, hc, hpf, hlen⟩ := exists_isPrefixFree_length_eq (α := α) ℓ hkraft
  refine ⟨c, hc, hpf, ?_⟩
  have hm : ∑' i, p i * (c i).length = ∑' x : P, p x * (c₁ x).length + 1 := by
    rw [← Function.Injective.tsum_eq Subtype.val_injective
      (hsupp (fun i => p i * (c i).length) fun i h => by simp [h])]
    have : ∀ x : P, p x * ((c x).length : ℝ≥0∞) = p x * (c₁ x).length + p x := by
      intro x
      rw [hlen, show ℓ x = (c₁ x).length + 1 from dif_pos x.2]
      push_cast
      rw [mul_add, mul_one]
    simp_rw [this]
    rw [ENNReal.tsum_add, hP]
  have hH : ∑' x : P, ENNReal.ofReal (negMulLog (p x).toReal) =
      ∑' i, ENNReal.ofReal (negMulLog (p i).toReal) :=
    Function.Injective.tsum_eq Subtype.val_injective
      (hsupp (fun i => ENNReal.ofReal (negMulLog (p i).toReal)) fun i h => by simp [h])
  rw [hm, mul_add, mul_one, ← hH, two_mul, ← add_assoc]
  gcongr

end InformationTheory
