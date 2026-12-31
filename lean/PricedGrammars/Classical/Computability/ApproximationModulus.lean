/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
import Mathlib.Data.ENNReal.Inv

/-!
# A modulus for a computable family of approximations from below

Let `s i n` be a computable double family of fraction codes whose values lie below `x i` and
reach it in the supremum over `n`. A **modulus** for `s` is a function `N` with
`x i ≤ s i (N i k) + 2⁻¹ ^ k` at every index `i` and every precision `k`. A computable modulus
makes `x` computable; conversely, where `x` is finite and upper semicomputable, an unbounded
search over the pairs of an upper approximation and an approximation from below finds a
computable modulus. So, for a family with finite values, `x` is computable exactly when its
given approximations from below have a computable modulus.

## Main results

* `ENNReal.IsUpperSemicomputable.exists_modulus_of_le_iSup` — a finite upper semicomputable
  family that lies below the supremum of a computable double family of codes has a computable
  modulus for that family.
* `ENNReal.isComputable_of_modulus` — a computable family of codes below `x`, with a computable
  modulus, makes `x` computable. No finiteness is assumed.
* `ENNReal.isComputable_iff_exists_modulus_of_iSup` — for a finite family that is the supremum
  of a computable double family of codes, computable is the same as: that family has a
  computable modulus.

## Modeling decisions

* The approximations are fraction codes read through `ENNReal.ofFracCode`, as in
  `PricedGrammars.Classical.Computability.Semicomputable`; they are not asked to be monotone in
  `n`. The modulus is read at the precision `2⁻¹ ^ k`.
* The family `s` is fixed in advance: the modulus is a modulus for that family, not for some
  family of approximations chosen afterwards (which is the content of
  `ENNReal.isComputable_iff_exists_fracCode_modulus`).

## Scope

* The direction from computability to a modulus assumes finite values at every index; a family
  taking the value `∞` is not treated in that direction.
* The modulus found by the search is not claimed to be least or monotone in `k`.

## Tags

computable real, modulus of convergence, upper semicomputable, unbounded search
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open FracCode

namespace ENNReal

variable {ι : Type*} [Primcodable ι] {x : ι → ℝ≥0∞} {s : ι → ℕ → FracCode}

/-- **A computable modulus by unbounded search**: if `x` is finite and upper semicomputable and
lies below the supremum of a computable double family of codes `s`, a computable `N` brings
`s i (N i k)` within `2⁻¹ ^ k` of `x i` from below, at every index and precision. -/
theorem IsUpperSemicomputable.exists_modulus_of_le_iSup (hx : IsUpperSemicomputable x)
    (hfin : ∀ i, x i ≠ ⊤) (hs : Computable₂ s) (hle : ∀ i, x i ≤ ⨆ n, ofFracCode (s i n)) :
    ∃ N : ι → ℕ → ℕ, Computable₂ N ∧ ∀ i k, x i ≤ ofFracCode (s i (N i k)) + 2⁻¹ ^ k := by
  obtain ⟨hi, hhi, hxhi⟩ := hx
  have hhalf : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) + 2⁻¹ ^ (k + 1) = 2⁻¹ ^ k := fun k ↦ by
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hpow : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (by simp)
  have hP : ∀ p : ι × ℕ, ∃ n : ℕ, ble (FracCode.sub (hi p.1 n.unpair.1) (s p.1 n.unpair.2))
      (pow (some (1, 1)) p.2) = true := by
    rintro ⟨i, k⟩
    obtain ⟨n₁, hn₁⟩ : ∃ n, ofFracCode (hi i n) < x i + 2⁻¹ ^ (k + 1) :=
      iInf_lt_iff.1 (hxhi i ▸ ENNReal.lt_add_right (hfin i) (hpow _))
    obtain ⟨n₂, hn₂⟩ : ∃ n, x i ≤ ofFracCode (s i n) + 2⁻¹ ^ (k + 1) := by
      obtain h0 | h0 := eq_or_ne (x i) 0
      · exact ⟨0, h0 ▸ zero_le⟩
      · have hlt := ENNReal.sub_lt_self (hfin i) h0 (hpow (k + 1))
        obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hlt.trans_le (hle i))
        exact ⟨n, tsub_le_iff_right.1 hn.le⟩
    refine ⟨Nat.pair n₁ n₂, ?_⟩
    rw [Nat.unpair_pair, ble_iff, ofFracCode_sub, ofFracCode_pow_half, tsub_le_iff_left]
    calc ofFracCode (hi i n₁) ≤ x i + 2⁻¹ ^ (k + 1) := hn₁.le
      _ ≤ ofFracCode (s i n₂) + 2⁻¹ ^ (k + 1) + 2⁻¹ ^ (k + 1) := by gcongr
      _ = ofFracCode (s i n₂) + 2⁻¹ ^ k := by rw [add_assoc, hhalf]
  have hfind : Computable fun p : ι × ℕ ↦ Nat.find (hP p) := by
    refine Computable.find (Computable.computablePred (Computable.of_eq ?_ fun r ↦
      Bool.decide_eq_true.symm)) hP
    exact primrec₂_ble.to_comp.comp
      (primrec₂_sub.to_comp.comp
        (hhi.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
        (hs.comp (Computable.fst.comp Computable.fst)
          (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
      (primrec₂_pow.to_comp.comp (Computable.const (some (1, 1)))
        (Computable.snd.comp Computable.fst))
  refine ⟨fun i k ↦ (Nat.find (hP (i, k))).unpair.2,
    (Computable.snd.comp (Computable.unpair.comp hfind)).to₂, fun i k ↦ ?_⟩
  have hn := Nat.find_spec (hP (i, k))
  dsimp only at hn ⊢
  generalize Nat.find (hP (i, k)) = n at hn ⊢
  rw [ble_iff, ofFracCode_sub, ofFracCode_pow_half, tsub_le_iff_left] at hn
  exact (hxhi i ▸ iInf_le _ _ : x i ≤ ofFracCode (hi i n.unpair.1)).trans hn

/-- **A computable modulus makes the family computable**: if a computable double family of codes
lies below `x` and a computable `N` brings `s i (N i k)` within `2⁻¹ ^ k` of `x i`, then `x` is
computable. -/
theorem isComputable_of_modulus (hs : Computable₂ s) (hle : ∀ i n, ofFracCode (s i n) ≤ x i)
    {N : ι → ℕ → ℕ} (hN : Computable₂ N)
    (hmod : ∀ i k, x i ≤ ofFracCode (s i (N i k)) + 2⁻¹ ^ k) : IsComputable x := by
  refine ⟨⟨s, hs, fun i ↦ le_antisymm (le_of_forall_le_add_inv_two_pow fun k ↦
      (hmod i k).trans (add_le_add_left (le_iSup (fun n ↦ ofFracCode (s i n)) _) _))
      (iSup_le (hle i))⟩,
    ⟨fun i k ↦ FracCode.add (s i (N i k)) (pow (some (1, 1)) k), ?_, fun i ↦ ?_⟩⟩
  · exact primrec₂_add.to_comp.comp (hs.comp Computable.fst hN)
      (primrec₂_pow.to_comp.comp (Computable.const _) Computable.snd)
  · simp only [ofFracCode_add, ofFracCode_pow_half]
    refine le_antisymm (le_iInf (hmod i)) (le_of_forall_le_add_inv_two_pow fun k ↦ ?_)
    exact (iInf_le _ k).trans (add_le_add_left (hle i _) _)

/-- **Computable exactly when the approximations have a computable modulus**: for a family `x` with
finite values that is the supremum of a computable double family `s` of codes, the family is
computable exactly when a computable `N` brings `s i (N i k)` within `2⁻¹ ^ k` of `x i`. -/
theorem isComputable_iff_exists_modulus_of_iSup (hs : Computable₂ s)
    (hx : ∀ i, x i = ⨆ n, ofFracCode (s i n)) (hfin : ∀ i, x i ≠ ⊤) :
    IsComputable x ↔
      ∃ N : ι → ℕ → ℕ, Computable₂ N ∧ ∀ i k, x i ≤ ofFracCode (s i (N i k)) + 2⁻¹ ^ k := by
  refine ⟨fun h ↦ h.2.exists_modulus_of_le_iSup hfin hs fun i ↦ (hx i).le, ?_⟩
  rintro ⟨N, hN, hmod⟩
  exact isComputable_of_modulus hs (fun i n ↦ (hx i).symm ▸ le_iSup (fun n ↦ ofFracCode (s i n)) n)
    hN hmod

end ENNReal
