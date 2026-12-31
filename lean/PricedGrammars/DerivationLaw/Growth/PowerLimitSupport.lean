/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClassWalks
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses

/-!
# Which entries of the powers of a nonnegative matrix carry the leading order

Let `A` be a nonnegative matrix of radius at most one and `H ≥ 1` a common multiple of the periods
of its critical classes. At a rule `R` of critical height at most `j + 1` the entries
`(A ^ n) R S / (n + 1) ^ j` converge along each residue class `n ≡ r` modulo `H`, to
`powerLimit A H j r R S`. This module says which of these limits are positive: those for which some
walk from `R` to `S`, of a length in the residue class, meets `j + 1` critical classes.

## Main results

* `powerLimit_pos_iff` — `0 < powerLimit A H j r R S` exactly when some walk from `R` to `S` of
  length congruent to `r` modulo `H` meets `j + 1` critical classes.
* `sum_powerLimit_mul_pow` — the limit at the residue `r` times `A ^ k` is the limit at the
  residue `r + k`; at `k = H` the rows of the limit are fixed vectors of `A ^ H` from the left.

## Modeling decisions

* The residue is read off the system unrolled by depth modulo `H`, built on a system of mean matrix
  `A` (`ofMatrix`); a pair `(S, i)` is the rule `S` at the depth residue `i`.
* The walks are `HasClassWalk`; the class of the start is among the classes that count, and
  so is the class of the end.

## Scope

* Finitely many rules, radius at most one, rows of critical height at most `j + 1`.

## Tags

nonnegative matrix, powers, critical class, residue classes
-/

@[expose] public section

open Filter MonotonePolySystem Matrix
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- **The limits along consecutive residues**: on a row of critical height at most `j + 1`, the
limit of the powers at the residue `r`, times `A ^ k`, is the limit at the residue `r + k`. Here `A`
is nonnegative and `H ≥ 1` is a period of the powers of `A` (`HasPowerLimitsMod`). -/
theorem sum_powerLimit_mul_pow (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod A H)
    (j r k : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) (S : V) :
    ∑ T, powerLimit A H j r R T * (A ^ k) T S = powerLimit A H j (r + k) R S := by
  have h1 :
    Tendsto (fun m : ℕ => ∑ T, (A ^ (H * m + r)) R T / Real.powScale j (H * m + r) * (A ^ k) T S)
      atTop (𝓝 (∑ T, powerLimit A H j r R T * (A ^ k) T S)) :=
    tendsto_finsetSum _ fun T _ => (tendsto_powerLimit hA hOL j r hR T).mul_const _
  have h3 : Tendsto (fun m : ℕ => Real.powScale j (H * m + r) / Real.powScale j (H * m + r + k))
    atTop (𝓝 1) := by
    refine ((Real.tendsto_powScale_sub_div j k).comp
      ((tendsto_mul_add_const_atTop hH (r + k)))).congr fun m => ?_
    simp only [Function.comp, ← Nat.add_assoc, Nat.add_sub_cancel]
  have h4 := h1.mul h3
  rw [mul_one] at h4
  refine tendsto_nhds_unique h4 ((tendsto_powerLimit hA hOL j (r + k) hR S).congr fun m => ?_)
  rw [← Nat.add_assoc, pow_add A (H * m + r) k, Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hp := (Real.powScale_pos j (H * m + r)).ne'
  have hq := (Real.powScale_pos j (H * m + r + k)).ne'
  field_simp

/-- A positive limit entry has a positive entry of a power of a length in its residue class. Here
`A` is nonnegative and `H` is a period of the powers of `A` (`HasPowerLimitsMod`), and `R`, the row
of the entry, has critical height at most `j + 1`. -/
theorem exists_pow_pos_of_powerLimit_pos (hA : ∀ i j, 0 ≤ A i j) {H : ℕ}
    (hOL : HasPowerLimitsMod A H)
    {j r : ℕ} {R S : V} (hR : ruleHeight A R ≤ j + 1) (h : 0 < powerLimit A H j r R S) :
    ∃ m, 0 < (A ^ (H * m + r)) R S := by
  obtain ⟨m, hm⟩ := ((tendsto_powerLimit hA hOL j r hR S).eventually_const_lt h).exists
  exact ⟨m, by_contra fun hn => hm.not_ge
    (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Real.powScale_pos j _).le)⟩

/-- **The support when the length of a walk decides its residue**: if every walk from `R` to `S` has
a length `≡ r` modulo `H`, the limit entry at `r` is positive exactly when some walk from `R` to `S`
meets `j + 1` critical classes. Here `A` is nonnegative of spectral radius at most one, `H ≥ 1` is a
common multiple of the periods of its critical classes and `R` has critical height at most `j + 1`.
-/
theorem powerLimit_pos_iff_of_length_mod (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple A H) {j r : ℕ} {R S : V} (hR : ruleHeight A R ≤ j + 1)
    (hphase : ∀ n, 0 < (A ^ n) R S → n % H = r % H) :
    0 < powerLimit A H j r R S ↔ ∃ n, HasClassWalk A (j + 1) n R S := by
  have hne : Nonempty V := ⟨R⟩
  have hOL := hM.hasPowerLimitsMod hA hrad hH
  have hU := isReachConvex_between hA R S
  have hB : ∀ i j, 0 ≤ A.blockOn (between A R S) i j := Matrix.blockOn_nonneg hA _
  have hOLB : HasPowerLimitsMod (A.blockOn (between A R S)) H :=
    (hM.blockOn hA hU).hasPowerLimitsMod hB
    ((Matrix.spectralRadius_blockOn_le hA _).trans hrad) hH
  -- the limits of the part between `R` and `S`
  have key : (S = R ∨ A.Reachable R S) →
      ruleHeight (A.blockOn (between A R S)) R ≤ j + 1 ∧
        powerLimit (A.blockOn (between A R S)) H j r R S = powerLimit A H j r R S := fun hRS => by
    have hRB : ruleHeight (A.blockOn (between A R S)) R ≤ j + 1 := by
      obtain ⟨n, hn⟩ := (le_ruleHeight_between_iff hA hRS).1 le_rfl
      exact (hn.le_ruleHeight hA).trans hR
    refine ⟨hRB, tendsto_nhds_unique (tendsto_powerLimit hB hOLB j r hRB S) ?_⟩
    refine (tendsto_powerLimit hA hOL j r hR S).congr fun m => ?_
    rw [IsReachConvex.pow_blockOn_apply hA hU _ ⟨Or.inl rfl, hRS.imp_left Eq.symm⟩
      ⟨hRS, Or.inl rfl⟩]
  constructor
  · intro hpos
    obtain ⟨m, hm⟩ := exists_pow_pos_of_powerLimit_pos hA hOL hR hpos
    have hRS : S = R ∨ A.Reachable R S := by
      rcases Nat.eq_zero_or_pos (H * m + r) with h0 | h0
      · rw [h0, pow_zero, Matrix.one_apply] at hm
        by_cases e : R = S
        · exact Or.inl e.symm
        · rw [if_neg e] at hm; exact absurd hm (lt_irrefl 0)
      · exact Or.inr ⟨_, h0, hm⟩
    obtain ⟨hRB, he⟩ := key hRS
    refine (le_ruleHeight_between_iff hA hRS).1
      ((sum_powerLimit_pos_iff hB hOLB j r hRB).1 ((he ▸ hpos).trans_le ?_))
    exact Finset.single_le_sum (f := fun T => powerLimit (A.blockOn (between A R S)) H j r R T)
      (fun T _ => powerLimit_nonneg hB hOLB j r R T) (Finset.mem_univ S)
  · rintro ⟨n, hn⟩
    have hRS : S = R ∨ A.Reachable R S := by
      have hp := hn.pow_pos hA
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, pow_zero, Matrix.one_apply] at hp
        by_cases e : R = S
        · exact Or.inl e.symm
        · rw [if_neg e] at hp; exact absurd hp (lt_irrefl 0)
      · exact Or.inr ⟨_, h0, hp⟩
    obtain ⟨hRB, he⟩ := key hRS
    have hRU : R ∈ between A R S := ⟨Or.inl rfl, hRS.imp_left Eq.symm⟩
    have hSU : S ∈ between A R S := ⟨hRS, Or.inl rfl⟩
    have hsum := (sum_powerLimit_pos_iff hB hOLB j (r + H) hRB).2
      ((le_ruleHeight_between_iff hA hRS).2 ⟨n, hn⟩)
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    have hT' := lt_of_le_of_ne (powerLimit_nonneg hB hOLB j (r + H) R T) hT.symm
    -- the rule `T` lies between `R` and `S`
    obtain ⟨m, hm⟩ := exists_pow_pos_of_powerLimit_pos hB hOLB hRB hT'
    have hTU : T ∈ between A R S := (mem_and_mem_of_reachable_blockOn ⟨_, by omega, hm⟩).2
    obtain ⟨k, hk⟩ : ∃ k, 0 < (A.blockOn (between A R S) ^ k) T S := by
      rcases hTU.2 with h | ⟨k, -, hk⟩
      · exact ⟨0, by rw [h, pow_zero, Matrix.one_apply_eq]; exact one_pos⟩
      · exact ⟨k, by rwa [IsReachConvex.pow_blockOn_apply hA hU k hTU hSU]⟩
    have hstep : 0 < powerLimit (A.blockOn (between A R S)) H j (r + H + k) R S := by
      rw [← sum_powerLimit_mul_pow hB hH hOLB j (r + H) k hRB S]
      exact (mul_pos hT' hk).trans_le (Finset.single_le_sum
        (f := fun T => powerLimit (A.blockOn (between A R S)) H j (r + H) R T *
          (A.blockOn (between A R S) ^ k) T S)
        (fun T _ => mul_nonneg (powerLimit_nonneg hB hOLB j (r + H) R T)
          (Matrix.pow_apply_nonneg hB k T S)) (Finset.mem_univ T))
    obtain ⟨m', hm'⟩ := exists_pow_pos_of_powerLimit_pos hB hOLB hRB hstep
    rw [IsReachConvex.pow_blockOn_apply hA hU _ hRU hSU] at hm'
    have hmod := hphase _ hm'
    rw [Nat.mul_add_mod] at hmod
    rw [powerLimit_mod hB hOLB, hmod, ← powerLimit_mod hB hOLB, he] at hstep
    exact hstep

/-- **Which entries carry the leading order.** `A` is nonnegative of radius at most one, `H ≥ 1` a
common multiple of the periods of its critical classes, and `R` a rule of critical height at most
`j + 1`. The limit of `(A ^ n) R S / (n + 1) ^ j` along `n ≡ r` modulo `H` is positive exactly when
some walk from `R` to `S` of a length congruent to `r` modulo `H` meets `j + 1` critical classes. -/
theorem powerLimit_pos_iff (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple A H) {j r : ℕ} {R S : V} (hR : ruleHeight A R ≤ j + 1) :
    0 < powerLimit A H j r R S ↔ ∃ n, n % H = r % H ∧ HasClassWalk A (j + 1) n R S := by
  have : NeZero H := ⟨hH.ne'⟩
  obtain ⟨F, hF⟩ : ∃ F : MonotonePolySystem V, F.meanMatrix = A := ⟨_, meanMatrix_ofMatrix hA⟩
  subst hF
  have hradK := spectralRadius_depthUnrolledMod_le H hrad
  have hMK := hM.depthUnrolledMod H
  have hK := (depthUnrolledMod F H).meanMatrix_nonneg
  have hRK : ruleHeight (depthUnrolledMod F H).meanMatrix (R, 0) ≤ j + 1 :=
    ((le_ruleHeight_depthUnrolledMod_iff H _ R 0).1 le_rfl).trans hR
  have hw :
    (∃ n, HasClassWalk (depthUnrolledMod F H).meanMatrix (j + 1) n (R, 0) (S, (r : ZMod H))) ↔
      ∃ n, n % H = r % H ∧ HasClassWalk F.meanMatrix (j + 1) n R S :=
    exists_congr fun n => (hasClassWalk_depthUnrolledMod_iff H).trans (and_congr_left fun _ => by
      rw [zero_add, ZMod.natCast_eq_natCast_iff', eq_comm])
  rw [← hw, ← powerLimit_pos_iff_of_length_mod hK hradK hH hMK (r := r) hRK]
  · refine iff_of_eq (congrArg (0 < ·) (tendsto_nhds_unique
      (tendsto_powerLimit hA (hM.hasPowerLimitsMod hA hrad hH) j r hR S) ?_))
    refine (tendsto_powerLimit hK (hMK.hasPowerLimitsMod hK hradK hH) j r hRK _).congr fun m => ?_
    rw [meanMatrix_depthUnrolledMod_pow_apply, if_pos (by push_cast; rw [ZMod.natCast_self]; ring)]
  · intro n hn
    rw [meanMatrix_depthUnrolledMod_pow_apply] at hn
    split_ifs at hn with h
    · rw [zero_add] at h
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).1 h).symm
    · exact absurd hn (lt_irrefl 0)

end PricedGrammars.DepthTail
