/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.DepthUnrolledProcess
public import PricedGrammars.Classical.Probability.RandomLimits
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.BlockProcess
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClassWalks
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
import PricedGrammars.DerivationLaw.Growth.GrowthAtEveryRule
import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet
import PricedGrammars.DerivationLaw.Growth.PowerLimitSupport

/-!
# The count of one rule at its own order

For a start `R` and a rule `S`, the order of the count of `S` along a residue class is set by the
walks from `R` to `S`: the rate `ρ > 1` of the classes they meet and the number `j + 1` of classes
of radius `ρ` on one walk. This module proves that the count of `S` in generation `n`, divided by
`n ^ j ρ ^ n`, has a random limit. The mechanism: the process is cut to the rules between `R` and
`S`, the growth statement is applied there, and for a single residue class the system is unrolled by
the generation modulo `H`.

## Main definitions

* `MultitypeGaltonWatson.HasRuleCountLimitAt` — the random limit of the count of `S` at the order
  `n ^ j ρ ^ n`, with the limit of the means and the criterion for a positive mean.

## Main results

* `MultitypeGaltonWatson.hasRuleCountLimitAt_between` — the limit when the rate and the critical
  height are read on the rules between `R` and `S`.
* `PricedGrammars.DepthTail.classWalk_order_cases` — along a residue class there are three cases: no
  walk arrives, those that arrive meet only classes of radius at most one, or there are `ρ > 1` and
  a greatest number of classes of radius `ρ`.
* `MultitypeGaltonWatson.hasRuleCountLimitAt_of_residue` — the limit at the order of the walks of
  one residue class, for systems.
* `PricedGrammars.Skeleton.hasRuleCountLimitAt_of_residue` — the same for a proper law on a grammar.

## Modeling decisions

* The rate and the number of classes are read on walks from `R` to `S` of length congruent to `r`
  modulo `H` (`HasClassWalk`); the classes of radius `ρ` are the critical classes of `ρ⁻¹ M`.
* `H` is a common multiple of the periods of those classes.

## Scope

* The rates are greater than one. Walks that meet only classes of radius at most one are one of the
  cases listed, with no limit proved for it here.

## Tags

branching process, rule count, growth order, residue class
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory PricedGrammars.DepthTail MultitypeGaltonWatson
open scoped Topology

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The count of the rule `S` at an order `n ^ j ρ ^ n`.** For offspring laws `μ`, a matrix `M`,
a rate `ρ`, a period `H`, a residue `r` and a start `R`: for some number `κ`, along `n = H m + r`,

* the count of `S` in generation `n` divided by `n ^ j ρ ^ n` converges, almost surely and in mean
  square, to an integrable limit `L ≥ 0` of mean `κ`, and almost surely `L ≠ 0` exactly when every
  generation `n` holds a rule from which a walk to `S`, of a length `k` with `n + k ≡ r` modulo `H`,
  meets `j + 1` critical classes of `ρ⁻¹ M` (`HasRandomLimit`);
* the entries `(M ^ n) R S / (n ^ j ρ ^ n)` converge to `κ`;
* `κ > 0` exactly when some walk from `R` to `S`, of length congruent to `r` modulo `H`, meets
  `j + 1` critical classes of `ρ⁻¹ M`. -/
def HasRuleCountLimitAt (μ : V → Measure (V → ℕ)) (M : Matrix V V ℝ)
    (ρ : ℝ) (H j r : ℕ) (R S : V) : Prop :=
  ∃ κ : ℝ, HasRandomLimit (offspringArrayLaw μ)
      (fun (m : ℕ) ω => (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) κ
      {ω | ∀ n, ∃ T, (∃ k, (n + k) % H = r % H ∧ HasClassWalk (ρ⁻¹ • M) (j + 1) k T S) ∧
        generationVector (Pi.single R 1) n ω T ≠ 0} ∧
    Tendsto (fun m : ℕ => (M ^ (H * m + r)) R S /
      (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop (𝓝 κ) ∧
    (0 < κ ↔ ∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • M) (j + 1) n R S)

/-- **The count of a rule at the order read on the rules between the start and the rule** (system
form). `S` is `R` or reached from it, `ρ > 1` is at least the radius of the block of the mean matrix
on the rules between `R` and `S`, `j + 1` is the critical height of `R` in that block at the rate
`ρ`, and `H ≥ 1` is a common multiple of the periods of the classes of radius `ρ`. Here the system
is probabilistic. -/
theorem hasRuleCountLimitAt_between {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {R S : V}
    (hRS : S = R ∨ F.meanMatrix.Reachable R S)
    (hrad : (F.meanMatrix.blockOn (between F.meanMatrix R S)).realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) {j : ℕ}
    (hj : ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn (between F.meanMatrix R S)) R = j + 1) (r : ℕ) :
    HasRuleCountLimitAt F.offspringMeasure F.meanMatrix ρ H j r R S := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hρ0
  obtain ⟨U, hUdef⟩ : ∃ U, U = between F.meanMatrix R S := ⟨_, rfl⟩
  have hU : IsReachConvex (ρ⁻¹ • F.meanMatrix) U := by
    rw [hUdef, ← between_smul (inv_pos.2 hρ0)]; exact isReachConvex_between hA R S
  have hRU : R ∈ U := hUdef ▸ ⟨Or.inl rfl, hRS.imp_left Eq.symm⟩
  have hSU : S ∈ U := hUdef ▸ ⟨hRS, Or.inl rfl⟩
  rw [← hUdef] at hrad hj
  have hm := meanMatrix_blockSystem F U
  have hBnn : ∀ i j, 0 ≤ F.meanMatrix.blockOn U i j := Matrix.blockOn_nonneg hMnn U
  have hAB := inv_smul_apply_nonneg hBnn hρ0
  have hradB := spectralRadius_inv_smul_le_one hBnn hρ0 hrad
  have hMB : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix.blockOn U) H := by
    rw [← blockOn_smul]; exact hM.blockOn hA hU
  have hOL := hMB.hasPowerLimitsMod hAB hradB hH
  have hwalk : ∀ T ∈ U, ∀ k n, HasClassWalk (ρ⁻¹ • F.meanMatrix.blockOn U) k n T S ↔
      HasClassWalk (ρ⁻¹ • F.meanMatrix) k n T S := fun T hT k n => by
    rw [← blockOn_smul]; exact hasClassWalk_blockOn_iff hA hU hT hSU
  -- the growth statement of the part, at the coordinate `S`
  have hT := hasGrowthAt (F := blockSystem F U) hρ hH (by rw [hm]; exact hOL)
    (by rw [hm]; exact hj) r
  rw [hm] at hT
  have hz : ∀ T, j + 2 ≤ ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) T →
      (Pi.single R 1 : V → ℕ) T = 0 := single_apply_eq_zero_of_add_one_le_ruleHeight hj
  have hset : {ω | growthLimit (F.meanMatrix.blockOn U) ρ H j r (Pi.single R 1) ω S ≠ 0}
      =ᵐ[offspringArrayLaw (blockSystem F U).offspringMeasure]
      {ω | ∀ n, ∃ T, T ∈ {T | ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) T ≤ j + 1} ∧
        0 < shiftedPowerLimit (F.meanMatrix.blockOn U) ρ H j r n T S ∧
          generationVector (Pi.single R 1) n ω T ≠ 0} := by
    have hw := tendsto_sum_shiftedPowerLimit (blockSystem F U).hasMeanMatrix_offspringMeasure
      (blockSystem F U).lintegral_sq_offspringMeasure_ne_top (blockSystem F U).meanMatrix_nonneg hρ
        hH
      (by rw [hm]; exact hOL) j (Pi.single R 1) (by rw [hm]; exact hz) r
    rw [hm] at hw
    refine (limit_ne_zero_ae_eq_of_periodic (F := blockSystem F U) hρ hH
      (g := fun n T => shiftedPowerLimit (F.meanMatrix.blockOn U) ρ H j r n T S)
      (U := {T | ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) T ≤ j + 1})
      (fun t T _ => powerLimit_nonneg hAB hOL j _ T S) (fun T hT X hX => ?_) (fun t T hT => ?_)
      (fun t T hT => ?_) (Pi.single R 1) (fun T hT => hz T (by
        have : ¬ ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) T ≤ j + 1 := hT
        omega)) (hw.mono fun ω h => h S)).1
    · rw [hm]
      refine apply_eq_zero_of_ruleHeight_lt (k := j + 2) hBnn hρ0 (Nat.lt_succ_of_le hT) ?_
      have : ¬ ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) X ≤ j + 1 := hX
      omega
    · rw [hm]; exact sum_mul_shiftedPowerLimit hBnn hρ0 hH hOL j r t hT S
    · unfold shiftedPowerLimit
      rw [show r + (H - 1) * (t + H) = r + (H - 1) * t + H * (H - 1) by ring,
        powerLimit_add_mul hAB hOL]
  -- back to the system
  have hgen := ae_generationVector_blockArray F (U := U) (R₀ := R) hRU fun T X hRT hTX hXU => by
    rw [hUdef] at hXU ⊢
    have h1 := Matrix.reachable_of_apply_pos hTX
    exact ⟨hRT, Or.inr (hXU.2.elim (fun h => h ▸ h1) fun h => h1.trans hMnn h)⟩
  have hpos := ae_pow_pos_of_generationVector_ne_zero F (Pi.single R 1)
  refine ⟨powerLimit (ρ⁻¹ • F.meanMatrix.blockOn U) H j r R S, ?_, ?_, ?_⟩
  · refine HasRandomLimit.comp (measurable_blockArray U) (map_blockArray F U)
      (a' := fun (m : ℕ) ω => (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)))
      (E' := {ω | ∀ n, ∃ T, T ∈ {T | ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) T ≤ j + 1} ∧
        0 < shiftedPowerLimit (F.meanMatrix.blockOn U) ρ H j r n T S ∧
          generationVector (Pi.single R 1) n ω T ≠ 0}) ?_ ?_
      ⟨fun ω => growthLimit (F.meanMatrix.blockOn U) ρ H j r (Pi.single R 1) ω S, ?_,
        hT.l2_integrable S, hT.l2 S, hT.integrable S, hT.mean S, hset⟩
    · filter_upwards [hgen] with ω hω m
      rw [(hω _).1 S hSU]
    · filter_upwards [hgen, hpos] with ω hω hωp
      refine forall_congr' fun n => ⟨?_, ?_⟩
      · rintro ⟨T, hTj, hlam, hT0⟩
        have hTU : T ∈ U := by_contra fun h => hT0 ((hω n).2 T h)
        refine ⟨T, ?_, fun h => hT0 (((hω n).1 T hTU).trans h)⟩
        obtain ⟨k, hk, hkw⟩ := (powerLimit_pos_iff hAB hradB hH hMB hTj).1 hlam
        refine ⟨k, ?_, (hwalk T hTU _ _).1 hkw⟩
        have h1 : n + k ≡ n + (r + (H - 1) * n) [MOD H] := Nat.ModEq.add_left n hk
        refine Nat.ModEq.trans h1 ?_
        obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
        rw [show n + (r + (h.succ - 1) * n) = r + h.succ * n by
          rw [Nat.succ_sub_one, Nat.succ_mul]; ring]
        exact Nat.add_mul_mod_self_left r h.succ n
      · rintro ⟨T, ⟨k, hk, hkw⟩, hT0⟩
        obtain ⟨R', hR', hRT⟩ := hωp n T hT0
        have e : R' = R := by_contra fun h => hR' (Pi.single_eq_of_ne h 1)
        rw [e] at hRT
        have hTU : T ∈ U := by
          rw [hUdef]
          exact ⟨eq_or_reachable_of_pow_pos hRT,
            (eq_or_reachable_of_pow_pos (hkw.pow_pos hA)).imp Eq.symm
              (reachable_smul_iff (inv_pos.2 hρ0)).1⟩
        have hTj : ruleHeight (ρ⁻¹ • F.meanMatrix.blockOn U) T ≤ j + 1 := by
          have h1 : 0 < ((ρ⁻¹ • F.meanMatrix.blockOn U) ^ n) R T := by
            rw [inv_smul_pow_apply, IsReachConvex.pow_blockOn_apply hMnn
              (hUdef ▸ isReachConvex_between hMnn R S) n hRU hTU]
            exact div_pos hRT (pow_pos hρ0 n)
          rcases eq_or_reachable_of_pow_pos h1 with h | h
          · rw [h, hj]
          · exact hj ▸ ruleHeight_le_of_reachable hAB h
        refine ⟨T, hTj, (powerLimit_pos_iff hAB hradB hH hMB hTj).2
          ⟨k, ?_, (hwalk T hTU _ _).2 hkw⟩, fun h => hT0 (((hω n).1 T hTU).symm.trans h)⟩
        obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
        have h1 : k + h.succ * n ≡ r + (h.succ - 1) * n [MOD h.succ] := by
          rw [show k + h.succ * n = (n + k) + (h.succ - 1) * n by
            rw [Nat.succ_sub_one, Nat.succ_mul]; ring]
          exact Nat.ModEq.add_right _ hk
        exact (Nat.add_mul_mod_self_left k h.succ n).symm.trans h1
    · filter_upwards [hT.ae, hT.nonneg] with ω h1 h2
      exact ⟨h2 S, h1 S⟩
  · refine (hT.means S).congr fun m => ?_
    have h := IsReachConvex.pow_blockOn_apply hMnn (U := U)
      (hUdef ▸ isReachConvex_between hMnn R S) (H * m + r) hRU hSU
    rw [h]
  · rw [powerLimit_pos_iff hAB hradB hH hMB hj.le]
    exact exists_congr fun n => and_congr_right fun _ => hwalk R hRU _ _

end MultitypeGaltonWatson

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Walks of the depth-unrolled system** that meet `k` critical classes at a rate `ρ`: a walk from
`(R, i)` to `(S, s)` is a walk of the system from `R` to `S` of the same length `n`, with `s` the
residue of `i + n` modulo `H`. Here `ρ > 0` and `H ≥ 1`. -/
theorem hasClassWalk_depthUnrolledFin_iff (F : MonotonePolySystem V) {ρ : ℝ} (hρ : 0 < ρ) {H : ℕ}
    (hH : 0 < H) {k n : ℕ} {R S : V} {i s : Fin H} :
    HasClassWalk (ρ⁻¹ • (depthUnrolledFin F hH).meanMatrix) k n (R, i) (S, s) ↔
      s = residueFin hH (i.val + n) ∧ HasClassWalk (ρ⁻¹ • F.meanMatrix) k n R S := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have hA := inv_smul_apply_nonneg F.meanMatrix_nonneg hρ
  have e : ρ⁻¹ • (depthUnrolledFin F hH).meanMatrix =
      (depthUnrolledFin (ofMatrix _ hA) hH).meanMatrix := by
    ext p q
    rw [Matrix.smul_apply, meanMatrix_depthUnrolledFin, meanMatrix_depthUnrolledFin,
      meanMatrix_ofMatrix, smul_ite, smul_zero, Matrix.smul_apply]
  rw [e, meanMatrix_depthUnrolledFin_eq]
  refine (hasClassWalk_depthUnrolledMod_iff (F := ofMatrix _ hA) (h + 1) (i := i) (s := s)).trans ?_
  rw [meanMatrix_ofMatrix]
  exact and_congr_left fun _ => eq_add_natCast_iff_residueFin (h := h) i s n

/-- **A class of the depth-unrolled system lies over a class of the system of the same radius.** -/
theorem exists_isClass_of_depthUnrolledFin (F : MonotonePolySystem V) {H : ℕ} (hH : 0 < H)
    {Ct : Set (V × Fin H)} (hCt : (depthUnrolledFin F hH).meanMatrix.IsClass Ct) :
    ∃ C : Set V, F.meanMatrix.IsClass C ∧ (∀ p ∈ Ct, p.1 ∈ C) ∧
      (F.meanMatrix.blockOn C).realRadius =
        ((depthUnrolledFin F hH).meanMatrix.blockOn Ct).realRadius := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  rw [meanMatrix_depthUnrolledFin_eq] at hCt ⊢
  exact exists_isClass_of_depthUnrolledMod (F := F) (h + 1) hCt

/-- A common multiple of the periods of the critical classes of `ρ⁻¹ M` is one for the
depth-unrolled system. Here `M` is the mean matrix, `ρ > 0`, and `H ≥ 1` is also the modulus of the
unrolling. -/
theorem isPeriodMultiple_depthUnrolledFin (F : MonotonePolySystem V) {ρ : ℝ} (hρ : 0 < ρ) {H : ℕ}
    (hH : 0 < H) (hM : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) :
    IsPeriodMultiple (ρ⁻¹ • (depthUnrolledFin F hH).meanMatrix) H := by
  rintro Ct hCt ⟨c, i⟩ hc
  have hMt := (depthUnrolledFin F hH).meanMatrix_nonneg
  obtain ⟨h1, h2⟩ := (isCriticalClass_inv_smul_iff hMt hρ Ct).1 hCt
  obtain ⟨C, hC, hsub, hrad⟩ := exists_isClass_of_depthUnrolledFin F hH h1
  have hC' := (isCriticalClass_inv_smul_iff F.meanMatrix_nonneg hρ C).2 ⟨hC, hrad.trans h2⟩
  filter_upwards [hM C hC' c (hsub _ hc)] with m hm
  rw [inv_smul_pow_apply] at hm ⊢
  rw [meanMatrix_depthUnrolledFin_pow_apply, if_pos (Fin.ext (by
    change i.val = (i.val + H * m) % H
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]))]
  exact hm

/-- **The three cases for the count of a rule along a residue class**: no walk of the residue class
arrives; those that arrive meet only classes of radius at most one; or there are a rate `ρ > 1` and
a power `j` as in `MultitypeGaltonWatson.hasRuleCountLimitAt_of_residue`. Here `M` is nonnegative.
-/
theorem classWalk_order_cases {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) (H : ℕ) (R S : V)
    (r : ℕ) :
    (∀ n, n % H = r % H → (M ^ n) R S = 0) ∨
    ((∃ n, n % H = r % H ∧ 0 < (M ^ n) R S) ∧
      ∀ C, M.IsClass C → ∀ T ∈ C, ∀ a b, 0 < (M ^ a) R T → 0 < (M ^ b) T S →
        (a + b) % H = r % H → (M.blockOn C).realRadius ≤ 1) ∨
    ∃ (ρ : ℝ) (j : ℕ), 1 < ρ ∧
      (∀ C, M.IsClass C → ∀ T ∈ C, ∀ a b, 0 < (M ^ a) R T → 0 < (M ^ b) T S →
        (a + b) % H = r % H → (M.blockOn C).realRadius ≤ ρ) ∧
      (∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • M) (j + 1) n R S) ∧
      ∀ n, n % H = r % H → ¬ HasClassWalk (ρ⁻¹ • M) (j + 2) n R S := by
  classical
  by_cases h0 : ∀ n, n % H = r % H → (M ^ n) R S = 0
  · exact Or.inl h0
  refine Or.inr ?_
  push Not at h0
  obtain ⟨n₀, hn₀, hne⟩ := h0
  have hp₀ := lt_of_le_of_ne (Matrix.pow_apply_nonneg hMnn n₀ R S) hne.symm
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Finset (Set V), ∀ C, C ∈ 𝒞 ↔ M.IsClass C ∧ ∃ T ∈ C, ∃ a b,
      0 < (M ^ a) R T ∧ 0 < (M ^ b) T S ∧ (a + b) % H = r % H :=
    ⟨Finset.univ.filter fun C => M.IsClass C ∧ ∃ T ∈ C, ∃ a b,
      0 < (M ^ a) R T ∧ 0 < (M ^ b) T S ∧ (a + b) % H = r % H, fun C => by simp⟩
  by_cases h1 : ∀ C ∈ 𝒞, (M.blockOn C).realRadius ≤ 1
  · exact Or.inl ⟨⟨n₀, hn₀, hp₀⟩, fun C hC T hT a b ha hb hab =>
      h1 C ((h𝒞 C).2 ⟨hC, T, hT, a, b, ha, hb, hab⟩)⟩
  refine Or.inr ?_
  push Not at h1
  obtain ⟨C₀, hC₀, hC₀1⟩ := h1
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image 𝒞 (fun C => (M.blockOn C).realRadius) ⟨C₀, hC₀⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (M.blockOn C).realRadius := ⟨_, rfl⟩
  have hρ1 : 1 < ρ := hρ ▸ hC₀1.trans_le (hmax C₀ hC₀)
  have hρ0 : 0 < ρ := one_pos.trans hρ1
  have hA := inv_smul_apply_nonneg hMnn hρ0
  obtain ⟨hCc, T, hT, a, b, ha, hb, hab⟩ := (h𝒞 C).1 hC
  have hone : ∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • M) 1 n R S := by
    obtain ⟨v, v0, vb, hv⟩ := Matrix.exists_walk hA b T S (by
      rw [inv_smul_pow_apply]; exact div_pos hb (pow_pos hρ0 b))
    refine ⟨a + b, hab, HasClassWalk.prepend hA (T := T) (by
      rw [inv_smul_pow_apply]; exact div_pos ha (pow_pos hρ0 a))
      ⟨v, v0, vb, hv, {C}, Finset.card_singleton C, fun D hD => ?_⟩⟩
    rw [Finset.mem_singleton.1 hD]
    exact ⟨(isCriticalClass_inv_smul_iff hMnn hρ0 C).2 ⟨hCc, hρ.symm⟩, 0, Nat.zero_le b,
      by rw [v0]; exact hT⟩
  have hbd : ∀ k, (∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • M) k n R S) →
      k ≤ ruleHeight (ρ⁻¹ • M) R := fun k ⟨n, _, hw⟩ => hw.le_ruleHeight hA
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest (fun k => ∃ n, n % H = r % H ∧
      HasClassWalk (ρ⁻¹ • M) k n R S) (ruleHeight (ρ⁻¹ • M) R) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.le_findGreatest (hbd 1 hone) hone
  have hkw : ∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • M) k n R S := by
    rw [hk]
    exact Nat.findGreatest_spec (P := fun k => ∃ n, n % H = r % H ∧
      HasClassWalk (ρ⁻¹ • M) k n R S) (hbd 1 hone) hone
  refine ⟨ρ, k - 1, hρ1, fun D hD T hT a b ha hb hab =>
    hρ ▸ hmax D ((h𝒞 D).2 ⟨hD, T, hT, a, b, ha, hb, hab⟩), ?_, fun n hn hw => ?_⟩
  · rwa [Nat.sub_add_cancel hk1]
  · rw [show k - 1 + 2 = k + 1 by omega] at hw
    have h2 : k + 1 ≤ k := by
      conv_rhs => rw [hk]
      exact Nat.le_findGreatest (hbd _ ⟨n, hn, hw⟩) ⟨n, hn, hw⟩
    omega

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The radius of the block between two copies.** `F` is a polynomial system, `ρ ≥ 0`, `H ≥ 1`,
and every class met by a walk from `R` to `S` of length congruent to `r` modulo `H` has radius at
most `ρ`. Then, in the copy of the system by residues, the block of the mean matrix between
`(R, 0)` and `(S, r)` has radius at most `ρ`. -/
theorem realRadius_blockOn_between_depthUnrolledFin_le (F : MonotonePolySystem V) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {R S : V} {H : ℕ} (hH : 0 < H) {r : ℕ}
    (hrad : ∀ C, F.meanMatrix.IsClass C → ∀ T ∈ C, ∀ a b, 0 < (F.meanMatrix ^ a) R T →
      0 < (F.meanMatrix ^ b) T S → (a + b) % H = r % H →
      (F.meanMatrix.blockOn C).realRadius ≤ ρ) :
    ((depthUnrolledFin F hH).meanMatrix.blockOn (between (depthUnrolledFin F hH).meanMatrix
      (R, residueFin hH 0) (S, residueFin hH r))).realRadius ≤ ρ := by
  have hMt := (depthUnrolledFin F hH).meanMatrix_nonneg
  obtain ⟨U, hUdef⟩ : ∃ U, U = between (depthUnrolledFin F hH).meanMatrix
      (R, residueFin hH 0) (S, residueFin hH r) := ⟨_, rfl⟩
  rw [← hUdef]
  have hU : IsReachConvex (depthUnrolledFin F hH).meanMatrix U :=
    hUdef ▸ isReachConvex_between hMt _ _
  have hUnn := Matrix.blockOn_nonneg hMt U
  by_contra hlt
  have hr0 : 0 < ((depthUnrolledFin F hH).meanMatrix.blockOn U).realRadius :=
    hρ.trans_lt (not_le.1 hlt)
  obtain ⟨Ct, hCt, hCtr⟩ := Matrix.exists_isClass_componentRadius_eq_realRadius hUnn hr0
  rw [Matrix.componentRadius_eq] at hCtr
  have h1 := (isCriticalClass_inv_smul_iff hUnn hr0 _).2 ⟨hCt, hCtr⟩
  rw [← blockOn_smul] at h1
  have hU' : IsReachConvex (((depthUnrolledFin F hH).meanMatrix.blockOn U).realRadius⁻¹ •
      (depthUnrolledFin F hH).meanMatrix) U :=
    fun T hT X hX Y h2 h3 => hU T hT X hX Y ((reachable_smul_iff (inv_pos.2 hr0)).1 h2)
      ((reachable_smul_iff (inv_pos.2 hr0)).1 h3)
  obtain ⟨h2, hsub⟩ := (isCriticalClass_blockOn_iff (inv_smul_apply_nonneg hMt hr0) hU').1 h1
  obtain ⟨h3, h4⟩ := (isCriticalClass_inv_smul_iff hMt hr0 _).1 h2
  obtain ⟨C, hC, hover, hCr⟩ := exists_isClass_of_depthUnrolledFin F hH h3
  obtain ⟨⟨T, t⟩, hp⟩ := h3.nonempty
  have hpU := hsub hp
  rw [hUdef] at hpU
  obtain ⟨a, ha⟩ := exists_pow_pos_of_eq_or_reachable hpU.1
  obtain ⟨b, hb⟩ := exists_pow_pos_of_eq_or_reachable (hpU.2.imp_left Eq.symm)
  rw [meanMatrix_depthUnrolledFin_pow_apply] at ha hb
  split_ifs at ha with hta
  swap
  · exact absurd ha (lt_irrefl 0)
  split_ifs at hb with htb
  swap
  · exact absurd hb (lt_irrefl 0)
  have hab : (a + b) % H = r % H := by
    have h5 := congrArg Fin.val htb
    rw [hta] at h5
    change r % H = ((0 % H + a) % H + b) % H at h5
    rw [Nat.mod_add_mod, Nat.zero_mod, Nat.zero_add] at h5
    exact h5.symm
  refine hlt ?_
  rw [← h4.symm.trans rfl] at hCr
  have h6 := hrad C hC T (hover _ hp) a b ha hb hab
  rw [hCr] at h6
  exact h6

/-- **The count of a rule at the order of the walks of one residue class** (system form). `ρ > 1` is
at least the radius of every class met by a walk from `R` to `S` of length congruent to `r` modulo
`H`; some such walk meets `j + 1` classes of radius `ρ` and none meets `j + 2`; and `H ≥ 1` is a
common multiple of the periods of the classes of radius `ρ`. Then `HasRuleCountLimitAt` holds at the
order `n ^ j ρ ^ n`. By its last clause the mean of the limit is positive. Here the system is
probabilistic. -/
theorem hasRuleCountLimitAt_of_residue {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {R S : V} {H : ℕ}
    (hH : 0 < H) (hM : IsPeriodMultiple (ρ⁻¹ • F.meanMatrix) H) {j r : ℕ}
    (hrad : ∀ C, F.meanMatrix.IsClass C → ∀ T ∈ C, ∀ a b, 0 < (F.meanMatrix ^ a) R T →
      0 < (F.meanMatrix ^ b) T S → (a + b) % H = r % H → (F.meanMatrix.blockOn C).realRadius ≤ ρ)
    (hwalk : ∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • F.meanMatrix) (j + 1) n R S)
    (hmax : ∀ n, n % H = r % H → ¬ HasClassWalk (ρ⁻¹ • F.meanMatrix) (j + 2) n R S) :
    HasRuleCountLimitAt F.offspringMeasure F.meanMatrix ρ H j r R S := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hρ0
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = depthUnrolledFin F hH := ⟨_, rfl⟩
  have hi : ∀ p, IsProbabilityMeasure (Φ.offspringMeasure p) := hΦ ▸ inferInstance
  have hMt := Φ.meanMatrix_nonneg
  have hAt := inv_smul_apply_nonneg hMt hρ0
  have hpowt : ∀ n (R S : V) (i s : Fin H), (Φ.meanMatrix ^ n) (R, i) (S, s) =
      if s = residueFin hH (i.val + n) then (F.meanMatrix ^ n) R S else 0 := hΦ ▸
    meanMatrix_depthUnrolledFin_pow_apply F hH
  have hcw : ∀ (k n : ℕ) (T : V) (t : ℕ), HasClassWalk (ρ⁻¹ • Φ.meanMatrix) k n (T, residueFin hH t)
      (S, residueFin hH r) ↔ (t + n) % H = r % H ∧ HasClassWalk (ρ⁻¹ • F.meanMatrix) k n T S :=
    fun k n T t => by
      rw [hΦ, hasClassWalk_depthUnrolledFin_iff F hρ0 hH]
      refine and_congr_left fun _ => ?_
      rw [Fin.ext_iff, eq_comm]
      change (t % H + n) % H = r % H ↔ _
      rw [Nat.mod_add_mod]
  have hcw0 : ∀ k n : ℕ,
    HasClassWalk (ρ⁻¹ • Φ.meanMatrix) k n (R, residueFin hH 0) (S, residueFin hH r) ↔
      n % H = r % H ∧ HasClassWalk (ρ⁻¹ • F.meanMatrix) k n R S := fun k n => by
    rw [hcw, zero_add]
  -- the hypotheses of the first statement, at the system unrolled by depth
  obtain ⟨n₀, hn₀, hw₀⟩ := hwalk
  have hRS : (S, residueFin hH r) = (R, residueFin hH 0) ∨
      Φ.meanMatrix.Reachable (R, residueFin hH 0) (S, residueFin hH r) :=
    (eq_or_reachable_of_pow_pos (((hcw0 _ _).2 ⟨hn₀, hw₀⟩).pow_pos hAt)).imp_right
      (reachable_smul_iff (inv_pos.2 hρ0)).1
  obtain ⟨U, hUdef⟩ : ∃ U, U = between Φ.meanMatrix (R, residueFin hH 0) (S, residueFin hH r) :=
    ⟨_, rfl⟩
  have hradU : (Φ.meanMatrix.blockOn U).realRadius ≤ ρ := by
    subst hΦ hUdef
    exact realRadius_blockOn_between_depthUnrolledFin_le F hρ0.le hH hrad
  have hheight : ∀ k, k ≤ ruleHeight (ρ⁻¹ • Φ.meanMatrix.blockOn U) (R, residueFin hH 0) ↔
      ∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • F.meanMatrix) k n R S := fun k => by
    have h1 := le_ruleHeight_between_iff hAt (k := k) (R := (R, residueFin hH 0))
      (S := (S, residueFin hH r))
      (hRS.imp_right (reachable_smul_iff (inv_pos.2 hρ0)).2)
    rw [between_smul (inv_pos.2 hρ0), ← hUdef, blockOn_smul] at h1
    rw [h1]
    exact exists_congr fun n => hcw0 k n
  have hj : ruleHeight (ρ⁻¹ • Φ.meanMatrix.blockOn U) (R, residueFin hH 0) = j + 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) ((hheight _).2 ⟨n₀, hn₀, hw₀⟩)
    obtain ⟨n, hn, hw⟩ := (hheight (j + 2)).1 h
    exact hmax n hn hw
  obtain ⟨κ, h1, h2, h3⟩ := hasRuleCountLimitAt_between (F := Φ) hρ hRS (hUdef ▸ hradU) hH
    (hΦ ▸ isPeriodMultiple_depthUnrolledFin F hρ0 hH hM) (hUdef ▸ hj) r
  -- back to the system
  have hphn : ∀ m : ℕ, residueFin hH r = residueFin hH ((residueFin hH 0).val + (H * m + r)) :=
    fun m => by
    refine Fin.ext ?_
    change r % H = (0 % H + (H * m + r)) % H
    rw [Nat.zero_mod, Nat.zero_add, Nat.mul_add_mod]
  have hgen : ∀ᵐ ω' ∂offspringArrayLaw Φ.offspringMeasure, ∀ n (q : V × Fin H),
      generationVector (Pi.single (R, residueFin hH 0) 1) n ω' q =
        if q.2 = residueFin hH n then
          generationVector (Pi.single R 1) n (forgetResidue hH ω') q.1 else 0 := by
    subst hΦ
    filter_upwards [ae_forall_generationVector_depthUnrolledFin F hH] with ω' hω' n q
    have e : (Pi.single (R, residueFin hH 0) 1 : V × Fin H → ℕ) = startAtZero hH (Pi.single R 1) :=
      by
      funext ⟨T, t⟩
      change _ = if t = residueFin hH 0 then (Pi.single R 1 : V → ℕ) T else 0
      by_cases ht : t = residueFin hH 0
      · rw [if_pos ht, ht]
        by_cases hT : T = R
        · rw [hT, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne fun h => hT (congrArg Prod.fst h)]
      · rw [if_neg ht, Pi.single_eq_of_ne fun h => ht (congrArg Prod.snd h)]
    rw [e]
    exact generationVector_startAtZero hH _ hω' n q
  refine ⟨κ, ?_, ?_, ?_⟩
  · refine HasRandomLimit.of_map (measurable_forgetResidue (V := V) hH)
      (by rw [hΦ]; exact map_forgetResidue F hH) (fun m => ?_) ?_ ?_ ?_ h1
    · exact ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
        ((measurable_pi_apply S).comp (measurable_generationVector _ _))).div_const _
    · exact measurableSet_forall_exists_generationVector_ne_zero _ fun n T =>
        ∃ k, (n + k) % H = r % H ∧ HasClassWalk (ρ⁻¹ • F.meanMatrix) (j + 1) k T S
    · filter_upwards [hgen] with ω' hω' m
      rw [hω', if_pos (Fin.ext (Nat.mul_add_mod H m r).symm)]
    · filter_upwards [hgen] with ω' hω'
      refine forall_congr' fun n => ⟨?_, ?_⟩
      · rintro ⟨T, ⟨k, hk, hkw⟩, hT⟩
        refine ⟨(T, residueFin hH n), ⟨k, hk, (hcw _ _ _ _).2 ⟨hk, hkw⟩⟩, ?_⟩
        rw [hω', if_pos rfl]
        exact hT
      · rintro ⟨⟨T, t⟩, ⟨k, hk, hkw⟩, hT⟩
        rw [hω'] at hT
        by_cases ht : t = residueFin hH n
        · rw [if_pos ht] at hT
          rw [ht] at hkw
          exact ⟨T, ⟨k, hk, ((hcw _ _ _ _).1 hkw).2⟩, hT⟩
        · rw [if_neg ht] at hT
          exact absurd rfl hT
  · refine h2.congr fun m => ?_
    rw [hpowt, if_pos (hphn m)]
  · rw [h3]
    exact exists_congr fun n => and_congr_right fun hn =>
      (hcw0 _ _).trans (and_iff_right hn)

end MultitypeGaltonWatson

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The count of a rule at the order of one residue class.** `Q` is a proper law on the skeleton
`G` with mean matrix `M`. The rate `ρ > 1` is the greatest radius of a class met by the walks from
`R` to `S` whose length is congruent to `r` modulo `H`, `j + 1` the greatest number of classes of
radius `ρ` met by one of them, and `H ≥ 1` a common multiple of the periods of the classes of radius
`ρ`. Then along `n = H m + r` the count of `S` in generation `n` of the derivations from `R`,
divided by `n ^ j ρ ^ n`, has a random limit of positive mean (`HasRuleCountLimitAt`). -/
theorem hasRuleCountLimitAt_of_residue {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    {R S : V} {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple (ρ⁻¹ • G.meanMatrix Q) H) {j r : ℕ}
    (hrad : ∀ C, (G.meanMatrix Q).IsClass C → ∀ T ∈ C, ∀ a b, 0 < (G.meanMatrix Q ^ a) R T →
      0 < (G.meanMatrix Q ^ b) T S → (a + b) % H = r % H →
      ((G.meanMatrix Q).blockOn C).realRadius ≤ ρ)
    (hwalk : ∃ n, n % H = r % H ∧ HasClassWalk (ρ⁻¹ • G.meanMatrix Q) (j + 1) n R S)
    (hmax : ∀ n, n % H = r % H → ¬ HasClassWalk (ρ⁻¹ • G.meanMatrix Q) (j + 2) n R S) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    HasRuleCountLimitAt (G.offspringSystem Q hQ.1).offspringMeasure (G.meanMatrix Q) ρ H j r R S :=
      by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have h := MultitypeGaltonWatson.hasRuleCountLimitAt_of_residue (F := G.offspringSystem Q hQ.1) hρ
    (R := R) (S := S) hH
    (by rw [hm]; exact hM) (j := j) (r := r) (by rw [hm]; exact hrad) (by rw [hm]; exact hwalk)
    (by rw [hm]; exact hmax)
  rw [hm] at h
  exact h

end PricedGrammars.Skeleton
