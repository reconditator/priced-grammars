/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# The entrance vectors of a critical class

For a reducible critical system (probabilistic, `ρ(M) = 1`, no critical class reaching another,
every critical class branching), each critical class `C` has a right entrance vector `ṽ^C` and a
left entrance vector `ũ^C`, and the depth-tail vector is `κ = Σ_C ṽ^C / B_C`.

## Main results

* `DepthTail.exists_isEntranceRight`, `DepthTail.exists_isEntranceLeft` — the entrance vectors
  exist (nonnegative, fixed by the mean matrix on the right resp. left, the Perron vector on the
  class, zero off the rules reaching resp. reached by the class).
* `DepthTail.IsEntranceRight.unique`, `DepthTail.IsEntranceLeft.unique` — each is unique, given the
  Perron vector on the class.
* `DepthTail.IsDepthTailVector.eq_sum_entranceRight` — `κ = Σ_C ṽ^C / B_C`.

## Modeling decisions

* A vector is an entrance vector by its defining equations (`IsEntranceRight`, `IsEntranceLeft`);
  existence is the Neumann solution on the rules above (resp. below) the class, whose block has
  spectral radius below one by the absence of a critical class there.
* The left vector is the right vector of the transpose matrix.

## Scope

Existence and uniqueness of both entrance vectors, and the identification of the depth-tail vector,
under `ReducibleCritical` (probabilistic, `ρ(M) = 1`, no critical class reaching
another (NC), every critical class branching (BR)); the statements without (BR) or `ρ(M) = 1` are
not treated here.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The entrance vector, in the abstract.** Let `M` be a nonnegative matrix and `C`, `A` disjoint
sets of rules, with `M` of radius below one on `A`, no rule of `C` referring to a rule of `A`, and
no rule outside `C ∪ A` referring to one inside. A nonnegative vector `v`, zero off `C` and fixed by
the block on `C`, agrees on `C` with a nonnegative fixed vector of `M` supported on `C ∪ A`. -/
theorem exists_entrance_aux {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {C A : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M A).map Complex.ofReal) < 1)
    (hAC : ∀ R ∈ A, R ∉ C) (hCA : ∀ R ∈ C, ∀ S ∈ A, M R S = 0)
    (hZ : ∀ R S, R ∉ C → R ∉ A → M R S ≠ 0 → S ∉ C ∧ S ∉ A) {v : V → ℝ}
    (hv0 : ∀ R, 0 ≤ v R) (hvC : ∀ R, R ∉ C → v R = 0) (hvfix : Matrix.blockOn M C *ᵥ v = v) :
    ∃ vt : V → ℝ, (∀ R, 0 ≤ vt R) ∧ M *ᵥ vt = vt ∧ (∀ R ∈ C, vt R = v R) ∧
      ∀ R, R ∉ C → R ∉ A → vt R = 0 := by
  classical
  set D := Matrix.blockOn M A with hD
  set β : V → ℝ := fun R => if R ∈ A then (M *ᵥ v) R else 0 with hβ
  set L : V → ℝ := Matrix.neumannSolve D β with hLdef
  have hMv0 : ∀ R, 0 ≤ (M *ᵥ v) R := fun R =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hM R S) (hv0 S)
  have hβ0 : ∀ R, 0 ≤ β R := fun R => by
    by_cases hR : R ∈ A
    · simp only [hβ, hR, if_true]; exact hMv0 R
    · simp [hβ, hR]
  have hLeq : L = β + D *ᵥ L := Matrix.neumannSolve_affine hρ β
  have hL0 : ∀ R, 0 ≤ L R := Matrix.neumannSolve_nonneg (Matrix.blockOn_nonneg hM A) hβ0
  have hLoff : ∀ R, R ∉ A → L R = 0 := fun R hR => by
    have := congrFun hLeq R
    simpa [hβ, hR, Matrix.mulVec, dotProduct, hD, Matrix.blockOn_of_notMem_left hR] using this
  have hML : ∀ R, R ∈ A → (M *ᵥ L) R = (D *ᵥ L) R := by
    intro R hR
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ A
    · rw [hD, Matrix.blockOn_of_mem hR hS]
    · rw [hLoff S hS]; simp
  refine ⟨v + L, fun R => add_nonneg (hv0 R) (hL0 R), ?_, fun R hR => ?_, fun R hRC hRA => ?_⟩
  · funext R
    rw [Matrix.mulVec_add]
    by_cases hRC : R ∈ C
    · have h1 : (M *ᵥ L) R = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun S _ => ?_
        by_cases hS : S ∈ A
        · rw [hCA R hRC S hS]; simp
        · rw [hLoff S hS]; simp
      have h2 : (M *ᵥ v) R = v R := by
        have := congrFun hvfix R
        rw [← this]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S ∈ C
        · rw [Matrix.blockOn_of_mem hRC hS]
        · rw [hvC S hS]; simp
      have hRA : R ∉ A := fun h => hAC R h hRC
      simp only [Pi.add_apply, h1, h2, hLoff R hRA]
    · by_cases hRA : R ∈ A
      · have h1 := congrFun hLeq R
        simp only [Pi.add_apply, hβ, hRA, if_true] at h1
        simp only [Pi.add_apply, hML R hRA, hvC R hRC]
        linarith
      · have h1 : (M *ᵥ (v + L)) R = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun S _ => ?_
          by_cases hz : M R S = 0
          · simp [hz]
          · obtain ⟨h3, h4⟩ := hZ R S hRC hRA hz
            simp [hvC S h3, hLoff S h4]
        rw [Matrix.mulVec_add] at h1
        simp only [Pi.add_apply] at h1 ⊢
        rw [h1, hvC R hRC, hLoff R hRA]; simp
  · have hRA : R ∉ A := fun h => hAC R h hR
    simp only [Pi.add_apply, hLoff R hRA, add_zero]
  · simp only [Pi.add_apply, hvC R hRC, hLoff R hRA, add_zero]


/-- The rules above `C`: not in `C`, with a path to `C`. -/
def above (M : Matrix V V ℝ) (C : Set V) : Set V := {R | R ∉ C ∧ ∃ c ∈ C, Matrix.Reachable M R c}

/-- The rules below `C`: not in `C`, reached by a path from `C`. -/
def below (M : Matrix V V ℝ) (C : Set V) : Set V := {R | R ∉ C ∧ ∃ c ∈ C, Matrix.Reachable M c R}

/-- **The right entrance vector `ṽ^C`** of a class `C` with Perron vector `v`: nonnegative, fixed by
the mean matrix, equal to `v` on `C`, zero on the rules that do not reach `C`. (At a reducible
critical system and a critical class `C`, the block of the rules above `C` has radius below one
(`spectralRadius_above_lt_one`), so this fixes `ṽ^C` uniquely (`IsEntranceRight.unique`).) -/
def IsEntranceRight (F : MonotonePolySystem V) (C : Set V) (v vt : V → ℝ) : Prop :=
  (∀ R, 0 ≤ vt R) ∧ F.meanMatrix *ᵥ vt = vt ∧ (∀ R ∈ C, vt R = v R) ∧
    ∀ R, (∀ c ∈ C, ¬ Matrix.Reachable F.meanMatrix R c) → vt R = 0

/-- **The left entrance vector `ũ^C`** of a class `C` with Perron vector `u`: nonnegative, fixed on
the left by the mean matrix, equal to `u` on `C`, zero on the rules `C` does not reach. (At a
reducible critical system and a critical class `C`, the block of the rules below `C` has radius
below one (`spectralRadius_below_lt_one`), so this fixes `ũ^C` uniquely
(`IsEntranceLeft.unique`).) -/
def IsEntranceLeft (F : MonotonePolySystem V) (C : Set V) (u ut : V → ℝ) : Prop :=
  (∀ R, 0 ≤ ut R) ∧ ut ᵥ* F.meanMatrix = ut ∧ (∀ R ∈ C, ut R = u R) ∧
    ∀ R, (∀ c ∈ C, ¬ Matrix.Reachable F.meanMatrix c R) → ut R = 0

open scoped Classical in
/-- The critical classes of the mean matrix, as a finite set of sets of rules. -/
def criticalClasses (F : MonotonePolySystem V) : Finset (Set V) :=
  Finset.univ.filter (IsCriticalClass F.meanMatrix)

/-- A vector vanishing off `A` and fixed on the rows of `A` vanishes, if the block on `A` has radius
below one. -/
theorem eq_zero_of_fixed_aux {M : Matrix V V ℝ} {A : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M A).map Complex.ofReal) < 1) {d : V → ℝ}
    (hd : ∀ R ∈ A, (M *ᵥ d) R = d R) (hz : ∀ R, R ∉ A → d R = 0) : d = 0 := by
  classical
  have hyeq : d = (0 : V → ℝ) + Matrix.blockOn M A *ᵥ d := by
    funext R
    by_cases hR : R ∈ A
    · simp only [Pi.add_apply, Pi.zero_apply, zero_add]
      rw [← hd R hR]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ A
      · rw [Matrix.blockOn_of_mem hR hS]
      · rw [hz S hS]; simp
    · simp [hz R hR, Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hR]
  have := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hyeq
  rw [this]; funext R; simp [Matrix.neumannSolve]

/-- **The rules above a critical class have radius below one**, at a reducible critical system:
probabilistic with critical mean matrix, no critical class reaching another (NC) and every critical
class branching (BR). -/
theorem spectralRadius_above_lt_one {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C) :
    spectralRadius ℂ
      ((Matrix.blockOn F.meanMatrix (above F.meanMatrix C)).map Complex.ofReal) < 1 := by
  have : Nonempty V := ⟨hC.1.nonempty.some⟩
  refine spectralRadius_blockOn_notReach_lt_one F.meanMatrix_nonneg hF.radius.le
    fun C' hC' c hc ⟨hcC, c0, hc0, hr⟩ => ?_
  have hne : C' ≠ C := fun h => hcC (h ▸ hc)
  exact hF.noCriticalReach C' C hC' hC hne c hc c0 hc0 hr

/-- **The rules below a critical class have radius below one**, at a reducible critical system:
probabilistic with critical mean matrix, no critical class reaching another (NC) and every critical
class branching (BR). -/
theorem spectralRadius_below_lt_one {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C) :
    spectralRadius ℂ
      ((Matrix.blockOn F.meanMatrix (below F.meanMatrix C)).map Complex.ofReal) < 1 := by
  have : Nonempty V := ⟨hC.1.nonempty.some⟩
  refine spectralRadius_blockOn_notReach_lt_one F.meanMatrix_nonneg hF.radius.le
    fun C' hC' c hc ⟨hcC, c0, hc0, hr⟩ => ?_
  have hne : C ≠ C' := fun h => hcC (h ▸ hc)
  exact hF.noCriticalReach C C' hC hC' hne c0 hc0 c hc hr

/-- The transpose of the mean matrix has radius below one on the rules below a critical class. Here
the system is reducible critical. -/
theorem spectralRadius_transpose_below_lt_one {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C) :
    spectralRadius ℂ ((Matrix.blockOn F.meanMatrixᵀ (below F.meanMatrix C)).map
      Complex.ofReal) < 1 := by
  classical
  have e : (Matrix.blockOn F.meanMatrixᵀ (below F.meanMatrix C)).map Complex.ofReal =
      ((Matrix.blockOn F.meanMatrix (below F.meanMatrix C)).map Complex.ofReal)ᵀ := by
    ext i j
    simp [Matrix.blockOn, Matrix.transpose_apply, and_comm]
  rw [e, Matrix.spectralRadius_transpose]
  exact spectralRadius_below_lt_one hF hC

/-- **Existence of the right entrance vector** of a critical class. Here the system is reducible
critical and `(u, v)` is the Perron pair of the class. -/
theorem exists_isEntranceRight {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) : ∃ vt, IsEntranceRight F C v vt := by
  classical
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨hpos, hzero, -, hvm, -⟩ := huv
  have hv0 : ∀ R, 0 ≤ v R := fun R => by
    by_cases h : R ∈ C
    · exact (hpos R h).2.le
    · rw [(hzero R h).2]
  obtain ⟨vt, h0, hfix, hC', hZ⟩ := exists_entrance_aux (M := F.meanMatrix) hMnn
    (spectralRadius_above_lt_one hF hC) (A := above F.meanMatrix C) (C := C)
    (fun R hR => hR.1)
    (fun R hR S hS => by
      by_contra h
      exact hS.1 (hC.1.maximal S hS.2 ⟨R, hR, Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hMnn R S) (Ne.symm h))⟩))
    (fun R S hRC hRA hne => by
      have hp := Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hMnn R S) (Ne.symm hne))
      refine ⟨fun hS => hRA ⟨hRC, S, hS, hp⟩, fun hS => hRA ⟨hRC, ?_⟩⟩
      obtain ⟨c, hc, hr⟩ := hS.2
      exact ⟨c, hc, hp.trans hMnn hr⟩)
    hv0 (fun R hR => (hzero R hR).2) hvm
  refine ⟨vt, h0, hfix, hC', fun R hR => hZ R ?_ ?_⟩
  · intro h; exact hR R h (hC.1.connected R h R h)
  · exact fun h => hR h.2.choose h.2.choose_spec.1 h.2.choose_spec.2

/-- **Existence of the left entrance vector** of a critical class. Here the system is reducible
critical and `(u, v)` is the Perron pair of the class. -/
theorem exists_isEntranceLeft {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) : ∃ ut, IsEntranceLeft F C u ut := by
  classical
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨hpos, hzero, hum, -, -⟩ := huv
  have hu0 : ∀ R, 0 ≤ u R := fun R => by
    by_cases h : R ∈ C
    · exact (hpos R h).1.le
    · rw [(hzero R h).1]
  obtain ⟨ut, h0, hfix, hC', hZ⟩ := exists_entrance_aux (M := F.meanMatrixᵀ)
    (fun i j => hMnn j i) (spectralRadius_transpose_below_lt_one hF hC)
    (A := below F.meanMatrix C) (C := C)
    (fun R hR => hR.1)
    (fun R hR S hS => by
      by_contra h
      have h' : F.meanMatrix S R ≠ 0 := h
      exact hS.1 (hC.1.maximal S ⟨R, hR, Matrix.reachable_of_apply_pos
        (lt_of_le_of_ne (hMnn S R) (Ne.symm h'))⟩ hS.2))
    (fun R S hRC hRA hne => by
      have hne' : F.meanMatrix S R ≠ 0 := hne
      have hp := Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hMnn S R) (Ne.symm hne'))
      refine ⟨fun hS => hRA ⟨hRC, S, hS, hp⟩, fun hS => hRA ⟨hRC, ?_⟩⟩
      obtain ⟨c, hc, hr⟩ := hS.2
      exact ⟨c, hc, hr.trans hMnn hp⟩)
    hu0 (fun R hR => (hzero R hR).1) (by
      have : Matrix.blockOn F.meanMatrixᵀ C = (Matrix.blockOn F.meanMatrix C)ᵀ := by
        ext i j
        simp [Matrix.blockOn, Matrix.transpose_apply, and_comm]
      rw [this, Matrix.mulVec_transpose]; exact hum)
  refine ⟨ut, h0, ?_, hC', fun R hR => hZ R ?_ ?_⟩
  · rw [← Matrix.mulVec_transpose]; exact hfix
  · intro h; exact hR R h (hC.1.connected R h R h)
  · exact fun h => hR h.2.choose h.2.choose_spec.1 h.2.choose_spec.2

/-- **Uniqueness of the right entrance vector** of a critical class. Here the system is reducible
critical. -/
theorem IsEntranceRight.unique {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {v vt vt' : V → ℝ} (h : IsEntranceRight F C v vt)
    (h' : IsEntranceRight F C v vt') : vt = vt' := by
  classical
  have hz : ∀ R, R ∉ above F.meanMatrix C → (vt - vt') R = 0 := fun R hR => by
    simp only [Pi.sub_apply]
    by_cases hRC : R ∈ C
    · rw [h.2.2.1 R hRC, h'.2.2.1 R hRC, sub_self]
    · have hn : ∀ c ∈ C, ¬ Matrix.Reachable F.meanMatrix R c := fun c hc hr => hR ⟨hRC, c, hc, hr⟩
      rw [h.2.2.2 R hn, h'.2.2.2 R hn, sub_self]
  have := eq_zero_of_fixed_aux (spectralRadius_above_lt_one hF hC) (d := vt - vt')
    (fun R _ => by
      rw [Matrix.mulVec_sub, h.2.1, h'.2.1]) hz
  exact sub_eq_zero.1 this

/-- **Uniqueness of the left entrance vector** of a critical class. Here the system is reducible
critical. -/
theorem IsEntranceLeft.unique {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u ut ut' : V → ℝ} (h : IsEntranceLeft F C u ut)
    (h' : IsEntranceLeft F C u ut') : ut = ut' := by
  classical
  have hz : ∀ R, R ∉ below F.meanMatrix C → (ut - ut') R = 0 := fun R hR => by
    simp only [Pi.sub_apply]
    by_cases hRC : R ∈ C
    · rw [h.2.2.1 R hRC, h'.2.2.1 R hRC, sub_self]
    · have hn : ∀ c ∈ C, ¬ Matrix.Reachable F.meanMatrix c R := fun c hc hr => hR ⟨hRC, c, hc, hr⟩
      rw [h.2.2.2 R hn, h'.2.2.2 R hn, sub_self]
  have := eq_zero_of_fixed_aux (spectralRadius_transpose_below_lt_one hF hC) (d := ut - ut')
    (fun R _ => by
      rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, h.2.1, h'.2.1]) hz
  exact sub_eq_zero.1 this

/-- **The depth-tail vector is the sum of the entrance vectors over the class constants**, `κ = Σ_C
ṽ^C / B_C`, at a reducible critical system: probabilistic with critical mean matrix, no critical
class reaching another (NC) and every critical class branching (BR). -/
theorem IsDepthTailVector.eq_sum_entranceRight {F : MonotonePolySystem V}
    (hF : ReducibleCritical F) {u v : Set V → V → ℝ} {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ)
    {vt : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) :
    κ = ∑ C ∈ criticalClasses F, (classConstant F (u C) (v C))⁻¹ • vt C := by
  classical
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  by_cases hV : Nonempty V
  swap
  · exact funext fun R => (hV ⟨R⟩).elim
  set T : Set V := {R | ¬ ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C} with hT
  have hρT : spectralRadius ℂ ((Matrix.blockOn F.meanMatrix T).map Complex.ofReal) < 1 :=
    spectralRadius_blockOn_notReach_lt_one F.meanMatrix_nonneg hF.radius.le
      fun C hC c hc hcT => hcT ⟨C, hC, hc⟩
  set S : V → ℝ := ∑ C ∈ criticalClasses F, (classConstant F (u C) (v C))⁻¹ • vt C with hS
  have hSfix : F.meanMatrix *ᵥ S = S := by
    rw [hS, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Matrix.mulVec_smul, (hvt C (hmem C hC)).2.1]
  have hSC : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C,
      S R = v C R / classConstant F (u C) (v C) := by
    intro C hC R hR
    have hCm : C ∈ criticalClasses F := by simpa [criticalClasses] using hC
    rw [hS, Finset.sum_apply, Finset.sum_eq_single C]
    · simp [(hvt C hC).2.2.1 R hR, div_eq_inv_mul]
    · intro C' hC' hne
      have h0 := (hvt C' (hmem C' hC')).2.2.2 R fun c hc hr =>
        hF.noCriticalReach C C' hC (hmem C' hC') (Ne.symm hne) R hR c hc hr
      simp [h0]
    · exact fun h => (h hCm).elim
  have hd := eq_zero_of_fixed_aux hρT (d := κ - S)
    (fun R _ => by rw [Matrix.mulVec_sub, hκ.fixed, hSfix])
    (fun R hR => by
      have : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C := by by_contra hn; exact hR hn
      obtain ⟨C, hC, hRC⟩ := this
      simp only [Pi.sub_apply, hκ.on_class C hC R hRC, hSC C hC R hRC, sub_self])
  exact sub_eq_zero.1 hd

end PricedGrammars.DepthTail
