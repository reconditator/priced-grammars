/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock

/-!
# The size constant, a recursion along the heights

Let `𝔉` be a polynomial system that finishes, `M` its mean matrix, `h` the critical height of a rule
and `(u, v)` a Perron pair of each critical class. The size constant `c` is a vector on the rules
fixed by a recursion from height zero up. At height zero it solves `c = 1 + M c` on the rules of
height zero. On a critical class `C` of height `k` it is `v` times the square root of `u · f / B_C`,
where `B_C = ½ u · 𝔉″(𝟙)[v, v]` is the class constant and `f` carries into `C`, by `M`, the values
of `c` at the rules of height `k − 1` outside `C`, plus one when `k = 1`. At a rule of height
`k ≥ 1` in no critical class it is `M c` over the rules of height `k`. The recursion has exactly one
solution, and it is positive.

## Main definitions

* `PricedGrammars.DepthTail.classForcing` — the vector `f` of a critical class.
* `PricedGrammars.DepthTail.IsSizeConstant` — `c` solves the recursion.
* `PricedGrammars.DepthTail.IsSizeConstantAt` — `c` solves the recursion at one rule.
* `PricedGrammars.DepthTail.noncriticalLevel` — the rules of one height in no critical class.
* `PricedGrammars.DepthTail.levelForcing` — the constant term of the affine equation on them.

## Main results

Both for a system that finishes (`leastSolution = 1`); the second with a Perron pair at every
critical class.

* `PricedGrammars.DepthTail.classConstant_pos_of_leastSolution_eq_one` — `B_C > 0` at a Perron pair
  of a critical class `C`.
* `PricedGrammars.DepthTail.exists_isSizeConstant` — the recursion has exactly one solution, and it
  is positive at every rule.

## Modeling decisions

* The Perron pairs are arguments `u v : Set V → V → ℝ`, constrained by `IsPerronFamily` where a
  statement needs it. The recursion does not change under positive factors on `u C` and `v C`
  (`isSizeConstant_smul_iff`).
* "Of height `k − 1`" is written `ruleHeight S + 1 = classHeight C`, without subtraction in `ℕ`.
* The quotient by `B_C` and the square root are total: the class formula gives `0` where `B_C = 0`
  or the quotient is negative. At a Perron pair in a system that finishes neither happens
  (`mul_sqrt_classForcing_div_classConstant_pos`, for `c` positive one height below).
* `u · f` is the sum over all rules; `u C` vanishes off `C` for a Perron pair, so it is the sum over
  the class.

## Scope

* The solution is not computed in closed form.
* That `c` is the constant of the size law is not proved here.

## Tags

critical class, Perron vector, recursion, square root, size law
-/

@[expose] public section

open Matrix

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V)

open scoped Classical in
/-- The **forcing vector** of a critical class `C` of height `k`:
`f_T = [k = 1] + Σ_{S ∉ C, h(S) = k − 1} M(T, S) c_S`. JUNK VALUE: `0` at a set `C` that is not a
critical class. -/
def classForcing (C : Set V) (c : V → ℝ) (T : V) : ℝ :=
  (if classHeight F.meanMatrix C = 1 then 1 else 0) +
    ∑ S, if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then
      F.meanMatrix T S * c S else 0

/-- `c` **solves the recursion of the size constant** at the Perron pairs `(u C, v C)` of the
critical classes; that these are Perron pairs is not part of the definition. Here `M` is the mean
matrix, `h` the critical height of a rule, `f` the forcing vector of `C` at `c` and `B_C` the class
constant of `C` at its pair. JUNK VALUE: the class formula gives `0` where `B_C = 0` or the quotient
`u · f / B_C` is negative. -/
structure IsSizeConstant (u v : Set V → V → ℝ) (c : V → ℝ) : Prop where
  /-- At height zero: `c_R = 1 + Σ_{h(S) = 0} M(R, S) c_S`. -/
  height_zero : ∀ R, ruleHeight F.meanMatrix R = 0 →
    c R = 1 + ∑ S, if ruleHeight F.meanMatrix S = 0 then F.meanMatrix R S * c S else 0
  /-- On a critical class: `c_R = v_R √(u · f / B_C)`. -/
  on_class : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C,
    c R = v C R * √((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C))
  /-- At positive height in no critical class: `c_R = Σ_{h(S) = h(R)} M(R, S) c_S`. -/
  off_class : ∀ R, 1 ≤ ruleHeight F.meanMatrix R → (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) →
    c R = ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
      F.meanMatrix R S * c S else 0

variable {F}

omit [DecidableEq V] in
/-- The class constant scales as `B(a u, b v) = a b² B(u, v)`. -/
theorem classConstant_smul_smul (a b : ℝ) (u v : V → ℝ) :
    classConstant F (a • u) (b • v) = a * b ^ 2 * classConstant F u v := by
  rw [classConstant, classConstant, F.hessianOne_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- The recursion does not change when each `u C` and each `v C` is multiplied by a positive number,
so any normalisation of the Perron pairs may be used in it. -/
theorem isSizeConstant_smul_iff {a b : Set V → ℝ} (ha : ∀ C, 0 < a C) (hb : ∀ C, 0 < b C)
    {u v : Set V → V → ℝ} {c : V → ℝ} :
    IsSizeConstant F (fun C => a C • u C) (fun C => b C • v C) c ↔ IsSizeConstant F u v c := by
  have key : ∀ C R, (b C • v C) R * √(((a C • u C) ⬝ᵥ classForcing F C c) /
      classConstant F (a C • u C) (b C • v C)) =
      v C R * √((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C)) := fun C R => by
    have h1 : ((a C • u C) ⬝ᵥ classForcing F C c) / classConstant F (a C • u C) (b C • v C) =
        ((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C)) / b C ^ 2 := by
      rw [classConstant_smul_smul, smul_dotProduct, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ (ha C).ne', div_div, mul_comm (b C ^ 2)]
    rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hb C).le, Pi.smul_apply, smul_eq_mul]
    field_simp [(hb C).ne']
  constructor
  · intro h
    exact ⟨h.height_zero, fun C hC R hR => (h.on_class C hC R hR).trans (key C R), h.off_class⟩
  · intro h
    exact ⟨h.height_zero, fun C hC R hR => (h.on_class C hC R hR).trans (key C R).symm,
      h.off_class⟩

/-- In a system that finishes the class constant `B_C` of a critical class, at a Perron pair of the
class, is positive. -/
theorem classConstant_pos_of_leastSolution_eq_one (hF : F.leastSolution = 1) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) : 0 < classConstant F u v := by
  classical
  obtain ⟨hpos, hzero, -, -, -⟩ := huv
  obtain ⟨R, k, hk, h2⟩ := exists_two_le_restrict F C
    (MonotonePolySystem.exists_two_le_of_leastSolution_eq_one hF hC)
  have hu : ∀ R : C, 0 < u R := fun R => (hpos R R.2).1
  have hv : ∀ R : C, 0 < v R := fun R => (hpos R R.2).2
  have h : 0 < (fun R : C => u R) ⬝ᵥ (restrictSystem F C).hessianOne (fun R : C => v R) :=
    Finset.sum_pos' (fun S _ => mul_nonneg (hu S).le
      ((restrictSystem F C).hessianOne_nonneg (fun T => (hv T).le) S))
      ⟨R, Finset.mem_univ R, mul_pos (hu R) ((restrictSystem F C).hessianOne_pos hv hk h2)⟩
  rw [dot_hessianOne_restrict F C (fun i hi => (hzero i hi).1) (fun i hi => (hzero i hi).2)] at h
  unfold classConstant
  positivity

/-! ### The recursion at one rule -/

variable (F) in
/-- `c` solves the recursion **at the rule** `R`: the class formula `c_R = v_R √(u · f / B_C)` if
`R` lies in a critical class `C`, else `c_R = [h(R) = 0] + Σ_{h(S) = h(R)} M(R, S) c_S`. Here
`(u, v)` is the pair given at `C`, `f` the forcing vector of `C` at `c`, `B_C` the class constant of
`C` at that pair, `M` the mean matrix and `h` the critical height of a rule. JUNK VALUE: the class
formula gives `0` where `B_C = 0` or the quotient `u · f / B_C` is negative. -/
structure IsSizeConstantAt (u v : Set V → V → ℝ) (c : V → ℝ) (R : V) : Prop where
  /-- The class formula at a rule of a critical class. -/
  on_class : ∀ C, IsCriticalClass F.meanMatrix C → R ∈ C →
    c R = v C R * √((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C))
  /-- The linear equation at a rule in no critical class. -/
  off_class : (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) →
    c R = (if ruleHeight F.meanMatrix R = 0 then 1 else 0) +
      ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
        F.meanMatrix R S * c S else 0

/-- The recursion holds exactly when it holds at every rule. -/
theorem isSizeConstant_iff_forall {u v : Set V → V → ℝ} {c : V → ℝ} :
    IsSizeConstant F u v c ↔ ∀ R, IsSizeConstantAt F u v c R := by
  constructor
  · intro h R
    refine ⟨fun C hC hR => h.on_class C hC R hR, fun hR => ?_⟩
    rcases Nat.eq_zero_or_pos (ruleHeight F.meanMatrix R) with h0 | h0
    · rw [if_pos h0, h0]
      exact h.height_zero R h0
    · rw [if_neg h0.ne', zero_add]
      exact h.off_class R h0 hR
  · intro h
    refine ⟨fun R h0 => ?_, fun C hC R hR => (h R).on_class C hC hR, fun R h0 hR => ?_⟩
    · have := (h R).off_class fun C hC => notMem_of_ruleHeight_eq_zero F.meanMatrix_nonneg h0 hC
      rwa [if_pos h0, h0] at this
    · have := (h R).off_class hR
      rwa [if_neg (by omega), zero_add] at this

/-- The forcing vector of a class of height `k` depends on `c` only through its values at the rules
of height `k − 1`. -/
theorem classForcing_congr {C : Set V} {c c' : V → ℝ}
    (h : ∀ S, ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C → c S = c' S) :
    classForcing F C c = classForcing F C c' := by
  funext T
  unfold classForcing
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · rw [h S hS.2]
  · rfl

/-- If `c` solves the recursion at `R` and `c'` agrees with `c` at every rule of height at most that
of `R`, then `c'` solves the recursion at `R`. -/
theorem IsSizeConstantAt.congr {u v : Set V → V → ℝ} {c c' : V → ℝ} {R : V}
    (hc : IsSizeConstantAt F u v c R)
    (h : ∀ S, ruleHeight F.meanMatrix S ≤ ruleHeight F.meanMatrix R → c S = c' S) :
    IsSizeConstantAt F u v c' R := by
  refine ⟨fun C hC hR => ?_, fun hR => ?_⟩
  · have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR
    rw [← h R le_rfl, hc.on_class C hC hR,
      classForcing_congr (c := c) (c' := c') fun S hS => h S (by omega)]
  · rw [← h R le_rfl, hc.off_class hR]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [h S hS.le]
    · rfl

/-! ### Positivity -/

/-- In a system that finishes, the class formula at a rule of a critical class of height `k`, for a
Perron pair of the class, is positive if `c` is positive at the rules of height `k − 1`. -/
theorem mul_sqrt_classForcing_div_classConstant_pos (hF : F.leastSolution = 1) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) {c : V → ℝ}
    (hc : ∀ S, ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C → 0 < c S) {R : V}
    (hR : R ∈ C) : 0 < v R * √((u ⬝ᵥ classForcing F C c) / classConstant F u v) := by
  classical
  have hB := classConstant_pos_of_leastSolution_eq_one hF hC huv
  have hterm : ∀ T S, 0 ≤ (if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C
      then F.meanMatrix T S * c S else 0) := fun T S => by
    split_ifs with h
    · exact mul_nonneg (F.meanMatrix_nonneg T S) (hc S h.2).le
    · exact le_rfl
  have hu0 : ∀ T, 0 ≤ u T := fun T => by
    by_cases hT : T ∈ C
    · exact (huv.1 T hT).1.le
    · exact (huv.2.1 T hT).1.ge
  have hf0 : ∀ T, 0 ≤ classForcing F C c T := fun T =>
    add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun S _ => hterm T S)
  have hex : ∃ T ∈ C, 0 < classForcing F C c T := by
    rcases (one_le_classHeight F.meanMatrix_nonneg hC).eq_or_lt with h1 | h1
    · refine ⟨R, hR, add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun S _ => hterm R S)⟩
      rw [if_pos h1.symm]
      exact one_pos
    · obtain ⟨T, hT, S, hS, hTS, hh⟩ := exists_exit_ruleHeight F.meanMatrix_nonneg hC h1
      refine ⟨T, hT, add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num)
        (Finset.sum_pos' (fun S _ => hterm T S) ⟨S, Finset.mem_univ S, ?_⟩)⟩
      rw [if_pos ⟨hS, hh⟩]
      exact mul_pos hTS (hc S hh)
  obtain ⟨T, hT, hfT⟩ := hex
  have hdot : 0 < u ⬝ᵥ classForcing F C c :=
    Finset.sum_pos' (fun S _ => mul_nonneg (hu0 S) (hf0 S))
      ⟨T, Finset.mem_univ T, mul_pos (huv.1 T hT).1 hfT⟩
  exact mul_pos (huv.1 R hR).2 (Real.sqrt_pos.2 (div_pos hdot hB))

/-- A nonnegative solution of the recursion at the height `k` that is positive on the critical
classes of height `k` is positive at every rule of height `k`. -/
theorem pos_of_isSizeConstantAt {u v : Set V → V → ℝ} {c : V → ℝ} {k : ℕ}
    (hc : ∀ R, ruleHeight F.meanMatrix R = k → IsSizeConstantAt F u v c R)
    (h0 : ∀ R, ruleHeight F.meanMatrix R = k → 0 ≤ c R)
    (hcl : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ruleHeight F.meanMatrix R = k → 0 < c R)
    {R : V} (hR : ruleHeight F.meanMatrix R = k) : 0 < c R := by
  by_cases hRC : ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C
  swap
  · push Not at hRC
    obtain ⟨C, hC, hRC⟩ := hRC
    exact hcl C hC R hRC hR
  have hterm : ∀ T S, 0 ≤ (if ruleHeight F.meanMatrix S = k then F.meanMatrix T S * c S else 0) :=
    fun T S => by
      split_ifs with h
      · exact mul_nonneg (F.meanMatrix_nonneg T S) (h0 S h)
      · exact le_rfl
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [(hc R hR).off_class hRC, if_pos (hR.trans hk), hR]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun S _ => hterm R S)
  · obtain ⟨b, i, -, hb0, hb, hbh, hbC, C, hC, hiC⟩ :=
      exists_path_ruleHeight F.meanMatrix_nonneg (hR.symm ▸ hk : 1 ≤ ruleHeight F.meanMatrix R) hRC
    have main : ∀ j ≤ i, 0 < c (b (i - j)) := by
      intro j
      induction j with
      | zero => exact fun _ => hcl C hC _ hiC ((hbh i le_rfl).trans hR)
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have e : i - (j + 1) + 1 = i - j := by omega
        have h2 := hb (i - (j + 1)) (by omega)
        rw [e] at h2
        have h3 := (hbh (i - (j + 1)) (by omega)).trans hR
        rw [(hc _ h3).off_class (hbC _ (by omega)), h3]
        refine add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num)
          (Finset.sum_pos' (fun S _ => hterm _ S) ⟨b (i - j), Finset.mem_univ _, ?_⟩)
        rw [if_pos ((hbh _ (by omega)).trans hR)]
        exact mul_pos h2 h1
    have := main i le_rfl
    rwa [Nat.sub_self, hb0] at this

/-! ### The rules of one height in no critical class -/

/-- The rules of height `k` in no critical class. -/
def noncriticalLevel (M : Matrix V V ℝ) (k : ℕ) : Set V :=
  {R | ruleHeight M R = k ∧ ∀ C, IsCriticalClass M C → R ∉ C}

/-- A rule of height `k` outside the noncritical level lies in a critical class. -/
theorem exists_mem_of_notMem_noncriticalLevel {k : ℕ} {S : V}
    (hS : ruleHeight F.meanMatrix S = k) (hSN : S ∉ noncriticalLevel F.meanMatrix k) :
    ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
  by_contra hne
  push Not at hne
  exact hSN ⟨hS, hne⟩

open scoped Classical in
variable (F) in
/-- The constant term of the linear equation on the rules of height `k` in no critical class:
`[k = 0] + Σ_S M(R, S) c_S` over the rules `S` of height `k` in a critical class. It is zero at a
rule `R` that is not one of those of height `k` in no critical class. -/
def levelForcing (k : ℕ) (c : V → ℝ) (R : V) : ℝ :=
  if R ∈ noncriticalLevel F.meanMatrix k then (if k = 0 then 1 else 0) +
    ∑ S, if ruleHeight F.meanMatrix S = k ∧ S ∉ noncriticalLevel F.meanMatrix k then
      F.meanMatrix R S * c S else 0
  else 0

open scoped Classical in
/-- On the rules of height `k` in no critical class the recursion is the affine equation of their
block, with constant term `levelForcing F k c`. -/
theorem levelForcing_add_blockOn_apply (k : ℕ) (c : V → ℝ) {R : V}
    (hR : R ∈ noncriticalLevel F.meanMatrix k) :
    (levelForcing F k c + blockOn F.meanMatrix (noncriticalLevel F.meanMatrix k) *ᵥ
      (noncriticalLevel F.meanMatrix k).indicator c) R =
    (if ruleHeight F.meanMatrix R = 0 then 1 else 0) +
      ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
        F.meanMatrix R S * c S else 0 := by
  rw [Pi.add_apply, levelForcing, if_pos hR, hR.1, add_assoc]
  congr 1
  rw [mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ noncriticalLevel F.meanMatrix k
  · rw [blockOn_of_mem hR hS, Set.indicator_of_mem hS, if_neg fun h => h.2 hS, if_pos hS.1,
      zero_add]
  · rw [blockOn_of_notMem_right hS, zero_mul, add_zero]
    simp only [hS, not_false_eq_true, and_true]

/-- A solution of the recursion at height `k`, restricted to the rules of height `k` in no critical
class, solves the affine equation. -/
theorem indicator_eq_levelForcing_add {u v : Set V → V → ℝ} {c : V → ℝ} {k : ℕ}
    (hc : ∀ R, ruleHeight F.meanMatrix R = k → IsSizeConstantAt F u v c R) :
    (noncriticalLevel F.meanMatrix k).indicator c = levelForcing F k c +
      blockOn F.meanMatrix (noncriticalLevel F.meanMatrix k) *ᵥ
        (noncriticalLevel F.meanMatrix k).indicator c := by
  classical
  funext R
  by_cases hR : R ∈ noncriticalLevel F.meanMatrix k
  · rw [levelForcing_add_blockOn_apply k c hR, Set.indicator_of_mem hR]
    exact (hc R hR.1).off_class hR.2
  · rw [Set.indicator_of_notMem hR, Pi.add_apply, levelForcing, if_neg hR, zero_add, mulVec,
      dotProduct]
    exact (Finset.sum_eq_zero fun S _ => by rw [blockOn_of_notMem_left hR, zero_mul]).symm

/-- The constant term reads `c` at the rules of height `k` in a critical class only. -/
theorem levelForcing_congr {k : ℕ} {c c' : V → ℝ}
    (h : ∀ C, IsCriticalClass F.meanMatrix C → ∀ S ∈ C, ruleHeight F.meanMatrix S = k →
      c S = c' S) : levelForcing F k c = levelForcing F k c' := by
  classical
  funext R
  unfold levelForcing
  congr 2
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · have : ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
      by_contra hne
      push Not at hne
      exact hS.2 ⟨hS.1, hne⟩
    obtain ⟨C, hC, hSC⟩ := this
    rw [h C hC S hSC hS.1]
  · rfl

/-! ### One height of the recursion -/

/-- In a system that finishes, two solutions of the recursion at height `k`, the first nonnegative
at height `k`, that agree below height `k` agree at height `k`. -/
theorem eq_of_isSizeConstantAt (hF : F.leastSolution = 1) {u v : Set V → V → ℝ} {c c' : V → ℝ}
    {k : ℕ} (hc : ∀ R, ruleHeight F.meanMatrix R = k → IsSizeConstantAt F u v c R ∧ 0 ≤ c R)
    (hc' : ∀ R, ruleHeight F.meanMatrix R = k → IsSizeConstantAt F u v c' R)
    (h : ∀ S, ruleHeight F.meanMatrix S < k → c' S = c S) {R : V}
    (hR : ruleHeight F.meanMatrix R = k) : c' R = c R := by
  classical
  have hcl : ∀ C, IsCriticalClass F.meanMatrix C → ∀ S ∈ C, ruleHeight F.meanMatrix S = k →
      c' S = c S := fun C hC S hS hSk => by
    have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hS
    rw [(hc' S hSk).on_class C hC hS, (hc S hSk).1.on_class C hC hS,
      classForcing_congr (c := c') (c' := c) fun T hT => h T (by omega)]
  by_cases hRN : R ∈ noncriticalLevel F.meanMatrix k
  · have he : ∀ S, 0 ≤ levelForcing F k c S := fun S => by
      unfold levelForcing
      split_ifs <;> first
        | exact le_rfl
        | refine add_nonneg (by norm_num) (Finset.sum_nonneg fun T _ => ?_)
          split_ifs with hT
          · exact mul_nonneg (F.meanMatrix_nonneg _ _) (hc T hT.1).2
          · exact le_rfl
    obtain ⟨x, -, -, hx⟩ := MonotonePolySystem.exists_affine_blockOn hF
      (N := noncriticalLevel F.meanMatrix k) (fun C hC S hS hSN => hSN.2 C hC hS) he
    have h1 := hx _ (indicator_eq_levelForcing_add fun S hS => (hc S hS).1)
    have h2 := hx ((noncriticalLevel F.meanMatrix k).indicator c')
      (by rw [← levelForcing_congr hcl]; exact indicator_eq_levelForcing_add hc')
    have h3 := congrFun (h2.trans h1.symm) R
    rwa [Set.indicator_of_mem hRN, Set.indicator_of_mem hRN] at h3
  · have : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C := by
      by_contra hne
      push Not at hne
      exact hRN ⟨hR, hne⟩
    obtain ⟨C, hC, hRC⟩ := this
    exact hcl C hC R hRC hR

/-- **The class step.** In a system that finishes, with a Perron pair at every critical class, let
`c` be positive below height `k`. There is a vector `g` that is positive and given by the class
formula at every rule of height `k` in a critical class. -/
theorem exists_class_step (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c : V → ℝ} {k : ℕ}
    (hc : ∀ S, ruleHeight F.meanMatrix S < k → 0 < c S) :
    ∃ g : V → ℝ, ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ruleHeight F.meanMatrix R = k →
      g R = v C R * √((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C)) ∧ 0 < g R := by
  have : ∀ R, ∃ y : ℝ, ∀ C, IsCriticalClass F.meanMatrix C → R ∈ C →
      ruleHeight F.meanMatrix R = k →
      y = v C R * √((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C)) ∧ 0 < y := by
    intro R
    by_cases h : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C
    · obtain ⟨C, hC, hR⟩ := h
      refine ⟨v C R * √((u C ⬝ᵥ classForcing F C c) / classConstant F (u C) (v C)),
        fun C' hC' hR' hk => ?_⟩
      obtain rfl := IsClass.eq_of_mem hC.1 hC'.1 hR hR'
      have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR
      exact ⟨rfl, mul_sqrt_classForcing_div_classConstant_pos hF hC (huv C hC)
        (fun S hS => hc S (by omega)) hR⟩
    · exact ⟨0, fun C hC hR => absurd ⟨C, hC, hR⟩ h⟩
  choose g hg using this
  exact ⟨g, fun C hC R hR hk => hg R C hC hR hk⟩

/-- **One height of the recursion.** In a system that finishes, with a Perron pair at every critical
class, let `c` be positive below height `k`. There is `c'`, equal to `c` below height `k`, that
solves the recursion at every rule of height `k` and is positive there. -/
theorem exists_level_step (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c : V → ℝ} {k : ℕ}
    (hc : ∀ S, ruleHeight F.meanMatrix S < k → 0 < c S) :
    ∃ c' : V → ℝ, (∀ S, ruleHeight F.meanMatrix S < k → c' S = c S) ∧
      ∀ R, ruleHeight F.meanMatrix R = k → IsSizeConstantAt F u v c' R ∧ 0 < c' R := by
  classical
  obtain ⟨g, hg⟩ := exists_class_step hF huv hc
  have hmem : ∀ S, ruleHeight F.meanMatrix S = k → S ∉ noncriticalLevel F.meanMatrix k →
      ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := fun S hS hSN => by
    by_contra hne
    push Not at hne
    exact hSN ⟨hS, hne⟩
  have he : ∀ S, 0 ≤ levelForcing F k g S := fun S => by
    unfold levelForcing
    split_ifs <;> first
      | exact le_rfl
      | refine add_nonneg (by norm_num) (Finset.sum_nonneg fun T _ => ?_)
        split_ifs with hT
        · obtain ⟨C, hC, hTC⟩ := hmem T hT.1 hT.2
          exact mul_nonneg (F.meanMatrix_nonneg _ _) (hg C hC T hTC hT.1).2.le
        · exact le_rfl
  obtain ⟨x, hx0, hx, -⟩ := MonotonePolySystem.exists_affine_blockOn hF
    (N := noncriticalLevel F.meanMatrix k) (fun C hC S hS hSN => hSN.2 C hC hS) he
  set c' : V → ℝ := fun R => if ruleHeight F.meanMatrix R = k then
    (if R ∈ noncriticalLevel F.meanMatrix k then x R else g R) else c R with hc'
  have hlow : ∀ S, ruleHeight F.meanMatrix S < k → c' S = c S := fun S hS => if_neg hS.ne
  have hN : ∀ R ∈ noncriticalLevel F.meanMatrix k, c' R = x R := fun R hR => by
    rw [hc']
    simp only [if_pos hR.1, if_pos hR]
  have hK : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ruleHeight F.meanMatrix R = k →
      c' R = g R := fun C hC R hR hk => by
    rw [hc']
    simp only [if_pos hk, if_neg fun h : R ∈ noncriticalLevel F.meanMatrix k => h.2 C hC hR]
  have hxoff : ∀ R, R ∉ noncriticalLevel F.meanMatrix k → x R = 0 := fun R hR => by
    rw [hx, Pi.add_apply, levelForcing, if_neg hR, zero_add, mulVec, dotProduct]
    exact Finset.sum_eq_zero fun S _ => by rw [blockOn_of_notMem_left hR, zero_mul]
  have hind : (noncriticalLevel F.meanMatrix k).indicator c' = x := by
    funext R
    by_cases hR : R ∈ noncriticalLevel F.meanMatrix k
    · rw [Set.indicator_of_mem hR, hN R hR]
    · rw [Set.indicator_of_notMem hR, hxoff R hR]
  have hat : ∀ R, ruleHeight F.meanMatrix R = k → IsSizeConstantAt F u v c' R := by
    refine fun R hR => ⟨fun C hC hRC => ?_, fun hRC => ?_⟩
    · have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hRC
      rw [hK C hC R hRC hR, (hg C hC R hRC hR).1,
        classForcing_congr (c := c') (c' := c) fun T hT => hlow T (by omega)]
    · have hRN : R ∈ noncriticalLevel F.meanMatrix k := ⟨hR, hRC⟩
      rw [← levelForcing_add_blockOn_apply k c' hRN, hind, levelForcing_congr hK, ← hx, hN R hRN]
  have hpos : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ruleHeight F.meanMatrix R = k →
      0 < c' R := fun C hC R hR hk => (hK C hC R hR hk).symm ▸ (hg C hC R hR hk).2
  refine ⟨c', hlow, fun R hR => ⟨hat R hR, pos_of_isSizeConstantAt hat (fun S hS => ?_) hpos hR⟩⟩
  by_cases hSN : S ∈ noncriticalLevel F.meanMatrix k
  · exact (hN S hSN).symm ▸ hx0 S
  · obtain ⟨C, hC, hSC⟩ := hmem S hS hSN
    exact (hpos C hC S hSC hS).le

/-- In a system that finishes, with a Perron pair at every critical class, for every `k` there is a
vector that solves the recursion and is positive at every rule of height below `k`. -/
theorem exists_isSizeConstantAt_lt (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) (k : ℕ) :
    ∃ c : V → ℝ, ∀ R, ruleHeight F.meanMatrix R < k → IsSizeConstantAt F u v c R ∧ 0 < c R := by
  induction k with
  | zero => exact ⟨0, fun R hR => absurd hR (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hlow, hlev⟩ := exists_level_step hF huv fun S hS => (hc S hS).2
    refine ⟨c', fun R hR => ?_⟩
    rcases (Nat.lt_succ_iff.1 hR).eq_or_lt with h | h
    · exact hlev R h
    · exact ⟨(hc R h).1.congr fun S hS => (hlow S (hS.trans_lt h)).symm,
        (hlow R h).symm ▸ (hc R h).2⟩

/-- **The size constant exists, is unique and is positive.** In a system that finishes, with a
Perron pair at every critical class, the recursion has exactly one solution, and it is positive at
every rule. -/
theorem exists_isSizeConstant (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) :
    ∃ c : V → ℝ, IsSizeConstant F u v c ∧ (∀ R, 0 < c R) ∧
      ∀ c' : V → ℝ, IsSizeConstant F u v c' → c' = c := by
  obtain ⟨c, hc⟩ := exists_isSizeConstantAt_lt hF huv
    (Finset.univ.sup (ruleHeight F.meanMatrix) + 1)
  replace hc : ∀ R, IsSizeConstantAt F u v c R ∧ 0 < c R := fun R =>
    hc R (Nat.lt_succ_iff.2 (Finset.le_sup (Finset.mem_univ R)))
  refine ⟨c, isSizeConstant_iff_forall.2 fun R => (hc R).1, fun R => (hc R).2, fun c' hc' => ?_⟩
  have hall : ∀ k R, ruleHeight F.meanMatrix R = k → c' R = c R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      exact fun R hR => eq_of_isSizeConstantAt hF (fun S _ => ⟨(hc S).1, (hc S).2.le⟩)
        (fun S _ => isSizeConstant_iff_forall.1 hc' S) (fun S hS => ih _ hS S rfl) hR
  exact funext fun R => hall _ R rfl

end PricedGrammars.DepthTail
