/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstant
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries

/-!
# Recursions along the critical heights

Let `𝔉` be a polynomial system that finishes and `M` its mean matrix, and let `h(R)` be the critical
height of the rule `R`. A vector on the rules can be fixed from critical height zero up: on a
critical class by a value read from the rules lower than the class, times the right Perron vector of
the class, and at every other rule by the linear equation
`x_R = [h(R) = 0] e_R + Σ_{h(S) = h(R)} M(R, S) x_S`. For nonnegative data such a recursion has
exactly one solution. Two instances are the charge constant, the limit of one minus the transform of
a total charge over its order as the scale tends to zero
(`PricedGrammars.DepthTail.tendsto_div_rpow_of_isChargeConstant`), and the solved-charge amplitude,
the constant of the order at which the weighted transforms of a second charge grow along the tilt by
a charge (`PricedGrammars.DepthTail.tendsto_rpow_mul_of_isSolvedChargeAmplitude`).

## Main definitions

* `PricedGrammars.DepthTail.IsHeightRecursion` — the recursion with the values `e` at critical
  height zero and the class values `Φ`.
* `PricedGrammars.DepthTail.ReadsLowerHeights` — the class values read a vector at the rules lower
  than the class only.
* `PricedGrammars.DepthTail.chargeForcing` — the charge forcing of a critical class at a charge
  source `d`.
* `PricedGrammars.DepthTail.IsChargeConstant` — the recursion of the charge constant.
* `PricedGrammars.DepthTail.IsSolvedChargeAmplitude` — the recursion of the solved-charge amplitude.
* `MonotonePolySystem.chargeConstant`, `MonotonePolySystem.solvedChargeAmplitude` — the two
  solutions.

## Main results

All for a system that finishes (`leastSolution = 1`), with a Perron pair at every critical class
where one is named.

* `PricedGrammars.DepthTail.existsUnique_isHeightRecursion` — one solution, and it is nonnegative,
  for nonnegative data and class values that read the lower rules only.
* `PricedGrammars.DepthTail.existsUnique_isChargeConstant`,
  `PricedGrammars.DepthTail.existsUnique_isSolvedChargeAmplitude` — the two instances, at a
  nonnegative charge source and, for the second, a nonnegative vector `c`.
* `PricedGrammars.DepthTail.IsChargeConstant.pos`,
  `PricedGrammars.DepthTail.IsSolvedChargeAmplitude.pos` — positivity at every rule, at a charge
  source positive at every rule and, for the second, a vector `c` positive at every rule.
* `PricedGrammars.DepthTail.isSizeConstant_iff_isChargeConstant` — at the charge source `1` the
  charge constant is the size constant.
* `PricedGrammars.DepthTail.IsChargeConstant.isSolvedChargeAmplitude` — over the charge constant of
  its own positive charge source the solved-charge amplitude is `2^{−h(R)}` times the charge
  constant.
* `MonotonePolySystem.isChargeConstant_chargeConstant`,
  `MonotonePolySystem.isSolvedChargeAmplitude_solvedChargeAmplitude` — the two solutions do not
  depend on the Perron pairs.

## Modeling decisions

* The charge source `d` is a vector on the rules, the expected charge of the production used at the
  rule.
* The class value of the solved-charge amplitude divides by `2 (u · c) B`, with `u · v = 1`: on a
  class the charge constant satisfies `c = (u · c) v`. The vector `c` is an argument; the statements
  ask only its sign, and the one use is the charge constant of the charge that tilts.
* A system that finishes is one with `leastSolution = 1`. The predicates are stated for every
  system.

## Scope

* No limit theorem is proved here, and no closed formula for either solution.

## Tags

critical class, critical height, Perron vector, recursion
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V)

/-! ### The general recursion -/

/-- `c` solves the **recursion along the critical heights** with the values `e` at critical height
zero and the class values `Φ`: `c_R = v_C(R) Φ_C(c)` at a rule of a critical class `C`, and at any
other rule `c_R = [h(R) = 0] e_R + Σ_{h(S) = h(R)} M(R, S) c_S`. Here `M` is the mean matrix, `h`
the critical height of a rule and `v_C` the vector given at `C`, of which nothing is asked. -/
structure IsHeightRecursion (v : Set V → V → ℝ) (e : V → ℝ) (Φ : Set V → (V → ℝ) → ℝ)
    (c : V → ℝ) : Prop where
  /-- The class value at a rule of a critical class. -/
  on_class : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, c R = v C R * Φ C c
  /-- The linear equation at a rule in no critical class. -/
  off_class : ∀ R, (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) →
    c R = (if ruleHeight F.meanMatrix R = 0 then e R else 0) +
      ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
        F.meanMatrix R S * c S else 0

/-- The class values read a vector at the rules lower than the class only. -/
def ReadsLowerHeights (Φ : Set V → (V → ℝ) → ℝ) : Prop :=
  ∀ C, IsCriticalClass F.meanMatrix C → ∀ c c' : V → ℝ,
    (∀ S, ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → c S = c' S) → Φ C c = Φ C c'

variable {F}

open scoped Classical in
/-- At every rule `R`, the sum of the row of `R` over the rules of critical height `k` splits into
the rules of that height that lie in a critical class and those that lie in none. -/
theorem sum_ite_ruleHeight_eq (c : V → ℝ) (R : V) (k : ℕ) :
    (∑ S, if ruleHeight F.meanMatrix S = k then F.meanMatrix R S * c S else 0) =
      (∑ S, if ruleHeight F.meanMatrix S = k ∧ S ∉ noncriticalLevel F.meanMatrix k then
        F.meanMatrix R S * c S else 0) +
      (F.meanMatrix *ᵥ (noncriticalLevel F.meanMatrix k).indicator c) R := by
  rw [mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ noncriticalLevel F.meanMatrix k
  · rw [Set.indicator_of_mem hS, if_pos hS.1, if_neg fun h => h.2 hS, zero_add]
  · rw [Set.indicator_of_notMem hS, mul_zero, add_zero]
    simp only [hS, not_false_eq_true, and_true]

/-- **Two solutions agree.** In a system that finishes the recursion has at most one solution when
the class values read the lower rules only. -/
theorem IsHeightRecursion.eq (hF : F.leastSolution = 1) {v : Set V → V → ℝ} {e : V → ℝ}
    {Φ : Set V → (V → ℝ) → ℝ} (hΦ : ReadsLowerHeights F Φ) {c c' : V → ℝ}
    (hc : IsHeightRecursion F v e Φ c) (hc' : IsHeightRecursion F v e Φ c') : c = c' := by
  classical
  have hall : ∀ k R, ruleHeight F.meanMatrix R = k → c R = c' R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hcl : ∀ C, IsCriticalClass F.meanMatrix C → ∀ S ∈ C, ruleHeight F.meanMatrix S = k →
          c S = c' S := fun C hC S hS hSk => by
        have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hS
        rw [hc.on_class C hC S hS, hc'.on_class C hC S hS,
          hΦ C hC c c' fun T hT => ih _ (by omega) T rfl]
      intro R hR
      by_cases hRN : R ∈ noncriticalLevel F.meanMatrix k
      swap
      · obtain ⟨C, hC, hRC⟩ := exists_mem_of_notMem_noncriticalLevel hR hRN
        exact hcl C hC R hRC hR
      set N := noncriticalLevel F.meanMatrix k with hN
      set w := N.indicator (c - c') with hw
      have hfix : blockOn F.meanMatrix N *ᵥ w = w := by
        funext S
        by_cases hS : S ∈ N
        · rw [hw, Matrix.blockOn_mulVec_indicator_of_mem _ hS]
          have h1 := hc.off_class S hS.2
          have h2 := hc'.off_class S hS.2
          rw [hS.1, sum_ite_ruleHeight_eq] at h1 h2
          have h3 : (∑ T, if ruleHeight F.meanMatrix T = k ∧ T ∉ N then
              F.meanMatrix S T * c T else 0) =
              ∑ T, if ruleHeight F.meanMatrix T = k ∧ T ∉ N then F.meanMatrix S T * c' T else 0 :=
            Finset.sum_congr rfl fun T _ => by
              split_ifs with hT
              · obtain ⟨C, hC, hTC⟩ := exists_mem_of_notMem_noncriticalLevel hT.1 hT.2
                rw [hcl C hC T hTC hT.1]
              · rfl
          rw [h3] at h1
          rw [show N.indicator (c - c') = N.indicator c - N.indicator c' from
            Set.indicator_sub N c c', mulVec_sub, Pi.sub_apply, Pi.sub_apply,
            Set.indicator_of_mem hS, Set.indicator_of_mem hS]
          linarith
        · rw [hw, Set.indicator_of_notMem hS, mulVec, dotProduct]
          exact Finset.sum_eq_zero fun T _ => by rw [blockOn_of_notMem_left hS, zero_mul]
      have hu := MonotonePolySystem.isUnit_one_sub_blockOn hF (N := N)
        fun C hC S hS hSN => hSN.2 C hC hS
      have h0 : (1 - blockOn F.meanMatrix N) *ᵥ w = 0 := by
        rw [sub_mulVec, one_mulVec, hfix, sub_self]
      have hw0 : w = 0 := Matrix.mulVec_injective_of_isUnit hu (h0.trans (mulVec_zero _).symm)
      have := congrFun hw0 R
      rw [hw, Set.indicator_of_mem hRN, Pi.sub_apply, Pi.zero_apply] at this
      linarith
  exact funext fun R => hall _ R rfl

/-- One level of the recursion: a nonnegative vector `c` can be changed at the rules of height `k`
only, to a nonnegative vector that satisfies the equations of the recursion there, the class values
read at `c`. Here the system finishes, `e ≥ 0`, and for every critical class `C` the vector `v C` is
nonnegative on `C` and the class value at a nonnegative vector is nonnegative. -/
theorem exists_isHeightRecursion_level (hF : F.leastSolution = 1) {v : Set V → V → ℝ}
    {e : V → ℝ} {Φ : Set V → (V → ℝ) → ℝ}
    (hv : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, 0 ≤ v C R) (he : ∀ R, 0 ≤ e R)
    (hΦ0 : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c : V → ℝ, (∀ S, 0 ≤ c S) → 0 ≤ Φ C c)
    {c : V → ℝ} (hc : ∀ S, 0 ≤ c S) (k : ℕ) :
    ∃ c' : V → ℝ, (∀ S, 0 ≤ c' S) ∧ (∀ S, ruleHeight F.meanMatrix S ≠ k → c' S = c S) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ruleHeight F.meanMatrix R = k →
        c' R = v C R * Φ C c) ∧
      ∀ R ∈ noncriticalLevel F.meanMatrix k,
        c' R = (if ruleHeight F.meanMatrix R = 0 then e R else 0) +
          ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
            F.meanMatrix R S * c' S else 0 := by
  classical
  set N := noncriticalLevel F.meanMatrix k with hN
  have hg : ∀ R, ∃ y : ℝ, 0 ≤ y ∧ ∀ C, IsCriticalClass F.meanMatrix C → R ∈ C →
      y = v C R * Φ C c := fun R => by
    by_cases h : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C
    · obtain ⟨C, hC, hR⟩ := h
      refine ⟨v C R * Φ C c, mul_nonneg (hv C hC R hR) (hΦ0 C hC c hc), fun C' hC' hR' => ?_⟩
      obtain rfl := IsClass.eq_of_mem hC.1 hC'.1 hR hR'
      rfl
    · exact ⟨0, le_rfl, fun C hC hR => absurd ⟨C, hC, hR⟩ h⟩
  choose g hg0 hg using hg
  set s : V → ℝ := fun R => if R ∈ N then (if ruleHeight F.meanMatrix R = 0 then e R else 0) +
    ∑ S, if ruleHeight F.meanMatrix S = k ∧ S ∉ N then F.meanMatrix R S * g S else 0 else 0 with hs
  have hs0 : ∀ R, 0 ≤ s R := fun R => by
    simp only [hs]
    split_ifs with h1 h2
    · exact add_nonneg (he R) (Finset.sum_nonneg fun S _ => by
        split_ifs
        · exact mul_nonneg (F.meanMatrix_nonneg _ _) (hg0 S)
        · exact le_rfl)
    · exact add_nonneg le_rfl (Finset.sum_nonneg fun S _ => by
        split_ifs
        · exact mul_nonneg (F.meanMatrix_nonneg _ _) (hg0 S)
        · exact le_rfl)
    · exact le_rfl
  obtain ⟨x, hx0, hx, -⟩ := MonotonePolySystem.exists_affine_blockOn hF (N := N)
    (fun C hC S hS hSN => hSN.2 C hC hS) hs0
  set c' : V → ℝ := fun R => if ruleHeight F.meanMatrix R = k then
    (if R ∈ N then x R else g R) else c R with hc'
  have hxN : ∀ R ∈ N, c' R = x R := fun R hR => by simp only [hc', if_pos hR.1, if_pos hR]
  have hxoff : ∀ R, R ∉ N → x R = 0 := fun R hR => by
    rw [hx, Pi.add_apply]
    simp only [hs, if_neg hR, zero_add, mulVec, dotProduct]
    exact Finset.sum_eq_zero fun S _ => by rw [blockOn_of_notMem_left hR, zero_mul]
  have hind : N.indicator c' = x := by
    funext R
    by_cases hR : R ∈ N
    · rw [Set.indicator_of_mem hR, hxN R hR]
    · rw [Set.indicator_of_notMem hR, hxoff R hR]
  have hgN : ∀ S, ruleHeight F.meanMatrix S = k → S ∉ N → c' S = g S := fun S h1 h2 => by
    simp only [hc', if_pos h1, if_neg h2]
  refine ⟨c', fun S => ?_, fun S hS => by simp only [hc', if_neg hS], fun C hC R hR hk => ?_,
    fun R hR => ?_⟩
  · simp only [hc']
    split_ifs
    exacts [hx0 S, hg0 S, hc S]
  · rw [hgN R hk fun h => h.2 C hC hR, hg R C hC hR]
  · rw [hR.1, sum_ite_ruleHeight_eq, ← hN, hind, hxN R hR, ← add_assoc]
    have h1 := congrFun hx R
    rw [Pi.add_apply, ← hind, Matrix.blockOn_mulVec_indicator_of_mem _ hR, hind] at h1
    rw [h1]
    congr 1
    simp only [hs, if_pos hR, hR.1]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [hgN S hS.1 hS.2]
    · rfl

/-- **The recursion has exactly one solution, and it is nonnegative**, in a system that finishes,
for nonnegative values at critical height zero and nonnegative class values that read the lower
rules only. Here the vector `v C` is nonnegative on every critical class `C`. -/
theorem existsUnique_isHeightRecursion (hF : F.leastSolution = 1) {v : Set V → V → ℝ}
    {e : V → ℝ} {Φ : Set V → (V → ℝ) → ℝ} (hΦ : ReadsLowerHeights F Φ)
    (hv : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, 0 ≤ v C R) (he : ∀ R, 0 ≤ e R)
    (hΦ0 : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c : V → ℝ, (∀ S, 0 ≤ c S) → 0 ≤ Φ C c) :
    ∃ c : V → ℝ, IsHeightRecursion F v e Φ c ∧ (∀ R, 0 ≤ c R) ∧
      ∀ c' : V → ℝ, IsHeightRecursion F v e Φ c' → c' = c := by
  classical
  have key : ∀ k : ℕ, ∃ c : V → ℝ, (∀ S, 0 ≤ c S) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ruleHeight F.meanMatrix R < k →
        c R = v C R * Φ C c) ∧
      ∀ R, ruleHeight F.meanMatrix R < k → (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) →
        c R = (if ruleHeight F.meanMatrix R = 0 then e R else 0) +
          ∑ S, if ruleHeight F.meanMatrix S = ruleHeight F.meanMatrix R then
            F.meanMatrix R S * c S else 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ => le_rfl, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨c, hc0, hcC, hcN⟩ := ih
      obtain ⟨c', hc'0, hlow, hC', hN'⟩ := exists_isHeightRecursion_level hF hv he hΦ0 hc0 k
      have hread : ∀ C, IsCriticalClass F.meanMatrix C → classHeight F.meanMatrix C ≤ k →
          Φ C c' = Φ C c := fun C hC hCk => hΦ C hC c' c fun S hS => hlow S (by omega)
      refine ⟨c', hc'0, fun C hC R hR hk => ?_, fun R hk hRC => ?_⟩
      · have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR
        rw [hread C hC (by omega)]
        rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with h | h
        · exact hC' C hC R hR h
        · rw [hlow R h.ne, hcC C hC R hR h]
      · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with h | h
        · exact hN' R ⟨h, hRC⟩
        · rw [hlow R h.ne, hcN R h hRC]
          congr 1
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs with hS
          · rw [hlow S (by omega)]
          · rfl
  obtain ⟨c, hc0, hcC, hcN⟩ := key (Finset.univ.sup (ruleHeight F.meanMatrix) + 1)
  have hlt : ∀ R, ruleHeight F.meanMatrix R < Finset.univ.sup (ruleHeight F.meanMatrix) + 1 :=
    fun R => Nat.lt_succ_iff.2 (Finset.le_sup (Finset.mem_univ R))
  have hrec : IsHeightRecursion F v e Φ c :=
    ⟨fun C hC R hR => hcC C hC R hR (hlt R), fun R hR => hcN R (hlt R) hR⟩
  exact ⟨c, hrec, hc0, fun c' hc' => hc'.eq hF hΦ hrec⟩

/-- **Positivity above critical height zero.** Let each `v C` be positive on its critical class. A
nonnegative solution is positive at every rule of height at least one if the class value of every
critical class is positive as soon as the solution is positive at the rules of positive height lower
than the class. -/
theorem IsHeightRecursion.pos_of_one_le_ruleHeight {v : Set V → V → ℝ} {e : V → ℝ}
    {Φ : Set V → (V → ℝ) → ℝ} {c : V → ℝ} (hc : IsHeightRecursion F v e Φ c)
    (hc0 : ∀ R, 0 ≤ c R) (hv : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, 0 < v C R)
    (hΦ : ∀ C, IsCriticalClass F.meanMatrix C →
      (∀ S, 1 ≤ ruleHeight F.meanMatrix S → ruleHeight F.meanMatrix S < classHeight F.meanMatrix C →
        0 < c S) → 0 < Φ C c) {R : V} (hR : 1 ≤ ruleHeight F.meanMatrix R) : 0 < c R := by
  classical
  have hall : ∀ k R, 1 ≤ k → ruleHeight F.meanMatrix R = k → 0 < c R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R hk hR
      have hcl : ∀ C, IsCriticalClass F.meanMatrix C → ∀ S ∈ C, ruleHeight F.meanMatrix S = k →
          0 < c S := fun C hC S hS hSk => by
        have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hS
        rw [hc.on_class C hC S hS]
        exact mul_pos (hv C hC S hS) (hΦ C hC fun T h1 h2 => ih _ (by omega) T h1 rfl)
      by_cases hRC : ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C
      swap
      · push Not at hRC
        obtain ⟨C, hC, hRC⟩ := hRC
        exact hcl C hC R hRC hR
      obtain ⟨b, i, -, hb0, hb, hbh, hbC, C, hC, hiC⟩ :=
        exists_path_ruleHeight F.meanMatrix_nonneg (hR.symm ▸ hk) hRC
      have main : ∀ j ≤ i, 0 < c (b (i - j)) := by
        intro j
        induction j with
        | zero => exact fun _ => hcl C hC _ hiC ((hbh i le_rfl).trans hR)
        | succ j ihj =>
          intro hj
          have h1 := ihj (by omega)
          have e1 : i - (j + 1) + 1 = i - j := by omega
          have h2 := hb (i - (j + 1)) (by omega)
          rw [e1] at h2
          have h3 := (hbh (i - (j + 1)) (by omega)).trans hR
          rw [hc.off_class _ (hbC _ (by omega)), h3, if_neg (by omega), zero_add]
          refine Finset.sum_pos' (fun S _ => ?_) ⟨b (i - j), Finset.mem_univ _, ?_⟩
          · split_ifs
            · exact mul_nonneg (F.meanMatrix_nonneg _ _) (hc0 S)
            · exact le_rfl
          · rw [if_pos ((hbh _ (by omega)).trans hR)]
            exact mul_pos h2 h1
      have := main i le_rfl
      rwa [Nat.sub_self, hb0] at this
  exact hall _ R hR rfl

/-- At critical height zero a nonnegative solution is at least the value `e` of the recursion. -/
theorem IsHeightRecursion.le_of_ruleHeight_eq_zero {v : Set V → V → ℝ} {e : V → ℝ}
    {Φ : Set V → (V → ℝ) → ℝ} {c : V → ℝ} (hc : IsHeightRecursion F v e Φ c)
    (hc0 : ∀ R, 0 ≤ c R) {R : V} (hR : ruleHeight F.meanMatrix R = 0) : e R ≤ c R := by
  rw [hc.off_class R fun C hC => notMem_of_ruleHeight_eq_zero F.meanMatrix_nonneg hR hC, if_pos hR]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => ?_)
  split_ifs
  · exact mul_nonneg (F.meanMatrix_nonneg _ _) (hc0 S)
  · exact le_rfl

/-! ### The charge constant and the solved-charge amplitude -/

variable (F)

open scoped Classical in
/-- The **charge forcing** of a critical class `C` of height `k` at a charge source `d`:
`f_T = [k = 1] d_T + Σ_{S ∉ C, h(S) = k − 1} M(T, S) c_S`. -/
def chargeForcing (C : Set V) (d c : V → ℝ) (T : V) : ℝ :=
  (if classHeight F.meanMatrix C = 1 then d T else 0) +
    ∑ S, if S ∉ C ∧ ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then
      F.meanMatrix T S * c S else 0

/-- `c` is the **charge constant** of the charge source `d`: on a critical class
`c_R = v_R √(u · f / B)`, with `f` the charge forcing and `B` the class constant; at every other
rule `c_R = [h(R) = 0] d_R + Σ_{h(S) = h(R)} M(R, S) c_S`. JUNK VALUE: the square root of a negative
number is `0`, and so is a quotient by `0`. -/
def IsChargeConstant (u v : Set V → V → ℝ) (d c : V → ℝ) : Prop :=
  IsHeightRecursion F v d
    (fun C c => √((u C ⬝ᵥ chargeForcing F C d c) / classConstant F (u C) (v C))) c

/-- `β` is the **solved-charge amplitude** of the charge source `d` over the charge constant `c`: on
a critical class `β_R = v_R (u · g) / (2 (u · c) B)`, with `g` the charge forcing of `β` and `B` the
class constant; at every other rule `β_R = [h(R) = 0] d_R + Σ_{h(S) = h(R)} M(R, S) β_S`. JUNK
VALUE: a quotient by `0` is `0`. -/
def IsSolvedChargeAmplitude (u v : Set V → V → ℝ) (c d β : V → ℝ) : Prop :=
  IsHeightRecursion F v d
    (fun C β => (u C ⬝ᵥ chargeForcing F C d β) /
      (2 * (u C ⬝ᵥ c) * classConstant F (u C) (v C))) β

variable {F}

/-- The charge forcing of a class reads the vector only at the rules of lower critical height. -/
theorem chargeForcing_congr {C : Set V} {d c c' : V → ℝ}
    (h : ∀ S, ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → c S = c' S) :
    chargeForcing F C d c = chargeForcing F C d c' := by
  classical
  funext T
  unfold chargeForcing
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · rw [h S (by omega)]
  · rfl

/-- The charge forcing of a class is nonnegative at nonnegative data. -/
theorem chargeForcing_nonneg {C : Set V} {d c : V → ℝ} (hd : ∀ R, 0 ≤ d R) (hc : ∀ R, 0 ≤ c R)
    (T : V) : 0 ≤ chargeForcing F C d c T := by
  classical
  refine add_nonneg ?_ (Finset.sum_nonneg fun S _ => ?_)
  · split_ifs
    exacts [hd T, le_rfl]
  · split_ifs
    exacts [mul_nonneg (F.meanMatrix_nonneg _ _) (hc S), le_rfl]

/-- At a nonnegative charge source and a nonnegative vector `c`, the charge forcing of a critical
class pairs positively with the left Perron vector if `c` is positive at the rules of positive
height lower than the class and, for a class of height one, if the charge source is positive at some
rule of the class. -/
theorem dotProduct_chargeForcing_pos {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {u v : V → ℝ} (huv : IsClassPerronPair F.meanMatrix C u v) {d c : V → ℝ}
    (hd : ∀ R, 0 ≤ d R) (hc : ∀ R, 0 ≤ c R)
    (hd1 : classHeight F.meanMatrix C = 1 → ∃ R ∈ C, 0 < d R)
    (hc1 : ∀ S, 1 ≤ ruleHeight F.meanMatrix S →
      ruleHeight F.meanMatrix S < classHeight F.meanMatrix C → 0 < c S) :
    0 < u ⬝ᵥ chargeForcing F C d c := by
  classical
  have hterm : ∀ T S, 0 ≤ (if S ∉ C ∧
      ruleHeight F.meanMatrix S + 1 = classHeight F.meanMatrix C then
      F.meanMatrix T S * c S else 0) := fun T S => by
    split_ifs
    exacts [mul_nonneg (F.meanMatrix_nonneg _ _) (hc S), le_rfl]
  have hex : ∃ T ∈ C, 0 < chargeForcing F C d c T := by
    rcases (one_le_classHeight F.meanMatrix_nonneg hC).eq_or_lt with h1 | h1
    · obtain ⟨R, hR, hdR⟩ := hd1 h1.symm
      refine ⟨R, hR, add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun S _ => hterm R S)⟩
      rwa [if_pos h1.symm]
    · obtain ⟨T, hT, S, hS, hTS, hh⟩ := exists_exit_ruleHeight F.meanMatrix_nonneg hC h1
      refine ⟨T, hT, add_pos_of_nonneg_of_pos (by split_ifs; exacts [hd T, le_rfl])
        (Finset.sum_pos' (fun S _ => hterm T S) ⟨S, Finset.mem_univ S, ?_⟩)⟩
      rw [if_pos ⟨hS, hh⟩]
      exact mul_pos hTS (hc1 S (by omega) (by omega))
  obtain ⟨T, hT, hfT⟩ := hex
  exact Finset.sum_pos' (fun S _ => mul_nonneg (huv.left_nonneg S) (chargeForcing_nonneg hd hc S))
    ⟨T, Finset.mem_univ T, mul_pos (huv.1 T hT).1 hfT⟩

/-- **The charge constant exists, is unique and is nonnegative**, for every nonnegative charge
source. Here the system finishes and `(u C, v C)` is a family of Perron pairs, one for every
critical class `C`. -/
theorem existsUnique_isChargeConstant (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {d : V → ℝ} (hd : ∀ R, 0 ≤ d R) :
    ∃ c : V → ℝ, IsChargeConstant F u v d c ∧ (∀ R, 0 ≤ c R) ∧
      ∀ c' : V → ℝ, IsChargeConstant F u v d c' → c' = c :=
  existsUnique_isHeightRecursion hF
    (fun C _ c c' h => by simp only [chargeForcing_congr (d := d) h])
    (fun C hC R hR => ((huv C hC).1 R hR).2.le) hd fun _ _ _ _ => Real.sqrt_nonneg _

/-- The charge constant is positive at every rule of critical height at least one if the charge
source is nonnegative and is positive at some rule of every critical class of height one. Here the
system finishes and `(u C, v C)` is a family of Perron pairs, one for every critical class `C`. -/
theorem IsChargeConstant.pos_of_one_le_ruleHeight (hF : F.leastSolution = 1)
    {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v) {d c : V → ℝ}
    (hc : IsChargeConstant F u v d c) (hd : ∀ R, 0 ≤ d R)
    (hd1 : ∀ C, IsCriticalClass F.meanMatrix C → classHeight F.meanMatrix C = 1 → ∃ R ∈ C, 0 < d R)
    {R : V} (hR : 1 ≤ ruleHeight F.meanMatrix R) : 0 < c R := by
  obtain ⟨c₀, -, hc₀, h⟩ := existsUnique_isChargeConstant hF huv hd
  have hc0 : ∀ R, 0 ≤ c R := by rw [h c hc]; exact hc₀
  exact IsHeightRecursion.pos_of_one_le_ruleHeight hc hc0 (fun C hC R hR => ((huv C hC).1 R hR).2)
    (fun C hC hlow => Real.sqrt_pos.2 (div_pos
      (dotProduct_chargeForcing_pos hC (huv C hC) hd hc0 (hd1 C hC) hlow)
      (classConstant_pos_of_leastSolution_eq_one hF hC (huv C hC)))) hR

/-- The charge constant of a positive charge source is positive at every rule. Here the system
finishes and `(u C, v C)` is a family of Perron pairs, one for every critical class `C`. -/
theorem IsChargeConstant.pos (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {d c : V → ℝ} (hc : IsChargeConstant F u v d c)
    (hd : ∀ R, 0 < d R) (R : V) : 0 < c R := by
  rcases Nat.eq_zero_or_pos (ruleHeight F.meanMatrix R) with hR | hR
  · obtain ⟨c₀, -, hc₀, h⟩ := existsUnique_isChargeConstant hF huv fun R => (hd R).le
    have hc0 : ∀ R, 0 ≤ c R := by rw [h c hc]; exact hc₀
    exact (hd R).trans_le (IsHeightRecursion.le_of_ruleHeight_eq_zero hc hc0 hR)
  · exact hc.pos_of_one_le_ruleHeight hF huv (fun R => (hd R).le)
      (fun C hC _ => ⟨_, hC.1.nonempty.choose_spec, hd _⟩) hR

/-- **At the charge source `1` the charge constant is the size constant.** -/
theorem isSizeConstant_iff_isChargeConstant {u v : Set V → V → ℝ} {c : V → ℝ} :
    IsSizeConstant F u v c ↔ IsChargeConstant F u v 1 c := by
  have hf : ∀ C, classForcing F C c = chargeForcing F C 1 c := fun C => rfl
  constructor
  · refine fun h => ⟨fun C hC R hR => (hf C) ▸ h.on_class C hC R hR, fun R hR => ?_⟩
    have := (isSizeConstant_iff_forall.1 h R).off_class hR
    exact this
  · refine fun h => isSizeConstant_iff_forall.2 fun R => ⟨fun C hC hR => ?_, fun hR => ?_⟩
    · rw [hf C]
      exact h.on_class C hC R hR
    · exact h.off_class R hR

/-- **The solved-charge amplitude exists, is unique and is nonnegative**, for a nonnegative charge
source over a nonnegative vector `c`. Here the system finishes and `(u C, v C)` is a family of
Perron pairs, one for every critical class `C`. -/
theorem existsUnique_isSolvedChargeAmplitude (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c d : V → ℝ} (hc : ∀ R, 0 ≤ c R)
    (hd : ∀ R, 0 ≤ d R) :
    ∃ β : V → ℝ, IsSolvedChargeAmplitude F u v c d β ∧ (∀ R, 0 ≤ β R) ∧
      ∀ β' : V → ℝ, IsSolvedChargeAmplitude F u v c d β' → β' = β :=
  existsUnique_isHeightRecursion hF
    (fun C _ c c' h => by simp only [chargeForcing_congr (d := d) h])
    (fun C hC R hR => ((huv C hC).1 R hR).2.le) hd fun C hC β hβ =>
      div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg ((huv C hC).left_nonneg S)
        (chargeForcing_nonneg hd hβ S))
        (mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun S _ =>
          mul_nonneg ((huv C hC).left_nonneg S) (hc S)))
          (classConstant_pos_of_leastSolution_eq_one hF hC (huv C hC)).le)

/-- The solved-charge amplitude of a positive charge source over a positive vector is positive at
every rule. Here the system finishes and `(u C, v C)` is a family of Perron pairs, one for every
critical class `C`. -/
theorem IsSolvedChargeAmplitude.pos (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c d β : V → ℝ}
    (hβ : IsSolvedChargeAmplitude F u v c d β)
    (hc : ∀ R, 0 < c R) (hd : ∀ R, 0 < d R) (R : V) : 0 < β R := by
  obtain ⟨β₀, -, hβ₀, h⟩ := existsUnique_isSolvedChargeAmplitude hF huv (fun R => (hc R).le)
    fun R => (hd R).le
  have hβ0 : ∀ R, 0 ≤ β R := by rw [h β hβ]; exact hβ₀
  rcases Nat.eq_zero_or_pos (ruleHeight F.meanMatrix R) with hR | hR
  · exact (hd R).trans_le (IsHeightRecursion.le_of_ruleHeight_eq_zero hβ hβ0 hR)
  · refine IsHeightRecursion.pos_of_one_le_ruleHeight hβ hβ0
      (fun C hC R hR => ((huv C hC).1 R hR).2) (fun C hC hlow => div_pos
        (dotProduct_chargeForcing_pos hC (huv C hC) (fun R => (hd R).le) hβ0
          (fun _ => ⟨_, hC.1.nonempty.choose_spec, hd _⟩) hlow) ?_) hR
    obtain ⟨T, hT⟩ := hC.1.nonempty
    exact mul_pos (mul_pos two_pos (Finset.sum_pos'
      (fun S _ => mul_nonneg ((huv C hC).left_nonneg S) (hc S).le)
      ⟨T, Finset.mem_univ T, mul_pos ((huv C hC).1 T hT).1 (hc T)⟩))
      (classConstant_pos_of_leastSolution_eq_one hF hC (huv C hC))

/-- **The solved-charge amplitude over the charge constant of the same charge source**, the case of
one charge that tilts and is solved. If `c` is the charge constant of a positive charge source `d`,
then `β_R = 2^{−h(R)} c_R` is the solved-charge amplitude of `d` over `c`. Here the system finishes
and `(u C, v C)` is a family of Perron pairs, one for every critical class `C`. -/
theorem IsChargeConstant.isSolvedChargeAmplitude (hF : F.leastSolution = 1) {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {d c : V → ℝ} (hc : IsChargeConstant F u v d c)
    (hd : ∀ R, 0 < d R) :
    IsSolvedChargeAmplitude F u v c d fun R => ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ * c R := by
  classical
  refine ⟨fun C hC R hR => ?_, fun R hR => ?_⟩
  · have hB := classConstant_pos_of_leastSolution_eq_one hF hC (huv C hC)
    have hh := ruleHeight_eq_classHeight F.meanMatrix_nonneg hC hR
    set k := classHeight F.meanMatrix C with hk
    have hk1 : 1 ≤ k := one_le_classHeight F.meanMatrix_nonneg hC
    have hf : chargeForcing F C d (fun R => ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ * c R) =
        (2 * ((2 : ℝ) ^ k)⁻¹) • chargeForcing F C d c := by
      funext T
      rw [Pi.smul_apply, smul_eq_mul]
      unfold chargeForcing
      rw [mul_add, Finset.mul_sum, ← hk]
      congr 1
      · split_ifs with h1
        · rw [h1]; norm_num
        · rw [mul_zero]
      · refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs with hS
        · rw [← hS.2, pow_succ]
          field_simp
        · rw [mul_zero]
    have hfpos : 0 < u C ⬝ᵥ chargeForcing F C d c :=
      dotProduct_chargeForcing_pos hC (huv C hC) (fun R => (hd R).le)
        (fun R => (hc.pos hF huv hd R).le) (fun _ => ⟨R, hR, hd R⟩) fun S _ _ => hc.pos hF huv hd S
    set a := √((u C ⬝ᵥ chargeForcing F C d c) / classConstant F (u C) (v C)) with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 (div_pos hfpos hB)
    have hcv : ∀ S ∈ C, c S = v C S * a := fun S hS => hc.on_class C hC S hS
    have huc : u C ⬝ᵥ c = a := by
      have h1 : u C ⬝ᵥ c = (u C ⬝ᵥ v C) * a := by
        rw [dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S ∈ C
        · rw [hcv S hS, mul_assoc]
        · rw [((huv C hC).2.1 S hS).1, zero_mul, zero_mul, zero_mul]
      rw [h1, (huv C hC).2.2.2.2, one_mul]
    have ha2 : u C ⬝ᵥ chargeForcing F C d c = a ^ 2 * classConstant F (u C) (v C) := by
      rw [ha, Real.sq_sqrt (div_pos hfpos hB).le, div_mul_cancel₀ _ hB.ne']
    change _ = v C R * ((u C ⬝ᵥ chargeForcing F C d _) / _)
    rw [hf, dotProduct_smul, smul_eq_mul, huc, ha2, hh, hcv R hR]
    field_simp
  · rw [hc.off_class R hR, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs with h
      · rw [h]; norm_num
      · rw [mul_zero]
    · refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs with h
      · rw [h]; ring
      · rw [mul_zero]

/-! ### The Perron pairs do not matter -/

omit [DecidableEq V] in
/-- The class constant at the rescaled vectors `s u` and `s⁻¹ v` is `s⁻¹` times that at `u`, `v`. -/
theorem classConstant_smul_inv_smul {s : ℝ} (hs : s ≠ 0) (u v : V → ℝ) :
    classConstant F (s • u) (s⁻¹ • v) = s⁻¹ * classConstant F u v := by
  rw [classConstant, F.hessianOne_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    classConstant]
  field_simp

/-- The class value of the charge constant does not depend on the Perron pair. Here the system
finishes and `C` is a critical class. -/
theorem chargeValue_congr (hF : F.leastSolution = 1) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v u' v' : V → ℝ}
    (h : IsClassPerronPair F.meanMatrix C u v) (h' : IsClassPerronPair F.meanMatrix C u' v')
    (f : V → ℝ) (R : V) :
    v' R * √((u' ⬝ᵥ f) / classConstant F u' v') = v R * √((u ⬝ᵥ f) / classConstant F u v) := by
  obtain ⟨s, hs, rfl, rfl⟩ := h.exists_smul F.meanMatrix_nonneg hC.1 h'
  have hB := classConstant_pos_of_leastSolution_eq_one hF hC h
  have e : (s • u ⬝ᵥ f) / classConstant F (s • u) (s⁻¹ • v) =
      s ^ 2 * ((u ⬝ᵥ f) / classConstant F u v) := by
    rw [classConstant_smul_inv_smul hs.ne', smul_dotProduct, smul_eq_mul]
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The class value of the solved-charge amplitude does not depend on the Perron pair. Here the
system finishes and `C` is a critical class. -/
theorem amplitudeValue_congr (hF : F.leastSolution = 1) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v u' v' : V → ℝ}
    (h : IsClassPerronPair F.meanMatrix C u v) (h' : IsClassPerronPair F.meanMatrix C u' v')
    (f c : V → ℝ) (R : V) :
    v' R * ((u' ⬝ᵥ f) / (2 * (u' ⬝ᵥ c) * classConstant F u' v')) =
      v R * ((u ⬝ᵥ f) / (2 * (u ⬝ᵥ c) * classConstant F u v)) := by
  obtain ⟨s, hs, rfl, rfl⟩ := h.exists_smul F.meanMatrix_nonneg hC.1 h'
  have hB := classConstant_pos_of_leastSolution_eq_one hF hC h
  rw [classConstant_smul_inv_smul hs.ne', smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (u ⬝ᵥ c) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The recursion of the charge constant holds at every family of Perron pairs if it holds at one.
Here the system finishes. -/
theorem IsChargeConstant.of_isPerronFamily (hF : F.leastSolution = 1) {u v u' v' : Set V → V → ℝ}
    (h : IsPerronFamily F.meanMatrix u v) (h' : IsPerronFamily F.meanMatrix u' v') {d c : V → ℝ}
    (hc : IsChargeConstant F u v d c) : IsChargeConstant F u' v' d c :=
  ⟨fun C hC R hR => (hc.on_class C hC R hR).trans
    (chargeValue_congr hF hC (h C hC) (h' C hC) _ R).symm, hc.off_class⟩

/-- The recursion of the solved-charge amplitude holds at every family of Perron pairs if it holds
at one. Here the system finishes. -/
theorem IsSolvedChargeAmplitude.of_isPerronFamily (hF : F.leastSolution = 1)
    {u v u' v' : Set V → V → ℝ}
    (h : IsPerronFamily F.meanMatrix u v) (h' : IsPerronFamily F.meanMatrix u' v')
    {c d β : V → ℝ} (hβ : IsSolvedChargeAmplitude F u v c d β) : IsSolvedChargeAmplitude F u' v' c d
    β :=
  ⟨fun C hC R hR => (hβ.on_class C hC R hR).trans
    (amplitudeValue_congr hF hC (h C hC) (h' C hC) _ _ R).symm, hβ.off_class⟩

end PricedGrammars.DepthTail

namespace MonotonePolySystem

open PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The **charge constant** of a system at a charge source `d`: the solution of the recursion of the
charge constant at a family of Perron pairs of the critical classes. JUNK VALUE: `0` where no family
of Perron pairs admits a solution. -/
def chargeConstant (F : MonotonePolySystem V) (d : V → ℝ) : V → ℝ :=
  if h : ∃ c : V → ℝ, ∃ u v : Set V → V → ℝ,
      IsPerronFamily F.meanMatrix u v ∧ IsChargeConstant F u v d c then h.choose else 0

open scoped Classical in
/-- The **solved-charge amplitude** of a system at a charge source `d` over a vector `c`: the
solution of the recursion of the solved-charge amplitude at a family of Perron pairs of the critical
classes. JUNK VALUE: `0` where no family of Perron pairs admits a solution. -/
def solvedChargeAmplitude (F : MonotonePolySystem V) (c d : V → ℝ) : V → ℝ :=
  if h : ∃ β : V → ℝ, ∃ u v : Set V → V → ℝ,
      IsPerronFamily F.meanMatrix u v ∧ IsSolvedChargeAmplitude F u v c d β then h.choose else 0

variable {F : MonotonePolySystem V} (hF : F.leastSolution = 1)
include hF

/-- **The charge constant solves its recursion** at every family of Perron pairs, in a system that
finishes, for a nonnegative charge source. -/
theorem isChargeConstant_chargeConstant {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v)
    {d : V → ℝ} (hd : ∀ R, 0 ≤ d R) : IsChargeConstant F u v d (F.chargeConstant d) := by
  obtain ⟨c, hc, -, -⟩ := existsUnique_isChargeConstant hF huv hd
  have h : ∃ c : V → ℝ, ∃ u v : Set V → V → ℝ,
      IsPerronFamily F.meanMatrix u v ∧ IsChargeConstant F u v d c := ⟨c, u, v, huv, hc⟩
  obtain ⟨u', v', huv', hc'⟩ := h.choose_spec
  rw [chargeConstant, dif_pos h]
  exact hc'.of_isPerronFamily hF huv' huv

/-- In a system that finishes the charge constant of a nonnegative charge source is nonnegative. -/
theorem chargeConstant_nonneg {d : V → ℝ} (hd : ∀ R, 0 ≤ d R) (R : V) :
    0 ≤ F.chargeConstant d R := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  obtain ⟨c, -, hc0, h⟩ := existsUnique_isChargeConstant hF huv hd
  rw [h _ (isChargeConstant_chargeConstant hF huv hd)]
  exact hc0 R

/-- In a system that finishes a solution of the recursion of the charge constant, at a nonnegative
charge source, is the charge constant. Here the recursion is written at a family of Perron pairs,
one for every critical class. -/
theorem eq_chargeConstant {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v)
    {d c : V → ℝ} (hd : ∀ R, 0 ≤ d R) (hc : IsChargeConstant F u v d c) :
    c = F.chargeConstant d := by
  obtain ⟨c₀, -, -, h⟩ := existsUnique_isChargeConstant hF huv hd
  exact (h c hc).trans (h _ (isChargeConstant_chargeConstant hF huv hd)).symm

/-- **The solved-charge amplitude solves its recursion** at every family of Perron pairs, in a
system that finishes, for a nonnegative charge source over a nonnegative vector. -/
theorem isSolvedChargeAmplitude_solvedChargeAmplitude {u v : Set V → V → ℝ}
    (huv : IsPerronFamily F.meanMatrix u v) {c d : V → ℝ} (hc : ∀ R, 0 ≤ c R) (hd : ∀ R, 0 ≤ d R) :
    IsSolvedChargeAmplitude F u v c d (F.solvedChargeAmplitude c d) := by
  obtain ⟨β, hβ, -, -⟩ := existsUnique_isSolvedChargeAmplitude hF huv hc hd
  have h : ∃ β : V → ℝ, ∃ u v : Set V → V → ℝ,
      IsPerronFamily F.meanMatrix u v ∧ IsSolvedChargeAmplitude F u v c d β := ⟨β, u, v, huv, hβ⟩
  obtain ⟨u', v', huv', hc'⟩ := h.choose_spec
  rw [solvedChargeAmplitude, dif_pos h]
  exact hc'.of_isPerronFamily hF huv' huv

/-- In a system that finishes a solution of the recursion of the solved-charge amplitude, at a
nonnegative charge source over a nonnegative vector, is the solved-charge amplitude. Here the
recursion is written at a family of Perron pairs, one for every critical class. -/
theorem eq_solvedChargeAmplitude {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v)
    {c d β : V → ℝ} (hc : ∀ R, 0 ≤ c R) (hd : ∀ R, 0 ≤ d R)
    (hβ : IsSolvedChargeAmplitude F u v c d β) :
    β = F.solvedChargeAmplitude c d := by
  obtain ⟨c₀, -, -, h⟩ := existsUnique_isSolvedChargeAmplitude hF huv hc hd
  exact (h β hβ).trans (h _ (isSolvedChargeAmplitude_solvedChargeAmplitude hF huv hc hd)).symm

end MonotonePolySystem
