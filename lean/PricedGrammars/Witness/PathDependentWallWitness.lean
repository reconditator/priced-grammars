/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Witness: the read-off shares at a wall depend on the path

On the skeleton `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`
(`PathDependentWallWitness.skeleton`), the rows `S (r, r, 1 − 2r)`, `A (1/2, 1/2)`, `B (1/2, 1/2)`,
`0 < r < 1/2`, have spectral radius one: each binary stay at probability `1/2` has mean one. The
rows `law r ε_A ε_B` approach them through subcritical rows with stays `1/2 − ε_A`, `1/2 − ε_B`. At
the unit charge the expected charge of a binary stay at `1/2 − ε` is `1/(2ε)` exactly, so the
chart's read-off shares are rational functions of `(ε_A, ε_B)`: at `A` and `B` they tend to `(2, 0)`
along every approach, while at `S` their limit depends on the ratio `ε_A : ε_B`, as the three paths
`(ε, ε)`, `(ε, ε²)`, `(ε, 2ε)` show.

## Main definitions

* `PathDependentWallWitness.skeleton` — the skeleton (`S = 0`, `A = 1`, `B = 2`).
* `PathDependentWallWitness.law` — the rows `S (r, r, 1 − 2r)`, `A (1/2 − ε_A, 1/2 + ε_A)`,
  `B (1/2 − ε_B, 1/2 + ε_B)`.
* `PathDependentWallWitness.pA`, `pB`, `ps`, `stayA`, `exitA`, `stayB`, `exitB` — the named
  productions.

## Main results

* `PathDependentWallWitness.isSubcriticalLaw_law` — the rows are subcritical for `0 ≤ r < 1/2`
  and `0 < ε_A, ε_B ≤ 1/2`.
* `PathDependentWallWitness.expectedCharge_law` — the expected charges at the unit charge in
  closed form there: `1/(2ε_A)`, `1/(2ε_B)` and `1 + r/(2ε_A) + r/(2ε_B)`.
* `PathDependentWallWitness.chartInv_law` — the read-off shares at the unit charge in closed
  form, for `0 < r < 1/2` and `0 < ε_A, ε_B ≤ 1/2`.
* `PathDependentWallWitness.path_dependent_limits` — for every `0 < r < 1/2`: the limit rows have
  spectral radius one; along `(ε_A, ε_B) = (ε, ε)`, `(ε, ε²)`, `(ε, 2ε)` with `ε ↓ 0` the shares
  at `S` tend to `(3/2, 3/2, 0)`, `(0, 3, 0)`, `(2, 1, 0)`; along every sequence of positive
  `(ε_A, ε_B) → 0` the shares at `A` and `B` tend to `(2, 0)`.
* `PathDependentWallWitness.expectedCharge_law_of_charge` — the expected charges at every charge.
* `PathDependentWallWitness.tendsto_chartInv_law_ratio_of_charge` — at every positive charge, for
  `0 < r < 1/2`, along `(ε_A, ε_B) = (ε, κε)`, `κ > 0`, the shares at `S` tend to
  `(3κg_A, 3g_B, 0)/(κg_A + g_B)`, `g_A` and `g_B` the sums of the charges at `A` and at `B`: the
  limit moves with the charge.

## Modeling decisions

* The shares are read off by the chart, `Skeleton.chartInv` at `Skeleton.unitCharge`; the rows
  are given, and nothing here forms a row from shares.
* The expected charges are identified through the affine equation they solve
  (`Skeleton.affine_iff_eq_expectedCharge`), which needs the rows subcritical.

## Scope

* This is a witness on one grammar; it shows the dependence on the path is possible, not that it is
  general.
* The limits at `S` are proved along the three named one-parameter paths at the unit charge, and
  along the paths of fixed ratio at every positive charge.

## Tags

witness, wall, critical component, path dependence
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace PathDependentWallWitness

open Skeleton

/-- **The path witness skeleton** `S → ⟨A⟩ | ⟨B⟩ | s`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` on `Fin 3`
(`S = 0`, `A = 1`, `B = 2`): at `S` production `0` is `⟨A⟩`, `1` is `⟨B⟩`, `2` is `s`; at `A` and
`B` production `0` is the binary stay, `1` the exit. -/
def skeleton : Skeleton (Fin 3) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if p.val = 0 ∧ S = 1 then 1 else if p.val = 1 ∧ S = 2 then 1 else 0)
    else (if p.val = 0 ∧ S = R then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rows `S (r, r, 1 − 2r)`, `A (1/2 − ε_A, 1/2 + ε_A)`, `B (1/2 − ε_B, 1/2 + ε_B)` of the path
witness skeleton. -/
noncomputable def law (r εA εB : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p.val = 2 then 1 - 2 * r else r)
  else if R = 1 then (if p.val = 0 then 1 / 2 - εA else 1 / 2 + εA)
  else (if p.val = 0 then 1 / 2 - εB else 1 / 2 + εB)

/-- The production `⟨A⟩` of `S` in the path witness skeleton. -/
def pA : skeleton.Production 0 := ⟨0, by decide⟩

/-- The production `⟨B⟩` of `S` in the path witness skeleton. -/
def pB : skeleton.Production 0 := ⟨1, by decide⟩

/-- The terminal production `s` of `S` in the path witness skeleton. -/
def ps : skeleton.Production 0 := ⟨2, by decide⟩

/-- The binary stay `⟨A⟩⟨A⟩` of `A` in the path witness skeleton. -/
def stayA : skeleton.Production 1 := ⟨0, by decide⟩

/-- The exit `a` of `A` in the path witness skeleton. -/
def exitA : skeleton.Production 1 := ⟨1, by decide⟩

/-- The binary stay `⟨B⟩⟨B⟩` of `B` in the path witness skeleton. -/
def stayB : skeleton.Production 2 := ⟨0, by decide⟩

/-- The exit `b` of `B` in the path witness skeleton. -/
def exitB : skeleton.Production 2 := ⟨1, by decide⟩

/-- A sum over the productions of `S` in the path witness skeleton has the terms of its three
productions. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ p, f p = f pA + f pB + f ps :=
  Fin.sum_univ_three (f := f)

/-- A sum over the productions of `A` in the path witness skeleton has the terms of its two
productions. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ p, f p = f stayA + f exitA :=
  Fin.sum_univ_two (f := f)

/-- A sum over the productions of `B` in the path witness skeleton has the terms of its two
productions. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : skeleton.Production 2 → M) :
    ∑ p, f p = f stayB + f exitB :=
  Fin.sum_univ_two (f := f)

/-- The mean matrix of the rows `law r ε_A ε_B` of the path witness skeleton, applied to a vector,
row by row. -/
theorem meanMatrix_mulVec (r εA εB : ℝ) (y : Fin 3 → ℝ) :
    (skeleton.meanMatrix (law r εA εB)).mulVec y 0 = r * y 1 + r * y 2 ∧
    (skeleton.meanMatrix (law r εA εB)).mulVec y 1 = (1 - 2 * εA) * y 1 ∧
    (skeleton.meanMatrix (law r εA εB)).mulVec y 2 = (1 - 2 * εB) * y 2 := by
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Fin.sum_univ_three]
  simp only [sum_production_zero, sum_production_one, sum_production_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [skeleton, law, pA, pB, ps, stayA, exitA, stayB, exitB, -mul_eq_mul_right_iff,
      -mul_eq_mul_left_iff] <;>
    ring

/-- The rows `law r ε_A ε_B` of the path witness skeleton are nonnegative for `0 ≤ r ≤ 1/2` and
`0 ≤ ε_A, ε_B ≤ 1/2`. -/
theorem law_nonneg {r εA εB : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hA0 : 0 ≤ εA) (hA : εA ≤ 1 / 2)
    (hB0 : 0 ≤ εB) (hB : εB ≤ 1 / 2) (R : Fin 3) (p : skeleton.Production R) :
    0 ≤ law r εA εB R p := by
  unfold law
  by_cases h0 : R = 0
  · rw [if_pos h0]
    by_cases hp : p.val = 2 <;> simp only [hp, if_true, if_false] <;> linarith
  rw [if_neg h0]
  by_cases h1 : R = 1
  · rw [if_pos h1]
    by_cases hp : p.val = 0 <;> simp only [hp, if_true, if_false] <;> linarith
  rw [if_neg h1]
  by_cases hp : p.val = 0 <;> simp only [hp, if_true, if_false] <;> linarith

/-- The rows `law r ε_A ε_B` of the path witness skeleton are subcritical for `0 ≤ r < 1/2` and
`0 < ε_A, ε_B ≤ 1/2`. -/
theorem isSubcriticalLaw_law {r εA εB : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) (hA0 : 0 < εA)
    (hA : εA ≤ 1 / 2) (hB0 : 0 < εB) (hB : εB ≤ 1 / 2) :
    skeleton.IsSubcriticalLaw (law r εA εB) := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt
    (law_nonneg hr0 hr.le hA0.le hA hB0.le hB) (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  obtain ⟨h0, h1, h2⟩ := meanMatrix_mulVec r εA εB (fun _ => 1)
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · rw [h0]
    linarith
  · rw [h1]
    linarith
  · rw [h2]
    linarith

/-- **The expected charges at the unit charge** under the rows `law r ε_A ε_B` of the path witness
skeleton: `Γ̄(A) = 1/(2ε_A)`, `Γ̄(B) = 1/(2ε_B)` and `Γ̄(S) = 1 + r·Γ̄(A) + r·Γ̄(B)`, for
`0 ≤ r < 1/2` and `0 < ε_A, ε_B ≤ 1/2`. -/
theorem expectedCharge_law {r εA εB : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) (hA0 : 0 < εA)
    (hA : εA ≤ 1 / 2) (hB0 : 0 < εB) (hB : εB ≤ 1 / 2) :
    skeleton.expectedCharge skeleton.unitCharge (law r εA εB) =
      ![1 + r / (2 * εA) + r / (2 * εB), 1 / (2 * εA), 1 / (2 * εB)] := by
  refine ((affine_iff_eq_expectedCharge skeleton
    (isSubcriticalLaw_law hr0 hr hA0 hA hB0 hB) _).1 fun R => ?_).symm
  obtain ⟨h0, h1, h2⟩ := meanMatrix_mulVec r εA εB
    ![1 + r / (2 * εA) + r / (2 * εB), 1 / (2 * εA), 1 / (2 * εB)]
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · rw [h0, chargePerNode_apply, sum_production_zero]
    simp [law, unitCharge, pA, pB, ps]
    ring
  · rw [h1, chargePerNode_apply, sum_production_one]
    simp [law, unitCharge, stayA, exitA]
    field_simp
    ring
  · rw [h2, chargePerNode_apply, sum_production_two]
    simp [law, unitCharge, stayB, exitB]
    field_simp
    ring

/-- **The read-off shares at the unit charge** of the rows `law r ε_A ε_B` of the path witness
skeleton, for `0 < r < 1/2` and `0 < ε_A, ε_B ≤ 1/2`, with `D = 2ε_Aε_B + rε_A + rε_B`: at `S` the
shares `3r(2ε_A + 1)ε_B/D`, `3r(2ε_B + 1)ε_A/D` and `6(1 − 2r)ε_Aε_B/D`; at `A` the shares
`(1 − 2ε_A)(2 + 2ε_A)` and `2ε_A(1 + 2ε_A)`; at `B` the same with `ε_B`. -/
theorem chartInv_law {r εA εB : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hA0 : 0 < εA)
    (hA : εA ≤ 1 / 2) (hB0 : 0 < εB) (hB : εB ≤ 1 / 2) :
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 0 pA =
      3 * r * (2 * εA + 1) * εB / (2 * εA * εB + r * εA + r * εB) ∧
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 0 pB =
      3 * r * (2 * εB + 1) * εA / (2 * εA * εB + r * εA + r * εB) ∧
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 0 ps =
      6 * (1 - 2 * r) * εA * εB / (2 * εA * εB + r * εA + r * εB) ∧
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 1 stayA =
      (1 - 2 * εA) * (2 + 2 * εA) ∧
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 1 exitA =
      2 * εA * (1 + 2 * εA) ∧
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 2 stayB =
      (1 - 2 * εB) * (2 + 2 * εB) ∧
    skeleton.chartInv skeleton.unitCharge (law r εA εB) 2 exitB =
      2 * εB * (1 + 2 * εB) := by
  have hΓ := expectedCharge_law hr0.le hr hA0 hA hB0 hB
  simp only [chartInv_apply, prodChargeAtExpected, prodChargeFun_apply, hΓ,
    Fin.sum_univ_three]
  have hn0 : (skeleton.n 0 : ℝ) = 3 := by simp [Skeleton.n, skeleton]
  have hn1 : (skeleton.n 1 : ℝ) = 2 := by simp [Skeleton.n, skeleton]
  have hn2 : (skeleton.n 2 : ℝ) = 2 := by simp [Skeleton.n, skeleton]
  rw [hn0, hn1, hn2]
  have hD : 0 < 2 * εA * εB + r * εA + r * εB := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [skeleton, law, unitCharge, pA, pB, ps, stayA, exitA, stayB, exitB] <;> field_simp <;>
    ring

/-- The three productions of `S` in the path witness skeleton. -/
theorem production_zero_cases (p : skeleton.Production 0) : p = pA ∨ p = pB ∨ p = ps := by
  obtain ⟨k, hk⟩ := p
  have hk3 : k < 3 := hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The two productions of `A` in the path witness skeleton. -/
theorem production_one_cases (p : skeleton.Production 1) : p = stayA ∨ p = exitA := by
  obtain ⟨k, hk⟩ := p
  have hk2 : k < 2 := hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two productions of `B` in the path witness skeleton. -/
theorem production_two_cases (p : skeleton.Production 2) : p = stayB ∨ p = exitB := by
  obtain ⟨k, hk⟩ := p
  have hk2 : k < 2 := hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The limit of the read-off shares depends on the path.** On the path witness skeleton, for
every `0 < r < 1/2`: the rows `law r 0 0` have spectral radius one; at the unit charge, as `ε ↓ 0`,
the read-off shares at `S` (in the order `⟨A⟩`, `⟨B⟩`, `s`) tend to `(3/2, 3/2, 0)` along
`(ε_A, ε_B) = (ε, ε)`, to `(0, 3, 0)` along `(ε, ε²)` and to `(2, 1, 0)` along `(ε, 2ε)`; and along
every sequence `(ε_A, ε_B) → 0` with positive entries, the shares at `A` and at `B` tend to
`(2, 0)`. -/
theorem path_dependent_limits :
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Matrix.realRadius (skeleton.meanMatrix (law r 0 0)) = 1 ∧
      (∀ p : skeleton.Production 0,
        Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r ε ε) 0 p) (𝓝[>] 0)
          (𝓝 (if p.val = 2 then 0 else 3 / 2))) ∧
      (∀ p : skeleton.Production 0,
        Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r ε (ε ^ 2)) 0 p)
          (𝓝[>] 0) (𝓝 (if p.val = 1 then 3 else 0))) ∧
      (∀ p : skeleton.Production 0,
        Tendsto (fun ε => skeleton.chartInv skeleton.unitCharge (law r ε (2 * ε)) 0 p)
          (𝓝[>] 0) (𝓝 (if p.val = 0 then 2 else if p.val = 1 then 1 else 0))) ∧
      ∀ e : ℕ → ℝ × ℝ, (∀ t, 0 < (e t).1 ∧ 0 < (e t).2) → Tendsto e atTop (𝓝 0) →
        ∀ R, R ≠ 0 → ∀ p : skeleton.Production R,
          Tendsto (fun t => skeleton.chartInv skeleton.unitCharge
              (law r (e t).1 (e t).2) R p) atTop
            (𝓝 (if p.val = 0 then 2 else 0)) := by
  rintro r ⟨hr0, hr⟩
  have lim : ∀ {h f g : ℝ → ℝ} {L : ℝ}, Continuous f → Continuous g → g 0 ≠ 0 →
      f 0 / g 0 = L → (∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε = f ε / g ε) → Tendsto h (𝓝[>] 0) (𝓝 L) :=
    fun hf hg hg0 hL heq => hL ▸ (((hf.tendsto 0).div (hg.tendsto 0) hg0).mono_left
      nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.symm)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := meanMatrix_mulVec r 0 0 ![2 * r, 1, 1]
    refine Matrix.realRadius_eq_of_mulVec_eq
      (skeleton.meanMatrix_nonneg (law_nonneg hr0.le hr.le le_rfl (by norm_num) le_rfl
        (by norm_num))) (v := ![2 * r, 1, 1]) (fun i => ?_) zero_le_one (fun i => ?_)
    · rcases Fin.fin3_cases i with rfl | rfl | rfl <;> simp [hr0]
    · rcases Fin.fin3_cases i with rfl | rfl | rfl
      · rw [h0]
        simp
        ring
      · rw [h1]
        simp
      · rw [h2]
        simp
  · intro p
    rcases production_zero_cases p with rfl | rfl | rfl
    · change Tendsto _ _ (𝓝 (3 / 2))
      exact lim (f := fun ε => 3 * r * (2 * ε + 1)) (g := fun ε => 2 * ε + 2 * r)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by field_simp; ring)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) h0 (by linarith)).1]
          field_simp
          ring)
    · change Tendsto _ _ (𝓝 (3 / 2))
      exact lim (f := fun ε => 3 * r * (2 * ε + 1)) (g := fun ε => 2 * ε + 2 * r)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by field_simp; ring)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) h0 (by linarith)).2.1]
          field_simp
          ring)
    · change Tendsto _ _ (𝓝 0)
      exact lim (f := fun ε => 6 * (1 - 2 * r) * ε) (g := fun ε => 2 * ε + 2 * r)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by simp)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) h0 (by linarith)).2.2.1]
          field_simp
          ring)
  · intro p
    rcases production_zero_cases p with rfl | rfl | rfl
    · change Tendsto _ _ (𝓝 0)
      exact lim (f := fun ε => 3 * r * (2 * ε + 1) * ε) (g := fun ε => 2 * ε ^ 2 + r + r * ε)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by simp)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) (by positivity) (by nlinarith)).1]
          field_simp)
    · change Tendsto _ _ (𝓝 (3))
      exact lim (f := fun ε => 3 * r * (2 * ε ^ 2 + 1)) (g := fun ε => 2 * ε ^ 2 + r + r * ε)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by field_simp; ring)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) (by positivity) (by nlinarith)).2.1]
          field_simp)
    · change Tendsto _ _ (𝓝 0)
      exact lim (f := fun ε => 6 * (1 - 2 * r) * ε ^ 2) (g := fun ε => 2 * ε ^ 2 + r + r * ε)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by simp)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) (by positivity) (by nlinarith)).2.2.1]
          field_simp)
  · intro p
    rcases production_zero_cases p with rfl | rfl | rfl
    · change Tendsto _ _ (𝓝 (2))
      exact lim (f := fun ε => 6 * r * (2 * ε + 1)) (g := fun ε => 4 * ε + 3 * r)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by field_simp; ring)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) (by linarith) (by linarith)).1]
          field_simp
          ring)
    · change Tendsto _ _ (𝓝 (1))
      exact lim (f := fun ε => 3 * r * (4 * ε + 1)) (g := fun ε => 4 * ε + 3 * r)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by field_simp; ring)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) (by linarith) (by linarith)).2.1]
          field_simp
          ring)
    · change Tendsto _ _ (𝓝 0)
      exact lim (f := fun ε => 12 * (1 - 2 * r) * ε) (g := fun ε => 4 * ε + 3 * r)
        (by fun_prop) (by fun_prop) (by simp; linarith) (by simp)
        (small.mono fun ε ⟨h0, h1⟩ => by
          rw [(chartInv_law hr0 hr h0 (by linarith) (by linarith) (by linarith)).2.2.1]
          field_simp
          ring)
  · intro e he hlim R hR p
    have h1 : Tendsto (fun t => (e t).1) atTop (𝓝 0) :=
      (continuous_fst.tendsto (0 : ℝ × ℝ)).comp hlim
    have h2 : Tendsto (fun t => (e t).2) atTop (𝓝 0) :=
      (continuous_snd.tendsto (0 : ℝ × ℝ)).comp hlim
    have ev1 : ∀ᶠ t in atTop, (e t).1 < 1 / 2 := (tendsto_order.1 h1).2 _ (by norm_num)
    have ev2 : ∀ᶠ t in atTop, (e t).2 < 1 / 2 := (tendsto_order.1 h2).2 _ (by norm_num)
    rcases Fin.fin3_cases R with rfl | rfl | rfl
    · exact absurd rfl hR
    · rcases production_one_cases p with rfl | rfl
      · have hc := ((by fun_prop : Continuous fun x : ℝ => (1 - 2 * x) * (2 + 2 * x)).tendsto
          0).comp h1
        convert hc.congr' ((ev1.and ev2).mono fun t ⟨ha, hb⟩ =>
          ((chartInv_law hr0 hr (he t).1 ha.le (he t).2 hb.le).2.2.2.1).symm) using 2
        simp [stayA]
      · have hc := ((by fun_prop : Continuous fun x : ℝ => 2 * x * (1 + 2 * x)).tendsto
          0).comp h1
        convert hc.congr' ((ev1.and ev2).mono fun t ⟨ha, hb⟩ =>
          ((chartInv_law hr0 hr (he t).1 ha.le (he t).2 hb.le).2.2.2.2.1).symm) using 2
        simp [exitA]
    · rcases production_two_cases p with rfl | rfl
      · have hc := ((by fun_prop : Continuous fun x : ℝ => (1 - 2 * x) * (2 + 2 * x)).tendsto
          0).comp h2
        convert hc.congr' ((ev1.and ev2).mono fun t ⟨ha, hb⟩ =>
          ((chartInv_law hr0 hr (he t).1 ha.le (he t).2 hb.le).2.2.2.2.2.1).symm) using 2
        simp [stayB]
      · have hc := ((by fun_prop : Continuous fun x : ℝ => 2 * x * (1 + 2 * x)).tendsto
          0).comp h2
        convert hc.congr' ((ev1.and ev2).mono fun t ⟨ha, hb⟩ =>
          ((chartInv_law hr0 hr (he t).1 ha.le (he t).2 hb.le).2.2.2.2.2.2).symm) using 2
        simp [exitB]

/-- **The expected charges at every charge** `γ`, under the rows `law r ε_A ε_B` of the path witness
skeleton, for `0 ≤ r < 1/2` and `0 < ε_A, ε_B ≤ 1/2`: `Γ̄(A)` is the charge per node of the row of
`A` over `2ε_A`, `Γ̄(B)` that of the row of `B` over `2ε_B`, and `Γ̄(S)` is the charge per node of
the row of `S` plus `r·Γ̄(A) + r·Γ̄(B)`. -/
theorem expectedCharge_law_of_charge (γ : skeleton.ProdFun) {r εA εB : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) (hA0 : 0 < εA) (hA : εA ≤ 1 / 2) (hB0 : 0 < εB) (hB : εB ≤ 1 / 2) :
    skeleton.expectedCharge γ (law r εA εB) =
      ![r * γ 0 pA + r * γ 0 pB + (1 - 2 * r) * γ 0 ps +
          r * (((1 / 2 - εA) * γ 1 stayA + (1 / 2 + εA) * γ 1 exitA) / (2 * εA)) +
          r * (((1 / 2 - εB) * γ 2 stayB + (1 / 2 + εB) * γ 2 exitB) / (2 * εB)),
        ((1 / 2 - εA) * γ 1 stayA + (1 / 2 + εA) * γ 1 exitA) / (2 * εA),
        ((1 / 2 - εB) * γ 2 stayB + (1 / 2 + εB) * γ 2 exitB) / (2 * εB)] := by
  refine ((affine_iff_eq_expectedCharge skeleton
    (isSubcriticalLaw_law hr0 hr hA0 hA hB0 hB) _).1 fun R => ?_).symm
  obtain ⟨h0, h1, h2⟩ := meanMatrix_mulVec r εA εB
    ![r * γ 0 pA + r * γ 0 pB + (1 - 2 * r) * γ 0 ps +
          r * (((1 / 2 - εA) * γ 1 stayA + (1 / 2 + εA) * γ 1 exitA) / (2 * εA)) +
          r * (((1 / 2 - εB) * γ 2 stayB + (1 / 2 + εB) * γ 2 exitB) / (2 * εB)),
        ((1 / 2 - εA) * γ 1 stayA + (1 / 2 + εA) * γ 1 exitA) / (2 * εA),
        ((1 / 2 - εB) * γ 2 stayB + (1 / 2 + εB) * γ 2 exitB) / (2 * εB)]
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · rw [h0, chargePerNode_apply, sum_production_zero]
    simp [law, pA, pB, ps]
    ring
  · rw [h1, chargePerNode_apply, sum_production_one]
    simp [law, stayA, exitA]
    field_simp
    ring
  · rw [h2, chargePerNode_apply, sum_production_two]
    simp [law, stayB, exitB]
    field_simp
    ring

/-- **The limits at `S` move with the charge.** On the path witness skeleton, at every positive
charge `γ`, for `0 < r < 1/2` and `κ > 0`, along the rows `law r ε (κε)` as `ε ↓ 0`, the read-off
shares at `S` (in the order `⟨A⟩`, `⟨B⟩`, `s`) tend to `3κg_A/(κg_A + g_B)`, `3g_B/(κg_A + g_B)` and
`0`, where `g_A` and `g_B` are the sums of the charges of the two productions of `A` and of `B`. -/
theorem tendsto_chartInv_law_ratio_of_charge {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {κ : ℝ}
    (hκ : 0 < κ) (p : skeleton.Production 0) :
    Tendsto (fun ε => skeleton.chartInv γ (law r ε (κ * ε)) 0 p) (𝓝[>] 0)
      (𝓝 (if p.val = 0 then
          3 * (κ * ∑ q, γ 1 q) / (κ * ∑ q, γ 1 q + ∑ q, γ 2 q)
        else if p.val = 1 then
          3 * (∑ q, γ 2 q) / (κ * ∑ q, γ 1 q + ∑ q, γ 2 q)
        else 0)) := by
  rw [sum_production_one, sum_production_two]
  have hcA : 0 < γ 1 stayA + γ 1 exitA := add_pos (hγ _ _) (hγ _ _)
  have hcB : 0 < γ 2 stayB + γ 2 exitB := add_pos (hγ _ _) (hγ _ _)
  have hn0 : (skeleton.n 0 : ℝ) = 3 := by simp [Skeleton.n, skeleton]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min (1 / 4) (1 / (4 * κ))) :=
    Ioo_mem_nhdsGT (by positivity)
  -- numerators and denominator after multiplication by `ε`
  let nA : ℝ → ℝ := fun ε => ((1 / 2 - ε) * γ 1 stayA + (1 / 2 + ε) * γ 1 exitA) / 2
  let nB : ℝ → ℝ := fun ε => ((1 / 2 - κ * ε) * γ 2 stayB + (1 / 2 + κ * ε) * γ 2 exitB) / (2 * κ)
  let D : ℝ → ℝ := fun ε =>
    ε * (r * γ 0 pA + r * γ 0 pB + (1 - 2 * r) * γ 0 ps) + r * nA ε + r * nB ε
  have hd : 0 < κ * (γ 1 stayA + γ 1 exitA) + (γ 2 stayB + γ 2 exitB) := by positivity
  have hD0' : D 0 = r * (κ * (γ 1 stayA + γ 1 exitA) + (γ 2 stayB + γ 2 exitB)) / (4 * κ) := by
    simp only [D, nA, nB]
    field_simp
    ring
  have hD0 : D 0 ≠ 0 := hD0' ▸ by positivity
  have hrep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D ε ≠ 0 ∧
      skeleton.chartInv γ (law r ε (κ * ε)) 0 pA = 3 * r * (ε * γ 0 pA + nA ε) / D ε ∧
      skeleton.chartInv γ (law r ε (κ * ε)) 0 pB = 3 * r * (ε * γ 0 pB + nB ε) / D ε ∧
      skeleton.chartInv γ (law r ε (κ * ε)) 0 ps = 3 * (1 - 2 * r) * (ε * γ 0 ps) / D ε := by
    have hDcont : Continuous D := by simp only [D, nA, nB]; fun_prop
    filter_upwards [hsmall, (hDcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_ne hD0]
      with ε ⟨h0, h1⟩ hDε
    have hk : κ * ε ≤ 1 / 2 := by
      have := (h1.trans_le (min_le_right _ _)).le
      calc κ * ε ≤ κ * (1 / (4 * κ)) := mul_le_mul_of_nonneg_left this hκ.le
        _ = 1 / 4 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hΓ := expectedCharge_law_of_charge γ hr0.le hr h0
      ((h1.trans_le (min_le_left _ _)).le.trans (by norm_num)) (mul_pos hκ h0) hk
    have hxS : r * γ 0 pA + r * γ 0 pB + (1 - 2 * r) * γ 0 ps +
        r * (((1 / 2 - ε) * γ 1 stayA + (1 / 2 + ε) * γ 1 exitA) / (2 * ε)) +
        r * (((1 / 2 - κ * ε) * γ 2 stayB + (1 / 2 + κ * ε) * γ 2 exitB) / (2 * (κ * ε))) =
        D ε / ε := by
      simp only [D, nA, nB]
      field_simp
    refine ⟨hDε, ?_, ?_, ?_⟩
    all_goals
      simp only [chartInv_apply, prodChargeAtExpected, prodChargeFun_apply, hΓ,
        Fin.sum_univ_three, hn0]
      simp only [Matrix.cons_val_zero, hxS]
      simp [skeleton, law, pA, pB, ps, nA, nB]
      field_simp
  have lim : ∀ {h f : ℝ → ℝ} {L : ℝ}, Continuous f → f 0 / D 0 = L →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε = f ε / D ε) → Tendsto h (𝓝[>] 0) (𝓝 L) := by
    intro h f L hf hL heq
    have hDcont : Continuous D := by simp only [D, nA, nB]; fun_prop
    exact hL ▸ (((hf.tendsto 0).div (hDcont.tendsto 0) hD0).mono_left
      nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.symm)
  rcases production_zero_cases p with rfl | rfl | rfl
  · refine lim (f := fun ε => 3 * r * (ε * γ 0 pA + nA ε)) (by simp only [nA]; fun_prop) ?_
      (hrep.mono fun _ h => h.2.1)
    rw [hD0']
    simp only [nA, pA, if_true]
    field_simp
    ring
  · refine lim (f := fun ε => 3 * r * (ε * γ 0 pB + nB ε)) (by simp only [nB]; fun_prop) ?_
      (hrep.mono fun _ h => h.2.2.1)
    rw [hD0']
    simp only [nB, pB]
    norm_num
    field_simp
    ring
  · refine lim (f := fun ε => 3 * (1 - 2 * r) * (ε * γ 0 ps)) (by fun_prop) ?_
      (hrep.mono fun _ h => h.2.2.2)
    simp [ps]

end PathDependentWallWitness

end PricedGrammars
