/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedBelow
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock

/-!
# The direction of `M^k w` on a critical class

At a reducible critical law with mean matrix `M`, for `w ≥ 0`, if `(M^k w)|_C` converges for a
critical class `C`, its limit is `⟨ũ^C, w⟩ v^C`, where `ũ^C` is the left entrance vector. The rules
referenced from `C` outside `C` reach no critical class, so `(M^k w)` tends to `0` there; the limit
on `C` is then a fixed vector of the irreducible class block, a multiple of the Perron vector, and
the multiple is read off by pairing with `ũ^C`, which is fixed by `M` and supported on `C` and the
rules below it.

## Main results

* `DepthTail.tendsto_pow_mulVec_class` — `(M^k w)_R → ⟨ũ^C, w⟩ v^C_R` for `R ∈ C` and `w ≥ 0`.

## Modeling decisions

* The convergence of `(M^k w)|_C` is a hypothesis (`hconv`).

## Scope

Reducible critical laws; one critical class at a time.

## Tags

critical class, entrance vector, Perron vector, depth tail
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rule reached from a critical class and outside it reaches no critical class. Here the system
is probabilistic with critical mean matrix, no critical class reaches another, and every critical
class branches. -/
theorem mem_noCrit_of_reachable {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {c S : V} (hc : c ∈ C) (hS : S ∉ C)
    (hcS : Matrix.Reachable F.meanMatrix c S) : S ∈ noCrit F.meanMatrix := by
  intro C' hC' c' hc' hSc
  have hcc' := hcS.trans F.meanMatrix_nonneg hSc
  by_cases hCC : C' = C
  · subst hCC
    exact hS (hC.1.maximal S ⟨c', hc', hSc⟩ ⟨c, hc, hcS⟩)
  · exact hF.noCriticalReach C C' hC hC' (Ne.symm hCC) c hc c' hc' hcc'

open scoped Classical in
/-- **The limit of `M^k w` on a critical class is `⟨ũ^C, w⟩ v^C`**, where `(M^k w)_R` converges at
every `R ∈ C`. Here the system is probabilistic with critical mean matrix `M`, no critical class
reaches another, and every critical class branches, `(u^C, v^C)` is the Perron pair of `C`, `ũ^C` is
the left entrance vector of `C`, and `w` is nonnegative. -/
theorem tendsto_pow_mulVec_class {F : MonotonePolySystem V} (hF : ReducibleCritical F) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R))) :
    ∀ R ∈ C, Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 ((ut ⬝ᵥ w) * v R)) := by
  obtain ⟨L, hL⟩ := hconv
  obtain ⟨hpos, hzero, hum, hvm, hdot⟩ := huv
  set M := F.meanMatrix with hMdef
  set L' : V → ℝ := fun S => if S ∈ C then L S else 0 with hL'
  have hsucc : ∀ (k : ℕ) (R : V), ((M ^ (k + 1)) *ᵥ w) R = ∑ S, M R S * ((M ^ k) *ᵥ w) S :=
    Matrix.pow_succ_mulVec_apply_eq_sum M w
  have hlim : ∀ R ∈ C, ∀ S, M R S ≠ 0 →
      Tendsto (fun k : ℕ => ((M ^ k) *ᵥ w) S) atTop (𝓝 (L' S)) := by
    intro R hR S hS
    by_cases hSC : S ∈ C
    · simpa [hL', hSC] using hL S hSC
    · have := tendsto_pow_mulVec_noCrit hF hw (notReach_of_reference hF hC hR hSC hS)
      simpa [hL', hSC] using this
  have hfix : ∀ R ∈ C, L R = ∑ S, M R S * L' S := by
    intro R hR
    have h1 : Tendsto (fun k : ℕ => ((M ^ (k + 1)) *ᵥ w) R) atTop (𝓝 (L R)) :=
      (hL R hR).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ => ((M ^ (k + 1)) *ᵥ w) R) atTop (𝓝 (∑ S, M R S * L' S)) := by
      simp_rw [hsucc]
      refine tendsto_finsetSum _ fun S _ => ?_
      by_cases hS : M R S = 0
      · simp [hS]
      · exact (hlim R hR S hS).const_mul _
    exact tendsto_nhds_unique h1 h2
  -- the limit on `C` is a multiple of the Perron vector
  have hirr := isIrreducible_restrict F C hC.1
  have hvr := mulVec_restrict F C (fun i hi => (hzero i hi).2) hvm
  have hLr : (restrictSystem F C).meanMatrix *ᵥ (fun R : C => L R) = fun R : C => L R := by
    funext R
    rw [Matrix.mulVec, dotProduct, hfix R R.2]
    rw [Matrix.sum_eq_sum_subtype (C := C) (fun S => M R S * L' S)
      (fun S hS => by simp [hL', hS])]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hL', S.2, if_true]
    rfl
  have : Nonempty C := by
    obtain ⟨R, hR⟩ := hC.1.nonempty
    exact ⟨⟨R, hR⟩⟩
  obtain ⟨t, ht⟩ := hirr.eq_smul (z := fun R : C => v R) (w := fun R : C => L R) (r := 1)
    (fun R => (hpos R R.2).2) (fun i => by rw [one_mul]; exact congrFun hvr i)
    (fun i => by rw [one_mul]; exact congrFun hLr i)
  have hLt : ∀ R ∈ C, L R = t * v R := fun R hR => ht ⟨R, hR⟩
  -- the multiple is `⟨ũ, w⟩`
  have hconst : ∀ k : ℕ, ut ⬝ᵥ ((M ^ k) *ᵥ w) = ut ⬝ᵥ w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hut.2.1]
      exact ih
  have hlimS : Tendsto (fun k : ℕ => ut ⬝ᵥ ((M ^ k) *ᵥ w)) atTop (𝓝 (∑ S, ut S * L' S)) := by
    simp only [dotProduct]
    refine tendsto_finsetSum _ fun S _ => ?_
    by_cases hS : ut S = 0
    · simp [hS]
    · refine (?_ : Tendsto (fun k : ℕ => ((M ^ k) *ᵥ w) S) atTop (𝓝 (L' S))).const_mul _
      by_cases hSC : S ∈ C
      · simpa [hL', hSC] using hL S hSC
      · have hreach : ∃ c ∈ C, Matrix.Reachable M c S := by
          by_contra hn
          exact hS (hut.2.2.2 S fun c hc hr => hn ⟨c, hc, hr⟩)
        obtain ⟨c, hc, hcS⟩ := hreach
        have := tendsto_pow_mulVec_noCrit hF hw (mem_noCrit_of_reachable hF hC hc hSC hcS)
        simpa [hL', hSC] using this
  have hsum : ∑ S, ut S * L' S = t := by
    rw [Matrix.sum_eq_sum_subtype (C := C) (fun S => ut S * L' S) (fun S hS => by simp [hL', hS])]
    have : ∀ c : C, ut c * L' c = t * (u c * v c) := fun c => by
      rw [hut.2.2.1 c c.2]; simp [hL', c.2, hLt c c.2]; ring
    simp_rw [this]
    rw [← Finset.mul_sum]
    have h1 := dotProduct_restrict C (u := u) (v := v) (fun i hi => (hzero i hi).1)
    rw [dotProduct] at h1
    rw [h1, hdot, mul_one]
  have ht' : ut ⬝ᵥ w = t := by
    have := tendsto_nhds_unique (hlimS.congr hconst) tendsto_const_nhds
    rw [← hsum]; exact this.symm
  intro R hR
  rw [ht', ← hLt R hR]
  exact hL R hR

end PricedGrammars.DepthTail
