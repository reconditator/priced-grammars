/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance

/-!
# Where the right entrance vector is positive

The right entrance vector `ṽ^C` of a critical class `C` is positive exactly on the rules that lie in
`C` or reach `C`.

## Main results

* `DepthTail.IsEntranceRight.pos_iff` — `0 < ṽ^C R` exactly when `R ∈ C` or `R` reaches a rule
  of `C` by a nonempty path of the mean matrix.
* `DepthTail.exists_isEntranceRight_pos_iff` — the same for the vector that
  `DepthTail.exists_isEntranceRight` provides, at its hypotheses.

## Modeling decisions

* Reaching is `Matrix.Reachable` of the mean matrix (a nonempty path), as in the definition of
  `IsEntranceRight`; membership in `C` is stated separately.

## Scope

`IsEntranceRight.pos_iff` assumes only the Perron pair and the entrance property;
`exists_isEntranceRight_pos_iff` assumes `ReducibleCritical F`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The positivity set of the right entrance vector.** `ṽ^C R > 0` exactly when `R` lies in `C` or
reaches `C`. Here `(u, v)` is the Perron pair of `C` and `ṽ^C` is a right entrance vector of `C`. -/
theorem IsEntranceRight.pos_iff {F : MonotonePolySystem V} {C : Set V} {u v vt : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (h : IsEntranceRight F C v vt) (R : V) :
    0 < vt R ↔ R ∈ C ∨ ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c := by
  obtain ⟨h0, hfix, hC, hZ⟩ := h
  have hMnn := F.meanMatrix_nonneg
  have hpow : ∀ k : ℕ, F.meanMatrix ^ k *ᵥ vt = vt := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix]
  constructor
  · intro hp
    by_contra hn
    exact hp.ne' (hZ R fun c hc hr => hn (Or.inr ⟨c, hc, hr⟩))
  · rintro (hR | ⟨c, hc, k, hk, hkp⟩)
    · rw [hC R hR]; exact (huv.1 R hR).2
    · have hc' : 0 < vt c := by rw [hC c hc]; exact (huv.1 c hc).2
      have := congrFun (hpow k) R
      rw [← this]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_pos' (fun S _ => mul_nonneg (Matrix.pow_apply_nonneg hMnn k R S) (h0 S))
        ⟨c, Finset.mem_univ c, mul_pos hkp hc'⟩

/-- **A right entrance vector exists, and where it is positive**: at a reducible critical system, a
critical class `C` with Perron pair `(u, v)` has a right entrance vector, positive exactly on the
rules in `C` or reaching `C`. -/
theorem exists_isEntranceRight_pos_iff {F : MonotonePolySystem V} (hF : ReducibleCritical F)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) :
    ∃ vt, IsEntranceRight F C v vt ∧
      ∀ R, 0 < vt R ↔ R ∈ C ∨ ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c := by
  obtain ⟨vt, h⟩ := exists_isEntranceRight hF hC huv
  exact ⟨vt, h, h.pos_iff huv⟩

end PricedGrammars.DepthTail
