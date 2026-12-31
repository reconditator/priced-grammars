/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses

/-!
# Walks through critical classes in the system unrolled by depth

The system unrolled by depth modulo `H` reads each rule with a depth residue. This module carries
two properties of the system over to it: a common multiple of the periods stays one, and a walk
through `k` critical classes is the same walk with the residue moved by its length.

## Main results

* `IsPeriodMultiple.depthUnrolledMod` — a common multiple of the periods serves the unrolled system.
* `hasClassWalk_depthUnrolledMod_iff` — walks through critical classes, read in the unrolled system.

## Modeling decisions

* The modulus of the unrolling and the multiple of the periods are the same number `H`.

## Scope

* Finite systems.

## Tags

critical class, period, depth residue
-/

@[expose] public section

open MonotonePolySystem

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} (H : ℕ) [NeZero H]

/-- A common multiple `H` of the periods of the critical classes of a system is one of the
system unrolled by depth modulo `H`. -/
theorem IsPeriodMultiple.depthUnrolledMod (hM : IsPeriodMultiple F.meanMatrix H) :
    IsPeriodMultiple (depthUnrolledMod F H).meanMatrix H := by
  rintro Ct hCt ⟨c, i⟩ hc
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
  filter_upwards [hM C hC c (hsub _ hc)] with m hm
  rw [meanMatrix_depthUnrolledMod_pow_apply,
    if_pos (by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero])]
  exact hm

/-- **Walks in the unrolled system.** A walk of `n` steps from `(R, i)` to `(S, s)` that passes
through `k` critical classes is a walk of `n` steps of the system from `R` to `S` that passes
through `k` critical classes, with `s = i + n` modulo `H`. -/
theorem hasClassWalk_depthUnrolledMod_iff {k n : ℕ} {R S : V} {i s : ZMod H} :
    HasClassWalk (depthUnrolledMod F H).meanMatrix k n (R, i) (S, s) ↔
      s = i + n ∧ HasClassWalk F.meanMatrix k n R S := by
  classical
  have hMt := (depthUnrolledMod F H).meanMatrix_nonneg
  constructor
  · intro hn
    have hlen := hn.pow_pos hMt
    rw [meanMatrix_depthUnrolledMod_pow_apply] at hlen
    split_ifs at hlen with hr
    swap
    · exact absurd hlen (lt_irrefl 0)
    obtain ⟨w, h0, hwn, hw, s, hs, hsC⟩ := hn
    refine ⟨hr, fun i => (w i).1, congrArg Prod.fst h0, congrArg Prod.fst hwn, fun i hi => ?_, ?_⟩
    · have h := hw i hi
      rw [show w i = ((w i).1, (w i).2) from rfl, show w (i + 1) =
        ((w (i + 1)).1, (w (i + 1)).2) from rfl, meanMatrix_depthUnrolledMod_apply] at h
      split_ifs at h
      · exact h
      · exact absurd h (lt_irrefl 0)
    · have hex : ∀ Ct : Set (V × ZMod H), ∃ C : Set V, Ct ∈ s →
          IsCriticalClass F.meanMatrix C ∧ ∀ p ∈ Ct, p.1 ∈ C := fun Ct => by
        by_cases h : Ct ∈ s
        · obtain ⟨C, hC⟩ := exists_isCriticalClass_of_depthUnrolledMod H (hsC Ct h).1
          exact ⟨C, fun _ => hC⟩
        · exact ⟨∅, fun h' => absurd h' h⟩
      choose f hf using hex
      refine ⟨s.image f, ?_, fun C hC => ?_⟩
      · rw [Finset.card_image_of_injOn, hs]
        have hle : ∀ Ct ∈ s, ∀ Ct' ∈ s, f Ct = f Ct' → ∀ i ≤ n, ∀ i' ≤ n, w i ∈ Ct → w i' ∈ Ct' →
            i ≤ i' → Ct = Ct' := fun Ct hCt Ct' hCt' he i _ i' hi' hiC hiC' hii => by
          rcases Nat.eq_or_lt_of_le hii with e | hlt
          · exact IsClass.eq_of_mem (hsC Ct hCt).1.1 (hsC Ct' hCt').1.1 hiC (e ▸ hiC')
          · have hr := Matrix.reachable_of_forall_apply_pos hMt hw hlt hi'
            have hb := reachable_depthUnrolledMod_symm F H (hf Ct hCt).1.1 ((hf Ct hCt).2 _ hiC)
              (he ▸ (hf Ct' hCt').2 _ hiC') hr
            exact IsClass.eq_of_mem (hsC Ct hCt).1.1 (hsC Ct' hCt').1.1
              ((hsC Ct hCt).1.1.maximal _ ⟨_, hiC, hb⟩ ⟨_, hiC, hr⟩) hiC'
        intro Ct hCt Ct' hCt' he
        obtain ⟨i, hi, hiC⟩ := (hsC Ct hCt).2
        obtain ⟨i', hi', hiC'⟩ := (hsC Ct' hCt').2
        rcases le_total i i' with hii | hii
        · exact hle Ct hCt Ct' hCt' he i hi i' hi' hiC hiC' hii
        · exact (hle Ct' hCt' Ct hCt he.symm i' hi' i hi hiC' hiC hii).symm
      · obtain ⟨Ct, hCt, rfl⟩ := Finset.mem_image.1 hC
        obtain ⟨-, i, hi, hiC⟩ := hsC Ct hCt
        exact ⟨(hf Ct hCt).1, i, hi, (hf Ct hCt).2 _ hiC⟩
  · rintro ⟨hr, w, h0, hwn, hw, s, hs, hsC⟩
    refine ⟨fun l => (w l, i + (l : ZMod H)), Prod.ext h0 (by simp), Prod.ext hwn hr.symm,
      fun l hl => ?_, ?_⟩
    · rw [meanMatrix_depthUnrolledMod_apply, if_pos (by push_cast; ring)]
      exact hw l hl
    · have hex : ∀ C : Set V, ∃ Ct : Set (V × ZMod H), C ∈ s →
          IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧
            (∃ l ≤ n, (w l, i + (l : ZMod H)) ∈ Ct) ∧ ∀ p ∈ Ct, p.1 ∈ C := fun C => by
        by_cases h : C ∈ s
        · obtain ⟨hC, l, hl, hlC⟩ := hsC C h
          obtain ⟨Ct, hCt, hmem, hsub⟩ :=
            IsCriticalClass.exists_depthUnrolledMod H hC hlC (i + (l : ZMod H))
          exact ⟨Ct, fun _ => ⟨hCt, ⟨l, hl, hmem⟩, hsub⟩⟩
        · exact ⟨∅, fun h' => absurd h' h⟩
      choose f hf using hex
      refine ⟨s.image f, ?_, fun Ct hCt => ?_⟩
      · rw [Finset.card_image_of_injOn, hs]
        intro C hC C' hC' he
        obtain ⟨-, ⟨l, -, hlC⟩, hsub⟩ := hf C hC
        exact IsClass.eq_of_mem (hsC C hC).1.1 (hsC C' hC').1.1 (hsub _ hlC)
          ((hf C' hC').2.2 _ (he ▸ hlC))
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hCt
        exact ⟨(hf C hC).1, (hf C hC).2.1⟩

end PricedGrammars.DepthTail
