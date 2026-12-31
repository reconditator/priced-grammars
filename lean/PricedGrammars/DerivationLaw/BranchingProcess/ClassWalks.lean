/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.BlockOnReachConvex
public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition

/-!
# Walks that meet critical classes

Walks of a given length from one rule to another that meet a given number of critical classes of a
nonnegative matrix, and their relation to the critical height: a walk meets at most as many classes
as the critical height of its start, and, when `R` reaches `S` or is `S`, the greatest number met by
a walk from `R` to `S` is the critical height of `R` in the block of the rules between them. Blocks
on reach-convex sets keep the critical classes inside the set and the walks between its rules.

## Main definitions

* `HasClassWalk` — a walk of length `n` from `R` to `S` that meets `k` critical classes.

## Main results

* `isCriticalClass_blockOn_iff`: the critical classes of the block on a reach-convex set.
* `HasClassWalk.le_ruleHeight`: a walk from `R` meets at most as many critical classes as the
  critical height of `R`.
* `exists_hasClassWalk_of_le_ruleHeight`: walks along the critical height.
* `hasClassWalk_blockOn_iff`: walks between two rules of a reach-convex set, in the block.
* `le_ruleHeight_between_iff`: the critical height between two rules.

## Modeling decisions

* A walk is a sequence of rules with positive entries from each to the next; each of the classes it
  meets holds one of its rules.

## Scope

* Finitely many rules, nonnegative matrices.

## Tags

critical class, critical height, walk
-/

@[expose] public section

open Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- **The critical classes of the block on a reach-convex set** are the critical classes of the
matrix inside the set. Here the matrix is nonnegative. -/
theorem isCriticalClass_blockOn_iff (hA : ∀ i j, 0 ≤ A i j) {U : Set V} (hU : IsReachConvex A U)
    {C : Set V} : IsCriticalClass (A.blockOn U) C ↔ IsCriticalClass A C ∧ C ⊆ U := by
  constructor
  · rintro ⟨hC, hrad⟩
    have hsub : C ⊆ U := fun c hc => (mem_and_mem_of_reachable_blockOn (hC.connected c hc c hc)).1
    refine ⟨⟨⟨hC.nonempty, fun a ha b hb =>
      ((IsReachConvex.reachable_blockOn_iff hA hU).1 (hC.connected a ha b hb)).2.2, ?_⟩, ?_⟩, hsub⟩
    · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
      have hv : v ∈ U := hU c' (hsub hc') c (hsub hc) v hcv hvc
      exact hC.maximal v ⟨c, hc, (IsReachConvex.reachable_blockOn_iff hA hU).2 ⟨hv, hsub hc, hvc⟩⟩
        ⟨c', hc', (IsReachConvex.reachable_blockOn_iff hA hU).2 ⟨hsub hc', hv, hcv⟩⟩
    · rwa [Matrix.blockOn_blockOn_of_subset A hsub] at hrad
  · rintro ⟨⟨hC, hrad⟩, hsub⟩
    refine ⟨⟨hC.nonempty, fun a ha b hb =>
      (IsReachConvex.reachable_blockOn_iff hA hU).2 ⟨hsub ha, hsub hb, hC.connected a ha b hb⟩, ?_⟩,
        ?_⟩
    · rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
      exact hC.maximal v ⟨c, hc, ((IsReachConvex.reachable_blockOn_iff hA hU).1 hvc).2.2⟩
        ⟨c', hc', ((IsReachConvex.reachable_blockOn_iff hA hU).1 hcv).2.2⟩
    · rwa [Matrix.blockOn_blockOn_of_subset A hsub]

/-- A common multiple of the periods for `A` is one for the block on every reach-convex set. Here
the matrix is nonnegative. -/
theorem IsPeriodMultiple.blockOn (hA : ∀ i j, 0 ≤ A i j) {U : Set V} (hU : IsReachConvex A U)
    {H : ℕ} (hM : IsPeriodMultiple A H) : IsPeriodMultiple (A.blockOn U) H := fun C hC c hc => by
  obtain ⟨hC', hsub⟩ := (isCriticalClass_blockOn_iff hA hU).1 hC
  filter_upwards [hM C hC' c hc] with m hm
  rwa [IsReachConvex.pow_blockOn_apply hA hU _ (hsub hc) (hsub hc)]

/-! ### Walks that meet critical classes -/

/-- **A walk of length `n` from `R` to `S` that meets `k` critical classes of `A`**: rules
`R = w 0, …, w n = S` with positive entries from each to the next, and `k` different critical
classes, each holding a rule of the walk. -/
def HasClassWalk (A : Matrix V V ℝ) (k n : ℕ) (R S : V) : Prop :=
  ∃ w : ℕ → V, w 0 = R ∧ w n = S ∧ (∀ i < n, 0 < A (w i) (w (i + 1))) ∧
    ∃ s : Finset (Set V), s.card = k ∧ ∀ C ∈ s, IsCriticalClass A C ∧ ∃ i ≤ n, w i ∈ C

/-- A walk gives a positive entry of the power of its length. Here the matrix is nonnegative. -/
theorem HasClassWalk.pow_pos (hA : ∀ i j, 0 ≤ A i j) {k n : ℕ} {R S : V}
    (h : HasClassWalk A k n R S) :
    0 < (A ^ n) R S := by
  obtain ⟨w, h0, hn, hw, -⟩ := h
  have := pow_pos_of_walk hA hw (Nat.zero_le n) le_rfl
  rwa [Nat.sub_zero, h0, hn] at this

/-- With no class asked for, a walk is a positive entry of a power. Here the matrix is nonnegative.
-/
theorem hasClassWalk_zero_iff (hA : ∀ i j, 0 ≤ A i j) {n : ℕ} {R S : V} :
    HasClassWalk A 0 n R S ↔ 0 < (A ^ n) R S := by
  refine ⟨HasClassWalk.pow_pos hA, fun h => ?_⟩
  obtain ⟨w, h0, hn, hw⟩ := Matrix.exists_walk hA n R S h
  exact ⟨w, h0, hn, hw, ∅, rfl, fun C hC => absurd hC (Finset.notMem_empty C)⟩

/-- A walk that meets `k` critical classes meets any smaller number. -/
theorem HasClassWalk.mono {k k' n : ℕ} {R S : V} (hk : k' ≤ k) (h : HasClassWalk A k n R S) :
    HasClassWalk A k' n R S := by
  obtain ⟨w, h0, hn, hw, s, hs, hsC⟩ := h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hk.trans hs.ge)
  exact ⟨w, h0, hn, hw, t, ht, fun C hC => hsC C (hts hC)⟩

/-- A walk may be extended backwards along a positive entry of a power. Here the matrix is
nonnegative. -/
theorem HasClassWalk.prepend (hA : ∀ i j, 0 ≤ A i j) {k m n : ℕ} {R T S : V}
    (hRT : 0 < (A ^ m) R T) (h : HasClassWalk A k n T S) : HasClassWalk A k (m + n) R S := by
  obtain ⟨v, v0, vm, hv⟩ := Matrix.exists_walk hA m R T hRT
  obtain ⟨w, h0, hn, hw, s, hs, hsC⟩ := h
  have hge : ∀ i, (fun i => if i < m then v i else w (i - m)) (m + i) = w i := fun i => by
    change (if m + i < m then v (m + i) else w (m + i - m)) = w i
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  refine ⟨fun i => if i < m then v i else w (i - m), ?_, hge n ▸ hn, fun i hi => ?_, s, hs,
    fun C hC => ⟨(hsC C hC).1, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · change (if 0 < 0 then v 0 else w (0 - 0)) = R
      rw [if_neg (lt_irrefl 0), Nat.sub_zero, h0, ← vm, v0]
    · change (if 0 < m then v 0 else w (0 - m)) = R
      rw [if_pos hm, v0]
  · change 0 < A (if i < m then v i else w (i - m)) (if i + 1 < m then v (i + 1) else w (i + 1 - m))
    by_cases h1 : i + 1 < m
    · rw [if_pos h1, if_pos (by omega)]
      exact hv i (by omega)
    · by_cases h2 : i < m
      · rw [if_neg h1, if_pos h2, show i + 1 - m = 0 by omega, h0, ← vm,
          show m = i + 1 by omega]
        exact hv i h2
      · rw [if_neg h1, if_neg h2, show i + 1 - m = i - m + 1 by omega]
        exact hw (i - m) (by omega)
  · obtain ⟨i, hi, hiC⟩ := (hsC C hC).2
    exact ⟨m + i, by omega, by rwa [hge i]⟩

/-- **A walk from `R` meets at most as many critical classes as the critical height of `R`.** Here
the matrix is nonnegative. -/
theorem HasClassWalk.le_ruleHeight (hA : ∀ i j, 0 ≤ A i j) {k n : ℕ} {R S : V}
    (h : HasClassWalk A k n R S) : k ≤ ruleHeight A R := by
  obtain ⟨w, h0, hn, hw, s, rfl, hsC⟩ := h
  have hmaps : ∀ C ∈ s, classHeight A C ∈ Finset.Icc 1 (ruleHeight A R) := fun C hC => by
    obtain ⟨hCc, i, hi, hiC⟩ := hsC C hC
    refine Finset.mem_Icc.2 ⟨one_le_classHeight hA hCc, classHeight_le_ruleHeight hCc ?_⟩
    rw [← h0]
    exact reachesClass_of_forall_apply_pos hA (fun l hl => hw l (by omega)) hiC (Nat.zero_le i)
  have hlt : ∀ C ∈ s, ∀ C' ∈ s, C ≠ C' → ∀ i ≤ n, ∀ i' ≤ n, w i ∈ C → w i' ∈ C' → i ≤ i' →
      classHeight A C' < classHeight A C := fun C hC C' hC' hne i _ i' hi' hiC hiC' hii => by
    refine classHeight_lt_of_classAbove hA (hsC C hC).1 (hsC C' hC').1
      ⟨hne, w i, hiC, w i', hiC', ?_⟩
    rcases Nat.eq_or_lt_of_le hii with e | hlt
    · exact absurd (IsClass.eq_of_mem (hsC C hC).1.1 (hsC C' hC').1.1 hiC (e ▸ hiC')) hne
    · exact reachable_of_forall_apply_pos hA hw hlt hi'
  have hinj : Set.InjOn (classHeight A) (s : Set (Set V)) := fun C hC C' hC' he => by
    by_contra hne
    obtain ⟨i, hi, hiC⟩ := (hsC C hC).2
    obtain ⟨i', hi', hiC'⟩ := (hsC C' hC').2
    rcases le_total i i' with hii | hii
    · exact (hlt C hC C' hC' hne i hi i' hi' hiC hiC' hii).ne' he
    · exact (hlt C' hC' C hC (Ne.symm hne) i' hi' i hi hiC' hiC hii).ne he
  have := Finset.card_le_card_of_injOn (classHeight A) hmaps hinj
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this

/-- **Walks along the critical height.** When `R` is `S` or reaches `S`, and so does every rule
reached from `R`, some walk from `R` to `S` meets as many critical classes as the critical height of
`R`. Here the matrix is nonnegative. -/
theorem exists_hasClassWalk_of_le_ruleHeight (hA : ∀ i j, 0 ≤ A i j) {S : V} {k : ℕ} {R : V}
    (hS : ∀ T, T = R ∨ A.Reachable R T → T = S ∨ A.Reachable T S) (hk : k ≤ ruleHeight A R) :
    ∃ n, HasClassWalk A k n R S := by
  induction k generalizing R with
  | zero =>
    rcases hS R (Or.inl rfl) with h | ⟨n, -, hn⟩
    · exact ⟨0, (hasClassWalk_zero_iff hA).2 (by
        rw [h, pow_zero, Matrix.one_apply_eq]; exact one_pos)⟩
    · exact ⟨n, (hasClassWalk_zero_iff hA).2 hn⟩
  | succ k ih =>
    obtain ⟨C, hC, c, hc, hRc, hrest⟩ := (add_one_le_ruleHeight_iff hA).1 hk
    have hstep : ∀ T, A.Reachable c T → ∀ X, X = T ∨ A.Reachable T X → X = S ∨ A.Reachable X S :=
      fun T hcT X hX => hS X (Or.inr (hX.elim (fun h => h ▸ hRc.trans hA hcT)
        fun h => (hRc.trans hA hcT).trans hA h))
    obtain ⟨a, -, ha⟩ := hRc
    -- a walk from `c` that meets `k` classes other than `C`
    obtain ⟨b, w, w0, wb, hw, s, hs, hsC, hCs⟩ : ∃ (b : ℕ) (w : ℕ → V), w 0 = c ∧ w b = S ∧
        (∀ i < b, 0 < A (w i) (w (i + 1))) ∧ ∃ s : Finset (Set V), s.card = k ∧
          (∀ D ∈ s, IsCriticalClass A D ∧ ∃ i ≤ b, w i ∈ D) ∧ C ∉ s := by
      rcases hrest with rfl | ⟨Y, hY, hcY, hkY⟩
      · have hcc := hC.1.connected c hc c hc
        obtain ⟨b, hb⟩ : ∃ b, 0 < (A ^ b) c S := by
          rcases hstep c hcc c (Or.inl rfl) with h | ⟨b, -, hb⟩
          · exact ⟨0, by rw [h, pow_zero, Matrix.one_apply_eq]; exact one_pos⟩
          · exact ⟨b, hb⟩
        obtain ⟨w, w0, wb, hw⟩ := Matrix.exists_walk hA b c S hb
        exact ⟨b, w, w0, wb, hw, ∅, rfl, fun D hD => absurd hD (Finset.notMem_empty D),
          Finset.notMem_empty C⟩
      · obtain ⟨m, hm⟩ := ih (hstep Y hcY) hkY
        obtain ⟨e, -, he⟩ := hcY
        -- the classes met after `Y` are not `C`
        obtain ⟨v, v0, vm, hv, s, hs, hsD⟩ := hm
        obtain ⟨u, u0, ue, hu⟩ := Matrix.exists_walk hA e c Y he
        have hCs : C ∉ s := fun hCs => by
          obtain ⟨-, i, hi, hiC⟩ := hsD C hCs
          refine hY (hC.1.maximal Y ⟨v i, hiC, ?_⟩ ⟨c, hc, ⟨e, ?_, he⟩⟩)
          · rcases Nat.eq_zero_or_pos i with rfl | hi0
            · rw [v0] at hiC; exact absurd hiC hY
            · rw [← v0]; exact reachable_of_forall_apply_pos hA hv hi0 hi
          · rcases Nat.eq_zero_or_pos e with rfl | he0
            · rw [pow_zero, Matrix.one_apply] at he
              by_cases hcY : c = Y
              · exact absurd (hcY ▸ hc) hY
              · rw [if_neg hcY] at he; exact absurd he (lt_irrefl 0)
            · exact he0
        have hge : ∀ i, (fun i => if i < e then u i else v (i - e)) (e + i) = v i := fun i => by
          change (if e + i < e then u (e + i) else v (e + i - e)) = v i
          rw [if_neg (by omega), Nat.add_sub_cancel_left]
        refine ⟨e + m, fun i => if i < e then u i else v (i - e), ?_, hge m ▸ vm, fun i hi => ?_, s,
          hs, fun D hD => ⟨(hsD D hD).1, ?_⟩, hCs⟩
        · rcases Nat.eq_zero_or_pos e with rfl | he0
          · change (if 0 < 0 then u 0 else v (0 - 0)) = c
            rw [if_neg (lt_irrefl 0), Nat.sub_zero, v0, ← ue, u0]
          · change (if 0 < e then u 0 else v (0 - e)) = c
            rw [if_pos he0, u0]
        · change 0 < A (if i < e then u i else v (i - e))
            (if i + 1 < e then u (i + 1) else v (i + 1 - e))
          by_cases h1 : i + 1 < e
          · rw [if_pos h1, if_pos (by omega)]
            exact hu i (by omega)
          · by_cases h2 : i < e
            · rw [if_neg h1, if_pos h2, show i + 1 - e = 0 by omega, v0, ← ue,
                show e = i + 1 by omega]
              exact hu i h2
            · rw [if_neg h1, if_neg h2, show i + 1 - e = i - e + 1 by omega]
              exact hv (i - e) (by omega)
        · obtain ⟨i, hi, hiD⟩ := (hsD D hD).2
          exact ⟨e + i, by omega, by rwa [hge i]⟩
    classical
    refine ⟨a + b, HasClassWalk.prepend hA ha ⟨w, w0, wb, hw, insert C s, ?_, fun D hD => ?_⟩⟩
    · rw [Finset.card_insert_of_notMem hCs, hs]
    · rcases Finset.mem_insert.1 hD with rfl | hD
      · exact ⟨hC, 0, Nat.zero_le b, w0 ▸ hc⟩
      · exact hsC D hD

/-- **Walks between two rules of a reach-convex set meet the same critical classes in the block on
the set.** Here the matrix is nonnegative. -/
theorem hasClassWalk_blockOn_iff (hA : ∀ i j, 0 ≤ A i j) {U : Set V} (hU : IsReachConvex A U)
    {k n : ℕ} {R S : V} (hR : R ∈ U) (hS : S ∈ U) :
    HasClassWalk (A.blockOn U) k n R S ↔ HasClassWalk A k n R S := by
  constructor
  · rintro ⟨w, h0, hn, hw, s, hs, hsC⟩
    refine ⟨w, h0, hn, fun i hi => (hw i hi).trans_le (Matrix.blockOn_le hA U _ _), s, hs,
      fun C hC => ⟨((isCriticalClass_blockOn_iff hA hU).1 (hsC C hC).1).1, (hsC C hC).2⟩⟩
  · rintro ⟨w, h0, hn, hw, s, hs, hsC⟩
    have hmem : ∀ i ≤ n, w i ∈ U := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact h0 ▸ hR
      · rcases Nat.eq_or_lt_of_le hi with rfl | hin
        · exact hn ▸ hS
        · exact hU R hR S hS _ (h0 ▸ reachable_of_forall_apply_pos hA hw hi0 hi)
            (hn ▸ reachable_of_forall_apply_pos hA hw hin le_rfl)
    refine ⟨w, h0, hn, fun i hi => ?_, s, hs, fun C hC => ⟨?_, (hsC C hC).2⟩⟩
    · rw [Matrix.blockOn_of_mem (hmem i hi.le) (hmem (i + 1) hi)]
      exact hw i hi
    · obtain ⟨hCc, i, hi, hiC⟩ := hsC C hC
      exact (isCriticalClass_blockOn_iff hA hU).2 ⟨hCc, fun c hc =>
        hU _ (hmem i hi) _ (hmem i hi) c (hCc.1.connected _ hiC c hc) (hCc.1.connected c hc _ hiC)⟩

/-- **The critical height between two rules.** Let `R` reach `S`, or be `S`. In the block of the
matrix on the rules between `R` and `S` the critical height of `R` is at least `k` exactly when some
walk from `R` to `S` meets `k` critical classes. Here the matrix is nonnegative. -/
theorem le_ruleHeight_between_iff (hA : ∀ i j, 0 ≤ A i j) {R S : V} (hRS : S = R ∨ A.Reachable R S)
    {k : ℕ} : k ≤ ruleHeight (A.blockOn (between A R S)) R ↔ ∃ n, HasClassWalk A k n R S := by
  have hU := isReachConvex_between hA R S
  have hR : R ∈ between A R S := ⟨Or.inl rfl, hRS.imp_left Eq.symm⟩
  have hS : S ∈ between A R S := ⟨hRS, Or.inl rfl⟩
  have hB : ∀ i j, 0 ≤ A.blockOn (between A R S) i j := Matrix.blockOn_nonneg hA _
  constructor
  · intro hk
    have hto : ∀ T, T = R ∨ (A.blockOn (between A R S)).Reachable R T →
        T = S ∨ (A.blockOn (between A R S)).Reachable T S := fun T hT => by
      have hTU : T ∈ between A R S := hT.elim (fun h => h ▸ hR) fun h =>
        ((IsReachConvex.reachable_blockOn_iff hA hU).1 h).2.1
      exact hTU.2.imp_right fun h => (IsReachConvex.reachable_blockOn_iff hA hU).2 ⟨hTU, hS, h⟩
    obtain ⟨n, hn⟩ := exists_hasClassWalk_of_le_ruleHeight hB hto hk
    exact ⟨n, (hasClassWalk_blockOn_iff hA hU hR hS).1 hn⟩
  · rintro ⟨n, hn⟩
    exact ((hasClassWalk_blockOn_iff hA hU hR hS).2 hn).le_ruleHeight hB

end PricedGrammars.DepthTail
