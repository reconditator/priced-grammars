import Store6
/- Store7.lean -- seventh part: a grammar without any cycle, solved charges on the countable grammars, checkpoints, an accepted derivation. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section

/-! ### countable: solved charges -/
theorem mixedCShares_apply (R : Fin 3) (p : mixedC.Production R) : 0 < mixedCShares R p ∧ mixedCShares R p ≠ ⊤ := mixedCShares_unnormalized R p
theorem mixedC_reach (R : Fin 3) : mixedC.Reach 0 R := Skeleton.reach_toCountableSkeleton_iff.2 (mixed_reach R)
theorem mixedC_productive (R : Fin 3) : mixedC.IsProductive R := Skeleton.isProductive_toCountableSkeleton_iff.2 (mixed_productive R)
theorem mixedC_onReach (s : Fin 3) : mixedC.IsSolvedChargeOnReach s mixedCCharge mixedCShares (mixedC.chargedLfp mixedCCharge mixedCShares) :=
  (CountableSkeleton.isSolvedCharge_chargedLfp mixedC_productive mixedCShares_unnormalized mixedC_floor).isSolvedChargeOnReach
theorem mixedC_lfp : mixedC.IsSolvedCharge mixedCCharge mixedCShares (mixedC.chargedLfp mixedCCharge mixedCShares) :=
  CountableSkeleton.isSolvedCharge_chargedLfp mixedC_productive mixedCShares_unnormalized mixedC_floor
theorem ladderShares_apply (R : ℕ) (p : ladder.Production R) : 0 < ladderShares R p ∧ ladderShares R p ≠ ⊤ := ladderShares_unnormalized R p
theorem ladder_lfp : ladder.IsSolvedCharge ladderCharge ladderShares (ladder.chargedLfp ladderCharge ladderShares) :=
  CountableSkeleton.isSolvedCharge_chargedLfp ladder_productive ladderShares_unnormalized ladder_floor
theorem ladder_onReach (s : ℕ) : ladder.IsSolvedChargeOnReach s ladderCharge ladderShares (ladder.chargedLfp ladderCharge ladderShares) :=
  ladder_lfp.isSolvedChargeOnReach
theorem ladderShares_scale_le (R : ℕ) : ladder.shareScale ladderShares R ≤ 1 := (ladderShares_scale R).le
def boomCCharge : ∀ R, boomC.Production R → ℝ≥0 := fun _ _ => 1
def boomCShares : ∀ R, boomC.Production R → ℝ≥0∞ := fun _ _ => 1
theorem boomCCharge_pos : boomC.IsPositiveCharge boomCCharge := fun _ _ => one_pos
theorem boomCShares_unnormalized : boomC.IsUnnormalizedShares boomCShares := fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩
theorem boomC_productive (R : Unit) : boomC.IsProductive R := Skeleton.isProductive_toCountableSkeleton_iff.2 (branchOrHalt_productive R)
theorem boomC_floor : boomC.HasPositiveRuleFloor boomCCharge boomCShares := by
  intro R; change ∑' _ : Fin 2, (1 : ℝ≥0∞) / ((1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤
  rw [tsum_fintype]; simp
theorem boomC_lfp : boomC.IsSolvedCharge boomCCharge boomCShares (boomC.chargedLfp boomCCharge boomCShares) :=
  CountableSkeleton.isSolvedCharge_chargedLfp boomC_productive boomCShares_unnormalized boomC_floor

/-! ### a grammar without a cycle: 0 → 1 → 2, each rule with a second production that stops -/
@[reducible] def line : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := ⟨0⟩
  mult R (p : Fin 2) S := if (p : ℕ) = 0 ∧ (S : ℕ) = R + 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem line_productive : line.Productive := fun R => .step (1 : Fin 2) fun S hS => absurd (by simp [line]) hS
theorem line_refs {R S : Fin 3} (h : Refs line R S) : R < S := by
  obtain ⟨p, hp⟩ := h
  by_contra hn
  apply hp
  change (if (p : ℕ) = 0 ∧ (S : ℕ) = R + 1 then 1 else 0) = 0
  rw [if_neg]; rintro ⟨-, h⟩; exact hn (by rw [Fin.lt_def]; omega)
theorem line_reach {R S : Fin 3} (h : ReachByStep line R S) : R < S := by
  induction h with
  | single h => exact line_refs h
  | tail _ h ih => exact ih.trans (line_refs h)
theorem line_acyclic (R : Fin 3) : IsAcyclicComponent line R := by
  have hr : ∀ S, S ∈ component line R → S = R := fun S hS => by
    by_contra hne
    rw [mem_component_iff] at hS
    rcases hS with h | ⟨h, h'⟩
    · exact hne h
    · exact lt_asymm (line_reach h) (line_reach h')
  exact ⟨Finset.eq_singleton_iff_unique_mem.2 ⟨(mem_component_iff _ _ _).2 (Or.inl rfl), hr⟩, fun h => lt_irrefl _ (line_refs h)⟩
theorem line_acyclicBelow (R : Fin 3) : IsAcyclicBelow line R := fun S _ => line_acyclic S
theorem line_acyclicStrictlyBelow (R : Fin 3) : IsAcyclicStrictlyBelow line R := fun S _ => line_acyclic S
def lineCharge : line.ProdFun := fun R (p : Fin 2) => 1 + (R : ℕ) + (p : ℕ)
theorem lineCharge_pos : line.IsPositiveCharge lineCharge := fun R p => by unfold lineCharge; positivity
theorem line_preconditioned : line.IsPreconditioned 0 := by
  have h1 : line.Reach 0 1 := CountFlow.UsedReaches.refl.step (0 : Fin 2) trivial (by simp [line])
  have h2 : line.Reach 0 2 := h1.step (0 : Fin 2) trivial (by simp [line])
  intro R; fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact h1
  · exact h2

/-- one rule with a loop and nothing below it -/
theorem boom_acyclicStrictlyBelow (R : Unit) : IsAcyclicStrictlyBelow branchOrHalt R := fun S h => by
  exact absurd (Subsingleton.elim S R) (fun e : S = R => h.2 ((mem_component_iff _ _ _).2 (Or.inl e)))

/-! ### automaton -/
theorem mixedTree_accepted : mixedAutomaton.IsAcceptedBy mixedTree := by
  refine ⟨true, by simp [mixedAutomaton], ?_⟩
  have h : (mixedAutomaton.evalState mixedTree).isSome := TreeAutomaton.evalState_isSome _ _
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  rw [hq]
  rw [mixedTree, TreeAutomaton.evalState] at hq
  split at hq
  · exact hq.symm
  · exact absurd hq (by simp)
theorem mixedAutomaton_formed : ¬ mixedAutomaton.IsConstrainRefused 0 := mixedAutomaton.not_isConstrainRefused_of_isAcceptedBy mixedTree_accepted

/-! ### checkpoints: from 1 on, always the next whole number above `e` times the last -/
def checkpoints : ℕ → ℕ := StageClock.roundedCheckpoints 1 id
theorem checkpoints_slack : StageClock.IsSlackCheckpoints checkpoints 1 where
  one_le_start := le_rfl
  one_le_slack := le_rfl
  exp_mul_le j := Nat.le_ceil _
  le_exp_mul_add j := (Nat.ceil_lt_add_one (by positivity)).le
end
end HY.Store
