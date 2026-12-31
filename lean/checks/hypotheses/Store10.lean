import Store9
/- Store10.lean -- tenth part: heights, own rates and periods; the grammar that stops at once under any charge and shares; slack; charges. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
/-! ### one rule: every matrix is a number -/
theorem unit_reached (M : Matrix Unit Unit ℝ) (R : Unit) : Matrix.reachedMatrix M R = M := by
  funext i j; simp [Matrix.reachedMatrix, Matrix.rowsOn, Matrix.reachFinset]
theorem unit_ownRate (M : Matrix Unit Unit ℝ) (R : Unit) : M.ownRate R = M.realRadius := by rw [Matrix.ownRate, unit_reached]
theorem subRows_ownRate (R : Unit) : (branchOrHalt.meanMatrix subRows).ownRate R = 1 / 2 := by rw [unit_ownRate, subRows_radius]
theorem critRows_ownRate (R : Unit) : (branchOrHalt.meanMatrix critRows).ownRate R = 1 := by rw [unit_ownRate, critRows_radius]
theorem superRows_ownRate (R : Unit) : (branchOrHalt.meanMatrix superRows).ownRate R = 3 / 2 := by rw [unit_ownRate, superRows_radius]
theorem subRows_ownRate_lt (R : Unit) : (branchOrHalt.meanMatrix subRows).ownRate R < 1 := by rw [subRows_ownRate]; norm_num
theorem subRows_ownRate_le (R : Unit) : (branchOrHalt.meanMatrix subRows).ownRate R ≤ 1 := (subRows_ownRate_lt R).le
theorem subRows_ownRate_pos (R : Unit) : 0 < (branchOrHalt.meanMatrix subRows).ownRate R := by rw [subRows_ownRate]; norm_num
theorem critRows_ownRate_pos (R : Unit) : 0 < (branchOrHalt.meanMatrix critRows).ownRate R := by rw [critRows_ownRate]; norm_num
theorem critRows_ownRate_le (R : Unit) : (branchOrHalt.meanMatrix critRows).ownRate R ≤ 1 := (critRows_ownRate R).le
theorem critRows_ownRate_ge (R : Unit) : 1 ≤ (branchOrHalt.meanMatrix critRows).ownRate R := (critRows_ownRate R).ge
theorem superRows_ownRate_pos (R : Unit) : 0 < (branchOrHalt.meanMatrix superRows).ownRate R := by rw [superRows_ownRate]; norm_num
theorem superRows_ownRate_gt (R : Unit) : 1 < (branchOrHalt.meanMatrix superRows).ownRate R := by rw [superRows_ownRate]; norm_num
theorem superRows_ownRate_ge (R : Unit) : 1 ≤ (branchOrHalt.meanMatrix superRows).ownRate R := (superRows_ownRate_gt R).le
theorem mixedRows_ownRate_lt (R : Fin 3) : (mixed.meanMatrix mixedRows).ownRate R < 1 :=
  (Matrix.ownRate_le_realRadius mixedRows_mean_nonneg R).trans_lt mixedRows_radius_lt
theorem mixedRows_ownRate_le (R : Fin 3) : (mixed.meanMatrix mixedRows).ownRate R ≤ 1 := (mixedRows_ownRate_lt R).le
theorem haltRows_ownRate_lt (R : Unit) : (halt.meanMatrix haltRows).ownRate R < 1 := by rw [unit_ownRate]; exact haltRows_radius_lt
theorem unit_period {M : Matrix Unit Unit ℝ} (R : Unit) (H : ℕ) (hM : 0 < M () ()) : IsLeadingPeriodMultiple M R H := by
  intro C _ _ c h hp
  have h1 := hp.dvd_of_apply_pos 1 (by simpa using hM)
  exact (Nat.dvd_one.1 h1) ▸ one_dvd _
theorem boom_mean_apply (a : ℝ) (i j : Unit) : branchOrHalt.meanMatrix (boomRows a) i j = 2 * a := by rw [boom_mean]; rfl
theorem subRows_period (R : Unit) (H : ℕ) : IsLeadingPeriodMultiple (branchOrHalt.meanMatrix subRows) R H := unit_period R H (by rw [subRows, boom_mean_apply]; norm_num)
theorem critRows_period (R : Unit) (H : ℕ) : IsLeadingPeriodMultiple (branchOrHalt.meanMatrix critRows) R H := unit_period R H (by rw [critRows, boom_mean_apply]; norm_num)
theorem superRows_period (R : Unit) (H : ℕ) : IsLeadingPeriodMultiple (branchOrHalt.meanMatrix superRows) R H := unit_period R H (by rw [superRows, boom_mean_apply]; norm_num)
/-! ### heights -/
theorem ruleHeight_zero {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} (h : ∀ C, ¬ IsCriticalClass M C) (R : V) : ruleHeight M R = 0 :=
  ruleHeight_eq_zero_of_forall_not_reachesClass fun C hC _ => h C hC
theorem criticalHeight_zero {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (h : ∀ C, ¬ IsCriticalClass (G.meanMatrix Q) C) (R : V) :
    G.criticalHeight Q R = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC => ?_)
  exact absurd (Finset.mem_filter.1 hC).2.1.1 (h C)
theorem mixedRows_ruleHeight (R : Fin 3) : ruleHeight (mixed.meanMatrix mixedRows) R = 0 := ruleHeight_zero mixedRows_no_critical R
theorem haltRows_ruleHeight (R : Unit) : ruleHeight (halt.meanMatrix haltRows) R = 0 := ruleHeight_zero haltRows_no_critical R
theorem subRows_ruleHeight (R : Unit) : ruleHeight (branchOrHalt.meanMatrix subRows) R = 0 := ruleHeight_zero subRows_no_critical R
theorem mixedRows_criticalHeight (R : Fin 3) : mixed.criticalHeight mixedRows R = 0 := criticalHeight_zero mixedRows_no_critical R
theorem haltRows_criticalHeight (R : Unit) : halt.criticalHeight haltRows R = 0 := criticalHeight_zero haltRows_no_critical R
theorem subRows_criticalHeight (R : Unit) : branchOrHalt.criticalHeight subRows R = 0 := criticalHeight_zero subRows_no_critical R
theorem critRows_ruleHeight (R : Unit) : ruleHeight (branchOrHalt.meanMatrix critRows) R = 1 := by
  classical
  refine le_antisymm (Finset.sup_le fun C hC => ?_) ?_
  · rw [(critRows_critical_iff C).1 (Finset.mem_filter.1 hC).2.1, critRows_classHeight]
  · rw [← critRows_classHeight]
    exact Finset.le_sup (f := classHeight (branchOrHalt.meanMatrix critRows)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, critRows_critical, Or.inl trivial⟩)
theorem critRows_criticalHeight (R : Unit) : branchOrHalt.criticalHeight critRows R = 1 := by
  rw [criticalHeight_eq_ruleHeight critRows_proper critRows_extinction, critRows_ruleHeight]
theorem critRows_criticalHeight_pos (R : Unit) : 1 ≤ branchOrHalt.criticalHeight critRows R := (critRows_criticalHeight R).ge
theorem critRows_ruleHeight_pos (R : Unit) : 1 ≤ ruleHeight (branchOrHalt.meanMatrix critRows) R := (critRows_ruleHeight R).ge
/-! ### spectral radius in the complex form -/
theorem cplx_lt {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsSubcriticalLaw Q) :
    spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1 := h
theorem mixedRows_cplx : spectralRadius ℂ ((mixed.meanMatrix mixedRows).map Complex.ofReal) < 1 := cplx_lt mixedRows_subcritical
theorem haltRows_cplx : spectralRadius ℂ ((halt.meanMatrix haltRows).map Complex.ofReal) < 1 := cplx_lt haltRows_subcritical
theorem subRows_cplx : spectralRadius ℂ ((branchOrHalt.meanMatrix subRows).map Complex.ofReal) < 1 := cplx_lt subRows_subcritical
theorem critRows_cplx : spectralRadius ℂ ((branchOrHalt.meanMatrix critRows).map Complex.ofReal) = 1 := (Matrix.spectralRadius_eq_one_iff_realRadius _).2 critRows_radius
theorem mixedRows_cplx_le : spectralRadius ℂ ((mixed.meanMatrix mixedRows).map Complex.ofReal) ≤ 1 := mixedRows_cplx.le
theorem haltRows_cplx_le : spectralRadius ℂ ((halt.meanMatrix haltRows).map Complex.ofReal) ≤ 1 := haltRows_cplx.le
theorem subRows_cplx_le : spectralRadius ℂ ((branchOrHalt.meanMatrix subRows).map Complex.ofReal) ≤ 1 := subRows_cplx.le
theorem critRows_cplx_le : spectralRadius ℂ ((branchOrHalt.meanMatrix critRows).map Complex.ofReal) ≤ 1 := critRows_cplx.le
/-! ### finishing -/
theorem finish_pos {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (e : ∀ R, 0 < G.extinctionVector Q R) (R : V) :
    0 < LawVisitation.finishProb Q R := by
  rw [finishProb_eq_ofReal_extinctionVector h]; exact ENNReal.ofReal_pos.2 (e R)
theorem mixedRows_finish (R : Fin 3) : 0 < LawVisitation.finishProb mixedRows R := finish_pos mixedRows_proper mixedRows_extinction R
theorem haltRows_finish (R : Unit) : 0 < LawVisitation.finishProb haltRows R := finish_pos haltRows_proper haltRows_extinction R
theorem critRows_finish (R : Unit) : 0 < LawVisitation.finishProb critRows R := finish_pos critRows_proper critRows_extinction_pos R
theorem superRows_finish (R : Unit) : 0 < LawVisitation.finishProb superRows R := finish_pos superRows_proper superRows_extinction_pos R
/-! ### the grammar that stops at once: positive everything -/
theorem haltRows_charge : halt.IsPositiveCharge haltRows := haltRows_positive
theorem haltRows_shares : halt.IsShareVector haltRows := by rw [haltRows_eq]; exact share_one halt
theorem halt_preconditioned' (R : Unit) : halt.IsPreconditioned R := halt_preconditioned
theorem halt_one_proper : halt.IsProperLaw (fun _ _ => 1) := by rw [← haltRows_eq]; exact haltRows_proper
theorem halt_admissible' (R : Unit) {γ : halt.ProdFun} (h : halt.IsPositiveCharge γ) : halt.IsAdmissibleGrammar R γ := halt_admissible h
theorem boom_admissible (R : Unit) {γ : branchOrHalt.ProdFun} (h : branchOrHalt.IsPositiveCharge γ) : branchOrHalt.IsAdmissibleGrammar R γ :=
  ⟨boom_preconditioned R, branchOrHalt_productive, h.isActiveCharge R⟩
theorem subRows_charge : branchOrHalt.IsPositiveCharge subRows := subRows_positive
theorem mixedRows_charge : mixed.IsPositiveCharge mixedRows := mixedRows_positive
/-! ### the step charge -/
theorem stepAll_isLocal : stepAll.IsLocal := UniformCostFamily.step_isLocal
theorem stepAll_isMerge : stepAll.IsMergeInvariant := UniformCostFamily.step_isMergeInvariant
theorem stepAll_isNaming : stepAll.IsNamingInvariant := stepAll_isLocal.isNamingInvariant
theorem stepAll_contract : stepAll.SatisfiesContract := UniformCostFamily.step_satisfiesContract
theorem stepAll_tickets : stepAll.HasSkeletonTickets := stepAll_contract.ticket
theorem stepAll_charge {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) : (stepAll.family V).charge G = G.stepCharge := rfl
theorem stepAll_pos {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) : G.IsPositiveCharge ((stepAll.family V).charge G) := fun R p => by
  change 0 < 1 + G.cost R p; linarith [G.cost_nonneg R p]
theorem stepAll_admissible {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} (h : G.IsPreconditioned s) (h' : G.Productive) :
    G.IsAdmissibleGrammar s ((stepAll.family V).charge G) := ⟨h, h', (stepAll_pos G).isActiveCharge s⟩
theorem mixed_stepAll (s : Fin 3) (hs : s = 0) : mixed.IsAdmissibleGrammar s ((stepAll.family (Fin 3)).charge mixed) := hs ▸ stepAll_admissible mixed_preconditioned mixed_productive
theorem mixed_stepAll₀ : mixed.IsAdmissibleGrammar 0 ((stepAll.family (Fin 3)).charge mixed) := mixed_stepAll 0 rfl
theorem halt_stepAll (s : Unit) : halt.IsAdmissibleGrammar s ((stepAll.family Unit).charge halt) := stepAll_admissible (halt_preconditioned' s) (haltOn_productive Unit)
theorem boom_stepAll (s : Unit) : branchOrHalt.IsAdmissibleGrammar s ((stepAll.family Unit).charge branchOrHalt) := stepAll_admissible (boom_preconditioned s) branchOrHalt_productive
theorem checkpoints_slack_ge {σ : ℝ} (h : 1 ≤ σ) : StageClock.IsSlackCheckpoints checkpoints σ :=
  ⟨checkpoints_slack.one_le_start, h, checkpoints_slack.exp_mul_le, fun j => (checkpoints_slack.le_exp_mul_add j).trans (by linarith)⟩
theorem checkpoints_slack_two : StageClock.IsSlackCheckpoints checkpoints 2 := checkpoints_slack_ge (by norm_num)
end
end HY.Store
