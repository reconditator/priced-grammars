import Store12
/- StoreT0.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.T0
noncomputable section
/-! ### a law's or a closed share's support when every entry is positive -/
theorem reach_haltOn {V : Type*} [Fintype V] {R S : V} (h : (haltOn V).Reach R S) : R = S := by
  induction h with
  | refl => rfl
  | step p hp => exact absurd rfl (by assumption)
theorem maskSub_halt (K : halt.KeptSet) (R : Unit) : (halt.maskSub K).IsProductive R :=
  .step (G := halt.maskSub K) ⟨(), by obtain ⟨p, hp⟩ := K.nonempty (R := R); cases p; exact hp⟩ fun _ h => absurd rfl h
/-! ### the laws of the one-rule branching grammar -/
theorem superRows_left : Matrix.vecMul ones (branchOrHalt.meanMatrix superRows) = (3 / 2 : ℝ) • ones := by
  funext i; simp only [Matrix.vecMul, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, ones, one_mul, mul_one]
  rw [superRows, boom_mean_apply]; norm_num
theorem superRows_right : Matrix.mulVec (branchOrHalt.meanMatrix superRows) ones = (3 / 2 : ℝ) • ones := by
  funext i; simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, ones, one_mul, mul_one]
  rw [superRows, boom_mean_apply]; norm_num
theorem subRows_left : Matrix.vecMul ones (branchOrHalt.meanMatrix subRows) = (1 / 2 : ℝ) • ones := by
  funext i; simp only [Matrix.vecMul, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, ones, one_mul, mul_one]
  rw [subRows, boom_mean_apply]; norm_num
theorem subRows_right : Matrix.mulVec (branchOrHalt.meanMatrix subRows) ones = (1 / 2 : ℝ) • ones := by
  funext i; simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, ones, one_mul, mul_one]
  rw [subRows, boom_mean_apply]; norm_num
/-- the critical system: `x = (1 + x²)/2` -/
abbrev critSys (h : ∀ R p, 0 ≤ critRows R p) : MonotonePolySystem Unit := branchOrHalt.offspringSystem critRows h
theorem critSys_mean (h) : (critSys h).meanMatrix = branchOrHalt.meanMatrix critRows := meanMatrix_offspringSystem ..
theorem critSys_entranceLeft (h) (C : Set Unit) (hC : IsCriticalClass (branchOrHalt.meanMatrix critRows) C) :
    IsEntranceLeft (critSys h) C ones ones := by
  obtain rfl := (critRows_critical_iff C).1 hC
  refine ⟨ones_nonneg, ?_, fun _ _ => rfl, fun R hR => absurd ?_ (hR () trivial)⟩
  · rw [critSys_mean]; exact critRows_ones_left
  · rw [critSys_mean]; exact ⟨1, one_pos, by rw [pow_one, critRows, boom_mean_apply]; norm_num⟩
theorem critSys_entranceRight (h) (C : Set Unit) (hC : IsCriticalClass (branchOrHalt.meanMatrix critRows) C) :
    IsEntranceRight (critSys h) C ones ones := by
  obtain rfl := (critRows_critical_iff C).1 hC
  refine ⟨ones_nonneg, ?_, fun _ _ => rfl, fun R hR => absurd ?_ (hR () trivial)⟩
  · rw [critSys_mean]; exact critRows_ones_right
  · rw [critSys_mean]; exact ⟨1, one_pos, by rw [pow_one, critRows, boom_mean_apply]; norm_num⟩
theorem critSys_reducible (h) : ReducibleCritical (critSys h) where
  probabilistic := by exact isProbabilistic_offspringSystem critRows_proper
  radius := by rw [critSys_mean]; exact critRows_cplx
  noCriticalReach C C' hC hC' hne := by
    rw [critSys_mean] at hC hC'; exact absurd (critRows_class_unique C C' hC hC') hne
  branching C hC := by
    rw [critSys_mean] at hC; obtain rfl := (critRows_critical_iff C).1 hC
    refine ⟨(), trivial, (0 : Fin 2), ?_, ?_⟩
    · change 0 < critRows () (0 : Fin 2); exact critRows_positive _ _
    · simp [critSys, offspringSystem, branchOrHalt]
def critConst : ℝ := classConstant (critSys critRows_proper.1) ones ones
theorem critConst_pos : 0 < critConst :=
  classConstant_pos (critSys_reducible _) (C := Set.univ) (by rw [critSys_mean]; exact critRows_critical) (by rw [critSys_mean]; exact critRows_pair_univ)
def critTail : Unit → ℝ := fun _ => 1 / critConst
theorem critTail_isTail (h) : IsDepthTailVector (critSys h) onesOfSet onesOfSet critTail where
  fixed := by
    rw [critSys_mean, show critTail = (1 / critConst) • ones from by funext; simp [critTail, ones], Matrix.mulVec_smul, critRows_ones_right]
  nonneg _ := (div_pos one_pos critConst_pos).le
  zero_off R hR := by
    refine absurd ?_ (hR Set.univ (by rw [critSys_mean]; exact critRows_critical) () trivial)
    rw [critSys_mean]; exact ⟨1, one_pos, by rw [pow_one, critRows, boom_mean_apply]; norm_num⟩
  on_class _ _ _ _ := rfl
theorem critTail_pos (R : Unit) : 0 < critTail R := div_pos one_pos critConst_pos
/-! ### the wall of the counting series -/
theorem boom_infinite : Infinite (branchOrHalt.Derivation ()) := by
  have h : ReachByStep branchOrHalt () () := Relation.TransGen.single ⟨(0 : Fin 2), by simp [branchOrHalt]⟩
  exact PricedGrammars.DerivationCount.infinite_derivation_of_cyclic ((absorbing_iff_productive _).2 branchOrHalt_productive) ⟨(), h, h⟩
def boomWall : ℝ := (branchOrHalt.sizeWall branchOrHalt.unitCharge ()).toReal
theorem boomWall_eq : branchOrHalt.sizeWall branchOrHalt.unitCharge () = ENNReal.ofReal boomWall :=
  (ENNReal.ofReal_toReal (sizeWall_unitCharge_ne_top_of_infinite boom_infinite)).symm
theorem boomWall_pos : 0 < boomWall :=
  ENNReal.toReal_pos (sizeWall_unitCharge_pos ()).ne' (sizeWall_unitCharge_ne_top_of_infinite boom_infinite)
/-! ### a share transfer and a pair of charges -/
def mixedTransfer : ℝ → mixed.ProdFun := fun δ T (r : Fin 3) =>
  if T = 0 ∧ r = 0 then mixedShares T r + δ else if T = 0 ∧ r = 1 then mixedShares T r - δ else mixedShares T r
/-- the charge raised at rule 2 only -/
def mixedChargeUp : mixed.ProdFun := fun R (p : Fin 3) => if R = 2 then mixedCharge R p + 1 else mixedCharge R p
theorem mixedChargeUp_pos : mixed.IsPositiveCharge mixedChargeUp := fun R p => by
  unfold mixedChargeUp; split_ifs
  · have := mixedCharge_pos R p; linarith
  · exact mixedCharge_pos R p
theorem mixedChargeUp_ge (R) (p : mixed.Production R) : mixedCharge R p ≤ mixedChargeUp R p := by
  unfold mixedChargeUp; split_ifs <;> linarith
theorem stuck_two (R : Fin 2) (h : ¬ stuck.IsProductive R) : R = 0 := by
  fin_cases R
  · rfl
  · exact absurd stuck_one h
/-! ### standard facts at the charge one and the shares one -/
theorem halt_fixed : halt.IsNonnegFixedPoint (fun _ _ => 1) (fun _ _ => 1) (halt.chargedLfp (fun _ _ => 1) fun _ _ => 1) :=
  fixed_solve halt (charge_one halt) (share_one halt) (haltOn_productive Unit)
theorem boom_fixed : branchOrHalt.IsNonnegFixedPoint (fun _ _ => 1) (fun _ _ => 1) (branchOrHalt.chargedLfp (fun _ _ => 1) fun _ _ => 1) :=
  fixed_solve branchOrHalt (charge_one _) (share_one _) branchOrHalt_productive
theorem mixed_fixed_one : mixed.IsNonnegFixedPoint (fun _ _ => 1) (fun _ _ => 1) (mixed.chargedLfp (fun _ _ => 1) fun _ _ => 1) :=
  fixed_solve mixed (charge_one _) (share_one _) mixed_productive
/-- the shares that price to a safe law -/
theorem inv_share {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsSafeLaw Q) :
    G.IsShareVector (G.chartInv (fun _ _ => 1) Q) :=
  ChargedChartBijection.isShareVector_chartInv (charge_one G) h.1 h.2.1 h.2.2
theorem inv_chart {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsSafeLaw Q) :
    G.chart (fun _ _ => 1) (G.chartInv (fun _ _ => 1) Q) = Q :=
  ChargedChartBijection.chart_chartInv (charge_one G) h.1 h.2.1 h.2.2
theorem critRows_noreach (C C' : Set Unit) (h : IsCriticalClass (branchOrHalt.meanMatrix critRows) C)
    (h' : IsCriticalClass (branchOrHalt.meanMatrix critRows) C') (hne : C ≠ C') (c) (_ : c ∈ C) (c') (_ : c' ∈ C') :
    ¬ (branchOrHalt.meanMatrix critRows).Reachable c c' := absurd (critRows_class_unique C C' h h') hne
open scoped Classical in
theorem critRows_classBranch (C : Set Unit) (h : IsCriticalClass (branchOrHalt.meanMatrix critRows) C) :
    ∃ R ∈ C, ∃ p : branchOrHalt.Production R, 0 < critRows R p ∧ 2 ≤ ∑ S, if S ∈ C then branchOrHalt.mult R p S else 0 := by
  obtain rfl := (critRows_critical_iff C).1 h
  exact ⟨(), trivial, (0 : Fin 2), critRows_positive _ _, by simp [branchOrHalt]⟩
theorem halt_update (R : Unit) (k : halt.Production R → ℝ) (hk : k ∈ ({fun _ => 1} : Set _)) :
    Function.update (fun (_ : Unit) (_ : halt.Production ()) => (1 : ℝ)) R k = fun _ _ => 1 := by
  cases R; obtain rfl := hk; funext a b; cases a; simp
theorem halt_solve_one : halt.chargedLfp (fun _ _ => 1) (fun _ _ => 1) = fun _ => 1 := by
  funext R; have := halt_fixed.2 R; rw [chargedPhiAtShares_apply] at this
  rw [← this]; simp [Skeleton.n, prodCharge]
theorem halt_min (s R : Unit) (k : halt.Production R → ℝ) (hk : k ∈ ({fun _ => 1} : Set _)) :
    halt.chargedLfp (fun _ _ => 1) (fun _ _ => 1) s ≤
      halt.chargedLfp (fun _ _ => 1) (Function.update (fun (_ : Unit) (_ : halt.Production ()) => (1 : ℝ)) R k) s := by
  rw [halt_update R k hk]
theorem halt_localMin (s : Unit) : IsLocalMinOn (fun m' : halt.ProdFun => halt.chargedLfp (fun _ _ => 1) m' s)
    (Set.univ.pi fun _ => {fun _ => 1}) (fun _ _ => 1) := by
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_
  have : x = fun _ _ => 1 := by funext a; exact hx a trivial
  rw [this]
/-- one rule, two productions, both stopping -/
@[reducible] def two : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := ⟨0⟩
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem two_productive : two.Productive := fun _ => .step (0 : Fin 2) fun _ h => absurd rfl h
theorem two_preconditioned (R : Unit) : two.IsPreconditioned R := fun S => by cases R; cases S; exact CountFlow.UsedReaches.refl
theorem two_admissible (R : Unit) {γ : two.ProdFun} (h : two.IsPositiveCharge γ) : two.IsAdmissibleGrammar R γ :=
  ⟨two_preconditioned R, two_productive, h.isActiveCharge R⟩
def twoCharge : two.ProdFun := fun _ (p : Fin 2) => if p = 0 then 1 else 2
theorem twoCharge_pos : two.IsPositiveCharge twoCharge := fun _ p => by unfold twoCharge; split_ifs <;> norm_num
theorem twoCharge_ge (R) (p : two.Production R) : 1 ≤ twoCharge R p := by unfold twoCharge; split_ifs <;> norm_num
theorem two_growth : ∃ q q' : two.Production (), (fun T q ↦ two.prodChargeFun twoCharge (two.chargedLfp twoCharge fun _ _ => 1) T q /
    two.prodChargeFun (fun _ _ => 1) (two.chargedLfp (fun _ _ => 1) fun _ _ => 1) T q) () q ≠
    (fun T q ↦ two.prodChargeFun twoCharge (two.chargedLfp twoCharge fun _ _ => 1) T q /
    two.prodChargeFun (fun _ _ => 1) (two.chargedLfp (fun _ _ => 1) fun _ _ => 1) T q) () q' :=
  ⟨(0 : Fin 2), (1 : Fin 2), by simp [prodChargeFun, prodCharge, twoCharge]⟩
/-! ### the two-rule critical chain of the library -/
open CriticalChainWitness in
theorem chain_exponent (k : (criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1).Monomial 1) (S : Fin 2) (h : S ≠ 1) :
    (criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1).exponent 1 k S = 0 := by
  obtain rfl : S = 0 := by fin_cases S <;> simp_all
  change criticalChain.mult 1 k 0 = 0
  simp [criticalChain]
open CriticalChainWitness in
theorem chain_mean (i j : Fin 2) : (criticalChain.offspringSystem criticalChainLaw isProperLaw_criticalChainLaw.1).meanMatrix i j =
    (!![1, 1 / 4; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [meanMatrix_offspringSystem, meanMatrix_criticalChainLaw]

end
end HY.Store.T0
