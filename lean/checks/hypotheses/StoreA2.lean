import Store13
/- StoreA2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A2
noncomputable section

/-! ### witnesses of chapter I -/
theorem twoBranch_h : ReducibleGrowthWitness.twoBranch.IsProperLaw (ReducibleGrowthWitness.twoBranchLaw (3 / 5)) :=
  ReducibleGrowthWitness.isProperLaw_twoBranchLaw (by norm_num) (by norm_num)

theorem twoCritical_h : ReducibleDeepRootWitness.twoCritical.chargePerNode (fun _ _ => 1) ReducibleDeepRootWitness.twoCriticalLaw 1 +
    ReducibleDeepRootWitness.twoCritical.chargePerNode (fun _ _ => 1) ReducibleDeepRootWitness.twoCriticalLaw 2 ≠ 0 := by
  have h := ReducibleDeepRootWitness.isProperLaw_twoCriticalLaw
  have e : ∀ R, ReducibleDeepRootWitness.twoCritical.chargePerNode (fun _ _ => 1) ReducibleDeepRootWitness.twoCriticalLaw R = 1 := fun R => by
    rw [Skeleton.chargePerNode]; simpa using h.2 R
  rw [e, e]; norm_num

theorem twoEnds_limit : DialTwoEndsWitness.twoEnds.toCountableSkeleton.IsDialLimitAt
    (DialTwoEndsWitness.twoEnds.toCountableCharge (fun _ _ => 1))
    (DialTwoEndsWitness.twoEnds.toProperLaw DialTwoEndsWitness.twoEndsLaw DialTwoEndsWitness.isProperLaw_twoEndsLaw) 2
    (DialTwoEndsWitness.twoEnds.toCountableShares (DialTwoEndsWitness.twoEnds.sizeBiasedShares DialTwoEndsWitness.twoEndsLaw {2}) 2) := by
  refine Skeleton.isDialLimitAt_toCountableSkeleton_of_mem_of_forall_reach (charge_one _) _
    DialTwoEndsWitness.isPositiveLaw_twoEndsLaw DialTwoEndsWitness.component_two.2 (Finset.mem_singleton_self _) ?_
  rintro C' hC' ⟨S, hS, hr⟩
  have h2 : S = 2 := (DialTwoEndsWitness.reach_twoEnds hr).2 rfl
  subst h2
  rw [← CensusShape.component_eq_of_mem_cycComponents hC' hS, DialTwoEndsWitness.component_two.1]

def raiseA : ReferenceCountShareGainWitness.skeleton.ProdFun := fun R p => if R = 0 then (if p.val = 0 then 3 else 1) else 1
def raiseB : ReferenceCountShareGainWitness.skeleton.ProdFun := fun R p => if R = 0 then (if p.val = 0 then 3 else 1) else 2
theorem raiseA_pos : ReferenceCountShareGainWitness.skeleton.IsPositiveCharge raiseA := fun R p => by
  unfold raiseA; split_ifs <;> norm_num
theorem raiseB_pos : ReferenceCountShareGainWitness.skeleton.IsPositiveCharge raiseB := fun R p => by
  unfold raiseB; split_ifs <;> norm_num
theorem raise_zero : raiseB 0 = raiseA 0 := by funext p; simp [raiseA, raiseB]
theorem raise_lt : ∀ p : ReferenceCountShareGainWitness.skeleton.Production 1, raiseA 1 p < raiseB 1 p := fun p => by
  norm_num [raiseA, raiseB]
theorem raise_two : 2 * raiseA 0 (1 : Fin 2) < raiseA 0 (0 : Fin 2) := by norm_num [raiseA]

def twoWordP : RampBaseUniformWitness.twoWordSkeleton.PricedGrammar :=
  pricedOne _ OneRuleTwoTerminalsWitness.twoWordSkeleton_productive

/-! ### one-point laws -/
instance : IsProbabilityMeasure onePoint := by unfold onePoint; infer_instance
theorem atom_one (τ : Unit) : ProbabilityTheory.Occupancy.atomMass onePoint τ = 1 := by
  simp [ProbabilityTheory.Occupancy.atomMass, onePoint]
theorem tail_zero (a : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) ^ a * onePoint.real {τ : Unit | n < (fun _ => 0 : Unit → ℕ) τ}) atTop (𝓝 0) := by
  simp
theorem fib_one : ProbabilityTheory.Occupancy.BoundedFibers (fun x : Unit => x) onePoint 1 := fun y => by
  refine (Set.encard_le_encard (Set.subset_univ _)).trans ?_
  simp

def sq (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2
theorem sq_pos (k : ℕ) : 0 < sq k := by unfold sq; positivity
theorem sq_sum (c : ℝ) (hc : 0 ≤ c) : ∑' k : ℕ, ENNReal.ofReal (c / sq k) ≠ ⊤ := by
  have h : Summable fun k : ℕ => c / sq k := by
    have := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).mul_left c
    refine this.congr fun k => ?_
    simp [sq, div_eq_mul_inv]
  exact h.tsum_ofReal_ne_top
theorem sq_mem (k : ℕ) : MemLp (fun _ : Unit => sq k) 2 onePoint := memLp_const _
theorem sq_int (k : ℕ) : ∫ _x : Unit, sq k ∂onePoint = sq k := by simp
theorem sq_var (k : ℕ) : ProbabilityTheory.variance (fun _ : Unit => sq k) onePoint ≤ ∫ _x : Unit, sq k ∂onePoint := by
  rw [sq_int]
  have : ProbabilityTheory.variance (fun _ : Unit => sq k) onePoint = 0 := by
    simp [ProbabilityTheory.variance_eq_integral measurable_const.aemeasurable]
  rw [this]; exact (sq_pos k).le
theorem sq_ipos (k : ℕ) : 0 < ∫ _x : Unit, sq k ∂onePoint := by rw [sq_int]; exact sq_pos k
theorem sq_sum1 : ∑' (k : ℕ), ENNReal.ofReal (1 / ((1:ℝ) ^ 2 * ∫ _x : Unit, sq k ∂onePoint)) ≠ ⊤ := by
  simp only [sq_int, one_pow, one_mul]; exact sq_sum 1 zero_le_one
theorem sq_sum4 : ∑' (k : ℕ), ENNReal.ofReal (4 / ∫ _x : Unit, sq k ∂onePoint) ≠ ⊤ := by
  simp only [sq_int]; exact sq_sum 4 (by norm_num)
theorem exp_zero (t : ℝ) : ∫⁻ (τ : Unit), ENNReal.ofReal (Real.exp (t * (((fun _ => 0 : Unit → ℕ) τ : ℕ) : ℝ))) ∂onePoint ≠ ⊤ := by
  simp

/-! ### entropy -/
def ent (n : ℕ) (p : Fin n → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)
theorem ent_sym (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) : ent n (p ∘ σ) = ent n p :=
  Equiv.sum_comp σ fun i => Real.negMulLog (p i)
theorem ent_cont (n : ℕ) : Continuous (ent n) :=
  continuous_finset_sum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)
theorem ent_snoc (n : ℕ) (r : Fin n → ℝ) (x : ℝ) : ent (n + 1) (Fin.snoc r x) = ent n r + Real.negMulLog x := by
  simp [ent, Fin.sum_univ_castSucc]
theorem ent_group (n : ℕ) (r : Fin n → ℝ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x + y) :
    ent (n + 2) (Fin.snoc (Fin.snoc r x) y) = ent (n + 1) (Fin.snoc r (x + y)) + (x + y) * ent 2 ![x / (x + y), y / (x + y)] := by
  have hs : (x + y) ≠ 0 := h.ne'
  have key : Real.negMulLog x + Real.negMulLog y = Real.negMulLog (x + y) +
      (x + y) * (Real.negMulLog (x / (x + y)) + Real.negMulLog (y / (x + y))) := by
    have a : ∀ z, 0 ≤ z → (x + y) * Real.negMulLog (z / (x + y)) = Real.negMulLog z + z * Real.log (x + y) := fun z hz => by
      rcases hz.eq_or_lt with rfl | hz
      · simp
      · rw [Real.negMulLog, Real.negMulLog, Real.log_div hz.ne' hs]; field_simp; ring
    rw [mul_add, a x hx, a y hy, Real.negMulLog, Real.negMulLog, Real.negMulLog]; ring
  refine (ent_snoc (n + 1) (Fin.snoc r x) y).trans ?_
  rw [ent_snoc, ent_snoc, add_assoc, key]
  simp [ent, Fin.sum_univ_two, add_assoc]
theorem ent_cal (n : ℕ) (hn : 0 < n) : (ent n fun _ => (n : ℝ)⁻¹) = Real.log n := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [ent, Real.negMulLog, Real.log_inv]; field_simp
theorem ent_fair : ent 2 ![1 / 2, 1 / 2] = Real.log 2 := by
  have := ent_cal 2 two_pos
  have e : (![1 / 2, 1 / 2] : Fin 2 → ℝ) = fun _ => ((2 : ℕ) : ℝ)⁻¹ := by funext i; fin_cases i <;> norm_num
  rw [e, this]; norm_num

/-! ### power series -/
def topS : PowerSeries ℝ≥0∞ := PowerSeries.mk fun _ => ⊤
theorem topS_radius : topS.radiusENNReal < 1 := by
  have : topS.radiusENNReal = 0 := by
    rw [PowerSeries.radiusENNReal, ENNReal.inv_eq_zero, PowerSeries.coeffGrowthRate]
    have h : (fun n : ℕ => PowerSeries.coeff n topS ^ (1 / (n : ℝ))) =ᶠ[atTop] fun _ => ⊤ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [topS, PowerSeries.coeff_mk, ENNReal.top_rpow_of_pos (by positivity)]
    rw [limsup_congr h, limsup_const]
  rw [this]; exact one_pos
theorem zeroS_radius : 0 < (0 : PowerSeries ℝ≥0∞).radiusENNReal := by
  have : (0 : PowerSeries ℝ≥0∞).radiusENNReal = ⊤ := by
    rw [PowerSeries.radiusENNReal, ENNReal.inv_eq_top, PowerSeries.coeffGrowthRate]
    have h : (fun n : ℕ => PowerSeries.coeff n (0 : PowerSeries ℝ≥0∞) ^ (1 / (n : ℝ))) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [map_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    rw [limsup_congr h, limsup_const]
  rw [this]; exact ENNReal.zero_lt_top

def delta0 (n : ℕ) : ℝ := if n = 0 then 1 else 0
theorem delta0_nonneg (n : ℕ) : 0 ≤ delta0 n := by unfold delta0; split_ifs <;> norm_num
theorem delta0_sum : Summable delta0 := summable_of_ne_finset_zero (s := {0}) fun b hb => by simp at hb; simp [delta0, hb]
theorem delta0_lim : Tendsto (fun s : ℝ => (1 - ∑' n : ℕ, delta0 n * s ^ n) / (1 - s) ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
  have : ∀ s : ℝ, ∑' n : ℕ, delta0 n * s ^ n = 1 := fun s => by
    rw [tsum_eq_single 0 fun b hb => by simp [delta0, hb]]; simp [delta0]
  simp [this]

/-! ### laws on concrete grammars -/
theorem rig_ne : RigidSelfLoopWitness.rows 0 () true ≠ RigidSelfLoopWitness.rows 1 () true := by
  rw [RigidSelfLoopWitness.rows_true, RigidSelfLoopWitness.rows_true]; norm_num
theorem rig_ne' : RigidSelfLoopWitness.rows 0 ≠ RigidSelfLoopWitness.rows 1 := fun h => rig_ne (by rw [h])
theorem rig_drawn (k : ℕ) : RigidSelfLoopWitness.skeleton.IsDrawnRows (RigidSelfLoopWitness.rows k) :=
  Skeleton.isDrawnRows_of_laws (RigidSelfLoopWitness.rows_law k).1 (RigidSelfLoopWitness.rows_pos k) (RigidSelfLoopWitness.rows_law k).2

theorem corner_gap : 0 < |2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5) - Real.log (3 / 10)| :=
  abs_pos.2 (sub_pos.2 (by exact EquipartitionCornerWitness.log_lt_slopeOne)).ne'

/-! ### matrices -/
theorem one_left (β : ℝ) : Matrix.vecMul (fun _ : Unit => (1 : ℝ)) ((fun _ : ℝ => matOne) β) = ((fun _ : ℝ => matOne) β).realRadius • (fun _ : Unit => (1 : ℝ)) := by
  funext i; simp only [matOne_radius]; simp [Matrix.vecMul, dotProduct, matOne]
theorem one_right (β : ℝ) : Matrix.mulVec ((fun _ : ℝ => matOne) β) (fun _ : Unit => (1 : ℝ)) = ((fun _ : ℝ => matOne) β).realRadius • (fun _ : Unit => (1 : ℝ)) := by
  funext i; simp only [matOne_radius]; simp [Matrix.mulVec, dotProduct, matOne]

/-! ### pricings taken from the existence clauses of the statements -/
section
open Book.ChapterII
def cornerP := ((witness_cornerPressureGrammar_not_differentiableAt (1 / 2) (by norm_num) (by norm_num)).1 _ (charge_one _)).choose
def cornerP_spec := ((witness_cornerPressureGrammar_not_differentiableAt (1 / 2) (by norm_num) (by norm_num)).1 _ (charge_one _)).choose_spec
def cornerC1 := (witness_cornerPressureGrammar_not_differentiableAt (1 / 2) (by norm_num) (by norm_num)).2.1.choose
def cornerC1_spec := (witness_cornerPressureGrammar_not_differentiableAt (1 / 2) (by norm_num) (by norm_num)).2.1.choose_spec
def cornerC2 := (witness_cornerPressureGrammar_not_differentiableAt (1 / 2) (by norm_num) (by norm_num)).2.2.1.choose
def cornerC2_spec := (witness_cornerPressureGrammar_not_differentiableAt (1 / 2) (by norm_num) (by norm_num)).2.2.1.choose_spec
def negP := witness_cumulantSource_sign_indefinite.1.1.choose
def negP_spec := witness_cumulantSource_sign_indefinite.1.1.choose_spec
def posP := witness_cumulantSource_sign_indefinite.1.2.2.1.choose
def posP_spec := witness_cumulantSource_sign_indefinite.1.2.2.1.choose_spec
def nilP := witness_cumulantSource_sign_indefinite.1.2.2.2.2.1.choose
def nilP_spec := witness_cumulantSource_sign_indefinite.1.2.2.2.2.1.choose_spec
def marP := witness_cumulantSource_sign_indefinite.2.1.1.choose
def marP_spec := witness_cumulantSource_sign_indefinite.2.1.1.choose_spec
def fouP := witness_fiveRule_fifthSource_not_shareGap.1.choose
def fouP_spec := witness_fiveRule_fifthSource_not_shareGap.1.choose_spec
def jumpP := witness_discoveryRatioJumpGrammar_not_exists_limit.1.choose
def jumpP_spec := witness_discoveryRatioJumpGrammar_not_exists_limit.1.choose_spec
def equiP := (witness_equipartitionCornerGrammar_not_tendsto_codeLength.1 _ (charge_one _)).choose
def equiP_spec := (witness_equipartitionCornerGrammar_not_tendsto_codeLength.1 _ (charge_one _)).choose_spec
def equiC1 := witness_equipartitionCornerGrammar_not_tendsto_codeLength.2.1.choose
def equiC1_spec := witness_equipartitionCornerGrammar_not_tendsto_codeLength.2.1.choose_spec
def equiC2 := witness_equipartitionCornerGrammar_not_tendsto_codeLength.2.2.1.choose
def equiC2_spec := witness_equipartitionCornerGrammar_not_tendsto_codeLength.2.2.1.choose_spec
theorem equi_mem : (1 : Fin 3) ∈ equiC1.1 := by exact (Finset.ext_iff.1 (show equiC1.1 = {1} from equiC1_spec) 1).2 (Finset.mem_singleton_self 1)
def pointP := witness_pointedNodeGrammar_spine_occupation_ne_stopping.1.choose
def pointP_spec := witness_pointedNodeGrammar_spine_occupation_ne_stopping.1.choose_spec
def rigP := witness_rigidSelfLoop_discoveryExponent_eq_zero.1.choose
def rigP_spec := witness_rigidSelfLoop_discoveryExponent_eq_zero.1.choose_spec
instance : MeasurableSpace (List Unit) := ⊤
instance : MeasurableSingletonClass (List Unit) := ⟨fun _ => trivial⟩
def slopeP := (witness_slopeGapGrammar_string_exponent_gap (T := Unit) () ()).1.choose
def slopeP_spec := (witness_slopeGapGrammar_string_exponent_gap (T := Unit) () ()).1.choose_spec
def slopeB := (witness_slopeGapGrammar_string_exponent_gap (T := Unit) () ()).2.1.choose
def slopeB_spec := (witness_slopeGapGrammar_string_exponent_gap (T := Unit) () ()).2.1.choose_spec
def gapP := (witness_slopeGapGrammar_tangentIntercept_lt.1 _ (charge_one _)).choose
def gapP_spec := (witness_slopeGapGrammar_tangentIntercept_lt.1 _ (charge_one _)).choose_spec
def stayP := witness_stayGrammar_fringeAncestry.1.choose
def stayP_spec := witness_stayGrammar_fringeAncestry.1.choose_spec
theorem stay_safe (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : Book.ChapterII.IsSafeLaw stayGrammar (stayGrammarLaw q) :=
  let h := witness_stayGrammar_inferenceRegion_nonempty_iff q h0 h1; ⟨h.1, h.2.1, h.2.2.1⟩
theorem stay_ne : stayGrammarLaw (1 / 2) ≠ stayGrammarLaw (1 / 4) := fun h => by
  have := congrFun (congrFun h ()) true; norm_num [stayGrammarLaw] at this
def stay_dom := interior_subset witness_stayGrammar_segment_namedRows.1
def cutP := witness_stayGraph_statMean_ne_solvedCharge.1.choose
def cutP_spec := witness_stayGraph_statMean_ne_solvedCharge.1.choose_spec
theorem tied_cyc : ¬ Condensation.IsAcyclicComponent tiedBranchGrammar 1 := fun h =>
  h.2 ⟨(⟨0, by decide⟩ : Fin 2), by decide⟩
def tiedP := ((witness_tiedBranchGrammar_tangentIntercept_eq_zero (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)).1 _ (charge_one _)).choose
def tiedP_spec := ((witness_tiedBranchGrammar_tangentIntercept_eq_zero (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)).1 _ (charge_one _)).choose_spec
def treeP := witness_treeSkeleton_criticalEndpoint.1.choose
def treeP_spec := witness_treeSkeleton_criticalEndpoint.1.choose_spec
def treeQ := witness_treeSkeleton_criticalEndpoint.2.1.choose
def treeQ_spec := witness_treeSkeleton_criticalEndpoint.2.1.choose_spec
def occQ := (witness_occupancyConstraintGrammar_not_exists_maximal.2.1 0).choose
def occQ_proper := (witness_occupancyConstraintGrammar_not_exists_maximal.2.1 0).choose_spec.choose
def occQ_sub := (witness_occupancyConstraintGrammar_not_exists_maximal.2.1 0).choose_spec.choose_spec.1
theorem occQ_half : occQ true true = 1 / 2 :=
  (witness_occupancyConstraintGrammar_not_exists_maximal.1 occQ occQ_proper occQ_sub).1.1
    (witness_occupancyConstraintGrammar_not_exists_maximal.2.1 0).choose_spec.choose_spec.2.1
end

def splitQ (a : ℝ) : BranchingDivergence.treeSkeleton.ProdFun := fun _ p => cond p a (1 - a)
theorem splitQ_pos : BranchingDivergence.treeSkeleton.IsPositiveLaw (splitQ (1 / 5)) := fun R p => by
  cases p <;> norm_num [splitQ]
theorem flow_half : BranchingDivergence.treeSkeleton.IsFlowTable () (fun _ => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_, fun e _ => Or.inl rfl, fun S => ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (Fintype.sum_bool _).trans (by norm_num)
  · rw [Fintype.sum_sigma]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (Fintype.sum_bool _).trans (((Fintype.sum_bool _).trans (show (1/2 : ℝ) * ((2 : ℕ) : ℝ) + 1/2 * ((0 : ℕ) : ℝ) = 1/2 + 1/2 by norm_num)).symm)

def pathD : PathDependentWallWitness.skeleton.ProdFun := fun R _ => (R : ℕ)
theorem pathD_h : ((∑ q, pathD 1 q) / ∑ q, (fun _ _ => 1 : PathDependentWallWitness.skeleton.ProdFun) 1 q < 3 / 2 ∧
    3 / 2 < (∑ q, pathD 2 q) / ∑ q, (fun _ _ => 1 : PathDependentWallWitness.skeleton.ProdFun) 2 q) := by
  rw [PathDependentWallWitness.sum_production_one, PathDependentWallWitness.sum_production_one,
    PathDependentWallWitness.sum_production_two, PathDependentWallWitness.sum_production_two]
  norm_num [pathD]

theorem img_one : ∃ k : ℕ, DerivationLaw.nodeCount (DiscoveryRatioJump.word [0]) = k.factorial + 1 := ⟨0, ImageOscillation.nodeCount_word [0]⟩
theorem img_nil : ¬ ∃ k : ℕ, DerivationLaw.nodeCount (DiscoveryRatioJump.word []) = k.factorial + 1 := by
  rintro ⟨k, h⟩
  have := k.factorial_pos
  simp [DiscoveryRatioJump.word, DerivationLaw.nodeCount] at h
  omega

def grid : WideningGrid where
  aMin x := x⁻¹
  aMax x := x
  K x := ⌈x⌉₊
  aMin_pos x hx := inv_pos.2 (one_pos.trans hx)
  aMin_lt_aMax x hx := (inv_lt_one_of_one_lt₀ hx).trans hx
  one_le_K x hx := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (one_pos.trans hx)).ne'
  aMin_antitoneOn := fun x hx y _ h => inv_anti₀ (one_pos.trans hx) h
  aMax_monotoneOn := fun _ _ _ _ h => h
  K_monotoneOn := fun _ _ _ _ h => Nat.ceil_mono h
  aMin_tendsto := tendsto_inv_atTop_zero
  aMax_tendsto := tendsto_id
  K_tendsto := tendsto_nat_ceil_atTop

/-! ### chapter III -/
theorem minpoly_one_real (z : ℂ) (h : (Polynomial.aeval z) (minpoly ℚ (1 : ℝ)) = 0) : z = 1 := by
  rw [minpoly.one] at h; simpa [sub_eq_zero] using h
theorem mp_im : ∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (1 : ℝ)) = 0 → z.im = 0 := fun z h => by
  rw [minpoly_one_real z h]; simp
theorem mp_conj : ∀ z : ℂ, (Polynomial.aeval z) (minpoly ℚ (1 : ℝ)) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = ((1 : ℝ) : ℂ)) := fun z h => by
  rw [minpoly_one_real z h]; simp
def lin : Polynomial ℚ := Polynomial.X - Polynomial.C 1
theorem lin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero 1
theorem lin_deg : lin.natDegree ≤ 2 := by rw [lin, Polynomial.natDegree_X_sub_C]; norm_num
theorem lin_root : (Polynomial.aeval (1 : ℝ)) lin = 0 := by simp [lin]
theorem lin_prod : Polynomial.map (algebraMap ℚ ℝ) lin = Polynomial.C (((1 : ℚ) : ℝ)) *
    ((Polynomial.X - Polynomial.C (1 : ℝ)) * ∏ i : Fin 0, (Polynomial.X - Polynomial.C ((fun i => i.elim0 : Fin 0 → ℝ) i))) := by
  simp [lin]
def eis : Polynomial ℤ := Polynomial.X + Polynomial.C 2
theorem eis_deg : eis.degree = 1 := Polynomial.degree_X_add_C 2
theorem eis_monic : eis.Monic := Polynomial.monic_X_add_C 2
def two_ideal : Ideal ℤ := Ideal.span {2}
theorem two_prime : two_ideal.IsPrime := (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two
theorem eis_lead : eis.leadingCoeff ∉ two_ideal := by
  rw [eis_monic.leadingCoeff]; exact fun h => two_prime.ne_top ((Ideal.eq_top_iff_one _).2 h)
theorem eis_coeff : ∀ n : ℕ, (n : WithBot ℕ) < eis.degree → eis.coeff n ∈ two_ideal := fun n hn => by
  rw [eis_deg] at hn
  have : n = 0 := by have : n < 1 := by exact_mod_cast hn
                     omega
  subst this; simp [eis, two_ideal, Ideal.mem_span_singleton]
theorem eis_dpos : 0 < eis.degree := by rw [eis_deg]; exact one_pos
theorem eis_zero : eis.coeff 0 ∉ two_ideal ^ 2 := by
  rw [two_ideal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp [eis]

section
open Book.ChapterIII RadicalsWitness
def rad_irr := witness_radicalsWitness_quintic.2.2.1
def rad_deg := witness_radicalsWitness_quintic.2.2.2.1
def rad_real := witness_radicalsWitness_quintic.2.2.2.2.1
def rad_cplx := witness_radicalsWitness_quintic.2.2.2.2.2
def radG : Fin 2 → ℝ := radicalsWitness.chargedLfp radicalsWitnessCharge radicalsWitnessShares
theorem radG_fix : radicalsWitness.IsNonnegFixedPoint radicalsWitnessCharge radicalsWitnessShares radG :=
  let h := witness_radicalsWitness_notMem_solvableByRad.1
  ChargedLfp.isNonnegFixedPoint_chargedLfp h.2.2.2.1 h.2.2.2.2.1 h.2.2.1
def rad_root := witness_radicalsWitness_quintic.1 radG radG_fix
theorem rad_prime : Nat.Prime radicalsWitnessPoly.natDegree := by rw [rad_deg]; norm_num
theorem rad_h1 : Fintype.card (radicalsWitnessPoly.rootSet ℝ) + 1 ≤ Fintype.card (radicalsWitnessPoly.rootSet ℂ) := by rw [rad_real, rad_cplx]; norm_num
theorem rad_h3 : Fintype.card (radicalsWitnessPoly.rootSet ℂ) ≤ Fintype.card (radicalsWitnessPoly.rootSet ℝ) + 3 := by rw [rad_real, rad_cplx]; norm_num
theorem rad_two : 2 ≤ Fintype.card (radicalsWitnessPoly.rootSet ℝ) := by rw [rad_real]; norm_num
theorem rad_four : Fintype.card (radicalsWitnessPoly.rootSet ℝ) ≤ 4 := by rw [rad_real]; norm_num
end

def b2 : CensusGapPositive.branch2.ProdFun := fun R p => if R = 0 then (if (show Fin 2 from p) = 0 then 4 / 5 else 1 / 5) else 1 / 2
theorem b2_pos : CensusGapPositive.branch2.IsPositiveLaw b2 := fun R p => by unfold b2; split_ifs <;> norm_num
theorem b2_proper : CensusGapPositive.branch2.IsProperLaw b2 := ⟨fun R p => (b2_pos R p).le, fun R => by
  rw [CensusGapPositive.branch2_sum_production]
  fin_cases R <;> norm_num [b2, CensusGapPositive.branch2E]⟩
theorem b2_sub : CensusGapPositive.branch2.IsSubcriticalLaw b2 := by
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (b2_pos R p).le) (d := ![5, 1]) (fun R => by fin_cases R <;> norm_num) fun R => ?_
  simp only [Matrix.mulVec, dotProduct, Skeleton.meanMatrix_apply, Fin.sum_univ_two, CensusGapPositive.branch2_sum_production]
  fin_cases R
  · show (b2 0 (CensusGapPositive.branch2E 0 0) * ((1 : ℕ) : ℝ) + b2 0 (CensusGapPositive.branch2E 0 1) * ((0 : ℕ) : ℝ)) * 5 +
      (b2 0 (CensusGapPositive.branch2E 0 0) * ((1 : ℕ) : ℝ) + b2 0 (CensusGapPositive.branch2E 0 1) * ((0 : ℕ) : ℝ)) * 1 < 5
    norm_num [b2, CensusGapPositive.branch2E]
  · show (b2 1 (CensusGapPositive.branch2E 1 0) * ((0 : ℕ) : ℝ) + b2 1 (CensusGapPositive.branch2E 1 1) * ((0 : ℕ) : ℝ)) * 5 +
      (b2 1 (CensusGapPositive.branch2E 1 0) * ((1 : ℕ) : ℝ) + b2 1 (CensusGapPositive.branch2E 1 1) * ((0 : ℕ) : ℝ)) * 1 < 1
    norm_num [b2, CensusGapPositive.branch2E]
def b2_ex := Skeleton.exists_pricedGrammar_charge_output CensusGapSigns.branch2_admissible.1 (charge_one _) b2_proper b2_pos b2_sub
def b2P := b2_ex.choose
theorem b2_A : b2P.output 0 (CensusGapPositive.branch2E 0 0) = 4 / 5 := by
  rw [show b2P.output = b2 from b2_ex.choose_spec.2]; first | exact if_pos rfl | (unfold b2; rw [if_pos rfl, if_pos rfl]) | simp [b2, CensusGapPositive.branch2E]
theorem b2_B : ∀ p : CensusGapPositive.branch2.Production 1, b2P.output 1 p = 1 / 2 := fun p => by
  rw [show b2P.output = b2 from b2_ex.choose_spec.2]; first | exact if_pos rfl | (unfold b2; rw [if_pos rfl, if_pos rfl]) | simp [b2, CensusGapPositive.branch2E]

def ceilG (i : ℕ) : CeilingCornerWitness.skeleton.ProdFun := fun R _ => if R = 0 then (i : ℝ) + 1 else 1
theorem ceilG_pos (i : ℕ) : CeilingCornerWitness.skeleton.IsPositiveCharge (ceilG i) := fun R p => by
  unfold ceilG; split_ifs <;> positivity
theorem ceilG_lim : Tendsto (fun i => ceilG i 0 (0 : Fin 2) / ceilG i 1 (0 : Fin 2)) atTop atTop := by
  simpa [ceilG] using tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
def stayRP (k : ℕ) : (PathRuleSpreadWitness.stayRule k).PricedGrammar := pricedOne _ (PathRuleSpreadWitness.stayRule_productive k)

/-! ### two equal repeating productions -/
section
open SlopeGapWitness
def tw (x : ℝ) : skeleton.ProdFun := fun (_ : Unit) (p : Fin 3) => if p.val = 2 then 1 - 2 * x else x
theorem tw_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : skeleton.IsPositiveLaw (tw x) := fun R p => by
  unfold tw; split_ifs <;> linarith
theorem tw_law {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : skeleton.IsProperLaw (tw x) ∧ skeleton.IsSubcriticalLaw (tw x) := by
  have hpos := tw_pos h0 h1
  have hsum : ∀ R : Unit, ∑ p : skeleton.Production (), tw x R p = 1 := fun R => by
    rw [Fin.sum_univ_three]; simp [tw]; ring
  refine ⟨⟨fun R p => (hpos R p).le, fun R => hsum R⟩, ?_⟩
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (hpos R p).le) (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  have hentry : (skeleton.meanMatrix (tw x)).mulVec (fun _ => 1) R = 2 * x := by
    rw [Matrix.mulVec]
    simp only [dotProduct, Skeleton.meanMatrix_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
    rw [Fin.sum_univ_three]; simp [tw]; ring
  rw [hentry]; linarith
theorem tw_drawn {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : Skeleton.IsDrawnRows skeleton (tw x) :=
  Skeleton.isDrawnRows_of_laws (tw_law h0 h1).1 (tw_pos h0 h1) (tw_law h0 h1).2
theorem tw_pressure {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) (β : ℝ) :
    skeleton.pressure (tw x) () β = ((Real.log 2 + β * Real.log x : ℝ) : EReal) := by
  have l0 : tw x () 0 = x := rfl
  have l1 : tw x () 1 = x := rfl
  have l2 : tw x () 2 = 1 - 2 * x := rfl
  have h2 : 0 < 1 - 2 * x := by linarith
  have hp := Real.rpow_pos_of_pos h0 β
  have hct : (∑ p ∈ ({0, 1} : Finset (skeleton.Production ())), ENNReal.ofReal (tw x () p) ^ β) = ENNReal.ofReal (2 * x ^ β) := by
    rw [Finset.sum_pair (by decide : (0 : skeleton.Production ()) ≠ 1), l0, l1, ENNReal.ofReal_rpow_of_pos h0,
      ← ENNReal.ofReal_add hp.le hp.le, two_mul]
  have hdt : (∑ p ∈ ({2} : Finset (skeleton.Production ())), ENNReal.ofReal (tw x () p) ^ β) = ENNReal.ofReal ((1 - 2 * x) ^ β) := by
    rw [Finset.sum_singleton, l2, ENNReal.ofReal_rpow_of_pos h2]
  have hsum : (0 : ℝ) < 2 * x ^ β := by positivity
  rw [SelfLoopCensus.pressure_eq_log (tw x)
        (Skeleton.isProperLaw_of_isDrawnRows (tw_drawn h0 h1)).1 β
      ({0, 1} : Finset (skeleton.Production ())) ({2} : Finset (skeleton.Production ()))
      (fun p hp => stay_mem hp) (fun p hp => exit_mem hp) cover
      (by rw [hct]; exact ENNReal.ofReal_ne_zero_iff.2 hsum)
      (by rw [hct]; exact ENNReal.ofReal_ne_top)
      (by rw [hdt]; exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos h2 β))
      (by rw [hdt]; exact ENNReal.ofReal_ne_top), hct,
    ENNReal.log_ofReal_of_pos hsum, Real.log_mul two_ne_zero hp.ne', Real.log_rpow h0]
theorem tw_left {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : skeleton.leftTangentIntercept (tw x) () = Real.log 2 := by
  have e : skeleton.realPressure (tw x) () = fun β => Real.log 2 + β * Real.log x := by
    funext β; rw [Skeleton.realPressure_apply, tw_pressure h0 h1, EReal.toReal_coe]
  have hd : HasDerivAt (fun β : ℝ => Real.log 2 + β * Real.log x) (Real.log x) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log x)).const_add (Real.log 2)
  rw [Skeleton.leftTangentIntercept_eq, e, ConvexPressure.gapLeft, ConvexPressure.leftDeriv_eq_of_hasDerivAt hd]; ring
def twx (k : ℕ) : ℝ := (1 - 1 / ((k : ℝ) + 2)) / 2
theorem twx_pos (k : ℕ) : 0 < twx k := by
  have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
  unfold twx; linarith
theorem twx_lt (k : ℕ) : twx k < 1 / 2 := by
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  unfold twx; linarith
theorem twx_lim : Tendsto twx atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := (h.const_sub 1).div_const 2
  rw [sub_zero] at h2; exact h2
theorem tw_rate : Tendsto (fun k => skeleton.sizeDecayRate (tw (twx k)) ()) atTop (𝓝 0) := by
  have e : ∀ k, skeleton.sizeDecayRate (tw (twx k)) () = ((-(Real.log 2 + 1 * Real.log (twx k)) : ℝ) : EReal) := fun k => by
    rw [Skeleton.sizeDecayRate_eq, tw_pressure (twx_pos k) (twx_lt k), ← EReal.coe_neg]
  simp only [e]
  rw [← EReal.coe_zero]
  refine EReal.tendsto_coe.2 ?_
  have h := ((twx_lim.log (by norm_num)).const_mul 1).const_add (Real.log 2) |>.neg
  have z : -(Real.log 2 + 1 * Real.log (1 / 2)) = 0 := by rw [one_div, Real.log_inv]; ring
  rwa [z] at h
theorem tw_gap : ∀ᶠ k : ℕ in atTop, Real.log 2 ≤ skeleton.leftTangentIntercept (tw (twx k)) () :=
  Eventually.of_forall fun k => (tw_left (twx_pos k) (twx_lt k)).ge
end

/-! ### a heavy tail on the integers -/
def hf (u : ℝ) : ℕ := ⌊1 / u ^ 2⌋₊
theorem hf_meas : Measurable hf := Nat.measurable_floor.comp (measurable_const.div (measurable_id.pow_const 2))
def hv : Measure ℕ := (volume.restrict (Set.Ioc (0 : ℝ) 1)).map hf
instance : IsProbabilityMeasure hv := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map hf_meas.aemeasurable
theorem hv_tail (n : ℕ) : hv.real {k | n < k} = (√((n : ℝ) + 1))⁻¹ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hs := Real.sqrt_pos.2 hn
  have hle : (√((n : ℝ) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [n.cast_nonneg (α := ℝ)]))
  have e : hf ⁻¹' {k | n < k} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (√((n : ℝ) + 1))⁻¹ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioc]
    have key : ∀ hu : 0 < u, n < hf u ↔ u ≤ (√((n : ℝ) + 1))⁻¹ := fun hu => by
      rw [hf, ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity), Nat.cast_succ, le_div_iff₀ (by positivity),
        le_inv_comm₀ hu hs, Real.sqrt_le_left (by positivity), inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact ⟨fun h => ⟨h.2.1, (key h.2.1).1 h.1⟩, fun h => ⟨(key h.1).2 h.2, h.1, h.2.trans hle⟩⟩
  rw [hv, measureReal_def, Measure.map_apply hf_meas trivial, Measure.restrict_apply (hf_meas trivial), e,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
theorem hv_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) * hv.real {k | n < (fun k => k) k}) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => √((n : ℝ) / (n + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  refine h.congr fun n => ?_
  rw [hv_tail, ← Real.sqrt_eq_rpow, Real.sqrt_div n.cast_nonneg, div_eq_mul_inv]
theorem hv_atom (m : ℕ) : hv.real {m + 1} = (√((m : ℝ) + 1))⁻¹ - (√((m : ℝ) + 2))⁻¹ := by
  have h := measureReal_diff (μ := hv) (s₁ := {k | m < k}) (s₂ := {k | m + 1 < k}) (fun k (hk : m + 1 < k) => (by omega : m < k)) trivial
  have e : ({k | m < k} \ {k | m + 1 < k} : Set ℕ) = {m + 1} := by ext k; simp; omega
  rw [e, hv_tail, hv_tail] at h
  rw [h]; push_cast; ring_nf
theorem hv_bound (τ : ℕ) : hv.real ((fun k => k) ⁻¹' {(fun k => k) τ}) * (((fun k => k) τ : ℕ) : ℝ) ^ (1 + 1 / 2 : ℝ) ≤ 1 := by
  rcases τ with _ | m
  · simp [Real.zero_rpow (by norm_num : (1 + 1 / 2 : ℝ) ≠ 0)]
    try rw [Real.zero_rpow (by norm_num)]; simp
  · show hv.real {m + 1} * _ ≤ 1
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hs := Real.sqrt_pos.2 hm
    have ht := Real.sqrt_pos.2 (show (0 : ℝ) < m + 2 by positivity)
    have hs2 := Real.sq_sqrt hm.le
    have ht2 := Real.sq_sqrt (show (0 : ℝ) ≤ m + 2 by positivity)
    rw [hv_atom]
    show _ * ((m + 1 : ℕ) : ℝ) ^ (1 + 1 / 2 : ℝ) ≤ 1
    push_cast
    rw [Real.rpow_add hm, Real.rpow_one, ← Real.sqrt_eq_rpow]
    set s := √((m : ℝ) + 1)
    set t := √((m : ℝ) + 2)
    have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
    rw [← hs2, inv_sub_inv hs.ne' ht.ne', div_mul_eq_mul_div, div_le_one (by positivity)]
    have h1 : (t - s) * (t + s) = 1 := by nlinarith
    have h2 : (t - s) * s ≤ 1 := by nlinarith
    nlinarith [mul_pos hs ht, mul_nonneg hs.le (sub_nonneg.2 h2), mul_nonneg hs.le hs.le]
theorem zero_seq : Tendsto (fun N : ℕ => (fun _ => 0 : ℕ → ℝ) N / (N : ℝ) ^ (1 / (1 / 2) : ℝ)) atTop (𝓝 0) := by simp

/-! ### laws on the integers from their weights -/
def pm (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) : PMF ℕ := ⟨fun n => ENNReal.ofReal (p n), by
  rw [ENNReal.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq, ENNReal.ofReal_one]⟩
theorem pm_apply (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) (n : ℕ) : (pm p hp hs).toMeasure {n} = ENNReal.ofReal (p n) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

def geo : Measure ℕ := (pm (fun n => (1 / 2 : ℝ) / 2 ^ n) (fun n => by positivity) (hasSum_geometric_two' 1)).toMeasure
instance : IsProbabilityMeasure geo := by unfold geo; infer_instance
theorem geo_atom (n : ℕ) : geo {n} = ENNReal.ofReal ((1 / 2 : ℝ) / 2 ^ n) := pm_apply _ _ _ n
theorem log2 : 0 < Real.log 2 := Real.log_pos one_lt_two
theorem geo_exp (t : ℝ) (ht : t < Real.log 2) : ∫⁻ τ : ℕ, ENNReal.ofReal (Real.exp (t * (((fun k => k) τ : ℕ) : ℝ))) ∂geo ≠ ⊤ := by
  rw [lintegral_countable']
  have h1 : Real.exp t / 2 < 1 := by
    rw [div_lt_one two_pos]; calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.2 ht
      _ = 2 := Real.exp_log two_pos
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) * (Real.exp t / 2) ^ n := (summable_geometric_of_lt_one (by positivity) h1).mul_left _
  have e : ∀ n : ℕ, ENNReal.ofReal (Real.exp (t * (((fun k => k) n : ℕ) : ℝ))) * geo {n} = ENNReal.ofReal ((1 / 2 : ℝ) * (Real.exp t / 2) ^ n) := fun n => by
    rw [geo_atom, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    show Real.exp (t * (n : ℝ)) * _ = _
    rw [mul_comm t, Real.exp_nat_mul, div_pow]; ring
  simp only [e]
  exact hs.tsum_ofReal_ne_top
theorem geo_up : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ 1 < t * (1 / Real.log 2 + ε) ∧
    ∫⁻ τ : ℕ, ENNReal.ofReal (Real.exp (t * (((fun k => k) τ : ℕ) : ℝ))) ∂geo ≠ ⊤ := fun ε hε => by
  have hl := log2
  have hq : 0 < 1 / Real.log 2 + ε := by positivity
  have hlt : 1 / (1 / Real.log 2 + ε) < Real.log 2 := by
    rw [div_lt_iff₀ hq, mul_add, mul_one_div_cancel hl.ne']; nlinarith [mul_pos hl hε]
  obtain ⟨t, h1, h2⟩ := exists_between hlt
  exact ⟨t, (by positivity : 0 < 1 / (1 / Real.log 2 + ε)).trans h1, (div_lt_iff₀ hq).1 h1, geo_exp t h2⟩
theorem geo_fl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop ⊓ 𝓟 Set.univ, Real.exp (-((Real.log 2 + δ) * n)) ≤ geo.real {τ | (fun k => k) τ = n} := fun δ hδ => by
  rw [principal_univ, inf_top_eq]
  have h : Tendsto (fun n : ℕ => Real.exp (-(δ * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  show _ ≤ geo.real {n}
  rw [measureReal_def, geo_atom, ENNReal.toReal_ofReal (by positivity), show -((Real.log 2 + δ) * n) = -(n * Real.log 2) + -(δ * n) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, div_eq_mul_inv, mul_comm]
  gcongr
theorem geo_A : ∃ K : ℕ, ∀ n : ℕ, ∃ m ∈ (Set.univ : Set ℕ), n ≤ m ∧ m ≤ n + K := ⟨0, fun n => ⟨n, trivial, le_rfl, le_rfl⟩⟩

/-! ### a counting function of index one half -/
theorem inv_sq_sum : Summable fun k : ℕ => 1 / sq k := by
  refine ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).congr fun k => ?_
  simp [sq]
def zc : ℝ := (∑' k : ℕ, 1 / sq k)⁻¹
theorem zc_pos : 0 < zc := inv_pos.2 (inv_sq_sum.tsum_pos (fun k => by have := sq_pos k; positivity) 0 (by have := sq_pos 0; positivity))
def zp (k : ℕ) : ℝ := zc * (1 / sq k)
theorem zp_pos (k : ℕ) : 0 < zp k := by have := sq_pos k; have := zc_pos; unfold zp; positivity
theorem zp_sum : HasSum zp 1 := by
  have h := inv_sq_sum.hasSum.mul_left zc
  rwa [show zc * ∑' k : ℕ, 1 / sq k = 1 from inv_mul_cancel₀ (inv_pos.1 zc_pos).ne'] at h
def zm : Measure ℕ := (pm zp (fun n => (zp_pos n).le) zp_sum).toMeasure
instance : IsProbabilityMeasure zm := by unfold zm; infer_instance
theorem zm_atom : ProbabilityTheory.Occupancy.atomMass zm = zp := by
  funext n
  rw [ProbabilityTheory.Occupancy.atomMass, show zm {n} = _ from pm_apply _ _ _ n, ENNReal.toReal_ofReal (zp_pos n).le]
theorem zm_nu {x : ℝ} (hx : 0 < x) : ProbabilityTheory.Occupancy.nuR zp x = (⌊√(zc * x)⌋₊ : ℝ) := by
  have hc := zc_pos
  have e : ProbabilityTheory.Occupancy.heavySet zp x = Set.Iio ⌊√(zc * x)⌋₊ := by
    ext k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    show 1 / x ≤ zc * (1 / sq k) ↔ k < _
    rw [← Nat.succ_le_iff, Nat.le_floor_iff (Real.sqrt_nonneg _), Nat.cast_succ, Real.le_sqrt hk.le (by positivity),
      mul_one_div, div_le_div_iff₀ hx (sq_pos k), one_mul]
    rfl
  rw [ProbabilityTheory.Occupancy.nuR, if_pos hx, ProbabilityTheory.Occupancy.nu, e, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
theorem zm_rv : RegularVariation.RegularlyVarying (ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass zm)) (1 / 2) := fun lam hlam => by
  rw [zm_atom]
  have hc := zc_pos
  have hy : Tendsto (fun x : ℝ => √(zc * x)) atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc)
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (Real.sqrt_nonneg lam)).comp hy
  have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hy
  have h := h1.div h2 one_ne_zero
  rw [div_one, Real.sqrt_eq_rpow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs : 0 < √(zc * x) := Real.sqrt_pos.2 (by positivity)
  rw [zm_nu hx, zm_nu (mul_pos hlam hx)]
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_div_div_cancel_right₀ hs.ne', ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hlam.le, mul_left_comm]

/-! ### a slowly varying rare mass -/
abbrev Lv : Type := Σ j : ℕ, Fin (2 ^ j)
instance : MeasurableSpace Lv := ⊤
instance : MeasurableSingletonClass Lv := ⟨fun _ => trivial⟩
def lw (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * (j + 2))
theorem lw_pos (j : ℕ) : 0 < lw j := by unfold lw; positivity
theorem lw_part (J n : ℕ) (h : J ≤ n) : ∑ j ∈ Finset.range n, (if J ≤ j then lw j else 0) = 1 / ((J : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  induction n, h using Nat.le_induction with
  | base => rw [sub_self]; exact Finset.sum_eq_zero fun j hj => if_neg (not_le.2 (Finset.mem_range.1 hj))
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, if_pos hn, lw]; push_cast; field_simp; ring
theorem lw_sum (J : ℕ) : HasSum (fun j => if J ≤ j then lw j else 0) (1 / ((J : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j => by split_ifs; exacts [(lw_pos j).le, le_rfl]]
  have h : Tendsto (fun n : ℕ => 1 / ((J : ℝ) + 1) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / ((J : ℝ) + 1))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 / ((J : ℝ) + 1))
  exact h.congr' (by filter_upwards [eventually_ge_atTop J] with n hn using (lw_part J n hn).symm)
theorem lw_tsum (J : ℕ) : ∑' j, (if J ≤ j then ENNReal.ofReal (lw j) else 0) = ENNReal.ofReal (1 / ((J : ℝ) + 1)) := by
  rw [← (lw_sum J).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by split_ifs; exacts [(lw_pos j).le, le_rfl]) (lw_sum J).summable]
  refine tsum_congr fun j => ?_
  split_ifs <;> simp
def la (τ : Lv) : ℝ≥0∞ := ENNReal.ofReal (lw τ.1) / 2 ^ τ.1
theorem la_tail (J : ℕ) : ∑' τ : Lv, (if J ≤ τ.1 then la τ else 0) = ENNReal.ofReal (1 / ((J : ℝ) + 1)) := by
  rw [ENNReal.tsum_sigma', ← lw_tsum J]
  refine tsum_congr fun j => ?_
  rw [tsum_fintype]
  simp only [la, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_div_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · simp
def lp : PMF Lv := ⟨la, by
  rw [ENNReal.summable.hasSum_iff]; simpa using la_tail 0⟩
def lm : Measure Lv := lp.toMeasure
instance : IsProbabilityMeasure lm := by unfold lm; infer_instance
def lX (j : ℕ) : ℝ := j * Real.log 2 + Real.log (((j : ℝ) + 1) * (j + 2))
theorem lX_mono : StrictMono lX := strictMono_nat_of_lt_succ fun j => by
  have h : Real.log (((j : ℝ) + 1) * (j + 2)) < Real.log ((((j + 1 : ℕ) : ℝ) + 1) * ((j + 1 : ℕ) + 2)) := by
    apply Real.log_lt_log (by positivity); push_cast; nlinarith [j.cast_nonneg (α := ℝ)]
  unfold lX; push_cast at h ⊢; nlinarith [log2]
theorem lm_atom (τ : Lv) : ProbabilityTheory.Occupancy.atomMass lm τ = 1 * Real.exp (-lX τ.1) := by
  rw [ProbabilityTheory.Occupancy.atomMass, lm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  show (ENNReal.ofReal (lw τ.1) / 2 ^ τ.1).toReal = _
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (lw_pos _).le, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_mul, lX, Real.exp_neg,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (by positivity), lw, mul_inv, one_div, div_eq_mul_inv, mul_comm]
theorem lm_tail (J : ℕ) : lm.real {τ | J ≤ τ.1} = 1 / ((J : ℝ) + 1) := by
  rw [measureReal_def, lm, PMF.toMeasure_apply _ (show MeasurableSet {τ : Lv | J ≤ τ.1} from trivial)]
  have : ∀ τ : Lv, Set.indicator {τ : Lv | J ≤ τ.1} lp τ = if J ≤ τ.1 then la τ else 0 := fun τ => by
    simp only [Set.indicator_apply, Set.mem_setOf_eq]; split_ifs <;> rfl
  simp only [this]
  rw [la_tail, ENNReal.toReal_ofReal (by positivity)]
theorem lX_div (a b : ℕ) (c : ℕ) : Tendsto (fun k : ℕ => (((k : ℝ) + a) * Real.log 2 + (Real.log ((k : ℝ) + b) + Real.log ((k : ℝ) + c))) / ((k : ℝ) + 2)) atTop (𝓝 (Real.log 2)) := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : ∀ d : ℕ, Tendsto (fun k : ℕ => Real.log ((k : ℝ) + d) / ((k : ℝ) + 2)) atTop (𝓝 0) := fun d => by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (2 - d) 1 one_ne_zero).comp (tendsto_atTop_add_const_right atTop (d : ℝ) hk)
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, pow_one, one_mul]; congr 1; ring
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + a) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => 1 + ((a : ℝ) - 2) / ((k : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hk)).const_add 1
    rw [add_zero] at h
    refine h.congr fun k => ?_
    have : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have h := (h1.mul_const (Real.log 2)).add ((hl b).add (hl c))
  simp only [one_mul, add_zero] at h
  refine h.congr fun k => ?_
  ring
theorem lX_top : Tendsto lX atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const log2)
  have : 0 ≤ Real.log (((j : ℝ) + 1) * (j + 2)) := Real.log_nonneg (by nlinarith [j.cast_nonneg (α := ℝ)])
  unfold lX; linarith
theorem lm_lim : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * lm.real {τ | x < (fun τ : Lv => lX τ.1) τ}) atTop (𝓝 (Real.log 2)) := by
  classical
  have ex : ∀ x : ℝ, ∃ j, x < lX j := fun x => (lX_top.eventually_gt_atTop x).exists
  let J : ℝ → ℕ := fun x => Nat.find (ex x)
  have hJ : ∀ x j, x < lX j ↔ J x ≤ j := fun x j =>
    ⟨fun h => Nat.find_min' _ h, fun h => (Nat.find_spec (ex x)).trans_le (lX_mono.monotone h)⟩
  have hJt : Tendsto (fun x => J x - 1) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (lX j)] with x hx
    have : ¬ J x ≤ j := fun h => absurd ((hJ x j).2 h) (not_lt.2 hx)
    omega
  have lo := (lX_div 0 1 2).comp hJt
  have hi := (lX_div 1 2 3).comp hJt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (lX 0)] with x hx
    have h0 : ¬ J x ≤ 0 := fun h => absurd ((hJ x 0).2 h) (not_lt.2 hx)
    obtain ⟨k, hk⟩ : ∃ k, J x = k + 1 := ⟨J x - 1, by omega⟩
    have a1 : lX k ≤ x := not_lt.1 fun h => by have := (hJ x k).1 h; omega
    have a2 : x < lX (k + 1) := (hJ x (k + 1)).2 hk.le
    have e : lm.real {τ | x < (fun τ : Lv => lX τ.1) τ} = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      rw [← lm_tail (k + 1), ← hk]; congr 1; ext τ; exact hJ x τ.1
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    simp only [Function.comp_apply, e, Real.rpow_one, hk, Nat.add_sub_cancel]
    rw [mul_one_div, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
  · refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) a1) hk2.le
    rw [lX, Real.log_mul (by positivity) (by positivity)]; push_cast; ring
  · refine div_le_div_of_nonneg_right (le_trans a2.le (le_of_eq ?_)) hk2.le
    rw [lX, Real.log_mul (by positivity) (by positivity)]; push_cast; ring_nf
theorem lm_rv : RegularVariation.RegularlyVarying (ProbabilityTheory.Occupancy.rareMass lm) 0 :=
  ProbabilityTheory.Occupancy.regularlyVarying_rareMass_of_tail one_pos one_pos log2 (fun τ _ => lm_atom τ) lm_lim

end
end HY.Store.A2
