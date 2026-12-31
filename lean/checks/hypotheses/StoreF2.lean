import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
import StoreA5
import StoreA4
import StoreA6
import StoreA8
import StoreB1
import StoreA7
import StoreB2
import StoreB3
import StoreB6
import StoreB7
import StoreB8
import StoreB4
import StoreB5
import StoreC1
import StoreC2
import StoreC3
import StoreC4
import StoreE1
import StoreE2
import StoreE3
import StoreE4
import StoreE5
/- StoreF2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.F2
noncomputable section
open E5 (u1 bh tS)
/- the critical law on the branching rule -/
theorem cpr (C : Set Unit) (h : bh.IsFinishingCriticalClass critRows C) : IsClassPerronPair (bh.meanMatrix critRows) C (onesOfSet C) (onesOfSet C) := critRows_pairs' C h
def kX := (existsUnique_recursion_finishingSystem critRows_proper cpr).exists
def kF : ℕ → Unit → ℝ := kX.choose
theorem kFt (k : ℕ) : IsTailVector (bh.finishingSystem critRows critRows_proper) k (kF k) := (isTailVector_finishingSystem_iff_recursion critRows_proper cpr kF).2 kX.choose_spec k
theorem kOt : IsTailVector (Skeleton.offspringSystem critRows critRows_proper.1) 0 (kF 0) := (isTailVector_finishingSystem_iff_of_eq_one critRows_proper critRows_extinction 0 _).1 (kFt 0)
theorem dm : bh.meanMatrix (bh.extinctionDualRows critRows) = bh.meanMatrix critRows := by ext R S; exact meanMatrix_extinctionDualRows_of_eq_one critRows_proper (critRows_extinction R) S
theorem fm : (bh.finishingSystem critRows critRows_proper).meanMatrix = bh.meanMatrix critRows := (meanMatrix_finishingSystem critRows_proper).trans dm
theorem kD : IsDepthTailVector (bh.finishingSystem critRows critRows_proper) onesOfSet onesOfSet T0.critTail where
  fixed := by rw [fm]; exact (T0.critTail_isTail critRows_proper.1).fixed
  nonneg := (T0.critTail_isTail critRows_proper.1).nonneg
  zero_off R hR := by
    refine absurd ?_ (hR Set.univ (by rw [fm]; exact critRows_critical) () trivial)
    rw [fm]; exact E5.u_rch _ _
  on_class C hC R hR := by
    rw [fm] at hC
    have hC' : bh.IsFinishingCriticalClass critRows C := by rw [(critRows_critical_iff C).1 hC]; exact critRows_finishing
    rw [classConstant_finishingSystem critRows_proper hC' (cpr C hC')]
    exact (T0.critTail_isTail critRows_proper.1).on_class C hC R hR
theorem kE (C : Set Unit) (h : bh.IsFinishingCriticalClass critRows C) : IsEntranceRight (bh.finishingSystem critRows critRows_proper) C (onesOfSet C) (onesOfSet C) := by
  unfold IsEntranceRight; rw [fm]; exact E5.cER C h.1
theorem kN (C C' : Set Unit) (h : bh.IsFinishingCriticalClass critRows C) (h' : bh.IsFinishingCriticalClass critRows C') (hn : C ≠ C') : ∀ c ∈ C, ∀ c' ∈ C', ¬ (bh.meanMatrix critRows).Reachable c c' := E5.chN C C' h.1 h'.1 hn
def hX := exists_classMixVectorLaw_data_of_isProperLaw critRows_proper 1 (critRows_criticalHeight_pos ())
def Xu := hX.choose
def Xv := hX.choose_spec.choose
def Xk := hX.choose_spec.choose_spec.choose
def Xt := hX.choose_spec.choose_spec.choose_spec.choose
def Xh := hX.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
def hY := exists_perron_depthTail_entrance_vectors (reducibleCritical_depthUnrolledMod_heightOneSystem critRows_proper critRows_mass 1 (critRows_ruleHeight_pos ()))
def Yu := hY.choose
def Yv := hY.choose_spec.choose
def Yk := hY.choose_spec.choose_spec.choose
def Yt := hY.choose_spec.choose_spec.choose_spec.choose
def Yh := hY.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
/- the subcritical law on the branching rule -/
theorem sdm : bh.meanMatrix (bh.extinctionDualRows subRows) = bh.meanMatrix subRows := by ext R S; exact meanMatrix_extinctionDualRows_of_eq_one subRows_proper (subRows_extinction_one R) S
theorem sos : 0 < (bh.meanMatrix (bh.extinctionDualRows subRows)).ownRate () := by rw [sdm]; exact subRows_ownRate_pos _
theorem sop : IsLeadingPeriodMultiple (bh.meanMatrix (bh.extinctionDualRows subRows)) () 1 := by rw [sdm]; exact subRows_period _ _
theorem snn : ∀ i j, 0 ≤ bh.meanMatrix subRows i j := fun _ _ => by rw [subRows, boom_mean_apply]; norm_num
theorem spm : IsPeriodMultiple (((bh.meanMatrix subRows).ownRate ())⁻¹ • Matrix.reachedMatrix (bh.meanMatrix subRows) ()) 1 := (isLeadingPeriodMultiple_iff snn (subRows_ownRate_pos _) one_pos).1 (subRows_period _ _)
def sK0 := exists_isResidueTailFamily_of_criticalHeight_eq_zero subRows_proper (subRows_criticalHeight ()) sos one_pos (by rw [sdm]; exact spm)
def rk0 := sK0.choose
theorem rk0h : IsResidueTailFamily (bh.finishingSystem subRows subRows_proper) () 1 0 rk0 := sK0.choose_spec.1
def sK1 := exists_isResidueTailFamily_of_ownRate_lt_one subRows_proper (subRows_ownRate_lt ()) (subRows_ownRate_pos ()) one_pos spm
def rk1 := sK1.choose
theorem rk1h : IsResidueTailFamily (Skeleton.offspringSystem subRows subRows_proper.1) () 1 0 rk1 := sK1.choose_spec.1
theorem srad : (bh.meanMatrix subRows).realRadius = 1/2 := by rw [subRows, boom_radius (by norm_num)]; norm_num
theorem sr0 : 0 < (bh.meanMatrix subRows).realRadius := by rw [srad]; norm_num
theorem scl : (bh.meanMatrix subRows).IsClass Set.univ := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨1, one_pos, by rw [pow_one, subRows, boom_mean_apply]; norm_num⟩, fun _ _ _ => trivial⟩
theorem suv (D : Set Unit) (h : (bh.meanMatrix subRows).IsClass D) : D = Set.univ := by
  obtain ⟨x, hx⟩ := h.nonempty; exact Set.eq_univ_of_forall fun _ => hx
theorem spw (a b : Unit) : 0 < (bh.meanMatrix subRows ^ 1) a b := by rw [pow_one, subRows, boom_mean_apply]; norm_num
theorem sl : Matrix.vecMul u1 (bh.meanMatrix subRows) = (bh.meanMatrix subRows).realRadius • u1 := A1.unit_eig _ (snn _ _)
theorem sr : (bh.meanMatrix subRows).mulVec u1 = (bh.meanMatrix subRows).realRadius • u1 := A1.unit_eigr _ (snn _ _)
theorem d1 : (u1 : Unit → ℝ) ⬝ᵥ u1 = 1 := by simp [dotProduct]
theorem spq (h) (p : ∀ k : ℕ, h ∣ k) : h = 1 := Nat.dvd_one.1 (p 1)
theorem per1 (M : Matrix Unit Unit ℝ) (h : ∀ i j, 0 < M i j) : M.IsPeriod () 1 := by
  exact ⟨one_pos, fun _ _ => one_dvd _, fun d _ hd => hd 1 (by rw [pow_one]; exact h _ _)⟩
theorem zz (M : Matrix Unit Unit ℝ) : M.IsCyclicClassMap () 1 fun _ => 0 := fun _ _ _ => Subsingleton.elim _ _
theorem mzl : Tendsto (fun n : ℕ => (((fun _ => 0 : ℕ → ℕ) n : ℕ) : ℝ) / (n:ℝ)) atTop (𝓝 0) := by simp
/- no critical class: the zero solution -/
theorem st0 {W : Type*} [Fintype W] [DecidableEq W] (F : MonotonePolySystem W) (h : ∀ C, ¬ IsCriticalClass F.meanMatrix C) (u v ut : Set W → W → ℝ) (t : ℝ) (w : W → ℝ) : SolvesTransformRecursion F u v ut t w (fun _ _ => 0) where
  zero _ _ _ := rfl
  base C hC := absurd hC (h C)
  step _ C hC := absurd hC (h C)
  harmonic k R _ _ := by simp [Matrix.mulVec, dotProduct]
theorem hn1 (C : Set Unit) : ¬ IsCriticalClass (Skeleton.offspringSystem haltRows haltRows_proper.1).meanMatrix C := haltRows_no_critical C
theorem hn2 (C : Set Unit) : ¬ IsCriticalClass (halt.finishingSystem haltRows haltRows_proper).meanMatrix C := by
  rw [meanMatrix_finishingSystem, E5.mm0, ← E5.mm0 haltRows]; exact haltRows_no_critical C
theorem hn3 (C) : ¬ IsCriticalClass ((Skeleton.offspringSystem haltRows haltRows_proper.1).depthUnrolledMod 1).meanMatrix C := fun h => by
  obtain ⟨D, hD, _⟩ := exists_isCriticalClass_of_depthUnrolledMod 1 h; exact hn1 D hD
theorem hn4 (C) : ¬ IsCriticalClass ((halt.finishingSystem haltRows haltRows_proper).depthUnrolledMod 1).meanMatrix C := fun h => by
  obtain ⟨D, hD, _⟩ := exists_isCriticalClass_of_depthUnrolledMod 1 h; exact hn2 D hD
theorem hn5 (C : Set Unit) : ¬ halt.IsFinishingCriticalClass haltRows C := fun h => haltRows_no_critical C h.1
/- the fork -/
abbrev fk := TwoExponentsWitness.fork
abbrev fq := TwoExponentsWitness.uniformLaw
theorem fqp : fk.IsProperLaw fq := TwoExponentsWitness.isProperLaw_uniformLaw
def fX := exists_isPerronFamily (M := fk.meanMatrix fq) TwoExponentsWitness.meanMatrix_uniformLaw_nonneg
def fu := fX.choose
def fv := fX.choose_spec.choose
theorem fuv (C) (h : fk.IsFinishingCriticalClass fq C) : IsClassPerronPair (fk.meanMatrix fq) C (fu C) (fv C) := fX.choose_spec.choose_spec C h.1
theorem fc2 : fk.IsFinishingCriticalClass fq {2} := (TwoExponentsWitness.isFinishingCriticalClass_uniformLaw_iff _).2 (by first | exact Or.inl rfl | exact ⟨2, Or.inl rfl, rfl⟩ | simp)
theorem fh1 : fk.criticalHeight fq 1 = 0 + 1 := by rw [TwoExponentsWitness.criticalHeight_uniformLaw]; rfl
theorem fno (C) (h : fk.IsFinishingCriticalClass fq C) : (1 : Fin 5) ∉ C := by
  rcases TwoExponentsWitness.eq_singleton_of_isCriticalClass h.1 with rfl | rfl | rfl <;> decide
/- a law that never stops -/
def lpr : B8.rs.ProdFun := fun _ (p : Bool) => if p then 1 else 0
theorem lpp : B8.rs.IsProperLaw lpr := ⟨fun _ p => by unfold lpr; split_ifs <;> norm_num, fun R => by show ∑ p : Bool, lpr R p = 1; simp [lpr]⟩
theorem lpn (R : Unit) : ¬ B8.rs.IsMaskProductive (B8.rs.supportMask lpr) R := fun h => by
  induction h with
  | step p hp _ ih =>
    match p, hp, ih with
    | true, _, ih => exact ih () (by simp)
    | false, hp, _ => exact absurd ((Finset.mem_filter.1 hp).2) (by simp [lpr])
theorem lpe : B8.rs.extinctionVector lpr () = 0 := le_antisymm (not_lt.1 fun h => lpn () ((extinctionVector_pos_iff_isMaskProductive lpp).1 h)) (extinctionVector_nonneg_of_isProperLaw lpp ())
theorem lpf (C : Set Unit) : ¬ B8.rs.IsFinishingCriticalClass lpr C := fun h => by
  obtain ⟨x, hx⟩ := h.1.1.nonempty; have := h.2 x hx; rw [lpe] at this; exact zero_ne_one this
/- sizes: the halting rule -/
theorem hw (x : ℝ) (Q : halt.ProdFun) : ENNReal.ofReal x < halt.sizeWall Q () := by rw [E5.hsw]; exact ENNReal.ofReal_lt_top
theorem htt : NamedLaw.treeTotal haltRows () ≠ 0 := by
  unfold NamedLaw.treeTotal TreeSystem.treeTotal
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb]
  simp only [haltTree, ScoreTransform.derivFactor, E5.hr1, ENNReal.ofReal_one, one_mul]
  rw [Finset.prod_eq_one fun x _ => x.2.elim0]; exact one_ne_zero
theorem hST : BranchingGap.sizeTransform halt haltRows 1 () = 1 := by
  unfold BranchingGap.sizeTransform; rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb, E5.htp]; simp
theorem hnc : DerivationLaw.nodeCount haltTree = 1 := by simp [haltTree, DerivationLaw.nodeCount]
theorem hES : halt.sizeTiltExpectedSize haltRows 1 () = 1 := by
  unfold Skeleton.sizeTiltExpectedSize; rw [hST, tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb, E5.htp, hnc]; simp
def hmu : Measure (halt.Derivation ()) := Measure.dirac haltTree
theorem hmp : IsProbabilityMeasure hmu := by unfold hmu; infer_instance
theorem hmi : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂hmu = halt.sizeTiltExpectedSize haltRows 1 () := by
  rw [hES]; unfold hmu; rw [lintegral_dirac]; rw [hnc]; simp
theorem hpq (τ : halt.Derivation ()) : Skeleton.Derivation.prob haltRows τ ≠ 0 := by rw [E5.hde τ haltTree, E5.htp]; exact one_ne_zero
theorem hfs (f : halt.Derivation () → ℝ) : Summable f := (E5.hs1 f).summable
theorem h1p (Q : halt.ProdFun) (hQ : halt.IsProperLaw Q) (R : Unit) (p : halt.Production R) : Q R p = 1 := by
  have h := hQ.2 R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim b p) hb] at h; exact h
theorem hsz : halt.sizeTiltRows haltRows 1 = haltRows := by
  funext R p; rw [E5.hr1]
  exact h1p _ (isProperLaw_sizeTiltRows haltRows_proper.1 zero_le_one (fun R => (E5.hst 1 one_pos _ haltRows_charge R).1) (fun R => (E5.hst 1 one_pos _ haltRows_charge R).2)) R p
theorem hmt (τ : halt.Derivation ()) : (hmu {τ}).toReal = Skeleton.Derivation.prob (halt.sizeTiltRows haltRows 1) τ := by
  rw [hsz, E5.hde τ haltTree, E5.htp]; unfold hmu; simp
theorem hme (g : (halt.Derivation () → ℝ) → halt.Derivation () → ℝ) : ∑' τ, g (fun τ' => (hmu {τ'}).toReal) τ = ∑' τ, g (fun τ' => Skeleton.Derivation.prob (halt.sizeTiltRows haltRows 1) τ') τ := by
  rw [show (fun τ' => (hmu {τ'}).toReal) = fun τ' => Skeleton.Derivation.prob (halt.sizeTiltRows haltRows 1) τ' from funext hmt]
theorem has : (halt.attainableSizes ()).Subsingleton := fun a ⟨τ, h⟩ b ⟨σ, h'⟩ => by rw [← h, ← h', E5.hde τ σ]
theorem hsub1 (h) : (halt.restrictToKept (halt.supportMask haltRows) () h).IsSubcriticalLaw (halt.keptConditionedRows haltRows (halt.supportMask haltRows) () h) := by
  refine (Matrix.realRadius_lt_one_iff _).1 ?_
  have : (halt.restrictToKept (halt.supportMask haltRows) () h).meanMatrix (halt.keptConditionedRows haltRows (halt.supportMask haltRows) () h) = 0 := by
    ext R S; rw [Skeleton.meanMatrix_apply]; exact Finset.sum_eq_zero fun p _ => by
      rw [show (halt.restrictToKept (halt.supportMask haltRows) () h).mult R p S = 0 from rfl]; simp
  rw [this]; unfold Matrix.realRadius; rw [Matrix.spectralRadius_zero_map_ofReal]; simp
theorem hsub2 : ((halt.maskSub haltRows_proper.support).precondition ()).IsSubcriticalLaw ((halt.maskSub haltRows_proper.support).restrictProdFun () (halt.supportRestrict haltRows haltRows haltRows_proper.support.2)) := by
  refine (Matrix.realRadius_lt_one_iff _).1 ?_
  have : ((halt.maskSub haltRows_proper.support).precondition ()).meanMatrix ((halt.maskSub haltRows_proper.support).restrictProdFun () (halt.supportRestrict haltRows haltRows haltRows_proper.support.2)) = 0 := by
    ext R S; rw [Skeleton.meanMatrix_apply]; exact Finset.sum_eq_zero fun p _ => by
      rw [show ((halt.maskSub haltRows_proper.support).precondition ()).mult R p S = 0 from rfl]; simp
  rw [this]; unfold Matrix.realRadius; rw [Matrix.spectralRadius_zero_map_ofReal]; simp
def hD := Skeleton.sizeTiltRows_liveTable_door haltRows haltRows_proper.1 () htt 1 one_pos (hw 1 _)
theorem hlk : halt.IsMaskProductive (halt.supportMask (halt.liveTableWeight haltRows)) () := isMaskProductive_liveTable haltRows_proper.1 htt
def hDm : (halt.liveTableSkeleton haltRows () hlk).ProdFun := (halt.liveTableSkeleton haltRows () hlk).chartInv (fun _ _ => 1) (halt.liveTableRead haltRows (halt.sizeTiltRows haltRows 1) () hlk)
theorem hDs : (halt.liveTableSkeleton haltRows () hlk).IsShareVector hDm := (hD.2.2.2.2.2.2.2 (fun _ _ => 1) fun _ _ => one_pos).1
theorem hDc : (halt.liveTableSkeleton haltRows () hlk).chart (fun _ _ => 1) hDm = halt.liveTableRead haltRows (halt.sizeTiltRows haltRows 1) () hlk := (hD.2.2.2.2.2.2.2 (fun _ _ => 1) fun _ _ => one_pos).2.1
theorem hks (h) : (() : Unit) ∈ halt.keptReachSet (halt.supportMask (halt.liveTableWeight haltRows)) () h := (Skeleton.mem_keptReachSet _ _ h).2 .refl
theorem hc1 : halt.chart halt.unitCharge haltRows = halt.sizeTiltRows halt.unitCharge 1 := by
  funext R p; rw [h1p _ E5.hsp1]
  exact h1p _ (priced halt (E5.hP _) (fun _ _ => one_pos) haltRows_shares).output_isProperLaw R p
/- sizes: the branching rule -/
abbrev W := E5.bW
theorem bna : ¬ (bh.attainableSizes ()).Subsingleton := fun h => (E5.bnc).ne (h ⟨E5.bl, rfl⟩ ⟨E5.bb2, rfl⟩)
theorem snw : ∀ (T : Unit) (p : bh.Production T), 0 ≤ subRows T p := subRows_proper.1
theorem blwP (a : ℝ) (h0 : 0 < a) (h1 : a < 1) : 0 < W * a ∧ ENNReal.ofReal (W * a) < bh.sizeWall subRows () := by
  have := E5.bW0
  refine ⟨mul_pos this h0, ?_⟩; rw [E5.bWe]; exact (ENNReal.ofReal_lt_ofReal_iff this).2 (mul_lt_of_lt_one_right this h1)
theorem wpos (τ : bh.Derivation ()) : 0 < Skeleton.Derivation.prob subRows τ := RootConditioning.prob_pos subRows_positive τ
theorem wsz (τ : bh.Derivation ()) : bh.strataSum subRows () (DerivationLaw.nodeCount τ) 1 ≠ 0 := fun h => by
  unfold Skeleton.strataSum at h
  have := ENNReal.tsum_eq_zero.1 h τ
  rw [if_pos rfl, ENNReal.rpow_one] at this
  exact (ENNReal.ofReal_pos.2 (wpos τ)).ne' this
theorem wns : ¬ {n : ℕ | bh.strataSum subRows () n 1 ≠ 0}.Subsingleton := fun h => (E5.bnc).ne (h (wsz E5.bl) (wsz E5.bb2))
theorem bsm : StrictMonoOn (fun x : ℝ => bh.sizeTiltExpectedSize subRows x ()) {x : ℝ | 0 < x ∧ ENNReal.ofReal x < bh.sizeWall subRows ()} := Skeleton.strictMonoOn_sizeTiltExpectedSize snw wns
def y0 : ℝ := W * (1/2)
theorem y0m : y0 ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < bh.sizeWall subRows ()} := blwP _ (by norm_num) (by norm_num)
def L0 : ℝ≥0∞ := bh.sizeTiltExpectedSize subRows y0 ()
theorem L0u : L0 < ⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < bh.sizeWall subRows ()}), bh.sizeTiltExpectedSize subRows y () :=
  lt_of_lt_of_le (bsm y0m (blwP (3/4) (by norm_num) (by norm_num)) (by unfold y0; have := E5.bW0; linarith)) (le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < bh.sizeWall subRows ()}) => bh.sizeTiltExpectedSize subRows y ()) (W * (3/4)) (blwP (3/4) (by norm_num) (by norm_num)))
theorem esz1 (x : ℝ) (hx : x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < bh.sizeWall subRows ()}) : 1 ≤ bh.sizeTiltExpectedSize subRows x () := by
  unfold Skeleton.sizeTiltExpectedSize
  have h0 : BranchingGap.sizeTransform bh subRows x () ≠ 0 := (BranchingGap.sizeTransform_pos branchOrHalt_productive subRows_positive hx.1 ()).ne'
  have h1 : BranchingGap.sizeTransform bh subRows x () ≠ ⊤ := Skeleton.sizeTransform_ne_top_of_lt_sizeWall hx.2
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl h1), one_mul]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (Skeleton.one_le_nodeCount τ)))
theorem inf1 : sInf {n : ℕ | bh.strataSum subRows () n 1 ≠ 0} ≤ 1 := Nat.sInf_le (by have := wsz E5.bl; rwa [show DerivationLaw.nodeCount E5.bl = 1 by simp [E5.bl, DerivationLaw.nodeCount]] at this)
theorem L0l : ((sInf {n : ℕ | bh.strataSum subRows () n 1 ≠ 0} : ℕ) : ℝ≥0∞) < L0 :=
  lt_of_le_of_lt (by exact_mod_cast inf1) (lt_of_le_of_lt (esz1 _ (blwP (1/4) (by norm_num) (by norm_num))) (bsm (blwP (1/4) (by norm_num) (by norm_num)) y0m (by unfold y0; have := E5.bW0; linarith)))
theorem w1 : 1 < bh.sizeWall subRows () := by
  have h : 0 < Real.log W := (E5.bin 0).1 E5.bi1'
  rw [E5.bWe, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff E5.bW0).2 ((Real.log_pos_iff E5.bW0.le).1 h)
theorem o1m : (1:ℝ) ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < bh.sizeWall subRows ()} := ⟨one_pos, by rw [ENNReal.ofReal_one]; exact w1⟩
theorem bwG : ENNReal.ofReal W < ENNReal.ofReal (W + 1) := (ENNReal.ofReal_lt_ofReal_iff (by have := E5.bW0; linarith)).2 (by linarith)
theorem bwU : bh.sizeWall subRows () < ENNReal.ofReal (W + 1) := by rw [E5.bWe]; exact bwG
theorem buU : bh.sizeWall bh.unitCharge () < ENNReal.ofReal (T0.boomWall + 1) := by rw [T0.boomWall_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by have := T0.boomWall_pos; linarith)).2 (by linarith)
theorem bct : (Condensation.cutGraph bh).Productive := fun R => .step E5.b1 fun S h => by
  exfalso; apply h; simp [Condensation.cutGraph]
def bcp : bh.CutPricing := pricedOne (Condensation.cutGraph bh) bct
/- shares that leave a loop -/
theorem utg {H : Skeleton Unit} (m : ℕ → H.ProdFun) (l : H.ProdFun) (h : ∀ p, Tendsto (fun t => m t () p) atTop (𝓝 (l () p))) : Tendsto m atTop (𝓝 l) := tendsto_pi_nhds.2 fun _ => tendsto_pi_nhds.2 fun p => h p
def ee (t : ℕ) : ℝ := 1 / ((t:ℝ) + 1)
theorem ep (t : ℕ) : 0 < ee t := by unfold ee; positivity
theorem e1 (t : ℕ) : ee t ≤ 1 := by unfold ee; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ t := Nat.cast_nonneg t; linarith
theorem e0l : Tendsto ee atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
def wm (_ : Unit) (p : Bool) : ℝ := if p then 2 else 0
def wt (t : ℕ) (_ : Unit) (p : Bool) : ℝ := if p then 2 - ee t else ee t
abbrev rs := B8.rs
abbrev rm : rs.ProdFun := wm
abbrev rt (t : ℕ) : rs.ProdFun := wt t
abbrev tM : tS.ProdFun := wm
abbrev tT (t : ℕ) : tS.ProdFun := wt t
theorem rn (R : Unit) : rs.n R = 2 := rfl
theorem tn (R : Unit) : tS.n R = 2 := rfl
theorem wtp (t : ℕ) (R : Unit) (p : Bool) : 0 < wt t R p := by unfold wt; split_ifs <;> linarith [ep t, e1 t]
theorem rts (t : ℕ) : rs.IsShareVector (rt t) := ⟨fun R p => wtp t R p, fun R => by show ∑ p : Bool, wt t R p = ((rs.n R : ℕ) : ℝ); rw [rn, Fintype.sum_bool]; simp [wt]⟩
theorem tts (t : ℕ) : tS.IsShareVector (tT t) := ⟨fun R p => wtp t R p, fun R => by show ∑ p : Bool, wt t R p = ((tS.n R : ℕ) : ℝ); rw [tn, Fintype.sum_bool]; simp [wt]⟩
theorem wl (R : Unit) (p : Bool) : Tendsto (fun t => wt t R p) atTop (𝓝 (wm R p)) := by
  cases p
  · simpa [wt, wm] using e0l
  · simpa [wt, wm] using e0l.const_sub 2
theorem tMc : tS.IsClosedShare tM := ⟨fun R p => by show 0 ≤ wm R p; unfold wm; split_ifs <;> norm_num, fun R => by show ∑ p : Bool, wm R p = ((tS.n R : ℕ) : ℝ); rw [tn, Fintype.sum_bool]; simp [wm]⟩
theorem tMn (R : Unit) : ¬ (tS.maskSub tMc.support).IsProductive R := fun h => by
  induction h with
  | step p _ ih =>
    obtain ⟨p, hp⟩ := p
    match p, hp, ih with
    | true, _, ih => exact ih () (by show tS.mult () true () ≠ 0; simp)
    | false, hp, _ => exact absurd ((Finset.mem_filter.1 hp).2) (by simp [wm])
theorem tMN : ¬ (tS.maskSub tMc.support).Productive := fun h => tMn () (h ())
theorem tTl : Tendsto tT atTop (𝓝 tM) := utg _ _ fun p => wl () p
def wo : tS.ProdFun := fun _ _ => 1
theorem woc : tS.IsClosedShare wo := ⟨fun _ _ => zero_le_one, (share_one tS).2⟩
theorem wop : (tS.maskSub woc.support).Productive := fun R => .step ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, one_pos⟩⟩ fun S h => absurd (show tS.mult () false S = 0 from BranchingDivergence.treeSkeleton_mult false) h
theorem rl (R : Unit) (hR : R ∈ (Finset.univ : Finset Unit)) (p : rs.Production R) : Laps.inComponentChildren rs Finset.univ R p ≤ 1 := by
  match p with
  | true => simp [Laps.inComponentChildren, RigidSelfLoopWitness.skeleton]
  | false => simp [Laps.inComponentChildren, RigidSelfLoopWitness.skeleton]
theorem ro (R : Unit) (hR : R ∈ (Finset.univ : Finset Unit)) (p : rs.Production R) (h : Laps.inComponentChildren rs Finset.univ R p = 0) : rm R p = 0 := by
  match p, h with
  | true, h => simp [Laps.inComponentChildren, RigidSelfLoopWitness.skeleton] at h
  | false, _ => rfl
theorem rA : Skeleton.componentShareMatrix (G := rs) Finset.univ rm = fun _ _ => 1 := by
  ext R S
  show ∑ p : Bool, wm R.1 p / (rs.n R.1 : ℝ) * (rs.mult R.1 p S.1 : ℝ) = 1
  rw [Fintype.sum_bool, rn]; simp [wm, RigidSelfLoopWitness.skeleton]
instance uU : Subsingleton {x // x ∈ (Finset.univ : Finset Unit)} := ⟨fun _ _ => Subtype.ext rfl⟩
theorem ri : (Skeleton.componentShareMatrix (G := rs) Finset.univ rm).IsIrreducible := by
  have h : ∀ i j, 0 < Skeleton.componentShareMatrix (G := rs) Finset.univ rm i j := fun i j => by rw [rA]; exact one_pos
  exact Matrix.IsPrimitive.isIrreducible ⟨fun i j => (h i j).le, 1, one_pos, fun i j => by rw [pow_one]; exact h i j⟩
theorem us (f : {x // x ∈ (Finset.univ : Finset Unit)} → ℝ) : ∑ x, f x = f ⟨(), Finset.mem_univ _⟩ := Fintype.sum_eq_single _ fun x hx => absurd (Subsingleton.elim _ _) hx
theorem rst : Matrix.vecMul (fun _ : {x // x ∈ (Finset.univ : Finset Unit)} => (1:ℝ)) (Skeleton.componentShareMatrix (G := rs) Finset.univ rm) = fun _ => 1 := by
  rw [rA]; funext x; simp only [Matrix.vecMul, dotProduct]; rw [us]; norm_num
abbrev bf (R : Unit) : {q : Bool // q ≠ true} := ⟨false, by simp⟩
theorem bs' (f : {q : Bool // q ≠ true} → ℝ) (i : Fintype {q : Bool // q ≠ true}) : ∑ q, f q = f ⟨false, by simp⟩ := Fintype.sum_eq_single _ fun x hx => absurd (Subtype.ext (by simpa using x.2)) hx
theorem rrs (t : ℕ) : Skeleton.restShare (G := rs) (rt t) (R := ()) true = ee t / 2 := by
  unfold Skeleton.restShare; refine (bs' _ _).trans ?_; show wt t () false / ((rs.n () : ℕ) : ℝ) = _; rw [rn]; simp [wt]
theorem trs (t : ℕ) : Skeleton.restShare (G := tS) (tT t) (R := ()) true = ee t / 2 := by
  unfold Skeleton.restShare; refine (bs' _ _).trans ?_; show wt t () false / ((tS.n () : ℕ) : ℝ) = _; rw [tn]; simp [wt]
theorem rp0 (x : Unit → ℝ) : rs.prodCharge (fun _ _ => 1) x (R := ()) false = 1 := by simp [Skeleton.prodCharge, RigidSelfLoopWitness.skeleton]
theorem tp0 (x : Unit → ℝ) : tS.prodCharge (fun _ _ => 1) x (R := ()) false = 1 := by simp [Skeleton.prodCharge]
theorem rrc (t : ℕ) : Skeleton.restCharge (G := rs) (fun _ _ => 1) (rt t) (R := ()) true = 1 := by
  unfold Skeleton.restCharge; rw [rrs]
  refine (congrArg (ee t / 2 / ·) ((bs' _ _).trans (?_ : _ = ee t / 2))).trans (div_self (by have := ep t; positivity))
  show wt t () false / ((rs.n () : ℕ) : ℝ) * _ = _; rw [rn, rp0]; simp [wt]
theorem trc (t : ℕ) : Skeleton.restCharge (G := tS) (fun _ _ => 1) (tT t) (R := ()) true = 1 := by
  unfold Skeleton.restCharge; rw [trs]
  refine (congrArg (ee t / 2 / ·) ((bs' _ _).trans (?_ : _ = ee t / 2))).trans (div_self (by have := ep t; positivity))
  show wt t () false / ((tS.n () : ℕ) : ℝ) * _ = _; rw [tn, tp0]; simp [wt]
theorem lch {H : Skeleton Unit} (m : H.ProdFun) (p : H.Production ()) : Skeleton.loopCharge (fun _ _ => 1) m p = 1 := by
  unfold Skeleton.loopCharge; simp [Function.update]
theorem re0 : Tendsto (fun t => ee t / 2) atTop (𝓝 0) := by simpa using e0l.div_const 2
theorem tr1 : Tendsto (fun t => Skeleton.restShare (G := rs) (rt t) (R := ()) true) atTop (𝓝 0) := by simp only [rrs]; exact re0
theorem tr2 : Tendsto (fun t => Skeleton.restShare (G := tS) (tT t) (R := ()) true) atTop (𝓝 0) := by simp only [trs]; exact re0
theorem tr3 : Tendsto (fun t => Skeleton.restCharge (G := rs) (fun _ _ => 1) (rt t) (R := ()) true) atTop (𝓝 1) := by simp only [rrc]; exact tendsto_const_nhds
theorem tr4 : Tendsto (fun t => Skeleton.restCharge (G := tS) (fun _ _ => 1) (tT t) (R := ()) true) atTop (𝓝 1) := by simp only [trc]; exact tendsto_const_nhds
theorem tr5 : Tendsto (fun t => Skeleton.loopCharge (G := rs) (fun _ _ => 1) (rt t) (R := ()) true) atTop (𝓝 1) := (tendsto_congr fun t => lch _ _).2 tendsto_const_nhds
theorem tr6 : Tendsto (fun t => Skeleton.loopCharge (G := tS) (fun _ _ => 1) (tT t) (R := ()) true) atTop (𝓝 1) := (tendsto_congr fun t => lch _ _).2 tendsto_const_nhds
def rPt (t : ℕ) : rs.PricedGrammar := priced rs RigidSelfLoopWitness.skeleton_productive (charge_one _) (rts t)
def tPt (t : ℕ) : tS.PricedGrammar := priced tS E5.tprod (charge_one _) (tts t)
theorem rmt : rs.mult () true () = 1 := by simp [RigidSelfLoopWitness.skeleton]
theorem tmt : 2 ≤ tS.mult () true () := by simp
theorem pne : ∃ q : Bool, q ≠ true := ⟨false, by simp⟩
/- the bound at a face that is not productive -/
def dl : ℝ := tS.shareScale (tT 0) ()
open Classical in
def el : ℝ := ∑ p with p ∉ tS.supportMask tM (), tT 0 () p / (tS.n () : ℝ)
theorem dl0 : 0 ≤ dl := by unfold dl Skeleton.shareScale; exact div_nonneg (Finset.sum_nonneg fun p _ => (wtp 0 () p).le) (Nat.cast_nonneg _)
theorem dl1 (S : Unit) : tS.shareScale (tT 0) S ≤ 1 + dl := le_add_of_nonneg_left zero_le_one
/- segments on the halting rule -/
theorem hsg (a b : ℝ) (m : halt.ProdFun) (x : Unit → ℝ) : ∑ p : halt.Production (), ((fun _ => b : halt.Production () → ℝ) p - (fun _ => a : halt.Production () → ℝ) p) / halt.prodChargeFun (fun _ _ => 1) x () p = b - a := by
  rw [Fintype.sum_eq_single (Classical.arbitrary (halt.Production ())) fun y hy => absurd (Subsingleton.elim _ _) hy]; simp [Skeleton.prodChargeFun, Skeleton.prodCharge]
theorem hB0 (k : halt.ProdFun) (R : Unit) (p q : halt.Production R) (i : ℕ) : |Real.log ((fun _ _ => 1 : halt.ProdFun) R p) - Real.log ((fun _ _ => 1 : halt.ProdFun) R q) + (i:ℝ) * (k R p - k R q)| ≤ 0 := by rw [Subsingleton.elim p q]; simp
/- powers of a one-by-one matrix -/
theorem upw (M : Matrix Unit Unit ℝ) (k : ℕ) (R S : Unit) : (M ^ k) R S = (M () ()) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, pow_succ]; rw [show (M ^ k) R default = (M () ()) ^ k from ih]
theorem spk (R S : Unit) : Tendsto (fun k => (bh.meanMatrix superRows ^ k) R S / (3/2:ℝ) ^ k) atTop (𝓝 ((u1 : Unit → ℝ) R * (u1 : Unit → ℝ) S)) := by
  simp only [upw, superRows, boom_mean_apply]; norm_num
/- discounted charges -/
theorem cuv (R : Unit) (used) : {T | CountFlow.UsedReaches bh used R T} = Set.univ := Set.eq_univ_of_forall fun _ => .refl
theorem cbr : (1:ℝ) ≤ ((bh.meanMatrix critRows).blockOn {T | CountFlow.UsedReaches bh (fun T q => 0 < critRows T q) () T}).realRadius := by rw [cuv, Matrix.blockOn_univ, critRows_radius]
theorem cdp (T : Unit) : 0 < bh.chargePerNode (fun _ _ => 1) critRows T := Finset.sum_pos (fun p _ => mul_pos (critRows_positive T p) one_pos) ⟨(0 : Fin 2), Finset.mem_univ _⟩
theorem hbu : ((halt.meanMatrix haltRows).blockOn Set.univ).realRadius < 1 := by rw [Matrix.blockOn_univ, E5.mm0, E5.urad _ le_rfl]; exact one_pos
theorem hr1 : (halt.meanMatrix haltRows).realRadius < 1 := by rw [E5.mm0, E5.urad _ le_rfl]; exact one_pos
/- Newton steps for tree totals -/
def nw : ∀ T : Unit, halt.Production T → ℝ≥0∞ := fun _ _ => 1
theorem nT (T : Unit) : TreeSystem.treeTotal nw T = 1 := by
  unfold TreeSystem.treeTotal
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb]
  simp only [haltTree, ScoreTransform.derivFactor, nw, one_mul]
  exact Finset.prod_eq_one fun x _ => x.2.elim0
theorem nop (x : Unit → ℝ) : DerivationLaw.weightedTreeOp halt (fun T p => (nw T p).toReal) x = u1 := by
  funext R; unfold DerivationLaw.weightedTreeOp
  rw [Fintype.sum_eq_single (Classical.arbitrary (halt.Production R)) fun y hy => absurd (Subsingleton.elim _ _) hy]; simp [nw]
theorem nJ (x : Unit → ℝ) : TreeSystem.treeJacobian nw x = 0 := by ext R S; simp [TreeSystem.treeJacobian]
theorem nst (_ : ℕ) : (u1 : Unit → ℝ) - u1 = DerivationLaw.weightedTreeOp halt (fun T p => (nw T p).toReal) u1 - u1 + (TreeSystem.treeJacobian nw u1).mulVec (u1 - u1) := by rw [nop, nJ]; simp
theorem nrr (_ : ℕ) : (TreeSystem.treeJacobian nw u1).realRadius < 1 := by rw [nJ, E5.urad _ le_rfl]; exact one_pos
def sw' : ∀ T : Unit, bh.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (subRows T p)
def yy : ℕ → ℝ
  | 0 => 1
  | n+1 => yy n ^ 2 / (2 * (1 + yy n))
theorem yp (n : ℕ) : 0 < yy n := by induction n with
  | zero => exact one_pos
  | succ n ih => unfold yy; positivity
def xx (n : ℕ) : Unit → ℝ := fun _ => 1 - yy n
theorem sT (T : Unit) : TreeSystem.treeTotal sw' T = 1 := by
  have h : ∑' τ : bh.Derivation T, ENNReal.ofReal (τ.prob subRows) = 1 := by
    rw [tsum_ofReal_prob_eq_ofReal_extinctionVector subRows_proper T, subRows_extinction_one, ENNReal.ofReal_one]
  unfold TreeSystem.treeTotal
  exact (tsum_congr fun τ => (TreeSystem.ofReal_prob_eq_derivFactor subRows subRows_proper.1 τ).symm).trans h
theorem swr (T : Unit) (p : bh.Production T) : (sw' T p).toReal = subRows T p := ENNReal.toReal_ofReal (subRows_proper.1 T p)
theorem sop' (x : Unit → ℝ) (R : Unit) : DerivationLaw.weightedTreeOp bh (fun T p => (sw' T p).toReal) x R = 1/4 * x () ^ 2 + 3/4 := by
  simp only [swr]; unfold DerivationLaw.weightedTreeOp
  show ∑ p : Fin 2, subRows R p * ∏ S, x S ^ bh.mult R p S = _
  rw [Fin.sum_univ_two]; simp [subRows, boomRows]; norm_num
theorem sJ (x : Unit → ℝ) : TreeSystem.treeJacobian sw' x () () = x () / 2 := by
  unfold TreeSystem.treeJacobian; rw [Matrix.of_apply]
  show ∑ p : Fin 2, (sw' () p).toReal * (bh.mult () p () : ℝ) * _ = _
  simp only [swr]; rw [Fin.sum_univ_two]; simp [subRows, boomRows]; ring
theorem swn (n : ℕ) : xx (n+1) - xx n = DerivationLaw.weightedTreeOp bh (fun T p => (sw' T p).toReal) (xx n) - xx n + (TreeSystem.treeJacobian sw' (xx n)).mulVec (xx (n+1) - xx n) := by
  funext R
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]
  rw [sop', show TreeSystem.treeJacobian sw' (xx n) R default = _ from sJ (xx n)]
  have := yp n
  simp only [xx, yy]; field_simp; ring
theorem sx0 : (0 : Unit → ℝ) ≤ xx 0 := fun _ => by simp [xx, yy]
theorem sxZ : xx 0 ≤ fun S => (TreeSystem.treeTotal sw' S).toReal := fun S => by show xx 0 S ≤ (TreeSystem.treeTotal sw' S).toReal; rw [sT]; simp [xx, yy]
theorem sxs : xx 0 ≤ DerivationLaw.weightedTreeOp bh (fun T p => (sw' T p).toReal) (xx 0) := fun S => by rw [sop']; simp [xx, yy]; norm_num
theorem sxn (n : ℕ) : xx n ≠ fun S => (TreeSystem.treeTotal sw' S).toReal := fun h => by
  have := congrFun h (); rw [sT] at this; simp [xx] at this; exact (yp n).ne' this
theorem scn (R S : Unit) : Relation.ReflTransGen (fun R S => ∃ p, sw' R p ≠ 0 ∧ bh.mult R p S ≠ 0) R S := .refl
/- a rule below the wall of the grammar -/
abbrev L4 := E5.L4
def l4 : L4.ProdFun := E5.L4P.output
theorem l4p : L4.IsProperLaw l4 := E5.L4P.output_isProperLaw
theorem l4o : L4.IsPositiveLaw l4 := fun R p => E5.L4P.output_pos R p
theorem l4m (S : Fin 2) : L4.meanMatrix l4 1 S = 0 := by rw [Skeleton.meanMatrix_apply]; exact Finset.sum_eq_zero fun p _ => by rw [show L4.mult 1 p S = 0 from E5.L4z p S]; simp
theorem l4n : ∀ i j, 0 ≤ L4.meanMatrix l4 i j := fun i j => by rw [Skeleton.meanMatrix_apply]; exact Finset.sum_nonneg fun p _ => mul_nonneg (l4o _ p).le (Nat.cast_nonneg _)
theorem l4d : 0 < L4.meanMatrix l4 0 0 := by
  rw [Skeleton.meanMatrix_apply]
  refine Finset.sum_pos' (fun p _ => mul_nonneg (l4o _ p).le (Nat.cast_nonneg _)) ⟨(0 : Fin 2), Finset.mem_univ _, mul_pos (l4o _ _) ?_⟩
  rw [show L4.mult 0 (0 : Fin 2) 0 = 1 from E5.L4o 0]; exact_mod_cast one_pos
theorem l4r : 0 < (L4.meanMatrix l4).realRadius := by
  refine lt_of_lt_of_le l4d (Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (v := Pi.single 0 1) l4n (fun i => ?_) (fun h => ?_) l4d.le fun i => ?_)
  · by_cases h : i = 0 <;> simp [Pi.single_apply, h]
  · have := congrFun h 0; simp at this
  · rw [Matrix.mulVec_single_one]; by_cases h : i = 0
    · subst h; simp
    · simp [h]; exact l4n i 0
theorem l4R (T : Fin 2) (h : L4.Reach 1 T) : T = 1 := by
  induction h with
  | refl => rfl
  | step _ p _ h ih => subst ih; exact absurd (E5.L4z p _) h
theorem l4a (T : Fin 2) (h : L4.Reach 1 T) : (L4.meanMatrix l4).componentRadius (Condensation.component L4 T) < (L4.meanMatrix l4).realRadius := by
  obtain rfl := l4R T h
  refine lt_of_eq_of_lt ?_ l4r
  have : (L4.meanMatrix l4).blockOn ((Condensation.component L4 1 : Finset (Fin 2)) : Set (Fin 2)) = 0 := by
    ext i j
    simp only [Matrix.blockOn, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · have hi : i = 1 := by
        have h1 := h.1
        rcases (Condensation.mem_component_iff L4 1 i).1 (by simpa using h1) with h | h
        · exact h
        · exact l4R i (Skeleton.reach_iff_reflTransGen_refs.2 h.1.to_reflTransGen)
      rw [hi]; exact l4m j
    · rfl
  unfold Matrix.componentRadius; rw [this]; unfold Matrix.realRadius; rw [Matrix.spectralRadius_zero_map_ofReal]; simp
theorem l4q : ((L4.precondition 1).meanMatrix (L4.restrictProdFun 1 l4)).realRadius < (L4.meanMatrix l4).realRadius := by
  have : (L4.precondition 1).meanMatrix (L4.restrictProdFun 1 l4) = 0 := by
    ext R S; rw [Skeleton.meanMatrix_apply]; exact Finset.sum_eq_zero fun p _ => by
      obtain ⟨R, hR⟩ := R
      obtain rfl := l4R R ((Skeleton.mem_reachSet L4).1 hR)
      rw [show (L4.precondition 1).mult ⟨1, hR⟩ p S = 0 from E5.L4z (p : L4.Production 1) S.1]; simp
  rw [this]; refine lt_of_eq_of_lt ?_ l4r; unfold Matrix.realRadius; rw [Matrix.spectralRadius_zero_map_ofReal]; simp
theorem zcr (C : Finset Unit) : (0 : Matrix Unit Unit ℝ).componentRadius C = 0 := by
  unfold Matrix.componentRadius; rw [show (0 : Matrix Unit Unit ℝ).blockOn (C : Set Unit) = 0 from by ext i j; simp [Matrix.blockOn]]
  rw [E5.urad _ le_rfl]; rfl
theorem hcz : (halt.meanMatrix haltRows).componentRadius ((halt.meanMatrix haltRows).reachFinset ()) = 0 := by
  rw [E5.mm0]; exact zcr _
theorem hcz' : (halt.meanMatrix haltRows).componentRadius (halt.reachSet ()) = 0 := by
  rw [E5.mm0]; exact zcr _
theorem hdm : DerivationLaw.derivMass (halt.rowsLaw haltRows haltRows_proper) haltTree ≠ 0 := by rw [weight_rowsLaw, E5.htp]; simp
theorem nZ : (u1 : Unit → ℝ) ≤ fun S => (TreeSystem.treeTotal nw S).toReal := fun S => by show u1 S ≤ (TreeSystem.treeTotal nw S).toReal; rw [nT]; simp [u1]
theorem nZt (T : Unit) : TreeSystem.treeTotal nw T ≠ ⊤ := by rw [nT]; exact ENNReal.one_ne_top
theorem sZt (T : Unit) : TreeSystem.treeTotal sw' T ≠ ⊤ := by rw [sT]; exact ENNReal.one_ne_top
theorem sZ0 (T : Unit) : TreeSystem.treeTotal sw' T ≠ 0 := by rw [sT]; exact one_ne_zero
theorem nop' : (u1 : Unit → ℝ) ≤ DerivationLaw.weightedTreeOp halt (fun T p => (nw T p).toReal) u1 := (nop u1).ge
theorem se : (bh.meanMatrix superRows).mulVec u1 = (3/2:ℝ) • (u1 : Unit → ℝ) := by ext R; simp [Matrix.mulVec, dotProduct, superRows, boom_mean_apply, u1]; norm_num
theorem hh0 : halt.criticalHeight haltRows () ≠ 0 + 1 := by rw [haltRows_criticalHeight]; decide
theorem elh (S : Unit) (i : DecidablePred fun p => p ∉ tS.supportMask tM S) : @Finset.sum _ _ _ (@Finset.filter _ (fun p => p ∉ tS.supportMask tM S) i Finset.univ) (fun p => tT 0 S p / (tS.n S : ℝ)) ≤ el := by unfold el; exact le_of_eq (by congr!)
theorem tp0x : ∃ p : halt.Production (), p ∈ halt.supportMask (halt.liveTableWeight haltRows) () := by
  have := hlk; cases this with | step p hp _ => exact ⟨p, hp⟩
def tp0' : (halt.liveTableSkeleton haltRows () hlk).Production ⟨(), hks _⟩ := ⟨tp0x.choose, (Skeleton.mem_keptProductiveMask ..).2 ⟨tp0x.choose_spec, fun S _ => hlk⟩⟩

end
end HY.Store.F2
