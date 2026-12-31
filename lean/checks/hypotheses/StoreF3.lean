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
/- StoreF3.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.F3
noncomputable section
open E5 (u1 bh tS)
/- the critical law on the branching rule -/
theorem cpr (C : Set Unit) (h : bh.IsFinishingCriticalClass critRows C) : IsClassPerronPair (bh.meanMatrix critRows) C (onesOfSet C) (onesOfSet C) := critRows_pairs' C h
def kX := (existsUnique_recursion_finishingSystem critRows_proper cpr).exists
def kF : ℕ → Unit → ℝ := kX.choose
theorem kFt (k : ℕ) : IsTailVector (bh.finishingSystem critRows critRows_proper) k (kF k) := (isTailVector_finishingSystem_iff_recursion critRows_proper cpr kF).2 kX.choose_spec k
theorem kOt : IsTailVector (Skeleton.offspringSystem critRows critRows_proper.1) 0 (kF 0) := (isTailVector_finishingSystem_iff_of_eq_one critRows_proper critRows_extinction 0 _).1 (kFt 0)
theorem snn : ∀ i j, 0 ≤ bh.meanMatrix subRows i j := fun _ _ => by rw [subRows, boom_mean_apply]; norm_num
theorem srad : (bh.meanMatrix subRows).realRadius = 1/2 := by rw [subRows, boom_radius (by norm_num)]; norm_num
theorem sr0 : 0 < (bh.meanMatrix subRows).realRadius := by rw [srad]; norm_num
theorem scl : (bh.meanMatrix subRows).IsClass Set.univ := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨1, one_pos, by rw [pow_one, subRows, boom_mean_apply]; norm_num⟩, fun _ _ _ => trivial⟩
theorem sl : Matrix.vecMul u1 (bh.meanMatrix subRows) = (bh.meanMatrix subRows).realRadius • u1 := A1.unit_eig _ (snn _ _)
theorem sr : (bh.meanMatrix subRows).mulVec u1 = (bh.meanMatrix subRows).realRadius • u1 := A1.unit_eigr _ (snn _ _)
theorem d1 : (u1 : Unit → ℝ) ⬝ᵥ u1 = 1 := by simp [dotProduct]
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
open Classical in
def el : ℝ := ∑ p with p ∉ tS.supportMask tM (), tT 0 () p / (tS.n () : ℝ)
theorem elh (S : Unit) (i : DecidablePred fun p => p ∉ tS.supportMask tM S) : @Finset.sum _ _ _ (@Finset.filter _ (fun p => p ∉ tS.supportMask tM S) i Finset.univ) (fun p => tT 0 S p / (tS.n S : ℝ)) ≤ el := by unfold el; exact le_of_eq (by congr!)
theorem hh0 : halt.criticalHeight haltRows () ≠ 0 + 1 := by rw [haltRows_criticalHeight]; decide
theorem hr1 : (halt.meanMatrix haltRows).realRadius < 1 := by rw [E5.mm0, E5.urad _ le_rfl]; exact one_pos
def sw' : ∀ T : Unit, bh.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (subRows T p)
theorem sT (T : Unit) : TreeSystem.treeTotal sw' T = 1 := by
  have h : ∑' τ : bh.Derivation T, ENNReal.ofReal (τ.prob subRows) = 1 := by
    rw [tsum_ofReal_prob_eq_ofReal_extinctionVector subRows_proper T, subRows_extinction_one, ENNReal.ofReal_one]
  unfold TreeSystem.treeTotal
  exact (tsum_congr fun τ => (TreeSystem.ofReal_prob_eq_derivFactor subRows subRows_proper.1 τ).symm).trans h
theorem scn (R S : Unit) : Relation.ReflTransGen (fun R S => ∃ p, sw' R p ≠ 0 ∧ bh.mult R p S ≠ 0) R S := .refl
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
theorem zcr (C : Finset Unit) : (0 : Matrix Unit Unit ℝ).componentRadius C = 0 := by
  unfold Matrix.componentRadius; rw [show (0 : Matrix Unit Unit ℝ).blockOn (C : Set Unit) = 0 from by ext i j; simp [Matrix.blockOn]]
  rw [E5.urad _ le_rfl]; rfl
theorem hcz : (halt.meanMatrix haltRows).componentRadius ((halt.meanMatrix haltRows).reachFinset ()) = 0 := by
  rw [E5.mm0]; exact zcr _
theorem hcz' : (halt.meanMatrix haltRows).componentRadius (halt.reachSet ()) = 0 := by
  rw [E5.mm0]; exact zcr _
theorem hdm : DerivationLaw.derivMass (halt.rowsLaw haltRows haltRows_proper) haltTree ≠ 0 := by rw [weight_rowsLaw, E5.htp]; simp
theorem hw (x : ℝ) (Q : halt.ProdFun) : ENNReal.ofReal x < halt.sizeWall Q () := by rw [E5.hsw]; exact ENNReal.ofReal_lt_top
theorem htt : NamedLaw.treeTotal haltRows () ≠ 0 := by
  unfold NamedLaw.treeTotal TreeSystem.treeTotal
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb]
  simp only [haltTree, ScoreTransform.derivFactor, E5.hr1, ENNReal.ofReal_one, one_mul]
  rw [Finset.prod_eq_one fun x _ => x.2.elim0]; exact one_ne_zero
theorem h1p (Q : halt.ProdFun) (hQ : halt.IsProperLaw Q) (R : Unit) (p : halt.Production R) : Q R p = 1 := by
  have h := hQ.2 R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim b p) hb] at h; exact h
theorem hlk : halt.IsMaskProductive (halt.supportMask (halt.liveTableWeight haltRows)) () := isMaskProductive_liveTable haltRows_proper.1 htt
abbrev W := E5.bW
theorem bct : (Condensation.cutGraph bh).Productive := fun R => .step E5.b1 fun S h => by
  exfalso; apply h; simp [Condensation.cutGraph]
def bcp : bh.CutPricing := pricedOne (Condensation.cutGraph bh) bct
theorem hm0 (Q : halt.ProdFun) : halt.IsSubcriticalLaw Q := by
  refine (Matrix.realRadius_lt_one_iff _).1 ?_; rw [E5.mm0, E5.urad _ le_rfl]; exact one_pos
theorem hex (R : Unit) : halt.extinctionVector haltRows R = 1 := by
  have h := haltRows_mass R
  rw [extinctionVector_eq_toReal_mass haltRows_proper, h]; rfl
theorem hdr' : halt.extinctionDualRows haltRows = haltRows := by
  funext R p; unfold Skeleton.extinctionDualRows
  rw [hex, Finset.prod_eq_one fun S _ => by rw [hex, one_pow]]; simp
theorem hdp : halt.IsProperLaw (halt.extinctionDualRows haltRows) := by rw [hdr']; exact haltRows_proper
theorem hch : halt.chart (fun _ _ => 1) (fun _ _ => 1) = halt.extinctionDualRows haltRows := by
  funext R p; rw [h1p _ hdp]
  exact h1p _ (priced halt (E5.hP _) (fun _ _ => one_pos) (share_one _)).output_isProperLaw R p
theorem hcht : Skeleton.Derivation.chargedHeight (fun _ _ => 1) haltTree = 1 := by
  haveI : IsEmpty (Σ S : Unit, Fin (halt.mult () (Classical.arbitrary (halt.Production ())) S)) := ⟨fun c => c.2.elim0⟩
  show (1:ℝ) + ⨆ c : Σ S : Unit, Fin 0, _ = 1
  haveI : IsEmpty (Σ S : Unit, Fin 0) := ⟨fun c => c.2.elim0⟩
  rw [Real.iSup_of_isEmpty, add_zero]
theorem hcd : Skeleton.Derivation.HasChargeDepth (fun _ _ => 1) 0 haltTree := by
  simp [haltTree, Skeleton.Derivation.HasChargeDepth]
theorem hy1 : (fun _ => 1 : Unit → ℝ) = halt.chargePerNode (fun _ _ => 1) haltRows + (halt.meanMatrix haltRows).mulVec (fun _ => 1) := by
  rw [E5.mm0]; funext R; simp only [Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero, Skeleton.chargePerNode, mul_one]
  exact (haltRows_proper.2 R).symm
theorem hsw' (R : Unit) : NamedLaw.sizeTotal haltRows R ≠ ⊤ := by
  unfold NamedLaw.sizeTotal
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb, E5.htp]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
theorem hdpt : 0 < halt.depth () := Nat.pos_of_ne_zero fun h => by
  have := ((Skeleton.prodStage_depth_witness halt).2.1 () (E5.hP _ ())).1
  rw [h] at this; exact this
theorem hred : halt.IsMaskRefused (fun _ => ∅) () := ⟨(), .refl, fun h => by cases h with | step p hp _ => exact absurd hp (Finset.notMem_empty _)⟩
theorem hph (R : Unit) : halt.productionCountKeptPhi (fun _ _ => 1) (fun _ _ => 1) (fun _ => ∅) (fun _ => 0) R = 0 := by simp [Skeleton.productionCountKeptPhi]
theorem hrung : halt.rungOp (fun _ _ => 1) halt.equalShares (-1) u1 = u1 := by
  funext R; unfold Skeleton.rungOp Skeleton.meanShapeOp
  rw [Fintype.sum_eq_single (Classical.arbitrary (halt.Production R)) fun y hy => absurd (Subsingleton.elim _ _) hy, Fintype.sum_eq_single (Classical.arbitrary (halt.Production R)) fun y hy => absurd (Subsingleton.elim _ _) hy]
  simp [Skeleton.prodCharge, Skeleton.equalShares, Skeleton.unitCharge]
theorem hscs (a : ℝ) : halt.shareChangeSum (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => a) () = a - 1 := by
  unfold Skeleton.shareChangeSum
  rw [Fintype.sum_eq_single (Classical.arbitrary (halt.Production ())) fun y hy => absurd (Subsingleton.elim _ _) hy]; simp [Skeleton.prodChargeFun, Skeleton.prodCharge]
theorem nz0 {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) : (0 : Matrix n n ℝ).neumannSolve d = d := by
  funext i; unfold Matrix.neumannSolve
  rw [tsum_eq_single 0 fun k hk => by rw [zero_pow hk, Matrix.zero_mulVec]; rfl]; simp
theorem hro (s : ℝ) (hs : ((halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows)).realRadius < s) (p : halt.Production ()) : (halt.precondition ()).shareScaleReadOff (halt.restrictProdFun () fun _ _ => 1) s (halt.restrictProdFun () haltRows) (halt.reachStart ()) p = Polynomial.aeval s (1 : Polynomial ℝ) / Polynomial.aeval s (1 : Polynomial ℝ) := by
  have h0 : (halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows) = 0 := by
    ext R S; rw [Skeleton.meanMatrix_apply]; exact Finset.sum_eq_zero fun p _ => by
      rw [show (halt.precondition ()).mult R p S = 0 from rfl]; simp
  rw [h0] at hs
  have hs0 : 0 < s := lt_of_eq_of_lt (by unfold Matrix.realRadius; rw [Matrix.spectralRadius_zero_map_ofReal]; simp) hs
  have hq : (halt.restrictProdFun () haltRows) (halt.reachStart ()) p = 1 := h1p _ haltRows_proper _ p
  have hd : (halt.precondition ()).chargePerNode (halt.restrictProdFun () fun _ _ => 1) (halt.restrictProdFun () haltRows) (halt.reachStart ()) = 1 := by
    have := haltRows_proper.2 ()
    unfold Skeleton.chargePerNode
    refine (Finset.sum_congr rfl fun q _ => mul_one _).trans this
  have hn : (halt.precondition ()).n (halt.reachStart ()) = 1 := Fintype.card_eq_one_iff.2 ⟨p, fun q => Subsingleton.elim (α := halt.Production ()) q p⟩
  unfold Skeleton.shareScaleReadOff Skeleton.prodChargeAtDiscounted Skeleton.discountedExpectedCharge
  rw [h0, smul_zero, nz0, hq, hn]
  simp only [Pi.smul_apply, hd, smul_eq_mul, mul_one, map_one, Nat.cast_one, one_mul]
  rw [mul_inv_cancel₀ hs0.ne']
  have : (halt.precondition ()).prodChargeFun (halt.restrictProdFun () fun _ _ => 1) (s⁻¹ • (halt.precondition ()).chargePerNode (halt.restrictProdFun () fun _ _ => 1) (halt.restrictProdFun () haltRows)) (halt.reachStart ()) p = 1 := by
    unfold Skeleton.prodChargeFun Skeleton.prodCharge
    rw [Finset.sum_eq_zero fun S _ => by rw [show (halt.precondition ()).mult (halt.reachStart ()) p S = 0 from rfl]; simp]
    exact add_zero _
  rw [this]
/- one branching rule -/
theorem bcm : Condensation.component bh () = Finset.univ := boom_component ()
theorem bcR : (bh.meanMatrix critRows).componentRadius Finset.univ = (bh.meanMatrix critRows).realRadius := E5.cCm
theorem brb : bh.radiusBracket critRows (Condensation.component bh ()) = 1 := by rw [bcm]; unfold Skeleton.radiusBracket; rw [if_pos (by convert bcR)]
theorem plr : bh.IsLeftPerronVectorOn critRows Finset.univ fun _ => 1 := ⟨fun _ _ => one_pos, fun R hR => by
  have h := B8.perr.2 R hR; cases R; simpa using h⟩
theorem bbc : ∃ R, bh.Reach () R ∧ Condensation.IsBranchingComponent bh R := ⟨(), .refl, (), Condensation.mem_component_self _ _, (0 : Fin 2), by
  unfold Condensation.stayMult; rw [bcm]; simp [branchOrHalt]⟩
theorem bcrad : 0 < (bh.meanMatrix (bh.chart (fun _ _ => 1) (fun _ _ => 1))).realRadius := by
  have hp := (priced bh branchOrHalt_productive (charge_one _) (share_one _)).output_pos
  have h : 0 < bh.meanMatrix (bh.chart (fun _ _ => 1) (fun _ _ => 1)) () () := by
    rw [Skeleton.meanMatrix_apply]
    exact Finset.sum_pos' (fun p _ => mul_nonneg (hp () p).le (Nat.cast_nonneg _)) ⟨(0 : Fin 2), Finset.mem_univ _, mul_pos (hp () _) (by simp [branchOrHalt])⟩
  rw [E5.urad _ h.le]; exact h
theorem bcl : bh.chart (fun _ _ => 1) (fun R p => (bh.n R : ℝ) * critRows R p * bh.prodChargeFun (fun _ _ => 1) (fun _ => 1) R p / 1) = critRows :=
  (((Skeleton.lawFamily_bij bh branchOrHalt_productive (fun _ _ => 1) fun _ _ => one_pos) _ fun R p => div_pos (mul_pos (mul_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (bh.Production R))) (critRows_positive R p)) (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) zero_le_one))) one_pos).2 critRows (fun _ => 1) critRows_proper critRows_positive (fun _ => one_pos) rfl).1.symm
theorem bper : ((bh.meanMatrix critRows).submatrix (Subtype.val : {x // x ∈ (Set.univ : Set Unit)} → Unit) Subtype.val).IsPeriod ⟨(), trivial⟩ 1 := by
  refine ⟨one_pos, fun _ _ => one_dvd _, fun d _ hd => hd 1 ?_⟩
  rw [pow_one, Matrix.submatrix_apply, critRows, boom_mean_apply]; norm_num
theorem bnsub (h) : ¬ (bh.restrictToKept (bh.supportMask critRows) () h).IsSubcriticalLaw (bh.keptConditionedRows critRows (bh.supportMask critRows) () h) := fun hs => by
  have hk : ∀ R, bh.IsMaskProductive (bh.supportMask critRows) R := fun _ => h
  have hq : ∀ R : Unit, (bh.keptProb critRows (bh.supportMask critRows) R).toReal = 1 := fun R => (Skeleton.toReal_keptProb_supportMask critRows_proper R).trans (critRows_extinction R)
  have hn : ∀ R p, 0 ≤ bh.keptConditionedRows critRows (bh.supportMask critRows) () h R p := fun R p =>
    div_nonneg (mul_nonneg (critRows_proper.1 _ _) (Finset.prod_nonneg fun _ _ => pow_nonneg ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg
  have hM : ∀ R S, 1 ≤ (bh.restrictToKept (bh.supportMask critRows) () h).meanMatrix (bh.keptConditionedRows critRows (bh.supportMask critRows) () h) R S := fun R S => by
    rw [Skeleton.meanMatrix_apply]
    let p0 : (bh.restrictToKept (bh.supportMask critRows) () h).Production R := ⟨(0 : Fin 2), (Skeleton.mem_keptProductiveMask ..).2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, critRows_positive _ _⟩, fun S _ => hk S⟩⟩
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun p _ => mul_nonneg (hn R p) (Nat.cast_nonneg _)) (Finset.mem_univ p0))
    have h1 : bh.keptConditionedRows critRows (bh.supportMask critRows) () h R p0 = 1/2 := by
      unfold Skeleton.keptConditionedRows; rw [hq, Finset.prod_eq_one fun S _ => by rw [hq, one_pow]]
      show critRows R.1 (0 : Fin 2) * 1 / 1 = 1/2
      simp [critRows, boomRows]
    rw [h1, show (bh.restrictToKept (bh.supportMask critRows) () h).mult R p0 S = 2 by show bh.mult R.1 (0 : Fin 2) S.1 = 2; simp [branchOrHalt]]; norm_num
  have h1 := (Matrix.realRadius_lt_one_iff _).2 hs
  have x : {R : Unit // R ∈ bh.keptReachSet (bh.supportMask critRows) () h} := ⟨(), (Skeleton.mem_keptReachSet _ _ h).2 .refl⟩
  refine absurd h1 (not_lt.2 (Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (v := fun _ => 1) (fun R S => zero_le_one.trans (hM R S)) (fun _ => zero_le_one) (fun e => one_ne_zero (congrFun e x)) zero_le_one fun R => ?_))
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact (hM R R).trans (Finset.single_le_sum (f := fun S => (bh.restrictToKept (bh.supportMask critRows) () h).meanMatrix (bh.keptConditionedRows critRows (bh.supportMask critRows) () h) R S) (fun S _ => zero_le_one.trans (hM R S)) (Finset.mem_univ R))
theorem bodd (n) (h : n ∈ bh.sizeSupport critRows ()) : n % 2 = 1 := by
  obtain ⟨τ, h, -⟩ := Skeleton.exists_prob_pos_of_strataSum_ne_zero critRows_proper.1 (ne_of_gt h)
  rw [← h]; exact Nat.odd_iff.1 (PricedGrammars.LargestDerivationWitness.odd_nodeCount_branchOrHalt τ)
theorem bno (d r : ℕ) (h : sizePeriod (bh.sizeSupport critRows ()) = d) : ¬ r + 1 ≡ r [MOD d] := fun he => by
  have h2 := two_dvd_sizePeriod bodd
  rw [h] at h2
  have := h2.trans ((Nat.modEq_iff_dvd' (Nat.le_succ r)).1 he.symm)
  simp at this
/- one rule with zero, one or two children, each at one third -/
def mo : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := p.val
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def mq : mo.ProdFun := fun _ _ => 1/3
theorem mqp : mo.IsProperLaw mq := ⟨fun _ _ => by unfold mq; norm_num, fun R => by show ∑ p : Fin 3, (1/3:ℝ) = 1; simp⟩
theorem mM (R S : Unit) : mo.meanMatrix mq R S = 1 := by
  rw [Skeleton.meanMatrix_apply]; show ∑ p : Fin 3, (1/3:ℝ) * ((p.val : ℕ) : ℝ) = 1
  rw [Fin.sum_univ_three]; norm_num
theorem mirr : (mo.meanMatrix mq).IsIrreducible := Matrix.IsPrimitive.isIrreducible ⟨fun i j => by rw [mM]; exact zero_le_one, 1, one_pos, fun i j => by rw [pow_one, mM]; exact one_pos⟩
theorem mrad : (mo.meanMatrix mq).realRadius = 1 := by rw [E5.urad _ (by rw [mM]; exact zero_le_one), mM]
theorem ml : Matrix.vecMul (fun _ => (1:ℝ)) (mo.meanMatrix mq) = fun _ => 1 := by funext S; simp [Matrix.vecMul, dotProduct, mM]
theorem mr : (mo.meanMatrix mq).mulVec (fun _ => (1:ℝ)) = fun _ => 1 := by funext S; simp [Matrix.mulVec, dotProduct, mM]
theorem mbr : ∃ R p, 0 < mq R p ∧ 2 ≤ ∑ S, mo.mult R p S := ⟨(), (2 : Fin 3), by unfold mq; norm_num, by simp [mo]⟩
theorem mex (R : Unit) : mo.extinctionVector mq R = 1 := by
  have h := extinctionVector_eq_sum mqp ()
  have h2 : mo.extinctionVector mq () = 1/3 + 1/3 * mo.extinctionVector mq () + 1/3 * mo.extinctionVector mq () ^ 2 := by
    refine h.trans ?_
    show ∑ p : Fin 3, (1/3:ℝ) * ∏ S : Unit, mo.extinctionVector mq S ^ p.val = _
    rw [Fin.sum_univ_three]; simp
  have : (mo.extinctionVector mq () - 1)^2 = 0 := by nlinarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  cases R; linarith
theorem mci (C : Set Unit) : IsCriticalClass (mo.meanMatrix mq) C ↔ C = Set.univ :=
  isCriticalClass_iff_of_isIrreducible mqp mirr (u := fun _ => 1) (fun _ => one_pos) ml mbr C
theorem mfc : mo.IsFinishingCriticalClass mq Set.univ := ⟨(mci _).2 rfl, fun R _ => mex R⟩
theorem mch : classHeight (mo.meanMatrix mq) Set.univ = 1 := classHeight_univ_of_isIrreducible mqp mirr (u := fun _ => 1) (fun _ => one_pos) ml mbr
theorem mrh (R : Unit) : ruleHeight (mo.meanMatrix mq) R = 1 := by
  classical
  refine le_antisymm (Finset.sup_le fun C hC => ?_) ?_
  · rw [(mci C).1 (Finset.mem_filter.1 hC).2.1, mch]
  · rw [← mch]
    exact Finset.le_sup (f := classHeight (mo.meanMatrix mq)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (mci _).2 rfl, Or.inl trivial⟩)
theorem mcr (R : Unit) : mo.criticalHeight mq R = 1 := by rw [criticalHeight_eq_ruleHeight mqp mex, mrh]
theorem m1 (R : Unit) : 1 ∈ mo.sizeSupport mq R := by
  have h := Skeleton.one_add_sum_mult_mul_mem_sizeSupport (G := mo) (Q := mq) (R := R) (p := (0 : Fin 3)) (by unfold mq; norm_num) (n := fun _ => 1) fun S hS => absurd hS (lt_irrefl 0)
  simpa [mo] using h
theorem m2 (R : Unit) : 1 + 1 ∈ mo.sizeSupport mq R := by
  have h := Skeleton.one_add_sum_mult_mul_mem_sizeSupport (G := mo) (Q := mq) (R := R) (p := (1 : Fin 3)) (by unfold mq; norm_num) (n := fun _ => 1) fun S hS => m1 S
  simpa [mo] using h
theorem mper (R : Unit) : sizePeriod (mo.sizeSupport mq R) = 1 := Nat.dvd_one.1 (sizePeriod_dvd_of_mem_of_add_mem (m1 R) (m2 R))
theorem mD : mo.IsSizePeriodMultiple mq 1 := fun C _ R _ => (mper R).dvd
/- the same rule beside a halting rule -/
def mg : Skeleton Bool where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = true ∧ S = true then p.val else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def gq : mg.ProdFun := fun _ _ => 1/3
theorem gqp : mg.IsProperLaw gq := ⟨fun _ _ => by unfold gq; norm_num, fun R => by show ∑ p : Fin 3, (1/3:ℝ) = 1; simp⟩
theorem gM : mg.meanMatrix gq = Matrix.diagonal fun b : Bool => if b then (1:ℝ) else 0 := by
  ext R S; rw [Skeleton.meanMatrix_apply]
  show ∑ p : Fin 3, (1/3:ℝ) * ((if R = true ∧ S = true then p.val else 0 : ℕ) : ℝ) = _
  rw [Fin.sum_univ_three]; cases R <;> cases S <;> norm_num [Matrix.diagonal]
theorem gn (i j) : 0 ≤ mg.meanMatrix gq i j := by rw [gM]; cases i <;> cases j <;> simp [Matrix.diagonal]
theorem gre (R S : Bool) (h : (mg.meanMatrix gq).Reachable R S) : R = true ∧ S = true := by
  obtain ⟨k, hk, h⟩ := h
  rw [gM, Matrix.diagonal_pow] at h
  cases R <;> cases S <;> simp [Matrix.diagonal, hk.ne'] at h ⊢
theorem gtt : (mg.meanMatrix gq).Reachable true true := Matrix.reachable_of_apply_pos (by rw [gM]; simp)
theorem gC : IsCriticalClass (mg.meanMatrix gq) {true} := by
  refine ⟨⟨Set.singleton_nonempty _, ?_, fun T h1 _ => ?_⟩, ?_⟩
  · rintro i rfl j rfl; exact gtt
  · obtain ⟨c, -, h⟩ := h1; exact (gre _ _ h).1
  · rw [Matrix.spectralRadius_blockOn_singleton gn]; rw [gM]; simp
theorem gCu (C) (h : IsCriticalClass (mg.meanMatrix gq) C) : C = {true} := by
  obtain ⟨R, hR⟩ := h.1.nonempty
  have := (gre _ _ (h.1.connected R hR R hR)).1; subst this
  exact IsClass.eq_of_mem h.1 gC.1 hR rfl
def gv : Bool → ℝ := fun b => if b then 1 else 0
theorem gpp : IsClassPerronPair (mg.meanMatrix gq) {true} gv gv := by
  have hb : (mg.meanMatrix gq).blockOn ({true} : Set Bool) = Matrix.diagonal fun b : Bool => if b then (1:ℝ) else 0 := by
    rw [gM]; ext i j; cases i <;> cases j <;> simp [Matrix.blockOn, Matrix.diagonal]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain rfl := hi; simp [gv]
  · cases i
    · simp [gv]
    · exact absurd rfl hi
  · rw [hb]; funext b; rw [Matrix.vecMul_diagonal]; cases b <;> simp [gv]
  · rw [hb]; funext b; rw [Matrix.mulVec_diagonal]; cases b <;> simp [gv]
  · simp [gv, dotProduct]
theorem gel : IsEntranceLeft (Skeleton.offspringSystem gq gqp.1) {true} gv gv := by
  refine ⟨fun b => by cases b <;> simp [gv], ?_, fun _ _ => rfl, fun R hR => ?_⟩
  · rw [Skeleton.meanMatrix_offspringSystem, gM]; funext b; rw [Matrix.vecMul_diagonal]; cases b <;> simp [gv]
  · cases R
    · rfl
    · refine absurd ?_ (hR true rfl); rw [Skeleton.meanMatrix_offspringSystem]; exact gtt
theorem ger : IsEntranceRight (Skeleton.offspringSystem gq gqp.1) {true} gv gv := by
  refine ⟨fun b => by cases b <;> simp [gv], ?_, fun _ _ => rfl, fun R hR => ?_⟩
  · rw [Skeleton.meanMatrix_offspringSystem, gM]; funext b; rw [Matrix.mulVec_diagonal]; cases b <;> simp [gv]
  · cases R
    · rfl
    · refine absurd ?_ (hR true rfl); rw [Skeleton.meanMatrix_offspringSystem]; exact gtt
theorem grad : spectralRadius ℂ ((mg.meanMatrix gq).map Complex.ofReal) = 1 := by
  refine (Matrix.spectralRadius_eq_one_iff_realRadius _).2 (le_antisymm ?_ ?_)
  · refine Matrix.realRadius_le_of_mulVec_le (v := fun _ => 1) gn (fun _ => one_pos) zero_le_one fun R => ?_
    rw [gM, Matrix.mulVec_diagonal]; cases R <;> simp
  · refine Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (v := gv) gn (fun b => by cases b <;> simp [gv]) (fun h => ?_) zero_le_one fun R => ?_
    · have := congrFun h true; simp [gv] at this
    · rw [gM, Matrix.mulVec_diagonal]; cases R <;> simp [gv]
theorem gbr : ∃ R ∈ ({true} : Set Bool), ∃ p, 0 < gq R p ∧ 2 ≤ ∑ S, if S ∈ ({true} : Set Bool) then mg.mult R p S else 0 :=
  ⟨true, rfl, (2 : Fin 3), by unfold gq; norm_num, by simp [mg]⟩
theorem g1 : 1 ∈ mg.sizeSupport gq true := by
  have h := Skeleton.one_add_sum_mult_mul_mem_sizeSupport (G := mg) (Q := gq) (R := true) (p := (0 : Fin 3)) (by unfold gq; norm_num) (n := fun _ => 1) fun S hS => absurd hS (by simp [mg])
  simpa [mg] using h
theorem g2 : 1 + 1 ∈ mg.sizeSupport gq true := by
  have h := Skeleton.one_add_sum_mult_mul_mem_sizeSupport (G := mg) (Q := gq) (R := true) (p := (1 : Fin 3)) (by unfold gq; norm_num) (n := fun _ => 1) fun S hS => by
    cases S
    · simp [mg] at hS
    · exact g1
  simpa [mg] using h
theorem gap : ∃ R ∈ ({true} : Set Bool), ∃ n ∈ mg.sizeSupport gq R, n + 1 ∈ mg.sizeSupport gq R := ⟨true, rfl, 1, g1, g2⟩
theorem gnr : ∀ c ∈ ({true} : Set Bool), ¬ (mg.meanMatrix gq).Reachable false c := fun c _ h => absurd (gre _ _ h).1 (by decide)
/- a start rule with three productions, two of them referencing a halting rule -/
def tg : Skeleton Bool where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = true ∧ S = false ∧ p ≠ 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem tf (p : Fin 3) (S : Bool) : tg.mult false p S = 0 := by simp [tg]
theorem tpf : tg.IsProductive false := .step (0 : Fin 3) fun S h => absurd (tf _ S) h
theorem tpr' : tg.Productive := fun R => .step (0 : Fin 3) fun S h => absurd (show tg.mult R (0 : Fin 3) S = 0 by simp [tg]) h
theorem trr : tg.Reach true false := .step .refl (1 : Fin 3) trivial (by simp [tg])
theorem tfr (T : Bool) (h : tg.Reach false T) : T = false := by
  induction h with
  | refl => rfl
  | step _ p _ h ih => subst ih; exact absurd (tf p _) h
theorem tnr : ¬ tg.Reach false true := fun h => absurd (tfr _ h) (by decide)
theorem tad : tg.IsAdmissibleGrammar true fun _ _ => 1 := ⟨fun R => by cases R; exacts [trr, .refl], tpr', fun _ _ _ => one_pos⟩
def tx : Bool → ℝ := fun b => if b then 3/2 else 1
theorem tpc (R : Bool) (p : Fin 3) : tg.prodCharge (fun _ _ => 1) tx (R := R) p = if R = true ∧ p ≠ 0 then 2 else 1 := by
  unfold Skeleton.prodCharge
  rw [Fintype.sum_bool]
  by_cases h : R = true ∧ p ≠ 0
  · rw [if_pos h]; simp [tg, tx, h.1, h.2]; norm_num
  · rw [if_neg h]; simp only [tg, tx]; simp; intro a; by_contra b; exact h ⟨a, b⟩
theorem tlf : tg.chargedLfp (fun _ _ => 1) (fun _ _ => 1) = tx := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos) (fun _ _ => one_pos) ⟨fun b => by cases b <;> simp [tx]; norm_num, fun R => ?_⟩
  show ((tg.n R : ℕ) : ℝ) / ∑ p : Fin 3, 1 * (tg.prodCharge (fun _ _ => 1) tx (R := R) p)⁻¹ = tx R
  simp only [tpc]
  rw [show tg.n R = 3 from rfl, Fin.sum_univ_three]; cases R <;> simp [tx] <;> norm_num
theorem tpg (p : Fin 3) : tg.prodChargeFun (fun _ _ => 1) (tg.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) true p = if p ≠ 0 then 2 else 1 := by
  rw [tlf]; refine (tpc true p).trans ?_; simp
def tmv (p q : Fin 3) : tg.ProdFun := fun T (r : Fin 3) => if T = true then (if r = p then 1 + 1/2 else if r = q then 1 - 1/2 else 1) else 1
theorem tm1 (p q : Fin 3) : tmv p q true p = 1 + 1/2 := by simp [tmv]
theorem tm2 (p q : Fin 3) (h : p ≠ q) : tmv p q true q = 1 - 1/2 := by simp [tmv, h.symm]
theorem tm3 (p q : Fin 3) : ∀ (T : Bool) (r : tg.Production T), (⟨T, r⟩ : (T : Bool) × tg.Production T) ≠ ⟨true, p⟩ → (⟨T, r⟩ : (T : Bool) × tg.Production T) ≠ ⟨true, q⟩ → tmv p q T r = 1 := fun T r h1 h2 => by
  cases T
  · rfl
  · unfold tmv; rw [if_pos rfl, if_neg fun h => h1 (by rw [h]), if_neg fun h => h2 (by rw [h])]
theorem tlt : tg.prodChargeFun (fun _ _ => 1) (tg.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) true (0 : Fin 3) < tg.prodChargeFun (fun _ _ => 1) (tg.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) true (1 : Fin 3) := by
  rw [tpg, tpg]; norm_num
theorem teq : tg.prodChargeFun (fun _ _ => 1) (tg.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) true (1 : Fin 3) = tg.prodChargeFun (fun _ _ => 1) (tg.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) true (2 : Fin 3) := by
  rw [tpg, tpg, if_pos (by decide), if_pos (by decide)]
def tch : tg.ProdFun := fun T (r : Fin 3) => if T = true ∧ r = 0 then 1/2 else 1
theorem tco : ∀ (T : Bool) (q : tg.Production T), (⟨T, q⟩ : (T : Bool) × tg.Production T) ≠ ⟨true, (0 : Fin 3)⟩ → tch T q = 1 := fun T q h => by
  unfold tch; rw [if_neg]; rintro ⟨rfl, h2⟩; exact h (by rw [h2])
theorem tc0 : tch true (0 : Fin 3) = 1/2 := by simp [tch]
theorem lpnA (R : Unit) : ¬ (B8.rs.maskSub lpp.support).IsProductive R := fun h => by
  induction h with
  | step p _ ih =>
    obtain ⟨p, hp⟩ := p
    match p, hp, ih with
    | true, _, ih => exact ih () (by show B8.rs.mult () true () ≠ 0; simp)
    | false, hp, _ => exact absurd ((Finset.mem_filter.1 hp).2) (by simp [lpr])
theorem lpnR : ∃ R, (B8.rs.maskSub lpp.support).Reach () R ∧ ¬ (B8.rs.maskSub lpp.support).IsProductive R := ⟨(), .refl, lpnA ()⟩
/- one rule that only calls itself -/
def nl : Skeleton Unit where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem nlp (R : Unit) : ¬ nl.IsProductive R := fun h => by
  induction h with
  | step p _ ih => exact ih () one_ne_zero
theorem nls (R : Unit) : ∑ p : nl.Production R, (1:ℝ) ≤ (nl.n R : ℝ) := (share_one nl).2 R |>.le
theorem fu' : Skeleton.IsFair (V := Unit) fun _ => Finset.univ := fun R t => ⟨t, le_rfl, Finset.mem_univ _⟩
theorem cnt (U : Set bh.ProdFun) (_ : IsOpen U) (h : ∃ Q ∈ U, bh.IsProperLaw Q ∧ bh.IsPositiveLaw Q) : 0 < (Measure.count : Measure bh.ProdFun) (U ∩ {Q | bh.IsProperLaw Q ∧ bh.IsPositiveLaw Q}) := by
  obtain ⟨Q, h1, h2⟩ := h
  refine lt_of_lt_of_le one_pos (le_trans ?_ (Measure.le_count_apply))
  exact le_trans (le_of_eq rfl) (ENNReal.le_tsum (f := fun _ : ↥(U ∩ {Q | bh.IsProperLaw Q ∧ bh.IsPositiveLaw Q}) => (1:ℝ≥0∞)) ⟨Q, h1, h2⟩)
theorem scp (R : Unit) (p : halt.Production R) (x : Unit) : 0 < halt.stepCharge R p := by unfold Skeleton.stepCharge; exact add_pos_of_pos_of_nonneg one_pos (halt.cost_nonneg _ _)
theorem sfx : halt.IsNonnegFixedPoint ((stepAll.family Unit).charge halt) (fun _ _ => 1) (halt.chargedLfp ((stepAll.family Unit).charge halt) fun _ _ => 1) :=
  (priced halt (E5.hP _) (γ := (stepAll.family Unit).charge halt) (fun R p => by rw [stepAll_charge]; exact scp R p ()) (share_one _)).isFixedPoint
theorem hx0 : 0 < halt.extinctionVector haltRows () := by rw [hex]; exact one_pos
theorem hkr (h : halt.IsMaskProductive (halt.supportMask haltRows) ()) : (() : Unit) ∈ halt.keptReachSet (halt.supportMask haltRows) () h := (Skeleton.mem_keptReachSet _ _ h).2 .refl
theorem hlfp : 0 < 1 := one_pos
theorem lfp : halt.IsUnnormalizedShares fun R p => (halt.n R : ℝ) * haltRows R p * halt.prodChargeFun (fun _ _ => 1) (fun _ => 1) R p / 1 := fun R p =>
  div_pos (mul_pos (mul_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (halt.Production R))) (haltRows_positive R p)) (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) zero_le_one))) one_pos
theorem lmx : IsLocalMaxOn (fun m' : halt.ProdFun => halt.chargedLfp (fun _ _ => 1) m' ()) (Set.univ.pi fun _ => {fun _ => 1}) fun _ _ => 1 :=
  Filter.eventually_of_mem self_mem_nhdsWithin fun m' h => le_of_eq (by
    have : m' = fun _ _ => 1 := funext fun R => h R trivial
    rw [this])
theorem l4b : L4.radiusBracket l4 (Condensation.component L4 1) = 0 := if_neg (l4a 1 .refl).ne
theorem hft (R : Unit) : NamedLaw.treeTotal haltRows R ≠ ⊤ := by
  rw [show NamedLaw.treeTotal haltRows R = 1 from ?_]
  · exact ENNReal.one_ne_top
  unfold NamedLaw.treeTotal TreeSystem.treeTotal
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb]
  simp only [haltTree, ScoreTransform.derivFactor, E5.hr1, ENNReal.ofReal_one, one_mul]
  exact Finset.prod_eq_one fun x _ => x.2.elim0
theorem hcn (T : Unit) : 0 < halt.chargePerNode (fun _ _ => 1) haltRows T := Finset.sum_pos (fun p _ => mul_pos (haltRows_positive T p) one_pos) ⟨Classical.arbitrary _, Finset.mem_univ _⟩
theorem rfx (h) : (bh.restrictToKept (bh.supportMask critRows) () h).IsNonnegFixedPoint (fun _ _ => 1) (fun _ _ => 1) ((bh.restrictToKept (bh.supportMask critRows) () h).chargedLfp (fun _ _ => 1) fun _ _ => 1) := by
  exact (priced _ (bh.restrictToKept_isPreconditioned_productive _ h).2 (charge_one _) (share_one _)).isFixedPoint
theorem hus (T : Unit) (q : halt.Production T) : (⟨T, q⟩ : (T : Unit) × halt.Production T) ∈ haltTree.uses := by
  cases T; rw [Subsingleton.elim q (Classical.arbitrary _)]; unfold haltTree; rw [Skeleton.Derivation.uses]; exact Multiset.mem_cons_self _ _
theorem wom (R : Unit) : (false : tS.Production R) ∈ woc.support.1 R := by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, one_pos⟩
def bms : bh.ProdFun := fun R p => (bh.n R : ℝ) * critRows R p * bh.prodChargeFun (fun _ _ => 1) (fun _ => 1) R p / 1
theorem bmp : bh.IsUnnormalizedShares bms := fun R p => div_pos (mul_pos (mul_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (bh.Production R))) (critRows_positive R p)) (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) zero_le_one))) one_pos
theorem sZt (T : Unit) : TreeSystem.treeTotal sw' T ≠ ⊤ := by rw [sT]; exact ENNReal.one_ne_top
theorem sZ0 (T : Unit) : TreeSystem.treeTotal sw' T ≠ 0 := by rw [sT]; exact one_ne_zero
theorem rex : Condensation.HasExit B8.rs () := ⟨(false : Bool), by simp [Condensation.IsExit, Condensation.IsStay, Condensation.stayMult, RigidSelfLoopWitness.skeleton]⟩
theorem hef : halt.IsNonnegFixedPoint (fun _ _ => 1) halt.equalShares u1 := E5.h_fx Unit
theorem bmk : bh.IsMaskProductive (bh.supportMask critRows) () := (extinctionVector_pos_iff_isMaskProductive critRows_proper).1 (by rw [critRows_extinction]; exact one_pos)
theorem rcy : ¬ Condensation.IsAcyclicComponent B8.rs () := fun h => h.2 ⟨(true : Bool), by simp [Condensation.IsStay, RigidSelfLoopWitness.skeleton]⟩
theorem rli : Condensation.IsLinearComponent B8.rs () := ⟨rcy, fun S _ p => by
  unfold Condensation.stayMult
  refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) ?_
  cases p <;> simp [RigidSelfLoopWitness.skeleton]⟩

end
end HY.Store.F3
