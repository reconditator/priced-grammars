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
import StoreD1
import StoreD2
import StoreF1
import StoreF2
import StoreF3
import StoreG1
import StoreG2
import StoreH1
import StoreH2
/- StoreK1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.K1
noncomputable section
abbrev oo {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
abbrev U1 {V : Type*} [Fintype V] : ℕ → Finset V := fun _ => Finset.univ
theorem fair {V : Type*} [Fintype V] : Skeleton.IsFair (U1 : ℕ → Finset V) := fun _ t => ⟨t, le_rfl, Finset.mem_univ _⟩
theorem hf : halt.IsNonnegFixedPoint oo oo E4.u1 := E4.h_fx _
theorem noC (C C' : Set Unit) (h : DepthTail.IsCriticalClass (halt.meanMatrix haltRows) C) (_ : DepthTail.IsCriticalClass (halt.meanMatrix haltRows) C') (_ : C ≠ C') :
    ∀ c ∈ C, ∀ c' ∈ C', ¬ (halt.meanMatrix haltRows).Reachable c c' := (haltRows_no_critical C h).elim
theorem hrow (R : Unit) : ∑ p, haltPriced.shares R p / (halt.n R : ℝ) * Real.exp (0 * haltPriced.charge R p) * (1 - haltPriced.charge R p / haltPriced.prodSolvedCharge R p) ≤ 1 := by
  have h : ∀ p : halt.Production R, haltPriced.shares R p / (halt.n R : ℝ) * Real.exp (0 * haltPriced.charge R p) * (1 - haltPriced.charge R p / haltPriced.prodSolvedCharge R p) ≤ 1 := fun p => by
    have h1 : haltPriced.shares R p = 1 := rfl
    have h2 : (halt.n R : ℝ) = 1 := by rw [E4.n1]; exact Nat.cast_one
    have h3 : 0 ≤ haltPriced.charge R p / haltPriced.prodSolvedCharge R p := div_nonneg zero_le_one (add_nonneg zero_le_one (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (haltPriced.isFixedPoint.1 S)))
    rw [h1, h2, zero_mul, Real.exp_zero]; linarith
  rw [Fintype.sum_unique]; exact h _
theorem hchg (R) (p : halt.Production R) : haltPriced.charge R p ≤ 1 := le_rfl
theorem hbr {D : ∀ S, Decidable (S ∈ (Set.univ : Set Unit))} : ∃ R ∈ (Set.univ : Set Unit), ∃ p : branchOrHalt.Production R, 0 < critRows R p ∧ 2 ≤ ∑ S, if S ∈ (Set.univ : Set Unit) then branchOrHalt.mult R p S else 0 := by
  obtain ⟨R, p, h1, h2⟩ := critRows_branches
  exact ⟨R, trivial, p, h1, by simpa using h2⟩
theorem un1 (C : Set Unit) (h : DepthTail.IsCriticalClass (branchOrHalt.meanMatrix critRows) C) : C = Set.univ := (critRows_critical_iff C).1 h
abbrev w1 : Unit → ℝ := onesOfSet Set.univ
theorem w1e : w1 = ones := funext fun _ => by simp [w1, onesOfSet, ones]
theorem cER : DepthTail.IsEntranceRight (Skeleton.offspringSystem critRows critRows_proper.1) Set.univ w1 w1 := E4.cER _ critRows_critical
theorem cEL : DepthTail.IsEntranceLeft (Skeleton.offspringSystem critRows critRows_proper.1) Set.univ w1 w1 := E4.cEL _ critRows_critical
theorem cPP : DepthTail.IsClassPerronPair (branchOrHalt.meanMatrix critRows) Set.univ w1 w1 := by rw [w1e]; exact critRows_pair_univ
instance : Unique (halt.Derivation ()) := @Unique.mk' _ ⟨haltTreeAt ()⟩ H2.ssD
theorem mu1 : ∑' _τ : halt.Derivation (), (1 : ℝ≥0∞) = 1 := by
  rw [tsum_eq_single (haltTreeAt ()) fun τ h => (h (Subsingleton.elim _ _)).elim]
theorem odds (τ τ' : halt.Derivation ()) : (1 : ℝ≥0∞) * ENNReal.ofReal (Skeleton.Derivation.prob haltRows τ') = 1 * ENNReal.ofReal (Skeleton.Derivation.prob haltRows τ) := by
  rw [Subsingleton.elim τ τ']
theorem sbm : Submartingale (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) (0 : Measure Unit) :=
  (martingale_zero ℝ _ _).submartingale
theorem bdd (n : ℕ) : eLpNorm ((fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) n) 1 (0 : Measure Unit) ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by simp
theorem rq (i j : Unit) : ∃ q : ℚ, halt.meanMatrix haltRows i j = q := ⟨0, by rw [haltRows_mean]; simp⟩
theorem dq (i : Unit) : ∃ q : ℚ, (E4.u1 : Unit → ℝ) i = q := ⟨1, by simp⟩
theorem per : halt.IsSizePeriodMultiple haltRows 1 := fun C h => (haltRows_no_finishing C h).elim
theorem tp : ZeroCharge.IsTerminalPositive halt oo := ⟨fun _ _ => zero_le_one, fun _ _ _ => one_pos⟩
theorem oq (R) (p : halt.Production R) : ∃ r : ℚ, (oo : halt.ProdFun) R p = r := ⟨1, by simp⟩
theorem hq : ∃ r : ℚ, (1/2 : ℝ) = r := ⟨1/2, by norm_num⟩
theorem stf (R : Unit) : BranchingGap.sizeTransform halt oo 1 R ≠ ⊤ := by
  unfold BranchingGap.sizeTransform
  rw [tsum_eq_single (haltTreeAt ()) fun τ h => (h (Subsingleton.elim _ _)).elim]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
theorem ms (R : Unit) : halt.meanShapeOp oo halt.equalShares (fun _ => 1) E4.u1 R = (E4.u1 : Unit → ℝ) R := by
  simp [Skeleton.meanShapeOp, Skeleton.prodCharge, Skeleton.equalShares, Skeleton.unitCharge]
theorem pcl (x : Unit → ℝ) (R) (q : halt.Production R) : halt.prodChargeFun oo x R q ≤ 1 := by
  simp [Skeleton.prodChargeFun, Skeleton.prodCharge]
theorem isP : (halt.offspringSystem haltRows haltRows_proper.1).IsProbabilistic := Skeleton.isProbabilistic_offspringSystem haltRows_proper
theorem ez (T : Unit) (q : halt.Production T) : (oo : halt.ProdFun) T q = Real.exp (-0) * (oo : halt.ProdFun) T q := by simp
theorem eg (T : Unit) (q : halt.Production T) : Real.exp (-0) * (oo : halt.ProdFun) T q ≤ (oo : halt.ProdFun) T q := (ez T q).ge
theorem ts0 : TreeSystem.treeStep (fun (T : Unit) (_ : halt.Production T) => (0 : ℝ≥0∞)) (0 : Unit → ℝ≥0∞) ≤ 0 := fun R => by simp [TreeSystem.treeStep]
theorem crg : halt.CountingRegular haltRows () := Skeleton.countingRegular_of_isDrawnRows (haltOn_productive _) haltRows_drawn ()
theorem pe (τ τ' : halt.Derivation ()) : Skeleton.Derivation.prob haltRows τ = Skeleton.Derivation.prob haltRows τ' := by rw [Subsingleton.elim τ τ']
theorem cpf : (Condensation.cutGraph halt).IsNonnegFixedPoint E4.cp.charge E4.cp.shares E4.u1 := E4.cp.isFixedPoint
theorem hcl (p : branchOrHalt.Production ()) (T : Unit) (h : T ≠ ()) : branchOrHalt.mult () p T = 0 := (h rfl).elim
theorem h00 : ∃ p : branchOrHalt.Production (), branchOrHalt.mult () p () = 0 := ⟨(1 : Fin 2), by simp⟩
theorem h02 : ∃ p : branchOrHalt.Production (), 2 ≤ branchOrHalt.mult () p () := ⟨(0 : Fin 2), by simp⟩
theorem itc (t : ℕ) : halt.chargedIter oo oo U1 E4.u1 t = E4.u1 := by
  induction t with
  | zero => rfl
  | succ t ih => funext R; simp only [Skeleton.chargedIter, Finset.mem_univ, if_true, ih]; exact hf.2 R
theorem itl : Tendsto (halt.chargedIter oo oo U1 E4.u1) atTop (𝓝 E4.u1) := by
  rw [show halt.chargedIter oo oo U1 E4.u1 = fun _ => E4.u1 from funext itc]; exact tendsto_const_nhds
theorem ndc : branchOrHalt.shareLogits critRows ∈ NaturalDomain.natDomain (G := branchOrHalt) () \ interior (NaturalDomain.natDomain ()) :=
  ((NaturalDomain.natDomain_diff_interior_eq_critical branchOrHalt branchOrHalt_productive () E5.bpre).2.1 critRows ⟨critRows_proper, critRows_positive, critRows_radius⟩).1
theorem tm : (halt.tangentMap oo oo E4.u1).realRadius < 1 := by
  have h : halt.tangentMap oo oo E4.u1 = 0 := by ext i j; simp [Skeleton.tangentMap]
  rw [h]; simp [Matrix.realRadius]
theorem rch : ∃ c ∈ (Set.univ : Set Unit), (branchOrHalt.meanMatrix critRows).Reachable () c := ⟨(), trivial, E4.u_rch _ _⟩
theorem rsb : Condensation.IsAcyclicStrictlyBelow C2.rs () := fun _ h => (h.2 (Condensation.mem_component_self _ _)).elim
theorem rsc : Condensation.component C2.rs () = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun _ _ => rfl⟩
theorem dv : halt.IsDiversityExportVector oo (halt.diversityExportVectorAt oo) := Skeleton.isDiversityExportVector_diversityExportVectorAt _ _
theorem ou : Condensation.IsOutsideUniform halt (Condensation.component halt ()) := fun _ _ _ _ _ _ S h => (h (Condensation.mem_component_self _ _)).elim
def gd : Unit → ℝ := fun _ => halt.diversityChargeAt oo () (default : Unit)
theorem gdp (R : Unit) : 0 < gd R := (Skeleton.diversityChargeAt_pos_and_le_one _ (haltOn_productive _) (share_one _) _ _).1
theorem gde (R : Unit) : (halt.n R : ℝ) / gd R = ∑ p, (oo : halt.ProdFun) R p / (halt.diversityChargeAt oo R p + Condensation.inSum halt gd R p) := by
  rw [Fintype.sum_unique, E4.n1]; simp [gd, Condensation.inSum]
theorem kt (p : haltK.Production ()) : haltK.IsTerminal p := C4.hm0 () p
theorem ksb : (haltK.secantWalkKernel haltKCharge haltKShares C4.hks C4.hks).IsSubstochastic :=
  CountableSkeleton.isSubstochastic_secantWalkKernel_of_fixed haltK_lfp.fixed _
def kE : haltK.ProductionEnumeration := (CountableSkeleton.nonempty_productionEnumeration (G := haltK)).some
def kr : kE.ChainRule := ⟨(), ⟨0, E2.lenp _ _⟩⟩
theorem kss : haltK.IsSupersolution haltKCharge haltKShares C4.hks := haltK_lfp.fixed.le
theorem kWF : haltK.IsClassWF := haltK.isClassWF_of_finite
theorem hns (a : Unit) : haltK.IsUnnormalizedShares haltKShares := haltKShares_unnormalized
theorem ggs : haltK.IsSolvedCharge haltKCharge haltKShares (OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares)) := by rw [E1.gfe]; exact haltK_lfp
theorem i1 (n : ℕ) : 0 < (⇑(haltK.chargedPhiAtShares haltKCharge haltKShares))^[1 - 0] 0 () := by
  change 0 < haltK.chargedPhiAtShares haltKCharge haltKShares 0 ()
  rw [C4.hphi]; exact one_pos
theorem s0 (R : Unit) : haltK.shareScale (fun _ _ => 0) R ≤ 0 := by simp [CountableSkeleton.shareScale]
def bh1 (R : Unit) : ∃ p : boomC.Production R, (boomC.mult R p) () ≠ 0 ∧ (1/2 : ℝ≥0∞) ≤ E2.bm R p := ⟨(show Fin 2 from 0), by simp, by simp [E2.bm]⟩
theorem ct (R : Unit) : haltK.chargeTransform haltKCharge haltKLaw.rows 1 R = 1 := by
  simp only [CountableSkeleton.chargeTransform, ENNReal.one_rpow, mul_one]
  exact (CountableSkeleton.tsum_derivMass _ _).trans (congrFun haltKLaw_finishing R)
theorem ct0 (R : Unit) : haltK.chargeTransform haltKCharge haltKLaw.rows 1 R ≠ 0 := by rw [ct]; exact one_ne_zero
theorem ctt (R : Unit) : haltK.chargeTransform haltKCharge haltKLaw.rows 1 R ≠ ⊤ := by rw [ct]; exact ENNReal.one_ne_top
theorem ag2 {y : Unit → ℝ≥0∞} {P Q : Prop} {R : Prop} (h : (P ∧ AgreeAtInfinity y C4.hks ∧ Q) ∧ R) : AgreeAtInfinity C4.hks y := h.1.2.1.symm

end
end HY.Store.K1
