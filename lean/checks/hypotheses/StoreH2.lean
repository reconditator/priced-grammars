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
/- StoreH2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.H2
noncomputable section
abbrev oo : halt.ProdFun := fun _ _ => 1
theorem ssP (R : Unit) : Subsingleton (halt.Production R) := inferInstanceAs (Subsingleton Unit)
attribute [local instance] ssP
theorem ssD : Subsingleton (halt.Derivation ()) := ⟨fun a b => by
  cases a with | node p f => cases b with | node q g =>
  obtain rfl : p = q := Subsingleton.elim _ _
  congr 1; funext S i; exact i.elim0⟩
theorem dy : (1 : ℝ) • (halt.chargePerNode oo haltRows) = halt.chargePerNode oo haltRows + (halt.meanMatrix haltRows).mulVec (halt.chargePerNode oo haltRows) := by
  rw [haltRows_mean]; simp
theorem r0 (R : Unit) (p : halt.Production R) : 0 ≤ haltRows R p := by
  rw [show haltRows R p = 1 from halt_output haltPriced R p]; exact zero_le_one
abbrev X : Type := {q : (Σ R : Unit, halt.Production R) // q.1 ∈ Condensation.downClosure halt ()}
theorem ch : haltRows = halt.chart oo halt.equalShares := by
  funext R p
  rw [show haltRows R p = 1 from halt_output haltPriced R p]
  exact (halt_output (pricedOne halt (haltOn_productive _)) R p).symm.trans rfl
theorem sc (p q : halt.Production ()) : haltPriced.prodSolvedCharge () p = haltPriced.prodSolvedCharge () q := by
  rw [Subsingleton.elim p q]
theorem q1 (R) (p : halt.Production R) : ((2:ℝ) ^ 1)⁻¹ ≤ haltPriced.charge R p := by change _ ≤ (1:ℝ); norm_num
theorem q2 (R) (p : halt.Production R) : haltPriced.charge R p ≤ (2:ℝ) ^ 1 := by change (1:ℝ) ≤ _; norm_num
theorem q3 (R) (p : halt.Production R) : ((2:ℝ) ^ 1)⁻¹ ≤ haltPriced.shares R p := by change _ ≤ (1:ℝ); norm_num
theorem q4 : halt.maxDeg ≤ 2 ^ 1 := by decide
theorem q5 : halt.maxMult < 2 ^ 1 := by decide
def b2P : CensusGapPositive.branch2.PricedGrammar := priced _ CensusGapSigns.branch2_admissible.1 (charge_one _) (share_one _)
def pathP := pricedOne PathRuleSpreadWitness.pathRule (PathRuleSpreadWitness.stayRule_productive 1)
def splitP := pricedOne PathRuleSpreadWitness.splitRule (PathRuleSpreadWitness.stayRule_productive 2)
def slP : SlopeGapWitness.skeleton.PricedGrammar := priced _ SlopeGapWitness.skeleton_productive (charge_one _) DiscoveryRatioJump.shares_isShareVector
def tsP := pricedOne BranchingDivergence.treeSkeleton A3.tree_prod
theorem sa : halt.IsShareAccounted (fun _ => 1) (fun _ _ => 1) oo :=
  ⟨fun _ => one_pos, fun _ _ => one_pos, share_one _, fun R => by simp [Skeleton.n],
    fun R p => by simp [Skeleton.impliedCharge]⟩
theorem ga : (MarkedGaltonWatson.markArrayLaw A3.gμ) (MarkedGaltonWatson.AvoidsFrom A3.gc Set.univ 0 ()) < 1 := (A3.g_avoid ()).trans_lt one_pos
theorem mm (R S : Unit) : haltK.meanMatrix haltKLaw.rows R S ≠ ⊤ := by
  have : haltK.meanMatrix haltKLaw.rows R S = 0 := by
    simp only [CountableSkeleton.meanMatrix]
    exact ENNReal.tsum_eq_zero.2 fun p => by
      rw [show haltK.mult R p S = 0 from rfl]; simp
  rw [this]; exact ENNReal.zero_ne_top
theorem cn (R : Unit) : haltK.chargePerNode haltKCharge haltKLaw.rows R ≠ ⊤ := (C4.hpn R).trans_lt ENNReal.one_lt_top |>.ne
theorem ub : haltK.IsUpperCutOutputBound haltKCharge haltKShares (fun _ => Set.univ) C4.hks (fun _ => 1) :=
  CountableSkeleton.isUpperCutOutputBound_univ_one _
theorem lo1 : ENNReal.IsLowerSemicomputable fun _ : Unit => (1 : ℝ≥0∞) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _ : Computable fun _ : Unit × ℕ => (some (1, 0) : Option (ℕ × ℕ))), fun _ => by
    simp only [ofFrac_one, ciSup_const]⟩
theorem co1 : ENNReal.IsComputable fun _ : Unit => (1 : ℝ≥0∞) := ⟨lo1, A5.semi_one⟩
open CountableSkeleton in
abbrev cx := CoupledPassStopChainsWitness.coupledChains.chargedLfp CoupledPassStopChainsWitness.coupledCharge CoupledPassStopChainsWitness.coupledShares
open CountableSkeleton in
theorem cxs : CoupledPassStopChainsWitness.coupledChains.IsSolvedCharge CoupledPassStopChainsWitness.coupledCharge CoupledPassStopChainsWitness.coupledShares cx :=
  CoupledPassStopChainsWitness.isSolvedCharge_chargedLfp_coupled
def pm : ∀ R, CountableSkeleton.MergeWitness.passRule.Production R → ℝ≥0∞ := fun _ b => cond b 1 2⁻¹
theorem pms : CountableSkeleton.MergeWitness.passRule.IsSolvedPair (fun _ _ => 1) pm (fun _ => 1) where
  shares := fun _ b => by cases b <;> simp [pm]
  solved := ⟨fun _ => one_pos, fun _ => ENNReal.one_ne_top, by
    funext R
    change (∑' p : Bool, _)⁻¹ = _
    rw [tsum_bool]
    simp [pm, CountableSkeleton.prodCharge, one_add_one_eq_two, ENNReal.inv_two_add_inv_two]⟩
def tt : CountableSkeleton.LeastFixedPointWitness.terminalSkeleton.Derivation () := .node (0 : ℕ) fun _ i => i.elim0
theorem ae : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioo (0:ℝ) 2)), u ∈ Set.Ioo (0:ℝ) 2 := ae_restrict_mem measurableSet_Ioo
theorem ge : (1 : ℝ≥0∞) • (volume.restrict (Set.Ioo (0:ℝ) 2)) ≤ volume.restrict (Set.Ioo (0:ℝ) 2) := (one_smul _ _).le
def is : GrammarIso.Iso halt halt := ⟨Equiv.refl _, fun _ => Equiv.refl _, fun _ _ _ => rfl⟩
theorem sl : 0 < (halt.shareLaw false oo oo ()) {τ | 0 < Skeleton.Derivation.visitCount () τ} := by
  have := Skeleton.isProbabilityMeasure_shareLaw B1.ha false (m := oo) (share_one _) ()
  rw [show {τ : halt.Derivation () | 0 < Skeleton.Derivation.visitCount () τ} = Set.univ from
    Set.eq_univ_of_forall fun τ => by rw [Subsingleton.elim τ (haltTreeAt ())]; exact N.halt_visit, measure_univ]
  exact one_pos
theorem su : Summable (fun _ : Unit => (1:ℝ)) := (hasSum_fintype _).summable

end
end HY.Store.H2
