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
/- StoreG2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.G2
noncomputable section

open HY.Store.B6 in
section
def bt0 : branchOrHalt.Derivation () := .node (1 : Fin 2) (fun S i => absurd i.isLt (by
  intro h; exact Nat.not_lt_zero _ (lt_of_lt_of_eq h (by cases S; rfl))))
theorem bt0n : DerivationLaw.nodeCount bt0 = 1 := by
  unfold bt0
  haveI : IsEmpty (Σ U : Unit, Fin (branchOrHalt.mult () (1 : Fin 2) U)) := ⟨fun x => Nat.not_lt_zero _ (lt_of_lt_of_eq x.2.isLt (by cases x.1; rfl))⟩
  rw [DerivationLaw.nodeCount_node, Finset.univ_eq_empty, Finset.sum_empty]; rfl
theorem bt0p : 0 < bt0.prob critRows := by
  unfold bt0
  rw [Skeleton.Derivation.prob_node_of_mult_eq_zero critRows (1 : Fin 2) (fun S => by cases S; rfl)]
  exact critRows_positive _ _
theorem per0 : branchOrHalt.IsSizePeriodMultiple critRows 0 := fun _ _ _ _ => dvd_zero _
theorem ex15 : ∃ n ∈ branchOrHalt.sizeSupport critRows (), ((n : ℕ) : ZMod 0) = 1 :=
  ⟨1, (branchOrHalt.mem_sizeSupport_iff).2 ⟨bt0, bt0n, bt0p⟩, Nat.cast_one⟩
theorem ne17 : (branchOrHalt.sizesThrough critRows () Set.univ).Nonempty :=
  ⟨1, bt0, bt0n, bt0p, DerivationNodes.Node.root _, Set.mem_univ _⟩
theorem ne18 : ∃ n : ℕ, (n : ZMod 1) = 0 ∧ n ∈ branchOrHalt.sizesThrough critRows () Set.univ :=
  ⟨1, Subsingleton.elim _ _, bt0, bt0n, bt0p, DerivationNodes.Node.root _, Set.mem_univ _⟩
theorem huv : ∀ C : Set Unit, branchOrHalt.IsFinishingCriticalClass critRows C → DepthTail.IsClassPerronPair (branchOrHalt.meanMatrix critRows) C (onesOfSet C) (onesOfSet C) :=
  fun C h => by
    obtain rfl := (critRows_finishing_iff C).1 h
    exact critRows_pair_univ
theorem hrad1 : spectralRadius ℂ ((branchOrHalt.meanMatrix critRows).map Complex.ofReal) = 1 :=
  (ENNReal.toReal_eq_one_iff _).1 critRows_radius
open Classical in
theorem hBR : ∀ C : Set Unit, DepthTail.IsCriticalClass (branchOrHalt.meanMatrix critRows) C → ∃ R ∈ C, ∃ p, 0 < critRows R p ∧ 2 ≤ ∑ S, if S ∈ C then branchOrHalt.mult R p S else 0 := by
  intro C h
  obtain rfl := (critRows_critical_iff C).1 h
  refine ⟨(), Set.mem_univ _, (0 : Fin 2), critRows_positive _ _, ?_⟩
  simp only [Set.mem_univ, if_true, Fintype.sum_unique]
  exact le_rfl
theorem ct_pos : 0 < T0.critTail () := div_pos one_pos T0.critConst_pos
theorem tend0 : ∀ C : Set Unit, DepthTail.IsCriticalClass (branchOrHalt.meanMatrix critRows) C → ∃ L : Unit → ℝ, ∀ R ∈ C, Filter.Tendsto (fun k => (branchOrHalt.meanMatrix critRows ^ k).mulVec (fun _ => 0) R) Filter.atTop (nhds (L R)) := by
  intro C _
  refine ⟨fun _ => 0, fun R _ => ?_⟩
  have : ∀ k, (branchOrHalt.meanMatrix critRows ^ k).mulVec (fun _ => (0 : ℝ)) R = 0 := fun k => by
    simp [Matrix.mulVec, dotProduct]
  simp only [this]
  exact tendsto_const_nhds
theorem hmean0 : halt.meanMatrix haltRows = 0 := by
  ext R S
  simp [Skeleton.meanMatrix, halt]
theorem h_nn : ∀ (R : Unit) (p : halt.Production R), 0 ≤ haltRows R p := haltRows_proper.1
theorem hsup : ∀ R : Unit, (halt.chargeDiscountedMeanMatrix haltRows (fun _ _ => 1) 0).mulVec (fun _ => (1 : ℝ)) R ≤ 1 := by
  intro R
  have : halt.chargeDiscountedMeanMatrix haltRows (fun _ _ => 1) 0 = 0 := by
    unfold Skeleton.chargeDiscountedMeanMatrix
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact hmean0
  rw [this]; simp
theorem cdm0 {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (Q γ : G.ProdFun) : G.chargeDiscountedMeanMatrix Q γ 0 = G.meanMatrix Q := by
  unfold Skeleton.chargeDiscountedMeanMatrix
  simp only [zero_mul, Real.exp_zero, mul_one]
theorem girr : (branchOrHalt.chargeDiscountedMeanMatrix subRows (fun _ _ => 1) 0).IsIrreducible := by
  rw [cdm0]; exact subRows_irreducible
theorem grad : (branchOrHalt.chargeDiscountedMeanMatrix subRows (fun _ _ => 1) 0).realRadius ≤ 1 := by
  rw [cdm0, subRows_radius]; norm_num
theorem sub_nn : ∀ (T : Unit) (p : HY.Store.B6.rs.Production T), 0 ≤ HY.Store.B6.rP T p := fun T p => (HY.Store.B6.rP_pos T p).le
theorem tw {x : ℝ} (h0 : 0 < x) (h1 : x < 2) : x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < HY.Store.B6.rs.sizeWall HY.Store.B6.rP ()} := by
  exact ⟨h0, HY.Store.B6.rW x h0 h1⟩
theorem bw1 : (1 : ℝ) ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < HY.Store.B6.rs.sizeWall HY.Store.B6.rP ()} := tw one_pos one_lt_two
theorem ws2 : ¬ ({n : ℕ | HY.Store.B6.rs.strataSum HY.Store.B6.rP () n 1 ≠ 0}).Subsingleton := by
  intro h
  have key : ∀ (τ : HY.Store.B6.rs.Derivation ()), 0 < τ.prob HY.Store.B6.rP → HY.Store.B6.rs.strataSum HY.Store.B6.rP () (DerivationLaw.nodeCount τ) 1 ≠ 0 :=
    fun τ hτ => (ne_of_lt ((HY.Store.B6.rs.mem_sizeSupport_iff).2 ⟨τ, rfl, hτ⟩)).symm
  have hp : ∀ (R : Unit) (τ : HY.Store.B6.rs.Derivation R), 0 < τ.prob HY.Store.B6.rP := fun R τ => by
    induction τ with
    | node p ch ih =>
      rw [Skeleton.Derivation.prob_node]
      exact mul_pos (HY.Store.B6.rP_pos _ _) (Finset.prod_pos fun c _ => ih _ _)
  have h0 := h (key _ (hp () HY.Store.B6.rT0)) (key _ (hp () HY.Store.B6.rT))
  have e : DerivationLaw.nodeCount HY.Store.B6.rT0 < DerivationLaw.nodeCount HY.Store.B6.rT := by
    unfold HY.Store.B6.rT
    rw [DerivationLaw.nodeCount_node, add_comm, Nat.lt_succ_iff]
    have hm : 0 < HY.Store.B6.rs.mult () true () := by decide
    exact Finset.single_le_sum (f := fun _ : Σ U : Unit, Fin (HY.Store.B6.rs.mult () true U) => DerivationLaw.nodeCount HY.Store.B6.rT0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨(), ⟨0, hm⟩⟩)
  omega
theorem odds1 : ∀ τ τ' : HY.Store.B6.rs.Derivation (), Skeleton.Derivation.prob (HY.Store.B6.rs.sizeTiltRows HY.Store.B6.rP 1) τ * Skeleton.Derivation.prob HY.Store.B6.rP τ' = Skeleton.Derivation.prob (HY.Store.B6.rs.sizeTiltRows HY.Store.B6.rP 1) τ' * Skeleton.Derivation.prob HY.Store.B6.rP τ := by
  have hQ : HY.Store.B6.rs.IsProperLaw HY.Store.B6.rP := by
    rw [show HY.Store.B6.rP = HY.Store.B6.law (1/2) from HY.Store.B6.rC_out]
    exact StayExitInference.law_isProperLaw (by norm_num) (by norm_num)
  have hrows : HY.Store.B6.rP = HY.Store.B6.law (1/2) := HY.Store.B6.rC_out
  have he : HY.Store.B6.rs.extinctionVector HY.Store.B6.rP () = 1 := by
    have hpos : HY.Store.B6.rs.IsPositiveLaw HY.Store.B6.rP := by
      rw [hrows]; exact StayExitInference.law_isPositiveLaw (by norm_num) (by norm_num)
    have hsub : HY.Store.B6.rs.IsSubcriticalLaw HY.Store.B6.rP := by
      rw [hrows]; exact StayExitInference.law_isSubcriticalLaw (by norm_num) (by norm_num)
    refine (HY.Store.B6.rs.forall_extinctionVector_eq_one_iff RigidSelfLoopWitness.skeleton_productive hQ hpos).2 ?_ ()
    exact (Matrix.realRadius_le_one_iff _).2 hsub.le
  have h : HY.Store.B6.rs.sizeTiltRows HY.Store.B6.rP 1 = HY.Store.B6.rP := by
    rw [Skeleton.sizeTiltRows_one_eq_extinctionDualRows hQ]
    funext R p
    exact Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one hQ he p
  intro τ τ'
  rw [h, mul_comm]
def Lm : ℝ≥0∞ := ENNReal.ofReal (3/2)
theorem Lm1 : ((sInf ({n : ℕ | HY.Store.B6.rs.strataSum HY.Store.B6.rP () n 1 ≠ 0}) : ℕ) : ℝ≥0∞) < Lm := by
  have h1 : (1 : ℕ) ∈ {n : ℕ | HY.Store.B6.rs.strataSum HY.Store.B6.rP () n 1 ≠ 0} := by
    refine (ne_of_lt ((HY.Store.B6.rs.mem_sizeSupport_iff).2 ⟨HY.Store.B6.rT0, ?_, ?_⟩)).symm
    · unfold HY.Store.B6.rT0 A7.leaf
      haveI : IsEmpty (Σ U : Unit, Fin (HY.Store.B6.rs.mult () false U)) := ⟨fun x => (Fin.cast (show HY.Store.B6.rs.mult () false x.1 = 0 by cases x.1; rfl) x.2).elim0⟩
      rw [DerivationLaw.nodeCount_node, Finset.univ_eq_empty, Finset.sum_empty]; rfl
    · unfold HY.Store.B6.rT0 A7.leaf
      refine lt_of_lt_of_eq (HY.Store.B6.rP_pos () false) (Skeleton.Derivation.prob_node_of_mult_eq_zero (G := HY.Store.B6.rs) HY.Store.B6.rP (R := ()) false (fun S => by cases S; rfl) _).symm
  refine lt_of_le_of_lt (Nat.cast_le.2 (Nat.sInf_le h1)) ?_
  rw [Nat.cast_one]
  exact ENNReal.one_lt_ofReal.2 (by norm_num)
theorem Lm2 : Lm < ⨆ y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < HY.Store.B6.rs.sizeWall HY.Store.B6.rP ()}, HY.Store.B6.rs.sizeTiltExpectedSize HY.Store.B6.rP y () := by
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun y (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < HY.Store.B6.rs.sizeWall HY.Store.B6.rP ()}) => HY.Store.B6.rs.sizeTiltExpectedSize HY.Store.B6.rP y ()) 1 bw1)
  rw [HY.Store.B6.rE 1 one_pos one_lt_two]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
theorem halt_mem_comp : () ∈ Condensation.component halt () := by
  exact Condensation.mem_component_self _ _
def ht : halt.Derivation () := .node (default : halt.Production ()) (fun S i => absurd i.isLt (by
  intro h; exact Nat.not_lt_zero _ (lt_of_lt_of_eq h (by cases S; rfl))))
theorem prad : ((halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows)).realRadius < 1 := by
  have e : (halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows) = 0 := by
    ext R S
    change halt.meanMatrix haltRows R.1 S.1 = 0
    rw [hmean0]; rfl
  rw [e]
  refine lt_of_le_of_lt (le_of_eq ?_) one_pos
  simp [Matrix.realRadius]
theorem hK : ∀ R : Unit, ∀ k ∈ ({fun _ => 1} : Set (halt.Production R → ℝ)), ∀ p : halt.Production R, 0 < k p := by
  intro R k hk p
  rw [Set.mem_singleton_iff.1 hk]; exact one_pos
theorem hm1 : (fun _ _ => 1 : halt.ProdFun) ∈ Set.univ.pi (fun R : Unit => ({fun _ => 1} : Set (halt.Production R → ℝ))) := fun _ _ => rfl
theorem pi1 {m : halt.ProdFun} (h : m ∈ Set.univ.pi (fun R : Unit => ({fun _ => 1} : Set (halt.Production R → ℝ)))) : m = fun _ _ => 1 :=
  funext fun R => h R (Set.mem_univ _)
theorem hmax : ∀ m' ∈ Set.univ.pi (fun R : Unit => ({fun _ => 1} : Set (halt.Production R → ℝ))), ∀ R : Unit, halt.chargedLfp (fun _ _ => 1) m' R ≤ halt.chargedLfp (fun _ _ => 1) (fun _ _ => 1) R := by
  intro m' h R; rw [pi1 h]
theorem hmin : ∀ m' ∈ Set.univ.pi (fun R : Unit => ({fun _ => 1} : Set (halt.Production R → ℝ))), ∀ R : Unit, halt.chargedLfp (fun _ _ => 1) (fun _ _ => 1) R ≤ halt.chargedLfp (fun _ _ => 1) m' R := by
  intro m' h R; rw [pi1 h]
theorem hsv (m : halt.ProdFun) (h : halt.IsShareVector m) (R : Unit) (p : halt.Production R) : m R p = 1 := by
  rw [HY.Store.B6.hu h.isClosedShare]; rfl
theorem hprod : halt.Productive := fun _ => .step () fun _ h => absurd rfl h
theorem hpo : halt.IsProperLaw (halt.pricingOutput (fun _ _ => 1) (fun R p => Real.exp (-(0 * 1)) * 1) (halt.chargedLfp (fun _ _ => 1) fun R p => Real.exp (-(0 * 1)) * 1)) := by
  have e : (fun R p => Real.exp (-(0 * 1)) * 1 : halt.ProdFun) = fun _ _ => 1 := by funext R p; simp
  rw [e]
  exact PricedGrammars.UnnormalizedSharePricing.isProperLaw_pricingOutput_of_isClosedShare (G := halt) (γ := fun _ _ => 1) (mbar := fun _ _ => 1) (fun _ _ => one_pos) HY.Store.B6.oc
    (fixed_solve halt (charge_one _) (share_one _) hprod)
theorem own0 : (halt.meanMatrix (halt.extinctionDualRows haltRows)).ownRate () = 0 := by
  have e : halt.extinctionDualRows haltRows = haltRows := HY.Store.B7.fq HY.Store.B7.FR.1
  rw [e, hmean0]
  refine le_antisymm ?_ (Matrix.ownRate_nonneg _ _)
  refine (Matrix.ownRate_le_realRadius (fun _ _ => le_rfl) _).trans (le_of_eq ?_)
  change (0 : Matrix Unit Unit ℝ).realRadius = 0
  simp [Matrix.realRadius]
end
section
theorem cpn (T : Unit) : 0 < halt.chargePerNode (fun _ _ => 1) haltRows T :=
  halt.chargePerNode_pos (γ := fun _ _ => 1) (Q := haltRows) (fun _ _ => one_pos) haltRows_proper T
theorem cpn1 (R : Unit) : halt.chargePerNode (fun _ _ => 1) haltRows R = 1 := by
  unfold Skeleton.chargePerNode
  simp [haltRows_eq]
theorem disc (s : ℝ) (hs : (halt.meanMatrix haltRows).realRadius < s) (R : Unit) :
    halt.discountedExpectedCharge (fun _ _ => 1) haltRows s R = (Polynomial.aeval s) (1 : Polynomial ℝ) / (Polynomial.aeval s) (Polynomial.X : Polynomial ℝ) := by
  have h0 : (halt.meanMatrix haltRows).realRadius = 0 := by
    rw [hmean0]; simp [Matrix.realRadius]
  rw [h0] at hs
  rw [halt.discountedExpectedCharge_eq_inv_mulVec _ h_nn (h0.symm ▸ hs), hmean0, sub_zero]
  have hc : halt.chargePerNode (fun _ _ => 1) haltRows = fun _ => 1 := funext cpn1
  have : (s • (1 : Matrix Unit Unit ℝ))⁻¹ = s⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, one_mul]
  rw [hc, this]
  simp [Matrix.smul_mulVec]
theorem lcmX : (Finset.univ : Finset Unit).lcm (fun _ => (Polynomial.X : Polynomial ℝ)) = Polynomial.X := by
  rw [Finset.univ_unique, Finset.lcm_singleton]
  exact Polynomial.monic_X.normalize_eq_self
theorem z0 : (Polynomial.aeval (0 : ℂ)) ((Finset.univ : Finset Unit).lcm (fun _ => (Polynomial.X : Polynomial ℝ))) = 0 := by
  rw [lcmX, Polynomial.aeval_X]
theorem hmeanp : ((halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows)) = 0 := by
  ext R S
  change halt.meanMatrix haltRows R.1 S.1 = 0
  rw [hmean0]; rfl
theorem pradz : ((halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows)).realRadius = 0 := by
  rw [hmeanp]; simp [Matrix.realRadius]
theorem pdisc (s : ℝ) (hs : ((halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows)).realRadius < s) :
    (halt.precondition ()).discountedExpectedCharge (halt.restrictProdFun () fun _ _ => 1) (halt.restrictProdFun () haltRows) s (halt.reachStart ()) = (Polynomial.aeval s) (1 : Polynomial ℝ) / (Polynomial.aeval s) (Polynomial.X : Polynomial ℝ) := by
  rw [pradz] at hs
  refine (congrFun ((halt.precondition ()).discountedExpectedCharge_eq_inv_mulVec (halt.restrictProdFun () fun _ _ => 1) (Q := halt.restrictProdFun () haltRows) (fun R p => h_nn R.1 p) (s := s) (pradz.symm ▸ hs)) _).trans ?_
  rw [hmeanp, sub_zero]
  have hc : (halt.precondition ()).chargePerNode (halt.restrictProdFun () fun _ _ => 1) (halt.restrictProdFun () haltRows) = fun _ => 1 := funext fun R => cpn1 R.1
  have : (s • (1 : Matrix {R // R ∈ halt.reachSet ()} {R // R ∈ halt.reachSet ()} ℝ))⁻¹ = s⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, one_mul]
  rw [hc, this]
  simp [Matrix.smul_mulVec]
theorem subext (R : Unit) : branchOrHalt.extinctionVector subRows R = 1 :=
  (branchOrHalt.forall_extinctionVector_eq_one_iff branchOrHalt_productive subRows_proper subRows_positive).2 subRows_radius_le R
theorem subdual : branchOrHalt.extinctionDualRows subRows = subRows := by
  funext R p
  exact Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one subRows_proper (subext R) p
theorem subown : 0 < (branchOrHalt.meanMatrix (branchOrHalt.extinctionDualRows subRows)).ownRate () := by
  rw [subdual]
  rw [subRows_ownRate]; norm_num
theorem bdisc (s : ℝ) (hs : (branchOrHalt.meanMatrix subRows).realRadius < s) :
    0 < branchOrHalt.discountedExpectedCharge (fun _ _ => 1) subRows s () := by
  rw [branchOrHalt.discountedExpectedCharge_eq_inv_mulVec _ subRows_proper.1 hs]
  rw [subRows_radius] at hs
  have hm : branchOrHalt.meanMatrix subRows = (1/2 : ℝ) • 1 := by
    ext a b
    have h := congrFun T0.subRows_right a
    simp [Matrix.mulVec, dotProduct, ones] at h
    cases b
    simpa using h
  have hs' : (s - 1/2) ≠ 0 := by linarith
  have e : s • (1 : Matrix Unit Unit ℝ) - (1/2 : ℝ) • 1 = (s - 1/2) • 1 := by rw [sub_smul]
  have : ((s - 1/2) • (1 : Matrix Unit Unit ℝ))⁻¹ = (s-1/2)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs', one_smul, one_mul]
  rw [hm, e, this]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 (by linarith)) (branchOrHalt.chargePerNode_pos (γ := fun _ _ => 1) (Q := subRows) (fun _ _ => one_pos) subRows_proper ())
theorem mcp {l : Filter ℝ} [l.NeBot] (f : ℝ → Unit → ℝ) (h : ∀ᶠ x in l, f x () ≠ 0) :
    MapClusterPt (fun _ : Unit => (1:ℝ)) l (fun x R => f x R / ∑ S, f x S) := by
  refine Filter.Tendsto.mapClusterPt (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with x hx
  funext R
  cases R
  simp [hx]
theorem mcpN (f : ℕ → Unit → ℝ) (h : ∀ n, f n () ≠ 0) :
    MapClusterPt (fun _ : Unit => (1:ℝ)) Filter.atTop (fun x R => f x R / ∑ S, f x S) := by
  refine Filter.Tendsto.mapClusterPt (tendsto_const_nhds.congr' ?_)
  filter_upwards with x
  funext R
  cases R
  simp [h x]
def sn (t : ℕ) : ℝ := 1/2 + 1/(t+2)
theorem sn_gt (t : ℕ) : (branchOrHalt.meanMatrix subRows).realRadius < sn t := by
  rw [subRows_radius]; unfold sn; have : (0:ℝ) < 1/(t+2) := by positivity
  linarith
theorem sn_lim : Filter.Tendsto sn Filter.atTop (nhds (1/2)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  have := h.const_add (1/2 : ℝ)
  rw [add_zero] at this
  refine this.congr fun t => ?_
  unfold sn; simp [Function.comp]; ring
theorem crit_size (R : Unit) : ∑' τ : branchOrHalt.Derivation R, (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob critRows) = ⊤ := by
  by_contra h
  have hm : ∀ T, ∑' τ : branchOrHalt.Derivation T, ENNReal.ofReal (τ.prob critRows) = 1 := fun T => by
    rw [← critRows_mass T]
    refine tsum_congr fun τ => ?_
    induction τ with
    | node p ch ih =>
      rw [Skeleton.Derivation.prob_node, ENNReal.ofReal_mul (critRows_proper.1 _ _),
        ENNReal.ofReal_prod_of_nonneg (fun c _ => Skeleton.Derivation.prob_nonneg critRows_proper.1 _)]
      simp only [ih]
      rfl
  have := Skeleton.isSubcriticalLaw_of_tsum_ofReal_prob_eq_one (G := branchOrHalt) (boom_preconditioned R) critRows_proper critRows_positive hm h
  have h1 : spectralRadius ℂ ((branchOrHalt.meanMatrix critRows).map Complex.ofReal) < 1 := this
  rw [hrad1] at h1
  exact lt_irrefl _ h1
theorem mprod (s : Unit) : ((branchOrHalt.maskSub critRows_proper.support).precondition s).Productive := fun R =>
  .step ⟨(1 : Fin 2), by
    change (1 : Fin 2) ∈ Finset.univ.filter _
    simp [critRows_positive R.1]⟩ fun S h => absurd rfl h
def supLaw : CriticalChainWitness.criticalChain.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 3/4 else if p.val = 1 then 1/4 else 0) else 1/2
end
section
theorem hext1 : 0 < halt.extinctionVector haltRows () := by
  rw [(Skeleton.forall_extinctionVector_eq_one_iff (G := halt) hprod haltRows_proper haltRows_positive).2 haltRows_radius_lt.le ()]
  exact one_pos
theorem hext2 : 0 < branchOrHalt.extinctionVector critRows () := by rw [critRows_extinction]; exact one_pos
theorem khalt : (() : Unit) ∈ halt.keptReachSet (halt.supportMask haltRows) () ((extinctionVector_pos_iff_isMaskProductive haltRows_proper).1 hext1) :=
  (halt.keptStart _ () _).2
theorem hsubc : (halt.restrictToKept (halt.supportMask haltRows) () ((extinctionVector_pos_iff_isMaskProductive haltRows_proper).1 hext1)).IsSubcriticalLaw (halt.keptConditionedRows haltRows (halt.supportMask haltRows) () ((extinctionVector_pos_iff_isMaskProductive haltRows_proper).1 hext1)) := by
  have e : (halt.restrictToKept (halt.supportMask haltRows) () ((extinctionVector_pos_iff_isMaskProductive haltRows_proper).1 hext1)).meanMatrix (halt.keptConditionedRows haltRows (halt.supportMask haltRows) () ((extinctionVector_pos_iff_isMaskProductive haltRows_proper).1 hext1)) = 0 := by
    ext R S
    rw [Skeleton.meanMatrix_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [show (halt.restrictToKept (halt.supportMask haltRows) () ((extinctionVector_pos_iff_isMaskProductive haltRows_proper).1 hext1)).mult R p S = 0 from rfl, Nat.cast_zero, mul_zero]
  change spectralRadius ℂ _ < 1
  rw [e]
  refine lt_of_le_of_lt (le_of_eq ?_) one_pos
  simp
theorem bcprod : (branchOrHalt.restrictToKept (branchOrHalt.supportMask critRows) () ((extinctionVector_pos_iff_isMaskProductive critRows_proper).1 hext2)).Productive := fun R =>
  .step ⟨(1 : Fin 2), (branchOrHalt.mem_keptProductiveMask _).2 ⟨by
    change (1 : Fin 2) ∈ Finset.univ.filter _
    simp [critRows_positive R.1], fun S h => absurd rfl h⟩⟩ fun S h => absurd rfl h
theorem per2 : branchOrHalt.IsSizePeriodMultiple critRows 2 := by
  intro C _ R _
  cases R
  let bt3 : branchOrHalt.Derivation () := .node (0 : Fin 2) (fun S _ => by cases S; exact bt0)
  have h1 : 1 ∈ branchOrHalt.sizeSupport critRows () := (branchOrHalt.mem_sizeSupport_iff).2 ⟨bt0, bt0n, bt0p⟩
  have h3 : 3 ∈ branchOrHalt.sizeSupport critRows () := by
    refine (branchOrHalt.mem_sizeSupport_iff).2 ⟨bt3, ?_, ?_⟩
    · change DerivationLaw.nodeCount (Skeleton.Derivation.node (G := branchOrHalt) (R := ()) (0 : Fin 2) _) = 3
      rw [DerivationLaw.nodeCount_node]
      simp only [bt0n, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, smul_eq_mul, mul_one]
      rfl
    · have hp : ∀ (R : Unit) (τ : branchOrHalt.Derivation R), 0 < τ.prob critRows := fun R τ => by
        induction τ with
        | node p ch ih =>
          rw [Skeleton.Derivation.prob_node]
          exact mul_pos (critRows_positive _ _) (Finset.prod_pos fun c _ => ih _ _)
      exact hp _ _
  have key := (dvd_sizePeriod_iff (branchOrHalt.sizeSupport critRows ()) (sizePeriod (branchOrHalt.sizeSupport critRows ()))).1 dvd_rfl 3 h3 1 h1
  rw [show (3:ℕ) - ((1:ℕ):ℤ) = 2 from rfl] at key
  exact_mod_cast key
theorem ex15' : ∃ n ∈ branchOrHalt.sizeSupport critRows (), ((n : ℕ) : ZMod 2) = 1 :=
  ⟨1, (branchOrHalt.mem_sizeSupport_iff).2 ⟨bt0, bt0n, bt0p⟩, Nat.cast_one⟩
theorem hmassC : ∀ T, DerivationLaw.mass (CriticalChainWitness.criticalChain.rowsLaw CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw) T = 1 := by
  intro T
  have h := CriticalChainSizeLawWitness.extinctionVector_criticalChainLaw T
  rw [Skeleton.extinctionVector_eq_toReal_mass CriticalChainWitness.isProperLaw_criticalChainLaw] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h
def ck (k : ℕ) : Fin 2 → ℝ := Classical.choose (Skeleton.exists_isTailVector_of_finish CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw hmassC k)
theorem ck_off (k : ℕ) : DepthTail.IsTailVector (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1) k (ck k) :=
  (Classical.choose_spec (Skeleton.exists_isTailVector_of_finish CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw hmassC k)).1
theorem bmass (T : Unit) : DerivationLaw.mass (branchOrHalt.rowsLaw critRows critRows_proper) T = 1 := critRows_mass T
def bk : Unit → ℝ := Classical.choose (Skeleton.exists_isTailVector_of_finish critRows critRows_proper bmass 0)
theorem bk_off : DepthTail.IsTailVector (branchOrHalt.offspringSystem critRows critRows_proper.1) 0 bk :=
  (Classical.choose_spec (Skeleton.exists_isTailVector_of_finish critRows critRows_proper bmass 0)).1
theorem cdual : branchOrHalt.extinctionDualRows critRows = critRows := by
  funext R p
  exact Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one critRows_proper (critRows_extinction R) p
theorem cc_dual : CriticalChainWitness.criticalChain.extinctionDualRows CriticalChainWitness.criticalChainLaw = CriticalChainWitness.criticalChainLaw := by
  funext R p
  exact Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one CriticalChainWitness.isProperLaw_criticalChainLaw (CriticalChainSizeLawWitness.extinctionVector_criticalChainLaw R) p
def Kc : ℝ := DepthTail.classConstant (Skeleton.offspringSystem critRows critRows_proper.1) (onesOfSet Set.univ) (onesOfSet Set.univ)
def c56 : Unit → ℝ := fun _ => Real.sqrt ((∑ p, critRows () p * 1) / Kc)
open Classical in
theorem hon56 : ∀ C : Set Unit, branchOrHalt.IsFinishingCriticalClass critRows C → ∀ R ∈ C, c56 R = onesOfSet C R * √((∑ T, onesOfSet C T * ((if DepthTail.classHeight (branchOrHalt.meanMatrix critRows) C = 1 then ∑ p, critRows T p * 1 else 0) + ∑ S, if S ∉ C ∧ branchOrHalt.criticalHeight critRows S + 1 = DepthTail.classHeight (branchOrHalt.meanMatrix critRows) C then branchOrHalt.meanMatrix critRows T S * c56 S else 0)) / DepthTail.classConstant (Skeleton.offspringSystem critRows critRows_proper.1) (onesOfSet C) (onesOfSet C)) := by
  intro C h R _
  obtain rfl := (critRows_finishing_iff C).1 h
  cases R
  simp [c56, Kc, critRows_classHeight, onesOfSet, Set.mem_univ]
theorem hoff56 (c : Unit → ℝ) (R : Unit) (h : ∀ (C : Set Unit), branchOrHalt.IsFinishingCriticalClass critRows C → R ∉ C) : False :=
  h Set.univ ((critRows_finishing_iff _).2 rfl) (Set.mem_univ _)
def b60 : Unit → ℝ := fun _ => (∑ p, critRows () p * 1) / ((2 * branchOrHalt.chargeConstant critRows critRows_proper (fun _ _ => 1) ()) * Kc)
open Classical in
theorem hon60 : ∀ C : Set Unit, branchOrHalt.IsFinishingCriticalClass critRows C → ∀ R ∈ C, b60 R = onesOfSet C R * ((∑ T, onesOfSet C T * ((if DepthTail.classHeight (branchOrHalt.meanMatrix critRows) C = 1 then ∑ p, critRows T p * 1 else 0) + ∑ S, if S ∉ C ∧ branchOrHalt.criticalHeight critRows S + 1 = DepthTail.classHeight (branchOrHalt.meanMatrix critRows) C then branchOrHalt.meanMatrix critRows T S * b60 S else 0)) / ((2 * ∑ T, onesOfSet C T * branchOrHalt.chargeConstant critRows critRows_proper (fun _ _ => 1) T) * DepthTail.classConstant (Skeleton.offspringSystem critRows critRows_proper.1) (onesOfSet C) (onesOfSet C))) := by
  intro C h R _
  obtain rfl := (critRows_finishing_iff C).1 h
  cases R
  simp [b60, Kc, critRows_classHeight, onesOfSet, Set.mem_univ]
theorem subRows_classU : (branchOrHalt.meanMatrix subRows).IsClass Set.univ :=
  ⟨Set.univ_nonempty, (Matrix.isIrreducible_iff_stronglyConnectedOn_univ subRows_mean_nonneg).1 subRows_irreducible, fun v _ _ => Set.mem_univ v⟩
theorem sup_proper : CriticalChainWitness.criticalChain.IsProperLaw supLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold supLaw
    exact ite_nonneg (ite_nonneg (by norm_num) (ite_nonneg (by norm_num) le_rfl)) (by norm_num)
  · fin_cases R
    · refine (CriticalChainWitness.sum_production_zero _).trans ?_
      show (3/4 + 1/4 + 0 : ℝ) = 1
      norm_num
    · refine (CriticalChainWitness.sum_production_one _).trans ?_
      show (1/2 + 1/2 : ℝ) = 1
      norm_num
end
section
open CriticalChainWitness
def tl : criticalChain.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 5/8 else if p.val = 1 then 1/4 else 1/8) else 1/2
theorem tl_pos : criticalChain.IsPositiveLaw tl := fun R p => by
  unfold tl
  by_cases h : R = 0 <;> by_cases h1 : p.val = 0 <;> by_cases h2 : p.val = 1 <;> simp [h, h1, h2]
theorem tl_proper : criticalChain.IsProperLaw tl := by
  refine ⟨fun R p => (tl_pos R p).le, fun R => ?_⟩
  fin_cases R
  · refine (sum_production_zero _).trans ?_
    show (5/8 + 1/4 + 1/8 : ℝ) = 1
    norm_num
  · refine (sum_production_one _).trans ?_
    show (1/2 + 1/2 : ℝ) = 1
    norm_num
theorem tl_q1 : criticalChain.extinctionVector tl 1 = 1 := by
  have h := criticalChain.extinctionVector_eq_sum tl_proper 1
  have e : ∑ p : criticalChain.Production 1, tl 1 p * ∏ S, criticalChain.extinctionVector tl S ^ criticalChain.mult 1 p S = 1/2 * (criticalChain.extinctionVector tl 1)^2 + 1/2 := by
    rw [sum_production_one]
    simp only [Fin.prod_univ_two]
    have a : criticalChain.mult 1 ⟨0, by decide⟩ 0 = 0 := rfl
    have b : criticalChain.mult 1 ⟨0, by decide⟩ 1 = 2 := rfl
    have c : criticalChain.mult 1 ⟨1, by decide⟩ 0 = 0 := rfl
    have d : criticalChain.mult 1 ⟨1, by decide⟩ 1 = 0 := rfl
    have t0 : tl 1 ⟨0, by decide⟩ = 1/2 := rfl
    have t1 : tl 1 ⟨1, by decide⟩ = 1/2 := rfl
    rw [a, b, c, d, t0, t1]; ring
  rw [e] at h
  have : (criticalChain.extinctionVector tl 1 - 1)^2 = 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
  linarith
theorem tl_q0 : criticalChain.extinctionVector tl 0 < 1 ∧ 0 < criticalChain.extinctionVector tl 0 := by
  have h := criticalChain.extinctionVector_eq_sum tl_proper 0
  have e : ∑ p : criticalChain.Production 0, tl 0 p * ∏ S, criticalChain.extinctionVector tl S ^ criticalChain.mult 0 p S = 5/8 * (criticalChain.extinctionVector tl 0)^2 + 1/4 * criticalChain.extinctionVector tl 1 + 1/8 := by
    rw [sum_production_zero]
    simp only [Fin.prod_univ_two]
    have a : criticalChain.mult 0 ⟨0, by decide⟩ 0 = 2 := rfl
    have b : criticalChain.mult 0 ⟨0, by decide⟩ 1 = 0 := rfl
    have c : criticalChain.mult 0 ⟨1, by decide⟩ 0 = 0 := rfl
    have d : criticalChain.mult 0 ⟨1, by decide⟩ 1 = 1 := rfl
    have e0 : criticalChain.mult 0 ⟨2, by decide⟩ 0 = 0 := rfl
    have f : criticalChain.mult 0 ⟨2, by decide⟩ 1 = 0 := rfl
    have t0 : tl 0 ⟨0, by decide⟩ = 5/8 := rfl
    have t1 : tl 0 ⟨1, by decide⟩ = 1/4 := rfl
    have t2 : tl 0 ⟨2, by decide⟩ = 1/8 := rfl
    rw [a, b, c, d, e0, f, t0, t1, t2]; ring
  rw [e, tl_q1] at h
  have hne : criticalChain.extinctionVector tl 0 ≠ 1 := by
    intro h0
    have hall : ∀ R, criticalChain.extinctionVector tl R = 1 := fun R => by
      fin_cases R; exacts [h0, tl_q1]
    have hr := ((criticalChain.forall_extinctionVector_eq_one_iff_productive tl_proper tl_pos).1 hall).2
    have hm : ∀ i j, 0 ≤ criticalChain.meanMatrix tl i j := fun i j => criticalChain.meanMatrix_nonneg tl_proper.1 i j
    have hd := Matrix.le_spectralRadius_apply_diag hm 0
    have h00 : criticalChain.meanMatrix tl 0 0 = 5/4 := by
      rw [Skeleton.meanMatrix_apply, sum_production_zero]
      show (5/8 * ((2:ℕ):ℝ) + 1/4 * ((0:ℕ):ℝ) + 1/8 * ((0:ℕ):ℝ)) = 5/4
      norm_num
    rw [h00] at hd
    have := (ENNReal.ofReal_le_iff_le_toReal (Matrix.spectralRadius_map_ofReal_ne_top _)).1 hd
    have : (5/4 : ℝ) ≤ (criticalChain.meanMatrix tl).realRadius := this
    linarith
  have hf : (5 * criticalChain.extinctionVector tl 0 - 3) * (criticalChain.extinctionVector tl 0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hf with h1 | h1
  · constructor <;> linarith
  · exact absurd (by linarith) hne
theorem tl_h0 : 0 < criticalChain.extinctionVector tl 0 := tl_q0.2
open Classical in
theorem tl_keep : ∃ (hq0 : 0 < criticalChain.extinctionVector tl 0), ∃ R, (∀ T ∈ Condensation.component (criticalChain.restrictToKept (criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 hq0)) R, criticalChain.extinctionVector tl T.1 = 1) ∧ ¬((criticalChain.restrictToKept (criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 hq0)).meanMatrix (criticalChain.keptProdFun (criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 hq0) tl)).componentRadius (Condensation.component (criticalChain.restrictToKept (criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 hq0)) R) < 1 := by
  have h1pos : 0 < criticalChain.extinctionVector tl 1 := by rw [tl_q1]; exact one_pos
  have hpos : ∀ S, 0 < criticalChain.extinctionVector tl S := fun S => by
    fin_cases S; exacts [tl_h0, h1pos]
  have hmp : ∀ S, criticalChain.IsMaskProductive (criticalChain.supportMask tl) S := fun S => (extinctionVector_pos_iff_isMaskProductive tl_proper).1 (hpos S)
  have hsup : ∀ (T : Fin 2) (q : criticalChain.Production T), q ∈ criticalChain.supportMask tl T := fun T q => by
    change q ∈ Finset.univ.filter _
    simp [tl_pos T q]
  refine ⟨tl_h0, ?_⟩
  have h1mem : (1 : Fin 2) ∈ criticalChain.keptReachSet (criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 tl_h0) := by
    refine (criticalChain.mem_keptReachSet _ _).2 (CountFlow.UsedReaches.step (T := 0) .refl ⟨1, by decide⟩ ?_ (by decide))
    exact (criticalChain.mem_keptProductiveMask _).2 ⟨hsup _ _, fun S _ => hmp S⟩
  set H := criticalChain.restrictToKept (criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 tl_h0) with hH
  refine ⟨⟨1, h1mem⟩, ?_⟩
  have key : ∀ T ∈ Condensation.component H ⟨1, h1mem⟩, T.1 = 1 := by
    intro T hT
    have step : ∀ a b, Condensation.ReachByStep H a b → a.1 = 1 → b.1 = 1 := by
      intro a b hab
      have one : ∀ a b, Refs H a b → a.1 = 1 → b.1 = 1 := by
        rintro a b ⟨q, hq⟩ ha
        obtain ⟨a, _⟩ := a
        obtain ⟨b, _⟩ := b
        obtain ⟨q, _⟩ := q
        change a = 1 at ha
        subst ha
        change b = 1
        change criticalChain.mult 1 q b ≠ 0 at hq
        fin_cases b
        · exfalso
          apply hq
          change (if q.val = 0 ∧ (0 : Fin 2) = 1 then 2 else if (1:Fin 2) = 0 ∧ q.val = 1 ∧ (0:Fin 2) = 1 then 1 else 0) = 0
          simp
        · rfl
      induction hab with
      | single h => exact one _ _ h
      | tail _ h ih => exact fun ha => one _ _ h (ih ha)
    rcases Finset.mem_filter.1 hT with ⟨_, rfl | ⟨h, _⟩⟩
    · rfl
    · exact step _ _ h rfl
  refine ⟨fun T hT => by rw [key T hT]; exact tl_q1, not_lt.2 ?_⟩
  refine Matrix.le_componentRadius_of_le_sum_comp (u := fun _ => 1) (c := 1) (fun i j => H.meanMatrix_nonneg (fun R q => ?_) i j) ⟨⟨1, h1mem⟩, Condensation.mem_component_self _ _⟩ (fun _ _ => one_pos) zero_le_one fun T hT => ?_
  · exact tl_proper.1 _ _
  · have hT1 := key T hT
    have e : T = ⟨1, h1mem⟩ := Subtype.ext hT1
    subst e
    simp only [mul_one]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => H.meanMatrix_nonneg (fun R q => tl_proper.1 _ _) _ j) hT)
    rw [Skeleton.meanMatrix_apply]
    have hmem : ∀ q : criticalChain.Production 1, q ∈ criticalChain.keptProductiveMask (criticalChain.supportMask tl) 1 := fun q =>
      (criticalChain.mem_keptProductiveMask _).2 ⟨hsup _ _, fun S _ => hmp S⟩
    let e : criticalChain.Production 1 ≃ H.Production ⟨1, h1mem⟩ :=
      { toFun := fun q => ⟨q, hmem q⟩, invFun := fun q => q.1, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e, sum_production_one]
    show (1:ℝ) ≤ 1/2 * ((2:ℕ):ℝ) + 1/2 * ((0:ℕ):ℝ)
    norm_num
end
section
open CriticalChainWitness in
theorem hjc : (CriticalSize.derivPMFOfConsistent (halt.rowsLaw haltRows haltRows_proper) haltRows_mass ()).toMeasure {τ | ∀ k ≤ 0, DerivationLaw.derivCensus τ k = DerivationLaw.derivCensus ht k} ≠ 0 := by
  rw [Ne, PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete), Set.not_disjoint_iff]
  refine ⟨ht, ?_, fun _ _ => rfl⟩
  rw [PMF.mem_support_iff]
  change DerivationLaw.derivMass (halt.rowsLaw haltRows haltRows_proper) ht ≠ 0
  unfold ht
  rw [DerivationLaw.derivMass]
  haveI : IsEmpty (Σ U : Unit, Fin (halt.mult () (default : halt.Production ()) U)) := ⟨fun x => Nat.not_lt_zero _ (lt_of_lt_of_eq x.2.isLt (by cases x.1; rfl))⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  change ENNReal.ofReal (haltRows () default) ≠ 0
  rw [haltRows_eq]; simp
theorem two_cases (S : Fin 2) (h0 : S ≠ 0) (h1 : S ≠ 1) : False := by fin_cases S <;> simp_all
theorem cc_mean (i j : Fin 2) : (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1).meanMatrix i j = !![(1:ℝ), 1 / 4; 0, 1] i j := by
  rw [Skeleton.meanMatrix_offspringSystem, CriticalChainWitness.meanMatrix_criticalChainLaw]
theorem cc_hess (R : Fin 2) : 0 < (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1).hessianOne (Pi.single R 1) R / 2 := by
  refine half_pos ?_
  have co : ∀ (R : Fin 2) p, (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1).coeff R p = CriticalChainWitness.criticalChainLaw R p := fun _ _ => rfl
  have ex : ∀ (R : Fin 2) p (S : Fin 2), (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1).exponent R p S = CriticalChainWitness.criticalChain.mult R p S := fun _ _ _ => rfl
  fin_cases R
  · refine lt_of_lt_of_eq ?_ (CriticalChainWitness.sum_production_zero _).symm
    simp only [Fin.sum_univ_two]
    change (0:ℝ) < (1/2:ℝ) * ((((2:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 + ((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1)^2 - (((2:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0^2 + ((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1^2)) + (1/4:ℝ) * ((((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 + ((1:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1)^2 - (((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0^2 + ((1:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1^2)) + (1/4:ℝ) * ((((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 + ((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1)^2 - (((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0^2 + ((0:ℕ):ℝ) * (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1^2))
    rw [show (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 = 1 from Pi.single_eq_same _ _, show (Pi.single (0 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 = 0 from Pi.single_eq_of_ne (by decide) _]
    norm_num
  · refine lt_of_lt_of_eq ?_ (CriticalChainWitness.sum_production_one _).symm
    simp only [Fin.sum_univ_two]
    change (0:ℝ) < (1/2:ℝ) * ((((0:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 + ((2:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1)^2 - (((0:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0^2 + ((2:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1^2)) + (1/2:ℝ) * ((((0:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 + ((0:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1)^2 - (((0:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0^2 + ((0:ℕ):ℝ) * (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1^2))
    rw [show (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 = 1 from Pi.single_eq_same _ _, show (Pi.single (1 : Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 = 0 from Pi.single_eq_of_ne (by decide) _]
    norm_num
end
section
theorem ccleaf0 (S : Fin 2) : CriticalChainWitness.criticalChain.mult 0 ⟨2, by decide⟩ S = 0 := by fin_cases S <;> rfl
theorem ccleaf1 (S : Fin 2) : CriticalChainWitness.criticalChain.mult 1 ⟨1, by decide⟩ S = 0 := by fin_cases S <;> rfl
theorem tlsup (T : Fin 2) (q : CriticalChainWitness.criticalChain.Production T) : q ∈ CriticalChainWitness.criticalChain.supportMask tl T := by
  change q ∈ Finset.univ.filter _
  simp [tl_pos T q]
theorem tlprod : ((CriticalChainWitness.criticalChain.maskSub tl_proper.support).precondition 0).Productive := by
  rintro ⟨R, hR⟩
  fin_cases R
  · exact .step ⟨⟨2, show 2 < 3 by decide⟩, tlsup _ _⟩ fun S h => absurd (ccleaf0 S.1) h
  · exact .step ⟨⟨1, show 1 < 2 by decide⟩, tlsup _ _⟩ fun S h => absurd (ccleaf1 S.1) h
theorem tlmp (S : Fin 2) : CriticalChainWitness.criticalChain.IsMaskProductive (CriticalChainWitness.criticalChain.supportMask tl) S := by
  refine (extinctionVector_pos_iff_isMaskProductive tl_proper).1 ?_
  fin_cases S
  · exact tl_h0
  · show 0 < CriticalChainWitness.criticalChain.extinctionVector tl 1
    rw [tl_q1]; exact one_pos
theorem tlkprod : (CriticalChainWitness.criticalChain.restrictToKept (CriticalChainWitness.criticalChain.supportMask tl) 0 ((extinctionVector_pos_iff_isMaskProductive tl_proper).1 tl_h0)).Productive := by
  rintro ⟨R, hR⟩
  fin_cases R
  · exact .step ⟨⟨2, show 2 < 3 by decide⟩, (CriticalChainWitness.criticalChain.mem_keptProductiveMask _).2 ⟨tlsup _ _, fun S _ => tlmp S⟩⟩ fun S h => absurd (ccleaf0 S.1) h
  · exact .step ⟨⟨1, show 1 < 2 by decide⟩, (CriticalChainWitness.criticalChain.mem_keptProductiveMask _).2 ⟨tlsup _ _, fun S _ => tlmp S⟩⟩ fun S h => absurd (ccleaf1 S.1) h
theorem hacyc : Condensation.IsAcyclicComponent halt () := by
  refine ⟨?_, ?_⟩
  · ext S; simp [Condensation.mem_component_self]
  · rintro ⟨p, hp⟩
    exact hp rfl
theorem rlin : Condensation.IsLinearComponent HY.Store.B6.rs () := by
  refine ⟨fun h => h.2 ⟨true, by decide⟩, fun S _ p => ?_⟩
  unfold Condensation.stayMult
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans ?_
  rw [Fintype.sum_unique]
  cases S
  revert p
  decide
end
section
theorem cc_hC (k : (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1).Monomial 1) (S : Fin 2) (h : S ≠ 1) : (CriticalChainWitness.criticalChain.offspringSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw.1).exponent 1 k S = 0 := by
  have : S = 0 := by fin_cases S <;> simp_all
  subst this
  change CriticalChainWitness.criticalChain.mult 1 k 0 = 0
  change Fin 2 at k
  fin_cases k <;> rfl
theorem bhadm : branchOrHalt.IsAdmissibleGrammar () (fun _ _ => 1) := HY.Store.B6.bh_adm
theorem mcp21 : MapClusterPt (fun _ : Unit => (1:ℝ)) (nhdsWithin 1 (Set.Iio 1)) (fun x R => (branchOrHalt.cutIf false).expectedCharge (fun _ _ => 1) (branchOrHalt.sizeTiltRows critRows x) R / ∑ S, (branchOrHalt.cutIf false).expectedCharge (fun _ _ => 1) (branchOrHalt.sizeTiltRows critRows x) S) := by
  refine mcp (l := nhdsWithin 1 (Set.Iio 1)) (fun x => (branchOrHalt.cutIf false).expectedCharge (fun _ _ => 1) (branchOrHalt.sizeTiltRows critRows x)) ?_
  filter_upwards [Skeleton.eventually_cutIf_sizeTiltRows_safe bhadm false critRows_proper critRows_positive critRows_radius_le] with x hx
  exact (ChargedSolveAnalytic.expectedCharge_pos_of_isPositiveLaw (G := branchOrHalt.cutIf false) (γ := fun _ _ => 1) (fun _ _ => one_pos) hx.2.1 hx.2.2 ()).ne'
theorem cc0_height : DepthTail.classHeight (CriticalChainWitness.criticalChain.meanMatrix CriticalChainWitness.criticalChainLaw) {0} = 0 + 2 := by
  rw [← DepthTail.ruleHeight_eq_classHeight CriticalChainWitness.meanMatrix_criticalChainLaw_nonneg (CriticalChainWitness.isCriticalClass_criticalChainLaw 0) (Set.mem_singleton 0), ← CriticalChainWitness.criticalChain.criticalHeight_eq_ruleHeight_of_finish CriticalChainWitness.isProperLaw_criticalChainLaw hmassC]
  exact CriticalChainSizeLawWitness.criticalHeight_criticalChain
theorem cc0_fin : CriticalChainWitness.criticalChain.IsFinishingCriticalClass CriticalChainWitness.criticalChainLaw {0} :=
  ⟨CriticalChainWitness.isCriticalClass_criticalChainLaw 0, fun R _ => CriticalChainSizeLawWitness.extinctionVector_criticalChainLaw R⟩
def gw : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = 0 ∧ S = R then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def gQ : gw.ProdFun := fun R p => if R = 0 then (if (show Fin 2 from p) = 0 then 1/4 else 3/4) else 1/2
theorem gQ_pos : gw.IsPositiveLaw gQ := fun R p => by
  unfold gQ; exact ite_pos (ite_pos (by norm_num) (by norm_num)) (by norm_num)
theorem gQ_proper : gw.IsProperLaw gQ := by
  refine ⟨fun R p => (gQ_pos R p).le, fun R => ?_⟩
  change ∑ p : Fin 2, gQ R p = 1
  refine (Fin.sum_univ_two _).trans ?_
  fin_cases R
  · show (1/4 + 3/4 : ℝ) = 1
    norm_num
  · show (1/2 + 1/2 : ℝ) = 1
    norm_num
theorem gmean (R S : Fin 2) : gw.meanMatrix gQ R S = if S = R then gQ R (show Fin 2 from 0) else 0 := by
  rw [Skeleton.meanMatrix_apply]
  change ∑ p : Fin 2, gQ R p * (((if p = 0 ∧ S = R then 1 else 0 : ℕ)) : ℝ) = _
  refine (Fin.sum_univ_two _).trans ?_
  by_cases h : S = R <;> simp [h]
theorem gref (R S : Fin 2) (h : Refs gw R S) : S = R := by
  obtain ⟨p, hp⟩ := h
  change (if (show Fin 2 from p) = 0 ∧ S = R then 1 else 0) ≠ 0 at hp
  by_contra h
  simp [h] at hp
theorem gtr (R S : Fin 2) (h : ReachByStep gw R S) : S = R := by
  induction h with
  | single h => exact gref _ _ h
  | tail _ h ih => rw [gref _ _ h, ih]
theorem grf (R S : Fin 2) (h : gw.Reach R S) : S = R := by
  induction h with
  | refl => rfl
  | step _ q _ hm ih => rw [gref _ _ ⟨q, hm⟩, ih]
open Classical in
theorem gcomp (R : Fin 2) : component gw R = {R} := by
  ext S
  rw [Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ Condensation.mem_component_self _ _⟩
  rcases Finset.mem_filter.1 h with ⟨_, h | ⟨h, _⟩⟩
  · exact h
  · exact gtr _ _ h
theorem gcyc (C : Finset (Fin 2)) (h : C ∈ Condensation.cycComponents gw) : ∃ R : Fin 2, C = {R} := by
  obtain ⟨R, _, hR⟩ := (Condensation.mem_cycComponents gw _).1 h
  exact ⟨R, hR ▸ gcomp R⟩
theorem g0 : ({0} : Finset (Fin 2)) ∈ Condensation.cycComponents gw :=
  (Condensation.mem_cycComponents gw _).2 ⟨0, fun h => h.2 ⟨(show Fin 2 from 0), by decide⟩, gcomp 0⟩
theorem gmax (C' : Finset (Fin 2)) (hC : C' ∈ Condensation.cycComponents gw) (h : ∃ S ∈ C', gw.Reach 0 S) : (gw.meanMatrix gQ).componentRadius C' ≤ (gw.meanMatrix gQ).componentRadius {0} := by
  obtain ⟨R, rfl⟩ := gcyc C' hC
  obtain ⟨S, hS, hr⟩ := h
  rw [Finset.mem_singleton] at hS
  rw [show R = 0 from hS ▸ grf _ _ hr]
theorem gne : Nonempty {R // R ∈ gw.reachSet 0} := ⟨⟨0, gw.self_mem_reachSet 0⟩⟩
local instance : Nonempty {R // R ∈ gw.reachSet 0} := gne
theorem glt : ((gw.precondition 0).meanMatrix (gw.restrictProdFun 0 gQ)).realRadius < (gw.meanMatrix gQ).realRadius := by
  have hm : ∀ i j, 0 ≤ gw.meanMatrix gQ i j := fun i j => gw.meanMatrix_nonneg gQ_proper.1 i j
  have h1 : (1/2 : ℝ) ≤ (gw.meanMatrix gQ).realRadius := by
    have hd := Matrix.le_spectralRadius_apply_diag hm 1
    rw [gmean, if_pos rfl] at hd
    exact (ENNReal.ofReal_le_iff_le_toReal (Matrix.spectralRadius_map_ofReal_ne_top _)).1 hd
  have sub : ∀ T : {R // R ∈ gw.reachSet 0}, T.1 = 0 := fun T => grf _ _ ((gw.mem_reachSet).1 T.2)
  have e : (gw.precondition 0).meanMatrix (gw.restrictProdFun 0 gQ) = (1/4 : ℝ) • 1 := by
    ext a b
    have : a = b := Subtype.ext ((sub a).trans (sub b).symm)
    subst this
    change gw.meanMatrix gQ a.1 a.1 = _
    rw [gmean, if_pos rfl, sub a]
    simp [gQ]
  have h2 : ((gw.precondition 0).meanMatrix (gw.restrictProdFun 0 gQ)).realRadius ≤ 1/4 := by
    refine Matrix.realRadius_le_of_mulVec_le (v := fun _ => 1) (c := 1/4) (fun i j => ?_) (fun _ => one_pos) (by norm_num) fun i => ?_
    · rw [e]; simp [Matrix.one_apply]; split_ifs <;> norm_num
    · rw [e, Matrix.smul_mulVec, Matrix.one_mulVec]; simp
  linarith
def gL := gw.toCountableShares (gw.sizeBiasedShares gQ {0}) 0
end
section
theorem exists_crit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (M : Matrix V V ℝ) (hM : ∀ i j, 0 ≤ M i j) (h : spectralRadius ℂ (M.map Complex.ofReal) = 1) : ∃ C, DepthTail.IsCriticalClass M C := by
  have hr : M.realRadius = 1 := by unfold Matrix.realRadius; rw [h]; rfl
  have e : M.blockOn Set.univ = M := by
    ext i j; simp [Matrix.blockOn]
  obtain ⟨C, hC, _⟩ := DepthTail.exists_isCriticalClass_blockOn hM (U := Set.univ) (by intro; intros; trivial) (by rw [e, hr]; exact one_pos)
  rw [e, hr, inv_one, one_smul] at hC
  exact ⟨C, hC⟩
theorem cchain : ∃ C, DepthTail.IsCriticalClass (branchOrHalt.meanMatrix critRows) C := ⟨_, (critRows_critical_iff Set.univ).2 rfl⟩
theorem redC : DepthTail.ReducibleCritical (branchOrHalt.offspringSystem critRows critRows_proper.1) :=
  Skeleton.reducibleCritical_of_finish critRows_proper bmass HY.Store.E4.chN cchain
theorem redU : DepthTail.ReducibleCritical (MonotonePolySystem.depthUnrolledMod (branchOrHalt.offspringSystem critRows critRows_proper.1) 1) :=
  DepthTail.reducibleCritical_depthUnrolledMod _ 1 redC
def uC : Set (Unit × ZMod 1) := Classical.choose (exists_crit _ (MonotonePolySystem.depthUnrolledMod (branchOrHalt.offspringSystem critRows critRows_proper.1) 1).meanMatrix_nonneg redU.radius)
theorem uC_crit : DepthTail.IsCriticalClass (MonotonePolySystem.depthUnrolledMod (branchOrHalt.offspringSystem critRows critRows_proper.1) 1).meanMatrix uC :=
  Classical.choose_spec (exists_crit _ (MonotonePolySystem.depthUnrolledMod (branchOrHalt.offspringSystem critRows critRows_proper.1) 1).meanMatrix_nonneg redU.radius)
theorem bk_fin : DepthTail.IsTailVector (branchOrHalt.finishingSystem critRows critRows_proper) 0 bk :=
  (Skeleton.isTailVector_finishingSystem_iff_of_eq_one critRows_proper critRows_extinction 0 bk).2 bk_off
theorem ck_fin (k : ℕ) : DepthTail.IsTailVector (CriticalChainWitness.criticalChain.finishingSystem CriticalChainWitness.criticalChainLaw CriticalChainWitness.isProperLaw_criticalChainLaw) k (ck k) :=
  (Skeleton.isTailVector_finishingSystem_iff_of_eq_one CriticalChainWitness.isProperLaw_criticalChainLaw CriticalChainSizeLawWitness.extinctionVector_criticalChainLaw k (ck k)).2 (ck_off k)
def sl : CriticalChainWitness.criticalChain.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 0 else 1/2) else 1/2
theorem sl_nn (R : Fin 2) (p : CriticalChainWitness.criticalChain.Production R) : 0 ≤ sl R p := by
  unfold sl; exact ite_nonneg (ite_nonneg le_rfl (by norm_num)) (by norm_num)
theorem sl_proper : CriticalChainWitness.criticalChain.IsProperLaw sl := by
  refine ⟨sl_nn, fun R => ?_⟩
  fin_cases R
  · refine (CriticalChainWitness.sum_production_zero _).trans ?_
    show (0 + 1/2 + 1/2 : ℝ) = 1
    norm_num
  · refine (CriticalChainWitness.sum_production_one _).trans ?_
    show (1/2 + 1/2 : ℝ) = 1
    norm_num
theorem sl_mean : CriticalChainWitness.criticalChain.meanMatrix sl = !![0, 1/2; 0, 1] := by
  ext R S
  rw [Skeleton.meanMatrix_apply]
  fin_cases R
  · refine (CriticalChainWitness.sum_production_zero _).trans ?_
    fin_cases S
    · show (0 * ((2:ℕ):ℝ) + 1/2 * ((0:ℕ):ℝ) + 1/2 * ((0:ℕ):ℝ)) = 0
      norm_num
    · show (0 * ((0:ℕ):ℝ) + 1/2 * ((1:ℕ):ℝ) + 1/2 * ((0:ℕ):ℝ)) = 1/2
      norm_num
  · refine (CriticalChainWitness.sum_production_one _).trans ?_
    fin_cases S
    · show (1/2 * ((0:ℕ):ℝ) + 1/2 * ((0:ℕ):ℝ)) = 0
      norm_num
    · show (1/2 * ((2:ℕ):ℝ) + 1/2 * ((0:ℕ):ℝ)) = 1
      norm_num
theorem sl_q1 : CriticalChainWitness.criticalChain.extinctionVector sl 1 = 1 := by
  have h := CriticalChainWitness.criticalChain.extinctionVector_eq_sum sl_proper 1
  have e : ∑ p : CriticalChainWitness.criticalChain.Production 1, sl 1 p * ∏ S, CriticalChainWitness.criticalChain.extinctionVector sl S ^ CriticalChainWitness.criticalChain.mult 1 p S = 1/2 * (CriticalChainWitness.criticalChain.extinctionVector sl 1)^2 + 1/2 := by
    rw [CriticalChainWitness.sum_production_one]
    simp only [Fin.prod_univ_two]
    have a : CriticalChainWitness.criticalChain.mult 1 ⟨0, show 0 < 2 by decide⟩ 0 = 0 := rfl
    have b : CriticalChainWitness.criticalChain.mult 1 ⟨0, show 0 < 2 by decide⟩ 1 = 2 := rfl
    have c : CriticalChainWitness.criticalChain.mult 1 ⟨1, show 1 < 2 by decide⟩ 0 = 0 := rfl
    have d : CriticalChainWitness.criticalChain.mult 1 ⟨1, show 1 < 2 by decide⟩ 1 = 0 := rfl
    have t0 : sl 1 ⟨0, show 0 < 2 by decide⟩ = 1/2 := rfl
    have t1 : sl 1 ⟨1, show 1 < 2 by decide⟩ = 1/2 := rfl
    rw [a, b, c, d, t0, t1]; ring
  rw [e] at h
  have : (CriticalChainWitness.criticalChain.extinctionVector sl 1 - 1)^2 = 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
  linarith
theorem sl_q (R : Fin 2) : CriticalChainWitness.criticalChain.extinctionVector sl R = 1 := by
  fin_cases R
  · have h := CriticalChainWitness.criticalChain.extinctionVector_eq_sum sl_proper 0
    have e : ∑ p : CriticalChainWitness.criticalChain.Production 0, sl 0 p * ∏ S, CriticalChainWitness.criticalChain.extinctionVector sl S ^ CriticalChainWitness.criticalChain.mult 0 p S = 1/2 * CriticalChainWitness.criticalChain.extinctionVector sl 1 + 1/2 := by
      rw [CriticalChainWitness.sum_production_zero]
      simp only [Fin.prod_univ_two]
      have c : CriticalChainWitness.criticalChain.mult 0 ⟨1, show 1 < 3 by decide⟩ 0 = 0 := rfl
      have d : CriticalChainWitness.criticalChain.mult 0 ⟨1, show 1 < 3 by decide⟩ 1 = 1 := rfl
      have e0 : CriticalChainWitness.criticalChain.mult 0 ⟨2, show 2 < 3 by decide⟩ 0 = 0 := rfl
      have f : CriticalChainWitness.criticalChain.mult 0 ⟨2, show 2 < 3 by decide⟩ 1 = 0 := rfl
      have t0 : sl 0 ⟨0, show 0 < 3 by decide⟩ = 0 := rfl
      have t1 : sl 0 ⟨1, show 1 < 3 by decide⟩ = 1/2 := rfl
      have t2 : sl 0 ⟨2, show 2 < 3 by decide⟩ = 1/2 := rfl
      rw [c, d, e0, f, t0, t1, t2]; ring
    rw [e, sl_q1] at h
    show CriticalChainWitness.criticalChain.extinctionVector sl 0 = 1
    rw [h]; norm_num
  · exact sl_q1
theorem sl_crit (C : Set (Fin 2)) (h : DepthTail.IsCriticalClass (CriticalChainWitness.criticalChain.meanMatrix sl) C) : C = {1} := by
  have hm : ∀ i j, 0 ≤ CriticalChainWitness.criticalChain.meanMatrix sl i j := fun i j => CriticalChainWitness.criticalChain.meanMatrix_nonneg sl_proper.1 i j
  have h0 : (0 : Fin 2) ∉ C := by
    intro h0
    have h1 : (1 : Fin 2) ∉ C := by
      intro h1
      have := h.1.connected 1 h1 0 h0
      obtain ⟨k, _, hk⟩ : ∃ k, 0 < k ∧ 0 < (CriticalChainWitness.criticalChain.meanMatrix sl ^ k) 1 0 := by
        obtain ⟨k, hk⟩ := this
        exact ⟨k, hk⟩
      have z : ∀ n, (CriticalChainWitness.criticalChain.meanMatrix sl ^ n) 1 0 = 0 := by
        intro n
        rw [sl_mean]
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; simp [ih]
      rw [z] at hk; exact lt_irrefl _ hk
    have e : C = {0} := by
      ext x
      fin_cases x
      · simp [h0]
      · simpa using h1
    have r := h.2
    rw [e, Matrix.spectralRadius_blockOn_singleton hm, sl_mean] at r
    simp at r
  ext x
  fin_cases x
  · simpa using h0
  · obtain ⟨y, hy⟩ := h.1.nonempty
    have : y = 1 := by
      fin_cases y
      · exact absurd hy h0
      · rfl
    simpa [this] using hy
theorem sl_crit1 : DepthTail.IsCriticalClass (CriticalChainWitness.criticalChain.meanMatrix sl) {1} := by
  have hm : ∀ i j, 0 ≤ CriticalChainWitness.criticalChain.meanMatrix sl i j := fun i j => CriticalChainWitness.criticalChain.meanMatrix_nonneg sl_proper.1 i j
  have d : CriticalChainWitness.criticalChain.meanMatrix sl 1 1 = 1 := by rw [sl_mean]; rfl
  refine ⟨⟨Set.singleton_nonempty 1, ?_, fun v h1 h2 => ?_⟩, ?_⟩
  · rintro i rfl j rfl
    exact Matrix.reachable_of_apply_pos (by rw [d]; exact one_pos)
  · simp only [Set.mem_singleton_iff, exists_eq_left] at h1 h2 ⊢
    fin_cases v
    · exfalso
      have z : ∀ n, (CriticalChainWitness.criticalChain.meanMatrix sl ^ n) 1 0 = 0 := by
        intro n
        rw [sl_mean]
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; simp [ih]
      have nr : ¬ (CriticalChainWitness.criticalChain.meanMatrix sl).Reachable 1 0 := fun ⟨k, hk⟩ => by
        first
          | exact absurd (z k) (ne_of_gt hk)
          | exact absurd (z k) (ne_of_gt hk.2)
      first
        | exact nr h1
        | exact nr h2
    · rfl
  · rw [Matrix.spectralRadius_blockOn_singleton hm, d, ENNReal.ofReal_one]
open Classical in
theorem sl_h0 : CriticalChainWitness.criticalChain.criticalHeight sl 0 = 0 + 1 := by
  have hm : ∀ i j, 0 ≤ CriticalChainWitness.criticalChain.meanMatrix sl i j := fun i j => CriticalChainWitness.criticalChain.meanMatrix_nonneg sl_proper.1 i j
  rw [CriticalChainWitness.criticalChain.criticalHeight_eq_ruleHeight sl_proper sl_q]
  have h1 : DepthTail.classHeight (CriticalChainWitness.criticalChain.meanMatrix sl) {1} = 1 :=
    DepthTail.classHeight_eq_one_of_forall_not_reachable hm (fun C C' hC hC' hne => absurd (by rw [sl_crit C hC, sl_crit C' hC']) hne) sl_crit1
  have hr : DepthTail.ReachesClass (CriticalChainWitness.criticalChain.meanMatrix sl) 0 {1} :=
    Or.inr ⟨1, rfl, Matrix.reachable_of_apply_pos (by rw [sl_mean]; simp)⟩
  refine le_antisymm (Finset.sup_le fun C hC => ?_) (le_trans (le_of_eq (show 0 + 1 = DepthTail.classHeight (CriticalChainWitness.criticalChain.meanMatrix sl) {1} by rw [h1])) (DepthTail.classHeight_le_ruleHeight sl_crit1 hr))
  rw [sl_crit C (Finset.mem_filter.1 hC).2.1, h1]
theorem sl_out (C : Set (Fin 2)) (h : CriticalChainWitness.criticalChain.IsFinishingCriticalClass sl C) : (0 : Fin 2) ∉ C := by
  rw [sl_crit C h.1]; simp
end
section
open Classical in
def pu {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (C : Set V) : V → ℝ :=
  if h : (∀ i j, 0 ≤ M i j) ∧ DepthTail.IsCriticalClass M C then
    Classical.choose (Skeleton.exists_isClassPerronPair h.1 h.2) else 0
open Classical in
def pv {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (C : Set V) : V → ℝ :=
  if h : (∀ i j, 0 ≤ M i j) ∧ DepthTail.IsCriticalClass M C then
    Classical.choose (Classical.choose_spec (Skeleton.exists_isClassPerronPair h.1 h.2)) else 0
theorem hpuv {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {C : Set V} (hM : ∀ i j, 0 ≤ M i j) (hC : DepthTail.IsCriticalClass M C) :
    DepthTail.IsClassPerronPair M C (pu M C) (pv M C) := by
  classical
  have h : (∀ i j, 0 ≤ M i j) ∧ DepthTail.IsCriticalClass M C := ⟨hM, hC⟩
  rw [pu, pv, dif_pos h, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (Skeleton.exists_isClassPerronPair h.1 h.2))
end
end
end HY.Store.G2
