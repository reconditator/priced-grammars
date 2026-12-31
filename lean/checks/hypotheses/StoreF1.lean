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
/- StoreF1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.F1
noncomputable section
open E5 (u1 bh tS)
abbrev lam0 := E5.rP.output () true
theorem ru (R S : Unit) : R = S := rfl
/- general -/
theorem lpu (G : Skeleton Unit) (Q : G.ProdFun) (h : ∀ R p, 0 ≤ Q R p) : G.IsLeftPerronVector Q u1 := ⟨fun _ => zero_le_one, fun h => one_ne_zero (congrFun h ()), A1.unit_eig _ (by rw [Skeleton.meanMatrix_apply]; exact Finset.sum_nonneg fun p _ => mul_nonneg (h _ p) (Nat.cast_nonneg _))⟩
theorem bfi {T : Type*} [MeasurableSpace T] (μ : Measure T) : ProbabilityTheory.Occupancy.BoundedFibers (id : T → T) μ 1 := by
  intro y; refine Set.encard_le_one_iff.2 fun a b ha hb => ?_
  exact (show a = y from ha.1).trans (show b = y from hb.1).symm
theorem dnm {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (R : V) : R ∈ G.reachSet R := by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl⟩
theorem cne {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} (C : G.CycComponent) : C.1.Nonempty := by
  obtain ⟨R, hR⟩ := (Condensation.mem_cycComponents G C.1).1 C.2
  exact ⟨R, by rw [← hR.2]; exact Condensation.mem_component_self _ _⟩
theorem cU {G : Skeleton Unit} (C : G.CycComponent) : () ∈ C.1 := by obtain ⟨R, h⟩ := cne C; exact h
theorem ocN {G : Skeleton Unit} (hG : G.Productive) (C : G.CycComponent) (n₀ : ℕ) : ∃ n, n ∈ G.occupiedClasses C.1 () () n₀ := by
  obtain ⟨K, h⟩ := Skeleton.hasBoundedGaps_occupiedClasses_of_mem_cycComponents (G := G) (fun S => (((absorbing_iff_productive _).2 hG) S).some) C.2 (s := ()) (cU C) (E5.dn _ _) n₀
  obtain ⟨a, ha, _⟩ := h 0; exact ⟨a, ha⟩
/- halt -/
theorem h1p (Q : halt.ProdFun) (hQ : halt.IsProperLaw Q) (R : Unit) (p : halt.Production R) : Q R p = 1 := by
  have h := hQ.2 R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim b p) hb] at h; exact h
theorem htw (α : ℝ) : halt.twoLawPoweredSum haltRows haltRows α () = 1 := by
  unfold Skeleton.twoLawPoweredSum
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb, E5.htp]; simp
theorem htS : {α : ℝ | halt.twoLawPoweredSum haltRows haltRows α () ≠ ⊤} = Set.univ := by
  ext α; simp [htw]
theorem htI (α : ℝ) : α ∈ interior {α : ℝ | halt.twoLawPoweredSum haltRows haltRows α () ≠ ⊤} := by rw [htS, interior_univ]; trivial
theorem hgm (α : ℝ) (R p) : halt.geometricMixtureRows haltRows haltRows α R p = 1 := by
  unfold Skeleton.geometricMixtureRows
  rw [show (halt.twoLawPoweredSum haltRows haltRows α R) = 1 from htw α]
  simp [Skeleton.geometricMixtureWeights, E5.hr1]
theorem hch1 (R p) : halt.chart (E5.o) (E5.o) R p = 1 := h1p _ (pricedOne halt (E5.hP _)).output_isProperLaw R p
theorem hchg (α : ℝ) : halt.chart E5.o E5.o = halt.geometricMixtureRows haltRows haltRows α := by funext R p; rw [hch1, hgm]
theorem hche (β : ℝ) : halt.chart E5.o E5.o = halt.escortRows haltRows β := by
  funext R p; rw [hch1]; unfold Skeleton.escortRows Skeleton.tiltProb
  have h : ∀ S : Unit, halt.poweredSum haltRows β S = 1 := fun _ => (E5.hps1 β).2
  simp only [h, E5.hr1]; simp
theorem hkc (α : ℝ) (h : halt.IsMaskProductive (halt.supportMask haltRows) ()) :
    (halt.restrictToKept (halt.supportMask haltRows) () h).chart (fun _ _ => 1) (fun _ _ => 1) = halt.keptProdFun (halt.supportMask haltRows) () h (halt.geometricMixtureRows haltRows haltRows α) := by
  rw [E5.upq 1 E5.hIoc h]; funext R p; show halt.geometricMixtureRows haltRows haltRows 1 _ _ = halt.geometricMixtureRows haltRows haltRows α _ _; rw [hgm, hgm]
theorem hms (R : Unit) : DerivationLaw.mass (halt.rowsLaw haltRows haltRows_proper) R = 1 := haltRows_mass R
theorem hss : halt.strataSum haltRows () (DerivationLaw.nodeCount haltTree) 1 ≠ 0 := by
  unfold Skeleton.strataSum
  rw [tsum_eq_single haltTree fun b hb => absurd (E5.hde b _) hb, if_pos rfl, E5.htp]; simp
theorem hq1 : HasSum (fun _ : halt.Derivation () => (1:ℝ)) 1 := E5.hs1 _
theorem hq0 (τ : halt.Derivation ()) : (0:ℝ) ≤ (fun _ => 1 : halt.Derivation () → ℝ) τ := zero_le_one
theorem hnc1 : DerivationLaw.nodeCount haltTree = 1 := by simp [haltTree, DerivationLaw.nodeCount]
theorem hq2 : HasSum (fun τ : halt.Derivation () => (1:ℝ) * (DerivationLaw.nodeCount τ : ℝ)) (halt.chargedLfp halt.unitCharge halt.equalShares ()) := by
  have h := E5.hs1 fun τ => (1:ℝ) * (DerivationLaw.nodeCount τ : ℝ)
  rw [show halt.chargedLfp halt.unitCharge halt.equalShares () = 1 from congrFun E5.hlf ()]
  convert h using 1; rw [hnc1]; simp
theorem hq3 : HasSum (fun τ : halt.Derivation () => (1:ℝ) * Skeleton.Derivation.pathStat (E5.o : halt.ProdFun) τ) (halt.minDerivationCharge E5.o ()) := by
  have h := E5.hs1 fun τ => (1:ℝ) * Skeleton.Derivation.pathStat (E5.o : halt.ProdFun) τ
  convert h using 1; unfold Skeleton.minDerivationCharge; rw [ciInf_unique, one_mul]; exact congrArg _ (E5.hde _ _)
theorem hq4 : HasSum (fun τ : halt.Derivation () => (1:ℝ) * Skeleton.Derivation.pathStat (E5.o : halt.ProdFun) τ) (⨆ σ : halt.Derivation (), Skeleton.Derivation.pathStat (E5.o : halt.ProdFun) σ) := by
  have h := E5.hs1 fun τ => (1:ℝ) * Skeleton.Derivation.pathStat (E5.o : halt.ProdFun) τ
  convert h using 1; rw [ciSup_unique, one_mul]; exact congrArg _ (E5.hde _ _)
theorem had : halt.IsAdmissibleGrammar () E5.o := ⟨E5.hpre, E5.hP _, fun _ _ _ => one_pos⟩
theorem hen1 (S : Set (halt.Derivation ())) : S.encard ≤ 1 := Set.encard_le_one_iff.2 fun a b _ _ => E5.hde a b
theorem hcd (n : ℕ) (S : Set (halt.Derivation ())) : S.encard ≤ ((1 * (n + 1) ^ 0 : ℕ) : ℕ∞) := by simpa using hen1 S
theorem hcs (ε : ℝ) (hε : 0 < ε) (n : ℕ) (S : Set (halt.Derivation ())) : ((S.encard : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (1 * Real.exp (ε * n)) := by
  refine le_trans (b := ((1 : ℕ∞) : ℝ≥0∞)) (ENat.toENNReal_le.2 (hen1 S)) ?_
  rw [one_mul, ENat.toENNReal_one, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
theorem hwt : ∀ (R : Unit) (p : halt.Production R), (2:ℝ) * haltRows R p ^ (1:ℝ) ≤ (fun _ _ => 2 : halt.ProdFun) R p := fun R p => by rw [E5.hr1]; norm_num
theorem hwo (R : Unit) : DerivationLaw.weightedTreeOp halt (fun _ _ => 2) (fun _ => 2) R ≤ (fun _ => 2 : Unit → ℝ) R := by
  have : DerivationLaw.weightedTreeOp halt (fun _ _ => 2) (fun _ => 2) R = 2 := by unfold DerivationLaw.weightedTreeOp; simp
  exact this.le
theorem hdE : halt.discoveryExponent haltRows () < 1 := PricedDiscoveryLaw.discoveryExponent_lt_one E5.hdr _
def hmk : halt.MarkedDerivation () := ⟨haltTree, .root _⟩
theorem hkr : (() : Unit) ∈ halt.reachSet () := dnm _ _
theorem hcg (γ : (Condensation.cutGraph halt).ProdFun) (h : γ = fun _ _ => 1) : (Condensation.cutGraph halt).IsPositiveCharge γ := by subst h; exact fun _ _ => one_pos
theorem hEn (A : halt.ProdFun) (hA : ∀ R p, A R p = 1) (lo hi : halt.ProdFun) (h1 : ∀ R p, lo R p = 1) (h2 : ∀ R p, hi R p = 1) : 0 < Skeleton.chargeEndLo lo hi () A := by
  have h : ∀ Q : halt.ProdFun, halt.treeLawVisitation Q () () = 1 := fun Q => by
    unfold Skeleton.treeLawVisitation; rw [E5.mm0]; simp only [Matrix.neumannSolve, Matrix.transpose_zero]
    simp
    rw [tsum_eq_single 0 fun k hk => by rw [zero_pow hk]; rfl]; simp
  unfold Skeleton.chargeEndLo; simp only [hA, h1, h2]
  simp [encloseLo, h]
theorem hlo1 (R p) : E5.hp.rowLo u1 u1 R p = 1 := by simp [Skeleton.PricedGrammar.rowLo, Skeleton.prodChargeFun, Skeleton.prodCharge, E5.n1]
theorem hhi1 (R p) : E5.hp.rowHi u1 u1 R p = 1 := by simp [Skeleton.PricedGrammar.rowHi, Skeleton.prodChargeFun, Skeleton.prodCharge, E5.n1]
theorem clo1 (R p) : Skeleton.PricedGrammar.rowLo E5.cp u1 u1 R p = 1 := by
  have : (Condensation.cutGraph halt).n R = 1 := E5.n1 _ R
  simp [Skeleton.PricedGrammar.rowLo, Skeleton.prodChargeFun, Skeleton.prodCharge, this, Condensation.cutGraph]
  exact this
theorem chi1 (R p) : Skeleton.PricedGrammar.rowHi E5.cp u1 u1 R p = 1 := by
  have : (Condensation.cutGraph halt).n R = 1 := E5.n1 _ R
  simp [Skeleton.PricedGrammar.rowHi, Skeleton.prodChargeFun, Skeleton.prodCharge, this, Condensation.cutGraph]
  change 1 ≤ (((Condensation.cutGraph halt).n R : ℕ) : ℝ)⁻¹; rw [this]; simp
/- self loop -/
theorem rpr (β : ℝ) : B8.rs.pressure E5.rP.output () β = ((β * Real.log lam0 : ℝ) : EReal) := by
  have := RigidSelfLoopWitness.pressure_eq E5.rP β; rwa [E5.rP.pressure_eq ()] at this
theorem rrp : B8.rs.realPressure E5.rP.output () = fun β => β * Real.log lam0 := by
  funext β; have := RigidSelfLoopWitness.realPressure_eq E5.rP β; rwa [E5.rP.realPressure_eq ()] at this
theorem rnt (β : ℝ) : B8.rs.pressure E5.rP.output () β ≠ ⊥ ∧ B8.rs.pressure E5.rP.output () β ≠ ⊤ := by rw [rpr]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
theorem rhd (β : ℝ) : HasDerivAt (B8.rs.realPressure E5.rP.output ()) (Real.log lam0) β := by
  rw [rrp]; simpa using (hasDerivAt_id β).mul_const (Real.log lam0)
theorem rdd (β : ℝ) : HasDerivAt (deriv (B8.rs.realPressure E5.rP.output ())) 0 β := by
  rw [show deriv (B8.rs.realPressure E5.rP.output ()) = fun _ => Real.log lam0 from funext fun x => (rhd x).deriv]; exact hasDerivAt_const _ _
theorem rlc : ∃ C, B8.rs.IsLowestDominantComponent E5.rP.output () C 1 := Skeleton.exists_isLowestDominantComponent_of_isDrawnRows RigidSelfLoopWitness.skeleton_productive E5.rPd E5.rcy 1
def rC := rlc.choose
theorem rCh : B8.rs.IsLowestDominantComponent E5.rP.output () rC 1 := rlc.choose_spec
def rz : B8.rs.ProdFun := fun _ (p : Bool) => if p then 0 else 1
theorem rzp : B8.rs.IsProperLaw rz := ⟨fun _ p => by unfold rz; split_ifs <;> norm_num, fun R => by show ∑ p : Bool, rz R p = 1; simp [rz]⟩
theorem rzr : (B8.rs.meanMatrix rz).realRadius = 0 := by
  have : B8.rs.meanMatrix rz () () = 0 := by
    rw [Skeleton.meanMatrix_apply]; show ∑ p : Bool, rz () p * ((B8.rs.mult () p () : ℕ) : ℝ) = 0; simp [rz]
  rw [E5.urad _ this.ge, this]
theorem rfm (M : Finset (B8.rs.Derivation ())) : ∃ τ, τ ∉ M := haveI := E5.rif; Infinite.exists_notMem_finset M
theorem rll : ∀ R ∈ (Finset.univ : Finset Unit), ∀ p : B8.rs.Production R, ∑ S, B8.rs.mult R p S ≤ 1 := fun R _ (p : Bool) => by cases p <;> simp [RigidSelfLoopWitness.skeleton]
theorem rir : ∀ R ∈ (Finset.univ : Finset Unit), ∀ S ∈ (Finset.univ : Finset Unit), Condensation.ReachByStep B8.rs R S := fun R _ S _ => .single ⟨true, by simp⟩
/- charge inference -/
open StayExitInference in
def siw := stayExit_inference_witness (3/4) (by norm_num) (by norm_num)
theorem sie : B8.rs.inferenceRegion (StayExitInference.law (3/4)) = ∅ := Set.not_nonempty_iff_eq_empty.1 fun h => absurd (siw.2.2.2.2.1.1 h) (by norm_num)
theorem sir : 1 ≤ (B8.rs.selectionMatrix (StayExitInference.law (3/4)) fun _ => true).realRadius := by
  have h := siw.2.2.2.1 (fun _ => true) fun _ => rfl
  rw [E5.urad _ (by rw [h]; norm_num), h]; norm_num
/- tree -/
theorem tgh : 0 < tS.discoveryExponent E5.tG.output () := E5.tGp
theorem tg1 : tS.discoveryExponent E5.tG.output () < 1 := PricedDiscoveryLaw.discoveryExponent_lt_one E5.tGd _
def tmd : ℝ := (tS.discoveryExponent E5.tG.output () + 1) / 2
theorem tm1 : tS.discoveryExponent E5.tG.output () < tmd := by unfold tmd; linarith [tg1]
theorem tm2 : tmd < 1 := by unfold tmd; linarith [tg1]
theorem tsz : BranchingGap.sizeTransform tS (fun R p => E5.tG.output R p ^ (1:ℝ)) 1 () ≠ ⊤ := by
  simp only [Real.rpow_one]
  have h : BranchingGap.sizeTransform tS E5.tG.output 1 () = tS.poweredSum E5.tG.output 1 () := by unfold BranchingGap.sizeTransform Skeleton.poweredSum; simp
  rw [h]; rw [PricedGrammars.BatchCollision.poweredSum_one_eq_one E5.tGd]; exact ENNReal.one_ne_top
def cC : ℝ := Real.log (25 / 16) / Real.log (3 / 2)
theorem ctop {α : ℝ} (h : cC < α) : tS.twoLawPoweredSum E5.tP.output E5.tQ.output α () = ⊤ :=
  CriticalEndpointWitness.twoLawPoweredSum_eq_top_of_lt E5.tPo.1 E5.tPo.2 E5.tQo.1 E5.tQo.2 (not_le.1 fun h' => absurd ((CriticalEndpointWitness.four_mul_weights_le_one_iff α).1 h') (not_le.2 h))
theorem cfin : tS.twoLawPoweredSum E5.tP.output E5.tQ.output cC () ≠ ⊤ :=
  CriticalEndpointWitness.twoLawPoweredSum_ne_top_of_le E5.tPo.1 E5.tPo.2 E5.tQo.1 E5.tQo.2 CriticalEndpointWitness.four_mul_weights_criticalOrder.le
theorem cfr : cC ∈ frontier {α : ℝ | tS.twoLawPoweredSum E5.tP.output E5.tQ.output α () ≠ ⊤} := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure cfin, ?_⟩
  refine closure_mono (s := Set.Ioi cC) (fun α h => ?_) (by rw [closure_Ioi]; exact Set.self_mem_Ici)
  exact fun h' => h' (ctop h)
theorem c1 : 1 < cC := by have := CriticalEndpointWitness.criticalOrder_bounds.1; unfold cC; linarith
theorem tPM : tS.IsMaskPricingFrom () E5.tP.output := ⟨E5.tK, fun R _ => by
    cases R; exact .step ⟨false, Finset.mem_univ _⟩ fun S h => absurd (show tS.mult () false S = 0 from BranchingDivergence.treeSkeleton_mult false) h, E5.tP.charge, E5.tP.charge_pos, E5.tm, E5.tmS, E5.tP.output_isProperLaw, E5.tP.isSubcriticalLaw_output, fun R _ p => E5.fml E5.tP E5.tK (fun _ => rfl) R p⟩
theorem tkr (h) : (() : Unit) ∈ tS.keptReachSet (tS.supportMask E5.tP.output) () h := (Skeleton.mem_keptReachSet _ _ h).2 .refl
theorem tik (K : ∀ R, Finset (tS.Production R)) (h) : (tS.restrictToKept K () h).IsPositiveCharge (fun _ _ => 1) := fun _ _ => one_pos
abbrev ti (i : Fin 2) : (S : Unit) × Fin (tS.mult () (true : Bool) S) := ⟨(), Fin.cast (by simp) i⟩
theorem tij : ti 0 ≠ ti 1 := fun h => by have := congrArg (fun x => ((x.2 : Fin _) : ℕ)) h; simp [ti] at this
theorem tdf : ∃ R ∈ tS.reachSet (), ∃ q, E5.tP.output R q ≠ E5.tQ.output R q := ⟨(), dnm _ _, true, by rw [E5.tPo.1, E5.tQo.1]; norm_num⟩
theorem tpb (β : ℝ) : tS.pressure E5.tG.output () β ≠ ⊥ ∧ tS.pressure E5.tG.output () β ≠ ⊤ := by
  rw [Skeleton.pressure_eq_coe_realPressure_of_infinite E5.tprod (fun R p => E5.tG.output_pos R p) E5.tif]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
theorem tlc : ∃ C, tS.IsLowestDominantComponent E5.tG.output () C 1 := Skeleton.exists_isLowestDominantComponent_of_isDrawnRows E5.tprod E5.tGd E5.tcyb 1
def tC := tlc.choose
theorem tCh : tS.IsLowestDominantComponent E5.tG.output () tC 1 := tlc.choose_spec
def wpm : tS.ProdFun := fun _ (p : Bool) => if p then 2 else 0
theorem wpc : tS.IsClosedShare wpm := ⟨fun _ p => by unfold wpm; split_ifs <;> norm_num, fun R => by
  show ∑ p : Bool, wpm R p = ((tS.n R : ℕ) : ℝ); rw [show tS.n R = 2 from rfl]; simp [wpm]⟩
def wpt (t : ℕ) : tS.ProdFun := fun R p => wpm R p + 1 / ((t:ℝ) + 1)
theorem wpp (t : ℕ) : tS.IsUnnormalizedShares (wpt t) := fun R p => add_pos_of_nonneg_of_pos (wpc.1 R p) (by positivity)
theorem wpl : Tendsto wpt atTop (𝓝 wpm) := by
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  simpa [wpt] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (wpm R p)
theorem wpn : ¬ (tS.maskSub wpc.support).Productive := fun h => by
  have key : ∀ R, ¬ (tS.maskSub wpc.support).IsProductive R := fun R hR => by
    induction hR with
    | step p _ ih =>
      obtain ⟨(p : Bool), hp⟩ := p
      have h2 : (0:ℝ) < wpm () p := (Finset.mem_filter.1 hp).2
      cases p with
      | false => simp [wpm] at h2
      | true => exact ih () (by show tS.mult () true () ≠ 0; simp)
  exact key () (h ())
def wo : tS.ProdFun := fun _ _ => 1
theorem woc : tS.IsClosedShare wo := ⟨fun _ _ => zero_le_one, (share_one tS).2⟩
theorem wop : (tS.maskSub woc.support).Productive := fun R => .step ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, one_pos⟩⟩ fun S h => absurd (show tS.mult () false S = 0 from BranchingDivergence.treeSkeleton_mult false) h
/- bh -/
theorem bca : bh.IsPositiveCharge E5.o := charge_one _
theorem bct : (Condensation.cutGraph bh).Productive := fun R => .step E5.b1 fun S h => by
  exfalso; apply h; simp [Condensation.cutGraph]
def bcp : bh.CutPricing := pricedOne (Condensation.cutGraph bh) bct
theorem bwt : bh.chargeCensus E5.o (Real.log 2) () ≠ ⊤ := by rw [E5.chL]; exact ENNReal.one_ne_top
theorem brr : 0 < (bh.meanMatrix subRows).realRadius := by
  rw [E5.urad]
  · rw [Skeleton.meanMatrix_apply]; show 0 < ∑ p : Fin 2, subRows () p * ((bh.mult () p () : ℕ) : ℝ)
    rw [Fin.sum_univ_two]; have := subRows_positive () (0 : Fin 2); simp; exact this
  · rw [Skeleton.meanMatrix_apply]; exact Finset.sum_nonneg fun p _ => mul_nonneg (subRows_proper.1 _ p) (Nat.cast_nonneg _)
theorem crq : 0 < bh.extinctionVector critRows () := critRows_extinction_pos ()
theorem crc : 1 ≤ bh.criticalHeight critRows () := critRows_criticalHeight_pos _
theorem cun {u : Unit → ℝ} (h : bh.IsLeftPerronVector critRows u) : u () ≠ 0 := fun h' => h.2.1 (funext fun _ => h')
/- swap pair -/
def sw : ResidueConstantsWitness.swapPair.Derivation 0 := .node (1 : Fin 2) fun S i => (Fin.cast (show (if ((1 : Fin 2) : ℕ) = 0 ∧ S ≠ 0 then 1 else 0) = 0 from if_neg (by simp)) i).elim0
theorem swh : 0 < DerivationLaw.height sw := by unfold sw; simp [DerivationLaw.height]
theorem hsw (Q : halt.ProdFun) : ENNReal.ofReal 1 < halt.sizeWall Q () := by rw [E5.hsw]; exact ENNReal.ofReal_lt_top
theorem hx0 : 0 < halt.extinctionVector haltRows () := (extinctionVector_pos_iff_isMaskProductive haltRows_proper).2 (.step (Classical.arbitrary _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, haltRows_positive _ _⟩) fun _ h => absurd rfl h)
theorem hks (h) : (halt.restrictToKept (halt.supportMask haltRows) () h).IsSubcriticalLaw (halt.keptConditionedRows haltRows (halt.supportMask haltRows) () h) := by
  refine (Matrix.realRadius_lt_one_iff _).1 ?_
  have : (halt.restrictToKept (halt.supportMask haltRows) () h).meanMatrix (halt.keptConditionedRows haltRows (halt.supportMask haltRows) () h) = 0 := by
    ext R S; rw [Skeleton.meanMatrix_apply]; exact Finset.sum_eq_zero fun p _ => by
      rw [show (halt.restrictToKept (halt.supportMask haltRows) () h).mult R p S = 0 from rfl]; simp
  rw [this]; unfold Matrix.realRadius; rw [Matrix.spectralRadius_zero_map_ofReal]; simp
theorem hmM {M : Finset (halt.Derivation ())} {X : Prop} (h : M.Nonempty ∧ X) : haltTree ∈ M := by obtain ⟨⟨x, hx⟩, _⟩ := h; rwa [E5.hde x haltTree] at hx
/- two stays -/
abbrev sS := SlopeGapWitness.skeleton
theorem sGx : ∃ P : sS.PricedGrammar, P.charge = (fun _ _ => 1) ∧ P.output = SlopeGapWitness.rows := Skeleton.exists_pricedGrammar_charge_output SlopeGapWitness.skeleton_productive (fun _ _ => one_pos) SlopeGapWitness.rows_law.1 SlopeGapWitness.rows_pos SlopeGapWitness.rows_law.2
def sG : sS.PricedGrammar := sGx.choose
theorem sGo : sG.output = SlopeGapWitness.rows := sGx.choose_spec.2
theorem sGd : sS.IsDrawnRows sG.output := priced_drawn _ sG
def gg (β : ℝ) : ℝ := (3/5:ℝ)^β + (3/10:ℝ)^β
def la : ℝ := Real.log (3/5)
def lb : ℝ := Real.log (3/10)
def g1 (β : ℝ) : ℝ := (3/5:ℝ)^β * la + (3/10:ℝ)^β * lb
def g2 (β : ℝ) : ℝ := (3/5:ℝ)^β * la * la + (3/10:ℝ)^β * lb * lb
theorem gp (β : ℝ) : 0 < gg β := by unfold gg; positivity
theorem gd1 (β : ℝ) : HasDerivAt gg (g1 β) β := (Real.hasStrictDerivAt_const_rpow (by norm_num) β).hasDerivAt.add (Real.hasStrictDerivAt_const_rpow (by norm_num) β).hasDerivAt
theorem gd2 (β : ℝ) : HasDerivAt g1 (g2 β) β := ((Real.hasStrictDerivAt_const_rpow (a := 3/5) (by norm_num) β).hasDerivAt.mul_const la).add ((Real.hasStrictDerivAt_const_rpow (a := 3/10) (by norm_num) β).hasDerivAt.mul_const lb)
theorem srp : sS.realPressure sG.output () = fun β => Real.log (gg β) := by
  funext β
  have := SlopeGapWitness.realPressure_eq sG (fun p => by rw [sGo]; rfl) β
  rw [sG.realPressure_eq ()] at this; rw [this]
  unfold InformationTheory.EntropyRate.logRateSum; rw [SlopeGapWitness.gradedSum_rates]; rfl
theorem shd (β : ℝ) : HasDerivAt (sS.realPressure sG.output ()) (g1 β / gg β) β := by rw [srp]; exact (gd1 β).log (gp β).ne'
theorem shd2 (β : ℝ) : HasDerivAt (fun β => g1 β / gg β) ((g2 β * gg β - g1 β * g1 β) / gg β ^ 2) β := (gd2 β).div (gd1 β) (gp β).ne'
theorem srf : Refs sS () () := ⟨(0 : Fin 3), by simp⟩
theorem scy : ¬ Condensation.IsAcyclicBelow sS () := fun h => (h () (E5.dn _ _)).2 srf
theorem sif : Infinite (sS.Derivation ()) := DerivationCount.infinite_derivation_of_cyclic ((absorbing_iff_productive _).2 SlopeGapWitness.skeleton_productive) ⟨(), .single srf, .single srf⟩
theorem spb (β : ℝ) : sS.pressure sG.output () β ≠ ⊥ ∧ sS.pressure sG.output () β ≠ ⊤ := by
  rw [Skeleton.pressure_eq_coe_realPressure_of_infinite SlopeGapWitness.skeleton_productive (fun R p => sG.output_pos R p) sif]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
abbrev Ic : Set ℝ := Set.Ico (1:ℝ) (1+1)
theorem Icu {x : ℝ} (h : x ∈ Ic) : UniqueDiffWithinAt ℝ Ic x := uniqueDiffOn_Ico _ _ x h
theorem Ic1 : (1:ℝ) ∈ Ic := by constructor <;> norm_num
theorem sdw {x : ℝ} (h : x ∈ Ic) : derivWithin (sS.realPressure sG.output ()) Ic x = g1 x / gg x := (shd x).hasDerivWithinAt.derivWithin (Icu h)
theorem sdo : DifferentiableOn ℝ (sS.realPressure sG.output ()) Ic := fun x _ => (shd x).differentiableAt.differentiableWithinAt
theorem sdh {x : ℝ} (h : x ∈ Ic) : HasDerivWithinAt (derivWithin (sS.realPressure sG.output ()) Ic) ((g2 x * gg x - g1 x * g1 x) / gg x ^ 2) Ic x := (shd2 x).hasDerivWithinAt.congr (fun _ hy => sdw hy) (sdw h)
theorem sdo2 : DifferentiableOn ℝ (derivWithin (sS.realPressure sG.output ()) Ic) Ic := fun _ h => (sdh h).differentiableWithinAt
theorem sd2 {x : ℝ} (h : x ∈ Ic) : derivWithin (derivWithin (sS.realPressure sG.output ()) Ic) Ic x = (g2 x * gg x - g1 x * g1 x) / gg x ^ 2 := (sdh h).derivWithin (Icu h)
theorem lab : lb < la := Real.log_lt_log (by norm_num) (by norm_num)
theorem sps : 0 < derivWithin (derivWithin (sS.realPressure sG.output ()) Ic) Ic 1 := by
  rw [sd2 Ic1]; refine div_pos ?_ (pow_pos (gp _) 2)
  have h : g2 1 * gg 1 - g1 1 * g1 1 = (3/5) * (3/10) * (la - lb)^2 := by unfold g2 gg g1; simp only [Real.rpow_one]; ring
  rw [h]; have := sub_pos.2 lab; positivity
theorem sct : ContinuousWithinAt (derivWithin (derivWithin (sS.realPressure sG.output ()) Ic) Ic) Ic 1 := by
  have hg2 : Continuous g2 := by
    unfold g2; exact (((Real.continuous_const_rpow (by norm_num)).mul continuous_const).mul continuous_const).add (((Real.continuous_const_rpow (by norm_num)).mul continuous_const).mul continuous_const)
  have hg1 : Continuous g1 := continuous_iff_continuousAt.2 fun x => (gd2 x).continuousAt
  have hg : Continuous gg := continuous_iff_continuousAt.2 fun x => (gd1 x).continuousAt
  have : Continuous fun x => (g2 x * gg x - g1 x * g1 x) / gg x ^ 2 := ((hg2.mul hg).sub (hg1.mul hg1)).div (hg.pow 2) fun x => pow_ne_zero 2 (gp x).ne'
  exact this.continuousWithinAt.congr (fun _ hy => sd2 hy) (sd2 Ic1)
theorem sgr : 0 < sS.censusGrowth sG.output () := by
  rw [sS.censusGrowth_eq sG.output (), Skeleton.pressure_eq_coe_realPressure_of_infinite SlopeGapWitness.skeleton_productive (fun R p => sG.output_pos R p) sif, srp]
  have : gg 0 = 2 := by unfold gg; simp; norm_num
  show ((0:ℝ) : EReal) < ((Real.log (gg 0) : ℝ) : EReal)
  rw [this]; exact EReal.coe_lt_coe_iff.2 (Real.log_pos one_lt_two)
theorem sd0 : 0 < sS.discoveryExponent sG.output () := haveI : Nonempty ((R : Unit) × sS.Production R) := ⟨⟨(), (0 : Fin 3)⟩⟩; (discoveryExponent_root sGd sgr scy).1
theorem sd1 : sS.discoveryExponent sG.output () < 1 := PricedDiscoveryLaw.discoveryExponent_lt_one sGd _
theorem rsu : ∀ᶠ β in 𝓝[Set.Iic 1] (1:ℝ), B8.rs.realPressure E5.rP.output () β = Finset.univ.sup' (Finset.univ_nonempty (α := Fin (0+1))) fun i => (fun _ : Fin (0+1) => B8.rs.realPressure E5.rP.output ()) i β := .of_forall fun β => by simp
/- a two-step renewal limit -/
structure RD where
  p : ℝ
  q : ℝ
  A : ℝ
  B : ℝ
  th : ℝ
  c0 : ℝ
  N : ℝ → ℝ
  hp : 0 < p
  hq : 0 < q
  hpq : p + q = 1
  hA : 0 < A
  hB : 0 < B
  hth : 0 < th
  hc0 : 0 < c0
  eA : Real.exp (-(th * A)) = p
  eB : Real.exp (-(th * B)) = q
  hirr : Irrational (A / B)
  mono : Monotone N
  neg : ∀ t < 0, N t = 0
  rec' : ∀ t, N t = (if c0 ≤ t then 1 else 0) + N (t - A) + N (t - B)
namespace RD
variable (D : RD)
def h (t : ℝ) : ℝ := Real.exp (-(D.th * t)) * D.N t
def r (t : ℝ) : ℝ := Real.exp (-(D.th * t)) * (if D.c0 ≤ t then 1 else 0)
theorem Nnn (t : ℝ) : 0 ≤ D.N t := by
  rcases lt_or_ge t 0 with ht | ht
  · exact (D.neg t ht).ge
  · rw [← D.neg (-1) (by norm_num)]; exact D.mono (by linarith)
theorem hnn (t : ℝ) : 0 ≤ D.h t := mul_nonneg (Real.exp_pos _).le (D.Nnn t)
theorem hneg (t : ℝ) (ht : t < 0) : D.h t = 0 := by unfold h; rw [D.neg t ht, mul_zero]
theorem hrec (t : ℝ) : D.h t = D.r t + D.p * D.h (t - D.A) + D.q * D.h (t - D.B) := by
  unfold h r; rw [D.rec' t, ← D.eA, ← D.eB]
  have e1 : Real.exp (-(D.th * D.A)) * (Real.exp (-(D.th * (t - D.A))) * D.N (t - D.A)) = Real.exp (-(D.th * t)) * D.N (t - D.A) := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(D.th * D.B)) * (Real.exp (-(D.th * (t - D.B))) * D.N (t - D.B)) = Real.exp (-(D.th * t)) * D.N (t - D.B) := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [e1, e2]; ring
theorem hmo {s t : ℝ} (hst : s ≤ t) : Real.exp (-(D.th * (t - s))) * D.h s ≤ D.h t := by
  unfold h; rw [← mul_assoc, ← Real.exp_add, show -(D.th * (t - s)) + -(D.th * s) = -(D.th * t) by ring]
  exact mul_le_mul_of_nonneg_left (D.mono hst) (Real.exp_pos _).le
theorem hint (a b : ℝ) : IntervalIntegrable D.h volume a b := by
  refine (D.mono.intervalIntegrable (a := a) (b := b)).continuousOn_mul ?_
  exact (by fun_prop : Continuous fun t => Real.exp (-(D.th * t))).continuousOn
theorem hintA (A a b : ℝ) : IntervalIntegrable (fun t => D.h (t - A)) volume a b := by
  have := (D.hint (a - A) (b - A)).comp_sub_right A; simpa using this
theorem rint (a b : ℝ) : IntervalIntegrable D.r volume a b := by
  have : D.r = fun t => D.h t - D.p * D.h (t - D.A) - D.q * D.h (t - D.B) := by funext t; have := D.hrec t; linarith
  rw [this]; exact ((D.hint a b).sub ((D.hintA _ a b).const_mul _)).sub ((D.hintA _ a b).const_mul _)
def F (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, D.h u
def J (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, D.r u
theorem Fneg (t : ℝ) (ht : t ≤ 0) : D.F t = 0 := by
  unfold F; rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => D.hneg u hu.2
theorem Fsh (A t : ℝ) (hA : 0 < A) : ∫ u in (0:ℝ)..t, D.h (u - A) = D.F (t - A) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u => D.h u) A]
  have := intervalIntegral.integral_add_adjacent_intervals (D.hint (0 - A) 0) (D.hint 0 (t - A))
  rw [← this, intervalIntegral.integral_symm, show ∫ u in (0:ℝ)..(0-A), D.h u = D.F (0 - A) from rfl, D.Fneg _ (by linarith)]; simp [F]
theorem JF (t : ℝ) : D.J t = D.p * (D.F t - D.F (t - D.A)) + D.q * (D.F t - D.F (t - D.B)) := by
  have h1 : D.F t = D.J t + D.p * D.F (t - D.A) + D.q * D.F (t - D.B) := by
    rw [← D.Fsh _ t D.hA, ← D.Fsh _ t D.hB, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    unfold F J
    rw [← intervalIntegral.integral_add (D.rint _ _) ((D.hintA _ _ _).const_mul _), ← intervalIntegral.integral_add ((D.rint _ _).add ((D.hintA _ _ _).const_mul _)) ((D.hintA _ _ _).const_mul _)]
    exact intervalIntegral.integral_congr fun u _ => D.hrec u
  have := D.hpq
  have h2 : D.F t = D.p * D.F t + D.q * D.F t := by rw [← add_mul, this, one_mul]
  linarith
theorem Fd (a b : ℝ) : D.F b - D.F a = ∫ u in a..b, D.h u := by
  unfold F; rw [intervalIntegral.integral_interval_sub_left (D.hint _ _) (D.hint _ _)]
def kap : ℝ := D.p * D.A + D.q * D.B
theorem kpos : 0 < D.kap := add_pos (mul_pos D.hp D.hA) (mul_pos D.hq D.hB)
theorem Flo {a b c : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Set.Icc a b, c ≤ D.h u) : (b - a) * c ≤ D.F b - D.F a := by
  rw [D.Fd]; have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := c)) (D.hint a b) h; simpa using this
theorem Fhi {a b c : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Set.Icc a b, D.h u ≤ c) : D.F b - D.F a ≤ (b - a) * c := by
  rw [D.Fd]; have := intervalIntegral.integral_mono_on hab (D.hint a b) (intervalIntegrable_const (c := c)) h; simpa using this
theorem Jlo {K s c : ℝ} (hK : D.A ≤ K) (hK' : D.B ≤ K) (h : ∀ u ∈ Set.Icc (s - K) s, c ≤ D.h u) : D.kap * c ≤ D.J s := by
  rw [D.JF]
  have h1 := D.Flo (a := s - D.A) (b := s) (c := c) (by linarith [D.hA]) fun u hu => h u ⟨by linarith [hu.1], hu.2⟩
  have h2 := D.Flo (a := s - D.B) (b := s) (c := c) (by linarith [D.hB]) fun u hu => h u ⟨by linarith [hu.1], hu.2⟩
  have := mul_le_mul_of_nonneg_left h1 D.hp.le; have := mul_le_mul_of_nonneg_left h2 D.hq.le
  unfold kap; nlinarith
theorem Jhi {K s c : ℝ} (hK : D.A ≤ K) (hK' : D.B ≤ K) (h : ∀ u ∈ Set.Icc (s - K) s, D.h u ≤ c) : D.J s ≤ D.kap * c := by
  rw [D.JF]
  have h1 := D.Fhi (a := s - D.A) (b := s) (c := c) (by linarith [D.hA]) fun u hu => h u ⟨by linarith [hu.1], hu.2⟩
  have h2 := D.Fhi (a := s - D.B) (b := s) (c := c) (by linarith [D.hB]) fun u hu => h u ⟨by linarith [hu.1], hu.2⟩
  have := mul_le_mul_of_nonneg_left h1 D.hp.le; have := mul_le_mul_of_nonneg_left h2 D.hq.le
  unfold kap; nlinarith
theorem rnn (t : ℝ) : 0 ≤ D.r t := by unfold r; split_ifs <;> positivity
theorem rle (t : ℝ) : D.r t ≤ Real.exp (-(D.th * t)) := by unfold r; split_ifs <;> simp [(Real.exp_pos _).le]
theorem Jmono : Monotone D.J := fun a b hab => by
  have : D.J b - D.J a = ∫ u in a..b, D.r u := by unfold J; rw [intervalIntegral.integral_interval_sub_left (D.rint _ _) (D.rint _ _)]
  have h2 : 0 ≤ ∫ u in a..b, D.r u := intervalIntegral.integral_nonneg hab fun u _ => D.rnn u
  linarith
theorem Jbd (t : ℝ) : D.J t ≤ 1 / D.th := by
  have key : ∀ t : ℝ, 0 ≤ t → D.J t ≤ 1 / D.th := fun t ht => by
    have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun u => -(1 / D.th) * Real.exp (-(D.th * u))) (Real.exp (-(D.th * x))) x := fun x _ => by
      have h1 : HasDerivAt (fun u : ℝ => -(D.th * u)) (-(D.th * 1)) x := ((hasDerivAt_id x).const_mul D.th).neg
      have := (h1.exp).const_mul (-(1 / D.th))
      refine this.congr_deriv ?_; have h2 := D.hth.ne'; rw [mul_one, show -(1 / D.th) * (Real.exp (-(D.th * x)) * -D.th) = Real.exp (-(D.th * x)) * (1 / D.th * D.th) by ring, one_div_mul_cancel h2, mul_one]
    have hi : IntervalIntegrable (fun u => Real.exp (-(D.th * u))) volume 0 t := (by fun_prop : Continuous fun u => Real.exp (-(D.th * u))).intervalIntegrable _ _
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have h2 : D.J t ≤ ∫ u in (0:ℝ)..t, Real.exp (-(D.th * u)) := intervalIntegral.integral_mono_on ht (D.rint _ _) hi fun u _ => D.rle u
    refine h2.trans ?_
    rw [h1]; have := mul_pos (one_div_pos.2 D.hth) (Real.exp_pos (-(D.th * t))); simp only [mul_zero, neg_zero, Real.exp_zero]; linarith
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · exact (D.Jmono ht).trans (key 0 le_rfl)
def R : ℝ := ⨆ t, D.J t
theorem Jbdd : BddAbove (Set.range D.J) := ⟨1 / D.th, by rintro _ ⟨t, rfl⟩; exact D.Jbd t⟩
theorem Jlim : Tendsto D.J atTop (𝓝 D.R) := tendsto_atTop_ciSup D.Jmono D.Jbdd
theorem JR (t : ℝ) : D.J t ≤ D.R := le_ciSup D.Jbdd t
theorem Rpos : 0 < D.R := by
  refine lt_of_lt_of_le ?_ (D.JR (D.c0 + 1))
  have e : D.J (D.c0 + 1) = D.J D.c0 + ∫ u in D.c0..(D.c0+1), D.r u := by unfold J; rw [intervalIntegral.integral_add_adjacent_intervals (D.rint _ _) (D.rint _ _)]
  have h1 : 0 ≤ D.J D.c0 := by unfold J; exact intervalIntegral.integral_nonneg D.hc0.le fun u _ => D.rnn u
  have h2 := intervalIntegral.integral_mono_on (a := D.c0) (b := D.c0 + 1) (by linarith) (intervalIntegrable_const (c := Real.exp (-(D.th * (D.c0+1))))) (D.rint _ _) fun u hu => by
    unfold r; rw [if_pos hu.1, mul_one]; exact Real.exp_le_exp.2 (by nlinarith [hu.2, D.hth])
  have h3 := Real.exp_pos (-(D.th * (D.c0+1)))
  simp at h2; rw [e]; simp; linarith
def dl : ℝ := min D.A D.B
theorem dlp : 0 < D.dl := lt_min D.hA D.hB
def Cb : ℝ := D.R / (D.dl * Real.exp (-(D.th * D.dl)))
theorem hbd (t : ℝ) : D.h t ≤ D.Cb := by
  unfold Cb; rw [le_div_iff₀ (mul_pos D.dlp (Real.exp_pos _))]
  have key : D.dl * (Real.exp (-(D.th * D.dl)) * D.h t) ≤ D.F (t + D.dl) - D.F t := by
    have := D.Flo (a := t) (b := t + D.dl) (c := Real.exp (-(D.th * D.dl)) * D.h t) (by linarith [D.dlp]) fun u hu => by
      refine le_trans ?_ (D.hmo hu.1); refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (D.hnn t); nlinarith [hu.2, D.hth]
    simpa using this
  have m1 : ∀ X, D.dl ≤ X → D.F (t + D.dl) - D.F t ≤ D.F (t + D.dl) - D.F (t + D.dl - X) := fun X hX => by
    have : 0 ≤ D.F t - D.F (t + D.dl - X) := by rw [D.Fd]; exact intervalIntegral.integral_nonneg (by linarith) fun u _ => D.hnn u
    linarith
  have h1 := mul_le_mul_of_nonneg_left (m1 _ (min_le_left _ _)) D.hp.le
  have h2 := mul_le_mul_of_nonneg_left (m1 _ (min_le_right _ _)) D.hq.le
  have h3 := D.JF (t + D.dl); have h4 := D.JR (t + D.dl); have h5 := D.hpq
  have h6 : D.F (t + D.dl) - D.F t = D.p * (D.F (t + D.dl) - D.F t) + D.q * (D.F (t + D.dl) - D.F t) := by rw [← add_mul, h5, one_mul]
  nlinarith
/- semigroup density -/
theorem sg1 {A B d : ℝ} (hA : 0 < A) (hB : 0 < B) (i j : ℕ) (hd : d = i * A - j * B) (hd0 : 0 < d) : ∃ L : ℝ, ∀ y, L ≤ y → ∃ a b : ℕ, y ≤ a * A + b * B ∧ a * A + b * B ≤ y + d := by
  obtain ⟨n, hn⟩ := exists_nat_ge (A / d)
  have hn' : A ≤ n * d := (div_le_iff₀ hd0).1 hn
  refine ⟨n * (j * B), fun y hy => ?_⟩
  set z := y - n * (j * B) with hz
  have hz0 : 0 ≤ z := by linarith
  set l := ⌊z / A⌋₊ with hl
  have hl1 : (l:ℝ) * A ≤ z := (le_div_iff₀ hA).1 (Nat.floor_le (div_nonneg hz0 hA.le))
  have hl2 : z < (l + 1) * A := (div_lt_iff₀ hA).1 (Nat.lt_floor_add_one _)
  set k := ⌈(z - l * A) / d⌉₊ with hk
  have hw : 0 ≤ (z - l * A) / d := div_nonneg (by linarith) hd0.le
  have hk1 : z - l * A ≤ k * d := (div_le_iff₀ hd0).1 (Nat.le_ceil _)
  have hk2 : (k:ℝ) * d < z - l * A + d := by
    have := Nat.ceil_lt_add_one hw
    have := mul_lt_mul_of_pos_right this hd0
    rwa [add_mul, div_mul_cancel₀ _ hd0.ne', one_mul] at this
  have hkn : k ≤ n := Nat.ceil_le.2 ((div_le_iff₀ hd0).2 (by linarith))
  refine ⟨l + k * i, (n - k) * j, ?_⟩
  have e : ((l + k * i : ℕ) : ℝ) * A + (((n - k) * j : ℕ) : ℝ) * B = n * (j * B) + l * A + k * d := by
    push_cast [Nat.cast_sub hkn]; rw [hd]; ring
  rw [e]; constructor <;> linarith
theorem dcl {A B : ℝ} (hB : 0 < B) (hi : Irrational (A / B)) : Dense ((AddSubgroup.closure ({A, B} : Set ℝ) : AddSubgroup ℝ) : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (AddSubgroup.closure ({A, B} : Set ℝ)) with h | ⟨a, ha⟩
  · exact h
  · exfalso
    have hA' : A ∈ AddSubgroup.closure ({a} : Set ℝ) := ha ▸ AddSubgroup.subset_closure (Or.inl rfl)
    have hB' : B ∈ AddSubgroup.closure ({a} : Set ℝ) := ha ▸ AddSubgroup.subset_closure (Or.inr rfl)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.1 hA'
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.1 hB'
    simp only [zsmul_eq_mul] at hm hn
    have ha0 : a ≠ 0 := fun h => by rw [h, mul_zero] at hn; exact hB.ne hn
    refine hi ⟨(m:ℚ) / n, ?_⟩
    rw [← hm, ← hn]; push_cast; rw [mul_div_mul_right _ _ ha0]
theorem sg {A B η : ℝ} (hA : 0 < A) (hB : 0 < B) (hi : Irrational (A / B)) (hη : 0 < η) : ∃ L : ℝ, ∀ y, L ≤ y → ∃ a b : ℕ, y ≤ a * A + b * B ∧ a * A + b * B ≤ y + η := by
  set ε := min η (min A B) with hε
  have hε0 : 0 < ε := lt_min hη (lt_min hA hB)
  obtain ⟨d, hd, hd0, hd1⟩ := (dcl hB hi).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 hε0)
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hd
  simp only [zsmul_eq_mul] at hmn
  have hdη : d ≤ η := hd1.le.trans (min_le_left _ _)
  have hdA : d < A := hd1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdB : d < B := hd1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_or_gt m 0 with hm | hm
  · have hn : 0 ≤ n := by
      by_contra h; have h := not_le.1 h
      have h1 : (m:ℝ) ≤ 0 := by exact_mod_cast hm
      have h2 : (n:ℝ) ≤ 0 := by exact_mod_cast h.le
      nlinarith
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hm)
    have hj' : (m:ℝ) = -(j:ℝ) := by have : ((-m : ℤ) : ℝ) = j := by rw [hj]; simp
                                    push_cast at this; linarith
    obtain ⟨L, h⟩ := sg1 hB hA i j (d := d) (by rw [← hmn, hj']; push_cast; ring) hd0
    exact ⟨L, fun y hy => by obtain ⟨a, b, h1, h2⟩ := h y hy; exact ⟨b, a, by linarith, by linarith⟩⟩
  · have hn : n ≤ 0 := by
      by_contra h; have h := not_le.1 h
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have h2 : (1:ℝ) ≤ n := by exact_mod_cast h
      nlinarith
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn)
    have hj' : (n:ℝ) = -(j:ℝ) := by have : ((-n : ℤ) : ℝ) = j := by rw [hj]; simp
                                    push_cast at this; linarith
    obtain ⟨L, h⟩ := sg1 hA hB i j (d := d) (by rw [← hmn, hj']; push_cast; ring) hd0
    exact ⟨L, fun y hy => by obtain ⟨a, b, h1, h2⟩ := h y hy; exact ⟨a, b, by linarith, by linarith⟩⟩
/- limits along an ultrafilter -/
theorem ush {U : Filter ℝ} (hU : U ≤ atTop) (x : ℝ) : Tendsto (fun t => t + x) U atTop := (tendsto_atTop_add_const_right atTop x tendsto_id).mono_left hU
theorem ulim (U : Ultrafilter ℝ) (x : ℝ) : ∃ g, Tendsto (fun t => D.h (t + x)) U (𝓝 g) := by
  obtain ⟨g, _, hg⟩ := (isCompact_Icc (a := (0:ℝ)) (b := D.Cb)).ultrafilter_le_nhds (U.map fun t => D.h (t + x)) (by
    rw [Filter.le_principal_iff]; exact Filter.mem_map.2 (Filter.univ_mem' fun t => ⟨D.hnn _, D.hbd _⟩))
  exact ⟨g, hg⟩
def g (U : Ultrafilter ℝ) (x : ℝ) : ℝ := (D.ulim U x).choose
theorem gl (U : Ultrafilter ℝ) (x : ℝ) : Tendsto (fun t => D.h (t + x)) U (𝓝 (D.g U x)) := (D.ulim U x).choose_spec
theorem gmo (U : Ultrafilter ℝ) {x y : ℝ} (h : x ≤ y) : Real.exp (-(D.th * (y - x))) * D.g U x ≤ D.g U y :=
  le_of_tendsto_of_tendsto' ((D.gl U x).const_mul _) (D.gl U y) fun t => by
    have := D.hmo (s := t + x) (t := t + y) (by linarith); rwa [show t + y - (t + x) = y - x by ring] at this
theorem grec {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) (x : ℝ) : D.g U x = D.p * D.g U (x - D.A) + D.q * D.g U (x - D.B) := by
  have h0 : Tendsto (fun t => D.r (t + x)) U (𝓝 0) := by
    refine squeeze_zero (fun t => D.rnn _) (fun t => D.rle _) ?_
    have : Tendsto (fun t => D.th * t) atTop atTop := tendsto_id.const_mul_atTop D.hth
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).comp (ush hU x)
  have h1 := (h0.add ((D.gl U (x - D.A)).const_mul D.p)).add ((D.gl U (x - D.B)).const_mul D.q)
  rw [zero_add] at h1
  refine tendsto_nhds_unique (D.gl U x) (h1.congr fun t => ?_)
  rw [D.hrec (t + x), show t + x - D.A = t + (x - D.A) by ring, show t + x - D.B = t + (x - D.B) by ring]
theorem gcl {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) (x : ℝ) : MapClusterPt (D.g U x) atTop D.h :=
  mapClusterPt_iff_ultrafilter.2 ⟨U.map fun t => t + x, ush hU x, D.gl U x⟩
/- the two extreme cluster values -/
theorem gmax {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) {M : ℝ} (hM : ∀ x, D.g U x ≤ M) (h0 : D.g U 0 = M) (i j : ℕ) : D.g U (-(i * D.A + j * D.B)) = M := by
  have st : ∀ x, D.g U x = M → D.g U (x - D.A) = M ∧ D.g U (x - D.B) = M := fun x hx => by
    have h := D.grec hU x; rw [hx] at h
    have h1 := hM (x - D.A); have h2 := hM (x - D.B); have h3 := D.hpq
    have h4 : M = D.p * M + D.q * M := by rw [← add_mul, h3, one_mul]
    have h5 := mul_le_mul_of_nonneg_left h1 D.hp.le; have h6 := mul_le_mul_of_nonneg_left h2 D.hq.le
    exact ⟨mul_left_cancel₀ D.hp.ne' (by linarith), mul_left_cancel₀ D.hq.ne' (by linarith)⟩
  have hi : ∀ i : ℕ, D.g U (-(i * D.A)) = M := fun i => by
    induction i with
    | zero => simpa using h0
    | succ n ih => have := (st _ ih).1; rwa [show -(n * D.A) - D.A = -(((n+1 : ℕ) : ℝ) * D.A) by push_cast; ring] at this
  induction j with
  | zero => simpa using hi i
  | succ n ih => have := (st _ ih).2; rwa [show -(i * D.A + n * D.B) - D.B = -(i * D.A + ((n+1 : ℕ) : ℝ) * D.B) by push_cast; ring] at this
theorem gmin {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) {M : ℝ} (hM : ∀ x, M ≤ D.g U x) (h0 : D.g U 0 = M) (i j : ℕ) : D.g U (-(i * D.A + j * D.B)) = M := by
  have st : ∀ x, D.g U x = M → D.g U (x - D.A) = M ∧ D.g U (x - D.B) = M := fun x hx => by
    have h := D.grec hU x; rw [hx] at h
    have h1 := hM (x - D.A); have h2 := hM (x - D.B); have h3 := D.hpq
    have h4 : M = D.p * M + D.q * M := by rw [← add_mul, h3, one_mul]
    have h5 := mul_le_mul_of_nonneg_left h1 D.hp.le; have h6 := mul_le_mul_of_nonneg_left h2 D.hq.le
    exact ⟨mul_left_cancel₀ D.hp.ne' (by linarith), mul_left_cancel₀ D.hq.ne' (by linarith)⟩
  have hi : ∀ i : ℕ, D.g U (-(i * D.A)) = M := fun i => by
    induction i with
    | zero => simpa using h0
    | succ n ih => have := (st _ ih).1; rwa [show -(n * D.A) - D.A = -(((n+1 : ℕ) : ℝ) * D.A) by push_cast; ring] at this
  induction j with
  | zero => simpa using hi i
  | succ n ih => have := (st _ ih).2; rwa [show -(i * D.A + n * D.B) - D.B = -(i * D.A + ((n+1 : ℕ) : ℝ) * D.B) by push_cast; ring] at this
def KK : ℝ := max D.A D.B
theorem KKp : 0 < D.KK := lt_max_of_lt_left D.hA
theorem lowW {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) {M : ℝ} (hM : ∀ x, D.g U x ≤ M) (h0 : D.g U 0 = M) {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : c < Real.exp (-(D.th * η)) * M) (hc0 : 0 ≤ c) : D.kap * (Real.exp (-(D.th * η)) * c) ≤ D.R := by
  obtain ⟨L, hL⟩ := sg D.hA D.hB D.hirr hη
  obtain ⟨n, hn⟩ := exists_nat_ge (D.KK / η)
  have hn' : D.KK ≤ n * η := (div_le_iff₀ hη).1 hn
  have hv : ∀ k : ℕ, k ≤ n → ∀ᶠ t in (U : Filter ℝ), c < D.h (t + (-L - k * η)) := fun k _ => by
    refine (D.gl U _).eventually (lt_mem_nhds (lt_of_lt_of_le hc ?_))
    obtain ⟨a, b, h1, h2⟩ := hL (L + k * η) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hη.le))
    rw [← D.gmax hU hM h0 a b]
    refine le_trans ?_ (D.gmo U (show -(a * D.A + b * D.B) ≤ -L - k * η by linarith))
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by rw [D.gmax hU hM h0 a b]; exact h0 ▸ ge_of_tendsto' (D.gl U 0) fun t => D.hnn _)
    nlinarith [D.hth]
  have hv2 : ∀ᶠ t in (U : Filter ℝ), ∀ k ∈ Finset.range (n+1), c < D.h (t + (-L - k * η)) := (Filter.eventually_all_finset _).2 fun k hk => hv k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  obtain ⟨t, ht⟩ := hv2.exists
  refine (D.Jlo (K := D.KK) (s := t - L) (le_max_left _ _) (le_max_right _ _) fun u hu => ?_).trans (D.JR _)
  set k := ⌈(t - L - u) / η⌉₊ with hk
  have hw : 0 ≤ (t - L - u) / η := div_nonneg (by linarith [hu.2]) hη.le
  have hk1 : t - L - u ≤ k * η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have hk2 : (k:ℝ) * η < t - L - u + η := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hw) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have hkn : k ≤ n := Nat.ceil_le.2 ((div_le_iff₀ hη).2 (by linarith [hu.1]))
  refine le_trans ?_ (D.hmo (show t + (-L - k * η) ≤ u by linarith))
  refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [D.hth])) (ht k (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).le hc0 (Real.exp_pos _).le
theorem uppW {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) {M : ℝ} (hM : ∀ x, M ≤ D.g U x) (h0 : D.g U 0 = M) {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : Real.exp (D.th * η) * M < c) : D.R ≤ D.kap * (Real.exp (D.th * η) * c) := by
  have hM0 : 0 ≤ M := h0 ▸ ge_of_tendsto' (D.gl U 0) fun t => D.hnn _
  have hc0 : 0 ≤ c := (mul_nonneg (Real.exp_pos _).le hM0).trans hc.le
  obtain ⟨L, hL⟩ := sg D.hA D.hB D.hirr hη
  obtain ⟨n, hn⟩ := exists_nat_ge (D.KK / η)
  have hn' : D.KK ≤ n * η := (div_le_iff₀ hη).1 hn
  set L' := L + η with hL'
  have hv : ∀ k : ℕ, k ≤ n → ∀ᶠ t in (U : Filter ℝ), D.h (t + (-L' - k * η)) < c := fun k _ => by
    refine (D.gl U _).eventually (gt_mem_nhds (lt_of_le_of_lt ?_ hc))
    obtain ⟨a, b, h1, h2⟩ := hL (L + k * η) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hη.le))
    rw [← D.gmin hU hM h0 a b]
    have h3 := D.gmo U (show -L' - k * η ≤ -(a * D.A + b * D.B) by linarith)
    rw [← div_le_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (ge_of_tendsto' (D.gl U _) fun t => D.hnn _)) h3
    nlinarith [D.hth]
  have hv2 : ∀ᶠ t in (U : Filter ℝ), ∀ k ∈ Finset.range (n+1), D.h (t + (-L' - k * η)) < c := (Filter.eventually_all_finset _).2 fun k hk => hv k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hJ : Tendsto (fun t => D.J (t + (-L' - n * η + D.KK))) U (𝓝 D.R) := D.Jlim.comp (ush hU _)
  refine le_of_tendsto hJ (hv2.mono fun t ht => ?_)
  refine D.Jhi (K := D.KK) (le_max_left _ _) (le_max_right _ _) fun u hu => ?_
  set k := ⌊(t - L' - u) / η⌋₊ with hk
  have hw : 0 ≤ (t - L' - u) / η := div_nonneg (by linarith [hu.2]) hη.le
  have hk1 : k * η ≤ t - L' - u := (le_div_iff₀ hη).1 (Nat.floor_le hw)
  have hk2 : t - L' - u < (k + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
  have hkn : k ≤ n := by
    have : (k:ℝ) ≤ n := by
      refine (Nat.floor_le hw).trans ((div_le_iff₀ hη).2 ?_); linarith [hu.1]
    exact_mod_cast this
  have h3 := D.hmo (show u ≤ t + (-L' - k * η) by linarith)
  have h4 := ht k (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))
  have h5 : Real.exp (-(D.th * η)) * D.h u ≤ c := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (D.hnn u)) (h3.trans h4.le); nlinarith [D.hth]
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]; exact h5
theorem scl (x : ℝ) : ∃ y, MapClusterPt y atTop D.h := by
  obtain ⟨y, _, hy⟩ := (isCompact_Icc (a := (0:ℝ)) (b := D.Cb)).exists_mapClusterPt (f := (atTop : Filter ℝ)) (u := D.h) (by
    rw [Filter.le_principal_iff]; exact Filter.mem_map.2 (Filter.univ_mem' fun t => ⟨D.hnn _, D.hbd _⟩))
  exact ⟨y, hy⟩
theorem sIcc {y : ℝ} (h : MapClusterPt y atTop D.h) : y ∈ Set.Icc 0 D.Cb := by
  obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 h
  exact isClosed_Icc.mem_of_tendsto h (.of_forall fun t => ⟨D.hnn _, D.hbd _⟩)
theorem Scp : IsCompact {y | MapClusterPt y atTop D.h} := isCompact_Icc.of_isClosed_subset isClosed_setOf_clusterPt fun _ h => D.sIcc h
theorem up {M : ℝ} (h : IsGreatest {y | MapClusterPt y atTop D.h} M) : D.kap * M ≤ D.R := by
  obtain ⟨U, hU, hg⟩ := mapClusterPt_iff_ultrafilter.1 h.1
  have h0 : D.g U 0 = M := tendsto_nhds_unique (D.gl U 0) (by simpa using hg)
  rcases (D.sIcc h.1).1.eq_or_lt with hM | hM
  · rw [← hM, mul_zero]; exact D.Rpos.le
  have hc : Continuous fun η : ℝ => D.kap * (Real.exp (-(D.th * η)) * (Real.exp (-(D.th * (2 * η))) * M)) := by fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hl
  refine le_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : 0 < η) => ?_)
  exact D.lowW hU (fun x => h.2 (D.gcl hU x)) h0 hη (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by nlinarith [mul_pos D.hth hη])) hM) (by positivity)
theorem lo {M : ℝ} (h : IsLeast {y | MapClusterPt y atTop D.h} M) : D.R ≤ D.kap * M := by
  obtain ⟨U, hU, hg⟩ := mapClusterPt_iff_ultrafilter.1 h.1
  have h0 : D.g U 0 = M := tendsto_nhds_unique (D.gl U 0) (by simpa using hg)
  have hc : Continuous fun η : ℝ => D.kap * (Real.exp (D.th * η) * (Real.exp (D.th * η) * M + η)) := by fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero] at hl
  exact ge_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : 0 < η) => D.uppW hU (fun x => h.2 (D.gcl hU x)) h0 hη (lt_add_of_pos_right _ hη))
theorem hlim : Tendsto D.h atTop (𝓝 (D.R / D.kap)) := by
  have hne : {y | MapClusterPt y atTop D.h}.Nonempty := D.scl 0
  obtain ⟨M, hM⟩ := D.Scp.exists_isGreatest hne
  obtain ⟨m, hm⟩ := D.Scp.exists_isLeast hne
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun t => (⟨D.hnn _, D.hbd _⟩ : D.h t ∈ Set.Icc 0 D.Cb)) fun y _ hy => ?_
  have h1 := D.up hM; have h2 := D.lo hm; have h3 := hM.2 hy; have h4 := hm.2 hy; have h5 := D.kpos
  rw [eq_div_iff h5.ne']; nlinarith
theorem Nrat (s : ℝ) : Tendsto (fun t => D.N (s + t) / D.N t) atTop (𝓝 (Real.exp (D.th * s))) := by
  have hl : 0 < D.R / D.kap := div_pos D.Rpos D.kpos
  have h1 := ((D.hlim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).div D.hlim hl.ne').const_mul (Real.exp (D.th * s))
  rw [div_self hl.ne', mul_one] at h1
  refine h1.congr fun t => ?_
  show Real.exp (D.th * s) * (D.h (s + t) / D.h t) = _
  unfold h
  rw [show Real.exp (-(D.th * (s + t))) = Real.exp (-(D.th * s)) * Real.exp (-(D.th * t)) by rw [← Real.exp_add]; ring_nf]
  have e1 := (Real.exp_pos (-(D.th * t))).ne'
  rw [mul_assoc, mul_left_comm (Real.exp (-(D.th * s))), mul_div_mul_left _ _ e1, mul_div_assoc, ← mul_assoc, ← Real.exp_add]; simp
end RD
/- the two-stay rule with incommensurable steps -/
def wr : sS.ProdFun := fun _ (p : Fin 3) => if p = 0 then 1/9 else 4/9
theorem wrp : sS.IsPositiveLaw wr := fun _ p => by unfold wr; split_ifs <;> norm_num
theorem wrs (R : Unit) : ∑ p : sS.Production (), wr R p = 1 := by rw [Fin.sum_univ_three]; exact (show (1/9:ℝ) + 4/9 + 4/9 = 1 by norm_num)
theorem wrl : sS.IsProperLaw wr ∧ sS.IsSubcriticalLaw wr := by
  refine ⟨⟨fun R p => (wrp R p).le, wrs⟩, (Matrix.realRadius_lt_one_iff _).1 ?_⟩
  have h : sS.meanMatrix wr () () = 5/9 := by
    rw [Skeleton.meanMatrix_apply]; show ∑ p : Fin 3, wr () p * ((sS.mult () p () : ℕ) : ℝ) = 5/9
    rw [Fin.sum_univ_three]; norm_num [wr]
  rw [E5.urad _ (by rw [h]; norm_num), h]; norm_num
theorem wGx : ∃ P : sS.PricedGrammar, P.charge = (fun _ _ => 1) ∧ P.output = wr := Skeleton.exists_pricedGrammar_charge_output SlopeGapWitness.skeleton_productive (fun _ _ => one_pos) wrl.1 wrp wrl.2
theorem wrd : sS.IsDrawnRows wr := by obtain ⟨P, _, h⟩ := wGx; rw [← h]; exact priced_drawn _ P
theorem wrP (β : ℝ) : sS.realPressure wr () β = Real.log ((1/9:ℝ)^β + (4/9:ℝ)^β) := by
  have hct : (∑ p ∈ ({0, 1} : Finset (sS.Production ())), ENNReal.ofReal (wr () p) ^ β) = ENNReal.ofReal ((1/9:ℝ)^β + (4/9:ℝ)^β) := by
    rw [Finset.sum_pair (by decide : (0 : sS.Production ()) ≠ 1), show wr () (0 : Fin 3) = 1/9 from rfl, show wr () (1 : Fin 3) = 4/9 from rfl,
      ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hdt : (∑ p ∈ ({2} : Finset (sS.Production ())), ENNReal.ofReal (wr () p) ^ β) = ENNReal.ofReal ((4/9:ℝ)^β) := by
    rw [Finset.sum_singleton, show wr () (2 : Fin 3) = 4/9 from rfl, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hpos : (0:ℝ) < (1/9:ℝ)^β + (4/9:ℝ)^β := by positivity
  rw [Skeleton.realPressure_apply, SelfLoopCensus.pressure_eq_log wr wrl.1.1 β ({0, 1} : Finset (sS.Production ())) ({2} : Finset (sS.Production ()))
      (fun p hp => SlopeGapWitness.stay_mem hp) (fun p hp => SlopeGapWitness.exit_mem hp) SlopeGapWitness.cover
      (by rw [hct]; exact ENNReal.ofReal_ne_zero_iff.2 hpos) (by rw [hct]; exact ENNReal.ofReal_ne_top)
      (by rw [hdt]; exact ENNReal.ofReal_ne_zero_iff.2 (by positivity)) (by rw [hdt]; exact ENNReal.ofReal_ne_top), hct, ENNReal.log_ofReal_of_pos hpos, EReal.toReal_coe]
theorem wrg : 0 < sS.censusGrowth wr () := by
  rw [sS.censusGrowth_eq wr (), Skeleton.pressure_eq_coe_realPressure_of_infinite SlopeGapWitness.skeleton_productive wrp sif, wrP]
  refine EReal.coe_lt_coe_iff.2 ?_; norm_num; exact Real.log_pos one_lt_two
theorem h19 : ((1/9:ℝ))^(1/2:ℝ) = 1/3 := by rw [show (1/9:ℝ) = (1/3)^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
theorem h49 : ((4/9:ℝ))^(1/2:ℝ) = 2/3 := by rw [show (4/9:ℝ) = (2/3)^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
theorem wre : sS.discoveryExponent wr () = 1/2 := by
  haveI : Nonempty ((R : Unit) × sS.Production R) := ⟨⟨(), (0 : Fin 3)⟩⟩
  exact ((discoveryExponent_root wrd wrg scy).2.2.2 (1/2) (by norm_num) (by rw [wrP, h19, h49]; norm_num)).symm
/- words -/
abbrev DS := sS.Derivation ()
def lf : DS := .node (2 : Fin 3) fun S i => (Fin.cast (show sS.mult () (2 : Fin 3) S = 0 from rfl) i).elim0
theorem m1 (p : Fin 3) (hp : p.val ≤ 1) (S : Unit) : sS.mult () p S = 1 := if_pos hp
def st (p : Fin 3) (τ : DS) : DS := .node p fun _ _ => τ
theorem stp (p : Fin 3) (hp : p.val ≤ 1) (τ : DS) : Skeleton.Derivation.prob wr (st p τ) = wr () p * Skeleton.Derivation.prob wr τ := by
  have h : ∀ (n : ℕ), n = 1 → ∏ _i : Fin n, Skeleton.Derivation.prob wr τ = Skeleton.Derivation.prob wr τ := fun n h => by subst h; simp
  unfold st; rw [Skeleton.Derivation.prob_node]
  congr 1
  rw [Fintype.prod_sigma, Fintype.prod_unique]; exact h _ (m1 p hp _)
theorem lfp : Skeleton.Derivation.prob wr lf = 4/9 := by
  unfold lf; rw [Skeleton.Derivation.prob_node, Fintype.prod_sigma, Fintype.prod_unique]
  refine (congrArg (wr () (2 : Fin 3) * ·) (Finset.prod_of_isEmpty (ι := Fin 0) _)).trans ?_
  exact mul_one _
theorem cs (τ : DS) : τ = lf ∨ (∃ σ, τ = st 0 σ) ∨ ∃ σ, τ = st 1 σ := by
  cases τ with
  | node p ch =>
    have key : ∀ p : Fin 3, (hp : p.val ≤ 1) → ∀ ch : ∀ S, Fin (sS.mult () p S) → sS.Derivation S, ∃ σ, Skeleton.Derivation.node (G := sS) (R := ()) p ch = st p σ := fun p hp ch => by
      refine ⟨ch () (Fin.cast (m1 p hp ()).symm 0), ?_⟩
      unfold st; congr 1; funext S i; cases S; congr 1
      have := lt_of_lt_of_eq i.isLt (m1 p hp _); apply Fin.ext; simp; omega
    match p, ch with
    | (0 : Fin 3), ch => exact Or.inr (Or.inl (key 0 (by decide) ch))
    | (1 : Fin 3), ch => exact Or.inr (Or.inr (key 1 (by decide) ch))
    | (2 : Fin 3), ch => left; unfold lf; congr 1; funext S i; exact (Fin.cast (show sS.mult () (2 : Fin 3) S = 0 from rfl) i).elim0
theorem sti {p : Fin 3} (hp : p.val ≤ 1) {σ τ : DS} (h : st p σ = st p τ) : σ = τ := by
  unfold st at h
  have := Skeleton.Derivation.node.inj h
  have h2 := congrFun (congrFun (eq_of_heq this.2) ()) (Fin.cast (m1 p hp ()).symm 0)
  exact h2
theorem stn {p q : Fin 3} (hpq : p ≠ q) {σ τ : DS} : st p σ ≠ st q τ := fun h => hpq (Skeleton.Derivation.node.inj h).1
theorem lfn {p : Fin 3} (hp : p.val ≤ 1) {σ : DS} : lf ≠ st p σ := fun h => by
  have := (Skeleton.Derivation.node.inj h).1; subst this; simp at hp
def HH (t : ℝ) : Set DS := {τ | Real.exp (-t) ≤ Skeleton.Derivation.prob wr τ}
theorem HHf (t : ℝ) : (HH t).Finite := by
  have := ProbabilityTheory.Occupancy.finite_heavySet (PricedDiscoveryLaw.summable_prob wrd ()) (Real.exp_pos t)
  refine this.subset fun τ h => ?_
  show 1 / Real.exp t ≤ _; rw [one_div, ← Real.exp_neg]; exact h
def Al : ℝ := Real.log 9
def Bl : ℝ := Real.log (9/4)
theorem Ap : 0 < Al := Real.log_pos (by norm_num)
theorem Bp : 0 < Bl := Real.log_pos (by norm_num)
theorem eAl : Real.exp (-Al) = 1/9 := by unfold Al; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
theorem eBl : Real.exp (-Bl) = 4/9 := by unfold Bl; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
theorem hst0 (t : ℝ) (σ : DS) : st 0 σ ∈ HH t ↔ σ ∈ HH (t - Al) := by
  show Real.exp (-t) ≤ _ ↔ Real.exp (-(t - Al)) ≤ _
  rw [stp 0 (by decide), show wr () (0 : Fin 3) = Real.exp (-Al) from eAl.symm, show -t = -Al + -(t - Al) by ring, Real.exp_add]
  exact mul_le_mul_iff_right₀ (Real.exp_pos _)
theorem hst1 (t : ℝ) (σ : DS) : st 1 σ ∈ HH t ↔ σ ∈ HH (t - Bl) := by
  show Real.exp (-t) ≤ _ ↔ Real.exp (-(t - Bl)) ≤ _
  rw [stp 1 (by decide), show wr () (1 : Fin 3) = Real.exp (-Bl) from eBl.symm, show -t = -Bl + -(t - Bl) by ring, Real.exp_add]
  exact mul_le_mul_iff_right₀ (Real.exp_pos _)
theorem hlf (t : ℝ) : lf ∈ HH t ↔ Bl ≤ t := by
  show Real.exp (-t) ≤ _ ↔ _
  rw [lfp, ← eBl, Real.exp_le_exp]; constructor <;> intro h <;> linarith
open Classical in
theorem HHe (t : ℝ) : HH t = (if Bl ≤ t then {lf} else ∅) ∪ (st 0 '' HH (t - Al) ∪ st 1 '' HH (t - Bl)) := by
  ext τ
  rcases cs τ with rfl | ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · rw [hlf]; constructor
    · intro h; left; rw [if_pos h]; rfl
    · rintro (h | ⟨σ, _, h⟩ | ⟨σ, _, h⟩)
      · by_contra h'; rw [if_neg h'] at h; exact h
      · exact absurd h.symm (lfn (by decide))
      · exact absurd h.symm (lfn (by decide))
  · rw [hst0]; constructor
    · intro h; exact Or.inr (Or.inl ⟨σ, h, rfl⟩)
    · rintro (h | ⟨σ', h', h⟩ | ⟨σ', _, h⟩)
      · split_ifs at h
        · exact absurd (show st 0 σ = lf from h).symm (lfn (by decide))
        · exact h.elim
      · rwa [← sti (by decide) h]
      · exact absurd h (stn (by decide))
  · rw [hst1]; constructor
    · intro h; exact Or.inr (Or.inr ⟨σ, h, rfl⟩)
    · rintro (h | ⟨σ', _, h⟩ | ⟨σ', h', h⟩)
      · split_ifs at h
        · exact absurd (show st 1 σ = lf from h).symm (lfn (by decide))
        · exact h.elim
      · exact absurd h (stn (by decide))
      · rwa [← sti (by decide) h]
def NN (t : ℝ) : ℝ := ((HH t).ncard : ℝ)
theorem NNr (t : ℝ) : NN t = (if Bl ≤ t then 1 else 0) + NN (t - Al) + NN (t - Bl) := by
  classical
  have h1 : (st 0 '' HH (t - Al)).ncard = (HH (t - Al)).ncard := Set.ncard_image_of_injective _ fun _ _ h => sti (by decide) h
  have h2 : (st 1 '' HH (t - Bl)).ncard = (HH (t - Bl)).ncard := Set.ncard_image_of_injective _ fun _ _ h => sti (by decide) h
  have d2 : Disjoint (st 0 '' HH (t - Al)) (st 1 '' HH (t - Bl)) := Set.disjoint_left.2 fun x ⟨_, _, h⟩ ⟨_, _, h'⟩ => stn (by decide) (h.trans h'.symm)
  have d1 : Disjoint (if Bl ≤ t then ({lf} : Set DS) else ∅) (st 0 '' HH (t - Al) ∪ st 1 '' HH (t - Bl)) := Set.disjoint_left.2 fun x hx h' => by
    split_ifs at hx
    · rcases h' with ⟨σ, _, h⟩ | ⟨σ, _, h⟩
      · exact lfn (by decide) ((show x = lf from hx).symm.trans h.symm)
      · exact lfn (by decide) ((show x = lf from hx).symm.trans h.symm)
    · exact hx
  have f0 : (if Bl ≤ t then ({lf} : Set DS) else ∅).Finite := by split_ifs <;> simp
  unfold NN
  conv_lhs => rw [HHe t]
  rw [Set.ncard_union_eq d1 f0 (((HHf _).image _).union ((HHf _).image _)), Set.ncard_union_eq d2 ((HHf _).image _) ((HHf _).image _), h1, h2]
  split_ifs <;> simp [add_assoc]
theorem NNm : Monotone NN := fun s t hst => by
  unfold NN; exact_mod_cast Set.ncard_le_ncard (fun τ h => (Real.exp_le_exp.2 (neg_le_neg hst)).trans h) (HHf t)
theorem NN0 (t : ℝ) (ht : t < 0) : NN t = 0 := by
  unfold NN; rw [show HH t = ∅ from ?_]; · simp
  refine Set.eq_empty_of_forall_notMem fun τ h => ?_
  have h1 : Skeleton.Derivation.prob wr τ ≤ 1 := by
    haveI := BatchCollision.isProbabilityMeasure_derivationMeasure wrd wrl.1 ()
    have h2 := RootConditioning.derivationMeasure_singleton _ wrl.1 wrl.2 τ
    have h3 : ENNReal.ofReal (Skeleton.Derivation.prob wr τ) ≤ 1 := h2 ▸ prob_le_one
    exact ENNReal.ofReal_le_one.1 h3
  have h2 : 1 < Real.exp (-t) := Real.one_lt_exp_iff.2 (by linarith)
  exact absurd (h.trans h1) (not_le.2 h2)
theorem ABi : Irrational (Al / Bl) := by
  rintro ⟨x, hx⟩
  have h1 : (x.num : ℝ) * Bl = x.den * Al := by
    have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
    have hB := Bp.ne'
    have h2 : (x : ℝ) = x.num / x.den := by exact_mod_cast (Rat.num_div_den x).symm
    rw [h2] at hx; field_simp at hx; linarith
  have hn : 0 < x.num := by
    have : (0:ℝ) < x.num := by
      by_contra h; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) Bp.le
      have h3 : (0:ℝ) < x.den * Al := mul_pos (by exact_mod_cast x.den_pos) Ap
      linarith
    exact_mod_cast this
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hn0 : n ≠ 0 := fun h => by rw [h] at hn'; simp [hn'] at hn
  rw [hn'] at h1
  unfold Al Bl at h1
  rw [show (((n : ℤ)) : ℝ) = (n : ℝ) from by simp, ← Real.log_pow, ← Real.log_pow] at h1
  have h2 := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h1
  rw [div_pow, div_eq_iff (by positivity)] at h2
  have h3 : (9 ^ n : ℕ) = 9 ^ x.den * 4 ^ n := by exact_mod_cast h2
  have h4 : 2 ∣ 9 ^ n := h3 ▸ Dvd.dvd.mul_left (dvd_pow (by norm_num : 2 ∣ 4) hn0) _
  have := Nat.prime_two.dvd_of_dvd_pow h4; omega
def WD : RD where
  p := 1/3
  q := 2/3
  A := Al
  B := Bl
  th := 1/2
  c0 := Bl
  N := NN
  hp := by norm_num
  hq := by norm_num
  hpq := by norm_num
  hA := Ap
  hB := Bp
  hth := by norm_num
  hc0 := Bp
  eA := by
    have h : Real.exp (-(1/2 * Al)) * Real.exp (-(1/2 * Al)) = 1/3 * (1/3) := by rw [← Real.exp_add, show -(1/2 * Al) + -(1/2 * Al) = -Al by ring, eAl]; norm_num
    have := Real.exp_pos (-(1/2 * Al)); nlinarith
  eB := by
    have h : Real.exp (-(1/2 * Bl)) * Real.exp (-(1/2 * Bl)) = 2/3 * (2/3) := by rw [← Real.exp_add, show -(1/2 * Bl) + -(1/2 * Bl) = -Bl by ring, eBl]; norm_num
    have := Real.exp_pos (-(1/2 * Bl)); nlinarith
  hirr := ABi
  mono := NNm
  neg := NN0
  rec' := NNr
theorem ctN {x : ℝ} (hx : 0 < x) : sS.countingFunctionReal wr () x = NN (Real.log x) := by
  unfold Skeleton.countingFunctionReal; rw [ProbabilityTheory.Occupancy.nuR_of_pos hx]
  unfold ProbabilityTheory.Occupancy.nu NN
  rw [show ProbabilityTheory.Occupancy.heavySet (fun τ : DS => Skeleton.Derivation.prob wr τ) x = HH (Real.log x) from ?_]
  ext τ; show 1 / x ≤ _ ↔ Real.exp (-Real.log x) ≤ _
  rw [Real.exp_neg, Real.exp_log hx, one_div]
theorem wRV : sS.CountingRegularlyVarying wr () := by
  intro l hl; rw [wre]
  have h := (WD.Nrat (Real.log l)).comp Real.tendsto_log_atTop
  rw [show Real.exp (WD.th * Real.log l) = l ^ (1/2:ℝ) from by rw [Real.rpow_def_of_pos hl, mul_comm]; rfl] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
  show NN (Real.log l + Real.log x) / NN (Real.log x) = sS.countingFunctionReal wr () (l * x) / sS.countingFunctionReal wr () x
  rw [ctN (mul_pos hl hx), ctN hx, Real.log_mul hl.ne' hx.ne']

end
end HY.Store.F1
