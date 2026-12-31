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
/- StoreK2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.K2
noncomputable section
abbrev oo {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
theorem mz' (S : Unit) (p : haltK.Production S) (T : Unit) : haltK.mult S p T = 0 := DFunLike.congr_fun (C4.hm0 S p) T
theorem mz (S : Unit) (p : haltK.Production S) : haltK.mult S p = 0 := C4.hm0 S p
theorem rcz (S : Unit) (p : haltK.Production S) : haltK.refCount p = 0 := by rw [CountableSkeleton.refCount, mz]; exact map_zero _
theorem hT (R : Unit) : C4.hks R = 1 := C4.hks1 R
theorem hf : (haltK.chargedPhiAtShares haltKCharge haltKShares) C4.hks = C4.hks := haltK_lfp.fixed
theorem cm {S : Unit} : S ∈ haltK.component () := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
theorem sup1 : ⨆ R, C4.hks R ≠ ⊤ := by rw [iSup_unique]; exact haltK_lfp.ne_top _
theorem kWF : haltK.IsClassWF := haltK.isClassWF_of_finite
theorem mul1 : MarkedGaltonWatson.IsMultiplicative haltK.mult haltKLaw.productionMeasure (fun _ _ => 1) := fun R => .of_forall fun ω => by simp
theorem it (n : ℕ) : 0 < (⇑(haltK.chargedPhiAtShares haltKCharge haltKShares))^[0 + 1] 0 () := by
  change 0 < haltK.chargedPhiAtShares haltKCharge haltKShares 0 ()
  rw [C4.hphi]; exact one_pos
theorem lin1 : ∀ R ∈ haltK.component (), ∀ (p : haltK.Production R), ∑' (S : ↑(haltK.component ())), ((haltK.mult R p) ↑S : ℝ≥0∞) ≤ 1 := fun R _ p => by simp [mz]
theorem hsh (R : Unit) : ∃ q, 0 < haltKCharge R q ∧ 0 < haltKShares R q ∧ haltKShares R q ≠ ⊤ :=
  ⟨Classical.arbitrary _, haltKCharge_pos _ _, (haltKShares_unnormalized _ _).1, (haltKShares_unnormalized _ _).2⟩
theorem hev : ∀ᶠ R in Filter.cofinite, 1 * C4.hks R ≤ C4.hks R := .of_forall fun _ => (one_mul _).le
theorem hk1 (R : Unit) : ∃ q ∈ (fun R => (∅ : Set (haltK.Production R))ᶜ) R, 0 < haltKCharge R q := ⟨Classical.arbitrary _, by simp, haltKCharge_pos _ _⟩
theorem mm0 (R S : Unit) : haltK.meanMatrix haltKLaw.rows R S = 0 := by simp [CountableSkeleton.meanMatrix, mz]
theorem exc : ((haltK.meanMatrix haltKLaw.rows).restrict (haltK.component ())).IsExcessive (fun _ => 1) := fun R => by
  change ∑' _, _ ≤ _
  simp [NonnegKernel.restrict, mm0]
def re : haltK.RuleEmbedding haltK := ⟨Function.Embedding.refl _, fun _ => Equiv.refl _, fun R p => by rw [mz]; exact Finsupp.mapDomain_zero.symm⟩
theorem hr0 (R : Unit) : ∑' p : haltK.Production R, haltKLaw.rows R p * (haltK.refCount p : ℝ≥0∞) = 0 := by simp [rcz]
theorem hR1 : haltK.chargedLfp haltKCharge (haltK.keptShares haltKShares fun R => (∅ : Set (haltK.Production R))ᶜ) () ≠ ⊤ := by rw [C4.hkp]; exact haltK_lfp.ne_top _
theorem ct (R : Unit) : haltK.chargeTransform haltKCharge haltKLaw.rows 1 R = 1 := by
  simp only [CountableSkeleton.chargeTransform, ENNReal.one_rpow, mul_one]
  exact (CountableSkeleton.tsum_derivMass _ _).trans (congrFun haltKLaw_finishing R)
theorem ct0 (R : Unit) : 0 < haltK.chargeTransform haltKCharge haltKLaw.rows 1 R := by rw [ct]; exact one_pos
theorem ctt (R : Unit) : haltK.chargeTransform haltKCharge haltKLaw.rows 1 R ≠ ⊤ := by rw [ct]; exact ENNReal.one_ne_top
theorem hrm : haltK.rowMass haltKLaw.rows (haltK.component ()) () = 1 :=
  CountableSkeleton.rowMass_eq_one_of_forall _ _ fun p T h => (h (DFunLike.congr_fun (mz _ p) T)).elim
theorem hx0 : haltK.extinctionVector haltKLaw.rows () ≠ 0 := by rw [congrFun haltKLaw_finishing ()]; exact one_ne_zero
theorem hm1 : haltK.heightMass haltKLaw.rows 1 () ≠ 0 := E1.hM1'
theorem s2 : ∑' p, haltK.pricingOutput haltKCharge haltKShares C4.hks () p * (haltK.refCount p : ℝ≥0∞) ^ 2 ≠ ⊤ := by simp [rcz]
theorem s1 : ∑' p, haltK.pricingOutput haltKCharge haltKShares C4.hks () p * (haltK.refCount p : ℝ≥0∞) * ENNReal.ofReal (Real.log (1 + (haltK.refCount p : ℝ))) ≠ ⊤ := by simp [rcz]
theorem frk : RecursiveMarkovChain.ForkWitness.half.CanReturnBy (1 : Fin 3) 1 := .outlet rfl
theorem frs : RecursiveMarkovChain.ForkWitness.half.IsReturnStep (1 : Fin 3) 1 none := rfl
theorem isl : CountableSkeleton.TiltedPricingWitness.IsSolution (1/5) (9/10) ((9 / 10 - Real.sqrt (17 / 100)) / (16 / 10)) :=
  CountableSkeleton.TiltedPricingWitness.solution_iff_one_fifth.2 (.inl rfl)
theorem n910 : (0:ℝ) < 9/10 := by norm_num
theorem s16 : (((16 : ℝ≥0∞))⁻¹) ≠ 0 := by simp
theorem h2w : (0 : ℝ≥0∞) < 1/2 := by simp
theorem h2l : (1/2 : ℝ≥0∞) < 1 := by simpa using ENNReal.one_half_lt_one
open CountableSkeleton.CoupledPassStopChainsWitness in
abbrev cx : ℕ × Bool → ℝ≥0∞ := coupledChains.chargedLfp coupledCharge coupledShares
open CountableSkeleton.CoupledPassStopChainsWitness in
theorem cps : coupledChains.IsSolvedCharge coupledCharge coupledShares cx := isSolvedCharge_chargedLfp_coupled
theorem osc0 : CountableSkeleton.OscillatingTailWitness.oscillating.meanMatrix CountableSkeleton.OscillatingTailWitness.oscLaw.rows • (0 : ℕ → ℝ≥0∞) = 0 := by
  funext R; change ∑' _, _ = _; simp
theorem tw0 : (CountableSkeleton.TwoRayWalkWitness.twoRayWalk.meanMatrix CountableSkeleton.TwoRayWalkWitness.walkLaw.rows).IsHarmonic (0 : ℤ → ℝ≥0∞) := by
  funext R; change ∑' _, _ = _; simp
theorem fc1 : Computable fun _ : Unit => (none : FracCode) := Computable.const _
theorem cn : Computable fun _ : Unit => (none : Option Unit) := Computable.const _
theorem rt : REPred fun _ : Unit => True := (Computable.const true).computablePred.to_re
theorem d1 : (0:ℝ) < 1/2 := by norm_num
theorem d2 : (0:ℝ) < 1/4 := by norm_num
theorem d3 : (1/2:ℝ) + 1/4 < 1 := by norm_num
theorem d4 : (1/2:ℝ) < 3/4 := by norm_num
theorem d5 : (3/4:ℝ) < 1 := by norm_num
theorem d6 : (1:ℝ) < 2 * (1/2) + 1/4 := by norm_num
theorem ky : NonnegKernel.IsExcessive (0 : NonnegKernel Unit) (fun _ => 1) := fun R => by change ∑' _, _ ≤ _; simp
abbrev pd : ℕ → ProbabilityMeasure (halt.Derivation ()) := fun _ => ⟨Measure.dirac (haltTreeAt ()), inferInstance⟩
theorem noK (C : halt.CycComponent) : False := C2.c0 C
theorem ent : Laps.EntriesAtMost B4.sig () 0 := fun C => (noK C).elim
theorem acy : Condensation.IsAcyclicComponent halt () := halt_acyclic ()
theorem cM : halt.countMatrix (fun R p => (fun _ => 1 : (Σ R, halt.Production R) → ℝ) ⟨R, p⟩) = 0 := by ext i j; simp [Skeleton.countMatrix]
theorem hrm' (R : Unit) : 0 < halt.ruleMass (fun R p => (fun _ => 1 : (Σ R, halt.Production R) → ℝ) ⟨R, p⟩) R := B8.m_h R
theorem hsb : spectralRadius ℂ ((halt.countMatrix fun R p => (fun _ => 1 : (Σ R, halt.Production R) → ℝ) ⟨R, p⟩).map Complex.ofReal) < 1 := by
  rw [cM, Matrix.map_zero _ Complex.ofReal_zero, spectrum.spectralRadius_zero]; exact one_pos
theorem hdn (R : Unit) : ∑ q : halt.Production R, (fun _ => 1 : (Σ R, halt.Production R) → ℝ) ⟨R, q⟩ * halt.prodChargeFun oo (halt.countSystemSolution oo fun R p => (fun _ => 1 : (Σ R, halt.Production R) → ℝ) ⟨R, p⟩) R q ≠ 0 := by
  simp [Skeleton.prodChargeFun, Skeleton.prodCharge, oo]
theorem kd (cut : Bool) (R : Unit) (_ : halt.Reach () R) (h : 2 ≤ halt.n R) (X : Prop) : X := by rw [E4.n1] at h; exact absurd h (by norm_num)
theorem uU {U : Set halt.ProdFun} {C : Prop} (h : IsOpen U ∧ (oo : halt.ProdFun) ∈ U ∧ C) : (oo : halt.ProdFun) ∈ U := h.2.1
theorem g0 : halt.IsGaugeFixed (fun _ _ => 0) := fun R => by simp
theorem le1 (R : Unit) (p : halt.Production R) : (1/2 : ℝ) ≤ (oo : halt.ProdFun) R p := by norm_num [oo]
theorem pic : ∀ (R : Unit) (p : halt.Production R), (halt.cutIf false).prodChargeFun oo (fun _ => 1) R p = 1 := fun R p => by
  change halt.prodChargeFun oo (fun _ => 1) R p = 1
  simp [Skeleton.prodChargeFun, Skeleton.prodCharge, oo]
theorem fd0 (z : ℝ) (_ : z ∈ (Set.univ : Set ℝ)) : HasFDerivWithinAt (fun _ : ℝ => (0:ℝ)) (0 : ℝ →L[ℝ] ℝ) Set.univ z := hasFDerivWithinAt_const _ _ _
theorem bd0 (z : ℝ) (_ : z ∈ (Set.univ : Set ℝ)) : ‖(0 : ℝ →L[ℝ] ℝ) - 0‖ ≤ 0 := by simp
abbrev tO := A7.od BranchingDivergence.treeSkeleton (Skeleton.PartialObservation.singleton PooledWitness.cherryTree).carrier (Skeleton.PartialObservation.singleton PooledWitness.cherryTree).nonempty
theorem tad : BranchingDivergence.treeSkeleton.IsAdmissibleGrammar () BranchingDivergence.treeSkeleton.unitCharge := ⟨fun _ => .refl, A3.tree_prod, fun _ _ _ => one_pos⟩
theorem tfd : BranchingDivergence.treeSkeleton.IsFed BranchingDivergence.treeSkeleton.unitCharge tO oo := BranchingDivergence.treeSkeleton.isFed_arm_of_isShareVector tad false _ (share_one _)
theorem nb (τ : halt.Derivation ()) : ((DerivationLaw.nodeCount τ : ℕ) : ℝ) ≤ 1 := by rw [B7.h_n τ]; norm_num
theorem sct (R : Unit) : haltK.shareScale haltKShares R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (haltKShares_scale_le R)

end
end HY.Store.K2
