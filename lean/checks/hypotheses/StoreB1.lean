import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
import StoreA5
import StoreA4
import StoreA6
/- StoreB1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.B1
noncomputable section

open PricedGrammars.Book
abbrev o {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
theorem ha : halt.IsAdmissibleGrammar () (o : halt.ProdFun) := halt_admissible (charge_one _)
theorem hs : halt.IsShareVector (o : halt.ProdFun) := share_one _
abbrev t0 : halt.Derivation () := haltTreeAt ()
theorem t_eq (τ σ : halt.Derivation ()) : τ = σ := (halt_deriv_eq τ).trans (halt_deriv_eq σ).symm
abbrev hb : halt.BodyAssignment Unit := bodyOf halt ()
abbrev hw : List Unit := hb.yield t0
theorem hin : hb.InLanguage () hw := ⟨t0, rfl⟩
theorem rk_prod {W : Type*} [Fintype W] [DecidableEq W] (H : Skeleton W) (A : ∀ R, Finset (H.Production R)) {r : W} (hr : H.IsMaskProductive A r) :
    (H.restrictToKept A r hr).Productive := (restrictToKept_isPreconditioned_productive H A hr).2
def rkD {W : Type*} [Fintype W] [DecidableEq W] {H : Skeleton W} {A : ∀ R, Finset (H.Production R)} {r : W} {hr : H.IsMaskProductive A r}
    (x) : (H.restrictToKept A r hr).Derivation x := someDerivation _ (rk_prod H A hr x)
def conF {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (τ : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)) : G.Derivation s :=
  (𝒜.constrainedForget s hs τ).get (𝒜.constrainedForget_isSome_formed s hs τ)
theorem conF_h {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (τ) : 𝒜.constrainedForget s hs τ = some (conF 𝒜 s hs τ) := (Option.some_get _).symm
/-! ### synchronisers -/
def syF {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] {G : Skeleton V} (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))
    (s : V) (q : Q) (hr : 𝒮.graph.IsMaskProductive κ ⟨s, q⟩) (t : (𝒮.atStart κ ⟨s, q⟩ hr).Derivation (ChapterVII.syncStart 𝒮 κ s q hr)) : G.Derivation s :=
  (𝒮.runEquiv κ hr (ChapterVII.syncStart 𝒮 κ s q hr).2 t).1
theorem syF_h {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] {G : Skeleton V} (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))
    (s : V) (q : Q) (hr : 𝒮.graph.IsMaskProductive κ ⟨s, q⟩) (t) : ChapterVII.syncForget 𝒮 κ s q hr t = some (syF 𝒮 κ s q hr t) :=
  𝒮.forget_eq_runEquiv κ hr _ t
abbrev sy := halt.stateSynchronizer Unit
abbrev kp := N.acceptAll.transitionMask
theorem sy_r : sy.graph.IsMaskProductive kp ⟨(), ()⟩ := by
  have h : N.acceptAll.evalState t0 = some () := by simp [haltTreeAt, TreeAutomaton.evalState, N.acceptAll]
  exact sy.isMaskProductive_of_run kp () t0 () ((run_transitionMask_nonempty_iff N.acceptAll t0 ()).2 h).some
theorem sy_u : ∀ τ : halt.Derivation (), Subsingleton (sy.Run kp () τ ()) := fun τ => run_transitionMask_subsingleton N.acceptAll () τ ()
/-! ### the pricing at one tree -/
abbrev hP1 : halt.ProdFun := halt.chart o o
theorem hP1_p : halt.IsProperLaw hP1 := by rw [show hP1 = haltRows from N.halt_one_law]; exact haltRows_proper
theorem dm_ne (h : halt.IsProperLaw hP1) : (fun _ => (1 : ℝ≥0∞) : halt.Derivation () → ℝ≥0∞) t0 * halt.derivationMeasure hP1 h () {t0} ≠ 0 := by
  rw [one_mul]; exact N.halt_charge_mass h
theorem prob_pos : 0 < Skeleton.Derivation.prob hP1 t0 := by rw [N.halt_treeProb]; exact one_pos
theorem hO : ∀ i : Fin (haltData ()).size, {τ | N.acceptAll.IsAcceptedBy τ} = ((haltData ()).obs i).carrier := fun _ => by
  refine Set.eq_univ_of_forall fun τ => ?_
  rw [t_eq τ t0]
  exact ⟨(), by simp [N.acceptAll], by simp [haltTreeAt, TreeAutomaton.evalState, N.acceptAll]⟩
theorem con_fin (h : ¬ N.acceptAll.IsConstrainRefused ()) : Finite ((N.acceptAll.constrainedGrammar () h).Derivation (N.acceptAll.constrainedStart () h)) := by
  haveI : Subsingleton ((N.acceptAll.constrainedGrammar () h).Derivation (N.acceptAll.constrainedStart () h)) :=
    ⟨fun a b => N.acceptAll.constrainedForget_injective () h (conF_h _ _ h a) ((conF_h _ _ h b).trans (congrArg some (t_eq _ _)))⟩
  infer_instance
def tcA : Fin (haltData ()).size → halt.TreeAutomaton Unit := fun _ => N.acceptAll
def tc := ChapterVII.temperedCounts_theory halt () o o ha hs (haltData ()) tcA hO 1 (fun i => Or.inr ⟨con_fin _, zero_le_one⟩) (fun _ => o) (fun _ => charge_one _)
def tl := ChapterVII.treeAutomaton_conditional_law_theory halt () N.acceptAll o o ha hs N.acceptAll_not
def tl_c := tl.choose_spec.2.2.2.2.2.2 o (charge_one _)
def i0 : Fin (haltData ()).size := ⟨0, one_pos⟩
/-! ### tempered rounds -/
theorem gated : (halt.cutIf false).IsGatedClosedShare (o : halt.ProdFun) := .of_pos (cutIf_productive halt false (haltOn_productive _)) (fun _ _ => one_pos) hs.2
theorem gated' : halt.IsGatedClosedShare (o : halt.ProdFun) := .of_pos (haltOn_productive _) (fun _ _ => one_pos) hs.2
abbrev hD : halt.ProdFun := halt.drawnChart false o o
theorem hD_p (τ : halt.Derivation ()) : Skeleton.Derivation.prob hD τ = 1 := by
  rw [show hD = hP1 from drawnChart_false _ _ _]; exact N.halt_treeProb τ
theorem hW (θ : ℝ) (i : Fin (haltData ()).size) : ∑' τ : halt.Derivation (), ((haltData ()).obs i).carrier.indicator (fun σ => ENNReal.ofReal (Skeleton.Derivation.prob hD σ) ^ θ) τ = 1 := by
  haveI : Unique (halt.Derivation ()) := ⟨⟨t0⟩, fun τ => t_eq τ _⟩
  rw [tsum_eq_single t0 fun b hb => absurd (t_eq b t0) hb, Set.indicator_of_mem (show t0 ∈ ((haltData ()).obs i).carrier from Set.mem_univ _), hD_p]; simp
def nu : Fin (haltData ()).size → Measure (halt.Derivation ()) := fun _ => Measure.dirac t0
theorem hnu (θ : ℝ) (i : Fin (haltData ()).size) (τ : halt.Derivation ()) : nu i {τ} = ((haltData ()).obs i).carrier.indicator (fun σ => ENNReal.ofReal (Skeleton.Derivation.prob hD σ) ^ θ /
    ∑' τ : halt.Derivation (), ((haltData ()).obs i).carrier.indicator (fun σ => ENNReal.ofReal (Skeleton.Derivation.prob hD σ) ^ θ) τ) τ := by
  rw [Set.indicator_of_mem (show τ ∈ ((haltData ()).obs i).carrier from Set.mem_univ _), hW, hD_p, t_eq τ t0]; simp [nu]
theorem hnuf (i : Fin (haltData ()).size) : halt.HasFiniteMeanSize (nu i) := by
  unfold HasFiniteMeanSize nu
  rw [lintegral_dirac]; exact ENNReal.natCast_ne_top _
theorem hpos (i : Fin (haltData ()).size) : ∃ τ ∈ ((haltData ()).obs i).carrier, 0 < Skeleton.Derivation.prob hD τ := ⟨t0, Set.mem_univ _, by rw [hD_p]; exact one_pos⟩
/-! ### exact sizes at a critical grammar -/
def eD : ℕ := (exists_isSizePeriodMultiple critRows_proper).choose
instance : NeZero eD := ⟨(exists_isSizePeriodMultiple critRows_proper).choose_spec.1.ne'⟩
theorem eD_h : branchOrHalt.IsSizePeriodMultiple critRows eD := (exists_isSizePeriodMultiple critRows_proper).choose_spec.2
theorem e_one : ∃ n ∈ branchOrHalt.sizeSupport critRows (), (n : ZMod eD) = ((DerivationLaw.nodeCount (someDerivation branchOrHalt (branchOrHalt_productive ())) : ℕ) : ZMod eD) := by
  refine ⟨_, (mem_sizeSupport_iff).2 ⟨someDerivation _ (branchOrHalt_productive ()), rfl, ?_⟩, rfl⟩
  exact RootConditioning.prob_pos critRows_positive _
def ej : ZMod eD := ((DerivationLaw.nodeCount (someDerivation branchOrHalt (branchOrHalt_productive ())) : ℕ) : ZMod eD)
theorem e_at : branchOrHalt.criticalHeightAt critRows eD () ej = 1 :=
  (criticalHeightAt_of_mem_isFinishingCriticalClass critRows_proper critRows_finishing (Set.mem_univ _) eD_h e_one).trans critRows_classHeight
/-! ### the grow skeleton of one tree -/
abbrev sD : ℕ := Finset.univ.sup halt.depth
theorem g_nr (K : ℕ) [NeZero K] (h : sD ≤ K) : ¬ halt.IsGrowRefused () K := not_isGrowRefused_of_sup_depth_le (haltOn_productive _) () h
theorem g_mem (K : ℕ) [NeZero K] (hr : ¬ halt.IsGrowRefused () K) (d : Fin K) (hd : d.val = 0) : (⟨(), d⟩ : Σ _ : Unit, Fin K) ∈ halt.growReachSet () K hr := by
  obtain rfl : d = 0 := Fin.ext hd
  exact (mem_keptReachSet _ _ _).2 .refl
/-! ### live parts -/
theorem trim_y : CountFlow.UsedReaches (LabeledCopy.rootedCopy halt (fun _ => Unit) ()) (fun T q => q ∈ (LabeledCopy.rootedCopy halt (fun _ => Unit) ()).supportMask (ChapterVII.weightingTable N.oneState hP1 ()) T) none (some ⟨(), ()⟩) := by
  have ht : N.oneState.total hP1 () ≠ ⊤ := by
    rw [FiniteMachineWeighting.total_eq_tsum _ hP1_p.1, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.ofReal_ne_top
  have h1 : N.oneState.startLaw hP1 () () = 1 := by
    have := N.oneState.sum_startLaw hP1 () N.oneState_total ht
    simpa using this
  refine CountFlow.UsedReaches.step .refl (q := (show (LabeledCopy.rootedCopy halt (fun _ => Unit) ()).Production none from ())) ?_ ?_
  · rw [mem_supportMask]
    change 0 < N.oneState.startLaw hP1 () ()
    rw [h1]; exact one_pos
  · simp [LabeledCopy.rootedCopy, Skeleton.addStart, LabeledCopy.startTarget]
/-! ### windows -/
theorem win : hP1 = halt.sizeTiltRows haltRows (1/2) := by
  have h := (sizeTiltRows_safe_of_realRadius_le_one (haltOn_productive _) haltRows_proper haltRows_positive haltRows_radius_le (x := 1/2) (by norm_num) (by norm_num)).1
  have key : ∀ Q : halt.ProdFun, halt.IsProperLaw Q → Q = haltRows := fun Q hQ => by
    funext R p
    have h1 := hQ.2 R
    have h2 := haltRows_proper.2 R
    rw [Fintype.sum_eq_single p fun b hb => absurd rfl hb] at h1 h2
    exact h1.trans h2.symm
  exact (key _ hP1_p).trans (key _ h).symm
abbrev nn : ℕ := DerivationLaw.nodeCount t0
theorem hWin : ∃ τ : halt.Derivation (), 0 ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ nn ∧ 0 < Skeleton.Derivation.prob haltRows τ :=
  ⟨t0, Nat.zero_le _, le_rfl, prob_pos⟩
def tk : TokenChecker Unit Unit := ⟨(), fun _ _ => (), Finset.univ⟩
theorem tk_a : ∃ τ : halt.Derivation (), tk.Accepts (hb.yield τ) := ⟨t0, Finset.mem_univ _⟩
theorem hWin' : ∃ τ : halt.Derivation (), tk.Accepts (hb.yield τ) ∧ 0 ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ nn ∧ 0 < Skeleton.Derivation.prob haltRows τ :=
  ⟨t0, Finset.mem_univ _, Nat.zero_le _, le_rfl, prob_pos⟩
/-! ### block lifts -/
abbrev lG := BlockLift.liftGraph ChapterVII.stayGrammar ChapterVII.closedBlocks
theorem stay_prod : ChapterVII.stayGrammar.Productive := fun _ => .step (show ChapterVII.stayGrammar.Production () from false) fun _ h => absurd rfl h
def theB : ↥(BlockLift.blocksAt ChapterVII.stayGrammar ChapterVII.closedBlocks ()) :=
  ⟨_, (BlockLift.mem_blocksAt _).2 ⟨Finset.mem_singleton_self _, by decide⟩⟩
def blkD : lG.Derivation () := .node (show lG.Production () from Sum.inr theB) fun S _ => someDerivation _ (BlockLift.liftGraph_productive _ ChapterVII.closedBlocks stay_prod S)
theorem blkD_h : ¬ BlockLift.IsBlockFree ChapterVII.stayGrammar ChapterVII.closedBlocks blkD := fun h => h
def lc (c : ℝ) : lG.ProdFun := fun _ e => Sum.elim (fun _ => 1) (fun β => BlockLift.Fragment.nodeSum (fun _ _ => 1) β.1 - c) e
/-! ### unions and compositions -/
theorem no_reach : ¬ (haltOn Bool).Reach true false := fun h => absurd (T0.reach_haltOn h) (by decide)
theorem rl_adm : ReachLabelWitness.graph.IsAdmissibleGrammar true o := ⟨fun R => by
  cases R
  · exact ReachLabelWitness.reach_true_false
  · exact CountFlow.UsedReaches.refl, fun R => by
  cases R
  · exact .step ReachLabelWitness.pR fun S h => absurd rfl h
  · exact .step ReachLabelWitness.pTerm fun S h => absurd rfl h, fun _ _ _ => one_pos⟩
/-! ### unit elimination -/
abbrev chG := SelfInlineWitness.chainGraph
def cF : CostFamily Unit := ⟨fun _ => fun _ _ => 1⟩
abbrev U1 : Set (Σ R : Unit, chG.Production R) := {⟨(), (0 : Fin 2)⟩}
theorem U1_h : ∀ e ∈ U1, ∑ S, chG.mult e.1 e.2 S = 1 := by rintro _ rfl; decide
theorem U0_h {V : Type} [Fintype V] {G : Skeleton V} : ∀ e ∈ (∅ : Set (Σ R : V, G.Production R)), ∑ S, G.mult e.1 e.2 S = 1 := fun _ h => absurd h (Set.notMem_empty _)
theorem U0_a {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (R : V) : ¬ Relation.TransGen (G.UnitRel ∅) R R := fun h => by
  obtain ⟨_, h, -⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨p, hp, -⟩ := h
  exact absurd hp (Set.notMem_empty _)
theorem ch_adm : chG.IsAdmissibleGrammar () o := ⟨fun _ => CountFlow.UsedReaches.refl, fun _ => .step (show chG.Production () from (1 : Fin 2)) fun _ h => absurd rfl h, fun _ _ _ => one_pos⟩
theorem ch_cyc : ∃ R, Relation.TransGen (chG.UnitRel U1) R R := ⟨(), .single ⟨(0 : Fin 2), rfl, by decide⟩⟩
def y1 : chG.UnitElimChainState () := ⟨⟨SelfInlineWitness.chainSite.graph, inlineMarks SelfInlineWitness.chainSite U1, fun τ => SelfInlineWitness.chainSite.contract τ⟩,
  SelfInlineWitness.chainSite.stepChains (chG.unitElimChainInit () U1).2⟩
theorem y1_h : Relation.ReflTransGen (chG.UnitElimChainStep ()) (chG.unitElimChainInit () U1) y1 := .single ⟨SelfInlineWitness.chainSite, rfl, rfl⟩
def e1 : y1.1.1.Production () := SelfInlineWitness.chainSite.liftedProduction (0 : Fin 2)
theorem e1_h : (⟨(), (0 : Fin 2)⟩ : Σ R : Unit, chG.Production R) ∈ (y1.2 () e1).init := by
  have : y1.2 () e1 = ((chG.unitElimChainInit () U1).2 () (0 : Fin 2)).append ((chG.unitElimChainInit () U1).2 () (0 : Fin 2)) :=
    SelfInlineWitness.chainSite.stepChains_liftedProduction (chG.unitElimChainInit () U1).2 (0 : Fin 2)
  rw [this]; simp [ProdChain.append, ProdChain.toList, unitElimChainInit, ProdChain.single]
abbrev pH := halt.precondition ()
def pT : pH.Derivation (halt.reachStart ()) := someDerivation _ ((precondition_isPreconditioned_productive () (haltOn_productive _)).2 _)
/-! ### deleted and reinstated productions -/
theorem flat_prod {V : Type*} [Fintype V] {G : Skeleton V} (h : ∀ R p S, G.mult R p S = 0) : G.Productive := fun R =>
  .step (Classical.arbitrary (G.Production R)) fun S hS => absurd (h _ _ _) hS
theorem zero_not {V : Type*} [Fintype V] {G : Skeleton V} (R : V) : ¬ G.IsShareVector (fun _ _ => 0) := fun h => lt_irrefl _ (h.1 R (Classical.arbitrary _))
def dr : ChangeRecord.DeletedProductions Unit := ⟨fun _ => Unit, fun _ => inferInstance, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl⟩
def ds : ChangeRecord.ShareRecord dr := ⟨fun _ _ => 1, fun _ => 1⟩
abbrev uH := ChangeRecord.unmask halt dr
theorem uH_p : uH.Productive := flat_prod fun _ p _ => by cases p <;> rfl
theorem uH_e (R : Unit) : uH.chargedPhiAtShares o o (halt.chargedLfp o o) R = halt.chargedLfp o o R := by
  have h1 : halt.chargedLfp o o = fun _ => 1 := T0.halt_solve_one
  have hc : ∀ p : uH.Production R, uH.prodCharge o (halt.chargedLfp o o) p = 1 := fun p => by
    have : ∀ S, uH.mult R p S = 0 := fun S => by cases p <;> rfl
    simp [prodCharge, this]
  have hn : (uH.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Skeleton.n_ne_zero _ _)
  rw [chargedPhiAtShares, h1] at *
  simp only [hc, inv_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact div_self hn
def rr : ChangeRecord.RuleRecord halt Unit := ⟨fun _ => Unit, fun _ => inferInstance, fun _ => inferInstance, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => 0⟩
abbrev uA : ∀ R, Finset (halt.Production R) := fun _ => Finset.univ
theorem uA_k : halt.IsKeptSet uA := fun _ => ⟨(), Finset.mem_univ _⟩
theorem uA_m (R : Unit) : halt.IsMaskProductive uA R := halt.isMaskProductive_univ_iff.2 (haltOn_productive _ _)
theorem uA_r : ¬ halt.IsMaskRefused uA () := fun ⟨_, _, h⟩ => h (uA_m _)
abbrev mU := ChangeRecord.unmask (halt.maskSub ⟨uA, uA_k⟩) (ChangeRecord.maskRecord halt uA)
theorem mU_p : mU.Productive := flat_prod fun _ p _ => by cases p <;> rfl
abbrev mR := ChangeRecord.reinstate (halt.restrictToKept uA () (uA_m ())) (ChangeRecord.keptRestrictionRecord halt uA () (uA_m ()))
theorem mR_p : mR.Productive := flat_prod fun x p y => by
  rcases x with x | x <;> rcases y with y | y <;> rcases p with p | p <;> first | rfl | exact nomatch p
def mR0 : {R : Unit // R ∈ halt.keptReachSet uA () (uA_m ())} ⊕ {R : Unit // R ∉ halt.keptReachSet uA () (uA_m ())} := Sum.inl (halt.keptStart uA () (uA_m ()))
def kx (h : halt.IsMaskProductive uA ()) : {R : Unit // R ∈ halt.keptReachSet uA () h} := halt.keptStart uA () h
/-! ### Viterbi rounds -/
theorem vt (f : halt.Derivation () → ℝ) (σ : halt.Derivation ()) : f σ ≤ f t0 := by rw [t_eq σ t0]
/-! ### merges -/
theorem lin_v (R S : Fin 3) : FusingMergeWitness.fuseMerge.vmap R = FusingMergeWitness.fuseMerge.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) := by
  change FusingMergeWitness.fuseMap R = FusingMergeWitness.fuseMap S ↔ _
  revert R S; decide
theorem cls_b : TwoClassMergeWitness.classMerge.IsBisimulation := fun R => (TwoClassMergeWitness.classProductionMap R).bijective
theorem cls_v (R S : Fin 5) : TwoClassMergeWitness.classMerge.vmap R = TwoClassMergeWitness.classMerge.vmap S ↔ R = S ∨ (R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2) ∨ (R = 3 ∨ R = 4) ∧ (S = 3 ∨ S = 4) := by
  change TwoClassMergeWitness.classMap R = TwoClassMergeWitness.classMap S ↔ _
  revert R S; decide
theorem cls_ne (a b : Fin 5) (h : TwoClassMergeWitness.classMap a ≠ TwoClassMergeWitness.classMap b) : TwoClassMergeWitness.classMerge.vmap a ≠ TwoClassMergeWitness.classMerge.vmap b := h
theorem dup_ne {U : Type*} {A F : Type*} {a b : U} {P : U → Prop} (h : a ≠ b) (ha : P a) (hb : P b) : (Sum.inl ⟨a, ha⟩ : {x // P x} ⊕ F) ≠ Sum.inl ⟨b, hb⟩ :=
  fun e => h (congrArg Subtype.val (Sum.inl.inj e))

theorem conF_t0 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : halt.TreeAutomaton Q) (hs : ¬ 𝒜.IsConstrainRefused ()) (τ) :
    𝒜.constrainedForget () hs τ = some t0 := (conF_h 𝒜 () hs τ).trans (congrArg some (t_eq _ _))
theorem syF_t0 {Q : Type} [Fintype Q] [DecidableEq Q] (𝒮 : halt.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))
    (q : Q) (hr : 𝒮.graph.IsMaskProductive κ ⟨(), q⟩) (t) : ChapterVII.syncForget 𝒮 κ () q hr t = some t0 :=
  (syF_h 𝒮 κ () q hr t).trans (congrArg some (t_eq _ _))
theorem sD2 : sD < sD + 2 - 0 := by omega
theorem sD0 : sD < 0 + sD + 1 := by omega

end
end HY.Store.B1
