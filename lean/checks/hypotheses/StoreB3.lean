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
/- StoreB3.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.B3
noncomputable section
open PricedGrammars.Book
abbrev o {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
abbrev t0 := B1.t0
theorem sv {a b c d : Prop} (h : a ∧ b ∧ c ∧ d) : b := h.2.1
theorem ch {a b c d : Prop} (h : a ∧ b ∧ c ∧ d) : c := h.2.2.1
theorem pm1 {α : Type*} {X Y : α} {P Q : α → α → Prop} (H : ∀ Pd M, Pd = X → M = Y → P Pd M ∧ Q Pd M) : P X Y := (H X Y rfl rfl).1
theorem pm2 {α : Type*} {X Y : α} {P Q R : α → α → Prop} (H : ∀ Pd M, Pd = X → M = Y → P Pd M ∧ Q Pd M ∧ R Pd M) : Q X Y := (H X Y rfl rfl).2.1
/-! ### automata at halt -/
theorem acc (τ : halt.Derivation ()) : N.acceptAll.IsAcceptedBy τ := by
  have h : N.acceptAll.IsAcceptedBy t0 := ⟨(), Finset.mem_singleton_self _, by simp [haltTreeAt, TreeAutomaton.evalState, N.acceptAll]⟩
  rwa [B1.t_eq τ t0]
abbrev AA := N.acceptAll.prod N.acceptAll
theorem AA_acc : AA.IsAcceptedBy t0 := (TreeAutomaton.isAcceptedBy_prod_iff _ _ t0).2 ⟨acc _, acc _⟩
theorem AA_r : ¬ AA.IsConstrainRefused () := AA.not_isConstrainRefused_of_isAcceptedBy AA_acc
theorem hP_sub : halt.IsSubcriticalLaw (halt.chart o o) := by
  rw [show halt.chart o o = haltRows from N.halt_one_law]; exact haltRows_subcritical
theorem hP_pos : halt.IsPositiveLaw (halt.chart o o) := by
  rw [show halt.chart o o = haltRows from N.halt_one_law]; exact haltRows_positive
theorem ev_pos {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : halt.TreeAutomaton Q) {q : Q} (h : 𝒜.evalState t0 = some q) :
    0 < 𝒜.evalProb (halt.chart o o) () q :=
  𝒜.evalProb_pos_of_isMaskProductive B1.hP1_p hP_sub hP_pos ((𝒜.isMaskProductive_stateGraph_iff).2 ⟨t0, h⟩)
theorem AA_ev (k : Unit × Unit) : AA.evalState t0 = some k := by
  obtain ⟨q, _, h⟩ := AA_acc
  rw [h, Subsingleton.elim q k]
/-! ### depth -/
abbrev gK : ℕ := B1.sD + 1
theorem gK_r : ¬ halt.IsGrowRefused () gK := B1.g_nr _ (Nat.le_succ _)
theorem f_r : ¬ halt.IsFullRefused () 1 := by
  rw [halt.not_isFullRefused_iff]
  have h : ∃ e, e ∈ halt.fullMask 1 (depthStart () 1) := by
    have hg := (halt.not_isGrowRefused_iff () 1).1 (fun h => (halt.isGrowRefused_iff ()).1 h ⟨t0, by
      simp [haltTreeAt, DerivationLaw.height]
      exact fun i => i.2.elim0⟩)
    obtain ⟨e, he⟩ := nonempty_unmasked_of_isMaskProductive _ _ hg
    exact ⟨e, (halt.mem_fullMask e).2 ⟨he, Or.inl rfl⟩⟩
  obtain ⟨e, he⟩ := h
  exact .step e he fun S hS => absurd (by rfl) hS
/-! ### duplicate, replicate, product -/
theorem rep_p : (ReplicatingDuplication.replicateGraph halt (fun _ => Unit)).Productive := B1.flat_prod fun _ _ _ => rfl
abbrev R := ReachLabelWitness.graph
theorem R_a : R.IsAdmissibleGrammar true o := B1.rl_adm
theorem R_p : R.Productive := R_a.2
theorem R_step : R.IsAdmissibleGrammar true ((stepAll.family Bool).charge R) := stepAll_admissible R_a.1 R_p
def fO : ∀ (X : Bool) (p : R.Production X), (Σ S : Bool, Fin (R.mult X p S)) → Unit := fun _ _ _ => ()
def fS : ∀ p : R.Production false, (Σ S : Bool, Fin (R.mult false p S)) → Unit → Unit := fun _ _ _ => ()
theorem dup_p : (R.duplicate false Unit fO fS).Productive := duplicate_productive R false Unit fO fS R_p
def dupD : (R.duplicate false Unit fO fS).Derivation (Skeleton.dupStart false Unit (show true ≠ false by decide)) := someDerivation _ (dup_p _)
instance (X : Unit) (p : halt.Production X) : IsEmpty (halt.ChildRef p) := ⟨fun x => x.2.elim0⟩
def sy : halt.Synchronization halt := ⟨fun p₁ p₂ => some (Equiv.equivOfIsEmpty _ _)⟩
theorem sy_r : ¬ sy.IsProductRefused () () := by
  rw [Synchronization.not_isProductRefused_iff]
  exact .step ((), ()) (by simp [Synchronization.pairedKept, sy]; exact Finset.mem_univ _) fun T hT => absurd rfl hT
def syD : (sy.product () () sy_r).Derivation (sy.productStart () () sy_r) := B1.rkD _
theorem sy_safe : (sy.product () () sy_r).IsSafeLaw (sy.expertRows () () sy_r (halt.chart o o) (halt.chart o o)) :=
  let h := sy.expertRows_chart_safe () () B1.ha B1.ha B1.hs B1.hs sy_r
  ⟨h.1, h.2.1, h.2.2.1⟩
/-! ### the lift -/
abbrev sg := ChapterVII.stayGrammar
abbrev cb := ChapterVII.closedBlocks
theorem s_adm : sg.IsAdmissibleGrammar () o := ⟨fun _ => CountFlow.UsedReaches.refl, B1.stay_prod, fun _ _ _ => one_pos⟩
theorem s_lp : (BlockLift.liftGraph sg cb).Productive := BlockLift.liftGraph_productive _ cb B1.stay_prod
theorem h_lp : (BlockLift.liftGraph halt ∅).Productive := BlockLift.liftGraph_productive _ ∅ (haltOn_productive _)
theorem cF_t : B1.cF.HasSkeletonTicket := fun _ _ _ _ _ _ _ => one_pos
theorem cF_a : halt.IsAdmissibleGrammar () (B1.cF.charge halt) := B1.ha
def l0 : (BlockLift.liftGraph halt ∅).Derivation () := BlockLift.embed halt ∅ t0
theorem no_b (β : ↥(BlockLift.blocksAt halt ∅ ())) : False := by
  have := ((BlockLift.mem_blocksAt _).1 β.2).1
  exact absurd this (Finset.notMem_empty _)
theorem ent {G : Skeleton Unit} (x : G.Derivation ()) : CountableResidual.treeEntropy G (fun τ => (Measure.dirac x : Measure (G.Derivation ())) {τ}) ≠ ⊤ := by
  have : CountableResidual.treeEntropy G (fun τ => (Measure.dirac x : Measure (G.Derivation ())) {τ}) = 0 := by
    unfold CountableResidual.treeEntropy
    rw [ENNReal.tsum_eq_zero]
    intro τ
    by_cases h : x = τ
    · subst h; simp
    · have h0 : (Measure.dirac x : Measure (G.Derivation ())) {τ} = 0 := by rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [h]
      simp [h0]
  rw [this]; exact ENNReal.zero_ne_top
theorem siz : ∫⁻ τ, (DerivationLaw.nodeCount (BlockLift.unfold halt ∅ τ) : ℝ≥0∞) ∂(Measure.dirac l0) ≠ ⊤ := by
  rw [lintegral_dirac]; exact ENNReal.natCast_ne_top _
theorem l_eq (τ : (BlockLift.liftGraph halt ∅).Derivation ()) : τ = l0 := by
  match τ with
  | .node (.inl p) c => exact congrArg (Derivation.node (G := BlockLift.liftGraph halt ∅) (R := ()) (.inl p)) (funext fun S => funext fun i => Fin.elim0 i)
  | .node (.inr β) c => exact (no_b β).elim
theorem one_f (σ : halt.Derivation ()) : (BlockLift.fiber halt ∅ σ).ncard = 1 :=
  Set.ncard_eq_one.2 ⟨l0, Set.eq_singleton_iff_unique_mem.2 ⟨B1.t_eq _ _, fun τ _ => l_eq τ⟩⟩
abbrev sL : sg.ProdFun := ChapterII.stayGrammarLaw (1/2)
theorem hQ : sg.IsSafeLaw sL := A2.stay_safe (1/2) (by norm_num) (by norm_num)
def sm : sg.ProdFun := sg.chartInv o (sL)
theorem sm_h : sg.IsShareVector sm := T0.inv_share hQ
theorem sm_c : sg.chart o sm = sL := T0.inv_chart hQ
theorem q2 (p : Bool) : sL () p = 1/2 := by cases p <;> norm_num [sL, ChapterII.stayGrammarLaw]
def l3 : (BlockLift.liftGraph sg cb).ProdFun := fun _ e => Sum.elim (fun p : Bool => if p then 9 / 10 else 1 / 20) (fun _ => 1 / 20) e
def wt := ChapterVII.witness_closedBlockGrammar_divergence_gt _ q2 l3 (fun _ => rfl)
theorem l3_p : (BlockLift.liftGraph sg cb).IsProperLaw l3 := wt.choose_spec.choose
def lμ : Measure ((BlockLift.liftGraph sg cb).Derivation ()) := (BlockLift.liftGraph sg cb).derivationMeasure l3 l3_p ()
theorem l3_s : (BlockLift.liftGraph sg cb).IsSubcriticalLaw l3 := (BlockLift.closedBlock_liftLaw (μ₀ := l3) (fun _ => rfl)).2
theorem l3_pos : (BlockLift.liftGraph sg cb).IsPositiveLaw l3 := by
  rintro _ (p | β)
  · cases p
    · exact (by norm_num : (0:ℝ) < 1/20)
    · exact (by norm_num : (0:ℝ) < 9/10)
  · exact (by norm_num : (0:ℝ) < 1/20)
theorem lμ_ne (τ) : lμ {τ} ≠ 0 := Skeleton.derivationMeasure_singleton_ne_zero _ l3_p l3_pos l3_s τ
instance : IsProbabilityMeasure lμ := Skeleton.isProbabilityMeasure_derivationMeasure_of_ne_zero (lμ_ne B1.blkD) ()
theorem fin1 (h : sg.IsProperLaw (sg.chart o sm)) : InformationTheory.discDiv (fun τ => (Measure.map (BlockLift.embed sg cb) (sg.derivationMeasure (sg.chart o sm) h ())) {τ}) (fun τ => lμ {τ}) ≠ ⊤ := by
  revert h
  rw [sm_c]
  intro h
  exact ne_top_of_lt wt.choose_spec.choose_spec.2.2.2
theorem occ : BlockLift.IsBlocksOf sg cb (Set.univ : Set (sg.Derivation ())) := by
  intro β hβ
  have := B1.theB.2
  obtain rfl := Finset.mem_singleton.1 hβ
  exact ⟨((BlockLift.mem_blocksAt _).1 this).2, .node (show sg.Production () from true) fun _ _ => .node (show sg.Production () from false) fun _ j => j.elim0, trivial, .here (.node _ fun _ _ => .node _ fun _ j => j.elim0)⟩
theorem dne {α : Type*} [MeasurableSpace α] (x : α) : (Measure.dirac x : Measure α) {x} ≠ 0 := by
  have : (1 : ℝ≥0∞) ≤ (Measure.dirac x : Measure α) {x} := le_trans (by simp) (Measure.le_dirac_apply)
  intro h; rw [h] at this; exact absurd this (by simp)
/-! ### marked spans -/
theorem rm (τ : halt.Derivation ()) (n : ℕ) : TokenChecker.RespectsFrom B1.hb ∅ τ n := by
  rw [B1.t_eq τ t0]
  exact ⟨fun ⟨m, hm, _⟩ => absurd hm (Finset.notMem_empty _), fun _ k => Fin.elim0 k⟩
theorem mw : ∃ τ : halt.Derivation (), B1.hb.yield τ = B1.hw ∧ TokenChecker.RespectsMarks B1.hb ∅ τ := ⟨t0, rfl, rm _ 0⟩
theorem mR : (halt.stateSynchronizer _).graph.IsMaskProductive (TokenChecker.markedSpanForm B1.hb B1.hw ∅) ⟨(), (some 0, some (Fin.last B1.hw.length))⟩ := TokenChecker.markedSpanForm_isMaskProductive mw
theorem mS : (⟨(), (some 0, some (Fin.last B1.hw.length))⟩ : Σ _ : Unit, _) ∈ (halt.stateSynchronizer _).graph.keptReachSet (TokenChecker.markedSpanForm B1.hb B1.hw ∅) ⟨(), (some 0, some (Fin.last B1.hw.length))⟩ mR :=
  (mem_keptReachSet _ _ _).2 .refl
theorem flat_r {V : Type*} [Fintype V] {G : Skeleton V} {u} (h : ∀ R p S, G.mult R p S = 0) {a b : V} (H : CountFlow.UsedReaches G u a b) : b = a := by
  cases H with
  | refl => rfl
  | step _ q _ hm => exact absurd (h _ _ _) hm
theorem mN : (⟨(), (some 0, some 0)⟩ : Σ _ : Unit, Option (Fin (B1.hw.length + 1)) × Option (Fin (B1.hw.length + 1))) ∉ (halt.stateSynchronizer _).graph.keptReachSet (TokenChecker.markedSpanForm B1.hb B1.hw ∅) ⟨(), (some 0, some (Fin.last B1.hw.length))⟩ mR := fun h => by
  have h' := flat_r (fun _ _ _ => rfl) ((mem_keptReachSet _ _ _).1 h)
  have hl : B1.hw.length = 1 := by simp [B1.hw, haltTreeAt, bodyOf, Skeleton.BodyAssignment.yield, Skeleton.Body.fill, Skeleton.BodyItem.fill]
  simp [Fin.ext_iff, hl] at h'
theorem fg {Q : Type} [Fintype Q] [DecidableEq Q] (𝒮 : halt.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x)) {x : Σ _ : Unit, Q} (hr : 𝒮.graph.IsMaskProductive κ x)
    {y : Σ _ : Unit, Q} (h : y ∈ 𝒮.graph.keptReachSet κ x hr) (t : (𝒮.atStart κ x hr).Derivation ⟨y, h⟩) : 𝒮.forget κ hr h t = some t0 :=
  (𝒮.forget_eq_runEquiv κ hr h t).trans (congrArg some (B1.t_eq _ _))
/-! ### orphans -/
abbrev P := ParentSplitWitness.grammar
def pA : ∀ R, Finset (P.Production R) := fun _ => {(1 : Fin 2)}
theorem pA_k : P.IsKeptSet pA := fun _ => ⟨(1 : Fin 2), Finset.mem_singleton_self _⟩
theorem pA_m : P.IsMaskProductive pA 0 := .step (show P.Production 0 from (1 : Fin 2)) (Finset.mem_singleton_self _) fun S h => absurd rfl h
theorem P_r : P.Reach 0 1 := P.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show P.Production 0 from (0 : Fin 2)) (by decide)
theorem pA_n (T : Fin 2) (h : CountFlow.UsedReaches P (fun T q => q ∈ pA T) 0 T) : T = 0 := by
  induction h with
  | refl => rfl
  | step _ q hq hm => obtain rfl := Finset.mem_singleton.1 hq; exact absurd rfl hm
theorem pA_o : P.IsMaskOrphan pA 0 1 := ⟨P_r, fun h => absurd (pA_n _ h) (by decide)⟩
theorem pA_q (T : Fin 2) (p : P.Production T) (h : P.mult T p 1 ≠ 0) : p ∉ pA T := fun hp => by
  obtain rfl := Finset.mem_singleton.1 hp; exact h rfl
theorem P_a : Condensation.IsAcyclicComponent P 0 := ⟨ParentSplitWitness.grammar_component_zero, fun ⟨p, hp⟩ => by
  revert p; decide⟩
theorem s_cyc : ¬ Condensation.IsAcyclicComponent sg () := fun h => h.2 ⟨(show sg.Production () from true), by decide⟩
theorem s_lin : Condensation.IsLinearComponent sg () := ⟨s_cyc, fun S _ p => by
  unfold Condensation.stayMult
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
  cases S; revert p; decide⟩
abbrev sA : ∀ R, Finset (sg.Production R) := fun _ => Finset.univ
theorem sA_m : sg.IsMaskProductive sA () := sg.isMaskProductive_univ_iff.2 (B1.stay_prod _)
theorem e_ref : halt.IsMaskRefused (fun _ => ∅) () := ⟨(), .refl, fun h => by cases h with | step p hp _ => exact absurd hp (Finset.notMem_empty _)⟩
def nG : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if S = false ∧ (p = true ∨ R = false) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem nG_f (R : Bool) (h : nG.IsProductive R) : R = true := by
  induction h with
  | @step R p h ih =>
    cases R
    · exact ih false (by simp [nG])
    · rfl
theorem nG_t : nG.IsProductive true := .step (show nG.Production true from false) fun S h => absurd (by simp [nG]) h
theorem nG_o : nG.IsRestrictionOrphan true false := ⟨nG.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show nG.Production true from true) (by simp [nG]), fun hs h => by
  rw [mem_productiveReachSet] at h
  cases h with
  | step _ q hq hm => exact absurd (nG_f _ ((mem_productiveMask _).1 hq _ hm)) (by decide)⟩
theorem visR : ResidualLedger.visitCount halt () t0 ≠ 0 := by simp [ResidualLedger.visitCount, haltTreeAt]
/-! ### merges -/
@[reducible] def g3 : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S ≠ 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
@[reducible] def g2 : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S ≠ 0 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def gm (R : Fin 3) : Fin 2 := if R = 0 then 0 else 1
def gc : GrammarCoarsening.Coarsening g3 g2 := GrammarCoarsening.Coarsening.ofRefCount gm (fun _ p => p) (by decide)
def gμ' : Merge g3 0 g2 where
  toCoarsening := gc
  vmap_surjective := by change Function.Surjective gm; decide
  start_fiber := by change ∀ R, gm R = gm 0 → R = 0; decide
  emap_onto A q := by
    fin_cases A
    · exact ⟨0, q, rfl⟩
    · exact ⟨1, q, rfl⟩
theorem gμ_b : gμ'.IsBisimulation := fun _ => Function.bijective_id
theorem g3_p : g3.Productive := fun _ => .step (show g3.Production _ from (1 : Fin 2)) fun S h => absurd (by simp [g3]) h
theorem g3_r (S : Fin 3) (h : S ≠ 0) : g3.Reach 0 S := g3.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show g3.Production 0 from (0 : Fin 2)) (by simp [g3, h])
theorem g3_a : g3.IsAdmissibleGrammar 0 o := ⟨fun R => by
  by_cases h : R = 0
  · rw [h]; exact CountFlow.UsedReaches.refl
  · exact g3_r R h, g3_p, fun _ _ _ => one_pos⟩
def g3m : g3.ProdFun := fun R p => if R = 1 then (if (show Fin 2 from p) = 0 then 1/2 else 3/2) else 1
theorem g3m_h : g3.IsShareVector g3m := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold g3m; split_ifs <;> norm_num
  · have h1 : (g3.n R : ℝ) = 2 := by simp [Skeleton.n]
    rw [h1]
    refine (Fin.sum_univ_two (fun p : Fin 2 => g3m R p)).trans ?_
    unfold g3m
    by_cases h : R = 1 <;> simp [h] <;> norm_num
theorem g3_l (R : Fin 3) (h : R ≠ 0) (p : g3.Production R) : g3.chart o g3m R p = g3m R p * (g3.chargedLfp o g3m R / 2) := by
  have h1 : ∀ S, g3.mult R p S = 0 := fun S => by simp [g3, h]
  rw [chart_eq, pricingOutput_apply]
  have h2 : g3.prodCharge o (g3.chargedLfp o g3m) p = 1 := by
    unfold Skeleton.prodCharge
    rw [Finset.sum_eq_zero fun S _ => by rw [h1 S]; simp, add_zero]
  have h3 : (g3.n R : ℝ) = 2 := by simp [Skeleton.n]
  change g3m R p * _ / (_ * g3.prodCharge o (g3.chargedLfp o g3m) p) = _
  rw [h2, h3]; ring
theorem g3_d : ¬ gμ'.ChargeConsistent (g3.chart o g3m) := fun h => by
  have h0 := h 1 2 (0 : Fin 2) (0 : Fin 2) rfl
  have h1 := h 1 2 (1 : Fin 2) (1 : Fin 2) rfl
  have hp := (ChargedChartBijection.chart_mem g3_p (charge_one _) g3m_h).2.1 2 (0 : Fin 2)
  have e0 := (g3_l 1 (by decide) (0 : Fin 2)).symm.trans (h0.trans (g3_l 2 (by decide) (0 : Fin 2)))
  have e1 := (g3_l 1 (by decide) (1 : Fin 2)).symm.trans (h1.trans (g3_l 2 (by decide) (1 : Fin 2)))
  have hp := hp.trans_eq (g3_l 2 (by decide) (0 : Fin 2))
  simp [g3m] at e0 e1 hp
  linarith
/-! ### unit duplication -/
theorem uc_hs : (0 : Fin 2) ≠ 1 := by decide
def uO : ∀ (X : Fin 2) (p : P.Production X), (Σ S : Fin 2, Fin (P.mult X p S)) → Unit := fun _ _ _ => ()
def uS : ∀ p : P.Production 1, (Σ S : Fin 2, Fin (P.mult 1 p S)) → Unit → Unit := fun _ _ _ => ()
theorem P_c : ¬ Condensation.IsAcyclicComponent P 1 := fun h => h.2 ⟨(show P.Production 1 from (0 : Fin 2)), by decide⟩
theorem comp0 {S : Fin 2} : S ∈ Condensation.component P 0 ↔ S = 0 := by rw [ParentSplitWitness.grammar_component_zero, Finset.mem_singleton]
theorem comp1 : (0 : Fin 2) ∉ Condensation.component P 1 := fun h => by
  have := Condensation.component_eq_of_mem P h
  rw [ParentSplitWitness.grammar_component_zero] at this
  exact absurd (this ▸ Condensation.mem_component_self P 1) (by simp)
theorem us (hS : (0 : Fin 2) ≠ 1) (T') : ¬ Condensation.ReachByStep (P.duplicate 1 Unit uO uS) T' (Sum.inl ⟨0, hS⟩) := fun h => by
  obtain ⟨U, -, p, h⟩ := Relation.TransGen.tail'_iff.mp h
  have := (P.duplicationCoarsening 1 Unit uO uS).mult_vmap_ne_zero _ h
  have h2 := ParentSplitWitness.grammar_eq_one_of_mult_ne_zero this
  exact absurd h2 (show (0 : Fin 2) ≠ 1 by decide)
theorem uc : (P.duplicationMerge 1 Unit uO uS uc_hs).IsCutPreserving := by
  refine GrammarCoarsening.Coarsening.isCutPreserving_of_component_iff _ fun R' S' => ?_
  rcases S' with ⟨S, hS⟩ | k <;> rcases R' with ⟨R, hR⟩ | j
  · have hR0 : R = 0 := by have h : R ≠ 1 := hR; omega
    have hS0 : S = 0 := by have h : S ≠ 1 := hS; omega
    subst hR0 hS0
    exact ⟨fun _ => Condensation.mem_component_self P 0, fun _ => Condensation.mem_component_self _ _⟩
  · have hS0 : S = 0 := by have h : S ≠ 1 := hS; omega
    subst hS0
    exact ⟨fun h => ((Condensation.mem_component_iff _ _ _).1 h).elim
      (fun h => absurd h (by simp)) fun h => absurd h.1 (us _ _), fun h => absurd h comp1⟩
  · have hR0 : R = 0 := by have h : R ≠ 1 := hR; omega
    subst hR0
    exact ⟨fun h => ((Condensation.mem_component_iff _ _ _).1 h).elim
      (fun h => absurd h (by simp)) fun h => absurd h.2 (us _ _), fun h => absurd (comp0.1 h) (show (1 : Fin 2) ≠ 0 by decide)⟩
  · exact ⟨fun _ => Condensation.mem_component_self P 1, fun _ => Condensation.mem_component_self _ _⟩
/-! ### the rest -/
theorem par1 (w : List Unit) : B1.hb.parseCount () w ≤ ((1 : ℕ) : ℕ∞) := by
  exact_mod_cast (B1.hb.unambiguous_iff_parseCount_le_one).1 (fun a b _ => B1.t_eq a b) w
def pn : ℕ → ProbabilityMeasure (halt.Derivation ()) := fun _ => ⟨Measure.dirac t0, inferInstance⟩
theorem rs (R : Unit) (p : halt.Production R) (hp : p ∈ LabeledCopy.reachKeptSet halt () R) : ∑ k ∈ LabeledCopy.reachKeptSet halt () R, (o : halt.ProdFun) R k ≠ 0 :=
  (Finset.sum_pos (fun _ _ => one_pos) ⟨p, hp⟩).ne'
theorem run1 : Nonempty (B1.sy.Run B1.kp () t0 ()) :=
  (run_transitionMask_nonempty_iff N.acceptAll t0 ()).2 (by simp [haltTreeAt, TreeAutomaton.evalState, N.acceptAll])
theorem run0 : IsEmpty (B1.sy.Run (fun _ => ∅) () t0 ()) := ⟨fun r => by
  have := B1.sy.isMaskProductive_of_run _ () t0 () r
  cases this with | step p hp _ => exact absurd hp (Finset.notMem_empty _)⟩
theorem plm : (halt.stateSynchronizer (Unit × Unit)).graph.IsMaskProductive (B1.tk.pairLabelMask B1.hb) ⟨(), ((), ())⟩ :=
  (Synchronizer.isMaskProductive_iff_exists _ _ _).2 ⟨t0, (B1.tk.run_pairLabelMask_nonempty_iff B1.hb t0 () ()).2 rfl⟩
theorem tt1 : NamedLaw.treeTotal haltRows () ≠ 0 := by
  have h : ScoreTransform.derivFactor (fun T p => ENNReal.ofReal (haltRows T p)) t0 ≤ NamedLaw.treeTotal haltRows () := ENNReal.le_tsum t0
  refine (lt_of_lt_of_le ?_ h).ne'
  change 0 < ENNReal.ofReal (haltRows () ()) * ∏ c : Σ S : Unit, Fin (halt.mult () () S), _
  rw [Finset.prod_eq_one fun x _ => Fin.elim0 x.2, mul_one]
  exact ENNReal.ofReal_pos.2 (haltRows_positive _ _)
def W0 : WeightedAutomaton Unit Unit where
  start _ := 0
  final _ := 0
  Step _ := 0
  start_nonneg _ := le_rfl
  final_nonneg _ := le_rfl
  Step_nonneg _ _ _ := le_rfl
theorem W0_h (τ : halt.Derivation ()) : (0 : Measure (halt.Derivation ())) {τ} = ENNReal.ofReal (Skeleton.Derivation.prob haltRows τ * W0.wordWeight (B1.hb.yield τ)) / 1 := by
  simp [WeightedAutomaton.wordWeight, W0]
def cor : ProdCorrespondence halt halt := ⟨fun _ _ => True⟩
def ag : halt.ReachAgreement halt () () where
  ruleEquiv := Equiv.refl _
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl
theorem ag_h (e' : GrammarCoarsening.Prods halt) (e : GrammarCoarsening.Prods halt) : ∃ (S : {S : Unit // halt.Reach () S}) (p : halt.Production S.1), e = ⟨S.1, p⟩ ∧ e' = ⟨(ag.ruleEquiv S).1, ag.productionEquiv S p⟩ :=
  ⟨⟨(), .refl⟩, (), rfl, rfl⟩
theorem hv : 0 < Skeleton.Derivation.visitCount () t0 := N.halt_visit

end
end HY.Store.B3
