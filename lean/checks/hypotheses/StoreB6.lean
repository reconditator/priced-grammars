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
/- StoreB6.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.B6
noncomputable section
open PricedGrammars.Book
/-! ### self loop: plug-in at one tree with one stay and one stop -/
abbrev rs := RigidSelfLoopWitness.skeleton
abbrev law := StayExitInference.law
def oo {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
theorem oo_s {V : Type*} [Fintype V] {G : Skeleton V} : G.IsShareVector oo := share_one _
theorem rs_adm : rs.IsAdmissibleGrammar () oo := ⟨fun _ => CountFlow.UsedReaches.refl, RigidSelfLoopWitness.skeleton_productive, fun _ _ _ => one_pos⟩
def rT0 : rs.Derivation () := A7.leaf rs () false (fun _ => rfl)
def rT : rs.Derivation () := .node true fun _ _ => rT0
def rC : rs.Corpus () := ⟨1, fun _ => rT, fun _ => 1, fun _ => one_pos⟩
theorem rT_c (p : Bool) : DerivationLaw.derivProductionCount rs (R := ()) p rT = 1 := by
  classical
  rw [← VisitationNeumann.useCount_cast]
  have hu : rT.uses = (⟨(), (true : Bool)⟩ : (T : Unit) × rs.Production T) ::ₘ {(⟨(), (false : Bool)⟩ : (T : Unit) × rs.Production T)} := by
    rw [rT, Skeleton.Derivation.uses]
    congr 1
  have : Skeleton.Derivation.useCount (⟨(), p⟩ : (T : Unit) × rs.Production T) rT = 1 := by
    unfold Skeleton.Derivation.useCount
    rw [hu]; cases p <;> simp [Multiset.count_cons, Multiset.count_singleton]
  rw [this]; simp
theorem rC_count : rC.count = fun _ _ => 1 := by
  funext R p
  change ∑ _i : Fin 1, (1:ℝ) * (DerivationLaw.derivProductionCount rs p rT).toReal = _
  rw [rT_c]; simp
theorem rC_out : ChapterVI.plugInOutputAt false rC oo oo = law (1/2) := by
  funext R p
  have hm : rs.ruleMass rC.count () = 2 := by
    rw [rC_count]; change ∑ _p : Bool, (1:ℝ) = 2; simp
  have hv : rC.IsVisited () := by
    change 0 < rs.ruleMass rC.count (); rw [hm]; norm_num
  refine ((ChapterVI.isCountSystemSolution_plugInChargeAt rs () oo rs_adm false oo oo_s rC).2.2.2.2.2 () hv p).trans ?_
  change rC.count () p / rs.ruleMass rC.count () = _
  rw [hm, rC_count]; cases p <;> norm_num [law, StayExitInference.law]
abbrev rP := ChapterVI.plugInOutputAt false rC oo oo
theorem rE (x : ℝ) (h0 : 0 < x) (h1 : x < 2) : rs.sizeTiltExpectedSize rP x () = ENNReal.ofReal (1 / (1 - x * (1/2))) := by
  rw [show rP = law (1/2) from rC_out]; exact SelfLoopTiltOrderWitness.sizeTiltExpectedSize_law (by norm_num) (by norm_num) h0 (by linarith)
theorem rW (x : ℝ) (h0 : 0 < x) (h1 : x < 2) : ENNReal.ofReal x < rs.sizeWall rP () := by
  rw [show rP = law (1/2) from rC_out]
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (show x < (x + 2)/2 by linarith)) (Skeleton.ofReal_le_sizeWall (by linarith) ?_)
  rw [SelfLoopTiltOrderWitness.sizeTransform_law (by norm_num) (by norm_num) (by linarith) (by linarith)]
  exact ENNReal.ofReal_ne_top
theorem rL : ∃ x₀ x₁ : ℝ, 0 < x₀ ∧ x₀ < x₁ ∧ ENNReal.ofReal x₁ < rs.sizeWall rP () ∧
      rs.sizeTiltExpectedSize rP x₀ () < ENNReal.ofReal 3 ∧ ENNReal.ofReal 3 < rs.sizeTiltExpectedSize rP x₁ () := by
  refine ⟨1, 3/2, one_pos, by norm_num, rW _ (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [rE _ (by norm_num) (by norm_num)]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  · rw [rE _ (by norm_num) (by norm_num)]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
theorem rX : 0 < (1:ℝ) ∧ ENNReal.ofReal 1 < rs.sizeWall rP () ∧ rs.sizeTiltExpectedSize rP 1 () = ENNReal.ofReal 2 :=
  ⟨one_pos, rW _ (by norm_num) (by norm_num), by rw [rE _ (by norm_num) (by norm_num)]; norm_num⟩
theorem rP_pos (R : Unit) (p : rs.Production R) : 0 < rP R p := by
  rw [show rP = law (1/2) from rC_out]; exact StayExitInference.law_isPositiveLaw (by norm_num) (by norm_num) R p
abbrev rCP := ChapterVI.sizeTiltRows_plugInOutputAt_closest_pricing rs () oo rs_adm false oo oo_s rC 2 1 rP_pos rX
/-! ### critical: branch or halt -/
abbrev bh := branchOrHalt
theorem bh_adm : bh.IsAdmissibleGrammar () oo := ⟨boom_preconditioned (), branchOrHalt_productive, fun _ _ _ => one_pos⟩
theorem bh_univ (C : Finset Unit) (h : C ∈ cycComponents bh) : C = Finset.univ := by
  obtain ⟨R, -, rfl⟩ := (mem_cycComponents _ _).1 h; exact boom_component R
theorem bh_cR : (bh.meanMatrix critRows).componentRadius (Finset.univ : Finset Unit) = 1 := by
  change ((bh.meanMatrix critRows).blockOn ((Finset.univ : Finset Unit) : Set Unit)).realRadius = 1
  rw [show (bh.meanMatrix critRows).blockOn ((Finset.univ : Finset Unit) : Set Unit) = bh.meanMatrix critRows from by
    ext i j; simp [Matrix.blockOn]]
  exact critRows_radius
theorem bh_crit : PricedGrammars.Skeleton.IsCriticalComponent bh critRows Finset.univ := ⟨boom_mem_cyc, bh_cR⟩
theorem bh_gen (C C' : Finset Unit) (h : PricedGrammars.Skeleton.IsCriticalComponent bh critRows C) (h' : PricedGrammars.Skeleton.IsCriticalComponent bh critRows C') (hn : C ≠ C') :
    ¬∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs bh) T T' :=
  absurd ((bh_univ C h.1).trans (bh_univ C' h'.1).symm) hn
theorem bh_reach (R : Unit) : bh.ReachesCritical critRows R := ⟨Finset.univ, bh_crit, R, Finset.mem_univ _, .refl⟩
theorem sub_wall : bh.sizeWall subRows () < ⊤ := (Skeleton.sizeWall_ne_top_of_infinite subRows_positive (DerivationCount.infinite_derivation_of_cyclic
    ((absorbing_iff_productive _).2 branchOrHalt_productive) ⟨(), Relation.TransGen.single boom_refs, Relation.TransGen.single boom_refs⟩)).lt_top
theorem sub_wall_pos : 0 < (bh.sizeWall subRows ()).toReal := Skeleton.toReal_sizeWall_pos subRows_proper.1 sub_wall
theorem sub_fin : BranchingGap.sizeTransform bh subRows (bh.sizeWall subRows ()).toReal () ≠ ⊤ :=
  BranchingGap.sizeTransform_ne_top_of_forall_lt branchOrHalt_productive subRows_positive (boom_branching ()) sub_wall_pos
    fun y hy hyx => Skeleton.sizeTransform_ne_top_of_lt_sizeWall ((ENNReal.ofReal_lt_iff_lt_toReal hy.le sub_wall.ne).2 hyx)
/-! ### shrinkToward on halt -/
theorem hu {m : halt.ProdFun} (h : halt.IsClosedShare m) : m = oo := by
  funext R p
  have h1 := h.2 R
  have h2 : ∑ q : halt.Production R, m R q = m R p := Fintype.sum_eq_single p fun q hq => absurd (Subsingleton.elim (α := Unit) q p) hq
  have h3 : (halt.n R : ℝ) = 1 := by simp [Skeleton.n]
  change ∑ q : halt.Production R, m R q = _ at h1
  rw [h2, h3] at h1; exact h1
abbrev oc : halt.IsClosedShare oo := ⟨fun _ _ => zero_le_one, oo_s.2⟩
/-! ### observation data -/
theorem h_fed (cut : Bool) (d : halt.ObservationData ()) : PricedGrammars.Skeleton.IsFedAt cut halt oo d oo := halt.isFed_arm_of_isShareVector B1.ha cut d oo_s
theorem h_cl {cut : Bool} {d : halt.ObservationData ()} {m} (h : PricedGrammars.Skeleton.IsFedAt cut halt oo d m) : m = oo := by
  cases cut
  · exact hu (IsFed.isClosedShare h)
  · exact hu (IsCutFed.isClosedShare h)
theorem h_step (cut : Bool) (d : halt.ObservationData ()) : ChapterVI.emStepAt cut halt oo oo d oo = oo := by
  have h := halt.isFed_arm_emStep B1.ha cut oo_s d (h_fed cut d)
  exact h_cl (cut := cut) h
theorem h_it (d : halt.ObservationData ()) (k : ℕ) : ChapterVI.emIterateAt false halt oo oo d oo k = oo := by
  change (halt.emStep oo oo d)^[k] oo = oo
  exact Function.iterate_fixed (h_step false d) k
theorem h_lim (d : halt.ObservationData ()) : MapClusterPt (oo : halt.ProdFun) atTop fun k => ChapterVI.emIterateAt false halt oo oo d oo k := by
  simp only [h_it]; exact tendsto_const_nhds.mapClusterPt
theorem h_finite (d : halt.ObservationData ()) : {m' : halt.ProdFun | halt.IsShareVector m' ∧ ChapterVI.emStepAt false halt oo oo d m' = m'}.Finite :=
  (Set.finite_singleton (oo : halt.ProdFun)).subset fun m hm => hu ⟨fun R p => (hm.1.1 R p).le, hm.1.2⟩
theorem h_iso (d : halt.ObservationData ()) : ∃ U ∈ 𝓝 (oo : halt.ProdFun), ∀ m' ∈ U, halt.IsShareVector m' → ChapterVI.emStepAt false halt oo oo d m' = m' → m' = oo :=
  ⟨Set.univ, Filter.univ_mem, fun m _ hm _ => hu ⟨fun R p => (hm.1 R p).le, hm.2⟩⟩
theorem em_c {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun} (ha : G.IsAdmissibleGrammar s γ) (c : G.Corpus s) (hc : 0 < c.size) (m : G.ProdFun)
    (h : PricedGrammars.Skeleton.IsFedAt false G γ (Skeleton.ObservationData.ofCorpus c hc) m) :
    PricedGrammars.Skeleton.emCounts false G γ (Skeleton.ObservationData.ofCorpus c hc) m = fun R p => c.totalWeight⁻¹ * c.count R p := by
  have h' := (G.isFed_arm_iff false γ _ m).1 h
  have hp := (Skeleton.arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize ha false h'.1).1
  haveI : IsProbabilityMeasure (G.repricedMeasure γ m s) := hp
  exact G.expectedCountsUnder_posteriorMix_ofCorpus c hc (G.repricedMeasure γ m s) fun i => (IsFed.obs_pos h i).ne'
abbrev hd := Skeleton.ObservationData.ofCorpus (haltCorpus ()) one_pos
theorem h_mass : 0 < halt.ruleMass (PricedGrammars.Skeleton.emCounts false halt oo hd oo) () := by
  rw [show PricedGrammars.Skeleton.emCounts false halt oo hd oo = _ from em_c (γ := oo) B1.ha _ _ _ (h_fed false _)]
  have hc : ∀ p : halt.Production (), (haltCorpus ()).count () p = 1 := fun p => by
    change ∑ _i : Fin 1, (1:ℝ) * (DerivationLaw.derivProductionCount halt p (haltTreeAt ())).toReal = 1
    rw [← VisitationNeumann.useCount_cast, B1.t_eq (haltTreeAt ()) (A7.leaf halt () p fun _ => rfl), A7.uc_eq]; simp
  refine Finset.sum_pos (fun p _ => ?_) ⟨Classical.arbitrary _, Finset.mem_univ _⟩
  change 0 < (haltCorpus ()).totalWeight⁻¹ * (haltCorpus ()).count () p
  rw [hc]
  have : (haltCorpus ()).totalWeight = 1 := by change ∑ _i : Fin 1, (1:ℝ) = 1; simp
  rw [this]; norm_num
/-! ### a rule the data never use -/
abbrev cg := A7.crG
def cb : cg.BodyAssignment Unit where
  body {R} p := match p with
    | true => ⟨[.ref ⟨1, ⟨0, show (0:ℕ) < cg.mult R true 1 from Nat.one_pos⟩⟩, .token ()], by decide +revert, by decide +revert⟩
    | false => ⟨[.token ()], by decide +revert, by decide +revert⟩
abbrev cw : List Unit := cb.yield A7.crT
abbrev cd := Skeleton.ObservationData.ofCorpus A7.crC A7.crC_pos
theorem cy {R : Fin 2} (τ : cg.Derivation R) : cb.yield τ ≠ [] := by
  cases τ with
  | node p ch =>
    have : ∀ (q : Bool) (ch : ∀ S, Fin (cg.mult R q S) → cg.Derivation S), cb.yield (.node (G := cg) (R := R) q ch) ≠ [] := fun q ch => by
      cases q
      · exact List.cons_ne_nil () []
      · have : cb.yield (ch 1 ⟨0, Nat.one_pos⟩) ++ ([()] : List Unit) ≠ [] := by simp
        exact this
    exact this p ch
theorem cw_e : cw = [()] := by
  simp [cw, A7.crT, A7.leaf, cb, Skeleton.BodyAssignment.yield, Skeleton.Body.fill, Skeleton.BodyItem.fill]
theorem cw_o : cb.stringObs 0 cw = {A7.crT} := by
  ext τ
  change cb.yield τ = cw ↔ τ = A7.crT
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [cw_e] at h
  cases τ with
  | node p ch =>
    have : ∀ (q : Bool) (ch : ∀ S, Fin (cg.mult 0 q S) → cg.Derivation S), cb.yield (.node (G := cg) (R := 0) q ch) = [()] → (.node (G := cg) (R := 0) q ch : cg.Derivation 0) = A7.crT := fun q ch h => by
      cases q
      · unfold A7.crT A7.leaf
        congr 1
        funext S i
        exact (Fin.cast (show cg.mult 0 false S = 0 from rfl) i).elim0
      · have h' : cb.yield (ch 1 ⟨0, Nat.one_pos⟩) ++ ([()] : List Unit) = [()] := h
        exact absurd (List.append_left_eq_self.1 h') (cy _)
    exact this p ch h
theorem c_fed : PricedGrammars.Skeleton.IsFedAt false cg cg.unitCharge cd cg.equalShares := A7.cr_fed false
theorem c_mass : ¬ 0 < cg.ruleMass (PricedGrammars.Skeleton.emCounts false cg cg.unitCharge cd cg.equalShares) 1 := by
  rw [em_c A7.cr_adm _ _ _ c_fed, A7.crC_count]
  simp [Skeleton.ruleMass]
/-! ### count vectors on halt -/
theorem f_h : halt.ConservesFlow oo (Pi.single () 1) := by
  refine ⟨fun _ _ => zero_le_one, fun R => ?_, fun R => ?_⟩
  · simp [Pi.single_apply]
  · simp [Skeleton.ruleMass, Skeleton.countInflow, oo]
theorem a_h : halt.IsAnchored oo (Pi.single () 1) := fun R _ => ⟨(), by simp, .refl⟩
theorem m_h (R : Unit) : 0 < halt.ruleMass oo R := by simp [Skeleton.ruleMass, oo]
/-! ### a kept set that is not productive -/
def bb : bh.ProdFun := fun _ p => if (show Fin 2 from p) = 0 then 2 else 0
theorem bb_c : bh.IsClosedShare bb := by
  refine ⟨fun R p => by unfold bb; split_ifs <;> norm_num, fun R => ?_⟩
  change ∑ p : Fin 2, bb R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
  rw [Fin.sum_univ_two]; norm_num [bb]
theorem np_of {G : Skeleton Unit} (K : G.KeptSet) (h : ∀ R, ∀ p ∈ K R, G.mult R p () ≠ 0) : ¬ (G.maskSub K).Productive := fun hp => by
  have t := someDerivation _ (hp ())
  revert t
  generalize () = R
  intro t
  induction t with
  | node p ch ih => exact ih () ⟨0, Nat.pos_of_ne_zero (h _ p.1 p.2)⟩
theorem bb_n : ¬((bh.cutIf false).maskSub ((bh.cutIf false).supportOf bb bb_c.2.isKeptSet_supportMask)).Productive := by
  refine np_of _ fun R p hp => ?_
  have h1 : 0 < bb R p := (Skeleton.mem_supportMask _ _ _).1 hp
  unfold bb at h1
  split_ifs at h1 with h2
  · change (branchOrHalt.mult R p ()) ≠ 0
    have : p = (0 : Fin 2) := h2
    subst this; exact (by decide : (2:ℕ) ≠ 0)
  · exact absurd h1 (lt_irrefl _)
def bt (t : ℕ) : bh.ProdFun := fun _ p => if (show Fin 2 from p) = 0 then 2 - 1/((t:ℝ)+1) else 1/((t:ℝ)+1)
theorem bt_s (t : ℕ) : bh.IsShareVector (bt t) := by
  have h : 0 < 1/((t:ℝ)+1) := by positivity
  have h' : 1/((t:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
  refine ⟨fun R p => by unfold bt; split_ifs <;> linarith, fun R => ?_⟩
  change ∑ p : Fin 2, bt t R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
  rw [Fin.sum_univ_two]; simp [bt]
theorem bt_l : Tendsto bt atTop (𝓝 bb) := by
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  unfold bt bb
  split_ifs
  · simpa using h.const_sub 2
  · exact h
/-! ### the identity as a recorded change that offers the law -/
def iL : halt.RecordedChange () halt () halt () Unit halt.ProdFun where
  origin := some
  newRuleStart _ := 0
  derivMap := none
  record := ()
  inverse _ := (halt, ())
  inverse_spec := rfl
  undo := SkeletonIso.refl halt ()
  shareRecord _ m := m
  offer γ' γ m := ⟨some m, some (halt.lawShares γ' (halt.chart γ m))⟩
  undoOffer r _ _ _ := ⟨some r, some r⟩
  gate _ h := h
  KeepStanding _ _ _ := True
  keep_safe _ _ _ _ hm k hk := by obtain rfl := Option.some.inj (Option.mem_def.1 hk); exact hm
  LawStanding _ _ _ := False
  law_safe _ _ _ h := h.elim
  altered := ∅
theorem iL_rt (γ m γ' γ'' : halt.ProdFun) : iL.RoundTrip .law .law γ m γ' γ'' := ⟨_, m, rfl, rfl, rfl⟩
def iA (R : Unit) : halt.ReachAgreement halt R R where
  ruleEquiv := Equiv.refl _
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl
def iLoc : iL.Locality where
  img := id
  agree R _ := iA R
  keep_eq γ' γ m k h := by obtain rfl := Option.some.inj h; intros; rfl
  law_eq γ' γ m l h := ⟨halt.chart γ m, (Option.some.inj h).symm, fun _ _ _ _ _ => rfl⟩
theorem iTr : iLoc.TracksOrigin := fun _ _ _ _ => rfl
abbrev hsc : halt.ProdFun := (stepAll.family Unit).charge halt
def iC (h : halt.IsPreconditioned () → halt.Productive → halt.IsPreconditioned ()) := iL.compLaw iL hsc oo h
def l2 : halt.ProdFun := ((iC fun h _ => h).offer hsc hsc oo).law.getD oo
theorem l2_e : ((iC fun h _ => h).offer hsc hsc oo).law = some l2 := rfl
theorem k2_e : ((iC fun h _ => h).offer hsc hsc oo).keep = some oo := rfl
theorem iC_a : ∀ A ∈ (iC fun h _ => h).altered, ¬ halt.Reach () A := by
  intro A h; simp [iC, iL, RecordedChange.compLaw, RecordedChange.comp] at h
/-! ### composition -/
theorem g_ne : (0 : Fin 2) ≠ 1 := by decide
abbrev gA := B2.tG
theorem gA_a : gA.IsAdmissibleGrammar 0 ((stepAll.family (Fin 2)).charge gA) := stepAll_admissible B2.tG_a.1 B2.tG_p
abbrev gX := gA.composeGraph 1 halt ()
def g1 : gA.ProdFun := fun R p => if h : R ≠ 1 then (stepAll.family ({R : Fin 2 // R ≠ 1} ⊕ Unit)).charge gX (Sum.inl ⟨R, h⟩) p else 1
theorem g1_h (R : Fin 2) (h : R ≠ 1) (p : gA.Production R) : g1 R p = (stepAll.family ({R : Fin 2 // R ≠ 1} ⊕ Unit)).charge gX (Sum.inl ⟨R, h⟩) p := dif_pos h
theorem g1_e (R : Fin 2) (h : R ≠ 1) (p : gA.Production R) : g1 R p = (stepAll.family (Fin 2)).charge gA R p := (dif_pos h).trans rfl
theorem leaf1 {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (hG : G.Productive) (R : V) (h : ∀ p S, G.mult R p S = 0) (hc : ∀ p, G.cost R p = 0) :
    G.chargedLfp ((stepAll.family V).charge G) oo R = 1 := by
  have hf := (fixed_solve G (stepAll_pos G) (oo_s (G := G)) hG).2 R
  rw [← hf]
  have h1 : ∀ p, (stepAll.family V).charge G R p = 1 := fun p => by change 1 + G.cost R p = 1; rw [hc, add_zero]
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [Skeleton.chargedPhiAtShares, Skeleton.prodCharge, h, h1, oo, Skeleton.n]
theorem eq_s : halt.chargedLfp ((stepAll.family Unit).charge halt) oo () = gA.chargedLfp ((stepAll.family (Fin 2)).charge gA) oo 1 := by
  rw [leaf1 (haltOn_productive _) () (fun _ _ => rfl) (fun _ => rfl), leaf1 B2.tG_p 1 (fun _ _ => by simp [B2.tG]) (fun _ => rfl)]
theorem gX_p : gX.Productive := Skeleton.composeGraph_productive _ _ _ _ B2.tG_p (haltOn_productive _)
theorem gX_s (h : (0 : Fin 2) ≠ 1) : gX.IsProductive (Skeleton.composeStart 1 0 h) := gX_p _
theorem z_not {V : Type*} [Fintype V] {G : Skeleton V} (R : V) : ¬ G.IsShareVector (fun _ _ => 0) := fun h => lt_irrefl _ (h.1 R (Classical.arbitrary _))
abbrev g3 := B3.g3
theorem g3_a : g3.IsAdmissibleGrammar 0 ((stepAll.family (Fin 3)).charge g3) := stepAll_admissible B3.g3_a.1 B3.g3_p
theorem g3_ne : (0 : Fin 3) ≠ 2 := by decide
theorem g3_n : ¬ g3.Reach 1 2 := fun h => by
  have : ∀ S, g3.Reach 1 S → S = 1 := fun S h => by
    induction h with
    | refl => rfl
    | step _ p _ hm ih => subst ih; exact absurd (by simp [B3.g3]) hm
  exact absurd (this 2 h) (by decide)
/-! ### merges and structure change -/
def hchg : StructureChange halt () halt () where
  origin := some
  charge := oo
  shares := oo
  treeMap := id
  newRuleStart _ := 0
theorem hchg_u : () ∈ hchg.unaffectedRules oo oo hchg.charge hchg.shares := (Skeleton.mem_unaffectedRulesIn _ _ _).2 fun S _ h =>
  (GrammarChange.mem_changedRules _ _ _ _ _ _).1 h ⟨(), rfl, Equiv.refl _, fun p => ⟨rfl, rfl, fun S' h => absurd rfl h, fun S => Finset.sum_eq_zero fun _ _ => rfl⟩⟩
theorem tw_p (E : Setoid Unit) [Fintype (Quotient E)] : (halt.twinQuotient E).Productive := fun c =>
  .step (Classical.arbitrary _) fun S h => absurd (by
    simp only [Skeleton.twinQuotient, Skeleton.classProfile]
    exact Fintype.card_eq_zero_iff.2 ⟨fun x => Fin.elim0 x.1.2⟩) h
/-! ### a block in the lifted grammar -/
abbrev sg := B3.sg
abbrev sb := B3.cb
abbrev lg := BlockLift.liftGraph sg sb
def b' : BlockLift.Fragment lg () := .node (Sum.inl true : lg.Production ()) fun _ _ => .node (Sum.inl false : lg.Production ()) fun _ j => j.elim0
theorem b'_b : b'.IsBlock := by
  change 2 ≤ b'.order
  exact (by decide : 2 ≤ 1 + ∑ _S : Unit, ∑ _i : Fin 1, (1 + ∑ _S : Unit, ∑ i : Fin 0, i.elim0))
def b's : BlockLift.BlockSet lg := {⟨(), b'⟩}
def bβ : ↥(BlockLift.blocksAt lg b's ()) := ⟨b', (BlockLift.mem_blocksAt _).2 ⟨Finset.mem_singleton_self _, b'_b⟩⟩
def bτ : lg.Derivation () := .node (Sum.inl true : lg.Production ()) fun _ _ => .node (Sum.inl false : lg.Production ()) fun _ j => j.elim0
theorem b'_o : b'.IsBlockOf bτ := ⟨b'_b, .here (.node _ fun _ _ => .node _ fun _ j => j.elim0)⟩
def bT := (ChapterVII.chain_baseFragment_isBlockOf_unfold sg sb).2 b's
def b0 : ↥(BlockLift.blocksAt sg (BlockLift.chainBase sg sb b's) ()) := (bT.choose_spec.2.2.2.2.2.1 () bβ).choose
theorem b0_e : b0.1 = BlockLift.baseFragment sg sb bβ.1 := (bT.choose_spec.2.2.2.2.2.1 () bβ).choose_spec.1
theorem b'_e : (⟨(), BlockLift.baseFragment sg sb b'⟩ : Σ R : Unit, BlockLift.Fragment sg R) ∈ sb := by
  refine Finset.mem_singleton.2 ?_
  refine congrArg (Sigma.mk ()) ?_
  change BlockLift.Fragment.node (G := sg) (R := ()) true (fun _ _ => BlockLift.Fragment.node (G := sg) (R := ()) false fun _ j => _) = _
  congr 1; funext _ _; congr 1; funext _ j; exact j.elim0
theorem ch_e : BlockLift.chainBase sg sb b's = sb := by
  classical
  unfold BlockLift.chainBase
  ext x
  refine Finset.mem_union.trans ⟨fun h => h.elim id fun hx => ?_, Or.inl⟩
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
  obtain rfl := Finset.mem_singleton.1 (Finset.mem_filter.1 hβ).1
  exact b'_e
theorem b_ex {c : GrammarCoarsening.Coarsening (BlockLift.liftGraph lg b's) (BlockLift.liftGraph sg (BlockLift.chainBase sg sb b's))}
    (h : ∀ R, Function.Injective fun p : lg.Production R => c.emap R (Sum.inl p)) : ∃ p : lg.Production (), c.emap () (Sum.inl p) = c.emap () (Sum.inr bβ) := by
  have hb := (Fintype.bijective_iff_injective_and_card (fun p : lg.Production () => c.emap () (Sum.inl p))).2 ⟨h (), by
    change Fintype.card (Bool ⊕ ↥(BlockLift.blocksAt sg sb ())) = Fintype.card (Bool ⊕ ↥(BlockLift.blocksAt sg (BlockLift.chainBase sg sb b's) ()))
    rw [ch_e]⟩
  exact hb.2 _
def bp {c : GrammarCoarsening.Coarsening (BlockLift.liftGraph lg b's) (BlockLift.liftGraph sg (BlockLift.chainBase sg sb b's))} {A B C : Prop}
    (h : A ∧ B ∧ (∀ R, Function.Injective fun p : lg.Production R => c.emap R (Sum.inl p)) ∧ C) : lg.Production () := (b_ex h.2.2.1).choose
theorem bp_e {c : GrammarCoarsening.Coarsening (BlockLift.liftGraph lg b's) (BlockLift.liftGraph sg (BlockLift.chainBase sg sb b's))} {A B C : Prop}
    (h : A ∧ B ∧ (∀ R, Function.Injective fun p : lg.Production R => c.emap R (Sum.inl p)) ∧ C) : c.emap () (Sum.inl (bp h)) = c.emap () (Sum.inr bβ) := (b_ex h.2.2.1).choose_spec
/-! ### data of the statement -/
theorem k1 {A B : Prop} (h : A ∧ B) : A := h.1
theorem k2 {A B C : Prop} (h : A ∧ B ∧ C) : B := h.2.1
theorem k3 {A B C D : Prop} (h : A ∧ B ∧ C ∧ D) : C := h.2.2.1
theorem k4 {A B C D E : Prop} (h : A ∧ B ∧ C ∧ D ∧ E) : D := h.2.2.2.1
theorem k6 {A B C D E F G : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G) : F := h.2.2.2.2.2.1
theorem kz {A B C : Prop} (h : A ∧ B ∧ C) : C := h.2.2
theorem h0M (Q : halt.ProdFun) : halt.meanMatrix Q = 0 := by
  ext i j; rw [Skeleton.meanMatrix_apply]
  exact Finset.sum_eq_zero fun p _ => by rw [show halt.mult i p j = 0 from rfl]; simp
theorem h_rad (Q : halt.ProdFun) (x : ℝ≥0∞) : spectralRadius ℂ ((halt.meanMatrix Q).map Complex.ofReal) ≤ x := by
  rw [h0M, show ((0 : Matrix Unit Unit ℝ).map Complex.ofReal) = 0 from by ext; simp, spectrum.spectralRadius_zero]; exact zero_le
theorem hk {ι : Type*} (l : Filter ι) (N : halt.ProdFun) (R : Unit) (p : halt.Production R) : Tendsto (fun _ : ι => N R p / (1:ℝ)) l (𝓝 (N R p)) := by
  simpa using tendsto_const_nhds
theorem h_row (p : halt.Production ()) : halt.drawnChart false oo oo () p = 1 / (halt.n () : ℝ) := by
  have h := (ChargedChartBijection.chart_mem (haltOn_productive Unit) (charge_one halt) (oo_s (G := halt))).1.2 ()
  have h2 : ∑ q : halt.Production (), halt.chart oo oo () q = halt.chart oo oo () p := Fintype.sum_eq_single p fun q hq => absurd (Subsingleton.elim (α := Unit) q p) hq
  have h3 : (halt.n () : ℝ) = 1 := by simp [Skeleton.n]
  rw [h3, div_one]; exact h2.symm.trans h
def mt : bh.ProdFun := fun _ p => if (show Fin 2 from p) = 0 then 3/2 else 1/2
theorem mt_s : bh.IsShareVector mt := by
  refine ⟨fun R p => by unfold mt; split_ifs <;> norm_num, fun R => ?_⟩
  change ∑ p : Fin 2, mt R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
  rw [Fin.sum_univ_two]; norm_num [mt]
theorem zl {mb : bh.ProdFun} {hm : bh.IsClosedShare mb} {D : ∀ R, DecidablePred fun p : bh.Production R => ∀ q : bh.Production R, mt R q / oo R q ≤ mt R p / oo R p}
    (h : ∀ R, bh.supportMask mb R = @Finset.filter _ (fun p : bh.Production R => ∀ q : bh.Production R, mt R q / oo R q ≤ mt R p / oo R p) (D R) Finset.univ) :
    ¬((bh.cutIf false).maskSub ((bh.cutIf false).supportOf mb hm.2.isKeptSet_supportMask)).Productive := by
  refine np_of _ fun R p hp => ?_
  have h1 : p ∈ bh.supportMask mb R := hp
  rw [h R] at h1
  have h2 := ((@Finset.mem_filter _ _ (D R) _ _).1 h1).2 (0 : Fin 2)
  by_cases h3 : (show Fin 2 from p) = 0
  · have : p = (0 : Fin 2) := h3
    subst this; exact (by decide : (2:ℕ) ≠ 0)
  · simp only [mt, oo] at h2
    rw [if_neg h3] at h2; norm_num at h2
theorem hd_o (i) : (hd.obs i).carrier = B1.hb.stringObs () B1.hw := Set.ext fun τ => by
  rw [B1.t_eq τ B1.t0]
  exact ⟨fun _ => rfl, fun _ => B1.t_eq _ _⟩
theorem hs_o : B1.hb.stringObs () B1.hw = {B1.t0} := Set.ext fun τ => by
  rw [B1.t_eq τ B1.t0]
  exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem no_u (R : Unit) : ¬ Relation.TransGen (halt.UnitRel ∅) R R := fun h => by
  induction h with
  | single h => exact h.choose_spec.1
  | tail _ h _ => exact h.choose_spec.1
theorem h_ms : halt.HasFiniteMeanSize (Measure.dirac B1.t0) := by
  unfold Skeleton.HasFiniteMeanSize; rw [lintegral_dirac]; exact ENNReal.natCast_ne_top _
theorem tim (R : Unit) (p : halt.Production R) : TendstoInMeasure (0 : Measure Unit) (fun (_ : ℕ) (_ : Unit) => (oo : halt.ProdFun) R p) atTop fun _ => (oo : halt.ProdFun) R p := fun ε _ => by simp
abbrev Rp := ReplicatingDuplication.replicateGraph halt fun _ => Unit
theorem gt {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} (hG : G.Productive) (cut : Bool) : (G.cutIf cut).IsGatedClosedShare oo := .of_pos (cutIf_productive G cut hG) (fun _ _ => one_pos) oo_s.2

end
end HY.Store.B6
