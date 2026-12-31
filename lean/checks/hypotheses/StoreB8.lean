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
/- StoreB8.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.B8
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
/-! ### the pair of stops -/
abbrev s2 : T0.two.IsAdmissibleGrammar () oo := T0.two_admissible () fun _ _ => one_pos
theorem two_flat (R : Unit) (p : T0.two.Production R) (S : Unit) : T0.two.mult R p S = 0 := rfl
theorem mm0 {V : Type*} [Fintype V] {G : Skeleton V} (h : ∀ R p S, G.mult R p S = 0) (Q : G.ProdFun) : G.meanMatrix Q = 0 := by
  ext i j; rw [Skeleton.meanMatrix_apply]
  exact Finset.sum_eq_zero fun p _ => by rw [h i p j]; simp
abbrev tQ : T0.two.ProdFun := T0.two.drawnChart false oo oo
theorem tQ_p : T0.two.IsProperLaw tQ := (ChargedChartBijection.chart_mem T0.two_productive (charge_one T0.two) (oo_s (G := T0.two))).1
theorem tQ_0 (p : T0.two.Production ()) : 0 < tQ () p := (ChargedChartBijection.chart_mem T0.two_productive (charge_one T0.two) (oo_s (G := T0.two))).2.1 () p
theorem tQ_s : T0.two.IsSubcriticalLaw tQ := (ChargedChartBijection.chart_mem T0.two_productive (charge_one T0.two) (oo_s (G := T0.two))).2.2
theorem tQ_1 : tQ () (0 : Fin 2) < 1 := by
  have h := tQ_p.2 ()
  change ∑ p : Fin 2, tQ () p = 1 at h
  rw [Fin.sum_univ_two] at h
  linarith [tQ_0 (1 : Fin 2)]
theorem tQ_c (T : Unit) : DerivationLaw.mass (T0.two.rowsLaw tQ tQ_p) T = 1 := by
  refine mass_rowsLaw_eq_one_of_realRadius_le_one T0.two_productive tQ_p (fun R p => tQ_0 p) ?_ T
  rw [mm0 two_flat, Matrix.realRadius, show ((0 : Matrix Unit Unit ℝ).map Complex.ofReal) = 0 from by ext; simp, spectrum.spectralRadius_zero]; simp
def tE : Set (T0.two.Derivation ()) := {t | ∃ ch, t = .node (0 : Fin 2) ch}
def tf : T0.two.ProdFun := fun _ p => if (show Fin 2 from p) = 0 then 1 else 0
theorem leaf_x (t : T0.two.Derivation ()) : ∃ p : T0.two.Production (), t = A7.leaf T0.two () p fun _ => rfl := by
  cases t with
  | node p ch => exact ⟨p, by unfold A7.leaf; congr 1; funext S i; exact (Fin.cast (show T0.two.mult () p S = 0 from rfl) i).elim0⟩
theorem tf_E : (fun t : T0.two.Derivation () => Skeleton.Derivation.pathStat tf t) = tE.indicator 1 := by
  classical
  funext t
  obtain ⟨p, rfl⟩ := leaf_x t
  have h1 : Skeleton.Derivation.pathStat tf (A7.leaf T0.two () p fun _ => rfl) = tf () p := by
    unfold Skeleton.Derivation.pathStat; rw [A7.uses_leaf]; simp
  rw [h1]
  by_cases h : (show Fin 2 from p) = 0
  · have : p = (0 : Fin 2) := h
    subst this
    exact (Set.indicator_of_mem (show A7.leaf T0.two () (0 : Fin 2) _ ∈ tE from ⟨_, rfl⟩) 1).symm
  · rw [Set.indicator_of_notMem, tf, if_neg h]
    rintro ⟨ch, hc⟩
    unfold A7.leaf at hc
    injection hc with _ h2
    exact h h2
theorem var_E {μ : Measure (T0.two.Derivation ())} [IsProbabilityMeasure μ] {q : ℝ} (hq : μ.real tE = q) (h0 : 0 < q) (h1 : q < 1) :
    0 < √(q * (1 - q)) ∧ ProbabilityTheory.variance (tE.indicator (1 : T0.two.Derivation () → ℝ)) μ = √(q * (1 - q)) ^ 2 ∧
    Integrable (fun t => |tE.indicator (1 : T0.two.Derivation () → ℝ) t - ∫ t', tE.indicator (1 : T0.two.Derivation () → ℝ) t' ∂μ| ^ 3) μ := by
  have hE : MeasurableSet tE := MeasurableSet.of_discrete
  have hXm : ∫ t, tE.indicator (1 : T0.two.Derivation () → ℝ) t ∂μ = q := by rw [integral_indicator_one hE, hq]
  have hXi : Integrable (tE.indicator (1 : T0.two.Derivation () → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hE
  have hpq : 0 < q * (1 - q) := mul_pos h0 (by linarith)
  have hval : ∀ t, tE.indicator (1 : T0.two.Derivation () → ℝ) t = 0 ∨ tE.indicator (1 : T0.two.Derivation () → ℝ) t = 1 := fun t => by
    by_cases ht : t ∈ tE
    · exact Or.inr (by rw [Set.indicator_of_mem ht, Pi.one_apply])
    · exact Or.inl (Set.indicator_of_notMem ht _)
  have hsq : ∀ t, (tE.indicator (1 : T0.two.Derivation () → ℝ) t - q) ^ 2 = (1 - 2 * q) * tE.indicator (1 : T0.two.Derivation () → ℝ) t + q ^ 2 := fun t => by
    rcases hval t with h | h <;> rw [h] <;> ring
  refine ⟨Real.sqrt_pos.2 hpq, ?_, ?_⟩
  · rw [ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable, hXm, Real.sq_sqrt hpq.le]
    simp_rw [hsq]
    rw [integral_add (hXi.const_mul _) (integrable_const _), integral_const_mul, hXm, integral_const, probReal_univ, one_smul]
    ring
  · rw [hXm]
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
    have h3 : |tE.indicator (1 : T0.two.Derivation () → ℝ) t - q| ≤ 1 := by
      rw [abs_le]; rcases hval t with h | h <;> rw [h] <;> constructor <;> linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (abs_nonneg _) h3
/-- independent draws from any probability law -/
def iP {V : Type} [Fintype V] {G : Skeleton V} {s : V} (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] : Measure (ℕ → G.Derivation s) := Measure.infinitePi fun _ => μ
instance {V : Type} [Fintype V] {G : Skeleton V} {s : V} (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (iP μ) := by unfold iP; infer_instance
theorem iD {V : Type} [Fintype V] {G : Skeleton V} {s : V} (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] : G.IsDataSample (iP μ) (fun i ω => ω i) μ where
  hasLaw i := ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).map_eq⟩
  indep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ => id) (fun _ => measurable_id)
abbrev tM := T0.two.derivationMeasure tQ tQ_p ()
instance tM_i : IsProbabilityMeasure tM := ⟨derivationMeasure_univ_of_isSubcriticalLaw T0.two tQ_p tQ_s ()⟩
theorem tM_q : tM.real tE = tQ () (0 : Fin 2) := by
  have h := RootConditioning.measure_rootApplies (G := T0.two) tQ_p tQ_s (R := ()) (0 : Fin 2)
  rw [measureReal_def]
  change (tM {σ | ∃ ch, σ = Skeleton.Derivation.node (0 : Fin 2) ch}).toReal = _
  rw [h, ENNReal.toReal_ofReal (tQ_0 _).le]
theorem tM_l : T0.two.shareLaw false oo oo () = tM := T0.two.shareLaw_of_isProperLaw false oo oo () tQ_p
instance tM_j : IsProbabilityMeasure (T0.two.shareLaw false oo oo ()) := by rw [tM_l]; infer_instance
abbrev tS := √(tQ () (0 : Fin 2) * (1 - tQ () (0 : Fin 2)))
abbrev tV := var_E tM_q (tQ_0 _) tQ_1
theorem tV1 : ProbabilityTheory.variance (fun t => Skeleton.Derivation.pathStat tf t) tM = tS ^ 2 := by rw [tf_E]; exact tV.2.1
theorem tV2 : ProbabilityTheory.variance (fun t => Skeleton.Derivation.pathStat tf t) (T0.two.shareLaw false oo oo ()) = tS ^ 2 := by rw [tM_l]; exact tV1
abbrev tN := (CriticalSize.derivPMFOfConsistent (T0.two.rowsLaw tQ tQ_p) tQ_c ()).toMeasure
instance tN_i : IsProbabilityMeasure tN := inferInstance
theorem tN_q : tN.real tE = tQ () (0 : Fin 2) := derivPMFOfConsistent_real_root tQ_p tQ_c () (0 : Fin 2)
abbrev tW := var_E tN_q (tQ_0 _) tQ_1
theorem tW1 : ProbabilityTheory.variance (fun t => Skeleton.Derivation.pathStat tf t) tN = tS ^ 2 := by rw [tf_E]; exact tW.2.1
theorem tW2 : Integrable (fun t => |Skeleton.Derivation.pathStat tf t - ∫ t', Skeleton.Derivation.pathStat tf t' ∂tN| ^ 3) tN := by
  have h := tW.2.2
  rw [← tf_E] at h; exact h
theorem leaf_ne {V : Type} [Fintype V] {G : Skeleton V} {R : V} {p q : G.Production R} (hp hq) (h : p ≠ q) : A7.leaf G R p hp ≠ A7.leaf G R q hq := fun he => by
  classical
  have := congrArg Skeleton.Derivation.uses he
  rw [A7.uses_leaf, A7.uses_leaf, Multiset.singleton_inj] at this
  exact h (by simpa using this)
abbrev p0 : T0.two.Production () := (0 : Fin 2)
abbrev p1 : T0.two.Production () := (1 : Fin 2)
theorem p01 : p0 ≠ p1 := by decide
abbrev Rt := ReplicatingDuplication.replicateGraph T0.two fun _ => Unit
def q0 : Rt.Production ⟨(), ()⟩ := ⟨p0, fun _ => ()⟩
def q1 : Rt.Production ⟨(), ()⟩ := ⟨p1, fun _ => ()⟩
theorem q01 : q0 ≠ q1 := fun h => p01 (congrArg Sigma.fst h)
def tl0 : Rt.Derivation ⟨(), ()⟩ := A7.leaf Rt _ q0 fun _ => rfl
def tl1 : Rt.Derivation ⟨(), ()⟩ := A7.leaf Rt _ q1 fun _ => rfl
theorem tl01 : tl0 ≠ tl1 := leaf_ne _ _ q01
/-! ### a referenceless rule with a zero count -/
def cn : T0.two.Production () → ℝ := fun p => if p = p0 then 1 else 0
theorem cn_0 (p) : 0 ≤ cn p := by unfold cn; split_ifs <;> norm_num
theorem cn_s : 0 < ∑ q, cn q := by change 0 < ∑ q : Fin 2, cn q; rw [Fin.sum_univ_two]; simp [cn]
theorem cn_1 : cn p1 = 0 := by unfold cn; rw [if_neg p01.symm]
def cm (c : T0.two.Production () → ℝ) : T0.two.ProdFun := fun _ p => (T0.two.n () : ℝ) * c p * 1 / ∑ q, c q * 1
theorem cm_g : (T0.two.cutIf false).IsGatedClosedShare (cm cn) := by
  have e : ∀ (R : Unit) (p : T0.two.Production R), cm cn R p = if p = p0 then 2 else 0 := fun R p => by
    have h1 : (∑ q, cn q * 1) = 1 := by change ∑ q : Fin 2, cn q * 1 = 1; rw [Fin.sum_univ_two]; simp [cn]
    have h2 : (T0.two.n () : ℝ) = 2 := by simp [Skeleton.n]
    unfold cm; rw [h1, h2]; unfold cn; split_ifs <;> norm_num
  refine ⟨fun R p => ?_, fun R => ?_, B1.flat_prod fun _ _ _ => rfl⟩
  · change 0 ≤ cm cn R p; rw [e R p]; split_ifs <;> norm_num
  · change ∑ p : Fin 2, cm cn R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    rw [Fin.sum_univ_two, e, e]; norm_num [p0]
theorem fx {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive) : G.IsNonnegFixedPoint oo oo (G.chargedLfp oo oo) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp (charge_one G) (oo_s (G := G)).1 hG
theorem fx2 : (T0.two.cutIf false).IsNonnegFixedPoint oo oo ((T0.two.cutIf false).chargedLfp oo oo) := fx (G := T0.two.cutIf false) (cutIf_productive T0.two false T0.two_productive)
theorem cm_o : (fun p : T0.two.Production () => (oo : T0.two.ProdFun) () p) = fun p => (T0.two.n () : ℝ) * 1 * 1 / ∑ _q : T0.two.Production (), (1:ℝ) * 1 := by
  funext p; change (1:ℝ) = _
  simp [Skeleton.n]
/-! ### one production at every rule, no references -/
theorem hug {V : Type*} [Fintype V] {G : Skeleton V} (hs : ∀ R, Subsingleton (G.Production R)) {m : G.ProdFun} (h : G.IsShareNormalized m) : m = oo := by
  funext R p
  have h1 := h R
  haveI := hs R
  have h2 : ∑ q : G.Production R, m R q = m R p := Fintype.sum_eq_single p fun q hq => absurd (Subsingleton.elim q p) hq
  have h3 : (G.n R : ℝ) = 1 := by
    have : Fintype.card (G.Production R) = 1 := Fintype.card_eq_one_iff.2 ⟨p, fun q => Subsingleton.elim _ _⟩
    exact_mod_cast this
  rw [h2, h3] at h1; exact h1
theorem rep_ss {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (h : ∀ R, Subsingleton (G.Production R)) (x) : Subsingleton ((ReplicatingDuplication.replicateGraph G fun _ => Unit).Production x) :=
  ⟨fun ⟨p, a⟩ ⟨q, b⟩ => by
    obtain rfl := (h _).elim p q
    exact congrArg (Sigma.mk p) (funext fun _ => rfl)⟩
abbrev i1 := idRefinement (G := halt) (s := ())
abbrev i2 := idRefinement (G := T0.two) (s := ())
abbrev U1 : Unit → Type := fun _ => Unit
abbrev U2 : (Σ _ : Unit, Unit) → Type := fun _ => Unit
abbrev Rr := ReplicatingDuplication.replicateGraph halt U1
abbrev R3 := ChapterVI.secondAnnotation halt U1 U2
abbrev sf := ChapterVI.secondForgetting halt U1 U2 () () ()
theorem h_ss (R : Unit) : Subsingleton (halt.Production R) := ⟨fun _ _ => rfl⟩
theorem r_ss (x) : Subsingleton (Rr.Production x) := rep_ss h_ss x
theorem r3_ss (x) : Subsingleton (R3.Production x) := rep_ss r_ss x
theorem r_p : Rr.Productive := B1.flat_prod fun _ _ _ => rfl
theorem r3_p : R3.Productive := B1.flat_prod fun _ _ _ => rfl
theorem r_a : Rr.IsAdmissibleGrammar ⟨(), ()⟩ oo := ⟨fun _ => .refl, r_p, fun _ _ _ => one_pos⟩
theorem r3_a : R3.IsAdmissibleGrammar ⟨⟨(), ()⟩, ()⟩ oo := ⟨fun _ => .refl, r3_p, fun _ _ _ => one_pos⟩
theorem ssp {V : Type*} [Fintype V] {G : Skeleton V} (hV : ∀ R S : V, R = S) (hs : ∀ R, Subsingleton (G.Production R)) (f : G.ProdFun) (R S : V) (p : G.Production R) (q : G.Production S) : f R p = f S q := by
  obtain rfl := hV R S
  rw [(hs R).elim p q]
theorem v1 (R S : Unit) : R = S := rfl
theorem v3 (R S : Σ _ : (Σ _ : Unit, Unit), Unit) : R = S := by
  rcases R with ⟨⟨_, _⟩, _⟩; rcases S with ⟨⟨_, _⟩, _⟩; rfl
theorem tv {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} (h : ∀ R p S, G.mult R p S = 0) (Q : G.ProdFun) (s : V) : 0 < G.treeLawVisitation Q s s := by
  unfold Skeleton.treeLawVisitation Matrix.neumannSolve
  rw [mm0 h, tsum_eq_single 0 fun k hk => by rw [Matrix.transpose_zero, zero_pow hk]; simp]
  simp
/-- the refined shares exist, and one production per rule makes them the constant one -/
theorem ho : (halt.cutIf false).repricedOutput oo oo = i1.spreadRows ((halt.cutIf false).repricedOutput oo oo) := by
  obtain ⟨ms, hg, he, -⟩ := (ChapterVI.refinedShares_theory halt () halt () i1 oo B1.ha oo B1.ha false false oo (gt B1.ha.productive false)).2.2.2
  have : ms = oo := hug (G := halt.cutIf false) h_ss hg.share
  rw [this] at he; exact he
theorem ho3 : (R3.cutIf false).repricedOutput oo oo = sf.spreadRows ((Rr.cutIf false).repricedOutput oo oo) := by
  obtain ⟨ms, hg, he, -⟩ := (ChapterVI.refinedShares_theory Rr ⟨(), ()⟩ R3 ⟨⟨(), ()⟩, ()⟩ sf oo r_a oo r3_a false false oo (gt r_p false)).2.2.2
  have : ms = oo := hug (G := R3.cutIf false) r3_ss hg.share
  rw [this] at he; exact he
theorem fpos (p' : halt.Production ()) : 0 < i1.fiberCount ((halt.cutIf false).repricedOutput oo oo) () (i1.emap () p') := by
  have hp : ∀ q : halt.Production (), 0 < (halt.cutIf false).repricedOutput oo oo () q := fun q => (ChargedChartBijection.chart_mem (G := halt.cutIf false) (cutIf_productive halt false B1.ha.productive) (charge_one _) (oo_s (G := halt))).2.1 () q
  refine Finset.sum_pos (fun q _ => hp q) ⟨p', by simp⟩
theorem mbo : ChapterVI.mergeBackAt halt i1 false oo oo false oo oo = (oo : halt.ProdFun) :=
  hug (G := halt.cutIf false) h_ss (ChapterVI.forgottenLaw_mergeBackAt_theory halt () halt () i1 oo B1.ha oo B1.ha false false oo oo_s oo (gt B1.ha.productive false)).2.2.2.1.share
theorem mbo3 : ChapterVI.mergeBackAt Rr sf false oo oo false oo oo = (oo : Rr.ProdFun) :=
  hug (G := Rr.cutIf false) r_ss (ChapterVI.forgottenLaw_mergeBackAt_theory Rr ⟨(), ()⟩ R3 ⟨⟨(), ()⟩, ()⟩ sf oo r_a oo r3_a false false oo oo_s oo (gt r3_p false)).2.2.2.1.share
theorem fed {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} (h : G.IsAdmissibleGrammar s oo) (d : G.ObservationData s) : PricedGrammars.Skeleton.IsFedAt false G oo d oo := G.isFed_arm_of_isShareVector h false d oo_s
def rO : Rr.PartialObservation ⟨(), ()⟩ := ⟨Set.univ, ⟨.node (Classical.arbitrary _) fun S i => (Fin.cast (show Rr.mult _ _ S = 0 from rfl) i).elim0, trivial⟩⟩
def rD : Rr.ObservationData ⟨(), ()⟩ := ⟨1, fun _ => rO, fun _ => 1, fun _ => one_pos, by simp⟩
/-! ### rows of halt -/
theorem fq {Q : halt.ProdFun} (h : halt.IsProperLaw Q) : Q = haltRows := by
  funext R p
  have h1 := h.2 R
  have h2 := haltRows_proper.2 R
  have h3 : ∀ q : halt.Production R, q = p := fun _ => rfl
  rw [Fintype.sum_eq_single p fun q hq => absurd (h3 q) hq] at h1 h2
  rw [h1, h2]
abbrev FR := ChapterVI.finished_records halt () oo B1.ha haltRows haltRows_proper haltRows_positive
theorem ds : halt.IsSubcriticalLaw (halt.extinctionDualRows haltRows) := by rw [fq FR.1]; exact haltRows_subcritical
instance frl : IsProbabilityMeasure (PricedGrammars.Skeleton.finishedRecordLaw halt haltRows ()) := FR.2.2.1
theorem hrow (R : Unit) : ProbabilityTheory.ConfidenceBox.IsRow (haltRows R) := ⟨haltRows_proper.1 R, haltRows_proper.2 R⟩
theorem hbx : halt.RowsInBox haltRows (fun _ => 0) haltRows := fun R => ⟨hrow R, fun p => by simp⟩
theorem ecm : (halt.cutIf false).IsExpectedChargeMargin oo haltRows (fun _ => 0) fun _ => 1 := by
  refine ⟨fun _ => one_pos, fun R => ?_⟩
  refine csSup_le ⟨_, _, hbx R, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  have : ∀ p, (halt.cutIf false).prodChargeFun oo (fun _ => 1) R p = 1 := fun p => by
    rw [Skeleton.prodChargeFun_apply]
    change (1:ℝ) + ∑ S : Unit, ((0:ℕ):ℝ) * 1 = 1; simp
  simp only [Dinkelbach.boxObj, this, mul_one]
  exact hq.1.2.le
theorem cnu (R : Unit) : (CornerTransfer.cornerUp halt haltRows fun _ => 0).mulVec (fun _ => 1) R ≤ 0 * (1:ℝ) := by
  rw [zero_mul]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonpos fun S _ => ?_
  rw [mul_one]
  refine csSup_le ⟨_, _, hbx R, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  simp only [Dinkelbach.boxObj]
  exact (Finset.sum_eq_zero fun p _ => by change q p * ((0:ℕ):ℝ) = 0; simp).le
/-! ### the branching rule: shares whose rows tend to the critical ones -/
def g_ (t : ℕ) : ℝ := (t:ℝ) + 2
theorem g2 (t : ℕ) : 2 ≤ g_ t := by unfold g_; linarith [Nat.cast_nonneg (α := ℝ) t]
def b1 (t : ℕ) : ℝ := (g_ t + 1) / g_ t ^ 2
theorem b1_pos (t : ℕ) : 0 < b1 t := by have := g2 t; unfold b1; positivity
theorem b1_le (t : ℕ) : b1 t ≤ 3/4 := by
  have := g2 t; unfold b1; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
def bs (t : ℕ) : bh.ProdFun := fun _ p => if (show Fin 2 from p) = 0 then 2 - b1 t else b1 t
theorem bs_s (t : ℕ) : bh.IsShareVector (bs t) := by
  have h := b1_pos t
  have h' := b1_le t
  refine ⟨fun R p => by unfold bs; split_ifs <;> linarith, fun R => ?_⟩
  change ∑ p : Fin 2, bs t R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
  rw [Fin.sum_univ_two]; simp [bs]
theorem g_lim : Tendsto g_ atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
theorem gi : Tendsto (fun t => (g_ t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp g_lim
theorem b1_lim : Tendsto b1 atTop (𝓝 0) := by
  have h := gi.add (gi.mul gi)
  rw [mul_zero, add_zero] at h
  refine h.congr fun t => ?_
  have := g2 t
  have h0 : g_ t ≠ 0 := by linarith
  unfold b1; field_simp
theorem bs_l : Tendsto bs atTop (𝓝 bb) := by
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  unfold bs bb
  split_ifs
  · simpa using b1_lim.const_sub 2
  · exact b1_lim
theorem bs_f (t : ℕ) : bh.IsNonnegFixedPoint oo (bs t) fun _ => g_ t := by
  have hg := g2 t
  refine ⟨fun _ => by linarith, fun R => ?_⟩
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ p : Fin 2, bs t R p * (bh.prodCharge oo (fun _ => g_ t) (R := R) p)⁻¹ = g_ t
  have e0 : bh.prodCharge oo (fun _ => g_ t) (R := R) (0 : Fin 2) = 1 + 2 * g_ t := by
    change (1:ℝ) + ∑ S : Unit, ((2:ℕ):ℝ) * g_ t = _; simp
  have e1 : bh.prodCharge oo (fun _ => g_ t) (R := R) (1 : Fin 2) = 1 := by
    change (1:ℝ) + ∑ S : Unit, ((0:ℕ):ℝ) * g_ t = _; simp
  rw [Fin.sum_univ_two, e0, e1]
  have h1 : bs t R (0 : Fin 2) = 2 - b1 t := rfl
  have h2 : bs t R (1 : Fin 2) = b1 t := rfl
  rw [h1, h2, b1]
  have h0 : g_ t ≠ 0 := by linarith
  have h3 : 1 + 2 * g_ t ≠ 0 := by linarith
  have key : (2 - (g_ t + 1) / g_ t ^ 2) * (1 + 2 * g_ t)⁻¹ + (g_ t + 1) / g_ t ^ 2 * 1⁻¹ = 2 / g_ t := by
    field_simp; ring
  rw [key, Fintype.card_fin]; push_cast; field_simp
theorem lfp_eq {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive) {m : G.ProdFun} (hm : G.IsShareVector m) {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint oo m Γ) : G.chargedLfp oo m = Γ := by
  have h' := ChargedLfp.isNonnegFixedPoint_chargedLfp (charge_one G) hm.1 hG
  exact le_antisymm (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution (charge_one G) hm.1 h'.isSubsolution h.isSupersolution)
    (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution (charge_one G) hm.1 h.isSubsolution h'.isSupersolution)
theorem bs_e (t : ℕ) : bh.chargedLfp oo (bs t) = fun _ => g_ t := lfp_eq branchOrHalt_productive (bs_s t) (bs_f t)
theorem bs_q (t : ℕ) (R : Unit) : bh.chart oo (bs t) R (1 : Fin 2) = 1/2 + (g_ t)⁻¹ / 2 := by
  have hg := g2 t
  have e1 : bh.prodCharge oo (fun _ => g_ t) (R := R) (1 : Fin 2) = 1 := by
    change (1:ℝ) + ∑ S : Unit, ((0:ℕ):ℝ) * g_ t = _; simp
  rw [Skeleton.chart_eq, bs_e]
  change bs t R (1 : Fin 2) * g_ t / (((Fintype.card (Fin 2) : ℕ) : ℝ) * bh.prodCharge oo (fun _ => g_ t) (R := R) (1 : Fin 2)) = _
  rw [e1, show bs t R (1 : Fin 2) = b1 t from rfl, b1, Fintype.card_fin]
  have h0 : g_ t ≠ 0 := by linarith
  push_cast; field_simp
theorem bs_q0 (t : ℕ) (R : Unit) : bh.chart oo (bs t) R (0 : Fin 2) = 1/2 - (g_ t)⁻¹ / 2 := by
  have h := (ChargedChartBijection.chart_mem branchOrHalt_productive (charge_one bh) (bs_s t)).1.2 R
  change ∑ p : Fin 2, bh.chart oo (bs t) R p = 1 at h
  rw [Fin.sum_univ_two, bs_q] at h; linarith
theorem cr_h (R : Unit) (p : bh.Production R) : critRows R p = 1/2 := by
  have h := critRows_proper.2 R
  unfold critRows boomRows; split_ifs <;> norm_num
theorem bs_d : Tendsto (fun t => bh.drawnChart false oo (bs t)) atTop (𝓝 critRows) := by
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  rw [cr_h R p]
  change Tendsto (fun t => bh.chart oo (bs t) R p) atTop _
  by_cases h : (show Fin 2 from p) = 0
  · have : p = (0 : Fin 2) := h
    subst this
    simp only [bs_q0]
    have h := (gi.div_const 2).const_sub (1/2); rw [zero_div, sub_zero] at h; exact h
  · have : p = (1 : Fin 2) := by
      have h2 : ∀ q : Fin 2, q ≠ 0 → q = 1 := by decide
      exact h2 p h
    subst this
    simp only [bs_q]
    have h := (gi.div_const 2).const_add (1/2); rw [zero_div, add_zero] at h; exact h
theorem bs_dir (t : ℕ) : ChapterVI.chargeDirection ((bh.cutIf false).chargedLfp oo (bs t)) = fun _ => 1 := by
  change ChapterVI.chargeDirection (bh.chargedLfp oo (bs t)) = _
  rw [bs_e]; funext R
  have := g2 t
  change g_ t / ∑ _S : Unit, g_ t = 1
  rw [Finset.univ_unique, Finset.sum_singleton]; exact div_self (by linarith)
theorem bs_c : MapClusterPt ((critRows, fun _ => 1) : bh.ProdFun × (Unit → ℝ)) atTop fun t => (bh.drawnChart false oo (bs t), ChapterVI.chargeDirection ((bh.cutIf false).chargedLfp oo (bs t))) := by
  simp only [bs_dir]
  exact (bs_d.prodMk_nhds tendsto_const_nhds).mapClusterPt
theorem bs_c1 : MapClusterPt (critRows : bh.ProdFun) atTop fun t => bh.drawnChart false oo (bs t) := bs_d.mapClusterPt
/-! ### use frequencies -/
theorem frq {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} (ha : G.IsAdmissibleGrammar s oo) {m : G.ProdFun} (hm : G.IsShareVector m) :
    ∃ v : V → ℝ, (∀ R, 0 ≤ v R) ∧ ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw false oo m s = ENNReal.ofReal (v R * G.chart oo m R p) := by
  obtain ⟨hp, -, hs⟩ := ChargedChartBijection.chart_mem ha.productive (charge_one G) hm
  classical
  refine ⟨G.treeLawVisitation (G.chart oo m) s, fun R => Skeleton.treeLawVisitation_nonneg hp.1 s R, fun R p => ?_⟩
  rw [G.shareLaw_of_isProperLaw false oo m s hp]
  exact VisitationNeumann.lintegral_useCount_eq_ofReal G hp hs s p
theorem slp {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} (ha : G.IsAdmissibleGrammar s oo) {m : G.ProdFun} (hm : G.IsShareVector m) : IsProbabilityMeasure (G.shareLaw false oo m s) := by
  obtain ⟨hp, -, hs⟩ := ChargedChartBijection.chart_mem ha.productive (charge_one G) hm
  rw [G.shareLaw_of_isProperLaw false oo m s hp]
  exact ⟨derivationMeasure_univ_of_isSubcriticalLaw G hp hs s⟩
theorem fr {m : bh.ProdFun} (hm : bh.IsShareVector m) (R : Unit) (p : bh.Production R) :
    (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂bh.shareLaw false oo m ()).toReal / (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂bh.shareLaw false oo m ()).toReal = bh.chart oo m R p := by
  classical
  obtain ⟨v, hv, h⟩ := frq bh_adm hm
  have hp : bh.IsProperLaw (bh.chart oo m) := (ChargedChartBijection.chart_mem bh_adm.productive (charge_one bh) hm).1
  haveI := slp bh_adm hm
  have hn : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂bh.shareLaw false oo m () = ENNReal.ofReal (v ()) := by
    rw [Skeleton.lintegral_nodeCount_eq_sum_lintegral_useCount]
    simp only [h]
    rw [Fintype.sum_sigma, Finset.univ_unique, Finset.sum_singleton]
    change ∑ p : Fin 2, ENNReal.ofReal (v () * bh.chart oo m () p) = _
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hv _) (hp.1 _ _), ← Finset.mul_sum]
    have h9 := hp.2 ()
    change ∑ p : Fin 2, bh.chart oo m () p = 1 at h9
    rw [h9, mul_one]
  have h1 := Skeleton.one_le_lintegral_nodeCount (bh.shareLaw false oo m ())
  rw [hn] at h1
  have h0 : 0 < v () := by
    by_contra hc
    rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 hc)] at h1; simp at h1
  rw [hn, h, ENNReal.toReal_ofReal (mul_nonneg (hv R) (hp.1 R p)), ENNReal.toReal_ofReal h0.le]
  exact mul_div_cancel_left₀ _ h0.ne'
def fh : bh.ProdFun := fun _ _ => 1/2
theorem fh_t : bh.IsFrequencyTarget fh := ⟨fun _ _ => by norm_num [fh], by
  change ∑ _R : Unit, ∑ _p : Fin 2, (1/2:ℝ) = 1; simp⟩
theorem fh_r : bh.frequencyRootMass fh () = 0 := by
  change (∑ _p : Fin 2, (1/2:ℝ)) - bh.countInflow fh () = 0
  have : bh.countInflow fh () = 1 := by
    change ∑ _T : Unit, ∑ q : Fin 2, (1/2:ℝ) * ((if (q:ℕ) = 0 then 2 else 0 : ℕ) : ℝ) = 1
    simp [Fin.sum_univ_two]
  rw [this]; simp
theorem fh_l (R : Unit) (p : bh.Production R) : Tendsto (fun k => (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂bh.shareLaw false oo (bs k) ()).toReal / (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂bh.shareLaw false oo (bs k) ()).toReal) atTop (𝓝 (fh R p)) := by
  simp only [fun k => fr (bs_s k) R p]
  have h := (tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 bs_d) R)) p
  rw [cr_h R p] at h; exact h
def fc : cg.ProdFun := fun _ _ => 1/4
theorem fc_t : cg.IsFrequencyTarget fc := ⟨fun _ _ => by norm_num [fc], by
  change ∑ _R : Fin 2, ∑ _p : Bool, (1/4:ℝ) = 1; simp; norm_num⟩
theorem fo_t : halt.IsFrequencyTarget oo := ⟨fun _ _ => one_pos, by simp [Skeleton.ruleMass, oo]⟩
theorem h_u (p : halt.Production ()) (τ : halt.Derivation ()) : Skeleton.Derivation.useCount ⟨(), p⟩ τ = 1 := by
  rw [B1.t_eq τ (A7.leaf halt () p fun _ => rfl)]; exact A7.uc_eq _ _ _ _
theorem h_n (τ : halt.Derivation ()) : DerivationLaw.nodeCount τ = 1 := by
  rw [B1.t_eq τ (A7.leaf halt () () fun _ => rfl)]; simp [A7.leaf, DerivationLaw.nodeCount]
theorem fo_e (R : Unit) (p : halt.Production R) : ∫⁻ τ, (Skeleton.Derivation.useCount ⟨R, p⟩ τ : ℝ≥0∞) ∂halt.shareLaw false oo oo () = ENNReal.ofReal (oo R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂halt.shareLaw false oo oo () := by
  rw [show ENNReal.ofReal ((oo : halt.ProdFun) R p) = 1 from ENNReal.ofReal_one, one_mul]
  exact lintegral_congr fun τ => by rw [h_u p τ, h_n τ]
theorem ec1 (μ : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] (R : Unit) (p : halt.Production R) : halt.expectedCountsUnder μ R p = 1 := by
  classical
  change (∫⁻ τ, DerivationLaw.derivProductionCount halt p τ ∂μ).toReal = 1
  rw [lintegral_congr (g := fun _ => 1) fun τ => by rw [← VisitationNeumann.useCount_cast, h_u p τ]; simp]
  simp
theorem ecr (μ : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] (R : Unit) : 0 < halt.ruleMass (halt.expectedCountsUnder μ) R := by
  refine Finset.sum_pos (fun p _ => by rw [ec1]; exact one_pos) ⟨Classical.arbitrary _, Finset.mem_univ _⟩
theorem ek (μ : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] (R : Unit) : ∃ k : ℝ, ∀ p : halt.Production R, (oo : halt.ProdFun) R p = k * (halt.expectedCountsUnder μ R p * (halt.cutIf false).prodChargeFun oo ((halt.cutIf false).repricedChargedLfp oo oo) R p) := by
  refine ⟨1, fun p => ?_⟩
  rw [ec1, show (halt.cutIf false).prodChargeFun oo ((halt.cutIf false).repricedChargedLfp oo oo) R p = _ from Skeleton.prodChargeFun_apply (G := halt.cutIf false) _ _ _ _]
  change (1:ℝ) = 1 * (1 * (1 + ∑ S : Unit, ((0:ℕ):ℝ) * _)); simp
/-! ### rounds with a prior on halt -/
theorem mr (d : halt.ObservationData ()) : PricedGrammars.Skeleton.mapRoundAt false halt oo oo 1 d oo = oo :=
  hu ⟨fun R p => ((ChapterVI.mapRound_spec halt () oo B1.ha false oo oo_s 1 one_pos d oo (h_fed false d)).2.2.2.2.2.1.1 R p).le, (ChapterVI.mapRound_spec halt () oo B1.ha false oo oo_s 1 one_pos d oo (h_fed false d)).2.2.2.2.2.1.2⟩
theorem mi (d : halt.ObservationData ()) (k : ℕ) : PricedGrammars.Skeleton.mapIterateAt false halt oo oo 1 d oo k = oo := Function.iterate_fixed (mr d) k
theorem ml (d : halt.ObservationData ()) : MapClusterPt (oo : halt.ProdFun) atTop fun k => PricedGrammars.Skeleton.mapIterateAt false halt oo oo 1 d oo k := by
  simp only [mi]; exact tendsto_const_nhds.mapClusterPt
theorem hfin (S : Set (halt.Derivation ())) : S.Finite := (Set.subsingleton_univ_iff.2 ⟨B1.t_eq⟩ |>.anti (Set.subset_univ S)).finite
/-! ### peeling -/
def pa : Fin 1 → T0.two.ProdFun := fun _ _ p => if p = p0 then 1 else 0
def pc : ℕ → (Fin 1 → ℝ) × (Unit → ℝ) := fun _ => (fun _ => 1, fun _ => 0)
theorem prc (p : T0.two.Production ()) : T0.two.refusalReducedCost pa (pc 0).1 (pc 0).2 () p = if p = p0 then 1 else 0 := by
  simp [Skeleton.refusalReducedCost, pc, pa]
theorem pr1 (i : ℕ) (h : i ≤ 0) : T0.two.IsPeelRound pa (fun _ => 0) () (T0.two.peelMask pa pc i) (pc i).1 (pc i).2 := by
  obtain rfl := Nat.le_zero.1 h
  refine ⟨fun _ => zero_le_one, fun R _ p _ => ?_, by simp [Skeleton.refusalValue, pc]⟩
  rw [show T0.two.refusalReducedCost pa (pc 0).1 (pc 0).2 R p = _ from prc p]; split_ifs <;> norm_num
theorem pr2 : p0 ∉ T0.two.peelMask pa pc (0 + 1) () := fun h => by
  have := (Finset.mem_filter.1 h).2
  rw [prc, if_pos rfl] at this; linarith
def l1 : T0.two.Derivation () := A7.leaf T0.two () p1 fun _ => rfl
theorem pr3 : T0.two.UsesMeetCountConditions pa (fun _ => 0) (Measure.dirac l1) := by
  classical
  refine ⟨fun R p => ?_, fun i => ?_⟩
  · rw [lintegral_dirac, ← VisitationNeumann.useCount_cast]; exact ENNReal.natCast_ne_top _
  · change ∑ R : Unit, ∑ p : Fin 2, pa i R p * T0.two.expectedCountsUnder _ R p ≤ 0
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two]
    have h1 : T0.two.expectedCountsUnder (Measure.dirac l1) () (0 : Fin 2) = 0 := by
      change (∫⁻ τ, DerivationLaw.derivProductionCount T0.two p0 τ ∂Measure.dirac l1).toReal = 0
      rw [lintegral_dirac, ← VisitationNeumann.useCount_cast, show Skeleton.Derivation.useCount ⟨(), p0⟩ l1 = 0 from A7.uc_ne _ _ _ _ _ fun h => p01 (by simpa using h.symm)]; simp
    have h2 : pa i () (1 : Fin 2) = 0 := if_neg p01.symm
    change pa i () (0 : Fin 2) * T0.two.expectedCountsUnder (Measure.dirac l1) () (0 : Fin 2) + pa i () (1 : Fin 2) * _ ≤ 0
    rw [h1, h2]; simp
theorem pN {N : T0.two.ProdFun} (h : T0.two.MeetsCountConditions pa (fun _ => 0) N) : N () p0 ≤ 0 := by
  have h1 := h 0
  change ∑ R : Unit, ∑ p : Fin 2, pa 0 R p * N R p ≤ 0 at h1
  rw [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two] at h1
  have h2 : pa 0 () (1 : Fin 2) = 0 := if_neg p01.symm
  have h3 : pa 0 () (0 : Fin 2) = 1 := if_pos rfl
  change pa 0 () (0 : Fin 2) * N () (0 : Fin 2) + pa 0 () (1 : Fin 2) * _ ≤ 0 at h1
  rw [h2, h3] at h1; linarith
theorem pz {n : ℕ} {c : ℕ → (Fin 1 → ℝ) × (Unit → ℝ)} {A : Prop}
    (h : A ∧ (∀ j < n, T0.two.IsPeelRound pa (fun _ => 0) () (T0.two.peelMask pa c j) (c j).1 (c j).2) ∧
      ((T0.two.IsPeelRound pa (fun _ => 0) () (T0.two.peelMask pa c n) (c n).1 (c n).2 ∧ Skeleton.refusalValue (fun _ => 0) (c n).1 (c n).2 () < 0) ∨
        ∃ N : T0.two.ProdFun,
          (∀ R (p : T0.two.Production R), CountFlow.UsedReaches T0.two (fun T q => q ∈ T0.two.peelMask pa c n T) () R ∧ p ∈ T0.two.peelMask pa c n R → 0 < N R p) ∧
          (∀ R (p : T0.two.Production R), ¬ (CountFlow.UsedReaches T0.two (fun T q => q ∈ T0.two.peelMask pa c n T) () R ∧ p ∈ T0.two.peelMask pa c n R) → N R p = 0) ∧
          T0.two.ConservesFlow N (Pi.single () 1) ∧ T0.two.MeetsCountConditions pa (fun _ => 0) N)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  swap; · exact hn
  exfalso
  have hu : ∀ p : T0.two.Production (), p ∈ T0.two.peelMask pa c 0 () := fun p => Finset.mem_univ p
  rcases h.2.2 with ⟨h1, h2⟩ | ⟨N, h1, -, -, h2⟩
  · have h3 := h1.2.1 () .refl p1 (hu p1)
    have h4 : T0.two.refusalReducedCost pa (c 0).1 (c 0).2 () p1 = (c 0).2 () := by
      simp [Skeleton.refusalReducedCost, pa, p01.symm]
    rw [h4] at h3
    simp only [Skeleton.refusalValue, mul_zero, Finset.sum_const_zero, zero_add] at h2
    linarith
  · exact absurd (h1 () p0 ⟨.refl, hu p0⟩) (not_lt.2 (pN h2))
theorem pm {A : Unit → Prop} {M : ∀ R, Finset (halt.Production R)} {N : halt.ProdFun} {B : Prop}
    (h : (∀ R (p : halt.Production R), A R ∧ p ∈ M R → 0 < N R p) ∧ (∀ R (p : halt.Production R), ¬ (A R ∧ p ∈ M R) → N R p = 0) ∧ halt.ConservesFlow N (Pi.single () 1) ∧ B)
    (p : halt.Production ()) : A () ∧ p ∈ M () := by
  by_contra hc
  have h1 := h.2.1 () p hc
  have h2 := h.2.2.1.balance ()
  have h3 : halt.ruleMass N () = N () p := Fintype.sum_eq_single p fun q hq => absurd rfl hq
  have h4 : 0 ≤ halt.countInflow N () := Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun q _ => mul_nonneg (h.2.2.1.count_nonneg _ _) (Nat.cast_nonneg _)
  rw [h3, h1, Pi.single_eq_same] at h2; linarith
theorem pn {A : Unit → Prop} {M : ∀ R, Finset (T0.two.Production R)} {N : T0.two.ProdFun} {B C : Prop}
    (h : (∀ R (p : T0.two.Production R), A R ∧ p ∈ M R → 0 < N R p) ∧ B ∧ C ∧ T0.two.MeetsCountConditions pa (fun _ => 0) N) : ¬ (A () ∧ p0 ∈ M ()) :=
  fun hc => absurd (h.1 () p0 hc) (not_lt.2 (pN h.2.2.2))
/-! ### equal weights -/
theorem lg (k : ℕ) : Tendsto (fun n : ℕ => Real.log ((n:ℝ) + 2) ^ k / ((n:ℝ) + 2)) atTop (𝓝 0) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
  exact h.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
theorem w1 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (fun _ : ℕ => (1:ℝ)) i ^ 2) / (∑ i ∈ Finset.range n, (fun _ : ℕ => (1:ℝ)) i) ^ 2) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n => ?_
  simp only [Function.comp, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : (n:ℝ) ≠ 0 := by positivity
    field_simp
theorem w2 : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ i < n, (fun _ : ℕ => (1:ℝ)) i / ∑ j ∈ Finset.range n, (fun _ : ℕ => (1:ℝ)) j ≤ C / n := ⟨1, fun n _ i _ => by simp⟩
theorem w3 (k : ℕ) : Tendsto (fun n : ℕ => ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun _ : ℕ => (1:ℝ)) / ∑ i ∈ Finset.range (n + 1), (fun _ : ℕ => (1:ℝ)) i) * Real.log ((n:ℝ) + 2) ^ k) atTop (𝓝 0) := by
  have h2 := (lg k).const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h2
  · have : 0 ≤ Real.log ((n:ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [Finset.sup'_const]; positivity
  · have h0 : 0 ≤ Real.log ((n:ℝ) + 2) ^ k := pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) k
    have hn := Nat.cast_nonneg (α := ℝ) n
    simp only [Finset.sup'_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rw [show 2 * (Real.log ((n:ℝ) + 2) ^ k / ((n:ℝ) + 2)) = (2 / ((n:ℝ) + 2)) * Real.log ((n:ℝ) + 2) ^ k by ring]
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
theorem w4 : Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range n, (fun _ : ℕ => (1:ℝ)) i) ^ 2 / ∑ i ∈ Finset.range n, (fun _ : ℕ => (1:ℝ)) i ^ 2) / Real.log ((n:ℝ) + 2)) atTop atTop := by
  have h2 := (lg 1).const_mul 3
  rw [mul_zero] at h2
  have h3 : Tendsto (fun n : ℕ => Real.log ((n:ℝ) + 2) / (n:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' ?_ ?_ h2, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 ≤ Real.log ((n:ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : 0 ≤ Real.log ((n:ℝ) + 2) := Real.log_nonneg (by linarith)
      rw [pow_one, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      exact div_pos (Real.log_pos (by linarith)) (by positivity)
  refine (tendsto_inv_nhdsGT_zero.comp h3).congr fun n => ?_
  simp only [Function.comp, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_div]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : (n:ℝ) ≠ 0 := by positivity
    congr 1; field_simp
/-! ### projections and small facts for the values -/
theorem k1 {A B : Prop} (h : A ∧ B) : A := h.1
theorem k2 {A B C : Prop} (h : A ∧ B ∧ C) : B := h.2.1
theorem noC (a : halt.CoordIdx) : False := a.2 rfl
theorem hAL : TendstoInMeasure onePoint (fun (n : ℕ) (ω : Unit) =>
    Real.sqrt n • (halt.simplexCoords ((fun _ _ => oo : ∀ n : ℕ, (Fin n → halt.Derivation ()) → halt.ProdFun) n fun i => haltDraws () i ω) - halt.simplexCoords oo)
      - (Real.sqrt n)⁻¹ • ∑ i : Fin n, (fun _ _ => 0 : halt.Derivation () → halt.CoordIdx → ℝ) (haltDraws () i ω)) atTop 0 := by
  have : (fun (n : ℕ) (ω : Unit) =>
    Real.sqrt n • (halt.simplexCoords ((fun _ _ => oo : ∀ n : ℕ, (Fin n → halt.Derivation ()) → halt.ProdFun) n fun i => haltDraws () i ω) - halt.simplexCoords oo)
      - (Real.sqrt n)⁻¹ • ∑ i : Fin n, (fun _ _ => 0 : halt.Derivation () → halt.CoordIdx → ℝ) (haltDraws () i ω)) = fun _ => 0 := by
    funext n ω a; exact (noC a).elim
  rw [this]; exact fun ε hε => by simp [hε.ne']
theorem hRAL : halt.IsRAL onePoint (haltDraws ()) false oo oo (fun _ _ => oo) (fun _ _ => 0) where
  memLp a := (noC a).elim
  integral_eq_zero a := (noC a).elim
  expansion := hAL
  regular a := (noC a).elim
abbrev hCR := (ChapterVI.isClassicallyRegular_iff_isRAL halt () oo B1.ha false oo oo_s onePoint (haltDraws ()) (@halt_sample () _ (slp B1.ha oo_s)) (fun _ _ => oo) (fun _ _ => 0)
  (fun a => (noC a).elim) (fun a => (noC a).elim) hAL).2 hRAL
theorem rC_p (R : Unit) (p : rs.Production R) : 0 < rC.count R p := by rw [rC_count]; exact one_pos
theorem rC_v : rC.IsVisited () := Finset.sum_pos (fun p _ => rC_p () p) ⟨true, Finset.mem_univ _⟩
theorem rC_m : rs.mult () true () ≠ 0 := by change (1:ℕ) ≠ 0; decide
theorem cv0 : A7.crC.IsVisited 0 := by
  change 0 < cg.ruleMass A7.crC.count 0
  rw [A7.crC_count]; change 0 < ∑ p : Bool, _; simp
theorem cv1 : ¬ A7.crC.IsVisited 1 := by
  change ¬ 0 < cg.ruleMass A7.crC.count 1
  rw [A7.crC_count]; simp [Skeleton.ruleMass]
theorem cc0 : A7.crC.count 0 true = 0 := by rw [A7.crC_count]; simp
abbrev mE := ChapterVI.isShareVector_mapEstimate_lintegral_useCount halt () oo B1.ha false oo oo_s (haltCorpus ()) 1 one_pos
abbrev mQ : halt.ProdFun := fun R p => (haltCorpus ()).augmentedCount false oo oo 1 R p / halt.ruleMass ((haltCorpus ()).augmentedCount false oo oo 1) R
theorem mQ_p : halt.IsProperLaw mQ := by
  rw [show mQ = _ from (ChapterVI.mapEstimate_maximizes_augmentedLogLik halt () oo B1.ha false oo oo_s (haltCorpus ()) 1 one_pos).2.2.2.2]
  exact (ChargedChartBijection.chart_mem B1.ha.productive (charge_one halt) mE.1).1
theorem yi : ProbabilityTheory.iIndepFun (fun (rk : (_ : Unit) × ℕ) (_ : Unit) => (() : halt.Production rk.1)) onePoint := A7.cindep (β := Unit) fun _ => ()
theorem yl (R : Unit) (k : ℕ) (p : halt.Production R) : onePoint.real {ω : Unit | (() : halt.Production R) = p} = haltRows R p := by
  rw [show {ω : Unit | (() : halt.Production R) = p} = Set.univ from Set.eq_univ_of_forall fun _ => rfl, probReal_univ, haltRows_eq]
theorem sg {N : ℕ} (Y : ∀ R : Unit, ℕ → halt.Production R) (w : Fin N → halt.Derivation ()) : TreeSampleBox.StreamGenerated halt Y w := fun _ _ => rfl
def eT : CappedSampler.Trace Unit := ⟨0, fun _ => (), fun _ => 0, fun _ => true⟩
theorem eT1 : CappedSampler.NoRejection eT := fun _ _ => rfl
theorem eT2 : CappedSampler.InOrder eT := fun _ h => absurd h (Nat.not_lt_zero _)
theorem eT0 (R : Unit) : ¬ 0 < CappedSampler.visits eT R := by simp [CappedSampler.visits, eT, CappedSampler.visitsUpTo]
open Classical in
noncomputable def P1 {N : ℕ} (w : Unit → Fin N → halt.Derivation ()) (ω : Unit) : halt.ProdFun := fun R p =>
  if 0 < TreeSampleBox.batchVisits halt (w ω) R then TreeSampleBox.empFreq halt (w ω) R p else haltRows R p
open Classical in
noncomputable def H1 {N : ℕ} (c : ℝ) (w : Unit → Fin N → halt.Derivation ()) (ω : Unit) : Unit → ℝ := fun R =>
  if 0 < TreeSampleBox.batchVisits halt (w ω) R then ProbabilityTheory.ConfidenceBox.radiusTel c 1 (TreeSampleBox.batchVisits halt (w ω) R) else 1
theorem b1a {N : ℕ} {c : ℝ} {w : Unit → Fin N → halt.Derivation ()} (ω : Unit) (R : Unit) (h : 0 < TreeSampleBox.batchVisits halt (w ω) R) :
    (∀ p : halt.Production R, P1 w ω R p = TreeSampleBox.empFreq halt (w ω) R p) ∧ H1 c w ω R = ProbabilityTheory.ConfidenceBox.radiusTel c 1 (TreeSampleBox.batchVisits halt (w ω) R) :=
  ⟨fun _ => if_pos h, if_pos h⟩
theorem b1b {N : ℕ} {c : ℝ} {w : Unit → Fin N → halt.Derivation ()} (ω : Unit) (R : Unit) (h : TreeSampleBox.batchVisits halt (w ω) R = 0) :
    ProbabilityTheory.ConfidenceBox.IsRow (P1 w ω R) ∧ H1 c w ω R = 1 := by
  have hn : ¬ 0 < TreeSampleBox.batchVisits halt (w ω) R := by omega
  refine ⟨?_, if_neg hn⟩
  rw [show P1 w ω R = haltRows R from funext fun p => if_neg hn]; exact hrow R
def r3D : R3.Derivation ⟨⟨(), ()⟩, ()⟩ := A7.leaf R3 _ (Classical.arbitrary _) fun _ => rfl
theorem kK {K : Set halt.ProdFun} {A B : Prop} (h : A ∧ B ∧ ∀ m : halt.ProdFun, PricedGrammars.Skeleton.IsFedAt false halt oo (haltData ()) m → ∀ k : ℕ, PricedGrammars.Skeleton.mapIterateAt false halt oo oo 1 (haltData ()) m (k + 1) ∈ K) :
    PricedGrammars.Skeleton.mapIterateAt false halt oo oo 1 (haltData ()) oo (0 + 1) ∈ K := h.2.2 oo (h_fed false _) 0
/-! ### two stops with different charges -/
abbrev tC := T0.twoCharge
theorem tC_a : T0.two.IsAdmissibleGrammar () tC := T0.two_admissible () T0.twoCharge_pos
theorem pcf (γ : T0.two.ProdFun) (Γ : Unit → ℝ) (p : T0.two.Production ()) : T0.two.prodCharge γ Γ p = γ () p := by
  change γ () p + ∑ S : Unit, ((0:ℕ):ℝ) * Γ S = _; simp
theorem lfp_g {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint γ m Γ) : G.chargedLfp γ m = Γ := by
  have h' := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  exact le_antisymm (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 h'.isSubsolution h.isSupersolution)
    (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 h.isSubsolution h'.isSupersolution)
theorem q_full {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (η : T0.two.ProdFun) : @Skeleton.IsQuotientFullRank Unit _ T0.two D tC η := by
  refine (Skeleton.isQuotientFullRank_iff T0.two_productive T0.twoCharge_pos η).2 fun R => ⟨by simp [Skeleton.n], fun _ => ⟨p0, p1, ?_⟩⟩
  rw [show T0.two.prodChargeFun tC _ R p0 = tC () p0 from pcf _ _ _, show T0.two.prodChargeFun tC _ R p1 = tC () p1 from pcf _ _ _]
  norm_num [tC, T0.twoCharge, p0, p1]
section
variable {D : DecidableEq (Σ R : Unit, T0.two.Production R)}
abbrev JJ (D : DecidableEq (Σ R : Unit, T0.two.Production R)) (η : T0.two.ProdFun) (p : T0.two.Production ()) : ℝ := @Skeleton.residualJacobian Unit _ T0.two D tC η () ⟨(), p⟩
def dv : (Σ R : Unit, T0.two.Production R) → ℝ := fun a => if a.2 = p0 then 1 else -1
theorem dv_g : T0.two.IsGaugeFixed (Sigma.curry dv) := fun R => by
  change ∑ p : Fin 2, (if p = p0 then (1:ℝ) else -1) = 0
  rw [Fin.sum_univ_two, if_pos rfl, if_neg p01.symm]; norm_num
theorem Jv (η : T0.two.ProdFun) (v : (Σ R : Unit, T0.two.Production R) → ℝ) (R : Unit) : (@Skeleton.residualJacobian Unit _ T0.two D tC η).mulVec v R = JJ D η p0 * v ⟨(), p0⟩ + JJ D η p1 * v ⟨(), p1⟩ := by
  change ∑ a : (Σ R : Unit, T0.two.Production R), _ * v a = _
  rw [Fintype.sum_sigma, Finset.univ_unique, Finset.sum_singleton]
  exact Fin.sum_univ_two _
theorem J_ne (η : T0.two.ProdFun) : JJ D η p0 - JJ D η p1 ≠ 0 := fun h => by
  have h1 := q_full (D := D) η dv dv_g (by
    funext R
    change _ = (0:ℝ)
    have := Jv (D := D) η dv R
    rw [show dv ⟨(), p0⟩ = 1 from if_pos rfl, show dv ⟨(), p1⟩ = -1 from if_neg p01.symm] at this
    exact this.trans (by linarith))
  have h2 : dv ⟨(), p0⟩ = 0 := congrFun h1 _
  rw [show dv ⟨(), p0⟩ = 1 from if_pos rfl] at h2; exact one_ne_zero h2
end
theorem q_gain {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (η : T0.two.ProdFun) : 0 < @Skeleton.quotientMinGain Unit _ T0.two D tC η := by
  refine Real.sqrt_pos.2 (lt_of_lt_of_le (b := (JJ D η p0 - JJ D η p1) ^ 2 / 2) ?_ (le_csInf ?_ ?_))
  · have := J_ne (D := D) η; positivity
  · refine ⟨_, dv, fun h => ?_, dv_g, rfl⟩
    have h2 : dv ⟨(), p0⟩ = 0 := congrFun h _
    rw [show dv ⟨(), p0⟩ = 1 from if_pos rfl] at h2; exact one_ne_zero h2
  · rintro t ⟨v, hv, hg, rfl⟩
    have h1 : v ⟨(), p0⟩ + v ⟨(), p1⟩ = 0 := by
      have := hg ()
      change ∑ p : Fin 2, v ⟨(), p⟩ = 0 at this
      rwa [Fin.sum_univ_two] at this
    have h2 : v ⟨(), p1⟩ = - v ⟨(), p0⟩ := by linarith
    have h3 : v ⟨(), p0⟩ ≠ 0 := fun h => hv (by
      funext ⟨R, p⟩
      rcases (show ∀ p : Fin 2, p = 0 ∨ p = 1 by decide) p with rfl | rfl
      · exact h
      · change v ⟨(), p1⟩ = 0; rw [h2, h, neg_zero])
    have e1 : v ⬝ᵥ v = 2 * v ⟨(), p0⟩ ^ 2 := by
      change ∑ a : (Σ R : Unit, T0.two.Production R), v a * v a = _
      rw [Fintype.sum_sigma, Finset.univ_unique, Finset.sum_singleton]
      refine (Fin.sum_univ_two _).trans ?_
      change v ⟨(), p0⟩ * v ⟨(), p0⟩ + v ⟨(), p1⟩ * v ⟨(), p1⟩ = _
      rw [h2]; ring
    have e2 : (@Skeleton.residualJacobian Unit _ T0.two D tC η).mulVec v ⬝ᵥ (@Skeleton.residualJacobian Unit _ T0.two D tC η).mulVec v = ((JJ D η p0 - JJ D η p1) * v ⟨(), p0⟩) ^ 2 := by
      change ∑ R : Unit, _ * _ = _
      rw [Finset.univ_unique, Finset.sum_singleton, Jv, h2]; ring
    rw [e1, e2]
    refine le_of_eq ?_
    field_simp
abbrev es (η : T0.two.ProdFun) : Unit → ℝ := fun R => T0.two.momentMap tC η R - 1
theorem q_grad {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (η : T0.two.ProdFun) : @Skeleton.objectiveGradient Unit _ T0.two D tC (es η) η ≠ 0 := fun h => by
  rw [Skeleton.objectiveGradient_eq_transpose_mulVec _ (Skeleton.differentiableAt_momentMap T0.two_productive T0.twoCharge_pos η)] at h
  have h1 : ∀ p : T0.two.Production (), JJ D η p = 0 := fun p => by
    have h2 := congrFun h ⟨(), p⟩
    change ∑ R : Unit, T0.two.residualJacobian tC η R ⟨(), p⟩ * (T0.two.momentMap tC η R - (T0.two.momentMap tC η R - 1)) = 0 at h2
    rw [Finset.univ_unique, Finset.sum_singleton, sub_sub_cancel, mul_one] at h2; exact h2
  exact J_ne (D := D) η (by rw [h1, h1, sub_zero])
theorem q_src : 0 < √(∑ p, T0.two.logitSource tC (T0.two.softmaxShare 0) () p ^ 2) := by
  classical
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun p _ => sq_nonneg _) fun h => ?_)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).1 h.symm
  have h2 : ∀ p : T0.two.Production (), JJ (inferInstance) 0 p = 0 := fun p => by
    unfold JJ
    rw [Skeleton.residualJacobian_apply_eq_mul T0.two_productive T0.twoCharge_pos, pow_eq_zero_iff two_ne_zero |>.1 (h1 p (Finset.mem_univ _)), mul_zero]
  exact J_ne (D := inferInstance) 0 (by rw [h2, h2, sub_zero])
theorem sm0 {V : Type*} [Fintype V] {G : Skeleton V} : G.softmaxShare 0 = oo := by
  funext R p
  have : (G.n R : ℝ) ≠ 0 := by
    haveI := G.nonempty R
    exact_mod_cast (Fintype.card_pos (α := G.Production R)).ne'
  simp only [Skeleton.softmaxShare, Pi.zero_apply, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (G.n R : ℝ) * (1 / (G.n R : ℝ)) = 1
  field_simp
theorem q_mom (R : Unit) : T0.two.momentMap tC 0 R = 4/3 := by
  change T0.two.chargedLfp tC (T0.two.softmaxShare 0) R = _
  rw [sm0, lfp_g T0.two_productive T0.twoCharge_pos oo_s (Γ := fun _ => 4/3) ⟨fun _ => by norm_num, fun R => ?_⟩]
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ p : Fin 2, 1 * (T0.two.prodCharge tC (fun _ => 4/3) (R := ()) p)⁻¹ = 4/3
  simp only [pcf]
  rw [Fin.sum_univ_two, Fintype.card_fin]; norm_num [tC, T0.twoCharge]
abbrev qc := T0.two.chart tC (T0.two.softmaxShare 0) () p0
theorem qc_p : 0 < qc := (ChargedChartBijection.chart_mem T0.two_productive T0.twoCharge_pos (Skeleton.isShareVector_softmaxShare (G := T0.two) 0)).2.1 () p0
theorem q_abs : 0 < |T0.two.momentMap tC 0 () - tC () p0| := by
  rw [q_mom]; norm_num [tC, T0.twoCharge, p0]
theorem q_bin (R : Unit) (q : T0.two.Production R) : q = p0 ∨ q = p1 := (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q
/-! ### two stops with one charge: the solved charge does not move -/
theorem eqc (Γ : Unit → ℝ) (p q : T0.two.Production ()) : T0.two.prodChargeFun oo Γ () p = T0.two.prodChargeFun oo Γ () q := (pcf oo Γ p).trans (pcf oo Γ q).symm
theorem rk0 {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (η : T0.two.ProdFun) : (@Skeleton.residualJacobian Unit _ T0.two D oo η).rank = 0 := by
  classical
  have h := Skeleton.cutIf_rank_residualJacobian_eq_card T0.two () oo s2 false η
  have h' := h.trans (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun R hR => by
    obtain ⟨-, -, p, q, hpq⟩ := ((@Finset.mem_filter _ _ (_) _ _).1 hR).2; exact hpq (eqc _ p q)))
  have e : ∀ D' : DecidableEq (Σ R : Unit, T0.two.Production R), D = D' := fun D' => Subsingleton.elim _ _
  exact (congrArg (fun D' => (@Skeleton.residualJacobian Unit _ T0.two D' oo η).rank) (e _)).trans h'
theorem hrk {D : DecidableEq (Σ R : Unit, T0.two.Production R)} : ∃ U : Set T0.two.ProdFun, IsOpen U ∧ (0 : T0.two.ProdFun) ∈ U ∧ (∀ (η : T0.two.ProdFun) (c : Unit → ℝ), η ∈ U → (T0.two.cutIf false).gaugeShift η c ∈ U) ∧
    ∀ η ∈ U, (@Skeleton.residualJacobian Unit _ (T0.two.cutIf false) D oo η).rank = 0 := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => trivial, fun η _ => rk0 (D := D) η⟩
theorem hd1 : 1 = (∑ R, (T0.two.n R - 1)) - 0 := by simp [Skeleton.n]
theorem hr0 (R : Unit) : ¬ (T0.two.Reach () R ∧ 2 ≤ T0.two.n R ∧ ∃ p q : T0.two.Production R,
    (T0.two.cutIf false).prodChargeFun oo ((T0.two.cutIf false).momentMap oo 0) R p ≠ (T0.two.cutIf false).prodChargeFun oo ((T0.two.cutIf false).momentMap oo 0) R q) := fun hR => by
  obtain ⟨-, -, p, q, hpq⟩ := hR; exact hpq (eqc _ p q)
theorem h_full (η : halt.ProdFun) : halt.IsQuotientFullRank oo η := by
  refine (Skeleton.isQuotientFullRank_iff B1.ha.productive (charge_one halt) η).2 fun R => ?_
  have : halt.n R = 1 := by simp [Skeleton.n]
  rw [this]; exact ⟨by norm_num, fun h => absurd h (by norm_num)⟩
/-! ### the likelihood of a count at two stops -/
theorem ch2 {m : T0.two.ProdFun} (hm : T0.two.IsShareVector m) (p : T0.two.Production ()) : T0.two.chart oo m () p = m () p / 2 := by
  have h2 : m () p0 + m () p1 = 2 := by
    have := hm.2 ()
    change ∑ p : Fin 2, m () p = ((Fintype.card (Fin 2) : ℕ) : ℝ) at this
    rw [Fin.sum_univ_two, Fintype.card_fin] at this; exact_mod_cast this
  rw [Skeleton.chart_eq, lfp_eq T0.two_productive hm (Γ := fun _ => 1) ⟨fun _ => zero_le_one, fun R => ?_⟩]
  · change m () p * 1 / (((Fintype.card (Fin 2) : ℕ) : ℝ) * T0.two.prodCharge oo (fun _ => 1) (R := ()) p) = _
    rw [pcf, Fintype.card_fin]; simp [oo]
  · change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ p : Fin 2, m () p * (T0.two.prodCharge oo (fun _ => 1) (R := ()) p)⁻¹ = 1
    simp only [pcf]
    rw [Fin.sum_univ_two, Fintype.card_fin]
    change ((2:ℕ):ℝ) / (m () p0 * (1:ℝ)⁻¹ + m () p1 * (1:ℝ)⁻¹) = 1
    rw [inv_one, mul_one, mul_one, h2]; norm_num
theorem lp (η : T0.two.ProdFun) : Real.log (T0.two.chart oo (T0.two.softmaxShare η) () p0) = η () p0 - Real.log (Real.exp (η () p0) + Real.exp (η () p1)) := by
  rw [ch2 (Skeleton.isShareVector_softmaxShare η)]
  have h : T0.two.softmaxShare η () p0 = 2 * (Real.exp (η () p0) / (Real.exp (η () p0) + Real.exp (η () p1))) := by
    change ((Fintype.card (Fin 2) : ℕ) : ℝ) * (Real.exp (η () p0) / ∑ q : Fin 2, Real.exp (η () q)) = _
    rw [Fin.sum_univ_two, Fintype.card_fin]; norm_num
  rw [h, mul_div_cancel_left₀ _ two_ne_zero, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
def gg : T0.two.ProdFun := fun _ q => if q = p0 then 1/2 else -1/2
theorem gg0 : gg ≠ 0 := fun h => by
  have := congrFun (congrFun h ()) p0
  rw [show gg () p0 = 1/2 from if_pos rfl] at this; norm_num at this
theorem ggs : 0 < ∑ R, ∑ q, gg R q * gg R q := by
  change 0 < ∑ R : Unit, ∑ q : Fin 2, gg R q * gg R q
  rw [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two]; norm_num [gg, p0]
theorem gder {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (R : Unit) (q : T0.two.Production R) :
    HasDerivAt (fun t : ℝ => Real.log (T0.two.chart oo (T0.two.softmaxShare (0 + t • @Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩)) () p0)) (gg R q) 0 := by
  simp only [lp]
  have hb : ∀ p : T0.two.Production (), @Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩ () p = if q = p then 1 else 0 := fun p => by
    change (Pi.single (M := fun _ => ℝ) (⟨R, q⟩ : Σ R : Unit, T0.two.Production R) (1:ℝ)) ⟨(), p⟩ = _
    by_cases h : q = p
    · subst h; rw [if_pos rfl]; exact Pi.single_eq_same _ _
    · rw [if_neg h]; exact Pi.single_eq_of_ne (fun h' => h (by simpa using h'.symm)) _
  have key : ∀ c0 c1 : ℝ, HasDerivAt (fun t : ℝ => t * c0 - Real.log (Real.exp (t * c0) + Real.exp (t * c1))) (c0 - (c0 + c1) / 2) 0 := fun c0 c1 => by
    have h0 : HasDerivAt (fun t : ℝ => t * c0) c0 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const c0
    have h1 : HasDerivAt (fun t : ℝ => t * c1) c1 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const c1
    have h2 := (h0.exp.add h1.exp).log (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have h3 := h0.sub h2
    refine h3.congr_deriv ?_
    simp; norm_num
  have h := key (@Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩ () p0) (@Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩ () p1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · rw [hb, hb]
    rcases q_bin () q with rfl | rfl
    · rw [if_pos rfl, if_neg p01, show gg R p0 = 1/2 from if_pos rfl]; norm_num
    · rw [if_pos rfl, if_neg p01.symm, show gg R p1 = -1/2 from if_neg p01.symm]; norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zero_add, smul_eq_mul]
def cnv : T0.two.ProdFun := fun _ p => if p = p0 then 1 else 0
theorem cs (Q : T0.two.ProdFun) : ∑ T, ∑ p, cnv T p * Real.log (Q T p) = Real.log (Q () p0) := by
  change ∑ T : Unit, ∑ p : Fin 2, cnv T p * Real.log (Q T p) = _
  rw [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two]
  change (if p0 = p0 then (1:ℝ) else 0) * Real.log (Q () p0) + (if p1 = p0 then (1:ℝ) else 0) * _ = _
  rw [if_pos rfl, if_neg p01.symm]; ring
theorem gd1 {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (R : Unit) (q : T0.two.Production R) :
    HasDerivAt (fun t : ℝ => ∑ T, ∑ p, cnv T p * Real.log (T0.two.drawnChart false oo (T0.two.softmaxShare (0 + t • @Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩)) T p)) (gg R q) 0 := by
  simp only [cs]; exact gder R q
def dO : T0.two.ObservationData () := ⟨1, fun _ => ⟨tE, ⟨A7.leaf T0.two () p0 fun _ => rfl, ⟨_, rfl⟩⟩⟩, fun _ => 1, fun _ => one_pos, by simp⟩
theorem two_sub (Q : T0.two.ProdFun) : T0.two.IsSubcriticalLaw Q := by
  change spectralRadius ℂ ((T0.two.meanMatrix Q).map Complex.ofReal) < 1
  rw [mm0 two_flat, show ((0 : Matrix Unit Unit ℝ).map Complex.ofReal) = 0 from by ext; simp, spectrum.spectralRadius_zero]; exact zero_lt_one
theorem em_v {m : T0.two.ProdFun} (h : T0.two.IsProperLaw (T0.two.chart oo m)) : T0.two.emLikelihood oo dO m = T0.two.chart oo m () p0 := by
  change ∏ i : Fin 1, (T0.two.rowsMeasure (T0.two.chart oo m) () tE).toReal ^ (1:ℝ) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Real.rpow_one, Skeleton.rowsMeasure, dif_pos h]
  have h2 := RootConditioning.measure_rootApplies (G := T0.two) h (two_sub _) (R := ()) p0
  change (T0.two.derivationMeasure _ h () {σ | ∃ ch, σ = Skeleton.Derivation.node p0 ch}).toReal = _
  rw [h2, ENNReal.toReal_ofReal (h.1 _ _)]
theorem em_0 {m : T0.two.ProdFun} (h : T0.two.chart oo m () p0 = 0) : T0.two.emLikelihood oo dO m = 0 := by
  by_cases hp : T0.two.IsProperLaw (T0.two.chart oo m)
  · rw [em_v hp, h]
  · change ∏ i : Fin 1, (T0.two.rowsMeasure (T0.two.chart oo m) () tE).toReal ^ (1:ℝ) = _
    rw [Skeleton.rowsMeasure, dif_neg hp]; simp
theorem em_s (η : T0.two.ProdFun) : T0.two.emLikelihood oo dO (T0.two.softmaxShare η) = T0.two.chart oo (T0.two.softmaxShare η) () p0 :=
  em_v (ChargedChartBijection.chart_mem T0.two_productive (charge_one T0.two) (Skeleton.isShareVector_softmaxShare η)).1
theorem gd2 {D : DecidableEq (Σ R : Unit, T0.two.Production R)} (R : Unit) (q : T0.two.Production R) :
    HasDerivAt (fun t : ℝ => Real.log (bif false then T0.two.cutEmLikelihood oo dO (T0.two.softmaxShare (0 + t • @Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩)) else T0.two.emLikelihood oo dO (T0.two.softmaxShare (0 + t • @Skeleton.prodBasis Unit _ T0.two D ⟨R, q⟩)))) (gg R q) 0 := by
  simp only [cond_false, em_s]; exact gder R q
def c1 : T0.two.Production () → ℝ := fun p => if p = p0 then 0 else 1
def m1 : T0.two.ProdFun := fun _ p => if p = p0 then 0 else 2
theorem m1_g : (T0.two.cutIf false).IsGatedClosedShare m1 := by
  refine ⟨fun R p => ?_, fun R => ?_, B1.flat_prod fun _ _ _ => rfl⟩
  · change 0 ≤ (if (show T0.two.Production () from p) = p0 then (0:ℝ) else 2); split_ifs <;> norm_num
  · change ∑ p : Fin 2, (if p = p0 then (0:ℝ) else 2) = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    rw [Fin.sum_univ_two, if_pos rfl, if_neg p01.symm, Fintype.card_fin]; norm_num
theorem em_lt : PricedGrammars.Skeleton.emLikelihoodAt false T0.two oo dO m1 < PricedGrammars.Skeleton.emLikelihoodAt false T0.two oo dO oo := by
  change T0.two.emLikelihood oo dO m1 < T0.two.emLikelihood oo dO oo
  have h : T0.two.chart oo m1 () p0 = 0 := by
    change (if p0 = p0 then (0:ℝ) else 2) * _ / _ = 0
    rw [if_pos rfl, zero_mul, zero_div]
  rw [em_0 h, em_v tQ_p]; exact tQ_0 p0
/-! ### noise -/
def xi : ℕ → ℕ → (ℕ → Bool) → Unit → ℝ := fun n _ ω _ => (√(n:ℝ))⁻¹ * A7.rad 0 ω
theorem xi_m (n t : ℕ) (R : Unit) : MemLp (fun ω => xi n t ω R) 2 A7.coins :=
  (MemLp.of_bound (A7.rad_m 0).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
    unfold A7.rad A7.sg; split_ifs <;> simp)).const_mul _
theorem xi_0 (n t : ℕ) (R : Unit) : ∫ ω, xi n t ω R ∂A7.coins = 0 := by
  unfold xi; rw [integral_const_mul, A7.rad_m1, mul_zero]
theorem xi_c (n t : ℕ) (R S : Unit) : ProbabilityTheory.covariance (fun ω => xi n t ω R) (fun ω => xi n t ω S) A7.coins = (1 : Matrix Unit Unit ℝ) R S / n := by
  unfold ProbabilityTheory.covariance
  simp only [xi_0, sub_zero]
  simp only [xi]
  rw [show (fun ω => (√(n:ℝ))⁻¹ * A7.rad 0 ω * ((√(n:ℝ))⁻¹ * A7.rad 0 ω)) = fun ω => ((√(n:ℝ))⁻¹ * (√(n:ℝ))⁻¹) * A7.rad 0 ω ^ 2 from funext fun ω => by ring,
    integral_const_mul, A7.rad_m2, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), show (1 : Matrix Unit Unit ℝ) R S = 1 from Matrix.one_apply_eq _]
  simp
/-! ### three rules: above, at and below the critical one -/
def gw : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = true then (if R = 0 then (if S = 1 then 1 else 0) else if R = 1 then (if S = 1 then 2 else if S = 2 then 1 else 0) else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem gw_r (i j : Fin 3) : Condensation.Refs gw i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  change (∃ p : Bool, (if p = true then (if i = 0 then (if j = 1 then 1 else 0) else if i = 1 then (if j = 1 then 2 else if j = 2 then 1 else 0) else 0) else 0 : ℕ) ≠ 0) ↔ _
  revert i j; decide
theorem g01 : Condensation.Refs gw 0 1 := (gw_r _ _).2 (by decide)
theorem g11 : Condensation.Refs gw 1 1 := (gw_r _ _).2 (by decide)
theorem g12 : Condensation.Refs gw 1 2 := (gw_r _ _).2 (by decide)
theorem gw_le {i j : Fin 3} (h : Relation.ReflTransGen (Condensation.Refs gw) i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans ((by decide : ∀ i j : Fin 3, ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) → i ≤ j) _ _ ((gw_r _ _).1 h))
theorem gw_g {i j : Fin 3} (h : gw.Reach i j) : Relation.ReflTransGen (Condensation.Refs gw) i j := by
  induction h with
  | refl => exact .refl
  | step _ q _ hm ih => exact ih.tail ⟨q, hm⟩
theorem gw_g' {i j : Fin 3} (h : Relation.ReflTransGen (Condensation.Refs gw) i j) : gw.Reach i j := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .step ih h.choose trivial h.choose_spec
theorem gw_c (R : Fin 3) : Condensation.component gw R = {R} := by
  ext S
  rw [Condensation.mem_component_iff_reach_and_reach, Finset.mem_singleton]
  exact ⟨fun h => le_antisymm (gw_le (gw_g h.2)) (gw_le (gw_g h.1)), fun h => by subst h; exact ⟨.refl, .refl⟩⟩
theorem gw_p : gw.Productive := A7.prodT gw (fun _ => false) fun _ _ => rfl
theorem gw_a : gw.IsAdmissibleGrammar 0 oo := ⟨fun R => by
  fin_cases R
  · exact .refl
  · exact gw_g' (.single g01)
  · exact gw_g' (.tail (.single g01) g12), gw_p, fun _ _ _ => one_pos⟩
theorem gw_cyc : ({1} : Finset (Fin 3)) ∈ cycComponents gw :=
  (mem_cycComponents _ _).2 ⟨1, fun h => h.2 g11, gw_c 1⟩
theorem gw_u (C : Finset (Fin 3)) (h : C ∈ cycComponents gw) : C = {1} := by
  obtain ⟨R, h1, rfl⟩ := (mem_cycComponents _ _).1 h
  rw [gw_c]
  by_contra hR
  refine h1 ⟨gw_c R, fun h2 => hR ?_⟩
  rcases (gw_r _ _).1 h2 with h3 | h3 | h3
  · exact absurd (h3.1.symm.trans h3.2) (by decide)
  · rw [h3.1]
  · exact absurd (h3.1.symm.trans h3.2) (by decide)
theorem gw_0 (Q : gw.ProdFun) {R : Fin 3} (h : ¬ Condensation.Refs gw R R) : (gw.meanMatrix Q).componentRadius (Condensation.component gw R) = 0 := by
  rw [gw_c]
  change ((gw.meanMatrix Q).blockOn (({R} : Finset (Fin 3)) : Set (Fin 3))).realRadius = 0
  rw [show (gw.meanMatrix Q).blockOn (({R} : Finset (Fin 3)) : Set (Fin 3)) = 0 from by
    ext i j
    simp only [Matrix.blockOn, Matrix.of_apply, Finset.coe_singleton, Set.mem_singleton_iff, Matrix.zero_apply]
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      rw [Skeleton.meanMatrix_apply]
      exact Finset.sum_eq_zero fun p _ => by rw [show gw.mult j p j = 0 from not_not.1 fun hn => h ⟨p, hn⟩]; simp
    · rfl]
  rw [Matrix.realRadius, show ((0 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) = 0 from by ext; simp, spectrum.spectralRadius_zero]; simp
theorem gw_cr {Q : gw.ProdFun} (hQ : gw.IsPositiveLaw Q) (h : (gw.meanMatrix Q).realRadius = 1) : PricedGrammars.Skeleton.IsCriticalComponent gw Q {1} := by
  obtain ⟨R, hR⟩ := ChapterI.exists_componentRadius_eq_realRadius (G := gw) (Q := Q) fun R p => (hQ R p).le
  refine ⟨gw_cyc, ?_⟩
  by_cases h1 : R = 1
  · subst h1; rw [gw_c] at hR; exact hR.trans h
  · have h2 : ¬ Condensation.Refs gw R R := fun h2 => by
      rcases (gw_r _ _).1 h2 with h3 | h3 | h3
      · exact absurd (h3.1.symm.trans h3.2) (by decide)
      · exact h1 h3.1
      · exact absurd (h3.1.symm.trans h3.2) (by decide)
    rw [gw_0 Q h2, h] at hR; exact absurd hR zero_ne_one
theorem r01 : PricedGrammars.Skeleton.ReachesRule gw 0 1 := .single g01
theorem r02 : PricedGrammars.Skeleton.ReachesRule gw 0 2 := .tail (.single g01) g12
theorem r21 : ¬ PricedGrammars.Skeleton.ReachesComponent gw 2 {1} := fun ⟨T, hT, h⟩ => by
  rw [Finset.mem_singleton] at hT; subst hT
  exact absurd (gw_le h) (by decide)
theorem c01 : PricedGrammars.Skeleton.ReachesComponent gw 0 {1} := ⟨1, Finset.mem_singleton_self _, r01⟩
theorem c11 : PricedGrammars.Skeleton.ReachesComponent gw 1 {1} := ⟨1, Finset.mem_singleton_self _, .refl⟩
theorem gw_m {Q : gw.ProdFun} (hQ : gw.IsPositiveLaw Q) (h : (gw.meanMatrix Q).realRadius = 1) {R : Fin 3} (hR : PricedGrammars.Skeleton.ReachesComponent gw R {1}) :
    PricedGrammars.Skeleton.IsUniqueMaximalCritical (gw.cutIf false) Q R {1} :=
  ⟨⟨gw_cr hQ h, hR, fun C' h1 _ hn => absurd (gw_u C' h1.1) hn⟩, fun C' h1 => gw_u C' h1.1.1⟩
abbrev wP : gw.ProdFun := gw.chart oo oo
theorem wP_h : gw.IsProperLaw wP ∧ gw.IsPositiveLaw wP ∧ gw.IsSubcriticalLaw wP := ChargedChartBijection.chart_mem gw_p (charge_one gw) oo_s
theorem wW (R : Fin 3) (h : gw.Reach R 1) (h0 : R ≠ 1 → Condensation.Refs gw R 1) : gw.sizeWall wP R < ⊤ :=
  (Skeleton.sizeWall_ne_top_of_infinite wP_h.2.1 (DerivationCount.infinite_derivation_of_cyclic ((absorbing_iff_productive _).2 gw_p)
    ⟨1, by by_cases hR : R = 1
           · subst hR; exact Relation.TransGen.single g11
           · exact Relation.TransGen.single (h0 hR), Relation.TransGen.single g11⟩)).lt_top
theorem wW0 : gw.sizeWall wP 0 < ⊤ := wW 0 (gw_g' r01) fun _ => g01
theorem wW1 : gw.sizeWall wP 1 < ⊤ := wW 1 .refl fun h => absurd rfl h
theorem wB : Condensation.IsBranchingComponent gw 1 := by
  refine ⟨1, by rw [gw_c]; exact Finset.mem_singleton_self _, true, ?_⟩
  unfold Condensation.stayMult
  rw [gw_c, Finset.sum_singleton]; change 2 ≤ 2; exact le_rfl
theorem wT1 : BranchingGap.sizeTransform gw wP (gw.sizeWall wP 1).toReal 1 ≠ ⊤ :=
  BranchingGap.sizeTransform_ne_top_of_forall_lt gw_p wP_h.2.1 wB (Skeleton.toReal_sizeWall_pos wP_h.1.1 wW1)
    fun y hy hyx => Skeleton.sizeTransform_ne_top_of_lt_sizeWall ((ENNReal.ofReal_lt_iff_lt_toReal hy.le wW1.ne).2 hyx)
abbrev w0 := (gw.sizeWall wP 0).toReal
theorem w0_p : 0 < w0 := Skeleton.toReal_sizeWall_pos wP_h.1.1 wW0
theorem w01 : w0 ≤ (gw.sizeWall wP 1).toReal := by
  refine le_of_forall_lt fun y hy => ?_
  rcases le_or_gt y 0 with h | h
  · exact h.trans_lt (Skeleton.toReal_sizeWall_pos wP_h.1.1 wW1)
  obtain ⟨z, hz, hz'⟩ := exists_between hy
  have h1 := Skeleton.sizeTransform_ne_top_of_lt_sizeWall ((ENNReal.ofReal_lt_iff_lt_toReal (h.trans hz).le wW0.ne).2 hz')
  obtain ⟨c, hc, hc'⟩ := BranchingGap.exists_mul_sizeTransform_le_of_reach gw_p wP_h.2.1 (h.trans hz) (gw_g' r01)
  have h2 : BranchingGap.sizeTransform gw wP z 1 ≠ ⊤ := fun ht => h1 (top_le_iff.1 (by
    have := hc' z le_rfl
    rwa [ht, ENNReal.mul_top hc] at this))
  have h3 := Skeleton.ofReal_le_sizeWall (h.trans hz) h2
  exact hz.trans_le ((ENNReal.ofReal_le_iff_le_toReal wW1.ne).1 h3)
theorem wT01 : BranchingGap.sizeTransform gw wP w0 1 ≠ ⊤ := ne_top_of_le_ne_top wT1 (BranchingGap.sizeTransform_mono _ _ w01 1)
theorem wT02 : BranchingGap.sizeTransform gw wP w0 2 ≠ ⊤ := fun ht => by
  obtain ⟨c, hc, hc'⟩ := BranchingGap.exists_mul_sizeTransform_le_of_reach gw_p wP_h.2.1 w0_p (gw_g' (.single g12))
  have := hc' w0 le_rfl
  rw [ht, ENNReal.mul_top hc] at this
  exact wT01 (top_le_iff.1 this)
theorem wT00 : BranchingGap.sizeTransform gw wP w0 0 ≠ ⊤ := fun ht => by
  have h := Skeleton.isLinearComponent_of_sizeTransform_eq_top gw_p gw_a.preconditioned wP_h wW0 ht (fun T hT => by
    fin_cases T
    · exact absurd (by rw [gw_c]; exact Finset.mem_singleton_self _) hT.2
    · exact wT01
    · exact wT02)
  refine h.1 ⟨gw_c 0, fun h2 => ?_⟩
  rcases (gw_r _ _).1 h2 with h3 | h3 | h3
  · exact absurd h3.2 (by decide)
  · exact absurd h3.1 (by decide)
  · exact absurd h3.1 (by decide)
abbrev wC := Skeleton.sizeTiltRows_sizeWall_critical_of_ne_top gw_p gw_a.preconditioned wP_h wW0 wT00
abbrev wQ := gw.sizeTiltRows wP w0
theorem wM {R : Fin 3} (hR : PricedGrammars.Skeleton.ReachesComponent gw R {1}) : PricedGrammars.Skeleton.IsUniqueMaximalCritical (gw.cutIf false) wQ R {1} := gw_m wC.2.1 wC.2.2.1 hR
theorem wL (T : Fin 3) (hT : PricedGrammars.Skeleton.ReachesRule (gw.cutIf false) 2 T) : (((gw.cutIf false).meanMatrix wQ).componentRadius (Condensation.component (gw.cutIf false) T)) < 1 := by
  have h2 : T = 2 := le_antisymm (Fin.le_last T) (gw_le hT)
  subst h2
  refine lt_of_eq_of_lt (gw_0 wQ fun h => ?_) one_pos
  rcases (gw_r _ _).1 h with h3 | h3 | h3
  · exact absurd h3.1 (by decide)
  · exact absurd h3.1 (by decide)
  · exact absurd h3.1 (by decide)
theorem wN (C : Finset (Fin 3)) (h : PricedGrammars.Skeleton.IsCriticalComponent (gw.cutIf false) wQ C) : ¬ PricedGrammars.Skeleton.ReachesComponent (gw.cutIf false) 2 C := by
  rw [gw_u C h.1]; exact r21
theorem w_dir : ∃ y : Fin 3 → ℝ, PricedGrammars.Skeleton.IsWallDirection (gw.cutIf false) wQ {1} 0 y := (ChapterVI.cutIf_wallDirection_limits gw 0 oo gw_a false wQ wC.1 wC.2.1 wC.2.2.1 0 {1} (wM c01)).1
/-! ### the branching rule at its wall -/
theorem sub_h : bh.IsProperLaw subRows ∧ bh.IsPositiveLaw subRows ∧ bh.IsSubcriticalLaw subRows := ⟨subRows_proper, subRows_positive, subRows_subcritical⟩
abbrev sC := Skeleton.sizeTiltRows_sizeWall_critical_of_ne_top branchOrHalt_productive (boom_preconditioned ()) sub_h sub_wall sub_fin
abbrev sQ := bh.sizeTiltRows subRows (bh.sizeWall subRows ()).toReal
theorem bhC {Q : bh.ProdFun} (h : (bh.meanMatrix Q).realRadius = 1) : PricedGrammars.Skeleton.IsCriticalComponent bh Q Finset.univ := by
  refine ⟨boom_mem_cyc, ?_⟩
  change ((bh.meanMatrix Q).blockOn ((Finset.univ : Finset Unit) : Set Unit)).realRadius = 1
  rw [show (bh.meanMatrix Q).blockOn ((Finset.univ : Finset Unit) : Set Unit) = bh.meanMatrix Q from by
    ext i j; simp [Matrix.blockOn]]
  exact h
theorem sH : ∃ C, bh.IsCriticalComponent sQ C ∧ ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs bh) () T := ⟨Finset.univ, bhC sC.2.2.1, (), Finset.mem_univ _, .refl⟩
theorem sG (Q : bh.ProdFun) (C C' : Finset Unit) (h : bh.IsCriticalComponent Q C) (h' : bh.IsCriticalComponent Q C') (hn : C ≠ C') {A : Prop} : A :=
  absurd ((bh_univ C h.1).trans (bh_univ C' h'.1).symm) hn
theorem cl {l : Filter ℝ} [l.NeBot] {f : ℝ → bh.ProdFun} (h : ∀ᶠ x in l, f x ∈ Set.Icc (0 : bh.ProdFun) (fun _ _ => 2)) : ∃ Q, MapClusterPt Q l f := by
  haveI : ∀ R, CompactIccSpace (bh.Production R → ℝ) := fun _ => inferInstance
  obtain ⟨Q, -, hQ⟩ := (isCompact_Icc (a := (0 : bh.ProdFun)) (b := fun _ _ => 2)).exists_mapClusterPt (Filter.tendsto_principal.2 h)
  exact ⟨Q, hQ⟩
theorem s_safe {x : ℝ} (h0 : 0 < x) (h1 : x < (bh.sizeWall subRows ()).toReal) : bh.IsProperLaw (bh.sizeTiltRows subRows x) ∧ bh.IsPositiveLaw (bh.sizeTiltRows subRows x) ∧ bh.IsSubcriticalLaw (bh.sizeTiltRows subRows x) := by
  rw [sC.2.2.2 x ⟨h0, h1⟩]
  exact sizeTiltRows_safe_of_realRadius_le_one branchOrHalt_productive sC.1 sC.2.1 sC.2.2.1.le (div_pos h0 (h0.trans h1)) ((div_lt_one (h0.trans h1)).2 h1)
theorem s_ev : ∀ᶠ x in 𝓝[<] (bh.sizeWall subRows ()).toReal, 0 < x ∧ x < (bh.sizeWall subRows ()).toReal := Ioo_mem_nhdsLT sub_wall_pos
theorem le_n {q : bh.ProdFun} {c : ℝ} (h0 : ∀ R p, 0 ≤ q R p) (hs : ∀ R, ∑ p, q R p = c) (hc : c ≤ 2) : q ∈ Set.Icc (0 : bh.ProdFun) (fun _ _ => 2) :=
  ⟨fun R p => h0 R p, fun R p => ((Finset.single_le_sum (fun q _ => h0 R q) (Finset.mem_univ p)).trans (hs R).le).trans hc⟩
theorem s_c1 : ∃ mbar, MapClusterPt mbar (𝓝[<] (bh.sizeWall subRows ()).toReal) fun x => (bh.cutIf false).chartInv oo (bh.sizeTiltRows subRows x) :=
  cl (s_ev.mono fun x hx => by
    have h := s_safe hx.1 hx.2
    have h2 := ChargedChartBijection.isShareVector_chartInv (G := bh) (charge_one bh) h.1 h.2.1 h.2.2
    exact le_n (c := 2) (fun R p => (h2.1 R p).le) (fun R => (h2.2 R).trans (by simp [Skeleton.n])) le_rfl)
theorem s_c2 : ∃ Q, MapClusterPt Q (𝓝[<] (bh.sizeWall subRows ()).toReal) fun x => bh.sizeTiltRows subRows x :=
  cl (s_ev.mono fun x hx => by
    have h := s_safe hx.1 hx.2
    exact le_n (c := 1) h.1.1 h.1.2 one_le_two)
def ms1 := s_c1.choose
def ms2 := s_c2.choose
/-! ### the self loop at its wall -/
abbrev lh : rs.ProdFun := law (1/2)
theorem lh_h : rs.IsProperLaw lh ∧ rs.IsPositiveLaw lh ∧ rs.IsSubcriticalLaw lh :=
  ⟨StayExitInference.law_isProperLaw (by norm_num) (by norm_num), StayExitInference.law_isPositiveLaw (by norm_num) (by norm_num), StayExitInference.law_isSubcriticalLaw (by norm_num) (by norm_num)⟩
theorem lT : BranchingGap.sizeTransform rs lh 2 () = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set x : ℝ := 2 - 2 / ((r:ℝ) + 2) with hx
  have hr : (0:ℝ) ≤ r := r.2
  have h1 : 1 ≤ x := by
    have : 2 / ((r:ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h2 : 0 < 2 / ((r:ℝ) + 2) := by positivity
  have h3 : x * (1/2) < 1 := by linarith
  refine le_trans ?_ (BranchingGap.sizeTransform_mono rs lh (show x ≤ 2 by linarith) ())
  rw [SelfLoopTiltOrderWitness.sizeTransform_law (by norm_num) (by norm_num) (by linarith) h3, ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (by
    refine div_nonneg ?_ ?_ <;> linarith)]
  rw [ENNReal.coe_toReal, le_div_iff₀ (by linarith), hx]
  have : ((r:ℝ) + 2) ≠ 0 := by positivity
  field_simp; nlinarith
theorem lW : rs.sizeWall lh () = 2 := by
  refine le_antisymm (not_lt.1 fun h => ?_) (le_of_forall_lt fun c hc => ?_)
  · exact Skeleton.sizeTransform_ne_top_of_lt_sizeWall (x := 2) (by simpa using h) lT
  · have hc' : c ≠ ⊤ := (hc.trans ENNReal.ofNat_lt_top).ne
    have h2 : c.toReal < 2 := (ENNReal.toReal_lt_toReal hc' ENNReal.ofNat_ne_top).2 hc
    have h3 : (c.toReal + 2)/2 * (1/2) < 1 := by linarith
    have h0 := ENNReal.toReal_nonneg (a := c)
    have h4 := Skeleton.ofReal_le_sizeWall (G := rs) (Q := lh) (s := ()) (x := (c.toReal + 2)/2) (by linarith) (by
      rw [SelfLoopTiltOrderWitness.sizeTransform_law (by norm_num) (by norm_num) (by linarith) h3]; exact ENNReal.ofReal_ne_top)
    refine lt_of_lt_of_le ?_ h4
    exact (ENNReal.ofReal_toReal hc').symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
theorem lWt : rs.sizeWall lh () < ⊤ := by rw [lW]; exact ENNReal.ofNat_lt_top
theorem lR : BranchingGap.sizeTransform rs lh (rs.sizeWall lh ()).toReal () = ⊤ := by rw [lW]; exact lT
theorem lm (R : Unit) : R ∈ Condensation.component rs () := (Condensation.mem_component_iff_reach_and_reach _).2 ⟨.refl, .refl⟩
theorem lB (T : Unit) (h : Condensation.StrictlyBelow rs T ()) {A : Prop} : A := absurd (lm T) h.2
theorem lS (R : Unit) : Condensation.IsStay rs R true := ⟨R, lm R, by change (1:ℕ) ≠ 0; decide⟩
/-! ### the remaining values -/
theorem k3 {A B C D : Prop} (h : A ∧ B ∧ C ∧ D) : C := h.2.2.1
theorem ct (R : Unit) (p : halt.Production R) : ∫⁻ τ, (Skeleton.Derivation.useCount ⟨R, p⟩ τ : ℝ≥0∞) ∂halt.shareLaw false oo oo () = ENNReal.ofReal (oo R p) := by
  haveI := slp B1.ha (oo_s (G := halt))
  rw [lintegral_congr fun τ => by rw [h_u]]; simp [oo]
def cN : cg.ProdFun := A7.crC.count
theorem cN_e (R : Fin 2) (p : cg.Production R) : cN R p = if R = 0 ∧ (show Bool from p) = false then 1 else 0 := by unfold cN; rw [A7.crC_count]
theorem cg_in (N : cg.ProdFun) (R : Fin 2) : cg.countInflow N R = if R = 1 then N 0 true + N 1 true else 0 := by
  change ∑ T : Fin 2, ∑ p : Bool, N T p * ((if p = true ∧ R = 1 then 1 else 0 : ℕ) : ℝ) = _
  rw [Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
  by_cases h : R = 1 <;> simp [h]
theorem cg_ms (N : cg.ProdFun) (R : Fin 2) : cg.ruleMass N R = N R true + N R false := by
  change ∑ p : Bool, N R p = _; exact Fintype.sum_bool _
theorem cNv : cN 0 (true : Bool) = 0 ∧ cN 0 (false : Bool) = 1 ∧ cN 1 (true : Bool) = 0 ∧ cN 1 (false : Bool) = 0 :=
  ⟨(cN_e 0 (true : Bool)).trans (if_neg (by decide)), (cN_e 0 (false : Bool)).trans (if_pos (by decide)), (cN_e 1 (true : Bool)).trans (if_neg (by decide)), (cN_e 1 (false : Bool)).trans (if_neg (by decide))⟩
theorem cN_f : cg.ConservesFlow cN (Pi.single 0 1) := by
  refine ⟨fun R p => by rw [cN_e]; split_ifs <;> norm_num, fun R => ?_, fun R => ?_⟩
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · rw [cg_in, cg_ms]
    obtain ⟨h1, h2, h3, h4⟩ := cNv
    fin_cases R
    · change cN 0 (true : Bool) + cN 0 (false : Bool) = (Pi.single 0 1 : Fin 2 → ℝ) 0 + 0
      rw [h1, h2, Pi.single_eq_same]; norm_num
    · change cN 1 (true : Bool) + cN 1 (false : Bool) = (Pi.single 0 1 : Fin 2 → ℝ) 1 + (cN 0 (true : Bool) + cN 1 (true : Bool))
      rw [h1, h3, h4, Pi.single_eq_of_ne (by decide)]; norm_num
theorem cN_1 : cg.ruleMass cN 1 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := cNv
  rw [cg_ms]
  change cN 1 (true : Bool) + cN 1 (false : Bool) = 0
  rw [h3, h4, add_zero]
theorem cN_a : cg.IsAnchored cN (Pi.single 0 1) := fun R h => by
  fin_cases R
  · exact ⟨0, by simp, .refl⟩
  · exact absurd h (by change ¬ 0 < cg.ruleMass cN 1; rw [cN_1]; exact lt_irrefl _)
def cL : cg.ProdFun := fun R p => if (R = 0 ∧ (show Bool from p) = false) ∨ (R = 1 ∧ (show Bool from p) = true) then 1 else 0
theorem cL_f : cg.ConservesFlow cL (Pi.single 0 1) := by
  refine ⟨fun R p => by unfold cL; split_ifs <;> norm_num, fun R => ?_, fun R => ?_⟩
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · rw [cg_in, cg_ms]
    fin_cases R <;> simp [cL]
theorem cL_a : ¬ cg.IsAnchored cL (Pi.single 0 1) := fun h => by
  obtain ⟨T, hT, hr⟩ := h 1 (by rw [cg_ms]; simp [cL])
  have h0 : T = 0 := by
    by_contra hn; rw [Pi.single_eq_of_ne hn] at hT; exact lt_irrefl _ hT
  subst h0
  have : ∀ S, CountFlow.UsedReaches cg (fun T q => 0 < cL T q) 0 S → S = 0 := fun S hS => by
    induction hS with
    | refl => rfl
    | step _ q hq hm ih =>
      subst ih
      exfalso
      cases q with
      | false => exact hm rfl
      | true => simp [cL] at hq
  exact absurd (this 1 hr) (by decide)
theorem h_full' {D : DecidableEq (Σ R : Unit, halt.Production R)} (η : halt.ProdFun) : @Skeleton.IsQuotientFullRank Unit _ halt D oo η := by
  convert h_full η
theorem h_kind (Γ : Unit → ℝ) (R : Unit) (_ : halt.Reach () R) (h : 2 ≤ halt.n R) {A : Prop} : A := absurd h (by simp [Skeleton.n])
theorem gf0 {V : Type*} [Fintype V] {G : Skeleton V} : G.IsGaugeFixed 0 := fun R => Finset.sum_eq_zero fun _ _ => rfl
theorem xi0 {a b : ℝ} (hb : 0 ≤ b) : a * ‖WithLp.toLp 2 (Sigma.uncurry (0 : T0.two.ProdFun))‖ ≤ b := by
  have h : ‖WithLp.toLp 2 (Sigma.uncurry (0 : T0.two.ProdFun))‖ = 0 := norm_zero
  rw [h, mul_zero]; exact hb
theorem dd : (fun (R : Unit) (p : halt.Production R) => halt.drawnChart false oo oo R p * Real.exp (-∑ i : Fin 0, (i.elim0 : ℝ) * (i.elim0 : halt.ProdFun) R p)) = haltRows := by
  refine Eq.trans ?_ (fq (Q := halt.drawnChart false oo oo) (ChargedChartBijection.chart_mem B1.ha.productive (charge_one halt) (oo_s (G := halt))).1)
  funext R p; simp
theorem ddr (R : Unit) : NamedLaw.treeTotal (G := halt) haltRows R ≠ ⊤ := by
  rw [NaturalDomain.treeTotal_eq_one_of_spectralRadius_le_one B1.ha.productive haltRows_proper haltRows_positive (h_rad _ _) R]; exact ENNReal.one_ne_top
theorem ddn : halt.drawnChart false oo oo = halt.namedRows haltRows := by
  rw [NaturalDomain.namedRows_eq_self_of_spectralRadius_le_one B1.ha.productive haltRows_proper haltRows_positive (h_rad _ _)]
  exact fq (ChargedChartBijection.chart_mem B1.ha.productive (charge_one halt) (oo_s (G := halt))).1
theorem ed : bh.extinctionDualRows critRows = critRows := by
  funext R p; simp only [Skeleton.extinctionDualRows, critRows_extinction, one_pow, Finset.prod_const_one, mul_one, div_one]
theorem edc : ∃ C, PricedGrammars.Skeleton.IsCriticalComponent bh (bh.extinctionDualRows critRows) C := ⟨Finset.univ, by rw [ed]; exact bh_crit⟩
theorem perr : bh.IsRightPerronVectorOn critRows Finset.univ fun _ => 1 := ⟨fun _ _ => one_pos, fun R _ => by
  rw [bh_cR]
  simp only [mul_one, Finset.univ_unique, Finset.sum_singleton]
  rw [Skeleton.meanMatrix_apply]
  simp only [cr_h]
  change ∑ p : Fin 2, (1/2:ℝ) * ((if p = 0 then 2 else 0 : ℕ) : ℝ) = 1
  rw [Fin.sum_univ_two]; norm_num⟩
theorem bh_loop : Condensation.Refs bh () () := ⟨(0 : Fin 2), by change (2:ℕ) ≠ 0; decide⟩
theorem hNl (R : Unit) (p : halt.Production R) : Tendsto (fun _ : ℕ => (LawVisitation.uses (halt.drawnChart false oo oo) () p).toReal / (1:ℝ)) atTop (𝓝 (LawVisitation.uses (halt.drawnChart false oo oo) () p).toReal) := by
  rw [div_one]; exact tendsto_const_nhds
theorem lpv : ChapterVI.lpValue halt () (k := 0) (fun i => i.elim0) (fun i => i.elim0) 0 < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun N _ => ?_) (EReal.coe_lt_top 0)
  simp [ChapterVI.linValue]
theorem inf_bh : Infinite (bh.Derivation ()) := DerivationCount.infinite_derivation_of_cyclic ((absorbing_iff_productive _).2 branchOrHalt_productive)
    ⟨(), .single (bh_loop), .single (bh_loop)⟩
theorem tw_c : bh.tiltWall critRows ≠ ⊤ := ne_top_of_le_ne_top (Skeleton.sizeWall_ne_top_of_infinite critRows_positive inf_bh) (iInf_le _ ())
theorem tw_c' : bh.tiltWall critRows = ENNReal.ofReal (bh.tiltWall critRows).toReal := (ENNReal.ofReal_toReal tw_c).symm
theorem tw_h : halt.tiltWall haltRows = ⊤ := iInf_eq_top.2 fun R => Skeleton.sizeWall_eq_top_of_finite (Set.finite_univ_iff.1 (hfin Set.univ))
theorem st_c (R : Unit) : BranchingGap.sizeTransform bh critRows 1 R = 1 := by
  rw [← NamedLaw.treeTotal_eq_sizeTransform critRows critRows_proper.1, NaturalDomain.treeTotal_eq_one_of_spectralRadius_le_one branchOrHalt_productive critRows_proper critRows_positive critRows_cplx_le]
theorem st_h (R : Unit) : BranchingGap.sizeTransform halt haltRows 1 R = 1 := by
  rw [← NamedLaw.treeTotal_eq_sizeTransform haltRows haltRows_proper.1, NaturalDomain.treeTotal_eq_one_of_spectralRadius_le_one B1.ha.productive haltRows_proper haltRows_positive (h_rad _ _)]
theorem ms_c : (bh.maskSub critRows_proper.support).Productive :=
  A7.prodT _ (fun R => ⟨(1 : Fin 2), Finset.mem_filter.2 ⟨Finset.mem_univ _, critRows_positive R _⟩⟩) fun _ _ => rfl
theorem ms_h : (halt.maskSub haltRows_proper.support).Productive := B1.flat_prod fun _ _ _ => rfl
theorem tf_p : T0.two.IsProperLaw tf := ⟨fun R p => by unfold tf; split_ifs <;> norm_num, fun R => by
  change ∑ p : Fin 2, (if p = 0 then (1:ℝ) else 0) = 1; rw [Fin.sum_univ_two]; norm_num⟩
theorem tf_n (R : Unit) : (p1 : T0.two.Production R) ∉ (tf_p.support R : Finset (T0.two.Production R)) := fun h =>
  absurd (Finset.mem_filter.1 h).2 (by change ¬ 0 < (if (1 : Fin 2) = 0 then (1:ℝ) else 0); norm_num)
/-! three stops, box a third plus or minus a sixth -/
def tr3 : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def P3 : tr3.ProdFun := fun _ _ => 1/3
def H3 : Unit → ℝ := fun _ => 1/6
theorem P3_r (R : Unit) : ProbabilityTheory.ConfidenceBox.IsRow (P3 R) := ⟨fun p => by norm_num [P3], by change ∑ _p : Fin 3, (1/3:ℝ) = 1; simp⟩
theorem H3_0 (R : Unit) : 0 ≤ H3 R := by norm_num [H3]
abbrev e3 : Fin (2+1) ≃ tr3.Production () := Equiv.refl (Fin 3)
theorem pc3 (x : Unit → ℝ) (p : tr3.Production ()) : (tr3.cutIf false).prodChargeFun oo x () p = 1 := by
  change (oo : tr3.ProdFun) () p + ∑ S : Unit, ((0:ℕ):ℝ) * x S = 1; simp [oo]
theorem P3_b : P3 () ∈ ProbabilityTheory.ConfidenceBox.box (P3 ()) (H3 ()) := ⟨P3_r (), fun p => by rw [sub_self, abs_zero]; exact H3_0 ()⟩
theorem hi3 (p : tr3.Production ()) : ProbabilityTheory.ConfidenceBox.boxHi (P3 ()) (H3 ()) p = 1/2 := by norm_num [ProbabilityTheory.ConfidenceBox.boxHi, P3, H3]
theorem lo3 (p : tr3.Production ()) : ProbabilityTheory.ConfidenceBox.boxLo (P3 ()) (H3 ()) p = 1/6 := by norm_num [ProbabilityTheory.ConfidenceBox.boxLo, P3, H3]
theorem q3 {q : tr3.Production () → ℝ} (h : q ∈ ProbabilityTheory.ConfidenceBox.box (P3 ()) (H3 ())) :
    q (0 : Fin 3) + q (1 : Fin 3) + q (2 : Fin 3) = 1 ∧ ∀ p, 1/6 ≤ q p ∧ q p ≤ 1/2 := by
  refine ⟨?_, fun p => ?_⟩
  · have := h.1.2; exact (Fin.sum_univ_three (M := ℝ) q).symm.trans this
  · have := abs_le.1 (h.2 p)
    rw [show P3 () p = 1/3 from rfl, show H3 () = 1/6 from rfl] at this
    constructor <;> linarith [this.1, this.2]
theorem jm {a b : ℝ} (hab : (a = 1/2 ∧ b = 1/6) ∨ (a = 1/6 ∧ b = 1/2)) {j : Fin 3} {q : tr3.Production () → ℝ} (h : q ∈ ProbabilityTheory.ConfidenceBox.box (P3 ()) (H3 ()))
    (h1 : ∀ i : Fin 3, i < j → q i = a) (h2 : ∀ i : Fin 3, j < i → q i = b) : j = 1 := by
  obtain ⟨hs, hb⟩ := q3 h
  have b0 := hb (0 : Fin 3); have b1 := hb (1 : Fin 3); have b2 := hb (2 : Fin 3)
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · have e1 := h2 1 (by decide); have e2 := h2 2 (by decide)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [b0.1, b0.2]
  · rfl
  · have e1 := h1 0 (by decide); have e2 := h1 1 (by decide)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [b2.1, b2.2]
open ProbabilityTheory.ConfidenceBox in
theorem jd {j : Fin (2+1)} {q : tr3.Production () → ℝ} {X : Prop} (h : q ∈ box (P3 ()) (H3 ()) ∧ (∀ i, i < j → q (e3 i) = boxHi (P3 ()) (H3 ()) (e3 i)) ∧ (∀ i, j < i → q (e3 i) = boxLo (P3 ()) (H3 ()) (e3 i)) ∧ X) : j = 1 :=
  jm (.inl ⟨rfl, rfl⟩) h.1 (fun i hi => (h.2.1 i hi).trans (hi3 _)) fun i hi => (h.2.2.1 i hi).trans (lo3 _)
open ProbabilityTheory.ConfidenceBox in
theorem ju {j : Fin (2+1)} {q : tr3.Production () → ℝ} {X : Prop} (h : q ∈ box (P3 ()) (H3 ()) ∧ (∀ i, i < j → q (e3 i) = boxLo (P3 ()) (H3 ()) (e3 i)) ∧ (∀ i, j < i → q (e3 i) = boxHi (P3 ()) (H3 ()) (e3 i)) ∧ X) : j = 1 :=
  jm (.inr ⟨rfl, rfl⟩) h.1 (fun i hi => (h.2.1 i hi).trans (lo3 _)) fun i hi => (h.2.2.1 i hi).trans (hi3 _)
theorem l0 {j : Fin (2+1)} (h : j = 1) : (0 : Fin (2+1)) < j := by rw [h]; decide
theorem l2 {j : Fin (2+1)} (h : j = 1) : j < (2 : Fin (2+1)) := by rw [h]; decide
theorem supb : bh.RowsInBox superRows (fun _ => 0) superRows := fun R => ⟨⟨superRows_proper.1 R, superRows_proper.2 R⟩, fun p => by simp⟩
theorem supr' : 1 < spectralRadius ℂ ((bh.meanMatrix superRows).map Complex.ofReal) := by
  by_contra h
  exact absurd superRows_one_lt (not_lt.2 (by
    change (spectralRadius ℂ ((bh.meanMatrix superRows).map Complex.ofReal)).toReal ≤ 1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (not_lt.1 h)))
theorem h_rr : (halt.meanMatrix haltRows).realRadius ≤ 1 := by
  simpa [Matrix.realRadius] using ENNReal.toReal_mono ENNReal.one_ne_top (h_rad haltRows 1)

end
end HY.Store.B8
