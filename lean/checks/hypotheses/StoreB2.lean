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
/- StoreB2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.B2
noncomputable section
open PricedGrammars.Book
abbrev o {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
abbrev t0 := B1.t0
theorem sv {a b c d : Prop} (h : a ∧ b ∧ c ∧ d) : b := h.2.1
theorem ch {a b c d : Prop} (h : a ∧ b ∧ c ∧ d) : c := h.2.2.1
theorem pm1 {α : Type*} {X Y : α} {P Q : α → α → Prop} (H : ∀ Pd M, Pd = X → M = Y → P Pd M ∧ Q Pd M) : P X Y := (H X Y rfl rfl).1
theorem pm2 {α : Type*} {X Y : α} {P Q R : α → α → Prop} (H : ∀ Pd M, Pd = X → M = Y → P Pd M ∧ Q Pd M ∧ R Pd M) : Q X Y := (H X Y rfl rfl).2.1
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
theorem rep_p : (ReplicatingDuplication.replicateGraph halt (fun _ => Unit)).Productive := B1.flat_prod fun _ _ _ => rfl
instance (X : Unit) (p : halt.Production X) : IsEmpty (halt.ChildRef p) := ⟨fun x => x.2.elim0⟩
def sy : halt.Synchronization halt := ⟨fun p₁ p₂ => some (Equiv.equivOfIsEmpty _ _)⟩
theorem sy_r : ¬ sy.IsProductRefused () () := by
  rw [Synchronization.not_isProductRefused_iff]
  exact .step ((), ()) (by simp [Synchronization.pairedKept, sy]; exact Finset.mem_univ _) fun T hT => absurd rfl hT
def syD : (sy.product () () sy_r).Derivation (sy.productStart () () sy_r) := B1.rkD _
theorem sy_safe : (sy.product () () sy_r).IsSafeLaw (sy.expertRows () () sy_r (halt.chart o o) (halt.chart o o)) :=
  let h := sy.expertRows_chart_safe () () B1.ha B1.ha B1.hs B1.hs sy_r
  ⟨h.1, h.2.1, h.2.2.1⟩
theorem dne {α : Type*} [MeasurableSpace α] (x : α) : (Measure.dirac x : Measure α) {x} ≠ 0 := by
  have : (1 : ℝ≥0∞) ≤ (Measure.dirac x : Measure α) {x} := le_trans (by simp) (Measure.le_dirac_apply)
  intro h; rw [h] at this; exact absurd this (by simp)
theorem flat_r {V : Type*} [Fintype V] {G : Skeleton V} {u} (h : ∀ R p S, G.mult R p S = 0) {a b : V} (H : CountFlow.UsedReaches G u a b) : b = a := by
  cases H with
  | refl => rfl
  | step _ q _ hm => exact absurd (h _ _ _) hm
theorem run1 : Nonempty (B1.sy.Run B1.kp () t0 ()) :=
  (run_transitionMask_nonempty_iff N.acceptAll t0 ()).2 (by simp [haltTreeAt, TreeAutomaton.evalState, N.acceptAll])
theorem tt1 : NamedLaw.treeTotal haltRows () ≠ 0 := by
  have h : ScoreTransform.derivFactor (fun T p => ENNReal.ofReal (haltRows T p)) t0 ≤ NamedLaw.treeTotal haltRows () := ENNReal.le_tsum t0
  refine (lt_of_lt_of_le ?_ h).ne'
  change 0 < ENNReal.ofReal (haltRows () ()) * ∏ c : Σ S : Unit, Fin (halt.mult () () S), _
  rw [Finset.prod_eq_one fun x _ => Fin.elim0 x.2, mul_one]
  exact ENNReal.ofReal_pos.2 (haltRows_positive _ _)
theorem hv : 0 < Skeleton.Derivation.visitCount () t0 := N.halt_visit

/-! ### quotas -/
theorem nc (i : Fin 1) : (halt.nodeCounter 1).evalState t0 = some i := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((halt.nodeCounter 1).evalState_isSome t0)
  rw [hq, Subsingleton.elim q i]
theorem nq (i : Fin 1) (_ : (0:ℝ) < 1) : 0 < (halt.nodeCounter 1).evalProb (halt.chart o o) () i := ev_pos _ (nc i)
abbrev q1 : Fin 1 → ℝ := fun _ => 1
theorem q1s : ∑ i, q1 i = 1 := by simp [q1]
theorem img (μ : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] (i : Fin 1) : (halt.nodeCounter 1).imageLaw μ i = ENNReal.ofReal (q1 i) := by
  have : {τ : halt.Derivation () | (halt.nodeCounter 1).evalState τ = some i} = Set.univ := Set.eq_univ_of_forall fun τ => by
    rw [B1.t_eq τ t0]; exact nc i
  simp [TreeAutomaton.imageLaw, this, q1]
theorem qP (hr) (hQ) : IsProbabilityMeasure (LabeledCopy.quotaLaw halt (halt.chart o o) () 1 q1 hr hQ) := by
  obtain ⟨_, _, _, h, _⟩ := ChapterVII.quota_drawLaw_theory halt () o o B1.ha B1.hs 1 q1 (fun _ => zero_le_one) q1s (fun i h => nq i h)
  exact h
/-! ### reading an automaton on a constrained grammar -/
abbrev A := N.acceptAll
abbrev An : ¬ A.IsConstrainRefused () := N.acceptAll_not
theorem rA : ¬ (A.readOn A () An).IsConstrainRefused (A.constrainedStart () An) := fun h => AA_r ((A.isConstrainRefused_readOn_iff A () An).1 h)
theorem cm {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs)) :
    some ⟨s, i.1⟩ ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs) :=
  𝒜.constrainedGrammar_child_mem s hs _ i ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩
theorem k1 : some ⟨(), ()⟩ ∈ (TreeAutomaton.productStart halt Unit ()).keptReachSet (A.constraintKept ()) none (A.isMaskProductive_of_not_isConstrainRefused An) :=
  cm A () An (Classical.arbitrary _)
abbrev B := A.readOn A () An
abbrev GA := A.constrainedGrammar () An
abbrev sA := A.constrainedStart () An
theorem k2 : some ⟨sA, ()⟩ ∈ (TreeAutomaton.productStart GA Unit sA).keptReachSet (B.constraintKept sA) none (B.isMaskProductive_of_not_isConstrainRefused rA) :=
  cm B sA rA (Classical.arbitrary _)
theorem k3 : some ⟨⟨some ⟨(), ()⟩, k1⟩, ()⟩ ∈ (TreeAutomaton.productStart GA Unit sA).keptReachSet (B.constraintKept sA) none (B.isMaskProductive_of_not_isConstrainRefused rA) := by
  let e : (B.constrainedGrammar sA rA).Production ⟨some ⟨sA, ()⟩, k2⟩ := Classical.arbitrary _
  refine B.constrainedGrammar_child_mem sA rA ⟨some ⟨sA, ()⟩, k2⟩ e ⟨some ⟨⟨some ⟨(), ()⟩, k1⟩, ()⟩, ⟨0, ?_⟩⟩
  have h : 0 < GA.mult sA e.1.1 ⟨some ⟨(), ()⟩, k1⟩ := by
    rw [show GA.mult sA e.1.1 ⟨some ⟨(), ()⟩, k1⟩ = 1 from A.constrainedGrammar_mult_none_self () An e.1.1]; exact one_pos
  change 0 < (Finset.univ.filter fun i : Fin (GA.mult sA e.1.1 ⟨some ⟨(), ()⟩, k1⟩) => e.1.2 ⟨_, i⟩ = ()).card
  exact Finset.card_pos.2 ⟨⟨0, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subsingleton.elim (α := Unit) _ _⟩⟩
theorem bnd (τ'') : ((A.readOn A () An).constrainedForget (A.constrainedStart () An) rA τ'').bind (A.constrainedForget () An) = some t0 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((A.readOn A () An).constrainedForget_isSome_formed (A.constrainedStart () An) rA τ'')
  rw [hy]; exact B1.conF_t0 _ _ _
def cT : halt.TreeAutomaton Bool := ⟨fun _ _ _ => true, {true}⟩
theorem cT_e : cT.evalState t0 = some true := by simp [haltTreeAt, TreeAutomaton.evalState, cT]
theorem cT_r : ¬ cT.IsConstrainRefused () := cT.not_isConstrainRefused_of_isAcceptedBy (τ := t0) ⟨true, Finset.mem_singleton_self _, cT_e⟩
theorem cT_n : ¬ ∃ τ : halt.Derivation (), cT.evalState τ = some false := fun ⟨τ, h⟩ => by
  rw [B1.t_eq τ t0, cT_e] at h; exact absurd h (by decide)
/-! ### recorded changes -/
def iR : halt.RecordedChange () halt () halt () Unit Unit where
  origin := some
  newRuleStart _ := 0
  derivMap := none
  record := ()
  inverse _ := (halt, ())
  inverse_spec := rfl
  undo := SkeletonIso.refl halt ()
  shareRecord _ _ := ()
  offer _ _ m := ⟨some m, none⟩
  undoOffer _ _ _ k := ⟨some k, none⟩
  gate _ h := h
  KeepStanding _ _ _ := True
  keep_safe _ _ _ _ hm k hk := by obtain rfl := Option.some.inj (Option.mem_def.1 hk); exact hm
  LawStanding _ _ _ := True
  law_safe _ _ _ _ _ l hl := absurd hl (by simp)
  altered := ∅
theorem rt (γ m γ' γ'' : halt.ProdFun) : iR.RoundTrip .keep .keep γ m γ' γ'' := ⟨m, m, rfl, rfl, rfl⟩
theorem wsU : () ∈ iR.unaffectedRules o o o o := (Skeleton.mem_unaffectedRulesIn _ _ _).2 fun S _ h =>
  (GrammarChange.mem_changedRules _ _ _ _ _ _).1 h ⟨(), rfl, Equiv.refl _, fun p => ⟨rfl, rfl, fun S' h => absurd rfl h, fun S => Finset.sum_eq_zero fun _ _ => rfl⟩⟩
theorem z_fix : halt.IsNonnegFixedPoint (fun _ _ => 0) (fun _ _ => 1) (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, fun R => ?_⟩
  simp [Skeleton.chargedPhiAtShares, Skeleton.prodCharge]
theorem one_nn (R : Unit) : 0 ≤ halt.chargedLfp o o R := (T0.halt_fixed).1 R
theorem lt1 : ∃ R' R : Unit, iR.origin R' = some R ∧ (fun _ => (0:ℝ)) R < halt.chargedLfp o o R' := ⟨(), (), rfl, by
  rw [show halt.chargedLfp o o = fun _ => 1 from T0.halt_solve_one]; exact one_pos⟩
/-! ### windows -/
theorem wA : ∃ τ : halt.Derivation (), A.IsAcceptedBy τ ∧ 0 ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ B1.nn ∧ 0 < Skeleton.Derivation.prob haltRows τ :=
  ⟨t0, acc _, Nat.zero_le _, le_rfl, B1.prob_pos⟩
def T1 := ChapterVII.regularMixture_prod_windowedNodeCounter_theory halt () A o o B1.ha B1.hs haltRows (1/2) B1.win (B1.nn + 1) 0 B1.nn (Nat.lt_succ_self _) wA
def T2 := ChapterVII.regularMixture_windowCounter_singleton_eq halt () o o B1.ha B1.hs haltRows (1/2) B1.win (B1.nn + 1) 0 B1.nn (Nat.lt_succ_self _) B1.hWin
def r1 := T1.2.choose
def Q1 := T1.2.choose_spec.choose
def P1 := T1.2.choose_spec.choose_spec.1
def r2 := T2.choose
def Q2 := T2.choose_spec.choose
def P2 := T2.choose_spec.choose_spec.1
theorem hS (μ : Measure (halt.Derivation ())) (h : IsProbabilityMeasure μ) : halt.IsDataSample onePoint (haltDraws ()) μ := halt_sample μ
theorem wE : ∃ τ : halt.Derivation (), DerivationLaw.nodeCount τ = B1.nn ∧ 0 < Skeleton.Derivation.prob haltRows τ := ⟨t0, rfl, B1.prob_pos⟩
/-! ### the live table at halt -/
theorem h0 : ∀ (T : Unit) (p : halt.Production T), 0 ≤ haltRows T p := fun _ _ => (haltRows_positive _ _).le
theorem lk : halt.IsMaskProductive (halt.supportMask (halt.liveTableWeight haltRows)) () := Skeleton.isMaskProductive_liveTable h0 tt1
abbrev LG := halt.liveTableSkeleton haltRows () lk
theorem LG_a : LG.IsAdmissibleGrammar (halt.liveTableStart haltRows () lk) o := ChapterVII.liveTableSkeleton_isAdmissibleGrammar halt () haltRows h0 tt1 _ fun _ _ => one_pos
theorem LG_s (R) : Subsingleton (LG.Production R) := ⟨fun a b => Subtype.ext (Subsingleton.elim (α := Unit) a.1 b.1)⟩
theorem LG_c : LG.chart o o = LG.sizeTiltRows (halt.liveTableRead haltRows haltRows () lk) (1/2) := by
  rw [ChapterVII.sizeTiltRows_liveTableSkeleton halt () haltRows h0 lk]
  have h1 := (ChargedChartBijection.chart_mem LG_a.2 (charge_one _) (share_one _)).1
  funext R p
  have h2 := h1.2 R
  haveI := LG_s R
  rw [Fintype.sum_eq_single p fun b hb => absurd (Subsingleton.elim _ _) hb] at h2
  rw [h2]
  change 1 = halt.sizeTiltRows haltRows (1/2) R.1 p.1
  rw [← B1.win]
  have h3 := B1.hP1_p.2 R.1
  rw [Fintype.sum_eq_single (show halt.Production R.1 from p.1) fun b hb => absurd (Subsingleton.elim (α := Unit) _ _) hb] at h3
  exact h3.symm
theorem lw : ∃ τ : LG.Derivation (halt.liveTableStart haltRows () lk), 0 ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ B1.nn ∧ 0 < Skeleton.Derivation.prob (halt.liveTableRead haltRows haltRows () lk) τ := by
  let c := halt.restrictToKeptCoarsening (halt.supportMask (halt.liveTableWeight haltRows)) () lk
  let t : LG.Derivation (halt.liveTableStart haltRows () lk) := B1.rkD _
  refine ⟨t, Nat.zero_le _, ?_, ?_⟩
  · have h : DerivationLaw.nodeCount (c.forget _ t) = DerivationLaw.nodeCount t := c.nodeCount_forget _
    rw [← h, B1.t_eq (c.forget _ t) t0]
  · exact RootConditioning.prob_pos (fun R p => haltRows_positive _ _) t
def T3 := ChapterVII.regularMixture_windowCounter_singleton_eq LG (halt.liveTableStart haltRows () lk) o o LG_a (share_one _) _ (1/2) LG_c
/-! ### records -/
def rec1 : ChangeRecord.RestrictionRecord halt Unit := ⟨B1.rr, ⟨fun _ => Unit, fun _ => inferInstance, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl⟩⟩
def rec1s : ChangeRecord.RestrictionShareRecord rec1 := ⟨fun _ _ => 1, ⟨fun _ _ => 1, fun _ => 1⟩⟩
theorem rec1p : (ChangeRecord.reinstate halt rec1).Productive := B1.flat_prod fun R p S => by
  rcases R with R | R <;> rcases p with p | p <;> rcases S with S | S <;> rfl
/-! ### replicas at one value -/
abbrev RG := ReplicatingDuplication.replicateGraph halt (fun _ => Unit)
def rQ : RG.ProdFun := fun x e => halt.chart o o x.1 e.1 / ((∏ S : Unit, Fintype.card Unit ^ halt.mult x.1 e.1 S : ℕ) : ℝ)
theorem rQ_h (R : Unit) (jj : Unit) (p : halt.Production R) (c : ReplicatingDuplication.ValueTuple halt (fun _ => Unit) p) :
    rQ ⟨R, jj⟩ ⟨p, c⟩ = halt.chart o o R p / ((∏ S : Unit, Fintype.card Unit ^ halt.mult R p S : ℕ) : ℝ) := rfl
/-! ### flat skeletons -/
theorem flat_s {V : Type*} [Fintype V] {G : Skeleton V} (h0 : ∀ R p S, G.mult R p S = 0) (hs : ∀ R, Subsingleton (G.Production R)) {R : V} (a b : G.Derivation R) : a = b := by
  cases a with | node p c => cases b with | node q d =>
    haveI := hs R
    obtain rfl := Subsingleton.elim p q
    congr 1
    funext S i
    exact (Fin.cast (h0 _ _ _) i).elim0
theorem p_one {V : Type*} [Fintype V] {G : Skeleton V} {R : V} (t : G.Derivation R) : Skeleton.Derivation.prob (fun _ _ => 1) t = 1 := by
  induction t with
  | node p ch ih => simp [Skeleton.Derivation.prob, ih]
theorem szf (R : Unit) : NamedLaw.sizeTotal (o : halt.ProdFun) R ≠ ⊤ := by
  haveI : Unique (halt.Derivation R) := ⟨⟨t0⟩, fun τ => B1.t_eq τ _⟩
  unfold NamedLaw.sizeTotal
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
theorem at_u (R) : Subsingleton ((B1.sy.atStart B1.kp ⟨(), ()⟩ B1.sy_r).Production R) := ⟨by
  rintro ⟨⟨p, l⟩, _⟩ ⟨⟨q, k⟩, _⟩
  exact Subtype.ext (Sigma.ext (Subsingleton.elim (α := Unit) p q) (heq_of_eq (funext fun x => Fin.elim0 x.2)))⟩
theorem at_s {y} (a b : (B1.sy.atStart B1.kp ⟨(), ()⟩ B1.sy_r).Derivation y) : a = b :=
  flat_s (fun _ _ _ => rfl) at_u a b
theorem hrun (y : ↥(B1.sy.graph.keptReachSet B1.kp ⟨(), ()⟩ B1.sy_r)) (τ : halt.Derivation y.1.1) :
    ∑' t : {t : (B1.sy.atStart B1.kp ⟨(), ()⟩ B1.sy_r).Derivation y // B1.sy.forget B1.kp B1.sy_r y.2 t = some τ},
      ENNReal.ofReal (Skeleton.Derivation.prob (fun _ _ => 1) t.1) ≤ 1 := by
  haveI : Subsingleton {t : (B1.sy.atStart B1.kp ⟨(), ()⟩ B1.sy_r).Derivation y // B1.sy.forget B1.kp B1.sy_r y.2 t = some τ} := ⟨fun a b => Subtype.ext (at_s _ _)⟩
  haveI := Fintype.ofFinite {t : (B1.sy.atStart B1.kp ⟨(), ()⟩ B1.sy_r).Derivation y // B1.sy.forget B1.kp B1.sy_r y.2 t = some τ}
  rw [tsum_fintype]
  simp only [p_one, ENNReal.ofReal_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_one_of_subsingleton _
/-! ### sentence forests -/
def eo {V : Type*} [Fintype V] (G : Skeleton V) : SizeEnumeration.EnumOrder G where
  prods _ := Finset.univ.toList
  prods_nodup _ := Finset.nodup_toList _
  mem_prods _ _ := by simp
  refs _ := Finset.univ.toList
  refs_nodup _ := Finset.nodup_toList _
  mem_refs _ _ := by simp
abbrev hF := ChapterVII.sentenceForest B1.hb B1.hw () B1.hin
abbrev hFs := ChapterVII.sentenceForestStart B1.hb B1.hw () B1.hin
theorem hF_g (t : hF.Derivation hFs) : ChapterVII.constrainedForestForget (ChapterVII.sentenceAutomaton B1.hb B1.hw) () (B1.hb.not_isConstrainRefused_sentenceChecker B1.hin) t = some t0 := B1.conF_t0 _ _ _
theorem hF_s : Subsingleton (hF.Derivation hFs) :=
  ⟨fun a b => (ChapterVII.sentenceChecker_parses_theory halt () o o B1.ha B1.hs B1.hb B1.hw B1.hin).2.1 a b t0 (hF_g a) (hF_g b)⟩
theorem hF_f : Finite (hF.Derivation hFs) := haveI := hF_s; inferInstance
def ft : hF.Derivation hFs := B1.rkD _
abbrev hR := ChapterVII.posteriorRows B1.hb B1.hw () B1.hin (halt.chart o o)
theorem ft_c : ((1 : ℕ) : ℕ∞) ≤ ENat.card (hF.Derivation hFs) := by
  haveI := hF_s
  haveI : Nonempty (hF.Derivation hFs) := ⟨ft⟩
  exact_mod_cast (ENat.one_le_card_iff_nonempty _).2 this
theorem ft_L {L : ℕ} {Q : Prop} (h : 1 ≤ DerivationSizeCount.sizeCount hF hFs L ∧ Q) : DerivationLaw.nodeCount ft ≤ L := by
  haveI := hF_s
  by_contra h1
  have h2 : IsEmpty {t : hF.Derivation hFs // DerivationLaw.nodeCount t ≤ L} := ⟨fun t => h1 (Subsingleton.elim t.1 ft ▸ t.2)⟩
  have h3 := h.1
  unfold DerivationSizeCount.sizeCount at h3
  rw [Nat.card_eq_zero.2 (Or.inl h2)] at h3
  exact absurd h3 (by decide)
theorem ft_r (L : ℕ) : SizeEnumeration.probRankUpTo (eo hF) hR L ft < 1 := by
  haveI := hF_s
  have h2 : IsEmpty {t : hF.Derivation hFs // DerivationLaw.nodeCount t ≤ L ∧ SizeEnumeration.ProbBefore (eo hF) hR t ft} := ⟨fun ⟨t, _, h⟩ => by
    rw [Subsingleton.elim t ft] at h
    simp [SizeEnumeration.ProbBefore] at h⟩
  unfold SizeEnumeration.probRankUpTo
  rw [Nat.card_eq_zero.2 (Or.inl h2)]; exact one_pos
abbrev cG := ChapterVII.cycleGraph
abbrev cw : List Char := ['a']
theorem cin : ChapterVII.cycleBody.InLanguage 0 cw := ChapterVII.witness_cycleGraph_stringObs_infinite.1.nonempty
abbrev cF := ChapterVII.sentenceForest ChapterVII.cycleBody cw 0 cin
abbrev cFs := ChapterVII.sentenceForestStart ChapterVII.cycleBody cw 0 cin
theorem cF_i : Infinite (cF.Derivation cFs) := by
  by_contra h
  haveI := not_infinite_iff_finite.1 h
  have hp := (ChapterVII.sentenceChecker_parses_theory cG 0 o o A8.cyc_adm (share_one _) ChapterVII.cycleBody cw cin).2.2.1
  refine ChapterVII.witness_cycleGraph_stringObs_infinite.1 (((Set.finite_range fun t : cF.Derivation cFs =>
    (ChapterVII.sentenceAutomaton ChapterVII.cycleBody cw).constrainedForget 0 (ChapterVII.cycleBody.not_isConstrainRefused_sentenceChecker cin) t).preimage (Option.some_injective _).injOn).subset fun τ hτ => ?_)
  obtain ⟨t, ht⟩ := hp τ hτ
  exact ⟨t, ht⟩
theorem c_lt : ∃ t t' : cF.Derivation cFs, DerivationLaw.nodeCount t < DerivationLaw.nodeCount t' := by
  by_contra h
  push_neg at h
  haveI := cF_i
  let t1 : cF.Derivation cFs := Classical.arbitrary _
  haveI := finite_derivation_of_forall_nodeCount_le cF _ (h t1)
  exact not_finite (cF.Derivation cFs)
def c1 := c_lt.choose
def c2 := c_lt.choose_spec.choose
theorem c_l : DerivationLaw.nodeCount c1 < DerivationLaw.nodeCount c2 := c_lt.choose_spec.choose_spec
abbrev cR := ChapterVII.posteriorRows ChapterVII.cycleBody cw 0 cin (cG.chart o o)
theorem c_rk : ∃ t t' : cF.Derivation cFs, SizeEnumeration.probRank (eo cF) cR t < SizeEnumeration.probRank (eo cF) cR t' := by
  haveI := cF_i
  obtain ⟨a, b, hab⟩ := exists_pair_ne (cF.Derivation cFs)
  obtain ⟨_, _, _, _, _, _, _, hi, _⟩ := ChapterVII.sentenceForest_sizeEnumeration cG 0 o o A8.cyc_adm (share_one _) ChapterVII.cycleBody cw cin (eo _)
  rcases lt_or_gt_of_ne (fun h => hab (hi h)) with h | h
  · exact ⟨a, b, h⟩
  · exact ⟨b, a, h⟩
def d1 := c_rk.choose
def d2 := c_rk.choose_spec.choose
theorem d_l : SizeEnumeration.probRank (eo cF) cR d1 < SizeEnumeration.probRank (eo cF) cR d2 := c_rk.choose_spec.choose_spec
/-! ### escorts and mixtures -/
def mE : hF.ProdFun := hF.chartInv o (hF.escortRows hR 1)
def mE_h := ((ChapterVII.sentence_constrainedGrammar_escort halt () o o B1.ha B1.hs B1.hb B1.hw B1.hin).2.1 1 (Or.inr ⟨hF_f, zero_le_one⟩)).2 o (fun _ _ => one_pos)
def mG : hF.ProdFun := hF.chartInv o (hF.geometricMixtureRows hR hR 0)
def mG_h := (ChapterVII.sentence_constrainedGrammar_geometricMixture halt () o o o o B1.ha B1.hs B1.ha B1.hs B1.hb B1.hw B1.hin 0 ⟨le_rfl, zero_le_one⟩).2 o (fun _ _ => one_pos)
/-! ### string shares -/
theorem un : B1.hb.Unambiguous () := fun a b _ => B1.t_eq a b
theorem hD_1 : halt.IsProperLaw (halt.drawnChart false o o) := by rw [drawnChart_false]; exact B1.hP1_p
theorem hD_2 : halt.IsPositiveLaw (halt.drawnChart false o o) := by rw [drawnChart_false]; exact hP_pos
theorem hD_3 : halt.IsSubcriticalLaw (halt.drawnChart false o o) := by rw [drawnChart_false]; exact hP_sub
theorem sl_t : 0 < (halt.shareLaw false o o ()) {t0} := by
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hD_1]
  exact pos_iff_ne_zero.2 (Skeleton.derivationMeasure_singleton_ne_zero _ hD_1 hD_2 hD_3 t0)
theorem sl_v : 0 < (halt.shareLaw false o o ()) {τ | 0 < Skeleton.Derivation.visitCount () τ} :=
  lt_of_lt_of_le sl_t (measure_mono (Set.singleton_subset_iff.2 hv))
/-! ### replicas -/
/-! ### replicas -/
theorem rd {μ : Measure (halt.Derivation ())} {R : Prop} (h : μ = halt.derivationMeasure haltPriced.output haltPriced.output_isProperLaw () ∧ R) :
    ∀ τ, μ {τ} = ENNReal.ofReal (Skeleton.Derivation.prob haltPriced.output τ) := fun τ => by
  rw [h.1]; exact RootConditioning.derivationMeasure_singleton _ haltPriced.output_isProperLaw haltPriced.isSubcriticalLaw_output τ
theorem ns1 {α : Type*} {P : α → Prop} (h : ∀ a, 1 < Fintype.card Unit → P a) : True := trivial
theorem pw_r : ¬ (halt.productionWindow (R₀ := ()) () 1 0 1).IsConstrainRefused () := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((halt.productionWindow (R₀ := ()) () 1 0 1).evalState_isSome t0)
  refine (halt.productionWindow (R₀ := ()) () 1 0 1).not_isConstrainRefused_of_isAcceptedBy (τ := t0) ⟨q, ?_, hq⟩
  refine Finset.mem_inter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩⟩
  exact Nat.lt_succ_iff.1 q.isLt
def r3 := (T3 (B1.nn + 1) 0 B1.nn (Nat.lt_succ_self _) lw).choose
def Q3 := (T3 (B1.nn + 1) 0 B1.nn (Nat.lt_succ_self _) lw).choose_spec.choose
def Tr := (ChapterVII.replicateGraph_chartInv_eq_tiedShareLift halt () (fun _ => Unit) () o o B1.ha B1.hs rQ rQ_h).2.1 o (fun _ _ => one_pos)
def rm : RG.ProdFun := RG.chartInv o rQ
theorem rm_h : RG.IsShareVector rm := Tr.1
theorem rm_c : RG.chart o rm = rQ := Tr.2.1
theorem pm_u (T : Unit) : halt.productiveMask T = Finset.univ := Finset.eq_univ_of_forall fun p => (mem_productiveMask _).2 fun S h => absurd rfl h
theorem sO : (Set.univ : Set (halt.Derivation ())) = B1.hb.stringObs () B1.hw := (Set.eq_univ_of_forall fun τ => congrArg B1.hb.yield (B1.t_eq τ _)).symm
/-! ### two leaves, each read in two ways -/
@[reducible] def tG : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def tB : tG.BodyAssignment Unit where
  body {R} p := match R, p with
    | 0, _ => ⟨[.ref ⟨1, ⟨0, by decide +revert⟩⟩, .ref ⟨1, ⟨1, by decide +revert⟩⟩], by decide +revert, by decide +revert⟩
    | 1, _ => ⟨[.token ()], by decide +revert, by decide +revert⟩
theorem tG_p : tG.Productive := by
  have h1 : tG.IsProductive 1 := .step (show tG.Production 1 from (0 : Fin 2)) fun S h => absurd (by simp [tG]) h
  intro R
  fin_cases R
  · exact .step (show tG.Production 0 from (0 : Fin 2)) fun S h => by
      have : S = 1 := by revert h; revert S; decide
      rw [this]; exact h1
  · exact h1
theorem tG_a : tG.IsAdmissibleGrammar 0 o := ⟨fun R => by
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact tG.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show tG.Production 0 from (0 : Fin 2)) (by decide), tG_p, fun _ _ _ => one_pos⟩
def tm : tG.ProdFun := fun R p => if (show Fin 2 from p) = 0 then 1/2 else 3/2
theorem tm_h : tG.IsShareVector tm := by
  refine ⟨fun R p => by unfold tm; split_ifs <;> norm_num, fun R => ?_⟩
  change ∑ p : Fin 2, tm R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
  rw [Fin.sum_univ_two]; norm_num [tm]
theorem tG_l (m : tG.ProdFun) (p : tG.Production 1) : tG.chart o m 1 p = m 1 p * (tG.chargedLfp o m 1 / 2) := by
  have h1 : ∀ S, tG.mult 1 p S = 0 := fun S => by simp [tG]
  rw [chart_eq, pricingOutput_apply]
  have h2 : tG.prodCharge o (tG.chargedLfp o m) p = 1 := by
    unfold Skeleton.prodCharge
    rw [Finset.sum_eq_zero fun S _ => by rw [h1 S]; simp, add_zero]
  have h3 : (tG.n 1 : ℝ) = 2 := by simp [Skeleton.n]
  change m 1 p * _ / (_ * tG.prodCharge o (tG.chargedLfp o m) p) = _
  rw [h2, h3]; ring
abbrev tw : List Unit := tB.yield (someDerivation _ (tG_p 0))
theorem tin : tB.InLanguage 0 tw := ⟨_, rfl⟩
abbrev tA := ChapterVII.sentenceAutomaton tB tw
abbrev tn : ¬ tA.IsConstrainRefused 0 := tB.not_isConstrainRefused_sentenceChecker tin
abbrev tF := ChapterVII.constrainedForest tA 0 tn
abbrev tFs := ChapterVII.constrainedForestStart tA 0 tn
theorem t_st (p p' : tG.Production 1) (c c') : tA.step 1 p c = tA.step 1 p' c' := rfl
abbrev tR (m : tG.ProdFun) : tF.ProdFun := ChapterVII.constrainedForestRead tA 0 tn (tA.conditionalRawRows 0 (tG.chart o m))
theorem t_ne (q) (hx) : ∃ e : tF.Production ⟨some ⟨1, q⟩, hx⟩, tR o ⟨some ⟨1, q⟩, hx⟩ e ≠ tR tm ⟨some ⟨1, q⟩, hx⟩ e := by
  let e0 : tF.Production ⟨some ⟨1, q⟩, hx⟩ := Classical.arbitrary _
  have hq : tA.step 1 e0.1.1 e0.1.2 = q := (Finset.mem_filter.1 ((Skeleton.mem_keptProductiveMask _ _).1 e0.2).1).2
  let E (p : Fin 2) : tF.Production ⟨some ⟨1, q⟩, hx⟩ := ⟨⟨(show tG.Production 1 from p), fun x => Fin.elim0 x.2⟩,
    (Skeleton.mem_keptProductiveMask _ _).2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (t_st _ _ _ _).trans hq⟩, fun S hS => by
      exfalso; apply hS
      cases S with
      | none => rfl
      | some y =>
        change (Finset.univ.filter fun i : Fin (tG.mult 1 p y.1) => (fun x : Σ S, Fin (tG.mult 1 p S) => (Fin.elim0 x.2 : ChapterVII.SentenceState tw)) ⟨y.1, i⟩ = y.2).card = 0
        exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i)⟩⟩
  have hE (m : tG.ProdFun) (p : Fin 2) : tR m ⟨some ⟨1, q⟩, hx⟩ (E p) = m 1 p * (tG.chargedLfp o m 1 / 2) / tA.evalProb (tG.chart o m) 1 q := by
    change tG.chart o m 1 p * (∏ y : Σ S, Fin (tG.mult 1 p S), _) / _ = _
    rw [Finset.prod_eq_one fun y _ => Fin.elim0 y.2, mul_one, tG_l m p]
  by_contra h
  push_neg at h
  have a0 := (hE o 0).symm.trans ((h (E 0)).trans (hE tm 0))
  have a1 := (hE o 1).symm.trans ((h (E 1)).trans (hE tm 1))
  have a2 := a0.symm.trans a1
  have hc := ChargedChartBijection.chart_mem tG_p (charge_one _) tm_h
  have hpos : 0 < tA.evalProb (tG.chart o tm) 1 q := by
    refine tA.evalProb_pos_of_isMaskProductive hc.1 hc.2.2 hc.2.1 ((tA.isMaskProductive_stateGraph_iff).2 ⟨.node (show tG.Production 1 from (0 : Fin 2)) fun _ i => Fin.elim0 i, ?_⟩)
    rw [TreeAutomaton.evalState, dif_pos fun x => Fin.elim0 x.2]
    exact congrArg some ((t_st _ _ _ _).trans hq)
  have hl := hc.2.1 1 (0 : Fin 2)
  rw [tG_l] at hl
  simp only [tm] at a2 hl
  rw [div_left_inj' hpos.ne'] at a2
  norm_num at a2 hl
  linarith
def ti : tF.Production tFs := Classical.arbitrary _
def tS : tA.ConstrainedRule 0 tn := ⟨some ⟨0, ti.1⟩, cm tA 0 tn ti⟩
theorem tS_m : tS ∈ tF.reachSet tFs := (tF.mem_reachSet).2 (tF.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl ti (by
  rw [show tF.mult tFs ti tS = 1 from tA.constrainedGrammar_mult_none_self 0 tn ti]; exact one_ne_zero))
def tp : tF.Production tS := Classical.arbitrary _
def tr (k : Fin 2) : Σ S : tA.ConstrainedRule 0 tn, Fin (tF.mult tS tp S) :=
  let y := (ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref ⟨0, ti.1⟩ tp.1 ⟨1, k⟩
  ((TreeAutomaton.productStart tG (ChapterVII.SentenceState tw) 0).restrictToKeptCoarsening (tA.constraintKept 0) none (tA.isMaskProductive_of_not_isConstrainRefused tn)).ref tS tp ⟨some y.1, y.2⟩
theorem tr_ne : tr 0 ≠ tr 1 := fun h => by
  have h1 := Equiv.injective _ h
  have h2 : ((ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref ⟨0, ti.1⟩ tp.1 ⟨1, (0 : Fin 2)⟩) = ((ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref ⟨0, ti.1⟩ tp.1 ⟨1, (1 : Fin 2)⟩) := by
    have h3 := Sigma.mk.inj_iff.1 h1
    exact Sigma.ext (Option.some.inj h3.1) h3.2
  have h4 := Equiv.injective _ h2
  exact absurd (show (0 : Fin 2) = 1 from eq_of_heq (Sigma.mk.inj_iff.1 h4).2) (by decide)
theorem tr_d (k : Fin 2) : ∃ R ∈ tF.reachSet (tr k).1, ∃ q, tR o R q ≠ tR tm R q := by
  refine ⟨(tr k).1, tF.self_mem_reachSet _, ?_⟩
  have h : ((ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref ⟨0, ti.1⟩ tp.1 ⟨1, k⟩).1.1 = 1 :=
    (ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref_fst ⟨0, ti.1⟩ tp.1 ⟨1, k⟩
  obtain ⟨⟨x, hx⟩, hr⟩ : ∃ z : tA.ConstrainedRule 0 tn, (tr k).1 = z := ⟨_, rfl⟩
  have hx2 : x = some ((ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref ⟨0, ti.1⟩ tp.1 ⟨1, k⟩).1 := (congrArg Subtype.val hr).symm
  rw [hr]
  obtain ⟨⟨a, q⟩, hy⟩ : ∃ z, ((ReplicatingDuplication.replicateCoarsening tG fun _ => ChapterVII.SentenceState tw).ref ⟨0, ti.1⟩ tp.1 ⟨1, k⟩).1 = z := ⟨_, rfl⟩
  rw [hy] at h hx2
  have h : a = 1 := h
  subst h hx2
  exact t_ne q hx
def tU : tF.ProdFun := A8.uni tF

end
end HY.Store.B2
