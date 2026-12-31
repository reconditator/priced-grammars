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
import Book.ChapterV
import Book.ChapterVI
import Book.ChapterVII
/- StoreB4.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Book PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.B4
noncomputable section

theorem wall (Q : halt.ProdFun) (x : ℝ) : ENNReal.ofReal x < halt.sizeWall Q () := by
  have : Subsingleton (halt.Derivation ()) := ⟨B1.t_eq⟩
  rw [sizeWall_eq_top_of_finite (Finite.of_subsingleton)]; exact ENNReal.ofReal_lt_top
theorem run_le (τ : halt.Derivation ()) : N.oneState.runWeight τ ≤ 1 := by
  rw [N.oneState_run]
def zeroM : halt.FiniteMachineWeighting Unit :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ _ => 0, fun _ _ _ _ => le_rfl⟩
theorem zeroM_total (Q : halt.ProdFun) : zeroM.total Q () = 0 := by
  simp [FiniteMachineWeighting.total, zeroM]
def sig : Laps.DecoratedSkeleton halt := ⟨fun _ => 0, fun _ => 1, fun _ => one_pos, true⟩

theorem quota (i : Fin 1) : 0 < (halt.nodeCounter 1).evalProb (halt.chart (fun _ _ => 1) (fun _ _ => 1)) () i := by
  rw [N.halt_one_law]
  have h := (halt.nodeCounter 1).sum_evalProb_eq_one haltRows_proper haltRows_subcritical ()
  rw [Fin.sum_univ_one] at h
  rw [show i = 0 from Subsingleton.elim _ _, h]; exact one_pos

theorem f_r : ¬ halt.IsFullRefused () 1 := by
  rw [halt.not_isFullRefused_iff]
  have h : ∃ e, e ∈ halt.fullMask 1 (depthStart () 1) := by
    have hg := (halt.not_isGrowRefused_iff () 1).1 (fun h => (halt.isGrowRefused_iff ()).1 h ⟨B1.t0, by
      simp [haltTreeAt, DerivationLaw.height]
      exact fun i => i.2.elim0⟩)
    obtain ⟨e, he⟩ := nonempty_unmasked_of_isMaskProductive _ _ hg
    exact ⟨e, (halt.mem_fullMask e).2 ⟨he, Or.inl rfl⟩⟩
  obtain ⟨e, he⟩ := h
  exact .step e he fun S hS => absurd (by rfl) hS
theorem fm_hs : (halt.stateSynchronizer (Fin 1)).graph.IsMaskProductive (halt.fullMask 1) ⟨(), 0⟩ :=
  (halt.not_isFullRefused_iff () 1).1 f_r

theorem root_mem (hs : (halt.depthReplicate 1).IsMaskProductive (halt.fullMask 1) (depthStart () 1)) :
    depthStart () 1 ∈ (halt.depthReplicate 1).keptReachSet (halt.fullMask 1) (depthStart () 1) hs :=
  (Skeleton.mem_keptReachSet _ _ _).2 .refl
theorem root_mem' (hs : (halt.stateSynchronizer (Fin 1)).graph.IsMaskProductive (halt.fullMask 1) ⟨(), 0⟩) :
    (⟨(), 0⟩ : Σ _ : Unit, Fin 1) ∈ (halt.stateSynchronizer (Fin 1)).graph.keptReachSet (halt.fullMask 1) ⟨(), 0⟩ hs :=
  (Skeleton.mem_keptReachSet _ _ _).2 .refl

theorem mixed_fr : ¬ mixed.IsFullRefused 0 1 := by
  rw [mixed.not_isFullRefused_iff]
  have hg := (mixed.not_isGrowRefused_iff 0 1).1 (fun h => (mixed.isGrowRefused_iff 0).1 h ⟨mixedLeaf 0, by
    simp [mixedLeaf, DerivationLaw.height]
    exact fun i => absurd i.2.pos (by have h0 : ∀ S, mixed.mult 0 (2 : Fin 3) S = 0 := by decide
                                      exact Nat.not_lt.2 (Nat.le_of_eq (h0 i.1)))⟩)
  obtain ⟨e, he⟩ := nonempty_unmasked_of_isMaskProductive _ _ hg
  have : IsEmpty (Σ S, Fin (mixed.mult 0 e.1 S)) := ⟨fun y => by
    have h1 := (mixed.mem_depthMask e).1 he y
    have h2 := (e.2 y).isLt
    have h3 : ((depthStart (0 : Fin 3) 1).2 : ℕ) = 0 := rfl
    omega⟩
  refine .step e ((mixed.mem_fullMask e).2 ⟨he, Or.inl rfl⟩) fun S hS => absurd ?_ hS
  simp [Skeleton.depthReplicate, ReplicatingDuplication.replicateGraph]
  exact fun x _ => this.false ⟨S.1, x⟩

theorem full1_prod : (halt.fullGrammar () 1 f_r).Productive :=
  B1.flat_prod fun _ _ _ => by
    simp [Skeleton.fullGrammar, Skeleton.restrictToKept, Skeleton.depthReplicate, ReplicatingDuplication.replicateGraph]

theorem fpath : CountFlow.UsedReaches (LabeledCopy.rootedCopy halt (fun _ => sig.Label) ())
    (fun T e => e ∈ (LabeledCopy.rootedCopy halt (fun _ => sig.Label) ()).supportMask
      (ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) T) none (some ⟨(), ((0 : Fin (sig.bound + 1)), true)⟩) := by
  refine .step .refl (((0 : Fin (sig.bound + 1)), true) : sig.Label) ?_ ?_
  · refine (Skeleton.mem_supportMask _ _ _).2 ?_
    have ha : IsAcyclicComponent halt () := halt_acyclic ()
    change 0 < Laps.DecoratedSkeleton.startLaw sig () _
    rw [Laps.DecoratedSkeleton.startLaw, if_pos ha]
    norm_num [Laps.labelWindow, sig]
  · simp [LabeledCopy.rootedCopy, Skeleton.addStart, LabeledCopy.startTarget]

theorem chains (l : List Unit) (h : List.IsChain (Condensation.Refs halt) (() :: l))
    (_ : ∀ U ∈ (() :: l), Condensation.IsAcyclicComponent halt U) : (() :: l).length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    have h1 := (List.isChain_cons_cons.1 h).1
    obtain ⟨p, hp⟩ := h1
    exact absurd rfl hp

theorem fsupp (τ : halt.Derivation ()) : τ ∈ sig.forcedSupport () := by
  refine ⟨?_, fun h => absurd (halt_acyclic ()) h, fun _ _ h => absurd ?_ h⟩
  · cases τ with
    | node p ch =>
      rw [Laps.DecoratedSkeleton.EntriesMeet]
      exact fun o => by
        have := o.2.pos
        exact absurd this (by exact Nat.lt_irrefl 0)
  · intro R _; exact halt_acyclic R

theorem lifted_pos (x) (p : sig.skeleton.Production x) : 0 < sig.liftedCharge haltRows x p := by
  simp [Laps.DecoratedSkeleton.liftedCharge, haltRows_eq]

theorem der_sub {U : Type*} [Fintype U] (H : Skeleton U) (h : ∀ R, Subsingleton (H.Production R)) {R : U} (τ σ : H.Derivation R) : τ = σ := by
  induction τ with
  | node p ch ih =>
    cases σ with
    | node q ch' =>
      obtain rfl : p = q := (h _).elim _ _
      congr 1
      funext S i
      exact ih S i _
theorem live_prop (ω : (LabeledCopy.rootedCopy halt (fun _ => sig.Label) ()).ProdFun) (hr)
    (h : ∀ R, Subsingleton ((LabeledCopy.livePart halt (fun _ => sig.Label) () ω hr).Production R)) :
    (LabeledCopy.livePart halt (fun _ => sig.Label) () ω hr).IsProperLaw (LabeledCopy.liveRows halt (fun _ => sig.Label) () ω hr) := by
  refine (LabeledCopy.isProperLaw_and_isSubcriticalLaw_liveRows _ _ _ ω hr ?_).1
  rw [NamedLaw.sizeTotal]
  have : Subsingleton ((LabeledCopy.livePart halt (fun _ => sig.Label) () ω hr).Derivation (LabeledCopy.liveStart halt (fun _ => sig.Label) () ω hr)) := ⟨fun a b => der_sub _ h a b⟩
  have : Fintype ((LabeledCopy.livePart halt (fun _ => sig.Label) () ω hr).Derivation (LabeledCopy.liveStart halt (fun _ => sig.Label) () ω hr)) := Fintype.ofFinite _
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
theorem one_row {U : Type*} [Fintype U] (H : Skeleton U) (h : ∀ R, Subsingleton (H.Production R)) {P : H.ProdFun}
    (hP : H.IsProperLaw P) (R : U) (p : H.Production R) : P R p = 1 := by
  have := hP.2 R
  rwa [Fintype.sum_subsingleton _ p] at this
theorem live_sub (hr) (R) : Subsingleton ((LabeledCopy.livePart halt (fun _ => sig.Label) ()
    (PricedGrammars.Book.ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) hr).Production R) := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine Subtype.ext ?_
  obtain ⟨x, hx⟩ := R
  cases x with
  | some y =>
    have : IsEmpty (halt.ChildRef (R := y.1) ()) := ⟨fun x => x.2.elim0⟩
    have : ∀ p : halt.Production y.1, IsEmpty (halt.ChildRef p) := fun _ => ⟨fun x => x.2.elim0⟩
    have : Subsingleton (Σ p : halt.Production y.1, (halt.ChildRef p → sig.Label)) :=
      ⟨fun ⟨p, f⟩ ⟨q, g⟩ => by
        obtain rfl : p = q := Subsingleton.elim (α := Unit) p q
        exact congrArg _ (funext fun i => isEmptyElim i)⟩
    exact this.elim a b
  | none =>
    have key : ∀ v : sig.Label, v ∈ (LabeledCopy.rootedCopy halt (fun _ => sig.Label) ()).supportMask
        (PricedGrammars.Book.ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) none → v = ((0 : Fin (sig.bound + 1)), true) := by
      intro v hv
      have h1 := (Skeleton.mem_supportMask _ _ _).1 hv
      change 0 < Laps.DecoratedSkeleton.startLaw sig () v at h1
      rw [Laps.DecoratedSkeleton.startLaw, if_pos (halt_acyclic ())] at h1
      simp only [Laps.labelWindow] at h1
      split_ifs at h1 with hc
      · obtain ⟨h2, _, h3⟩ := hc
        exact Prod.ext (Fin.ext (show (v.1 : ℕ) = 0 by omega)) (by simpa [sig] using h2)
      · exact absurd h1 (lt_irrefl _)
    have ha' := (key a ((Skeleton.mem_keptProductiveMask _ _).1 ha).1)
    have hb' := (key b ((Skeleton.mem_keptProductiveMask _ _).1 hb).1)
    exact ha'.trans hb'.symm

theorem chart_live (hr) (γ' m')
    (hγ : (LabeledCopy.livePart halt (fun _ => sig.Label) ()
      (PricedGrammars.Book.ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) hr).IsPositiveCharge γ')
    (hm : (LabeledCopy.livePart halt (fun _ => sig.Label) ()
      (PricedGrammars.Book.ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) hr).IsShareVector m') :
    (LabeledCopy.livePart halt (fun _ => sig.Label) ()
      (PricedGrammars.Book.ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) hr).chart γ' m' =
    LabeledCopy.liveRows halt (fun _ => sig.Label) ()
      (PricedGrammars.Book.ChapterVII.forcedTable sig () (halt.chart haltRows haltRows)) hr := by
  funext x p
  have h := live_sub hr
  have hG := (Skeleton.restrictToKept_isPreconditioned_productive _ _ hr).2
  have hsum := sum_chart_eq_one hG hγ hm x
  rw [Fintype.sum_subsingleton _ p] at hsum
  exact hsum.trans (one_row _ h (live_prop _ hr h) x p).symm

def lsite : line.InlineSite := ⟨(0 : Fin 3), (0 : Fin 2), (1 : Fin 3), ⟨0, by simp [line]⟩⟩
def lleaf (R : Fin 3) : line.Derivation R := .node (1 : Fin 2) fun S i => absurd i.2 (by simp [line])
theorem lline_nreach : ¬ Relation.ReflTransGen (Condensation.Refs line) (2 : Fin 3) 0 := by
  intro h
  have : ∀ a b : Fin 3, Relation.ReflTransGen (Condensation.Refs line) a b → a ≤ b := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (line_refs h).le
  exact absurd (this _ _ h) (by decide)

theorem lx2 : (2 : Fin 3) ∈ lsite.graph.reachSet 0 := by
  refine (Skeleton.mem_reachSet _).2 (.step .refl ⟨.inr ⟨lsite.block (0 : Fin 2), lsite.block_mem_blocksAt _⟩, ?_⟩ trivial ?_)
  · classical
    refine (Finset.mem_filter).2 ⟨Finset.mem_univ _, fun h => ?_⟩
    exact Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · have h := lsite.block_frontierMult (0 : Fin 2) (2 : Fin 3)
    change (lsite.block (0 : Fin 2)).frontierMult (2 : Fin 3) ≠ 0
    have h1 : line.mult lsite.target (0 : Fin 2) 2 = 1 := by decide
    have h2 : lsite.target ≠ (2 : Fin 3) := by decide
    rw [if_neg h2, h1] at h
    omega

theorem r0 : (0 : Fin 3) ∈ lsite.graph.reachSet 0 := (Skeleton.mem_reachSet _).2 .refl

theorem acc0 : N.acceptAll.IsAcceptedBy B1.t0 :=
  ⟨(), by simp [N.acceptAll], by simp [B1.t0, haltTreeAt, TreeAutomaton.evalState, N.acceptAll]⟩
theorem iref : ¬ (N.acceptAll.readOn N.acceptAll () N.acceptAll_not).IsConstrainRefused
    (N.acceptAll.constrainedStart () N.acceptAll_not) :=
  N.acceptAll.not_isConstrainRefused_readOn_of_isAcceptedBy N.acceptAll () acc0 acc0
theorem iref2 : ¬ (N.acceptAll.prod N.acceptAll).IsConstrainRefused () :=
  fun h => iref ((TreeAutomaton.isConstrainRefused_readOn_iff _ _ _ _).2 h)
noncomputable def idr : ((N.acceptAll.readOn N.acceptAll () N.acceptAll_not).constrainedGrammar (N.acceptAll.constrainedStart () N.acceptAll_not) iref).Derivation
    ((N.acceptAll.readOn N.acceptAll () N.acceptAll_not).constrainedStart (N.acceptAll.constrainedStart () N.acceptAll_not) iref) :=
  by classical exact someDerivation _ ((Skeleton.restrictToKept_isPreconditioned_productive _ _ _).2 _)
theorem ibind (τ'') : (((N.acceptAll.readOn N.acceptAll () N.acceptAll_not).constrainedForget (N.acceptAll.constrainedStart () N.acceptAll_not) iref τ'').bind
    (N.acceptAll.constrainedForget () N.acceptAll_not)) = some B1.t0 := by
  obtain ⟨τ, h, _⟩ := N.acceptAll.iterConstrainedForget_isSome N.acceptAll () N.acceptAll_not iref τ''
  rw [h, B1.t_eq τ B1.t0]
def noAcc : halt.TreeAutomaton Unit := { N.acceptAll with accepting := ∅ }
theorem noAcc_ref : noAcc.IsConstrainRefused () := by
  rw [TreeAutomaton.isConstrainRefused_iff]
  rintro ⟨τ, q, hq, _⟩
  simp [noAcc] at hq

theorem xmem (h) : some (⟨(), ()⟩ : Σ _ : Unit, Unit) ∈ (TreeAutomaton.productStart halt Unit ()).keptReachSet (N.acceptAll.constraintKept ()) none h := by
  refine (Skeleton.mem_keptReachSet _ _ _).2 (.step .refl (() : Unit) ?_ ?_)
  · refine (Skeleton.mem_keptProductiveMask _ _).2 ⟨?_, ?_⟩
    · change () ∈ N.acceptAll.accepting
      simp [N.acceptAll]
    · intro S hS
      cases h with
      | step p hp hc => exact hc S hS
  · simp [TreeAutomaton.productStart, Skeleton.addStart]

theorem xmem2 (hx) (h) : some (⟨⟨some ⟨(), ()⟩, hx⟩, ()⟩ : Σ _ : N.acceptAll.ConstrainedRule () N.acceptAll_not, Unit) ∈
    (TreeAutomaton.productStart (N.acceptAll.constrainedGrammar () N.acceptAll_not) Unit (N.acceptAll.constrainedStart () N.acceptAll_not)).keptReachSet
      ((N.acceptAll.readOn N.acceptAll () N.acceptAll_not).constraintKept (N.acceptAll.constrainedStart () N.acceptAll_not)) none h := by
  have h1 : (TreeAutomaton.productStart (N.acceptAll.constrainedGrammar () N.acceptAll_not) Unit
      (N.acceptAll.constrainedStart () N.acceptAll_not)).IsMaskProductive
      ((N.acceptAll.readOn N.acceptAll () N.acceptAll_not).constraintKept (N.acceptAll.constrainedStart () N.acceptAll_not))
      (some ⟨N.acceptAll.constrainedStart () N.acceptAll_not, ()⟩) := by
    cases h with
    | step p hp hc =>
      refine hc _ ?_
      cases p
      simp [TreeAutomaton.productStart, Skeleton.addStart, TreeAutomaton.stateTarget]
  have h0 : (() : Unit) ∈ (TreeAutomaton.productStart (N.acceptAll.constrainedGrammar () N.acceptAll_not) Unit
      (N.acceptAll.constrainedStart () N.acceptAll_not)).keptProductiveMask
      ((N.acceptAll.readOn N.acceptAll () N.acceptAll_not).constraintKept (N.acceptAll.constrainedStart () N.acceptAll_not)) none := by
    refine (Skeleton.mem_keptProductiveMask _ _).2 ⟨?_, fun S hS => ?_⟩
    · cases h with
      | step p hp hc => cases p; exact hp
    · cases h with
      | step p hp hc => cases p; exact hc S hS
  have h2 := h1
  cases h1 with
  | step p hp hc =>
    refine (Skeleton.mem_keptReachSet _ _ _).2 (.step (T := some ⟨N.acceptAll.constrainedStart () N.acceptAll_not, ()⟩)
      (.step .refl (() : Unit) h0 (by simp [TreeAutomaton.productStart, Skeleton.addStart, TreeAutomaton.stateTarget])) p
      ((Skeleton.mem_keptProductiveMask _ _).2 ⟨hp, hc⟩) ?_)
    change (ReplicatingDuplication.replicateGraph (N.acceptAll.constrainedGrammar () N.acceptAll_not) (fun _ => Unit)).mult
      ⟨N.acceptAll.constrainedStart () N.acceptAll_not, ()⟩ p ⟨⟨some ⟨(), ()⟩, hx⟩, ()⟩ ≠ 0
    have hm : (N.acceptAll.constrainedGrammar () N.acceptAll_not).mult (N.acceptAll.constrainedStart () N.acceptAll_not) p.1 ⟨some ⟨(), ()⟩, hx⟩ = 1 := by
      obtain ⟨⟨i, hi⟩, c⟩ := p
      cases i
      simp [TreeAutomaton.constrainedGrammar, Skeleton.restrictToKept, TreeAutomaton.productStart, Skeleton.addStart, TreeAutomaton.constrainedStart, TreeAutomaton.stateTarget]
      try rfl
    refine Finset.card_ne_zero.2 ⟨(⟨0, hm ▸ Nat.one_pos⟩ : Fin ((N.acceptAll.constrainedGrammar () N.acceptAll_not).mult (N.acceptAll.constrainedStart () N.acceptAll_not) p.1 ⟨some ⟨(), ()⟩, hx⟩)), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

theorem xmemP (h) : some (⟨(), ((), ())⟩ : Σ _ : Unit, Unit × Unit) ∈ (TreeAutomaton.productStart halt (Unit × Unit) ()).keptReachSet ((N.acceptAll.prod N.acceptAll).constraintKept ()) none h := by
  cases h with
  | step p hp hc =>
    have h2 : (TreeAutomaton.productStart halt (Unit × Unit) ()).IsMaskProductive ((N.acceptAll.prod N.acceptAll).constraintKept ()) none := .step p hp hc
    refine (Skeleton.mem_keptReachSet _ _ _).2 (.step .refl p ((Skeleton.mem_keptProductiveMask _ _).2 ⟨hp, hc⟩) ?_)
    obtain ⟨⟨⟩, ⟨⟩⟩ := p
    simp [TreeAutomaton.productStart, Skeleton.addStart, TreeAutomaton.stateTarget]

theorem mixed_nr2 : ¬ Relation.ReflTransGen (Condensation.Refs mixed) (2 : Fin 3) 0 := by
  intro h
  have : ∀ a b : Fin 3, Relation.ReflTransGen (Condensation.Refs mixed) a b → a = 2 → b = 2 := by
    intro a b h
    induction h with
    | refl => exact id
    | tail _ h ih =>
      intro ha
      have hb := ih ha
      rcases (mixed_refs_iff _ _).1 h with ⟨_, h2⟩ | h2
      · rw [hb] at h2; exact absurd h2 (by decide)
      · exact h2
  exact absurd (this _ _ h rfl) (by decide)
def noShares : halt.ShareRules := ⟨none, none⟩
theorem noShares_safe : noShares.IsSafe := ⟨fun _ h => by simp [noShares] at h, fun _ h => by simp [noShares] at h⟩
def ftau : line.Derivation 0 := .node (0 : Fin 2) fun S _ => lleaf S

def oo {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := fun _ _ => 1
abbrev p0 : T0.two.Production () := (0 : Fin 2)
abbrev p1 : T0.two.Production () := (1 : Fin 2)
theorem pcf (γ : T0.two.ProdFun) (Γ : Unit → ℝ) (p : T0.two.Production ()) : T0.two.prodCharge γ Γ p = γ () p := by
  change γ () p + ∑ S : Unit, ((0:ℕ):ℝ) * Γ S = _; simp
theorem lfp_eq {V : Type*} [Fintype V] {G : Skeleton V} (hG : G.Productive) {m : G.ProdFun} (hm : G.IsShareVector m) {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint oo m Γ) : G.chargedLfp oo m = Γ := by
  have h' := ChargedLfp.isNonnegFixedPoint_chargedLfp (charge_one G) hm.1 hG
  exact le_antisymm (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution (charge_one G) hm.1 h'.isSubsolution h.isSupersolution)
    (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution (charge_one G) hm.1 h.isSubsolution h'.isSupersolution)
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
theorem cv (p : Fin 2) : T0.two.chart oo oo () p = 1/2 := by
  have := ch2 (share_one T0.two) p
  exact this
theorem lone : T0.two.IsProperLaw (T0.two.chart oo oo) ∧ T0.two.IsSubcriticalLaw (T0.two.chart oo oo) := by
  have h : T0.two.IsProperLaw (T0.two.chart oo oo) := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · cases R; rw [cv p]; norm_num
    · cases R
      change ∑ p : Fin 2, T0.two.chart oo oo () p = 1
      simp [cv]
  refine ⟨h, ?_⟩
  refine A7.subc (G := T0.two) h (fun _ => 1) (fun _ => zero_le_one) (fun R => ?_)
  simp [T0.two]
def aut2 : T0.two.TreeAutomaton (Fin 2) := ⟨fun _ p _ => (p : Fin 2), {0}⟩
def tw (p : Fin 2) : T0.two.Derivation () := .node p fun S i => i.elim0
theorem tw_all (τ : T0.two.Derivation ()) : τ = tw 0 ∨ τ = tw 1 := by
  cases τ with
  | node p ch =>
    have h : (fun (S : Unit) (i : Fin (T0.two.mult () p S)) => ch S i) = fun S i => i.elim0 := by
      funext S i; exact i.elim0
    have : (.node p ch : T0.two.Derivation ()) = tw p := by
      unfold tw; congr 1
    rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) p with h0 | h0
    · left; subst h0; exact this
    · right; subst h0; exact this
theorem tw_ev (p : Fin 2) : aut2.evalState (tw p) = some p := by
  have h : ∀ x : Σ S, Fin (T0.two.mult () p S), (aut2.evalState ((fun S (i : Fin (T0.two.mult () p S)) => (i.elim0 : T0.two.Derivation S)) x.1 x.2)).isSome := fun x => x.2.elim0
  rw [tw, TreeAutomaton.evalState, dif_pos h]
  rfl
theorem tw_prob : (tw 0).prob (T0.two.chart oo oo) = 1/2 := by
  have : IsEmpty (Σ S : Unit, Fin (T0.two.mult () (0 : Fin 2) S)) := ⟨fun x => x.2.elim0⟩
  unfold tw
  rw [Skeleton.Derivation.prob]
  simp [cv, Finset.univ_eq_empty]
theorem imL : aut2.imageLaw (T0.two.derivationMeasure (T0.two.chart oo oo) lone.1 ()) 0 = ENNReal.ofReal (1/2) := by
  have hs : {τ : T0.two.Derivation () | aut2.evalState τ = some 0} = {tw 0} := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases tw_all τ with h' | h'
      · exact h'
      · rw [h', tw_ev] at h; exact absurd h (by simp)
    · rintro rfl; exact tw_ev 0
  rw [TreeAutomaton.imageLaw, hs, RootConditioning.derivationMeasure_singleton _ lone.1 lone.2, tw_prob]
theorem ev0 : aut2.evalProb (T0.two.chart oo oo) () 0 = 1/2 := by
  have h := aut2.imageLaw_derivationMeasure lone.1 lone.2 () 0
  rw [imL] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) (aut2.zero_le_evalProb _ _ _)).1 h).symm
theorem acc_sum : ∑ k ∈ aut2.accepting, aut2.evalProb (T0.two.chart oo oo) () k = 1/2 := by
  change ∑ k ∈ ({0} : Finset (Fin 2)), aut2.evalProb (T0.two.chart oo oo) () k = 1/2
  rw [Finset.sum_singleton, ev0]
theorem acc_meas : T0.two.derivationMeasure (T0.two.chart oo oo) lone.1 () {τ | aut2.IsAcceptedBy τ} = ENNReal.ofReal (1/2) := by
  have hs : {τ : T0.two.Derivation () | aut2.IsAcceptedBy τ} = {τ | aut2.evalState τ = some 0} := by
    ext τ
    simp only [Set.mem_setOf_eq, TreeAutomaton.IsAcceptedBy]
    constructor
    · rintro ⟨q, hq, h⟩
      have : q = 0 := by simpa [aut2] using hq
      rw [← this]; exact h
    · exact fun h => ⟨0, by simp [aut2], h⟩
  rw [hs]; exact imL

def W1 : WeightedAutomaton Unit Unit := ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => zero_le_one, fun _ => zero_le_one, fun _ _ _ => le_rfl⟩
theorem W1_le (u : List Unit) : W1.wordWeight u ≤ 1 := by
  cases u with
  | nil => simp [WeightedAutomaton.wordWeight, WeightedAutomaton.wordMatrix_nil, W1]
  | cons a u =>
    rw [WeightedAutomaton.wordWeight]
    simp [WeightedAutomaton.wordMatrix_cons, W1]
theorem W1_nil : W1.wordWeight [] ≠ 0 := by
  simp [WeightedAutomaton.wordWeight, WeightedAutomaton.wordMatrix_nil, W1]
theorem W1_hr (a : Unit) (k q : Unit) (h : W1.Step a k q ≠ 0) : (fun _ : Unit => 0) k < (fun _ : Unit => 0) q := absurd rfl h
theorem ev1 (k : Unit) : 0 < N.acceptAll.evalProb (halt.chart haltRows haltRows) () k := by
  have e : halt.chart haltRows haltRows = haltRows := by
    rw [haltRows_eq]; exact (haltRows_eq ▸ N.halt_one_law)
  rw [e]
  have h := N.acceptAll.sum_evalProb_eq_one haltRows_proper haltRows_subcritical ()
  rw [Fintype.sum_unique] at h
  change 0 < N.acceptAll.evalProb haltRows () default
  rw [h]; exact one_pos
theorem acc1 (hP : halt.IsProperLaw (halt.chart haltRows haltRows)) : halt.IsSubcriticalLaw (halt.chart haltRows haltRows) := by
  have e : halt.chart haltRows haltRows = haltRows := by
    rw [haltRows_eq]; exact (haltRows_eq ▸ N.halt_one_law)
  rw [e]; exact haltRows_subcritical

def W2 : WeightedAutomaton (Fin 2) (Fin 2) :=
  ⟨![1, 0], ![0, 1], fun _ => !![0, 1; 0, 0], fun k => by fin_cases k <;> simp, fun k => by fin_cases k <;> simp,
    fun _ k q => by fin_cases k <;> fin_cases q <;> simp⟩
theorem W2_one : W2.wordWeight [(0 : Fin 2)] = 1 := by
  simp [WeightedAutomaton.wordWeight, WeightedAutomaton.wordMatrix_cons, WeightedAutomaton.wordMatrix_nil, W2, Fin.sum_univ_two]
theorem W2_hr (a : Fin 2) (k q : Fin 2) (h : W2.Step a k q ≠ 0) : (fun x : Fin 2 => (x : ℕ)) k < (fun x : Fin 2 => (x : ℕ)) q := by
  fin_cases k <;> fin_cases q <;> simp [W2] at h ⊢
theorem yl0 : (bodyOf halt (0 : Fin 2)).yield B1.t0 = [0] := by
  unfold B1.t0 haltTreeAt
  simp [bodyOf, Skeleton.BodyAssignment.yield, haltOn]
  rfl
theorem lang_one (u : List (Fin 2)) (h : (bodyOf halt (0 : Fin 2)).InLanguage () u) : W2.wordWeight u ≤ 1 := by
  obtain ⟨τ, hτ⟩ := h
  rw [← hτ, B1.t_eq τ B1.t0, yl0, W2_one]
theorem W2_ne : ∃ u, (bodyOf halt (0 : Fin 2)).InLanguage () u ∧ W2.wordWeight u ≠ 0 :=
  ⟨[0], ⟨B1.t0, yl0⟩, by rw [W2_one]; exact one_ne_zero⟩
theorem tt_hw : ∃ τ : halt.Derivation (), DerivationLaw.height τ ≤ 1 :=
  ⟨B1.t0, by simp [haltTreeAt, DerivationLaw.height]; exact fun i => i.2.elim0⟩

theorem ev1' (k : Unit) (hP : halt.IsProperLaw (halt.chart haltRows haltRows)) :
    N.acceptAll.evalProb (halt.chart haltRows haltRows) () k = 1 := by
  have h := N.acceptAll.sum_evalProb_eq_one hP (acc1 hP) ()
  rw [Fintype.sum_unique] at h
  exact h
theorem aprob (hP : halt.IsProperLaw (halt.chart haltRows haltRows)) :
    MeasureTheory.IsProbabilityMeasure (halt.derivationMeasure (halt.chart haltRows haltRows) hP ()) :=
  Skeleton.isProbabilityMeasure_derivationMeasure hP (acc1 hP) ()
theorem aimg (hP : halt.IsProperLaw (halt.chart haltRows haltRows)) (k : Unit) :
    N.acceptAll.imageLaw (halt.derivationMeasure (halt.chart haltRows haltRows) hP ()) k = ENNReal.ofReal 1 := by
  rw [N.acceptAll.imageLaw_derivationMeasure hP (acc1 hP), ev1' k hP]

theorem fav : ¬ Skeleton.Derivation.AvoidsChild (G := line) (fun _ _ _ _ => True) ftau := by
  unfold ftau
  intro h
  cases h with
  | node _ _ _ hF =>
    exact hF ⟨1, ⟨0, by simp [line]⟩⟩ (1 : Fin 2) _ rfl trivial

theorem hw11 : ¬ (halt.heightWindow 1 1).IsConstrainRefused () := by
  rw [TreeAutomaton.isConstrainRefused_iff]
  refine not_not.2 ⟨B1.t0, ?_⟩
  unfold B1.t0 haltTreeAt
  refine ⟨(0 : Fin 2), ?_, ?_⟩
  · simp [Skeleton.heightWindow, TreeAutomaton.keepAccepting, Skeleton.heightAutomaton]
  · simp [Skeleton.heightWindow, TreeAutomaton.keepAccepting, Skeleton.heightAutomaton, TreeAutomaton.evalState]
    exact ⟨fun x => x.2.elim0, fun i => i.2.elim0⟩

theorem hrI (K : ℕ) [NeZero K] (h : K ∈ Finset.Icc 1 1) : ¬ halt.IsFullRefused () K := by
  have : K = 1 := by simpa using h
  subst this; exact f_r

theorem fullK_prod (K : ℕ) [NeZero K] (hr : ¬ halt.IsFullRefused () K) : (halt.fullGrammar () K hr).Productive :=
  B1.flat_prod fun _ _ _ => by
    simp [Skeleton.fullGrammar, Skeleton.restrictToKept, Skeleton.depthReplicate, ReplicatingDuplication.replicateGraph]
theorem growK_prod (K : ℕ) [NeZero K] (hr : ¬ halt.IsGrowRefused () K) : (halt.growGrammar () K hr).Productive :=
  B1.flat_prod fun _ _ _ => by
    simp [Skeleton.growGrammar, Skeleton.restrictToKept, Skeleton.depthReplicate, ReplicatingDuplication.replicateGraph]
theorem grow_root (K : ℕ) [NeZero K] (hs : (halt.depthReplicate K).IsMaskProductive (halt.depthMask K) (depthStart () K)) :
    depthStart () K ∈ (halt.depthReplicate K).keptReachSet (halt.depthMask K) (depthStart () K) hs :=
  (Skeleton.mem_keptReachSet _ _ _).2 .refl

theorem hAs : ¬ (halt.heightAutomaton 1).IsConstrainRefused () := by
  rw [TreeAutomaton.isConstrainRefused_iff]
  refine not_not.2 ⟨B1.t0, ?_⟩
  unfold B1.t0 haltTreeAt
  refine ⟨(0 : Fin 2), ?_, ?_⟩
  · simp [Skeleton.heightAutomaton]
  · simp [Skeleton.heightAutomaton, TreeAutomaton.evalState]
    exact ⟨fun x => x.2.elim0, fun i => i.2.elim0⟩
noncomputable def hder : ((halt.heightAutomaton 1).constrainedGrammar () hAs).Derivation ((halt.heightAutomaton 1).constrainedStart () hAs) := by
  classical exact someDerivation _ ((Skeleton.restrictToKept_isPreconditioned_productive _ _ _).2 _)
theorem hfg (τ' : ((halt.heightAutomaton 1).constrainedGrammar () hAs).Derivation ((halt.heightAutomaton 1).constrainedStart () hAs)) :
    (halt.heightAutomaton 1).constrainedForget () hAs τ' = some B1.t0 := by
  obtain ⟨τ, h, _⟩ := (halt.heightAutomaton 1).constrainedForget_isSome () hAs τ'
  rw [h, B1.t_eq τ B1.t0]
theorem hmem (h) : some (⟨(), (0 : Fin 2)⟩ : Σ _ : Unit, Fin 2) ∈ (TreeAutomaton.productStart halt (Fin 2) ()).keptReachSet ((halt.heightAutomaton 1).constraintKept ()) none h := by
  cases h with
  | step p hp hc =>
    have h2 : (TreeAutomaton.productStart halt (Fin 2) ()).IsMaskProductive ((halt.heightAutomaton 1).constraintKept ()) none := .step p hp hc
    have e : p = (0 : Fin 2) := by
      change p ∈ (halt.heightAutomaton 1).accepting at hp
      exact Fin.ext (Nat.lt_one_iff.1 (Finset.mem_filter.1 hp).2)
    subst e
    refine (Skeleton.mem_keptReachSet _ _ _).2 (.step .refl (0 : Fin 2) ((Skeleton.mem_keptProductiveMask _ _).2 ⟨hp, hc⟩) ?_)
    simp [TreeAutomaton.productStart, Skeleton.addStart, TreeAutomaton.stateTarget]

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

end
end HY.Store.B4
