import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
import StoreA5
import StoreA4
import StoreA6
/- StoreA8.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.A8
noncomputable section

open PricedGrammars.Book
theorem rk_prod {W : Type*} [Fintype W] [DecidableEq W] (H : Skeleton W) (A : ∀ R, Finset (H.Production R)) {r : W} (hr : H.IsMaskProductive A r) :
    (H.restrictToKept A r hr).Productive := (restrictToKept_isPreconditioned_productive H A hr).2
def rkD {W : Type*} [Fintype W] [DecidableEq W] {H : Skeleton W} {A : ∀ R, Finset (H.Production R)} {r : W} {hr : H.IsMaskProductive A r}
    (x) : (H.restrictToKept A r hr).Derivation x := someDerivation _ (rk_prod H A hr x)
theorem adm {V : Type*} [Fintype V] {G : Skeleton V} {s : V} (h : ∀ R, G.Reach s R) (hG : G.Productive) :
    G.IsAdmissibleGrammar s (fun _ _ => 1) := ⟨h, hG, fun _ _ _ => one_pos⟩
theorem zero_not (h : halt.IsShareVector (fun _ _ => 0)) : False := lt_irrefl _ (h.1 () ())
def conF {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (τ : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)) : G.Derivation s :=
  (𝒜.constrainedForget s hs τ).get (𝒜.constrainedForget_isSome_formed s hs τ)
theorem conF_h {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (τ) : 𝒜.constrainedForget s hs τ = some (conF 𝒜 s hs τ) := (Option.some_get _).symm
theorem mo {α : Type*} {s t : Finset α} {b : Prop} {x : α} (H : s = t ∧ b) (h : x ∈ t) : x ∈ s := H.1 ▸ h

/-! ### union -/
abbrev uG := Skeleton.unionGraph (fun _ : Unit => halt) (fun _ => ())
theorem uG_not : ¬ uG.IsShareVector (fun _ _ => 0) := fun h => by
  obtain ⟨p⟩ := uG.nonempty none
  exact lt_irrefl _ (h.1 none p)
/-! ### annealed rounds -/
theorem ar_m : ∃ m, AnnealedRoundExponentWitness.graph.IsShareVector m ∧ AnnealedRoundExponentWitness.graph.chart (fun _ _ => 1) m = AnnealedRoundExponentWitness.rowsBefore :=
  (AnnealedRoundExponentWitness.exists_isShareVector_chart_eq (charge_one _)).exists
def arD := AnnealedRoundExponentWitness.exists_observationData_univ.choose
theorem arD_h : ∀ i, (arD.obs i).carrier = Set.univ := AnnealedRoundExponentWitness.exists_observationData_univ.choose_spec.1
def arA : Fin arD.size → AnnealedRoundExponentWitness.graph.TreeAutomaton Unit := AnnealedRoundExponentWitness.exists_observationData_univ.choose_spec.2.choose
theorem arA_h : ∀ i, {τ | (arA i).IsAcceptedBy τ} = (arD.obs i).carrier := AnnealedRoundExponentWitness.exists_observationData_univ.choose_spec.2.choose_spec
abbrev dG := ReplicatingDivergenceWitness.divGraph
theorem e8 : (0 : ℝ) < 1/8 := by norm_num
theorem e8' : (1/8 : ℝ) < 1/4 := by norm_num
/-! ### the annotated siblings -/
abbrev aG := ChapterVII.annotatedSiblingReplicateGraph
open Classical in
def aQ : aG.ProdFun := fun x e =>
  if x.1 = 0 then (if ∃ v : ChapterVII.replicaPairValues 1, aG.mult x e ⟨1, v⟩ = 2 then 9 / 20 else 1 / 20)
  else (if (show Fin (![1, 2] x.1) from e.1).val = x.2.val then 9 / 10 else 1 / 10)
theorem aQ_0 (d : ∀ (j : ChapterVII.replicaPairValues 0) (e : aG.Production ⟨0, j⟩), Decidable (∃ v : ChapterVII.replicaPairValues 1, aG.mult ⟨0, j⟩ e ⟨1, v⟩ = 2))
    (j : ChapterVII.replicaPairValues 0) (e : aG.Production ⟨0, j⟩) :
    aQ ⟨0, j⟩ e = @ite _ (∃ v : ChapterVII.replicaPairValues 1, aG.mult ⟨0, j⟩ e ⟨1, v⟩ = 2) (d j e) (9 / 20) (1 / 20) := by
  unfold aQ; rw [if_pos rfl]; congr
theorem aQ_1 (v : ChapterVII.replicaPairValues 1) (e : aG.Production ⟨1, v⟩) :
    aQ ⟨1, v⟩ e = if ((show Fin 2 from e.1) : ℕ) = (v : ℕ) then 9 / 10 else 1 / 10 := by
  unfold aQ; rw [if_neg (show ¬ ((1 : Fin 2) = 0) by decide)]
/-- uniform rows on any finite grammar -/
def uni {V : Type*} [Fintype V] (G : Skeleton V) : G.ProdFun := fun R _ => 1 / (G.n R : ℝ)
theorem uni_p {V : Type*} [Fintype V] (G : Skeleton V) : G.IsProperLaw (uni G) := by
  refine ⟨fun R p => by unfold uni; positivity, fun R => ?_⟩
  have h : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Skeleton.n_ne_zero _ _)
  simp only [uni, Finset.sum_const, nsmul_eq_mul]
  change (G.n R : ℝ) * (1 / (G.n R : ℝ)) = 1
  exact mul_one_div_cancel h
/-! ### closed blocks -/
def stayStop : ChapterVII.stayGrammar.Derivation () := .node (show ChapterVII.stayGrammar.Production () from false) fun _ i => i.elim0
theorem stay_prod : ChapterVII.stayGrammar.Productive := fun _ => .step (show ChapterVII.stayGrammar.Production () from false) fun _ h => absurd rfl h
/-! ### component spread -/
abbrev cG := ChapterVII.componentSpreadGrammar.duplicate 1 (Fin 2) ChapterVII.componentSpreadRefFeat ChapterVII.componentSpreadSelfFeat
theorem dup_pos {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {A : V} {F : Type*} [Fintype F] [DecidableEq F]
    {fo : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F}
    {fs : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F} {R' : SplitGrammar.SplitRule V A F}
    {p : G.Production (forgetCopies A F R')} {S' : SplitGrammar.SplitRule V A F} (h : Nonempty {x // dupLab G A fo fs R' p x = S'}) :
    (G.duplicate A F fo fs).mult R' p S' ≠ 0 := by
  intro h0
  simp only [Skeleton.duplicate] at h0
  exact (Fintype.card_eq_zero_iff.1 h0).elim h.some
theorem cs_reach : cG.Reach (Skeleton.dupStart 1 (Fin 2) (show (0 : Fin 2) ≠ 1 by decide)) (Sum.inr 0) := by
  refine cG.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show cG.Production (Skeleton.dupStart 1 (Fin 2) (show (0 : Fin 2) ≠ 1 by decide)) from (0 : Fin 2)) ?_
  have h : Nonempty {x : Σ S : Fin 2, Fin (ChapterVII.componentSpreadGrammar.mult 0 (0 : Fin 2) S) //
      dupLab ChapterVII.componentSpreadGrammar 1 ChapterVII.componentSpreadRefFeat ChapterVII.componentSpreadSelfFeat (Skeleton.dupStart 1 (Fin 2) (show (0 : Fin 2) ≠ 1 by decide)) (0 : Fin 2) x = Sum.inr 0} :=
    ⟨⟨⟨1, (0 : Fin 2)⟩, rfl⟩⟩
  exact dup_pos h
def csR : ↥(cG.reachSet (Skeleton.dupStart 1 (Fin 2) (show (0 : Fin 2) ≠ 1 by decide))) := ⟨Sum.inr 0, (cG.mem_reachSet).2 cs_reach⟩
theorem csR_ne : csR ≠ cG.reachStart (Skeleton.dupStart 1 (Fin 2) (show (0 : Fin 2) ≠ 1 by decide)) := fun h => by
  have := congrArg Subtype.val h
  exact absurd this (by simp [csR, Skeleton.reachStart, Skeleton.dupStart])
/-! ### the one-rule cycle -/
theorem cyc_prod : ChapterVII.cycleGraph.Productive := fun _ => .step (show ChapterVII.cycleGraph.Production _ from (1 : Fin 2)) fun _ h => absurd rfl h
theorem fin1_reach {G : Skeleton (Fin 1)} (R : Fin 1) : G.Reach 0 R := by rw [Subsingleton.elim R 0]; exact CountFlow.UsedReaches.refl
theorem cyc_adm : ChapterVII.cycleGraph.IsAdmissibleGrammar 0 (fun _ _ => 1) := adm fin1_reach cyc_prod
/-! ### the depth limit on `s → ⟨s⟩ | a` -/
def dkM (S : ChapterVII.depthKeepGrammar.ProdFun) : (ChapterVII.depthKeepGrammar.growGrammar () 2 DepthKeepWitness.graph_not_isGrowRefused).ProdFun :=
  fun x e => if x.1.2 = (0 : Fin 2) then S x.1.1 (ChapterVII.depthKeepGrammar.depthForgetProduction e.1) else 1
theorem rec_del {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {K : ∀ R, Finset (G.Production R)} {s : V} {hs : G.IsMaskProductive K s} (x)
    (d : (ChangeRecord.keptRestrictionRecord G K s hs).prods.Del x) : 0 < (ChangeRecord.keptRestrictionShareRecord G K s hs (fun _ _ => 1)).prods.deleted x d := by
  cases x with
  | inl R => exact one_pos
  | inr R => exact nomatch d
theorem rec_tot {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {K : ∀ R, Finset (G.Production R)} {s : V} {hs : G.IsMaskProductive K s} (x) :
    0 < (ChangeRecord.keptRestrictionShareRecord G K s hs (fun _ _ => 1)).prods.survivorTotal x := by
  cases x with
  | inl R =>
    obtain ⟨q⟩ := (G.restrictToKept K s hs).nonempty R
    exact Finset.sum_pos (fun _ _ => one_pos) ⟨q, Finset.mem_univ q⟩
  | inr R =>
    obtain ⟨q⟩ := G.nonempty R.1
    exact Finset.sum_pos (fun _ _ => one_pos) ⟨q, Finset.mem_univ q⟩
def exX {a c : Prop} {α : Type*} {β : α → Type*} {P : ∀ x, β x → Prop} (H : a ∧ (∃ x, ∃ d, P x d) ∧ c) : α := H.2.1.choose
def exD {a c : Prop} {α : Type*} {β : α → Type*} {P : ∀ x, β x → Prop} (H : a ∧ (∃ x, ∃ d, P x d) ∧ c) : β (exX H) := H.2.1.choose_spec.choose
/-! ### two leaves -/
def m13 : dG.ProdFun := fun _ p => if p = (0 : Fin 2) then 1/2 else 3/2
theorem m13_h : dG.IsShareVector m13 := by
  refine ⟨fun R p => by unfold m13; split_ifs <;> norm_num, fun R => ?_⟩
  change ∑ p : Fin 2, m13 R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
  rw [Fin.sum_univ_two]; norm_num [m13]
theorem m13_ne : (fun _ _ => 1 : dG.ProdFun) ≠ m13 := fun h => by
  have := congrFun (congrFun h ()) (0 : Fin 2); norm_num [m13] at this
def dB : dG.BodyAssignment Unit where
  body _ := ⟨[.token ()], fun x => (Nat.not_lt_zero _ x.2.isLt).elim, List.Pairwise.nil⟩
/-! ### window odds -/
def wm := WindowOwnOddsWitness.exists_chart_unitCharge_eq_sizeTiltRows_half.choose
theorem wm_h : DiversityDivergence.doubleStayExitGraph.IsShareVector wm := WindowOwnOddsWitness.exists_chart_unitCharge_eq_sizeTiltRows_half.choose_spec.1
theorem wm_c : DiversityDivergence.doubleStayExitGraph.chart DiversityDivergence.doubleStayExitGraph.unitCharge wm = DiversityDivergence.doubleStayExitGraph.sizeTiltRows (fun _ _ => 1 / 2) (4 / 5) :=
  WindowOwnOddsWitness.exists_chart_unitCharge_eq_sizeTiltRows_half.choose_spec.2
/-! ### factoring -/
theorem two_ne {G : Skeleton Unit} (h : G.n () = 2) (p : G.Production ()) : ∃ e, e ≠ p := by
  haveI : Nontrivial (G.Production ()) := Fintype.one_lt_card_iff_nontrivial.1 (by change 1 < G.n (); rw [h]; norm_num)
  exact exists_ne p
theorem fac {a b c d e g : Prop} {G : Skeleton Unit} (H : a ∧ b ∧ c ∧ d ∧ e ∧ G.n () = 2 ∧ g) : G.n () = 2 := H.2.2.2.2.2.1
/-! ### admissible witness grammars -/
theorem id_prod : ChapterVII.idGraph.Productive := by
  have h1 : ChapterVII.idGraph.IsProductive 1 := .step (show ChapterVII.idGraph.Production 1 from (0 : Fin 2)) fun S h => absurd h (by simp [ChapterVII.idGraph])
  have h2 : ChapterVII.idGraph.IsProductive 2 := .step (show ChapterVII.idGraph.Production 2 from (0 : Fin 2)) fun S h => absurd h (by simp [ChapterVII.idGraph])
  intro R
  fin_cases R
  · refine .step (show ChapterVII.idGraph.Production 0 from (0 : Fin 3)) fun S h => ?_
    fin_cases S
    · exact absurd h (by decide)
    · exact h1
    · exact h2
  · exact h1
  · exact h2
theorem id_adm : ChapterVII.idGraph.IsAdmissibleGrammar 0 (fun _ _ => 1) := adm (fun R => by
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact ChapterVII.idGraph.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show ChapterVII.idGraph.Production 0 from (0 : Fin 3)) (by decide)
  · exact ChapterVII.idGraph.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show ChapterVII.idGraph.Production 0 from (0 : Fin 3)) (by decide)) id_prod
theorem rl_adm : ReachLabelWitness.graph.IsAdmissibleGrammar true (fun _ _ => 1) := adm (fun R => by
  cases R
  · exact ReachLabelWitness.reach_true_false
  · exact CountFlow.UsedReaches.refl) fun R => by
  cases R
  · exact .step ReachLabelWitness.pR fun S h => absurd rfl h
  · exact .step ReachLabelWitness.pTerm fun S h => absurd rfl h
abbrev yG := ChapterVII.yieldGraph
theorem y_prod : yG.Productive := by
  have h1 : yG.IsProductive 1 := .step (show yG.Production 1 from (0 : Fin 2)) fun S h => absurd h (by revert S; decide)
  have h2 : yG.IsProductive 2 := .step (show yG.Production 2 from (0 : Fin 1)) fun S h => absurd h (by revert S; decide)
  intro R
  fin_cases R
  · refine .step (show yG.Production 0 from (0 : Fin 2)) fun S h => ?_
    fin_cases S
    · exact absurd h (by decide)
    · exact h1
    · exact h2
  · exact h1
  · exact h2
theorem y_adm : yG.IsAdmissibleGrammar 0 (fun _ _ => 1) := adm (fun R => by
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact yG.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show yG.Production 0 from (0 : Fin 2)) (by decide)
  · exact yG.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl (show yG.Production 0 from (1 : Fin 2)) (by decide)) y_prod
theorem gated {V : Type*} [Fintype V] {G : Skeleton V} (h : G.Productive) : G.IsGatedClosedShare (fun _ _ => 1) :=
  .of_pos h (fun _ _ => one_pos) (share_one G).2
abbrev sG := SpanFormWitness.grammar
theorem s_prod : sG.Productive := fun _ => .step (show sG.Production _ from (1 : Fin 2)) fun _ h => absurd rfl h
theorem s_adm : sG.IsAdmissibleGrammar 0 (fun _ _ => 1) := adm fin1_reach s_prod
def sP (i : Fin 2) : ℝ := sG.chart (fun _ _ => 1) (fun _ _ => 1) 0 i
theorem sP_pos (i : Fin 2) : 0 < sP i := (ChargedChartBijection.chart_mem s_prod (charge_one _) (share_one _)).2.1 0 i
def sx : ℝ := 1 / (4 * sP 0 * sP 1)
theorem sx_0 : 0 ≤ sx := by have := sP_pos 0; have := sP_pos 1; unfold sx; positivity
theorem sx_1 : 4 * sP 0 * sP 1 * sx = 1 := by have := sP_pos 0; have := sP_pos 1; unfold sx; field_simp
theorem sx_2 : 1 < 4 * sP 0 * sP 1 * (2 * sx) := by nlinarith [sx_1]
theorem sx_3 : 0 ≤ 2 * sx := by linarith [sx_0]
/-! ### the annotated chain -/
abbrev rG := ReplicatingDuplication.replicateGraph ReplicatingWitnesses.replicaChainGraph ReplicatingWitnesses.replicaChainValues
def rm : rG.ProdFun := fun x e => if x.1 = 0 then (if (show Fin 2 from e.1) = 0 then 3/4 else 5/4) else 1
def rc : ReplicatingDuplication.ValueTuple ReplicatingWitnesses.replicaChainGraph ReplicatingWitnesses.replicaChainValues (R := 0) (0 : Fin 2) := fun _ => ⟨0, Nat.succ_pos _⟩
def rc' : ReplicatingDuplication.ValueTuple ReplicatingWitnesses.replicaChainGraph ReplicatingWitnesses.replicaChainValues (R := 0) (1 : Fin 2) := fun _ => ⟨0, Nat.succ_pos _⟩
def rE : rG.Production ⟨0, 0⟩ ≃ Fin 2 where
  toFun e := e.1
  invFun p := ⟨p, fun _ => ⟨0, Nat.succ_pos _⟩⟩
  left_inv := by rintro ⟨p, c⟩; exact Sigma.ext rfl (heq_of_eq (ShareRowWitnesses.tuple_eq p _ c))
  right_inv _ := rfl
theorem rsum (f : rG.Production ⟨0, 0⟩ → ℝ) : ∑ e, f e = f ⟨(0 : Fin 2), rc⟩ + f ⟨(1 : Fin 2), rc'⟩ :=
  (rE.symm.sum_comp f).symm.trans (Fin.sum_univ_two _)
theorem rm_h : rG.IsShareVector rm := by
  refine ⟨fun x e => by unfold rm; split_ifs <;> norm_num, ?_⟩
  rintro ⟨R, j⟩
  by_cases h : R = 0
  · subst h
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hn : (rG.n ⟨0, 0⟩ : ℝ) = 2 := by exact_mod_cast (Fintype.card_congr rE).trans (Fintype.card_fin 2)
    rw [hn, rsum]; norm_num [rm]
  · have : ∀ e, rm ⟨R, j⟩ e = 1 := fun e => if_neg h
    simp only [this]; simp [Skeleton.n]
theorem rm_c : rG.diversityRows rG.diversityExportVector rm ⟨0, 0⟩ ⟨(0 : Fin 2), rc⟩ = 3 / 4 := by
  have hG' := ReplicatingDerivationCount.productive_replicate _ ReplicatingWitnesses.replicaChainValues ReplicatingWitnesses.chain_productive
  have hsum := ((diversityRows_isProperLaw_and_summable _ hG' (rG).diversityExportVector_pos rm_h).1).2 ⟨0, 0⟩
  have h1 := diversityRows_eq_of_isExit (G := rG) (rG).diversityExportVector rm (ShareRowWitnesses.isExit_start ⟨(1 : Fin 2), rc'⟩)
  have h0 := diversityRows_eq_of_isExit (G := rG) (rG).diversityExportVector rm (ShareRowWitnesses.isExit_start ⟨(0 : Fin 2), rc⟩)
  rw [ShareRowWitnesses.below_replica_one, mul_one] at h1
  rw [ProdCorrespondence.replicaChain_below_replica] at h0
  have e0 : rm ⟨0, 0⟩ ⟨(0 : Fin 2), rc⟩ = 3/4 := by norm_num [rm]
  have e1 : rm ⟨0, 0⟩ ⟨(1 : Fin 2), rc'⟩ = 5/4 := by norm_num [rm]
  rw [e1] at h1
  rw [e0] at h0
  have hs := (rsum _).symm.trans hsum
  rw [h1] at hs
  have h0' := h0
  rw [h0] at hs
  refine h0.trans ?_
  ring_nf at hs ⊢
  linarith
/-! ### the pair of letters -/
abbrev yp := ChapterVII.yieldAutomatonPairGraph
def yb : yp.Derivation 0 := .node (show yp.Production 0 from (2 : Fin 4)) fun _ i => (Nat.not_lt_zero _ i.isLt).elim
def yc : yp.Derivation 0 := .node (show yp.Production 0 from (3 : Fin 4)) fun _ i => (Nat.not_lt_zero _ i.isLt).elim
theorem ybc : (ChapterVII.fullChecker 2).effect (ChapterVII.yieldAutomatonPairBody.yield yb) ≠ (ChapterVII.fullChecker 2).effect (ChapterVII.yieldAutomatonPairBody.yield yc) := fun h => by
  have h1 : ChapterVII.yieldAutomatonPairBody.yield yb = ['b'] := rfl
  have h2 : ChapterVII.yieldAutomatonPairBody.yield yc = ['c'] := rfl
  rw [h1, h2] at h
  exact absurd (congrFun h 0) (by decide)
/-! ### the letter -/
theorem yl : ∃ τ : yG.Derivation 0, ChapterVII.yieldGraphLetterBody.yield τ = ['a'] := by
  obtain ⟨τ₁, τ₂, -, h, -⟩ := YieldAutomatonWitness.letter_tempered_theory
  have : τ₁ ∈ ChapterVII.yieldGraphLetterBody.stringObs 0 ['a'] := by
    change τ₁ ∈ _ at *
    exact h.symm ▸ Or.inl rfl
  exact ⟨τ₁, this⟩
theorem yl_acc : ((TokenChecker.sentenceChecker ['a']).yieldAutomaton ChapterVII.yieldGraphLetterBody).IsAcceptedBy yl.choose :=
  (TokenChecker.isAcceptedBy_yieldAutomaton_iff_accepts _ _ _).2 ((TokenChecker.sentenceChecker_accepts_iff _ _).2 yl.choose_spec)
theorem yt {a c : Prop} {α : Type*} {S : Set α} {x y : α} (H : a ∧ S = {x, y} ∧ c) : x ∈ S := by rw [H.2.1]; exact Or.inl rfl

def edT : ((ChapterVII.stayGrammar.heightAutomaton 2).constrainedGrammar () DepthLimitWitness.not_isConstrainRefused_heightAutomaton_two).Derivation
    ((ChapterVII.stayGrammar.heightAutomaton 2).constrainedStart () DepthLimitWitness.not_isConstrainRefused_heightAutomaton_two) := rkD _

end
end HY.Store.A8
