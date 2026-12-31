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
/- StoreC1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.C1
noncomputable section
open PricedGrammars.Book
/-! ### worlds of Chapter V: one derivation; one self loop; branch or halt -/
abbrev rs := RigidSelfLoopWitness.skeleton
abbrev bh := branchOrHalt
theorem rs_g : rs.Productive := RigidSelfLoopWitness.skeleton_productive
theorem ck : StageClock.IsSlackCheckpoints checkpoints 1 := checkpoints_slack
theorem stop0 {i : ℕ} {q : Prop} (h : i < 0) : q := absurd h (Nat.not_lt_zero i)
def hP : ProbabilityMeasure (halt.Derivation ()) := A6.pm haltRows_proper haltRows_subcritical ()
theorem hu1 (μ ν : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν :=
  (halt_prob_eq μ).trans (halt_prob_eq ν).symm
instance hfi : Finite (halt.Derivation ()) := haveI : Subsingleton (halt.Derivation ()) := ⟨fun a b => (halt_deriv_eq a).trans (halt_deriv_eq b).symm⟩; inferInstance
theorem st_proper : halt.IsProperLaw (halt.sizeTiltRows halt.unitCharge 1) :=
  Skeleton.isProperLaw_sizeTiltRows (fun _ _ => zero_le_one) zero_le_one (fun R => by
    have : ENNReal.ofReal 1 < halt.sizeWall halt.unitCharge R := by
      rw [Skeleton.sizeWall_eq_top_of_finite hfi]; exact ENNReal.ofReal_lt_top
    exact Skeleton.sizeTransform_ne_top_of_lt_sizeWall this) (fun R => (BranchingGap.sizeTransform_pos (fun _ => .step () fun _ h => absurd rfl h) (fun _ _ => one_pos) one_pos R).ne')
theorem st_sub : halt.IsSubcriticalLaw (halt.sizeTiltRows halt.unitCharge 1) :=
  A6.sub_of st_proper (fun _ => 1) (fun _ => zero_le_one) (fun R => le_of_eq (by simp))
theorem st_w : ENNReal.ofReal 1 < halt.sizeWall halt.unitCharge () := by
  rw [Skeleton.sizeWall_eq_top_of_finite hfi]; exact ENNReal.ofReal_lt_top
def sP : ProbabilityMeasure (halt.Derivation ()) := A6.pm st_proper st_sub ()
/-- one derivation per size -/
theorem nct {R : Unit} (c : ∀ U, Fin (rs.mult R true U) → rs.Derivation U) : DerivationLaw.nodeCount (Skeleton.Derivation.node (G := rs) (R := R) true c) = 1 + DerivationLaw.nodeCount (c () (0 : Fin 1)) :=
  (DerivationLaw.nodeCount_node (G := rs) (R := R) true c).trans (congrArg (1 + ·) ((Fintype.sum_sigma _).trans ((Fintype.sum_unique _).trans (Fin.sum_univ_one (fun i : Fin 1 => DerivationLaw.nodeCount (c () i))))))
theorem ncf {R : Unit} (c : ∀ U, Fin (rs.mult R false U) → rs.Derivation U) : DerivationLaw.nodeCount (Skeleton.Derivation.node (G := rs) (R := R) false c) = 1 + 0 :=
  (DerivationLaw.nodeCount_node (G := rs) (R := R) false c).trans (congrArg (1 + ·) ((Fintype.sum_sigma _).trans ((Fintype.sum_unique _).trans (Fin.sum_univ_zero (fun i : Fin 0 => DerivationLaw.nodeCount (c () i))))))
theorem ncp : ∀ {R : Unit} (τ : rs.Derivation R), 0 < DerivationLaw.nodeCount τ
  | _, .node true c => by rw [nct]; omega
  | _, .node false c => by rw [ncf]; omega
theorem rs_inj : ∀ {R : Unit} (τ τ' : rs.Derivation R), DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ' → τ = τ'
  | _, .node true ch, .node true ch', h => by
      have h1 := rs_inj (ch () (0 : Fin 1)) (ch' () (0 : Fin 1)) (by rw [nct, nct] at h; omega)
      have : ch = ch' := by
        funext U i; cases U
        have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst this; exact h1
      rw [this]
  | _, .node false ch, .node false ch', _ => by
      have : ch = ch' := by funext U i; exact (show Fin 0 from i).elim0
      rw [this]
  | _, .node true ch, .node false ch', h => by rw [nct, ncf] at h; have := ncp (ch () (0 : Fin 1)); omega
  | _, .node false ch, .node true ch', h => by rw [nct, ncf] at h; have := ncp (ch' () (0 : Fin 1)); omega
theorem rs_prob {R : Unit} (τ : rs.Derivation R) : τ.prob B8.lh = (1/2 : ℝ) ^ DerivationLaw.nodeCount τ := by
  have e : B8.lh = fun T q => (1/2 : ℝ) * (fun _ _ => (1:ℝ) : rs.ProdFun) T q := by
    funext T q; cases q <;> norm_num [B8.lh, StayExitInference.law]
  rw [e, Skeleton.Derivation.prob_const_mul, Skeleton.Derivation.prob_one, mul_one]
theorem rs_anti {R : Unit} (τ τ' : rs.Derivation R) (h : DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount τ') : τ'.prob B8.lh ≤ τ.prob B8.lh := by
  rw [rs_prob, rs_prob]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem rs_cnt (n : ℕ) : DerivationSizeCount.exactCount rs () n ≤ 1 := by
  haveI : Subsingleton {τ : rs.Derivation () // DerivationLaw.nodeCount τ = n} := ⟨fun a b => Subtype.ext (rs_inj _ _ (a.2.trans b.2.symm))⟩
  exact Finite.card_le_one_iff_subsingleton.2 this
theorem rs_few (K : ℕ) : (Nat.card {τ : rs.Derivation () // DerivationLaw.nodeCount τ < K} : ℝ) ≤ 1 * (K:ℝ) ^ 1 := by
  rw [one_mul, pow_one]
  have : Nat.card {τ : rs.Derivation () // DerivationLaw.nodeCount τ < K} ≤ Nat.card (Fin K) :=
    Nat.card_le_card_of_injective (fun τ => (⟨DerivationLaw.nodeCount τ.1, τ.2⟩ : Fin K)) fun a b h => Subtype.ext (rs_inj _ _ (Fin.mk.inj_iff.1 h))
  rw [Nat.card_fin] at this; exact_mod_cast this
theorem dcs {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} : s ∈ Condensation.downClosure G s := (Condensation.mem_downClosure G s s).2 (.inl rfl)
theorem rs_loop : ¬ IsAcyclicComponent rs () := fun h => h.2 ⟨true, one_ne_zero⟩
theorem rs_cyc : ¬ IsAcyclicBelow rs () := fun h => rs_loop (h () dcs)
def rP : ProbabilityMeasure (rs.Derivation ()) := A6.pm B8.lh_h.1 B8.lh_h.2.2 ()
theorem rP_s (τ : rs.Derivation ()) : (rP : Measure (rs.Derivation ())) {τ} = ENNReal.ofReal (τ.prob B8.lh) :=
  RootConditioning.derivationMeasure_singleton rs B8.lh_h.1 B8.lh_h.2.2 τ
theorem rs_within {n : ℕ} (τ : rs.Derivation ()) (h : DerivationLaw.nodeCount τ = n) : rs.withinSizeProb B8.lh () n τ = 1 := by
  have hp : 0 < τ.prob B8.lh := by rw [rs_prob]; positivity
  have : rs.strataSum B8.lh () n 1 = ENNReal.ofReal (τ.prob B8.lh) := by
    unfold Skeleton.strataSum
    rw [tsum_eq_single τ fun σ hσ => if_neg fun h' => hσ (rs_inj _ _ (h'.trans h.symm)), if_pos h, ENNReal.rpow_one]
  unfold Skeleton.withinSizeProb
  rw [this, ENNReal.div_self (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top]
theorem rs_heavy (n : ℕ) (h : 0 < rs.strataSum B8.lh () n 1) (θ : ℝ) (hθ : θ ≤ 1) : 1 ≤ rs.heavyMass B8.lh () n θ := by
  obtain ⟨τ, hτ⟩ : ∃ τ : rs.Derivation (), DerivationLaw.nodeCount τ = n := by
    by_contra hc; push Not at hc
    refine h.ne' ?_
    unfold Skeleton.strataSum
    exact ENNReal.tsum_eq_zero.2 fun τ => if_neg (hc τ)
  unfold Skeleton.heavyMass
  refine le_trans ?_ (ENNReal.le_tsum τ)
  rw [if_pos ⟨hτ, by rw [rs_within τ hτ]; exact (ENNReal.ofReal_le_ofReal hθ).trans_eq ENNReal.ofReal_one⟩, rs_within τ hτ]
theorem hv1 (n : ℕ) (h : 0 < rs.strataSum B8.lh () n 1) : ENNReal.ofReal 1 ≤ rs.heavyMass B8.lh () n 1 := by
  rw [ENNReal.ofReal_one]; exact rs_heavy n h 1 le_rfl
theorem hv0 (n : ℕ) (h : 0 < rs.strataSum B8.lh () n 1) : 0 < rs.heavyMass B8.lh () n 0 := one_pos.trans_le (rs_heavy n h 0 zero_le_one)
def dh : ℝ := 1 * (Real.exp 1 - 1) / (8 * Real.exp 1) / 2
theorem dh_p : 0 < 1 * (Real.exp 1 - 1) / (8 * Real.exp 1) := by
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); have : 0 < Real.exp 1 - 1 := by linarith
  positivity
/-! ### branch or halt: spread -/
theorem bh_nr (C : Finset Unit) (h : C ∈ cycComponents bh) : ¬ IsRigid bh C := fun hr => by
  have h1 := (hr.2.1 () (by rw [B8.bh_univ C h]; exact Finset.mem_univ _)).2 () (Condensation.mem_component_self _ _) (0 : Fin 2)
  have h2 : Condensation.stayMult bh () (0 : Fin 2) = 2 := by
    unfold Condensation.stayMult
    rw [boom_component]; rfl
  rw [h2] at h1; omega
theorem bh_ex : ∃ C ∈ cycComponents bh, ChapterV.ReachesSet bh () C ∧ ¬ IsRigid bh C :=
  ⟨Finset.univ, boom_mem_cyc, ⟨(), Finset.mem_univ _, dcs⟩, bh_nr _ boom_mem_cyc⟩
def bQ : bh.ProdFun := bh.chart bh.unitCharge (bh.boltzmannShares ())
theorem bQ_l : bh.IsProperLaw bQ ∧ bh.IsPositiveLaw bQ ∧ bh.IsSubcriticalLaw bQ :=
  bh.chart_boltzmannShares_laws branchOrHalt_productive (boom_preconditioned ())
def bP : ProbabilityMeasure (bh.Derivation ()) := A6.pm bQ_l.1 bQ_l.2.2 ()
theorem bh_cyc : ¬ IsAcyclicBelow bh () := fun h => (h () dcs).2 B8.bh_loop
theorem bg : 0 < bh.orderOneGap bQ () :=
  bh.orderOneGap_pos_of_forall_not_isRigid branchOrHalt_productive bQ_l.1 bQ_l.2.1 bQ_l.2.2 bh_cyc fun C hC _ => bh_nr C hC
abbrev spr := ChapterV.exists_spread_of_orderOneGap_pos bh () branchOrHalt_productive bQ bQ_l.1 bQ_l.2.1 bQ_l.2.2 bP rfl bg
theorem spr1 : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
    (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X * (bP : Measure (bh.Derivation ())) {τ} ≤ (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n})) ∧ (n:ℝ) ≤ a * Real.log X + b := by
  obtain ⟨a, b, -, h⟩ := spr
  exact ⟨a, b, fun X hX => by obtain ⟨n, h1, h2, -, h3⟩ := h X hX; exact ⟨n, h1, h2, h3⟩⟩
theorem spr2 : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
    (bP : Measure (bh.Derivation ())) {τ | DerivationLaw.nodeCount τ = n ∧ (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) < ENNReal.ofReal X * (bP : Measure (bh.Derivation ())) {τ}} ≤ ENNReal.ofReal 0 * (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ∧ (n:ℝ) ≤ a * Real.log X + b := by
  obtain ⟨a, b, h⟩ := spr1
  refine ⟨a, b, fun X hX => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := h X hX
  refine ⟨n, h1, ?_, h3⟩
  rw [show {τ | DerivationLaw.nodeCount τ = n ∧ (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) < ENNReal.ofReal X * (bP : Measure (bh.Derivation ())) {τ}} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun τ hτ => (h2 τ hτ.1).not_gt hτ.2]
  simp
theorem spr3 : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
    (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n} ∩ ∅) ≤ ENNReal.ofReal 0 * (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
    (∀ τ, DerivationLaw.nodeCount τ = n → τ ∉ (∅ : Set (bh.Derivation ())) → ENNReal.ofReal X * (bP : Measure (bh.Derivation ())) {τ} ≤ (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n})) ∧ (n:ℝ) ≤ a * Real.log X + b := by
  obtain ⟨a, b, h⟩ := spr1
  refine ⟨a, b, fun X hX => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := h X hX
  exact ⟨n, h1, by simp, fun τ hτ _ => h2 τ hτ, h3⟩
theorem win : ∃ g : ℝ → ℝ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset ℕ, S.Nonempty ∧ (∀ n ∈ S, (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧ (n:ℝ) ≤ g X) ∧
    ∀ τ : bh.Derivation (), DerivationLaw.nodeCount τ ∈ S → ENNReal.ofReal X * (bP : Measure (bh.Derivation ())) {τ} ≤ (S.card : ℝ≥0∞) * (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {DerivationLaw.nodeCount τ}) := by
  obtain ⟨a, b, h⟩ := spr1
  refine ⟨fun X => a * Real.log X + b, fun X hX => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := h X hX
  refine ⟨{n}, Finset.singleton_nonempty _, fun k hk => by rw [Finset.mem_singleton.1 hk]; exact ⟨h1, h3⟩, fun τ hτ => ?_⟩
  have e := Finset.mem_singleton.1 hτ
  rw [e]; simpa using h2 τ e
theorem bnd {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι : Type} (F : Occupancy.DrawFamily T ι) (m : ℕ) : (Ramp.exactMeasure : RepeatMeasure T).bound F m ≤ 1 := le_rfl
theorem mlog : ∃ A : ℝ, ∀ᶠ i : ℕ in atTop, ChapterV.lawMeanSize bh () (CappedRamp.stageLaws CappedRamp.RatioCap.size bP DerivationLaw.nodeCount Ramp.exactMeasure (1/2) 1 checkpoints (StageClock.stageOf checkpoints i)) ≤ ENNReal.ofReal (A * Real.log i) := by
  obtain ⟨C, hC, h⟩ := ChapterV.size_orderOneGap_sweep_log_upper bh () branchOrHalt_productive bQ bQ_l.1 bQ_l.2.1 bQ_l.2.2 bP rfl Ramp.exactMeasure bg (1/2) (by norm_num) (by norm_num) 1 one_pos
  refine ⟨C * 2, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h checkpoints 1 ck), eventually_ge_atTop 2] with i hi h2
  refine (hi i (Nat.lt_succ_self i)).2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2' : (2:ℝ) ≤ i := by exact_mod_cast h2
  have : Real.log ((i + 1 : ℕ) : ℝ) ≤ 2 * Real.log i := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; norm_num; nlinarith
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC.le
theorem sp4 : ∃ n : ℕ, (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
    (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal 4 * (bP : Measure (bh.Derivation ())) {τ} ≤ (bP : Measure (bh.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n})) := by
  obtain ⟨a, b, h⟩ := spr1
  obtain ⟨n, h1, h2, -⟩ := h 4 (by norm_num)
  exact ⟨n, h1, h2⟩
def eF (T : Type*) [MeasurableSpace T] : Occupancy.DrawFamily T Unit := ⟨∅, fun _ => 0, fun _ => 0⟩
theorem eF_c (T : Type*) [MeasurableSpace T] : (eF T).drawCount = 0 := rfl
theorem eF_t {T : Type*} [MeasurableSpace T] (R : RepeatMeasure T) : R.total (eF T) = 0 := by
  unfold RepeatMeasure.total
  rw [show (eF T).lawProfile = 0 from rfl, R.histTotal_zero]
theorem eF_p {T : Type*} [MeasurableSpace T] {q : Prop} {k : Unit} (h : k ∈ (eF T).stages) : q := absurd h (Finset.notMem_empty k)
/-! ### first stage: a budget at half the base's collision reading -/
theorem es0 {T : Type*} [MeasurableSpace T] (N : ℕ → ℕ) (law law' : ℕ → ProbabilityMeasure T) : StageClock.earlierStages N law 0 = StageClock.earlierStages N law' 0 := by
  unfold StageClock.earlierStages
  congr 1; funext i; exact i.elim0
abbrev F0 : Occupancy.DrawFamily (rs.Derivation ()) (Fin 0) := StageClock.earlierStages checkpoints (fun _ => rP) 0
abbrev n0 : ℕ := StageClock.stageDrawCount checkpoints (checkpoints (0 + 1)) 0
abbrev cR : RepeatMeasure (rs.Derivation ()) := Ramp.collisionMeasure
theorem F0_p : ∀ k ∈ F0.stages, IsProbabilityMeasure (F0.law k) := fun k _ => k.elim0
theorem n0_2 : 2 ≤ n0 := ck.two_le_stageDrawCount 0
theorem rd_pos : 0 < cR.reading F0 (rP : Measure (rs.Derivation ())) n0 := by
  rw [cR.reading_eq F0_p]
  have h2 : (2:ℝ) ≤ n0 := by exact_mod_cast n0_2
  have hs : 0 < cR.stagePart F0 n0 (rP : Measure (rs.Derivation ())) := by
    rw [Ramp.stagePart_collisionMeasure F0_p]
    have h1 : 0 < ((n0 - 1 : ℕ) : ℝ) := by have := n0_2; exact_mod_cast (by omega : 0 < n0 - 1)
    have h3 : 0 < (Occupancy.crossCollisionMass (rP : Measure (rs.Derivation ())) rP).toReal := by
      refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (Occupancy.crossCollisionMass_le_one _ _))
      have τ : rs.Derivation () := B8.rT0
      have hp : (rP : Measure (rs.Derivation ())) {τ} ≠ 0 := by
        rw [rP_s]; exact (ENNReal.ofReal_pos.2 (by rw [rs_prob]; positivity)).ne'
      exact ((pos_iff_ne_zero.2 (mul_ne_zero hp hp)).trans_le (ENNReal.le_tsum (f := fun τ => (rP : Measure (rs.Derivation ())) {τ} * (rP : Measure (rs.Derivation ())) {τ}) τ)).ne'
    have h4 : (0:ℝ) ≤ ∑ k ∈ F0.stages, (F0.count k : ℝ) * (Occupancy.crossCollisionMass (F0.law k) (rP : Measure (rs.Derivation ()))).toReal := Finset.sum_nonneg fun k _ => by positivity
    have := mul_pos h1 h3; linarith
  have h5 := cR.total_nonneg F0_p
  have : (0:ℝ) < n0 := by linarith
  have h6 : (0:ℝ) ≤ F0.drawCount := Nat.cast_nonneg _
  have := mul_pos this hs
  exact div_pos (by linarith) (by linarith)
def d0 : ℝ := cR.reading F0 (rP : Measure (rs.Derivation ())) n0 / 2
theorem d0_p : 0 < d0 := half_pos rd_pos
theorem d0_l : d0 < cR.reading F0 (rP : Measure (rs.Derivation ())) n0 := half_lt_self rd_pos
theorem str_pos : 0 < ChapterV.sweepStrength rs () rP cR d0 1 checkpoints 0 := by
  rw [pos_iff_ne_zero]
  intro h
  have h' := (Ramp.leastStrength_eq_zero_iff _ _ _ _ (fun k _ => k.elim0) (ck.stageDrawCount_pos 0)).1 h
  rw [es0 checkpoints _ (fun _ => rP)] at h'
  exact h'.not_gt d0_l
abbrev bud := ChapterV.ratioCap_budget_sweep_of_derivations rs () rs_g B8.lh B8.lh_h.1 B8.lh_h.2.1 B8.lh_h.2.2 rP rfl cR checkpoints 1 ck (fun _ => rP) 0 _ rfl _ rfl d0 d0_p
theorem nst : ∃ Q : Measure (rs.Derivation ()), ClassInvariantLaw.IsMember (rP : Measure (rs.Derivation ())) (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount ⊤) Q ∧
    ChapterV.sweepReading rs () rP cR d0 1 checkpoints (0 + 1) Q ≤ d0 := by
  obtain ⟨Q, h1, h2⟩ := (bud.2 1 one_pos rs_cyc 1).2.1
  exact ⟨Q, h1, h2.le⟩
theorem cut0 : ∃ J : ℕ, ∃ Q : Measure (rs.Derivation ()), ClassInvariantLaw.IsMember (rP : Measure (rs.Derivation ())) (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J) Q ∧ cR.reading F0 Q n0 < d0 :=
  ((bud.1 fun _ h => stop0 h).2.2 rs_cyc).2.exists
def J0 : ℕ := cut0.choose
theorem frt (J : ℕ) : (Set.range (ClassInvariantLaw.truncatedSize (DerivationLaw.nodeCount : rs.Derivation () → ℕ) J)).Finite := ClassInvariantLaw.finite_range_truncatedSize _ _
abbrev ls : ℝ≥0∞ := Ramp.leastStrength rP DerivationLaw.nodeCount (J0 : ℕ∞) cR F0 n0 d0
theorem ls_t : ls ≠ ⊤ := by
  obtain ⟨Q, h1, h2⟩ := cut0.choose_spec
  exact Ramp.leastStrength_ne_top_of_lt _ _ _ _ F0_p (ck.stageDrawCount_pos 0) h1 (ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range (frt J0) h1) h2
theorem ls_p : 0 < ls := by
  rw [pos_iff_ne_zero]
  intro h
  exact ((Ramp.leastStrength_eq_zero_iff _ _ _ _ F0_p (ck.stageDrawCount_pos 0)).1 h).not_gt d0_l
abbrev hi0 : ProbabilityMeasure (rs.Derivation ()) := Ramp.truncatedProjection rP DerivationLaw.nodeCount (J0 : ℕ∞) cR F0 n0 ls.toNNReal
theorem hi_r : cR.reading F0 (hi0 : Measure (rs.Derivation ())) n0 = d0 :=
  Ramp.reading_truncatedProjection_eq_of_leastStrength_pos rP DerivationLaw.nodeCount (J0 : ℕ∞) cR F0_p (ck.stageDrawCount_pos 0) ls_t ls_p
theorem lo_r : d0 < cR.reading F0 (Ramp.truncatedProjection rP DerivationLaw.nodeCount (J0 : ℕ∞) cR F0 n0 0 : Measure (rs.Derivation ())) n0 := by
  rw [Ramp.truncatedProjection_zero _ _ _ _ F0_p (ck.stageDrawCount_pos 0)]; exact d0_l
theorem hi_m : ClassInvariantLaw.IsMember (rP : Measure (rs.Derivation ())) (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J0 : ℕ∞)) (hi0 : Measure (rs.Derivation ())) := Ramp.isMember_minimizer _ _ _ _ _ _
theorem rP_m : ClassInvariantLaw.IsMember (rP : Measure (rs.Derivation ())) (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J0 : ℕ∞)) (rP : Measure (rs.Derivation ())) := ClassInvariantLaw.isMember_self _ _
theorem hi_ne : (rP : Measure (rs.Derivation ())) ≠ (hi0 : Measure (rs.Derivation ())) := fun h => by
  have := d0_l; rw [h, hi_r] at this; exact lt_irrefl _ this
theorem e_1 : InformationTheory.discreteRelEntropy (rP : Measure (rs.Derivation ())) rP ≠ ⊤ := ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range (frt J0) rP_m
theorem e_2 : InformationTheory.discreteRelEntropy (hi0 : Measure (rs.Derivation ())) rP ≠ ⊤ := ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range (frt J0) hi_m
/-! ### reading of the exact measure at most one: strength zero -/
theorem rf1 {T κ : Type*} [MeasurableSpace T] (F : Occupancy.DrawFamily T κ) : F.repeatFraction ≤ 1 := by
  unfold Occupancy.DrawFamily.repeatFraction
  have : 0 ≤ F.expectedDistinct.toReal / F.drawCount := by positivity
  linarith
theorem str0 {V : Type} [Fintype V] {G : Skeleton V} {s : V} (Pm : ProbabilityMeasure (G.Derivation s)) (j : ℕ) :
    ChapterV.sweepStrength G s Pm Ramp.exactMeasure 1 1 checkpoints j = 0 := by
  have hF : ∀ k ∈ (StageClock.earlierStages checkpoints (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount Ramp.exactMeasure 1 1 checkpoints) j).stages, IsProbabilityMeasure ((StageClock.earlierStages checkpoints (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount Ramp.exactMeasure 1 1 checkpoints) j).law k) := fun k _ => inferInstanceAs (IsProbabilityMeasure (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm DerivationLaw.nodeCount Ramp.exactMeasure 1 1 checkpoints k : Measure (G.Derivation s)))
  refine (Ramp.leastStrength_eq_zero_iff _ _ _ _ hF (ck.stageDrawCount_pos j)).2 ?_
  rw [Ramp.reading_exactMeasure _ _ (by have := ck.stageDrawCount_pos j; omega)]
  exact rf1 _
theorem str1 {V : Type} [Fintype V] {G : Skeleton V} {s : V} (Pm : ProbabilityMeasure (G.Derivation s)) (j : ℕ) :
    ChapterV.sweepStrength G s Pm Ramp.exactMeasure 1 1 checkpoints j ≠ ⊤ := by rw [str0]; exact ENNReal.zero_ne_top
/-! ### decorated copies -/
section dec
open Laps
theorem em0 {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (S : V) : (DecoratedSkeleton.unforced G).entryMin S = 0 := by
  unfold DecoratedSkeleton.entryMin; split_ifs <;> rfl
theorem ew1 {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (S : V) : (DecoratedSkeleton.unforced G).entryWidth S = 1 := by
  unfold DecoratedSkeleton.entryWidth; split_ifs <;> rfl
abbrev j0 {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} : (DecoratedSkeleton.unforced G).Label := (0, false)
theorem alw {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {R : V} (h : ¬ IsAcyclicComponent G R) (p : G.Production R) :
    (DecoratedSkeleton.unforced G).Allowed ⟨R, j0⟩ (⟨p, fun _ => j0⟩ : (DecoratedSkeleton.unforced G).replicate.Production ⟨R, j0⟩) := by
  have lw : labelWindow (N := (DecoratedSkeleton.unforced G).bound) false 0 1 j0 ≠ 0 := by simp [labelWindow, j0]
  have ef : ∀ S, (DecoratedSkeleton.unforced G).entryFactor S j0 ≠ 0 := fun S => by
    unfold DecoratedSkeleton.entryFactor; rw [em0, ew1]; exact lw
  refine ⟨?_, ?_⟩
  · unfold DecoratedSkeleton.keptSet
    rw [if_neg (by simp [j0]), if_neg (by simp [h])]; exact Finset.mem_univ _
  · have hd : ∃ d, d ∈ (DecoratedSkeleton.unforced G).designations R j0 p := by
      unfold DecoratedSkeleton.designations
      split_ifs with h1
      · exact ⟨_, Finset.mem_image_of_mem _ h1.choose_spec⟩
      · exact ⟨_, Finset.mem_singleton_self _⟩
    refine ⟨hd.choose, hd.choose_spec, fun o => ?_⟩
    unfold DecoratedSkeleton.occFactor
    rw [if_neg h]
    split_ifs with h1 h2
    · exact lw
    · exact absurd rfl h2
    · exact absurd rfl h2
    · exact ef _
theorem ser_ref (R : Fin 2) (p : A6.rs.Production R) (S : Fin 2) (h : A6.rs.mult R p S ≠ 0) : Nonempty (Fin (A6.rs.mult R p S)) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
def e0 : (DecoratedSkeleton.unforced A6.rs).replicate.Production ⟨0, j0⟩ := ⟨(0 : Fin 2), fun _ => j0⟩
def e1 : (DecoratedSkeleton.unforced A6.rs).replicate.Production ⟨0, j0⟩ := ⟨(1 : Fin 2), fun _ => j0⟩
def o0 : (S : Fin 2) × Fin (A6.rs.mult 0 e0.fst S) := ⟨0, ⟨0, by decide⟩⟩
def o1 : (S : Fin 2) × Fin (A6.rs.mult 0 e1.fst S) := ⟨1, ⟨0, by decide⟩⟩
theorem ser_na : ¬ IsAcyclicComponent A6.rs 0 := RigidSeriesWitness.not_isAcyclicComponent 0
theorem o0_m : o0.fst ∈ Condensation.component A6.rs 0 := Condensation.mem_component_self _ _
theorem o1_m : o1.fst ∉ Condensation.component A6.rs 0 := by
  rw [show Condensation.component A6.rs 0 = {0} from RigidSeriesWitness.component_eq 0]
  exact fun h => absurd (Finset.mem_singleton.1 h) (by decide)
theorem rrows : (DecoratedSkeleton.unforced rs).replicate.IsProperLaw ((DecoratedSkeleton.unforced rs).rows B8.lh) := DecoratedSkeleton.isProperLaw_rows B8.lh_h.1.1
theorem rrs : (DecoratedSkeleton.unforced rs).replicate.IsSubcriticalLaw ((DecoratedSkeleton.unforced rs).rows B8.lh) := DecoratedSkeleton.isSubcriticalLaw_rows B8.lh_h.1 B8.lh_h.2.2
abbrev uex := Skeleton.exists_prob_pos rrows rrs ⟨(), j0⟩
def uu : (DecoratedSkeleton.unforced rs).replicate.Derivation ⟨(), j0⟩ := uex.choose
theorem uu_p : Skeleton.Derivation.prob ((DecoratedSkeleton.unforced rs).rows B8.lh) uu ≠ 0 := uex.choose_spec.ne'
theorem rs_mc : (Finset.univ : Finset Unit) ∈ cycComponents rs := by
  refine (mem_cycComponents _ _).2 ⟨(), rs_loop, ?_⟩
  exact (Finset.eq_univ_of_forall fun _ => Condensation.mem_component_self _ _)
theorem xr0 : exitRuleCount rs ∅ = 0 := by unfold exitRuleCount; rw [Finset.filter_empty, Finset.card_empty]
def r0 : Round rs ∅ := ⟨fun i => (Fin.cast xr0 i).elim0, fun i h => absurd (h.trans_eq xr0) (Nat.not_lt_zero _)⟩
def rT1 : A6.rs.CompletedReturn {0} 0 := (A6.rs_ret 0).choose
theorem rT1_p : 0 < rT1.size := (A6.rs_ret 0).choose_spec
def rI (κ : Type) (F : Occupancy.DrawFamily (rs.Derivation ()) κ) : StageSearch.SearchInput (DecoratedSkeleton rs) :=
  ⟨fun _ => [], fun σ => Ramp.headExactReading ∅ F (σ.forcedLaw B8.lh B8.lh_h.1 ()) 1, fun _ => 0, 0, fun _ => 0⟩
abbrev uf : DecoratedSkeleton rs := DecoratedSkeleton.unforced rs
def dS : ℝ := (rI Unit (eF _)).read uf
theorem met0 : ((rI Unit (eF _)).search (StageSearch.SearchMode.budgeted dS none) 0 uf).met = some true := by
  rw [StageSearch.SearchInput.search_of_steps_nil _ _ _ rfl]; simp [StageSearch.SearchMode.budget, dS]
theorem met1 : ((rI Unit (eF _)).search (StageSearch.SearchMode.cost 0) 0 uf).met ≠ some true := by
  rw [StageSearch.SearchInput.search_of_steps_nil _ _ _ rfl]; simp [StageSearch.SearchMode.budget]
theorem rl1 : uf ∈ ((rI Unit (eF _)).search (StageSearch.SearchMode.cost 0) 0 uf).readList := by
  rw [StageSearch.SearchInput.search_of_steps_nil _ _ _ rfl]; exact List.mem_singleton_self _
end dec
/-! ### a qualifying tuple on the one-derivation grammar -/
def gT : WideningGrid.Tuple := ⟨1, 1, 9/10, 2, 1/10, 1⟩
theorem h_nc (τ : halt.Derivation ()) : DerivationLaw.nodeCount τ = 1 := B8.h_n τ
theorem h_st (β : ℝ) : halt.strataSum haltRows () 1 β = 1 := by
  unfold Skeleton.strataSum
  rw [tsum_eq_single (haltTreeAt ()) fun τ h => absurd (halt_deriv_eq τ) h, if_pos (h_nc _)]
  rw [haltRows_eq, Skeleton.Derivation.prob_one, ENNReal.ofReal_one, ENNReal.one_rpow]
theorem gT_mem : gT ∈ A2.grid.gridTuples 10 := by
  have hl : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hK : A2.grid.K 10 = 10 := by change ⌈(10 : ℝ)⌉₊ = 10; exact_mod_cast Nat.ceil_natCast 10
  have ha : A2.grid.aMin 10 = 10⁻¹ := rfl
  have hb : A2.grid.aMax 10 = 10 := rfl
  have o1 : WideningGrid.OnLattice 10 (1/10) := ⟨1, by norm_num⟩
  have o2 : WideningGrid.OnLattice 10 1 := ⟨10, by norm_num⟩
  have o3 : WideningGrid.OnLattice 10 (9/10) := ⟨9, by norm_num⟩
  have o4 : WideningGrid.OnLattice 10 2 := ⟨20, by norm_num⟩
  rw [WideningGrid.mem_gridTuples_iff, hK, ha, hb]
  refine ⟨by norm_num, ⟨le_rfl, ?_⟩, ⟨by norm_num [gT], by norm_num [gT]⟩, ⟨by norm_num [gT], by norm_num [gT]⟩, ⟨by norm_num [gT], by norm_num [gT]⟩,
    ⟨by norm_num [gT], by norm_num [gT]⟩, ⟨by norm_num [gT], by norm_num [gT]⟩, o1, o2, o3, o4, o2⟩
  rw [div_inv_eq_mul]; norm_num [gT]; linarith
theorem gT_q : WideningGrid.Qualifies (halt.strataSum haltRows ()) 10 gT := by
  have e : ∀ β, halt.strataSum haltRows () gT.n β = 1 := h_st
  refine ⟨by rw [e]; exact ENNReal.one_ne_top, by rw [e]; exact ENNReal.one_ne_top, by rw [e]; norm_num, ?_, ?_⟩
  · have h2 : Real.exp 2 ≤ 10 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (Real.exp_le_exp.2 (by norm_num [gT])).trans h2
  · unfold WideningGrid.epsPlus WideningGrid.epsMinus
    rw [e, e, e]
    have hx : ∀ t : ℝ, 0 < t → Real.exp (-t) ≤ 1 / (1 + t) := fun t ht => by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
    have a1 := hx (99/100) (by norm_num); have a2 := hx (9/5) (by norm_num)
    have e1 : -(gT.u * (gT.a + gT.δ) * gT.n) = -(99/100) := by norm_num [gT]
    have e2 : gT.u' * (gT.a - gT.δ) * gT.n = -(9/5) := by norm_num [gT]
    rw [e1, e2]; simp only [ENNReal.toReal_one, mul_one, div_one]
    refine (add_le_add a1 a2).trans_lt (by norm_num)
theorem gT_e : ∃ p ∈ A2.grid.gridTuples 10, WideningGrid.Qualifies (halt.strataSum haltRows ()) 10 p := ⟨gT, gT_mem, gT_q⟩
/-! ### frontier certificate on the one-derivation grammar -/
theorem cn1 : ClassInvariantLaw.classNormalizer (hP : Measure (halt.Derivation ())) DerivationLaw.nodeCount (fun _ => 1) = 1 := by
  unfold ClassInvariantLaw.classNormalizer
  simp only [ENNReal.coe_one, one_mul]
  have := Measure.tsum_indicator_apply_singleton (hP : Measure (halt.Derivation ())) Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at this
  rw [this]; exact measure_univ
abbrev eh : Occupancy.DrawFamily (halt.Derivation ()) (Fin 0) := StageClock.earlierStages checkpoints (fun _ => hP) 0
abbrev hR : RepeatMeasure (halt.Derivation ()) := Ramp.exactMeasure
def cP : ℝ := Ramp.belowLevelEntropy hP DerivationLaw.nodeCount hR eh n0 0 2
theorem rp0 (hb πb : ℕ → ℝ) : Ramp.rootPotential hP DerivationLaw.nodeCount hR eh n0 0 2 hb πb (Real.exp (max 0 cP)) ≤ Real.log (Real.exp (max 0 cP)) := by
  rw [Real.log_exp]; unfold Ramp.rootPotential
  rw [NNReal.coe_zero, zero_mul, add_zero]; exact le_max_right _ _
theorem x0_1 : 1 ≤ Real.exp (max 0 cP) := Real.one_le_exp (le_max_left _ _)
theorem blw : (hP : Measure (halt.Derivation ())) {τ | DerivationLaw.nodeCount τ < 2} ≠ 0 := by
  rw [show {τ : halt.Derivation () | DerivationLaw.nodeCount τ < 2} = Set.univ from Set.eq_univ_of_forall (fun τ => show DerivationLaw.nodeCount τ < 2 by rw [h_nc]; norm_num), measure_univ]; exact one_ne_zero
theorem pl_p (n : ℕ) (h : (hP : Measure (halt.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0) : 0 < ((hP : Measure (halt.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {n})).toReal := ENNReal.toReal_pos h (measure_ne_top _ _)
abbrev rF := StageClock.runDrawFamily checkpoints (fun _ => hP) 1
theorem cc_t : Occupancy.crossCollisionMass (hP : Measure (halt.Derivation ())) hP ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Occupancy.crossCollisionMass_le_one _ _)
def cl : ℝ≥0∞ := ∑ k ∈ rF.stages, ((rF.count k).choose 2 : ℝ≥0∞) * Occupancy.crossCollisionMass (hP : Measure (halt.Derivation ())) hP +
  ∑ i ∈ rF.stages, ∑ k ∈ rF.stages.filter (fun k => i < k), (rF.count i : ℝ≥0∞) * (rF.count k : ℝ≥0∞) * Occupancy.crossCollisionMass (hP : Measure (halt.Derivation ())) hP
theorem cl_t : cl ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) cc_t,
  ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) cc_t⟩
theorem cl_l : cl ≤ ENNReal.ofReal ((cl.toReal + 1) * ((1 : ℕ) : ℝ)) := by
  rw [Nat.cast_one, mul_one]
  exact (ENNReal.ofReal_toReal cl_t).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
/-! ### stage exponent one: two self loops and a stop, the stop's rate falling -/
abbrev tw : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p = 2 then 0 else 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def tq (n : ℕ) : tw.ProdFun := fun _ p => if p = (2 : Fin 3) then 1 / ((n:ℝ) + 2) else (1 - 1 / ((n:ℝ) + 2)) / 2
theorem tn (n : ℕ) : 0 < 1 / ((n:ℝ) + 2) ∧ 1 / ((n:ℝ) + 2) ≤ 1/2 := ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith)⟩
theorem tq_p (n : ℕ) : tw.IsProperLaw (tq n) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold tq; split_ifs
    · exact (tn n).1.le
    · linarith [(tn n).2]
  · refine (Fin.sum_univ_three (M := ℝ) (tq n R)).trans ?_
    have e0 : tq n R (0 : Fin 3) = (1 - 1 / ((n:ℝ) + 2)) / 2 := if_neg (show ¬ ((0 : Fin 3) = 2) by decide)
    have e1 : tq n R (1 : Fin 3) = (1 - 1 / ((n:ℝ) + 2)) / 2 := if_neg (show ¬ ((1 : Fin 3) = 2) by decide)
    have e2 : tq n R (2 : Fin 3) = 1 / ((n:ℝ) + 2) := if_pos rfl
    rw [e0, e1, e2]; ring
theorem tq_s (n : ℕ) : tw.IsSubcriticalLaw (tq n) := by
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  refine A6.sub_of (tq_p n) (fun _ => (n:ℝ) + 2) (fun _ => h2.le) fun R => ?_
  have e0 : tq n R (0 : Fin 3) = (1 - 1 / ((n:ℝ) + 2)) / 2 := if_neg (show ¬ ((0 : Fin 3) = 2) by decide)
  have e1 : tq n R (1 : Fin 3) = (1 - 1 / ((n:ℝ) + 2)) / 2 := if_neg (show ¬ ((1 : Fin 3) = 2) by decide)
  have e2 : tq n R (2 : Fin 3) = 1 / ((n:ℝ) + 2) := if_pos rfl
  refine (add_le_add_right ((Fin.sum_univ_three (M := ℝ) (fun p : Fin 3 => tq n R p * ∑ S : Unit, (tw.mult R p S : ℝ) * ((n:ℝ) + 2))).le) 1).trans ?_
  rw [e0, e1, e2, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  have m0 : ((tw.mult R (0 : Fin 3) default : ℕ) : ℝ) = 1 := by simp
  have m1 : ((tw.mult R (1 : Fin 3) default : ℕ) : ℝ) = 1 := by simp
  have m2 : ((tw.mult R (2 : Fin 3) default : ℕ) : ℝ) = 0 := by simp
  rw [m0, m1, m2]
  have : 1 / ((n:ℝ) + 2) * ((n:ℝ) + 2) = 1 := one_div_mul_cancel h2.ne'
  nlinarith
def wd : List Bool → tw.Derivation ()
  | [] => .node (2 : Fin 3) fun _ i => (show Fin 0 from i).elim0
  | b :: l => match b with
    | true => .node (1 : Fin 3) fun _ _ => wd l
    | false => .node (0 : Fin 3) fun _ _ => wd l
def rd : ∀ {R : Unit}, tw.Derivation R → List Bool
  | _, .node p ch => if h : 0 < tw.mult () p () then decide (p = (1 : Fin 3)) :: rd (ch () ⟨0, h⟩) else []
theorem rd_wd : ∀ l, rd (wd l) = l
  | [] => by unfold wd rd; exact dif_neg (by decide)
  | true :: l => by
      unfold wd rd
      exact (dif_pos (by decide)).trans (congrArg₂ List.cons (by decide) (rd_wd l))
  | false :: l => by
      unfold wd rd
      exact (dif_pos (by decide)).trans (congrArg₂ List.cons (by decide) (rd_wd l))
theorem wd_i : Function.Injective wd := fun a b h => by rw [← rd_wd a, ← rd_wd b, h]
theorem wd_p (n : ℕ) : ∀ l, (wd l).prob (tq n) = ((1 - 1 / ((n:ℝ) + 2)) / 2) ^ l.length * (1 / ((n:ℝ) + 2))
  | [] => by
      unfold wd
      rw [Skeleton.Derivation.prob_node]
      have h : (∏ c : (S : Unit) × Fin (tw.mult () (2 : Fin 3) S), Skeleton.Derivation.prob (tq n) ((show Fin 0 from c.2).elim0 : tw.Derivation c.1)) = 1 := by
        haveI : IsEmpty ((S : Unit) × Fin (tw.mult () (2 : Fin 3) S)) := ⟨fun c => (show Fin 0 from c.2).elim0⟩
        exact Finset.prod_of_isEmpty _
      exact (congrArg₂ (· * ·) (show tq n () (2 : Fin 3) = 1 / ((n:ℝ) + 2) from if_pos rfl) h).trans (by simp)
  | true :: l => by
      unfold wd
      rw [Skeleton.Derivation.prob_node]
      have h : (∏ _c : (S : Unit) × Fin (tw.mult () (1 : Fin 3) S), Skeleton.Derivation.prob (tq n) (wd l)) = Skeleton.Derivation.prob (tq n) (wd l) := by
        haveI : Unique ((S : Unit) × Fin (tw.mult () (1 : Fin 3) S)) := ⟨⟨⟨(), (0 : Fin 1)⟩⟩, fun c => by
          obtain ⟨S, i⟩ := c; cases S; exact congrArg (Sigma.mk ()) (Subsingleton.elim (α := Fin 1) i 0)⟩
        exact Fintype.prod_unique _
      refine (congrArg₂ (· * ·) (show tq n () (1 : Fin 3) = _ from if_neg (by decide)) (h.trans (wd_p n l))).trans ?_
      rw [List.length_cons, pow_succ]; ring
  | false :: l => by
      unfold wd
      rw [Skeleton.Derivation.prob_node]
      have h : (∏ _c : (S : Unit) × Fin (tw.mult () (0 : Fin 3) S), Skeleton.Derivation.prob (tq n) (wd l)) = Skeleton.Derivation.prob (tq n) (wd l) := by
        haveI : Unique ((S : Unit) × Fin (tw.mult () (0 : Fin 3) S)) := ⟨⟨⟨(), (0 : Fin 1)⟩⟩, fun c => by
          obtain ⟨S, i⟩ := c; cases S; exact congrArg (Sigma.mk ()) (Subsingleton.elim (α := Fin 1) i 0)⟩
        exact Fintype.prod_unique _
      refine (congrArg₂ (· * ·) (show tq n () (0 : Fin 3) = _ from if_neg (by decide)) (h.trans (wd_p n l))).trans ?_
      rw [List.length_cons, pow_succ]; ring
theorem wd_ge {n : ℕ} {l : List Bool} (h : l.length = n) : 1 / ((2:ℝ) ^ n * ((n:ℝ) + 2) ^ 2) ≤ (wd l).prob (tq n) := by
  rw [wd_p, h, div_pow]
  have hb := one_add_mul_le_pow (a := -(1 / ((n:ℝ) + 2))) (by linarith [(tn n).2]) n
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have h3 : 1 / ((n:ℝ) + 2) ≤ 1 + (n:ℝ) * -(1 / ((n:ℝ) + 2)) := by
    rw [show 1 + (n:ℝ) * -(1 / ((n:ℝ) + 2)) = 2 / ((n:ℝ) + 2) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by norm_num) h2.le
  have h4 : 1 / ((n:ℝ) + 2) ≤ (1 - 1 / ((n:ℝ) + 2)) ^ n := h3.trans (by simpa [sub_eq_add_neg] using hb)
  calc 1 / ((2:ℝ) ^ n * ((n:ℝ) + 2) ^ 2) = 1 / ((n:ℝ) + 2) / 2 ^ n * (1 / ((n:ℝ) + 2)) := by field_simp
    _ ≤ _ := by gcongr
theorem cnt_ge {n : ℕ} {M : ℝ} (hM : (2:ℝ) ^ n * ((n:ℝ) + 2) ^ 2 ≤ M) : 2 ^ n ≤ tw.countingFunction (tq n) () M := by
  have h0 : (0:ℝ) < (2:ℝ) ^ n * ((n:ℝ) + 2) ^ 2 := by positivity
  have hs : (Set.range fun f : Fin n → Bool => wd (List.ofFn f)) ⊆ ProbabilityTheory.Occupancy.heavySet (fun τ : tw.Derivation () => τ.prob (tq n)) M := by
    rintro _ ⟨f, rfl⟩
    exact (one_div_le_one_div_of_le h0 hM).trans (wd_ge (List.length_ofFn ..))
  have hc : (Set.range fun f : Fin n → Bool => wd (List.ofFn f)).ncard = 2 ^ n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (show Function.Injective (fun f : Fin n → Bool => wd (List.ofFn f)) from wd_i.comp List.ofFn_injective), Set.ncard_univ, Nat.card_eq_fintype_card]; simp
  rw [← hc]
  exact Set.ncard_le_ncard hs (ProbabilityTheory.Occupancy.finite_heavySet (summable_prob (tq_p n) ()) (h0.trans_le hM))
def gn (M : ℕ) : ℕ := Nat.findGreatest (fun n => 2 ^ n * (n + 2) ^ 2 ≤ M) M
theorem gn_s {M : ℕ} (h : 4 ≤ M) : 2 ^ gn M * (gn M + 2) ^ 2 ≤ M := Nat.findGreatest_spec (P := fun n => 2 ^ n * (n + 2) ^ 2 ≤ M) (Nat.zero_le M) (by simpa using h)
theorem gn_l {M : ℕ} : M < 2 ^ (gn M + 1) * (gn M + 1 + 2) ^ 2 := by
  by_contra hc
  push Not at hc
  have h1 : gn M + 1 ≤ M := by
    have : gn M + 1 < 2 ^ (gn M + 1) := Nat.lt_two_pow_self
    have h9 : 1 ≤ (gn M + 1 + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have := Nat.le_findGreatest (P := fun n => 2 ^ n * (n + 2) ^ 2 ≤ M) h1 hc
  exact absurd this (Nat.not_succ_le_self _)
theorem gn_t : Tendsto gn atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_ge_atTop (2 ^ K * (K + 2) ^ 2)] with M hM
  refine Nat.le_findGreatest ?_ hM
  have : K < 2 ^ K := Nat.lt_two_pow_self
  have h9 : 1 ≤ (K + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith
theorem lw_t : Tendsto (fun n : ℕ => 1 - (3 / ((n:ℝ) + 3) + 6 / Real.log 2 * (Real.log ((n:ℝ) + 3) / ((n:ℝ) + 3)))) atTop (𝓝 1) := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ) + 3) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 3 / ((n:ℝ) + 3)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hx
  have h2 : Tendsto (fun n : ℕ => Real.log ((n:ℝ) + 3) / ((n:ℝ) + 3)) atTop (𝓝 0) := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hx
  have := (tendsto_const_nhds (x := (1:ℝ))).sub (h1.add (h2.const_mul (6 / Real.log 2)))
  simpa using this
theorem ex_ge {M : ℕ} (h : 4 ≤ M) : 1 - (3 / ((gn M:ℝ) + 3) + 6 / Real.log 2 * (Real.log ((gn M:ℝ) + 3) / ((gn M:ℝ) + 3))) ≤ StageClock.exponentAt (tw.countingFunction (tq (gn M)) ()) M := by
  unfold StageClock.exponentAt
  set n := gn M with hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  have M1 : (1:ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have lM : 0 < Real.log M := Real.log_pos M1
  have l3 : 0 ≤ Real.log ((n:ℝ) + 3) := Real.log_nonneg (by linarith)
  have c1 : (n:ℝ) * Real.log 2 ≤ Real.log (tw.countingFunction (tq n) () M) := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast cnt_ge (n := n) (M := M) (by exact_mod_cast gn_s h)
  have c2 : Real.log M ≤ ((n:ℝ) + 1) * Real.log 2 + 2 * Real.log ((n:ℝ) + 3) := by
    have : (M:ℝ) ≤ 2 ^ (n + 1) * ((n:ℝ) + 3) ^ 2 := by
      have := (gn_l (M := M)).le; rw [← hn] at this
      have h' : (M:ℝ) ≤ ((2 ^ (n + 1) * (n + 1 + 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      refine h'.trans (le_of_eq ?_); push_cast; ring
    refine (Real.log_le_log (by linarith) this).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  set D := ((n:ℝ) + 1) * Real.log 2 + 2 * Real.log ((n:ℝ) + 3) with hD
  have hD0 : 0 < D := by positivity
  have c3 : (n:ℝ) * Real.log 2 / D ≤ Real.log (tw.countingFunction (tq n) () M) / Real.log M :=
    (div_le_div_of_nonneg_left (by positivity) lM c2).trans (div_le_div_of_nonneg_right c1 lM.le)
  refine le_trans ?_ c3
  have e : (n:ℝ) * Real.log 2 / D = 1 - (Real.log 2 + 2 * Real.log ((n:ℝ) + 3)) / D := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD0.ne', hD]; ring
  rw [e]
  have h5 : ((n:ℝ) + 3) * Real.log 2 / 3 ≤ D := by nlinarith
  have h6 : (Real.log 2 + 2 * Real.log ((n:ℝ) + 3)) / D ≤ (Real.log 2 + 2 * Real.log ((n:ℝ) + 3)) / (((n:ℝ) + 3) * Real.log 2 / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h5
  have h7 : (Real.log 2 + 2 * Real.log ((n:ℝ) + 3)) / (((n:ℝ) + 3) * Real.log 2 / 3) = 3 / ((n:ℝ) + 3) + 6 / Real.log 2 * (Real.log ((n:ℝ) + 3) / ((n:ℝ) + 3)) := by
    field_simp; ring
  linarith
def tQ (j : ℕ) : tw.ProdFun := tq (gn (StageClock.certifiedLength checkpoints j))
theorem tQ_p (j : ℕ) : tw.IsProperLaw (tQ j) := tq_p _
theorem tQ_s (j : ℕ) : tw.IsSubcriticalLaw (tQ j) := tq_s _
def tL (j : ℕ) : ProbabilityMeasure (tw.Derivation ()) := A6.pm (tQ_p j) (tQ_s j) ()
theorem tE1 : Tendsto (ChapterV.rowStageExponent tw () checkpoints tQ) atTop (𝓝 1) := by
  have ht := ck.tendsto_certifiedLength
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lw_t.comp (gn_t.comp ht)) tendsto_const_nhds ?_
    (Eventually.of_forall (ChapterV.rowStageExponent_transfer tw () checkpoints 1 ck tQ tQ_p tQ_s tL fun _ => rfl).2.1)
  filter_upwards [ht.eventually (eventually_ge_atTop 4)] with j hj
  exact ex_ge hj
theorem tE2 : 0 < Filter.liminf (ChapterV.rowStageExponent tw () checkpoints tQ) atTop := by rw [tE1.liminf_eq]; exact one_pos
/-! ### Chapter VI: count conditions on the one-derivation grammar -/
abbrev oo {V : Type*} [Fintype V] {G : Skeleton V} : G.ProdFun := B8.oo
theorem slpr {m : halt.ProdFun} (hm : halt.IsShareVector m) : IsProbabilityMeasure (halt.shareLaw false oo m ()) := B8.slp B1.ha hm
instance sl0_p : IsProbabilityMeasure (halt.shareLaw false oo oo ()) := slpr B8.oo_s
abbrev sl0 := halt.shareLaw false oo oo ()
theorem kl0 (μ ν : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : InformationTheory.discreteRelEntropy μ ν = 0 := by
  rw [hu1 μ ν]; exact InformationTheory.discreteRelEntropy_self _
theorem hmn {m : halt.ProdFun} (hm : halt.IsShareVector m) {q : Prop} (_ : q) : InformationTheory.discreteRelEntropy sl0 sl0 ≤ InformationTheory.discreteRelEntropy (halt.shareLaw false oo m ()) sl0 := by
  rw [kl0 sl0 sl0]; exact bot_le
theorem kls : InformationTheory.discreteRelEntropy sl0 sl0 ≠ ⊤ := by rw [kl0]; exact ENNReal.zero_ne_top
theorem kl_ {ν : Measure (halt.Derivation ())} (h : IsProbabilityMeasure ν) : InformationTheory.discreteRelEntropy sl0 sl0 = InformationTheory.discreteRelEntropy ν sl0 := by
  rw [kl0, kl0]
theorem mc0 {V : Type*} [Fintype V] {G : Skeleton V} {N : G.ProdFun} : G.MeetsCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) N := fun i => i.elim0
theorem um (μ : Measure (halt.Derivation ())) [IsProbabilityMeasure μ] (R : Unit) (p : halt.Production R) : ∫⁻ τ, DerivationLaw.derivProductionCount halt p τ ∂μ ≠ ⊤ := fun h => by
  have := B8.ec1 μ R p
  change (∫⁻ τ, DerivationLaw.derivProductionCount halt p τ ∂μ).toReal = 1 at this
  rw [h] at this; simp at this
theorem um0 : halt.UsesMeetCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) sl0 := ⟨um _, mc0⟩
theorem fl1 {N : halt.ProdFun} (h : halt.ConservesFlow N (Pi.single () 1)) : N = oo := B8.hu ⟨h.1, fun R => by
  have h2 := h.3 R
  have h3 : halt.countInflow N R = 0 := by simp [Skeleton.countInflow]
  have h4 : (halt.n R : ℝ) = 1 := by simp [Skeleton.n]
  rw [h3] at h2; rw [h4]
  exact h2.trans (by cases R; simp)⟩
theorem du1 : halt.drawnUses false oo oo () = oo := fl1 (Skeleton.conservesFlow_drawnUses B1.ha false B8.oo_s)
theorem ooi : (oo : halt.ProdFun) ∈ {N : halt.ProdFun | (∀ (R : Unit) (p : halt.Production R), 0 < N R p) ∧ halt.ConservesFlow N (Pi.single () 1) ∧ halt.MeetsCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) N} :=
  ⟨fun _ _ => one_pos, B8.f_h, mc0⟩
theorem cdv {m : halt.ProdFun} (h : halt.IsShareVector m) : halt.countDivergence (halt.drawnChart false oo oo) oo = halt.countDivergence (halt.drawnChart false oo oo) (halt.drawnUses false oo m ()) := by
  rw [show halt.drawnUses false oo m () = oo from fl1 (Skeleton.conservesFlow_drawnUses B1.ha false h)]
theorem dc : halt.drawnChart false oo oo = haltRows := B8.fq (ChargedChartBijection.chart_mem B1.ha.productive (charge_one halt) (B8.oo_s (G := halt))).1
theorem dcp (τ : halt.Derivation ()) : τ.prob (halt.drawnChart false oo oo) = 1 := by rw [dc, haltRows_eq, Skeleton.Derivation.prob_one]
theorem hz : HasSum (fun τ : halt.Derivation () => τ.prob (halt.drawnChart false oo oo) * Real.exp (-∑ i : Fin 0, (i.elim0 : ℝ) * τ.pathStat (i.elim0 : halt.ProdFun))) 1 := by
  have h := hasSum_single (f := fun τ : halt.Derivation () => τ.prob (halt.drawnChart false oo oo) * Real.exp (-∑ i : Fin 0, (i.elim0 : ℝ) * τ.pathStat (i.elim0 : halt.ProdFun))) (haltTreeAt ()) fun τ hτ => absurd (halt_deriv_eq τ) hτ
  have e : (haltTreeAt ()).prob (halt.drawnChart false oo oo) * Real.exp (-∑ i : Fin 0, (i.elim0 : ℝ) * (haltTreeAt ()).pathStat (i.elim0 : halt.ProdFun)) = 1 := by rw [dcp]; simp
  exact e ▸ h
/-- the zero statistic -/
def az (k : ℕ) : Fin k → halt.ProdFun := fun _ _ _ => 0
theorem az_s {k : ℕ} (i : Fin k) (N : halt.ProdFun) : ∑ R, ∑ p, az k i R p * N R p = 0 := by simp [az]
theorem az_p {k : ℕ} (i : Fin k) {R : Unit} (τ : halt.Derivation R) : τ.pathStat (az k i) = 0 := by simp [az, Skeleton.Derivation.pathStat]
theorem exz (k : ℕ) (abar ζ : Fin k → ℝ) (h0 : ∀ i, 0 ≤ ζ i) (h1 : ∀ i, ζ i * abar i = 0) :
    (∀ i, 0 ≤ ζ i) ∧
        (∀ i, ∑ R, ∑ p : halt.Production R, az k i R p * halt.drawnUses false oo oo () R p < abar i → ζ i = 0) ∧
        (∀ R (p : halt.Production R), Real.log (halt.drawnChart false oo oo R p / halt.drawnChart false oo oo R p) =
            -∑ i, ζ i * az k i R p + ∑ S, (halt.mult R p S : ℝ) * (fun _ : Unit => (0:ℝ)) S - (fun _ : Unit => (0:ℝ)) R) ∧
        (∀ τ : halt.Derivation (), τ.prob (halt.drawnChart false oo oo) =
          τ.prob (halt.drawnChart false oo oo) * Real.exp (-∑ i, ζ i * τ.pathStat (az k i)) / Real.exp ((fun _ : Unit => (0:ℝ)) ())) ∧
        (∀ R, HasSum (fun τ : halt.Derivation R => τ.prob (halt.drawnChart false oo oo) * Real.exp (-∑ i, ζ i * τ.pathStat (az k i))) (Real.exp ((fun _ : Unit => (0:ℝ)) R))) ∧
        halt.drawnChart false oo oo = halt.namedRows (fun R p => halt.drawnChart false oo oo R p * Real.exp (-∑ i, ζ i * az k i R p)) ∧
        ∀ μ : Measure (halt.Derivation ()), IsProbabilityMeasure μ → halt.UsesMeetCountConditions (az k) abar μ →
          0 ≤ ∑ i, ζ i * (abar i - ∑ R, ∑ p : halt.Production R, az k i R p * halt.expectedCountsUnder μ R p) ∧
          InformationTheory.discreteRelEntropy μ sl0 = InformationTheory.discreteRelEntropy μ sl0 + InformationTheory.discreteRelEntropy sl0 sl0 +
              ENNReal.ofReal (∑ i, ζ i * (abar i - ∑ R, ∑ p : halt.Production R, az k i R p * halt.expectedCountsUnder μ R p)) ∧
          ((∀ i, 0 < ζ i → ∑ R, ∑ p : halt.Production R, az k i R p * halt.expectedCountsUnder μ R p = abar i) →
            InformationTheory.discreteRelEntropy μ sl0 = InformationTheory.discreteRelEntropy μ sl0 + InformationTheory.discreteRelEntropy sl0 sl0) := by
  refine ⟨h0, fun i h => ?_, fun R p => ?_, fun τ => ?_, fun R => ?_, ?_, fun μ hμ _ => ?_⟩
  · rw [az_s] at h; exact (mul_eq_zero.1 (h1 i)).resolve_right h.ne'
  · rw [dc, haltRows_eq]; simp [az]
  · simp [az_p]
  · cases R
    have h := hasSum_single (f := fun τ : halt.Derivation () => τ.prob (halt.drawnChart false oo oo) * Real.exp (-∑ i, ζ i * τ.pathStat (az k i))) (haltTreeAt ()) fun τ hτ => absurd (halt_deriv_eq τ) hτ
    have e : (haltTreeAt ()).prob (halt.drawnChart false oo oo) * Real.exp (-∑ i, ζ i * (haltTreeAt ()).pathStat (az k i)) = Real.exp 0 := by rw [dcp]; simp [az_p]
    exact e ▸ h
  · have : (fun (R : Unit) (p : halt.Production R) => halt.drawnChart false oo oo R p * Real.exp (-∑ i, ζ i * az k i R p)) = haltRows := by
      rw [← dc]; funext R p; simp [az]
    rw [this]; exact B8.ddn
  · have hs : ∑ i, ζ i * (abar i - ∑ R, ∑ p : halt.Production R, az k i R p * halt.expectedCountsUnder μ R p) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [az_s, sub_zero, h1]
    rw [hs, kl0 μ sl0, kl0 sl0 sl0]; simp
def b3 : Fin 3 → ℝ := ![0, 0, 1]
def z3 : Fin 3 → ℝ := ![1, 0, 0]
abbrev ex3 := exz 3 b3 z3 (fun i => by fin_cases i <;> simp [z3]) (fun i => by fin_cases i <;> simp [z3, b3])
theorem lt3 : ∑ R, ∑ p, az 3 2 R p * halt.drawnUses false oo oo () R p < b3 2 := by rw [az_s]; simp [b3]
abbrev ex2 := exz 2 (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one) (fun _ => mul_zero _)
theorem umz (k : ℕ) : halt.UsesMeetCountConditions (az k) (fun _ => 0) sl0 := ⟨um _, fun i => (az_s i _).le⟩
/-! one statistic, slack -/
theorem mz1 (N : halt.ProdFun) : halt.MeetsCountConditions (az 1) (fun _ => 1) N := fun i => (az_s i N).le.trans zero_le_one
theorem lz1 (N : halt.ProdFun) : ∑ R, ∑ p, az 1 0 R p * N R p < (fun _ : Fin 1 => (1:ℝ)) 0 := by rw [az_s]; exact one_pos
/-! peeling a production off a two-rule grammar -/
abbrev cg := A7.crG
def ca : Fin 1 → cg.ProdFun := fun _ R p => if R = 0 ∧ (show Bool from p) = true then 1 else 0
def cc : ℕ → (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun _ => (fun _ => 1, fun _ => 0)
theorem crc (j : ℕ) (R : Fin 2) (p : cg.Production R) : cg.refusalReducedCost ca (cc j).1 (cc j).2 R p = ca 0 R p := by simp [Skeleton.refusalReducedCost, cc]
theorem cpr (j : ℕ) (_ : j < 1) : cg.IsPeelRound ca (fun _ => 0) 0 (cg.peelMask ca cc j) (cc j).1 (cc j).2 :=
  ⟨fun _ => zero_le_one, fun R _ p _ => by rw [crc]; unfold ca; split_ifs <;> norm_num, by simp [Skeleton.refusalValue, cc]⟩
theorem cmk (R : Fin 2) (p : cg.Production R) : p ∈ cg.peelMask ca cc 1 R ↔ ¬ (R = 0 ∧ (show Bool from p) = true) := by
  refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans ?_
  rw [crc]; unfold ca; split_ifs with h
  · simp [h]
  · simp [h]
theorem cur {R : Fin 2} (h : CountFlow.UsedReaches cg (fun T q => q ∈ cg.peelMask ca cc 1 T) 0 R) : R = 0 := by
  induction h with
  | refl => rfl
  | step h q hq hm ih =>
    subst ih
    have h1 := (cmk _ _).1 hq
    have h2 : (show Bool from q) = false := Bool.eq_false_of_not_eq_true fun h => h1 ⟨rfl, h⟩
    subst h2
    exact absurd rfl hm
theorem cfl : ∃ N : cg.ProdFun, (∀ R (p : cg.Production R), CountFlow.UsedReaches cg (fun T q => q ∈ cg.peelMask ca cc 1 T) 0 R ∧ p ∈ cg.peelMask ca cc 1 R → 0 < N R p) ∧
      (∀ R (p : cg.Production R), ¬ (CountFlow.UsedReaches cg (fun T q => q ∈ cg.peelMask ca cc 1 T) 0 R ∧ p ∈ cg.peelMask ca cc 1 R) → N R p = 0) ∧
      cg.ConservesFlow N (Pi.single 0 1) ∧ cg.MeetsCountConditions ca (fun _ => 0) N := by
  refine ⟨B8.cN, fun R p h => ?_, fun R p h => ?_, B8.cN_f, fun i => ?_⟩
  · have h1 := cur h.1; subst h1
    rw [B8.cN_e, if_pos ⟨rfl, Bool.eq_false_of_not_eq_true fun h3 => (cmk _ _).1 h.2 ⟨rfl, h3⟩⟩]; exact one_pos
  · rw [B8.cN_e, if_neg]
    rintro ⟨rfl, h2⟩
    exact h ⟨.refl, (cmk _ _).2 fun h3 => by rw [h2] at h3; exact absurd h3.2 (by decide)⟩
  · refine (Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun p _ => ?_).le
    unfold ca; rw [B8.cN_e]; split_ifs with h1 h2 <;> simp_all
theorem cnr : ¬ CountFlow.UsedReaches cg (fun T q => q ∈ cg.peelMask ca cc 1 T) 0 1 := fun h => absurd (cur h) (by decide)
def z0 : ℕ → (Fin 0 → ℝ) × (Unit → ℝ) := fun _ => (fun i => i.elim0, fun _ => 0)
theorem hfl : ∃ N : halt.ProdFun, (∀ R (p : halt.Production R), CountFlow.UsedReaches halt (fun T q => q ∈ halt.peelMask (fun i : Fin 0 => i.elim0) z0 0 T) () R ∧ p ∈ halt.peelMask (fun i : Fin 0 => i.elim0) z0 0 R → 0 < N R p) ∧
      (∀ R (p : halt.Production R), ¬ (CountFlow.UsedReaches halt (fun T q => q ∈ halt.peelMask (fun i : Fin 0 => i.elim0) z0 0 T) () R ∧ p ∈ halt.peelMask (fun i : Fin 0 => i.elim0) z0 0 R) → N R p = 0) ∧
      halt.ConservesFlow N (Pi.single () 1) ∧ halt.MeetsCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) N :=
  ⟨oo, fun _ _ _ => one_pos, fun _ _ h => absurd ⟨.refl, Finset.mem_univ _⟩ h, B8.f_h, mc0⟩
/-! a boundary point of the flow polytope of two stops -/
def N1 (t : ℝ) : T0.two.ProdFun := fun _ p => if (show Fin 2 from p) = 0 then 1 - t else t
theorem N1_m {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : N1 t ∈ {N : T0.two.ProdFun | (∀ (R : Unit) (p : T0.two.Production R), 0 < N R p) ∧ T0.two.ConservesFlow N (Pi.single () 1) ∧ T0.two.MeetsCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) N} := by
  have hp : ∀ (R : Unit) (p : T0.two.Production R), 0 < N1 t R p := fun R p => by unfold N1; split_ifs <;> linarith
  refine ⟨hp, ⟨fun R p => (hp R p).le, fun R => by cases R; simp, fun R => ?_⟩, mc0⟩
  have h3 : T0.two.countInflow (N1 t) R = 0 := by
    unfold Skeleton.countInflow
    exact Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun p _ => by rw [B8.two_flat]; simp
  rw [h3]; cases R
  change ∑ p : Fin 2, N1 t () p = _
  rw [Fin.sum_univ_two]; simp [N1]
theorem N0_m : N1 0 ∈ closure {N : T0.two.ProdFun | (∀ (R : Unit) (p : T0.two.Production R), 0 < N R p) ∧ T0.two.ConservesFlow N (Pi.single () 1) ∧ T0.two.MeetsCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) N} := by
  have hc : Continuous N1 := continuous_pi fun R => continuous_pi fun p => by unfold N1; split_ifs <;> fun_prop
  have ht : Tendsto (fun j : ℕ => N1 (1 / ((j:ℝ) + 1 + 1))) atTop (𝓝 (N1 0)) :=
    (hc.tendsto 0).comp ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun j => N1_m (by positivity) ?_)
  have : (0:ℝ) ≤ j := j.cast_nonneg
  rw [div_lt_one (by positivity)]; linarith
theorem N1_0 : ∃ R p, N1 0 R p = 0 := ⟨(), (1 : Fin 2), if_neg (by decide)⟩
/-! solved charge one -/
theorem pc1 (R : Unit) (p : halt.Production R) : (halt.cutIf false).prodChargeFun oo (fun _ => 1) R p = 1 :=
  (Skeleton.prodChargeFun_apply (G := halt.cutIf false) _ _ _ _).trans (by change (1:ℝ) + ∑ S : Unit, ((0:ℕ):ℝ) * 1 = 1; simp)
theorem tg (N : halt.ProdFun) : halt.MeetsCountConditions (fun i : Fin 0 => i.elim0) (fun i => i.elim0) N ↔ ∀ R : Unit, ∑ p, ((halt.cutIf false).prodChargeFun oo (fun _ => 1) R p - (fun _ : Unit => (1:ℝ)) R) * N R p = 0 :=
  iff_of_true mc0 fun R => Finset.sum_eq_zero fun p _ => (congrArg (fun t => (t - 1) * N R p) (pc1 R p)).trans (by simp)
theorem aff (R : Unit) : ∑ p, haltRows R p * (halt.cutIf false).prodChargeFun oo (fun _ => 1) R p = (fun _ : Unit => (1:ℝ)) R := by
  exact (Finset.sum_congr rfl fun p _ => (congrArg (haltRows R p * ·) (pc1 R p)).trans (mul_one _)).trans (haltRows_proper.2 R)
theorem sdu (R : Unit) (p : halt.Production R) : Real.log (halt.drawnChart false oo oo R p / halt.drawnChart false oo oo R p) = -∑ i : Fin 0, (i.elim0 : ℝ) * (i.elim0 : halt.ProdFun) R p + ∑ S, (halt.mult R p S : ℝ) * (fun _ : Unit => (0:ℝ)) S - (fun _ : Unit => (0:ℝ)) R := by
  rw [dc, haltRows_eq]; simp
theorem sup0 (R : Unit) : DerivationLaw.weightedTreeOp halt (fun R p => halt.drawnChart false oo oo R p * Real.exp (-∑ i : Fin 0, (i.elim0 : ℝ) * (i.elim0 : halt.ProdFun) R p)) (fun _ => 1) R ≤ (fun _ : Unit => (1:ℝ)) R := by
  rw [show (fun (R : Unit) (p : halt.Production R) => halt.drawnChart false oo oo R p * Real.exp (-∑ i : Fin 0, (i.elim0 : ℝ) * (i.elim0 : halt.ProdFun) R p)) = haltRows from B8.dd]
  unfold DerivationLaw.weightedTreeOp
  simp only [one_pow, Finset.prod_const_one, mul_one]; exact (haltRows_proper.2 R).le
/-! certified decisions -/
theorem cdn {g : ℝ} (hg : g ≤ 3/2) (R : Unit) : g * (fun _ : Unit => (1:ℝ)) R ≤ (CornerTransfer.cornerDn bh superRows (fun _ => 0)).mulVec (fun _ => 1) R := by
  rw [mul_one]
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [Fintype.sum_unique]
  refine le_csInf ⟨_, _, B8.supb R, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  have e : q = superRows R := funext fun p => sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (hq.2 p) (abs_nonneg _)))
  rw [e]
  refine hg.trans (le_of_eq ?_)
  have := congrFun superRows_right R
  simpa [Matrix.mulVec, dotProduct, Skeleton.meanMatrix_apply, Dinkelbach.boxObj] using this.symm
theorem supw (R : Unit) : ProbabilityTheory.ConfidenceBox.IsRow (superRows R) := (B8.supb R).1
/-! em, map, m-step -/
theorem emx (d : halt.ObservationData ()) : ChapterVI.emQAt false halt oo d oo oo ≤ ChapterVI.emQAt false halt oo d oo ((1 - (0:ℝ)) • ChapterVI.emStepAt false halt oo oo d oo + (0:ℝ) • (oo : halt.ProdFun)) := by
  rw [show ChapterVI.emStepAt false halt oo oo d oo = oo from B8.h_step false d, sub_zero, one_smul, zero_smul, add_zero]
theorem gto : (halt.cutIf false).IsGatedClosedShare oo := B8.gt B1.ha.productive false
theorem slm : halt.HasFiniteMeanSize sl0 := by rw [halt_prob_eq sl0]; exact B8.h_ms
theorem msc : halt.IsClosedShare (ChapterVI.mStepAt false halt oo oo sl0) :=
  ⟨(ChapterVI.isGatedClosedShare_mStepAt halt () oo B1.ha false oo B8.oo_s sl0 slm).2.2.1.1, (ChapterVI.isGatedClosedShare_mStepAt halt () oo B1.ha false oo B8.oo_s sl0 slm).2.2.1.2⟩
theorem mst : InformationTheory.discreteRelEntropy sl0 (PricedGrammars.Skeleton.repricedMeasureAt false halt oo oo ()) = InformationTheory.discreteRelEntropy sl0 (PricedGrammars.Skeleton.repricedMeasureAt false halt oo (ChapterVI.mStepAt false halt oo oo sl0) ()) := by
  rw [B8.hu msc]
theorem mqe (d : halt.ObservationData ()) : ChapterVI.mapQAt false halt oo oo 1 d oo oo = ChapterVI.mapQAt false halt oo oo 1 d oo (PricedGrammars.Skeleton.mapRoundAt false halt oo oo 1 d oo) := by
  rw [show PricedGrammars.Skeleton.mapRoundAt false halt oo oo 1 d oo = oo from B8.mr d]
/-! copies and mixtures -/
theorem w1 (R : Unit) : ∑ _R' ∈ (B8.i1 : GrammarCoarsening.Refinement halt () halt ()).ruleFiber R, (1:ℝ) = 1 := by
  rw [show (B8.i1 : GrammarCoarsening.Refinement halt () halt ()).ruleFiber R = Finset.univ from Finset.eq_univ_of_forall fun _ => (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩]; simp
theorem w3 (x : (_ : Unit) × Unit) : ∑ _x' ∈ B8.sf.ruleFiber x, (1:ℝ) = 1 := by
  rw [show B8.sf.ruleFiber x = Finset.univ from Finset.eq_univ_of_forall fun _ => (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, Sigma.ext (Subsingleton.elim (α := Unit) _ _) (heq_of_eq (Subsingleton.elim (α := Unit) _ _))⟩]; simp
theorem um_ (R : Unit) (p : halt.Production R) : TendstoInMeasure (0 : Measure Unit) (fun (_ : ℕ) (_ : Unit) => (LawVisitation.uses (halt.drawnChart false oo oo) () p).toReal / 1) atTop fun _ => (LawVisitation.uses (halt.drawnChart false oo oo) () p).toReal := fun ε _ => by simp
theorem hvi : (haltCorpus ()).IsVisited () := by
  obtain ⟨p⟩ : Nonempty (halt.Production ()) := ⟨()⟩
  have hc : ∀ p : halt.Production (), (haltCorpus ()).count () p = 1 := fun p => by
    change ∑ _i : Fin 1, (1:ℝ) * (DerivationLaw.derivProductionCount halt p (haltTreeAt ())).toReal = 1
    rw [← VisitationNeumann.useCount_cast, B1.t_eq (haltTreeAt ()) (A7.leaf halt () p fun _ => rfl), A7.uc_eq]; simp
  exact Finset.sum_pos (fun p _ => by rw [hc]; exact one_pos) ⟨p, Finset.mem_univ _⟩
theorem nh : (0:ℝ≥0) < 1/2 ∧ (1/2 : ℝ≥0) < 1 := ⟨by norm_num, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
abbrev s1 : ℕ → ProbabilityMeasure (rs.Derivation ()) := CappedRamp.stageLaws CappedRamp.RatioCap.size rP DerivationLaw.nodeCount Ramp.exactMeasure 1 1 checkpoints
theorem gr0 (τ τ' : rs.Derivation ()) (_ : DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount τ') (q : ℝ) (_ : 0 ≤ q) (_ : q ≤ 1) :
    (Ramp.exactMeasure : RepeatMeasure (rs.Derivation ())).grad (StageClock.earlierStages checkpoints s1 0) (StageClock.stageDrawCount checkpoints (checkpoints (0 + 1)) 0) τ' q ≤
      (Ramp.exactMeasure : RepeatMeasure (rs.Derivation ())).grad (StageClock.earlierStages checkpoints s1 0) (StageClock.stageDrawCount checkpoints (checkpoints (0 + 1)) 0) τ q := le_rfl
abbrev sfr : ℕ := ChapterV.sweepFrontier rs () rP Ramp.exactMeasure 1 1 checkpoints 0
theorem mono0 (n n' : ℕ) (h : sfr ≤ n) (h' : n ≤ n') : (s1 0 : Measure (rs.Derivation ())) {τ | DerivationLaw.nodeCount τ = n} * (rP : Measure (rs.Derivation ())) {τ | DerivationLaw.nodeCount τ = n'} ≤
    (s1 0 : Measure (rs.Derivation ())) {τ | DerivationLaw.nodeCount τ = n'} * (rP : Measure (rs.Derivation ())) {τ | DerivationLaw.nodeCount τ = n} :=
  ((ChapterV.ratioCap_stageLaws_frontier_floor rs () rs_g B8.lh B8.lh_h.1 B8.lh_h.2.1 B8.lh_h.2.2 rP rfl Ramp.exactMeasure rs_cyc 1 one_pos 1 one_pos checkpoints 1 ck 0 sfr
    ((Nat.card {τ : rs.Derivation () // DerivationLaw.nodeCount τ < sfr} : ℝ) / (checkpoints (0 + 1) : ℝ))
    (div_mul_cancel₀ _ (by have := ck.one_le 1; exact_mod_cast (by omega : checkpoints 1 ≠ 0))).ge le_rfl).1 n n' h h').le
theorem stb : ∃ J : ℕ, CappedRamp.sharpTailBound CappedRamp.RatioCap.size hP DerivationLaw.nodeCount hR eh n0 1 J ≠ ⊤ :=
  (((ChapterV.sizeCap_frontierCertificate halt () haltRows haltRows_proper haltRows_positive haltRows_subcritical hP rfl hR checkpoints 1 ck (fun _ => hP) 0 _ rfl _ rfl 1 0 _ rfl _ rfl).2.2.2.2.2.2.2.1 fun i => i.elim0).eventually_ne ENNReal.zero_ne_top).exists
theorem cmg : (halt.cutIf false).IsGatedClosedShare (ChapterVI.copyMixture halt B8.i1 (fun _ => 1) oo) := by
  have h := GrammarCoarsening.Refinement.isShareVector_copyMixture B8.i1 (m' := oo) B8.oo_s (w := fun _ => 1) (fun _ => zero_le_one) w1
  rw [show ChapterVI.copyMixture halt B8.i1 (fun _ => 1) oo = oo from B8.hu ⟨fun R p => (h.1 R p).le, h.2⟩]; exact gto
theorem cmg3 : (B8.Rr.cutIf false).IsGatedClosedShare (ChapterVI.copyMixture B8.Rr B8.sf (fun _ => 1) oo) := by
  have h := GrammarCoarsening.Refinement.isShareVector_copyMixture B8.sf (m' := oo) B8.oo_s (w := fun _ => 1) (fun _ => zero_le_one) w3
  rw [show ChapterVI.copyMixture B8.Rr B8.sf (fun _ => 1) oo = oo from B8.hug B8.r_ss h.2]; exact B8.gt B8.r_p false
theorem k5 {a b c d e f : Prop} (h : a ∧ b ∧ c ∧ d ∧ e ∧ f) : e := h.2.2.2.2.1
theorem q1 {a b c : Prop} (h : (a ∧ b) ∧ c) : a := h.1.1

end
end HY.Store.C1
