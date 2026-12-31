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
/- StoreC4.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.C4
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
/-! ### more of Chapter V -/
section cv
open Laps
open scoped Classical in
theorem em1 {α : Type*} [Fintype α] (p : α → Prop) (a : α) (h : ∀ x, p x ↔ x = a) : (Finset.univ.filter p) = {a} := by
  ext x; simp [h]
theorem c0 (C : halt.CycComponent) : False := by
  obtain ⟨R, hR, -⟩ := (mem_cycComponents _ _).1 C.2
  exact hR (halt_acyclic R)
abbrev ho : halt.ProdFun := B8.oo
theorem fcP {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {P : G.ProdFun} (h : G.IsProperLaw P) (h' : G.IsSubcriticalLaw P) (σ : DecoratedSkeleton G) (s : V) :
    IsProbabilityMeasure (σ.forcedLaw P h s) := DecoratedSkeleton.isProbabilityMeasure_forcedLaw h s (DecoratedSkeleton.isSubcriticalLaw_rows h h')
theorem nc_nd (d : A6.nc.Derivation 1) : d.prob (A6.r2 (1/2) (1/2)) ≠ 1 := by
  cases d with
  | node p ch =>
    rw [Skeleton.Derivation.prob_node, A6.nc_half p]
    have : ∏ c : (S : Fin 2) × Fin (A6.nc.mult 1 p S), (ch c.1 c.2).prob (A6.r2 (1/2) (1/2)) = 1 := Finset.prod_eq_one fun x _ => by
      obtain ⟨S, i⟩ := x
      have hi : A6.nc.mult (1 : Fin 2) p S = 0 := (show (if (1 : Fin 2) = 0 ∧ (show Fin 2 from p).val = 0 then 1 else 0) = 0 from if_neg (fun h => absurd h.1 (by decide)))
      exact absurd (Nat.lt_of_lt_of_eq i.2 hi) (Nat.not_lt_zero _)
    rw [this]; norm_num
def nct0 : A6.nc.Derivation 0 := .node (show Fin 2 from 1) fun S i => (show Fin 0 from Fin.cast (NoChoiceFallWitness.mult_second 0 S) i).elim0
def lf : rs.Derivation () := .node false fun _ i => (show Fin 0 from i).elim0
theorem sts (p : rs.Production ()) : IsStay rs () p ↔ p = true := by
  constructor
  · rintro ⟨S, -, h⟩
    cases p
    · exact absurd rfl h
    · rfl
  · rintro rfl; exact ⟨(), Condensation.mem_component_self _ _, one_ne_zero⟩
theorem exf : IsExit rs () false := fun h => absurd ((sts _).1 h) (by decide)
theorem exh : IsCyclicExitRule rs () := ⟨rs_loop, false, exf⟩
theorem icc (p : rs.Production ()) (h : IsStay rs () p) : inComponentChildren rs Finset.univ () p = 1 := by
  rw [(sts p).1 h]; unfold inComponentChildren; simp
theorem rs_nc : IsNoChoice rs Finset.univ := fun R _ => ⟨⟨true, (sts _).2 rfl, fun p h => (sts p).1 h⟩, fun p h => icc p h⟩
theorem rs_one (R : Unit) (p : rs.Production R) (h : IsStay rs R p) : ∑ S ∈ (Finset.univ : Finset Unit), rs.mult R p S = 1 := by
  rw [(sts p).1 h]; simp
theorem er1 : exitRuleCount rs Finset.univ = 1 := by
  classical
  unfold exitRuleCount
  rw [Finset.filter_true_of_mem (fun R _ => exh)]; rfl
def sg : Segment rs Finset.univ := ⟨(), Finset.mem_univ _, exh, true, (), one_ne_zero, .arrive (Finset.mem_univ _) exh⟩
open scoped Classical in
theorem fst : (Finset.univ.filter fun q => IsStay rs () q) = {true} := by
  exact em1 _ _ sts
open scoped Classical in
theorem sy1 : stayRow rs B8.lh () true = 1 := by
  unfold stayRow
  have h := sum_keepRow (B8.lh ()) (A := Finset.univ.filter fun q => IsStay rs () q) ⟨true, by rw [fst]; exact Finset.mem_singleton_self _⟩
  have h2 := (Fintype.sum_bool (keepRow (B8.lh ()) (Finset.univ.filter fun q => IsStay rs () q))).symm.trans h
  rwa [keepRow_of_not_mem (i := false) (by rw [fst]; decide), add_zero] at h2
def rnd : Round rs Finset.univ := ⟨fun _ => sg, fun _ _ => rfl⟩
theorem sgm (c : ℝ) : sg.mass B8.lh c = 1 := by
  unfold Segment.mass
  rw [show inComponentChildren rs Finset.univ sg.exitRule sg.stay = 1 from icc true ((sts _).2 rfl)]
  change stayRow rs B8.lh () true * c ^ (1 - 1) * 1 = 1
  rw [sy1]; simp
theorem rrf : 0 < roundFactor rs Finset.univ B8.lh (largestSubtreeMass rs B8.lh Finset.univ) := by
  refine lt_of_lt_of_le ?_ (Round.mass_le_roundFactor B8.lh_h.1 (largestSubtreeMass_nonneg B8.lh_h.1.1 _) (largestSubtreeMass_le_one B8.lh_h.1 _) rnd)
  unfold SegmentChain.mass
  refine Finset.prod_pos fun i _ => ?_
  change 0 < sg.mass _ _
  rw [sgm]; exact one_pos
theorem lmem : (lf : rs.Derivation ()) = lf := rfl
theorem evia : ExitsVia rs Finset.univ lf () false := ⟨Finset.mem_univ _, exf, DerivationNodes.Node.root _, rfl⟩
theorem ht0 : Ramp.headExactTotal ∅ (eF (rs.Derivation ())).lawProfile = 0 := by
  rw [show (eF (rs.Derivation ())).lawProfile = 0 from rfl]; simp [Ramp.headExactTotal, Ramp.profileCollisions, Ramp.pairMass, Ramp.massProfile, Ramp.profileHits]
theorem ne1 {T : Type*} [MeasurableSpace T] {μ : Measure T} {f : T → ℕ} {n : ℕ} {b : Prop} (h : μ (f ⁻¹' {n}) ≠ 0 ∧ b) : ∃ τ, f τ = n := by
  obtain ⟨τ, hτ⟩ := nonempty_of_measure_ne_zero h.1
  exact ⟨τ, hτ⟩
theorem nf {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (C : G.CycComponent) (h : IsForcedComponent (DecoratedSkeleton.unforced G) C) : False := h.elim (fun h => h rfl) fun h => h rfl
theorem rr1 : ChapterV.IsReturnRate rs B8.lh B8.lh () 1 := fun m _ τ τ' _ => by
  have h : ∀ τ : rs.Derivation (), τ.prob B8.lh ≠ 0 := fun τ => by rw [rs_prob]; positivity
  rw [div_self (h _), div_self (h _)]; simp
theorem agr : rs.AgreeWithinSizes B8.lh B8.lh () := ⟨fun _ => 1, fun τ => (one_mul _).symm⟩
/-! a run within half its draws -/
abbrev hl : ℕ → ProbabilityMeasure (rs.Derivation ()) := CappedRamp.stageLaws CappedRamp.RatioCap.size rP DerivationLaw.nodeCount Ramp.exactMeasure (1/2) 1 checkpoints
theorem rfe {V : Type*} [Fintype V] {G : Skeleton V} {s : V} (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ) :
    (Ramp.exactMeasure : RepeatMeasure (G.Derivation s)).runReading (StageClock.runDrawFamily checkpoints law (checkpoints (j + 1))) = (StageClock.runDrawFamily checkpoints law (checkpoints (j + 1))).repeatFraction := by
  refine Ramp.runReading_exactMeasure ?_
  rw [StageClock.drawCount_runDrawFamily]; have := ck.one_le (j+1); omega
theorem hl_h (j : ℕ) : (StageClock.runDrawFamily checkpoints hl (checkpoints (j + 1))).repeatFraction ≤ 1/2 := by
  rw [← rfe]
  exact ((ChapterV.ratioCap_budget_sweep_of_derivations rs () rs_g B8.lh B8.lh_h.1 B8.lh_h.2.1 B8.lh_h.2.2 rP rfl Ramp.exactMeasure checkpoints 1 ck (fun _ => rP) 0 _ rfl _ rfl (1/2) (by norm_num)).2 1 one_pos rs_cyc j).1
abbrev bl : ℕ → ProbabilityMeasure (bh.Derivation ()) := CappedRamp.stageLaws CappedRamp.RatioCap.size bP DerivationLaw.nodeCount Ramp.exactMeasure (1/2) 1 checkpoints
theorem bl_h (j : ℕ) : (StageClock.runDrawFamily checkpoints bl (checkpoints (j + 1))).repeatFraction ≤ 1/2 := by
  rw [← rfe]
  exact ((ChapterV.ratioCap_budget_sweep_of_derivations bh () branchOrHalt_productive bQ bQ_l.1 bQ_l.2.1 bQ_l.2.2 bP rfl Ramp.exactMeasure checkpoints 1 ck (fun _ => bP) 0 _ rfl _ rfl (1/2) (by norm_num)).2 1 one_pos bh_cyc j).1
abbrev bl_U := (ChapterV.ae_tendsto_log_distinctCountUpto_of_budget bh () checkpoints 1 ck bl (1/2) (by norm_num)).2 bl_h
theorem bl_f (n : ℕ) : ChapterV.lawMeanSize bh () (bl (StageClock.stageOf checkpoints n)) ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := ChapterV.size_orderOneGap_sweep_log_upper bh () branchOrHalt_productive bQ bQ_l.1 bQ_l.2.1 bQ_l.2.2 bP rfl Ramp.exactMeasure bg (1/2) (by norm_num) (by norm_num) 1 one_pos
  obtain ⟨m, hm, hn⟩ := ((h checkpoints 1 ck).and (eventually_gt_atTop n)).exists
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm n hn).2.2.2
theorem bl_1 (n : ℕ) : 1 ≤ (ChapterV.lawMeanSize bh () (bl (StageClock.stageOf checkpoints n))).toReal := by
  rw [← ENNReal.toReal_one]
  refine ENNReal.toReal_mono (bl_f n) ?_
  unfold ChapterV.lawMeanSize
  calc (1:ℝ≥0∞) = ∫⁻ _, 1 ∂(bl (StageClock.stageOf checkpoints n) : Measure (bh.Derivation ())) := by simp
    _ ≤ _ := lintegral_mono fun τ => by change (1:ℝ≥0∞) ≤ _; exact_mod_cast one_le_nodeCount τ
theorem bl_s : Tendsto (fun n => Real.log (ChapterV.lawMeanSize bh () (bl (StageClock.stageOf checkpoints n))).toReal / Real.log n) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := mlog
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun x : ℝ => Real.log (max A 1 * x) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => Real.log (max A 1) / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 := h2.add h1
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.log_mul (lt_max_of_lt_right one_pos).ne' hx.ne', add_div]
  refine squeeze_zero' ?_ ?_ (h0.comp hlog)
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Real.log_nonneg (bl_1 n)) hn.le
  · filter_upwards [hlog.eventually_gt_atTop 0, hA] with n hn h
    refine div_le_div_of_nonneg_right (Real.log_le_log (one_pos.trans_le (bl_1 n)) ?_) hn.le
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
    have h5 : A * Real.log n ≤ max A 1 * Real.log n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le
    have h6 : 0 ≤ max A 1 * Real.log n := mul_nonneg (zero_le_one.trans (le_max_right _ _)) hn.le
    rw [ENNReal.toReal_ofReal']; exact max_le h5 h6
/-! copies and counters on the one-derivation grammar -/
abbrev inst (γ : halt.ProdFun) (h : halt.IsAdmissibleGrammar () γ) := (ChapterV.chart_installedShares_eq_maskedRows_unique halt () γ h haltRows haltRows_proper haltRows_positive haltRows_subcritical (DecoratedSkeleton.unforced halt)).2.1
def ims := (inst ho B1.ha).choose
abbrev ims_h := (inst ho B1.ha).choose_spec.1
theorem kall (R : Unit) (p : halt.Production R) : p ∈ (DecoratedSkeleton.unforced halt).keptSet R j0 := by
  unfold DecoratedSkeleton.keptSet
  rw [if_neg (by simp [j0]), if_neg (by simp [j0])]; exact Finset.mem_univ _
abbrev nN (J : ℕ) [NeZero J] := nodeCounter_not_isConstrainRefused (G := halt) (s := ()) (B1.ha.productive ()) J
theorem ctn {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : halt.TreeAutomaton Q) (hs : ¬ 𝒜.IsConstrainRefused ()) : Nonempty ((𝒜.constrainedGrammar () hs).Derivation (𝒜.constrainedStart () hs)) :=
  (Skeleton.nonempty_derivation_iff _ _).2 (((𝒜.constrained_admissible ()).2 hs).1.2 _)
theorem cts {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : halt.TreeAutomaton Q) (hs : ¬ 𝒜.IsConstrainRefused ()) : Subsingleton ((𝒜.constrainedGrammar () hs).Derivation (𝒜.constrainedStart () hs)) :=
  ⟨fun a b => 𝒜.constrainedForget_injective () hs (B1.conF_h _ _ hs a) ((B1.conF_h _ _ hs b).trans (congrArg some (B1.t_eq _ _)))⟩
theorem st00 (hs : ¬ (halt.nodeCounter 2).IsConstrainRefused ()) (i : ((halt.nodeCounter 2).constrainedGrammar () hs).Production ((halt.nodeCounter 2).constrainedStart () hs)) : i.1 = (⟨0, by norm_num⟩ : Fin 2) := by
  have h := i.2
  have h1 := ((@Finset.mem_filter _ _ (_) _ _).1 h).2 (some ⟨(), i.1⟩) (by
    change (if _ then 1 else 0) ≠ 0
    exact ne_of_eq_of_ne (if_pos rfl) one_ne_zero)
  cases h1 with
  | step p hp _ =>
    have h2 := (Finset.mem_filter.1 hp).2
    refine h2.symm.trans (Fin.ext ?_)
    haveI : IsEmpty ((S : Unit) × Fin (halt.mult () p.1 S)) := ⟨fun x => (show Fin 0 from x.2).elim0⟩
    change min (∑ x : ((S : Unit) × Fin (halt.mult () p.1 S)), _) (2 - 1) = 0
    simp
def x0 : (_ : Unit) × Fin 2 := ⟨(), ⟨0, by norm_num⟩⟩
theorem x0_h (hs : ¬ (halt.nodeCounter 2).IsConstrainRefused ()) : some x0 ∈ (TreeAutomaton.productStart halt (Fin 2) ()).keptReachSet ((halt.nodeCounter 2).constraintKept ()) none ((halt.nodeCounter 2).isMaskProductive_of_not_isConstrainRefused hs) := by
  have h := B2.cm (halt.nodeCounter 2) () hs (Classical.arbitrary _)
  rw [st00 hs] at h; exact h
theorem cnk (J : ℕ) [NeZero J] : ClassInvariantLaw.classNormalizer (hP : Measure (halt.Derivation ())) (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞)) (fun c => ((fun _ : ℕ => (1:ℝ)) c.toNat).toNNReal) = 1 := by
  unfold ClassInvariantLaw.classNormalizer
  simp only [Real.toNNReal_one, ENNReal.coe_one, one_mul]
  have := Measure.tsum_indicator_apply_singleton (hP : Measure (halt.Derivation ())) Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at this
  rw [this]; exact measure_univ
theorem flw (J : ℕ) [NeZero J] : (hP : Measure (halt.Derivation ())) = ClassInvariantLaw.factorLaw (hP : Measure (halt.Derivation ())) (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount (J : ℕ∞)) (fun c => ((fun _ : ℕ => (1:ℝ)) c.toNat).toNNReal) := by
  unfold ClassInvariantLaw.factorLaw
  rw [cnk]; simp only [Real.toNNReal_one, ENNReal.coe_one, inv_one, one_smul]
  exact (withDensity_one).symm
theorem flw1 : (hP : Measure (halt.Derivation ())) = ClassInvariantLaw.factorLaw (hP : Measure (halt.Derivation ())) DerivationLaw.nodeCount (fun _ => 1) := by
  unfold ClassInvariantLaw.factorLaw
  rw [cn1]; simp only [ENNReal.coe_one, inv_one, one_smul]
  exact (withDensity_one).symm
abbrev N6 : ℕ → ℕ := StageClock.roundedCheckpoints 6 id
theorem N6s : StageClock.IsSlackCheckpoints N6 1 := ⟨by norm_num [StageClock.roundedCheckpoints], le_rfl, fun j => Nat.le_ceil _, fun j => (Nat.ceil_lt_add_one (by positivity)).le⟩
theorem x11 : StageClock.certifiedLength N6 0 = 11 := by
  have h1 : ⌈Real.exp 1 * ((6:ℕ):ℝ)⌉₊ = 17 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; push_cast
    constructor <;> nlinarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]
  change ⌈Real.exp 1 * ((6:ℕ):ℝ)⌉₊ - 6 = 11
  rw [h1]
/-- a grammar with one derivation from `s`, of two nodes -/
theorem st2 {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (h' : G.IsSubcriticalLaw Q) (h1 : Subsingleton (G.Derivation s))
    (h2 : ∀ τ : G.Derivation s, DerivationLaw.nodeCount τ = 2) (β : ℝ) (hβ : 0 ≤ β) : G.strataSum Q s 2 β = 1 := by
  haveI : IsProbabilityMeasure (G.derivationMeasure Q h s) := (A6.pm h h' s).2
  obtain ⟨τ⟩ : Nonempty (G.Derivation s) := nonempty_of_isProbabilityMeasure (G.derivationMeasure Q h s)
  have e : ENNReal.ofReal (τ.prob Q) = 1 := by
    rw [← RootConditioning.derivationMeasure_singleton G h h' τ, show ({τ} : Set (G.Derivation s)) = Set.univ from Set.eq_univ_of_forall fun x => Subsingleton.elim _ _]; exact measure_univ
  unfold Skeleton.strataSum
  rw [tsum_eq_single τ fun σ hσ => absurd (Subsingleton.elim _ _) hσ, if_pos (h2 τ), e, ENNReal.one_rpow]
def g2 : WideningGrid.Tuple := ⟨2, 1, 10/11, 11, 1/11, 1⟩
theorem g2_mem : g2 ∈ A2.grid.gridTuples ((11:ℕ):ℝ) := by
  have hl : 1 ≤ Real.log 11 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hK : A2.grid.K ((11:ℕ):ℝ) = 11 := by change ⌈((11:ℕ) : ℝ)⌉₊ = 11; exact Nat.ceil_natCast 11
  have ha : A2.grid.aMin ((11:ℕ):ℝ) = 11⁻¹ := by change (((11:ℕ):ℝ))⁻¹ = _; norm_num
  have hb : A2.grid.aMax ((11:ℕ):ℝ) = 11 := by change (((11:ℕ):ℝ)) = _; norm_num
  have o1 : WideningGrid.OnLattice 11 (1/11) := ⟨1, by norm_num⟩
  have o2 : WideningGrid.OnLattice 11 1 := ⟨11, by norm_num⟩
  have o3 : WideningGrid.OnLattice 11 (10/11) := ⟨10, by norm_num⟩
  have o4 : WideningGrid.OnLattice 11 11 := ⟨121, by norm_num⟩
  rw [WideningGrid.mem_gridTuples_iff, hK, ha, hb]
  refine ⟨by norm_num, ⟨by norm_num [g2], ?_⟩, ⟨by norm_num [g2], by norm_num [g2]⟩, ⟨by norm_num [g2], by norm_num [g2]⟩, ⟨by norm_num [g2], by norm_num [g2]⟩,
    ⟨by norm_num [g2], by norm_num [g2]⟩, ⟨by norm_num [g2], by norm_num [g2]⟩, o1, o2, o3, o4, o2⟩
  rw [div_inv_eq_mul]; norm_num [g2]; linarith
theorem g2_q (S : ℕ → ℝ → ℝ≥0∞) (e : ∀ β, 0 ≤ β → S 2 β = 1) : WideningGrid.Qualifies S ((11:ℕ):ℝ) g2 := by
  have e1 : S g2.n (g2.β - g2.u) = 1 := e _ (by norm_num [g2])
  have e2 : S g2.n (g2.β + g2.u') = 1 := e _ (by norm_num [g2])
  have e3 : S g2.n g2.β = 1 := e _ (by norm_num [g2])
  have hx : ∀ t : ℝ, 0 < t → Real.exp (-t) ≤ 1 / (1 + t) := fun t ht => by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
  refine ⟨by rw [e1]; exact ENNReal.one_ne_top, by rw [e2]; exact ENNReal.one_ne_top, by rw [e3]; norm_num, ?_, ?_⟩
  · have h3 : Real.exp (24/11) ≤ 11 := by
      have h4 : Real.exp (24/11) = Real.exp 1 * Real.exp 1 * Real.exp (2/11) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h5 : Real.exp (2/11) ≤ 11/9 := by
        have := hx (2/11) (by norm_num)
        have h6 : 1 - 2/11 ≤ Real.exp (-(2/11)) := by linarith [Real.add_one_le_exp (-(2/11:ℝ))]
        have h7 : Real.exp (2/11) * Real.exp (-(2/11)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (2/11:ℝ)]
      rw [h4]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos (2/11:ℝ), mul_pos (Real.exp_pos 1) (Real.exp_pos 1)]
    refine (Real.exp_le_exp.2 ?_).trans (h3.trans (by norm_num)); norm_num [g2]
  · unfold WideningGrid.epsPlus WideningGrid.epsMinus
    rw [e1, e2, e3]
    have a1 := hx (240/121) (by norm_num); have a2 := hx 20 (by norm_num)
    have f1 : -(g2.u * (g2.a + g2.δ) * g2.n) = -(240/121) := by norm_num [g2]
    have f2 : g2.u' * (g2.a - g2.δ) * g2.n = -20 := by norm_num [g2]
    rw [f1, f2]; simp only [ENNReal.toReal_one, mul_one, div_one]
    refine (add_le_add a1 a2).trans_lt (by norm_num)
theorem n2' {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : halt.TreeAutomaton Q) (hs : ¬ 𝒜.IsConstrainRefused ()) (τ : (𝒜.constrainedGrammar () hs).Derivation (𝒜.constrainedStart () hs)) : DerivationLaw.nodeCount τ = 2 := by
  rw [𝒜.nodeCount_constrainedForget () hs (B1.conF_h 𝒜 () hs τ), h_nc]
theorem q21 : ∃ p ∈ A2.grid.gridTuples (StageClock.certifiedLength N6 0), WideningGrid.Qualifies ((halt.counterSkeleton () 1 (nN 1)).strataSum (halt.counterLaw () 1 (nN 1) haltRows (fun _ => 1)) (halt.counterStart () 1 (nN 1))) (StageClock.certifiedLength N6 0) p := by
  rw [x11]
  have h := (ChapterV.counterLaw_safe_existsUnique_chart halt () B1.ha.productive haltRows haltRows_proper haltRows_positive haltRows_subcritical hP rfl 1).1 (fun _ => 1) (fun _ => one_pos)
  exact ⟨g2, g2_mem, g2_q _ fun β hβ => st2 h.1 h.2.2.1 (cts _ _) (n2' _ _) β hβ⟩
theorem q22 (hs) : ∃ p ∈ A2.grid.gridTuples (StageClock.certifiedLength N6 0), WideningGrid.Qualifies ((halt.maskedCounterSkeleton () 1 (Skeleton.positiveClasses 1 (fun _ => 1)) hs).strataSum (halt.maskedCounterLaw () 1 (Skeleton.positiveClasses 1 (fun _ => 1)) hs haltRows (fun _ => 1)) (halt.maskedCounterStart () 1 (Skeleton.positiveClasses 1 (fun _ => 1)) hs)) (StageClock.certifiedLength N6 0) p := by
  rw [x11]
  have h := (ChapterV.counterLaw_safe_existsUnique_chart halt () B1.ha.productive haltRows haltRows_proper haltRows_positive haltRows_subcritical hP rfl 1).2 (fun _ => 1) (by rw [cnk]; exact one_ne_zero)
  exact ⟨g2, g2_mem, g2_q _ fun β hβ => st2 h.1 h.2.2.1 (cts _ _) (n2' _ _) β hβ⟩
/-! pricing the self loop to the half law -/
def cm : rs.ProdFun := rs.chartInv (fun _ _ => 1) B8.lh
theorem cm_h : rs.IsShareVector cm := ChargedChartBijection.isShareVector_chartInv (fun _ _ => one_pos) B8.lh_h.1 B8.lh_h.2.1 B8.lh_h.2.2
theorem cm_c : rs.chart (fun _ _ => 1) cm = B8.lh := ChargedChartBijection.chart_chartInv (fun _ _ => one_pos) B8.lh_h.1 B8.lh_h.2.1 B8.lh_h.2.2
theorem cm_p : rs.IsProperLaw (rs.chart (fun _ _ => 1) cm) := by rw [cm_c]; exact B8.lh_h.1
theorem cm_e : rs.derivationMeasure (rs.chart (fun _ _ => 1) cm) cm_p () = (Ramp.truncatedProjection rP DerivationLaw.nodeCount ((0:ℕ):ℕ∞) Ramp.exactMeasure (StageClock.earlierStages checkpoints (fun _ => rP) 0) (StageClock.stageDrawCount checkpoints (checkpoints (0 + 1)) 0) 0 : Measure (rs.Derivation ())) := by
  rw [Ramp.truncatedProjection_zero _ _ _ _ (fun k _ => k.elim0) ((by norm_num : 1 ≤ 2).trans (ck.two_le_stageDrawCount 0))]
  change _ = rs.derivationMeasure B8.lh B8.lh_h.1 ()
  congr 1; exact cm_c
theorem oo_p : rs.IsProperLaw (rs.chart B8.oo B8.oo) := (ChargedChartBijection.chart_mem rs_g (charge_one rs) (B8.oo_s (G := rs))).1
theorem cyn : ∃ x : DerivationNodes.Node lf, ¬ IsAcyclicComponent rs x.rule := ⟨.root _, rs_loop⟩
/-! laws of exponent one -/
abbrev tl (j : ℕ) : ProbabilityMeasure (tw.Derivation ()) := A6.pm (tQ_p j) (tQ_s j) ()
theorem tl_e : StageClock.lawStageExponent checkpoints tl = ChapterV.rowStageExponent tw () checkpoints tQ := by
  funext j
  unfold StageClock.lawStageExponent ChapterV.rowStageExponent
  rw [← Skeleton.lawCountingFunction_derivationMeasure tw (tQ_p j) (tQ_s j)]; rfl
theorem tl1 : Tendsto (StageClock.lawStageExponent checkpoints tl) atTop (𝓝 1) := by rw [tl_e]; exact tE1
theorem tl2 : 0 < liminf (StageClock.lawStageExponent checkpoints tl) atTop := by rw [tl_e]; exact tE2
theorem lh1 (R : Unit) (p : rs.Production R) : B8.lh R p = 1/2 := by cases p <;> norm_num [B8.lh, StayExitInference.law]
/-! the bounded certificate -/
def ep : ℝ := Real.exp (-(gT.u * (gT.a + gT.δ) * gT.n)) * 1
def em : ℝ := Real.exp (gT.u' * (gT.a - gT.δ) * gT.n) * 1
theorem epm : ep + em < 1 := by
  have h := gT_q.2.2.2.2
  unfold WideningGrid.epsPlus WideningGrid.epsMinus at h
  have e : ∀ β, halt.strataSum haltRows () gT.n β = 1 := h_st
  rw [e, e, e] at h; simpa [ep, em] using h
def rh : ℝ := (1 - ep - em) * 1 * Real.exp (gT.β * (gT.a - gT.δ) * gT.n)
theorem rh_p : 0 < rh := mul_pos (by linarith [epm]) (Real.exp_pos _)
def vv : ℝ := Real.logb 10 rh
theorem vv_h : (10:ℝ) ^ vv ≤ rh := (Real.rpow_logb (by norm_num) (by norm_num) rh_p).le
def L1 : Unit → ℕ → ℝ≥0∞ := fun _ n => if n = 1 then 1 else 0
theorem e1p (β : ℝ) (R : Unit) (p : halt.Production R) : ENNReal.ofReal (haltRows R p) ^ β = 1 := by rw [haltRows_eq]; simp
theorem rec1 (R : Unit) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ gT.n) : ∑ p : halt.Production R, (1:ℝ≥0∞) * ∑' f : {f : ((S : Unit) × Fin (halt.mult R p S)) → ℕ // ∑ i, f i = n - 1}, ∏ i, L1 i.fst (f.1 i) = L1 R n := by
  have hn : n = 1 := le_antisymm h2 h1
  subst hn
  have hp : ∀ p : halt.Production R, ∑' f : {f : ((S : Unit) × Fin (halt.mult R p S)) → ℕ // ∑ i, f i = 1 - 1}, ∏ i, L1 i.fst (f.1 i) = 1 := fun p => by
    haveI : IsEmpty ((S : Unit) × Fin (halt.mult R p S)) := ⟨fun x => (show Fin 0 from x.2).elim0⟩
    haveI : Unique {f : ((S : Unit) × Fin (halt.mult R p S)) → ℕ // ∑ i, f i = 1 - 1} := ⟨⟨⟨isEmptyElim, by simp⟩⟩, fun f => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [tsum_fintype]; simp
  simp only [hp, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [show L1 R 1 = 1 from if_pos rfl]
  change ((halt.n R : ℕ) : ℝ≥0∞) = 1; simp [Skeleton.n]
theorem L1s : L1 () gT.n = 1 := if_pos rfl
def ea : ChapterV.exactRepeatGrammar.ProdFun := fun _ => ![1/2, 1/4, 1/4]
def eb : ChapterV.exactRepeatGrammar.ProdFun := fun _ => ![1/6, 5/12, 5/12]
theorem ea_p : ChapterV.exactRepeatGrammar.IsProperLaw ea := ⟨fun R p => by fin_cases p <;> norm_num [ea], fun R => (Fin.sum_univ_three (M := ℝ) (ea R)).trans (show (1/2:ℝ) + 1/4 + 1/4 = 1 by norm_num)⟩
theorem eb_p : ChapterV.exactRepeatGrammar.IsProperLaw eb := ⟨fun R p => by fin_cases p <;> norm_num [eb], fun R => (Fin.sum_univ_three (M := ℝ) (eb R)).trans (show (1/6:ℝ) + 5/12 + 5/12 = 1 by norm_num)⟩
theorem halt_dx : halt.discoveryExponent haltRows () < 1 := PricedDiscoveryLaw.discoveryExponent_lt_one haltRows_drawn ()
theorem dps : ChapterV.decoratedPoweredSum (DecoratedSkeleton.unforced halt) haltRows 1 () ≠ ⊤ := by
  unfold ChapterV.decoratedPoweredSum
  refine ENNReal.sum_ne_top.2 fun v _ => ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_one ENNReal.ofReal_ne_top) ?_
  have h := DecoratedSkeleton.isProperLaw_rows (σ := DecoratedSkeleton.unforced halt) haltRows_proper.1
  have h' := DecoratedSkeleton.isSubcriticalLaw_rows (σ := DecoratedSkeleton.unforced halt) haltRows_proper haltRows_subcritical
  haveI : IsProbabilityMeasure ((DecoratedSkeleton.unforced halt).replicate.derivationMeasure _ h ⟨(), v⟩) := (A6.pm h h' _).2
  unfold Skeleton.poweredSum
  simp only [ENNReal.rpow_one]
  have : ∀ τ, ENNReal.ofReal (Skeleton.Derivation.prob ((DecoratedSkeleton.unforced halt).rows haltRows) τ) = ((DecoratedSkeleton.unforced halt).replicate.derivationMeasure _ h ⟨(), v⟩) {τ} := fun τ => (RootConditioning.derivationMeasure_singleton _ h h' τ).symm
  simp only [this]
  have h3 := Measure.tsum_indicator_apply_singleton ((DecoratedSkeleton.unforced halt).replicate.derivationMeasure _ h ⟨(), v⟩) Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at h3
  rw [h3, measure_univ]; exact ENNReal.one_ne_top
theorem nev : (DecoratedSkeleton.unforced halt).replicate.derivationMeasure ((DecoratedSkeleton.unforced halt).rows haltRows) (DecoratedSkeleton.isProperLaw_rows haltRows_proper.1) ⟨(), j0⟩ ((DecoratedSkeleton.unforced halt).replicate.nodeAtEvent ⟨(), j0⟩ []) ≠ 0 := by
  have h := DecoratedSkeleton.isProperLaw_rows (σ := DecoratedSkeleton.unforced halt) haltRows_proper.1
  have h' := DecoratedSkeleton.isSubcriticalLaw_rows (σ := DecoratedSkeleton.unforced halt) haltRows_proper haltRows_subcritical
  haveI : IsProbabilityMeasure ((DecoratedSkeleton.unforced halt).replicate.derivationMeasure _ h ⟨(), j0⟩) := (A6.pm h h' _).2
  rw [show (DecoratedSkeleton.unforced halt).replicate.nodeAtEvent ⟨(), j0⟩ [] = Set.univ from Set.eq_univ_of_forall fun τ => ⟨.root _, rfl⟩, measure_univ]; exact one_ne_zero
theorem m1n : (hP : Measure (halt.Derivation ())) (DerivationLaw.nodeCount ⁻¹' {1}) ≠ 0 := by
  rw [show (DerivationLaw.nodeCount ⁻¹' {1} : Set (halt.Derivation ())) = Set.univ from Set.eq_univ_of_forall fun τ => h_nc τ, measure_univ]; exact one_ne_zero
theorem ql0 (J : ℕ∞) : Ramp.truncatedProjection hP DerivationLaw.nodeCount J hR eh n0 0 = hP := Subtype.ext (Ramp.truncatedProjection_zero _ _ _ _ (fun k _ => k.elim0) ((by norm_num : 1 ≤ 2).trans (ck.two_le_stageDrawCount 0)))
end cv
/-! ### Chapter IX: the one-derivation grammar and the critical grammar -/
section ctb
open CountableSkeleton
theorem ext_pos {V : Type*} {G : CountableSkeleton V} {Q : ∀ R, G.Production R → ℝ≥0∞} {x : V} (p : G.Production x) (hp : Q x p ≠ 0)
    (h : ∀ y, G.mult x p y ≠ 0 → G.extinctionVector Q y ≠ 0) : G.extinctionVector Q x ≠ 0 := by
  rw [← generatingMap_extinctionVector, generatingMap_apply]
  intro h0
  rcases mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h0 p) with h1 | h1
  · exact hp h1
  · obtain ⟨S, hS, h2⟩ := Finset.prod_eq_zero_iff.1 h1
    exact h S (Finsupp.mem_support_iff.1 hS) (pow_eq_zero_iff (Finsupp.mem_support_iff.1 hS) |>.1 h2)
theorem hm0 (R : Unit) (p : haltK.Production R) : haltK.mult R p = 0 := Finsupp.ext fun S => rfl
theorem hmm (Q : ∀ R, haltK.Production R → ℝ≥0∞) : haltK.meanMatrix Q = 0 := A3.mm_zero _ _ hm0
instance hsb (R : Unit) : Subsingleton (haltK.Production R) := inferInstanceAs (Subsingleton (halt.Production R))
theorem hrw (Q : haltK.ProperLaw) (R : Unit) (p : haltK.Production R) : Q.rows R p = 1 := by
  have h := Q.tsum_rows R
  rwa [tsum_eq_single p fun q hq => absurd (Subsingleton.elim _ _) hq] at h
theorem hxt (Q : haltK.ProperLaw) (R : Unit) : haltK.extinctionVector Q.rows R = 1 := by
  rw [show Q.rows = haltKLaw.rows from funext fun R => funext fun p => (hrw Q R p).trans (hrw _ R p).symm]
  exact congrFun haltKLaw_finishing R
abbrev hkl := haltK_lfp
abbrev hks := haltK.chargedLfp haltKCharge haltKShares
theorem hexact : haltK.IsExactAt haltKCharge haltKShares hks := by
  have h : ∀ K : NonnegKernel Unit, K = 0 → ∀ x : Unit → ℝ≥0∞, (⨅ n, K ^ n • x) = 0 := by
    rintro _ rfl x
    refine le_antisymm ((iInf_le _ 1).trans ?_) bot_le
    rw [pow_one, A3.K0_smul]
  exact h _ (hmm _) _
theorem hgr : haltK.globalRate haltKLaw.rows () = 0 := by
  unfold CountableSkeleton.globalRate; rw [hmm]; exact NonnegKernel.rowGrowthRate_zero _
theorem dls : ∃ L, L ∈ haltK.dialLimitSet haltKCharge haltKLaw () := by
  unfold CountableSkeleton.dialLimitSet
  haveI : (𝓝[>] haltK.globalRate haltKLaw.rows ()).NeBot := by rw [hgr]; infer_instance
  obtain ⟨L, -, h⟩ := isCompact_univ.exists_mapClusterPt (f := 𝓝[>] haltK.globalRate haltKLaw.rows ()) (u := fun s => haltK.shareScaleReadOff haltKCharge s haltKLaw ()) (by simp)
  exact ⟨L, h⟩
theorem hdc (Q : haltK.ProperLaw) (s : ℝ≥0∞) (R : Unit) : haltK.discountedExpectedCharge haltKCharge Q.rows s R = s⁻¹ := by
  unfold CountableSkeleton.discountedExpectedCharge
  rw [hmm, smul_zero, A3.pot_zero]
  change s⁻¹ * haltK.chargePerNode haltKCharge Q.rows R = s⁻¹
  unfold CountableSkeleton.chargePerNode
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq, hrw]
  simp [haltKCharge]
/-! the critical law: the mean matrix is the identity -/
theorem cmm : boomC.meanMatrix critLaw.rows = 1 := by
  funext R S
  have e : ∀ p, critLaw.rows R p = 2⁻¹ := fun p => by
    change ENNReal.ofReal (critRows R p) = _
    rw [B8.cr_h, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [CountableSkeleton.meanMatrix_apply]
  simp only [e]
  refine (tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _).trans ((Fin.sum_univ_two (M := ℝ≥0∞) _).trans ?_)
  rw [show boomC.mult R (0 : Fin 2) S = 2 from rfl, show boomC.mult R (1 : Fin 2) S = 0 from rfl, show (1 : NonnegKernel Unit) R S = 1 from NonnegKernel.one_apply_self _]
  simp [ENNReal.inv_mul_cancel]
theorem cpow (n : ℕ) (R S : Unit) : (boomC.meanMatrix critLaw.rows ^ n) R S = 1 := by
  rw [cmm, one_pow]; exact NonnegKernel.one_apply_self _
theorem cloc (R : Unit) : boomC.localRate critLaw.rows R = 1 := by
  unfold CountableSkeleton.localRate NonnegKernel.convergenceNorm
  simp [cpow]
theorem c1s (f : Unit → ℝ≥0∞) : boomC.meanMatrix critLaw.rows • f = f := by rw [cmm, one_smul]
def cPv : (boomC.meanMatrix critLaw.rows).BoundedPerronVector := ⟨1, 1, by rw [c1s, one_smul], ⟨1, one_pos, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
theorem clb (R : Unit) : boomC.IsLightBlock critLaw.rows R :=
  cPv.hasTabooGap (n := 1) (c := 1) ENNReal.one_ne_top one_ne_zero one_ne_zero fun i => (cpow 1 i R).ge
theorem cde : (boomC.meanMatrix critLaw.rows).IsDoeblin 1 1 (PMF.pure ()) := ⟨le_rfl, one_pos, fun i j => by rw [cpow]; simp⟩
theorem ctr (u : Unit → ℝ≥0∞) : (boomC.meanMatrix critLaw.rows).transpose • u = u := by
  rw [cmm]
  refine funext fun R => ?_
  change ∑' S, (1 : NonnegKernel Unit) S R * u S = u R
  rw [tsum_fintype]; simp [NonnegKernel.one_apply]
theorem cex (R : Unit) : 0 < boomC.extinctionVector critLaw.rows R := by
  refine pos_iff_ne_zero.2 (ext_pos (show Fin 2 from 1) (critLaw_positive R (show Fin 2 from 1)).ne' fun y hy => absurd (show (if ((1 : Fin 2) : ℕ) = 0 then 2 else 0) = 0 from if_neg (by decide)) hy)
/-! fragments of the branching grammar: the branch with its two references, and the stop -/
def fsy : boomC.FragmentSystem Set.univ := ⟨{x | ∃ p, x = ⟨(), Fragment.ofProduction p⟩}, by rintro _ ⟨p, rfl⟩; trivial, fun _ _ _ _ => trivial, fun R _ => ⟨Fragment.ofProduction (show Fin 2 from 0), ⟨_, rfl⟩⟩⟩
def F1 : fsy.FragmentSet ⟨(), trivial⟩ := ⟨Fragment.ofProduction (show Fin 2 from 0), ⟨_, rfl⟩⟩
theorem bm2 : boomC.mult () (show Fin 2 from 0) () = 2 := rfl
def Fh : F1.1.Hole := (⟨⟨⟨(), Finsupp.mem_support_iff.2 (bm2.trans_ne two_ne_zero)⟩, ⟨0, bm2.symm ▸ two_pos⟩⟩, PUnit.unit⟩ : Σ x : boomC.ChildRef (R := ()) (show Fin 2 from 0), (Fragment.hole (G := boomC) x.1.1).Hole)
theorem fmn (p : boomC.Production ()) : Fragment.mass critLaw.rows (Fragment.ofProduction p) = critLaw.rows () p := by
  unfold Fragment.ofProduction Fragment.mass
  rw [Finset.prod_eq_one fun S _ => Finset.prod_eq_one fun i _ => by unfold Fragment.mass; rfl, mul_one]
theorem F1n : Fragment.mass critLaw.rows F1.1 ≠ 0 := by
  rw [show F1.1 = Fragment.ofProduction (show Fin 2 from 0) from rfl, fmn]; exact (critLaw_positive () _).ne'
theorem F1t (R : (Set.univ : Set Unit)) : ∑' F' : fsy.FragmentSet R, Fragment.mass critLaw.rows F'.1 ≠ ⊤ := by
  obtain ⟨⟨⟩, hR⟩ := R
  have h1 : Function.Surjective (fun p : boomC.Production () => (⟨Fragment.ofProduction p, ⟨p, rfl⟩⟩ : fsy.FragmentSet ⟨(), hR⟩)) := by
    rintro ⟨F, p, h⟩
    exact ⟨p, Subtype.ext (eq_of_heq (Sigma.mk.inj h).2).symm⟩
  haveI : Finite (boomC.Production ()) := inferInstanceAs (Finite (Fin 2))
  haveI := Finite.of_surjective _ h1
  haveI := Fintype.ofFinite (fsy.FragmentSet ⟨(), hR⟩)
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun F _ => ?_
  obtain ⟨p, rfl⟩ := h1 F
  rw [fmn]; exact ne_top_of_le_ne_top ENNReal.one_ne_top ((critLaw.productionLaw ()).coe_le_one _)

/-! the counter copies -/
section
open CountableSkeleton.LabeledCopy CountableSkeleton.CappedCounterWitness
theorem emz : IsEmpty (Σ S : (binaryLoop.mult () false).support, Fin (binaryLoop.mult () false S)) := ⟨fun x => (Finsupp.mem_support_iff.1 x.1.2) rfl⟩
theorem hstep (c) : sizeStep binaryLoop () false c = 1 := by
  haveI := emz
  unfold sizeStep; rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
theorem hcap (c) : cappedSizeStep binaryLoop 3 () false c = 1 := by
  haveI := emz
  unfold cappedSizeStep; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
theorem cop (δ : ∀ R (p : binaryLoop.Production R), ValueTuple binaryLoop (fun _ => ℕ) p → ℕ) (hδ : ∀ c, δ () false c = 1) (f : ℕ → ℝ≥0∞) (hf : f 1 ≠ 0) :
    counterCopy.extinctionVector (maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows δ () f) none ≠ 0 := by
  refine ext_pos (ULift.up 1) hf fun y hy => ?_
  have hy' : y = some ⟨(), 1⟩ := by
    by_contra h
    exact hy (Finsupp.single_eq_of_ne h)
  subst hy'
  refine ext_pos (⟨false, fun z => 1⟩ : ReplicatedProduction binaryLoop (fun _ => ℕ) ()) ?_ fun y hy => ?_
  · have e : maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows δ () f (some ⟨(), 1⟩) (⟨false, fun z => 1⟩ : ReplicatedProduction binaryLoop (fun _ => ℕ) ()) = PMF.uniformOfFintype Bool false := if_pos (hδ _)
    rw [e]; simp
  · refine absurd ?_ hy
    haveI := emz
    change (copyMult binaryLoop (fun _ => ℕ) (R := ()) ⟨false, fun z => 1⟩) y = 0
    unfold copyMult
    rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
end
/-! automata -/
theorem hrA (R i : Unit) (_ : (some () : Option Unit) = some i) : haltK.countVectorLaw haltKLaw.rows R = A3.auto.rowLaw i := by
  funext b
  unfold ChildAutomaton.rowLaw CountableSkeleton.countVectorLaw
  rw [tsum_eq_single A3.autoRun fun r hr => absurd (A3.auto_run i r) hr, tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq]
  have hm := hm0 R (default : halt.Production R)
  have e : A3.autoRun.mult = 0 := rfl
  have e2 : A3.autoRun.mass = 1 := by simp [A3.autoRun, ChildAutomaton.Run.mass, A3.auto]
  rw [e, e2]
  by_cases h : (0 : Unit →₀ ℕ) = b
  · exact (Set.indicator_of_mem (s := {p : haltK.Production R | haltK.mult R p = b}) (hm.trans h) _).trans ((hrw _ _ _).trans (if_pos h).symm)
  · exact (Set.indicator_of_notMem (s := {p : haltK.Production R | haltK.mult R p = b}) (fun h' => h (hm.symm.trans h')) _).trans (if_neg h).symm
/-! merges -/
def pss : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ b := if b then Finsupp.single true 1 else 0
theorem pss_m : passStop.IsBisimulationMerge pss 0 (fun n => decide (n ≠ 0)) (fun _ b => b) where
  surjective b := by cases b; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  start_fiber R h := by simpa using h
  bijective _ := Function.bijective_id
  mult_eq R p := by
    cases p
    · change 0 = Finsupp.mapDomain _ (Finsupp.single _ 0); simp
    · change Finsupp.single true 1 = Finsupp.mapDomain _ (Finsupp.single _ 1)
      rw [Finsupp.mapDomain_single]; simp
theorem mid {V : Type*} (G : CountableSkeleton V) (s : V) : G.IsBisimulationMerge G s id (fun _ p => p) :=
  ⟨Function.surjective_id, fun _ h => h, fun _ => Function.bijective_id, fun _ _ => Finsupp.mapDomain_id.symm⟩
end ctb
/-! ### the rest -/
section cw
open CountableSkeleton
theorem lh_d : rs.IsDrawnRows B8.lh := Or.inl ⟨priced rs rs_g (charge_one rs) cm_h, cm_c⟩
theorem N12 : checkpoints (0 + 1) ≤ checkpoints (0 + 2) := by
  have h := ck.exp_mul_le 1
  have h2 : (checkpoints 1 : ℝ) ≤ checkpoints 2 := by
    refine le_trans ?_ h
    nlinarith [Real.add_one_le_exp (1:ℝ), (checkpoints 1).cast_nonneg (α := ℝ)]
  exact_mod_cast h2
theorem N3r : ChapterV.IsReturnRate rs B8.lh B8.lh () 1 := rr1
theorem w12 : (⟨Measure.dirac (RampBaseUniformWitness.word true), inferInstance⟩ : ProbabilityMeasure (RampBaseUniformWitness.twoWordSkeleton.Derivation ())) = A6.wD 0 := rfl
theorem wne : ((A6.wD 0 : ProbabilityMeasure _) : Measure (RampBaseUniformWitness.twoWordSkeleton.Derivation ())) {RampBaseUniformWitness.word true} ≠ (A6.wD 0 : Measure (RampBaseUniformWitness.twoWordSkeleton.Derivation ())) {RampBaseUniformWitness.word false} := by
  have h : RampBaseUniformWitness.word true ≠ RampBaseUniformWitness.word false := fun h => by
    have h2 := (Skeleton.Derivation.node.inj h).1
    exact Bool.noConfusion (show true = false from h2)
  change Measure.dirac (RampBaseUniformWitness.word true) {RampBaseUniformWitness.word true} ≠ Measure.dirac (RampBaseUniformWitness.word true) {RampBaseUniformWitness.word false}
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem (show RampBaseUniformWitness.word true ∉ ({RampBaseUniformWitness.word false} : Set _) from h)]
  exact one_ne_zero
def lx : ChapterV.exactRepeatGrammar.Derivation 0 := .node (show Fin 3 from 0) fun _ i => (show Fin 0 from i).elim0
def lxD : ProbabilityMeasure (ChapterV.exactRepeatGrammar.Derivation 0) := ⟨Measure.dirac lx, inferInstance⟩
theorem hvv : haltK.treeLawVisitation haltKLaw.rows () () ≠ 0 := by
  unfold CountableSkeleton.treeLawVisitation
  rw [hmm, A3.K0_green]; simp
theorem hvc : haltK.helperVisitCharge A3.auto (fun _ => none) (fun _ _ => 0) haltKLaw.rows = haltK.chargePerNode (fun _ _ => 0) haltKLaw.rows := by
  funext R
  simp [CountableSkeleton.helperVisitCharge, CountableSkeleton.chargePerNode]
theorem hcf : haltK.ConservesFlow (fun _ _ => 1) (Pi.single () 1) := fun R => by
  have e : haltK.ruleMass (fun _ _ => 1) R = 1 := by
    unfold CountableSkeleton.ruleMass
    exact tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq
  have e2 : haltK.countInflow (fun _ _ => 1) R = 0 := by
    unfold CountableSkeleton.countInflow
    exact ENNReal.tsum_eq_zero.2 fun T => congrFun (congrFun (hmm fun _ _ => 1) T) R
  rw [e, e2]; simp
theorem htf : ∑' R, haltK.ruleMass (fun _ _ => 1) R ≠ ⊤ := by
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun R _ => ?_
  have e : haltK.ruleMass (fun _ _ => 1) R = 1 := tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq
  rw [e]; exact ENNReal.one_ne_top
theorem hD1 (R : Unit) : Subsingleton (haltK.Derivation R) := ⟨fun a b => by
  cases a with | node p ch => cases b with | node q ch' =>
    obtain rfl : p = q := Subsingleton.elim _ _
    congr 1; funext S i; exact (show Fin 0 from i).elim0⟩
theorem hD2 (f : haltK.Derivation () → ℝ≥0∞) (h : ∀ τ, f τ ≠ ⊤) : ∑' τ, haltK.derivMass haltKLaw.rows τ * f τ ≠ ⊤ := by
  haveI := hD1 ()
  haveI := Fintype.ofFinite (haltK.Derivation ())
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun τ _ => ENNReal.mul_ne_top ?_ (h τ)
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum τ).trans ?_)
  rw [tsum_derivMass]; exact (hxt _ _).le
theorem hD3 : ∑' τ : haltK.Derivation (), haltK.derivMass haltKLaw.rows τ * CountableSkeleton.Derivation.accumulatedCharge haltKCharge τ ≠ ⊤ := hD2 _ fun τ => CountableSkeleton.Derivation.accumulatedCharge_ne_top _ _
theorem hUr (R : Unit) : (1:ℝ≥0∞) ≤ ∑ k ∈ Finset.range 1, ∑' S, (Set.univ : Set Unit).indicator ((boomC.meanMatrix critLaw.rows ^ k) R) S := by
  rw [Finset.sum_range_one, tsum_fintype]; simp [cpow]
theorem hBcw : (haltK.killedRegion Set.univ).boundedCollatzWielandt haltKLaw.rows () ≠ 1 := by
  unfold CountableSkeleton.boundedCollatzWielandt
  have e : (haltK.killedRegion Set.univ).meanMatrix haltKLaw.rows = 0 := A3.mm_zero _ _ fun R p => by
    refine Finsupp.ext fun S => ?_
    exact (@Finsupp.filter_apply_neg _ _ _ _ (_) _ _ (fun h => h (Set.mem_univ S)))
  rw [e]
  erw [NonnegKernel.boundedCollatzWielandt_zero]; exact zero_ne_one
theorem hav (R : Unit) : 1 + haltK.avoidanceVector haltKLaw.rows {()} R ≤ 1 := by
  have : haltK.avoidanceVector haltKLaw.rows {()} R ≤ 0 := by
    unfold CountableSkeleton.avoidanceVector
    rw [iInf_apply]
    refine (iInf_le _ 1).trans (le_of_eq ?_)
    exact if_pos rfl
  rw [le_zero_iff.1 this, add_zero]
def dx (R : Bool) : 1 / 2 < (fun _ : Bool => (3/4:ℝ)) R := by norm_num
end cw
theorem ncm : A6.nc.mult 0 (Laps.NoChoiceFallWitness.first 0) 1 ≠ 0 := ne_of_eq_of_ne (Laps.NoChoiceFallWitness.mult_first 0 1) (by decide)
theorem ncq : IsStay A6.nc 0 (Laps.NoChoiceFallWitness.first 0) := Laps.NoChoiceFallWitness.isStay_iff _ |>.2 rfl
theorem tw_g : tw.Productive := fun R => .step (show Fin 3 from 2) fun S h => absurd (show tw.mult R (2 : Fin 3) S = 0 by simp) h
theorem tQ_l (j : ℕ) : tw.IsPositiveLaw (tQ j) := fun R p => by
  have h := tn (gn (StageClock.certifiedLength checkpoints j))
  unfold tQ tq; split_ifs
  · exact h.1
  · linarith [h.2]
def hkd : haltK.Derivation () := .node (default : halt.Production ()) fun _ i => (show Fin 0 from i).elim0
/-! ### Further values -/
section c3
open CountableSkeleton
instance hfp (R : Unit) : Finite (haltK.Production R) := haltK_finite R
local instance hfpt (R : Unit) : Fintype (haltK.Production R) := Fintype.ofFinite _
theorem hsm (R : Unit) (f : haltK.Production R → ℝ) : Summable f := (hasSum_fintype f).summable
theorem hcl {m : ∀ R, haltK.Production R → ℝ≥0∞} (h : haltK.IsClosedShareProfile m) (R : Unit) (p : haltK.Production R) : m R p = 1 := by
  have h1 := h R
  exact (tsum_eq_single p fun q hq => absurd (Subsingleton.elim _ _) hq).symm.trans h1
theorem hro : ∀ R, haltK.readOffPricedLaw haltKCharge haltKShares R = haltKShares R := fun R => funext fun p =>
  hcl (isShareProfile_readOffPricedLaw haltK_productive haltKCharge_floor haltKShares_profile).isClosedShareProfile R p
theorem hphi (x : Unit → ℝ≥0∞) (R : Unit) : haltK.chargedPhiAtShares haltKCharge haltKShares x R = 1 := by
  have e : ∀ p, haltK.prodCharge haltKCharge x p = 1 := fun p => by
    unfold CountableSkeleton.prodCharge; rw [hm0 R p]; simp [haltKCharge]
  change (∑' p, haltKShares R p / haltK.prodCharge haltKCharge x p)⁻¹ = 1
  simp only [e]
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq]
  simp [haltKShares]
theorem hgf (R : Unit) : OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares) R ≠ ⊤ := by
  rw [← OrderHom.map_gfp, hphi]; exact ENNReal.one_ne_top
theorem hks1 (R : Unit) : hks R = 1 := by
  have h := haltK_lfp.fixed
  exact (congrFun h R).symm.trans (hphi _ R)
/-- the block below a production all of whose references are kept -/
theorem hne (R : Unit) (p : haltK.Production R) (V₀ : Set Unit) (S : Unit) (i : Fin ((haltK.killedRegion V₀).mult R p S)) : False := by
  classical
  have h1 : (haltK.killedRegion V₀).mult R p S = 0 := by
    refine Nat.le_zero.1 ?_
    refine le_trans ?_ (show haltK.mult R p S ≤ 0 from (DFunLike.congr_fun (hm0 R p) S).le)
    change (Finsupp.filter (· ∉ V₀) (haltK.mult R p)) S ≤ haltK.mult R p S
    rw [Finsupp.filter_apply]; split_ifs <;> simp
  exact Nat.not_lt_zero _ (i.2.trans_eq h1)
/-- the real matrix of the critical law -/
theorem crr : (boomC.meanMatrix critLaw.rows).toMatrix.realRadius = 1 := by
  have h : (boomC.meanMatrix critLaw.rows).toMatrix = branchOrHalt.meanMatrix critRows :=
    Skeleton.toMatrix_meanMatrix_toCountableSkeleton critRows_proper.1
  rw [h, show critRows = boomRows (1/2) from rfl, boom_radius (by norm_num)]; norm_num
theorem hpc : haltK.IsProductCertificate haltKLaw.rows (fun _ => 2) where
  ne_top x := by
    refine ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (by simp)
  finite_sublevel c hc := by
    have h : Set.InjOn (fun x : Unit →₀ ℕ => x ()) {x | (x.prod fun _ k => (2:ℝ≥0∞) ^ k) ≤ c} := fun a _ b _ h => Finsupp.ext fun ⟨⟩ => h
    refine Set.Finite.of_finite_image ?_ h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc
    refine (Set.finite_Iio n).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have e : (x.prod fun _ k => (2:ℝ≥0∞) ^ k) = 2 ^ x () := by
      rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; simp
    have h2 : ((x () : ℕ) : ℝ≥0∞) ≤ 2 ^ x () := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hx' : (2:ℝ≥0∞) ^ x () ≤ c := e ▸ hx
    exact_mod_cast (h2.trans hx').trans_lt hn
  step_le x hx := by
    change ∑' y, haltK.populationStep haltKLaw.rows x y * (y.prod fun _ k => (2:ℝ≥0∞) ^ k) ≤ _
    rw [tsum_populationStep_mul_prod_pow _ x fun _ => 2]
    have g : ∀ R, haltK.generatingMap haltKLaw.rows (fun _ => 2) R = 1 := fun R => by
      rw [generatingMap_apply, tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq, hrw, hm0]
      simp
    simp only [g, one_pow, Finsupp.prod, Finset.prod_const_one]
    exact Finset.one_le_prod' fun _ _ => one_le_pow₀ (by norm_num)
theorem hct (k : ℕ) (R : Unit) : haltK.conductanceTerm haltKCharge haltKShares (k + 1) R = 0 := by
  change ∑' p, _ = 0
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  have h : (⨆ (S : Unit) (_ : haltK.mult R p S ≠ 0), haltK.conductanceTerm haltKCharge haltKShares k S / (haltK.mult R p S : ℝ≥0∞)) = 0 := by
    rw [hm0]; simp
  rw [h, mul_zero]
theorem hcN (R : Unit) : 4 * haltK.chargedLfp haltKCharge haltKShares R ≤ ∑ k ∈ Finset.range 2, (haltK.conductanceTerm haltKCharge haltKShares k R)⁻¹ := by
  rw [Finset.sum_range_succ, hct]; simp
/-! the law with branching probability `a`: the mean matrix is `2 a` -/
theorem amm {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) (i j : Unit) :
    boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows i j = ENNReal.ofReal (2 * a) := by
  have e : boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows = _ := Skeleton.meanMatrix_toCountableSkeleton h.1
  rw [e, NonnegKernel.ofMatrix_apply, boom_mean_apply]
theorem ams {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) (f : Unit → ℝ≥0∞) :
    boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows • f = ENNReal.ofReal (2 * a) • f := by
  refine funext fun R => ?_
  rw [NonnegKernel.smul_apply, tsum_fintype]
  exact (Fintype.sum_unique _).trans (by rw [amm h ha]; rfl)
theorem amt {a : ℝ} (h : branchOrHalt.IsProperLaw (boomRows a)) (ha : 0 ≤ a) (f : Unit → ℝ≥0∞) :
    (boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows).transpose • f = ENNReal.ofReal (2 * a) • f := by
  refine funext fun R => ?_
  rw [NonnegKernel.smul_apply, tsum_fintype]
  refine (Fintype.sum_unique _).trans ?_
  change boomC.meanMatrix (branchOrHalt.toProperLaw (boomRows a) h).rows () R * f () = _
  rw [amm h ha]; rfl
def sPv : (boomC.meanMatrix subLaw.rows).BoundedPerronVector := ⟨ENNReal.ofReal (2 * (1/4)), 1, ams subRows_proper (by norm_num) _, ⟨1, one_pos, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
theorem sP1 : sPv.radius < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
theorem sP0 : sPv.radius ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
theorem sde : (boomC.meanMatrix subLaw.rows).IsDoeblin 1 sPv.radius (PMF.pure ()) := ⟨le_rfl, pos_iff_ne_zero.2 sP0, fun i j => by
  rw [pow_one]; refine le_trans (le_of_eq ?_) (amm subRows_proper (by norm_num) i j).ge
  simp [sPv]⟩
theorem str (u : Unit → ℝ≥0∞) : (boomC.meanMatrix subLaw.rows).transpose • u = sPv.radius • u := amt subRows_proper (by norm_num) u
def uPv : (boomC.meanMatrix superLaw.rows).BoundedPerronVector := ⟨ENNReal.ofReal (2 * (3/4)), 1, ams superRows_proper (by norm_num) _, ⟨1, one_pos, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩
theorem uP1 : 1 < uPv.radius := ENNReal.one_lt_ofReal.2 (by norm_num)
end c3
section c3b
open CountableSkeleton
/-! a chain whose priced law survives -/
abbrev ev0 : ℕ → Bool := fun _ => false
open EventChainWitness in
def eQ : passStop.ProperLaw := (isShareProfile_eventShares ev0).rootChoiceLaw
open EventChainWitness in
theorem eQe (n : ℕ) (b : passStop.Production n) : eQ.rows n b = eventShares ev0 n b := rfl
theorem eQp (n : ℕ) (b : passStop.Production n) : 0 < eQ.rows n b ∧ eQ.rows n b ≠ ⊤ := (EventChainWitness.isShareProfile_eventShares ev0).1 n b
def eg : ∀ R, passStop.Production R → ℝ≥0 := fun n _ => (eQ.rows n (show Bool from false)).toNNReal
theorem ege (n : ℕ) (b : passStop.Production n) : (eg n b : ℝ≥0∞) = eQ.rows n (show Bool from false) := ENNReal.coe_toNNReal (eQp n _).2
theorem egp : passStop.IsPositiveCharge eg := fun n _ => ENNReal.toNNReal_pos (eQp n _).1.ne' (eQp n _).2
def esp : ∀ R, passStop.Production R → ℝ≥0∞ := passStop.lawFamily eg eQ 1
theorem epc (n : ℕ) (b : passStop.Production n) : passStop.prodCharge eg 1 b ≠ 0 ∧ passStop.prodCharge eg 1 b ≠ ⊤ := by
  unfold CountableSkeleton.prodCharge
  constructor
  · intro h; exact (ENNReal.coe_pos.2 (egp n b)).ne' (add_eq_zero.1 h).1
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ?_⟩
    simp [Finsupp.sum, ENNReal.sum_eq_top]
theorem esd (n : ℕ) (b : passStop.Production n) : esp n b / passStop.prodCharge eg 1 b = eQ.rows n b := by
  change eQ.rows n b * passStop.prodCharge eg 1 b / 1 / passStop.prodCharge eg 1 b = _
  rw [div_one]; exact ENNReal.mul_div_cancel_right (epc n b).1 (epc n b).2
theorem esv : passStop.IsSolvedCharge eg esp 1 where
  pos _ := one_pos
  ne_top _ := ENNReal.one_ne_top
  fixed := funext fun n => by
    change (∑' b, esp n b / passStop.prodCharge eg 1 b)⁻¹ = 1
    simp only [esd, eQ.tsum_rows n, inv_one]
theorem esc : passStop.IsClosedShareProfile esp := fun n => by
  change ∑' b : Bool, eQ.rows n b * passStop.prodCharge eg 1 (R := n) b / 1 = 1
  have h : ∑' b : Bool, eQ.rows n b = 1 := eQ.tsum_rows n
  rw [tsum_bool] at h ⊢
  have e0 : passStop.prodCharge eg 1 (R := n) false = eQ.rows n (show Bool from false) := by
    unfold CountableSkeleton.prodCharge; rw [ege]; simp
  have e1 : passStop.prodCharge eg 1 (R := n) true = eQ.rows n (show Bool from false) + 1 := by
    unfold CountableSkeleton.prodCharge; rw [ege]; simp
  rw [e0, e1, div_one, div_one]
  calc _ = eQ.rows n (show Bool from false) * (eQ.rows n (show Bool from false) + eQ.rows n (show Bool from true)) + eQ.rows n (show Bool from true) := by ring
    _ = 1 := by rw [h, mul_one, h]
theorem ese : passStop.pricingOutput eg esp 1 = eQ.rows := funext fun n => funext fun b => by
  refine Eq.trans ?_ (esd n b)
  unfold CountableSkeleton.pricingOutput; simp
theorem esx : passStop.extinctionVector (passStop.pricingOutput eg esp 1) 0 < 1 := by
  rw [ese]; exact EventChainWitness.extinctionVector_eventShares_lt_one ev0 0
/-! two halting rules -/
def tH : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0
theorem tHm : tH.meanMatrix (fun _ _ => 1) = 0 := A3.mm_zero _ _ fun _ _ => rfl
theorem tHk : NonnegKernel.martinKernelAt true (NonnegKernel.MartinCompactification.ofIndex (tH.meanMatrix fun _ _ => 1) 1 false) = 0 := by
  rw [NonnegKernel.martinKernelAt_ofIndex]
  unfold NonnegKernel.martinKernel
  rw [tHm, A3.K0_green]; simp
/-! the critical law at its rate -/
theorem cgr (R : Unit) : boomC.globalRate critLaw.rows R = 1 := by
  unfold CountableSkeleton.globalRate NonnegKernel.rowGrowthRate
  have h : ∀ n : ℕ, (boomC.meanMatrix critLaw.rows ^ n • fun _ => (1:ℝ≥0∞)) R = 1 := fun n => by rw [cmm, one_pow, one_smul]
  simp only [h, ENNReal.one_rpow]; exact limsup_const 1
theorem cna (R : Unit) : ¬ boomC.IsGlobalRateAttained critLaw.rows R := by
  have h : ∀ n : ℕ, (boomC.meanMatrix critLaw.rows ^ n • fun _ => (1:ℝ≥0∞)) R = 1 := fun n => by rw [cmm, one_pow, one_smul]
  have hr : PowerSeries.radiusENNReal ((boomC.meanMatrix critLaw.rows).rowSumSeries R) = 1 := by
    rw [PowerSeries.radiusENNReal, PowerSeries.coeffGrowthRate]
    simp only [NonnegKernel.rowSumSeries, PowerSeries.coeff_mk, h, ENNReal.one_rpow]
    rw [limsup_const, inv_one]
  intro ha
  apply ha
  rw [hr, PowerSeries.evalENNReal_apply]
  simp only [NonnegKernel.rowSumSeries, PowerSeries.coeff_mk, h, one_pow, mul_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
theorem crw (R : Unit) (p : boomC.Production R) : critLaw.rows R p = 2⁻¹ := by
  change ENNReal.ofReal (critRows R p) = _
  rw [B8.cr_h, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
theorem ccn : boomC.chargePerNode boomCCharge critLaw.rows = 1 := funext fun R => by
  unfold CountableSkeleton.chargePerNode
  simpa [boomCCharge] using critLaw.tsum_rows R
def cL : boomC.Production () → ℝ≥0∞ := fun p => if (show Fin 2 from p) = 0 then 1 else 0
theorem cLs : ∑' p, cL p = 1 := (tsum_fintype (fun p : Fin 2 => if p = 0 then (1:ℝ≥0∞) else 0)).trans (by simp)
theorem cLt (p : boomC.Production ()) : Tendsto (fun k => critLaw.chargeBiasedRootLaw boomCCharge k () p) atTop (𝓝 (cL p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  symm
  rw [ProperLaw.chargeBiasedRootLaw, generationChargeThrough_succ, crw, ccn, cmm, one_pow, one_smul]
  rw [one_pow, one_smul, Pi.one_apply, div_one]
  have h : ∑ S ∈ (boomC.mult () p).support, (boomC.mult () p S : ℝ≥0∞) * (1 : Unit → ℝ≥0∞) S = (boomC.mult () p () : ℝ≥0∞) := by
    simp only [Pi.one_apply, mul_one]
    by_cases h0 : boomC.mult () p () = 0
    · rw [h0, Nat.cast_zero]; refine Finset.sum_eq_zero fun S _ => ?_
      rw [show S = () from rfl, h0]; simp
    · exact Finset.sum_eq_single (M := ℝ≥0∞) () (fun S _ h => absurd rfl h) (fun h => absurd (Finsupp.mem_support_iff.2 h0) h)
  rw [h]
  revert p
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro _; rw [show boomC.mult () (0 : Fin 2) () = 2 from rfl]; simp [cL, ENNReal.inv_mul_cancel]
  · intro _; rw [show boomC.mult () (1 : Fin 2) () = 0 from rfl]; simp [cL]
theorem crR (o : Unit) : (boomC.meanMatrix critLaw.rows).IsRRecurrent o := by
  have h : boomC.meanMatrix critLaw.rows = A3.K1 := by
    rw [cmm]; funext i j; rw [show (1 : NonnegKernel Unit) i j = 1 from NonnegKernel.one_apply_self _]; simp
  rw [h]; exact A3.K1_rec o
theorem cbs : (boomC.blockChargeSeries boomCCharge critLaw.rows ()).evalENNReal (boomC.localRate critLaw.rows ())⁻¹ = 1 := by
  rw [cloc, inv_one, PowerSeries.evalENNReal_apply, tsum_eq_single 0 fun n hn => ?_]
  · unfold CountableSkeleton.blockChargeSeries
    rw [NonnegKernel.coeff_zero_weightedTabooSeries, ccn]; simp
  · unfold CountableSkeleton.blockChargeSeries
    rw [NonnegKernel.coeff_weightedTabooSeries]
    have ht : (boomC.meanMatrix critLaw.rows).taboo {()} = 0 := funext fun i => funext fun j => NonnegKernel.taboo_apply_of_mem _ rfl i
    rw [ht, zero_pow hn, A3.K0_smul]; simp
theorem bz (Q : SurvivingOutputWitness.binaryWalk.ProperLaw) (z : ℝ≥0∞) (o : ℤ) : (SurvivingOutputWitness.binaryWalk.blockChargeSeries (fun _ _ => 0) Q.rows o).evalENNReal z ≠ ⊤ := by
  have hd : SurvivingOutputWitness.binaryWalk.chargePerNode (fun _ _ => 0) Q.rows = 0 := funext fun R => by simp [CountableSkeleton.chargePerNode]
  rw [PowerSeries.evalENNReal_apply]
  unfold CountableSkeleton.blockChargeSeries
  simp only [NonnegKernel.coeff_weightedTabooSeries, hd, smul_zero]; simp
end c3b
section c3c
open CountableSkeleton MarkedGaltonWatson
open scoped PricedGrammars.CountableSkeleton.ProductionSpace
/-! blocks of the critical grammar at the core `{()}` are its productions -/
theorem kz (p : boomC.Production ()) (S : Unit) : (boomC.killedRegion {()}).mult () p S = 0 := by
  exact @Finsupp.filter_apply_neg _ _ _ _ (_) _ _ (fun h => h rfl)
theorem kzn {p : boomC.Production ()} {S : Unit} (h : S ∈ ((boomC.killedRegion {()}).mult () p).support) : False := Finsupp.mem_support_iff.1 h (kz p S)
theorem kz0 (p : boomC.Production ()) : (boomC.killedRegion {()}).mult () p = 0 := Finsupp.ext (kz p)
def bk (p : Fin 2) : boomC.Block {()} () := .node (show boomC.Production () from p) fun S i => absurd i.2 (by rintro h; exact Nat.not_lt_zero _ (h.trans_eq (kz _ S)))
theorem bks : Function.Bijective bk := by
  constructor
  · intro p q h; exact (CountableSkeleton.Derivation.node.inj h).1
  · intro b
    cases b with | node p ch =>
      refine ⟨p, ?_⟩
      unfold bk; congr 1; funext S i
      exact absurd i.2 fun h => Nat.not_lt_zero _ (h.trans_eq (kz _ S))
theorem bkt (f : boomC.Block {()} () → ℝ≥0∞) : ∑' b, f b = f (bk 0) + f (bk 1) := by
  rw [← (Equiv.ofBijective bk bks).tsum_eq f, tsum_fintype, Fin.sum_univ_two]; rfl
theorem bkl (p : Fin 2) : boomC.blockLaw critLaw.rows {()} () (bk p) = 2⁻¹ := by
  unfold CountableSkeleton.blockLaw bk
  rw [CountableSkeleton.derivMass]
  rw [Finset.prod_eq_one fun S hS => (kzn hS).elim, mul_one]; exact crw _ _
theorem bkm (p : Fin 2) : boomC.blockMult {()} (bk p) () = if p = 0 then 2 else 0 := by
  classical
  unfold bk
  rw [CountableSkeleton.blockMult, Finset.sum_eq_zero fun S hS => (kzn hS).elim, add_zero, Finsupp.filter_apply]
  rw [if_pos (Set.mem_singleton _)]; revert p; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
theorem bkd (p : Fin 2) : boomC.blockDelays {()} (bk p) = Multiset.replicate (if p = 0 then 2 else 0) 1 := by
  classical
  unfold bk
  rw [CountableSkeleton.blockDelays_node, Finset.sum_eq_zero fun S hS => (kzn hS).elim, add_zero]
  congr 1
  rw [Finsupp.degree_eq_sum]
  refine (Fintype.sum_unique _).trans ?_
  rw [Finsupp.filter_apply, if_pos (Set.mem_singleton _)]; revert p; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
theorem bkh (p : Fin 2) : CountableSkeleton.Derivation.height (bk p) = 1 := by
  unfold bk; rw [CountableSkeleton.Derivation.height_node, Finset.sup_congr rfl (g := fun _ => 0) fun S hS => (kzn hS).elim]; simp
theorem bkn (p : Fin 2) : CountableSkeleton.Derivation.nodeCount (bk p) = 1 := by
  unfold bk; rw [CountableSkeleton.Derivation.nodeCount_node, Finset.sum_eq_zero fun S hS => (kzn hS).elim, add_zero]
theorem hh2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
theorem b1r : boomC.rowMass critLaw.rows {()} () = 1 := by
  unfold CountableSkeleton.rowMass; rw [bkt, bkl, bkl, hh2]
theorem b1m : ∑' (blk : boomC.Block {()} ()), boomC.blockLaw critLaw.rows {()} () blk * ((boomC.blockMult {()} blk () : ℕ) : ℝ≥0∞) = 1 := by
  rw [bkt, bkl, bkl, bkm, bkm]; simp [ENNReal.inv_mul_cancel]
theorem b1v : ∑' (blk : boomC.Block {()} ()), boomC.blockLaw critLaw.rows {()} () blk * ((boomC.blockMult {()} blk () * (boomC.blockMult {()} blk () - 1) : ℕ) : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by
  rw [bkt, bkl, bkl, bkm, bkm]; simp [ENNReal.inv_mul_cancel]
theorem b1d : ∑' (blk : boomC.Block {()} ()), boomC.blockLaw critLaw.rows {()} () blk * (((boomC.blockDelays {()} blk).sum : ℕ) : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by
  rw [bkt, bkl, bkl, bkd, bkd]; simp [ENNReal.inv_mul_cancel]
theorem b1n : ∑' (blk : boomC.Block {()} ()), boomC.blockLaw critLaw.rows {()} () blk * ((CountableSkeleton.Derivation.nodeCount blk : ℕ) : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by
  rw [bkt, bkl, bkl, bkn, bkn]; simp [hh2]
theorem b1t : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' (blk : boomC.Block {()} ()), if n ≤ CountableSkeleton.Derivation.height blk then boomC.blockLaw critLaw.rows {()} () blk else 0) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' (blk : boomC.Block {()} ()), boomC.blockLaw critLaw.rows {()} () blk * ((Multiset.countP (fun x => n ≤ x) (boomC.blockDelays {()} blk) : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [bkt, bkh, bkh]; simp [show ¬ n ≤ 1 by omega]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : ∀ k, Multiset.countP (fun x => n ≤ x) (Multiset.replicate k 1) = 0 := fun k =>
      Multiset.countP_eq_zero.2 fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; omega
    rw [bkt, bkd, bkd, h, h]; simp
/-! the pieces by rule and delay -/
theorem bB (G : CountableSkeleton Unit) : G.HasBoundedBlocks (({()} : Finset Unit) : Set Unit) 0 :=
  ⟨Finset.finite_toSet _, fun f h => absurd (by simp) (h 0 le_rfl)⟩
theorem hrb : haltK.RefsBoundedBy 0 := fun R p => by
  unfold CountableSkeleton.refCount; rw [hm0]; simp
def w0 : MarkedGaltonWatson.Sample boomC.Production := fun _ _ => (show Fin 2 from 0)
theorem w0m : ((), 0) ∈ (pieceChildren (({()} : Finset Unit) : Set Unit) boomC.mult (CountableSkeleton.ruleDelay ()) ((), 0) (tree (killedChildren (({()} : Finset Unit) : Set Unit) boomC.mult) () w0)).support := by
  classical
  have hh : ([((), 0)] : Address Unit) ∈ holeFinset (({()} : Finset Unit) : Set Unit) boomC.mult (tree (killedChildren (({()} : Finset Unit) : Set Unit) boomC.mult) () w0) := by
    refine (mem_holeFinset).2 ⟨finite_holes (bB _) () w0, ?_⟩
    refine (mem_holes_append (v := [])).2 ⟨by simp, ?_⟩
    rw [tree_of_isNode (isNode_nil _ _)]
    exact (show 0 < 2 from two_pos)
  rw [Finsupp.mem_support_iff]
  unfold pieceChildren
  rw [Finsupp.finsetSum_apply]
  refine ne_of_gt (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨_, hh, ?_⟩)
  have : CountableSkeleton.ruleDelay () ([((), 0)] : Address Unit) = ((), 0) := rfl
  rw [this, Finsupp.single_eq_same]; exact one_pos
theorem pc0 (A : Set Unit) (ℓ : Address Unit → Unit × ℕ) (w : Unit × ℕ) (t : LabeledTree Unit haltK.Production) : pieceChildren A haltK.mult ℓ w t = 0 := by
  have h : holeFinset A haltK.mult t = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨v, S, i, -, -, hi⟩ := (mem_holeFinset.1 hu).2
    cases hv : t v with
    | none => rw [hv] at hi; exact Nat.not_lt_zero _ hi
    | some x => rw [hv] at hi; exact Nat.not_lt_zero _ hi
  unfold pieceChildren; rw [h, Finset.sum_empty]
theorem nfs (C : Finset (CountableSkeleton.RuleDelayLabel ({()} : Finset Unit) 0)) :
    ¬ MultitypeGaltonWatson.IsFinalSet (CountableSkeleton.ruleDelayOffspringLaw haltKLaw {()} 0 ()) C := by
  rintro ⟨⟨R, hR⟩, h⟩
  haveI := CountableSkeleton.isProbabilityMeasure_ruleDelayOffspringLaw (V₀ := {()}) (n₀ := 0) haltKLaw () R
  have h0 : ∀ᵐ x ∂(CountableSkeleton.ruleDelayOffspringLaw haltKLaw {()} 0 () R), x = 0 := by
    have hm : ∀ᵐ f ∂(offspringLaw (pieceChildren (({()} : Finset Unit) : Set Unit) haltK.mult (CountableSkeleton.ruleDelay ()))
      (fun w : Unit × ℕ => MarkedGaltonWatson.treeLaw (killedChildren (({()} : Finset Unit) : Set Unit) haltK.mult)
        haltKLaw.productionMeasure w.1) (CountableSkeleton.ruleDelayLabelEmbed R)), f = 0 := by
      exact (ae_map_iff (measurable_pi_lambda _ fun S => measurableChildren_pieceChildren measurableChildren_mult _ _ S).aemeasurable (measurableSet_singleton _)).2
        (ae_of_all _ fun t => congrArg DFunLike.coe (pc0 _ _ _ t))
    refine (ae_map_iff (measurable_pi_lambda _ fun t' => measurable_pi_apply _).aemeasurable (measurableSet_singleton _)).2 ?_
    filter_upwards [hm] with f hf
    rw [hf]; rfl
  obtain ⟨x, hx, hx0⟩ := ((h R hR).and h0).exists
  rw [hx0] at hx; simp at hx
theorem sxt : boomC.extinctionVector superLaw.rows () ≠ 1 := by
  have h : boomC.extinctionVector superLaw.rows ≤ fun _ => ENNReal.ofReal (1/3) := by
    refine extinctionVector_le_of_generatingMap_le fun R => ?_
    rw [generatingMap_apply]
    refine le_of_eq ((tsum_fintype (α := ℝ≥0∞) (β := Fin 2) _).trans ((Fin.sum_univ_two (M := ℝ≥0∞) _).trans ?_))
    have e : ∀ p : boomC.Production R, ((boomC.mult R p).prod fun _ k => ENNReal.ofReal (1/3) ^ k) = ENNReal.ofReal (1/3) ^ (boomC.mult R p ()) := fun p => by
      rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; exact Fintype.prod_unique _
    rw [e, e, show boomC.mult R (0 : Fin 2) () = 2 from rfl, show boomC.mult R (1 : Fin 2) () = 0 from rfl,
      show superLaw.rows R (0 : Fin 2) = ENNReal.ofReal (3/4) from rfl, show superLaw.rows R (1 : Fin 2) = ENNReal.ofReal (1 - 3/4) from rfl,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), pow_zero, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact ((h ()).trans_lt (ENNReal.ofReal_lt_one.2 (by norm_num))).ne
theorem sxp (R : Unit) : 0 < boomC.extinctionVector superLaw.rows R := by
  refine pos_iff_ne_zero.2 (ext_pos (show Fin 2 from 1) (superLaw_positive R (show Fin 2 from 1)).ne' fun y hy => absurd (show (if ((1 : Fin 2) : ℕ) = 0 then 2 else 0) = 0 from if_neg (by decide)) hy)
theorem rdi : (CountableSkeleton.ruleDelayMeanMatrix superLaw {()} 0 ()).IsIrreducible := by
  set M := CountableSkeleton.ruleDelayMeanMatrix superLaw {()} 0 () with hM
  have hnn : ∀ i j, 0 ≤ M i j := fun _ _ => ENNReal.toReal_nonneg
  haveI : Subsingleton (CountableSkeleton.RuleDelayLabel ({()} : Finset Unit) 0) := ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := Fin 1) _ _)⟩
  have hp : ∀ i j, 0 < M i j := by
    intro i j
    refine lt_of_le_of_ne (hnn i j) fun h0 => ?_
    have hz : M = 0 := by
      ext a b; rw [Subsingleton.elim a i, Subsingleton.elim b j]; exact h0.symm
    have h := (CountableSkeleton.forall_extinctionVector_eq_one_iff_of_pos (bB boomC) boomC_refs_two superLaw () fun R _ => sxp R).2
      (by rw [← hM, hz, show (0 : Matrix (CountableSkeleton.RuleDelayLabel ({()} : Finset Unit) 0) (CountableSkeleton.RuleDelayLabel ({()} : Finset Unit) 0) ℝ).map Complex.ofReal = 0 by ext; simp, spectrum.spectralRadius_zero]; exact zero_le_one)
    exact sxt (h () (Finset.mem_singleton_self _))
  exact (Matrix.isIrreducible_iff_exists_pow_pos hnn).2 fun i j => ⟨1, one_pos, by rw [pow_one]; exact hp i j⟩
end c3c
section c3d
open CountableSkeleton
/-! tree systems on finite grammars -/
theorem tf1 {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) : G.IsTreeFixedPoint Q 1 :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, funext fun R => by rw [Skeleton.generatingMap_apply]; simp [h.2 R]⟩
abbrev iL := DeadFamilyWitness.indepLaw (fun _ => 3/4)
def iq (R : Bool) : ℝ := if R = false then 1/3 else 1
theorem iLp : DeadFamilyWitness.indepSkel.IsProperLaw iL := DeadFamilyWitness.indepLaw_proper _ (fun _ => by norm_num)
theorem iLo : DeadFamilyWitness.indepSkel.IsPositiveLaw iL := DeadFamilyWitness.indepLaw_positive _ (fun _ => by norm_num)
theorem iLs : DeadFamilyWitness.indepSkel.IsSupercriticalComponent iL {false} := (DeadFamilyWitness.indepSkel_supercritical _ (fun _ => by norm_num) _).2 (Or.inl rfl)
theorem iqg (R : Bool) : DeadFamilyWitness.indepSkel.generatingMap iL iq R = iq R := by
  rw [Skeleton.generatingMap_apply]
  refine (Fin.sum_univ_two (fun p : Fin 2 => (if p = 0 then (3/4:ℝ) else 1 - 3/4) * ∏ S : Bool, iq S ^ (if p = 0 ∧ S = R then 2 else 0))).trans ?_
  cases R <;> simp [iq] <;> norm_num
theorem iq01 (R : Bool) : 0 ≤ iq R ∧ iq R ≤ 1 := by cases R <;> norm_num [iq]
theorem iqf : DeadFamilyWitness.indepSkel.IsTreeFixedPoint iL iq := ⟨iq01, funext iqg⟩
theorem iqa : ({false} : Finset Bool) ∈ DeadFamilyWitness.indepSkel.treeAntichain iL iq := by
  refine ⟨iLs, fun R hR => ?_, fun R hR S h => ?_⟩
  · rw [Finset.mem_singleton.1 hR]; norm_num [iq]
  · exact absurd (DeadFamilyWitness.indepSkel_reach h.1) (by
      intro h2; subst h2; exact h.2 ((Condensation.mem_component_iff _ _ _).2 (Or.inl rfl)))
theorem dfe {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} : G.IsDeadFamily Q ∅ := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
theorem uc (G : Skeleton Unit) : G.IsRefComponent ({()} : Finset Unit) := ⟨(), by ext S; simp [Condensation.mem_component_iff]⟩
theorem lss : TreeSystemZeroEntriesWitness.loopLaw_isProperLaw.supportSkeleton.IsSingleReference ({()} : Finset Unit) := by
  rintro R - ⟨p, hp⟩
  rw [Finset.sum_singleton]
  have hp' : 0 < TreeSystemZeroEntriesWitness.loopLaw R p := by simpa [Skeleton.supportOf] using hp
  change TreeSystemZeroEntriesWitness.loopOrStop.mult R p () = 1
  revert p
  refine Fin.forall_fin_two.2 ⟨fun _ _ => rfl, fun _ h => absurd h ?_⟩
  exact (show ¬ (0:ℝ) < (if (1 : Fin 2) = 0 then 1 else 0) by simp)
theorem fcr : 1 ≤ TreeSystemZeroEntriesWitness.fork.componentRadius TreeSystemZeroEntriesWitness.forkLaw ({()} : Finset Unit) := by
  rw [Skeleton.componentRadius_singleton]
  have h : TreeSystemZeroEntriesWitness.fork.meanMatrix TreeSystemZeroEntriesWitness.forkLaw () () = 2 := by
    rw [Skeleton.meanMatrix_apply]
    exact (Fintype.sum_unique (fun _ : Unit => (1 : ℝ) * ((2 : ℕ) : ℝ))).trans (by norm_num)
  rw [h, ENNReal.one_le_ofReal]; norm_num
/-! the size tables on the doubling-free loop -/
section
open CountableSkeleton.LabeledCopy CountableSkeleton.CappedCounterWitness
abbrev bL := binaryLoop
theorem bLx : binaryLoop.extinctionVector halfLaw.rows () = 1 := by
  have h := congrFun (generatingMap_extinctionVector (G := binaryLoop) halfLaw.rows) ()
  have ht := extinctionVector_ne_top halfLaw ()
  set e := binaryLoop.extinctionVector halfLaw.rows
  rw [generatingMap_apply] at h
  have h2 : (2⁻¹ : ℝ≥0∞) * 1 + 2⁻¹ * e () ^ 2 = e () := by
    refine Eq.trans ?_ h
    refine Eq.symm ((tsum_bool _).trans ?_)
    rw [halfLaw_rows, halfLaw_rows]
    simp
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ht)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at h3
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h3
  have h4 : ((e ()).toReal - 1) ^ 2 = 0 := by linarith [h3, sq_nonneg ((e ()).toReal)]
  have h5 : (e ()).toReal = 1 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h4]
  rw [← ENNReal.ofReal_toReal ht, h5, ENNReal.ofReal_one]
theorem ctp (δ : ∀ R (p : binaryLoop.Production R), ValueTuple binaryLoop (fun _ => ℕ) p → ℕ) (f : ℕ → ℝ≥0∞) (hf : ∀ n, f n ≤ 1) :
    counterCopy.extinctionVector (maskedTable binaryLoop (fun _ => ℕ) halfLaw.rows δ () f) none ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (le_of_eq (extinctionVector_maskedTable_none_eq_tsum _ _ _ _)) ?_)
  refine (ENNReal.tsum_le_tsum fun τ => mul_le_mul' (hf _) le_rfl).trans ?_
  simp only [one_mul]
  rw [tsum_derivMass]; exact extinctionVector_le_one _ _
end
/-! independent draws from the one-derivation grammar -/
def hD : Measure (ℕ → haltK.Derivation ()) := Measure.infinitePi fun _ => (haltK.derivPMF haltKLaw.rows (hxt haltKLaw ())).toMeasure
instance : IsProbabilityMeasure hD := by unfold hD; infer_instance
theorem hDl (i : ℕ) : ProbabilityTheory.HasLaw (fun ω : ℕ → haltK.Derivation () => ω i) (haltK.derivPMF haltKLaw.rows (hxt haltKLaw ())).toMeasure hD :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
theorem hDi : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → haltK.Derivation ()) => ω i) hD :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => (haltK.derivPMF haltKLaw.rows (hxt haltKLaw ())).toMeasure) (X := fun _ ω => ω) fun _ => measurable_id
/-! the visit counts of the one-derivation grammar -/
theorem hvi (R : Unit) : haltK.treeLawVisitation haltKLaw.rows () R = 1 := by
  unfold CountableSkeleton.treeLawVisitation; rw [hmm, A3.K0_green]; simp
theorem hu1' (R : Unit) (p : haltK.Production R) : haltK.treeLawExpectedUses haltKLaw.rows () R p = 1 := by
  unfold CountableSkeleton.treeLawExpectedUses; rw [hvi, hrw, one_mul]
theorem hes (R : Unit) : haltK.expectedSize haltKLaw.rows R ≠ ⊤ := by
  unfold CountableSkeleton.expectedSize; rw [hmm, A3.pot_zero]; exact ENNReal.one_ne_top
theorem hec (Q : haltK.ProperLaw) (R : Unit) : haltK.expectedCharge haltKCharge Q.rows R ≠ ⊤ := by
  rw [← discountedExpectedCharge_one, hdc]; simp
theorem hrm (N : ∀ R, haltK.Production R → ℝ≥0∞) (R : Unit) : haltK.ruleMass N R = N R (default : halt.Production R) := tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq
def hC : haltK.Corpus () := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
theorem hCr (R : Unit) : hC.ruleCount R = 0 := by
  unfold CountableSkeleton.Corpus.ruleCount
  rw [hrm]; simp [CountableSkeleton.Corpus.count, hC]
theorem hpw : Tendsto (fun N => (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares hks) ^ N • (1 : Unit → ℝ≥0∞)) ()) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hmm, zero_pow (by omega), A3.K0_smul]; rfl
/-! the convex-hull reading at the critical law -/
theorem cce (C : Finset Unit) : C ∈ ({Finset.univ} : Finset (Finset Unit)) ↔ (C ∈ Condensation.cycComponents branchOrHalt ∧ (branchOrHalt.meanMatrix critRows).componentRadius C = 1) ∧
    (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs branchOrHalt) () T) ∧ ∀ C'' : Finset Unit, C'' ∈ Condensation.cycComponents branchOrHalt ∧ (branchOrHalt.meanMatrix critRows).componentRadius C'' = 1 →
      (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs branchOrHalt) () T) → C'' ≠ C → ¬ ∃ T ∈ C'', ∃ T' ∈ C, Relation.ReflTransGen (Condensation.Refs branchOrHalt) T T' := by
  constructor
  · intro h
    obtain rfl := Finset.mem_singleton.1 h
    exact ⟨⟨boom_mem_cyc, B8.bh_cR⟩, ⟨(), Finset.mem_univ _, .refl⟩, fun C'' h _ hn => absurd (B8.bh_univ C'' h.1) hn⟩
  · rintro ⟨⟨h, -⟩, -⟩; exact Finset.mem_singleton.2 (B8.bh_univ C h)
theorem ccy : ∀ C ∈ ({Finset.univ} : Finset (Finset Unit)), branchOrHalt.IsRightPerronVectorOn critRows C (fun _ => (1:ℝ)) ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs branchOrHalt) () T → (¬ ∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs branchOrHalt) T S) → (1:ℝ) = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs branchOrHalt) () T → (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs branchOrHalt) T S) → T ∉ C → (1:ℝ) = (branchOrHalt.meanMatrix critRows).mulVec (fun _ => 1) T := by
  intro C hC
  obtain rfl := Finset.mem_singleton.1 hC
  refine ⟨⟨fun _ _ => one_pos, fun R _ => ?_⟩, fun T _ h => absurd ⟨T, Finset.mem_univ _, .refl⟩ h, fun T _ _ h => absurd (Finset.mem_univ T) h⟩
  rw [B8.bh_cR]
  refine (Fintype.sum_unique _).trans ?_
  rw [show critRows = boomRows (1/2) from rfl, boom_mean_apply]; norm_num
theorem ccr : (branchOrHalt.meanMatrix critRows).realRadius ≤ 1 := by
  rw [show critRows = boomRows (1/2) from rfl, boom_radius (by norm_num)]; norm_num
theorem hfx (R : Unit) : halt.extinctionVector haltRows R = 1 :=
  (Skeleton.forall_extinctionVector_eq_one_iff B1.ha.productive haltRows_proper haltRows_positive).2 ((Matrix.realRadius_le_one_iff _).2 (le_of_lt haltRows_subcritical)) R
end c3d
section c3e
open CountableSkeleton
theorem hly : (haltK.layerPhiAtShares haltKCharge haltKShares ∅ hks) hks = hks := by
  funext R
  simp only [CountableSkeleton.layerPhiAtShares, OrderHom.coe_mk, Set.piecewise_empty]; exact congrFun haltK_lfp.fixed R
theorem hag : AgreeAtInfinity hks hks := fun a ha => .of_forall fun R => ⟨mul_le_of_le_one_left' ha.le, mul_le_of_le_one_left' ha.le⟩
def lpK : CountableSkeleton Unit where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := Finsupp.single () 1
theorem lpN (R : Unit) : ¬ lpK.IsProductive R := fun h => by
  induction h with
  | step p hp ih => exact ih () (by simp [lpK])
theorem lpS (R : Unit) : lpK.shareScale (fun _ _ => 1) R ≤ 1 := by
  change ∑' _ : Unit, (1:ℝ≥0∞) ≤ 1
  rw [tsum_fintype]; simp
theorem hfm (τ : haltK.Derivation ()) : True := trivial
theorem fm0 {R : Unit} (τ : haltK.Derivation R) (a : Unit) : LabeledCopy.fiberMass (G := haltK) (Φ := fun _ => Unit) () (fun _ _ => 0) τ a ≤ 1 := by
  cases τ with | node p ch =>
    rw [LabeledCopy.fiberMass]; simp
theorem hfl2 : haltK.ConservesFlow (fun _ _ => 1) (fun _ => 1) := fun R => by
  have h := hcf R
  rwa [show (Pi.single () 1 : Unit → ℝ≥0∞) R = 1 from Pi.single_eq_same _ _] at h
theorem hcv : (Pi.single () 1 : Unit → ℝ≥0∞) = 1 := funext fun R => Pi.single_eq_same _ _
theorem hvs : (1 : Unit → ℝ≥0∞) = Pi.single () 1 + (haltK.meanMatrix haltKLaw.rows).transpose • 1 := by
  rw [hmm, hcv, show (0 : NonnegKernel Unit).transpose = 0 from rfl, A3.K0_smul, add_zero]
def hf0 : (Fin 0 → ℝ) → { Q : halt.ProdFun // halt.IsProperLaw Q ∧ halt.IsPositiveLaw Q } := fun _ => ⟨haltRows, haltRows_proper, haltRows_positive⟩
theorem hfr : Module.finrank ℝ (Fin 0 → ℝ) = ∑ R, (halt.n R - 1) := by
  rw [Module.finrank_fin_fun]; exact (Finset.sum_eq_zero fun R _ => rfl).symm
instance hne' (R : Unit) : Nonempty (haltK.Derivation R) := ⟨hkd⟩
theorem hkp : haltK.keptShares haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) = haltKShares := funext fun R => by
  unfold CountableSkeleton.keptShares; beta_reduce; rw [Set.compl_empty, Set.indicator_univ]
end c3e
theorem hpn (R : Unit) : haltK.chargePerNode haltKCharge haltKLaw.rows R ≤ 1 := by
  unfold CountableSkeleton.chargePerNode
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq, hrw]; simp [haltKCharge]
def bLd : bL.Derivation () := .node (show Bool from false) fun _ i => absurd i.2 (Nat.not_lt_zero _)
section c4a
open CountableSkeleton
/-! halting skeletons with several productions -/
def hN (V P : Type) [Countable P] [Nonempty P] : CountableSkeleton V where
  Production _ := P
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0
section
variable {V P : Type} [Countable P] [Nonempty P]
theorem hNpc (γ : ∀ R, (hN V P).Production R → ℝ≥0) (x : V → ℝ≥0∞) (R : V) (p : P) : (hN V P).prodCharge γ (R := R) x p = γ R p := by
  unfold CountableSkeleton.prodCharge; exact (congrArg _ (Finset.sum_empty)).trans (add_zero _)
theorem hNphi (γ : ∀ R, (hN V P).Production R → ℝ≥0) (m : ∀ R, (hN V P).Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    (hN V P).chargedPhiAtShares γ m x R = (∑' p : P, m R p / γ R p)⁻¹ :=
  congrArg (fun z : ℝ≥0∞ => z⁻¹) (tsum_congr (β := P) fun p => congrArg (m R p / ·) (hNpc γ x R p))
theorem hNl (γ : ∀ R, (hN V P).Production R → ℝ≥0) (m : ∀ R, (hN V P).Production R → ℝ≥0∞) (R : V) :
    (hN V P).chargedLfp γ m R = (∑' p : P, m R p / γ R p)⁻¹ := by
  rw [← hNphi γ m ((hN V P).chargedLfp γ m) R]; exact (congrFun (OrderHom.map_lfp _) R).symm
theorem hNs [Finite P] {γ : ∀ R, (hN V P).Production R → ℝ≥0} {m : ∀ R, (hN V P).Production R → ℝ≥0∞} (hγ : (hN V P).IsPositiveCharge γ) (hm : (hN V P).IsUnnormalizedShares m) :
    (hN V P).IsSolvedCharge γ m ((hN V P).chargedLfp γ m) where
  pos R := by
    rw [hNl]; haveI := Fintype.ofFinite P
    refine ENNReal.inv_pos.2 ?_
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun p _ => ENNReal.div_ne_top (hm R p).2 (ENNReal.coe_ne_zero.2 (hγ R p).ne')
  ne_top R := by
    rw [hNl]
    refine ENNReal.inv_ne_top.2 fun h => ?_
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    exact (ENNReal.div_pos (hm R p).1.ne' ENNReal.coe_ne_top).ne' (ENNReal.tsum_eq_zero.1 h p)
  fixed := OrderHom.map_lfp _
end
abbrev b3 := hN Bool (Fin 3)
def b3g : ∀ R, b3.Production R → ℝ≥0 := fun _ p => if (show Fin 3 from p) = 1 then 2 else 1
def b3h : ∀ R, b3.Production R → ℝ≥0 := fun R p => if R = true then 1 else b3g R p
def b3m : ∀ R, b3.Production R → ℝ≥0∞ := fun _ _ => 3⁻¹
def b3n : ∀ R, b3.Production R → ℝ≥0∞ := fun R p => if R = true then ![3⁻¹ + 6⁻¹, 3⁻¹ - 6⁻¹, 3⁻¹] p else 3⁻¹
theorem b3gp : b3.IsPositiveCharge b3g := fun R p => by unfold b3g; split_ifs <;> norm_num
theorem b3f : b3.HasChargeFloor b3g := ⟨1, one_pos, fun R p => by unfold b3g; split_ifs <;> norm_num⟩
theorem b3u : b3.IsUnnormalizedShares b3m := fun R p => ⟨by simp [b3m], by simp [b3m]⟩
theorem b33 : (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 1 := by
  rw [← two_mul, ← add_one_mul, show (2 + 1 : ℝ≥0∞) = 3 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp)]
theorem b3p : b3.IsShareProfile b3m := ⟨b3u, fun R => (show ∑' _ : Fin 3, (3⁻¹ : ℝ≥0∞) = 1 from (tsum_fintype _).trans ((Fin.sum_univ_three _).trans b33))⟩
theorem b3v : b3.IsSolvedCharge b3g b3m (b3.chargedLfp b3g b3m) := hNs b3gp b3u
theorem b3le (R : Bool) : b3.chargedLfp b3g b3m R ≤ 2 := by
  rw [hNl, ENNReal.inv_le_iff_inv_le]
  calc (2⁻¹ : ℝ≥0∞) = ∑' p : Fin 3, 3⁻¹ / 2 := by
        refine ((tsum_fintype (fun _ : Fin 3 => (3⁻¹ / 2 : ℝ≥0∞))).trans ?_).symm
        rw [Fin.sum_univ_three, ← ENNReal.add_div, ← ENNReal.add_div, b33, one_div]
    _ ≤ _ := ENNReal.tsum_le_tsum fun p => by
        refine ENNReal.div_le_div_left ?_ _
        unfold b3g; split_ifs <;> norm_num
theorem b3b : b3m ∈ b3.boundedChargeProfiles b3g := ⟨b3p, (iSup_le b3le).trans_lt (by simp)⟩
theorem b3t : 0 < b3.tangentMargin b3g b3m (b3.chargedLfp b3g b3m) := tangentMargin_pos_of_mem_boundedChargeProfiles b3f b3b
theorem b3T : ∀ T : Bool, T ≠ true → ∀ q : b3.Production T, b3h T q = b3g T q := fun T h q => if_neg h
theorem b3R : ∀ q : b3.Production true, q ≠ (show Fin 3 from 1) → b3h true q = b3g true q := fun q h => (if_pos rfl).trans (if_neg h).symm
theorem b3L : b3h true (show Fin 3 from 1) < b3g true (show Fin 3 from 1) := by
  rw [show b3h true (show Fin 3 from 1) = 1 from if_pos rfl, show b3g true (show Fin 3 from 1) = 2 from if_pos rfl]; norm_num
theorem b3P : 0 < b3h true (show Fin 3 from 1) := by rw [show b3h true (show Fin 3 from 1) = 1 from if_pos rfl]; norm_num
theorem b3S : CountableSkeleton.IsShareTransfer (G := b3) b3m b3n (R := true) (show Fin 3 from 0) (show Fin 3 from 1) 6⁻¹ where
  ne := (by decide : (0 : Fin 3) ≠ 1)
  pos := by simp
  lt_giver := ENNReal.inv_lt_inv.2 (by norm_num)
  receiver := if_pos rfl
  giver := if_pos rfl
  row_eq T hT r := if_neg hT
  rival_eq r h0 h1 := by
    refine (if_pos rfl).trans ?_
    revert r
    refine Fin.forall_fin_succ.2 ⟨fun h _ => absurd rfl h, Fin.forall_fin_two.2 ⟨fun _ h => absurd rfl h, fun _ _ => rfl⟩⟩
theorem b3lt : b3.prodCharge b3g (R := true) (b3.chargedLfp b3g b3m) (show Fin 3 from 0) < b3.prodCharge b3g (R := true) (b3.chargedLfp b3g b3m) (show Fin 3 from 1) := by
  rw [hNpc, hNpc]; unfold b3g; norm_num
theorem b36 : (3⁻¹ : ℝ≥0∞) + 6⁻¹ + (3⁻¹ - 6⁻¹) + 3⁻¹ = 1 := by
  have h : (6⁻¹ : ℝ≥0∞) ≤ 3⁻¹ := ENNReal.inv_le_inv.2 (by norm_num)
  rw [add_assoc (3⁻¹ : ℝ≥0∞) 6⁻¹, add_tsub_cancel_of_le h]; exact b33
theorem b3r (S : Bool) : 2⁻¹ * b3.chargedLfp b3g b3m S ≤ b3.chargedLfp b3g b3n S := by
  calc 2⁻¹ * b3.chargedLfp b3g b3m S ≤ 2⁻¹ * 2 := by gcongr; exact b3le S
    _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
    _ ≤ _ := by
      rw [hNl, ENNReal.le_inv_iff_le_inv, inv_one]
      calc _ ≤ ∑' p : Fin 3, b3n S p := ENNReal.tsum_le_tsum fun p => by
            refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
            unfold b3g; split_ifs <;> norm_num
        _ ≤ 1 := by
          cases S
          · exact ((tsum_fintype (fun _ : Fin 3 => (3⁻¹ : ℝ≥0∞))).trans ((Fin.sum_univ_three _).trans b33)).le
          · exact ((tsum_fintype (![3⁻¹ + 6⁻¹, 3⁻¹ - 6⁻¹, 3⁻¹] : Fin 3 → ℝ≥0∞)).trans ((Fin.sum_univ_three _).trans b36)).le
/-! the supercritical law's local rate -/
theorem upw (n : ℕ) (R S : Unit) : (boomC.meanMatrix superLaw.rows ^ n) R S = uPv.radius ^ n := by
  induction n generalizing R S with
  | zero => rw [pow_zero, pow_zero]; exact NonnegKernel.one_apply_self _
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype]
    refine (Fintype.sum_unique _).trans ?_
    rw [ih]; exact (congrArg _ (amm superRows_proper (by norm_num) _ _)).trans (pow_succ _ _).symm
theorem uloc (R : Unit) : 1 < boomC.localRate superLaw.rows R := by
  refine uP1.trans_le ?_
  unfold CountableSkeleton.localRate NonnegKernel.convergenceNorm
  simp only [upw]
  refine le_limsup_of_frequently_le ?_ 
  refine (eventually_ne_atTop 0).frequently.mono fun n hn => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hn), ENNReal.rpow_one]
theorem ubc (R : Unit) : 1 < boomC.boundedCollatzWielandt superLaw.rows R := by
  refine uP1.trans_le ?_
  unfold CountableSkeleton.boundedCollatzWielandt NonnegKernel.boundedCollatzWielandt
  refine le_iSup_of_le uPv.radius (le_iSup_of_le 1 (le_iSup_of_le (by simp) (le_iSup_of_le one_ne_zero (le_iSup_of_le uPv.eq.ge le_rfl))))
/-! hub floor at the critical law -/
theorem cav (R : Unit) : 1 + boomC.avoidanceVector critLaw.rows {()} R ≤ 1 := by
  have : boomC.avoidanceVector critLaw.rows {()} R ≤ 0 := by
    unfold CountableSkeleton.avoidanceVector
    rw [iInf_apply]
    refine (iInf_le _ 1).trans (le_of_eq ?_)
    exact if_pos rfl
  rw [le_zero_iff.1 this, add_zero]
/-! the surviving chain -/
theorem erw' (n : ℕ) : ∑' S, passStop.meanMatrix eQ.rows n S ≤ 1 := by
  simp only [CountableSkeleton.meanMatrix_apply]
  rw [ENNReal.tsum_comm]
  calc _ ≤ ∑' b, eQ.rows n b := ENNReal.tsum_le_tsum fun b => by
        rw [ENNReal.tsum_mul_left]
        refine mul_le_of_le_one_right' ?_
        rw [tsum_eq_single (n + 1) fun S hS => ?_]
        · cases b <;> simp
        · cases b
          · simp
          · exact Nat.cast_eq_zero.2 (Finsupp.single_eq_of_ne hS)
    _ = 1 := eQ.tsum_rows n
theorem eQx : passStop.extinctionVector eQ.rows 0 < 1 := EventChainWitness.extinctionVector_eventShares_lt_one ev0 0
theorem ele (R : ℕ) (_ : R ∉ (∅ : Set ℕ)) (p : passStop.Production R) : passStop.refCount p ≤ 1 := by
  unfold CountableSkeleton.refCount
  cases p
  · exact (congrArg Finsupp.degree (Finsupp.single_zero _)).trans_le (by simp)
  · exact (Finsupp.degree_single _ _).le
theorem elx : passStop.extinctionVector eQ.rows 0 < passStop.localExtinctionProb eQ.rows ∅ 0 := by
  refine eQx.trans_le ?_
  unfold CountableSkeleton.localExtinctionProb
  refine le_trans (le_of_eq ?_) (le_iSup (fun n : ℕ => ((passStop.generatingMap eQ.rows)^[n] (passStop.avoidanceVector eQ.rows ∅)) 0) 0)
  have h : ∀ n : ℕ, (passStop.avoidanceMap eQ.rows ∅)^[n] 1 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]; funext R
      rw [avoidanceMap_apply, if_neg (Set.notMem_empty _), generatingMap_apply]
      simpa using eQ.tsum_rows R
  change 1 = passStop.avoidanceVector eQ.rows ∅ 0
  unfold CountableSkeleton.avoidanceVector
  simp only [h]; simp
theorem hlx (A : Set Unit) (R : Unit) : 0 < haltK.localExtinctionProb haltKLaw.rows A R := by
  refine lt_of_lt_of_le ?_ (extinctionVector_le_localExtinctionProb haltKLaw.rows A R)
  rw [hxt]; exact one_pos
theorem hxp (R : Unit) : 0 < haltK.extinctionVector haltKLaw.rows R := by rw [hxt]; exact one_pos
end c4a
section c4b
open CountableSkeleton MarkedGaltonWatson
/-! the wall read through the chart: shares read off subcritical laws cluster -/
abbrev cta (t : ℕ) : ℝ := 1 / 2 - 1 / (4 * ((t : ℝ) + 1))
theorem cta1 (t : ℕ) : 1 / 4 ≤ cta t ∧ cta t < 1 / 2 := by
  have h : (0:ℝ) < t + 1 := by positivity
  have h1 : (1:ℝ) ≤ t + 1 := by simp
  refine ⟨?_, by unfold cta; linarith [show (0:ℝ) < 1 / (4 * ((t : ℝ) + 1)) by positivity]⟩
  have : 1 / (4 * ((t : ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold cta; linarith
def cQ (t : ℕ) : branchOrHalt.ProdFun := boomRows (cta t)
theorem cPs (t : ℕ) : branchOrHalt.IsProperLaw (cQ t) ∧ branchOrHalt.IsSubcriticalLaw (cQ t) := by
  have h := cta1 t
  refine ⟨boom_proper (by linarith) (by linarith), ?_⟩
  refine (Matrix.realRadius_lt_one_iff _).1 ?_
  change (branchOrHalt.meanMatrix (boomRows (cta t))).realRadius < 1
  rw [boom_radius (by linarith)]; linarith
theorem cPp (t : ℕ) : branchOrHalt.IsPositiveLaw (cQ t) := fun R p => by
  have h := cta1 t
  change 0 < if (p : ℕ) = 0 then cta t else 1 - cta t
  split_ifs <;> linarith
theorem cPl : Tendsto cQ atTop (𝓝 critRows) := by
  have h : Tendsto cta atTop (𝓝 (1 / 2)) := by
    have : Tendsto (fun t : ℕ => (1/4 : ℝ) * (1 / ((t : ℝ) + 1))) atTop (𝓝 ((1/4) * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at this
    have h2 := (tendsto_const_nhds (x := (1/2 : ℝ))).sub this
    rw [sub_zero] at h2
    refine h2.congr fun t => ?_
    unfold cta; congr 1; field_simp
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  change Tendsto (fun t => if (p : ℕ) = 0 then cta t else 1 - cta t) atTop (𝓝 (if (p : ℕ) = 0 then 1/2 else 1 - 1/2))
  split_ifs
  · exact h
  · exact tendsto_const_nhds.sub h
theorem cPm (R : Unit) : ∃ a : branchOrHalt.Production R → ℝ, MapClusterPt a atTop fun t p => branchOrHalt.chartInv (fun _ _ => 1) (cQ t) R p := by
  have hK : IsCompact (Set.Icc (0 : branchOrHalt.Production R → ℝ) fun _ => (branchOrHalt.n R : ℝ)) := isCompact_Icc
  have hin : ∀ t : ℕ, (fun p => branchOrHalt.chartInv (fun _ _ => 1) (cQ t) R p) ∈ Set.Icc (0 : branchOrHalt.Production R → ℝ) fun _ => (branchOrHalt.n R : ℝ) := fun t => by
    have h := ChargedChartBijection.isShareVector_chartInv (G := branchOrHalt) (γ := fun _ _ => 1) (Q := cQ t) (fun _ _ => one_pos) (cPs t).1 (cPp t) (cPs t).2
    refine ⟨fun p => (h.1 R p).le, fun p => ?_⟩
    exact (Finset.single_le_sum (f := fun p => branchOrHalt.chartInv (fun _ _ => 1) (cQ t) R p) (fun q _ => (h.1 R q).le) (Finset.mem_univ p)).trans (h.2 R).le
  obtain ⟨a, -, ha⟩ := hK.exists_mapClusterPt_of_frequently (l := atTop) (f := fun t p => branchOrHalt.chartInv (fun _ _ => 1) (cQ t) R p) (Eventually.of_forall hin).frequently
  exact ⟨a, ha⟩
def cPa (R : Unit) : branchOrHalt.Production R → ℝ := (cPm R).choose
theorem cPc (R : Unit) : MapClusterPt (cPa R) atTop fun t p => branchOrHalt.chartInv (fun _ _ => 1) (cQ t) R p := (cPm R).choose_spec
/-! first return series -/
theorem cfr (z : ℝ≥0∞) : ((boomC.meanMatrix critLaw.rows).firstReturnSeries ()).evalENNReal z = z := by
  rw [PowerSeries.evalENNReal_apply, tsum_eq_single 1 fun n hn => ?_]
  · unfold NonnegKernel.firstReturnSeries
    rw [NonnegKernel.coeff_succ_firstPassageSeries 
      , pow_zero, one_mul, pow_one, ← pow_one (boomC.meanMatrix critLaw.rows), cpow, one_mul]
  · unfold NonnegKernel.firstReturnSeries
    rcases n with _ | _ | n
    · rw [NonnegKernel.coeff_zero_firstPassageSeries, zero_mul]
    · exact absurd rfl hn
    · rw [NonnegKernel.coeff_succ_firstPassageSeries]
      have ht : (boomC.meanMatrix critLaw.rows).taboo {()} = 0 := funext fun i => funext fun j => NonnegKernel.taboo_apply_of_mem _ rfl i
      rw [ht, zero_pow (by omega), zero_mul]; simp
theorem hfs (z : ℝ≥0∞) : ((haltK.meanMatrix haltKLaw.rows).firstReturnSeries ()).evalENNReal z < 1 := by
  have h : ((haltK.meanMatrix haltKLaw.rows).firstReturnSeries ()) = 0 := by
    ext n
    unfold NonnegKernel.firstReturnSeries
    rw [hmm]
    rcases n with _ | n
    · rw [NonnegKernel.coeff_zero_firstPassageSeries]; simp
    · rw [NonnegKernel.coeff_succ_firstPassageSeries, mul_zero]; simp
  rw [h, PowerSeries.evalENNReal_apply]; simp
theorem hfe (V₀ : Set Unit) (S T : V₀) : (haltK.meanMatrix haltKLaw.rows).firstEntranceKernel V₀ S T ≠ ⊤ := by
  rw [hmm, NonnegKernel.firstEntranceKernel_apply]; simp
/-! merges -/
instance psf : Finite (Quotient (passStop.coarsestMerge passStop.unitCharge 0)) := pss_m.finite_coarsestMerge (d' := fun _ _ => 1) fun _ _ => rfl
/-! corpora -/
def hC1 : haltK.Corpus () := ⟨1, fun _ => .leafNode (default : halt.Production ()) (hm0 _ _), fun _ => 1, fun _ => one_pos⟩
theorem hC1r (R : Unit) : hC1.ruleCount R ≠ 0 := by
  unfold CountableSkeleton.Corpus.ruleCount
  rw [hrm]; simp [CountableSkeleton.Corpus.count, hC1, CountableSkeleton.Derivation.useCount, CountableSkeleton.Derivation.statisticSum_leafNode]; exact Finset.univ_nonempty (α := Fin 1) |>.ne_empty
def bst : boomC.Derivation () := .leafNode (show Fin 2 from 1) (by ext; rfl)
def bC1 : boomC.Corpus () := ⟨1, fun _ => bst, fun _ => 1, fun _ => one_pos⟩
theorem bC1u (p : boomC.Production ()) : bC1.count () p = if (show Fin 2 from p) = 1 then 1 else 0 := by
  simp [CountableSkeleton.Corpus.count, bC1, bst, CountableSkeleton.Derivation.useCount, CountableSkeleton.Derivation.statisticSum_leafNode, eq_comm]
  exact if_congr Iff.rfl ((Nat.cast_one (R := ℝ≥0∞)).symm.trans (congrArg _ (Finset.card_fin 1).symm)) rfl
theorem bC1r : bC1.ruleCount () ≠ 0 := by
  unfold CountableSkeleton.Corpus.ruleCount
  intro h
  have := ENNReal.tsum_eq_zero.1 h (show Fin 2 from 1)
  rw [bC1u] at this; simp at this
/-! lumping by the identity -/
theorem idl {V : Type*} (G : CountableSkeleton V) (Q : ∀ R, G.Production R → ℝ≥0∞) : G.IsLumpable Q id := fun R R' h c => by
  obtain rfl : R = R' := h
  rfl
theorem idm (G : CountableSkeleton Unit) (Q : ∀ R, G.Production R → ℝ≥0∞) (a b : Unit) : G.lumpedMeanMatrix Q id a b = G.meanMatrix Q a b := by
  unfold CountableSkeleton.lumpedMeanMatrix CountableSkeleton.classCountMean
  rw [dif_pos ⟨a, rfl⟩, CountableSkeleton.meanMatrix_apply]
  refine tsum_congr fun p => ?_
  rw [Finsupp.mapDomain_id]
theorem subM : (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix = Matrix.of fun _ _ => (1 / 2 : ℝ) := by
  ext a b
  rw [NonnegKernel.toMatrix_apply, idm]
  refine (congrArg ENNReal.toReal (amm subRows_proper (by norm_num) a b)).trans ?_
  rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
theorem subV : Matrix.vecMul (fun _ : Unit => (1:ℝ)) (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix = (1 / 2 : ℝ) • fun _ => 1 := by
  rw [subM]; ext a; simp [Matrix.vecMul, dotProduct]
theorem subI : (boomC.lumpedMeanMatrix subLaw.rows id).toMatrix.IsIrreducible := by
  rw [subM]
  exact Matrix.IsPrimitive.isIrreducible ⟨fun _ _ => by norm_num, 1, one_pos, fun i j => by simp⟩
/-! the rays -/
theorem pr2 : (passStop.meanMatrix InexactChainWitness.halfLaw.rows).IsHarmonic fun n => 2 ^ n :=
  (ChainFlowWitness.isHarmonic_halfLaw_iff _).2 ⟨1, by simp⟩
/-! the walk's rising boundary point -/
def wξ := TwoRayWalkWitness.exists_mem_minimalMartinBoundary_risingHarmonic.choose
theorem wξm : wξ ∈ NonnegKernel.minimalMartinBoundary (TwoRayWalkWitness.twoRayWalk.meanMatrix TwoRayWalkWitness.walkLaw.rows) (Pi.single 0 1) := TwoRayWalkWitness.exists_mem_minimalMartinBoundary_risingHarmonic.choose_spec.1
/-! the infinite line of branches -/
def bn (n : ℕ) : Address Unit := List.replicate n ((), 0)
theorem blI : IsInfiniteLine boomC.mult () w0 bn := fun n => by
  refine ⟨List.length_replicate, ?_, ⟨[((), 0)], List.replicate_append_replicate (n := n) (m := 1)⟩⟩
  have : ∀ (n : ℕ) (ω : Sample boomC.Production), (∀ u R, ω u R = (show Fin 2 from 0)) → IsNode boomC.mult () ω (bn n) := fun n => by
    induction n with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro ω h
      refine ⟨?_, ih _ fun u R => h _ R⟩
      rw [h]; exact two_pos
  exact this n w0 fun _ _ => rfl
/-! all pieces finite on the one-derivation grammar -/
def hw : Sample haltK.Production := fun _ _ => default
theorem hwE (A : Set Unit) (R : Unit) (ω : Sample haltK.Production) : ω ∈ Extinct (haltK.killedRegion A).mult R := by
  refine ⟨1, Finset.eq_empty_of_forall_notMem fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := mem_generation.1 hu
  match u, h1 with
  | [(S, i)], _ => exact hne R _ A S ⟨i, h2.1⟩
theorem hwE0 (R : Unit) (ω : Sample haltK.Production) : ω ∈ Extinct haltK.mult R := by
  refine ⟨1, Finset.eq_empty_of_forall_notMem fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := mem_generation.1 hu
  match u, h1 with
  | [(S, i)], _ => exact Nat.not_lt_zero _ (h2.1.trans_eq (by rw [hm0]; rfl))
theorem hwA (A : Set Unit) (s : Unit) : hw ∈ haltK.AllPiecesFinite A s := fun u _ _ => hwE _ _ _
theorem hwt : ∃ τ : haltK.Derivation (), tree haltK.mult () hw = τ.toTree := by
  have h := hwE0 () hw
  rw [extinct_eq_iUnion_tree_eq_toTree] at h
  simpa using h
def hwd := hwt.choose
theorem hwh : tree haltK.mult () hw = hwd.toTree := hwt.choose_spec
theorem hwB (R : (Set.univ : Set Unit)) : Nonempty (haltK.Block Set.univ (R : Unit)) := ⟨.node (default : halt.Production ()) fun S i => (hne _ _ _ _ i).elim⟩
abbrev ut : (Set.univ : Set Unit) := ⟨(), trivial⟩
def hwp : Σ R : (Set.univ : Set Unit), Option (haltK.Block Set.univ (R : Unit)) := ⟨ut, haltK.pieceBlock Set.univ () (pieceSample Set.univ haltK.mult Subtype.val (coreLabel ut) (ut : (Set.univ : Set Unit)) hw [] ut)⟩
theorem hwpe : haltK.pieceImage Set.univ ut hw [] = some hwp := tree_of_isNode trivial
/-! a system of one-node fragments on two looping rules -/
def lp2 : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R b := if b then Finsupp.single R 1 else 0
theorem lp2p (R : Bool) : lp2.IsProductive R := .step (show Bool from false) fun S h => absurd rfl h
abbrev lp2K : lp2.FragmentSystem Set.univ := FragmentSystem.depthSystem ∅ 0
theorem lp2t : lp2K.IsTiling := FragmentSystem.isTiling_depthSystem _ _
def lp2F (R : Bool) : lp2K.FragmentSet ⟨R, trivial⟩ := ⟨Fragment.ofProduction (show Bool from true), fun _ _ => rfl⟩
theorem lp2m (R : Bool) : lp2.mult R (show Bool from true) R = 1 := Finsupp.single_eq_same
def lp2h (R : Bool) : (lp2F R).1.Hole := (⟨⟨⟨R, Finsupp.mem_support_iff.2 ((lp2m R).trans_ne one_ne_zero)⟩, ⟨0, (lp2m R).symm ▸ one_pos⟩⟩, PUnit.unit⟩ : Σ x : lp2.ChildRef (R := R) (show Bool from true), (Fragment.hole (G := lp2) x.1.1).Hole)
theorem lp2r (R : Bool) : (lp2F R).1.holeRule (lp2h R) = R := rfl
/-! the rooted copy of the one-derivation grammar with one label -/
abbrev rc1 := _root_.PricedGrammars.LabeledCopy.rootedCopy halt (fun _ : Unit => Unit) ()
theorem rc1p (x : Option (Σ _ : Unit, Unit)) : rc1.IsMaskProductive (rc1.supportMask fun _ _ => (1:ℝ)) x := by
  have hs : ∀ y, rc1.IsMaskProductive (rc1.supportMask fun _ _ => (1:ℝ)) (some y) := fun y => by
    obtain ⟨p⟩ : Nonempty (rc1.Production (some y)) := inferInstance
    refine .step p ((rc1.mem_supportMask _ _).2 one_pos) fun S h => absurd ?_ h
    rcases S with _ | S
    · rfl
    · exact (Finset.card_eq_zero (s := Finset.univ.filter fun i : Fin (halt.mult y.1 p.1 S.1) => p.2 ⟨S.1, i⟩ = S.2)).2 (Finset.eq_empty_of_forall_notMem fun i _ => (show Fin 0 from i).elim0)
  rcases x with _ | y
  · obtain ⟨p⟩ : Nonempty (rc1.Production none) := inferInstance
    refine .step p ((rc1.mem_supportMask _ _).2 one_pos) fun S h => ?_
    rcases S with _ | S
    · exact absurd (if_neg (α := ℕ) (t := 1) (e := 0) (c := (none : Option (Σ _ : Unit, Unit)) = some ⟨(), p⟩) (by simp)) h
    · exact hs S
  · exact hs y
theorem rc1x : (CountableSkeleton.LabeledCopy.rootedCopy halt.toCountableSkeleton (fun _ : Unit => Unit) ()).extinctionVector (_root_.PricedGrammars.LabeledCopy.toCountableTable (G := halt) (fun _ : Unit => Unit) () fun _ _ => (1:ℝ)) none ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (CountableSkeleton.extinctionVector_le_of_generatingMap_le (s := 1) (fun x => ?_) none)
  rw [generatingMap_apply]
  have hs : Subsingleton ((CountableSkeleton.LabeledCopy.rootedCopy halt.toCountableSkeleton (fun _ : Unit => Unit) ()).Production x) := by
    rcases x with _ | x
    · exact inferInstanceAs (Subsingleton (ULift Unit))
    · refine ⟨fun a b => ?_⟩
      obtain ⟨p, c⟩ := a; obtain ⟨q, d⟩ := b
      obtain rfl : p = q := Subsingleton.elim (α := halt.Production ()) _ _
      exact congrArg _ (funext fun z => Subsingleton.elim (α := Unit) _ _)
  obtain ⟨p⟩ := (CountableSkeleton.LabeledCopy.rootedCopy halt.toCountableSkeleton (fun _ : Unit => Unit) ()).nonempty x
  rw [tsum_eq_single p fun q hq => absurd (hs.elim _ _) hq]
  simp [_root_.PricedGrammars.LabeledCopy.toCountableTable]
def rcx : ↥(rc1.keptReachSet (rc1.supportMask fun _ _ => (1:ℝ)) none (rc1p none)) := ⟨none, (rc1.mem_keptReachSet _ _).2 CountFlow.UsedReaches.refl⟩
/-! the pointing table on the one-derivation grammar -/
theorem ptE (s : Unit) {Q : ∀ R, haltK.Production R → ℝ≥0∞} (hs : (CountableSkeleton.LabeledCopy.rootedCopy haltK (fun _ => Bool) s).extinctionVector (CountableSkeleton.LabeledCopy.pointingTable haltK Q haltKCharge s) none ≠ 0)
    (hs' : (CountableSkeleton.LabeledCopy.rootedCopy haltK (fun _ => Bool) s).extinctionVector (CountableSkeleton.LabeledCopy.pointingTable haltK Q haltKCharge s) none ≠ ⊤) :
    ((CountableSkeleton.LabeledCopy.rootedCopy haltK (fun _ => Bool) s).narrowPart (CountableSkeleton.LabeledCopy.pointingTable haltK Q haltKCharge s) none hs).HasFiniteExpectedCharge (fun _ _ => 1) ((CountableSkeleton.LabeledCopy.rootedCopy haltK (fun _ => Bool) s).narrowLaw (CountableSkeleton.LabeledCopy.pointingTable haltK Q haltKCharge s) none hs hs').rows := by
  set L := (CountableSkeleton.LabeledCopy.rootedCopy haltK (fun _ => Bool) s).narrowLaw (CountableSkeleton.LabeledCopy.pointingTable haltK Q haltKCharge s) none hs hs'
  have hy : (CountableSkeleton.narrowPart _ _ _ hs).IsParkCertificate (fun _ _ => 1) L.rows (fun x => if x.1 = none then 2 else 1) := by
    refine ⟨fun x => by split_ifs <;> simp, fun x => by split_ifs <;> simp, fun x => ?_⟩
    have hd : (CountableSkeleton.narrowPart _ _ _ hs).chargePerNode (fun _ _ => 1) L.rows x = 1 := by
      unfold CountableSkeleton.chargePerNode; simpa using L.tsum_rows x
    rw [Pi.add_apply, hd, CountableSkeleton.meanMatrix_smul_apply]
    obtain ⟨x, hx⟩ := x
    rcases x with _ | x
    · rw [if_pos rfl]
      refine le_trans ?_ one_add_one_eq_two.le
      refine add_le_add_right ?_ 1
      refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (L.tsum_rows ⟨none, hx⟩).le
      refine mul_le_of_le_one_right' ?_
      rw [← tsum_mult_mul_eq_sum]
      let f : Option (Σ _ : Unit, Bool) → ℝ≥0∞ := fun S => ((Finsupp.single (some ⟨s, ULift.down p.1⟩) 1 : Option (Σ _ : Unit, Bool) →₀ ℕ) S : ℝ≥0∞) * if S = none then 2 else 1
      refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective f).trans ?_
      rw [tsum_eq_single (some ⟨s, ULift.down p.1⟩) fun S hS => by simp only [f]; rw [Finsupp.single_eq_of_ne hS]; simp]
      simp [f]
    · rw [if_neg (by simp)]
      refine le_of_eq ?_
      rw [ENNReal.tsum_eq_zero.2 fun p => ?_, add_zero]
      rw [Finset.sum_eq_zero fun S _ => ?_, mul_zero]
      have h0 : CountableSkeleton.LabeledCopy.copyMult haltK (fun _ => Bool) p.1 = 0 := by
        unfold CountableSkeleton.LabeledCopy.copyMult
        exact Finset.sum_eq_zero fun z _ => (Finsupp.mem_support_iff.1 z.1.2 (DFunLike.congr_fun (hm0 _ _) _)).elim
      refine mul_eq_zero_of_left (Nat.cast_eq_zero.2 ?_) _
      exact DFunLike.congr_fun h0 S.1
  exact fun x => ne_top_of_le_ne_top (hy.ne_top x) (hy.expectedCharge_le x)
end c4b
section c4c
open CountableSkeleton MarkedGaltonWatson
theorem hre (Q : ∀ R, haltK.Production R → ℝ≥0∞) (R : Unit) : haltK.rowEntropy Q R ≠ ⊤ := by
  unfold CountableSkeleton.rowEntropy
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq]
  exact ENNReal.ofReal_ne_top
theorem hp1 (x : Unit → ℝ≥0∞) (R : Unit) (p : haltK.Production R) : haltK.prodCharge haltKCharge x p = 1 := by
  unfold CountableSkeleton.prodCharge; rw [hm0 R p]; simp [haltKCharge]
theorem lpT (R : Unit) : lpK.chargedPhiAtShares (fun _ _ => 1) (fun _ _ => 1) (fun _ => ⊤) R = ⊤ := by
  change (∑' p : Unit, (1:ℝ≥0∞) / lpK.prodCharge (fun _ _ => 1) (fun _ => ⊤) (R := R) p)⁻¹ = ⊤
  rw [tsum_fintype]
  simp [CountableSkeleton.prodCharge, lpK]
theorem lpW (e : Unit → ℕ) (N : ℕ) (R : Unit) : ¬ lpK.IsProductiveWithin e N R := fun h => by
  induction h with
  | step _ p hp ih => exact ih () (by simp [lpK])
theorem hchr : haltK.HasPositiveRuleFloor haltKCharge (haltK.chartInv haltKCharge haltKLaw) := fun R => by
  rw [tsum_eq_single (default : halt.Production R) fun q hq => absurd (Subsingleton.elim _ _) hq]
  refine ENNReal.div_ne_top (((ENNReal.le_tsum _).trans_eq (isClosedShareProfile_chartInv haltKCharge_pos (hec haltKLaw) R)).trans_lt ENNReal.one_lt_top).ne ?_
  exact ENNReal.coe_ne_zero.2 (haltKCharge_pos _ _).ne'
theorem hpk : haltK.IsParkCertificate haltKCharge haltKLaw.rows 1 := ⟨fun _ => one_pos, fun _ => ENNReal.one_ne_top, fun R => by
  rw [hmm, A3.K0_smul, add_zero]; exact hpn R⟩
theorem cg1 (Q : haltK.ProperLaw) : haltK.IsTreeSystemFixedPoint Q.rows 1 := ⟨le_rfl, funext fun R => by
  rw [generatingMap_apply]; simpa using Q.tsum_rows R⟩
theorem h2u (n : ℕ) : passStop.expectedCharge passStop.unitCharge InexactChainWitness.halfLaw.rows n ≠ ⊤ := by
  have h := InexactChainWitness.expectedSize_halfLaw n
  have e : passStop.chargePerNode passStop.unitCharge InexactChainWitness.halfLaw.rows = 1 := funext fun R => by
    unfold CountableSkeleton.chargePerNode; simpa [CountableSkeleton.unitCharge] using InexactChainWitness.halfLaw.tsum_rows R
  unfold CountableSkeleton.expectedCharge; unfold CountableSkeleton.expectedSize at h
  rw [e]; exact ne_of_eq_of_ne h (by simp)
theorem h0R (y : Unit → ℝ≥0∞) (o : Unit) (z : ↑(haltK.component o) → ℝ≥0∞) : ((haltK.meanMatrix haltKLaw.rows).restrict (haltK.component o)).IsExcessive z := fun S => by
  rw [hmm, NonnegKernel.smul_apply]
  exact (ENNReal.tsum_eq_zero.2 fun T => by rw [NonnegKernel.restrict_apply]; exact zero_mul _).trans_le bot_le
theorem hr0 : (haltK.meanMatrix haltKLaw.rows).toMatrix.realRadius < 1 := by
  rw [hmm, show (0 : NonnegKernel Unit).toMatrix = 0 from by ext; simp [NonnegKernel.toMatrix_apply]]
  have h := boom_radius (a := 0) le_rfl
  rw [boom_mean, show (Matrix.of fun _ _ : Unit => (2 * 0 : ℝ)) = 0 from by ext; simp] at h
  rw [h]; norm_num
theorem hrT : haltK.IsReferenceTree () := ⟨fun S T T' p p' h => absurd (DFunLike.congr_fun (hm0 T p) S) h, fun T p => DFunLike.congr_fun (hm0 T p) ()⟩
theorem htt (i : Unit) : FamilyOfALawWitness.powerSkeleton.globalRate FamilyOfALawWitness.inverseSquareLaw.rows i = ⊤ :=
  top_le_iff.1 (FamilyOfALawWitness.localRate_inverseSquareLaw.ge.trans (NonnegKernel.convergenceNorm_le_rowGrowthRate _ _))
theorem hti : (FamilyOfALawWitness.powerSkeleton.meanMatrix FamilyOfALawWitness.inverseSquareLaw.rows).IsIrreducible := fun i j =>
  .single (by rw [FamilyOfALawWitness.meanMatrix_inverseSquareLaw]; simp)
end c4c

end
end HY.Store.C4
