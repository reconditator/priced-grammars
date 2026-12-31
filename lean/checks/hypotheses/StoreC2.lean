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
/- StoreC2.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.C2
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
noncomputable section
open Finset
set_option maxHeartbeats 3000000 in
theorem cA (C0 : ℝ) (hC : 1 ≤ C0) : ∃ κ > 0, ∃ m0 : ℝ, ∀ (m M : ℝ) (q H : ℕ → ℝ) (J : ℕ) (L lam Gt : ℝ),
    m0 ≤ m → 1 ≤ M → M ≤ m → m ≤ 2 * M → (∀ k, 0 ≤ q k) → (∀ k, 0 ≤ H k) → HasSum q 1 → Summable H → ∑' k, H k ≤ m →
    1 ≤ J → 0 ≤ lam → 0 ≤ Gt → Summable (fun k => (H k + m * q k) ^ 2) → ∑' k, (H k + m * q k) ^ 2 ≤ C0 * m →
    (∀ k, k + 1 < J → q k = (1 / 2) ^ (k + 1) * Real.exp (L - lam * (H k + (m - 1) * q k))) →
    (∀ k, J ≤ k + 1 → q k = (1 / 2) ^ (k + 1) * Real.exp (L - lam * Gt)) →
    ∑' k, (if J ≤ k + 1 then q k * (H k + (m - 1) * q k) else 0) ≤ 2 * q (J - 1) * Gt → Gt ≤ 2 * m →
    6 ≤ ∑' k, q k * (H k + (m - 1) * q k) → κ * m ≤ ({k | 1 / M ≤ q k}.ncard : ℝ) := by
  have hC0 : 0 < C0 := by linarith
  -- constants
  set κ1 : ℝ := 1 / (400 * C0 ^ 2) with hκ1
  have hκ1p : 0 < κ1 := by positivity
  set C2 : ℝ := 8 / κ1 + 6 * C0 with hC2
  have hC2p : 0 < C2 := by positivity
  refine ⟨1 / (2 * C2 ^ 2), by positivity, max (400 * C0) (16 * C0 * C2 ^ 2 + 16), ?_⟩
  intro m M q H J L lam Gt hm0 hM1 hMm hmM hq hH hqs hHs hHm hJ hlam hGt0 hS2 hS hEq hTl hGtS hGt2 h6
  have hm1 : 400 * C0 ≤ m := (le_max_left _ _).trans hm0
  have hm2 : 16 * C0 * C2 ^ 2 + 16 ≤ m := (le_max_right _ _).trans hm0
  have hmp : 0 < m := by nlinarith
  have hMp : 0 < M := by linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set G : ℕ → ℝ := fun k => H k + (m - 1) * q k with hGdef
  have hG0 : ∀ k, 0 ≤ G k := fun k => add_nonneg (hH k) (mul_nonneg (by nlinarith) (hq k))
  have hq1 : ∀ k, q k ≤ 1 := fun k => le_hasSum hqs k fun j _ => hq j
  have hGle : ∀ k, G k ≤ H k + m * q k := fun k => by simp only [hGdef]; nlinarith [hq k]
  have hsqs : ∀ s : Finset ℕ, ∑ k ∈ s, (H k + m * q k) ^ 2 ≤ C0 * m := fun s =>
    (hS2.sum_le_tsum s fun _ _ => sq_nonneg _).trans hS
  have hGs : ∀ s : Finset ℕ, ∑ k ∈ s, G k ^ 2 ≤ C0 * m := fun s =>
    (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (hG0 k) (hGle k) 2).trans (hsqs s)
  have hqs2 : ∀ s : Finset ℕ, ∑ k ∈ s, q k ^ 2 ≤ C0 / m := fun s => by
    have h1 : ∑ k ∈ s, (m * q k) ^ 2 ≤ C0 * m :=
      (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (mul_nonneg hmp.le (hq k)) (by linarith [hH k]) 2).trans (hsqs s)
    have h2 : ∑ k ∈ s, (m * q k) ^ 2 = m ^ 2 * ∑ k ∈ s, q k ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2] at h1
    rw [le_div_iff₀ hmp]
    nlinarith
  -- X
  set X : ℕ := ⌊m / (4 * C0)⌋₊ with hX
  have hX1 : (X : ℝ) ≤ m / (4 * C0) := Nat.floor_le (by positivity)
  have hX2 : m / (4 * C0) < X + 1 := Nat.lt_floor_add_one _
  have hX3 : (100 : ℝ) ≤ m / (4 * C0) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hX4 : (99 : ℝ) < X := by linarith
  have hX5 : m / (8 * C0) ≤ X := by
    have : m / (8 * C0) = m / (4 * C0) / 2 := by field_simp; ring
    rw [this]; linarith
  have hXm : (X : ℝ) ≤ m := hX1.trans (div_le_self hmp.le (by linarith))
  have hXC : (X : ℝ) * (C0 / m) ≤ 1 / 4 := by
    calc (X : ℝ) * (C0 / m) ≤ m / (4 * C0) * (C0 / m) := by gcongr
      _ = 1 / 4 := by field_simp
  have hhead : ∑ k ∈ range X, q k ≤ 1 / 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range X) (f := q)
    rw [card_range] at h
    have h2 : (∑ k ∈ range X, q k) ^ 2 ≤ (1 / 2) ^ 2 :=
      h.trans ((mul_le_mul_of_nonneg_left (hqs2 _) (Nat.cast_nonneg _)).trans (hXC.trans (by norm_num)))
    exact (abs_le_of_sq_le_sq' h2 (by norm_num)).2
  have htail : 1 / 2 ≤ ∑' k, q (k + X) := by
    have h := hqs.summable.sum_add_tsum_nat_add X
    rw [hqs.tsum_eq] at h
    linarith
  have hgeo : ∀ X : ℕ, HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + X + 1)) ((1 / 2) ^ X) := fun X => by
    have h := (hasSum_geometric_two).mul_left (((1 : ℝ) / 2) ^ (X + 1))
    have e : ((1 : ℝ) / 2) ^ (X + 1) * 2 = (1 / 2) ^ X := by rw [pow_succ]; ring
    rw [e] at h
    have e2 : (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + X + 1)) = fun k => ((1 : ℝ) / 2) ^ (X + 1) * (1 / 2) ^ k := funext fun k => by ring
    rw [e2]; exact h
  have hqsm : ∀ k, q k ^ 2 ≤ C0 / m := fun k => by simpa using hqs2 {k}
  have hsm : C0 / m ≤ 1 / (16 * C2 ^ 2) := by
    rw [div_le_div_iff₀ hmp (by positivity)]; nlinarith
  have hC26 : 6 ≤ C2 := by have : 0 < 8 / κ1 := by positivity
                           rw [hC2]; nlinarith
  have hq4 : ∀ k, q k ≤ 1 / (4 * C2) := fun k => by
    have h2 : q k ^ 2 ≤ (1 / (4 * C2)) ^ 2 := (hqsm k).trans (hsm.trans (le_of_eq (by field_simp; norm_num)))
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have hq5 : ∀ k, q k ≤ 1 / 24 := fun k => (hq4 k).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hJX : X + 1 < J := by
    by_contra hcon
    have h : ∀ k, q (k + X) = (1 / 2) ^ (k + X + 1) * Real.exp (L - lam * Gt) := fun k => hTl _ (by omega)
    have h2 : ∑' k, q (k + X) = (1 / 2) ^ X * Real.exp (L - lam * Gt) := by
      rw [tsum_congr h, tsum_mul_right, (hgeo X).tsum_eq]
    have h3 := h 0
    rw [zero_add] at h3
    have h4 : ∑' k, q (k + X) = 2 * q X := by rw [h2, h3, pow_succ]; ring
    linarith [hq5 X]
  have hqL : ∀ k, q k ≤ (1 / 2) ^ (k + 1) * Real.exp L := fun k => by
    rcases lt_or_ge (k + 1) J with h | h
    · rw [hEq k h]; gcongr; linarith [mul_nonneg hlam (hG0 k)]
    · rw [hTl k h]; gcongr; linarith [mul_nonneg hlam hGt0]
  have hL : (X - 1) * Real.log 2 ≤ L := by
    have h1 : ∑' k, q (k + X) ≤ (1 / 2) ^ X * Real.exp L := by
      rw [← (hgeo X).tsum_eq, ← tsum_mul_right]
      exact ((summable_nat_add_iff X).2 hqs.summable).tsum_le_tsum (fun k => hqL _) ((hgeo X).summable.mul_right _)
    have h2 := Real.log_le_log (by norm_num) (htail.trans h1)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, one_div, Real.log_inv] at h2
    linarith
  -- the equation in logarithms
  have hqp : ∀ k, 0 < q k := fun k => by
    rcases lt_or_ge (k + 1) J with h | h
    · rw [hEq k h]; positivity
    · rw [hTl k h]; positivity
  have hlog : ∀ k, k + 1 < J → lam * G k = L - (k + 1) * Real.log 2 - Real.log (q k) := fun k h => by
    have h2 := congrArg Real.log (hEq k h)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, one_div, Real.log_inv] at h2
    push_cast at h2
    simp only [hGdef]; linarith
  have hlogt : lam * Gt = L - J * Real.log 2 - Real.log (q (J - 1)) := by
    have e : J - 1 + 1 = J := by omega
    have h2 := congrArg Real.log (hTl (J - 1) (by omega))
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, one_div, Real.log_inv, e] at h2
    linarith
  have hlow : ∀ k < X, L - X * Real.log 2 ≤ lam * G k ∧ L - (k + 1) * Real.log 2 ≤ lam * G k := fun k hk => by
    have h1 := hlog k (by omega)
    have h2 := Real.log_nonpos (hq k) (hq1 k)
    have h3 : ((k : ℝ) + 1) ≤ X := by exact_mod_cast hk
    constructor <;> nlinarith
  -- strength
  have hlamlow : κ1 * m ≤ lam := by
    set Y : ℕ := X / 2 with hY
    have hY1 : (X : ℝ) / 2 - 1 ≤ Y := by
      have : X ≤ 2 * Y + 1 := by omega
      have : (X : ℝ) ≤ 2 * Y + 1 := by exact_mod_cast this
      linarith
    have hY2 : (Y : ℝ) ≤ X / 2 := by
      have : 2 * Y ≤ X := by omega
      have : 2 * (Y : ℝ) ≤ X := by exact_mod_cast this
      linarith
    have hb : ∀ k ∈ range Y, ((X : ℝ) / 4) ^ 2 ≤ lam ^ 2 * G k ^ 2 := fun k hk => by
      rw [mem_range] at hk
      have h1 := (hlow k (by omega)).2
      have h3 : ((k : ℝ) + 1) ≤ Y := by exact_mod_cast hk
      have h4 : (X : ℝ) / 4 ≤ lam * G k := by
        have : ((X : ℝ) / 2 - 1) * 0.69 ≤ (X - 1 - (k + 1)) * Real.log 2 := by
          apply mul_le_mul <;> linarith
        linarith
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h4 2
    have hs := Finset.sum_le_sum hb
    rw [sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum] at hs
    have h5 : (X : ℝ) ^ 3 / 64 ≤ lam ^ 2 * (C0 * m) := by
      refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left (hGs _) (sq_nonneg _)))
      have : (X : ℝ) / 4 ≤ Y := by linarith
      calc (X : ℝ) ^ 3 / 64 = X / 4 * (X / 4) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h6 : (m / (8 * C0)) ^ 3 / 64 ≤ lam ^ 2 * (C0 * m) := le_trans (by gcongr) h5
    have h7 : (κ1 * m) ^ 2 ≤ lam ^ 2 := by
      have e : (m / (8 * C0)) ^ 3 / 64 = (m ^ 2 / (32768 * C0 ^ 4)) * (C0 * m) := by field_simp; norm_num
      rw [e] at h6
      have h8 := le_of_mul_le_mul_right h6 (by positivity)
      refine le_trans ?_ h8
      rw [hκ1]
      have : (1 / (400 * C0 ^ 2) * m) ^ 2 = m ^ 2 / (160000 * C0 ^ 4) := by field_simp; norm_num
      rw [this]
      gcongr; norm_num
    exact (abs_le_of_sq_le_sq' h7 hlam).2
  have hlamp : 0 < lam := lt_of_lt_of_le (by positivity) hlamlow
  -- the bound on a staleness
  have hbd : ∀ g : ℝ, lam * g ≤ L + 2 * Real.log M → g ≤ C2 := fun g hg => by
    by_contra hcon
    push Not at hcon
    have hlM : Real.log M ≤ m := (Real.log_le_sub_one_of_pos hMp).trans (by linarith)
    have h4 : 4 / κ1 * lam ≥ 4 * m := by
      calc 4 * m = 4 / κ1 * (κ1 * m) := by field_simp
        _ ≤ _ := by gcongr
    have hge : ∀ k ∈ range X, (g / 2) ^ 2 ≤ G k ^ 2 := fun k hk => by
      have h1 := (hlow k (mem_range.1 hk)).1
      have h2 : g / 2 ≤ G k := by
        have h3 : lam * (g / 2) ≤ lam * G k := by
          have : (X : ℝ) * Real.log 2 ≤ m := by nlinarith
          have h9 : 8 / κ1 ≤ g := by nlinarith
          have h10 : 4 / κ1 ≤ g / 2 := by have : 8 / κ1 = 2 * (4 / κ1) := by ring
                                          linarith
          have h11 : 4 / κ1 * lam ≤ g / 2 * lam := by gcongr
          nlinarith
        exact le_of_mul_le_mul_left h3 hlamp
      exact pow_le_pow_left₀ (by linarith) h2 2
    have hs := (Finset.sum_le_sum hge).trans (hGs _)
    rw [sum_const, card_range, nsmul_eq_mul] at hs
    have h8 : m / (8 * C0) * (g / 2) ^ 2 ≤ C0 * m := le_trans (by gcongr) hs
    have h9 : (g / 2) ^ 2 ≤ 8 * C0 ^ 2 := by
      have : m / (8 * C0) * (g / 2) ^ 2 = m * ((g / 2) ^ 2 / (8 * C0)) := by ring
      rw [this, mul_comm C0 m] at h8
      have := le_of_mul_le_mul_left h8 hmp
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have h10 : 6 * C0 < g := by have : 0 < 8 / κ1 := by positivity
                                linarith
    nlinarith
  -- the split
  set A : Set ℕ := {k | 1 / M ≤ q k} with hA
  have hAf : A.Finite := by
    have h := hqs.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (show 0 < 1 / M by positivity))
    exact h.subset fun k hk h => absurd (show q k < 1 / M from h) (not_lt.2 hk)
  set c : ℝ := C2 * (2 * C2 / m) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ k, q k * G k ≤ (if J ≤ k + 1 then q k * G k else 0) + (H k / M + m / M * q k) +
      (if k ∈ hAf.toFinset then c else 0) := fun k => by
    have hnn : 0 ≤ H k / M + m / M * q k := add_nonneg (div_nonneg (hH k) hMp.le) (mul_nonneg (by positivity) (hq k))
    have hci : 0 ≤ (if k ∈ hAf.toFinset then c else 0) := by split_ifs <;> [exact hc0; exact le_rfl]
    by_cases hk : J ≤ k + 1
    · rw [if_pos hk]; linarith
    rw [if_neg hk]
    push Not at hk
    by_cases hkA : 1 / M ≤ q k
    · rw [if_pos (hAf.mem_toFinset.2 hkA)]
      have h1 := hlog k hk
      have h2 : -Real.log M ≤ Real.log (q k) := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hkA
      have h3 : G k ≤ C2 := hbd _ (by
        have := Real.log_nonneg hM1
        have : 0 ≤ ((k : ℝ) + 1) * Real.log 2 := by positivity
        linarith)
      have h4 : q k ≤ 2 * C2 / m := by
        rw [le_div_iff₀ hmp]
        have : (m - 1) * q k ≤ C2 := by have := hH k; simp only [hGdef] at h3; linarith
        have : m / 2 * q k ≤ (m - 1) * q k := mul_le_mul_of_nonneg_right (by linarith) (hq k)
        linarith
      have h5 : q k * G k ≤ c := by
        rw [hc, mul_comm C2]; exact mul_le_mul h4 h3 (hG0 k) (by positivity)
      linarith
    · push Not at hkA
      have h1 : q k * G k ≤ 1 / M * (H k + m * q k) := mul_le_mul hkA.le (hGle k) (hG0 k) (by positivity)
      have h2 : 1 / M * (H k + m * q k) = H k / M + m / M * q k := by ring
      linarith
  have hGm : ∀ k, G k ≤ m + m := fun k => by
    have := hHs.le_tsum k fun j _ => hH j
    have := hGle k
    nlinarith [hq1 k]
  have hsqG : Summable fun k => q k * G k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hq k) (hG0 k)) (fun k => mul_le_mul_of_nonneg_left (hGm k) (hq k)) (hqs.summable.mul_right _)
  have hs1 : Summable fun k => (if J ≤ k + 1 then q k * G k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact mul_nonneg (hq k) (hG0 k); exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hq k) (hG0 k)]) hsqG
  have hs2 : HasSum (fun k => H k / M + m / M * q k) ((∑' k, H k) / M + m / M * 1) :=
    (hHs.hasSum.div_const M).add (hqs.mul_left _)
  have hs3 : HasSum (fun k => if k ∈ hAf.toFinset then c else 0) (hAf.toFinset.card * c) := by
    have h : HasSum (fun k => if k ∈ hAf.toFinset then c else 0) (∑ k ∈ hAf.toFinset, if k ∈ hAf.toFinset then c else 0) := hasSum_sum_of_ne_finset_zero fun k hk => if_neg hk
    rwa [Finset.sum_congr rfl fun k hk => if_pos hk, sum_const, nsmul_eq_mul] at h
  have hfin := hsqG.tsum_le_tsum hpt ((hs1.add hs2.summable).add hs3.summable)
  rw [(hs1.add hs2.summable).tsum_add hs3.summable, hs1.tsum_add hs2.summable, hs2.tsum_eq, hs3.tsum_eq] at hfin
  have hmM' : m / M ≤ 2 := by rw [div_le_iff₀ hMp]; exact hmM
  have hHM : (∑' k, H k) / M ≤ 2 := (div_le_div_of_nonneg_right hHm hMp.le).trans hmM'
  have htl1 : 2 * q (J - 1) * Gt ≤ 1 := by
    by_cases h : 1 / M ^ 2 ≤ q (J - 1)
    · have h2 : -(2 * Real.log M) ≤ Real.log (q (J - 1)) := by
        have := Real.log_le_log (by positivity) h
        rwa [one_div, Real.log_inv, Real.log_pow] at this
      have h3 : Gt ≤ C2 := hbd _ (by
        have : 0 ≤ (J : ℝ) * Real.log 2 := by positivity
        linarith)
      calc 2 * q (J - 1) * Gt ≤ 2 * (1 / (4 * C2)) * C2 := by
            have := hq4 (J - 1); have := hq (J - 1); gcongr
        _ ≤ 1 := by field_simp; norm_num
    · push Not at h
      calc 2 * q (J - 1) * Gt ≤ 2 * (1 / M ^ 2) * (4 * M) := by
            have := hq (J - 1); gcongr; linarith
        _ = 8 / M := by field_simp; norm_num
        _ ≤ 1 := by rw [div_le_one hMp]; linarith
  have hcard : 1 ≤ (hAf.toFinset.card : ℝ) * c := by
    have h6' : 6 ≤ ∑' k, q k * G k := h6
    have hGtS' : (∑' k, if J ≤ k + 1 then q k * G k else 0) ≤ 2 * q (J - 1) * Gt := hGtS
    linarith
  rw [Set.ncard_eq_toFinset_card A hAf]
  rw [hc, show C2 * (2 * C2 / m) = 2 * C2 ^ 2 / m by ring, ← mul_div_assoc, le_div_iff₀ hmp, one_mul] at hcard
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact hcard
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy
def tow : ℕ → rs.Derivation ()
  | 0 => .node (G := rs) false (fun _ i => i.elim0)
  | k + 1 => .node (G := rs) true (fun _ _ => tow k)
theorem tow_n : ∀ k, DerivationLaw.nodeCount (tow k) = k + 1
  | 0 => ncf _
  | k + 1 => by rw [tow, nct, tow_n k]; ring
def towe : ℕ ≃ rs.Derivation () := Equiv.ofBijective tow ⟨fun a b h => by have := congrArg DerivationLaw.nodeCount h; rw [tow_n, tow_n] at this; omega,
  fun τ => ⟨DerivationLaw.nodeCount τ - 1, rs_inj _ _ (by rw [tow_n]; have := ncp τ; omega)⟩⟩
theorem towe_n (k : ℕ) : DerivationLaw.nodeCount (towe k) = k + 1 := tow_n k
theorem rP_t (k : ℕ) : ((rP : Measure (rs.Derivation ())) {towe k}).toReal = (1/2 : ℝ) ^ (k + 1) := by
  rw [rP_s, rs_prob, towe_n, ENNReal.toReal_ofReal (by positivity)]
theorem hsQ {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] (Q : Measure T) [IsProbabilityMeasure Q] :
    HasSum (fun τ => (Q {τ}).toReal) 1 := by
  have h := Measure.tsum_indicator_apply_singleton Q Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at h
  have h2 := ENNReal.hasSum_toReal (f := fun τ => Q {τ}) (by rw [h]; exact ENNReal.one_ne_top)
  rwa [← ENNReal.tsum_toReal_eq (fun τ => measure_ne_top Q _), h, ENNReal.toReal_one] at h2
/-- hits -/
def hit {T κ : Type*} [MeasurableSpace T] (F : DrawFamily T κ) (τ : T) : ℝ := ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal
theorem hitS {T κ : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) : HasSum (hit F) (F.drawCount : ℝ) := by
  rw [DrawFamily.drawCount, Nat.cast_sum]
  refine hasSum_sum fun k hk => ?_
  have := hF k hk
  simpa using (hsQ (F.law k)).mul_left (F.count k : ℝ)
theorem hit0 {T κ : Type*} [MeasurableSpace T] (F : DrawFamily T κ) (τ : T) : 0 ≤ hit F τ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
theorem hitP {T κ : Type*} [MeasurableSpace T] (F : DrawFamily T κ) (τ : T) : Ramp.profileHits (Ramp.massProfile F.lawProfile τ) = hit F τ :=
  Ramp.profileHits_massProfile_lawProfile F τ
theorem sqh (h : Multiset (ℝ≥0∞ × ℕ)) (hh : Ramp.IsMassProfile h) : Ramp.profileHits h ^ 2 ≤ 2 * Ramp.pairMass h + Ramp.profileHits h := by
  have : (h.map fun x => (x.2 : ℝ) * x.1.toReal ^ 2).sum ≤ Ramp.profileHits h := by
    refine Multiset.sum_map_le_sum_map _ _ fun x hx => ?_
    have h1 : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hh x hx)
    have h0 : 0 ≤ x.1.toReal := ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  rw [Ramp.pairMass]; linarith
section
variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*} {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
  (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ)
include hF
theorem extP : Ramp.IsLawProfile (F.extend Q m).lawProfile := by
  rw [DrawFamily.lawProfile_extend]; exact (Ramp.isLawProfile_lawProfile hF).cons Q m
omit [MeasurableSingletonClass T] [Countable T] hF [IsProbabilityMeasure Q] in
theorem extH (τ : T) : Ramp.profileHits (Ramp.massProfile (F.extend Q m).lawProfile τ) = hit F τ + m * (Q {τ}).toReal := by
  rw [DrawFamily.lawProfile_extend, Ramp.massProfile, Multiset.map_cons, Ramp.profileHits_cons, add_comm]
  exact congrArg (· + _) (hitP F τ)
theorem sq_b : Summable (fun τ => (hit F τ + m * (Q {τ}).toReal) ^ 2) ∧
    ∑' τ, (hit F τ + m * (Q {τ}).toReal) ^ 2 ≤ 2 * (Ramp.collisionMeasure : RepeatMeasure T).total (F.extend Q m) + (F.drawCount + m) := by
  have hp := extP hF Q m
  have h1 := (Ramp.summable_pairMass hp).hasSum.mul_left 2
  have h2 : HasSum (fun τ => hit F τ + m * (Q {τ}).toReal) (F.drawCount + m : ℝ) := by
    simpa using (hitS F hF).add ((hsQ Q).mul_left (m : ℝ))
  have hle : ∀ τ, (hit F τ + m * (Q {τ}).toReal) ^ 2 ≤ 2 * Ramp.pairMass (Ramp.massProfile (F.extend Q m).lawProfile τ) + (hit F τ + m * (Q {τ}).toReal) := fun τ => by
    have := sqh _ (hp.isMassProfile τ)
    rwa [extH] at this
  have hs := Summable.of_nonneg_of_le (fun τ => sq_nonneg _) hle (h1.add h2).summable
  exact ⟨hs, hasSum_le hle hs.hasSum (h1.add h2)⟩
theorem st_le : (Ramp.collisionMeasure : RepeatMeasure T).stagePart F m Q ≤ ∑' τ, (Q {τ}).toReal * (hit F τ + ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal) := by
  change ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal, Ramp.collisionGradient (Ramp.massProfile F.lawProfile τ) m u ≤ _
  simp_rw [Ramp.integral_collisionGradient, hitP]
  have hq1 : ∀ τ, (Q {τ}).toReal ≤ 1 := fun τ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hsum : Summable fun τ => (Q {τ}).toReal * (hit F τ + ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal) :=
    Summable.of_nonneg_of_le (fun τ => mul_nonneg ENNReal.toReal_nonneg (add_nonneg (hit0 F τ) (by positivity)))
      (fun τ => mul_le_of_le_one_left (add_nonneg (hit0 F τ) (by positivity)) (hq1 τ)) ((hitS F hF).summable.add ((hsQ Q).summable.mul_left _))
  have hle : ∀ τ, hit F τ * (Q {τ}).toReal + ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal ^ 2 / 2 ≤ (Q {τ}).toReal * (hit F τ + ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal) := fun τ => by
    have : 0 ≤ ((m - 1 : ℕ) : ℝ) * (Q {τ}).toReal ^ 2 := by positivity
    nlinarith
  have hs2 := Summable.of_nonneg_of_le (fun τ => add_nonneg (mul_nonneg (hit0 F τ) ENNReal.toReal_nonneg) (by positivity)) hle hsum
  exact hs2.tsum_le_tsum hle hsum
end
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
section
variable (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (hδ : 0 < δ)
abbrev lw : ℕ → ProbabilityMeasure (rs.Derivation ()) := CappedRamp.stageLaws CappedRamp.RatioCap.size rP DerivationLaw.nodeCount R δ 1 checkpoints
abbrev hiF (j : ℕ) : DrawFamily (rs.Derivation ()) (Fin j) := StageClock.earlierStages checkpoints (lw R δ) j
abbrev mm (j : ℕ) : ℕ := StageClock.stageDrawCount checkpoints (checkpoints (j + 1)) j
theorem hiFp (j : ℕ) : ∀ k ∈ (hiF R δ j).stages, IsProbabilityMeasure ((hiF R δ j).law k) := fun k _ => (lw R δ k).2
theorem mm1 (j : ℕ) : 1 ≤ mm j := (by norm_num : 1 ≤ 2).trans (ck.two_le_stageDrawCount j)
include hδ
theorem stg (j : ℕ) : ∃ (J : ℕ) (lam : ℝ≥0), 1 ≤ J ∧ lw R δ j = Ramp.truncatedProjection rP DerivationLaw.nodeCount (J : ℕ∞) R (hiF R δ j) (mm j) lam ∧
    R.reading (hiF R δ j) (lw R δ j) (mm j) ≤ δ ∧ (0 < lam → R.reading (hiF R δ j) (lw R δ j) (mm j) = δ) ∧
    R.total (hiF R δ j) ≤ δ * (hiF R δ j).drawCount := by
  have hq := fun i => ratioCap_stageLaws_qualifying_of_derivations rs_g B8.lh_h.1 B8.lh_h.2.1 B8.lh_h.2.2 CappedRamp.RatioCap.size rP rfl R rs_cyc ck hδ one_pos i
  have hs := (CappedRamp.truncationLevel_spec _ _ _ _ _ _ _ _ (hq j)).1
  set J := CappedRamp.truncationLevel CappedRamp.RatioCap.size rP DerivationLaw.nodeCount R δ 1 (hiF R δ j) (mm j) with hJ
  have e : lw R δ j = Ramp.truncatedProjection rP DerivationLaw.nodeCount (J : ℕ∞) R (hiF R δ j) (mm j)
      (Ramp.leastStrength rP DerivationLaw.nodeCount (J : ℕ∞) R (hiF R δ j) (mm j) δ).toNNReal := by
    rw [lw, CappedRamp.stageLaws_eq, CappedRamp.stageLawStep_of_exists _ _ _ _ _ _ _ _ (hq j)]
  refine ⟨J, (Ramp.leastStrength rP DerivationLaw.nodeCount (J : ℕ∞) R (hiF R δ j) (mm j) δ).toNNReal, hs.1, e, ?_, fun h => ?_, ?_⟩
  · rw [e]; exact (Ramp.isLeast_leastStrength _ _ _ R (hiFp R δ j) (mm1 j) hs.2.2.1).1
  · rw [e]; exact Ramp.reading_truncatedProjection_eq_of_leastStrength_pos _ _ _ R (hiFp R δ j) (mm1 j) hs.2.2.1 (ENNReal.toNNReal_pos_iff.1 h).1
  · exact CappedRamp.total_earlierStages_stageLaws_le _ _ _ _ ck j fun i _ => hq i
end
/-- the gradient at the outcome of size `k+1`, the masses -/
def qk (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j k : ℕ) : ℝ := ((lw R δ j : Measure (rs.Derivation ())) {towe k}).toReal
def gk (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j k : ℕ) : ℝ := R.grad (hiF R δ j) (mm j) (towe k) (qk R δ j k)
theorem gk0 (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j k : ℕ) : 0 ≤ gk R δ j k :=
  R.gradient_nonneg _ _ _ ((Ramp.isLawProfile_lawProfile (hiFp R δ j)).isMassProfile _) ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
theorem mnc (a b c : ℕ) : min (a : ℕ∞) (b : ℕ∞) = (c : ℕ∞) ↔ min a b = c := by
  rcases le_total a b with h | h
  · rw [min_eq_left (Nat.cast_le.2 h), min_eq_left h, Nat.cast_inj]
  · rw [min_eq_right (Nat.cast_le.2 h), min_eq_right h, Nat.cast_inj]
theorem trc {J k : ℕ} (h : k + 1 < J) (c : ℕ) : truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (towe c) = ((k + 1 : ℕ) : ℕ∞) ↔ c = k := by
  rw [truncatedSize, towe_n, mnc]; omega
theorem trt {J : ℕ} (c : ℕ) : truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (towe c) = (J : ℕ∞) ↔ J ≤ c + 1 := by
  rw [truncatedSize, towe_n, mnc]; omega
theorem geoJ (J : ℕ) (hJ : 1 ≤ J) : HasSum (fun k : ℕ => if J ≤ k + 1 then ((1 : ℝ) / 2) ^ (k + 1) else 0) ((1 / 2) ^ (J - 1)) := by
  rw [← hasSum_nat_add_iff' (J - 1)]
  have e0 : ∑ i ∈ Finset.range (J - 1), (if J ≤ i + 1 then ((1 : ℝ) / 2) ^ (i + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.1 hi; omega)
  rw [e0, sub_zero]
  have h := (hasSum_geometric_two).mul_left (((1 : ℝ) / 2) ^ J)
  have e : ((1 : ℝ) / 2) ^ J * 2 = (1 / 2) ^ (J - 1) := by obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hJ; rw [pow_succ, Nat.add_sub_cancel]; ring
  rw [e] at h
  refine (congrArg (HasSum · _) (funext fun k => ?_)).mpr h
  rw [if_pos (by omega), ← pow_add]; congr 1; omega
/-- **the ramp equation of a stage** on the rigid loop, at any repeat measure. -/
theorem req (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j J : ℕ) (hJ : 1 ≤ J) (lam : ℝ≥0)
    (e : lw R δ j = Ramp.truncatedProjection rP DerivationLaw.nodeCount (J : ℕ∞) R (hiF R δ j) (mm j) lam) :
    ∃ L Gt : ℝ, 0 ≤ Gt ∧ Gt ≤ R.bound (hiF R δ j) (mm j) ∧ (∀ k, k + 1 < J → qk R δ j k = (1 / 2) ^ (k + 1) * Real.exp (L - lam * gk R δ j k)) ∧
      (∀ k, J ≤ k + 1 → qk R δ j k = (1 / 2) ^ (k + 1) * Real.exp (L - lam * Gt)) ∧
      HasSum (fun k => if J ≤ k + 1 then qk R δ j k * gk R δ j k else 0) (2 * qk R δ j (J - 1) * Gt) := by
  obtain ⟨Z, hZ, -, h1, -⟩ := Ramp.exists_normalizer_truncatedProjection rP DerivationLaw.nodeCount R (hiFp R δ j) (mm1 j) lam J
  rw [← e] at h1
  set st := Ramp.staleness (rP : Measure (rs.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞)) R (hiF R δ j) (lw R δ j) (mm j) with hst
  have hstb : ∀ c, st c ≤ ENNReal.ofReal (R.bound (hiF R δ j) (mm j)) := fun c => Ramp.staleness_le_bound _ _ R (hiFp R δ j) _ _ c
  have hb0 : 0 ≤ R.bound (hiF R δ j) (mm j) := (gk0 R δ j 0).trans (R.gradient_le_gradBound _ (Ramp.isLawProfile_lawProfile (hiFp R δ j)) _ _ _ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)))
  have hform : ∀ k, qk R δ j k = (1 / 2) ^ (k + 1) * Real.exp (-Real.log Z - lam * (st (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (towe k))).toReal) := fun k => by
    rw [qk, h1, rP_t, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ]
    ring
  have hcl : ∀ c, st c = ((rP : Measure (rs.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) ⁻¹' {c}))⁻¹ *
      ∑' k, if truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (towe k) = c then (rP : Measure (rs.Derivation ())) {towe k} * ENNReal.ofReal (gk R δ j k) else 0 := fun c => by
    rw [hst, Ramp.staleness, ← towe.tsum_eq]
    congr 1
    exact tsum_congr fun k => by simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]; congr
  have hPc : ∀ c, (rP : Measure (rs.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) ⁻¹' {c}) =
      ∑' k, if truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (towe k) = c then (rP : Measure (rs.Derivation ())) {towe k} else 0 := fun c => by
    rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete, ← towe.tsum_eq]
    exact tsum_congr fun k => by simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  have hPk : ∀ k, (rP : Measure (rs.Derivation ())) {towe k} = ENNReal.ofReal ((1 / 2) ^ (k + 1)) := fun k => by
    rw [← rP_t, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hbel : ∀ k, k + 1 < J → st ((k + 1 : ℕ) : ℕ∞) = ENNReal.ofReal (gk R δ j k) := fun k hk => by
    rw [hcl, hPc, tsum_congr fun c => if_congr (trc hk c) rfl rfl, tsum_congr fun c => if_congr (trc hk c) rfl rfl, tsum_ite_eq, tsum_ite_eq,
      ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
    · rw [hPk]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · exact measure_ne_top _ _
  refine ⟨-Real.log Z, (st (J : ℕ∞)).toReal, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hb0 (hstb _), fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [hform, (trc hk k).2 rfl, hbel k hk, ENNReal.toReal_ofReal (gk0 R δ j k)]
  · rw [hform, (trt k).2 hk]
  · have hPt : (rP : Measure (rs.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) ⁻¹' {(J : ℕ∞)}) = ENNReal.ofReal ((1 / 2) ^ (J - 1)) := by
      rw [hPc, tsum_congr fun c => if_congr (trt c) (hPk c) rfl, ← (geoJ J hJ).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun k => by split_ifs <;> positivity) (geoJ J hJ).summable]
      exact tsum_congr fun k => by split_ifs <;> simp
    have hne : st (J : ℕ∞) ≠ ⊤ := ((hstb _).trans_lt ENNReal.ofReal_lt_top).ne
    set D : ℝ := Real.exp (-Real.log Z - lam * (st (J : ℕ∞)).toReal) with hD
    have hS : ∑' k, ENNReal.ofReal (if J ≤ k + 1 then (1 / 2) ^ (k + 1) * gk R δ j k else 0) = ENNReal.ofReal ((1 / 2) ^ (J - 1)) * st (J : ℕ∞) := by
      rw [hcl, hPt, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]
      refine tsum_congr fun k => ?_
      by_cases h : J ≤ k + 1
      · rw [if_pos h, if_pos ((trt k).2 h), hPk, ENNReal.ofReal_mul (by positivity)]
      · rw [if_neg h, if_neg (mt (trt k).1 h), ENNReal.ofReal_zero]
    have h5 := ENNReal.hasSum_toReal (f := fun k => ENNReal.ofReal (if J ≤ k + 1 then (1 / 2) ^ (k + 1) * gk R δ j k else 0))
      (by rw [hS]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne)
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hS, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
    have h6 := h5.mul_left D
    have e1 : D * ((1 / 2) ^ (J - 1) * (st (J : ℕ∞)).toReal) = 2 * qk R δ j (J - 1) * (st (J : ℕ∞)).toReal := by
      rw [hform, (trt (J - 1)).2 (by omega), ← hD, Nat.sub_add_cancel hJ]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hJ; rw [pow_succ, Nat.add_sub_cancel]; ring
    rw [e1] at h6
    refine (congrArg (HasSum · _) (funext fun k => ?_)).mpr h6
    by_cases h : J ≤ k + 1
    · rw [if_pos h, if_pos h, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (gk0 R δ j k)), hform, (trt k).2 h]; ring
    · rw [if_neg h, if_neg h]; simp
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
abbrev Mm (j : ℕ) : ℕ := StageClock.certifiedLength checkpoints j
theorem mmN (j : ℕ) (hj : 1 ≤ j) : ((mm j : ℕ) : ℝ) = checkpoints (j + 1) - checkpoints j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [mm, ck.stageDrawCount_succ le_rfl, Nat.cast_sub (ck.le_succ _)]
theorem mM1 (j : ℕ) (hj : 1 ≤ j) : ((Mm j : ℕ) : ℝ) ≤ (mm j : ℕ) := by
  rw [mmN j hj, le_sub_iff_add_le, add_comm]; exact_mod_cast ck.add_certifiedLength_le j
theorem mM2 (j : ℕ) (hj : 1 ≤ j) : ((mm j : ℕ) : ℝ) ≤ 2 * (Mm j : ℕ) := by
  have h1 := ck.le_exp_mul_add j
  have h2 := StageClock.IsSlackCheckpoints.sub_one_mul_le_certifiedLength (N := checkpoints) j
  have h3 : (2 : ℝ) ≤ (Mm j : ℕ) := by exact_mod_cast ck.two_le_certifiedLength j
  rw [mmN j hj]; linarith
theorem mM3 (j : ℕ) : (checkpoints j : ℝ) ≤ (Mm j : ℕ) := by exact_mod_cast StageClock.IsSlackCheckpoints.le_certifiedLength (N := checkpoints) j
theorem hidc (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j : ℕ) (hj : 1 ≤ j) : (hiF R δ j).drawCount = checkpoints j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact StageClock.drawCount_earlierStages_succ ck _ i
theorem nuq (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j : ℕ) (x : ℝ) :
    StageClock.lawCountingFunction (lw R δ j : Measure (rs.Derivation ())) x = {k | 1 / x ≤ qk R δ j k}.ncard := by
  rw [← Set.ncard_image_of_injective _ towe.injective]
  change Set.ncard _ = _
  congr 1
  ext τ
  constructor
  · intro h; exact ⟨towe.symm τ, by change _ ≤ ((lw R δ j : Measure (rs.Derivation ())) {towe (towe.symm τ)}).toReal; rw [towe.apply_symm_apply]; exact h, towe.apply_symm_apply τ⟩
  · rintro ⟨k, hk, rfl⟩; exact hk
theorem rdT (R : RepeatMeasure (rs.Derivation ())) (δ : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    R.reading (hiF R δ j) (lw R δ j) (mm j) * (checkpoints j + (mm j : ℕ)) = R.total ((hiF R δ j).extend (lw R δ j) (mm j)) := by
  have hm : (0 : ℝ) < (mm j : ℕ) := by exact_mod_cast mm1 j
  rw [RepeatMeasure.reading, RepeatMeasure.runReading, DrawFamily.drawCount_extend, hidc R δ j hj]
  push_cast
  rw [add_comm (checkpoints j : ℝ), div_mul_cancel₀ _ (by positivity)]
set_option maxHeartbeats 4000000 in
theorem tcS : ∃ κ > 0, ∀ᶠ j : ℕ in atTop, κ * (Mm j : ℝ) ≤ (StageClock.lawCountingFunction (lw cR 6 j : Measure (rs.Derivation ())) (Mm j) : ℝ) := by
  obtain ⟨κ, hκ, m0, hc⟩ := cA 26 (by norm_num)
  refine ⟨κ, hκ, ?_⟩
  have ht : Tendsto (fun j => ((Mm j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (StageClock.IsSlackCheckpoints.tendsto_certifiedLength ck)
  filter_upwards [ht.eventually_ge_atTop (max m0 105), eventually_ge_atTop 1] with j hj hj1
  have hM := mM1 j hj1
  have hm0 : m0 ≤ ((mm j : ℕ) : ℝ) := ((le_max_left _ _).trans hj).trans hM
  have hm1 : (105 : ℝ) ≤ ((mm j : ℕ) : ℝ) := ((le_max_right _ _).trans hj).trans hM
  have hNM := mM3 j
  obtain ⟨J, lam, hJ, e, hrd, hrd', htot⟩ := stg cR 6 (by norm_num) j
  obtain ⟨L, Gt, hG0, hGb, hb, ht, hsum⟩ := req cR 6 j J hJ lam e
  have hF := hiFp cR 6 j
  have hN0 : (0 : ℝ) ≤ checkpoints j := Nat.cast_nonneg _
  have hcast : ((mm j - 1 : ℕ) : ℝ) = (mm j : ℕ) - 1 := by rw [Nat.cast_sub (mm1 j), Nat.cast_one]
  have hgk : ∀ k, gk cR 6 j k = hit (hiF cR 6 j) (towe k) + (((mm j : ℕ) : ℝ) - 1) * qk cR 6 j k := fun k => by
    rw [gk, Ramp.grad_collisionMeasure, hcast]; rfl
  have hq0 : ∀ k, 0 ≤ qk cR 6 j k := fun k => ENNReal.toReal_nonneg
  have hT := rdT cR 6 j hj1
  obtain ⟨hs1, hs2⟩ := sq_b hF (lw cR 6 j : Measure (rs.Derivation ())) (mm j)
  rw [hidc cR 6 j hj1] at hs2
  have hS2 : Summable fun k => (hit (hiF cR 6 j) (towe k) + ((mm j : ℕ) : ℝ) * qk cR 6 j k) ^ 2 := (towe.summable_iff).2 hs1
  have hS : ∑' k, (hit (hiF cR 6 j) (towe k) + ((mm j : ℕ) : ℝ) * qk cR 6 j k) ^ 2 ≤ 26 * ((mm j : ℕ) : ℝ) := by
    refine (towe.tsum_eq fun τ => (hit (hiF cR 6 j) τ + (mm j : ℕ) * ((lw cR 6 j : Measure (rs.Derivation ())) {τ}).toReal) ^ 2).trans_le (hs2.trans ?_)
    have : cR.total ((hiF cR 6 j).extend (lw cR 6 j) (mm j)) ≤ 6 * (checkpoints j + (mm j : ℕ)) := by
      rw [← hT]; gcongr
    have e : (Ramp.collisionMeasure : RepeatMeasure (rs.Derivation ())) = cR := rfl
    rw [e]; linarith
  have hlam : 0 < lam := by
    rw [pos_iff_ne_zero]
    rintro rfl
    have e2 : qk cR 6 j 0 = 1 / 2 := by
      rw [qk, e, Ramp.truncatedProjection_zero _ _ _ _ hF (mm1 j), rP_t]; norm_num
    have h := (hS2.le_tsum 0 fun _ _ => sq_nonneg _).trans hS
    rw [e2] at h
    have h0 := hit0 (hiF cR 6 j) (towe 0)
    nlinarith
  rw [nuq]
  refine le_trans (mul_le_mul_of_nonneg_left hM hκ.le) (hc _ (Mm j) (qk cR 6 j) (fun k => hit (hiF cR 6 j) (towe k)) J L lam Gt hm0 ?_ hM (mM2 j hj1) hq0 (fun k => hit0 _ _) ?_ ?_ ?_ hJ
    lam.2 hG0 hS2 hS (fun k hk => ?_) ht ?_ ?_ ?_)
  · linarith [(le_max_right m0 105).trans hj]
  · exact (towe.hasSum_iff).2 (hsQ (lw cR 6 j : Measure (rs.Derivation ())))
  · exact (towe.summable_iff).2 (hitS _ hF).summable
  · rw [towe.tsum_eq (hit (hiF cR 6 j)), (hitS _ hF).tsum_eq, hidc cR 6 j hj1]; linarith
  · have h := hb k hk; rwa [hgk k] at h
  · simp_rw [← hgk]; exact hsum.tsum_eq.le
  · refine hGb.trans ?_
    rw [Ramp.bound_collisionMeasure, hidc cR 6 j hj1, hcast]; linarith
  · have h1 := RepeatMeasure.total_extend cR hF (lw cR 6 j : Measure (rs.Derivation ())) (mm j)
    rw [← hT, hrd' hlam] at h1
    rw [hidc cR 6 j hj1] at htot
    have h2 := st_le hF (lw cR 6 j : Measure (rs.Derivation ())) (mm j)
    rw [← towe.tsum_eq, hcast] at h2
    refine le_trans ?_ h2
    have hmp : (0 : ℝ) < (mm j : ℕ) := by linarith
    refine le_of_mul_le_mul_left ?_ hmp
    have e : (Ramp.collisionMeasure : RepeatMeasure (rs.Derivation ())) = cR := rfl
    rw [e]; linarith
theorem exl {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] (law : ℕ → ProbabilityMeasure T)
    (h : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, 1 - ε ≤ StageClock.lawStageExponent checkpoints law j) :
    Tendsto (StageClock.lawStageExponent checkpoints law) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => .of_forall fun j => (StageClock.lawStageExponent_le_one ck law j).trans_lt ha⟩
  filter_upwards [h ((1 - a) / 2) (by linarith)] with j hj
  linarith
theorem tc : Tendsto (StageClock.lawStageExponent checkpoints (lw cR 6)) atTop (𝓝 1) := by
  obtain ⟨κ, hκ, h⟩ := tcS
  refine exl _ fun ε hε => ?_
  have ht : Tendsto (fun j => Real.log ((Mm j : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (StageClock.IsSlackCheckpoints.tendsto_certifiedLength ck))
  filter_upwards [h, ht.eventually_ge_atTop (max 1 (-Real.log κ / ε))] with j hj hl
  have h2 : (2 : ℝ) ≤ (Mm j : ℕ) := by exact_mod_cast ck.two_le_certifiedLength j
  have hlp : 0 < Real.log ((Mm j : ℕ) : ℝ) := Real.log_pos (by linarith)
  have h3 := Real.log_le_log (by positivity) hj
  rw [Real.log_mul hκ.ne' (by positivity)] at h3
  change _ ≤ Real.log _ / Real.log _
  rw [le_div_iff₀ hlp]
  have h4 := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hl)
  linarith
end
noncomputable section
open Finset Filter Topology
def rq (b : Bool) : ℝ := if b then 2 / 3 else 1 / 3
theorem rq0 (b) : 0 < rq b := by cases b <;> norm_num [rq]
theorem rq1 (b) : rq b ≤ 2 / 3 := by cases b <;> norm_num [rq]
theorem rq3 (b) : 1 / 3 ≤ rq b := by cases b <;> norm_num [rq]
def rv {k : ℕ} (v : Fin k → Bool) : ℝ := ∏ i, rq (v i)
theorem rv0 {k} (v : Fin k → Bool) : 0 < rv v := prod_pos fun _ _ => rq0 _
theorem sumpi (g : Bool → ℝ) (k : ℕ) : ∑ v : Fin k → Bool, ∏ i, g (v i) = (g true + g false) ^ k := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset Bool)) (fun _ b => g b)
  rw [Fintype.piFinset_univ] at h
  rw [← h]; simp
theorem rvS (k : ℕ) : ∑ v : Fin k → Bool, rv v = 1 := by
  rw [show (∑ v : Fin k → Bool, rv v) = _ from sumpi rq k]; norm_num [rq]
theorem rv1 {k} (v : Fin k → Bool) : rv v ≤ 1 := by
  rw [← rvS k]; exact single_le_sum (f := rv) (fun _ _ => (rv0 _).le) (mem_univ v)
theorem rv3 {k} (v : Fin k → Bool) : (1 / 3) ^ k ≤ rv v := by
  have := Finset.prod_le_prod (s := univ) (f := fun _ : Fin k => (1/3 : ℝ)) (g := fun i => rq (v i)) (fun _ _ => by norm_num) fun i _ => rq3 (v i)
  simpa [rv] using this
def hh : ℝ := Real.log 3 - 2 / 3 * Real.log 2
def FF (a t : ℝ) : ℝ := 2 / 3 * Real.exp (t * (a + Real.log (2 / 3))) + 1 / 3 * Real.exp (t * (a + Real.log (1 / 3)))
theorem FFp (a t : ℝ) : 0 < FF a t := by unfold FF; positivity
theorem FFd (a : ℝ) : HasDerivAt (FF a) (a - hh) 0 := by
  have h : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c * Real.exp (t * d)) (c * (Real.exp (0 * d) * (1 * d))) 0 := fun c d =>
    (((hasDerivAt_id (0 : ℝ)).mul_const d).exp).const_mul c
  have h2 := (h (2/3) (a + Real.log (2 / 3))).add (h (1/3) (a + Real.log (1 / 3)))
  have h3 : HasDerivAt (FF a) _ 0 := h2
  refine h3.congr_deriv ?_
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one, hh]
  simp; ring
theorem FF0 (a : ℝ) : FF a 0 = 1 := by norm_num [FF]
theorem dneg {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (hd : d < 0) : ∃ t > 0, f t < f 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (gt_mem_nhds hd)
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), slope f 0 t < 0 := h1.filter_mono (nhdsWithin_mono (0:ℝ) fun x (hx : (0:ℝ) < x) => hx.ne')
  obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  refine ⟨t, ht0', ?_⟩
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht0', zero_mul] at ht
  linarith
theorem FFrv {k} (a t : ℝ) (v : Fin k → Bool) : ∏ i, (rq (v i) * Real.exp (t * (a + Real.log (rq (v i))))) = rv v * Real.exp (t * (k * a + Real.log (rv v))) := by
  rw [prod_mul_distrib, ← Real.exp_sum, rv, Real.log_prod fun i _ => (rq0 _).ne']
  congr 2
  rw [← mul_sum, sum_add_distrib]; simp
theorem FFs (a t : ℝ) (k : ℕ) : ∑ v : Fin k → Bool, rv v * Real.exp (t * (k * a + Real.log (rv v))) = FF a t ^ k := by
  rw [← sum_congr rfl fun v _ => FFrv a t v, sumpi (fun b => rq b * Real.exp (t * (a + Real.log (rq b)))) k]
  simp [rq, FF]
theorem tyA (a : ℝ) (ha : a < hh) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ k : ℕ, ∑ v : Fin k → Bool, (if Real.exp (-(k * a)) ≤ rv v then rv v else 0) ≤ θ ^ k := by
  obtain ⟨t, ht, h⟩ := dneg (FFd a) (by linarith)
  refine ⟨FF a t, FFp a t, h.trans_eq (FF0 a), fun k => ?_⟩
  rw [← FFs]
  refine sum_le_sum fun v _ => ?_
  split_ifs with h
  · refine le_mul_of_one_le_right (rv0 v).le (Real.one_le_exp (mul_nonneg ht.le ?_))
    have := (Real.le_log_iff_exp_le (rv0 v)).2 h; linarith
  · exact mul_nonneg (rv0 v).le (Real.exp_pos _).le
theorem tyB (a : ℝ) (ha : hh < a) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ k : ℕ, ∑ v : Fin k → Bool, (if rv v ≤ Real.exp (-(k * a)) then rv v else 0) ≤ θ ^ k := by
  have hd : HasDerivAt (fun t => FF a (-t)) (-(a - hh)) 0 := by
    have h1 : HasDerivAt (FF a) (a - hh) (-0) := by rw [neg_zero]; exact FFd a
    exact (h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
  obtain ⟨t, ht, h⟩ := dneg hd (by linarith)
  refine ⟨FF a (-t), FFp _ _, by simpa [FF0] using h, fun k => ?_⟩
  rw [← FFs]
  refine sum_le_sum fun v _ => ?_
  split_ifs with h
  · refine le_mul_of_one_le_right (rv0 v).le (Real.one_le_exp ?_)
    have := (Real.log_le_iff_le_exp (rv0 v)).2 h; nlinarith
  · exact mul_nonneg (rv0 v).le (Real.exp_pos _).le
theorem hhb : 0.63 < hh ∧ hh < 0.64 := by
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3/2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have a1 : Real.log (3/2) < 0.4056 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 0.4056) (by norm_num) 6
    refine lt_of_lt_of_le ?_ this
    norm_num [sum_range_succ, Nat.factorial]
  have a2 : 0.4053 < Real.log (3/2) := by
    have h9 : Real.log 9 = 2 * Real.log 3 := by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h : Real.log (8/9) < 8/9 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    have h8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, h8] at h
    have h' : 0.4 < Real.log (3/2) := by rw [e] at h; linarith
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_bound' (x := 0.4053) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    refine this.trans_lt ?_
    norm_num [sum_range_succ, Nat.factorial]
  unfold hh; constructor <;> linarith
theorem l23 : Real.log (2/3) = - Real.log (3/2) ∧ Real.log (3/2) < 0.41 := by
  constructor
  · rw [← Real.log_inv]; norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 0.41) (by norm_num) 6
    refine lt_of_lt_of_le ?_ this
    norm_num [sum_range_succ, Nat.factorial]
end
noncomputable section
open Finset Filter Topology
def bev (N : ℝ) (n : ℕ) : ℝ := ∑ v : Fin n → Bool, rv v * min 1 (N * rv v)
def exq (m : ℕ) (q : ℝ) : ℝ := q / 2 * (1 - (1 - q / 2) ^ (m - 1))
theorem exq0 {m : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ exq m q :=
  mul_nonneg (by linarith) (by have := pow_le_one₀ (n := m - 1) (by linarith : 0 ≤ 1 - q / 2) (by linarith); linarith)
theorem exq4 {m : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (h : 1 ≤ ((m - 1 : ℕ) : ℝ) * (q / 2)) : q / 4 ≤ exq m q := by
  have h2 : (1 - q / 2) ^ (m - 1) ≤ 1 / 2 := by
    have h3 : 1 - q / 2 ≤ Real.exp (-(q / 2)) := by linarith [Real.add_one_le_exp (-(q / 2))]
    calc (1 - q / 2) ^ (m - 1) ≤ Real.exp (-(q / 2)) ^ (m - 1) := pow_le_pow_left₀ (by linarith) h3 _
      _ = Real.exp (-(((m - 1 : ℕ) : ℝ) * (q / 2))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_two])
  unfold exq; nlinarith
theorem evp (C b : ℝ) (hb : 0 < b) : ∀ᶠ l : ℝ in atTop, C * l ^ 2 * Real.exp (-(b * l)) ≤ 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hb)
  have h2 := h.const_mul (C / b ^ 2)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (ge_mem_nhds one_pos)] with l hl
  refine le_trans (le_of_eq ?_) hl
  simp only [Function.comp, id]; field_simp
theorem geo4 (X : ℕ) : HasSum (fun k : ℕ => (1 / 4 : ℝ) * (3 / 4) ^ (k + X)) ((3 / 4) ^ X) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left ((1/4 : ℝ) * (3 / 4) ^ X)
  have e : (1/4 : ℝ) * (3 / 4) ^ X * (1 - 3/4)⁻¹ = (3 / 4) ^ X := by norm_num; ring
  rw [e] at h
  exact (congrArg (HasSum · _) (funext fun k => by rw [pow_add]; ring)).mpr h
/-- the count of typical words after a run of heavy letters -/
theorem cnt (η a1 a2 θ3 θ4 : ℝ) (h3 : 0 < θ3) (h4 : 0 < θ4)
    (hA : ∀ k : ℕ, ∑ v : Fin k → Bool, (if Real.exp (-(k * a1)) ≤ rv v then rv v else 0) ≤ θ3 ^ k)
    (hB : ∀ k : ℕ, ∑ v : Fin k → Bool, (if rv v ≤ Real.exp (-(k * a2)) then rv v else 0) ≤ θ4 ^ k)
    (t u : ℕ) (hu3 : θ3 ^ u ≤ 1 / 4) (hu4 : θ4 ^ u ≤ 1 / 4) (x : ℝ) (c : ℕ → ℝ) (hc : 0 ≤ c (t + u))
    (hx : x ≤ c (t + u) * ((2 / 3) ^ t * Real.exp (-(u * a2))))
    (hfin : {p : Σ k, Fin k → Bool | x ≤ c p.1 * rv p.2}.Finite) :
    1 / 2 * Real.exp (u * a1) ≤ ({p : Σ k, Fin k → Bool | x ≤ c p.1 * rv p.2}.ncard : ℝ) := by
  classical
  set V : Finset (Fin u → Bool) := univ.filter fun v => rv v < Real.exp (-(u * a1)) ∧ Real.exp (-(u * a2)) < rv v with hV
  have h1 : 1 ≤ ∑ v ∈ V, rv v + (θ3 ^ u + θ4 ^ u) := by
    rw [← rvS u]
    refine le_trans ?_ (add_le_add_right (add_le_add (hA u) (hB u)) _)
    rw [hV, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h0 := (rv0 v).le
    by_cases e1 : Real.exp (-(u * a1)) ≤ rv v
    · rw [if_pos e1]; have : 0 ≤ (if rv v ≤ Real.exp (-(u * a2)) then rv v else 0) := by split_ifs <;> linarith
      have : 0 ≤ (if rv v < Real.exp (-(u * a1)) ∧ Real.exp (-(u * a2)) < rv v then rv v else 0) := by split_ifs <;> linarith
      linarith
    · by_cases e2 : rv v ≤ Real.exp (-(u * a2))
      · rw [if_pos e2, if_neg e1]
        have : 0 ≤ (if rv v < Real.exp (-(u * a1)) ∧ Real.exp (-(u * a2)) < rv v then rv v else 0) := by split_ifs <;> linarith
        linarith
      · rw [if_pos ⟨not_le.1 e1, not_le.1 e2⟩, if_neg e1, if_neg e2]; linarith
  have h2 : ∑ v ∈ V, rv v ≤ V.card * Real.exp (-(u * a1)) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v hv => (mem_filter.1 hv).2.1.le
  have h5 : 1 / 2 * Real.exp (u * a1) ≤ V.card := by
    have : 1 / 2 ≤ V.card * Real.exp (-(u * a1)) := by linarith
    calc 1 / 2 * Real.exp (u * a1) ≤ V.card * Real.exp (-(u * a1)) * Real.exp (u * a1) := by gcongr
      _ = V.card := by rw [mul_assoc, ← Real.exp_add]; simp
  refine h5.trans ?_
  let f : (Fin u → Bool) → Σ k, Fin k → Bool := fun v => ⟨t + u, Fin.append (fun _ => true) v⟩
  have hf : Function.Injective f := fun v w h => by
    have h' := eq_of_heq (Sigma.mk.inj h).2
    funext i
    have := congrFun h' (Fin.natAdd t i)
    simpa using this
  have hsub : (V.image f : Set (Σ k, Fin k → Bool)) ⊆ {p : Σ k, Fin k → Bool | x ≤ c p.1 * rv p.2} := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hc)
    have : rv (Fin.append (fun _ : Fin t => true) v) = (2 / 3) ^ t * rv v := by
      unfold rv; rw [Fin.prod_univ_add]
      refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => congrArg rq (Fin.append_right _ _ i))
      rw [prod_congr rfl fun i _ => congrArg rq (Fin.append_left _ _ i)]
      simp [rq, div_pow]
    change _ ≤ rv (Fin.append (fun _ : Fin t => true) v)
    rw [this]
    exact mul_le_mul_of_nonneg_left (mem_filter.1 hv).2.2.le (by positivity)
  have h6 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, card_image_of_injective _ hf] at h6
  exact_mod_cast h6
theorem bevle (a θ : ℝ) (hA : ∀ k : ℕ, ∑ v : Fin k → Bool, (if Real.exp (-(k * a)) ≤ rv v then rv v else 0) ≤ θ ^ k) (N : ℝ) (hN : 0 ≤ N) (n : ℕ) :
    bev N n ≤ θ ^ n + N * Real.exp (-(n * a)) := by
  have h : ∀ v : Fin n → Bool, rv v * min 1 (N * rv v) ≤ (if Real.exp (-(n * a)) ≤ rv v then rv v else 0) + rv v * (N * Real.exp (-(n * a))) := fun v => by
    have h0 := (rv0 v).le
    have hp : 0 ≤ rv v * (N * Real.exp (-(n * a))) := by positivity
    split_ifs with e
    · have := mul_le_mul_of_nonneg_left (min_le_left 1 (N * rv v)) h0; linarith
    · push Not at e
      have := mul_le_mul_of_nonneg_left ((min_le_right 1 (N * rv v)).trans (mul_le_mul_of_nonneg_left e.le hN)) h0; linarith
  refine (sum_le_sum fun v _ => h v).trans ?_
  rw [sum_add_distrib, ← sum_mul, rvS, one_mul]
  exact add_le_add (hA n) le_rfl
end
noncomputable section
open Finset Filter Topology
theorem powlt (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (b : ℝ) (hb : 0 < b) : ∃ K : ℕ, ∀ n, K ≤ n → θ ^ n ≤ b := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hb h1
  exact ⟨K, fun n hn => (pow_le_pow_of_le_one h0.le h1.le hn).trans hK.le⟩
set_option maxHeartbeats 1000000 in
theorem stepI (e0 θ2 l U : ℝ) (K2 nl nh m : ℕ) (c : ℕ → ℝ) (he0p : 0 < e0) (he01 : e0 < 1 / 80) (hh0 : 0 < hh)
    (hB2 : ∀ k : ℕ, ∑ v : Fin k → Bool, (if rv v ≤ Real.exp (-(k * (hh * (1 + e0 / 2)))) then rv v else 0) ≤ θ2 ^ k)
    (hK2 : ∀ n, K2 ≤ n → θ2 ^ n ≤ 1 / 2) (hmp : (0 : ℝ) < m) (hel : Real.exp l = m) (hm2 : (100 : ℝ) ≤ m) (hm1 : ((m - 1 : ℕ) : ℝ) = m - 1)
    (p1 : 100 ≤ l) (p6 : 4 * l ^ 2 * Real.exp (-(e0 / 2 * l)) ≤ 1) (p7 : 4 * 3 ^ K2 * l ^ 2 * Real.exp (-(1 * l)) ≤ 1)
    (hUl : hh * U = l) (hnl1 : (nl : ℝ) ≤ (1 - e0) * U) (hnn : nl + 1 ≤ nh) (hnh3 : (nh : ℝ) ≤ 2 * l)
    (hc : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (hst : ∀ S : Finset ℕ, ∑ k ∈ S, ∑ v : Fin k → Bool, exq m (c k * rv v) ≤ 1 / 32) : ∑ k ∈ range (nl + 1), c k ≤ 1 / 2 := by
  classical
  set S := (range (nl + 1)).filter fun k => 1 / l ^ 2 ≤ c k with hS
  have h1 : ∑ k ∈ S, c k ≤ 1 / 4 := by
    have h2 : ∀ k ∈ S, c k / 8 ≤ ∑ v : Fin k → Bool, exq m (c k * rv v) := fun k hk => by
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      have hk3 : (k : ℝ) ≤ nl := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk1)
      have hgood : ∀ v : Fin k → Bool, 4 / m * l ^ 2 ≤ rv v → c k * rv v / 4 ≤ exq m (c k * rv v) := fun v hv => by
        refine exq4 (mul_nonneg (hc k) (rv0 v).le) (mul_le_one₀ (hc1 k) (rv0 v).le (rv1 v)) ?_
        have h3 : 4 / m ≤ c k * rv v := by
          calc 4 / m = 1 / l ^ 2 * (4 / m * l ^ 2) := by field_simp
            _ ≤ _ := mul_le_mul hk2 hv (by positivity) (hc k)
        have h4 : (m : ℝ) / 2 * (4 / m / 2) = 1 := by field_simp; norm_num
        rw [← h4, hm1]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have hex : ∀ v : Fin k → Bool, 0 ≤ exq m (c k * rv v) := fun v => exq0 (mul_nonneg (hc k) (rv0 v).le) (mul_le_one₀ (hc1 k) (rv0 v).le (rv1 v))
      by_cases hkK : K2 ≤ k
      · have h5 : ∀ v : Fin k → Bool, c k / 4 * (rv v - (if rv v ≤ Real.exp (-(k * (hh * (1 + e0 / 2)))) then rv v else 0)) ≤ exq m (c k * rv v) := fun v => by
          split_ifs with e
          · rw [sub_self, mul_zero]; exact hex v
          · push Not at e
            rw [sub_zero]
            refine le_trans (le_of_eq (by ring)) (hgood v (le_trans ?_ e.le))
            have h6 : (k : ℝ) * (hh * (1 + e0 / 2)) ≤ l - e0 / 2 * l := by
              calc (k : ℝ) * (hh * (1 + e0 / 2)) ≤ (1 - e0) * U * (hh * (1 + e0 / 2)) := by
                    have := hk3.trans hnl1; gcongr
                _ = (1 - e0) * (1 + e0 / 2) * l := by rw [← hUl]; ring
                _ ≤ _ := by nlinarith [mul_pos (mul_pos he0p he0p) (show 0 < l by linarith)]
            have h7 : Real.exp (-(l - e0 / 2 * l)) ≤ Real.exp (-(k * (hh * (1 + e0 / 2)))) := Real.exp_le_exp.2 (by linarith)
            refine le_trans ?_ h7
            have h8 : Real.exp (-(l - e0 / 2 * l)) = 1 / m * (1 / Real.exp (-(e0 / 2 * l))) := by
              rw [one_div, one_div, ← Real.exp_neg, ← hel, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
            rw [h8]
            have h9 : 4 * l ^ 2 ≤ 1 / Real.exp (-(e0 / 2 * l)) := by rw [le_div_iff₀ (Real.exp_pos _)]; exact p6
            calc 4 / m * l ^ 2 = 1 / m * (4 * l ^ 2) := by ring
              _ ≤ _ := by gcongr
        refine le_trans ?_ (sum_le_sum fun v _ => h5 v)
        rw [← mul_sum, sum_sub_distrib, rvS]
        have := (hB2 k).trans (hK2 k hkK)
        nlinarith [hc k]
      · have h5 : ∀ v : Fin k → Bool, c k / 4 * rv v ≤ exq m (c k * rv v) := fun v => by
          refine le_trans (le_of_eq (by ring)) (hgood v (le_trans ?_ (rv3 v)))
          have h6 : ((1 : ℝ) / 3) ^ K2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          refine le_trans ?_ h6
          rw [one_mul, Real.exp_neg, hel, ← div_eq_mul_inv, div_le_one hmp] at p7
          rw [one_div, inv_pow, div_mul_eq_mul_div, div_le_iff₀ hmp, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          linarith
        refine le_trans ?_ (sum_le_sum fun v _ => h5 v)
        rw [← mul_sum, rvS]; linarith [hc k]
    have h3 := (sum_le_sum h2).trans (hst S)
    rw [← sum_div] at h3
    linarith
  have h2 : ∑ k ∈ (range (nl + 1)).filter (fun k => ¬ 1 / l ^ 2 ≤ c k), c k ≤ 1 / 4 := by
    have h3 := sum_le_card_nsmul ((range (nl + 1)).filter (fun k => ¬ 1 / l ^ 2 ≤ c k)) c (1 / l ^ 2) fun k hk => (not_le.1 (mem_filter.1 hk).2).le
    have h4 : ((((range (nl + 1)).filter (fun k => ¬ 1 / l ^ 2 ≤ c k)).card : ℕ) : ℝ) ≤ nl + 1 := by
      have := card_filter_le (range (nl + 1)) (fun k => ¬ 1 / l ^ 2 ≤ c k)
      rw [card_range] at this; exact_mod_cast this
    rw [nsmul_eq_mul] at h3
    refine h3.trans ?_
    have h5 : (nl : ℝ) + 1 ≤ 2 * l := le_trans (by exact_mod_cast hnn) hnh3
    calc _ ≤ 2 * l * (1 / l ^ 2) := by gcongr; exact h4.trans h5
      _ = 2 / l := by field_simp
      _ ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [← sum_filter_add_sum_filter_not (range (nl + 1)) (fun k => 1 / l ^ 2 ≤ c k)]
  linarith
set_option maxHeartbeats 1000000 in
theorem stepII (η e0 b0 θ1 l U : ℝ) (K1 nl nh m J : ℕ) (c s : ℕ → ℝ) (L lam sT : ℝ) (hηp : 0 < η) (he0p : 0 < e0) (he01 : e0 < 1 / 80) (hh0 : 0 < hh)
    (hb0 : b0 = min (1 / 256) (η / 8000)) (hb0p : 0 < b0)
    (hA1 : ∀ k : ℕ, ∑ v : Fin k → Bool, (if Real.exp (-(k * (hh * (1 - e0 / 2)))) ≤ rv v then rv v else 0) ≤ θ1 ^ k)
    (hK1 : ∀ n, K1 ≤ n → θ1 ^ n ≤ b0 / 2) (hmp : (0 : ℝ) < m) (hel : Real.exp l = m)
    (p1 : 100 ≤ l) (hηl : 80 ≤ η * l) (p4 : (K1 : ℝ) ≤ l) (p8 : 4 / b0 * l ^ 2 * Real.exp (-(e0 / 4 * l)) ≤ 1)
    (p9 : 20 * l ^ 2 * Real.exp (-(η / 10 * l)) ≤ 1) (hUl : hh * U = l) (hU1 : 1.56 * l ≤ U) (hnh1 : (1 + e0) * U ≤ nh) (hnn : nl + 1 ≤ nh) (hnh3 : (nh : ℝ) ≤ 2 * l)
    (hc : ∀ k, 0 ≤ c k) (hcs : HasSum c 1) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ bev (2 * m) k) (hlam : 0 ≤ lam) (hsT : 0 ≤ sT)
    (hlt : ∀ k < J, c k = 1 / 4 * (3 / 4) ^ k * Real.exp (L - lam * s k))
    (hge : ∀ k, J ≤ k → c k = 1 / 4 * (3 / 4) ^ k * Real.exp (L - lam * sT))
    (hl : ∀ n < J, bev (2 * m) n ≤ 1 / 256 → lam ≤ 171 * (n + 2) + 1) (hI : ∑ k ∈ range (nl + 1), c k ≤ 1 / 2) :
    ∃ n, nl + 1 ≤ n ∧ n ≤ nh ∧ Real.exp (-(η / 10 * l)) ≤ c n := by
  classical
  -- Step II: a heavy size in the window
  set ρ : ℝ := Real.exp (-(η / 10 * l)) with hρ
  have hρp : 0 < ρ := Real.exp_pos _
  have hρ2 : 20 * l ^ 2 * ρ ≤ 1 := p9
  have htailsum : ∀ X : ℕ, ∑ k ∈ range X, c k + ∑' k, c (k + X) = 1 := fun X => by
    rw [hcs.summable.sum_add_tsum_nat_add X, hcs.tsum_eq]
  have hbev : bev (2 * m) nh ≤ b0 := by
    refine (bevle _ θ1 hA1 (2 * m) (by positivity) nh).trans ?_
    have h1 : θ1 ^ nh ≤ b0 / 2 := hK1 nh (by
      have : (K1 : ℝ) ≤ nh := by nlinarith
      exact_mod_cast this)
    have h2 : 2 * m * Real.exp (-(nh * (hh * (1 - e0 / 2)))) ≤ b0 / 2 := by
      have h3 : l + e0 / 4 * l ≤ nh * (hh * (1 - e0 / 2)) := by
        calc l + e0 / 4 * l ≤ (1 + e0) * (1 - e0 / 2) * l := by nlinarith [mul_pos he0p (show 0 < l by linarith)]
          _ = (1 + e0) * U * (hh * (1 - e0 / 2)) := by rw [← hUl]; ring
          _ ≤ _ := by have : 0 ≤ hh * (1 - e0 / 2) := by nlinarith
                      gcongr
      have h4 : Real.exp (-(nh * (hh * (1 - e0 / 2)))) ≤ 1 / m * Real.exp (-(e0 / 4 * l)) := by
        rw [one_div, ← hel, ← Real.exp_neg, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h5 : 4 / b0 * Real.exp (-(e0 / 4 * l)) ≤ 1 := by
        refine le_trans ?_ p8
        have : 4 / b0 * 1 ≤ 4 / b0 * l ^ 2 := by gcongr; nlinarith
        have h6 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(e0 / 4 * l))).le
        linarith
      calc _ ≤ 2 * m * (1 / m * Real.exp (-(e0 / 4 * l))) := by gcongr
        _ = b0 / 2 * (4 / b0 * Real.exp (-(e0 / 4 * l))) := by field_simp; norm_num
        _ ≤ b0 / 2 * 1 := by gcongr
        _ = b0 / 2 := mul_one _
    linarith
  have hpig : ∀ K : ℕ, K ≤ nh + 1 → nl + 1 ≤ K → 1 / 4 ≤ ∑ k ∈ Ico (nl + 1) K, c k → ∃ n, nl + 1 ≤ n ∧ n ≤ nh ∧ ρ ≤ c n := fun K hK hK' h => by
    by_contra hcon
    push Not at hcon
    have h1 := sum_le_card_nsmul (Ico (nl + 1) K) c ρ fun k hk => by
      obtain ⟨a, b⟩ := mem_Ico.1 hk
      exact (hcon k a (by omega)).le
    rw [nsmul_eq_mul, Nat.card_Ico] at h1
    have h2 : ((K - (nl + 1) : ℕ) : ℝ) ≤ 2 * l := le_trans (by exact_mod_cast (by omega : K - (nl + 1) ≤ nh)) hnh3
    have h3 : ((K - (nl + 1) : ℕ) : ℝ) * ρ ≤ 2 * l * ρ := by gcongr
    nlinarith
  have hsplit : ∀ K : ℕ, nl + 1 ≤ K → 1 / 4 ≤ ∑ k ∈ Ico (nl + 1) K, c k ∨ 1 / 4 ≤ ∑' k, c (k + K) := fun K hK => by
    have h1 := htailsum K
    rw [← sum_range_add_sum_Ico c hK] at h1
    by_contra hcon
    push Not at hcon
    linarith
  have hρ16 : ρ ≤ 1 / 16 := by nlinarith
  · by_cases hJ : J ≤ nh
    · rcases hsplit (max J (nl + 1)) (le_max_right _ _) with h | h
      · exact hpig _ (by omega) (le_max_right _ _) h
      · refine ⟨max J (nl + 1), le_max_right _ _, max_le hJ hnn, ?_⟩
        set K := max J (nl + 1) with hK
        have hK1 : J ≤ K := le_max_left _ _
        have h2 : ∑' k, c (k + K) = (3 / 4) ^ K * Real.exp (L - lam * sT) := by
          rw [tsum_congr fun k => hge (k + K) (by omega), tsum_mul_right, (geo4 K).tsum_eq]
        have h3 := hge K hK1
        have h4 : c K = 1 / 4 * ∑' k, c (k + K) := by rw [h2, h3]; ring
        linarith
    · push Not at hJ
      rcases hsplit (nh + 1) (by omega) with h | h
      · exact hpig _ le_rfl (by omega) h
      · refine ⟨nh, hnn, le_rfl, ?_⟩
        have hcL : ∀ k, c k ≤ 1 / 4 * (3 / 4) ^ k * Real.exp L := fun k => by
          rcases lt_or_ge k J with h | h
          · rw [hlt k h]; gcongr; linarith [mul_nonneg hlam (hs k).1]
          · rw [hge k h]; gcongr; linarith [mul_nonneg hlam hsT]
        have h2 : ∑' k, c (k + (nh + 1)) ≤ (3 / 4) ^ (nh + 1) * Real.exp L := by
          rw [← (geo4 (nh + 1)).tsum_eq, ← tsum_mul_right]
          exact ((summable_nat_add_iff (nh + 1)).2 hcs.summable).tsum_le_tsum (fun k => hcL _) ((geo4 (nh + 1)).summable.mul_right _)
        have h3 : 1 / 16 * Real.exp (-(lam * s nh)) ≤ c nh := by
          rw [hlt nh hJ, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have := h.trans h2
          rw [pow_succ] at this
          nlinarith [show 0 < (3/4 : ℝ) ^ nh * Real.exp L by positivity]
        refine le_trans ?_ h3
        have h4 : lam ≤ 400 * l := (hl nh hJ (hbev.trans (by rw [hb0]; exact min_le_left _ _))).trans (by linarith)
        have h5 : lam * s nh ≤ 400 * l * (η / 8000) :=
          mul_le_mul h4 (((hs nh).2.trans hbev).trans (by rw [hb0]; exact min_le_right _ _)) (hs nh).1 (by linarith)
        have h6 : (1 : ℝ) / 16 = Real.exp (-(4 * Real.log 2)) := by
          rw [Real.exp_neg, show (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]; norm_num
        rw [h6, ← Real.exp_add, hρ]
        exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])
set_option maxHeartbeats 1000000 in
theorem stepIII (ε η e0 ep θ3 θ4 l U M : ℝ) (K3 K4 m n : ℕ) (c : ℕ → ℝ) (hη : η = ε / 4) (he0 : e0 = η / 20) (hep : ep = η / 50) (hηp : 0 < η) (hη1 : η < 1 / 4)
    (hε1 : ε < 1) (he0p : 0 < e0) (he01 : e0 < 1 / 80) (hepp : 0 < ep) (hh1 : 0.63 < hh) (hh2 : hh < 0.64) (t30 : 0 < θ3) (t40 : 0 < θ4)
    (hA3 : ∀ k : ℕ, ∑ v : Fin k → Bool, (if Real.exp (-(k * (hh - ep))) ≤ rv v then rv v else 0) ≤ θ3 ^ k)
    (hB4 : ∀ k : ℕ, ∑ v : Fin k → Bool, (if rv v ≤ Real.exp (-(k * (hh + ep))) then rv v else 0) ≤ θ4 ^ k)
    (hK3 : ∀ n, K3 ≤ n → θ3 ^ n ≤ 1 / 4) (hK4 : ∀ n, K4 ≤ n → θ4 ^ n ≤ 1 / 4)
    (hmp : (0 : ℝ) < m) (hldef : l = Real.log m) (hM : 0 < M) (hMm : M ≤ m) (hmM : m ≤ 2 * M)
    (p1 : 100 ≤ l) (hηl : 80 ≤ η * l) (p5 : 2 * (K3 : ℝ) + 2 * K4 + 2 ≤ l) (hUl : hh * U = l) (hU1 : 1.56 * l ≤ U)
    (hc : ∀ k, 0 ≤ c k) (hn1' : (1 - e0) * U < n) (hn2' : (n : ℝ) < (1 + e0) * U + 1) (hn2l : (n : ℝ) ≤ 2 * l) (hn3 : Real.exp (-(η / 10 * l)) ≤ c n)
    (hfin : {p : Σ k, Fin k → Bool | 1 / M ≤ c p.1 * rv p.2}.Finite) :
    (1 - ε) * Real.log M ≤ Real.log ({p : Σ k, Fin k → Bool | 1 / M ≤ c p.1 * rv p.2}.ncard : ℝ) := by
  have hh0 : 0 < hh := by linarith
  have hnl' : l ≤ n := by nlinarith
  set t : ℕ := ⌈η * n⌉₊ with ht
  have ht1 : η * n ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < η * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have htn : t ≤ n := by
    have : (t : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le htn
  have hu' : (n : ℝ) = t + u := by exact_mod_cast hu
  have hu2 : l / 2 ≤ u := by nlinarith
  have hu3 : K3 ≤ u ∧ K4 ≤ u := by
    have : (K3 : ℝ) ≤ u := by have : (0:ℝ) ≤ K4 := Nat.cast_nonneg _
                              linarith
    have : (K4 : ℝ) ≤ u := by have : (0:ℝ) ≤ K3 := Nat.cast_nonneg _
                              linarith
    constructor <;> assumption_mod_cast
  have hlM : l - Real.log 2 ≤ Real.log M := by
    have := Real.log_le_log hmp hmM
    rw [← hldef, Real.log_mul (by norm_num) hM.ne'] at this; linarith
  have hlM2 : Real.log M ≤ l := hldef ▸ Real.log_le_log hM hMm
  have hnU : (n : ℝ) * hh ≤ (1 + e0) * l + 0.64 := by
    calc (n : ℝ) * hh ≤ ((1 + e0) * U + 1) * hh := by gcongr
      _ = (1 + e0) * l + hh := by rw [← hUl]; ring
      _ ≤ _ := by linarith
  have hnU2 : (1 - e0) * l ≤ (n : ℝ) * hh := by
    calc (1 - e0) * l = (1 - e0) * U * hh := by rw [← hUl]; ring
      _ ≤ _ := by gcongr
  have l2 := Real.log_two_lt_d9
  have hηln : η * l ≤ η * n := by gcongr
  have hcount := cnt η (hh - ep) (hh + ep) θ3 θ4 t30 t40 hA3 hB4 t u (hK3 u hu3.1) (hK4 u hu3.2) (1 / M) c (by rw [← hu]; exact hc n) (by
    rw [← hu]
    have h1 : Real.exp (-(η / 10 * l)) * (Real.exp (t * Real.log (2 / 3)) * Real.exp (-(u * (hh + ep)))) ≤ c n * ((2 / 3) ^ t * Real.exp (-(u * (hh + ep)))) := by
      rw [show Real.exp (t * Real.log (2 / 3)) = (2 / 3 : ℝ) ^ t by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      exact mul_le_mul_of_nonneg_right hn3 (by positivity)
    refine le_trans ?_ h1
    rw [← Real.exp_add, ← Real.exp_add, one_div, ← Real.exp_log hM, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨a1, a2⟩ := l23
    rw [a1]
    have b1 : (t : ℝ) * Real.log (3 / 2) ≤ t * 0.41 := by gcongr
    have b2 : (u : ℝ) = n - t := by linarith
    have b3 : (u : ℝ) * ep ≤ n * ep := by gcongr; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    have b4 : (u : ℝ) * hh = n * hh - t * hh := by rw [b2]; ring
    have b5 : 0.22 * (η * n) ≤ t * (hh - 0.41) := by nlinarith
    have b6 : (n : ℝ) * ep = 0.02 * (η * n) := by rw [hep]; ring
    have b7 : e0 * l = 0.05 * (η * l) := by rw [he0]; ring
    nlinarith) hfin
  have h9 := Real.log_le_log (by positivity) hcount
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h9
  refine le_trans ?_ h9
  have c1 : (u : ℝ) ≥ n - η * n - 1 := by linarith
  have c2 : (n : ℝ) * hh - η * (n * hh) - hh ≤ u * hh := by
    have := mul_le_mul_of_nonneg_right c1 hh0.le; linarith
  have c3 : (u : ℝ) * ep ≤ 0.04 * (η * l) := by
    calc (u : ℝ) * ep ≤ 2 * l * ep := by gcongr; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      _ = _ := by rw [hep]; ring
  have c4 : e0 * l = 0.05 * (η * l) := by rw [he0]; ring
  have c5 : ε * l = 4 * (η * l) := by rw [hη]; ring
  have c6 : (1 - ε) * Real.log M ≤ (1 - ε) * l := by gcongr
  have c7 : (1 - η) * ((1 - e0) * l) ≤ (1 - η) * (n * hh) := by gcongr; linarith
  have c8 : 0 ≤ η * (e0 * l) := by positivity
  nlinarith
set_option maxHeartbeats 4000000 in
theorem cX (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : ∃ m0 : ℝ, ∀ (m : ℕ) (M : ℝ) (c s : ℕ → ℝ) (J : ℕ) (L lam sT : ℝ),
    m0 ≤ m → 0 < M → M ≤ m → m ≤ 2 * M → (∀ k, 0 ≤ c k) → HasSum c 1 → (∀ k, 0 ≤ s k ∧ s k ≤ bev (2 * m) k) → 0 ≤ lam → 0 ≤ sT →
    (∀ k < J, c k = 1 / 4 * (3 / 4) ^ k * Real.exp (L - lam * s k)) →
    (∀ k, J ≤ k → c k = 1 / 4 * (3 / 4) ^ k * Real.exp (L - lam * sT)) →
    (∀ S : Finset ℕ, ∑ k ∈ S, ∑ v : Fin k → Bool, exq m (c k * rv v) ≤ 1 / 32) →
    (∀ n < J, bev (2 * m) n ≤ 1 / 256 → lam ≤ 171 * (n + 2) + 1) →
    {p : Σ k, Fin k → Bool | 1 / M ≤ c p.1 * rv p.2}.Finite →
    (1 - ε) * Real.log M ≤ Real.log ({p : Σ k, Fin k → Bool | 1 / M ≤ c p.1 * rv p.2}.ncard : ℝ) := by
  classical
  obtain ⟨hh1, hh2⟩ := hhb
  set η : ℝ := ε / 4 with hη
  set e0 : ℝ := η / 20 with he0
  set ep : ℝ := η / 50 with hep
  have hηp : 0 < η := by positivity
  have hη1 : η < 1 / 4 := by rw [hη]; linarith
  have he0p : 0 < e0 := by positivity
  have he01 : e0 < 1 / 80 := by rw [he0]; linarith
  have hepp : 0 < ep := by positivity
  obtain ⟨θ1, t10, t11, hA1⟩ := tyA (hh * (1 - e0 / 2)) (by nlinarith)
  obtain ⟨θ2, t20, t21, hB2⟩ := tyB (hh * (1 + e0 / 2)) (by nlinarith)
  obtain ⟨θ3, t30, t31, hA3⟩ := tyA (hh - ep) (by linarith)
  obtain ⟨θ4, t40, t41, hB4⟩ := tyB (hh + ep) (by linarith)
  set b0 : ℝ := min (1 / 256) (η / 8000) with hb0
  have hb0p : 0 < b0 := by positivity
  obtain ⟨K1, hK1⟩ := powlt θ1 t10 t11 (b0 / 2) (by positivity)
  obtain ⟨K2, hK2⟩ := powlt θ2 t20 t21 (1 / 2) (by norm_num)
  obtain ⟨K3, hK3⟩ := powlt θ3 t30 t31 (1 / 4) (by norm_num)
  obtain ⟨K4, hK4⟩ := powlt θ4 t40 t41 (1 / 4) (by norm_num)
  have hev : ∀ᶠ l : ℝ in atTop, 100 ≤ l ∧ 80 / η ≤ l ∧ 1 / e0 ≤ l ∧ (K1 : ℝ) ≤ l ∧ 2 * (K3 : ℝ) + 2 * K4 + 2 ≤ l ∧
      4 * l ^ 2 * Real.exp (-(e0 / 2 * l)) ≤ 1 ∧ 4 * 3 ^ K2 * l ^ 2 * Real.exp (-(1 * l)) ≤ 1 ∧ 4 / b0 * l ^ 2 * Real.exp (-(e0 / 4 * l)) ≤ 1 ∧
      20 * l ^ 2 * Real.exp (-(η / 10 * l)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (80 / η), eventually_ge_atTop (1 / e0), eventually_ge_atTop (K1 : ℝ),
      eventually_ge_atTop (2 * (K3 : ℝ) + 2 * K4 + 2), evp 4 (e0 / 2) (by positivity), evp (4 * 3 ^ K2) 1 one_pos, evp (4 / b0) (e0 / 4) (by positivity),
      evp 20 (η / 10) (by positivity)] with l a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  obtain ⟨l0, hl0⟩ := eventually_atTop.1 hev
  refine ⟨Real.exp l0, ?_⟩
  intro m M c s J L lam sT hm hM hMm hmM hc hcs hs hlam hsT hlt hge hst hl hfin
  have hmp : (0 : ℝ) < m := (Real.exp_pos _).trans_le hm
  set l : ℝ := Real.log m with hldef
  have hel : Real.exp l = m := Real.exp_log hmp
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hl0 l ((Real.le_log_iff_exp_le hmp).2 hm)
  have hηl : 80 ≤ η * l := by rw [div_le_iff₀ hηp] at p2; linarith
  have he0l : 1 ≤ e0 * l := by rw [div_le_iff₀ he0p] at p3; linarith
  have hh0 : 0 < hh := by linarith
  set U : ℝ := l / hh with hU
  have hUl : hh * U = l := by rw [hU]; field_simp
  have hU1 : 1.56 * l ≤ U := by rw [hU, le_div_iff₀ hh0]; nlinarith
  have hU2 : U ≤ 1.6 * l := by rw [hU, div_le_iff₀ hh0]; nlinarith
  have hU0 : 0 < U := by nlinarith
  set nl : ℕ := ⌊(1 - e0) * U⌋₊ with hnl
  have hnl1 : (nl : ℝ) ≤ (1 - e0) * U := Nat.floor_le (by nlinarith)
  have hnl2 : (1 - e0) * U < nl + 1 := Nat.lt_floor_add_one _
  set nh : ℕ := ⌈(1 + e0) * U⌉₊ with hnh
  have hnh1 : (1 + e0) * U ≤ nh := Nat.le_ceil _
  have hnh2 : (nh : ℝ) < (1 + e0) * U + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hnn : nl + 1 ≤ nh := by
    have : (nl : ℝ) + 1 ≤ nh := by nlinarith
    exact_mod_cast this
  have hnh3 : (nh : ℝ) ≤ 2 * l := by nlinarith
  have hc1 : ∀ k, c k ≤ 1 := fun k => le_hasSum hcs k fun j _ => hc j
  have hm2 : (100 : ℝ) ≤ m := by rw [← hel]; linarith [Real.add_one_le_exp l]
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    have : 1 ≤ m := by have : (1:ℝ) ≤ m := by linarith
                       exact_mod_cast this
    rw [Nat.cast_sub this, Nat.cast_one]
  have hI := stepI e0 θ2 l U K2 nl nh m c he0p he01 hh0 hB2 hK2 hmp hel hm2 hm1 p1 p6 p7 hUl hnl1 hnn hnh3 hc hc1 hst
  obtain ⟨n, hn1, hn2, hn3⟩ := stepII η e0 b0 θ1 l U K1 nl nh m J c s L lam sT hηp he0p he01 hh0 hb0 hb0p hA1 hK1 hmp hel p1 hηl p4 p8 p9 hUl hU1 hnh1 hnn hnh3
    hc hcs hs hlam hsT hlt hge hl hI
  exact stepIII ε η e0 ep θ3 θ4 l U M K3 K4 m n c hη he0 hep hηp hη1 hε1 he0p he01 hepp hh1 hh2 t30 t40 hA3 hB4 hK3 hK4 hmp hldef hM hMm hmM p1 hηl p5 hUl hU1 hc
    (hnl2.trans_le (by exact_mod_cast hn1)) (lt_of_le_of_lt (by exact_mod_cast hn2) hnh2) (le_trans (by exact_mod_cast hn2) hnh3) hn3 hfin
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
/-- two loops of unequal probability and a halt -/
@[reducible] def gl : Skeleton Unit where
  Production _ := Option Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p.isSome then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
def gw : gl.ProdFun := fun _ p => match p with | some true => 1 / 2 | some false => 1 / 4 | none => 1 / 4
theorem gl_g : gl.Productive := fun R => IsProductive.step (show gl.Production R from none) fun _ hS => absurd (by simp) hS
theorem gl_p : gl.IsPositiveLaw gw := fun _ p => by rcases p with _ | _ | _ <;> norm_num [gw]
theorem gl_h : gl.IsProperLaw gw := ⟨fun R p => (gl_p R p).le, fun R => by
  change ∑ p : Option Bool, gw () p = 1
  rw [Fintype.sum_option, Fintype.sum_bool]; norm_num [gw]⟩
theorem gl_m : gl.meanMatrix gw () () = 3 / 4 := by
  rw [Skeleton.meanMatrix_apply]
  change ∑ p : Option Bool, _ = _
  rw [Fintype.sum_option, Fintype.sum_bool]; norm_num [gw]
theorem gl_s : gl.IsSubcriticalLaw gw := by
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (gl_p R p).le) (d := fun _ => 1) (fun _ => one_pos) fun R => ?_
  have : (gl.meanMatrix gw).mulVec (fun _ => 1) R = gl.meanMatrix gw () () := by
    rw [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, mul_one]
  rw [this, gl_m]; norm_num
theorem gl_cyc : ¬ IsAcyclicBelow gl () := fun h => (h () dcs).2 ⟨some true, one_ne_zero⟩
def gP : ProbabilityMeasure (gl.Derivation ()) := A6.pm gl_h gl_s ()
theorem gP_s (τ : gl.Derivation ()) : (gP : Measure (gl.Derivation ())) {τ} = ENNReal.ofReal (τ.prob gw) :=
  RootConditioning.derivationMeasure_singleton gl gl_h gl_s τ
def tol : List Bool → ∀ R, gl.Derivation R
  | [], _ => .node (G := gl) none (fun _ i => i.elim0)
  | b :: l, _ => .node (G := gl) (some b) (fun U _ => tol l U)
def bk : ∀ {R : Unit}, gl.Derivation R → List Bool
  | _, .node none _ => []
  | _, .node (some b) ch => b :: bk (ch () (0 : Fin 1))
theorem bk_tol : ∀ l R, bk (tol l R) = l
  | [], _ => rfl
  | b :: l, R => congrArg (b :: ·) (bk_tol l ())
theorem tol_bk : ∀ {R : Unit} (τ : gl.Derivation R), tol (bk τ) R = τ
  | _, .node none ch => by
      have : ch = fun _ i => i.elim0 := by funext U i; exact (show Fin 0 from i).elim0
      rw [this]; rfl
  | _, .node (some b) ch => by
      have h := tol_bk (ch () (0 : Fin 1))
      have : ch = fun U _ => tol (bk (ch () (0 : Fin 1))) U := by
        funext U i; cases U
        have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst e; exact h.symm
      rw [this]
      exact congrArg (fun l => tol (b :: l) _) (bk_tol _ ())
def ge : (Σ k, Fin k → Bool) ≃ gl.Derivation () := List.equivSigmaTuple.symm.trans ⟨fun l => tol l (), bk, fun l => bk_tol l (), tol_bk⟩
theorem sE (R : Unit) : IsEmpty ((S : Unit) × Fin (gl.mult R none S)) := ⟨fun x => (show Fin 0 from x.2).elim0⟩
def sU (R : Unit) (b : Bool) : Unique ((S : Unit) × Fin (gl.mult R (some b) S)) :=
  ⟨⟨⟨(), (0 : Fin 1)⟩⟩, fun x => by rcases x with ⟨⟨⟩, i⟩; exact congrArg (Sigma.mk ()) (Subsingleton.elim (α := Fin 1) _ _)⟩
theorem tol_n : ∀ l R, DerivationLaw.nodeCount (tol l R) = l.length + 1
  | [], R => by
      haveI := sE R
      refine (DerivationLaw.nodeCount_node (G := gl) (R := R) none _).trans ?_
      rw [Finset.sum_of_isEmpty]; rfl
  | b :: l, R => by
      letI := sU R b
      refine (DerivationLaw.nodeCount_node (G := gl) (R := R) (some b) _).trans ?_
      rw [Fintype.sum_unique, List.length_cons, add_comm]
      exact congrArg (· + 1) (tol_n l ())
theorem tol_pr : ∀ l R, (tol l R).prob gw = 1 / 4 * (l.map fun b => 3 / 4 * rq b).prod
  | [], R => by
      haveI := sE R
      refine (Skeleton.Derivation.prob_node (G := gl) gw (R := R) none _).trans ?_
      rw [Finset.prod_of_isEmpty]; simp [gw]
  | b :: l, R => by
      letI := sU R b
      refine (Skeleton.Derivation.prob_node (G := gl) gw (R := R) (some b) _).trans ?_
      rw [Fintype.prod_unique, List.map_cons, List.prod_cons]
      refine (congrArg (gw R (some b) * ·) (tol_pr l ())).trans ?_
      cases b <;> simp only [gw, rq] <;> norm_num <;> ring
theorem ge_n (p : Σ k, Fin k → Bool) : DerivationLaw.nodeCount (ge p) = p.1 + 1 := (tol_n _ _).trans (by rw [List.equivSigmaTuple_symm_apply, List.length_ofFn])
theorem ge_p (p : Σ k, Fin k → Bool) : (ge p).prob gw = 1 / 4 * (3 / 4) ^ p.1 * rv p.2 := by
  refine (tol_pr _ _).trans ?_
  rw [List.equivSigmaTuple_symm_apply, List.map_ofFn, List.prod_ofFn, rv]
  simp only [Function.comp]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
theorem gP_t (p : Σ k, Fin k → Bool) : ((gP : Measure (gl.Derivation ())) {ge p}) = ENNReal.ofReal (1 / 4 * (3 / 4) ^ p.1 * rv p.2) := by rw [gP_s, ge_p]
theorem gl_b1 : ∀ β : ℝ, 0 ≤ β → gl.poweredSum gw β () ≠ ⊤ → 1 / 2 ≤ β := fun β h0 h => by
  by_contra hcon
  push Not at hcon
  apply h
  unfold Skeleton.poweredSum
  rw [← ge.tsum_eq, ENNReal.tsum_sigma']
  have hx : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 → 1 / 2 ≤ x ^ β := fun x hx hx1 => by
    calc (1 / 2 : ℝ) = (1 / 4) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ (1 / 4) ^ β := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hcon.le
      _ ≤ x ^ β := Real.rpow_le_rpow (by norm_num) hx h0
  have hle : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ ∑' v : Fin k → Bool, ENNReal.ofReal ((ge ⟨k, v⟩).prob gw) ^ β := fun k => by
    rw [tsum_fintype]
    have e : ∀ v : Fin k → Bool, ENNReal.ofReal ((ge ⟨k, v⟩).prob gw) ^ β = ENNReal.ofReal ((1 / 4) ^ β * ∏ i, (3 / 4 * rq (v i)) ^ β) := fun v => by
      rw [ge_p, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (rv0 v).le) h0,
        Real.finset_prod_rpow _ _ fun i _ => by have := rq0 (v i); positivity, ← Real.mul_rpow (by norm_num) (Finset.prod_nonneg fun i _ => by have := rq0 (v i); positivity)]
      congr 2
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, rv, mul_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by have := rq0 (v i); positivity) _),
      ← Finset.mul_sum, sumpi (fun b => (3 / 4 * rq b) ^ β) k]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hx (1 / 4) le_rfl (by norm_num)
    have h2 := hx (3 / 4 * rq true) (by norm_num [rq]) (by norm_num [rq])
    have h3 := hx (3 / 4 * rq false) (by norm_num [rq]) (by norm_num [rq])
    have h4 : 1 ≤ ((3 / 4 * rq true) ^ β + (3 / 4 * rq false) ^ β) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  refine top_unique (le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum hle))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero]
  exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
theorem gl_b : 0 < gl.discoveryExponent gw () := by
  refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (le_csInf ⟨1, zero_le_one, ?_⟩ fun β h => gl_b1 β h.1 h.2)
  have h := (gP : Measure (gl.Derivation ())).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at h
  unfold Skeleton.poweredSum
  simp_rw [ENNReal.rpow_one, ← gP_s]
  rw [h]; exact ENNReal.one_ne_top
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
abbrev eR : RepeatMeasure (gl.Derivation ()) := Ramp.exactMeasure
abbrev lwx : ℕ → ProbabilityMeasure (gl.Derivation ()) := CappedRamp.stageLaws CappedRamp.RatioCap.size gP DerivationLaw.nodeCount eR (1/64) 1 checkpoints
abbrev hxF (j : ℕ) : DrawFamily (gl.Derivation ()) (Fin j) := StageClock.earlierStages checkpoints lwx j
theorem hxFp (j : ℕ) : ∀ k ∈ (hxF j).stages, IsProbabilityMeasure ((hxF j).law k) := fun k _ => (lwx k).2
theorem stgx (j : ℕ) : ∃ (J : ℕ) (lam : ℝ≥0), 1 ≤ J ∧ lwx j = Ramp.truncatedProjection gP DerivationLaw.nodeCount (J : ℕ∞) eR (hxF j) (mm j) lam ∧
    eR.reading (hxF j) (lwx j) (mm j) ≤ 1/64 ∧ (0 < lam → eR.reading (hxF j) (lwx j) (mm j) = 1/64) ∧
    eR.total (hxF j) ≤ 1/64 * (hxF j).drawCount := by
  have hδ : (0:ℝ) < 1/64 := by norm_num
  have hq := fun i => ratioCap_stageLaws_qualifying_of_derivations gl_g gl_h gl_p gl_s CappedRamp.RatioCap.size gP rfl eR gl_cyc ck hδ one_pos i
  have hs := (CappedRamp.truncationLevel_spec _ _ _ _ _ _ _ _ (hq j)).1
  set J := CappedRamp.truncationLevel CappedRamp.RatioCap.size gP DerivationLaw.nodeCount eR (1/64) 1 (hxF j) (mm j) with hJ
  have e : lwx j = Ramp.truncatedProjection gP DerivationLaw.nodeCount (J : ℕ∞) eR (hxF j) (mm j)
      (Ramp.leastStrength gP DerivationLaw.nodeCount (J : ℕ∞) eR (hxF j) (mm j) (1/64)).toNNReal := by
    rw [lwx, CappedRamp.stageLaws_eq, CappedRamp.stageLawStep_of_exists _ _ _ _ _ _ _ _ (hq j)]
  refine ⟨J, (Ramp.leastStrength gP DerivationLaw.nodeCount (J : ℕ∞) eR (hxF j) (mm j) (1/64)).toNNReal, hs.1, e, ?_, fun h => ?_, ?_⟩
  · rw [e]; exact (Ramp.isLeast_leastStrength _ _ _ eR (hxFp j) (mm1 j) hs.2.2.1).1
  · rw [e]; exact Ramp.reading_truncatedProjection_eq_of_leastStrength_pos _ _ _ eR (hxFp j) (mm1 j) hs.2.2.1 (ENNReal.toNNReal_pos_iff.1 h).1
  · exact CappedRamp.total_earlierStages_stageLaws_le _ _ _ _ ck j fun i _ => hq i
abbrev Wd := Σ k, Fin k → Bool
def qx (j : ℕ) (p : Wd) : ℝ := ((lwx j : Measure (gl.Derivation ())) {ge p}).toReal
def gx (j : ℕ) (p : Wd) : ℝ := eR.grad (hxF j) (mm j) (ge p) (qx j p)
def cx (j k : ℕ) : ℝ := ∑ v : Fin k → Bool, qx j ⟨k, v⟩
theorem qx0 (j p) : 0 ≤ qx j p := ENNReal.toReal_nonneg
theorem qx1 (j p) : qx j p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
theorem gx0 (j p) : 0 ≤ gx j p := eR.gradient_nonneg _ _ _ ((Ramp.isLawProfile_lawProfile (hxFp j)).isMassProfile _) (qx0 j p) (qx1 j p)
theorem trcx {J k : ℕ} (h : k + 1 < J) (p : Wd) : truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (ge p) = ((k + 1 : ℕ) : ℕ∞) ↔ p.1 = k := by
  rw [truncatedSize, ge_n, mnc]; omega
theorem trtx {J : ℕ} (p : Wd) : truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (ge p) = (J : ℕ∞) ↔ J ≤ p.1 + 1 := by
  rw [truncatedSize, ge_n, mnc]; omega
/-- the ramp equation of a stage, by size -/
theorem reqx (j J : ℕ) (lam : ℝ≥0)
    (e : lwx j = Ramp.truncatedProjection gP DerivationLaw.nodeCount (J : ℕ∞) eR (hxF j) (mm j) lam) :
    ∃ (L sT : ℝ) (st : ℕ → ℝ), 0 ≤ sT ∧ lam * eR.stagePart (hxF j) (mm j) (lwx j) ≤ L ∧
      (∀ k, k + 1 < J → 0 ≤ st k ∧ st k ≤ ∑ v : Fin k → Bool, rv v * gx j ⟨k, v⟩) ∧
      (∀ p : Wd, p.1 + 1 < J → qx j p = 1 / 4 * (3 / 4) ^ p.1 * rv p.2 * Real.exp (L - lam * st p.1)) ∧
      (∀ p : Wd, J ≤ p.1 + 1 → qx j p = 1 / 4 * (3 / 4) ^ p.1 * rv p.2 * Real.exp (L - lam * sT)) := by
  obtain ⟨Z, hZ, hZ1, h1, -⟩ := Ramp.exists_normalizer_truncatedProjection gP DerivationLaw.nodeCount eR (hxFp j) (mm1 j) lam J
  rw [← e] at h1
  have hsp := Ramp.mul_stagePart_le_log_inv (hxFp j) (lwx j : Measure (gl.Derivation ())) hZ hZ1 h1
  set st := Ramp.staleness (gP : Measure (gl.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞)) eR (hxF j) (lwx j) (mm j) with hst
  have hform : ∀ p, qx j p = 1 / 4 * (3 / 4) ^ p.1 * rv p.2 * Real.exp (Real.log Z⁻¹ - lam * (st (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (ge p))).toReal) := fun p => by
    rw [qx, h1, gP_t, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (rv0 _).le), sub_eq_add_neg, Real.exp_add, Real.exp_log (inv_pos.2 hZ)]
    ring
  refine ⟨Real.log Z⁻¹, (st (J : ℕ∞)).toReal, fun k => (st ((k + 1 : ℕ) : ℕ∞)).toReal, ENNReal.toReal_nonneg, hsp, fun k hk => ⟨ENNReal.toReal_nonneg, ?_⟩,
    fun p hp => by rw [hform, (trcx hp p).2 rfl], fun p hp => by rw [hform, (trtx p).2 hp]⟩
  have hsg : ∀ f : Wd → ℝ≥0∞, ∑' p : Wd, (if truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (ge p) = ((k + 1 : ℕ) : ℕ∞) then f p else 0) = ∑ v : Fin k → Bool, f ⟨k, v⟩ := fun f => by
    rw [ENNReal.tsum_sigma', tsum_eq_single k]
    · rw [tsum_fintype]; exact Finset.sum_congr rfl fun v _ => if_pos ((trcx hk _).2 rfl)
    · intro k' hk'
      exact ENNReal.tsum_eq_zero.2 fun v => if_neg fun h => hk' ((trcx hk _).1 h)
  have hcl : st ((k + 1 : ℕ) : ℕ∞) = ((gP : Measure (gl.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) ⁻¹' {((k + 1 : ℕ) : ℕ∞)}))⁻¹ *
      ∑ v : Fin k → Bool, (gP : Measure (gl.Derivation ())) {ge ⟨k, v⟩} * ENNReal.ofReal (gx j ⟨k, v⟩) := by
    rw [hst, Ramp.staleness, ← ge.tsum_eq, ← hsg fun p => (gP : Measure (gl.Derivation ())) {ge p} * ENNReal.ofReal (gx j p)]
    congr 1
    exact tsum_congr fun k => by simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]; congr
  have hC : (0:ℝ) < 1 / 4 * (3 / 4) ^ k := by positivity
  have hPc : (gP : Measure (gl.Derivation ())) (truncatedSize DerivationLaw.nodeCount (J : ℕ∞) ⁻¹' {((k + 1 : ℕ) : ℕ∞)}) = ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete, ← ge.tsum_eq]
    have h2 := hsg fun p => (gP : Measure (gl.Derivation ())) {ge p}
    rw [Finset.sum_congr rfl fun v _ => gP_t ⟨k, v⟩, ← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg hC.le (rv0 v).le, ← Finset.mul_sum, rvS, mul_one] at h2
    rw [← h2]
    exact tsum_congr fun k => by simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  have hsum : ∑ v : Fin k → Bool, (gP : Measure (gl.Derivation ())) {ge ⟨k, v⟩} * ENNReal.ofReal (gx j ⟨k, v⟩) = ENNReal.ofReal (1 / 4 * (3 / 4) ^ k) * ENNReal.ofReal (∑ v : Fin k → Bool, rv v * gx j ⟨k, v⟩) := by
    rw [← ENNReal.ofReal_mul hC.le, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg hC.le (mul_nonneg (rv0 v).le (gx0 _ _))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [gP_t, ← ENNReal.ofReal_mul (mul_nonneg hC.le (rv0 v).le), mul_assoc]
  change (st ((k + 1 : ℕ) : ℕ∞)).toReal ≤ _
  rw [hcl, hPc, hsum, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top, one_mul,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ => mul_nonneg (rv0 v).le (gx0 _ _))]
theorem qcx (j : ℕ) (p : Wd) : qx j p = cx j p.1 * rv p.2 := by
  obtain ⟨J, lam, -, e, -⟩ := stgx j
  obtain ⟨L, sT, st, -, -, -, h1, h2⟩ := reqx j J lam e
  have key : ∀ (k : ℕ) (D : ℝ), (∀ v : Fin k → Bool, qx j ⟨k, v⟩ = 1 / 4 * (3 / 4) ^ k * rv v * D) → ∀ v : Fin k → Bool, qx j ⟨k, v⟩ = cx j k * rv v := fun k D h v => by
    rw [cx, Finset.sum_congr rfl fun w _ => h w, h v, ← Finset.sum_mul, ← Finset.mul_sum, rvS]; ring
  obtain ⟨k, v⟩ := p
  rcases lt_or_ge (k + 1) J with h | h
  · exact key k (Real.exp (L - lam * st k)) (fun v => h1 ⟨k, v⟩ h) v
  · exact key k (Real.exp (L - lam * sT)) (fun v => h2 ⟨k, v⟩ h) v
theorem hsqx (j : ℕ) : HasSum (qx j) 1 := by
  have h := hsQ (lwx j : Measure (gl.Derivation ()))
  exact (ge.hasSum_iff (f := fun τ => ((lwx j : Measure (gl.Derivation ())) {τ}).toReal)).2 h
theorem hscx (j : ℕ) : HasSum (cx j) 1 := (hsqx j).sigma fun k => hasSum_fintype _
theorem cx0 (j k) : 0 ≤ cx j k := Finset.sum_nonneg fun v _ => qx0 _ _
theorem cx1 (j k) : cx j k ≤ 1 := le_hasSum (hscx j) k fun _ _ => cx0 _ _
theorem hdx (j : ℕ) (hj : 1 ≤ j) : (hxF j).drawCount = checkpoints j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact StageClock.drawCount_earlierStages_succ ck _ i
theorem gxb (j : ℕ) (hj : 1 ≤ j) (p : Wd) : gx j p ≤ min 1 (2 * (mm j : ℕ) * rv p.2) := by
  refine le_min ?_ ?_
  · rw [gx, Ramp.grad_exactMeasure]
    have := mul_nonneg (ENNReal.toReal_nonneg (a := (hxF j).missProb (ge p))) (pow_nonneg (sub_nonneg.2 (qx1 j p)) (mm j - 1))
    linarith
  · refine (eR.grad_le (hxFp j) (mm j) (ge p) (qx0 j p) (qx1 j p)).trans ?_
    have hr := (rv0 p.2).le
    have hq : ∀ i, qx i p ≤ rv p.2 := fun i => by rw [qcx]; exact mul_le_of_le_one_left hr (cx1 _ _)
    have h1 : ∑ k ∈ (hxF j).stages, ((hxF j).count k : ℝ) * ((hxF j).law k {ge p}).toReal ≤ checkpoints j * rv p.2 := by
      rw [← hdx j hj, DrawFamily.drawCount, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hq k) (Nat.cast_nonneg _)
    have h2 : ((mm j - 1 : ℕ) : ℝ) * qx j p ≤ (mm j : ℕ) * rv p.2 :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) (hq j) (qx0 _ _) (Nat.cast_nonneg _)
    have h3 : (checkpoints j : ℝ) ≤ (mm j : ℕ) := (mM3 j).trans (mM1 j hj)
    nlinarith
theorem inth {f : ℝ → ℝ} (hf : Continuous f) (q : ℝ) (hq : 0 ≤ q) (h0 : ∀ u, 0 ≤ u → u ≤ q → 0 ≤ f u) (hm : ∀ u, q / 2 ≤ u → u ≤ q → f (q / 2) ≤ f u) :
    q / 2 * f (q / 2) ≤ ∫ u in (0:ℝ)..q, f u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (q / 2)) (hf.intervalIntegrable (q / 2) q)]
  have h1 : 0 ≤ ∫ u in (0:ℝ)..(q/2), f u := intervalIntegral.integral_nonneg (by linarith) fun u hu => h0 u hu.1 (by linarith [hu.2])
  have h2 : ∫ _ in (q/2)..q, f (q / 2) ≤ ∫ u in (q/2)..q, f u :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hf.intervalIntegrable _ _) fun u hu => hm u hu.1 hu.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  nlinarith
theorem exs (j : ℕ) (S : Finset ℕ) : ∑ k ∈ S, ∑ v : Fin k → Bool, exq (mm j) (cx j k * rv v) ≤ eR.stagePart (hxF j) (mm j) (lwx j) := by
  have hp := Ramp.isLawProfile_lawProfile (hxFp j)
  have hsm := (ge.summable_iff).2 (eR.summable_stagePartOf hp (mm j) (lwx j : Measure (gl.Derivation ())))
  have h1 : ∀ p : Wd, exq (mm j) (cx j p.1 * rv p.2) ≤ ∫ u in (0 : ℝ)..qx j p, eR.gradient (Ramp.massProfile (hxF j).lawProfile (ge p)) (mm j) u := fun p => by
    rw [← qcx]
    set q := qx j p with hq
    have hq0 := qx0 j p; have hq1 := qx1 j p
    have hmi : ((hxF j).missProb (ge p)).toReal ≤ 1 := by
      have := eR.gradient_nonneg _ 1 1 (hp.isMassProfile (ge p)) zero_le_one le_rfl
      change 0 ≤ eR.grad (hxF j) 1 (ge p) 1 at this
      rw [Ramp.grad_exactMeasure] at this; simp at this; exact this
    have hmn : 0 ≤ ((hxF j).missProb (ge p)).toReal := ENNReal.toReal_nonneg
    have hf : ∀ u, eR.gradient (Ramp.massProfile (hxF j).lawProfile (ge p)) (mm j) u = 1 - ((hxF j).missProb (ge p)).toReal * (1 - u) ^ (mm j - 1) := fun u =>
      Ramp.grad_exactMeasure (hxF j) (mm j) (ge p) u
    simp_rw [hf]
    refine le_trans ?_ (inth (f := fun u => 1 - ((hxF j).missProb (ge p)).toReal * (1 - u) ^ (mm j - 1)) (by fun_prop) q hq0 (fun u h0 h1 => ?_) fun u h0 h1 => ?_)
    · unfold exq
      have : 0 ≤ (1 - q / 2) ^ (mm j - 1) := pow_nonneg (by linarith) _
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    · have : (1 - u) ^ (mm j - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h3 : 0 ≤ (1 - u) ^ (mm j - 1) := pow_nonneg (by linarith) _
      change 0 ≤ 1 - _
      nlinarith
    · have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u ≤ 1 - q / 2) (mm j - 1)
      have := mul_le_mul_of_nonneg_left this hmn
      change 1 - _ ≤ 1 - _
      linarith
  have hnn : ∀ p : Wd, 0 ≤ ∫ u in (0 : ℝ)..qx j p, eR.gradient (Ramp.massProfile (hxF j).lawProfile (ge p)) (mm j) u := fun p =>
    eR.integral_gradient_nonneg (hp.isMassProfile _) _ (qx0 j p) (qx1 j p)
  rw [Finset.sum_sigma' S (fun _ => Finset.univ) fun k v => exq (mm j) (cx j k * rv v)]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ((hsm.sum_le_tsum _ fun p _ => hnn p).trans (le_of_eq ?_))
  exact ge.tsum_eq fun τ => ∫ u in (0 : ℝ)..((lwx j : Measure (gl.Derivation ())) {τ}).toReal, eR.gradient (Ramp.massProfile (hxF j).lawProfile τ) (mm j) u
theorem rdx (j : ℕ) (hj : 1 ≤ j) :
    eR.reading (hxF j) (lwx j) (mm j) * (checkpoints j + (mm j : ℕ)) = eR.total (hxF j) + (mm j : ℕ) * eR.stagePart (hxF j) (mm j) (lwx j) := by
  have hm : (0 : ℝ) < (mm j : ℕ) := by exact_mod_cast mm1 j
  rw [RepeatMeasure.reading_eq eR (hxFp j), hdx j hj, div_mul_cancel₀ _ (by positivity)]
theorem nux (j : ℕ) (x : ℝ) :
    StageClock.lawCountingFunction (lwx j : Measure (gl.Derivation ())) x = {p : Wd | 1 / x ≤ cx j p.1 * rv p.2}.ncard := by
  rw [← Set.ncard_image_of_injective _ ge.injective]
  change Set.ncard _ = _
  congr 1
  ext τ
  constructor
  · intro h; exact ⟨ge.symm τ, by change _ ≤ cx j (ge.symm τ).1 * rv (ge.symm τ).2; rw [← qcx, qx, ge.apply_symm_apply]; exact h, ge.apply_symm_apply τ⟩
  · rintro ⟨k, hk, rfl⟩; change 1 / x ≤ qx j k; rw [qcx]; exact hk
theorem tx : Tendsto (StageClock.lawStageExponent checkpoints lwx) atTop (𝓝 1) := by
  refine exl _ fun ε hε => ?_
  wlog hε1 : ε < 1 generalizing ε
  · filter_upwards [this (1 / 2) (by norm_num) (by norm_num)] with j hj
    push Not at hε1; linarith
  obtain ⟨m0, hc⟩ := cX ε hε hε1
  have ht : Tendsto (fun j => ((Mm j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (StageClock.IsSlackCheckpoints.tendsto_certifiedLength ck)
  filter_upwards [ht.eventually_ge_atTop m0, eventually_ge_atTop 1] with j hj hj1
  have hM := mM1 j hj1
  have hM2 : (2 : ℝ) ≤ (Mm j : ℕ) := by exact_mod_cast ck.two_le_certifiedLength j
  have hmp : (0 : ℝ) < (mm j : ℕ) := by linarith
  have hN : (checkpoints j : ℝ) ≤ (mm j : ℕ) := (mM3 j).trans hM
  have hN0 : (0 : ℝ) ≤ checkpoints j := Nat.cast_nonneg _
  obtain ⟨J, lam, hJ, e, hrd, hrd', htot⟩ := stgx j
  obtain ⟨L, sT, st, hT0, hL, hst, h1, h2⟩ := reqx j J lam e
  have hT := rdx j hj1
  have hsp0 := eR.stagePart_nonneg (hxFp j) (mm j) (lwx j : Measure (gl.Derivation ()))
  have htot0 := eR.total_nonneg (hxFp j)
  have hsp : eR.stagePart (hxF j) (mm j) (lwx j) ≤ 1 / 32 := by
    refine le_of_mul_le_mul_left ?_ hmp
    have : eR.reading (hxF j) (lwx j) (mm j) * (checkpoints j + (mm j : ℕ)) ≤ 1 / 64 * (checkpoints j + (mm j : ℕ)) := by gcongr
    linarith
  have hck : ∀ k (D : ℝ), (∀ v : Fin k → Bool, qx j ⟨k, v⟩ = 1 / 4 * (3 / 4) ^ k * rv v * D) → cx j k = 1 / 4 * (3 / 4) ^ k * D := fun k D h => by
    rw [cx, Finset.sum_congr rfl fun w _ => h w, ← Finset.sum_mul, ← Finset.mul_sum, rvS]; ring
  have hsb : ∀ k, k + 1 < J → st k ≤ bev (2 * (mm j : ℕ)) k := fun k hk => (hst k hk).2.trans
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (gxb j hj1 ⟨k, v⟩) (rv0 v).le)
  have hb0 : ∀ k, 0 ≤ bev (2 * (mm j : ℕ)) k := fun k => Finset.sum_nonneg fun v _ => by have := (rv0 v).le; positivity
  have hfin : {p : Wd | 1 / ((Mm j : ℕ) : ℝ) ≤ cx j p.1 * rv p.2}.Finite := by
    have h := (hsqx j).summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (Mm j : ℕ) by positivity))
    exact h.subset fun p hp h => absurd (show qx j p < 1 / (Mm j : ℕ) from h) (not_lt.2 (by rw [qcx]; exact hp))
  have hlt : ∀ k < J - 1, cx j k = 1 / 4 * (3 / 4) ^ k * Real.exp (L - lam * (if k + 1 < J then st k else 0)) := fun k hk => by
    rw [if_pos (by omega)]; exact hck k _ fun v => h1 ⟨k, v⟩ (by change k + 1 < J; omega)
  have hmain := hc (mm j) (Mm j : ℕ) (cx j) (fun k => if k + 1 < J then st k else 0) (J - 1) L lam sT (hj.trans hM) (by linarith) hM (mM2 j hj1)
    (cx0 j) (hscx j) (fun k => by
      by_cases h : k + 1 < J
      · rw [if_pos h]; exact ⟨(hst k h).1, hsb k h⟩
      · rw [if_neg h]; exact ⟨le_rfl, hb0 k⟩) lam.2 hT0 hlt
    (fun k hk => hck k _ fun v => h2 ⟨k, v⟩ (by change J ≤ k + 1; omega))
    (fun S => (exs j S).trans hsp) (fun n hn hb => ?_) hfin
  · change _ ≤ Real.log _ / Real.log _
    rw [le_div_iff₀ (Real.log_pos (by linarith)), nux]; exact hmain
  · by_cases hlam : 0 < lam
    · have h3 : 1 / 64 ≤ eR.stagePart (hxF j) (mm j) (lwx j) := by
        rw [hrd' hlam] at hT; rw [hdx j hj1] at htot
        refine le_of_mul_le_mul_left ?_ hmp
        linarith
      have h4 : (lam : ℝ) * (1 / 64) ≤ L := (mul_le_mul_of_nonneg_left h3 lam.2).trans hL
      have hnJ : n + 1 < J := by omega
      have h5 := hlt n hn
      rw [if_pos hnJ] at h5
      have hcp : 0 < cx j n := by rw [h5]; positivity
      have h6 := congrArg Real.log h5
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_pow] at h6
      have h7 := Real.log_nonpos hcp.le (cx1 j n)
      have h8 : -1 ≤ Real.log (3 / 4) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 / 4 by norm_num); norm_num at this; linarith
      have h9 : -2 ≤ Real.log (1 / 4) := by
        rw [show (1:ℝ) / 4 = ((2:ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      have h10 : (lam : ℝ) * st n ≤ lam * (1 / 256) := mul_le_mul_of_nonneg_left ((hsb n hnJ).trans hb) lam.2
      have h11 : -(n : ℝ) ≤ n * Real.log (3 / 4) := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · have : lam = 0 := by rwa [not_lt, nonpos_iff_eq_zero] at hlam
      rw [this, NNReal.coe_zero]; positivity
end
theorem rs_co : component rs () = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self rs (), fun _ _ => rfl⟩
theorem rs_rig (C : Finset Unit) (hC : C ∈ cycComponents rs) : IsRigid rs C := by
  obtain ⟨R, hR, rfl⟩ := (mem_cycComponents rs C).1 hC
  cases R
  refine ⟨hC, fun R _ => ?_, fun R _ => ?_, fun R _ p _ S hS => absurd (by rw [rs_co]; exact Finset.mem_singleton.2 rfl) hS⟩
  · cases R
    refine ⟨hR, fun S _ p => ?_⟩
    cases S
    rw [stayMult, rs_co, Finset.sum_singleton]
    change Bool at p
    cases p
    · exact Nat.zero_le 1
    · exact le_refl 1
  · cases R
    refine ⟨true, ⟨(), mem_component_self rs (), one_ne_zero⟩, fun p hp => ?_⟩
    obtain ⟨S, -, hS⟩ := hp
    change Bool at p
    cases p
    · exact absurd rfl hS
    · rfl
theorem rs_e0 : rs.discoveryExponent B8.lh () = 0 :=
  CensusShapeTheory.discoveryExponent_eq_zero_of_forall_isRigid rs rs_g lh_d fun C hC _ => rs_rig C hC
noncomputable section
open Finset Filter Topology
def Zk (k : ℕ) : ℝ := ∑ l ∈ range (k + 1), (1 / 2 : ℝ) ^ l
theorem Zk1 (k) : 1 ≤ Zk k := by
  unfold Zk; rw [sum_range_succ']; simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 1) := sum_nonneg fun _ _ => by positivity
  linarith
theorem geoL (n : ℕ) : ∑ l ∈ range n, (1 / 2 : ℝ) ^ l = 2 - 2 * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
theorem Zk2 (k) : Zk k ≤ 2 := by
  unfold Zk; rw [geoL]; have : (0:ℝ) < (1/2)^(k+1) := by positivity
  linarith
theorem logsum (u : ℝ) (hu : 0 < u) (n : ℕ) : Real.log ((u + n) / u) ≤ ∑ k ∈ range n, 1 / (u + k) := by
  induction n with
  | zero => simp [hu.ne']
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : (0:ℝ) < u + n := by positivity
    have h2 : (u + (n + 1 : ℕ)) / u = (u + n) / u * (1 + 1 / (u + n)) := by push_cast; field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (u + n) by positivity)
    linarith
theorem dyad (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 16) : ∃ l : ℕ, 4 * h ≤ (1 / 2 : ℝ) ^ l ∧ (1 / 2 : ℝ) ^ l ≤ 8 * h := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (show 0 < 8 * h by linarith) (by linarith) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨n + 1, ?_, hn1.le⟩
  rw [pow_succ]
  linarith
theorem gtail (f : ℕ → ℝ) (B : ℝ) (W : ℕ) (hB : 0 ≤ B) (h0 : ∀ k, 0 ≤ f k) (h : ∀ k, f (k + W) ≤ B * (1 / 2) ^ k) : ∑' k, f (k + W) ≤ 2 * B := by
  have hs : HasSum (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) (B * 2) := hasSum_geometric_two.mul_left B
  have := Summable.tsum_le_tsum h (Summable.of_nonneg_of_le (fun _ => h0 _) h hs.summable) hs.summable
  rw [hs.tsum_eq] at this; linarith
/-- width -/
theorem yW : ∃ m0 : ℝ, ∀ (m : ℕ) (x g : ℕ → ℝ) (gT L lam : ℝ) (J : ℕ), m0 ≤ m →
    (∀ k, 0 ≤ x k) → (∀ k, x k ≤ 1) → 0 ≤ lam →
    (∀ k < J, x k = 3 / 8 * (1 / 2) ^ k * Real.exp (L - lam * (1 - g k))) →
    (∀ k, J ≤ k → x k = 3 / 8 * (1 / 2) ^ k * Real.exp (L - lam * (1 - gT))) →
    (∀ k, g k ≤ 1) → gT ≤ 1 →
    (∀ n W : ℕ, (m : ℝ) / 512 ≤ n * W + 2 * (1 / 2) ^ n * m + 2 * m * ∑' k, x (k + W)) →
    (m : ℝ) / 60000 ≤ J ∧ (m : ℝ) / 60000 ≤ L := by
  refine ⟨10 ^ 8, fun m x g gT L lam J hm hx hx1 hlam hlt hge hg hgT hG => ⟨?_, ?_⟩⟩
  all_goals have hm' : (100000000 : ℝ) ≤ m := le_trans (by norm_num) hm
  · have ht : ∑' k, x (k + (J + 12)) ≤ 2 * (1 / 2) ^ 12 := by
      refine gtail x _ (J + 12) (by positivity) hx fun k => ?_
      have h1 : x (k + (J + 12)) = x J * (1 / 2) ^ 12 * (1 / 2) ^ k := by
        rw [hge _ (by omega), hge J le_rfl, show k + (J + 12) = J + 12 + k by ring, pow_add, pow_add]; ring
      rw [h1]
      have := hx1 J
      gcongr
      exact mul_le_of_le_one_left (by positivity) this
    have h := hG 12 (J + 12)
    have h2 : 2 * (m : ℝ) * ∑' k, x (k + (J + 12)) ≤ 2 * m * (2 * (1 / 2) ^ 12) := by gcongr
    generalize ∑' k, x (k + (J + 12)) = tt at h h2
    push_cast at h
    norm_num at h h2 ⊢
    linarith
  · set W : ℕ := ⌈2 * max L 0⌉₊ + 11 with hW
    have hL0 : 0 ≤ max L 0 := le_max_right _ _
    have hexp : (1 / 2 : ℝ) ^ W * Real.exp L ≤ (1 / 2) ^ 11 := by
      have h1 : (1 / 2 : ℝ) ^ ⌈2 * max L 0⌉₊ * Real.exp L ≤ 1 := by
        have h2 : (1 / 2 : ℝ) ^ ⌈2 * max L 0⌉₊ = Real.exp (-(⌈2 * max L 0⌉₊ * Real.log 2)) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
        rw [h2, ← Real.exp_add, Real.exp_le_one_iff]
        have h3 := Nat.le_ceil (2 * max L 0)
        have h4 := le_max_left L 0
        nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_right h3 (Real.log_nonneg one_le_two)]
      rw [hW, pow_add]
      calc _ = (1 / 2 : ℝ) ^ ⌈2 * max L 0⌉₊ * Real.exp L * (1 / 2) ^ 11 := by ring
        _ ≤ 1 * (1 / 2) ^ 11 := by gcongr
        _ = _ := one_mul _
    have hxb : ∀ k, x k ≤ 3 / 8 * (1 / 2) ^ k * Real.exp L := fun k => by
      rcases lt_or_ge k J with h | h
      · rw [hlt k h]; gcongr; nlinarith [hg k]
      · rw [hge k h]; gcongr; nlinarith
    have ht : ∑' k, x (k + W) ≤ 2 * (3 / 8 * (1 / 2) ^ 11) := by
      refine gtail x _ W (by positivity) hx fun k => (hxb _).trans ?_
      rw [pow_add]
      calc _ = 3 / 8 * ((1 / 2) ^ W * Real.exp L) * (1 / 2) ^ k := by ring
        _ ≤ _ := by gcongr
    have h := hG 12 W
    have h2 : 2 * (m : ℝ) * ∑' k, x (k + W) ≤ 2 * m * (2 * (3 / 8 * (1 / 2) ^ 11)) := by gcongr
    have h3 : (W : ℝ) ≤ 2 * max L 0 + 12 := by
      rw [hW]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * max L 0 by positivity)]
    generalize ∑' k, x (k + W) = tt at h h2
    generalize (W : ℝ) = ww at h h3
    norm_num at h h2 ⊢
    rcases max_cases L 0 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] at h3 <;> linarith
/-- the offset of the line is a positive share of the strength -/
theorem yA : ∃ a0 : ℝ, 0 < a0 ∧ ∃ m0 : ℝ, ∀ (m : ℕ) (N : ℝ) (x E g : ℕ → ℝ) (L lam : ℝ) (J : ℕ), m0 ≤ m → N ≤ m →
    (∀ k, 0 ≤ x k) → (∀ k, x k ≤ 1) → (∀ k, 0 ≤ E k) → 0 ≤ lam → (∀ k, 0 ≤ g k) →
    HasSum (fun k => Zk k * (E k + m * x k)) (N + m) →
    (∀ k < J, x k = 3 / 8 * (1 / 2) ^ k * Real.exp (L - lam * (1 - g k))) →
    (∀ k < J, ∀ l ≤ k, (1 / 2 : ℝ) ^ l * (E k + m * x k) ≤ 1 / 2 → 1 / 4 * (1 / 2 : ℝ) ^ l ≤ g k) →
    (m : ℝ) / 60000 ≤ J → (m : ℝ) / 60000 ≤ L → a0 * lam ≤ lam - L ∧ (m : ℝ) / 120000 ≤ lam := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 4000000 := ⟨_, rfl⟩
  set a0 : ℝ := Real.exp (-T) / 64 with ha0
  have ha0p : 0 < a0 := by positivity
  have ha01 : a0 ≤ 1 / 64 := by
    rw [ha0]; have := Real.exp_le_one_iff.2 (show -T ≤ 0 by rw [hT]; norm_num); linarith
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one ha0p (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨a0, ha0p, max (60000 * (2 * (1 + k0) / a0)) (60000 * (64 * (k0 + 2)) + 240000), fun m N x E g L lam J hm hN hx hx1 hE hlam hg hs hlt hgl hJ hL => ?_⟩
  set w : ℝ := (m : ℝ) / 60000 with hw
  have hm' : (m : ℝ) = 60000 * w := by rw [hw]; ring
  have hw1 : 2 * (1 + k0) / a0 ≤ w := by have := (le_max_left _ _).trans hm; linarith
  have hw2 : 64 * ((k0 : ℝ) + 2) + 4 ≤ w := by have := (le_max_right _ _).trans hm; linarith
  have hk00 : (0 : ℝ) ≤ k0 := Nat.cast_nonneg _
  have hwp : 0 < w := by linarith
  have hlin : ∀ k < J, lam * g k ≤ lam - L + k + 1 := fun k hk => by
    have h1 := hx1 k
    rw [hlt k hk] at h1
    have h2 : Real.exp (L - lam * (1 - g k)) ≤ 8 / 3 * 2 ^ k := by
      have h3 : (3 / 8 * (1 / 2 : ℝ) ^ k) * (8 / 3 * 2 ^ k) = 1 := by
        rw [one_div, inv_pow]; field_simp
      refine le_of_mul_le_mul_left ?_ (show 0 < 3 / 8 * (1 / 2 : ℝ) ^ k by positivity)
      rw [h3]; exact h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
    have h4 : Real.log (8 / 3) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have h5 : (k : ℝ) * Real.log 2 ≤ k * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    linarith
  have hJ0 : 0 < J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  have hl1 : -1 ≤ lam - L := by
    have := hlin 0 hJ0; have := mul_nonneg hlam (hg 0); push_cast at *; linarith
  have hlw : w / 2 ≤ lam := by linarith
  refine ⟨?_, by linarith⟩
  by_contra hcon
  push Not at hcon
  set K1 : ℕ := ⌊w / 64⌋₊ with hK1
  have hK1a : (K1 : ℝ) ≤ w / 64 := Nat.floor_le (by positivity)
  have hK1b : w / 64 < K1 + 1 := Nat.lt_floor_add_one _
  have hk0K : k0 ≤ K1 := by
    have : (k0 : ℝ) < K1 + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hlow : ∀ i ∈ range (K1 - k0), w / 32 * (1 / (a0 * w / 2 + 1 + k0 + i)) ≤ E (k0 + i) + m * x (k0 + i) := fun i hi => by
    have hi' := mem_range.1 hi
    set k := k0 + i with hk
    have hkK : (k : ℝ) + 1 ≤ w / 64 := by
      have : k + 1 ≤ K1 := by omega
      exact le_trans (by exact_mod_cast this) hK1a
    have hkJ : k < J := by
      have : (k : ℝ) < J := by linarith
      exact_mod_cast this
    set h : ℝ := a0 + 2 * (k + 1) / w with hh
    have hhp : 0 < h := by positivity
    have hh1 : h ≤ 1 / 16 := by
      have : 2 * ((k : ℝ) + 1) / w ≤ 1 / 32 := by rw [div_le_iff₀ hwp]; linarith
      linarith
    have hgh : g k < h := by
      have h1 := hlin k hkJ
      have hlp : 0 < lam := by linarith
      have h2 : g k < (a0 * lam + (k + 1)) / lam := by rw [lt_div_iff₀ hlp]; linarith
      refine h2.trans_le ?_
      rw [add_div, mul_div_cancel_right₀ _ hlp.ne', hh]
      have h3 : ((k : ℝ) + 1) / lam ≤ 2 * (k + 1) / w := by
        rw [div_le_div_iff₀ hlp hwp]
        nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      linarith
    obtain ⟨l, hl1', hl2⟩ := dyad h hhp hh1
    have hlk : l ≤ k := by
      by_contra hc
      push Not at hc
      have h1 : (1 / 2 : ℝ) ^ l ≤ (1 / 2) ^ k0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : a0 ≤ h := by rw [hh]; have : 0 ≤ 2 * ((k : ℝ) + 1) / w := by positivity
                             linarith
      linarith
    have hEx : 1 / (16 * h) ≤ E k + m * x k := by
      by_contra hc
      push Not at hc
      have h1 : (1 / 2 : ℝ) ^ l * (E k + m * x k) ≤ 8 * h * (1 / (16 * h)) :=
        mul_le_mul hl2 hc.le (add_nonneg (hE k) (mul_nonneg (Nat.cast_nonneg _) (hx k))) (by positivity)
      have h2 : 8 * h * (1 / (16 * h)) = 1 / 2 := by field_simp; norm_num
      have := hgl k hkJ l hlk (h1.trans h2.le)
      linarith
    refine le_trans (le_of_eq ?_) hEx
    rw [hh, hk]; push_cast; field_simp; ring
  have hsum : ∑ i ∈ range (K1 - k0), (E (k0 + i) + m * x (k0 + i)) ≤ N + m := by
    have h1 : ∑ i ∈ range (K1 - k0), (E (k0 + i) + m * x (k0 + i)) ≤ ∑ k ∈ range K1, Zk k * (E k + m * x k) := by
      rw [← sum_Ico_eq_sum_range (fun k => E k + m * x k)]
      refine (sum_le_sum fun k _ => le_mul_of_one_le_left (add_nonneg (hE k) (mul_nonneg (Nat.cast_nonneg _) (hx k))) (Zk1 k)).trans
        (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (mem_Ico.1 hk).2) fun k _ _ => mul_nonneg (zero_le_one.trans (Zk1 k)) (add_nonneg (hE k) (mul_nonneg (Nat.cast_nonneg _) (hx k))))
    exact h1.trans (sum_le_hasSum _ (fun k _ => mul_nonneg (zero_le_one.trans (Zk1 k)) (add_nonneg (hE k) (mul_nonneg (Nat.cast_nonneg _) (hx k)))) hs)
  have hu : 0 < a0 * w / 2 + 1 + k0 := by positivity
  have hlog := logsum _ hu (K1 - k0)
  have h1 : T ≤ Real.log ((a0 * w / 2 + 1 + k0 + ((K1 - k0 : ℕ) : ℝ)) / (a0 * w / 2 + 1 + k0)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hu, Nat.cast_sub hk0K]
    have h2 : 1 + (k0 : ℝ) ≤ a0 * w / 2 := by rw [div_le_iff₀ ha0p] at hw1; linarith
    have h3 : Real.exp T * a0 = 1 / 64 := by rw [ha0, ← mul_div_assoc, ← Real.exp_add]; simp
    calc Real.exp T * (a0 * w / 2 + 1 + k0) ≤ Real.exp T * (a0 * w) := by gcongr; linarith
      _ = Real.exp T * a0 * w := by ring
      _ = w / 64 := by rw [h3]; ring
      _ ≤ _ := by have : 0 < a0 * w := by positivity
                  linarith
  have h2 := (sum_le_sum hlow).trans hsum
  rw [← mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans hlog) (show 0 ≤ w / 32 by positivity)
  rw [hT] at h3
  linarith
set_option maxHeartbeats 2000000 in
/-- main -/
theorem cY : ∃ c > 0, ∃ m0 : ℝ, ∀ (m : ℕ) (N M : ℝ) (x E g : ℕ → ℝ) (gT L lam : ℝ) (J : ℕ), m0 ≤ m → 0 ≤ N → N ≤ m → 2.7 * N ≤ N + m →
    0 < M → m ≤ 2 * M →
    (∀ k, 0 ≤ x k) → HasSum (fun k => Zk k * x k) 1 → (∀ k, 0 ≤ E k) → HasSum (fun k => Zk k * E k) N → 0 ≤ lam →
    (∀ k < J, x k = 3 / 8 * (1 / 2) ^ k * Real.exp (L - lam * (1 - g k))) →
    (∀ k, J ≤ k → x k = 3 / 8 * (1 / 2) ^ k * Real.exp (L - lam * (1 - gT))) →
    (∀ k, 0 ≤ g k ∧ g k ≤ 1) → gT ≤ 1 →
    (∀ k < J, ∀ n : ℕ, 0 < x k → g k ≤ n / ((m - 1 : ℕ) * x k) + 2 * (1 / 2) ^ n) →
    (∀ n : ℕ, 0 < x J → gT ≤ n ^ 2 / ((m - 1 : ℕ) * x J) + 8 * (1 / 2) ^ n) →
    (∀ k < J, ∀ l ≤ k, (1 / 2 : ℝ) ^ l * (E k + m * x k) ≤ 1 / 2 → 1 / 4 * (1 / 2 : ℝ) ^ l ≤ g k) →
    (∀ S : Finset ℕ, ∑ k ∈ S, (1 - Real.exp (-(E k + m * x k))) ≤ (N + m) / 512) →
    (∀ n W : ℕ, (m : ℝ) / 512 ≤ n * W + 2 * (1 / 2) ^ n * m + 2 * m * ∑' k, x (k + W)) →
    {k | 1 / M ≤ x k}.Finite → c * m ≤ ({k | 1 / M ≤ x k}.ncard : ℝ) := by
  classical
  obtain ⟨mW, hyW⟩ := yW
  obtain ⟨a0, ha0, mA, hyA⟩ := yA
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < a0 / 32 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  set Y0 : ℝ := max 1 (4 * (n + 1) ^ 2 / a0) with hY0
  have hY1 : 1 ≤ Y0 := le_max_left _ _
  have hY2 : 4 * ((n : ℝ) + 1) ^ 2 / a0 ≤ Y0 := le_max_right _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hY3 : ((n : ℝ) + 1) ^ 2 / Y0 ≤ a0 / 4 := by
    rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ ha0] at hY2; linarith
  have hlogt : ∀ᶠ t : ℝ in atTop, Real.log t ≤ a0 / 480000 * t := by
    have := Real.isLittleO_log_id_atTop.bound (show 0 < a0 / 480000 by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with t ht h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1), id, abs_of_pos (by linarith)] at ht
    exact ht
  obtain ⟨mL, hmL⟩ := eventually_atTop.1 hlogt
  refine ⟨1 / (16 * Y0), by positivity, max (max mW mA) (max mL (100 * Y0 + 2)), fun m N M x E g gT L lam J hm hN0 hN hN2 hM hmM hx hxs hE hEs hlam hlt hge hg hgT hgu hTu hgl hT hG hfin => ?_⟩
  have hx1 : ∀ k, x k ≤ 1 := fun k => (le_mul_of_one_le_left (hx k) (Zk1 k)).trans (le_hasSum hxs k fun i _ => mul_nonneg (zero_le_one.trans (Zk1 i)) (hx i))
  have hmL' := hmL m (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
  have hmY : 100 * Y0 + 2 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hmp : (0 : ℝ) < m := by linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    have : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
    push_cast [Nat.cast_sub this]; ring
  obtain ⟨hJ, hL⟩ := hyW m x g gT L lam J (((le_max_left _ _).trans (le_max_left _ _)).trans hm) hx hx1 hlam hlt hge (fun k => (hg k).2) hgT hG
  have hs : HasSum (fun k => Zk k * (E k + m * x k)) (N + m) := by
    have := hEs.add (hxs.mul_left (m : ℝ))
    rw [mul_one] at this
    exact (congrArg (HasSum · (N + m)) (funext fun k => by ring)).mpr this
  obtain ⟨hA, hlm⟩ := hyA m N x E g L lam J (((le_max_right _ _).trans (le_max_left _ _)).trans hm) hN hx hx1 hE hlam (fun k => (hg k).1) hs hlt hgl hJ hL
  have hlp : 0 < lam := lt_of_lt_of_le (by positivity) hlm
  have hcap : ∀ (k : ℕ) (γ : ℝ), x k = 3 / 8 * (1 / 2) ^ k * Real.exp (L - lam * (1 - γ)) →
      (0 < x k → γ ≤ (n + 1 : ℕ) ^ 2 / ((m - 1 : ℕ) * x k) + 8 * (1 / 2) ^ (n + 1)) → m * x k ≤ 2 * Y0 := fun k γ hk hγ => by
    by_contra hc
    push Not at hc
    have hxp : 0 < x k := by
      by_contra h0
      have : x k = 0 := le_antisymm (not_lt.1 h0) (hx k)
      rw [this] at hc; linarith
    have h1 : Y0 ≤ (m - 1 : ℕ) * x k := by rw [hm1, sub_mul]; linarith [hx1 k]
    have h2 : γ ≤ a0 / 2 := by
      refine (hγ hxp).trans ?_
      have h3 : ((n + 1 : ℕ) : ℝ) ^ 2 / ((m - 1 : ℕ) * x k) ≤ a0 / 4 := by
        refine le_trans ?_ hY3
        push_cast; gcongr
      rw [pow_succ (1 / 2 : ℝ) n]; linarith
    have h3 : 1 / (m : ℝ) ≤ x k := by rw [div_le_iff₀ hmp]; linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [hk, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)] at h4
    have h5 : Real.log (3 / 8) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have h6 : Real.log ((1 / 2 : ℝ) ^ k) ≤ 0 := Real.log_nonpos (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h7 : lam * γ ≤ lam * (a0 / 2) := by gcongr
    have h8 : a0 / 480000 * m ≤ a0 / 4 * lam := by nlinarith
    nlinarith [mul_pos ha0 hlp]
  have hcapJ : ∀ k < J, m * x k ≤ 2 * Y0 := fun k hk => hcap k (g k) (hlt k hk) fun hp => by
    refine (hgu k hk (n + 1) hp).trans ?_
    have h1 : (0 : ℝ) ≤ (m - 1 : ℕ) * x k := mul_nonneg (Nat.cast_nonneg _) (hx k)
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) ^ 2 := by push_cast; nlinarith
    have h3 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    gcongr <;> norm_num
  have hcapT : m * x J ≤ 2 * Y0 := hcap J gT (hge J le_rfl) (hTu (n + 1))
  set H := hfin.toFinset with hH
  have hHm : ∀ k, k ∈ H ↔ 1 / M ≤ x k := fun k => by rw [hH, Set.Finite.mem_toFinset]; rfl
  have hsx : Summable x := Summable.of_nonneg_of_le hx (fun k => le_mul_of_one_le_left (hx k) (Zk1 k)) hxs.summable
  have hpk : ∀ k, Zk k * (E k + m * x k) ≤ 34 * (1 - Real.exp (-(E k + m * x k))) + 8 / 7 * (Zk k * E k) + (if k ∈ H then 4 * Y0 else 0) + (if J ≤ k then 2 * m * x k else 0) := fun k => by
    have hz1 := Zk1 k; have hz2 := Zk2 k
    have hmx : 0 ≤ m * x k := mul_nonneg hmp.le (hx k)
    have hEk := hE k
    have hi1 : 0 ≤ (if k ∈ H then 4 * Y0 else 0) := by split_ifs <;> positivity
    have hi2 : 0 ≤ (if J ≤ k then 2 * m * x k else 0) := by split_ifs <;> linarith
    set t := E k + m * x k with ht
    have ht0 : 0 ≤ t := by linarith
    have he : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      have h1 : Real.exp (-t) ≤ 1 / (1 + t) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
      have h2 : t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
      linarith
    have he0 : 0 ≤ 1 - Real.exp (-t) := le_trans (by positivity) he
    have hzE : 0 ≤ Zk k * E k := by positivity
    by_cases h16 : t ≤ 16
    · have h1 : t / 17 ≤ t / (1 + t) := by gcongr; linarith
      have h3 : Zk k * t ≤ 2 * t := mul_le_mul_of_nonneg_right hz2 ht0
      linarith
    push Not at h16
    by_cases h2 : m * x k ≤ 2
    · have h3 : t ≤ 8 / 7 * E k := by linarith
      have h4 : Zk k * t ≤ Zk k * (8 / 7 * E k) := mul_le_mul_of_nonneg_left h3 (by linarith)
      linarith
    push Not at h2
    have hkH : k ∈ H := by
      rw [hHm, div_le_iff₀ hM]; nlinarith [hx k]
    rw [if_pos hkH]
    have h4 : Zk k * (m * x k) ≤ 2 * (m * x k) := mul_le_mul_of_nonneg_right hz2 hmx
    have h5 : Zk k * t = Zk k * E k + Zk k * (m * x k) := by rw [ht]; ring
    rcases lt_or_ge k J with hkJ | hkJ
    · have := hcapJ k hkJ
      linarith
    · rw [if_pos hkJ]
      linarith
  have htl : ∀ R : ℕ, ∑ k ∈ range R, (if J ≤ k then 2 * m * x k else 0) ≤ 8 * Y0 := fun R => by
    have h1 : ∑ k ∈ range R, (if J ≤ k then x k else 0) ≤ 2 * x J := by
      have hsi : Summable fun k => if J ≤ k then x k else 0 := Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact hx k; exact le_rfl]) (fun k => by split_ifs <;> [exact le_rfl; exact hx k]) hsx
      refine (hsi.sum_le_tsum _ fun k _ => by split_ifs <;> [exact hx k; exact le_rfl]).trans ?_
      rw [← hsi.sum_add_tsum_nat_add J, sum_eq_zero fun k hk => if_neg (by have := mem_range.1 hk; omega), zero_add]
      refine gtail (fun k => if J ≤ k then x k else 0) (x J) J (hx J) (fun k => by split_ifs <;> [exact hx k; exact le_rfl]) fun k => ?_
      simp only [if_pos (Nat.le_add_left J k)]
      rw [hge _ (Nat.le_add_left J k), hge J le_rfl, pow_add]
      exact le_of_eq (by ring)
    calc _ = 2 * m * ∑ k ∈ range R, (if J ≤ k then x k else 0) := by rw [mul_sum]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
      _ ≤ 2 * m * (2 * x J) := by gcongr
      _ ≤ _ := by linarith
  have htot : N + m ≤ 34 * ((N + m) / 512) + 8 / 7 * N + 4 * Y0 * H.card + 8 * Y0 := by
    refine hasSum_le_of_sum_le hs fun S => ?_
    obtain ⟨R, hR⟩ := S.exists_nat_subset_range
    refine (sum_le_sum_of_subset_of_nonneg hR fun k _ _ => mul_nonneg (zero_le_one.trans (Zk1 k)) (add_nonneg (hE k) (mul_nonneg hmp.le (hx k)))).trans ((sum_le_sum fun k _ => hpk k).trans ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have h1 := hT (range R)
    have h2 := sum_le_hasSum (range R) (fun k _ => mul_nonneg (zero_le_one.trans (Zk1 k)) (hE k)) hEs
    have h3 : ∑ k ∈ range R, (if k ∈ H then 4 * Y0 else 0) ≤ 4 * Y0 * H.card := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      exact fun k hk => (mem_filter.1 hk).2
    linarith [htl R]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  change 1 / (16 * Y0) * (m : ℝ) ≤ (H.card : ℝ)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
abbrev sr : Skeleton (Fin 2) := RigidSeriesWitness.skeleton
def yw : sr.ProdFun := fun R p => if R = 0 then 1 / 2 else if p = 0 then 1 / 4 else 3 / 4
theorem sr_g : sr.Productive := by
  have h1 : IsProductive sr 1 := IsProductive.step (show sr.Production 1 from (1 : Fin 2)) fun S hS => absurd ((by decide : ∀ U, sr.mult 1 1 U = 0) S) hS
  intro R
  fin_cases R
  · refine IsProductive.step (show sr.Production 0 from (1 : Fin 2)) fun S hS => ?_
    have : S = 1 := by by_contra h; exact hS (RigidSeriesWitness.mult_enter_ne S h)
    rw [this]; exact h1
  · exact h1
theorem yw_p : sr.IsPositiveLaw yw := fun R p => by unfold yw; split_ifs <;> norm_num
theorem yw_h : sr.IsProperLaw yw := ⟨fun R p => (yw_p R p).le, fun R => by
  change ∑ p : Fin 2, yw R p = 1
  rw [Fin.sum_univ_two]
  fin_cases R <;> norm_num [yw]⟩
theorem yw_s : sr.IsSubcriticalLaw yw := by
  refine Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (yw_p R p).le) (d := fun R => if R = 0 then 2 else 1) (fun R => by split_ifs <;> norm_num) fun R => ?_
  rw [Matrix.mulVec]
  simp only [dotProduct, Skeleton.meanMatrix_apply]
  rw [Fin.sum_univ_two]
  change (∑ p : Fin 2, _) * _ + (∑ p : Fin 2, _) * _ < _
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases R <;> norm_num [yw]
theorem sr_cyc : ¬ IsAcyclicBelow sr 0 := fun h => RigidSeriesWitness.not_isAcyclicComponent 0 (h 0 ((mem_downClosure sr 0 0).2 (Or.inl rfl)))
theorem yw_e0 : sr.discoveryExponent yw 0 = 0 := by
  refine RigidDiscoveryExponent.discoveryExponent_eq_zero yw_h yw_s
    (PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly (C := 1) ENNReal.one_ne_top 1 fun n => ?_)
  have h : DerivationSizeCount.exactCount sr 0 n = n - 1 := RigidSeriesWitness.ncard_setOf_nodeCount_eq n
  rw [h, one_mul, pow_one]
  exact_mod_cast (by omega : n - 1 ≤ n + 1)
def yP : ProbabilityMeasure (sr.Derivation 0) := A6.pm yw_h yw_s 0
abbrev Vd := Σ k, Fin (k + 1)
def ye : Vd ≃ sr.Derivation 0 := Equiv.ofBijective (fun p => RigidSeriesWitness.derivA (p.1 - p.2) p.2) ⟨fun ⟨k, l⟩ ⟨k', l'⟩ h => by
    obtain ⟨h1, h2⟩ := RigidSeriesWitness.derivA_injective h
    have h1' : k - l.val = k' - l'.val := h1
    have h2' : l.val = l'.val := h2
    have h3 : k = k' := by omega
    subst h3
    exact congrArg (Sigma.mk k) (Fin.ext h2'),
  fun τ => by
    obtain ⟨k, m, rfl⟩ := RigidSeriesWitness.exists_eq_derivA τ
    exact ⟨⟨k + m, ⟨m, by omega⟩⟩, by change RigidSeriesWitness.derivA (k + m - m) m = _; rw [Nat.add_sub_cancel]⟩⟩
theorem ye_n (p : Vd) : DerivationLaw.nodeCount (ye p) = p.1 + 2 := by
  refine (RigidSeriesWitness.nodeCount_derivA _ _).trans ?_
  omega
def wv (p : Vd) : ℝ := 3 / 8 * (1 / 2) ^ p.1 * (1 / 2) ^ (p.2 : ℕ)
theorem wv0 (p) : 0 < wv p := by unfold wv; positivity
theorem yP_t (p : Vd) : (yP : Measure (sr.Derivation 0)) {ye p} = ENNReal.ofReal (wv p) := by
  refine (RootConditioning.derivationMeasure_singleton sr yw_h yw_s _).trans (congrArg ENNReal.ofReal ?_)
  refine (RigidSeriesWitness.prob_derivA yw _ _).trans ?_
  have e : (1 / 2 : ℝ) ^ p.1 = (1 / 2) ^ (p.1 - (p.2 : ℕ)) * (1 / 2) ^ (p.2 : ℕ) := by rw [← pow_add]; congr 1; omega
  change (if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else _) ^ (p.1 - (p.2 : ℕ)) * _ * ((1 / 4 : ℝ) ^ (p.2 : ℕ) * (3 / 4)) = _
  rw [wv, if_pos rfl, e]
  rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
  change _ * (1 / 2 : ℝ) * _ = _
  ring
/-! generic -/
section
variable {T κ : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] (F : DrawFamily T κ)
def msR (τ : T) : ℝ := (F.missProb τ).toReal
omit [MeasurableSingletonClass T] [Countable T] in
theorem ms1 (τ : T) : F.missProb τ ≤ 1 := Finset.prod_le_one' fun _ _ => pow_le_one₀ zero_le tsub_le_self
omit [MeasurableSingletonClass T] [Countable T] in
theorem msR0 (τ) : 0 ≤ msR F τ := ENNReal.toReal_nonneg
omit [MeasurableSingletonClass T] [Countable T] in
theorem msR1 (τ) : msR F τ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ms1 F τ)
variable (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
include hF
omit [MeasurableSingletonClass T] [Countable T] in
theorem msRp (τ) : msR F τ = ∏ k ∈ F.stages, (1 - (F.law k {τ}).toReal) ^ F.count k := by
  rw [msR, DrawFamily.missProb_eq, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  have := hF k hk
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
omit [MeasurableSingletonClass T] [Countable T] in
theorem msU (τ) : msR F τ ≤ Real.exp (-hit F τ) := by
  rw [msRp F hF, hit, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun k hk => ?_) fun k hk => ?_
  · have := hF k hk
    exact pow_nonneg (sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))) _
  · have := hF k hk
    have h1 : (F.law k {τ}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(F.law k {τ}).toReal)]) _
omit [MeasurableSingletonClass T] [Countable T] in
theorem msL (τ) : 1 - hit F τ ≤ msR F τ := by
  have h := DrawFamily.one_sub_missProb_le F τ
  have hne : ∀ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} ≠ ⊤ := fun k hk => by
    have := hF k hk; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) h
  rw [ENNReal.toReal_sub_of_le (ms1 F τ) ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_sum hne] at h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
  change 1 - msR F τ ≤ hit F τ at h2
  linarith
theorem edR : HasSum (fun τ => 1 - msR F τ) F.expectedDistinct.toReal := by
  have h := (RepeatPenalty.summable_one_sub_missProb hF).hasSum
  have e : F.expectedDistinct.toReal = ∑' τ, (1 - (F.missProb τ).toReal) := by
    rw [DrawFamily.expectedDistinct_eq, ENNReal.tsum_toReal_eq fun τ => ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self]
    exact tsum_congr fun τ => by rw [ENNReal.toReal_sub_of_le (ms1 F τ) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [e]; exact h
end
/-- one minus the staleness of a class is the average freshness -/
theorem stA {T κ ι : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] (P : Measure T) [IsProbabilityMeasure P] (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) (c : ι) (μ : T → ℝ) (h0 : ∀ τ, 0 ≤ μ τ) (h1 : ∀ τ, μ τ ≤ 1)
    (hg : ∀ τ, R.grad F m τ (Q {τ}).toReal = 1 - μ τ) (hc : 0 < (P (cls ⁻¹' {c})).toReal) (hm : MeasurableSet (cls ⁻¹' {c})) :
    (Ramp.staleness P cls R F Q m c).toReal ≤ 1 ∧
    HasSum ((cls ⁻¹' {c}).indicator fun τ => (P {τ}).toReal) (P (cls ⁻¹' {c})).toReal ∧
    HasSum ((cls ⁻¹' {c}).indicator fun τ => (P {τ}).toReal * μ τ) ((P (cls ⁻¹' {c})).toReal * (1 - (Ramp.staleness P cls R F Q m c).toReal)) := by
  classical
  set A := cls ⁻¹' {c} with hA
  set p := (P A).toReal with hp
  have hP : HasSum (A.indicator fun τ => (P {τ}).toReal) p := by
    have h := Measure.tsum_indicator_apply_singleton P A hm
    have h2 := ENNReal.hasSum_toReal (f := A.indicator fun τ => P {τ}) (by rw [h]; exact measure_ne_top _ _)
    rw [← ENNReal.tsum_toReal_eq (f := A.indicator fun τ => P {τ}) (fun τ => ne_top_of_le_ne_top (measure_ne_top P {τ}) (Set.indicator_le_self _ _ _)), h] at h2
    refine (congrArg (HasSum · p) (funext fun τ => ?_)).mpr h2
    by_cases h : τ ∈ A <;> simp [h]
  have hs2 : Summable (A.indicator fun τ => (P {τ}).toReal * μ τ) := by
    refine Summable.of_nonneg_of_le (fun τ => ?_) (fun τ => ?_) hP.summable
    · by_cases h : τ ∈ A <;> simp [h, mul_nonneg ENNReal.toReal_nonneg (h0 τ)]
    · by_cases h : τ ∈ A <;> simp [h, mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 τ)]
  have hst : (Ramp.staleness P cls R F Q m c).toReal = p⁻¹ * ∑' τ, (A.indicator (fun τ => (P {τ}).toReal) τ - A.indicator (fun τ => (P {τ}).toReal * μ τ) τ) := by
    rw [Ramp.staleness, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq]
    · congr 1
      refine tsum_congr fun τ => ?_
      by_cases h : τ ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, hg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [h1 τ])]; ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
    · exact fun τ => ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top P {τ}) ENNReal.ofReal_ne_top) (Set.indicator_le_self _ _ _)
  rw [(hP.sub hs2.hasSum).tsum_eq] at hst
  have h3 : 0 ≤ ∑' τ, A.indicator (fun τ => (P {τ}).toReal * μ τ) τ := tsum_nonneg fun τ => by
    by_cases h : τ ∈ A <;> simp [h, mul_nonneg ENNReal.toReal_nonneg (h0 τ)]
  refine ⟨?_, hP, ?_⟩
  · rw [hst, inv_mul_le_iff₀ hc]; linarith
  · have : p * (1 - (Ramp.staleness P cls R F Q m c).toReal) = ∑' τ, A.indicator (fun τ => (P {τ}).toReal * μ τ) τ := by
      rw [hst]; field_simp; ring
    rw [this]; exact hs2.hasSum
/-- dyadic sums with a cap -/
theorem dcap (n R : ℕ) (y s : ℝ) (hy : 0 ≤ y) (hs : 0 ≤ s) (a : ℕ → ℝ) (h1 : ∀ l, a l ≤ y) (h2 : ∀ l, a l ≤ s * (1 / 2) ^ l) :
    ∑ l ∈ Finset.range R, a l ≤ n * y + 2 * (1 / 2) ^ n * s := by
  have hk : ∀ l, a l ≤ (if l < n then y else 0) + (if n ≤ l then s * (1 / 2) ^ l else 0) := fun l => by
    rcases lt_or_ge l n with h | h
    · rw [if_pos h, if_neg (by omega), add_zero]; exact h1 l
    · rw [if_neg (by omega), if_pos h, zero_add]; exact h2 l
  refine (Finset.sum_le_sum fun l _ => hk l).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hy
    have : (Finset.filter (· < n) (Finset.range R)).card ≤ (Finset.range n).card := Finset.card_le_card fun l hl => Finset.mem_range.2 (Finset.mem_filter.1 hl).2
    rw [Finset.card_range] at this; exact_mod_cast this
  · have h3 : ∀ R, ∑ l ∈ Finset.range R, (if n ≤ l then s * (1 / 2 : ℝ) ^ l else 0) ≤ 2 * (1 / 2) ^ n * s - (if n ≤ R then 2 * (1 / 2) ^ R * s else 0) := fun R => by
      induction R with
      | zero => split_ifs with h
                · obtain rfl := Nat.le_zero.1 h; simp
                · simp; positivity
      | succ R ih =>
        rw [Finset.sum_range_succ]
        rcases lt_trichotomy (R + 1) n with h | h | h
        · rw [if_neg (by omega)] at ih ⊢; rw [if_neg (by omega)]; linarith
        · rw [if_neg (by omega), if_pos (by omega), ← h, Finset.sum_eq_zero fun l hl => if_neg (by have := Finset.mem_range.1 hl; omega)]; linarith
        · rw [if_pos (by omega)] at ih ⊢; rw [if_pos (by omega)]
          rw [pow_succ]; linarith
    refine (h3 R).trans ?_
    have : 0 ≤ (if n ≤ R then 2 * (1 / 2 : ℝ) ^ R * s else 0) := by split_ifs <;> positivity
    linarith
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
abbrev yR : RepeatMeasure (sr.Derivation 0) := Ramp.exactMeasure
abbrev lwy : ℕ → ProbabilityMeasure (sr.Derivation 0) := CappedRamp.stageLaws CappedRamp.RatioCap.size yP DerivationLaw.nodeCount yR (511/512) 1 checkpoints
abbrev hyF (j : ℕ) : DrawFamily (sr.Derivation 0) (Fin j) := StageClock.earlierStages checkpoints lwy j
theorem hyFp (j : ℕ) : ∀ k ∈ (hyF j).stages, IsProbabilityMeasure ((hyF j).law k) := fun k _ => (lwy k).2
theorem stgy (j : ℕ) : ∃ (J : ℕ) (lam : ℝ≥0), 1 ≤ J ∧ lwy j = Ramp.truncatedProjection yP DerivationLaw.nodeCount (J : ℕ∞) yR (hyF j) (mm j) lam ∧
    yR.reading (hyF j) (lwy j) (mm j) ≤ 511/512 ∧ (0 < lam → yR.reading (hyF j) (lwy j) (mm j) = 511/512) := by
  have hδ : (0:ℝ) < 511/512 := by norm_num
  have hq := fun i => ratioCap_stageLaws_qualifying_of_derivations sr_g yw_h yw_p yw_s CappedRamp.RatioCap.size yP rfl yR sr_cyc ck hδ one_pos i
  have hs := (CappedRamp.truncationLevel_spec _ _ _ _ _ _ _ _ (hq j)).1
  set J := CappedRamp.truncationLevel CappedRamp.RatioCap.size yP DerivationLaw.nodeCount yR (511/512) 1 (hyF j) (mm j) with hJ
  have e : lwy j = Ramp.truncatedProjection yP DerivationLaw.nodeCount (J : ℕ∞) yR (hyF j) (mm j)
      (Ramp.leastStrength yP DerivationLaw.nodeCount (J : ℕ∞) yR (hyF j) (mm j) (511/512)).toNNReal := by
    rw [lwy, CappedRamp.stageLaws_eq, CappedRamp.stageLawStep_of_exists _ _ _ _ _ _ _ _ (hq j)]
  refine ⟨J, (Ramp.leastStrength yP DerivationLaw.nodeCount (J : ℕ∞) yR (hyF j) (mm j) (511/512)).toNNReal, hs.1, e, ?_, fun h => ?_⟩
  · rw [e]; exact (Ramp.isLeast_leastStrength _ _ _ yR (hyFp j) (mm1 j) hs.2.2.1).1
  · rw [e]; exact Ramp.reading_truncatedProjection_eq_of_leastStrength_pos _ _ _ yR (hyFp j) (mm1 j) hs.2.2.1 (ENNReal.toNNReal_pos_iff.1 h).1
def qy (j : ℕ) (p : Vd) : ℝ := ((lwy j : Measure (sr.Derivation 0)) {ye p}).toReal
def my (j : ℕ) (p : Vd) : ℝ := msR (hyF j) (ye p) * (1 - qy j p) ^ (mm j - 1)
def gy (j k : ℕ) : ℝ := (∑ l : Fin (k + 1), (1 / 2) ^ (l : ℕ) * my j ⟨k, l⟩) / Zk k
def xy (j k : ℕ) : ℝ := qy j ⟨k, 0⟩
theorem qy0 (j p) : 0 ≤ qy j p := ENNReal.toReal_nonneg
theorem qy1 (j p) : qy j p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
theorem my0 (j p) : 0 ≤ my j p := mul_nonneg (msR0 _ _) (pow_nonneg (sub_nonneg.2 (qy1 j p)) _)
theorem my1 (j p) : my j p ≤ 1 := mul_le_one₀ (msR1 _ _) (pow_nonneg (sub_nonneg.2 (qy1 j p)) _) (pow_le_one₀ (sub_nonneg.2 (qy1 j p)) (by linarith [qy0 j p]))
theorem Zkf (k : ℕ) : ∑ l : Fin (k + 1), (1 / 2 : ℝ) ^ (l : ℕ) = Zk k := Fin.sum_univ_eq_sum_range (fun l => (1 / 2 : ℝ) ^ l) (k + 1)
theorem hsk (k : ℕ) (f : Vd → ℝ) : HasSum (fun p : Vd => if p.1 = k then f p else 0) (∑ l : Fin (k + 1), f ⟨k, l⟩) := by
  refine (Function.Injective.hasSum_iff (g := fun l : Fin (k + 1) => (⟨k, l⟩ : Vd)) (fun a b h => eq_of_heq (Sigma.mk.inj h).2) fun p hp => ?_).1 ?_
  · exact if_neg fun h => hp (by obtain ⟨k', l⟩ := p; cases h; exact ⟨l, rfl⟩)
  · exact (congrArg (HasSum · _) (funext fun l => if_pos rfl)).mpr (hasSum_fintype _)
theorem trcy {J k : ℕ} (h : k + 2 < J) (p : Vd) : truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (ye p) = ((k + 2 : ℕ) : ℕ∞) ↔ p.1 = k := by
  rw [truncatedSize, ye_n, mnc]; omega
theorem trty {J : ℕ} (p : Vd) : truncatedSize DerivationLaw.nodeCount (J : ℕ∞) (ye p) = (J : ℕ∞) ↔ J ≤ p.1 + 2 := by
  rw [truncatedSize, ye_n, mnc]; omega
theorem emul (a y : ℝ) (hy : 0 < y) : a * Real.exp (-(a * y)) ≤ 1 / y := by
  rw [le_div_iff₀ hy]
  have h := Real.add_one_le_exp (a * y)
  have h2 : a * Real.exp (-(a * y)) * y = (a * y) * Real.exp (-(a * y)) := by ring
  rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith
theorem myU (j p) : my j p ≤ Real.exp (-(qy j p * ((mm j - 1 : ℕ) : ℝ))) := by
  refine (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.2 (qy1 j p)) _) (msR1 _ _)).trans ?_
  rw [show -(qy j p * ((mm j - 1 : ℕ) : ℝ)) = ((mm j - 1 : ℕ) : ℝ) * (-qy j p) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.2 (qy1 j p)) (by linarith [Real.add_one_le_exp (-qy j p)]) _
/-- the ramp equation of a stage, by size -/
theorem reqy (j J : ℕ) (lam : ℝ≥0)
    (e : lwy j = Ramp.truncatedProjection yP DerivationLaw.nodeCount (J : ℕ∞) yR (hyF j) (mm j) lam) :
    ∃ (L gT : ℝ), gT ≤ 1 ∧
      HasSum (fun p : Vd => if J ≤ p.1 + 2 then wv p * my j p else 0) ((∑' p : Vd, if J ≤ p.1 + 2 then wv p else 0) * gT) ∧
      (∀ p : Vd, p.1 + 2 < J → qy j p = wv p * Real.exp (L - lam * (1 - gy j p.1))) ∧
      (∀ p : Vd, J ≤ p.1 + 2 → qy j p = wv p * Real.exp (L - lam * (1 - gT))) := by
  classical
  obtain ⟨Z, hZ, hZ1, h1, -⟩ := Ramp.exists_normalizer_truncatedProjection yP DerivationLaw.nodeCount yR (hyFp j) (mm1 j) lam J
  rw [← e] at h1
  set cls := truncatedSize (DerivationLaw.nodeCount : sr.Derivation 0 → ℕ) (J : ℕ∞) with hcls
  set st := Ramp.staleness (yP : Measure (sr.Derivation 0)) cls yR (hyF j) (lwy j) (mm j) with hst
  have hw : ∀ p, ((yP : Measure (sr.Derivation 0)) {ye p}).toReal = wv p := fun p => by rw [yP_t, ENNReal.toReal_ofReal (wv0 p).le]
  have hform : ∀ p, qy j p = wv p * Real.exp (Real.log Z⁻¹ - lam * (st (cls (ye p))).toReal) := fun p => by
    rw [qy, h1, hw, sub_eq_add_neg, Real.exp_add, Real.exp_log (inv_pos.2 hZ)]
    ring
  set μ : sr.Derivation 0 → ℝ := fun τ => my j (ye.symm τ) with hμ
  have hg : ∀ τ, yR.grad (hyF j) (mm j) τ ((lwy j : Measure (sr.Derivation 0)) {τ}).toReal = 1 - μ τ := fun τ => by
    obtain ⟨p, rfl⟩ := ye.surjective τ
    rw [Ramp.grad_exactMeasure, hμ]; simp only [Equiv.symm_apply_apply]; rfl
  have key : ∀ c, 0 < ((yP : Measure (sr.Derivation 0)) (cls ⁻¹' {c})).toReal → (st c).toReal ≤ 1 ∧
      HasSum (fun p : Vd => if cls (ye p) = c then wv p else 0) ((yP : Measure (sr.Derivation 0)) (cls ⁻¹' {c})).toReal ∧
      HasSum (fun p : Vd => if cls (ye p) = c then wv p * my j p else 0) (((yP : Measure (sr.Derivation 0)) (cls ⁻¹' {c})).toReal * (1 - (st c).toReal)) := fun c hc => by
    obtain ⟨k1, k2, k3⟩ := stA (yP : Measure (sr.Derivation 0)) cls yR (hyF j) (lwy j) (mm j) c μ (fun τ => my0 _ _) (fun τ => my1 _ _) hg hc MeasurableSet.of_discrete
    refine ⟨k1, (congrArg (HasSum · _) (funext fun p => ?_)).mpr (ye.hasSum_iff.2 k2), (congrArg (HasSum · _) (funext fun p => ?_)).mpr (ye.hasSum_iff.2 k3)⟩
    · simp only [Function.comp, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hw]
    · simp only [Function.comp, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hw, hμ, Equiv.symm_apply_apply]
  have hposc : ∀ c p, cls (ye p) = c → 0 < ((yP : Measure (sr.Derivation 0)) (cls ⁻¹' {c})).toReal := fun c p h => by
    refine lt_of_lt_of_le (hw p ▸ wv0 p) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    exact Set.singleton_subset_iff.2 h
  have hTc : cls (ye ⟨J, 0⟩) = (J : ℕ∞) := (trty _).2 (by change J ≤ J + 2; omega)
  obtain ⟨t1, t2, t3⟩ := key _ (hposc _ _ hTc)
  refine ⟨Real.log Z⁻¹, 1 - (st (J : ℕ∞)).toReal, by linarith [(ENNReal.toReal_nonneg : 0 ≤ (st (J : ℕ∞)).toReal)], ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have e1 : ∀ f : Vd → ℝ, (fun p : Vd => if cls (ye p) = (J : ℕ∞) then f p else 0) = fun p : Vd => if J ≤ p.1 + 2 then f p else 0 := fun f =>
      funext fun p => if_congr (trty p) rfl rfl
    rw [e1] at t2 t3
    rw [t2.tsum_eq]; exact t3
  · have hc : cls (ye p) = ((p.1 + 2 : ℕ) : ℕ∞) := (trcy hp p).2 rfl
    obtain ⟨-, k2, k3⟩ := key _ (hposc _ _ hc)
    have e1 : ∀ f : Vd → ℝ, (fun q : Vd => if cls (ye q) = ((p.1 + 2 : ℕ) : ℕ∞) then f q else 0) = fun q : Vd => if q.1 = p.1 then f q else 0 := fun f =>
      funext fun q => if_congr (trcy hp q) rfl rfl
    rw [e1] at k2 k3
    have h2 := k2.unique (hsk p.1 _)
    have h3 := k3.unique (hsk p.1 _)
    rw [h2] at h3
    have hz : 0 < Zk p.1 := by linarith [Zk1 p.1]
    have e2 : ∑ l : Fin (p.1 + 1), wv ⟨p.1, l⟩ = 3 / 8 * (1 / 2) ^ p.1 * Zk p.1 := by rw [← Zkf, Finset.mul_sum]; rfl
    have e3 : ∑ l : Fin (p.1 + 1), wv ⟨p.1, l⟩ * my j ⟨p.1, l⟩ = 3 / 8 * (1 / 2) ^ p.1 * (gy j p.1 * Zk p.1) := by
      rw [gy, div_mul_cancel₀ _ hz.ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [wv]; ring
    rw [e2, e3] at h3
    have h4 : 1 - (st ((p.1 + 2 : ℕ) : ℕ∞)).toReal = gy j p.1 := by
      have h5 : (3 / 8 * (1 / 2 : ℝ) ^ p.1 * Zk p.1) ≠ 0 := by positivity
      refine mul_left_cancel₀ h5 (h3.trans ?_)
      ring
    rw [hform, hc, ← h4, sub_sub_cancel]
  · rw [hform, show cls (ye p) = (J : ℕ∞) from (trty p).2 hp, sub_sub_cancel]
theorem qcy (j : ℕ) (p : Vd) : qy j p = (1 / 2) ^ (p.2 : ℕ) * xy j p.1 := by
  obtain ⟨J, lam, -, e, -⟩ := stgy j
  obtain ⟨L, gT, -, -, h1, h2⟩ := reqy j J lam e
  rcases lt_or_ge (p.1 + 2) J with h | h
  · rw [xy, h1 p h, h1 ⟨p.1, 0⟩ h, wv, wv]; simp only [Fin.val_zero, pow_zero]; ring
  · rw [xy, h2 p h, h2 ⟨p.1, 0⟩ h, wv, wv]; simp only [Fin.val_zero, pow_zero]; ring
theorem xy0 (j k) : 0 ≤ xy j k := qy0 _ _
theorem xy1 (j k) : xy j k ≤ 1 := qy1 _ _
def Ey (j k : ℕ) : ℝ := hit (hyF j) (ye ⟨k, 0⟩)
theorem Ey0 (j k) : 0 ≤ Ey j k := hit0 _ _
theorem ecy (j : ℕ) (p : Vd) : hit (hyF j) (ye p) = (1 / 2) ^ (p.2 : ℕ) * Ey j p.1 := by
  rw [Ey, hit, hit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := qcy i p
  change _ * qy i p = _ * (_ * qy i ⟨p.1, 0⟩)
  rw [h1, xy]; ring
theorem sgz {f : Vd → ℝ} {S : ℝ} (h : HasSum f S) (c : ℕ → ℝ) (hc : ∀ p, f p = (1 / 2) ^ (p.2 : ℕ) * c p.1) : HasSum (fun k => Zk k * c k) S := by
  have h2 := h.sigma fun k => hasSum_fintype _
  refine (congrArg (HasSum · S) (funext fun k => ?_)).mpr h2
  rw [← Zkf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => (hc ⟨k, l⟩).symm
theorem hsqy (j : ℕ) : HasSum (qy j) 1 := by
  have h := hsQ (lwy j : Measure (sr.Derivation 0))
  exact (ye.hasSum_iff (f := fun τ => ((lwy j : Measure (sr.Derivation 0)) {τ}).toReal)).2 h
theorem hsxy (j : ℕ) : HasSum (fun k => Zk k * xy j k) 1 := sgz (hsqy j) _ (qcy j)
theorem hdy (j : ℕ) (hj : 1 ≤ j) : (hyF j).drawCount = checkpoints j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact StageClock.drawCount_earlierStages_succ ck _ i
theorem hsEy (j : ℕ) (hj : 1 ≤ j) : HasSum (fun k => Zk k * Ey j k) (checkpoints j) := by
  have h := hitS (hyF j) (hyFp j)
  rw [hdy j hj] at h
  exact sgz ((ye.hasSum_iff (f := hit (hyF j))).2 h) _ (ecy j)
/-- discoveries -/
def Dy (j : ℕ) : ℝ := (hyF j).expectedDistinct.toReal
abbrev xF (j : ℕ) := (hyF j).extend (lwy j : Measure (sr.Derivation 0)) (mm j)
theorem xFp (j : ℕ) : ∀ k ∈ (xF j).stages, IsProbabilityMeasure ((xF j).law k) := RepeatPenalty.isProbabilityMeasure_extend_law (hyFp j) (mm j)
theorem Dy1 (j : ℕ) : Dy (j + 1) = (xF j).expectedDistinct.toReal := by
  have h := Ramp.total_earlierStages_succ_eq ck yR lwy j
  have hN : (0 : ℝ) < checkpoints (j + 1) := by exact_mod_cast ck.one_le (j + 1)
  have hdc : (xF j).drawCount = checkpoints (j + 1) := StageClock.drawCount_extend_earlierStages checkpoints lwy j
  rw [Ramp.total_exactMeasure, Ramp.reading_exactMeasure _ _ (by have := mm1 j; change mm j + _ ≠ 0; omega), DrawFamily.repeatFraction_eq] at h
  change ((hyF (j + 1)).drawCount : ℝ) - Dy (j + 1) = _ * (1 - (xF j).expectedDistinct.toReal / ((xF j).drawCount : ℝ)) at h
  rw [hdc, hdy _ (by omega), mul_sub, mul_div_cancel₀ _ hN.ne'] at h
  linarith
theorem rdy (j : ℕ) : yR.reading (hyF j) (lwy j) (mm j) = 1 - Dy (j + 1) / checkpoints (j + 1) := by
  have hdc : (xF j).drawCount = checkpoints (j + 1) := StageClock.drawCount_extend_earlierStages checkpoints lwy j
  rw [Ramp.reading_exactMeasure _ _ (by have := mm1 j; omega), DrawFamily.repeatFraction_eq, Dy1, ← hdc]
theorem msx (j : ℕ) (p : Vd) : msR (xF j) (ye p) = (1 - qy j p) ^ mm j * msR (hyF j) (ye p) := by
  rw [msR, DrawFamily.missProb_extend, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
theorem gainy (j n W : ℕ) : Dy (j + 1) - Dy j ≤ n * W + 2 * (1 / 2) ^ n * mm j + 2 * mm j * ∑' k, xy j (k + W) := by
  have h1 := (ye.hasSum_iff (f := fun τ => 1 - msR (xF j) τ)).2 (edR (xF j) (xFp j))
  have h2 := (ye.hasSum_iff (f := fun τ => 1 - msR (hyF j) τ)).2 (edR (hyF j) (hyFp j))
  rw [← Dy1] at h1
  have h3 := (h1.sub h2).sigma fun k => hasSum_fintype _
  change HasSum _ (Dy (j + 1) - Dy j) at h3
  set c : ℕ → ℝ := fun k => ∑ l : Fin (k + 1), (1 - msR (xF j) (ye ⟨k, l⟩) - (1 - msR (hyF j) (ye ⟨k, l⟩))) with hc
  replace h3 : HasSum c (Dy (j + 1) - Dy j) := h3
  have hm0 : (0 : ℝ) ≤ mm j := Nat.cast_nonneg _
  have hcb : ∀ n k : ℕ, c k ≤ n * 1 + 2 * (1 / 2) ^ n * (mm j * xy j k) := fun n k => by
    have h4 := dcap n (k + 1) 1 (mm j * xy j k) zero_le_one (mul_nonneg hm0 (xy0 j k)) (fun l => min 1 (mm j * xy j k * (1 / 2) ^ l)) (fun l => min_le_left _ _) fun l => min_le_right _ _
    refine le_trans ?_ h4
    rw [← Fin.sum_univ_eq_sum_range (fun l => min 1 (mm j * xy j k * (1 / 2 : ℝ) ^ l)) (k + 1)]
    refine Finset.sum_le_sum fun l _ => ?_
    have hq0 := qy0 j ⟨k, l⟩; have hq1 := qy1 j ⟨k, l⟩
    have hs0 := msR0 (hyF j) (ye ⟨k, l⟩); have hs1 := msR1 (hyF j) (ye ⟨k, l⟩)
    rw [msx]
    have hb := one_add_mul_le_pow (show -2 ≤ -qy j ⟨k, l⟩ by linarith) (mm j)
    rw [← sub_eq_add_neg] at hb
    have hp0 : 0 ≤ (1 - qy j ⟨k, l⟩) ^ mm j := pow_nonneg (by linarith) _
    have hp1 : (1 - qy j ⟨k, l⟩) ^ mm j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    refine le_min (by nlinarith) ?_
    have hq := qcy j ⟨k, l⟩
    have h5 : mm j * xy j k * (1 / 2) ^ (l : ℕ) = mm j * qy j ⟨k, l⟩ := by rw [hq]; ring
    rw [h5]
    nlinarith [mul_nonneg hm0 hq0]
  have hsx : Summable (xy j) := Summable.of_nonneg_of_le (xy0 j) (fun k => le_mul_of_one_le_left (xy0 j k) (Zk1 k)) (hsxy j).summable
  have hsx1 : ∀ S : Finset ℕ, ∑ k ∈ S, xy j k ≤ 1 := fun S => (Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (xy0 j k) (Zk1 k)).trans
    (sum_le_hasSum S (fun k _ => mul_nonneg (by linarith [Zk1 k]) (xy0 j k)) (hsxy j))
  rw [← h3.tsum_eq, ← h3.summable.sum_add_tsum_nat_add W]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun k _ => hcb n k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h6 : 2 * (1 / 2 : ℝ) ^ n * (mm j * ∑ k ∈ Finset.range W, xy j k) ≤ 2 * (1 / 2) ^ n * (mm j * 1) := by gcongr; exact hsx1 _
    linarith
  · rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff W).2 h3.summable) (((summable_nat_add_iff W).2 hsx).mul_left _)
    have := hcb 0 (k + W)
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one] at this
    linarith
end
noncomputable section
open HY.Store PricedGrammars PricedGrammars.Condensation MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Skeleton Occupancy ClassInvariantLaw
theorem cap1 (j : ℕ) (hm : 2 ≤ mm j) (p : Vd) (b x : ℝ) (hx : 0 < x) (hq : qy j p = b * x) : b * my j p ≤ 1 / (((mm j - 1 : ℕ) : ℝ) * x) := by
  have hy : 0 < ((mm j - 1 : ℕ) : ℝ) * x := mul_pos (by exact_mod_cast (by omega : 0 < mm j - 1)) hx
  have hb : 0 ≤ b := by have := qy0 j p; rw [hq] at this; exact nonneg_of_mul_nonneg_left this hx
  refine le_trans (mul_le_mul_of_nonneg_left (myU j p) hb) ?_
  rw [show -(qy j p * ((mm j - 1 : ℕ) : ℝ)) = -(b * (((mm j - 1 : ℕ) : ℝ) * x)) by rw [hq]; ring]
  exact emul b _ hy
theorem gyU (j k n : ℕ) (hm : 2 ≤ mm j) (hx : 0 < xy j k) : gy j k ≤ n / (((mm j - 1 : ℕ) : ℝ) * xy j k) + 2 * (1 / 2) ^ n := by
  have hy : 0 < ((mm j - 1 : ℕ) : ℝ) * xy j k := mul_pos (by exact_mod_cast (by omega : 0 < mm j - 1)) hx
  have h1 : ∑ l : Fin (k + 1), (1 / 2 : ℝ) ^ (l : ℕ) * my j ⟨k, l⟩ ≤ n * (1 / (((mm j - 1 : ℕ) : ℝ) * xy j k)) + 2 * (1 / 2) ^ n * 1 := by
    refine le_trans ?_ (dcap n (k + 1) (1 / (((mm j - 1 : ℕ) : ℝ) * xy j k)) 1 (by positivity) zero_le_one (fun l => min (1 / (((mm j - 1 : ℕ) : ℝ) * xy j k)) (1 * (1 / 2) ^ l)) (fun _ => min_le_left _ _) fun _ => min_le_right _ _)
    rw [← Fin.sum_univ_eq_sum_range (fun l => min (1 / (((mm j - 1 : ℕ) : ℝ) * xy j k)) (1 * (1 / 2 : ℝ) ^ l)) (k + 1)]
    refine Finset.sum_le_sum fun l _ => le_min (cap1 j hm ⟨k, l⟩ _ _ hx (qcy j ⟨k, l⟩)) ?_
    rw [one_mul]; exact mul_le_of_le_one_right (by positivity) (my1 _ _)
  rw [gy]
  refine (div_le_self (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (my0 _ _)) (Zk1 k)).trans (h1.trans (le_of_eq ?_))
  ring
theorem gyL (j k l : ℕ) (hl : l ≤ k) (h : (1 / 2 : ℝ) ^ l * (Ey j k + mm j * xy j k) ≤ 1 / 2) : 1 / 4 * (1 / 2 : ℝ) ^ l ≤ gy j k := by
  set p : Vd := ⟨k, ⟨l, by omega⟩⟩ with hp
  have hq : qy j p = (1 / 2) ^ l * xy j k := qcy j p
  have hE : hit (hyF j) (ye p) = (1 / 2) ^ l * Ey j k := ecy j p
  have hq0 := qy0 j p; have hq1 := qy1 j p
  have h1 := msL (hyF j) (hyFp j) (ye p)
  have hb := one_add_mul_le_pow (show -2 ≤ -qy j p by linarith) (mm j)
  rw [← sub_eq_add_neg] at hb
  have h2 : (1 - qy j p) ^ mm j ≤ (1 - qy j p) ^ (mm j - 1) := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
  have h3 : (1 - qy j p) ^ (mm j - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h4 : 1 / 2 ≤ my j p := by
    rw [hE] at h1
    have h5 : msR (hyF j) (ye p) * (1 - (1 - qy j p) ^ (mm j - 1)) ≤ 1 * (1 - (1 - qy j p) ^ (mm j - 1)) :=
      mul_le_mul_of_nonneg_right (msR1 _ _) (by linarith)
    have h6 : (mm j : ℝ) * qy j p = (1 / 2) ^ l * (mm j * xy j k) := by rw [hq]; ring
    rw [my]
    linarith
  have hz := Zk2 k; have hz1 := Zk1 k
  rw [gy, le_div_iff₀ (by linarith)]
  have h7 : (1 / 2 : ℝ) ^ l * my j p ≤ ∑ l : Fin (k + 1), (1 / 2 : ℝ) ^ (l : ℕ) * my j ⟨k, l⟩ :=
    Finset.single_le_sum (f := fun l : Fin (k + 1) => (1 / 2 : ℝ) ^ (l : ℕ) * my j ⟨k, l⟩) (fun l _ => mul_nonneg (by positivity) (my0 _ _)) (Finset.mem_univ (⟨l, by omega⟩ : Fin (k + 1)))
  refine le_trans ?_ h7
  have h8 : (0:ℝ) < (1 / 2) ^ l := by positivity
  nlinarith
theorem gy01 (j k : ℕ) : 0 ≤ gy j k ∧ gy j k ≤ 1 := by
  have hz : 0 < Zk k := by linarith [Zk1 k]
  refine ⟨div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (my0 _ _)) hz.le, ?_⟩
  rw [gy, div_le_one hz, ← Zkf]
  exact Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (by positivity) (my1 _ _)
theorem gtU (j J n : ℕ) (gT D : ℝ) (hJ : 1 ≤ J) (hm : 2 ≤ mm j)
    (h1 : HasSum (fun p : Vd => if J ≤ p.1 + 2 then wv p * my j p else 0) ((∑' p : Vd, if J ≤ p.1 + 2 then wv p else 0) * gT))
    (h2 : ∀ p : Vd, J ≤ p.1 + 2 → qy j p = wv p * D) (hx : 0 < xy j (J - 2)) :
    gT ≤ n ^ 2 / (((mm j - 1 : ℕ) : ℝ) * xy j (J - 2)) + 8 * (1 / 2) ^ n := by
  classical
  set K := J - 2 with hK
  have hc : ∀ k, J ≤ k + 2 ↔ K ≤ k := fun k => by omega
  set y := ((mm j - 1 : ℕ) : ℝ) * xy j K with hy
  have hyp : 0 < y := mul_pos (by exact_mod_cast (by omega : 0 < mm j - 1)) hx
  have hw : Summable wv := by
    have h := hsQ (yP : Measure (sr.Derivation 0))
    refine ((ye.hasSum_iff (f := fun τ => ((yP : Measure (sr.Derivation 0)) {τ}).toReal)).2 h).summable.congr fun p => ?_
    simp only [Function.comp]
    rw [yP_t, ENNReal.toReal_ofReal (wv0 p).le]
  have hws : Summable fun p : Vd => if J ≤ p.1 + 2 then wv p else 0 := Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact (wv0 p).le; exact le_rfl])
    (fun p => by split_ifs <;> [exact le_rfl; exact (wv0 p).le]) hw
  set P := ∑' p : Vd, if J ≤ p.1 + 2 then wv p else 0 with hP
  have hPge : 3 / 8 * (1 / 2) ^ K ≤ P := by
    have h := hws.le_tsum (⟨K, 0⟩ : Vd) fun p _ => by split_ifs <;> [exact (wv0 p).le; exact le_rfl]
    rw [if_pos ((hc K).2 le_rfl)] at h
    exact le_trans (le_of_eq (by simp [wv])) h
  have h3 := h1.sigma fun k => hasSum_fintype _
  set c : ℕ → ℝ := fun k => ∑ l : Fin (k + 1), (if J ≤ k + 2 then wv ⟨k, l⟩ * my j ⟨k, l⟩ else 0) with hcd
  replace h3 : HasSum c (P * gT) := h3
  have hc0 : ∀ k < K, c k = 0 := fun k hk => Finset.sum_eq_zero fun l _ => if_neg (by omega)
  have hcn : ∀ k, 0 ≤ c k := fun k => Finset.sum_nonneg fun l _ => by split_ifs <;> [exact mul_nonneg (wv0 _).le (my0 _ _); exact le_rfl]
  have hxt : ∀ t, xy j (K + t) = (1 / 2) ^ t * xy j K := fun t => by
    rw [xy, xy, h2 _ ((hc _).2 (Nat.le_add_right K t)), h2 _ ((hc _).2 le_rfl), wv, wv]
    simp only [Fin.val_zero, pow_zero, pow_add]; ring
  have hct : ∀ t, c (K + t) ≤ 3 / 8 * (1 / 2) ^ K * (min (n * (1 / y)) (2 * (1 / 2) ^ t) + 2 * (1 / 2) ^ n * (1 / 2) ^ t) := fun t => by
    have e1 : c (K + t) = 3 / 8 * (1 / 2) ^ K * ∑ l : Fin (K + t + 1), (1 / 2) ^ t * (1 / 2) ^ (l : ℕ) * my j ⟨K + t, l⟩ := by
      rw [hcd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [if_pos ((hc _).2 (Nat.le_add_right K t)), wv]
      simp only [pow_add]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : ∀ N : ℕ, ∑ l : Fin (K + t + 1), (1 / 2 : ℝ) ^ t * (1 / 2) ^ (l : ℕ) * my j ⟨K + t, l⟩ ≤ N * (1 / y) + 2 * (1 / 2) ^ N * (1 / 2) ^ t := fun N => by
      refine le_trans ?_ (dcap N (K + t + 1) (1 / y) ((1 / 2) ^ t) (by positivity) (by positivity) (fun l => min (1 / y) ((1 / 2) ^ t * (1 / 2) ^ l)) (fun _ => min_le_left _ _) fun _ => min_le_right _ _)
      rw [← Fin.sum_univ_eq_sum_range (fun l => min (1 / y) ((1 / 2 : ℝ) ^ t * (1 / 2) ^ l)) (K + t + 1)]
      refine Finset.sum_le_sum fun l _ => le_min (cap1 j hm ⟨K + t, l⟩ _ _ hx ?_) (mul_le_of_le_one_right (by positivity) (my1 _ _))
      rw [qcy]; change (1 / 2 : ℝ) ^ (l : ℕ) * xy j (K + t) = _
      rw [hxt]; ring
    have h5 := h4 n
    have h6 := h4 0
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one] at h6
    have h7 : (0:ℝ) ≤ 2 * (1 / 2) ^ n * (1 / 2) ^ t := by positivity
    rcases min_cases ((n : ℝ) * (1 / y)) (2 * (1 / 2) ^ t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hB : P * gT ≤ 3 / 8 * (1 / 2) ^ K * (n ^ 2 / y + 8 * (1 / 2) ^ n) := by
    refine hasSum_le_of_sum_le h3 fun S => ?_
    obtain ⟨R, hR⟩ := S.exists_nat_subset_range
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hR.trans (Finset.range_mono (Nat.le_add_left R K))) fun k _ _ => hcn k).trans ?_
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun k hk => hc0 k (Finset.mem_range.1 hk), zero_add]
    refine (Finset.sum_le_sum fun t _ => hct t).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 := dcap n R (n * (1 / y)) 2 (by positivity) (by norm_num) (fun t => min (n * (1 / y)) (2 * (1 / 2) ^ t)) (fun _ => min_le_left _ _) fun _ => min_le_right _ _
    have h5 : ∑ t ∈ Finset.range R, (1 / 2 : ℝ) ^ t ≤ 2 := by rw [geoL]; have : (0:ℝ) < (1/2)^R := by positivity
                                                              linarith
    have h6 : 2 * (1 / 2 : ℝ) ^ n * ∑ t ∈ Finset.range R, (1 / 2 : ℝ) ^ t ≤ 2 * (1 / 2) ^ n * 2 := by gcongr
    have h7 : (n : ℝ) ^ 2 / y = n * (n * (1 / y)) := by ring
    rw [h7]; linarith
  have hBn : 0 ≤ (n : ℝ) ^ 2 / y + 8 * (1 / 2) ^ n := by positivity
  have hPp : 0 < P := lt_of_lt_of_le (by positivity) hPge
  refine le_of_mul_le_mul_left (hB.trans (mul_le_mul_of_nonneg_right hPge hBn)) hPp
abbrev Nc (j : ℕ) : ℝ := (checkpoints j : ℝ)
theorem Nc1 (j) : 1 ≤ Nc j := by exact_mod_cast ck.one_le j
theorem Nce (j) : 2.7 * Nc j ≤ Nc (j + 1) := le_trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (by linarith [Nc1 j])) (ck.exp_mul_le j)
theorem Nct : Tendsto Nc atTop atTop := by
  have h : ∀ j : ℕ, (j : ℝ) ≤ Nc j := fun j => by
    induction j with
    | zero => push_cast; linarith [Nc1 0]
    | succ j ih => push_cast; linarith [Nce j, Nc1 j]
  exact tendsto_atTop_mono h tendsto_natCast_atTop_atTop
theorem Dlo (j : ℕ) : Nc (j + 1) / 512 ≤ Dy (j + 1) := by
  obtain ⟨J, lam, -, -, h, -⟩ := stgy j
  rw [rdy] at h
  have h1 : 1 / 512 ≤ Dy (j + 1) / Nc (j + 1) := by linarith
  rw [le_div_iff₀ (by linarith [Nc1 (j + 1)])] at h1; linarith
theorem Dtight (j : ℕ) (hj : 1 ≤ j) (hbig : 10 ^ 7 ≤ Nc j) : Dy (j + 1) = Nc (j + 1) / 512 ∨ Dy (j + 1) ≤ Dy j + Nc (j + 1) / 2560 := by
  obtain ⟨J, lam, -, e, -, h⟩ := stgy j
  by_cases hl : 0 < lam
  · left
    have h := h hl
    rw [rdy] at h
    have h1 : Dy (j + 1) / Nc (j + 1) = 1 / 512 := by linarith
    rw [div_eq_iff (by linarith [Nc1 (j + 1)])] at h1; linarith
  · right
    have h0 : lam = 0 := by rwa [not_lt, nonpos_iff_eq_zero] at hl
    obtain ⟨L, gT, -, -, h1, h2⟩ := reqy j J lam e
    have hx : ∀ k, xy j k = 3 / 8 * (1 / 2) ^ k * Real.exp L := fun k => by
      rcases lt_or_ge (k + 2) J with h | h
      · rw [xy, h1 ⟨k, 0⟩ h, h0, wv]; simp
      · rw [xy, h2 ⟨k, 0⟩ h, h0, wv]; simp
    have hL : 3 / 8 * Real.exp L ≤ 1 := by have := xy1 j 0; rw [hx] at this; simpa using this
    have ht : ∑' k, xy j (k + 15) ≤ 2 * (1 / 2) ^ 15 := gtail (xy j) _ 15 (by positivity) (xy0 j) fun k => by
      rw [hx, pow_add]
      calc _ = 3 / 8 * Real.exp L * ((1 / 2) ^ 15 * (1 / 2) ^ k) := by ring
        _ ≤ 1 * ((1 / 2) ^ 15 * (1 / 2) ^ k) := by gcongr
        _ = _ := one_mul _
    have hg := gainy j 15 15
    have hm := mmN j hj
    have h3 := Nce j
    have h4 : (0:ℝ) ≤ mm j := Nat.cast_nonneg _
    have h5 : 2 * (mm j : ℝ) * ∑' k, xy j (k + 15) ≤ 2 * mm j * (2 * (1 / 2) ^ 15) := by gcongr
    generalize ∑' k, xy j (k + 15) = tt at hg h5
    have hb : (10000000 : ℝ) ≤ Nc j := le_trans (by norm_num) hbig
    norm_num at hg h5
    change ((mm j : ℕ) : ℝ) = Nc (j + 1) - Nc j at hm
    linarith
theorem Dev : ∀ᶠ j : ℕ in atTop, Dy j = Nc j / 512 := by
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 ((Nct.eventually_ge_atTop (10 ^ 7)).and (eventually_ge_atTop 1))
  have ht : ∀ j, j0 ≤ j → (Dy (j + 1) = Nc (j + 1) / 512 ∨ Dy (j + 1) ≤ Dy j + Nc (j + 1) / 2560) := fun j hj => Dtight j (hj0 j hj).2 (hj0 j hj).1
  have hex : ∃ j, j0 ≤ j ∧ Dy (j + 1) = Nc (j + 1) / 512 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i : ℕ, Dy (j0 + i) ≤ Dy j0 + Nc (j0 + i) / 1280 := fun i => by
      induction i with
      | zero => have := Nc1 j0; simp only [add_zero]; linarith
      | succ i ih =>
        have h2 := (ht (j0 + i) (by omega)).resolve_left (hcon _ (by omega))
        have h3 := Nce (j0 + i)
        rw [← add_assoc]; linarith [Nc1 (j0 + i)]
    obtain ⟨i, hi⟩ := (Nct.eventually_gt_atTop (10000 * |Dy j0|)).and (eventually_ge_atTop (j0 + 1)) |>.exists
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi.2
    have h2 := h1 (1 + i')
    have h3 := Dlo (j0 + i')
    rw [show j0 + (1 + i') = j0 + i' + 1 by ring] at h2
    have h4 := hi.1
    rw [show j0 + 1 + i' = j0 + i' + 1 by ring] at h4
    linarith [le_abs_self (Dy j0), abs_nonneg (Dy j0)]
  obtain ⟨j1, hj1, h1⟩ := hex
  refine eventually_atTop.2 ⟨j1 + 1, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact h1
  | succ j hj ih =>
    refine (ht j (by omega)).resolve_right fun h2 => ?_
    have h3 := Dlo j; have h4 := Nce j; have h5 := Nc1 j
    linarith
theorem ty : Tendsto (StageClock.lawStageExponent checkpoints lwy) atTop (𝓝 1) := by
  refine exl _ fun ε hε => ?_
  obtain ⟨c, hc, m0, hcY⟩ := cY
  have ht : Tendsto (fun j => ((Mm j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (StageClock.IsSlackCheckpoints.tendsto_certifiedLength ck)
  have hlg := (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (|Real.log c| / ε)
  filter_upwards [ht.eventually_ge_atTop m0, eventually_ge_atTop 1, Dev, (tendsto_add_atTop_nat 1).eventually Dev, hlg] with j hj hj1 hD hD1 hlog
  have hM := mM1 j hj1
  have hM2 : (2 : ℝ) ≤ (Mm j : ℕ) := by exact_mod_cast ck.two_le_certifiedLength j
  have hmp : (2 : ℝ) ≤ (mm j : ℕ) := by linarith
  have hm2 : 2 ≤ mm j := by exact_mod_cast hmp
  have hN : Nc j ≤ (mm j : ℕ) := (mM3 j).trans hM
  have hmN : ((mm j : ℕ) : ℝ) = Nc (j + 1) - Nc j := mmN j hj1
  obtain ⟨J, lam, hJ, e, -, -⟩ := stgy j
  obtain ⟨L, gT, hgT, hT, h1, h2⟩ := reqy j J lam e
  have hfin : {k : ℕ | 1 / ((Mm j : ℕ) : ℝ) ≤ xy j k}.Finite := by
    have hsx : Summable (xy j) := Summable.of_nonneg_of_le (xy0 j) (fun k => le_mul_of_one_le_left (xy0 j k) (Zk1 k)) (hsxy j).summable
    have h := hsx.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (Mm j : ℕ) by positivity))
    exact h.subset fun p hp h => absurd (show xy j p < 1 / (Mm j : ℕ) from h) (not_lt.2 hp)
  have hfin2 : {τ : sr.Derivation 0 | 1 / ((Mm j : ℕ) : ℝ) ≤ ((lwy j : Measure (sr.Derivation 0)) {τ}).toReal}.Finite := by
    have h := (hsQ (lwy j : Measure (sr.Derivation 0))).summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (Mm j : ℕ) by positivity))
    exact h.subset fun p hp h => absurd (show ((lwy j : Measure (sr.Derivation 0)) {p}).toReal < 1 / (Mm j : ℕ) from h) (not_lt.2 hp)
  have hv : ∀ k, wv ⟨k, 0⟩ = 3 / 8 * (1 / 2) ^ k := fun k => by simp [wv]
  have hmain := hcY (mm j) (Nc j) (Mm j : ℕ) (xy j) (Ey j) (gy j) gT L lam (J - 2) (hj.trans hM) (by linarith [Nc1 j]) hN (by linarith [Nce j]) (by linarith) (mM2 j hj1)
    (xy0 j) (hsxy j) (Ey0 j) (hsEy j hj1) lam.2
    (fun k hk => by rw [xy, h1 ⟨k, 0⟩ (by change k + 2 < J; omega), hv]) (fun k hk => by rw [xy, h2 ⟨k, 0⟩ (by change J ≤ k + 2; omega), hv])
    (gy01 j) hgT (fun k _ n hx => gyU j k n hm2 hx) (fun n hx => gtU j J n gT _ hJ hm2 hT h2 hx) (fun k _ l hl h => gyL j k l hl h)
    (fun S => ?_) (fun n W => ?_) hfin
  · have hle : c * (Mm j : ℕ) ≤ StageClock.lawCountingFunction (lwy j : Measure (sr.Derivation 0)) (Mm j : ℕ) := by
      refine le_trans (mul_le_mul_of_nonneg_left hM hc.le) (hmain.trans ?_)
      have hinj : Function.Injective fun k : ℕ => ye ⟨k, 0⟩ := fun a b h => congrArg Sigma.fst (ye.injective h)
      rw [← Set.ncard_image_of_injective _ hinj]
      exact_mod_cast Set.ncard_le_ncard (by rintro _ ⟨k, hk, rfl⟩; exact hk) hfin2
    have hMp : (0 : ℝ) < (Mm j : ℕ) := by linarith
    have hlM : 0 < Real.log (Mm j : ℕ) := Real.log_pos (by linarith)
    change _ ≤ Real.log _ / Real.log _
    rw [le_div_iff₀ hlM]
    refine le_trans ?_ (Real.log_le_log (by positivity) hle)
    rw [Real.log_mul hc.ne' hMp.ne']
    change |Real.log c| / ε ≤ Real.log (Mm j : ℕ) at hlog
    rw [div_le_iff₀ hε] at hlog
    linarith [neg_abs_le (Real.log c)]
  · have h3 := edR (xF j) (xFp j)
    rw [← Dy1, hD1] at h3
    have hinj : Function.Injective fun k : ℕ => ye ⟨k, 0⟩ := fun a b h => congrArg Sigma.fst (ye.injective h)
    have h4 := sum_le_hasSum (S.map ⟨_, hinj⟩) (fun τ _ => sub_nonneg.2 (msR1 (xF j) τ)) h3
    rw [Finset.sum_map] at h4
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h4.trans (le_of_eq (by rw [hmN]; ring)))
    change _ ≤ 1 - msR (xF j) (ye ⟨k, 0⟩)
    rw [msx]
    have h5 := msU (hyF j) (hyFp j) (ye ⟨k, 0⟩)
    have h6 : (1 - qy j ⟨k, 0⟩) ^ mm j ≤ Real.exp (-(mm j * xy j k)) := by
      rw [← mul_neg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (sub_nonneg.2 (qy1 _ _)) (by have := Real.add_one_le_exp (-xy j k); change 1 - xy j k ≤ _; linarith) _
    have h7 := mul_le_mul h6 h5 (msR0 _ _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h7
    have h8 : -(mm j * xy j k) + -hit (hyF j) (ye ⟨k, 0⟩) = -(Ey j k + mm j * xy j k) := by rw [Ey]; ring
    rw [h8] at h7
    linarith
  · have h3 := gainy j n W
    rw [hD, hD1] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [hmN]; ring
end

end
end HY.Store.C2
