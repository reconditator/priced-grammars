import Store13
import Book
/- StoreN.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.N
open Matrix
noncomputable section
/-! ### one class of period two: the rules A and B of the entered pair -/
section Period
open PricedGrammars.PeriodTwoEnteredTwiceWitness
abbrev eM : Matrix (Fin 3) (Fin 3) ℝ := enteredPair.meanMatrix enteredPairLaw
theorem eM_nonneg (i j : Fin 3) : 0 ≤ eM i j := by
  simp only [eM]; rw [meanMatrix_enteredPairLaw]; fin_cases i <;> fin_cases j <;> norm_num
theorem eM_12 : 0 < eM 1 2 := by simp only [eM]; rw [meanMatrix_enteredPairLaw]; simp
theorem eM_21 : 0 < eM 2 1 := by simp only [eM]; rw [meanMatrix_enteredPairLaw]; simp
theorem eM_01 : 0 < eM 0 1 := by simp only [eM]; rw [meanMatrix_enteredPairLaw]; simp
theorem eM_class : eM.IsClass {1, 2} := ((isLeadingClass_pair.2.1 _).2 rfl).isClass
theorem eM_rate : ownRate eM 1 = 3 / 2 := by
  have h0 := isLeadingClass_pair.1
  refine le_antisymm (h0 ▸ ownRate_le_of_reachable eM_nonneg (Matrix.reachable_of_apply_pos eM_01)) ?_
  have h := ((isLeadingClass_pair.2.1 _).2 rfl).realRadius_eq
  rw [← h0, ← h]
  exact realRadius_blockOn_le_ownRate eM_nonneg eM_class (by simp : (1 : Fin 3) ∈ _) (Or.inl rfl)
theorem eM_rate_gt : 1 < ownRate eM 1 := by rw [eM_rate]; norm_num
theorem eM_leading : IsLeadingClass eM 1 {1, 2} :=
  ⟨eM_class, by rw [((isLeadingClass_pair.2.1 _).2 rfl).realRadius_eq, eM_rate]; exact isLeadingClass_pair.1, 1, by simp, Or.inl rfl⟩
theorem eM_leading_eq (C) (h : IsLeadingClass eM 1 C) : C = {1, 2} := by
  refine (isLeadingClass_pair.2.1 C).1 ⟨h.isClass, by rw [h.realRadius_eq, eM_rate]; exact isLeadingClass_pair.1.symm, ?_⟩
  obtain ⟨c, hc, h'⟩ := h.reached
  refine ⟨c, hc, Or.inr ?_⟩
  rcases h' with rfl | h'
  · exact Matrix.reachable_of_apply_pos eM_01
  · exact (Matrix.reachable_of_apply_pos eM_01).trans eM_nonneg h'
theorem eM_period : IsLeadingPeriodMultiple eM 1 2 := by
  intro C hC inst c₀ h hh
  obtain rfl := eM_leading_eq C hC
  have h2 := isLeadingClass_pair.2.2.1 c₀
  obtain rfl : inst = Set.fintypeInsert 1 {2} := Subsingleton.elim _ _
  exact h2.greatest h hh.pos fun k hk => hh.dvd_of_apply_pos k hk
theorem eM_pow (k : ℕ) (i j : Fin 3) (hi : i ≠ 0) (h : 0 < (eM ^ k) i j) : j ≠ 0 ∧ (i = j ↔ k % 2 = 0) := by
  refine parity_of_pow_pos k i j hi ?_
  rw [← inv_smul_meanMatrix_enteredPairLaw, smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos (by norm_num) k) h
theorem eM_cyclic (i j : Fin 3) (hi : i = 1 ∨ i = 2) (hj : j ≠ 0) (hij : 0 < (eM ^ 2) i i) : IsLeadingCyclicClass eM 2 1 {i} := by
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  refine ⟨⟨⟨i, rfl⟩, ?_, ?_⟩, {1, 2}, eM_leading, by rintro x rfl; exact hi, fun c hc => ?_⟩
  · rintro a rfl b rfl; exact ⟨1, one_pos, by rwa [pow_one]⟩
  · rintro v - ⟨c, rfl, k, hk, h⟩
    rw [← pow_mul] at h
    exact (((eM_pow _ _ _ hi0 h).2).2 (by omega)).symm
  · rw [ownHeight]
    exact eM_leading.ruleHeight_eq eM_nonneg (by rw [eM_rate]; norm_num) hc (by simp)
theorem eM_sq (i j : Fin 3) (h : 0 < eM i j) (h' : 0 < eM j i) : 0 < (eM ^ 2) i i :=
  Matrix.pow_add_apply_pos (a := 1) (b := 1) eM_nonneg (by rwa [pow_one]) (by rwa [pow_one])
theorem eM_cyc1 : IsLeadingCyclicClass eM 2 1 {1} := eM_cyclic 1 1 (Or.inl rfl) (by decide) (eM_sq 1 2 eM_12 eM_21)
theorem eM_cyc2 : IsLeadingCyclicClass eM 2 1 {2} := eM_cyclic 2 1 (Or.inr rfl) (by decide) (eM_sq 2 1 eM_21 eM_12)
open Classical in
def otherClass (C : Set (Fin 3)) : Set (Fin 3) := if C = {1} then {2} else {1}
theorem otherClass_cyc (C) : IsLeadingCyclicClass eM 2 1 (otherClass C) := by
  unfold otherClass; split_ifs; exacts [eM_cyc2, eM_cyc1]
theorem otherClass_ne (C) : otherClass C ≠ C := by
  unfold otherClass; split_ifs with h
  · rw [h]; intro h'; have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h' ▸ rfl; simp at this
  · exact fun h' => h h'.symm
theorem eM_at_even : ∃ c ∈ ({1} : Set (Fin 3)), ∃ k, k % 2 = 0 % 2 ∧ 0 < (eM ^ k) 1 c := ⟨1, rfl, 0, rfl, by simp⟩
theorem eM_not_even : ¬ ∃ c ∈ ({2} : Set (Fin 3)), ∃ k, k % 2 = 0 % 2 ∧ 0 < (eM ^ k) 1 c := by
  rintro ⟨c, rfl, k, hk, h⟩
  exact absurd (((eM_pow k 1 2 (by decide) h).2).2 (by omega)) (by decide)
theorem eProper : enteredPair.IsProperLaw enteredPairLaw := isProperLaw_enteredPairLaw
end Period
/-! ### the law above the critical one, its one class -/
theorem super_class : (branchOrHalt.meanMatrix superRows).IsClass Set.univ :=
  ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨1, one_pos, by rw [pow_one, superRows, boom_mean_apply]; norm_num⟩, fun _ _ _ => trivial⟩
theorem super_leading (R : Unit) : IsLeadingClass (branchOrHalt.meanMatrix superRows) R Set.univ := by
  refine ⟨super_class, ?_, (), trivial, Or.inl rfl⟩
  rw [unit_ownRate]; congr 1; ext i j; simp [Matrix.blockOn, Matrix.of_apply]
theorem super_isPeriod (c₀ : ↥(Set.univ : Set Unit)) :
    ((branchOrHalt.meanMatrix superRows).submatrix (Subtype.val : ↥(Set.univ : Set Unit) → Unit) Subtype.val).IsPeriod c₀ 1 := by
  refine ⟨one_pos, fun k _ => one_dvd k, fun e _ h => h 1 ?_⟩
  rw [pow_one, Matrix.submatrix_apply, superRows, boom_mean_apply]; norm_num
/-! ### the conditioned grammar of `halt` -/
theorem halt_condMem (h) : () ∈ halt.keptReachSet (halt.supportMask haltRows) () h := (mem_keptReachSet _ _ h).2 .refl
/-! ### classes of a lumped mean matrix -/
theorem lump_id {V : Type*} {G : CountableSkeleton V} (Q : ∀ R, G.Production R → ℝ≥0∞) : G.IsLumpable Q id := by
  rintro R _ rfl c; rfl
theorem lump_apply {V : Type*} {G : CountableSkeleton V} (Q : ∀ R, G.Production R → ℝ≥0∞) (a b : V) :
    G.lumpedMeanMatrix Q id a b = G.meanMatrix Q a b := by
  have h := (lump_id Q).lumpedMeanMatrix_apply a b
  rw [id] at h
  rw [h, CountableSkeleton.classCountMean, CountableSkeleton.meanMatrix_apply]
  simp [Finsupp.mapDomain_id]
theorem crit_lump : (boomC.lumpedMeanMatrix critLaw.rows id).toMatrix = branchOrHalt.meanMatrix critRows := by
  ext a b; change (boomC.lumpedMeanMatrix critLaw.rows id a b).toReal = _
  rw [lump_apply]; change (branchOrHalt.toCountableSkeleton.meanMatrix (fun R p => ENNReal.ofReal (critRows R p)) a b).toReal = _
  rw [meanMatrix_toCountableSkeleton critRows_proper.1, NonnegKernel.ofMatrix_apply, ENNReal.toReal_ofReal (critRows_mean_nonneg a b)]
theorem halt_lump : (haltK.lumpedMeanMatrix haltKLaw.rows id).toMatrix = 0 := by
  ext a b; change (haltK.lumpedMeanMatrix haltKLaw.rows id a b).toReal = _
  rw [lump_apply, CountableSkeleton.meanMatrix_apply]; simp [haltK, toCountableSkeleton]
theorem crit_lumpClass : (boomC.lumpedMeanMatrix critLaw.rows id).toMatrix.IsClass ↑(Finset.univ : Finset Unit) := by
  rw [crit_lump, Finset.coe_univ]; exact critRows_critical.1
theorem crit_lumpRadius : 0 < (boomC.lumpedMeanMatrix critLaw.rows id).toMatrix.realRadius := by
  rw [crit_lump, critRows_radius]; exact one_pos
theorem halt_noClass (C : Finset Unit) : ¬ (haltK.lumpedMeanMatrix haltKLaw.rows id).toMatrix.IsClass ↑C := by
  rw [halt_lump]; intro h
  obtain ⟨c, hc⟩ := h.nonempty
  obtain ⟨k, hk, h'⟩ := h.connected c hc c hc
  rw [zero_pow hk.ne'] at h'; exact lt_irrefl _ h'
/-! ### machines on `halt` -/
def acceptAll : halt.TreeAutomaton Unit := ⟨fun _ _ _ => (), {()}⟩
theorem acceptAll_not : ¬ acceptAll.IsConstrainRefused () := by
  rw [TreeAutomaton.isConstrainRefused_iff, not_not]
  exact ⟨haltTreeAt (), (), by simp [acceptAll], by simp [haltTreeAt, TreeAutomaton.evalState, acceptAll]⟩
theorem rule_of_start {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q) (s : V)
    (h : ¬ 𝒜.IsConstrainRefused s) : ∃ x : 𝒜.ConstrainedRule s h, ∃ q, x.1 = some ⟨s, q⟩ := by
  obtain ⟨p, hp, hS'⟩ : ∃ p : Q, p ∈ 𝒜.accepting ∧ ∀ S, (TreeAutomaton.productStart G Q s).mult none p S ≠ 0 →
      (TreeAutomaton.productStart G Q s).IsMaskProductive (𝒜.constraintKept s) S := by
    have := 𝒜.isMaskProductive_of_not_isConstrainRefused h
    cases this with
    | step p hp hS => exact ⟨p, hp, hS⟩
  refine ⟨⟨some ⟨s, p⟩, ?_⟩, p, rfl⟩
  exact (mem_keptReachSet _ _ _).2 (.step .refl p ((mem_keptProductiveMask _ _).2 ⟨hp, hS'⟩) (by simp [Skeleton.addStart, TreeAutomaton.stateTarget]))
def oneState : halt.FiniteMachineWeighting Unit := .ofAutomaton acceptAll
theorem halt_one_law : halt.chart (fun _ _ => 1) (fun _ _ => 1) = haltRows := by
  rfl
theorem halt_charge_mass (h : halt.IsProperLaw (halt.chart (fun _ _ => 1) fun _ _ => 1)) :
    halt.derivationMeasure (halt.chart (fun _ _ => 1) fun _ _ => 1) h () {haltTreeAt ()} ≠ 0 := by
  haveI := halt_measure_prob (s := ()) h (by rw [halt_one_law]; exact haltRows_subcritical)
  rw [halt_prob_eq (halt.derivationMeasure _ h ())]; simp
theorem oneState_run (τ : halt.Derivation ()) : oneState.runWeight τ = 1 := by
  rw [oneState, FiniteMachineWeighting.runWeight_ofAutomaton, if_pos]
  rw [halt_deriv_eq τ]; exact ⟨(), by simp [acceptAll], by simp [haltTreeAt, TreeAutomaton.evalState, acceptAll]⟩
theorem halt_treeProb (τ : halt.Derivation ()) : τ.prob (halt.chart (fun _ _ => 1) fun _ _ => 1) = 1 := by
  rw [halt_one_law, haltRows_eq, halt_deriv_eq τ]; simp [haltTreeAt, Derivation.prob]
theorem oneState_total : oneState.total (halt.chart (fun _ _ => 1) fun _ _ => 1) () ≠ 0 := by
  rw [FiniteMachineWeighting.total_eq_tsum _ (by rw [halt_one_law]; exact haltRows_proper.1), tsum_fintype]
  simp only [oneState_run, halt_treeProb]; simp
theorem oneState_size : Book.ChapterVII.weightingSizeTotal oneState (halt.chart (fun _ _ => 1) fun _ _ => 1) () ≠ ⊤ := by
  rw [Book.ChapterVII.weightingSizeTotal, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

theorem super_isPeriod' (i : Fintype ↥(Set.univ : Set Unit)) (c₀ : ↥(Set.univ : Set Unit)) :
    @Matrix.IsPeriod _ i _ ((branchOrHalt.meanMatrix superRows).submatrix (Subtype.val : ↥(Set.univ : Set Unit) → Unit) Subtype.val) c₀ 1 := by
  obtain rfl : i = Set.fintypeUniv := Subsingleton.elim _ _
  exact super_isPeriod c₀
theorem halt_height : ∃ τ : halt.Derivation (), DerivationLaw.height τ ≤ 1 := by
  refine ⟨haltTreeAt (), ?_⟩
  simp only [haltTreeAt, DerivationLaw.height]
  have : (Finset.univ : Finset (Σ S : Unit, Fin (halt.mult () () S))) = ∅ := Finset.eq_empty_of_forall_notMem fun x => x.2.elim0
  rw [this]; simp
theorem halt_visit : 0 < Skeleton.Derivation.visitCount () (haltTreeAt ()) := by
  simp [haltTreeAt, Skeleton.Derivation.visitCount, Skeleton.Derivation.labels]
theorem self_component {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (R : V) : R ∈ Condensation.component G R := by
  simp [Condensation.component]

end
end HY.Store.N
