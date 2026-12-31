import StoreT0
/- Store13.lean -- masks that keep everything, samples of the one derivation of `halt`, computable presentations of `halt`,
   a recursive Markov chain with one outlet. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail ProbabilityTheory
open scoped ENNReal NNReal
set_option linter.all false
namespace HY.Store
noncomputable section
section Masks
variable {V : Type*} [Fintype V] (G : Skeleton V)
theorem univ_isKept : G.IsKeptSet (fun _ => Finset.univ) := fun _ => Finset.univ_nonempty
theorem univ_mask {G : Skeleton V} (h : G.Productive) (R : V) : G.IsMaskProductive (fun _ => Finset.univ) R := (isMaskProductive_univ_iff G).2 (h R)
theorem univ_maskAll {G : Skeleton V} (h : G.Productive) : G.MaskProductive (fun _ => Finset.univ) := univ_mask h
theorem univ_notRefused {G : Skeleton V} (h : G.Productive) (s : V) : ¬ G.IsMaskRefused (fun _ => Finset.univ) s := fun ⟨R, _, h'⟩ => h' (univ_mask h R)
def univKept : G.KeptSet := ⟨fun _ => Finset.univ, univ_isKept G⟩
end Masks
theorem halt_mask (R : Unit) : halt.IsMaskProductive (fun _ => Finset.univ) R := univ_mask (haltOn_productive Unit) R
theorem mixed_mask (R : Fin 3) : mixed.IsMaskProductive (fun _ => Finset.univ) R := univ_mask mixed_productive R
theorem boom_mask (R : Unit) : branchOrHalt.IsMaskProductive (fun _ => Finset.univ) R := univ_mask branchOrHalt_productive R
theorem halt_notRefused (R : Unit) : ¬ halt.IsMaskRefused (fun _ => Finset.univ) R := univ_notRefused (haltOn_productive Unit) R
theorem mixed_notRefused (R : Fin 3) : ¬ mixed.IsMaskRefused (fun _ => Finset.univ) R := univ_notRefused mixed_productive R
theorem boom_notRefused (R : Unit) : ¬ branchOrHalt.IsMaskRefused (fun _ => Finset.univ) R := univ_notRefused branchOrHalt_productive R

/-! ### the one derivation of `halt` -/
def haltTreeAt (s : Unit) : halt.Derivation s := .node () fun _ i => i.elim0
theorem halt_deriv_eq {s : Unit} (τ : halt.Derivation s) : τ = haltTreeAt s := by
  cases τ with | node p ch => cases p; unfold haltTreeAt; congr 1; funext S i; exact i.elim0
instance (s : Unit) : Unique (halt.Derivation s) := ⟨⟨haltTreeAt s⟩, halt_deriv_eq⟩
instance (s : Unit) : Fintype (halt.Derivation s) := Unique.fintype
instance (s : Unit) : Nonempty (branchOrHalt.Derivation s) := ⟨someDerivation _ (branchOrHalt_productive s)⟩
instance (s : Fin 3) : Nonempty (mixed.Derivation s) := ⟨mixedLeaf s⟩
theorem halt_prob_eq {s : Unit} (μ : Measure (halt.Derivation s)) [IsProbabilityMeasure μ] : μ = Measure.dirac (haltTreeAt s) := by
  ext A hA
  by_cases h : haltTreeAt s ∈ A
  · rw [show A = Set.univ from Set.eq_univ_of_forall fun τ => by rw [halt_deriv_eq τ]; exact h]; simp
  · rw [show A = ∅ from Set.eq_empty_of_forall_notMem fun τ hτ => h (halt_deriv_eq τ ▸ hτ)]; simp
theorem halt_measure_prob {s : Unit} {Q : halt.ProdFun} (h : halt.IsProperLaw Q) (h' : halt.IsSubcriticalLaw Q) :
    IsProbabilityMeasure (halt.derivationMeasure Q h s) := by
  constructor
  exact derivationMeasure_univ_of_isSubcriticalLaw halt h h' s
def haltDraws (s : Unit) : ℕ → Unit → halt.Derivation s := fun _ _ => haltTreeAt s
def onePoint : Measure Unit := Measure.dirac ()
instance : IsProbabilityMeasure onePoint := by unfold onePoint; infer_instance
theorem indep_const {s : Unit} {T : Type*} [MeasurableSpace T] (x : ℕ → T) : iIndepFun (fun i (_ : Unit) => x i) onePoint := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  by_cases h : ∀ i ∈ S, x i ∈ A i
  · rw [show (⋂ i ∈ S, (fun _ : Unit => x i) ⁻¹' A i) = Set.univ from Set.eq_univ_of_forall fun u => by simpa using h]
    rw [Finset.prod_eq_one fun i hi => by rw [show (fun _ : Unit => x i) ⁻¹' A i = Set.univ from Set.eq_univ_of_forall fun u => h i hi]; simp]
    simp
  · push Not at h
    obtain ⟨i, hi, hx⟩ := h
    have e : (fun _ : Unit => x i) ⁻¹' A i = ∅ := Set.eq_empty_of_forall_notMem fun u hu => hx hu
    rw [Finset.prod_eq_zero hi (by rw [e]; simp)]
    refine le_antisymm ((measure_mono (Set.iInter₂_subset i hi)).trans (by rw [e]; simp)) zero_le
theorem halt_sample {s : Unit} (μ : Measure (halt.Derivation s)) [IsProbabilityMeasure μ] : halt.IsDataSample onePoint (haltDraws s) μ where
  hasLaw i := ⟨measurable_const.aemeasurable, by rw [halt_prob_eq μ]; simp [haltDraws, onePoint, Measure.map_const]⟩
  indep := indep_const (s := ()) fun _ => haltTreeAt s
def haltCorpus (s : Unit) : halt.Corpus s := ⟨1, fun _ => haltTreeAt s, fun _ => 1, fun _ => one_pos⟩
def haltObs (s : Unit) : halt.PartialObservation s := ⟨Set.univ, Set.univ_nonempty⟩
def haltData (s : Unit) : halt.ObservationData s := ⟨1, fun _ => haltObs s, fun _ => 1, fun _ => one_pos, by simp⟩
def haltLaws (s : Unit) : ℕ → ProbabilityMeasure (halt.Derivation s) := fun _ => pointLaw _

/-! ### `halt` as a countable grammar -/
theorem haltKLaw_mem : haltKLaw ∈ haltK.lawsOfFiniteExpectedCharge haltKCharge := by
  refine ⟨haltKLaw_positive, ?_⟩
  have h := haltKLaw_charge
  rwa [show halt.toCountableCharge haltRows = haltKCharge from by rw [haltRows_eq]; funext R p; ext; simp [toCountableCharge, haltKCharge]] at h
theorem haltKLaw_floor : haltK.HasFinishingFloor haltKLaw.rows := hasFinishingFloor_toCountableSkeleton haltRows_proper haltRows_extinction
theorem ofFrac_one : ENNReal.ofFracCode (some (1, 0)) = 1 := by simp [ENNReal.ofFracCode]
def haltPres : CountableSkeleton.ComputablePresentation (fun _ : Unit => haltK) where
  refLists _ _ := [[]]
  computable_rows := (Computable.const _).to₂
  prodEquiv _ _ := (Equiv.ofUnique Unit (Fin 1) : Unit ≃ Fin 1)
  mult_eq _ _ p := by ext S; simp [haltK, toCountableSkeleton]
theorem haltPres_row : haltPres.IsComputableRow (fun _ R p => ((haltKCharge R p : ℝ≥0) : ℝ≥0∞)) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _).to₂, fun _ _ _ => by simp [ofFrac_one, haltKCharge]⟩
theorem haltPres_shares : haltPres.IsComputableRow (fun _ => haltKShares) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _).to₂, fun _ _ _ => by simp [ofFrac_one, haltKShares]⟩
theorem haltPres_law : haltPres.IsComputableRow (fun _ => haltKLaw.rows) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _).to₂, fun _ _ _ => by
    rw [ofFrac_one]; change ENNReal.ofReal (haltRows _ _) = 1; simp [haltRows_eq]⟩
def haltEnum : CountableSkeleton.EnumeratedPresentation (fun _ : Unit => haltK) where
  enum _ q := if q.2 = 0 then some [] else none
  computable_enum := (Primrec.ite (c := fun q : Unit × (Unit × ℕ) => q.2.2 = 0)
    (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const _) (Primrec.const _)).to_comp.to₂
  prodEquiv _ _ := { toFun := fun _ => ⟨0, by simp⟩, invFun := fun _ => (), left_inv := fun _ => rfl, right_inv := fun ⟨k, hk⟩ => by
                      by_cases h : k = 0
                      · subst h; rfl
                      · simp [h] at hk }
  mult_eq _ _ p := by ext S; simp [haltK, toCountableSkeleton]
theorem haltEnum_row : haltEnum.IsComputableRow (fun _ R p => ((haltKCharge R p : ℝ≥0) : ℝ≥0∞)) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _).to₂, fun _ _ _ => by simp [ofFrac_one, haltKCharge]⟩
theorem haltEnum_shares : haltEnum.IsComputableRow (fun _ => haltKShares) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _).to₂, fun _ _ _ => by simp [ofFrac_one, haltKShares]⟩
theorem haltEnum_law : haltEnum.IsComputableRow (fun _ => haltKLaw.rows) :=
  ⟨fun _ _ => some (1, 0), (Computable.const _).to₂, fun _ _ _ => by
    rw [ofFrac_one]; change ENNReal.ofReal (haltRows _ _) = 1; simp [haltRows_eq]⟩
def oneOutlet : RecursiveMarkovChain Unit Unit where
  routine _ := ()
  kind _ := .outlet
  transition _ := PMF.pure ()
  inlet _ := ()
  returnVertex _ _ := ()
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl
end
end HY.Store
