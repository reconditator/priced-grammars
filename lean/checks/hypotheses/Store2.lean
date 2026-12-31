import Store
/- Store2.lean -- standard inhabitants, second part: the mixed grammar as a countable one; an infinite ladder with every floor. -/
open PricedGrammars MeasureTheory
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section

theorem mixedPriced_admissible : mixed.IsAdmissibleGrammar 0 mixedPriced.charge := mixed_admissible mixedPriced.charge_pos
theorem mixed_reach (R : Fin 3) : mixed.Reach 0 R := mixed_preconditioned R
theorem mixed_isProductive (R : Fin 3) : mixed.IsProductive R := mixed_productive R
theorem mixedPriced_extinction (R : Fin 3) : 0 < mixed.extinctionVector mixedPriced.output R := by
  rw [Skeleton.extinctionVector_eq_toReal_mass mixedPriced_proper]
  have h := DerivationLaw.mass_eq_one (mixed.rowsLaw mixedPriced.output mixedPriced_proper)
    (Skeleton.isSubcritical_rowsLaw mixedPriced_proper mixedPriced_subcritical) R
  rw [h]; norm_num
theorem mixed_cycComponent_ne : ({1} : Finset (Fin 3)) ≠ {2} := by decide
def mixedCycOne : mixed.CycComponent := ⟨{1}, mixed_mem_cyc_one⟩
def mixedCycTwo : mixed.CycComponent := ⟨{2}, mixed_mem_cyc_two⟩

/-! ### the mixed grammar as a countable skeleton -/
abbrev mixedC : CountableSkeleton (Fin 3) := mixed.toCountableSkeleton
def mixedCCharge : ∀ R, mixedC.Production R → ℝ≥0 := mixed.toCountableCharge mixedCharge
def mixedCShares : ∀ R, mixedC.Production R → ℝ≥0∞ := mixed.toCountableShares mixedShares
def mixedCLaw : mixedC.ProperLaw := mixed.toProperLaw mixedPriced.output mixedPriced_proper
theorem mixedCCharge_pos : mixedC.IsPositiveCharge mixedCCharge := mixedCharge_pos.isPositiveCharge_toCountableCharge
theorem mixedCCharge_floor : mixedC.HasChargeFloor mixedCCharge := mixedCharge_pos.hasChargeFloor_toCountableCharge
theorem mixedCShares_unnormalized : mixedC.IsUnnormalizedShares mixedCShares :=
  Skeleton.isUnnormalizedShares_toCountableShares mixedPriced.isShareVector.1
theorem mixedCShares_profile : mixedC.IsShareProfile mixedCShares := mixedPriced.isShareVector.isShareProfile_toCountableShares
theorem mixedC_floor : mixedC.HasPositiveRuleFloor mixedCCharge mixedCShares :=
  mixedCharge_pos.hasPositiveRuleFloor_toCountableSkeleton mixedShares
theorem mixedC_finite : mixedC.HasFiniteProductions := Skeleton.hasFiniteProductions_toCountableSkeleton
theorem mixedC_refs : mixedC.HasBoundedRefs := Skeleton.hasBoundedRefs_toCountableSkeleton
theorem mixedCLaw_positive : CountableSkeleton.IsPositiveLaw mixedCLaw :=
  Skeleton.IsPositiveLaw.isPositiveLaw_toProperLaw mixedPriced_proper mixedPriced_positive
theorem mixedC_solved : mixedC.IsSolvedCharge mixedCCharge mixedCShares
    fun R => ENNReal.ofReal (mixed.chargedLfp mixedCharge mixedShares R) :=
  Skeleton.isSolvedCharge_toCountableSkeleton mixed_productive mixedCharge_pos mixedPriced.isShareVector.1
theorem mixedC_finiteCharge : mixedC.HasFiniteExpectedCharge mixedCCharge mixedCLaw.rows :=
  (Skeleton.hasFiniteExpectedCharge_toCountableSkeleton_iff mixedCharge_pos mixedPriced_proper).2 mixedPriced_subcritical

/-! ### an infinite ladder: rule `n` goes on to `n + 1` or stops -/
@[reducible] def ladder : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := ⟨true⟩
  mult n p := if p then Finsupp.single (n + 1) 1 else 0
def ladderCharge : ∀ R, ladder.Production R → ℝ≥0 := fun _ _ => 1
def ladderShares : ∀ R, ladder.Production R → ℝ≥0∞ := fun _ _ => 1 / 2
def ladderLaw : ladder.ProperLaw := ⟨fun _ => PMF.uniformOfFintype Bool⟩
theorem ladderCharge_pos : ladder.IsPositiveCharge ladderCharge := fun _ _ => by simp [ladderCharge]
theorem ladderCharge_floor : ladder.HasChargeFloor ladderCharge := ⟨1, one_pos, fun _ _ => le_rfl⟩
theorem ladderCharge_ruleFloor : ladder.HasPerRuleChargeFloor ladderCharge := fun _ => ⟨1, one_pos, fun _ => le_rfl⟩
theorem ladderCharge_bounded : ladder.IsBoundedCharge ladderCharge := ⟨1, fun _ _ => le_rfl⟩
theorem ladder_finite : ladder.HasFiniteProductions := fun _ => (inferInstance : Finite Bool)
theorem ladder_refsBounded : ladder.RefsBoundedBy 1 := by
  intro R p; cases p
  · simp [CountableSkeleton.refCount]
  · exact le_of_eq (Finsupp.degree_single (R + 1) 1)
theorem ladder_refs : ladder.HasBoundedRefs := ⟨1, ladder_refsBounded⟩
theorem ladderShares_unnormalized : ladder.IsUnnormalizedShares ladderShares := by
  intro R p; simp [ladderShares]
theorem ladderShares_scale (R : ℕ) : ladder.shareScale ladderShares R = 1 := by
  rw [CountableSkeleton.shareScale_apply]; change ∑' _ : Bool, (1 / 2 : ℝ≥0∞) = 1
  rw [tsum_fintype]; simp [ENNReal.mul_inv_cancel]
theorem ladderShares_profile : ladder.IsShareProfile ladderShares := ⟨ladderShares_unnormalized, ladderShares_scale⟩
theorem ladder_floor : ladder.HasPositiveRuleFloor ladderCharge ladderShares := by
  intro R; change ∑' _ : Bool, (1 / 2 : ℝ≥0∞) / ((1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤
  rw [tsum_fintype]; simp
theorem ladderLaw_positive : CountableSkeleton.IsPositiveLaw ladderLaw := fun R p => by
  change 0 < PMF.uniformOfFintype Bool p; simp
theorem ladder_productive (R : ℕ) : ladder.IsProductive R := by
  exact CountableSkeleton.IsProductive.step (G := ladder) false (fun S h => absurd rfl h)
def ladderStop (R : ℕ) : ladder.Derivation R := .node (G := ladder) false fun S i => by
  exact Fin.elim0 i
theorem ladder_reach (R : ℕ) : ladder.Reach 0 R := by
  induction R with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨true, by simp [ladder]⟩
end
end HY.Store
