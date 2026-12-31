import Store8
/- Store9.lean -- ninth part: critical classes.  Below the critical mean there is none; the one-rule grammar "branch or halt" at one half has one. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
theorem no_critical {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} (h0 : ∀ i j, 0 ≤ M i j) (h : M.realRadius < 1) (C : Set V) :
    ¬ IsCriticalClass M C := by
  skip
  intro hC
  have h1 := ((isCriticalClass_iff_realRadius C).1 hC).2
  have h2 := Matrix.realRadius_blockOn_mono h0 (Set.subset_univ C)
  rw [Matrix.blockOn_univ, h1] at h2
  exact absurd h (not_lt.2 h2)
theorem mean_nonneg {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (i j : V) : 0 ≤ G.meanMatrix Q i j :=
  meanMatrix_nonneg_of_isProperLaw h i j
theorem mixedRows_mean_nonneg (i j : Fin 3) : 0 ≤ mixed.meanMatrix mixedRows i j := mean_nonneg mixedRows_proper i j
theorem haltRows_mean_nonneg (i j : Unit) : 0 ≤ halt.meanMatrix haltRows i j := mean_nonneg haltRows_proper i j
theorem critRows_mean_nonneg (i j : Unit) : 0 ≤ branchOrHalt.meanMatrix critRows i j := mean_nonneg critRows_proper i j
theorem superRows_mean_nonneg (i j : Unit) : 0 ≤ branchOrHalt.meanMatrix superRows i j := mean_nonneg superRows_proper i j
theorem subRows_mean_nonneg (i j : Unit) : 0 ≤ branchOrHalt.meanMatrix subRows i j := mean_nonneg subRows_proper i j
theorem haltRows_mean : halt.meanMatrix haltRows = 0 := haltOn_mean Unit _
theorem haltRows_radius_lt : (halt.meanMatrix haltRows).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 haltRows_subcritical
theorem haltRows_radius_le : (halt.meanMatrix haltRows).realRadius ≤ 1 := haltRows_radius_lt.le
theorem mixedRows_no_critical (C : Set (Fin 3)) : ¬ IsCriticalClass (mixed.meanMatrix mixedRows) C := no_critical mixedRows_mean_nonneg mixedRows_radius_lt C
theorem haltRows_no_critical (C : Set Unit) : ¬ IsCriticalClass (halt.meanMatrix haltRows) C := no_critical haltRows_mean_nonneg haltRows_radius_lt C
theorem subRows_radius_lt : (branchOrHalt.meanMatrix subRows).realRadius < 1 := by rw [subRows_radius]; norm_num
theorem subRows_radius_le : (branchOrHalt.meanMatrix subRows).realRadius ≤ 1 := subRows_radius_lt.le
theorem critRows_radius_le : (branchOrHalt.meanMatrix critRows).realRadius ≤ 1 := critRows_radius.le
theorem subRows_no_critical (C : Set Unit) : ¬ IsCriticalClass (branchOrHalt.meanMatrix subRows) C := no_critical subRows_mean_nonneg subRows_radius_lt C
theorem mixedRows_no_finishing (C : Set (Fin 3)) : ¬ mixed.IsFinishingCriticalClass mixedRows C := fun h => mixedRows_no_critical C h.1
theorem haltRows_no_finishing (C : Set Unit) : ¬ halt.IsFinishingCriticalClass haltRows C := fun h => haltRows_no_critical C h.1
theorem subRows_no_finishing (C : Set Unit) : ¬ branchOrHalt.IsFinishingCriticalClass subRows C := fun h => subRows_no_critical C h.1

theorem boom_branches {a : ℝ} (h : 0 < a) : ∃ (R : Unit) (p : branchOrHalt.Production R), 0 < boomRows a R p ∧ 2 ≤ ∑ S, branchOrHalt.mult R p S :=
  ⟨(), (0 : Fin 2), by simpa [boomRows] using h, by change 2 ≤ ∑ S : Unit, (if ((0 : Fin 2) : ℕ) = 0 then 2 else 0); simp⟩
theorem critRows_branches : ∃ (R : Unit) (p : branchOrHalt.Production R), 0 < critRows R p ∧ 2 ≤ ∑ S, branchOrHalt.mult R p S := boom_branches (by norm_num)
theorem superRows_branches : ∃ (R : Unit) (p : branchOrHalt.Production R), 0 < superRows R p ∧ 2 ≤ ∑ S, branchOrHalt.mult R p S := boom_branches (by norm_num)
theorem subRows_branches : ∃ (R : Unit) (p : branchOrHalt.Production R), 0 < subRows R p ∧ 2 ≤ ∑ S, branchOrHalt.mult R p S := boom_branches (by norm_num)
theorem critRows_finishing_iff (C : Set Unit) : branchOrHalt.IsFinishingCriticalClass critRows C ↔ C = Set.univ :=
  isFinishingCriticalClass_iff_of_isIrreducible critRows_proper critRows_irreducible (u := fun _ => 1) (fun _ => one_pos) critRows_left critRows_branches C
theorem critRows_critical_iff (C : Set Unit) : IsCriticalClass (branchOrHalt.meanMatrix critRows) C ↔ C = Set.univ :=
  isCriticalClass_iff_of_isIrreducible critRows_proper critRows_irreducible (u := fun _ => 1) (fun _ => one_pos) critRows_left critRows_branches C
theorem critRows_finishing : branchOrHalt.IsFinishingCriticalClass critRows Set.univ := (critRows_finishing_iff _).2 rfl
theorem critRows_critical : IsCriticalClass (branchOrHalt.meanMatrix critRows) Set.univ := (critRows_critical_iff _).2 rfl
theorem critRows_classHeight : classHeight (branchOrHalt.meanMatrix critRows) Set.univ = 1 :=
  classHeight_univ_of_isIrreducible critRows_proper critRows_irreducible (u := fun _ => 1) (fun _ => one_pos) critRows_left critRows_branches
/-- one Perron vector for every set of rules -/
def onesOfSet : Set Unit → Unit → ℝ := fun _ _ => 1
def ones : Unit → ℝ := fun _ => 1
theorem ones_pos (R : Unit) : 0 < ones R := one_pos
theorem ones_nonneg (R : Unit) : 0 ≤ ones R := zero_le_one
theorem ones_ne : ones ≠ 0 := fun h => one_ne_zero (congrFun h ())
theorem onesOfSet_eq (C : Set Unit) : onesOfSet C = ones := rfl
theorem critRows_ones_left : Matrix.vecMul ones (branchOrHalt.meanMatrix critRows) = ones := critRows_left
theorem critRows_ones_right : Matrix.mulVec (branchOrHalt.meanMatrix critRows) ones = ones := critRows_right
theorem ones_dot : ones ⬝ᵥ ones = 1 := unit_dot
theorem critRows_pair_univ : IsClassPerronPair (branchOrHalt.meanMatrix critRows) Set.univ ones ones :=
  ⟨fun _ _ => ⟨one_pos, one_pos⟩, fun _ h => absurd trivial h, by rw [Matrix.blockOn_univ]; exact critRows_left,
    by rw [Matrix.blockOn_univ]; exact critRows_right, unit_dot⟩
theorem critRows_pairs (C : Set Unit) (h : IsCriticalClass (branchOrHalt.meanMatrix critRows) C) :
    IsClassPerronPair (branchOrHalt.meanMatrix critRows) C (onesOfSet C) (onesOfSet C) := by
  rw [(critRows_critical_iff C).1 h]; exact critRows_pair_univ
theorem critRows_pairs' (C : Set Unit) (h : branchOrHalt.IsFinishingCriticalClass critRows C) :
    IsClassPerronPair (branchOrHalt.meanMatrix critRows) C (onesOfSet C) (onesOfSet C) := critRows_pairs C h.1
theorem critRows_class_unique (C C' : Set Unit) (h : IsCriticalClass (branchOrHalt.meanMatrix critRows) C)
    (h' : IsCriticalClass (branchOrHalt.meanMatrix critRows) C') : C = C' := by
  rw [(critRows_critical_iff C).1 h, (critRows_critical_iff C').1 h']
theorem critRows_class_unique' (C C' : Set Unit) (h : branchOrHalt.IsFinishingCriticalClass critRows C)
    (h' : branchOrHalt.IsFinishingCriticalClass critRows C') : C = C' := critRows_class_unique C C' h.1 h'.1
theorem critRows_classes_ne (C C' : Set Unit) (h : IsCriticalClass (branchOrHalt.meanMatrix critRows) C)
    (h' : IsCriticalClass (branchOrHalt.meanMatrix critRows) C') : ¬ C ≠ C' := fun k => k (critRows_class_unique C C' h h')
theorem critRows_mass (T : Unit) : DerivationLaw.mass (branchOrHalt.rowsLaw critRows critRows_proper) T = 1 := by
  have h := critRows_extinction T
  rw [extinctionVector_eq_toReal_mass critRows_proper] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h
theorem mixedRows_isSub : DerivationLaw.IsSubcritical (mixed.rowsLaw mixedRows mixedRows_proper) :=
  isSubcritical_rowsLaw mixedRows_proper mixedRows_subcritical
theorem mixedRows_mass (T : Fin 3) : DerivationLaw.mass (mixed.rowsLaw mixedRows mixedRows_proper) T = 1 := DerivationLaw.mass_eq_one _ mixedRows_isSub T
theorem haltRows_isSub : DerivationLaw.IsSubcritical (halt.rowsLaw haltRows haltRows_proper) := isSubcritical_rowsLaw haltRows_proper haltRows_subcritical
theorem haltRows_mass (T : Unit) : DerivationLaw.mass (halt.rowsLaw haltRows haltRows_proper) T = 1 := DerivationLaw.mass_eq_one _ haltRows_isSub T
theorem extinction_one {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (h : G.IsProperLaw Q) (h' : G.IsSubcriticalLaw Q) (R : V) :
    G.extinctionVector Q R = 1 := by
  rw [extinctionVector_eq_toReal_mass h, DerivationLaw.mass_eq_one _ (isSubcritical_rowsLaw h h') R]; rfl
theorem mixedRows_extinction_one (R : Fin 3) : mixed.extinctionVector mixedRows R = 1 := extinction_one mixedRows_proper mixedRows_subcritical R
theorem haltRows_extinction_one (R : Unit) : halt.extinctionVector haltRows R = 1 := extinction_one haltRows_proper haltRows_subcritical R
theorem haltRows_extinction (R : Unit) : 0 < halt.extinctionVector haltRows R := by rw [haltRows_extinction_one]; exact one_pos
theorem subRows_extinction_one (R : Unit) : branchOrHalt.extinctionVector subRows R = 1 := extinction_one subRows_proper subRows_subcritical R
theorem critRows_extinction_pos (R : Unit) : 0 < branchOrHalt.extinctionVector critRows R := by rw [critRows_extinction]; exact one_pos
end
end HY.Store
