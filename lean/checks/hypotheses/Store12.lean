import Store11
/- Store12.lean -- twelfth part: the identity as a merge, a refinement, an isomorphism; a skeleton with infinitely many productions;
   finishing laws of the countable grammars. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
section Ident
variable {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
@[reducible] def idCoarsening : GrammarCoarsening.Coarsening G G where
  vmap := id
  emap _ p := p
  ref _ _ := Equiv.refl _
  ref_fst _ _ _ := rfl
@[reducible] def idMerge : G.SkeletonMerge G s s where
  toCoarsening := idCoarsening G
  vmap_surjective := Function.surjective_id
  vmap_start := rfl
  start_fiber _ h := h
  emap_bijective _ := Function.bijective_id
  cost_eq _ _ := rfl
@[reducible] def idFine : Merge G s G where
  toCoarsening := idCoarsening G
  vmap_surjective := Function.surjective_id
  start_fiber _ h := h
  emap_onto A q := ⟨A, q, rfl⟩
theorem idFine_bisim : (idFine G s).IsBisimulation := fun _ => Function.bijective_id
theorem idFine_vmap (R : V) : (idFine G s).vmap R = R := rfl
theorem idFine_cost (R : V) (p : G.Production R) : G.cost ((idFine G s).vmap R) ((idFine G s).emap R p) = G.cost R p := rfl
@[reducible] def idRefinement : GrammarCoarsening.Refinement G s G s where
  toCoarsening := idCoarsening G
  vmap_surjective := Function.surjective_id
  emap_surjective _ := Function.surjective_id
  vmap_start := rfl
  eq_start_of_vmap_eq _ h := h
@[reducible] def idIso : G.SkeletonIso G s s where
  ruleEquiv := Equiv.refl _
  ruleEquiv_start := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl
def idChange : GrammarChange G G := ⟨some⟩
end Ident
@[reducible] def idRuleIso {V : Type*} (G : CountableSkeleton V) : G.SkeletonRuleIso G where
  ruleEquiv := Equiv.refl _
  productionEquiv _ := Equiv.refl _
  refEquiv _ _ _ := Equiv.refl _

/-! ### countably many productions at the one rule, each of them stopping -/
@[reducible] def wide : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := ⟨0⟩
  mult _ _ := 0
theorem wide_infinite (R : Unit) : Infinite (wide.Production R) := (inferInstance : Infinite ℕ)
theorem wide_productive (R : Unit) : wide.IsProductive R := .step (G := wide) (0 : ℕ) fun S h => absurd rfl h
def wideCharge : ∀ R, wide.Production R → ℝ≥0 := fun _ _ => 1
def wideShares : ∀ R, wide.Production R → ℝ≥0∞ := fun _ (p : ℕ) => 2⁻¹ ^ (p + 1)
theorem wideShares_sum (R : Unit) : ∑' p, wideShares R p = 1 := by
  change ∑' p : ℕ, (2⁻¹ : ℝ≥0∞) ^ (p + 1) = 1
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
theorem wideCharge_pos : wide.IsPositiveCharge wideCharge := fun _ _ => one_pos
theorem wideCharge_floor : wide.HasChargeFloor wideCharge := ⟨1, one_pos, fun _ _ => le_rfl⟩
theorem wideShares_unnormalized : wide.IsUnnormalizedShares wideShares := fun _ p => by
  change 0 < (2⁻¹ : ℝ≥0∞) ^ ((p : ℕ) + 1) ∧ (2⁻¹ : ℝ≥0∞) ^ ((p : ℕ) + 1) ≠ ⊤
  exact ⟨ENNReal.pow_pos (by simp) _, ENNReal.pow_ne_top (by simp)⟩
theorem wideShares_scale (R : Unit) : wide.shareScale wideShares R = 1 := by
  rw [CountableSkeleton.shareScale_apply]; exact wideShares_sum R
theorem wideShares_profile : wide.IsShareProfile wideShares := ⟨wideShares_unnormalized, wideShares_scale⟩
def wideLaw : wide.ProperLaw := wideShares_profile.rootChoiceLaw
/-! ### laws that finish -/
theorem haltKLaw_finishing : haltK.IsFinishing haltKLaw.rows := by
  funext R; exact extinctionVector_toProperLaw_eq_one haltRows_proper haltRows_isSub R
theorem subLaw_finishing : boomC.IsFinishing subLaw.rows := by
  funext R; exact extinctionVector_toProperLaw_eq_one subRows_proper (isSubcritical_rowsLaw subRows_proper subRows_subcritical) R
theorem mixedCLaw_finishing : mixedC.IsFinishing mixedCLaw.rows := by
  funext R; exact extinctionVector_toProperLaw_eq_one mixedPriced_proper (isSubcritical_rowsLaw mixedPriced_proper mixedPriced_subcritical) R
theorem haltKLaw_charge : haltK.HasFiniteExpectedCharge (halt.toCountableCharge haltRows) haltKLaw.rows :=
  (hasFiniteExpectedCharge_toCountableSkeleton_iff haltRows_charge haltRows_proper).2 haltRows_subcritical
theorem boomC_refs_two : boomC.RefsBoundedBy 2 := by
  intro R p
  change (branchOrHalt.toCountableSkeleton.refCount p) ≤ 2
  rw [CountableSkeleton.refCount]
  exact le_of_eq_of_le (Finsupp.degree_eq_sum _) (by change ∑ S : Unit, (if (p : ℕ) = 0 then 2 else 0) ≤ 2; simp; split_ifs <;> simp)
end
end HY.Store
