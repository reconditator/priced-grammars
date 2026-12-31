import Store10
/- Store11.lean -- eleventh part: solved charges as values of their own; the grammar that stops at once as a countable one; probability measures. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
def mixedCSolved : Fin 3 → ℝ≥0∞ := mixedC.chargedLfp mixedCCharge mixedCShares
theorem mixedCSolved_solved : mixedC.IsSolvedCharge mixedCCharge mixedCShares mixedCSolved := mixedC_lfp
theorem mixedCSolved_pair : mixedC.IsSolvedPair mixedCCharge mixedCShares mixedCSolved := ⟨mixedCShares_unnormalized, mixedC_lfp⟩
theorem mixedCSolved_ne (R : Fin 3) : mixedCSolved R ≠ 0 := (mixedC_lfp.pos R).ne'
theorem mixedCSolved_pos (R : Fin 3) : 0 < mixedCSolved R := mixedC_lfp.pos R
theorem mixedCSolved_top (R : Fin 3) : mixedCSolved R ≠ ⊤ := mixedC_lfp.ne_top R
theorem mixedCSolved_super : mixedC.IsSupersolution mixedCCharge mixedCShares mixedCSolved := mixedC_lfp.fixed.le
theorem mixedCSolved_reach (s : Fin 3) : mixedC.IsSolvedChargeOnReach s mixedCCharge mixedCShares mixedCSolved := mixedC_lfp.isSolvedChargeOnReach
def ladderSolved : ℕ → ℝ≥0∞ := ladder.chargedLfp ladderCharge ladderShares
theorem ladderSolved_solved : ladder.IsSolvedCharge ladderCharge ladderShares ladderSolved := ladder_lfp
theorem ladderSolved_pair : ladder.IsSolvedPair ladderCharge ladderShares ladderSolved := ⟨ladderShares_unnormalized, ladder_lfp⟩
theorem ladderSolved_ne (R : ℕ) : ladderSolved R ≠ 0 := (ladder_lfp.pos R).ne'
theorem ladderSolved_pos (R : ℕ) : 0 < ladderSolved R := ladder_lfp.pos R
theorem ladderSolved_top (R : ℕ) : ladderSolved R ≠ ⊤ := ladder_lfp.ne_top R
theorem ladderSolved_super : ladder.IsSupersolution ladderCharge ladderShares ladderSolved := ladder_lfp.fixed.le
theorem ladderSolved_reach (s : ℕ) : ladder.IsSolvedChargeOnReach s ladderCharge ladderShares ladderSolved := ladder_lfp.isSolvedChargeOnReach
def boomCSolved : Unit → ℝ≥0∞ := boomC.chargedLfp boomCCharge boomCShares
theorem boomCSolved_solved : boomC.IsSolvedCharge boomCCharge boomCShares boomCSolved := boomC_lfp
theorem boomCSolved_pair : boomC.IsSolvedPair boomCCharge boomCShares boomCSolved := ⟨boomCShares_unnormalized, boomC_lfp⟩
theorem boomCSolved_ne (R : Unit) : boomCSolved R ≠ 0 := (boomC_lfp.pos R).ne'
theorem boomCSolved_pos (R : Unit) : 0 < boomCSolved R := boomC_lfp.pos R
theorem boomCSolved_top (R : Unit) : boomCSolved R ≠ ⊤ := boomC_lfp.ne_top R
theorem boomCSolved_super : boomC.IsSupersolution boomCCharge boomCShares boomCSolved := boomC_lfp.fixed.le
/-! ### the grammar that stops at once -/
abbrev haltK : CountableSkeleton Unit := halt.toCountableSkeleton
def haltKLaw : haltK.ProperLaw := halt.toProperLaw haltRows haltRows_proper
def haltKCharge : ∀ R, haltK.Production R → ℝ≥0 := fun _ _ => 1
def haltKShares : ∀ R, haltK.Production R → ℝ≥0∞ := fun _ _ => 1
def haltKSolved : Unit → ℝ≥0∞ := fun _ => 1
theorem haltKCharge_pos : haltK.IsPositiveCharge haltKCharge := fun _ _ => one_pos
theorem haltKCharge_floor : haltK.HasChargeFloor haltKCharge := ⟨1, one_pos, fun _ _ => le_rfl⟩
theorem haltKCharge_ruleFloor : haltK.HasPerRuleChargeFloor haltKCharge := fun _ => ⟨1, one_pos, fun _ => le_rfl⟩
theorem haltKCharge_bounded : haltK.IsBoundedCharge haltKCharge := ⟨1, fun _ _ => le_rfl⟩
theorem haltKShares_unnormalized : haltK.IsUnnormalizedShares haltKShares := fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩
theorem haltK_productive (R : Unit) : haltK.IsProductive R := isProductive_toCountableSkeleton_iff.2 (haltOn_productive Unit R)
theorem haltKShares_scale (R : Unit) : haltK.shareScale haltKShares R = 1 := by
  rw [CountableSkeleton.shareScale_apply]; change ∑' _ : Unit, (1 : ℝ≥0∞) = 1; rw [tsum_fintype]; simp
theorem haltKShares_scale_le (R : Unit) : haltK.shareScale haltKShares R ≤ 1 := (haltKShares_scale R).le
theorem haltKShares_profile : haltK.IsShareProfile haltKShares := ⟨haltKShares_unnormalized, haltKShares_scale⟩
theorem haltKShares_closed : haltK.IsClosedShareProfile haltKShares := haltKShares_scale
theorem haltK_ruleFloor : haltK.HasPositiveRuleFloor haltKCharge haltKShares := by
  intro R; change ∑' _ : Unit, (1 : ℝ≥0∞) / ((1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤; rw [tsum_fintype]; simp
theorem haltK_finite : haltK.HasFiniteProductions := hasFiniteProductions_toCountableSkeleton
theorem haltK_refs : haltK.HasBoundedRefs := hasBoundedRefs_toCountableSkeleton
theorem haltKLaw_positive : CountableSkeleton.IsPositiveLaw haltKLaw := haltRows_positive.isPositiveLaw_toProperLaw haltRows_proper
theorem haltK_lfp : haltK.IsSolvedCharge haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) :=
  CountableSkeleton.isSolvedCharge_chargedLfp haltK_productive haltKShares_unnormalized haltK_ruleFloor
/-! ### the ladder's law and other shares -/
theorem ladderShares_closed : ladder.IsClosedShareProfile ladderShares := ladderShares_scale
theorem mixedCShares_scale (R : Fin 3) : mixedC.shareScale mixedCShares R = 1 := mixedCShares_profile.2 R
theorem mixedCShares_scale_le (R : Fin 3) : mixedC.shareScale mixedCShares R ≤ 1 := (mixedCShares_scale R).le
theorem mixedCShares_closed : mixedC.IsClosedShareProfile mixedCShares := mixedCShares_scale
/-! ### measures -/
section
variable (α : Type*) [MeasurableSpace α] [Nonempty α]
/-- the measure that sits on one point -/
def pointMass : Measure α := Measure.dirac (Classical.arbitrary α)
instance : IsProbabilityMeasure (pointMass α) := by unfold pointMass; infer_instance
theorem pointMass_prob : IsProbabilityMeasure (pointMass α) := inferInstance
def pointLaw : ProbabilityMeasure α := ⟨pointMass α, inferInstance⟩
def pointPMF : PMF α := PMF.pure (Classical.arbitrary α)
end
/-! ### a system of one equation, and matrices of one entry -/
/-- `x = 1/2 x² + 1/2` -/
def halfSystem : MonotonePolySystem Unit := branchOrHalt.offspringSystem critRows critRows_proper.1
/-- `x_R = 1` -/
def constSystem (V : Type*) : MonotonePolySystem V where
  Monomial _ := Unit
  monomialFintype _ := inferInstance
  coeff _ _ := 1
  coeff_nonneg _ _ := zero_le_one
  exponent _ _ _ := 0
def matOne : Matrix Unit Unit ℝ := fun _ _ => 1
def matHalf : Matrix Unit Unit ℝ := fun _ _ => 1 / 2
def matTwo : Matrix Unit Unit ℝ := fun _ _ => 2
theorem matOne_nonneg (i j : Unit) : 0 ≤ matOne i j := zero_le_one
theorem matOne_pos (i j : Unit) : 0 < matOne i j := one_pos
theorem matOne_primitive : matOne.IsPrimitive := ⟨matOne_nonneg, 1, one_pos, fun _ _ => by simp [matOne]⟩
theorem matOne_irreducible : matOne.IsIrreducible := matOne_primitive.isIrreducible
theorem matOne_radius : matOne.realRadius = 1 := (Matrix.realRadius_unit (matOne_nonneg _ _)).trans rfl
theorem matHalf_nonneg (i j : Unit) : 0 ≤ matHalf i j := by norm_num [matHalf]
theorem matHalf_pos (i j : Unit) : 0 < matHalf i j := by norm_num [matHalf]
theorem matHalf_primitive : matHalf.IsPrimitive := ⟨matHalf_nonneg, 1, one_pos, fun _ _ => by simp [matHalf]⟩
theorem matHalf_irreducible : matHalf.IsIrreducible := matHalf_primitive.isIrreducible
theorem matHalf_radius : matHalf.realRadius = 1 / 2 := (Matrix.realRadius_unit (matHalf_nonneg _ _)).trans rfl
theorem matHalf_radius_lt : matHalf.realRadius < 1 := by rw [matHalf_radius]; norm_num
theorem matTwo_nonneg (i j : Unit) : 0 ≤ matTwo i j := by norm_num [matTwo]
theorem matTwo_primitive : matTwo.IsPrimitive := ⟨matTwo_nonneg, 1, one_pos, fun _ _ => by simp [matTwo]⟩
theorem matTwo_irreducible : matTwo.IsIrreducible := matTwo_primitive.isIrreducible
theorem matTwo_radius : matTwo.realRadius = 2 := (Matrix.realRadius_unit (matTwo_nonneg _ _)).trans rfl
theorem matTwo_radius_gt : 1 < matTwo.realRadius := by rw [matTwo_radius]; norm_num
end
end HY.Store
