import Store2
/- Store3.lean -- third part: pointwise facts of the mixed grammar; the grammar "branch or halt" at a critical and at a
   supercritical law. -/
open PricedGrammars MeasureTheory CriticalPair
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section

theorem nonempty_sigma {V : Type*} [Fintype V] (G : Skeleton V) (R : V) : Nonempty (Σ R : V, G.Production R) :=
  ⟨⟨R, (G.nonempty R).some⟩⟩
instance : Nonempty ((R : Fin 3) × mixed.Production R) := nonempty_sigma mixed 0
instance : Nonempty ((R : Unit) × branchOrHalt.Production R) := nonempty_sigma branchOrHalt ()
instance : DecidableRel (α := Fin 3) (· ≤ ·) := inferInstance

theorem mixedCharge_apply_pos (R : Fin 3) (p : mixed.Production R) : 0 < mixedCharge R p := mixedCharge_pos R p
theorem mixedCharge_one_le (R : Fin 3) (p : mixed.Production R) : 1 ≤ mixedCharge R p := by
  have h : (0 : ℝ) ≤ (R : ℕ) := Nat.cast_nonneg _
  have h' : (0 : ℝ) ≤ (show Fin 3 from p : ℕ) := Nat.cast_nonneg _
  change (1 : ℝ) ≤ 1 + (R : ℕ) + (show Fin 3 from p : ℕ); linarith
theorem mixedCharge_half_le (R : Fin 3) (p : mixed.Production R) : 1 / 2 ≤ mixedCharge R p := le_trans (by norm_num) (mixedCharge_one_le R p)
theorem mixedCharge_apply_nonneg (R : Fin 3) (p : mixed.Production R) : 0 ≤ mixedCharge R p := (mixedCharge_pos R p).le
theorem mixedShares_apply_pos (R : Fin 3) (p : mixed.Production R) : 0 < mixedShares R p := mixedShares_isShareVector.1 R p
theorem mixedShares_apply_nonneg (R : Fin 3) (p : mixed.Production R) : 0 ≤ mixedShares R p := (mixedShares_apply_pos R p).le
theorem mixedShares_unnormalized : mixed.IsUnnormalizedShares mixedShares := mixedShares_isShareVector.1
theorem mixedShares_sum (R : Fin 3) : ∑ p : mixed.Production R, mixedShares R p = (mixed.n R : ℝ) := mixedShares_isShareVector.2 R
theorem mixedShares_sum_le (R : Fin 3) : ∑ p : mixed.Production R, mixedShares R p ≤ (mixed.n R : ℝ) := (mixedShares_sum R).le
theorem mixedShares_rational (R : Fin 3) (p : mixed.Production R) : ∃ q : ℚ, mixedShares R p = q := by
  change Fin 3 at p
  fin_cases p
  · exact ⟨1/2, by simp [mixedShares]⟩
  · exact ⟨1, by simp [mixedShares]⟩
  · exact ⟨3/2, by simp [mixedShares]⟩
theorem mixedCharge_rational (R : Fin 3) (p : mixed.Production R) : ∃ q : ℚ, mixedCharge R p = q := by
  change Fin 3 at p
  exact ⟨1 + ((R : ℕ) : ℚ) + ((p : ℕ) : ℚ), by simp [mixedCharge]⟩

/-- the rows of the priced mixed grammar -/
def mixedRows : mixed.ProdFun := mixedPriced.output
theorem mixedRows_proper : mixed.IsProperLaw mixedRows := mixedPriced_proper
theorem mixedRows_positive : mixed.IsPositiveLaw mixedRows := mixedPriced_positive
theorem mixedRows_subcritical : mixed.IsSubcriticalLaw mixedRows := mixedPriced_subcritical
theorem mixedRows_drawn : mixed.IsDrawnRows mixedRows := priced_drawn mixed mixedPriced
theorem mixedRows_extinction (R : Fin 3) : 0 < mixed.extinctionVector mixedRows R := mixedPriced_extinction R
/-- the solved charge of the mixed grammar -/
def mixedSolved : Fin 3 → ℝ := mixedPriced.solvedCharge
theorem mixedSolved_pos (R : Fin 3) : 0 < mixedSolved R := mixedPriced.solvedCharge_pos R
theorem mixedSolved_nonneg (R : Fin 3) : 0 ≤ mixedSolved R := (mixedSolved_pos R).le
theorem mixedSolved_fixed : mixed.IsNonnegFixedPoint mixedCharge mixedShares mixedSolved :=
  fixed_solve mixed mixedCharge_pos mixedShares_isShareVector mixed_productive
theorem mixedSolved_super : mixed.IsSupersolution mixedCharge mixedShares mixedSolved := mixedSolved_fixed.isSupersolution

/-- the solved charge at equal shares -/
def equalSolved : Fin 3 → ℝ := mixed.chargedLfp mixedCharge mixed.equalShares
theorem equalSolved_fixed : mixed.IsNonnegFixedPoint mixedCharge mixed.equalShares equalSolved :=
  fixed_solve mixed mixedCharge_pos (m := mixed.equalShares) (Skeleton.isShareVector_equalShares (G := mixed)) mixed_productive
theorem mixedRows_radius : (mixed.meanMatrix mixedRows).realRadius ≤ 1 := ((Matrix.realRadius_lt_one_iff _).2 mixedRows_subcritical).le
theorem mixedRows_radius_lt : (mixed.meanMatrix mixedRows).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 mixedRows_subcritical

/-! ### branch or halt: `S → S S | ε` with the branch at probability `a` -/
def boomRows (a : ℝ) : branchOrHalt.ProdFun := fun _ p => if (p : ℕ) = 0 then a else 1 - a
theorem boom_proper {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : branchOrHalt.IsProperLaw (boomRows a) := by
  constructor
  · intro R p; simp only [boomRows]; split_ifs <;> linarith
  · intro R; change ∑ p : Fin 2, (if (p : ℕ) = 0 then a else 1 - a) = 1; simp
theorem boom_mean (a : ℝ) : branchOrHalt.meanMatrix (boomRows a) = Matrix.of fun _ _ => 2 * a := by
  funext R S
  rw [Skeleton.meanMatrix_apply]
  change ∑ p : Fin 2, (if (p : ℕ) = 0 then a else 1 - a) * ((if (p : ℕ) = 0 then 2 else 0 : ℕ) : ℝ) = 2 * a
  simp [mul_comm]
theorem boom_radius {a : ℝ} (h0 : 0 ≤ a) : (branchOrHalt.meanMatrix (boomRows a)).realRadius = 2 * a := by
  rw [boom_mean, Matrix.realRadius_unit (by simpa using h0)]; simp
theorem boom_primitive {a : ℝ} (h0 : 0 < a) : (branchOrHalt.meanMatrix (boomRows a)).IsPrimitive := by
  rw [boom_mean]; exact ⟨fun _ _ => by simpa using h0.le, 1, one_pos, fun _ _ => by simpa using h0⟩

/-- the critical law -/
def critRows : branchOrHalt.ProdFun := boomRows (1 / 2)
theorem critRows_proper : branchOrHalt.IsProperLaw critRows := boom_proper (by norm_num) (by norm_num)
theorem critRows_positive : branchOrHalt.IsPositiveLaw critRows := fun _ p => by
  simp only [critRows, boomRows]; split_ifs <;> norm_num
theorem critRows_radius : (branchOrHalt.meanMatrix critRows).realRadius = 1 := (boom_radius (by norm_num)).trans (by norm_num)
theorem critRows_primitive : (branchOrHalt.meanMatrix critRows).IsPrimitive := boom_primitive (by norm_num)
theorem critRows_irreducible : (branchOrHalt.meanMatrix critRows).IsIrreducible := critRows_primitive.isIrreducible
theorem critRows_right : Matrix.mulVec (branchOrHalt.meanMatrix critRows) (fun _ => 1) = fun _ => 1 := by
  rw [critRows, boom_mean]; ext; simp [Matrix.mulVec, dotProduct]
theorem critRows_left : Matrix.vecMul (fun _ => 1) (branchOrHalt.meanMatrix critRows) = fun _ => 1 := by
  rw [critRows, boom_mean]; ext; simp [Matrix.vecMul, dotProduct]
theorem unit_dot : dotProduct (fun _ : Unit => (1 : ℝ)) (fun _ => 1) = 1 := by simp [dotProduct]

/-- the supercritical law, `3/4` on the branch -/
def superRows : branchOrHalt.ProdFun := boomRows (3 / 4)
theorem superRows_proper : branchOrHalt.IsProperLaw superRows := boom_proper (by norm_num) (by norm_num)
theorem superRows_positive : branchOrHalt.IsPositiveLaw superRows := fun _ p => by
  simp only [superRows, boomRows]; split_ifs <;> norm_num
theorem superRows_radius : (branchOrHalt.meanMatrix superRows).realRadius = 3 / 2 := (boom_radius (by norm_num)).trans (by norm_num)
theorem superRows_one_lt : 1 < (branchOrHalt.meanMatrix superRows).realRadius := by rw [superRows_radius]; norm_num
theorem superRows_primitive : (branchOrHalt.meanMatrix superRows).IsPrimitive := boom_primitive (by norm_num)
theorem superRows_irreducible : (branchOrHalt.meanMatrix superRows).IsIrreducible := superRows_primitive.isIrreducible
theorem superRows_right : Matrix.mulVec (branchOrHalt.meanMatrix superRows) (fun _ => 1) = (3 / 2 : ℝ) • fun _ => 1 := by
  rw [superRows, boom_mean]; ext; simp [Matrix.mulVec, dotProduct]; norm_num
theorem superRows_left : Matrix.vecMul (fun _ => 1) (branchOrHalt.meanMatrix superRows) = (3 / 2 : ℝ) • fun _ => 1 := by
  rw [superRows, boom_mean]; ext; simp [Matrix.vecMul, dotProduct]; norm_num

/-- the subcritical law, `1/4` on the branch -/
def subRows : branchOrHalt.ProdFun := boomRows (1 / 4)
theorem subRows_proper : branchOrHalt.IsProperLaw subRows := boom_proper (by norm_num) (by norm_num)
theorem subRows_positive : branchOrHalt.IsPositiveLaw subRows := fun _ p => by
  simp only [subRows, boomRows]; split_ifs <;> norm_num
theorem subRows_radius : (branchOrHalt.meanMatrix subRows).realRadius = 1 / 2 := (boom_radius (by norm_num)).trans (by norm_num)
theorem subRows_primitive : (branchOrHalt.meanMatrix subRows).IsPrimitive := boom_primitive (by norm_num)
theorem subRows_irreducible : (branchOrHalt.meanMatrix subRows).IsIrreducible := subRows_primitive.isIrreducible

theorem super_iterate (k : ℕ) (R : Unit) : 0 ≤ (branchOrHalt.generatingMap superRows)^[k] 0 R ∧
    (branchOrHalt.generatingMap superRows)^[k] 0 R ≤ 1 / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set q := (branchOrHalt.generatingMap superRows)^[k] 0 with hq
    have h : branchOrHalt.generatingMap superRows q R = 3 / 4 * q R ^ 2 + 1 / 4 := by
      rw [Skeleton.generatingMap]
      change ∑ p : Fin 2, (if (p : ℕ) = 0 then (3/4 : ℝ) else 1 - 3/4) * ∏ S : Unit, q S ^ (if (p : ℕ) = 0 then 2 else 0) = _
      simp; norm_num
    rw [h]; constructor
    · positivity
    · nlinarith [ih.1, ih.2]
theorem superRows_extinction_lt (R : Unit) : branchOrHalt.extinctionVector superRows R < 1 := by
  refine lt_of_le_of_lt (b := 1 / 3) ?_ (by norm_num)
  exact ciSup_le fun k => (super_iterate k R).2
theorem superRows_extinction_pos (R : Unit) : 0 < branchOrHalt.extinctionVector superRows R := by
  refine lt_of_lt_of_le ?_ (le_ciSup (f := fun k => (branchOrHalt.generatingMap superRows)^[k] 0 R) ⟨1 / 3, by rintro _ ⟨k, rfl⟩; exact (super_iterate k R).2⟩ 1)
  simp only [Function.iterate_one, Skeleton.generatingMap]
  change 0 < ∑ p : Fin 2, (if (p : ℕ) = 0 then (3/4 : ℝ) else 1 - 3/4) * ∏ S : Unit, (0 : Unit → ℝ) S ^ (if (p : ℕ) = 0 then 2 else 0)
  simp; norm_num
theorem critRows_extinction (R : Unit) : branchOrHalt.extinctionVector critRows R = 1 := by
  have e : critRows = branchOrHaltLaw := by funext R p; simp only [critRows, boomRows, branchOrHaltLaw]; split_ifs <;> norm_num
  rw [e, Skeleton.extinctionVector_eq_toReal_mass isProperLaw_branchOrHaltLaw, mass_rowsLaw_branchOrHaltLaw]; rfl
end
end HY.Store
