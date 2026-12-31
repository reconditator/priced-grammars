import Store4
/- Store5.lean -- fifth part: numbers below the radius of convergence and above the abscissa, for the mixed grammar. -/
open PricedGrammars MeasureTheory CriticalPair Condensation
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
theorem exists_below {V : Type} [Fintype V] (G : Skeleton V) {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ENNReal.ofReal x < G.sizeWall ω s := by
  obtain ⟨y, -, h0, h1⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min (Skeleton.sizeWall_pos hω s) (ENNReal.ofReal_pos.2 (one_half_pos (α := ℝ))))
  have h2 := (h1.trans_le (min_le_right _ _))
  exact ⟨y, ENNReal.ofReal_pos.1 h0, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h2 |>.trans (by norm_num), h1.trans_le (min_le_left _ _)⟩
theorem below_two : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ENNReal.ofReal x < mixed.sizeWall mixed.unitCharge 0 ∧ ENNReal.ofReal x < mixed.sizeWall mixedRows 0 := by
  obtain ⟨x, h0, h1, h2⟩ := exists_below mixed (ω := mixed.unitCharge) (fun _ _ => zero_le_one) 0
  obtain ⟨y, k0, k1, k2⟩ := exists_below mixed (ω := mixedRows) mixedRows_nonneg 0
  exact ⟨min x y, lt_min h0 k0, (min_le_left _ _).trans_lt h1, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt h2,
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt k2⟩
/-- a point below the radius of convergence of the mixed grammar's counting series and of its law's size series -/
def mixedX : ℝ := below_two.choose
theorem mixedX_pos : 0 < mixedX := below_two.choose_spec.1
theorem mixedX_nonneg : 0 ≤ mixedX := mixedX_pos.le
theorem mixedX_lt_one : mixedX < 1 := below_two.choose_spec.2.1
theorem mixedX_unit : ENNReal.ofReal mixedX < mixed.sizeWall mixed.unitCharge 0 := below_two.choose_spec.2.2.1
theorem mixedX_rows : ENNReal.ofReal mixedX < mixed.sizeWall mixedRows 0 := below_two.choose_spec.2.2.2
end
end HY.Store
