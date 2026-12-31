import Store7
import Sat
/- Hand.lean -- instances written by hand, each for one branch of one statement: `sat% <statement> "<path>"` reads the assumptions off the
   statement itself, so a statement that changes loses its instance.  No `sorry` counts. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation HY.Store Filter Topology
open scoped ENNReal NNReal
set_option linter.all false
namespace HY.Hand
/-- a point below the radius of convergence -/
theorem below {V : Type} [Fintype V] (G : Skeleton V) {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s := by
  obtain ⟨y, -, h0, h1⟩ := ENNReal.lt_iff_exists_real_btwn.1 (Book.ChapterI.sizeWall_pos G ω hω s)
  exact ⟨y, ENNReal.ofReal_pos.1 h0, h1⟩

theorem boltzmann_uniform : sat% PricedGrammars.Book.ChapterI.boltzmann_uniform_within_sizes "AAAAAAAAAAA1AAAA" := by
  obtain ⟨x, hx, hxw⟩ := below mixed (ω := mixed.unitCharge) (fun _ _ => zero_le_one) 0
  exact ⟨Fin 3, inferInstance, inferInstance, mixed, mixed_productive, 0, mixed_preconditioned, x, hx, hxw,
    (Book.ChapterI.sizeTiltRows_unitCharge_chartInv_unique mixed mixed_productive 0 mixed_preconditioned x hx hxw).1,
    0, _, mixedTree, rfl, trivial⟩

open Book.ChapterI in
theorem supCond : ∃ hq0 : 0 < branchOrHalt.extinctionVector superRows (),
    (Book.ChapterI.conditionedSkeleton branchOrHalt superRows () superRows_proper hq0).IsSubcriticalLaw
      (Book.ChapterI.conditionedRows branchOrHalt superRows () superRows_proper hq0) := by
  refine ⟨superRows_extinction_pos (), ?_⟩
  refine (Book.ChapterI.isSubcriticalLaw_precondition_extinctionDualRows_iff branchOrHalt superRows superRows_proper () (superRows_extinction_pos ())).2 ?_
  intro R hR
  exact absurd (hR R (mem_component_self _ _)) (superRows_extinction_lt _).ne
theorem existsUnique_dual : sat% PricedGrammars.Book.ChapterI.existsUnique_chart_eq_extinctionDualRows "AAAAAAAAAAAA" :=
  ⟨Unit, inferInstance, inferInstance, branchOrHalt, branchOrHalt_productive, superRows, superRows_proper, superRows_positive,
    superRows_irreducible, superRows_one_lt, fun _ _ => 1, fun _ _ => one_pos, trivial⟩
theorem safe_dual : sat% PricedGrammars.Book.ChapterI.safe_extinctionDualRows_of_isIrreducible "AAAAAAAAAA" :=
  ⟨Unit, inferInstance, inferInstance, branchOrHalt, branchOrHalt_productive, superRows, superRows_proper, superRows_positive,
    superRows_irreducible, superRows_one_lt, trivial⟩
theorem sizeWall_pos : sat% PricedGrammars.Book.ChapterI.sizeWall_pos "AAAAA" :=
  ⟨Fin 3, inferInstance, mixed, mixedRows, mixedRows_nonneg, trivial⟩
theorem keepsOdds₁ : sat% PricedGrammars.Book.ChapterI.conditioned_keepsOdds "AAAAAAAAA21AA" := by
  obtain ⟨h0, h⟩ := supCond
  let τ : branchOrHalt.Derivation () := someDerivation branchOrHalt (branchOrHalt_productive ())
  exact ⟨Unit, inferInstance, inferInstance, branchOrHalt, superRows, superRows_proper, (), h0, h, τ, τ, trivial⟩
theorem keepsOdds₂ : sat% PricedGrammars.Book.ChapterI.conditioned_keepsOdds "AAAAAAAAA221A" := by
  obtain ⟨h0, h⟩ := supCond
  exact ⟨Unit, inferInstance, inferInstance, branchOrHalt, superRows, superRows_proper, (), h0, h,
    someDerivation branchOrHalt (branchOrHalt_productive ()), trivial⟩
/-- doubling the charge of one production -/
theorem recharge₁ : sat% PricedGrammars.Book.ChapterI.recharge_chart_lt "AAAAAAAAAAAAAAA" := by
  classical
  refine ⟨Fin 3, inferInstance, mixed, 0, mixedCharge, fun R p => if (⟨R, p⟩ : Σ R, mixed.Production R) = ⟨1, (0 : Fin 3)⟩ then 1 else mixedCharge R p,
    mixedShares, mixed_admissible mixedCharge_pos, mixedShares_isShareVector, 1, (0 : Fin 3), ?_, ?_, ?_, ?_, trivial⟩
  · intro T q h; simp only [if_neg h]
  · simp
  · simp [mixedCharge]
  · change 2 ≤ Fintype.card (Fin 3); simp
theorem recharge₂ : sat% PricedGrammars.Book.ChapterI.recharge_chart_rival_lt "AAAAAAAAAAAAAAAA" := by
  classical
  refine ⟨Fin 3, inferInstance, mixed, 0, mixedCharge, fun R p => if (⟨R, p⟩ : Σ R, mixed.Production R) = ⟨1, (0 : Fin 3)⟩ then 1 else mixedCharge R p,
    mixedShares, mixed_admissible mixedCharge_pos, mixedShares_isShareVector, 1, (0 : Fin 3), ?_, ?_, ?_, (1 : Fin 3), ?_, trivial⟩
  · intro T q h; simp only [if_neg h]
  · simp
  · simp [mixedCharge]
  · exact Fin.ne_of_val_ne (by norm_num)
theorem defaultTarget : sat% PricedGrammars.Book.ChapterI.sizeTilt_defaultTarget "AAAAAAA" := by
  refine ⟨Unit, inferInstance, branchOrHalt, critRows, critRows_nonneg, (), Or.inl ?_, trivial⟩
  have e : critRows = Book.ChapterI.witnessCriticalLaw := by
    funext R p; simp only [critRows, boomRows, Book.ChapterI.witnessCriticalLaw]; split_ifs <;> norm_num
  rw [e]; exact (Book.ChapterI.witness_branchOrHalt_critical_sizeTarget.2.1).le
theorem critTarget₁ : sat% PricedGrammars.Book.ChapterI.witness_branchOrHalt_critical_sizeTarget "1AAA" := ⟨1 / 2, by norm_num, by norm_num, trivial⟩
theorem closest : sat% PricedGrammars.Book.ChapterI.sizeTiltRows_closest "AAAAAAA" := by
  obtain ⟨x, hx⟩ := below mixed (ω := mixedRows) mixedRows_nonneg 0
  exact ⟨Fin 3, inferInstance, mixed, mixedRows, mixedRows_nonneg, 0, x, trivial⟩
end HY.Hand
