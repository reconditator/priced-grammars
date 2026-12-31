import Book
import Deep
import Sat
/- Planted.lean -- statements that are true and say nothing, planted to see that the check reports them; and one sound statement. -/
open PricedGrammars
open scoped ENNReal NNReal
namespace Planted
/-- contradictory hypotheses, visible -/
theorem clash_order {p : ℝ} (h : 0 < p) (h' : p < 0) : p = 17 := absurd h (not_lt.2 h'.le)
/-- contradictory hypotheses, in the program's words: a finite expected charge everywhere and a rule that is not productive -/
theorem clash_productive {V : Type*} [Fintype V] (G : Skeleton V) (hG : G.Productive) (R : V) (hR : ¬ G.IsProductive R) :
    G.n R = 17 := absurd (hG R) hR
/-- holds only on the empty case: a skeleton none of whose rules has a production does not exist unless there is no rule -/
theorem only_empty {V : Type*} [Fintype V] (G : Skeleton V) (h : ∀ R, IsEmpty (G.Production R)) (R S : V) : R = S :=
  ((h R).false (G.nonempty R).some).elim
/-- holds only with no rule at all, and nobody says a rule is there -/
theorem only_no_rule {V : Type*} [Fintype V] (G : Skeleton V) (γ : G.ProdFun) (h : ∀ R p, γ R p < 0 ∧ G.IsPositiveCharge γ) :
    ∀ R, G.n R = 17 := fun R => (lt_asymm (h R (G.nonempty R).some).1 ((h R (G.nonempty R).some).2 R _)).elim
/-- the clash sits inside the conclusion -/
theorem clash_inside {V : Type*} [Fintype V] (G : Skeleton V) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) :
    G.IsPositiveCharge γ ∧ ∀ R p, γ R p = 0 → G.n R = 17 := ⟨hγ, fun R p h => absurd h (hγ R p).ne'⟩
/-- contradictory by a theorem of the library: at a finite wall of the unit charge the expected size is unbounded -/
theorem clash_library {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s)
    (ρ : ℝ) (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ)
    (hS : (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s), G.sizeTiltExpectedSize G.unitCharge y s) ≠ ⊤) :
    G.n s = 17 := absurd (by first | exact Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW | exact Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hpre hW) hS
/-- sound -/
theorem sound {V : Type*} [Fintype V] (G : Skeleton V) (γ : G.ProdFun) (hG : G.Productive) (hγ : G.IsPositiveCharge γ) :
    G.Productive ∧ ∀ R p, 0 ≤ γ R p := ⟨hG, fun R p => (hγ R p).le⟩
/-- as a statement of the Book once stood: a finite supremum beside a finite wall, inside the conclusion -/
theorem f1_as_it_stood {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    (∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall G.unitCharge s → G.sizeTiltExpectedSize G.unitCharge x s ≠ ⊤) ∧
    (∀ ρ : ℝ, G.sizeWall G.unitCharge s = ENNReal.ofReal ρ →
      (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s), G.sizeTiltExpectedSize G.unitCharge y s) ≠ ⊤ →
      BranchingGap.sizeTransform G G.unitCharge ρ s ≠ ⊤ ∧ G.IsProperLaw (G.sizeTiltRows G.unitCharge ρ) ∧
      G.sizeTiltExpectedSize G.unitCharge ρ s =
        (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s), G.sizeTiltExpectedSize G.unitCharge y s)) :=
  ⟨fun _ hx hw => Skeleton.sizeTiltExpectedSize_unitCharge_ne_top_of_lt_sizeWall hG hpre hx hw s, fun ρ hW hS => absurd
    (by first | exact Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW | exact Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hpre hW) hS⟩
/-- two conditions in different notions: a subcritical law, and a spectral radius of its mean matrix of one or more -/
theorem clash_two_notions {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsSubcriticalLaw Q)
    (h : 1 ≤ (G.meanMatrix Q).realRadius) (s : V) : G.n s = 17 := absurd ((Matrix.realRadius_lt_one_iff _).2 hQ) (not_lt.2 h)
/-- a case split one side of which is empty: every rule has a production -/
theorem clash_empty_side {V : Type*} [Fintype V] (G : Skeleton V) (R : V) : (G.n R = 0 → R ≠ R) ∧ (0 < G.n R → G.n R ≠ 0) :=
  ⟨fun h => absurd h (G.n_ne_zero R), fun h => h.ne'⟩
/-- an existence in an assumption: a positive charge, and a production that costs nothing -/
theorem clash_exists {V : Type*} [Fintype V] (G : Skeleton V) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (h : ∃ R p, γ R p = 0) (s : V) :
    G.n s = 17 := by obtain ⟨R, p, h⟩ := h; exact absurd h (hγ R p).ne'
open HY.Deep in
/-- a clash two theorems deep: the search finds it -/
theorem clash_two_deep {n : ℕ} (h : Zero n) (h' : ¬ Two n) : n = 17 := absurd (two_of_one (one_of_zero h)) h'
open HY.Deep in
/-- a clash three theorems deep: past the end of the search, so it must come out as undecided, not as right -/
theorem clash_three_deep {n : ℕ} (h : Zero n) (h' : ¬ Three n) : n = 17 := absurd (three_of_two (two_of_one (one_of_zero h))) h'
end Planted
/-- a false instance, by `sorry`: it must not count -/
theorem HY.Hand.false_instance : sat% Planted.clash_three_deep "AAA" := sorry
