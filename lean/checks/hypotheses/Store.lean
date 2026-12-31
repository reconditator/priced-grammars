import Book
/- Store.lean -- the standard inhabitants: small grammars with a charge, shares, a law and a start, and what is true of them.
   Everything here is proved; the search uses these before the library's own witnesses.

   mixed   three rules, three productions each: the start `0 → 1 2 | 2 2 | ε` is acyclic and branches; `1 → 1 2 | 2 | ε` has a stay
           beside another reference; `2 → 2 | ε | ε` has a pure stay and two exits.  Reachable from 0, productive, two cyclic
           components, one of them below the other.  -/
open PricedGrammars
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section

/-! ### Constructions that work on every skeleton -/
section Any
variable {V : Type*} [Fintype V] (G : Skeleton V)

theorem share_one : G.IsShareVector (fun _ _ => 1) := by
  refine ⟨fun _ _ => one_pos, fun R => ?_⟩
  simp [Skeleton.n]

theorem share_unnormalized {m : G.ProdFun} (h : G.IsShareVector m) : G.IsUnnormalizedShares m := h.1

theorem charge_one : G.IsPositiveCharge (fun _ _ => 1) := fun _ _ => one_pos

theorem fixed_solve {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (hG : G.Productive) :
    G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG

/-- the priced grammar at a charge and a share vector -/
def priced (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) : G.PricedGrammar :=
  ⟨γ, m, G.chargedLfp γ m, hγ, hm, fixed_solve G hγ hm hG⟩

/-- every production of a rule equally likely -/
def uniform : G.ProdFun := fun R _ => (G.n R : ℝ)⁻¹
theorem uniform_pos : G.IsPositiveLaw (uniform G) := fun R _ => inv_pos.2 (Nat.cast_pos.2 (G.n_pos R))
theorem uniform_nonneg : ∀ R (p : G.Production R), 0 ≤ uniform G R p := fun R p => (uniform_pos G R p).le
theorem uniform_sum : ∀ R, ∑ p : G.Production R, uniform G R p = 1 := fun R => by
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (G.n_ne_zero R))
theorem uniform_proper : G.IsProperLaw (uniform G) := ⟨uniform_nonneg G, uniform_sum G⟩

theorem priced_drawn [DecidableEq V] (P : G.PricedGrammar) : G.IsDrawnRows P.output := Or.inl ⟨P, rfl⟩

/-- some derivation from a productive rule -/
def someDerivation [DecidableEq V] {R : V} (h : G.IsProductive R) : G.Derivation R := ((Skeleton.nonempty_derivation_iff (G := G) R).2 h).some

end Any

/-! ### The mixed grammar -/

def mixedMult : Fin 3 → Fin 3 → Fin 3 → ℕ
  | 0 => ![![0, 1, 1], ![0, 0, 2], ![0, 0, 0]]
  | 1 => ![![0, 1, 1], ![0, 0, 1], ![0, 0, 0]]
  | 2 => ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]

@[reducible] def mixed : Skeleton (Fin 3) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := ⟨0⟩
  mult := mixedMult
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

theorem mixed_productive : mixed.Productive := fun R =>
  .step (2 : Fin 3) fun S hS => by
    fin_cases R <;> fin_cases S <;> simp [mixed, mixedMult] at hS

theorem mixed_preconditioned : mixed.IsPreconditioned 0 := by
  have h1 : mixed.Reach 0 1 := CountFlow.UsedReaches.refl.step (0 : Fin 3) trivial (by simp [mixed, mixedMult])
  have h2 : mixed.Reach 0 2 := CountFlow.UsedReaches.refl.step (0 : Fin 3) trivial (by simp [mixed, mixedMult])
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact h1
  · exact h2

theorem mixed_admissible {γ : mixed.ProdFun} (hγ : mixed.IsPositiveCharge γ) : mixed.IsAdmissibleGrammar 0 γ :=
  ⟨mixed_preconditioned, mixed_productive, hγ.isActiveCharge 0⟩

/-- a charge that is not constant -/
def mixedCharge : mixed.ProdFun := fun R (p : Fin 3) => 1 + (R : ℕ) + (p : ℕ)
theorem mixedCharge_pos : mixed.IsPositiveCharge mixedCharge := fun R p => by
  change Fin 3 at p; change (0:ℝ) < 1 + (R : ℕ) + (p : ℕ); positivity

/-- shares that are not equal: `1/2, 1, 3/2` at every rule -/
def mixedShares : mixed.ProdFun := fun _ p => (![1/2, 1, 3/2] : Fin 3 → ℝ) p
theorem mixedShares_isShareVector : mixed.IsShareVector mixedShares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · change Fin 3 at p; fin_cases p <;> norm_num [mixedShares]
  · change ∑ p : Fin 3, (![1/2, 1, 3/2] : Fin 3 → ℝ) p = ((Fintype.card (Fin 3) : ℕ) : ℝ)
    simp [Fin.sum_univ_three]; norm_num

def mixedPriced : mixed.PricedGrammar := priced mixed mixed_productive mixedCharge_pos mixedShares_isShareVector

theorem mixedPriced_proper : mixed.IsProperLaw mixedPriced.output := mixedPriced.output_isProperLaw
theorem mixedPriced_positive : mixed.IsPositiveLaw mixedPriced.output := mixedPriced.output_pos
theorem mixedPriced_subcritical : mixed.IsSubcriticalLaw mixedPriced.output := mixedPriced.isSubcriticalLaw_output

/-! the shape of the mixed grammar -/

theorem mixed_refs_iff (R S : Fin 3) : Condensation.Refs mixed R S ↔ (S = 1 ∧ R ≤ 1) ∨ S = 2 := by
  constructor
  · rintro ⟨p, hp⟩
    change Fin 3 at p
    revert hp
    fin_cases R <;> fin_cases S <;> fin_cases p <;> simp [mixed, mixedMult]
  · fin_cases R <;> fin_cases S <;> simp <;>
      first
        | exact ⟨(0 : Fin 3), by simp [mixed, mixedMult]⟩
        | exact ⟨(1 : Fin 3), by simp [mixed, mixedMult]⟩

theorem mixed_le_of_reachByStep {R S : Fin 3} (h : Condensation.ReachByStep mixed R S) : R ≤ S ∧ S ≠ 0 := by
  have key : ∀ {R S : Fin 3}, Condensation.Refs mixed R S → R ≤ S ∧ S ≠ 0 := by
    intro R S h
    rw [mixed_refs_iff] at h
    revert h; fin_cases R <;> fin_cases S <;> simp
  induction h with
  | single h => exact key h
  | tail _ h ih => exact ⟨ih.1.trans (key h).1, (key h).2⟩

theorem mixed_reachByStep_iff (R S : Fin 3) : Condensation.ReachByStep mixed R S ↔ R ≤ S ∧ S ≠ 0 := by
  refine ⟨mixed_le_of_reachByStep, fun h => Relation.TransGen.single ((mixed_refs_iff R S).2 ?_)⟩
  revert h; fin_cases R <;> fin_cases S <;> simp

theorem mixed_component (R : Fin 3) : Condensation.component mixed R = {R} := by
  ext S
  simp only [Condensation.component, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mixed_reachByStep_iff]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact h
    · exact le_antisymm h'.1 h.1
  · exact Or.inl

theorem mixed_acyclicComponent : Condensation.IsAcyclicComponent mixed 0 :=
  ⟨mixed_component 0, by rw [mixed_refs_iff]; simp⟩
theorem mixed_not_acyclic_one : ¬ Condensation.IsAcyclicComponent mixed 1 := fun h =>
  h.2 ((mixed_refs_iff 1 1).2 (by simp))
theorem mixed_not_acyclic_two : ¬ Condensation.IsAcyclicComponent mixed 2 := fun h =>
  h.2 ((mixed_refs_iff 2 2).2 (by simp))
theorem mixed_mem_cyc_one : {1} ∈ Condensation.cycComponents mixed :=
  (Condensation.mem_cycComponents mixed _).2 ⟨1, mixed_not_acyclic_one, mixed_component 1⟩
theorem mixed_mem_cyc_two : {2} ∈ Condensation.cycComponents mixed :=
  (Condensation.mem_cycComponents mixed _).2 ⟨2, mixed_not_acyclic_two, mixed_component 2⟩
theorem mixed_mem_down (R S : Fin 3) (h : R ≤ S) : S ∈ Condensation.downClosure mixed R := by
  rw [Condensation.mem_downClosure, mixed_reachByStep_iff]
  rcases eq_or_ne S 0 with rfl | hS
  · exact Or.inl (le_antisymm (Fin.zero_le _) h)
  · exact Or.inr ⟨h, hS⟩
theorem mixed_not_acyclicBelow : ¬ Condensation.IsAcyclicBelow mixed 0 := fun h =>
  mixed_not_acyclic_one (h 1 (mixed_mem_down 0 1 (by decide)))
theorem mixed_linear_one : Condensation.IsLinearComponent mixed 1 := by
  refine ⟨mixed_not_acyclic_one, fun S hS p => ?_⟩
  rw [mixed_component, Finset.mem_singleton] at hS; subst hS
  change Fin 3 at p
  simp only [Condensation.stayMult, mixed_component]
  fin_cases p <;> simp [mixed, mixedMult]
theorem mixed_linear_two : Condensation.IsLinearComponent mixed 2 := by
  refine ⟨mixed_not_acyclic_two, fun S hS p => ?_⟩
  rw [mixed_component, Finset.mem_singleton] at hS; subst hS
  change Fin 3 at p
  simp only [Condensation.stayMult, mixed_component]
  fin_cases p <;> simp [mixed, mixedMult]
theorem mixed_stay_two : Condensation.IsStay mixed 2 (0 : Fin 3) := ⟨2, by simp [mixed_component], by simp [mixed, mixedMult]⟩
theorem mixed_exit_two : Condensation.IsExit mixed 2 (1 : Fin 3) := by
  rintro ⟨S, hS, h⟩; revert h; fin_cases S <;> simp [mixedMult]
theorem mixed_stay_one : Condensation.IsStay mixed 1 (0 : Fin 3) := ⟨1, by simp [mixed_component], by simp [mixed, mixedMult]⟩
theorem mixed_exit_one : Condensation.IsExit mixed 1 (1 : Fin 3) := by
  rintro ⟨S, hS, h⟩; rw [mixed_component, Finset.mem_singleton] at hS; subst hS; simp [mixed, mixedMult] at h

/-- the law of the priced mixed grammar, as a law on derivations -/
def mixedLaw : DerivationLaw.ProperLaw mixed :=
  DerivationLaw.ofAssignment mixedPriced.output mixedPriced_proper.1 mixedPriced_proper.2

/-- a leaf at each rule, and a derivation with a branching and a stay -/
def mixedLeaf (R : Fin 3) : mixed.Derivation R := .node (2 : Fin 3) fun S i => by
  exact (Fin.elim0 (Fin.cast (by fin_cases R <;> fin_cases S <;> simp [mixed, mixedMult]) i))
def mixedTree : mixed.Derivation 0 := .node (0 : Fin 3) fun S _ => mixedLeaf S

/-- the probability law of the derivations from the start -/
def mixedMeasure : MeasureTheory.ProbabilityMeasure (mixed.Derivation 0) :=
  ⟨mixed.derivationMeasure mixedPriced.output mixedPriced_proper 0, Skeleton.isProbabilityMeasure_derivationMeasure mixedPriced_proper mixedPriced_subcritical 0⟩

end
end HY.Store
