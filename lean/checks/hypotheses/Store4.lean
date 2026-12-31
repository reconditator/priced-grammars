import Store3
/- Store4.lean -- fourth part: pointwise facts the search asks for; a grammar with a rule that cannot finish. -/
open PricedGrammars MeasureTheory CriticalPair Condensation
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section
theorem mixedRows_nonneg (R : Fin 3) (p : mixed.Production R) : 0 ≤ mixedRows R p := mixedRows_proper.1 R p
theorem mixedRows_apply_pos (R : Fin 3) (p : mixed.Production R) : 0 < mixedRows R p := mixedRows_positive R p
theorem mixedRows_sum (R : Fin 3) : ∑ p : mixed.Production R, mixedRows R p = 1 := mixedRows_proper.2 R
theorem mixedRows_le_one (R : Fin 3) (p : mixed.Production R) : mixedRows R p ≤ 1 := by
  rw [← mixedRows_sum R]; exact Finset.single_le_sum (fun q _ => mixedRows_nonneg R q) (Finset.mem_univ p)
theorem superRows_nonneg (R : Unit) (p : branchOrHalt.Production R) : 0 ≤ superRows R p := superRows_proper.1 R p
theorem critRows_nonneg (R : Unit) (p : branchOrHalt.Production R) : 0 ≤ critRows R p := critRows_proper.1 R p
theorem subRows_nonneg (R : Unit) (p : branchOrHalt.Production R) : 0 ≤ subRows R p := subRows_proper.1 R p
theorem subRows_subcritical : branchOrHalt.IsSubcriticalLaw subRows :=
  (Matrix.realRadius_lt_one_iff _).1 (by rw [subRows_radius]; norm_num)
theorem subRows_safe : branchOrHalt.IsSafeLaw subRows := ⟨subRows_proper, subRows_positive, subRows_subcritical⟩
theorem mixedRows_safe : mixed.IsSafeLaw mixedRows := ⟨mixedRows_proper, mixedRows_positive, mixedRows_subcritical⟩
theorem boom_rational (q : ℚ) (R : Unit) (p : branchOrHalt.Production R) : ∃ r : ℚ, boomRows (q : ℝ) R p = r := by
  simp only [boomRows]; split_ifs
  · exact ⟨q, rfl⟩
  · exact ⟨1 - q, by push_cast; rfl⟩
theorem subRows_rational (R : Unit) (p : branchOrHalt.Production R) : ∃ r : ℚ, subRows R p = r := by
  have := boom_rational (1/4) R p; simpa [subRows] using this
theorem superRows_rational (R : Unit) (p : branchOrHalt.Production R) : ∃ r : ℚ, superRows R p = r := by
  have := boom_rational (3/4) R p; simpa [superRows] using this
theorem critRows_rational (R : Unit) (p : branchOrHalt.Production R) : ∃ r : ℚ, critRows R p = r := by
  have := boom_rational (1/2) R p; simpa [critRows] using this
theorem boom_reach (R S : Unit) : branchOrHalt.Reach R S := by cases R; cases S; exact CountFlow.UsedReaches.refl
theorem boom_preconditioned (R : Unit) : branchOrHalt.IsPreconditioned R := fun S => boom_reach R S
theorem boom_refs : Refs branchOrHalt () () := ⟨(0 : Fin 2), by change (2 : ℕ) ≠ 0; norm_num⟩
theorem boom_not_acyclic (R : Unit) : ¬ IsAcyclicComponent branchOrHalt R := fun h => h.2 boom_refs
theorem boom_component (R : Unit) : component branchOrHalt R = Finset.univ := by
  ext S; cases R; cases S; simp [component]
theorem boom_mem_cyc : Finset.univ ∈ cycComponents branchOrHalt :=
  (mem_cycComponents _ _).2 ⟨(), boom_not_acyclic (), boom_component ()⟩
theorem boom_cyc_nonempty : (cycComponents branchOrHalt).Nonempty := ⟨_, boom_mem_cyc⟩
theorem mixed_cyc_nonempty : (cycComponents mixed).Nonempty := ⟨_, mixed_mem_cyc_one⟩
theorem boom_branching (R : Unit) : IsBranchingComponent branchOrHalt R := by
  refine ⟨(), by rw [boom_component]; exact Finset.mem_univ _, (0 : Fin 2), ?_⟩
  simp only [stayMult, boom_component]
  change 2 ≤ ∑ S : Unit, (if ((0 : Fin 2) : ℕ) = 0 then 2 else 0); simp
theorem superRows_radius_ge : 1 ≤ (branchOrHalt.meanMatrix superRows).realRadius := superRows_one_lt.le
theorem superRows_not_subcritical : ¬ branchOrHalt.IsSubcriticalLaw superRows := fun h =>
  absurd ((Matrix.realRadius_lt_one_iff _).2 h) (by rw [superRows_radius]; norm_num)
theorem critRows_not_subcritical : ¬ branchOrHalt.IsSubcriticalLaw critRows := fun h =>
  absurd ((Matrix.realRadius_lt_one_iff _).2 h) (by rw [critRows_radius]; norm_num)
theorem unit_pos : ∀ _ : Unit, (0 : ℝ) < (fun _ => 1) () := fun _ => one_pos
theorem mixedCut_productive : (cutGraph mixed).Productive := cutGraph_productive _ mixed_productive

/-- rule 0 refers to itself in every production and never finishes; rule 1 stops or passes to 0 -/
@[reducible] def stuck : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := ⟨0⟩
  mult R p S := if R = 0 then (if S = 0 then (p : ℕ) + 1 else 0) else (if S = 0 then (p : ℕ) else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
theorem stuck_zero : ¬ stuck.IsProductive 0 := by
  intro h
  have key : ∀ R, stuck.IsProductive R → R ≠ 0 := by
    intro R h
    induction h with
    | step p hS ih => rintro rfl; exact ih 0 (by simp [stuck]) rfl
  exact key 0 h rfl
theorem stuck_one : stuck.IsProductive 1 := .step (0 : Fin 2) fun S hS => absurd (by simp [stuck]) hS
theorem stuck_exists : ∃ R, ¬ stuck.IsProductive R := ⟨0, stuck_zero⟩
end
end HY.Store
