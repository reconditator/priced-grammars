import Store5
/- Store6.lean -- sixth part: the objects statements speak of beside a grammar: kept sets, bodies, sites, groupings,
   observations, automata, and countable laws of class D (one below, one at, one above the critical mean). -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation
open scoped ENNReal NNReal
namespace HY.Store
noncomputable section

/-! ### beside the mixed grammar -/
/-- every rule keeps its recursive production and its stop, and drops the third -/
def mixedKept : mixed.KeptSet := ⟨fun _ => ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)), fun _ => ⟨(2 : Fin 3), by simp⟩⟩
theorem mixedKept_two (R : Fin 3) : (2 : Fin 3) ∈ mixedKept.1 R := by simp [mixedKept]
theorem mixedKept_zero (R : Fin 3) : (0 : Fin 3) ∈ mixedKept.1 R := by simp [mixedKept]
theorem mixedKept_one (R : Fin 3) : (1 : Fin 3) ∉ mixedKept.1 R := by simp [mixedKept]
theorem mixedKept_isKept : mixed.IsKeptSet mixedKept.1 := mixedKept.2
theorem mixedKept_productive (R : Fin 3) : mixed.IsMaskProductive mixedKept.1 R :=
  .step (2 : Fin 3) (mixedKept_two R) fun S hS => by
    fin_cases R <;> fin_cases S <;> simp [mixedMult] at hS
theorem mixedKept_all : mixed.MaskProductive mixedKept.1 := mixedKept_productive
theorem univ_kept (R : Fin 3) : mixed.IsMaskProductive (fun _ => Finset.univ) R :=
  .step (2 : Fin 3) (Finset.mem_univ _) fun S hS => by
    fin_cases R <;> fin_cases S <;> simp [mixedMult] at hS

/-- the references of a production, listed rule by rule, then one token -/
def bodyOf {V : Type} [Fintype V] (G : Skeleton V) {T : Type} (a : T) : G.BodyAssignment T where
  body {R} p :=
    { items := ((Finset.univ : Finset V).toList.flatMap fun S => (List.finRange (G.mult R p S)).map fun i => .ref ⟨S, i⟩) ++ [.token a]
      mem_refs := by
        rintro ⟨S, i⟩
        rw [List.mem_filterMap]
        exact ⟨.ref ⟨S, i⟩, by simp, rfl⟩
      ordered := by
        have h : ∀ l : List V, l.Nodup → ((l.flatMap fun S => (List.finRange (G.mult R p S)).map fun i =>
            (⟨S, i⟩ : Σ S : V, Fin (G.mult R p S)))).Pairwise fun x y => x.1 = y.1 → (x.2 : ℕ) < y.2 := by
          intro l hl
          rw [List.pairwise_flatMap]
          refine ⟨fun S _ => ?_, ?_⟩
          · rw [List.pairwise_map]
            have h2 := List.pairwise_lt_finRange (G.mult R p S)
            refine List.Pairwise.imp ?_ h2
            intro a b h _
            exact h
          · refine hl.imp fun hab x hx y hy e => ?_
            rw [List.mem_map] at hx hy
            obtain ⟨_, _, rfl⟩ := hx
            obtain ⟨_, _, rfl⟩ := hy
            exact absurd e hab
        have e : ((((Finset.univ : Finset V).toList.flatMap fun S => (List.finRange (G.mult R p S)).map fun i => (BodyItem.ref ⟨S, i⟩ : G.BodyItem T p)) ++ [(BodyItem.token a : G.BodyItem T p)]).filterMap BodyItem.ref?) =
            ((Finset.univ : Finset V).toList.flatMap fun S => (List.finRange (G.mult R p S)).map fun i => (⟨S, i⟩ : Σ S : V, Fin (G.mult R p S))) := by
          rw [List.filterMap_append, List.filterMap_flatMap]
          simp [List.filterMap_map, BodyItem.ref?, Function.comp_def]
        rw [e]
        exact h _ (Finset.nodup_toList _) }
def mixedBody : mixed.BodyAssignment Bool := bodyOf mixed true
def boomBody : branchOrHalt.BodyAssignment Bool := bodyOf branchOrHalt true

/-- the first reference to rule 1 in rule 0 -/
def mixedSite : mixed.InlineSite := ⟨(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), ⟨0, by simp [mixedMult]⟩⟩
theorem mixedSite_ne : mixedSite.rule ≠ mixedSite.target := by simp [mixedSite]
/-- the first two productions of rule 0 -/
def mixedGrouping : mixed.Grouping := ⟨(0 : Fin 3), ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)), by decide⟩

/-- accepts the derivations whose first production is not the stop -/
def mixedAutomaton : mixed.TreeAutomaton Bool where
  step _ p _ := decide ((p : Fin 3) ≠ 2)
  accepting := {true}

/-- two observations: one derivation seen in full, and "any derivation" -/
def mixedData : mixed.ObservationData 0 where
  size := 2
  obs i := if i = 0 then PartialObservation.singleton mixedTree else ⟨Set.univ, ⟨mixedTree, trivial⟩⟩
  weight _ := 1 / 2
  weight_pos _ := by norm_num
  weight_sum := by simp

/-! ### one rule that branches or stops, as a countable skeleton -/
abbrev boomC : CountableSkeleton Unit := branchOrHalt.toCountableSkeleton
def subLaw : boomC.ProperLaw := branchOrHalt.toProperLaw subRows subRows_proper
def critLaw : boomC.ProperLaw := branchOrHalt.toProperLaw critRows critRows_proper
def superLaw : boomC.ProperLaw := branchOrHalt.toProperLaw superRows superRows_proper
theorem subRows_extinction (R : Unit) : 0 < branchOrHalt.extinctionVector subRows R := by
  rw [branchOrHalt.extinctionVector_eq_one_of_realRadius_le_one subRows_proper subRows_irreducible (by rw [subRows_radius]; norm_num)
    ⟨(), (0 : Fin 2), subRows_positive _ _, by simp⟩ R]; exact one_pos
theorem subLaw_classD : boomC.IsClassD subLaw.rows := isClassD_toCountableSkeleton subRows_proper subRows_primitive subRows_extinction
theorem critLaw_classD : boomC.IsClassD critLaw.rows :=
  isClassD_toCountableSkeleton critRows_proper critRows_primitive fun R => by rw [critRows_extinction]; exact one_pos
theorem superLaw_classD : boomC.IsClassD superLaw.rows := isClassD_toCountableSkeleton superRows_proper superRows_primitive superRows_extinction_pos
theorem subLaw_irreducible : (boomC.meanMatrix subLaw.rows).IsIrreducible := subLaw_classD.1
theorem critLaw_irreducible : (boomC.meanMatrix critLaw.rows).IsIrreducible := critLaw_classD.1
theorem superLaw_irreducible : (boomC.meanMatrix superLaw.rows).IsIrreducible := superLaw_classD.1
def subPerron : (boomC.meanMatrix subLaw.rows).BoundedPerronVector := subLaw_classD.perronVector
def critPerron : (boomC.meanMatrix critLaw.rows).BoundedPerronVector := critLaw_classD.perronVector
def superPerron : (boomC.meanMatrix superLaw.rows).BoundedPerronVector := superLaw_classD.perronVector
theorem boomC_refs : boomC.HasBoundedRefs := subLaw_classD.2.2.1
theorem subLaw_floor : boomC.HasFinishingFloor subLaw.rows := subLaw_classD.2.2.2.1
theorem critLaw_floor : boomC.HasFinishingFloor critLaw.rows := critLaw_classD.2.2.2.1
theorem superLaw_floor : boomC.HasFinishingFloor superLaw.rows := superLaw_classD.2.2.2.1
theorem subLaw_positive : CountableSkeleton.IsPositiveLaw subLaw := fun R p => ENNReal.ofReal_pos.2 (subRows_positive R p)
theorem critLaw_positive : CountableSkeleton.IsPositiveLaw critLaw := fun R p => ENNReal.ofReal_pos.2 (critRows_positive R p)
theorem superLaw_positive : CountableSkeleton.IsPositiveLaw superLaw := fun R p => ENNReal.ofReal_pos.2 (superRows_positive R p)
theorem boomC_finite : boomC.HasFiniteProductions := Skeleton.hasFiniteProductions_toCountableSkeleton
end
end HY.Store
