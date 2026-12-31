/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# A once-referencing cycle through an entry rule of a linear component

Let `C` be a cyclic component reachable from a rule `R`. There is an entry rule `Q₀` of `C` from `R`
(the rule itself when `R ∈ C`, otherwise a member of `C` referenced from outside `C` by a rule
that `R` reaches). If `C` is linear, there is a periodic sequence `Q` through `Q₀` inside `C` with
a production choice `z` such that `z(Q_i)` references `C` exactly once, at `Q_{i+1}`.

## Main results

* `DiversityDivergence.exists_mem_entryRules` — a cyclic component reachable from `R` has an entry
  rule from `R`.
* `DiversityDivergence.exists_linear_cycle` — on a linear cyclic component reachable from `R` the
  periodic once-referencing cycle through an entry rule exists.

## Modeling decisions

* **Choice by distance.** The production at a rule of `C` other than `Q₀` is a stay whose
  in-component reference is strictly closer to `Q₀` (distance measured by the layers of rules of
  `C` reaching `Q₀` inside `C`); at `Q₀` it is any stay. The orbit of `Q₀` under the successor map
  returns to `Q₀`.
* **Productions everywhere.** The choice `z` is a production at every rule; outside `C` it is an
  arbitrary production, which exists because every rule has a production.

## Scope

Only existence is proved; the cycle is not claimed simple or shortest. Linearity is used only to
make the chosen stays reference `C` exactly once.

## Tags

cyclic component, linear component, entry rule, cycle
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Entry rules -/

/-- **Leaving the complement of a component**: a rule outside `C` that reaches a member of `C`
reaches a rule outside `C` (in its down-closure) that references a member of `C`. -/
theorem exists_refs_mem_of_reach {C : Finset V} {R T : V} (hRT : Condensation.ReachByStep G R T)
    (hR : R ∉ C) (hT : T ∈ C) :
    ∃ T' ∈ Condensation.downClosure G R, T' ∉ C ∧ ∃ Q ∈ C, Condensation.Refs G T' Q := by
  induction hRT using Relation.TransGen.head_induction_on with
  | single h =>
    exact ⟨_, (Condensation.mem_downClosure G _ _).mpr (Or.inl rfl), hR, _, hT, h⟩
  | head h hrest ih =>
    rename_i R R₁
    by_cases hR₁ : R₁ ∈ C
    · exact ⟨R, (Condensation.mem_downClosure G _ _).mpr (Or.inl rfl), hR, R₁, hR₁, h⟩
    · obtain ⟨T', hT', hT'C, Q, hQ, hQref⟩ := ih hR₁
      refine ⟨T', ?_, hT'C, Q, hQ, hQref⟩
      rcases (Condensation.mem_downClosure G _ _).mp hT' with rfl | h'
      · exact (Condensation.mem_downClosure G _ _).mpr (Or.inr (Relation.TransGen.single h))
      · exact (Condensation.mem_downClosure G _ _).mpr
          (Or.inr (Relation.TransGen.head h h'))

/-- **A reachable component has an entry rule**: if some member of `C` lies in the down-closure of
`R`, some member of `C` is an entry rule of `C` from `R`. -/
theorem exists_mem_entryRules {C : Finset V} {R : V}
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) :
    ∃ Q₀ ∈ C, Q₀ ∈ Condensation.entryRules G C R := by
  by_cases hR : R ∈ C
  · exact ⟨R, hR, by rw [Condensation.entryRules_of_mem G hR]; exact Finset.mem_singleton_self R⟩
  · obtain ⟨T, hT, hTR⟩ := hreach
    rcases (Condensation.mem_downClosure G R T).mp hTR with rfl | hRT
    · exact absurd hT hR
    obtain ⟨T', hT', hT'C, Q, hQ, hQref⟩ := exists_refs_mem_of_reach G hRT hR hT
    exact ⟨Q, hQ, (Condensation.mem_entryRules_of_notMem G hR Q).mpr ⟨hQ, T', hT', hT'C, hQref⟩⟩

/-! ### Layers of a component toward a rule -/

open Classical in
/-- **The layers toward `Q₀` inside `C`**: layer `0` is `{Q₀}`; layer `n + 1` adds the rules of
`C` referencing a rule of layer `n`. -/
noncomputable def reachLayer (C : Finset V) (Q₀ : V) : ℕ → Finset V
  | 0 => {Q₀}
  | n + 1 => reachLayer C Q₀ n ∪ C.filter (fun S => ∃ S' ∈ reachLayer C Q₀ n,
      Condensation.Refs G S S')

/-- The layers lie in `C` when `Q₀` does. -/
theorem reachLayer_subset {C : Finset V} {Q₀ : V} (hQ₀ : Q₀ ∈ C) (n : ℕ) :
    reachLayer G C Q₀ n ⊆ C := by
  classical
  induction n with
  | zero => simpa [reachLayer] using hQ₀
  | succ n ih =>
    intro S hS
    simp only [reachLayer, Finset.mem_union, Finset.mem_filter] at hS
    rcases hS with h | h
    · exact ih h
    · exact h.1

open Classical in
/-- Membership in a successor layer, unfolded. -/
theorem mem_reachLayer_succ (C : Finset V) (Q₀ : V) (n : ℕ) (S : V) :
    S ∈ reachLayer G C Q₀ (n + 1) ↔ S ∈ reachLayer G C Q₀ n ∨
      (S ∈ C ∧ ∃ S' ∈ reachLayer G C Q₀ n, Condensation.Refs G S S') := by
  simp [reachLayer]

/-- **Every member of a cyclic component lies in some layer toward any member.** -/
theorem exists_mem_reachLayer {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {Q₀ : V}
    (hQ₀ : Q₀ ∈ C) {S : V} (hS : S ∈ C) : ∃ n, S ∈ reachLayer G C Q₀ n := by
  classical
  obtain ⟨R₀, -, rfl⟩ := (Condensation.mem_cycComponents G _).mp hC
  have hreach := PoweredComponent.reach_of_mem_cycComponents hC hS hQ₀
  induction hreach using Relation.TransGen.head_induction_on with
  | single h =>
    exact ⟨1, (mem_reachLayer_succ G _ _ 0 _).mpr
      (Or.inr ⟨hS, Q₀, by simp [reachLayer], h⟩)⟩
  | head h hrest ih =>
    rename_i S S₁
    have hS₁ : S₁ ∈ Condensation.component G R₀ :=
      Condensation.mem_component_of_reach_of_reach G hS hQ₀ (Relation.TransGen.single h) hrest
    obtain ⟨n, hn⟩ := ih hS₁
    exact ⟨n + 1, (mem_reachLayer_succ G _ _ n _).mpr (Or.inr ⟨hS, S₁, hn, h⟩)⟩

/-! ### The cycle -/

/-- **A once-referencing cycle through an entry rule of a linear component.** If the cyclic
component `C` is linear and reachable from `R`, there are `k > 0`, a `k`-periodic sequence `Q` in
`C` with `Q₀` an entry rule of `C` from `R`, and a production choice `z` such that `z(Q_i)` has
exactly one reference occurrence in `C`, namely `Q_{i+1}`. -/
theorem exists_linear_cycle {C : Finset V} (hC : C ∈ Condensation.cycComponents
    G)
    (hlin : ∀ T ∈ C, Condensation.IsLinearComponent G T) (R : V)
    (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G R) :
    ∃ k : ℕ, 0 < k ∧ ∃ (Q : ℕ → V) (z : ∀ S : V, G.Production S),
      (∀ i, Q (i + k) = Q i) ∧ (∀ i, Q i ∈ C) ∧ Q 0 ∈ Condensation.entryRules G C R ∧
      (∀ i, G.mult (Q i) (z (Q i)) (Q (i + 1)) = 1) ∧
      ∀ i, ∑ S ∈ C, G.mult (Q i) (z (Q i)) S = 1 := by
  classical
  obtain ⟨Q₀, hQ₀, hent⟩ := exists_mem_entryRules G hreach
  have hcomp : ∀ S ∈ C, Condensation.component G S = C := fun S hS =>
    CensusShape.component_eq_of_mem_cycComponents hC hS
  have hex : ∀ S ∈ C, ∃ n, S ∈ reachLayer G C Q₀ n := fun S hS =>
    exists_mem_reachLayer G hC hQ₀ hS
  set dist : V → ℕ := fun S => if h : S ∈ C then Nat.find (hex S h) else 0 with hdist
  -- a stay at every rule of `C`, toward `Q₀` away from `Q₀`
  have hchoice : ∀ S, ∃ p : G.Production S, S ∈ C → ∃ S' ∈ C, G.mult S p S' ≠ 0 ∧
      (S ≠ Q₀ → dist S' < dist S) := by
    intro S
    by_cases hS : S ∈ C
    · by_cases hSQ : S = Q₀
      · obtain ⟨p, S', hS', hp⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hS
        exact ⟨p, fun _ => ⟨S', hS', hp, fun h => absurd hSQ h⟩⟩
      · have hspec := Nat.find_spec (hex S hS)
        obtain ⟨n, hn⟩ : ∃ n, Nat.find (hex S hS) = n + 1 := by
          rcases h : Nat.find (hex S hS) with _ | n
          · rw [h] at hspec
            change S ∈ ({Q₀} : Finset V) at hspec
            exact absurd (Finset.mem_singleton.mp hspec) hSQ
          · exact ⟨n, rfl⟩
        rw [hn] at hspec
        have hmin : S ∉ reachLayer G C Q₀ n :=
          Nat.find_min (hex S hS) (by rw [hn]; exact Nat.lt_succ_self n)
        rcases (mem_reachLayer_succ G C Q₀ n S).mp hspec with h | ⟨-, S', hS', p, hp⟩
        · exact absurd h hmin
        · have hS'C : S' ∈ C := reachLayer_subset G hQ₀ n hS'
          refine ⟨p, fun _ => ⟨S', hS'C, hp, fun _ => ?_⟩⟩
          have : dist S' ≤ n := by
            simp only [hdist, hS'C, dite_true]
            exact Nat.find_le hS'
          have hdS : dist S = n + 1 := by simp only [hdist, hS, dite_true]; exact hn
          omega
    · have : Nonempty (G.Production S) :=
        Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero S))
      exact ⟨Classical.arbitrary _, fun h => absurd h hS⟩
  choose z hz using hchoice
  set nxt : V → V := fun S => if h : S ∈ C then Classical.choose (hz S h) else S with hnxt
  have hnxtC : ∀ S ∈ C, nxt S ∈ C ∧ G.mult S (z S) (nxt S) ≠ 0 ∧
      (S ≠ Q₀ → dist (nxt S) < dist S) := by
    intro S hS
    have := Classical.choose_spec (hz S hS)
    simp only [hnxt, hS, dite_true]
    exact ⟨this.1, this.2⟩
  -- linearity: the chosen stay references `C` exactly once
  have honce : ∀ S ∈ C, ∑ U ∈ C, G.mult S (z S) U = 1 ∧ G.mult S (z S) (nxt S) = 1 := by
    intro S hS
    have hle : Condensation.stayMult G S (z S) ≤ 1 :=
      (hlin S hS).2 S (Condensation.mem_component_self G S) (z S)
    rw [Condensation.stayMult, hcomp S hS] at hle
    obtain ⟨hn, hm, -⟩ := hnxtC S hS
    have hsingle : G.mult S (z S) (nxt S) ≤ ∑ U ∈ C, G.mult S (z S) U :=
      Finset.single_le_sum (f := fun U => G.mult S (z S) U) (fun _ _ => Nat.zero_le _) hn
    omega
  -- the orbit of any rule of `C` returns to `Q₀`
  have hret : ∀ d, ∀ S ∈ C, dist S = d → ∃ j, nxt^[j] S = Q₀ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro S hS hd
      by_cases hSQ : S = Q₀
      · exact ⟨0, hSQ⟩
      · obtain ⟨hn, -, hlt⟩ := hnxtC S hS
        obtain ⟨j, hj⟩ := ih _ (hd ▸ hlt hSQ) (nxt S) hn rfl
        exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj]⟩
  obtain ⟨j, hj⟩ := hret _ (nxt Q₀) (hnxtC Q₀ hQ₀).1 rfl
  have hQC : ∀ i, nxt^[i] Q₀ ∈ C := by
    intro i
    induction i with
    | zero => exact hQ₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hnxtC _ ih).1
  refine ⟨j + 1, Nat.succ_pos j, fun i => nxt^[i] Q₀, z, fun i => ?_, hQC, hent,
    fun i => ?_, fun i => (honce _ (hQC i)).1⟩
  · simp only
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, hj]
  · simp only
    rw [Function.iterate_succ_apply']
    exact (honce _ (hQC i)).2

end DiversityDivergence

end PricedGrammars
