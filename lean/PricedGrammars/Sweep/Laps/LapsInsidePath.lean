/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass

/-!
# The inside part of a derivation in a cyclic component; exit-rule pass counts with every exit

Fix a grammar `G` and a cyclic component `C` (`Condensation.cycComponents`). From a rule of `C`, a
derivation enters `C` at its root; the part of it inside `C` is read by following, from the root, a
child occurrence whose rule lies in `C`, recording each production applied, until a production with
no child in `C` — an exit (`Condensation.IsExit`) — is applied. When every production on this path
has at most one child in `C`, everything hanging off it lies below a rule outside `C` and, `C` being
a component, never returns to `C`.

In a no-choice component (`Laps.IsNoChoice`: every rule of `C` has one stay, with one
in-component child) the path is forced except at the exit rules (the rules of `C` that offer an
exit), where the derivation either passes (applies the stay) or leaves by an exit. So after `L`
exit-rule passes from a rule `R` the walk stands at one exit rule `T` of `C`, and the path is fixed
by how many exit-rule passes it makes and by the exit it ends with: there is at most one inside path
per exit-rule pass count and exit. Conversely, on a productive grammar every exit of the exit rule
reached after `L` passes is realised by some derivation. Together, the pairs (count, exit of the
exit rule reached) index the inside paths from `R` exactly.

## Main definitions

* `Laps.inComponentPath` — the inside path of a derivation, a list of (rule, production)
  pairs.

## Main results

At most one inside path per count and exit:

* `Laps.inComponentPath_eq_of_exitRulePassCount_eq` — for a no-choice cyclic component, from a rule
  of `C`: two derivations with the same exit-rule pass count (`Laps.exitRulePassCount`) that leave
  `C` by the same exit (`Laps.ExitsVia`) have the same inside path.
* Node by node, at a rule of a cyclic component `C`: `Laps.fst_not_mem_of_isExit`,
  `Laps.exists_fst_mem_of_isStay`, `Laps.isCyclicExitRule_of_isExit` (an exit has no child in `C`, a
  stay has one, a rule with an exit is an exit rule); `Laps.inComponentPath_node_of_isExit`,
  `Laps.inComponentPath_node_of_inComponentChildren_le_one`,
  `Laps.exitRulePassCount_node_of_isExit`, `Laps.exitRulePassCount_node_of_isStay`,
  `Laps.eq_of_exitsVia_node_of_isExit` (the inside path, the exit-rule passes and the exit through
  an exit at the root, and the first two through a production, a stay for the passes, with one child
  occurrence in `C`).

Every count and every exit of the exit rule reached occurs:

* `Laps.exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia` — for a productive
  grammar and a no-choice cyclic component `C`, from every rule `R ∈ C` and for every `L`: there is
  an exit rule `T ∈ C` such that every exit `e` of `T` is realised by a derivation from `R` with `L`
  exit-rule passes of `C` that leaves `C` by `e` at `T`.
* `Laps.exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia_of_isCyclicExitRule` — its
  step: if every exit rule of `C` has such an exit rule for the count `L`, so has every rule of `C`
  (no productivity read; one derivation from the rule is supplied).

## Modeling decisions

* **A list of productions.** The inside path is a `List (Σ R : V, G.Production R)`: each entry names
  the
  rule and the production applied there. It is defined by recursion on the derivation, so it is
  total and finite by construction.
* **Which child is followed.** At a production with several in-component child occurrences the
  definition follows an arbitrary one (a choice), so `inComponentPath` is the inside part of the
  derivation only where every production of `C` has at most one in-component child occurrence — true
  in every no-choice component, where the results about it are stated. The root's production is
  always recorded, whether or not the root lies in `C`.
* **The cut.** The path stops at the exit and ignores the subtrees below children outside `C`:
  they cannot reach `C` again (`Laps.not_reach_of_refs_of_not_mem`), so they carry no
  exit-rule pass and no exit of `C`. The uniqueness theorem compares inside paths, not whole
  derivations: two derivations with the same inside path may differ below children outside `C`.
* **Subtrees outside the component.** The derivations built for the existence theorem complete every
  child outside `C` by an arbitrary derivation, which productivity of every rule of `G`
  supplies.
* **The exit rule is named existentially.** The exit rule reached after `L` passes is determined by
  `R` and `L`, but the statement only asserts that one exit rule works for every one of its exits;
  it does not define the exit rule as a function.
* **Charges and laws play no role.** Every statement here is about the derivations of the
  skeleton; nothing reads a charge, a share vector or a law.

## Scope

The results are for no-choice cyclic components; components with choice (several stays at a rule, or
a stay with several in-component children) are not treated, and on them `inComponentPath` follows an
arbitrary in-component child. The uniqueness theorem is about the inside path only: the full
derivation is not determined by the count and the exit (the subtrees outside `C` vary freely). The
existence theorem assumes every rule of `G` productive; it asserts existence of derivations, not
their number or their mass under any law, and it does not identify the exit rule reached beyond its
being an exit rule of `C`. Nothing here identifies the exit-rule pass count or the exit with entries
of the inside path, or computes the mass of the inside path under a law.

## Tags

cyclic component, no-choice component, exit-rule pass, exit, derivation, inside path
-/

@[expose] public section
noncomputable section InsidePathUniqueness

namespace PricedGrammars

namespace Laps

open Skeleton Condensation DerivationNodes

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **The part of a derivation inside `C`**: the productions read from the root along in-component
children, as a list of (rule, production) pairs. At each node the production applied is recorded;
the path continues into a child occurrence whose rule lies in `C` when there is one (an arbitrary
one when there are several) and stops after a production with no child in `C`. A derivation of one
node gives the path of its one production. -/
def inComponentPath (C : Finset V) : ∀ {R : V}, G.Derivation R → List (Σ R : V, G.Production R)
  | R, .node p ch =>
      ⟨R, p⟩ :: if h : ∃ o : Σ S, Fin (G.mult R p S), o.1 ∈ C then
        inComponentPath C (ch h.choose.1 h.choose.2) else []

/-! ### One node at a time -/

/-- A child occurrence of an exit of a rule of a cyclic component `C` lies outside `C`. -/
theorem fst_not_mem_of_isExit {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C)
    {p : G.Production R} (hp : IsExit G R p) (o : Σ S, Fin (G.mult R p S)) : o.1 ∉ C := fun h =>
  hp (isStay_of_mult_ne_zero hC hR (fun h0 => by have := o.2.isLt; omega) h)

/-- A stay of a rule of a cyclic component `C` has a child occurrence in `C`. -/
theorem exists_fst_mem_of_isStay {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C)
    {p : G.Production R} (hp : IsStay G R p) : ∃ o : Σ S, Fin (G.mult R p S), o.1 ∈ C := by
  obtain ⟨S, hS, hm⟩ := hp
  exact ⟨⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩, (component_eq_and_not_isAcyclicComponent hC hR).1 ▸ hS⟩

/-- At a rule of a cyclic component, a production that is not a stay is an exit, and the rule is
then an exit rule. -/
theorem isCyclicExitRule_of_isExit {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C)
    {p : G.Production R} (hp : IsExit G R p) : IsCyclicExitRule G R :=
  ⟨(component_eq_and_not_isAcyclicComponent hC hR).2, p, hp⟩

/-- The inside path through an exit of a rule of a cyclic component is that exit alone. -/
theorem inComponentPath_node_of_isExit {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈
    C)
    {p : G.Production R} (hp : IsExit G R p) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    inComponentPath C (Derivation.node p ch) = [⟨R, p⟩] := by
  have h : ¬ ∃ o : Σ S, Fin (G.mult R p S), o.1 ∈ C := fun ⟨o, ho⟩ =>
    fst_not_mem_of_isExit hC hR hp o ho
  simp only [inComponentPath, dif_neg h]

/-- The inside path through a production with at most one in-component child occurrence `o₀` is the
production followed by the inside path of the child at `o₀`. -/
theorem inComponentPath_node_of_inComponentChildren_le_one {C : Finset V} {R : V} {p : G.Production
    R}
    (hp : inComponentChildren G C R p ≤ 1) {o₀ : Σ S, Fin (G.mult R p S)} (ho₀ : o₀.1 ∈ C)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    inComponentPath C (Derivation.node p ch) = ⟨R, p⟩ :: inComponentPath C (ch o₀.1 o₀.2) := by
  have h : ∃ o : Σ S, Fin (G.mult R p S), o.1 ∈ C := ⟨o₀, ho₀⟩
  have he : h.choose = o₀ := eq_of_mem_of_inComponentChildren_le_one hp h.choose_spec ho₀
  simp only [inComponentPath, dif_pos h]
  rw [he]

/-- Through an exit of a rule of a cyclic component `C` there is no exit-rule pass of `C`. -/
theorem exitRulePassCount_node_of_isExit {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈
    C)
    {p : G.Production R} (hp : IsExit G R p) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    exitRulePassCount G C (Derivation.node p ch) = 0 := by
  rw [exitRulePassCount_node, if_neg fun h => hp h.2.2, zero_add]
  refine Finset.sum_eq_zero fun o _ => exitRulePassCount_eq_zero_of_not_reach
    (not_reach_of_refs_of_not_mem hC hR ⟨p, fun h0 => by have := o.2.isLt; omega⟩
      (fst_not_mem_of_isExit hC hR hp o)) _

/-- Below a stay of a rule of a cyclic component `C` with one in-component child occurrence `o₀`,
the exit-rule passes are one at an exit rule and none elsewhere, plus those of the child at `o₀`. -/
theorem exitRulePassCount_node_of_isStay {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈
    C)
    {p : G.Production R} (hp : IsStay G R p) (hp1 : inComponentChildren G C R p ≤ 1)
    {o₀ : Σ S, Fin (G.mult R p S)} (ho₀ : o₀.1 ∈ C)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) [Decidable (IsCyclicExitRule G R)] :
    exitRulePassCount G C (Derivation.node p ch) =
      (if IsCyclicExitRule G R then 1 else 0) + exitRulePassCount G C (ch o₀.1 o₀.2) := by
  rw [exitRulePassCount_node, sum_exitRulePassCount_eq_of_inComponentChildren_le_one hC hR hp1 ho₀]
  congr 1
  by_cases hg : IsCyclicExitRule G R
  · rw [if_pos ⟨hR, hg, hp⟩, if_pos hg]
  · rw [if_neg fun h => hg h.2.1, if_neg hg]

/-- A derivation whose root applies an exit of a rule of a cyclic component `C` leaves `C` by that
exit only. -/
theorem eq_of_exitsVia_node_of_isExit {C : Finset V} (hC : C ∈ cycComponents G) {R : V}
    (hR : R ∈ C) {p : G.Production R} (hp : IsExit G R p)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {T : V} {e : G.Production T}
    (h : ExitsVia G C (Derivation.node p ch) T e) : (⟨R, p⟩ : Σ U, G.Production U) = ⟨T, e⟩ := by
  obtain ⟨hT, he, h | ⟨o, n, hn⟩⟩ := (exitsVia_node C p ch T e).1 h
  · exact h
  · exact absurd hn (not_prod_eq_of_not_reach (not_reach_of_refs_of_not_mem hC hR
      ⟨p, fun h0 => by have := o.2.isLt; omega⟩ (fst_not_mem_of_isExit hC hR hp o)) _ hT e n)

/-! ### What the inside path records -/

/-! ### One derivation per exit-rule pass count and exit -/

/-- **One inside path per exit-rule pass count and exit.** In a no-choice cyclic component `C`, two
derivations from a rule of `C` with the same number of exit-rule passes of `C` that leave `C` by the
same exit have the same inside path. -/
theorem inComponentPath_eq_of_exitRulePassCount_eq {C : Finset V} (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) {T : V} {e : G.Production T} :
    ∀ {R : V} (τ₁ τ₂ : G.Derivation R), R ∈ C →
      exitRulePassCount G C τ₁ = exitRulePassCount G C τ₂ → ExitsVia G C τ₁ T e →
        ExitsVia G C τ₂ T e → inComponentPath C τ₁ = inComponentPath C τ₂
  | R, .node p₁ ch₁, .node p₂ ch₂, hR, hn, h₁, h₂ => by
      classical
      by_cases hp₁ : IsStay G R p₁ <;> by_cases hp₂ : IsStay G R p₂
      · obtain rfl : p₁ = p₂ := (hnc R hR).1.unique hp₁ hp₂
        obtain ⟨o, ho⟩ := exists_fst_mem_of_isStay hC hR hp₁
        have hp1 := inComponentChildren_le_one_of_isNoChoice hC hnc hR p₁
        rw [exitRulePassCount_node_of_isStay hC hR hp₁ hp1 ho,
          exitRulePassCount_node_of_isStay hC hR hp₁ hp1 ho, Nat.add_left_cancel_iff] at hn
        rw [exitsVia_node_iff_of_isStay hC hR hp₁ hp1 ho] at h₁ h₂
        rw [inComponentPath_node_of_inComponentChildren_le_one hp1 ho,
          inComponentPath_node_of_inComponentChildren_le_one hp1 ho,
          inComponentPath_eq_of_exitRulePassCount_eq hC hnc (ch₁ o.1 o.2) (ch₂ o.1 o.2) ho hn h₁ h₂]
      · obtain ⟨o, ho⟩ := exists_fst_mem_of_isStay hC hR hp₁
        have hp1 := inComponentChildren_le_one_of_isNoChoice hC hnc hR p₁
        rw [exitRulePassCount_node_of_isStay hC hR hp₁ hp1 ho, if_pos (isCyclicExitRule_of_isExit hC
            hR hp₂),
          exitRulePassCount_node_of_isExit hC hR hp₂] at hn
        omega
      · obtain ⟨o, ho⟩ := exists_fst_mem_of_isStay hC hR hp₂
        have hp1 := inComponentChildren_le_one_of_isNoChoice hC hnc hR p₂
        rw [exitRulePassCount_node_of_isStay hC hR hp₂ hp1 ho, if_pos (isCyclicExitRule_of_isExit hC
            hR hp₁),
          exitRulePassCount_node_of_isExit hC hR hp₁] at hn
        omega
      · rw [inComponentPath_node_of_isExit hC hR hp₁, inComponentPath_node_of_isExit hC hR hp₂,
          eq_of_exitsVia_node_of_isExit hC hR hp₁ ch₁ h₁,
          eq_of_exitsVia_node_of_isExit hC hR hp₂ ch₂ h₂]

/-! ### Every exit-rule pass count occurs -/

end Laps

end PricedGrammars

end InsidePathUniqueness

noncomputable section ExitRulePassExitsRealized

namespace PricedGrammars

namespace Laps

open Skeleton Condensation DerivationNodes

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- From a rule of a no-choice cyclic component `C` the forced walk through exit-free rules reaches
an exit rule: if every exit rule of `C` has, for the count `L`, an exit rule `T` of `C` each of
whose exits is realised by a derivation with `L` exit-rule passes leaving `C` by that exit, then so
does every rule of `C`. The derivation supplied is any derivation from the rule. -/
theorem exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia_of_isCyclicExitRule
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) {L : ℕ}
    (hexitRule : ∀ S ∈ C, IsCyclicExitRule G S → ∃ T, T ∈ C ∧ IsCyclicExitRule G T ∧ ∀ e :
        G.Production T, IsExit G T e →
      ∃ τ : G.Derivation S, exitRulePassCount G C τ = L ∧ ExitsVia G C τ T e) :
    ∀ {R : V} (_ : G.Derivation R), R ∈ C → ∃ T, T ∈ C ∧ IsCyclicExitRule G T ∧
      ∀ e : G.Production T, IsExit G T e →
        ∃ τ : G.Derivation R, exitRulePassCount G C τ = L ∧ ExitsVia G C τ T e
  | R, .node p ch, hR => by
      classical
      by_cases hg : IsCyclicExitRule G R
      · exact hexitRule R hR hg
      have hp : IsStay G R p := by_contra fun hp => hg (isCyclicExitRule_of_isExit hC hR hp)
      obtain ⟨o, ho⟩ := exists_fst_mem_of_isStay hC hR hp
      have hp1 := inComponentChildren_le_one_of_isNoChoice hC hnc hR p
      obtain ⟨T, hT, hTg, hf⟩ :=
        exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia_of_isCyclicExitRule hC hnc
            hexitRule
          (ch o.1 o.2) ho
      refine ⟨T, hT, hTg, fun e he => ?_⟩
      obtain ⟨τ', hτ', h'⟩ := hf e he
      let ch' : ∀ S, Fin (G.mult R p S) → G.Derivation S := fun S i =>
        if h : S = o.1 then h ▸ τ' else ch S i
      have hch' : ch' o.1 o.2 = τ' := by simp [ch']
      refine ⟨Derivation.node p ch', ?_, ?_⟩
      · rw [exitRulePassCount_node_of_isStay hC hR hp hp1 ho, if_neg hg, hch', hτ', zero_add]
      · rw [exitsVia_node_iff_of_isStay hC hR hp hp1 ho, hch']
        exact h'

/-- **Every exit-rule pass count is realised with every exit of the exit rule it reaches.** For a
productive grammar and a no-choice cyclic component `C`, from every rule `R ∈ C` and for every `L`
there is an exit rule `T` of `C` such that, for every exit `e` of `T`, some derivation from `R`
makes exactly `L` exit-rule passes of `C` and leaves `C` by `e` at `T`. -/
theorem exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia (hG : G.Productive)
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) (L : ℕ) {R : V}
    (hR : R ∈ C) :
    ∃ T, T ∈ C ∧ IsCyclicExitRule G T ∧ ∀ e : G.Production T, IsExit G T e →
      ∃ τ : G.Derivation R, exitRulePassCount G C τ = L ∧ ExitsVia G C τ T e := by
  classical
  have w : ∀ U, G.Derivation U := fun U =>
    Classical.choice (G.nonempty_derivation_of_isProductive (hG U))
  induction L generalizing R with
  | zero =>
    refine exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia_of_isCyclicExitRule hC hnc
      (fun S hS hg => ⟨S, hS, hg, fun e he => ?_⟩) (w R) hR
    exact ⟨Derivation.node e fun U _ => w U, exitRulePassCount_node_of_isExit hC hS he _, hS, he,
      .root _, rfl⟩
  | succ L ih =>
    refine exists_isCyclicExitRule_forall_exitRulePassCount_eq_exitsVia_of_isCyclicExitRule hC hnc
      (fun S hS hg => ?_) (w R) hR
    obtain ⟨q, hq, -⟩ := (hnc S hS).1
    obtain ⟨o, ho⟩ := exists_fst_mem_of_isStay hC hS hq
    have hq1 := inComponentChildren_le_one_of_isNoChoice hC hnc hS q
    obtain ⟨T, hT, hTg, hf⟩ := ih ho
    refine ⟨T, hT, hTg, fun e he => ?_⟩
    obtain ⟨τ', hτ', h'⟩ := hf e he
    let ch' : ∀ U, Fin (G.mult S q U) → G.Derivation U := fun U _ =>
      if h : U = o.1 then h ▸ τ' else w U
    have hch' : ch' o.1 o.2 = τ' := by simp [ch']
    refine ⟨Derivation.node q ch', ?_, ?_⟩
    · rw [exitRulePassCount_node_of_isStay hC hS hq hq1 ho, if_pos hg, hch', hτ', add_comm]
    · rw [exitsVia_node_iff_of_isStay hC hS hq hq1 ho, hch']
      exact h'

end Laps

end PricedGrammars

end ExitRulePassExitsRealized
