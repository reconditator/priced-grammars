/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.SpanFormConstituents
import PricedGrammars.StructureChange.UniqueRunConditional

/-!
# The span form of `a a a`: a witness

On the one-rule grammar `S → ⟨S⟩⟨S⟩ | a` with its bodies (the first production reads its two
references in order, the second reads `a`), the sentence `a a a` has the two parses `((a a) a)`
and `(a (a a))`. Its span grammar (the span form at the start copy `(S, (0, 3))`) has exactly the
six copies `(S, i, j)` with `0 ≤ i < j ≤ 3`; the copy `(S, 1, 3)` crosses the mark `(0, 2)` on the
words `1, 2`; and exactly one parse, `((a a) a)`, respects that mark.

## Main definitions

* `SpanFormWitness.grammar`, `SpanFormWitness.body` — the witness grammar and its bodies.
* `SpanFormWitness.leafA`, `SpanFormWitness.pairA`, `SpanFormWitness.leftParse`,
  `SpanFormWitness.rightParse` — the derivations `a`, `(a a)`, `((a a) a)`, `(a (a a))`.

## Main results

* `SpanFormWitness.witness_theory` — the copies of the span grammar of `a a a` are the `(S, i, j)`
  with `i < j`, six of them; `(S, 1, 3)` crosses the mark `(0, 2)`; `a a a` has two parses, and
  one of them respects the mark.
* `SpanFormWitness.eq_parse` — a derivation yielding `a a a` is one of the two parses.
* `SpanFormWitness.isMaskProductive_spanForm` — the start copy of the span form of `a a a`
  derives, so its span grammar is formed.

## Modeling decisions

* Positions are those of the sentence checker of `a a a`, `0, …, 3`; a mark `(a, b)` brackets the
  words `a + 1, …, b`. The copies are the rules of the synchronised grammar, stated as a set
  equality and counted as a finite set.

## Scope

This is a labelled witness on one hand-built grammar and one sentence; it illustrates the size of
a span grammar and the effect of a mark, and proves nothing about other grammars.

## Tags

witness, span form, CKY item, marked constituents, ambiguity
-/

@[expose] public section

namespace PricedGrammars

namespace SpanFormWitness

open Skeleton TokenChecker

/-- **The witness skeleton**: one rule `S = 0`; `S → ⟨S⟩⟨S⟩ | a` (productions `0`, `1`). -/
def grammar : Skeleton (Fin 1) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : Fin 2).val = 0 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness bodies** over the tokens `Char`: `S → ⟨S⟩⟨S⟩` reads its two references in order,
`S → a` reads `a`. -/
def body : grammar.BodyAssignment Char where
  body {R} p := match R, p with
    | 0, ⟨0, _⟩ =>
      { items := [.ref ⟨0, ⟨0, by decide +revert⟩⟩, .ref ⟨0, ⟨1, by decide +revert⟩⟩]
        mem_refs := by decide +revert
        ordered := by decide +revert }
    | 0, ⟨1, _⟩ => ⟨[.token 'a'], by decide +revert, by decide +revert⟩

/-- A derivation from `S` placed at every rule (the one rule `S`). -/
def atRule (τ : grammar.Derivation 0) : ∀ S : Fin 1, grammar.Derivation S
  | ⟨0, _⟩ => τ

/-- **The derivation `S → a`.** -/
def leafA : grammar.Derivation 0 :=
  .node (1 : Fin 2) fun _ i => (Nat.not_lt_zero _ i.isLt).elim

/-- **The derivation `S → ⟨S⟩⟨S⟩` with both children `a`.** -/
def pairA : grammar.Derivation 0 :=
  .node (0 : Fin 2) fun S _ => atRule leafA S

/-- **The parse `((a a) a)`.** -/
def leftParse : grammar.Derivation 0 :=
  .node (0 : Fin 2) fun S i => atRule (if (i : ℕ) = 0 then pairA else leafA) S

/-- **The parse `(a (a a))`.** -/
def rightParse : grammar.Derivation 0 :=
  .node (0 : Fin 2) fun S i => atRule (if (i : ℕ) = 0 then leafA else pairA) S

/-- The yield of a node `S → ⟨S⟩⟨S⟩` is the yield of its first child followed by that of its
second. -/
theorem yield_node_zero (ch : ∀ S, Fin (grammar.mult 0 (0 : Fin 2) S) → grammar.Derivation S) :
    body.yield (.node (0 : Fin 2) ch) =
      body.yield (ch 0 ⟨0, by decide⟩) ++ body.yield (ch 0 ⟨1, by decide⟩) := by
  simp [BodyAssignment.yield, body, Body.fill, BodyItem.fill]

/-- Every derivation of the witness yields a nonempty word. -/
theorem length_yield_pos : ∀ {R : Fin 1} (τ : grammar.Derivation R),
    0 < (body.yield τ).length := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    obtain rfl : R = 0 := Subsingleton.elim _ _
    rcases p with ⟨_ | _ | n, hp⟩
    · change 0 < (body.yield (.node (0 : Fin 2) ch)).length
      rw [yield_node_zero, List.length_append]
      have := ih 0 ⟨0, by simp [grammar]⟩
      omega
    · change 0 < (body.yield (.node (1 : Fin 2) ch)).length
      simp [BodyAssignment.yield, body, Body.fill, BodyItem.fill]
    · exact absurd hp (by change ¬ n + 2 < 2; omega)

/-- Two nodes `S → ⟨S⟩⟨S⟩` with the same two children are equal. -/
theorem node_zero_ext {ch ch' : ∀ S, Fin (grammar.mult 0 (0 : Fin 2) S) → grammar.Derivation S}
    (h0 : ch 0 ⟨0, by simp [grammar]⟩ = ch' 0 ⟨0, by simp [grammar]⟩)
    (h1 : ch 0 ⟨1, by simp [grammar]⟩ = ch' 0 ⟨1, by simp [grammar]⟩) :
    (Derivation.node (0 : Fin 2) ch : grammar.Derivation 0) = .node (0 : Fin 2) ch' := by
  congr 1
  funext S i
  obtain rfl : S = 0 := Subsingleton.elim _ _
  rcases i with ⟨_ | _ | n, hi⟩
  · exact h0
  · exact h1
  · exact absurd hi (by simp [grammar])

/-- **The derivations of the witness by the length of their yield**: a derivation from `S` whose
yield has length one is `S → a`. -/
theorem eq_leafA (τ : grammar.Derivation 0) (h : (body.yield τ).length = 1) : τ = leafA := by
  cases τ with
  | node p ch =>
    rcases p with ⟨_ | _ | n, hp⟩
    · change (body.yield (.node (0 : Fin 2) ch)).length = 1 at h
      rw [yield_node_zero, List.length_append] at h
      have h₀ := length_yield_pos (ch 0 ⟨0, by simp [grammar]⟩)
      have h₁ := length_yield_pos (ch 0 ⟨1, by simp [grammar]⟩)
      omega
    · change Derivation.node (1 : Fin 2) ch = leafA
      unfold leafA
      congr 1
      funext S i
      exact (Nat.not_lt_zero _ i.isLt).elim
    · exact absurd hp (by omega)

/-- A derivation from `S` whose yield has length two is `S → ⟨S⟩⟨S⟩` with both children `a`. -/
theorem eq_pairA (τ : grammar.Derivation 0) (h : (body.yield τ).length = 2) : τ = pairA := by
  cases τ with
  | node p ch =>
    rcases p with ⟨_ | _ | n, hp⟩
    · change (body.yield (.node (0 : Fin 2) ch)).length = 2 at h
      rw [yield_node_zero, List.length_append] at h
      have h₀ := length_yield_pos (ch 0 ⟨0, by simp [grammar]⟩)
      have h₁ := length_yield_pos (ch 0 ⟨1, by simp [grammar]⟩)
      change Derivation.node (0 : Fin 2) ch = pairA
      exact node_zero_ext (eq_leafA _ (by omega)) (eq_leafA _ (by omega))
    · change (body.yield (.node (1 : Fin 2) ch)).length = 2 at h
      simp [BodyAssignment.yield, body, Body.fill, BodyItem.fill] at h
    · exact absurd hp (by omega)

/-- **The two parses of `a a a`**: a derivation from `S` yielding `a a a` is `((a a) a)` or
`(a (a a))`. -/
theorem eq_parse (τ : grammar.Derivation 0) (h : body.yield τ = ['a', 'a', 'a']) :
    τ = leftParse ∨ τ = rightParse := by
  cases τ with
  | node p ch =>
    rcases p with ⟨_ | _ | n, hp⟩
    · have hl := congrArg List.length h
      change (body.yield (.node (0 : Fin 2) ch)).length = 3 at hl
      rw [yield_node_zero, List.length_append] at hl
      have h₀ := length_yield_pos (ch 0 ⟨0, by simp [grammar]⟩)
      have h₁ := length_yield_pos (ch 0 ⟨1, by simp [grammar]⟩)
      change Derivation.node (0 : Fin 2) ch = leftParse ∨
        Derivation.node (0 : Fin 2) ch = rightParse
      rcases Nat.lt_or_ge (body.yield (ch 0 ⟨0, by simp [grammar]⟩)).length 2 with hlt | hge
      · exact Or.inr (node_zero_ext (eq_leafA _ (by omega)) (eq_pairA _ (by omega)))
      · exact Or.inl (node_zero_ext (eq_pairA _ (by omega)) (eq_leafA _ (by omega)))
    · have hl := congrArg List.length h
      change (body.yield (.node (1 : Fin 2) ch)).length = 3 at hl
      simp [BodyAssignment.yield, body, Body.fill, BodyItem.fill] at hl
    · exact absurd hp (by omega)

/-- The derivation `S → a` respects the mark `(0, 2)` read from every position. -/
theorem respectsFrom_leafA (i : ℕ) : RespectsFrom body {(0, 2)} leafA i := by
  rw [leafA]; erw [RespectsFrom.eq_1]
  refine ⟨?_, fun S k => (Nat.not_lt_zero _ k.isLt).elim⟩
  rintro ⟨m, hm, hc⟩
  rw [Finset.mem_singleton] at hm
  subst hm
  have hl : (body.yield (.node (1 : Fin 2) fun _ i =>
      (Nat.not_lt_zero _ i.isLt).elim : grammar.Derivation 0)).length = 1 := by decide
  simp only [SpanCrosses] at hc
  omega

/-- The derivation `S → ⟨S⟩⟨S⟩` with both children `a` respects the mark `(0, 2)` read from the
position `i` exactly when `i ≠ 1` (from `1` its span `(1, 3)` crosses the mark). -/
theorem respectsFrom_pairA_iff (i : ℕ) : RespectsFrom body {(0, 2)} pairA i ↔ i ≠ 1 := by
  rw [pairA]; erw [RespectsFrom.eq_1]
  have hl : (body.yield (.node (0 : Fin 2) fun S _ => atRule leafA S :
      grammar.Derivation 0)).length = 2 := by decide
  rw [hl]
  constructor
  · rintro ⟨hn, -⟩ rfl
    exact hn ⟨(0, 2), Finset.mem_singleton_self _, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · intro hi
    refine ⟨?_, fun S k => ?_⟩
    · rintro ⟨m, hm, hc⟩
      rw [Finset.mem_singleton] at hm
      subst hm
      simp only [SpanCrosses] at hc
      omega
    · obtain rfl : S = 0 := Subsingleton.elim _ _
      exact respectsFrom_leafA _

/-- **`((a a) a)` respects the mark `(0, 2)`.** -/
theorem respectsMarks_leftParse : RespectsMarks body {(0, 2)} leftParse := by
  rw [RespectsMarks, leftParse]; erw [RespectsFrom.eq_1]
  have hl : (body.yield leftParse).length = 3 := by decide
  refine ⟨?_, fun S k => ?_⟩
  · rintro ⟨m, hm, hc⟩
    rw [Finset.mem_singleton] at hm
    subst hm
    simp only [SpanCrosses] at hc
    omega
  · obtain rfl : S = 0 := Subsingleton.elim _ _
    rcases k with ⟨_ | _ | n, hk⟩
    · exact (respectsFrom_pairA_iff _).2 (by revert hk; decide)
    · exact respectsFrom_leafA _
    · exact absurd hk (by simp [grammar])

/-- **`(a (a a))` does not respect the mark `(0, 2)`**: its span `(1, 3)` crosses it. -/
theorem not_respectsMarks_rightParse : ¬ RespectsMarks body {(0, 2)} rightParse := by
  rw [RespectsMarks, rightParse]; erw [RespectsFrom.eq_1]
  rintro ⟨-, h⟩
  exact (respectsFrom_pairA_iff _).1 (h 0 ⟨1, by simp [grammar]⟩) (by decide)

/-- The span form of `a a a` is the marked span form with no marks. -/
theorem spanForm_eq_markedSpanForm_empty :
    spanForm body ['a', 'a', 'a'] = markedSpanForm body ['a', 'a', 'a'] ∅ := by
  classical
  funext x
  unfold markedSpanForm
  rw [if_neg]
  rcases x with ⟨_, ⟨_ | a, _ | b⟩⟩ <;> simp [CrossesMark]

/-- **The span form of `a a a` is formed**: its start copy `(S, 0, 3)` derives. -/
theorem isMaskProductive_spanForm :
    (grammar.stateSynchronizer _).graph.IsMaskProductive (spanForm body ['a', 'a', 'a'])
      ⟨0, (some 0, some (Fin.last _))⟩ := by
  rw [spanForm_eq_markedSpanForm_empty]
  exact markedSpanForm_isMaskProductive ⟨leftParse, by decide, respectsFrom_empty body _ 0⟩

/-- **The witness of the span form**: on `S → ⟨S⟩⟨S⟩ | a` with its bodies, the span grammar of
the sentence `a a a` has exactly the copies `(S, i, j)`, `0 ≤ i < j ≤ 3`, six of them; the copy
`(S, 1, 3)` crosses the mark `(0, 2)`; `a a a` has two parses, and exactly one of them respects
the mark. -/
theorem witness_theory :
    {y | y ∈ (grammar.stateSynchronizer _).graph.keptReachSet
        (spanForm body ['a', 'a', 'a'])
          ⟨0, (some 0, some (Fin.last _))⟩ isMaskProductive_spanForm} =
      {y | ∃ i j : Fin 4, i < j ∧ y = ⟨0, (some i, some j)⟩} ∧
    ((grammar.stateSynchronizer _).graph.keptReachSet
        (spanForm body ['a', 'a', 'a'])
          ⟨0, (some 0, some (Fin.last _))⟩ isMaskProductive_spanForm).card = 6 ∧
    CrossesMark ['a', 'a', 'a'] {(0, 2)} (some 1, some 3) ∧
    {τ : grammar.Derivation 0 | body.yield τ = ['a', 'a', 'a']}.ncard = 2 ∧
    {τ : grammar.Derivation 0 | body.yield τ = ['a', 'a', 'a'] ∧
      RespectsMarks body {(0, 2)} τ}.ncard = 1 := by
  have hset' : ∀ κ, κ = markedSpanForm body ['a', 'a', 'a'] ∅ →
      ∀ hs : (grammar.stateSynchronizer _).graph.IsMaskProductive κ
        ⟨0, (some 0, some (Fin.last _))⟩,
      {y | y ∈ (grammar.stateSynchronizer _).graph.keptReachSet κ
        ⟨0, (some 0, some (Fin.last _))⟩ hs} =
      {y | ∃ i j : Fin 4, i < j ∧ y = ⟨0, (some i, some j)⟩} := by
    rintro κ rfl hs
    have hrun : ∀ τ : grammar.Derivation 0, body.yield τ = ['a', 'a', 'a'] →
        Nonempty ((grammar.stateSynchronizer _).Run (markedSpanForm body ['a', 'a', 'a'] ∅) 0 τ
          (some 0, some (Fin.last _))) := fun τ hτ =>
      (run_markedSpanForm_nonempty_iff body _ ∅ τ).2 ⟨hτ, respectsFrom_empty body τ 0⟩
    have hr := ((grammar.stateSynchronizer _).isMaskProductive_iff_exists
      (markedSpanForm body ['a', 'a', 'a'] ∅) ⟨0, (some 0, some (Fin.last _))⟩).2
        ⟨leftParse, hrun leftParse (by decide)⟩
    ext ⟨y₁, y₂⟩
    constructor
    · intro hy
      obtain ⟨i, j, hy₂, -⟩ := exists_span_of_mem_reachSet body _
        (markedSpanForm_subset body _ ∅) ⟨0, Fin.last _, rfl, Fin.zero_le _⟩ (hs := hs) hy
      subst hy₂
      obtain ⟨-, hprod⟩ := ((grammar.stateSynchronizer _).atStart_refusal
        (markedSpanForm body ['a', 'a', 'a'] ∅) _).2 hr
      obtain ⟨t⟩ := nonempty_derivation_of_isProductive _ (hprod ⟨_, hy⟩)
      obtain ⟨τ, r⟩ := (grammar.stateSynchronizer _).runEquiv _ hr hy t
      obtain ⟨⟨-, hlen⟩, -⟩ :=
        (run_markedSpanForm_some_nonempty_iff body _ ∅ τ i j).1 ⟨r⟩
      have hpos := length_yield_pos τ
      refine ⟨i, j, Fin.lt_def.2 (by omega), ?_⟩
      obtain rfl : y₁ = 0 := Subsingleton.elim _ _
      rfl
    · rintro ⟨i, j, hij, hy⟩
      rw [hy]
      have key : ∀ i j : Fin 4, i < j →
          0 < nodeSpanCountFrom body 0 i j leftParse ((0 : Fin 4) : ℕ) ∨
            0 < nodeSpanCountFrom body 0 i j rightParse ((0 : Fin 4) : ℕ) := by
        decide
      have hmem : ∀ τ : grammar.Derivation 0, body.yield τ = ['a', 'a', 'a'] →
          0 < nodeSpanCountFrom body 0 i j τ ((0 : Fin 4) : ℕ) →
          (⟨0, (some i, some j)⟩ : Σ _ : Fin 1, Option (Fin 4) × Option (Fin 4)) ∈
            (grammar.stateSynchronizer _).graph.keptReachSet
              (markedSpanForm body ['a', 'a', 'a'] ∅)
                ⟨0, (some 0, some (Fin.last _))⟩ hs := by
        intro τ hτ hpos
        obtain ⟨r⟩ := hrun τ hτ
        refine (grammar.stateSynchronizer _).mem_reachSet_of_runCharge_pos _ hr τ r _ ?_
        rw [runCharge_markedSpanForm body ['a', 'a', 'a'] ∅
          (followsSpanRecursion_nodeSpanCountFrom body) 0 i j τ 0 (Fin.last _) r]
        exact_mod_cast hpos
      rcases key i j hij with h | h
      · exact hmem leftParse (by decide) h
      · exact hmem rightParse (by decide) h
  have hset := hset' _ spanForm_eq_markedSpanForm_empty isMaskProductive_spanForm
  refine ⟨hset, ?_, ?_, ?_, ?_⟩
  · have hfin : (grammar.stateSynchronizer _).graph.keptReachSet
        (spanForm body ['a', 'a', 'a'])
          ⟨0, (some 0, some (Fin.last _))⟩ isMaskProductive_spanForm =
        Finset.univ.filter fun y : (Σ _ : Fin 1, Option (Fin 4) × Option (Fin 4)) =>
          ∃ i j : Fin 4, i < j ∧ y = ⟨0, (some i, some j)⟩ := by
      ext y
      simpa using Set.ext_iff.1 hset y
    rw [hfin]
    decide
  · exact ⟨(0, 2), Finset.mem_singleton_self _, Or.inr ⟨by decide, by decide, by decide⟩⟩
  · have hpair : {τ : grammar.Derivation 0 | body.yield τ = ['a', 'a', 'a']} =
        {leftParse, rightParse} := by
      ext τ
      refine ⟨fun h => eq_parse τ h, ?_⟩
      rintro (rfl | rfl) <;> decide
    have hne : leftParse ≠ rightParse := fun h => by
      have := congrArg (fun τ => nodeSpanCountFrom body 0 1 3 τ 0) h
      revert this
      decide
    rw [hpair, Set.ncard_pair hne]
  · have hone : {τ : grammar.Derivation 0 | body.yield τ = ['a', 'a', 'a'] ∧
        RespectsMarks body {(0, 2)} τ} = {leftParse} := by
      ext τ
      refine ⟨fun ⟨hy, hresp⟩ => ?_, ?_⟩
      · rcases eq_parse τ hy with rfl | rfl
        · rfl
        · exact absurd hresp not_respectsMarks_rightParse
      · rintro rfl
        exact ⟨by decide, respectsMarks_leftParse⟩
    rw [hone, Set.ncard_singleton]

end SpanFormWitness

end PricedGrammars
