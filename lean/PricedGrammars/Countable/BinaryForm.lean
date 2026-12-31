/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
public import PricedGrammars.Countable.Skeleton

/-!
# The binary form: GROUP and FACTOR taken to the limit

A countable skeleton `G` has rules with any countable number of productions and productions with any
finite number of references. Two structure changes make both small. GROUP iterated along an
enumeration `p_0, p_1, …` of a rule's productions gives the *choice chain* `R → p_0 | ⟨R′_1⟩`, `R′_k
→ p_k | ⟨R′_{k+1}⟩`, with one helper rule per position after the first (the last position of a rule
with finitely many productions has no pass). FACTOR iterated on every production with at least three
references gives the *binarised* skeleton: a production `p → ⟨S_0⟩⟨S_1⟩⋯⟨S_{m−1}⟩` becomes `p →
⟨S_0⟩⟨F_1⟩`, `F_j → ⟨S_j⟩⟨F_{j+1}⟩`, `F_{m−2} → ⟨S_{m−2}⟩⟨S_{m−1}⟩`. The *binary form* is the
binarised choice chain: at most two productions per rule and at most two references per production.

## Main definitions

* `CountableSkeleton.ProductionEnumeration` — an enumeration of the productions of every rule: its
  length in `ℕ∞` and an equivalence of the initial segment of `ℕ` with the rule's productions.
* `CountableSkeleton.choiceChain` — the choice chain of the productions of every rule; its rules are
  the pairs `(R, k)` with `k` below the number of productions of `R`, `(R, 0)` standing for `R`.
* `CountableSkeleton.chainCharge` — a charge on the choice chain from a charge `γ` of `G` and a
  helper charge `c` on the passes: the choice of `p_k` carries `γ(p_k)`, a pass carries `c`.
* `CountableSkeleton.rowTail`, `CountableSkeleton.chainRows` — the tail `Σ_{j ≥ k} Q(p_j|R)` of a
  row function, and the rows it carries to the choice chain: `Q(p_k|R)/tail_k` for the choice,
  `tail_{k+1}/tail_k` for the pass.
* `CountableSkeleton.refList`, `CountableSkeleton.binarize`, `CountableSkeleton.binarizeCharge` —
  the reference list of a production, the binarised skeleton on `V ⊕ (factor rules)`, and its charge
  (original productions keep `γ`, factor productions carry a helper charge `c`).
* `CountableSkeleton.binaryForm` — the binarised choice chain.

## Main results

* `CountableSkeleton.nonempty_productionEnumeration` — every countable skeleton has a production
  enumeration.
* `CountableSkeleton.natCard_production_choiceChain_le_two`,
  `CountableSkeleton.refCount_binarize_le_two`, `CountableSkeleton.natCard_production_binarize_le` —
  the choice chain has at most two productions per rule; the binarised skeleton has at most two
  references per production and raises no production count.
* `CountableSkeleton.natCard_production_binaryForm_le_two`,
  `CountableSkeleton.refCount_binaryForm_le_two` — the binary form has at most two productions per
  rule and at most two references per production.

## Modeling decisions

* **The enumeration is data.** The choice chain depends on the order of each rule's productions; a
  `ProductionEnumeration` fixes it (`nonempty_productionEnumeration` shows one exists). A row of
  length `n` has helper rules `(R, k)` for `1 ≤ k < n`; at `k = n − 1` the pass is absent.
  Productions of `(R, k)` are `Option` of a proof that a pass exists: `none` is the choice of `p_k`,
  `some _` the pass.
* **The order of the references is chosen.** FACTOR needs an order on a production's references;
  `refList` reads the reference multiset as a list (`Multiset.toList`, a choice). Productions with
  at most two references are kept.
* **The helper charges are parameters** (zero, one step, carved): the charges of the original
  productions are kept and the helpers carry the given `c`.
* `chainRows` divides in `[0, ∞]`; at a tail zero the value is the junk `0/0 = 0`, read only where
  the tail is positive. It is the row data a choice chain carries, not an operation on a law.

## Scope

* The bijection of derivations between `G` and its binary form, and the isomorphism by which
  inlining onto the original rules undoes the binary form, are not stated here.
* Only the enumeration-ordered chain is built; a general choice trie (a prefix code) is not.

## Tags

countable skeleton, structure change, grouping, factoring, binarization, choice chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### Production enumerations -/

/-- **A production enumeration**: for every rule `R` the length `len R ∈ ℕ∞` of its productions and
an equivalence `{k : ℕ // k < len R} ≃ out(R)`, listing the productions as `p_0, p_1, …`. -/
structure ProductionEnumeration where
  /-- The number of productions of each rule, in `ℕ∞`. -/
  len : V → ℕ∞
  /-- The listing of each rule's productions by an initial segment of `ℕ`. -/
  enum : ∀ R, {k : ℕ // (k : ℕ∞) < len R} ≃ G.Production R

/-- **Every countable skeleton has a production enumeration.** -/
theorem nonempty_productionEnumeration : Nonempty G.ProductionEnumeration := by
  classical
  have h : ∀ R, ∃ n : ℕ∞, Nonempty ({k : ℕ // (k : ℕ∞) < n} ≃ G.Production R) := fun R => by
    by_cases hf : Finite (G.Production R)
    · obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (G.Production R)
      refine ⟨n, ⟨?_⟩⟩
      exact ((Equiv.subtypeEquivRight fun k => by simp).trans Fin.equivSubtype.symm).trans f.symm
    · have : Infinite (G.Production R) := not_finite_iff_infinite.mp hf
      have : Encodable (G.Production R) := Encodable.ofCountable _
      have : Denumerable (G.Production R) := Denumerable.ofEncodableOfInfinite _
      refine ⟨⊤, ⟨?_⟩⟩
      exact ((Equiv.subtypeUnivEquiv fun k => ENat.natCast_lt_top k)).trans
        (Denumerable.eqv (G.Production R)).symm
  choose len hlen using h
  exact ⟨⟨len, fun R => (hlen R).some⟩⟩

variable {G}

namespace ProductionEnumeration

variable (e : G.ProductionEnumeration)

/-- Every row is nonempty, so its length is positive. -/
theorem len_pos (R : V) : (0 : ℕ∞) < e.len R := by
  obtain ⟨k, hk⟩ := (e.enum R).symm (Classical.arbitrary (G.Production R))
  exact lt_of_le_of_lt (by simp) hk

/-- **The rules of the choice chain**: the pairs `(R, k)` with `k` below the length of the row
of `R`; `(R, 0)` stands for `R`, `(R, k)` for `k ≥ 1` is the helper rule `R′_k`. -/
abbrev ChainRule : Type _ := Σ R : V, {k : ℕ // (k : ℕ∞) < e.len R}

/-- The rule `(R, 0)` of the choice chain, standing for `R`. -/
def start (R : V) : e.ChainRule := ⟨R, 0, by exact_mod_cast e.len_pos R⟩

/-- The production `p_k` chosen at the chain rule `(R, k)`. -/
def chosen (r : e.ChainRule) : G.Production r.1 := e.enum r.1 r.2

end ProductionEnumeration

/-! ### The choice chain -/

/-- **The choice chain** of the productions of every rule along a production enumeration: at `(R,
k)` the choice `none` of `p_k`, with `p_k`'s references read at the rules `(S, 0)`, and, where `k +
1` is below the number of productions of `R`, the pass `some _` to `(R, k + 1)`. -/
def choiceChain (e : G.ProductionEnumeration) : CountableSkeleton e.ChainRule where
  Production r := Option {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1}
  countable _ := inferInstance
  nonempty _ := ⟨none⟩
  mult r p := match p with
    | none => (G.mult r.1 (e.chosen r)).mapDomain e.start
    | some u => Finsupp.single ⟨r.1, r.2.1 + 1, u.2⟩ 1

variable (e : G.ProductionEnumeration)

theorem choiceChain_mult_none (r : e.ChainRule) :
    (choiceChain e).mult r none = (G.mult r.1 (e.chosen r)).mapDomain e.start := rfl

theorem choiceChain_mult_some (r : e.ChainRule)
    (u : {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1}) :
    (choiceChain e).mult r (some u) = Finsupp.single ⟨r.1, r.2.1 + 1, u.2⟩ 1 := rfl

/-- **The choice chain has at most two productions per rule.** -/
theorem natCard_production_choiceChain_le_two (r : e.ChainRule) :
    Nat.card ((choiceChain e).Production r) ≤ 2 := by
  change Nat.card (Option {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1}) ≤ 2
  have hinj : Function.Injective
      (fun o : Option {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1} => o.isSome) := by
    intro a b hab
    match a, b with
    | none, none => rfl
    | some a, some b => exact congrArg some (Subsingleton.elim a b)
    | none, some _ => simp at hab
    | some _, none => simp at hab
  exact (Nat.card_le_card_of_injective _ hinj).trans (by simp)

/-- **The charge on the choice chain**: the choice of `p_k` at `(R, k)` carries `γ(p_k)`, a pass
carries the helper charge `c (R, k)`. -/
def chainCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : e.ChainRule → ℝ≥0) :
    ∀ r, (choiceChain e).Production r → ℝ≥0
  | r, none => γ r.1 (e.chosen r)
  | r, some _ => c r

/-- **The tail of a row** at position `k`: `Σ_{j ≥ k} Q(p_j|R)`. -/
def rowTail (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (k : ℕ) : ℝ≥0∞ :=
  ∑' j : {j : {j : ℕ // (j : ℕ∞) < e.len R} // k ≤ j.1}, Q R (e.enum R j.1)

/-- **The rows a choice chain carries** from a row function `Q`: at `(R, k)` the choice of `p_k` has
`Q(p_k|R)/tail_k` and the pass `tail_{k+1}/tail_k`. Division is in `[0, ∞]`: at a zero or infinite
tail both are `0`. -/
def chainRows (Q : ∀ R, G.Production R → ℝ≥0∞) : ∀ r, (choiceChain e).Production r → ℝ≥0∞
  | r, none => Q r.1 (e.chosen r) / rowTail e Q r.1 r.2.1
  | r, some _ => rowTail e Q r.1 (r.2.1 + 1) / rowTail e Q r.1 r.2.1

/-! ### Binarization -/

/-- **The reference list** of a production: its references as a list (an order chosen on the
reference multiset). -/
def refList {R : V} (p : G.Production R) : List V := (G.mult R p).toMultiset.toList

variable (G) in
/-- **The rules of the binarised skeleton**: the original rules, and for every production `p`
with `m ≥ 3` references the factor rules `F_j`, `1 ≤ j ≤ m − 2`. -/
abbrev FactorRule : Type _ :=
  V ⊕ Σ R : V, Σ p : G.Production R, {j : ℕ // 1 ≤ j ∧ j + 2 ≤ (refList p).length}

variable (G) in
/-- The productions of the binarised skeleton: the original ones, one at each factor rule. -/
abbrev FactorProduction : G.FactorRule → Type _
  | .inl R => G.Production R
  | .inr _ => Unit

variable (G) in
/-- **The binarised skeleton** (FACTOR on every production with at least three references): a
production with references `S_0, …, S_{m−1}` (`m ≥ 3`) gets the references `⟨S_0⟩⟨F_1⟩`, the factor
rule `F_j` the references `⟨S_j⟩⟨F_{j+1}⟩` and `F_{m−2}` the references `⟨S_{m−2}⟩⟨S_{m−1}⟩`;
productions with at most two references are kept. -/
def binarize : CountableSkeleton G.FactorRule where
  Production := G.FactorProduction
  countable r := by cases r <;> infer_instance
  nonempty r := by cases r <;> infer_instance
  mult r := match r with
    | .inl R => fun p =>
        if h : 3 ≤ (refList p).length then
          Finsupp.single (.inl ((refList p)[0]'(by omega))) 1 +
            Finsupp.single (.inr ⟨R, p, 1, le_rfl, by omega⟩) 1
        else (G.mult R p).mapDomain Sum.inl
    | .inr ⟨_, p, j, hj⟩ => fun _ =>
        Finsupp.single (.inl ((refList p)[j]'(by omega))) 1 +
          if h : j + 3 ≤ (refList p).length then
            Finsupp.single (.inr ⟨_, p, j + 1, by omega, by omega⟩) 1
          else Finsupp.single (.inl ((refList p)[j + 1]'(by omega))) 1

variable (G) in
/-- **The charge of the binarised skeleton**: original productions keep `γ`, the production of a
factor rule carries the helper charge `c`. -/
def binarizeCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : G.FactorRule → ℝ≥0) :
    ∀ r, (binarize G).Production r → ℝ≥0
  | .inl R, p => γ R p
  | .inr f, _ => c (.inr f)

theorem length_refList {R : V} (p : G.Production R) : (refList p).length = G.refCount p := by
  rw [refList, Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- **The binarised skeleton has at most two references per production.** -/
theorem refCount_binarize_le_two (r : G.FactorRule) (p : (binarize G).Production r) :
    (binarize G).refCount p ≤ 2 := by
  rcases r with R | ⟨R, q, j, hj⟩
  · change ((binarize G).mult (.inl R) p).degree ≤ 2
    simp only [binarize]
    split_ifs with h
    · simp [map_add]
    · rw [Finsupp.degree_mapDomain]
      have := length_refList (G := G) p
      calc (G.mult R p).degree = G.refCount p := rfl
        _ = (refList (G := G) p).length := this.symm
        _ ≤ 2 := by omega
  · change ((binarize G).mult (.inr ⟨R, q, j, hj⟩) p).degree ≤ 2
    simp only [binarize]
    split_ifs <;> simp [map_add]

/-- **Binarization raises no production count**: an original rule has at most as many productions as
before, a factor rule at most one. -/
theorem natCard_production_binarize_le (r : G.FactorRule) :
    Nat.card ((binarize G).Production r) ≤
      Sum.elim (fun R => Nat.card (G.Production R)) (fun _ => 1) r := by
  rcases r with R | f
  · exact le_rfl
  · change Nat.card Unit ≤ 1
    simp

/-! ### The binary form -/

/-- **The binary form** of `G` along a production enumeration: the binarised choice chain. -/
abbrev binaryForm : CountableSkeleton (choiceChain e).FactorRule := binarize (choiceChain e)

/-- **The binary form has at most two productions per rule.** -/
theorem natCard_production_binaryForm_le_two (r : (choiceChain e).FactorRule) :
    Nat.card ((binaryForm e).Production r) ≤ 2 := by
  refine (natCard_production_binarize_le r).trans ?_
  rcases r with r | f
  · exact natCard_production_choiceChain_le_two e r
  · simp

/-- **The binary form has at most two references per production.** -/
theorem refCount_binaryForm_le_two (r : (choiceChain e).FactorRule)
    (p : (binaryForm e).Production r) : (binaryForm e).refCount p ≤ 2 :=
  refCount_binarize_le_two r p

end CountableSkeleton

end PricedGrammars

end
