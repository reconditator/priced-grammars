/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryForm
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.SkeletonRuleIso
import PricedGrammars.Classical.Data.FinsuppList

/-!
# Inlining undoes FACTOR

The binarised skeleton `binarize H` (FACTOR on every production with at least three references)
keeps the rules of `H` as the rules `inl R` and adds the factor rules of the combs. Inline it onto
its original rules: a block at `inl R` is a production `p` of `R` with its comb, the factor rules
below `p`, each with its one production; the comb is the only one, and its core-rule leaves are the
references of `p`. So the grammar inlined onto the original rules is `H` again: block for
production, references for references; the block law of the rows FACTOR carries (the original rows,
one at every factor rule) is the original row, and the accumulated charge is the production's charge
plus the helper charges of its comb.

## Main definitions

* `CountableSkeleton.factorCore` — the original rules `inl R` of the binarised skeleton.
* `CountableSkeleton.binarizeRows` — the rows FACTOR carries: the original rows, and one at every
  factor rule.
* `CountableSkeleton.factorHelperCharge` — the helper charges of the comb of a production.
* `CountableSkeleton.factorBlockEquiv` — the productions of `R` and the blocks at `inl R`.
* `CountableSkeleton.factorInlineIso` — the isomorphism of `H` with the binarised skeleton inlined
  onto its original rules.

## Main results

* `CountableSkeleton.blockMult_factorBlock` — the references of the block of `p` are `p`'s
  references.
* `CountableSkeleton.blockLaw_factorBlock` — the block law of the carried rows is the row;
  any row function.
* `CountableSkeleton.accumulatedCharge_factorBlock` — the accumulated charge of the block of `p` is
  `γ(p)` plus the helper charges of its comb; any charge, any helper charges.
* `CountableSkeleton.nodeCount_factorBlock` — the block of `p` has `1 + (|p| − 2)` nodes.

## Modeling decisions

* A block of the binarised skeleton at the original rules is a derivation of its killed region;
  the comb of a production is the unique such derivation from its first factor rule.
* The helper charges of a comb are summed over the factor positions `1 ≤ j ≤ |p| − 2`, read through
  a function of the position that is zero off the comb.

## Scope

Only the inlining onto all original rules is stated here; inlining onto a smaller set of rules is
stated in another module (`CountableSkeleton.binarizeInlineIso`).

## Tags

countable skeleton, factoring, binarization, inlining, block, isomorphism
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

variable {W : Type*} {H : CountableSkeleton W}

/-! ### The killed region of the binarised skeleton at its original rules -/

variable (H) in
/-- **The original rules** `inl R` of the binarised skeleton. -/
abbrev factorCore : Set H.FactorRule := Set.range Sum.inl

/-- A production of `R`, read at the original rule `inl R` of the binarised skeleton. -/
abbrev toKilled {R : W} (p : H.Production R) : (binarize H).Production (.inl R) := p

theorem binarize_mult_inl (R : W) (p : H.Production R) :
    (binarize H).mult (.inl R) (toKilled p) =
      if h : 3 ≤ (refList p).length then
        Finsupp.single (Sum.inl ((refList p)[0]'(by omega)) : H.FactorRule) 1 +
          Finsupp.single (Sum.inr ⟨R, p, 1, le_rfl, by omega⟩ : H.FactorRule) 1
      else (H.mult R p).mapDomain Sum.inl := rfl

theorem binarize_mult_inr (R : W) (p : H.Production R) (j : ℕ)
    (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length) (u : Unit) :
    (binarize H).mult (.inr ⟨R, p, j, hj⟩) u =
      Finsupp.single (Sum.inl ((refList p)[j]'(by omega)) : H.FactorRule) 1 +
        if h : j + 3 ≤ (refList p).length then
          Finsupp.single (Sum.inr ⟨R, p, j + 1, by omega, by omega⟩ : H.FactorRule) 1
        else Finsupp.single (Sum.inl ((refList p)[j + 1]'(by omega)) : H.FactorRule) 1 := rfl

theorem inl_mem_factorCore (R : W) : (Sum.inl R : H.FactorRule) ∈ factorCore H := ⟨R, rfl⟩

theorem inr_notMem_factorCore (f) : (Sum.inr f : H.FactorRule) ∉ factorCore H := by
  rintro ⟨R, hR⟩
  exact Sum.inl_ne_inr hR

variable (H) in
/-- **The killed region of the binarised skeleton at its original rules**: the comb of every
production is kept, every reference to an original rule is cut. -/
abbrev factorKilled : CountableSkeleton H.FactorRule := (binarize H).killedRegion (factorCore H)

/-- At an original rule, the killed production's references are the first factor rule of the comb,
if any. -/
theorem killed_mult_inl (R : W) (p : H.Production R) :
    (factorKilled H).mult (.inl R) (toKilled p) =
      if h : 3 ≤ (refList p).length then
        Finsupp.single (Sum.inr ⟨R, p, 1, le_rfl, by omega⟩ : H.FactorRule) 1
      else 0 := by
  ext b
  rw [killedRegion_mult_apply (G := binarize H) _ (Sum.inl R) (toKilled p) b,
    binarize_mult_inl R p]
  rcases b with S | f
  · rw [if_pos (inl_mem_factorCore S)]
    split_ifs <;> simp
  · rw [if_neg (inr_notMem_factorCore f)]
    split_ifs with h
    · simp
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      rfl

/-- At a factor rule, the killed production's references are the next factor rule of the comb, if
any. -/
theorem killed_mult_inr (R : W) (p : H.Production R) (j : ℕ)
    (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length)
    (u : (factorKilled H).Production (.inr ⟨R, p, j, hj⟩)) :
    (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u =
      if h : j + 3 ≤ (refList p).length then
        Finsupp.single (Sum.inr ⟨R, p, j + 1, by omega, by omega⟩ : H.FactorRule) 1
      else 0 := by
  ext b
  rw [killedRegion_mult_apply (G := binarize H) _ (Sum.inr ⟨R, p, j, hj⟩) u b,
    binarize_mult_inr R p j hj u]
  rcases b with S | f
  · rw [if_pos (inl_mem_factorCore S)]
    split_ifs <;> simp
  · rw [if_neg (inr_notMem_factorCore f)]
    split_ifs with h <;> simp

/-- In the killed region, a reference of a production of an original rule is to the first factor
rule of the comb. -/
theorem eq_of_killed_mult_inl_pos {R : W} {p : H.Production R}
    {b : H.FactorRule} (hb : 0 < (factorKilled H).mult (.inl R) (toKilled p) b) :
    ∃ h : 3 ≤ (refList p).length,
      b = Sum.inr ⟨R, p, 1, le_rfl, h⟩ := by
  rw [killed_mult_inl] at hb
  split_ifs at hb with h
  · refine ⟨h, ?_⟩
    by_contra hne
    simp [Ne.symm hne] at hb
  · simp at hb

/-- In the killed region, a reference of a production of a factor rule is to the next factor rule of
the comb. -/
theorem eq_of_killed_mult_inr_pos {R : W} {p : H.Production R} {j : ℕ}
    {hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length}
    {u : (factorKilled H).Production (.inr ⟨R, p, j, hj⟩)} {b : H.FactorRule}
    (hb : 0 < (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u b) :
    ∃ h : j + 3 ≤ (refList p).length, b = Sum.inr ⟨R, p, j + 1, Nat.le_add_left 1 j, h⟩ := by
  rw [killed_mult_inr] at hb
  split_ifs at hb with h
  · refine ⟨h, ?_⟩
    by_contra hne
    simp [Ne.symm hne] at hb
  · simp at hb

open Classical in
/-- At an original rule, the references kept as core-rule leaves. -/
theorem filter_mult_inl (R : W) (p : H.Production R) :
    ((binarize H).mult (.inl R) (toKilled p)).filter (· ∈ factorCore H) =
      if h : 3 ≤ (refList p).length then
        Finsupp.single (Sum.inl ((refList p)[0]'(by omega)) : H.FactorRule) 1
      else (H.mult R p).mapDomain Sum.inl := by
  ext b
  rw [Finsupp.filter_apply, binarize_mult_inl R p]
  rcases b with S | f
  · rw [if_pos (inl_mem_factorCore S)]
    split_ifs <;> simp
  · rw [if_neg (inr_notMem_factorCore f)]
    split_ifs with h
    · simp
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]

open Classical in
/-- At a factor rule, the references kept as core-rule leaves. -/
theorem filter_mult_inr (R : W) (p : H.Production R) (j : ℕ)
    (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length)
    (u : (factorKilled H).Production (.inr ⟨R, p, j, hj⟩)) :
    ((binarize H).mult (.inr ⟨R, p, j, hj⟩) u).filter (· ∈ factorCore H) =
      Finsupp.single (Sum.inl ((refList p)[j]'(by omega)) : H.FactorRule) 1 +
        if h : j + 3 ≤ (refList p).length then 0
        else Finsupp.single (Sum.inl ((refList p)[j + 1]'(by omega)) : H.FactorRule) 1 := by
  ext b
  rw [Finsupp.filter_apply, binarize_mult_inr R p j hj u]
  rcases b with S | f
  · rw [if_pos (inl_mem_factorCore S)]
    split_ifs <;> simp
  · rw [if_neg (inr_notMem_factorCore f)]
    split_ifs <;> simp

/-! ### The comb -/

/-- **The comb is unique**: at a factor rule the killed region has at most one derivation. -/
theorem subsingleton_factorDerivation :
    ∀ {a : H.FactorRule} (τ τ' : (factorKilled H).Derivation a), a.isRight → τ = τ' := by
  intro a τ
  induction τ with
  | @node a u ch ih =>
    intro τ' ha
    cases τ' with
    | node u' ch' =>
      rcases a with R | ⟨R, p, j, hj⟩
      · simp at ha
      · obtain rfl : u = u' := Subsingleton.elim (α := Unit) _ _
        congr 1
        funext b i
        obtain ⟨h, rfl⟩ := eq_of_killed_mult_inr_pos i.pos
        exact ih _ i _ rfl

/-- **The comb exists**: the killed region has a derivation from every factor rule. -/
theorem nonempty_factorDerivation (R : W) (p : H.Production R) :
    ∀ n j (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length), (refList p).length - j = n →
      Nonempty ((factorKilled H).Derivation (.inr ⟨R, p, j, hj⟩)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hn
    have key : ∀ b, Fin ((factorKilled H).mult (.inr ⟨R, p, j, hj⟩) () b) →
        Nonempty ((factorKilled H).Derivation b) := by
      intro b i
      obtain ⟨h, rfl⟩ := eq_of_killed_mult_inr_pos i.pos
      exact ih ((refList p).length - (j + 1)) (by omega) (j + 1) _ rfl
    exact ⟨.node (G := factorKilled H) () fun b i => Classical.choice (key b i)⟩

/-! ### The block of a production -/

theorem nonempty_children_inl (R : W) (p : H.Production R)
    (b : H.FactorRule) (i : Fin ((factorKilled H).mult (.inl R) (toKilled p) b)) :
    Nonempty ((factorKilled H).Derivation b) := by
  obtain ⟨h, rfl⟩ := eq_of_killed_mult_inl_pos i.pos
  exact nonempty_factorDerivation R p _ 1 _ rfl

/-- **The block of a production** at the original rules: the production with its comb. -/
def factorBlock (R : W) (p : H.Production R) : (binarize H).Block (factorCore H) (.inl R) :=
  .node (G := factorKilled H) (toKilled p) fun b i =>
    Classical.choice (nonempty_children_inl R p b i)

/-- The production at the root of a block. -/
def rootProduction {R : W} : (binarize H).Block (factorCore H) (.inl R) → H.Production R
  | .node p _ => p

theorem factorBlock_rootProduction {R : W} (τ : (binarize H).Block (factorCore H) (.inl R)) :
    factorBlock R (rootProduction τ) = τ := by
  rcases τ with ⟨p, ch⟩
  change Derivation.node _ _ = Derivation.node p ch
  congr 1
  funext b i
  obtain ⟨h, rfl⟩ := eq_of_killed_mult_inl_pos i.pos
  exact subsingleton_factorDerivation _ _ rfl

/-- **The productions of a rule are the blocks at its original rule**: every block is a production
with its comb. -/
def factorBlockEquiv (R : W) : H.Production R ≃ (binarize H).Block (factorCore H) (.inl R) where
  toFun := factorBlock R
  invFun := rootProduction
  left_inv _ := rfl
  right_inv := factorBlock_rootProduction

theorem factorBlockEquiv_apply (R : W) (p : H.Production R) :
    factorBlockEquiv R p = factorBlock R p := rfl

/-! ### References -/

/-- The references of a production, one by one, add up to its reference multiset. -/
theorem sum_map_single_refList (R : W) (p : H.Production R) :
    ((refList p).map fun x => Finsupp.single x 1).sum = H.mult R p := by
  classical
  rw [← Multiset.toFinsupp_coe_list, Multiset.toFinsupp_eq_iff]
  exact Multiset.coe_toList _

theorem blockMult_factorComb (R : W) (p : H.Production R) :
    ∀ n j (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length), (refList p).length - j = n →
      ∀ τ : (factorKilled H).Derivation (.inr ⟨R, p, j, hj⟩),
        (binarize H).blockMult (factorCore H) τ =
          (((refList p).drop j).map fun x => Finsupp.single (Sum.inl x : H.FactorRule) 1).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hn τ
    rcases τ with ⟨u, ch⟩
    rw [blockMult_node, filter_mult_inr R p j hj u,
      List.drop_eq_getElem_cons (by omega : j < (refList p).length), List.map_cons,
      List.sum_cons, add_assoc]
    congr 1
    by_cases h : j + 3 ≤ (refList p).length
    · have hk : (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u =
          Finsupp.single (Sum.inr ⟨R, p, j + 1, Nat.le_add_left 1 j, h⟩ : H.FactorRule) 1 := by
        rw [killed_mult_inr, dif_pos h]
      rw [dif_pos h, zero_add, sum_children_of_mult_eq_single u hk]
      exact ih _ (by omega) (j + 1) _ rfl _
    · have hk : (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u = 0 := by
        rw [killed_mult_inr, dif_neg h]
      rw [dif_neg h, sum_children_of_mult_eq_zero u hk, add_zero,
        List.drop_eq_getElem_cons (by omega : j + 1 < (refList p).length),
        List.drop_eq_nil_of_le (by omega)]
      simp

/-- **The references of the block of `p` are `p`'s references**, at the original rules. -/
theorem blockMult_factorBlock (R : W) (p : H.Production R) :
    (binarize H).blockMult (factorCore H) (factorBlock R p) = (H.mult R p).mapDomain Sum.inl := by
  refine (blockMult_node (G := binarize H) (factorCore H) (R := .inl R)
    (toKilled (H := H) p) _).trans ?_
  rw [filter_mult_inl R p]
  by_cases h : 3 ≤ (refList p).length
  · have hk : (factorKilled H).mult (.inl R) (toKilled p) =
        Finsupp.single (Sum.inr ⟨R, p, 1, le_rfl, h⟩ : H.FactorRule) 1 := by
      rw [killed_mult_inl, dif_pos h]
    rw [dif_pos h, sum_children_of_mult_eq_single (K := factorKilled H) (x := .inl R)
      (toKilled (H := H) p) hk,
      blockMult_factorComb R p _ 1 _ rfl, ← sum_map_single_refList R p,
      Finsupp.mapDomain_sum_map_single]
    conv_rhs => rw [← List.drop_zero (l := refList p),
      List.drop_eq_getElem_cons (by omega : 0 < (refList p).length)]
    rw [List.map_cons, List.sum_cons]
  · have hk : (factorKilled H).mult (.inl R) (toKilled p) = 0 := by
      rw [killed_mult_inl, dif_neg h]
    rw [dif_neg h, sum_children_of_mult_eq_zero (K := factorKilled H) (x := .inl R)
      (toKilled (H := H) p) hk, add_zero]

/-! ### The rows FACTOR carries -/

/-- **The rows FACTOR carries** from a row function `Q` of `H`: the original productions keep `Q`,
the production of every factor rule has one. -/
def binarizeRows (Q : ∀ R, H.Production R → ℝ≥0∞) : ∀ r, (binarize H).Production r → ℝ≥0∞
  | .inl R, p => Q R p
  | .inr _, _ => 1

theorem derivMass_factorComb (Q : ∀ R, H.Production R → ℝ≥0∞) :
    ∀ {a : H.FactorRule} (τ : (factorKilled H).Derivation a), a.isRight →
      (factorKilled H).derivMass (binarizeRows Q) τ = 1 := by
  intro a τ
  induction τ with
  | @node a u ch ih =>
    intro ha
    rcases a with R | ⟨R, p, j, hj⟩
    · simp at ha
    · rw [derivMass_node]
      refine (congrArg₂ (· * ·) rfl (Finset.prod_eq_one fun b _ =>
        Finset.prod_eq_one fun i _ => ?_)).trans (one_mul 1)
      obtain ⟨h, rfl⟩ := eq_of_killed_mult_inr_pos i.pos
      exact ih _ i rfl

/-- **The block law of the carried rows is the row**: `Q^{V}(block of p | inl R) = Q(p|R)`. -/
theorem blockLaw_factorBlock (Q : ∀ R, H.Production R → ℝ≥0∞) (R : W) (p : H.Production R) :
    (binarize H).blockLaw (binarizeRows Q) (factorCore H) (.inl R) (factorBlock R p) = Q R p := by
  rw [blockLaw]
  refine (derivMass_node (G := factorKilled H) _ (R := .inl R)
    (toKilled (H := H) p) _).trans ?_
  refine (congrArg₂ (· * ·) rfl (Finset.prod_eq_one fun b _ =>
    Finset.prod_eq_one fun i _ => ?_)).trans (mul_one _)
  obtain ⟨h, rfl⟩ := eq_of_killed_mult_inl_pos i.pos
  exact derivMass_factorComb Q _ rfl

/-! ### Charges and sizes -/

/-- **The helper charges of the comb of `p`**: the sum, over the factor positions
`1 ≤ j ≤ |p| − 2`, of the helper charge `c` of the factor rule at `j`. -/
def factorHelperCharge (c : H.FactorRule → ℝ≥0) (R : W) (p : H.Production R) : ℝ≥0 :=
  ∑ j ∈ Finset.Ico 1 ((refList p).length - 1),
    if h : 1 ≤ j ∧ j + 2 ≤ (refList p).length then c (.inr ⟨R, p, j, h⟩) else 0

theorem accumulatedCharge_factorComb (γ : ∀ R, H.Production R → ℝ≥0) (c : H.FactorRule → ℝ≥0)
    (R : W) (p : H.Production R) :
    ∀ n j (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length), (refList p).length - j = n →
      ∀ τ : (factorKilled H).Derivation (.inr ⟨R, p, j, hj⟩),
        Derivation.accumulatedCharge (G := factorKilled H) (binarizeCharge H γ c) τ =
          ((∑ i ∈ Finset.Ico j ((refList p).length - 1),
            if h : 1 ≤ i ∧ i + 2 ≤ (refList p).length then c (.inr ⟨R, p, i, h⟩) else 0 : ℝ≥0) :
            ℝ≥0∞) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hn τ
    rcases τ with ⟨u, ch⟩
    rw [Derivation.accumulatedCharge_node,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : j < (refList p).length - 1), dif_pos hj,
      ENNReal.coe_add]
    congr 1
    by_cases h : j + 3 ≤ (refList p).length
    · have hk : (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u =
          Finsupp.single (Sum.inr ⟨R, p, j + 1, Nat.le_add_left 1 j, h⟩ : H.FactorRule) 1 := by
        rw [killed_mult_inr, dif_pos h]
      rw [sum_children_of_mult_eq_single u hk]
      exact ih _ (by omega) (j + 1) _ rfl _
    · have hk : (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u = 0 := by
        rw [killed_mult_inr, dif_neg h]
      rw [sum_children_of_mult_eq_zero u hk, Finset.Ico_eq_empty (by omega)]
      simp

/-- **The accumulated charge of the block of `p`** is `γ(p)` plus the helper charges of its comb. -/
theorem accumulatedCharge_factorBlock (γ : ∀ R, H.Production R → ℝ≥0) (c : H.FactorRule → ℝ≥0)
    (R : W) (p : H.Production R) :
    Derivation.accumulatedCharge (G := factorKilled H) (binarizeCharge H γ c) (factorBlock R p) =
      ((γ R p + factorHelperCharge c R p : ℝ≥0) : ℝ≥0∞) := by
  refine (Derivation.accumulatedCharge_node (G := factorKilled H) _ (R := .inl R)
    (toKilled (H := H) p) _).trans ?_
  rw [ENNReal.coe_add]
  congr 1
  by_cases h : 3 ≤ (refList p).length
  · have hk : (factorKilled H).mult (.inl R) (toKilled p) =
        Finsupp.single (Sum.inr ⟨R, p, 1, le_rfl, h⟩ : H.FactorRule) 1 := by
      rw [killed_mult_inl, dif_pos h]
    rw [sum_children_of_mult_eq_single (K := factorKilled H) (x := .inl R)
      (toKilled (H := H) p) hk]
    exact accumulatedCharge_factorComb γ c R p _ 1 _ rfl _
  · have hk : (factorKilled H).mult (.inl R) (toKilled p) = 0 := by
      rw [killed_mult_inl, dif_neg h]
    rw [sum_children_of_mult_eq_zero (K := factorKilled H) (x := .inl R)
      (toKilled (H := H) p) hk, factorHelperCharge,
      Finset.Ico_eq_empty (by omega)]
    simp

theorem nodeCount_factorComb (R : W) (p : H.Production R) :
    ∀ n j (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length), (refList p).length - j = n →
      ∀ τ : (factorKilled H).Derivation (.inr ⟨R, p, j, hj⟩),
        τ.nodeCount = (refList p).length - 1 - j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hn τ
    rcases τ with ⟨u, ch⟩
    rw [Derivation.nodeCount_node]
    by_cases h : j + 3 ≤ (refList p).length
    · have hk : (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u =
          Finsupp.single (Sum.inr ⟨R, p, j + 1, Nat.le_add_left 1 j, h⟩ : H.FactorRule) 1 := by
        rw [killed_mult_inr, dif_pos h]
      rw [sum_children_of_mult_eq_single u hk, ih _ (by omega) (j + 1) _ rfl _]
      omega
    · have hk : (factorKilled H).mult (.inr ⟨R, p, j, hj⟩) u = 0 := by
        rw [killed_mult_inr, dif_neg h]
      rw [sum_children_of_mult_eq_zero u hk]
      omega

/-- **The block of `p` has `1 + (|p| − 2)` nodes**: the production and its factor rules. -/
theorem nodeCount_factorBlock (R : W) (p : H.Production R) :
    Derivation.nodeCount (G := factorKilled H) (factorBlock R p) = 1 + (H.refCount p - 2) := by
  refine (Derivation.nodeCount_node (G := factorKilled H) (R := .inl R)
    (toKilled (H := H) p) _).trans ?_
  rw [← length_refList]
  congr 1
  by_cases h : 3 ≤ (refList p).length
  · have hk : (factorKilled H).mult (.inl R) (toKilled p) =
        Finsupp.single (Sum.inr ⟨R, p, 1, le_rfl, h⟩ : H.FactorRule) 1 := by
      rw [killed_mult_inl, dif_pos h]
    rw [sum_children_of_mult_eq_single (K := factorKilled H) (x := .inl R)
      (toKilled (H := H) p) hk, nodeCount_factorComb R p _ 1 _ rfl _]
    omega
  · have hk : (factorKilled H).mult (.inl R) (toKilled p) = 0 := by
      rw [killed_mult_inl, dif_neg h]
    rw [sum_children_of_mult_eq_zero (K := factorKilled H) (x := .inl R)
      (toKilled (H := H) p) hk]
    omega

/-! ### The isomorphism -/

theorem nonempty_factorBlock : ∀ r : factorCore H, Nonempty ((binarize H).Block (factorCore H) r)
  | ⟨_, R, rfl⟩ => ⟨factorBlock R (Classical.arbitrary _)⟩

variable (H) in
/-- The rules of `H` and the original rules of the binarised skeleton. -/
def factorRuleEquiv : W ≃ factorCore H := Equiv.ofInjective Sum.inl Sum.inl_injective

theorem coe_factorRuleEquiv (R : W) : (factorRuleEquiv H R : H.FactorRule) = .inl R := rfl

variable (H) in
/-- **Inlining undoes FACTOR**: `H` is isomorphic to its binarised skeleton inlined onto the
original rules, production `p` to the block of `p`, references for references. -/
def factorInlineIso :
    SkeletonRuleIso H ((binarize H).inlineOnto (factorCore H) nonempty_factorBlock) :=
  SkeletonRuleIso.ofMultEq (factorRuleEquiv H) (fun R => factorBlockEquiv R) fun R p S => by
    change (binarize H).blockMult (factorCore H) (factorBlock R p) (.inl S) = H.mult R p S
    rw [blockMult_factorBlock, Finsupp.mapDomain_apply Sum.inl_injective]

theorem factorInlineIso_ruleEquiv (R : W) :
    ((factorInlineIso H).ruleEquiv R : H.FactorRule) = .inl R := rfl

theorem factorInlineIso_productionEquiv (R : W) (p : H.Production R) :
    (factorInlineIso H).productionEquiv R p = factorBlock R p := rfl

/-- **Inlining undoes FACTOR, whole.** The isomorphism carries the rows FACTOR carries back to the
rows, every charge to the charge plus the helper charges of the comb, and the block of `p` has
`1 + (|p| − 2)` nodes. -/
theorem factorInline_readings (Q : ∀ R, H.Production R → ℝ≥0∞) (γ : ∀ R, H.Production R → ℝ≥0)
    (c : H.FactorRule → ℝ≥0) (R : W) (p : H.Production R) :
    (binarize H).blockLaw (binarizeRows Q) (factorCore H) (.inl R)
        ((factorInlineIso H).productionEquiv R p) = Q R p ∧
      ((binarize H).inlineOntoCharge (binarizeCharge H γ c) (factorCore H)
        ((factorInlineIso H).ruleEquiv R) ((factorInlineIso H).productionEquiv R p) : ℝ≥0∞) =
        ((γ R p + factorHelperCharge c R p : ℝ≥0) : ℝ≥0∞) ∧
      Derivation.nodeCount (G := factorKilled H) ((factorInlineIso H).productionEquiv R p) =
        1 + (H.refCount p - 2) :=
  ⟨blockLaw_factorBlock Q R p, by
    rw [coe_inlineOntoCharge]
    exact accumulatedCharge_factorBlock γ c R p, nodeCount_factorBlock R p⟩

end CountableSkeleton

end PricedGrammars

end
