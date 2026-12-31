/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Sweep.ExactRepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.Sweep.FinsetBrackets
import PricedGrammars.Sweep.Ramp.GeometricClockStages
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.StageLevelReadings

/-!
# The three-size grammars

For counts `K`, `M`, `L` with `L ≥ 1` and a length `k`, the grammar
`s → a₁ | … | a_K | ⟨T⟩`, `T → b₁ | … | b_M | ⟨U⟩`, `U → c₁⟨W⟩ᵏ | … | c_L⟨W⟩ᵏ`, `W → w` has `K`
derivations of size `1`, `M` of size `2` and `L` of size `k + 3`, and no others. It is finite and
acyclic, and it lets the numbers of derivations of three sizes be chosen freely.

## Main results

* `ThreeSizesSweepWitness.admissible` — at `k ≥ 1` the grammar is productive and its start reaches
  every rule.
* `ThreeSizesSweepWitness.bijective_deriv` — the derivations are `K + M + L` in number, listed by
  `deriv`; `nodeCount_deriv` gives their sizes and `prob_deriv` their likelihoods.
* `ThreeSizesSweepWitness.isSubcriticalLaw_of_isProperLaw` — every proper law is subcritical.
* `ThreeSizesSweepWitness.sum_nodeCount` — a sum over the derivations of a function of the size.
* `ThreeSizesSweepWitness.IsThreeSize` — finitely many outcomes of three sizes with given counts,
  which the derivations are at `K, M ≥ 1` (`isThreeSize_nodeCount`); `IsThreeSize.exists_mass` and
  `IsThreeSize.exists_isMember` read and build the members of a truncated family on them.
* `ThreeSizesSweepWitness.IsThreeSize.reading_zero`, `…reading_one`, `…reading_two` — the reading of
  the stages `0`, `1`, `2` on the geometric clock from `1`, as a sum over the three sizes of
  `ThreeSizesSweepWitness.expectedRepeats`.
* `ThreeSizesSweepWitness.expectedRepeats_mem` — the expected repeats of an outcome lie between
  its pairs of draws less a sixth of the cube of its expected hits and its pairs of draws.

## Modeling decisions

* The reference production of `s` and of `T` is the one of index `0`.
* The expected repeats of an outcome are its expected number of draws beyond the first: its
  expected hits over the three stages less the chance that it is drawn at all.

## Scope

* A hand-built family of grammars: a shared object of the modules that follow the sweep on it.
* The readings are those of the exact measure at the first three stages of one clock.

## Tags

witness, derivation size, sweep, acyclic grammar
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars.ThreeSizesSweepWitness

open Skeleton DerivationLaw

variable (K M L k : ℕ) [NeZero L]

/-- **The three-size grammar**: rules `s = 0`, `T = 1`, `U = 2`, `W = 3`;
`s → ⟨T⟩ | a₁ | … | a_K`, `T → ⟨U⟩ | b₁ | … | b_M`, `U → c₁⟨W⟩ᵏ | … | c_L⟨W⟩ᵏ`, `W → w`. -/
abbrev skeleton : Skeleton (Fin 4) where
  Production R := Fin (![K + 1, M + 1, L, 1] R)
  eFin _ := inferInstance
  nonempty R := by
    fin_cases R
    exacts [⟨⟨0, Nat.succ_pos K⟩⟩, ⟨⟨0, Nat.succ_pos M⟩⟩, ⟨⟨0, Nat.pos_of_neZero L⟩⟩,
      ⟨⟨0, one_pos⟩⟩]
  mult R p S := if R = 0 ∧ p.val = 0 ∧ S = 1 ∨ R = 1 ∧ p.val = 0 ∧ S = 2 then 1
    else if R = 2 ∧ S = 3 then k else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

variable {K M L k}

/-! ### The productions -/

/-- The productions of `s` in the three-size grammar: index `0` is `⟨T⟩`, the others the terminals.
-/
def startProd (i : Fin (K + 1)) : (skeleton K M L k).Production 0 := i

/-- The productions of `T` in the three-size grammar: index `0` is `⟨U⟩`, the others the terminals.
-/
def midProd (i : Fin (M + 1)) : (skeleton K M L k).Production 1 := i

/-- The productions of `U` in the three-size grammar. -/
def deepProd (j : Fin L) : (skeleton K M L k).Production 2 := j

/-- The production of `W` in the three-size grammar. -/
def wordProd : (skeleton K M L k).Production 3 := (0 : Fin 1)

lemma mult_startProd_zero (S : Fin 4) (hS : S ≠ 1) :
    (skeleton K M L k).mult 0 (startProd 0) S = 0 := by
  fin_cases S <;> first | rfl | exact absurd rfl hS

lemma mult_midProd_zero (S : Fin 4) (hS : S ≠ 2) :
    (skeleton K M L k).mult 1 (midProd 0) S = 0 := by
  fin_cases S <;> first | rfl | exact absurd rfl hS

lemma mult_startProd_zero_one : (skeleton K M L k).mult 0 (startProd 0) 1 = 1 := rfl

lemma mult_midProd_zero_two : (skeleton K M L k).mult 1 (midProd 0) 2 = 1 := rfl

lemma mult_startProd_succ (i : Fin K) (S : Fin 4) :
    (skeleton K M L k).mult 0 (startProd i.succ) S = 0 := by
  fin_cases S <;> simp [startProd]

lemma mult_midProd_succ (i : Fin M) (S : Fin 4) :
    (skeleton K M L k).mult 1 (midProd i.succ) S = 0 := by
  fin_cases S <;> simp [midProd]

lemma mult_deepProd (j : Fin L) (S : Fin 4) (hS : S ≠ 3) :
    (skeleton K M L k).mult 2 (deepProd j) S = 0 := by
  fin_cases S <;> first | rfl | exact absurd rfl hS

lemma mult_deepProd_three (j : Fin L) : (skeleton K M L k).mult 2 (deepProd j) 3 = k := rfl

lemma mult_wordProd (S : Fin 4) : (skeleton K M L k).mult 3 wordProd S = 0 := by
  fin_cases S <;> rfl

lemma eq_startProd (p : (skeleton K M L k).Production 0) :
    p = startProd 0 ∨ ∃ i : Fin K, p = startProd i.succ :=
  Fin.cases (motive := fun p => p = startProd 0 ∨ ∃ i : Fin K, p = startProd i.succ)
    (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) (p : Fin (K + 1))

lemma eq_midProd (p : (skeleton K M L k).Production 1) :
    p = midProd 0 ∨ ∃ i : Fin M, p = midProd i.succ :=
  Fin.cases (motive := fun p => p = midProd 0 ∨ ∃ i : Fin M, p = midProd i.succ)
    (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) (p : Fin (M + 1))

lemma eq_wordProd (p : (skeleton K M L k).Production 3) : p = wordProd :=
  Subsingleton.elim (α := Fin 1) _ _

/-! ### The derivations -/

/-- The derivation `W → w` of the three-size grammar. -/
def wordDeriv : (skeleton K M L k).Derivation 3 := childlessDeriv wordProd mult_wordProd

/-- The children of a derivation from `U` in the three-size grammar: `W → w` at every occurrence. -/
def bodyChild (j : Fin L) (S : Fin 4) (i : Fin ((skeleton K M L k).mult 2 (deepProd j) S)) :
    (skeleton K M L k).Derivation S :=
  if hS : S = 3 then hS ▸ wordDeriv else Fin.elim0 (Fin.cast (mult_deepProd j S hS) i)

/-- The derivation `U → c_j⟨W⟩ᵏ` with `W → w` hung at every occurrence, in the three-size grammar.
-/
def bodyDeriv (j : Fin L) : (skeleton K M L k).Derivation 2 := .node (deepProd j) (bodyChild j)

/-- **The derivations from the start** of the three-size grammar: `s → a_i`; `s → ⟨T⟩`, `T → b_i`;
and `s → ⟨T⟩`, `T → ⟨U⟩`, `U → c_j⟨W⟩ᵏ`. -/
def deriv : Fin K ⊕ Fin M ⊕ Fin L → (skeleton K M L k).Derivation 0
  | .inl i => childlessDeriv (startProd i.succ) (mult_startProd_succ i)
  | .inr (.inl i) => singleChildDeriv (startProd 0) mult_startProd_zero
      (childlessDeriv (midProd i.succ) (mult_midProd_succ i))
  | .inr (.inr j) => singleChildDeriv (startProd 0) mult_startProd_zero
      (singleChildDeriv (midProd 0) mult_midProd_zero (bodyDeriv j))

lemma eq_wordDeriv (σ : (skeleton K M L k).Derivation 3) : σ = wordDeriv := by
  cases σ with
  | node p ch =>
    obtain rfl := eq_wordProd p
    exact node_eq_childlessDeriv _ _ ch

lemma exists_eq_bodyDeriv (σ : (skeleton K M L k).Derivation 2) :
    ∃ j : Fin L, σ = bodyDeriv j := by
  have key : ∀ (j : Fin L) (ch : ∀ S, Fin ((skeleton K M L k).mult 2 (deepProd j) S) →
      (skeleton K M L k).Derivation S), Derivation.node (deepProd j) ch = bodyDeriv j := by
    refine fun j ch => congrArg (Derivation.node (deepProd j)) (funext fun S => funext fun i => ?_)
    by_cases hS : S = 3
    · subst hS
      rw [eq_wordDeriv (bodyChild j 3 i)]
      exact eq_wordDeriv _
    · exact Fin.elim0 (Fin.cast (mult_deepProd j S hS) i)
  cases σ with
  | node p ch => exact ⟨p, key p ch⟩

/-- Every child of a derivation from `U` in the three-size grammar is `W → w`: it has one node and
likelihood `1`. Here the row at the production of `W` is `1`. -/
lemma nodeCount_child_and_prob_child {j : Fin L} (Q : (skeleton K M L k).ProdFun)
    (hQ : Q 3 wordProd = 1)
    (ch : ∀ S, Fin ((skeleton K M L k).mult 2 (deepProd j) S) → (skeleton K M L k).Derivation S)
    (c : Σ S, Fin ((skeleton K M L k).mult 2 (deepProd j) S)) :
    nodeCount (ch c.1 c.2) = 1 ∧ (ch c.1 c.2).prob Q = 1 := by
  obtain ⟨S, i⟩ := c
  by_cases hS : S = 3
  · subst hS
    change nodeCount (ch 3 i) = 1 ∧ (ch 3 i).prob Q = 1
    rw [eq_wordDeriv (ch 3 i), wordDeriv, nodeCount_childlessDeriv, prob_childlessDeriv]
    exact ⟨rfl, hQ⟩
  · exact Fin.elim0 (Fin.cast (mult_deepProd j S hS) i)

lemma nodeCount_bodyDeriv (j : Fin L) :
    nodeCount (bodyDeriv (K := K) (M := M) (k := k) j) = k + 1 := by
  rw [bodyDeriv, nodeCount_node, Finset.sum_congr rfl fun c _ =>
    (nodeCount_child_and_prob_child (fun _ _ => 1) rfl (bodyChild j) c).1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_four]
  simp [add_comm]

lemma prob_bodyDeriv (Q : (skeleton K M L k).ProdFun) (hQ : Q 3 wordProd = 1) (j : Fin L) :
    (bodyDeriv j).prob Q = Q 2 (deepProd j) := by
  rw [bodyDeriv, Derivation.prob_node, Finset.prod_congr rfl fun c _ =>
    (nodeCount_child_and_prob_child Q hQ (bodyChild j) c).2, Finset.prod_const_one, mul_one]

/-- **The sizes** in the three-size grammar: `1` for `s → a_i`, `2` through `b_i`, `k + 3` through
`c_j`. -/
theorem nodeCount_deriv (c : Fin K ⊕ Fin M ⊕ Fin L) :
    nodeCount (deriv (k := k) c) =
      Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) fun _ => k + 3) c := by
  rcases c with i | i | j
  · exact nodeCount_childlessDeriv _ _
  · rw [deriv, nodeCount_singleChildDeriv _ _ mult_startProd_zero_one, nodeCount_childlessDeriv]
    rfl
  · rw [deriv, nodeCount_singleChildDeriv _ _ mult_startProd_zero_one,
      nodeCount_singleChildDeriv _ _ mult_midProd_zero_two, nodeCount_bodyDeriv]
    simp only [Sum.elim_inr]
    ring

/-- **The likelihoods** of the listed derivations of the three-size grammar, under rows of which
that of `W` is `1`. -/
theorem prob_deriv (Q : (skeleton K M L k).ProdFun) (hQ : Q 3 wordProd = 1)
    (c : Fin K ⊕ Fin M ⊕ Fin L) :
    (deriv c).prob Q = Sum.elim (fun i : Fin K => Q 0 (startProd i.succ))
      (Sum.elim (fun i : Fin M => Q 0 (startProd 0) * Q 1 (midProd i.succ))
        fun j : Fin L => Q 0 (startProd 0) * (Q 1 (midProd 0) * Q 2 (deepProd j))) c := by
  rcases c with i | i | j
  · exact prob_childlessDeriv _ _ _
  · rw [deriv, prob_singleChildDeriv _ _ _ mult_startProd_zero_one, prob_childlessDeriv]
    rfl
  · rw [deriv, prob_singleChildDeriv _ _ _ mult_startProd_zero_one,
      prob_singleChildDeriv _ _ _ mult_midProd_zero_two, prob_bodyDeriv Q hQ]
    rfl

/-- **Every derivation of the three-size grammar is listed once.** -/
theorem bijective_deriv : Function.Bijective (deriv (K := K) (M := M) (L := L) (k := k)) := by
  constructor
  · intro c c' h
    -- a table that tells the productions of one rule apart
    have hn := congrArg nodeCount h
    have hp := fun R₀ : Fin 4 => congrArg
      (fun σ => σ.prob (G := skeleton K M L k) fun R p => if R = R₀ then (p.val : ℝ) else 1) h
    simp only [nodeCount_deriv] at hn
    rcases c with i | i | j <;> rcases c' with i' | i' | j' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hn <;> try omega
    · have h1 := hp 0
      simp only at h1
      rw [prob_deriv _ (by simp), prob_deriv _ (by simp)] at h1
      simp only [Sum.elim_inl, if_true, startProd, Nat.cast_inj, Fin.val_succ, add_left_inj] at h1
      rw [Fin.ext h1]
    · have h1 := hp 1
      simp only at h1
      rw [prob_deriv _ (by simp), prob_deriv _ (by simp)] at h1
      have h2 : i = i' := by simpa [midProd, Fin.val_inj] using h1
      rw [h2]
    · have h1 := hp 2
      simp only at h1
      rw [prob_deriv _ (by simp), prob_deriv _ (by simp)] at h1
      have h2 : j = j' := by simpa [deepProd, Fin.val_inj] using h1
      rw [h2]
  · intro τ
    cases τ with
    | node p ch =>
      obtain rfl | ⟨i, rfl⟩ := eq_startProd p
      · rw [node_eq_singleChildDeriv _ mult_startProd_zero mult_startProd_zero_one ch]
        generalize ch 1 ⟨0, _⟩ = σ
        cases σ with
        | node p' ch' =>
          obtain rfl | ⟨i, rfl⟩ := eq_midProd p'
          · rw [node_eq_singleChildDeriv _ mult_midProd_zero mult_midProd_zero_two ch']
            obtain ⟨j, hj⟩ := exists_eq_bodyDeriv (ch' 2 ⟨0, by
              rw [mult_midProd_zero_two]; exact one_pos⟩)
            rw [hj]
            exact ⟨.inr (.inr j), rfl⟩
          · rw [node_eq_childlessDeriv _ (mult_midProd_succ i) ch']
            exact ⟨.inr (.inl i), rfl⟩
      · rw [node_eq_childlessDeriv _ (mult_startProd_succ i) ch]
        exact ⟨.inl i, rfl⟩

/-- There are finitely many derivations. -/
instance finite_derivation : Finite ((skeleton K M L k).Derivation 0) :=
  Finite.of_surjective _ bijective_deriv.2

/-- **A sum over the derivations of the three-size grammar of a function of the size.** -/
theorem sum_nodeCount [Fintype ((skeleton K M L k).Derivation 0)] (g : ℕ → ℝ) :
    ∑ τ : (skeleton K M L k).Derivation 0, g (nodeCount τ) =
      K * g 1 + M * g 2 + L * g (k + 3) := by
  rw [← (Equiv.ofBijective _ bijective_deriv).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp [nodeCount_deriv, add_assoc]

/-- Every size in the three-size grammar is `1`, `2` or `k + 3`. -/
theorem nodeCount_cases (τ : (skeleton K M L k).Derivation 0) :
    nodeCount τ = 1 ∨ nodeCount τ = 2 ∨ nodeCount τ = k + 3 := by
  obtain ⟨c, rfl⟩ := bijective_deriv.2 τ
  rw [nodeCount_deriv]
  rcases c with i | i | j <;> simp

/-! ### Admissibility -/

/-- **The three-size grammar is productive and its start reaches every rule**, at every `k ≥ 1`. -/
theorem admissible (hk : k ≠ 0) :
    (skeleton K M L k).Productive ∧ (skeleton K M L k).IsPreconditioned 0 := by
  have e1 : (skeleton K M L k).Reach 0 1 := (reach_iff_eq_or_reach _).2
    (Or.inr (Relation.TransGen.single ⟨startProd 0, one_ne_zero⟩))
  have e2 : (skeleton K M L k).Reach 0 2 := (reach_iff_eq_or_reach _).2
    (Or.inr (Relation.TransGen.head ⟨startProd 0, one_ne_zero⟩
      (Relation.TransGen.single ⟨midProd 0, one_ne_zero⟩)))
  have e3 : (skeleton K M L k).Reach 0 3 := (reach_iff_eq_or_reach _).2
    (Or.inr (Relation.TransGen.head ⟨startProd 0, one_ne_zero⟩
      (Relation.TransGen.head ⟨midProd 0, one_ne_zero⟩
        (Relation.TransGen.single ⟨deepProd ⟨0, Nat.pos_of_neZero L⟩, hk⟩))))
  refine ⟨(absorbing_iff_productive _).1 fun R => ?_, fun R => ?_⟩
  · have b : (skeleton K M L k).Derivation 2 := bodyDeriv ⟨0, Nat.pos_of_neZero L⟩
    fin_cases R
    · exact ⟨singleChildDeriv (startProd 0) mult_startProd_zero
        (singleChildDeriv (midProd 0) mult_midProd_zero b)⟩
    · exact ⟨singleChildDeriv (midProd 0) mult_midProd_zero b⟩
    · exact ⟨b⟩
    · exact ⟨wordDeriv⟩
  · fin_cases R
    · exact (reach_iff_eq_or_reach _).2 (Or.inl rfl)
    · exact e1
    · exact e2
    · exact e3

/-- **Every proper law of the three-size grammar is subcritical.** -/
theorem isSubcriticalLaw_of_isProperLaw {P : (skeleton K M L k).ProdFun}
    (hP : (skeleton K M L k).IsProperLaw P) : (skeleton K M L k).IsSubcriticalLaw P := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set d : Fin 4 → ℝ := ![k + 4, k + 3, k + 2, 1] with hd
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hP.1 (d := d)
    (fun R => by
      fin_cases R
      exacts [(by positivity : (0 : ℝ) < k + 4), (by positivity : (0 : ℝ) < k + 3),
        (by positivity : (0 : ℝ) < k + 2), one_pos]) fun R => ?_
  have hprod : ∀ p : (skeleton K M L k).Production R,
      ∑ S, ((skeleton K M L k).mult R p S : ℝ) * d S ≤ d R - 1 := by
    fin_cases R <;> intro p
    · obtain rfl | ⟨i, rfl⟩ := eq_startProd p
      · simp [hd, startProd]; linarith
      · refine (Finset.sum_eq_zero fun S _ => ?_).trans_le (?_ : (0 : ℝ) ≤ k + 4 - 1)
        · change ((skeleton K M L k).mult 0 (startProd i.succ) S : ℝ) * d S = 0
          rw [mult_startProd_succ, Nat.cast_zero, zero_mul]
        · linarith
    · obtain rfl | ⟨i, rfl⟩ := eq_midProd p
      · simp [hd, midProd]; linarith
      · refine (Finset.sum_eq_zero fun S _ => ?_).trans_le (?_ : (0 : ℝ) ≤ k + 3 - 1)
        · change ((skeleton K M L k).mult 1 (midProd i.succ) S : ℝ) * d S = 0
          rw [mult_midProd_succ, Nat.cast_zero, zero_mul]
        · linarith
    · simp [hd]; linarith
    · simp [hd]
  calc ((skeleton K M L k).meanMatrix P).mulVec d R
      = ∑ p, P R p * ∑ S, ((skeleton K M L k).mult R p S : ℝ) * d S := by
        simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ∑ p, P R p * (d R - 1) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hprod p) (hP.1 R p)
    _ = d R - 1 := by rw [← Finset.sum_mul, hP.2, one_mul]
    _ < d R := by linarith

/-! ### Outcomes of three sizes -/

section ThreeSizes

open Occupancy Ramp ClassInvariantLaw

/-- **Outcomes of three sizes**: `K ≥ 1` outcomes of size `1`, `M ≥ 1` of size `2`, `L ≥ 1` of one
size `s ≥ 3`, and no others, read as sums over the outcomes of functions of the size. -/
structure IsThreeSize {T : Type*} [Fintype T] (sz : T → ℕ) (K M L s : ℕ) : Prop where
  /-- The third size is at least `3`. -/
  three_le : 3 ≤ s
  /-- Every size is one of the three. -/
  cases : ∀ τ, sz τ = 1 ∨ sz τ = 2 ∨ sz τ = s
  /-- The sum over the outcomes of a real function of the size is `K` times its value at `1`, `M`
times its value at `2` and `L` times its value at `s`, added up. -/
  sum_eq : ∀ g : ℕ → ℝ, ∑ τ, g (sz τ) = K * g 1 + M * g 2 + L * g s
  /-- An outcome of size `1`. -/
  exists_one : ∃ τ, sz τ = 1
  /-- An outcome of size `2`. -/
  exists_two : ∃ τ, sz τ = 2
  /-- An outcome of the third size. -/
  exists_last : ∃ τ, sz τ = s

/-- The derivations of the three-size grammar have three sizes. Here `K, M ≥ 1`. -/
theorem isThreeSize_nodeCount [Fintype ((skeleton K M L k).Derivation 0)] (hK : 0 < K)
    (hM : 0 < M) : IsThreeSize (nodeCount : (skeleton K M L k).Derivation 0 → ℕ) K M L (k + 3) where
  three_le := by omega
  cases := nodeCount_cases
  sum_eq := sum_nodeCount
  exists_one := ⟨_, nodeCount_deriv (.inl ⟨0, hK⟩)⟩
  exists_two := ⟨_, nodeCount_deriv (.inr (.inl ⟨0, hM⟩))⟩
  exists_last := ⟨_, nodeCount_deriv (.inr (.inr ⟨0, Nat.pos_of_neZero L⟩))⟩

/-- **The expected repeats of an outcome after the three stages** that draw it `3`, `6` and `16`
times with the masses `a`, `b`, `c`: the expected hits less the chance of being drawn. -/
noncomputable def expectedRepeats (a b c : ℝ) : ℝ :=
  3 * a + 6 * b + 16 * c - 1 + (1 - a) ^ 3 * (1 - b) ^ 6 * (1 - c) ^ 16

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] {sz : T → ℕ}
  {n₁ n₂ n₃ s : ℕ}

/-- The masses of a probability law that is a function of the size, on outcomes of three sizes, add
to `1`. -/
lemma IsThreeSize.sum_mass (h : IsThreeSize sz n₁ n₂ n₃ s) (Q : Measure T) [IsProbabilityMeasure Q]
    {v : ℕ → ℝ} (hv : ∀ τ, (Q {τ}).toReal = v (sz τ)) : n₁ * v 1 + n₂ * v 2 + n₃ * v s = 1 := by
  have h1 := (RepeatPenalty.hasSum_toReal_measure_singleton Q).unique (hasSum_fintype _)
  rw [← h.sum_eq, h1]
  exact Finset.sum_congr rfl fun τ _ => (hv τ).symm

/-- **A member of the size family against a base that is a positive function of the size**, on
outcomes of the three sizes `1`, `2` and `s`, is a positive function of the size; truncated at a
level `J ≤ 2`, its factor is the same at the sizes `2` and `s`. -/
lemma IsThreeSize.exists_mass (h : IsThreeSize sz n₁ n₂ n₃ s) (P : Measure T)
    {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (hP : ∀ τ, (P {τ}).toReal = p (sz τ))
    {J : ℕ} {Q : Measure T} (hQ : IsMember P (truncatedSize sz J) Q) :
    ∃ v : ℕ → ℝ, (∀ n, 0 < v n) ∧ (∀ τ, (Q {τ}).toReal = v (sz τ)) ∧
      (J ≤ 2 → v 2 * p s = v s * p 2) := by
  obtain ⟨f, hf, hJ, hZ, rfl⟩ := (isMember_truncatedSize_iff P sz J Q).1 hQ
  have hZ0 : classNormalizer P sz f ≠ 0 := by
    obtain ⟨τ, -⟩ := h.exists_one
    refine fun h0 => ?_
    rw [classNormalizer_eq, ENNReal.tsum_eq_zero] at h0
    have h1 := h0 τ
    rw [mul_eq_zero, ENNReal.coe_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (hf _).ne' h1
    · have := hP τ
      rw [h1, ENNReal.toReal_zero] at this
      exact (hp _).ne this
  have hZ1 : 0 < (classNormalizer P sz f).toReal := ENNReal.toReal_pos hZ0 hZ
  refine ⟨fun n => (classNormalizer P sz f).toReal⁻¹ * (f n * p n), fun n => ?_, fun τ => ?_,
    fun hJ2 => ?_⟩
  · have := NNReal.coe_pos.2 (hf n)
    have := hp n
    positivity
  · rw [factorLaw_singleton, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.coe_toReal, hP]
  · have h2 := hJ 2 hJ2
    have h3 := hJ s (hJ2.trans (by have := h.three_le; omega))
    simp only
    rw [h2, h3]
    ring

/-- **A member with prescribed masses at the three sizes**, of the family truncated at every
`J ≥ 3`: any `a, b, c > 0` with `n₁a + n₂b + n₃c = 1`. Here there are `n₁`, `n₂` and `n₃` outcomes
of the three sizes, and the base is a probability law whose masses are a positive function of the
size. -/
lemma IsThreeSize.exists_isMember (h : IsThreeSize sz n₁ n₂ n₃ s) (P : Measure T)
    [IsProbabilityMeasure P] {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (hP : ∀ τ, (P {τ}).toReal = p (sz τ))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : n₁ * a + n₂ * b + n₃ * c = 1) :
    ∃ Q : Measure T, IsProbabilityMeasure Q ∧
      (∀ J : ℕ, 3 ≤ J → IsMember P (truncatedSize sz J) Q) ∧
      ∀ τ, (Q {τ}).toReal = if sz τ = 1 then a else if sz τ = 2 then b else c := by
  have hs := h.three_le
  have hsz : ∀ τ, (P {τ}).toReal *
      (if sz τ ≤ 1 then a / p 1 else if sz τ ≤ 2 then b / p 2 else c / p s) =
        if sz τ = 1 then a else if sz τ = 2 then b else c := fun τ => by
    have h1 := (hp 1).ne'
    have h2 := (hp 2).ne'
    have h3 := (hp s).ne'
    rw [hP]
    rcases h.cases τ with h' | h' | h' <;> rw [h']
    · simp; field_simp
    · simp; field_simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      field_simp
  obtain ⟨Q, hQp, hQ, hQm⟩ := exists_isMember_truncatedSize_of_hasSum P sz 3
    (f := fun n => if n ≤ 1 then a / p 1 else if n ≤ 2 then b / p 2 else c / p s)
    (fun n => by
      have := hp 1
      have := hp 2
      have := hp s
      split_ifs <;> positivity)
    (fun n hn => by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    (by
      have h1 := hasSum_fintype fun τ => (P {τ}).toReal *
        (if sz τ ≤ 1 then a / p 1 else if sz τ ≤ 2 then b / p 2 else c / p s)
      rwa [Finset.sum_congr rfl fun τ _ => hsz τ,
        h.sum_eq fun n => if n = 1 then a else if n = 2 then b else c, if_pos rfl,
        if_neg (by norm_num), if_pos rfl, if_neg (by omega), if_neg (by omega), hsum] at h1)
  exact ⟨Q, hQp, fun J hJ => IsMember.of_truncatedSize_le hJ hQ, fun τ => (hQm τ).trans (hsz τ)⟩

/-- **The reading of stage `0`** at a probability law that is a function of the size, on outcomes of
three sizes, under the exact measure on the geometric clock from `1`. -/
lemma IsThreeSize.reading_zero (h : IsThreeSize sz n₁ n₂ n₃ s) (law : ℕ → ProbabilityMeasure T)
    (Q : Measure T) [IsProbabilityMeasure Q] {v : ℕ → ℝ} (hv : ∀ τ, (Q {τ}).toReal = v (sz τ)) :
    3 * exactMeasure.reading (StageClock.earlierStages (StageClock.geometricCheckpoints 1) law 0)
        Q 3 = n₁ * expectedRepeats (v 1) 0 0 + n₂ * expectedRepeats (v 2) 0 0 +
          n₃ * expectedRepeats (v s) 0 0 := by
  obtain ⟨hD, hh⟩ := StageClock.earlierStages_geometricCheckpoints_zero law
  have h1 := reading_exactMeasure_eq_sum
    (fun i _ =>
      RepeatPenalty.isProbabilityMeasure_earlierStages_law (StageClock.geometricCheckpoints 1)
        law 0 i)
    Q (m := 3) (by norm_num)
  rw [hD] at h1
  push_cast at h1
  rw [add_zero] at h1
  rw [h1, ← h.sum_eq fun n => expectedRepeats (v n) 0 0]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(hh τ).1, (hh τ).2, hv, expectedRepeats]
  ring

/-- **The reading of stage `1`** at laws that are functions of the size, on outcomes of three sizes,
under the exact measure on the geometric clock from `1`. -/
lemma IsThreeSize.reading_one (h : IsThreeSize sz n₁ n₂ n₃ s) (law : ℕ → ProbabilityMeasure T)
    {u : ℕ → ℝ} (hu : ∀ τ, ((law 0 : Measure T) {τ}).toReal = u (sz τ))
    (Q : Measure T) [IsProbabilityMeasure Q] {v : ℕ → ℝ} (hv : ∀ τ, (Q {τ}).toReal = v (sz τ)) :
    9 * exactMeasure.reading (StageClock.earlierStages (StageClock.geometricCheckpoints 1) law 1)
        Q 6 =
      n₁ * expectedRepeats (u 1) (v 1) 0 + n₂ * expectedRepeats (u 2) (v 2) 0 +
        n₃ * expectedRepeats (u s) (v s) 0 := by
  obtain ⟨hD, hh⟩ := StageClock.earlierStages_geometricCheckpoints_one law
  have h1 := reading_exactMeasure_eq_sum
    (fun i _ =>
      RepeatPenalty.isProbabilityMeasure_earlierStages_law (StageClock.geometricCheckpoints 1)
        law 1 i)
    Q (m := 6) (by norm_num)
  rw [hD] at h1
  push_cast at h1
  rw [show (6 : ℝ) + 3 = 9 by norm_num] at h1
  rw [h1, ← h.sum_eq fun n => expectedRepeats (u n) (v n) 0]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(hh τ).1, (hh τ).2, hv, hu, expectedRepeats]
  ring

/-- **The reading of stage `2`** at laws that are functions of the size, on outcomes of three sizes,
under the exact measure on the geometric clock from `1`. -/
lemma IsThreeSize.reading_two (h : IsThreeSize sz n₁ n₂ n₃ s) (law : ℕ → ProbabilityMeasure T)
    {u w : ℕ → ℝ} (hu : ∀ τ, ((law 0 : Measure T) {τ}).toReal = u (sz τ))
    (hw : ∀ τ, ((law 1 : Measure T) {τ}).toReal = w (sz τ))
    (Q : Measure T) [IsProbabilityMeasure Q] {v : ℕ → ℝ} (hv : ∀ τ, (Q {τ}).toReal = v (sz τ)) :
    25 * exactMeasure.reading (StageClock.earlierStages (StageClock.geometricCheckpoints 1) law 2)
        Q 16 = n₁ * expectedRepeats (u 1) (w 1) (v 1) + n₂ * expectedRepeats (u 2) (w 2) (v 2) +
          n₃ * expectedRepeats (u s) (w s) (v s) := by
  obtain ⟨hD, hh⟩ := StageClock.earlierStages_geometricCheckpoints_two law
  have h1 := reading_exactMeasure_eq_sum
    (fun i _ =>
      RepeatPenalty.isProbabilityMeasure_earlierStages_law (StageClock.geometricCheckpoints 1)
        law 2 i)
    Q (m := 16) (by norm_num)
  rw [hD] at h1
  push_cast at h1
  rw [show (16 : ℝ) + 9 = 25 by norm_num] at h1
  rw [h1, ← h.sum_eq fun n => expectedRepeats (u n) (w n) (v n)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(hh τ).1, (hh τ).2, hv, hu, hw, expectedRepeats]
  ring

/-! ### Bounds of the expected repeats by the pairs -/

/-- **One draw more**: the chance of missing an outcome, against the hits `h` and twice the pairs
`2p`, keeps its two brackets when one more draw of mass `v ∈ [0, 1]` is made. Here `h ≥ 0`, `p ≥ 0`,
`2p ≤ h²`, and the chance of missing is a number `m` with `1 − h + p − h³/6 ≤ m ≤ 1 − h + p`. -/
lemma pair_step {h p m v : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hp' : 2 * p ≤ h ^ 2) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (h1 : m ≤ 1 - h + p) (h2 : 1 - h + p - h ^ 3 / 6 ≤ m) :
    0 ≤ p + h * v ∧ 2 * (p + h * v) ≤ (h + v) ^ 2 ∧ m * (1 - v) ≤ 1 - (h + v) + (p + h * v) ∧
      1 - (h + v) + (p + h * v) - (h + v) ^ 3 / 6 ≤ m * (1 - v) := by
  have e1 := mul_nonneg hh hv
  have e2 := mul_nonneg hp hv
  have e3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hv1)
  have e4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hv1)
  have e5 := mul_le_mul_of_nonneg_right hp' hv
  have e6 : 0 ≤ h ^ 3 * v := by positivity
  have e7 : 0 ≤ h * v ^ 2 := by positivity
  have e8 : 0 ≤ v ^ 3 := by positivity
  refine ⟨by positivity, by nlinarith [sq_nonneg v], by nlinarith, by nlinarith⟩

/-- **`n` draws more** of mass `v ∈ [0, 1]` keep the two brackets on the chance `m` of missing an
outcome. Here `h ≥ 0`, `p ≥ 0`, `2p ≤ h²` and `1 − h + p − h³/6 ≤ m ≤ 1 − h + p`, with `h` the hits
and `p` the pairs. -/
lemma pair_steps {h p m v : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hp' : 2 * p ≤ h ^ 2) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (h1 : m ≤ 1 - h + p) (h2 : 1 - h + p - h ^ 3 / 6 ≤ m) (n : ℕ) :
    0 ≤ p + n * h * v + n * (n - 1) / 2 * v ^ 2 ∧
      2 * (p + n * h * v + n * (n - 1) / 2 * v ^ 2) ≤ (h + n * v) ^ 2 ∧
      m * (1 - v) ^ n ≤ 1 - (h + n * v) + (p + n * h * v + n * (n - 1) / 2 * v ^ 2) ∧
      1 - (h + n * v) + (p + n * h * v + n * (n - 1) / 2 * v ^ 2) - (h + n * v) ^ 3 / 6 ≤
        m * (1 - v) ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, pow_zero, mul_one]
    exact ⟨hp, hp', h1, h2⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hhn : 0 ≤ h + n * v := by positivity
    have := pair_step hhn i1 i2 hv hv1 i3 i4
    have e1 : h + ((n + 1 : ℕ) : ℝ) * v = h + n * v + v := by push_cast; ring
    have e2 : p + ((n + 1 : ℕ) : ℝ) * h * v +
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * v ^ 2 =
          p + n * h * v + n * (n - 1) / 2 * v ^ 2 + (h + n * v) * v := by push_cast; ring
    rw [e1, e2, pow_succ (1 - v), ← mul_assoc]
    exact this

/-- **The expected repeats of an outcome by its pairs of draws**, up to a sixth of the cube of the
hits, at masses in `[0, 1]`. -/
theorem expectedRepeats_mem {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c)
    (hc1 : c ≤ 1) :
    3 * a ^ 2 + 18 * a * b + 15 * b ^ 2 + 48 * a * c + 96 * b * c + 120 * c ^ 2 -
        (3 * a + 6 * b + 16 * c) ^ 3 / 6 ≤ expectedRepeats a b c ∧
      expectedRepeats a b c ≤
        3 * a ^ 2 + 18 * a * b + 15 * b ^ 2 + 48 * a * c + 96 * b * c + 120 * c ^ 2 := by
  obtain ⟨a1, a2, a3, a4⟩ := pair_steps (h := 0) (p := 0) (m := 1) le_rfl le_rfl (by norm_num) ha
    ha1 (by norm_num) (by norm_num) 3
  obtain ⟨b1, b2, b3, b4⟩ := pair_steps (by positivity) a1 a2 hb hb1 a3 a4 6
  obtain ⟨-, -, c3, c4⟩ := pair_steps (by positivity) b1 b2 hc hc1 b3 b4 16
  rw [expectedRepeats]
  rw [one_mul] at c3 c4
  generalize (1 - a) ^ 3 * (1 - b) ^ 6 * (1 - c) ^ 16 = X at c3 c4 ⊢
  push_cast at c3 c4
  exact ⟨by linear_combination c4, by linear_combination c3⟩

/-- **The expected repeats from below**: at masses at most `1`, at least the hits less `1`. -/
theorem hits_sub_one_le_expectedRepeats {a b c : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    3 * a + 6 * b + 16 * c - 1 ≤ expectedRepeats a b c := by
  have h1 := pow_nonneg (sub_nonneg.2 ha1) 3
  have h2 := pow_nonneg (sub_nonneg.2 hb1) 6
  have h3 := pow_nonneg (sub_nonneg.2 hc1) 16
  rw [expectedRepeats]
  have := mul_nonneg (mul_nonneg h1 h2) h3
  linarith

/-- The expected repeats are nonnegative at masses in `[0, 1]`. -/
theorem expectedRepeats_nonneg {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ expectedRepeats a b c := by
  have key : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ n : ℕ,
      (1 - x) ^ n ≤ 1 ∧ 1 - n * x ≤ (1 - x) ^ n := fun {x} h0 h1 n => by
    refine ⟨pow_le_one₀ (by linarith) (by linarith), ?_⟩
    have := one_add_mul_le_pow (a := -x) (by linarith) n
    rw [← sub_eq_add_neg] at this
    linarith
  obtain ⟨h1, h1'⟩ := key ha ha1 3
  obtain ⟨h2, h2'⟩ := key hb hb1 6
  obtain ⟨h3, h3'⟩ := key hc hc1 16
  have h4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have h5 : (1 - a) ^ 3 * (1 - b) ^ 6 ≤ 1 :=
    mul_le_one₀ h1 (pow_nonneg (by linarith) 6) h2
  have h6 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h3)
  rw [expectedRepeats]
  push_cast at h1' h2' h3'
  linarith

end ThreeSizes

end PricedGrammars.ThreeSizesSweepWitness
