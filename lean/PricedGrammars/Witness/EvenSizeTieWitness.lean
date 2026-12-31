/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.PerNodeRateFloor
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# A witness: a rigid component on the even sizes closes the order-one gap

On `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨T⟩ | e`, `T → t`, `B → ⟨B⟩ | ⟨B⟩ | f` the component `{A}` is rigid and
one turn of it takes two nodes, the `A`-node and the `T`-node. So its per-node rate is half the
logarithm of its stay output, and the derivations from `S` through `A` all have even size. At the
unit base the stay output of `A` is `(5 − √17)/4 = 0.219…` and the two stays of `B` carry
`1 − 1/√3 = 0.422…` (the solved charge of `B` is `√3`, `EvenSizeTieWitness.chargedLfp_unit`); the
rate `ln(0.219…)/2` is above `ln(0.422…)`, so `{A}` turns at the top rate and the order-one gap is
zero, although the odd sizes hold derivations through `B` only.

## Main definitions

* `EvenSizeTieWitness.skeleton` — the four-rule skeleton above.
* `EvenSizeTieWitness.turn` — one turn of `A` as a completed return, of size two.

## Main results

* `EvenSizeTieWitness.even_nodeCount` — a derivation from `S` whose root production is `⟨A⟩` has
  even size.
* `EvenSizeTieWitness.orderOneGap_eq_zero` — at every proper, strictly positive, subcritical law
  whose stays `q₁, q₂` at `B` and `a` at `A` have `(q₁ + q₂)² ≤ a`: the pressure at order one is
  `ln(a)/2`, the per-node rate of the turn, and the order-one gap is `0`.
* `EvenSizeTieWitness.unit_witness` — the unit base is such a law.

## Modeling decisions

* The rules are `Fin 4` with `S = 0`, `A = 1`, `B = 2`, `T = 3`; the productions are numbered in the
  order written; terminals are not modelled.
* The per-node rate of a completed return is `Skeleton.CompletedReturn.perNodeRate`, the logarithm
  of its own factor over its size; the hanging `T`-node counts in the size.

## Scope

One concrete skeleton, a labelled witness. What a sweep costs on this grammar is stated in
`ZeroGapCostWitness`.

## Tags

order-one gap, rigid component, per-node rate, unit base, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace EvenSizeTieWitness

open Skeleton Condensation DerivationLaw BlockLift

/-- **The even-size tie grammar** `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨T⟩ | e`, `B → ⟨B⟩ | ⟨B⟩ | f`, `T → t`:
rules `0`, `1`, `2`, `3` are `S`, `A`, `B`, `T`. -/
abbrev skeleton : Skeleton (Fin 4) where
  Production R := Fin (![2, 2, 3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val = 0 ∧ (S = 1 ∨ S = 3)) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production `S → ⟨A⟩` of the witness skeleton. -/
def toA : skeleton.Production 0 := ⟨0, by decide⟩

/-- The production `S → ⟨B⟩` of the witness skeleton. -/
def toB : skeleton.Production 0 := ⟨1, by decide⟩

/-- The stay `A → ⟨A⟩⟨T⟩` of the witness skeleton. -/
def stayA : skeleton.Production 1 := ⟨0, by decide⟩

/-- The exit `A → e` of the witness skeleton. -/
def exitA : skeleton.Production 1 := ⟨1, by decide⟩

/-- The first stay `B → ⟨B⟩` of the witness skeleton. -/
def stayB : skeleton.Production 2 := ⟨0, by decide⟩

/-- The second stay `B → ⟨B⟩` of the witness skeleton. -/
def stayB' : skeleton.Production 2 := ⟨1, by decide⟩

/-- The exit `B → f` of the witness skeleton. -/
def exitB : skeleton.Production 2 := ⟨2, by decide⟩

/-- The production `T → t` of the witness skeleton. -/
def leaf : skeleton.Production 3 := ⟨0, by decide⟩

/-! ### The multiplicities -/

theorem mult_toA (S : Fin 4) : skeleton.mult 0 toA S = if S = 1 then 1 else 0 := by
  revert S; decide

theorem mult_toB (S : Fin 4) : skeleton.mult 0 toB S = if S = 2 then 1 else 0 := by
  revert S; decide

theorem mult_stayA (S : Fin 4) : skeleton.mult 1 stayA S = if S = 1 ∨ S = 3 then 1 else 0 := by
  revert S; decide

theorem mult_stayA_eq_zero {S : Fin 4} (h : S ≠ 1) (h' : S ≠ 3) : skeleton.mult 1 stayA S = 0 := by
  rw [mult_stayA, if_neg (by tauto)]

theorem mult_exitA (S : Fin 4) : skeleton.mult 1 exitA S = 0 := by
  revert S; decide

theorem mult_stayB (S : Fin 4) : skeleton.mult 2 stayB S = if S = 2 then 1 else 0 := by
  revert S; decide

theorem mult_stayB' (S : Fin 4) : skeleton.mult 2 stayB' S = if S = 2 then 1 else 0 := by
  revert S; decide

theorem mult_exitB (S : Fin 4) : skeleton.mult 2 exitB S = 0 := by
  revert S; decide

theorem mult_leaf (S : Fin 4) : skeleton.mult 3 leaf S = 0 := by
  revert S; decide

/-! ### The derivations through `A` -/

/-- The derivation of `T` in the witness skeleton. -/
def leafT : skeleton.Derivation 3 :=
  .node leaf fun S i => (Fin.cast (mult_leaf S) i).elim0

/-- The derivation `A → ⟨A⟩⟨T⟩` with `σ` at `A` and the one derivation at `T`, in the witness
skeleton. -/
def consA (σ : skeleton.Derivation 1) : skeleton.Derivation 1 :=
  .node stayA fun S i =>
    if h : S = 1 then h ▸ σ
    else if h' : S = 3 then h' ▸ leafT else (Fin.cast (mult_stayA_eq_zero h h') i).elim0

/-- The derivation of `A` applying its stay `k` times, in the witness skeleton. -/
def chainA : ℕ → skeleton.Derivation 1
  | 0 => .node exitA fun S i => (Fin.cast (mult_exitA S) i).elim0
  | k + 1 => consA (chainA k)

/-- Every derivation of `T` in the witness skeleton is the one derivation. -/
theorem eq_leafT (τ : skeleton.Derivation 3) : τ = leafT := by
  cases τ with
  | node p ch =>
    obtain rfl : p = leaf := Fin.ext (by have h : p.val < 1 := p.isLt; change p.val = 0; omega)
    unfold leafT
    congr 1
    funext S i
    exact (Fin.cast (mult_leaf S) i).elim0

/-- A type with one element: every element is the first. -/
theorem fin_eq_zero {n : ℕ} (hn : n = 1) (i : Fin n) : i = ⟨0, by omega⟩ :=
  Fin.ext (by have := i.isLt; omega)

/-- **Every derivation of `A` in the witness skeleton applies its stay some number of times.** -/
theorem exists_eq_chainA (τ : skeleton.Derivation 1) : ∃ k, τ = chainA k := by
  suffices h : ∀ {R : Fin 4} (τ : skeleton.Derivation R) (hR : R = 1), ∃ k, hR ▸ τ = chainA k from
    h τ rfl
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR
    subst hR
    have hlt : p.val < 2 := p.isLt
    rcases (by omega : p.val = 0 ∨ p.val = 1) with hp | hp
    · obtain rfl : p = stayA := Fin.ext hp
      obtain ⟨k, hk⟩ := ih 1 ⟨0, by rw [mult_stayA]; decide⟩ rfl
      refine ⟨k + 1, ?_⟩
      change Derivation.node stayA ch = consA (chainA k)
      unfold consA
      congr 1
      funext S i
      by_cases h1 : S = 1
      · subst h1
        rw [dif_pos rfl]
        exact (congrArg (ch 1) (fin_eq_zero (mult_stayA 1) i)).trans hk
      · by_cases h3 : S = 3
        · subst h3
          rw [dif_neg h1, dif_pos rfl]
          exact eq_leafT _
        · exact (Fin.cast (mult_stayA_eq_zero h1 h3) i).elim0
    · obtain rfl : p = exitA := Fin.ext hp
      refine ⟨0, ?_⟩
      change Derivation.node exitA ch = _
      unfold chainA
      congr 1
      funext S i
      exact (Fin.cast (mult_exitA S) i).elim0

/-- The likelihood of one more turn in the witness skeleton. -/
theorem prob_consA (Q : skeleton.ProdFun) (σ : skeleton.Derivation 1) :
    (consA σ).prob Q = Q 1 stayA * Q 3 leaf * σ.prob Q := by
  have hT : leafT.prob Q = Q 3 leaf := by
    rw [leafT, Derivation.prob_node, Finset.prod_eq_one fun o _ =>
      (Fin.cast (mult_leaf o.1) o.2).elim0, mul_one]
  have e : ∀ S : Fin 4, ∏ i : Fin (skeleton.mult 1 stayA S), Derivation.prob Q
      (if h : S = 1 then h ▸ σ else if h' : S = 3 then h' ▸ leafT
        else (Fin.cast (mult_stayA_eq_zero h h') i).elim0) =
      if S = 1 then σ.prob Q else if S = 3 then Q 3 leaf else 1 := by
    intro S
    by_cases h1 : S = 1
    · subst h1
      simp only [dif_pos, if_true]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_one _
    · by_cases h3 : S = 3
      · subst h3
        simp only [dif_neg h1, dif_pos, if_neg h1, if_true]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hT]
        exact pow_one _
      · rw [if_neg h1, if_neg h3]
        exact Finset.prod_eq_one fun i _ => (Fin.cast (mult_stayA_eq_zero h1 h3) i).elim0
  rw [consA, Derivation.prob_node, Fintype.prod_sigma]
  change _ * ∏ S : Fin 4, _ = _
  rw [Finset.prod_congr rfl fun S _ => e S, Fin.prod_univ_four]
  simp
  ring

/-- One more turn in the witness skeleton adds two nodes. -/
theorem nodeCount_consA (σ : skeleton.Derivation 1) :
    nodeCount (consA σ) = nodeCount σ + 2 := by
  have hT : nodeCount leafT = 1 := by
    rw [leafT, nodeCount_node, Finset.sum_eq_zero fun o _ =>
      (Fin.cast (mult_leaf o.1) o.2).elim0, add_zero]
  have e : ∀ S : Fin 4, ∑ i : Fin (skeleton.mult 1 stayA S), nodeCount
      (if h : S = 1 then h ▸ σ else if h' : S = 3 then h' ▸ leafT
        else (Fin.cast (mult_stayA_eq_zero h h') i).elim0) =
      if S = 1 then nodeCount σ else if S = 3 then 1 else 0 := by
    intro S
    by_cases h1 : S = 1
    · subst h1
      simp only [dif_pos, if_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact one_smul _ _
    · by_cases h3 : S = 3
      · subst h3
        simp only [dif_neg h1, dif_pos, if_neg h1, if_true]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hT]
        exact one_smul _ _
      · rw [if_neg h1, if_neg h3]
        exact Finset.sum_eq_zero fun i _ => (Fin.cast (mult_stayA_eq_zero h1 h3) i).elim0
  rw [consA, nodeCount_node, Fintype.sum_sigma]
  change _ + ∑ S : Fin 4, _ = _
  rw [Finset.sum_congr rfl fun S _ => e S, Fin.sum_univ_four]
  simp
  ring

/-- The size of the derivation of `A` with `k` stays in the witness skeleton is `2k + 1`. -/
theorem nodeCount_chainA : ∀ k, nodeCount (chainA k) = 2 * k + 1
  | 0 => by
    rw [chainA, nodeCount_node, Finset.sum_eq_zero fun o _ =>
      (Fin.cast (mult_exitA o.1) o.2).elim0]
    rfl
  | k + 1 => by
    rw [chainA, nodeCount_consA, nodeCount_chainA k]
    ring

/-- The likelihood of the derivation of `A` with `k` stays in the witness skeleton. -/
theorem prob_chainA (Q : skeleton.ProdFun) :
    ∀ k, (chainA k).prob Q = (Q 1 stayA * Q 3 leaf) ^ k * Q 1 exitA
  | 0 => by
    rw [chainA, Derivation.prob_node, Finset.prod_eq_one fun o _ =>
      (Fin.cast (mult_exitA o.1) o.2).elim0]
    ring
  | k + 1 => by
    rw [chainA, prob_consA, prob_chainA Q k]
    ring

/-- **The derivations from `S` through `A` in the witness skeleton have even size.** -/
theorem even_nodeCount (ch : ∀ S, Fin (skeleton.mult 0 toA S) → skeleton.Derivation S) :
    Even (nodeCount (Derivation.node toA ch)) := by
  obtain ⟨k, hk⟩ := exists_eq_chainA (ch 1 ⟨0, by rw [mult_toA]; decide⟩)
  refine ⟨k + 1, ?_⟩
  rw [node_eq_singleChildDeriv (S := 1) toA (fun U hU => by rw [mult_toA, if_neg hU])
    (by rw [mult_toA, if_pos rfl]) ch,
    nodeCount_singleChildDeriv _ _ (by rw [mult_toA, if_pos rfl]), hk, nodeCount_chainA]
  ring

/-! ### One turn of `A` -/

/-- One turn of `A` in the witness skeleton: the stay with its continuation left as a hole and `T`
derived. -/
def turnFragment : Fragment skeleton 1 :=
  .node stayA fun S i => match S, i with
    | 0, i => (Fin.cast (mult_stayA_eq_zero (by decide) (by decide)) i).elim0
    | 1, _ => .hole 1
    | 2, i => (Fin.cast (mult_stayA_eq_zero (by decide) (by decide)) i).elim0
    | 3, _ => .node leaf fun S i => (Fin.cast (mult_leaf S) i).elim0

/-- The occurrence of `A` in its stay in the witness skeleton. -/
def childA : Fin (skeleton.mult 1 stayA 1) := ⟨0, by rw [mult_stayA]; decide⟩

/-- **One turn of `A` in the witness skeleton as a completed return.** -/
def turn : skeleton.CompletedReturn {1} 1 where
  toFragment := turnFragment
  targetHole := ⟨1, childA,
    (⟨PUnit.unit, rfl⟩ : (Fragment.hole 1 : Fragment skeleton 1).Hole 1)⟩
  unique_hole := by
    rintro S ⟨T, i, s⟩ hne
    revert i s
    match T with
    | 0 => exact fun i _ _ => (Fin.cast (mult_stayA_eq_zero (by decide) (by decide)) i).elim0
    | 1 =>
      rintro i ⟨u, rfl⟩ hne
      obtain rfl := fin_eq_zero (mult_stayA 1) i
      cases u
      exact hne rfl
    | 2 => exact fun i _ _ => (Fin.cast (mult_stayA_eq_zero (by decide) (by decide)) i).elim0
    | 3 => exact fun _ s _ => (Fin.cast (mult_leaf s.1) s.2.1).elim0
  path_mem := by
    intro T hT
    change T ∈ [(1 : Fin 4), 1] at hT
    simpa using hT

/-- A turn of `A` in the witness skeleton has two nodes. -/
theorem size_turn : turn.size = 2 := by
  change turnFragment.order = 2
  rw [turnFragment, Fragment.order_node, Fin.sum_univ_four]
  rfl

/-- The per-node rate of a turn of `A` in the witness skeleton is half the logarithm of the product
of its two rows. -/
theorem perNodeRate_turn (Q : skeleton.ProdFun) :
    turn.perNodeRate Q = Real.log (Q 1 stayA * Q 3 leaf) / 2 := by
  have h : Fragment.nodeProd Q turnFragment = Q 1 stayA * Q 3 leaf := by
    have h3 : ∀ i : Fin (skeleton.mult 1 stayA 3), Fragment.nodeProd Q
        (Fragment.node (G := skeleton) leaf fun S i => (Fin.cast (mult_leaf S) i).elim0) =
        Q 3 leaf := fun _ => by
      rw [Fragment.nodeProd_node, Finset.prod_eq_one fun S _ => Finset.prod_eq_one fun i _ =>
        (Fin.cast (mult_leaf S) i).elim0, mul_one]
    have e : ∀ S : Fin 4, ∏ i : Fin (skeleton.mult 1 stayA S), Fragment.nodeProd Q
        ((match S, i with
          | 0, i => (Fin.cast (mult_stayA_eq_zero (by decide) (by decide)) i).elim0
          | 1, _ => .hole 1
          | 2, i => (Fin.cast (mult_stayA_eq_zero (by decide) (by decide)) i).elim0
          | 3, _ => .node leaf fun S i => (Fin.cast (mult_leaf S) i).elim0 :
            Fragment skeleton S)) = if S = 3 then Q 3 leaf else 1 := by
      intro S
      match S with
      | 0 => exact Finset.prod_eq_one fun i _ => i.elim0
      | 1 => exact Finset.prod_eq_one fun _ _ => rfl
      | 2 => exact Finset.prod_eq_one fun i _ => i.elim0
      | 3 =>
        refine (Finset.prod_congr rfl fun i _ => h3 i).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_one _
    rw [turnFragment, Fragment.nodeProd_node]
    refine congrArg _ ((Finset.prod_congr rfl fun S _ => e S).trans ?_)
    rw [Fin.prod_univ_four]
    simp
  rw [CompletedReturn.perNodeRate, size_turn]
  change Real.log (Fragment.nodeProd Q turnFragment) / _ = _
  rw [h]
  norm_num

/-! ### The components -/

/-- Every rule of the witness skeleton derives a finite tree. -/
theorem skeleton_productive : skeleton.Productive := by
  have h3 : skeleton.IsProductive 3 := .step leaf fun S h => absurd (mult_leaf S) h
  have h1 : skeleton.IsProductive 1 := .step exitA fun S h => absurd (mult_exitA S) h
  have h2 : skeleton.IsProductive 2 := .step exitB fun S h => absurd (mult_exitB S) h
  have h0 : skeleton.IsProductive 0 := .step toA fun S h => by
    rw [mult_toA] at h
    obtain rfl : S = 1 := by_contra fun hS => h (if_neg hS)
    exact h1
  intro R
  fin_cases R
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- In the witness skeleton a rule reached from `A` is `A` or `T`, and one reached from `T` does not
exist. -/
theorem reach_one {R S : Fin 4} (h : ReachByStep skeleton R S) :
    R ≠ 3 ∧ (R = 1 → S = 1 ∨ S = 3) := by
  have href : ∀ {A B : Fin 4}, Refs skeleton A B → A ≠ 3 ∧ (A = 1 → B = 1 ∨ B = 3) := by
    rintro A B ⟨p, hp⟩
    revert p
    revert A B
    decide
  induction h with
  | single h => exact href h
  | tail _ h ih =>
    refine ⟨ih.1, fun hR => ?_⟩
    rcases ih.2 hR with rfl | rfl
    · exact (href h).2 rfl
    · exact absurd rfl (href h).1

/-- `A` is a cyclic component of its own in the witness skeleton. -/
theorem singleton_mem_cycComponents : ({1} : Finset (Fin 4)) ∈ cycComponents skeleton := by
  have hcomp : component skeleton 1 = {1} := by
    ext S
    rw [mem_component_iff, Finset.mem_singleton]
    refine ⟨fun h => h.elim id fun ⟨h1, h2⟩ => ?_, Or.inl⟩
    rcases (reach_one h1).2 rfl with h | rfl
    · exact h
    · exact absurd rfl (reach_one h2).1
  exact (Condensation.mem_cycComponents skeleton _).2
    ⟨1, fun h => h.2 ⟨stayA, by rw [mult_stayA]; decide⟩, hcomp⟩

/-- `A` is reached from the start in the witness skeleton. -/
theorem mem_downClosure : (1 : Fin 4) ∈ downClosure skeleton 0 :=
  (Condensation.mem_downClosure skeleton 0 1).2
    (Or.inr (.single ⟨toA, by rw [mult_toA]; decide⟩))

/-- A cyclic component of the witness skeleton is reachable from the start. -/
theorem not_isAcyclicBelow : ¬ IsAcyclicBelow skeleton 0 := fun h =>
  (h 1 mem_downClosure).2 ⟨stayA, by rw [mult_stayA]; decide⟩

/-! ### The strata at order one -/

section Rows

variable {P : skeleton.ProdFun} {r : ℝ}

/-- The strata of `A` at order one are at most geometric, one derivation at each odd size. Here `P`
is a row function on the witness skeleton with `P 1 exitA ≤ 1` and `P 1 stayA · P 3 leaf = r²`, and
the bound on the stratum of size `n + 1` is `r^n`. -/
theorem strataSum_one_le (hexit : P 1 exitA ≤ 1) (hstay : P 1 stayA * P 3 leaf = r ^ 2) (n : ℕ) :
    skeleton.strataSum P 1 (n + 1) 1 ≤ ENNReal.ofReal (r ^ n) := by
  rw [strataSum_eq]
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · rw [tsum_eq_single (chainA j) fun τ hτ => ?_]
    · split_ifs
      · rw [ENNReal.rpow_one, prob_chainA, hstay, hj, pow_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (pow_nonneg (sq_nonneg r) j) hexit)
      · exact zero_le
    · obtain ⟨k, rfl⟩ := exists_eq_chainA τ
      refine if_neg fun h => hτ ?_
      rw [nodeCount_chainA] at h
      exact congrArg chainA (by omega)
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun τ => ?_)) zero_le
    obtain ⟨k, rfl⟩ := exists_eq_chainA τ
    refine if_neg fun h => ?_
    rw [nodeCount_chainA] at h
    omega

/-- The strata of `B` at order one are at most geometric. Here, on the witness skeleton, `P` is
proper, strictly positive and subcritical, `P 2 exitB ≤ 1`, and `0 ≤ r` bounds the sum of the two
stay rows of `B`; the stratum of size `n + 1` is then at most `r^n`. -/
theorem strataSum_two_le (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) (hexit : P 2 exitB ≤ 1) (hr : 0 ≤ r)
    (hstay : P 2 stayB + P 2 stayB' ≤ r) (n : ℕ) :
    skeleton.strataSum P 2 (n + 1) 1 ≤ ENNReal.ofReal (r ^ n) := by
  have hcover : ∀ p : skeleton.Production 2, p ∈ ({stayB, stayB'} : Finset _) ∨
      p ∈ ({exitB} : Finset _) := fun p => by
    have h : p.val < 3 := p.isLt
    rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h0 | h0 | h0
    · exact Or.inl (Finset.mem_insert.2 (Or.inl (Fin.ext h0)))
    · exact Or.inl (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h0))))
    · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))
  rw [SelfLoopCensus.strataSum_eq P
        (Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows_of_laws hPp hPpos hPsub)).1 1
    ({stayB, stayB'} : Finset _) ({exitB} : Finset _) (fun p hp => ?_)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact mult_exitB) hcover n,
    Finset.sum_pair (by decide), Finset.sum_singleton, ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.rpow_one, ← ENNReal.ofReal_add (hPpos _ _).le (hPpos _ _).le,
    ENNReal.ofReal_pow hr]
  · refine le_trans (mul_le_of_le_one_right zero_le ?_)
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hstay) n)
    exact ENNReal.ofReal_le_one.2 hexit
  · rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact mult_stayB
    · rw [Finset.mem_singleton.1 h]; exact mult_stayB'

/-- **The pressure and the gap when the turn of `A` is the fastest.** At every proper, strictly
positive, subcritical law on the witness skeleton with stay output `a` at `A` and stay outputs
`q₁, q₂` at `B` with `(q₁ + q₂)² ≤ a`: the per-node rate of the turn of `A` is `ln(a)/2`, it is the
pressure at order one from `S`, and the order-one gap from `S` is `0`. -/
theorem orderOneGap_eq_zero (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (h : (P 2 stayB + P 2 stayB') ^ 2 ≤ P 1 stayA) :
    turn.perNodeRate P = Real.log (P 1 stayA) / 2 ∧
      skeleton.pressure P 0 1 = ((Real.log (P 1 stayA) / 2 : ℝ) : EReal) ∧
      skeleton.orderOneGap P 0 = 0 := by
  have hle : ∀ R (p : skeleton.Production R), P R p ≤ 1 := fun R p => by
    rw [← hPp.2 R]
    exact Finset.single_le_sum (fun q _ => hPp.1 R q) (Finset.mem_univ p)
  have hleaf : P 3 leaf = 1 := by
    have h1 := hPp.2 3
    rwa [Finset.sum_eq_single leaf (fun q _ hq => absurd (Fin.ext (by
      have : q.val < 1 := q.isLt
      change q.val = 0
      omega)) hq) fun h => absurd (Finset.mem_univ _) h] at h1
  have ha := hPpos 1 stayA
  set r := √(P 1 stayA) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 ha
  have hr2 : r ^ 2 = P 1 stayA := Real.sq_sqrt ha.le
  have hlog : Real.log r = Real.log (P 1 stayA) / 2 := by rw [hrdef, Real.log_sqrt ha.le]
  have hrate : turn.perNodeRate P = Real.log (P 1 stayA) / 2 := by
    rw [perNodeRate_turn, hleaf, mul_one]
  have hB : P 2 stayB + P 2 stayB' ≤ r := Real.le_sqrt_of_sq_le h
  have hS : ∀ n, skeleton.strataSum P 0 n 1 ≤
      (ENNReal.ofReal r ^ 2)⁻¹ * ENNReal.ofReal r ^ n := by
    have hc0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
    have hsplit : ∀ m, skeleton.strataSum P 0 (m + 1) 1 =
        ENNReal.ofReal (P 0 toA) * skeleton.strataSum P 1 m 1 +
          ENNReal.ofReal (P 0 toB) * skeleton.strataSum P 2 m 1 := fun m => by
      have h2 : ∀ f : skeleton.Production 0 → ℝ≥0∞, ∑ p, f p = f toA + f toB :=
        fun f => Fin.sum_univ_two f
      rw [SelfLoopCensus.strataSum_root_split P hPp.1 1 (by omega : 1 ≤ m + 1), h2,
        SelfLoopCensus.tsum_offspring_single mult_toA P 1 (m + 1 - 1),
        SelfLoopCensus.tsum_offspring_single mult_toB P 1 (m + 1 - 1), ENNReal.rpow_one,
        ENNReal.rpow_one, Nat.add_sub_cancel]
    rintro (_ | _ | m)
    · rw [skeleton.strataSum_zero P 1]
      exact zero_le
    · rw [hsplit, skeleton.strataSum_zero P 1, skeleton.strataSum_zero P 1, mul_zero, mul_zero,
        add_zero]
      exact zero_le
    · rw [hsplit, show m + 1 + 1 = 2 + m by ring, pow_add, ← mul_assoc, ENNReal.inv_mul_cancel
        (pow_ne_zero _ hc0) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul,
        ← ENNReal.ofReal_pow hr0.le]
      have h1 := strataSum_one_le (hle 1 exitA) (by rw [hleaf, mul_one, hr2]) m
      have h2 := strataSum_two_le hPp hPpos hPsub (hle 2 exitB) hr0.le hB m
      refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add (hPp.1 _ _) (hPp.1 _ _)]
      have h3 : P 0 toA + P 0 toB = 1 := by
        rw [← hPp.2 0]
        exact (Fin.sum_univ_two fun p => P 0 p).symm
      rw [h3, ENNReal.ofReal_one, one_mul]
  have hupper : skeleton.pressure P 0 1 ≤ ((Real.log (P 1 stayA) / 2 : ℝ) : EReal) := by
    have hc0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
    have hK0 : (ENNReal.ofReal r ^ 2)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hKt : (ENNReal.ofReal r ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ hc0)
    rw [pressure_eq]
    refine (ExpGrowth.expGrowthSup_monotone hS).trans ?_
    rw [ExpGrowth.expGrowthSup_mul_pow hc0 ENNReal.ofReal_ne_top,
      ExpGrowth.expGrowthSup_const hK0 hKt, add_zero, ENNReal.log_ofReal_of_pos hr0, hlog]
  have hsize : 0 < turn.size := by rw [size_turn]; norm_num
  have hreach : ∃ R' ∈ ({1} : Finset (Fin 4)), R' ∈ downClosure skeleton 0 :=
    ⟨1, Finset.mem_singleton_self _, mem_downClosure⟩
  have hlower := perNodeRate_le_pressure_of_reach skeleton_productive hPpos
    singleton_mem_cycComponents hreach (Finset.mem_singleton_self 1) turn hsize
  rw [hrate] at hlower
  have hpress := le_antisymm hupper hlower
  exact ⟨hrate, hpress, orderOneGap_eq_zero_of_perNodeRate_eq skeleton_productive hPp hPpos hPsub
    not_isAcyclicBelow singleton_mem_cycComponents hreach (Finset.mem_singleton_self 1) turn hsize
    (by rw [hrate, hpress])⟩

end Rows

/-! ### The unit base -/

/-- The solved charges of the witness skeleton at the unit base: `(√17 − 1)/2` at `A`, `√3` at `B`,
`1` at `T`, their harmonic combination at `S`. -/
def unitSolvedCharge : Fin 4 → ℝ :=
  ![2 / (1 / (1 + (√17 - 1) / 2) + 1 / (1 + √3)), (√17 - 1) / 2, √3, 1]

/-- **The solved charges of the witness skeleton at the unit charge and equal shares** are
`unitSolvedCharge`. -/
theorem chargedLfp_unit :
    skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares = unitSolvedCharge := by
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h17p : 4 < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3p : 0 < √3 := Real.sqrt_pos.2 three_pos
  have hone : ∀ {R : Fin 4} {p : skeleton.Production R} {T : Fin 4} (x : Fin 4 → ℝ),
      (∀ S, skeleton.mult R p S = if S = T then 1 else 0) →
        skeleton.prodCharge skeleton.unitCharge x p = 1 + x T := fun x h => by
    rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [h S]]
    simp [Skeleton.unitCharge]
  have hnone : ∀ {R : Fin 4} {p : skeleton.Production R} (x : Fin 4 → ℝ),
      (∀ S, skeleton.mult R p S = 0) →
        skeleton.prodCharge skeleton.unitCharge x p = 1 := fun x h => by
    rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [h S]]
    simp [Skeleton.unitCharge]
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (fun _ _ => one_pos) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change 0 ≤ 2 / (1 / (1 + (√17 - 1) / 2) + 1 / (1 + √3))
      have : 0 < 1 + (√17 - 1) / 2 := by linarith
      positivity
    · change 0 ≤ (√17 - 1) / 2
      linarith
    · exact h3p.le
    · exact zero_le_one
  · fin_cases R
    · change skeleton.chargedPhiAtShares skeleton.unitCharge skeleton.equalShares
        unitSolvedCharge 0 = unitSolvedCharge 0
      have hs : ∀ f : skeleton.Production 0 → ℝ, ∑ p, f p = f toA + f toB :=
        fun f => Fin.sum_univ_two f
      have hn : skeleton.n 0 = 2 := rfl
      rw [chargedPhiAtShares, hn, hs, hone _ mult_toA, hone _ mult_toB]
      change ((2 : ℕ) : ℝ) / (1 * (1 + (√17 - 1) / 2)⁻¹ + 1 * (1 + √3)⁻¹) =
        2 / (1 / (1 + (√17 - 1) / 2) + 1 / (1 + √3))
      simp
    · change skeleton.chargedPhiAtShares skeleton.unitCharge skeleton.equalShares
        unitSolvedCharge 1 = (√17 - 1) / 2
      have hs : ∀ f : skeleton.Production 1 → ℝ, ∑ p, f p = f stayA + f exitA :=
        fun f => Fin.sum_univ_two f
      have hn : skeleton.n 1 = 2 := rfl
      have hst : skeleton.prodCharge skeleton.unitCharge unitSolvedCharge stayA =
          1 + (√17 - 1) / 2 + 1 := by
        rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [mult_stayA], Fin.sum_univ_four]
        simp [unitSolvedCharge, Skeleton.unitCharge]
        ring
      rw [chargedPhiAtShares, hn, hs, hst, hnone _ mult_exitA]
      change ((2 : ℕ) : ℝ) / (1 * (1 + (√17 - 1) / 2 + 1)⁻¹ + 1 * 1⁻¹) = (√17 - 1) / 2
      have e : 1 * (1 + (√17 - 1) / 2 + 1)⁻¹ + 1 * 1⁻¹ = (√17 + 5) / (√17 + 3) := by
        rw [show 1 + (√17 - 1) / 2 + 1 = (√17 + 3) / 2 by ring, inv_div]
        field_simp
        ring
      rw [e, Nat.cast_ofNat, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      nlinarith
    · change skeleton.chargedPhiAtShares skeleton.unitCharge skeleton.equalShares
        unitSolvedCharge 2 = √3
      have hs : ∀ f : skeleton.Production 2 → ℝ, ∑ p, f p = f stayB + f stayB' + f exitB :=
        fun f => Fin.sum_univ_three f
      have hn : skeleton.n 2 = 3 := rfl
      rw [chargedPhiAtShares, hn, hs, hone _ mult_stayB, hone _ mult_stayB', hnone _ mult_exitB]
      change ((3 : ℕ) : ℝ) / (1 * (1 + √3)⁻¹ + 1 * (1 + √3)⁻¹ + 1 * 1⁻¹) = √3
      simp only [one_mul, inv_one, Nat.cast_ofNat]
      field_simp
      nlinarith
    · change skeleton.chargedPhiAtShares skeleton.unitCharge skeleton.equalShares
        unitSolvedCharge 3 = 1
      have hs : ∀ f : skeleton.Production 3 → ℝ, ∑ p, f p = f leaf :=
        fun f => Fin.sum_univ_one f
      have hn : skeleton.n 3 = 1 := rfl
      rw [chargedPhiAtShares, hn, hs, hnone _ mult_leaf]
      change ((1 : ℕ) : ℝ) / (1 * 1⁻¹) = 1
      norm_num

/-- **The unit base ties: the rigid component `{A}` turns at the top rate.** On the witness skeleton
at the unit base (the unit charge and equal shares) the rows are proper, strictly positive and
subcritical, the stay output of `A` is `(5 − √17)/4`, the pressure at order one is
`ln((5 − √17)/4)/2`, the per-node rate of a turn of `A`, and the order-one gap is `0`. -/
theorem unit_witness :
    skeleton.IsProperLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
    skeleton.IsPositiveLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
    skeleton.IsSubcriticalLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
    skeleton.chart skeleton.unitCharge skeleton.equalShares 1 stayA = (5 - √17) / 4 ∧
    turn.perNodeRate (skeleton.chart skeleton.unitCharge skeleton.equalShares) =
      Real.log ((5 - √17) / 4) / 2 ∧
    skeleton.pressure (skeleton.chart skeleton.unitCharge skeleton.equalShares) 0 1 =
      ((Real.log ((5 - √17) / 4) / 2 : ℝ) : EReal) ∧
    skeleton.orderOneGap (skeleton.chart skeleton.unitCharge skeleton.equalShares) 0 = 0 := by
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h17p : 4 < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h17q : √17 < 4.13 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3p : 1.73 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨hp, hpos, hsub⟩ := ChargedChartBijection.chart_mem skeleton_productive
    (γ := skeleton.unitCharge) (fun _ _ => one_pos) isShareVector_equalShares
  have hrow : ∀ R (p : skeleton.Production R),
      skeleton.chart skeleton.unitCharge skeleton.equalShares R p = unitSolvedCharge R /
        ((skeleton.n R : ℝ) * skeleton.prodCharge skeleton.unitCharge unitSolvedCharge p) :=
    fun R p => by
      rw [chart_eq, chargedLfp_unit, pricingOutput_apply,
        show skeleton.equalShares R p = 1 from rfl, one_mul]
  have hA : skeleton.chart skeleton.unitCharge skeleton.equalShares 1 stayA = (5 - √17) / 4 := by
    have hst : skeleton.prodCharge skeleton.unitCharge unitSolvedCharge stayA =
        1 + (√17 - 1) / 2 + 1 := by
      rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [mult_stayA], Fin.sum_univ_four]
      simp [unitSolvedCharge, Skeleton.unitCharge]
      ring
    rw [hrow, hst]
    change (√17 - 1) / 2 / (((2 : ℕ) : ℝ) * _) = _
    have : (0 : ℝ) < 1 + (√17 - 1) / 2 + 1 := by linarith
    rw [Nat.cast_ofNat, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  have hB : ∀ p : skeleton.Production 2, (∀ S, skeleton.mult 2 p S = if S = 2 then 1 else 0) →
      skeleton.chart skeleton.unitCharge skeleton.equalShares 2 p = (3 - √3) / 6 := by
    intro p hm
    have hst : skeleton.prodCharge skeleton.unitCharge unitSolvedCharge p = 1 + √3 := by
      rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [hm S]]
      simp [unitSolvedCharge, Skeleton.unitCharge]
    rw [hrow, hst]
    change √3 / (((3 : ℕ) : ℝ) * _) = _
    rw [Nat.cast_ofNat, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  have hcond : (skeleton.chart skeleton.unitCharge skeleton.equalShares 2 stayB +
      skeleton.chart skeleton.unitCharge skeleton.equalShares 2 stayB') ^ 2 ≤
      skeleton.chart skeleton.unitCharge skeleton.equalShares 1 stayA := by
    rw [hA, hB _ mult_stayB, hB _ mult_stayB']
    nlinarith
  obtain ⟨h1, h2, h4⟩ := orderOneGap_eq_zero hp hpos hsub hcond
  rw [hA] at h1 h2
  exact ⟨hp, hpos, hsub, hA, h1, h2, h4⟩

end EvenSizeTieWitness

end PricedGrammars
