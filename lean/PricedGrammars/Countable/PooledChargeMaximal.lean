/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Classical.Probability.MeanOverLists
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.DerivationMeasurable
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PooledConsistency

/-!
# The maximal inequality of the pooled subtree charge

Draw finished derivations independently from a law that finishes from the start. At a visited rule
`S` the level `r` times the probability that the average charge over all visits to `S` in the first
`n` draws reaches `r` at some `n` is at most the expected charge of `S`, whatever the expected
visits to `S`.

The visits are read in depth-first order. The subtrees at the topmost visits to `S`, those with no
visit to `S` above them, are independent derivations from `S`; such a list of independent
derivations from `S`, as long as needed, is the supply. The visits below a visit to `S` and those
after it see the same supply, and this gives a recursion in the number of visits for the largest
excess of the partial sums of the charges over the level.

## Main definitions

* `CountableSkeleton.supMeanOverLists` — the supremum over the length of the means of a function of
  a list of independent derivations from a rule (`ENNReal.meanOverLists`).
* `CountableSkeleton.Derivation.topmostSubtrees`,
  `CountableSkeleton.Derivation.topmostSubtreesBelow` — the topmost subtrees at a rule, and those
  strictly below the root.
* `CountableSkeleton.maxExcess` — the largest excess of the charges at the first visits over a level
  per visit.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_supMeanOverLists_topmostSubtrees_le` — the topmost subtrees
  of a random derivation, put before the supply, do not raise the supremum of the means of a
  function that does not decrease when a list is prolonged.
* `CountableSkeleton.mul_supMeanOverLists_maxExcess_le` — the level times the probability of an
  excess is at most the expected charge, where that is finite.
* `CountableSkeleton.mul_measure_exists_ge_pooledCharge_le` — the maximal inequality of the pooled
  subtree charge of the draws.

## Modeling decisions

* The supply is a finite list whose length is let grow; no infinite sequence and no shift of one
  enter.
* The children of a node are put in a fixed order, an enumeration of the references of the
  production.
* The largest excess is a truncated difference in `[0, ∞]`, `0` where no partial sum is above the
  level.

## Scope

* The draws are jointly independent, each with the law `CountableSkeleton.derivPMF`; the charge is
  any nonnegative charge. The results on lists hold for a row function whose rows sum to at most one
  and whose masses of the derivations from `S` sum to one.
* The inequality is stated for one rule; sums over rules are not treated here.

## Tags

maximal inequality, weak type, subtree charge, depth-first order, independent draws
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

open ENNReal (meanOverLists meanOverLists_mono meanOverLists_add meanOverLists_const_mul
  meanOverLists_const monotone_meanOverLists)

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The topmost subtrees at a rule -/

open Classical in
/-- **The topmost subtrees at the rule** `S` of a derivation, those at the nodes of `S` with no node
of `S` above them, as a list in depth-first order. -/
def Derivation.topmostSubtrees (S : V) : ∀ {R : V}, G.Derivation R → List (G.Derivation S)
  | R, .node p ch => if h : R = S then [h ▸ .node p ch] else
      (List.ofFn fun i : Fin (Fintype.card (Σ T : (G.mult R p).support, Fin (G.mult R p T))) =>
        (ch ((Fintype.equivFin _).symm i).1
          ((Fintype.equivFin _).symm i).2).topmostSubtrees S).flatten

/-- **The topmost subtrees at the rule** `S` strictly below the root of a derivation: the topmost
subtrees of its children, one list after the other. -/
def Derivation.topmostSubtreesBelow (S : V) {R : V} : G.Derivation R → List (G.Derivation S)
  | .node p ch =>
      (List.ofFn fun i : Fin (Fintype.card (Σ T : (G.mult R p).support, Fin (G.mult R p T))) =>
        (ch ((Fintype.equivFin _).symm i).1
          ((Fintype.equivFin _).symm i).2).topmostSubtrees S).flatten

theorem Derivation.topmostSubtrees_self {S : V} (σ : G.Derivation S) :
    σ.topmostSubtrees S = [σ] := by
  cases σ with
  | node p ch => rw [Derivation.topmostSubtrees, dif_pos rfl]

theorem Derivation.topmostSubtrees_of_ne {S R : V} (h : R ≠ S) (σ : G.Derivation R) :
    σ.topmostSubtrees S = σ.topmostSubtreesBelow S := by
  cases σ with
  | node p ch => rw [Derivation.topmostSubtrees, dif_neg h, Derivation.topmostSubtreesBelow]

/-- The node sum of a statistic that vanishes away from `S` is the sum of its node sums over the
topmost subtrees at `S`; it is also the value at the root plus the sum over the topmost subtrees
strictly below the root. -/
theorem Derivation.sum_nodeSum_topmostSubtreesBelow {S : V} {r : ∀ R, G.Derivation R → ℝ≥0∞}
    (hr : ∀ R, R ≠ S → ∀ σ : G.Derivation R, r R σ = 0) {R : V} (σ : G.Derivation R) :
    σ.nodeSum r = r R σ + ((σ.topmostSubtreesBelow S).map fun τ => τ.nodeSum r).sum ∧
      σ.nodeSum r = ((σ.topmostSubtrees S).map fun τ => τ.nodeSum r).sum := by
  induction σ with
  | @node R p ch ih =>
    have h1 : (Derivation.node p ch).nodeSum r = r R (.node p ch) +
        (((Derivation.node p ch).topmostSubtreesBelow S).map fun τ => τ.nodeSum r).sum := by
      rw [Derivation.nodeSum_node', Derivation.topmostSubtreesBelow, List.map_flatten,
          List.sum_flatten,
        List.map_map, List.map_ofFn, List.sum_ofFn]
      congr 1
      rw [← Finset.sum_coe_sort, ← Fintype.sum_sigma'
        (fun (T : (G.mult R p).support) (i : Fin (G.mult R p T)) => (ch T i).nodeSum r),
        ← Equiv.sum_comp (Fintype.equivFin _).symm]
      exact Finset.sum_congr rfl fun i _ => (ih _ _).2
    refine ⟨h1, ?_⟩
    by_cases h : R = S
    · subst h
      rw [Derivation.topmostSubtrees_self, List.map_singleton, List.sum_singleton]
    · rw [Derivation.topmostSubtrees_of_ne h, h1, hr R h, zero_add]

section Law

variable (Q : ∀ R, G.Production R → ℝ≥0∞) (S : V)

/-- The supremum over the length of the means over lists of independent derivations from `S`. -/
def supMeanOverLists (Φ : List (G.Derivation S) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n, meanOverLists (fun σ : G.Derivation S => G.derivMass Q σ) n Φ

variable {Q S} (hS : ∑' σ : G.Derivation S, G.derivMass Q σ = 1)
include hS

omit hS in
/-- If the topmost subtrees of one random derivation, put before the supply, do not raise the
supremum of the means of a function that does not decrease when a list is prolonged, neither do
those of finitely many derivations chosen independently. -/
theorem tsum_pi_prod_mul_supMeanOverLists_le {m : ℕ} {R : Fin m → V}
    {g : ∀ i, G.Derivation (R i) → ℝ≥0∞}
    (hg : ∀ i, ∀ Φ : List (G.Derivation S) → ℝ≥0∞, (∀ L L', Φ L ≤ Φ (L ++ L')) →
      ∑' σ, g i σ * supMeanOverLists Q S (fun L => Φ (σ.topmostSubtrees S ++ L)) ≤
        supMeanOverLists Q S Φ)
    {Φ : List (G.Derivation S) → ℝ≥0∞} (hΦ : ∀ L L', Φ L ≤ Φ (L ++ L')) :
    ∑' c : ∀ i, G.Derivation (R i), (∏ i, g i (c i)) *
      supMeanOverLists Q S
        (fun L => Φ ((List.ofFn fun i => (c i).topmostSubtrees S).flatten ++ L)) ≤
      supMeanOverLists Q S Φ := by
  induction m generalizing Φ with
  | zero =>
    rw [tsum_eq_single (fun i => i.elim0) fun c hc => absurd (Subsingleton.elim _ _) hc]
    simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun i => G.Derivation (R i)).tsum_eq, ENNReal.tsum_prod']
    refine le_trans (ENNReal.tsum_le_tsum fun σ => ?_) (hg 0 Φ hΦ)
    have h := ih (R := fun i => R i.succ) (g := fun i => g i.succ) (fun i => hg i.succ)
      (Φ := fun L => Φ (σ.topmostSubtrees S ++ L)) fun L L' => by
        rw [← List.append_assoc]; exact hΦ _ _
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h (g 0 σ))
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.flatten_cons, List.append_assoc, mul_assoc]

variable (hQ : ∀ R, ∑' p, Q R p ≤ 1)
include hQ

omit hS in
/-- **Exposing the root**: if for the masses `g` the topmost subtrees of a random derivation, put
before the supply, do not raise the supremum of the means of a function that does not decrease when
a list is prolonged, neither do the topmost subtrees strictly below the root of a derivation whose
masses are at most the row value of the root production times the masses `g` of its children. Here
the rows of `Q` sum to at most one. -/
theorem tsum_node_mul_supMeanOverLists_le {g : ∀ R, G.Derivation R → ℝ≥0∞}
    (hg : ∀ R, ∀ Φ : List (G.Derivation S) → ℝ≥0∞, (∀ L L', Φ L ≤ Φ (L ++ L')) →
      ∑' σ : G.Derivation R, g R σ * supMeanOverLists Q S (fun L => Φ (σ.topmostSubtrees S ++ L)) ≤
          supMeanOverLists Q S Φ)
    {R : V} {f : G.Derivation R → ℝ≥0∞}
    (hf : ∀ p (c : ∀ x : Σ T : (G.mult R p).support, Fin (G.mult R p T), G.Derivation x.1.1),
      f (.node p ((G.childrenEquiv p).symm c)) ≤ Q R p * ∏ x, g x.1.1 (c x))
    {Φ : List (G.Derivation S) → ℝ≥0∞} (hΦ : ∀ L L', Φ L ≤ Φ (L ++ L')) :
    ∑' σ : G.Derivation R, f σ * supMeanOverLists Q S (fun L => Φ (σ.topmostSubtreesBelow S ++ L)) ≤
      supMeanOverLists Q S Φ := by
  rw [tsum_derivation_eq]
  calc _ ≤ ∑' p, Q R p * supMeanOverLists Q S Φ := ENNReal.tsum_le_tsum fun p => ?_
    _ ≤ supMeanOverLists Q S Φ := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left zero_le (hQ R)
  set e := (Fintype.equivFin (Σ T : (G.mult R p).support, Fin (G.mult R p T))).symm with he
  have h := tsum_pi_prod_mul_supMeanOverLists_le (R := fun i => (e i).1.1) (g := fun i => g (e
      i).1.1)
    (fun i => hg (e i).1.1) hΦ
  refine le_trans ?_ (mul_le_mul_right h (Q R p))
  rw [← ENNReal.tsum_mul_left, ← (Equiv.piCongrLeft
    (fun x : Σ T : (G.mult R p).support, Fin (G.mult R p T) => G.Derivation x.1.1) e).tsum_eq]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [← mul_assoc]
  refine mul_le_mul ((hf p _).trans (le_of_eq ?_)) (le_of_eq ?_) zero_le zero_le
  · rw [← Equiv.prod_comp e]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [Equiv.piCongrLeft_apply_apply])
  · refine congrArg (supMeanOverLists Q S) (funext fun L => congrArg (fun x => Φ (x ++ L)) ?_)
    rw [Derivation.topmostSubtreesBelow]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    change (((G.childrenEquiv p).symm _) (e i).1.1 (e i).2).topmostSubtrees S = _
    have h1 := congrFun ((G.childrenEquiv p).apply_symm_apply (Equiv.piCongrLeft
      (fun x : Σ T : (G.mult R p).support, Fin (G.mult R p T) => G.Derivation x.1.1) e c)) (e i)
    rw [Equiv.piCongrLeft_apply_apply] at h1
    exact congrArg (Derivation.topmostSubtrees S) h1

/-- **The topmost subtrees of a random derivation come from the same supply**: let `Φ` be a function
of a list that does not decrease when the list is prolonged. Over a random derivation from any rule,
its topmost subtrees at `S` followed by independent derivations from `S`, the means of `Φ` are at
most the supremum of those over lists of independent derivations from `S` alone. Here the rows of
`Q` sum to at most one and the masses of the derivations from `S` sum to one. -/
theorem tsum_derivMass_mul_supMeanOverLists_topmostSubtrees_le {R : V}
    {Φ : List (G.Derivation S) → ℝ≥0∞}
    (hΦ : ∀ L L', Φ L ≤ Φ (L ++ L')) :
    ∑' σ : G.Derivation R, G.derivMass Q σ *
        supMeanOverLists Q S (fun L => Φ (σ.topmostSubtrees S ++ L)) ≤
      supMeanOverLists Q S Φ := by
  classical
  -- the case of the rule itself
  have hself : ∀ Φ : List (G.Derivation S) → ℝ≥0∞, (∀ L L', Φ L ≤ Φ (L ++ L')) →
      ∑' σ : G.Derivation S, G.derivMass Q σ * supMeanOverLists Q S (fun L => Φ (σ.topmostSubtrees S
          ++ L)) ≤
        supMeanOverLists Q S Φ := fun Φ hΦ => by
    simp only [supMeanOverLists, ENNReal.mul_iSup]
    refine (ENNReal.tsum_iSup_of_monotone fun σ n m hnm => mul_le_mul_right
      (monotone_meanOverLists hS (Φ := fun L => Φ (σ.topmostSubtrees S ++ L)) (fun L L' => by
        rw [← List.append_assoc]; exact hΦ _ _) hnm) _).trans_le ?_
    refine iSup_le fun n => le_trans (le_of_eq ?_) (le_iSup _ (n + 1))
    exact tsum_congr fun σ => by rw [Derivation.topmostSubtrees_self]; rfl
  -- derivations of bounded height
  have hheight : ∀ (h : ℕ) (R : V) (Φ : List (G.Derivation S) → ℝ≥0∞),
      (∀ L L', Φ L ≤ Φ (L ++ L')) → ∑' σ : G.Derivation R, (if σ.height ≤ h then G.derivMass Q σ
        else 0) * supMeanOverLists Q S (fun L => Φ (σ.topmostSubtrees S ++ L)) ≤ supMeanOverLists Q
            S Φ := by
    intro h
    induction h with
    | zero =>
      intro R Φ _
      refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun σ => ?_)) zero_le
      cases σ with
      | node p ch => rw [if_neg (by rw [Derivation.height]; omega), zero_mul]
    | succ h ih =>
      intro R Φ hΦ
      by_cases hR : R = S
      · subst hR
        exact (ENNReal.tsum_le_tsum fun σ => mul_le_mul_left (by split_ifs <;> simp) _).trans
          (hself Φ hΦ)
      · simp only [Derivation.topmostSubtrees_of_ne hR]
        refine tsum_node_mul_supMeanOverLists_le hQ (g := fun R σ => if σ.height ≤ h then
          G.derivMass Q σ else 0) ih (fun p c => ?_) hΦ
        split_ifs with hle
        · rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
          refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun x _ => (if_pos ?_).symm))
          have h3 := (height_node_le_succ_iff p _ h).1 hle x
          rwa [Equiv.apply_symm_apply] at h3
        · exact zero_le
  have hmono : Monotone fun (h : ℕ) (σ : G.Derivation R) => (if σ.height ≤ h then G.derivMass Q σ
      else 0) * supMeanOverLists Q S (fun L => Φ (σ.topmostSubtrees S ++ L)) := fun h h' hh σ =>
    mul_le_mul_left (by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hh) h2
      · exact zero_le
      · exact zero_le) _
  refine le_trans (ENNReal.tsum_le_tsum fun σ => ?_)
    ((ENNReal.tsum_iSup_of_monotone fun σ _ _ h => hmono h σ).trans_le (iSup_le fun h => hheight h
        R Φ hΦ))
  exact le_iSup_of_le σ.height (mul_le_mul_left (if_pos le_rfl).ge _)

/-- **The topmost subtrees strictly below the root come from the same supply**: let `Φ` be a
function of a list that does not decrease when the list is prolonged. Over a random derivation from
any rule, its topmost subtrees at `S` strictly below the root followed by independent derivations
from `S`, the means of `Φ` are at most the supremum of those over lists of independent derivations
from `S` alone. Here the rows of `Q` sum to at most one and the masses of the derivations from `S`
sum to one. -/
theorem tsum_derivMass_mul_supMeanOverLists_topmostSubtreesBelow_le {R : V}
    {Φ : List (G.Derivation S) → ℝ≥0∞}
    (hΦ : ∀ L L', Φ L ≤ Φ (L ++ L')) :
    ∑' σ : G.Derivation R, G.derivMass Q σ *
        supMeanOverLists Q S (fun L => Φ (σ.topmostSubtreesBelow S ++ L)) ≤
      supMeanOverLists Q S Φ :=
  tsum_node_mul_supMeanOverLists_le hQ (g := fun _ σ => G.derivMass Q σ)
    (fun _ _ hΦ => tsum_derivMass_mul_supMeanOverLists_topmostSubtrees_le hS hQ hΦ)
    (fun p c => by rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]) hΦ

end Law

/-! ### The largest excess over a level -/

/-- **The largest excess** over the level `β`: over `k ≤ K`, the largest of the sums of the subtree
charges at the first `k` visits to `S`, in depth-first order, of a list of derivations from `S`,
less `k·β`; at least `0`. -/
def maxExcess (γ : ∀ R, G.Production R → ℝ≥0) (β : ℝ≥0∞) {S : V} :
    ℕ → List (G.Derivation S) → ℝ≥0∞
  | 0, _ => 0
  | _ + 1, [] => 0
  | K + 1, σ :: L => σ.accumulatedCharge γ + maxExcess γ β K (σ.topmostSubtreesBelow S ++ L) - β

variable (γ : ∀ R, G.Production R → ℝ≥0) (β : ℝ≥0∞) {S : V}

theorem maxExcess_le_append (K : ℕ) (L L' : List (G.Derivation S)) :
    maxExcess γ β K L ≤ maxExcess γ β K (L ++ L') := by
  induction K generalizing L with
  | zero => exact le_rfl
  | succ K ih =>
    cases L with
    | nil => exact zero_le
    | cons σ L =>
      refine tsub_le_tsub_right (add_le_add le_rfl ?_) _
      exact (ih _).trans_eq (congrArg _ (List.append_assoc _ _ _))

theorem maxExcess_le_succ (K : ℕ) (L : List (G.Derivation S)) :
    maxExcess γ β K L ≤ maxExcess γ β (K + 1) L := by
  induction K generalizing L with
  | zero => exact zero_le
  | succ K ih =>
    cases L with
    | nil => exact zero_le
    | cons σ L => exact tsub_le_tsub_right (add_le_add le_rfl (ih _)) _

/-- The total of the subtree charges is at most the largest excess plus the level times the number
of visits, where the visits are at most `K`. -/
theorem sum_subtreeCharge_le (K : ℕ) (L : List (G.Derivation S))
    (hK : (L.map fun τ => τ.visitCount S).sum ≤ K) :
    (L.map fun τ => Derivation.subtreeCharge γ S τ).sum ≤
      maxExcess γ β K L + β * (L.map fun τ => τ.visitCount S).sum := by
  classical
  have hge : ∀ σ : G.Derivation S, σ.visitCount S = 1 +
      ((σ.topmostSubtreesBelow S).map fun τ => τ.visitCount S).sum := fun σ => by
    have h := (Derivation.sum_nodeSum_topmostSubtreesBelow (S := S) (r := fun R _ => if R = S then 1
        else 0)
      (fun R hR _ => if_neg hR) σ).1
    rw [if_pos rfl] at h
    simpa only [Derivation.visitCount_eq_nodeSum] using h
  have hch : ∀ σ : G.Derivation S, Derivation.subtreeCharge γ S σ = σ.accumulatedCharge γ +
      ((σ.topmostSubtreesBelow S).map fun τ => Derivation.subtreeCharge γ S τ).sum := fun σ => by
    have h := (Derivation.sum_nodeSum_topmostSubtreesBelow (S := S)
      (r := fun R σ => if R = S then σ.accumulatedCharge γ else 0) (fun R hR _ => if_neg hR) σ).1
    rw [if_pos rfl] at h
    exact h
  induction K generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons σ L =>
      rw [List.map_cons, List.sum_cons, hge, Nat.cast_zero] at hK
      simp at hK
  | succ K ih =>
    cases L with
    | nil => simp
    | cons σ L =>
      have h1 := ih (σ.topmostSubtreesBelow S ++ L) (by
        rw [List.map_cons, List.sum_cons, hge, add_assoc, add_comm, Nat.cast_add, Nat.cast_one,
          ENNReal.add_le_add_iff_right ENNReal.one_ne_top] at hK
        rwa [List.map_append, List.sum_append])
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append] at h1
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hge, hch, add_assoc]
      calc _ ≤ σ.accumulatedCharge γ + (maxExcess γ β K (σ.topmostSubtreesBelow S ++ L) + β *
            (((σ.topmostSubtreesBelow S).map fun τ => τ.visitCount S).sum +
              (L.map fun τ => τ.visitCount S).sum)) := add_le_add le_rfl h1
        _ ≤ (maxExcess γ β (K + 1) (σ :: L) + β) + β *
            (((σ.topmostSubtreesBelow S).map fun τ => τ.visitCount S).sum +
              (L.map fun τ => τ.visitCount S).sum) := by
            rw [← add_assoc]
            exact add_le_add le_tsub_add le_rfl
        _ = _ := by ring

variable {β} {Q : ∀ R, G.Production R → ℝ≥0∞} (hS : ∑' σ : G.Derivation S, G.derivMass Q σ = 1)
  (hQ : ∀ R, ∑' p, Q R p ≤ 1)
include hS hQ

open Classical in
/-- **The level times the probability of an excess is at most the expected charge**, over the first
`K` visits of any number of independent derivations from `S`, where the expected charge is finite.
Here the rows of `Q` sum to at most one and the masses of the derivations from `S` sum to one. -/
theorem mul_supMeanOverLists_maxExcess_le
    (hfin : ∑' σ : G.Derivation S, G.derivMass Q σ * σ.accumulatedCharge γ ≠ ⊤) (K : ℕ) :
    β * supMeanOverLists Q S (fun L => if maxExcess γ β K L = 0 then 0 else 1) ≤
      ∑' σ : G.Derivation S, G.derivMass Q σ * σ.accumulatedCharge γ := by
  set g := ∑' σ : G.Derivation S, G.derivMass Q σ * σ.accumulatedCharge γ with hg
  set w : G.Derivation S → ℝ≥0∞ := fun σ => G.derivMass Q σ with hw
  have hstep : ∀ (K n : ℕ) (Φ : List (G.Derivation S) → ℝ≥0∞), Φ [] = 0 →
      (∀ σ L, Φ (σ :: L) ≤ σ.accumulatedCharge γ + maxExcess γ β K (σ.topmostSubtreesBelow S ++ L))
          →
      meanOverLists w n Φ ≤ g + supMeanOverLists Q S (maxExcess γ β K) := fun K n Φ h0 hΦ => by
    cases n with
    | zero => exact h0.trans_le zero_le
    | succ n =>
      calc meanOverLists w (n + 1) Φ
          ≤ ∑' σ, w σ * (σ.accumulatedCharge γ + supMeanOverLists Q S
              (fun L => maxExcess γ β K (σ.topmostSubtreesBelow S ++ L))) :=
            ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (by
              refine (meanOverLists_mono w (hΦ σ) n).trans ?_
              rw [meanOverLists_add, meanOverLists_const hS]
              exact add_le_add le_rfl (le_iSup (fun n => meanOverLists w n fun L =>
                maxExcess γ β K (σ.topmostSubtreesBelow S ++ L)) n)) _
        _ = g + ∑' σ, w σ * supMeanOverLists Q S (fun L => maxExcess γ β K (σ.topmostSubtreesBelow S
            ++ L)) := by
            simp only [mul_add]
            rw [ENNReal.tsum_add]
        _ ≤ _ := add_le_add le_rfl (tsum_derivMass_mul_supMeanOverLists_topmostSubtreesBelow_le hS
            hQ
            (maxExcess_le_append γ β K))
  have hnil : ∀ K, maxExcess γ β K ([] : List (G.Derivation S)) = 0 := fun K => by
    cases K <;> rfl
  have hlt : ∀ K, supMeanOverLists Q S (maxExcess γ β K) ≠ ⊤ := fun K => by
    induction K with
    | zero =>
      have : supMeanOverLists Q S (maxExcess γ β (S := S) 0) = 0 := by
        refine le_antisymm (iSup_le fun n => ?_) zero_le
        exact (meanOverLists_const hS 0 n).le
      rw [this]
      exact ENNReal.zero_ne_top
    | succ K ih =>
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, ih⟩) (iSup_le fun n =>
        hstep K n _ rfl fun σ L => tsub_le_self)
  cases K with
  | zero =>
    refine le_trans (le_of_eq ?_) zero_le
    have h0 : ∀ n, meanOverLists w n (fun _ => 0) = 0 := meanOverLists_const hS 0
    simp only [supMeanOverLists, maxExcess, if_true]
    change β * (⨆ n, meanOverLists w n fun _ => 0) = 0
    simp only [h0, iSup_const, mul_zero]
  | succ K =>
    set m := maxExcess γ β (S := S) (K + 1) with hm
    have hle : supMeanOverLists Q S (maxExcess γ β K) ≤ supMeanOverLists Q S m :=
      iSup_mono fun n => meanOverLists_mono w (maxExcess_le_succ γ β K) n
    have hmonoI : ∀ L L' : List (G.Derivation S),
        (if m L = 0 then (0 : ℝ≥0∞) else 1) ≤ if m (L ++ L') = 0 then 0 else 1 := fun L L' => by
      by_cases h : m (L ++ L') = 0
      · rw [if_pos h, if_pos (le_antisymm ((maxExcess_le_append γ β _ L L').trans h.le) zero_le)]
      · rw [if_neg h]
        split_ifs <;> simp
    have hkey : ∀ n, meanOverLists w n m + β * meanOverLists w n (fun L => if m L = 0 then 0 else 1)
        ≤
        g + supMeanOverLists Q S m := fun n => by
      rw [← meanOverLists_const_mul, ← meanOverLists_add]
      refine (hstep K n _ (by simp [hm, maxExcess]) fun σ L => ?_).trans (add_le_add le_rfl hle)
      by_cases h : m (σ :: L) = 0
      · rw [h, if_pos rfl, mul_zero, add_zero]
        exact zero_le
      · rw [if_neg h, mul_one]
        change σ.accumulatedCharge γ + maxExcess γ β K (σ.topmostSubtreesBelow S ++ L) - β + β ≤ _
        rw [tsub_add_cancel_of_le]
        by_contra hlt
        exact h (tsub_eq_zero_of_le (not_le.1 hlt).le)
    rw [supMeanOverLists, ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    refine (ENNReal.add_le_add_iff_left (hlt (K + 1))).1 ?_
    rw [add_comm _ g]
    change (⨆ k, meanOverLists w k m) + _ ≤ _
    rw [ENNReal.iSup_add]
    refine iSup_le fun k => le_trans ?_ (hkey (max k n))
    exact add_le_add (monotone_meanOverLists hS (maxExcess_le_append γ β _) (le_max_left k n))
      (mul_le_mul_right (monotone_meanOverLists hS hmonoI (le_max_right k n)) _)

omit hS hQ

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hm hlaw hind

/-- The mean of a function of the first `n` draws is its sum over the `n`-tuples of derivations,
weighted by the products of their masses. Here the draws are jointly independent derivations from
`s`, each with the law of `Q`, which finishes from `s`. -/
theorem lintegral_fin_draws (n : ℕ) (f : (Fin n → G.Derivation s) → ℝ≥0∞) :
    ∫⁻ ω, f (fun i => Y i ω) ∂P =
      ∑' c : Fin n → G.Derivation s, (∏ i, G.derivMass Q.rows (c i)) * f c := by
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hm i).aemeasurable).1
    (hind.precomp Fin.val_injective)
  rw [← lintegral_map (measurable_of_countable f) (measurable_pi_iff.2 fun i : Fin n => hm i), hmap,
    lintegral_countable']
  refine tsum_congr fun c => ?_
  rw [Measure.pi_singleton, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [(hlaw i).map_eq, PMF.toMeasure_apply_singleton _ _ (Derivation.measurableSet _)]
  rfl

/-- **The maximal inequality of the pooled subtree charge**: at any nonnegative charge and at a
visited rule `S` the level `r` times the probability that the average charge over all visits to `S`
in the first `n` draws reaches it at some `n` is at most the expected charge of `S`, finite or not.
Here the draws are jointly independent derivations from `s`, each with the law of `Q`, which
finishes from `s`. -/
theorem mul_measure_exists_ge_pooledCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    {S : V} (hv : G.treeLawVisitation Q.rows s S ≠ 0) (r : ℝ≥0∞) :
    r * P {ω | ∃ n, r ≤ (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S} ≤
      G.expectedCharge γ Q.rows S := by
  classical
  by_cases hfin : G.expectedCharge γ Q.rows S = ⊤
  · rw [hfin]; exact le_top
  have hS1 := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv
  have hS : ∑' σ : G.Derivation S, G.derivMass Q.rows σ = 1 := by rw [tsum_derivMass, hS1]
  have hQ : ∀ R, ∑' p, Q.rows R p ≤ 1 := fun R => (Q.productionLaw R).tsum_coe.le
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ Q hS1] at hfin ⊢
  -- a level below `r`
  have hlevel : ∀ β < r, β * P {ω | ∃ n, r ≤ (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S} ≤
      ∑' σ : G.Derivation S, G.derivMass Q.rows σ * σ.accumulatedCharge γ := by
    intro β hβr
    set T : ∀ n, (Fin n → G.Derivation s) → List (G.Derivation S) := fun n c =>
      (List.ofFn fun i => (c i).topmostSubtrees S).flatten with hT
    set A : ℕ → Set Ω := fun K => {ω | maxExcess γ β K (T K fun i => Y i ω) ≠ 0} with hA
    have hpre : ∀ ω n k, n ≤ k → ∃ L', T k (fun i => Y i ω) = T n (fun i => Y i ω) ++ L' := by
      intro ω n k hnk
      induction k, hnk using Nat.le_induction with
      | base => exact ⟨[], (List.append_nil _).symm⟩
      | succ k _ ih =>
        obtain ⟨L', hL'⟩ := ih
        refine ⟨L' ++ (Y k ω).topmostSubtrees S, ?_⟩
        rw [← List.append_assoc, ← hL']
        simp only [hT, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        rfl
    have hmonoK : ∀ L : List (G.Derivation S), Monotone fun K => maxExcess γ β K L := fun L =>
      monotone_nat_of_le_succ fun K => maxExcess_le_succ γ β K L
    have hAmono : Monotone A := fun K K' hK ω hω h => by
      obtain ⟨L', hL'⟩ := hpre ω K K' hK
      refine hω (le_antisymm (le_trans ?_ (le_of_eq h)) zero_le)
      rw [hL']
      exact (hmonoK _ hK).trans (maxExcess_le_append γ β K' _ L')
    have hsub : {ω | ∃ n, r ≤ (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S} ⊆ ⋃ K, A K := by
      rintro ω ⟨n, hn⟩
      have hvis : ((T n fun i => Y i ω).map fun τ => τ.visitCount S).sum =
          (Corpus.ofSeq (fun i => Y i ω) n).ruleCount S := by
        rw [Corpus.ofSeq_ruleCount, hT, List.map_flatten, List.sum_flatten, List.map_map,
          List.map_ofFn, List.sum_ofFn, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Derivation.visitCount_eq_nodeSum]
        exact ((Derivation.sum_nodeSum_topmostSubtreesBelow (fun R hR _ => if_neg hR) (Y i
            ω)).2).symm
      have hcharge : ((T n fun i => Y i ω).map fun τ => Derivation.subtreeCharge γ S τ).sum =
          (Corpus.ofSeq (fun i => Y i ω) n).subtreeCharge γ S := by
        rw [Corpus.ofSeq_subtreeCharge, hT, List.map_flatten, List.sum_flatten, List.map_map,
          List.map_ofFn, List.sum_ofFn, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ((Derivation.sum_nodeSum_topmostSubtreesBelow
          (r := fun R σ => if R = S then σ.accumulatedCharge γ else 0)
          (fun R hR _ => if_neg hR) (Y i ω)).2).symm
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt
        ((Corpus.ofSeq (fun i => Y i ω) n).ruleCount_ne_top S)
      refine Set.mem_iUnion.2 ⟨max n K, fun h0 => ?_⟩
      obtain ⟨L', hL'⟩ := hpre ω n (max n K) (le_max_left n K)
      have h1 : maxExcess γ β (max n K) (T n fun i => Y i ω) = 0 :=
        le_antisymm ((maxExcess_le_append γ β _ _ L').trans (by rw [← hL', h0])) zero_le
      have h2 := sum_subtreeCharge_le γ β (max n K) (T n fun i => Y i ω) (by
        rw [hvis]
        exact hK.le.trans (by exact_mod_cast le_max_right n K))
      rw [h1, zero_add, hvis, hcharge] at h2
      refine absurd (hβr.trans_le hn) (not_lt.2 ?_)
      exact ENNReal.div_le_of_le_mul h2
    have hAle : ∀ K, β * P (A K) ≤
        ∑' σ : G.Derivation S, G.derivMass Q.rows σ * σ.accumulatedCharge γ := fun K => by
      set Φ : List (G.Derivation S) → ℝ≥0∞ := fun L => if maxExcess γ β K L = 0 then 0 else 1
      have hΦ : ∀ L L', Φ L ≤ Φ (L ++ L') := fun L L' => by
        simp only [Φ]
        by_cases h : maxExcess γ β K (L ++ L') = 0
        · rw [if_pos h, if_pos (le_antisymm ((maxExcess_le_append γ β _ L L').trans h.le) zero_le)]
        · rw [if_neg h]
          split_ifs <;> simp
      have hAm : MeasurableSet (A K) := by
        have : A K = (fun ω (i : Fin K) => Y i ω) ⁻¹' {c | maxExcess γ β K (T K c) ≠ 0} := rfl
        rw [this]
        exact (measurable_pi_iff.2 fun i : Fin K => hm i) (Set.to_countable _).measurableSet
      have h1 : P (A K) = ∫⁻ ω, Φ (T K fun i => Y i ω) ∂P := by
        rw [← lintegral_indicator_one hAm]
        refine lintegral_congr fun ω => ?_
        by_cases h : maxExcess γ β K (T K fun i => Y i ω) = 0
        · rw [Set.indicator_of_notMem (show ω ∉ A K from fun h' => h' h)]
          exact (if_pos h).symm
        · rw [Set.indicator_of_mem (show ω ∈ A K from h)]
          exact (if_neg h).symm
      refine le_trans (mul_le_mul_right ?_ β) (mul_supMeanOverLists_maxExcess_le γ hS hQ hfin K)
      rw [h1, lintegral_fin_draws Q hs hm hlaw hind K fun c => Φ (T K c)]
      refine le_trans (ENNReal.tsum_le_tsum fun c => mul_le_mul_right ?_ _)
        (tsum_pi_prod_mul_supMeanOverLists_le (R := fun _ : Fin K => s)
          (g := fun _ σ => G.derivMass Q.rows σ)
          (fun _ _ hΦ => tsum_derivMass_mul_supMeanOverLists_topmostSubtrees_le hS hQ hΦ) hΦ)
      refine le_trans (le_of_eq ?_) (le_iSup _ 0)
      change _ = Φ (T K c ++ [])
      rw [List.append_nil]
    refine (mul_le_mul_right (measure_mono hsub) β).trans ?_
    rw [hAmono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le hAle
  refine ENNReal.mul_le_of_forall_lt fun β hβ x hx => ?_
  exact (mul_le_mul_right hx.le β).trans (hlevel β hβ)

end Draws

end CountableSkeleton

end PricedGrammars
