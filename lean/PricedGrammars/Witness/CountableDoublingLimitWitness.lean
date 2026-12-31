/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Countable.FragmentDepth
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Witness: the doubling limit of a unit cycle

The skeleton `R → ⟨R⟩ | a` (one rule, the stay `⟨R⟩` and the terminal `a`) has a unit cycle.
Inlining the stay into itself, each step at the longest stay chain, doubles the chain: after `n`
steps the productions of `R` are the chain of `2^n` stays ending in a hole and the productions
`a^{(k)}` for `k ≤ 2^n` (`k − 1` stays, then `a`). The unit cycle survives every step; the limit
of the steps is the rule `R → a^{(k)}`, `k ≥ 1`, with countably many productions and no stay left.

At the shares `(σ, 1 − σ)`, `0 < σ < 1`, and the unit charge, `R → ⟨R⟩ | a` has the solved charge
`1/√(1 − σ)` (`√(5/2) = 1.581139…` at `σ = 3/5`). KEEP hands the limit rule the products of the
shares, `σ^{k−1}(1 − σ)`, with the accumulated charge `k`; its solved charge is
`σ/((1 − σ)(−ln(1 − σ)))` (`1.637035…` at `σ = 3/5`). At `σ = 3/5` the first is strictly below the
second: KEEP's limit moves the solved charge.

## Main definitions

* `DoublingLimitWitness.staySkeleton` — the skeleton `R → ⟨R⟩ | a` on the rule type `Unit`.
* `DoublingLimitWitness.stayPrefix`, `DoublingLimitWitness.headStay`,
  `DoublingLimitWitness.aStay` — `m` stays above a fragment; the chain of `m` stays ending in a
  hole; the production `a^{(j+1)}`.
* `DoublingLimitWitness.doubling` — the system after `n` doubling steps.
* `DoublingLimitWitness.doublingShares` — the shares `(σ, 1 − σ)`.

## Main results

* `DoublingLimitWitness.doubling_zero`, `DoublingLimitWitness.doubling_succ` — the systems are
  `G` and the iterates of INLINE at the longest stay chain.
* `DoublingLimitWitness.liminf_doubling` — the limit of the doubling steps is the rule with the
  productions `a^{(k)}`.
* `DoublingLimitWitness.mass_aStay`, `DoublingLimitWitness.charge_aStay` — KEEP's share of
  `a^{(k)}` is `σ^{k−1}(1 − σ)`, its summed unit charge `k`.
* `DoublingLimitWitness.isSolvedCharge_staySkeleton` — `1/√(1 − σ)` is the solved charge of `G` at
  `(σ, 1 − σ)`, for `0 < σ < 1`; unique by `CountableSkeleton.IsSolvedCharge.eq_of_finite`.
* `DoublingLimitWitness.isSolvedCharge_doublingLimit_iff` — on the limit rule, at KEEP's shares and
  the summed unit charge, the solved charge is exactly `σ/((1 − σ)(−ln(1 − σ)))`, for `0 < σ < 1`.
* `DoublingLimitWitness.solvedCharge_lt_limit` — at `σ = 3/5`, `1/√(2/5) < 3/(2 ln(5/2))`: KEEP's
  limit moves the solved charge.
* `DoublingLimitWitness.doubling_limit_fragments` — the limit fragments are the `a^{(j+1)}`, each of
  mass `Q(stay)^j·Q(a)` under every row function and of summed unit charge `j + 1`.

## Modeling decisions

* The rule is `()`; the stay is the production `true`, `a` is `false`.
* The limit rule is read on the fragment skeleton of the limit system `doublingLimit` (its
  fragments are the liminf of the doubling systems).
* The intermediate solved charges of the doubling steps are not computed.

## Scope

A witness: one skeleton, the shares `(σ, 1 − σ)`, the unit charge. The decimals are the closed
forms' values, computed numerically; the intermediate values of the doubling steps are not stated.
The comparison of the two solved charges is not carried to the laws they price.

## References

The series `Σ_{k ≥ 1} σ^k/k = −ln(1 − σ)` (`Real.hasSum_pow_div_log_of_abs_lt_one`).

## Tags

witness, unit cycle, inlining, KEEP, limit, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

namespace DoublingLimitWitness

/-- The skeleton `R → ⟨R⟩ | a` on the rule type `Unit`: the production `true` is the stay
`⟨R⟩`, the production `false` is the terminal `a`. -/
abbrev staySkeleton : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ b := if b then Finsupp.single () 1 else 0

theorem mult_true : staySkeleton.mult () true = Finsupp.single () 1 := rfl

theorem mult_false : staySkeleton.mult () false = 0 := rfl

theorem mem_support_true : () ∈ (staySkeleton.mult () true).support := by
  rw [mult_true]; simp

theorem mult_true_apply : staySkeleton.mult () true () = 1 := by
  rw [mult_true]; simp

/-- **`m` stays above a fragment.** -/
def stayPrefix : ℕ → staySkeleton.Fragment () → staySkeleton.Fragment ()
  | 0, H => H
  | m + 1, H => .node true fun _ _ => stayPrefix m H

/-- The chain of `m` stays ending in a hole. -/
def headStay (m : ℕ) : staySkeleton.Fragment () := stayPrefix m (.hole ())

/-- The production `a^{(j+1)}`: `j` stays, then `a`. -/
def aStay (j : ℕ) : staySkeleton.Fragment () := stayPrefix j (Fragment.ofProduction false)

theorem stayPrefix_stayPrefix (m k : ℕ) (H : staySkeleton.Fragment ()) :
    stayPrefix m (stayPrefix k H) = stayPrefix (m + k) H := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    change Fragment.node (G := staySkeleton) true (fun _ _ => stayPrefix m (stayPrefix k H)) =
      Fragment.node (G := staySkeleton) true (fun _ _ => stayPrefix (m + k) H)
    rw [ih]

/-- The chain of stays above a hole has at most one hole position. -/
theorem subsingleton_hole_headStay : ∀ m, Subsingleton (headStay m).Hole
  | 0 => inferInstanceAs (Subsingleton PUnit)
  | m + 1 => ⟨fun s t => by
      have := subsingleton_hole_headStay m
      obtain ⟨⟨⟨⟨⟩, hs⟩, j⟩, s'⟩ := s
      obtain ⟨⟨⟨⟨⟩, ht⟩, k⟩, t'⟩ := t
      have hj : j = k := Fin.ext (by
        have h1 : j.1 < 1 := mult_true_apply ▸ j.2
        have h2 : k.1 < 1 := mult_true_apply ▸ k.2
        omega)
      subst hj
      exact Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (headStay m).Hole this s' t'))⟩

/-- A hole position of the chain of stays. -/
def headHole : ∀ m, (headStay m).Hole
  | 0 => PUnit.unit
  | m + 1 => ⟨⟨⟨(), mem_support_true⟩, ⟨0, by rw [mult_true_apply]; exact Nat.one_pos⟩⟩, headHole m⟩

/-- A sum over the children of a stay node of `R → ⟨R⟩ | a` is the term of its one child. -/
theorem sum_stay_children {M : Type*} [AddCommMonoid M] (c : M) :
    ∑ T ∈ (staySkeleton.mult () true).support, ∑ _i : Fin (staySkeleton.mult () true T), c = c := by
  have hs : (staySkeleton.mult () true).support = {()} := by rw [mult_true]; simp
  rw [hs, Finset.sum_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    mult_true_apply, one_smul]

/-- A product over the children of a stay node of `R → ⟨R⟩ | a` is the factor of its one child. -/
theorem prod_stay_children {M : Type*} [CommMonoid M] (c : M) :
    ∏ T ∈ (staySkeleton.mult () true).support, ∏ _i : Fin (staySkeleton.mult () true T), c = c := by
  have hs : (staySkeleton.mult () true).support = {()} := by rw [mult_true]; simp
  rw [hs, Finset.prod_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mult_true_apply, pow_one]

theorem nodeCount_stayPrefix (m : ℕ) (H : staySkeleton.Fragment ()) :
    (stayPrefix m H).nodeCount = m + H.nodeCount := by
  induction m with
  | zero => simp [stayPrefix]
  | succ m ih =>
    change 1 + ∑ T ∈ (staySkeleton.mult () true).support, ∑ _i : Fin (staySkeleton.mult () true T),
      (stayPrefix m H).nodeCount = _
    rw [sum_stay_children, ih]
    omega

theorem mass_stayPrefix (Q : ∀ R, staySkeleton.Production R → ℝ≥0∞) (m : ℕ) (H :
    staySkeleton.Fragment ()) :
    (stayPrefix m H).mass Q = Q () true ^ m * H.mass Q := by
  induction m with
  | zero => simp [stayPrefix]
  | succ m ih =>
    change Q () true * ∏ T ∈ (staySkeleton.mult () true).support, ∏ _i : Fin (staySkeleton.mult ()
        true T),
      (stayPrefix m H).mass Q = _
    rw [prod_stay_children, ih, pow_succ]
    ring

theorem holes_stayPrefix (m : ℕ) (H : staySkeleton.Fragment ()) :
    (stayPrefix m H).holes = H.holes := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Fragment.node (G := staySkeleton) true fun _ _ => stayPrefix m H).holes = _
    rw [Fragment.holes_node, Fragment.sum_ref_node (G := staySkeleton) true
      (fun _ _ => (stayPrefix m H).holes), sum_stay_children, ih]

theorem holes_headStay (m : ℕ) : (headStay m).holes = Finsupp.single () 1 := by
  rw [headStay, holes_stayPrefix, Fragment.holes_hole]

theorem holes_aStay (j : ℕ) : (aStay j).holes = 0 := by
  rw [aStay, holes_stayPrefix, FragmentSystem.holes_ofProduction, mult_false]

theorem headStay_ne_aStay (m j : ℕ) : headStay m ≠ aStay j := fun h => by
  have := congrArg Fragment.holes h
  rw [holes_headStay, holes_aStay] at this
  exact Finsupp.single_ne_zero.mpr one_ne_zero this

theorem headStay_injective : Function.Injective headStay := fun m m' h => by
  have := congrArg Fragment.nodeCount h
  simpa [headStay, nodeCount_stayPrefix] using this

theorem aStay_injective : Function.Injective aStay := fun j j' h => by
  have := congrArg Fragment.nodeCount h
  simpa [aStay, nodeCount_stayPrefix] using this

theorem isNode_stayPrefix_succ (m : ℕ) (H : staySkeleton.Fragment ()) : (stayPrefix (m + 1)
    H).IsNode :=
  trivial

theorem isNode_aStay : ∀ j, (aStay j).IsNode
  | 0 => Fragment.isNode_ofProduction (G := staySkeleton) (R := ()) false
  | _ + 1 => trivial

/-- Grafting the same fragment at every hole of the chain of stays puts it below the chain. Here the
grammar is `R → ⟨R⟩ | a`. -/
theorem graft_headStay : ∀ (m : ℕ) (g : ∀ s : (headStay m).Hole, staySkeleton.Fragment
    ((headStay m).holeRule s)) (H : staySkeleton.Fragment ()), (∀ s, g s = H) →
      (headStay m).graft g = stayPrefix m H
  | 0, g, H, hg => hg PUnit.unit
  | m + 1, g, H, hg => by
      change Fragment.node (G := staySkeleton) true (fun T i => (headStay m).graft fun s =>
        g ⟨⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩, s⟩) = Fragment.node true _
      congr 1
      funext T i
      exact graft_headStay m _ H fun s => hg _

/-- **Inlining at the hole of the chain of stays puts the inlined fragment below the chain.** Here
the grammar is `R → ⟨R⟩ | a`. -/
theorem graftAt_headStay (m : ℕ) (i : (headStay m).Hole) (H : staySkeleton.Fragment ()) :
    (headStay m).graftAt i H = stayPrefix m H := by
  have := subsingleton_hole_headStay m
  refine graft_headStay m _ H fun s => ?_
  rw [Subsingleton.elim s i, Fragment.graftAtFun_self]

/-- **The system after `n` doubling steps**: the chain of `2^n` stays ending in a hole, and the
productions `a^{(k)}`, `k ≤ 2^n`. -/
def doubling (n : ℕ) : staySkeleton.FragmentSystem Set.univ where
  frags := {x | x.2 = headStay (2 ^ n) ∨ ∃ j < 2 ^ n, x.2 = aStay j}
  isNode := by
    rintro ⟨⟨⟩, F⟩ (h | ⟨j, -, h⟩)
    · obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = k + 1 :=
        ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
      change F = headStay (2 ^ n) at h
      rw [h, headStay, hk]
      trivial
    · change F = aStay j at h
      rw [h]
      exact isNode_aStay j
  holeRule_mem _ _ _ _ := Set.mem_univ _
  nonempty _ _ := ⟨aStay 0, Or.inr ⟨0, Nat.two_pow_pos n, rfl⟩⟩

theorem mem_doubling {n : ℕ} {F : staySkeleton.Fragment ()} :
    (⟨(), F⟩ : Σ R : Unit, staySkeleton.Fragment R) ∈ (doubling n).frags ↔
      F = headStay (2 ^ n) ∨ ∃ j < 2 ^ n, F = aStay j := Iff.rfl

/-- **No doubling step is needed for `G`**: the system after no step is `G`'s one-node system. Here
`G` is `R → ⟨R⟩ | a`. -/
theorem doubling_zero : (doubling 0).frags = (FragmentSystem.oneNode staySkeleton).frags := by
  ext ⟨⟨⟩, F⟩
  rw [mem_doubling]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨true, h⟩
    · obtain rfl : j = 0 := by simpa using hj
      exact ⟨false, h⟩
  · rintro ⟨b, hb⟩
    change F = Fragment.ofProduction b at hb
    cases b
    · exact Or.inr ⟨0, Nat.one_pos, hb⟩
    · exact Or.inl hb

/-- **Each doubling step is INLINE at the hole of the chain of stays.** Here the chain is that of
`2^n` stays in the system after `n` doubling steps of `R → ⟨R⟩ | a`. -/
theorem doubling_succ (n : ℕ) :
    (doubling (n + 1)).frags =
      ((doubling n).inlineAt (R := ⟨(), trivial⟩) ⟨headStay (2 ^ n), Or.inl rfl⟩
        (headHole (2 ^ n))).frags := by
  ext ⟨⟨⟩, F⟩
  rw [mem_doubling]
  simp only [FragmentSystem.inlineAt, FragmentSystem.graftsAt, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine Or.inr ⟨headStay (2 ^ n), Or.inl rfl, ?_⟩
      rw [graftAt_headStay]
      unfold headStay
      rw [stayPrefix_stayPrefix, hpow]
    · by_cases hj' : j < 2 ^ n
      · refine Or.inl ⟨Or.inr ⟨j, hj', rfl⟩, fun h => ?_⟩
        exact headStay_ne_aStay _ _ (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      · refine Or.inr ⟨aStay (j - 2 ^ n), Or.inr ⟨j - 2 ^ n, by omega, rfl⟩, ?_⟩
        rw [graftAt_headStay]
        unfold aStay
        rw [stayPrefix_stayPrefix, Nat.add_sub_cancel' (by omega)]
  · rintro (⟨h | ⟨j, hj, rfl⟩, hne⟩ | ⟨H, hH, he⟩)
    · change F = headStay (2 ^ n) at h
      exact absurd (by rw [h]) hne
    · exact Or.inr ⟨j, by omega, rfl⟩
    · have he' : F = (headStay (2 ^ n)).graftAt (headHole (2 ^ n)) H :=
        eq_of_heq (Sigma.mk.inj_iff.mp he).2
      rw [graftAt_headStay] at he'
      rcases hH with rfl | ⟨j, hj, rfl⟩
      · left
        rw [he']
        unfold headStay
        rw [stayPrefix_stayPrefix, hpow]
      · right
        refine ⟨2 ^ n + j, by omega, ?_⟩
        rw [he']
        unfold aStay
        rw [stayPrefix_stayPrefix]

/-- **The limit of the doubling steps is a rule with countably many productions** `R → a^{(k)}`, `k
≥ 1`: the stay chain is in no two consecutive systems, and every `a^{(k)}` is in every system from
some step on. -/
theorem liminf_doubling :
    FragmentSystem.liminf doubling = {x | ∃ j, x.2 = aStay j} := by
  ext ⟨⟨⟩, F⟩
  simp only [FragmentSystem.liminf, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, hN⟩
    rcases (mem_doubling.mp (hN N le_rfl)) with h | ⟨j, -, h⟩
    · exfalso
      rcases (mem_doubling.mp (hN (N + 1) (Nat.le_succ N))) with h' | ⟨j, -, h'⟩
      · have := headStay_injective (h.symm.trans h')
        have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self N)
        omega
      · exact headStay_ne_aStay _ _ (h.symm.trans h')
    · exact ⟨j, h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, fun n hn => mem_doubling.mpr (Or.inr ⟨j, (Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right (by norm_num) hn), rfl⟩)⟩

/-- **KEEP's share of `a^{(j+1)}`** is the product `Q(stay)^j·Q(a)` of the shares at its nodes. Here
`a^{(j+1)}` is `j` stays, then `a`, on `R → ⟨R⟩ | a`, and `Q` is any row function. -/
theorem mass_aStay (Q : ∀ R, staySkeleton.Production R → ℝ≥0∞) (j : ℕ) :
    (aStay j).mass Q = Q () true ^ j * Q () false := by
  rw [aStay, mass_stayPrefix]
  congr 1
  change Q () false * ∏ T ∈ (staySkeleton.mult () false).support, _ = _
  rw [mult_false, Finsupp.support_zero, Finset.prod_empty, mul_one]

/-- **The summed unit charge of `a^{(j+1)}`** is its number of nodes, `j + 1`. Here `a^{(j+1)}` is
`j` stays, then `a`, on `R → ⟨R⟩ | a`. -/
theorem charge_aStay (j : ℕ) : (aStay j).charge (fun _ _ => 1) = j + 1 := by
  rw [Fragment.charge_one, aStay, nodeCount_stayPrefix]
  change ((j + (1 + ∑ T ∈ (staySkeleton.mult () false).support, _) : ℕ) : ℝ≥0∞) = _
  rw [mult_false, Finsupp.support_zero, Finset.sum_empty]
  push_cast
  ring

/-- **The doubling limit is the rule `R → a^{(k)}` with countably many productions**: the limit
fragments are the `a^{(j+1)}`; each has mass `Q(stay)^j·Q(a)` under every row function and summed
unit charge `j + 1` (it carries `j` stays and `a`). -/
theorem doubling_limit_fragments :
    FragmentSystem.liminf doubling = {x | ∃ j, x.2 = aStay j} ∧
      (∀ (Q : ∀ R, staySkeleton.Production R → ℝ≥0∞) (j : ℕ),
        (aStay j).mass Q = Q () true ^ j * Q () false) ∧
      ∀ j : ℕ, (aStay j).charge (fun _ _ => 1) = j + 1 :=
  ⟨liminf_doubling, mass_aStay, charge_aStay⟩

/-! ### Solved charges -/

/-- The shares `(σ, 1 − σ)`: `σ` on the stay, `1 − σ` on `a`, a negative number being read as zero.
-/
def doublingShares (σ : ℝ) : ∀ R, staySkeleton.Production R → ℝ≥0∞ :=
  fun _ b => if b then ENNReal.ofReal σ else ENNReal.ofReal (1 - σ)

/-- **A solved charge of `R → ⟨R⟩ | a`** at the shares `(σ, 1 − σ)`, `0 < σ < 1`, and the unit
charge is `1/√(1 − σ)`. -/
theorem isSolvedCharge_staySkeleton {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    staySkeleton.IsSolvedCharge staySkeleton.unitCharge (doublingShares σ)
      (fun _ => ENNReal.ofReal (1 / √(1 - σ))) := by
  have hs : 0 < √(1 - σ) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : √(1 - σ) ^ 2 = 1 - σ := Real.sq_sqrt (by linarith)
  refine ⟨fun _ => ENNReal.ofReal_pos.mpr (by positivity), fun _ => ENNReal.ofReal_ne_top, ?_⟩
  funext R
  simp only [chargedPhiAtShares, OrderHom.coe_mk, tsum_fintype, Fintype.sum_bool,
    prodCharge, doublingShares, unitCharge, if_true, Bool.false_eq_true, if_false,
    Finsupp.support_zero, Finset.sum_empty, add_zero, ENNReal.coe_one]
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    Nat.cast_one, one_mul, div_one]
  rw [show (1 : ℝ≥0∞) + ENNReal.ofReal (1 / √(1 - σ)) = ENNReal.ofReal (1 + 1 / √(1 - σ)) by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one],
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by linarith), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  set s := √(1 - σ)
  have hσ : σ = 1 - s ^ 2 := by rw [hs2]; ring
  rw [hσ]
  field_simp
  rw [show s * (1 - s ^ 2) + (s + 1) * (1 - (1 - s ^ 2)) = s * (s + 1) by ring,
    div_self (by positivity)]

/-- **The limit system**: the fragments of the limit of the doubling steps. -/
def doublingLimit : staySkeleton.FragmentSystem Set.univ where
  frags := FragmentSystem.liminf doubling
  isNode x hx := by
    rw [liminf_doubling] at hx
    obtain ⟨j, hj⟩ := hx
    obtain ⟨⟨⟩, F⟩ := x
    change F = aStay j at hj
    rw [hj]
    exact isNode_aStay j
  holeRule_mem _ _ _ _ := Set.mem_univ _
  nonempty _ _ := ⟨aStay 0, by rw [liminf_doubling]; exact ⟨0, rfl⟩⟩

/-- The productions of the limit are the `a^{(j+1)}`, `j ∈ ℕ`. -/
def doublingLimitFragmentSetEquiv : ℕ ≃ doublingLimit.FragmentSet ⟨(), trivial⟩ :=
  Equiv.ofBijective (fun j => ⟨aStay j, by
      change _ ∈ FragmentSystem.liminf doubling
      rw [liminf_doubling]
      exact ⟨j, rfl⟩⟩)
    ⟨fun _ _ h => aStay_injective (congrArg Subtype.val h), fun F => by
      have hF : _ ∈ FragmentSystem.liminf doubling := F.2
      rw [liminf_doubling] at hF
      obtain ⟨j, hj⟩ := hF
      exact ⟨j, Subtype.ext hj.symm⟩⟩

/-- The value of the harmonic sum over the limit rule's productions:
`Σ_j σ^j(1 − σ)/(j + 1) = (1 − σ)(−ln(1 − σ))/σ`, for `0 < σ < 1`. -/
theorem hasSum_limitRow {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    HasSum (fun j : ℕ => σ ^ j * (1 - σ) / (j + 1)) ((1 - σ) * (-Real.log (1 - σ)) / σ) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := σ)
    (by rw [abs_of_pos hσ0]; exact hσ1)).mul_left ((1 - σ) / σ)
  have hf : (fun j : ℕ => σ ^ j * (1 - σ) / (j + 1)) =
      fun i : ℕ => (1 - σ) / σ * (σ ^ (i + 1) / (i + 1)) := by
    funext j
    rw [pow_succ]
    field_simp
  rw [hf, show (1 - σ) * -Real.log (1 - σ) / σ = (1 - σ) / σ * -Real.log (1 - σ) by ring]
  exact h

/-- **The solved charge of KEEP's limit**: on the limit rule of the doubling steps of `R → ⟨R⟩ | a`,
at the products of the shares `(σ, 1 − σ)` and the summed unit charge, the solved charge is exactly
`σ/((1 − σ)(−ln(1 − σ)))`, for `0 < σ < 1`. -/
theorem isSolvedCharge_doublingLimit_iff {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (y : ↥(Set.univ : Set Unit) → ℝ≥0∞) :
    (fragmentSkeleton doublingLimit).IsSolvedCharge
        (fragmentCharge staySkeleton.unitCharge doublingLimit)
        (fragmentRows (doublingShares σ) doublingLimit) y ↔
      y = fun _ => ENNReal.ofReal (σ / ((1 - σ) * (-Real.log (1 - σ)))) := by
  have hL : 0 < -Real.log (1 - σ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  -- the charged operator is the constant `c`
  have hΦ : ∀ x, (fragmentSkeleton doublingLimit).chargedPhiAtShares
      (fragmentCharge staySkeleton.unitCharge doublingLimit)
      (fragmentRows (doublingShares σ) doublingLimit) x =
        fun _ => ENNReal.ofReal (σ / ((1 - σ) * (-Real.log (1 - σ)))) := by
    intro x
    funext R
    obtain ⟨⟨⟩, hR⟩ := R
    change (∑' p : doublingLimit.FragmentSet ⟨(), trivial⟩, fragmentRows (doublingShares σ)
        doublingLimit
      ⟨(), trivial⟩ p / (fragmentSkeleton doublingLimit).prodCharge
        (fragmentCharge staySkeleton.unitCharge doublingLimit) x p)⁻¹ = _
    rw [← doublingLimitFragmentSetEquiv.tsum_eq]
    have hterm : ∀ j : ℕ, fragmentRows (doublingShares σ) doublingLimit ⟨(), trivial⟩
        (doublingLimitFragmentSetEquiv j) / (fragmentSkeleton doublingLimit).prodCharge
          (fragmentCharge staySkeleton.unitCharge doublingLimit) x (doublingLimitFragmentSetEquiv j)
              =
        ENNReal.ofReal (σ ^ j * (1 - σ) / (j + 1)) := by
      intro j
      have hb : ((fragmentSkeleton doublingLimit).mult ⟨(), trivial⟩
          (doublingLimitFragmentSetEquiv j)).support = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [Finsupp.mem_support_iff, fragmentSkeleton_mult_apply] at hS
        exact hS
          (by rw [show (doublingLimitFragmentSetEquiv j).1 = aStay j from rfl, holes_aStay]; rfl)
      rw [prodCharge, hb, Finset.sum_empty, add_zero, coe_fragmentCharge]
      change (aStay j).mass (doublingShares σ) / (aStay j).charge (fun _ _ => 1) = _
      rw [mass_aStay, charge_aStay]
      simp only [doublingShares, if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_pow hσ0.le, ← ENNReal.ofReal_mul (by positivity),
        show ((j : ℝ≥0∞) + 1) = ENNReal.ofReal (j + 1) by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one],
        ← ENNReal.ofReal_div_of_pos (by positivity)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by
        have : 0 ≤ 1 - σ := by linarith
        positivity) (hasSum_limitRow hσ0 hσ1).summable,
      (hasSum_limitRow hσ0 hσ1).tsum_eq, ← ENNReal.ofReal_inv_of_pos (by
        have : 0 < 1 - σ := by linarith
        positivity)]
    congr 1
    field_simp
  constructor
  · intro h
    rw [← h.fixed, hΦ]
  · rintro rfl
    refine ⟨fun _ => ENNReal.ofReal_pos.mpr ?_, fun _ => ENNReal.ofReal_ne_top, hΦ _⟩
    have : 0 < 1 - σ := by linarith
    positivity

/-- **KEEP's limit moves the solved charge** at `σ = 3/5`: `1/√(2/5) = √(5/2) < 3/(2 ln(5/2))`, the
solved charge of `R → ⟨R⟩ | a` against that of the limit rule at KEEP's shares. -/
theorem solvedCharge_lt_limit :
    1 / √(1 - 3 / 5 : ℝ) < (3 / 5) / ((1 - 3 / 5) * (-Real.log (1 - 3 / 5))) := by
  have hL : -Real.log (1 - 3 / 5 : ℝ) = Real.log 2 + Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_inv]
    norm_num
  have h2 := Real.log_two_lt_d9
  have h54 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  have hpos : 0 < Real.log 2 + Real.log (5 / 4) :=
    add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hsq : √(1 - 3 / 5 : ℝ) = √(2 / 5) := by norm_num
  have hs : (0.6324 : ℝ) < √(2 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [hL, hsq, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by positivity)]
  nlinarith [hs, h2, h54, hpos]

end DoublingLimitWitness

end CountableSkeleton

end PricedGrammars

end
