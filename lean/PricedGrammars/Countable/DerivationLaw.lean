/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Derivations
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Topology.PiTsum

/-!
# The mass of a finite derivation and the tree total as a total mass

For a row function `Q` on a countable skeleton (for a law, its rows), the *mass* of a finite
derivation is the product of the row values `Q(p_u|R_u)` at its nodes. This module proves the
one-step recursion of the masses (split at the root production, the sub-derivations independent)
and identifies the tree total `q` of the tree system with the total mass of the finite
derivations, and the iterate `T_Q^n(0)` with the total mass of those of height at most `n`. Where
the total mass from a rule is one, the masses form a probability mass function on the derivations
from that rule.

## Main definitions

* `CountableSkeleton.derivationEquiv` — a derivation is its root production with one
  sub-derivation per reference.
* `CountableSkeleton.childrenEquiv` — the children of a node, indexed by the finite type of its
  references.
* `CountableSkeleton.derivMass` — the mass of a finite derivation under a row function.
* `CountableSkeleton.derivPMF` — the law of the derivation from a rule whose total mass is one.

## Main results

* `CountableSkeleton.tsum_derivation_eq` — a series over the derivations from `R` splits at the
  root production into series over the children, indexed by its references; no hypothesis.
* `CountableSkeleton.tsum_derivMass_eq_generatingMap` — the one-step recursion: the total mass
  vector is a fixed point of the tree system; any row function.
* `CountableSkeleton.tsum_ite_height_le_derivMass` — the mass of the derivations of height at most
  `n` is `T_Q^n(0)`; any row function.
* `CountableSkeleton.tsum_derivMass` — **the tree total is the total mass**:
  `q(R) = Σ_τ mass(τ)`; any row function.
* `CountableSkeleton.extinctionVector_apply_eq_iSup` — `q(R) = sup_n T_Q^n(0)(R)`; any row
  function.
* `CountableSkeleton.tsum_derivMass_le_one` — for a law the total mass is at most one.
* `CountableSkeleton.tsum_derivMass_le_one_of_tsum_le_one` — the same for a row function whose rows
  have sums of at most one.
* `CountableSkeleton.tsum_rows_mul_refCount_sq_le` — at rows that finish, the second moment of
  the size of the derivation is at least the second moment of the number of references of the
  root production.
* `CountableSkeleton.extinctionVector_eq_zero_of_closed` — `q` vanishes on a set of rules in which
  every production of positive mass of a rule of the set references a rule of the set; any row
  function.

## Modeling decisions

* **Row functions.** The mass reads a row function `Q : ∀ R, Production R → [0, ∞]`, as the tree
  system and the mean matrix do; a law enters through `ProperLaw.rows`. The identities between
  masses and the tree system hold for every row function; the bounds by one ask for a law, or for
  rows with sums of at most one.
* **Only finite derivations.** `CountableSkeleton.Derivation` holds finite trees only, so the
  total mass is the mass of the finite derivations; for a law it is the probability that the
  derivation finishes, and `1 - q(R)` is the mass that is not carried by any finite derivation.
  No law on infinite derivations is built.
* **References.** A node applying `p` has one child per reference, the references of `p` being the
  pairs `(S, i)` with `S` in the support of the reference multiset and `i < c_p(S)`, a finite type.
  Indexing the children by references turns the series over the children into a series over a finite
  product, which factors (`ENNReal.tsum_pi_prod`).
* **The law of a derivation is defined only where it is one.** `derivPMF` takes the hypothesis
  `q(R) = 1`; nothing is defined off it.

## Scope

* No measure or law on infinite derivations is defined; where `q(R) < 1` the masses are a
  sub-probability and no conditioning is done here.
* The expected node sums and the finishing criterion are in
  `PricedGrammars/Countable/Finishing.lean`; the bridge to the multitype branching process is in
  `PricedGrammars/Countable/BranchingProcess.lean`.

## Tags

countable skeleton, derivation, mass, tree total, extinction probability, tree system,
fixed-point equation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The one-step unfolding of the derivations**: a derivation from `R` is a production `p` of
`R` with, for every rule `S`, one sub-derivation from `S` at each of the `c_p(S)` references. -/
def derivationEquiv (R : V) :
    G.Derivation R ≃ Σ p : G.Production R, ∀ S, Fin (G.mult R p S) → G.Derivation S where
  toFun τ := match τ with
    | .node p ch => ⟨p, ch⟩
  invFun x := .node x.1 x.2
  left_inv τ := by cases τ; rfl
  right_inv _ := rfl

open Classical in
/-- **The children of a node indexed by references**: the references of `p` are the pairs `(S, i)`
with `S` in the support of the reference multiset and `i < c_p(S)`, a finite type. -/
def childrenEquiv {R : V} (p : G.Production R) :
    (∀ S, Fin (G.mult R p S) → G.Derivation S) ≃
      (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1) where
  toFun ch x := ch x.1 x.2
  invFun c S i := if h : S ∈ (G.mult R p).support then c ⟨⟨S, h⟩, i⟩ else
    absurd (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))) h
  left_inv ch := by
    funext S i
    have h : S ∈ (G.mult R p).support :=
      Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.2))
    exact dif_pos h
  right_inv c := by
    funext x
    obtain ⟨⟨S, h⟩, i⟩ := x
    exact dif_pos h

/-- **The mass of a finite derivation** under a row function `Q`: the product of `Q(p_u|R_u)` over
its nodes, in `[0, ∞]`. -/
def derivMass (Q : ∀ R, G.Production R → ℝ≥0∞) : ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | _, .node p ch => Q _ p * ∏ S ∈ (G.mult _ p).support, ∏ i, derivMass Q (ch S i)

variable {G}

/-- Unfolding the mass at a node. -/
theorem derivMass_node (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    G.derivMass Q (.node p ch) =
      Q R p * ∏ S ∈ (G.mult R p).support, ∏ i, G.derivMass Q (ch S i) := rfl

/-- A derivation of positive mass has children of positive mass. -/
theorem derivMass_child_ne_zero {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V} {p : G.Production R}
    {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S} (h : G.derivMass Q (.node p ch) ≠ 0) {S : V}
    (hS : S ∈ (G.mult R p).support) (i : Fin (G.mult R p S)) : G.derivMass Q (ch S i) ≠ 0 := by
  rw [derivMass_node] at h
  exact Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) S hS) i
    (Finset.mem_univ i)

/-! ### References -/

/-- A product over the references of a production of a function of the rule referenced is the
product of the powers `g(S)^{c_p(S)}` over the reference multiset. -/
theorem prod_ref {R : V} (p : G.Production R) (g : V → ℝ≥0∞) :
    ∏ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), g x.1.1 =
      (G.mult R p).prod fun S k => g S ^ k := by
  rw [Fintype.prod_sigma, Finsupp.prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort (G.mult R p).support fun S => g S ^ G.mult R p S

/-- A sum over the references of a production of a function of the rule referenced is
`Σ_S c_p(S)·g(S)` over the reference multiset. -/
theorem sum_ref {R : V} (p : G.Production R) (g : V → ℝ≥0∞) :
    ∑ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), g x.1.1 =
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * g S := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_coe_sort (G.mult R p).support fun S => (G.mult R p S : ℝ≥0∞) * g S

/-- The mass at a node, written over the references. -/
theorem derivMass_node_eq_prod_ref (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    G.derivMass Q (.node p ch) = Q R p * ∏ x, G.derivMass Q (G.childrenEquiv p ch x) := by
  rw [derivMass_node, Fintype.prod_sigma, ← Finset.prod_coe_sort]
  rfl

/-- A derivation from a node has height at most `n + 1` exactly when every child has height at
most `n`. -/
theorem height_node_le_succ_iff {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (n : ℕ) :
    (Derivation.node p ch).height ≤ n + 1 ↔ ∀ x, (G.childrenEquiv p ch x).height ≤ n := by
  rw [Derivation.height_node, Nat.add_le_add_iff_right, Finset.sup_le_iff]
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · rintro h ⟨⟨S, hS⟩, i⟩
    exact h S hS i
  · intro h S hS i
    exact h ⟨⟨S, hS⟩, i⟩

/-! ### The root split -/

/-- **The root split of a series over derivations**: the derivations from `R` are the root
production with the children indexed by its references. -/
theorem tsum_derivation_eq (R : V) (f : G.Derivation R → ℝ≥0∞) :
    ∑' τ, f τ = ∑' p : G.Production R,
      ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
        f (.node p ((G.childrenEquiv p).symm c)) := by
  rw [← (G.derivationEquiv R).symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun p => ?_
  exact ((G.childrenEquiv p).symm.tsum_eq (fun ch => f (.node p ch))).symm

/-- **The factorisation over references**: a series over the children, indexed by the references, of
a product of per-child terms is the product over the reference multiset of the powers of the
per-rule series. -/
theorem tsum_prod_ref {R : V} (p : G.Production R) (g : ∀ S, G.Derivation S → ℝ≥0∞) :
    ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
        ∏ x, g x.1.1 (c x) =
      (G.mult R p).prod fun S k => (∑' τ, g S τ) ^ k := by
  exact (ENNReal.tsum_pi_prod
    (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
    (fun x τ => g x.1.1 τ)).trans (prod_ref p fun S => ∑' τ, g S τ)

/-- A series over the derivations from a rule is the supremum of its truncations to the
derivations of height at most `n`. -/
theorem tsum_eq_iSup_tsum_ite_height_le {R : V} (f : G.Derivation R → ℝ≥0∞) :
    ∑' τ, f τ = ⨆ n : ℕ, ∑' τ, if τ.height ≤ n then f τ else 0 := by
  rw [← ENNReal.tsum_iSup_of_monotone fun τ => ?_]
  · refine tsum_congr fun τ => le_antisymm ?_ (iSup_le fun n => ?_)
    · exact le_iSup_of_le τ.height (if_pos le_rfl).ge
    · split_ifs <;> simp
  · intro m n hmn
    dsimp only
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega

/-! ### The one-step recursion and the tree total -/

/-- **The one-step recursion of the masses**: the total mass vector `m(R) = Σ_τ mass(τ)` solves
the tree system, `m = T_Q(m)`; any row function. -/
theorem tsum_derivMass_eq_generatingMap (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q τ =
      G.generatingMap Q (fun S => ∑' τ : G.Derivation S, G.derivMass Q τ) R := by
  rw [tsum_derivation_eq, generatingMap_apply]
  refine tsum_congr fun p => ?_
  simp only [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
  rw [ENNReal.tsum_mul_left, tsum_prod_ref p fun S τ => G.derivMass Q τ]

/-- **The height-truncated mass is the iterate of the tree system from zero**: the mass of the
derivations from `R` of height at most `n` is `T_Q^n(0)(R)`; any row function. -/
theorem tsum_ite_height_le_derivMass (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) :
    ∑' τ : G.Derivation R, (if τ.height ≤ n then G.derivMass Q τ else 0) =
      (G.generatingMap Q)^[n] 0 R := by
  induction n generalizing R with
  | zero =>
    simp only [Function.iterate_zero, id, Pi.zero_apply]
    exact ENNReal.tsum_eq_zero.mpr fun τ =>
      if_neg (Nat.not_le.mpr τ.one_le_height)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← funext ih, tsum_derivation_eq, generatingMap_apply]
    refine tsum_congr fun p => ?_
    have hterm : ∀ c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
        G.Derivation x.1.1),
        (if (Derivation.node p ((G.childrenEquiv p).symm c)).height ≤ n + 1 then
          G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) else 0) =
        Q R p * ∏ x, (if (c x).height ≤ n then G.derivMass Q (c x) else 0) := by
      intro c
      rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
      by_cases h : ∀ x, (c x).height ≤ n
      · rw [if_pos ((height_node_le_succ_iff p _ n).mpr (by simpa using h))]
        exact congrArg _ (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
      · obtain ⟨x, hx⟩ := not_forall.mp h
        rw [if_neg fun hle => hx (by simpa using (height_node_le_succ_iff p _ n).mp hle x),
          Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), mul_zero]
    simp only [hterm]
    rw [ENNReal.tsum_mul_left,
      tsum_prod_ref p fun S τ => if τ.height ≤ n then G.derivMass Q τ else 0]

/-- The iterates of the tree system from zero lie below its least fixed point. -/
theorem iterate_generatingMap_zero_le (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) :
    (G.generatingMap Q)^[n] 0 ≤ G.extinctionVector Q := by
  induction n with
  | zero => exact fun _ => zero_le
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← generatingMap_extinctionVector Q]
    exact (G.generatingMap Q).monotone ih

/-- **The tree total is the total mass of the finite derivations**:
`q(R) = Σ_τ mass(τ)`, for every row function `Q` and every rule. -/
theorem tsum_derivMass (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q τ = G.extinctionVector Q R := by
  refine le_antisymm ?_ ?_
  · rw [tsum_eq_iSup_tsum_ite_height_le]
    refine iSup_le fun n => ?_
    rw [tsum_ite_height_le_derivMass]
    exact iterate_generatingMap_zero_le Q n R
  · refine extinctionVector_le_of_generatingMap_le (s := fun S => ∑' τ, G.derivMass Q τ)
      (fun S => (tsum_derivMass_eq_generatingMap Q S).ge) R

/-- **The tree total is the supremum of the iterates** of the tree system from zero; any
row function. -/
theorem extinctionVector_apply_eq_iSup (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.extinctionVector Q R = ⨆ n : ℕ, (G.generatingMap Q)^[n] 0 R := by
  rw [← tsum_derivMass, tsum_eq_iSup_tsum_ite_height_le]
  simp only [tsum_ite_height_le_derivMass]

/-- **The finishing probability vanishes on a set of rules whose productions all refer back to it**:
if every production of positive mass of a rule of `N` references a rule of `N`, then `q = 0` on `N`.
-/
theorem extinctionVector_eq_zero_of_closed {V : Type*} {G : CountableSkeleton V}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {N : Set V}
    (hN : ∀ R ∈ N, ∀ p, Q R p ≠ 0 → ∃ S ∈ N, G.mult R p S ≠ 0) {R : V} (hR : R ∈ N) :
    G.extinctionVector Q R = 0 := by
  rw [extinctionVector_apply_eq_iSup, ENNReal.iSup_eq_zero]
  intro n
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', generatingMap_apply, ENNReal.tsum_eq_zero]
    intro p
    by_cases hp : Q R p = 0
    · rw [hp, zero_mul]
    obtain ⟨S, hS, hm⟩ := hN R hR p hp
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)
      (by rw [ih hS]; exact zero_pow hm), mul_zero]

/-- **For a law, the finite derivations from a rule carry total mass at most one.** -/
theorem tsum_derivMass_le_one (Q : G.ProperLaw) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ ≤ 1 := by
  rw [tsum_derivMass]
  exact extinctionVector_le_one Q R

/-- The masses of the derivations from a rule sum to at most one under a row function whose rows
have sums of at most one. -/
theorem tsum_derivMass_le_one_of_tsum_le_one {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hQ : ∀ R, ∑' p, Q R p ≤ 1) (R : V) : ∑' τ : G.Derivation R, G.derivMass Q τ ≤ 1 := by
  rw [tsum_derivMass]
  refine extinctionVector_le_of_generatingMap_le (s := fun _ => 1) (fun T => ?_) R
  rw [generatingMap_apply]
  simpa [Finsupp.prod] using hQ T

/-! ### The law of a derivation where the total mass is one -/

variable (G) in
/-- **The law of the derivation from `R`** under a row function whose tree total is one at
`R`: the masses of the finite derivations from `R`, a probability mass function. -/
def derivPMF (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (h : G.extinctionVector Q R = 1) :
    PMF (G.Derivation R) :=
  ⟨fun τ => G.derivMass Q τ, by
    rw [← h, ← tsum_derivMass]
    exact ENNReal.summable.hasSum⟩

/-- The law of the derivation assigns each derivation its mass. Here the tree total of the row
function is one at the start rule. -/
@[simp]
theorem derivPMF_apply (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (h : G.extinctionVector Q R = 1) (τ : G.Derivation R) :
    G.derivPMF Q h τ = G.derivMass Q τ := rfl

/-! ### The size against the number of references at the root -/

/-- **The size dominates the number of references at the root**: at rows that finish, the second
moment of the size of the derivation from `R` is at least the second moment, under the row at `R`,
of the number of references of the production. -/
theorem tsum_rows_mul_refCount_sq_le {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : G.IsFinishing Q)
    (R : V) :
    ∑' p, Q R p * (G.refCount p : ℝ≥0∞) ^ 2 ≤
      ∑' τ : G.Derivation R, G.derivMass Q τ * (τ.nodeCount : ℝ≥0∞) ^ 2 := by
  rw [tsum_derivation_eq R]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hone : ∀ S, ∑' τ : G.Derivation S, G.derivMass Q τ = 1 := fun S => by
    rw [tsum_derivMass, hQ]
    rfl
  have href : ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
      G.Derivation x.1.1), ∏ x, G.derivMass Q (c x) = 1 := by
    rw [tsum_prod_ref p fun S τ => G.derivMass Q τ]
    simp [hone, Finsupp.prod]
  calc Q R p * (G.refCount p : ℝ≥0∞) ^ 2
      = ∑' c : (∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1),
          Q R p * (∏ x, G.derivMass Q (c x)) * (G.refCount p : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, href, mul_one]
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
        gcongr
        rw [Derivation.nodeCount_node, refCount, Finsupp.degree]
        refine le_add_left (Finset.sum_le_sum fun S _ => ?_)
        calc G.mult R p S = ∑ _i : Fin (G.mult R p S), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => Derivation.one_le_nodeCount _

end CountableSkeleton

end PricedGrammars

end
