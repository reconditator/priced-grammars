/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.Order.LeastFixedPointIterates

/-!
# The tree system of a law on a countable skeleton: finishing and the conditioned law

For a row function `Q` the *tree system* is the map
`T_Q(s)(R) = Σ_{p ∈ out(R)} Q(p|R)·Π_S s(S)^{c_p(S)}` on `[0, ∞]^V`; the *tree total* `q` is its
least fixed point. For a law, `T_Q(𝟙) = 𝟙`, so `q ≤ 𝟙` and `q` is the least solution of the tree
system in `[0, 1]^V` (for a law, `q(R)` is the probability that a derivation from `R` finishes,
`CountableSkeleton.tsum_derivMass`). Where `q > 0`, the *conditioned law*
`Q_fin(p|R) = Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)` is a law. At a share profile, the *root-choice law* is
the law whose rows are the shares themselves; its finishing probabilities are `q^sp`.

## Main definitions

* `CountableSkeleton.generatingMap` — the tree system `T_Q`, an order homomorphism of `[0, ∞]^V`.
* `CountableSkeleton.extinctionVector` — the tree total `q`, the least fixed point of `T_Q`.
* `CountableSkeleton.IsFinishing` — (Fin): `q ≡ 1`.
* `CountableSkeleton.extinctionDualRows` — the rows `Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)`.
* `CountableSkeleton.ProperLaw.conditionedLaw` — the conditioned law `Q_fin`, at a law whose
  finishing probabilities are positive at every rule.
* `CountableSkeleton.IsShareProfile.rootChoiceLaw` — the root-choice law of a share profile.

## Main results

* `CountableSkeleton.generatingMap_extinctionVector`,
  `CountableSkeleton.extinctionVector_le_of_generatingMap_le` — `q` is a fixed point and lies below
  every supersolution `T_Q(s) ≤ s` in `[0, ∞]^V`; no hypothesis.
* `CountableSkeleton.extinctionVector_le_one`, `CountableSkeleton.isLeast_extinctionVector` — for
  a law, `q ≤ 𝟙` and `q` is the least fixed point of `T_Q` in `[0, 1]^V`.
* `CountableSkeleton.one_sub_iterate_generatingMap_zero_succ_le` — for a law, the union bound for
  `1 − T_Q^{N+1}(0)(R)` over the productions of `R` and their references.
* `CountableSkeleton.tsum_extinctionDualRows` — at a rule where `q` is positive and finite, the
  conditioned rows sum to one.
* `CountableSkeleton.IsShareProfile.rootChoiceLaw_rows` — the rows of the root-choice law are the
  shares.
* `CountableSkeleton.extinctionVector_eq_zero_of_mult_ne_zero` — a row function under which every
  production of positive mass has a reference has tree total `0`.

## Modeling decisions

* **The carrier `[0, ∞]^V`.** The tree system acts on `V → ℝ≥0∞`, a complete lattice on which it
  is monotone with no hypothesis, so `q` is `OrderHom.lfp` with no side condition; for a law the
  constant `𝟙` is a fixed point, so `q` lies in `[0, 1]^V` and is also the least fixed point
  there. A carrier `V → unitInterval` would need the law's properness to define the map at all.
* **The product over the references.** `Π_S s(S)^{c_p(S)}` is the finitely supported product
  `Finsupp.prod` of the reference multiset, with `0 ^ 0 = 1`.
* **Total definitions.** `extinctionDualRows` is defined at every rule (with `[0, ∞]` division);
  it is a probability row where `q` is positive and finite. The conditioned law carries positivity
  of `q` at every rule as a hypothesis.
* **The root-choice law is read, never installed.** Its rows are the shares of a profile, read as
  a law; no row is edited.

## Scope

The tree total is not identified here with the probability that a derivation finishes
(no derivation law is built), and no finishing criterion (finite expected size, a floor) is
proved. The generation sizes, local survival and the unfinished mass at a core rule set are not
defined.

## Tags

countable skeleton, tree system, generating function, tree total, extinction, conditioned
law, Harris dual, root-choice law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The tree system** `T_Q(s)(R) = Σ_{p ∈ out(R)} Q(p|R)·Π_S s(S)^{c_p(S)}` of a row function
`Q`, a monotone map of `[0, ∞]^V`. -/
def generatingMap (Q : ∀ R, G.Production R → ℝ≥0∞) : (V → ℝ≥0∞) →o (V → ℝ≥0∞) where
  toFun s R := ∑' p, Q R p * (G.mult R p).prod fun S k => s S ^ k
  monotone' := fun _ _ hst R =>
    ENNReal.tsum_le_tsum fun p => by
      simp only [Finsupp.prod]
      gcongr
      exact hst _

/-- **The tree total** `q` of a row function: the least fixed point of its tree system in
`[0, ∞]^V`; for a law, the least solution in `[0, 1]^V` (`isLeast_extinctionVector`). -/
def extinctionVector (Q : ∀ R, G.Production R → ℝ≥0∞) : V → ℝ≥0∞ :=
  OrderHom.lfp (G.generatingMap Q)

/-- A row function is **finishing** (Fin) when its tree total is `1` at every rule. -/
def IsFinishing (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  G.extinctionVector Q = 1

/-- **The conditioned rows** `Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)`, with `q` the tree total of `Q`:
a probability row at every rule where `q` is positive and finite
(`tsum_extinctionDualRows`). The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`. -/
def extinctionDualRows (Q : ∀ R, G.Production R → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => Q R p * ((G.mult R p).prod fun S k => G.extinctionVector Q S ^ k) /
    G.extinctionVector Q R

variable {G}

theorem generatingMap_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V → ℝ≥0∞) (R : V) :
    G.generatingMap Q s R = ∑' p, Q R p * (G.mult R p).prod fun S k => s S ^ k := rfl

theorem extinctionDualRows_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.extinctionDualRows Q R p =
      Q R p * ((G.mult R p).prod fun S k => G.extinctionVector Q S ^ k) /
        G.extinctionVector Q R := rfl

/-- The tree total is a fixed point of the tree system. -/
theorem generatingMap_extinctionVector (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.generatingMap Q (G.extinctionVector Q) = G.extinctionVector Q :=
  OrderHom.map_lfp _

/-- **The tree total lies below every supersolution** of the tree system in `[0, ∞]^V`. -/
theorem extinctionVector_le_of_generatingMap_le {Q : ∀ R, G.Production R → ℝ≥0∞}
    {s : V → ℝ≥0∞} (hs : G.generatingMap Q s ≤ s) : G.extinctionVector Q ≤ s :=
  OrderHom.lfp_le _ hs

/-- For a law, the constant `𝟙` is a fixed point of the tree system. -/
theorem generatingMap_one (Q : G.ProperLaw) : G.generatingMap Q.rows 1 = 1 := by
  funext R
  simp only [generatingMap_apply, Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one,
    mul_one]
  exact Q.tsum_rows R

/-- **For a law, the finishing probabilities are at most one** at every rule. -/
theorem extinctionVector_le_one (Q : G.ProperLaw) : G.extinctionVector Q.rows ≤ 1 :=
  extinctionVector_le_of_generatingMap_le (generatingMap_one Q).le

/-- **For a law, the finishing probabilities are the least solution of the tree system in `[0,
1]^V`.** -/
theorem isLeast_extinctionVector (Q : G.ProperLaw) :
    IsLeast {s | s ≤ 1 ∧ G.generatingMap Q.rows s = s} (G.extinctionVector Q.rows) :=
  ⟨⟨extinctionVector_le_one Q, generatingMap_extinctionVector _⟩,
    fun _ hs => extinctionVector_le_of_generatingMap_le hs.2.le⟩

/-- For a law, the finishing probabilities are finite at every rule. -/
theorem extinctionVector_ne_top (Q : G.ProperLaw) (R : V) : G.extinctionVector Q.rows R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)

/-- **The union bound for the survival after one more generation**: for a law, the probability
`1 - T^{N+1}(0)(R)`, `T` the tree system, is at most the mean over the productions `p` of `R` of
`min 1 (Σ_S c_p(S) (1 - T^N(0)(S)))`. -/
theorem one_sub_iterate_generatingMap_zero_succ_le (Q : G.ProperLaw) (N : ℕ) (R : V) :
    1 - (G.generatingMap Q.rows)^[N + 1] 0 R ≤
      ∑' p, Q.rows R p *
        min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * (1 - (G.generatingMap Q.rows)^[N] 0 S)) := by
  set t : ℕ → V → ℝ≥0∞ := fun N => (G.generatingMap Q.rows)^[N] 0 with htdef
  have hq1 : G.extinctionVector Q.rows ≤ 1 := extinctionVector_le_one Q
  have htq : ∀ N, t N ≤ G.extinctionVector Q.rows :=
    OrderHom.iterate_bot_le_lfp (G.generatingMap Q.rows)
  refine tsub_le_iff_left.mpr ?_
  have ht' : t (N + 1) R = ∑' p, Q.rows R p * (G.mult R p).prod fun S k => t N S ^ k := by
    simp only [htdef, Function.iterate_succ_apply']
    rfl
  change 1 ≤ t (N + 1) R + _
  rw [ht', ← ENNReal.tsum_add]
  refine le_trans (Q.tsum_rows R).ge (ENNReal.tsum_le_tsum fun p => ?_)
  rw [← mul_add]
  refine le_mul_of_one_le_right' ?_
  rcases le_total (∑' S, (G.mult R p S : ℝ≥0∞) * (1 - t N S)) 1 with h | h
  · rw [min_eq_right h]
    exact Finsupp.one_le_prod_pow_add_tsum _ ((htq N).trans hq1)
  · rw [min_eq_left h]
    exact le_add_self

/-- **The conditioned rows are a probability row** at a rule where the tree total is
positive and finite. -/
theorem tsum_extinctionDualRows {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h0 : G.extinctionVector Q R ≠ 0) (htop : G.extinctionVector Q R ≠ ⊤) :
    ∑' p, G.extinctionDualRows Q R p = 1 := by
  simp only [extinctionDualRows_apply, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  have h := congrFun (generatingMap_extinctionVector Q) R
  rw [generatingMap_apply] at h
  rw [h, ENNReal.mul_inv_cancel h0 htop]

/-- **The conditioned law** `Q_fin(p|R) = Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)` of a law whose finishing
probabilities `q` are positive at every rule. -/
def ProperLaw.conditionedLaw (Q : G.ProperLaw) (hq : ∀ R, 0 < G.extinctionVector Q.rows R) :
    G.ProperLaw where
  productionLaw R := ⟨G.extinctionDualRows Q.rows R, ENNReal.summable.hasSum_iff.mpr
    (tsum_extinctionDualRows (hq R).ne' (extinctionVector_ne_top Q R))⟩

/-- The rows of the conditioned law of a law `Q` are the conditioned rows of `Q`. Here the finishing
probabilities of `Q` are positive at every rule. -/
@[simp]
theorem ProperLaw.conditionedLaw_rows (Q : G.ProperLaw)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) :
    (Q.conditionedLaw hq).rows = G.extinctionDualRows Q.rows := rfl

/-! ### The root-choice law of a share profile -/

/-- **The root-choice law** of a share profile `sp`: the law whose row at every rule is the
profile's row itself, read as a law and never installed. Its finishing probabilities are
`G.extinctionVector sp`. -/
def IsShareProfile.rootChoiceLaw {m : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsShareProfile m) :
    G.ProperLaw where
  productionLaw := h.toPMF

/-- The rows of the root-choice law of a share profile are its shares. -/
@[simp]
theorem IsShareProfile.rootChoiceLaw_rows {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsShareProfile m) : h.rootChoiceLaw.rows = m := rfl

/-- The root-choice law of a share profile is strictly positive. -/
theorem IsShareProfile.isPositiveLaw_rootChoiceLaw {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsShareProfile m) : IsPositiveLaw h.rootChoiceLaw :=
  fun R p => (h.1 R p).1

/-- A row function under which every production of positive mass has a reference has the zero
tree total. -/
theorem extinctionVector_eq_zero_of_mult_ne_zero {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : ∀ R p, Q R p ≠ 0 → G.mult R p ≠ 0) : G.extinctionVector Q = 0 := by
  refine le_antisymm (OrderHom.lfp_le _ fun R => ?_) bot_le
  rw [generatingMap_apply]
  refine le_of_eq (ENNReal.tsum_eq_zero.2 fun p => ?_)
  by_cases hq : Q R p = 0
  · simp [hq]
  · obtain ⟨S, hS⟩ := Finsupp.support_nonempty_iff.2 (h R p hq)
    rw [Finsupp.prod, Finset.prod_eq_zero hS (zero_pow (Finsupp.mem_support_iff.1 hS)),
      mul_zero]

end CountableSkeleton

end PricedGrammars

end
