/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedAtShares
public import PricedGrammars.ChargedOperator.Schedules
public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Pricing.ShareSubnormalized
public import PricedGrammars.Skeleton.DepthDecreasingProduction
public import PricedGrammars.Skeleton.PositiveCharge
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.ChargedOperator.SubsolutionFloor

/-!
# The solve layer of the charged operator at shares

`PricedGrammars.ChargedOperator.ChargedAtShares` defines the operator
`Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` at an arbitrary charge `γ` and unnormalised share vector
`m`, with production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)` (`Skeleton.prodCharge`). This file
names the objects a solver built on that operator talks about, at a general charge and general
shares: the predicates for unnormalised shares and share vectors, the scheduled iteration from an
arbitrary start, the stopping rule, super- and subsolutions, fixed points, the from-zero solve,
the structural bound along the witness productions, the tangent map, the solver Jacobian and the
real spectral radius.

## Main definitions

* `Skeleton.IsUnnormalizedShares`, `Skeleton.IsShareVector`, `Skeleton.IsClosedShare`
  — positive unnormalised shares; positive shares summing to the out-degree;
  nonnegative shares summing to the out-degree (support: the `Skeleton.supportMask`).
* `Skeleton.IsClosedShare.support`, `Skeleton.IsShareVector.support` — the support of a closed
  share vector and of a share vector as a kept set (`Skeleton.KeptSet`).
* `Skeleton.chargedIter` — the scheduled iteration of `Φ_{γ,m}` from a start `x₀`.
* `Skeleton.IsStopWindow`, `Skeleton.StopsAt`, `Skeleton.Halts` — the
  stopping rule at a tolerance `ε`.
* `Skeleton.IsSupersolution`, `Skeleton.IsSubsolution` — the one-evaluation checks, at every rule;
  `Skeleton.IsSubsolutionOn`, `Skeleton.IsSupersolutionOn` — the same on a set of rules only.
* `Skeleton.IsNonnegFixedPoint` — the fixed-point predicate.
* `Skeleton.chargedLfp` — the supremum of the synchronous iterates from `0`.
* `Skeleton.structuralBound` —
  `bnd_{γ,m}(R) = (n_R/m_{p^wit})·(γ_{p^wit} + Σ_S c_{p^wit}(S)·bnd_{γ,m}(S))`.
* `Skeleton.tangentMap`, `Skeleton.solverJacobian` —
  `D_x(R,S) = (Φ(x)(R)²/n_R)·Σ_p m_p·c_p(S)/γ_x(p)²` and `J = D_{Γ̄}` at the from-zero solve.
  Their spectral radius is read by `Matrix.realRadius`, declared in
  `PricedGrammars.Classical.NonnegMatrix.RealRadius`.

## Main results

* Definitional lemmas: unfolding equations for every object, the step of the iteration, the
  non-productive values of the structural bound, and the entries of the tangent map.
* `Skeleton.abs_le_n_of_isShareVector` — every coordinate of a share vector is bounded in absolute
  value by the out-degree of its rule.
* `Skeleton.structuralBound_eq_of_live`, `Skeleton.structuralBound_of_not_live` —
  the unfolding equation of the structural bound at a productive rule, with no hypothesis
  on the rest of the skeleton, and its vanishing at every other rule.
* `Skeleton.structuralBound_nonneg`, `Skeleton.structuralBound_pos` — the bound is
  nonnegative at every rule for a nonnegative function `γ` in place of the charge and nonnegative
  unnormalised shares, and positive at every productive rule for a positive charge and
  positive unnormalised shares.
* `Skeleton.structuralBound_smul` — `bnd_{a•γ,m} = a • bnd_{γ,m}` for every real `a`.
* `Skeleton.chargedIter_nonneg` — the scheduled iteration stays in the nonnegative
  orthant, at nonnegative unnormalised shares and a nonnegative `γ`, from a nonnegative start.
* `Skeleton.chargedIter_of_isNonnegFixedPoint` — a fixed point is a stationary state
  of every schedule.
* `Skeleton.le_chargedPhiAtShares_of_le_prodCharge`,
  `Skeleton.mul_leastCharge_div_sum_le_chargedPhiAtShares`,
  `Skeleton.leastCharge_le_chargedPhiAtShares` — the harmonic floor: at a share vector the operator
  at a rule is at least every positive lower bound of the production charges of that rule; at a
  positive charge with least value `γ_min` and positive unnormalised shares it is, at a nonnegative
  state, at least `n_R·γ_min / Σ_p m_p`, which is `γ_min` itself at a share vector.
* `ChargedSolveBracket.le_chargedPhiAtShares_of_le_prodCharge` — the same floor at positive
  subnormalised shares, which contain the share vectors.
* `ChargedSolveBracket.continuousAt_chargedPhiAtShares` — at a positive charge and positive
  unnormalised shares the operator at a rule is continuous in the state at every nonnegative state.
* `ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution` — **the comparison**: at a
  positive charge and positive unnormalised shares every subsolution lies below every supersolution,
  on an arbitrary skeleton.
* `ChargedSolveBracket.isSupersolution_chargedIter`,
  `ChargedSolveBracket.isSubsolution_chargedIter`,
  `ChargedSolveBracket.chargedIter_succ_le_of_isSupersolution`,
  `ChargedSolveBracket.chargedIter_le_succ_of_isSubsolution` — at a positive charge and positive
  unnormalised shares the scheduled iteration, under every schedule, keeps a super- (sub-)solution
  one and moves it down (up).
* `ChargedSolveBracket.isNonnegFixedPoint_of_tendsto_chargedIter` — at a positive charge and
  positive unnormalised shares a nonnegative limit of the iteration along a fair schedule is a fixed
  point.
* `ChargedSolveBracket.tendsto_chargedIter_of_isSubsolution`,
  `ChargedSolveBracket.tendsto_chargedIter_of_isSupersolution` — at a positive charge and positive
  unnormalised shares, from a sub- or a supersolution, along a fair schedule, the iteration
  converges to the fixed point.
* `ChargedSolveBracket.isSupersolution_structuralBound`,
  `ChargedSolveBracket.isSupersolution_smul_of_one_le`,
  `ChargedSolveBracket.isSupersolution_of_charge_le`,
  `ChargedSolveBracket.isSupersolution_smul_of_inv_smul`,
  `ChargedSolveBracket.isSupersolution_inf`, `ChargedSolveBracket.isSubsolution_zero`,
  `ChargedSolveBracket.isSubsolution_const_leastCharge`,
  `ChargedSolveBracket.isSubsolution_of_charge_le` — the one-evaluation checks that produce
  super- and subsolutions.
* `ChargedSolveBracket.productive_of_isSupersolution`,
  `ChargedSolveBracket.productive_of_isSupersolution_of_isShareVector` — a supersolution at a
  positive charge and positive subnormalised shares (in particular at a share vector) exists
  only on a productive skeleton.
* `Skeleton.chargedLfp_transport` — the from-zero solve carried along a bijection
  of the productions preserving the multiplicities.
* `Skeleton.chargedLfp_eq_of_equiv` — two rules whose productions correspond with
  equal charges, shares and numbers of references have equal from-zero solves.
* `Skeleton.exists_isShareVector_restrictProdFun_eq` — every share vector of the skeleton
  preconditioned at a start `s` is the restriction of a share vector of the skeleton.

## Modeling decisions

* **The charge is a separate argument.** Every object takes a charge `γ` and unnormalised shares `m`
  as functions on productions; the skeleton's `cost` field is never read, so no lower bound on the
  charge is imposed by the encoding.
* **Time convention of the iteration.** State `t + 1` recomputes, from state `t`, exactly the
  rules in `U t` and keeps every other coordinate; fairness is `Skeleton.IsFair`.
* **The stopping rule is a predicate.** A window `[a, b)` is a stop window when every rule is
  scheduled at some time in it and no coordinate moves by more than `ε` between states `a` and
  `b`; the rule stops at `t` when `t` ends a stop window and no earlier time does. No `Nat.find`
  is taken: halting is `∃ t, StopsAt … t`.
* **The solution without an existence theorem.** `chargedLfp γ m R` is the real supremum of
  the synchronous iterates `Φ_{γ,m}^[k](0)(R)`. It is total with no hypothesis. JUNK VALUE: where
  the orbit `k ↦ Φ^[k](0)(R)` is unbounded above, Lean's real supremum returns `0` (at a
  positive charge these are expected to be the non-productive coordinates; not proved here).
  Where the orbit is bounded the value is its least upper bound, whether or not the orbit is
  monotone; identifying it with the least fixed point needs positivity of the
  charge and the shares and is a theorem, not part of the definition.
* **The structural bound without a productivity hypothesis.** `structuralBound γ m` recurses on
  productive depth along the witness production `(exists_witness_production h).choose`, the same
  choice as the `Skeleton.witnessProduction` (it does not depend on `γ` or `m`). JUNK VALUES: `0` at
  non-productive rules; Lean's `a / 0 = 0` when the share of the witness production vanishes.
* **Division conventions of the tangent map.** `D_x` uses Lean's `a / 0 = 0`: a production with
  vanishing production charge contributes `0`. `J` is `D` at
  `chargedLfp γ m`, so it inherits the junk value of `chargedLfp`.
* **Laws stated as widely as they hold.** Nonnegativity and homogeneity of the structural bound
  need no productivity (its junk value `0` satisfies each of them), and
  homogeneity holds for every real factor, not only positive ones; positivity needs the rule to
  be productive and live, since the junk value is `0`.
* **The comparison is transported, not re-proved.** With `c > 0` a floor of the charge, the
  skeleton carrying the traversal cost `max 0 (γ/c − 1)` has step charge `γ/c`, and homogeneity
  turns sub- and supersolutions of `Φ_{γ,m}` divided by `c` into sub- and supersolutions of that
  skeleton's operator at shares at the same `m`, where the comparison applies.
* **The order theory assumes only what its arguments read.** The comparison, the invariance and
  the convergence hold on every skeleton; the constant least charge is stated under the hypothesis
  that some rule has a production; the structural bound needs productivity.
* **Productivity from a supersolution is stated at subnormalised shares** `Σ_p m_p ≤ n_R`
  (`Skeleton.IsShareSubnormalized`), which contain the share vectors. It is not claimed at
  unnormalised shares in general, where it fails: a single rule whose one production references
  the rule once, with share `2`, has `Φ(x) = (γ + x)/2` and the fixed point `γ`, yet is not
  productive.

## Scope

Objects, their definitional lemmas, the three laws of the structural bound, the facts about the
orbit that need no hypothesis on the skeleton, and the order theory of the operator: the comparison,
the invariance of both predicates along every schedule, convergence from either side under a fair
schedule, the one-evaluation checks, and the productivity a supersolution at subnormalised
shares forces; and the extension of a share vector of the skeleton preconditioned at a start to
one of the skeleton. Nothing here proves existence of a fixed point — the convergence statements
take one as a hypothesis, and the comparison makes it the only one — nor that `chargedLfp`
is a fixed point, that the stopping rule halts, any rate of convergence or stopping estimate, or any
bound on the spectral radius of the Jacobian. Positivity of the charge is used throughout the order
theory; zero in place of the charge on a production is not covered. No probability row is formed.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Unnormalised shares and share vectors -/

/-- **Unnormalised shares**: a positive function on productions (strictly positive at every
production, with no normalisation) — the positivity predicate `IsPositiveCharge`, read on a
family of shares. -/
abbrev IsUnnormalizedShares (m : ∀ R, G.Production R → ℝ) : Prop :=
  G.IsPositiveCharge m

/-- **Share vector**: unnormalised shares whose values at every rule sum to the out-degree
`n_R` (the equal shares `m ≡ 1` are one). -/
def IsShareVector (m : ∀ R, G.Production R → ℝ) : Prop :=
  G.IsUnnormalizedShares m ∧ G.IsShareNormalized m

/-- **Closed share vector**: a nonnegative family whose values at every rule sum to the
out-degree. Its support is the `Skeleton.supportMask`. -/
def IsClosedShare (m : ∀ R, G.Production R → ℝ) : Prop :=
  (∀ R (p : G.Production R), 0 ≤ m R p) ∧ G.IsShareNormalized m

/-- A share vector is a closed share vector. -/
lemma IsShareVector.isClosedShare {m : ∀ R, G.Production R → ℝ} (h : G.IsShareVector m) :
    G.IsClosedShare m :=
  ⟨fun R p => (h.1 R p).le, h.2⟩

/-- Coordinates of a share vector are bounded by the out-degree of their rule. -/
theorem abs_le_n_of_isShareVector {G : Skeleton V} {m : G.ProdFun} (hm : G.IsShareVector m)
    (R : V) (p : G.Production R) : |m R p| ≤ (G.n R : ℝ) := by
  rw [abs_of_pos (hm.1 R p), ← hm.2 R]
  exact Finset.single_le_sum (fun q _ => (hm.1 R q).le) (Finset.mem_univ p)

open Classical in
/-- The support of a closed share vector is nonempty at every rule. -/
lemma IsClosedShare.supportMask_nonempty {m : ∀ R, G.Production R → ℝ} (h : G.IsClosedShare m)
    {R : V} : (G.supportMask m R).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ p : G.Production R, m R p = 0 := fun p => by
    have hp : p ∉ G.supportMask m R := by rw [hne]; exact Finset.notMem_empty p
    rw [mem_supportMask] at hp
    exact le_antisymm (not_lt.mp hp) (h.1 R p)
  have hsum := h.2 R
  simp only [hzero, Finset.sum_const_zero] at hsum
  exact (G.n_ne_zero R) (by exact_mod_cast hsum.symm)

variable {G} in
/-- **The support of a closed share vector, as a kept set**: the productions of positive share,
which keep a production at every rule. -/
noncomputable abbrev IsClosedShare.support {m : ∀ R, G.Production R → ℝ} (h : G.IsClosedShare m) :
    G.KeptSet :=
  G.supportOf m h.2.isKeptSet_supportMask

variable {G} in
/-- **The support of a share vector, as a kept set**: every production, a share vector being
positive. -/
noncomputable abbrev IsShareVector.support {m : ∀ R, G.Production R → ℝ} (h : G.IsShareVector m) :
    G.KeptSet :=
  G.supportOf m h.2.isKeptSet_supportMask

/-! ### Super- and subsolutions, fixed points -/

/-- **Supersolution** of `Φ_{γ,m}`: a nonnegative state `y` with `Φ_{γ,m}(y) ≤ y`. -/
def IsSupersolution (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) : Prop :=
  (∀ R, 0 ≤ y R) ∧ ∀ R, G.chargedPhiAtShares γ m y R ≤ y R

/-- **Subsolution** of `Φ_{γ,m}`: a nonnegative state `x` with `x ≤ Φ_{γ,m}(x)`. -/
def IsSubsolution (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : Prop :=
  (∀ R, 0 ≤ x R) ∧ ∀ R, x R ≤ G.chargedPhiAtShares γ m x R

/-- **Subsolution on a set of rules** `C`: a state `x` with `0 ≤ x` and `x ≤ Φ_{γ,m}(x)` at every
rule of `C`. Its values off `C` are free, though the operator may read them. -/
def IsSubsolutionOn (γ m : ∀ R, G.Production R → ℝ) (C : Finset V) (x : V → ℝ) : Prop :=
  (∀ R ∈ C, 0 ≤ x R) ∧ ∀ R ∈ C, x R ≤ G.chargedPhiAtShares γ m x R

/-- **Supersolution on a set of rules** `C`: a state `y` with `0 ≤ y` and `Φ_{γ,m}(y) ≤ y` at every
rule of `C`. Its values off `C` are free, though the operator may read them. -/
def IsSupersolutionOn (γ m : ∀ R, G.Production R → ℝ) (C : Finset V) (y : V → ℝ) : Prop :=
  (∀ R ∈ C, 0 ≤ y R) ∧ ∀ R ∈ C, G.chargedPhiAtShares γ m y R ≤ y R

/-- A subsolution is a subsolution on every set of rules. -/
lemma IsSubsolution.isSubsolutionOn {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}
    {C : Finset V} (h : G.IsSubsolution γ m x) : G.IsSubsolutionOn γ m C x :=
  ⟨fun R _ => h.1 R, fun R _ => h.2 R⟩

/-- A supersolution is a supersolution on every set of rules. -/
lemma IsSupersolution.isSupersolutionOn {γ m : ∀ R, G.Production R → ℝ} {y : V → ℝ}
    {C : Finset V} (h : G.IsSupersolution γ m y) : G.IsSupersolutionOn γ m C y :=
  ⟨fun R _ => h.1 R, fun R _ => h.2 R⟩

/-- **Fixed point** of `Φ_{γ,m}` in the nonnegative orthant: `Γ ≥ 0` and `Φ_{γ,m}(Γ) = Γ`. -/
def IsNonnegFixedPoint (γ m : ∀ R, G.Production R → ℝ) (Γ : V → ℝ) : Prop :=
  (∀ R, 0 ≤ Γ R) ∧ ∀ R, G.chargedPhiAtShares γ m Γ R = Γ R

/-- A fixed point is a supersolution. -/
lemma IsNonnegFixedPoint.isSupersolution {γ m : ∀ R, G.Production R → ℝ} {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint γ m Γ) : G.IsSupersolution γ m Γ :=
  ⟨h.1, fun R => (h.2 R).le⟩

/-- A fixed point is a subsolution. -/
lemma IsNonnegFixedPoint.isSubsolution {γ m : ∀ R, G.Production R → ℝ} {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint γ m Γ) : G.IsSubsolution γ m Γ :=
  ⟨h.1, fun R => (h.2 R).ge⟩

/-! ### The solution from zero -/

/-- **The from-zero solve** `Γ̄_{γ,m}(R) := sup_k Φ_{γ,m}^[k](0)(R)`, the real supremum of
the synchronous iterates from the zero state. JUNK VALUE: `0` at every rule whose orbit is
unbounded above (Lean's `sSup` of a set with no upper bound). No positivity of `γ` or `m` is
assumed by the definition. -/
noncomputable def chargedLfp (γ m : ∀ R, G.Production R → ℝ) (R : V) : ℝ :=
  ⨆ k : ℕ, ((G.chargedPhiAtShares γ m)^[k] 0) R

/-- Unfolding the from-zero solve. -/
lemma chargedLfp_apply (γ m : ∀ R, G.Production R → ℝ) (R : V) :
    G.chargedLfp γ m R = ⨆ k : ℕ, ((G.chargedPhiAtShares γ m)^[k] 0) R := rfl

/-! ### The structural bound -/

open Classical in
/-- **The structural bound**
`bnd_{γ,m}(R) = (n_R/m_{p^wit})·(γ_{p^wit} + Σ_S c_{p^wit}(S)·bnd_{γ,m}(S))`, by recursion on
productive depth along the witness production `p^wit` of a productive rule (whose references
have smaller productive depth). JUNK VALUE: `0` at non-productive rules; the factor
`n_R/m_{p^wit}` is `0` when `m_{p^wit} = 0`. The value depends on which witness production is chosen
(`Classical.choose`); another choice may give another bound. -/
noncomputable def structuralBound (γ m : ∀ R, G.Production R → ℝ) (R : V) : ℝ :=
  if h : G.IsProductive R then
    ((G.n R : ℝ) / m R (G.exists_witness_production h).choose) *
      (γ R (G.exists_witness_production h).choose +
        ∑ S ∈ (Finset.univ.filter
            fun S => G.mult R (G.exists_witness_production h).choose S
              ≠ 0).attach,
          (G.mult R (G.exists_witness_production h).choose S.1 : ℝ) *
            structuralBound γ m S.1)
  else 0
termination_by G.depth R
decreasing_by
  exact (G.exists_witness_production h).choose_spec S.1
    (Finset.mem_filter.mp S.2).2

/-- Unfolding the structural bound at a rule of a productive skeleton, along the
witness production `witnessProduction` (in `DepthDecreasingProduction`), in unguarded form. -/
lemma structuralBound_recursion (γ m : ∀ R, G.Production R → ℝ) (hG : G.Productive) {R : V}
    :
    G.structuralBound γ m R
      = ((G.n R : ℝ) / m R (G.witnessProduction hG R)) *
        (γ R (G.witnessProduction hG R) +
          ∑ S, (G.mult R (G.witnessProduction hG R) S : ℝ) * G.structuralBound γ m S) := by
  classical
  rw [structuralBound, dif_pos (hG R)]
  change ((G.n R : ℝ) / m R (G.witnessProduction hG R)) *
      (γ R (G.witnessProduction hG R) +
        ∑ S ∈ (Finset.univ.filter fun S => G.mult R (G.witnessProduction hG R) S ≠ 0).attach,
          (G.mult R (G.witnessProduction hG R) S.1 : ℝ) * G.structuralBound γ m S.1) = _
  congr 2
  rw [Finset.sum_attach (Finset.univ.filter
      fun S => G.mult R (G.witnessProduction hG R) S ≠ 0)
    (fun S => (G.mult R (G.witnessProduction hG R) S : ℝ) * G.structuralBound γ m S)]
  refine Finset.sum_filter_of_ne fun S _ hS => ?_
  intro h0
  apply hS
  rw [h0]
  simp

/-- Unfolding the structural bound at a productive rule, along the witness production chosen
by its recursion, in unguarded form. No hypothesis is placed on the other rules. -/
theorem structuralBound_eq_of_live (γ m : ∀ R, G.Production R → ℝ) {R : V}
    (h : G.IsProductive R) :
    G.structuralBound γ m R
      = ((G.n R : ℝ) / m R (G.exists_witness_production h).choose) *
        (γ R (G.exists_witness_production h).choose +
          ∑ S, (G.mult R (G.exists_witness_production h).choose S : ℝ) *
            G.structuralBound γ m S) := by
  classical
  rw [structuralBound, dif_pos h]
  congr 2
  rw [Finset.sum_attach (Finset.univ.filter
      fun S => G.mult R (G.exists_witness_production h).choose S ≠ 0)
    (fun S => (G.mult R (G.exists_witness_production h).choose S : ℝ) *
      G.structuralBound γ m S)]
  refine Finset.sum_filter_of_ne fun S _ hS => ?_
  intro h0
  apply hS
  rw [h0]
  simp

/-- The structural bound vanishes at every rule that is not productive. -/
theorem structuralBound_of_not_live (γ m : ∀ R, G.Production R → ℝ) {R : V}
    (h : ¬ G.IsProductive R) : G.structuralBound γ m R = 0 := by
  rw [structuralBound, dif_neg h]

/-- The structural bound is **nonnegative** at every rule, for a nonnegative function in place of
the charge and nonnegative unnormalised shares. -/
theorem structuralBound_nonneg {γ m : ∀ R, G.Production R → ℝ} (hγ : ∀ R p, 0 ≤ γ R p)
    (hm : ∀ R p, 0 ≤ m R p) (R : V) : 0 ≤ G.structuralBound γ m R := by
  induction R using (measure G.depth).wf.induction with
  | _ R ih =>
    by_cases h : G.IsProductive R
    · rw [G.structuralBound_eq_of_live γ m h]
      refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (hm _ _))
        (add_nonneg (hγ _ _) (Finset.sum_nonneg fun S _ => ?_))
      by_cases hS : G.mult R (G.exists_witness_production h).choose S = 0
      · simp [hS]
      · exact mul_nonneg (Nat.cast_nonneg _)
          (ih S ((G.exists_witness_production h).choose_spec S hS))
    · rw [G.structuralBound_of_not_live γ m h]

/-- The structural bound is **positive** at every productive rule, for a positive charge and
positive unnormalised shares. -/
theorem structuralBound_pos {γ m : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {R : V} (h : G.IsProductive R) :
    0 < G.structuralBound γ m R := by
  rw [G.structuralBound_eq_of_live γ m h]
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  exact mul_pos (div_pos hn (hm _ _))
    (add_pos_of_pos_of_nonneg (hγ _ _) (Finset.sum_nonneg fun S _ => mul_nonneg
      (Nat.cast_nonneg _)
      (G.structuralBound_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) S)))

/-- **Homogeneity in the charge**: `bnd_{a•γ,m} = a • bnd_{γ,m}` for every real `a`. -/
theorem structuralBound_smul (γ m : ∀ R, G.Production R → ℝ) (a : ℝ) :
    G.structuralBound (a • γ) m = a • G.structuralBound γ m := by
  funext R
  induction R using (measure G.depth).wf.induction with
  | _ R ih =>
    by_cases h : G.IsProductive R
    · have hsum : ∀ S, (G.mult R (G.exists_witness_production h).choose S : ℝ) *
            G.structuralBound (a • γ) m S =
          a * ((G.mult R (G.exists_witness_production h).choose S : ℝ) *
            G.structuralBound γ m S) := by
        intro S
        by_cases hS : G.mult R (G.exists_witness_production h).choose S = 0
        · simp [hS]
        · rw [ih S ((G.exists_witness_production h).choose_spec S hS), Pi.smul_apply,
            smul_eq_mul]
          ring
      rw [Pi.smul_apply, smul_eq_mul, G.structuralBound_eq_of_live _ m h,
        G.structuralBound_eq_of_live γ m h, Finset.sum_congr rfl fun S _ => hsum S,
        ← Finset.mul_sum, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [Pi.smul_apply, smul_eq_mul, G.structuralBound_of_not_live _ m h,
        G.structuralBound_of_not_live γ m h, mul_zero]

/-! ### The tangent map -/

/-- **The tangent map** of `Φ_{γ,m}` at a state `x`:
`D_x(R,S) = (Φ_{γ,m}(x)(R)²/n_R)·Σ_p m_p·c_p(S)/γ_x(p)²`. JUNK VALUES (Lean's `a / 0 = 0`):
a production with `γ_x(p) = 0` contributes `0`. -/
noncomputable def tangentMap (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S =>
    (G.chargedPhiAtShares γ m x R) ^ 2 / (G.n R : ℝ) *
      ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / (G.prodCharge γ x p) ^ 2

/-- The entries of the tangent map. -/
@[simp]
lemma tangentMap_apply (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R S : V) :
    G.tangentMap γ m x R S =
      (G.chargedPhiAtShares γ m x R) ^ 2 / (G.n R : ℝ) *
        ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / (G.prodCharge γ x p) ^ 2 := rfl

/-- **The solver Jacobian** `J_{γ,m} := D_{Γ̄}` at the from-zero solve
`Γ̄ = chargedLfp γ m`.
It inherits the junk value of `chargedLfp` at unbounded coordinates. -/
noncomputable def solverJacobian (γ m : ∀ R, G.Production R → ℝ) : Matrix V V ℝ :=
  G.tangentMap γ m (G.chargedLfp γ m)

/-- The solver Jacobian is the tangent map at the from-zero solve. -/
lemma solverJacobian_eq (γ m : ∀ R, G.Production R → ℝ) :
    G.solverJacobian γ m = G.tangentMap γ m (G.chargedLfp γ m) := rfl

/-! ### The harmonic floor of the operator -/

section Floor

variable {G} {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}

/-- **The harmonic floor**: at a share vector, the operator at a rule is at least every
positive lower bound of the production charges of that rule. -/
theorem le_chargedPhiAtShares_of_le_prodCharge (hm : G.IsShareVector m) {x : V → ℝ} {R : V}
    {L : ℝ} (hL : 0 < L) (hw : ∀ p : G.Production R, L ≤ G.prodCharge γ x p) :
    L ≤ G.chargedPhiAtShares γ m x R := by
  have hpos : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm.1 fun p => hL.trans_le (hw p)
  rw [chargedPhiAtShares_apply, le_div_iff₀ hpos]
  calc L * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ L * ∑ p : G.Production R, m R p * L⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) hL.le
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hL (hw p)) (hm.1 R p).le
    _ = (G.n R : ℝ) := by
        rw [← Finset.sum_mul, hm.2 R]
        field_simp

/-- **The floor.** At a positive charge with least value `γ_min`, positive unnormalised shares and a
nonnegative state, `n_R·γ_min / Σ_p m_p ≤ Φ_{γ,m}(x)(R)`. -/
theorem mul_leastCharge_div_sum_le_chargedPhiAtShares [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 < m R p) (hx : ∀ S, 0 ≤ x S) (R : V) :
    (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤ G.chargedPhiAtShares γ m x R
        := by
  have := G.nonempty R
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    prodCharge_pos_of_pos_charge hγ hx p
  have hM : 0 < ∑ p : G.Production R, m R p :=
    Finset.sum_pos (fun p _ => hm R p) Finset.univ_nonempty
  have hD := sum_mul_inv_prodCharge_pos hm hw
  have hle : (∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹) * G.leastCharge γ
      ≤ ∑ p : G.Production R, m R p := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    have hcw : G.leastCharge γ * (G.prodCharge γ x p)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hw p)]
      exact (leastCharge_le γ R p).trans (charge_le_prodCharge hx p)
    calc m R p * (G.prodCharge γ x p)⁻¹ * G.leastCharge γ
        = m R p * (G.leastCharge γ * (G.prodCharge γ x p)⁻¹) := by ring
      _ ≤ m R p * 1 := mul_le_mul_of_nonneg_left hcw (hm R p).le
      _ = m R p := mul_one _
  rw [chargedPhiAtShares_apply, div_le_div_iff₀ hM hD]
  calc (G.n R : ℝ) * G.leastCharge γ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      = (G.n R : ℝ) * ((∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹) * G.leastCharge γ)
          := by
        ring
    _ ≤ (G.n R : ℝ) * ∑ p : G.Production R, m R p :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- **The floor at a share vector.** At a positive charge, a share vector and a nonnegative state,
the operator is at least the least charge at every rule. -/
theorem leastCharge_le_chargedPhiAtShares [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (hx : ∀ S, 0 ≤ x S) {R : V}
    : G.leastCharge γ ≤ G.chargedPhiAtShares γ m x R := by
  have h := mul_leastCharge_div_sum_le_chargedPhiAtShares hγ hm.1 hx R
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  rwa [hm.2 R, mul_div_cancel_left₀ _ hn] at h

end Floor

/-! ### The scheduled iteration and the stopping rule -/

section Iteration

variable [DecidableEq V]

/-- **The scheduled iteration** of `Φ_{γ,m}` from `x₀` along the schedule `U`: state `t + 1`
recomputes from state `t` exactly the rules in `U t` and keeps every other coordinate. -/
noncomputable def chargedIter (γ m : ∀ R, G.Production R → ℝ) (U : ℕ → Finset V) (x₀ : V → ℝ) :
    ℕ → V → ℝ
  | 0 => x₀
  | t + 1 => fun R =>
      if R ∈ U t then G.chargedPhiAtShares γ m (chargedIter γ m U x₀ t) R
      else chargedIter γ m U x₀ t R

/-- The iteration starts at `x₀`. -/
@[simp]
lemma chargedIter_zero (γ m : ∀ R, G.Production R → ℝ) (U : ℕ → Finset V) (x₀ : V → ℝ) :
    G.chargedIter γ m U x₀ 0 = x₀ := rfl

/-- One step of the iteration. -/
lemma chargedIter_succ (γ m : ∀ R, G.Production R → ℝ) (U : ℕ → Finset V) (x₀ : V → ℝ) (t : ℕ)
    (R : V) :
    G.chargedIter γ m U x₀ (t + 1) R =
      if R ∈ U t then G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R
      else G.chargedIter γ m U x₀ t R := rfl

omit [DecidableEq V] in
/-- **The synchronous iteration is the iterate**: along the schedule updating every rule at every
step, the scheduled iteration from `x₀` is `Φ_{γ,m}^[t](x₀)`. -/
theorem chargedIter_univ_eq_iterate [DecidableEq V] (G : Skeleton V)
    (γ m : ∀ R, G.Production R → ℝ) (x₀ : V → ℝ) (t : ℕ) :
    G.chargedIter γ m (fun _ => Finset.univ) x₀ t = (G.chargedPhiAtShares γ m)^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext R
    rw [chargedIter_succ, if_pos (Finset.mem_univ R), ih, Function.iterate_succ_apply']

/-- **Stop window** at tolerance `ε`: `a ≤ b`, every rule is scheduled at some time in
`[a, b)`, and no coordinate's net change between states `a` and `b` exceeds `ε`. -/
def IsStopWindow (γ m : ∀ R, G.Production R → ℝ) (U : ℕ → Finset V) (x₀ : V → ℝ) (ε : ℝ)
    (a b : ℕ) : Prop :=
  a ≤ b ∧ (∀ R, ∃ s, a ≤ s ∧ s < b ∧ R ∈ U s) ∧
    ∀ R, |G.chargedIter γ m U x₀ b R - G.chargedIter γ m U x₀ a R| ≤ ε

/-- **The stopping rule stops at `t`**: `t` is the end of a stop window, and no earlier time is
the end of one. -/
def StopsAt (γ m : ∀ R, G.Production R → ℝ) (U : ℕ → Finset V) (x₀ : V → ℝ) (ε : ℝ) (t : ℕ) :
    Prop :=
  (∃ a, G.IsStopWindow γ m U x₀ ε a t) ∧ ∀ t' < t, ∀ a, ¬ G.IsStopWindow γ m U x₀ ε a t'

/-- **The stopping rule halts**: it stops at some time. -/
def Halts (γ m : ∀ R, G.Production R → ℝ) (U : ℕ → Finset V) (x₀ : V → ℝ) (ε : ℝ) : Prop :=
  ∃ t, G.StopsAt γ m U x₀ ε t

/-! ### Nonnegativity and stationarity of the scheduled iteration -/

section Orbit

variable {G} {γ m : ∀ R, G.Production R → ℝ}

/-- **The scheduled iteration stays nonnegative**, at nonnegative unnormalised shares and a
nonnegative function in place of the charge, from a nonnegative start. -/
lemma chargedIter_nonneg (hm : ∀ R p, 0 ≤ m R p) (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (U : ℕ → Finset V) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) (t : ℕ) (R : V) :
    0 ≤ G.chargedIter γ m U x₀ t R := by
  induction t generalizing R with
  | zero => exact hx₀ R
  | succ t ih =>
      rw [chargedIter_succ]
      split_ifs
      · exact chargedPhiAtShares_nonneg hm hγ ih R
      · exact ih R

/-- **A fixed point is stationary under every schedule**: started at a fixed point, the
scheduled iteration never moves. -/
lemma chargedIter_of_isNonnegFixedPoint {Γ : V
    → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (U : ℕ → Finset V) (t : ℕ) : G.chargedIter γ m U Γ t = Γ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext R
      rw [chargedIter_succ, ih]
      split_ifs
      · exact hΓ.2 R
      · rfl

end Orbit

end Iteration

/-! ### Carrying the from-zero solve along a bijection of the productions -/

section Transport

variable {V : Type*} [Fintype V] {G G' : Skeleton V} (e : ∀ R, G.Production R ≃ G'.Production
    R)

/-- **The from-zero solve carried along `e`.** When `e`, a rule-by-rule bijection of the productions
of `G` with those of `G'`, preserves the multiplicities and `m'` carries the shares `m`, the
from-zero solve of `G'` at the carried charge is that of `G`. -/
theorem chargedLfp_transport (hmult : ∀ R (p : G.Production R) S,
    G'.mult R (e R p) S = G.mult R p S)
    (γ : ∀ R, G.Production R → ℝ) {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) :
    G'.chargedLfp (fun R p' => γ R ((e R).symm p')) m' = G.chargedLfp γ m := by
  funext R
  rw [chargedLfp_apply, chargedLfp_apply,
      chargedPhiAtShares_transport e hmult γ hmm]

end Transport

/-! ### Two rules with the same local data -/

section SameLocalData

variable {W : Type*} [Fintype W] {H : Skeleton W}

/-- If a bijection of the productions of two rules matches the charges, the shares and the numbers
of references, the from-zero solves agree at the two rules. -/
theorem chargedLfp_eq_of_equiv (γ m : H.ProdFun) {R₁ R₂ : W}
    (e : H.Production R₁ ≃ H.Production R₂) (hγ : ∀ p, γ R₁ p = γ R₂ (e p))
    (hm : ∀ p, m R₁ p = m R₂ (e p)) (hmult : ∀ p S, H.mult R₁ p S = H.mult R₂ (e p) S) :
    H.chargedLfp γ m R₁ = H.chargedLfp γ m R₂ := by
  unfold chargedLfp
  congr 1
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact chargedPhiAtShares_eq_of_equiv γ m e hγ hm hmult _

end SameLocalData

end Skeleton

namespace ChargedSolveBracket

open Skeleton Filter
open scoped Topology

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The operator: a floor and continuity -/

section Operator

variable {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}

/-- **A floor at subnormalised shares.** If the shares are positive and sum to at most
the out-degree, the operator at a rule is at least every positive lower bound of the
production charges of that rule. -/
theorem le_chargedPhiAtShares_of_le_prodCharge (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hsub : G.IsShareSubnormalized m) {R : V} {a : ℝ} (ha : 0 < a)
    (hle : ∀ p : G.Production R, a ≤ G.prodCharge γ x p) : a ≤ G.chargedPhiAtShares γ m x R := by
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p => ha.trans_le (hle p)
  have hD := sum_mul_inv_prodCharge_pos hm hw
  rw [chargedPhiAtShares_apply, le_div_iff₀ hD]
  calc a * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ a * ∑ p : G.Production R, m R p * a⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) ha.le
        exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (hle p)) (hm R p).le
    _ = ∑ p : G.Production R, m R p := by
        rw [← Finset.sum_mul, mul_comm, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
    _ ≤ (G.n R : ℝ) := hsub R

/-- The operator at a rule is continuous in the state at every nonnegative state, at a positive
charge and positive unnormalised shares. -/
theorem continuousAt_chargedPhiAtShares (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {z : V → ℝ} (hz : ∀ S, 0 ≤ z S) (R : V) :
    ContinuousAt (fun u : V → ℝ => G.chargedPhiAtShares γ m u R) z := by
  simp only [chargedPhiAtShares_apply]
  have hcm : ∀ p : G.Production R, Continuous fun u : V → ℝ => G.prodCharge γ u p := fun p => by
    simp only [prodCharge]
    fun_prop
  have hsum : ContinuousAt (fun u : V → ℝ => ∑ p : G.Production R, m R p * (G.prodCharge γ u p)⁻¹)
      z := by
    exact tendsto_finsetSum _ fun p _ => continuousAt_const.mul
      ((hcm p).continuousAt.inv₀ (prodCharge_pos_of_pos_charge hγ hz p).ne')
  exact continuousAt_const.div hsum
    (sum_mul_inv_prodCharge_pos hm fun p => prodCharge_pos_of_pos_charge hγ hz p).ne'

end Operator

/-! ### The comparison -/

section Comparison

variable {γ m : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- **The comparison.** At a positive charge and positive unnormalised shares, every subsolution of
the charged operator at shares lies below every supersolution, on an arbitrary skeleton. -/
theorem le_of_isSubsolution_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSubsolution γ m x) (hy : G.IsSupersolution γ m y) :
    x ≤ y := by
  obtain ⟨c, hc, hle⟩ := hγ.exists_floor
  -- the skeleton whose step charge is `γ / c`
  let G' : Skeleton V :=
    { G with
      cost := fun R p => max 0 (γ R p / c - 1)
      cost_nonneg := fun _ _ => le_max_left _ _ }
  have hstep : c • (G'.stepCharge : ∀ R, G'.Production R → ℝ) = γ := by
    funext T q
    have h1 : (1 : ℝ) ≤ γ T q / c := by rw [le_div_iff₀ hc, one_mul]; exact hle T q
    change c * (1 + max 0 (γ T q / c - 1)) = γ T q
    rw [max_eq_right (by linarith)]
    field_simp
    ring
  have hkey : ∀ (z : V → ℝ) (T : V),
      G.chargedPhiAtShares γ m (c • z) T = c * G'.PhiAtShares m z T := by
    intro z T
    have h := chargedPhiAtShares_smul (G := G') c G'.stepCharge m z T
    rw [hstep] at h
    exact h
  have hback : ∀ z : V → ℝ, c • (c⁻¹ • z) = z := fun z => by
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hsub : ∀ T, (c⁻¹ • x) T ≤ G'.PhiAtShares m (c⁻¹ • x) T := by
    intro T
    have h := hx.2 T
    rw [← hback x, hkey, hback x] at h
    change x T ≤ c * G'.PhiAtShares m (c⁻¹ • x) T at h
    change c⁻¹ * x T ≤ _
    rw [inv_mul_le_iff₀ hc]
    exact h
  have hsup : ∀ T, G'.PhiAtShares m (c⁻¹ • y) T ≤ (c⁻¹ • y) T := by
    intro T
    have h := hy.2 T
    rw [← hback y, hkey, hback y] at h
    change c * G'.PhiAtShares m (c⁻¹ • y) T ≤ y T at h
    change _ ≤ c⁻¹ * y T
    rw [le_inv_mul_iff₀ hc]
    exact h
  intro R
  have h := SubsolutionFloor.PhiAtShares_subsolution_le_supersolution G' m hm
    (fun S => mul_nonneg (inv_nonneg.2 hc.le) (hx.1 S))
    (fun S => mul_nonneg (inv_nonneg.2 hc.le) (hy.1 S)) hsub hsup R
  change c⁻¹ * x R ≤ c⁻¹ * y R at h
  exact le_of_mul_le_mul_left h (inv_pos.2 hc)

end Comparison

/-! ### The scheduled iteration -/

section Iteration

variable [DecidableEq V] {γ m : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- **Invariance of supersolutions.** Along every schedule, every state of the iteration from a
supersolution is a supersolution, at a positive charge and positive unnormalised shares. -/
theorem isSupersolution_chargedIter (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hy : G.IsSupersolution γ m y) (U : ℕ → Finset V) (t : ℕ) :
    G.IsSupersolution γ m (G.chargedIter γ m U y t) := by
  induction t with
  | zero => exact hy
  | succ t ih =>
    have hle : ∀ R, G.chargedIter γ m U y (t + 1) R ≤ G.chargedIter γ m U y t R := fun R => by
      rw [chargedIter_succ]
      split_ifs
      · exact ih.2 R
      · exact le_rfl
    have hnn : ∀ R, 0 ≤ G.chargedIter γ m U y (t + 1) R := fun R => by
      rw [chargedIter_succ]
      split_ifs
      · exact chargedPhiAtShares_nonneg (fun R p => (hm R p).le) hγ.nonneg ih.1 R
      · exact ih.1 R
    refine ⟨hnn, fun R => ?_⟩
    have hmono : G.chargedPhiAtShares γ m (G.chargedIter γ m U y (t + 1)) R
        ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U y t) R :=
      chargedPhiAtShares_mono hm hle (fun R p => prodCharge_pos_of_pos_charge hγ hnn p) R
    conv_rhs => rw [chargedIter_succ]
    split_ifs
    · exact hmono
    · exact hmono.trans (ih.2 R)

/-- Along every schedule, the iteration from a supersolution moves down. Here `γ` is a positive
charge and `m` unnormalised shares. -/
theorem chargedIter_succ_le_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hy : G.IsSupersolution γ m y) (U : ℕ → Finset V) (t : ℕ) :
    G.chargedIter γ m U y (t + 1) ≤ G.chargedIter γ m U y t := by
  intro R
  rw [chargedIter_succ]
  split_ifs
  · exact (isSupersolution_chargedIter hγ hm hy U t).2 R
  · exact le_rfl

/-- **Invariance of subsolutions.** Along every schedule, every state of the iteration from a
subsolution is a subsolution, at a positive charge and positive unnormalised shares. -/
theorem isSubsolution_chargedIter (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hx : G.IsSubsolution γ m x) (U : ℕ → Finset V) (t : ℕ) :
    G.IsSubsolution γ m (G.chargedIter γ m U x t) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    have hle : ∀ R, G.chargedIter γ m U x t R ≤ G.chargedIter γ m U x (t + 1) R := fun R => by
      rw [chargedIter_succ]
      split_ifs
      · exact ih.2 R
      · exact le_rfl
    refine ⟨fun R => (ih.1 R).trans (hle R), fun R => ?_⟩
    have hmono : G.chargedPhiAtShares γ m (G.chargedIter γ m U x t) R
        ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U x (t + 1)) R :=
      chargedPhiAtShares_mono hm hle (fun R p => prodCharge_pos_of_pos_charge hγ ih.1 p) R
    conv_lhs => rw [chargedIter_succ]
    split_ifs
    · exact hmono
    · exact (ih.2 R).trans hmono

/-- Along every schedule, the iteration from a subsolution moves up. Here `γ` is a positive charge
and `m` unnormalised shares. -/
theorem chargedIter_le_succ_of_isSubsolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hx : G.IsSubsolution γ m x) (U : ℕ → Finset V) (t : ℕ) :
    G.chargedIter γ m U x t ≤ G.chargedIter γ m U x (t + 1) := by
  intro R
  rw [chargedIter_succ]
  split_ifs
  · exact (isSubsolution_chargedIter hγ hm hx U t).2 R
  · exact le_rfl

/-- **A limit along a fair schedule is a fixed point.** If the iteration from any start converges
to a nonnegative state along a fair schedule, at a positive charge and positive unnormalised shares,
the limit is a fixed point. -/
theorem isNonnegFixedPoint_of_tendsto_chargedIter (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {U : ℕ → Finset V} (hU : IsFair U) {x₀ z : V → ℝ}
    (hz : ∀ S, 0 ≤ z S) (h : Tendsto (G.chargedIter γ m U x₀) atTop (𝓝 z)) :
    G.IsNonnegFixedPoint γ m z := by
  refine ⟨hz, fun R => ?_⟩
  have h1 : Tendsto (fun t => G.chargedIter γ m U x₀ (t + 1) R) atTop (𝓝 (z R)) :=
    ((continuous_apply R).tendsto z).comp (h.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun t => G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R) atTop
      (𝓝 (G.chargedPhiAtShares γ m z R)) :=
    (continuousAt_chargedPhiAtShares hγ hm hz R).tendsto.comp h
  have hfreq : ∃ᶠ t in atTop,
      G.chargedIter γ m U x₀ (t + 1) R = G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R := by
    rw [Filter.frequently_atTop]
    intro t
    obtain ⟨s, hs, hR⟩ := hU R t
    exact ⟨s, hs, by rw [chargedIter_succ, if_pos hR]⟩
  exact (tendsto_nhds_unique_of_frequently_eq h1 h2 hfreq).symm

/-- **Convergence from a subsolution.** Along a fair schedule, at a positive charge and positive
unnormalised shares, the iteration from a subsolution converges to the fixed point, where there is
one. -/
theorem tendsto_chargedIter_of_isSubsolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {U : ℕ → Finset V} (hU : IsFair U) (hx : G.IsSubsolution γ m x) :
    Tendsto (G.chargedIter γ m U x) atTop (𝓝 Γ) := by
  have hbdd : ∀ t, G.chargedIter γ m U x t ≤ Γ := fun t =>
    le_of_isSubsolution_of_isSupersolution hγ hm (isSubsolution_chargedIter hγ hm hx U t)
      hΓ.isSupersolution
  have hmono : ∀ R, Monotone fun t => G.chargedIter γ m U x t R := fun R =>
    monotone_nat_of_le_succ fun t => chargedIter_le_succ_of_isSubsolution hγ hm hx U t R
  have hbddR : ∀ R, BddAbove (Set.range fun t => G.chargedIter γ m U x t R) := fun R =>
    ⟨Γ R, by rintro _ ⟨t, rfl⟩; exact hbdd t R⟩
  set z : V → ℝ := fun R => ⨆ t, G.chargedIter γ m U x t R with hzdef
  have hlim : Tendsto (G.chargedIter γ m U x) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun R => tendsto_atTop_ciSup (hmono R) (hbddR R)
  have hz : ∀ R, 0 ≤ z R := fun R =>
    (hx.1 R).trans (le_ciSup (f := fun t => G.chargedIter γ m U x t R) (hbddR R) 0)
  have hfix := isNonnegFixedPoint_of_tendsto_chargedIter hγ hm hU hz hlim
  have hzΓ : z ≤ Γ := fun R => ciSup_le fun t => hbdd t R
  have hΓz : Γ ≤ z :=
    le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution hfix.isSupersolution
  rwa [le_antisymm hzΓ hΓz] at hlim

/-- **Convergence from a supersolution.** Along a fair schedule, at a positive charge and positive
unnormalised shares, the iteration from a supersolution converges to the fixed point, where there is
one. -/
theorem tendsto_chargedIter_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {U : ℕ → Finset V} (hU : IsFair U) (hy : G.IsSupersolution γ m y) :
    Tendsto (G.chargedIter γ m U y) atTop (𝓝 Γ) := by
  have hbdd : ∀ t, Γ ≤ G.chargedIter γ m U y t := fun t =>
    le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution
      (isSupersolution_chargedIter hγ hm hy U t)
  have hanti : ∀ R, Antitone fun t => G.chargedIter γ m U y t R := fun R =>
    antitone_nat_of_succ_le fun t => chargedIter_succ_le_of_isSupersolution hγ hm hy U t R
  have hbddR : ∀ R, BddBelow (Set.range fun t => G.chargedIter γ m U y t R) := fun R =>
    ⟨Γ R, by rintro _ ⟨t, rfl⟩; exact hbdd t R⟩
  set z : V → ℝ := fun R => ⨅ t, G.chargedIter γ m U y t R with hzdef
  have hlim : Tendsto (G.chargedIter γ m U y) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun R => tendsto_atTop_ciInf (hanti R) (hbddR R)
  have hΓz : Γ ≤ z := fun R => le_ciInf fun t => hbdd t R
  have hz : ∀ R, 0 ≤ z R := fun R => (hΓ.1 R).trans (hΓz R)
  have hfix := isNonnegFixedPoint_of_tendsto_chargedIter hγ hm hU hz hlim
  have hzΓ : z ≤ Γ :=
    le_of_isSubsolution_of_isSupersolution hγ hm hfix.isSubsolution hΓ.isSupersolution
  rwa [le_antisymm hzΓ hΓz] at hlim

end Iteration

/-! ### One-evaluation checks -/

section Checks

variable {γ γ' m : ∀ R, G.Production R → ℝ} {x y y' : V → ℝ}

/-- **The structural bound is a supersolution** on a productive skeleton, at a positive charge and
positive unnormalised shares: keeping only the witness production in the harmonic sum gives
`Φ_{γ,m}(bnd_{γ,m})(R) ≤ (n_R/m_{p^wit})·γ_{bnd}(p^wit) = bnd_{γ,m}(R)`. -/
theorem isSupersolution_structuralBound (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) : G.IsSupersolution γ m (G.structuralBound γ m) := by
  have hB := G.structuralBound_nonneg hγ.nonneg (fun R p => (hm R p).le)
  refine ⟨hB, fun R => ?_⟩
  set p := G.witnessProduction hG R with hp
  have hw : ∀ q : G.Production R, 0 < G.prodCharge γ (G.structuralBound γ m) q := fun q =>
    prodCharge_pos_of_pos_charge hγ hB q
  have hterm : 0 < m R p * (G.prodCharge γ (G.structuralBound γ m) p)⁻¹ :=
    mul_pos (hm R p) (inv_pos.2 (hw p))
  have hsingle : m R p * (G.prodCharge γ (G.structuralBound γ m) p)⁻¹
      ≤ ∑ q : G.Production R, m R q * (G.prodCharge γ (G.structuralBound γ m) q)⁻¹ :=
    Finset.single_le_sum (f := fun q => m R q * (G.prodCharge γ (G.structuralBound γ m) q)⁻¹)
      (fun q _ => mul_nonneg (hm R q).le (inv_nonneg.2 (hw q).le)) (Finset.mem_univ p)
  rw [chargedPhiAtShares_apply]
  calc (G.n R : ℝ) / ∑ q : G.Production R, m R q * (G.prodCharge γ (G.structuralBound γ m) q)⁻¹
      ≤ (G.n R : ℝ) / (m R p * (G.prodCharge γ (G.structuralBound γ m) p)⁻¹) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hterm hsingle
    _ = (G.n R : ℝ) / m R p * G.prodCharge γ (G.structuralBound γ m) p := by
        rw [div_mul_eq_div_div, div_inv_eq_mul]
    _ = G.structuralBound γ m R := by
        rw [G.structuralBound_recursion γ m hG, prodCharge]

/-- **Scaling a supersolution up.** At a positive charge and positive unnormalised shares, `a·y` is
a supersolution for every supersolution `y` and every `a ≥ 1`. -/
theorem isSupersolution_smul_of_one_le (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hy : G.IsSupersolution γ m y) {a : ℝ} (ha : 1 ≤ a) : G.IsSupersolution γ m (a • y) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hay : ∀ S, 0 ≤ (a • y) S := fun S => mul_nonneg ha0.le (hy.1 S)
  refine ⟨hay, fun R => ?_⟩
  calc G.chargedPhiAtShares γ m (a • y) R ≤ G.chargedPhiAtShares (a • γ) m (a • y) R :=
        chargedPhiAtShares_le_chargedPhiAtShares hm (fun R p =>
            le_mul_of_one_le_left (hγ.nonneg R p) ha)
          (fun _ => le_rfl) (fun R p => prodCharge_pos_of_pos_charge hγ hay p) R
    _ = a * G.chargedPhiAtShares γ m y R := chargedPhiAtShares_smul a γ m y R
    _ ≤ a * y R := mul_le_mul_of_nonneg_left (hy.2 R) ha0.le

/-- **Lowering the charge keeps a supersolution.** A supersolution at a charge `γ' ≥ γ` is a
supersolution at `γ`, at a positive charge `γ` and positive unnormalised shares. -/
theorem isSupersolution_of_charge_le (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hle : γ ≤ γ') (hy : G.IsSupersolution γ' m y) : G.IsSupersolution γ m y :=
  ⟨hy.1, fun R => (chargedPhiAtShares_le_chargedPhiAtShares hm (fun R p =>
      hle R p) (fun _ => le_rfl)
    (fun _ p => prodCharge_pos_of_pos_charge hγ hy.1 p) R).trans (hy.2 R)⟩

/-- **Rescaling a supersolution with its charge.** If `y` is a supersolution at the charge
`a⁻¹·γ` with `a > 0`, then `a·y` is a supersolution at `γ`. -/
theorem isSupersolution_smul_of_inv_smul {a : ℝ} (ha : 0 < a)
    (hy : G.IsSupersolution (a⁻¹ • γ) m y) : G.IsSupersolution γ m (a • y) := by
  refine ⟨fun S => mul_nonneg ha.le (hy.1 S), fun R => ?_⟩
  have h := chargedPhiAtShares_smul a (a⁻¹ • γ) m y R
  rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (hy.2 R) ha.le

/-- **The minimum of two supersolutions** is a supersolution, at a positive charge and positive
unnormalised shares. -/
theorem isSupersolution_inf (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hy : G.IsSupersolution γ m y) (hy' : G.IsSupersolution γ m y') :
    G.IsSupersolution γ m (y ⊓ y') := by
  have hnn : ∀ S, 0 ≤ (y ⊓ y') S := fun S => le_inf (hy.1 S) (hy'.1 S)
  have hw : ∀ R (p : G.Production R), 0 < G.prodCharge γ (y ⊓ y') p := fun R p =>
    prodCharge_pos_of_pos_charge hγ hnn p
  refine ⟨hnn, fun R => le_inf ?_ ?_⟩
  · exact (chargedPhiAtShares_mono hm (fun S => inf_le_left) hw R).trans (hy.2 R)
  · exact (chargedPhiAtShares_mono hm (fun S => inf_le_right) hw R).trans (hy'.2 R)

/-- **Zero is a subsolution**, at a nonnegative function in place of the charge and nonnegative
unnormalised shares. -/
theorem isSubsolution_zero (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) : G.IsSubsolution γ m 0 :=
  ⟨fun _ => le_rfl, chargedPhiAtShares_nonneg hm hγ fun _ => le_rfl⟩

/-- **The least charge is a constant subsolution** on a skeleton, at a positive charge and positive
subnormalised shares. -/
theorem isSubsolution_const_leastCharge [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hsub : G.IsShareSubnormalized m) : G.IsSubsolution γ m fun _ => G.leastCharge γ := by
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  refine ⟨fun _ => hc.le, fun R =>
      le_chargedPhiAtShares_of_le_prodCharge hm hsub hc fun p => ?_⟩
  simp only [prodCharge]
  exact le_add_of_le_of_nonneg (leastCharge_le γ R p)
    (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) hc.le)

/-- **Raising the charge keeps a subsolution.** A subsolution at a positive charge `γ' ≤ γ` is a
subsolution at `γ`, at positive unnormalised shares. -/
theorem isSubsolution_of_charge_le (hγ' : G.IsPositiveCharge γ') (hm : G.IsUnnormalizedShares m)
    (hle : γ' ≤ γ) (hx : G.IsSubsolution γ' m x) : G.IsSubsolution γ m x :=
  ⟨hx.1, fun R => (hx.2 R).trans (chargedPhiAtShares_le_chargedPhiAtShares hm (fun R p => hle R p)
    (fun _ => le_rfl) (fun _ p => prodCharge_pos_of_pos_charge hγ' hx.1 p) R)⟩

end Checks

/-! ### Supersolutions force productivity -/

section Gate

variable {γ m : ∀ R, G.Production R → ℝ} {y : V → ℝ}

/-- **A supersolution forces productivity** at a positive charge and positive subnormalised
shares. At a non-productive rule minimising `y` over the non-productive rules, every
production references a non-productive rule, so every production charge is at least `c + y(R)` for a
floor `c > 0` of the charge, and the floor at subnormalised shares gives `y(R) ≥ c + y(R)`. -/
theorem productive_of_isSupersolution (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hsub : G.IsShareSubnormalized m) (hy : G.IsSupersolution γ m y) : G.Productive := by
  classical
  by_contra hcon
  have hne : (Finset.univ.filter fun R => ¬ G.IsProductive R).Nonempty := by
    obtain ⟨R, hR⟩ := not_forall.mp hcon
    exact ⟨R, Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩⟩
  obtain ⟨R₀, hR₀, hmin⟩ := Finset.exists_min_image _ y hne
  have hR₀' : ¬ G.IsProductive R₀ := (Finset.mem_filter.1 hR₀).2
  obtain ⟨c, hc, hcle⟩ := hγ.exists_floor
  have hbound : c + y R₀ ≤ G.chargedPhiAtShares γ m y R₀ := by
    refine le_chargedPhiAtShares_of_le_prodCharge hm hsub (add_pos_of_pos_of_nonneg
        hc (hy.1 R₀))
      fun p => ?_
    have hchild : ∃ S, G.mult R₀ p S ≠ 0 ∧ ¬ G.IsProductive S := by
      by_contra h
      exact hR₀' (.step p fun S hS => not_not.1 fun hn => h ⟨S, hS, hn⟩)
    obtain ⟨S, hS, hSnp⟩ := hchild
    have hyS : y R₀ ≤ y S := hmin S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSnp⟩)
    have hsingle : (G.mult R₀ p S : ℝ) * y S ≤ ∑ T, (G.mult R₀ p T : ℝ) * y T :=
      Finset.single_le_sum (f := fun T => (G.mult R₀ p T : ℝ) * y T)
        (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 T)) (Finset.mem_univ S)
    have hmS : (1 : ℝ) ≤ G.mult R₀ p S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
    have hyS' : y S ≤ (G.mult R₀ p S : ℝ) * y S := le_mul_of_one_le_left (hy.1 S) hmS
    simp only [prodCharge]
    linarith [hcle R₀ p]
  linarith [hy.2 R₀]

/-- **A supersolution at a share vector forces productivity**, at a positive charge. -/
theorem productive_of_isSupersolution_of_isShareVector (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (hy : G.IsSupersolution γ m y) : G.Productive :=
  productive_of_isSupersolution hγ hm.1 (IsShareSubnormalized.of_isShareNormalized hm.2) hy

end Gate

end ChargedSolveBracket

section

open PricedGrammars.Skeleton
variable {V : Type*} [Fintype V]

/-- **Every share vector of the preconditioned skeleton is the restriction of a share vector**:
extended by equal shares at the rules the start does not reach. -/
theorem Skeleton.exists_isShareVector_restrictProdFun_eq (G : Skeleton V) (s : V)
    {m' : (G.precondition s).ProdFun} (hm' : (G.precondition s).IsShareVector m') :
    ∃ m : G.ProdFun, G.IsShareVector m ∧ G.restrictProdFun s m = m' := by
  classical
  refine ⟨fun R p => if h : R ∈ G.reachSet s then m' ⟨R, h⟩ p else 1,
    ⟨fun R p => ?_, fun R => ?_⟩, ?_⟩
  · by_cases h : R ∈ G.reachSet s
    · simp only [dif_pos h]; exact hm'.1 ⟨R, h⟩ p
    · simp only [dif_neg h]; exact one_pos
  · by_cases h : R ∈ G.reachSet s
    · simp only [dif_pos h]; exact hm'.2 ⟨R, h⟩
    · simp only [dif_neg h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rfl
  · funext R p
    exact dif_pos R.2

end

end PricedGrammars
