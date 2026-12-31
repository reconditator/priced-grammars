/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ConstrainedStartRow
public import PricedGrammars.StructureChange.CounterAutomata

/-!
# The counter skeleton: the law of a size-class factor and its share vector

Let `G` be a grammar with start `s`, `J ≥ 1` a bound and `P` a law of `G`. The *counter skeleton*
is the grammar `G` constrained by the node counter saturating at `J`, preconditioned: its rules are
the copies `(R, k)` of the rules of `G` by the size class `k ∈ {1, …, J}` (`J` saturated), its
productions the copies `(p, k_1, …, k_r)` of `(R, k)` with `min(1 + Σ_i k_i, J) = k`, with a
fresh start `s_J → (s, k)` for every class, restricted to its productive part.

For a factor `f` on the size classes, the *law of `f`* on the counter skeleton has the start row
`P_𝒜(s, k)·f(k) / Σ_{k'} P_𝒜(s, k')·f(k')` (`P_𝒜(s, k)` the probability under `P` that a derivation
from `s` has size class `k`), and below the start the rows of `P` conditioned on the size class. It
is the law whose derivations, with the counter forgotten, carry `P(τ)·f(min(|τ|, J))` normalised:
`P` within every size, one factor per class. Its *share vector* at a positive charge of the counter
skeleton is the share vector the chart reads off that law.

## Main definitions

* `Skeleton.counterSkeleton G s J hs`, `counterStart G s J hs` — the counter skeleton and its
  start, formed under the proof `hs` that the fresh start of the constrained grammar derives.
* `Skeleton.counterRows G s J hs P f` — the rows of the class factor `f` on the constrained
  grammar of the node counter (where derivations are forgotten); the law `counterLaw` is these
  rows.
* `Skeleton.counterLaw G s J hs P f` — the law of the class factor `f` on the counter skeleton.
* `Skeleton.counterShares G s J hs γ' P f` — its share vector at a charge `γ'` of the counter
  skeleton (the lifted charge `(G.nodeCounter J).liftedCharge s hs γ γ₀`, or a re-based
  family's).
* `Skeleton.positiveClasses J f` — the classes where a factor is positive.
* `Skeleton.maskedCounterSkeleton`, `maskedCounterStart`, `maskedCounterLaw`,
  `maskedCounterShares` — the same with the fresh start masked to a kept set of classes (for a
  factor with zeros).

## Main results

* `Skeleton.counterLaw_copy` — the rows below the start of the law of a class factor are
  the rows of the base conditioned on the size class; they do not depend on the factor.
* `Skeleton.isPositiveCharge_counterLiftedCharge` — the lifted charge of an admissible grammar is,
  at every positive start value, a positive charge of the counter skeleton.
* `Skeleton.counterSkeleton_child_lt` — below the saturated class, every child index of a
  production of a copy is below the copy's index.
* `Skeleton.counterLaw_copy_eq_derivationMeasure` — the rows below the start through the derivation
  measure of a proper subcritical base.

## Modeling decisions

* **Pricing coordinates.** The law of a class factor names a target law; it is never installed as
  rows. A generator draws it from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`); `counterShares`, the share vector the chart reads off the law
  at a positive charge of the counter skeleton, whose pricing output is the law, is its door share
  vector, not formed. No probability of `G` is edited.
* **The factor is read on classes `1, …, J`.** `f : ℕ → ℝ` is read at the class `k + 1` of the
  index `k`; the saturated class reads `f J`, which is the common value of a factor constant from
  `J` on.
* **The mask is a kept set of accepting states.** The counter skeleton masked at the start to a kept
  set `F` of classes is the constrained grammar of `(G.nodeCounter J).keepAccepting F`: its fresh
  start has one production per kept class that a derivation from the start attains, and the
  preconditioning drops the copies reached only from the masked classes. The rows below the start
  are those of the unmasked skeleton.
* **The preconditioned skeleton.** Laws, charges and shares live on the productive restriction
  preconditioned at the fresh start, where the chart theorems apply. The restriction is formed
  only under the proof `hs` that the fresh start derives (the constraint is not refused); every
  definition here takes it.

## Scope

Definitions and their unfolding, the index bound below the saturated class, and the rows below
the start read through the base's derivation measure. That the law of a class factor is proper,
strictly positive and subcritical, that its forgetting image is the base derivation law scaled
class by class by the factor and renormalised, and that its share vector exists and is unique, are
not proved here.

## Tags

node counter, counter skeleton, size class, class factor, start row, chart, share vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The counter skeleton -/

/-- **The counter skeleton** of `G` at the start `s` and the bound `J`: the grammar constrained by
the node counter saturating at `J`, restricted to its productive part and preconditioned at the
fresh start. Its rules are the copies `(R, k)` of the rules by the size class and the fresh start;
its productions are the copies `(p, k_1, …, k_r)` of `(R, k)` with `min(1 + Σ_i k_i, J) = k` and
one fresh start production per attainable class. It is formed under the proof `hs` that the fresh
start derives; no junk value. -/
noncomputable abbrev counterSkeleton (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) :
    Skeleton ((G.nodeCounter J).ConstrainedRule s hs) :=
  (G.nodeCounter J).constrainedGrammar s hs

/-- **The start of the counter skeleton**: the fresh start rule. No junk value. -/
noncomputable abbrev counterStart (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) :
    (G.nodeCounter J).ConstrainedRule s hs :=
  (G.nodeCounter J).constrainedStart s hs

/-- **The rows of a class factor on the counter skeleton**, the constrained grammar of the node
counter on which derivations are forgotten by `constrainedForget`: the start row
`P_𝒜(s, k)·f(k) / Σ_{k'} P_𝒜(s, k')·f(k')` (`P_𝒜` the evaluation probabilities of the node counter
under `P`) and below the start the rows of `P` conditioned on the size class, as in `counterLaw`.
The factor `f` is read at the class `k + 1` of the index `k`. This names a target law; it is never
installed as rows. JUNK VALUES: those of `startRowRawRows` and `rootStateStartRow`. -/
noncomputable def counterRows (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (P : G.ProdFun) (f : ℕ → ℝ) :
    (G.counterSkeleton s J hs).ProdFun :=
  (G.nodeCounter J).startRowRows s hs P
    ((G.nodeCounter J).rootStateStartRow s P fun k => f ((k : ℕ) + 1))

/-- **The law of a class factor on the counter skeleton**: the start row
`P_𝒜(s, k)·f(k) / Σ_{k'} P_𝒜(s, k')·f(k')` over the classes `k = 1, …, J` (`P_𝒜` the evaluation
probabilities of the node counter under `P`: under a proper
subcritical `P`, the probability that a derivation from `s` has size `k` for `k < J`, size at least
`J` for `k = J`), and below the start the rows of `P` conditioned on the size class,
`P(p|R)·Π_i P_𝒜(S_i, k_i) / P_𝒜(R, k)`. The factor `f` is read at the class `k + 1` of the index
`k`. It is `counterRows` under the name the ramp's statements use (an `abbrev`). This names a
target law; it is never installed as rows, and its door share vector is `counterShares`.
JUNK VALUES: those of `startRowRawRows` and `rootStateStartRow` (the
start row is `0` when the normaliser vanishes). -/
noncomputable abbrev counterLaw (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (P : G.ProdFun) (f : ℕ → ℝ) :
    (G.counterSkeleton s J hs).ProdFun :=
  G.counterRows s J hs P f

/-- **The share vector of a class factor on the counter skeleton** at a charge `γ'` of the counter
skeleton: the share vector the chart reads off the law of the class factor at `γ'`. At the charge
lifted by copying `(G.nodeCounter J).liftedCharge s hs γ γ₀`, for `G` admissible with start `s` at
the charge `γ`, a start value `γ₀ > 0`, a positive factor `f` and a proper, strictly positive,
subcritical `P`, this is the door share vector: its pricing output is the law of the class factor
(`Skeleton.counterLaw_stage_pricing`). A family's own charge of the counter skeleton is another
choice of `γ'`. It inherits the junk values of `chartInv` and `counterLaw`. -/
noncomputable def counterShares (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s)
    (γ' : (G.counterSkeleton s J hs).ProdFun)
    (P : G.ProdFun) (f : ℕ → ℝ) : (G.counterSkeleton s J hs).ProdFun :=
  (G.counterSkeleton s J hs).chartInv γ' (G.counterLaw s J hs P f)

variable {G}

/-- **The rows of the law of a class factor below the start** are the rows of `P` conditioned on the
size class, `P(p|R)·Π_i P_𝒜(S_i, k_i) / P_𝒜(R, k)`, `P_𝒜` the evaluation probabilities of the node
counter under `P`; they do not read the factor. Here the counter is not refused at the start `s`. -/
theorem counterLaw_copy (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s)
    (P : G.ProdFun) (f : ℕ → ℝ) (x : Σ _ : V, Fin J)
    (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs))
    (e : (G.counterSkeleton s J hs).Production ⟨some x, h⟩) :
    G.counterLaw s J hs P f ⟨some x, h⟩ e =
      P x.1 e.1.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
        (G.nodeCounter J).evalProb P y.1 (e.1.2 y)) / (G.nodeCounter J).evalProb P x.1 x.2 :=
  rfl

/-- **The lifted charge of an admissible grammar is a positive charge of the counter skeleton** at
every positive start value. Here the counter is not refused at the start `s`. -/
theorem isPositiveCharge_counterLiftedCharge (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (G.counterSkeleton s J hs).IsPositiveCharge ((G.nodeCounter J).liftedCharge s hs γ γ₀) :=
  (G.nodeCounter J).isPositiveCharge_liftedCharge_of_isAdmissibleGrammar s hs hadm hγ₀

/-! ### The counter skeleton masked at the start -/

/-- **The positive classes of a factor**: the indices `k` (classes `k + 1`) at which `f` is
positive. No junk value. -/
noncomputable def positiveClasses (J : ℕ) (f : ℕ → ℝ) : Finset (Fin J) :=
  Finset.univ.filter fun k => 0 < f ((k : ℕ) + 1)

/-- Membership in the positive classes. -/
@[simp]
theorem mem_positiveClasses (J : ℕ) (f : ℕ → ℝ) (k : Fin J) :
    k ∈ positiveClasses J f ↔ 0 < f ((k : ℕ) + 1) := by
  simp [positiveClasses]

variable (G)

/-- **The counter skeleton masked at the start to a kept set of classes** `F`: the grammar
constrained by the node counter with its accepting states restricted to `F`, restricted to its
productive part and preconditioned at the fresh start. Its fresh start keeps the productions of the
classes in `F`; the copies reached only from the masked classes are dropped. At `F` the positive
classes of a factor it is the skeleton of that factor's law when the factor has zeros. It is
formed under the proof `hs` that some kept class is attained by a derivation from `s` (the fresh
start derives); no junk value. -/
noncomputable abbrev maskedCounterSkeleton (s : V) (J : ℕ) [NeZero J] (F : Finset (Fin J))
    (hs : ¬ ((G.nodeCounter J).keepAccepting F).IsConstrainRefused s) :
    Skeleton (((G.nodeCounter J).keepAccepting F).ConstrainedRule s hs) :=
  ((G.nodeCounter J).keepAccepting F).constrainedGrammar s hs

/-- **The start of the masked counter skeleton**: the fresh start rule. No junk value. -/
noncomputable abbrev maskedCounterStart (s : V) (J : ℕ) [NeZero J] (F : Finset (Fin J))
    (hs : ¬ ((G.nodeCounter J).keepAccepting F).IsConstrainRefused s) :
    ((G.nodeCounter J).keepAccepting F).ConstrainedRule s hs :=
  ((G.nodeCounter J).keepAccepting F).constrainedStart s hs

/-- **The law of a class factor on the masked counter skeleton**: the start row
`P_𝒜(s, k)·f(k) / Σ_{k' ∈ F} P_𝒜(s, k')·f(k')` over the kept classes (`P_𝒜` the evaluation
probabilities of the node counter under `P`), and below the start the rows of `P` conditioned on the
size class (the same as on the unmasked skeleton). The factor `f` is read at the class `k + 1` of
the index `k`. This names a target law; it is never installed as rows, and its door share vector is
`maskedCounterShares`. JUNK VALUES: those of `counterLaw`. -/
noncomputable def maskedCounterLaw (s : V) (J : ℕ) [NeZero J] (F : Finset (Fin J))
    (hs : ¬ ((G.nodeCounter J).keepAccepting F).IsConstrainRefused s)
    (P : G.ProdFun) (f : ℕ → ℝ) : (G.maskedCounterSkeleton s J F hs).ProdFun :=
  ((G.nodeCounter J).keepAccepting F).startRowRows s hs P
    (((G.nodeCounter J).keepAccepting F).rootStateStartRow s P fun k => f ((k : ℕ) + 1))

/-- **The share vector of a class factor on the masked counter skeleton** at a charge `γ'` of the
masked skeleton (the lifted charge
`((G.nodeCounter J).keepAccepting F).liftedCharge s hs γ γ₀`, or a family's own charge): the share
vector the chart reads off the law of the class factor at `γ'`. It inherits the junk values of
`chartInv` and `maskedCounterLaw`. -/
noncomputable def maskedCounterShares (s : V) (J : ℕ) [NeZero J] (F : Finset (Fin J))
    (hs : ¬ ((G.nodeCounter J).keepAccepting F).IsConstrainRefused s)
    (γ' : (G.maskedCounterSkeleton s J F hs).ProdFun) (P : G.ProdFun) (f : ℕ → ℝ) :
    (G.maskedCounterSkeleton s J F hs).ProdFun :=
  (G.maskedCounterSkeleton s J F hs).chartInv γ' (G.maskedCounterLaw s J F hs P f)

variable {G}

/-! ### The productions of a copy below the saturated class -/

/-- **Below the saturated class a copy references only lower classes**: at a copy of index `k` with
class `k + 1 < J`, every reference of every production of the counter skeleton carries an index
below `k`. Here the counter is not refused at the start `s`. -/
theorem counterSkeleton_child_lt (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s)
    (x : Σ _ : V, Fin J)
    (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs))
    (e : (G.counterSkeleton s J hs).Production ⟨some x, h⟩) (hx : (x.2 : ℕ) + 1 < J)
    (y : Σ S, Fin (G.mult x.1 e.1.1 S)) : (e.1.2 y : ℕ) < x.2 := by
  have hstep : (G.nodeCounter J).step x.1 e.1.1 e.1.2 = x.2 := 
    (Finset.mem_filter.1
      (((TreeAutomaton.productStart G (Fin J) s).mem_keptProductiveMask _).1 e.2).1).2
  have hv := nodeCounter_step_val J x.1 e.1.1 e.1.2
  rw [hstep] at hv
  have hy : (e.1.2 y : ℕ) + 1 ≤ ∑ z, ((e.1.2 z : ℕ) + 1) :=
    Finset.single_le_sum (f := fun z => ((e.1.2 z : ℕ) + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ y)
  omega

section DerivationMeasure

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
include hP hsub

/-- **The rows of the law of a class factor below the start, through the base's derivation
measure**: `P(p|R)·Π_i p_{S_i}(k_i) / p_R(k)`, `p_R(k)` the probability under `P` that a derivation
from `R` has `min(|τ|, J) = k + 1`; the factor does not appear. Here `P` is proper and subcritical,
`J` is positive, and the counter is not refused at `s`. -/
theorem counterLaw_copy_eq_derivationMeasure (s : V) (J : ℕ) [NeZero J]
    (hs : ¬ (G.nodeCounter J).IsConstrainRefused s) (f : ℕ → ℝ) (x : Σ _ : V, Fin J)
    (h : some x ∈ (TreeAutomaton.productStart G (Fin J) s).keptReachSet
      ((G.nodeCounter J).constraintKept s) none
      ((G.nodeCounter J).isMaskProductive_of_not_isConstrainRefused hs))
    (e : (G.counterSkeleton s J hs).Production ⟨some x, h⟩) :
    G.counterLaw s J hs P f ⟨some x, h⟩ e =
      P x.1 e.1.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
        (G.derivationMeasure P hP y.1
          {τ | min (DerivationLaw.nodeCount τ) J = (e.1.2 y : ℕ) + 1}).toReal) /
        (G.derivationMeasure P hP x.1
          {τ | min (DerivationLaw.nodeCount τ) J = (x.2 : ℕ) + 1}).toReal := by
  rw [counterLaw_copy]
  simp only [nodeCounter_evalProb_eq J hP hsub]

end DerivationMeasure

end Skeleton

end PricedGrammars
