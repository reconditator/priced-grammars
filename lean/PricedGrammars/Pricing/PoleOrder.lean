/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The pole order and the leading coefficient of the discounted expected charge

Let `Q` be a law on a skeleton, `M_Q` its mean matrix and `ρ = ρ(M_Q)`. As the share scale `𝔰`
decreases to `ρ`, the discounted expected charge `Γ̄^{γ,𝔰}_Q(R)` of a rule may blow up; its rate
is governed by the components of the condensation whose block of `M_Q` has spectral radius
exactly `ρ`. This module defines the two numbers that describe that rate at every rule, and the
objects their recursion reads:

* the *radius bracket* `[X]` of a component `X`: one when `ρ(M_Q|_X) = ρ`, zero otherwise;
* the *pole order* `ord(R)`: the largest number of components of spectral radius `ρ` met along a
  chain of components, each reachable from the one before, starting at the component of `R`;
* the *leading coefficient* `lc(R)`, defined component by component up the condensation: on the
  component `X`, with the source
  `fd_X = [ord(X) = [X]]·d^γ_Q + Σ_{S strictly below X, ord(S) = ord(X) − [X]} M_Q(·, S)·lc(S)`,
  `lc|_X = v ⟨u, fd_X⟩_X / ⟨u, v⟩_X` when `[X] = 1` (`v`, `u` the right and left Perron vectors
  of the block) and `lc|_X = (ρI − M_Q|_X)⁻¹ fd_X` when `[X] = 0`.

Here `d^γ_Q` is the charge per node `Skeleton.chargePerNode`. That `(𝔰 − ρ)^{ord(R)}·Γ̄^{γ,𝔰}_Q(R)`
tends to `lc(R)` is not proved here.

## Main definitions

* `Skeleton.radiusBracket` — the bracket `[X]`.
* `Skeleton.poleOrder` — the pole order `ord(R)`.
* `Skeleton.leftPerronVector` — one chosen left Perron vector of the block of `M_Q` on `C`.
* `Skeleton.leadingBlockSolve` — the block step: the formula for `lc|_X` from a source on `X`.
* `Skeleton.leadingCoeff` — the leading coefficient `lc(R)`.
* `Skeleton.leadingSource` — the source `fd_X` on the component `X` of `R`.

## Main results

* `Skeleton.radiusBracket_eq_one_iff`, `Skeleton.radiusBracket_eq_zero_iff` — the bracket is one
  exactly at radius `ρ`; at a nonnegative law it is zero exactly below `ρ`.
* `Skeleton.poleOrder_eq` — the recursion `ord(R) = [X] + max_{S strictly below R} ord(S)`.
* `Skeleton.sum_radiusBracket_le_poleOrder`, `Skeleton.exists_sum_radiusBracket_eq_poleOrder` —
  the pole order is the largest number of components of radius `ρ` along a chain of components,
  each strictly below the one before, starting at the component of `R`: every chain meets at most
  `ord(R)` of them and some chain meets exactly `ord(R)`.
* `Skeleton.poleOrder_eq_of_mem_component`, `Skeleton.poleOrder_add_radiusBracket_le` — the pole
  order is constant on a component and `ord(S) + [X] ≤ ord(R)` for `S` strictly below `R`.
* `Skeleton.poleOrder_eq_zero_iff`, `Skeleton.poleOrder_eq_zero_iff_lt` — `ord(R) = 0` exactly
  when no component of radius `ρ` is reachable from `R` (at a nonnegative law: every reachable
  component has radius below `ρ`).
* `Skeleton.mem_cycComponents_of_radiusBracket_eq_one` — at a nonnegative law with `ρ > 0`, a
  component of radius `ρ` is cyclic, so it carries Perron vectors at a strictly positive law.
* `Skeleton.isLeftPerronVectorOn_leftPerronVector`, `Skeleton.IsLeftPerronVectorOn.eq_smul`,
  `Skeleton.sum_mul_pos_of_isPerronVectorOn` — on a cyclic component at a strictly positive law,
  the chosen left vector is a left Perron vector, left Perron vectors are unique up to a positive
  scale, and `⟨u, v⟩_C > 0`.
* `Skeleton.leadingBlockSolve_of_radiusBracket_eq_one` — at radius `ρ` the block step is
  `v ⟨u, f⟩_C / ⟨u, v⟩_C` for EVERY Perron pair `(u, v)`: it does not depend on the chosen pair.
* `Skeleton.isUnit_realRadius_smul_one_sub_blockOn`, `Skeleton.leadingBlockSolve_block_eq`,
  `Skeleton.leadingBlockSolve_eq_of_block_eq` — at a nonnegative law, below radius `ρ` the block
  system `ρ·y − M_Q|_C y = f` on `C` is invertible and the block step is its one solution on `C`.
* `Skeleton.leadingCoeff_eq`, `Skeleton.leadingSource_eq_of_mem_component`,
  `Skeleton.leadingCoeff_eq_of_mem_component` — `lc(R)` is the block step on the component of `R`
  with source `fd`, the source depends on the component only, and `lc` restricted to a component
  is one block step.
* `Skeleton.leadingCoeff_of_radiusBracket_eq_one` — at a strictly positive law with `ρ > 0`, on a
  component `X` of radius `ρ`, `lc|_X = v ⟨u, fd_X⟩_X / ⟨u, v⟩_X` at every Perron pair.
* `Skeleton.leadingCoeff_block_eq` — at a nonnegative law, on a component `X` of radius below
  `ρ`, `ρ·lc − M_Q|_X lc = fd_X` on `X`.
* `Skeleton.cycComponents_eq_empty_of_realRadius_eq_zero`,
  `Skeleton.component_eq_singleton_of_realRadius_eq_zero`,
  `Skeleton.radiusBracket_singleton_of_realRadius_eq_zero` — at a strictly positive law with `ρ = 0`
  (the last at a nonnegative one) no component is cyclic, every component is a single rule, and
  its bracket is one.
* `Skeleton.leadingCoeff_eq_leadingSource_of_realRadius_eq_zero`,
  `Skeleton.leadingCoeff_of_poleOrder_eq_one`, `Skeleton.leadingCoeff_of_poleOrder_ne_one` — at a
  strictly positive law with `ρ = 0`, `lc(R)` is the source on the component of `R` read at `R`: the
  charge per node when `ord(R) = 1`, and otherwise `Σ M_Q(R, S)·lc(S)` over the `S` strictly below
  `R` with `ord(S) = ord(R) − 1`; `Skeleton.leadingCoeff_theory_of_realRadius_eq_zero` — these facts
  in one statement.

## Modeling decisions

* **Readings of a law.** Every object is a function of the law `Q` (and the charge `γ`) given as
  data, through its mean matrix `M_Q` and its charge per node `d^γ_Q`; nothing here installs a law.
* **Components are `Finset`s of rules** (`Condensation.component`), and "strictly below"
  (`Condensation.StrictlyBelow`: reachable and outside the component) is the strict order of the
  condensation. A component's radius is `Matrix.componentRadius`, the real spectral radius of the
  zero-padded block, and `ρ` is `Matrix.realRadius` of `M_Q`.
* **The recursions are well-founded on the condensation.** `poleOrder` and `leadingCoeff` are
  defined at a rule `R` by recursion on the rules strictly below `R`, with the closure size
  (`Condensation.closureSize`, the number of rules reachable from `R`, `R` included) as the
  decreasing measure; it strictly decreases going strictly below
  (`Condensation.closureSize_lt_of_strictlyBelow`). The component-wise recursion is
  realised per rule: every rule of a component computes the same block step from the same source
  (`leadingCoeff_eq_of_mem_component`), so `lc` restricted to a component is one vector.
* **The pole order is the recursion, the chain is a theorem.** `ord(R)` is defined as the bracket
  of the component of `R` plus the largest pole order strictly below `R`; that this is the
  largest number of components of radius `ρ` along a chain is proved, a chain of components being
  represented by a list of rules each strictly below the one before (so the components met are
  distinct and each is reachable from the one before).
* **The block step reads chosen Perron vectors**: the choice `rightPerronVector` and the
  choice `leftPerronVector` made here (junk value `0` when the block has none). The formula is
  scale-free in both, so `leadingBlockSolve_of_radiusBracket_eq_one` gives the same value at every
  Perron pair.
* **The restriction `M_Q|_X` is the zero-padded block** `Matrix.blockOn`; below the radius the
  block step is `(ρ • 1 − M_Q.blockOn X)⁻¹` applied to the source zeroed off `X`. Its values on
  `X` are the solution of the block system on `X` (`leadingBlockSolve_block_eq`, with uniqueness
  `leadingBlockSolve_eq_of_block_eq`); its values off `X` are not read.
* **Natural subtraction** in `ord(X) − [X]` is exact, since `[X] ≤ ord(X)`
  (`radiusBracket_le_poleOrder`).

## Scope

* The definitions are made at every law `Q` and every charge. At a nonnegative law with `ρ = 0`
  every block has radius `0 = ρ`, so every component has bracket one and the pole order counts
  every component of the longest chain. At a strictly positive law with `ρ = 0` the values of `lc`
  are computed from the definition; no limit is stated for them.
* At a component of radius `ρ` the Perron data are proved to exist and to be scale-free only at a
  strictly positive law with `ρ > 0`. At a strictly positive law with `ρ = 0` every component is a
  single rule, any vector positive there serves, and the two chosen ones cancel in the block step;
  at other laws the chosen vectors may be junk values.
* Below the radius the invertibility of the block system is proved at a nonnegative law.
* No positivity, finiteness or sign of `lc` is proved here, and the limit
  `(𝔰 − ρ)^{ord(R)}·Γ̄^{γ,𝔰}_Q(R) → lc(R)` is not proved here
  (`Skeleton.leadingCoeff_pos_and_tendsto` has the limit and `lc(R) > 0`, at a positive charge and a
  proper strictly positive law with `ρ > 0`).

## Tags

pole order, leading coefficient, condensation, Perron vector, spectral radius, resolvent
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The bracket of a component and the pole order -/

open Classical in
/-- **The radius bracket** `[C]` of a set of rules `C` at a law `Q`: one when the block of the
mean matrix `M_Q` on `C` has spectral radius exactly `ρ(M_Q)`, zero otherwise. -/
noncomputable def radiusBracket (Q : G.ProdFun) (C : Finset V) : ℕ :=
  if (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius then 1 else 0

open Classical in
/-- **The pole order** `ord(R)` of a rule at a law `Q`: the largest number of components of
spectral radius `ρ(M_Q)` met along a chain of components, each strictly below the one before,
starting at the component of `R`. It is the bracket of the component of `R` plus the largest
pole order strictly below `R` (zero when nothing lies strictly below). -/
noncomputable def poleOrder (Q : G.ProdFun) (R : V) : ℕ :=
  G.radiusBracket Q (Condensation.component G R) +
    (Finset.univ.filter fun S => Condensation.StrictlyBelow G S R).attach.sup
      fun S => poleOrder Q S.1
termination_by Condensation.closureSize G R
decreasing_by exact Condensation.closureSize_lt_of_strictlyBelow G (Finset.mem_filter.1 S.2).2

/-! ### The left Perron vector and the block step -/

open Classical in
/-- **The left Perron vector of the block of `M_Q` on `C`**, one chosen left Perron vector
(`IsLeftPerronVectorOn`). JUNK VALUE: `0` when the block has none. -/
noncomputable def leftPerronVector (Q : G.ProdFun) (C : Finset V) : V → ℝ :=
  if h : ∃ u, G.IsLeftPerronVectorOn Q C u then h.choose else 0

open Classical in
/-- **The block step of the leading coefficient** on a component `C` with source `f`. When the
block of `M_Q` on `C` has spectral radius `ρ = ρ(M_Q)` it is the multiple of the right Perron
vector `v` of the block by `⟨u, f⟩_C / ⟨u, v⟩_C`, `u` the left Perron vector of the block;
otherwise it is `(ρI − M_Q|_C)⁻¹ f`, the restriction of `M_Q` to the rows and columns of `C`
realised as the zero-padded block and `f` read on `C`. It is read at the rules of `C`. -/
noncomputable def leadingBlockSolve (Q : G.ProdFun) (C : Finset V) (f : V → ℝ) : V → ℝ :=
  if G.radiusBracket Q C = 1 then
    fun R => G.rightPerronVector Q C R * (∑ T ∈ C, G.leftPerronVector Q C T * f T) /
      ∑ T ∈ C, G.leftPerronVector Q C T * G.rightPerronVector Q C T
  else
    ((G.meanMatrix Q).realRadius • 1 - (G.meanMatrix Q).blockOn (C : Set V))⁻¹ *ᵥ
      fun T => if T ∈ C then f T else 0

/-! ### The leading coefficient -/

open Classical in
/-- **The leading coefficient** `lc(R)` of the discounted expected charge at the charge `γ` and
the law `Q`, defined component by component up the condensation: on the component `X` of `R`,
`lc` is the block step (`leadingBlockSolve`) applied to the source
`[ord(X) = [X]]·d^γ_Q + Σ_{S strictly below X, ord(S) = ord(X) − [X]} M_Q(·, S)·lc(S)`
(`leadingSource`). -/
noncomputable def leadingCoeff (γ Q : G.ProdFun) (R : V) : ℝ :=
  G.leadingBlockSolve Q (Condensation.component G R)
    (fun T => (if G.poleOrder Q R = G.radiusBracket Q (Condensation.component G R) then
        G.chargePerNode γ Q T else 0) +
      ∑ S ∈ (Finset.univ.filter fun S => Condensation.StrictlyBelow G S R).attach,
        if G.poleOrder Q S.1 = G.poleOrder Q R - G.radiusBracket Q (Condensation.component G R)
        then G.meanMatrix Q T S.1 * leadingCoeff γ Q S.1 else 0) R
termination_by Condensation.closureSize G R
decreasing_by exact Condensation.closureSize_lt_of_strictlyBelow G (Finset.mem_filter.1 S.2).2

open Classical in
/-- **The source of the leading coefficient** on the component `X` of `R`:
`fd_X(T) = [ord(X) = [X]]·d^γ_Q(T) + Σ_{S strictly below X, ord(S) = ord(X) − [X]} M_Q(T, S)·lc(S)`.
-/
noncomputable def leadingSource (γ Q : G.ProdFun) (R : V) : V → ℝ := fun T =>
  (if G.poleOrder Q R = G.radiusBracket Q (Condensation.component G R) then
      G.chargePerNode γ Q T else 0) +
    ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R ∧
        G.poleOrder Q S = G.poleOrder Q R - G.radiusBracket Q (Condensation.component G R)),
      G.meanMatrix Q T S * G.leadingCoeff γ Q S

variable {G}

/-! ### Well-definedness: the pole order -/

/-- The radius bracket is zero or one. -/
theorem radiusBracket_le_one (Q : G.ProdFun) (C : Finset V) : G.radiusBracket Q C ≤ 1 := by
  unfold radiusBracket; split_ifs <;> omega

/-- The radius bracket is one exactly at a block of spectral radius `ρ(M_Q)`. -/
theorem radiusBracket_eq_one_iff (Q : G.ProdFun) (C : Finset V) :
    G.radiusBracket Q C = 1 ↔
      (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius := by
  unfold radiusBracket; split_ifs with h <;> simp [h]

/-- **At a nonnegative law the radius bracket is zero exactly below the radius**: the block of
`M_Q` on `C` has spectral radius strictly below `ρ(M_Q)`. -/
theorem radiusBracket_eq_zero_iff {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (C : Finset V) :
    G.radiusBracket Q C = 0 ↔
      (G.meanMatrix Q).componentRadius C < (G.meanMatrix Q).realRadius := by
  have hle := Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQ) C
  unfold radiusBracket; split_ifs with h
  · simp [h]
  · simp [lt_of_le_of_ne hle h]

open Classical in
/-- **The pole order unfolded**: the bracket of the component of `R` plus the largest pole order
strictly below `R`. -/
theorem poleOrder_eq (Q : G.ProdFun) (R : V) : G.poleOrder Q R =
    G.radiusBracket Q (Condensation.component G R) +
      (Finset.univ.filter fun S => Condensation.StrictlyBelow G S R).sup (G.poleOrder Q) := by
  rw [poleOrder, Finset.sup_attach]

/-- The bracket of a rule's component is at most its pole order. -/
theorem radiusBracket_le_poleOrder (Q : G.ProdFun) (R : V) :
    G.radiusBracket Q (Condensation.component G R) ≤ G.poleOrder Q R := by
  rw [poleOrder_eq]; exact Nat.le_add_right _ _

/-- **The pole order grows going up**: for a rule `S` strictly below `R`, `ord(S) + [X] ≤ ord(R)`
with `X` the component of `R`. -/
theorem poleOrder_add_radiusBracket_le {Q : G.ProdFun} {S R : V}
    (h : Condensation.StrictlyBelow G S R) :
    G.poleOrder Q S + G.radiusBracket Q (Condensation.component G R) ≤ G.poleOrder Q R := by
  classical
  rw [poleOrder_eq Q R, add_comm (G.poleOrder Q S)]
  exact Nat.add_le_add_left (Finset.le_sup (f := G.poleOrder Q)
    (s := Finset.univ.filter fun S' => Condensation.StrictlyBelow G S' R) (b := S)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) _

/-- **The pole order is a function of the component**: two rules of one component have the same
pole order. -/
theorem poleOrder_eq_of_mem_component (Q : G.ProdFun) {R T : V}
    (hT : T ∈ Condensation.component G R) : G.poleOrder Q T = G.poleOrder Q R := by
  classical
  rw [poleOrder_eq Q T, poleOrder_eq Q R, Condensation.component_eq_of_mem G hT]
  congr 2
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Condensation.strictlyBelow_iff_of_mem_component G hT S

/-- **Every chain of components realises at most the pole order**: along a list of rules, each
strictly below the one before and starting at `R` (so in distinct components, each reachable
from the one before), the number of components of spectral radius `ρ(M_Q)` met is at most
`ord(R)`. -/
theorem sum_radiusBracket_le_poleOrder (Q : G.ProdFun) {R : V} {l : List V}
    (hl : List.IsChain (fun a b => Condensation.StrictlyBelow G b a) (R :: l)) :
    ((R :: l).map fun T => G.radiusBracket Q (Condensation.component G T)).sum ≤
      G.poleOrder Q R := by
  induction l generalizing R with
  | nil => simpa using radiusBracket_le_poleOrder Q R
  | cons a l ih =>
    rw [List.isChain_cons_cons] at hl
    have h1 := ih hl.2
    have h2 := poleOrder_add_radiusBracket_le (Q := Q) hl.1
    simp only [List.map_cons, List.sum_cons] at h1 ⊢
    omega

/-- **The pole order is realised by a chain of components**: some list of rules starting at `R`,
each strictly below the one before, meets exactly `ord(R)` components of spectral radius
`ρ(M_Q)`. -/
theorem exists_sum_radiusBracket_eq_poleOrder (Q : G.ProdFun) (R : V) :
    ∃ l : List V, List.IsChain (fun a b => Condensation.StrictlyBelow G b a) (R :: l) ∧
      ((R :: l).map fun T => G.radiusBracket Q (Condensation.component G T)).sum =
        G.poleOrder Q R := by
  classical
  induction R using Condensation.strictlyBelow_induction G with
  | h R ih =>
    set s := Finset.univ.filter fun S => Condensation.StrictlyBelow G S R
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨[], List.isChain_singleton R, ?_⟩
      rw [poleOrder_eq, show (Finset.univ.filter fun S => Condensation.StrictlyBelow G S R)
        = ∅ from hs]
      simp
    · obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup s hs (G.poleOrder Q)
      have hSR : Condensation.StrictlyBelow G S R := (Finset.mem_filter.1 hS).2
      obtain ⟨l, hl, hsum⟩ := ih S hSR
      refine ⟨S :: l, List.IsChain.cons_cons hSR hl, ?_⟩
      rw [poleOrder_eq Q R, show (Finset.univ.filter fun S => Condensation.StrictlyBelow G S R)
        = s from rfl, hsup, ← hsum]
      simp

/-- **Pole order zero**: `ord(R) = 0` exactly when no component of spectral radius `ρ(M_Q)` is
reachable from `R` (the component of `R` included). -/
theorem poleOrder_eq_zero_iff (Q : G.ProdFun) (R : V) :
    G.poleOrder Q R = 0 ↔ ∀ T, G.Reach R T →
      G.radiusBracket Q (Condensation.component G T) = 0 := by
  constructor
  · intro h0 T hT
    rcases (Skeleton.reach_iff_eq_or_reach G).1 hT with rfl | hRT
    · have := radiusBracket_le_poleOrder Q T; omega
    · by_cases hc : T ∈ Condensation.component G R
      · have := radiusBracket_le_poleOrder Q R
        rw [Condensation.component_eq_of_mem G hc]; omega
      · have h1 := poleOrder_add_radiusBracket_le (Q := Q) (⟨hRT, hc⟩ :
          Condensation.StrictlyBelow G T R)
        have h2 := radiusBracket_le_poleOrder Q T
        omega
  · classical
    induction R using Condensation.strictlyBelow_induction G with
    | h R ih =>
      intro hR
      rw [poleOrder_eq, hR R ((Skeleton.reach_iff_eq_or_reach G).2 (Or.inl rfl)), zero_add]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun S hS => ?_)
      have hSR : Condensation.StrictlyBelow G S R := (Finset.mem_filter.1 hS).2
      refine (ih S hSR fun T hT => hR T ?_).le
      rcases (Skeleton.reach_iff_eq_or_reach G).1 hT with rfl | hST
      · exact (Skeleton.reach_iff_eq_or_reach G).2 (Or.inr hSR.1)
      · exact (Skeleton.reach_iff_eq_or_reach G).2 (Or.inr (hSR.1.trans hST))

/-- **Pole order zero, read on the radii**: at a nonnegative law, `ord(R) = 0` exactly when every
component reachable from `R` (the component of `R` included) has spectral radius below
`ρ(M_Q)`. -/
theorem poleOrder_eq_zero_iff_lt {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (R : V) :
    G.poleOrder Q R = 0 ↔ ∀ T, G.Reach R T →
      (G.meanMatrix Q).componentRadius (Condensation.component G T) <
        (G.meanMatrix Q).realRadius := by
  simp only [poleOrder_eq_zero_iff, radiusBracket_eq_zero_iff hQ]

/-! ### Well-definedness: Perron data of a component of spectral radius `ρ` -/

/-- **A component of spectral radius `ρ(M_Q) > 0` is cyclic**: an acyclic component has a zero
block. Here `Q` is nonnegative. -/
theorem mem_cycComponents_of_radiusBracket_eq_one {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (hρ : 0 < (G.meanMatrix Q).realRadius) {R : V}
    (h : G.radiusBracket Q (Condensation.component G R) = 1) :
    Condensation.component G R ∈ Condensation.cycComponents G := by
  rw [Condensation.mem_cycComponents]
  refine ⟨R, fun hac => ?_, rfl⟩
  rw [radiusBracket_eq_one_iff, hac.1,
    Matrix.componentRadius_singleton (G.meanMatrix_nonneg hQ)] at h
  have h0 : G.meanMatrix Q R R = 0 := by
    rw [meanMatrix_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have : G.mult R p R = 0 := by
      by_contra hp; exact hac.2 ⟨p, hp⟩
    simp [this]
  rw [h0] at h
  exact hρ.ne h

/-- The chosen left Perron vector is a left Perron vector, on a cyclic component at a strictly
positive law. -/
theorem isLeftPerronVectorOn_leftPerronVector {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    G.IsLeftPerronVectorOn Q C (G.leftPerronVector Q C) := by
  have h := exists_isLeftPerronVectorOn hQ hC
  rw [leftPerronVector, dif_pos h]
  exact h.choose_spec

/-- **The left Perron vector is unique up to scale**: on a cyclic component at a strictly
positive law, two left Perron vectors of the block are proportional on `C`, by a positive
factor. -/
theorem IsLeftPerronVectorOn.eq_smul {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {u w : V → ℝ} (hu : G.IsLeftPerronVectorOn Q C u)
    (hw : G.IsLeftPerronVectorOn Q C w) : ∃ t : ℝ, 0 < t ∧ ∀ R ∈ C, w R = t * u R := by
  classical
  have hcl := isClass_meanMatrix hQ hC
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hQ R p).le
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have : Nonempty ↥(C : Set V) := ⟨⟨c₀, hc₀⟩⟩
  set A := (G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) => (x : V))
    (fun x : ↥(C : Set V) => (x : V))
  have hirr : ∀ a b : ↥(C : Set V), ∃ k, 0 < (Aᵀ ^ k) a b := fun a b => by
    obtain ⟨k, -, hk⟩ := hcl.connected b b.2 a a.2
    exact ⟨k, by rw [← transpose_pow]; exact IsClass.pow_pos_submatrix hM hcl k b a hk⟩
  have hsum : ∀ (x : V → ℝ) (a : ↥(C : Set V)),
      (Aᵀ *ᵥ fun b => x b) a = ∑ R ∈ C, x R * G.meanMatrix Q R a := fun x a => by
    calc (Aᵀ *ᵥ fun b => x b) a = ∑ b : ↥(C : Set V), x b * G.meanMatrix Q b a := by
          rw [mulVec, dotProduct]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      _ = ∑ R ∈ C, x R * G.meanMatrix Q R a :=
          (Finset.sum_subtype C (fun _ => Iff.rfl) (fun R => x R * G.meanMatrix Q R a)).symm
  obtain ⟨t, ht⟩ := eq_smul_of_mulVec_eq (A := Aᵀ)
    (fun a b => hM b a) hirr
    (z := fun b => u b) (w := fun b => w b) (r := (G.meanMatrix Q).componentRadius C)
    (fun a => hu.1 a a.2) (fun a => by rw [hsum]; exact hu.2 a a.2)
    (fun a => by rw [hsum]; exact hw.2 a a.2)
  have ht' : ∀ R ∈ C, w R = t * u R := fun R hR => ht ⟨R, hR⟩
  refine ⟨t, ?_, ht'⟩
  have h0 := hw.1 c₀ hc₀
  rw [ht' c₀ hc₀] at h0
  exact (mul_pos_iff_of_pos_right (hu.1 c₀ hc₀)).mp h0

/-- **The Perron pairing is positive**: on a cyclic component, a left and a right Perron vector of
the block have `⟨u, v⟩_C > 0`. Here `Q` is strictly positive. -/
theorem sum_mul_pos_of_isPerronVectorOn {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {u v : V → ℝ}
    (hu : G.IsLeftPerronVectorOn Q C u) (hv : G.IsRightPerronVectorOn Q C v) :
    0 < ∑ T ∈ C, u T * v T :=
  Finset.sum_pos (fun T hT => mul_pos (hu.1 T hT) (hv.1 T hT))
    (isClass_meanMatrix hQ hC).nonempty

/-! ### Well-definedness: the block step -/

/-- **The block step at a component of spectral radius `ρ` reads any Perron pair**: on a cyclic
component at a strictly positive law, it is `v ⟨u, f⟩_C / ⟨u, v⟩_C` at the rules of `C` for EVERY
right Perron vector `v` and left Perron vector `u` of the block; it does not depend on their
scales. -/
theorem leadingBlockSolve_of_radiusBracket_eq_one {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) (h : G.radiusBracket Q C = 1)
    {u v : V → ℝ} (hu : G.IsLeftPerronVectorOn Q C u) (hv : G.IsRightPerronVectorOn Q C v)
    (f : V → ℝ) {R : V} (hR : R ∈ C) :
    G.leadingBlockSolve Q C f R =
      v R * (∑ T ∈ C, u T * f T) / ∑ T ∈ C, u T * v T := by
  obtain ⟨t, ht, hvt⟩ := (isRightPerronVectorOn_rightPerronVector hQ hC).eq_smul hQ hC hv
  obtain ⟨s, hs, hus⟩ := (isLeftPerronVectorOn_leftPerronVector hQ hC).eq_smul hQ hC hu
  have hpos := sum_mul_pos_of_isPerronVectorOn hQ hC
    (isLeftPerronVectorOn_leftPerronVector hQ hC) (isRightPerronVectorOn_rightPerronVector hQ hC)
  have h1 : ∑ T ∈ C, u T * f T = s * ∑ T ∈ C, G.leftPerronVector Q C T * f T := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT => by rw [hus T hT]; ring
  have h2 : ∑ T ∈ C, u T * v T =
      s * t * ∑ T ∈ C, G.leftPerronVector Q C T * G.rightPerronVector Q C T := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT => by rw [hus T hT, hvt T hT]; ring
  rw [leadingBlockSolve, if_pos h, h1, h2, hvt R hR]
  field_simp

/-- **Outside the radius the block system is invertible**: at a nonnegative law, when the block
of `M_Q` on `C` has spectral radius below `ρ(M_Q)`, `ρI − M_Q|_C` (zero-padded) is invertible. -/
theorem isUnit_realRadius_smul_one_sub_blockOn {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {C : Finset V} (h : G.radiusBracket Q C = 0) :
    IsUnit ((G.meanMatrix Q).realRadius • (1 : Matrix V V ℝ) -
      (G.meanMatrix Q).blockOn (C : Set V)) := by
  have hlt := (radiusBracket_eq_zero_iff hQ C).1 h
  rw [Matrix.componentRadius_eq] at hlt
  exact Matrix.isUnit_smul_one_sub_of_realRadius_lt
    (Matrix.blockOn_nonneg (G.meanMatrix_nonneg hQ) _) hlt

/-- **The block step outside the radius solves the block system**: at a nonnegative law, when the
block of `M_Q` on `C` has spectral radius below `ρ = ρ(M_Q)`, the block step `L` satisfies
`ρ·L(R) − Σ_{S∈C} M_Q(R, S)·L(S) = f(R)` at every `R ∈ C`. -/
theorem leadingBlockSolve_block_eq {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {C : Finset V}
    (h : G.radiusBracket Q C = 0) (f : V → ℝ) {R : V} (hR : R ∈ C) :
    (G.meanMatrix Q).realRadius * G.leadingBlockSolve Q C f R -
      ∑ S ∈ C, G.meanMatrix Q R S * G.leadingBlockSolve Q C f S = f R := by
  classical
  have hU := isUnit_realRadius_smul_one_sub_blockOn hQ h
  have h1 : G.radiusBracket Q C ≠ 1 := by omega
  set A := (G.meanMatrix Q).realRadius • (1 : Matrix V V ℝ) -
    (G.meanMatrix Q).blockOn (C : Set V)
  have hsol : A *ᵥ G.leadingBlockSolve Q C f = fun T => if T ∈ C then f T else 0 := by
    rw [leadingBlockSolve, if_neg h1, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  have := congrFun hsol R
  rw [if_pos hR, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.blockOn_mulVec_apply_of_mem _ _ _ hR] at this
  exact this

/-- **The block system has one solution on the component**: at a nonnegative law, when the block
of `M_Q` on `C` has spectral radius below `ρ = ρ(M_Q)`, every `y` with
`ρ·y(R) − Σ_{S∈C} M_Q(R, S)·y(S) = f(R)` at every `R ∈ C` agrees with the block step on `C`. -/
theorem leadingBlockSolve_eq_of_block_eq {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {C : Finset V} (h : G.radiusBracket Q C = 0) {f y : V → ℝ}
    (hy : ∀ R ∈ C, (G.meanMatrix Q).realRadius * y R - ∑ S ∈ C, G.meanMatrix Q R S * y S = f R)
    {R : V} (hR : R ∈ C) : G.leadingBlockSolve Q C f R = y R := by
  classical
  have hU := isUnit_realRadius_smul_one_sub_blockOn hQ h
  have h1 : G.radiusBracket Q C ≠ 1 := by omega
  set A := (G.meanMatrix Q).realRadius • (1 : Matrix V V ℝ) -
    (G.meanMatrix Q).blockOn (C : Set V)
  set y₀ : V → ℝ := fun T => if T ∈ C then y T else 0
  have hy₀ : A *ᵥ y₀ = fun T => if T ∈ C then f T else 0 := by
    funext T
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hT : T ∈ C
    · rw [Matrix.blockOn_mulVec_apply_of_mem _ _ _ hT, if_pos hT, ← hy T hT]
      simp only [y₀, if_pos hT]
      congr 1
      exact Finset.sum_congr rfl fun S hS => by rw [if_pos hS]
    · rw [if_neg hT]
      simp only [y₀, if_neg hT, mul_zero, zero_sub, neg_eq_zero]
      rw [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun S _ => by
        rw [Matrix.blockOn_of_notMem_left (by simpa using hT), zero_mul]
  have : G.leadingBlockSolve Q C f = y₀ := by
    rw [leadingBlockSolve, if_neg h1, ← hy₀, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  rw [this]
  simp only [y₀, if_pos hR]

/-! ### Well-definedness: the leading coefficient -/

/-- **The leading coefficient unfolded**: `lc(R)` is the block step on the component of `R` with
source `fd` (`leadingSource`), read at `R`. -/
theorem leadingCoeff_eq (γ Q : G.ProdFun) (R : V) :
    G.leadingCoeff γ Q R =
      G.leadingBlockSolve Q (Condensation.component G R) (G.leadingSource γ Q R) R := by
  classical
  rw [leadingCoeff]
  congr 1
  funext T
  simp only [leadingSource]
  congr 1
  rw [Finset.sum_attach (Finset.univ.filter fun S => Condensation.StrictlyBelow G S R)
    (fun S => if G.poleOrder Q S = G.poleOrder Q R -
      G.radiusBracket Q (Condensation.component G R)
      then G.meanMatrix Q T S * G.leadingCoeff γ Q S else 0),
    Finset.sum_filter, Finset.sum_filter]
  simp only [ite_and]

/-- **The source is a function of the component**: two rules of one component have the same
source. -/
theorem leadingSource_eq_of_mem_component (γ Q : G.ProdFun) {R T : V}
    (hT : T ∈ Condensation.component G R) : G.leadingSource γ Q T = G.leadingSource γ Q R := by
  classical
  funext U
  simp only [leadingSource, Condensation.component_eq_of_mem G hT,
    poleOrder_eq_of_mem_component Q hT, Condensation.strictlyBelow_iff_of_mem_component G hT]

/-- **The leading coefficient is one block step per component**: at every rule `T` of the
component `X` of `R`, `lc(T)` is the block step on `X` with source `fd_X`, read at `T`; the
restriction `lc|_X` is that single vector. -/
theorem leadingCoeff_eq_of_mem_component (γ Q : G.ProdFun) {R T : V}
    (hT : T ∈ Condensation.component G R) :
    G.leadingCoeff γ Q T =
      G.leadingBlockSolve Q (Condensation.component G R) (G.leadingSource γ Q R) T := by
  rw [leadingCoeff_eq, Condensation.component_eq_of_mem G hT,
    leadingSource_eq_of_mem_component γ Q hT]

/-- **The leading coefficient at a component of spectral radius `ρ > 0`**: at a strictly
positive law, on the component `X` of `R` with `ρ(M_Q|_X) = ρ(M_Q) > 0`,
`lc|_X = v ⟨u, fd_X⟩_X / ⟨u, v⟩_X` for every right Perron vector `v` and left Perron vector `u`
of the block. -/
theorem leadingCoeff_of_radiusBracket_eq_one (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) {R : V}
    (h : G.radiusBracket Q (Condensation.component G R) = 1) {u v : V → ℝ}
    (hu : G.IsLeftPerronVectorOn Q (Condensation.component G R) u)
    (hv : G.IsRightPerronVectorOn Q (Condensation.component G R) v)
    {T : V} (hT : T ∈ Condensation.component G R) :
    G.leadingCoeff γ Q T = v T * (∑ U ∈ Condensation.component G R,
        u U * G.leadingSource γ Q R U) / ∑ U ∈ Condensation.component G R, u U * v U := by
  rw [leadingCoeff_eq_of_mem_component γ Q hT]
  exact leadingBlockSolve_of_radiusBracket_eq_one hQ
    (mem_cycComponents_of_radiusBracket_eq_one (fun R p => (hQ R p).le) hρ h) h hu hv _ hT

/-- **The leading coefficient at a component below the radius solves its block system**: at a
nonnegative law, on the component `X` of `R` with `ρ(M_Q|_X) < ρ = ρ(M_Q)`,
`ρ·lc(T) − Σ_{S∈X} M_Q(T, S)·lc(S) = fd_X(T)` at every `T ∈ X`, so
`lc|_X = (ρI − M_Q|_X)⁻¹ fd_X` (`leadingBlockSolve_eq_of_block_eq`). -/
theorem leadingCoeff_block_eq (γ : G.ProdFun) {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {R : V}
    (h : G.radiusBracket Q (Condensation.component G R) = 0) {T : V}
    (hT : T ∈ Condensation.component G R) :
    (G.meanMatrix Q).realRadius * G.leadingCoeff γ Q T -
      ∑ S ∈ Condensation.component G R, G.meanMatrix Q T S * G.leadingCoeff γ Q S =
        G.leadingSource γ Q R T := by
  rw [leadingCoeff_eq_of_mem_component γ Q hT]
  have := leadingBlockSolve_block_eq hQ h (G.leadingSource γ Q R) hT
  rw [← this]
  congr 1
  exact Finset.sum_congr rfl fun S hS => by rw [leadingCoeff_eq_of_mem_component γ Q hS]

/-! ### Radius zero -/

/-- **At radius zero no component is cyclic**: at a strictly positive law with `ρ(M_Q) = 0`. -/
theorem cycComponents_eq_empty_of_realRadius_eq_zero {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius = 0) : Condensation.cycComponents G = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
  have h1 := componentRadius_meanMatrix_pos hQ hC
  have h2 := Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg fun R p => (hQ R p).le) C
  exact absurd (h1.trans_le h2) (by rw [hρ]; exact lt_irrefl 0)

/-- At a strictly positive law with `ρ(M_Q) = 0` every rule's component is acyclic. -/
theorem isAcyclicComponent_of_realRadius_eq_zero {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius = 0) (R : V) : Condensation.IsAcyclicComponent G R := by
  by_contra h
  have := (Condensation.mem_cycComponents G (Condensation.component G R)).2 ⟨R, h, rfl⟩
  rw [cycComponents_eq_empty_of_realRadius_eq_zero hQ hρ] at this
  exact absurd this (Finset.notMem_empty _)

/-- **At radius zero every component is a single rule**: at a strictly positive law with
`ρ(M_Q) = 0`. -/
theorem component_eq_singleton_of_realRadius_eq_zero {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius = 0) (R : V) : Condensation.component G R = {R} :=
  (isAcyclicComponent_of_realRadius_eq_zero hQ hρ R).1

/-- **At radius zero every single rule has radius bracket one**: at a nonnegative law with
`ρ(M_Q) = 0`. -/
theorem radiusBracket_singleton_of_realRadius_eq_zero {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    (hρ : (G.meanMatrix Q).realRadius = 0) (R : V) : G.radiusBracket Q {R} = 1 := by
  have hle := Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQ) {R}
  have h0 : 0 ≤ (G.meanMatrix Q).componentRadius {R} := by
    rw [Matrix.componentRadius_singleton (G.meanMatrix_nonneg hQ)]
    exact G.meanMatrix_nonneg hQ R R
  rw [radiusBracket_eq_one_iff]
  rw [hρ] at hle ⊢
  exact le_antisymm hle h0

/-- At a strictly positive law with `ρ(M_Q) = 0` every pole order is at least one. -/
theorem one_le_poleOrder_of_realRadius_eq_zero {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius = 0) (R : V) : 1 ≤ G.poleOrder Q R := by
  have h := radiusBracket_le_poleOrder Q R
  rwa [component_eq_singleton_of_realRadius_eq_zero hQ hρ R,
    radiusBracket_singleton_of_realRadius_eq_zero (fun R p => (hQ R p).le) hρ R] at h

/-- **At radius zero the leading coefficient is its source**: at a strictly positive law with
`ρ(M_Q) = 0`, `lc(R)` is the source on the component of `R`, read at `R`. -/
theorem leadingCoeff_eq_leadingSource_of_realRadius_eq_zero (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius = 0) (R : V) :
    G.leadingCoeff γ Q R = G.leadingSource γ Q R R := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  have hbr := radiusBracket_singleton_of_realRadius_eq_zero hQ0 hρ R
  have hrad : (G.meanMatrix Q).componentRadius {R} = 0 :=
    ((radiusBracket_eq_one_iff Q {R}).1 hbr).trans hρ
  have hM : G.meanMatrix Q R R = 0 := by
    rwa [Matrix.componentRadius_singleton (G.meanMatrix_nonneg hQ0)] at hrad
  have hv : ∃ v, G.IsRightPerronVectorOn Q {R} v :=
    ⟨fun _ => 1, fun _ _ => one_pos, fun S hS => by
      rw [Finset.mem_singleton.1 hS, Finset.sum_singleton, hM, hrad, zero_mul]⟩
  have hu : ∃ u, G.IsLeftPerronVectorOn Q {R} u :=
    ⟨fun _ => 1, fun _ _ => one_pos, fun S hS => by
      rw [Finset.mem_singleton.1 hS, Finset.sum_singleton, hM, hrad, mul_zero, zero_mul]⟩
  have hvR : 0 < G.rightPerronVector Q {R} R := by
    rw [rightPerronVector, dif_pos hv]
    exact hv.choose_spec.1 R (Finset.mem_singleton_self R)
  have huR : 0 < G.leftPerronVector Q {R} R := by
    rw [leftPerronVector, dif_pos hu]
    exact hu.choose_spec.1 R (Finset.mem_singleton_self R)
  rw [leadingCoeff_eq, component_eq_singleton_of_realRadius_eq_zero hQ hρ R, leadingBlockSolve,
    if_pos hbr, Finset.sum_singleton, Finset.sum_singleton]
  field_simp

/-- **The leading coefficient at radius zero and pole order one** is the charge per node: at a
strictly positive law with `ρ(M_Q) = 0`, `lc(R) = d^γ_Q(R)` when `ord(R) = 1`. -/
theorem leadingCoeff_of_poleOrder_eq_one (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius = 0) {R : V}
    (hR : G.poleOrder Q R = 1) : G.leadingCoeff γ Q R = G.chargePerNode γ Q R := by
  classical
  rw [leadingCoeff_eq_leadingSource_of_realRadius_eq_zero γ hQ hρ R, leadingSource,
    component_eq_singleton_of_realRadius_eq_zero hQ hρ R,
    radiusBracket_singleton_of_realRadius_eq_zero (fun R p => (hQ R p).le) hρ R, if_pos hR,
    Finset.sum_eq_zero, add_zero]
  intro S hS
  have h1 := one_le_poleOrder_of_realRadius_eq_zero hQ hρ S
  have h2 := (Finset.mem_filter.1 hS).2.2
  omega

open Classical in
/-- **The leading coefficient at radius zero and pole order above one**: at a strictly positive law
with `ρ(M_Q) = 0`, when `ord(R) ≠ 1`, `lc(R)` is the sum of `M_Q(R, S)·lc(S)` over the rules `S`
strictly below `R` with `ord(S) = ord(R) - 1`. -/
theorem leadingCoeff_of_poleOrder_ne_one (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius = 0) {R : V}
    (hR : G.poleOrder Q R ≠ 1) : G.leadingCoeff γ Q R =
      ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R ∧
          G.poleOrder Q S = G.poleOrder Q R - 1),
        G.meanMatrix Q R S * G.leadingCoeff γ Q S := by
  rw [leadingCoeff_eq_leadingSource_of_realRadius_eq_zero γ hQ hρ R, leadingSource,
    component_eq_singleton_of_realRadius_eq_zero hQ hρ R,
    radiusBracket_singleton_of_realRadius_eq_zero (fun R p => (hQ R p).le) hρ R, if_neg hR,
    zero_add]

open Classical in
/-- **The leading coefficient at radius zero.** At a strictly positive law `Q` with `ρ(M_Q) = 0`
there is no cyclic component; every component is a single rule, with radius bracket one; and, at
every charge `γ`, `lc(R)` is the charge per node `d^γ_Q(R)` when `ord(R) = 1`, and otherwise the
sum of `M_Q(R, S)·lc(S)` over the rules `S` strictly below `R` with `ord(S) = ord(R) - 1`. -/
theorem leadingCoeff_theory_of_realRadius_eq_zero {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius = 0) :
    Condensation.cycComponents G = ∅ ∧
    (∀ R, Condensation.component G R = {R} ∧ G.radiusBracket Q {R} = 1) ∧
    ∀ (γ : G.ProdFun) (R : V), G.leadingCoeff γ Q R =
      if G.poleOrder Q R = 1 then G.chargePerNode γ Q R
      else ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R ∧
          G.poleOrder Q S = G.poleOrder Q R - 1),
        G.meanMatrix Q R S * G.leadingCoeff γ Q S := by
  refine ⟨cycComponents_eq_empty_of_realRadius_eq_zero hQ hρ, fun R =>
    ⟨component_eq_singleton_of_realRadius_eq_zero hQ hρ R,
      radiusBracket_singleton_of_realRadius_eq_zero (fun R p => (hQ R p).le) hρ R⟩, fun γ R => ?_⟩
  split_ifs with h
  · exact leadingCoeff_of_poleOrder_eq_one γ hQ hρ h
  · exact leadingCoeff_of_poleOrder_ne_one γ hQ hρ h

end Skeleton

end PricedGrammars
