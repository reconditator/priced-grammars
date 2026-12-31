/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.DepthLimitConvergence
import PricedGrammars.StructureChange.DepthLimitRate

/-!
# Depth-limited skeletons at the keep vector: exact as the bound grows, at every share vector

The grow skeleton at a bound `K` copies every rule of `G` once per depth `d < K`, keeps at the copy
`(R, d)` the productions whose children all sit at depth `d + 1`, and restricts to the productive
part reached from the start at depth `0`. Priced at the copied charge (every copy of a production
charged as the production it copies) and at the keep vector `depthKeepShares s K m` of a share
vector `m` of `G` (each copy takes the shares of the rule it copies, rows rescaled to the surviving
production count), it returns to `G` priced at `m` as the bound grows. On a productive skeleton,
above the largest productive depth the keep vector is the row of `m`
(`Skeleton.depthKeepShares_of_sup_depth` of `ChangeShares`). On an admissible grammar this file
proves: above the largest productive depth the solved charges at the keep vector obey the recursion
of the charged operator of `G` at `m` level by level, and the solved charges, the production
probabilities and the probability of every base derivation converge to those of `G` at `m`, the
first two at the geometric rate of the solver at `m`.

Write `dpt` for the largest productive depth of `G`, the largest least productive stage of a rule.

## Main results

* `isGrowShares_depthKeepShares` — on a productive skeleton, the keep vectors of the grow skeletons
  read `m`: above the largest productive depth they are the rows of `m`, and one positive constant
  bounds them all from below.
* `exists_envelope_chargedLfp_growGrammar_keep`, `exists_rowRate_growGrammar_keep` — on an
  admissible grammar and a share vector `m`, the two-sided geometric envelope of the solved charges
  and the geometric rate of the production probabilities, at every unrefused bound and every kept
  copy, at the floor modulus of `G`'s pricing at `m`.
* `depthLimit_keep_recursion`, `depthLimit_keep_rows`, `depthLimit_keep_derivation` — on an
  admissible grammar and a share vector `m`, the packages: the keep row and the recursion; the
  limits and rates of the solved charges and the production probabilities; the limit of the
  probability of every base derivation.

## Modeling decisions

* **Pricing coordinates only.** Nothing here edits a probability: the grow skeleton is a structure
  change, re-charged by copying the charge of `G`, given the keep vector of `m` as its share
  vector, and priced by its own harmonic fixed point; its chart is compared with the chart of `G`
  at `m`.
* **The keep vector, read where it matters.** Below the largest productive depth a copy may lose
  productions and its rescaled row differs from the row of `m`; the recursion is claimed only above
  the largest productive depth, where the row is full and rescales to itself. Below it the only
  input is a uniform positive lower bound on the keep entries (each is at least the share over the
  production count of the rule; `Skeleton.exists_pos_le_depthKeepShares` of `ChangeShares`).
* **One proof for the keep vector and for equal shares.** The limits and the rates are proved in
  `DepthLimitConvergence` and `DepthLimitRate` for all shares that read a function of `G`
  (`Skeleton.IsGrowShares`); this file proves that the keep vectors are such shares and reads the
  results there. The equal shares of the grow skeletons are the other case stated in those modules.
* **Only unrefused bounds.** The grow skeleton is formed only at a bound where the start derives
  within the bound (the restriction is not refused). The limits run from one such bound `K₀`
  along `K₀ + j` (refusal is monotone in the bound, `Skeleton.not_isGrowRefused_of_le`); the
  recursion is stated above the largest productive depth, the envelope and the rate at every
  unrefused bound.
* **The modulus of `G`'s own pricing.** The rate is the floor modulus of the charged operator of
  `G` at `m` and its solved charges; nothing about the grow skeleton enters it.

## Scope

Proved at every admissible grammar, every charge positive on the active productions and every
share vector `m` of `G`. The limits are along the bounds `K₀ + j` from a first bound `K₀` at
which the grow skeleton is not refused, at a fixed depth `d < K₀` and at copies kept for every
large bound; the bounds below `K₀` carry no grow skeleton and are not stated. The rate is the
linear rate of the floor modulus; no sharpness is claimed, and the constants are produced by the
proofs, not given in closed form. The full skeletons are not treated.
-/
@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening DerivationLaw

section Envelope

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) {γ m : G.ProdFun}

/-- **The keep vectors of the grow skeletons read `m`**: on a productive skeleton, at a share vector
`m` of `G`, the keep vector of a copy above the largest productive depth is the row of `m`, and one
positive constant bounds the keep vectors at every bound from below. -/
theorem isGrowShares_depthKeepShares (hprod : G.Productive) (hm : G.IsShareVector m) :
    G.IsGrowShares s m fun K _ hr => G.depthKeepShares s K hr m :=
  ⟨fun _ _ hr => depthKeepShares_of_sup_depth s hprod hr hm, exists_pos_le_depthKeepShares s hm⟩

/-- **The two-sided geometric envelope of the solved charges at the keep vector**: on an
admissible grammar and a share vector `m` of `G` there is `a ≥ 1` such that, at every unrefused
bound `K` and every kept copy `(R, d)` of the grow skeleton, the solved charge at the copied
charge and the keep vector of `m` lies within `(1 − υ_min)^(K − d − dpt)·Γ̄(R)` below `Γ̄(R)` and
`(1 − υ_min)^(K − d − dpt)·(a − 1)·Γ̄(R)` above it, with `Γ̄` the solved charges of `G` at `m`,
`υ_min` the floor modulus of `G`'s charged operator at `m` and `Γ̄`, and `dpt` the largest
productive depth. -/
theorem exists_envelope_chargedLfp_growGrammar_keep (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr),
      -((1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
            (K - (x.1.2 : ℕ) - Finset.univ.sup G.depth) * G.chargedLfp γ m x.1.1) ≤
          (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
              (G.depthKeepShares s K hr m) x - G.chargedLfp γ m x.1.1 ∧
        (G.growGrammar s K hr).chargedLfp (G.growCharge s γ K hr)
              (G.depthKeepShares s K hr m) x - G.chargedLfp γ m x.1.1 ≤
          (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
            (K - (x.1.2 : ℕ) - Finset.univ.sup G.depth) * (a - 1) *
              G.chargedLfp γ m x.1.1 :=
  exists_envelope_chargedLfp_of_isGrowShares s hadm hm
    (isGrowShares_depthKeepShares s hadm.productive hm)

open scoped Classical in
/-- **The geometric rate of the production probabilities at the keep vector**: on an admissible
grammar and a share vector `m` of `G` there is `C ≥ 0` such that, at every unrefused bound `K`,
every kept copy `(R, d)` of the grow skeleton and every production `p` of `R`, the probability
the grow skeleton (at the copied charge and the keep vector of `m`) gives the copies of `p` at
`(R, d)` lies within `C·(1 − υ_min)^(K − d − 1 − dpt)` of the probability of `p` at `R` in `G` at
`m`, with `υ_min` the floor modulus of `G`'s charged operator at `m` and its solved charges and
`dpt` the largest productive depth of `G`. -/
theorem exists_rowRate_growGrammar_keep (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
      (p : G.Production x.1.1),
      |(∑ q : (G.growGrammar s K hr).Production x,
          (if G.depthForgetProduction q.1 = p then
            (G.growGrammar s K hr).chart (G.growCharge s γ K hr)
              (G.depthKeepShares s K hr m) x q
          else 0)) - G.chart γ m x.1.1 p| ≤
        C * (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
          (K - (x.1.2 : ℕ) - 1 - Finset.univ.sup G.depth) :=
  exists_rowRate_of_isGrowShares s hadm hm (isGrowShares_depthKeepShares s hadm.productive hm)

end Envelope

section KeepRecursion

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The one-level recursion at the keep vector**, on an admissible grammar at the copied charge
and at a share vector `m` of `G`. Write `dpt` for the largest productive depth of `G`. When
`dpt < K - d` (so the grow skeleton at the bound `K` is not refused), (1) the keep vector of `m`
gives every production of a surviving copy `(R, d)` the share `m` gives the production of `R` it
copies, and (2) the solved charge at `(R, d)`, at the copied charge and the keep vector of `m`, is
the charged operator of `G` at `m` applied to the solved charges one level down, a copy that does
not survive read as `0`. -/
theorem depthLimit_keep_recursion (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) :
    (∀ (K : ℕ) (_ : NeZero K) (d : Fin K) (hd : Finset.univ.sup G.depth < K - (d : ℕ))
      (R : V) (hR : (⟨R, d⟩ : Σ _ : V, Fin K) ∈
          G.growReachSet s K (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))))
        (q : (G.growGrammar s K
            (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d)))).Production
          ⟨⟨R, d⟩, hR⟩),
        G.depthKeepShares s K (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))) m
          ⟨⟨R, d⟩, hR⟩ q = m R (G.depthForgetProduction q.1)) ∧
    ∀ (K : ℕ) (_ : NeZero K) (d e : Fin K), (e : ℕ) = (d : ℕ) + 1 →
      ∀ (hd : Finset.univ.sup G.depth < K - (d : ℕ)) (R : V) (hR : (⟨R, d⟩ : Σ _ : V, Fin K) ∈
          G.growReachSet s K (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d)))),
        (G.growGrammar s K
            (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d)))).chargedLfp
            (G.growCharge s γ K (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))))
            (G.depthKeepShares s K
              (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))) m)
            ⟨⟨R, d⟩, hR⟩ =
          G.chargedPhiAtShares γ m
            (fun S => if hS : (⟨S, e⟩ : Σ _ : V, Fin K) ∈
                G.growReachSet s K (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d)))
              then (G.growGrammar s K
                  (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d)))).chargedLfp
                (G.growCharge s γ K
                  (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))))
                (G.depthKeepShares s K
                  (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))) m)
                ⟨⟨S, e⟩, hS⟩
              else 0) R := by
  have hrow := fun (K : ℕ) (_ : NeZero K) (d : Fin K) (hd : Finset.univ.sup G.depth < K - (d : ℕ))
      (R : V) hR => depthKeepShares_of_sup_depth s hadm.productive
        (not_isGrowRefused_of_lt s hadm (hd.trans_le (Nat.sub_le K d))) hm ⟨⟨R, d⟩, hR⟩
        (by have := d.isLt; dsimp only; omega)
  exact ⟨hrow, fun K _ d e he hd R hR =>
    growGrammar_chargedLfp_eq_chargedPhiAtShares_of_row G s γ m hadm K d e he hd _ R hR
      (isShareVector_depthKeepShares hm.1).1 (hrow K _ d hd R hR)⟩

open scoped Classical in
/-- **The grow skeletons at the keep vector return to `G` at `m`, at the solver's geometric
rate**, on an admissible grammar at the copied charge and a share vector `m` of `G`: from a bound
`K₀` at which the grow skeleton is not refused, along the bounds `K₀ + j`, (1) at a copy `(R, d)`
with `d < K₀` that survives for every large bound, the solved charge at the keep vector of `m`
tends to the solved charge of `R` in `G` at `m`, and (2) the probability of the copies of a
production `p` tends to the probability of `p` at `R` at `m`; (3) the two-sided geometric envelope
of the solved charges and (4) the geometric rate of the production probabilities hold at every
kept copy `(R, d)` of the grow skeleton at every bound `d + j + 1 ≥ K₀` (unrefused by
monotonicity), at the floor modulus of `G`'s pricing at `m`. -/
theorem depthLimit_keep_rows (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {K₀ : ℕ} [NeZero K₀]
    (h₀ : ¬ G.IsGrowRefused s K₀) :
    (∀ (R : V) (d : ℕ) (hd : d < K₀),
      (∀ᶠ j in Filter.atTop,
        (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
            Σ _ : V, Fin (K₀ + j)) ∈
          G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) →
      Filter.Tendsto
        (fun j : ℕ =>
          if h : (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
                Σ _ : V, Fin (K₀ + j)) ∈
              G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
            then (G.growGrammar s (K₀ + j)
                  (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chargedLfp
                (G.growCharge s γ (K₀ + j)
                  (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
                (G.depthKeepShares s (K₀ + j)
                  (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) m) ⟨_, h⟩
            else 0)
        Filter.atTop (nhds (G.chargedLfp γ m R))) ∧
    (∀ (R : V) (p : G.Production R) (d : ℕ) (hd : d < K₀),
      (∀ᶠ j in Filter.atTop,
        (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
            Σ _ : V, Fin (K₀ + j)) ∈
          G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)) →
      Filter.Tendsto
        (fun j : ℕ =>
          if h : (⟨R, (⟨d, Nat.lt_of_lt_of_le hd (Nat.le_add_right K₀ j)⟩ : Fin (K₀ + j))⟩ :
                Σ _ : V, Fin (K₀ + j)) ∈
              G.growReachSet s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)
            then ∑ q : (G.growGrammar s (K₀ + j)
                  (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).Production ⟨_, h⟩,
                (if G.depthForgetProduction q.1 = p then
                  (G.growGrammar s (K₀ + j)
                    (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chart
                    (G.growCharge s γ (K₀ + j)
                      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
                    (G.depthKeepShares s (K₀ + j)
                      (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) m) ⟨_, h⟩ q
                else 0)
            else 0)
        Filter.atTop (nhds (G.chart γ m R p))) ∧
    (∃ a : ℝ, 1 ≤ a ∧ ∀ (R : V) (d j : ℕ),
      letI : NeZero (d + j + 1) := ⟨Nat.succ_ne_zero _⟩;
      ∀ (hK : K₀ ≤ d + j + 1)
      (h : (⟨R, (⟨d, Nat.lt_succ_of_le (Nat.le_add_right d j)⟩ : Fin (d + j + 1))⟩ :
            Σ _ : V, Fin (d + j + 1)) ∈
          G.growReachSet s (d + j + 1) (not_isGrowRefused_of_le s hK h₀)),
      -((1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
            (j + 1 - Finset.univ.sup G.depth) * G.chargedLfp γ m R) ≤
          (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_le s hK h₀)).chargedLfp
              (G.growCharge s γ (d + j + 1) (not_isGrowRefused_of_le s hK h₀))
              (G.depthKeepShares s (d + j + 1) (not_isGrowRefused_of_le s hK h₀) m) ⟨_, h⟩ -
            G.chargedLfp γ m R ∧
        (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_le s hK h₀)).chargedLfp
              (G.growCharge s γ (d + j + 1) (not_isGrowRefused_of_le s hK h₀))
              (G.depthKeepShares s (d + j + 1) (not_isGrowRefused_of_le s hK h₀) m) ⟨_, h⟩ -
            G.chargedLfp γ m R ≤
          (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
            (j + 1 - Finset.univ.sup G.depth) * (a - 1) * G.chargedLfp γ m R) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : V) (p : G.Production R) (d j : ℕ),
      letI : NeZero (d + j + 1) := ⟨Nat.succ_ne_zero _⟩;
      ∀ (hK : K₀ ≤ d + j + 1)
      (h : (⟨R, (⟨d, Nat.lt_succ_of_le (Nat.le_add_right d j)⟩ : Fin (d + j + 1))⟩ :
            Σ _ : V, Fin (d + j + 1)) ∈
          G.growReachSet s (d + j + 1) (not_isGrowRefused_of_le s hK h₀)),
      |(∑ q : (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_le s hK h₀)).Production
            ⟨_, h⟩,
          (if G.depthForgetProduction q.1 = p then
            (G.growGrammar s (d + j + 1) (not_isGrowRefused_of_le s hK h₀)).chart
              (G.growCharge s γ (d + j + 1) (not_isGrowRefused_of_le s hK h₀))
              (G.depthKeepShares s (d + j + 1) (not_isGrowRefused_of_le s hK h₀) m) ⟨_, h⟩ q
          else 0)) - G.chart γ m R p| ≤
        C * (1 - G.chargedFloorModulus γ m (G.chargedLfp γ m)) ^
          (j - Finset.univ.sup G.depth) := by
  have hs := isGrowShares_depthKeepShares s hadm.productive hm
  refine ⟨fun R d hd => tendsto_chargedLfp_of_isGrowShares s hadm hm.1 hs R d h₀ hd,
    fun R p d hd => tendsto_chart_of_isGrowShares s hadm hm.1 hs R p d h₀ hd, ?_, ?_⟩
  · obtain ⟨a, ha1, henv⟩ := exists_envelope_chargedLfp_growGrammar_keep s hadm hm
    refine ⟨a, ha1, fun R d j hK h => ?_⟩
    simpa only [show d + j + 1 - d = j + 1 by omega] using
      henv (d + j + 1) (not_isGrowRefused_of_le s hK h₀) ⟨_, h⟩
  · obtain ⟨C, hC0, hrate⟩ := exists_rowRate_growGrammar_keep s hadm hm
    refine ⟨C, hC0, fun R p d j hK h => ?_⟩
    simpa only [show d + j + 1 - d - 1 = j by omega] using
      hrate (d + j + 1) (not_isGrowRefused_of_le s hK h₀) ⟨_, h⟩ p

/-- **Every base derivation at the keep vector returns to its probability at `m`**, on an
admissible grammar at the copied charge and a share vector `m` of `G`: from a bound `K₀` at which
the grow skeleton is not refused, along the bounds `K₀ + j`, the probability the grow skeleton,
priced at the keep vector of `m`, gives the grow derivation lying over a base derivation `τ` along
forgetting the depth tends to the probability of `τ` in `G` at `m`. -/
theorem depthLimit_keep_derivation (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) :
    ∀ (τ : G.Derivation s) {K₀ : ℕ} [NeZero K₀] (h₀ : ¬ G.IsGrowRefused s K₀)
      (τ' : ∀ j : ℕ, (G.growGrammar s (K₀ + j)
        (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).Derivation
        (G.growStart s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))),
      (∀ j : ℕ, GrammarCoarsening.relabel rfl
          ((G.growForget s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).forget
            (G.growStart s (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
            (τ' j)) = τ) →
      Filter.Tendsto
        (fun j : ℕ => (τ' j).prob ((G.growGrammar s (K₀ + j)
            (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀)).chart
          (G.growCharge s γ (K₀ + j) (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀))
          (G.depthKeepShares s (K₀ + j)
            (not_isGrowRefused_of_le s (Nat.le_add_right K₀ j) h₀) m)))
        Filter.atTop (nhds (τ.prob (G.chart γ m))) :=
  fun τ _ _ h₀ τ' hτ => tendsto_prob_of_isGrowShares s hadm hm.1
    (isGrowShares_depthKeepShares s hadm.productive hm) τ h₀ τ' hτ

end KeepRecursion

end Skeleton

end PricedGrammars
