/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian
public import PricedGrammars.StructureChange.ReplicatingDuplication
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Census.TreeTotalPoweredInstances
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.Solver.BracketVisitationEnclosure

/-!
# The cross collision system of two laws, the pair skeleton, and its strictly subcritical tangent

For two row tables `μ, ν` on one skeleton, the *cross collision system* is the tree system at
the product coefficient `μ(p|R) ν(p|R)`:

```text
Y(R) = Σ_p μ(p|R) ν(p|R) Π_S Y(S)^{c_p(S)}.
```

Its least solution, the *cross collision sum*, is the tree total at that coefficient. This
module defines it, proves that its value at a rule is the cross collision mass
`Σ_τ μ(τ) ν(τ)` of the two derivation laws from that rule, that it is at most one when both
tables are proper laws, and that the tangent of the system at its least solution has real
spectral radius strictly below one as soon as `μ` is a proper subcritical law and `ν` a proper
law.

It also defines the *pair skeleton* of two label families `Φ, Φ'`: the replicating duplication
of the skeleton by the pair labels `Φ R × Φ' R`, with the two label projections, and the *pair
coefficient* of a row table on the duplication by `Φ` and one on the duplication by `Φ'`, and
the tree total at the pair coefficient.

## Main definitions

* `CrossCollision.crossCollisionSum μ ν` — the tree total at the product coefficient.
* `CrossCollision.pairSkeleton G Φ Φ'` — the duplication of `G` by the pair labels.
* `CrossCollision.fstState`, `sndState`, `fstProduction`, `sndProduction` — the two label
  projections of
  the pair skeleton's rules and productions.
* `CrossCollision.pairCoeff μ ν` — the product of the two tables read through the projections.
* `CrossCollision.pairCrossSum μ ν` — the tree total on the pair skeleton at the pair
  coefficient.

## Main results

The cross collision sum:

* `CrossCollision.isLeast_crossCollisionSum` — the cross collision sum is the least solution
  in `[0, ∞]^V` of the cross collision system, at any rows.
* `CrossCollision.tsum_ofReal_prob_mul_eq_crossCollisionSum` — at nonnegative rows, the sum
  over the derivations from `R` of `μ(τ) ν(τ)` is the cross collision sum at `R`.
* `CrossCollision.crossCollisionMass_derivationMeasure` — for two proper subcritical laws, the
  cross collision mass of their derivation laws from `R` is the cross collision sum at `R`.
* `CrossCollision.crossCollisionSum_self` — at nonnegative rows the cross collision sum of a table
  with itself is the powered sum of order two; for a proper subcritical law it is the cross
  collision mass of its derivation law with itself
  (`CrossCollision.crossCollisionMass_derivationMeasure`).
* `CrossCollision.sum_mul_le_one` — two nonnegative vectors with sums at most one have inner
  product at most one; `CrossCollision.treeTotal_ofReal_le_one` — a nonnegative table with row
  sums at most one has tree total at most one; `CrossCollision.crossCollisionSum_le_one` — the
  cross collision sum of two proper laws is at most one at every rule.

The pair skeleton:

* `CrossCollision.sum_valueTuple_pair_mul` — a sum over the pair value tuples of a product of a
  function of the first values and one of the second values splits into the product of sums.
* `CrossCollision.sum_pairCoeff` — the row sum of the pair coefficient at `(R, ℓ, ℓ')` is
  `Σ_p (Σ_c μ(p, c | R, ℓ)) (Σ_c' ν(p, c' | R, ℓ'))` (any two tables);
  `CrossCollision.sum_pairCoeff_le_one` — at most one for two proper tables, at every rule.

The tangent at the least solution:

* `CrossCollision.realRadius_treeJacobian_crossCollisionSum_lt_one` — for a proper law `μ` whose
  mean matrix has spectral radius below one (`Skeleton.IsSubcriticalLaw`) and a proper law
  `ν`, the tree Jacobian at the coefficient `ofReal (μ(p|R) ν(p|R))`, read at the real values of
  the cross collision sum, has `Matrix.realRadius` below one. The argument is a domination: the
  least
  solution lies in `[0, 1]`, so the tangent is entrywise nonnegative and below the tangent at the
  all-ones point, which is the mean matrix of the product table, itself below the mean matrix
  of `μ` because every entry of `ν` is at most one.

## Modeling decisions

* The rows `μ, ν : G.ProdFun` are arbitrary real tables; they enter the tree total through
  the nonnegative extended reading of the product, so a negative product is read as `0`. Every
  identity with a sum over derivations assumes nonnegative rows, every bound assumes proper laws
  (`Skeleton.IsProperLaw`).
* JUNK VALUES. The pair coefficient is a real product and has no junk case; the tree total reads a
  negative product as `0`.
* The tangent is `TreeSystem.treeJacobian`, the `(R, S)` entry
  `Σ_p w(p|R) c_p(S) y(S)^{c_p(S) − 1} Π_{S′ ≠ S} y(S′)^{c_p(S′)}`, at the coefficient
  `w = ofReal (μ ν)` and the point `y = (crossCollisionSum μ ν).toReal`; the least solution is
  finite here (at most one at every rule), so the real reading loses nothing. The spectral radius
  is that of the whole matrix (`Matrix.realRadius`), which bounds the radius of every strongly
  connected
  component.
* Pricing coordinates. Every object here READS two laws: no row of either table is edited. When
  the tables are laws a caller has named by a formula, what a generator installs is the share
  vector the chart reads off them (`existsUnique_chart_eq_of_isSubcriticalLaw`), never the
  rows; nothing here installs anything.
* The pair skeleton is the replicating duplication `ReplicatingDuplication.replicateGraph` at
  the label family `R ↦ Φ R × Φ' R`: a production of `(R, ℓ, ℓ')` is a production `p` of `R`
  with a pair label on every child occurrence. Its projections read the first or second label
  of every rule and of every child occurrence. It is formed when every rule has a label of each
  family (`[∀ R, Nonempty (Φ R)]`, `[∀ R, Nonempty (Φ' R)]`), as the duplication requires; on a
  grammar every rule of it then keeps a production (`Skeleton.nonempty`).
  A label-dependent table on the duplication by
  `Φ` (respectively `Φ'`) is any `ProdFun` there; tables that vanish off an allowed set of
  labelled productions are covered by reading zero there, so no masked skeleton is needed to
  state the pair coefficient.
* A related object is the product of two grammars along a synchronisation
  (`Skeleton.Synchronization.pairRows` on `Synchronization.pairGraph`); its rules are
  all pairs of rules, so it is not the pair skeleton, whose two sides share one rule.

## Scope

* The value identity of the pair skeleton — that the cross collision mass of the two laws
  obtained from `μ` and `ν` by forgetting the labels equals `pairCrossSum` at the start — is not
  proved here; it needs the label-forgetting image of a labelled law.
* No bound on `pairCrossSum` is proved here; only the row sums of the pair coefficient are bounded
  (by one, for two proper tables).
* The tangent bound assumes only `μ` subcritical; `ν` enters through properness alone
  (nonnegative entries at most one). The form with the roles exchanged, `ν` the subcritical law,
  is not stated here. The bound is strict but not quantitative: no explicit margin below one is
  given, and the tangent of the pair system is not treated.

## Tags

cross collision, collision probability, tree system, Cauchy–Schwarz, pair skeleton, duplication,
tangent, spectral radius
-/

@[expose] public section
section CrossCollisionSums

open scoped BigOperators ENNReal

open PricedGrammars.ScoreTransform

namespace PricedGrammars

namespace CrossCollision

open TreeSystem Skeleton

section System

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The cross collision sum** of two row tables `μ, ν` at a rule `R`: the tree total at the
product coefficient `μ(p|R) ν(p|R)` (read in `[0, ∞]`, a negative product read as `0`), the least
solution of `Y(R) = Σ_p μ(p|R) ν(p|R) Π_S Y(S)^{c_p(S)}`. -/
noncomputable def crossCollisionSum (μ ν : G.ProdFun) : V → ℝ≥0∞ :=
  treeTotal (fun T p => ENNReal.ofReal (μ T p * ν T p))

/-- Unfolding the cross collision sum. -/
theorem crossCollisionSum_def (μ ν : G.ProdFun) :
    crossCollisionSum μ ν = treeTotal (fun T p => ENNReal.ofReal (μ T p * ν T p)) := rfl

/-- **Least solution**: the cross collision sum is the least solution in `[0, ∞]^V` of the cross
collision system. -/
theorem isLeast_crossCollisionSum (μ ν : G.ProdFun) :
    IsLeast {Y : V → ℝ≥0∞ | treeStep (fun T p => ENNReal.ofReal (μ T p * ν T p)) Y = Y}
      (crossCollisionSum μ ν) :=
  isLeast_treeTotal _

/-- **The value identity**: at nonnegative row tables `μ` and `ν`, the sum over the derivations `τ`
from a rule `R` of the product `μ(τ) ν(τ)` of their two probabilities is the cross collision sum at
`R`. -/
theorem tsum_ofReal_prob_mul_eq_crossCollisionSum (μ ν : G.ProdFun)
    (hμ : ∀ T (p : G.Production T), 0 ≤ μ T p) (hν : ∀ T (p : G.Production T), 0 ≤ ν T p) (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob μ) * ENNReal.ofReal (τ.prob ν)
      = crossCollisionSum μ ν R := by
  rw [crossCollisionSum_def, ← tsum_ofReal_prob_eq_treeTotal _
    (fun T p => mul_nonneg (hμ T p) (hν T p)) R]
  refine tsum_congr fun τ => ?_
  rw [Derivation.prob_mul, ENNReal.ofReal_mul (Derivation.prob_nonneg hμ τ)]

/-- **The cross collision sum of a table with itself is the powered sum of order two**: at a
nonnegative row table `μ`, `Σ_τ μ(τ)²` over the derivations `τ` from a rule `R`. -/
theorem crossCollisionSum_self (μ : G.ProdFun) (hμ : ∀ T (p : G.Production T), 0 ≤ μ T p)
    (R : V) : crossCollisionSum μ μ R = G.poweredSum μ 2 R := by
  rw [TreeSystem.poweredSum_eq_treeTotal μ hμ, crossCollisionSum_def]
  congr 1
  funext T p
  rw [ENNReal.ofReal_mul (hμ T p), ENNReal.rpow_two, sq]

/-- **The cross collision mass is the cross collision sum**: for two proper subcritical laws `μ` and
`ν`, `Σ_τ μ{τ} ν{τ}` over the derivations `τ` from a rule `R`, read on their derivation laws, is the
cross collision sum at `R`. -/
theorem crossCollisionMass_derivationMeasure [DecidableEq V] {μ ν : G.ProdFun}
    (hμ : G.IsProperLaw μ) (hμs : G.IsSubcriticalLaw μ) (hν : G.IsProperLaw ν)
    (hνs : G.IsSubcriticalLaw ν) (R : V) :
    Occupancy.crossCollisionMass (G.derivationMeasure μ hμ R) (G.derivationMeasure ν hν R)
      = crossCollisionSum μ ν R := by
  rw [Occupancy.crossCollisionMass_eq, ← tsum_ofReal_prob_mul_eq_crossCollisionSum μ ν hμ.1 hν.1]
  refine tsum_congr fun τ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hμ hμs,
    RootConditioning.derivationMeasure_singleton G hν hνs]

end System

/-- **The row bound**: two nonnegative vectors whose sums are at most one have inner product at
most one. -/
theorem sum_mul_le_one {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hsa : ∑ i, a i ≤ 1) (hsb : ∑ i, b i ≤ 1) : ∑ i, a i * b i ≤ 1 := by
  calc ∑ i, a i * b i ≤ ∑ i, a i * 1 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
        exact (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)).trans hsb
    _ ≤ 1 := by simpa using hsa

section System

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A nonnegative real table whose row sums are at most one at every rule has tree total at most one
at every rule. -/
theorem treeTotal_ofReal_le_one {w : G.ProdFun} (hw : ∀ T (p : G.Production T), 0 ≤ w T p)
    (hs : ∀ R, ∑ p : G.Production R, w R p ≤ 1) (R : V) :
    treeTotal (fun T p => ENNReal.ofReal (w T p)) R ≤ 1 :=
  treeTotal_le_one_of_sum_le_one _ (fun S => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hw S p, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hs S)) R

/-- **The cross collision sum of two proper laws is at most one** at every rule. -/
theorem crossCollisionSum_le_one {μ ν : G.ProdFun} (hμ : G.IsProperLaw μ)
    (hν : G.IsProperLaw ν) (R : V) : crossCollisionSum μ ν R ≤ 1 :=
  treeTotal_ofReal_le_one (fun T p => mul_nonneg (hμ.1 T p) (hν.1 T p))
    (fun S => sum_mul_le_one (hμ.1 S) (hν.1 S) (hμ.2 S).le (hν.2 S).le) R

end System

/-! ### The pair skeleton -/

section Pair

open ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
  (Φ Φ' : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]
  [∀ R, Fintype (Φ' R)] [∀ R, DecidableEq (Φ' R)] [∀ R, Nonempty (Φ R)] [∀ R, Nonempty (Φ' R)]

/-- **The pair skeleton** of two label families `Φ, Φ'`: the replicating duplication of `G` by
the pair labels, with rules `(R, ℓ, ℓ')` and productions a production of `R` with a pair label on
every child occurrence. It is formed when every rule has a label of each family. -/
abbrev pairSkeleton : Skeleton (Σ R : V, Φ R × Φ' R) :=
  replicateGraph G (fun R => Φ R × Φ' R)

variable {G Φ Φ'}

omit [∀ R, Nonempty (Φ R)] [∀ R, Nonempty (Φ' R)] in
/-- The first label projection of a rule of the pair skeleton. -/
def fstState (x : Σ R : V, Φ R × Φ' R) : Σ R : V, Φ R := ⟨x.1, x.2.1⟩

omit [∀ R, Nonempty (Φ R)] [∀ R, Nonempty (Φ' R)] in
/-- The second label projection of a rule of the pair skeleton. -/
def sndState (x : Σ R : V, Φ R × Φ' R) : Σ R : V, Φ' R := ⟨x.1, x.2.2⟩

/-- The first label projection of a production of the pair skeleton: the same production of the
skeleton, with the first label on every child occurrence. -/
def fstProduction {x : Σ R : V, Φ R × Φ' R} (e : (pairSkeleton G Φ Φ').Production x) :
    (replicateGraph G Φ).Production (fstState x) :=
  ⟨e.1, fun o => (e.2 o).1⟩

/-- The second label projection of a production of the pair skeleton. -/
def sndProduction {x : Σ R : V, Φ R × Φ' R} (e : (pairSkeleton G Φ Φ').Production x) :
    (replicateGraph G Φ').Production (sndState x) :=
  ⟨e.1, fun o => (e.2 o).2⟩

/-- **The pair coefficient** of a table `μ` on the duplication by `Φ` and a table `ν` on the
duplication by `Φ'`: at the rule `(R, ℓ, ℓ')` and the production `(p, (c, c'))` of the pair
skeleton it is `μ(p, c | R, ℓ) · ν(p, c' | R, ℓ')`. No junk case. -/
def pairCoeff (μ : (replicateGraph G Φ).ProdFun) (ν : (replicateGraph G Φ').ProdFun) :
    (pairSkeleton G Φ Φ').ProdFun :=
  fun x e => μ (fstState x) (fstProduction e) * ν (sndState x) (sndProduction e)

/-- **The pair cross collision sum**: the tree total on the pair skeleton at the pair coefficient
(read in `[0, ∞]`, a negative product read as `0`), the least solution of the cross collision system
on the pair skeleton. -/
noncomputable def pairCrossSum (μ : (replicateGraph G Φ).ProdFun)
    (ν : (replicateGraph G Φ').ProdFun) : (Σ R : V, Φ R × Φ' R) → ℝ≥0∞ :=
  treeTotal (fun x e => ENNReal.ofReal (pairCoeff μ ν x e))

omit [∀ R, DecidableEq (Φ R)] [∀ R, DecidableEq (Φ' R)] [∀ R, Nonempty (Φ R)]
  [∀ R, Nonempty (Φ' R)] in
/-- **Pair value tuples split**: summing over the pair value tuples of `p` a product of a function
of the first values and a function of the second values gives the product of the two sums. -/
theorem sum_valueTuple_pair_mul {R : V} (p : G.Production R) (f : ValueTuple G Φ p → ℝ)
    (g : ValueTuple G Φ' p → ℝ) :
    ∑ cc : ValueTuple G (fun S => Φ S × Φ' S) p,
        f (fun o => (cc o).1) * g (fun o => (cc o).2) = (∑ c, f c) * ∑ c', g c' := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

/-- **The row sums of the pair coefficient**: at a rule `(R, ℓ, ℓ')` of the pair skeleton the
row sum of `pairCoeff μ ν` is the sum over the productions `p` of `R` of the row of `μ` at
`(R, ℓ)` summed over the value tuples of `p`, times the same for `ν` at `(R, ℓ')`. -/
theorem sum_pairCoeff (μ : (replicateGraph G Φ).ProdFun) (ν : (replicateGraph G Φ').ProdFun)
    (x : Σ R : V, Φ R × Φ' R) :
    ∑ e : (pairSkeleton G Φ Φ').Production x, pairCoeff μ ν x e =
      ∑ p : G.Production x.1, (∑ c : ValueTuple G Φ p, μ ⟨x.1, x.2.1⟩ ⟨p, c⟩) *
        ∑ c' : ValueTuple G Φ' p, ν ⟨x.1, x.2.2⟩ ⟨p, c'⟩ := by
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun p _ => ?_)
  exact sum_valueTuple_pair_mul p (fun c => μ ⟨x.1, x.2.1⟩ ⟨p, c⟩)
    (fun c' => ν ⟨x.1, x.2.2⟩ ⟨p, c'⟩)

/-- **The row sums of the pair coefficient of two proper laws are at most one**, at every rule of
the pair skeleton. -/
theorem sum_pairCoeff_le_one {μ : (replicateGraph G Φ).ProdFun}
    {ν : (replicateGraph G Φ').ProdFun} (hμ : (replicateGraph G Φ).IsProperLaw μ)
    (hν : (replicateGraph G Φ').IsProperLaw ν) (x : Σ R : V, Φ R × Φ' R) :
    ∑ e : (pairSkeleton G Φ Φ').Production x, pairCoeff μ ν x e ≤ 1 := by
  have hrow : ∀ {W : Type} [Fintype W] {H : Skeleton W} {ω : H.ProdFun},
      H.IsProperLaw ω → ∀ y, ∑ e : H.Production y, ω y e ≤ 1 := by
    intro W _ H ω hω y
    exact (hω.2 y).le
  rw [sum_pairCoeff]
  refine sum_mul_le_one (fun p => Finset.sum_nonneg fun c _ => hμ.1 _ _)
    (fun p => Finset.sum_nonneg fun c _ => hν.1 _ _) ?_ ?_
  · exact ((Fintype.sum_sigma _).symm.trans_le (hrow hμ ⟨x.1, x.2.1⟩))
  · exact ((Fintype.sum_sigma _).symm.trans_le (hrow hν ⟨x.1, x.2.2⟩))

end Pair

end CrossCollision

end PricedGrammars

end CrossCollisionSums

section TangentRadius

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace CrossCollision

open TreeSystem Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The tangent of the cross collision system is strictly subcritical**: for a proper
subcritical law `μ` and a proper law `ν`, the tree Jacobian at the product coefficient, read at
the least solution, has real spectral radius below one. The route is a domination by the mean
matrix of `μ`. -/
theorem realRadius_treeJacobian_crossCollisionSum_lt_one {μ ν : G.ProdFun}
    (hμ : G.IsProperLaw μ) (hμs : G.IsSubcriticalLaw μ) (hν : G.IsProperLaw ν) :
    Matrix.realRadius (treeJacobian (fun T p => ENNReal.ofReal (μ T p * ν T p))
      (fun S => (crossCollisionSum μ ν S).toReal)) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realRadius_eq_zero_of_isEmpty]
    exact one_pos
  have hy0 : ∀ S, 0 ≤ (crossCollisionSum μ ν S).toReal := fun _ => ENNReal.toReal_nonneg
  have hy1 : ∀ S, (crossCollisionSum μ ν S).toReal ≤ 1 := fun S =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using crossCollisionSum_le_one hμ hν S)
  have hmul0 : ∀ R (p : G.Production R), 0 ≤ μ R p * ν R p := fun R p =>
    mul_nonneg (hμ.1 R p) (hν.1 R p)
  have hmul : ∀ R (p : G.Production R), μ R p * ν R p ≤ μ R p := fun R p =>
    mul_le_of_le_one_right (hμ.1 R p) (PoweredComponent.apply_le_one hν p)
  have hJ1 : treeJacobian (fun T p => ENNReal.ofReal (μ T p * ν T p)) (fun _ => 1) =
      G.meanMatrix (fun T p => μ T p * ν T p) := by
    rw [treeJacobian_one]
    congr 1
    funext T p
    exact ENNReal.toReal_ofReal (hmul0 T p)
  calc Matrix.realRadius (treeJacobian (fun T p => ENNReal.ofReal (μ T p * ν T p))
        (fun S => (crossCollisionSum μ ν S).toReal))
      ≤ Matrix.realRadius (treeJacobian (fun T p => ENNReal.ofReal (μ T p * ν T p)) (fun _ => 1)) :=
        Matrix.realRadius_mono (treeJacobian_nonneg _ hy0) (treeJacobian_mono _ hy0 hy1)
    _ < 1 := by
        rw [hJ1, Matrix.realRadius_lt_one_iff]
        exact lt_of_le_of_lt (spectralRadius_meanMatrix_mono hmul0 hmul) hμs

end CrossCollision

end PricedGrammars

end TangentRadius
