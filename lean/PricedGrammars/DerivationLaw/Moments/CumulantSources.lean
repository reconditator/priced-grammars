/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.Partition.Finpartition
public import PricedGrammars.ChargedOperator.HomogeneousProductionCharge
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw

/-!
# Cumulants of a statistic and their row sources, at every order

The law read off proper rows `Q` (a priced grammar's output) gives every real statistic `f` a
random sum `X^f_R` over the derivations from `R`. This file names, at every order `k`, the
cumulant of that sum, the per-production aggregate of the cumulants of the children, the visit
tensors of the rows, the joint cumulant of a finite family of production functions under one
row, and the partition source `b_k`: the sum over the set partitions of `{1,…,k}` into at least
two blocks of the row joint cumulant of the block quantities.

## Main definitions

* `cumulantOfMoments mom` — the moment–cumulant partition formula
  `Σ_π (−1)^{|π|−1}·(|π|−1)!·Π_{B∈π} mom B` over the set partitions of a finite index type, at a
  given moment of every block.
* `jointCumulant μ X` — the joint cumulant of a finite family of real random variables: that
  formula at the moments `∫ Π_{i∈B} X_i ∂μ`.
* `cumulant k X μ` — the `k`-th cumulant of a real random variable: the joint cumulant of `k`
  copies of `X`.
* `Skeleton.cumulantVector Q hQ f k` — `cum^f_k(R)`, the `k`-th cumulant of the statistic
  `X^f` (`Derivation.pathStat`) under the derivation measure from `R`.
* `Skeleton.condStat Q hQ f` — `y^f_p = f_p + Σ_S c_p(S)·φ^f(S)`, the conditional mean
  `Skeleton.prodCharge` of `Moments` against the mean `Skeleton.statMean` of
  `PricedLaw`.
* `Skeleton.offspringAggregate Q hQ f j` — the offspring aggregate `br_j(p) = Σ_S
  c_p(S)·cum^f_j(S)`, the
  `Skeleton.homProdCharge` of the cumulant vector.
* `Skeleton.visitTensor Q d R S` — `𝒯_d[R; S_1,…,S_d] = ⟨c_·(S_1)⋯c_·(S_d)⟩_R`.
* `Skeleton.rowJointCumulant Q R g` — the joint cumulant under the row at `R` of a finite
  family `g` of production functions, by the moment–cumulant partition formula.
* `Skeleton.blockQuantity y U j`, `Skeleton.partitionTerm`,
  `Skeleton.partitionSourceOf`, `Skeleton.bigBlockCount` — the quantity a block of
  size `j` reads (`y` at a singleton, `br_j` otherwise), the term of one set partition, the sum
  over partitions into at least two blocks at given `y` and `U`, and the number of blocks of
  size at least two.
* `Skeleton.partitionSource Q hQ f k` — `b_k(R)` at `y = y^f` and `U = U_·`.
* `Skeleton.PricedGrammar.cumulantVector`, `…condStat`, `…offspringAggregate`,
  `…visitTensor`, `…rowJointCumulant`, `…partitionSource` — the readings at a priced grammar.

## Main results

Definitional lemmas: unfolding equations, the visit tensor of order one is the entry of the
mean matrix `Skeleton.meanMatrix` of `Moments`, and the priced-grammar readings unfold to
the row-level objects at the output. Besides them, two counts of large blocks:

* `Skeleton.bigBlockCount_le_one` — a set partition of at most three points has at most one
  block of size at least two.
* `Skeleton.exists_bigBlockCount_eq_two` — some set partition of four points has two
  blocks of size at least two.

## Modeling decisions

* **Laws are outputs; cumulants are readings.** Every object reads the rows `Q` through the
  `derivationMeasure` (at a priced grammar, `Q` is the output `P(p|R)`, the pricing of
  the solved charges) or through the priced average `pricedAvg`. Cumulants are
  polynomials in moments of that one law; no reweighted law, and no other row, is formed.
* **Cumulants are moment-defined.** `jointCumulant` and `cumulant` use only the mixed moments
  `∫ Π_{i∈B} X_i ∂μ` (Bochner integral), so they are the true cumulants whenever those moments
  are finite; no exponential moment is required. JUNK VALUE: a block moment is `0` when its
  product is not integrable (Lean's Bochner convention), and the formula is evaluated with that
  `0`; under the zero measure (junk of `derivationMeasure` off subcriticality) every moment is
  `0`. The empty family has the single empty partition and joint cumulant `1`, so `cumulant 0`
  is `1`. That every moment of a statistic is finite at a priced grammar is a theorem, not part
  of the definition.
* **One partition formula.** `cumulantOfMoments` is the formula at abstract block moments; the
  derivation-level `jointCumulant` feeds it Bochner moments and the row-level `rowJointCumulant`
  feeds it the finite priced averages `pricedAvg` (the rows `Q` are any real assignment, so they
  are not read as a measure).
* **The mean in `y^f`** is the `statMean` (the Bochner integral of the statistic), not the
  first cumulant; its junk is `0` when the statistic is not integrable.
* **Row joint cumulants** use the partition formula
  `κ(g_i : i ∈ ι) = Σ_π (−1)^{|π|−1}·(|π|−1)!·Π_{B∈π} ⟨Π_{i∈B} g_i⟩_R` over the set partitions
  `π` (mathlib `Finpartition` of `Finset.univ`) of the index type (`cumulantOfMoments`). It is the
  joint cumulant when the row is a probability row. The empty family has the single empty
  partition and value `1`.
* **The partition source** at order `k` sums over the partitions of `Fin k` with at least two
  blocks; a block `B` reads `blockQuantity y U |B|`. At `k = 0, 1` the sum is empty (`0`); the
  source is meant for `k ≥ 2`. The algebraic `partitionSourceOf` takes `y` and the family `U`
  as arguments, so fixed-order sources can be compared with it at any inputs.
* **The visit tensor** takes the order `d` and a tuple `S : Fin d → V`; its order-one instance is
  the mean matrix `meanMatrix`.
* **Signed statistics and general charge.** `f` is any real production function, the rows are
  any proper assignment, and a priced grammar carries a general positive charge and a general
  share vector; nothing reads the `cost` field.

## Scope

Objects, definitional lemmas and the two block counts above. Nothing here proves that the
moment generating function of
a statistic is finite, that `cumulantVector` at order one equals `statMean`, that `cumulant`
agrees with the derivatives at `0` of mathlib's `cgf` where that function is smooth, that the
cumulant vectors solve `(I − M)·cum_k = b_k`, that `partitionSource` at orders `2, 3, 4` equals
the variance, third or fourth sources, any share-gap form of a source, which visit
tensors a term of `b_k` reads, or that `rowJointCumulant` is multilinear or symmetric.

## Tags

cumulant, joint cumulant, set partition, offspring aggregate, visit tensor, row source
-/

@[expose] public section

open scoped BigOperators

open MeasureTheory

namespace PricedGrammars

/-! ### Cumulants from moments -/

section Cumulant

/-- **The moment–cumulant partition formula** at given block moments `mom`:
`Σ_π (−1)^{|π|−1}·(|π|−1)!·Π_{B∈π} mom B`, summed over the set partitions `π` of the finite index
type `ι` (mathlib `Finpartition` of `Finset.univ`). For the empty index type the single empty
partition gives `1`. -/
noncomputable def cumulantOfMoments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mom : Finset ι → ℝ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset ι),
    (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ B ∈ π.parts, mom B

/-- Unfolding the partition formula. -/
lemma cumulantOfMoments_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (mom : Finset ι → ℝ) :
    cumulantOfMoments mom =
      ∑ π : Finpartition (Finset.univ : Finset ι),
        (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
          ∏ B ∈ π.parts, mom B := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The joint cumulant** of a finite family `X` of real random variables under a measure `μ`:
the moment–cumulant partition formula at the mixed moments `∫ Π_{i∈B} X_i ∂μ` of the blocks.
JUNK VALUE: a block moment is `0` when its product is not integrable (Bochner convention), and
the formula is evaluated with that `0`; the empty family has joint cumulant `1`. -/
noncomputable def jointCumulant (μ : Measure Ω) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) : ℝ :=
  cumulantOfMoments fun B => ∫ ω, ∏ i ∈ B, X i ω ∂μ

/-- Unfolding the joint cumulant. -/
lemma jointCumulant_eq (μ : Measure Ω) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) :
    jointCumulant μ X = cumulantOfMoments fun B => ∫ ω, ∏ i ∈ B, X i ω ∂μ := rfl

/-- **The `k`-th cumulant** of a real random variable `X` under a measure `μ`: the joint cumulant
of `k` copies of `X`, a polynomial in the moments `∫ X^j ∂μ`, `j ≤ k`. JUNK VALUE: those of
`jointCumulant` (a non-integrable power has moment `0`); `cumulant 0 X μ = 1`. -/
noncomputable def cumulant (k : ℕ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  jointCumulant μ fun _ : Fin k => X

/-- Unfolding the cumulant. -/
lemma cumulant_eq (k : ℕ) (X : Ω → ℝ) (μ : Measure Ω) :
    cumulant k X μ = jointCumulant μ fun _ : Fin k => X := rfl

end Cumulant

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Row objects: visit tensors and joint cumulants -/

section Rows

variable (G : Skeleton V)

/-- **The visit tensor** of order `d` at `R`:
`𝒯_d[R; S_1,…,S_d] = ⟨c_·(S_1)⋯c_·(S_d)⟩_R`, the priced average (`pricedAvg`) under the
rows `Q` of the product of the child counts of the listed rules. -/
noncomputable def visitTensor (Q : G.ProdFun) (d : ℕ) (R : V) (S : Fin d → V) : ℝ :=
  G.pricedAvg Q R fun p => ∏ i, (G.mult R p (S i) : ℝ)

/-- Unfolding the visit tensor. -/
lemma visitTensor_eq (Q : G.ProdFun) (d : ℕ) (R : V) (S : Fin d → V) :
    G.visitTensor Q d R S = G.pricedAvg Q R fun p => ∏ i, (G.mult R p (S i) : ℝ) := rfl

/-- The visit tensor of order one is the mean matrix of the rows (`meanMatrix`). -/
@[simp]
lemma visitTensor_one (Q : G.ProdFun) (R : V) (S : Fin 1 → V) :
    G.visitTensor Q 1 R S = G.meanMatrix Q R (S 0) := by
  simp [visitTensor, pricedAvg, meanMatrix_apply]

/-- **The joint cumulant under the row at `R`** of a finite family `g` of production functions,
by the moment–cumulant formula (`cumulantOfMoments`)
`κ_R(g) = Σ_π (−1)^{|π|−1}·(|π|−1)!·Π_{B∈π} ⟨Π_{i∈B} g_i⟩_R`, summed over the set partitions `π`
of the index type and read with the priced average `pricedAvg` under the rows `Q`. The
empty family has value `1`. -/
noncomputable def rowJointCumulant (Q : G.ProdFun) (R : V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → G.Production R → ℝ) : ℝ :=
  cumulantOfMoments fun B => G.pricedAvg Q R fun p => ∏ i ∈ B, g i p

/-- Unfolding the row joint cumulant. -/
lemma rowJointCumulant_eq (Q : G.ProdFun) (R : V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → G.Production R → ℝ) :
    G.rowJointCumulant Q R g =
      cumulantOfMoments fun B => G.pricedAvg Q R fun p => ∏ i ∈ B, g i p := rfl

end Rows

/-! ### Partition sources at given block quantities -/

section PartitionSource

variable (G : Skeleton V)

/-- **The quantity read by a block of size `j`**: `y` at a singleton, `U j` at every other size.
-/
def blockQuantity (y : G.ProdFun) (U : ℕ → G.ProdFun) (j : ℕ) : G.ProdFun :=
  if j = 1 then y else U j

/-- A singleton block reads `y`. -/
@[simp]
lemma blockQuantity_one (y : G.ProdFun) (U : ℕ → G.ProdFun) : G.blockQuantity y U 1 = y := rfl

/-- A block of size other than one reads `U j`. -/
lemma blockQuantity_of_ne_one (y : G.ProdFun) (U : ℕ → G.ProdFun) {j : ℕ} (hj : j ≠ 1) :
    G.blockQuantity y U j = U j := if_neg hj

/-- **The term of one set partition** `π` of `{1,…,k}` at `R`: the row joint cumulant, over the
blocks of `π`, of the block quantities (`blockQuantity y U |B|` at the block `B`). -/
noncomputable def partitionTerm (Q y : G.ProdFun) (U : ℕ → G.ProdFun) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (R : V) : ℝ :=
  G.rowJointCumulant Q R fun B : π.parts => G.blockQuantity y U (B : Finset (Fin k)).card R

/-- Unfolding the term of a set partition. -/
lemma partitionTerm_eq (Q y : G.ProdFun) (U : ℕ → G.ProdFun) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (R : V) :
    G.partitionTerm Q y U π R =
      G.rowJointCumulant Q R fun B : π.parts =>
        G.blockQuantity y U (B : Finset (Fin k)).card R := rfl

/-- **The number of blocks of size at least two** of a set partition. -/
def bigBlockCount {k : ℕ} (π : Finpartition (Finset.univ : Finset (Fin k))) : ℕ :=
  (π.parts.filter fun B => 2 ≤ B.card).card

/-- **The partition source at given block quantities**: at order `k`, the sum over the set
partitions of `{1,…,k}` into at least two blocks of their terms. It is `0` at `k = 0, 1` (no such
partition). -/
noncomputable def partitionSourceOf (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (k : ℕ) : V → ℝ :=
  fun R => ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).filter
    (fun π => 2 ≤ π.parts.card), G.partitionTerm Q y U π R

/-- Unfolding the partition source at given block quantities. -/
lemma partitionSourceOf_apply (Q y : G.ProdFun) (U : ℕ → G.ProdFun) (k : ℕ) (R : V) :
    G.partitionSourceOf Q y U k R =
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k)))).filter
        (fun π => 2 ≤ π.parts.card), G.partitionTerm Q y U π R := rfl

end PartitionSource

/-! ### The law-level objects -/

section Law

variable (G : Skeleton V) [DecidableEq V]

/-- **The cumulant vector** `cum^f_k(R)`: the `k`-th cumulant of the statistic `X^f` (`pathStat`)
under the derivation measure from `R` of the proper rows `Q`, moment-defined. JUNK
VALUE: those of `cumulant` (a non-integrable power has moment `0`); off subcriticality (zero
measure) every moment is `0`. -/
noncomputable def cumulantVector (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (k : ℕ) :
    V → ℝ :=
  fun R => cumulant k (fun τ : G.Derivation R => τ.pathStat f) (G.derivationMeasure Q hQ R)

/-- Unfolding the cumulant vector. Here the rows `Q` are proper. -/
lemma cumulantVector_apply (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (k : ℕ)
    (R : V) :
    G.cumulantVector Q hQ f k R =
      cumulant k (fun τ : G.Derivation R => τ.pathStat f) (G.derivationMeasure Q hQ R) := rfl

/-- **The conditional mean statistic** `y^f_p = f_p + Σ_S c_p(S)·φ^f(S)`: the `prodCharge` of `f`
against the mean vector `φ^f = statMean Q hQ f`. Here the rows `Q` are proper. JUNK VALUE: a mean
`φ^f(S)` is `0` where the statistic is not integrable. -/
noncomputable def condStat (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) : G.ProdFun :=
  fun _ p => G.prodCharge f (G.statMean Q hQ f) p

/-- Unfolding the conditional mean statistic. Here the rows `Q` are proper. -/
lemma condStat_apply (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (R : V)
    (p : G.Production R) : G.condStat Q hQ f R p = G.prodCharge f (G.statMean Q hQ f) p := rfl

/-- **The offspring aggregate** `br_j(p) = Σ_S c_p(S)·cum^f_j(S)`: the child sum
`Skeleton.homProdCharge` of the cumulant vector of order `j`. Here the rows `Q` are proper. -/
noncomputable def offspringAggregate (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (j : ℕ)
    :
    G.ProdFun :=
  fun _ p => Skeleton.homProdCharge G (G.cumulantVector Q hQ f j) p

/-- Unfolding the offspring aggregate. Here the rows `Q` are proper. -/
lemma offspringAggregate_apply (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (j : ℕ)
    (R : V) (p : G.Production R) :
    G.offspringAggregate Q hQ f j R p = ∑ S, (G.mult R p S : ℝ) * G.cumulantVector Q hQ f j S := rfl

/-- **The partition source** `b_k(R)`: the sum over the set partitions of `{1,…,k}` into at least
two blocks of the row joint cumulant of the block quantities, `y^f` at a singleton and `br_j` at a
block of size `j`. Meant for `k ≥ 2`; `0` at `k = 0, 1`. Here the rows `Q` are proper. -/
noncomputable def partitionSource (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (k : ℕ) :
    V → ℝ :=
  G.partitionSourceOf Q (G.condStat Q hQ f) (G.offspringAggregate Q hQ f) k

/-- Unfolding the partition source. Here the rows `Q` are proper. -/
lemma partitionSource_eq (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (k : ℕ) :
    G.partitionSource Q hQ f k =
      G.partitionSourceOf Q (G.condStat Q hQ f) (G.offspringAggregate Q hQ f) k := rfl

end Law

/-! ### Readings at a priced grammar -/

namespace PricedGrammar

variable {G : Skeleton V}

/-- **The visit tensor** of a priced grammar, under its output rows. -/
noncomputable def visitTensor (P : G.PricedGrammar) (d : ℕ) (R : V) (S : Fin d → V) : ℝ :=
  G.visitTensor P.output d R S

/-- The visit tensor of a priced grammar unfolds. -/
@[simp]
lemma visitTensor_eq (P : G.PricedGrammar) (d : ℕ) (R : V) (S : Fin d → V) :
    P.visitTensor d R S = G.visitTensor P.output d R S := rfl

/-- **The row joint cumulant** of a priced grammar, under its output rows. -/
noncomputable def rowJointCumulant (P : G.PricedGrammar) (R : V) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : ι → G.Production R → ℝ) : ℝ :=
  G.rowJointCumulant P.output R g

/-- The row joint cumulant of a priced grammar unfolds. -/
@[simp]
lemma rowJointCumulant_eq (P : G.PricedGrammar) (R : V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → G.Production R → ℝ) : P.rowJointCumulant R g = G.rowJointCumulant P.output R g := rfl

variable [DecidableEq V]

/-- **The cumulant vector** `cum^f_k` of a priced grammar. -/
noncomputable def cumulantVector (P : G.PricedGrammar) (f : G.ProdFun) (k : ℕ) : V → ℝ :=
  G.cumulantVector P.output P.output_isProperLaw f k

/-- The cumulant vector of a priced grammar unfolds. -/
@[simp]
lemma cumulantVector_eq (P : G.PricedGrammar) (f : G.ProdFun) (k : ℕ) :
    P.cumulantVector f k = G.cumulantVector P.output P.output_isProperLaw f k := rfl

/-- **The conditional mean statistic** `y^f` of a priced grammar. -/
noncomputable def condStat (P : G.PricedGrammar) (f : G.ProdFun) : G.ProdFun :=
  G.condStat P.output P.output_isProperLaw f

/-- The conditional mean statistic of a priced grammar unfolds. -/
@[simp]
lemma condStat_eq (P : G.PricedGrammar) (f : G.ProdFun) :
    P.condStat f = G.condStat P.output P.output_isProperLaw f := rfl

/-- **The offspring aggregate** `br_j` of a priced grammar. -/
noncomputable def offspringAggregate (P : G.PricedGrammar) (f : G.ProdFun) (j : ℕ) : G.ProdFun :=
  G.offspringAggregate P.output P.output_isProperLaw f j

/-- The offspring aggregate of a priced grammar unfolds. -/
@[simp]
lemma offspringAggregate_eq (P : G.PricedGrammar) (f : G.ProdFun) (j : ℕ) :
    P.offspringAggregate f j = G.offspringAggregate P.output P.output_isProperLaw f j := rfl

/-- **The partition source** `b_k` of a priced grammar. -/
noncomputable def partitionSource (P : G.PricedGrammar) (f : G.ProdFun) (k : ℕ) : V → ℝ :=
  G.partitionSource P.output P.output_isProperLaw f k

/-- The partition source of a priced grammar unfolds. -/
@[simp]
lemma partitionSource_eq (P : G.PricedGrammar) (f : G.ProdFun) (k : ℕ) :
    P.partitionSource f k = G.partitionSource P.output P.output_isProperLaw f k := rfl

end PricedGrammar

/-- **At most three points leave room for one large block.** In a set partition of a type with at
most three elements, at most one block has size at least two: two such blocks would already use
four points. -/
lemma bigBlockCount_le_one {k : ℕ} (hk : k ≤ 3)
    (π : Finpartition (Finset.univ : Finset (Fin k))) : bigBlockCount π ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (π.parts.filter fun B => 2 ≤ B.card).card := Nat.not_le.mp hcon
  have hsm : (π.parts.filter fun B => 2 ≤ B.card).card • 2
      ≤ ∑ B ∈ π.parts.filter (fun B => 2 ≤ B.card), B.card :=
    Finset.card_nsmul_le_sum _ _ 2 fun _ hx => (Finset.mem_filter.mp hx).2
  rw [smul_eq_mul] at hsm
  have hle : ∑ B ∈ π.parts.filter (fun B => 2 ≤ B.card), B.card ≤ ∑ B ∈ π.parts, B.card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hk' := π.sum_card_parts
  rw [Finset.card_univ, Fintype.card_fin] at hk'
  omega

/-- **Four points allow two large blocks.** The pairing `{0,1} ∪ {2,3}` is a set partition of four
points into two blocks, both of size at least two. -/
lemma exists_bigBlockCount_eq_two :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      2 ≤ π.parts.card ∧ bigBlockCount π = 2 :=
  ⟨⟨{{0, 1}, {2, 3}}, by decide, by decide, by decide⟩, by decide, by decide⟩

end Skeleton

end PricedGrammars
