/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase

/-!
# The powered systems as tree systems

The tree total `Z_w(R) = Σ_τ Π_{u ∈ τ} w(p_u)` of a coefficient table `w` (`TreeSystem.treeTotal`)
and its tree operator `T_w` (`TreeSystem.treeStep`) carry the series over derivations whose
summand is multiplicative along the derivation. This module identifies four such series, and
their one-step operators, with the tree total and the tree operator at an explicit table:

* the powered sum `Y_k(R) = Σ_τ Q(τ)^k`, at the table `w(p) = Q(p|R)^k`;
* the two-law powered sum `Z^{(α)}(R) = Σ_τ P(τ)^α Q(τ)^{1−α}` (a derivation `P` does not reach
  counting `0`), at the table `w(p) = P(p|R)^α Q(p|R)^{1−α}` on the productions with
  `0 < P(p|R)` and `0` elsewhere;
* the charged powered sum `Z^B_{β,z}(R) = Σ_τ Q(τ)^β e^{−z Γ_B(τ)}`, at the table
  `w(p) = Q(p|R)^β e^{−z B(p)}`;
* the charge census `Z^γ_θ(R) = Σ_τ e^{−θ Γ_γ(τ)}`, at the table `w(p) = e^{−θ γ(p)}`.

With these identifications the closure, least-solution and iteration results of the tree system
(`TreeSystem.treeStep_treeTotal`, `TreeSystem.isLeast_treeTotal`,
`TreeSystem.treeTotal_eq_iSup_iterate`) read directly on each series.

## Main results

* `TreeSystem.ofReal_prob_rpow_eq_derivFactor` — at nonnegative rows `Q` and every real order `k`,
  `Q(τ)^k` read in `[0, ∞]` is the product of the powered extended rows over the nodes of `τ`.
* `TreeSystem.poweredSum_eq_treeTotal` — at nonnegative rows, every real order: the powered sum is
  the tree total at `w(p) = Q(p|R)^k`.
* `TreeSystem.poweredStep_eq_treeStep`, `TreeSystem.poweredIter_eq_iterate_treeStep` — for any rows
  and every real order, the powered operator is the tree operator at that table and the powered
  iteration from zero is the tree iteration from zero.
* `TreeSystem.derivFactor_twoLawFactor` — at nonnegative rows `P`, `Q`: the product of the two-law
  production factors over a derivation is the two-law summand of the derivation.
* `TreeSystem.twoLawPoweredSum_eq_treeTotal` — at nonnegative rows, every real order: the two-law
  powered sum is the tree total at the two-law production factor;
  `TreeSystem.twoLawPoweredStep_eq_treeStep` — its operator is the tree operator there (any rows).
* `TreeSystem.chargedPoweredSum_eq_treeTotal` — at nonnegative rows `Q`, every real production
  function `B`, order `β` and rate `z`: the charged powered sum is a tree total;
  `TreeSystem.chargedPoweredStep_eq_treeStep` — its operator is the tree operator there (any rows).
* `TreeSystem.chargeCensus_eq_treeTotal` — for every real production function `γ` and every real
  `θ`: the charge census is the tree total at `w(p) = e^{−θ γ(p)}`.

## Modeling decisions

* Every series and every table lives in `[0, ∞]`; rows enter through `ENNReal.ofReal`, so a
  negative row value is read as `0` on both sides of every identity, and an infinite series is
  `∞` on both sides. No finiteness hypothesis is needed.
* Real powers are `ENNReal.rpow`, with its conventions: `0^0 = 1` and `0^k = ∞` for `k < 0`.
  The identities hold at these values too: the row value `Q(p|R)` read in `[0, ∞]` is finite,
  so the power of a product of such values is the product of their powers at every real order.
* The two-law table is the production factor `Skeleton.twoLawFactor`, which is
  `0` on a production with `P(p|R) ≤ 0`; with nonnegative rows `P`, a derivation has positive
  `P`-probability exactly when every production it applies has `0 < P(p|R)`, which is how the
  mask of the series and the mask of the table agree.
* The charge `B` or `γ` is any real production function; the exponential weight
  `e^{−z B(p)}` is positive, so it needs no sign hypothesis.
* Every identity holds on every skeleton.

## Scope

* The series identities assume nonnegative rows (`0 ≤ Q`, and `0 ≤ P` for the two-law sum);
  the operator identities need no hypothesis on the rows.
* The module identifies objects; it proves no finiteness, no criterion for finiteness and no
  value of any of these series. No statement here names the collision probability or a Rényi
  diversity.
* Nothing here reads a pricing: the rows are arbitrary nonnegative rows, and a law that is a
  pricing output is a special case.

## Tags

tree total, powered sum, two-law powered sum, charged powered sum, charge census
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.ScoreTransform

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The powered sum -/

/-- **The powered probability of a derivation is a product over its nodes**: at nonnegative
rows `Q` and every real order `k`, `Q(τ)^k` read in `[0, ∞]` is the product of the powered
extended rows `Q(p|R)^k` over the nodes of `τ`. -/
theorem ofReal_prob_rpow_eq_derivFactor (Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p)
    (k : ℝ) :
    ∀ {R : V} (τ : G.Derivation R),
      ENNReal.ofReal (τ.prob Q) ^ k = derivFactor (fun T p => ENNReal.ofReal (Q T p) ^ k) τ
  | R, .node p ch => by
      rw [Skeleton.Derivation.prob_node, derivFactor_node, ENNReal.ofReal_mul (hQ R p),
        ENNReal.ofReal_prod_of_nonneg fun c _ =>
          Skeleton.Derivation.prob_nonneg hQ (ch c.1 c.2),
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
        ← ENNReal.prod_rpow_of_ne_top (fun _ _ => ENNReal.ofReal_ne_top)]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => ofReal_prob_rpow_eq_derivFactor Q hQ k _)

/-- **The powered sum is a tree total**: at nonnegative rows `Q` and every real order `k`,
`Y_k(R) = Σ_τ Q(τ)^k` is the tree total at the table `w(p) = Q(p|R)^k`. -/
theorem poweredSum_eq_treeTotal (Q : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) (k : ℝ)
    (R : V) :
    G.poweredSum Q k R = treeTotal (fun T p => ENNReal.ofReal (Q T p) ^ k) R :=
  tsum_congr fun τ => ofReal_prob_rpow_eq_derivFactor Q hQ k τ

/-- **The powered operator is the tree operator** at the table `w(p) = Q(p|R)^k`, for every rows
`Q` and every real order `k`. -/
theorem poweredStep_eq_treeStep (Q : G.ProdFun) (k : ℝ) (Y : V → ℝ≥0∞) :
    G.poweredStep Q k Y = treeStep (fun T p => ENNReal.ofReal (Q T p) ^ k) Y :=
  rfl

/-- **The powered iteration from zero is the tree iteration from zero** at the table
`w(p) = Q(p|R)^k`, for every rows `Q`, every real order `k` and every number of steps. -/
theorem poweredIter_eq_iterate_treeStep (Q : G.ProdFun) (k : ℝ) (t : ℕ) :
    G.poweredIter Q k t = (treeStep (fun T p => ENNReal.ofReal (Q T p) ^ k))^[t] 0 :=
  rfl

/-! ### The two-law powered sum -/

/-- The product over a derivation of the indicator of a positive row is the indicator of a
positive derivation probability, at nonnegative rows. -/
theorem derivFactor_indicator_pos (P : G.ProdFun) (hP : ∀ T (p : G.Production T), 0 ≤ P T p) :
    ∀ {R : V} (τ : G.Derivation R),
      derivFactor (fun T p => if 0 < P T p then (1 : ℝ≥0∞) else 0) τ
        = if 0 < τ.prob P then 1 else 0
  | R, .node p ch => by
      classical
      rw [derivFactor_node, Skeleton.Derivation.prob_node,
        Finset.prod_congr rfl fun c _ => derivFactor_indicator_pos P hP (ch c.1 c.2),
        Finset.prod_boole]
      have hnn : ∀ c : Σ S : V, Fin (G.mult R p S), 0 ≤ (ch c.1 c.2).prob P := fun c =>
        Skeleton.Derivation.prob_nonneg hP (ch c.1 c.2)
      have hiff : 0 < P R p * ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P ↔
          0 < P R p ∧ ∀ c ∈ (Finset.univ : Finset (Σ S : V, Fin (G.mult R p S))),
            0 < (ch c.1 c.2).prob P := by
        simp only [lt_iff_le_and_ne, hP R p, Finset.prod_nonneg fun c _ => hnn c,
          mul_nonneg, hnn, true_and, ne_comm (a := (0 : ℝ)), ne_eq, mul_eq_zero,
          Finset.prod_eq_zero_iff, not_or, not_exists, Finset.mem_univ,
          forall_const]
      by_cases h1 : 0 < P R p <;>
        by_cases h2 : ∀ c ∈ (Finset.univ : Finset (Σ S : V, Fin (G.mult R p S))),
          0 < (ch c.1 c.2).prob P <;>
        simp [h1, h2, hiff]

/-- **The two-law factor multiplies to the two-law summand**: at nonnegative rows `P`, `Q` and
every real order `α`, the product of `Skeleton.twoLawFactor` over the nodes of a
derivation `τ` is `P(τ)^α Q(τ)^{1−α}` when `0 < P(τ)` and `0` otherwise. -/
theorem derivFactor_twoLawFactor (P Q : G.ProdFun) (hP : ∀ T (p : G.Production T), 0 ≤ P T p)
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) (α : ℝ) {R : V} (τ : G.Derivation R) :
    derivFactor (G.twoLawFactor P Q α) τ
      = if 0 < τ.prob P then
          ENNReal.ofReal (τ.prob P) ^ α * ENNReal.ofReal (τ.prob Q) ^ (1 - α) else 0 := by
  have e : G.twoLawFactor P Q α = fun T p =>
      (if 0 < P T p then (1 : ℝ≥0∞) else 0) *
        (ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α)) := by
    funext T p
    rw [Skeleton.twoLawFactor_eq]
    split_ifs <;> simp
  rw [e, derivFactor_mul, derivFactor_mul, derivFactor_indicator_pos P hP,
    ← ofReal_prob_rpow_eq_derivFactor P hP, ← ofReal_prob_rpow_eq_derivFactor Q hQ]
  split_ifs <;> simp

/-- **The two-law powered sum is a tree total**: at nonnegative rows `P`, `Q` and every real
order `α`, `Z^{(α)}(R) = Σ_τ P(τ)^α Q(τ)^{1−α}` (a derivation with `P(τ) = 0` counting `0`) is the
tree total at the two-law production factor, written out. -/
theorem twoLawPoweredSum_eq_treeTotal (P Q : G.ProdFun) (hP : ∀ T (p : G.Production T), 0 ≤ P T p)
    (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p) (α : ℝ) (R : V) :
    G.twoLawPoweredSum P Q α R
      = treeTotal (fun T p => if 0 < P T p then
          ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) R :=
  tsum_congr fun τ => (derivFactor_twoLawFactor P Q hP hQ α τ).symm

/-- **The two-law powered operator is the tree operator** at the two-law production factor, written
out, for any rows `P`, `Q` and every real order `α`. -/
theorem twoLawPoweredStep_eq_treeStep (P Q : G.ProdFun) (α : ℝ) (Y : V → ℝ≥0∞) :
    G.twoLawPoweredStep P Q α Y
      = treeStep (fun T p => if 0 < P T p then
          ENNReal.ofReal (P T p) ^ α * ENNReal.ofReal (Q T p) ^ (1 - α) else 0) Y :=
  rfl

/-! ### The charged powered sum and the charge census -/

/-- The product of the weights `e^{−z B(p)}` over the nodes of a derivation, read in `[0, ∞]`,
is `e^{−z Γ_B(τ)}`. -/
theorem derivFactor_ofReal_exp_charge (B : G.ProdFun) (z : ℝ) {R : V} (τ : G.Derivation R) :
    derivFactor (fun T p => ENNReal.ofReal (Real.exp (-(z * B T p)))) τ
      = ENNReal.ofReal (Real.exp (-(z * τ.pathStat B))) := by
  rw [← ofReal_prob_eq_derivFactor _ (fun _ _ => (Real.exp_pos _).le),
    Skeleton.prob_expCharge]

/-- **The charged powered sum is a tree total**: at nonnegative rows `Q`, for every real
production function `B`, order `β` and rate `z`, `Z^B_{β,z}(R) = Σ_τ Q(τ)^β e^{−z Γ_B(τ)}` is the
tree total at the table `w(p) = Q(p|R)^β e^{−z B(p)}`. -/
theorem chargedPoweredSum_eq_treeTotal (Q B : G.ProdFun) (hQ : ∀ T (p : G.Production T), 0 ≤ Q T p)
    (β z : ℝ) (R : V) :
    G.chargedPoweredSum Q B β z R
      = treeTotal (fun T p =>
          ENNReal.ofReal (Q T p) ^ β * ENNReal.ofReal (Real.exp (-(z * B T p)))) R :=
  tsum_congr fun τ => by
    rw [derivFactor_mul, ← ofReal_prob_rpow_eq_derivFactor Q hQ, derivFactor_ofReal_exp_charge]

/-- **The charged powered operator is the tree operator** at the table
`w(p) = Q(p|R)^β e^{−z B(p)}`, for every rows `Q`, production function `B`, order `β` and rate
`z`. -/
theorem chargedPoweredStep_eq_treeStep (Q B : G.ProdFun) (β z : ℝ) (Y : V → ℝ≥0∞) :
    G.chargedPoweredStep Q B β z Y
      = treeStep (fun T p =>
          ENNReal.ofReal (Q T p) ^ β * ENNReal.ofReal (Real.exp (-(z * B T p)))) Y :=
  rfl

/-- **The charge census is a tree total**: for every real production function `γ` and every
real `θ`, `Z^γ_θ(R) = Σ_τ e^{−θ Γ_γ(τ)}` is the tree total at the table `w(p) = e^{−θ γ(p)}`. -/
theorem chargeCensus_eq_treeTotal (γ : G.ProdFun) (θ : ℝ) (R : V) :
    G.chargeCensus γ θ R = treeTotal (fun T p => ENNReal.ofReal (Real.exp (-(θ * γ T p)))) R :=
  tsum_congr fun τ => (derivFactor_ofReal_exp_charge γ θ τ).symm

end TreeSystem

end PricedGrammars
