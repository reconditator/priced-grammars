/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.OneBit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring

/-!
# The cluster witness

A two-rule engine–laggard instance at which the `K = 2` (and `K = 1`)
coinductive certificate inequality fails for the potential `ψ₂` defined
below, in exact rational arithmetic. It is a labelled witness: one explicit
skeleton, at the step charge `1 + cost` with equal shares (the charged operator
`Φ` and its fixed point), with costs chosen to make the numbers exact.

Two rules `X, Y` at the common scale `V₀ = 10⁶`:

* `X`: 20 productions `[X]`, 10 productions `[Y]`, one κ-costed escape;
* `Y`: 100 productions `[Y]`, one κ-costed escape;

with the escape costs fixed so that `Γ̄ ≡ V₀` is an *exact* fixed point,
and the supersolution `x = (1+ξ^rel)·Γ̄`, `ξ^rel = (2, 1)`, `ξ^rel_∞ = 2`.

## Main definitions

* `V₀`, `invEscX`, `invEscY`, `costX`, `costY` — the common scale and the
  escape data, fixed so that `Γ̄ ≡ V₀` solves exactly.
* `clusterG` — the witness skeleton on `V = Bool` (`X = true`, `Y = false`).
* `clusterSolvedCharge`, `clusterx` — the exact fixed point `Γ̄ ≡ V₀` and the
  supersolution `x = (1+ξ^rel)·Γ̄`.
* `clusterJe` — the product `J·e` with `e = x − Γ̄`, via the Jacobian `Skeleton.jacMatrix`
  of `HarmonicPolicyJacobian`.
* `clusterPsi` — the coinductive potential `ψ₂ = max(e − ξ^rel_∞·Γ̄/2, e − Je, 0)`
  at `ξ^rel_∞ = 2`.

## Main results

* `isFixedPoint_clusterSolvedCharge` — `Γ̄` is a fixed point.
* `Phi_clusterx_le` — `x` is a supersolution, `Φ(x) ≤ x`; `clusterSolvedCharge_le_clusterx`,
  `sub_clusterSolvedCharge_le_two_mul` place it inside the `ξ^rel_∞`-cap.
* `add_aqApply_two_clusterPsi_lt_clusterPsi` — the `K = 2` coinductive inequality
  `ψ₂ ≤ r + A_q r + A_q² ψ₂` **fails at `X`**, with `r = x − Φ(x)` and the
  `A_q`-action `Skeleton.aqApply` of `OneBit`, the action of the one-bit theorem.
* `add_aqApply_clusterPsi_lt_clusterPsi` — the one-step `K = 1` form fails too.

## Modeling decisions

* The skeleton is `clusterG` on `Bool`: `X` has 30 recursive productions (20 to
  `X`, 10 to `Y`) and one reference-free escape, `Y` has 100 productions to
  `Y` and one escape. Only the escapes carry a cost, `invEscX⁻¹ − 1` and
  `invEscY⁻¹ − 1`, which are nonnegative (`costX_nonneg`, `costY_nonneg`), so
  `clusterG` is an ordinary skeleton with a nonnegative cost field.
* The costs are chosen so that `Γ̄ ≡ V₀` is an exact fixed point of the charged operator at the step
  charge; `V₀ = 10⁶` is a scale, not a limit.
* The potential `ψ₂` is the explicit formula `clusterPsi`, built from
  `e = x − Γ̄`, the Jacobian action `J·e` at `Γ̄` (`jacMatrix`) and the cap
  `ξ^rel_∞ = 2`.

## Scope

* This is a single witness: it shows that the inequality fails for this
  potential at this skeleton and this supersolution. It does not show that every
  potential fails, that the certificate fails for every `K`, or that it fails
  along scaled variants of the family; none of these is formalised here.
* Everything is at the step charge with equal shares; no general charge or
  share vector is involved.

## Implementation notes

Every step is exact rational arithmetic on `ℝ`: the two block-sum collapses
`sum_fin31`/`sum_fin101` reduce each `Finset` sum over the productions of a
rule to a three- or two-term expression.

## Tags

witness, skeleton, counterexample, coinductive certificate, policy iteration,
supersolution
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ClusterWitness

/-- The common scale `V₀ = 10⁶` of the cluster witness. -/
noncomputable def V₀ : ℝ := 10^6

/-- Reciprocal escape production charge at the rule `X` of the cluster witness, fixed so that
`Γ̄ ≡ V₀` solves exactly (`isFixedPoint_clusterSolvedCharge`). -/
noncomputable def invEscX : ℝ := 31/V₀ - 30/(V₀ + 1)

/-- Reciprocal escape production charge at the rule `Y` of the cluster witness, fixed so that
`Γ̄ ≡ V₀` solves exactly (`isFixedPoint_clusterSolvedCharge`). -/
noncomputable def invEscY : ℝ := 101/V₀ - 100/(V₀ + 1)

/-- The reciprocal escape production charge at the rule `X` of the cluster witness is positive. -/
lemma invEscX_pos : 0 < invEscX := by unfold invEscX V₀; norm_num

/-- The reciprocal escape production charge at the rule `Y` of the cluster witness is positive. -/
lemma invEscY_pos : 0 < invEscY := by unfold invEscY V₀; norm_num

/-- The reciprocal escape production charge at the rule `X` of the cluster witness is at most `1`:
its escape cost is nonnegative. -/
lemma invEscX_le_one : invEscX ≤ 1 := by unfold invEscX V₀; norm_num

/-- The reciprocal escape production charge at the rule `Y` of the cluster witness is at most `1`:
its escape cost is nonnegative. -/
lemma invEscY_le_one : invEscY ≤ 1 := by unfold invEscY V₀; norm_num

/-- The production costs at the rule `X` of the cluster witness: `0` on the 30 recursive productions
and `invEscX⁻¹ − 1` on the escape. -/
noncomputable def costX (p : Fin 31) : ℝ :=
  if (p : ℕ) < 30 then 0 else invEscX⁻¹ - 1

/-- The production costs at the rule `Y` of the cluster witness: `0` on the 100 recursive
productions and `invEscY⁻¹ − 1` on the escape. -/
noncomputable def costY (p : Fin 101) : ℝ :=
  if (p : ℕ) < 100 then 0 else invEscY⁻¹ - 1

/-- The production costs at the rule `X` of the cluster witness are nonnegative. -/
lemma costX_nonneg (p : Fin 31) : 0 ≤ costX p := by
  unfold costX
  split_ifs
  · exact le_refl 0
  · exact sub_nonneg.mpr (one_le_inv_iff₀.mpr ⟨invEscX_pos, invEscX_le_one⟩)

/-- The production costs at the rule `Y` of the cluster witness are nonnegative. -/
lemma costY_nonneg (p : Fin 101) : 0 ≤ costY p := by
  unfold costY
  split_ifs
  · exact le_refl 0
  · exact sub_nonneg.mpr (one_le_inv_iff₀.mpr ⟨invEscY_pos, invEscY_le_one⟩)

/-- **The cluster witness**: the skeleton on the two rules `X = true` and `Y = false`. The rule `X`
has 20 productions `[X]`, 10 productions `[Y]` and one escape without references; `Y` has 100
productions `[Y]` and one such escape. Only the escapes carry a cost (`costX`, `costY`). -/
noncomputable def clusterG : Skeleton Bool where
  Production := fun b => if b then Fin 31 else Fin 101
  eFin := fun b => match b with
    | true => inferInstanceAs (Fintype (Fin 31))
    | false => inferInstanceAs (Fintype (Fin 101))
  nonempty := fun R => by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult := fun b => match b with
    | true => fun (p : Fin 31) (S : Bool) =>
        if (p : ℕ) < 20 then (if S then 1 else 0)
        else if (p : ℕ) < 30 then (if S then 0 else 1) else 0
    | false => fun (p : Fin 101) (S : Bool) =>
        if (p : ℕ) < 100 then (if S then 0 else 1) else 0
  cost := fun b => match b with
    | true => costX
    | false => costY
  cost_nonneg := fun b p => by
    cases b with
    | true => exact costX_nonneg p
    | false => exact costY_nonneg p

/-- The exact fixed point `Γ̄ ≡ V₀` of the cluster witness (`isFixedPoint_clusterSolvedCharge`). -/
noncomputable def clusterSolvedCharge : Bool → ℝ := fun _ => V₀

/-- The supersolution `x = (1+ξ^rel)·Γ̄`, `ξ^rel = (2, 1)`, of the cluster witness
(`Phi_clusterx_le`), with `Γ̄ ≡ V₀` its fixed point. -/
noncomputable def clusterx : Bool → ℝ := fun b => if b then 3*V₀ else 2*V₀

/-! ### Block-sum collapses -/

/-- Block-sum collapse at `X`: a function constant on the three blocks
`[0,20)`, `[20,30)`, `{30}` sums to `20a + 10b + c`. -/
lemma sum_fin31 (f : Fin 31 → ℝ) (a b c : ℝ)
    (hf : ∀ p : Fin 31, f p
      = if (p : ℕ) < 20 then a else if (p : ℕ) < 30 then b else c) :
    ∑ p : Fin 31, f p = 20*a + 10*b + c := by
  classical
  rw [Finset.sum_congr rfl fun p _ => hf p, Finset.sum_ite,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter (fun p : Fin 31 => (p : ℕ) < 20)).card
      = 20 := by decide
  have h2 : ((Finset.univ.filter (fun p : Fin 31 => ¬ (p : ℕ) < 20)).filter
      (fun p : Fin 31 => (p : ℕ) < 30)).card = 10 := by decide
  have h3 : ((Finset.univ.filter (fun p : Fin 31 => ¬ (p : ℕ) < 20)).filter
      (fun p : Fin 31 => ¬ (p : ℕ) < 30)).card = 1 := by decide
  rw [h1, h2, h3]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Block-sum collapse at `Y`: a function constant on the two blocks
`[0,100)`, `{100}` sums to `100a + b`. -/
lemma sum_fin101 (f : Fin 101 → ℝ) (a b : ℝ)
    (hf : ∀ p : Fin 101, f p = if (p : ℕ) < 100 then a else b) :
    ∑ p : Fin 101, f p = 100*a + b := by
  classical
  rw [Finset.sum_congr rfl fun p _ => hf p, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter (fun p : Fin 101 => (p : ℕ) < 100)).card
      = 100 := by decide
  have h2 : (Finset.univ.filter (fun p : Fin 101 => ¬ (p : ℕ) < 100)).card
      = 1 := by decide
  rw [h1, h2]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-! ### Production charges -/

/-- The rule `X` of the cluster witness has 31 productions. -/
lemma n_true : clusterG.n true = 31 := rfl

/-- The rule `Y` of the cluster witness has 101 productions. -/
lemma n_false : clusterG.n false = 101 := rfl

/-- The production charges at `X` in the fixed point `Γ̄ ≡ V₀`: `V₀ + 1` on the 30 recursive
productions, `invEscX⁻¹` on the escape. Here the skeleton is the cluster witness at the step charge.
-/
lemma stepProdCharge_true (p : Fin 31) :
    clusterG.stepProdCharge (R := true) clusterSolvedCharge p
      = if (p : ℕ) < 30 then V₀ + 1 else invEscX⁻¹ := by
  change (1 : ℝ) + clusterG.cost true p
      + ∑ S, (clusterG.mult true p S : ℝ) * clusterSolvedCharge S = _
  rcases lt_or_ge (p : ℕ) 20 with h1 | h1
  · have h2 : (p : ℕ) < 30 := by omega
    simp [clusterG, clusterSolvedCharge, costX, h1, h2]
    ring
  · rcases lt_or_ge (p : ℕ) 30 with h2 | h2
    · have h1' : ¬ (p : ℕ) < 20 := by omega
      simp [clusterG, clusterSolvedCharge, costX, h1', h2]
      ring
    · have h1' : ¬ (p : ℕ) < 20 := by omega
      have h2' : ¬ (p : ℕ) < 30 := by omega
      simp [clusterG, clusterSolvedCharge, costX, h1', h2']

/-- The production charges at `Y` in the state `Γ̄`: `V₀ + 1` on the 100 recursive
productions, `invEscY⁻¹` on the escape. -/
lemma stepProdCharge_false (p : Fin 101) :
    clusterG.stepProdCharge (R := false) clusterSolvedCharge p
      = if (p : ℕ) < 100 then V₀ + 1 else invEscY⁻¹ := by
  change (1 : ℝ) + clusterG.cost false p
      + ∑ S, (clusterG.mult false p S : ℝ) * clusterSolvedCharge S = _
  rcases lt_or_ge (p : ℕ) 100 with h1 | h1
  · simp [clusterG, clusterSolvedCharge, costY, h1]
    ring
  · have h1' : ¬ (p : ℕ) < 100 := by omega
    simp [clusterG, clusterSolvedCharge, costY, h1']

/-- The production charges at `X` in the supersolution `x`, one value per production block. Here the
skeleton is the cluster witness at the step charge. -/
lemma wx_true (p : Fin 31) :
    clusterG.stepProdCharge (R := true) clusterx p
      = if (p : ℕ) < 20 then 3*V₀ + 1
        else if (p : ℕ) < 30 then 2*V₀ + 1 else invEscX⁻¹ := by
  change (1 : ℝ) + clusterG.cost true p
      + ∑ S, (clusterG.mult true p S : ℝ) * clusterx S = _
  rcases lt_or_ge (p : ℕ) 20 with h1 | h1
  · have h2 : (p : ℕ) < 30 := by omega
    simp [clusterG, clusterx, costX, h1, h2]
    ring
  · rcases lt_or_ge (p : ℕ) 30 with h2 | h2
    · have h1' : ¬ (p : ℕ) < 20 := by omega
      simp [clusterG, clusterx, costX, h1', h2]
      ring
    · have h1' : ¬ (p : ℕ) < 20 := by omega
      have h2' : ¬ (p : ℕ) < 30 := by omega
      simp [clusterG, clusterx, costX, h1', h2']

/-- The production charges at `Y` in the supersolution `x`, one value per production block. Here the
skeleton is the cluster witness at the step charge. -/
lemma wx_false (p : Fin 101) :
    clusterG.stepProdCharge (R := false) clusterx p
      = if (p : ℕ) < 100 then 2*V₀ + 1 else invEscY⁻¹ := by
  change (1 : ℝ) + clusterG.cost false p
      + ∑ S, (clusterG.mult false p S : ℝ) * clusterx S = _
  rcases lt_or_ge (p : ℕ) 100 with h1 | h1
  · simp [clusterG, clusterx, costY, h1]
    ring
  · have h1' : ¬ (p : ℕ) < 100 := by omega
    simp [clusterG, clusterx, costY, h1']

/-! ### The fixed point and the supersolution -/

/-- The reciprocal production-charge sum at `X` in the fixed point `Γ̄ ≡ V₀` is `31/V₀` — the
identity that makes `Γ̄` an exact fixed point there. Here the skeleton is the cluster witness at the
step charge. -/
lemma sum_inv_stepProdCharge_true :
    ∑ p : clusterG.Production true,
        (clusterG.stepProdCharge clusterSolvedCharge p)⁻¹ = 31 / V₀ := by
  change ∑ p : Fin 31, (clusterG.stepProdCharge (R :=
      true) clusterSolvedCharge p)⁻¹ = 31 / V₀
  have h := sum_fin31 (fun p => (clusterG.stepProdCharge (R :=
      true) clusterSolvedCharge p)⁻¹)
    ((V₀ + 1)⁻¹) ((V₀ + 1)⁻¹) invEscX
    (fun p => by
      rw [stepProdCharge_true p]
      split_ifs <;> first | omega | simp)
  rw [h]
  unfold invEscX V₀
  norm_num

/-- The reciprocal production-charge sum at `Y` in the fixed point `Γ̄ ≡ V₀` is `101/V₀`. Here the
skeleton is the cluster witness at the step charge. -/
lemma sum_inv_stepProdCharge_false :
    ∑ p : clusterG.Production false,
        (clusterG.stepProdCharge clusterSolvedCharge p)⁻¹ = 101 / V₀ := by
  change ∑ p : Fin 101, (clusterG.stepProdCharge (R :=
      false) clusterSolvedCharge p)⁻¹ = 101 / V₀
  have h := sum_fin101 (fun p => (clusterG.stepProdCharge (R :=
      false) clusterSolvedCharge p)⁻¹)
    ((V₀ + 1)⁻¹) invEscY
    (fun p => by
      rw [stepProdCharge_false p]
      split_ifs <;> first | omega | simp)
  rw [h]
  unfold invEscY V₀
  norm_num

/-- **`Γ̄ ≡ V₀` is an exact fixed point** of the cluster witness's charged operator at the step
charge and equal shares. -/
theorem isFixedPoint_clusterSolvedCharge : clusterG.IsFixedPoint clusterSolvedCharge := by
  intro b
  cases b with
  | true =>
    change clusterG.Φ clusterSolvedCharge true = V₀
    rw [Skeleton.Φ, sum_inv_stepProdCharge_true, n_true]
    unfold V₀
    norm_num
  | false =>
    change clusterG.Φ clusterSolvedCharge false = V₀
    rw [Skeleton.Φ, sum_inv_stepProdCharge_false, n_false]
    unfold V₀
    norm_num

/-- The reciprocal production-charge sum at `X` in the supersolution `x`, in closed form. Here the
skeleton is the cluster witness at the step charge. -/
lemma sum_inv_wx_true :
    ∑ p : clusterG.Production true, (clusterG.stepProdCharge clusterx p)⁻¹
      = 20*(3*V₀ + 1)⁻¹ + 10*(2*V₀ + 1)⁻¹ + invEscX := by
  change ∑ p : Fin 31, (clusterG.stepProdCharge (R := true) clusterx p)⁻¹ = _
  have h := sum_fin31 (fun p => (clusterG.stepProdCharge (R := true) clusterx p)⁻¹)
    ((3*V₀ + 1)⁻¹) ((2*V₀ + 1)⁻¹) invEscX
    (fun p => by
      rw [wx_true p]
      split_ifs <;> first | omega | simp)
  rw [h]

/-- The reciprocal production-charge sum at `Y` in the supersolution `x`, in closed form. Here the
skeleton is the cluster witness at the step charge. -/
lemma sum_inv_wx_false :
    ∑ p : clusterG.Production false, (clusterG.stepProdCharge clusterx p)⁻¹
      = 100*(2*V₀ + 1)⁻¹ + invEscY := by
  change ∑ p : Fin 101, (clusterG.stepProdCharge (R := false) clusterx p)⁻¹ = _
  have h := sum_fin101 (fun p => (clusterG.stepProdCharge (R := false) clusterx p)⁻¹)
    ((2*V₀ + 1)⁻¹) invEscY
    (fun p => by
      rw [wx_false p]
      split_ifs <;> first | omega | simp)
  rw [h]

/-- Closed form of `Φ(x)` at the engine rule `X`, with `Φ` the charged operator and `x` the
supersolution. Here the skeleton is the cluster witness at the step charge and equal shares. -/
lemma Phix_true : clusterG.Φ clusterx true
    = 31 / (20*(3*V₀ + 1)⁻¹ + 10*(2*V₀ + 1)⁻¹ + invEscX) := by
  rw [Skeleton.Φ, sum_inv_wx_true, n_true]
  norm_num

/-- Closed form of `Φ(x)` at the laggard rule `Y`, with `Φ` the charged operator and `x` the
supersolution. Here the skeleton is the cluster witness at the step charge and equal shares. -/
lemma Phix_false : clusterG.Φ clusterx false
    = 101 / (100*(2*V₀ + 1)⁻¹ + invEscY) := by
  rw [Skeleton.Φ, sum_inv_wx_false, n_false]
  norm_num

/-- The state `x` is a supersolution of the charged operator `Φ`: `Φ(x) ≤ x` at both rules. Here the
skeleton is the cluster witness at the step charge and equal shares. -/
theorem Phi_clusterx_le :
    ∀ b, clusterG.Φ clusterx b ≤ clusterx b := by
  intro b
  cases b with
  | true =>
    rw [Phix_true]
    change _ ≤ 3*V₀
    unfold invEscX V₀
    norm_num
  | false =>
    rw [Phix_false]
    change _ ≤ 2*V₀
    unfold invEscY V₀
    norm_num

/-- The fixed point `Γ̄ ≡ V₀` of the cluster witness lies below its supersolution `x`, `Γ̄ ≤ x`. -/
theorem clusterSolvedCharge_le_clusterx : ∀ b, clusterSolvedCharge b ≤ clusterx b := by
  intro b
  cases b with
  | true =>
    change V₀ ≤ 3*V₀
    unfold V₀; norm_num
  | false =>
    change V₀ ≤ 2*V₀
    unfold V₀; norm_num

/-- The relative error is inside the cap: `x − Γ̄ ≤ ξ^rel_∞·Γ̄` with `ξ^rel_∞ = 2`, for the
supersolution `x` and the fixed point `Γ̄ ≡ V₀` of the cluster witness. -/
theorem sub_clusterSolvedCharge_le_two_mul : ∀ b,
    clusterx b - clusterSolvedCharge b ≤ 2 * clusterSolvedCharge b := by
  intro b
  cases b with
  | true =>
    change 3*V₀ - V₀ ≤ 2*V₀
    exact le_of_eq (by ring)
  | false =>
    change 2*V₀ - V₀ ≤ 2*V₀
    unfold V₀; norm_num

/-! ### Jacobian entries and `Je` -/

/-- The harmonic assignment at `X` in the fixed point `Γ̄ ≡ V₀`: `V₀` over `31` times the production
charge. Here the skeleton is the cluster witness at the step charge and equal shares. -/
lemma P_true (p : Fin 31) :
    clusterG.P (R := true) clusterSolvedCharge p
      = V₀ / (31 * clusterG.stepProdCharge (R := true) clusterSolvedCharge p) := by
  change clusterSolvedCharge true / ((clusterG.n true : ℝ)
      * clusterG.stepProdCharge (R := true) clusterSolvedCharge p) = _
  rw [n_true]
  norm_num [clusterSolvedCharge]

/-- The harmonic assignment at `Y` in the state `Γ̄`. -/
lemma P_false (p : Fin 101) :
    clusterG.P (R := false) clusterSolvedCharge p
      = V₀ / (101 * clusterG.stepProdCharge (R := false) clusterSolvedCharge p) := by
  change clusterSolvedCharge false / ((clusterG.n false : ℝ)
      * clusterG.stepProdCharge (R := false) clusterSolvedCharge p) = _
  rw [n_false]
  norm_num [clusterSolvedCharge]

/-- The Jacobian entry `J[X, X]` at the fixed point `Γ̄ ≡ V₀`, in closed form. Here the skeleton is
the cluster witness at the step charge and equal shares. -/
lemma jac_tt : clusterG.jacMatrix clusterSolvedCharge true true
    = 31 * (20 * (V₀ / (31 * (V₀ + 1)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (clusterG.n true : ℝ) * ∑ p : Fin 31,
      clusterG.P (R := true) clusterSolvedCharge p ^ 2
        * (clusterG.mult true p true : ℝ) = _
  rw [n_true]
  have h := sum_fin31 (fun p => clusterG.P (R := true) clusterSolvedCharge p ^ 2
      * (clusterG.mult true p true : ℝ))
    ((V₀ / (31 * (V₀ + 1)))^2) 0 0
    (fun p => by
      rw [P_true p, stepProdCharge_true p]
      rcases lt_or_ge (p : ℕ) 20 with h1 | h1
      · have h2 : (p : ℕ) < 30 := by omega
        simp [clusterG, h1, h2]
      · rcases lt_or_ge (p : ℕ) 30 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 20 := by omega
          simp [clusterG, h1', h2]
        · have h1' : ¬ (p : ℕ) < 20 := by omega
          have h2' : ¬ (p : ℕ) < 30 := by omega
          simp [clusterG, h1', h2'])
  rw [h]
  norm_num

/-- The Jacobian entry `J[X, Y]` at the fixed point `Γ̄ ≡ V₀`, in closed form. Here the skeleton is
the cluster witness at the step charge and equal shares. -/
lemma jac_ty : clusterG.jacMatrix clusterSolvedCharge true false
    = 31 * (10 * (V₀ / (31 * (V₀ + 1)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (clusterG.n true : ℝ) * ∑ p : Fin 31,
      clusterG.P (R := true) clusterSolvedCharge p ^ 2
        * (clusterG.mult true p false : ℝ) = _
  rw [n_true]
  have h := sum_fin31 (fun p => clusterG.P (R := true) clusterSolvedCharge p ^ 2
      * (clusterG.mult true p false : ℝ))
    0 ((V₀ / (31 * (V₀ + 1)))^2) 0
    (fun p => by
      rw [P_true p, stepProdCharge_true p]
      rcases lt_or_ge (p : ℕ) 20 with h1 | h1
      · have h2 : (p : ℕ) < 30 := by omega
        simp [clusterG, h1, h2]
      · rcases lt_or_ge (p : ℕ) 30 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 20 := by omega
          simp [clusterG, h1', h2]
        · have h1' : ¬ (p : ℕ) < 20 := by omega
          have h2' : ¬ (p : ℕ) < 30 := by omega
          simp [clusterG, h1', h2'])
  rw [h]
  norm_num

/-- The Jacobian entry `J[Y, Y]` at the fixed point `Γ̄ ≡ V₀`, in closed form. Here the skeleton is
the cluster witness at the step charge and equal shares. -/
lemma jac_ff : clusterG.jacMatrix clusterSolvedCharge false false
    = 101 * (100 * (V₀ / (101 * (V₀ + 1)))^2) := by
  rw [Skeleton.jacMatrix_apply]
  change (clusterG.n false : ℝ) * ∑ p : Fin 101,
      clusterG.P (R := false) clusterSolvedCharge p ^ 2
        * (clusterG.mult false p false : ℝ) = _
  rw [n_false]
  have h := sum_fin101 (fun p => clusterG.P (R := false) clusterSolvedCharge p ^ 2
      * (clusterG.mult false p false : ℝ))
    ((V₀ / (101 * (V₀ + 1)))^2) 0
    (fun p => by
      rw [P_false p, stepProdCharge_false p]
      rcases lt_or_ge (p : ℕ) 100 with h1 | h1
      · simp [clusterG, h1]
      · have h1' : ¬ (p : ℕ) < 100 := by omega
        simp [clusterG, h1'])
  rw [h]
  norm_num

/-- The Jacobian entry `J[Y, X]` at the fixed point `Γ̄ ≡ V₀`, which vanishes: no production of `Y`
references `X`. Here the skeleton is the cluster witness at the step charge and equal shares. -/
lemma jac_ft : clusterG.jacMatrix clusterSolvedCharge false true = 0 := by
  rw [Skeleton.jacMatrix_apply]
  change (clusterG.n false : ℝ) * ∑ p : Fin 101,
      clusterG.P (R := false) clusterSolvedCharge p ^ 2
        * (clusterG.mult false p true : ℝ) = _
  have h := sum_fin101 (fun p => clusterG.P (R := false) clusterSolvedCharge p ^ 2
      * (clusterG.mult false p true : ℝ)) 0 0
    (fun p => by
      rcases lt_or_ge (p : ℕ) 100 with h1 | h1
      · simp [clusterG, h1]
      · have h1' : ¬ (p : ℕ) < 100 := by omega
        simp [clusterG, h1'])
  rw [h]
  norm_num

/-- `J·e` at the cluster witness, with `J` the Jacobian at the fixed point `Γ̄ ≡ V₀` at the step
charge and equal shares, and `e = x − Γ̄` for the supersolution `x`. -/
noncomputable def clusterJe (b : Bool) : ℝ :=
  ∑ S, clusterG.jacMatrix clusterSolvedCharge b S * (clusterx S - clusterSolvedCharge S)

/-- Closed form of `(J·e)(X)`, with `J` the Jacobian at the fixed point `Γ̄ ≡ V₀` and `e = x − Γ̄`
for the supersolution `x`. Here the skeleton is the cluster witness at the step charge and equal
shares. -/
lemma clusterJe_true : clusterJe true
    = 31 * (20 * (V₀ / (31 * (V₀ + 1)))^2) * (2*V₀)
      + 31 * (10 * (V₀ / (31 * (V₀ + 1)))^2) * V₀ := by
  unfold clusterJe
  rw [Fintype.sum_bool, jac_tt, jac_ty]
  have h1 : clusterx true - clusterSolvedCharge true = 2*V₀ := by
    change 3*V₀ - V₀ = 2*V₀; ring
  have h2 : clusterx false - clusterSolvedCharge false = V₀ := by
    change 2*V₀ - V₀ = V₀; ring
  rw [h1, h2]

/-- Closed form of `(J·e)(Y)`, with `J` the Jacobian at the fixed point `Γ̄ ≡ V₀` and `e = x − Γ̄`
for the supersolution `x`. Here the skeleton is the cluster witness at the step charge and equal
shares. -/
lemma clusterJe_false : clusterJe false
    = 101 * (100 * (V₀ / (101 * (V₀ + 1)))^2) * V₀ := by
  unfold clusterJe
  rw [Fintype.sum_bool, jac_ff, jac_ft]
  have h2 : clusterx false - clusterSolvedCharge false = V₀ := by
    change 2*V₀ - V₀ = V₀; ring
  rw [h2]
  ring

/-! ### The coinductive potential and the `A_q`-action -/

/-- The coinductive potential `ψ₂ = max(e − ξ^rel_∞·Γ̄/2, e − Je, 0)`, at `ξ^rel_∞ = 2`, with
`Γ̄ ≡ V₀` the fixed point of the cluster witness, `e = x − Γ̄` for its supersolution `x` and `Je`
the Jacobian product `clusterJe`. -/
noncomputable def clusterPsi (b : Bool) : ℝ :=
  max (clusterx b - clusterSolvedCharge b - 2 * clusterSolvedCharge b / 2)
    (max (clusterx b - clusterSolvedCharge b - clusterJe b) 0)

/-- The coinductive potential at the engine rule `X` of the cluster witness: `ψ₂(X) = V₀`, the
common scale. -/
lemma psi_true : clusterPsi true = V₀ := by
  unfold clusterPsi
  have h1 : clusterx true - clusterSolvedCharge true - 2 * clusterSolvedCharge true / 2
      = V₀ := by
    change 3*V₀ - V₀ - 2*V₀/2 = V₀; ring
  have h2 : clusterx true - clusterSolvedCharge true - clusterJe true
      = 2*V₀ - clusterJe true := by
    change 3*V₀ - V₀ - _ = _; ring
  rw [h1, h2, clusterJe_true]
  rw [max_eq_left]
  rw [max_le_iff]
  constructor
  · unfold V₀
    norm_num
  · unfold V₀
    norm_num

/-- Closed form of the coinductive potential at the laggard rule `Y` of the cluster witness. -/
lemma psi_false : clusterPsi false
    = V₀ - 101 * (100 * (V₀ / (101 * (V₀ + 1)))^2) * V₀ := by
  unfold clusterPsi
  have h1 : clusterx false - clusterSolvedCharge false - 2 * clusterSolvedCharge false / 2
      = 0 := by
    change 2*V₀ - V₀ - 2*V₀/2 = 0; ring
  have h2 : clusterx false - clusterSolvedCharge false - clusterJe false
      = V₀ - 101 * (100 * (V₀ / (101 * (V₀ + 1)))^2) * V₀ := by
    rw [show clusterx false - clusterSolvedCharge false = V₀ from by
      change 2*V₀ - V₀ = V₀; ring, clusterJe_false]
  rw [h1, h2]
  have hJ : (0:ℝ) ≤ V₀ - 101 * (100 * (V₀ / (101 * (V₀ + 1)))^2) * V₀ := by
    unfold V₀; norm_num
  rw [max_eq_left hJ]
  exact max_eq_right hJ

/-- The `A_q`-action at the engine rule `X`, evaluated on an arbitrary vector. -/
lemma aqApply_true (v : Bool → ℝ) :
    clusterG.aqApply clusterx v true
      = 31 * (20 * (clusterG.Φ clusterx true / (31 * (3*V₀ + 1)))^2
            * v true
          + 10 * (clusterG.Φ clusterx true / (31 * (2*V₀ + 1)))^2
            * v false) := by
  change (clusterG.n true : ℝ) * ∑ p : Fin 31,
      (clusterG.hq (R := true) clusterx p)^2
        * ∑ S, (clusterG.mult true p S : ℝ) * v S = _
  rw [n_true]
  have h := sum_fin31 (fun p => (clusterG.hq (R := true) clusterx p)^2
      * ∑ S, (clusterG.mult true p S : ℝ) * v S)
    ((clusterG.Φ clusterx true / (31 * (3*V₀ + 1)))^2 * v true)
    ((clusterG.Φ clusterx true / (31 * (2*V₀ + 1)))^2 * v false)
    0
    (fun p => by
      have hq_val : clusterG.hq (R := true) clusterx p
          = clusterG.Φ clusterx true
              / (31 * clusterG.stepProdCharge (R := true) clusterx p) := by
        change clusterG.Φ clusterx true / ((clusterG.n true : ℝ)
            * clusterG.stepProdCharge (R := true) clusterx p) = _
        rw [n_true]
        norm_num
      rw [hq_val, wx_true p, Fintype.sum_bool]
      rcases lt_or_ge (p : ℕ) 20 with h1 | h1
      · have h2 : (p : ℕ) < 30 := by omega
        simp [clusterG, h1]
      · rcases lt_or_ge (p : ℕ) 30 with h2 | h2
        · have h1' : ¬ (p : ℕ) < 20 := by omega
          simp [clusterG, h1', h2]
        · have h1' : ¬ (p : ℕ) < 20 := by omega
          have h2' : ¬ (p : ℕ) < 30 := by omega
          simp [clusterG, h1', h2'])
  rw [h]
  ring

/-- The `A_q`-action at the laggard rule `Y`, taken at the supersolution `x` and evaluated on an
arbitrary vector. Here the skeleton is the cluster witness at the step charge and equal shares. -/
lemma aqApply_false (v : Bool → ℝ) :
    clusterG.aqApply clusterx v false
      = 101 * (100 * (clusterG.Φ clusterx false / (101 * (2*V₀ + 1)))^2
          * v false) := by
  change (clusterG.n false : ℝ) * ∑ p : Fin 101,
      (clusterG.hq (R := false) clusterx p)^2
        * ∑ S, (clusterG.mult false p S : ℝ) * v S = _
  rw [n_false]
  have h := sum_fin101 (fun p => (clusterG.hq (R := false) clusterx p)^2
      * ∑ S, (clusterG.mult false p S : ℝ) * v S)
    ((clusterG.Φ clusterx false / (101 * (2*V₀ + 1)))^2 * v false)
    0
    (fun p => by
      have hq_val : clusterG.hq (R := false) clusterx p
          = clusterG.Φ clusterx false
              / (101 * clusterG.stepProdCharge (R := false) clusterx p) := by
        change clusterG.Φ clusterx false / ((clusterG.n false : ℝ)
            * clusterG.stepProdCharge (R := false) clusterx p) = _
        rw [n_false]
        norm_num
      rw [hq_val, wx_false p, Fintype.sum_bool]
      rcases lt_or_ge (p : ℕ) 100 with h1 | h1
      · simp [clusterG, h1]
      · have h1' : ¬ (p : ℕ) < 100 := by omega
        simp [clusterG, h1'])
  rw [h]
  ring

/-! ### The refutation -/

/-- **The `K = 1` coinductive certificate fails for `ψ₂`**: at the engine rule `X`,
`ψ₂ > r + A_q ψ₂`, in exact arithmetic. Here `ψ₂` is the potential `clusterPsi`, `r = x − Φ(x)` at
the supersolution `x`, `Φ` is the charged operator and `A_q` its policy action at `x`, on the
cluster witness at the step charge and equal shares. -/
theorem add_aqApply_clusterPsi_lt_clusterPsi :
    (clusterx true - clusterG.Φ clusterx true)
      + clusterG.aqApply clusterx clusterPsi true
      < clusterPsi true := by
  rw [aqApply_true clusterPsi, psi_true, psi_false, Phix_true]
  simp only [clusterx, ite_true]
  unfold invEscX V₀
  norm_num

/-- **The `K = 2` coinductive certificate fails for `ψ₂`**: at the engine rule `X`,
`ψ₂ > r + A_q r + A_q² ψ₂`, in exact arithmetic. Here `ψ₂` is the potential `clusterPsi`,
`r = x − Φ(x)` at the supersolution `x`, `Φ` is the charged operator and `A_q` its policy action at
`x`, on the cluster witness at the step charge and equal shares. -/
theorem add_aqApply_two_clusterPsi_lt_clusterPsi :
    (clusterx true - clusterG.Φ clusterx true)
      + clusterG.aqApply clusterx
          (fun b => clusterx b - clusterG.Φ clusterx b) true
      + clusterG.aqApply clusterx
          (fun b => clusterG.aqApply clusterx clusterPsi b) true
      < clusterPsi true := by
  rw [aqApply_true (fun b => clusterx b - clusterG.Φ clusterx b),
    aqApply_true (fun b => clusterG.aqApply clusterx clusterPsi b),
    aqApply_true clusterPsi, aqApply_false clusterPsi,
    psi_true, psi_false, Phix_true, Phix_false]
  simp only [clusterx, ite_true]
  unfold invEscX invEscY V₀
  norm_num

end ClusterWitness

end PricedGrammars
