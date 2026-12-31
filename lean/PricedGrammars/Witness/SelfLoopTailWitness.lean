/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A start with one short exit and one cyclic component: the size family

The grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` has exactly one derivation of each size `n ≥ 1`: the
size-`1` derivation `s → a`, and for `n = k + 2` the derivation that enters the cyclic component
`{A}`, applies its stay `A → ⟨A⟩` `k` times and leaves by `A → b`. So the likelihood ratio of any
two row assignments is a function of the size alone, and every pricing of the grammar agrees within
every size with every strictly positive base. The family is larger than the size tilts: a pricing
has one free ratio at size `1` and a geometric ratio from size `2` on, two parameters against the
tilt's one, and a computed instance is a pricing that is the size tilt of the base at no value of
the tilt's parameter.

It shows that agreeing within every size with a base (`Skeleton.AgreeWithinSizes`) does not
make a pricing a size tilt of the base (`Skeleton.sizeTiltRows`).

## Main definitions

* `SelfLoopTailWitness.skeleton` — the grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` (`s = 0`, `A = 1`).
* `SelfLoopTailWitness.selfLoopDeriv k` — the derivation from `A` that applies the stay `A → ⟨A⟩`
  `k` times.
* `SelfLoopTailWitness.tailDeriv n` — the derivation from the start of size `n + 1`.

## Main results

* `SelfLoopTailWitness.eq_selfLoopDeriv`, `SelfLoopTailWitness.eq_tailDeriv` — every derivation is
  one of the enumerated ones.
* `SelfLoopTailWitness.exactCount_eq` — one derivation of each size `n ≥ 1`, none at `0`.
* `SelfLoopTailWitness.isSubcriticalLaw_of_isPositiveLaw` — every proper, strictly positive row
  assignment is subcritical.
* `SelfLoopTailWitness.productive_and_isPreconditioned` — the grammar is productive and
  preconditioned at the start.
* `SelfLoopTailWitness.not_isAcyclicBelow_zero` — the start reaches a cyclic component.
* `SelfLoopTailWitness.agreeWithinSizes_of_isPositiveLaw` — every row assignment agrees within every
  size with every strictly positive base.
* `SelfLoopTailWitness.prob_eq_factor_mul` — the two factors of one row assignment against another:
  a free ratio at size `1` and a geometric ratio from size `2` on.
* `SelfLoopTailWitness.exists_isShareVector_chart_split` — at every positive charge a pricing with
  output rows `(1/2, 1/2)`, `(1/4, 3/4)` that agrees within every size with the half rows and is
  not their size tilt at any value of the tilt's parameter.

## Modeling decisions

* **Laws are named, then installed.** A target law is named by rows (the base's, or a law of the
  family) and installed as the share vector the chart reads off it at the given charge; the
  pricing's output rows are those rows.
* **Concrete arithmetic only where it is the claim.** The computed instance uses the base with
  every row `(1/2, 1/2)` and the output rows `(1/2, 1/2)`, `(1/4, 3/4)`.

## Scope

This module is a witness: a hand-built grammar showing that agreeing within every size with a
base (`Skeleton.AgreeWithinSizes`) does not make a pricing a size tilt of the base
(`Skeleton.sizeTiltRows`); nothing here is a result about every admissible grammar.

This is one witness grammar. No statement about a projection of a law onto the size family is
made here.

## Tags

witness, cyclic component, size family, size tilt, pricing
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace SelfLoopTailWitness

open Skeleton DerivationLaw Condensation

/-- **The grammar with a short exit and a cyclic component**: rules `s = 0` and `A = 1`;
`s → a | ⟨A⟩` (productions `0`, `1`), `A → ⟨A⟩ | b` (productions `0`, `1`). -/
abbrev skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (R = 0 ∧ p.val = 1 ∧ S = 1) ∨ (R = 1 ∧ p.val = 0 ∧ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

lemma mult_zero_one_of_ne (U : Fin 2) (hU : U ≠ 1) : skeleton.mult 0 1 U = 0 := by
  fin_cases U
  · decide
  · exact absurd rfl hU

lemma mult_one_zero_of_ne (U : Fin 2) (hU : U ≠ 1) : skeleton.mult 1 0 U = 0 := by
  fin_cases U
  · decide
  · exact absurd rfl hU

/-! ### The derivations -/

/-- **The derivation from `A` that applies its stay `A → ⟨A⟩` `k` times**, then `A → b`. Here the
grammar is `SelfLoopTailWitness.skeleton`. -/
def selfLoopDeriv : ℕ → skeleton.Derivation 1
  | 0 => childlessDeriv (1 : Fin 2) (by decide)
  | k + 1 => singleChildDeriv (0 : Fin 2) mult_one_zero_of_ne (selfLoopDeriv k)

/-- **The derivation from the start of size `n + 1`**: `s → a` at `n = 0`, and `s → ⟨A⟩` with the
stay `A → ⟨A⟩` applied `k` times at `n = k + 1`. Here the grammar is `SelfLoopTailWitness.skeleton`.
-/
def tailDeriv : ℕ → skeleton.Derivation 0
  | 0 => childlessDeriv (0 : Fin 2) (by decide)
  | k + 1 => singleChildDeriv (1 : Fin 2) mult_zero_one_of_ne (selfLoopDeriv k)

/-- **The grammar `SelfLoopTailWitness.skeleton` is productive and preconditioned at the start**:
every rule has a complete derivation, and the start reaches every rule. -/
theorem productive_and_isPreconditioned : skeleton.Productive ∧ skeleton.IsPreconditioned 0 := by
  refine ⟨(absorbing_iff_productive skeleton).1 fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact ⟨tailDeriv 0⟩
    · exact ⟨selfLoopDeriv 0⟩
  · fin_cases R
    · exact (reach_iff_eq_or_reach skeleton).2 (Or.inl rfl)
    · exact (reach_iff_eq_or_reach skeleton).2
        (Or.inr (Relation.TransGen.single ⟨(1 : Fin 2), by decide⟩))

theorem nodeCount_selfLoopDeriv : ∀ k, nodeCount (selfLoopDeriv k) = k + 1
  | 0 => nodeCount_childlessDeriv _ _
  | k + 1 => by
    rw [selfLoopDeriv, nodeCount_singleChildDeriv _ _ (by decide : skeleton.mult 1 0 1 = 1),
      nodeCount_selfLoopDeriv k]
    ring

theorem prob_selfLoopDeriv (Q : skeleton.ProdFun) : ∀ k, (selfLoopDeriv k).prob Q = Q 1 0 ^ k * Q 1
    1
  | 0 => by rw [selfLoopDeriv, prob_childlessDeriv, pow_zero, one_mul]
  | k + 1 => by
    rw [selfLoopDeriv, prob_singleChildDeriv _ _ _ (by decide : skeleton.mult 1 0 1 = 1),
      prob_selfLoopDeriv Q k]
    ring

theorem nodeCount_tailDeriv : ∀ n, nodeCount (tailDeriv n) = n + 1
  | 0 => nodeCount_childlessDeriv _ _
  | k + 1 => by
    rw [tailDeriv, nodeCount_singleChildDeriv _ _ (by decide : skeleton.mult 0 1 1 = 1),
      nodeCount_selfLoopDeriv k]
    ring

theorem prob_tailDeriv_zero (Q : skeleton.ProdFun) : (tailDeriv 0).prob Q = Q 0 0 :=
  prob_childlessDeriv _ _ _

theorem prob_tailDeriv_succ (Q : skeleton.ProdFun) (k : ℕ) :
    (tailDeriv (k + 1)).prob Q = Q 0 1 * (Q 1 0 ^ k * Q 1 1) := by
  rw [tailDeriv, prob_singleChildDeriv _ _ _ (by decide : skeleton.mult 0 1 1 = 1),
      prob_selfLoopDeriv]

/-- **Every derivation from `A` applies the stay `A → ⟨A⟩` some number of times.** Here the grammar
is `SelfLoopTailWitness.skeleton`. -/
theorem eq_selfLoopDeriv (σ : skeleton.Derivation 1) : σ = selfLoopDeriv (nodeCount σ - 1) := by
  induction hn : nodeCount σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases σ with
    | node p ch =>
      obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 1) (0 : Fin 2) mult_one_zero_of_ne
          (by decide : skeleton.mult 1 0 1 = 1) ch] at hn ⊢
        rw [nodeCount_singleChildDeriv _ _ (by decide : skeleton.mult 1 0 1 = 1)] at hn
        have h1 := one_le_nodeCount (ch 1 ⟨0, by decide⟩)
        have hc := ih _ (by omega) (ch 1 ⟨0, by decide⟩) rfl
        rw [show n - 1 = (nodeCount (ch 1 ⟨0, by decide⟩) - 1) + 1 by omega]
        exact congrArg _ hc
      · rw [node_eq_childlessDeriv (G := skeleton) (R := 1) (1 : Fin 2) (by decide) ch] at hn ⊢
        rw [nodeCount_childlessDeriv] at hn
        subst hn
        rfl

/-- **Every derivation from the start is the enumerated one of its size.** Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem eq_tailDeriv (τ : skeleton.Derivation 0) : τ = tailDeriv (nodeCount τ - 1) := by
  cases τ with
  | node p ch =>
    obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    · rw [node_eq_childlessDeriv (G := skeleton) (R := 0) (0 : Fin 2) (by decide) ch,
        nodeCount_childlessDeriv]
      rfl
    · rw [node_eq_singleChildDeriv (G := skeleton) (R := 0) (1 : Fin 2) mult_zero_one_of_ne
        (by decide : skeleton.mult 0 1 1 = 1) ch,
        nodeCount_singleChildDeriv _ _ (by decide : skeleton.mult 0 1 1 = 1)]
      have h1 := one_le_nodeCount (ch 1 ⟨0, by decide⟩)
      rw [show 1 + nodeCount (ch 1 ⟨0, by decide⟩) - 1 =
        (nodeCount (ch 1 ⟨0, by decide⟩) - 1) + 1 by omega, tailDeriv]
      exact congrArg _ (eq_selfLoopDeriv _)

/-- **At most one derivation of each size** from the start. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem nodeCount_injective :
    Function.Injective (nodeCount : skeleton.Derivation 0 → ℕ) := fun τ τ' h => by
  rw [eq_tailDeriv τ, eq_tailDeriv τ', h]

/-- **One derivation of each size `n ≥ 1`, none of size `0`.** Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem exactCount_eq (n : ℕ) :
    DerivationSizeCount.exactCount skeleton 0 n = if 1 ≤ n then 1 else 0 := by
  split_ifs with hn
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [← nodeCount_tailDeriv k]
    exact exactCount_eq_one_of_injective nodeCount_injective _
  · refine exactCount_eq_zero_of_forall_ne fun τ h => hn ?_
    rw [← h]
    exact one_le_nodeCount τ

/-! ### The skeleton -/

/-- **The start reaches a cyclic component**: `A` references itself. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem not_isAcyclicBelow_zero : ¬ Condensation.IsAcyclicBelow skeleton 0 := by
  intro h
  have hmem : (1 : Fin 2) ∈ downClosure skeleton 0 :=
    (mem_downClosure skeleton 0 1).2 (Or.inr (Relation.TransGen.single ⟨(1 : Fin 2), by decide⟩))
  exact (isAcyclicComponent_iff_not_reach_self skeleton 1).1 (h 1 hmem)
    (Relation.TransGen.single ⟨(0 : Fin 2), by decide⟩)

/-- **Every proper, strictly positive row assignment is subcritical**: each rule's references carry
less than the whole row, the rest going to the exit. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem isSubcriticalLaw_of_isPositiveLaw (Q : skeleton.ProdFun) (hQp : skeleton.IsProperLaw Q)
    (hQpos : skeleton.IsPositiveLaw Q) : skeleton.IsSubcriticalLaw Q := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hQp.1 (d := fun _ => 1) (fun _ => one_pos)
    fun R => ?_
  have h0 := hQp.2 0
  have h1 := hQp.2 1
  rw [Fin.sum_univ_two] at h0 h1
  have p00 := hQpos 0 0
  have p11 := hQpos 1 1
  fin_cases R
  · simp [Matrix.mulVec, dotProduct, meanMatrix, Fin.sum_univ_two]
    linarith
  · simp [Matrix.mulVec, dotProduct, meanMatrix, Fin.sum_univ_two]
    linarith

/-! ### The size family -/

/-- **Every row assignment agrees within every size with every strictly positive one** from the
start, the grammar having one derivation of each size. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem agreeWithinSizes_of_isPositiveLaw {P : skeleton.ProdFun}
    (hP : skeleton.IsPositiveLaw P) (Q : skeleton.ProdFun) : skeleton.AgreeWithinSizes P Q 0 :=
  agreeWithinSizes_of_injective nodeCount_injective (fun τ => (RootConditioning.prob_pos hP τ).ne')
      Q

/-- **The two factors of a pricing against a base**: ratio `q/p` at size `1`, and ratio
`(1 − q)(1 − t)/((1 − p)(1 − r))·(t/r)^k` at size `k + 2`, for rows `(p, 1 − p)`, `(r, 1 − r)` of
the base and `(q, 1 − q)`, `(t, 1 − t)` of the other assignment. Here `0 < p < 1`, `0 < r < 1` and
the grammar is `SelfLoopTailWitness.skeleton`. -/
theorem prob_eq_factor_mul {p q r t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (P Q : skeleton.ProdFun)
    (hP0 : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then p else 1 - p)
    (hP1 : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then r else 1 - r)
    (hQ0 : ∀ e : skeleton.Production 0, Q 0 e = if e.val = 0 then q else 1 - q)
    (hQ1 : ∀ e : skeleton.Production 1, Q 1 e = if e.val = 0 then t else 1 - t)
    (τ : skeleton.Derivation 0) :
    (nodeCount τ = 1 → τ.prob Q = q / p * τ.prob P) ∧
      ∀ k : ℕ, nodeCount τ = k + 2 →
        τ.prob Q = (1 - q) * (1 - t) / ((1 - p) * (1 - r)) * (t / r) ^ k * τ.prob P := by
  have e00 : P 0 0 = p := by simp [hP0]
  have e01 : P 0 1 = 1 - p := by simp [hP0]
  have e10 : P 1 0 = r := by simp [hP1]
  have e11 : P 1 1 = 1 - r := by simp [hP1]
  have f00 : Q 0 0 = q := by simp [hQ0]
  have f01 : Q 0 1 = 1 - q := by simp [hQ0]
  have f10 : Q 1 0 = t := by simp [hQ1]
  have f11 : Q 1 1 = 1 - t := by simp [hQ1]
  refine ⟨fun h => ?_, fun k h => ?_⟩
  · rw [eq_tailDeriv τ, h, Nat.sub_self, prob_tailDeriv_zero, prob_tailDeriv_zero, e00, f00]
    field_simp
  · rw [eq_tailDeriv τ, h, show k + 2 - 1 = k + 1 by omega, prob_tailDeriv_succ,
      prob_tailDeriv_succ, e01, e10, e11, f01, f10, f11]
    have h1p : (1 - p) ≠ 0 := by linarith
    have h1r : (1 - r) ≠ 0 := by linarith
    rw [div_pow]
    field_simp

/-! ### The computed instance -/

/-- The rows `(1/2, 1/2)` at the start and `(1/4, 3/4)` at `A`. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
noncomputable def splitRows : skeleton.ProdFun := fun R e =>
  if R = 0 then 1 / 2 else if e.val = 0 then 1 / 4 else 3 / 4

theorem isProperLaw_splitRows : skeleton.IsProperLaw splitRows := by
  refine ⟨fun R e => ?_, fun R => ?_⟩
  · simp only [splitRows]
    split_ifs <;> norm_num
  · fin_cases R
    · change ∑ e : Fin 2, splitRows 0 e = 1
      norm_num [splitRows, Fin.sum_univ_two]
    · change ∑ e : Fin 2, splitRows 1 e = 1
      norm_num [splitRows, Fin.sum_univ_two]

theorem isPositiveLaw_splitRows : skeleton.IsPositiveLaw splitRows := by
  intro R e
  simp only [splitRows]
  split_ifs <;> norm_num

/-- **The split rows are the size tilt of the half rows at no parameter `x`.** Their likelihoods at
sizes `1`, `2`, `3` are `1/2`, `3/8`, `3/32`. The tilt's are `x/(2a)`, `x²/(4a)`, `x³/(8a)`, with
`a` the transform at the start (a zero transform at either rule makes one of them `0`): the first
forces `a = x`, the second then `x = 3/2`, and the third `x² = 3/4`. Here the grammar is
`SelfLoopTailWitness.skeleton`. -/
theorem exists_prob_ne_sizeTiltRows (x : ℝ) :
    ∃ τ : skeleton.Derivation 0,
      τ.prob splitRows ≠ τ.prob (skeleton.sizeTiltRows (fun _ _ => 1 / 2) x) := by
  by_contra hcon
  push Not at hcon
  set a := (BranchingGap.sizeTransform skeleton (fun _ _ => 1 / 2) x 0).toReal with ha
  set b := (BranchingGap.sizeTransform skeleton (fun _ _ => 1 / 2) x 1).toReal with hb
  have t00 : skeleton.sizeTiltRows (fun _ _ => 1 / 2) x 0 0 = 1 / 2 * x / a := by
    rw [sizeTiltRows_apply, Fin.prod_univ_two]
    simp [ha]
  have t01 : skeleton.sizeTiltRows (fun _ _ => 1 / 2) x 0 1 = 1 / 2 * x * b / a := by
    rw [sizeTiltRows_apply, Fin.prod_univ_two]
    simp [ha, hb]
  have t10 : skeleton.sizeTiltRows (fun _ _ => 1 / 2) x 1 0 = 1 / 2 * x * b / b := by
    rw [sizeTiltRows_apply, Fin.prod_univ_two]
    simp [hb]
  have t11 : skeleton.sizeTiltRows (fun _ _ => 1 / 2) x 1 1 = 1 / 2 * x / b := by
    rw [sizeTiltRows_apply, Fin.prod_univ_two]
    simp [hb]
  have e0 := hcon (tailDeriv 0)
  have e1 := hcon (tailDeriv 1)
  have e2 := hcon (tailDeriv 2)
  rw [prob_tailDeriv_zero, prob_tailDeriv_zero, t00] at e0
  rw [prob_tailDeriv_succ, prob_tailDeriv_succ, t01, t10, t11] at e1 e2
  simp only [splitRows] at e0 e1 e2
  norm_num at e0 e1 e2
  have ha0 : a ≠ 0 := by
    rintro h0
    rw [h0] at e0
    norm_num at e0
  have hb0 : b ≠ 0 := by
    rintro h0
    rw [h0] at e1
    norm_num at e1
  field_simp at e0 e1 e2
  rw [e0] at e1 e2
  have hx : x ≠ 0 := e0 ▸ ha0
  have h3 : x * (8 * x - 12) = 0 := by linear_combination -e1
  rcases mul_eq_zero.1 h3 with h | h
  · exact hx h
  · have hx' : x = 3 / 2 := by linarith
    rw [hx'] at e2
    norm_num at e2


/-! ### The computed instance -/

/-- **A pricing in the size family that is no size tilt**: at every positive charge some share
vector prices the output rows `(1/2, 1/2)` at the start and `(1/4, 3/4)` at `A`; that
pricing agrees within every size with the half rows and differs from their size tilt at every
real parameter `x` on some derivation.

Here the grammar is `SelfLoopTailWitness.skeleton`. -/
theorem exists_isShareVector_chart_split (γ : skeleton.ProdFun)
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ m : skeleton.ProdFun, skeleton.IsShareVector m ∧
      (∀ (R : Fin 2) (e : skeleton.Production R), skeleton.chart γ m R e =
        if R = 0 then 1 / 2 else if e.val = 0 then 1 / 4 else 3 / 4) ∧
      skeleton.AgreeWithinSizes (fun _ _ => 1 / 2) (skeleton.chart γ m) 0 ∧
      ∀ x : ℝ, ∃ τ : skeleton.Derivation 0,
        τ.prob (skeleton.chart γ m) ≠
          τ.prob (skeleton.sizeTiltRows (fun _ _ => 1 / 2) x) := by
  have hsub := isSubcriticalLaw_of_isPositiveLaw splitRows isProperLaw_splitRows
    isPositiveLaw_splitRows
  have hchart : skeleton.chart γ (skeleton.chartInv γ splitRows) = splitRows :=
    ChargedChartBijection.chart_chartInv hγ isProperLaw_splitRows
      isPositiveLaw_splitRows hsub
  have hhalf : skeleton.IsPositiveLaw (fun _ _ => 1 / 2) := fun _ _ => by norm_num
  refine ⟨skeleton.chartInv γ splitRows,
    ChargedChartBijection.isShareVector_chartInv hγ isProperLaw_splitRows
      isPositiveLaw_splitRows hsub, fun R e => by rw [hchart]; rfl,
    agreeWithinSizes_of_isPositiveLaw hhalf _, fun x => ?_⟩
  rw [hchart]
  exact exists_prob_ne_sizeTiltRows x

end SelfLoopTailWitness

end PricedGrammars
