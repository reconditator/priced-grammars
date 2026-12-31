/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Sweep.Ramp.RatioReturnRate
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.DerivationComponentForest

/-!
# Two cyclic components of different parities carry independent return rates

The grammar `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A'⟩ | a`, `A' → ⟨A⟩`, `B → ⟨B'⟩ | ⟨D⟩`, `B' → ⟨B⟩`, `D → d` has
two cyclic components, `{A, A'}` and `{B, B'}`, each a cycle of two rules. A derivation from the
start through `A` goes round the first cycle `k` times and has size `2k + 2`; one through `B` goes
round the second cycle `k` times and has size `2k + 3`. So the sizes through `A` are even, those
through `B` odd, there is exactly one derivation of each size `n ≥ 2`, and every pricing of the
grammar agrees within every size with every strictly positive base.

The return rates of the two cyclic components are independent: against a proper, strictly positive
base with rows `r_A`, `r_B` on the stay productions of `A` and `B`, a pricing whose output has `t`,
`v` there has the return rate `√(t/r_A)` at `A` and `√(v/r_B)` at `B` (each cyclic component has
context size `2`, and the one-reference rules `A'`, `B'` have the row `1`), for every `t` and `v`.

It guards the reachability hypothesis of `Skeleton.IsRatioReturnRate.eq_of_reach`: the two
cyclic components do not reach each other, and their return rates are free of each other.

## Main definitions

* `ParityComponentWitness.skeleton` — the grammar (`s = 0`, `A = 1`, `A' = 2`, `B = 3`, `B' = 4`,
  `D = 5`).
* `ParityComponentWitness.aDeriv k`, `ParityComponentWitness.bDeriv k` — the derivations from `A`
  and `B` that go round their cycle `k` times.
* `ParityComponentWitness.evenDeriv k`, `ParityComponentWitness.oddDeriv k` — the derivations from
  the start through `A` and through `B`.

## Main results

* `ParityComponentWitness.eq_aDeriv`, `ParityComponentWitness.eq_bDeriv`,
  `ParityComponentWitness.eq_start` — every derivation is one of the enumerated ones.
* `ParityComponentWitness.occupiedSizes_one_subset`,
  `ParityComponentWitness.occupiedSizes_three_subset` — the sizes through `A` are even, through `B`
  odd.
* `ParityComponentWitness.exactCount_eq` — one derivation of each size `n ≥ 2`.
* `ParityComponentWitness.agreeWithinSizes_chart` — every pricing agrees within every size with
  every strictly positive base.
* `ParityComponentWitness.isRatioReturnRate_one`, `ParityComponentWitness.isRatioReturnRate_three`,
  `ParityComponentWitness.isRatioReturnRate_components` — the two return rates against a proper,
  strictly positive base: each at proper rows, and both at once at a pricing of a positive charge
  and a share vector.
* `ParityComponentWitness.exists_isShareVector_chart_stays` — every pair of stay entries in `(0, 1)`
  is a pricing output.

## Modeling decisions

* **Rows are read at pricings.** The stay rows named in
  `ParityComponentWitness.isRatioReturnRate_components` are the rows of the base and the output rows
  of a pricing at a positive charge and a share vector; nothing edits a row.

## Scope

This module is a witness: a hand-built grammar showing that the equality of return rates
`Skeleton.IsRatioReturnRate.eq_of_reach` fails without its reachability hypothesis: two
cyclic components that do not reach each other carry free return rates; nothing here is a result
about every admissible grammar.

This is one witness grammar; the rates are computed, not bounded.

## Tags

witness, cyclic component, parity, return rate, size family, pricing
-/

@[expose] public section

namespace PricedGrammars

namespace ParityComponentWitness

open Skeleton DerivationLaw Condensation

/-- **The grammar with two cyclic components**: rules `s = 0`, `A = 1`, `A' = 2`, `B = 3`, `B' = 4`,
`D = 5`; `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A'⟩ | a`, `A' → ⟨A⟩`, `B → ⟨B'⟩ | ⟨D⟩`, `B' → ⟨B⟩`, `D → d`
(productions numbered in the order written). -/
abbrev skeleton : Skeleton (Fin 6) where
  Production R := Fin (![2, 2, 1, 2, 1, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 3) ∨
      (R = 1 ∧ p.val = 0 ∧ S = 2) ∨ (R = 2 ∧ S = 1) ∨ (R = 3 ∧ p.val = 0 ∧ S = 4) ∨
      (R = 3 ∧ p.val = 1 ∧ S = 5) ∨ (R = 4 ∧ S = 3) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production `s → ⟨A⟩` of the grammar with two cyclic components. -/
def e00 : skeleton.Production 0 := ⟨0, by decide⟩
/-- The production `s → ⟨B⟩` of the grammar with two cyclic components. -/
def e01 : skeleton.Production 0 := ⟨1, by decide⟩
/-- The production `A → ⟨A'⟩` of the grammar with two cyclic components. -/
def e10 : skeleton.Production 1 := ⟨0, by decide⟩
/-- The production `A → a` of the grammar with two cyclic components. -/
def e11 : skeleton.Production 1 := ⟨1, by decide⟩
/-- The production `A' → ⟨A⟩` of the grammar with two cyclic components. -/
def e20 : skeleton.Production 2 := ⟨0, by decide⟩
/-- The production `B → ⟨B'⟩` of the grammar with two cyclic components. -/
def e30 : skeleton.Production 3 := ⟨0, by decide⟩
/-- The production `B → ⟨D⟩` of the grammar with two cyclic components. -/
def e31 : skeleton.Production 3 := ⟨1, by decide⟩
/-- The production `B' → ⟨B⟩` of the grammar with two cyclic components. -/
def e40 : skeleton.Production 4 := ⟨0, by decide⟩
/-- The production `D → d` of the grammar with two cyclic components. -/
def e50 : skeleton.Production 5 := ⟨0, by decide⟩

lemma m00 : ∀ U : Fin 6, U ≠ 1 → skeleton.mult 0 e00 U = 0 := by decide
lemma m01 : ∀ U : Fin 6, U ≠ 3 → skeleton.mult 0 e01 U = 0 := by decide
lemma m10 : ∀ U : Fin 6, U ≠ 2 → skeleton.mult 1 e10 U = 0 := by decide
lemma m20 : ∀ U : Fin 6, U ≠ 1 → skeleton.mult 2 e20 U = 0 := by decide
lemma m30 : ∀ U : Fin 6, U ≠ 4 → skeleton.mult 3 e30 U = 0 := by decide
lemma m31 : ∀ U : Fin 6, U ≠ 5 → skeleton.mult 3 e31 U = 0 := by decide
lemma m40 : ∀ U : Fin 6, U ≠ 3 → skeleton.mult 4 e40 U = 0 := by decide

lemma production0 (p : skeleton.Production 0) : p = e00 ∨ p = e01 := by
  obtain ⟨v, hv⟩ := p
  have : v < 2 := by simpa using hv
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma production1 (p : skeleton.Production 1) : p = e10 ∨ p = e11 := by
  obtain ⟨v, hv⟩ := p
  have : v < 2 := by simpa using hv
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma production2 (p : skeleton.Production 2) : p = e20 := by
  obtain ⟨v, hv⟩ := p
  have : v < 1 := by simpa using hv
  interval_cases v
  rfl

lemma production3 (p : skeleton.Production 3) : p = e30 ∨ p = e31 := by
  obtain ⟨v, hv⟩ := p
  have : v < 2 := by simpa using hv
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma production4 (p : skeleton.Production 4) : p = e40 := by
  obtain ⟨v, hv⟩ := p
  have : v < 1 := by simpa using hv
  interval_cases v
  rfl

lemma production5 (p : skeleton.Production 5) : p = e50 := by
  obtain ⟨v, hv⟩ := p
  have : v < 1 := by simpa using hv
  interval_cases v
  rfl

/-! ### The derivations -/

/-- **The derivation from `A` that goes round its cycle `k` times** and leaves by `a`, in the
grammar with two cyclic components. -/
def aDeriv : ℕ → skeleton.Derivation 1
  | 0 => childlessDeriv e11 (by decide)
  | k + 1 => singleChildDeriv e10 m10 (singleChildDeriv e20 m20 (aDeriv k))

/-- The derivation `D → d` of the grammar with two cyclic components. -/
def dDeriv : skeleton.Derivation 5 := childlessDeriv e50 (by decide)

/-- **The derivation from `B` that goes round its cycle `k` times** and leaves through `D`, in the
grammar with two cyclic components. -/
def bDeriv : ℕ → skeleton.Derivation 3
  | 0 => singleChildDeriv e31 m31 dDeriv
  | k + 1 => singleChildDeriv e30 m30 (singleChildDeriv e40 m40 (bDeriv k))

/-- **The derivation from the start through `A`**, going round the cycle `k` times, in the grammar
with two cyclic components. -/
def evenDeriv (k : ℕ) : skeleton.Derivation 0 := singleChildDeriv e00 m00 (aDeriv k)

/-- **The derivation from the start through `B`**, going round the cycle `k` times, in the grammar
with two cyclic components. -/
def oddDeriv (k : ℕ) : skeleton.Derivation 0 := singleChildDeriv e01 m01 (bDeriv k)

theorem nodeCount_aDeriv : ∀ k, nodeCount (aDeriv k) = 2 * k + 1
  | 0 => nodeCount_childlessDeriv _ _
  | k + 1 => by
    rw [aDeriv, nodeCount_singleChildDeriv e10 m10 (by decide),
      nodeCount_singleChildDeriv e20 m20 (by decide),
      nodeCount_aDeriv k]
    ring

theorem nodeCount_bDeriv : ∀ k, nodeCount (bDeriv k) = 2 * k + 2
  | 0 => by
    rw [bDeriv, nodeCount_singleChildDeriv e31 m31 (by decide), dDeriv, nodeCount_childlessDeriv]
  | k + 1 => by
    rw [bDeriv, nodeCount_singleChildDeriv e30 m30 (by decide),
      nodeCount_singleChildDeriv e40 m40 (by decide),
      nodeCount_bDeriv k]
    ring

theorem nodeCount_evenDeriv (k : ℕ) : nodeCount (evenDeriv k) = 2 * k + 2 := by
  rw [evenDeriv, nodeCount_singleChildDeriv e00 m00 (by decide), nodeCount_aDeriv]
  ring

theorem nodeCount_oddDeriv (k : ℕ) : nodeCount (oddDeriv k) = 2 * k + 3 := by
  rw [oddDeriv, nodeCount_singleChildDeriv e01 m01 (by decide), nodeCount_bDeriv]
  ring

theorem prob_aDeriv (Q : skeleton.ProdFun) :
    ∀ k, (aDeriv k).prob Q = (Q 1 e10 * Q 2 e20) ^ k * Q 1 e11
  | 0 => by rw [aDeriv, prob_childlessDeriv, pow_zero, one_mul]
  | k + 1 => by
    rw [aDeriv, prob_singleChildDeriv _ e10 m10 (by decide),
      prob_singleChildDeriv _ e20 m20 (by decide), prob_aDeriv Q k]
    ring

theorem prob_bDeriv (Q : skeleton.ProdFun) :
    ∀ k, (bDeriv k).prob Q = (Q 3 e30 * Q 4 e40) ^ k * (Q 3 e31 * Q 5 e50)
  | 0 => by
    rw [bDeriv, prob_singleChildDeriv _ e31 m31 (by decide), dDeriv, prob_childlessDeriv, pow_zero,
      one_mul]
  | k + 1 => by
    rw [bDeriv, prob_singleChildDeriv _ e30 m30 (by decide),
      prob_singleChildDeriv _ e40 m40 (by decide), prob_bDeriv Q k]
    ring

/-- In the grammar with two cyclic components every derivation from `A'` hands over to `A`. -/
lemma eq_prime_a (σ : skeleton.Derivation 2) :
    ∃ σ₁ : skeleton.Derivation 1, σ = singleChildDeriv e20 m20 σ₁ := by
  cases σ with
  | node p ch =>
    obtain rfl := production2 p
    exact ⟨_, node_eq_singleChildDeriv (G := skeleton) (R := 2) e20 m20 (by decide) ch⟩

/-- In the grammar with two cyclic components every derivation from `B'` hands over to `B`. -/
lemma eq_prime_b (σ : skeleton.Derivation 4) :
    ∃ σ₃ : skeleton.Derivation 3, σ = singleChildDeriv e40 m40 σ₃ := by
  cases σ with
  | node p ch =>
    obtain rfl := production4 p
    exact ⟨_, node_eq_singleChildDeriv (G := skeleton) (R := 4) e40 m40 (by decide) ch⟩

/-- In the grammar with two cyclic components the only derivation from `D` is `D → d`. -/
lemma eq_dDeriv (σ : skeleton.Derivation 5) : σ = dDeriv := by
  cases σ with
  | node p ch =>
    obtain rfl := production5 p
    exact node_eq_childlessDeriv (G := skeleton) (R := 5) e50 (by decide) ch

/-- **Every derivation from `A` goes round its cycle some number of times** in the grammar with two
cyclic components. -/
theorem eq_aDeriv (σ : skeleton.Derivation 1) : ∃ k, σ = aDeriv k := by
  induction hn : nodeCount σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases σ with
    | node p ch =>
      rcases production1 p with rfl | rfl
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 1) e10 m10 (by decide) ch] at hn ⊢
        obtain ⟨σ₁, hσ₁⟩ := eq_prime_a (ch 2 ⟨0, by decide⟩)
        rw [hσ₁] at hn ⊢
        rw [nodeCount_singleChildDeriv e10 m10 (by decide),
          nodeCount_singleChildDeriv e20 m20 (by decide)] at hn
        obtain ⟨k, rfl⟩ := ih _ (by omega) σ₁ rfl
        exact ⟨k + 1, rfl⟩
      · exact ⟨0, node_eq_childlessDeriv (G := skeleton) (R := 1) e11 (by decide) ch⟩

/-- **Every derivation from `B` goes round its cycle some number of times** in the grammar with two
cyclic components. -/
theorem eq_bDeriv (σ : skeleton.Derivation 3) : ∃ k, σ = bDeriv k := by
  induction hn : nodeCount σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases σ with
    | node p ch =>
      rcases production3 p with rfl | rfl
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 3) e30 m30 (by decide) ch] at hn ⊢
        obtain ⟨σ₃, hσ₃⟩ := eq_prime_b (ch 4 ⟨0, by decide⟩)
        rw [hσ₃] at hn ⊢
        rw [nodeCount_singleChildDeriv e30 m30 (by decide),
          nodeCount_singleChildDeriv e40 m40 (by decide)] at hn
        obtain ⟨k, rfl⟩ := ih _ (by omega) σ₃ rfl
        exact ⟨k + 1, rfl⟩
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 3) e31 m31 (by decide) ch,
          eq_dDeriv (ch 5 ⟨0, by decide⟩)]
        exact ⟨0, rfl⟩

/-- **Every derivation from the start goes through `A` or through `B`** in the grammar with two
cyclic components. -/
theorem eq_start (τ : skeleton.Derivation 0) :
    (∃ k, τ = evenDeriv k) ∨ ∃ k, τ = oddDeriv k := by
  cases τ with
  | node p ch =>
    rcases production0 p with rfl | rfl
    · rw [node_eq_singleChildDeriv (G := skeleton) (R := 0) e00 m00 (by decide) ch]
      obtain ⟨k, hk⟩ := eq_aDeriv (ch 1 ⟨0, by decide⟩)
      exact Or.inl ⟨k, by rw [hk]; rfl⟩
    · rw [node_eq_singleChildDeriv (G := skeleton) (R := 0) e01 m01 (by decide) ch]
      obtain ⟨k, hk⟩ := eq_bDeriv (ch 3 ⟨0, by decide⟩)
      exact Or.inr ⟨k, by rw [hk]; rfl⟩

/-! ### Sizes -/

/-- **At most one derivation of each size** from the start of the grammar with two cyclic
components. -/
theorem nodeCount_injective :
    Function.Injective (nodeCount : skeleton.Derivation 0 → ℕ) := by
  intro τ τ' h
  rcases eq_start τ with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases eq_start τ' with ⟨k', rfl⟩ | ⟨k', rfl⟩ <;>
    simp only [nodeCount_evenDeriv, nodeCount_oddDeriv] at h
  · rw [show k = k' by omega]
  · omega
  · omega
  · rw [show k = k' by omega]

/-- **One derivation of each size `n ≥ 2`, none below,** from the start of the grammar with two
cyclic components. -/
theorem exactCount_eq (n : ℕ) :
    DerivationSizeCount.exactCount skeleton 0 n = if 2 ≤ n then 1 else 0 := by
  split_ifs with hn
  · rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [show n = nodeCount (evenDeriv (j - 1)) by rw [nodeCount_evenDeriv]; omega]
      exact exactCount_eq_one_of_injective nodeCount_injective _
    · rw [show n = nodeCount (oddDeriv (j - 1)) by rw [nodeCount_oddDeriv]; omega]
      exact exactCount_eq_one_of_injective nodeCount_injective _
  · refine exactCount_eq_zero_of_forall_ne fun τ h => hn ?_
    rw [← h]
    rcases eq_start τ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [nodeCount_evenDeriv]
      omega
    · rw [nodeCount_oddDeriv]
      omega

/-- In the grammar with two cyclic components what `A` reaches is `A` or `A'`. -/
lemma reach_one {R : Fin 6} (h : Condensation.ReachByStep skeleton 1 R) : R = 1 ∨ R = 2 := by
  have step : ∀ a b : Fin 6, (a = 1 ∨ a = 2) →
      (∃ p : skeleton.Production a, skeleton.mult a p b ≠ 0) → b = 1 ∨ b = 2 := by decide
  induction h with
  | single hab => exact step 1 _ (Or.inl rfl) hab
  | tail _ hbc ih => exact step _ _ ih hbc

/-- In the grammar with two cyclic components what `B` reaches is `B`, `B'` or `D`. -/
lemma reach_three {R : Fin 6} (h : Condensation.ReachByStep skeleton 3 R) :
    R = 3 ∨ R = 4 ∨ R = 5 := by
  have step : ∀ a b : Fin 6, (a = 3 ∨ a = 4 ∨ a = 5) →
      (∃ p : skeleton.Production a, skeleton.mult a p b ≠ 0) → b = 3 ∨ b = 4 ∨ b = 5 := by decide
  induction h with
  | single hab => exact step 3 _ (Or.inl rfl) hab
  | tail _ hbc ih => exact step _ _ ih hbc

/-- In the grammar with two cyclic components a node of a derivation from the start through `B` is
not at `A`. -/
lemma rule_ne_one_of_e01 (ch : ∀ S, Fin (skeleton.mult 0 e01 S) → skeleton.Derivation S)
    (x : DerivationNodes.Node (Derivation.node e01 ch)) : x.rule ≠ 1 := by
  cases x with
  | root =>
    change (0 : Fin 6) ≠ 1
    decide
  | child S i x' =>
    have hS : S = 3 := by
      by_contra hS
      exact Fin.elim0 (Fin.cast (m01 S hS) i)
    subst hS
    change x'.rule ≠ 1
    rcases DerivationNodes.Node.rule_eq_or_reach skeleton x' with h | h
    · rw [h]
      decide
    · rcases reach_three h with h' | h' | h' <;> rw [h'] <;> decide

/-- A node of a derivation from the start through `A` is not at `B`. -/
lemma rule_ne_three_of_e00 (ch : ∀ S, Fin (skeleton.mult 0 e00 S) → skeleton.Derivation S)
    (x : DerivationNodes.Node (Derivation.node e00 ch)) : x.rule ≠ 3 := by
  cases x with
  | root =>
    change (0 : Fin 6) ≠ 3
    decide
  | child S i x' =>
    have hS : S = 1 := by
      by_contra hS
      exact Fin.elim0 (Fin.cast (m00 S hS) i)
    subst hS
    change x'.rule ≠ 3
    rcases DerivationNodes.Node.rule_eq_or_reach skeleton x' with h | h
    · rw [h]
      decide
    · rcases reach_one h with h' | h' <;> rw [h'] <;> decide

/-- **The sizes through `A` are even** in the grammar with two cyclic components. -/
theorem occupiedSizes_one_subset : skeleton.occupiedSizes 0 1 ⊆ {n | Even n} := by
  rintro n ⟨τ, rfl, x, hx⟩
  rcases eq_start τ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · change Even (nodeCount (evenDeriv k))
    rw [nodeCount_evenDeriv]
    exact ⟨k + 1, by ring⟩
  · exact absurd hx (rule_ne_one_of_e01 _ x)

/-- **The sizes through `B` are odd** in the grammar with two cyclic components. -/
theorem occupiedSizes_three_subset : skeleton.occupiedSizes 0 3 ⊆ {n | Odd n} := by
  rintro n ⟨τ, rfl, x, hx⟩
  rcases eq_start τ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd hx (rule_ne_three_of_e00 _ x)
  · change Odd (nodeCount (oddDeriv k))
    rw [nodeCount_oddDeriv]
    exact ⟨k + 1, by ring⟩

/-! ### Return rates -/

/-- A proper row assignment of the grammar with two cyclic components gives the one-reference rules
`A'` and `B'` the row `1`. -/
lemma row_prime {Q : skeleton.ProdFun} (hQ : skeleton.IsProperLaw Q) :
    Q 2 e20 = 1 ∧ Q 4 e40 = 1 := by
  have h2 := hQ.2 2
  have h4 := hQ.2 4
  rw [Fintype.sum_eq_single e20 fun e he => absurd (production2 e) he] at h2
  rw [Fintype.sum_eq_single e40 fun e he => absurd (production4 e) he] at h4
  exact ⟨h2, h4⟩

/-- **The return rate at `A` is `√(t/r_A)`** in the grammar with two cyclic components, for proper
rows, the base's strictly positive, with stay entries `r_A` (the base) and `t > 0` (the other
assignment) at `A → ⟨A'⟩`. -/
theorem isRatioReturnRate_one {P Q : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hQp : skeleton.IsProperLaw Q) {rA t : ℝ}
    (ht : 0 < t) (hP : P 1 e10 = rA) (hQ : Q 1 e10 = t) :
    IsRatioReturnRate skeleton P Q 1 (Real.sqrt (t / rA)) := by
  have hrA : 0 < rA := hP ▸ hPpos 1 e10
  intro m _ σ σ' hsize
  obtain ⟨k, rfl⟩ := eq_aDeriv σ
  obtain ⟨k', rfl⟩ := eq_aDeriv σ'
  rw [nodeCount_aDeriv, nodeCount_aDeriv] at hsize
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + j := ⟨k' - k, by omega⟩
  have hm : m = 2 * j := by omega
  subst hm
  rw [prob_aDeriv, prob_aDeriv, prob_aDeriv, prob_aDeriv, (row_prime hPp).1, (row_prime hQp).1, hP,
    hQ, pow_mul, Real.sq_sqrt (div_nonneg ht.le hrA.le), div_pow]
  have h11 := hPpos 1 e11
  field_simp
  ring

/-- **The return rate at `B` is `√(v/r_B)`** in the grammar with two cyclic components, for proper
rows, the base's strictly positive, with stay entries `r_B` (the base) and `v > 0` (the other
assignment) at `B → ⟨B'⟩`. -/
theorem isRatioReturnRate_three {P Q : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hQp : skeleton.IsProperLaw Q) {rB v : ℝ}
    (hv : 0 < v) (hP : P 3 e30 = rB) (hQ : Q 3 e30 = v) :
    IsRatioReturnRate skeleton P Q 3 (Real.sqrt (v / rB)) := by
  have hrB : 0 < rB := hP ▸ hPpos 3 e30
  intro m _ σ σ' hsize
  obtain ⟨k, rfl⟩ := eq_bDeriv σ
  obtain ⟨k', rfl⟩ := eq_bDeriv σ'
  rw [nodeCount_bDeriv, nodeCount_bDeriv] at hsize
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + j := ⟨k' - k, by omega⟩
  have hm : m = 2 * j := by omega
  subst hm
  rw [prob_bDeriv, prob_bDeriv, prob_bDeriv, prob_bDeriv, (row_prime hPp).2, (row_prime hQp).2, hP,
    hQ, pow_mul, Real.sq_sqrt (div_nonneg hv.le hrB.le), div_pow]
  have h31 := hPpos 3 e31
  have h50 := hPpos 5 e50
  field_simp
  ring

/-! ### Productivity, size agreement and the return rates -/

/-- Every rule of the grammar with two cyclic components has a complete derivation. -/
theorem productive : skeleton.Productive := by
  refine (absorbing_iff_productive skeleton).1 fun R => ?_
  fin_cases R
  · exact ⟨evenDeriv 0⟩
  · exact ⟨aDeriv 0⟩
  · exact ⟨singleChildDeriv e20 m20 (aDeriv 0)⟩
  · exact ⟨bDeriv 0⟩
  · exact ⟨singleChildDeriv e40 m40 (bDeriv 0)⟩
  · exact ⟨dDeriv⟩

/-- **Every pricing of the grammar with two cyclic components agrees within every size with every
strictly positive base**: there is one derivation of each size, so the size classes are singletons.
-/
theorem agreeWithinSizes_chart (P : skeleton.ProdFun) (hPpos : skeleton.IsPositiveLaw P)
    (γ m : skeleton.ProdFun) : skeleton.AgreeWithinSizes P (skeleton.chart γ m) 0 :=
  agreeWithinSizes_of_injective nodeCount_injective
    (fun τ => (RootConditioning.prob_pos hPpos τ).ne') _

/-- **The two return rates, independently**: in the grammar with two cyclic components, against a
proper, strictly positive base with the stay entries `r_A`, `r_B`, a pricing at a positive charge
and a share vector whose output has the stay entries `t`, `v` has the return rates `√(t/r_A)` at `A`
and `√(v/r_B)` at `B`. -/
theorem isRatioReturnRate_components {rA rB t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hP1 : ∀ e : skeleton.Production 1, e.val = 0 → P 1 e = rA)
    (hP3 : ∀ e : skeleton.Production 3, e.val = 0 → P 3 e = rB) {γ m : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) (hm : skeleton.IsShareVector m)
    (hQ1 : ∀ e : skeleton.Production 1, e.val = 0 → skeleton.chart γ m 1 e = t)
    (hQ3 : ∀ e : skeleton.Production 3, e.val = 0 → skeleton.chart γ m 3 e = v) :
    IsRatioReturnRate skeleton P (skeleton.chart γ m) 1 (Real.sqrt (t / rA)) ∧
      IsRatioReturnRate skeleton P (skeleton.chart γ m) 3 (Real.sqrt (v / rB)) := by
  have hc := ChargedChartBijection.chart_mem productive hγ hm
  exact ⟨isRatioReturnRate_one hPp hPpos hc.1 ht (hP1 e10 rfl) (hQ1 e10 rfl),
    isRatioReturnRate_three hPp hPpos hc.1 hv (hP3 e30 rfl) (hQ3 e30 rfl)⟩

/-- **The target rows** of the grammar with two cyclic components: `(1/2, 1/2)` at `s`, `(t, 1 − t)`
at `A` (the stay production first), `(v, 1 − v)` at `B` (the stay production first), and `1` at
`A'`, `B'` and `D`. -/
noncomputable def stayRows (t v : ℝ) : PricedGrammars.ParityComponentWitness.skeleton.ProdFun :=
    fun R e =>
  if R = 0 then 1 / 2
  else if R = 1 then (if e.val = 0 then t else 1 - t)
  else if R = 3 then (if e.val = 0 then v else 1 - v)
  else 1

/-- For stay entries in `[0, 1]` the target rows of the grammar with two cyclic components are
proper. -/
theorem isProperLaw_stayRows {t v : ℝ} (ht0 : (0 : ℝ) ≤ t) (ht1 : t ≤ (1 : ℝ)) (hv0 : (0 : ℝ) ≤ v)
    (hv1 : v ≤ (1 : ℝ)) : PricedGrammars.ParityComponentWitness.skeleton.IsProperLaw
    (PricedGrammars.ParityComponentWitness.stayRows t v) := by
  refine ⟨fun R e => ?_, fun R => ?_⟩
  · fin_cases R <;> simp [stayRows] <;> split_ifs <;> linarith
  · fin_cases R
    · change ∑ p : Fin 2, stayRows t v 0 p = 1
      norm_num [stayRows, Fin.sum_univ_two]
    · change ∑ p : Fin 2, stayRows t v 1 p = 1
      simp [stayRows, Fin.sum_univ_two]
    · change ∑ p : Fin 1, stayRows t v 2 p = 1
      simp [stayRows]
    · change ∑ p : Fin 2, stayRows t v 3 p = 1
      simp [stayRows, Fin.sum_univ_two]
    · change ∑ p : Fin 1, stayRows t v 4 p = 1
      simp [stayRows]
    · change ∑ p : Fin 1, stayRows t v 5 p = 1
      simp [stayRows]

/-- For stay entries in `(0, 1)` the target rows of the grammar with two cyclic components are
strictly positive. -/
theorem isPositiveLaw_stayRows {t v : ℝ} (ht0 : (0 : ℝ) < t) (ht1 : t < (1 : ℝ)) (hv0 : (0 : ℝ) < v)
    (hv1 : v < (1 : ℝ)) : PricedGrammars.ParityComponentWitness.skeleton.IsPositiveLaw
    (PricedGrammars.ParityComponentWitness.stayRows t v) := by
  intro R e
  fin_cases R <;> simp [stayRows] <;> split_ifs <;> linarith

/-- **The target rows of the grammar with two cyclic components are subcritical** for stay entries
in `[0, 1)`: their mean matrix maps a positive test vector strictly below itself. -/
theorem isSubcriticalLaw_stayRows {t v : ℝ} (ht0 : (0 : ℝ) ≤ t) (ht1 : t < (1 : ℝ))
    (hv0 : (0 : ℝ) ≤ v) (hv1 : v < (1 : ℝ)) :
    PricedGrammars.ParityComponentWitness.skeleton.IsSubcriticalLaw
    (PricedGrammars.ParityComponentWitness.stayRows t v) := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt
    (isProperLaw_stayRows ht0 ht1.le hv0 hv1.le).1
    (d := ![3, 1 + t, 2, (3 + v) / 2, 2, 1]) (fun R => ?_) fun R => ?_
  · fin_cases R <;> simp <;> linarith
  · fin_cases R
    · change ∑ S : Fin 6, (∑ p : Fin 2, stayRows t v 0 p * (skeleton.mult 0 p S : ℝ)) *
        ![3, 1 + t, 2, (3 + v) / 2, 2, 1] S < 3
      simp [Fin.sum_univ_six, Fin.sum_univ_two, stayRows]
      linarith
    · change ∑ S : Fin 6, (∑ p : Fin 2, stayRows t v 1 p * (skeleton.mult 1 p S : ℝ)) *
        ![3, 1 + t, 2, (3 + v) / 2, 2, 1] S < 1 + t
      simp [Fin.sum_univ_two, stayRows]
      linarith
    · change ∑ S : Fin 6, (∑ p : Fin 1, stayRows t v 2 p * (skeleton.mult 2 p S : ℝ)) *
        ![3, 1 + t, 2, (3 + v) / 2, 2, 1] S < 2
      simp [stayRows]
      linarith
    · change ∑ S : Fin 6, (∑ p : Fin 2, stayRows t v 3 p * (skeleton.mult 3 p S : ℝ)) *
        ![3, 1 + t, 2, (3 + v) / 2, 2, 1] S < (3 + v) / 2
      simp [Fin.sum_univ_six, Fin.sum_univ_two, stayRows]
      linarith
    · change ∑ S : Fin 6, (∑ p : Fin 1, stayRows t v 4 p * (skeleton.mult 4 p S : ℝ)) *
        ![3, 1 + t, 2, (3 + v) / 2, 2, 1] S < 2
      simp [stayRows]
      linarith
    · change ∑ S : Fin 6, (∑ p : Fin 1, stayRows t v 5 p * (skeleton.mult 5 p S : ℝ)) *
        ![3, 1 + t, 2, (3 + v) / 2, 2, 1] S < 1
      simp [stayRows]

/-- **Every pair of stay entries of the grammar with two cyclic components is a pricing output**: at
every positive charge `γ` and every `t, v ∈ (0, 1)` some share vector `m` has `chart γ m` equal to
`t` on the stay production of `A` and to `v` on the stay production of `B`. -/
theorem exists_isShareVector_chart_stays (γ : skeleton.ProdFun) (hγ : skeleton.IsPositiveCharge γ)
    (t v : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ m : skeleton.ProdFun, skeleton.IsShareVector m ∧
      (∀ e : skeleton.Production 1, e.val = 0 → skeleton.chart γ m 1 e = t) ∧
      (∀ e : skeleton.Production 3, e.val = 0 → skeleton.chart γ m 3 e = v) := by
  have hp := isProperLaw_stayRows ht0.le ht1.le hv0.le hv1.le
  have hpos := isPositiveLaw_stayRows ht0 ht1 hv0 hv1
  have hsub := isSubcriticalLaw_stayRows ht0.le ht1 hv0.le hv1
  refine ⟨skeleton.chartInv γ (stayRows t v),
    ChargedChartBijection.isShareVector_chartInv hγ hp hpos hsub, fun e he => ?_,
    fun e he => ?_⟩
  · rw [ChargedChartBijection.chart_chartInv hγ hp hpos hsub]
    simp [stayRows, he]
  · rw [ChargedChartBijection.chart_chartInv hγ hp hpos hsub]
    simp [stayRows, he]

end ParityComponentWitness

end PricedGrammars
