/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# An acyclic chain whose exact solved charge has a doubly exponential denominator

A witness that on an acyclic grammar with small rational data the solved charge, which is a
rational number, can have a reduced denominator of doubly exponential size. The grammar has rules
`X_0, …, X_n`, each with two productions at equal shares: `X_0 → ε` (charge `1`) `∣ ε`
(charge `2`), and for `i ≥ 1` `X_i → ⟨X_{i−1}⟩` (charge `1`) `∣ ⟨X_{i−1}⟩` (charge `2`). The
solved charge obeys `Γ̄(X_i) = HM(1 + y, 2 + y) = 2(1 + y)(2 + y)/(3 + 2y)` with `y = Γ̄(X_{i−1})`
(and `y = 0` at `X_0`). If `y = p/q` in lowest terms with `q` odd, the new value is
`2(p + q)(p + 2q) / (q(3q + 2p))`, again in lowest terms with an odd denominator, so the reduced
denominator at least squares (times three) at every level: at `X_n` it is at least `3^(2^n)`,
while the value itself is at most `2(n + 1)`.

## Main definitions

* `LongDenominatorChainWitness.meanStep` — `y ↦ 2(1 + y)(2 + y)/(3 + 2y)` on `ℚ`, the harmonic
  mean of `1 + y` and `2 + y`.
* `LongDenominatorChainWitness.chainValue` — `0` at `0`, then `meanStep` iterated: its value at
  `i + 1` is the solved charge of `X_i`.
* `LongDenominatorChainWitness.graph` — the chain skeleton on `Fin (n + 1)`, two productions per
  rule, both referencing the previous rule once (none at `X_0`), zero cost field.
* `LongDenominatorChainWitness.charge` — the charge `1` on production `true`, `2` on `false`.

## Main results

* `LongDenominatorChainWitness.odd_den_meanStep_and_le` — for a nonnegative rational `y` with odd
  reduced denominator `q`, `meanStep y` has an odd reduced denominator of at least `3q²`.
* `LongDenominatorChainWitness.three_pow_two_pow_le_den_chainValue` — the reduced denominator of
  `chainValue (k + 1)` is at least `3^(2^k)`.
* `LongDenominatorChainWitness.chainValue_le` — `chainValue k ≤ 2k`.
* `LongDenominatorChainWitness.graph_isAcyclic`,
  `LongDenominatorChainWitness.graph_isAdmissibleGrammar` — the skeleton is acyclic and
  admissible at start `X_n` and `charge`.
* `LongDenominatorChainWitness.chargedLfp_eq_chainValue` — at `charge` and the equal shares the
  library's solved charge `chargedLfp` of `X_i` is `chainValue (i + 1)`.
* `LongDenominatorChainWitness.exists_den_ge_three_pow_two_pow` — for every `n` an acyclic
  grammar on `Fin (n + 1)`, admissible at its top rule, with `2n + 2` productions, the equal
  shares and charges in `{1, 2}`, whose solved charge at the top rule is a rational number `r`
  with `r ≤ 2(n + 1)` and reduced denominator `r.den ≥ 3^(2^n)`.

## Modeling decisions

* The solved charge is the library's `Skeleton.chargedLfp` at `charge` and
  `Skeleton.equalShares`; it is identified with the closed form through the unique nonnegative
  fixed point (`ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint`). No probability is set: the
  shares and the charge are the inputs.
* "The length of the exact value" is read as the reduced denominator `Rat.den` of the rational
  number `r` with `(r : ℝ)` equal to the solved charge; a lower bound on it needs no notion of bit
  size. Two productions with the same references and different charges are what make the
  harmonic mean non-trivial; the rule `X_0` takes the same two charges with no reference, so every
  level applies the same map `meanStep`, started from `0`.
* The arithmetic invariant is coprimality: with `y = p/q` reduced and `q` odd, the three factors
  `2`, `p + q`, `p + 2q` of the new numerator are each coprime to `q` and to `3q + 2p`.

## Scope

A single witness family at one charge and the equal shares; nothing is claimed about other
grammars and no complexity statement is proved. The bound `3^(2^n)` is a lower bound only; the
exact reduced denominator `q(3q + 2p)` of one step is not stated as a theorem, and no closed form
of the denominator at `X_n` is given.

## Tags

solved charge, rational, denominator, acyclic, harmonic mean, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace LongDenominatorChainWitness

open Skeleton

/-! ### The rational recursion -/

/-- The **mean step** `y ↦ 2(1 + y)(2 + y)/(3 + 2y)`: for `y ≥ 0` the harmonic mean of `1 + y` and
`2 + y`, the solved charge of a rule with two productions of charges `1` and `2` at equal shares,
each referencing once a rule of solved charge `y`. At `y = -3/2` the quotient is read as `0`. -/
def meanStep (y : ℚ) : ℚ := 2 * (1 + y) * (2 + y) / (3 + 2 * y)

/-- **The chain's values**: `0` at `0` and `meanStep` iterated; `chainValue (i + 1)` is the solved
charge of the rule `X_i` of the chain at its charge and equal shares (`chargedLfp_eq_chainValue`).
-/
def chainValue : ℕ → ℚ
  | 0 => 0
  | k + 1 => meanStep (chainValue k)

/-- The coprimality step: if `p` and `q` are coprime and `2` is coprime to `q` and to `3q + 2p`,
then `2(p + q)(p + 2q)` is coprime to `q(3q + 2p)`. -/
theorem isCoprime_meanStep_num_den {p q : ℤ} (h : IsCoprime p q) (hq : IsCoprime 2 q)
    (hs : IsCoprime 2 (3 * q + 2 * p)) :
    IsCoprime (2 * (p + q) * (p + 2 * q)) (q * (3 * q + 2 * p)) := by
  have h1 : IsCoprime (p + q) q := by simpa using h.add_mul_right_left 1
  have h2 : IsCoprime (p + 2 * q) q := by simpa [mul_comm] using h.add_mul_right_left 2
  have h3 : IsCoprime (p + q) (3 * q + 2 * p) := by
    rw [show 3 * q + 2 * p = q + (p + q) * 2 by ring]
    exact (h1.symm.add_mul_left_left 2).symm
  have h4 : IsCoprime (p + 2 * q) (3 * q + 2 * p) := by
    rw [show 3 * q + 2 * p = -q + (p + 2 * q) * 2 by ring]
    exact (h2.symm.neg_left.add_mul_left_left 2).symm
  exact IsCoprime.mul_right ((hq.mul_left h1).mul_left h2) ((hs.mul_left h3).mul_left h4)

/-- **The denominator at least squares**: for `y ≥ 0` with odd reduced denominator `q`, the reduced
denominator of `meanStep y` is odd and at least `3q²` (it is `q(3q + 2p)`, `p` the numerator of
`y`). -/
theorem odd_den_meanStep_and_le {y : ℚ} (hy : 0 ≤ y) (hodd : Odd y.den) :
    Odd (meanStep y).den ∧ 3 * y.den ^ 2 ≤ (meanStep y).den := by
  set p := y.num
  set q : ℤ := (y.den : ℤ) with hqdef
  have hq0 : 0 < q := by positivity
  have hp0 : 0 ≤ p := Rat.num_nonneg.2 hy
  have heq : meanStep y =
      ((2 * (p + q) * (p + 2 * q) : ℤ) : ℚ) / ((q * (3 * q + 2 * p) : ℤ) : ℚ) := by
    have hyq : y = (p : ℚ) / q := (Rat.num_div_den y).symm
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hp' : (0 : ℚ) ≤ p := by exact_mod_cast hp0
    have h3 : (3 * (q : ℚ) + 2 * p) ≠ 0 := by linarith
    have h3' : (3 + 2 * ((p : ℚ) / q)) ≠ 0 := by positivity
    rw [meanStep, hyq]; push_cast; field_simp; ring
  obtain ⟨k, hk⟩ : Odd q := (Int.odd_coe_nat _).2 hodd
  have hco : IsCoprime (2 * (p + q) * (p + 2 * q)) (q * (3 * q + 2 * p)) :=
    isCoprime_meanStep_num_den (by simpa [p, q] using Rat.isCoprime_num_den y)
      ⟨-k, 1, by rw [hk]; ring⟩ ⟨-(3 * k + 1 + p), 1, by rw [hk]; ring⟩
  have hD0 : 0 < q * (3 * q + 2 * p) := by positivity
  have hden : ((meanStep y).den : ℤ) = q * (3 * q + 2 * p) := by
    rw [heq]; exact Rat.den_div_eq_of_coprime hD0 (Int.isCoprime_iff_gcd_eq_one.1 hco)
  refine ⟨?_, ?_⟩
  · rw [← Int.odd_coe_nat, hden, hk]
    exact ⟨6 * k ^ 2 + 6 * k + 2 * k * p + p + 1, by ring⟩
  · have : (3 * (y.den : ℤ) ^ 2) ≤ (meanStep y).den := by
      rw [hden]; nlinarith
    exact_mod_cast this

/-- The mean step keeps `y ≥ 0` nonnegative. -/
theorem meanStep_nonneg {y : ℚ} (hy : 0 ≤ y) : 0 ≤ meanStep y := by
  unfold meanStep; positivity

/-- The mean step adds at most `2`: `meanStep y ≤ y + 2` for `y ≥ 0`. -/
theorem meanStep_le {y : ℚ} (hy : 0 ≤ y) : meanStep y ≤ y + 2 := by
  unfold meanStep
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Every value of the chain is nonnegative. -/
theorem chainValue_nonneg : ∀ k, 0 ≤ chainValue k
  | 0 => le_rfl
  | k + 1 => meanStep_nonneg (chainValue_nonneg k)

/-- Every value of the chain has an odd reduced denominator. -/
theorem odd_den_chainValue : ∀ k, Odd (chainValue k).den
  | 0 => by simp [chainValue]
  | k + 1 => (odd_den_meanStep_and_le (chainValue_nonneg k) (odd_den_chainValue k)).1

/-- **The values stay small**: `chainValue k ≤ 2k`. -/
theorem chainValue_le : ∀ k, chainValue k ≤ 2 * k
  | 0 => by simp [chainValue]
  | k + 1 => by
    have := meanStep_le (chainValue_nonneg k)
    have := chainValue_le k
    simp only [chainValue, Nat.cast_succ]
    linarith

/-- **The denominators grow doubly exponentially**: the reduced denominator of
`chainValue (k + 1)` is at least `3^(2^k)`. -/
theorem three_pow_two_pow_le_den_chainValue : ∀ k, 3 ^ 2 ^ k ≤ (chainValue (k + 1)).den
  | 0 => by
    have h := (odd_den_meanStep_and_le le_rfl (odd_den_chainValue 0)).2
    simpa [chainValue] using h
  | k + 1 => by
    have h := (odd_den_meanStep_and_le (chainValue_nonneg (k + 1))
      (odd_den_chainValue (k + 1))).2
    have ih := three_pow_two_pow_le_den_chainValue k
    calc 3 ^ 2 ^ (k + 1) = (3 ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (chainValue (k + 1)).den ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ 3 * (chainValue (k + 1)).den ^ 2 := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ (chainValue (k + 2)).den := h

/-! ### The skeleton, the charge and the solved charge -/

/-- The **chain skeleton** on `Fin (n + 1)`: every rule has two productions (`Bool`); at `X_0`
both reference nothing; at `X_i`, `i ≥ 1`, both reference `X_{i−1}` once. The cost field is
zero. -/
def graph (n : ℕ) : Skeleton (Fin (n + 1)) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult i _ j := if (j : ℕ) + 1 = i then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The **charge**: `1` on production `true`, `2` on production `false`, at every rule of the chain
skeleton. -/
def charge (n : ℕ) : (graph n).ProdFun := fun _ p => if (show Bool from p) then 1 else 2

/-- The chain's `charge` is positive on every production. -/
theorem charge_isPositiveCharge (n : ℕ) : (graph n).IsPositiveCharge (charge n) := by
  intro R p
  simp only [charge]
  split_ifs <;> norm_num

/-- Every rule of the chain skeleton has two productions. -/
theorem graph_n {n : ℕ} (i : Fin (n + 1)) : (graph n).n i = 2 := Fintype.card_bool

/-- The chain skeleton has `2n + 2` productions. -/
theorem sum_graph_n (n : ℕ) : ∑ R : Fin (n + 1), (graph n).n R = 2 * n + 2 := by
  simp only [graph_n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The chain skeleton is acyclic: the index strictly decreases along every reference. -/
theorem graph_isAcyclic (n : ℕ) : (graph n).IsAcyclic := by
  refine ⟨fun i => i, fun R p S h => ?_⟩
  simp only [graph] at h
  split_ifs at h with hS
  · change (S : ℕ) < R
    omega
  · exact absurd rfl h

/-- Every rule is reachable from the top rule `X_n` of the chain skeleton. -/
theorem graph_isPreconditioned (n : ℕ) : (graph n).IsPreconditioned (Fin.last n) := by
  have key : ∀ k (hk : k ≤ n), (graph n).Reach (Fin.last n) ⟨n - k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact CountFlow.UsedReaches.refl
    | succ k ih =>
      intro hk
      refine CountFlow.UsedReaches.step (ih (by omega)) (show Bool from true) trivial ?_
      simp only [graph]
      rw [if_pos (by omega)]
      simp
  intro R
  have h := key (n - R) (by omega)
  have hR : (⟨n - (n - R), by omega⟩ : Fin (n + 1)) = R := Fin.ext (by simp; omega)
  rwa [hR] at h

/-- The reference sum of the chain skeleton at `X_i` against the closed form is the value of the
previous level. -/
theorem sum_mult_chainValue {n : ℕ} (i : Fin (n + 1)) (p : Bool) :
    ∑ S : Fin (n + 1), ((graph n).mult i p S : ℝ) * (chainValue (S + 1) : ℝ) =
      (chainValue i : ℝ) := by
  rcases i with ⟨i, hi⟩
  rcases i with _ | j
  · simp [graph, chainValue]
  · have h1 : ∀ S : Fin (n + 1), ((S : ℕ) + 1 = j + 1) ↔ S = ⟨j, by omega⟩ := fun S => by
      rw [Fin.ext_iff]
      change _ ↔ (S : ℕ) = j
      omega
    simp only [graph, h1, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The closed form is the fixed point**: `X_i ↦ chainValue (i + 1)` is a nonnegative fixed point
of the charged operator of the chain skeleton at `charge` and the equal shares. -/
theorem isNonnegFixedPoint_chainValue (n : ℕ) :
    (graph n).IsNonnegFixedPoint (charge n) (graph n).equalShares
      (fun i => (chainValue (i + 1) : ℝ)) := by
  refine ⟨fun i => Rat.cast_nonneg.2 (chainValue_nonneg _), fun i => ?_⟩
  rw [chargedPhiAtShares, graph_n]
  change ((2 : ℕ) : ℝ) / ∑ p : Bool, (graph n).equalShares i p *
    ((graph n).prodCharge (charge n) (fun j => (chainValue (j + 1) : ℝ)) (R := i) p)⁻¹ = _
  rw [Fintype.sum_bool]
  simp only [prodCharge]
  rw [sum_mult_chainValue, sum_mult_chainValue]
  have hy : (0 : ℝ) ≤ chainValue i := by exact_mod_cast chainValue_nonneg _
  simp only [equalShares, unitCharge, charge, one_mul, if_true, Bool.false_eq_true, if_false,
    chainValue, meanStep]
  push_cast
  have h1 : (1 : ℝ) + chainValue i ≠ 0 := by positivity
  have h2 : (2 : ℝ) + chainValue i ≠ 0 := by positivity
  have h3 : (3 : ℝ) + 2 * chainValue i ≠ 0 := by positivity
  field_simp
  ring

/-- **The library's solved charge is the closed form**: at `charge` and the equal shares,
`chargedLfp` at `X_i` is `chainValue (i + 1)`. -/
theorem chargedLfp_eq_chainValue (n : ℕ) (i : Fin (n + 1)) :
    (graph n).chargedLfp (charge n) (graph n).equalShares i = (chainValue (i + 1) : ℝ) :=
  congrFun (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (charge_isPositiveCharge n)
    isShareVector_equalShares.1 (isNonnegFixedPoint_chainValue n)) i

/-- The chain skeleton is admissible at start `X_n` and `charge`. -/
theorem graph_isAdmissibleGrammar (n : ℕ) :
    (graph n).IsAdmissibleGrammar (Fin.last n) (charge n) :=
  ⟨graph_isPreconditioned n,
    ChargedSolveDynamics.productive_of_isNonnegFixedPoint
      (charge_isPositiveCharge n) isShareVector_equalShares (isNonnegFixedPoint_chainValue n),
    fun R _ p => charge_isPositiveCharge n R p⟩

/-- **A doubly exponential denominator on an acyclic grammar**: for every `n` there is an
acyclic grammar on `Fin (n + 1)`, admissible at its top rule, with `2n + 2` productions, the
equal shares and charges in `{1, 2}`, whose solved charge at the top rule is a rational number
`r ≤ 2(n + 1)` with reduced denominator at least `3^(2^n)`. -/
theorem exists_den_ge_three_pow_two_pow (n : ℕ) :
    ∃ (G : Skeleton (Fin (n + 1))) (γ : G.ProdFun) (r : ℚ),
      G.IsAcyclic ∧ G.IsAdmissibleGrammar (Fin.last n) γ ∧
      ∑ R : Fin (n + 1), G.n R = 2 * n + 2 ∧
      (∀ (R : Fin (n + 1)) (p : G.Production R), γ R p = 1 ∨ γ R p = 2) ∧
      G.chargedLfp γ G.equalShares (Fin.last n) = (r : ℝ) ∧
      r ≤ 2 * (n + 1) ∧ 3 ^ 2 ^ n ≤ r.den := by
  refine ⟨graph n, charge n, chainValue (n + 1), graph_isAcyclic n,
    graph_isAdmissibleGrammar n, sum_graph_n n, fun R p => ?_, ?_, ?_,
    three_pow_two_pow_le_den_chainValue n⟩
  · simp only [charge]
    split_ifs <;> simp
  · rw [chargedLfp_eq_chainValue]; simp
  · have := chainValue_le (n + 1)
    push_cast at this
    linarith

end LongDenominatorChainWitness

end PricedGrammars
