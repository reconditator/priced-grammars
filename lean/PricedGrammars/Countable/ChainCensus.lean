/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.ChainSkeleton

/-!
# The strata of a linear chain

On a chain skeleton (`CountableSkeleton.chain`: rules `R_n`, `n : ℕ`, each production of `R_n`
referencing only `R_{n+1}`) whose productions reference the next level at most once, a derivation
from `R_n` is a path of passing productions ended by a terminal one. Its strata satisfy a
first-step recursion: a derivation of size one is a terminal production of `R_n`, and one of size
`j + 2` is a passing production of `R_n` followed by a derivation of size `j + 1` from `R_{n+1}`.

## Main results

* `CountableSkeleton.chain_strataSum_one` — `S^{R_n}_1(β) = Σ_{p terminal} Q(p|R_n)^β`.
* `CountableSkeleton.chain_strataSum_succ_succ` — for finite rows,
  `S^{R_n}_{j+2}(β) = (Σ_{p passing} Q(p|R_n)^β) · S^{R_{n+1}}_{j+1}(β)`.

## Modeling decisions

* A production of `R_n` is passing when it references `R_{n+1}` once and terminal when it
  references nothing; the hypothesis `∀ n p, k n p ≤ 1` excludes every other production.
* The rows are any row function; the recursion at sizes two and more asks finite rows, so that a
  power of a product is the product of the powers at every real order.

## Scope

Only linear chains: a production referencing the next level twice or more (a branching chain) is
not covered.

## Tags

countable skeleton, chain grammar, strata, census, recursion
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}

/-- The references of a passing production of a chain: exactly one, to `R_{n+1}`. -/
@[instance_reducible]
def chainRefUnique {n : ℕ} (p : P n) (h : k n p = 1) :
    Unique (Σ S : ((chain P k).mult n p).support, Fin ((chain P k).mult n p S)) where
  default := ⟨⟨n + 1, by simp [h]⟩, ⟨0, by simp [h]⟩⟩
  uniq := by
    rintro ⟨⟨S, hS⟩, i⟩
    have hS' : S = n + 1 := by
      by_contra hne
      simp [hne] at hS
    subst hS'
    have hi : i = ⟨0, by simp [h]⟩ := Fin.ext (by
      have := i.2
      simp [h] at this
      simp [this])
    subst hi
    rfl

/-- A terminal production of a chain has no reference. -/
theorem chainRef_isEmpty {n : ℕ} (p : P n) (h : k n p = 0) :
    IsEmpty (Σ S : ((chain P k).mult n p).support, Fin ((chain P k).mult n p S)) :=
  ⟨fun x => by have := x.1.2; simp [h] at this⟩

/-- **The derivations of size one on a linear chain are the terminal productions.** -/
theorem chain_strataSum_one (hk : ∀ n p, k n p ≤ 1) (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) (β : ℝ) :
    (chain P k).strataSum Q n 1 β = ∑' p, if k n p = 0 then Q n p ^ β else 0 := by
  rw [strataSum_eq_tsum_production]
  refine tsum_congr fun p => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk n p) with h | h
  · have := chainRef_isEmpty p h
    rw [if_pos h, tsum_eq_single (fun x => isEmptyElim x) fun c hc =>
      (hc (Subsingleton.elim _ _)).elim]
    simp
  · have := chainRefUnique p h
    rw [if_neg (by omega)]
    refine ENNReal.tsum_eq_zero.2 fun c => if_neg ?_
    rw [Fintype.sum_unique]
    have := (c default).one_le_nodeCount
    omega

/-- **The first-step recursion of the strata on a linear chain**: for finite rows,
`S^{R_n}_{j+2}(β) = (Σ_{p passing} Q(p|R_n)^β) · S^{R_{n+1}}_{j+1}(β)`. -/
theorem chain_strataSum_succ_succ (hk : ∀ n p, k n p ≤ 1) {Q : ∀ n, P n → ℝ≥0∞}
    (hQ : ∀ n p, Q n p ≠ ⊤) (n j : ℕ) (β : ℝ) :
    (chain P k).strataSum Q n (j + 2) β =
      (∑' p, if k n p = 1 then Q n p ^ β else 0) * (chain P k).strataSum Q (n + 1) (j + 1) β := by
  rw [strataSum_eq_tsum_production, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk n p) with h | h
  · have := chainRef_isEmpty p h
    rw [if_neg (by omega), zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun c => if_neg ?_
    simp
  · let := chainRefUnique p h
    rw [if_pos h, strataSum, ← ENNReal.tsum_mul_left,
      ← (Equiv.piUnique fun x : Σ S : ((chain P k).mult n p).support,
        Fin ((chain P k).mult n p S) => (chain P k).Derivation x.1.1).symm.tsum_eq]
    refine tsum_congr fun τ => ?_
    simp only [Fintype.sum_unique, Fintype.prod_unique, Equiv.piUnique_symm_apply,
      uniqueElim_default]
    split_ifs with h1 h2 h2
    · exact ENNReal.mul_rpow_of_ne_top (hQ n p) (derivMass_ne_top (G := chain P k) hQ _) β
    · have h3 : τ.nodeCount = j + 1 := by omega
      exact absurd h3 h2
    · have h3 : 1 + τ.nodeCount = j + 2 := by
        have h4 : τ.nodeCount = j + 1 := h2
        omega
      exact absurd h3 h1
    · rw [mul_zero]

end CountableSkeleton

end PricedGrammars
