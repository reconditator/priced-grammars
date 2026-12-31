/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Countable.FrozenWindowScheme

/-!
# On a chain grammar the iterates of the pricing map, read at the first rule, are window solutions

On a chain grammar (rules `R_0, R_1, …`, every production of `R_n` referencing only `R_{n+1}`)
the charged operator at `R_n` reads only the value at `R_{n+1}`. So the `j`-th iterate of the
charged operator from a start vector `g`, read at `R_n`, depends on `g` only through `g(R_{n+j})`;
and the solution on the window `{R_0, …, R_{N−1}}` of the scheme that freezes every rule `R_n`,
`n ≥ N`, at `g` is the vector `n ↦ Φ^{N−n}(g)(R_n)`. In particular the `N`-th iterate from `g`,
read at `R_0`, is that window solution at `R_0`: iterating the pricing map from `g` on a chain is
the frozen-window scheme with windows `{R_0, …, R_{N−1}}` and frozen values `g`.

## Main definitions

* `CountableSkeleton.chainWindowSolution` — the vector `n ↦ Φ^{N−n}(g)(R_n)`: the iterates of the
  charged operator from `g` read along the chain, equal to `g` from `R_N` on.

## Main results

* `CountableSkeleton.chain_iterate_chargedPhiAtShares_succ_apply` — `Φ^{j+1}(g)(R_n)` is the
  pricing step at `R_n` applied to `Φ^j(g)(R_{n+1})`.
* `CountableSkeleton.chain_layerPhiAtShares_chainWindowSolution` — the vector
  `chainWindowSolution` is a fixed point of the layer operator frozen at `g` on `{R_n : n ≥ N}`.
* `CountableSkeleton.chain_eq_chainWindowSolution_of_layerPhiAtShares_eq_self` — every such fixed
  point is that vector: the window solution exists and is unique, with no hypothesis on the
  charge, the shares or `g`.
* `CountableSkeleton.chain_layerPhiAtShares_eq_self_apply_zero` — read at `R_0`, every window
  solution frozen at `g` from `R_N` on is the `N`-th iterate `Φ^N(g)(R_0)`.

## Modeling decisions

* The chain is the library's `CountableSkeleton.chain P k`; `Φ` is its charged operator
  `chargedPhiAtShares γ m` at an arbitrary charge `γ` and arbitrary shares `m`. The window
  scheme's solution is a fixed point of `CountableSkeleton.layerPhiAtShares γ m (Set.Ici N) g`,
  which is `g` on the frozen set `{R_n : n ≥ N}` and `Φ` on the window.
* Values live in `[0, ∞]`; nothing is assumed finite or nonzero, because on a chain the window
  equations are solved by back substitution.

## Scope

* Chains only: a skeleton whose rules reference rules other than the next one is not treated
  here.
* Which solved charge the window solutions approach as `N` grows is not decided here; that is
  `CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity` once the frozen
  values agree at infinity with a solved charge.

## Tags

chain grammar, charged operator, iterates, window, frozen rules, layer operator
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}
  (γ : ∀ n, P n → ℝ≥0) (m : ∀ n, P n → ℝ≥0∞)

/-- On a chain, the `(j+1)`-th iterate of the charged operator from `g`, at `R_n`, is the pricing
step at `R_n` applied to the `j`-th iterate at `R_{n+1}`. -/
theorem chain_iterate_chargedPhiAtShares_succ_apply (g : ℕ → ℝ≥0∞) (j n : ℕ) :
    (⇑((chain P k).chargedPhiAtShares γ m))^[j + 1] g n =
      chainPricingStep k γ m n ((⇑((chain P k).chargedPhiAtShares γ m))^[j] g (n + 1)) := by
  rw [Function.iterate_succ_apply', chain_chargedPhiAtShares_apply]

variable (k) in
/-- **The window solution of a chain**: frozen at `g` from `R_N` on, the vector whose value at
`R_n` is the `(N − n)`-th iterate of the charged operator from `g`, read at `R_n` (so `g(R_n)` for
`n ≥ N`). -/
def chainWindowSolution (N : ℕ) (g : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ :=
  fun n ↦ (⇑((chain P k).chargedPhiAtShares γ m))^[N - n] g n

/-- **The window solution solves the window**: `chainWindowSolution` is a fixed point of the
layer operator frozen at `g` on `{R_n : n ≥ N}`. -/
theorem chain_layerPhiAtShares_chainWindowSolution (N : ℕ) (g : ℕ → ℝ≥0∞) :
    (chain P k).layerPhiAtShares γ m (Set.Ici N) g (chainWindowSolution k γ m N g) =
      chainWindowSolution k γ m N g := by
  classical
  funext n
  rw [layerPhiAtShares_apply]
  simp only [Set.piecewise, Set.mem_Ici]
  split_ifs with hn
  · rw [chainWindowSolution, Nat.sub_eq_zero_of_le hn, Function.iterate_zero_apply]
  · rw [chain_chargedPhiAtShares_apply, chainWindowSolution, show N - n = N - (n + 1) + 1 by omega,
      chain_iterate_chargedPhiAtShares_succ_apply]
    congr 1
    simp only [Set.piecewise, Set.mem_Ici]
    split_ifs with h1
    · rw [Nat.sub_eq_zero_of_le h1, Function.iterate_zero_apply]
    · rfl

/-- **The window solution of a chain is unique**: every fixed point of the layer operator frozen
at `g` on `{R_n : n ≥ N}` is `chainWindowSolution`. No hypothesis on the charge, the shares or
`g`. -/
theorem chain_eq_chainWindowSolution_of_layerPhiAtShares_eq_self {N : ℕ} {g y : ℕ → ℝ≥0∞}
    (hy : (chain P k).layerPhiAtShares γ m (Set.Ici N) g y = y) :
    y = chainWindowSolution k γ m N g := by
  have hfr : ∀ n, N ≤ n → y n = g n := fun n hn ↦
    layerPhiAtShares_eq_self_apply_of_mem hy (Set.mem_Ici.mpr hn)
  have key : ∀ d n, n + d = N → y n = chainWindowSolution k γ m N g n := by
    intro d
    induction d with
    | zero =>
      intro n hn
      rw [hfr n (by omega), chainWindowSolution, Nat.sub_eq_zero_of_le (by omega),
        Function.iterate_zero_apply]
    | succ d ih =>
      intro n hn
      have hnot : n ∉ Set.Ici N := fun h ↦ by have := Set.mem_Ici.mp h; omega
      rw [← layerPhiAtShares_eq_self_apply_of_notMem hy hnot, chain_chargedPhiAtShares_apply,
        ih (n + 1) (by omega), chainWindowSolution, chainWindowSolution,
        show N - n = N - (n + 1) + 1 by omega, chain_iterate_chargedPhiAtShares_succ_apply]
  funext n
  by_cases hn : n ≤ N
  · exact key (N - n) n (by omega)
  · rw [hfr n (by omega), chainWindowSolution, Nat.sub_eq_zero_of_le (by omega),
      Function.iterate_zero_apply]

/-- **The iterates of the pricing map are the window solutions**: on a chain, every fixed point
`y` of the layer operator frozen at `g` on `{R_n : n ≥ N}` has `y(R_0) = Φ^N(g)(R_0)`. -/
theorem chain_layerPhiAtShares_eq_self_apply_zero {N : ℕ} {g y : ℕ → ℝ≥0∞}
    (hy : (chain P k).layerPhiAtShares γ m (Set.Ici N) g y = y) :
    y 0 = (⇑((chain P k).chargedPhiAtShares γ m))^[N] g 0 := by
  rw [chain_eq_chainWindowSolution_of_layerPhiAtShares_eq_self γ m hy, chainWindowSolution,
    Nat.sub_zero]

end CountableSkeleton

end PricedGrammars
