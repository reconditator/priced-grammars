/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableKerstingChainWitness

/-!
# Two finishing chains outside Kersting's critical case (with `L < 1`), packaged as one name

Kersting's critical asymptotic `Q(a node at depth n) ~ 2/K_n` needs an extra hypothesis beyond
finishing with boundedly many references per production. The two chains of
`PricedGrammars/Witness/CountableKerstingChainWitness.lean` finish with at most two references per
production and fail it: on the linear chain `R_n → ⟨R_{n+1}⟩ | a` at `(1/2, 1/2)` the ratio
`Q(a node at depth n)·K_n/2` is `0` at every `n`; on the branching chain
`R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at `(3/4, 1/4)` it tends to a limit `L` with `1/3 ≤ L ≤ 847/2048`, so
`L < 1`. This module states both as one theorem.

## Main results

* `KerstingChainWitness.chains_outside_criticalCase` — the facts of
  `KerstingChainWitness.linearChain_outside_criticalCase` and of
  `KerstingChainWitness.binaryChain_outside_criticalCase`, with `L < 1` as a conjunct.

## Modeling decisions

* The objects are those of the witness module: "a node at depth `n`" below `R_0` is
  `1 − heightMass n R_0`, Kersting's sum `K_n` is `VaryingGaltonWatson.kerstingSum` of the
  number-of-references laws from `R_0`, and `kv_k = f''_k(1)/mn_k²`.

## Scope

Two witnesses. The decimal value of `L` is not stated, only the proved bracket.

## Tags

witness, countable skeleton, chain grammar, Kersting, depth law
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace KerstingChainWitness

open InexactChainWitness

/-- **Both chains finish with boundedly many references per production and lie outside Kersting's
critical case.** The linear chain at `(1/2, 1/2)`: it finishes, every production has at most one
reference, every second factorial moment is zero, `2/K_n = ∞`, a node at depth `n` below any `R_m`
has probability `2^{−n}`, and `Q(a node at depth n)·K_n/2 = 0`. The branching chain at `(3/4, 1/4)`:
every production has at most two references, it finishes, every chain mean is `1/2`, every `kv_k` is
`2`, `K_n = 2(2^n − 1)`, and `Q(a node at depth n)·K_n/2` tends to some `L` with
`1/3 ≤ L ≤ 847/2048`, hence `L < 1`. -/
theorem chains_outside_criticalCase :
    (passStop.IsFinishing halfLaw.rows ∧ passStop.RefsBoundedBy 1 ∧
      (∀ n, VaryingGaltonWatson.secondFactorialMoment
        (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) n = 0) ∧
      (∀ n, 2 / VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) 0 n = ⊤) ∧
      (∀ m n, 1 - passStop.heightMass halfLaw.rows n m = 2⁻¹ ^ n) ∧
      ∀ n, (1 - passStop.heightMass halfLaw.rows n 0) * VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) 0 n / 2 = 0) ∧
    (binaryChain.RefsBoundedBy 2 ∧ binaryChain.IsFinishing quarterLaw.rows ∧
      (∀ n, chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows n =
        ENNReal.ofReal (1 / 2)) ∧
      (∀ n, VaryingGaltonWatson.secondFactorialMoment
          (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) n /
        chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows n ^ 2 = 2) ∧
      (∀ n, VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) 0 n =
          ENNReal.ofReal (2 * (2 ^ n - 1))) ∧
      ∃ L : ℝ, Tendsto (fun n => (1 - binaryChain.heightMass quarterLaw.rows n 0) *
          VaryingGaltonWatson.kerstingSum
            (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) 0 n / 2)
        atTop (𝓝 (ENNReal.ofReal L)) ∧ 1 / 3 ≤ L ∧ L ≤ 847 / 2048 ∧ L < 1) := by
  obtain ⟨h1, h2, h3, h4, h5, L, hL, hlo, hhi⟩ := binaryChain_outside_criticalCase
  exact ⟨linearChain_outside_criticalCase, h1, h2, h3, h4, h5, L, hL, hlo, hhi,
    hhi.trans_lt (by norm_num)⟩

end KerstingChainWitness

end CountableSkeleton

end PricedGrammars
