/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ProductiveDepth

/-!
# The scalar envelope and the grounding-depth ladder

At a **grounded** skeleton (every rule carries a pure-terminal production) every rule has grounding
depth at most one (`ShrinkMargins.depth_le_one_of_terminal`). This file gives two tools for the
question of a margin at a **grounding depth `h`**: the scalar envelope recursion `E₀ = 0`,
`E_{k+1} = c·(a + b·E_k)`, and the successor step of the `prodStage` ladder by which grounding depth
is measured.

## Main definitions

* `DepthEnvelope.envBound` — the scalar envelope recursion `E₀ = 0`, `E_{k+1} = c·(a + b·E_k)`.

## Main results

* `DepthEnvelope.envBound_zero` — the envelope starts at `0`.
* `DepthEnvelope.mem_prodStage_succ_iff` — the one-step unfolding of the stage ladder at a
  successor.

The emptiness of stage zero (`DepthEnvelope.not_mem_prodStage_zero`) and the fact that on a
productive skeleton the largest grounding depth over the rules is at least one
(`Skeleton.one_le_sup_depth`) are proved in
`PricedGrammars.Skeleton.GrammarSkeleton`.

## Modeling decisions

* **Grounding depth is the `prodStage` ladder; nothing new is defined for it.** `prodStage 0` is
  empty, and `prodStage (k+1)` adds every rule carrying a production all of whose references lie in
  `prodStage k`. `Skeleton.depth R` is the least admitting stage. So "the skeleton has grounding
  depth at most `h`" is `∀ R, R ∈ G.prodStage h`.
* **The envelope is a real recursion in three parameters** `c`, `a`, `b`, with no positivity
  assumed in its definition.

## Scope

* No solved-charge bound and no spectral-radius margin at grounding depth `h` is stated in this
  file; only the envelope's definition, its value at `0` and the successor unfolding of the ladder
  are given.

## Tags

grounding depth, envelope, stage ladder, skeleton
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DepthEnvelope

open PricedGrammars PricedGrammars.Skeleton

/-! ### The scalar envelope -/

/-- The envelope recursion `E₀ = 0`, `E_{k+1} = c·(a + b·E_k)`. -/
noncomputable def envBound (c a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => c * (a + b * envBound c a b k)

/-- The envelope starts at `0`. -/
@[simp] theorem envBound_zero (c a b : ℝ) : envBound c a b 0 = 0 := rfl

/-! ### The stage ladder -/

variable {V : Type*} [Fintype V] {G : Skeleton V} {m : ∀ R, G.Production R → ℝ}

/-- One-step unfolding of the stage ladder at a successor (definitional). -/
theorem mem_prodStage_succ_iff (k : ℕ) (R : V) :
    R ∈ G.prodStage (k + 1) ↔
      R ∈ G.prodStage k ∨
        ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∈ G.prodStage k := Iff.rfl

end DepthEnvelope

end PricedGrammars
