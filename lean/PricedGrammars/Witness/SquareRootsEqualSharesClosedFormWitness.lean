/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.SquareRootsEqualSharesWitness

/-!
# Square roots at equal shares: rational charges, and the one-rule closed form

Two facts on the witnesses of `PricedGrammars.Witness.SquareRootsEqualSharesWitness`. The charge
`SquareRootsEqualSharesWitness.charge n d t` of the square-roots grammar at equal shares takes a
rational value at every production. On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | a`
(`BranchingDivergence.treeSkeleton`), at a positive charge (`γ_a` on the exit, `γ_l` on the loop)
and positive shares (`m_a`, `m_l`), the solved charge is `(−B + √(B² + 16 m_a γ_a γ_l)) / (4 m_a)`
with `B = m_a γ_l + m_l γ_a − 4 γ_a`.

## Main results

* `SquareRootsEqualSharesWitness.charge_rat` — every value of `charge n d t` is the cast of a
  rational, for all `d t : ℕ → ℚ`.
* `SquareRootsEqualSharesWitness.chargedLfp_treeSkeleton_eq_closedForm` — at a positive charge
  and positive shares, the from-zero solve of `BranchingDivergence.treeSkeleton` is the
  closed form.

## Modeling decisions

* On `BranchingDivergence.treeSkeleton` the production `true` is the loop `⟨A⟩⟨A⟩` and `false`
  the exit `a`. "Positive shares" is `Skeleton.IsUnnormalizedShares`. The solved charge is the
  from-zero solve `Skeleton.chargedLfp`.

## Scope

* No window on `d` and `t` is needed for `charge_rat`; the closed form is stated on the one-rule
  skeleton only.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace SquareRootsEqualSharesWitness

open Skeleton BranchingDivergence

/-- **The charge of the square-roots grammar at equal shares is rational** at every production, for
families `d, t` of rationals. -/
theorem charge_rat (n : ℕ) (d t : ℕ → ℚ) :
    ∀ R (p : (graph n).Production R), ∃ q : ℚ, charge n d t R p = q := by
  intro R p
  unfold charge
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **The one-rule closed form.** On `A → ⟨A⟩⟨A⟩ | a` at a positive charge and
positive shares, the from-zero solve is `(−B + √(B² + 16 m_a γ_a γ_l)) / (4 m_a)` with
`B = m_a γ_l + m_l γ_a − 4 γ_a`, `γ_a, m_a` on the exit and `γ_l, m_l` on the loop. -/
theorem chargedLfp_treeSkeleton_eq_closedForm {γ m : treeSkeleton.ProdFun}
    (hγ : treeSkeleton.IsPositiveCharge γ) (hm : treeSkeleton.IsUnnormalizedShares m) :
    treeSkeleton.chargedLfp γ m () =
      (-(m () false * γ () true + m () true * γ () false - 4 * γ () false) +
        √((m () false * γ () true + m () true * γ () false - 4 * γ () false) ^ 2 +
          16 * m () false * γ () false * γ () true)) / (4 * m () false) :=
  chargedLfp_treeSkeleton hγ hm

end SquareRootsEqualSharesWitness

end PricedGrammars
