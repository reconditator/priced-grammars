/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.SoftmaxProfile
public import PricedGrammars.Pricing.ShareSoftmax

/-!
# The share softmax of a finite skeleton read on its countable skeleton

A finite skeleton is a countable skeleton (`Skeleton.toCountableSkeleton`), and its
real shares `m` pass to the countable skeleton as `m_p / n_R` (`Skeleton.toCountableShares`). At
the same logits `η`, the countable share softmax `σ^{sp}(η)_p = e^{η_p}/Σ_q e^{η_q}`
(`CountableSkeleton.softmaxShare`) is the finite share softmax
`n_R e^{η_p}/Σ_q e^{η_q}` (`Skeleton.softmaxShare`) passed in this way: at a rule with finitely many
productions the countable share softmax is the finite one divided by the production count.

## Main results

* `Skeleton.softmaxShare_toCountableSkeleton` — on a finite skeleton, at every
  logits `η`, `(toCountableSkeleton).softmaxShare η = toCountableShares (softmaxShare η)`.

## Modeling decisions

* The logits of the two skeletons have the same type: the productions of the countable skeleton
  are those of the finite one (`Skeleton.toCountableSkeleton_production`).
* The finite share softmax is real-valued and the countable one `[0, ∞]`-valued; the passage
  `Skeleton.toCountableShares` reads the real share through `ENNReal.ofReal` and divides by `n_R`.

## Scope

* Every finite skeleton is covered.

## Tags

countable skeleton, finite skeleton, share softmax, logits, production count
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **At a rule with finitely many productions the countable share softmax is the finite one divided
by the production count**: on a finite skeleton, at every logits `η`, the share softmax
of its countable skeleton is the finite share softmax `σ(η)` passed as `σ(η)_p / n_R`. -/
theorem softmaxShare_toCountableSkeleton (G : Skeleton V)
    (η : ∀ R, G.Production R → ℝ) :
    (G.toCountableSkeleton).softmaxShare η = G.toCountableShares (G.softmaxShare η) := by
  funext R p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  rw [CountableSkeleton.softmaxShare_apply, toCountableShares_apply, softmaxShare,
    tsum_fintype, ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast, mul_comm,
    ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (G.n_ne_zero R)) (ENNReal.natCast_ne_top _)]

end Skeleton

end PricedGrammars
