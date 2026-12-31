/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SpinePath

/-!
# Harmonic functions of the spine kernel finite at the start are finite along almost every path

At a share profile `sp` closed on every rule, a nonnegative function `γ` in place of the charge
and a solved charge `x`, the spine's path law from a rule `s` is a law on paths `ℕ → Option V`
(the cemetery `none` reached when the spine stops). For `u ≥ 0` harmonic for the spine kernel
`𝔎_x` and finite at `s`, the value `u(X_n)` (zero at the cemetery) integrates to `u(s)` at every
time `n`; so it is finite almost surely at every time, and, the times being countably many,
along almost every path it is finite at every time at once.

## Main results

* `CountableSkeleton.IsSolvedCharge.ae_spinePathLaw_eval_elim_ne_top` — with countably many
  rules, at a solved charge of a closed share profile, for `u` harmonic for `𝔎_x` with
  `u(s) < ∞`: almost every path of the spine from `s` has `u(X_n) < ∞` at every `n`.

## Modeling decisions

* The value along the path is `(ω n).elim 0 u`: `u` of the rule at time `n`, zero once the spine
  has stopped, as in `CountableSkeleton.IsSolvedCharge.lintegral_spinePathLaw_eval_elim`.
* `γ` is any nonnegative function on the productions (positivity is not used), and the share
  profile is closed on every rule (`IsClosedShareProfile`), the hypotheses under which the spine's
  path law is the chain's path law of the spine kernel.

## Scope

* Finiteness along the path only; the martingale property and the almost-sure convergence of the
  same values are `CountableSkeleton.IsSolvedCharge.martingale_spinePathLaw_eval_elim` and
  `CountableSkeleton.IsSolvedCharge.ae_tendsto_spinePathLaw_eval_elim`. The hypothesis
  `u(s) < ∞` is used: the statement is not made for `u` infinite at the start.

## Tags

spine, path law, harmonic function, almost surely finite
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal NonnegKernel
open MeasureTheory Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **A harmonic function is finite along almost every spine path**: with countably many rules, at
a solved charge of a closed share profile, for `u` harmonic for the spine kernel `𝔎_x` and finite
at `s`, almost every path of the spine from `s` carries a finite value `u(X_n)` (zero once stopped)
at every time `n`. -/
theorem IsSolvedCharge.ae_spinePathLaw_eval_elim_ne_top [Countable V]
    (hx : G.IsSolvedCharge γ sp x) (hsp : G.IsClosedShareProfile sp) {u : V → ℝ≥0∞}
    (hu : (G.spineKernel γ sp x).IsHarmonic u) {s : V} (hus : u s ≠ ⊤) :
    ∀ᵐ ω ∂G.spinePathLaw γ sp x s, ∀ n, (ω n).elim 0 u ≠ ⊤ := by
  rw [ae_all_iff]
  intro n
  have hmeas : Measurable fun ω : ℕ → Option V => (ω n).elim 0 u :=
    (Measurable.of_discrete (f := fun o : Option V => o.elim 0 u)).comp (measurable_pi_apply n)
  have hint : ∫⁻ ω, (ω n).elim 0 u ∂G.spinePathLaw γ sp x s ≠ ⊤ := by
    rw [hx.lintegral_spinePathLaw_eval_elim hsp, hu.pow_smul]
    exact hus
  filter_upwards [ae_lt_top hmeas hint] with ω hω
  exact hω.ne

end CountableSkeleton

end PricedGrammars

end
