/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PricedGrammars.Classical.InformationTheory.BregmanCentroid

/-!
# The Itakura–Saito divergence

The left-argument Itakura–Saito divergence, with its exact Bregman offset identity in finite
form.

## Main definitions

* `InformationTheory.ISdiv` — the Itakura–Saito divergence `IS(a,b) = a/b − log(a/b) − 1`.

## Main results

* `InformationTheory.ISdiv_pos` — `IS(a,b) > 0` for positive `a ≠ b`.
* `InformationTheory.sum_ISdiv_eq_add` — the exact Bregman offset identity: for positive values `w`,
  weights `m` of total mass `n` and a point `cs > 0` solving the harmonic-mean equation `cs·Σ m/w =
  n`, `Σ_i m_i·IS(c, w_i) = Σ_i m_i·IS(cs, w_i) + n·IS(c, cs)` at every `c > 0`. The weights are
  real with no sign hypothesis.

## Modeling decisions

* `ISdiv a b` is real-valued for all real arguments; it is the Itakura–Saito divergence only
  for positive arguments, where the results take their hypotheses. Both results reduce to the
  scalar Bregman centroid theory of
  `PricedGrammars.Classical.InformationTheory.BregmanCentroid` through
  `InformationTheory.itakuraSaitoFun`.

## Scope

* The offset identity is stated for an abstract finite family; nothing here proves minimality of
  `cs` as a separate statement.

## References

* F. Itakura and S. Saito, *Analysis synthesis telephony based on the maximum likelihood
  method*, Proc. 6th International Congress on Acoustics, Tokyo, 1968
* A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, *Clustering with Bregman divergences*,
  J. Mach. Learn. Res. 6 (2005), 1705–1749

## Tags

Itakura–Saito divergence, Bregman centroid
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace InformationTheory

/-! ### The Itakura–Saito divergence -/

/-- The left-argument Itakura–Saito divergence `IS(a,b) = a/b − log(a/b) − 1`: for positive
arguments, the Bregman divergence of `x ↦ −log x`. Where `a = 0` or `b = 0` the formula reads `-1`.
-/
noncomputable def ISdiv (a b : ℝ) : ℝ := a / b - Real.log (a / b) - 1

/-- Strict positivity off the diagonal for positive `a ≠ b` (`log t < t − 1` for `t ≠ 1`). -/
lemma ISdiv_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < ISdiv a b :=
  InformationTheory.itakuraSaitoFun_pos (div_pos ha hb) (div_ne_one_of_ne hab)

/-- **The exact Bregman offset identity, abstract finite form.** For positive
values `w`, weights `m` of total mass `n`, and a point `cs > 0` satisfying
the harmonic-mean equation `cs·Σ m/w = n`, the weighted IS objective at any
`c > 0` exceeds its value at `cs` by exactly `n·IS(c, cs)`:
`Σ_i m_i·IS(c, w_i) = Σ_i m_i·IS(cs, w_i) + n·IS(c, cs)`
(`InformationTheory.sum_mul_itakuraSaitoFun_div_eq_add` over `Finset.univ`). -/
lemma sum_ISdiv_eq_add {ι : Type*} [Fintype ι] {m w : ι → ℝ} {n c cs : ℝ}
    (hw : ∀ i, 0 < w i) (hmn : ∑ i, m i = n) (hc : 0 < c) (hcs : 0 < cs)
    (hcsD : cs * ∑ i, m i / w i = n) :
    ∑ i, m i * ISdiv c (w i) = (∑ i, m i * ISdiv cs (w i)) + n * ISdiv c cs :=
  InformationTheory.sum_mul_itakuraSaitoFun_div_eq_add (fun i _ => hw i) hmn hc hcs hcsD

end InformationTheory
