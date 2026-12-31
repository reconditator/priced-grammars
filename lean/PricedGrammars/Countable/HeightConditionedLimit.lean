/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.ConditionedLawChart

/-!
# Conditioning on bounded height tends to conditioning on finishing, from one start

Let `Q` be a proper law on a countable skeleton and `s` a rule with `q(s) > 0`. The law of the
derivation tree from `s` conditioned on height at most `K` tends, in total variation, to the law
conditioned on finishing, `τ ↦ Q(τ)/q(s)`: the distance is `2(1 − Q(height ≤ K)/q(s))`
(`CountableSkeleton.tsum_heightConditioned_absDiff_eq`) once `Q(height ≤ K) > 0`, and
`Q(height ≤ K) ↑ q(s)`. Only the start is assumed able to finish.

## Main results

* `CountableSkeleton.tendsto_tsum_heightConditioned_absDiff_of_ne_zero` — a proper law and a
  start `s` with `q(s) > 0`: the total-variation distance between `Q(· | height ≤ K)` and
  `Q(· | finite)` tends to zero.
* `CountableSkeleton.tsum_heightConditioned_absDiff_le_of_le` — the same distance does not increase
  from a cap `K` with `Q(height ≤ K) > 0` to any larger cap.

## Modeling decisions

* The conditioned laws are written on the derivations from `s` as `τ ↦ 𝟙_{height τ ≤ K} Q(τ) /
  Q(height ≤ K)` and `τ ↦ Q(τ)/q(s)`; `|a − b|` is `(a − b) + (b − a)` in `[0, ∞]`.
* At the finitely many `K` with `Q(height ≤ K) = 0` the first expression is the junk value of
  division by zero; the limit does not see them.

## Scope

* The conditioned law is read through `Q(τ)/q(s)` at the start only; its expression through the
  conditioned rows (which needs `q > 0` at every rule) is
  `CountableSkeleton.tendsto_tsum_heightConditioned_absDiff`.

## Tags

countable skeleton, conditioned law, total variation, height, finishing
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The height-conditioned laws tend to the finishing-conditioned law, from one start.** For a
proper law and a start `s` with `q(s) > 0`, the total-variation distance between the law of the
tree from `s` conditioned on height at most `K` and the law conditioned on finishing tends to
zero as `K → ∞`. -/
theorem tendsto_tsum_heightConditioned_absDiff_of_ne_zero (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s ≠ 0) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        ((if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s -
            G.derivMass Q.rows τ / G.extinctionVector Q.rows s +
          (G.derivMass Q.rows τ / G.extinctionVector Q.rows s -
            (if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s)))
      atTop (𝓝 0) := by
  have htop := extinctionVector_ne_top Q s
  have hlim := tendsto_heightMass Q.rows s
  have hpos : ∀ᶠ K in atTop, G.heightMass Q.rows K s ≠ 0 :=
    (hlim.eventually (lt_mem_nhds (pos_iff_ne_zero.2 hs))).mono fun _ h => h.ne'
  have hdiv : Tendsto (fun K => G.heightMass Q.rows K s / G.extinctionVector Q.rows s) atTop
      (𝓝 1) := by
    rw [← ENNReal.div_self hs htop]
    exact ENNReal.Tendsto.div_const hlim (Or.inl hs)
  have h2 : Tendsto (fun K => 2 * (1 - G.heightMass Q.rows K s / G.extinctionVector Q.rows s))
      atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 1 |>.comp hdiv
    rw [tsub_self] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)
  exact h2.congr' (hpos.mono fun K hK =>
    (tsum_heightConditioned_absDiff_eq Q.rows hs htop hK).symm)

/-- **The height-conditioned distance is nonincreasing in the cap.** For a proper law, a start `s`
with `q(s) > 0` and caps `K ≤ K'` with `Q(height ≤ K) > 0`, the total-variation distance between
`Q(· | height ≤ K')` and the finishing-conditioned law is at most that at `K`. -/
theorem tsum_heightConditioned_absDiff_le_of_le (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s ≠ 0) {K K' : ℕ} (hK : G.heightMass Q.rows K s ≠ 0)
    (hKK' : K ≤ K') :
    ∑' τ : G.Derivation s,
        ((if τ.height ≤ K' then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K' s -
            G.derivMass Q.rows τ / G.extinctionVector Q.rows s +
          (G.derivMass Q.rows τ / G.extinctionVector Q.rows s -
            (if τ.height ≤ K' then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K' s)) ≤
      ∑' τ : G.Derivation s,
        ((if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s -
            G.derivMass Q.rows τ / G.extinctionVector Q.rows s +
          (G.derivMass Q.rows τ / G.extinctionVector Q.rows s -
            (if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s)) := by
  have htop := extinctionVector_ne_top Q s
  have hmono := monotone_heightMass Q.rows s hKK'
  have hK' : G.heightMass Q.rows K' s ≠ 0 :=
    (lt_of_lt_of_le (pos_iff_ne_zero.2 hK) hmono).ne'
  rw [tsum_heightConditioned_absDiff_eq Q.rows hs htop hK,
    tsum_heightConditioned_absDiff_eq Q.rows hs htop hK']
  gcongr

end CountableSkeleton

end PricedGrammars
