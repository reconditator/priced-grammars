/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.HeadExactGradient

/-!
# The stage part of the head-exact reading is a convergent series

At a finite head `H`, a stage of `m` draws from a probability law `Q` adds
`m Σ_τ ∫_0^{Q(τ)} ℛ′_τ` to the head-exact total (`Ramp.headExactTotal_cons`), `ℛ′_τ` the
per-derivation gradient `Ramp.headExactGradient`. The series is a real `tsum`, which reads `0` on
a family that is not summable. This file proves that the family is summable over every profile of
probability laws, at every head and every number of draws, and states the stage formula and the
run-consistency inequality of the head-exact reading with that summability beside them.

## Main results

* `Ramp.summable_integral_headExactGradient` — over a profile of probability laws `p`, against a
  probability law `Q` on a countable type with measurable singletons, at every finite head and
  every `m`, the family `τ ↦ ∫_0^{Q(τ)} ℛ′_τ` is summable.
* `Ramp.headExactTotal_cons_convexOn_integral_and_summable` — at a fixed finite head: the stage
  part is summable and a stage adds `m` times its sum to the head-exact total; every
  `q ↦ ∫_0^q ℛ′_τ` is convex on `[0, 1]` over masses at most one.
* `Ramp.headExactTotal_stageReadHead_succ_le_and_summable` — at the heads read by consecutive stages
  (`Ramp.stageReadHead`) of a run whose laws, the next candidate's among them, are probability laws:
  the head-exact total at the next stage's head is at most the total at the present stage's head,
  and the next stage's part is a summable family with a nonnegative sum.

## Modeling decisions

* **Summability is stated, not assumed.** The sums are real `tsum`s; each is stated summable
  beside the value it is read at, so no statement here holds by the value `0` of a divergent
  series.
* **The route.** On the head the gradient is the exact measure's and off it the collision
  measure's; the two families are summable (`Ramp.summable_integral_exactGradient`,
  `Ramp.summable_integral_collisionGradient`) and the head splits the index.
* **Laws read as given.** Every law here is an input; nothing in this file produces or edits a
  law.

## Scope

The statements hold over probability laws on a countable type with measurable singletons; no
statement is made for other measures. The run-consistency statement is an inequality, not an
equality. The head is a fixed finite set in the stage formula; a head built along the stages is
read only through `Ramp.stageReadHead`.

## Tags

head-exact reading, stage part, summable series, per-derivation gradient
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Ramp

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  [DecidableEq T]

/-- **The stage part is a convergent series**: over a profile of probability laws `p` and against a
probability law `Q`, at a finite head `H` and every number of draws `m`, the family
`τ ↦ ∫_0^{Q(τ)} ℛ′_τ` of the head-exact per-derivation gradient at the mass profile of `p` is
summable. -/
theorem summable_integral_headExactGradient (H : Finset T) {p : Multiset (Measure T × ℕ)}
    (hp : IsLawProfile p) (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      headExactGradient H τ (massProfile p τ) m u := by
  have h1 := summable_integral_exactGradient (fun τ => massProfile p τ) m Q
  have h2 := summable_integral_collisionGradient hp m Q
  refine ((h1.indicator (H : Set T)).add (h2.indicator (H : Set T)ᶜ)).congr fun τ => ?_
  by_cases hτ : τ ∈ H <;> simp [headExactGradient, hτ, Set.indicator]

/-- **The separable convex form, with its series summable.** At a fixed finite head: over a profile
of probability laws `p`, against a probability law `Q`, the stage part `τ ↦ ∫_0^{Q(τ)} ℛ′_τ` is
summable and a stage of `m` draws from `Q` adds `m` times its sum to the head-exact total; over
masses at most one, every `q ↦ ∫_0^q ℛ′_τ` is convex on `[0, 1]`. The integrand `ℛ′_τ` is the
head-exact per-derivation gradient. -/
theorem headExactTotal_cons_convexOn_integral_and_summable (H : Finset T) :
    (∀ (p : Multiset (Measure T × ℕ)), IsLawProfile p →
      ∀ (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ),
        (Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal,
          headExactGradient H τ (massProfile p τ) m u) ∧
        headExactTotal H ((Q, m) ::ₘ p) =
          headExactTotal H p + m * ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal,
            headExactGradient H τ (massProfile p τ) m u) ∧
    ∀ (τ : T) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ), IsMassProfile h →
      ConvexOn ℝ (Set.Icc 0 1) fun q : ℝ => ∫ u in (0 : ℝ)..q, headExactGradient H τ h m u :=
  ⟨fun _ hp Q _ m => ⟨summable_integral_headExactGradient H hp Q m, headExactTotal_cons H hp Q m⟩,
    fun τ _ m hh => convexOn_integral_headExactGradient H τ hh m⟩

/-- **Run consistency at the read heads, with the stage part summable.** Stage `j` read its law `μ`
(`μ ∈ reads j`) at `stageReadHead reads N j μ`, against a history `F` whose stages draw from
probability laws, and its run through the checkpoint has the profile of `F.extend μ n`. At the head
`stageReadHead reads N (j + 1) Q` of a next candidate `Q`, the head-exact total of that run is at
most its total at stage `j`'s head; and the next stage's part `τ ↦ ∫_0^{Q(τ)} ℛ′_τ` at that head is
summable with a nonnegative sum. Here `μ` and `Q` are probability laws, `n` is the number of draws
of the stage `j`, `reads j` is the finite set of laws the stage `j` read, `N` gives the checkpoints,
and `ℛ′_τ` is the head-exact per-derivation gradient of a stage of `m` draws. -/
theorem headExactTotal_stageReadHead_succ_le_and_summable (reads : ℕ → Finset (Measure T))
    (N : ℕ → ℕ) (j : ℕ) {κ : Type*} (F : Occupancy.DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (μ : Measure T) [IsProbabilityMeasure μ] (n : ℕ) (hμ : μ ∈ reads j)
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    headExactTotal (stageReadHead reads N (j + 1) Q) (F.extend μ n).lawProfile ≤
      headExactTotal (stageReadHead reads N j μ) (F.extend μ n).lawProfile ∧
    (Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      headExactGradient (stageReadHead reads N (j + 1) Q) τ
        (massProfile (F.extend μ n).lawProfile τ) m u) ∧
    0 ≤ ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      headExactGradient (stageReadHead reads N (j + 1) Q) τ
        (massProfile (F.extend μ n).lawProfile τ) m u :=
  ⟨headExactTotal_antitone (isLawProfile_lawProfile_extend hF μ n)
      ((stageReadHead_subset_cumulativeHead_succ reads N j hμ).trans
        (cumulativeHead_subset_stageReadHead reads N (j + 1) Q)),
    summable_integral_headExactGradient _ (isLawProfile_lawProfile_extend hF μ n) Q m,
    tsum_integral_headExactGradient_nonneg _ (isLawProfile_lawProfile_extend hF μ n) Q m⟩

end Ramp

end PricedGrammars
