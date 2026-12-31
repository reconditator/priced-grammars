/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.Solver.BracketVisitation
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Solver.BracketRowsUnconditional
import PricedGrammars.Solver.BracketVisitationLimit

/-!
# The exchange rate and the code length under a bracket

A bracket of the solved charge encloses the rows of the pricing output and the visits, and so the
cross expected charge of any function on the productions. At the code-length charge `1 − ln Q′(p |
R)` of a second law `Q′` this is the expected size plus the code length of the output in the code
of `Q′`, enclosed by the same two ends. The exchange rate between two charges is a quotient of two
cross expected charges, so it lies between the quotients of the opposite ends. Along brackets that
close, every one of these ends tends to the true value.

## Main results

* `Skeleton.PricedGrammar.tendsto_expectedChargeEnds` — along closing brackets both ends of the
  enclosure of a cross expected charge tend to it.
* `Skeleton.PricedGrammar.codeLength_mem_ends`, `Skeleton.PricedGrammar.tendsto_codeLengthEnds` —
  the expected charge at the code-length charge of a second law is enclosed, and the enclosure
  closes.
* `Skeleton.PricedGrammar.exchangeRate_mem_ends`, `Skeleton.PricedGrammar.tendsto_exchangeRateEnds`
  — the exchange rate is enclosed, and the enclosure closes.
* The same five statements in the namespace `Skeleton.CutPricing`, at the drawn rows of a cut
  pricing under a bracket of the cut solve.

## Modeling decisions

* `Skeleton.chargeEndLo`, `Skeleton.chargeEndHi` are the two ends computed from row bounds
  `lo ≤ Q ≤ hi`: the visits read at the two bounds, and the row mean of `B` read with the positive
  part of `B` at one bound and the negative part at the other.
* The code length in the code of a law `Q′` is read through `Skeleton.codeLengthCharge Q′`, the
  charge `1 − ln Q′(p | R)`: its expected charge is the expected size plus the code length, which at
  a strictly positive `Q′` is the entropy plus the divergence to `Q′`
  (`Skeleton.expectedCharge_codeLengthCharge_eq`). The code length alone is the case `B = −ln Q′` of
  the cross expected charge.
* The enclosures at one bracket assume a checked vector for the upper rows, as the enclosure of the
  visits does. The upper end of the exchange rate assumes that the lower end of its denominator is
  positive. Along closing brackets a checked vector exists eventually
  (`Skeleton.PricedGrammar.bracket_enclosures_close`) and that lower end is eventually positive
  (`Skeleton.PricedGrammar.tendsto_exchangeRateEnds`).

## Scope

* A finite skeleton; the exchange rate `xr_{A→B}` has a positive charge `A`, and at one bracket a
  positive charge `B`; along closing brackets `B` is any real function on the productions, and the
  second law of a code length is given exactly. How fast the ends close is not stated.

## Tags

bracket, enclosure, exchange rate, code length, cross expected charge
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The lower end of the enclosure of a cross expected charge**, that of a real function `B` on
the productions, from row bounds `lo ≤ hi`: the visits from `s` enclosed by those read at `lo` and
at `hi`, the row mean of `B` bounded below by `Σ_p (lo·B⁺ − hi·B⁻)`. -/
noncomputable def chargeEndLo (lo hi : G.ProdFun) (s : V) (B : G.ProdFun) : ℝ :=
  encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
    fun R => ∑ p : G.Production R, (lo R p * max (B R p) 0 - hi R p * max (-B R p) 0)

/-- **The upper end of the enclosure of a cross expected charge**, that of a real function `B` on
the productions, from row bounds `lo ≤ hi`: the visits from `s` enclosed by those read at `lo` and
at `hi`, the row mean of `B` bounded above by `Σ_p (hi·B⁺ − lo·B⁻)`. -/
noncomputable def chargeEndHi (lo hi : G.ProdFun) (s : V) (B : G.ProdFun) : ℝ :=
  encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
    fun R => ∑ p : G.Production R, (hi R p * max (B R p) 0 - lo R p * max (-B R p) 0)

/-- **A quotient of two enclosed positive numbers**: if `0 < a`, `0 ≤ b`, `a ≤ ahi` and
`blo ≤ b ≤ bhi`, then `blo/ahi ≤ b/a`, and `b/a ≤ bhi/alo` for every `alo` with `0 < alo ≤ a`. -/
theorem div_mem_ends {a b alo ahi blo bhi : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h1 : alo ≤ a)
    (h2 : a ≤ ahi) (h3 : blo ≤ b) (h4 : b ≤ bhi) :
    blo / ahi ≤ b / a ∧ (0 < alo → b / a ≤ bhi / alo) :=
  ⟨(div_le_div_of_nonneg_right h3 (ha.le.trans h2)).trans (div_le_div_of_nonneg_left hb ha h2),
    fun h => div_le_div₀ (hb.trans h4) h4 h h1⟩

namespace PricedGrammar

variable (P : G.PricedGrammar) (s : V)

/-- **The enclosure of a cross expected charge closes.** Along any brackets whose two ends come
together, the two ends of the enclosure of the expected `B`-charge of the pricing output tend to it,
for every real function `B` on the productions. Here a bracket pairs a subsolution with a
supersolution of the charged operator at the grammar's charge and shares. -/
theorem tendsto_expectedChargeEnds (B : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B) l
        (𝓝 (G.expectedCharge B P.output s)) ∧
      Tendsto (fun i => chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B) l
        (𝓝 (G.expectedCharge B P.output s)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Filter.filter_eq_bot_of_isEmpty l]
    exact ⟨tendsto_bot, tendsto_bot⟩
  have h := (expectedCharge_bracket_rows_total P s B _ _ (hΓl i₀) (hΓh i₀) l Γl Γh hΓl hΓh
    hclose).2.2
  have h' := (P.bracket_enclosures_close s hΓl hΓh hclose (fun R => (h R).1)
    fun R => (h R).2).2.2.2
  rw [LawVisitation.expectedCharge_eq_sum_visits_pricedAvg P.output_isProperLaw
    P.isSubcriticalLaw_output]
  exact h'

/-- **The code length under a bracket.** Given a checked vector for the upper rows of a bracket, the
expected charge of the pricing output at the code-length charge of any rows `Q'`, the expected size
plus the code length in the code of `Q'`, lies between the two ends computed from the bracket. Here
a bracket pairs a subsolution with a supersolution of the charged operator at the grammar's charge
and shares, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean
matrix of the upper rows. -/
theorem codeLength_mem_ends (Q' : G.ProdFun) {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s (G.codeLengthCharge Q') ≤
        G.expectedCharge (G.codeLengthCharge Q') P.output s ∧
      G.expectedCharge (G.codeLengthCharge Q') P.output s ≤
        chargeEndHi (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s (G.codeLengthCharge Q') :=
  (expectedCharge_bracket_rows_total P s (G.codeLengthCharge Q') Γlo Γhi hlo hhi (⊥ : Filter ℕ)
    (fun _ => Γlo) (fun _ => Γhi) (fun _ => hlo) (fun _ => hhi) tendsto_bot).2.1 z ϑ hz hϑ hcert

/-- **The enclosure of the code length closes** along any brackets whose two ends come together:
both ends of the enclosure of the expected charge of the pricing output at the code-length charge of
any rows `Q'` tend to it. Here a bracket pairs a subsolution with a supersolution of the charged
operator at the grammar's charge and shares. -/
theorem tendsto_codeLengthEnds (Q' : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') P.output s)) ∧
      Tendsto (fun i => chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') P.output s)) :=
  tendsto_expectedChargeEnds P s _ l Γl Γh hΓl hΓh hclose

/-- **The exchange rate under a bracket.** Given a checked vector for the upper rows of a bracket,
the exchange rate `xr_{A→B}` of the pricing output between two positive charges is at least the
lower end at `B` over the upper end at `A`; where the lower end at `A` is positive, it is at most
the upper end at `B` over the lower end at `A`. Here a bracket pairs a subsolution with a
supersolution of the charged operator at the grammar's charge and shares, and a checked vector is a
`z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix of the upper rows. -/
theorem exchangeRate_mem_ends {A B : G.ProdFun} (hA : G.IsPositiveCharge A)
    (hB : G.IsPositiveCharge B) {Γlo Γhi : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s B /
        chargeEndHi (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s A ≤ G.exchangeRate P.output A B s ∧
      (0 < chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s A →
        G.exchangeRate P.output A B s ≤ chargeEndHi (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s B /
          chargeEndLo (P.rowLo Γlo Γhi) (P.rowHi Γlo Γhi) s A) := by
  have h := fun C : G.ProdFun => (expectedCharge_bracket_rows_total P s C Γlo Γhi hlo hhi
    (⊥ : Filter ℕ) (fun _ => Γlo) (fun _ => Γhi) (fun _ => hlo) (fun _ => hhi)
    tendsto_bot).2.1 z ϑ hz hϑ hcert
  have hpos := fun (C : G.ProdFun) (hC : G.IsPositiveCharge C) =>
    ChargedChartBijection.expectedCharge_pos hC P.output_isProperLaw P.isSubcriticalLaw_output s
  exact div_mem_ends (hpos A hA) (hpos B hB).le (h A).1 (h A).2 (h B).1 (h B).2

/-- **The enclosure of the exchange rate closes.** Along any brackets whose two ends come together,
for a positive charge `A` and any real function `B` on the productions: the lower end at `A` is
eventually positive, and both ends of the enclosure of the exchange rate `xr_{A→B}` of the pricing
output tend to it. Here a bracket pairs a subsolution with a supersolution of the charged operator
at the grammar's charge and shares. -/
theorem tendsto_exchangeRateEnds {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s A) ∧
      Tendsto (fun i => chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B /
          chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate P.output A B s)) ∧
      Tendsto (fun i => chargeEndHi (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s B /
          chargeEndLo (P.rowLo (Γl i) (Γh i)) (P.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate P.output A B s)) := by
  have hpos := ChargedChartBijection.expectedCharge_pos hA P.output_isProperLaw
    P.isSubcriticalLaw_output s
  obtain ⟨a1, a2⟩ := tendsto_expectedChargeEnds P s A l Γl Γh hΓl hΓh hclose
  obtain ⟨b1, b2⟩ := tendsto_expectedChargeEnds P s B l Γl Γh hΓl hΓh hclose
  exact ⟨a1.eventually (lt_mem_nhds hpos), b1.div a2 hpos.ne', b2.div a1 hpos.ne'⟩

end PricedGrammar

namespace CutPricing

variable (cp : G.CutPricing) (s : V)

/-- **The enclosure of a cross expected charge closes.** Along any brackets of the cut solve whose
two ends come together, the two ends of the enclosure of the expected `B`-charge of the drawn rows
of a cut pricing tend to it, for every real function `B` on the productions. Here a bracket of the
cut solve pairs a subsolution with a supersolution of the cut skeleton's charged operator at the cut
pricing's charge and shares. -/
theorem tendsto_expectedChargeEnds (B : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s B) l
        (𝓝 (G.expectedCharge B cp.drawnRows s)) ∧
      Tendsto (fun i => chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i))
        s B) l
        (𝓝 (G.expectedCharge B cp.drawnRows s)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Filter.filter_eq_bot_of_isEmpty l]
    exact ⟨tendsto_bot, tendsto_bot⟩
  have h := (expectedCharge_bracket_rows_total cp s B _ _ (hΓl i₀) (hΓh i₀) l Γl Γh hΓl hΓh
    hclose).2.2
  have h' := (cp.bracket_enclosures_close s hΓl hΓh hclose
    (φ := fun R => G.pricedAvg cp.drawnRows R (B R))
    (φlo := fun i R => ∑ p : G.Production R, (cp.rowLo (Γl i) (Γh i) R p * max (B R p) 0 -
      cp.rowHi (Γl i) (Γh i) R p * max (-B R p) 0))
    (φhi := fun i R => ∑ p : G.Production R, (cp.rowHi (Γl i) (Γh i) R p * max (B R p) 0 -
      cp.rowLo (Γl i) (Γh i) R p * max (-B R p) 0)) (fun R => (h R).1)
    fun R => (h R).2).2.2.2
  have he := LawVisitation.expectedCharge_eq_sum_visits_pricedAvg cp.drawnRows_isProperLaw
    cp.isSubcriticalLaw_drawnRows B s
  rw [he]
  exact h'

/-- **The code length under a bracket.** Given a checked vector for the upper rows of a bracket of
the cut solve, the expected charge of the drawn rows of a cut pricing at the code-length charge of
any rows `Q'`, the expected size plus the code length in the code of `Q'`, lies between the two ends
computed from the bracket. Here a bracket of the cut solve pairs a subsolution with a supersolution
of the cut skeleton's charged operator at the cut pricing's charge and shares, and a checked vector
is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix of the upper rows on `G`. -/
theorem codeLength_mem_ends (Q' : G.ProdFun) {Γlo Γhi : V → ℝ}
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s (G.codeLengthCharge Q') ≤
        G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s ∧
      G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s ≤
        chargeEndHi (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s (G.codeLengthCharge Q') :=
  (expectedCharge_bracket_rows_total cp s (G.codeLengthCharge Q') Γlo Γhi hlo hhi (⊥ : Filter ℕ)
    (fun _ => Γlo) (fun _ => Γhi) (fun _ => hlo) (fun _ => hhi) tendsto_bot).2.1 z ϑ hz hϑ hcert

/-- **The enclosure of the code length closes** along any brackets of the cut solve whose two ends
come together: both ends of the enclosure of the expected charge of the drawn rows of a cut pricing
at the code-length charge of any rows `Q'` tend to it. Here a bracket of the cut solve pairs a
subsolution with a supersolution of the cut skeleton's charged operator at the cut pricing's charge
and shares. -/
theorem tendsto_codeLengthEnds (Q' : G.ProdFun) {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    Tendsto (fun i => chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s)) ∧
      Tendsto (fun i => chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s
        (G.codeLengthCharge Q')) l (𝓝 (G.expectedCharge (G.codeLengthCharge Q') cp.drawnRows s)) :=
  tendsto_expectedChargeEnds cp s _ l Γl Γh hΓl hΓh hclose

/-- **The exchange rate under a bracket.** Given a checked vector for the upper rows of a bracket of
the cut solve, the exchange rate `xr_{A→B}` of the drawn rows of a cut pricing between two positive
charges is at least the lower end at `B` over the upper end at `A`; where the lower end at `A` is
positive, it is at most the upper end at `B` over the lower end at `A`. Here a bracket of the cut
solve pairs a subsolution with a supersolution of the cut skeleton's charged operator at the cut
pricing's charge and shares, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`,
`M̄` the mean matrix of the upper rows on `G`. -/
theorem exchangeRate_mem_ends {A B : G.ProdFun} (hA : G.IsPositiveCharge A)
    (hB : G.IsPositiveCharge B) {Γlo Γhi : V → ℝ}
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (hcert : ∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) :
    chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s B /
        chargeEndHi (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s A ≤
          G.exchangeRate cp.drawnRows A B s ∧
      (0 < chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s A →
        G.exchangeRate cp.drawnRows A B s ≤
          chargeEndHi (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s B /
          chargeEndLo (G := G) (cp.rowLo Γlo Γhi) (cp.rowHi Γlo Γhi) s A) := by
  have h := fun C : G.ProdFun => (expectedCharge_bracket_rows_total cp s C Γlo Γhi hlo hhi
    (⊥ : Filter ℕ) (fun _ => Γlo) (fun _ => Γhi) (fun _ => hlo) (fun _ => hhi)
    tendsto_bot).2.1 z ϑ hz hϑ hcert
  have hpos := fun (C : G.ProdFun) (hC : G.IsPositiveCharge C) =>
    ChargedChartBijection.expectedCharge_pos hC cp.output_isProperLaw
      cp.isSubcriticalLaw_drawnRows s
  exact div_mem_ends (hpos A hA) (hpos B hB).le (h A).1 (h A).2 (h B).1 (h B).2

/-- **The enclosure of the exchange rate closes.** Along any brackets of the cut solve whose two
ends come together, for a positive charge `A` and any real function `B` on the productions: the
lower end at `A` is eventually positive, and both ends of the enclosure of the exchange rate
`xr_{A→B}` of the drawn rows of a cut pricing tend to it. Here a bracket of the cut solve pairs a
subsolution with a supersolution of the cut skeleton's charged operator at the cut pricing's charge
and shares. -/
theorem tendsto_exchangeRateEnds {A : G.ProdFun} (hA : G.IsPositiveCharge A) (B : G.ProdFun)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s A) ∧
      Tendsto (fun i => chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s B /
          chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate cp.drawnRows A B s)) ∧
      Tendsto (fun i => chargeEndHi (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s B /
          chargeEndLo (G := G) (cp.rowLo (Γl i) (Γh i)) (cp.rowHi (Γl i) (Γh i)) s A) l
        (𝓝 (G.exchangeRate cp.drawnRows A B s)) := by
  have hpos := ChargedChartBijection.expectedCharge_pos hA cp.output_isProperLaw
    cp.isSubcriticalLaw_drawnRows s
  obtain ⟨a1, a2⟩ := tendsto_expectedChargeEnds cp s A l Γl Γh hΓl hΓh hclose
  obtain ⟨b1, b2⟩ := tendsto_expectedChargeEnds cp s B l Γl Γh hΓl hΓh hclose
  exact ⟨a1.eventually (lt_mem_nhds hpos), b1.div a2 hpos.ne', b2.div a1 hpos.ne'⟩

end CutPricing

end Skeleton

end PricedGrammars
