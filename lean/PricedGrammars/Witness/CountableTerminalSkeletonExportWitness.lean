/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DiversityExport
public import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness

/-!
# The Diversity export at a terminal rule: `exp H`, infinite on the heavy terminal rule

At an all-exit rule whose productions are all terminal, with shares summing to one, the right side
of the Diversity export equation is `exp H(m_R)`, the exponential of the row's entropy, whatever
the export vector, and it is infinite exactly at infinite entropy. On the one-rule terminal rule
`R → a_1 | a_2 | …` at the shares equal to the heavy law `lawA`, `Q(a_k) ∝ 1/((k+1) ln²(k+1))`,
the entropy is infinite, so the right side is `+∞` at every export vector.

## Main results

* `CountableSkeleton.HeavyTerminalProductionsWitness.allExitExport_lawA_eq_top` — on the terminal
  rule at the shares `lawA`, the right side of the export equation is `⊤` at every export vector.
* `CountableSkeleton.HeavyTerminalProductionsWitness.terminalSkeleton_export` — the statement whole:
  the general terminal-row identity `exp H` and its infinite case, and the witness.

## Modeling decisions

* The entropy is `Σ_p ofReal(negMulLog m_p)` in `[0, ∞]`, as in
  `CountableSkeleton.allExitExport_of_isTerminal`; the shares of the witness are the rows of
  `lawA`, a share vector summing to one.

## Scope

A witness: one rule with infinitely many terminal productions at one share vector; the general
identity is the packaging of `CountableSkeleton.allExitExport_of_isTerminal` and
`CountableSkeleton.allExitExport_eq_top_iff_of_isTerminal`.

## Tags

witness, Diversity export, terminal rule, entropy, infinitely many productions
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-- **On the heavy terminal rule the export equation's right side is infinite**: at the shares equal
to `lawA` (infinite entropy) the right side of the Diversity export equation at the one rule is `⊤`
at every export vector. -/
theorem allExitExport_lawA_eq_top (pool : Unit → ℝ≥0∞) :
    terminalSkeleton.allExitExport lawA.rows pool () = ⊤ := by
  rw [allExitExport_eq_top_iff_of_isTerminal lawA.rows pool (fun _ => rfl) (lawA.tsum_rows ())]
  by_contra h
  have hmass : ∀ j, 0 ≤ bertrandMass 1 2 j ∧ bertrandMass 1 2 j ≤ 1 := fun j =>
    ⟨div_nonneg (bertrandWeight_pos 1 2 j).le (tsum_bertrandWeight_pos
        (Or.inr ⟨rfl, by norm_num⟩)).le,
      by
        have hs := hasSum_bertrandMass (a := 1) (b := 2) (Or.inr ⟨rfl, by norm_num⟩)
        exact (le_hasSum hs j fun i _ => div_nonneg (bertrandWeight_pos 1 2 i).le
          (tsum_bertrandWeight_pos (Or.inr ⟨rfl, by norm_num⟩)).le)⟩
  have hrows : ∀ j, (lawA.rows () j).toReal = bertrandMass 1 2 j := fun j => by
    change (ENNReal.ofReal (bertrandMass 1 2 j)).toReal = _
    exact ENNReal.toReal_ofReal (hmass j).1
  simp_rw [hrows] at h
  exact not_summable_negMulLog_lawA ((tsum_ofReal_ne_top_iff fun j =>
    Real.negMulLog_nonneg (hmass j).1 (hmass j).2).mp h)

/-- **The Diversity export at a terminal rule** (the statement whole): at every rule whose
productions are all terminal, with shares summing to one, the right side of the export equation is
`exp H(m_R)` and is infinite exactly at infinite entropy; on the heavy terminal rule at the shares
`lawA` it is infinite at every export vector. -/
theorem terminalSkeleton_export :
    (∀ {V : Type u} (G : CountableSkeleton V) (m : ∀ R, G.Production R → ℝ≥0∞) (pool : V → ℝ≥0∞)
        (R : V), (∀ p : G.Production R, G.IsTerminal p) → G.shareScale m R = 1 →
      G.allExitExport m pool R =
          EReal.exp ((∑' p, ENNReal.ofReal (Real.negMulLog (m R p).toReal) : ℝ≥0∞) : EReal) ∧
        (G.allExitExport m pool R = ⊤ ↔
          ∑' p, ENNReal.ofReal (Real.negMulLog (m R p).toReal) = ⊤)) ∧
    ∀ pool : Unit → ℝ≥0∞, terminalSkeleton.allExitExport lawA.rows pool () = ⊤ :=
  ⟨fun _ m pool _ hT hm => ⟨allExitExport_of_isTerminal m pool hT hm,
      allExitExport_eq_top_iff_of_isTerminal m pool hT hm⟩,
    allExitExport_lawA_eq_top⟩

end HeavyTerminalProductionsWitness

end CountableSkeleton

end PricedGrammars

end
