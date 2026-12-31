/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PricedGrammars.Countable.Shares
public import PricedGrammars.Countable.StayRow

/-!
# The Diversity export equation at an all-exit rule, with countably many productions

An *export vector* `pool` assigns every rule a value in `[0, ∞]`; the *below* of a production is
`below(p) = Π_S pool(S)^{c_p(S)}`. At an *all-exit* rule `R` (no production references a rule of
`R`'s component) the Diversity pricing at `pool` charges each production `1/below(p)`, its row
at shares `m` is `P(p|R) = m_p·below(p)/N_walk(R)` with the *walk count*
`N_walk(R) = Σ_p m_p·below(p)`, and the export equation of the Diversity family at `R` reads
`pool(R) = N_walk(R)·exp(Σ_p P(p|R)·(−ln m_p))`. This module states that equation at rules
with countably many productions, with values in `[0, ∞]`, and reads it at the unit shares and at a
terminal rule.

## Main definitions

* `CountableSkeleton.IsAllExit` — every production of the rule is an exit.
* `CountableSkeleton.exportBelow` — `below(p) = Π_S pool(S)^{c_p(S)}`.
* `CountableSkeleton.walkCount` — `N_walk(R) = Σ_p m_p·below(p)`.
* `CountableSkeleton.exportRows` — `P(p|R) = m_p·below(p)/N_walk(R)`.
* `CountableSkeleton.allExitExport` — the right side `N_walk(R)·exp(Σ_p P(p|R)·(−ln m_p))`.
* `CountableSkeleton.SolvesAllExitExport` — `pool` satisfies the export equation at every
  all-exit rule.

## Main results

* `CountableSkeleton.allExitExport_one` — at the unit shares the export equation reads
  `pool(R) = N_walk(R) = Σ_p Π_S pool(S)^{c_p(S)}`.
* `CountableSkeleton.allExitExport_of_isTerminal` — at a terminal rule and shares summing to one
  there, the right side is `exp H(m_R)`, `H` the entropy of the row in `[0, ∞]`.
* `CountableSkeleton.allExitExport_eq_top_iff_of_isTerminal` — it is infinite exactly at
  infinite entropy.

## Modeling decisions

* **Values in `[0, ∞]`.** The export vector, the walk count and the right side live in `ℝ≥0∞`;
  the exponential is `EReal.exp` of the nonnegative exponent, so an infinite exponent gives `∞`.
* **Shares at most one.** The share term `−ln m_p` is `ENNReal.ofReal (−ln m_p)`, which is `−ln m_p`
  exactly when `0 < m_p ≤ 1` — at a share profile (shares summing to one) and at the unit shares,
  the two share vectors read here; at a share that is zero or above one it reads zero (the profile
  coordinates of a rule with finitely many productions, `sp = m/n_R`, give the same equation with
  every share at most one).
* **All-exit rules only.** The equation is stated where the pricing of a production reads only
  rules outside the component; at a rule of a cyclic component the export is read from the
  component's own solve and is not stated here.

## Scope

The equation is stated, not solved: no existence or uniqueness of a solution is claimed, and the
export vector is not related here to the diversity of a law (the entropy of its derivations).

## Tags

countable skeleton, Diversity, export vector, walk count, all-exit rule, entropy
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **An all-exit rule**: every production of `R` is an exit (references no rule of `R`'s
component). -/
def IsAllExit (R : V) : Prop := ∀ p : G.Production R, G.IsExit p

/-- **The below of a production** at an export vector: `below(p) = Π_S pool(S)^{c_p(S)}`, the
empty product one at a terminal production. -/
def exportBelow (pool : V → ℝ≥0∞) {R : V} (p : G.Production R) : ℝ≥0∞ :=
  (G.mult R p).prod fun S n => pool S ^ n

/-- **The walk count** `N_walk(R) = Σ_p m_p·below(p)` at shares `m` and an export vector. -/
def walkCount (m : ∀ R, G.Production R → ℝ≥0∞) (pool : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, m R p * G.exportBelow pool p

/-- **The row of the Diversity pricing at an all-exit rule**: `P(p|R) = m_p·below(p)/N_walk(R)`. It
is `0` where the walk count is `0` or `∞`.
-/
def exportRows (m : ∀ R, G.Production R → ℝ≥0∞) (pool : V → ℝ≥0∞) (R : V)
    (p : G.Production R) : ℝ≥0∞ :=
  m R p * G.exportBelow pool p / G.walkCount m pool R

/-- **The right side of the export equation at an all-exit rule**:
`N_walk(R)·exp(Σ_p P(p|R)·(−ln m_p))`, in `[0, ∞]`. JUNK VALUES: `−ln m_p` reads `0` at a share that
is `0`, `∞` or above one; a share profile has none. -/
def allExitExport (m : ∀ R, G.Production R → ℝ≥0∞) (pool : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  G.walkCount m pool R *
    EReal.exp ((∑' p, G.exportRows m pool R p * ENNReal.ofReal (-Real.log (m R p).toReal) :
      ℝ≥0∞) : EReal)

/-- **The export equation at every all-exit rule**: `pool(R)` is the right side at every all-exit
rule `R`. -/
def SolvesAllExitExport (m : ∀ R, G.Production R → ℝ≥0∞) (pool : V → ℝ≥0∞) : Prop :=
  ∀ R, G.IsAllExit R → pool R = G.allExitExport m pool R

variable {G}

/-- The below of a terminal production is one. -/
theorem exportBelow_of_isTerminal (pool : V → ℝ≥0∞) {R : V} {p : G.Production R}
    (hp : G.IsTerminal p) : G.exportBelow pool p = 1 := by
  rw [exportBelow, show G.mult R p = 0 from hp, Finsupp.prod_zero_index]

/-- **At the unit shares the export equation reads `pool(R) = Σ_p Π_S pool(S)^{c_p(S)}`**: the
share term vanishes. -/
theorem allExitExport_one (pool : V → ℝ≥0∞) (R : V) :
    G.allExitExport (fun _ _ => 1) pool R = ∑' p : G.Production R, G.exportBelow pool p := by
  simp [allExitExport, walkCount]

/-- A terminal production is an exit. -/
theorem isExit_of_isTerminal {R : V} {p : G.Production R} (hp : G.IsTerminal p) : G.IsExit p :=
  fun ⟨S, hS, _⟩ => hS (by rw [show G.mult R p = 0 from hp, Finsupp.coe_zero, Pi.zero_apply])

/-- **At a terminal rule the export equation reads `pool(R) = exp H(m_R)`**: with every production
of `R` terminal and shares summing to one at `R`, the right side is the exponential of the row's
entropy `H(m_R) = Σ_p −m_p ln m_p ∈ [0, ∞]`, whatever the export vector. -/
theorem allExitExport_of_isTerminal (m : ∀ R, G.Production R → ℝ≥0∞) (pool : V → ℝ≥0∞) {R : V}
    (hT : ∀ p : G.Production R, G.IsTerminal p) (hm : G.shareScale m R = 1) :
    G.allExitExport m pool R =
      EReal.exp ((∑' p, ENNReal.ofReal (Real.negMulLog (m R p).toReal) : ℝ≥0∞) : EReal) := by
  have hw : G.walkCount m pool R = 1 := by
    simp only [walkCount, exportBelow_of_isTerminal pool (hT _), mul_one]
    exact hm
  have hle : ∀ p, m R p ≤ 1 := fun p => hm ▸ ENNReal.le_tsum p
  rw [allExitExport, hw, one_mul]
  refine congrArg (fun t : ℝ≥0∞ => EReal.exp (t : EReal)) (tsum_congr fun p => ?_)
  rw [exportRows, exportBelow_of_isTerminal pool (hT p), mul_one, hw, div_one,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle p)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    Real.negMulLog, neg_mul, mul_neg]

/-- **At a terminal rule the right side of the export equation is infinite exactly at infinite
entropy** (shares summing to one at the rule). -/
theorem allExitExport_eq_top_iff_of_isTerminal (m : ∀ R, G.Production R → ℝ≥0∞)
    (pool : V → ℝ≥0∞) {R : V} (hT : ∀ p : G.Production R, G.IsTerminal p)
    (hm : G.shareScale m R = 1) :
    G.allExitExport m pool R = ⊤ ↔
      ∑' p, ENNReal.ofReal (Real.negMulLog (m R p).toReal) = ⊤ := by
  rw [allExitExport_of_isTerminal m pool hT hm]
  constructor
  · intro h
    by_contra hne
    lift (∑' p, ENNReal.ofReal (Real.negMulLog (m R p).toReal)) to NNReal using hne with t
    simp at h
  · intro h
    rw [h]
    exact EReal.exp_top

end CountableSkeleton

end PricedGrammars

end
