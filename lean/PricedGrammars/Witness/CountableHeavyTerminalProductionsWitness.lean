/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PricedGrammars.Countable.Census
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import PricedGrammars.Classical.Analysis.BertrandSeriesCriterion
import PricedGrammars.Countable.WalkSkeleton
import PricedGrammars.Witness.CountableFiniteRuleWitness

/-!
# Heavy terminal productions: the discovery exponent at one and at one half

On the one-rule skeleton `R → a_1 | a_2 | …` with every production terminal
(`CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`, whose production `j` is `a_{j+1}`), a
law is a probability vector on the productions, and at the unit charge each law is its own
pricing output at the share profile equal to it (the solved charge is one). Its mean matrix is
zero, so it is safe whenever it is strictly positive. Its derivations are the single nodes, so its
powered sums are `Y_β = Σ_k Q(a_k)^β`. Two laws with logarithmically corrected tails:

* `lawA`, `Q(a_k) ∝ 1/((k+1) ln²(k+1))`: `Y_β = ∞` for every `β < 1` and `Y_1 = 1`, so the
  discovery exponent and the critical order are `1` at a safe law; its entropy is infinite.
* `lawB`, `Q(a_k) ∝ 1/((k+1)² ln⁴(k+1))`: `Y_β < ∞` exactly for `β ≥ 1/2`, so the discovery
  exponent and the critical order are `1/2` and the powered sum at the exponent is finite; the
  escort at order `1/2` is `lawA`, a proper safe law with zero mean matrix.

Both rest on Bertrand's criterion (`Real.summable_one_div_rpow_mul_log_rpow_iff`), through the
family `bertrandLaw a b`, `Q(a_k) ∝ 1/((k+1)^a ln^b(k+1))`, whose powered sum at `β > 0` is finite
exactly when `1 < aβ` or `aβ = 1 < bβ`.

## Main definitions

* `CountableSkeleton.HeavyTerminalProductionsWitness.bertrandWeight`,
  `CountableSkeleton.HeavyTerminalProductionsWitness.bertrandLaw` — the weights `1/((k+1)^a
  ln^b(k+1))` and the law proportional to them.
* `CountableSkeleton.HeavyTerminalProductionsWitness.lawA`,
  `CountableSkeleton.HeavyTerminalProductionsWitness.lawB` — the two laws.

## Main results

All names are in the witness namespace
`PricedGrammars.CountableSkeleton.HeavyTerminalProductionsWitness`.

* `poweredSum_of_isTerminal`, `derivationEquivOfIsTerminal` — on any one-rule skeleton whose
  productions are all terminal, the derivations are the productions and `Y_β = Σ_p P(p)^β`; any
  row function.
* `pricingOutput_of_isTerminal`, `meanMatrix_of_isTerminal`, `isSafeLaw_bertrandLaw` — there, at the
  unit charge every law is its own pricing output at the share profile equal to it, and the mean
  matrix is zero; the Bertrand laws are safe.
* `poweredSum_bertrandLaw_ne_top_iff` — the powered sum of `bertrandLaw a b` at `β > 0` is finite
  iff `1 < aβ ∨ (aβ = 1 ∧ 1 < bβ)`.
* `poweredSum_lawA_eq_top`, `poweredSum_lawA_one`, `discoveryExponent_lawA`, `criticalOrder_lawA`,
  `not_summable_negMulLog_lawA` — the first law.
* `poweredSum_lawB_ne_top_iff`, `discoveryExponent_lawB`, `criticalOrder_lawB`,
  `escortRows_lawB_half` — the second law and its escort at one half.
* `discovery_lawA`, `escort_lawB` — the facts on each law in one statement.

## Modeling decisions

* The production `a_k` is the production `k − 1 : ℕ`, so the weights read `(j + 2)` at `j`.
* The laws are built from real weights normalised by their sum; their rows are `ENNReal.ofReal` of
  the real masses. The entropy is read as the series of `Real.negMulLog` of the masses.

## Scope

A witness: one rule with infinitely many terminal productions, at the two laws above and their
family. Nothing here is a statement about every admissible grammar.

## Tags

witness, countable skeleton, infinitely many productions, discovery exponent, powered sum, escort,
Bertrand series
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-! ### The terminal rule -/

/-! ### One rule with every production terminal -/

section Terminal

variable {G : CountableSkeleton Unit} (hG : ∀ p : G.Production (), G.mult () p = 0)

include hG

/-- **The single node** with root production `p`, on a one-rule skeleton whose productions are all
terminal: the only derivation with that root. -/
def leaf (p : G.Production ()) : G.Derivation () :=
  .node p fun S i => absurd i.2 (by simp [hG p])

/-- **A series over the derivations of a terminal rule is a series over its productions**: every
derivation is a single node. Here the skeleton has one rule, and all its productions are terminal.
-/
theorem tsum_derivation_of_isTerminal (f : G.Derivation () → ℝ≥0∞) :
    ∑' τ, f τ = ∑' p, f (leaf hG p) := by
  rw [tsum_derivation_eq]
  refine tsum_congr fun p => ?_
  have : IsEmpty (Σ S : (G.mult () p).support, Fin (G.mult () p S)) :=
    ⟨fun x => absurd x.2.2 (by simp [hG p])⟩
  rw [tsum_eq_single (fun x => absurd x.2.2 (by simp [hG p])) fun c hc =>
    (hc (Subsingleton.elim _ _)).elim]
  exact congrArg f (congrArg (Derivation.node p)
    (funext fun S => funext fun i => absurd i.2 (by simp [hG p])))

/-- **The derivations of a terminal rule are its productions.** -/
def derivationEquivOfIsTerminal : G.Derivation () ≃ G.Production () where
  toFun τ := match τ with
    | .node p _ => p
  invFun := leaf hG
  left_inv τ := by
    cases τ with
    | node p ch =>
      exact congrArg (Derivation.node p)
        (funext fun S => funext fun i => absurd i.2 (by simp [hG p]))
  right_inv _ := rfl

/-- The mass of a single node is the row's entry at its production. Here the skeleton has one rule,
and all its productions are terminal. -/
theorem derivMass_leaf (P : ∀ R, G.Production R → ℝ≥0∞) (p : G.Production ()) :
    G.derivMass P (leaf hG p) = P () p := by
  rw [leaf, derivMass_node]
  simp [hG p]

/-- The mass of a derivation of a terminal rule is the row's entry at its root production. Here the
skeleton has one rule, and all its productions are terminal. -/
theorem derivMass_of_isTerminal (P : ∀ R, G.Production R → ℝ≥0∞) (τ : G.Derivation ()) :
    G.derivMass P τ = P () (derivationEquivOfIsTerminal hG τ) := by
  conv_lhs => rw [← (derivationEquivOfIsTerminal hG).symm_apply_apply τ]
  exact derivMass_leaf hG P _

/-- **The powered sums of a terminal rule** are `Y_β = Σ_p P(p)^β`; any row function. Here the
skeleton has one rule, and all its productions are terminal. -/
theorem poweredSum_of_isTerminal (P : ∀ R, G.Production R → ℝ≥0∞) (β : ℝ) :
    G.poweredSum P β () = ∑' p, P () p ^ β := by
  rw [poweredSum, tsum_derivation_of_isTerminal hG]
  exact tsum_congr fun p => by rw [derivMass_leaf hG]

/-- **The mean matrix of a terminal rule is zero**: no production references a rule. Here the
skeleton has one rule, and all its productions are terminal. -/
theorem meanMatrix_of_isTerminal (P : ∀ R, G.Production R → ℝ≥0∞) : G.meanMatrix P = 0 := by
  funext R S
  simp [meanMatrix_apply, hG]

/-- **A proper law of a terminal rule has expected size one.** Here the skeleton has one rule, and
all its productions are terminal. -/
theorem expectedSize_of_isTerminal (Q : G.ProperLaw) (R : Unit) : G.expectedSize Q.rows R = 1 := by
  rw [expectedSize_eq_of_tsum_mul_refCount_eq (r := 0) (fun R => ?_) R]
  · simp
  · simp [refCount, hG]

/-- **The solved charge of a proper law at the unit charge is one** on a terminal rule: at the share
profile equal to the law, the least fixed point is `(Σ_p Q(p))⁻¹ = 1`. Here the skeleton has one
rule, and all its productions are terminal. -/
theorem chargedLfp_unitCharge_of_isTerminal (Q : G.ProperLaw) :
    G.chargedLfp G.unitCharge Q.rows () = 1 := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  simp [prodCharge, hG, unitCharge]

/-- **Each proper law of a terminal rule is its own pricing output** at the unit charge and the
share profile equal to it. Here the skeleton has one rule, and all its productions are terminal. -/
theorem pricingOutput_of_isTerminal (Q : G.ProperLaw) (p : G.Production ()) :
    G.pricingOutput G.unitCharge Q.rows (G.chargedLfp G.unitCharge Q.rows) () p =
      Q.rows () p := by
  rw [pricingOutput, chargedLfp_unitCharge_of_isTerminal hG]
  simp [prodCharge, hG, unitCharge]

end Terminal

/-! ### Bertrand weights and laws -/

/-- **The Bertrand weight** of the production `a_{j+1}`: `1/((j+2)^a ln^b(j+2))`. -/
def bertrandWeight (a b : ℝ) (j : ℕ) : ℝ :=
  1 / (((j : ℝ) + 2) ^ a * Real.log ((j : ℝ) + 2) ^ b)

theorem two_le_cast_add_two (j : ℕ) : (2 : ℝ) ≤ (j : ℝ) + 2 := by
  have := j.cast_nonneg (α := ℝ); linarith

theorem bertrandWeight_pos (a b : ℝ) (j : ℕ) : 0 < bertrandWeight a b j :=
  one_div_pos.2 (mul_pos (Real.rpow_pos_of_pos (by linarith [two_le_cast_add_two j]) _)
    (Real.rpow_pos_of_pos (FiniteRuleWitness.log_add_two_pos j) _))

/-- Bertrand's criterion for the weights. -/
theorem summable_bertrandWeight_iff {a b : ℝ} :
    Summable (bertrandWeight a b) ↔ 1 < a ∨ (a = 1 ∧ 1 < b) := by
  rw [← Real.summable_one_div_rpow_mul_log_rpow_iff,
    ← summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ) ^ a * Real.log n ^ b)) 2]
  refine Iff.of_eq (congrArg Summable (funext fun j => ?_))
  simp [bertrandWeight]

/-- **A power of a Bertrand weight is a Bertrand weight**: `w_{a,b}^β = w_{aβ,bβ}`. -/
theorem bertrandWeight_rpow (a b β : ℝ) (j : ℕ) :
    bertrandWeight a b j ^ β = bertrandWeight (a * β) (b * β) j := by
  have hx : (0 : ℝ) ≤ (j : ℝ) + 2 := by linarith [two_le_cast_add_two j]
  have hl := (FiniteRuleWitness.log_add_two_pos j).le
  rw [bertrandWeight, bertrandWeight, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx, ← Real.rpow_mul hl]

/-- The masses `w_j / Σ_i w_i` of the Bertrand law, as reals. Where the weights are not summable
every mass is `0`. -/
def bertrandMass (a b : ℝ) (j : ℕ) : ℝ :=
  bertrandWeight a b j / ∑' i, bertrandWeight a b i

theorem tsum_bertrandWeight_pos {a b : ℝ} (h : 1 < a ∨ (a = 1 ∧ 1 < b)) :
    0 < ∑' i, bertrandWeight a b i :=
  (summable_bertrandWeight_iff.2 h).tsum_pos (fun i => (bertrandWeight_pos a b i).le) 0
    (bertrandWeight_pos a b 0)

theorem hasSum_bertrandMass {a b : ℝ} (h : 1 < a ∨ (a = 1 ∧ 1 < b)) :
    HasSum (bertrandMass a b) 1 := by
  have hs := (summable_bertrandWeight_iff.2 h).hasSum.div_const (∑' i, bertrandWeight a b i)
  rwa [div_self (tsum_bertrandWeight_pos h).ne'] at hs

/-- **The Bertrand law** `Q(a_k) ∝ 1/((k+1)^a ln^b(k+1))` on the terminal rule, for a summable
family of weights. -/
def bertrandLaw (a b : ℝ) (h : 1 < a ∨ (a = 1 ∧ 1 < b)) : terminalSkeleton.ProperLaw :=
  ⟨fun _ => ⟨fun j : ℕ => ENNReal.ofReal (bertrandMass a b j), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := bertrandMass a b)
      (fun j => div_nonneg (bertrandWeight_pos a b j).le
      (tsum_bertrandWeight_pos h).le) (hasSum_bertrandMass h).summable,
      (hasSum_bertrandMass h).tsum_eq, ENNReal.ofReal_one]⟩⟩

theorem bertrandLaw_rows {a b : ℝ} (h : 1 < a ∨ (a = 1 ∧ 1 < b)) (R : Unit) (j : ℕ) :
    (bertrandLaw a b h).rows R j = ENNReal.ofReal (bertrandMass a b j) := rfl

theorem isPositiveLaw_bertrandLaw {a b : ℝ} (h : 1 < a ∨ (a = 1 ∧ 1 < b)) :
    IsPositiveLaw (bertrandLaw a b h) := fun _ j =>
  ENNReal.ofReal_pos.2 (div_pos (bertrandWeight_pos a b j) (tsum_bertrandWeight_pos h))

/-- **The Bertrand laws are safe**: strictly positive, of expected size one. -/
theorem isSafeLaw_bertrandLaw {a b : ℝ} (h : 1 < a ∨ (a = 1 ∧ 1 < b)) :
    terminalSkeleton.IsSafeLaw (bertrandLaw a b h) :=
  ⟨isPositiveLaw_bertrandLaw h, fun R => by
    rw [expectedSize_of_isTerminal (fun _ => rfl)]; exact ENNReal.one_ne_top⟩

/-- A series of `ENNReal.ofReal` of a nonnegative family is finite iff the family is summable. -/
theorem tsum_ofReal_ne_top_iff {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑' j, ENNReal.ofReal (f j) ≠ ⊤ ↔ Summable f := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ENNReal.summable_toReal h
    simpa [ENNReal.toReal_ofReal (hf _)] using this
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf h]; exact ENNReal.ofReal_ne_top

/-- **The powered sums of a Bertrand law**: at every `β > 0`, `Y_β < ∞` iff `1 < aβ`, or `aβ = 1`
and `1 < bβ`. -/
theorem poweredSum_bertrandLaw_ne_top_iff {a b : ℝ} (h : 1 < a ∨ (a = 1 ∧ 1 < b)) {β : ℝ}
    (hβ : 0 < β) :
    terminalSkeleton.poweredSum (bertrandLaw a b h).rows β () ≠ ⊤ ↔
      1 < a * β ∨ (a * β = 1 ∧ 1 < b * β) := by
  set Z := ∑' i, bertrandWeight a b i
  have hZ := tsum_bertrandWeight_pos h
  have hterm : ∀ j, (bertrandLaw a b h).rows () j ^ β =
      ENNReal.ofReal (bertrandWeight (a * β) (b * β) j / Z ^ β) := by
    intro j
    rw [bertrandLaw_rows, bertrandMass,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (bertrandWeight_pos a b j).le
      hZ.le) hβ.le, Real.div_rpow (bertrandWeight_pos a b j).le hZ.le,
      bertrandWeight_rpow]
  rw [poweredSum_of_isTerminal (fun _ => rfl)]
  simp_rw [hterm]
  rw [tsum_ofReal_ne_top_iff fun j => div_nonneg (bertrandWeight_pos _ _ j).le
    (Real.rpow_pos_of_pos hZ _).le, summable_div_const_iff (Real.rpow_pos_of_pos hZ _).ne',
    summable_bertrandWeight_iff]

/-! ### The first law: discovery exponent one at a safe law -/

/-- **The first law** `Q(a_k) ∝ 1/((k+1) ln²(k+1))`. -/
def lawA : terminalSkeleton.ProperLaw := bertrandLaw 1 2 (Or.inr ⟨rfl, by norm_num⟩)

/-- **Every order below one has an infinite powered sum** at the first law. -/
theorem poweredSum_lawA_eq_top {β : ℝ} (hβ : β < 1) :
    terminalSkeleton.poweredSum lawA.rows β () = ⊤ := by
  have hpos : ∀ γ : ℝ, 0 < γ → γ < 1 → terminalSkeleton.poweredSum lawA.rows γ () = ⊤ := by
    intro γ hγ hγ1
    by_contra hne
    rcases (poweredSum_bertrandLaw_ne_top_iff _ hγ).1 hne with h | h
    · linarith
    · linarith [h.1]
  rcases lt_or_ge 0 β with hb | hb
  · exact hpos β hb hβ
  · exact top_unique ((hpos (1 / 2) (by norm_num) (by norm_num)).symm.le.trans
      (poweredSum_le_poweredSum lawA (by linarith) ()))

/-- **The powered sum at order one is one**: the masses of the first law sum to one. -/
theorem poweredSum_lawA_one : terminalSkeleton.poweredSum lawA.rows 1 () = 1 := by
  rw [poweredSum_of_isTerminal (fun _ => rfl)]
  simp_rw [ENNReal.rpow_one]
  exact lawA.tsum_rows ()

/-- **The discovery exponent of the first law is one.** -/
theorem discoveryExponent_lawA : terminalSkeleton.discoveryExponent lawA.rows () = 1 :=
  le_antisymm (discoveryExponent_le_one lawA ())
    (le_discoveryExponent lawA fun _ _ hγ => poweredSum_lawA_eq_top hγ)

/-- **The critical order of the first law is one.** -/
theorem criticalOrder_lawA : terminalSkeleton.criticalOrder lawA.rows () = 1 := by
  refine le_antisymm (by
    have := criticalOrder_le lawA.rows (s := ()) (k := 1)
      (by rw [poweredSum_lawA_one]; exact ENNReal.one_ne_top)
    exact_mod_cast this) (le_criticalOrder lawA.rows fun k hk => ?_)
  exact poweredSum_lawA_eq_top (by exact_mod_cast hk)

/-- **The entropy of the first law is infinite**: `Σ_k −Q(a_k) ln Q(a_k)` diverges. -/
theorem not_summable_negMulLog_lawA :
    ¬ Summable fun j : ℕ => Real.negMulLog (bertrandMass 1 2 j) := by
  set Z := ∑' i, bertrandWeight 1 2 i
  have hZ : 0 < Z := tsum_bertrandWeight_pos (Or.inr ⟨rfl, by norm_num⟩)
  intro hs
  -- the comparison series `Σ 1/((j+2) ln (j+2))` diverges
  have hdiv : ¬ Summable (bertrandWeight 1 1) := by
    rw [summable_bertrandWeight_iff]; norm_num
  refine hdiv (Summable.of_norm_bounded_eventually_nat (hs.mul_left Z) ?_)
  -- eventually `Z · ln²(j+2) ≥ 1`
  have hev : ∀ᶠ j : ℕ in atTop, 1 ≤ Z * Real.log ((j : ℝ) + 2) ^ 2 := by
    have ht : Tendsto (fun j : ℕ => Z * Real.log ((j : ℝ) + 2) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop hZ ?_
      refine (tendsto_pow_atTop two_ne_zero).comp ?_
      exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2
        tendsto_natCast_atTop_atTop)
    exact ht.eventually_ge_atTop 1
  filter_upwards [hev] with j hj
  have hx : (0 : ℝ) < (j : ℝ) + 2 := by linarith [two_le_cast_add_two j]
  have hL := FiniteRuleWitness.log_add_two_pos j
  set L := Real.log ((j : ℝ) + 2)
  have hm : bertrandMass 1 2 j = 1 / (((j : ℝ) + 2) * (Z * L ^ 2)) := by
    simp only [bertrandMass, bertrandWeight, Real.rpow_one, L, Z]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hmpos : 0 < bertrandMass 1 2 j := by rw [hm]; positivity
  have hmle : bertrandMass 1 2 j ≤ 1 / ((j : ℝ) + 2) := by
    rw [hm]
    exact one_div_le_one_div_of_le hx (le_mul_of_one_le_right hx.le hj)
  have hlog : L ≤ -Real.log (bertrandMass 1 2 j) := by
    have := Real.log_le_log hmpos hmle
    rw [one_div, Real.log_inv] at this
    linarith
  rw [Real.norm_of_nonneg (bertrandWeight_pos 1 1 j).le, Real.negMulLog, neg_mul,
    ← mul_neg]
  calc bertrandWeight 1 1 j = Z * (bertrandMass 1 2 j * L) := by
        rw [hm]
        simp only [bertrandWeight, Real.rpow_one, L]
        field_simp
    _ ≤ Z * (bertrandMass 1 2 j * -Real.log (bertrandMass 1 2 j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hmpos.le) hZ.le

/-! ### The second law: a finite powered sum at the exponent -/

/-- **The second law** `Q(a_k) ∝ 1/((k+1)² ln⁴(k+1))`. -/
def lawB : terminalSkeleton.ProperLaw := bertrandLaw 2 4 (Or.inl (by norm_num))

/-- **The powered sums of the second law are finite exactly from order one half on.** -/
theorem poweredSum_lawB_ne_top_iff {β : ℝ} :
    terminalSkeleton.poweredSum lawB.rows β () ≠ ⊤ ↔ 1 / 2 ≤ β := by
  have hpos : ∀ γ : ℝ, 0 < γ →
      (terminalSkeleton.poweredSum lawB.rows γ () ≠ ⊤ ↔ 1 / 2 ≤ γ) := by
    intro γ hγ
    rw [lawB, poweredSum_bertrandLaw_ne_top_iff _ hγ]
    constructor
    · rintro (h | h)
      · linarith
      · linarith [h.1]
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by rw [← h]; norm_num, by rw [← h]; norm_num⟩
  rcases lt_or_ge 0 β with hb | hb
  · exact hpos β hb
  · have hq : terminalSkeleton.poweredSum lawB.rows (1 / 4) () = ⊤ := by
      by_contra hne
      have := (hpos (1 / 4) (by norm_num)).1 hne
      norm_num at this
    refine iff_of_false (fun hne => hne (top_unique (hq.symm.le.trans
      (poweredSum_le_poweredSum lawB (by linarith) ())))) (by linarith)

/-- **The discovery exponent of the second law is one half.** -/
theorem discoveryExponent_lawB : terminalSkeleton.discoveryExponent lawB.rows () = 1 / 2 :=
  le_antisymm (discoveryExponent_le lawB.rows (by norm_num) (poweredSum_lawB_ne_top_iff.2 le_rfl))
    (le_discoveryExponent lawB fun γ _ hγ => by
      by_contra hne
      exact absurd (poweredSum_lawB_ne_top_iff.1 hne) (not_le.2 hγ))

/-- **The critical order of the second law is one half.** -/
theorem criticalOrder_lawB : terminalSkeleton.criticalOrder lawB.rows () = ((1 / 2 : ℝ) : EReal) :=
  le_antisymm (criticalOrder_le lawB.rows (poweredSum_lawB_ne_top_iff.2 le_rfl))
    (le_criticalOrder lawB.rows fun k hk => by
      by_contra hne
      exact absurd (poweredSum_lawB_ne_top_iff.1 hne) (not_le.2 (by exact_mod_cast hk)))

/-- **The escort of the second law at its exponent is the first law**: at order one half the escort
rows `Q(a_k)^{1/2} / Y_{1/2}` are `lawA`'s, a proper safe law with zero mean matrix
(`isSafeLaw_bertrandLaw`, `meanMatrix_of_isTerminal`). -/
theorem escortRows_lawB_half : terminalSkeleton.escortRows lawB.rows (1 / 2) = lawA.rows := by
  set ZA := ∑' i, bertrandWeight 1 2 i
  set ZB := ∑' i, bertrandWeight 2 4 i
  have hZA : 0 < ZA := tsum_bertrandWeight_pos (Or.inr ⟨rfl, by norm_num⟩)
  have hZB : 0 < ZB := tsum_bertrandWeight_pos (Or.inl (by norm_num))
  have hZB' : 0 < ZB ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hZB _
  have hterm : ∀ j : ℕ, lawB.rows () j ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (bertrandWeight 1 2 j / ZB ^ (1 / 2 : ℝ)) := by
    intro j
    rw [lawB, bertrandLaw_rows, bertrandMass, ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (bertrandWeight_pos 2 4 j).le hZB.le) (by norm_num),
      Real.div_rpow (bertrandWeight_pos 2 4 j).le hZB.le, bertrandWeight_rpow]
    norm_num
  have hY : terminalSkeleton.poweredSum lawB.rows (1 / 2) () =
      ENNReal.ofReal (ZA / ZB ^ (1 / 2 : ℝ)) := by
    rw [poweredSum_of_isTerminal (fun _ => rfl)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => div_nonneg (bertrandWeight_pos 1 2 j).le hZB'.le)
      ((summable_bertrandWeight_iff.2 (Or.inr ⟨rfl, by norm_num⟩)).div_const _), tsum_div_const]
  funext R j
  rw [escortRows, show terminalSkeleton.mult R j = 0 from rfl, Finsupp.prod_zero_index, mul_one, hY,
    show R = () from rfl, hterm, ← ENNReal.ofReal_div_of_pos (div_pos hZA hZB')]
  change _ = ENNReal.ofReal (bertrandWeight 1 2 j / ZA)
  congr 1
  field_simp

/-! ### The clauses whole -/

/-- **The discovery exponent is one at a safe law** (the heavy terminal productions): the first law
is its own pricing output at the unit charge and the share profile equal to it, safe, with zero mean
matrix; every order below one has an infinite powered sum, `Y_1 = 1`, and the discovery exponent and
the critical order are one. -/
theorem discovery_lawA :
    (∀ j, terminalSkeleton.pricingOutput terminalSkeleton.unitCharge lawA.rows
      (terminalSkeleton.chargedLfp terminalSkeleton.unitCharge lawA.rows) () j = lawA.rows () j) ∧
    terminalSkeleton.IsSafeLaw lawA ∧ terminalSkeleton.meanMatrix lawA.rows = 0 ∧
    (∀ β : ℝ, β < 1 → terminalSkeleton.poweredSum lawA.rows β () = ⊤) ∧
    terminalSkeleton.poweredSum lawA.rows 1 () = 1 ∧
    terminalSkeleton.discoveryExponent lawA.rows () = 1 ∧ terminalSkeleton.criticalOrder lawA.rows
        () = 1 :=
  ⟨pricingOutput_of_isTerminal (fun _ => rfl) lawA, isSafeLaw_bertrandLaw _,
    meanMatrix_of_isTerminal (fun _ => rfl) _,
    fun _ => poweredSum_lawA_eq_top, poweredSum_lawA_one, discoveryExponent_lawA,
    criticalOrder_lawA⟩

/-- **The escort at its abscissa can be safe** (the heavy terminal productions): the second law is
its own pricing output at the unit charge and safe; its discovery exponent is one half and its
powered sum there is finite, infinite below; its escort at order one half is the first law, a safe
law with zero mean matrix. -/
theorem escort_lawB :
    (∀ j, terminalSkeleton.pricingOutput terminalSkeleton.unitCharge lawB.rows
      (terminalSkeleton.chargedLfp terminalSkeleton.unitCharge lawB.rows) () j = lawB.rows () j) ∧
    terminalSkeleton.IsSafeLaw lawB ∧ terminalSkeleton.discoveryExponent lawB.rows () = 1 / 2 ∧
    terminalSkeleton.poweredSum lawB.rows (1 / 2) () ≠ ⊤ ∧
    (∀ β : ℝ, β < 1 / 2 → terminalSkeleton.poweredSum lawB.rows β () = ⊤) ∧
    terminalSkeleton.escortRows lawB.rows (1 / 2) = lawA.rows ∧ terminalSkeleton.IsSafeLaw lawA ∧
    terminalSkeleton.meanMatrix (terminalSkeleton.escortRows lawB.rows (1 / 2)) = 0 :=
  ⟨pricingOutput_of_isTerminal (fun _ => rfl) lawB, isSafeLaw_bertrandLaw _, discoveryExponent_lawB,
    poweredSum_lawB_ne_top_iff.2 le_rfl,
    fun _ hβ => by
      by_contra hne
      exact absurd (poweredSum_lawB_ne_top_iff.1 hne) (not_le.2 hβ),
    escortRows_lawB_half, isSafeLaw_bertrandLaw _, meanMatrix_of_isTerminal (fun _ => rfl) _⟩

end HeavyTerminalProductionsWitness

end CountableSkeleton

end PricedGrammars
