/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Witness.CountableLightBlockInfiniteMeanWitness

/-!
# The one-rule loop: its readings, and the statements that need a productive skeleton

The one-rule loop `o → ⟨o⟩` at its only law
(`CountableSkeleton.LocalExtinctionCertificateWitness.loop`,
`CountableSkeleton.LocalExtinctionCertificateWitness.loopLaw`) has a strictly positive law, finitely
many productions per rule and the irreducible mean matrix `1`. No derivation from `o` is finite.
This module reads every coordinate of the loop: the finishing probability `q(o) = 0`; the global
rate `1`, not attained; cell 4; the tree system is the identity, so every `s ∈ [0, 1]` is a fixed
point; the block growth rate `0`; the first-return mass `1`; the unfinished mass `0` at `{o}`, with
no open block; a hub floor at `o`; and a uniform return to `{o}` with at most one reference per
production.

Read together, these show that five readings of finishing at one core rule fail on a skeleton that
is not productive, every other hypothesis holding: the formula for cell 3 at one core rule (cell 3
is predicted, the law is in cell 4); "`q(o) = 1` iff no unfinished mass and `frm_o(1) ≤ 1`"; the
hub-floor form "`q = 1` iff `frm_o(1) ≤ 1`"; the uniform-return form "finishes iff `ρ_loc ≤ 1`";
and "at `ρ_loc ≤ 1` the law finishes iff it has no open block, and every finite set of rules is
visited at finitely many depths".

## Main results

All in `PricedGrammars.CountableSkeleton.LocalExtinctionCertificateWitness`.
* `extinctionVector_loop` — `q(o) = 0`.
* `globalRate_loop`, `not_isGlobalRateAttained_loop`, `isCell4_loop` — the global rate is `1`, not
  attained, and the law lies in cell 4.
* `generatingMap_loop`, `isTreeSystemFixedPoint_loop` — the tree system is the identity; every
  `s ≤ 1` is a fixed point.
* `blockGrowthRate_loop`, `firstReturnMass_loop` — `ρ_blk(o) = 0`, `frm_o(1) = 1`.
* `unfinishedMass_loop`, `not_hasOpenBlock_loop` — `em_{{o}}(o) = 0` and no open block at `{o}`.
* `hasHubFloor_loop`, `refsBoundedBy_loop`, `uniformReturn_loop` — a hub floor at `o` (constant
  `1`), at most one reference per production, and expected `{o}`-mass `1` within one generation.
* `loop_cell3_coreRule_not_isCell3` — the loop meets the formula for cell 3 at the core rule `o`
  and lies in cell 4, not cell 3, and fails the formula for cell 4.
* `loop_unfinishedMass_eq_zero_extinctionVector_ne_one` — no unfinished mass, `frm_o(1) ≤ 1`,
  a finite positive `y` with `M_Q y ≤ y` on the component, and `q(o) ≠ 1`.
* `loop_hasHubFloor_extinctionVector_ne_one` — a hub floor and `frm_o(1) ≤ 1`, and `q(o) ≠ 1`.
* `loop_uniformReturn_not_isFinishing` — uniform return to `{o}`, at most one reference per
  production, `ρ_loc ≤ 1`, and the law does not finish.
* `loop_not_hasOpenBlock_not_isFinishing` — `ρ_loc ≤ 1`, no open block, the law does not finish,
  and `o` is visited at infinitely many depths (`q(o, {o}) = 0`).

## Modeling decisions

* The skeleton, the law and the facts already proved of them (strict positivity, the certificate
  `y = 1`, `q(o, {o}) = 0`, light-block at local rate `1`) are those of the witness modules this
  file imports; every new statement is about the same law.
* "Uniform return to `{o}`" is the hypothesis of
  `CountableSkeleton.isFinishing_iff_localRate_le_one_of_uniformReturn`: expected `V₀`-mass at
  least `c` within `n₀` generations from every rule, here `c = 1`, `n₀ = 1`.

## Scope

* A witness at one law. Each refutation is stated as the conjunction of the hypotheses that hold
  and the conclusion that fails; that the failing statements are exactly the productive-skeleton
  theorems is a remark, not a declaration.
* The witness does not decide the statements whose conclusion holds on the loop (for instance
  "`ρ_loc > 1` forces the law not to finish").

## Tags

witness, countable skeleton, loop, productive, cells, hub floor, open block, uniform return
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LocalExtinctionCertificateWitness

/-- The mean matrix of the loop is the identity kernel `1`. Here the law is the loop's only law. -/
theorem meanMatrix_loop_eq_one : loop.meanMatrix loopLaw.rows = 1 := by
  funext i j
  rw [Subsingleton.elim i (), Subsingleton.elim j (), meanMatrix_loop,
    NonnegKernel.one_apply_self]

/-- **The tree system of the loop is the identity.** Here the law is the loop's only law. -/
theorem generatingMap_loop (s : Unit → ℝ≥0∞) : loop.generatingMap loopLaw.rows s = s := by
  funext R
  rw [generatingMap_apply, tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp,
    loopLaw_rows, one_mul, Finsupp.prod_single_index (by simp), pow_one, Subsingleton.elim R ()]

/-- **Every `s ≤ 1` is a fixed point of the loop's tree system.** Here the law is the loop's only
law. -/
theorem isTreeSystemFixedPoint_loop {s : Unit → ℝ≥0∞} (hs : s ≤ 1) :
    loop.IsTreeSystemFixedPoint loopLaw.rows s :=
  ⟨hs, generatingMap_loop s⟩

/-- **The loop never finishes**: `q(o) = 0`. Here the law is the loop's only law. -/
theorem extinctionVector_loop : loop.extinctionVector loopLaw.rows = 0 :=
  le_antisymm (OrderHom.lfp_le_fixed _ (generatingMap_loop 0)) bot_le

/-- The powers of the mean matrix of the loop `o → ⟨o⟩` at its only law fix the constant `1`. -/
theorem meanMatrix_loop_pow_smul_one (n : ℕ) :
    (loop.meanMatrix loopLaw.rows ^ n • fun _ : Unit => (1 : ℝ≥0∞)) = fun _ => 1 := by
  rw [meanMatrix_loop_eq_one, one_pow, one_smul]

/-- **The global rate of the loop is `1`.** Here the law is the loop's only law. -/
theorem globalRate_loop (R : Unit) : loop.globalRate loopLaw.rows R = 1 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  simp only [meanMatrix_loop_pow_smul_one, ENNReal.one_rpow, Filter.limsup_const]

/-- **The global rate `1` of the loop is not attained**: `Σ_k (M_Q^k 𝟙)(o) = ∞`. Here the law is the
loop's only law. -/
theorem not_isGlobalRateAttained_loop (R : Unit) :
    ¬ loop.IsGlobalRateAttained loopLaw.rows R := by
  rw [isGlobalRateAttained_iff, NonnegKernel.isRowGrowthRateAttained_iff, ← globalRate_eq,
    globalRate_loop, inv_one, PowerSeries.evalENNReal_apply]
  simp only [NonnegKernel.rowSumSeries, PowerSeries.coeff_mk, meanMatrix_loop_pow_smul_one,
    one_pow, mul_one]
  exact not_not.2 (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero)

/-- **The loop lies in cell 4**: global rate `1` at every rule, and it does not finish. Here the law
is the loop's only law. -/
theorem isCell4_loop : loop.IsCell4 loopLaw.rows :=
  ⟨globalRate_loop, loop_isLightBlock_not_isFinishing.2.2.2.2.2.2⟩

/-- The taboo kernel of the loop at its rule vanishes. Here the law is the loop's only law. -/
theorem taboo_loop : NonnegKernel.taboo (loop.meanMatrix loopLaw.rows) {()} = 0 := by
  funext i j
  rw [NonnegKernel.taboo_apply_of_mem _ (Subsingleton.elim j () ▸ Set.mem_singleton ())]
  rfl

/-- **The block growth rate of the loop is `0`.** Here the law is the loop's only law. -/
theorem blockGrowthRate_loop : loop.blockGrowthRate loopLaw.rows () = 0 := by
  rw [blockGrowthRate_eq, PowerSeries.coeffGrowthRate]
  refine le_antisymm ((Filter.limsup_congr (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)).trans
    (Filter.limsup_const 0)).le bot_le
  rw [NonnegKernel.coeff_tabooRowSumSeries, taboo_loop, zero_pow (by omega), zero_smul]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact ENNReal.zero_rpow_of_pos (by positivity)

/-- **The first-return mass of the loop is `1`.** Here the law is the loop's only law. -/
theorem firstReturnMass_loop : loop.firstReturnMass loopLaw.rows () = 1 := by
  rw [firstReturnMass_eq, PowerSeries.evalENNReal_apply, tsum_eq_single 1 fun n hn => ?_]
  · rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries, pow_zero,
      one_mul, meanMatrix_loop, one_pow, mul_one]
  · rcases n with _ | n
    · rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_zero_firstPassageSeries, zero_mul]
    · have hn' : n ≠ 0 := fun h => hn (by rw [h])
      rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries, taboo_loop,
        zero_pow hn', zero_mul]
      simp

/-- The tree system of the loop's killed region at `{o}` is the constant `1`. Here the law is the
loop's only law. -/
theorem generatingMap_killedRegion_loop (s : Unit → ℝ≥0∞) :
    (loop.killedRegion {()}).generatingMap loopLaw.rows s = 1 := by
  funext R
  rw [generatingMap_apply, tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp,
    loopLaw_rows, one_mul]
  have h0 : (loop.killedRegion {()}).mult R () = 0 := by
    refine Finsupp.ext fun S => ?_
    rw [killedRegion_mult_apply, if_pos (Subsingleton.elim S () ▸ Set.mem_singleton ())]
    rfl
  rw [h0, Finsupp.prod_zero_index]
  rfl

/-- **The row mass of the loop at `{o}` is `1`**: cut at `o`, the only block is `⟨o⟩` with one
core-rule leaf. Here the law is the loop's only law. -/
theorem rowMass_loop : loop.rowMass loopLaw.rows {()} = 1 := by
  rw [rowMass_eq_extinctionVector, ← generatingMap_extinctionVector,
    generatingMap_killedRegion_loop]

/-- **The unfinished mass of the loop at `{o}` is `0`.** Here the law is the loop's only law. -/
theorem unfinishedMass_loop : loop.unfinishedMass loopLaw.rows {()} () = 0 := by
  rw [unfinishedMass, rowMass_loop, Pi.one_apply, tsub_self]

/-- **The loop has no open block at `{o}`.** Here the law is the loop's only law. -/
theorem not_hasOpenBlock_loop : ¬ loop.HasOpenBlock loopLaw.rows {()} := by
  rintro ⟨R, -, hR⟩
  apply hR
  rw [finiteLeafUnfinishedMass, rowMass_loop, Pi.one_apply]
  exact tsub_eq_zero_of_le (finiteLeafMass_le_one _ _ _)

/-- The loop never avoids `o`: the avoidance vector of `{o}` is `0`. Here the law is the loop's only
law. -/
theorem avoidanceVector_loop : loop.avoidanceVector loopLaw.rows {()} = 0 := by
  funext R
  refine le_antisymm ?_ bot_le
  rw [avoidanceVector, iInf_apply]
  refine (iInf_le _ 1).trans ?_
  rw [Function.iterate_one, avoidanceMap_apply,
    if_pos (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
  exact le_rfl

/-- **The loop `o → ⟨o⟩` has, at its only law, a hub floor at `o`** with constant `1`. -/
theorem hasHubFloor_loop : loop.HasHubFloor loopLaw.rows :=
  ⟨(), 1, one_pos, fun R => by rw [avoidanceVector_loop, Pi.zero_apply, add_zero]⟩

/-- **The loop's productions have at most one reference.** -/
theorem refsBoundedBy_loop : loop.RefsBoundedBy 1 := fun _ _ => by
  simp [refCount, Finsupp.degree_single]

/-- **Uniform return to `{o}`**: from every rule of the loop the expected number of `o`-nodes within
one generation, the root's own alone, is at least `1`. Here the law is the loop's only law. -/
theorem uniformReturn_loop (R : Unit) :
    1 ≤ ∑ k ∈ Finset.range 1,
      ∑' S, ({()} : Set Unit).indicator ((loop.meanMatrix loopLaw.rows ^ k) R) S := by
  simp [tsum_fintype, Subsingleton.elim R ()]

/-! ### The statements that need a productive skeleton -/

/-- **The cells at one core rule need a productive skeleton**: on the loop (finitely many
productions per rule, a strictly positive law, an irreducible mean matrix) `max(ρ_loc, ρ_blk) = 1`,
`frm_o(1) = 1` and `em_{{o}}(o) = 0` — the formula for cell 3 at the core rule `o` — yet the law is
in cell 4 and not in cell 3, and the formula for cell 4 (`frm_o(1) ≤ 1`, `em_{{o}}(o) > 0`,
`ρ_blk(o) = 1`) fails.

Of the three members of the formula for cell 4, `frm_o(1) ≤ 1` holds, while `em_{{o}}(o) > 0` and
`ρ_blk(o) = 1` both fail (`unfinishedMass_loop`, `blockGrowthRate_loop`).

Kept, though the proof does not read it: two of the three members of the formula that is denied,
`frm_o(1) ≤ 1` and `ρ_blk(o) = 1`. It is the formula of cell 4, written whole; that
`em_{{o}}(o) > 0` fails is enough to deny it. -/
theorem loop_cell3_coreRule_not_isCell3 :
    loop.HasFiniteProductions ∧ IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible
        ∧
      (max (loop.localRate loopLaw.rows ()) (loop.blockGrowthRate loopLaw.rows ()) = 1 ∧
        loop.firstReturnMass loopLaw.rows () = 1 ∧ loop.unfinishedMass loopLaw.rows {()} () = 0) ∧
      ¬ loop.IsCell3 loopLaw.rows ∧ loop.IsCell4 loopLaw.rows ∧
      ¬ (loop.firstReturnMass loopLaw.rows () ≤ 1 ∧
        loop.unfinishedMass loopLaw.rows {()} () ≠ 0 ∧
          loop.blockGrowthRate loopLaw.rows () = 1) := by
  obtain ⟨hfr, hpos, hirr, -, hloc, -, hfin⟩ := loop_isLightBlock_not_isFinishing
  refine ⟨hfr, hpos, hirr, ⟨?_, firstReturnMass_loop, unfinishedMass_loop⟩, fun h => hfin h.2,
    isCell4_loop, fun h => h.2.1 unfinishedMass_loop⟩
  rw [hloc, blockGrowthRate_loop]
  exact max_eq_left bot_le

/-- **"`q(o) = 1` iff no unfinished mass and `frm_o(1) ≤ 1`" needs a productive skeleton**: on the
loop (a strictly positive law, an irreducible mean matrix) `em_{{o}}(o) = 0`, `frm_o(1) ≤ 1` and
`y = 1` satisfies `M_Q y ≤ y` on the component of `o`, yet `q(o) = 0 ≠ 1`. -/
theorem loop_unfinishedMass_eq_zero_extinctionVector_ne_one :
    IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible ∧
      loop.unfinishedMass loopLaw.rows {()} () = 0 ∧ loop.firstReturnMass loopLaw.rows () ≤ 1 ∧
      (loop.meanMatrix loopLaw.rows).restrict (loop.component ()) •
        (fun _ : loop.component () => (1 : ℝ≥0∞)) ≤ (fun _ => 1) ∧
      loop.extinctionVector loopLaw.rows () ≠ 1 := by
  obtain ⟨-, hpos, hirr, -⟩ := loop_isLightBlock_not_isFinishing
  refine ⟨hpos, hirr, unfinishedMass_loop, firstReturnMass_loop.le, restrict_smul_one_le_loop, ?_⟩
  rw [extinctionVector_loop]
  exact zero_ne_one

/-- **The hub-floor criterion needs a productive skeleton**: the loop has a strictly positive law,
an irreducible mean matrix, a hub floor at `o` and `frm_o(1) ≤ 1`, yet `q(o) ≠ 1`. -/
theorem loop_hasHubFloor_extinctionVector_ne_one :
    IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible ∧
      loop.HasHubFloor loopLaw.rows ∧ loop.firstReturnMass loopLaw.rows () ≤ 1 ∧
      loop.extinctionVector loopLaw.rows () ≠ 1 :=
  ⟨loop_isLightBlock_not_isFinishing.2.1, loop_isLightBlock_not_isFinishing.2.2.1,
    hasHubFloor_loop, firstReturnMass_loop.le,
    loop_unfinishedMass_eq_zero_extinctionVector_ne_one.2.2.2.2.2⟩

/-- **The uniform-return criterion needs a productive skeleton**: the loop has a strictly positive
law, an irreducible mean matrix, at most one reference per production and expected `{o}`-mass `1`
within one generation from every rule, and `ρ_loc(o) ≤ 1`, yet it does not finish. -/
theorem loop_uniformReturn_not_isFinishing :
    IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible ∧
      loop.RefsBoundedBy 1 ∧
      (∀ R, 1 ≤ ∑ k ∈ Finset.range 1,
        ∑' S, ({()} : Set Unit).indicator ((loop.meanMatrix loopLaw.rows ^ k) R) S) ∧
      loop.localRate loopLaw.rows () ≤ 1 ∧ ¬ loop.IsFinishing loopLaw.rows := by
  obtain ⟨-, hpos, hirr, -, hloc, -, hfin⟩ := loop_isLightBlock_not_isFinishing
  exact ⟨hpos, hirr, refsBoundedBy_loop, uniformReturn_loop, hloc.le, hfin⟩

/-- **The open-block reading of finishing needs a productive skeleton**: the loop has a strictly
positive law, an irreducible mean matrix and `ρ_loc(o) ≤ 1` with no open block at `{o}`, yet it
does not finish, and `o` is visited at infinitely many depths: `q(o, {o}) = 0`. -/
theorem loop_not_hasOpenBlock_not_isFinishing :
    IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible ∧
      loop.localRate loopLaw.rows () ≤ 1 ∧ ¬ loop.HasOpenBlock loopLaw.rows {()} ∧
      ¬ loop.IsFinishing loopLaw.rows ∧ loop.localExtinctionProb loopLaw.rows {()} () = 0 := by
  obtain ⟨-, hpos, hirr, -, hloc, -, hfin⟩ := loop_isLightBlock_not_isFinishing
  exact ⟨hpos, hirr, hloc.le, not_hasOpenBlock_loop, hfin, localExtinctionProb_loop⟩

end LocalExtinctionCertificateWitness

end CountableSkeleton

end PricedGrammars
