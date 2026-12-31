/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.Order.MonomialBounds
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.BranchingProcess.DualWeights
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# One production with two references breaks the exactness of the growth rate

At a priced law on a productive skeleton, on the rules a start reaches, where every production
carries at most one reference occurrence and the spectral radius of the mean matrix on that reach is
positive, the growth rate of the derivation strata is exactly the logarithm of that radius. This
module proves the converse: if the mean matrix is strongly connected on the reach and some
production there carries at least two occurrences, the growth rate is STRICTLY larger, and among
strongly connected reaches exactness holds exactly on the one-reference component.

The mechanism is the generating function of the derivation size. Write `Y_R(z)` for the total
weight `Σ_τ z^{|τ|}·P(τ)` of the derivations from `R`. It satisfies the root split
`Y_R = Σ_p z·P(p∣R)·Π_S Y_S^{c_p(S)}`. Suppose the growth rate did not exceed the logarithm of the
radius: then `Y` is finite on the reach at every `z` strictly below the reciprocal of the radius.
At such a `z` above one the excess `u = Y − 1` is positive and, by the Weierstrass bound on the
product, satisfies `u ≥ (z−1)·𝟙 + z·M·u`, with an extra term `z·P(p₀∣R₀)·u_{S₁}·u_{S₂}` at the
branching production. Strong connectivity turns that extra term into a CEILING for `u` that does
not depend on `z`: the surplus at `R₀` is quadratic in `u_{R₀}` and bounded by `u_{R₀}` itself, and
the ceiling spreads to the whole block. With a `z`-free ceiling in hand one `z` close enough to the
reciprocal of the radius makes the supersolution bound `M·u ≤ θ·u` with `θ` strictly below the
radius, which the Collatz–Wielandt bound forbids.

## Main definitions

* `BranchingGap.sizeTransform` — the generating function of the derivation size, in `[0, ∞]`.
* `BranchingGap.excess` — the excess of that generating function over one, read on a set of rules
  and zero outside it.

## Main results

* `BranchingGap.sizeTransform_node` — the root split of the generating function.
* `BranchingGap.mul_prod_le_sizeTransform`, `BranchingGap.sizeTransform_eq_top_of_mult`,
  `BranchingGap.prob_eq_zero_of_sizeTransform_eq_zero` — at nonnegative rows: one production's term
  of the root split is at most the transform; a production of positive weight referring to a rule
  of infinite transform, all of whose references have a nonzero transform, makes the transform
  infinite (at `z > 0`); a vanishing transform at `z > 0` leaves every derivation of weight zero.
* `BranchingGap.sizeTransform_ne_top_of_pressure_le` — convergence below the reciprocal of a bound
  on the growth rate.
* `BranchingGap.le_excess`, `BranchingGap.le_excess_branch` — the affine lower bound on the excess,
  with and without the branching surplus.
* `BranchingGap.log_componentRadius_lt_pressure` — **the gap**.
* `BranchingGap.pressure_one_eq_iff_isPathClassFrom` — among strongly connected reaches of a
  productive skeleton at a priced law, exactness at order one holds exactly on the one-reference
  component.
* `BranchingGap.pathClassIdentity` — the identity and the gap together, at a priced law on a
  productive skeleton.

## Modeling decisions

* **Two occurrences, counted with multiplicity.** The hypothesis is `2 ≤ Σ_S c_{p₀}(S)`, so a
  production that references one rule twice qualifies; the two references are extracted by the
  `Finset.exists_twoSlot_le`, which returns a pair of rules (possibly equal) whose
  two-slot exponent is dominated by the production's multiplicities.
* **The law is a priced law**, so its rows are positive and sum to one and its mean matrix
  is subcritical; subcriticality is what puts the reciprocal of the radius above one, which is
  where the excess is positive.
* **Strong connectivity is read on the mean matrix**, on the down-closure of the start, in the
  `Matrix.StronglyConnectedOn` whose paths are nonempty — so every rule of the reach lies
  on a cycle and the radius is positive without a separate hypothesis.
* **Two matrix lemmas come from other modules.** The cap of the block's radius by a positive
  supersolution is `BranchingGap.componentRadius_le_of_supersolution` of `ComponentSystems`, and
  the `z`-free ceiling for a supersolution with a quadratic surplus is
  `Matrix.exists_uniform_bound_of_subinvariant` of
  `PricedGrammars.Classical.NonnegMatrix.BlockClass`.

## Scope

The gap is proved only under strong connectivity of the reach: nothing here covers a reducible
reach, where the branching production may sit in a component that does not carry the radius. The
quantitative ceiling is not optimal and no rate is claimed: the statement is a strict inequality
between the growth rate and the logarithm of the radius, not a bound on their difference. Nothing
here computes the growth rate itself off the one-reference component, and nothing is said at an
order other than one.

## Tags

skeleton, derivation, generating function, pressure, spectral radius, Collatz–Wielandt
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace BranchingGap

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The size transform** `Σ_τ z^{|τ|}·P(τ)` of the derivations from a rule under rows `Q`, in
`[0, ∞]`: the generating function of the size distribution, read at a nonnegative argument. -/
noncomputable def sizeTransform (G : Skeleton V) (Q : G.ProdFun) (z : ℝ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R,
    ENNReal.ofReal z ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob Q)

omit [DecidableEq V] in
/-- **The root split of the size transform**: one production, then the transforms of its references.
Here the rows `Q` are nonnegative. -/
lemma sizeTransform_node {G : Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (z : ℝ) (R : V) :
    sizeTransform G Q z R
      = ∑ p : G.Production R, ENNReal.ofReal z * ENNReal.ofReal (Q R p)
          * ∏ S : V, sizeTransform G Q z S ^ (G.mult R p S) := by
  refine DerivationLaw.tsum_derivation _
    (fun S w => ENNReal.ofReal z ^ DerivationLaw.nodeCount w * ENNReal.ofReal (w.prob Q))
    (fun p => ENNReal.ofReal z * ENNReal.ofReal (Q R p)) ?_
  intro p ch
  rw [DerivationLaw.nodeCount_node, Derivation.prob_node,
    ENNReal.ofReal_mul (hQ R p), pow_add, pow_one,
    ENNReal.ofReal_prod_of_nonneg (fun c _ => Derivation.prob_nonneg hQ (ch c.1 c.2)),
    ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
  ring

omit [DecidableEq V] in
/-- The size transform is the generating series of the stratum sums at grade one. -/
lemma sizeTransform_eq_tsum_strataSum {G : Skeleton V} (Q : G.ProdFun) (z : ℝ) (R : V) :
    sizeTransform G Q z R = ∑' n : ℕ, ENNReal.ofReal z ^ n * G.strataSum Q R n 1 := by
  have hstep : ∀ n : ℕ, ENNReal.ofReal z ^ n * G.strataSum Q R n 1
      = ∑' τ : G.Derivation R,
          (if DerivationLaw.nodeCount τ = n then
            ENNReal.ofReal z ^ n * ENNReal.ofReal (τ.prob Q) else 0) := by
    intro n
    rw [strataSum_eq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    by_cases h : DerivationLaw.nodeCount τ = n
    · rw [if_pos h, if_pos h, ENNReal.rpow_one]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [tsum_congr hstep, ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (DerivationLaw.nodeCount τ) fun n hn => if_neg fun h => hn h.symm,
    if_pos rfl]

omit [DecidableEq V] in
/-- The size transform is positive at a positive argument and a positive law. Here `G` is
productive. -/
lemma sizeTransform_pos {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) {z : ℝ} (hz : 0 < z) (R : V) :
    0 < sizeTransform G Q z R := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive (hprod R)
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
  exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 hz).ne')
    (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQpos τ)).ne'

omit [DecidableEq V] in
/-- **The size transform is finite along a reference** when it is finite at the referring rule. Here
`G` is productive, `Q` is strictly positive and `z > 0`. -/
lemma sizeTransform_ne_top_of_mult {G : Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun} (hQpos : ∀ R (p : G.Production R), 0 < Q R p) {z : ℝ}
    (hz : 0 < z) {R S : V} (p : G.Production R) (hm : G.mult R p S ≠ 0)
    (h : sizeTransform G Q z R ≠ ⊤) : sizeTransform G Q z S ≠ ⊤ := by
  classical
  intro hS
  refine h (top_le_iff.1 ?_)
  rw [sizeTransform_node (fun R q => (hQpos R q).le) z R]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun q : G.Production R => ENNReal.ofReal z * ENNReal.ofReal (Q R q)
      * ∏ T : V, sizeTransform G Q z T ^ (G.mult R q T)) (fun q _ => by simp)
    (Finset.mem_univ p))
  have hprodtop : ∏ T : V, sizeTransform G Q z T ^ (G.mult R p T) = ⊤ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hS, ENNReal.top_pow hm]
    refine ENNReal.top_mul ?_
    refine Finset.prod_ne_zero_iff.2 fun T _ => ?_
    exact pow_ne_zero _ (sizeTransform_pos hprod hQpos hz T).ne'
  rw [hprodtop]
  refine (ENNReal.mul_top ?_).symm
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hz).ne'
    (ENNReal.ofReal_pos.2 (hQpos R p)).ne').ne'

omit [DecidableEq V] in
/-- One production's term of the root split is at most the size transform. Here the rows `Q` are
nonnegative. -/
theorem mul_prod_le_sizeTransform {G : Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (z : ℝ) {R : V} (p : G.Production R) :
    ENNReal.ofReal z * ENNReal.ofReal (Q R p) * ∏ S : V, sizeTransform G Q z S ^ (G.mult R p S)
      ≤ sizeTransform G Q z R := by
  rw [sizeTransform_node hQ z]
  exact Finset.single_le_sum (f := fun q : G.Production R => ENNReal.ofReal z *
    ENNReal.ofReal (Q R q) * ∏ S : V, sizeTransform G Q z S ^ (G.mult R q S)) (fun q _ => zero_le)
    (Finset.mem_univ p)

omit [DecidableEq V] in
/-- A production of positive weight with a reference of infinite transform, all of whose references
have a nonzero transform, makes the transform infinite. Here the rows `Q` are nonnegative and
`z > 0`. -/
theorem sizeTransform_eq_top_of_mult {G : Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {z : ℝ} (hz : 0 < z) {R : V} {p : G.Production R} (hp : 0 < Q R p) {S : V}
    (hm : G.mult R p S ≠ 0) (hS : sizeTransform G Q z S = ⊤)
    (hne : ∀ T, G.mult R p T ≠ 0 → sizeTransform G Q z T ≠ 0) :
    sizeTransform G Q z R = ⊤ := by
  classical
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (mul_prod_le_sizeTransform hQ z p))
  have hprod : ∏ T : V, sizeTransform G Q z T ^ (G.mult R p T) = ⊤ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hS, ENNReal.top_pow hm]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun T _ => ?_)
    by_cases hT : G.mult R p T = 0
    · rw [hT, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hne T hT)
  rw [hprod]
  exact (ENNReal.mul_top (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hz).ne'
    (ENNReal.ofReal_pos.2 hp).ne').ne').symm

omit [DecidableEq V] in
/-- A vanishing transform at a positive multiplier leaves every derivation of weight zero. Here the
rows `Q` are nonnegative. -/
theorem prob_eq_zero_of_sizeTransform_eq_zero {G : Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {z : ℝ} (hz : 0 < z) {R : V}
    (hR : sizeTransform G Q z R = 0) (τ : G.Derivation R) : τ.prob Q = 0 := by
  have h := ENNReal.tsum_eq_zero.1 hR τ
  rw [mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (pow_ne_zero _ (ENNReal.ofReal_pos.2 hz).ne')
  · exact le_antisymm (ENNReal.ofReal_eq_zero.1 h) (Derivation.prob_nonneg hQ τ)

/-- **The argument is a lower bound for the size transform** at a proper subcritical law and
`z ≥ 1`. -/
lemma ofReal_le_sizeTransform {G : Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp)) {z : ℝ}
    (hz : 1 ≤ z) (R : V) : ENNReal.ofReal z ≤ sizeTransform G Q z R := by
  have hmass : ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob Q) = 1 := by
    rw [← DerivationLaw.mass_eq_one (G.rowsLaw Q hQp) hsub R]
    exact tsum_congr fun τ => (weight_rowsLaw Q hQp τ).symm
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal z := ENNReal.one_le_ofReal.2 hz
  calc ENNReal.ofReal z = ENNReal.ofReal z * 1 := (mul_one _).symm
    _ = ∑' τ : G.Derivation R, ENNReal.ofReal z * ENNReal.ofReal (τ.prob Q) := by
        rw [← hmass, ENNReal.tsum_mul_left]
    _ ≤ sizeTransform G Q z R := by
        refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' ?_ le_rfl
        calc ENNReal.ofReal z = ENNReal.ofReal z ^ 1 := (pow_one _).symm
          _ ≤ ENNReal.ofReal z ^ DerivationLaw.nodeCount τ :=
              pow_le_pow_right₀ h1 (Nat.one_le_iff_ne_zero.2 (nodeCount_ne_zero τ))

/-! ### The excess of the size transform over one -/

/-- **The excess** of the size transform over one, read on a set of rules and zero outside it. JUNK
VALUE: `−1` at a rule of the set where the transform is infinite. -/
noncomputable def excess (G : Skeleton V) (Q : G.ProdFun) (z : ℝ) (C : Finset V)
    (T : V) : ℝ :=
  if T ∈ C then (sizeTransform G Q z T).toReal - 1 else 0

/-- The excess is nonnegative at a proper subcritical law and `z ≥ 1`, where the transform is finite
on the set `C`. -/
lemma excess_nonneg {G : Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp)) {z : ℝ}
    (hz : 1 ≤ z) {C : Finset V} (hfin : ∀ T ∈ C, sizeTransform G Q z T ≠ ⊤) (T : V) :
    0 ≤ excess G Q z C T := by
  rw [excess]
  by_cases hT : T ∈ C
  · rw [if_pos hT, sub_nonneg]
    calc (1 : ℝ) = (1 : ℝ≥0∞).toReal := by simp
      _ ≤ (sizeTransform G Q z T).toReal :=
          ENNReal.toReal_mono (hfin T hT)
            (le_trans (ENNReal.one_le_ofReal.2 hz) (ofReal_le_sizeTransform hQp hsub hz T))
  · rw [if_neg hT]

/-- The argument's excess `z − 1` is a lower bound for the excess on the set `C`, at a proper
subcritical law and `z ≥ 1`, where the transform is finite on `C`. -/
lemma sub_one_le_excess {G : Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp)) {z : ℝ}
    (hz : 1 ≤ z) {C : Finset V} (hfin : ∀ T ∈ C, sizeTransform G Q z T ≠ ⊤) {T : V}
    (hT : T ∈ C) : z - 1 ≤ excess G Q z C T := by
  rw [excess, if_pos hT]
  have h := ENNReal.toReal_mono (hfin T hT) (ofReal_le_sizeTransform hQp hsub hz T)
  rw [ENNReal.toReal_ofReal (by linarith)] at h
  linarith

/-- **The real reading of the root split of the size transform** on a forward-closed set where the
transform is finite. Here the rows `Q` are strictly positive and `z ≥ 0`. -/
lemma toReal_sizeTransform_eq {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) {z : ℝ} (hz : 0 ≤ z) {C : Finset V}
    (hfc : ∀ R ∈ C, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ C)
    (hfin : ∀ T ∈ C, sizeTransform G Q z T ≠ ⊤) {R : V} (hR : R ∈ C) :
    (sizeTransform G Q z R).toReal
      = ∑ p : G.Production R, z * Q R p * ∏ S : V, (1 + excess G Q z C S) ^ (G.mult R p S) := by
  have hpow : ∀ (p : G.Production R) (S : V),
      (sizeTransform G Q z S ^ (G.mult R p S)).toReal
        = (1 + excess G Q z C S) ^ (G.mult R p S) := by
    intro p S
    rw [ENNReal.toReal_pow]
    by_cases hm : G.mult R p S = 0
    · rw [hm, pow_zero, pow_zero]
    · have hS : S ∈ C := hfc R hR p S hm
      rw [excess, if_pos hS]
      ring_nf
  have hprodne : ∀ p : G.Production R,
      (∏ S : V, sizeTransform G Q z S ^ (G.mult R p S)) ≠ ⊤ := by
    intro p
    refine ENNReal.prod_ne_top fun S _ => ?_
    by_cases hm : G.mult R p S = 0
    · rw [hm, pow_zero]; exact ENNReal.one_ne_top
    · exact ENNReal.pow_ne_top (hfin S (hfc R hR p S hm))
  rw [sizeTransform_node (fun T q => (hQpos T q).le) z R,
    ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hprodne p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hz,
    ENNReal.toReal_ofReal (hQpos R p).le, ENNReal.toReal_prod]
  exact congrArg _ (Finset.prod_congr rfl fun S _ => hpow p S)

omit [DecidableEq V] in
/-- The row of the affine bound, summed over the productions of a rule, at a proper law `Q`. -/
lemma sum_row_eq {G : Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (z : ℝ) (u : V → ℝ) (R : V) :
    ∑ p : G.Production R, z * Q R p * (1 + ∑ S : V, (G.mult R p S : ℝ) * u S)
      = z + z * (G.meanMatrix Q *ᵥ u) R := by
  calc ∑ p : G.Production R, z * Q R p * (1 + ∑ S : V, (G.mult R p S : ℝ) * u S)
      = ∑ p : G.Production R, (z * Q R p + z * (Q R p * ∑ S : V, (G.mult R p S : ℝ) * u S)) :=
        Finset.sum_congr rfl fun p _ => by ring
    _ = (∑ p : G.Production R, z * Q R p)
          + ∑ p : G.Production R, z * (Q R p * ∑ S : V, (G.mult R p S : ℝ) * u S) :=
        Finset.sum_add_distrib
    _ = z * (∑ p : G.Production R, Q R p)
          + z * ∑ p : G.Production R, Q R p * ∑ S : V, (G.mult R p S : ℝ) * u S := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = z + z * (G.meanMatrix Q *ᵥ u) R := by
        rw [hQp.2 R, mul_one, DualWeights.sum_assign_mul_sum_mult]

/-- **The one-step lower bound on the excess** at a rule of a forward-closed set. Here `Q` is
proper, strictly positive and subcritical, `z ≥ 1`, and the size transform at `z` is finite at every
rule of the set. -/
lemma le_excess {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (hQp : G.IsProperLaw Q)
    (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp)) {z : ℝ} (hz : 1 ≤ z)
    {C : Finset V} (hfc : ∀ R ∈ C, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ C)
    (hfin : ∀ T ∈ C, sizeTransform G Q z T ≠ ⊤) {R : V} (hR : R ∈ C) :
    (z - 1) + z * (G.meanMatrix Q *ᵥ excess G Q z C) R ≤ excess G Q z C R := by
  have hu0 := excess_nonneg hQp hsub hz hfin
  have hkey := toReal_sizeTransform_eq hQpos (by linarith) hfc hfin hR
  have hsum : ∑ p : G.Production R,
      z * Q R p * (1 + ∑ S : V, (G.mult R p S : ℝ) * excess G Q z C S)
        ≤ ∑ p : G.Production R, z * Q R p * ∏ S : V, (1 + excess G Q z C S) ^ (G.mult R p S) :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (Finset.one_add_sum_mul_le_prod_pow hu0 (G.mult R p))
      (mul_nonneg (by linarith) (hQpos R p).le)
  rw [sum_row_eq hQp] at hsum
  rw [excess, if_pos hR, hkey]
  linarith

/-- **The branching surplus in the one-step bound on the excess**: a production with two references
adds the product of their excesses. Here `Q` is proper, strictly positive and subcritical, `z ≥ 1`,
and the rule `R₀` lies in a forward-closed set `C` on which the size transform at `z` is finite. -/
lemma le_excess_branch {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (hQp : G.IsProperLaw Q)
    (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp)) {z : ℝ} (hz : 1 ≤ z)
    {C : Finset V} (hfc : ∀ R ∈ C, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ C)
    (hfin : ∀ T ∈ C, sizeTransform G Q z T ≠ ⊤) {R₀ : V} (hR₀ : R₀ ∈ C) (p₀ : G.Production R₀)
    {S₁ S₂ : V} (htwo : ∀ i : V, Finset.twoSlot S₁ S₂ i ≤ G.mult R₀ p₀ i) :
    (z - 1) + z * (G.meanMatrix Q *ᵥ excess G Q z C) R₀
        + z * Q R₀ p₀ * (excess G Q z C S₁ * excess G Q z C S₂)
      ≤ excess G Q z C R₀ := by
  classical
  have hu0 := excess_nonneg hQp hsub hz hfin
  have hkey := toReal_sizeTransform_eq hQpos (by linarith) hfc hfin hR₀
  have hsum : ∑ p : G.Production R₀,
      (z * Q R₀ p * (1 + ∑ S : V, (G.mult R₀ p S : ℝ) * excess G Q z C S)
        + (if p = p₀ then
            z * Q R₀ p₀ * (excess G Q z C S₁ * excess G Q z C S₂) else 0))
        ≤ ∑ p : G.Production R₀, z * Q R₀ p * ∏ S : V, (1 + excess G Q z C S) ^ (G.mult R₀ p S)
            := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : p = p₀
    · subst hp
      rw [if_pos rfl]
      have := Finset.add_mul_le_prod_pow hu0 (G.mult R₀ p) S₁ S₂ htwo
      have hmul := mul_le_mul_of_nonneg_left this
        (mul_nonneg (by linarith : (0:ℝ) ≤ z) (hQpos R₀ p).le)
      nlinarith [hmul]
    · rw [if_neg hp, add_zero]
      exact mul_le_mul_of_nonneg_left
        (Finset.one_add_sum_mul_le_prod_pow hu0 (G.mult R₀ p))
        (mul_nonneg (by linarith) (hQpos R₀ p).le)
  rw [Finset.sum_add_distrib, sum_row_eq hQp, Finset.sum_ite_eq' Finset.univ p₀,
    if_pos (Finset.mem_univ p₀)] at hsum
  have hR₀eq : excess G Q z C R₀ = (sizeTransform G Q z R₀).toReal - 1 := if_pos hR₀
  rw [hR₀eq, hkey]
  linarith

/-! ### The excess is a supersolution -/

/-- **The excess dominates the powers of the mean matrix against it**, on a forward-closed set. Here
`Q` is proper, strictly positive and subcritical, `z ≥ 1` and the size transform at `z` is finite at
every rule of `C`. -/
lemma pow_mulVec_excess_le {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (hQp : G.IsProperLaw Q)
    (hsub : DerivationLaw.IsSubcritical (G.rowsLaw Q hQp)) {z : ℝ} (hz : 1 ≤ z)
    {C : Finset V} (hfcM : (G.meanMatrix Q).ForwardClosed (C : Set V))
    (hfc : ∀ R ∈ C, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ C)
    (hfin : ∀ T ∈ C, sizeTransform G Q z T ≠ ⊤) :
    ∀ (k : ℕ), ∀ R ∈ C, (G.meanMatrix Q ^ k *ᵥ excess G Q z C) R ≤ excess G Q z C R := by
  have hMnn := G.meanMatrix_nonneg (fun R p => (hQpos R p).le)
  have hu0 := excess_nonneg hQp hsub hz hfin
  have hone : ∀ R ∈ C, (G.meanMatrix Q *ᵥ excess G Q z C) R ≤ excess G Q z C R := by
    intro R hR
    have h := le_excess hQpos hQp hsub hz hfc hfin hR
    have hnn : 0 ≤ (G.meanMatrix Q *ᵥ excess G Q z C) R :=
      Matrix.mulVec_nonneg hMnn hu0 R
    nlinarith
  intro k
  induction k with
  | zero => intro R _; rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
      intro R hR
      have hexp : (G.meanMatrix Q ^ (k + 1) *ᵥ excess G Q z C) R
          = ∑ S : V, G.meanMatrix Q R S * (G.meanMatrix Q ^ k *ᵥ excess G Q z C) S :=
        Matrix.pow_succ_mulVec_apply_eq_sum _ _ k R
      refine le_trans (le_of_eq hexp) (le_trans (Finset.sum_le_sum fun S _ => ?_) (hone R hR))
      by_cases hS : S ∈ C
      · exact mul_le_mul_of_nonneg_left (ih S hS) (hMnn R S)
      · have : G.meanMatrix Q R S = 0 := by
          rcases lt_or_eq_of_le (hMnn R S) with h | h
          · exact absurd (hfcM R (Finset.mem_coe.2 hR) S h) (by simpa using hS)
          · exact h.symm
        simp [this]

/-! ### Convergence of the size transform below the growth rate -/

omit [DecidableEq V] in
/-- The stratum sums at grade one are at most the total derivation mass, hence finite, at a proper
law `Q`. -/
lemma strataSum_one_ne_top {G : Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (s : V) (n : ℕ) : G.strataSum Q s n 1 ≠ ⊤ := by
  classical
  rw [strataSum_eq_gradedSum Q hQp s n 1]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans (DerivationLaw.gradedSum_one_le_mass (G.rowsLaw Q hQp) n s)
      (DerivationLaw.mass_le_one (G.rowsLaw Q hQp) s))

omit [DecidableEq V] in
/-- **Below the reciprocal of a bound on the growth rate the size transform converges.** Here `Q` is
proper and `z > 0`. -/
lemma sizeTransform_ne_top_of_pressure_le {G : Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) {s : V} {z t : ℝ} (hz : 0 < z)
    (hP : G.pressure Q s 1 ≤ ((t : ℝ) : EReal)) (hzt : Real.log z + t < 0) :
    sizeTransform G Q z s ≠ ⊤ := by
  classical
  have hlog : (ENNReal.ofReal z).log = ((Real.log z : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal, if_neg (by linarith)]
  have hne : ∀ n : ℕ, ENNReal.ofReal z ^ n * G.strataSum Q s n 1 ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (strataSum_one_ne_top hQp s n)
  have hfun : (fun n : ℕ => ENNReal.ofReal z ^ n) * (fun n : ℕ => G.strataSum Q s n 1)
      = fun n : ℕ => ENNReal.ofReal z ^ n * G.strataSum Q s n 1 := funext fun _ => rfl
  have h1 : ExpGrowth.expGrowthSup (fun n : ℕ => ENNReal.ofReal z ^ n * G.strataSum Q s n 1)
      ≤ ((Real.log z : ℝ) : EReal) + ((t : ℝ) : EReal) := by
    rw [← hfun]
    refine le_trans (ExpGrowth.expGrowthSup_mul_le ?_ ?_) ?_
    · exact Or.inl (by rw [ExpGrowth.expGrowthSup_pow, hlog]; exact EReal.coe_ne_bot _)
    · exact Or.inl (by rw [ExpGrowth.expGrowthSup_pow, hlog]; exact EReal.coe_ne_top _)
    · rw [ExpGrowth.expGrowthSup_pow, hlog]
      have hP' : ExpGrowth.expGrowthSup (fun n : ℕ => G.strataSum Q s n 1)
          ≤ ((t : ℝ) : EReal) := by rw [← pressure_eq]; exact hP
      exact add_le_add le_rfl hP'
  rw [sizeTransform_eq_tsum_strataSum]
  refine ExpGrowth.tsum_ne_top_of_expGrowthSup_neg hne (lt_of_le_of_lt h1 ?_)
  rw [← EReal.coe_add, ← EReal.coe_zero]
  exact EReal.coe_lt_coe_iff.2 hzt

/-! ### The branching gap -/

/-- **The branching gap.** When the mean matrix of a priced law is strongly connected on the reach
of a start and some production there carries at least two references, the growth rate of the stratum
sums strictly exceeds the logarithm of the spectral radius on the reach. Here `G` is productive. -/
theorem log_componentRadius_lt_pressure {G : Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hconn : (G.meanMatrix Q).StronglyConnectedOn
      ((Condensation.downClosure G s : Finset V) : Set V))
    (hbranch : ∃ R ∈ Condensation.downClosure G s, ∃ p : G.Production R, 2 ≤ ∑ T : V, G.mult R p T)
        :
    ((Real.log (componentRadius (G.meanMatrix Q)
        (Condensation.downClosure G s)) : ℝ) : EReal) < G.pressure Q s 1 := by
  classical
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQpos R p).le
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hsub := BatchCollision.isSubcritical_rowsLaw hQ hQp
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQ0
  have hs : s ∈ Condensation.downClosure G s := (Condensation.mem_downClosure G s s).2 (Or.inl rfl)
  have hfcM : (G.meanMatrix Q).ForwardClosed
      ((Condensation.downClosure G s : Finset V) : Set V) := by
    have h := PathClassPressure.forwardClosed_downClosure Q 1 s
    rwa [poweredMatrix_one] at h
  have hfc : ∀ R ∈ Condensation.downClosure G s, ∀ (p : G.Production R) (S : V),
      G.mult R p S ≠ 0 → S ∈ Condensation.downClosure G s :=
    fun R hR p S hm => PoweredDivergence.mem_downClosure_of_mult hR hm
  obtain ⟨ρ, hρdef⟩ :
      ∃ r : ℝ, componentRadius (G.meanMatrix Q) (Condensation.downClosure G s) = r := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    obtain ⟨k, hk, hkp⟩ := hconn s (Finset.mem_coe.2 hs) s (Finset.mem_coe.2 hs)
    rw [← hρdef]
    exact Matrix.componentRadius_pos_of_pow_pos hMnn hfcM hs (by omega) hkp
  have hρ1 : ρ < 1 := by
    rw [← hρdef]
    exact componentRadius_lt_one_of_spectralRadius_lt_one hMnn
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) _
  obtain ⟨R₀, hR₀, p₀, hR₀2⟩ := hbranch
  obtain ⟨S₁, -, S₂, -, htwo⟩ :=
    Finset.exists_twoSlot_le (G.mult R₀ p₀) Finset.univ (by simpa using hR₀2)
  have hS₁ : S₁ ∈ Condensation.downClosure G s := hfc R₀ hR₀ p₀ S₁ (by
    have h := htwo S₁
    have h2 : 1 ≤ Finset.twoSlot S₁ S₂ S₁ := by simp [Finset.twoSlot]
    omega)
  have hS₂ : S₂ ∈ Condensation.downClosure G s := hfc R₀ hR₀ p₀ S₂ (by
    have h := htwo S₂
    have h2 : 1 ≤ Finset.twoSlot S₁ S₂ S₂ := by simp [Finset.twoSlot]
    omega)
  obtain ⟨b, hb, hbdd⟩ :=
    Matrix.exists_uniform_bound_of_subinvariant hMnn hconn hR₀ hS₁ hS₂ (hQpos R₀ p₀)
  obtain ⟨w, hwdef⟩ : ∃ x : ℝ, (1 - ρ) / (2 * (1 + ρ * b)) = x := ⟨_, rfl⟩
  have hden : (0 : ℝ) < 1 + ρ * b := by nlinarith
  have hw0 : 0 < w := by rw [← hwdef]; exact div_pos (by linarith) (by linarith)
  have hweq : w * (1 + ρ * b) = (1 - ρ) / 2 := by rw [← hwdef]; field_simp
  have hwlt : w < 1 - ρ := by
    have hexp : w * (1 + ρ * b) = w + w * (ρ * b) := by ring
    have hnn : 0 ≤ w * (ρ * b) := mul_nonneg hw0.le (mul_pos hρ0 hb).le
    linarith
  obtain ⟨z, hzdef⟩ : ∃ x : ℝ, (1 - w) / ρ = x := ⟨_, rfl⟩
  have hz1 : 1 < z := by rw [← hzdef, lt_div_iff₀ hρ0]; linarith
  have hzρ : z * ρ = 1 - w := by rw [← hzdef]; field_simp
  rw [hρdef]
  by_contra hcon
  rw [not_lt] at hcon
  have hzt : Real.log z + Real.log ρ < 0 := by
    rw [← Real.log_mul (by linarith) (ne_of_gt hρ0), hzρ]
    exact Real.log_neg (by linarith) (by linarith)
  have hfins : sizeTransform G Q z s ≠ ⊤ :=
    sizeTransform_ne_top_of_pressure_le hQp (by linarith) hcon hzt
  have hprop : ∀ {R T : V}, Condensation.ReachByStep G R T →
      sizeTransform G Q z R ≠ ⊤ → sizeTransform G Q z T ≠ ⊤ := by
    intro R T h
    induction h with
    | single hRT =>
        intro hR
        obtain ⟨p, hp⟩ := hRT
        exact sizeTransform_ne_top_of_mult hprod hQpos (by linarith) p hp hR
    | tail _ hUT ih =>
        intro hR
        obtain ⟨p, hp⟩ := hUT
        exact sizeTransform_ne_top_of_mult hprod hQpos (by linarith) p hp (ih hR)
  have hfin : ∀ T ∈ Condensation.downClosure G s, sizeTransform G Q z T ≠ ⊤ := by
    intro T hT
    rcases (Condensation.mem_downClosure G s T).1 hT with h | h
    · rw [h]; exact hfins
    · exact hprop h hfins
  have hu0 : ∀ T, 0 ≤ excess G Q z (Condensation.downClosure G s) T :=
    excess_nonneg hQp hsub hz1.le hfin
  have hupos : ∀ T ∈ Condensation.downClosure G s,
      z - 1 ≤ excess G Q z (Condensation.downClosure G s) T :=
    fun T hT => sub_one_le_excess hQp hsub hz1.le hfin hT
  have hstep : ∀ R ∈ Condensation.downClosure G s,
      (z - 1) + z * (G.meanMatrix Q *ᵥ excess G Q z (Condensation.downClosure G s)) R
        ≤ excess G Q z (Condensation.downClosure G s) R :=
    fun R hR => le_excess hQpos hQp hsub hz1.le hfc hfin hR
  have hbr := le_excess_branch hQpos hQp hsub hz1.le hfc hfin hR₀ p₀ htwo
  have hiter := pow_mulVec_excess_le hQpos hQp hsub hz1.le hfcM hfc hfin
  have hMu0 : 0 ≤ (G.meanMatrix Q *ᵥ excess G Q z (Condensation.downClosure G s)) R₀ :=
    Matrix.mulVec_nonneg hMnn hu0 R₀
  have huR₀pos : 0 < excess G Q z (Condensation.downClosure G s) R₀ :=
    lt_of_lt_of_le (by linarith) (hupos R₀ hR₀)
  have hsurplus : Q R₀ p₀ * (excess G Q z (Condensation.downClosure G s) S₁
      * excess G Q z (Condensation.downClosure G s) S₂)
        ≤ excess G Q z (Condensation.downClosure G s) R₀ := by
    have hnn : 0 ≤ z * (G.meanMatrix Q *ᵥ excess G Q z (Condensation.downClosure G s)) R₀ :=
      mul_nonneg (by linarith) hMu0
    have hpp : 0 ≤ Q R₀ p₀ * (excess G Q z (Condensation.downClosure G s) S₁
        * excess G Q z (Condensation.downClosure G s) S₂) :=
      mul_nonneg (hQ0 R₀ p₀) (mul_nonneg (hu0 S₁) (hu0 S₂))
    nlinarith
  have hall : ∀ R ∈ Condensation.downClosure G s,
      excess G Q z (Condensation.downClosure G s) R ≤ b :=
    hbdd _ hu0 (fun k R hR => hiter k R hR) hsurplus huR₀pos
  obtain ⟨θ₀, hθ₀def⟩ : ∃ x : ℝ, (1 - (z - 1) / b) / z = x := ⟨_, rfl⟩
  have hzm1 : z - 1 = (1 - w - ρ) / ρ := by rw [← hzdef]; field_simp
  have hkey1 : w * b < z - 1 := by
    rw [hzm1, lt_div_iff₀ hρ0]
    nlinarith
  have hθ₀lt : θ₀ < ρ := by
    rw [← hθ₀def, div_lt_iff₀ (by linarith : (0 : ℝ) < z)]
    have hzr : ρ * z = 1 - w := by rw [mul_comm]; exact hzρ
    rw [hzr]
    have hlt : w < (z - 1) / b := by rw [lt_div_iff₀ hb]; linarith
    linarith
  have hMle : ∀ R ∈ Condensation.downClosure G s,
      (G.meanMatrix Q *ᵥ excess G Q z (Condensation.downClosure G s)) R
        ≤ max θ₀ 0 * excess G Q z (Condensation.downClosure G s) R := by
    intro R hR
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left θ₀ 0) (hu0 R))
    have h1 := hstep R hR
    have h2 := hall R hR
    have h3 := hu0 R
    have hexpand : θ₀ * excess G Q z (Condensation.downClosure G s) R
        = (excess G Q z (Condensation.downClosure G s) R
            - (z - 1) * excess G Q z (Condensation.downClosure G s) R / b) / z := by
      rw [← hθ₀def]
      field_simp
    rw [hexpand, le_div_iff₀ (by linarith : (0 : ℝ) < z)]
    have h4 : (z - 1) * excess G Q z (Condensation.downClosure G s) R / b ≤ z - 1 := by
      rw [div_le_iff₀ hb]
      nlinarith
    nlinarith
  have hfinal := componentRadius_le_of_supersolution hMnn hfcM
    (fun T hT => lt_of_lt_of_le (by linarith) (hupos T hT)) (le_max_right θ₀ 0) hMle ⟨s, hs⟩
  rw [hρdef] at hfinal
  exact absurd hfinal (not_le.2 (max_lt hθ₀lt hρ0))

/-! ### The dichotomy at grade one -/

/-- **Among strongly connected reaches, exactness at grade one holds exactly on the path class.**
Here `Q` is drawn rows and `G` is productive. -/
theorem pressure_one_eq_iff_isPathClassFrom {G : Skeleton V}
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (hconn : (G.meanMatrix Q).StronglyConnectedOn
      ((Condensation.downClosure G s : Finset V) : Set V)) :
    (G.pressure Q s 1 = ((Real.log (componentRadius (G.meanMatrix Q)
        (Condensation.downClosure G s)) : ℝ) : EReal) ↔ Condensation.IsPathClassFrom G s) := by
  classical
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j :=
    G.meanMatrix_nonneg fun R p => (hQpos R p).le
  have hs : s ∈ Condensation.downClosure G s := (Condensation.mem_downClosure G s s).2 (Or.inl rfl)
  have hfcM : (G.meanMatrix Q).ForwardClosed
      ((Condensation.downClosure G s : Finset V) : Set V) := by
    have h := PathClassPressure.forwardClosed_downClosure Q 1 s
    rwa [poweredMatrix_one] at h
  constructor
  · intro heq
    by_contra hnot
    rw [Condensation.IsPathClassFrom] at hnot
    push Not at hnot
    obtain ⟨R, hR, p, hp⟩ := hnot
    exact absurd heq
      (log_componentRadius_lt_pressure hprod hQ hconn ⟨R, hR, p, by omega⟩).ne'
  · intro hpath
    have hρ : 0 < componentRadius (G.poweredMatrix Q 1) (Condensation.downClosure G s) := by
      obtain ⟨k, hk, hkp⟩ := hconn s (Finset.mem_coe.2 hs) s (Finset.mem_coe.2 hs)
      rw [poweredMatrix_one]
      exact Matrix.componentRadius_pos_of_pow_pos hMnn hfcM hs (by omega) hkp
    have h := PathClassPressure.pressure_eq_log_componentRadius hprod hQpos zero_le_one
      hpath hρ
    rwa [poweredMatrix_one] at h

/-- **The path-class identity and the branching gap at a priced law.** At every start `s`: on the
path class the growth rate of the stratum sums is the logarithm of the spectral radius of the
powered transfer matrix on the reach wherever that radius is positive, and the size decay rate is
minus the logarithm of the mean matrix's radius on the reach whenever a cyclic component is
reachable; and when the mean matrix is strongly connected on the reach, a production with two
references makes the growth rate strictly larger, with equality exactly on the path class. Here `G`
is productive, and the order `β` of the powered transfer matrix is nonnegative. -/
theorem pathClassIdentity {G : Skeleton V} (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ((Condensation.IsPathClassFrom G s → ∀ β : ℝ, 0 ≤ β →
        0 < componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s) →
        G.pressure Q s β =
          ((Real.log (componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s)) : ℝ) :
            EReal)) ∧
      (Condensation.IsPathClassFrom G s → ¬ Condensation.IsAcyclicBelow G s →
        G.sizeDecayRate Q s =
          ((-Real.log (componentRadius (G.meanMatrix Q) (Condensation.downClosure G s)) : ℝ) :
            EReal))) ∧
    ((G.meanMatrix Q).StronglyConnectedOn (Condensation.downClosure G s : Set V) →
      ((∃ R ∈ Condensation.downClosure G s, ∃ p : G.Production R, 2 ≤ ∑ T, G.mult R p T) →
          ((Real.log (componentRadius (G.meanMatrix Q) (Condensation.downClosure G s)) : ℝ) :
            EReal) < G.pressure Q s 1) ∧
        (G.pressure Q s 1 =
            ((Real.log (componentRadius (G.meanMatrix Q) (Condensation.downClosure G s)) : ℝ) :
              EReal) ↔
          Condensation.IsPathClassFrom G s)) :=
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  ⟨⟨fun hpath _β hβ hρ =>
      PathClassPressure.pressure_eq_log_componentRadius hprod hQpos hβ hpath hρ,
    fun hpath hcyc =>
      PathClassPressure.sizeDecayRate_eq_neg_log_componentRadius hprod hQpos hpath hcyc⟩,
   fun hconn =>
    ⟨fun hb => log_componentRadius_lt_pressure hprod hQ hconn hb,
     pressure_one_eq_iff_isPathClassFrom hprod hQ hconn⟩⟩

end BranchingGap

end PricedGrammars
