/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.RuleCut
public import PricedGrammars.Pricing.MaskShares
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Pricing.MaskGatePricing

/-!
# The solver's objects at rules with countably many productions and on a finite skeleton

The finite solver runs the charged operator from zero and from a supersolution, prices a mask with
the production count kept, and solves in layers with priced-in values. This module states what holds
of these objects on a countable skeleton, and identifies them with the finite library's objects on
the countable skeleton of a finite skeleton.

At rules with countably many productions. At shares of share scale at most one at every rule (the
kept shares of a row cut among them), a vector `x` finite at every rule satisfies `x = Γ̄^γ_{P_x} +
G((1 - ms)·x) + 𝔥`: the expected charge of its pricing output, plus the potential under the output's
mean matrix of the share scale's deficit times `x`, plus the harmonic part, at a charge positive on
every production. So the least fixed point at the kept shares, where it is finite at every rule,
lies above the expected charge of its pricing output, by exactly the potential of the deficit where
the harmonic part vanishes. The layer operator at a set `V_sol` of rules with priced-in values `u`
on it carries the tolerance band of the finite layer, rule by rule: for `a, b > 0`, if the charge on
the productions of the rules off `V_sol` lies within `[a·γ, b·γ]` and the priced-in values within
`[a·Γ̄_m, b·Γ̄_m]`, its least fixed point lies below `b·Γ̄_m` by homogeneity, and under the positive
rule floor (RF) every fixed point of it lies above `a·Γ̄_m`.

On a finite skeleton, at a positive charge and positive shares. The iterates of the
countable charged operator from a nonnegative real vector are the finite synchronous run from it
read in `[0, ∞]`; a nonnegative real vector is a supersolution of the countable map exactly when it
is one of the finite map; and, for kept sets nonempty at every rule, the countable charged operator
at the kept shares is the finite production-count-kept operator on nonnegative real vectors, and
where the restricted grammar is productive its least fixed point is the finite production-count-kept
solved charge.

## Main definitions

* `CountableSkeleton.layerPhiAtShares` — the layer operator at `V_sol` and priced-in values `u`,
  on vectors over all rules: `u` on `V_sol`, the charged operator at the vector with `u` priced in
  elsewhere.

## Main results

* `CountableSkeleton.expectedCharge_add_potential_add_harmonicPart` — at a positive charge and
  shares of share scale at most one, every finite `x` is `Γ̄^γ_{P_x} + G((1 - ms)·x) + 𝔥_x`.
* `CountableSkeleton.expectedCharge_le_of_shareScale_le_one` — the same hypotheses give
  `Γ̄^γ_{P_x} ≤ x`.
* `CountableSkeleton.chargedLfp_keptShares_eq` — at a positive charge, shares of share
  scale at most one and kept sets, where the least fixed point `Y` at the kept shares is finite,
  `Y = Γ̄^γ_{P_Y} + G((1 - s_A)·Y) + 𝔥_Y`.
* `CountableSkeleton.layer_le_smul` — the layer's least fixed point lies below `b·Γ̄_m` when the
  layer's charge is at most `b·γ` and the priced-in values at most `b·Γ̄_m`, `b > 0`.
* `CountableSkeleton.smul_le_layer` — under (RF), every fixed point of the layer lies above `a·Γ̄_m`
  when the layer's charge is at least `a·γ` and the priced-in values at least `a·Γ̄_m`, `a > 0`.
* `CountableSkeleton.layer_band_supplied`, `CountableSkeleton.layer_band` — under (RF), for
  `0 ≤ ε < 1`, the band `[(1 - ε)Γ̄_m, (1 + ε)Γ̄_m]` with the charge supplied within the same
  relative error, and with the exact charge.
* `Skeleton.iterate_toCountableSkeleton` — on a finite skeleton, at a positive
  charge and positive shares, the countable iterates from a nonnegative vector are the finite
  synchronous run; `Skeleton.iterate_zero_toCountableSkeleton` from zero.
* `Skeleton.isSupersolution_toCountableSkeleton_iff` — a nonnegative vector is a supersolution of
  the countable map iff it is one of the finite map.
* `Skeleton.chargedPhiAtShares_keptShares_toCountableSkeleton`,
  `Skeleton.chargedLfp_keptShares_toCountableSkeleton` — at a positive charge, positive
  shares and kept sets nonempty at every rule, the countable charged operator at the kept shares is
  the finite production-count-kept operator; on a productive restricted grammar its least fixed
  point is the finite production-count-kept solved charge.
* `CountableSkeleton.tendsto_chargedLfp_keptShares_of_tendsto_charge` — along charges
  nondecreasing in `n`, equal to `γ` on the kept productions and tending to `∞` off them, at
  finite shares with (RF) at the first charge, the least fixed points increase to the least fixed
  point at the kept shares; no floor, no productivity, no finiteness of the rule set.
* `CountableSkeleton.pricingOutput_le_mul_div_charge` — below a bound `Y` on the least fixed point,
  a production's pricing output is at most `m_p·Y(R)/γ(p)`, so `O(1/γ_p)` along such charges.
* `Skeleton.tendsto_ofReal_chargedLfp_of_tendsto_charge` — on a productive finite skeleton
  at positive charges and shares, kept sets nonempty at every rule with a productive
  restricted grammar: the finite solved charges along such charges converge to the finite
  production-count-kept solved charge, derived from the countable statement.

## Modeling decisions

* **The layer lives on all rules.** The layer operator acts on vectors over every rule and holds
  the priced-in values `u` on `V_sol`; its fixed points are `u` on `V_sol` and, off `V_sol`, solve
  the pricing equations of the layer grammar whose references into `V_sol` are priced at `u` (the
  charge of a production plus its references into `V_sol` at `u` is the layer's charge). The
  layer grammar is not built as a skeleton; no theorem here is stated on it.
* **The layer's value is its least fixed point.** The upper half of the band is stated for the
  least fixed point; the lower half holds for every fixed point.
* **Embedding statements live in the finite namespace.** The identifications through the
  countable skeleton of a finite skeleton are stated in `PricedGrammars.Skeleton`, as are the
  agreement lemmas of `PricedGrammars/Countable/FiniteSkeleton.lean`; the finite shares `m` enter as
  `m / n_R`, so the finite operator at `m` is the countable map at the profile normalisation.
* **Shares of share scale at most one.** The over-report identity needs only `ms_R(m) ≤ 1`; at a
  fixed point of the charged operator finite and positive at every rule the pricing output is a
  probability row, and the identity then reads the expected charge of that law.

## Scope

The lower half of the band is proved under (RF) (a charge floor gives it at share scale at most
one); the upper half holds for the least fixed point of the layer only. The row band of the
supplied-charge form (rows within a factor `(1 + ε)/(1 - ε)`) and the chains of layers are not
stated. The rule truncation (whole rules priced at `+∞`) is not treated. The structural bounds of a
finite skeleton and of its countable skeleton follow independently chosen witness productions and
are not identified: the identification is of the iteration from a given supersolution. The limit of
the masked charges going to infinity is stated along sequences of charges; the finite library states
it along a real parameter. Its regime with rules that are not productive on the kept productions
(where expected charges diverge) is not treated, and the law in the limit is bounded (`O(1/γ_p)`)
but its convergence is not stated. This limit is a different one from the rule cut's `N → ∞`: at a
fixed kept set it reaches the fixed point at the kept shares, not `Γ̄_m`
(`CountableSkeleton.RuleCutWitness.chargedLfp_thirdShares`).

## Tags

countable skeleton, solver, iteration, supersolution, production count kept, kept shares,
over-report, harmonic part, layer, tolerance band, finite skeleton
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The over-report of a fixed point at share scale at most one -/

/-- **A finite vector is the expected charge of its pricing output, plus the potential of the
share scale's deficit, plus the harmonic part**: at a charge positive on every production and
shares of share scale at most one at every rule, every `x` finite at every rule satisfies
`x = Γ̄^γ_{P_x} + G((1 - ms)·x) + 𝔥_x`, `G` the potential of the output's mean matrix. -/
theorem expectedCharge_add_potential_add_harmonicPart {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hfin : ∀ S, x S ≠ ⊤) :
    G.expectedCharge γ (G.pricingOutput γ m x) +
        (G.meanMatrix (G.pricingOutput γ m x)).potential (fun R => (1 - G.shareScale m R) * x R) +
        G.harmonicPart γ m x = x := by
  set K := G.meanMatrix (G.pricingOutput γ m x)
  set d := G.chargePerNode γ (G.pricingOutput γ m x)
  set ζ : V → ℝ≥0∞ := fun R => (1 - G.shareScale m R) * x R
  have hx : x = (d + ζ) + K • x := by
    funext R
    have h := chargePerNode_add_meanMatrix_smul_pricingOutput (m := m) hγ hfin R
    rw [Pi.add_apply] at h
    rw [Pi.add_apply, Pi.add_apply, add_right_comm, h]
    simp only [ζ]
    rw [← add_mul, add_tsub_cancel_of_le (hms R), one_mul]
  have hpot : K.potential (d + ζ) = K.potential d + K.potential ζ := by
    funext R
    simp only [NonnegKernel.potential_apply, Pi.add_apply, smul_add]
    exact ENNReal.tsum_add
  have h := NonnegKernel.potential_add_harmonicPart hx
  rw [hpot] at h
  exact h

/-- **The expected charge of the pricing output lies below the vector** at share scale at most
one: at a positive charge, every `x` finite at every rule has `Γ̄^γ_{P_x} ≤ x`. -/
theorem expectedCharge_le_of_shareScale_le_one {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hfin : ∀ S, x S ≠ ⊤) :
    G.expectedCharge γ (G.pricingOutput γ m x) ≤ x := by
  conv_rhs => rw [← expectedCharge_add_potential_add_harmonicPart hγ hms hfin]
  exact le_self_add.trans le_self_add

/-- **The fixed point of the rule cut over-reports the expected charge of its law**: at a positive
charge, shares of share scale at most one and kept sets `A`, where the least fixed point `Y` at
the kept shares is finite at every rule, `Y = Γ̄^γ_{P_Y} + G((1 - s_A)·Y) + 𝔥_Y`, `s_A` the kept
share scale; in particular `Γ̄^γ_{P_Y} ≤ Y`. -/
theorem chargedLfp_keptShares_eq {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (A : ∀ R, Set (G.Production R))
    (hfin : ∀ S, G.chargedLfp γ (G.keptShares m A) S ≠ ⊤) :
    G.expectedCharge γ
        (G.pricingOutput γ (G.keptShares m A) (G.chargedLfp γ (G.keptShares m A))) +
      (G.meanMatrix (G.pricingOutput γ (G.keptShares m A)
          (G.chargedLfp γ (G.keptShares m A)))).potential
        (fun R => (1 - G.shareScale (G.keptShares m A) R) *
          G.chargedLfp γ (G.keptShares m A) R) +
      G.harmonicPart γ (G.keptShares m A) (G.chargedLfp γ (G.keptShares m A)) =
      G.chargedLfp γ (G.keptShares m A) :=
  expectedCharge_add_potential_add_harmonicPart hγ
    (fun R => (shareScale_keptShares_le m A R).trans (hms R)) hfin

/-! ### The layer and its tolerance band -/

open Classical in
variable (G) in
/-- **The layer operator** at a set `V_sol` of rules with priced-in values `u`: on a vector `x`
over all rules it is `u` on `V_sol` and, at a rule off `V_sol`, the charged operator at the vector
that is `u` on `V_sol` and `x` elsewhere. Off `V_sol` its fixed points solve the pricing equations
of the rules off `V_sol` with their references into `V_sol` priced at `u`; that layer grammar is not
built as a skeleton. -/
def layerPhiAtShares (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (Vsol : Set V) (u : V → ℝ≥0∞) : (V → ℝ≥0∞) →o (V → ℝ≥0∞) where
  toFun x := Vsol.piecewise u (G.chargedPhiAtShares γ m (Vsol.piecewise u x))
  monotone' x y hxy R := by
    dsimp only
    by_cases hR : R ∈ Vsol
    · rw [Set.piecewise_eq_of_mem _ _ _ hR, Set.piecewise_eq_of_mem _ _ _ hR]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR, Set.piecewise_eq_of_notMem _ _ _ hR]
      refine (G.chargedPhiAtShares γ m).monotone (fun S => ?_) R
      by_cases hS : S ∈ Vsol
      · rw [Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS, Set.piecewise_eq_of_notMem _ _ _ hS]
        exact hxy S

open Classical in
/-- Unfolding the layer operator. -/
theorem layerPhiAtShares_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (Vsol : Set V) (u x : V → ℝ≥0∞) :
    G.layerPhiAtShares γ m Vsol u x =
      Vsol.piecewise u (G.chargedPhiAtShares γ m (Vsol.piecewise u x)) := rfl

/-- The charged operator at one rule is monotone in the charge of that rule's productions. -/
theorem chargedPhiAtShares_apply_mono_charge {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) {R : V} (h : ∀ p, γ R p ≤ γ' R p) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ' m x R := by
  simp only [chargedPhiAtShares_apply_eq_weightedHarmonicMean]
  exact ENNReal.monotone_weightedHarmonicMean _ fun p =>
    add_le_add (ENNReal.coe_le_coe.mpr (h p)) le_rfl

/-- **The upper half of the band, by homogeneity**: if `b > 0`, the charge `γ̂` on the layer's
productions is at most `b·γ` and the priced-in values are at most `b·Γ̄_m` on `V_sol`, the least
fixed point of the layer at `γ̂` lies below `b·Γ̄_m`; no other hypothesis. -/
theorem layer_le_smul {γ γh : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {Vsol : Set V} {u : V → ℝ≥0∞} {b : ℝ≥0} (hb : 0 < b)
    (hγh : ∀ R ∉ Vsol, ∀ p, γh R p ≤ b * γ R p)
    (hu : ∀ S ∈ Vsol, u S ≤ b * G.chargedLfp γ m S) :
    OrderHom.lfp (G.layerPhiAtShares γh m Vsol u) ≤ (b : ℝ≥0∞) • G.chargedLfp γ m := by
  classical
  refine OrderHom.lfp_le _ fun R => ?_
  rw [layerPhiAtShares_apply]
  by_cases hR : R ∈ Vsol
  · simp only [Set.piecewise, hR, if_true]
    exact hu R hR
  · simp only [Set.piecewise, hR, if_false]
    have hle : Vsol.piecewise u ((b : ℝ≥0∞) • G.chargedLfp γ m) ≤
        (b : ℝ≥0∞) • G.chargedLfp γ m := fun S => by
      by_cases hS : S ∈ Vsol
      · simp only [Set.piecewise, hS, if_true]
        exact hu S hS
      · simp [Set.piecewise, hS]
    calc G.chargedPhiAtShares γh m (Vsol.piecewise u ((b : ℝ≥0∞) • G.chargedLfp γ m)) R
        ≤ G.chargedPhiAtShares (b • γ) m
            (Vsol.piecewise u ((b : ℝ≥0∞) • G.chargedLfp γ m)) R :=
          chargedPhiAtShares_apply_mono_charge m _ fun p => hγh R hR p
      _ ≤ G.chargedPhiAtShares (b • γ) m ((b : ℝ≥0∞) • G.chargedLfp γ m) R :=
          (G.chargedPhiAtShares (b • γ) m).monotone hle R
      _ = ((b : ℝ≥0∞) • G.chargedLfp γ m) R := by
          rw [chargedPhiAtShares_smul γ m hb, chargedPhiAtShares_chargedLfp]

/-- **The lower half of the band**: under the positive rule floor (RF) at shares `m`, if `a > 0`,
the charge `γ̂` on the layer's productions is at least `a·γ` and the priced-in values are at least
`a·Γ̄_m` on `V_sol`, every fixed point of the layer at `γ̂` lies above `a·Γ̄_m`. -/
theorem smul_le_layer {γ γh : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hRF : G.HasPositiveRuleFloor γ m) {Vsol : Set V} {u : V → ℝ≥0∞} {a : ℝ≥0} (ha : 0 < a)
    (hγh : ∀ R ∉ Vsol, ∀ p, a * γ R p ≤ γh R p)
    (hu : ∀ S ∈ Vsol, a * G.chargedLfp γ m S ≤ u S) {z : V → ℝ≥0∞}
    (hz : G.layerPhiAtShares γh m Vsol u z = z) :
    (a : ℝ≥0∞) • G.chargedLfp γ m ≤ z := by
  classical
  set L := G.layerPhiAtShares γh m Vsol u
  set Φ := G.chargedPhiAtShares γ m
  have hΓ : ∀ n S, Φ^[n] 0 S ≤ G.chargedLfp γ m S := fun n S =>
    (iterate_zero_le_and_le_iterate_top γ m (chargedPhiAtShares_chargedLfp γ m) n).1 S
  have hiter : ∀ n, (a : ℝ≥0∞) • Φ^[n] 0 ≤ L^[n] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro R
      by_cases hR : R ∈ Vsol
      · simp only [L, layerPhiAtShares_apply, Set.piecewise, hR, if_true, Pi.smul_apply,
          smul_eq_mul]
        refine le_trans ?_ (hu R hR)
        have h := hΓ (n + 1) R
        rw [Function.iterate_succ_apply'] at h
        gcongr
      · simp only [L, layerPhiAtShares_apply, Set.piecewise, hR, if_false]
        have hle : (a : ℝ≥0∞) • Φ^[n] 0 ≤ Vsol.piecewise u (L^[n] 0) := fun S => by
          by_cases hS : S ∈ Vsol
          · simp only [Set.piecewise, hS, if_true, Pi.smul_apply, smul_eq_mul]
            exact le_trans (by gcongr; exact hΓ n S) (hu S hS)
          · simp only [Set.piecewise, hS, if_false]
            exact ih S
        calc ((a : ℝ≥0∞) • Φ (Φ^[n] 0)) R = G.chargedPhiAtShares (a • γ) m
              ((a : ℝ≥0∞) • Φ^[n] 0) R := by rw [chargedPhiAtShares_smul γ m ha]
          _ ≤ G.chargedPhiAtShares (a • γ) m (Vsol.piecewise u (L^[n] 0)) R :=
              (G.chargedPhiAtShares (a • γ) m).monotone hle R
          _ ≤ G.chargedPhiAtShares γh m (Vsol.piecewise u (L^[n] 0)) R :=
              chargedPhiAtShares_apply_mono_charge m _ fun p => hγh R hR p
  have hz' : ∀ n, L^[n] 0 ≤ z := fun n =>
    ((L.monotone.iterate n) zero_le).trans_eq (Function.iterate_fixed hz n)
  intro R
  rw [chargedLfp_eq_iSup_iterate hRF, Pi.smul_apply, iSup_apply, smul_eq_mul,
    ENNReal.mul_iSup]
  exact iSup_le fun n => (hiter n R).trans (hz' n R)

/-- **The tolerance band with the charge supplied with error**: under the positive rule floor (RF)
at shares `m`, for `0 ≤ ε < 1`, if the charge `γ̂` on the layer's productions lies within `[(1 -
ε)γ, (1 + ε)γ]` and the priced-in values within `[(1 - ε)Γ̄_m, (1 + ε)Γ̄_m]` on `V_sol`, the least
fixed point of the layer at `γ̂` lies within `[(1 - ε)Γ̄_m, (1 + ε)Γ̄_m]`, and every fixed point
lies above `(1 - ε)Γ̄_m`. -/
theorem layer_band_supplied {γ γh : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hRF : G.HasPositiveRuleFloor γ m) {Vsol : Set V} {u : V → ℝ≥0∞} {ε : ℝ≥0} (hε : ε < 1)
    (hγh : ∀ R ∉ Vsol, ∀ p, (1 - ε) * γ R p ≤ γh R p ∧ γh R p ≤ (1 + ε) * γ R p)
    (hu : ∀ S ∈ Vsol, ((1 - ε : ℝ≥0) : ℝ≥0∞) * G.chargedLfp γ m S ≤ u S ∧
      u S ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) * G.chargedLfp γ m S) :
    (((1 - ε : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m ≤
        OrderHom.lfp (G.layerPhiAtShares γh m Vsol u) ∧
      OrderHom.lfp (G.layerPhiAtShares γh m Vsol u) ≤
        ((1 + ε : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m) ∧
      ∀ z, G.layerPhiAtShares γh m Vsol u z = z →
        ((1 - ε : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m ≤ z :=
  ⟨⟨smul_le_layer hRF (tsub_pos_of_lt hε) (fun R hR p => (hγh R hR p).1) (fun S hS => (hu S hS).1)
      (OrderHom.map_lfp _),
    layer_le_smul (add_pos_of_pos_of_nonneg one_pos zero_le) (fun R hR p => (hγh R hR p).2)
      fun S hS => (hu S hS).2⟩,
    fun _ hz => smul_le_layer hRF (tsub_pos_of_lt hε) (fun R hR p => (hγh R hR p).1)
      (fun S hS => (hu S hS).1) hz⟩

/-- **The tolerance band** with the exact charge: under the positive rule floor (RF) at shares `m`,
for `0 ≤ ε < 1`, if the priced-in values lie within `[(1 - ε)Γ̄_m, (1 + ε)Γ̄_m]` on `V_sol`, the
least fixed point of the layer lies within `[(1 - ε)Γ̄_m, (1 + ε)Γ̄_m]`, and every fixed point lies
above `(1 - ε)Γ̄_m`. -/
theorem layer_band {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hRF : G.HasPositiveRuleFloor γ m) {Vsol : Set V} {u : V → ℝ≥0∞} {ε : ℝ≥0} (hε : ε < 1)
    (hu : ∀ S ∈ Vsol, ((1 - ε : ℝ≥0) : ℝ≥0∞) * G.chargedLfp γ m S ≤ u S ∧
      u S ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) * G.chargedLfp γ m S) :
    (((1 - ε : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m ≤
        OrderHom.lfp (G.layerPhiAtShares γ m Vsol u) ∧
      OrderHom.lfp (G.layerPhiAtShares γ m Vsol u) ≤
        ((1 + ε : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m) ∧
      ∀ z, G.layerPhiAtShares γ m Vsol u z = z →
        ((1 - ε : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m ≤ z :=
  layer_band_supplied hRF hε (fun _ _ _ =>
    ⟨mul_le_of_le_one_left zero_le tsub_le_self, le_mul_of_one_le_left zero_le le_self_add⟩) hu

/-! ### The masked charges going to infinity -/

/-- **Charging the masked productions to infinity identifies the rule cut's fixed point**: along
charges `γ_n` nondecreasing in `n`, equal to `γ` on the kept productions `A(R)` and tending to `∞`
on every other production, at shares `m` finite at every production with the positive rule floor
(RF) at `γ_0`, the least fixed points `Γ̄_{γ_n, m}` increase to the least fixed point at the kept
shares `Γ̄_{γ, m^A}`, at every rule. -/
theorem tendsto_chargedLfp_keptShares_of_tendsto_charge
    {γ : ∀ R, G.Production R → ℝ≥0} {γs : ℕ → ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {A : ∀ R, Set (G.Production R)}
    (hm : ∀ R p, m R p ≠ ⊤) (hmono : ∀ n n', n ≤ n' → ∀ R p, γs n R p ≤ γs n' R p)
    (hkept : ∀ n R, ∀ p ∈ A R, γs n R p = γ R p)
    (hlim : ∀ R, ∀ p ∉ A R, Tendsto (fun n => (γs n R p : ℝ≥0∞)) atTop (𝓝 ⊤))
    (hRF : G.HasPositiveRuleFloor (γs 0) m) (R : V) :
    Monotone (fun n => G.chargedLfp (γs n) m) ∧
      Tendsto (fun n => G.chargedLfp (γs n) m R) atTop
        (𝓝 (G.chargedLfp γ (G.keptShares m A) R)) := by
  classical
  set Y := fun n => G.chargedLfp (γs n) m with hYdef
  set YA := G.chargedLfp γ (G.keptShares m A) with hYA
  have hYmono : Monotone Y := fun _ _ hnn' =>
    OrderHom.lfp.monotone fun x => chargedPhiAtShares_mono_charge (hmono _ _ hnn') m x
  -- each charged system lies below the rule cut
  have hkeptterm : ∀ n (x : V → ℝ≥0∞) (R : V) (p : G.Production R),
      G.keptShares m A R p / G.prodCharge γ x p ≤ m R p / G.prodCharge (γs n) x p := by
    intro n x R p
    rw [keptShares_apply]
    by_cases hp : p ∈ A R
    · rw [Set.indicator_of_mem hp]
      have : G.prodCharge (γs n) x p = G.prodCharge γ x p := by
        simp only [prodCharge, hkept n R p hp]
      rw [this]
    · rw [Set.indicator_of_notMem hp, ENNReal.zero_div]
      exact zero_le
  have hle : ∀ n, Y n ≤ YA := fun n =>
    chargedLfp_le_of_isSupersolution (fun R => by
      refine le_of_le_of_eq ?_ (congrFun (chargedPhiAtShares_chargedLfp γ _) R)
      exact ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => hkeptterm n YA R p))
  set L := ⨆ n, Y n with hL
  -- the limit is a supersolution of the rule cut
  have hsup : G.chargedPhiAtShares γ (G.keptShares m A) L ≤ L := by
    intro R
    set a := fun n => ∑' p, G.keptShares m A R p / G.prodCharge γ (Y n) p
    set b := fun n => ∑' p, (A R)ᶜ.indicator (fun p => m R p / (γs n R p : ℝ≥0∞)) p
    have hab : ∀ n, (L R)⁻¹ ≤ a n + b n := by
      intro n
      have hfix := congrFun (chargedPhiAtShares_chargedLfp (γs n) m) R
      rw [chargedPhiAtShares_apply] at hfix
      calc (L R)⁻¹ ≤ (Y n R)⁻¹ := ENNReal.inv_le_inv.mpr ((le_iSup Y n) R)
        _ = ∑' p, m R p / G.prodCharge (γs n) (Y n) p := by
            change (G.chargedLfp (γs n) m R)⁻¹ = _
            rw [← hfix, inv_inv]
        _ ≤ a n + b n := by
            rw [← ENNReal.tsum_add]
            refine ENNReal.tsum_le_tsum fun p => ?_
            by_cases hp : p ∈ A R
            · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero,
                keptShares_apply, Set.indicator_of_mem hp]
              have : G.prodCharge (γs n) (Y n) p = G.prodCharge γ (Y n) p := by
                simp only [prodCharge, hkept n R p hp]
              rw [this]
            · rw [Set.indicator_of_mem (Set.mem_compl hp)]
              exact le_add_left (ENNReal.div_le_div_left (le_prodCharge _ _ p) _)
    -- the kept part decreases to its value at the limit
    have hfin0 : ∑' p, G.keptShares m A R p / G.prodCharge γ (Y 0) p ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hRF R) (ENNReal.tsum_le_tsum fun p => ?_)
      exact (hkeptterm 0 (Y 0) R p).trans (ENNReal.div_le_div_left (le_prodCharge _ _ p) _)
    have hanti : ∀ p, Antitone fun n => G.keptShares m A R p / G.prodCharge γ (Y n) p :=
      fun p _ _ hnn' => ENNReal.div_le_div_left (prodCharge_mono γ (hYmono hnn') p) _
    have hlimit : ∀ p, ⨅ n, G.keptShares m A R p / G.prodCharge γ (Y n) p =
        G.keptShares m A R p / G.prodCharge γ L p := by
      intro p
      rw [hL, prodCharge_iSup γ hYmono p]
      by_cases h0 : G.keptShares m A R p = 0
      · simp [h0]
      have htop : G.keptShares m A R p ≠ ⊤ :=
        ne_top_of_le_ne_top (hm R p) (keptShares_le m A R p)
      simp only [div_eq_mul_inv, ENNReal.inv_iSup]
      exact (ENNReal.mul_iInf_of_ne h0 htop).symm
    have ha : Tendsto a atTop (𝓝 (∑' p, G.keptShares m A R p / G.prodCharge γ L p)) := by
      have h := ENNReal.tsum_iInf_of_antitone hanti hfin0
      simp only [hlimit] at h
      rw [h]
      exact tendsto_atTop_iInf fun _ _ hnn' => ENNReal.tsum_le_tsum fun p => hanti p hnn'
    -- the masked part tends to zero
    have hb : Tendsto b atTop (𝓝 0) := by
      have h := ENNReal.tendsto_tsum_of_dominated_convergence (l := atTop) (g := fun _ => 0)
        (f := fun n p => (A R)ᶜ.indicator (fun p => m R p / (γs n R p : ℝ≥0∞)) p)
        (b := fun p => m R p / (γs 0 R p : ℝ≥0∞)) (hRF R)
        (Eventually.of_forall fun n p => by
          by_cases hp : p ∈ A R
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
            exact zero_le
          · rw [Set.indicator_of_mem (Set.mem_compl hp)]
            exact ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr (hmono 0 n n.zero_le R p)) _)
        (fun p => by
          by_cases hp : p ∈ A R
          · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
            exact tendsto_const_nhds
          · simp only [Set.indicator_of_mem (Set.mem_compl hp)]
            have h := ENNReal.Tendsto.div (tendsto_const_nhds (x := m R p))
              (Or.inr ENNReal.top_ne_zero) (hlim R p hp) (Or.inr (hm R p))
            rwa [ENNReal.div_top] at h)
      simpa using h
    have hlimab := ha.add hb
    rw [add_zero] at hlimab
    have hLle : (L R)⁻¹ ≤ ∑' p, G.keptShares m A R p / G.prodCharge γ L p :=
      ge_of_tendsto' hlimab hab
    rw [chargedPhiAtShares_apply]
    exact ENNReal.inv_le_iff_inv_le.mpr hLle
  have heq : L = YA := le_antisymm (iSup_le hle) (chargedLfp_le_of_isSupersolution hsup)
  refine ⟨hYmono, ?_⟩
  rw [← heq, hL, iSup_apply]
  exact tendsto_atTop_iSup fun _ _ hnn' => hYmono hnn' R

/-- **A masked production's row entry is `O(1/γ_p)`**: if `Γ̄_{γ', m} ≤ Y` at the rule, the
pricing output at `Γ̄_{γ', m}` is at most `m_p·Y(R)/γ'(p)` at every production. -/
theorem pricingOutput_le_mul_div_charge {γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {Y : V → ℝ≥0∞} {R : V}
    (hY : G.chargedLfp γ' m R ≤ Y R) (p : G.Production R) :
    G.pricingOutput γ' m (G.chargedLfp γ' m) R p ≤ m R p * Y R / γ' R p := by
  rw [pricingOutput_apply]
  exact ENNReal.div_le_div (by gcongr) (le_prodCharge _ _ p)

end CountableSkeleton

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### On a finite skeleton: the runs and the production-count-kept operator -/

/-- **The countable iterates are the finite synchronous run**: on a finite skeleton,
at a positive charge and positive shares, the iterates of the countable charged operator from a
nonnegative real vector `x₀` read in `[0, ∞]` are the finite synchronous run from `x₀`, read in
`[0, ∞]`. -/
theorem iterate_toCountableSkeleton [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (n : ℕ) :
    ((G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
        (G.toCountableShares m))^[n] (fun S => ENNReal.ofReal (x₀ S)) =
      fun R => ENNReal.ofReal (G.chargedIter γ m (fun _ => Finset.univ) x₀ n R) := by
  rw [chargedIter_univ_eq_iterate]
  have hnn : ∀ k S, 0 ≤ (G.chargedPhiAtShares γ m)^[k] x₀ S := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ihk =>
      intro S
      rw [Function.iterate_succ_apply']
      exact chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) ihk S
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, chargedPhiAtShares_toCountableSkeleton hγ hm (hnn n),
      Function.iterate_succ_apply']

/-- **The countable iterates from zero are the finite from-below run**: on a finite skeleton, at a
positive charge and positive shares, `Φ^n(0)` of the countable skeleton is the finite
synchronous run from `0`, read in `[0, ∞]`. -/
theorem iterate_zero_toCountableSkeleton [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (n : ℕ) :
    ((G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
        (G.toCountableShares m))^[n] 0 =
      fun R => ENNReal.ofReal (G.chargedIter γ m (fun _ => Finset.univ) 0 n R) := by
  have h := iterate_toCountableSkeleton hγ hm (x₀ := 0) (fun _ => le_rfl) n
  simp only [Pi.zero_apply, ENNReal.ofReal_zero] at h
  exact h

/-- **Supersolutions agree**: on a finite skeleton, at a positive charge and positive
shares, a nonnegative real vector read in `[0, ∞]` is a supersolution of the countable charged
operator iff it is a supersolution of the finite one. -/
theorem isSupersolution_toCountableSkeleton_iff {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {y : V → ℝ}
    (hy : ∀ S, 0 ≤ y S) :
    (G.toCountableSkeleton).IsSupersolution (G.toCountableCharge γ)
        (G.toCountableShares m) (fun S => ENNReal.ofReal (y S)) ↔
      G.IsSupersolution γ m y := by
  rw [CountableSkeleton.IsSupersolution, chargedPhiAtShares_toCountableSkeleton hγ hm hy]
  refine ⟨fun h => ⟨hy, fun R => ?_⟩, fun h R => ENNReal.ofReal_le_ofReal (h.2 R)⟩
  exact (ENNReal.ofReal_le_ofReal_iff (hy R)).mp (h R)

/-- **The charged operator at the kept shares is the production-count-kept operator**: on a finite
skeleton, at a positive charge, positive shares and kept sets `A` nonempty at every
rule, the countable charged operator at the kept shares of `m / n_R`, applied to a nonnegative real
vector read in `[0, ∞]`, is the finite operator `n_R / Σ_{p ∈ A(R)} m_p·γ_x(p)⁻¹` read in
`[0, ∞]`. -/
theorem chargedPhiAtShares_keptShares_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Finset (G.Production R)} (hA : ∀ R, (A R).Nonempty) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
        ((G.toCountableSkeleton).keptShares (G.toCountableShares m) fun R => ↑(A R))
        (fun S => ENNReal.ofReal (x S)) =
      fun R => ENNReal.ofReal (G.productionCountKeptPhi γ m A x R) := by
  classical
  funext R
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hw := fun p : G.Production R => prodCharge_pos_of_pos_charge hγ hx p
  have hterm : ∀ p : G.Production R,
      (G.toCountableSkeleton).keptShares (G.toCountableShares m) (fun R => ↑(A R)) R p /
          (G.toCountableSkeleton).prodCharge (G.toCountableCharge γ)
            (fun S => ENNReal.ofReal (x S)) p =
        if p ∈ A R then ENNReal.ofReal (m R p * (G.prodCharge γ x p)⁻¹ / G.n R) else 0 := by
    intro p
    rw [CountableSkeleton.keptShares_apply]
    by_cases hp : p ∈ A R
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hp), if_pos hp,
        prodCharge_toCountableSkeleton (fun R p => (hγ R p).le) hx, toCountableShares_apply,
        ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_mul (hm R p).le,
        ENNReal.ofReal_inv_of_pos (hw p), ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv, mul_right_comm]
    · rw [Set.indicator_of_notMem (fun h => hp (Finset.mem_coe.mp h)), if_neg hp,
        ENNReal.zero_div]
  have hsum : 0 < ∑ p ∈ A R, m R p * (G.prodCharge γ x p)⁻¹ / G.n R := by
    obtain ⟨p, hp⟩ := hA R
    exact Finset.sum_pos (fun p _ => div_pos (mul_pos (hm R p) (inv_pos.mpr (hw p))) hn) ⟨p, hp⟩
  rw [CountableSkeleton.chargedPhiAtShares_apply, tsum_fintype,
    Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_ite_mem, Finset.univ_inter,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => div_nonneg (mul_nonneg (hm R p).le
      (inv_pos.mpr (hw p)).le) hn.le,
    ← ENNReal.ofReal_inv_of_pos hsum, G.productionCountKeptPhi_apply _ _ _ _,
    ← Finset.sum_div, inv_div]

/-- **The least fixed point at the kept shares is the production-count-kept solved charge**:
on a finite skeleton, at a positive charge, positive shares and kept sets `A`
nonempty at every rule whose restricted grammar is productive, the least fixed point of the
countable charged operator at the kept shares of `m / n_R` is the finite production-count-kept
solved charge read in `[0, ∞]`. -/
theorem chargedLfp_keptShares_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Finset (G.Production R)} (hA : ∀ R, (A R).Nonempty)
    (hprod : (G.maskSub ⟨A, hA⟩).Productive) :
    (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
        ((G.toCountableSkeleton).keptShares (G.toCountableShares m) fun R => ↑(A R)) =
      fun R => ENNReal.ofReal (G.productionCountKeptChargedLfp γ m A R) := by
  set Y := G.productionCountKeptChargedLfp γ m A
  set F := (G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
    ((G.toCountableSkeleton).keptShares (G.toCountableShares m) fun R => ↑(A R))
  have hnn : ∀ k R, 0 ≤ ((G.productionCountKeptPhi γ m A)^[k] 0) R := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro R
      rw [Function.iterate_succ_apply', G.productionCountKeptPhi_apply _ _ _ _]
      exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ =>
        mul_nonneg (hm R p).le (inv_nonneg.mpr (prodCharge_pos_of_pos_charge hγ ih p).le))
  have hY0 : ∀ R, 0 ≤ Y R := fun R => Real.iSup_nonneg fun k => hnn k R
  set Ψ := G.productionCountKeptPhi γ m A
  have hfix : F (fun R => ENNReal.ofReal (Y R)) = fun R => ENNReal.ofReal (Y R) := by
    rw [chargedPhiAtShares_keptShares_toCountableSkeleton hγ hm hA hY0,
      MaskChargeLimit.productionCountKeptPhi_productionCountKeptChargedLfp hγ hm hprod]
  have hle : (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
      ((G.toCountableSkeleton).keptShares (G.toCountableShares m) fun R => ↑(A R)) ≤
      fun R => ENNReal.ofReal (Y R) := OrderHom.lfp_le _ hfix.le
  -- the finite iterates from zero, read in `[0, ∞]`, are the countable iterates
  have hiter : ∀ k, F^[k] 0 = fun R => ENNReal.ofReal ((Ψ^[k] 0) R) := by
    intro k
    induction k with
    | zero => funext R; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, chargedPhiAtShares_keptShares_toCountableSkeleton
        hγ hm hA (hnn k), Function.iterate_succ_apply']
  refine le_antisymm hle fun R => ?_
  have hfin : (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
      ((G.toCountableSkeleton).keptShares (G.toCountableShares m) (fun R => ↑(A R))) R ≠
        ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle R)
  have hbound : ∀ k, (Ψ^[k] 0) R ≤ ((G.toCountableSkeleton).chargedLfp
      (G.toCountableCharge γ)
      ((G.toCountableSkeleton).keptShares (G.toCountableShares m) fun R => ↑(A R)) R).toReal
      := by
    intro k
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ← congrFun (hiter k) R]
    exact (CountableSkeleton.iterate_zero_le_and_le_iterate_top _ _
      (CountableSkeleton.chargedPhiAtShares_chargedLfp _ _) k).1 R
  calc ENNReal.ofReal (Y R) ≤ ENNReal.ofReal ((G.toCountableSkeleton).chargedLfp
        (G.toCountableCharge γ)
        ((G.toCountableSkeleton).keptShares (G.toCountableShares m) fun R => ↑(A R))
          R).toReal :=
        ENNReal.ofReal_le_ofReal (ciSup_le hbound)
    _ = _ := ENNReal.ofReal_toReal hfin

/-- **On a finite skeleton the masked-charge limit is the finite production-count-kept limit**: on
a productive finite skeleton, at positive shares, kept sets `A` nonempty at every
rule with a productive restricted grammar, and positive charges `γ_n` nondecreasing in `n`, equal
to a positive charge `γ` on `A` and tending to `∞` off `A`, the finite solved charges at
`γ_n` converge to the finite production-count-kept solved charge, read in `[0, ∞]`: the
countable statement `CountableSkeleton.tendsto_chargedLfp_keptShares_of_tendsto_charge`
read at the countable skeleton of `G`. -/
theorem tendsto_ofReal_chargedLfp_of_tendsto_charge
    (hprod : G.Productive) {γ m : G.ProdFun} {γs : ℕ → G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hγs : ∀ n, G.IsPositiveCharge (γs n)) (hm : G.IsUnnormalizedShares m)
    {A : ∀ R, Finset (G.Production R)} (hA : ∀ R, (A R).Nonempty)
    (hAprod : (G.maskSub ⟨A, hA⟩).Productive)
    (hmono : ∀ n n', n ≤ n' → ∀ R p, γs n R p ≤ γs n' R p)
    (hkept : ∀ n R, ∀ p ∈ A R, γs n R p = γ R p)
    (hlim : ∀ R, ∀ p ∉ A R, Tendsto (fun n => γs n R p) atTop atTop) (R : V) :
    Tendsto (fun n => ENNReal.ofReal (G.chargedLfp (γs n) m R)) atTop
      (𝓝 (ENNReal.ofReal (G.productionCountKeptChargedLfp γ m A R))) := by
  have h := (CountableSkeleton.tendsto_chargedLfp_keptShares_of_tendsto_charge
    (γ := G.toCountableCharge γ) (γs := fun n => G.toCountableCharge (γs n))
    (m := G.toCountableShares m) (A := fun R => ↑(A R))
    (fun R p => (isUnnormalizedShares_toCountableShares hm R p).2)
    (fun n n' hnn' R p => Real.toNNReal_le_toNNReal (hmono n n' hnn' R p))
    (fun n R p hp => by
      simp only [toCountableCharge, hkept n R p (Finset.mem_coe.mp hp)])
    (fun R p hp => by
      simp only [coe_toCountableCharge]
      exact ENNReal.tendsto_ofReal_atTop.comp (hlim R p fun h => hp (Finset.mem_coe.mpr h)))
    ((hγs 0).hasPositiveRuleFloor_toCountableSkeleton m) R).2
  rw [chargedLfp_keptShares_toCountableSkeleton hγ hm hA hAprod] at h
  simp only [chargedLfp_toCountableSkeleton hprod (hγs _) hm] at h
  exact h

end Skeleton

end PricedGrammars

end
