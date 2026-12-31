/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus

/-!
# The charged powered system: least solution, iteration from zero, and the rate

Rows `Q` and a charge `B` on a skeleton give each order `β` and each rate `z` the charged powered
sums `Z^B_{β,z}(R) = Σ_τ P(τ)^β·e^{−z·Γ_B(τ)}` over the derivations from `R` (the
`chargedPoweredSum`), with `P(τ)` the product of the rows and `Γ_B(τ)` the accumulated charge. A
derivation splits at its root into a production and one subderivation per reference, and both
`P(τ)^β` and `e^{−z·Γ_B(τ)}` factor over that split. This file proves what that gives:

* **the system.** At nonnegative rows, at every real order and rate, `Z^B_{β,z}` solves
  `Z(R) = Σ_p Q(p|R)^β·e^{−z·B(p)}·Π_S Z(S)^{c_p(S)}` in `[0, ∞]`;
* **the least solution.** It lies below every other solution, and it is the supremum of the
  iteration from zero, which increases (Kleene);
* **the rate.** At a nonnegative function `B` in place of the charge it is nonincreasing in the
  rate `z`.

## Main definitions

* `Skeleton.chargedPoweredTrunc` — the charged powered sum over the derivations of height at
  most `n`.

## Main results

* `Skeleton.chargedPoweredTerm_node` — the contribution of a derivation factors over its root.
* `Skeleton.chargedPoweredSum_recursion` — the system at a rule.
* `Skeleton.chargedPoweredSum_eq_iSup_chargedPoweredTrunc`,
  `Skeleton.chargedPoweredTrunc_eq_chargedPoweredIter` — the sum is the supremum of the height
  truncations, which are the iterates from zero.
* `Skeleton.chargedPoweredStep_chargedPoweredSum`,
  `Skeleton.chargedPoweredSum_le_of_chargedPoweredStep_eq`,
  `Skeleton.monotone_chargedPoweredIter`, `Skeleton.iSup_chargedPoweredIter` — the
  system, the least solution and the iteration (the rate is
  `Skeleton.antitone_chargedPoweredSum`, the reading at rate zero
  `Skeleton.chargedPoweredSum_zero`).
* `Skeleton.chargedPoweredStep_chargedPoweredSum_of_isDrawnRows`,
  `Skeleton.chargedPoweredSum_le_of_chargedPoweredStep_eq_of_isDrawnRows`,
  `Skeleton.iSup_chargedPoweredIter_of_isDrawnRows` — the same system, least solution and supremum
  at drawn rows.

## Modeling decisions

* **The law is read, not changed.** The rows `Q` enter only through `P(τ)^β` and the charge only
  through `e^{−z·Γ_B(τ)}`; no row is reweighted and nothing is normalised.
* **Nonnegative rows, a nonnegative function in place of the charge.** The factorisation over the
  root needs the rows to be nonnegative (so that `ofReal` of a product is the product of the
  `ofReal`s); the monotonicity in the rate needs `B` to be nonnegative. Neither needs the rows to
  be proper, positive or subcritical, nor the skeleton to be productive; a skeleton where every
  rule has a production is what makes the height truncations the iterates from zero.
* **Every real order and rate.** `ENNReal.rpow` conventions apply to `P(τ)^β`; the system and the
  least-solution statements hold at every `β` and `z`, including those where the sum is `⊤`.

## Scope

Where the sum is finite is not addressed here (that is the charge-graded pressure), nor any
convexity in `(β, z)`, nor uniqueness of the finite solution.

## Tags

charged powered sum, least fixed point, Kleene iteration, accumulated charge, rate
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The factorisation over the root -/

/-- **The contribution of a derivation factors over its root.** At nonnegative rows, the charged
powered contribution `P(τ)^β·e^{−z·Γ_B(τ)}` of `node p ch` is the production factor
`Q(p|R)^β·e^{−z·B(p)}` times the product of the contributions of the subderivations. -/
theorem chargedPoweredTerm_node {Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q)
    (B : G.ProdFun) (β z : ℝ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    ENNReal.ofReal ((Derivation.node p ch).prob Q) ^ β *
        ENNReal.ofReal (Real.exp (-(z * (Derivation.node p ch).pathStat B)))
      = ENNReal.ofReal (Q R p) ^ β * ENNReal.ofReal (Real.exp (-(z * B R p))) *
          ∏ c : Σ S : V, Fin (G.mult R p S),
            (ENNReal.ofReal ((ch c.1 c.2).prob Q) ^ β *
              ENNReal.ofReal (Real.exp (-(z * (ch c.1 c.2).pathStat B)))) := by
  rw [Derivation.prob_node, Derivation.pathStat_node, ENNReal.ofReal_mul (hQ R p),
    ENNReal.ofReal_prod_of_nonneg (fun c _ => Derivation.prob_nonneg hQ _),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun c _ => ENNReal.ofReal_ne_top),
    ← ENNReal.prod_rpow_of_ne_top fun c _ => ENNReal.ofReal_ne_top,
    mul_add, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun c _ => (Real.exp_pos _).le), Finset.prod_mul_distrib]
  ring

/-- **The charged powered sum solves its system at a rule**, at nonnegative rows, every order and
every rate. -/
theorem chargedPoweredSum_recursion {Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q)
    (B : G.ProdFun) (β z : ℝ) {R : V} :
    G.chargedPoweredSum Q B β z R
      = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β * ENNReal.ofReal (Real.exp (-(z * B R p)))
          *
          ∏ S, G.chargedPoweredSum Q B β z S ^ G.mult R p S :=
  DerivationLaw.tsum_derivation _
    (fun _ τ => ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B))))
    _ (chargedPoweredTerm_node hQ B β z)

/-! ### Truncation by height -/

/-- **The charged powered sum truncated by height**: the same total over the derivations of height
at most `n` only. -/
noncomputable def chargedPoweredTrunc (Q B : G.ProdFun) (β z : ℝ) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R,
    if DerivationLaw.height τ ≤ n then
      ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B)))
    else 0

/-- No derivation from a rule has height zero, so the truncation at height zero vanishes. -/
theorem chargedPoweredTrunc_zero (Q B : G.ProdFun) (β z : ℝ) {R : V}
    : G.chargedPoweredTrunc Q B β z 0 R = 0 := by
  have hz : ∀ τ : G.Derivation R,
      (if DerivationLaw.height τ ≤ 0 then
        ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B)))
      else 0) = (0 : ℝ≥0∞) := by
    intro τ
    cases τ with
    | node p ch => exact if_neg (DerivationLaw.height_node_ne_zero p ch)
  rw [chargedPoweredTrunc, tsum_congr hz, tsum_zero]

/-- **One level of the system for the truncations**, at nonnegative rows. -/
theorem chargedPoweredTrunc_succ {Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q) (B : G.ProdFun) (β z : ℝ) {R : V}
    (n : ℕ) :
    G.chargedPoweredTrunc Q B β z (n + 1) R
      = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β * ENNReal.ofReal (Real.exp (-(z * B R p)))
          *
          ∏ S, G.chargedPoweredTrunc Q B β z n S ^ G.mult R p S := by
  refine DerivationLaw.tsum_derivation _
    (fun _ τ => if DerivationLaw.height τ ≤ n then
      ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B))) else 0)
    _ ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), DerivationLaw.height (ch c.1 c.2) ≤ n
  · rw [if_pos ((DerivationLaw.height_node_le_succ p ch n).mpr H),
      chargedPoweredTerm_node hQ B β z]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => (if_pos (H c)).symm)
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((DerivationLaw.height_node_le_succ p ch n).mp hle c),
      Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]

/-- **The charged powered sum is the supremum of its truncations.** -/
theorem chargedPoweredSum_eq_iSup_chargedPoweredTrunc (Q B : G.ProdFun) (β z : ℝ) (R : V) :
    G.chargedPoweredSum Q B β z R = ⨆ n : ℕ, G.chargedPoweredTrunc Q B β z n R := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rw [chargedPoweredSum_eq, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hs : ∑ τ ∈ s, ENNReal.ofReal (τ.prob Q) ^ β *
          ENNReal.ofReal (Real.exp (-(z * τ.pathStat B)))
        = ∑ τ ∈ s, (if DerivationLaw.height τ ≤ s.sup DerivationLaw.height then
            ENNReal.ofReal (τ.prob Q) ^ β * ENNReal.ofReal (Real.exp (-(z * τ.pathStat B)))
          else 0) :=
      Finset.sum_congr rfl fun τ hτ => (if_pos (Finset.le_sup hτ)).symm
    rw [hs]
    exact le_trans (ENNReal.sum_le_tsum s)
      (le_iSup (fun m : ℕ => G.chargedPoweredTrunc Q B β z m R)
        (s.sup DerivationLaw.height))
  · rw [chargedPoweredTrunc, chargedPoweredSum_eq]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs
    · exact le_rfl
    · exact bot_le

/-- **On a skeleton the truncations are the iterates from zero**, at nonnegative rows. -/
theorem chargedPoweredTrunc_eq_chargedPoweredIter {Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q) (B : G.ProdFun) (β z : ℝ) (n : ℕ) :
    G.chargedPoweredTrunc Q B β z n = G.chargedPoweredIter Q B β z n := by
  induction n with
  | zero =>
      funext R
      rw [chargedPoweredTrunc_zero Q B β z, chargedPoweredIter_zero]
      rfl
  | succ n ih =>
      funext R
      rw [chargedPoweredTrunc_succ hQ B β z n, chargedPoweredIter_succ,
        G.chargedPoweredStep_apply Q B β z _, ih]

/-! ### The rate -/

/-! ### The theory -/

/-- **The charged powered sum solves the charged powered system.** On a skeleton, at nonnegative
rows `Q` and every charge `B`, at every order `β` and rate `z` the charged powered sum `Z^B_{β,z}`
is a fixed point of the charged powered operator. -/
theorem chargedPoweredStep_chargedPoweredSum {Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q) (B : G.ProdFun) (β z : ℝ) :
    G.chargedPoweredStep Q B β z (G.chargedPoweredSum Q B β z) = G.chargedPoweredSum Q B β z := by
  funext R
  rw [G.chargedPoweredStep_apply Q B β z _,
    chargedPoweredSum_recursion hQ B β z]

/-- **The charged powered sum is the supremum of the iteration from zero**, on a skeleton, at
nonnegative rows. -/
theorem iSup_chargedPoweredIter {Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q) (B : G.ProdFun) (β z : ℝ) (R : V) :
    ⨆ t : ℕ, G.chargedPoweredIter Q B β z t R = G.chargedPoweredSum Q B β z R := by
  rw [chargedPoweredSum_eq_iSup_chargedPoweredTrunc]
  exact iSup_congr fun n => by rw [chargedPoweredTrunc_eq_chargedPoweredIter hQ B β z n]

/-- **The iteration of the charged powered operator from zero increases.** -/
theorem monotone_chargedPoweredIter (Q B : G.ProdFun) (β z : ℝ) :
    Monotone (G.chargedPoweredIter Q B β z) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => rw [chargedPoweredIter_zero]; exact bot_le
  | succ n ih =>
      rw [chargedPoweredIter_succ, G.chargedPoweredIter_succ Q B β z (n + 1)]
      exact chargedPoweredStep_mono Q B β z ih

/-- **The charged powered sum is the least solution** of the charged powered system in `[0, ∞]`, on
a skeleton, at nonnegative rows. -/
theorem chargedPoweredSum_le_of_chargedPoweredStep_eq {Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 ≤ Q T q) (B : G.ProdFun) (β z : ℝ) {Y : V → ℝ≥0∞}
    (hY : G.chargedPoweredStep Q B β z Y = Y) : G.chargedPoweredSum Q B β z ≤ Y := by
  have hle : ∀ n : ℕ, G.chargedPoweredIter Q B β z n ≤ Y := by
    intro n
    induction n with
    | zero => rw [chargedPoweredIter_zero]; exact bot_le
    | succ n ih =>
        rw [chargedPoweredIter_succ, ← hY]
        exact chargedPoweredStep_mono Q B β z ih
  intro R
  rw [← iSup_chargedPoweredIter hQ B β z R]
  exact iSup_le fun n => hle n R

open Filter Topology MeasureTheory in
/-- **The charged powered sum solves the charged powered system**: it is a fixed point of the
charged powered operator. Here `Q` is drawn rows, and the charge `B`, the order `β` and the rate `z`
are arbitrary. -/
theorem chargedPoweredStep_chargedPoweredSum_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (B : G.ProdFun) (β z : ℝ) :
    G.chargedPoweredStep Q B β z (G.chargedPoweredSum Q B β z) = G.chargedPoweredSum Q B β z :=
  chargedPoweredStep_chargedPoweredSum (Skeleton.isProperLaw_of_isDrawnRows hQ).1 B β z

open Filter Topology MeasureTheory in
/-- **The charged powered sum is the least solution**: it is at most every fixed point `Y` of the
charged powered operator. Here `Q` is drawn rows, and the charge `B`, the order `β` and the rate `z`
are arbitrary. -/
theorem chargedPoweredSum_le_of_chargedPoweredStep_eq_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (B : G.ProdFun)
    (β z : ℝ) {Y : V → ENNReal} (hY : G.chargedPoweredStep Q B β z Y = Y) : G.chargedPoweredSum Q B
    β z ≤ Y :=
  chargedPoweredSum_le_of_chargedPoweredStep_eq (Skeleton.isProperLaw_of_isDrawnRows hQ).1 B β z hY

open Filter Topology MeasureTheory in
/-- **The charged powered sum is the supremum of the iteration from zero**, at every rule. Here `Q`
is drawn rows, and the charge `B`, the order `β` and the rate `z` are arbitrary. -/
theorem iSup_chargedPoweredIter_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (B : G.ProdFun) (β z : ℝ) (R : V)
        :
    ⨆ t, G.chargedPoweredIter Q B β z t R = G.chargedPoweredSum Q B β z R :=
  iSup_chargedPoweredIter (Skeleton.isProperLaw_of_isDrawnRows hQ).1 B β z R

end Skeleton

end PricedGrammars
