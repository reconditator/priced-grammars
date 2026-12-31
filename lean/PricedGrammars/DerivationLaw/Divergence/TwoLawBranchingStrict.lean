/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.MaskShares
import Mathlib.Analysis.Convex.Continuous
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.Census.BranchingCeiling
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Divergence.TwoLawComponentOrder
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.DerivationLaw.Divergence.TwoLawRadiusCriterion
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The two-law divergence order is strictly below the component order of a branching component

Two row assignments `P` and `Q` on one skeleton give each order `α` the two-law powered sums
`Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` and the two-law mean matrix
`M^{(α)}(R, S) = Σ_p P(p|R)^α·Q(p|R)^{1−α}·c_p(S)` (a production `P` does not use contributes `0`).
On a cyclic component `C` the start reaches, the component order `α_C` is the supremum of the orders
`α ≥ 1` with `ρ(M^{(α)}|_C) ≤ 1`, and the divergence order `α_c` of the start is at most `α_C`
(`Skeleton.twoLawRadius_componentOrder`). This file shows, at two priced laws and at the pricing of
a mask, that the inequality is strict as soon as `α_C` is finite and some production of a rule of
`C` references `C` at least twice.

The route has three steps.

* **Radius one forces divergence.** At an order `α > 1` where the block of `M^{(α)}` on `C` has
  radius at least one, `Z^{(α)}` is infinite at some rule of `C`. Were it finite on `C`, the excess
  `Z^{(α)} − 1` would be pushed up by the block plus the row slack `Σ_p P(p|R)^α·Q(p|R)^{1−α} − 1`,
  which is nonnegative by Jensen's inequality and positive on a row where `P` and `Q` differ;
  pairing with the left Perron vector of the block forces every slack to vanish, so `P = Q` on the
  rows of `C`, where the block is that of the subcritical mean matrix `M_P`, of radius below one.
* **The ceiling.** For orders in `[1, α_C]` the production factors are bounded below by one
  coefficient, so the ceiling of `BranchingCeiling.exists_ceiling` bounds `Z^{(α)}` on the branching
  component by one finite constant wherever it is finite there.
* **Fatou in the order.** Were `α_c = α_C`, the sums would be finite on `C`, hence below the
  ceiling, at every order in `(1, α_C)`; a Fatou bound carries the ceiling to `α_C`, where the
  block radius is at least one by continuity, a contradiction with the first step.

## Main results

* `Skeleton.exists_eq_componentOrder_one_le` — a finite component order above one is a real number
  at which a function, positive and log-convex above one, is at least one.
* `Skeleton.exists_twoLawPoweredSum_eq_top_of_one_le_componentRadius` — at proper
  subcritical `P` (zeros allowed) and proper subcritical strictly positive `Q`, at an order `α > 1`,
  a set of rules carrying a positive left Perron vector of the block of the two-law mean matrix
  whose radius is at least one has a rule where `Z^{(α)}` is infinite.
* `Skeleton.twoLawDivergenceOrder_lt_componentOrder` — at two priced laws, `α_c < α_C` at
  every reachable branching cyclic component with `α_C < ∞`.
* `Skeleton.maskTwoLawDivergenceOrder_lt_componentOrder` — the same at the pricing of a mask,
  with the components and the branching test read on the masked skeleton `G_A`.

## Modeling decisions

* **Rows, not priced grammars.** `P` and `Q` are priced rows (or, in the mask case,
  `P` equals the pricing of a mask on the masked reach of the start); nothing here forms,
  reweights or normalises a law. Every power is a number the sums and matrices carry.
* **The component order** is the `EReal` supremum of the real orders `α ≥ 1` with block radius at
  most one, as in `Skeleton.twoLawRadius_componentOrder`; the strict inequality is stated
  where it is
  not `⊤`.
* **Branching** is `Condensation.IsBranchingComponent` at a rule of the component: some production
  of a rule
  of the component references the component at least twice. In the mask case the test, the
  components and the reach are read on `G_A`, the productions `P` uses.
* **The mask is a kept set** (`Skeleton.KeptSet`: a production kept at every rule), so
  the masked skeleton `G_A` is formed with no emptied rule.
* **The radius-one step** is stated on any set of rules with a positive left eigenvector of the
  block at eigenvalue its radius; at a cyclic component that vector is the left Perron vector.
* **The row facts are another module's lemmas.** The Jensen row slack (at proper `P` and strictly
  positive proper `Q`, for `α > 1`, the production factors sum to at least one, strictly when the
  rows differ) and the lower bound on the production factor uniform over `[1, A]` are
  `Skeleton.one_le_sum_toReal_twoLawFactor` and
  `Skeleton.ofReal_min_le_twoLawFactor` of `TwoLawDivergence`, used here.

## Scope

* The strict inequality is proved only at branching components with a finite component order. Where
  the component order is `⊤` nothing is claimed; on the path class the divergence order equals the
  least component order (`Skeleton.twoLawRadius_pathClass`), so strictness can fail there.
* No quantitative gap `α_C − α_c` is given; the result is the strict inequality only.
* A mask that keeps no production at some rule is not treated here.
* The radius-one step needs the order strictly above one; at order one every two-law powered sum of
  a proper subcritical `P` is one.
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Filter Set Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The row slack -/

/-! ### A coefficient below the production factor, uniform in the order -/

/-! ### The component order as a real number -/

/-- **A finite component order is a real order where the function is at least one.** If
`α ↦ ln g(α)` is convex on a set whose interior contains every order above one, `g` is positive
there, and the component order `sup {α ≥ 1 : g(α) ≤ 1}` exceeds one and is finite, then it is a real
number `a > 1` with `g(a) ≥ 1`. -/
theorem exists_eq_componentOrder_one_le {g : ℝ → ℝ} {s : Set ℝ}
    (hconv : ConvexOn ℝ s fun α => Real.log (g α)) (hs : Set.Ioi 1 ⊆ interior s)
    (hpos : ∀ α ∈ s, 0 < g α)
    (h1 : (1 : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1}))
    (htop : sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1}) ≠ ⊤) :
    ∃ a : ℝ, sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1}) = (a : EReal) ∧
      1 < a ∧ 1 ≤ g a := by
  set x := sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1}) with hxdef
  have hbot : x ≠ ⊥ := ne_bot_of_gt h1
  have hx : x = (x.toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  set a := x.toReal with hadef
  have ha1 : 1 < a := by
    have h := h1
    rw [hx] at h
    exact_mod_cast h
  refine ⟨a, hx, ha1, ?_⟩
  by_contra hlt
  push Not at hlt
  have has : a ∈ interior s := hs ha1
  have hcont : ContinuousAt (fun α => Real.log (g α)) a :=
    hconv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds has)
  have hcg : ContinuousAt g a := by
    have heq : (fun α => Real.exp (Real.log (g α))) =ᶠ[𝓝 a] g := by
      filter_upwards [mem_interior_iff_mem_nhds.1 has] with y hy
      exact Real.exp_log (hpos y hy)
    exact (Real.continuous_exp.continuousAt.comp hcont).congr heq
  have hev : ∀ᶠ y in 𝓝 a, g y < 1 := hcg.eventually (gt_mem_nhds hlt)
  obtain ⟨b, hb, hab⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi a))).exists
  have hle : (b : EReal) ≤ x := le_sSup ⟨b, ⟨by linarith [show a < b from hab], hb.le⟩, rfl⟩
  rw [hx] at hle
  exact absurd (EReal.coe_le_coe_iff.1 hle) (not_le.2 (show a < b from hab))

/-! ### At radius at least one the sums diverge -/

/-- **Radius at least one forces divergence.** At proper subcritical `P` (zeros allowed) and proper
subcritical strictly positive `Q`, on a skeleton, at an order `α > 1`: if a set `C` of rules carries
a vector `u`, positive on `C` and zero off it, that is a left eigenvector of the block on `C` of the
two-law mean matrix (read with the production factor) at eigenvalue its block radius, and that
radius is at least one, then `Z^{(α)}` is infinite at some rule of `C`.

The excess `Z^{(α)} − 1` is pushed up by the block plus the row slack, which Jensen's inequality
makes nonnegative and positive where the rows differ; the pairing with `u` forces `P = Q` on the
rows of `C`, where the block is that of the mean matrix of `P`, of radius below one. -/
theorem exists_twoLawPoweredSum_eq_top_of_one_le_componentRadius
    {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q) (hQ : ∀ T (q : G.Production T), 0 < Q T q)
    {α : ℝ} (hα : 1 < α) {C : Finset V} {u : V → ℝ} (hu : ∀ R ∈ C, 0 < u R)
    (hu0 : ∀ R ∉ C, u R = 0)
    (heig : Matrix.vecMul u
      ((G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal).blockOn (C : Set V))
        = componentRadius (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C • u)
    (hρ : 1 ≤ componentRadius (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C) :
    ∃ T ∈ C, G.twoLawPoweredSum P Q α T = ⊤ := by
  classical
  set M := G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal with hMdef
  set r := componentRadius M C with hrdef
  have hMnn : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg fun R p => ENNReal.toReal_nonneg
  -- the rows of `C` differ somewhere
  have hPQ : ∃ R ∈ C, ∃ p : G.Production R, P R p ≠ Q R p := by
    by_contra h
    push Not at h
    have hblk : M.blockOn (C : Set V) = (G.meanMatrix P).blockOn (C : Set V) := by
      ext R S
      by_cases hRS : R ∈ (C : Set V) ∧ S ∈ (C : Set V)
      · rw [Matrix.blockOn_of_mem hRS.1 hRS.2, Matrix.blockOn_of_mem hRS.1 hRS.2, hMdef,
          meanMatrix_apply, meanMatrix_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        by_cases hp : 0 < P R p
        · rw [toReal_twoLawFactor α hp (hQ R p), ← h R (Finset.mem_coe.1 hRS.1) p,
            ← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
        · rw [toReal_twoLawFactor_of_not_pos α hp]
          exact (le_antisymm (not_lt.1 hp) (hPp.1 R p)).symm
      · rw [not_and_or] at hRS
        rcases hRS with hR | hS
        · rw [Matrix.blockOn_of_notMem_left hR, Matrix.blockOn_of_notMem_left hR]
        · rw [Matrix.blockOn_of_notMem_right hS, Matrix.blockOn_of_notMem_right hS]
    have hlt := componentRadius_lt_one_of_spectralRadius_lt_one (G.meanMatrix_nonneg hPp.1) hPs C
    rw [componentRadius_eq, ← hblk, ← componentRadius_eq] at hlt
    linarith
  by_contra hcon
  push Not at hcon
  -- the sums as real numbers, set to one where infinite
  set y : V → ℝ := fun T => if G.twoLawPoweredSum P Q α T = ⊤ then 1
    else (G.twoLawPoweredSum P Q α T).toReal with hydef
  have hyfin : ∀ T, G.twoLawPoweredSum P Q α T ≠ ⊤ → y T = (G.twoLawPoweredSum P Q α T).toReal :=
    fun T hT => by simp only [hydef, hT, if_false]
  have hy1 : ∀ T, 1 ≤ y T := by
    intro T
    by_cases hT : G.twoLawPoweredSum P Q α T = ⊤
    · simp only [hydef, hT, if_true, le_refl]
    · rw [hyfin T hT]
      have h := ENNReal.toReal_mono hT (one_le_twoLawPoweredSum hPp hPs hQp hQs hQ hα.le hT)
      rwa [ENNReal.toReal_one] at h
  have hx0 : ∀ T, 0 ≤ y T - 1 := fun T => by linarith [hy1 T]
  set σ : V → ℝ := fun R => ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal - 1 with hσdef
  -- the excess is a supersolution on `C`
  have haff : ∀ R ∈ C, σ R + ∑ S, M R S * (y S - 1) ≤ y R - 1 := by
    intro R hR
    have hRf := hcon R hR
    have h := twoLawPoweredSum_recursion hPp.1 hQ α (R := R)
    have hfinterm : ∀ p ∈ (Finset.univ : Finset (G.Production R)), G.twoLawFactor P Q α R p *
        ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R p S ≠ ⊤ := by
      intro p _
      refine ne_top_of_le_ne_top hRf ?_
      rw [h]
      exact Finset.single_le_sum (f := fun q : G.Production R => G.twoLawFactor P Q α R q *
        ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R q S) (fun q _ => bot_le) (Finset.mem_univ p)
    have hfix : y R = ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal *
        ∏ S, y S ^ G.mult R p S := by
      have h2 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_sum hfinterm] at h2
      simp only [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow] at h2
      rw [hyfin R hRf, h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : G.twoLawFactor P Q α R p = 0
      · rw [hp, ENNReal.toReal_zero, zero_mul, zero_mul]
      · refine congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
        by_cases hS : G.mult R p S = 0
        · rw [hS, pow_zero, pow_zero]
        · rw [hyfin S (twoLawPoweredSum_ne_top_of_mult hPp hPs hQ hRf hp hS)]
    have hbern : ∀ p : G.Production R,
        1 + ∑ S, (G.mult R p S : ℝ) * (y S - 1) ≤ ∏ S, y S ^ G.mult R p S := by
      intro p
      have h' := Finset.one_add_sum_mul_le_prod_pow (z := fun S : V => y S - 1) hx0
        (fun S : V => G.mult R p S)
      have heq : ∀ S : V, (1 : ℝ) + (y S - 1) = y S := fun S => by ring
      simpa only [heq] using h'
    have hswap : ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal *
        ∑ S, (G.mult R p S : ℝ) * (y S - 1) = ∑ S, M R S * (y S - 1) := by
      simp only [hMdef, meanMatrix_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring
    have hle : ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal *
        (1 + ∑ S, (G.mult R p S : ℝ) * (y S - 1)) ≤ y R := by
      rw [hfix]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hbern p)
        ENNReal.toReal_nonneg
    have hexp : ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal *
        (1 + ∑ S, (G.mult R p S : ℝ) * (y S - 1))
        = ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal + ∑ S, M R S * (y S - 1) := by
      rw [← hswap]
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [hexp] at hle
    simp only [hσdef]
    linarith
  -- the slack is nonnegative on `C` and positive at a row where the laws differ
  have hslack : ∀ R, 1 ≤ ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal ∧
      ((∃ p, P R p ≠ Q R p) → 1 < ∑ p : G.Production R, (G.twoLawFactor P Q α R p).toReal) :=
    fun R => one_le_sum_toReal_twoLawFactor (hPp.1 R) (hPp.2 R) (hQ R)
      (hQp.2 R) hα
  have hunn : ∀ T, 0 ≤ u T := fun T => by
    by_cases hT : T ∈ C
    · exact (hu T hT).le
    · rw [hu0 T hT]
  -- pairing with the left eigenvector
  set x : V → ℝ := fun T => y T - 1 with hxdef
  have hBle : ∀ R, (M.blockOn (C : Set V) *ᵥ x) R ≤ ∑ S, M R S * (y S - 1) := by
    intro R
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (hx0 S)
    change M.blockOn (C : Set V) R S ≤ M R S
    by_cases hRS : R ∈ (C : Set V) ∧ S ∈ (C : Set V)
    · rw [Matrix.blockOn_of_mem hRS.1 hRS.2]
    · rw [not_and_or] at hRS
      rcases hRS with hR | hS
      · rw [Matrix.blockOn_of_notMem_left hR]; exact hMnn R S
      · rw [Matrix.blockOn_of_notMem_right hS]; exact hMnn R S
  have hterm : ∀ R, u R * σ R + u R * (M.blockOn (C : Set V) *ᵥ x) R ≤ u R * x R := by
    intro R
    by_cases hR : R ∈ C
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl (hBle R)).trans (haff R hR))
        (hunn R)
    · rw [hu0 R hR]
      simp
  have hsum := Finset.sum_le_sum fun R (_ : R ∈ (Finset.univ : Finset V)) => hterm R
  rw [Finset.sum_add_distrib] at hsum
  have hpair : ∑ R, u R * (M.blockOn (C : Set V) *ᵥ x) R = r * ∑ R, u R * x R := by
    have h := Matrix.dotProduct_mulVec u (M.blockOn (C : Set V)) x
    rw [heig, smul_dotProduct, smul_eq_mul] at h
    simpa only [dotProduct] using h
  have hW : 0 ≤ ∑ R, u R * x R := Finset.sum_nonneg fun R _ => mul_nonneg (hunn R) (hx0 R)
  obtain ⟨R₁, hR₁, hPQ₁⟩ := hPQ
  have hσpos : 0 < u R₁ * σ R₁ :=
    mul_pos (hu R₁ hR₁) (by simp only [hσdef]; linarith [(hslack R₁).2 hPQ₁])
  have hσnn : ∀ R, 0 ≤ u R * σ R := fun R =>
    mul_nonneg (hunn R) (by simp only [hσdef]; linarith [(hslack R).1])
  have hS : u R₁ * σ R₁ ≤ ∑ R, u R * σ R :=
    Finset.single_le_sum (f := fun R => u R * σ R) (fun R _ => hσnn R) (Finset.mem_univ R₁)
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) hW]

/-! ### The ceiling and the Fatou bound on the two-law sums -/

/-- **The two-law sums at the orders from one to `A` are supersolutions at least one.** At proper
subcritical `P` and drawn `Q`, on a skeleton, for every order `α ∈ [1, A]`: `Z^{(α)} ≥ 1` at every
rule, and `min (P(p|R), P(p|R)^A·Q(p|R)^{1−A})·Π_S Z^{(α)}(S)^{c_p(S)} ≤ Z^{(α)}(R)` for every
production. -/
theorem twoLawPoweredSum_supersolution {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : Skeleton.IsDrawnRows G Q)
    {α A : ℝ} (hα : 1 ≤ α) (hαA : α ≤ A) :
    (∀ S, 1 ≤ G.twoLawPoweredSum P Q α S) ∧ ∀ R (p : G.Production R),
      ENNReal.ofReal (min (P R p) (P R p ^ A * Q R p ^ (1 - A))) *
        ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R p S ≤ G.twoLawPoweredSum P Q α R := by
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  refine ⟨fun S => ?_, fun R p => ?_⟩
  · by_cases hS : G.twoLawPoweredSum P Q α S = ⊤
    · rw [hS]; exact le_top
    · exact twoLawRadius_floor hPp hPs hQ α hα S hS
  calc ENNReal.ofReal (min (P R p) (P R p ^ A * Q R p ^ (1 - A))) *
        ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R p S
      ≤ G.twoLawFactor P Q α R p * ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R p S :=
        mul_le_mul' (ofReal_min_le_twoLawFactor (hPp.1 R p) (hQpos R p) hα hαA) le_rfl
    _ ≤ ∑ q, G.twoLawFactor P Q α R q * ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R q S :=
        Finset.single_le_sum (f := fun q => G.twoLawFactor P Q α R q *
          ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R q S) (fun _ _ => bot_le) (Finset.mem_univ p)
    _ = G.twoLawPoweredSum P Q α R := (twoLawPoweredSum_recursion hPp.1 hQpos α).symm

omit [DecidableEq V] in
/-- **A Fatou bound for the two-law sums in the order.** At strictly positive `Q`, if
`Z^{(α)}(R) ≤ K` at every order of a set `s`, then `Z^{(a)}(R) ≤ K` at every point `a` of its
closure. -/
theorem twoLawPoweredSum_le_of_mem_closure {P Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) {R : V} {s : Set ℝ} {a : ℝ} (ha : a ∈ closure s)
    {K : ℝ≥0∞} (hK : ∀ α ∈ s, G.twoLawPoweredSum P Q α R ≤ K) :
    G.twoLawPoweredSum P Q a R ≤ K := by
  rw [twoLawPoweredSum_eq_tsum_twoLawTerm]
  refine BranchingCeiling.tsum_le_of_continuousWithinAt
    (f := fun (τ : G.Derivation R) α => twoLawTerm P Q α τ) (fun τ => ?_) ha
    (fun α hα => by rw [← twoLawPoweredSum_eq_tsum_twoLawTerm]; exact hK α hα)
  have heq : (fun α => twoLawTerm P Q α τ) = fun α => ENNReal.ofReal (twoLawReal P Q α τ) :=
    funext fun α => twoLawTerm_eq_ofReal hQ α τ
  simp only [heq]
  refine (ENNReal.continuous_ofReal.comp ?_).continuousWithinAt
  by_cases h : 0 < τ.prob P
  · simp only [twoLawReal, h, if_true]
    fun_prop
  · simp only [twoLawReal, h, if_false]
    exact continuous_const

/-! ### Strictness at a branching component -/

/-- **The divergence order is strictly below the component order of a branching component, at two
priced laws.** At drawn rows `P`, `Q`, on a skeleton, from a start `s`: at every cyclic component
`C` the start reaches some production of a rule of which references `C` at least twice, if the
component order `α_C = sup {α ≥ 1 : ρ(M^{(α)}|_C) ≤ 1}` is finite then the divergence order of `s`
lies strictly below it. -/
theorem twoLawDivergenceOrder_lt_componentOrder {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      (∃ R ∈ C, Condensation.IsBranchingComponent G R) →
      sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) ≠ ⊤ →
      G.twoLawDivergenceOrder P Q s < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) := by
  intro C hC hCs hbr hne
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨hconv, -, h1lt, -⟩ := (twoLawRadius_componentOrder hP hQ s).2 C hC hCs
  obtain ⟨aC, haC, h1aC, hgaC⟩ := exists_eq_componentOrder_one_le hconv
    (by rw [interior_univ]; exact Set.subset_univ _)
    (fun α _ => componentRadius_meanMatrix_rpow_pos hPpos hQpos α hC) h1lt hne
  rw [haC]
  by_contra hge
  push Not at hge
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hCs
  obtain ⟨K, hK, hceil⟩ := BranchingCeiling.exists_ceiling hC hbr
    (c := fun R p => ENNReal.ofReal (min (P R p) (P R p ^ aC * Q R p ^ (1 - aC))))
    fun R _ p _ _ _ => (ENNReal.ofReal_pos.2 (lt_min (hPpos R p) (mul_pos
      (Real.rpow_pos_of_pos (hPpos R p) _) (Real.rpow_pos_of_pos (hQpos R p) _)))).ne'
  have hbound : ∀ α ∈ Set.Ioo 1 aC, G.twoLawPoweredSum P Q α R₀ ≤ K := by
    intro α hα
    have hs := twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder hPp hPs hQpos s α hα.1.le
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hα.2) hge)
    have hfin := twoLawPoweredSum_ne_top_of_mem_downClosure hPp hPs hPpos hQpos hs hR₀s
    obtain ⟨h1, hsup⟩ := twoLawPoweredSum_supersolution hPp hPs hQ hα.1.le hα.2.le
    exact hceil _ h1 (fun R _ p => hsup R p) ⟨R₀, hR₀C, hfin⟩ R₀ hR₀C
  have hlim : G.twoLawPoweredSum P Q aC R₀ ≤ K :=
    twoLawPoweredSum_le_of_mem_closure hQpos
      (by rw [closure_Ioo h1aC.ne]; exact ⟨h1aC.le, le_rfl⟩) hbound
  obtain ⟨h1, hsup⟩ := twoLawPoweredSum_supersolution hPp hPs hQ h1aC.le le_rfl
  have hfinC : ∀ T ∈ C, G.twoLawPoweredSum P Q aC T ≠ ⊤ := fun T hT =>
    ne_top_of_le_ne_top hK (hceil _ h1 (fun R _ p => hsup R p)
      ⟨R₀, hR₀C, ne_top_of_le_ne_top hK hlim⟩ T hT)
  have hlaw : G.IsPositiveLaw fun R p => P R p ^ aC * Q R p ^ (1 - aC) := fun R p =>
    mul_pos (Real.rpow_pos_of_pos (hPpos R p) aC) (Real.rpow_pos_of_pos (hQpos R p) _)
  have hcl := PoweredComponent.isClass_poweredMatrix hlaw 1 hC
  rw [poweredMatrix_one, meanMatrix_rpow_eq_twoLawFactor hPpos hQpos] at hcl
  obtain ⟨u, -, hu, hu0, -, -, heig, -, -⟩ := PoweredComponent.exists_perron_pair_componentRadius
    (G.meanMatrix_nonneg fun R p => ENNReal.toReal_nonneg) hcl
  rw [meanMatrix_rpow_eq_twoLawFactor hPpos hQpos] at hgaC
  obtain ⟨T, hT, htop⟩ := exists_twoLawPoweredSum_eq_top_of_one_le_componentRadius hPp hPs
    hQp hQs hQpos h1aC hu hu0 heig hgaC
  exact hfinC T hT htop

/-- **The divergence order is strictly below the component order of a branching component, at the
pricing of a mask.** Let `P` be proper subcritical rows equal to the pricing of a mask `A` (a kept
set; at a positive charge `γ` and mask shares `m`) on the rules the start `s` reaches through kept
productions, and `Q` priced rows, on a skeleton. At every cyclic component `C` of the masked
skeleton `G_A` that the start reaches in `G_A`, some kept production of a rule of which references
`C` at least twice, if the component order of the two-law mean matrix (read with the production
factor) is finite, the divergence order of `s` lies strictly below it. -/
theorem maskTwoLawDivergenceOrder_lt_componentOrder (s : V)
    {A : G.KeptSet} {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, (G.maskSub A).Production R → ℝ} (hm : G.IsMaskShare A m) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) :
    ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      (∃ R ∈ C, Condensation.IsBranchingComponent (G.maskSub A) R) →
      sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
          1}) ≠ ⊤ →
      G.twoLawDivergenceOrder P Q s < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
          1}) := by
  classical
  intro C hC hCs hbr hne
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨hconv, -, h1lt, -⟩ :=
    (maskTwoLawRadius_componentOrder s hγ hm hPp hPs hPA hQ).2 C hC hCs
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hCs
  have hCD : C ⊆ Condensation.downClosure (G.maskSub A) s := fun T hT =>
    mem_downClosure_of_mem_cycComponents hC hR₀C hR₀s hT
  have hCr : ∀ R ∈ C, R ∈ (G.maskSub A).reachSet s := fun R hR =>
    (mem_reachSet_iff_mem_downClosure _ s R).2 (hCD hR)
  have hpos : ∀ α : ℝ, 0 < componentRadius
      (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C := by
    intro α
    obtain ⟨ψ, hψ, heq⟩ := exists_maskSub_positive_twoLawFactor hγ hm hPp hPA hQpos α
    rw [heq C hCD]
    obtain ⟨-, -, -, -, -, -, -, -, h⟩ := PoweredComponent.exists_perron_pair_componentRadius
      (SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hψ R p).le) 1)
      (PoweredComponent.isClass_poweredMatrix hψ 1 hC)
    exact h
  obtain ⟨aC, haC, h1aC, hgaC⟩ := exists_eq_componentOrder_one_le hconv
    (by rw [interior_univ]; exact Set.subset_univ _) (fun α _ => hpos α) h1lt hne
  rw [haC]
  by_contra hge
  push Not at hge
  obtain ⟨K, hK, hceil⟩ := BranchingCeiling.exists_ceiling hC hbr
    (c := fun R p => ENNReal.ofReal (min (P R p.1) (P R p.1 ^ aC * Q R p.1 ^ (1 - aC))))
    fun R hR p _ _ _ => by
      have hP := maskLaw_pos_of_mem hγ hm hPp hPA (hCr R hR) p.2
      exact (ENNReal.ofReal_pos.2 (lt_min hP (mul_pos (Real.rpow_pos_of_pos hP _)
        (Real.rpow_pos_of_pos (hQpos R p.1) _)))).ne'
  have hbound : ∀ α ∈ Set.Ioo 1 aC, G.twoLawPoweredSum P Q α R₀ ≤ K := by
    intro α hα
    have hs := twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder hPp hPs hQpos s α hα.1.le
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hα.2) hge)
    have hfin := twoLawPoweredSum_ne_top_of_mem_maskDownClosure hPp hPs hQpos
      (fun R hR p hp => maskLaw_pos_of_mem hγ hm hPp hPA
        (mem_reachSet_maskSub_iff_usedReaches.2 hR) hp) hs
      (mem_reachSet_maskSub_iff_usedReaches.1 (hCr R₀ hR₀C))
    obtain ⟨h1, hsup⟩ := twoLawPoweredSum_supersolution hPp hPs hQ hα.1.le hα.2.le
    exact hceil _ h1 (fun R _ p => hsup R p.1) ⟨R₀, hR₀C, hfin⟩ R₀ hR₀C
  have hlim : G.twoLawPoweredSum P Q aC R₀ ≤ K :=
    twoLawPoweredSum_le_of_mem_closure hQpos
      (by rw [closure_Ioo h1aC.ne]; exact ⟨h1aC.le, le_rfl⟩) hbound
  obtain ⟨h1, hsup⟩ := twoLawPoweredSum_supersolution hPp hPs hQ h1aC.le le_rfl
  have hfinC : ∀ T ∈ C, G.twoLawPoweredSum P Q aC T ≠ ⊤ := fun T hT =>
    ne_top_of_le_ne_top hK (hceil _ h1 (fun R _ p => hsup R p.1)
      ⟨R₀, hR₀C, ne_top_of_le_ne_top hK hlim⟩ T hT)
  -- the left Perron vector, read on the masked skeleton
  set M := G.meanMatrix fun R p => (G.twoLawFactor P Q aC R p).toReal with hMdef
  set ψ : (G.maskSub A).ProdFun := fun R p => if R ∈ (G.maskSub A).reachSet s then
    (G.twoLawFactor P Q aC R p.1).toReal else 1 with hψdef
  have hψ : (G.maskSub A).IsPositiveLaw ψ := by
    intro R p
    by_cases hR : R ∈ (G.maskSub A).reachSet s
    · simp only [hψdef, hR, if_true]
      have hP := maskLaw_pos_of_mem hγ hm hPp hPA hR p.2
      exact ENNReal.toReal_pos (twoLawFactor_ne_zero aC hP (hQpos R p.1))
        (twoLawFactor_ne_top aC (hQpos R p.1))
    · simp only [hψdef, hR, if_false]
      exact zero_lt_one
  have hblk : M.blockOn (C : Set V) = ((G.maskSub A).meanMatrix ψ).blockOn (C : Set V) := by
    refine blockOn_meanMatrix_eq_maskSub (D := Condensation.downClosure (G.maskSub A) s)
      (fun R hR p hp => ?_) (fun R hR p => ?_) hCD
    · have hRr := (mem_reachSet_iff_mem_downClosure _ s R).2 hR
      have hP0 : P R p = 0 := by
        rw [hPA R hRr p]
        exact G.maskExtend_of_notMem A _ hp
      exact toReal_twoLawFactor_of_not_pos aC (by rw [hP0]; exact lt_irrefl 0)
    · simp only [hψdef, (mem_reachSet_iff_mem_downClosure _ s R).2 hR, if_true]
  have hcl := PoweredComponent.isClass_poweredMatrix hψ 1 hC
  rw [poweredMatrix_one] at hcl
  obtain ⟨u, -, hu, hu0, -, -, heig, -, -⟩ := PoweredComponent.exists_perron_pair_componentRadius
    ((G.maskSub A).meanMatrix_nonneg fun R p => (hψ R p).le) hcl
  have hrad : componentRadius ((G.maskSub A).meanMatrix ψ) C = componentRadius M C := by
    rw [componentRadius_eq, componentRadius_eq, hblk]
  rw [hrad, ← hblk] at heig
  obtain ⟨T, hT, htop⟩ := exists_twoLawPoweredSum_eq_top_of_one_le_componentRadius hPp hPs
    hQp hQs hQpos h1aC hu hu0 heig hgaC
  exact hfinC T hT htop

end Skeleton

end PricedGrammars
