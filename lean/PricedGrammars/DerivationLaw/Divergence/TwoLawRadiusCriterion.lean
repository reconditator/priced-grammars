/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.ComponentPassSolve
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.Classical.Analysis.ProductOfSmallSteps
import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The divergence criterion of two laws, read on the radii of the two-law mean matrix

Two row assignments `P` and `Q` on one skeleton give each order `α` the two-law powered sums
`Z^{(α)}(R) = Σ_τ P(τ)^α·Q(τ)^{1−α}` and the two-law mean matrix
`M^{(α)}(R, S) = Σ_p P(p|R)^α·Q(p|R)^{1−α}·c_p(S)` (a production `P` does not use contributes `0`).
The divergence order `α_c` is the supremum of the orders `α ≥ 1` with `Z^{(α)}(s)` finite. This
module proves the facts that tie `α_c` to the radii `ρ(M^{(α)}|_C)` of the principal blocks of
`M^{(α)}` and the finiteness of `Z^{(α)}` on an affine reach:

* **the floor.** At proper subcritical `P` and drawn rows `Q`, for `α ≥ 1`, `Z^{(α)}(R) ≥ 1`
  wherever it is finite: `α ↦ ln Z^{(α)}(R)` is convex where finite, vanishes at `α = 1` and is at
  most `0` at `α = 0`;
* **the criterion.** A reachable cyclic component with `ρ(M^{(α)}|_C) > 1` at an order `α ≥ 1` makes
  `Z^{(α)}(s)` infinite, so `α_c ≤ α` — at two priced laws and at the pricing of a mask read from a
  start;
* **the affine reach.** At nonnegative `P` and strictly positive `Q`, where every production of
  nonzero factor on a closed set of rules carries at most one reference and the block radius there
  is below one, `Z^{(α)}` is finite.

The behaviour of a block radius under an entrywise geometric mean (Kingman's convexity) is in
`GeometricMeanRadius`; the component orders built on it and on these facts (Kingman's convexity and
the path class) are in `TwoLawComponentOrder`.

## Main results

* `Skeleton.exists_twoLawPoweredSum_eq_top_of_one_lt_componentRadius` — the criterion on a
  set of rules, in its general form.
* `Skeleton.twoLawPoweredSum_ne_top_of_affine` — finiteness on an affine reach.
* `Skeleton.twoLawRadius_floor` — the floor at a priced second law.
* `Skeleton.twoLawRadius_criterion`, `Skeleton.maskTwoLawRadius_criterion` — the
  criterion at two priced laws and at the pricing of a mask.

## Modeling decisions

* **The criterion's route.** Were `Z^{(α)}` finite on a set `C` with `ρ(M^{(α)}|_C) > 1`, a
  nonnegative subharmonic vector `v` of the block (`r·v ≤ M^{(α)}|_C·v`, `r > 1`) would push the
  least solution strictly down: `Z^{(α)} − ε·v` is a supersolution of the two-law system for small
  `ε`, because every product of the system loses at least `θ^N·Σ c_p(S)·ε·v(S)` when its factors,
  all at least one, drop by `ε·v` (the telescoped difference of products, with `θ` close to one).
  The least solution lies below every supersolution, a contradiction.
* **The mask.** At the pricing of a mask the two-law mean matrix is read with the built production
  factor `twoLawFactor` (`0` where `P(p|R) = 0`), and the components are those of the masked
  skeleton `G_A` of a kept set `A`, reached from the start in `G_A`; along them `P` is positive, so
  a finite sum at the start is finite on the whole masked reach. That finiteness step is read
  through the family's productions on the skeleton itself (`CountFlow.UsedReaches`), so it holds for
  a family that keeps nothing at a rule.
* **Rows, not priced grammars.** Nothing here forms, reweights or normalises a law; every power is
  a number the sums and matrices carry.

## Scope

* The criterion is one-directional: nothing here decides finiteness off an affine reach. Whether
  the criterion is sharp at a component where some production carries two references in the
  component is not addressed.

## Tags

Rényi divergence, divergence order, powered sum, spectral radius, least fixed point, cyclic
component, mask
-/

@[expose] public section
section DivergenceCriterion

open scoped BigOperators ENNReal Topology

open Filter Set Matrix

namespace PricedGrammars

namespace TwoLawRadius

/-! ### Two elementary bounds -/

/-- **One factor.** For `1 ≤ b`, `θ ≤ a ≤ b` and `θ ∈ [0, 1]`: `c·θ^c·(b − a) ≤ b^c − a^c`. -/
theorem mul_pow_mul_sub_le_pow_sub_pow {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθa : θ ≤ a)
    (hab : a ≤ b) (hb : 1 ≤ b) (c : ℕ) :
    (c : ℝ) * θ ^ c * (b - a) ≤ b ^ c - a ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
      have hba : 0 ≤ b - a := sub_nonneg.2 hab
      have hθc : θ ^ c ≤ a ^ c := pow_le_pow_left₀ hθ0 hθa c
      have hθc1 : θ ^ (c + 1) ≤ θ ^ c := pow_le_pow_of_le_one hθ0 hθ1 (Nat.le_succ c)
      have hX : 0 ≤ b ^ c - a ^ c :=
        le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg hθ0 c)) hba) ih
      have h1 : b ^ c - a ^ c ≤ b * (b ^ c - a ^ c) := le_mul_of_one_le_left hX hb
      have h2 : (c : ℝ) * θ ^ (c + 1) * (b - a) ≤ (c : ℝ) * θ ^ c * (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθc1 (Nat.cast_nonneg c)) hba
      have h3 : θ ^ (c + 1) * (b - a) ≤ a ^ c * (b - a) :=
        mul_le_mul_of_nonneg_right (hθc1.trans hθc) hba
      have e : b ^ (c + 1) - a ^ (c + 1) = b * (b ^ c - a ^ c) + a ^ c * (b - a) := by ring
      rw [e]
      push_cast
      nlinarith [ih, h1, h2, h3]

/-- **The loss of a product of powers.** For factors `b_i ≥ 1` lowered by `h_i ≥ 0` to at least
`θ ∈ [0, 1]` (read only where the exponent `c_i` is nonzero):
`Π (b_i − h_i)^{c_i} + θ^{Σ c}·Σ c_i·h_i ≤ Π b_i^{c_i}`, together with the two bounds
`θ^{Σ c} ≤ Π (b_i − h_i)^{c_i}` and `1 ≤ Π b_i^{c_i}` that carry the induction. -/
theorem prod_pow_sub_add_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) {b h : ι → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb : ∀ i ∈ s, c i ≠ 0 → 1 ≤ b i)
    (hh : ∀ i ∈ s, c i ≠ 0 → 0 ≤ h i) (hθb : ∀ i ∈ s, c i ≠ 0 → θ ≤ b i - h i) :
    θ ^ (∑ i ∈ s, c i) ≤ ∏ i ∈ s, (b i - h i) ^ c i ∧ 1 ≤ ∏ i ∈ s, b i ^ c i ∧
    ∏ i ∈ s, (b i - h i) ^ c i + θ ^ (∑ i ∈ s, c i) * ∑ i ∈ s, (c i : ℝ) * h i
      ≤ ∏ i ∈ s, b i ^ c i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
      obtain ⟨hA, hB, hmain⟩ := ih (fun i hi => hb i (Finset.mem_cons_of_mem hi))
        (fun i hi => hh i (Finset.mem_cons_of_mem hi))
        (fun i hi => hθb i (Finset.mem_cons_of_mem hi))
      have hH : 0 ≤ ∑ i ∈ s, (c i : ℝ) * h i := Finset.sum_nonneg fun i hi => by
        by_cases hc : c i = 0
        · rw [hc, Nat.cast_zero, zero_mul]
        · exact mul_nonneg (Nat.cast_nonneg _) (hh i (Finset.mem_cons_of_mem hi) hc)
      rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, pow_add]
      by_cases hcj : c j = 0
      · simp only [hcj, pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_add]
        exact ⟨hA, hB, hmain⟩
      have hbj := hb j (Finset.mem_cons_self j s) hcj
      have hhj := hh j (Finset.mem_cons_self j s) hcj
      have hθj := hθb j (Finset.mem_cons_self j s) hcj
      set A := ∏ i ∈ s, (b i - h i) ^ c i
      set B := ∏ i ∈ s, b i ^ c i
      set H := ∑ i ∈ s, (c i : ℝ) * h i
      set N := ∑ i ∈ s, c i
      have hθN : 0 ≤ θ ^ N := pow_nonneg hθ0 N
      have hθc : θ ^ c j ≤ (b j - h j) ^ c j := pow_le_pow_left₀ hθ0 hθj (c j)
      have hθc1 : θ ^ c j ≤ 1 := pow_le_one₀ hθ0 hθ1
      have hbc : 1 ≤ b j ^ c j := one_le_pow₀ hbj
      have hX := mul_pow_mul_sub_le_pow_sub_pow hθ0 hθ1 hθj (by linarith) hbj (c j)
      rw [sub_sub_cancel] at hX
      have hA0 : 0 ≤ A := hθN.trans hA
      refine ⟨mul_le_mul hθc hA hθN ((pow_nonneg hθ0 _).trans hθc),
        one_le_mul_of_one_le_of_one_le hbc hB, ?_⟩
      have e1 : b j ^ c j * (A + θ ^ N * H) ≤ b j ^ c j * B :=
        mul_le_mul_of_nonneg_left hmain (zero_le_one.trans hbc)
      have e2 : (c j : ℝ) * θ ^ c j * h j * θ ^ N ≤ (b j ^ c j - (b j - h j) ^ c j) * A :=
        mul_le_mul hX hA hθN ((mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _))
          hhj).trans hX)
      have e3 : θ ^ c j * (θ ^ N * H) ≤ b j ^ c j * (θ ^ N * H) :=
        mul_le_mul_of_nonneg_right (hθc1.trans hbc) (mul_nonneg hθN hH)
      nlinarith [e1, e2, e3]

end TwoLawRadius

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The floor at orders above one -/

/-! ### The production factor -/

/-! ### Infinite sums spread back along the references -/

/-- **At two strictly positive assignments a finite sum at the start is finite on the whole reach.**
Here `P` is proper and subcritical. -/
theorem twoLawPoweredSum_ne_top_of_mem_downClosure {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hPpos : ∀ T (q : G.Production T), 0 < P T
        q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) {α : ℝ} {s T : V}
    (hs : G.twoLawPoweredSum P Q α s ≠ ⊤) (hT : T ∈ Condensation.downClosure G s) :
    G.twoLawPoweredSum P Q α T ≠ ⊤ := by
  have key : ∀ U, Condensation.ReachByStep G s U → G.twoLawPoweredSum P Q α U ≠ ⊤ := by
    intro U hU
    induction hU with
    | single h =>
        obtain ⟨p, hp⟩ := h
        exact twoLawPoweredSum_ne_top_of_mult hPp hPs hQ hs
          (twoLawFactor_ne_zero α (hPpos _ p) (hQ _ p)) hp
    | tail _ h ih =>
        obtain ⟨p, hp⟩ := h
        exact twoLawPoweredSum_ne_top_of_mult hPp hPs hQ ih
          (twoLawFactor_ne_zero α (hPpos _ p) (hQ _ p)) hp
  rcases (Condensation.mem_downClosure G s T).1 hT with rfl | hreach
  · exact hs
  · exact key T hreach

/-- **At the pricing of a mask a finite sum at the start is finite on the masked reach.** Here `P`
is positive on the productions of a family `A` at the rules the start reaches through productions of
`A` (`CountFlow.UsedReaches`), and the sum is finite at every such rule. The family may keep nothing
at a rule: no masked grammar is formed. Here `P` is proper and subcritical and `Q` is strictly
positive. -/
theorem twoLawPoweredSum_ne_top_of_mem_maskDownClosure {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : ∀ T (q : G.Production T), 0 < Q T q)
    {A : ∀ R, Finset (G.Production R)} {s : V}
    (hpos : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, p ∈ A R → 0 < P R p) {α : ℝ}
    {T : V} (hs : G.twoLawPoweredSum P Q α s ≠ ⊤)
    (hT : CountFlow.UsedReaches G (fun T q => q ∈ A T) s T) :
    G.twoLawPoweredSum P Q α T ≠ ⊤ := by
  induction hT with
  | refl => exact hs
  | @step U W hU p hp hm ih =>
      exact twoLawPoweredSum_ne_top_of_mult hPp hPs hQ ih
        (twoLawFactor_ne_zero α (hpos U hU p hp) (hQ _ p)) hm

/-! ### The least solution lies below every supersolution -/

/-! ### The criterion -/

/-- **The criterion, in its general form.** At proper subcritical `P` (zeros allowed) and proper
subcritical strictly positive `Q`, on a skeleton, at an order `α ≥ 1`: if the principal block on a
set `C` of the two-law mean matrix (read with the production factor, `0` where `P(p|R) = 0`) has
radius above one, then `Z^{(α)}` is infinite at some rule of `C`.

Were `Z^{(α)}` finite on `C`, a subharmonic vector `v ≥ 0` of the block with ratio `r > 1` would
make `Z^{(α)} − ε·v` a supersolution of the two-law system for small `ε > 0` (every product of the
system, whose factors are at least one, loses at least `θ^N·ε·Σ_S c_p(S)·v(S)`, and `θ^N·r ≥ 1`), so
the least solution would lie strictly below itself where `v > 0`. -/
theorem exists_twoLawPoweredSum_eq_top_of_one_lt_componentRadius
    {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q) (hQ : ∀ T (q : G.Production T), 0 < Q T q)
    {α : ℝ} (hα : 1 ≤ α) {C : Finset V}
    (hρ : 1 < componentRadius (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C) :
    ∃ T ∈ C, G.twoLawPoweredSum P Q α T = ⊤ := by
  classical
  by_contra hcon
  push Not at hcon
  set M := G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg fun R p => ENNReal.toReal_nonneg
  have hρ' : 1 < spectralRadius ℂ ((M.blockOn (C : Set V)).map Complex.ofReal) := by
    rw [← Matrix.ofReal_componentRadius]
    exact ENNReal.one_lt_ofReal.2 hρ
  obtain ⟨v, r, hr1, hv0, ⟨i₀, hi₀⟩, hvoff, hMv⟩ :=
    Matrix.exists_subharmonic_of_one_lt_blockOn hMnn hρ'
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hvC : i₀ ∈ C := by_contra fun h => hi₀.ne' (hvoff i₀ h)
  -- the powered sums and their real values
  have hZ1 : ∀ T, G.twoLawPoweredSum P Q α T ≠ ⊤ → 1 ≤ (G.twoLawPoweredSum P Q α T).toReal :=
    fun T hT => by
      have h := ENNReal.toReal_mono hT (one_le_twoLawPoweredSum hPp hPs hQp hQs hQ hα hT)
      rwa [ENNReal.toReal_one] at h
  have hchild : ∀ T, G.twoLawPoweredSum P Q α T ≠ ⊤ → ∀ p : G.Production T,
      G.twoLawFactor P Q α T p ≠ 0 → ∀ S, G.mult T p S ≠ 0 → G.twoLawPoweredSum P Q α S ≠ ⊤ :=
    fun T hT p hp S hS => twoLawPoweredSum_ne_top_of_mult hPp hPs hQ hT hp hS
  -- the constants
  set N : ℕ := ∑ T : V, ∑ p : G.Production T, ∑ S : V, G.mult T p S with hNdef
  set K : ℝ := ∑ i, v i with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hv0 i
  have hvK : ∀ i, v i ≤ K := fun i =>
    Finset.single_le_sum (f := v) (fun j _ => hv0 j) (Finset.mem_univ i)
  have hNp : ∀ T (p : G.Production T), ∑ S : V, G.mult T p S ≤ N := fun T p =>
    (Finset.single_le_sum (f := fun q : G.Production T => ∑ S : V, G.mult T q S)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun U : V => ∑ q : G.Production U, ∑ S : V, G.mult U q S)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ T))
  set u : ℝ := 1 - r⁻¹ with hudef
  have hu0 : 0 < u := by have := inv_lt_one_of_one_lt₀ hr1; rw [hudef]; linarith
  have hu1 : u ≤ 1 := by have := inv_pos.2 hr0; rw [hudef]; linarith
  have hD : 0 < ((N : ℝ) + 1) * (K + 1) := by positivity
  set ε : ℝ := u / (((N : ℝ) + 1) * (K + 1)) with hεdef
  have hε : 0 < ε := div_pos hu0 hD
  have hεK : (N : ℝ) * (ε * K) ≤ u ∧ ε * K ≤ u := by
    have hNK : (N : ℝ) * K ≤ ((N : ℝ) + 1) * (K + 1) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one) hK0
        (by positivity)
    have hK : K ≤ ((N : ℝ) + 1) * (K + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg N)))
    have hεD : ε * (((N : ℝ) + 1) * (K + 1)) = u := div_mul_cancel₀ u hD.ne'
    constructor
    · rw [← hεD, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hNK hε.le
    · rw [← hεD]
      exact mul_le_mul_of_nonneg_left hK hε.le
  set θ : ℝ := 1 - ε * K with hθdef
  have hθ0 : 0 ≤ θ := by rw [hθdef]; linarith [hεK.2]
  have hθ1 : θ ≤ 1 := by rw [hθdef]; linarith [mul_nonneg hε.le hK0]
  have hθN : 1 ≤ θ ^ N * r := Real.one_le_one_sub_pow_mul hr0 hεK.1
  -- the lowered values stay at least `θ`
  have hw : ∀ S, G.twoLawPoweredSum P Q α S ≠ ⊤ →
      θ ≤ (G.twoLawPoweredSum P Q α S).toReal - ε * v S := fun S hS => by
    have := hZ1 S hS
    have : ε * v S ≤ ε * K := mul_le_mul_of_nonneg_left (hvK S) hε.le
    rw [hθdef]
    linarith
  -- the supersolution
  set Y : V → ℝ≥0∞ := fun T => if G.twoLawPoweredSum P Q α T ≠ ⊤ then
    ENNReal.ofReal ((G.twoLawPoweredSum P Q α T).toReal - ε * v T) else ⊤ with hYdef
  have hY : G.twoLawPoweredStep P Q α Y ≤ Y := by
    intro T
    by_cases hT : G.twoLawPoweredSum P Q α T = ⊤
    · simp only [hYdef, ne_eq, hT, not_true_eq_false, if_false]
      exact le_top
    rw [G.twoLawPoweredStep_apply P Q α Y]
    have hterm : ∀ p : G.Production T, G.twoLawFactor P Q α T p * ∏ S, Y S ^ G.mult T p S
        = ENNReal.ofReal ((G.twoLawFactor P Q α T p).toReal *
            ∏ S, ((G.twoLawPoweredSum P Q α S).toReal - ε * v S) ^ G.mult T p S) := by
      intro p
      by_cases hp : G.twoLawFactor P Q α T p = 0
      · rw [hp, zero_mul, ENNReal.toReal_zero, zero_mul, ENNReal.ofReal_zero]
      have hnn : ∀ S ∈ (Finset.univ : Finset V),
          0 ≤ ((G.twoLawPoweredSum P Q α S).toReal - ε * v S) ^ G.mult T p S := by
        intro S _
        by_cases hS : G.mult T p S = 0
        · rw [hS, pow_zero]; exact zero_le_one
        · exact pow_nonneg (hθ0.trans (hw S (hchild T hT p hp S hS))) _
      have hfac : ∀ S, Y S ^ G.mult T p S
          = ENNReal.ofReal (((G.twoLawPoweredSum P Q α S).toReal - ε * v S) ^ G.mult T p S) := by
        intro S
        by_cases hS : G.mult T p S = 0
        · rw [hS, pow_zero, pow_zero, ENNReal.ofReal_one]
        · have hSf := hchild T hT p hp S hS
          simp only [hYdef, ne_eq, hSf, not_false_eq_true, if_true]
          rw [ENNReal.ofReal_pow (hθ0.trans (hw S hSf))]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (twoLawFactor_ne_top α (hQ T p)), ENNReal.ofReal_prod_of_nonneg hnn,
        Finset.prod_congr rfl fun S _ => hfac S]
    have htnn : ∀ p : G.Production T, 0 ≤ (G.twoLawFactor P Q α T p).toReal *
        ∏ S, ((G.twoLawPoweredSum P Q α S).toReal - ε * v S) ^ G.mult T p S := by
      intro p
      by_cases hp : G.twoLawFactor P Q α T p = 0
      · rw [hp, ENNReal.toReal_zero, zero_mul]
      · exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun S _ => by
          by_cases hS : G.mult T p S = 0
          · rw [hS, pow_zero]; exact zero_le_one
          · exact pow_nonneg (hθ0.trans (hw S (hchild T hT p hp S hS))) _)
    rw [Finset.sum_congr rfl fun p _ => hterm p,
      ← ENNReal.ofReal_sum_of_nonneg fun p _ => htnn p]
    simp only [hYdef, ne_eq, hT, not_false_eq_true, if_true]
    refine ENNReal.ofReal_le_ofReal ?_
    -- the real form of the system at `T`
    have hfix : (G.twoLawPoweredSum P Q α T).toReal = ∑ p : G.Production T,
        (G.twoLawFactor P Q α T p).toReal *
          ∏ S, (G.twoLawPoweredSum P Q α S).toReal ^ G.mult T p S := by
      have h := twoLawPoweredSum_recursion hPp.1 hQ α (R := T)
      have hfinterm : ∀ p ∈ (Finset.univ : Finset (G.Production T)), G.twoLawFactor P Q α T p *
          ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult T p S ≠ ⊤ := by
        intro p _
        refine ne_top_of_le_ne_top hT ?_
        rw [h]
        exact Finset.single_le_sum (f := fun q : G.Production T => G.twoLawFactor P Q α T q *
          ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult T q S) (fun q _ => bot_le)
          (Finset.mem_univ p)
      have h2 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_sum hfinterm] at h2
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow] using h2
    -- one production at a time
    have hpb : ∀ p : G.Production T, (G.twoLawFactor P Q α T p).toReal *
        ∏ S, ((G.twoLawPoweredSum P Q α S).toReal - ε * v S) ^ G.mult T p S
        ≤ (G.twoLawFactor P Q α T p).toReal *
          (∏ S, (G.twoLawPoweredSum P Q α S).toReal ^ G.mult T p S
            - θ ^ N * ε * ∑ S, (G.mult T p S : ℝ) * v S) := by
      intro p
      by_cases hp : G.twoLawFactor P Q α T p = 0
      · rw [hp, ENNReal.toReal_zero, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      obtain ⟨-, -, hprod⟩ := TwoLawRadius.prod_pow_sub_add_le Finset.univ (G.mult T p)
        (b := fun S => (G.twoLawPoweredSum P Q α S).toReal) (h := fun S => ε * v S) hθ0 hθ1
        (fun S _ hS => hZ1 S (hchild T hT p hp S hS))
        (fun S _ _ => mul_nonneg hε.le (hv0 S)) (fun S _ hS => hw S (hchild T hT p hp S hS))
      have hθp : θ ^ N ≤ θ ^ (∑ S, G.mult T p S) := pow_le_pow_of_le_one hθ0 hθ1 (hNp T p)
      have hsum : ∑ S, (G.mult T p S : ℝ) * (ε * v S) = ε * ∑ S, (G.mult T p S : ℝ) * v S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
      have hsnn : 0 ≤ ∑ S, (G.mult T p S : ℝ) * v S :=
        Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv0 S)
      rw [hsum] at hprod
      linarith [mul_le_mul_of_nonneg_right hθp (mul_nonneg hε.le hsnn)]
    have hswap : ∑ S, M T S * v S
        = ∑ p : G.Production T, (G.twoLawFactor P Q α T p).toReal *
            ∑ S, (G.mult T p S : ℝ) * v S := by
      simp only [hMdef, meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    have hMvT := hMv T
    have hlast : θ ^ N * ε * (r * v T) ≤ θ ^ N * ε * ∑ S, M T S * v S :=
      mul_le_mul_of_nonneg_left hMvT (mul_nonneg (pow_nonneg hθ0 N) hε.le)
    have hlast' : ε * v T ≤ θ ^ N * r * (ε * v T) :=
      le_mul_of_one_le_left (mul_nonneg hε.le (hv0 T)) hθN
    calc ∑ p : G.Production T, (G.twoLawFactor P Q α T p).toReal *
          ∏ S, ((G.twoLawPoweredSum P Q α S).toReal - ε * v S) ^ G.mult T p S
        ≤ ∑ p : G.Production T, (G.twoLawFactor P Q α T p).toReal *
          (∏ S, (G.twoLawPoweredSum P Q α S).toReal ^ G.mult T p S
            - θ ^ N * ε * ∑ S, (G.mult T p S : ℝ) * v S) := Finset.sum_le_sum fun p _ => hpb p
      _ = (G.twoLawPoweredSum P Q α T).toReal - θ ^ N * ε * ∑ S, M T S * v S := by
          rw [hfix, hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (G.twoLawPoweredSum P Q α T).toReal - ε * v T := by linarith [hlast, hlast']
  have hZY := twoLawPoweredSum_le_of_step_le hPp.1 hQ α hY
  have hfin := hcon i₀ hvC
  have h1 := hZY i₀
  simp only [hYdef, ne_eq, hfin, not_false_eq_true, if_true] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (hθ0.trans (hw i₀ hfin))] at h2
  linarith [mul_pos hε hi₀]

/-! ### Finiteness on an affine reach -/

omit [DecidableEq V] in
/-- **A production with at most one reference is affine in its reference.** If the multiplicities
of a production total at most one, then `Π_S y(S)^{c(S)} = [Σ c = 0] + Σ_S c(S)·y(S)`. -/
theorem prod_pow_eq_of_sum_le_one {c : V → ℕ} (hc : ∑ S, c S ≤ 1) (y : V → ℝ) :
    ∏ S, y S ^ c S = (if ∑ S, c S = 0 then 1 else 0) + ∑ S, (c S : ℝ) * y S := by
  classical
  by_cases h0 : ∑ S, c S = 0
  · have hall : ∀ S, c S = 0 := fun S => (Finset.sum_eq_zero_iff.1 h0) S (Finset.mem_univ S)
    simp [hall]
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ S₀)
  have hS₀1 : c S₀ = 1 := by omega
  have hrest : ∑ S ∈ Finset.univ.erase S₀, c S = 0 := by omega
  have hother : ∀ S, S ≠ S₀ → c S = 0 := fun S hS =>
    (Finset.sum_eq_zero_iff.1 hrest) S (Finset.mem_erase.2 ⟨hS, Finset.mem_univ S⟩)
  rw [if_neg h0, zero_add, Finset.prod_eq_single S₀ (fun S _ hS => by rw [hother S hS, pow_zero])
      (fun h => absurd (Finset.mem_univ S₀) h),
    Finset.sum_eq_single S₀ (fun S _ hS => by rw [hother S hS, Nat.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ S₀) h), hS₀1, pow_one, Nat.cast_one, one_mul]

/-- **Finiteness on an affine reach.** At nonnegative `P` and strictly positive `Q`, on a skeleton:
let `D` be a set of rules containing the start `s`, closed under the references of the productions
of nonzero factor, on which every such production carries at most one reference. If the principal
block on `D` of the two-law mean matrix has radius below one, then `Z^{(α)}(s)` is finite: the
affine solve of the block is a finite supersolution of the system. -/
theorem twoLawPoweredSum_ne_top_of_affine {P Q : G.ProdFun}
    (hP : ∀ T (q : G.Production T), 0 ≤ P T q) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    {D : Finset V} {s : V} (hs : s ∈ D)
    (hclosed : ∀ T ∈ D, ∀ p : G.Production T, G.twoLawFactor P Q α T p ≠ 0 →
      ∀ S, G.mult T p S ≠ 0 → S ∈ D)
    (hlin : ∀ T ∈ D, ∀ p : G.Production T, G.twoLawFactor P Q α T p ≠ 0 → ∑ S, G.mult T p S ≤ 1)
    (hρ : componentRadius (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) D < 1) :
    G.twoLawPoweredSum P Q α s ≠ ⊤ := by
  classical
  set M := G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal with hMdef
  have hMnn : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg fun R p => ENNReal.toReal_nonneg
  set d : V → ℝ := fun T => ∑ p : G.Production T,
    (G.twoLawFactor P Q α T p).toReal * (if ∑ S, G.mult T p S = 0 then 1 else 0) with hddef
  have hd0 : ∀ T, 0 ≤ d T := fun T => Finset.sum_nonneg fun p _ =>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have hρ' : spectralRadius ℂ ((M.blockOn (D : Set V)).map Complex.ofReal) < 1 := by
    rw [← Matrix.ofReal_componentRadius]
    exact ENNReal.ofReal_lt_one.2 hρ
  obtain ⟨y, hy0, hy, -⟩ :=
    Matrix.exists_affine_of_spectralRadius_lt_one (Matrix.blockOn_nonneg hMnn _) hρ' hd0
  set Y : V → ℝ≥0∞ := fun T => if T ∈ D then ENNReal.ofReal (y T) else ⊤ with hYdef
  have hY : G.twoLawPoweredStep P Q α Y ≤ Y := by
    intro T
    by_cases hT : T ∈ D
    swap
    · simp only [hYdef, hT, if_false]
      exact le_top
    rw [G.twoLawPoweredStep_apply P Q α Y]
    have hterm : ∀ p : G.Production T, G.twoLawFactor P Q α T p * ∏ S, Y S ^ G.mult T p S
        = ENNReal.ofReal ((G.twoLawFactor P Q α T p).toReal *
            ((if ∑ S, G.mult T p S = 0 then 1 else 0) + ∑ S, (G.mult T p S : ℝ) * y S)) := by
      intro p
      by_cases hp : G.twoLawFactor P Q α T p = 0
      · rw [hp, zero_mul, ENNReal.toReal_zero, zero_mul, ENNReal.ofReal_zero]
      have hY' : ∀ S, Y S ^ G.mult T p S = ENNReal.ofReal (y S ^ G.mult T p S) := by
        intro S
        by_cases hS : G.mult T p S = 0
        · rw [hS, pow_zero, pow_zero, ENNReal.ofReal_one]
        · simp only [hYdef, hclosed T hT p hp S hS, if_true]
          rw [ENNReal.ofReal_pow (hy0 S)]
      rw [Finset.prod_congr rfl fun S _ => hY' S,
        ← ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hy0 S) _,
        prod_pow_eq_of_sum_le_one (hlin T hT p hp) y, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (twoLawFactor_ne_top α (hQ T p))]
    have hgnn : ∀ p : G.Production T, 0 ≤ (G.twoLawFactor P Q α T p).toReal *
        ((if ∑ S, G.mult T p S = 0 then 1 else 0) + ∑ S, (G.mult T p S : ℝ) * y S) :=
      fun p => mul_nonneg ENNReal.toReal_nonneg (add_nonneg (by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)))
    rw [Finset.sum_congr rfl fun p _ => hterm p,
      ← ENNReal.ofReal_sum_of_nonneg fun p _ => hgnn p]
    simp only [hYdef, hT, if_true]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hyT := congrFun hy T
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hyT
    have hblock : ∀ S, M.blockOn (D : Set V) T S * y S = M T S * y S := by
      intro S
      by_cases hS : S ∈ D
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hT) (Finset.mem_coe.2 hS)]
      · have hMS : M T S = 0 := by
          rw [hMdef, meanMatrix_apply]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hp : G.twoLawFactor P Q α T p = 0
          · rw [hp, ENNReal.toReal_zero, zero_mul]
          · by_cases hm : G.mult T p S = 0
            · rw [hm, Nat.cast_zero, mul_zero]
            · exact absurd (hclosed T hT p hp S hm) hS
        rw [Matrix.blockOn_of_notMem_right (by simpa using hS), hMS]
    rw [hyT, Finset.sum_congr rfl fun S _ => hblock S, hddef]
    simp only [hMdef, meanMatrix_apply, Finset.sum_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm (f := fun S p => (G.twoLawFactor P Q α T p).toReal *
      (G.mult T p S : ℝ) * y S)]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring)
  have hZY := twoLawPoweredSum_le_of_step_le hP hQ α hY s
  simp only [hYdef, hs, if_true] at hZY
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZY

/-! ### The floor and the criterion at priced laws and at the pricing of a mask -/

/-- **The floor at a priced second law.** At proper subcritical `P` (zeros allowed) and drawn rows
`Q`, on a skeleton: for `α ≥ 1`, `Z^{(α)}(R) ≥ 1` wherever finite. -/
theorem twoLawRadius_floor {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQ : Skeleton.IsDrawnRows G Q) :
    ∀ α : ℝ, 1 ≤ α → ∀ R : V,
      G.twoLawPoweredSum P Q α R ≠ ⊤ → 1 ≤ G.twoLawPoweredSum P Q α R :=
  fun _ hα _ hR => one_le_twoLawPoweredSum hPp hPs (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hα hR

/-- **The criterion at two priced laws.** At drawn rows `P`, `Q`, on a skeleton, from a start `s`:
if the two-law mean matrix `M^{(α)}(R, S) = Σ_p P(p|R)^α·Q(p|R)^{1−α}·c_p(S)` has block radius above
one on a cyclic component the start reaches, at an order `α ≥ 1`, then `Z^{(α)}(s) = ∞` and `α_c ≤
α`. -/
theorem twoLawRadius_criterion {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      ∀ α : ℝ, 1 ≤ α →
        1 < componentRadius (G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α))) C →
        G.twoLawPoweredSum P Q α s = ⊤ ∧ G.twoLawDivergenceOrder P Q s ≤ (α : EReal) := by
  intro C hC hCs α hα hρ
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  rw [meanMatrix_rpow_eq_twoLawFactor hPpos hQpos α] at hρ
  obtain ⟨T, hTC, hT⟩ :=
    exists_twoLawPoweredSum_eq_top_of_one_lt_componentRadius hPp hPs hQp hQs hQpos hα hρ
  obtain ⟨R, hRC, hRs⟩ := hCs
  have hTs := mem_downClosure_of_mem_cycComponents hC hRC hRs hTC
  have htop : G.twoLawPoweredSum P Q α s = ⊤ := by
    by_contra h
    exact twoLawPoweredSum_ne_top_of_mem_downClosure hPp hPs hPpos hQpos h hTs hT
  exact ⟨htop, twoLawDivergenceOrder_le_of_eq_top hPp hPs hQpos hα htop⟩

/-- **The criterion at the pricing of a mask.** Let `P` be proper subcritical rows equal to the
pricing of a mask on a kept set `A` (at a positive charge `γ` and mask shares `m`) on the rules the
start `s` reaches through kept productions, and `Q` priced rows, on a skeleton. If the two-law mean
matrix, read with the production factor (`0` on the productions `P` does not use), has block radius
above one on a cyclic component of the masked skeleton `G_A` that the start reaches in `G_A`, at an
order `α ≥ 1`, then `Z^{(α)}(s) = ∞` and `α_c ≤ α`. -/
theorem maskTwoLawRadius_criterion (s : V) {A : G.KeptSet}
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {m : ∀ R, (G.maskSub A).Production R → ℝ}
    (hm : G.IsMaskShare A m) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) :
    ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      ∀ α : ℝ, 1 ≤ α →
        1 < componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q α R p).toReal)) C →
        G.twoLawPoweredSum P Q α s = ⊤ ∧ G.twoLawDivergenceOrder P Q s ≤ (α : EReal) := by
  intro C hC hCs α hα hρ
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  obtain ⟨T, hTC, hT⟩ :=
    exists_twoLawPoweredSum_eq_top_of_one_lt_componentRadius hPp hPs hQp hQs hQpos hα hρ
  obtain ⟨R, hRC, hRs⟩ := hCs
  have hTs := mem_downClosure_of_mem_cycComponents hC hRC hRs hTC
  have htop : G.twoLawPoweredSum P Q α s = ⊤ := by
    by_contra h
    exact twoLawPoweredSum_ne_top_of_mem_maskDownClosure hPp hPs hQpos
      (fun R hR p hp => maskLaw_pos_of_mem hγ hm hPp hPA
        (mem_reachSet_maskSub_iff_usedReaches.2 hR) hp) h
      (mem_reachSet_maskSub_iff_usedReaches.1
        ((mem_reachSet_iff_mem_downClosure _ s _).2 hTs)) hT
  exact ⟨htop, twoLawDivergenceOrder_le_of_eq_top hPp hPs hQpos hα htop⟩

end Skeleton

end PricedGrammars

end DivergenceCriterion
