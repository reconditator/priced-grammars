/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.ComponentPassSolve
public import PricedGrammars.Pricing.MaskShares
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.GeometricMeanRadius
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.DerivationLaw.Divergence.TwoLawRadiusCriterion
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Skeleton.ChargedDerivation
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The component orders of two laws: Kingman's convexity and the path class

Two row assignments `P` and `Q` on one skeleton give each order `α` the two-law mean matrix
`M^{(α)}(R, S) = Σ_p P(p|R)^α·Q(p|R)^{1−α}·c_p(S)` (a production `P` does not use contributes `0`).
On a cyclic component `C` the start reaches, this file studies the radius `ρ(M^{(α)}|_C)` of the
principal block as a function of the order and reads the divergence order `α_c` on it:

* **Kingman's convexity.** `α ↦ ln ρ(M^{(α)}|_C)` is convex on all real orders: every entry is a
  sum of terms `e^{α·ln P + (1−α)·ln Q}·c_p(S)`, logarithmically convex in `α`, and the spectral
  radius inherits the geometric-mean bound;
* **the component order.** At `α = 1` the block is that of the mean matrix `M_P`, of radius below
  one, so the component order `α_C = sup {α ≥ 1 : ρ(M^{(α)}|_C) ≤ 1}` exceeds one; below it the
  radius is strictly below one, and by the criterion `α_c ≤ α_C`;
* **the path class.** Where every production of every rule the start reaches carries at most one
  reference, `α_c` is the least component order over the cyclic components the start reaches (`⊤`
  when there is none).

All three are proved at two priced laws and at the pricing of a mask read from a start.

## Main results

* `Skeleton.convexOn_log_componentRadius_twoLawFactor` — Kingman's convexity for the factor
  matrix.
* `Skeleton.one_lt_componentOrder`, `Skeleton.lt_one_of_lt_componentOrder` — two facts
  about
  a component order (the third, the bound on the divergence order, is
  `Skeleton.twoLawDivergenceOrder_le_componentOrder`).
* `Skeleton.twoLawRadius_componentOrder`, `Skeleton.twoLawRadius_pathClass` — at two
  priced laws.
* `Skeleton.maskTwoLawRadius_componentOrder`, `Skeleton.maskTwoLawRadius_pathClass` — at
  the pricing of a mask.

## Modeling decisions

* **The component order** is the `EReal` supremum of the real orders `α ≥ 1` at which the block
  radius is at most one, `⊤` when those orders are unbounded; the least component order over the
  reachable cyclic components is an `EReal` infimum, `⊤` when the start reaches no cycle.
* **The mask.** A mask is a kept set (`Skeleton.KeptSet`: a production kept at every rule),
  so the masked skeleton `G_A` is formed with no emptied rule; the four statements of
  the last section take one. At the pricing of a mask the factor matrix agrees, on the rules the
  start reaches through kept productions, with the matrix of a strictly positive assignment on the
  masked skeleton `G_A`; the cyclic components of `G_A` are components of that matrix, which gives
  the positivity of the radius and the radius of the block on the masked reach.
* **Rows, not priced grammars.** Nothing here forms, reweights or normalises a law.

## Scope

Off the path class, whether `α_c` equals the least component order is not addressed (only
`α_c ≤ α_C` is proved there). Nothing is claimed at components the start does not reach. A mask
that keeps no production at some rule is not treated here.

## Tags

Kingman's theorem, spectral radius, component order, divergence order, path class, mask
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Filter Set Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The entries are logarithmically convex -/

/-- **The two-law weight of a production is logarithmically linear in the order.** For positive
`x`, `y` and weights `a + b = 1`:
`x^{aα+bβ}·y^{1−(aα+bβ)} = (x^α·y^{1−α})^a·(x^β·y^{1−β})^b`. -/
theorem rpow_mul_rpow_mix {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (α β : ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    x ^ (a * α + b * β) * y ^ (1 - (a * α + b * β))
      = (x ^ α * y ^ (1 - α)) ^ a * (x ^ β * y ^ (1 - β)) ^ b := by
  rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _),
    Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
  have e : (1 - (a * α + b * β)) = (1 - α) * a + (1 - β) * b := by
    have hb : b = 1 - a := by linarith
    subst hb
    ring
  rw [e, Real.rpow_add hy, Real.rpow_add hx, show a * α = α * a by ring,
    show b * β = β * b by ring]
  ring

omit [DecidableEq V] in
/-- **Hölder over the productions.** If `φ ≤ ψ^a·χ^b` production by production (`ψ`, `χ`
nonnegative, `a, b > 0`, `a + b = 1`), the mean matrices obey the same bound entry by entry. -/
theorem meanMatrix_apply_le_rpow_mul_rpow {φ ψ χ : ∀ R, G.Production R → ℝ}
    (hψ : ∀ R p, 0 ≤ ψ R p) (hχ : ∀ R p, 0 ≤ χ R p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (h : ∀ R p, φ R p ≤ ψ R p ^ a * χ R p ^ b)
    (R S : V) :
    G.meanMatrix φ R S ≤ G.meanMatrix ψ R S ^ a * G.meanMatrix χ R S ^ b := by
  rw [meanMatrix_apply, meanMatrix_apply, meanMatrix_apply]
  have hc : ∀ p : G.Production R, (G.mult R p S : ℝ)
      = (G.mult R p S : ℝ) ^ a * (G.mult R p S : ℝ) ^ b := fun p => by
    rw [← Real.rpow_add' (Nat.cast_nonneg _) (by rw [hab]; exact one_ne_zero), hab,
      Real.rpow_one]
  calc ∑ p : G.Production R, φ R p * (G.mult R p S : ℝ)
      ≤ ∑ p : G.Production R, (ψ R p * (G.mult R p S : ℝ)) ^ a * (χ R p * (G.mult R p S : ℝ)) ^ b
          := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Real.mul_rpow (hψ R p) (Nat.cast_nonneg _), Real.mul_rpow (hχ R p) (Nat.cast_nonneg _)]
        calc φ R p * (G.mult R p S : ℝ)
            ≤ ψ R p ^ a * χ R p ^ b * (G.mult R p S : ℝ) :=
              mul_le_mul_of_nonneg_right (h R p) (Nat.cast_nonneg _)
          _ = ψ R p ^ a * χ R p ^ b * ((G.mult R p S : ℝ) ^ a * (G.mult R p S : ℝ) ^ b) := by
              rw [← hc p]
          _ = _ := by ring
    _ ≤ _ := Real.sum_rpow_mul_rpow_le _
        (fun p _ => mul_nonneg (hψ R p) (Nat.cast_nonneg _))
        (fun p _ => mul_nonneg (hχ R p) (Nat.cast_nonneg _)) ha hb hab

omit [DecidableEq V] in
/-- **The production factor is logarithmically convex in the order**, at strictly positive `Q`:
`φ_{aα+bβ} ≤ φ_α^a·φ_β^b` for the real values of the two-law production factor, with `a > 0` and
`a + b = 1`. -/
theorem toReal_twoLawFactor_mix_le {P Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 < Q T q)
    (α β : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a + b = 1) (R : V) (p : G.Production R) :
    (G.twoLawFactor P Q (a * α + b * β) R p).toReal
      ≤ (G.twoLawFactor P Q α R p).toReal ^ a * (G.twoLawFactor P Q β R p).toReal ^ b := by
  by_cases hP : 0 < P R p
  · rw [toReal_twoLawFactor _ hP (hQ R p), toReal_twoLawFactor _ hP (hQ R p),
      toReal_twoLawFactor _ hP (hQ R p), rpow_mul_rpow_mix hP (hQ R p) α β hab]
  · rw [toReal_twoLawFactor_of_not_pos _ hP, toReal_twoLawFactor_of_not_pos _ hP,
      Real.zero_rpow ha.ne', zero_mul]

/-- **Kingman's convexity for the two-law mean matrix.** At strictly positive `Q`, on a convex set
of orders where the block radius on `C` of the factor matrix is positive, the logarithm of that
radius is convex in the order. -/
theorem convexOn_log_componentRadius_twoLawFactor [Nonempty V] {P Q : G.ProdFun}
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) {C : Finset V} {s : Set ℝ} (hs : Convex ℝ s)
    (hpos : ∀ α ∈ s, 0 < componentRadius
      (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C) :
    ConvexOn ℝ s (fun α => Real.log (componentRadius
      (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C)) :=
  Matrix.convexOn_log_componentRadius hs
    (fun _ _ => G.meanMatrix_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (fun x _ y _ _ _ ha hb hab i _ j _ =>
      meanMatrix_apply_le_rpow_mul_rpow (fun _ _ => ENNReal.toReal_nonneg)
        (fun _ _ => ENNReal.toReal_nonneg) ha hb hab
        (toReal_twoLawFactor_mix_le hQ x y ha hab) i j) hpos

/-! ### The mean matrix at order one -/

omit [DecidableEq V] in
/-- At order one the two-law mean matrix in real powers is the mean matrix of `P`. -/
theorem meanMatrix_rpow_one (P Q : G.ProdFun) :
    G.meanMatrix (fun R p => P R p ^ (1 : ℝ) * Q R p ^ (1 - 1 : ℝ)) = G.meanMatrix P := by
  congr 1
  funext R p
  rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]

/-! ### Three facts about a component order -/

/-- **A component order exceeds one.** If `α ↦ ln g(α)` is convex on a convex set whose interior
contains `1`, `g` is positive there and `g(1) < 1`, then some order above one has `g ≤ 1`, so
`1 < sup {α ≥ 1 : g(α) ≤ 1}`. -/
theorem one_lt_componentOrder {g : ℝ → ℝ} {s : Set ℝ} (hconv : ConvexOn ℝ s fun α => Real.log (g α))
    (h1 : 1 ∈ interior s) (hpos : ∀ α ∈ s, 0 < g α) (hg1 : g 1 < 1) :
    (1 : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1}) := by
  have hcont : ContinuousAt (fun α => Real.log (g α)) 1 :=
    hconv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h1)
  have hlog1 : Real.log (g 1) < 0 := Real.log_neg (hpos 1 (interior_subset h1)) hg1
  have hev : ∀ᶠ α in 𝓝 (1 : ℝ), Real.log (g α) < 0 ∧ α ∈ s :=
    (hcont.eventually (gt_mem_nhds hlog1)).and (mem_interior_iff_mem_nhds.1 h1)
  obtain ⟨a, ⟨hla, has⟩, ha1⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists
  have hga : g a ≤ 1 := ((Real.log_neg_iff (hpos a has)).1 hla).le
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ha1) (le_sSup ⟨a, ⟨le_of_lt ha1, hga⟩, rfl⟩)

/-- **Below a component order the radius is below one.** If `α ↦ ln g(α)` is convex on a set
containing `[1, ∞)`, `g` is positive there and `g(1) < 1`, then `g(a) < 1` at every `a ≥ 1` below
`sup {α ≥ 1 : g(α) ≤ 1}`. -/
theorem lt_one_of_lt_componentOrder {g : ℝ → ℝ} {s : Set ℝ}
    (hconv : ConvexOn ℝ s fun α => Real.log (g α)) (hs : Set.Ici 1 ⊆ s)
    (hpos : ∀ α ∈ s, 0 < g α) (hg1 : g 1 < 1) {a : ℝ} (ha : 1 ≤ a)
    (hlt : (a : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧ g a ≤ 1})) :
    g a < 1 := by
  obtain ⟨_, ⟨a', ⟨ha'1, hga'⟩, rfl⟩, haa'⟩ := lt_sSup_iff.1 hlt
  have haa : a < a' := EReal.coe_lt_coe_iff.1 haa'
  have h1s : (1 : ℝ) ∈ s := hs (Set.mem_Ici.2 le_rfl)
  have ha's : a' ∈ s := hs (Set.mem_Ici.2 ha'1)
  have hd : 0 < a' - 1 := by linarith
  set t := (a' - a) / (a' - 1) with htdef
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : 0 ≤ 1 - t := by
    rw [htdef, sub_nonneg, div_le_one hd]
    linarith
  have hpt : t * 1 + (1 - t) * a' = a := by
    rw [htdef]
    field_simp
    ring
  have hmix := hconv.2 h1s ha's ht0.le ht1 (by ring)
  simp only [smul_eq_mul] at hmix
  rw [hpt] at hmix
  have hlog1 : Real.log (g 1) < 0 := Real.log_neg (hpos 1 h1s) hg1
  have hloga' : Real.log (g a') ≤ 0 := Real.log_nonpos (hpos a' ha's).le hga'
  have hloga : Real.log (g a) < 0 := by nlinarith [mul_nonneg ht1 (neg_nonneg.2 hloga')]
  exact (Real.log_neg_iff (hpos a (hs (Set.mem_Ici.2 ha)))).1 hloga

/-! ### At two priced laws -/

/-- **The block radius of the two-law mean matrix is positive on a cyclic component**, at strictly
positive `P` and `Q`: the component is a component of the matrix, whose Perron root is positive. -/
theorem componentRadius_meanMatrix_rpow_pos {P Q : G.ProdFun}
    (hP : ∀ T (q : G.Production T), 0 < P T q) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    0 < componentRadius (G.meanMatrix fun R p => P R p ^ α * Q R p ^ (1 - α)) C := by
  have hpos : G.IsPositiveLaw fun R p => P R p ^ α * Q R p ^ (1 - α) := fun R p =>
    mul_pos (Real.rpow_pos_of_pos (hP R p) α) (Real.rpow_pos_of_pos (hQ R p) _)
  have hcl := PoweredComponent.isClass_poweredMatrix hpos 1 hC
  rw [poweredMatrix_one] at hcl
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := PoweredComponent.exists_perron_pair_componentRadius
    (G.meanMatrix_nonneg fun R p => (hpos R p).le) hcl
  exact h

/-- **The component orders at two priced laws.** At drawn rows `P`, `Q`, on a skeleton, from a start
`s`: at order one the two-law mean matrix is the mean matrix `M_P`; and at every cyclic component
`C` the start reaches, `α ↦ ln ρ(M^{(α)}|_C)` is convex on all real orders, negative at order one,
the component order `α_C = sup {α ≥ 1 : ρ(M^{(α)}|_C) ≤ 1}` exceeds one, and `α_c ≤ α_C`. -/
theorem twoLawRadius_componentOrder {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    G.meanMatrix (fun R p => P R p ^ (1 : ℝ) * Q R p ^ (1 - 1 : ℝ)) = G.meanMatrix P ∧
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      ConvexOn ℝ Set.univ (fun α : ℝ =>
        Real.log (componentRadius (G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α))) C)) ∧
      Real.log (componentRadius (G.meanMatrix P) C) < 0 ∧
      (1 : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) ∧
      G.twoLawDivergenceOrder P Q s ≤ sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) := by
  have : Nonempty V := ⟨s⟩
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  refine ⟨meanMatrix_rpow_one P Q, fun C hC _ => ?_⟩
  have hpos : ∀ α : ℝ,
      0 < componentRadius (G.meanMatrix fun R p => P R p ^ α * Q R p ^ (1 - α)) C :=
    fun α => componentRadius_meanMatrix_rpow_pos hPpos hQpos α hC
  have hconv : ConvexOn ℝ Set.univ (fun α : ℝ =>
      Real.log (componentRadius (G.meanMatrix (fun R p => P R p ^ α * Q R p ^ (1 - α))) C)) := by
    simp only [meanMatrix_rpow_eq_twoLawFactor hPpos hQpos]
    refine convexOn_log_componentRadius_twoLawFactor hQpos convex_univ fun α _ => ?_
    rw [← meanMatrix_rpow_eq_twoLawFactor hPpos hQpos]
    exact hpos α
  have hone : componentRadius (G.meanMatrix fun R p => P R p ^ (1 : ℝ) * Q R p ^ (1 - 1 : ℝ)) C
      = componentRadius (G.meanMatrix P) C := by rw [meanMatrix_rpow_one]
  have hlt1 : componentRadius (G.meanMatrix P) C < 1 :=
    componentRadius_lt_one_of_spectralRadius_lt_one (G.meanMatrix_nonneg hPp.1) hPs C
  have hg1 : componentRadius (G.meanMatrix fun R p => P R p ^ (1 : ℝ) * Q R p ^ (1 - 1 : ℝ)) C
      < 1 := hone ▸ hlt1
  refine ⟨hconv, Real.log_neg (hone ▸ hpos 1) hlt1,
    one_lt_componentOrder hconv (by rw [interior_univ]; exact Set.mem_univ 1)
      (fun α _ => hpos α) hg1, twoLawDivergenceOrder_le_componentOrder fun α hα hρ => ?_⟩
  exact (twoLawRadius_criterion hP hQ s C hC ‹_› α hα hρ).1

/-- **The path class at two priced laws.** At drawn rows `P`, `Q`, on a skeleton, from a start `s`
whose every reachable production carries at most one reference: the divergence order is the least
component order over the cyclic components the start reaches (`⊤` when it reaches none). -/
theorem twoLawRadius_pathClass {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    Condensation.IsPathClassFrom G s →
      G.twoLawDivergenceOrder P Q s =
        ⨅ (C ∈ Condensation.cycComponents G) (_ : ∃ R ∈ C, R ∈ Condensation.downClosure G s),
          sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
            componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) := by
  intro hpath
  have : Nonempty V := ⟨s⟩
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hc := (twoLawRadius_componentOrder hP hQ s).2
  refine le_antisymm (le_iInf₂ fun C hC => le_iInf fun hCs => (hc C hC hCs).2.2.2) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hxc, hxI⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h1x : 1 ≤ x := by
    have h := one_le_twoLawDivergenceOrder hPp hPs Q s
    exact EReal.coe_le_coe_iff.1 (h.trans hxc.le)
  -- every reachable cyclic component has block radius below one at `x`
  have hclass : ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      componentRadius (G.poweredMatrix (fun R p => P R p ^ x * Q R p ^ (1 - x)) 1) C < 1 := by
    intro C hC hCs
    rw [poweredMatrix_one]
    obtain ⟨hconv, hlog, -, -⟩ := hc C hC hCs
    have hg1 : componentRadius
        (G.meanMatrix fun R p => P R p ^ (1 : ℝ) * Q R p ^ (1 - 1 : ℝ)) C < 1 := by
      rw [meanMatrix_rpow_one]
      exact (Real.log_neg_iff (by
        rw [← meanMatrix_rpow_one P Q]
        exact componentRadius_meanMatrix_rpow_pos hPpos hQpos 1 hC)).1 hlog
    refine lt_one_of_lt_componentOrder hconv (Set.subset_univ _)
      (fun α _ => componentRadius_meanMatrix_rpow_pos hPpos hQpos α hC) hg1 h1x ?_
    exact lt_of_lt_of_le hxI (iInf₂_le_of_le C hC (iInf_le _ hCs))
  have hpos' : G.IsPositiveLaw fun R p => P R p ^ x * Q R p ^ (1 - x) := fun R p =>
    mul_pos (Real.rpow_pos_of_pos (hPpos R p) x) (Real.rpow_pos_of_pos (hQpos R p) _)
  have hD := PoweredDivergence.componentRadius_downClosure_lt_one hpos' hclass
  rw [poweredMatrix_one, meanMatrix_rpow_eq_twoLawFactor hPpos hQpos] at hD
  have hs : s ∈ Condensation.downClosure G s := (Condensation.mem_downClosure G s s).2 (Or.inl rfl)
  have hfin := twoLawPoweredSum_ne_top_of_affine hPp.1 hQpos x hs
    (fun T hT p _ S hS => PoweredDivergence.mem_downClosure_of_mult hT hS)
    (fun T hT p _ => hpath T hT p) hD
  exact absurd (le_twoLawDivergenceOrder h1x hfin) (not_le.2 hxc)

/-! ### At the pricing of a mask -/

omit [DecidableEq V] in
/-- **Reading a mean matrix on the masked skeleton.** If `φ` vanishes off the kept productions of
the rules of `D` and `ψ` agrees with `φ` on the kept productions of those rules, then on every
`C ⊆ D` the principal blocks of the mean matrix of `φ` on `G` and of the mean matrix of `ψ` on the
masked skeleton `G_A` coincide. -/
theorem blockOn_meanMatrix_eq_maskSub {A : G.KeptSet} {φ : G.ProdFun}
    {ψ : (G.maskSub A).ProdFun} {D : Finset V}
    (hoff : ∀ R ∈ D, ∀ p : G.Production R, p ∉ A R → φ R p = 0)
    (hψ : ∀ R ∈ D, ∀ p : (G.maskSub A).Production R, ψ R p = φ R p.1) {C : Finset V} (hC : C ⊆ D) :
    (G.meanMatrix φ).blockOn (C : Set V)
      = ((G.maskSub A).meanMatrix ψ).blockOn (C : Set V) := by
  ext R S
  by_cases hRS : R ∈ (C : Set V) ∧ S ∈ (C : Set V)
  · rw [Matrix.blockOn_of_mem hRS.1 hRS.2, Matrix.blockOn_of_mem hRS.1 hRS.2, meanMatrix_apply,
      meanMatrix_apply]
    have hRD : R ∈ D := hC hRS.1
    have hext : ∀ p : G.Production R, φ R p = G.maskExtend A (fun R' p' => φ R' p'.1) R p := by
      intro p
      by_cases hp : p ∈ A R
      · rw [G.maskExtend_of_mem A _ hp]
      · rw [G.maskExtend_of_notMem A _ hp, hoff R hRD p hp]
    rw [Finset.sum_congr rfl fun p _ => by rw [hext p],
      G.sum_maskExtend_mul A _ R (fun p => (G.mult R p S : ℝ))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hψ R hRD p]
    rfl
  · rw [not_and_or] at hRS
    rcases hRS with hR | hS
    · rw [Matrix.blockOn_of_notMem_left hR, Matrix.blockOn_of_notMem_left hR]
    · rw [Matrix.blockOn_of_notMem_right hS, Matrix.blockOn_of_notMem_right hS]

/-- **The factor matrix at the pricing of a mask, read on the masked skeleton.** Let `P` be proper
rows equal to the pricing of a mask `A` on the rules the start `s` reaches through kept productions,
and `Q` strictly positive. At every order there is a strictly positive assignment `ψ` on the masked
skeleton `G_A` whose powered matrix at order one has, on every set `C` inside the masked reach, the
block radius of the two-law factor matrix. Here `γ` is a positive charge and the pricing of the mask
is taken at a share vector `m` of the mask. -/
theorem exists_maskSub_positive_twoLawFactor {s : V}
    {A : G.KeptSet} {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, (G.maskSub A).Production R → ℝ} (hm : G.IsMaskShare A m) {P : G.ProdFun}
    (hPp : G.IsProperLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ) :
    ∃ ψ : (G.maskSub A).ProdFun, (G.maskSub A).IsPositiveLaw ψ ∧
      ∀ C : Finset V, C ⊆ Condensation.downClosure (G.maskSub A) s →
        componentRadius (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C
          = componentRadius ((G.maskSub A).poweredMatrix ψ 1) C := by
  classical
  refine ⟨fun R p => if R ∈ (G.maskSub A).reachSet s then
    (G.twoLawFactor P Q α R p.1).toReal else 1, fun R p => ?_, fun C hC => ?_⟩
  · by_cases hR : R ∈ (G.maskSub A).reachSet s
    · simp only [hR, if_true]
      have hP := maskLaw_pos_of_mem hγ hm hPp hPA hR p.2
      exact ENNReal.toReal_pos (twoLawFactor_ne_zero α hP (hQ R p.1))
        (twoLawFactor_ne_top α (hQ R p.1))
    · simp only [hR, if_false]
      exact zero_lt_one
  · rw [poweredMatrix_one, componentRadius_eq, componentRadius_eq,
      blockOn_meanMatrix_eq_maskSub (D := Condensation.downClosure (G.maskSub A) s) ?_ ?_ hC]
    · intro R hR p hp
      have hRr := (mem_reachSet_iff_mem_downClosure _ s R).2 hR
      have hP0 : P R p = 0 := by
        rw [hPA R hRr p]
        exact G.maskExtend_of_notMem A _ hp
      exact toReal_twoLawFactor_of_not_pos α (by rw [hP0]; exact lt_irrefl 0)
    · intro R hR p
      simp only [(mem_reachSet_iff_mem_downClosure _ s R).2 hR, if_true]

/-- **The component orders at the pricing of a mask.** Let `P` be proper subcritical rows equal to
the pricing of a mask `A` (at a positive charge `γ` and mask shares `m`) on the rules the start `s`
reaches through kept productions, and `Q` priced rows, on a skeleton. At order one the factor matrix
is the mean matrix `M_P`; and at every cyclic component `C` of the masked skeleton `G_A` that the
start reaches in `G_A`, `α ↦ ln ρ(M^{(α)}|_C)` is convex on `ℝ`, negative at order one, the
component order exceeds one, and `α_c ≤ α_C`. -/
theorem maskTwoLawRadius_componentOrder (s : V) {A : G.KeptSet}
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {m : ∀ R, (G.maskSub A).Production R → ℝ}
    (hm : G.IsMaskShare A m) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) :
    G.meanMatrix (fun R p => (G.twoLawFactor P Q 1 R p).toReal) = G.meanMatrix P ∧
    ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      ConvexOn ℝ Set.univ (fun α : ℝ =>
        Real.log (componentRadius
          (G.meanMatrix (fun R p => (G.twoLawFactor P Q α R p).toReal)) C)) ∧
      Real.log (componentRadius (G.meanMatrix P) C) < 0 ∧
      (1 : EReal) < sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤ 1}) ∧
      G.twoLawDivergenceOrder P Q s ≤ sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
          1}) := by
  have : Nonempty V := ⟨s⟩
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hone := meanMatrix_twoLawFactor_one hPp.1 Q
  refine ⟨hone, fun C hC hCs => ?_⟩
  obtain ⟨R₀, hR₀C, hR₀s⟩ := hCs
  have hCD : C ⊆ Condensation.downClosure (G.maskSub A) s := fun T hT =>
    mem_downClosure_of_mem_cycComponents hC hR₀C hR₀s hT
  have hpos : ∀ α : ℝ, 0 < componentRadius
      (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C := by
    intro α
    obtain ⟨ψ, hψ, heq⟩ := exists_maskSub_positive_twoLawFactor hγ hm hPp hPA hQpos α
    rw [heq C hCD]
    obtain ⟨-, -, -, -, -, -, -, -, h⟩ := PoweredComponent.exists_perron_pair_componentRadius
      (SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hψ R p).le) 1)
      (PoweredComponent.isClass_poweredMatrix hψ 1 hC)
    exact h
  have hconv := convexOn_log_componentRadius_twoLawFactor hQpos convex_univ (C := C)
    (P := P) fun α _ => hpos α
  have hlt1 : componentRadius (G.meanMatrix P) C < 1 :=
    componentRadius_lt_one_of_spectralRadius_lt_one (G.meanMatrix_nonneg hPp.1) hPs C
  have hg1 : componentRadius
      (G.meanMatrix fun R p => (G.twoLawFactor P Q 1 R p).toReal) C < 1 := by
    rw [hone]
    exact hlt1
  refine ⟨hconv,
    Real.log_neg (hone ▸ hpos 1) hlt1,
    one_lt_componentOrder hconv (by rw [interior_univ]; exact Set.mem_univ 1) (fun α _ => hpos α)
        hg1,
    twoLawDivergenceOrder_le_componentOrder fun α hα hρ => ?_⟩
  exact (maskTwoLawRadius_criterion s hγ hm hPp hPs hPA hQ C hC ⟨R₀, hR₀C, hR₀s⟩ α hα
    hρ).1

/-- **The path class at the pricing of a mask.** With `P` the pricing of a mask read from `s` and
`Q` priced rows, as in `maskTwoLawRadius_componentOrder`, when every kept production of every rule
the start reaches in `G_A` carries at most one reference: the divergence order is the least
component order over the cyclic components of `G_A` the start reaches in `G_A` (`⊤` when it reaches
none). Here `γ` is a positive charge, `P` is proper and subcritical, and the pricing of the mask is
taken at a share vector `m` of the mask. -/
theorem maskTwoLawRadius_pathClass (s : V) {A : G.KeptSet}
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {m : ∀ R, (G.maskSub A).Production R → ℝ}
    (hm : G.IsMaskShare A m) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P)
    (hPA : ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m R p)
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) :
    Condensation.IsPathClassFrom (G.maskSub A) s →
      G.twoLawDivergenceOrder P Q s =
        ⨅ (C ∈ Condensation.cycComponents (G.maskSub A))
          (_ : ∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s),
          sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
            componentRadius (G.meanMatrix (fun R p => (G.twoLawFactor P Q a R p).toReal)) C ≤
              1}) := by
  intro hpath
  have : Nonempty V := ⟨s⟩
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hc := (maskTwoLawRadius_componentOrder s hγ hm hPp hPs hPA hQ).2
  have hone := meanMatrix_twoLawFactor_one hPp.1 Q
  refine le_antisymm (le_iInf₂ fun C hC => le_iInf fun hCs => (hc C hC hCs).2.2.2) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hxc, hxI⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h1x : 1 ≤ x := by
    have h := one_le_twoLawDivergenceOrder hPp hPs Q s
    exact EReal.coe_le_coe_iff.1 (h.trans hxc.le)
  have hsub : ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      C ⊆ Condensation.downClosure (G.maskSub A) s := fun C hC hCs T hT => by
    obtain ⟨R₀, hR₀C, hR₀s⟩ := hCs
    exact mem_downClosure_of_mem_cycComponents hC hR₀C hR₀s hT
  obtain ⟨ψ, hψpos, heq⟩ := exists_maskSub_positive_twoLawFactor hγ hm hPp hPA hQpos x
  have hclass : ∀ C ∈ Condensation.cycComponents (G.maskSub A),
      (∃ R ∈ C, R ∈ Condensation.downClosure (G.maskSub A) s) →
      componentRadius ((G.maskSub A).poweredMatrix ψ 1) C < 1 := by
    intro C hC hCs
    rw [← heq C (hsub C hC hCs)]
    obtain ⟨hconv, hlog, -, -⟩ := hc C hC hCs
    have hposC : ∀ α : ℝ, 0 < componentRadius
        (G.meanMatrix fun R p => (G.twoLawFactor P Q α R p).toReal) C := by
      intro α
      obtain ⟨ψ', hψ', heq'⟩ := exists_maskSub_positive_twoLawFactor hγ hm hPp hPA hQpos α
      rw [heq' C (hsub C hC hCs)]
      obtain ⟨-, -, -, -, -, -, -, -, h⟩ := PoweredComponent.exists_perron_pair_componentRadius
        (SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hψ' R p).le) 1)
        (PoweredComponent.isClass_poweredMatrix hψ' 1 hC)
      exact h
    have hg1 : componentRadius
        (G.meanMatrix fun R p => (G.twoLawFactor P Q 1 R p).toReal) C < 1 := by
      rw [hone]
      exact (Real.log_neg_iff (hone ▸ hposC 1)).1 hlog
    refine lt_one_of_lt_componentOrder hconv (Set.subset_univ _)
      (fun α _ => hposC α) hg1 h1x ?_
    exact lt_of_lt_of_le hxI (iInf₂_le_of_le C hC (iInf_le _ hCs))
  have hD := PoweredDivergence.componentRadius_downClosure_lt_one hψpos hclass
  rw [← heq _ subset_rfl] at hD
  have hs : s ∈ Condensation.downClosure (G.maskSub A) s :=
    (Condensation.mem_downClosure _ s s).2 (Or.inl rfl)
  have hkept : ∀ T ∈ Condensation.downClosure (G.maskSub A) s, ∀ p : G.Production T,
      G.twoLawFactor P Q x T p ≠ 0 → p ∈ A T := by
    intro T hT p hp
    by_contra hpA
    have hP0 : P T p = 0 := by
      rw [hPA T ((mem_reachSet_iff_mem_downClosure _ s T).2 hT) p]
      exact G.maskExtend_of_notMem A _ hpA
    have h := pos_of_twoLawFactor_ne_zero hp
    rw [hP0] at h
    exact lt_irrefl 0 h
  have hfin := twoLawPoweredSum_ne_top_of_affine hPp.1 hQpos x hs
    (fun T hT p hp S hS => PoweredDivergence.mem_downClosure_of_mult (G := G.maskSub A) hT
      (p := ⟨p, hkept T hT p hp⟩) hS)
    (fun T hT p hp => hpath T hT ⟨p, hkept T hT p hp⟩) hD
  exact absurd (le_twoLawDivergenceOrder h1x hfin) (not_le.2 hxc)

end Skeleton

end PricedGrammars
