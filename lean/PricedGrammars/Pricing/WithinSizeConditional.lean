/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.OrderOneGap
import PricedGrammars.Pricing.SizeTargetReading

/-!
# The conditional law given the size, under the size tilt below the wall and the extinction dual

For a table `f` of row values on a skeleton, the conditional of `f` given the size `n` at a
derivation `τ` of size `n` from `s` is `f(τ) / f(Der_n(s))`, with `f(τ)` the likelihood of `τ`
read in `[0, ∞]` and `f(Der_n(s)) = G.strataSum f s n 1` the mass of the size `n`. This module
shows that this conditional is the same for a proper law `Q`, for its size-tilted reading
`G.sizeTiltRows Q x` at every `0 < x` below the radius of convergence `G.sizeWall Q s`, and for
its extinction-dual rows `G.extinctionDualRows Q` (the law conditioned on finishing), at every
size of positive mass: each of the two tables multiplies the likelihood of every derivation of
size `n` by one finite nonzero number.

## Main results

* `Skeleton.ofReal_prob_div_strataSum_eq_of_proportional` — two tables whose likelihoods, on the
  derivations of size `n` from `s`, differ by a common factor `c ∈ (0, ∞)` have the same
  conditional given the size `n`.
* `Skeleton.ofReal_prob_div_strataSum_sizeTiltRows` — for a nonnegative table `Q`, a size `n` of
  positive mass and `0 < x` with `x` below `G.sizeWall Q s`, the size-tilted reading has the
  conditional of `Q` given the size `n`.
* `Skeleton.ofReal_prob_div_strataSum_extinctionDualRows` — on a skeleton, for a proper
  law `Q` and a size `n` of positive mass, the extinction-dual rows have the conditional of `Q`
  given the size `n`; the finishing probability `q_s` is not assumed positive (it follows from
  the positive mass) nor below one.
* `Skeleton.withinSize_conditional_sizeTiltRows_and_extinctionDualRows` — the two previous
  statements together, for a proper law on a skeleton.

## Modeling decisions

* **Values in `[0, ∞]`.** Likelihoods enter as `ENNReal.ofReal (τ.prob f)` and the mass of a size is
  the stratum sum `G.strataSum f s n 1`; the conditional is the quotient in `ℝ≥0∞`. At a derivation
  of size `n` this is the elementary conditional; at a size of mass zero both sides would be junk
  values, and every result but `Skeleton.ofReal_prob_div_strataSum_eq_of_proportional` asks the size
  `n` to carry positive mass under `Q`.
* **The tables.** The size-tilted reading is `Skeleton.sizeTiltRows` and its radius of
  convergence `Skeleton.sizeWall`; the law conditioned on finishing is
  `Skeleton.extinctionDualRows`. The statements compare the conditionals of these tables and
  define no new one.
* **The size of a derivation** is `DerivationLaw.nodeCount`.

## Scope

* The equality is stated derivation by derivation for derivations of size `n` only; at a
  derivation of another size the quotient is not the conditional and nothing is claimed.
* The size-tilt result asks `0 < x` and `x` strictly below the radius of convergence, where the
  size transform is finite; the radius itself is not treated.
* The extinction-dual result asks a proper law, the hypothesis under
  which the likelihood under the extinction-dual rows is the likelihood divided by `q_s`.
* Conditioning on a set of sizes, or on a statistic other than the size, is not treated.

## Tags

conditional law, size, size tilt, Boltzmann, extinction-dual rows, finishing
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Proportional likelihoods within a size give the same conditional given the size**: if the
likelihood under `g` of every derivation of size `n` from `s` is `c` times its likelihood under
`f`, with `c ∈ (0, ∞)`, the two tables have the same conditional given the size `n`. -/
theorem ofReal_prob_div_strataSum_eq_of_proportional {f g : G.ProdFun} {s : V} {n : ℕ}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : ∀ σ : G.Derivation s, nodeCount σ = n →
      ENNReal.ofReal (σ.prob g) = c * ENNReal.ofReal (σ.prob f))
    (τ : G.Derivation s) (hτ : nodeCount τ = n) :
    ENNReal.ofReal (τ.prob f) / G.strataSum f s n 1 =
      ENNReal.ofReal (τ.prob g) / G.strataSum g s n 1 := by
  have hS : G.strataSum g s n 1 = c * G.strataSum f s n 1 := by
    rw [strataSum_one_eq, strataSum_one_eq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ => ?_
    split_ifs with hσ
    · exact h σ hσ
    · simp
  rw [hS, h τ hτ, ENNReal.mul_div_mul_left _ _ hc0 hct]

/-- **The size-tilted reading keeps the conditional given the size**: at `0 < x` below the radius of
convergence, the conditional of `G.sizeTiltRows Q x` given a size `n` of positive mass is that of
the nonnegative table `Q`. -/
theorem ofReal_prob_div_strataSum_sizeTiltRows {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {s : V} {n : ℕ}
    (hn : G.strataSum Q s n 1 ≠ 0) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall Q s) (τ : G.Derivation s) (hτ : nodeCount τ = n) :
    ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
      ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) /
        G.strataSum (G.sizeTiltRows Q x) s n 1 := by
  have hZt : sizeTransform G Q x s ≠ ⊤ := sizeTransform_ne_top_of_lt_sizeWall hxw
  have hx0 : ENNReal.ofReal x ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hx).ne'
  have hZ0 : sizeTransform G Q x s ≠ 0 := by
    rw [sizeTransform_eq_tsum_strataSum]
    intro h0
    exact mul_ne_zero hx0 hn (ENNReal.tsum_eq_zero.mp h0 n)
  refine ofReal_prob_div_strataSum_eq_of_proportional
    (c := ENNReal.ofReal x ^ n / sizeTransform G Q x s) ?_ ?_ ?_ τ hτ
  · exact ENNReal.div_ne_zero.mpr ⟨hx0, hZt⟩
  · exact ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hZ0
  · intro σ hσ
    rw [prob_sizeTiltRows_of_ne_top hQ hx σ hZt, hσ,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZt), ENNReal.ofReal_toReal hZt,
      ENNReal.ofReal_mul (pow_nonneg hx.le _), ENNReal.ofReal_pow hx.le, div_eq_mul_inv,
      div_eq_mul_inv]
    ring

/-- **Conditioning on finishing keeps the conditional given the size**: on a skeleton,
the conditional of the extinction-dual rows of a proper law `Q` given a size `n` of positive mass
is that of `Q`. -/
theorem ofReal_prob_div_strataSum_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} {n : ℕ} (hn : G.strataSum Q s n 1 ≠ 0)
    (τ : G.Derivation s) (hτ : nodeCount τ = n) :
    ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
      ENNReal.ofReal (τ.prob (G.extinctionDualRows Q)) /
        G.strataSum (G.extinctionDualRows Q) s n 1 := by
  obtain ⟨σ, -, hσ⟩ := exists_prob_pos_of_strataSum_ne_zero hQ.1 hn
  have hq : 0 < G.extinctionVector Q s := by
    rcases (extinctionVector_mem_Icc hQ s).1.lt_or_eq with h | h
    · exact h
    · have hmul := prob_extinctionDualRows_mul hQ σ
      rw [← h, mul_zero] at hmul
      linarith
  refine ofReal_prob_div_strataSum_eq_of_proportional
    (c := (ENNReal.ofReal (G.extinctionVector Q s))⁻¹) ?_ ?_ ?_ τ hτ
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hq).ne'
  · intro σ _
    rw [prob_extinctionDualRows hQ, ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv, mul_comm]

/-- **The conditional of a proper law given the size, twice kept**: on a skeleton, for
a proper law `Q` and a size `n` of positive mass from `s`, the conditional of `Q` given the size
`n` is that of its size-tilted reading at every `0 < x` below the radius of convergence, and that
of its extinction-dual rows. -/
theorem withinSize_conditional_sizeTiltRows_and_extinctionDualRows
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) (n : ℕ) (hn : G.strataSum Q s n 1 ≠ 0) :
    (∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall Q s →
      ∀ τ : G.Derivation s, nodeCount τ = n →
        ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
          ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) /
            G.strataSum (G.sizeTiltRows Q x) s n 1) ∧
    ∀ τ : G.Derivation s, nodeCount τ = n →
      ENNReal.ofReal (τ.prob Q) / G.strataSum Q s n 1 =
        ENNReal.ofReal (τ.prob (G.extinctionDualRows Q)) /
          G.strataSum (G.extinctionDualRows Q) s n 1 :=
  ⟨fun _ hx hxw τ hτ => ofReal_prob_div_strataSum_sizeTiltRows hQ.1 hn hx hxw τ hτ,
    fun τ hτ => ofReal_prob_div_strataSum_extinctionDualRows hQ hn τ hτ⟩

end Skeleton

end PricedGrammars
