/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PhantomShare
public import PricedGrammars.Countable.RuleCutLowerEnd
import PricedGrammars.Countable.SolverObjects

/-!
# With share scales bounded below one nothing escapes

If the shares at every rule add to at most `r < 1`, then at a positive charge every vector `x`
finite at every rule (every solved charge among them) has harmonic part zero: the mean matrix of
its pricing output shrinks `x` by the factor `r`, so its powers drive `x` to `0`. The decomposition
of `x` then has two terms: `x` is the expected charge of its pricing output plus the potential of
the deficit times `x`, `(1 − 𝔰) ⊙ x`. Beside it, the share that a rule does not pass on to its
references enters its one-step balance as that share times `x(R)`, in each of the forms it takes:
the share scale's deficit `1 − 𝔰(R)`, the phantoms' share, and the share of a tail stop.

## Main results

* `CountableSkeleton.harmonicPart_eq_zero_of_shareScale_le_of_lt_one` — at a positive charge, at
  shares of share scale at most `r < 1` at every rule, the harmonic part at any vector finite at
  every rule is `0`.
* `CountableSkeleton.expectedCharge_add_potential_of_shareScale_le_of_lt_one` — under the same
  hypotheses `x` is the expected charge of its pricing output plus the potential of `(1 − 𝔰) ⊙ x`.
* `CountableSkeleton.chargePerNode_add_meanMatrix_smul_add_unpaidShare` — at unnormalised shares,
  at a rule where the share scale is at most one and `x` is fixed and positive, the charge per
  node, the references' share `(M x)(R)` and `((1 − 𝔰(R)) + dft_x(R))·x(R)` add to `x(R)`.
* `CountableSkeleton.pricingOutput_none_mul_tailStopCharge` — in the skeleton with a tail stop,
  at any vector, the tail stop's probability under the pricing output times its charge `g(R) > 0`
  is the tail share times `x(R)`, whatever `g(R)`.

## Modeling decisions

* The vector `x` is any vector finite at every rule in the first two results; no fixed-point
  property is asked, since the bound `(M x)(R) ≤ 𝔰(R)·x(R)` holds at every such vector.
* The unpaid share is `(1 − 𝔰(R)) + dft_x(R)`, with truncated subtraction exact because
  `𝔰(R) ≤ 1`; `dft_x` is `CountableSkeleton.phantomShare`.

## Scope

* At share scale one the harmonic part need not vanish
  (`CountableSkeleton.BoundaryWalkWitness.not_isExactProfile_third`); nothing here bounds it there.
* The three forms of the dropped share are stated one by one; no single identity on a skeleton
  with a tail stop and phantoms together is stated, and the balance with the unpaid share asks for
  unnormalised shares, which the shares of a skeleton with a tail stop need not be.

## Tags

countable skeleton, share scale, harmonic part, potential, unpaid share, phantom, tail stop
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Below share scale one the harmonic part vanishes**: at a positive charge, at shares of share
scale at most `r < 1` at every rule, the harmonic part at any vector finite at every rule is `0`.
The mean matrix of the pricing output maps `x` below `r • x`. -/
theorem harmonicPart_eq_zero_of_shareScale_le_of_lt_one {x : V → ℝ≥0∞} {r : ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hr : r < 1) (hms : ∀ R, G.shareScale m R ≤ r)
    (hfin : ∀ S, x S ≠ ⊤) :
    G.harmonicPart γ m x = 0 := by
  set K := G.meanMatrix (G.pricingOutput γ m x)
  have hKx : K • x ≤ r • x := fun R => by
    have h := chargePerNode_add_meanMatrix_smul_pricingOutput (m := m) hγ hfin R
    rw [Pi.add_apply] at h
    calc (K • x) R ≤ G.chargePerNode γ (G.pricingOutput γ m x) R + (K • x) R := le_add_self
      _ = G.shareScale m R * x R := h
      _ ≤ r * x R := by gcongr; exact hms R
  have hexc : NonnegKernel.IsExcessive K x := fun R =>
    (hKx R).trans (by simpa [Pi.smul_apply, smul_eq_mul] using
      mul_le_of_le_one_left' (a := x R) hr.le)
  exact (NonnegKernel.harmonicPart_eq_zero_iff_tendsto hexc).2
    (NonnegKernel.tendsto_pow_smul_zero_of_le_smul hr hKx hfin)

/-- **Below share scale one a finite vector is its expected charge plus the potential of the
deficit**: at a positive charge, at shares of share scale at most `r < 1` at every rule, at any
vector `x` finite at every rule, `x = y + Σ_k M^k((1 − 𝔰) ⊙ x)` with `y` the expected charge of
the pricing output at `x` and `M` its mean matrix. -/
theorem expectedCharge_add_potential_of_shareScale_le_of_lt_one {x : V → ℝ≥0∞} {r : ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hr : r < 1) (hms : ∀ R, G.shareScale m R ≤ r)
    (hfin : ∀ S, x S ≠ ⊤) :
    G.expectedCharge γ (G.pricingOutput γ m x) +
        (G.meanMatrix (G.pricingOutput γ m x)).potential (fun R => (1 - G.shareScale m R) * x R)
      = x := by
  have h := expectedCharge_add_potential_add_harmonicPart hγ (fun R => (hms R).trans hr.le) hfin
  rwa [harmonicPart_eq_zero_of_shareScale_le_of_lt_one hγ hr hms hfin, add_zero] at h

/-- **The unpaid share enters the balance as itself times the fixed point**: at unnormalised shares,
at a rule `R` where the share scale is at most one and `x` is fixed and positive,
`d_x(R) + (M_x x)(R) + ((1 − 𝔰(R)) + dft_x(R))·x(R) = x(R)`, the unpaid share being the deficit of
the share scale and the phantoms' share. Here `d_x` and `M_x` are the charge per node and the mean
matrix of the pricing output at `x`. -/
theorem chargePerNode_add_meanMatrix_smul_add_unpaidShare (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} {R : V} (hms : G.shareScale m R ≤ 1)
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hpos : 0 < x R) :
    G.chargePerNode γ (G.pricingOutput γ m x) R + (G.meanMatrix (G.pricingOutput γ m x) • x) R +
      ((1 - G.shareScale m R) + G.phantomShare γ m x R) * x R = x R := by
  have h := chargePerNode_add_meanMatrix_smul_add_phantomShare (γ := γ) hm hfix hpos
  calc _ = (G.chargePerNode γ (G.pricingOutput γ m x) R +
          (G.meanMatrix (G.pricingOutput γ m x) • x) R + G.phantomShare γ m x R * x R) +
        (1 - G.shareScale m R) * x R := by rw [add_mul]; ring
    _ = x R := by rw [h, ← add_mul, add_tsub_cancel_of_le hms, one_mul]

/-- **A tail stop pays its share times the vector at its rule, whatever its charge**: in the
skeleton with a tail stop at the kept sets `A` and the tail stop's charge `g`, at any vector `x`
and rule `R` with `0 < g(R)`, the tail stop's probability under the pricing output times `g(R)` is
the tail share `t_A(R)` times `x(R)`. -/
theorem pricingOutput_none_mul_tailStopCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) {g : V → ℝ≥0}
    (x : V → ℝ≥0∞) {R : V} (hg : 0 < g R) :
    G.withTailStop.pricingOutput (G.tailStopCharge γ g) (G.tailStopShares m A) x R
        (none : G.withTailStop.Production R) * g R = G.tailShare m A R * x R := by
  have hc : G.withTailStop.prodCharge (G.tailStopCharge γ g) x
      (R := R) (none : G.withTailStop.Production R) = g R := by
    simp [prodCharge, withTailStop, tailStopCharge]
  have h := pricingOutput_apply (G := G.withTailStop) (G.tailStopCharge γ g)
    (G.tailStopShares m A) x R (none : G.withTailStop.Production R)
  rw [hc] at h
  rw [h]
  exact ENNReal.div_mul_cancel (by exact_mod_cast hg.ne') ENNReal.coe_ne_top

end CountableSkeleton

end PricedGrammars

end
