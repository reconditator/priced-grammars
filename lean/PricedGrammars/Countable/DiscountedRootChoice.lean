/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.FiniteRuleShareScale
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SpineRootChoice

/-!
# The read-off at a share scale is a discounted root choice

On the uncapped depth-unrolled skeleton `G^{[∞]}` at the dial `𝔰`, a derivation from `(R, 0)` is a
derivation of `G` from `R` with the depth of every node written on it, and the copy charges the
node `u` by `γ(p_u)𝔰^{-(depth(u)+1)}`. So the mass of a derivation times its accumulated copy
charge is the mass of the derivation with one node marked, summed over the marked node. This
module shows, for a law `Q`:
* the copy's finishing probabilities at `(R, k)` are `Q`'s at `R`, so `Q` finishes from `R` exactly
  when the copy finishes from `(R, 0)`;
* where `Q` finishes from `R`, the marked-node mass over the finite derivations totals
  `Γ̄^{γ,𝔰}_Q(R)`, the part whose root applies `p` is `Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰`, and their ratio is
  the read-off at share scale `𝔰` (`CountableSkeleton.shareScaleReadOff`);
* for every row function, as sums over generations, `Σ_p Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰 = Γ̄^{γ,𝔰}_Q(R)`;
* at a positive charge, for a target law `P` of finite expected charge, the family of `Q` at
  `y = Γ̄^γ_P` has the excess `(ms_R − 1)Γ̄^γ_P(R) = ((M_Q − M_P)Γ̄^γ_P)(R) + d^γ_Q(R) − d^γ_P(R)`,
  at every rule `R` where `d^γ_Q(R)` and `(M_Q Γ̄^γ_P)(R)` are finite.

## Main results

* `CountableSkeleton.extinctionVector_depthUnrolledRows` — any row function: the copy's tree
  total at `(R, k)` is the tree total at `R`.
* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_depthUnrolled`,
  `CountableSkeleton.tsum_derivMass_node_mul_accumulatedCharge_depthUnrolled`,
  `CountableSkeleton.tsum_derivMass_node_mul_accumulatedCharge_div_depthUnrolled` — a law
  finishing from `R`, `𝔰 ≠ 0`, any charge: the marked-node mass of the derivations from `(R, 0)`,
  in total, by the production at the root, and normalised (the read-off at share scale `𝔰`).
* `CountableSkeleton.tsum_rows_mul_prodChargeAtDiscounted_div` — any row function,
  `𝔰 ∈ (0, ∞)`: the root split of `Γ̄^{γ,𝔰}_Q` as sums over generations.
* `CountableSkeleton.toReal_shareScale_lawFamily_expectedCharge_sub_one_mul` — positive
  charge, a target law `P` of finite expected charge, a rule where `d^γ_Q` and `(M_Q Γ̄^γ_P)` are
  finite: the excess per rule of the family of `Q` at `Γ̄^γ_P`.

## Modeling decisions

* **Marked derivations through the copy.** The derivations of `G` from `R` with one node marked
  are read on `G^{[∞]}`: its derivations from `(R, 0)` carry the depth of each node in the second
  coordinate of its rule, the mass of a derivation is its `Q`-mass (the rows are read at every
  depth), and the accumulated copy charge is `Σ_u γ(p_u)𝔰^{-(depth(u)+1)}`. No separate object for
  marked derivations is built.
* **Finishing from one rule.** The statements on finite derivations need only that `Q` finishes
  from the root `R`.
* **The excess in `ℝ`** at a rule where the four `[0, ∞]` quantities it reads are finite; the family
  of `Q` at `Γ̄^γ_P` is `CountableSkeleton.lawFamily` at that vector, at a positive charge, a
  strictly positive `Q` and `Γ̄^γ_P` finite at every rule a solved pair with output `Q`
  (`CountableSkeleton.lawFamily_prices`).

## Scope

* For a law that does not finish the marked-node mass is stated only as sums over generations (the
  copy's expected charge, `CountableSkeleton.expectedCharge_depthUnrolled`, and the root split
  above); its reading as an expectation over possibly infinite derivations is not stated here
  (`CountableSkeleton.lintegral_indicator_root_mul_tsum_sum_generation_depthUnrolledCharge`).

## Tags

countable skeleton, dial, read-off at a share scale, root choice, marked node, depth unrolling,
excess, target law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The copy finishes where the law does -/

/-- The copy's tree system at `(R, k)` is the tree system of the law at `R` read at depth
`k + 1`. -/
theorem generatingMap_depthUnrolledRows_apply (Q : ∀ R, G.Production R → ℝ≥0∞)
    (f : V × ℕ → ℝ≥0∞) (R : V) (k : ℕ) :
    G.depthUnrolled.generatingMap (G.depthUnrolledRows Q) f (R, k) =
      G.generatingMap Q (fun S => f (S, k + 1)) R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  change Q R p * ((G.mult R p).embDomain (depthEmbedding (k + 1))).prod
      (fun x j => f x ^ j) = _
  rw [Finsupp.prod_embDomain]
  rfl

/-- **The copy finishes where the law does**: for any row function, the tree total of
`G^{[∞]}` at `(R, k)` is the tree total at `R`. -/
theorem extinctionVector_depthUnrolledRows (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (k : ℕ) :
    G.depthUnrolled.extinctionVector (G.depthUnrolledRows Q) (R, k) = G.extinctionVector Q R := by
  apply le_antisymm
  · have h : G.depthUnrolled.extinctionVector (G.depthUnrolledRows Q) ≤
        fun x => G.extinctionVector Q x.1 := by
      refine OrderHom.lfp_le _ fun x => ?_
      rw [generatingMap_depthUnrolledRows_apply]
      exact (congrFun (OrderHom.map_lfp (G.generatingMap Q)) x.1).le
    exact h (R, k)
  · have h : G.extinctionVector Q ≤
        fun S => ⨅ j, G.depthUnrolled.extinctionVector (G.depthUnrolledRows Q) (S, j) := by
      refine OrderHom.lfp_le _ fun S => le_iInf fun j => ?_
      calc G.generatingMap Q
            (fun S => ⨅ j, G.depthUnrolled.extinctionVector (G.depthUnrolledRows Q) (S, j)) S
          ≤ G.generatingMap Q
            (fun T => G.depthUnrolled.extinctionVector (G.depthUnrolledRows Q) (T, j + 1)) S :=
            (G.generatingMap Q).monotone (fun T => iInf_le _ (j + 1)) S
        _ = G.depthUnrolled.generatingMap (G.depthUnrolledRows Q)
            (G.depthUnrolled.extinctionVector (G.depthUnrolledRows Q)) (S, j) :=
            (generatingMap_depthUnrolledRows_apply Q _ S j).symm
        _ = _ := congrFun (OrderHom.map_lfp _) (S, j)
    exact (h R).trans (iInf_le _ k)

/-! ### The marked-node mass of a law that finishes -/

/-- At a dial `𝔰 ≠ 0` the copy's expected charge, as a function on the copy, is level-scaled. -/
theorem expectedCharge_depthUnrolled_eq (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0}
    (hs : s ≠ 0) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.depthUnrolled.expectedCharge (G.depthUnrolledCharge γ s) (G.depthUnrolledRows Q) =
      fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * G.discountedExpectedCharge γ Q s x.1 :=
  funext fun x => expectedCharge_depthUnrolled γ hs Q x.1 x.2

/-- **The marked-node mass totals the discounted expected charge**: for a law finishing from `R`,
`𝔰 ≠ 0` and any charge, the mass of each derivation from `(R, 0)` of `G^{[∞]}` times its
accumulated copy charge `Σ_u γ(p_u)𝔰^{-(depth(u)+1)}`, summed over the derivations, is
`Γ̄^{γ,𝔰}_Q(R)`. -/
theorem tsum_derivMass_mul_accumulatedCharge_depthUnrolled (γ : ∀ R, G.Production R → ℝ≥0)
    {s : ℝ≥0} (hs : s ≠ 0) (Q : G.ProperLaw) {R : V} (hR : G.extinctionVector Q.rows R = 1) :
    ∑' τ : G.depthUnrolled.Derivation (R, 0), G.depthUnrolled.derivMass
        (G.depthUnrolledRows Q.rows) τ * τ.accumulatedCharge (G.depthUnrolledCharge γ s) =
      G.discountedExpectedCharge γ Q.rows s R := by
  have h := tsum_derivMass_mul_accumulatedCharge_eq (G := G.depthUnrolled)
    (G.depthUnrolledCharge γ s) Q.depthUnrolled (R := (R, 0))
    (by rw [ProperLaw.depthUnrolled_rows, extinctionVector_depthUnrolledRows]; exact hR)
  rw [ProperLaw.depthUnrolled_rows, expectedCharge_depthUnrolled γ hs, pow_zero,
    one_mul] at h
  exact h

/-- **The marked-node mass of the derivations whose root applies `p`**: for a law finishing from
`R`, `𝔰 ≠ 0` and any charge, the part of the marked-node mass of the derivations from `(R, 0)` of
`G^{[∞]}` whose root applies `p` is `Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰`. -/
theorem tsum_derivMass_node_mul_accumulatedCharge_depthUnrolled (γ : ∀ R, G.Production R → ℝ≥0)
    {s : ℝ≥0} (hs : s ≠ 0) (Q : G.ProperLaw) {R : V} (hR : G.extinctionVector Q.rows R = 1)
    (p : G.Production R) :
    ∑' ch : (∀ S, Fin (G.depthUnrolled.mult (R, 0) p S) → G.depthUnrolled.Derivation S),
        G.depthUnrolled.derivMass (G.depthUnrolledRows Q.rows)
            (Derivation.node (G := G.depthUnrolled) (R := (R, 0)) p ch) *
          (Derivation.node (G := G.depthUnrolled) (R := (R, 0)) p ch).accumulatedCharge
            (G.depthUnrolledCharge γ s) =
      Q.rows R p * G.prodChargeAtDiscounted γ Q.rows s R p / s := by
  have h := tsum_derivMass_node_mul_accumulatedCharge_eq (G := G.depthUnrolled)
    (G.depthUnrolledCharge γ s) Q.depthUnrolled (R := (R, 0))
    (by rw [ProperLaw.depthUnrolled_rows, extinctionVector_depthUnrolledRows]; exact hR) p
  rw [ProperLaw.depthUnrolled_rows] at h
  rw [h]
  unfold prodChargeAtExpected
  rw [expectedCharge_depthUnrolled_eq γ hs]
  have hp := prodCharge_depthUnrolled_levelScaled γ hs
    (G.discountedExpectedCharge γ Q.rows s) R 0 p
  rw [zero_add, pow_one] at hp
  rw [hp, prodChargeAtDiscounted, div_eq_mul_inv]
  change Q.rows R p * _ = _
  ring

/-- **Under the normalised marked-node mass the root applies `p` with the read-off share**: for a
law finishing from `R`, `𝔰 ≠ 0` and any charge, the ratio of the marked-node mass of the
derivations from `(R, 0)` of `G^{[∞]}` whose root applies `p` to the total is the read-off at share
scale `𝔰` at `p`. -/
theorem tsum_derivMass_node_mul_accumulatedCharge_div_depthUnrolled
    (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0) (Q : G.ProperLaw) {R : V}
    (hR : G.extinctionVector Q.rows R = 1) (p : G.Production R) :
    (∑' ch : (∀ S, Fin (G.depthUnrolled.mult (R, 0) p S) → G.depthUnrolled.Derivation S),
        G.depthUnrolled.derivMass (G.depthUnrolledRows Q.rows)
            (Derivation.node (G := G.depthUnrolled) (R := (R, 0)) p ch) *
          (Derivation.node (G := G.depthUnrolled) (R := (R, 0)) p ch).accumulatedCharge
            (G.depthUnrolledCharge γ s)) /
      (∑' τ : G.depthUnrolled.Derivation (R, 0), G.depthUnrolled.derivMass
        (G.depthUnrolledRows Q.rows) τ * τ.accumulatedCharge (G.depthUnrolledCharge γ s)) =
      G.shareScaleReadOff γ s Q R p := by
  rw [tsum_derivMass_node_mul_accumulatedCharge_depthUnrolled γ hs Q hR p,
    tsum_derivMass_mul_accumulatedCharge_depthUnrolled γ hs Q hR, shareScaleReadOff,
    lawFamily_apply, prodChargeAtDiscounted, ← ProperLaw.rows_apply]
  simp only [div_eq_mul_inv]
  ring

/-! ### The root split as sums over generations, at every law -/

/-- **The root split of the discounted expected charge, at every row function**: at
`𝔰 ∈ (0, ∞)`, `Σ_p Q(p|R)Γ̄^{γ,𝔰}_Q(p)/𝔰 = Γ̄^{γ,𝔰}_Q(R)`, both sides sums over generations in
`[0, ∞]`. -/
theorem tsum_rows_mul_prodChargeAtDiscounted_div (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) (R : V) :
    ∑' p, Q R p * G.prodChargeAtDiscounted γ Q s R p / s =
      G.discountedExpectedCharge γ Q s R := by
  have h := congrFun (isLeast_discountedExpectedCharge γ Q hs0 hs).1 R
  rw [chargePerNode_add_meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [div_eq_mul_inv, prodChargeAtDiscounted]
  rw [ENNReal.tsum_mul_right, h, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hs0 hs, one_mul]

/-! ### The move to a target -/

/-- **The excess per rule against a target law**: at a positive charge, for a law `Q` and a target
law `P` of finite expected charge, the family of `Q` at `y = Γ̄^γ_P` has, at a rule `R` where
`d^γ_Q(R)` and `(M_Q y)(R)` are finite, `(ms_R − 1)·y(R) = (M_Q y)(R) − (M_P y)(R) + d^γ_Q(R) −
d^γ_P(R)` in `ℝ`. -/
theorem toReal_shareScale_lawFamily_expectedCharge_sub_one_mul
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) (Q P : G.ProperLaw)
    (hP : G.HasFiniteExpectedCharge γ P.rows) {R : V}
    (hd : G.chargePerNode γ Q.rows R ≠ ⊤)
    (hM : (G.meanMatrix Q.rows • G.expectedCharge γ P.rows) R ≠ ⊤) :
    ((G.shareScale (G.lawFamily γ Q (G.expectedCharge γ P.rows)) R).toReal - 1) *
        (G.expectedCharge γ P.rows R).toReal =
      ((G.meanMatrix Q.rows • G.expectedCharge γ P.rows) R).toReal -
          ((G.meanMatrix P.rows • G.expectedCharge γ P.rows) R).toReal +
        ((G.chargePerNode γ Q.rows R).toReal - (G.chargePerNode γ P.rows R).toReal) := by
  set y := G.expectedCharge γ P.rows
  have hy0 : y R ≠ 0 := (expectedCharge_pos hγ P R).ne'
  have hyt : y R ≠ ⊤ := hP R
  have hyP : y R = G.chargePerNode γ P.rows R + (G.meanMatrix P.rows • y) R :=
    congrFun (expectedCharge_eq γ P.rows) R
  have hdP : G.chargePerNode γ P.rows R ≠ ⊤ :=
    ne_top_of_le_ne_top hyt (hyP ▸ le_self_add)
  have hMP : (G.meanMatrix P.rows • y) R ≠ ⊤ :=
    ne_top_of_le_ne_top hyt (hyP ▸ le_add_self)
  have hms : G.shareScale (G.lawFamily γ Q y) R * y R =
      G.chargePerNode γ Q.rows R + (G.meanMatrix Q.rows • y) R := by
    rw [shareScale_lawFamily, Pi.add_apply, ENNReal.div_mul_cancel hy0 hyt]
  have h1 : (G.shareScale (G.lawFamily γ Q y) R).toReal * (y R).toReal =
      (G.chargePerNode γ Q.rows R).toReal + ((G.meanMatrix Q.rows • y) R).toReal := by
    rw [← ENNReal.toReal_mul, hms, ENNReal.toReal_add hd hM]
  have h2 : (y R).toReal =
      (G.chargePerNode γ P.rows R).toReal + ((G.meanMatrix P.rows • y) R).toReal := by
    conv_lhs => rw [hyP]
    rw [ENNReal.toReal_add hdP hMP]
  rw [sub_mul, h1, one_mul]
  conv_lhs => rw [h2]
  ring

end CountableSkeleton

end PricedGrammars
