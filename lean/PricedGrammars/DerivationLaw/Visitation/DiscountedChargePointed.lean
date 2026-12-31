/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Pricing.ThinnedSkeleton
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.BranchingProcess.DiscountedGenerations
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingGenerations
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.ShareScalePath
import PricedGrammars.Pricing.ThinnedChart

/-!
# Charge-pointed derivations discounted by depth

Let `Q` be a law on a skeleton, `γ` a charge and `𝔰` a share scale. Mark one node `u` of a
derivation `τ` from `R` and give the pair the mass `Q(τ)·γ(p_u)·𝔰^{−depth(u)}` in `[0, ∞]`: the
probability of the derivation, the charge of the production applied at the marked node (zero at a
node that applies none), and a discount `𝔰^{−1}` per generation below the root. This module reads
the discounted expected charge `Γ̄^{γ,𝔰}_Q` (`Skeleton.discountedExpectedCharge`) and the read-off
`m′ = G.shareScaleReadOff γ 𝔰 Q` on these marked derivations: the total is `𝔰·Γ̄^{γ,𝔰}_Q(R)`, the
share of a root production `p` is `m′_p/n_R`, the same share appears undiscounted on the thinned
grammar, and the two ends of the share-scale path are read as limits of `m′_p/n_R`.

## Main results

* `DerivationLaw.tsum_node_mul_depth_eq_tsum_nodeStat` — a production statistic summed over the
  nodes of a derivation, each node weighted by a function of its depth, is the generation
  statistic `DerivationLaw.nodeStat` summed over the generations with the same weights.
* `Skeleton.tsum_discountedPointedMass` — on a productive skeleton, at a proper strictly
  positive law with `ρ(M_Q) ≤ 1`, a positive charge and `𝔰 > ρ(M_Q)`, the marked derivations from
  `R` total `𝔰·Γ̄^{γ,𝔰}_Q(R)`.
* `Skeleton.tsum_offspring_discountedPointedMass` — same hypotheses: those whose root applies `p`,
  written through their offspring tuples, total `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)`.
* `Skeleton.tsum_discountedPointedMass_rootApplies` — same hypotheses: the marked derivations whose
  root applies `p` total `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)`, and their share of the total is `m′_p/n_R`.
* `Skeleton.thinned_chargePointed_rootApplies` — on a skeleton, at a positive charge, a
  proper strictly positive law and `𝔰 > max(1, ρ(M_Q))`: on the thinned grammar under the thinned
  law, at the charge read through forgetting the thinning and with no discount, the marked
  derivations whose root applies a production `(p, A)` over `p` carry the share `m′_p/n_R`.
* `Skeleton.tendsto_shareScaleReadOff_div_n_atTop` — on a skeleton, at a positive charge
  and a proper law, `m′_p/n_R → Q(p|R)·γ(p)/d^γ_Q(R)` as `𝔰 → ∞`.
* `Skeleton.tendsto_shareScaleReadOff_div_n_sizeBiasedLaw` — on a skeleton, at a positive
  charge and a proper strictly positive law, at a rule of a cyclic component whose spectral
  radius is `ρ(M_Q)`, `m′_p/n_R` tends to the size-biased law `Q^sb_C(p|R)` as `𝔰 ↓ ρ(M_Q)`.

## Modeling decisions

* **Masses of derivations are sums over complete derivations.** A derivation is a finite tree; its
  mass is `ENNReal.ofReal (τ.prob Q)` and every total is a sum in `[0, ∞]` over the derivations from
  `R` and their nodes (`DerivationNodes.Node`). No derivation measure is used, so a critical law
  (`ρ(M_Q) = 1`) is read the same way as a subcritical one; that every derivation finishes at
  `ρ(M_Q) ≤ 1`, on a productive skeleton at proper strictly positive rows, is
  `Skeleton.mass_rowsLaw_eq_one_of_realRadius_le_one`.
* **Depth** is `DerivationNodes.Node.depth`, the root at depth `0`; the discount is
  `ENNReal.ofReal (𝔰⁻¹ ^ depth)`. The charge at a node is read through `Node.prod`, zero at a node
  that applies no production.
* **The root applies `p`** is `∃ ch, τ = Derivation.node p ch`; on the thinned grammar a production
  over `p` is a pair `(p, A)` with `A` a set of references (`Skeleton.ChildRef`).
* **The share** of the root choice is a quotient in `[0, ∞]`; it equals the real
  `m′_p/n_R` because the total is positive and finite under the stated hypotheses.
* The thinned grammar is built over a rule type in `Type` (`Skeleton.thinned`); the results on it
  are stated for `V : Type`. The laws `Q`, the thinned law and the read-off are inputs read by the
  statements; nothing here forms or installs a law.

## Scope

* The discounted identities assume `ρ(M_Q) ≤ 1`, a strictly positive law and a productive
  skeleton (through finishing at every rule); a supercritical law is not covered.
* The charge is positive on every production; the identities are not stated at a nonnegative
  function in place of the charge that vanishes somewhere.
* The thinned-grammar identity is stated only at share scales above one, where the thinned law is
  proper; the near-end limit only at rules of a cyclic component whose spectral radius is
  `ρ(M_Q)`.

## Tags

charge-pointed derivation, share scale, discounted expected charge, thinned grammar
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter Topology

namespace PricedGrammars

namespace DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Nodes against generations.** Summing a production statistic over the nodes of a derivation,
each node weighted by a function `c` of its depth, is summing the generation statistics
`nodeStat r τ k` weighted by `c k`. -/
theorem tsum_node_mul_depth_eq_tsum_nodeStat (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) (c : ℕ → ℝ≥0∞) :
    ∑' u : DerivationNodes.Node τ, u.prod.elim 0 (fun e => r e.1 e.2) * c u.depth =
      ∑' k, c k * nodeStat r τ k := by
  induction τ generalizing c with
  | node p ch ih =>
      rw [DerivationNodes.Node.tsum_node, tsum_eq_zero_add' ENNReal.summable]
      have hc : ∀ x : Σ U : V, Fin (G.mult _ p U),
          ∑' n : DerivationNodes.Node (ch x.1 x.2),
            (DerivationNodes.Node.child x.1 x.2 n).prod.elim 0 (fun e => r e.1 e.2) *
              c (DerivationNodes.Node.child x.1 x.2 n).depth =
            ∑' k, c (k + 1) * nodeStat r (ch x.1 x.2) k := fun x =>
        ih x.1 x.2 (fun k => c (k + 1))
      rw [Finset.sum_congr rfl fun x _ => hc x]
      simp only [nodeStat_node_succ, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      congr 1
      exact mul_comm _ _

end DerivationLaw

namespace Skeleton

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The discounted charge-pointed total.** On a productive skeleton, at a proper
strictly positive law `Q` with `ρ(M_Q) ≤ 1`, a positive charge `γ` and a share scale `𝔰 > ρ(M_Q)`:
over the derivations `τ` from `R` with one node `u` marked, the mass
`Q(τ)·γ(p_u)·𝔰^{−depth(u)}` (zero at a node that applies no production) totals `𝔰·Γ̄^{γ,𝔰}_Q(R)`. -/
theorem tsum_discountedPointedMass (G : Skeleton V) (hprod : G.Productive)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius ≤ 1) (σ : ℝ)
    (hσ : (G.meanMatrix Q).realRadius < σ) (R : V) :
    ∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
          ENNReal.ofReal (σ⁻¹ ^ u.depth) =
      ENNReal.ofReal (σ * G.discountedExpectedCharge γ Q σ R) := by
  have hσ0 : 0 < σ := lt_of_le_of_lt (Matrix.realRadius_nonneg _) hσ
  have key := tsum_derivMass_mul_discounted_nodeStat (fun R p => (hγ R p).le) hQ
    (mass_rowsLaw_eq_one_of_realRadius_le_one hprod hQ hQpos hcrit R) hσ
  have hc : ∀ k : ℕ, ENNReal.ofReal (σ⁻¹ ^ k) =
      ENNReal.ofReal σ * ENNReal.ofReal ((σ ^ (k + 1))⁻¹) := by
    intro k
    rw [← ENNReal.ofReal_mul hσ0.le]
    congr 1
    rw [pow_succ, mul_inv, inv_pow]
    field_simp
  calc ∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
          ENNReal.ofReal (σ⁻¹ ^ u.depth)
      = ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
          ∑' k : ℕ, ENNReal.ofReal (σ⁻¹ ^ k) *
            DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k := by
        refine tsum_congr fun τ => ?_
        rw [weight_rowsLaw, ← DerivationLaw.tsum_node_mul_depth_eq_tsum_nodeStat,
          ← ENNReal.tsum_mul_left]
        exact tsum_congr fun u => mul_assoc _ _ _
    _ = ENNReal.ofReal σ * ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
          ∑' k : ℕ, ENNReal.ofReal ((σ ^ (k + 1))⁻¹) *
            DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun τ => ?_
        simp_rw [hc, mul_assoc, ENNReal.tsum_mul_left]
        ring
    _ = ENNReal.ofReal (σ * G.discountedExpectedCharge γ Q σ R) := by
        rw [key, ← ENNReal.ofReal_mul hσ0.le]


/-- **The discounted charge-pointed mass of one root production.** The derivations from `R` that
apply `p` at the root, written through their offspring tuples, carry discounted charge-pointed mass
`Q(p|R)·Γ̄^{γ,𝔰}_Q(p)`. Here `G` is productive, `γ` is a positive charge, `Q` is proper and strictly
positive, `ρ(M_Q) ≤ 1` and `𝔰 > ρ(M_Q)`. -/
theorem tsum_offspring_discountedPointedMass (G : Skeleton V)
    (hprod : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) (σ : ℝ) (hσ : (G.meanMatrix Q).realRadius < σ)
    (R : V) (p : G.Production R) :
    ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
        ∑' u : DerivationNodes.Node (Derivation.node p (fun U i => c ⟨U, i⟩)),
          ENNReal.ofReal ((Derivation.node p (fun U i => c ⟨U, i⟩)).prob Q) *
            u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
              ENNReal.ofReal (σ⁻¹ ^ u.depth) =
      ENNReal.ofReal (Q R p * G.prodChargeAtDiscounted γ Q σ R p) := by
  have hσ0 : 0 < σ := lt_of_le_of_lt (Matrix.realRadius_nonneg _) hσ
  set E : (Σ T : V, G.Production T) → ℝ≥0∞ := fun e => ENNReal.ofReal (γ e.1 e.2) with hE
  set T : ∀ S : V, G.Derivation S → ℝ≥0∞ := fun _ τ =>
    ∑' n : DerivationNodes.Node τ, n.prod.elim 0 E * ENNReal.ofReal (σ⁻¹ ^ n.depth) with hT
  have hTS : ∀ S, ∑' τ : G.Derivation S, ENNReal.ofReal (τ.prob Q) * T S τ =
      ENNReal.ofReal (σ * G.discountedExpectedCharge γ Q σ S) := by
    intro S
    rw [← tsum_discountedPointedMass G hprod γ hγ Q hQ hQpos hcrit σ hσ S]
    refine tsum_congr fun τ => ?_
    rw [hT, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun u => (mul_assoc _ _ _).symm
  have hm : ∀ S, ∑' τ : G.Derivation S, ENNReal.ofReal (τ.prob Q) = 1 := by
    intro S
    have h := mass_rowsLaw_eq_one_of_realRadius_le_one hprod hQ hQpos hcrit S
    rw [DerivationLaw.mass] at h
    simpa only [weight_rowsLaw] using h
  have hstep : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      ∑' u : DerivationNodes.Node (Derivation.node p (fun U i => c ⟨U, i⟩)),
          ENNReal.ofReal ((Derivation.node p (fun U i => c ⟨U, i⟩)).prob Q) *
            u.prod.elim 0 E * ENNReal.ofReal (σ⁻¹ ^ u.depth) =
        ENNReal.ofReal (Q R p) * ((∏ x, ENNReal.ofReal ((c x).prob Q)) *
          (ENNReal.ofReal (γ R p) + ENNReal.ofReal σ⁻¹ * ∑ x, T x.1 (c x))) := by
    intro c
    rw [show (∑' u : DerivationNodes.Node (Derivation.node p (fun U i => c ⟨U, i⟩)),
          ENNReal.ofReal ((Derivation.node p (fun U i => c ⟨U, i⟩)).prob Q) *
            u.prod.elim 0 E * ENNReal.ofReal (σ⁻¹ ^ u.depth)) =
        ENNReal.ofReal ((Derivation.node p (fun U i => c ⟨U, i⟩)).prob Q) *
          ∑' u : DerivationNodes.Node (Derivation.node p (fun U i => c ⟨U, i⟩)),
            u.prod.elim 0 E * ENNReal.ofReal (σ⁻¹ ^ u.depth) by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun u => mul_assoc _ _ _]
    rw [DerivationNodes.Node.tsum_node, Derivation.prob_node, ENNReal.ofReal_mul (hQ.1 R p),
      ENNReal.ofReal_prod_of_nonneg (fun x _ => Derivation.prob_nonneg hQ.1 _), mul_assoc]
    congr 2
    have hch : ∀ x : (Σ U : V, Fin (G.mult R p U)),
        ∑' n : DerivationNodes.Node (c ⟨x.1, x.2⟩),
          (DerivationNodes.Node.child (ch := fun U i => c ⟨U, i⟩) x.1 x.2 n).prod.elim 0 E *
            ENNReal.ofReal (σ⁻¹ ^
              (DerivationNodes.Node.child (ch := fun U i => c ⟨U, i⟩) x.1 x.2 n).depth) =
          ENNReal.ofReal σ⁻¹ * T x.1 (c x) := by
      intro x
      rw [hT, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      change n.prod.elim 0 E * ENNReal.ofReal (σ⁻¹ ^ (n.depth + 1)) =
        ENNReal.ofReal σ⁻¹ * (n.prod.elim 0 E * ENNReal.ofReal (σ⁻¹ ^ n.depth))
      rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hσ0.le) _)]
      ring
    rw [Finset.sum_congr rfl fun x _ => hch x, ← Finset.mul_sum]
    congr 1
    simp [hE, DerivationNodes.Node.depth]
  rw [tsum_congr hstep, ENNReal.tsum_mul_left]
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right,
    ENNReal.tsum_pi_prod (fun (x : Σ U : V, Fin (G.mult R p U)) (τ : G.Derivation x.1) =>
      ENNReal.ofReal (τ.prob Q))]
  simp_rw [mul_left_comm _ (ENNReal.ofReal σ⁻¹)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod_mul_sum
    (β := fun x : (Σ U : V, Fin (G.mult R p U)) => G.Derivation x.1)
    (fun x τ => ENNReal.ofReal (τ.prob Q)) (fun x τ => T x.1 τ) (fun x => hm x.1)]
  simp only [hm, Finset.prod_const_one, one_mul, hTS]
  have hΓ : ∀ S, 0 ≤ G.discountedExpectedCharge γ Q σ S := fun S =>
    (discountedExpectedCharge_pos hγ hQ hσ S).le
  have hsum : 0 ≤ ∑ x : (Σ U : V, Fin (G.mult R p U)),
      σ * G.discountedExpectedCharge γ Q σ x.1 :=
    Finset.sum_nonneg fun x _ => mul_nonneg hσ0.le (hΓ _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg hσ0.le (hΓ _)),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hσ0.le),
    ← ENNReal.ofReal_add (hγ R p).le (mul_nonneg (inv_nonneg.2 hσ0.le) hsum),
    ← ENNReal.ofReal_mul (hQ.1 R p), prodChargeAtDiscounted_apply]
  congr 2
  congr 1
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

open scoped Classical in
/-- **The root choice at a share scale.** The discounted charge-pointed derivations from `R` whose
root applies `p` have mass `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)`, and their share of the total is `m′_p/n_R`, the
read-off `G.shareScaleReadOff γ 𝔰 Q R p` divided by the number of productions of `R`. Here `G` is
productive, `γ` is a positive charge, `Q` is proper and strictly positive, `ρ(M_Q) ≤ 1` and
`𝔰 > ρ(M_Q)`. -/
theorem tsum_discountedPointedMass_rootApplies (G : Skeleton V)
    (hprod : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) (σ : ℝ) (hσ : (G.meanMatrix Q).realRadius < σ)
    (R : V) (p : G.Production R) :
    ∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ ch, τ = Derivation.node p ch then
          ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
            ENNReal.ofReal (σ⁻¹ ^ u.depth) else 0) =
      ENNReal.ofReal (Q R p * G.prodChargeAtDiscounted γ Q σ R p) ∧
    (∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ ch, τ = Derivation.node p ch then
          ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
            ENNReal.ofReal (σ⁻¹ ^ u.depth) else 0)) /
      (∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
          ENNReal.ofReal (σ⁻¹ ^ u.depth)) =
      ENNReal.ofReal (G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ)) := by
  have hσ0 : 0 < σ := lt_of_le_of_lt (Matrix.realRadius_nonneg _) hσ
  have h1 : ∑' τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ ch, τ = Derivation.node p ch then
          ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
            ENNReal.ofReal (σ⁻¹ ^ u.depth) else 0) =
      ENNReal.ofReal (Q R p * G.prodChargeAtDiscounted γ Q σ R p) := by
    have hF : ∀ τ : G.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ ch, τ = Derivation.node p ch then
          ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
            ENNReal.ofReal (σ⁻¹ ^ u.depth) else 0) =
        if ∃ ch, τ = Derivation.node p ch then ∑' u : DerivationNodes.Node τ,
          ENNReal.ofReal (τ.prob Q) * u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
            ENNReal.ofReal (σ⁻¹ ^ u.depth) else 0 := by
      intro τ
      split_ifs <;> simp
    rw [tsum_congr hF, DerivationLaw.tsum_derivation_offspring _
      (fun q c => (fun τ : G.Derivation R => if ∃ ch, τ = Derivation.node p ch then
        ∑' u : DerivationNodes.Node τ, ENNReal.ofReal (τ.prob Q) *
          u.prod.elim 0 (fun e => ENNReal.ofReal (γ e.1 e.2)) *
            ENNReal.ofReal (σ⁻¹ ^ u.depth) else 0)
        (Derivation.node q (fun U i => c ⟨U, i⟩))) (fun q ch => rfl),
      Finset.sum_eq_single p]
    · rw [← tsum_offspring_discountedPointedMass G hprod γ hγ Q hQ hQpos hcrit σ hσ R p]
      exact tsum_congr fun c => if_pos ⟨_, rfl⟩
    · intro q _ hq
      refine ENNReal.tsum_eq_zero.2 fun c => if_neg ?_
      rintro ⟨ch, h⟩
      exact hq (Derivation.node.inj h).1
    · intro h
      exact absurd (Finset.mem_univ p) h
  refine ⟨h1, ?_⟩
  rw [h1, tsum_discountedPointedMass G hprod γ hγ Q hQ hQpos hcrit σ hσ R,
    ← ENNReal.ofReal_div_of_pos (mul_pos hσ0 (discountedExpectedCharge_pos hγ hQ hσ R)),
    shareScaleReadOff_apply]
  have hn := (Nat.cast_pos.2 (G.n_pos R) : (0:ℝ) < (G.n R : ℝ)).ne'
  congr 1
  field_simp

/-- **The root choice at the far end of the share scale.** On a skeleton, at a positive charge and a
proper law, `m′_p/n_R → Q(p|R)·γ(p)/d^γ_Q(R)` as `𝔰 → ∞`: the share of the root production tends to
its part of the charge paid at the root. Here `m′ = G.shareScaleReadOff γ 𝔰 Q` is the read-off of
the chart at share scale `𝔰`. -/
theorem tendsto_shareScaleReadOff_div_n_atTop (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (R : V)
    (p : G.Production R) :
    Tendsto (fun σ : ℝ => G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ)) atTop
      (𝓝 (Q R p * γ R p / G.chargePerNode γ Q R)) := by
  have hn := (Nat.cast_pos.2 (G.n_pos R) : (0:ℝ) < (G.n R : ℝ)).ne'
  have h := (tendsto_shareScaleReadOff_atTop G γ hγ Q hQ R p).div_const (G.n R : ℝ)
  rwa [show (G.n R : ℝ) * Q R p * γ R p / G.chargePerNode γ Q R / (G.n R : ℝ) =
      Q R p * γ R p / G.chargePerNode γ Q R by field_simp] at h

/-- **The root choice at the near end of the share scale.** On a skeleton, at a positive charge and
a proper strictly positive law, at a rule `R` of a cyclic component `C` whose spectral radius is
`ρ(M_Q)`: `m′_p/n_R` tends to the size-biased production law `Q^sb_C(p|R)` as `𝔰 ↓ ρ(M_Q)`. Here
`m′ = G.shareScaleReadOff γ 𝔰 Q` is the read-off of the chart at share scale `𝔰`. -/
theorem tendsto_shareScaleReadOff_div_n_sizeBiasedLaw (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (C : Finset V) (hC : C ∈ Condensation.cycComponents G)
    (hρ : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius)
    (R : V) (hR : R ∈ C) (p : G.Production R) :
    Tendsto (fun σ : ℝ => G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ))
      (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 (G.sizeBiasedLaw Q C R p)) := by
  have hn := (Nat.cast_pos.2 (G.n_pos R) : (0:ℝ) < (G.n R : ℝ)).ne'
  have h := (tendsto_shareScaleReadOff_sizeBiasedShares G γ hγ Q hQ hQpos C hC hρ R hR
    p).div_const (G.n R : ℝ)
  rwa [show G.sizeBiasedShares Q C R p / (G.n R : ℝ) = G.sizeBiasedLaw Q C R p by
    rw [sizeBiasedShares]
    field_simp] at h

end General

section Thinned

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **Every law through the thinned grammar.** On a skeleton, at a positive charge `γ`, a proper
strictly positive law `Q` and a share scale `𝔰 > max(1, ρ(M_Q))`: among the charge-pointed
derivations of the thinned grammar under the thinned law `Q^thin_𝔰` (no discount), at the charge
read through forgetting the thinning, those whose root applies a production `(p, A)` over `p` carry
the share `m′_p/n_R` of the total. Here `m′ = G.shareScaleReadOff γ 𝔰 Q` is the read-off of the
chart at share scale `𝔰`. -/
theorem thinned_chargePointed_rootApplies (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (σ : ℝ) (hσ1 : 1 < σ) (hσ : (G.meanMatrix Q).realRadius < σ)
    (R : V) (p : G.Production R) :
    (∑' τ : G.thinned.Derivation R, ∑' u : DerivationNodes.Node τ,
        (if ∃ (A : Finset (G.ChildRef p)) (ch : _),
            τ = Derivation.node (⟨p, A⟩ : G.thinned.Production R) ch then
          ENNReal.ofReal (τ.prob (G.thinnedLaw Q σ)) *
            u.prod.elim 0 (fun e => ENNReal.ofReal (G.thinnedProdFun γ e.1 e.2)) *
              ENNReal.ofReal ((1 : ℝ)⁻¹ ^ u.depth)
        else 0)) /
      (∑' τ : G.thinned.Derivation R, ∑' u : DerivationNodes.Node τ,
        ENNReal.ofReal (τ.prob (G.thinnedLaw Q σ)) *
          u.prod.elim 0 (fun e => ENNReal.ofReal (G.thinnedProdFun γ e.1 e.2)) *
            ENNReal.ofReal ((1 : ℝ)⁻¹ ^ u.depth)) =
      ENNReal.ofReal (G.shareScaleReadOff γ σ Q R p / (G.n R : ℝ)) := by
  obtain ⟨hP, hPpos, hprod, -, -, hρ, -, hread⟩ :=
    (thinned_chart G γ Q hQ hQpos).1 σ hσ1 hσ
  have hγ' : G.thinned.IsPositiveCharge (G.thinnedProdFun γ) := fun R q => hγ R q.1
  have hF : ∀ τ : G.thinned.Derivation R, ∑' u : DerivationNodes.Node τ,
      (if ∃ (A : Finset (G.ChildRef p)) (ch : _),
          τ = Derivation.node (⟨p, A⟩ : G.thinned.Production R) ch then
        ENNReal.ofReal (τ.prob (G.thinnedLaw Q σ)) *
          u.prod.elim 0 (fun e => ENNReal.ofReal (G.thinnedProdFun γ e.1 e.2)) *
            ENNReal.ofReal ((1 : ℝ)⁻¹ ^ u.depth)
      else 0) =
      if ∃ (A : Finset (G.ChildRef p)) (ch : _),
          τ = Derivation.node (⟨p, A⟩ : G.thinned.Production R) ch then
        ∑' u : DerivationNodes.Node τ, ENNReal.ofReal (τ.prob (G.thinnedLaw Q σ)) *
          u.prod.elim 0 (fun e => ENNReal.ofReal (G.thinnedProdFun γ e.1 e.2)) *
            ENNReal.ofReal ((1 : ℝ)⁻¹ ^ u.depth)
      else 0 := by
    intro τ
    split_ifs <;> simp
  have hL1 := tsum_offspring_discountedPointedMass G.thinned hprod (G.thinnedProdFun γ) hγ'
    (G.thinnedLaw Q σ) hP hPpos hρ.le 1 hρ R
  rw [tsum_congr hF, DerivationLaw.tsum_derivation_offspring _
    (fun q c => (fun τ : G.thinned.Derivation R =>
      if ∃ (A : Finset (G.ChildRef p)) (ch : _),
          τ = Derivation.node (⟨p, A⟩ : G.thinned.Production R) ch then
        ∑' u : DerivationNodes.Node τ, ENNReal.ofReal (τ.prob (G.thinnedLaw Q σ)) *
          u.prod.elim 0 (fun e => ENNReal.ofReal (G.thinnedProdFun γ e.1 e.2)) *
            ENNReal.ofReal ((1 : ℝ)⁻¹ ^ u.depth)
      else 0) (Derivation.node q (fun U i => c ⟨U, i⟩))) (fun q ch => rfl)]
  have hq : ∀ q : G.thinned.Production R,
      ∑' c : (∀ x : (Σ U : V, Fin (G.thinned.mult R q U)), G.thinned.Derivation x.1),
        (if ∃ (A : Finset (G.ChildRef p)) (ch : _),
            Derivation.node q (fun U i => c ⟨U, i⟩) =
              Derivation.node (⟨p, A⟩ : G.thinned.Production R) ch then
          ∑' u : DerivationNodes.Node (Derivation.node q (fun U i => c ⟨U, i⟩)),
            ENNReal.ofReal ((Derivation.node q (fun U i => c ⟨U, i⟩)).prob (G.thinnedLaw Q σ)) *
              u.prod.elim 0 (fun e => ENNReal.ofReal (G.thinnedProdFun γ e.1 e.2)) *
                ENNReal.ofReal ((1 : ℝ)⁻¹ ^ u.depth)
        else 0) =
      if q.1 = p then ENNReal.ofReal (G.thinnedLaw Q σ R q *
        G.thinned.prodChargeAtDiscounted (G.thinnedProdFun γ) (G.thinnedLaw Q σ) 1 R q)
      else 0 := by
    intro q
    split_ifs with hqp
    · rw [← hL1 q]
      refine tsum_congr fun c => if_pos ?_
      obtain ⟨q1, A⟩ := q
      dsimp only at hqp
      subst hqp
      exact ⟨A, _, rfl⟩
    · refine ENNReal.tsum_eq_zero.2 fun c => if_neg ?_
      rintro ⟨A, ch, h⟩
      exact hqp (congrArg Sigma.fst (Derivation.node.inj h).1)
  rw [Finset.sum_congr rfl fun q _ => hq q, Fintype.sum_sigma, Finset.sum_eq_single p
    (fun q _ hqp => Finset.sum_eq_zero fun A _ => if_neg hqp)
    (fun h => absurd (Finset.mem_univ p) h)]
  simp only [if_true]
  rw [tsum_discountedPointedMass G.thinned hprod (G.thinnedProdFun γ) hγ' (G.thinnedLaw Q σ)
    hP hPpos hρ.le 1 hρ R]
  have hΓ : ∀ S, 0 < G.thinned.discountedExpectedCharge (G.thinnedProdFun γ)
      (G.thinnedLaw Q σ) 1 S := fun S => discountedExpectedCharge_pos hγ' hP hρ S
  have hΓp : ∀ q : G.thinned.Production R, 0 ≤ G.thinnedLaw Q σ R q *
      G.thinned.prodChargeAtDiscounted (G.thinnedProdFun γ) (G.thinnedLaw Q σ) 1 R q := by
    intro q
    refine mul_nonneg (hP.1 R q) ?_
    rw [prodChargeAtDiscounted_apply]
    exact add_nonneg (hγ' R q).le
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ S).le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => hΓp _),
    ← ENNReal.ofReal_div_of_pos (by rw [one_mul]; exact hΓ R), hread R p]
  congr 1
  have hn := (Nat.cast_pos.2 (G.n_pos R) : (0:ℝ) < (G.n R : ℝ)).ne'
  have hn' := (Nat.cast_pos.2 (G.thinned.n_pos R) : (0:ℝ) < (G.thinned.n R : ℝ)).ne'
  simp only [← shareScaleReadOff_one, shareScaleReadOff_apply]
  simp_rw [mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

end Thinned

end Skeleton

end PricedGrammars
