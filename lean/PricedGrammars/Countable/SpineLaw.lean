/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint

/-!
# The spine at a fixed point of a countable skeleton

At a share profile `sp`, a charge `γ` positive on every production and a fixed point `x` of the
charged operator finite and positive at every rule, the pricing output `P = P_x` is a law with mean
matrix `M = M_x` and charge per node `d = d_x`, and `x = d + M x`. The *spine at `x`* walks on the
rules: from `R` it picks `p` with probability `sp_p`, stops with probability `γ(p)/γ_x(p)`, and
otherwise moves to each of the `c_p(S)` references of `S` with probability `x(S)/γ_x(p)`. It is the
Doob transform `𝔎_x(R, S) = M(R, S)·x(S)/x(R)` of the mean matrix, killed at rate `d(R)/x(R)`
(`CountableSkeleton.spineKernel`, `CountableSkeleton.spineKilling`). This module proves the
spine's identities on every countable skeleton, with no finiteness of the rules or productions: its
Green function, its stopping law and the escape probability as that law's defect, the
charge-pointed mass of the finite derivations, the geometric tail under a positive least
killing, the size tail of a law of finite expected size, the many-to-one formula, and the
form with finitely many rules.

## Main definitions

* `CountableSkeleton.Derivation.nodeSum` — `Σ_{u ∈ τ} r(τ_u)`: a statistic of the sub-derivation
  rooted at each node, summed over the nodes.

## Main results

* `CountableSkeleton.spineKernel_eq_tsum_shares`, `CountableSkeleton.spineKilling_eq_tsum_shares`
  — the per-production rule, at any shares and charge and `x` finite and nonzero at `R`: the
  kernel and the killing are the share averages of the move probabilities `c_p(S)x(S)/γ_x(p)` and
  the probability `γ(p)/γ_x(p)` that it stops.
* `CountableSkeleton.div_prodCharge_add_sum_div_prodCharge_eq_one` — at `γ(p) > 0` and `x` finite
  at every rule, the stop and move probabilities after `p` add up to one.
* `CountableSkeleton.green_spineKernel` — the Green-function identity
  `Σ_k 𝔎_x^k(s, R) = Gr_{P_x}(s, R)·x(R)/x(s)`, `Gr_{P_x}(s, ·)` the tree-law visitation of the
  output, for `x` finite and positive at every rule (no fixed point needed).
* `CountableSkeleton.green_spineKernel_mul_spineKilling` — the stopping law on rules: the spine
  from `s` stops at `R` with mass `Gr_{P_x}(s, R)·d_x(R)/x(s)`, for `x` finite and positive at every
  rule.
* `CountableSkeleton.tsum_green_spineKernel_mul_spineKilling_add_escapeProbability` — at a closed
  share profile and a solved charge `x` (any charge): the stopping mass from `s` plus the escape
  probability is one, so the stopping law is defective with defect `esc(s)`; the stopping mass
  itself is `y(s)/x(s)`
  (`CountableSkeleton.IsSolvedCharge.tsum_green_spineKernel_mul_spineKilling`).
* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_le`,
  `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_eq` — under the same
  hypotheses, the charge-pointed mass of the finite derivations from `s` plus the harmonic part
  `𝔥(s)` is at most `x(s)`, with equality where the output finishes from `s`.
* `CountableSkeleton.tsum_derivMass_mul_nodeSum_le`,
  `CountableSkeleton.tsum_derivMass_mul_nodeSum_eq` — the many-to-one formula on derivations: for
  every statistic `r`, `Σ_τ Q(τ)·Σ_{u ∈ τ} r(τ_u)` is at most `Σ_R Gr_Q(s, R)·Σ_σ Q(σ)·r(σ)` for
  every row function whose tree total is at most one, with equality for a law finishing from `s`.
* `CountableSkeleton.tsum_derivMass_mul_nodeSum_eq_spine` — at a solved charge whose output
  finishes from `s`, the same sum is `x(s)·Σ_R Σ_k 𝔎_x^k(s, R)·(Σ_σ P(σ)·r(σ))/x(R)`; at
  `r(σ) = γ(p_σ)·F(σ)` this is `𝔼[Σ_u γ(p_u)·F(τ_u)] = x(s)·𝔼_spine[F; stopped]`.
* `CountableSkeleton.tendsto_mul_tsum_derivMass_nodeCount_tail` — for every law and every rule
  from which the expected size is finite, `n·ℙ(|τ| > n) → 0`.
* `CountableSkeleton.spine_of_finite_of_hasPositiveRuleFloor`,
  `CountableSkeleton.spine_of_finite_of_hasPerRuleChargeFloor` — on a productive skeleton with
  finitely many rules, at a share profile and a positive charge with the positive rule floor (RF) at
  the profile (or a per-rule charge floor): the least fixed point is a solved charge, its least
  killing is positive, the spine has the geometric tail `(1 − 𝔨_x)^n` (at every solved charge of a
  closed share profile this tail is `CountableSkeleton.IsSolvedCharge.tsum_spineKernel_pow_le`), the
  profile is exact and the stopping law is proper.

## Modeling decisions

* **The spine is its kernel.** This module builds no path space (the spine's path law is
  `CountableSkeleton.spinePathLaw`). "The mass not stopped after `n` steps" is
  the row sum of `𝔎_x^n`; "the stopping mass" is `Σ_R Σ_k 𝔎_x^k(s, R)·d(R)/x(R)`, the Green
  kernel of `𝔎_x` integrated against the killing; "the escape probability" is
  `CountableSkeleton.escapeProbability`, `𝔥(s)/x(s)`.
* **Charge-pointed mass.** The charge-pointed derivations from `s` are read through their total
  mass `Σ_τ P(τ)·Σ_{u ∈ τ} γ(p_u)` over the finite derivations, with `P(τ)` the mass
  `CountableSkeleton.derivMass` of the output. No infinite derivation is built, so where the
  output does not finish from `s` this series misses the charge carried by unfinished trees.
* **Standing hypotheses.** The fixed point is any solved charge (`IsSolvedCharge`), at a closed
  share profile (shares summing to one at every rule; zero shares allowed); a charge positive on
  every production is assumed only where a statement says so. At unnormalised shares of another
  share scale the kernel plus the killing sums to the share scale, not to one, and the statements
  that ask a closed share profile do not apply.
* **Finite expected size.** The size of a derivation is its number of nodes; the tail
  `ℙ(|τ| > n)` is the mass of the finite derivations with more than `n` nodes.

## Scope

* The charge-pointed equality and the many-to-one equality need the output to finish from `s`;
  where it does not, only the inequalities are proved, and strictness is not claimed.
* The many-to-one formula reads the statistic of the sub-derivation at the marked node only, not
  the path leading to it; no node type of a countable derivation is built.
* On finitely many rules the geometric tail is the bound on the powers of the kernel; nothing is
  claimed about the tail at `𝔨_x = 0`. The size tail is `o(1/n)` only; no rate beyond it is claimed.
* The law of the limit of the escaping spine is not stated here; it is the escape law
  `CountableSkeleton.escapeLaw`
  (`CountableSkeleton.IsSolvedCharge.spinePath_escape_of_treeLawVisitation_ne_top`).

## References

R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of `L log L` criteria for mean behavior of
branching processes*, Ann. Probab. 23 (1995); W. Woess, *Denumerable Markov Chains*, EMS 2009.

## Tags

countable skeleton, spine, Doob transform, Green function, stopping law, escape probability,
charge-pointed derivation, geometric tail, size tail
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The kernel and its per-production rule -/

/-- **The spine kernel as a share average**: at `x` finite and nonzero at `R`,
`𝔎_x(R, S) = Σ_p sp_p·c_p(S)·x(S)/γ_x(p)`. -/
theorem spineKernel_eq_tsum_shares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} {R : V} (hx0 : x R ≠ 0)
    (hxt : x R ≠ ⊤) (S : V) :
    G.spineKernel γ m x R S =
      ∑' p, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) := by
  have h : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel hx0 hxt
  rw [spineKernel_apply, meanMatrix_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [pricingOutput_apply, div_eq_mul_inv]
  calc m R p * x R * (G.prodCharge γ x p)⁻¹ * (G.mult R p S : ℝ≥0∞) * x S * (x R)⁻¹
      = m R p * ((G.mult R p S : ℝ≥0∞) * x S * (G.prodCharge γ x p)⁻¹) * (x R * (x R)⁻¹) := by
        ring
    _ = _ := by rw [h, mul_one]

/-- **The killing as a share average**: at `x` finite and nonzero at `R`,
`d_x(R)/x(R) = Σ_p sp_p·γ(p)/γ_x(p)`. -/
theorem spineKilling_eq_tsum_shares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} {R : V} (hx0 : x R ≠ 0)
    (hxt : x R ≠ ⊤) :
    G.spineKilling γ m x R = ∑' p, m R p * ((γ R p : ℝ≥0∞) / G.prodCharge γ x p) := by
  have h : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel hx0 hxt
  rw [spineKilling_apply, chargePerNode_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [pricingOutput_apply, div_eq_mul_inv]
  calc m R p * x R * (G.prodCharge γ x p)⁻¹ * (γ R p : ℝ≥0∞) * (x R)⁻¹
      = m R p * ((γ R p : ℝ≥0∞) * (G.prodCharge γ x p)⁻¹) * (x R * (x R)⁻¹) := by ring
    _ = _ := by rw [h, mul_one]

/-- **At every production the spine stops or moves**: at a positive charge on `p` and `x` finite
at every rule, `γ(p)/γ_x(p) + Σ_S c_p(S)·x(S)/γ_x(p) = 1`. -/
theorem div_prodCharge_add_sum_div_prodCharge_eq_one {γ : ∀ R, G.Production R → ℝ≥0}
    {x : V → ℝ≥0∞} {R : V} {p : G.Production R} (hγ : 0 < γ R p) (hx : ∀ S, x S ≠ ⊤) :
    (γ R p : ℝ≥0∞) / G.prodCharge γ x p +
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
  exact ENNReal.mul_inv_cancel (prodCharge_pos x hγ).ne' (prodCharge_ne_top γ hx p)

/-! ### The Green function and the stopping law -/

/-- **The Green-function identity**: for `x` finite and positive at every rule,
`Σ_k 𝔎_x^k(s, R) = Gr_{P_x}(s, R)·x(R)/x(s)`, `Gr_{P_x}(s, ·)` the tree-law visitation from `s`
of the pricing output at `x`. -/
theorem green_spineKernel (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {x : V → ℝ≥0∞} (hpos : ∀ R, x R ≠ 0) (hfin : ∀ R, x R ≠ ⊤) (s R : V) :
    (G.spineKernel γ m x).green s R =
      (G.meanMatrix (G.pricingOutput γ m x)).green s R * x R / x s := by
  rw [spineKernel, NonnegKernel.green_doobTransform hpos hfin]
  rfl

/-- **The stopping law of the spine on rules**: for `x` finite and positive at every rule, the
spine from `s` stops at `R` with mass `Σ_k 𝔎_x^k(s, R)·d_x(R)/x(R) = Gr_{P_x}(s, R)·d_x(R)/x(s)`,
`Gr_{P_x}(s, ·)` the tree-law visitation from `s` of the pricing output at `x`. -/
theorem green_spineKernel_mul_spineKilling (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞} (hpos : ∀ R, x R ≠ 0)
    (hfin : ∀ R, x R ≠ ⊤) (s R : V) :
    (G.spineKernel γ m x).green s R * G.spineKilling γ m x R =
      (G.meanMatrix (G.pricingOutput γ m x)).green s R *
        G.chargePerNode γ (G.pricingOutput γ m x) R / x s := by
  rw [green_spineKernel γ m hpos hfin, spineKilling_apply]
  have h : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos R) (hfin R)
  simp only [div_eq_mul_inv]
  calc (G.meanMatrix (G.pricingOutput γ m x)).green s R * x R * (x s)⁻¹ *
        (G.chargePerNode γ (G.pricingOutput γ m x) R * (x R)⁻¹)
      = (G.meanMatrix (G.pricingOutput γ m x)).green s R *
          G.chargePerNode γ (G.pricingOutput γ m x) R * (x s)⁻¹ * (x R * (x R)⁻¹) := by ring
    _ = _ := by rw [h, mul_one]

/-- **The escape is the defect of the stopping law**: at a closed share profile and a solved charge
`x` (any charge), the stopping mass `Σ_R Σ_k 𝔎_x^k(s, R)·d_x(R)/x(R)` from `s` plus the escape
probability `esc(s) = 𝔥(s)/x(s)` is one. -/
theorem tsum_green_spineKernel_mul_spineKilling_add_escapeProbability
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (s : V) :
    ∑' R, (G.spineKernel γ m x).green s R * G.spineKilling γ m x R +
      G.escapeProbability γ m x s = 1 := by
  rw [hx.tsum_green_spineKernel_mul_spineKilling s]
  exact hx.expectedCharge_div_add_escapeProbability hm s

/-! ### The charge-pointed mass -/

/-- **The charge-pointed mass and the harmonic part fill at most the fixed point**: at a closed
share profile and a solved charge `x` (any charge), the charge-pointed
mass `Σ_τ P(τ)·Σ_{u ∈ τ} γ(p_u)` of the finite derivations from `s` under the pricing output,
plus `𝔥(s)`, is at most `x(s)`. -/
theorem tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_le
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (s : V) :
    ∑' τ : G.Derivation s, G.derivMass (G.pricingOutput γ m x) τ * τ.accumulatedCharge γ +
      G.harmonicPart γ m x s ≤ x s := by
  have h := congrFun (hx.expectedCharge_add_harmonicPart hm) s
  rw [Pi.add_apply] at h
  rw [← h]
  exact add_le_add_left
    (tsum_derivMass_mul_accumulatedCharge_le γ (extinctionVector_le_one hx.pricedLaw) s) _

/-- **Where the output finishes, the charge-pointed mass is the expected charge**: at a closed share
profile and a solved charge `x` (any charge), if the pricing output finishes from `s` (`q(s) = 1`),
the charge-pointed mass of the finite derivations from `s` plus `𝔥(s)` is `x(s)`; the mass is
`y(s) = Γ̄^γ_P(s)`, `P` the pricing output
(`CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_eq`). -/
theorem tsum_derivMass_mul_accumulatedCharge_add_harmonicPart_eq
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    {s : V} (hs : G.extinctionVector (G.pricingOutput γ m x) s = 1) :
    ∑' τ : G.Derivation s, G.derivMass (G.pricingOutput γ m x) τ * τ.accumulatedCharge γ +
      G.harmonicPart γ m x s = x s := by
  have h := congrFun (hx.expectedCharge_add_harmonicPart hm) s
  rw [Pi.add_apply] at h
  rw [← h]
  exact congrArg (· + G.harmonicPart γ m x s)
    (tsum_derivMass_mul_accumulatedCharge_eq γ hx.pricedLaw hs)

/-! ### The many-to-one formula -/

/-- **The node sum of a statistic** `Σ_{u ∈ τ} r(τ_u)`: the statistic `r` of the sub-derivation
rooted at each node of `τ`, summed over the nodes, in `[0, ∞]`. -/
def Derivation.nodeSum (r : ∀ R, G.Derivation R → ℝ≥0∞) : ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | _, .node p ch =>
    r _ (.node p ch) + ∑ S ∈ (G.mult _ p).support, ∑ i, Derivation.nodeSum r (ch S i)

/-- The node sum at a node as one sum over the references of its production. -/
theorem Derivation.nodeSum_node_eq_sum_ref (r : ∀ R, G.Derivation R → ℝ≥0∞) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).nodeSum r =
      r R (.node p ch) + ∑ x, (G.childrenEquiv p ch x).nodeSum r := by
  rw [Derivation.nodeSum, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  rfl

/-- **The many-to-one inequality**: for every row function whose tree total is at most one
(every law) and every statistic `r` of a derivation, the mass-weighted node sum over the finite
derivations from `s` is at most `Σ_R Gr_Q(s, R)·𝔼_R[r]`, the potential under the mean matrix of
`R ↦ Σ_σ Q(σ)·r(σ)`. -/
theorem tsum_derivMass_mul_nodeSum_le {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hq : G.extinctionVector Q ≤ 1) (r : ∀ R, G.Derivation R → ℝ≥0∞) (s : V) :
    ∑' τ : G.Derivation s, G.derivMass Q τ * τ.nodeSum r ≤
      (G.meanMatrix Q).potential (fun R => ∑' σ : G.Derivation R, G.derivMass Q σ * r R σ) s := by
  set f : V → ℝ≥0∞ := fun R => ∑' σ : G.Derivation R, G.derivMass Q σ * r R σ with hf
  set Γ := (G.meanMatrix Q).potential f with hΓ
  have key : ∀ (n : ℕ) (R : V), ∑' τ : G.Derivation R,
      (if τ.height ≤ n then G.derivMass Q τ * τ.nodeSum r else 0) ≤ Γ R := by
    intro n
    induction n with
    | zero =>
      intro R
      rw [ENNReal.tsum_eq_zero.mpr fun τ => if_neg (Nat.not_le.mpr τ.one_le_height)]
      exact zero_le
    | succ n ih =>
      intro R
      set w : ∀ S, G.Derivation S → ℝ≥0∞ :=
        fun S τ => if τ.height ≤ n then G.derivMass Q τ else 0 with hw
      have hw1 : ∀ S, ∑' τ, w S τ ≤ 1 := fun S => by
        rw [hw, tsum_ite_height_le_derivMass]
        exact (iterate_generatingMap_zero_le Q n S).trans (hq S)
      have hterm : ∀ (p : G.Production R) (c : (∀ x : Σ S : (G.mult R p).support,
          Fin (G.mult R p S), G.Derivation x.1.1)),
          (if (Derivation.node p ((G.childrenEquiv p).symm c)).height ≤ n + 1 then
            G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) *
              (Derivation.node p ((G.childrenEquiv p).symm c)).nodeSum r else 0) ≤
          G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) *
              r R (.node p ((G.childrenEquiv p).symm c)) +
            Q R p * ((∏ x, w x.1.1 (c x)) * ∑ x, (c x).nodeSum r) := by
        intro p c
        by_cases h : ∀ x, (c x).height ≤ n
        · rw [if_pos ((height_node_le_succ_iff p _ n).mpr (by simpa using h)),
            Derivation.nodeSum_node_eq_sum_ref, Equiv.apply_symm_apply, mul_add]
          refine add_le_add le_rfl (le_of_eq ?_)
          rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm
        · obtain ⟨x, hx⟩ := not_forall.mp h
          rw [if_neg fun hle => hx (by simpa using (height_node_le_succ_iff p _ n).mp hle x)]
          exact zero_le
      calc ∑' τ : G.Derivation R, (if τ.height ≤ n + 1 then G.derivMass Q τ * τ.nodeSum r
            else 0)
          = ∑' p : G.Production R, ∑' c : (∀ x : Σ S : (G.mult R p).support,
              Fin (G.mult R p S), G.Derivation x.1.1),
              (if (Derivation.node p ((G.childrenEquiv p).symm c)).height ≤ n + 1 then
                G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) *
                  (Derivation.node p ((G.childrenEquiv p).symm c)).nodeSum r else 0) :=
            tsum_derivation_eq R _
        _ ≤ ∑' p : G.Production R, ∑' c : (∀ x : Σ S : (G.mult R p).support,
              Fin (G.mult R p S), G.Derivation x.1.1),
              (G.derivMass Q (.node p ((G.childrenEquiv p).symm c)) *
                  r R (.node p ((G.childrenEquiv p).symm c)) +
                Q R p * ((∏ x, w x.1.1 (c x)) * ∑ x, (c x).nodeSum r)) :=
            ENNReal.tsum_le_tsum fun p => ENNReal.tsum_le_tsum fun c => hterm p c
        _ = f R + ∑' p : G.Production R, Q R p * ∑' c : (∀ x : Σ S : (G.mult R p).support,
              Fin (G.mult R p S), G.Derivation x.1.1),
              (∏ x, w x.1.1 (c x)) * ∑ x, (c x).nodeSum r := by
            simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left]
            congr 1
            exact (tsum_derivation_eq R (fun σ => G.derivMass Q σ * r R σ)).symm
        _ ≤ f R + ∑' p : G.Production R, Q R p *
              ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * Γ S := by
            refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_)
            rw [← sum_ref p]
            refine (ENNReal.tsum_pi_prod_mul_sum_le
              (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
              (fun x τ => w x.1.1 τ) (fun _ τ => τ.nodeSum r)
              fun x => hw1 x.1.1).trans (Finset.sum_le_sum fun x _ => le_trans (le_of_eq
                (tsum_congr fun τ => ?_)) (ih x.1.1))
            rw [hw]
            dsimp only
            split_ifs <;> simp
        _ = Γ R := by
            have h := congrFun (NonnegKernel.potential_eq (G.meanMatrix Q) f) R
            rw [Pi.add_apply, meanMatrix_smul_apply] at h
            exact h.symm
  rw [tsum_eq_iSup_tsum_ite_height_le]
  exact iSup_le fun n => key n s

/-- **The many-to-one formula where the law finishes**: for a law `Q`, a rule `s` with `q(s) = 1`
and every statistic `r` of a derivation,
`Σ_τ Q(τ)·Σ_{u ∈ τ} r(τ_u) = Σ_R Gr_Q(s, R)·Σ_σ Q(σ)·r(σ)`, the right side the potential under the
mean matrix of `R ↦ Σ_σ Q(σ)·r(σ)`. -/
theorem tsum_derivMass_mul_nodeSum_eq (Q : G.ProperLaw) (r : ∀ R, G.Derivation R → ℝ≥0∞)
    {s : V} (hs : G.extinctionVector Q.rows s = 1) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.nodeSum r =
      (G.meanMatrix Q.rows).potential
        (fun R => ∑' σ : G.Derivation R, G.derivMass Q.rows σ * r R σ) s := by
  set q := G.extinctionVector Q.rows with hqdef
  set f : V → ℝ≥0∞ := fun R => ∑' σ : G.Derivation R, G.derivMass Q.rows σ * r R σ with hf
  set F : V → ℝ≥0∞ := fun S => ∑' τ : G.Derivation S, G.derivMass Q.rows τ * τ.nodeSum r
    with hF
  set Γ := (G.meanMatrix Q.rows).potential f with hΓ
  have hFΓ : F ≤ Γ := fun S => tsum_derivMass_mul_nodeSum_le (extinctionVector_le_one Q) r S
  have hΓeq : ∀ S, Γ S = f S + (G.meanMatrix Q.rows • Γ) S := fun S =>
    congrFun (NonnegKernel.potential_eq (G.meanMatrix Q.rows) f) S
  have hrec : ∀ S, F S = f S + ∑' p : G.Production S, Q.rows S p *
      ∑' c : (∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T), G.Derivation x.1.1),
        (∏ x, G.derivMass Q.rows (c x)) * ∑ x, (c x).nodeSum r := by
    intro S
    change ∑' τ : G.Derivation S, G.derivMass Q.rows τ * τ.nodeSum r = _
    rw [tsum_derivation_eq]
    simp only [Derivation.nodeSum_node_eq_sum_ref, Equiv.apply_symm_apply, mul_add,
      ENNReal.tsum_add]
    congr 1
    · exact (tsum_derivation_eq S (fun σ => G.derivMass Q.rows σ * r S σ)).symm
    · refine tsum_congr fun p => ?_
      simp only [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, mul_assoc]
      exact ENNReal.tsum_mul_left
  have hchild : ∀ S, q S = 1 → ∀ p : G.Production S, Q.rows S p ≠ 0 →
      ∑ T ∈ (G.mult S p).support, (G.mult S p T : ℝ≥0∞) * F T =
        ∑' c : (∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T), G.Derivation x.1.1),
          (∏ x, G.derivMass Q.rows (c x)) * ∑ x, (c x).nodeSum r := by
    intro S hS p hp
    have hone : ∀ x : Σ T : (G.mult S p).support, Fin (G.mult S p T),
        ∑' τ : G.Derivation x.1.1, G.derivMass Q.rows τ = 1 := fun x => by
      rw [tsum_derivMass]
      exact extinctionVector_eq_one_of_mem_support Q hS hp x.1.2
    rw [ENNReal.tsum_pi_prod_mul_sum (fun x τ => G.derivMass Q.rows τ)
      (fun _ τ => τ.nodeSum r) hone, ← sum_ref p]
  have hnode : ∀ S, q S = 1 → (f + G.meanMatrix Q.rows • F) S = F S := by
    intro S hS
    rw [hrec S, Pi.add_apply, meanMatrix_smul_apply]
    refine congrArg _ (tsum_congr fun p => ?_)
    by_cases hp : Q.rows S p = 0
    · rw [hp, zero_mul, zero_mul]
    · rw [hchild S hS p hp]
  set y : V → ℝ≥0∞ := fun S => if q S = 1 then F S else Γ S with hy
  have hyΓ : y ≤ Γ := fun S => by
    rw [hy]
    dsimp only
    split_ifs
    · exact hFΓ S
    · exact le_rfl
  have hsup : f + G.meanMatrix Q.rows • y ≤ y := by
    intro S
    by_cases hS : q S = 1
    · have hyS : y S = F S := if_pos hS
      rw [hyS, ← hnode S hS, Pi.add_apply, Pi.add_apply, meanMatrix_smul_apply,
        meanMatrix_smul_apply]
      refine add_le_add le_rfl (le_of_eq (tsum_congr fun p => ?_))
      by_cases hp : Q.rows S p = 0
      · rw [hp, zero_mul, zero_mul]
      · congr 1
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [hy]
        dsimp only
        rw [if_pos (extinctionVector_eq_one_of_mem_support Q hS hp hT)]
    · have hyS : y S = Γ S := if_neg hS
      rw [hyS, hΓeq S, Pi.add_apply]
      exact add_le_add le_rfl (NonnegKernel.smul_mono_right _ hyΓ S)
  refine le_antisymm (hFΓ s) ?_
  have h : Γ s ≤ y s := NonnegKernel.potential_le_of_le _ hsup s
  rw [hy] at h
  dsimp only at h
  rwa [if_pos hs] at h

/-- **The many-to-one formula read on the spine**: at a solved charge `x`, if the pricing output
`P` finishes from `s`, then for every statistic `r` of a derivation
`Σ_τ P(τ)·Σ_{u ∈ τ} r(τ_u) = x(s)·Σ_R Σ_k 𝔎_x^k(s, R)·(Σ_σ P(σ)·r(σ))/x(R)`. At
`r(σ) = γ(p_σ)·F(σ)`, `p_σ` the root production of `σ`, the inner term `(Σ_σ P(σ)·r(σ))/x(R)` is
the spine's stopping rate at `R` times the mean of `F` given that it stops there, so the right side
is `x(s)·𝔼_spine[F; stopped]`. -/
theorem tsum_derivMass_mul_nodeSum_eq_spine {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (r : ∀ R, G.Derivation R → ℝ≥0∞) {s : V}
    (hs : G.extinctionVector (G.pricingOutput γ m x) s = 1) :
    ∑' τ : G.Derivation s, G.derivMass (G.pricingOutput γ m x) τ * τ.nodeSum r =
      x s * ∑' R, (G.spineKernel γ m x).green s R *
        ((∑' σ : G.Derivation R, G.derivMass (G.pricingOutput γ m x) σ * r R σ) / x R) := by
  have hpos : ∀ R, x R ≠ 0 := fun R => (hx.pos R).ne'
  have h := tsum_derivMass_mul_nodeSum_eq hx.pricedLaw r hs
  rw [IsSolvedCharge.pricedLaw_rows] at h
  rw [h, ← NonnegKernel.green_smul,
    NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun R => ?_
  rw [green_spineKernel γ m hpos hx.ne_top]
  have hs' : x s * (x s)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos s) (hx.ne_top s)
  have hR' : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos R) (hx.ne_top R)
  simp only [div_eq_mul_inv]
  calc (G.meanMatrix (G.pricingOutput γ m x)).green s R *
        ∑' σ : G.Derivation R, G.derivMass (G.pricingOutput γ m x) σ * r R σ
      = (G.meanMatrix (G.pricingOutput γ m x)).green s R *
          (∑' σ : G.Derivation R, G.derivMass (G.pricingOutput γ m x) σ * r R σ) *
          (x s * (x s)⁻¹) * (x R * (x R)⁻¹) := by rw [hs', hR', mul_one, mul_one]
    _ = _ := by ring

/-! ### The size tail -/

/-- **The size tail at finite expected size is `o(1/n)`**: for a law `Q` and a rule `s` from which
the expected size is finite, `n·Σ_{|τ| > n} Q(τ) → 0`, the sum over the finite derivations from
`s` with more than `n` nodes. -/
theorem tendsto_mul_tsum_derivMass_nodeCount_tail (Q : G.ProperLaw) {s : V}
    (h : G.expectedSize Q.rows s ≠ ⊤) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) *
      ∑' τ : G.Derivation s, if n < τ.nodeCount then G.derivMass Q.rows τ else 0)
      atTop (𝓝 0) := by
  set U : ℕ → G.Derivation s → ℝ≥0∞ := fun n τ =>
    if n < τ.nodeCount then G.derivMass Q.rows τ * (τ.nodeCount : ℝ≥0∞) else 0 with hU
  have hb : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * (τ.nodeCount : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top h (tsum_derivMass_mul_nodeCount_le Q s)
  have hlim : Tendsto (fun n => ∑' τ, U n τ) atTop (𝓝 (∑' _ : G.Derivation s, (0 : ℝ≥0∞))) := by
    refine ENNReal.tendsto_tsum_of_dominated_convergence hb
      (Eventually.of_forall fun n τ => ?_) fun τ => ?_
    · rw [hU]
      dsimp only
      split_ifs
      · exact le_rfl
      · exact zero_le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop τ.nodeCount] with n hn
      rw [hU]
      dsimp only
      rw [if_neg (not_lt.mpr hn)]
  rw [tsum_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [hU]
  dsimp only
  split_ifs with hn
  · rw [mul_comm]
    exact mul_le_mul' le_rfl (Nat.cast_le.mpr hn.le)
  · rw [mul_zero]

/-! ### Finitely many rules -/

/-- **The spine on finitely many rules**: on a productive skeleton with finitely many rules, at a
share profile, a charge positive on every production and the positive rule floor (RF) at the
profile, the least fixed point `x = Γ̄_sp` is a solved charge, the least killing `𝔨_x = min_R
d_x(R)/x(R)` is positive, the mass not stopped after `n` steps is at most `(1 − 𝔨_x)^n`, the profile
is exact and the spine's stopping law from every rule has mass one. -/
theorem spine_of_finite_of_hasPositiveRuleFloor [Finite V] (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hRF : G.HasPositiveRuleFloor γ m) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) ∧
      0 < G.leastSpineKilling γ m (G.chargedLfp γ m) ∧
      (∀ (n : ℕ) (R : V), ∑' S, (G.spineKernel γ m (G.chargedLfp γ m) ^ n) R S ≤
        (1 - G.leastSpineKilling γ m (G.chargedLfp γ m)) ^ n) ∧
      G.IsExactAt γ m (G.chargedLfp γ m) ∧
      ∀ s, ∑' R, (G.spineKernel γ m (G.chargedLfp γ m)).green s R *
        G.spineKilling γ m (G.chargedLfp γ m) R = 1 := by
  set x := G.chargedLfp γ m with hxdef
  have hx : G.IsSolvedCharge γ m x := isSolvedCharge_chargedLfp hG hm.1 hRF
  have hkill : ∀ R, 0 < G.spineKilling γ m x R := fun R => by
    rw [spineKilling_apply]
    exact ENNReal.div_pos_iff.mpr ⟨(chargePerNode_pos hγ hx.pricedLaw R).ne', hx.ne_top R⟩
  have hk : 0 < G.leastSpineKilling γ m x := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [leastSpineKilling, iInf_of_empty]
      exact ENNReal.zero_lt_top
    · obtain ⟨R, hR⟩ := exists_eq_ciInf_of_finite (f := fun R => G.spineKilling γ m x R)
      rw [leastSpineKilling, ← hR]
      exact hkill R
  have hexact : G.IsExactAt γ m x := hx.isExactAt_of_leastSpineKilling_pos hm.2 hk
  refine ⟨hx, hk, hx.tsum_spineKernel_pow_le hm.2, hexact, fun s => ?_⟩
  have h := tsum_green_spineKernel_mul_spineKilling_add_escapeProbability hm.2 hx s
  rwa [escapeProbability_apply, congrFun hexact s, Pi.zero_apply, ENNReal.zero_div,
    add_zero] at h

/-- **The spine on finitely many rules under a per-rule charge floor**: on a productive skeleton
with finitely many rules, at a share profile and a per-rule charge floor, the conclusions of
`spine_of_finite_of_hasPositiveRuleFloor` hold. -/
theorem spine_of_finite_of_hasPerRuleChargeFloor [Finite V] (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hγ : G.HasPerRuleChargeFloor γ) (hm : G.IsShareProfile m) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) ∧
      0 < G.leastSpineKilling γ m (G.chargedLfp γ m) ∧
      (∀ (n : ℕ) (R : V), ∑' S, (G.spineKernel γ m (G.chargedLfp γ m) ^ n) R S ≤
        (1 - G.leastSpineKilling γ m (G.chargedLfp γ m)) ^ n) ∧
      G.IsExactAt γ m (G.chargedLfp γ m) ∧
      ∀ s, ∑' R, (G.spineKernel γ m (G.chargedLfp γ m)).green s R *
        G.spineKilling γ m (G.chargedLfp γ m) R = 1 :=
  spine_of_finite_of_hasPositiveRuleFloor hG hγ.isPositiveCharge hm
    (hγ.hasPositiveRuleFloor_of_isShareProfile hm)

end CountableSkeleton

end PricedGrammars

end
