/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.EqualBill
public import PricedGrammars.Pricing.ThomsonEnergy
public import PricedGrammars.Skeleton.DerivationNodes
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar
import PricedGrammars.DerivationLaw.Moments.Variance
import PricedGrammars.Pricing.ThomsonEquality
import PricedGrammars.Skeleton.NodeTransport

/-!
# The energy of a law as an expectation over its derivations

The energy `e_Q` of a proper law `Q` at a charge `γ` and shares `m` is the least solution of
`e(R) = Σ_p Q(p|R)²·(n_R/m_p)·(γ(p) + Σ_S c_p(S)·e(S))` in `[0, ∞]`. It is read here on the
derivations. Give every production the factor `w_p = Q(p|R)·n_R/m_p`, its probability over its
normalised share. The energy of one derivation `τ` is the sum, over its nodes `u`, of the charge
`γ(p_u)` times the product of the factors `w` along the path from the root to `u`, both ends
included. Where the derivations from `s` finish with probability one, the energy of the law at `s`
is the expectation of the energy of a derivation from `s`.

## Main definitions

* `Skeleton.derivationEnergy` — the energy of one derivation.

## Main results

* `Skeleton.derivationEnergy_node` — the energy of a derivation is `w_p·(γ(p) + Σ_i F(τ_i))`, with
  `F(τ)` the energy of a derivation `τ`, `p` the root production and `τ_i` the derivations at its
  references.
* `Skeleton.tsum_prob_mul_derivationEnergy_le_energy` — for every proper law, at every start, the
  sum of `Q(τ)` times the energy of `τ` over the derivations is at most the energy of the law.
* `Skeleton.energy_eq_tsum_prob_mul_derivationEnergy` — equality at every start from which the
  derivations of a proper law finish with probability one, critical laws included.
* `Skeleton.energy_eq_tsum_iff_finishProb_eq_one` — at a positive charge, positive unnormalised
  shares and a start of finite energy, equality holds only there.
* `Skeleton.derivationEnergy_eq_ofReal_bill` — at nonnegative rows, charge and shares the energy of
  a derivation is its bill (`Skeleton.bill`), read in `[0, ∞]`.
* `Skeleton.energy_eq_tsum_prob_mul_bill_iff` — at a positive charge and positive unnormalised
  shares, for a proper law whose energy at a start is finite, the finished derivations carry it
  whole exactly when they finish with probability one.
* `Skeleton.energy_eq_lintegral_derivationEnergy` — for a proper subcritical law, the energy at
  every start is the integral of the energy of a derivation against the derivation law.

## Modeling decisions

* The nodes of a derivation are `DerivationNodes.Node`; the production at a node is `Node.prod`, and
  the productions above it are those of `Node.path`, from the root down.
* Values are in `ℝ≥0∞`: the factor of a production and its charge enter by `ENNReal.ofReal`, so no
  sign is asked of the charge or of the shares in the identities.
* "The derivations finish with probability one" is `LawVisitation.finishProb Q s = 1`: the
  probabilities of the complete derivations from `s` sum to one.

## Scope

A derivation is a finite tree. Where a law leaves mass on derivations that never finish, the sum
over the derivations can fall short of the energy; the gap is not described here.

## Tags

energy, solved charge, Thomson principle, derivation, expectation
-/

@[expose] public section

open scoped BigOperators ENNReal
open PricedGrammars.DerivationNodes PricedGrammars.DerivationLaw PricedGrammars.LawVisitation

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}

/-- **The energy of a derivation** under rows `Q`, at a charge `γ` and shares `m`: the sum, over its
nodes `u`, of the charge of the production applied at `u` times the product, over the nodes from the
root to `u` with both ends included, of the probability of the production there over its normalised
share, `Q(p|R)·n_R/m_p`. JUNK VALUE: a factor with `m_p = 0`, a negative factor and a negative
charge enter as `0`. -/
noncomputable def derivationEnergy (Q γ m : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ≥0∞ :=
  ∑' u : Node τ,
    (u.prod.elim 0 fun e => ENNReal.ofReal (Q e.1 e.2 * (G.n e.1 : ℝ) / m e.1 e.2) *
      ENNReal.ofReal (γ e.1 e.2)) *
    (u.path.map fun z =>
      ENNReal.ofReal (Q z.1.1 z.1.2 * (G.n z.1.1 : ℝ) / m z.1.1 z.1.2)).prod

/-- The part of the energy of a derivation read at the nodes of depth `k`. -/
noncomputable def derivationEnergyAt (Q γ m : G.ProdFun) (k : ℕ) {R : V} (τ : G.Derivation R) :
    ℝ≥0∞ :=
  ∑' u : Node τ,
    (u.prod.elim 0 fun e => ENNReal.ofReal (Q e.1 e.2 * (G.n e.1 : ℝ) / m e.1 e.2) *
      ENNReal.ofReal (γ e.1 e.2)) *
    (u.path.map fun z =>
      ENNReal.ofReal (Q z.1.1 z.1.2 * (G.n z.1.1 : ℝ) / m z.1.1 z.1.2)).prod *
    if u.depth = k then 1 else 0

/-- **The energy of a derivation, one level down**: the factor of its root production times the
charge of that production plus the energies of the derivations at its references. -/
theorem derivationEnergy_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivationEnergy Q γ m (.node p ch) =
      ENNReal.ofReal (Q R p * (G.n R : ℝ) / m R p) *
        (ENNReal.ofReal (γ R p) +
          ∑ c : Σ S : V, Fin (G.mult R p S), derivationEnergy Q γ m (ch c.1 c.2)) := by
  rw [derivationEnergy, Node.tsum_node, mul_add, Finset.mul_sum]
  congr 1
  · simp [NodeTransport.path_root]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [derivationEnergy, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [Node.prod_child, NodeTransport.path_child, List.map_cons, List.prod_cons]
    ring

/-- At depth zero only the root is read. -/
lemma derivationEnergyAt_zero_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivationEnergyAt Q γ m 0 (.node p ch) =
      ENNReal.ofReal (Q R p * (G.n R : ℝ) / m R p) * ENNReal.ofReal (γ R p) := by
  rw [derivationEnergyAt, Node.tsum_node]
  simp [NodeTransport.path_root, Node.depth]

/-- The nodes of depth `k + 1` are the nodes of depth `k` below the references. -/
lemma derivationEnergyAt_succ_node (k : ℕ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivationEnergyAt Q γ m (k + 1) (.node p ch) =
      ENNReal.ofReal (Q R p * (G.n R : ℝ) / m R p) *
        ∑ c : Σ S : V, Fin (G.mult R p S), derivationEnergyAt Q γ m k (ch c.1 c.2) := by
  rw [derivationEnergyAt, Node.tsum_node, Finset.mul_sum]
  have h0 : (Node.root (Derivation.node p ch)).depth = 0 := rfl
  rw [h0, if_neg (Nat.succ_ne_zero k).symm, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [derivationEnergyAt, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [Node.prod_child, NodeTransport.path_child, List.map_cons, List.prod_cons,
    NodeTransport.depth_child]
  simp only [Nat.add_right_cancel_iff]
  ring

/-- The energy of a derivation is the sum of its parts over the depths. -/
lemma tsum_derivationEnergyAt {R : V} (τ : G.Derivation R) :
    ∑' k, derivationEnergyAt Q γ m k τ = derivationEnergy Q γ m τ := by
  simp only [derivationEnergyAt, derivationEnergy]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun u => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single u.depth fun k hk => if_neg hk.symm, if_pos rfl,
    mul_one]

/-- The coefficient of the energy system is the probability times the factor. Here `Q` is a proper
law. -/
lemma ofReal_sq_mul_div_eq (hQ : G.IsProperLaw Q) (R : V) (p : G.Production R) :
    ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) =
      ENNReal.ofReal (Q R p) * ENNReal.ofReal (Q R p * (G.n R : ℝ) / m R p) := by
  rw [← ENNReal.ofReal_mul (hQ.1 R p)]
  congr 1
  ring

/-- **A sum over the derivations from a rule, one level down**, for a statistic that at a node is a
factor of the production times a constant of the production plus a sum over the references. Here `Q`
is a proper law. -/
lemma tsum_derivMass_mul_eq (hQ : G.IsProperLaw Q) {R : V} (E : G.Derivation R → ℝ≥0∞)
    (F : ∀ S : V, G.Derivation S → ℝ≥0∞) (w g : G.Production R → ℝ≥0∞)
    (hE : ∀ p ch, E (.node p ch) =
      w p * (g p + ∑ c : Σ S : V, Fin (G.mult R p S), F c.1 (ch c.1 c.2))) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ * E τ =
      ∑ p, ENNReal.ofReal (Q R p) * w p *
        (g p * ∏ S, mass (G.rowsLaw Q hQ) S ^ G.mult R p S +
          ∑' c : (∀ x : (Σ S : V, Fin (G.mult R p S)), G.Derivation x.1),
            (∏ x, derivMass (G.rowsLaw Q hQ) (c x)) * ∑ x, F x.1 (c x)) := by
  rw [tsum_derivation_offspring _ (fun p c => ENNReal.ofReal (Q R p) * w p *
    ((∏ x, derivMass (G.rowsLaw Q hQ) (c x)) * g p +
      (∏ x, derivMass (G.rowsLaw Q hQ) (c x)) * ∑ x, F x.1 (c x))) fun p ch => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_right,
      ENNReal.tsum_pi_prod
        (β := fun x : (Σ S : V, Fin (G.mult R p S)) => G.Derivation x.1)
        (fun _ τ => derivMass (G.rowsLaw Q hQ) τ), Fintype.prod_sigma, mul_comm (g p)]
    congr 4
    exact funext fun S => by simp [mass]
  · rw [hE, derivMass, rowsLaw_productionLaw_apply]
    ring

/-- With independent derivations at the references of a production, the expected sum of a statistic
over the references is at most the sum of its expectations. Here `Q` is a proper law. -/
lemma tsum_prod_derivMass_mul_sum_le (hQ : G.IsProperLaw Q) {R : V} (p : G.Production R)
    (F : ∀ S : V, G.Derivation S → ℝ≥0∞) :
    ∑' c : (∀ x : (Σ S : V, Fin (G.mult R p S)), G.Derivation x.1),
        (∏ x, derivMass (G.rowsLaw Q hQ) (c x)) * ∑ x, F x.1 (c x) ≤
      ∑ S, (G.mult R p S : ℝ≥0∞) *
        ∑' τ : G.Derivation S, derivMass (G.rowsLaw Q hQ) τ * F S τ := by
  rw [← sum_sigma_mult p
    fun S => ∑' τ : G.Derivation S, derivMass (G.rowsLaw Q hQ) τ * F S τ]
  exact ENNReal.tsum_pi_prod_mul_sum_le
    (β := fun x : (Σ S : V, Fin (G.mult R p S)) => G.Derivation x.1)
    (fun _ τ => derivMass (G.rowsLaw Q hQ) τ) (fun x τ => F x.1 τ)
    fun x => mass_le_one (G.rowsLaw Q hQ) x.1

/-- With independent derivations at the references of a production, all finishing with probability
one, the expected sum of a statistic over the references is the sum of its expectations. Here `Q` is
a proper law. -/
lemma tsum_prod_derivMass_mul_sum_eq (hQ : G.IsProperLaw Q) {R : V} (p : G.Production R)
    (F : ∀ S : V, G.Derivation S → ℝ≥0∞)
    (h1 : ∀ S, G.mult R p S ≠ 0 → mass (G.rowsLaw Q hQ) S = 1) :
    ∑' c : (∀ x : (Σ S : V, Fin (G.mult R p S)), G.Derivation x.1),
        (∏ x, derivMass (G.rowsLaw Q hQ) (c x)) * ∑ x, F x.1 (c x) =
      ∑ S, (G.mult R p S : ℝ≥0∞) *
        ∑' τ : G.Derivation S, derivMass (G.rowsLaw Q hQ) τ * F S τ := by
  classical
  rw [← sum_sigma_mult p
    fun S => ∑' τ : G.Derivation S, derivMass (G.rowsLaw Q hQ) τ * F S τ]
  rw [ENNReal.tsum_pi_prod_mul_sum_eq
    (β := fun x : (Σ S : V, Fin (G.mult R p S)) => G.Derivation x.1)
    (fun _ τ => derivMass (G.rowsLaw Q hQ) τ) (fun x τ => F x.1 τ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_eq_one fun y _ => h1 y.1 (Nat.pos_of_ne_zero fun h => (h ▸ y.2).elim0).ne',
    mul_one]

/-- The expected energy at the nodes of one depth, one level down. Here `Q` is a proper law. -/
lemma tsum_derivMass_mul_derivationEnergyAt_succ_le (hQ : G.IsProperLaw Q) (k : ℕ) (R : V) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m (k + 1) τ ≤
      ∑ p, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ∑ S, (G.mult R p S : ℝ≥0∞) *
        ∑' τ : G.Derivation S, derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m k τ := by
  rw [tsum_derivMass_mul_eq hQ _ (fun S τ => derivationEnergyAt Q γ m k τ) _ (fun _ => 0)
    fun p ch => by rw [derivationEnergyAt_succ_node, zero_add]]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ofReal_sq_mul_div_eq hQ, zero_mul, zero_add]
  gcongr
  exact tsum_prod_derivMass_mul_sum_le hQ p _

/-- The expected energy at the root. Here `Q` is a proper law. -/
lemma tsum_derivMass_mul_derivationEnergyAt_zero_le (hQ : G.IsProperLaw Q) (R : V) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m 0 τ ≤
      ∑ p, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ENNReal.ofReal (γ R p) := by
  rw [tsum_derivMass_mul_eq hQ _ (fun _ _ => 0) _ (fun p => ENNReal.ofReal (γ R p))
    fun p ch => by rw [derivationEnergyAt_zero_node, Finset.sum_const_zero, add_zero]]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ofReal_sq_mul_div_eq hQ]
  simp only [Finset.sum_const_zero, mul_zero, tsum_zero, add_zero]
  gcongr
  exact mul_le_of_le_one_right zero_le
    (Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (mass_le_one _ S))

/-- **The energy of a law dominates the expected energy of a derivation.** For every proper law
`Q`, at every start, at any charge and shares, the sum over the derivations of `Q(τ)` times the
energy of `τ` is at most the energy of `Q`. -/
theorem tsum_prob_mul_derivationEnergy_le_energy (hQ : G.IsProperLaw Q) (s : V) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * derivationEnergy Q γ m τ ≤
      G.energy Q γ m s := by
  have hpart : ∀ n : ℕ, ∀ R : V, ∑ k ∈ Finset.range n, ∑' τ : G.Derivation R,
      derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m k τ ≤ G.energy Q γ m R := by
    intro n
    induction n with
    | zero => intro R; simp
    | succ n ih =>
      intro R
      rw [Finset.sum_range_succ']
      calc _ ≤ (∑ k ∈ Finset.range n,
              ∑ p, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) *
                ∑ S, (G.mult R p S : ℝ≥0∞) * ∑' τ : G.Derivation S,
                  derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m k τ) +
            ∑ p, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ENNReal.ofReal (γ R p) :=
          add_le_add (Finset.sum_le_sum fun k _ =>
            tsum_derivMass_mul_derivationEnergyAt_succ_le hQ k R)
            (tsum_derivMass_mul_derivationEnergyAt_zero_le hQ R)
        _ = ∑ p, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * (ENNReal.ofReal (γ R p) +
              ∑ S, (G.mult R p S : ℝ≥0∞) * ∑ k ∈ Finset.range n, ∑' τ : G.Derivation S,
                derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m k τ) := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm, ← mul_add, add_comm]
          simp only [Finset.mul_sum]
        _ ≤ G.energyStep Q γ m (G.energy Q γ m) R := by
          unfold energyStep
          gcongr with p _ S _
          exact ih S
        _ = G.energy Q γ m R := congrFun energyStep_energy R
  have hsplit : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * derivationEnergy Q γ m τ =
      ∑' k, ∑' τ : G.Derivation s,
        derivMass (G.rowsLaw Q hQ) τ * derivationEnergyAt Q γ m k τ := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.tsum_mul_left, tsum_derivationEnergyAt, weight_rowsLaw]
  rw [hsplit]
  exact ENNReal.tsum_le_of_sum_range_le fun n => hpart n s

/-- The expected energy of a derivation solves the energy system at every rule from which the
derivations finish with probability one. Here `Q` is a proper law. -/
lemma tsum_derivMass_mul_derivationEnergy_eq_energyStep (hQ : G.IsProperLaw Q) {R : V}
    (hR : mass (G.rowsLaw Q hQ) R = 1) :
    ∑' τ : G.Derivation R, derivMass (G.rowsLaw Q hQ) τ * derivationEnergy Q γ m τ =
      G.energyStep Q γ m
        (fun S => ∑' τ : G.Derivation S,
          derivMass (G.rowsLaw Q hQ) τ * derivationEnergy Q γ m τ) R := by
  rw [tsum_derivMass_mul_eq hQ _ (fun S τ => derivationEnergy Q γ m τ) _ _
    derivationEnergy_node]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← ofReal_sq_mul_div_eq hQ]
  by_cases hp : Q R p = 0
  · simp [hp]
  have h1 : ∀ S, G.mult R p S ≠ 0 → mass (G.rowsLaw Q hQ) S = 1 := fun S hS =>
    mass_eq_one_of_production _ hR p (by
      rw [rowsLaw_productionLaw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne (hQ.1 R p) (Ne.symm hp)) hS
  rw [tsum_prod_derivMass_mul_sum_eq hQ p _ h1, Finset.prod_eq_one fun S _ => ?_, mul_one]
  by_cases hS : G.mult R p S = 0
  · rw [hS, pow_zero]
  · rw [h1 S hS, one_pow]

/-- **The energy of a law is the expected energy of a derivation**, at every start from which the
derivations of the proper law finish with probability one: the sum, over the derivations `τ` from
`s`, of `Q(τ)` times the sum over the nodes `u` of `τ` of `γ(p_u)` times the product along the path
from the root to `u` of `Q(p|R)·n_R/m_p`. No sign is asked of the charge or the shares. -/
theorem energy_eq_tsum_prob_mul_derivationEnergy (hQ : G.IsProperLaw Q) {s : V}
    (hs : finishProb Q s = 1) :
    G.energy Q γ m s =
      ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * derivationEnergy Q γ m τ := by
  classical
  refine le_antisymm ?_ (tsum_prob_mul_derivationEnergy_le_energy hQ s)
  set T : V → ℝ≥0∞ := fun S => ∑' τ : G.Derivation S,
    derivMass (G.rowsLaw Q hQ) τ * derivationEnergy Q γ m τ with hT
  set e : V → ℝ≥0∞ := fun R => if mass (G.rowsLaw Q hQ) R = 1 then T R else ⊤ with he
  have hstep : G.energyStep Q γ m e ≤ e := by
    intro R
    by_cases hR : mass (G.rowsLaw Q hQ) R = 1
    · have heR : e R = T R := if_pos hR
      rw [heR, hT]
      simp only
      rw [tsum_derivMass_mul_derivationEnergy_eq_energyStep hQ hR]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : Q R p = 0
      · simp [hp]
      gcongr _ * (_ + ?_)
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · have h1 : mass (G.rowsLaw Q hQ) S = 1 := mass_eq_one_of_production _ hR p (by
          rw [rowsLaw_productionLaw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact lt_of_le_of_ne (hQ.1 R p) (Ne.symm hp)) hS
        have heS : e S = T S := if_pos h1
        rw [heS]
    · have heR : e R = ⊤ := if_neg hR
      rw [heR]; exact le_top
  have h := energy_le_of_energyStep_le hstep s
  have hes : e s = T s := if_pos (by rw [← finishProb_eq_mass, hs])
  rw [hes] at h
  refine h.trans (le_of_eq (tsum_congr fun τ => ?_))
  rw [weight_rowsLaw]

/-- **The expectation form holds only where the derivations finish.** At a positive charge and
positive unnormalised shares, where the energy of a proper law at `s` is finite, the energy is the
sum over the derivations from `s` of `Q(τ)` times the energy of `τ` iff the derivations from `s`
finish with probability one. -/
theorem energy_eq_tsum_iff_finishProb_eq_one (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hQ : G.IsProperLaw Q) {s : V} (hfin : G.energy Q γ m s ≠ ⊤) :
    G.energy Q γ m s =
        ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * derivationEnergy Q γ m τ ↔
      finishProb Q s = 1 := by
  refine ⟨fun h => ?_, energy_eq_tsum_prob_mul_derivationEnergy hQ⟩
  have hn : (0 : ℝ) < G.n s := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero s)
  set T : V → ℝ≥0∞ := fun S => ∑' τ : G.Derivation S,
    derivMass (G.rowsLaw Q hQ) τ * derivationEnergy Q γ m τ with hT
  have hTle : ∀ S, T S ≤ G.energy Q γ m S := fun S =>
    (le_of_eq (tsum_congr fun τ => by rw [weight_rowsLaw])).trans
      (tsum_prob_mul_derivationEnergy_le_energy hQ S)
  set a : G.Production s → ℝ≥0∞ := fun p => ENNReal.ofReal (Q s p ^ 2 * (G.n s : ℝ) / m s p)
    with ha
  set f : G.Production s → ℝ≥0∞ := fun p => a p * (ENNReal.ofReal (γ s p) *
      ∏ S, mass (G.rowsLaw Q hQ) S ^ G.mult s p S + ∑ S, (G.mult s p S : ℝ≥0∞) * T S) with hf
  set g : G.Production s → ℝ≥0∞ := fun p => a p * (ENNReal.ofReal (γ s p) +
      ∑ S, (G.mult s p S : ℝ≥0∞) * G.energy Q γ m S) with hg
  have hprod : ∀ p : G.Production s, ∏ S, mass (G.rowsLaw Q hQ) S ^ G.mult s p S ≤ 1 := fun p =>
    Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (mass_le_one _ S)
  have hfg : ∀ p, f p ≤ g p := fun p => by
    simp only [hf, hg]
    gcongr with S
    · exact mul_le_of_le_one_right zero_le (hprod p)
    · exact hTle S
  have hgsum : ∑ p, g p = G.energy Q γ m s := congrFun energyStep_energy s
  have hTf : T s ≤ ∑ p, f p := by
    simp only [hT]
    rw [tsum_derivMass_mul_eq hQ _ (fun S τ => derivationEnergy Q γ m τ) _ _
      derivationEnergy_node]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [hf, ha]
    rw [ofReal_sq_mul_div_eq hQ]
    gcongr
    exact tsum_prod_derivMass_mul_sum_le hQ p _
  have hTs : T s = G.energy Q γ m s := by
    rw [h]
    exact tsum_congr fun τ => by rw [weight_rowsLaw]
  have hsum : ∑ p, f p = ∑ p, g p :=
    le_antisymm (Finset.sum_le_sum fun p _ => hfg p) (hgsum.trans hTs.symm ▸ hTf)
  have hgtop : ∀ p, g p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top (hgsum ▸ hfin) (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ p))
  have hterm : ∀ p, Q s p ≠ 0 → ∏ S, mass (G.rowsLaw Q hQ) S ^ G.mult s p S = 1 := by
    intro p hp
    by_contra hne
    have hlt := lt_of_le_of_ne (hprod p) hne
    have hapos : a p ≠ 0 := by
      simp only [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos (mul_pos (pow_pos (lt_of_le_of_ne (hQ.1 s p) (Ne.symm hp)) 2) hn) (hm s p)
    have hbr : ENNReal.ofReal (γ s p) + ∑ S, (G.mult s p S : ℝ≥0∞) * G.energy Q γ m S ≠ ⊤ :=
      fun hb => hgtop p (by simp only [hg]; rw [hb, ENNReal.mul_top hapos])
    have hstrict : f p < g p := by
      simp only [hf, hg]
      refine ENNReal.mul_lt_mul_right hapos ENNReal.ofReal_ne_top ?_
      refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ ?_
      · exact ne_top_of_le_ne_top hbr (le_add_left (Finset.sum_le_sum fun S _ => by
          gcongr; exact hTle S))
      · calc _ < ENNReal.ofReal (γ s p) * 1 := ENNReal.mul_lt_mul_right
              (by simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hγ s p)
              ENNReal.ofReal_ne_top hlt
          _ = _ := mul_one _
      · exact Finset.sum_le_sum fun S _ => by gcongr; exact hTle S
    exact hstrict.ne (eq_of_sum_eq_of_le Finset.univ f g (fun p _ => hfg p) (fun p _ => hgtop p)
      hsum p (Finset.mem_univ p))
  classical
  rw [finishProb_eq_mass hQ, mass_recursion]
  calc _ = ∑ p, (G.rowsLaw Q hQ).productionLaw s p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : Q s p = 0
        · rw [rowsLaw_productionLaw_apply, hp]; simp
        · rw [hterm p hp, mul_one]
    _ = 1 := by
        rw [← tsum_fintype (L := .unconditional _)]
        exact ((G.rowsLaw Q hQ).productionLaw s).tsum_coe

/-- **The energy of a subcritical law is an integral.** For a proper subcritical law, the energy
at every start is the integral of the energy of a derivation against the derivation law. -/
theorem energy_eq_lintegral_derivationEnergy [DecidableEq V] (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.energy Q γ m s = ∫⁻ τ, derivationEnergy Q γ m τ ∂G.derivationMeasure Q hQ s := by
  have hs : finishProb Q s = 1 := by
    rw [finishProb_eq_mass hQ]
    exact mass_rowsLaw_eq_one_of_realRadius_lt_one hQ
      ((Matrix.realRadius_lt_one_iff _).2 hsub) s
  rw [energy_eq_tsum_prob_mul_derivationEnergy hQ hs, MeasureTheory.lintegral_countable']
  exact tsum_congr fun τ => by
    rw [RootConditioning.derivationMeasure_singleton G hQ hsub, mul_comm]

/-- **The energy of a derivation is its bill**, at nonnegative rows, charge and shares. -/
theorem derivationEnergy_eq_ofReal_bill (hQ : ∀ R p, 0 ≤ Q R p) (hγ : ∀ R p, 0 ≤ γ R p)
    (hm : ∀ R p, 0 ≤ m R p) {R : V} (τ : G.Derivation R) :
    0 ≤ bill Q γ m τ ∧ derivationEnergy Q γ m τ = ENNReal.ofReal (bill Q γ m τ) := by
  induction τ with
  | node p ch ih =>
    rename_i R
    have hu : 0 ≤ useRatio Q m R p := by unfold useRatio; have := hQ R p; have := hm R p; positivity
    have hs : 0 ≤ ∑ c : Σ S : V, Fin (G.mult R p S), bill Q γ m (ch c.1 c.2) :=
      Finset.sum_nonneg fun c _ => (ih c.1 c.2).1
    rw [derivationEnergy_node, bill]
    refine ⟨mul_nonneg hu (add_nonneg (hγ R p) hs), ?_⟩
    rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_add (hγ R p) hs,
      ENNReal.ofReal_sum_of_nonneg fun c _ => (ih c.1 c.2).1]
    congr 2
    exact Finset.sum_congr rfl fun c _ => (ih c.1 c.2).2

/-- **The finished derivations carry the energy only where finishing has probability one**. At a
positive charge and positive unnormalised shares, where the energy of a proper law at `s` is finite,
the sum over the derivations from `s` of `Q(τ)` times the bill of `τ` is the energy exactly when the
derivations from `s` finish with probability one. -/
theorem energy_eq_tsum_prob_mul_bill_iff (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hQ : G.IsProperLaw Q) {s : V} (hfin : G.energy Q γ m s ≠ ⊤) :
    G.energy Q γ m s =
        ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * ENNReal.ofReal (bill Q γ m τ) ↔
      LawVisitation.finishProb Q s = 1 := by
  rw [← energy_eq_tsum_iff_finishProb_eq_one hγ hm hQ hfin]
  simp only [(derivationEnergy_eq_ofReal_bill hQ.1 (fun R p => (hγ R p).le)
    (fun R p => (hm R p).le) _).2]

end Skeleton

end PricedGrammars
