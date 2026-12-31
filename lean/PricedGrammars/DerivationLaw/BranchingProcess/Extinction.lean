/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.Topology.PiTsum

/-!
# Extinction within finitely many generations

The truncated extinction mass `truncMass L n R` — the probability that the
population started at `R` has died out within `n` generations — its two
elementary bounds, and the almost-sure termination it delivers under
subcriticality.

## Main definitions

* `truncMass` — extinction within `n` generations, by an ordinary recursion
  on `n`.
* `IsSubcritical` — subcriticality in the form the extinction argument
  consumes: the expected generation-`n` population dies away.
* `height` — the height of a complete derivation.
* `massAt` — the total weight of the complete derivations from `R` of height at
  most `n`.
* `derivPMF` — **the law of a complete derivation**: under subcriticality the weight
  function is a genuine probability mass function.

## Main results

* `truncMass_le_one`, `truncMass_le_mass` — for every offspring law, extinction within `n`
  generations is at most one, and never exceeds the total extinction mass `mass L R`.
* `one_le_truncMass_add` — for every offspring law, the shortfall of `truncMass L n R` below
  one is at most the expected generation-`n` count of individuals.
* `one_le_mass` — **extinction is certain, lower bound**: under `IsSubcritical L`
  the total extinction mass is at least one.
* `mass_le_one` — the upper bound `mass L R ≤ 1`, for every offspring law (no
  subcriticality), read off the tree total by exhausting complete derivations by height.
* `truncMass_eq_massAt` — the recursion `truncMass` equals the height-truncated tree total
  `massAt`, for every offspring law.
* `mass_eq_one` — **extinction is certain**: under `IsSubcritical L` the complete derivations
  from `R` carry total weight exactly one; `derivPMF` packages this as a `PMF`.
* `tsum_derivation`, `tsum_derivation_offspring` — one-level
  unfoldings of a sum over complete derivations (multiplicative and general forms).
* `Skeleton.sum_le_tsum_of_le_node` — a sum over the derivations from a rule
  dominates a node-wise lower bound summed through one level.

## Modeling decisions

* The offspring law `L` is an arbitrary input `ProperLaw`; `L.productionLaw R p` is its
  probability of production `p` at `R`, and `derivMass L w` is the product of the production weights
  along a complete derivation `w`.
* Masses live in `ℝ≥0∞`; the estimates are stated additively (`1 ≤ a + b`) to avoid
  truncated subtraction.
* `IsSubcritical L` is defined as the convergence to `0` of the expected generation-`n` count of
  individuals (`(Mⁿ ·ᵥ 𝟙) R → 0` for every `R`, `M` the mean matrix and `𝟙` the all-ones vector),
  the form the extinction argument uses; it is not phrased as a spectral-radius condition.
* `truncMass` is defined by an ordinary recursion on `n` rather than as a sum over a tree
  type, so its bounds are plain inductions; `truncMass_eq_massAt` identifies it with the
  height-truncated tree total.
* The upper bound `mass ≤ 1` is read off the tree total directly, by exhausting complete derivations
  by height, which is what `height` and `massAt` are for; it is not derived from the
  fixed-point equation.

## Scope

* Almost-sure termination (`mass_eq_one`, `derivPMF`) is proved under `IsSubcritical L`
  only; critical and supercritical laws are not treated, and no converse is proved here.
* No rate of convergence of `truncMass` to `1` is stated beyond the bound by the expected
  population at depth `n`.
* The equivalence of `IsSubcritical` with a spectral-radius condition on the mean matrix is
  not proved in this file.

## Tags

branching process, extinction, almost-sure termination, subcriticality,
complete derivation
-/

@[expose] public section

open scoped ENNReal Matrix Topology
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- The offspring weights sum to one. -/
lemma sum_productionLaw (L : ProperLaw G) {R : V} :
    ∑ p : G.Production R, L.productionLaw R p = 1 := by
  have : ∀ p : G.Production R, L.productionLaw R p = L.productionLaw R p := by
    intro p; rfl
  have h1 : ∑' p : G.Production R, (L.productionLaw R) p = 1 := (L.productionLaw R).tsum_coe
  rw [tsum_fintype] at h1
  rw [Finset.sum_congr rfl fun p _ => this p]
  exact h1

/-- **Extinction within `n` generations.** `truncMass L n R` is the total
weight of the complete derivations from `R` of height at most `n`, computed by the
obvious recursion rather than as a sum over trees. -/
noncomputable def truncMass (L : ProperLaw G) : ℕ → V → ℝ≥0∞
  | 0, _ => 0
  | n + 1, R =>
      ∑ p : G.Production R,
        L.productionLaw R p * ∏ S : V, (truncMass L n S) ^ (G.mult R p S)

omit [DecidableEq V] in
/-- The extinction mass within `0` generations is `0`. -/
lemma truncMass_zero (L : ProperLaw G) (R : V) :
    truncMass L 0 R = 0 := rfl

omit [DecidableEq V] in
/-- The horizon-`(n+1)` extinction mass is the one-step recursion over
the productions applied to the horizon-`n` masses. -/
lemma truncMass_succ (L : ProperLaw G) {R : V}
    (n : ℕ) :
    truncMass L (n + 1) R = ∑ p : G.Production R,
      L.productionLaw R p * ∏ S : V, (truncMass L n S) ^ (G.mult R p S) := by
  simp [truncMass]

omit [DecidableEq V] in
/-- Extinction within `n` generations is a probability. -/
lemma truncMass_le_one (L : ProperLaw G) (n : ℕ) (R : V) :
    truncMass L n R ≤ 1 := by
  induction n generalizing R with
  | zero => rw [truncMass_zero]; exact zero_le_one
  | succ n ih =>
      rw [truncMass_succ L]
      calc ∑ p : G.Production R, L.productionLaw R p * ∏ S : V, (truncMass L n S) ^ (G.mult R p S)
          ≤ ∑ p : G.Production R, L.productionLaw R p * 1 := by
            refine Finset.sum_le_sum fun p _ => ?_
            exact mul_le_mul' le_rfl (Finset.prod_le_one' fun S _ =>
              pow_le_one' (ih S) _)
        _ = 1 := by simpa using sum_productionLaw L

omit [DecidableEq V] in
/-- Dying out within `n` generations is at most dying out. -/
lemma truncMass_le_mass (L : ProperLaw G) (n : ℕ) (R : V) :
    truncMass L n R ≤ mass L R := by
  induction n generalizing R with
  | zero =>
      rw [truncMass_zero]; exact bot_le
  | succ n ih =>
      rw [truncMass_succ L, mass_recursion L]
      refine Finset.sum_le_sum fun p _ => ?_
      exact mul_le_mul' le_rfl
        (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (ih S) _)

/-- One step of the mean matrix against a vector, resolved into the production
distribution and the offspring multiplicities. -/
lemma pow_succ_mulVec_apply (L : ProperLaw G) {R : V}
    (n : ℕ) (u : V → ℝ≥0∞) :
    ((lawMeanMatrix L ^ (n + 1)) *ᵥ u) R
      = ∑ p : G.Production R, L.productionLaw R p *
          ∑ S : V, (G.mult R p S : ℝ≥0∞) * ((lawMeanMatrix L ^ n) *ᵥ u) S := by
  rw [pow_succ' (lawMeanMatrix L) n, ← Matrix.mulVec_mulVec]
  have hrow : ((lawMeanMatrix L) *ᵥ ((lawMeanMatrix L ^ n) *ᵥ u)) R
      = ∑ S : V, lawMeanMatrix L R S * ((lawMeanMatrix L ^ n) *ᵥ u) S := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow]
  calc ∑ S : V, lawMeanMatrix L R S * ((lawMeanMatrix L ^ n) *ᵥ u) S
      = ∑ S : V, (∑ p : G.Production R, L.productionLaw R p * (G.mult R p S : ℝ≥0∞))
          * ((lawMeanMatrix L ^ n) *ᵥ u) S :=
        Finset.sum_congr rfl fun S _ => by rw [lawMeanMatrix_apply L S]
    _ = ∑ S : V, ∑ p : G.Production R, (L.productionLaw R p * (G.mult R p S : ℝ≥0∞))
          * ((lawMeanMatrix L ^ n) *ᵥ u) S :=
        Finset.sum_congr rfl fun S _ => Finset.sum_mul _ _ _
    _ = ∑ p : G.Production R, ∑ S : V, (L.productionLaw R p * (G.mult R p S : ℝ≥0∞))
          * ((lawMeanMatrix L ^ n) *ᵥ u) S := Finset.sum_comm
    _ = ∑ p : G.Production R, L.productionLaw R p *
          ∑ S : V, (G.mult R p S : ℝ≥0∞) * ((lawMeanMatrix L ^ n) *ᵥ u) S :=
        Finset.sum_congr rfl fun p _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring

/-- **The extinction estimate.** Failing to die out within `n` generations is dominated by the
expected generation-`n` population: the shortfall of `truncMass` below one is at most `(Mⁿ ·ᵥ 𝟙)`,
where `M` is the mean matrix and `𝟙` is the all-ones vector.

Stated additively to avoid truncated subtraction in `ℝ≥0∞`. -/
theorem one_le_truncMass_add (L : ProperLaw G) (n : ℕ) (R : V) :
    1 ≤ truncMass L n R + ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) R := by
  induction n generalizing R with
  | zero =>
      rw [truncMass_zero, pow_zero, Matrix.one_mulVec]
      simp
  | succ n ih =>
      rw [truncMass_succ L, pow_succ_mulVec_apply L n]
      have hcomb :
          (∑ p : G.Production R, L.productionLaw R p *
              ∏ S : V, (truncMass L n S) ^ (G.mult R p S))
            + ∑ p : G.Production R, L.productionLaw R p *
              ∑ S : V, (G.mult R p S : ℝ≥0∞)
                * ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) S
          = ∑ p : G.Production R, L.productionLaw R p *
              ((∏ S : V, (truncMass L n S) ^ (G.mult R p S))
                + ∑ S : V, (G.mult R p S : ℝ≥0∞)
                    * ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) S) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => (mul_add _ _ _).symm
      rw [hcomb]
      calc (1 : ℝ≥0∞) = ∑ p : G.Production R, L.productionLaw R p * 1 := by
            simpa using (sum_productionLaw L).symm
        _ ≤ _ := Finset.sum_le_sum fun p _ =>
            mul_le_mul' le_rfl
              (ENNReal.one_le_prod_pow_add_sum _ _ _ (truncMass_le_one L n) ih)

/-- Subcriticality, in the form the extinction argument consumes: the expected
generation-`n` population dies away. -/
def IsSubcritical (L : ProperLaw G) : Prop :=
  ∀ R, Filter.Tendsto
    (fun n => ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) R) Filter.atTop (𝓝 0)

/-- **Extinction is certain, lower bound.** Under subcriticality the total
extinction mass is at least one. -/
theorem one_le_mass (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) :
    1 ≤ mass L R := by
  have hle : ∀ n : ℕ,
      (1 : ℝ≥0∞) ≤ mass L R + ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) R := fun n =>
    le_trans (one_le_truncMass_add L n R)
      (add_le_add (truncMass_le_mass L n R) le_rfl)
  have hlim : Filter.Tendsto
      (fun n => mass L R + ((lawMeanMatrix L ^ n) *ᵥ (fun _ => (1 : ℝ≥0∞))) R)
      Filter.atTop (𝓝 (mass L R)) := by
    simpa using (tendsto_const_nhds (x := mass L R) (f := Filter.atTop)).add (hsub R)
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hle)

/-! ### The upper bound

`mass` never exceeds one. The bound is read off the tree total directly, by
exhausting complete derivations by height, not derived from the fixed-point equation. -/

/-- The height of a complete derivation. -/
def height : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch =>
      1 + Finset.univ.sup fun c : Σ S : V, Fin (G.mult R p S) => height (ch c.1 c.2)

omit [DecidableEq V] in
/-- Unfolding lemma for the height of a node: one more than the largest child
height. -/
lemma height_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    height (.node p ch)
      = 1 + Finset.univ.sup fun c : Σ S : V, Fin (G.mult R p S) =>
          height (ch c.1 c.2) := rfl

omit [DecidableEq V] in
/-- A node has height at most `n + 1` exactly when every child has height at most
`n`. -/
lemma height_node_le_succ {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (n : ℕ) :
    height (.node p ch) ≤ n + 1
      ↔ ∀ c : Σ S : V, Fin (G.mult R p S), height (ch c.1 c.2) ≤ n := by
  rw [height_node, Nat.add_comm 1, Nat.add_le_add_iff_right, Finset.sup_le_iff]
  simp

omit [DecidableEq V] in
/-- A node has positive height. -/
lemma height_node_ne_zero {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    ¬ height (.node p ch) ≤ 0 := by
  rw [height_node]; omega

omit [DecidableEq V] in
/-- One-step unfolding of a sum over complete derivations, for any
weight function that factors multiplicatively over the offspring. `mass_recursion`
is the instance `f = g = derivMass L`. -/
lemma tsum_derivation {R : V}
    (f : G.Derivation R → ℝ≥0∞) (g : ∀ S : V, G.Derivation S → ℝ≥0∞)
    (a : G.Production R → ℝ≥0∞)
    (hf : ∀ (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S),
      f (.node p ch)
        = a p * ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (ch c.1 c.2)) :
    ∑' w : G.Derivation R, f w
      = ∑ p : G.Production R,
          a p * ∏ S : V, (∑' w : G.Derivation S, g S w) ^ (G.mult R p S) := by
  classical
  rw [← (derivationEquiv R).symm.tsum_eq f]
  rw [ENNReal.tsum_sigma
        (fun p ch => f ((derivationEquiv R).symm ⟨p, ch⟩)), tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S), f (.node p ch))
    = a p * ∏ S : V, (∑' w : G.Derivation S, g S w) ^ (G.mult R p S)
  simp only [hf]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.piCurry
      (fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S)).tsum_eq
        (fun ch => ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (ch c.1 c.2))]
  have hcurry : ∀ c : (∀ x : (Σ i : V, Fin (G.mult R p i)), G.Derivation x.fst),
      (∏ c1 : Σ S : V, Fin (G.mult R p S), g c1.1
          ((Equiv.piCurry fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S)
            c c1.fst c1.snd))
        = ∏ c1 : Σ S : V, Fin (G.mult R p S), g c1.1 (c c1) :=
    fun c => Finset.prod_congr rfl fun c1 _ => by cases c1; rfl
  simp only [hcurry]
  rw [ENNReal.tsum_pi_prod
      (β := fun c : Σ S : V, Fin (G.mult R p S) => G.Derivation c.1)
      (fun c w => g c.1 w)]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun S _ => by simp

omit [DecidableEq V] in
/-- **One-level unfolding of a bare sum over derivations.** For a summand `F` whose value at a
node is an arbitrary function `Φ p` of the production and of the offspring (indexed by the sigma
type of the references with multiplicity), the sum over the complete derivations from the rule is
the sum over productions of the sum over offspring tuples. The multiplicative form
`tsum_derivation` collapses the offspring sum into a product over referenced rules,
which a summand graded by the total size of the offspring does not permit. -/
theorem tsum_derivation_offspring {R : V}
    (F : G.Derivation R → ℝ≥0∞)
    (Φ : ∀ p : G.Production R, (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst) → ℝ≥0∞)
    (hF : ∀ (p : G.Production R) (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U),
      F (.node p ch) = Φ p fun x => ch x.1 x.2) :
    (∑' w : G.Derivation R, F w)
      = ∑ p : G.Production R,
          ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst), Φ p c := by
  classical
  rw [← (derivationEquiv R).symm.tsum_eq F,
    ENNReal.tsum_sigma (fun p ch => F ((derivationEquiv R).symm ⟨p, ch⟩)), tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (∑' ch : (∀ T, Fin (G.mult R p T) → G.Derivation T), F (.node p ch)) = _
  rw [← (Equiv.piCurry fun (T : V) (_ : Fin (G.mult R p T)) => G.Derivation T).tsum_eq
      fun ch => F (.node p ch)]
  refine tsum_congr fun c => ?_
  rw [hF]
  exact congrArg (Φ p) (funext fun x => by cases x; rfl)

/-- The total weight of the complete derivations from `R` of height at most `n`. -/
noncomputable def massAt (L : ProperLaw G) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, if height w ≤ n then derivMass L w else 0

omit [DecidableEq V] in
/-- No derivation has height `0`, so the total weight at height at most `0` is zero. -/
lemma massAt_zero (L : ProperLaw G) {R : V} :
    massAt L 0 R = 0 := by
  have hz : ∀ w : G.Derivation R, (if height w ≤ 0 then derivMass L w else 0)
      = (0 : ℝ≥0∞) := by
    intro w
    cases w with
    | node p ch => exact if_neg (height_node_ne_zero p ch)
  rw [massAt, tsum_congr hz, tsum_zero]

omit [DecidableEq V] in
/-- The height-`(n+1)` mass obeys the same one-step recursion as
`truncMass`. -/
lemma massAt_succ (L : ProperLaw G) {R : V}
    (n : ℕ) :
    massAt L (n + 1) R
      = ∑ p : G.Production R,
          L.productionLaw R p * ∏ S : V, (massAt L n S) ^ (G.mult R p S) := by
  refine tsum_derivation _
    (fun S w => if height w ≤ n then derivMass L w else 0) _ ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), height (ch c.1 c.2) ≤ n
  · rw [if_pos ((height_node_le_succ p ch n).mpr H)]
    rw [show derivMass L (.node p ch)
        = L.productionLaw R p
          * ∏ c : Σ S : V, Fin (G.mult R p S), derivMass L (ch c.1 c.2) from rfl]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => (if_pos (H c)).symm)
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((height_node_le_succ p ch n).mp hle c)]
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]

omit [DecidableEq V] in
/-- The derivations of bounded height carry total weight at most one. -/
lemma massAt_le_one (L : ProperLaw G) (n : ℕ) (R : V) : massAt L n R ≤ 1 := by
  induction n generalizing R with
  | zero =>
      rw [massAt_zero L]; exact zero_le
  | succ n ih =>
      rw [massAt_succ L]
      calc ∑ p : G.Production R,
            L.productionLaw R p * ∏ S : V, (massAt L n S) ^ (G.mult R p S)
          ≤ ∑ p : G.Production R, L.productionLaw R p * 1 :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul' le_rfl
                (Finset.prod_le_one' fun S _ => pow_le_one' (ih S) _)
        _ = 1 := by simpa using sum_productionLaw L

omit [DecidableEq V] in
/-- **The two truncated masses are one object.** `truncMass` (the explicit
recursion on the height) and `massAt` (the height-truncated sum over complete
derivations) satisfy the identical recursion with the identical base case, so they
agree at every height. Either name may be used; `massAt` is the one that
connects to `mass` by exhaustion. -/
theorem truncMass_eq_massAt (L : ProperLaw G) (n : ℕ) (R : V) :
    truncMass L n R = massAt L n R := by
  induction n generalizing R with
  | zero =>
      rw [truncMass_zero, massAt_zero L]
  | succ n ih =>
      rw [truncMass_succ L, massAt_succ L]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun S _ => by rw [ih S]

omit [DecidableEq V] in
/-- **The total weight of all complete derivations is at most one.** -/
theorem mass_le_one (L : ProperLaw G) (R : V) : mass L R ≤ 1 := by
  classical
  rw [mass, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ w ∈ s, derivMass L w
      = ∑ w ∈ s, (if height w ≤ s.sup height then derivMass L w else 0) :=
        Finset.sum_congr rfl fun w hw => (if_pos (Finset.le_sup hw)).symm
    _ ≤ massAt L (s.sup height) R := ENNReal.sum_le_tsum s
    _ ≤ 1 := massAt_le_one L _ R

/-! ### Almost-sure termination -/

/-- **Extinction is certain.** Under subcriticality the complete derivations from `R`
carry total weight exactly one — the population dies out almost surely. -/
theorem mass_eq_one (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) :
    mass L R = 1 :=
  le_antisymm (mass_le_one L R) (one_le_mass L hsub R)

/-- **The law of a complete derivation.** Under subcriticality the weight function is
a genuine probability mass function on the complete derivations from `R`. -/
noncomputable def derivPMF (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) :
    PMF (G.Derivation R) :=
  ⟨fun w => derivMass L w, by
    have h : HasSum (fun w : G.Derivation R => derivMass L w) (mass L R) :=
      ENNReal.summable.hasSum
    rwa [mass_eq_one L hsub R] at h⟩

/-- The derivation law assigns each complete derivation its weight. Here `L` is subcritical. -/
@[simp] lemma derivPMF_apply (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (w : G.Derivation R) : derivPMF L hsub R w = derivMass L w := rfl

end PricedGrammars.DerivationLaw

namespace PricedGrammars.SingleReferenceStrata

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- Root split of a sum over the complete derivations from a rule. -/
lemma tsum_derivation_eq_sum {R : V} (f : G.Derivation R → ℝ≥0∞) :
    ∑' w : G.Derivation R, f w
      = ∑ p : G.Production R, ∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
          f (.node p ch) := by
  classical
  rw [← (DerivationLaw.derivationEquiv R).symm.tsum_eq f]
  rw [ENNReal.tsum_sigma
        (fun p ch => f ((DerivationLaw.derivationEquiv R).symm ⟨p, ch⟩)), tsum_fintype]
  rfl

end PricedGrammars.SingleReferenceStrata

namespace PricedGrammars.Skeleton

open MeasureTheory Filter in
open scoped BigOperators in
/-- **A lower bound on a sum over derivations through one level.** If at every node the summand
dominates a finite sum of node-multiplicative terms, the sum over the derivations from a
rule dominates the sum of those terms with every child factor summed over its
derivations. -/
theorem sum_le_tsum_of_le_node {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V}
    (f : G.Derivation R → ENNReal) {ι : G.Production R → Type*} [(p : G.Production R) → Fintype (ι
        p)]
    (A : (p : G.Production R) → ι p → ENNReal)
    (g : (p : G.Production R) → ι p → (o : (S : V) × Fin (G.mult R p S)) → G.Derivation o.fst
        → ENNReal)
    (hf : ∀ (p : G.Production R) (ch : (S : V) → Fin (G.mult R p S) → G.Derivation S),
      ∑ i, A p i * ∏ o, g p i o (ch o.fst o.snd) ≤
        f (PricedGrammars.Skeleton.Derivation.node p ch)) :
    ∑ p, ∑ i, A p i * ∏ o, ∑' (w : G.Derivation o.fst), g p i o w ≤
      ∑' (τ : G.Derivation R), f τ :=
    by
  rw [DerivationLaw.tsum_derivation_offspring f
    (fun p c => f (.node p fun S i => c ⟨S, i⟩)) (fun p ch => rfl)]
  refine Finset.sum_le_sum fun p _ => ?_
  calc ∑ i, A p i * ∏ o, ∑' w, g p i o w
      = ∑' c : (∀ o : Σ S, Fin (G.mult R p S), G.Derivation o.1),
          ∑ i, A p i * ∏ o, g p i o (c o) := by
        rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod (fun o w => g p i o w)]
    _ ≤ _ := ENNReal.tsum_le_tsum fun c => hf p (fun S i => c ⟨S, i⟩)

end PricedGrammars.Skeleton
