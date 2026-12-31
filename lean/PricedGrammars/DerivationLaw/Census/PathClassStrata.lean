/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Pricing.ChargedDerivationClosedForm

/-!
# Stratum sums where every production carries at most one reference

A derivation from a rule is a finite tree whose nodes are applications of productions. Its SIZE is
its number of nodes, and the stratum sum at a real order collects the powered probabilities of the
derivations of a given size. This module computes those stratum sums, at a general row assignment,
on the rules a start reaches, under the single hypothesis that every production of every rule the
start reaches carries at most one reference occurrence.

Under that hypothesis a derivation is a chain: a production with one reference, then a derivation
from that reference, and so on until a production with no reference stops it. So a derivation of
size `n + 1` is one step followed by a derivation of size `n`, and the stratum sums obey the
one-step recursion whose closed form is the `n`-th power of the powered transfer matrix against
the EXIT WEIGHT — the total powered weight of the productions that carry no reference.

## Main definitions

* `SingleReferenceStrata.exitWeight` — the total powered weight of the productions of a rule that
  carry no reference.

The offspring it reads — `SingleReferenceStrata.nilOffspring` (a production with no reference) and
`SingleReferenceStrata.oneOffspring` (built from the single reference of a production that has one)
— are defined in `PricedGrammars.Skeleton.Derivations`.

## Main results

* `SingleReferenceStrata.strataSum_succ` — the one-step recursion of the stratum sums at a rule
  whose productions carry at most one reference.
* `SingleReferenceStrata.strataSum_succ_eq_mulVec` — the closed form: on the reach of a start the
  stratum sum of size `n + 1` is the `n`-th power of the powered transfer matrix against the exit
  weight.

## Modeling decisions

* **The hypothesis is read on the reach**, as `Condensation.IsPathClassFrom`: every production of
  every rule in the down-closure of the start carries at most one reference occurrence, counted
  with multiplicity. Rules outside the reach are unconstrained, because no derivation from the
  start ever uses one; the closed form is proved at every rule of the down-closure at once, by
  induction on the size, using that the down-closure is closed under references.
* **The order is nonnegative.** The powered weight of a product of probabilities splits into the
  product of the powered weights only for a nonnegative exponent, and that split is what turns the
  root of a derivation into a factor. The root split of a sum over the derivations from a rule is
  another module's lemma (`SingleReferenceStrata.tsum_derivation_eq_sum` of
  `PricedGrammars.DerivationLaw.BranchingProcess.Extinction`), used here.

## Scope

Nothing here computes a growth rate, a spectral radius or a pressure: the statements are exact
identities between the stratum sums and the powers of a matrix. The one-reference hypothesis is
not decoration — with two references the offspring of a production are a pair of derivations whose
sizes split, and the recursion above is simply false; no statement here covers that case. The
assignment is arbitrary beyond nonnegativity: it is not assumed to be a probability row, so the
identities hold for the powered weights of any nonnegative assignment.

## Tags

skeleton, derivation, stratum sum, transfer matrix, exit weight, reach
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace SingleReferenceStrata

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The exit weight** `b_β(R)`: the total `β`-powered weight of the productions of `R` that
carry no reference, the productions at which a derivation stops. -/
noncomputable def exitWeight (G : Skeleton V) (Q : G.ProdFun) (β : ℝ) (R : V) : ℝ :=
  ∑ p : G.Production R, if (∀ S, G.mult R p S = 0) then Q R p ^ β else 0

omit [DecidableEq V] in
/-- The exit weight is nonnegative. Here `Q` is nonnegative. -/
lemma exitWeight_nonneg {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (β : ℝ) (R : V) :
    0 ≤ exitWeight G Q β R :=
  Finset.sum_nonneg fun p _ => by
    by_cases hp : ∀ S, G.mult R p S = 0
    · simpa [hp] using Real.rpow_nonneg (hQ R p) β
    · simp [hp]

omit [DecidableEq V] in
/-- The exit weight read in `[0, ∞]`. Here `Q` is nonnegative and `0 ≤ β`. -/
lemma ofReal_exitWeight {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ}
    (hβ : 0 ≤ β) (R : V) :
    ENNReal.ofReal (exitWeight G Q β R)
      = ∑ p : G.Production R, if (∀ S, G.mult R p S = 0) then ENNReal.ofReal (Q R p) ^ β else 0
          := by
  rw [exitWeight, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : ∀ S, G.mult R p S = 0
    · simp [hp, ENNReal.ofReal_rpow_of_nonneg (hQ R p) hβ]
    · simp [hp]
  · intro p _
    by_cases hp : ∀ S, G.mult R p S = 0
    · simpa [hp] using Real.rpow_nonneg (hQ R p) β
    · simp [hp]

/-! ### The one-step recursion of the stratum sums -/

omit [DecidableEq V] in
/-- **The one-step recursion of the stratum sums** at a rule whose productions carry at most one
reference: a derivation of size `n + 1` is an exit production when `n = 0`, and otherwise a
production with one reference followed by a derivation of size `n` from it. Here `Q` is nonnegative
and `0 ≤ β`. -/
theorem strataSum_succ {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p)
    {β : ℝ} (hβ : 0 ≤ β) {R : V} (hpath : ∀ p : G.Production R, ∑ S, G.mult R p S ≤ 1) (n : ℕ) :
    G.strataSum Q R (n + 1) β
      = (if n = 0 then ENNReal.ofReal (exitWeight G Q β R) else 0)
        + ∑ S : V, ENNReal.ofReal (G.poweredMatrix Q β R S) * G.strataSum Q S n β := by
  classical
  have hterm : ∀ p : G.Production R,
      (∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
          (if DerivationLaw.nodeCount (Derivation.node p ch) = n + 1 then
            ENNReal.ofReal ((Derivation.node p ch).prob Q) ^ β else 0))
        = (if n = 0 then (if (∀ S, G.mult R p S = 0) then ENNReal.ofReal (Q R p) ^ β else 0)
            else 0)
          + ENNReal.ofReal (Q R p) ^ β * ∑ S : V, (G.mult R p S : ℝ≥0∞) * G.strataSum Q S n β := by
    intro p
    by_cases hp : ∀ S, G.mult R p S = 0
    · have hsub := offspring_subsingleton hp
      have hempty : IsEmpty (Σ S : V, Fin (G.mult R p S)) :=
        ⟨fun c => absurd c.2.isLt (by have := hp c.1; omega)⟩
      rw [tsum_eq_single (nilOffspring hp) fun b hb => absurd (Subsingleton.elim b _) hb]
      have hcount : DerivationLaw.nodeCount (Derivation.node p (nilOffspring hp)) = 1 := by
        rw [DerivationLaw.nodeCount_node]; simp
      have hprob : (Derivation.node p (nilOffspring hp)).prob Q = Q R p := by
        rw [Derivation.prob_node]; simp
      have hzero : ∀ S : V, (G.mult R p S : ℝ≥0∞) * G.strataSum Q S n β = 0 := by
        intro S; rw [hp S]; simp
      rw [hcount, hprob, if_pos hp, Finset.sum_congr rfl fun S _ => hzero S]
      simp only [Finset.sum_const_zero, mul_zero, add_zero]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨T, h1, h0⟩ := exists_single_ref (hpath p) hp
      have hcount : ∀ v : G.Derivation T,
          DerivationLaw.nodeCount (Derivation.node p (oneOffspring h0 v))
            = 1 + DerivationLaw.nodeCount v := by
        intro v
        rw [DerivationLaw.nodeCount_node,
          sum_oneOffspring h1 h0 (fun S i => DerivationLaw.nodeCount (oneOffspring h0 v S i)),
          oneOffspring_self]
      have hprob : ∀ v : G.Derivation T,
          (Derivation.node p (oneOffspring h0 v)).prob Q = Q R p * v.prob Q := by
        intro v
        rw [Derivation.prob_node,
          prod_oneOffspring h1 h0 (fun S i => Derivation.prob Q (oneOffspring h0 v S i)),
          oneOffspring_self]
      have hstep : ∀ v : G.Derivation T,
          (if DerivationLaw.nodeCount (Derivation.node p (oneOffspring h0 v)) = n + 1 then
              ENNReal.ofReal ((Derivation.node p (oneOffspring h0 v)).prob Q) ^ β else 0)
            = ENNReal.ofReal (Q R p) ^ β
              * (if DerivationLaw.nodeCount v = n then
                  ENNReal.ofReal (v.prob Q) ^ β else 0) := by
        intro v
        rw [hcount v, hprob v, ENNReal.ofReal_mul (hQ R p), ENNReal.mul_rpow_of_nonneg _ _ hβ]
        by_cases hv : DerivationLaw.nodeCount v = n
        · rw [if_pos (by omega), if_pos hv]
        · rw [if_neg (by omega), if_neg hv, mul_zero]
      have hone : ∑ S : V, (G.mult R p S : ℝ≥0∞) * G.strataSum Q S n β
          = G.strataSum Q T n β := by
        rw [Finset.sum_eq_single T (fun S _ hS => by rw [h0 S hS]; simp)
          (fun h => absurd (Finset.mem_univ T) h), h1]
        simp
      rw [← (Equiv.ofBijective _ (oneOffspring_bijective h1 h0)).tsum_eq]
      simp only [Equiv.ofBijective_apply]
      rw [tsum_congr hstep, ENNReal.tsum_mul_left, if_neg hp, hone, strataSum_eq]
      simp
  rw [strataSum_eq, tsum_derivation_eq_sum, Finset.sum_congr rfl fun p _ => hterm p,
    Finset.sum_add_distrib]
  congr 1
  · by_cases hn : n = 0
    · rw [if_pos hn, ofReal_exitWeight hQ hβ R]
      exact Finset.sum_congr rfl fun p _ => if_pos hn
    · rw [if_neg hn]
      exact (Finset.sum_congr rfl fun p _ => if_neg hn).trans Finset.sum_const_zero
  · have hdist : ∀ p : G.Production R,
        ENNReal.ofReal (Q R p) ^ β * ∑ S : V, (G.mult R p S : ℝ≥0∞) * G.strataSum Q S n β
          = ∑ S : V, ENNReal.ofReal (Q R p) ^ β * (G.mult R p S : ℝ≥0∞) * G.strataSum Q S n β := by
      intro p
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun p _ => hdist p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ofReal_poweredMatrix hQ hβ, Finset.sum_mul]

/-! ### The closed form of the stratum sums on the reach -/

/-- The powered transfer matrix carries no entry out of a down-closure. -/
lemma poweredMatrix_eq_zero_of_notMem {Q : G.ProdFun} {β : ℝ} {s R S : V}
    (hR : R ∈ Condensation.downClosure G s) (hS : S ∉ Condensation.downClosure G s) :
    G.poweredMatrix Q β R S = 0 := by
  rw [poweredMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hm : G.mult R p S = 0 := by
    by_contra hne
    exact hS ((Condensation.mem_downClosure G s S).2
      (Condensation.eq_or_reach_trans G ((Condensation.mem_downClosure G s R).1 hR)
        (Or.inr (Condensation.reach_of_mult_ne_zero G p hne))))
  rw [hm]
  simp

/-- **The stratum sums on the reach are the powers of the transfer matrix against the exit weight**,
at every rule of the down-closure of `s`, when every production there carries at most one reference.
Here `Q` is nonnegative and `0 ≤ β`. -/
theorem strataSum_succ_eq_mulVec {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (hβ : 0 ≤ β) {s : V}
    (hpath : Condensation.IsPathClassFrom G s) :
    ∀ (n : ℕ) {R : V}, R ∈ Condensation.downClosure G s →
      G.strataSum Q R (n + 1) β
        = ENNReal.ofReal ((G.poweredMatrix Q β ^ n *ᵥ exitWeight G Q β) R) := by
  have hMnn : ∀ R S : V, 0 ≤ G.poweredMatrix Q β R S := poweredMatrix_nonneg hQ β
  have hpown : ∀ (n : ℕ) (R : V), 0 ≤ (G.poweredMatrix Q β ^ n *ᵥ exitWeight G Q β) R := by
    intro n R
    exact Matrix.mulVec_nonneg (fun i j => Matrix.pow_apply_nonneg hMnn n i j)
      (fun j => exitWeight_nonneg hQ β j) R
  intro n
  induction n with
  | zero =>
    intro R hR
    rw [strataSum_succ hQ hβ (hpath R hR) 0, if_pos rfl]
    have hz : ∀ S : V, ENNReal.ofReal (G.poweredMatrix Q β R S) * G.strataSum Q S 0 β = 0 := by
      intro S; rw [strataSum_zero]; simp
    rw [Finset.sum_congr rfl fun S _ => hz S]
    simp
  | succ n ih =>
    intro R hR
    rw [strataSum_succ hQ hβ (hpath R hR) (n + 1), if_neg (Nat.succ_ne_zero n), zero_add]
    have hterm : ∀ S : V, ENNReal.ofReal (G.poweredMatrix Q β R S) * G.strataSum Q S (n + 1) β
        = ENNReal.ofReal (G.poweredMatrix Q β R S
            * (G.poweredMatrix Q β ^ n *ᵥ exitWeight G Q β) S) := by
      intro S
      by_cases hS : S ∈ Condensation.downClosure G s
      · rw [ih hS, ← ENNReal.ofReal_mul (hMnn R S)]
      · rw [poweredMatrix_eq_zero_of_notMem hR hS]; simp
    rw [Finset.sum_congr rfl fun S _ => hterm S,
      ← ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hMnn R S) (hpown n S)]
    congr 1
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl

end SingleReferenceStrata

end PricedGrammars
