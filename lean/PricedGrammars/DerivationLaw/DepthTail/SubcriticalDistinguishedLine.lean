/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalLimitVectors
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalNearRoot
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The distinguished line of the limit near the root, at critical height zero

At a rule of critical height zero the start of a derivation, given that it finishes and has a node
at depth `n`, converges in law along the residue classes of `n`. The limit is the tree with a
distinguished line, the line forgotten. The vectors that steer the line change with the residue of
the depth that is left: from a rule `R` with `k + 1` generations left before the cut the line goes
through the production `p` to a reference to `S` with probability `Q_fin(p|R) κ^{r + k}_S / (σ
κ^{r + k + 1}_R)`, `Q_fin` the rows conditioned on finishing; off the line the productions are drawn
by `Q_fin`. The line stays at the rules with the own rate and the own height of its root.

## Main definitions

* `PricedGrammars.Skeleton.CutDerivation.lineProbAlong` — the probability of a cut derivation with
  its line, for a vector that depends on the number of generations left.

## Main results

* `PricedGrammars.Skeleton.CutDerivation.lineProbAlong_eq` — it telescopes along the line.
* `PricedGrammars.Skeleton.sum_lineProbAlong_of_criticalHeight_eq_zero` — summed over the lines of a
  cut derivation it is the limit of the conditioned law.
* `PricedGrammars.Skeleton.own_lineEnd_of_lineProbAlong_ne_zero` — where the line stays.

## Modeling decisions

* The vector with `k` generations left is `σ ^ k κ^{r + k}`, so that the mean matrix given finishing
  carries each to the next at the rules reached.
* The rows conditioned on finishing are `extinctionDualRows`; at a rule that never finishes they are
  zero.

## Scope

* Finite skeletons, every proper law, rules of critical height zero with a positive own rate, a cut
  at a fixed height. No law on infinite trees is stated.

## Tags

conditioned derivation, distinguished line, size-biased tree, subcritical, period
-/

@[expose] public section

open PricedGrammars.DepthTail Matrix MonotonePolySystem
open scoped Matrix

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace CutDerivation

variable [DecidableEq V]

/-- **The probability of a cut derivation with its distinguished line, for a vector that depends on
the generations left**: a node `R` on the line with `k + 1` generations before the cut draws the
production `p` and the child the line goes to, a reference to `S`, with probability
`Q(p|R) v_k(S) / v_{k+1}(R)`; the subtrees off the line have their probabilities under `Q`. The
quotient is zero where `v_{k+1}(R) = 0`. -/
noncomputable def lineProbAlong (Q : G.ProdFun) (v : ℕ → V → ℝ) :
    ∀ {k : ℕ} {R : V} (c : G.CutDerivation k R), Line c → ℝ
  | _, _, .pending, _ => 1
  | k + 1, R, .node p ch, ℓ => Q R p * (v k ℓ.1.1 / v (k + 1) R) *
      lineProbAlong Q v (ch ℓ.1.1 ℓ.1.2) ℓ.2 *
        ∏ c ∈ Finset.univ.erase ℓ.1, prob Q (ch c.1 c.2)

variable {Q : G.ProdFun} {v : ℕ → V → ℝ} {L : Set V}

omit [DecidableEq V] in
/-- Below a rule `R` where the vector `v_m` vanishes, `m` the height of the cut, `v_0` vanishes at
the ends of the lines of every cut derivation of positive probability. Here `Q ≥ 0`, the vectors
`v_k ≥ 0` satisfy `M_Q v_k = v_{k+1}` on a set of rules closed under references, and `R` lies in
that set. -/
theorem lineEnd_mul_prob_eq_zero_along (hQ : ∀ R p, 0 ≤ Q R p) (hv : ∀ k S, 0 ≤ v k S)
    (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ k, ∀ R ∈ L, (G.meanMatrix Q *ᵥ v k) R = v (k + 1) R) {m : ℕ} {R : V}
    (c : G.CutDerivation m R) (ℓ : Line c) (hR : R ∈ L) (h0 : v m R = 0) :
    v 0 (lineEnd c ℓ) * c.prob Q = 0 := by
  classical
  induction c with
  | @pending R => exact mul_eq_zero_of_left h0 _
  | @node m R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change v 0 (lineEnd (ch c.1 c.2) ℓ) *
      (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) = 0
    rcases (hQ R p).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, mul_zero]
    · have hM := meanMatrix_pos_of_pos_of_mult_ne_zero (hQ _) hp (Fin.pos c.2).ne'
      have hsum := (hvL m R hR).trans h0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => mul_nonneg
        ((G.offspringSystem Q hQ).meanMatrix_nonneg R T) (hv m T)).1 hsum c.1 (Finset.mem_univ _)
      have h := ih c.1 c.2 ℓ (hL R hR _ hM.ne') ((mul_eq_zero.1 hterm).resolve_left hM.ne')
      rw [← Finset.mul_prod_erase Finset.univ
        (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
      linear_combination (Q R p * ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2)) * h

/-- **The probability of a cut derivation with its line telescopes.** Let the vectors `v_k ≥ 0`
satisfy `M_Q v_k = v_{k+1}` on a set of rules closed under references. At a root `R` in the set with
`v_m(R) > 0`, `m` the height of the cut, it is the value of `v_0` at the end of the line times the
probability of the cut derivation, over `v_m(R)`. Here `Q` is nonnegative. -/
theorem lineProbAlong_eq (hQ : ∀ R p, 0 ≤ Q R p) (hv : ∀ k S, 0 ≤ v k S)
    (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ k, ∀ R ∈ L, (G.meanMatrix Q *ᵥ v k) R = v (k + 1) R) {m : ℕ} {R : V}
    (c : G.CutDerivation m R) (ℓ : Line c) (hR : R ∈ L) (h0 : 0 < v m R) :
    lineProbAlong Q v c ℓ = v 0 (lineEnd c ℓ) * c.prob Q / v m R := by
  induction c with
  | @pending R =>
    change (1 : ℝ) = v 0 R * 1 / v 0 R
    rw [mul_one, div_self h0.ne']
  | @node m R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change Q R p * (v m c.1 / v (m + 1) R) * lineProbAlong Q v (ch c.1 c.2) ℓ *
      ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2) =
        v 0 (lineEnd (ch c.1 c.2) ℓ) *
          (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) / v (m + 1) R
    rw [← Finset.mul_prod_erase Finset.univ
      (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
    rcases (hQ R p).eq_or_lt with hp | hp
    · rw [← hp]
      simp
    · have hcL := hL R hR _ (meanMatrix_pos_of_pos_of_mult_ne_zero (hQ _) hp (Fin.pos c.2).ne').ne'
      rcases (hv m c.1).eq_or_lt with hc | hc
      · have h := lineEnd_mul_prob_eq_zero_along hQ hv hL hvL (ch c.1 c.2) ℓ hcL hc.symm
        rw [← hc, zero_div, mul_zero, zero_mul, zero_mul]
        symm
        rw [div_eq_zero_iff]
        left
        linear_combination (Q R p * ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2)) * h
      · rw [ih c.1 c.2 ℓ hcL hc]
        have h1 := h0.ne'
        have h2 := hc.ne'
        field_simp

end CutDerivation

variable [DecidableEq V] {Q : G.ProdFun} {R : V} {H : ℕ} {κ : ℕ → V → ℝ}
  (hQ : G.IsProperLaw Q) (hR : G.criticalHeight Q R = 0)
  (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R) (hH : 0 < H)
  (hP : IsPeriodMultiple ((ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)⁻¹ •
    reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R) H)
  (hκ : IsResidueTailFamily (G.finishingSystem Q hQ) R H 0 κ)

include hQ hR hσ hH hP hκ

/-- The probability of a cut derivation with its line, at the rows conditioned on finishing and the
vectors `σ ^ k κ^{r + k}`, `k` the number of generations left: the value of `κ^r` at the end of the
line times the probability of the cut derivation under these rows, over `σ ^ m κ^{r + m}_R`, `m` the
height of the cut. Here `Q` is a proper law, `R` has critical height zero and positive own rate `σ`
given finishing, `H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that `R`
reaches, and `κ^r` is the family of limit vectors at the start `0` of the system of the finite
derivations. -/
theorem lineProbAlong_extinctionDualRows (r : ℕ) {m : ℕ} (c : G.CutDerivation m R)
    (ℓ : CutDerivation.Line c) :
    CutDerivation.lineProbAlong (G.extinctionDualRows Q) (fun k S =>
        ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k * κ (r + k) S) c ℓ =
      κ r (CutDerivation.lineEnd c ℓ) * c.prob (G.extinctionDualRows Q) /
        (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R) := by
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have hM := meanMatrix_finishingSystem hQ
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  have hmul := fun r S => hκ.mulVec_apply hF (by rwa [hM]) (by rwa [hM]) hH r (S := S)
  rw [hM] at hmul
  have h := CutDerivation.lineProbAlong_eq (v := fun k S =>
      ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k * κ (r + k) S)
    (L := {S | S ∈ (G.meanMatrix (G.extinctionDualRows Q)).reachFinset R})
    (extinctionDualRows_nonneg hQ) (fun k S => mul_nonneg (pow_nonneg hσ.le k)
      (hκ.nonneg hF (fun _ => le_rfl) (fun _ => zero_le_one) _ S))
    (fun S hS T hT => mem_reachFinset_of_pow_pos hM0 hS (n := 1) (by
      rw [pow_one]; exact (hM0 S T).lt_of_ne' hT)) (fun k S hS => ?_) c ℓ
    (Matrix.self_mem_reachFinset _ R)
    (mul_pos (pow_pos hσ m) (hκ.pos_self hF (by rwa [hM]) (by rwa [hM]) hH (by rwa [hM]) _))
  · simpa only [pow_zero, one_mul, Nat.add_zero] using h
  · have e : (fun S => ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k * κ (r + k) S) =
        ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k • κ (r + k) := rfl
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hmul _ S hS, pow_succ, mul_assoc,
      Nat.add_assoc]

/-- **The limit near the root is a tree with a distinguished line, the line forgotten**, at a rule
`R` of critical height zero, at every proper law `Q`. Over the lines of a cut derivation `c` of
height `m`, the products of the steps `Q_fin(p|R') κ^{r + k}_S / (σ κ^{r + k + 1}_{R'})` along the
line, `k + 1` the generations left, and of the probabilities under `Q_fin` off the line, `Q_fin` the
rows conditioned on finishing, sum to `Q(c) Π_S q_S ^ j_S / q_R` times
`⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`, `j` the number of labels of `c` at the cut by rule: the limit in
`tendsto_cond_cutAtHeight_of_criticalHeight_eq_zero`. Here `σ`, the own rate of `R` given finishing,
is positive, `q` are the finishing probabilities, `H ≥ 1` is a common multiple of the periods of the
classes of radius `σ` that `R` reaches, and `κ^r` is the family of limit vectors at the start `0` of
the system of the finite derivations. -/
theorem sum_lineProbAlong_of_criticalHeight_eq_zero (r : ℕ) {m : ℕ} (c : G.CutDerivation m R) :
    ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProbAlong (G.extinctionDualRows Q) (fun k S =>
        ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k * κ (r + k) S) c ℓ =
      c.prob Q * (∏ S, G.extinctionVector Q S ^ c.bottomCensus S) / G.extinctionVector Q R *
        (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ r) /
          (ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ m * κ (r + m) R)) := by
  have hq := extinctionVector_pos_of_ownRate_pos hQ hσ
  rw [Finset.sum_congr rfl fun ℓ _ => lineProbAlong_extinctionDualRows hQ hR hσ hH hP hκ r c ℓ,
    ← Finset.sum_div, ← Finset.sum_mul, CutDerivation.sum_lineEnd,
    ← CutDerivation.prob_extinctionDualRows_mul hQ c, mul_div_cancel_right₀ _ hq.ne']
  ring

/-- **The distinguished line stays at the rules with the own rate and the own height of its root**:
a line of nonzero probability ends at such a rule. Here `Q` is a proper law, `R` has critical height
zero and positive own rate `σ` given finishing, `H ≥ 1` is a common multiple of the periods of the
classes of radius `σ` that `R` reaches, and `κ^r` are the limit vectors at the start `0` of the
system of the finite derivations. The line is drawn with the rows conditioned on finishing and the
vectors `σ ^ k κ^{r + k}`, `k` the number of generations left. -/
theorem own_lineEnd_of_lineProbAlong_ne_zero (r : ℕ) {m : ℕ} (c : G.CutDerivation m R)
    (ℓ : CutDerivation.Line c)
    (h : CutDerivation.lineProbAlong (G.extinctionDualRows Q) (fun k S =>
      ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k * κ (r + k) S) c ℓ ≠ 0) :
    ownRate (G.meanMatrix (G.extinctionDualRows Q)) (CutDerivation.lineEnd c ℓ) =
        ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ∧
      ownHeight (G.meanMatrix (G.extinctionDualRows Q)) (CutDerivation.lineEnd c ℓ) =
        ownHeight (G.meanMatrix (G.extinctionDualRows Q)) R := by
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have hM := meanMatrix_finishingSystem hQ
  rw [lineProbAlong_extinctionDualRows hQ hR hσ hH hP hκ] at h
  have h1 : 0 < κ r (CutDerivation.lineEnd c ℓ) :=
    (hκ.nonneg hF (fun _ => le_rfl) (fun _ => zero_le_one) r _).lt_of_ne fun h0 => h (by
      rw [← h0, zero_mul, zero_div])
  have h2 := (hκ.pos_iff hF (by rwa [hM]) (by rwa [hM]) hH (by rwa [hM]) r _).1 h1
  rw [hM] at h2
  exact h2.2

end PricedGrammars.Skeleton
