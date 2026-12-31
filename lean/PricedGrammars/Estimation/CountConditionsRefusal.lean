/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Convex.Farkas
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.DrawnUsesFlow

/-!
# Refusal certificates for count conditions

At an admissible grammar with start `s`, on either arm, no share vector has expected uses meeting
count conditions exactly when a refusal certificate `(ζ, π)` exists: nonnegative multipliers on the
conditions and potentials on rules whose reduced cost
`r(p) = Σ_i ζ_i·a_i(p) + π(R) − Σ_S c_p(S)·π(S)` is nonnegative at every production, with value
`Σ_i ζ_i·a_{i,0} + π(s)` negative, or nonpositive with a strictly positive reduced cost somewhere.
The share vectors meeting the conditions correspond to the strictly positive flows from `s` meeting
them, and the certificate is the theorem of the alternative for that linear system.

## Main results

* `Skeleton.sum_mul_sum_mult_eq` — for any vector `N`, the potentials summed over the references
  counted by `N` are the potentials against its counted inflow;
  `Skeleton.sum_refusalReducedCost_mul` — along a vector conserving flow with root mass `𝟙_s`,
  `Σ_p r(p)·N(p) = Σ_i ζ_i·Σ_p a_i(p)·N(p) + π(s)`;
* `Skeleton.not_exists_pos_flow_of_isRefusalCertificate` — a certificate excludes every
  strictly positive flow from `s` meeting the conditions;
* `Skeleton.exists_refusal_of_not_exists_on_family` — the theorem of the alternative on a family `F`
  of productions (any skeleton): if no vector positive on `F` and zero off it conserves flow from
  `s` and meets the conditions, nonnegative multipliers and potentials exist with reduced cost
  nonnegative on `F` and value negative, or at most zero with a positive reduced cost on `F`;
* `Skeleton.exists_isRefusalCertificate_of_not_exists` — if there is no such flow, a
  certificate exists (on any skeleton): the family of all productions;
* `Skeleton.exists_isShareVector_meets_iff` — at an admissible grammar, on either arm, a share
  vector meeting the conditions exists exactly when such a flow exists;
* `Skeleton.countConditions_refusal_theory` — at an admissible grammar, on either arm, no
  share vector meets the conditions exactly when a refusal certificate exists.

## Modeling decisions

* The certificate is the `Skeleton.IsRefusalCertificate`, reading the references
  `c_p(S)` of the grammar itself.
* The completeness direction applies Farkas' lemma
  (`LinearMap.exists_nonneg_eq_sum_of_forall_nonneg`) to the homogenised system in the counts, a
  root scale and a slack variable, with the counts bounded below by the slack on the family and
  equal to zero off it; the multipliers of the flow balance become the potentials (with a sign
  change). It is proved once, on a family; the certificate on the whole grammar is its case at
  the family of all productions.

## Scope

The certificate characterises the absence of a share vector (a strictly positive flow) meeting the
conditions; it says nothing about closed share vectors with zero entries. A flow with zero entries
may meet conditions that no share vector meets (`CountConditionsTrap.refusalVec_meets` and
`CountConditionsTrap.refusal_not_meetsCountConditions_drawnUses`). No uniqueness of certificates is
claimed and no algorithm for one is given.

## Tags

refusal certificate, theorem of the alternative, Motzkin transposition, count conditions, flow
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Potentials against counted inflow.** For any vector `N` on productions and potentials `π` on
rules, `Σ_R Σ_p N(p)·Σ_S c_p(S)·π(S) = Σ_S π(S)·(inflow of N at S)`. -/
theorem sum_mul_sum_mult_eq (N : G.ProdFun) (π : V → ℝ) :
    ∑ R, ∑ p : G.Production R, N R p * ∑ S, (G.mult R p S : ℝ) * π S =
      ∑ S, π S * G.countInflow N S := by
  simp only [countInflow_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun q _ => by ring

/-- **The reduced cost along a flow.** For a vector `N` conserving flow with root mass `𝟙_s`,
`Σ_p r(p)·N(p) = Σ_i ζ_i·Σ_p a_i(p)·N(p) + π(s)`. -/
theorem sum_refusalReducedCost_mul [DecidableEq V] {s : V} {N : G.ProdFun}
    (hN : G.ConservesFlow N (Pi.single s 1)) {k : ℕ} (a : Fin k → G.ProdFun) (ζ : Fin k → ℝ)
    (π : V → ℝ) :
    ∑ R, ∑ p : G.Production R, G.refusalReducedCost a ζ π R p * N R p =
      ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * N R p + π s := by
  have h1 : ∑ R, ∑ p : G.Production R, G.refusalReducedCost a ζ π R p * N R p =
      ∑ R, ∑ p : G.Production R, (∑ i, ζ i * a i R p) * N R p + ∑ R, π R * G.ruleMass N R -
        ∑ R, ∑ p : G.Production R, N R p * ∑ S, (G.mult R p S : ℝ) * π S := by
    have e : ∀ R (p : G.Production R), G.refusalReducedCost a ζ π R p * N R p =
        (∑ i, ζ i * a i R p) * N R p + π R * N R p -
          N R p * ∑ S, (G.mult R p S : ℝ) * π S := fun R p => by
      rw [refusalReducedCost_apply]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ruleMass_apply, Finset.mul_sum]
  have h2 : ∑ R, ∑ p : G.Production R, (∑ i, ζ i * a i R p) * N R p =
      ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * N R p := by
    symm
    calc ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * N R p
        = ∑ i, ∑ R, ∑ p : G.Production R, ζ i * (a i R p * N R p) := by
          simp only [Finset.mul_sum]
      _ = ∑ R, ∑ i, ∑ p : G.Production R, ζ i * (a i R p * N R p) := Finset.sum_comm
      _ = ∑ R, ∑ p : G.Production R, ∑ i, ζ i * (a i R p * N R p) :=
          Finset.sum_congr rfl fun R _ => Finset.sum_comm
      _ = ∑ R, ∑ p : G.Production R, (∑ i, ζ i * a i R p) * N R p := by
          simp only [Finset.sum_mul, mul_assoc]
  rw [h1, h2, sum_mul_sum_mult_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  have : ∀ R, π R * G.ruleMass N R - π R * G.countInflow N R =
      π R * (Pi.single s (1 : ℝ) : V → ℝ) R := fun R => by
    rw [← mul_sub, hN.balance R, add_sub_cancel_right]
  simp only [this, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **A certificate refuses.** If a refusal certificate exists for count conditions from the start
`s`, no vector strictly positive at every production conserves flow with root mass `𝟙_s` and meets
the conditions. -/
theorem not_exists_pos_flow_of_isRefusalCertificate [DecidableEq V] {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {ζ : Fin k → ℝ} {π : V → ℝ}
    (hcert : G.IsRefusalCertificate a abar s ζ π) :
    ¬ ∃ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1) ∧
      G.MeetsCountConditions a abar N := by
  rintro ⟨N, hpos, hflow, hmeet⟩
  obtain ⟨hζ, hr, hval⟩ := hcert
  have hsum := sum_refusalReducedCost_mul hflow a ζ π
  have hle : ∑ i, ζ i * ∑ R, ∑ p : G.Production R, a i R p * N R p + π s ≤ refusalValue abar ζ π s
      := by
    rw [refusalValue_eq]
    exact add_le_add_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmeet i)
      (hζ i)) _
  have hnn : 0 ≤ ∑ R, ∑ p : G.Production R, G.refusalReducedCost a ζ π R p * N R p :=
    Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => mul_nonneg (hr R p) (hpos R p).le
  rcases hval with hneg | ⟨hle0, R₀, p₀, hpos₀⟩
  · linarith
  · have hgt : 0 < ∑ R, ∑ p : G.Production R, G.refusalReducedCost a ζ π R p * N R p :=
      Finset.sum_pos' (fun R _ => Finset.sum_nonneg fun p _ => mul_nonneg (hr R p) (hpos R p).le)
        ⟨R₀, Finset.mem_univ _, Finset.sum_pos' (fun p _ => mul_nonneg (hr R₀ p) (hpos R₀ p).le)
          ⟨p₀, Finset.mem_univ _, mul_pos hpos₀ (hpos R₀ p₀)⟩⟩
    linarith

/-- **No slack without a flow on the family.** Let `F` be a family of productions, `s` a rule and
`(a_i, a_{i,0})` (`i < k`) count conditions, and suppose no vector positive at every production of
`F` and zero off it conserves flow with root mass `𝟙_s` and meets the conditions. Let `N` be a real
vector on the productions and `t`, `lam` real numbers with `t ≤ lam`. If `N` is at least `t` on
`F`, vanishes off `F`, balances with root mass `lam·𝟙_s` and meets the conditions with their bounds
scaled by `lam`, then `t ≤ 0`. -/
theorem nonpos_of_balance_on_family_of_not_exists [DecidableEq V] {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ} {s : V} {F : ∀ R, Finset (G.Production R)}
    (hno : ¬ ∃ N : G.ProdFun, (∀ R (p : G.Production R), p ∈ F R → 0 < N R p) ∧
      (∀ R (p : G.Production R), p ∉ F R → N R p = 0) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N)
    {N : G.ProdFun} {lam t : ℝ} (hNp : ∀ R (p : G.Production R), p ∈ F R → t ≤ N R p)
    (hNz : ∀ R (p : G.Production R), p ∉ F R → N R p = 0) (hlam : t ≤ lam)
    (hbal : ∀ R, G.ruleMass N R = lam * (Pi.single s (1 : ℝ) : V → ℝ) R + G.countInflow N R)
    (hcond : ∀ i, ∑ R, ∑ p : G.Production R, a i R p * N R p ≤ lam * abar i) : t ≤ 0 := by
  by_contra hneg
  have ht : 0 < t := not_le.1 hneg
  have hlampos : 0 < lam := ht.trans_le hlam
  have hNn : ∀ R (p : G.Production R), 0 ≤ N R p := fun R p => by
    by_cases hp : p ∈ F R
    · exact ht.le.trans (hNp R p hp)
    · exact (hNz R p hp).ge
  have hflow : G.ConservesFlow N (lam • (Pi.single s (1 : ℝ) : V → ℝ)) :=
    ⟨hNn, fun R => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hlampos.le (by rw [Pi.single_apply]; split_ifs <;> norm_num),
      fun R => by rw [hbal R, Pi.smul_apply, smul_eq_mul]⟩
  have hflow' := hflow.const_mul (inv_pos.2 hlampos).le
  rw [smul_smul, inv_mul_cancel₀ hlampos.ne', one_smul] at hflow'
  refine hno ⟨fun R p => lam⁻¹ * N R p, fun R p hp =>
    mul_pos (inv_pos.2 hlampos) (ht.trans_le (hNp R p hp)), fun R p hp => by
      simp only [hNz R p hp, mul_zero], hflow', fun i => ?_⟩
  have e : ∑ R, ∑ p : G.Production R, a i R p * (lam⁻¹ * N R p) =
      lam⁻¹ * ∑ R, ∑ p : G.Production R, a i R p * N R p := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
  rw [e, inv_mul_le_iff₀ hlampos]
  exact hcond i

/-- **The multiplier pairing, regrouped by coordinates.** Let `N`, `zP`, `zN`, `ε`, `δ` be real
functions on the productions, `y` a real function on the rules, `zC` real numbers indexed by the
count conditions `(a_i, a_{i,0})` (`i < k`), `s` a rule and `zL`, `lam`, `t` real numbers. Pair `zP`
with the constraints `ε·N − δ·t`, `zN` with `N`, `zL` with `lam − t`, `y` with the balance of `N`
with root mass `lam·𝟙_s` at each rule, and `zC` with the slacks `lam·a_{i,0} − a_i·N`. The sum of
these pairings has coefficient `zP·ε + zN + y(R) − Σ_S c_p(S)·y(S) − Σ_i zC_i·a_i(p)` at each
`N(p|R)`, `c_p(S)` the number of references to `S` in `p`, coefficient
`zL − y(s) + Σ_i zC_i·a_{i,0}` at `lam`, and coefficient `Σ_R Σ_p zP·δ + zL` at `−t`. -/
private theorem sum_multiplier_mul_constraint_eq [DecidableEq V] {k : ℕ}
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (s : V) (zP zN ε δ : G.ProdFun) (zL : ℝ)
    (y : V → ℝ) (zC : Fin k → ℝ) (N : G.ProdFun) (lam t : ℝ) :
    ∑ R, ∑ p : G.Production R, zP R p * (ε R p * N R p - δ R p * t) +
        ∑ R, ∑ p : G.Production R, zN R p * N R p + zL * (lam - t) +
        ∑ R, y R * (G.ruleMass N R - G.countInflow N R -
          lam * (Pi.single s (1 : ℝ) : V → ℝ) R) +
        ∑ i, zC i * (lam * abar i - ∑ R, ∑ p : G.Production R, a i R p * N R p) =
      ∑ R, ∑ p : G.Production R, N R p * (zP R p * ε R p + zN R p + y R -
          ∑ S, (G.mult R p S : ℝ) * y S - ∑ i, zC i * a i R p) +
        lam * (zL - y s + ∑ i, zC i * abar i) -
        t * (∑ R, ∑ p : G.Production R, zP R p * δ R p + zL) := by
  have h1 : ∑ R, ∑ p : G.Production R, zP R p * (ε R p * N R p - δ R p * t) +
        ∑ R, ∑ p : G.Production R, zN R p * N R p =
      ∑ R, ∑ p : G.Production R, N R p * (zP R p * ε R p + zN R p) -
        t * ∑ R, ∑ p : G.Production R, zP R p * δ R p := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
  have h2 : ∑ R, y R * (G.ruleMass N R - G.countInflow N R -
        lam * (Pi.single s (1 : ℝ) : V → ℝ) R) =
      ∑ R, ∑ p : G.Production R, N R p * y R -
        ∑ R, ∑ p : G.Production R, N R p * ∑ S, (G.mult R p S : ℝ) * y S - lam * y s := by
    rw [sum_mul_sum_mult_eq]
    have e3 : ∑ R, y R * (lam * (Pi.single s (1 : ℝ) : V → ℝ) R) = lam * y s := by
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    have e4 : ∑ R, ∑ p : G.Production R, N R p * y R = ∑ R, y R * G.ruleMass N R := by
      simp only [ruleMass_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
    rw [e4, ← e3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun R _ => by ring
  have h3 : ∑ i, zC i * (lam * abar i - ∑ R, ∑ p : G.Production R, a i R p * N R p) =
      lam * ∑ i, zC i * abar i -
        ∑ R, ∑ p : G.Production R, N R p * ∑ i, zC i * a i R p := by
    have e5 : ∑ R, ∑ p : G.Production R, N R p * ∑ i, zC i * a i R p =
        ∑ i, zC i * ∑ R, ∑ p : G.Production R, a i R p * N R p := by
      symm
      calc ∑ i, zC i * ∑ R, ∑ p : G.Production R, a i R p * N R p
          = ∑ i, ∑ R, ∑ p : G.Production R, N R p * (zC i * a i R p) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun R _ =>
              Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ R, ∑ i, ∑ p : G.Production R, N R p * (zC i * a i R p) := Finset.sum_comm
        _ = ∑ R, ∑ p : G.Production R, ∑ i, N R p * (zC i * a i R p) :=
            Finset.sum_congr rfl fun R _ => Finset.sum_comm
        _ = ∑ R, ∑ p : G.Production R, N R p * ∑ i, zC i * a i R p := by
            simp only [Finset.mul_sum]
    rw [e5, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ R, ∑ p : G.Production R, N R p * (zP R p * ε R p + zN R p + y R -
        ∑ S, (G.mult R p S : ℝ) * y S - ∑ i, zC i * a i R p) =
      ∑ R, ∑ p : G.Production R, N R p * (zP R p * ε R p + zN R p) +
        ∑ R, ∑ p : G.Production R, N R p * y R -
        ∑ R, ∑ p : G.Production R, N R p * ∑ S, (G.mult R p S : ℝ) * y S -
        ∑ R, ∑ p : G.Production R, N R p * ∑ i, zC i * a i R p := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
  rw [h1, h2, h3, h4]
  ring

/-- **The theorem of the alternative on a family of productions.** If no vector positive at every
production of the family `F` and zero off it conserves flow from the start `s` with root mass `𝟙_s`
and meets the count conditions, there are nonnegative multipliers `ζ` and real potentials `π` whose
reduced cost is nonnegative at every production of `F`, with value `Σ_i ζ_i a_{i,0} + π(s)`
negative, or at most zero with a positive reduced cost at some production of `F`. At the family of
all productions this is `Skeleton.exists_isRefusalCertificate_of_not_exists`. -/
theorem exists_refusal_of_not_exists_on_family [DecidableEq V] {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {s : V} {F : ∀ R, Finset (G.Production R)}
    (hno : ¬ ∃ N : G.ProdFun, (∀ R (p : G.Production R), p ∈ F R → 0 < N R p) ∧
      (∀ R (p : G.Production R), p ∉ F R → N R p = 0) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    ∃ (ζ : Fin k → ℝ) (π : V → ℝ), (∀ i, 0 ≤ ζ i) ∧
      (∀ R, ∀ p ∈ F R, 0 ≤ G.refusalReducedCost a ζ π R p) ∧
      (refusalValue abar ζ π s < 0 ∨
        (refusalValue abar ζ π s ≤ 0 ∧
          ∃ R, ∃ p ∈ F R, 0 < G.refusalReducedCost a ζ π R p)) := by
  classical
  -- the signs of the production constraints: `N ≥ t` on `F`, `N ≤ 0` off `F`
  let ε : (Σ R, G.Production R) → ℝ := fun x => if x.2 ∈ F x.1 then 1 else -1
  let δ : (Σ R, G.Production R) → ℝ := fun x => if x.2 ∈ F x.1 then 1 else 0
  -- the constraint functionals on (counts, root scale, slack)
  let bP : (Σ R, G.Production R) → (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun v => ε x * v.1 x.1 x.2 - δ x * v.2.2
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun c u => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let bN : (Σ R, G.Production R) → (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun v => v.1 x.1 x.2
      map_add' := fun u v => by simp only [Prod.fst_add, Pi.add_apply]
      map_smul' := fun c u => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let bL : (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.2.1 - v.2.2
      map_add' := fun u v => by simp only [Prod.snd_add, Prod.fst_add]; ring
      map_smul' := fun c u => by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
        ring }
  let bF : V → (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ := fun R =>
    { toFun := fun v => G.ruleMass v.1 R - G.countInflow v.1 R -
        v.2.1 * (Pi.single s (1 : ℝ) : V → ℝ) R
      map_add' := fun u v => by
        simp only [ruleMass_apply, countInflow_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Finset.sum_add_distrib, add_mul]
        ring
      map_smul' := fun c u => by
        simp only [ruleMass_apply, countInflow_apply, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring }
  let bC : Fin k → (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun v => v.2.1 * abar i - ∑ R, ∑ p : G.Production R, a i R p * v.1 R p
      map_add' := fun u v => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          add_mul]
        ring
      map_smul' := fun c u => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have e : ∑ R, ∑ p : G.Production R, a i R p * (c * u.1 R p) =
            c * ∑ R, ∑ p : G.Production R, a i R p * u.1 R p := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
        rw [e]
        ring }
  let f : (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => -v.2.2
      map_add' := fun u v => by simp only [Prod.snd_add]; ring
      map_smul' := fun c u => by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  let b : (Σ R, G.Production R) ⊕ ((Σ R, G.Production R) ⊕ (Unit ⊕ ((V ⊕ V) ⊕ Fin k))) →
      (G.ProdFun × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim bP (Sum.elim bN (Sum.elim (fun _ => bL) (Sum.elim (Sum.elim bF fun R => -bF R) bC)))
  have hfar : ∀ v, (∀ j, 0 ≤ b j v) → 0 ≤ f v := by
    intro v hv
    have hNn : ∀ R (p : G.Production R), 0 ≤ v.1 R p := fun R p => by
      have := hv (Sum.inr (Sum.inl ⟨R, p⟩))
      simpa only [b, bN, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk] using this
    have hNp : ∀ R (p : G.Production R), p ∈ F R → v.2.2 ≤ v.1 R p := fun R p hp => by
      have := hv (Sum.inl ⟨R, p⟩)
      simp only [b, bP, ε, δ, Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk, if_pos hp,
        one_mul] at this
      linarith
    have hNz : ∀ R (p : G.Production R), p ∉ F R → v.1 R p = 0 := fun R p hp => by
      have := hv (Sum.inl ⟨R, p⟩)
      simp only [b, bP, ε, δ, Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk, if_neg hp,
        zero_mul, sub_zero, neg_one_mul] at this
      linarith [hNn R p]
    have hlam : v.2.2 ≤ v.2.1 := by
      have := hv (Sum.inr (Sum.inr (Sum.inl ())))
      simp only [b, bL, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk] at this
      linarith
    have hbal : ∀ R, G.ruleMass v.1 R = v.2.1 * (Pi.single s (1 : ℝ) : V → ℝ) R +
        G.countInflow v.1 R := fun R => by
      have h1 := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl R)))))
      have h2 := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr R)))))
      simp only [b, bF, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.neg_apply] at h1 h2
      linarith
    have hcond : ∀ i, ∑ R, ∑ p : G.Production R, a i R p * v.1 R p ≤ v.2.1 * abar i := fun i => by
      have := hv (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
      simp only [b, bC, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk] at this
      linarith
    exact neg_nonneg.2 (nonpos_of_balance_on_family_of_not_exists hno hNp hNz hlam hbal hcond)
  obtain ⟨z, hz, hzf⟩ := LinearMap.exists_nonneg_eq_sum_of_forall_nonneg b f hfar
  set zP : (Σ R, G.Production R) → ℝ := fun x => z (Sum.inl x) with hzP
  set zN : (Σ R, G.Production R) → ℝ := fun x => z (Sum.inr (Sum.inl x)) with hzN
  set zL : ℝ := z (Sum.inr (Sum.inr (Sum.inl ()))) with hzL
  set y : V → ℝ := fun R => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl R))))) -
    z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr R))))) with hy
  set zC : Fin k → ℝ := fun i => z (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) with hzC
  -- the identity, constraint by constraint
  have hexp : ∀ v : G.ProdFun × ℝ × ℝ, -v.2.2 =
      ∑ R, ∑ p : G.Production R, zP ⟨R, p⟩ * (ε ⟨R, p⟩ * v.1 R p - δ ⟨R, p⟩ * v.2.2) +
        ∑ R, ∑ p : G.Production R, zN ⟨R, p⟩ * v.1 R p + zL * (v.2.1 - v.2.2) +
        ∑ R, y R * (G.ruleMass v.1 R - G.countInflow v.1 R -
          v.2.1 * (Pi.single s (1 : ℝ) : V → ℝ) R) +
        ∑ i, zC i * (v.2.1 * abar i - ∑ R, ∑ p : G.Production R, a i R p * v.1 R p) := by
    intro v
    have h := hzf v
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, b, f, bP, bN, bL, bF,
      bC, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply] at h
    have hyy : ∑ R, z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl R))))) *
          (G.ruleMass v.1 R - G.countInflow v.1 R - v.2.1 * (Pi.single s (1 : ℝ) : V → ℝ) R) +
        ∑ R, z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr R))))) *
          -(G.ruleMass v.1 R - G.countInflow v.1 R - v.2.1 * (Pi.single s (1 : ℝ) : V → ℝ) R) =
        ∑ R, y R * (G.ruleMass v.1 R - G.countInflow v.1 R -
          v.2.1 * (Pi.single s (1 : ℝ) : V → ℝ) R) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ => by simp only [hy]; ring
    rw [h, ← hyy]
    simp only [hzP, hzN, hzL, hzC]
    ring
  -- regrouping by coordinates
  set κ : G.ProdFun := fun R p => zP ⟨R, p⟩ * ε ⟨R, p⟩ + zN ⟨R, p⟩ + y R -
    ∑ S, (G.mult R p S : ℝ) * y S - ∑ i, zC i * a i R p with hκ
  set cL : ℝ := zL - y s + ∑ i, zC i * abar i with hcL
  set ct : ℝ := ∑ R, ∑ p : G.Production R, zP ⟨R, p⟩ * δ ⟨R, p⟩ + zL with hct
  have hreg : ∀ v : G.ProdFun × ℝ × ℝ,
      -v.2.2 = ∑ R, ∑ p : G.Production R, v.1 R p * κ R p + v.2.1 * cL - v.2.2 * ct := by
    intro v
    exact (hexp v).trans (sum_multiplier_mul_constraint_eq a abar s (fun R p => zP ⟨R, p⟩)
      (fun R p => zN ⟨R, p⟩) (fun R p => ε ⟨R, p⟩) (fun R p => δ ⟨R, p⟩) zL y zC v.1 v.2.1 v.2.2)
  -- reading the coordinates
  have hκ0 : ∀ R (p : G.Production R), κ R p = 0 := by
    have h := hreg (κ, 0, 0)
    simp only [zero_mul, add_zero, sub_zero, neg_zero] at h
    have hsq : ∀ R, ∑ p : G.Production R, κ R p * κ R p = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun R _ =>
        Finset.sum_nonneg fun p _ => mul_self_nonneg (κ R p)).1 h.symm
      exact fun R => this R (Finset.mem_univ R)
    intro R p
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      mul_self_nonneg (κ R q)).1 (hsq R) p (Finset.mem_univ p))
  have hcL0 : cL = 0 := by
    have h := hreg ((fun _ _ => 0), 1, 0)
    simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, sub_zero, neg_zero] at h
    exact h.symm
  have hct1 : ct = 1 := by
    have h := hreg ((fun _ _ => 0), 0, 1)
    simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, zero_sub] at h
    linarith
  -- the certificate
  have hr : ∀ R (p : G.Production R), G.refusalReducedCost a zC (fun R => -y R) R p =
      zP ⟨R, p⟩ * ε ⟨R, p⟩ + zN ⟨R, p⟩ := by
    intro R p
    have := hκ0 R p
    simp only [hκ] at this
    rw [refusalReducedCost_apply]
    have e : ∑ S, (G.mult R p S : ℝ) * -y S = -∑ S, (G.mult R p S : ℝ) * y S := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [e]
    linarith
  have hrF : ∀ R, ∀ p ∈ F R, G.refusalReducedCost a zC (fun R => -y R) R p =
      zP ⟨R, p⟩ + zN ⟨R, p⟩ := fun R p hp => by
    rw [hr R p]
    simp only [ε, if_pos hp, mul_one]
  have hval : refusalValue abar zC (fun R => -y R) s = -zL := by
    rw [refusalValue_eq]
    linarith [hcL0]
  refine ⟨zC, fun R => -y R, fun i => hz _, fun R p hp => (hrF R p hp).symm ▸
    add_nonneg (hz _) (hz _), ?_⟩
  rcases (hz (Sum.inr (Sum.inr (Sum.inl ())))).lt_or_eq with hpos | hzero
  · left
    rw [hval]
    linarith
  · right
    refine ⟨by rw [hval]; linarith, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have hle : ∑ R, ∑ p : G.Production R, zP ⟨R, p⟩ * δ ⟨R, p⟩ ≤ 0 := Finset.sum_nonpos
      fun R _ => Finset.sum_nonpos fun p _ => by
        by_cases hp : p ∈ F R
        · have h1 := hall R p hp
          rw [hrF R p hp] at h1
          have h2 : 0 ≤ zN ⟨R, p⟩ := hz _
          simp only [δ, if_pos hp, mul_one]
          linarith
        · simp only [δ, if_neg hp, mul_zero, le_refl]
    have hzL0 : zL = 0 := hzero.symm
    have : ct = ∑ R, ∑ p : G.Production R, zP ⟨R, p⟩ * δ ⟨R, p⟩ := by rw [hct, hzL0, add_zero]
    linarith

/-- **No flow, a certificate** (the theorem of the alternative). If no vector strictly positive at
every production conserves flow from the start `s` with root mass `𝟙_s` and meets the count
conditions, a refusal certificate exists: the theorem of the alternative on the family of all
productions. -/
theorem exists_isRefusalCertificate_of_not_exists [DecidableEq V] {s : V} {k : ℕ}
    {a : Fin k → G.ProdFun} {abar : Fin k → ℝ}
    (hno : ¬ ∃ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s 1) ∧ G.MeetsCountConditions a abar N) :
    ∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsRefusalCertificate a abar s ζ π := by
  obtain ⟨ζ, π, hζ, hr, hval⟩ := exists_refusal_of_not_exists_on_family (F := fun _ => Finset.univ)
    fun ⟨N, hpos, _, hflow, hmeet⟩ => hno ⟨N, fun R p => hpos R p (Finset.mem_univ p), hflow, hmeet⟩
  refine ⟨ζ, π, hζ, fun R p => hr R p (Finset.mem_univ p), hval.imp_right fun h => ?_⟩
  obtain ⟨R, p, -, hp⟩ := h.2
  exact ⟨h.1, R, p, hp⟩

/-- **Share vectors meeting the conditions are strictly positive flows meeting them.** At an
admissible grammar with start `s`, on either arm, some share vector has expected uses meeting count
conditions exactly when some vector strictly positive at every production conserves flow with root
mass `𝟙_s` and meets them. -/
theorem exists_isShareVector_meets_iff [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {k : ℕ} (a : Fin k → G.ProdFun)
    (abar : Fin k → ℝ) :
    (∃ m : G.ProdFun, G.IsShareVector m ∧ G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) ↔
      ∃ N : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1) ∧
        G.MeetsCountConditions a abar N := by
  refine ⟨fun ⟨m, hm, hmeet⟩ => ⟨_, drawnUses_pos hadm cut hm, conservesFlow_drawnUses hadm cut hm,
    hmeet⟩, fun ⟨N, hpos, hflow, hmeet⟩ => ?_⟩
  obtain ⟨hsv, hU⟩ := drawnUses_countSystemShares hadm cut isShareVector_equalShares hpos hflow
  refine ⟨_, hsv, ?_⟩
  rw [hU]
  exact hmeet

/-- **Refusal.** At an admissible grammar with start `s` and charge `γ`, on either arm, no
share vector has expected uses meeting count conditions exactly when a refusal certificate exists:
nonnegative multipliers `ζ` and potentials `π` with reduced cost nonnegative at every production
and value `Σ_i ζ_i·a_{i,0} + π(s)` negative, or nonpositive with a strictly positive reduced cost
somewhere. -/
theorem countConditions_refusal_theory [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (k : ℕ)
    (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) :
    (¬ ∃ m : G.ProdFun, G.IsShareVector m ∧
        G.MeetsCountConditions a abar (G.drawnUses cut γ m s)) ↔
      ∃ (ζ : Fin k → ℝ) (π : V → ℝ), G.IsRefusalCertificate a abar s ζ π := by
  rw [exists_isShareVector_meets_iff hadm cut a abar]
  exact ⟨exists_isRefusalCertificate_of_not_exists,
    fun ⟨_, _, h⟩ => not_exists_pos_flow_of_isRefusalCertificate h⟩

end Skeleton

end PricedGrammars
