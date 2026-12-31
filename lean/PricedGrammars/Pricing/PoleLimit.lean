/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PoleOrder
public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.Classical.NonnegMatrix.ResolventPole
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The near end of the share-scale path: the pole of the discounted expected charge

Let `Q` be a proper strictly positive law on a skeleton, `γ` a positive charge, `M_Q` the mean
matrix, `ρ = ρ(M_Q) > 0` and `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)⁻¹ d^γ_Q` the discounted expected charge
(`Skeleton.discountedExpectedCharge`), `d^γ_Q` the charge per node (`Skeleton.chargePerNode`). As
the share scale `𝔰` decreases to `ρ`, `Γ̄^{γ,𝔰}_Q(R)` blows up at a rate read off the condensation:
this module proves that `(𝔰 − ρ)^{ord(R)}·Γ̄^{γ,𝔰}_Q(R)` tends to the leading coefficient
`lc(R) > 0`, with the pole order `ord` and the leading coefficient `lc` of `Pricing/PoleOrder.lean`,
and reads the consequences for the read-off `m′(𝔰) = Skeleton.shareScaleReadOff γ 𝔰 Q`.

## Main results

* `Skeleton.leadingCoeff_pos_and_tendsto` — the order and the leading coefficient: at every rule
  `(𝔰 − ρ)^{ord(R)}·Γ̄^{γ,𝔰}_Q(R) → lc(R)` as `𝔰 ↓ ρ`, and `lc(R) > 0`.
* `Skeleton.exists_tendsto_pole` — at every rule some power `(𝔰 − ρ)^k·Γ̄^{γ,𝔰}_Q(R)` has a
  positive finite limit, with `k = 0` exactly when every reachable component has spectral radius
  below `ρ`.
* `Skeleton.tendsto_shareScaleReadOff_nhdsGT` — the production limit
  `m′(𝔰)_p → n_R Q(p|R) (Σ_{S : ord(S) = ord(R)} c_p(S) lc(S) + [ord(R) = 0]·γ(p)) / (ρ·lc(R))` at a
  production `p` of `R`, with `c_p(S)` the number of occurrences of `S` in `p` and `n_R` the number
  of productions of `R`; `Skeleton.exists_tendsto_shareScaleReadOff_nhdsGT` — the read-off converges
  at every production.
* `Skeleton.tendsto_shareScaleReadOff_sizeBiasedShares` — on a cyclic component of spectral
  radius `ρ` the read-off tends to the size-biased share vector `m^sb_C(Q)`, whatever the charge.
* `Skeleton.tendsto_nhdsGT_of_poleOrder_eq_zero` — where no component of radius `ρ` is reachable,
  the sub-skeleton reachable from `R` has radius below `ρ`, and `Γ̄^{γ,𝔰}_Q(R)` and the read-off
  tend to the discounted expected charge and the read-off at share scale `ρ` on that sub-skeleton.
* `Skeleton.tendsto_sub_smul_discountedExpectedCharge` — at an irreducible `M_Q` (proper `Q`, any
  charge): `(𝔰 − ρ)·Γ̄^{γ,𝔰}_Q → v ⟨u, d^γ_Q⟩ / ⟨u, v⟩` for strictly positive right and left
  eigenvectors `v`, `u` at `ρ`.
* `Skeleton.leadingCoeff_block_formulas` — the two block formulas of `lc`, written out.
* Steps: `Skeleton.block_eq_of_smul_eq` (the block equation of a component),
  `Skeleton.tendsto_leadingSource` (the leading source as a limit),
  `Skeleton.leadingSource_nonneg`, `Skeleton.exists_leadingSource_pos`,
  `Skeleton.exists_exit_of_reach`, `Skeleton.poleOrder_le_of_reach`,
  `Skeleton.isIrreducible_submatrix_meanMatrix`, `Skeleton.tendsto_of_radiusBracket_eq_zero`,
  `Skeleton.tendsto_of_radiusBracket_eq_one`, `Skeleton.meanMatrix_eq_zero_of_not_strictlyBelow`.

## Modeling decisions

* **`𝔰 ↓ ρ` is the filter `𝓝[>] ρ`** on the share scale; limits of vectors are in the product
  topology.
* **Induction up the condensation** (`Condensation.strictlyBelow_induction`): on the component `X`
  of `R`, the discounted expected charge solves the block system
  `𝔰·y − M_Q|_X y = d^γ_Q + Σ_{S strictly below R} M_Q(·, S)·y(S)`, whose right side, scaled by
  `(𝔰 − ρ)^{ord(R) − [X]}`, `[X]` the radius bracket (`Skeleton.radiusBracket`), tends to the
  leading source. Below the radius the block is inverted at `ρ`; at the radius the block, read on
  the subtype of `X`, is irreducible and its resolvent has a simple pole with the Perron projection
  as residue (`Matrix.IsIrreducible.tendsto_sub_smul_inv_smul_one_sub`).
* **The laws are inputs.** Everything is a reading of the law `Q` and the charge `γ` given as
  data; nothing installs or edits a law.

## Scope

* A positive charge, a proper strictly positive law and `ρ > 0` are assumed for
  the pole results (`ρ = 0` is treated in `Pricing/RadiusZeroLimit.lean`); the irreducible limit
  `Skeleton.tendsto_sub_smul_discountedExpectedCharge` needs only a proper law with an
  irreducible mean matrix and holds at every charge.
* Productivity of the skeleton and its preconditioning are not used.
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A rule of a component has no nonzero mean-matrix entry outside it except strictly below it**:
at every law `P`, `M_P(T, S) = 0` for `T` in the component of `R` and `S` neither in that component
nor strictly below `R`. -/
theorem meanMatrix_eq_zero_of_not_strictlyBelow {P : G.ProdFun} {R T S : V}
    (hT : T ∈ Condensation.component G R) (hS : S ∉ Condensation.component G R)
    (hb : ¬ Condensation.StrictlyBelow G S R) : G.meanMatrix P T S = 0 := by
  by_contra h
  obtain ⟨p, hp⟩ := refs_of_meanMatrix_ne_zero h
  exact hb (Condensation.strictlyBelow_of_mult_ne_zero G hT (p := p) hp hS)

open Classical in
/-- **The block equation of a component.** A solution of `𝔰·y = d + M_P y`, read on the
component `X` of `R`, solves `𝔰·y − M_P|_X y = d + Σ_{S strictly below R} M_P(·, S)·y(S)` on
`X`. -/
theorem block_eq_of_smul_eq {P : G.ProdFun} {y d : V → ℝ} {s : ℝ}
    (hy : s • y = d + G.meanMatrix P *ᵥ y) {R T : V} (hT : T ∈ Condensation.component G R) :
    s * y T - ∑ S ∈ Condensation.component G R, G.meanMatrix P T S * y S =
      d T + ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R),
        G.meanMatrix P T S * y S := by
  have h := congrFun hy T
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mulVec, dotProduct] at h
  rw [h, ← Finset.sum_add_sum_compl (Condensation.component G R)]
  have hc : ∑ S ∈ (Condensation.component G R)ᶜ, G.meanMatrix P T S * y S =
      ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R),
        G.meanMatrix P T S * y S := by
    symm
    refine Finset.sum_subset (fun S hS => ?_) (fun S hS hS' => ?_)
    · rw [Finset.mem_filter] at hS
      exact Finset.mem_compl.2 hS.2.2
    · rw [Finset.mem_compl] at hS
      rw [Finset.mem_filter, not_and] at hS'
      rw [meanMatrix_eq_zero_of_not_strictlyBelow hT hS (hS' (Finset.mem_univ _)), zero_mul]
  rw [hc]
  ring

open Classical in
/-- **The leading source as a limit.** If below `R` every rule `S` has
`(𝔰 − ρ)^{ord(S)}·Γ̄^{γ,𝔰}_Q(S) → lc(S)`, then at every rule `T`,
`(𝔰 − ρ)^{ord(R) − [X]}·(d^γ_Q(T) + Σ_{S strictly below R} M_Q(T, S)·Γ̄^{γ,𝔰}_Q(S))` tends to the
leading source `fd_X(T)`, `X` the component of `R`. Here `ρ = ρ(M_Q)`, the limits are taken as
`𝔰 ↓ ρ`, `d^γ_Q` is the charge per node and `[X]` the radius bracket of `X`. -/
theorem tendsto_leadingSource (γ Q : G.ProdFun) {R : V}
    (ih : ∀ S, Condensation.StrictlyBelow G S R →
      Tendsto (fun s => (s - (G.meanMatrix Q).realRadius) ^ G.poleOrder Q S *
        G.discountedExpectedCharge γ Q s S) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 (G.leadingCoeff γ Q S))) (T : V) :
    Tendsto (fun s => (s - (G.meanMatrix Q).realRadius) ^
        (G.poleOrder Q R - G.radiusBracket Q (Condensation.component G R)) *
        (G.chargePerNode γ Q T + ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S
            R),
          G.meanMatrix Q T S * G.discountedExpectedCharge γ Q s S))
      (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 (G.leadingSource γ Q R T)) := by
  set ρ := (G.meanMatrix Q).realRadius
  set k := G.poleOrder Q R
  set b := G.radiusBracket Q (Condensation.component G R)
  set B := Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R)
  have hle : ∀ S ∈ B, G.poleOrder Q S ≤ k - b := fun S hS => by
    have := poleOrder_add_radiusBracket_le (Q := Q) (Finset.mem_filter.1 hS).2
    omega
  have ht : Tendsto (fun s => s - ρ) (𝓝[>] ρ) (𝓝 0) := by
    have : Tendsto (fun s => s - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) := tendsto_id.sub tendsto_const_nhds
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s => (s - ρ) ^ (k - b) * G.chargePerNode γ Q T +
      ∑ S ∈ B, G.meanMatrix Q T S * ((s - ρ) ^ (k - b - G.poleOrder Q S) *
        ((s - ρ) ^ G.poleOrder Q S * G.discountedExpectedCharge γ Q s S))) (𝓝[>] ρ)
      (𝓝 ((0 : ℝ) ^ (k - b) * G.chargePerNode γ Q T +
        ∑ S ∈ B, G.meanMatrix Q T S * ((0 : ℝ) ^ (k - b - G.poleOrder Q S) *
          G.leadingCoeff γ Q S))) :=
    ((ht.pow _).mul tendsto_const_nhds).add (tendsto_finsetSum _ fun S hS =>
      tendsto_const_nhds.mul ((ht.pow _).mul (ih S (Finset.mem_filter.1 hS).2)))
  have hval : (0 : ℝ) ^ (k - b) * G.chargePerNode γ Q T +
      ∑ S ∈ B, G.meanMatrix Q T S * ((0 : ℝ) ^ (k - b - G.poleOrder Q S) *
        G.leadingCoeff γ Q S) = G.leadingSource γ Q R T := by
    have hb : b ≤ k := radiusBracket_le_poleOrder Q R
    simp only [leadingSource]
    congr 1
    · by_cases hkb : k = b
      · rw [if_pos hkb, show k - b = 0 by omega, pow_zero, one_mul]
      · rw [if_neg hkb, zero_pow (by omega), zero_mul]
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hSB : Condensation.StrictlyBelow G S R
      · have := hle S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSB⟩)
        by_cases hS' : G.poleOrder Q S = k - b
        · rw [if_pos hSB, if_pos ⟨hSB, hS'⟩, show k - b - G.poleOrder Q S = 0 by omega,
            pow_zero, one_mul]
        · rw [if_pos hSB, if_neg (fun h => hS' h.2), zero_pow (by omega), zero_mul, mul_zero]
      · rw [if_neg hSB, if_neg (fun h => hSB h.1)]
  rw [← hval]
  refine hlim.congr fun s => ?_
  rw [mul_add, Finset.mul_sum, mul_comm ((s - ρ) ^ (k - b))]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have hp : (s - ρ) ^ (k - b) = (s - ρ) ^ (k - b - G.poleOrder Q S) *
      (s - ρ) ^ G.poleOrder Q S := by rw [← pow_add, Nat.sub_add_cancel (hle S hS)]
  rw [hp]
  ring

open Classical in
/-- **The leading source is nonnegative** on a skeleton at a positive charge and a
proper law, when the leading coefficients strictly below `R` are positive. -/
theorem leadingSource_nonneg {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) {R : V}
    (ih : ∀ S, Condensation.StrictlyBelow G S R → 0 < G.leadingCoeff γ Q S) (T : V) :
    0 ≤ G.leadingSource γ Q R T := by
  unfold leadingSource
  refine add_nonneg ?_ (Finset.sum_nonneg fun S hS => mul_nonneg
    (G.meanMatrix_nonneg hQ.1 T S) (ih S (Finset.mem_filter.1 hS).2.1).le)
  split_ifs
  · exact (chargePerNode_pos G hγ hQ T).le
  · exact le_rfl

/-- **A path out of a component.** A rule reachable from `R` outside the component `X` of `R` is
reached through a reference from a rule of `X` to a rule outside `X`. -/
theorem exists_exit_of_reach {R S : V} (h : G.Reach R S) (hS : S ∉ Condensation.component G R) :
    ∃ T ∈ Condensation.component G R, ∃ U ∉ Condensation.component G R,
      ∃ p : G.Production T, G.mult T p U ≠ 0 ∧ G.Reach U S := by
  induction h with
  | refl => exact absurd (Condensation.mem_component_self G R) hS
  | @step T' S' _ q _ hm ih =>
    by_cases hT' : T' ∈ Condensation.component G R
    · exact ⟨T', hT', S', hS, q, hm, CountFlow.UsedReaches.refl⟩
    · obtain ⟨T, hT, U, hU, p, hp, hUT⟩ := ih hT'
      exact ⟨T, hT, U, hU, p, hp, hUT.step q trivial hm⟩

/-- The pole order does not increase along reachability. -/
theorem poleOrder_le_of_reach (Q : G.ProdFun) {U S : V} (h : G.Reach U S) :
    G.poleOrder Q S ≤ G.poleOrder Q U := by
  by_cases hS : S ∈ Condensation.component G U
  · exact (poleOrder_eq_of_mem_component Q hS).le
  · have hb : Condensation.StrictlyBelow G S U :=
      ⟨((reach_iff_eq_or_reach G).1 h).resolve_left
        (fun e => hS (e ▸ Condensation.mem_component_self G U)), hS⟩
    have := poleOrder_add_radiusBracket_le (Q := Q) hb
    omega

open Classical in
/-- **The leading source is positive somewhere on the component**: on a skeleton at a
positive charge and a proper strictly positive law, when the leading coefficients strictly below
`R` are positive, some rule of the component of `R` has a positive leading source. -/
theorem exists_leadingSource_pos {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {R : V}
    (ih : ∀ S, Condensation.StrictlyBelow G S R → 0 < G.leadingCoeff γ Q S) :
    ∃ T ∈ Condensation.component G R, 0 < G.leadingSource γ Q R T := by
  set k := G.poleOrder Q R
  set b := G.radiusBracket Q (Condensation.component G R)
  have hsum0 : ∀ T, 0 ≤ ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R ∧
      G.poleOrder Q S = k - b), G.meanMatrix Q T S * G.leadingCoeff γ Q S := fun T =>
    Finset.sum_nonneg fun S hS => mul_nonneg (G.meanMatrix_nonneg hQ.1 T S)
      (ih S (Finset.mem_filter.1 hS).2.1).le
  by_cases hkb : k = b
  · refine ⟨R, Condensation.mem_component_self G R, ?_⟩
    unfold leadingSource
    rw [if_pos hkb]
    exact add_pos_of_pos_of_nonneg (chargePerNode_pos G hγ hQ R) (hsum0 R)
  · have hk := poleOrder_eq Q R
    set B := Finset.univ.filter fun S => Condensation.StrictlyBelow G S R
    have hBne : B.Nonempty := by
      by_contra hB
      rw [Finset.not_nonempty_iff_eq_empty] at hB
      rw [hB, Finset.sup_empty] at hk
      exact hkb (by simpa using hk)
    obtain ⟨S₀, hS₀, hsup⟩ := Finset.exists_mem_eq_sup B hBne (G.poleOrder Q)
    have hS₀b : Condensation.StrictlyBelow G S₀ R := (Finset.mem_filter.1 hS₀).2
    have hord₀ : G.poleOrder Q S₀ = k - b := by
      change k = b + B.sup (G.poleOrder Q) at hk
      omega
    obtain ⟨T, hT, U, hU, p, hp, hUS⟩ := exists_exit_of_reach
      ((reach_iff_eq_or_reach G).2 (Or.inr hS₀b.1)) hS₀b.2
    have hUb : Condensation.StrictlyBelow G U R :=
      Condensation.strictlyBelow_of_mult_ne_zero G hT hp hU
    have hordU : G.poleOrder Q U = k - b := by
      have h1 := poleOrder_add_radiusBracket_le (Q := Q) hUb
      have h2 := poleOrder_le_of_reach Q hUS
      omega
    have hM : 0 < G.meanMatrix Q T U :=
      (G.meanMatrix_pos_iff hQ.1 T U).2 ⟨p, hQpos T p, hp⟩
    have hU' : U ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R ∧
        G.poleOrder Q S = k - b) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hUb, hordU⟩
    refine ⟨T, hT, ?_⟩
    unfold leadingSource
    refine add_pos_of_nonneg_of_pos ?_ (lt_of_lt_of_le (mul_pos hM (ih U hUb)) ?_)
    · split_ifs
      · exact (chargePerNode_pos G hγ hQ T).le
      · exact le_rfl
    · exact Finset.single_le_sum (f := fun S => G.meanMatrix Q T S * G.leadingCoeff γ Q S)
        (fun S hS => mul_nonneg (G.meanMatrix_nonneg hQ.1 T S)
          (ih S (Finset.mem_filter.1 hS).2.1).le) hU'

/-- **The block of a cyclic component is irreducible** at a strictly positive law. -/
theorem isIrreducible_submatrix_meanMatrix {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    ((G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) => (x : V))
      (fun x : ↥(C : Set V) => (x : V))).IsIrreducible := by
  have hcl := isClass_meanMatrix hQ hC
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hQ R p).le
  refine (Matrix.isIrreducible_iff_exists_pow_pos
    fun (a b : ↥(C : Set V)) => hM (a : V) (b : V)).2 fun a b => ?_
  obtain ⟨k, hk, hpos⟩ := hcl.connected a a.2 b b.2
  exact ⟨k, hk, IsClass.pow_pos_submatrix hM hcl k a b hpos⟩

open Classical in
/-- **The limit on a component below the radius.** At nonnegative rows with `ρ = ρ(M_Q)`, on the
component `X` of `R` with `ρ(M_Q|_X) < ρ`: if below `R` every rule has
`(𝔰 − ρ)^{ord(S)}·Γ̄^{γ,𝔰}_Q(S) → lc(S)`, then so has every rule of `X`. The limits are taken as
`𝔰 ↓ ρ`. -/
theorem tendsto_of_radiusBracket_eq_zero (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {R : V}
    (hb : G.radiusBracket Q (Condensation.component G R) = 0)
    (ih : ∀ S, Condensation.StrictlyBelow G S R →
      Tendsto (fun s => (s - (G.meanMatrix Q).realRadius) ^ G.poleOrder Q S *
        G.discountedExpectedCharge γ Q s S) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 (G.leadingCoeff γ Q S)))
    {T : V} (hT : T ∈ Condensation.component G R) :
    Tendsto (fun s => (s - (G.meanMatrix Q).realRadius) ^ G.poleOrder Q T *
        G.discountedExpectedCharge γ Q s T) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 (G.leadingCoeff γ Q T)) := by
  set ρ := (G.meanMatrix Q).realRadius
  set X := Condensation.component G R
  set k := G.poleOrder Q R
  set Bm := (G.meanMatrix Q).blockOn (X : Set V)
  set y := G.discountedExpectedCharge γ Q
  set B := Finset.univ.filter fun S => Condensation.StrictlyBelow G S R
  have hBnn : ∀ i j, 0 ≤ Bm i j := Matrix.blockOn_nonneg (G.meanMatrix_nonneg hQ) _
  have hρB : Bm.realRadius < ρ := by
    have := (radiusBracket_eq_zero_iff hQ X).1 hb
    rwa [Matrix.componentRadius_eq] at this
  have hU : IsUnit (ρ • (1 : Matrix V V ℝ) - Bm) :=
    Matrix.isUnit_smul_one_sub_of_realRadius_lt hBnn hρB
  set z : ℝ → V → ℝ := fun s U => if U ∈ X then (s - ρ) ^ k * y s U else 0
  set g : ℝ → V → ℝ := fun s U => if U ∈ X then (s - ρ) ^ (k - G.radiusBracket Q X) *
    (G.chargePerNode γ Q U + ∑ S ∈ B, G.meanMatrix Q U S * y s S) else 0
  have hsol : ∀ s, ρ < s → z s = (s • (1 : Matrix V V ℝ) - Bm)⁻¹ *ᵥ g s := fun s hs => by
    have hUs := Matrix.isUnit_smul_one_sub_of_realRadius_lt hBnn (hρB.trans hs)
    have heq : (s • (1 : Matrix V V ℝ) - Bm) *ᵥ z s = g s := by
      funext U
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hUX : U ∈ X
      · rw [Matrix.blockOn_mulVec_apply_of_mem _ _ _ hUX]
        simp only [z, g, if_pos hUX, hb, Nat.sub_zero]
        have hbl := block_eq_of_smul_eq (smul_discountedExpectedCharge γ hQ hs) hUX
        have h2 : ∑ S ∈ X, G.meanMatrix Q U S * (if S ∈ X then (s - ρ) ^ k * y s S else 0) =
            (s - ρ) ^ k * ∑ S ∈ X, G.meanMatrix Q U S * y s S := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S hS => by rw [if_pos hS]; ring
        rw [h2, ← hbl]
        ring
      · simp only [z, g, if_neg hUX, mul_zero, zero_sub, neg_eq_zero]
        rw [mulVec, dotProduct]
        exact Finset.sum_eq_zero fun S _ => by
          rw [show Bm U S = 0 from Matrix.blockOn_of_notMem_left (by simpa using hUX), zero_mul]
    rw [← heq, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hUs), one_mulVec]
  have hg : Tendsto g (𝓝[>] ρ) (𝓝 fun U => if U ∈ X then G.leadingSource γ Q R U else 0) := by
    refine tendsto_pi_nhds.2 fun U => ?_
    by_cases hUX : U ∈ X
    · simp only [g, if_pos hUX]
      exact tendsto_leadingSource γ Q ih U
    · simp only [g, if_neg hUX]
      exact tendsto_const_nhds
  have hinv := Matrix.tendsto_inv_smul_one_sub hU (l := 𝓝[>] ρ) nhdsWithin_le_nhds
  have hlim := ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
    (hinv.prodMk_nhds hg)
  have hlimT := ((continuous_apply T).tendsto _).comp hlim
  have hval : G.leadingCoeff γ Q T = ((ρ • (1 : Matrix V V ℝ) - Bm)⁻¹ *ᵥ
      fun U => if U ∈ X then G.leadingSource γ Q R U else 0) T := by
    rw [leadingCoeff_eq_of_mem_component γ Q hT, leadingBlockSolve, if_neg (by rw [hb]; decide)]
  rw [hval, poleOrder_eq_of_mem_component Q hT]
  refine hlimT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply]
  rw [← hsol s hs]
  simp only [z, if_pos hT]
  rfl

open Classical in
/-- **The limit on a component of radius `ρ`.** At a strictly positive law with `ρ = ρ(M_Q) > 0`, on
the component `X` of `R` with `ρ(M_Q|_X) = ρ`: if below `R` every rule has
`(𝔰 − ρ)^{ord(S)}·Γ̄^{γ,𝔰}_Q(S) → lc(S)`, then so has every rule of `X`. The limits are taken as
`𝔰 ↓ ρ`. -/
theorem tendsto_of_radiusBracket_eq_one (γ : G.ProdFun) {Q : G.ProdFun}
    (hQpos : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) {R : V}
    (hb : G.radiusBracket Q (Condensation.component G R) = 1)
    (ih : ∀ S, Condensation.StrictlyBelow G S R →
      Tendsto (fun s => (s - (G.meanMatrix Q).realRadius) ^ G.poleOrder Q S *
        G.discountedExpectedCharge γ Q s S) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 (G.leadingCoeff γ Q S)))
    {T : V} (hT : T ∈ Condensation.component G R) :
    Tendsto (fun s => (s - (G.meanMatrix Q).realRadius) ^ G.poleOrder Q T *
        G.discountedExpectedCharge γ Q s T) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 (G.leadingCoeff γ Q T)) := by
  have hQ : ∀ R p, 0 ≤ Q R p := fun R p => (hQpos R p).le
  set ρ := (G.meanMatrix Q).realRadius
  set X := Condensation.component G R
  set k := G.poleOrder Q R
  set y := G.discountedExpectedCharge γ Q
  set B := Finset.univ.filter fun S => Condensation.StrictlyBelow G S R
  have hX : X ∈ Condensation.cycComponents G := mem_cycComponents_of_radiusBracket_eq_one hQ hρ hb
  have hXρ : (G.meanMatrix Q).componentRadius X = ρ := (radiusBracket_eq_one_iff Q X).1 hb
  have hk1 : 1 ≤ k := hb ▸ radiusBracket_le_poleOrder Q R
  set v := G.rightPerronVector Q X
  set u := G.leftPerronVector Q X
  have hv : G.IsRightPerronVectorOn Q X v := isRightPerronVectorOn_rightPerronVector hQpos hX
  have hu : G.IsLeftPerronVectorOn Q X u := isLeftPerronVectorOn_leftPerronVector hQpos hX
  have : Nonempty ↥(X : Set V) := (isClass_meanMatrix hQpos hX).nonempty.to_subtype
  set A := (G.meanMatrix Q).submatrix (fun x : ↥(X : Set V) => (x : V))
    (fun x : ↥(X : Set V) => (x : V))
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQ
  have hsum : ∀ (x : V → ℝ) (a : ↥(X : Set V)),
      (A *ᵥ fun b => x b) a = ∑ S ∈ X, G.meanMatrix Q a S * x S := fun x a => by
    rw [mulVec, dotProduct]
    exact (Finset.sum_subtype X (fun _ => Iff.rfl) (fun S => G.meanMatrix Q a S * x S)).symm
  have hsumL : ∀ (x : V → ℝ) (b : ↥(X : Set V)),
      ((fun a : ↥(X : Set V) => x a) ᵥ* A) b = ∑ S ∈ X, x S * G.meanMatrix Q S b := fun x b => by
    rw [vecMul, dotProduct]
    exact (Finset.sum_subtype X (fun _ => Iff.rfl) (fun S => x S * G.meanMatrix Q S b)).symm
  have hvr : ∀ a, (A *ᵥ fun b : ↥(X : Set V) => v b) a = ρ * v a := fun a => by
    rw [hsum, hv.2 a a.2, hXρ]
  have hur : ∀ b, ((fun a : ↥(X : Set V) => u a) ᵥ* A) b = ρ * u b := fun b => by
    rw [hsumL, hu.2 b b.2, hXρ]
  have hA := isIrreducible_submatrix_meanMatrix hQpos hX
  have hrr : A.realRadius = ρ := Matrix.realRadius_eq_of_mulVec_eq hA.nonneg
    (fun a => hv.1 a a.2) hρ.le hvr
  have hP := hA.tendsto_sub_smul_inv_smul_one_sub (fun a => hv.1 a a.2) hvr
    (fun a => hu.1 a a.2) hur
  set g : ℝ → ↥(X : Set V) → ℝ := fun s a => (s - ρ) ^ (k - 1) *
    (G.chargePerNode γ Q a + ∑ S ∈ B, G.meanMatrix Q a S * y s S)
  have hg : Tendsto g (𝓝[>] ρ) (𝓝 fun a => G.leadingSource γ Q R a) := by
    refine tendsto_pi_nhds.2 fun a => ?_
    have h := tendsto_leadingSource γ Q ih a
    rw [hb] at h
    exact h
  have hsol : ∀ s, ρ < s → (fun a : ↥(X : Set V) => (s - ρ) ^ k * y s a) =
      ((s - ρ) • (s • (1 : Matrix ↥(X : Set V) ↥(X : Set V) ℝ) - A)⁻¹) *ᵥ g s := fun s hs => by
    have hUs := Matrix.isUnit_smul_one_sub_of_realRadius_lt hA.nonneg (hrr ▸ hs)
    have heq : (s • (1 : Matrix ↥(X : Set V) ↥(X : Set V) ℝ) - A) *ᵥ
        (fun a : ↥(X : Set V) => (s - ρ) ^ k * y s a) = (s - ρ) • g s := by
      funext a
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hsum (fun S => (s - ρ) ^ k * y s S), Pi.smul_apply, smul_eq_mul]
      have hbl := block_eq_of_smul_eq (smul_discountedExpectedCharge γ hQ hs) a.2
      have h2 : ∑ S ∈ X, G.meanMatrix Q a S * ((s - ρ) ^ k * y s S) =
          (s - ρ) ^ k * ∑ S ∈ X, G.meanMatrix Q a S * y s S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
      have hk : (s - ρ) ^ k = (s - ρ) * (s - ρ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      rw [h2]
      simp only [g]
      rw [← hbl, hk]
      ring
    rw [smul_mulVec, ← mulVec_smul, ← heq, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hUs), one_mulVec]
  have hlim := ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
    (hP.prodMk_nhds hg)
  have hlimT := ((continuous_apply (⟨T, hT⟩ : ↥(X : Set V))).tendsto _).comp hlim
  have hval : G.leadingCoeff γ Q T =
      ((((fun a : ↥(X : Set V) => u a) ⬝ᵥ fun a : ↥(X : Set V) => v a)⁻¹ •
        vecMulVec (fun a : ↥(X : Set V) => v a) (fun a : ↥(X : Set V) => u a)) *ᵥ
        fun a : ↥(X : Set V) => G.leadingSource γ Q R a) ⟨T, hT⟩ := by
    rw [leadingCoeff_of_radiusBracket_eq_one γ hQpos hρ hb hu hv hT, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    simp only [dotProduct]
    have e1 : ∑ x : ↥(X : Set V), u x * G.leadingSource γ Q R x =
        ∑ U ∈ X, u U * G.leadingSource γ Q R U :=
      (Finset.sum_subtype X (fun _ => Iff.rfl) (fun S => u S * G.leadingSource γ Q R S)).symm
    have e2 : ∑ x : ↥(X : Set V), u x * v x = ∑ U ∈ X, u U * v U :=
      (Finset.sum_subtype X (fun _ => Iff.rfl) (fun S => u S * v S)).symm
    rw [e1, e2]
    ring
  rw [hval, poleOrder_eq_of_mem_component Q hT]
  refine hlimT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply]
  rw [← hsol s hs]

/-- **The order and the leading coefficient of the pole.** On a skeleton, at a positive
charge and a proper strictly positive law with `ρ = ρ(M_Q) > 0`: at every rule `R`,
`(𝔰 − ρ)^{ord(R)}·Γ̄^{γ,𝔰}_Q(R) → lc(R)` as `𝔰 ↓ ρ`, and `lc(R) > 0`. -/
theorem leadingCoeff_pos_and_tendsto (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) :
    ∀ R, 0 < G.leadingCoeff γ Q R ∧
      Tendsto (fun 𝔰 => (𝔰 - (G.meanMatrix Q).realRadius) ^ G.poleOrder Q R *
          G.discountedExpectedCharge γ Q 𝔰 R)
        (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 (G.leadingCoeff γ Q R)) := by
  intro R
  induction R using Condensation.strictlyBelow_induction G with
  | h R ih =>
  have ihT := fun S hS => (ih S hS).2
  have ihP := fun S hS => (ih S hS).1
  set ρ := (G.meanMatrix Q).realRadius
  set X := Condensation.component G R
  have hlim : ∀ T ∈ X, Tendsto (fun s => (s - ρ) ^ G.poleOrder Q T *
      G.discountedExpectedCharge γ Q s T) (𝓝[>] ρ) (𝓝 (G.leadingCoeff γ Q T)) := by
    intro T hT
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (radiusBracket_le_one Q X) with hb | hb
    · exact tendsto_of_radiusBracket_eq_zero γ hQ.1 hb ihT hT
    · exact tendsto_of_radiusBracket_eq_one γ hQpos hρ hb ihT hT
  refine ⟨?_, hlim R (Condensation.mem_component_self G R)⟩
  obtain ⟨T₀, hT₀, hfd⟩ := exists_leadingSource_pos hγ hQ hQpos ihP
  have hfd0 := leadingSource_nonneg hγ hQ ihP
  have hM := G.meanMatrix_nonneg hQ.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (radiusBracket_le_one Q X) with hb | hb
  · have hnn : ∀ T ∈ X, 0 ≤ G.leadingCoeff γ Q T := fun T hT => by
      refine ge_of_tendsto (hlim T hT) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (pow_nonneg (sub_nonneg.2 (le_of_lt hs)) _)
        (discountedExpectedCharge_pos hγ hQ hs T).le
    by_contra hR0
    have hzero : ∀ S, G.Reach R S → S ∈ X → G.leadingCoeff γ Q S = 0 := by
      intro S hRS
      induction hRS with
      | refl => exact fun hR => le_antisymm (not_lt.1 hR0) (hnn R hR)
      | @step U S hRU q _ hm ihU =>
        intro hS
        have hUS : G.Reach U S := CountFlow.UsedReaches.step CountFlow.UsedReaches.refl q
          trivial hm
        have hUX : U ∈ X := (Condensation.mem_component_iff_reach_and_reach G).2
          ⟨hRU, hUS.trans ((Condensation.mem_component_iff_reach_and_reach G).1 hS).2⟩
        have hU0 := ihU hUX
        have hbl := leadingCoeff_block_eq γ hQ.1 hb hUX
        rw [hU0, mul_zero, zero_sub] at hbl
        have hsum0 : ∑ S' ∈ X, G.meanMatrix Q U S' * G.leadingCoeff γ Q S' = 0 := by
          have h1 := hfd0 U
          have h2 : 0 ≤ ∑ S' ∈ X, G.meanMatrix Q U S' * G.leadingCoeff γ Q S' :=
            Finset.sum_nonneg fun S' hS' => mul_nonneg (hM U S') (hnn S' hS')
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun S' hS' =>
          mul_nonneg (hM U S') (hnn S' hS')).1 hsum0 S hS
        have hMpos : 0 < G.meanMatrix Q U S :=
          (G.meanMatrix_pos_iff hQ.1 U S).2 ⟨q, hQpos U q, hm⟩
        exact (mul_eq_zero.1 hterm).resolve_left hMpos.ne'
    have h0 := hzero T₀ ((Condensation.mem_component_iff_reach_and_reach G).1 hT₀).1 hT₀
    have hbl := leadingCoeff_block_eq γ hQ.1 hb hT₀
    rw [h0, mul_zero, zero_sub] at hbl
    have h2 : 0 ≤ ∑ S' ∈ X, G.meanMatrix Q T₀ S' * G.leadingCoeff γ Q S' :=
      Finset.sum_nonneg fun S' hS' => mul_nonneg (hM T₀ S') (hnn S' hS')
    linarith
  · have hX : X ∈ Condensation.cycComponents G :=
      mem_cycComponents_of_radiusBracket_eq_one hQ.1 hρ hb
    have hv := isRightPerronVectorOn_rightPerronVector hQpos hX
    have hu := isLeftPerronVectorOn_leftPerronVector hQpos hX
    rw [leadingCoeff_of_radiusBracket_eq_one γ hQpos hρ hb hu hv
      (Condensation.mem_component_self G R)]
    refine div_pos (mul_pos (hv.1 R (Condensation.mem_component_self G R)) ?_)
      (sum_mul_pos_of_isPerronVectorOn hQpos hX hu hv)
    exact Finset.sum_pos' (fun T hT => mul_nonneg (hu.1 T hT).le (hfd0 T))
      ⟨T₀, hT₀, mul_pos (hu.1 T₀ hT₀) hfd⟩

/-- **The production limit at the near end.** On a skeleton, at a positive charge and a proper
strictly positive law with `ρ = ρ(M_Q) > 0`, as `𝔰 ↓ ρ`, at every production,
`m′(𝔰)_p → n_R Q(p|R) (Σ_{S : ord(S) = ord(R)} c_p(S) lc(S) + [ord(R) = 0]·γ(p)) / (ρ·lc(R))`, with
`m′(𝔰)` the share-scale read-off, `c_p(S)` the number of occurrences of `S` in `p` and `n_R` the
number of productions of `R`. -/
theorem tendsto_shareScaleReadOff_nhdsGT (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) :
    ∀ R (p : G.Production R),
      Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 ((G.n R : ℝ) * Q R p *
          ((∑ S ∈ Finset.univ.filter (fun S => G.poleOrder Q S = G.poleOrder Q R),
              (G.mult R p S : ℝ) * G.leadingCoeff γ Q S) +
            if G.poleOrder Q R = 0 then γ R p else 0) /
          ((G.meanMatrix Q).realRadius * G.leadingCoeff γ Q R))) := by
  intro R p
  have hmain := leadingCoeff_pos_and_tendsto G γ hγ Q hQ hQpos hρ
  set ρ := (G.meanMatrix Q).realRadius
  set k := G.poleOrder Q R
  set y := G.discountedExpectedCharge γ Q
  have ht : Tendsto (fun s => s - ρ) (𝓝[>] ρ) (𝓝 0) := by
    have : Tendsto (fun s => s - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) := tendsto_id.sub tendsto_const_nhds
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm : ∀ S, Tendsto (fun s => (G.mult R p S : ℝ) * ((s - ρ) ^ k * y s S)) (𝓝[>] ρ)
      (𝓝 ((G.mult R p S : ℝ) * if G.poleOrder Q S = k then G.leadingCoeff γ Q S else 0)) := by
    intro S
    by_cases hm : G.mult R p S = 0
    · simp only [hm, Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
    · have hle : G.poleOrder Q S ≤ k := poleOrder_le_of_reach Q
        (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl p trivial hm)
      have h := (ht.pow (k - G.poleOrder Q S)).mul (hmain S).2
      have hv : (0 : ℝ) ^ (k - G.poleOrder Q S) * G.leadingCoeff γ Q S =
          if G.poleOrder Q S = k then G.leadingCoeff γ Q S else 0 := by
        by_cases he : G.poleOrder Q S = k
        · rw [if_pos he, show k - G.poleOrder Q S = 0 by omega, pow_zero, one_mul]
        · rw [if_neg he, zero_pow (by omega), zero_mul]
      rw [hv] at h
      refine tendsto_const_nhds.mul (h.congr fun s => ?_)
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have hnum : Tendsto (fun s => (G.n R : ℝ) * Q R p *
      ((s - ρ) ^ k * γ R p + ∑ S, (G.mult R p S : ℝ) * ((s - ρ) ^ k * y s S))) (𝓝[>] ρ)
      (𝓝 ((G.n R : ℝ) * Q R p * ((0 : ℝ) ^ k * γ R p +
        ∑ S, (G.mult R p S : ℝ) * if G.poleOrder Q S = k then G.leadingCoeff γ Q S else 0))) :=
    tendsto_const_nhds.mul (((ht.pow k).mul tendsto_const_nhds).add
      (tendsto_finsetSum _ fun S _ => hterm S))
  have hden : Tendsto (fun s => s * ((s - ρ) ^ k * y s R)) (𝓝[>] ρ)
      (𝓝 (ρ * G.leadingCoeff γ Q R)) := hid.mul (hmain R).2
  have hlim := hnum.div hden (mul_pos hρ (hmain R).1).ne'
  have hval : (G.n R : ℝ) * Q R p * ((0 : ℝ) ^ k * γ R p +
      ∑ S, (G.mult R p S : ℝ) * if G.poleOrder Q S = k then G.leadingCoeff γ Q S else 0) /
      (ρ * G.leadingCoeff γ Q R) = (G.n R : ℝ) * Q R p *
        ((∑ S ∈ Finset.univ.filter (fun S => G.poleOrder Q S = k),
            (G.mult R p S : ℝ) * G.leadingCoeff γ Q S) +
          if k = 0 then γ R p else 0) / (ρ * G.leadingCoeff γ Q R) := by
    congr 2
    rw [add_comm, Finset.sum_filter]
    congr 1
    · exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    · by_cases hk : k = 0
      · rw [if_pos hk, hk, pow_zero, one_mul]
      · rw [if_neg hk, zero_pow hk, zero_mul]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (s - ρ) ^ k ≠ 0 := pow_ne_zero _ (sub_pos.2 hs).ne'
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply]
  have e1 : (s - ρ) ^ k * γ R p + ∑ S, (G.mult R p S : ℝ) * ((s - ρ) ^ k * y s S) =
      (s - ρ) ^ k * (γ R p + ∑ S, (G.mult R p S : ℝ) * y s S) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [Pi.div_apply, e1, show s * ((s - ρ) ^ k * y s R) = (s - ρ) ^ k * (s * y s R) by ring,
    ← mul_assoc ((G.n R : ℝ) * Q R p), mul_comm ((G.n R : ℝ) * Q R p), mul_assoc,
    mul_div_mul_left _ _ hs']

/-- **The limit on a component of radius `ρ` is the size-biased share vector.** On a
skeleton, at a positive charge and a proper strictly positive law, at a rule of a cyclic component
`C` with `ρ(M_Q|_C) = ρ(M_Q)`, the read-off tends to `m^sb_C(Q)` as `𝔰 ↓ ρ`, whatever the
charge. -/
theorem tendsto_shareScaleReadOff_sizeBiasedShares (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    ∀ C ∈ Condensation.cycComponents G,
      (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius →
      ∀ R ∈ C, ∀ p : G.Production R,
        Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] (G.meanMatrix Q).realRadius)
          (𝓝 (G.sizeBiasedShares Q C R p)) := by
  intro C hC hCρ R hR p
  have hρ : 0 < (G.meanMatrix Q).realRadius := hCρ ▸ componentRadius_meanMatrix_pos hQpos hC
  have hXC := CensusShape.component_eq_of_mem_cycComponents hC hR
  have hb : G.radiusBracket Q (Condensation.component G R) = 1 :=
    (radiusBracket_eq_one_iff Q _).2 (hXC ▸ hCρ)
  have hk : G.poleOrder Q R ≠ 0 := by
    have := radiusBracket_le_poleOrder Q R
    omega
  have h := tendsto_shareScaleReadOff_nhdsGT G γ hγ Q hQ hQpos hρ R p
  rw [if_neg hk, add_zero] at h
  convert h using 2
  set v := G.rightPerronVector Q C
  set u := G.leftPerronVector Q C
  have hv := isRightPerronVectorOn_rightPerronVector hQpos hC
  have hu := isLeftPerronVectorOn_leftPerronVector hQpos hC
  have hv' : G.IsRightPerronVectorOn Q (Condensation.component G R) v := hXC ▸ hv
  have hu' : G.IsLeftPerronVectorOn Q (Condensation.component G R) u := hXC ▸ hu
  set N := ∑ U ∈ Condensation.component G R, u U * G.leadingSource γ Q R U
  set D := ∑ U ∈ Condensation.component G R, u U * v U
  have hlc : ∀ T ∈ C, G.leadingCoeff γ Q T = v T * N / D := fun T hT =>
    leadingCoeff_of_radiusBracket_eq_one γ hQpos hρ hb hu' hv' (hXC ▸ hT)
  have hD : 0 < D := by
    simp only [D, hXC]
    exact sum_mul_pos_of_isPerronVectorOn hQpos hC hu hv
  have hN : N ≠ 0 := by
    intro h0
    have := (leadingCoeff_pos_and_tendsto G γ hγ Q hQ hQpos hρ R).1
    rw [hlc R hR, h0, mul_zero, zero_div] at this
    exact lt_irrefl 0 this
  have hsum : ∑ S ∈ Finset.univ.filter (fun S => G.poleOrder Q S = G.poleOrder Q R),
      (G.mult R p S : ℝ) * G.leadingCoeff γ Q S =
      ∑ S ∈ C, (G.mult R p S : ℝ) * (v S * N / D) := by
    rw [Finset.sum_filter, ← Finset.filter_univ_mem C, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hm : G.mult R p S = 0
    · simp [hm]
    · by_cases hS : S ∈ C
      · rw [if_pos (poleOrder_eq_of_mem_component Q (hXC ▸ hS)), if_pos hS, hlc S hS]
      · have hSb := Condensation.strictlyBelow_of_mult_ne_zero G
          (Condensation.mem_component_self G R) hm (hXC ▸ hS)
        have := poleOrder_add_radiusBracket_le (Q := Q) hSb
        rw [hb] at this
        rw [if_neg (by omega), if_neg hS]
  rw [hsum, hlc R hR, sizeBiasedShares, sizeBiasedLaw_eq hQpos hC hv hR p, hCρ]
  have hvR := hv.1 R hR
  rw [show ∑ S ∈ C, (G.mult R p S : ℝ) * (v S * N / D) =
    (∑ S ∈ C, (G.mult R p S : ℝ) * v S) * (N / D) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => by ring]
  simp only [v] at hvR ⊢
  field_simp

/-- **The limit where no component of radius `ρ` is reached.** On a skeleton, at a
positive charge and a proper strictly positive law, at a rule `R` from which every reachable
component has spectral radius below `ρ = ρ(M_Q)`: the mean matrix of the sub-skeleton reachable
from `R` has spectral radius below `ρ`, and as `𝔰 ↓ ρ` the discounted expected charge at `R` and
the read-off at `R` tend to the discounted expected charge and the read-off at share scale `ρ` on
that sub-skeleton. -/
theorem tendsto_nhdsGT_of_poleOrder_eq_zero (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    ∀ R, (∀ T, G.Reach R T → (G.meanMatrix Q).componentRadius (Condensation.component G T) <
        (G.meanMatrix Q).realRadius) →
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius <
        (G.meanMatrix Q).realRadius ∧
      Tendsto (fun 𝔰 => G.discountedExpectedCharge γ Q 𝔰 R) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 ((G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) (G.meanMatrix Q).realRadius (G.reachStart R))) ∧
      ∀ p : G.Production R,
        Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] (G.meanMatrix Q).realRadius)
          (𝓝 ((G.precondition R).shareScaleReadOff (G.restrictProdFun R γ)
            (G.meanMatrix Q).realRadius (G.restrictProdFun R Q) (G.reachStart R) p)) := by
  intro R hR
  set ρ := (G.meanMatrix Q).realRadius
  have hρ : 0 < ρ := lt_of_le_of_lt (Matrix.realRadius_nonneg _)
    (hR R CountFlow.UsedReaches.refl)
  have hmain := leadingCoeff_pos_and_tendsto G γ hγ Q hQ hQpos hρ
  have hord : ∀ S, G.Reach R S → G.poleOrder Q S = 0 := fun S hS =>
    (poleOrder_eq_zero_iff_lt hQ.1 S).2 fun T hT => hR T (hS.trans hT)
  have hyS : ∀ S, G.Reach R S → Tendsto (fun s => G.discountedExpectedCharge γ Q s S)
      (𝓝[>] ρ) (𝓝 (G.leadingCoeff γ Q S)) := fun S hS => by
    have h := (hmain S).2
    rw [hord S hS] at h
    simpa using h
  set H := G.precondition R
  set ι := {S : V // S ∈ G.reachSet R}
  set w : ι → ℝ := fun S => G.leadingCoeff γ Q S.1
  have hwpos : ∀ S, 0 < w S := fun S => (hmain S.1).1
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQ.1
  have hM' : H.meanMatrix (G.restrictProdFun R Q) = (G.meanMatrix Q).submatrix Subtype.val
      Subtype.val := rfl
  have hd' : ∀ S : ι, H.chargePerNode (G.restrictProdFun R γ) (G.restrictProdFun R Q) S =
      G.chargePerNode γ Q S.1 := fun S => rfl
  have hsubsum : ∀ (S : V), G.Reach R S → ∀ f : V → ℝ,
      ∑ T, G.meanMatrix Q S T * f T = ∑ T : ι, G.meanMatrix Q S T.1 * f T.1 := by
    intro S hS f
    refine (Finset.sum_subset (Finset.subset_univ (G.reachSet R)) fun T _ hT => ?_).symm.trans
      (Finset.sum_coe_sort (G.reachSet R) (fun T => G.meanMatrix Q S T * f T)).symm
    have : G.meanMatrix Q S T = 0 := by
      by_contra h0
      obtain ⟨q, hq⟩ := refs_of_meanMatrix_ne_zero h0
      exact hT ((G.mem_reachSet).2 (hS.step q trivial hq))
    rw [this, zero_mul]
  -- the limit equation
  have heq : ∀ S : ι, ρ * w S = G.chargePerNode γ Q S.1 +
      ∑ T : ι, G.meanMatrix Q S.1 T.1 * w T := fun S => by
    have hS : G.Reach R S.1 := (G.mem_reachSet).1 S.2
    have h1 : Tendsto (fun s => s * G.discountedExpectedCharge γ Q s S.1) (𝓝[>] ρ)
        (𝓝 (ρ * w S)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hyS S.1 hS)
    have h2 : Tendsto (fun s => G.chargePerNode γ Q S.1 + ∑ T : ι, G.meanMatrix Q S.1 T.1 *
        G.discountedExpectedCharge γ Q s T.1) (𝓝[>] ρ)
        (𝓝 (G.chargePerNode γ Q S.1 + ∑ T : ι, G.meanMatrix Q S.1 T.1 * w T)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun T _ =>
        tendsto_const_nhds.mul (hyS T.1 ((G.mem_reachSet).1 T.2)))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := congrFun (smul_discountedExpectedCharge γ hQ.1 hs) S.1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mulVec, dotProduct] at h
    rw [h, hsubsum S.1 hS]
  -- the spectral radius of the sub-skeleton
  have hlt : (H.meanMatrix (G.restrictProdFun R Q)).realRadius < ρ := by
    have : Nonempty ι := ⟨G.reachStart R⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun S : ι => ρ⁻¹ * G.chargePerNode γ Q S.1
    have hc : 0 < ρ⁻¹ * G.chargePerNode γ Q i₀.1 :=
      mul_pos (inv_pos.2 hρ) (chargePerNode_pos G hγ hQ _)
    have h1 := Matrix.realRadius_lt_one_of_exists_affine_le
      (M := ρ⁻¹ • H.meanMatrix (G.restrictProdFun R Q))
      (d := fun S : ι => ρ⁻¹ * G.chargePerNode γ Q S.1)
      (fun i j => mul_nonneg (inv_nonneg.2 hρ.le) (hM i.1 j.1)) hc hi₀
      ⟨w, fun S => (hwpos S).le, fun S => ?_⟩
    · rwa [Matrix.realRadius_smul_of_nonneg (A := H.meanMatrix (G.restrictProdFun R Q))
        (fun (i j : ι) => hM i.1 j.1) (inv_pos.2 hρ), inv_mul_lt_one₀ hρ] at h1
    · rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, hM']
      simp only [mulVec, dotProduct, submatrix_apply]
      rw [← mul_add, ← heq S, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  have hQ' : ∀ S p, 0 ≤ G.restrictProdFun R Q S p := fun S p => hQ.1 S.1 p
  have hΓ : H.discountedExpectedCharge (G.restrictProdFun R γ) (G.restrictProdFun R Q) ρ = w := by
    rw [discountedExpectedCharge_eq_inv_mulVec _ hQ' hlt]
    have hU := isUnit_smul_one_sub_meanMatrix hQ' hlt
    have hw : (ρ • (1 : Matrix ι ι ℝ) - H.meanMatrix (G.restrictProdFun R Q)) *ᵥ w =
        H.chargePerNode (G.restrictProdFun R γ) (G.restrictProdFun R Q) := by
      funext S
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd',
        heq S, hM']
      simp only [mulVec, dotProduct, submatrix_apply]
      ring
    rw [← hw, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec]
  refine ⟨hlt, ?_, fun p => ?_⟩
  · rw [hΓ]
    exact hyS R CountFlow.UsedReaches.refl
  · have h := tendsto_shareScaleReadOff_nhdsGT G γ hγ Q hQ hQpos hρ R p
    rw [hord R CountFlow.UsedReaches.refl, if_pos rfl] at h
    convert h using 2
    simp only [shareScaleReadOff, prodChargeAtDiscounted, prodChargeFun, prodCharge]
    rw [hΓ]
    have hsum : ∑ S : ι, ((G.precondition R).mult (G.reachStart R) p S : ℝ) * w S =
        ∑ S ∈ Finset.univ.filter (fun S => G.poleOrder Q S = 0),
          (G.mult R p S : ℝ) * G.leadingCoeff γ Q S := by
      rw [Finset.sum_filter]
      have h1 : ∑ S : ι, ((G.precondition R).mult (G.reachStart R) p S : ℝ) * w S =
          ∑ S ∈ G.reachSet R, (G.mult R p S : ℝ) * G.leadingCoeff γ Q S :=
        Finset.sum_coe_sort (G.reachSet R) (fun S => (G.mult R p S : ℝ) * G.leadingCoeff γ Q S)
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => ?_) |>.trans
        (Finset.sum_congr rfl fun S _ => ?_)
      · have hm : G.mult R p S = 0 := by
          by_contra hm
          exact hS ((G.mem_reachSet).2 (CountFlow.UsedReaches.step
            CountFlow.UsedReaches.refl p trivial hm))
        simp [hm]
      · by_cases hm : G.mult R p S = 0
        · simp [hm]
        · rw [if_pos (hord S (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl p trivial
            hm))]
    rw [← hsum]
    simp only [precondition_n, w]
    rw [add_comm]
    rfl

/-- **The pole at the near end.** On a skeleton, at a positive charge and a proper
strictly positive law with `ρ = ρ(M_Q) > 0`: at every rule, `(𝔰 − ρ)^k·Γ̄^{γ,𝔰}_Q(R)` tends to a
positive limit as `𝔰 ↓ ρ` for some order `k`, and `k = 0` exactly when every component reachable
from `R` has spectral radius below `ρ`. -/
theorem exists_tendsto_pole (G : Skeleton V) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) :
    ∀ R, ∃ k : ℕ, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun 𝔰 => (𝔰 - (G.meanMatrix Q).realRadius) ^ k * G.discountedExpectedCharge γ Q 𝔰 R)
        (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 L) ∧
      (k = 0 ↔ ∀ T, G.Reach R T →
        (G.meanMatrix Q).componentRadius (Condensation.component G T) <
          (G.meanMatrix Q).realRadius) := fun R =>
  ⟨G.poleOrder Q R, G.leadingCoeff γ Q R,
    (leadingCoeff_pos_and_tendsto G γ hγ Q hQ hQpos hρ R).1,
    (leadingCoeff_pos_and_tendsto G γ hγ Q hQ hQpos hρ R).2,
    poleOrder_eq_zero_iff_lt hQ.1 R⟩

/-- **The read-off converges at the near end.** On a skeleton, at a positive charge and
a proper strictly positive law with `ρ(M_Q) > 0`, the read-off converges as `𝔰 ↓ ρ` at every
production. -/
theorem exists_tendsto_shareScaleReadOff_nhdsGT (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) :
    ∀ R (p : G.Production R), ∃ L : ℝ,
      Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 L) := fun R p =>
  ⟨_, tendsto_shareScaleReadOff_nhdsGT G γ hγ Q hQ hQpos hρ R p⟩

/-- **The pole of an irreducible mean matrix.** At a proper law whose mean matrix `M_Q` is
irreducible, with strictly positive right and left eigenvectors `v`, `u` at `ρ = ρ(M_Q)`,
`(𝔰 − ρ)·Γ̄^{γ,𝔰}_Q → v ⟨u, d^γ_Q⟩ / ⟨u, v⟩` as `𝔰 ↓ ρ`, at every charge. -/
theorem tendsto_sub_smul_discountedExpectedCharge (G : Skeleton V) (γ : G.ProdFun)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (hirr : (G.meanMatrix Q).IsIrreducible) :
    ∀ v u : V → ℝ, (∀ R, 0 < v R) → G.meanMatrix Q *ᵥ v = (G.meanMatrix Q).realRadius • v →
      (∀ R, 0 < u R) → u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u →
      Tendsto (fun 𝔰 => (𝔰 - (G.meanMatrix Q).realRadius) • G.discountedExpectedCharge γ Q 𝔰)
        (𝓝[>] (G.meanMatrix Q).realRadius)
        (𝓝 (((u ⬝ᵥ G.chargePerNode γ Q) / (u ⬝ᵥ v)) • v)) := by
  intro v u hv hvr hu hur
  rcases isEmpty_or_nonempty V with hV | hV
  · exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
  · have h := hirr.tendsto_sub_smul_inv_smul_one_sub_mulVec hv (fun i => by rw [hvr]; rfl) hu
      (fun j => by rw [hur]; rfl) (G.chargePerNode γ Q)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [discountedExpectedCharge_eq_inv_mulVec γ hQ.1 hs]

open Classical in
/-- **The two block formulas of the leading coefficient.** At a strictly positive law with
`ρ = ρ(M_Q) > 0`, on the component `X` of a rule `R` with source `fd_X`: when `ρ(M_Q|_X) = ρ`,
`lc|_X = v ⟨u, fd_X⟩_X / ⟨u, v⟩_X` for every right and left Perron vector `v`, `u` of the block;
otherwise `lc|_X = (ρI − M_Q|_X)⁻¹ fd_X`, the block zero-padded. -/
theorem leadingCoeff_block_formulas (G : Skeleton V) (γ : G.ProdFun) (Q : G.ProdFun)
    (hQpos : G.IsPositiveLaw Q) (hρ : 0 < (G.meanMatrix Q).realRadius) :
    ∀ R : V,
      let X := Condensation.component G R
      let fd : V → ℝ := fun T =>
        (if G.poleOrder Q R = G.radiusBracket Q X then G.chargePerNode γ Q T else 0) +
          ∑ S ∈ Finset.univ.filter (fun S => Condensation.StrictlyBelow G S R ∧
              G.poleOrder Q S = G.poleOrder Q R - G.radiusBracket Q X),
            G.meanMatrix Q T S * G.leadingCoeff γ Q S
      (G.radiusBracket Q X = 1 → ∀ v u : V → ℝ, G.IsRightPerronVectorOn Q X v →
        G.IsLeftPerronVectorOn Q X u → ∀ T ∈ X,
          G.leadingCoeff γ Q T = v T * (∑ T' ∈ X, u T' * fd T') / ∑ T' ∈ X, u T' * v T') ∧
      (G.radiusBracket Q X = 0 → ∀ T ∈ X,
        G.leadingCoeff γ Q T =
          (((G.meanMatrix Q).realRadius • (1 : Matrix V V ℝ) -
              (G.meanMatrix Q).blockOn (X : Set V))⁻¹ *ᵥ
            fun T' => if T' ∈ X then fd T' else 0) T) := by
  intro R X fd
  have hfd : fd = G.leadingSource γ Q R := rfl
  rw [hfd]
  refine ⟨fun hb v u hv hu T hT => leadingCoeff_of_radiusBracket_eq_one γ hQpos hρ hb hu hv hT,
    fun hb T hT => ?_⟩
  rw [leadingCoeff_eq_of_mem_component γ Q hT, leadingBlockSolve, if_neg (by rw [hb]; decide)]

end Skeleton

end PricedGrammars
