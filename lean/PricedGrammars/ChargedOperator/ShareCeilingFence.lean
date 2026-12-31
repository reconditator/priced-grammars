/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.LeakBound
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# A closed-form ceiling at every share vector

`PricedGrammars.Pricing.ChargeCeilingBound` bounds the radius of the mean matrix of the pricing
output at fixed shares by the selection bound and shows the latter is below one, but names no
number. This file supplies the number: on a productive skeleton, at a share vector `m`, the spectral
radius of the mean matrix at every positive charge, and of every share-weighted selection matrix, is
at most

    `(1 − (m^wit_m)^{|V|})^{1/|V|}`,

where `m^wit_m = witnessShare G m` is the least share a witness production can be guaranteed and
`|V|` the number of rules. At equal shares `m^wit_𝟙 ≥ 1/n_max`, so the ceiling is at most
`(1 − n_max^{−|V|})^{1/|V|}` with `n_max` the largest out-degree — a constant of the skeleton alone.

## Main results

* `ShareCeilingFence.exists_isWitnessChoice_witnessShare_le` — on a productive skeleton the
  supremum defining the witness share is attained: some witness choice gives every rule a
  share at least `m^wit_m`.
* `ShareCeilingFence.witnessShare_nonneg`, `ShareCeilingFence.witnessShare_le_one`,
  `ShareCeilingFence.inv_maxDeg_le_witnessShare` — at a share vector the witness share lies in
  `[0, 1]`, and at equal shares on a productive skeleton it is at least `1/n_max`.
* `ShareCeilingFence.realRadius_selMatrixAt_le_leakBound`,
  `ShareCeilingFence.selectionBound_le_leakBound` — the closed-form ceiling for the
  share-weighted selection matrices and for their maximum.
* `ShareCeilingFence.realRadius_ceilingMeanMatrix_le_leakBound`,
  `ShareCeilingFence.ceilingBoundedBy_leakBound` — the closed-form ceiling for the mean matrix of
  the pricing output at the from-zero solve, at every positive charge.
* `ShareCeilingFence.ceiling_explicit` — the two ceilings at a share vector, in the closed form
  written out.
* `ShareCeilingFence.ceiling_explicit_equalShares` — the same at equal shares, with the bound
  read through `1/n_max`, together with the bound on the supremum over charges.

## Modeling decisions

* **The leak is the witness production.** In a nonempty set of rules, one of least depth has a
  witness production referencing only rules of strictly smaller depth, hence nothing in the set;
  its share `m_{p*}/n_R` leaves the set, and the witness share is a uniform lower bound for it.
* **The weighting is the from-zero solve.** For the mean matrix the test vector is the solution
  `Γ̄_{γ,m}` itself; the row identity `P_{γ,m}(p∣R)·Γ̄_{γ,m}(p) = m_p·Γ̄_{γ,m}(R)/n_R` makes
  `Γ̄_{γ,m}` subinvariant: the inequality holds at every nonnegative state, so no fixed-point
  property is used except through the positivity of `Γ̄_{γ,m}` at every rule. The weighted leak
  certificate read as a real inequality is another module's lemma
  (`Matrix.realRadius_le_leakBound_of_deficient_mulVec` of `LeakBound`).
* **Degenerate skeletons.** When there are no rules at all both matrices vanish and the bound is
  read off nonnegativity; the witness share is then `0` and the ceiling is `1`.

## Scope

The ceiling is explicit, not sharp: no statement here claims it is attained, and beyond the upper
bound `ShareCeilingFence.selectionBound_le_leakBound` none compares it with the selection bound.
Nothing is proved about the supremum over charges beyond the per-charge bound and its consequence
for the supremum at equal shares. The charge enters only through its positivity, and no probability
row is formed or modified: the shares, the charge and the from-zero solve are the only inputs.

## Tags

spectral radius, leak certificate, share vector, depth-decreasing production, mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace ShareCeilingFence

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The leak certificate in real form -/

/-! ### The witness share -/

omit [DecidableEq V] in
/-- On a productive skeleton every rule has a witness production, so a witness choice
exists. -/
theorem exists_isWitnessChoice {G : Skeleton V} (hG : G.Productive) :
    ∃ c : (R : V) → G.Production R, G.IsWitnessChoice c :=
  ⟨fun R => G.witnessProduction hG R,
    fun _ => G.witnessProduction_isWitnessProduction hG⟩

omit [DecidableEq V] in
/-- The witness share of nonnegative shares is nonnegative. -/
theorem witnessShare_nonneg (G : Skeleton V) {m : ∀ R, G.Production R → ℝ}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) : 0 ≤ G.witnessShare m := by
  rw [witnessShare_eq]
  exact Real.iSup_nonneg fun _ =>
    Real.iInf_nonneg fun _ => div_nonneg (hm _ _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- At a share vector the witness share is at most `1`: a single share never exceeds the sum of
the shares of its rule, which is the out-degree. -/
theorem witnessShare_le_one (G : Skeleton V) {m : ∀ R, G.Production R → ℝ}
    (hm : G.IsShareVector m) : G.witnessShare m ≤ 1 := by
  classical
  rw [witnessShare_eq]
  refine Real.iSup_le (fun c => ?_) zero_le_one
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Real.iInf_of_isEmpty]
    exact zero_le_one
  · obtain ⟨R⟩ := hV
    refine le_trans (ciInf_le (Finite.bddBelow_range _) R) ?_
    have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Fintype.card_ne_zero)
    rw [div_le_one hn, ← hm.2 R]
    exact Finset.single_le_sum (fun q _ => (hm.1 R q).le) (Finset.mem_univ _)

omit [DecidableEq V] in
/-- **The witness share is attained.** On a productive skeleton some witness choice gives every
rule a share at least `m^wit_m`. -/
theorem exists_isWitnessChoice_witnessShare_le {G : Skeleton V} (hG : G.Productive)
    (m : ∀ R, G.Production R → ℝ) :
    ∃ c : (R : V) → G.Production R, G.IsWitnessChoice c ∧
      ∀ R : V, G.witnessShare m ≤ m R (c R) / (G.n R : ℝ) := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_isWitnessChoice hG
  have hne : Nonempty {c : (R : V) → G.Production R // G.IsWitnessChoice c}
      :=
    ⟨⟨c₀, hc₀⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_max
    fun c : {c : (R : V) → G.Production R // G.IsWitnessChoice c} =>
      ⨅ R : V, m R (c.1 R) / (G.n R : ℝ)
  refine ⟨c.1, c.2, fun R => ?_⟩
  calc G.witnessShare m
      ≤ ⨅ R : V, m R (c.1 R) / (G.n R : ℝ) := by
        rw [witnessShare_eq]; exact ciSup_le hc
    _ ≤ m R (c.1 R) / (G.n R : ℝ) := ciInf_le (Finite.bddBelow_range _) R

omit [DecidableEq V] in
/-- **The witness share is positive** when the skeleton is productive, the shares positive and
`V` nonempty. -/
theorem witnessShare_pos {G : Skeleton V} [Nonempty V] (hG : G.Productive)
    {m : ∀ R, G.Production R → ℝ} (hm : ∀ R (p : G.Production R), 0 < m R p) :
    0 < G.witnessShare m := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_isWitnessChoice hG
  obtain ⟨Rm, hRm⟩ := Finite.exists_min
    fun R : V => m R (c₀ R) / (G.n R : ℝ)
  have hpos : 0 < m Rm (c₀ Rm) / (G.n Rm : ℝ) :=
    div_pos (hm _ _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero Fintype.card_ne_zero))
  refine lt_of_lt_of_le (lt_of_lt_of_le hpos (le_ciInf hRm)) ?_
  rw [witnessShare_eq]
  exact le_ciSup (f := fun c : {c : (R : V) → G.Production R //
    G.IsWitnessChoice c} => ⨅ R : V, m R (c.1 R) / (G.n R : ℝ))
    (Finite.bddAbove_range _) ⟨c₀, hc₀⟩

omit [DecidableEq V] in
/-- **A leaking rule in every nonempty set of rules.** A rule of least depth in the set has its
witness production referencing only rules of strictly smaller depth, hence nothing in the set. -/
theorem exists_mem_forall_mult_notMem {G : Skeleton V}
    {c : (R : V) → G.Production R} (hc : G.IsWitnessChoice c)
    {C : Finset V} (hC : C.Nonempty) :
    ∃ R ∈ C, ∀ S, G.mult R (c R) S ≠ 0 → S ∉ C := by
  obtain ⟨R, hRC, hmin⟩ := C.exists_min_image (fun R => G.depth R) hC
  refine ⟨R, hRC, fun S hS hSC => ?_⟩
  exact absurd (hmin S hSC) (not_le.mpr (hc R S hS).2)

/-! ### The share-weighted selection matrices -/

/-- **Substochastic rows.** At nonnegative shares summing to the out-degree, every
row of a share-weighted selection matrix sums to at most `1`. -/
theorem rowSum_selMatrixAt_le_one (G : Skeleton V) (σ : (R : V) → G.Production R → V)
    {m : ∀ R, G.Production R → ℝ} (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hsum : G.IsShareNormalized m) (R : V) : ∑ S, G.selMatrixAt σ m R S ≤ 1 := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (G.n_pos R)
  have h := sum_selMatrixAt_mul G σ m R fun _ => 1
  simp only [mul_one] at h
  rw [h]
  calc ∑ p : G.Production R, m R p / (G.n R : ℝ) *
        (if G.mult R p (σ R p) ≠ 0 then (1 : ℝ) else 0)
      ≤ ∑ p : G.Production R, m R p / (G.n R : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hp : 0 ≤ m R p / (G.n R : ℝ) := div_nonneg (hm R p) hn.le
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact hp
    _ = 1 := by rw [← Finset.sum_div, hsum R, div_self hn.ne']

/-- **The leak of a share-weighted selection matrix.** At nonnegative shares summing to the
out-degree, a production that references nothing in `C` withdraws its whole share
from the mass row `R` sends into `C`. -/
theorem rowSum_selMatrixAt_le_one_sub (G : Skeleton V) (σ : (R : V) → G.Production R → V)
    {m : ∀ R, G.Production R → ℝ} (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hsum : G.IsShareNormalized m) {R : V} (p : G.Production R) {C : Finset V}
    (hp : ∀ S, G.mult R p S ≠ 0 → S ∉ C) :
    ∑ S ∈ C, G.selMatrixAt σ m R S ≤ 1 - m R p / (G.n R : ℝ) := by
  classical
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hind : ∑ S ∈ C, G.selMatrixAt σ m R S =
      ∑ S, G.selMatrixAt σ m R S * (if S ∈ C then 1 else 0) := by
    simp [mul_ite, Finset.sum_ite_mem]
  rw [hind, sum_selMatrixAt_mul]
  set f : G.Production R → ℝ := fun q => m R q / (G.n R : ℝ) *
    (if G.mult R q (σ R q) ≠ 0 then (if σ R q ∈ C then (1 : ℝ) else 0) else 0)
    with hf
  have hfp : f p = 0 := by
    simp only [hf]
    by_cases hgood : G.mult R p (σ R p) ≠ 0
    · rw [if_pos hgood, if_neg (hp _ hgood), mul_zero]
    · rw [if_neg hgood, mul_zero]
  have hfle : ∀ q, f q ≤ m R q / (G.n R : ℝ) := by
    intro q
    have hq : 0 ≤ m R q / (G.n R : ℝ) := div_nonneg (hm R q) hn.le
    simp only [hf]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact hq
    · rw [mul_zero]; exact hq
  calc ∑ q, f q = f p + ∑ q ∈ Finset.univ.erase p, f q :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
    _ ≤ 0 + ∑ q ∈ Finset.univ.erase p, m R q / (G.n R : ℝ) := by
        rw [hfp]
        exact add_le_add le_rfl (Finset.sum_le_sum fun q _ => hfle q)
    _ = 1 - m R p / (G.n R : ℝ) := by
        have htot : ∑ q, m R q / (G.n R : ℝ) = 1 := by
          rw [← Finset.sum_div, hsum R, div_self hn.ne']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at htot
        linarith

/-- **The closed-form ceiling for a share-weighted selection matrix.** On a productive skeleton, at
a share vector, `ρ(E_{σ,m}) ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}` for every selection. Here `m^wit_m` is
the witness share and `|V|` the number of rules. -/
theorem realRadius_selMatrixAt_le_leakBound (G : Skeleton V) (hG : G.Productive)
    (σ : (R : V) → G.Production R → V) {m : ∀ R, G.Production R → ℝ} (hm : G.IsShareVector m) :
    realRadius (G.selMatrixAt σ m) ≤ leakBound (G.witnessShare m) (Fintype.card V) := by
  classical
  have hθ0 : 0 ≤ G.witnessShare m := witnessShare_nonneg G fun R p => (hm.1 R p).le
  have hθ1 : G.witnessShare m ≤ 1 := witnessShare_le_one G hm
  by_cases hlive : Nonempty V
  · obtain ⟨R₀⟩ := hlive
    have hV : Nonempty V := ⟨R₀⟩
    obtain ⟨c, hc, hcle⟩ := exists_isWitnessChoice_witnessShare_le hG m
    refine realRadius_le_leakBound_of_deficient_mulVec
      (selMatrixAt_nonneg G σ fun R p => (hm.1 R p).le) (fun _ => one_pos)
      (witnessShare_pos hG hm.1) hθ1 (fun i => ?_) fun C hC => ?_
    · rw [Matrix.mulVec_apply_eq_sum]
      simpa using rowSum_selMatrixAt_le_one G σ (fun R p => (hm.1 R p).le) hm.2 i
    · obtain ⟨R, hRC, hp⟩ := exists_mem_forall_mult_notMem hc hC
      refine ⟨R, hRC, ?_⟩
      have hle := rowSum_selMatrixAt_le_one_sub G σ (fun R p => (hm.1 R p).le) hm.2
        (c R) hp
      have hθ := hcle R
      simpa using hle.trans (by linarith)
  · exact realRadius_le_of_forall_eq_zero (fun i _ => (hlive ⟨i⟩).elim)
      (leakBound_nonneg hθ0 hθ1 _)

/-- **The selection bound under the closed-form ceiling.** On a productive skeleton, at a share
vector, `ρ_sel(G, m) ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}`. Here `m^wit_m` is the witness share and `|V|`
the number of rules. -/
theorem selectionBound_le_leakBound (G : Skeleton V) (hG : G.Productive)
    {m : ∀ R, G.Production R → ℝ} (hm : G.IsShareVector m) :
    G.selectionBound m ≤ leakBound (G.witnessShare m) (Fintype.card V) := by
  rw [selectionBound_eq]
  exact Real.iSup_le (fun σ => realRadius_selMatrixAt_le_leakBound G hG σ.1 hm)
    (leakBound_nonneg (witnessShare_nonneg G fun R p => (hm.1 R p).le)
      (witnessShare_le_one G hm) _)

/-! ### The mean matrix of the pricing output -/

omit [DecidableEq V] in
/-- **The per-production ceiling at shares.** At a positive charge, nonnegative shares and a
nonnegative state `x`, a production contributes at most its share `m_p·x(R)/n_R` to the `x`-weighted
row mass, whatever set of referenced rules is being measured. -/
theorem chargedPAtShares_mul_sum_le (G : Skeleton V) {γ m : ∀ R, G.Production R → ℝ} {x : V
    → ℝ}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hx : ∀ S, 0 ≤ x S)
    {R : V} (p : G.Production R) (C : Finset V) :
    G.chargedPAtShares γ m x p * ∑ S ∈ C, (G.mult R p S : ℝ) * x S ≤ m R p * x R / (G.n R : ℝ) := by
  have hc : 0 < G.prodCharge γ x p := ChargedSolveDynamics.prodCharge_pos hγ hx p
  have hP : 0 ≤ G.chargedPAtShares γ m x p :=
    div_nonneg (mul_nonneg (hm R p) (hx R)) (mul_nonneg (Nat.cast_nonneg _) hc.le)
  have hle : ∑ S ∈ C, (G.mult R p S : ℝ) * x S ≤ G.prodCharge γ x p := by
    have hsub : ∑ S ∈ C, (G.mult R p S : ℝ) * x S ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        fun S _ _ => mul_nonneg (Nat.cast_nonneg _) (hx S)
    have hγp := hγ R p
    rw [prodCharge]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left hle hP) (le_of_eq ?_)
  rw [chargedPAtShares, div_mul_eq_mul_div, mul_comm (G.n R : ℝ) (G.prodCharge γ x p),
    ← div_div, mul_div_assoc, div_self hc.ne', mul_one]

omit [DecidableEq V] in
/-- **Subinvariance of the state.** At a positive charge and a share vector the state that
defines the pricing output is subinvariant for the mean matrix, at every nonnegative state and
with no fixed-point hypothesis. -/
theorem sum_meanMatrix_chargedPAtShares_mul_le (G : Skeleton V) {γ m : ∀ R, G.Production R
    → ℝ}
    {x : V → ℝ} (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hx : ∀ S, 0 ≤ x S) (hsum : G.IsShareNormalized m) (R : V) :
    ∑ S, (G.meanMatrix fun _ p => G.chargedPAtShares γ m x p) R S * x S ≤ x R := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (G.n_pos R)
  rw [sum_meanMatrix_mul_eq]
  calc ∑ p : G.Production R, G.chargedPAtShares γ m x p * ∑ S, (G.mult R p S : ℝ) * x S
      ≤ ∑ p : G.Production R, m R p * x R / (G.n R : ℝ) :=
        Finset.sum_le_sum fun p _ => chargedPAtShares_mul_sum_le G hγ hm hx p Finset.univ
    _ = x R := by
        rw [← Finset.sum_div, ← Finset.sum_mul, hsum R]
        field_simp

omit [DecidableEq V] in
/-- **The leak of the mean matrix.** A production referencing nothing in `C` withdraws its whole
share from the `x`-weighted mass row `R` sends into `C`. Here `γ` is a positive charge, `m`
nonnegative shares with `Σ_p m_p = n_R` at every rule, and `x` a nonnegative state. -/
theorem sum_meanMatrix_chargedPAtShares_mul_le_of_avoiding (G : Skeleton V)
    {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ} (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hx : ∀ S, 0 ≤ x S) (hsum : G.IsShareNormalized m)
    {R : V} (p : G.Production R) {C : Finset V}
    (hp : ∀ S, G.mult R p S ≠ 0 → S ∉ C) :
    ∑ S ∈ C, (G.meanMatrix fun _ q => G.chargedPAtShares γ m x q) R S * x S
      ≤ (1 - m R p / (G.n R : ℝ)) * x R := by
  classical
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hzero : G.chargedPAtShares γ m x p * ∑ S ∈ C, (G.mult R p S : ℝ) * x S = 0 := by
    rw [Finset.sum_eq_zero fun S hS => ?_, mul_zero]
    by_cases hmS : G.mult R p S = 0
    · rw [hmS, Nat.cast_zero, zero_mul]
    · exact absurd hS (hp S hmS)
  rw [sum_meanMatrix_mul_eq,
    ← Finset.add_sum_erase _ (fun q : G.Production R => G.chargedPAtShares γ m x q *
      ∑ S ∈ C, (G.mult R q S : ℝ) * x S) (Finset.mem_univ p), hzero, zero_add]
  calc ∑ q ∈ Finset.univ.erase p, G.chargedPAtShares γ m x q * ∑ S ∈ C, (G.mult R q S : ℝ) * x S
      ≤ ∑ q ∈ Finset.univ.erase p, m R q * x R / (G.n R : ℝ) :=
        Finset.sum_le_sum fun q _ => chargedPAtShares_mul_sum_le G hγ hm hx q C
    _ = (1 - m R p / (G.n R : ℝ)) * x R := by
        have htot : ∑ q : G.Production R, m R q * x R / (G.n R : ℝ) = x R := by
          rw [← Finset.sum_div, ← Finset.sum_mul, hsum R]
          field_simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at htot
        have hval : m R p * x R / (G.n R : ℝ) = m R p / (G.n R : ℝ) * x R := by ring
        linarith [htot, hval]

/-- **The closed-form ceiling for the mean matrix at the from-zero solve.** On a productive
skeleton, at a share vector and at every positive charge,
`ρ(M_{γ,m}) ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}`. Here `m^wit_m` is the witness share and `|V|` the
number of rules. -/
theorem realRadius_ceilingMeanMatrix_le_leakBound (G : Skeleton V) (hG : G.Productive)
    {m : ∀ R, G.Production R → ℝ} (hm : G.IsShareVector m) {γ : ∀ R, G.Production R → ℝ}
    (hγ : G.IsPositiveCharge γ) :
    realRadius (G.ceilingMeanMatrix γ m) ≤ leakBound (G.witnessShare m) (Fintype.card V) := by
  classical
  have hθ0 : 0 ≤ G.witnessShare m := witnessShare_nonneg G fun R p => (hm.1 R p).le
  have hθ1 : G.witnessShare m ≤ 1 := witnessShare_le_one G hm
  set Γ : V → ℝ := G.chargedLfp γ m with hΓdef
  have hfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hΓ0 : ∀ S, 0 ≤ Γ S := hfix.1
  have hMnn : ∀ i j, 0 ≤ G.ceilingMeanMatrix γ m i j := fun i j =>
    Finset.sum_nonneg fun p _ => mul_nonneg
      (div_nonneg (mul_nonneg (hm.1 i p).le (hΓ0 i))
        (mul_nonneg (Nat.cast_nonneg _)
          (ChargedSolveDynamics.prodCharge_pos hγ hΓ0 p).le)) (Nat.cast_nonneg _)
  by_cases hlive : Nonempty V
  · obtain ⟨R₀⟩ := hlive
    have hV : Nonempty V := ⟨R₀⟩
    obtain ⟨c, hc, hcle⟩ := exists_isWitnessChoice_witnessShare_le hG m
    have hΓpos : ∀ S, 0 < Γ S := fun S => by
      rw [← hfix.2 S]
      exact chargedPhiAtShares_pos hm.1 fun p => ChargedSolveDynamics.prodCharge_pos hγ hΓ0 p
    refine realRadius_le_leakBound_of_deficient_mulVec hMnn hΓpos
      (witnessShare_pos hG hm.1) hθ1 (fun i => ?_) fun C hC => ?_
    · rw [Matrix.mulVec_apply_eq_sum]
      exact sum_meanMatrix_chargedPAtShares_mul_le G hγ (fun R p => (hm.1 R p).le)
        hΓ0 hm.2 i
    · obtain ⟨R, hRC, hp⟩ := exists_mem_forall_mult_notMem hc hC
      refine ⟨R, hRC, ?_⟩
      have hle := sum_meanMatrix_chargedPAtShares_mul_le_of_avoiding G hγ
        (fun R p => (hm.1 R p).le) hΓ0 hm.2 (c R) hp
      have hθ := hcle R
      refine le_trans hle (mul_le_mul_of_nonneg_right (by linarith) (hΓ0 R))
  · exact realRadius_le_of_forall_eq_zero (fun i _ => (hlive ⟨i⟩).elim)
      (leakBound_nonneg hθ0 hθ1 _)

/-- **The ceiling at shares, in closed form.** On a productive skeleton, at a share vector, every
positive charge has `ρ(M_{γ,m}) ≤ (1 − (m^wit_m)^{|V|})^{1/|V|}`. Here `M_{γ,m}` is the mean matrix
at the from-zero solve, `m^wit_m` is the witness share and `|V|` the number of rules. -/
theorem ceilingBoundedBy_leakBound (G : Skeleton V) (hG : G.Productive)
    {m : ∀ R, G.Production R → ℝ} (hm : G.IsShareVector m) :
    G.CeilingBoundedBy m (leakBound (G.witnessShare m) (Fintype.card V)) :=
  fun _ hγ => realRadius_ceilingMeanMatrix_le_leakBound G hG hm hγ

/-! ### The explicit ceilings -/

/-- **The explicit ceiling at a share vector.** On a productive skeleton, at a share vector `m`, the
spectral radius of the mean matrix at every positive charge and the selection bound are both at most
`(1 − (m^wit_m)^{|V|})^{1/|V|}`. -/
theorem ceiling_explicit (G : Skeleton V) (hG : G.Productive) (m : G.ProdFun)
    (hm : G.IsShareVector m) :
    G.CeilingBoundedBy m
        ((1 - G.witnessShare m ^ Fintype.card V) ^ ((Fintype.card V : ℝ)⁻¹)) ∧
      G.selectionBound m ≤
        (1 - G.witnessShare m ^ Fintype.card V) ^ ((Fintype.card V : ℝ)⁻¹) :=
  ⟨ceilingBoundedBy_leakBound G hG hm, selectionBound_le_leakBound G hG hm⟩

omit [DecidableEq V] in
/-- **The equal shares give every rule the share `1/n_R`**, so the witness share is at least the
reciprocal of the largest out-degree. Here `G` is productive. -/
theorem inv_maxDeg_le_witnessShare (G : Skeleton V) (hG : G.Productive) :
    1 / (G.maxDeg : ℝ) ≤ G.witnessShare G.equalShares := by
  classical
  by_cases hlive : Nonempty V
  · obtain ⟨R₀⟩ := hlive
    obtain ⟨c₀, hc₀⟩ := exists_isWitnessChoice hG
    have hne : Nonempty V := ⟨R₀⟩
    have hstep : ∀ R : V,
        1 / (G.maxDeg : ℝ) ≤ G.equalShares R (c₀ R) / (G.n R : ℝ) := by
      intro R
      have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.mpr (G.n_pos R)
      have hle : (G.n R : ℝ) ≤ (G.maxDeg : ℝ) := by exact_mod_cast G.n_le_maxDeg R
      have : (1 : ℝ) / (G.maxDeg : ℝ) ≤ 1 / (G.n R : ℝ) := one_div_le_one_div_of_le hn hle
      simpa [equalShares, unitCharge, one_div] using this
    refine le_trans (le_ciInf hstep) ?_
    rw [witnessShare_eq]
    exact le_ciSup (f := fun c : {c : (R : V) → G.Production R //
      G.IsWitnessChoice c} =>
        ⨅ R : V, G.equalShares R (c.1 R) / (G.n R : ℝ))
      (Finite.bddAbove_range _) ⟨c₀, hc₀⟩
  · have hmax : G.maxDeg = 0 := by
      refine Nat.le_zero.mp (Finset.sup_le fun R _ => ?_)
      exact (hlive ⟨R⟩).elim
    rw [hmax, Nat.cast_zero, div_zero]
    exact witnessShare_nonneg G fun _ _ => zero_le_one

omit [DecidableEq V] in
/-- The leak ceiling at the reciprocal of the largest out-degree, written with the out-degree
inside the power. -/
theorem leakBound_inv_maxDeg (G : Skeleton V) :
    leakBound (1 / (G.maxDeg : ℝ)) (Fintype.card V)
      = (1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹) := by
  rw [leakBound, one_div, inv_pow]

/-- **The explicit ceiling at equal shares.** On a productive skeleton the witness share at equal
shares is at least `1/n_max`, `n_max` the largest out-degree, and the ceiling at equal shares — both
the per-charge bound and the supremum over charges — is at most `(1 − n_max^{−|V|})^{1/|V|}` (`|V|`
the number of rules), a constant of the skeleton alone. -/
theorem ceiling_explicit_equalShares (G : Skeleton V) (hG : G.Productive) :
    1 / (G.maxDeg : ℝ) ≤ G.witnessShare G.equalShares ∧
      G.CeilingBoundedBy G.equalShares
        ((1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹)) ∧
      G.ceilingConst G.equalShares ≤
        (1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹) := by
  classical
  have hone : G.IsShareVector G.equalShares := ⟨fun _ _ => one_pos, G.isShareNormalized_one⟩
  have hlow : 1 / (G.maxDeg : ℝ) ≤ G.witnessShare G.equalShares :=
    inv_maxDeg_le_witnessShare G hG
  have h0 : (0 : ℝ) ≤ 1 / (G.maxDeg : ℝ) := by positivity
  have hθ1 : G.witnessShare G.equalShares ≤ 1 := witnessShare_le_one G hone
  have hchain : leakBound (G.witnessShare G.equalShares) (Fintype.card V)
      ≤ (1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹) := by
    rw [← leakBound_inv_maxDeg G]
    exact leakBound_anti h0 hlow hθ1 _
  have hnn : (0 : ℝ) ≤ (1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹) :=
    le_trans (leakBound_nonneg (witnessShare_nonneg G fun _ _ => zero_le_one) hθ1 _) hchain
  have hbound : ∀ γ : ∀ R, G.Production R → ℝ, G.IsPositiveCharge γ →
      realRadius (G.ceilingMeanMatrix γ G.equalShares)
        ≤ (1 - ((G.maxDeg : ℝ) ^ Fintype.card V)⁻¹) ^ ((Fintype.card V : ℝ)⁻¹) :=
    fun γ hγ => le_trans (realRadius_ceilingMeanMatrix_le_leakBound G hG hone hγ) hchain
  refine ⟨hlow, hbound, ?_⟩
  rw [ceilingConst_eq]
  exact Real.iSup_le (fun γ => hbound γ.1 γ.2) hnn

end ShareCeilingFence

end PricedGrammars
