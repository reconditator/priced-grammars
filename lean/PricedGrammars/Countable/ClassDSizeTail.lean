/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.DoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.LeftInvariantMeasure
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Countable.BlockSizeTail
import PricedGrammars.Countable.ClassDCells
import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.DerivationSecondMoment
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LightBlock

/-!
# The size tail of class D at Perron root one

For a law `Q` of class D (`CountableSkeleton.IsClassD`) whose bounded Perron vector `v` has root
`ρ_pf = 1`, and a left eigenvector `u` normalised by `⟨u, v⟩ = 1`: at every rule `R` the law
finishes from `R` and `√n · Q_R(|τ| > n) → v(R) · √(Σ_T u(T) / (π B))`, `B = ⟨u, sq(v)⟩` with
`sq(x)(T) = 𝔼_T Σ_{i<j} x(ξᵢ) x(ξⱼ)` (`CountableSkeleton.pairMean`). The route is through the
blocks at `{R}`: every rule of class D is a hub, so the mean matrix has a taboo gap at `R`; the
block law at `{R}` is proper (the killed region has finite expected size), critical (the
first-return mass at an R-recurrent rule of root one is one), of mean size `Σ u / u(R)` (the taboo
row sums), and of second factorial moment `2B / (u(R) v(R)²)` (the second moment of the
`R`-leaves, whose first-entrance mean is `v / v(R)`); the block-tail theorem
`CountableSkeleton.tendsto_sqrt_mul_sizeTail_of_blockLaw` concludes.

## Main definitions

* `CountableSkeleton.pairMean` — `sq(x)`, the mean over the drawn production of the products of
  `x` over the unordered pairs of distinct references.

## Main results

* `CountableSkeleton.IsClassD.tendsto_sqrt_mul_sizeTail` — the size tail of class D at
  `ρ_pf = 1`, at every rule, with the finishing.
* `CountableSkeleton.tsum_blockLaw_mul_blockMult_sq` — the second moment of the `o`-leaves of a
  block as a potential under the taboo kernel; any law whose block law at `{o}` is proper.
* `CountableSkeleton.tsum_blockLaw_mul_descFactorial_ne_zero` — a positive finished mass forces a
  positive second factorial moment of a proper block law of mean one.
* `CountableSkeleton.killedRegion_expectedCharge_mult` — the first-entrance mean as an
  expected charge of the killed region.
* `CountableSkeleton.pairMean_smul`, `CountableSkeleton.pairMean_le` — homogeneity and a bound
  under boundedly many references per production.

## Modeling decisions

* `u` is normalised as in `NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`; the
  constant `v(R) √(Σu / (π B))` does not depend on the scales of `u` and `v`.
* Masses and moments are in `[0, ∞]`; the constant is read in `ℝ` through `ENNReal.toReal`, and
  `Σ u` and `B` are shown finite and positive inside the proof.

## Scope

* Only the root `ρ_pf = 1`; the convergence is at each rule, not uniform in the rule.
* The local form of the size law is not proved here.

## Tags

countable skeleton, class D, size tail, Kolmogorov, Perron vector, block, taboo gap
-/

@[expose] public section

noncomputable section

open Filter Topology Real
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The first-entrance mean** at `o` as an expected charge of the killed region: the expected
number of `o`-leaves of the block below `S` (the killed region at `{o}` charging each node its
references to `o`) is `Σ_n (T^n M)(S, o)`, `M` the mean matrix and `T` its taboo kernel at `o`;
for every row function. -/
theorem killedRegion_expectedCharge_mult (Q : ∀ R, G.Production R → ℝ≥0∞) (o S : V) :
    (G.killedRegion {o}).expectedCharge (fun T p => (G.mult T p o : ℝ≥0)) Q S =
      ∑' n, ((G.meanMatrix Q).taboo {o} ^ n * G.meanMatrix Q) S o := by
  rw [expectedCharge_apply, meanMatrix_killedRegion]
  refine tsum_congr fun n => ?_
  have hc : (G.killedRegion {o}).chargePerNode (fun T p => (G.mult T p o : ℝ≥0)) Q =
      fun T => G.meanMatrix Q T o * 1 := by
    funext T
    rw [chargePerNode_apply, meanMatrix_apply, mul_one]
    exact tsum_congr fun p => by simp
  rw [hc, NonnegKernel.smul_column, mul_one]

open Classical in
/-- **The pair mean** `sq(x)(T) = 𝔼_T Σ_{i<j} x(ξᵢ) x(ξⱼ)`: the row average over the drawn
production of half the sum over its ordered pairs of distinct references of `x` at both
rules. -/
def pairMean (Q : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (T : V) : ℝ≥0∞ :=
  (∑' p, Q T p * ∑ S ∈ (G.mult T p).support, ∑ S' ∈ (G.mult T p).support,
    ((G.mult T p S * (G.mult T p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * x S * x S') / 2

open Classical in
/-- The references of a production in the killed region at `{o}` are its references other
than `o`. -/
theorem support_killedRegion_mult (o T : V) (p : G.Production T) :
    ((G.killedRegion {o}).mult T p).support = (G.mult T p).support.erase o := by
  ext S
  by_cases h : S = o <;> simp [h]

open Classical in
/-- **The pair count at a production, split at a core rule `o`**: with `c = c_p(o)` and `h`
replaced by `1` at `o`, the killed region's square-and-pairs term
`c² + 2c Σ_{S ≠ o} c_p(S) h(S) + Σ_{S, S' ≠ o} c_p(S)(c_p(S') - [S = S']) h(S) h(S')` equals
`c + Σ_{S, S'} c_p(S)(c_p(S') - [S = S']) ĥ(S) ĥ(S')`. -/
theorem killedRegion_sqTerm_eq (o : V) {T : V} (p : G.Production T) (h : V → ℝ≥0∞) :
    ((G.mult T p o : ℝ≥0) : ℝ≥0∞) ^ 2 +
        2 * ((G.mult T p o : ℝ≥0) : ℝ≥0∞) * ∑ S ∈ ((G.killedRegion {o}).mult T p).support,
          ((G.killedRegion {o}).mult T p S : ℝ≥0∞) * h S +
        ∑ S ∈ ((G.killedRegion {o}).mult T p).support,
          ∑ S' ∈ ((G.killedRegion {o}).mult T p).support,
            (((G.killedRegion {o}).mult T p S * ((G.killedRegion {o}).mult T p S' -
              if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * h S * h S' =
      (G.mult T p o : ℝ≥0∞) + ∑ S ∈ (G.mult T p).support, ∑ S' ∈ (G.mult T p).support,
        ((G.mult T p S * (G.mult T p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) *
          (if S = o then 1 else h S) * (if S' = o then 1 else h S') := by
  set b := G.mult T p with hb
  set A := b.support with hA
  have hk : ∀ S ∈ A.erase o, (G.killedRegion {o}).mult T p S = b S := fun S hS => by
    rw [killedRegion_mult_apply, if_neg (by simpa using Finset.ne_of_mem_erase hS)]
  have hs1 : ∑ S ∈ A.erase o, ((G.killedRegion {o}).mult T p S : ℝ≥0∞) * h S =
      ∑ S ∈ A.erase o, (b S : ℝ≥0∞) * h S :=
    Finset.sum_congr rfl fun S hS => by rw [hk S hS]
  have hs2 : ∑ S ∈ A.erase o, ∑ S' ∈ A.erase o,
      (((G.killedRegion {o}).mult T p S * ((G.killedRegion {o}).mult T p S' -
        if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * h S * h S' =
      ∑ S ∈ A.erase o, ∑ S' ∈ A.erase o,
        ((b S * (b S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * h S * h S' :=
    Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun S' hS' => by
      rw [hk S hS, hk S' hS']
  rw [support_killedRegion_mult, ← hA, hs1, hs2]
  have hne : ∀ S ∈ A.erase o, (if S = o then (1 : ℝ≥0∞) else h S) = h S := fun S hS =>
    if_neg (Finset.ne_of_mem_erase hS)
  by_cases ho : o ∈ A
  · set F : V → V → ℝ≥0∞ := fun S S' =>
      ((b S * (b S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) *
        (if S = o then 1 else h S) * (if S' = o then 1 else h S') with hF
    have hsplit : ∑ S ∈ A, ∑ S' ∈ A, F S S' = F o o + ∑ S' ∈ A.erase o, F o S' +
        (∑ S ∈ A.erase o, F S o + ∑ S ∈ A.erase o, ∑ S' ∈ A.erase o, F S S') := by
      rw [← Finset.add_sum_erase _ _ ho, ← Finset.add_sum_erase _ _ ho]
      rw [Finset.sum_congr rfl fun S _ => (Finset.add_sum_erase A (F S) ho).symm,
        Finset.sum_add_distrib]
    have hoo : F o o = ((b o * (b o - 1) : ℕ) : ℝ≥0∞) := by simp [hF]
    have hoS : ∑ S' ∈ A.erase o, F o S' = (b o : ℝ≥0∞) * ∑ S ∈ A.erase o, (b S : ℝ≥0∞) * h S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      have hne' : S' ≠ o := Finset.ne_of_mem_erase hS'
      simp [hF, hne', Ne.symm hne']
      ring
    have hSo : ∑ S ∈ A.erase o, F S o = (b o : ℝ≥0∞) * ∑ S ∈ A.erase o, (b S : ℝ≥0∞) * h S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne' : S ≠ o := Finset.ne_of_mem_erase hS
      simp [hF, hne']
      ring
    have hSS : ∑ S ∈ A.erase o, ∑ S' ∈ A.erase o, F S S' = ∑ S ∈ A.erase o, ∑ S' ∈ A.erase o,
        ((b S * (b S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * h S * h S' :=
      Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun S' hS' => by
        simp only [hF]
        rw [hne S hS, hne S' hS']
    have hcast : ((b o * (b o - 1) : ℕ) : ℝ≥0∞) + (b o : ℝ≥0∞) = (b o : ℝ≥0∞) ^ 2 := by
      have : b o * (b o - 1) + b o = b o * b o := by
        rcases Nat.eq_zero_or_pos (b o) with h0 | h0
        · rw [h0]
        · rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h0)]
      rw [← Nat.cast_add, this, Nat.cast_mul, sq]
    change _ = (b o : ℝ≥0∞) + ∑ S ∈ A, ∑ S' ∈ A, F S S'
    rw [hsplit, hoo, hoS, hSo, hSS, ENNReal.coe_natCast, ← hcast]
    ring
  · have hAe : A.erase o = A := Finset.erase_eq_of_notMem ho
    have hbo : b o = 0 := Finsupp.notMem_support_iff.mp ho
    rw [hAe] at hne ⊢
    rw [hbo]
    simp only [Nat.cast_zero, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun S' hS' => ?_
    rw [hne S hS, hne S' hS']

open Classical in
/-- **The second moment of the number of `o`-leaves of a block**: for a law whose block law at
`{o}` from `o` is proper, `Σ_blk Q^{{o}}(blk)·c_blk(o)² = Σ_n (Tⁿ d)(o)` with `T` the taboo
kernel at `o` and `d(T) = M(T, o) + 2·sq(ĥ)(T)`, where `ĥ` is the first-entrance mean
`Σ_n (Tⁿ M)(·, o)` off `o` and `1` at `o`. -/
theorem tsum_blockLaw_mul_blockMult_sq (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1) :
    ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk * (G.blockMult {o} blk o : ℝ≥0∞) ^ 2 =
      ((G.meanMatrix Q.rows).taboo {o}).potential (fun T => G.meanMatrix Q.rows T o +
        2 * G.pairMean Q.rows (fun S => if S = o then 1 else
          ∑' n, ((G.meanMatrix Q.rows).taboo {o} ^ n * G.meanMatrix Q.rows) S o) T) o := by
  have hR : (G.killedRegion {o}).extinctionVector (Q.toKilledRegion {o}).rows o = 1 := by
    rw [ProperLaw.toKilledRegion_rows, ← congrFun (rowMass_eq_extinctionVector Q.rows {o}) o]
    exact hrow
  have h := tsum_derivMass_mul_accumulatedCharge_sq_eq (G := G.killedRegion {o})
    (fun T p => (G.mult T p o : ℝ≥0)) (Q.toKilledRegion {o}) hR
  rw [ProperLaw.toKilledRegion_rows, meanMatrix_killedRegion] at h
  simp only [blockLaw]
  simp_rw [coe_blockMult_eq_accumulatedCharge {o} (Set.mem_singleton o)]
  rw [h]
  congr 1
  funext T
  have hd : (G.killedRegion {o}).expectedCharge (fun T p => (G.mult T p o : ℝ≥0)) Q.rows =
      fun S => ∑' n, ((G.meanMatrix Q.rows).taboo {o} ^ n * G.meanMatrix Q.rows) S o :=
    funext fun S => killedRegion_expectedCharge_mult Q.rows o S
  rw [hd, chargeSqPerNode, pairMean, meanMatrix_apply,
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.tsum_add]
  refine tsum_congr fun p => ?_
  rw [killedRegion_sqTerm_eq, mul_add]

/-- **A block law of mean one with no spread forbids finishing**: if the block law at `{o}`
from `o` is proper with mean number of `o`-leaves one and second factorial moment zero, then no
finite derivation from `o` has positive mass. Contrapositive form: a positive finished mass at
`o` makes the second factorial moment positive. -/
theorem tsum_blockLaw_mul_descFactorial_ne_zero (Q : G.ProperLaw) (o : V)
    (hrow : G.rowMass Q.rows {o} o = 1)
    (hmean : ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      (G.blockMult {o} blk o : ℝ≥0∞) = 1)
    (hfin : ∑' τ : G.Derivation o, G.derivMass Q.rows τ ≠ 0) :
    ∑' blk : G.Block {o} o, G.blockLaw Q.rows {o} o blk *
      ((G.blockMult {o} blk o * (G.blockMult {o} blk o - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by
  intro h0
  set bl := fun blk : G.Block {o} o => G.blockLaw Q.rows {o} o blk with hbl
  set N := fun blk : G.Block {o} o => G.blockMult {o} blk o with hN
  have hrow' : ∑' blk, bl blk = 1 := hrow
  have hmean' : ∑' b, bl b * (N b : ℝ≥0∞) = 1 := hmean
  have hle1 : ∀ blk, bl blk ≠ 0 → N blk ≤ 1 := by
    intro blk hb
    have := ENNReal.tsum_eq_zero.1 h0 blk
    rw [mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hb
    · have : N blk * (N blk - 1) = 0 := by exact_mod_cast h
      rcases Nat.mul_eq_zero.1 this with h' | h' <;> omega
  have heq1 : ∀ blk, bl blk ≠ 0 → N blk = 1 := by
    intro blk hb
    refine le_antisymm (hle1 blk hb) (Nat.one_le_iff_ne_zero.2 fun hz => ?_)
    have hlt : ∑' b, bl b * (N b : ℝ≥0∞) < ∑' b, bl b :=
      ENNReal.tsum_lt_tsum (i := blk) (by rw [hmean']; exact ENNReal.one_ne_top)
        (fun b => by
          by_cases hb' : bl b = 0
          · rw [hb', zero_mul]
          · exact mul_le_of_le_one_right' (by exact_mod_cast hle1 b hb'))
        (by rw [hz, Nat.cast_zero, mul_zero]; exact pos_iff_ne_zero.2 hb)
    rw [hrow'] at hlt
    rw [hmean'] at hlt
    exact lt_irrefl _ hlt
  have hne : Nonempty (G.Block {o} o) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [tsum_empty] at hrow'
    exact zero_ne_one hrow'
  set x : ℝ≥0∞ := 2⁻¹ with hx
  have hx1 : x ≤ 1 := ENNReal.inv_le_one.2 one_le_two
  set F := ∑' τ : G.Derivation o, G.derivMass Q.rows τ * x ^ τ.nodeCount with hF
  have hFle : F ≤ 1 := (ENNReal.tsum_le_tsum fun τ =>
    mul_le_of_le_one_right' (pow_le_one₀ zero_le hx1)).trans (tsum_derivMass_le_one Q o)
  have hFne : F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hFle
  have hfix := tsum_derivMass_mul_pow_nodeCount_eq Q.rows o hne x
  rw [← hF] at hfix
  have hFhalf : F ≤ x * F := by
    calc F = ∑' blk, bl blk * x ^ Derivation.nodeCount blk * F ^ N blk := hfix
      _ ≤ ∑' blk, bl blk * (x * F) := ENNReal.tsum_le_tsum fun blk => by
          by_cases hb : bl blk = 0
          · rw [hb, zero_mul, zero_mul, zero_mul]
          · rw [heq1 blk hb, pow_one, mul_assoc]
            refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
            calc x ^ Derivation.nodeCount blk ≤ x ^ 1 :=
                  pow_le_pow_of_le_one zero_le hx1 (Derivation.one_le_nodeCount blk)
              _ = x := pow_one x
      _ = x * F := by rw [ENNReal.tsum_mul_right, hrow', one_mul]
  have hF0 : F = 0 := by
    by_contra hF0
    have hxlt : x < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
    have h2 : x * F < F := by
      have := ENNReal.mul_lt_mul_right hF0 hFne hxlt
      rwa [mul_one, mul_comm] at this
    exact absurd hFhalf (not_le.2 h2)
  refine hfin (ENNReal.tsum_eq_zero.2 fun τ => ?_)
  have := ENNReal.tsum_eq_zero.1 hF0 τ
  rw [mul_eq_zero] at this
  rcases this with h | h
  · exact h
  · exact absurd h (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))

/-- The pair mean is homogeneous of degree two in the vector. -/
theorem pairMean_smul (Q : ∀ R, G.Production R → ℝ≥0∞) (c : ℝ≥0∞) (x : V → ℝ≥0∞) (T : V) :
    G.pairMean Q (c • x) T = c ^ 2 * G.pairMean Q x T := by
  simp only [pairMean, Pi.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun p => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => by ring

/-- With at most `bd` references per production and `x ≤ B`, the pair mean of a law is at most
`bd²·B²`. -/
theorem pairMean_le (Q : G.ProperLaw) {bd : ℕ} (hbd : G.RefsBoundedBy bd) {x : V → ℝ≥0∞}
    {B : ℝ≥0∞} (hx : ∀ S, x S ≤ B) (T : V) :
    G.pairMean Q.rows x T ≤ (bd : ℝ≥0∞) ^ 2 * B ^ 2 := by
  classical
  refine le_trans (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' one_le_two)) ?_
  calc ∑' p, Q.rows T p * ∑ S ∈ (G.mult T p).support, ∑ S' ∈ (G.mult T p).support,
        ((G.mult T p S * (G.mult T p S' - if S = S' then 1 else 0) : ℕ) : ℝ≥0∞) * x S * x S'
      ≤ ∑' p, Q.rows T p * ((bd : ℝ≥0∞) ^ 2 * B ^ 2) := ENNReal.tsum_le_tsum fun p => by
        refine mul_le_mul' le_rfl ?_
        calc _ ≤ ∑ S ∈ (G.mult T p).support, ∑ S' ∈ (G.mult T p).support,
              (G.mult T p S : ℝ≥0∞) * G.mult T p S' * B ^ 2 :=
              Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun S' _ => by
                rw [sq, ← mul_assoc]
                refine mul_le_mul' (mul_le_mul' ?_ (hx S)) (hx S')
                exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = ((G.refCount p : ℝ≥0∞)) ^ 2 * B ^ 2 := by
              rw [refCount, Finsupp.degree_apply, Nat.cast_sum, sq (∑ _ ∈ _, _), Finset.sum_mul_sum,
                Finset.sum_mul]
              exact Finset.sum_congr rfl fun S _ => by rw [Finset.sum_mul]
          _ ≤ _ := by
              gcongr
              exact_mod_cast hbd T p
    _ = (bd : ℝ≥0∞) ^ 2 * B ^ 2 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]

/-- **The mean number of `R`-leaves of a block is one**: if the block law at `{R}` from `R` has
mass one and the first-return mass of the mean matrix at `R` is one. -/
private theorem tsum_blockLaw_mul_blockMult_eq_one (Q : G.ProperLaw) (R : V)
    (hrow : G.rowMass Q.rows {R} R = 1)
    (hF1 : PowerSeries.evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries R) 1 = 1) :
    ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
      (G.blockMult {R} blk R : ℝ≥0∞) = 1 := by
  classical
  have := tsum_blockLaw_mul_blockMult_eq Q {R} ⟨R, rfl⟩ ⟨R, rfl⟩ hrow
  rw [this, firstEntranceKernel_meanMatrix_apply, killedRegion_expectedCharge_mult, ← hF1,
    NonnegKernel.firstReturnSeries, NonnegKernel.evalENNReal_firstPassageSeries_eq]
  simp

/-- **The blocks at a rule of unit first-return mass.** If the first-return mass of the mean
matrix at `R` is one and the taboo row sum `E` at `R` is finite, then the block law at `{R}` from
`R` has mass one, the mean number of `R`-leaves of a block is one, and the mean block size is
`E`. -/
private theorem rowMass_and_blockLaw_means_of_firstReturn_eq_one (Q : G.ProperLaw) (R : V)
    (hF1 : PowerSeries.evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries R) 1 = 1)
    (hbg : PowerSeries.evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries R) 1 ≠ ⊤) :
    G.rowMass Q.rows {R} R = 1 ∧
      ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
        (G.blockMult {R} blk R : ℝ≥0∞) = 1 ∧
      ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
        (Derivation.nodeCount blk : ℝ≥0∞) =
        PowerSeries.evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries R) 1 := by
  classical
  set E := PowerSeries.evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries R) 1 with hE
  -- the killed region at `{R}` finishes from `R`, with expected size `E`
  have hks : (G.killedRegion {R}).expectedSize Q.rows R = E := by
    rw [expectedSize_apply, meanMatrix_killedRegion, hE, PowerSeries.evalENNReal_apply]
    refine tsum_congr fun m => ?_
    rw [NonnegKernel.coeff_tabooRowSumSeries, one_pow, mul_one]
    rfl
  have hkq : (G.killedRegion {R}).extinctionVector Q.rows R = 1 := by
    have := extinctionVector_eq_one_of_expectedSize_ne_top (Q.toKilledRegion {R}) (R := R)
      (by rw [ProperLaw.toKilledRegion_rows, hks]; exact hbg)
    rwa [ProperLaw.toKilledRegion_rows] at this
  have hrow : G.rowMass Q.rows {R} R = 1 := by
    rw [rowMass_eq_extinctionVector]
    exact hkq
  -- the mean number of `R`-leaves of a block is the first-return mass, one
  have hmean : ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
      (G.blockMult {R} blk R : ℝ≥0∞) = 1 :=
    tsum_blockLaw_mul_blockMult_eq_one Q R hrow hF1
  -- the mean block size is `E`
  have hmb : ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
      (Derivation.nodeCount blk : ℝ≥0∞) = E := by
    have := tsum_derivMass_mul_nodeCount_eq (Q.toKilledRegion {R}) (R := R)
      (by rw [ProperLaw.toKilledRegion_rows]; exact hkq)
    rw [ProperLaw.toKilledRegion_rows, hks] at this
    exact this
  exact ⟨hrow, hmean, hmb⟩

open Classical in
/-- **The second factorial moment of the number of `R`-leaves of a block**: if the block law at
`{R}` from `R` has mass one and the first-return mass at `R` is one, then that moment is `2 Σ_T
u(T) sq(h)(T)`, where `h` is the first-passage vector to `R` of the mean matrix and `u` that of
its transpose. -/
private theorem tsum_blockLaw_mul_descFactorial_eq (Q : G.ProperLaw) (R : V)
    (hrow : G.rowMass Q.rows {R} R = 1)
    (hF1 : PowerSeries.evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries R) 1 = 1) :
    ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
        ((G.blockMult {R} blk R * (G.blockMult {R} blk R - 1) : ℕ) : ℝ≥0∞) =
      2 * ∑' T, (G.meanMatrix Q.rows).transpose.firstPassageVector R 1 T *
        G.pairMean Q.rows ((G.meanMatrix Q.rows).firstPassageVector R 1) T := by
  have hmean := tsum_blockLaw_mul_blockMult_eq_one Q R hrow hF1
  set h := (G.meanMatrix Q.rows).firstPassageVector R 1 with hh
  have hhat : (fun S => if S = R then (1 : ℝ≥0∞) else
      ∑' n, ((G.meanMatrix Q.rows).taboo {R} ^ n * G.meanMatrix Q.rows) S R) = h := by
    funext S
    by_cases hS : S = R
    · rw [if_pos hS, hS, hh, NonnegKernel.firstPassageVector_self]
    · rw [if_neg hS, hh, NonnegKernel.firstPassageVector_of_ne _ hS,
        NonnegKernel.evalENNReal_firstPassageSeries_eq]
      simp
  -- the second moment of the number of `R`-leaves
  set u' := (G.meanMatrix Q.rows).transpose.firstPassageVector R 1 with hu'
  set B2 := ∑' T, u' T * G.pairMean Q.rows h T with hB2
  have hsq : ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
      (G.blockMult {R} blk R : ℝ≥0∞) ^ 2 = 1 + 2 * B2 := by
    rw [tsum_blockLaw_mul_blockMult_sq Q R hrow, hhat]
    have hsplit : (fun T => G.meanMatrix Q.rows T R + 2 * G.pairMean Q.rows h T) =
        (fun T => G.meanMatrix Q.rows T R * 1) +
          ((G.pairMean Q.rows h) + (G.pairMean Q.rows h)) := by
      funext T
      simp only [Pi.add_apply, mul_one, two_mul]
    rw [hsplit, NonnegKernel.potential_add, NonnegKernel.potential_add, Pi.add_apply,
      Pi.add_apply, ← two_mul]
    congr 1
    · rw [NonnegKernel.potential_apply]
      simp_rw [NonnegKernel.smul_column, mul_one]
      rw [← hF1, NonnegKernel.firstReturnSeries, NonnegKernel.evalENNReal_firstPassageSeries_eq]
      simp
    · rw [NonnegKernel.potential_apply, hB2, hu',
        NonnegKernel.tsum_firstPassageVector_transpose_mul]
      simp
  -- the second factorial moment is `2 B₂`
  have hvar : ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
      ((G.blockMult {R} blk R * (G.blockMult {R} blk R - 1) : ℕ) : ℝ≥0∞) = 2 * B2 := by
    have hpt : ∀ blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
        (G.blockMult {R} blk R : ℝ≥0∞) ^ 2 =
        G.blockLaw Q.rows {R} R blk *
          ((G.blockMult {R} blk R * (G.blockMult {R} blk R - 1) : ℕ) : ℝ≥0∞) +
        G.blockLaw Q.rows {R} R blk * (G.blockMult {R} blk R : ℝ≥0∞) := by
      intro blk
      rw [← mul_add]
      congr 1
      set k := G.blockMult {R} blk R
      have : k * (k - 1) + k = k ^ 2 := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · simp [h0]
        · rw [sq, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h0)]
      exact_mod_cast this.symm
    have := hsq
    simp_rw [hpt] at this
    rw [ENNReal.tsum_add, hmean, add_comm] at this
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 this
  exact hvar

/-- **A left invariant vector vanishing at `R`** vanishes wherever the first-passage vector to `R`
does not: if `u K = u` and `u(R) = 0` then `u(i) h(i) = 0`, `h` the first-passage vector to `R`. -/
private theorem mul_firstPassageVector_eq_zero_of_transpose_smul_eq (K : NonnegKernel V) (R : V)
    {u : V → ℝ≥0∞} (hu : K.transpose • u = u) (h0 : u R = 0) (i : V) :
    u i * K.firstPassageVector R 1 i = 0 := by
  by_cases hi : i = R
  · rw [hi, h0, zero_mul]
  rw [NonnegKernel.firstPassageVector_of_ne _ hi,
    NonnegKernel.evalENNReal_firstPassageSeries_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  rw [one_pow, one_mul]
  have h1 : (K.transpose ^ (m + 1) • u) R = 0 := by
    rw [NonnegKernel.transpose_pow_smul_eq_of_transpose_smul_eq hu, h0]
  rw [NonnegKernel.smul_apply, ENNReal.tsum_eq_zero] at h1
  have h2 := h1 i
  rw [← NonnegKernel.transpose_pow, NonnegKernel.transpose_apply, mul_comm] at h2
  have h3 : (K.taboo {R} ^ m * K) i R ≤ (K ^ (m + 1)) i R := by
    rw [NonnegKernel.pow_apply_eq_firstPassage K R i (m + 1)]
    refine le_trans (le_of_eq ?_) (le_add_self.trans' (Finset.single_le_sum
      (f := fun k => (K.taboo {R} ^ k * K) i R * (K ^ (m + 1 - 1 - k)) R R)
      (fun _ _ => zero_le) (Finset.self_mem_range_succ m)))
    rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, NonnegKernel.one_apply_self, mul_one]
  exact le_antisymm ((mul_le_mul' le_rfl h3).trans h2.le) zero_le

/-- **Constants through a normalised left eigenvector.** Let the bounded Perron vector `v` of the
mean matrix have root one and satisfy `v = v(R) h`, `h` the first-passage vector to `R`, and let
`E` be the taboo row sum at `R`. Then for a left eigenvector `u` with `⟨u, v⟩ = 1` there is
`0 < c < ∞` with `Σ u = c⁻¹ E` and `Σ_T u(T) sq(v)(T) = c⁻¹ v(R)² Σ_T u'(T) sq(h)(T)`, `u'` the
first-passage vector to `R` of the transposed mean matrix. -/
private theorem exists_tsum_eq_and_tsum_mul_pairMean_eq (Q : G.ProperLaw) (R : V)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1)
    (hv : P.vec = P.vec R • (G.meanMatrix Q.rows).firstPassageVector R 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (hu1 : ∑' T, u T * P.vec T = 1) :
    ∃ c' : ℝ≥0∞, c' ≠ 0 ∧ c' ≠ ⊤ ∧
      ∑' T, u T = c'⁻¹ * PowerSeries.evalENNReal
        ((G.meanMatrix Q.rows).tabooRowSumSeries R) 1 ∧
      ∑' T, u T * G.pairMean Q.rows P.vec T = c'⁻¹ * (P.vec R ^ 2 *
        ∑' T, (G.meanMatrix Q.rows).transpose.firstPassageVector R 1 T *
          G.pairMean Q.rows ((G.meanMatrix Q.rows).firstPassageVector R 1) T) := by
  set E := PowerSeries.evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries R) 1 with hE
  set h := (G.meanMatrix Q.rows).firstPassageVector R 1 with hh
  set u' := (G.meanMatrix Q.rows).transpose.firstPassageVector R 1 with hu'
  set B2 := ∑' T, u' T * G.pairMean Q.rows h T with hB2
  obtain ⟨av, hav0, hav⟩ := P.lower
  have hv0 : ∀ S, P.vec S ≠ 0 := fun S => (lt_of_lt_of_le (by exact_mod_cast hav0) (hav S)).ne'
  have hvR0 : P.vec R ≠ 0 := hv0 R
  have hvS : ∀ S, P.vec S = P.vec R * h S := fun S => by
    have := congrFun hv S
    rwa [Pi.smul_apply, smul_eq_mul] at this
  have hsumu' : ∑' T, u' T = E := by
    rw [hu', NonnegKernel.tsum_firstPassageVector_transpose]
  have hF1 : PowerSeries.evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries R) 1 = 1 := by
    have h1 := NonnegKernel.mul_smul_firstPassageVector (G.meanMatrix Q.rows) R 1 R
    have h2 := congrFun P.eq R
    rw [hv, smul_comm, hρ, one_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hh, NonnegKernel.firstPassageVector_self] at h2
    rw [one_mul] at h1
    rw [NonnegKernel.firstReturnSeries, ← h1]
    exact (ENNReal.mul_right_inj hvR0 (P.vec_ne_top R)).1 h2
  have hu'R : u' R = 1 := by rw [hu', NonnegKernel.firstPassageVector_self]
  have hu'eig : (G.meanMatrix Q.rows).transpose • u' = u' := by
    funext T
    have := (NonnegKernel.mul_transpose_smul_firstPassageVector_eq_iff
      (G.meanMatrix Q.rows) R 1).2 hF1 T
    rwa [one_mul] at this
  have huK : (G.meanMatrix Q.rows).transpose • u = u := by rw [hu, hρ, one_smul]
  have hut : ∀ S, u S ≠ ⊤ := fun S htop => by
    have := (ENNReal.le_tsum (f := fun T => u T * P.vec T) S).trans hu1.le
    rw [htop, ENNReal.top_mul (hv0 S), top_le_iff] at this
    exact ENNReal.one_ne_top this
  -- `u` is `u(R)` times `u'`
  have hmin : ∀ S, u R * u' S ≤ u S := fun S => by
    by_cases hS : S = R
    · rw [hS, hu'R, mul_one]
    rw [hu', NonnegKernel.firstPassageVector_of_ne _ hS, mul_comm]
    exact NonnegKernel.evalENNReal_firstPassageSeries_mul_le _ R
      (fun i => by rw [one_mul, huK]) S
  set d : V → ℝ≥0∞ := fun S => u S - u R * u' S with hd
  have hud : u = u R • u' + d := funext fun S => (add_tsub_cancel_of_le (hmin S)).symm
  have hdK : (G.meanMatrix Q.rows).transpose • d = d := by
    funext S
    have := congrFun huK S
    conv_lhs at this => rw [hud, smul_add, smul_comm, hu'eig]
    conv_rhs at this => rw [hud]
    exact (ENNReal.add_right_inj (ne_top_of_le_ne_top (hut S) (hmin S))).1 this
  have hdR : d R = 0 := by simp [hd, hu'R]
  have huw : u = u R • u' := by
    refine hud.trans (funext fun S => ?_)
    have hdS : d S = 0 := by
      have h1 := mul_firstPassageVector_eq_zero_of_transpose_smul_eq _ R hdK hdR S
      refine (mul_eq_zero.1 h1).resolve_right fun h0 => hv0 S ?_
      rw [hvS, hh, h0, mul_zero]
    rw [Pi.add_apply, hdS, add_zero]
  set c' := ∑' T, u' T * P.vec T with hc'
  have h1 : u R * c' = 1 := by
    rw [hc', ← ENNReal.tsum_mul_left, ← hu1]
    refine tsum_congr fun T => ?_
    conv_rhs => rw [huw]
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hc'0 : c' ≠ 0 := fun h0 => by simp [h0] at h1
  have hc'top : c' ≠ ⊤ := fun h0 => by
    rw [h0] at h1
    by_cases hR : u R = 0
    · simp [hR] at h1
    · rw [ENNReal.mul_top hR] at h1
      exact ENNReal.top_ne_one h1
  rw [ENNReal.eq_inv_of_mul_eq_one_left h1] at huw
  have hsumu : ∑' T, u T = c'⁻¹ * E := by
    rw [huw, ← hsumu', ← ENNReal.tsum_mul_left]
    rfl
  have hpm : ∀ T, G.pairMean Q.rows P.vec T = P.vec R ^ 2 * G.pairMean Q.rows h T := fun T => by
    rw [← pairMean_smul, ← hv]
  have hB : ∑' T, u T * G.pairMean Q.rows P.vec T = c'⁻¹ * (P.vec R ^ 2 * B2) := by
    rw [huw, hB2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun T => ?_
    rw [Pi.smul_apply, smul_eq_mul, hpm]
    ring
  exact ⟨c', hc'0, hc'top, hsumu, hB⟩

/-- **The size tail of class D at Perron root one** (Kolmogorov's size form at countably many
rules). Let `Q` be a law of class D whose bounded Perron vector `v^pf` has root `ρ_pf = 1`, and
let `u` be a left eigenvector normalised by `⟨u, v^pf⟩ = 1`, with `B = ⟨u, sq(v^pf)⟩`. Then at
every rule `R` the law finishes, and `√n · Q_R(|τ| > n) → v^pf(R) · √(Σ_T u(T) / (π B))`. -/
theorem IsClassD.tendsto_sqrt_mul_sizeTail (Q : G.ProperLaw) (hD : G.IsClassD Q.rows)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (hu1 : ∑' T, u T * P.vec T = 1) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass Q.rows τ = 1 ∧
      Tendsto (fun n : ℕ => √(n : ℝ) * (∑' τ : G.Derivation R,
        if n < τ.nodeCount then G.derivMass Q.rows τ else 0).toReal) atTop
        (𝓝 ((P.vec R).toReal * √((∑' T, u T).toReal /
          (π * (∑' T, u T * G.pairMean Q.rows P.vec T).toReal)))) := by
  classical
  obtain ⟨n, c, hhub⟩ := IsClassD.exists_isHub hD R
  have hgap : (G.meanMatrix Q.rows).HasTabooGap R := IsClassD.isLightBlock hD hhub (by simp)
  obtain ⟨hirr, -, ⟨bd, hbd⟩, ⟨nF, cF, hcF, hfloor⟩, nD, cD, 𝔡, hDoe⟩ := hD
  have hrad : P.radius ≠ ⊤ := by rw [hρ]; exact ENNReal.one_ne_top
  have hfin := P.coeff_tabooRowSumSeries_ne_top (o := R) hrad
  have hnorm : (G.meanMatrix Q.rows).convergenceNorm R = 1 :=
    (P.convergenceNorm_eq_radius_of_isIrreducible hirr hrad hDoe R).trans hρ
  have hF1 : PowerSeries.evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries R) 1 = 1 := by
    have := hgap.evalENNReal_firstReturnSeries_eq_one hfin
    rwa [hnorm, inv_one] at this
  set E := PowerSeries.evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries R) 1 with hE
  have hbg : E ≠ ⊤ := by
    have := hgap.evalENNReal_tabooRowSumSeries_ne_top hfin
    rwa [hnorm, inv_one] at this
  obtain ⟨hrow, hmean, hmb⟩ := rowMass_and_blockLaw_means_of_firstReturn_eq_one Q R hF1 hbg
  -- the first-entrance mean is `v^pf / v^pf(R)`
  set h := (G.meanMatrix Q.rows).firstPassageVector R 1 with hh
  have hrec := hgap.isRRecurrent hfin
  obtain ⟨bv, hbv⟩ := P.upper
  obtain ⟨av, hav0, hav⟩ := P.lower
  have hvfin : ∀ S, P.vec S ≠ ⊤ := fun S => ne_top_of_le_ne_top ENNReal.coe_ne_top (hbv S)
  have hv : P.vec = P.vec R • h := by
    have := hirr.eq_smul_firstPassageVector (o := R) (by rw [hnorm]; exact ENNReal.one_ne_top)
      hrec hvfin (by rw [hnorm, P.eq, hρ])
    rwa [hnorm, inv_one] at this
  have hvR0 : P.vec R ≠ 0 := (lt_of_lt_of_le (by exact_mod_cast hav0) (hav R)).ne'
  set u' := (G.meanMatrix Q.rows).transpose.firstPassageVector R 1 with hu'
  set B2 := ∑' T, u' T * G.pairMean Q.rows h T with hB2
  have hvar : ∑' blk : G.Block {R} R, G.blockLaw Q.rows {R} R blk *
      ((G.blockMult {R} blk R * (G.blockMult {R} blk R - 1) : ℕ) : ℝ≥0∞) = 2 * B2 :=
    tsum_blockLaw_mul_descFactorial_eq Q R hrow hF1
  -- `B₂` is finite and positive
  have hhb : ∀ S, h S ≤ (bv : ℝ≥0∞) / P.vec R := fun S => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hvR0) (Or.inl (hvfin R)), mul_comm]
    have := congrFun hv S
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact hbv S
  have hsumu' : ∑' T, u' T = E := by
    rw [hu', NonnegKernel.tsum_firstPassageVector_transpose]
  have hB2top : B2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (bd : ℝ≥0∞) ^ 2 * ((bv : ℝ≥0∞) / P.vec R) ^ 2 * E)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd))
        (ENNReal.pow_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top hvR0))) hbg) ?_
    rw [← hsumu', ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun T => by
      rw [mul_comm]
      exact mul_le_mul' (pairMean_le Q hbd hhb T) le_rfl
  have hmass : ∑' τ : G.Derivation R, G.derivMass Q.rows τ ≠ 0 := by
    refine (lt_of_lt_of_le hcF (le_trans (hfloor R) ?_)).ne'
    exact ENNReal.tsum_le_tsum fun τ => by split_ifs <;> simp
  have hB20 : B2 ≠ 0 := by
    intro h0
    exact tsum_blockLaw_mul_descFactorial_ne_zero Q R hrow hmean hmass (by rw [hvar, h0, mul_zero])
  -- the block-level theorem
  have hvr : ((2 * B2).toNNReal : ℝ≥0∞) = 2 * B2 :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB2top)
  have hvr0 : (2 * B2).toNNReal ≠ 0 := by
    intro h0
    rw [h0, ENNReal.coe_zero] at hvr
    exact (mul_ne_zero two_ne_zero hB20) hvr.symm
  obtain ⟨hfinish, hlim⟩ := tendsto_sqrt_mul_sizeTail_of_blockLaw Q R hrow hmean hvr0
    (by rw [hvar, hvr]) (mb := E.toNNReal) (by rw [hmb, ENNReal.coe_toNNReal hbg])
  refine ⟨hfinish, ?_⟩
  convert hlim using 2
  -- identification of the constant through the normalised left eigenvector
  obtain ⟨c', hc'0, hc'top, hsumu, hB⟩ :=
    exists_tsum_eq_and_tsum_mul_pairMean_eq Q R P hρ hv hu hu1
  rw [← hB2] at hB
  rw [hsumu, hB]
  have ha : 0 < (c'⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hc'top) (ENNReal.inv_ne_top.2 hc'0)
  have hvR : 0 < (P.vec R).toReal := ENNReal.toReal_pos hvR0 (hvfin R)
  have hb2 : 0 < B2.toReal := ENNReal.toReal_pos hB20 hB2top
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hsplit : (c'⁻¹).toReal * E.toReal / (π * ((c'⁻¹).toReal * ((P.vec R).toReal ^ 2 *
      B2.toReal))) = (2 * E.toReal / (π * (2 * B2.toReal))) / (P.vec R).toReal ^ 2 := by
    field_simp
  rw [hsplit, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hvR.le]
  field_simp

end CountableSkeleton

end PricedGrammars

end
