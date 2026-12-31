/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Survival
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# The extinction criterion for a multitype Galton–Watson process with any offspring law

On a finite type set, with any offspring laws (infinite support and infinite means allowed), the
extinction vector `q` is `𝟙` exactly when no class carries an infinite mean between two of its
own types and the mean matrix has spectral radius at most one, provided no set of types is
*final* (each of its types has, almost surely, exactly one child in the set). This is the
Sevastyanov–Harris criterion with the convention that the radius is `∞` at a class carrying an
infinite mean; infinite means between different classes play no role.

## Main definitions

* `MultitypeGaltonWatson.IsFinalSet` — a nonempty set of types each of which has, almost surely,
  exactly one child with type in the set.

## Main results

* `MultitypeGaltonWatson.extinctionVector_lt_one_of_reachable` — under
  `HasMeanMatrixWhereFinite μ M`, survival passes backwards along the digraph of `M`: if `S`
  reaches `T` and `q_T < 1`, then `q_S < 1`.
* `Matrix.exists_isClass_sccClass_of_backward_closed` — for `M ≥ 0`, a nonempty set closed under
  predecessors, each member of which has an edge into it, contains a class that is closed under
  successors within the set.
* `MultitypeGaltonWatson.extinctionVector_eq_zero_of_isFinalSet` — on a final set `q = 0`; no
  hypothesis on the means. `MultitypeGaltonWatson.not_isFinalSet_of_pos` — a positive `q` leaves no
  final set.
* `MultitypeGaltonWatson.exists_isFinalSet_sccClass_of_extinctionVector_ne_one` — under
  `HasMeanMatrixWhereFinite μ M`, with no infinite mean `m_ab` where `b` reaches `a` and
  `ρ(M) ≤ 1`: if `q ≠ 𝟙`, some strongly connected class of the digraph of `M` is a final set.
* `MultitypeGaltonWatson.extinctionVector_eq_one_of_spectralRadius_le_one` — under
  `HasMeanMatrixWhereFinite μ M`, with no infinite mean `m_ab` where `b` reaches `a`, no final set
  and `ρ(M) ≤ 1`: `q = 𝟙`.
* `MultitypeGaltonWatson.extinctionVector_eq_one_iff` — **the extinction criterion**: under
  `HasMeanMatrixWhereFinite μ M` and no final set, `q = 𝟙` iff no infinite mean lies inside a class
  and `ρ(M) ≤ 1`. `MultitypeGaltonWatson.extinctionVector_eq_one_iff_of_pos` — the same when `q > 0`
  at every type (every type can die out).
  `MultitypeGaltonWatson.HasMeanMatrix.extinctionVector_eq_one_iff` — finite means: `q = 𝟙` iff
  `ρ(M) ≤ 1`, no final set.
* `MultitypeGaltonWatson.extinctionVector_dirac_one_eq_zero`,
  `MultitypeGaltonWatson.hasMeanMatrix_dirac_one` — the final-set hypothesis cannot be dropped:
  one type with exactly one child has mean matrix `1` (radius one) and `q = 0`.

## Modeling decisions

* **Which hypothesis each direction uses.** "`q = 𝟙` ⇒ no in-class infinite mean and `ρ(M) ≤ 1`"
  uses none beyond `HasMeanMatrixWhereFinite` (survival lemma of
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/Survival.lean`). The converse uses
  the absence of a final set, which `q > 0` everywhere gives and which is necessary (the witness).
* **Final sets, not final classes.** `IsFinalSet` asks no strong connectivity: `q = 0` holds on
  every such set. At radius at most one, with no infinite mean inside a class, and `q ≠ 𝟙`, one of
  the final sets is a class of `M`.
* **The proof of sufficiency.** Were `q < 𝟙` somewhere, `d := 𝟙 − q` satisfies `d ≤ M d`
  (Bernoulli's bound under the integral); a class `D` terminal among the types where `d > 0`
  carries a left Perron vector, which forces equality in `d ≤ M d` on `D` and radius one there;
  equality in Bernoulli's bound leaves at most one child in `D` almost surely, and the Perron
  vector then forces exactly one, so `D` is final.
* **Reaching** is read in the digraph of `M`: `b` reaches `a` when `(M ^ k) b a > 0` for some
  `k ≥ 0`; "no in-class infinite mean" is `lmeanMatrix μ a b = ⊤ → ∀ k, (M ^ k) b a = 0`.

## Scope

* Finitely many types (`Fintype V`); countably many types are not treated.
* The criterion characterises `q = 𝟙` at every type at once; which types have `q < 1` is said only
  through the survival lemma (types reaching an in-class infinite mean, or the support of a
  strictly increased vector).
* No process on infinite trees is built; `q` is the least fixed point of the generating function
  in the cube (`MultitypeGaltonWatson.extinctionVector`).

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, ch. II.
* B. A. Sevastyanov, *Branching Processes*, Nauka, 1971, ch. IV.

## Tags

multitype Galton–Watson process, extinction criterion, final class, singular process, mean matrix,
spectral radius, infinite mean
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Matrix

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **A terminal class of a set closed under predecessors.** Let `M ≥ 0` and let `U` be a
nonempty set of indices that contains every predecessor, in the digraph of `M`, of its members,
and each of whose members has an edge into `U`. Then some `R ∈ U` has a strongly connected class
that lies in `U` and contains every successor in `U` of its members. -/
theorem exists_isClass_sccClass_of_backward_closed [DecidableEq n] {M : Matrix n n ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {U : Finset n} (hU : U.Nonempty)
    (hback : ∀ i j, 0 < M i j → j ∈ U → i ∈ U) (hout : ∀ i ∈ U, ∃ j ∈ U, 0 < M i j) :
    ∃ R ∈ U, M.IsClass (M.sccClass R) ∧ (∀ i ∈ M.sccClass R, i ∈ U) ∧
      ∀ i ∈ M.sccClass R, ∀ j ∈ U, 0 < M i j → j ∈ M.sccClass R := by
  have hreach : ∀ i j, M.Reachable i j → j ∈ U → i ∈ U := fun i j h hj => by_contra fun hi =>
    mem_of_reachable_of_closed hM (U := {x | x ∉ U}) (fun R hR S hS =>
      le_antisymm (not_lt.1 fun h0 => hR (hback R S h0 (not_not.1 hS))) (hM R S)) hi h hj
  -- a member with the smallest reach set, and its class
  obtain ⟨R, hRU, hmin⟩ := Finset.exists_min_image U (fun i => (M.reachFinset i).card) hU
  have hclos : ∀ i ∈ M.sccClass R, ∀ j ∈ U, 0 < M i j → j ∈ M.sccClass R := by
    intro i hi j hj hij
    have h1 : M.reachFinset j ⊆ M.reachFinset i := reachFinset_subset_of_apply_pos hM hij
    rw [mem_sccClass] at hi ⊢
    rw [hi] at h1
    exact Finset.eq_of_subset_of_card_le h1 (hmin j hj)
  have hsub : ∀ i ∈ M.sccClass R, i ∈ U := by
    intro i hi
    rw [mem_sccClass] at hi
    have h0 : R ∈ M.reachFinset i := hi ▸ self_mem_reachFinset M R
    rcases mem_reachFinset.1 h0 with h | h
    · exact h ▸ hRU
    · exact hreach i R h hRU
  have hRR : M.Reachable R R := by
    obtain ⟨j, hj, hRj⟩ := hout R hRU
    have hjD := hclos R (self_mem_sccClass M R) j hj hRj
    have h1 : M.Reachable R j := reachable_of_apply_pos hRj
    rw [mem_sccClass] at hjD
    have h0 : R ∈ M.reachFinset j := hjD ▸ self_mem_reachFinset M R
    rcases mem_reachFinset.1 h0 with h2 | h2
    · exact h2 ▸ h1
    · exact h1.trans hM h2
  refine ⟨R, hRU, ⟨⟨R, self_mem_sccClass M R⟩,
    fun x hx y hy => reachable_of_mem_sccClass hM hRR hx hy, ?_⟩, hsub, hclos⟩
  rintro w ⟨c, hc, hwc⟩ ⟨c', hc', hc'w⟩
  rw [mem_sccClass, reachFinset_eq_iff hM]
  exact ⟨Or.inr (hwc.trans hM (reachable_of_mem_sccClass hM hRR hc (self_mem_sccClass M R))),
    Or.inr ((reachable_of_mem_sccClass hM hRR (self_mem_sccClass M R) hc').trans hM hc'w)⟩

end Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] {μ : V → Measure (V → ℕ)}

variable (μ) in
/-- A **final set** of types: a nonempty set `C` each of whose types has, almost surely, exactly
one child with type in `C`. The community's *final class* (Harris, Sevastyanov) is the case where
`C` is a class of the mean matrix; here `C` is any set. -/
def IsFinalSet (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ R ∈ C, ∀ᵐ x ∂μ R, ∑ S ∈ C, x S = 1

/-- Every iterate of the generating function from `0` vanishes on a final set. -/
theorem iterate_genFun_zero_eq_zero_of_isFinalSet {C : Finset V} (hC : IsFinalSet μ C) (n : ℕ) :
    ∀ R ∈ C, (genFun μ)^[n] 0 R = 0 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro R hR
    rw [Function.iterate_succ_apply', genFun]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hC.2 R hR] with x hx
    obtain ⟨S, hS, hxS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hx]; exact one_ne_zero)
    exact Finset.prod_eq_zero (Finset.mem_univ S) (by rw [ih S hS, zero_pow hxS])

/-- **A final set never dies out**: the extinction vector vanishes on a final set. -/
theorem extinctionVector_eq_zero_of_isFinalSet {C : Finset V} (hC : IsFinalSet μ C) {R : V}
    (hR : R ∈ C) : extinctionVector μ R = 0 := by
  rw [extinctionVector_apply]
  simp only [iterate_genFun_zero_eq_zero_of_isFinalSet hC _ R hR, ciSup_const]

/-- A positive extinction vector leaves no final set. -/
theorem not_isFinalSet_of_pos (hpos : ∀ R, 0 < extinctionVector μ R) (C : Finset V) :
    ¬ IsFinalSet μ C := fun hC => by
  obtain ⟨R, hR⟩ := hC.1
  exact (hpos R).ne' (extinctionVector_eq_zero_of_isFinalSet hC hR)

omit [Fintype V] in
/-- Under a real mean matrix every mean is finite. -/
theorem HasMeanMatrix.lmeanMatrix_ne_top {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) (R S : V) :
    lmeanMatrix μ R S ≠ ⊤ := by
  rw [lmeanMatrix_apply, hM.lintegral_eq R S]
  exact ENNReal.ofReal_ne_top

variable [∀ R, IsProbabilityMeasure (μ R)] [DecidableEq V]

omit [DecidableEq V] in
/-- `1 − q_R` is the integral of `1 − Π_S q_S ^ x_S` against the offspring law of `R`, `q` the
extinction vector. -/
private theorem ofReal_one_sub_extinctionVector_eq_lintegral (R : V) :
    ENNReal.ofReal (1 - extinctionVector μ R) =
      ∫⁻ x, ENNReal.ofReal (1 - ∏ S, extinctionVector μ S ^ x S) ∂μ R := by
  have hqI : extinctionVector μ ∈ Icc (0 : V → ℝ) 1 := extinctionVector_mem_Icc
  have hint : Integrable (fun x => 1 - ∏ S, extinctionVector μ S ^ x S) (μ R) :=
    (integrable_const 1).sub (integrable_prod_pow hqI R)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => sub_nonneg.2 (prod_pow_mem_Icc hqI x).2)]
  congr 1
  have hP : ∫ x, ∏ S, extinctionVector μ S ^ x S ∂μ R = extinctionVector μ R :=
    congrFun (genFun_extinctionVector (μ := μ)) R
  rw [integral_sub (integrable_const 1) (integrable_prod_pow hqI R), hP]
  simp

/-- **Survival passes backwards along the digraph of the mean matrix**: under
`HasMeanMatrixWhereFinite μ M`, if `S` reaches `T` and `q_T < 1`, then `q_S < 1`. -/
theorem extinctionVector_lt_one_of_reachable {M : Matrix V V ℝ}
    (hM : HasMeanMatrixWhereFinite μ M) {S T : V} (h : M.Reachable S T)
    (hT : extinctionVector μ T < 1) : extinctionVector μ S < 1 := by
  set q := extinctionVector μ with hqdef
  have hqI : q ∈ Icc (0 : V → ℝ) 1 := extinctionVector_mem_Icc
  have hq0 : ∀ R, 0 ≤ q R := hqI.1
  have hq1 : ∀ R, q R ≤ 1 := hqI.2
  have hback : ∀ S T, 0 < M S T → q T < 1 → q S < 1 := by
    intro S T hST hT
    have hm : 0 < lmeanMatrix μ S T := (hM.pos_iff S T).1 hST
    have hset : μ S {x | x T ≠ 0} ≠ 0 := by
      intro h0
      have hae : ∀ᵐ x ∂μ S, (x T : ℝ≥0∞) = 0 := by
        rw [ae_iff]
        simpa using h0
      rw [lmeanMatrix_apply, lintegral_congr_ae hae, lintegral_zero] at hm
      exact lt_irrefl _ hm
    have hle : ∀ x, {x : V → ℕ | x T ≠ 0}.indicator (fun _ => ENNReal.ofReal (1 - q T)) x ≤
        ENNReal.ofReal (1 - ∏ S, q S ^ x S) := by
      intro x
      by_cases hx : x T ≠ 0
      · rw [Set.indicator_of_mem (show x ∈ {x : V → ℕ | x T ≠ 0} from hx)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hPx : ∏ S, q S ^ x S ≤ q T := by
          calc ∏ S, q S ^ x S ≤ q T ^ x T := by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ T)]
                exact mul_le_of_le_one_right (pow_nonneg (hq0 T) _) (Finset.prod_le_one
                  (fun S' _ => pow_nonneg (hq0 S') _) fun S' _ => pow_le_one₀ (hq0 S') (hq1 S'))
            _ ≤ q T := pow_le_of_le_one (hq0 T) (hq1 T) hx
        linarith
      · rw [Set.indicator_of_notMem (show x ∉ {x : V → ℕ | x T ≠ 0} from hx)]
        exact zero_le
    have : 0 < ENNReal.ofReal (1 - q S) := by
      rw [hqdef, ofReal_one_sub_extinctionVector_eq_lintegral, ← hqdef]
      calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - q T) * μ S {x | x T ≠ 0} :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hT)).ne' hset
        _ = ∫⁻ x, {x : V → ℕ | x T ≠ 0}.indicator (fun _ => ENNReal.ofReal (1 - q T)) x ∂μ S :=
            (lintegral_indicator_const MeasurableSet.of_discrete _).symm
        _ ≤ _ := lintegral_mono hle
    exact sub_pos.1 (ENNReal.ofReal_pos.1 this)
  exact by_contra fun hS => Matrix.mem_of_reachable_of_closed hM.nonneg (U := {x | ¬ q x < 1})
    (fun A hA B hB => le_antisymm (not_lt.1 fun h0 => hA (hback A B h0 (not_not.1 hB)))
      (hM.nonneg A B)) hS h hT

/-- **At radius at most one, survival comes from a final class.** Under
`HasMeanMatrixWhereFinite μ M`, if no infinite mean `m_ab` has `b` reaching `a`, `ρ(M) ≤ 1` and
the extinction vector is not `𝟙`, then some strongly connected class of the digraph of `M` is a
final set. -/
theorem exists_isFinalSet_sccClass_of_extinctionVector_ne_one {M : Matrix V V ℝ}
    (hM : HasMeanMatrixWhereFinite μ M)
    (hin : ∀ a b, lmeanMatrix μ a b = ⊤ → ∀ k, (M ^ k) b a = 0)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) (hne : extinctionVector μ ≠ 1) :
    ∃ (C : Finset V) (R : V), (C : Set V) = M.sccClass R ∧ IsFinalSet μ C := by
  classical
  set q := extinctionVector μ with hqdef
  have hqI : q ∈ Icc (0 : V → ℝ) 1 := extinctionVector_mem_Icc
  have hq0 : ∀ R, 0 ≤ q R := hqI.1
  have hq1 : ∀ R, q R ≤ 1 := hqI.2
  obtain ⟨R₁, hR₁⟩ : ∃ R, q R ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hMn : ∀ i j, 0 ≤ M i j := hM.nonneg
  set d : V → ℝ := fun R => 1 - q R with hddef
  have hd0 : ∀ R, 0 ≤ d R := fun R => sub_nonneg.2 (hq1 R)
  set P : (V → ℕ) → ℝ := fun x => ∏ S, q S ^ x S with hPdef
  have hPI : ∀ x, P x ∈ Icc (0 : ℝ) 1 := prod_pow_mem_Icc hqI
  -- `d = 1 − q` as an integral
  have hdR : ∀ R, ENNReal.ofReal (d R) = ∫⁻ x, ENNReal.ofReal (1 - P x) ∂μ R :=
    ofReal_one_sub_extinctionVector_eq_lintegral
  -- the gap in Bernoulli's bound
  set gap : (V → ℕ) → ℝ := fun x => ∑ S, (x S : ℝ) * d S - (1 - P x) with hgapdef
  have hgap0 : ∀ x, 0 ≤ gap x := fun x => by
    have := Finset.one_sub_sum_mul_le_prod_pow hq0 hq1 x
    simp only [hgapdef, hddef, hPdef]
    linarith
  have hsplit : ∀ R, ∑ S, lmeanMatrix μ R S * ENNReal.ofReal (d S) =
      ENNReal.ofReal (d R) + ∫⁻ x, ENNReal.ofReal (gap x) ∂μ R := by
    intro R
    rw [← lintegral_ofReal_sum_mul d hd0 R, hdR R, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (hPI x).2) (hgap0 x)]
    congr 1
    simp only [hgapdef]
    ring
  have htan : ∀ R, ENNReal.ofReal (d R) ≤ ∑ S, lmeanMatrix μ R S * ENNReal.ofReal (d S) :=
    fun R => by rw [hsplit]; exact le_self_add
  -- a terminal class among the types of positive `d`
  have hback : ∀ S T, 0 < M S T → 0 < d T → 0 < d S := fun S T hST hT =>
    sub_pos.2 (extinctionVector_lt_one_of_reachable hM (Matrix.reachable_of_apply_pos hST)
      (sub_pos.1 hT))
  set U : Finset V := (Finset.univ.filter fun R => 0 < d R) with hUdef
  have hmemU : ∀ R, R ∈ U ↔ 0 < d R := fun R => by simp [hUdef]
  have hR₁U : R₁ ∈ U := (hmemU R₁).2 (sub_pos.2 (lt_of_le_of_ne (hq1 R₁) hR₁))
  have hout : ∀ R ∈ U, ∃ S ∈ U, 0 < M R S := by
    intro R hR
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 ((hmemU R).1 hR)) (htan R)))
    exact ⟨S, (hmemU S).2 (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (right_ne_zero_of_mul hS))),
      (hM.pos_iff R S).2 (pos_iff_ne_zero.2 (left_ne_zero_of_mul hS))⟩
  obtain ⟨R₀, hR₀U, hDclass, hDU, hDclos⟩ :=
    Matrix.exists_isClass_sccClass_of_backward_closed hMn ⟨R₁, hR₁U⟩
      (fun S T hST hT => (hmemU S).2 (hback S T hST ((hmemU T).1 hT))) hout
  have hdR₀ : 0 < d R₀ := (hmemU R₀).1 hR₀U
  set D := M.sccClass R₀ with hDdef
  have hclos : ∀ R ∈ D, ∀ S, 0 < M R S → 0 < d S → S ∈ D := fun R hR S hRS hS =>
    hDclos R hR S ((hmemU S).2 hS) hRS
  have hDpos : ∀ R ∈ D, 0 < d R := fun R hR => (hmemU R).1 (hDU R hR)
  -- inside the class every mean is finite
  have hDfin : ∀ R ∈ D, ∀ S ∈ D, lmeanMatrix μ R S ≠ ⊤ := by
    intro R hR S hS htop
    obtain ⟨k, -, hk⟩ := hDclass.connected S hS R hR
    exact (ne_of_gt hk) (hin R S htop k)
  -- the means on the class are the block of `M`
  set B := M.blockOn D with hBdef
  have hBnn : ∀ i j, 0 ≤ B i j := Matrix.blockOn_nonneg hMn D
  have hkey : ∀ y : V → ℝ, (∀ S, 0 ≤ y S) →
      (∀ R ∈ D, ∀ S, S ∉ D → lmeanMatrix μ R S * ENNReal.ofReal (y S) = 0) →
      ∀ R ∈ D, ∑ S, lmeanMatrix μ R S * ENNReal.ofReal (y S) = ENNReal.ofReal ((B *ᵥ y) R) := by
    intro y hy hout R hR
    rw [Matrix.mulVec, dotProduct,
      ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hBnn R S) (hy S)]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ D
    · rw [hBdef, Matrix.blockOn_of_mem hR hS, ENNReal.ofReal_mul (hMn R S),
        hM.lmeanMatrix_eq R S (hDfin R hR S hS)]
    · rw [hBdef, Matrix.blockOn_of_notMem_right hS, zero_mul, ENNReal.ofReal_zero,
        hout R hR S hS]
  have hdout : ∀ R ∈ D, ∀ S, S ∉ D → lmeanMatrix μ R S * ENNReal.ofReal (d S) = 0 := by
    intro R hR S hS
    rcases (hd0 S).lt_or_eq with h2 | h2
    · have h0 : lmeanMatrix μ R S = 0 := by
        by_contra h0
        exact hS (hclos R hR S ((hM.pos_iff R S).2 (pos_iff_ne_zero.2 h0)) h2)
      rw [h0, zero_mul]
    · rw [← h2, ENNReal.ofReal_zero, mul_zero]
  have hBd0 : ∀ R, 0 ≤ (B *ᵥ d) R := fun R =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hBnn R S) (hd0 S)
  have hGfin : ∀ R ∈ D, ∫⁻ x, ENNReal.ofReal (gap x) ∂μ R ≠ ⊤ := by
    intro R hR h'
    have h := (hkey d hd0 hdout R hR).symm.trans (hsplit R)
    rw [h', add_top] at h
    exact ENNReal.ofReal_ne_top h
  have hG : ∀ R ∈ D, (B *ᵥ d) R = d R + (∫⁻ x, ENNReal.ofReal (gap x) ∂μ R).toReal := by
    intro R hR
    have h := (hkey d hd0 hdout R hR).symm.trans (hsplit R)
    have h2 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (hBd0 R), ENNReal.toReal_add ENNReal.ofReal_ne_top (hGfin R hR),
      ENNReal.toReal_ofReal (hd0 R)] at h2
  -- the left Perron vector of the block of `D`
  obtain ⟨u, -, ρD, hρD0, hu, -, hu0, -, hueig, -, -⟩ := Matrix.exists_class_perron_pair hMn hDclass
  have hne : Nonempty V := ⟨R₀⟩
  have hρD1 : ρD ≤ 1 := by
    have h := (Matrix.spectralRadius_blockOn_class hMn hDclass.nonempty hρD0 hu hu0
      hueig).symm.trans_le ((Matrix.spectralRadius_blockOn_le hMn D).trans hρ)
    exact ENNReal.ofReal_le_one.1 h
  have hunn : ∀ i, 0 ≤ u i := fun i => by
    by_cases hi : i ∈ D
    · exact (hu i hi).le
    · rw [hu0 i hi]
  -- equality in `d ≤ M d` on `D`, and `ρD = 1`
  have hmemD : ∀ R, 0 < u R → R ∈ D := fun R hR => by
    by_contra h
    exact hR.ne' (hu0 R h)
  have hud : 0 < u ⬝ᵥ d :=
    lt_of_lt_of_le (mul_pos (hu R₀ (Matrix.self_mem_sccClass M R₀)) hdR₀)
      (Finset.single_le_sum (fun R _ => mul_nonneg (hunn R) (hd0 R)) (Finset.mem_univ R₀))
  obtain ⟨hρD, hBd⟩ := Matrix.eq_one_and_mulVec_eq_of_vecMul_eq_smul_of_le (B := B) (d := d)
    hunn hueig hρD1 hud fun R hR => by
      rw [hG R (hmemD R hR)]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hgap_ae : ∀ R ∈ D, ∀ᵐ x ∂μ R, gap x = 0 := by
    intro R hR
    have h0 : (B *ᵥ d) R - d R = 0 := sub_eq_zero.2 (hBd R (hu R hR))
    rw [hG R hR, add_sub_cancel_left] at h0
    have hz : ∫⁻ x, ENNReal.ofReal (gap x) ∂μ R = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (hGfin R hR)
    filter_upwards [(lintegral_eq_zero_iff Measurable.of_discrete).1 hz] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) (hgap0 x)
  -- at most one child in `D`, almost surely
  set DF : Finset V := Finset.univ.filter fun S => S ∈ D with hDFdef
  have hmemDF : ∀ S, S ∈ DF ↔ S ∈ D := fun S => by simp [hDFdef]
  have hdeg1 : ∀ R ∈ D, ∀ᵐ x ∂μ R, ∑ S ∈ DF, x S ≤ 1 := by
    intro R hR
    filter_upwards [hgap_ae R hR] with x hx
    by_contra h2
    push Not at h2
    obtain ⟨S₁, hS₁, S₂, hS₂, htwo⟩ := Finset.exists_twoSlot_le x DF h2
    have hstrict := Finset.one_sub_sum_mul_add_le_prod_pow hq0 hq1 x S₁ S₂ htwo
    have h1 := hDpos S₁ ((hmemDF S₁).1 hS₁)
    have h2' := hDpos S₂ ((hmemDF S₂).1 hS₂)
    simp only [hgapdef, hddef, hPdef] at hx h1 h2'
    nlinarith [mul_pos h1 h2']
  -- the row sums of the block are one
  set e : V → ℝ := fun S => if S ∈ D then 1 else 0 with hedef
  have he0 : ∀ S, 0 ≤ e S := fun S => by simp only [hedef]; split_ifs <;> norm_num
  have heout : ∀ R ∈ D, ∀ S, S ∉ D → lmeanMatrix μ R S * ENNReal.ofReal (e S) = 0 :=
    fun R _ S hS => by simp only [hedef, if_neg hS, ENNReal.ofReal_zero, mul_zero]
  have hcount : ∀ x : V → ℕ, ENNReal.ofReal (∑ S, (x S : ℝ) * e S) =
      ((∑ S ∈ DF, x S : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.cast_sum, hDFdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hedef]
    split_ifs <;> simp
  have hBe : ∀ R ∈ D, ENNReal.ofReal ((B *ᵥ e) R) = ∫⁻ x, ((∑ S ∈ DF, x S : ℕ) : ℝ≥0∞) ∂μ R :=
    fun R hR => by
      rw [← hkey e he0 heout R hR, ← lintegral_ofReal_sum_mul e he0 R]
      exact lintegral_congr fun x => hcount x
  have hBe1 : ∀ R ∈ D, (B *ᵥ e) R ≤ 1 := by
    intro R hR
    have h : ∫⁻ x, ((∑ S ∈ DF, x S : ℕ) : ℝ≥0∞) ∂μ R ≤ ∫⁻ _, 1 ∂μ R :=
      lintegral_mono_ae (by filter_upwards [hdeg1 R hR] with x hx; exact_mod_cast hx)
    rw [lintegral_const, measure_univ, mul_one, ← hBe R hR] at h
    exact ENNReal.ofReal_le_one.1 h
  have hBeq : ∀ R ∈ D, (B *ᵥ e) R = 1 := by
    intro R hR
    have h := Matrix.mulVec_eq_of_vecMul_eq_of_mulVec_le (B := B) (e := e) hunn
      (by rw [hueig, hρD, one_smul]) (fun S hS => by
        simpa only [hedef, if_pos (hmemD S hS)] using hBe1 S (hmemD S hS)) R (hu R hR)
    simpa only [hedef, if_pos hR] using h
  -- `D` is a final set
  refine ⟨DF, R₀, by ext S; simp [hmemDF, hDdef],
    ⟨R₀, (hmemDF R₀).2 (Matrix.self_mem_sccClass M R₀)⟩, fun R hR => ?_⟩
  have hRD := (hmemDF R).1 hR
  have hint1 : ∫⁻ x, ((∑ S ∈ DF, x S : ℕ) : ℝ≥0∞) ∂μ R = 1 := by
    rw [← hBe R hRD, hBeq R hRD, ENNReal.ofReal_one]
  have hae := ae_eq_of_ae_le_of_lintegral_le
    (f := fun x : V → ℕ => ((∑ S ∈ DF, x S : ℕ) : ℝ≥0∞)) (g := fun _ => (1 : ℝ≥0∞)) (μ := μ R)
    (by filter_upwards [hdeg1 R hRD] with x hx; exact_mod_cast hx)
    (by rw [hint1]; exact ENNReal.one_ne_top) aemeasurable_const
    (by rw [hint1, lintegral_const, measure_univ, mul_one])
  filter_upwards [hae] with x hx
  exact_mod_cast hx

/-- **Radius at most one suffices, without a final set.** Under `HasMeanMatrixWhereFinite μ M`, if
no infinite mean `m_ab` has `b` reaching `a`, no set of types is final and `ρ(M) ≤ 1`, the
extinction vector is `𝟙`. -/
theorem extinctionVector_eq_one_of_spectralRadius_le_one {M : Matrix V V ℝ}
    (hM : HasMeanMatrixWhereFinite μ M)
    (hin : ∀ a b, lmeanMatrix μ a b = ⊤ → ∀ k, (M ^ k) b a = 0)
    (hfinal : ∀ C, ¬ IsFinalSet μ C) (hρ : spectralRadius ℂ (M.map Complex.ofReal) ≤ 1) :
    extinctionVector μ = 1 := by
  by_contra hne
  obtain ⟨C, -, -, hC⟩ := exists_isFinalSet_sccClass_of_extinctionVector_ne_one hM hin hρ hne
  exact hfinal C hC

/-- **The extinction criterion, any offspring law.** Under `HasMeanMatrixWhereFinite μ M` and with
no final set, the extinction vector is `𝟙` exactly when no infinite mean `m_ab` has `b` reaching `a`
(the radius is `∞` at a class carrying an infinite mean) and `ρ(M) ≤ 1`. -/
theorem extinctionVector_eq_one_iff {M : Matrix V V ℝ} (hM : HasMeanMatrixWhereFinite μ M)
    (hfinal : ∀ C, ¬ IsFinalSet μ C) :
    extinctionVector μ = 1 ↔ (∀ a b, lmeanMatrix μ a b = ⊤ → ∀ k, (M ^ k) b a = 0) ∧
      spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 := by
  refine ⟨fun h => ⟨fun a b htop k => ?_, spectralRadius_le_one_of_extinctionVector_eq_one hM h⟩,
    fun h => extinctionVector_eq_one_of_spectralRadius_le_one hM h.1 hfinal h.2⟩
  by_contra hk
  have hpos : 0 < (M ^ k) b a := lt_of_le_of_ne (Matrix.pow_apply_nonneg hM.nonneg k b a)
    (Ne.symm hk)
  have hlt := extinctionVector_lt_one_of_lmeanMatrix_eq_top hM htop ⟨k, hpos⟩ (i := a) ⟨0, by simp⟩
  rw [h, Pi.one_apply] at hlt
  exact lt_irrefl _ hlt

/-- **The extinction criterion when every type can die out**: under `HasMeanMatrixWhereFinite μ M`,
if `q > 0` at every type, then `q = 𝟙` exactly when no infinite mean lies inside a class and
`ρ(M) ≤ 1`. -/
theorem extinctionVector_eq_one_iff_of_pos {M : Matrix V V ℝ} (hM : HasMeanMatrixWhereFinite μ M)
    (hpos : ∀ R, 0 < extinctionVector μ R) :
    extinctionVector μ = 1 ↔ (∀ a b, lmeanMatrix μ a b = ⊤ → ∀ k, (M ^ k) b a = 0) ∧
      spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 :=
  extinctionVector_eq_one_iff hM (not_isFinalSet_of_pos hpos)

/-- **The extinction criterion at finite means**: under a real mean matrix `M` and with no final
set, `q = 𝟙` exactly when `ρ(M) ≤ 1`. -/
theorem HasMeanMatrix.extinctionVector_eq_one_iff {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M)
    (hfinal : ∀ C, ¬ IsFinalSet μ C) :
    extinctionVector μ = 1 ↔ spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 := by
  rw [MultitypeGaltonWatson.extinctionVector_eq_one_iff hM.hasMeanMatrixWhereFinite hfinal]
  exact ⟨fun h => h.2, fun h => ⟨fun a b htop => absurd htop (hM.lmeanMatrix_ne_top a b), h⟩⟩

/-! ### The singular witness -/

/-- **One type with exactly one child never dies out**: the extinction vector is `0`. Its mean
matrix is `1` (`MultitypeGaltonWatson.hasMeanMatrix_dirac_one`), of spectral radius one, so the
final-set hypothesis of the extinction criterion cannot be dropped. -/
theorem extinctionVector_dirac_one_eq_zero :
    extinctionVector (fun _ : Unit => Measure.dirac (1 : Unit → ℕ)) = 0 := by
  funext R
  refine extinctionVector_eq_zero_of_isFinalSet (C := Finset.univ) ⟨Finset.univ_nonempty,
    fun R _ => ?_⟩ (Finset.mem_univ R)
  rw [ae_dirac_iff MeasurableSet.of_discrete]
  simp

/-- The mean matrix of one type with exactly one child is `1`. -/
theorem hasMeanMatrix_dirac_one :
    HasMeanMatrix (fun _ : Unit => Measure.dirac (1 : Unit → ℕ)) 1 where
  nonneg R S := by simp
  lintegral_eq R S := by
    rw [lintegral_dirac' _ Measurable.of_discrete]
    simp

end MultitypeGaltonWatson
