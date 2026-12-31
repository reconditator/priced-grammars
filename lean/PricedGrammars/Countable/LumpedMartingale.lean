/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.Lumping

/-!
# Lumpable laws: the class-count martingale on the derivation tree and its zero set

For a proper law `Q` on a countable skeleton, lumpable over a partition `π` of the rules into
finitely many classes, and a nonnegative right eigenvector `M_𝔓 v = ρ v`, `ρ > 0`, of the mean
matrix of the class counts with finite entries, the vector `v ∘ π` is an eigenvector of the mean
matrix `M_Q` at `ρ`. So the normalised class counts `W_n = ⟨Y_n, v⟩/ρ^n` of the generations of the
derivation from `R` (finished or not) are the additive martingale of `M_Q` at `v ∘ π`, for the
filtration by depth of the derivation tree. With `v > 0` and `ρ > 1` on a skeleton with finitely
many productions at every rule, `v ∘ π` is a bounded Perron vector, the second moments of the
numbers of references are bounded, and a positive finishing probability at every rule is bounded
below (it takes one value per class); so the limit `W` vanishes exactly on the event that the
derivation finishes, up to a null set.

## Main results

* `PricedGrammars.CountableSkeleton.IsLumpable.martingale_classCount_dotProduct_div` — for `v ≥ 0`
  with `M_𝔓 v = ρ v`, `ρ > 0`, `M_𝔓` with finite entries: `W_n` is a martingale for the depth
  filtration of the derivation tree.
* `PricedGrammars.CountableSkeleton.IsLumpable.classCountLimit_eq_zero_ae_eq_extinct` — on a
  skeleton with finitely many productions at every rule, for `v > 0` and `ρ > 1`: `{W = 0}` is the
  finishing event up to a null set, `W` the limit of `W_n`, whatever the finishing probabilities.
* Tools: `PricedGrammars.CountableSkeleton.IsLumpable.meanMatrix_smul_ofReal_comp` (`v ∘ π` is an
  eigenvector of `M_Q`),
  `PricedGrammars.CountableSkeleton.IsLumpable.hasBoundedRefCountSecondMoment` (finitely many
  productions at every rule, finitely many classes),
  `PricedGrammars.CountableSkeleton.IsLumpable.tsum_mul_comp_mapDomain_eq` (a row's expectation of a
  function of its class counts takes one value per class).

## Modeling decisions

* `W_n` is written as in
  `PricedGrammars.CountableSkeleton.IsLumpable.tendsto_classCount_dotProduct_div`: the real dot
  product of the class-count vector of generation `n` with `v`, over `ρ^n`; `W` is
  its limit `limUnder`, the limit where it exists. The filtration is the one by depth of the
  production array, `MarkedGaltonWatson.filtration`. Laws are read, never formed.
* Nothing is asked of the finishing probabilities: the limit vanishes with a probability bounded
  away from one at every rule, by the second moment.

## Scope

* No irreducibility of `M_𝔓` or of `M_Q`, no productivity and no strict positivity is used; the
  martingale needs neither finitely many productions at every rule nor `ρ > 1`.
* The zero set is identified up to a null set; the law of `W` is not described here.

## Tags

lumpable law, class counts, additive martingale, Harris's theorem, derivation tree
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V} {W : Type*}

open Classical in
/-- **A row's expectation of a function of its class counts takes one value per class**, for a
lumpable row function. -/
theorem IsLumpable.tsum_mul_comp_mapDomain_eq {Q : ∀ R, G.Production R → ℝ≥0∞} {π : V → W}
    (h : G.IsLumpable Q π) (g : (W →₀ ℕ) → ℝ≥0∞) {R R' : V} (hRR' : π R = π R') :
    ∑' p, Q R p * g ((G.mult R p).mapDomain π) = ∑' p, Q R' p * g ((G.mult R' p).mapDomain π) := by
  have key : ∀ T : V, ∑' p, Q T p * g ((G.mult T p).mapDomain π) =
      ∑' c, (∑' p, if (G.mult T p).mapDomain π = c then Q T p else 0) * g c := by
    intro T
    simp_rw [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun p => ?_
    simp_rw [eq_comm (a := (G.mult T p).mapDomain π)]
    exact (tsum_ite_eq ((G.mult T p).mapDomain π) (fun c => Q T p * g c)).symm
  rw [key, key]
  exact tsum_congr fun c => by rw [h R R' hRR' c]

/-- **Finitely many productions at every rule and finitely many classes bound the second moment of
the number of references** of a lumpable law. -/
theorem IsLumpable.hasBoundedRefCountSecondMoment [Finite W] {Q : G.ProperLaw} {π : V → W}
    (hG : G.HasFiniteProductions) (h : G.IsLumpable Q.rows π) : G.HasBoundedRefCountSecondMoment
        Q.rows := by
  classical
  have := Fintype.ofFinite W
  set E : V → ℝ≥0∞ := fun R => ∑' p, Q.rows R p * (G.refCount p : ℝ≥0∞) ^ 2 with hE
  have hEg : ∀ R, E R = ∑' p, Q.rows R p *
      (fun c : W →₀ ℕ => ((c.degree : ℕ) : ℝ≥0∞) ^ 2) ((G.mult R p).mapDomain π) := fun R => by
    simp only [hE, refCount, Finsupp.degree_mapDomain]
  have hEfin : ∀ R, E R ≠ ⊤ := fun R => by
    have := hG R
    have := Fintype.ofFinite (G.Production R)
    rw [hE]
    dsimp only
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  set C : ℝ≥0∞ := ∑ a : W, if ha : ∃ R, π R = a then E ha.choose else 0 with hC
  have hCfin : C ≠ ⊤ := ENNReal.sum_ne_top.2 fun a _ => by
    split_ifs with ha
    · exact hEfin _
    · exact ENNReal.zero_ne_top
  refine ⟨C.toNNReal, fun R => ?_⟩
  rw [ENNReal.coe_toNNReal hCfin]
  have hex : ∃ R', π R' = π R := ⟨R, rfl⟩
  have hR : E R = E hex.choose := by
    rw [hEg, hEg]
    exact h.tsum_mul_comp_mapDomain_eq (fun c => ((c.degree : ℕ) : ℝ≥0∞) ^ 2)
      hex.choose_spec.symm
  calc E R = if ha : ∃ R', π R' = π R then E ha.choose else 0 := by rw [dif_pos hex, hR]
    _ ≤ C := Finset.single_le_sum (f := fun a => if ha : ∃ R, π R = a then E ha.choose else 0)
        (fun _ _ => bot_le) (Finset.mem_univ (π R))

/-- **A class-constant eigenvector**: for a lumpable row function with `M_𝔓` of finite entries
and `v ≥ 0` with `M_𝔓 v = ρ v`, `ρ ≥ 0`, the vector `v ∘ π` is an eigenvector of the mean matrix
at `ρ`, read in `[0, ∞]`. -/
theorem IsLumpable.meanMatrix_smul_ofReal_comp [Fintype W] {Q : ∀ R, G.Production R → ℝ≥0∞}
    {π : V → W} (h : G.IsLumpable Q π) (hfin : ∀ a b, G.lumpedMeanMatrix Q π a b ≠ ⊤)
    {v : W → ℝ} {ρ : ℝ} (hv : ∀ a, 0 ≤ v a)
    (hvm : (G.lumpedMeanMatrix Q π).toMatrix.mulVec v = ρ • v) (hρ : 0 ≤ ρ) :
    G.meanMatrix Q • (fun S => ENNReal.ofReal (v (π S))) =
      ENNReal.ofReal ρ • fun S => ENNReal.ofReal (v (π S)) := by
  classical
  have e := h.isLumpingOf_meanMatrix.smul_comp (fun a => ENNReal.ofReal (v a))
  rw [NonnegKernel.smul_eq_ofReal_mulVec hfin fun _ => ENNReal.ofReal_ne_top] at e
  change G.meanMatrix Q • ((fun a => ENNReal.ofReal (v a)) ∘ π) = _
  rw [e]
  funext S
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hv _), hvm, Pi.smul_apply,
    smul_eq_mul]
  exact ENNReal.ofReal_mul hρ

/-- The class-count dot product of generation `n` is the sum of `v ∘ π` over its nodes. -/
theorem dotProduct_classCount_generationVector {P : V → Type*} (c : ∀ R, P R → V →₀ ℕ)
    [Fintype W] (π : V → W) (v : W → ℝ) (n : ℕ) (R : V) (ω : Sample P) :
    (fun b => (((generationVector c n R ω).mapDomain π) b : ℝ)) ⬝ᵥ v =
      ∑ u ∈ generation c n R ω, v (π (typeAt R u)) := by
  classical
  simp only [generationVector, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
    Finsupp.finsetSum_apply, Nat.cast_sum, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Finsupp.single_apply]

/-- The real normalised class count is the normalised sum of `v ∘ π` read in `[0, ∞]`, for weights
`v ≥ 0` on the classes and `ρ ≥ 0`. -/
theorem dotProduct_classCount_div_eq_toReal {P : V → Type*} (c : ∀ R, P R → V →₀ ℕ)
    [Fintype W] (π : V → W) {v : W → ℝ} (hv : ∀ a, 0 ≤ v a) {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ)
    (R : V) (ω : Sample P) :
    (fun b => (((generationVector c n R ω).mapDomain π) b : ℝ)) ⬝ᵥ v / ρ ^ n =
      ((∑ u ∈ generation c n R ω, ENNReal.ofReal (v (π (typeAt R u)))) /
        ENNReal.ofReal ρ ^ n).toReal := by
  rw [dotProduct_classCount_generationVector, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal (hv _)]

variable [Fintype W] {Q : G.ProperLaw} {π : V → W}

/-- **The normalised class counts are a martingale on the derivation tree** (the fair game of the
quotient read on the countable law): for a lumpable law, `M_𝔓` with finite entries, `v ≥ 0` with
`M_𝔓 v = ρ v` and `ρ > 0`, the normalised class counts `W_n = ⟨Y_n, v⟩/ρ^n` of the generations of
the derivation from `R` are a martingale for the filtration by depth. -/
theorem IsLumpable.martingale_classCount_dotProduct_div [Countable V] (h : G.IsLumpable Q.rows π)
    (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤) {v : W → ℝ} {ρ : ℝ} (hv : ∀ a, 0 ≤ v a)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = ρ • v) (hρ : 0 < ρ) (R : V) :
    Martingale (fun n ω =>
        (fun b => (((generationVector G.mult n R ω).mapDomain π) b : ℝ)) ⬝ᵥ v / ρ ^ n)
      filtration Q.productionArrayLaw := by
  have hv' : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) •
      (fun S => ENNReal.ofReal (v (π S))) =
        ENNReal.ofReal ρ • fun S => ENNReal.ofReal (v (π S)) := by
    rw [meanMatrix_offspringLaw_mult]; exact h.meanMatrix_smul_ofReal_comp hfin hv hvm hρ.le
  have hm := martingale_sum_generation_div Q.productionMeasure measurableChildren_mult hv'
    (fun _ => ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 hρ).ne' ENNReal.ofReal_ne_top R
  convert hm using 3 with n ω
  exact dotProduct_classCount_div_eq_toReal G.mult π hv hρ.le n R ω

/-- **The limit of the normalised class counts vanishes exactly on finishing** (Harris's zero set
read on the countable law): on a skeleton with finitely many productions at every rule, for a
lumpable law with `M_𝔓` of finite entries and `v > 0` with `M_𝔓 v = ρ v`, `ρ > 1`, the limit `W` of
`W_n = ⟨Y_n, v⟩/ρ^n` along the derivation from `R` is zero exactly on the event that the derivation
finishes, up to a null set. A rule may have finishing probability zero. -/
theorem IsLumpable.classCountLimit_eq_zero_ae_eq_extinct [Countable V] (hG : G.HasFiniteProductions)
    (h : G.IsLumpable Q.rows π) (hfin : ∀ a b, G.lumpedMeanMatrix Q.rows π a b ≠ ⊤)
    {v : W → ℝ} {ρ : ℝ} (hv : ∀ a, 0 < v a)
    (hvm : (G.lumpedMeanMatrix Q.rows π).toMatrix.mulVec v = ρ • v) (hρ : 1 < ρ) (R : V) :
    {ω | limUnder atTop (fun n =>
        (fun b => (((generationVector G.mult n R ω).mapDomain π) b : ℝ)) ⬝ᵥ v / ρ ^ n) = 0}
      =ᵐ[Q.productionArrayLaw] (Extinct G.mult R : Set _) := by
  classical
  have hW : Nonempty W := ⟨π R⟩
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ.le
  -- the class-constant bounded Perron vector
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let P : (G.meanMatrix Q.rows).BoundedPerronVector :=
    { radius := ENNReal.ofReal ρ
      vec := fun S => ENNReal.ofReal (v (π S))
      eq := h.meanMatrix_smul_ofReal_comp hfin (fun a => (hv a).le) hvm hρ0
      lower := ⟨(v a₀).toNNReal, Real.toNNReal_pos.2 (hv a₀), fun S => by
        rw [ENNReal.ofReal.eq_1]; exact ENNReal.coe_le_coe.2
          (Real.toNNReal_le_toNNReal (ha₀ _ (Finset.mem_univ _)))⟩
      upper := ⟨(v b₀).toNNReal, fun S => by
        rw [ENNReal.ofReal.eq_1]; exact ENNReal.coe_le_coe.2
          (Real.toNNReal_le_toNNReal (hb₀ _ (Finset.mem_univ _)))⟩ }
  have hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows :=
    Or.inr (h.hasBoundedRefCountSecondMoment hG)
  obtain ⟨K, hK, h2⟩ := exists_lintegral_sq_sum_mult_le Q P hT2
  have hv' : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  have hzero := MarkedGaltonWatson.limitProcess_sum_generation_div_eq_zero_ae_eq_extinct
    Q.productionMeasure measurableChildren_mult hv' P.vec_ne_top h2 hK
    (ENNReal.one_lt_ofReal.2 hρ) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 (hv a₀))
    (fun S => ENNReal.ofReal_le_ofReal (ha₀ _ (Finset.mem_univ _))) R
  -- the limit `limUnder` agrees with the limit process almost surely
  have hX : (fun n ω =>
      (fun b => (((generationVector G.mult n R ω).mapDomain π) b : ℝ)) ⬝ᵥ v / ρ ^ n) =
      fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal :=
    funext fun n => funext fun ω =>
      dotProduct_classCount_div_eq_toReal G.mult π (fun a => (hv a).le) hρ0 n R ω
  have hlim := ae_tendsto_limitProcess_sum_generation_div Q.productionMeasure
    measurableChildren_mult hv' P.vec_ne_top (ENNReal.ofReal_pos.2 (zero_lt_one.trans hρ)).ne'
    ENNReal.ofReal_ne_top R
  refine EventuallyEq.trans ?_ hzero
  filter_upwards [hlim] with ω hω
  have e := fun n => congrFun (congrFun hX n) ω
  exact propext (Iff.of_eq (congrArg (· = (0 : ℝ))
    ((congrArg (limUnder atTop) (funext e)).trans hω.limUnder_eq)))

end CountableSkeleton

end PricedGrammars
