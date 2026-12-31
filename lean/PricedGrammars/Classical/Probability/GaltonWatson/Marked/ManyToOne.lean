/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Potential
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterionKernel
import PricedGrammars.Classical.MeasureTheory.SigmaMeasurable
import PricedGrammars.Classical.NonnegKernel.PointMassAction
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum
import PricedGrammars.Classical.Probability.McDiarmid

/-!
# The many-to-one formula of the marked branching process

For the marked branching process of `MarkedGaltonWatson.markArrayLaw`, the expected sum over the
nodes of generation `n` of a function of the types and marks along their ancestral lines is an
iterated kernel over type paths applied to that function — the many-to-one formula in path
form, in `[0, ∞]` and with no moment hypothesis. Its node-only form, the generation means and
the expected totals over the tree (with and without a geometric discount in the depth) are
corollaries, read through the mean kernel of the offspring laws.

## Main definitions

* `MarkedGaltonWatson.ancestralLine` — the types and marks from the root to a node.
* `MarkedGaltonWatson.pathMean` — the mean over ancestral lines: the kernel
  `(R, x) ↦ ∑_S c R x S · δ_S ⊗ μ S` iterated from `μ R` and applied to a function of a line.
* `MarkedGaltonWatson.offspringLaw` — the law of the offspring vector of a type-`R` node; its
  mean kernel `MultitypeGaltonWatson.meanKernel (offspringLaw c μ)` is the mean kernel of the
  process.

## Main results

Throughout: the laws `μ R` are probability measures, the type set is countable and the children
counts are measurable in the mark (`MarkedGaltonWatson.MeasurableChildren`); the functions
integrated are measurable and `[0, ∞]`-valued.

* `MarkedGaltonWatson.lintegral_sum_generation_ancestralLine` — **the many-to-one formula in
  path form**: `𝔼[∑_{u ∈ gen n} F(ancestral line of u)] = pathMean c μ n R₀ F`.
* `MarkedGaltonWatson.lintegral_sum_generation` — the node-only form
  `𝔼[∑_{u ∈ gen n} f(type u, mark u)] = (M ^ n • ∫ f)(R₀)`, `M` the mean kernel.
* `MarkedGaltonWatson.lintegral_generationVector` — the generation means
  `𝔼[Z_n(S)] = (M ^ n)(R₀, S)`.
* `MarkedGaltonWatson.lintegral_tsum_mul_sum_generation`,
  `MarkedGaltonWatson.lintegral_tsum_sum_generation`,
  `MarkedGaltonWatson.lintegral_tsum_pow_mul_sum_generation` — the expected total of `f` over the
  tree with depth weights `a n`, without weights (the potential of `M` at `∫ f`) and with the
  weight `r ^ (n + 1)` at depth `n` (the potential of `r • M` at `r • ∫ f`); the tree may be
  infinite.
* `MarkedGaltonWatson.meanKernel_offspringLaw_apply` — the entries of the mean kernel.

## Modeling decisions

* Lines of length `n` are maps `Fin (n + 1) → Σ R, P R` with the product σ-algebra of the sigma
  σ-algebra of the marks (`measurable_sigma`: a function of a type and a mark is measurable when
  it is measurable in the mark at every type); the ancestral line of an address that is not a
  node is defined and read only for the nodes of the generation summed over.
* The mean over ancestral lines is defined by recursion from the root; no measure on lines is
  built, and the kernel is never assumed to have finite mass.
* The mean kernel is `MultitypeGaltonWatson.meanKernel` of the offspring laws (the
  images of the mark laws under the children map), so the kernel layer applies to it as it is.

## Scope

* Expectations are in `[0, ∞]`; integrable real forms, second moments and martingales are not
  stated.
* Countably many types and measurable children counts are assumed throughout.
* No size-biased law, spine or change of measure is constructed; `pathMean` is the expectation
  it would integrate, not a law.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986).
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016.

## Tags

branching process, many-to-one formula, mean kernel, generation means, ancestral line, marked
tree, countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open ProbabilityTheory.BoundedDifferences (measurable_cons_uncurry)
open scoped ENNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v}

/-- **The ancestral line** of the address `u`, of length `n`, in the tree from a root of type
`R₀`: the types and marks at the prefixes of `u` of lengths `0, …, n`, from the root to `u`. It
is read for the nodes `u` of generation `n`. -/
def ancestralLine (n : ℕ) (R₀ : V) (ω : Sample P) (u : Address V) : Fin (n + 1) → Σ R, P R :=
  fun k => ⟨typeAt R₀ (u.take k), markAt R₀ ω (u.take k)⟩

/-- The ancestral line of `s :: v` is the root's type and mark followed by the ancestral line of
`v` in the subtree at the slot `s`. -/
theorem ancestralLine_cons (n : ℕ) (R₀ : V) (ω : Sample P) (s : V × ℕ) (v : Address V) :
    ancestralLine (n + 1) R₀ ω (s :: v) =
      Fin.cons ⟨R₀, ω [] R₀⟩ (ancestralLine n s.1 (shift [s] ω) v) := by
  funext k
  refine Fin.cases rfl (fun j => ?_) k
  rfl

/-- The last entry of the ancestral line of a node of generation `n` is its type and mark. -/
theorem ancestralLine_last {n : ℕ} (R₀ : V) (ω : Sample P) {u : Address V} (hu : u.length = n) :
    ancestralLine n R₀ ω u (Fin.last n) = ⟨typeAt R₀ u, markAt R₀ ω u⟩ := by
  simp only [ancestralLine, Fin.val_last]
  rw [List.take_of_length_le hu.le]

variable [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

/-- The ancestral line of a fixed address is a measurable function of the sample. -/
theorem measurable_ancestralLine (n : ℕ) (R₀ : V) (u : Address V) :
    Measurable fun ω : Sample P => ancestralLine n R₀ ω u :=
  measurable_pi_lambda _ fun k => (measurable_sigmaMk _).comp
    ((measurable_markAt R₀ (u.take k)).mono (filtration.le _) le_rfl)

variable (c) in
/-- **The mean over ancestral lines**: the kernel `(R, x) ↦ ∑_S c R x S · δ_S ⊗ μ S` on types
and marks, iterated `n` times from `μ R` and applied to `F`, a function of the types and marks
along a line of length `n`:
`pathMean 0 R F = ∫⁻ x, F ⟨R, x⟩ ∂μ R` and
`pathMean (n + 1) R F = ∫⁻ x, ∑' S, c R x S · pathMean n S (F (⟨R, x⟩, ·)) ∂μ R`. -/
def pathMean (μ : ∀ R, Measure (P R)) :
    (n : ℕ) → V → ((Fin (n + 1) → Σ R, P R) → ℝ≥0∞) → ℝ≥0∞
  | 0, R, F => ∫⁻ x, F (fun _ => ⟨R, x⟩) ∂μ R
  | n + 1, R, F =>
      ∫⁻ x, ∑' S, (c R x S : ℝ≥0∞) * pathMean μ n S (fun l => F (Fin.cons ⟨R, x⟩ l)) ∂μ R

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-! ### The many-to-one formula -/

/-- **The many-to-one formula in path form.** For every measurable `F ≥ 0` of the types and marks
along a line of length `n`, the expected sum of `F` over the ancestral lines of the nodes of
generation `n` is the mean of `F` over ancestral lines; in `[0, ∞]`, with no moment
hypothesis. -/
theorem lintegral_sum_generation_ancestralLine [Countable V] (hc : MeasurableChildren c)
    (n : ℕ) (R₀ : V) {F : (Fin (n + 1) → Σ R, P R) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∑ u ∈ generation c n R₀ ω, F (ancestralLine n R₀ ω u) ∂markArrayLaw μ =
      pathMean c μ n R₀ F := by
  induction n generalizing R₀ with
  | zero =>
    have hl : ∀ ω : Sample P, ancestralLine 0 R₀ ω [] = fun _ => ⟨R₀, ω [] R₀⟩ := fun ω => by
      funext k
      obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
      rfl
    simp only [generation_zero, sum_singleton, hl, pathMean]
    exact ((measurePreserving_eval_infinitePi μ R₀).comp
      (measurePreserving_eval_infinitePi _ [])).lintegral_comp
      (hF.comp (measurable_pi_lambda _ fun _ => measurable_sigmaMk R₀))
  | succ n ih =>
    simp_rw [sum_generation_succ, ancestralLine_cons]
    rw [lintegral_sum_slots μ hc R₀ (H := fun σ x ω' => ∑ v ∈ generation c n σ.1 ω',
      F (Fin.cons ⟨R₀, x⟩ (ancestralLine n σ.1 ω' v))) fun σ =>
        measurable_apply_of_measurableSet_eq measurable_id
          (T := fun p : P R₀ × Sample P => generation c n σ.1 p.2)
          (fun t => measurable_snd (filtration.le n _ (measurableSet_generation_eq hc n σ.1 t)))
          (F := fun t p => ∑ v ∈ t, F (Fin.cons ⟨R₀, p.1⟩ (ancestralLine n σ.1 p.2 v)))
          fun t => Finset.measurable_sum t fun v _ => hF.comp
            ((measurable_cons_uncurry (β := fun _ => Σ R, P R) (n := n + 1)).comp
              (f := fun p : P R₀ × Sample P =>
                ((⟨R₀, p.1⟩ : Σ R, P R), ancestralLine n σ.1 p.2 v))
              (((measurable_sigmaMk R₀).comp measurable_fst).prodMk
                ((measurable_ancestralLine n σ.1 v).comp measurable_snd)))]
    simp only [pathMean]
    refine lintegral_congr fun x => ?_
    rw [Finset.sum_congr rfl fun σ _ => ih σ.1 (F := fun l => F (Fin.cons ⟨R₀, x⟩ l))
      (hF.comp ((measurable_cons_uncurry (β := fun _ => Σ R, P R) (n := n + 1)).comp
        (f := fun l => ((⟨R₀, x⟩ : Σ R, P R), l)) (measurable_const.prodMk measurable_id)))]
    exact sum_slots_eq_tsum (c R₀ x) fun S => pathMean c μ n S fun l => F (Fin.cons ⟨R₀, x⟩ l)

/-! ### The mean kernel and the node-only form -/

variable (c) in
/-- **The offspring law** of a type-`R` node: the law of its offspring vector `c R x`,
`x ∼ μ R`, as a vector of counts. Its mean kernel `MultitypeGaltonWatson.meanKernel` is the mean
kernel of the process. -/
def offspringLaw (R : V) : Measure (V → ℕ) := (μ R).map fun x => ⇑(c R x)

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The entries of the mean kernel of the process: the mean number of type-`S` children of a
type-`R` node. -/
theorem meanKernel_offspringLaw_apply (hc : MeasurableChildren c) (R S : V) :
    MultitypeGaltonWatson.meanKernel (offspringLaw c μ) R S = ∫⁻ x, (c R x S : ℝ≥0∞) ∂μ R := by
  rw [MultitypeGaltonWatson.meanKernel_apply, MultitypeGaltonWatson.lmeanMatrix_apply,
    offspringLaw]
  exact lintegral_map ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp
    (measurable_pi_apply S)) (measurable_pi_lambda _ fun S => hc R S)

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The mean over ancestral lines of a function of the last type and mark is the action of the
`n`-th power of the mean kernel on the integrated function. -/
theorem pathMean_last [Countable V] (hc : MeasurableChildren c) (f : ∀ R, P R → ℝ≥0∞) (n : ℕ)
    (R : V) :
    pathMean c μ n R (fun l => f (l (Fin.last n)).1 (l (Fin.last n)).2) =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • fun S => ∫⁻ x, f S x ∂μ S) R := by
  induction n generalizing R with
  | zero => simp [pathMean]
  | succ n ih =>
    simp only [pathMean]
    have hS : ∀ (x : P R) (S : V), (pathMean c μ n S fun l =>
        f ((Fin.cons (⟨R, x⟩ : Σ R, P R) l : Fin (n + 2) → Σ R, P R) (Fin.last (n + 1))).1
          ((Fin.cons (⟨R, x⟩ : Σ R, P R) l : Fin (n + 2) → Σ R, P R) (Fin.last (n + 1))).2) =
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
          fun S => ∫⁻ x, f S x ∂μ S) S := fun _ S => ih S
    simp_rw [hS]
    rw [lintegral_tsum (f := fun S (x : P R) => (c R x S : ℝ≥0∞) *
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n • fun S => ∫⁻ x, f S x ∂μ S) S)
      fun S => ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp
        (hc R S)).aemeasurable.mul_const _, (NonnegKernel.pow_succ_smul _ n _).2,
      NonnegKernel.smul_apply]
    exact tsum_congr fun S => by
      have hm : Measurable fun x : P R => (c R x S : ℝ≥0∞) :=
        (measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp (hc R S)
      rw [lintegral_mul_const _ hm]
      exact congrArg (· * _) (meanKernel_offspringLaw_apply μ hc R S).symm

/-- **The many-to-one formula, node-only form**: for measurable `f ≥ 0` of the type and mark of a
node, the expected sum of `f` over generation `n` is `(M ^ n • ∫ f)(R₀)`, `M` the mean kernel;
in `[0, ∞]`, with no moment hypothesis. -/
theorem lintegral_sum_generation [Countable V] (hc : MeasurableChildren c)
    {f : ∀ R, P R → ℝ≥0∞} (hf : ∀ R, Measurable (f R)) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) (markAt R₀ ω u) ∂markArrayLaw μ =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
        fun S => ∫⁻ x, f S x ∂μ S) R₀ := by
  rw [← pathMean_last μ hc, ← lintegral_sum_generation_ancestralLine μ hc n R₀
    (F := fun l => f (l (Fin.last n)).1 (l (Fin.last n)).2)
    ((measurable_sigma (f := fun p : Σ R, P R => f p.1 p.2) hf).comp
      (measurable_pi_apply (Fin.last n)))]
  refine lintegral_congr fun ω => Finset.sum_congr rfl fun u hu => ?_
  rw [ancestralLine_last R₀ ω (length_of_mem_generation hu)]

/-- **The generation means**: the expected number of type-`S` nodes of generation `n` is the
`(R₀, S)` entry of the `n`-th power of the mean kernel, in `[0, ∞]`. -/
theorem lintegral_generationVector [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R₀ S : V) :
    ∫⁻ ω, (generationVector c n R₀ ω S : ℝ≥0∞) ∂markArrayLaw μ =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n) R₀ S := by
  classical
  have h := lintegral_sum_generation μ hc (f := fun T _ => if T = S then 1 else 0)
    (fun _ => measurable_const) n R₀
  simp only [lintegral_const, measure_univ, mul_one, NonnegKernel.smul_ite_eq_apply] at h
  rw [← h]
  refine lintegral_congr fun ω => ?_
  simp [generationVector, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-! ### Expected totals over the tree -/

/-- **The expected total over the tree with depth weights**: for measurable `f ≥ 0` of the type
and mark of a node and weights `a n` on the depths,
`𝔼[∑_n a n · ∑_{u ∈ gen n} f] = ∑_n a n · (M ^ n • ∫ f)(R₀)`, in `[0, ∞]`; the tree may be
infinite. -/
theorem lintegral_tsum_mul_sum_generation [Countable V] (hc : MeasurableChildren c)
    {f : ∀ R, P R → ℝ≥0∞} (hf : ∀ R, Measurable (f R)) (a : ℕ → ℝ≥0∞) (R₀ : V) :
    ∫⁻ ω, ∑' n, a n * ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) (markAt R₀ ω u)
        ∂markArrayLaw μ =
      ∑' n, a n * (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n •
        fun S => ∫⁻ x, f S x ∂μ S) R₀ := by
  have hm : ∀ n, Measurable fun ω : Sample P =>
      ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) (markAt R₀ ω u) := fun n =>
    measurable_sum_generation hc n R₀ fun u =>
      (hf _).comp ((measurable_markAt R₀ u).mono (filtration.le _) le_rfl)
  rw [lintegral_tsum fun n => ((hm n).const_mul (a n)).aemeasurable]
  exact tsum_congr fun n => by rw [lintegral_const_mul _ (hm n), lintegral_sum_generation μ hc hf]

/-- **The expected total over the tree**: `𝔼[∑_{u ∈ tree} f] = (potential of M at ∫ f)(R₀)`, in
`[0, ∞]`; the tree may be infinite. -/
theorem lintegral_tsum_sum_generation [Countable V] (hc : MeasurableChildren c)
    {f : ∀ R, P R → ℝ≥0∞} (hf : ∀ R, Measurable (f R)) (R₀ : V) :
    ∫⁻ ω, ∑' n, ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) (markAt R₀ ω u) ∂markArrayLaw μ =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).potential
        (fun S => ∫⁻ x, f S x ∂μ S) R₀ := by
  have h := lintegral_tsum_mul_sum_generation μ hc hf 1 R₀
  simp only [Pi.one_apply, one_mul] at h
  exact h

/-- **The discounted expected total over the tree**: with the weight `r ^ (n + 1)` at depth `n`,
`𝔼[∑_n r ^ (n + 1) ∑_{u ∈ gen n} f] = (potential of r • M at r • ∫ f)(R₀)`, in `[0, ∞]`. -/
theorem lintegral_tsum_pow_mul_sum_generation [Countable V] (hc : MeasurableChildren c)
    {f : ∀ R, P R → ℝ≥0∞} (hf : ∀ R, Measurable (f R)) (r : ℝ≥0∞) (R₀ : V) :
    ∫⁻ ω, ∑' n, r ^ (n + 1) * ∑ u ∈ generation c n R₀ ω, f (typeAt R₀ u) (markAt R₀ ω u)
        ∂markArrayLaw μ =
      (r • MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).potential
        (r • fun S => ∫⁻ x, f S x ∂μ S) R₀ := by
  rw [lintegral_tsum_mul_sum_generation μ hc hf]
  refine tsum_congr fun n => ?_
  rw [smul_pow, smul_assoc, smul_comm _ r, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, pow_succ, mul_assoc]

end MarkedGaltonWatson
