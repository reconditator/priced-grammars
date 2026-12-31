/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Census.DoubleReferenceRejoin
public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.Skeleton.FragmentCut
import PricedGrammars.DerivationLaw.Census.ReturnSpliceInjective

/-!
# Renewal inequalities that push the pressure strictly above a rate, with the uniqueness of a splice
  at a given path length

The size transform `F(z) = Σ_τ z^{|τ|} Q(τ)` of the derivations from a rule is finite below the
radius `e^{-𝒫(1)}`. Two injective constructions bound it from below by a multiple of itself.

* **Splicing returns of one path length.** A completed return inside a set of rules that no
  production of the set re-enters twice is determined, together with the derivation spliced into
  it, by the derivation the splice gives — once the number of rules on its path is fixed. (Fixing
  the size instead is the uniqueness of the cut; the path length is the finer handle when returns
  of one path but different hanging subtrees are compared, because those have one path length and
  many sizes.) So completed returns with one path length splice injectively, and
  `F(z) ≥ (Σ_ρ z^{|ρ|} u_ρ) · F(z)` over any finite family of them. A finite, positive `F(z)`
  forces the bracket to be at most `1`; a bracket above `1` forces `𝒫(1) ≥ −ln z`.
* **Filling a rejoining fragment.** A fragment with two distinguished holes at its root rule fills
  injectively with pairs, so `F(z) ≥ c(z) · F(z)²`; with any finite family of distinct derivations
  of total transform `A(z)`, a product `c(z)·A(z)` above `1` forces `𝒫(1) ≥ −ln z`.

Applied just below `z₀ = e^{-r}` these give strict inequalities `r < 𝒫(1)`: two distinct returns of
one path length, one of which turns at the rate `r`; or a family of returns of one path length, or
of derivations at a rule carrying a rejoining fragment, whose sizes and likelihoods grow
geometrically at the rate `r`.

## Main definitions

* `Skeleton.CompletedReturn.pathLength` — the number of rules on the path from the root of a
  completed return to its distinguished hole, both ends included.

## Main results

Uniqueness of a splice at a given path length (inside a set no production re-enters twice):
* `Skeleton.CompletedReturn.eq_of_splice_eq_of_pathLength` — at equal path lengths,
  splicing is injective in the pair (return, spliced derivation).
* `Skeleton.CompletedReturn.pathLength_graft` — path lengths add under grafting, the shared
  rule counted once.

Renewal criteria (proper, strictly positive rows on a productive grammar):
* `Skeleton.neg_log_le_pressure_of_returns` — the splicing criterion.
* `Skeleton.neg_log_le_pressure_of_rejoin` — the rejoining criterion.

Strict bounds (proper, strictly positive rows on a productive grammar):
* `Skeleton.perNodeRate_lt_pressure_of_ne` — two distinct completed returns of one path
  length inside a set no production re-enters twice: the per-node rate of either (of positive size)
  is strictly below `𝒫_R(1)`.
* `Skeleton.lt_pressure_of_returnFamily` — a family of completed returns of one path length,
  sizes `s₀ + j b` and factors `n₀ u^j` (`b > 0`), inside such a set: `ln(u)/b < 𝒫_R(1)`.
* `Skeleton.lt_pressure_of_rejoin_family` — a rejoining fragment at `R` and derivations from
  `R` of sizes `s₀ + j b` and likelihoods `n₀ u^j`: `ln(u)/b < 𝒫_R(1)`.

## Modeling decisions

* **Pricing coordinates.** The rows `Q` are the caller's: proper and strictly positive, and only
  read. The size transform is `BranchingGap.sizeTransform`; the link to the pressure is
  `BranchingGap.sizeTransform_ne_top_of_pressure_le`.
* **The path length counts rules, ends included**: it is the length of
  `BlockLift.Fragment.pathRules`, so the degenerate return (a bare hole) has path length `1` and a
  graft of two returns has path length one less than the sum. The fragment form of the path-length
  uniqueness is `BlockLift.Fragment.eq_hole_of_fill_eq_of_length`
  (`PricedGrammars.DerivationLaw.Census.ReturnSpliceInjective`).
* **Only re-entry twice is excluded**, as in the size form of the uniqueness: productions may
  carry any number of references outside the set.
* **Finite families.** Every criterion reads a finite family, indexed by a `Finset`, on which the
  construction is injective; that is all the strict corollaries need.
* **The rates are real numbers compared in `EReal`**, the pressure's type.

## Scope

These are lower bounds on `𝒫_R(1)` from explicit constructions. Nothing here says when such
constructions exist; the splicing criterion needs that no production re-enters the set twice, the
rejoining criterion needs a rejoining fragment. No upper bound on the pressure is proved. Nothing is
claimed about splice uniqueness when the set is re-entered twice by a production.

## Tags

size transform, renewal inequality, completed return, path length, splicing, injectivity,
rejoining fragment, pressure, strict bound
-/

@[expose] public section
section ReturnPathLength

namespace PricedGrammars

namespace BlockLift

namespace Fragment

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

end Fragment

end BlockLift

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace CompletedReturn

variable {C : Finset V} {R : V}

/-- **The path length of a completed return**: the number of rules on the path from its root to its
distinguished hole, both ends included. -/
def pathLength (ρ : G.CompletedReturn C R) : ℕ := (ρ.toFragment.pathRules ρ.targetHole).length

/-- **Splicing is injective in the pair, at equal path lengths**, when no production of a rule of
the set re-enters it twice. -/
theorem eq_of_splice_eq_of_pathLength (hE : ¬ G.EntersTwice C) {ρ ρ' : G.CompletedReturn C R}
    {σ σ' : G.Derivation R} (hlen : ρ.pathLength = ρ'.pathLength)
    (h : ρ.splice σ = ρ'.splice σ') : ρ = ρ' ∧ σ = σ' := by
  have hkey := Fragment.eq_hole_of_fill_eq_of_length hE ρ.toFragment ρ.targetHole
    (Fragment.spliceFun ρ.toFragment ρ.targetHole ρ.unique_hole σ) ρ.unique_hole ρ.path_mem
    ρ'.toFragment ρ'.targetHole (Fragment.spliceFun ρ'.toFragment ρ'.targetHole ρ'.unique_hole σ')
    ρ'.unique_hole ρ'.path_mem hlen h
  have hfill : ρ.toFragment.fill (Fragment.spliceFun ρ.toFragment ρ.targetHole ρ.unique_hole σ)
      = ρ.toFragment.fill (Fragment.spliceFun ρ.toFragment ρ.targetHole ρ.unique_hole σ') := by
    have hβ : ρ.toFragment = ρ'.toFragment := congrArg Sigma.fst hkey
    obtain ⟨β, u, hs, hpm⟩ := ρ
    obtain ⟨β', u', hs', hpm'⟩ := ρ'
    cases hβ
    have hu : u = u' := eq_of_heq (Sigma.mk.inj hkey).2
    cases hu
    exact h
  refine ⟨?_, ?_⟩
  · have hβ : ρ.toFragment = ρ'.toFragment := congrArg Sigma.fst hkey
    obtain ⟨β, u, hs, hpm⟩ := ρ
    obtain ⟨β', u', hs', hpm'⟩ := ρ'
    cases hβ
    have hu : u = u' := eq_of_heq (Sigma.mk.inj hkey).2
    cases hu
    rfl
  · have := Fragment.eq_of_fill_eq ρ.toFragment ρ.targetHole _ _ hfill
    rwa [Fragment.spliceFun_self, Fragment.spliceFun_self] at this

/-- **Path lengths add under grafting**, the rule shared at the junction counted once. -/
theorem pathLength_graft [DecidableEq V] (ρ σ : G.CompletedReturn C R) :
    (ρ.graft σ).pathLength + 1 = ρ.pathLength + σ.pathLength := by
  have h := Fragment.pathRules_plugHole ρ.toFragment ρ.targetHole σ.toFragment
    (fun S => Fragment.hole S) σ.targetHole
  have hpos := List.length_pos_of_mem (Fragment.root_mem_pathRules σ.toFragment σ.targetHole)
  change ((ρ.toFragment.plugAt ρ.targetHole σ.toFragment fun S => Fragment.hole S).pathRules
      (ρ.toFragment.plugHole ρ.targetHole σ.toFragment (fun S => Fragment.hole S)
          σ.targetHole)).length
      + 1 = ρ.pathLength + σ.pathLength
  rw [h, List.length_append, List.length_tail]
  unfold pathLength
  omega

end CompletedReturn

end Skeleton

end PricedGrammars

end ReturnPathLength

section RenewalBounds

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open BlockLift BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- An infinite size transform at `z > 0` puts the pressure at order one at least `−ln z`. Here `Q`
is proper. -/
theorem neg_log_le_pressure_of_sizeTransform_eq_top {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    {R : V} {z : ℝ} (hz : 0 < z) (h : sizeTransform G Q z R = ⊤) :
    ((-Real.log z : ℝ) : EReal) ≤ G.pressure Q R 1 := by
  by_contra hlt
  obtain ⟨t, hpt, htz⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have htz' : t < -Real.log z := by exact_mod_cast htz
  exact sizeTransform_ne_top_of_pressure_le hQp hz hpt.le (by linarith) h

/-- **The term of a spliced derivation in the size transform factors** into `z^{|ρ|} u_ρ`, with
`u_ρ` the product of the rows over the nodes of the return `ρ`, times the term of the derivation
spliced into it. Here `Q` is strictly positive and `0 < z`. -/
theorem sizeTransform_term_splice {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V} {R : V}
    (ρ : G.CompletedReturn C R) (τ : G.Derivation R) {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal z ^ DerivationLaw.nodeCount (ρ.splice τ) *
        ENNReal.ofReal ((ρ.splice τ).prob Q) =
      ENNReal.ofReal (z ^ ρ.size * Fragment.nodeProd Q ρ.toFragment) *
        (ENNReal.ofReal z ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob Q)) := by
  rw [CompletedReturn.nodeCount_splice, CompletedReturn.prob_splice, pow_add,
    ENNReal.ofReal_mul (pow_pos hz _).le, ENNReal.ofReal_pow hz.le,
    ENNReal.ofReal_mul (Fragment.nodeProd_pos hQ _).le]
  ring

/-- **Splicing a finite family of returns of one path length into the size transform.** Here `Q` is
strictly positive, no production of the set `C` of rules that the returns run through re-enters it
twice, the returns of the family are distinct and `z > 0`. -/
theorem sum_mul_sizeTransform_le {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hE : ¬ G.EntersTwice C) {R : V} {ι : Type*} (F : Finset ι) (f : ι → G.CompletedReturn C R)
    (hf : Set.InjOn f F) (hlen : ∀ i ∈ F, ∀ j ∈ F, (f i).pathLength = (f j).pathLength)
    {z : ℝ} (hz : 0 < z) :
    (∑ i ∈ F, ENNReal.ofReal (z ^ (f i).size * Fragment.nodeProd Q (f i).toFragment)) *
        sizeTransform G Q z R ≤ sizeTransform G Q z R := by
  set g : G.Derivation R → ℝ≥0∞ :=
    fun w => ENNReal.ofReal z ^ DerivationLaw.nodeCount w * ENNReal.ofReal (w.prob Q)
  have hS : sizeTransform G Q z R = ∑' w, g w := rfl
  have hinj : Function.Injective
      (fun x : {i // i ∈ F} × G.Derivation R => (f x.1.1).splice x.2) := by
    rintro ⟨⟨i, hi⟩, τ⟩ ⟨⟨j, hj⟩, τ'⟩ h
    obtain ⟨h1, h2⟩ := CompletedReturn.eq_of_splice_eq_of_pathLength hE (hlen i hi j hj) h
    have : i = j := hf hi hj h1
    subst this
    subst h2
    rfl
  calc (∑ i ∈ F, ENNReal.ofReal (z ^ (f i).size * Fragment.nodeProd Q (f i).toFragment)) *
        sizeTransform G Q z R
      = ∑' x : {i // i ∈ F} × G.Derivation R, g ((f x.1.1).splice x.2) := by
        rw [ENNReal.tsum_prod', Finset.sum_mul, ← Finset.tsum_subtype F]
        refine tsum_congr fun i => ?_
        rw [hS, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun τ => ?_
        exact (sizeTransform_term_splice hQ (f i.1) τ hz).symm
    _ ≤ ∑' w, g w := ENNReal.tsum_comp_le_tsum_of_injective hinj g
    _ = sizeTransform G Q z R := hS.symm

/-- **The splicing criterion.** At proper, strictly positive rows on a productive grammar, if a
finite family of distinct completed returns at `R` of one path length, inside a set no production
re-enters twice, has `Σ z^{|ρ|} u_ρ > 1` at some `z > 0`, `u_ρ` the product of the rows over `ρ`,
then `𝒫_R(1) ≥ −ln z`. -/
theorem neg_log_le_pressure_of_returns (hG : G.Productive) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hE : ¬ G.EntersTwice C) {R : V} {ι : Type*}
    (F : Finset ι) (f : ι → G.CompletedReturn C R) (hf : Set.InjOn f F)
    (hlen : ∀ i ∈ F, ∀ j ∈ F, (f i).pathLength = (f j).pathLength) {z : ℝ} (hz : 0 < z)
    (hsum : 1 < ∑ i ∈ F, z ^ (f i).size * Fragment.nodeProd Q (f i).toFragment) :
    ((-Real.log z : ℝ) : EReal) ≤ G.pressure Q R 1 := by
  refine neg_log_le_pressure_of_sizeTransform_eq_top hQp hz ?_
  by_contra htop
  have hpos := sizeTransform_pos hG hQ hz R
  have hle := sum_mul_sizeTransform_le hQ hE F f hf hlen hz
  have hsum' : (1 : ℝ≥0∞) <
      ∑ i ∈ F, ENNReal.ofReal (z ^ (f i).size * Fragment.nodeProd Q (f i).toFragment) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (pow_pos hz _).le (Fragment.nodeProd_pos hQ _).le]
    exact ENNReal.one_lt_ofReal.2 hsum
  have := ENNReal.mul_lt_mul_left hpos.ne' htop hsum'
  rw [one_mul] at this
  exact absurd hle (not_le.2 this)

/-- **Filling a rejoining fragment with pairs, inside the size transform.** Here `Q` is strictly
positive and `z > 0`. -/
theorem rejoin_mul_sizeTransform_sq_le {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {R : V}
    (γ : G.Rejoin R) {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (z ^ γ.size * Fragment.nodeProd Q γ.toFragment) *
        (sizeTransform G Q z R * sizeTransform G Q z R) ≤ sizeTransform G Q z R := by
  set g : G.Derivation R → ℝ≥0∞ :=
    fun w => ENNReal.ofReal z ^ DerivationLaw.nodeCount w * ENNReal.ofReal (w.prob Q)
  have hS : sizeTransform G Q z R = ∑' w, g w := rfl
  calc ENNReal.ofReal (z ^ γ.size * Fragment.nodeProd Q γ.toFragment) *
        (sizeTransform G Q z R * sizeTransform G Q z R)
      = ∑' x : G.Derivation R × G.Derivation R, g (γ.fill x.1 x.2) := by
        rw [ENNReal.tsum_prod', hS, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun σ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun τ => ?_
        simp only [g]
        rw [Rejoin.nodeCount_fill, Rejoin.prob_fill, pow_add, pow_add,
          ENNReal.ofReal_mul (pow_pos hz _).le, ENNReal.ofReal_pow hz.le,
          ENNReal.ofReal_mul (Fragment.nodeProd_pos hQ _).le,
          ENNReal.ofReal_mul (RootConditioning.prob_pos hQ σ).le]
        ring
    _ ≤ ∑' w, g w := ENNReal.tsum_comp_le_tsum_of_injective γ.fill_injective g
    _ = sizeTransform G Q z R := hS.symm

/-- **A finite family of distinct derivations sits under the size transform.** -/
theorem sum_term_le_sizeTransform (Q : G.ProdFun) {R : V} {ι : Type*} (F : Finset ι)
    (v : ι → G.Derivation R) (hv : Set.InjOn v F) (z : ℝ) :
    ∑ i ∈ F, ENNReal.ofReal z ^ DerivationLaw.nodeCount (v i) *
        ENNReal.ofReal ((v i).prob Q) ≤ sizeTransform G Q z R := by
  classical
  rw [← Finset.sum_image (f := fun w : G.Derivation R =>
    ENNReal.ofReal z ^ DerivationLaw.nodeCount w * ENNReal.ofReal (w.prob Q)) hv]
  exact ENNReal.sum_le_tsum _

/-- **The rejoining criterion.** At proper, strictly positive rows on a productive grammar, a
rejoining fragment `γ` at `R` and a finite family of distinct derivations from `R` whose transform
`A(z)` has `z^{|γ|} u_γ · A(z) > 1` at some `z > 0`, `u_γ` the product of the rows over `γ`, put
`𝒫_R(1) ≥ −ln z`. -/
theorem neg_log_le_pressure_of_rejoin (hG : G.Productive) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {R : V} (γ : G.Rejoin R) {ι : Type*} (F : Finset ι)
    (v : ι → G.Derivation R) (hv : Set.InjOn v F) {z : ℝ} (hz : 0 < z)
    (hsum : 1 < z ^ γ.size * Fragment.nodeProd Q γ.toFragment *
      ∑ i ∈ F, z ^ DerivationLaw.nodeCount (v i) * (v i).prob Q) :
    ((-Real.log z : ℝ) : EReal) ≤ G.pressure Q R 1 := by
  refine neg_log_le_pressure_of_sizeTransform_eq_top hQp hz ?_
  by_contra htop
  set S := sizeTransform G Q z R
  set c := ENNReal.ofReal (z ^ γ.size * Fragment.nodeProd Q γ.toFragment)
  have hpos : 0 < S := sizeTransform_pos hG hQ hz R
  have h1 : c * S ≤ 1 := by
    have h := rejoin_mul_sizeTransform_sq_le hQ γ hz
    rw [← mul_assoc] at h
    have h' : c * S * S ≤ 1 * S := by rwa [one_mul]
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' htop).1 h'
  have h2 := sum_term_le_sizeTransform Q F v hv z
  have hA : ∑ i ∈ F, ENNReal.ofReal z ^ DerivationLaw.nodeCount (v i) *
        ENNReal.ofReal ((v i).prob Q) =
      ENNReal.ofReal (∑ i ∈ F, z ^ DerivationLaw.nodeCount (v i) * (v i).prob Q) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (pow_pos hz _).le (RootConditioning.prob_pos hQ _).le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (pow_pos hz _).le, ENNReal.ofReal_pow hz.le]
  rw [hA] at h2
  have h3 : c * ENNReal.ofReal (∑ i ∈ F, z ^ DerivationLaw.nodeCount (v i) * (v i).prob Q)
      ≤ 1 := le_trans (by gcongr) h1
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_pos hz _).le (Fragment.nodeProd_pos hQ _).le)] at h3
  exact absurd (ENNReal.ofReal_le_one.1 h3) (not_le.2 hsum)

/-! ### Choosing the point just below the radius -/

/-- A continuous function above `1` at `1` stays above `1` at some point of `(0, 1)`. -/
theorem exists_mem_Ioo_one_lt {g : ℝ → ℝ} (hg : ContinuousAt g 1) (h1 : 1 < g 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 < g t := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 < g t :=
    (hg.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hIoo : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨t, ht, ht'⟩ := (hev.and hIoo).exists
  exact ⟨t, ht'.1, ht'.2, ht⟩

/-- `e^{-ln(u)/b}` raised to `b` is `1/u`, for `u > 0` and `b > 0`. -/
theorem exp_neg_div_pow_mul {u : ℝ} (hu : 0 < u) {b : ℕ} (hb : 0 < b) :
    Real.exp (-(Real.log u / b)) ^ b * u = 1 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hm : (b : ℝ) * -(Real.log u / b) = -Real.log u := by field_simp
  rw [← Real.exp_nat_mul, hm, Real.exp_neg, Real.exp_log hu, inv_mul_cancel₀ hu.ne']

/-- At `z = e^{-r} t` with `r = ln(u)/b`, a geometric factor `z^{s₀ + j b} n₀ u^j` is
`e^{-r s₀} n₀ t^{s₀ + j b}`, for `u > 0` and `b > 0`. -/
theorem geometric_term_eq {u : ℝ} (hu : 0 < u) {b : ℕ} (hb : 0 < b) (s₀ j : ℕ) (n₀ t : ℝ) :
    (Real.exp (-(Real.log u / b)) * t) ^ (s₀ + j * b) * (n₀ * u ^ j) =
      Real.exp (-(Real.log u / b)) ^ s₀ * n₀ * t ^ (s₀ + j * b) := by
  have hkey : Real.exp (-(Real.log u / b)) ^ b * u = 1 := exp_neg_div_pow_mul hu hb
  calc (Real.exp (-(Real.log u / b)) * t) ^ (s₀ + j * b) * (n₀ * u ^ j)
      = Real.exp (-(Real.log u / ↑b)) ^ s₀ * n₀ * t ^ (s₀ + j * b) *
          (Real.exp (-(Real.log u / ↑b)) ^ b * u) ^ j := by ring
    _ = _ := by rw [hkey, one_pow, mul_one]

/-- **A geometric family above the radius.** For `K > 0` there are `N` and `t ∈ (0,1)` with
`Σ_{j<N} K t^{s₀ + j b} > 1`. -/
theorem exists_geometric_sum_gt_one {K : ℝ} (hK : 0 < K) (s₀ b : ℕ) :
    ∃ N : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 < ∑ j ∈ Finset.range N, K * t ^ (s₀ + j * b) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / K)
  have h1 : 1 < ∑ j ∈ Finset.range N, K * (1 : ℝ) ^ (s₀ + j * b) := by
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rwa [div_lt_iff₀ hK] at hN
  obtain ⟨t, ht0, ht1, ht⟩ := exists_mem_Ioo_one_lt
    (g := fun t => ∑ j ∈ Finset.range N, K * t ^ (s₀ + j * b)) (by fun_prop) h1
  exact ⟨N, t, ht0, ht1, ht⟩

/-! ### Strict corollaries -/

/-- **A geometric family of returns of one path length lifts the pressure strictly above its
rate.** At proper, strictly positive rows on a productive grammar, inside a set no production
re-enters twice, completed returns `ρ j` at `R` of one path length with sizes `s₀ + j b` (`b > 0`)
and factors `n₀ u^j` (`n₀, u > 0`) give `ln(u)/b < 𝒫_R(1)`. -/
theorem lt_pressure_of_returnFamily (hG : G.Productive) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hE : ¬ G.EntersTwice C) {R : V}
    (ρ : ℕ → G.CompletedReturn C R) (hlen : ∀ i j, (ρ i).pathLength = (ρ j).pathLength)
    {s₀ b : ℕ} (hb : 0 < b) (hsize : ∀ j, (ρ j).size = s₀ + j * b) {n₀ u : ℝ} (hn₀ : 0 < n₀)
    (hu : 0 < u) (hprod : ∀ j, Fragment.nodeProd Q (ρ j).toFragment = n₀ * u ^ j) :
    ((Real.log u / b : ℝ) : EReal) < G.pressure Q R 1 := by
  set z₀ := Real.exp (-(Real.log u / b))
  have hK : 0 < z₀ ^ s₀ * n₀ := mul_pos (pow_pos (Real.exp_pos _) _) hn₀
  obtain ⟨N, t, ht0, ht1, hsum⟩ := exists_geometric_sum_gt_one hK s₀ b
  have hz : 0 < z₀ * t := mul_pos (Real.exp_pos _) ht0
  have hinj : Set.InjOn ρ (Finset.range N : Set ℕ) := by
    intro i _ j _ h
    have h' := congrArg CompletedReturn.size h
    rw [hsize, hsize] at h'
    have := Nat.add_left_cancel h'
    exact Nat.eq_of_mul_eq_mul_right hb this
  have hsum' : 1 < ∑ j ∈ Finset.range N,
      (z₀ * t) ^ (ρ j).size * Fragment.nodeProd Q (ρ j).toFragment := by
    refine hsum.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [hsize, hprod, geometric_term_eq hu hb]
  have hle := neg_log_le_pressure_of_returns hG hQp hQ hE (Finset.range N) ρ hinj
    (fun i _ j _ => hlen i j) hz hsum'
  refine lt_of_lt_of_le ?_ hle
  have hlog : -Real.log (z₀ * t) = Real.log u / b - Real.log t := by
    rw [Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_exp]
    ring
  rw [hlog]
  have : Real.log t < 0 := Real.log_neg ht0 ht1
  exact_mod_cast (by linarith : Real.log u / b < Real.log u / b - Real.log t)

/-- **A geometric family of distinct derivations lifts the pressure strictly above its rate at a
rule carrying a rejoining fragment.** At proper, strictly positive rows on a productive grammar,
a rejoining fragment at `R` and derivations `v j` from `R` with sizes `s₀ + j b` (`b > 0`) and
likelihoods `n₀ u^j` (`n₀, u > 0`) give `ln(u)/b < 𝒫_R(1)`. -/
theorem lt_pressure_of_rejoin_family (hG : G.Productive) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {R : V} (γ : G.Rejoin R) (v : ℕ → G.Derivation R) {s₀ b : ℕ}
    (hb : 0 < b) (hsize : ∀ j, DerivationLaw.nodeCount (v j) = s₀ + j * b) {n₀ u : ℝ}
    (hn₀ : 0 < n₀) (hu : 0 < u) (hprob : ∀ j, (v j).prob Q = n₀ * u ^ j) :
    ((Real.log u / b : ℝ) : EReal) < G.pressure Q R 1 := by
  set z₀ := Real.exp (-(Real.log u / b))
  set cγ := z₀ ^ γ.size * Fragment.nodeProd Q γ.toFragment
  have hcγ : 0 < cγ := mul_pos (pow_pos (Real.exp_pos _) _) (Fragment.nodeProd_pos hQ _)
  have hK : 0 < cγ * (z₀ ^ s₀ * n₀) := mul_pos hcγ (mul_pos (pow_pos (Real.exp_pos _) _) hn₀)
  obtain ⟨N, t, ht0, ht1, hsum⟩ := exists_geometric_sum_gt_one hK (γ.size + s₀) b
  have hz : 0 < z₀ * t := mul_pos (Real.exp_pos _) ht0
  have hinj : Set.InjOn v (Finset.range N : Set ℕ) := by
    intro i _ j _ h
    have h' := congrArg DerivationLaw.nodeCount h
    rw [hsize, hsize] at h'
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h')
  have hsum' : 1 < (z₀ * t) ^ γ.size * Fragment.nodeProd Q γ.toFragment *
      ∑ j ∈ Finset.range N, (z₀ * t) ^ DerivationLaw.nodeCount (v j) * (v j).prob Q := by
    refine hsum.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsize, hprob, geometric_term_eq hu hb, mul_pow]
    ring
  have hle := neg_log_le_pressure_of_rejoin hG hQp hQ γ (Finset.range N) v hinj hz hsum'
  refine lt_of_lt_of_le ?_ hle
  have hlog : -Real.log (z₀ * t) = Real.log u / b - Real.log t := by
    rw [Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_exp]
    ring
  rw [hlog]
  have : Real.log t < 0 := Real.log_neg ht0 ht1
  exact_mod_cast (by linarith : Real.log u / b < Real.log u / b - Real.log t)

/-- **Two distinct returns of one path length lift the pressure strictly above the per-node rate of
either.** At proper, strictly positive rows on a productive grammar, inside a set no production
re-enters twice, two distinct completed returns `A ≠ B` at `R` of one path length, `A` of positive
size, give `ln(u_A)/|A| < 𝒫_R(1)`, `u_A` the product of the rows over `A`. -/
theorem perNodeRate_lt_pressure_of_ne (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {C : Finset V} (hE : ¬ G.EntersTwice C)
    {R : V} {A B : G.CompletedReturn C R} (hAB : A ≠ B) (hlen : A.pathLength = B.pathLength)
    (hA : 0 < A.size) :
    ((Real.log (Fragment.nodeProd Q A.toFragment) / A.size : ℝ) : EReal) <
      G.pressure Q R 1 := by
  set r := Real.log (Fragment.nodeProd Q A.toFragment) / A.size
  set z₀ := Real.exp (-r)
  have huA := Fragment.nodeProd_pos hQ A.toFragment
  have huB := Fragment.nodeProd_pos hQ B.toFragment
  have hAone : z₀ ^ A.size * Fragment.nodeProd Q A.toFragment = 1 :=
    exp_neg_div_pow_mul huA hA
  set c := z₀ ^ B.size * Fragment.nodeProd Q B.toFragment
  have hc : 0 < c := mul_pos (pow_pos (Real.exp_pos _) _) huB
  have h1 : 1 < (1 : ℝ) ^ A.size + c * (1 : ℝ) ^ B.size := by
    simp only [one_pow, mul_one]
    linarith
  obtain ⟨t, ht0, ht1, ht⟩ := exists_mem_Ioo_one_lt
    (g := fun t => t ^ A.size + c * t ^ B.size) (by fun_prop) h1
  have hz : 0 < z₀ * t := mul_pos (Real.exp_pos _) ht0
  let f : Bool → G.CompletedReturn C R := fun b => if b then A else B
  have hinj : Set.InjOn f (Finset.univ : Finset Bool) := by
    intro x _ y _ h
    cases x <;> cases y <;> simp_all [f, Ne.symm hAB]
  have hsum : 1 < ∑ x ∈ (Finset.univ : Finset Bool),
      (z₀ * t) ^ (f x).size * Fragment.nodeProd Q (f x).toFragment := by
    refine ht.trans_eq ?_
    rw [Fintype.sum_bool]
    simp only [f, if_true, Bool.false_eq_true, if_false, mul_pow]
    linear_combination (-(t ^ A.size)) * hAone
  have hle := neg_log_le_pressure_of_returns hG hQp hQ hE Finset.univ f hinj
    (fun x _ y _ => by cases x <;> cases y <;> simp [f, hlen]) hz hsum
  refine lt_of_lt_of_le ?_ hle
  have hlog : -Real.log (z₀ * t) = r - Real.log t := by
    rw [Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_exp]
    ring
  rw [hlog]
  have : Real.log t < 0 := Real.log_neg ht0 ht1
  exact_mod_cast (by linarith : r < r - Real.log t)

end Skeleton

end PricedGrammars

end RenewalBounds
