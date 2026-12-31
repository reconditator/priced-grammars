/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.FieldTheory.RealAlgebraicFunction
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Classical.FieldTheory.JacobianAlgebraic
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.LinearWallLimits

/-!
# The share vectors of the size tilt converge at the wall (existence)

On a finite productive skeleton, at proper strictly positive rows `Q` of mean-matrix real radius
at most one (`ρ(M_Q) ≤ 1`) and a positive charge `γ`, the read-off share vector
`chartInv γ (sizeTiltRows Q x)` of the size tilt has a limit as `x` tends to the wall `x*` (the
least radius of convergence of the size transforms) from below, and as `x → ∞` when `x* = ∞`.

## Main results

* `Skeleton.tiltWall` — the least radius of convergence over the rules.
* `Skeleton.sizeTiltRows_safe_of_lt_tiltWall` — below the wall the size tilt is proper, strictly
  positive and subcritical (by the finite-expected-size route).
* `Skeleton.chartInv_sizeTiltRows_bounded` — the read-off shares lie in `[0, n_R]` below the wall.
* `Skeleton.continuousOn_chartInv_sizeTiltRows` — the read-off is continuous in `x` below the wall.
* `Skeleton.analyticAt_sizeTransform_toReal` — the size transform is analytic below a finite
  point.
* `Skeleton.exists_polynomial_relation_chartInv_sizeTiltRows` — the read-off satisfies one nonzero
  bivariate polynomial relation `P(x, m_x(p)) = 0` on all of `(0, x*)` (by analyticity below the
  wall and algebraic dependence), by
  `RealAlgebraicFunction.exists_rel_of_isRatFn`.
* `Skeleton.exists_tendsto_chartInv_sizeTiltRows` — the limit exists.

## Modeling decisions

* The hypothesis is `IsProperLaw` (rows sum to one) with `IsPositiveLaw` and
  `realRadius (meanMatrix Q) ≤ 1`; positivity excludes zero entries (see `SizeTiltLimitSupport` for
  them).
* The per-production share `σ_x(p)` is `chartInv γ (sizeTiltRows Q x) R p / n R`; the library's
  read-off is the
  share `m_x = n_R σ_x`, which converges iff `σ_x` does.

## Scope

Strictly positive rows only (see Modeling decisions). The hypothesis `ρ(M_Q) ≤ 1` is used only to
place the wall at or beyond `1`; the continuity theorem and the polynomial
relation do not assume it. Nothing is said about the value of
the limit here.

## Tags

size tilt, share vector, wall, algebraic function
-/

@[expose] public section

open Filter Topology Polynomial
open scoped Matrix

namespace PricedGrammars.TiltLimit

/-- The value of a bivariate polynomial `G ∈ ℝ[X][X]` at `(x, y)`. -/
noncomputable def rel (G : ℝ[X][X]) (x y : ℝ) : ℝ := (G.eval (C y)).eval x

lemma rel_eq_eval_map (G : ℝ[X][X]) (x y : ℝ) :
    rel G x y = (G.map (Polynomial.evalRingHom x)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [rel, Polynomial.eval_add, Polynomial.map_add] at *; rw [hp, hq]
  | monomial n a => simp [rel]

/-- A bivariate polynomial that vanishes at infinitely many `y` is zero: if `rel G x y = 0` for all
`x` and infinitely many `y`, then `G = 0`. -/
lemma eq_zero_of_rel_zero_infinite (G : ℝ[X][X]) (S : Set ℝ) (hS : S.Infinite)
    (h : ∀ y ∈ S, G.eval (C y) = 0) : G = 0 := by
  have h1 : ∀ x : ℝ, G.map (Polynomial.evalRingHom x) = 0 := fun x => by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hS.mono fun y hy => ?_)
    have := rel_eq_eval_map G x y
    simp only [rel, h y hy, Polynomial.eval_zero] at this
    exact this.symm
  ext n : 1
  refine Polynomial.funext fun x => ?_
  have := congrArg (fun P => Polynomial.coeff P n) (h1 x)
  simpa using this

lemma exists_gt_mem_of_frequently {a b c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo a b))
    (hlt : ∃ᶠ x in 𝓝[<] b, f x < c) (hgt : ∃ᶠ x in 𝓝[<] b, c < f x) (hab : a < b) :
    ∀ x0 < b, ∃ x, max x0 a < x ∧ x < b ∧ f x = c := by
  intro x0 hx0
  have hm : max x0 a < b := max_lt hx0 hab
  have hIoo : Set.Ioo (max x0 a) b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hm
  obtain ⟨x1, h1, h1'⟩ := (hlt.and_eventually (Filter.eventually_of_mem hIoo fun _ h => h)).exists
  obtain ⟨x2, h2, h2'⟩ := (hgt.and_eventually (Filter.eventually_of_mem hIoo fun _ h => h)).exists
  have hsub : Set.uIcc x1 x2 ⊆ Set.Ioo a b := by
    intro z hz
    rcases Set.mem_uIcc.1 hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h1'.1 hz1), lt_of_le_of_lt hz2 h2'.2⟩
    · exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h2'.1 hz1), lt_of_le_of_lt hz2 h1'.2⟩
  have hc : c ∈ Set.uIcc (f x1) (f x2) := Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc (hf.mono hsub) hc
  have hz' := hsub hz
  have hzlo : max x0 a < z := by
    rcases Set.mem_uIcc.1 hz with ⟨hz1, _⟩ | ⟨hz1, _⟩
    · exact lt_of_lt_of_le h1'.1 hz1
    · exact lt_of_lt_of_le h2'.1 hz1
  exact ⟨z, hzlo, hz'.2, hfz⟩

/-- The abstract no-oscillation step: a function bounded near the filter, with every intermediate
level hit on an infinite set where the relation holds, converges. Here the relation at `x` is
`G(x, f(x)) = 0`, with `f` the function and `G` a nonzero polynomial in two variables. -/
theorem exists_tendsto_of_polynomial_relation {F : Filter ℝ} [F.NeBot] {f : ℝ → ℝ} {G : ℝ[X][X]}
    (hG : G ≠ 0) {B : ℝ} (hB : ∀ᶠ x in F, |f x| ≤ B)
    (hinf : ∀ c, (∃ᶠ x in F, f x < c) → (∃ᶠ x in F, c < f x) →
      {x | f x = c ∧ rel G x (f x) = 0}.Infinite) :
    ∃ L, Tendsto f F (𝓝 L) := by
  have hup : F.IsBoundedUnder (· ≤ ·) f :=
    ⟨B, Filter.eventually_map.2 (hB.mono fun x hx => (abs_le.1 hx).2)⟩
  have hlo : F.IsBoundedUnder (· ≥ ·) f :=
    ⟨-B, Filter.eventually_map.2 (hB.mono fun x hx => (abs_le.1 hx).1)⟩
  by_cases heq : liminf f F = limsup f F
  · exact ⟨_, tendsto_of_liminf_eq_limsup (a := liminf f F) rfl heq.symm hup hlo⟩
  exfalso
  have hlt : liminf f F < limsup f F := lt_of_le_of_ne (liminf_le_limsup hup hlo) heq
  refine hG (eq_zero_of_rel_zero_infinite G (Set.Ioo (liminf f F) (limsup f F))
    (Set.Ioo_infinite hlt) fun c hc => ?_)
  have h1 : ∃ᶠ x in F, f x < c :=
    frequently_lt_of_liminf_lt (by exact hup.isCoboundedUnder_flip) hc.1
  have h2 : ∃ᶠ x in F, c < f x :=
    frequently_lt_of_lt_limsup (by exact hlo.isCoboundedUnder_flip) hc.2
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((hinf c h1 h2).mono fun x hx => ?_)
  have := hx.2
  rw [hx.1] at this
  simpa [rel] using this

/-- **The limit as `x ↑ b`** of a continuous bounded function on `(a, b)` satisfying a nonzero
polynomial relation. -/
theorem exists_tendsto_nhdsLT_of_polynomial_relation {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) {B : ℝ} (hB : ∀ x ∈ Set.Ioo a b, |f x| ≤ B)
    {G : ℝ[X][X]} (hG : G ≠ 0) (hrel : ∀ x ∈ Set.Ioo a b, rel G x (f x) = 0) :
    ∃ L, Tendsto f (𝓝[<] b) (𝓝 L) := by
  have : (𝓝[<] b).NeBot := nhdsLT_neBot b
  refine exists_tendsto_of_polynomial_relation hG (B := B)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) hB) fun c h1 h2 => ?_
  have hex := exists_gt_mem_of_frequently hf h1 h2 hab
  have hT : {x | x ∈ Set.Ioo a b ∧ f x = c}.Infinite := by
    intro hfin
    obtain ⟨x, hx1, hx2, hx3⟩ := hex a hab
    have hne : {x | x ∈ Set.Ioo a b ∧ f x = c}.Nonempty :=
      ⟨x, ⟨lt_of_le_of_lt (le_max_right _ _) hx1, hx2⟩, hx3⟩
    have hmem := hne.csSup_mem hfin
    obtain ⟨y, hy1, hy2, hy3⟩ := hex (sSup {x | x ∈ Set.Ioo a b ∧ f x = c}) hmem.1.2
    have hle := le_csSup hfin.bddAbove (show y ∈ {x | x ∈ Set.Ioo a b ∧ f x = c} from
      ⟨⟨lt_of_le_of_lt (le_max_right _ _) hy1, hy2⟩, hy3⟩)
    exact absurd hy1 (not_lt.2 (le_trans hle (le_max_left _ _)))
  refine hT.mono fun x hx => ⟨hx.2, ?_⟩
  rw [hx.2]
  exact hx.2 ▸ (hx.2 ▸ hrel x hx.1)

/-- The IVT step at `+∞`: levels crossed frequently are hit arbitrarily far out. Here `f` is
continuous on `(a, ∞)`. -/
lemma exists_gt_mem_of_frequently_atTop {a c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi a))
    (hlt : ∃ᶠ x in atTop, f x < c) (hgt : ∃ᶠ x in atTop, c < f x) :
    ∀ x0, ∃ x, max x0 a < x ∧ f x = c := by
  intro x0
  have hIoo : Set.Ioi (max x0 a) ∈ (atTop : Filter ℝ) := Ioi_mem_atTop _
  obtain ⟨x1, h1, h1'⟩ := (hlt.and_eventually (Filter.eventually_of_mem hIoo fun _ h => h)).exists
  obtain ⟨x2, h2, h2'⟩ := (hgt.and_eventually (Filter.eventually_of_mem hIoo fun _ h => h)).exists
  have hsub : Set.uIcc x1 x2 ⊆ Set.Ioi (max x0 a) := by
    intro z hz
    rcases Set.mem_uIcc.1 hz with ⟨hz1, _⟩ | ⟨hz1, _⟩
    · exact lt_of_lt_of_le h1' hz1
    · exact lt_of_lt_of_le h2' hz1
  have hsub' : Set.uIcc x1 x2 ⊆ Set.Ioi a := fun z hz =>
    show a < z from lt_of_le_of_lt (le_max_right _ _) (hsub hz)
  have hc : c ∈ Set.uIcc (f x1) (f x2) := Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc (hf.mono hsub') hc
  exact ⟨z, hsub hz, hfz⟩

/-- **The limit as `x → ∞`** of a continuous bounded function on `(a, ∞)` satisfying a nonzero
polynomial relation. -/
theorem exists_tendsto_atTop_of_polynomial_relation {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi a)) {B : ℝ} (hB : ∀ x ∈ Set.Ioi a, |f x| ≤ B)
    {G : ℝ[X][X]} (hG : G ≠ 0) (hrel : ∀ x ∈ Set.Ioi a, rel G x (f x) = 0) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  refine exists_tendsto_of_polynomial_relation hG (B := B)
    (Filter.eventually_of_mem (Ioi_mem_atTop a) hB) fun c h1 h2 => ?_
  have hex := exists_gt_mem_of_frequently_atTop hf h1 h2
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
  obtain ⟨y, hy1, hy2⟩ := hex M
  have hy : y ∈ {x | f x = c ∧ rel G x (f x) = 0} :=
    ⟨hy2, by rw [hy2]; exact hy2 ▸ hrel y (lt_of_le_of_lt (le_max_right _ _) hy1)⟩
  exact absurd (hM hy) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hy1))

end PricedGrammars.TiltLimit

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The wall of the size tilt**: the least radius of convergence of the size transform over the
rules (`x*`). -/
noncomputable def tiltWall (G : Skeleton V) (Q : G.ProdFun) : ENNReal := ⨅ R, G.sizeWall Q R

/-- **Below the wall the size tilt is proper, strictly positive and subcritical.** Here `G` is
productive, `Q` is proper and strictly positive and `x` is positive. -/
theorem sizeTiltRows_safe_of_lt_tiltWall (hprod : G.Productive)
    {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q) {x : ℝ} (hx0 : 0 < x)
    (hx : ENNReal.ofReal x < G.tiltWall Q) (hQ : G.IsProperLaw Q) :
    G.IsProperLaw (G.sizeTiltRows Q x) ∧ G.IsPositiveLaw (G.sizeTiltRows Q x) ∧
      G.IsSubcriticalLaw (G.sizeTiltRows Q x) := by
  have hlt : ∀ T, ENNReal.ofReal x < G.sizeWall Q T := fun T => lt_of_lt_of_le hx (iInf_le _ T)
  have hntop : ∀ T, BranchingGap.sizeTransform G Q x T ≠ ⊤ := fun T =>
    sizeTransform_ne_top_of_lt_sizeWall (hlt T)
  have hne0 : ∀ T, BranchingGap.sizeTransform G Q x T ≠ 0 := fun T =>
    (BranchingGap.sizeTransform_pos hprod hpos hx0 T).ne'
  have hprop := isProperLaw_sizeTiltRows hQ.1 hx0.le hntop hne0
  refine ⟨hprop, isPositiveLaw_sizeTiltRows hpos hx0 hntop hne0, ?_⟩
  refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hprop
    (tsum_ofReal_prob_sizeTiltRows hx0.le hntop hne0) (fun T => ?_)
  rw [← sizeTiltExpectedSize_eq_tsum hx0.le hntop hne0 T]
  exact sizeTiltExpectedSize_ne_top_of_lt_sizeWall hx0.le (hlt T) (hne0 T)

/-- **The read-off shares of the size tilt are bounded**: in `[0, n_R]` below the wall. Here `G` is
productive, `γ` is a positive charge, `Q` is proper and strictly positive and `x` is positive. -/
theorem chartInv_sizeTiltRows_bounded (hprod : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {x : ℝ}
    (hx0 : 0 < x) (hx : ENNReal.ofReal x < G.tiltWall Q) (R : V) (p : G.Production R) :
    0 ≤ G.chartInv γ (G.sizeTiltRows Q x) R p ∧ G.chartInv γ (G.sizeTiltRows Q x) R p ≤ G.n R := by
  obtain ⟨h1, h2, h3⟩ := sizeTiltRows_safe_of_lt_tiltWall hprod hpos hx0 hx hQ
  have hsv := ChargedChartBijection.isShareVector_chartInv hγ h1 h2 h3
  refine ⟨(hsv.1 R p).le, ?_⟩
  have := Finset.single_le_sum (f := fun q => G.chartInv γ (G.sizeTiltRows Q x) R q)
    (fun q _ => (hsv.1 R q).le) (Finset.mem_univ p)
  have h := hsv.2 R
  linarith

/-! ### Existence of the size-tilt limit -/

/-- The positive parameters below the wall. -/
def belowWall (G : Skeleton V) (Q : G.ProdFun) : Set ℝ :=
  {x | 0 < x ∧ ENNReal.ofReal x < G.tiltWall Q}

omit [DecidableEq V] in
/-- **The size transform, read through `toReal`, is continuous at a point `x₀ > 0` below a point
`x₁ > x₀` where it is finite**: a power series with nonnegative coefficients, dominated on `(0, x₁)`
by its value at `x₁`. -/
theorem continuousAt_sizeTransform_toReal (Q : G.ProdFun) (R : V) {x0 x1 : ℝ} (hx0 : 0 < x0)
    (h01 : x0 < x1) (hfin : BranchingGap.sizeTransform G Q x1 R ≠ ⊤) :
    ContinuousAt (fun x => (BranchingGap.sizeTransform G Q x R).toReal) x0 := by
  set a : ℕ → ENNReal := fun n => G.strataSum Q R n 1 with ha
  have hx1 : 0 ≤ x1 := (hx0.trans h01).le
  have hsumE : ∑' n, ENNReal.ofReal x1 ^ n * a n ≠ ⊤ := by
    rw [← BranchingGap.sizeTransform_eq_tsum_strataSum]; exact hfin
  have hsumR : Summable (fun n : ℕ => x1 ^ n * (a n).toReal) := by
    have := ENNReal.summable_toReal hsumE
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx1] using this
  have hcont : ContinuousOn (fun x : ℝ => ∑' n : ℕ, x ^ n * (a n).toReal) (Set.Ioo 0 x1) :=
    continuousOn_tsum (fun n => ((continuous_pow n).mul continuous_const).continuousOn) hsumR
      (fun n x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le n) ENNReal.toReal_nonneg)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le n)
          ENNReal.toReal_nonneg)
  have heq : ∀ x ∈ Set.Ioo 0 x1, (BranchingGap.sizeTransform G Q x R).toReal
      = ∑' n : ℕ, x ^ n * (a n).toReal := by
    intro x hx
    have hfinx : BranchingGap.sizeTransform G Q x R ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (BranchingGap.sizeTransform_mono G Q hx.2.le R)
    have hx' := hfinx
    rw [BranchingGap.sizeTransform_eq_tsum_strataSum] at hx' ⊢
    rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.ne_top_of_tsum_ne_top hx' n)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.1.le]
    rfl
  exact (hcont.continuousAt (Ioo_mem_nhds hx0 h01)).congr
    (Filter.eventually_of_mem (Ioo_mem_nhds hx0 h01) fun x hx => (heq x hx).symm)

/-- **Continuity of the read-off** in the size parameter below the wall, proved from the continuity
of the size transform (a dominated power series) and of the resolvent `(1 - M_x)⁻¹` at the
subcritical tilt. Here `G` is productive, `γ` a positive charge and `Q` proper and strictly
positive. -/
theorem continuousOn_chartInv_sizeTiltRows (hprod : G.Productive)
    {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (R : V) (p : G.Production R) :
    ContinuousOn (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (belowWall G Q) := by
  intro x0 hx0
  obtain ⟨hP0, hPos0, hS0⟩ := sizeTiltRows_safe_of_lt_tiltWall hprod hpos hx0.1 hx0.2 hQ
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx0.2
  have h01 : x0 < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.1.le).1 hr1
  have hZ : ∀ S, ContinuousAt (fun x => (BranchingGap.sizeTransform G Q x S).toReal) x0 :=
    fun S => continuousAt_sizeTransform_toReal Q S hx0.1 h01
      (sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hr2 (iInf_le _ S)))
  have hZne : ∀ S, (BranchingGap.sizeTransform G Q x0 S).toReal ≠ 0 := fun S =>
    (ENNReal.toReal_pos (BranchingGap.sizeTransform_pos hprod hpos hx0.1 S).ne'
      (sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hx0.2 (iInf_le _ S)))).ne'
  have hrow : ∀ S (q : G.Production S), ContinuousAt (fun x => G.sizeTiltRows Q x S q) x0 := by
    intro S q
    simp only [sizeTiltRows_apply]
    refine ContinuousAt.div (ContinuousAt.mul (continuousAt_const.mul continuousAt_id)
      (tendsto_finsetProd _ fun T _ => (hZ T).pow _)) (hZ S) (hZne S)
  have hrowT : ∀ S (q : G.Production S),
      Tendsto (fun x => G.sizeTiltRows Q x S q) (𝓝[belowWall G Q] x0)
        (𝓝 (G.sizeTiltRows Q x0 S q)) := fun S q => (hrow S q).tendsto.mono_left nhdsWithin_le_nhds
  have hMT : Tendsto (fun x => G.meanMatrix (G.sizeTiltRows Q x)) (𝓝[belowWall G Q] x0)
      (𝓝 (G.meanMatrix (G.sizeTiltRows Q x0))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Skeleton.meanMatrix, Matrix.of_apply]
    exact tendsto_finsetSum _ fun q _ => (hrowT i q).mul_const _
  have hdT : Tendsto (fun x => G.chargePerNode γ (G.sizeTiltRows Q x)) (𝓝[belowWall G Q] x0)
      (𝓝 (G.chargePerNode γ (G.sizeTiltRows Q x0))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    simp only [chargePerNode_apply]
    exact tendsto_finsetSum _ fun q _ => (hrowT i q).mul_const _
  have hsum0 := Matrix.summable_pow_apply_of_spectralRadius_lt_one hS0
  have hres := Matrix.tendsto_inv_one_sub (Matrix.isUnit_one_sub_of_summable_pow_entry hsum0) hMT
  have hET : ∀ S, Tendsto (fun x => G.expectedCharge γ (G.sizeTiltRows Q x) S)
      (𝓝[belowWall G Q] x0) (𝓝 (G.expectedCharge γ (G.sizeTiltRows Q x0) S)) := by
    intro S
    have h1 : Tendsto (fun x => ((1 - G.meanMatrix (G.sizeTiltRows Q x))⁻¹ *ᵥ
        G.chargePerNode γ (G.sizeTiltRows Q x)) S) (𝓝[belowWall G Q] x0)
        (𝓝 (((1 - G.meanMatrix (G.sizeTiltRows Q x0))⁻¹ *ᵥ
          G.chargePerNode γ (G.sizeTiltRows Q x0)) S)) := by
      simp only [Matrix.mulVec_apply_eq_sum]
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hres S) j)).mul (tendsto_pi_nhds.1 hdT j)
    rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum0] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨-, -, hSx⟩ := sizeTiltRows_safe_of_lt_tiltWall hprod hpos hx.1 hx.2 hQ
    rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hSx)]
    rfl
  have hEne : G.expectedCharge γ (G.sizeTiltRows Q x0) R ≠ 0 :=
    (ChargedChartBijection.expectedCharge_pos hγ hP0 hS0 R).ne'
  have hnum : Tendsto (fun x => (G.n R : ℝ) * G.sizeTiltRows Q x R p *
      G.prodChargeAtExpected γ (G.sizeTiltRows Q x) R p) (𝓝[belowWall G Q] x0)
      (𝓝 ((G.n R : ℝ) * G.sizeTiltRows Q x0 R p *
        G.prodChargeAtExpected γ (G.sizeTiltRows Q x0) R p)) := by
    refine (tendsto_const_nhds.mul (hrowT R p)).mul ?_
    simp only [prodChargeAtExpected_apply]
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => tendsto_const_nhds.mul (hET S))
  exact hnum.div (hET R) hEne

omit [DecidableEq V] in
/-- **The size transform, read through `toReal`, is analytic at a point `x₀ > 0` below a point
`x₁ > x₀` where it is finite**: a power series with nonnegative coefficients, summable at `x₁`. -/
theorem analyticAt_sizeTransform_toReal (Q : G.ProdFun) (R : V) {x0 x1 : ℝ} (hx0 : 0 < x0)
    (h01 : x0 < x1) (hfin : BranchingGap.sizeTransform G Q x1 R ≠ ⊤) :
    AnalyticAt ℝ (fun x => (BranchingGap.sizeTransform G Q x R).toReal) x0 := by
  set a : ℕ → ENNReal := fun n => G.strataSum Q R n 1 with ha
  have hx1 : 0 ≤ x1 := (hx0.trans h01).le
  have hsumE : ∑' n, ENNReal.ofReal x1 ^ n * a n ≠ ⊤ := by
    rw [← BranchingGap.sizeTransform_eq_tsum_strataSum]; exact hfin
  have hsumR : Summable (fun n : ℕ => x1 ^ n * (a n).toReal) := by
    have := ENNReal.summable_toReal hsumE
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx1] using this
  have heq : ∀ x ∈ Set.Ioo 0 x1, (BranchingGap.sizeTransform G Q x R).toReal
      = ∑' n : ℕ, x ^ n * (a n).toReal := by
    intro x hx
    have hfinx : BranchingGap.sizeTransform G Q x R ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (BranchingGap.sizeTransform_mono G Q hx.2.le R)
    have hx' := hfinx
    rw [BranchingGap.sizeTransform_eq_tsum_strataSum] at hx' ⊢
    rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.ne_top_of_tsum_ne_top hx' n)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.1.le]
    rfl
  refine (RealAlgebraicFunction.analyticAt_tsum_pow_mul (fun n => ENNReal.toReal_nonneg) hsumR
    (by rwa [abs_of_pos hx0])).congr ?_
  exact Filter.eventually_of_mem (Ioo_mem_nhds hx0 h01) fun x hx => (heq x hx).symm

omit [DecidableEq V] in
/-- The parameters strictly below the wall form an interval. -/
theorem isPreconnected_belowWall (Q : G.ProdFun) : IsPreconnected (belowWall G Q) :=
  Set.OrdConnected.isPreconnected ⟨fun _ ha _ hb _ ht =>
    ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hb.2⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- The partial derivative of a monomial, read along a curve. -/
theorem evalAt_pderiv_prod_X_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (z : σ → ℝ → ℝ)
    (x : ℝ) (e : σ → ℕ) (S : σ) :
    RealAlgebraicFunction.evalAt z x
        (MvPolynomial.pderiv S (∏ T, (MvPolynomial.X T : MvPolynomial σ ℝ[X]) ^ e T)) =
      (e S : ℝ) * (z S x ^ (e S - 1) * ∏ T ∈ Finset.univ.erase S, z T x ^ e T) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ S), Derivation.leibniz,
    MvPolynomial.pderiv_prod_X_pow_of_notMem e S _ (Finset.notMem_erase S _),
    Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
  simp [map_prod, RealAlgebraicFunction.evalAt_X]
  ring

open RealAlgebraicFunction in
/-- **A nonzero polynomial relation** `G(x, m_x(p)) = 0` for the read-off shares of the size tilt,
on all of `(0, x*)` (by analyticity below the wall and algebraic dependence). The size transforms
are analytic below the wall and solve the tilt system `Z_R = Σ_p Q(p|R)·x·Π_S Z_S^{c_p(S)}`, whose
Jacobian is one minus the tilt Jacobian, invertible there; the read-off is a rational expression in
`x` and the `Z_S` (through the resolvent `(1 - M_x)⁻¹`), so `exists_rel_of_isRatFn` applies. No
hypothesis on the spectral radius is needed. Here `G` is productive, `γ` a positive charge and `Q`
proper and strictly positive. -/
theorem exists_polynomial_relation_chartInv_sizeTiltRows (hprod : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (R : V) (p : G.Production R) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧
      ∀ x ∈ belowWall G Q, TiltLimit.rel P x (G.chartInv γ (G.sizeTiltRows Q x) R p) = 0 := by
  classical
  set I := belowWall G Q
  set z : V → ℝ → ℝ := fun S x => (BranchingGap.sizeTransform G Q x S).toReal with hzdef
  rcases I.eq_empty_or_nonempty with hI0 | ⟨x₀, hx₀⟩
  · exact ⟨1, one_ne_zero, fun x hx => by rw [hI0] at hx; exact hx.elim⟩
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hpos R p).le
  have hfin : ∀ x ∈ I, ∀ S, BranchingGap.sizeTransform G Q x S ≠ ⊤ := fun x hx S =>
    sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hx.2 (iInf_le _ S))
  have hZpos : ∀ x ∈ I, ∀ S, 0 < z S x := fun x hx S =>
    ENNReal.toReal_pos (BranchingGap.sizeTransform_pos hprod hpos hx.1 S).ne' (hfin x hx S)
  have hz : ∀ S, AnalyticOnNhd ℝ (z S) I := fun S x hx => by
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx.2
    have h01 : x < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1.le).1 hr1
    exact analyticAt_sizeTransform_toReal Q S hx.1 h01
      (sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hr2 (iInf_le _ S)))
  set F : V → MvPolynomial V ℝ[X] := fun R => MvPolynomial.X R - ∑ p : G.Production R,
    MvPolynomial.C (Polynomial.C (Q R p) * Polynomial.X) * ∏ S, MvPolynomial.X S ^ G.mult R p S
  have hF : ∀ R, ∀ x ∈ I, evalAt z x (F R) = 0 := fun R x hx => by
    simp only [F, map_sub, map_sum, map_mul, map_prod, map_pow, evalAt_X, evalAt_C,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [sub_eq_zero]
    exact toReal_sizeTransform_eq_sum hQ0 hx.1.le (hfin x hx R)
  have hJ : ∃ x₀ ∈ I, (Matrix.of fun i j => evalAt z x₀ (MvPolynomial.pderiv j (F i))).det ≠ 0 := by
    refine ⟨x₀, hx₀, ?_⟩
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx₀.2
    have h01 : x₀ < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx₀.1.le).1 hr1
    have hfinr : ∀ S, BranchingGap.sizeTransform G Q r S ≠ ⊤ := fun S =>
      sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hr2 (iInf_le _ S))
    have : Nonempty V := ⟨R⟩
    have hY : G.tiltStar Q x₀ = fun S => z S x₀ := funext fun S =>
      tiltStar_eq_toReal_sizeTransform hQ0 hx₀.1.le (hfin x₀ hx₀) S
    have hrad : (G.tiltJacobian Q x₀ (fun S => z S x₀)).realRadius < 1 := by
      rw [← hY]
      exact (Matrix.realRadius_lt_one_iff _).2
        (spectralRadius_tiltJacobian_tiltStar_lt_one hprod hpos hx₀.1 h01 hfinr)
    have hmat : (Matrix.of fun i j => evalAt z x₀ (MvPolynomial.pderiv j (F i))) =
        1 - G.tiltJacobian Q x₀ (fun S => z S x₀) := by
      ext i j
      simp only [Matrix.of_apply, F, map_sub, MvPolynomial.pderiv_X, map_sum, Matrix.sub_apply,
        Matrix.one_apply, Pi.single_apply]
      congr 1
      · by_cases h : i = j <;> simp [h]
      · simp only [tiltJacobian, Matrix.of_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [MvPolynomial.pderiv_C_mul, map_mul, evalAt_C, evalAt_pderiv_prod_X_pow,
          ← Finset.mul_prod_erase Finset.univ (fun T => z T x₀ ^ G.mult i p T)
          (Finset.mem_univ j)]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rcases Nat.eq_zero_or_pos (G.mult i p j) with h0 | h0
        · simp [h0]
        · rw [eq_div_iff (hZpos x₀ hx₀ j).ne']
          obtain ⟨k, hk⟩ : ∃ k, G.mult i p j = k + 1 := ⟨_, (Nat.sub_add_cancel h0).symm⟩
          rw [hk, Nat.add_sub_cancel]
          push_cast
          ring
    rw [hmat]
    exact (Matrix.isUnit_det_one_sub_of_realRadius_lt_one hrad).ne_zero
  have hsafe := fun x (hx : x ∈ I) => sizeTiltRows_safe_of_lt_tiltWall hprod hpos hx.1 hx.2 hQ
  have hq : ∀ S (q : G.Production S), IsRatFn I z fun x => G.sizeTiltRows Q x S q := fun S q =>
    ((((IsRatFn.const (Q S q)).mul IsRatFn.param).mul (IsRatFn.prod Finset.univ fun T _ =>
      (IsRatFn.coord T).pow (G.mult S q T))).div (IsRatFn.coord S)
      fun x hx => (hZpos x hx S).ne').congr fun _ _ => rfl
  have hA : ∀ i j, IsRatFn I z fun x => (1 - G.meanMatrix (G.sizeTiltRows Q x)) i j :=
    fun i j => ((IsRatFn.const ((1 : Matrix V V ℝ) i j)).sub (IsRatFn.sum Finset.univ
      fun q _ => (hq i q).mul (IsRatFn.const (G.mult i q j : ℝ)))).congr fun _ _ => rfl
  have hdet : ∀ x ∈ I, (1 - G.meanMatrix (G.sizeTiltRows Q x)).det ≠ 0 := fun x hx =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_summable_pow_entry
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one (hsafe x hx).2.2))).ne_zero
  have hd : ∀ S, IsRatFn I z fun x => G.chargePerNode γ (G.sizeTiltRows Q x) S := fun S =>
    (IsRatFn.sum Finset.univ fun q _ => (hq S q).mul (IsRatFn.const (γ S q))).congr
      fun _ _ => rfl
  have hE : ∀ S, IsRatFn I z fun x => G.expectedCharge γ (G.sizeTiltRows Q x) S := fun S =>
    (IsRatFn.sum Finset.univ fun j _ => (IsRatFn.inv_apply hA hdet S j).mul (hd j)).congr
      fun x hx => by
        rw [expectedCharge, ← Matrix.inv_one_sub_mulVec_eq_neumannSolve
          (Matrix.summable_pow_apply_of_spectralRadius_lt_one (hsafe x hx).2.2)]
        rfl
  have hm : IsRatFn I z fun x => G.chartInv γ (G.sizeTiltRows Q x) R p :=
    ((((IsRatFn.const (G.n R : ℝ)).mul (hq R p)).mul ((IsRatFn.const (γ R p)).add
      (IsRatFn.sum Finset.univ fun S _ => (IsRatFn.const (G.mult R p S : ℝ)).mul (hE S)))).div
      (hE R) fun x hx => (ChargedChartBijection.expectedCharge_pos hγ (hsafe x hx).1
        (hsafe x hx).2.2 R).ne').congr fun _ _ => rfl
  obtain ⟨P, hP0, hP⟩ := exists_rel_of_isRatFn (isPreconnected_belowWall Q) hz F hF hJ hm
  exact ⟨P, hP0, fun x hx => by rw [TiltLimit.rel_eq_eval_map]; exact hP x hx⟩

/-- **The wall is at least one at a law of radius at most one**: every rule's size series is then
finite at one, where it is the total mass of the derivations. Here `G` is productive and `Q` proper
and strictly positive. -/
theorem one_le_tiltWall (hprod : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    (1 : ENNReal) ≤ G.tiltWall Q := le_iInf fun T => by
  have h := ofReal_le_sizeWall (Q := Q) (s := T) zero_lt_one
    (by rw [sizeTransform_one_eq_one_of_realRadius_le_one hprod hQ hpos hρ T]
        exact ENNReal.one_ne_top)
  rwa [ENNReal.ofReal_one] at h

/-- **The size-tilt limit: the share vectors of the size tilt converge at the wall.** On a finite
productive skeleton, at proper strictly positive rows `Q` of mean-matrix real radius at most one
(`ρ(M_Q) ≤ 1`), and a positive charge `γ`, the read-off share `chartInv γ (sizeTiltRows Q x) R p`
has a limit as `x` tends to the wall `x* = tiltWall Q` from below, and as `x → ∞` when `x* = ∞`.
No hypothesis on the critical components. -/
theorem exists_tendsto_chartInv_sizeTiltRows (hprod : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  have hcont := continuousOn_chartInv_sizeTiltRows hprod hγ hQ hpos R p
  obtain ⟨P, hP0, hP⟩ := exists_polynomial_relation_chartInv_sizeTiltRows hprod hγ hQ hpos R p
  have hwall1 : (1 : ENNReal) ≤ G.tiltWall Q := one_le_tiltWall hprod hQ hpos hρ
  have hB : ∀ x ∈ belowWall G Q, |G.chartInv γ (G.sizeTiltRows Q x) R p| ≤ G.n R := fun x hx => by
    obtain ⟨h0, h1⟩ := chartInv_sizeTiltRows_bounded hprod hγ hQ hpos hx.1 hx.2 R p
    rw [abs_of_nonneg h0]; exact h1
  refine ⟨fun w hw => ?_, fun hw => ?_⟩
  · have hw1 : 1 ≤ w := by
      have := hw ▸ hwall1
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff'] at this
      rcases this with h | h
      · exact h
      · norm_num at h
    have hset : belowWall G Q = Set.Ioo 0 w := by
      ext x
      simp only [belowWall, hw, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine and_congr_right fun hx0 => ?_
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le]
    rw [hset] at hcont hB hP
    exact TiltLimit.exists_tendsto_nhdsLT_of_polynomial_relation (by linarith) hcont (B := G.n R)
      hB hP0 hP
  · have hset : belowWall G Q = Set.Ioi 0 := by
      ext x
      simp only [belowWall, hw, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact and_iff_left_of_imp fun _ => ENNReal.ofReal_lt_top
    rw [hset] at hcont hB hP
    exact TiltLimit.exists_tendsto_atTop_of_polynomial_relation hcont (B := G.n R) hB hP0 hP

end Skeleton

end PricedGrammars

end
