/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegMatrix.CondensationSpectralRadius
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction

/-!
# The spectral radius against a scale: strict test vectors and the discounted potential

For an entrywise nonnegative real matrix `A` on a finite index and a scale `σ > 0`, the spectral
radius is below `σ` exactly when some strictly positive vector is moved by `A` to strictly less
than `σ` times itself (the strict Collatz–Wielandt test at a general scale). Read through a
nonnegative kernel `K` with finite entries on a finite index (`NonnegKernel.toMatrix`), this
gives the discounted potential: for a source `d` finite and positive at every index and
`s ∈ (0, ∞)`, the potential `Σ_n s^{-(n+1)} K^n d` of the scaled kernel is finite at every index
exactly when the spectral radius of `K` is below `s`, and below `s` the only finite function
with `K h = s h` is `0`. Three further facts on a finite index: positive entries of the powers of
`toMatrix K` are chains of nonzero entries of `K`, and when every strongly connected class lies
in a set of a given family, the block of one set of the family carries the whole radius; and a
kernel of radius at least one with a positive subinvariant vector has a finite nonzero left fixed
vector.

## Main results

* `Matrix.realRadius_lt_iff_exists_pos_mulVec_lt` — `A ≥ 0`, `σ > 0`: `ρ(A) < σ` iff some
  `v > 0` has `A v < σ v` at every index.
* `NonnegKernel.potential_inv_smul_ne_top_iff` — finite index, finite entries, `d` finite and
  nonzero at every index, `s ∈ (0, ∞)`: the potential of `s⁻¹ • K` at `s⁻¹ • d` is finite at
  every index iff `ofReal ρ(toMatrix K) < s`.
* `NonnegKernel.eq_zero_of_isScaledHarmonic_of_ofReal_realRadius_lt` — finite index, finite
  entries, `s ≠ ⊤`, `ofReal ρ(toMatrix K) < s`: every finite `h` with `K h = s h` is `0`.
* `NonnegKernel.reflTransGen_of_reachable_toMatrix` — finite index, finite entries: reachability
  in the digraph of `toMatrix K` is a chain of nonzero entries of `K`.
* `Matrix.exists_realRadius_blockOn_eq_of_subset` — `A ≥ 0`, a nonempty finite index, sets
  `T x ⊇` the strongly connected class of `x`: some block `A.blockOn (T x)` has radius `ρ(A)`.
* `NonnegKernel.exists_left_fixed_of_smul_le_of_one_le_realRadius` — a kernel on a finite set
  with `M d ≤ d`, `0 < d < ∞`, and spectral radius at least one has a finite nonzero `u` with
  `u M = u`, and `M d = d` on its support.

## Modeling decisions

* The spectral radius is the finite library's `Matrix.realRadius`; a kernel's is read as
  `Matrix.realRadius (NonnegKernel.toMatrix K)`, faithful where the entries are finite (an
  infinite entry reads as `0`), and every kernel statement here carries that finiteness.
* A scale `s` of a kernel lives in `[0, ∞]` and the statements carry `s ≠ 0` (where used) and
  `s ≠ ⊤`; the comparison with the real radius is `ENNReal.ofReal ρ < s`.
* The discounted potential is `NonnegKernel.potential (s⁻¹ • K) (s⁻¹ • d)`, the least solution
  of `d + K y ≤ s y` in `[0, ∞]` (`NonnegKernel.isLeast_potential_discounted`).

## Scope

* Finite index types only. On an infinite index the relation between the finiteness of the
  discounted potential and a rate of `K` is not stated here.
* The test-vector characterisation is strict on both sides; the non-strict form
  (`ρ(A) ≤ σ` and subinvariant vectors) is not stated here.
* The block that carries the radius is shown to exist; which set of the family it is, and the
  radii of the other blocks, are not described.

## Tags

nonnegative matrix, nonnegative kernel, spectral radius, Collatz–Wielandt, discounted potential,
resolvent, strongly connected class
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The strict test at a scale.** For an entrywise nonnegative matrix and a scale `σ > 0`, the
real spectral radius is below `σ` exactly when some strictly positive vector `v` has
`A v < σ v` at every index. -/
theorem realRadius_lt_iff_exists_pos_mulVec_lt {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {σ : ℝ} (hσ : 0 < σ) :
    A.realRadius < σ ↔ ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i < σ * v i := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [realRadius_eq_zero_of_isEmpty]
    exact ⟨fun _ => ⟨0, isEmptyElim, isEmptyElim⟩, fun _ => hσ⟩
  constructor
  · intro h
    have h1 := realRadius_inv_smul_lt_one hA h
    have hN : ∀ i j, 0 ≤ (σ⁻¹ • A) i j := fun i j =>
      mul_nonneg (inv_nonneg.2 hσ.le) (hA i j)
    rw [realRadius_lt_one_iff, spectralRadius_lt_one_iff_exists_mulVec_lt hN] at h1
    obtain ⟨w, hw, hlt⟩ := h1
    refine ⟨w, hw, fun i => ?_⟩
    have h2 := hlt i
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_lt_iff₀ hσ] at h2
    exact h2
  · rintro ⟨v, hv, hlt⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => (A *ᵥ v) i / v i
    have hc : (A *ᵥ v) i₀ / v i₀ < σ := (div_lt_iff₀ (hv i₀)).2 (hlt i₀)
    have hc0 : 0 ≤ (A *ᵥ v) i₀ / v i₀ :=
      div_nonneg (mulVec_nonneg hA (fun i => (hv i).le) i₀) (hv i₀).le
    refine lt_of_le_of_lt (realRadius_le_of_mulVec_le hA hv hc0 fun i => ?_) hc
    exact (div_le_iff₀ (hv i)).1 (hi₀ i)

/-- **The block of a covering set carries the radius.** For an entrywise nonnegative matrix on a
nonempty finite index and a family of sets `T x` each containing the strongly connected class of
`x`, the block of `A` on some `T x` has the real spectral radius of `A`. -/
theorem exists_realRadius_blockOn_eq_of_subset [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {T : n → Set n} (hT : ∀ x, condensationClass A x ⊆ T x) :
    ∃ x, (A.blockOn (T x)).realRadius = A.realRadius := by
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x =>
    spectralRadius ℂ ((A.blockOn (T x)).map Complex.ofReal)
  have hle : spectralRadius ℂ (A.map Complex.ofReal) ≤
      spectralRadius ℂ ((A.blockOn (T x₀)).map Complex.ofReal) := by
    rw [spectralRadius_eq_iSup_condensationClass hA]
    exact iSup_le fun x => (spectralRadius_blockOn_le_of_subset hA (hT x)).trans (hx₀ x)
  exact ⟨x₀, congrArg ENNReal.toReal (le_antisymm (spectralRadius_blockOn_le hA (T x₀)) hle)⟩

end Matrix

namespace NonnegKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The discounted potential is finite exactly at the scales above the spectral radius.** On a
finite index, for a kernel with finite entries, a source `d` finite and nonzero at every index and a
scale `s ∈ (0, ∞)`, the potential `Σ_n s^{-(n+1)} K^n d` is finite at every index iff `ofReal
ρ(toMatrix K) < s`. -/
theorem potential_inv_smul_ne_top_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {d : ι → ℝ≥0∞} (hd0 : ∀ i, d i ≠ 0) (hd : ∀ i, d i ≠ ⊤) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) :
    (∀ i, potential (s⁻¹ • K) (s⁻¹ • d) i ≠ ⊤) ↔ ENNReal.ofReal (toMatrix K).realRadius < s := by
  have hσ : 0 < s.toReal := ENNReal.toReal_pos hs0 hs
  have hpot : potential (s⁻¹ • K) (s⁻¹ • d) =
      fun i => ∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d) i := potential_smul_smul _ _ _
  rw [ENNReal.ofReal_lt_iff_lt_toReal (Matrix.realRadius_nonneg _) hs,
    Matrix.realRadius_lt_iff_exists_pos_mulVec_lt (toMatrix_nonneg K) hσ]
  constructor
  · intro hfin
    set y := potential (s⁻¹ • K) (s⁻¹ • d) with hy_def
    have hsol : d + K • y = s • y := by
      have h := (isLeast_potential_discounted_of_eq K hs0 hs d).1
      rw [← hpot] at h
      exact h
    have hKy : ∀ i, (K • y) i ≠ ⊤ := fun i => by
      have h := congrFun hsol i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hs (hfin i)) (h ▸ le_add_self)
    have hy0 : ∀ i, y i ≠ 0 := fun i hzero => by
      have h := congrFun hsol i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzero, mul_zero] at h
      exact hd0 i (le_antisymm (h ▸ le_self_add) bot_le)
    have hreal := toReal_smul hK hfin
    refine ⟨fun i => (y i).toReal, fun i => ENNReal.toReal_pos (hy0 i) (hfin i), fun i => ?_⟩
    have h := congrArg ENNReal.toReal (congrFun hsol i)
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_add (hd i) (hKy i),
      ENNReal.toReal_mul] at h
    have h3 := congrFun hreal i
    have hdpos : 0 < (d i).toReal := ENNReal.toReal_pos (hd0 i) (hd i)
    rw [← h3]
    linarith
  · rintro ⟨v, hv, hlt⟩
    set g : ι → ℝ := fun i => s.toReal * v i - (toMatrix K).mulVec v i with hg
    have hgpos : ∀ i, 0 < g i := fun i => sub_pos.2 (hlt i)
    set c : ℝ := ∑ i, (d i).toReal / g i with hc
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ =>
      div_nonneg ENNReal.toReal_nonneg (hgpos i).le
    set y : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (c * v i) with hy
    have hyfin : ∀ i, y i ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    have hyreal : (fun i => (y i).toReal) = c • v := by
      funext i
      exact ENNReal.toReal_ofReal (mul_nonneg hc0 (hv i).le)
    have hle : d + K • y ≤ s • y := by
      intro i
      have hKy : (K • y) i = ENNReal.ofReal (c * (toMatrix K).mulVec v i) := by
        rw [smul_eq_ofReal_mulVec hK hyfin]
        simp only [hyreal, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hMv : 0 ≤ (toMatrix K).mulVec v i :=
        Matrix.mulVec_nonneg (toMatrix_nonneg K) (fun j => (hv j).le) i
      have h1 : (d i).toReal / g i ≤ c :=
        Finset.single_le_sum (f := fun i => (d i).toReal / g i)
          (fun j _ => div_nonneg ENNReal.toReal_nonneg (hgpos j).le) (Finset.mem_univ i)
      have h2 : (d i).toReal ≤ c * g i := (div_le_iff₀ (hgpos i)).1 h1
      simp only [hg] at h2
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hKy, hy]
      calc d i + ENNReal.ofReal (c * (toMatrix K).mulVec v i)
          = ENNReal.ofReal ((d i).toReal + c * (toMatrix K).mulVec v i) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hc0 hMv),
              ENNReal.ofReal_toReal (hd i)]
        _ ≤ ENNReal.ofReal (s.toReal * (c * v i)) := ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = s * ENNReal.ofReal (c * v i) := by
            rw [ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_toReal hs]
    have hmin := (isLeast_potential_discounted K hs0 hs d).2 hle
    rw [← hpot] at hmin
    exact fun i => ne_top_of_le_ne_top (hyfin i) (hmin i)

/-- **Above the spectral radius only `0` is scaled by `s`.** On a finite index, for a kernel with
finite entries and `s ≠ ⊤` with `ofReal ρ(toMatrix K) < s`, a finite function `h` with `K h = s h`
is `0`. -/
theorem eq_zero_of_isScaledHarmonic_of_ofReal_realRadius_lt {K : NonnegKernel ι}
    (hK : ∀ i j, K i j ≠ ⊤) {s : ℝ≥0∞} (hs : s ≠ ⊤)
    (hρ : ENNReal.ofReal (toMatrix K).realRadius < s) {h : ι → ℝ≥0∞}
    (hh : IsScaledHarmonic K s h) (hfin : ∀ i, h i ≠ ⊤) : h = 0 := by
  have hρ' := (ENNReal.ofReal_lt_iff_lt_toReal (Matrix.realRadius_nonneg _) hs).1 hρ
  have hσ : 0 < s.toReal := (Matrix.realRadius_nonneg _).trans_lt hρ'
  obtain ⟨v, hv, hlt⟩ :=
    (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt (toMatrix_nonneg K) hσ).1 hρ'
  set A := toMatrix K with hA
  set hR : ι → ℝ := fun i => (h i).toReal with hhR
  have hR0 : ∀ i, 0 ≤ hR i := fun _ => ENNReal.toReal_nonneg
  have heig : ∀ i, A.mulVec hR i = s.toReal * hR i := fun i => by
    rw [hA, hhR, ← congrFun (toReal_smul hK hfin) i, hh, Pi.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul]
  have hzero : ∀ i, hR i = 0 := by
    by_contra hne
    obtain ⟨i₁, hi₁⟩ := not_forall.1 hne
    have : Nonempty ι := ⟨i₁⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => hR i / v i
    set c := hR i₀ / v i₀ with hc
    have hcpos : 0 < c := lt_of_lt_of_le
      (div_pos (lt_of_le_of_ne (hR0 i₁) (Ne.symm hi₁)) (hv i₁)) (hi₀ i₁)
    have hbound : ∀ j, hR j ≤ c * v j := fun j => (div_le_iff₀ (hv j)).1 (hi₀ j)
    have hAh : A.mulVec hR i₀ ≤ c * A.mulVec v i₀ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        calc A i₀ j * hR j ≤ A i₀ j * (c * v j) :=
              mul_le_mul_of_nonneg_left (hbound j) (toMatrix_nonneg K i₀ j)
          _ = c * (A i₀ j * v j) := by ring
    have hi₀eq : hR i₀ = c * v i₀ := by rw [hc, div_mul_cancel₀ _ (hv i₀).ne']
    have := mul_lt_mul_of_pos_left (hlt i₀) hcpos
    rw [heig i₀, hi₀eq] at hAh
    nlinarith
  funext i
  have h0 := hzero i
  rw [hhR, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (hfin i)

/-- **Reachability in the matrix is a chain of nonzero entries.** On a finite index, for a kernel
with finite entries, if `j` is reachable from `i` in the digraph of `toMatrix K`, then `j` is
reached from `i` along nonzero entries of `K`. -/
theorem reflTransGen_of_reachable_toMatrix {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {i j : ι} (h : Matrix.Reachable (toMatrix K) i j) :
    Relation.ReflTransGen (fun a b => K a b ≠ 0) i j := by
  obtain ⟨k, -, hk⟩ := h
  rw [← toMatrix_pow hK, toMatrix_apply] at hk
  exact (exists_pow_apply_ne_zero_iff K i j).1 ⟨k, fun h0 => by simp [h0] at hk⟩

section LeftFixed

variable {M : NonnegKernel ι}

/-- **A left fixed vector at radius at least one with a subinvariant positive vector**: let a
kernel `M` on a finite set have a vector `0 < d < ∞` with `M d ≤ d` and a matrix of spectral
radius at least one. There is a finite, nonzero `u` with `u M = u` such that `(M d)(i) = d(i)`
wherever `u(i) > 0`. -/
theorem exists_left_fixed_of_smul_le_of_one_le_realRadius {d : ι → ℝ≥0∞} (hd_pos : ∀ i, 0 < d i)
    (hd_top : ∀ i, d i ≠ ⊤) (hMd : ∀ i, (M • d) i ≤ d i) (hρ : 1 ≤ (toMatrix M).realRadius) :
    ∃ u : ι → ℝ≥0∞, (∀ i, u i ≠ ⊤) ∧ (∃ i, 0 < u i) ∧ (∀ j, ∑ i, u i * M i j = u j) ∧
      ∀ i, 0 < u i → (M • d) i = d i := by
  classical
  rcases isEmpty_or_nonempty ι with hV | hV
  · exact absurd hρ (not_le.2 ((Matrix.realRadius_lt_iff_exists_pos_mulVec_lt
      (fun _ _ => ENNReal.toReal_nonneg) zero_lt_one).2
        ⟨0, fun i => isEmptyElim i, fun i => isEmptyElim i⟩))
  obtain ⟨u, hu, heig⟩ := Matrix.exists_mem_stdSimplex_vecMul_eq_realRadius_mul
    (M := NonnegKernel.toMatrix M) fun _ _ => ENNReal.toReal_nonneg
  set ρ := (NonnegKernel.toMatrix M).realRadius with hρdef
  have hMtop : ∀ R S, M R S ≠ ⊤ := fun R S => by
    have h1 : M R S * d S ≤ (M • d) R := by
      rw [NonnegKernel.smul_apply]
      exact ENNReal.le_tsum (f := fun S => M R S * d S) S
    intro hM
    have h2 := ne_top_of_le_ne_top (hd_top R) (h1.trans (hMd R))
    rw [hM, ENNReal.top_mul (hd_pos S).ne'] at h2
    exact h2 rfl
  set ue : ι → ℝ≥0∞ := fun R => ENNReal.ofReal (u R) with huedef
  have hu0 : ∀ R, 0 ≤ u R := hu.1
  have heigE : ∀ S, ∑ R, ue R * M R S = ENNReal.ofReal ρ * ue S := by
    intro S
    have h := congrArg ENNReal.ofReal (heig S)
    simp only [Matrix.vecMul, dotProduct, NonnegKernel.toMatrix_apply] at h
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ => mul_nonneg (hu0 R) ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (zero_le_one.trans hρ)] at h
    simpa only [huedef, ENNReal.ofReal_mul (hu0 _), ENNReal.ofReal_toReal (hMtop _ _)] using h
  have hsum_eq : ∑ R, ue R * (M • d) R = ENNReal.ofReal ρ * ∑ S, ue S * d S := by
    simp only [NonnegKernel.smul_apply, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, ← heigE S, Finset.sum_mul]
    exact Finset.sum_congr rfl fun R _ => by ring
  set X := ∑ S, ue S * d S with hXdef
  have hXtop : X ≠ ⊤ := ENNReal.sum_ne_top.2 fun S _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hd_top S)
  obtain ⟨R₀, hR₀⟩ : ∃ R, 0 < u R := by
    by_contra h
    push Not at h
    have h1 := hu.2
    have : ∑ R, u R = 0 := Finset.sum_eq_zero fun R _ => le_antisymm (h R) (hu0 R)
    linarith
  have hX0 : X ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun S => ue S * d S)
      (fun _ _ => zero_le) (Finset.mem_univ R₀))).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hR₀).ne' (hd_pos R₀).ne'
  have hle_sum : ∑ R, ue R * (M • d) R ≤ X :=
    Finset.sum_le_sum fun R _ => mul_le_mul_right (hMd R) _
  have hge_sum : X ≤ ∑ R, ue R * (M • d) R := by
    rw [hsum_eq]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hρ)
  have hρ1 : ENNReal.ofReal ρ = 1 := by
    have h : ENNReal.ofReal ρ * X = 1 * X := by
      rw [← hsum_eq, one_mul]
      exact le_antisymm hle_sum hge_sum
    exact (ENNReal.mul_left_inj hX0 hXtop).1 h
  -- equality on the support of the Perron vector
  set C : Set ι := {R | 0 < u R} with hCdef
  have hterm : ∀ R ∈ C, (M • d) R = d R := by
    intro R hR
    by_contra hne
    have hlt : ue R * (M • d) R < ue R * d R :=
      (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top).2
        (lt_of_le_of_ne (hMd R) hne)
    have h := ENNReal.tsum_lt_tsum (f := fun R => ue R * (M • d) R)
      (g := fun R => ue R * d R) (by rw [tsum_fintype]; exact ne_top_of_le_ne_top hXtop hle_sum)
      (fun R => mul_le_mul_right (hMd R) _) hlt
    rw [tsum_fintype, tsum_fintype] at h
    exact absurd (le_antisymm hle_sum hge_sum) (ne_of_lt h)
  have hue_pos : ∀ R, 0 < ue R → 0 < u R := fun R h => ENNReal.ofReal_pos.1 h
  refine ⟨ue, fun _ => ENNReal.ofReal_ne_top, ⟨R₀, ENNReal.ofReal_pos.2 hR₀⟩,
    fun S => by rw [heigE S, hρ1, one_mul], fun R hR => hterm R (hue_pos R hR)⟩

end LeftFixed

end NonnegKernel
