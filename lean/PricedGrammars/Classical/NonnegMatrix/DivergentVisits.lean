/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.Compactness.CountablyCompact
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Divergent blocks of a renewal system carry criticality

An abstract kernel, over sequences of nonnegative matrices and the nonnegative
vectors they renew, for the following phenomenon.

Let `M_k` be entrywise-nonnegative matrices with a uniform entry bound `c`, and
let `x_k ≥ 0` solve the renewal system

```text
x_k(S) = e_k(S) + Σ_T M_k(T,S)·x_k(T),
```

with `e_k ≥ 0` uniformly bounded. Suppose a nonempty block `J` of indices carries *divergent*
coordinates — `x_k(R) → ∞` for every `R ∈ J` — while the coordinates outside `J`
stay uniformly bounded. Then the `J × J` principal submatrices `N_k := M_k|_J`
have `ρ(N_k) → 1`, provided only that `ρ(N_k) ≤ 1` for every `k`.

The mechanism is a Collatz–Wielandt certificate, not a resolvent estimate.
Splitting the renewal sum at `J` writes, for `R ∈ J`,

```text
x_k(ι R) = b_k(R) + (N_kᵀ · x_k|_J)(R),      ‖b_k‖_∞ ≤ B,
```

with `B` a constant assembled from the three uniform bounds. Since *every*
coordinate of `x_k|_J` diverges, `m_k := min_{R ∈ J} x_k(ι R) → ∞`, and then
`b_k ≤ (B/m_k)·x_k|_J` coordinatewise, so

```text
(1 − B/m_k)·x_k|_J ≤ N_kᵀ · x_k|_J
```

exhibits `x_k|_J` as a strictly positive Collatz–Wielandt witness at level `1 − B/m_k`. That gives
`ρ(N_kᵀ) ≥ 1 − B/m_k` for every `k` with `m_k > 0` — an explicit, non-asymptotic lower bound — and
transpose invariance of the spectrum turns it into `ρ(N_k) ≥ 1 − B/m_k`. Squeezing against
`ρ(N_k) ≤ 1` closes the limit.

## Main definitions

* `offPart`, `offBound` — the off-block remainder of the renewal split and the
  uniform constant bounding it.

## Main results

* `exists_subseq_tendsto_pi` — **simultaneous extraction**: for a finite index
  type, any sequence of `ℝ≥0∞`-valued families has a subsequence along which
  every coordinate converges in `[0, ∞]`, by sequential compactness of a finite product of
  copies of `ℝ≥0∞`.
* `exists_subseq_divergent_block` — its working form over the nonnegative reals: a subsequence, a
  block `J` on which every coordinate tends to `+∞`, and a single constant bounding *all*
  coordinates outside `J` at *all* indices of the subsequence.
* `nonempty_of_sum_tendsto_atTop` — **the nonemptiness step**: if the coordinate
  total diverges while the coordinates outside `J` are uniformly bounded, then
  `J ≠ ∅`.
* `eq_add_mulVec_submatrix_of_renewal` — the split of the renewal system at a block.
* `le_spectralRadius_of_renewal`, `le_spectralRadius_submatrix_of_renewal` —
  **the explicit lower bound** `ρ(N) ≥ 1 − B/m`, stated on the block and on the ambient index
  set, for a single nonnegative matrix and a nonnegative renewal solution whose block
  coordinates are at least `m > 0`; no limit is taken.
* `tendsto_spectralRadius_submatrix` — **the limit**: `ρ(N_k) → 1`, for an injective block
  index over a nonempty type, under the nonnegativity and uniform bounds above, divergence of
  every block coordinate, and `ρ(N_k) ≤ 1` for every `k`.
* `tendsto_spectralRadius_of_submatrix_le` — the ambient squeeze: if in addition
  `ρ(N_k) ≤ ρ(M_k) ≤ 1`, then `ρ(M_k) → 1` too.

## Modeling decisions

* The input is a renewal system over a finite
  index type and three uniform bounds (entries of `M_k` by `c`, entries of `e_k` by `E`,
  off-block coordinates of `x_k` by `C`).
* The renewal system is written with `M_k(T,S)` summed over the *first* index, so the block
  part is the transpose action `N_kᵀ ·ᵥ x_k|_J`; transpose invariance of the spectral radius
  turns the bound on `N_kᵀ` into one on `N_k`.
* The block is an injection `ι : W → V`; "outside the block" means outside `Set.range ι`.
* The uniform constants are hypotheses rather than suprema, so no nonemptiness of the ambient
  index type is needed. `offBound` wraps them in absolute values so the assembled constant is
  nonnegative for every input.
* Spectral radii are those of the complexified real matrices, valued in `ℝ≥0∞`.

## Scope

* The limit statement assumes `ρ(N_k) ≤ 1` for every `k`; this upper bound is a hypothesis, not
  derived here. Without it the file still gives the explicit lower bound `ρ(N_k) ≥ 1 − B/m_k` at
  every `k` where `m_k > 0` (`le_spectralRadius_submatrix_of_renewal`).
* The limit needs *every* block coordinate to diverge (the lower bound uses the block minimum); a
  block with only some divergent coordinates is not covered. The extraction lemmas
  `exists_subseq_divergent_block` and `nonempty_of_sum_tendsto_atTop` produce such a block along a
  subsequence, not along the whole sequence.
* No rate is claimed for the limit beyond the explicit bound `1 − B/m_k`.

## Implementation notes

* The lower bound `le_spectralRadius_submatrix_of_renewal` holds for a single
  matrix with no limit hypothesis at all, and is the quantitative content; the
  sequence statements are assembled from it.

## Tags

renewal system, divergent block, Collatz–Wielandt, spectral radius,
criticality, nonnegative matrix
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Simultaneous subsequence extraction over a finite index -/

omit [Fintype V] [DecidableEq V] in
/-- **Simultaneous extraction.** Over a finite index type, any sequence of
`ℝ≥0∞`-valued families has a subsequence along which every coordinate converges
in `[0, ∞]`. `ℝ≥0∞` is compact and a finite product of compact spaces is
compact, so the sequence has a convergent subsequence in the product; the
product topology is the topology of coordinatewise convergence. -/
theorem exists_subseq_tendsto_pi [Finite V] (u : ℕ → V → ℝ≥0∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : V → ℝ≥0∞,
      ∀ R : V, Tendsto (fun k => u (φ k) R) atTop (𝓝 (ℓ R)) := by
  obtain ⟨ℓ, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq u
  exact ⟨φ, hφ, ℓ, fun R => tendsto_pi_nhds.mp hlim R⟩

/-- A sequence converging to a finite limit in `ℝ≥0∞` has real parts bounded above, at *every* index
(the real part of `∞` being `0`). -/
theorem exists_bound_toReal_of_tendsto {f : ℕ → ℝ≥0∞} {ℓ : ℝ≥0∞} (hℓ : ℓ ≠ ⊤)
    (h : Tendsto f atTop (𝓝 ℓ)) :
    ∃ C : ℝ, ∀ k, (f k).toReal ≤ C := by
  have h' : Tendsto (fun k => (f k).toReal) atTop (𝓝 ℓ.toReal) :=
    (ENNReal.tendsto_toReal hℓ).comp h
  obtain ⟨C, hC⟩ := h'.bddAbove_range
  exact ⟨C, fun k => hC (Set.mem_range_self k)⟩

omit [Fintype V] [DecidableEq V] in
/-- **The working form of the extraction.** Any sequence of nonnegative real
families over a finite index has a subsequence, a block `J` of coordinates that
tend to `+∞`, and a *single* constant bounding every coordinate outside `J` at
every index of the subsequence. -/
theorem exists_subseq_divergent_block [Finite V] (x : ℕ → V → ℝ)
    (hx0 : ∀ k T, 0 ≤ x k T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ J : Finset V,
      (∀ R ∈ J, Tendsto (fun k => x (φ k) R) atTop atTop) ∧
      ∃ C : ℝ, ∀ (k : ℕ) (T : V), T ∉ J → x (φ k) T ≤ C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨φ, hφ, ℓ, hlim⟩ := exists_subseq_tendsto_pi (fun k T => ENNReal.ofReal (x k T))
  refine ⟨φ, hφ, {R : V | ℓ R = ⊤}.toFinset, ?_, ?_⟩
  · intro R hR
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hR
    exact ENNReal.tendsto_ofReal_nhds_top.mp (by rw [← hR]; exact hlim R)
  · have hb : ∀ T : V, ∃ C : ℝ, ℓ T ≠ ⊤ → ∀ k, x (φ k) T ≤ C := by
      intro T
      by_cases hT : ℓ T = ⊤
      · exact ⟨0, fun h => absurd hT h⟩
      · obtain ⟨C, hC⟩ := exists_bound_toReal_of_tendsto hT
          (f := fun k => ENNReal.ofReal (x (φ k) T)) (hlim T)
        exact ⟨C, fun _ k => by
          simpa only [ENNReal.toReal_ofReal (hx0 _ T)] using hC k⟩
    choose Cf hCf using hb
    refine ⟨∑ T : V, |Cf T|, fun k T hT => ?_⟩
    have hTne : ℓ T ≠ ⊤ := by
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hT
      exact hT
    exact le_trans (hCf T hTne k) (le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun T' : V => |Cf T'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ T)))

/-! ### The nonemptiness step -/

omit [DecidableEq V] in
/-- **The divergent block is nonempty.** If the coordinate total diverges while
every coordinate outside `J` obeys a uniform bound, then `J` cannot be empty:
an empty block would bound the total by `|V|·C`. -/
theorem nonempty_of_sum_tendsto_atTop {x : ℕ → V → ℝ} {J : Finset V} {C : ℝ}
    (hC : ∀ (k : ℕ) (T : V), T ∉ J → x k T ≤ C)
    (hsum : Tendsto (fun k => ∑ T : V, x k T) atTop atTop) : J.Nonempty := by
  rcases J.eq_empty_or_nonempty with rfl | h
  · exfalso
    have hb : ∀ k, (∑ T : V, x k T) ≤ (Fintype.card V : ℝ) * C := by
      intro k
      calc ∑ T : V, x k T
          ≤ ∑ _T : V, C := Finset.sum_le_sum fun T _ => hC k T (Finset.notMem_empty T)
        _ = (Fintype.card V : ℝ) * C := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := (hsum.eventually_ge_atTop ((Fintype.card V : ℝ) * C + 1)).exists
    linarith [hb k]
  · exact h

/-! ### The renewal split at a block -/

/-- The off-block contribution of a renewal system at a block index. -/
noncomputable def offPart (M : Matrix V V ℝ) (x e : V → ℝ) {ι : W → V} (R : W) : ℝ :=
  e (ι R) + ∑ T ∈ Finset.univ \ Finset.image ι Finset.univ, M T (ι R) * x T

omit [DecidableEq W] in
/-- **The renewal system, split at a block.** Reindexing the block part of the
sum along the injection exhibits it as the transpose action of the principal
submatrix on the restricted vector. -/
theorem eq_add_mulVec_submatrix_of_renewal {M : Matrix V V ℝ} {x e : V → ℝ} {ι : W → V}
    (hι : Function.Injective ι) (hren : ∀ S, x S = e S + ∑ T, M T S * x T) (R : W) :
    x (ι R) = offPart M x e (ι := ι) R
      + ((M.submatrix ι ι)ᵀ *ᵥ fun R' => x (ι R')) R := by
  classical
  have hsub : Finset.image ι Finset.univ ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  have hsplit : ∑ T : V, M T (ι R) * x T
      = (∑ T ∈ Finset.univ \ Finset.image ι Finset.univ, M T (ι R) * x T)
        + ∑ T ∈ Finset.image ι Finset.univ, M T (ι R) * x T :=
    (Finset.sum_sdiff (f := fun T : V => M T (ι R) * x T) hsub).symm
  have himg : ∑ T ∈ Finset.image ι Finset.univ, M T (ι R) * x T
      = ∑ R' : W, M (ι R') (ι R) * x (ι R') :=
    Finset.sum_image fun a _ b _ hab => hι hab
  have hmv : ((M.submatrix ι ι)ᵀ *ᵥ fun R' => x (ι R')) R
      = ∑ R' : W, M (ι R') (ι R) * x (ι R') := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [offPart, hmv, hren (ι R), hsplit, himg]
  ring

/-- The constant assembled from the three uniform bounds. Absolute values keep
it nonnegative with no hypothesis on the inputs. -/
noncomputable def offBound (n : ℕ) (c C E : ℝ) : ℝ := |E| + (n : ℝ) * (|c| * |C|)

omit [DecidableEq W] in
/-- The off-block contribution is nonnegative. Here `M`, `x` and `e` are nonnegative. -/
theorem offPart_nonneg {M : Matrix V V ℝ} {x e : V → ℝ} {ι : W → V}
    (hM0 : ∀ i j, 0 ≤ M i j) (hx0 : ∀ T, 0 ≤ x T) (he0 : ∀ T, 0 ≤ e T) (R : W) :
    0 ≤ offPart M x e (ι := ι) R :=
  add_nonneg (he0 _) (Finset.sum_nonneg fun T _ => mul_nonneg (hM0 _ _) (hx0 T))

omit [DecidableEq W] in
/-- The off-block contribution obeys the assembled bound. Here the entries of `M` are at most `c`,
`x` is nonnegative and at most `C` off the range of `ι`, and `e` is at most `E`. -/
theorem offPart_le {M : Matrix V V ℝ} {x e : V → ℝ} {ι : W → V} {c C E : ℝ}
    (hMc : ∀ i j, M i j ≤ c) (hx0 : ∀ T, 0 ≤ x T)
    (heE : ∀ T, e T ≤ E) (hoff : ∀ T : V, T ∉ Set.range ι → x T ≤ C) (R : W) :
    offPart M x e (ι := ι) R ≤ offBound (Fintype.card V) c C E := by
  classical
  have hterm : ∀ T ∈ Finset.univ \ Finset.image ι Finset.univ,
      M T (ι R) * x T ≤ |c| * |C| := by
    intro T hT
    rw [Finset.mem_sdiff] at hT
    have hTr : T ∉ Set.range ι := by
      rintro ⟨R', rfl⟩
      exact hT.2 (Finset.mem_image_of_mem ι (Finset.mem_univ R'))
    exact mul_le_mul (le_trans (hMc T (ι R)) (le_abs_self c))
      (le_trans (hoff T hTr) (le_abs_self C)) (hx0 T) (abs_nonneg c)
  calc offPart M x e (ι := ι) R
      ≤ |E| + ∑ T ∈ Finset.univ \ Finset.image ι Finset.univ, |c| * |C| :=
        add_le_add (le_trans (heE (ι R)) (le_abs_self E)) (Finset.sum_le_sum hterm)
    _ ≤ |E| + ∑ _T : V, |c| * |C| := by
        have hmono : ∑ _T ∈ Finset.univ \ Finset.image ι Finset.univ, |c| * |C|
            ≤ ∑ _T : V, |c| * |C| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity
        linarith
    _ = offBound (Fintype.card V) c C E := by
        rw [offBound, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The Collatz–Wielandt lower bound -/

/-- **The lower bound, at the block.** A nonnegative matrix `N` whose transpose renews a vector `v`
bounded below by `m > 0` against a nonnegative residual bounded by `B` has `ρ(N) ≥ 1 − B/m`. The
witness is `v` itself: the residual is at most `(B/m)·v` coordinatewise, so `(1 − B/m)·v ≤ Nᵀ·v`. -/
theorem le_spectralRadius_of_renewal [Nonempty W] {N : Matrix W W ℝ} {v b : W → ℝ}
    {B m : ℝ} (hN0 : ∀ i j, 0 ≤ N i j) (hb0 : ∀ R, 0 ≤ b R) (hbB : ∀ R, b R ≤ B)
    (hm : 0 < m) (hvm : ∀ R, m ≤ v R) (hren : ∀ R, v R = b R + (Nᵀ *ᵥ v) R) :
    ENNReal.ofReal (1 - B / m) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
  by_cases hpos : 0 < 1 - B / m
  swap
  · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hpos)]
    simp
  have hB0 : 0 ≤ B := le_trans (hb0 (Classical.arbitrary W)) (hbB _)
  have hvpos : ∀ R, 0 < v R := fun R => lt_of_lt_of_le hm (hvm R)
  have hkey : ∀ R, (1 - B / m) * v R ≤ (Nᵀ *ᵥ v) R := by
    intro R
    have hmv : (Nᵀ *ᵥ v) R = v R - b R := by rw [hren R]; ring
    have hbv : b R ≤ B / m * v R := by
      have : B / m * m ≤ B / m * v R :=
        mul_le_mul_of_nonneg_left (hvm R) (div_nonneg hB0 hm.le)
      rw [div_mul_cancel₀ _ hm.ne'] at this
      exact le_trans (hbB R) this
    rw [hmv, sub_mul, one_mul]
    linarith
  have hT := Matrix.le_spectralRadius_of_le_mulVec (A := Nᵀ)
    (fun i j => hN0 j i) hvpos hpos.le hkey
  rwa [Matrix.transpose_map (M := N), Matrix.spectralRadius_transpose] at hT

omit [DecidableEq V] in
/-- **The lower bound, on the ambient index set.** The renewal system on the whole index set, with a
uniform entry bound, a uniform start bound and a uniform bound on the coordinates outside the block,
forces `ρ(M|_J) ≥ 1 − B/m` where `B` is the assembled constant and `m` a lower bound on the block's
coordinates. No limit is taken: this holds for a single matrix. Here `J` is the image of an
injective map `ι`, the matrix `M`, the solution `x` and the start `e` are nonnegative, and `m > 0`.
-/
theorem le_spectralRadius_submatrix_of_renewal [Nonempty W] {M : Matrix V V ℝ}
    {x e : V → ℝ} {ι : W → V} (hι : Function.Injective ι) {c C E m : ℝ}
    (hM0 : ∀ i j, 0 ≤ M i j) (hMc : ∀ i j, M i j ≤ c) (hx0 : ∀ T, 0 ≤ x T)
    (he0 : ∀ T, 0 ≤ e T) (heE : ∀ T, e T ≤ E)
    (hoff : ∀ T : V, T ∉ Set.range ι → x T ≤ C)
    (hren : ∀ S, x S = e S + ∑ T, M T S * x T)
    (hm : 0 < m) (hxm : ∀ R : W, m ≤ x (ι R)) :
    ENNReal.ofReal (1 - offBound (Fintype.card V) c C E / m)
      ≤ spectralRadius ℂ ((M.submatrix ι ι).map Complex.ofReal) := by
  classical
  exact le_spectralRadius_of_renewal
    (N := M.submatrix ι ι) (v := fun R => x (ι R)) (b := offPart M x e (ι := ι))
    (fun _ _ => hM0 _ _) (fun R => offPart_nonneg hM0 hx0 he0 R)
    (fun R => offPart_le hMc hx0 heE hoff R) hm hxm
    (fun R => eq_add_mulVec_submatrix_of_renewal hι hren R)

/-! ### The limit -/

omit [DecidableEq W] in
/-- A finite family of sequences all tending to `+∞` has a minimum tending to
`+∞`. -/
theorem tendsto_finsetInf'_atTop [Nonempty W] {g : ℕ → W → ℝ}
    (h : ∀ R : W, Tendsto (fun k => g k R) atTop atTop) :
    Tendsto (fun k => Finset.univ.inf' Finset.univ_nonempty fun R => g k R) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hall : ∀ᶠ k in atTop, ∀ R ∈ (Set.univ : Set W), b ≤ g k R := by
    rw [Set.Finite.eventually_all Set.finite_univ]
    exact fun R _ => (h R).eventually_ge_atTop b
  filter_upwards [hall] with k hk
  exact Finset.le_inf' _ _ fun R _ => hk R (Set.mem_univ R)

omit [DecidableEq V] in
/-- **The core.** With the renewal system uniformly controlled off a block whose every coordinate
diverges, the block's principal submatrices approach spectral radius one, given that it is at most
one at every `k`. Here `ι` is injective, `M_k`, `x_k` and `e_k` are nonnegative, the entries of
`M_k`, those of `e_k` and the coordinates of `x_k` off the block are bounded uniformly in `k`, and
`x_k` solves the renewal system of `M_k` and `e_k`. -/
theorem tendsto_spectralRadius_submatrix [Nonempty W] {M : ℕ → Matrix V V ℝ}
    {x e : ℕ → V → ℝ} {ι : W → V} (hι : Function.Injective ι) {c C E : ℝ}
    (hM0 : ∀ k i j, 0 ≤ M k i j) (hMc : ∀ k i j, M k i j ≤ c)
    (hx0 : ∀ k T, 0 ≤ x k T) (he0 : ∀ k T, 0 ≤ e k T) (heE : ∀ k T, e k T ≤ E)
    (hoff : ∀ (k : ℕ) (T : V), T ∉ Set.range ι → x k T ≤ C)
    (hren : ∀ k S, x k S = e k S + ∑ T, M k T S * x k T)
    (hdiv : ∀ R : W, Tendsto (fun k => x k (ι R)) atTop atTop)
    (hle : ∀ k, spectralRadius ℂ (((M k).submatrix ι ι).map Complex.ofReal) ≤ 1) :
    Tendsto (fun k => spectralRadius ℂ (((M k).submatrix ι ι).map Complex.ofReal))
      atTop (𝓝 1) := by
  classical
  set B : ℝ := offBound (Fintype.card V) c C E with hB
  set m : ℕ → ℝ := fun k => Finset.univ.inf' Finset.univ_nonempty fun R : W => x k (ι R)
    with hm
  have hmdiv : Tendsto m atTop atTop := tendsto_finsetInf'_atTop hdiv
  -- the lower bound, eventually
  have hlow : ∀ᶠ k in atTop, ENNReal.ofReal (1 - B / m k)
      ≤ spectralRadius ℂ (((M k).submatrix ι ι).map Complex.ofReal) := by
    filter_upwards [hmdiv.eventually_gt_atTop 0] with k hk
    exact le_spectralRadius_submatrix_of_renewal hι (fun i j => hM0 k i j)
      (fun i j => hMc k i j) (fun T => hx0 k T) (fun T => he0 k T) (fun T => heE k T)
      (fun T hT => hoff k T hT) (fun S => hren k S) hk
      (fun R => Finset.inf'_le (fun R' : W => x k (ι R')) (Finset.mem_univ R))
  -- the lower bound converges to one
  have hquot : Tendsto (fun k => B / m k) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hmdiv
  have hlim : Tendsto (fun k => ENNReal.ofReal (1 - B / m k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => 1 - B / m k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hquot
    have h2 := ENNReal.tendsto_ofReal h1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow ?_
  exact Filter.Eventually.of_forall hle

/-- **The ambient squeeze.** If the block radii `ρ(N_k)` tend to one and the ambient radii `ρ(A_k)`
are at most one and at least the block's, then `ρ(A_k)` tends to one. -/
theorem tendsto_spectralRadius_of_submatrix_le {A : ℕ → Matrix V V ℝ} {N : ℕ → Matrix W W ℝ}
    (hsub : ∀ k, spectralRadius ℂ ((N k).map Complex.ofReal)
      ≤ spectralRadius ℂ ((A k).map Complex.ofReal))
    (hle : ∀ k, spectralRadius ℂ ((A k).map Complex.ofReal) ≤ 1)
    (hN : Tendsto (fun k => spectralRadius ℂ ((N k).map Complex.ofReal)) atTop (𝓝 1)) :
    Tendsto (fun k => spectralRadius ℂ ((A k).map Complex.ofReal)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hN tendsto_const_nhds hsub hle

end Matrix
