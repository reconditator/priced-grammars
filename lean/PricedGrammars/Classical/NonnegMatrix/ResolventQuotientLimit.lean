/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Quotients of resolvent readings at the pole

Let nonnegative matrices `A t` tend to `M`, let scales `σ t` above their radii tend to `r`, and let
the row at `i` of the resolvents `(σ t − A t)⁻¹` have a total that tends to infinity. The row
divided by its total then has limit points, and each is a nonnegative left eigenvector of `M` at
`r`. Where these are the multiples of one vector `u`, the quotient of the values at `i` of two
vectors `(σ t − A t)⁻¹ b t` and `(σ t − A t)⁻¹ a t` has a limit that is read off `u`. Without
uniqueness the sign is still decided: the value of `(σ t − A t)⁻¹ c t` at `i` is in the end positive
when `c t` has a limit with a positive sum over every such eigenvector.

## Main results

* `Matrix.inv_smul_one_sub_vecMul`, `Matrix.inv_smul_one_sub_apply_eq_zero` — above the radius the
  row of the resolvent at `i` solves `σ y − y M = e_i`, and vanishes off every forward closed set
  that holds `i`.
* `Matrix.tendsto_inv_smul_one_sub_mulVec_div` — the quotient of `(σ t − A t)⁻¹ b t` by
  `(σ t − A t)⁻¹ a t` at `i` tends to `(u ⬝ b)/(u ⬝ a)`, for `a t → a` with `u ⬝ a ≠ 0` and
  `b t → b`, where the nonzero nonnegative `u` spans the nonnegative left eigenvectors of `M` at `r`
  that vanish off a forward closed set of the `A t` that holds `i`.
* `Matrix.eventually_inv_smul_one_sub_mulVec_pos` — `(σ t − A t)⁻¹ c t` is in the end positive at
  `i`, for `c t → c` with a positive sum over every nonzero nonnegative left eigenvector of `M` at
  `r` that vanishes off such a set.

## Modeling decisions

* The limits are along any filter. That the total of the row tends to infinity is a hypothesis.
* The resolvent at `σ` is `(σ • 1 − A)⁻¹`, read above the radius of `A`, where it exists and is
  nonnegative.

## Scope

* No rate is given, and nothing is proved when the total of the row of the resolvents does not tend
  to infinity.

## Tags

nonnegative matrix, resolvent, left eigenvector, limit of quotients, pole
-/

@[expose] public section

open Filter
open scoped Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Above the radius of a nonnegative `M`, the row `y` at `i` of the resolvent `(σ − M)⁻¹` solves
`σ y − y M = e_i`. -/
theorem inv_smul_one_sub_vecMul {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {σ : ℝ}
    (hσ : M.realRadius < σ) (i : n) :
    σ • (σ • (1 : Matrix n n ℝ) - M)⁻¹ i - (σ • (1 : Matrix n n ℝ) - M)⁻¹ i ᵥ* M =
      Pi.single i 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_smul_one_sub_of_realRadius_lt hM hσ)
  have h := congrFun (Matrix.nonsing_inv_mul _ hu) i
  rw [Matrix.mul_apply_eq_vecMul, vecMul_sub, vecMul_smul, vecMul_one] at h
  rw [h]
  funext j
  rw [Matrix.one_apply, Pi.single_apply]
  simp only [eq_comm]

/-- **The row of the resolvent stays in a forward closed set**: for a nonnegative `M` and `σ` above
its radius, the row of `(σ − M)⁻¹` at an index of such a set vanishes off the set. -/
theorem inv_smul_one_sub_apply_eq_zero {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {σ : ℝ}
    (hσ : M.realRadius < σ) {S : Set n} (hS : M.ForwardClosed S) {i j : n} (hi : i ∈ S)
    (hj : j ∉ S) : (σ • (1 : Matrix n n ℝ) - M)⁻¹ i j = 0 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : n → ℝ, y = (σ • (1 : Matrix n n ℝ) - M)⁻¹ i := ⟨_, rfl⟩
  have hy0 : ∀ k, 0 ≤ y k := fun k => by rw [hy]; exact inv_smul_one_sub_nonneg hM hσ i k
  have heq : σ • y - y ᵥ* M = Pi.single i 1 := by rw [hy]; exact inv_smul_one_sub_vecMul hM hσ i
  rw [show (σ • (1 : Matrix n n ℝ) - M)⁻¹ i j = y j by rw [hy]]
  have hcol : ∀ k ∈ S, ∀ m ∉ S, M k m = 0 := fun k hk m hm =>
    le_antisymm (not_lt.1 fun h => hm (hS k hk m h)) (hM k m)
  set z : n → ℝ := fun k => if k ∈ S then 0 else y k with hz
  have hz0 : ∀ k, 0 ≤ z k := fun k => by simp only [hz]; split_ifs; exacts [le_rfl, hy0 k]
  by_contra hne
  have hzne : z ≠ 0 := fun h => hne (by simpa [hz, hj] using congrFun h j)
  have hsub : ∀ k, σ * z k ≤ (Mᵀ *ᵥ z) k := fun k => by
    rw [mulVec_transpose]
    by_cases hk : k ∈ S
    · simp only [hz, hk, if_true, mul_zero]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (hz0 m) (hM m k)
    · have h1 := congrFun heq k
      have hik : k ≠ i := fun h => hk (h ▸ hi)
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hik, sub_eq_zero] at h1
      have h2 : z k = y k := by simp only [hz, hk, if_false]
      rw [h2, h1]
      refine (Finset.sum_congr rfl fun m _ => ?_).le
      by_cases hm : m ∈ S
      · change y m * M m k = z m * M m k
        rw [hcol m hm k hk, mul_zero, mul_zero]
      · simp only [hz, hm, if_false]
  have h3 := le_realRadius_of_smul_le_mulVec_of_nonneg (M := Mᵀ) (fun a b => hM b a) hz0 hzne
    ((realRadius_nonneg M).trans hσ.le) hsub
  rw [realRadius, transpose_map, spectralRadius_transpose] at h3
  exact absurd hσ (not_lt.2 h3)

variable {ι : Type*} {l : Filter ι}

/-- **Quotients of resolvent readings at the pole.** Let nonnegative `A t` tend to `M` and `σ t`
above their radii tend to `r`, let `S` be a set holding `i` that no `A t` leaves, let `u` be a
nonzero nonnegative vector of which every nonnegative left eigenvector of `M` at `r` vanishing off
`S` is a multiple, and let the total of the row of the resolvents at `i` tend to infinity. For
vectors `a t → a` and `b t → b` with `u ⬝ a ≠ 0`, the quotient of `(σ t − A t)⁻¹ b t` by
`(σ t − A t)⁻¹ a t` at `i` tends to `(u ⬝ b)/(u ⬝ a)`. -/
theorem tendsto_inv_smul_one_sub_mulVec_div {M : Matrix n n ℝ} {r : ℝ} {u : n → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hune : u ≠ 0) {S : Set n}
    (huniq : ∀ w : n → ℝ, (∀ i, 0 ≤ w i) → (∀ i ∉ S, w i = 0) →
      (∀ j, (w ᵥ* M) j = r * w j) → ∃ c : ℝ, ∀ i, w i = c * u i)
    {A : ι → Matrix n n ℝ} {σ : ι → ℝ} (hA0 : ∀ᶠ t in l, ∀ i j, 0 ≤ A t i j)
    (hσ : ∀ᶠ t in l, (A t).realRadius < σ t) (hA : Tendsto A l (𝓝 M)) (hσr : Tendsto σ l (𝓝 r))
    (hS : ∀ᶠ t in l, (A t).ForwardClosed S) {i : n} (hi : i ∈ S)
    (hdiv : Tendsto (fun t => ∑ j, (σ t • (1 : Matrix n n ℝ) - A t)⁻¹ i j) l atTop)
    {a b : ι → n → ℝ} {a' b' : n → ℝ} (ha : Tendsto a l (𝓝 a')) (hb : Tendsto b l (𝓝 b'))
    (hne : u ⬝ᵥ a' ≠ 0) :
    Tendsto (fun t => ((σ t • (1 : Matrix n n ℝ) - A t)⁻¹ *ᵥ b t) i /
      ((σ t • (1 : Matrix n n ℝ) - A t)⁻¹ *ᵥ a t) i) l (𝓝 (u ⬝ᵥ b' / u ⬝ᵥ a')) := by
  obtain ⟨y, hy⟩ : ∃ y : ι → n → ℝ, y = fun t => (σ t • (1 : Matrix n n ℝ) - A t)⁻¹ i := ⟨_, rfl⟩
  have hread : ∀ t (c : n → ℝ), ((σ t • (1 : Matrix n n ℝ) - A t)⁻¹ *ᵥ c) i = y t ⬝ᵥ c :=
    fun t c => by rw [hy, mulVec]
  have hyd : Tendsto (fun t => ∑ j, y t j) l atTop := by rw [hy]; exact hdiv
  have hdir : Tendsto (fun t => (∑ j, y t j)⁻¹ • y t) l (𝓝 ((∑ j, u j)⁻¹ • u)) := by
    have hy0 : ∀ᶠ t in l, ∀ j, 0 ≤ y t j := by
      filter_upwards [hA0, hσ] with t h1 h2 j
      rw [hy]
      exact inv_smul_one_sub_nonneg h1 h2 i j
    have hyS : ∀ᶠ t in l, ∀ j ∉ S, ((∑ j, y t j)⁻¹ • y t) j = 0 := by
      filter_upwards [hA0, hσ, hS] with t h1 h2 h3 j hj
      rw [Pi.smul_apply, show y t j = (σ t • (1 : Matrix n n ℝ) - A t)⁻¹ i j by rw [hy],
        inv_smul_one_sub_apply_eq_zero h1 h2 h3 hi hj, smul_zero]
    have hyne : ∀ᶠ t in l, y t ≠ 0 := by
      filter_upwards [hyd.eventually_gt_atTop 0] with t ht h0
      have h1 : ∑ j, y t j = 0 := by rw [h0]; simp
      exact ht.ne' h1
    refine tendsto_inv_sum_smul_of_mapClusterPt hy0 hyne fun a ha hcl => ?_
    have hres : Tendsto (fun t => σ t • ((∑ j, y t j)⁻¹ • y t) -
        (A t)ᵀ *ᵥ ((∑ j, y t j)⁻¹ • y t)) l (𝓝 0) := by
      have h1 : Tendsto (fun t => (∑ j, y t j)⁻¹ • (Pi.single i 1 : n → ℝ)) l (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hyd).smul_const (Pi.single i 1 : n → ℝ)
      refine h1.congr' ?_
      filter_upwards [hA0, hσ] with t h1 h2
      rw [mulVec_smul, smul_comm, ← smul_sub, mulVec_transpose, hy, inv_smul_one_sub_vecMul h1 h2]
    have heig := mulVec_eq_mul_of_mapClusterPt (M := Mᵀ)
      (((continuous_id.matrix_transpose).tendsto M).comp hA) hσr hres hcl
    have haS : ∀ j ∉ S, a j = 0 := fun j hj => by
      obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hcl
      exact tendsto_nhds_unique (tendsto_pi_nhds.1 hU j)
        (tendsto_const_nhds.congr' ((hyS.filter_mono hUl).mono fun t ht => (ht j hj).symm))
    obtain ⟨c, hc⟩ := huniq a ha.1 haS fun j => by rw [← mulVec_transpose]; exact heig j
    exact eq_inv_sum_smul_of_mem_stdSimplex ha hc
  have hpair : ∀ {c : ι → n → ℝ} {c' : n → ℝ}, Tendsto c l (𝓝 c') →
      Tendsto (fun t => ((∑ j, y t j)⁻¹ • y t) ⬝ᵥ c t) l (𝓝 (((∑ j, u j)⁻¹ • u) ⬝ᵥ c')) := fun hc =>
    tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 hdir j).mul (tendsto_pi_nhds.1 hc j)
  have hsu : (∑ j, u j)⁻¹ ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hune
    exact inv_ne_zero (Finset.sum_pos' (fun j _ => hu0 j)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hu0 j) (Ne.symm hj)⟩).ne'
  have hlim := (hpair hb).div (hpair ha)
    (by rw [smul_dotProduct, smul_eq_mul]; exact mul_ne_zero hsu hne)
  rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsu] at hlim
  refine hlim.congr' ?_
  filter_upwards [hyd.eventually_gt_atTop 0] with t ht
  rw [hread, hread, Pi.div_apply, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero ht.ne')]

/-- **Readings of the resolvent near the pole are positive where the limit points are.** Let
nonnegative `A t` tend to `M` and `σ t` above their radii tend to `r`, let `S` be a set holding `i`
that no `A t` leaves, and let the total of the row of the resolvents at `i` tend to infinity. If
`c t → c'` and `Σ_j w(j)·c'(j) > 0` for every nonzero nonnegative left eigenvector `w` of `M` at `r`
that vanishes off `S`, then `(σ t − A t)⁻¹ c t` is in the end positive at `i`. -/
theorem eventually_inv_smul_one_sub_mulVec_pos {M : Matrix n n ℝ} {r : ℝ} {S : Set n}
    {A : ι → Matrix n n ℝ} {σ : ι → ℝ} (hA0 : ∀ᶠ t in l, ∀ i j, 0 ≤ A t i j)
    (hσ : ∀ᶠ t in l, (A t).realRadius < σ t) (hA : Tendsto A l (𝓝 M)) (hσr : Tendsto σ l (𝓝 r))
    (hS : ∀ᶠ t in l, (A t).ForwardClosed S) {i : n} (hi : i ∈ S)
    (hdiv : Tendsto (fun t => ∑ j, (σ t • (1 : Matrix n n ℝ) - A t)⁻¹ i j) l atTop)
    {c : ι → n → ℝ} {c' : n → ℝ} (hc : Tendsto c l (𝓝 c'))
    (hpos : ∀ w : n → ℝ, (∀ j, 0 ≤ w j) → w ≠ 0 → (∀ j ∉ S, w j = 0) →
      (∀ j, (w ᵥ* M) j = r * w j) → 0 < ∑ j, w j * c' j) :
    ∀ᶠ t in l, 0 < ((σ t • (1 : Matrix n n ℝ) - A t)⁻¹ *ᵥ c t) i := by
  by_contra hcon
  obtain ⟨y, hy⟩ : ∃ y : ι → n → ℝ, ∀ t, y t = (σ t • (1 : Matrix n n ℝ) - A t)⁻¹ i :=
    ⟨_, fun _ => rfl⟩
  have hread : ∀ t, ((σ t • (1 : Matrix n n ℝ) - A t)⁻¹ *ᵥ c t) i = ∑ j, y t j * c t j :=
    fun t => by rw [hy]; rfl
  have hyd : Tendsto (fun t => ∑ j, y t j) l atTop := by simpa only [hy] using hdiv
  have hfreq : ∃ᶠ t in l, ∑ j, y t j * c t j ≤ 0 := by
    simpa only [Filter.not_eventually, not_lt, hread] using hcon
  -- an ultrafilter on which the reading is not positive
  have : (l ⊓ 𝓟 {t | ∑ j, y t j * c t j ≤ 0}).NeBot := frequently_mem_iff_neBot.1 hfreq
  set U := Ultrafilter.of (l ⊓ 𝓟 {t | ∑ j, y t j * c t j ≤ 0}) with hU
  have hUl : (U : Filter ι) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hUn : ∀ᶠ t in (U : Filter ι), ∑ j, y t j * c t j ≤ 0 :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  have hy0 : ∀ᶠ t in l, ∀ j, 0 ≤ y t j := by
    filter_upwards [hA0, hσ] with t h1 h2 j
    rw [hy]
    exact inv_smul_one_sub_nonneg h1 h2 i j
  have hts : ∀ᶠ t in l, 0 < ∑ j, y t j := hyd.eventually_gt_atTop 0
  have hsimp : ∀ᶠ t in (U : Filter ι), (∑ j, y t j)⁻¹ • y t ∈ stdSimplex ℝ n := by
    filter_upwards [hUl hy0, hUl hts] with t h1 h2
    refine ⟨fun j => mul_nonneg (inv_nonneg.2 h2.le) (h1 j), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_cancel₀ h2.ne']
  obtain ⟨w, hw, hUw⟩ := (isCompact_stdSimplex ℝ n).ultrafilter_le_nhds
    (U.map fun t => (∑ j, y t j)⁻¹ • y t) (le_principal_iff.2 hsimp)
  have hlim : Tendsto (fun t => (∑ j, y t j)⁻¹ • y t) (U : Filter ι) (𝓝 w) := hUw
  have hwne : w ≠ 0 := fun h0 => by
    have h1 := hw.2
    simp [h0] at h1
  have hwS : ∀ j ∉ S, w j = 0 := fun j hj => by
    refine tendsto_nhds_unique (tendsto_pi_nhds.1 hlim j) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hUl hA0, hUl hσ, hUl hS] with t h1 h2 h3
    rw [Pi.smul_apply, hy, inv_smul_one_sub_apply_eq_zero h1 h2 h3 hi hj, smul_zero]
  have hwr : ∀ j, (w ᵥ* M) j = r * w j := by
    have hres : Tendsto (fun t => σ t • ((∑ j, y t j)⁻¹ • y t) -
        ((∑ j, y t j)⁻¹ • y t) ᵥ* A t) (U : Filter ι) (𝓝 0) := by
      have h1 : Tendsto (fun t => (∑ j, y t j)⁻¹ • (Pi.single i 1 : n → ℝ)) (U : Filter ι)
          (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp hyd).mono_left hUl).smul_const
          (Pi.single i 1 : n → ℝ)
      refine h1.congr' ?_
      filter_upwards [hUl hA0, hUl hσ] with t h1 h2
      rw [smul_vecMul, smul_comm, ← smul_sub, hy, inv_smul_one_sub_vecMul h1 h2]
    have h2 : Tendsto (fun t => σ t • ((∑ j, y t j)⁻¹ • y t) -
        ((∑ j, y t j)⁻¹ • y t) ᵥ* A t) (U : Filter ι) (𝓝 (r • w - w ᵥ* M)) :=
      ((hσr.mono_left hUl).smul hlim).sub
        ((continuous_fst.matrix_vecMul continuous_snd).continuousAt.tendsto.comp
          (hlim.prodMk_nhds (hA.mono_left hUl)))
    intro j
    have h3 := congrFun (tendsto_nhds_unique h2 hres) j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    linarith
  refine absurd (hpos w hw.1 hwne hwS hwr) (not_lt.2 (le_of_tendsto (f := fun t =>
    ∑ j, ((∑ j, y t j)⁻¹ • y t) j * c t j) (tendsto_finsetSum _ fun j _ =>
      (tendsto_pi_nhds.1 hlim j).mul ((tendsto_pi_nhds.1 hc j).mono_left hUl)) ?_))
  filter_upwards [hUn, hUl hts] with t h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h2.le) h1

end Matrix
