/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.NonnegMatrix.PerronDirection

/-!
# Convergence norms of a kernel on a finite index, without irreducibility

For a nonnegative kernel `K` on a finite index, with finite entries, the largest convergence norm
over the states is the spectral radius `ENNReal.ofReal (toMatrix K).realRadius`, and on a nonempty
index some state attains it; no irreducibility is assumed. With infinite entries allowed, all
convergence norms are at most one exactly when no infinite entry lies on a cycle and the real
matrix of the finite entries (any positive number in place of an infinite entry) has spectral
radius at most one.

## Main results

* `NonnegKernel.convergenceNorm_le_ofReal_realRadius` — every convergence norm is at most the
  spectral radius (finite index, finite entries).
* `NonnegKernel.exists_convergenceNorm_eq_ofReal_realRadius`,
  `NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius` — some state attains it (nonempty index),
  and the supremum over the states is the spectral radius (finite index, finite entries).
* `NonnegKernel.exists_le_convergenceNorm_of_le_smul` — on a finite index, `r • v ≤ K • v` for a
  finite `v ≥ 0`, `v ≠ 0`, gives a state with `r ≤ convergenceNorm K i`, with no irreducibility
  (`NonnegKernel.frequently_mul_pow_le_trans` composes the large entries along a cycle).
* `NonnegKernel.le_convergenceNorm_of_frequently` — `c * r ^ n ≤ (K ^ n) o o` for infinitely many
  `n`, with `c` positive and finite, gives `r ≤ convergenceNorm K o`; for any kernel.
* `NonnegKernel.pow_apply_le_of_not_reachTop` — if no infinite entry `K a b` has `b` reaching
  `a`, then `(K ^ n) i j ≤ (L ^ n) i j` whenever `j` reaches `i`, for any `L` dominating the finite
  entries of `K`; for any kernel.
* `NonnegKernel.forall_convergenceNorm_le_one_iff` — finite index; `M` real nonnegative with
  `K a b = ofReal (M a b)` where `K a b` is finite and `M a b > 0` where `K a b = ∞`:
  `(∀ i, convergenceNorm K i ≤ 1) ↔ (∀ a b, K a b = ∞ → ∀ k, (M ^ k) b a = 0) ∧
  M.realRadius ≤ 1`.

## Modeling decisions

* "No infinite entry lies on a cycle" is stated as in the finite-type extinction criterion:
  `K a b = ∞ → ∀ k, (M ^ k) b a = 0`, i.e. `b` does not reach `a`.
* The attaining state is found from a nonnegative Perron vector of the (possibly reducible)
  matrix: following, from a state where the vector is positive, a state reached by entries of size
  at least `c * rⁿ` infinitely often, a cycle closes; no class decomposition is used.

## Scope

* The identification of the convergence norm at a given state with the spectral radius of its class
  is not stated here (it is `NonnegKernel.convergenceNorm_eq_ofReal_realRadius_restrict`); only the
  maximum over the states is treated. The irreducible case is
  `NonnegKernel.IsIrreducible.convergenceNorm_eq_realRadius`.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 1, §6.1.

## Tags

nonnegative kernel, convergence norm, spectral radius, reducible matrix, Perron vector

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-- Infinitely many large return masses bound the convergence norm from below: if
`c * r ^ n ≤ (K ^ n) o o` for infinitely many `n`, with `c` positive and finite, then
`r ≤ convergenceNorm K o`. -/
theorem le_convergenceNorm_of_frequently {K : NonnegKernel ι} {o : ι} {r c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) (h : ∃ᶠ n in atTop, c * r ^ n ≤ (K ^ n) o o) :
    r ≤ convergenceNorm K o := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hev := (ENNReal.tendsto_mul_pow_rpow_one_div hc0 hc r).eventually (lt_mem_nhds hb)
  refine le_limsup_of_frequently_le ((h.and_eventually (hev.and (eventually_ge_atTop 1))).mono
    fun n ⟨hn, hbn, _⟩ => hbn.le.trans (ENNReal.rpow_le_rpow hn (by positivity)))
    (by isBoundedDefault)

/-- Infinitely many large entries compose along a path. -/
theorem frequently_mul_pow_le_trans {K : NonnegKernel ι} {r c d : ℝ≥0∞} {a b e : ι}
    (h1 : ∃ᶠ n in atTop, c * r ^ n ≤ (K ^ n) a b) (h2 : ∃ᶠ n in atTop, d * r ^ n ≤ (K ^ n) b e) :
    ∃ᶠ n in atTop, c * d * r ^ n ≤ (K ^ n) a e := by
  rw [frequently_atTop] at h1 h2 ⊢
  intro N
  obtain ⟨n, hnN, hn⟩ := h1 N
  obtain ⟨m, -, hm⟩ := h2 0
  refine ⟨n + m, by omega, ?_⟩
  calc c * d * r ^ (n + m) = (c * r ^ n) * (d * r ^ m) := by rw [pow_add]; ring
    _ ≤ (K ^ n) a b * (K ^ m) b e := mul_le_mul' hn hm
    _ ≤ (K ^ (n + m)) a e := by
        rw [pow_add, mul_apply]
        exact ENNReal.le_tsum (f := fun l => (K ^ n) a l * (K ^ m) l e) b

/-- **A state attaining the eigenvalue of a nonnegative eigenvector.** On a finite index, if
`r • v ≤ K • v` for a finite `v ≥ 0` that is not `0`, then some state has `r ≤ convergenceNorm K i`;
no irreducibility is assumed. -/
theorem exists_le_convergenceNorm_of_le_smul [Finite ι] {K : NonnegKernel ι} {v : ι → ℝ≥0∞}
    {r : ℝ≥0∞} (hv : ∀ i, v i ≠ ⊤) (hv0 : ∃ i, v i ≠ 0) (h : r • v ≤ K • v) :
    ∃ i, r ≤ convergenceNorm K i := by
  have := Fintype.ofFinite ι
  rcases eq_or_ne r 0 with hr | hr
  · obtain ⟨i, -⟩ := hv0
    exact ⟨i, hr ▸ zero_le⟩
  have : Nonempty ι := let ⟨i, _⟩ := hv0; ⟨i⟩
  set S := {a // v a ≠ 0}
  have hS : Nonempty S := let ⟨i, hi⟩ := hv0; ⟨⟨i, hi⟩⟩
  obtain ⟨kmax, hkmax⟩ := Finite.exists_max v
  obtain ⟨⟨smin, hsmin⟩, hmin⟩ := Finite.exists_min fun a : S => v a.1
  set N : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  have hN0 : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  set c := v smin / (N * v kmax)
  have hvk0 : v kmax ≠ 0 := fun h0 => hsmin (le_antisymm (h0 ▸ hkmax smin) zero_le)
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.2 ⟨hsmin, ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) (hv kmax)⟩
  have hc : c ≠ ⊤ := ENNReal.div_ne_top (hv smin) (mul_ne_zero hN0 hvk0)
  -- every state of the support reaches the support by large entries infinitely often
  have hsucc : ∀ a : S, ∃ b : S, ∃ᶠ n in atTop, c * r ^ n ≤ (K ^ n) a.1 b.1 := by
    intro a
    have hn : ∀ n, ∃ b : S, c * r ^ n ≤ (K ^ n) a.1 b.1 := by
      intro n
      have h1 : r ^ n * v a.1 ≤ ∑ b, (K ^ n) a.1 b * v b := by
        have := pow_smul_le_pow_smul_of_le_smul h n a.1
        rwa [Pi.smul_apply, smul_eq_mul, smul_apply, tsum_fintype] at this
      obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => (K ^ n) a.1 b * v b)
        Finset.univ_nonempty
      have h2 : r ^ n * v a.1 ≤ N * ((K ^ n) a.1 b * v b) := by
        calc r ^ n * v a.1 ≤ ∑ b, (K ^ n) a.1 b * v b := h1
          _ ≤ ∑ _b' : ι, (K ^ n) a.1 b * v b := Finset.sum_le_sum fun b' _ =>
              hb b' (Finset.mem_univ b')
          _ = N * ((K ^ n) a.1 b * v b) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hvb : v b ≠ 0 := by
        intro h0
        rw [h0, mul_zero, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · exact pow_ne_zero n hr h2
        · exact a.2 h2
      refine ⟨⟨b, hvb⟩, ?_⟩
      have hNM0 : N * v kmax ≠ 0 := mul_ne_zero hN0 hvk0
      have hNMtop : N * v kmax ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hv kmax)
      calc c * r ^ n = r ^ n * v smin * (N * v kmax)⁻¹ := by
            rw [show c = v smin / (N * v kmax) from rfl, ENNReal.div_eq_inv_mul]; ring
        _ ≤ N * ((K ^ n) a.1 b * v b) * (N * v kmax)⁻¹ :=
            mul_le_mul_left ((mul_le_mul' le_rfl (hmin a)).trans h2) _
        _ ≤ N * ((K ^ n) a.1 b * v kmax) * (N * v kmax)⁻¹ := by gcongr; exact hkmax b
        _ = (K ^ n) a.1 b := by
            rw [show N * ((K ^ n) a.1 b * v kmax) = (K ^ n) a.1 b * (N * v kmax) by ring,
              mul_assoc, ENNReal.mul_inv_cancel hNM0 hNMtop, mul_one]
    by_contra hall
    push Not at hall
    have hev : ∀ᶠ n in atTop, ∀ b : S, (K ^ n) a.1 b.1 < c * r ^ n :=
      eventually_all.2 fun b => hall b
    obtain ⟨n, hn'⟩ := hev.exists
    obtain ⟨b, hb⟩ := hn n
    exact absurd hb (not_le.2 (hn' b))
  choose succ hsucc using hsucc
  -- a cycle closes
  obtain ⟨p, q, hpq, hfpq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k : ℕ => succ^[k] ⟨smin, hsmin⟩
  have hchain : ∀ p k, ∃ᶠ n in atTop, c ^ (k + 1) * r ^ n ≤
      (K ^ n) (succ^[p] ⟨smin, hsmin⟩).1 (succ^[p + k + 1] ⟨smin, hsmin⟩).1 := by
    intro p k
    induction k with
    | zero =>
      simp only [zero_add, pow_one, Function.iterate_succ_apply']
      exact hsucc _
    | succ k ih =>
      have := frequently_mul_pow_le_trans ih (hsucc (succ^[p + k + 1] ⟨smin, hsmin⟩))
      rw [← Function.iterate_succ_apply' succ (p + k + 1)] at this
      rw [pow_succ]
      exact this
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · obtain ⟨k, rfl⟩ : ∃ k, q = p + k + 1 := ⟨q - p - 1, by omega⟩
    refine ⟨(succ^[p] ⟨smin, hsmin⟩).1, le_convergenceNorm_of_frequently (pow_ne_zero (k + 1) hc0)
      (ENNReal.pow_ne_top hc) ?_⟩
    have := hchain p k
    rwa [← hfpq] at this
  · obtain ⟨k, rfl⟩ : ∃ k, p = q + k + 1 := ⟨p - q - 1, by omega⟩
    refine ⟨(succ^[q] ⟨smin, hsmin⟩).1, le_convergenceNorm_of_frequently (pow_ne_zero (k + 1) hc0)
      (ENNReal.pow_ne_top hc) ?_⟩
    have := hchain q k
    rwa [hfpq] at this

variable [Fintype ι] [DecidableEq ι]

/-- On a finite index with finite entries, every convergence norm is at most the spectral radius. -/
theorem convergenceNorm_le_ofReal_realRadius {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    (i : ι) : convergenceNorm K i ≤ ENNReal.ofReal (toMatrix K).realRadius := by
  rw [← boundedSpectralRadius_eq_realRadius hK]
  exact (convergenceNorm_le_rowGrowthRate K i).trans (rowGrowthRate_le_boundedSpectralRadius K i)

/-- **Some state attains the spectral radius** (finite nonempty index, finite entries, no
irreducibility). -/
theorem exists_convergenceNorm_eq_ofReal_realRadius [Nonempty ι] {K : NonnegKernel ι}
    (hK : ∀ i j, K i j ≠ ⊤) :
    ∃ i, convergenceNorm K i = ENNReal.ofReal (toMatrix K).realRadius := by
  obtain ⟨w, hw, hwK⟩ := Matrix.exists_mem_stdSimplex_mulVec_eq_realRadius_mul
    (toMatrix_nonneg K)
  set v : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (w i)
  have hvtop : ∀ i, v i ≠ ⊤ := fun i => ENNReal.ofReal_ne_top
  have hKv : K • v = ENNReal.ofReal (toMatrix K).realRadius • v := by
    rw [smul_eq_ofReal_mulVec hK hvtop]
    funext i
    have hw' : (fun j => (v j).toReal) = w := funext fun j => ENNReal.toReal_ofReal (hw.1 j)
    rw [hw', hwK i, ENNReal.ofReal_mul (Matrix.realRadius_nonneg _), Pi.smul_apply, smul_eq_mul]
  have hv0 : ∃ j, v j ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have hsum := hw.2
    have : ∀ j, w j = 0 := fun j => le_antisymm (ENNReal.ofReal_eq_zero.1 (h j)) (hw.1 j)
    simp [this] at hsum
  obtain ⟨i, hi⟩ := exists_le_convergenceNorm_of_le_smul hvtop hv0 hKv.ge
  exact ⟨i, le_antisymm (convergenceNorm_le_ofReal_realRadius hK i) hi⟩

/-- **The spectral radius is the largest convergence norm** (finite index, finite entries, no
irreducibility). -/
theorem iSup_convergenceNorm_eq_ofReal_realRadius {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) :
    ⨆ i, convergenceNorm K i = ENNReal.ofReal (toMatrix K).realRadius := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Matrix.realRadius_eq_zero_of_isEmpty, ENNReal.ofReal_zero, iSup_of_empty,
      ENNReal.bot_eq_zero]
  obtain ⟨i, hi⟩ := exists_convergenceNorm_eq_ofReal_realRadius hK
  exact le_antisymm (iSup_le (convergenceNorm_le_ofReal_realRadius hK)) (hi ▸ le_iSup _ i)

omit [Fintype ι] [DecidableEq ι] in
/-- **Paths returning through finite entries.** If no infinite entry `K a b` has `b` reaching `a`
(along nonzero entries), then `(K ^ n) i j ≤ (L ^ n) i j` whenever `j` reaches `i`, for any `L`
dominating the finite entries of `K`; for any kernel. -/
theorem pow_apply_le_of_not_reachTop {K L : NonnegKernel ι}
    (htop : ∀ a b, K a b = ⊤ → ¬ Relation.ReflTransGen (fun x y => K x y ≠ 0) b a)
    (hL : ∀ a b, K a b ≠ ⊤ → K a b ≤ L a b) (n : ℕ) {i j : ι}
    (hji : Relation.ReflTransGen (fun x y => K x y ≠ 0) j i) : (K ^ n) i j ≤ (L ^ n) i j := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    refine ENNReal.tsum_le_tsum fun l => ?_
    by_cases h0 : (K ^ n) i l * K l j = 0
    · rw [h0]; exact zero_le
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have hli : Relation.ReflTransGen (fun x y => K x y ≠ 0) l i := Relation.ReflTransGen.head h2 hji
    have hfin : K l j ≠ ⊤ := by
      intro htopl
      have hil := (exists_pow_apply_ne_zero_iff K i l).1 ⟨n, h1⟩
      exact htop l j htopl (hji.trans hil)
    exact mul_le_mul' (ih hli) (hL l j hfin)

/-- **All convergence norms at most one, with infinite entries** (finite index). Let `M` be a
real nonnegative matrix with `K a b = ofReal (M a b)` where `K a b` is finite and `M a b > 0`
where `K a b = ∞`. Then every convergence norm is at most one iff no infinite entry lies on a
cycle and `M` has spectral radius at most one. -/
theorem forall_convergenceNorm_le_one_iff {K : NonnegKernel ι} {M : Matrix ι ι ℝ}
    (hM : ∀ a b, 0 ≤ M a b) (hfin : ∀ a b, K a b ≠ ⊤ → K a b = ENNReal.ofReal (M a b))
    (hpos : ∀ a b, K a b = ⊤ → 0 < M a b) :
    (∀ i, convergenceNorm K i ≤ 1) ↔
      (∀ a b, K a b = ⊤ → ∀ k, (M ^ k) b a = 0) ∧ M.realRadius ≤ 1 := by
  set L := ofMatrix M with hLdef
  have hLK : L ≤ K := fun a b => by
    by_cases h : K a b = ⊤
    · rw [h]; exact le_top
    · rw [hfin a b h]; exact le_rfl
  have hLfin : ∀ a b, L a b ≠ ⊤ := fun a b => ENNReal.ofReal_ne_top
  have hLM : toMatrix L = M := toMatrix_ofMatrix hM
  have hsupp : (fun x y => L x y ≠ 0) = fun x y => K x y ≠ 0 := by
    funext x y
    apply propext
    by_cases h : K x y = ⊤
    · simp [hLdef, ofMatrix_apply, hpos x y h, h]
    · rw [hfin x y h]; exact Iff.rfl
  -- reaching in `K` is reaching in `M`
  have hreach : ∀ a b, (∀ k, (M ^ k) b a = 0) ↔
      ¬ Relation.ReflTransGen (fun x y => K x y ≠ 0) b a := by
    intro a b
    rw [← hsupp, ← exists_pow_apply_ne_zero_iff L b a, not_exists]
    refine forall_congr' fun k => ?_
    rw [hLdef, ofMatrix_pow hM, ofMatrix_apply, not_not, ENNReal.ofReal_eq_zero]
    exact ⟨fun h => h.le, fun h => le_antisymm h (Matrix.pow_apply_nonneg hM k b a)⟩
  constructor
  · intro h
    refine ⟨fun a b hab k => ?_, ?_⟩
    · by_contra hk
      have hpk : 0 < (M ^ k) b a := lt_of_le_of_ne (Matrix.pow_apply_nonneg hM k b a) (Ne.symm hk)
      have hKk : (K ^ k) b a ≠ 0 := by
        have hle := pow_le_pow_of_le hLK k b a
        rw [hLdef, ofMatrix_pow hM, ofMatrix_apply] at hle
        exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpk) hle).ne'
      have hloop : (K ^ (k + 1)) a a = ⊤ := by
        refine top_le_iff.1 ?_
        calc (⊤ : ℝ≥0∞) = K a b * (K ^ k) b a := by rw [hab, ENNReal.top_mul hKk]
          _ ≤ (K ^ (k + 1)) a a := by
              rw [pow_succ', mul_apply]
              exact ENNReal.le_tsum (f := fun l => K a l * (K ^ k) l a) b
      have := (pow_apply_self_rpow_le_convergenceNorm K a (m := k + 1) (by omega)).trans (h a)
      rw [hloop, ENNReal.top_rpow_of_pos (by positivity)] at this
      exact absurd this (not_le.2 ENNReal.one_lt_top)
    · have hsup := iSup_convergenceNorm_eq_ofReal_realRadius hLfin
      rw [hLM] at hsup
      have : ENNReal.ofReal M.realRadius ≤ 1 :=
        hsup ▸ iSup_le fun i => (convergenceNorm_mono hLK i).trans (h i)
      exact ENNReal.ofReal_le_one.1 this
  · rintro ⟨hin, hρ⟩ i
    have htop : ∀ a b, K a b = ⊤ → ¬ Relation.ReflTransGen (fun x y => K x y ≠ 0) b a :=
      fun a b hab => (hreach a b).1 (hin a b hab)
    have hle : convergenceNorm K i ≤ convergenceNorm L i :=
      limsup_le_limsup (Eventually.of_forall fun n => ENNReal.rpow_le_rpow
        (pow_apply_le_of_not_reachTop htop (fun a b h => (hfin a b h).le) n
          Relation.ReflTransGen.refl) (by positivity))
        (by isBoundedDefault) (by isBoundedDefault)
    refine hle.trans ((convergenceNorm_le_ofReal_realRadius hLfin i).trans ?_)
    rw [hLM]
    exact ENNReal.ofReal_le_one.2 hρ

end NonnegKernel
