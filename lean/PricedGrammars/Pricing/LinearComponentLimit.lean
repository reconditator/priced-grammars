/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Skeleton.ReferenceComponents
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.NonnegMatrix.HarmonicLoopSystem
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.ThomsonEquality

/-!
# The limit constant of a linear component whose productions off the component lose their shares

Take a nonempty set `C` of rules whose productions refer to `C` at most once each. Call a production
of a rule of `C` *off* `C` when it has no reference to `C`. Let share vectors converge at the rules
of `C`, the shares of the productions off `C` tending to zero. Let the matrix of the limit shares
from rule to rule of `C` be irreducible, and let the solved charges of the rules outside `C` that
`C` references have limits. Then the solved charges of the rules of `C` tend to infinity, the
quotient of any two of them tends to one, and at every rule `S` of `C`

`Γ̄(S)² · Σ_R π_R Σ_{p off C} μ_p/a_p → Σ_R π_R Σ_{p not off C} μ̄_p a_p`,

where `μ` are the normalised shares, `μ̄` their limits, `a_p` is the charge of `p` plus the limits
of the solved charges of its references outside `C`, and `π` is the stationary law of the matrix.

## Main definitions

* `Skeleton.offComponentCharge` — the charge of a production plus the values of its references
  outside `C`.
* `Skeleton.componentShareMatrix` — the matrix from rule to rule of `C`: the normalised share of
  each production times its number of references to the column's rule, summed over the productions.

## Main results

On sums over a finite set:

* `Finset.tendsto_sum_mul_of_tendsto_one` — factors tending to one do not move the limit of a
  sum of nonnegative terms.

On a productive skeleton, at a positive charge and under these hypotheses:

* `Skeleton.tendsto_sq_chargedLfp_mul_of_linear_component` — the limit above.
* `Skeleton.tendsto_chargedLfp_atTop_of_linear_component` — the solved charge of every rule of `C`
  tends to infinity.
* `Skeleton.tendsto_chargedLfp_div_of_linear_component` — the quotient of the solved charges of any
  two rules of `C` tends to one.

## Modeling decisions

* The share vectors are a family over any filter; at the rules of `C` the shares have limits, zero
  at the productions off `C`. A production with a reference to `C` may have limit share zero too.
* The stationary law is an argument: a positive vector on `C` of sum one that the matrix fixes.
* The limits of the solved charges are asked for only at the rules outside `C` that a production of
  `C` references, as values of one function `g`.
* `C` is any finite set of rules whose limit matrix is irreducible; it need not be a whole strongly
  connected component.

## Scope

* A production with two references to `C` is excluded even when its share tends to zero: with one
  the limit can fail (`VanishingBranchWitness.tendsto_sq_chargedLfp_mul_exitShare`).
* No rate is given for the convergence.

## Tags

solved charge, linear component, stationary law, wall, asymptotic constant
-/

@[expose] public section

open Filter Topology Matrix

namespace Finset

/-- **Factors tending to one do not move the limit of a sum of nonnegative terms.** Let `s` be a
finite set, the terms `t_i(k)` eventually nonnegative on `s` with `Σ_{k ∈ s} t_i(k)` tending to
`y`, and every factor `r_i(k)`, `k ∈ s`, tending to one. Then `Σ_{k ∈ s} t_i(k)·r_i(k)` tends
to `y`. -/
theorem tendsto_sum_mul_of_tendsto_one {ι κ : Type*} {l : Filter ι} (s : Finset κ)
    {t r : ι → κ → ℝ} {y : ℝ} (ht : ∀ᶠ i in l, ∀ k ∈ s, 0 ≤ t i k)
    (hsum : Tendsto (fun i => ∑ k ∈ s, t i k) l (𝓝 y))
    (hr : ∀ k ∈ s, Tendsto (fun i => r i k) l (𝓝 1)) :
    Tendsto (fun i => ∑ k ∈ s, t i k * r i k) l (𝓝 y) := by
  have h0 : ∀ k ∈ s, Tendsto (fun i => t i k * (r i k - 1)) l (𝓝 0) := by
    intro k hk
    have h1 : Tendsto (fun i => r i k - 1) l (𝓝 0) := by
      simpa using (hr k hk).sub_const 1
    refine isBoundedUnder_le_mul_tendsto_zero
      (isBoundedUnder_of_eventually_le (a := y + 1) ?_) h1
    filter_upwards [ht, hsum.eventually (gt_mem_nhds (lt_add_one y))] with i hi hlt
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hi k hk)]
    exact (Finset.single_le_sum hi hk).trans hlt.le
  have h := hsum.add (tendsto_finsetSum s h0)
  simp only [Finset.sum_const_zero, add_zero] at h
  refine h.congr fun i => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Finset

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

open Classical in
/-- The charge of a production plus the values `x` of its references outside `C`. -/
noncomputable def offComponentCharge (C : Finset V) (γ : G.ProdFun) (x : V → ℝ) {R : V}
    (p : G.Production R) : ℝ :=
  γ R p + ∑ S with S ∉ C, (G.mult R p S : ℝ) * x S

/-- The matrix of the normalised shares inside `C`: from `R` to `S`, the sum over the productions
`p` of `R` of `(m_p/n_R)·c_p(S)`. -/
noncomputable def componentShareMatrix (C : Finset V) (m : G.ProdFun) : Matrix C C ℝ :=
  fun R S => ∑ p : G.Production R, m R p / G.n R * G.mult R p S

/-- The charge through a production is its own charge plus the values of its references outside `C`,
plus those of its references inside `C`. -/
lemma prodCharge_eq_offComponentCharge_add (C : Finset V) (γ : G.ProdFun) (x : V → ℝ) {R : V}
    (p : G.Production R) :
    G.prodCharge γ x p = offComponentCharge C γ x p + ∑ S ∈ C, (G.mult R p S : ℝ) * x S := by
  classical
  rw [prodCharge, offComponentCharge, add_assoc, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (· ∉ C)]
  congr 2
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- A production with one reference to `C` has a target in `C`, referenced once, and no other
reference to `C`. -/
lemma exists_target_of_inComponentChildren_eq_one {C : Finset V} {R : V} {p : G.Production R}
    (hp : Laps.inComponentChildren G C _ p = 1) :
    ∃ T : C, G.mult R p T = 1 ∧ ∀ S ∈ C, S ≠ T → G.mult R p S = 0 := by
  classical
  obtain ⟨T, hT, hne⟩ : ∃ T ∈ C, G.mult R p T ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Laps.inComponentChildren, Finset.sum_eq_zero hcon] at hp
    exact zero_ne_one hp
  have h1 := Finset.add_sum_erase C (G.mult R p) hT
  rw [Laps.inComponentChildren] at hp
  refine ⟨⟨T, hT⟩, by simp only; omega, fun S hS hST => ?_⟩
  have h2 : ∑ S ∈ C.erase T, G.mult R p S = 0 := by omega
  exact Finset.sum_eq_zero_iff.1 h2 S (Finset.mem_erase.2 ⟨hST, hS⟩)

open Classical in
/-- **The limit constant of a linear component.** On a productive skeleton, at a positive charge,
let `C` be a set of rules whose productions refer to `C` at most once each. Let share vectors have,
at the rules of `C`, limit shares `m̄` that vanish at the productions with no reference to `C`, and
let the solved charges of the rules outside `C` that `C` references tend to values `g`. If the
matrix of the limit shares inside `C` is irreducible with stationary law `π`, then at every rule `S`
of `C` the square of the solved charge times `Σ_R π_R Σ_p μ_p/a_p`, over the productions with no
reference to `C`, tends to `Σ_R π_R Σ_p μ̄_p a_p`, over the productions with one; `μ` is the
normalised share and `a_p` the charge of `p` plus the values `g` of its references outside `C`. -/
theorem tendsto_sq_chargedLfp_mul_of_linear_component (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {C : Finset V} [Nonempty C]
    (hlin : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p ≤ 1)
    {ι : Type*} {l : Filter ι}
    {m : ι → G.ProdFun} {mbar : G.ProdFun} {g : V → ℝ} (hm : ∀ i, G.IsShareVector (m i))
    (hmbar : ∀ R ∈ C, ∀ p, Tendsto (fun i => m i R p) l (𝓝 (mbar R p)))
    (hoff : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p = 0 → mbar R p = 0)
    (hg : ∀ R ∈ C, ∀ p : G.Production R, ∀ S ∉ C, G.mult R p S ≠ 0 →
      Tendsto (fun i => G.chargedLfp γ (m i) S) l (𝓝 (g S)))
    (hirr : (componentShareMatrix C mbar).IsIrreducible) {π : C → ℝ} (hπ : ∀ R, 0 < π R)
    (hπ1 : ∑ R, π R = 1) (hstat : π ᵥ* componentShareMatrix C mbar = π) {S : V} (hS : S ∈ C) :
    Tendsto (fun i => G.chargedLfp γ (m i) S ^ 2 *
        ∑ R : C, π R * ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 0,
          m i R p / G.n R / offComponentCharge C γ g p) l
      (𝓝 (∑ R : C, π R * ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 1,
        mbar R p / G.n R * offComponentCharge C γ g p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hΓ : ∀ i R, 0 < G.chargedLfp γ (m i) R := fun i => chargedLfp_pos hG hγ (hm i).1
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (G.n_pos R)
  -- the charges outside `C` and their limits
  set a : ι → ∀ R : C, G.Production R → ℝ := fun i _ p =>
    offComponentCharge C γ (G.chargedLfp γ (m i)) p with hadef
  have ha : ∀ i (R : C) (p : G.Production R), γ R p ≤ a i R p := fun i R p => le_add_of_nonneg_right
    (Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _) (hΓ i T).le)
  have ha0 : ∀ i R p, 0 < a i R p := fun i R p => (hγ R p).trans_le (ha i R p)
  have hat : ∀ (R : C) p, Tendsto (fun i => a i R p) l (𝓝 (offComponentCharge C γ g p)) := by
    intro R p
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun T hT => ?_)
    by_cases h0 : G.mult R p T = 0
    · simp only [h0, Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
    · exact (hg R R.2 p T (Finset.mem_filter.1 hT).2 h0).const_mul _
  have hbar : ∀ (R : C) (p : G.Production R), 0 < offComponentCharge C γ g p := fun R p =>
    (hγ R p).trans_le (ge_of_tendsto' (hat R p) fun i => ha i R p)
  -- the productions with a reference to `C` and those off `C`
  let E : C → Type _ := fun R => {p : G.Production R // Laps.inComponentChildren G C _ p = 1}
  choose tgt htgt htgt0 using fun (R : C) (e : E R) =>
    exists_target_of_inComponentChildren_eq_one (G := G) e.2
  have hsplit : ∀ (R : C) (f : G.Production R → ℝ), ∑ p, f p =
      ∑ e : E R, f e.1 + ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 0, f p := by
    intro R f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun p : G.Production R =>
      Laps.inComponentChildren G C _ p = 1]
    congr 1
    · exact (Finset.sum_subtype _ (by simp) f)
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      have := hlin R R.2 p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hstep : ∀ m' : G.ProdFun, HarmonicLoop.stepMatrix tgt (fun R e => m' R e.1 / G.n R) =
      componentShareMatrix C m' := by
    intro m'
    funext R T
    have h1 : ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 0,
        m' R p / G.n R * (G.mult R p T : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h2 := Finset.sum_eq_zero_iff.1 (Finset.mem_filter.1 hp).2 T T.2
      rw [h2, Nat.cast_zero, mul_zero]
    rw [componentShareMatrix, hsplit R, h1, add_zero, HarmonicLoop.stepMatrix]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [← h, htgt R e, Nat.cast_one, mul_one]
    · rw [htgt0 R e T T.2 fun h' => h (Subtype.ext h'.symm), Nat.cast_zero, mul_zero]
  -- the system of the reciprocals
  let u : ι → C → ℝ := fun i R => (G.chargedLfp γ (m i) R)⁻¹
  let ρ : ι → C → ℝ := fun i R =>
    ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 0, m i R p / G.n R
  let x : ι → C → ℝ := fun i R =>
    ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 0, m i R p / G.n R * (a i R p)⁻¹
  have hμ : ∀ i (R : C) p, 0 < m i R p / G.n R := fun i R p => div_pos ((hm i).1 R p) (hn R)
  have hsum : ∀ i R, ∑ e : E R, m i R e.1 / G.n R = 1 - ρ i R := by
    intro i R
    have h1 := hsplit R fun p => m i R p / G.n R
    rw [← Finset.sum_div, (hm i).2 R, div_self (hn R).ne'] at h1
    linarith
  have heq : ∀ i R, u i R = ∑ e : E R, m i R e.1 / G.n R *
      (u i (tgt R e) / (1 + a i R e.1 * u i (tgt R e))) + x i R := by
    intro i R
    have h1 := (hm i).sum_div_mul_inv_prodCharge hG hγ R
    rw [hsplit R] at h1
    change (G.chargedLfp γ (m i) R)⁻¹ = _
    rw [← h1]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      have h2 : ∑ T ∈ C, (G.mult R e.1 T : ℝ) * G.chargedLfp γ (m i) T =
          G.chargedLfp γ (m i) (tgt R e) := by
        rw [Finset.sum_eq_single_of_mem _ (tgt R e).2 fun T hT hne => by
          rw [htgt0 R e T hT hne, Nat.cast_zero, zero_mul], htgt R e, Nat.cast_one, one_mul]
      rw [prodCharge_eq_offComponentCharge_add C, h2]
      change (a i R e.1 + _)⁻¹ = _
      have h3 := hΓ i (tgt R e)
      have h4 := ha0 i R e.1
      simp only [u]
      field_simp
      ring
    · refine Finset.sum_congr rfl fun p hp => ?_
      congr 2
      rw [prodCharge_eq_offComponentCharge_add C, Finset.sum_eq_zero fun T hT => ?_, add_zero]
      rw [Finset.sum_eq_zero_iff.1 (Finset.mem_filter.1 hp).2 T hT, Nat.cast_zero, zero_mul]
  -- the limits
  have hρ0 : ∀ R, Tendsto (fun i => ρ i R) l (𝓝 0) := by
    intro R
    have h1 := tendsto_finsetSum
      (Finset.univ.filter fun p : G.Production R => Laps.inComponentChildren G C _ p = 0) fun p _ =>
        (hmbar R R.2 p).div_const (G.n R : ℝ)
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hoff R R.2 p (Finset.mem_filter.1 hp).2, zero_div]
  -- one bound for the charges outside `C`, eventually
  obtain ⟨b, hb, hbb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ (R : C) (p : G.Production R),
      offComponentCharge C γ g p < b ∧ (γ R p)⁻¹ ≤ b := by
    have : Nonempty (Σ R : C, G.Production R) :=
      ⟨⟨Classical.arbitrary C, (G.nonempty _).some⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i : Σ R : C, G.Production R =>
      offComponentCharge C γ g i.2 + (γ i.1 i.2)⁻¹
    have h1 := fun (R : C) (p : G.Production R) => inv_pos.2 (hγ R p)
    refine ⟨offComponentCharge C γ g i.2 + (γ i.1 i.2)⁻¹, add_pos (hbar _ _) (h1 _ _),
      fun R p => ?_⟩
    have h2 := hi ⟨R, p⟩
    simp only at h2
    constructor <;> linarith [h1 R p, hbar R p]
  have hab : ∀ᶠ i in l, ∀ (R : C) (p : G.Production R), a i R p ≤ b :=
    eventually_all.2 fun R => eventually_all.2 fun p =>
      ((hat R p).eventually (gt_mem_nhds (hbb R p).1)).mono fun _ h => h.le
  -- restriction to the set where the comparison holds
  set s : Set ι := {i | ∀ (R : C) (p : G.Production R), a i R p ≤ b} with hsdef
  have hsl : s ∈ l := hab
  have hcomap : ∀ {f : ι → ℝ} {y : ℝ}, Tendsto f l (𝓝 y) →
      Tendsto (fun i : s => f i) (comap Subtype.val l) (𝓝 y) := fun h => h.comp tendsto_comap
  have key := HarmonicLoop.tendsto_sum_mul_div_sq (l := comap (Subtype.val : s → ι) l)
    (tgt := tgt) (w := fun i R e => m i R e.1 / G.n R) (h := fun i R e => a i R e.1)
    (u := fun i => u i) (x := fun i => x i) (ρ := fun i => ρ i)
    (w₀ := fun R e => mbar R e.1 / G.n R) (h₀ := fun R e => offComponentCharge C γ g e.1)
    (π := π) (c := b⁻¹) (C := b) (inv_pos.2 hb) hb.le (fun i R => inv_pos.2 (hΓ i R))
    (fun i R e => (hμ i R e.1).le) (fun i R e => ha0 i R e.1)
    (fun i R => Finset.sum_nonneg fun p _ => (hμ i R p).le) (fun i R => hsum i R)
    (fun i R => heq i R) (fun i R => by
      constructor
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (ha0 i R p) (i.2 R p)) (hμ i R p).le
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [mul_comm b]
        exact mul_le_mul_of_nonneg_left
          ((inv_anti₀ (hγ R p) (ha i R p)).trans (hbb R p).2) (hμ i R p).le)
    (fun R => hcomap (hρ0 R)) (fun R e => hcomap ((hmbar R R.2 e.1).div_const _))
    (fun R e => hcomap (hat R e.1)) (fun R e => hbar R e.1)
    (by rw [hstep]; exact hirr) hπ hπ1 (by rw [hstep]; exact hstat) ⟨S, hS⟩
  have key2 : Tendsto (fun i => (∑ R, π R * x i R) / u i ⟨S, hS⟩ ^ 2) l
      (𝓝 (∑ R : C, π R * ∑ e : E R, mbar R e.1 / G.n R * offComponentCharge C γ g e.1)) := by
    have h1 := (tendsto_map'_iff.2 key : Tendsto
      (fun i => (∑ R, π R * x i R) / u i ⟨S, hS⟩ ^ 2) (map Subtype.val (comap Subtype.val l)) _)
    rwa [map_comap_of_mem (by rwa [Subtype.range_val])] at h1
  -- the charges of the productions off `C` may be replaced by their limits
  have hfin := Finset.tendsto_sum_mul_of_tendsto_one (l := l)
    (Finset.univ.sigma fun R : C =>
      Finset.univ.filter fun p : G.Production R => Laps.inComponentChildren G C _ p = 0)
    (t := fun i q => G.chargedLfp γ (m i) S ^ 2 *
      (π q.1 * (m i q.1 q.2 / G.n q.1 * (a i q.1 q.2)⁻¹)))
    (r := fun i q => a i q.1 q.2 / offComponentCharge C γ g q.2)
    (y := ∑ R : C, π R * ∑ e : E R, mbar R e.1 / G.n R * offComponentCharge C γ g e.1)
    (.of_forall fun i q _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hπ q.1).le
      (mul_nonneg (hμ i q.1 q.2).le (inv_nonneg.2 (ha0 i q.1 q.2).le))))
    (key2.congr fun i => by
      simp only [u, x]
      rw [inv_pow, div_inv_eq_mul, mul_comm, Finset.sum_sigma, Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => by simp only [Finset.mul_sum])
    (fun q _ => by
      have := (hat q.1 q.2).div_const (offComponentCharge C γ g q.2)
      rwa [div_self (hbar q.1 q.2).ne'] at this)
  have hrhs : ∑ R : C, π R * ∑ e : E R, mbar R e.1 / G.n R * offComponentCharge C γ g e.1 =
      ∑ R : C, π R * ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 1,
        mbar R p / G.n R * offComponentCharge C γ g p := by
    refine Finset.sum_congr rfl fun R _ => ?_
    congr 1
    exact (Finset.sum_subtype _ (by simp) fun p : G.Production R =>
      mbar R p / G.n R * offComponentCharge C γ g p).symm
  rw [hrhs] at hfin
  refine hfin.congr fun i => ?_
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := (ha0 i R p).ne'
  have h2 := (hbar R p).ne'
  field_simp

/-- **The two sums of the limit constant.** On a productive skeleton, at a positive charge, let `C`
be a set of rules whose productions refer to `C` at most once each, let share vectors have at the
rules of `C` limit shares that vanish at the productions with no reference to `C`, and let the
solved charges of the rules outside `C` that `C` references have limits. Then, in the notation of
`Skeleton.tendsto_sq_chargedLfp_mul_of_linear_component` and for any positive vector `π` on `C`, the
sum `Σ_R π_R Σ_p μ_p/a_p` over the productions off `C` tends to zero, and the sum
`Σ_R π_R Σ_p μ̄_p a_p` over the others is positive. The matrix need not be irreducible. -/
lemma tendsto_offComponent_sum_and_component_sum_pos (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {C : Finset V} [Nonempty C]
    (hlin : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p ≤ 1)
    {ι : Type*} {l : Filter ι}
    {m : ι → G.ProdFun} {mbar : G.ProdFun} {g : V → ℝ} (hm : ∀ i, G.IsShareVector (m i))
    (hmbar : ∀ R ∈ C, ∀ p, Tendsto (fun i => m i R p) l (𝓝 (mbar R p)))
    (hoff : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p = 0 → mbar R p = 0)
    (hg : ∀ R ∈ C, ∀ p : G.Production R, ∀ S ∉ C, G.mult R p S ≠ 0 →
      Tendsto (fun i => G.chargedLfp γ (m i) S) l (𝓝 (g S)))
    [l.NeBot] {π : C → ℝ} (hπ : ∀ R, 0 < π R) :
    Tendsto (fun i => ∑ R : C, π R * ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 0,
        m i R p / G.n R / offComponentCharge C γ g p) l (𝓝 0) ∧
      0 < ∑ R : C, π R * ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 1,
        mbar R p / G.n R * offComponentCharge C γ g p := by
  classical
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (G.n_pos R)
  have hbar : ∀ (R : C) (p : G.Production R), 0 < offComponentCharge C γ g p := by
    intro R p
    refine add_pos_of_pos_of_nonneg (hγ R p) (Finset.sum_nonneg fun T hT => ?_)
    by_cases h0 : G.mult R p T = 0
    · rw [h0, Nat.cast_zero, zero_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (ge_of_tendsto'
        (hg R R.2 p T (Finset.mem_filter.1 hT).2 h0) fun i => (chargedLfp_pos hG hγ (hm i).1 T).le)
  have hmb0 : ∀ (R : C) p, 0 ≤ mbar R p := fun R p =>
    ge_of_tendsto' (hmbar R R.2 p) fun i => ((hm i).1 R p).le
  constructor
  · have h1 := tendsto_finsetSum Finset.univ fun (R : C) (_ : R ∈ (Finset.univ : Finset C)) =>
      (tendsto_finsetSum
        (Finset.univ.filter fun p : G.Production R => Laps.inComponentChildren G C _ p = 0)
        fun p _ => ((hmbar R R.2 p).div_const (G.n R : ℝ)).div_const
          (offComponentCharge C γ g p)).const_mul (π R)
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_eq_zero fun R _ => ?_
    rw [Finset.sum_eq_zero fun p hp => ?_, mul_zero]
    rw [hoff R R.2 p (Finset.mem_filter.1 hp).2, zero_div, zero_div]
  · have hterm : ∀ (R : C) (p : G.Production R),
        0 ≤ mbar R p / G.n R * offComponentCharge C γ g p := fun R p =>
      mul_nonneg (div_nonneg (hmb0 R p) (hn R).le) (hbar R p).le
    refine Finset.sum_pos (fun R _ => mul_pos (hπ R) ?_) Finset.univ_nonempty
    have h1 : ∑ p, mbar R p = G.n R := by
      refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun p _ => hmbar R R.2 p) ?_
      simp only [(hm _).2 _]
      exact tendsto_const_nhds
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne (hn R).ne')
    have hp1 : Laps.inComponentChildren G C _ p = 1 := by
      have h2 := hlin R R.2 p
      have h3 : Laps.inComponentChildren G C _ p ≠ 0 := fun h => hp (hoff R R.2 p h)
      omega
    exact Finset.sum_pos' (fun q _ => hterm R q) ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp1⟩,
      mul_pos (div_pos (lt_of_le_of_ne (hmb0 R p) hp.symm) (hn R)) (hbar R p)⟩

/-- **The solved charges of a linear component tend to infinity** when the productions off it lose
their shares: on a productive skeleton, at a positive charge, let `C` be a set of rules whose
productions refer to `C` at most once each, let share vectors have at the rules of `C` limit shares
that vanish at the productions with no reference to `C`, with an irreducible matrix of limit shares
inside `C` and a stationary law of it, and let the solved charges of the rules outside `C` that `C`
references have limits. Then at every rule `S` of `C` the solved charge tends to infinity. -/
theorem tendsto_chargedLfp_atTop_of_linear_component (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {C : Finset V} [Nonempty C]
    (hlin : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p ≤ 1)
    {ι : Type*} {l : Filter ι}
    {m : ι → G.ProdFun} {mbar : G.ProdFun} {g : V → ℝ} (hm : ∀ i, G.IsShareVector (m i))
    (hmbar : ∀ R ∈ C, ∀ p, Tendsto (fun i => m i R p) l (𝓝 (mbar R p)))
    (hoff : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p = 0 → mbar R p = 0)
    (hg : ∀ R ∈ C, ∀ p : G.Production R, ∀ S ∉ C, G.mult R p S ≠ 0 →
      Tendsto (fun i => G.chargedLfp γ (m i) S) l (𝓝 (g S)))
    (hirr : (componentShareMatrix C mbar).IsIrreducible) {π : C → ℝ} (hπ : ∀ R, 0 < π R)
    (hπ1 : ∑ R, π R = 1) (hstat : π ᵥ* componentShareMatrix C mbar = π)
    {S : V} (hS : S ∈ C) :
    Tendsto (fun i => G.chargedLfp γ (m i) S) l atTop := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have key := tendsto_sq_chargedLfp_mul_of_linear_component hG hγ hlin hm hmbar hoff hg hirr hπ
    hπ1 hstat hS
  obtain ⟨hX, hL⟩ := tendsto_offComponent_sum_and_component_sum_pos hG hγ hlin hm hmbar hoff hg hπ
  set L := ∑ R : C, π R * ∑ p : G.Production R with Laps.inComponentChildren G C _ p = 1,
    mbar R p / G.n R * offComponentCharge C γ g p
  refine tendsto_atTop.2 fun B => ?_
  have hB : 0 < 2 * (B ^ 2 + 1) := by positivity
  filter_upwards [key.eventually (lt_mem_nhds (half_lt_self hL)),
    hX.eventually (gt_mem_nhds (div_pos hL hB))] with i h1 h2
  have h3 := h1.trans_le (mul_le_mul_of_nonneg_left h2.le (sq_nonneg (G.chargedLfp γ (m i) S)))
  rw [mul_div_assoc', lt_div_iff₀ hB] at h3
  have h4 : B ^ 2 + 1 < G.chargedLfp γ (m i) S ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ hL.le
    linarith
  exact le_of_sq_le_sq (by linarith) (chargedLfp_pos hG hγ (hm i).1 S).le

/-- **The solved charges of a linear component grow together** when the productions off it lose
their shares: on a productive skeleton, at a positive charge, let `C` be a set of rules whose
productions refer to `C` at most once each, let share vectors have at the rules of `C` limit shares
that vanish at the productions with no reference to `C`, with an irreducible matrix of limit shares
inside `C` and a stationary law of it, and let the solved charges of the rules outside `C` that `C`
references have limits. Then the quotient of the solved charges of any two rules of `C` tends to
one. -/
theorem tendsto_chargedLfp_div_of_linear_component (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {C : Finset V} [Nonempty C]
    (hlin : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p ≤ 1)
    {ι : Type*} {l : Filter ι}
    {m : ι → G.ProdFun} {mbar : G.ProdFun} {g : V → ℝ} (hm : ∀ i, G.IsShareVector (m i))
    (hmbar : ∀ R ∈ C, ∀ p, Tendsto (fun i => m i R p) l (𝓝 (mbar R p)))
    (hoff : ∀ R ∈ C, ∀ p : G.Production R, Laps.inComponentChildren G C _ p = 0 → mbar R p = 0)
    (hg : ∀ R ∈ C, ∀ p : G.Production R, ∀ S ∉ C, G.mult R p S ≠ 0 →
      Tendsto (fun i => G.chargedLfp γ (m i) S) l (𝓝 (g S)))
    (hirr : (componentShareMatrix C mbar).IsIrreducible) {π : C → ℝ} (hπ : ∀ R, 0 < π R)
    (hπ1 : ∑ R, π R = 1) (hstat : π ᵥ* componentShareMatrix C mbar = π)
    {S T : V} (hS : S ∈ C) (hT : T ∈ C) :
    Tendsto (fun i => G.chargedLfp γ (m i) S / G.chargedLfp γ (m i) T) l (𝓝 1) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have keyS := tendsto_sq_chargedLfp_mul_of_linear_component hG hγ hlin hm hmbar hoff hg hirr hπ
    hπ1 hstat hS
  have keyT := tendsto_sq_chargedLfp_mul_of_linear_component hG hγ hlin hm hmbar hoff hg hirr hπ
    hπ1 hstat hT
  obtain ⟨-, hL⟩ := tendsto_offComponent_sum_and_component_sum_pos hG hγ hlin hm hmbar hoff hg hπ
  have h1 := (Real.continuous_sqrt.tendsto _).comp (keyS.div keyT hL.ne')
  rw [div_self hL.ne', Real.sqrt_one] at h1
  refine h1.congr' ?_
  filter_upwards [keyT.eventually_ne hL.ne'] with i hi
  simp only [Function.comp_apply, Pi.div_apply]
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul hi), ← div_pow, Real.sqrt_sq
    (div_pos (chargedLfp_pos hG hγ (hm i).1 S) (chargedLfp_pos hG hγ (hm i).1 T)).le]

end Skeleton

end PricedGrammars
