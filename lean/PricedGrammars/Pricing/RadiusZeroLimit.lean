/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The near end of the share-scale path at spectral radius zero

Let `Q` be a proper strictly positive law on a skeleton with `ρ(M_Q) = 0` (then no
component is cyclic and `M_Q` is nilpotent), and `γ` a positive charge. As the share scale `𝔰`
decreases to `0`, the read-off `m′(𝔰) = Skeleton.shareScaleReadOff γ 𝔰 Q` converges to a closed
share vector supported on the productions that begin a derivation of greatest height. The proof
reads `𝔰·Γ̄^{γ,𝔰}_Q(R) = Σ_k 𝔰^{−k} (M_Q^k d^γ_Q)(R)` as a polynomial in `1/𝔰` whose degree at `R`
is the depth `e(R)`, the largest `k` with `(M_Q^k d^γ_Q)(R) ≠ 0`, and compares leading terms; the
depth is one less than the greatest height of a derivation from `R`.

## Main results

* `Skeleton.exists_tendsto_shareScaleReadOff_of_realRadius_eq_zero` — at `ρ(M_Q) = 0`, as
  `𝔰 ↓ 0`, the read-off converges at every production to a closed share vector `L`, and
  `L(p) > 0` exactly when `p` begins a derivation from `R` of height at least that of every
  derivation from `R`.
* Heights against a depth function `e` that drops by at least one along every reference:
  `Skeleton.height_le_of_depth` (every derivation from `R` has height at most `e(R) + 1`),
  `Skeleton.exists_height_eq_of_depth` (on a skeleton, some derivation has height
  exactly `e(R) + 1` when `e` drops by exactly one along some reference wherever it is positive),
  `Skeleton.height_node_eq_of_depth`, and `Skeleton.exists_height_ge_iff_of_depth` (the
  productions beginning a derivation of greatest height are those with `e(R) = 0` or a reference
  of depth `e(R) − 1`).

## Modeling decisions

* **`𝔰 ↓ 0` is the filter `𝓝[>] 0`.** A closed share vector is `Skeleton.IsClosedShare`
  (nonnegative, row mass `n_R`); heights are `DerivationLaw.height` (a node is one more than its
  tallest child; a production without references gives height one).
* **The depth is computed from the law**: `e(R)` is `Nat.findGreatest` of the nonvanishing of
  `(M_Q^k d^γ_Q)(R)` below the nilpotency index, and it is matched with heights through the
  general depth lemmas.
* The limit share vector is given by its formula
  `L(p) = n_R Q(p|R) (Σ_{S : e(S) + 1 = e(R)} c_p(S) (M_Q^{e(S)} d)(S) + [e(R) = 0]·γ(p)) /
  (M_Q^{e(R)} d)(R)`; only its existence, closedness, the limit and its support are stated.

## Scope

* A positive charge and a proper strictly positive law are assumed, with
  `ρ(M_Q) = 0`; productivity is not assumed. Spectral radius `ρ > 0` is treated in
  `Pricing/PoleLimit.lean`.
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Heights of derivations against a depth function -/

/-- **A node whose children realise their depths.** For a depth `e` that drops by at least one
along every reference of `p`, a node at `p` whose every child has height `e + 1` at its rule has
height `e(R) + 1`, provided `e(R) = 0` or some reference of `p` drops by exactly one. -/
theorem height_node_eq_of_depth {e : V → ℕ} {R : V} (p : G.Production R)
    (hchild : ∀ T, G.mult R p T ≠ 0 → e T + 1 ≤ e R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (hch : ∀ T i, DerivationLaw.height (ch T i) = e T + 1)
    (hcond : e R = 0 ∨ ∃ T, G.mult R p T ≠ 0 ∧ e T + 1 = e R) :
    DerivationLaw.height (Derivation.node p ch) = e R + 1 := by
  rw [DerivationLaw.height_node, add_comm]
  congr 1
  refine le_antisymm (Finset.sup_le fun c _ => ?_) ?_
  · have hm : G.mult R p c.1 ≠ 0 := fun h => by have := c.2.isLt; omega
    rw [hch]
    exact hchild c.1 hm
  · rcases hcond with h0 | ⟨T, hT, he⟩
    · rw [h0]; exact Nat.zero_le _
    · have := Finset.le_sup (f := fun c : Σ S : V, Fin (G.mult R p S) =>
        DerivationLaw.height (ch c.1 c.2)) (Finset.mem_univ ⟨T, ⟨0, Nat.pos_of_ne_zero hT⟩⟩)
      have hT' := hch T ⟨0, Nat.pos_of_ne_zero hT⟩
      simp only at this
      omega

/-- **Derivation heights are bounded by the depth plus one** for a depth that drops by at least
one along every reference. -/
theorem height_le_of_depth {e : V → ℕ}
    (hchild : ∀ S (p : G.Production S) T, G.mult S p T ≠ 0 → e T + 1 ≤ e S) :
    ∀ {S : V} (τ : G.Derivation S), DerivationLaw.height τ ≤ e S + 1 := by
  intro S τ
  induction τ with
  | @node S p ch ih =>
    rw [DerivationLaw.height_node_le_succ]
    intro c
    have hm : G.mult S p c.1 ≠ 0 := fun h => by have := c.2.isLt; omega
    exact (ih c.1 c.2).trans (hchild S p c.1 hm)

/-- **Every depth is realised by a derivation**: on a skeleton, for a depth that drops
by at least one along every reference and by exactly one along some reference of some production
wherever it is positive, every rule has a derivation of height `e + 1`. -/
theorem exists_height_eq_of_depth {e : V → ℕ}
    (hchild : ∀ S (p : G.Production S) T, G.mult S p T ≠ 0 → e T + 1 ≤ e S)
    (hex : ∀ S, e S ≠ 0 → ∃ (p : G.Production S) (T : V), G.mult S p T ≠ 0 ∧ e T + 1 = e S) :
    ∀ S, ∃ τ : G.Derivation S, DerivationLaw.height τ = e S + 1 := by
  suffices h : ∀ n, ∀ S, e S = n → ∃ τ : G.Derivation S, DerivationLaw.height τ = e S + 1 from
    fun S => h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  have hlt : ∀ (p : G.Production S) T, G.mult S p T ≠ 0 → e T < n := fun p T hm => by
    have := hchild S p T hm; omega
  obtain ⟨p, hcond⟩ : ∃ p : G.Production S, e S = 0 ∨ ∃ T, G.mult S p T ≠ 0 ∧ e T + 1 = e S := by
    by_cases h0 : e S = 0
    · obtain ⟨p⟩ : Nonempty (G.Production S) :=
        Fintype.card_pos_iff.1 (G.n_pos S)
      exact ⟨p, Or.inl h0⟩
    · obtain ⟨p, T, hT, he⟩ := hex S h0
      exact ⟨p, Or.inr ⟨T, hT, he⟩⟩
  have hm : ∀ T (i : Fin (G.mult S p T)), G.mult S p T ≠ 0 := fun T i h => by
    have := i.isLt; omega
  refine ⟨Derivation.node p fun T i => (ih (e T) (hlt p T (hm T i)) T rfl).choose, ?_⟩
  exact height_node_eq_of_depth p (fun T hT => hchild S p T hT) _
    (fun T i => (ih (e T) (hlt p T (hm T i)) T rfl).choose_spec) hcond

/-- **The productions that begin a derivation of greatest height.** On a skeleton, for a depth `e`
that drops by at least one along every reference, and by exactly one along some reference of some
production wherever it is positive, a production `p` of `R` begins a derivation whose height is at
least that of every derivation from `R` exactly when `e(R) = 0` or some reference of `p` has depth
`e(R) − 1`. -/
theorem exists_height_ge_iff_of_depth {e : V → ℕ}
    (hchild : ∀ S (p : G.Production S) T, G.mult S p T ≠ 0 → e T + 1 ≤ e S)
    (hex : ∀ S, e S ≠ 0 → ∃ (p : G.Production S) (T : V), G.mult S p T ≠ 0 ∧ e T + 1 = e S)
    {R : V} (p : G.Production R) :
    (∃ ch : (S : V) → Fin (G.mult R p S) → G.Derivation S, ∀ τ : G.Derivation R,
      DerivationLaw.height τ ≤ DerivationLaw.height (Derivation.node p ch)) ↔
      (e R = 0 ∨ ∃ T, G.mult R p T ≠ 0 ∧ e T + 1 = e R) := by
  have hH2 := exists_height_eq_of_depth hchild hex
  constructor
  · rintro ⟨ch, hch⟩
    by_cases h0 : e R = 0
    · exact Or.inl h0
    · right
      by_contra hno
      push Not at hno
      obtain ⟨τ₀, hτ₀⟩ := hH2 R
      have h1 := hch τ₀
      have h2 : DerivationLaw.height (Derivation.node p ch) ≤ (e R - 1) + 1 := by
        rw [DerivationLaw.height_node_le_succ]
        intro c
        have hm : G.mult R p c.1 ≠ 0 := fun h => by have := c.2.isLt; omega
        have h3 := hchild R p c.1 hm
        have h4 := hno c.1 hm
        have h5 := height_le_of_depth hchild (ch c.1 c.2)
        omega
      omega
  · intro hcond
    refine ⟨fun T i => (hH2 T).choose, fun τ => ?_⟩
    rw [height_node_eq_of_depth p (fun T hT => hchild R p T hT) _
      (fun T i => (hH2 T).choose_spec) hcond]
    exact height_le_of_depth hchild τ

/-! ### The read-off as the share scale decreases to zero -/

section Limit

variable [DecidableEq V]

open Classical in
/-- **The order of the discounted expected charge at spectral radius zero.** Let `γ` be a positive
charge and `Q` strictly positive with `ρ(M_Q) = 0`, and `d` the charge per node. There is a depth
`e` of the rules such that `(M_Q^(e R) d)_R > 0`; `(M_Q^k d)_R ≠ 0` forces `k ≤ e R`; `e` drops by
at least one along every reference, and by exactly one along some reference of some production
wherever it is positive; and `s^(e R)·(s·y_s(R))`, for the discounted expected charge `y_s`,
tends to `(M_Q^(e R) d)_R` as `s ↓ 0`. -/
private theorem exists_order_discountedExpectedCharge_of_realRadius_eq_zero
    (G : Skeleton V) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius = 0) :
    ∃ e : V → ℕ, (∀ R, 0 < (G.meanMatrix Q ^ e R *ᵥ G.chargePerNode γ Q) R) ∧
      (∀ R k, (G.meanMatrix Q ^ k *ᵥ G.chargePerNode γ Q) R ≠ 0 → k ≤ e R) ∧
      (∀ S (p : G.Production S) T, G.mult S p T ≠ 0 → e T + 1 ≤ e S) ∧
      (∀ S, e S ≠ 0 → ∃ (p : G.Production S) (T : V), G.mult S p T ≠ 0 ∧ e T + 1 = e S) ∧
      ∀ R, Tendsto (fun s => s ^ e R * (s * G.discountedExpectedCharge γ Q s R)) (𝓝[>] 0)
        (𝓝 ((G.meanMatrix Q ^ e R *ᵥ G.chargePerNode γ Q) R)) := by
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQpos R p).le
  set M := G.meanMatrix Q
  set d := G.chargePerNode γ Q
  set y := G.discountedExpectedCharge γ Q
  have hM : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg hQ0
  have hd : ∀ R, 0 < d R := chargePerNode_pos_of_isPositiveLaw hγ hQpos
  obtain ⟨N, hN⟩ := Matrix.isNilpotent_of_realRadius_eq_zero hρ
  have hpowz : ∀ k, N ≤ k → M ^ k = 0 := fun k hk => pow_eq_zero_of_le hk hN
  have hx0 : ∀ k R, 0 ≤ (M ^ k *ᵥ d) R := fun k R =>
    Matrix.mulVec_nonneg (fun i j => Matrix.pow_apply_nonneg hM k i j) (fun j => (hd j).le) R
  set e : V → ℕ := fun R => Nat.findGreatest (fun k => (M ^ k *ᵥ d) R ≠ 0) N
  have he_spec : ∀ R, (M ^ e R *ᵥ d) R ≠ 0 := fun R =>
    Nat.findGreatest_spec (P := fun k => (M ^ k *ᵥ d) R ≠ 0) (Nat.zero_le N)
      (by simpa using (hd R).ne')
  have he_max : ∀ R k, (M ^ k *ᵥ d) R ≠ 0 → k ≤ e R := fun R k hk => by
    by_cases hkN : k ≤ N
    · exact Nat.le_findGreatest hkN hk
    · exact absurd (by rw [hpowz k (by omega)]; simp) hk
  have hc : ∀ R, 0 < (M ^ e R *ᵥ d) R := fun R => lt_of_le_of_ne (hx0 _ R) (he_spec R).symm
  have hsucc : ∀ k R, (M ^ (k + 1) *ᵥ d) R = ∑ T, M R T * (M ^ k *ᵥ d) T :=
    Matrix.pow_succ_mulVec_apply_eq_sum M d
  have hchild : ∀ S (p : G.Production S) T, G.mult S p T ≠ 0 → e T + 1 ≤ e S := by
    intro S p T hm
    refine he_max S _ (ne_of_gt ?_)
    rw [hsucc]
    exact lt_of_lt_of_le (mul_pos ((G.meanMatrix_pos_iff hQ0 S T).2 ⟨p, hQpos S p, hm⟩) (hc T))
      (Finset.single_le_sum (f := fun U => M S U * (M ^ e T *ᵥ d) U)
        (fun U _ => mul_nonneg (hM S U) (hx0 _ U)) (Finset.mem_univ T))
  have hex : ∀ S, e S ≠ 0 → ∃ (p : G.Production S) (T : V), G.mult S p T ≠ 0 ∧ e T + 1 = e S := by
    intro S h0
    have h := he_spec S
    rw [show e S = (e S - 1) + 1 by omega, hsucc] at h
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hm⟩ := refs_of_meanMatrix_ne_zero (left_ne_zero_of_mul hT)
    have h1 := he_max T _ (right_ne_zero_of_mul hT)
    have h2 := hchild S p T hm
    exact ⟨p, T, hm, by omega⟩
  -- the scaled discounted expected charge as a finite sum
  have hfin : ∀ s, 0 < s → ∀ R, s * y s R = ∑ k ∈ Finset.range N, (s ^ k)⁻¹ * (M ^ k *ᵥ d) R := by
    intro s hs R
    have h1 := hasSum_discountedExpectedCharge γ hQ0 (hρ ▸ hs : M.realRadius < s) R
    have h2 : HasSum (fun k : ℕ => (s ^ (k + 1))⁻¹ * ((M ^ k) *ᵥ d) R)
        (∑ k ∈ Finset.range N, (s ^ (k + 1))⁻¹ * ((M ^ k) *ᵥ d) R) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        rw [hpowz k (by simpa using hk)]; simp
    change s * G.discountedExpectedCharge γ Q s R = _
    rw [h1.unique h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; field_simp
  have hlim : ∀ R, Tendsto (fun s => s ^ e R * (s * y s R)) (𝓝[>] 0)
      (𝓝 ((M ^ e R *ᵥ d) R)) := by
    intro R
    have heN : e R < N := lt_of_le_of_ne (Nat.findGreatest_le N) fun h => he_spec R (by
      rw [h, hpowz N le_rfl]; simp)
    have hpoly : Tendsto (fun s : ℝ => ∑ k ∈ Finset.range N, s ^ (e R - k) * (M ^ k *ᵥ d) R)
        (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.range N, (0 : ℝ) ^ (e R - k) * (M ^ k *ᵥ d) R)) :=
      tendsto_finsetSum _ fun k _ =>
        ((tendsto_id.mono_left nhdsWithin_le_nhds).pow _).mul tendsto_const_nhds
    have hval : ∑ k ∈ Finset.range N, (0 : ℝ) ^ (e R - k) * (M ^ k *ᵥ d) R =
        (M ^ e R *ᵥ d) R := by
      rw [Finset.sum_eq_single (e R) (fun k _ hk => ?_) (fun h => absurd
        (Finset.mem_range.2 heN) h), Nat.sub_self, pow_zero, one_mul]
      by_cases hlt : k < e R
      · rw [zero_pow (by omega), zero_mul]
      · have : ¬ (M ^ k *ᵥ d) R ≠ 0 := fun h => by have := he_max R k h; omega
        rw [not_not.1 this, mul_zero]
    rw [← hval]
    refine hpoly.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hfin s hs R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ≤ e R
    · rw [pow_sub₀ s (Set.mem_Ioi.1 hs).ne' hk, mul_assoc]
    · have : (M ^ k *ᵥ d) R = 0 := by
        by_contra h; exact hk (he_max R k h)
      simp [this]
  exact ⟨e, hc, he_max, hchild, hex, hlim⟩

open Classical in
/-- **The near end at spectral radius zero.** On a skeleton, at a positive charge and a proper
strictly positive law with `ρ(M_Q) = 0`: as `𝔰 ↓ 0`, the read-off at share scale `𝔰` converges at
every production to a closed share vector, positive exactly at the productions of `R` that begin a
derivation of greatest height from `R`. Here `M_Q` is the mean matrix of `Q`. -/
theorem exists_tendsto_shareScaleReadOff_of_realRadius_eq_zero (G : Skeleton V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius = 0) :
    ∃ L : G.ProdFun, G.IsClosedShare L ∧
      (∀ R (p : G.Production R),
        Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] 0) (𝓝 (L R p))) ∧
      ∀ R (p : G.Production R), 0 < L R p ↔
        ∃ ch : (S : V) → Fin (G.mult R p S) → G.Derivation S, ∀ τ : G.Derivation R,
          DerivationLaw.height τ ≤ DerivationLaw.height (Derivation.node p ch) := by
  set M := G.meanMatrix Q
  set d := G.chargePerNode γ Q
  set y := G.discountedExpectedCharge γ Q
  obtain ⟨e, hc, he_max, hchild, hex, hlim⟩ :=
    exists_order_discountedExpectedCharge_of_realRadius_eq_zero G γ hγ Q hQpos hρ
  have hsucc : ∀ k R, (M ^ (k + 1) *ᵥ d) R = ∑ T, M R T * (M ^ k *ᵥ d) T :=
    Matrix.pow_succ_mulVec_apply_eq_sum M d
  -- the limit share vector
  set A : ∀ R, G.Production R → ℝ := fun R p => ∑ S, (G.mult R p S : ℝ) *
    (if e S + 1 = e R then (M ^ e S *ᵥ d) S else 0)
  set B : ∀ R, G.Production R → ℝ := fun R p => if e R = 0 then γ R p else 0
  set L : G.ProdFun := fun R p => (G.n R : ℝ) * Q R p * (A R p + B R p) / (M ^ e R *ᵥ d) R
  have hA0 : ∀ R p, 0 ≤ A R p := fun R p => Finset.sum_nonneg fun S _ =>
    mul_nonneg (Nat.cast_nonneg _) (by split_ifs; exacts [(hc S).le, le_rfl])
  have hB0 : ∀ R p, 0 ≤ B R p := fun R p => by
    simp only [B]; split_ifs; exacts [(hγ R p).le, le_rfl]
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (G.n_pos R)
  -- the limit
  have hlimL : ∀ R (p : G.Production R),
      Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p) (𝓝[>] 0) (𝓝 (L R p)) := by
    intro R p
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hterm : ∀ S, Tendsto (fun s => (G.mult R p S : ℝ) * (s ^ e R * y s S)) (𝓝[>] 0)
        (𝓝 ((G.mult R p S : ℝ) * if e S + 1 = e R then (M ^ e S *ᵥ d) S else 0)) := by
      intro S
      by_cases hm : G.mult R p S = 0
      · simp only [hm, Nat.cast_zero, zero_mul]
        exact tendsto_const_nhds
      · have hle := hchild R p S hm
        have h := (ht.pow (e R - (e S + 1))).mul (hlim S)
        have hv : (0 : ℝ) ^ (e R - (e S + 1)) * (M ^ e S *ᵥ d) S =
            if e S + 1 = e R then (M ^ e S *ᵥ d) S else 0 := by
          by_cases he : e S + 1 = e R
          · rw [if_pos he, show e R - (e S + 1) = 0 by omega, pow_zero, one_mul]
          · rw [if_neg he, zero_pow (by omega), zero_mul]
        rw [hv] at h
        refine tendsto_const_nhds.mul (h.congr fun s => ?_)
        rw [show e R = (e R - (e S + 1)) + e S + 1 by omega]
        simp only [pow_add, pow_one]
        rw [show e R - (e S + 1) + e S + 1 - (e S + 1) = e R - (e S + 1) by omega]
        ring
    have hB : Tendsto (fun s : ℝ => s ^ e R * γ R p) (𝓝[>] 0) (𝓝 (B R p)) := by
      have h := (ht.pow (e R)).mul (tendsto_const_nhds (x := γ R p))
      convert h using 2
      simp only [B]
      by_cases h0 : e R = 0
      · rw [if_pos h0, h0, pow_zero, one_mul]
      · rw [if_neg h0, zero_pow h0, zero_mul]
    have hnum := (tendsto_const_nhds (x := (G.n R : ℝ) * Q R p)).mul
      ((tendsto_finsetSum Finset.univ fun S _ => hterm S).add hB)
    have hlimit := hnum.div (hlim R) (hc R).ne'
    refine hlimit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ^ e R ≠ 0 := pow_ne_zero _ (Set.mem_Ioi.1 hs).ne'
    rw [Pi.div_apply, shareScaleReadOff_apply, prodChargeAtDiscounted_apply]
    have e1 : ∑ S, (G.mult R p S : ℝ) * (s ^ e R * y s S) + s ^ e R * γ R p =
        s ^ e R * (γ R p + ∑ S, (G.mult R p S : ℝ) * y s S) := by
      rw [mul_add, Finset.mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [e1, ← mul_assoc ((G.n R : ℝ) * Q R p), mul_comm ((G.n R : ℝ) * Q R p), mul_assoc,
      mul_div_mul_left _ _ hs']
  -- the row mass
  have hrow : ∀ R, ∑ p : G.Production R, Q R p * (A R p + B R p) = (M ^ e R *ᵥ d) R := by
    intro R
    by_cases h0 : e R = 0
    · have hA : ∀ p, A R p = 0 := fun p => Finset.sum_eq_zero fun S _ => by
        rw [if_neg (by omega), mul_zero]
      simp only [hA, B, if_pos h0, zero_add]
      rw [h0, pow_zero, one_mulVec]
      rfl
    · simp only [B, if_neg h0, add_zero, A, Finset.mul_sum]
      rw [Finset.sum_comm, show e R = (e R - 1) + 1 by omega, hsucc,
        show e R - 1 + 1 = e R by omega]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [show (∑ p : G.Production R, Q R p * ((G.mult R p S : ℝ) *
          if e S + 1 = e R then (M ^ e S *ᵥ d) S else 0)) =
          M R S * (if e S + 1 = e R then (M ^ e S *ᵥ d) S else 0) by
        rw [show M R S = ∑ p, Q R p * (G.mult R p S : ℝ) from rfl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring]
      by_cases hMS : M R S = 0
      · rw [hMS, zero_mul, zero_mul]
      · obtain ⟨p, hm⟩ := refs_of_meanMatrix_ne_zero hMS
        have hle := hchild R p S hm
        by_cases he : e S + 1 = e R
        · rw [if_pos he, show e S = e R - 1 by omega]
        · have : (M ^ (e R - 1) *ᵥ d) S = 0 := by
            by_contra h; have := he_max S _ h; omega
          rw [if_neg he, this]
  refine ⟨L, ⟨fun R p => div_nonneg (mul_nonneg (mul_nonneg (hn R).le (hQ.1 R p))
    (add_nonneg (hA0 R p) (hB0 R p))) (hc R).le, fun R => ?_⟩, hlimL, fun R p => ?_⟩
  · simp only [L]
    rw [← Finset.sum_div]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hrow R, mul_div_assoc, div_self (hc R).ne', mul_one]
  · rw [exists_height_ge_iff_of_depth hchild hex p]
    have hpos : 0 < L R p ↔ 0 < A R p + B R p := by
      simp only [L]
      constructor
      · intro h
        by_contra hle
        have : A R p + B R p = 0 := le_antisymm (not_lt.1 hle) (add_nonneg (hA0 R p) (hB0 R p))
        rw [this, mul_zero, zero_div] at h
        exact lt_irrefl 0 h
      · intro h
        exact div_pos (mul_pos (mul_pos (hn R) (hQpos R p)) h) (hc R)
    rw [hpos]
    constructor
    · intro h
      by_cases h0 : e R = 0
      · exact Or.inl h0
      · right
        have hB' : B R p = 0 := if_neg h0
        rw [hB', add_zero] at h
        obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
        refine ⟨T, fun hm => hT (by simp [hm]), ?_⟩
        by_contra he
        exact hT (by rw [if_neg he, mul_zero])
    · rintro (h0 | ⟨T, hT, he⟩)
      · have : B R p = γ R p := if_pos h0
        rw [this]
        exact add_pos_of_nonneg_of_pos (hA0 R p) (hγ R p)
      · refine add_pos_of_pos_of_nonneg ?_ (hB0 R p)
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun S => (G.mult R p S : ℝ) *
          (if e S + 1 = e R then (M ^ e S *ᵥ d) S else 0))
          (fun S _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs; exacts [(hc S).le, le_rfl]))
          (Finset.mem_univ T))
        rw [if_pos he]
        exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)) (hc T)

end Limit

end Skeleton

end PricedGrammars
