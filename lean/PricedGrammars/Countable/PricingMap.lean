/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.WeightedHarmonicMean
public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Classical.Order.CountableProductFixedPoint

/-!
# The charged operator of a countable skeleton: operator facts

At a charge `γ` and shares `m`, the charged operator sends `x ∈ [0, ∞]^V` to
`Φ_m(x)(R) = (Σ_{p ∈ out(R)} m_p/γ_x(p))⁻¹`, the harmonic mean of the production charges `γ_x(p)`
through the productions of `R`, each term entering in proportion to its share. This module reads the
map as that mean (`ENNReal.weightedHarmonicMean`) and inherits its properties: monotone, concave at
unnormalised shares, homogeneous of degree one in the charge and the vector jointly, nondecreasing
in the charge, bounded by the term `γ_x(p)/m_p` of every production with a positive finite share,
continuous along decreasing sequences, and continuous along increasing sequences under the positive
rule floor (RF) or on finitely many rules at shares of finite share scale. In the network reading a
production is a resistor `γ_x(p)/m_p`, a rule the resistors of its productions in parallel, and the
pricing output the current split.

## Main results

* `CountableSkeleton.chargedPhiAtShares_apply_eq_weightedHarmonicMean` — the charged operator at a
  rule is the weighted harmonic mean of the production charges of its productions; no
  hypothesis.
* `CountableSkeleton.concaveOn_chargedPhiAtShares`,
  `CountableSkeleton.mul_chargedPhiAtShares_add_mul_le`,
  `CountableSkeleton.chargedPhiAtShares_smul_concave` — concavity on all of `[0, ∞]^V` (finite
  and infinite points), and concavity through `0`, at unnormalised shares.
* `CountableSkeleton.chargedPhiAtShares_smul` — homogeneity `Φ_{aγ}(a x) = a Φ_γ(x)` for
  `a > 0`; no hypothesis on the shares.
* `CountableSkeleton.chargedPhiAtShares_mono_charge` — nondecreasing in the charge; no
  hypothesis.
* `CountableSkeleton.chargedPhiAtShares_bounds` — `Φ_m(0)(R) ≤ Φ_m(x)(R) ≤ γ_x(p)/m_p` for every
  production `p` of `R`, at unnormalised shares.
* `CountableSkeleton.chargedPhiAtShares_iSup`,
  `CountableSkeleton.chargedLfp_eq_iSup_iterate` — under (RF), the charged operator commutes
  with suprema of increasing sequences and the least fixed point is the supremum of the iterates
  from `0`.
* `CountableSkeleton.chargedPhiAtShares_iSup_of_finite`,
  `CountableSkeleton.chargedLfp_eq_iSup_iterate_of_finite` — the same on finitely many
  rules at shares of finite share scale (every profile), with no (RF).
* `CountableSkeleton.chargedPhiAtShares_iInf` — the charged operator commutes with infima of
  decreasing sequences; no hypothesis.
* `CountableSkeleton.chargedPhiAtShares_apply_eq_inv_tsum_inv`,
  `CountableSkeleton.pricingOutput_eq_inv_div_tsum`,
  `CountableSkeleton.chargedPhiAtShares_top_apply` — the network reading: the parallel
  resistance of the `γ_x(p)/m_p`, the current split at a fixed point, and the map at `⊤` (the
  network cut open below the rule), where only the terminal productions conduct.

## Modeling decisions

* **The harmonic mean is the Classical object.** The charged operator at a rule is definitionally
  `ENNReal.weightedHarmonicMean (m R) (γ_x)`; every operator fact here is that mean's fact read
  through the affine map `x ↦ γ_x(p)`, which is affine in `[0, ∞]` because `ℝ≥0∞` is a semiring.
* **Concavity at every point.** In `[0, ∞]` the convex combination `c₁ x + c₂ y` with
  `c₁ + c₂ = 1` is defined at infinite points too, and the inequality holds there; concavity on
  the finite points is its restriction.
* **Unnormalised shares.** Hypotheses on shares are positivity and finiteness of every share
  (`CountableSkeleton.IsUnnormalizedShares`), which every share profile has; the continuity on
  finitely many rules asks a finite share scale at every rule, which every profile has.
* **Continuity from below needs a finite series somewhere.** Along an increasing sequence the map
  commutes with the supremum at a rule as soon as one series `Σ_p m_p/γ_{x_N}(p)` is finite
  (`CountableSkeleton.chargedPhiAtShares_iSup_apply_of_exists`) or the series at the supremum is
  infinite; (RF) gives the first at `N = 0`, and finitely many rules at finite share scale give one
  of the two.

## Scope

On infinitely many rules without (RF) the map need not commute with increasing suprema; an
example, not formalised here: one rule with productions `p_k → ⟨S_k⟩`, shares `2^{−k}`, charges
`4^{−k}`, and `x_n` equal to `1` on `S_0, …, S_n` and `0` elsewhere, where every `Φ(x_n)(R)` is `0`
and the map at the supremum is positive. Whether the least fixed point is still the supremum of the
iterates from `0` there is not decided here.
The network reading is the algebra of the parallel and series laws at one rule; the identification
of the iterates with an unfolded network is not formalised. No fixed point is studied here beyond
the iterates from `0`.

## Tags

countable skeleton, charged operator, weighted harmonic mean, concavity, homogeneity, continuity,
Kleene iteration, parallel resistance, current split
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The charged operator as a weighted harmonic mean -/

/-- **The charged operator at a rule is a harmonic mean**: `Φ_m(x)(R)` is the harmonic mean of the
production charges `γ_x(p)` through the productions of `R`, each term in proportion to its share. -/
theorem chargedPhiAtShares_apply_eq_weightedHarmonicMean (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m x R =
      ENNReal.weightedHarmonicMean (m R) fun p => G.prodCharge γ x p :=
  rfl

/-- The production charge is affine along convex combinations:
`γ_{c₁x + c₂y}(p) = c₁ γ_x(p) + c₂ γ_y(p)` when `c₁ + c₂ = 1`. -/
theorem prodCharge_add_smul (γ : ∀ R, G.Production R → ℝ≥0) {c₁ c₂ : ℝ≥0∞} (hc : c₁ + c₂ = 1)
    (x y : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    G.prodCharge γ (c₁ • x + c₂ • y) p = c₁ * G.prodCharge γ x p + c₂ * G.prodCharge γ y p := by
  simp only [prodCharge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← add_mul, hc, one_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- **Concavity of the charged operator**, at every pair of points of `[0, ∞]^V`: for `c₁ + c₂ = 1`,
`c₁ Φ_m(x) + c₂ Φ_m(y) ≤ Φ_m(c₁ x + c₂ y)`, at unnormalised shares. -/
theorem mul_chargedPhiAtShares_add_mul_le (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {c₁ c₂ : ℝ≥0∞}
    (hc : c₁ + c₂ = 1) (x y : V → ℝ≥0∞) :
    c₁ • G.chargedPhiAtShares γ m x + c₂ • G.chargedPhiAtShares γ m y ≤
      G.chargedPhiAtShares γ m (c₁ • x + c₂ • y) := by
  intro R
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    chargedPhiAtShares_apply_eq_weightedHarmonicMean]
  have h : (fun p : G.Production R => G.prodCharge γ (c₁ • x + c₂ • y) p) =
      c₁ • (fun p : G.Production R => G.prodCharge γ x p) +
        c₂ • fun p : G.Production R => G.prodCharge γ y p := by
    funext p
    simp only [prodCharge_add_smul γ hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact ENNReal.mul_weightedHarmonicMean_add_mul_le (fun p h => absurd h (hm R p).1.ne')
    (fun p h => absurd h (hm R p).2) (fun p h => absurd h (hm R p).1.ne')
    (fun p h => absurd h (hm R p).2) c₁ c₂

/-- **The charged operator is concave** on `[0, ∞]^V` (over the scalars `[0, ∞]`), at unnormalised
shares. -/
theorem concaveOn_chargedPhiAtShares (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) :
    ConcaveOn ℝ≥0∞ Set.univ (G.chargedPhiAtShares γ m) :=
  ⟨convex_univ, fun x _ y _ _ _ _ _ hc => mul_chargedPhiAtShares_add_mul_le γ hm hc x y⟩

/-- **Concavity through `0`**: `a Φ_m(x) + (1 − a) Φ_m(0) ≤ Φ_m(a x)` for `a ≤ 1`, at
unnormalised shares. -/
theorem chargedPhiAtShares_smul_concave (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {a : ℝ≥0∞} (ha : a ≤ 1)
    (x : V → ℝ≥0∞) :
    a • G.chargedPhiAtShares γ m x + (1 - a) • G.chargedPhiAtShares γ m 0 ≤
      G.chargedPhiAtShares γ m (a • x) := by
  have h := mul_chargedPhiAtShares_add_mul_le γ hm (add_tsub_cancel_of_le ha) x 0
  rwa [smul_zero, add_zero] at h

/-- **Homogeneity**: scaling the charge and the vector by `a > 0` scales the charged operator by
`a`, `Φ_{aγ,m}(a x) = a Φ_{γ,m}(x)`. -/
theorem chargedPhiAtShares_smul (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares (a • γ) m ((a : ℝ≥0∞) • x) =
      (a : ℝ≥0∞) • G.chargedPhiAtShares γ m x := by
  funext R
  simp only [Pi.smul_apply, smul_eq_mul, chargedPhiAtShares_apply_eq_weightedHarmonicMean]
  have h : (fun p : G.Production R => G.prodCharge (a • γ) ((a : ℝ≥0∞) • x) p) =
      (a : ℝ≥0∞) • fun p : G.Production R => G.prodCharge γ x p := by
    funext p
    simp only [prodCharge, Pi.smul_apply, smul_eq_mul, ENNReal.coe_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [h, ENNReal.weightedHarmonicMean_smul_right (ENNReal.coe_ne_zero.mpr ha.ne')
    ENNReal.coe_ne_top]

/-- **Nondecreasing in the charge**: `γ ≤ γ'` gives `Φ_{γ,m} ≤ Φ_{γ',m}` at every vector. -/
theorem chargedPhiAtShares_mono_charge {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (hγ : ∀ R p, γ R p ≤ γ' R p) (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m x ≤ G.chargedPhiAtShares γ' m x := fun R =>
  ENNReal.monotone_weightedHarmonicMean _ fun p =>
    add_le_add (ENNReal.coe_le_coe.mpr (hγ R p)) le_rfl

/-! ### The bound by each production's term -/

/-- **The bound by a production's term**: `Φ_m(x)(R) ≤ γ_x(p)/m_p` at a production `p` of `R`
with a positive finite share. -/
theorem chargedPhiAtShares_apply_le_prodCharge_div (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (x : V → ℝ≥0∞) {R : V} {p : G.Production R}
    (hm0 : m R p ≠ 0) (hmt : m R p ≠ ⊤) :
    G.chargedPhiAtShares γ m x R ≤ G.prodCharge γ x p / m R p :=
  ENNReal.weightedHarmonicMean_le_div p (fun h => absurd h hm0) fun h => absurd h hmt

/-- **The operator bounds**: at unnormalised shares, `Φ_m(0)(R) ≤ Φ_m(x)(R) ≤ γ_x(p)/m_p` for
every vector `x` and every production `p` of `R`; the lower end is the rule floor. -/
theorem chargedPhiAtShares_bounds (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m 0 R ≤ G.chargedPhiAtShares γ m x R ∧
      ∀ p, G.chargedPhiAtShares γ m x R ≤ G.prodCharge γ x p / m R p :=
  ⟨(G.chargedPhiAtShares γ m).monotone (zero_le : 0 ≤ x) R, fun p =>
    chargedPhiAtShares_apply_le_prodCharge_div γ x (hm R p).1.ne' (hm R p).2⟩

/-! ### Continuity along monotone sequences -/

/-- The production charge commutes with suprema of increasing sequences. -/
theorem prodCharge_iSup (γ : ∀ R, G.Production R → ℝ≥0) {x : ℕ → V → ℝ≥0∞} (hx : Monotone x)
    {R : V} (p : G.Production R) :
    G.prodCharge γ (⨆ n, x n) p = ⨆ n, G.prodCharge γ (x n) p := by
  simp only [prodCharge, iSup_apply, ENNReal.mul_iSup]
  rw [ENNReal.finsetSum_iSup_of_monotone fun S _ _ hnk => by gcongr; exact hx hnk S,
    ENNReal.add_iSup]

/-- The charged operator commutes with the supremum of an increasing sequence at a rule where the
series `Σ_p m_p/γ_{x_N}(p)` is finite for some `N`. -/
theorem chargedPhiAtShares_iSup_apply_of_exists (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : ℕ → V → ℝ≥0∞} (hx : Monotone x) {R : V}
    (h : ∃ N, ∑' p, m R p / G.prodCharge γ (x N) p ≠ ⊤) :
    G.chargedPhiAtShares γ m (⨆ n, x n) R = ⨆ n, G.chargedPhiAtShares γ m (x n) R := by
  obtain ⟨N, hN⟩ := h
  have hy : Monotone fun k => x (k + N) := fun _ _ hkl => hx (Nat.add_le_add_right hkl N)
  have hsup : (fun p : G.Production R => G.prodCharge γ (⨆ n, x n) p) =
      ⨆ k, fun p : G.Production R => G.prodCharge γ (x (k + N)) p := by
    funext p
    rw [iSup_apply, ← hx.iSup_nat_add N, prodCharge_iSup γ hy p]
  rw [chargedPhiAtShares_apply_eq_weightedHarmonicMean, hsup,
    ENNReal.weightedHarmonicMean_iSup (fun _ _ hkl p => prodCharge_mono γ (hy hkl) p)
      (by simpa using hN)]
  exact ((G.chargedPhiAtShares γ m).monotone.comp hx |>.apply₂ R |>.iSup_nat_add N)

/-- The charged operator commutes with the supremum of any sequence of vectors at a rule where the
series at the supremum is infinite: both sides are `0`. -/
theorem chargedPhiAtShares_iSup_apply_of_tsum_eq_top (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : ℕ → V → ℝ≥0∞} {R : V}
    (h : ∑' p, m R p / G.prodCharge γ (⨆ n, x n) p = ⊤) :
    G.chargedPhiAtShares γ m (⨆ n, x n) R = ⨆ n, G.chargedPhiAtShares γ m (x n) R := by
  have h0 : ∀ n, G.chargedPhiAtShares γ m (x n) R = 0 := fun n =>
    le_antisymm (by
      rw [← ENNReal.inv_top, ← h]
      exact (G.chargedPhiAtShares γ m).monotone (le_iSup x n) R) bot_le
  rw [chargedPhiAtShares_apply, h, ENNReal.inv_top]
  simp only [h0, iSup_const]

/-- **Continuity from below under the positive rule floor (RF)**: the charged operator commutes with
suprema of increasing sequences. -/
theorem chargedPhiAtShares_iSup {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hRF : G.HasPositiveRuleFloor γ m) {x : ℕ → V → ℝ≥0∞}
    (hx : Monotone x) :
    G.chargedPhiAtShares γ m (⨆ n, x n) = ⨆ n, G.chargedPhiAtShares γ m (x n) := by
  funext R
  rw [iSup_apply]
  refine chargedPhiAtShares_iSup_apply_of_exists γ m hx ⟨0, ne_top_of_le_ne_top (hRF R) ?_⟩
  exact ENNReal.tsum_le_tsum fun p => ENNReal.div_le_div_left (le_prodCharge γ _ p) _

/-- The iterates of the charged operator from `0` increase. -/
theorem monotone_iterate_zero (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    Monotone fun n => (G.chargedPhiAtShares γ m)^[n] 0 :=
  (G.chargedPhiAtShares γ m).monotone.monotone_iterate_of_le_map (zero_le)

/-- **Under the positive rule floor (RF) the least fixed point is the supremum of the iterates from
`0`**: `Γ̄_m = ⨆ n, Φ_m^n(0)`. -/
theorem chargedLfp_eq_iSup_iterate {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hRF : G.HasPositiveRuleFloor γ m) :
    G.chargedLfp γ m = ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 :=
  OrderHom.lfp_eq_iSup_iterate _ fun _ hx => chargedPhiAtShares_iSup hRF hx

/-- On finitely many rules, at a rule of finite share scale, a series `Σ_p m_p/γ_x(p)` finite at the
supremum of an increasing sequence is finite at some term of the sequence. -/
theorem exists_tsum_ne_top_of_finite [Finite V] (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} {R : V} (hm : G.shareScale m R ≠ ⊤) {x : ℕ → V → ℝ≥0∞}
    (hx : Monotone x) (h : ∑' p, m R p / G.prodCharge γ (⨆ n, x n) p ≠ ⊤) :
    ∃ N, ∑' p, m R p / G.prodCharge γ (x N) p ≠ ⊤ := by
  classical
  have := Fintype.ofFinite V
  have hpos : ∀ S, ∃ n, 0 < (⨆ n, x n) S → 0 < x n S := fun S => by
    by_cases hS : 0 < (⨆ n, x n) S
    · rw [iSup_apply] at hS
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hS
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose Nf hNf using hpos
  set N := Finset.univ.sup Nf
  have hN : ∀ S, 0 < (⨆ n, x n) S → 0 < x N S := fun S hS =>
    (hNf S hS).trans_le (hx (Finset.le_sup (Finset.mem_univ S)) S)
  set s := Finset.univ.filter fun S => x N S ≠ 0
  refine ⟨N, ne_top_of_le_ne_top (b := ∑' p, m R p / G.prodCharge γ (⨆ n, x n) p +
    ∑ S ∈ s, ∑' p, m R p / x N S) ?_ ?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨h, ENNReal.sum_ne_top.mpr fun S hS => ?_⟩
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hm (ENNReal.inv_ne_top.mpr (Finset.mem_filter.mp hS).2)
  · rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hex : ∃ S, G.mult R p S ≠ 0 ∧ x N S ≠ 0
    · obtain ⟨S, hS, hxS⟩ := hex
      refine le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun S => m R p / x N S)
        (fun _ _ => zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hxS⟩)))
      refine ENNReal.div_le_div_left ?_ _
      calc x N S ≤ (G.mult R p S : ℝ≥0∞) * x N S :=
            le_mul_of_one_le_left (zero_le) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS)
        _ ≤ ∑ T ∈ (G.mult R p).support, (G.mult R p T : ℝ≥0∞) * x N T :=
            Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ≥0∞) * x N T)
              (fun _ _ => zero_le) (Finsupp.mem_support_iff.mpr hS)
        _ ≤ G.prodCharge γ (x N) p := le_add_self
    · push Not at hex
      refine le_self_add.trans_eq' ?_
      congr 1
      simp only [prodCharge]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      have h0 := hex S (Finsupp.mem_support_iff.mp hS)
      have h1 : (⨆ n, x n) S = 0 := by
        by_contra hne
        exact (hN S (pos_iff_ne_zero.mpr hne)).ne' h0
      rw [h0, h1]

/-- **Continuity from below on finitely many rules**: at shares of finite share scale at every rule,
the charged operator commutes with suprema of increasing sequences, with no positive rule floor
(RF). -/
theorem chargedPhiAtShares_iSup_of_finite [Finite V] (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R, G.shareScale m R ≠ ⊤) {x : ℕ → V → ℝ≥0∞}
    (hx : Monotone x) :
    G.chargedPhiAtShares γ m (⨆ n, x n) = ⨆ n, G.chargedPhiAtShares γ m (x n) := by
  funext R
  rw [iSup_apply]
  by_cases h : ∑' p, m R p / G.prodCharge γ (⨆ n, x n) p = ⊤
  · exact chargedPhiAtShares_iSup_apply_of_tsum_eq_top γ m h
  · exact chargedPhiAtShares_iSup_apply_of_exists γ m hx
      (exists_tsum_ne_top_of_finite γ (hm R) hx h)

/-- **On finitely many rules the least fixed point is the supremum of the iterates from `0`**, at
shares of finite share scale at every rule (every profile), with no positive rule floor (RF). -/
theorem chargedLfp_eq_iSup_iterate_of_finite [Finite V]
    (γ : ∀ R, G.Production R → ℝ≥0) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : ∀ R, G.shareScale m R ≠ ⊤) :
    G.chargedLfp γ m = ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 :=
  OrderHom.lfp_eq_iSup_iterate _ fun _ hx => chargedPhiAtShares_iSup_of_finite γ hm hx

/-- The production charge commutes with infima of decreasing sequences. -/
theorem prodCharge_iInf (γ : ∀ R, G.Production R → ℝ≥0) {x : ℕ → V → ℝ≥0∞}
    (hx : Antitone x) {R : V} (p : G.Production R) :
    G.prodCharge γ (⨅ n, x n) p = ⨅ n, G.prodCharge γ (x n) p := by
  classical
  have key : ∀ s : Finset V, ∑ S ∈ s, (G.mult R p S : ℝ≥0∞) * (⨅ n, x n) S =
      ⨅ n, ∑ S ∈ s, (G.mult R p S : ℝ≥0∞) * x n S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [ih, iInf_apply, ENNReal.mul_iInf fun h => absurd h (ENNReal.natCast_ne_top _),
        ENNReal.iInf_add_iInf]
      intro i j
      refine ⟨max i j, add_le_add ?_ ?_⟩
      · exact mul_le_mul_right (hx (le_max_left i j) a) _
      · exact Finset.sum_le_sum fun S _ => mul_le_mul_right (hx (le_max_right i j) S) _
  simp only [prodCharge, key]
  rw [← ENNReal.add_iInf]

/-- **Continuity from above**: the charged operator commutes with infima of decreasing sequences, at
every charge and all shares. -/
theorem chargedPhiAtShares_iInf (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : ℕ → V → ℝ≥0∞} (hx : Antitone x) :
    G.chargedPhiAtShares γ m (⨅ n, x n) = ⨅ n, G.chargedPhiAtShares γ m (x n) := by
  funext R
  have h : (fun p : G.Production R => G.prodCharge γ (⨅ n, x n) p) =
      ⨅ n, fun p : G.Production R => G.prodCharge γ (x n) p := by
    funext p
    rw [iInf_apply, prodCharge_iInf γ hx p]
  rw [iInf_apply, chargedPhiAtShares_apply_eq_weightedHarmonicMean, h,
    ENNReal.weightedHarmonicMean_iInf fun _ _ hnk p => prodCharge_mono γ (hx hnk) p]
  rfl

/-! ### The network reading -/

/-- **Parallel resistances**: with the resistance `γ_x(p)/m_p` of each production, at
unnormalised shares, `Φ_m(x)(R)` is the resistance of the productions of `R` in parallel. -/
theorem chargedPhiAtShares_apply_eq_inv_tsum_inv (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m x R = (∑' p, (G.prodCharge γ x p / m R p)⁻¹)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun p => ?_
  rw [ENNReal.inv_div (Or.inl (hm R p).2) (Or.inl (hm R p).1.ne')]

/-- **The current split**: at unnormalised shares and a vector fixed by the charged operator at `R`,
the pricing output of a production is its conductance `(γ_x(p)/m_p)⁻¹` over the total
conductance of the productions of `R`. -/
theorem pricingOutput_eq_inv_div_tsum {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (p : G.Production R) :
    G.pricingOutput γ m x R p =
      (G.prodCharge γ x p / m R p)⁻¹ / ∑' q, (G.prodCharge γ x q / m R q)⁻¹ := by
  rw [← inv_inv (∑' q, (G.prodCharge γ x q / m R q)⁻¹),
    ← chargedPhiAtShares_apply_eq_inv_tsum_inv γ hm, hfix,
    ENNReal.inv_div (Or.inl (hm R p).2) (Or.inl (hm R p).1.ne'), pricingOutput_apply,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_right_comm]

/-- The production charge of a production that references some rule is `⊤` at the vector `⊤`. -/
theorem prodCharge_top_of_not_isTerminal (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    {p : G.Production R} (hp : ¬ G.IsTerminal p) : G.prodCharge γ ⊤ p = ⊤ := by
  obtain ⟨S, hS⟩ := Finsupp.ne_iff.mp hp
  refine top_le_iff.mp (le_add_left ?_)
  calc (⊤ : ℝ≥0∞) = (G.mult R p S : ℝ≥0∞) * (⊤ : V → ℝ≥0∞) S :=
        (ENNReal.mul_top (by exact_mod_cast hS)).symm
    _ ≤ ∑ T ∈ (G.mult R p).support, (G.mult R p T : ℝ≥0∞) * (⊤ : V → ℝ≥0∞) T :=
        Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ≥0∞) * (⊤ : V → ℝ≥0∞) T)
          (fun _ _ => zero_le) (Finsupp.mem_support_iff.mpr hS)

open Classical in
/-- **The network cut open**: at the vector `⊤` only the terminal productions conduct,
`Φ_m(⊤)(R) = (Σ_{p terminal} m_p/γ(p))⁻¹`. -/
theorem chargedPhiAtShares_top_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m ⊤ R =
      (∑' p, if G.IsTerminal p then m R p / (γ R p : ℝ≥0∞) else 0)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · have h0 : G.mult R p = 0 := hp
    simp [prodCharge, h0]
  · rw [prodCharge_top_of_not_isTerminal γ hp, ENNReal.div_top]

end CountableSkeleton

end PricedGrammars

end
