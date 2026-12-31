/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CertificateFloor
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# The certificate is a finite computation, safe under rounding

The certificate `WideningGrid.flooredCertExponent` reads a family of strata `S n β` on the finite
grid `WideningGrid.gridTuples g x`. This file shows that the reading is a finite computation and
that an evaluation of it rounded to the safe side throughout is itself a certificate.

## Main results

* `WideningGrid.flooredCertExponent_congr_of_read` — at a horizon `x`, the certificate reads the
  strata only at sizes `1 ≤ n ≤ ⌊ln x / aMin x⌋` and orders `j / K x` with `1 ≤ j ≤ K x (K x + 1)`;
  two strata families agreeing there give the same certificate (every horizon, any families).
* `WideningGrid.card_gridTuples_le` — the grid has at most
  `⌊ln x / aMin x⌋ · K⁶ · (⌊(aMax x − aMin x) K⌋ + 1)` tuples, `K = K x`, at every horizon.
* `Skeleton.le_strataSum_of_roundedDown`, `Skeleton.strataSum_le_of_roundedUp` — an
  array filled by the stratum recursion up to a size `N`, from lower (upper) bounds on the row
  powers and with every entry at most (at least) the recursion applied to the array, lies below
  (above) the stratum sums up to size `N`; nonnegative rows on a skeleton, any real order; the
  lower array is `0` at size `0`.
* `Skeleton.strataSum_pos_of_pos` — a stratum sum that is positive at one order `β > 0` is positive
  at every real order.
* `WideningGrid.qualifies_and_le_value_of_bounds` — numbers `0 < ℓ ≤ S_n(β)`, `μ₊ ≥ S_n(β − u)`,
  `μ₋ ≥ S_n(β + u′)` (`μ± ≥ 0`, `S_n(β)` finite) and error bounds `e±` with `e₊ + e₋ < 1` make a
  tuple with `e^{(a+δ)n} ≤ x`, `x > 1`, qualify, with value at least every `v` with
  `x^v ≤ (1 − e₊ − e₋) ℓ e^{β(a−δ)n}`.
* `CertificateRounding.le_flooredCertExponent_of_bounds` — at the rows of a priced law
  on a skeleton, such a rounded tuple reading gives `v ≤` the certificate and
  `x^v ≤ ν(x)`; that `μ± ≥ 0` is not asked, since it follows from `ℓ > 0`.
* `CertificateRounding.le_flooredCertExponent_of_bracket` — the same from arrays filled by the
  rounded recursion out of entrywise row bounds `P̲ ≤ Q ≤ P̄`.

## Modeling decisions

* A "rounded down" array is encoded by its one defining inequality per entry
  `L R n ≤ Σ_p ρ(p|R) · Σ_{profiles} Π_i L(T_i, n_i)`: a sum or product rounded down is at most
  the exact one, so every rounding scheme of that direction satisfies it. Rounded up dually.
  The profile sum is the one of `SelfLoopCensus.strataSum_root_split`.
* The certificate is `0` or the value of a qualifying grid tuple; that reading is another module's
  lemma (`WideningGrid.flooredCertExponent_eq_zero_or_eq_value` of `CertificateFloor`).
* The row powers `ρ` are arbitrary bounds on `Q(p|R)^β` in `[0, ∞]`; in the bracket theorem they
  are bounds on the powers of the row bounds `P̲`, `P̄`, which are read only, never drawn from.
  `P̲` need not be nonnegative and `P̄` need not be at most `1`.
* The upper arrays' size-`0` entries are unconstrained: on a skeleton the stratum
  sums vanish at size `0`.
* The error bounds `e± ≥ … / ℓ` are stated multiplied out by `ℓ > 0`.

## Scope

* The rounding theorems need nonnegative rows; the arrays are compared with the stratum sums only
  up to the size `N` they are filled to.
* The counting conclusion `x^v ≤ ν(x)` is proved only at the rows of a priced law
  (`Skeleton.IsDrawnRows`), the hypothesis of
  `CertificateFloor.rpow_flooredCertExponent_le_countingFunction`.
* The tuple-count bound is an upper bound, not the exact count.
* `WideningGrid.qualifies_and_le_value_of_bounds` is about any family of strata and asks `μ± ≥ 0`;
  at the stratum sums of a grammar the two inequalities follow from `ℓ > 0`
  (`Skeleton.strataSum_pos_of_pos`).
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace WideningGrid

/-! ### What the certificate reads -/

/-- **The certificate is a finite computation.** At a horizon `x`, two strata families that agree
at every size `1 ≤ n ≤ ⌊ln x / aMin x⌋` and every order `j / K x` with `1 ≤ j ≤ K x (K x + 1)`
give the same certificate. -/
theorem flooredCertExponent_congr_of_read (g : WideningGrid) (S S' : ℕ → ℝ → ℝ≥0∞) (x : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊Real.log x / g.aMin x⌋₊ → ∀ j : ℕ, 1 ≤ j →
      j ≤ g.K x * (g.K x + 1) → S n ((j : ℝ) / g.K x) = S' n ((j : ℝ) / g.K x)) :
    flooredCertExponent g S x = flooredCertExponent g S' x := by
  have key : ∀ t ∈ g.gridTuples x,
      Qualifies S x t = Qualifies S' x t ∧ value S x t = value S' x t := by
    intro t ht
    obtain ⟨hx, ⟨hn1, hn2⟩, -, ⟨hβ, hβ1⟩, ⟨hu, huβ⟩, ⟨hu', hu'K⟩, -, -, ⟨k, hk⟩, ⟨k₁, hk₁⟩,
      ⟨k₂, hk₂⟩, -⟩ := mem_gridTuples_iff.1 ht
    have hK := g.one_le_K x hx
    have hnN : t.n ≤ ⌊Real.log x / g.aMin x⌋₊ := Nat.le_floor hn2
    have read : ∀ r, OnLattice (g.K x) r → 0 < r → r ≤ g.K x + 1 → S t.n r = S' t.n r := by
      intro r hr h0 h1
      obtain ⟨j, hj1, hj2, rfl⟩ := exists_nat_eq_div_of_onLattice hK hr h0 h1
      exact h t.n hn1 hnN j hj1 hj2
    have hK1 : (1 : ℝ) ≤ g.K x := by exact_mod_cast hK
    have e1 := read (t.β - t.u) ⟨k - k₁, by rw [hk, hk₁]; push_cast; ring⟩ (by linarith)
      (by linarith)
    have e2 := read t.β ⟨k, hk⟩ hβ (by linarith)
    have e3 := read (t.β + t.u') ⟨k + k₂, by rw [hk, hk₂]; push_cast; ring⟩ (by linarith)
      (by linarith)
    constructor <;> simp only [Qualifies, value, epsPlus, epsMinus, e1, e2, e3]
  have hqual : qualifying g S x = qualifying g S' x := by
    ext t
    simp only [mem_qualifying_iff]
    exact ⟨fun ⟨ht, hq⟩ => ⟨ht, (key t ht).1 ▸ hq⟩, fun ⟨ht, hq⟩ => ⟨ht, (key t ht).1 ▸ hq⟩⟩
  rw [flooredCertExponent_eq, flooredCertExponent_eq, certExponent, certExponent]
  congr 1
  by_cases hne : (qualifying g S x).Nonempty
  · rw [dif_pos hne, dif_pos (hqual ▸ hne)]
    exact Finset.sup'_congr hne hqual fun t ht => (key t (mem_qualifying_iff.1 ht).1).2
  · rw [dif_neg hne, dif_neg (hqual ▸ hne)]

/-! ### The tuple count and the maximum -/

/-- **The tuple count.** At every horizon `x`, the grid has at most
`⌊ln x / aMin x⌋ · K⁶ · (⌊(aMax x − aMin x) K⌋ + 1)` tuples, `K = K x`. -/
theorem card_gridTuples_le (g : WideningGrid) (x : ℝ) :
    (g.gridTuples x).card ≤
      ⌊Real.log x / g.aMin x⌋₊ * g.K x ^ 6 * (⌊(g.aMax x - g.aMin x) * g.K x⌋₊ + 1) := by
  unfold gridTuples
  split_ifs with hx
  · rw [Finset.card_map]
    calc _ ≤ ((Finset.Icc 1 ⌊Real.log x / g.aMin x⌋₊) ×ˢ (lattice (g.K x) 0 1).filter (0 < ·) ×ˢ
          (lattice (g.K x) 0 1).filter (0 < ·) ×ˢ (lattice (g.K x) 0 (g.K x)).filter (0 < ·) ×ˢ
          lattice (g.K x) (g.aMin x) (g.aMax x) ×ˢ
          (lattice (g.K x) 0 (g.K x)).filter (0 < ·)).card := by
          refine Finset.card_le_card fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨hp.1.1, ⟨hp.1.2.1, hp.2.1⟩, ⟨hp.1.2.2.1, hp.2.2.1⟩, ⟨hp.1.2.2.2.1, hp.2.2.2.2.1⟩,
            hp.1.2.2.2.2.1, ⟨hp.1.2.2.2.2.2, hp.2.2.2.2.2⟩⟩
      _ ≤ ⌊Real.log x / g.aMin x⌋₊ * (1 * g.K x * (1 * g.K x * (g.K x * g.K x *
          ((⌊(g.aMax x - g.aMin x) * g.K x⌋₊ + 1) * (g.K x * g.K x))))) := by
          have hb : ((lattice (g.K x) 0 1).filter (0 < ·)).card ≤ 1 * g.K x := by
            simpa using card_filter_pos_lattice_le (g.K x) 1
          simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
          gcongr
          · exact card_filter_pos_lattice_le _ _
          · exact card_lattice_le _ _ _
          · exact card_filter_pos_lattice_le _ _
      _ = _ := by ring
  · simp

/-! ### A rounded tuple reading -/

/-- **A tuple read from safe-side bounds qualifies.** Let `0 < ℓ ≤ S_n(β)` with `S_n(β)` finite,
`S_n(β − u) ≤ μ₊` and `S_n(β + u′) ≤ μ₋` with `μ± ≥ 0`, and let `e±` bound the error terms read
from these numbers, with `e₊ + e₋ < 1` and `e^{(a+δ)n} ≤ x`, `x > 1`. Then the tuple qualifies
for `S`, and every `v` with `x^v ≤ (1 − e₊ − e₋) ℓ e^{β(a−δ)n}` is at most its value. -/
theorem qualifies_and_le_value_of_bounds {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} {t : Tuple} (hx : 1 < x)
    {ℓ μp μm ep em v : ℝ} (hℓ : 0 < ℓ) (hμp0 : 0 ≤ μp) (hμm0 : 0 ≤ μm)
    (hSβ : S t.n t.β ≠ ⊤) (hℓS : ENNReal.ofReal ℓ ≤ S t.n t.β)
    (hμp : S t.n (t.β - t.u) ≤ ENNReal.ofReal μp)
    (hμm : S t.n (t.β + t.u') ≤ ENNReal.ofReal μm)
    (hep : Real.exp (-(t.u * (t.a + t.δ) * t.n)) * μp ≤ ep * ℓ)
    (hem : Real.exp (t.u' * (t.a - t.δ) * t.n) * μm ≤ em * ℓ) (hsum : ep + em < 1)
    (hwin : Real.exp ((t.a + t.δ) * t.n) ≤ x)
    (hv : x ^ v ≤ (1 - ep - em) * ℓ * Real.exp (t.β * (t.a - t.δ) * t.n)) :
    Qualifies S x t ∧ v ≤ value S x t := by
  have hA : ℓ ≤ (S t.n t.β).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hSβ]
    exact hℓS
  have hApos : 0 < (S t.n t.β).toReal := hℓ.trans_le hA
  have hBp : (S t.n (t.β - t.u)).toReal ≤ μp := ENNReal.toReal_le_of_le_ofReal hμp0 hμp
  have hBm : (S t.n (t.β + t.u')).toReal ≤ μm := ENNReal.toReal_le_of_le_ofReal hμm0 hμm
  have hP : epsPlus S t ≤ ep := by
    unfold epsPlus
    calc _ ≤ Real.exp (-(t.u * (t.a + t.δ) * t.n)) * μp / ℓ :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le hμp0)
            (mul_le_mul_of_nonneg_left hBp (Real.exp_pos _).le) hℓ hA
      _ ≤ ep := by rwa [div_le_iff₀ hℓ]
  have hM : epsMinus S t ≤ em := by
    unfold epsMinus
    calc _ ≤ Real.exp (t.u' * (t.a - t.δ) * t.n) * μm / ℓ :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le hμm0)
            (mul_le_mul_of_nonneg_left hBm (Real.exp_pos _).le) hℓ hA
      _ ≤ em := by rwa [div_le_iff₀ hℓ]
  refine ⟨⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμp,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμm, hApos, hwin, by linarith⟩, ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hxv : 0 < x ^ v := Real.rpow_pos_of_pos (by linarith) v
  have hle : x ^ v ≤ (1 - epsPlus S t - epsMinus S t) * (S t.n t.β).toReal *
      Real.exp (t.β * (t.a - t.δ) * t.n) :=
    hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hA hℓ.le (by linarith))
      (Real.exp_pos _).le)
  unfold value
  rw [le_div_iff₀ hlogx, ← Real.log_rpow (by linarith)]
  exact Real.log_le_log hxv hle

end WideningGrid

/-! ### Arrays rounded down and up -/

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **An array rounded down lies below the stratum sums.** On a skeleton, with
nonnegative rows and any real order `β`: an array `L`, `0` at size `0`, each of whose entries up to
a size `N` is at most the stratum recursion applied to the array with row powers `ρ ≤ Q^β`, lies
below the stratum sums at every rule and every size up to `N`. -/
theorem le_strataSum_of_roundedDown (G : Skeleton V) (Q : G.ProdFun)
    (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (N : ℕ)
    (L : V → ℕ → ℝ≥0∞) (ρ : (R : V) → G.Production R → ℝ≥0∞)
    (hρ : ∀ (R : V) (p : G.Production R), ρ R p ≤ ENNReal.ofReal (Q R p) ^ β)
    (h0 : ∀ R, L R 0 = 0)
    (hrec : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ N →
      L R n ≤ ∑ p : G.Production R, ρ R p *
        ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
          ∏ i, L i.1 (f.val i)) :
    ∀ (R : V) (n : ℕ), n ≤ N → L R n ≤ G.strataSum Q R n β := by
  intro R n
  induction n using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [h0]
      exact zero_le
    · refine (hrec R n hpos hn).trans ?_
      rw [SelfLoopCensus.strataSum_root_split Q hQ β hpos]
      refine Finset.sum_le_sum fun p _ => mul_le_mul' (hρ R p)
        (ENNReal.tsum_le_tsum fun f => Finset.prod_le_prod' fun i _ => ?_)
      have hfi : f.val i ≤ n - 1 := by
        have := Finset.single_le_sum (f := f.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rwa [f.2] at this
      exact ih (f.val i) (by omega) i.1 (by omega)

/-- **An array rounded up lies above the stratum sums.** On a skeleton, with
nonnegative rows and any real order `β`: an array `U` each of whose entries at sizes `1` to `N` is
at least the stratum recursion applied to the array with row powers `ρ ≥ Q^β` lies above the stratum
sums at every rule and every size up to `N` (its size-`0` entries are unconstrained). -/
theorem strataSum_le_of_roundedUp (G : Skeleton V) (Q : G.ProdFun)
    (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (N : ℕ)
    (U : V → ℕ → ℝ≥0∞) (ρ : (R : V) → G.Production R → ℝ≥0∞)
    (hρ : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Q R p) ^ β ≤ ρ R p)
    (hrec : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ N →
      ∑ p : G.Production R, ρ R p *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, U i.1 (f.val i) ≤ U R n) :
    ∀ (R : V) (n : ℕ), n ≤ N → G.strataSum Q R n β ≤ U R n := by
  intro R n
  induction n using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [G.strataSum_zero Q β]
      exact zero_le
    · refine le_trans ?_ (hrec R n hpos hn)
      rw [SelfLoopCensus.strataSum_root_split Q hQ β hpos]
      refine Finset.sum_le_sum fun p _ => mul_le_mul' (hρ R p)
        (ENNReal.tsum_le_tsum fun f => Finset.prod_le_prod' fun i _ => ?_)
      have hfi : f.val i ≤ n - 1 := by
        have := Finset.single_le_sum (f := f.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rwa [f.2] at this
      exact ih (f.val i) (by omega) i.1 (by omega)

/-- **A stratum sum positive at one positive order is positive at every order**: some derivation of
the size then has positive mass, and a positive mass has a positive power at every real order. -/
theorem strataSum_pos_of_pos {G : Skeleton V} {Q : G.ProdFun} {s : V} {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (h : 0 < G.strataSum Q s n β) (β' : ℝ) : 0 < G.strataSum Q s n β' := by
  rw [strataSum_eq] at h
  obtain ⟨τ, hτ⟩ := not_forall.mp fun hc => h.ne' (ENNReal.tsum_eq_zero.mpr hc)
  by_cases hn : DerivationLaw.nodeCount τ = n
  · rw [if_pos hn] at hτ
    have hpos : 0 < τ.prob Q := by
      by_contra hc
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hc), ENNReal.zero_rpow_of_pos hβ] at hτ
      exact hτ rfl
    rw [strataSum_eq]
    refine (ENNReal.rpow_pos (p := β') (ENNReal.ofReal_pos.2 hpos)
      ENNReal.ofReal_ne_top).trans_le
      (le_trans (le_of_eq ?_) (ENNReal.le_tsum τ))
    rw [if_pos hn]
  · exact absurd (if_neg hn) hτ

end Skeleton

/-! ### Rounded readings are certificates -/

namespace CertificateRounding

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **A rounded tuple reading is a certificate.** At the rows of a priced law on a
skeleton: given at a grid tuple numbers `0 < ℓ ≤ S_n(β)`, `μ₊ ≥ S_n(β − u)`,
`μ₋ ≥ S_n(β + u′)` for the stratum sums `S` from `s`, and error bounds `e±` with
`e₊ + e₋ < 1` and `e^{(a+δ)n} ≤ x`, every `v` with `x^v ≤ (1 − e₊ − e₋) ℓ e^{β(a−δ)n}` is at most
the value of the tuple, which qualifies, and at most the certificate, and `x^v ≤ ν(x)`. -/
theorem le_flooredCertExponent_of_bounds (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (g : WideningGrid) {x : ℝ} {t : WideningGrid.Tuple} (ht : t ∈ g.gridTuples x)
    {ℓ μp μm ep em v : ℝ} (hℓ : 0 < ℓ)
    (hℓS : ENNReal.ofReal ℓ ≤ G.strataSum Q s t.n t.β)
    (hμp : G.strataSum Q s t.n (t.β - t.u) ≤ ENNReal.ofReal μp)
    (hμm : G.strataSum Q s t.n (t.β + t.u') ≤ ENNReal.ofReal μm)
    (hep : Real.exp (-(t.u * (t.a + t.δ) * t.n)) * μp ≤ ep * ℓ)
    (hem : Real.exp (t.u' * (t.a - t.δ) * t.n) * μm ≤ em * ℓ) (hsum : ep + em < 1)
    (hwin : Real.exp ((t.a + t.δ) * t.n) ≤ x)
    (hv : x ^ v ≤ (1 - ep - em) * ℓ * Real.exp (t.β * (t.a - t.δ) * t.n)) :
    WideningGrid.Qualifies (G.strataSum Q s) x t ∧ v ≤ WideningGrid.value (G.strataSum Q s) x t ∧
    v ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ∧
    x ^ v ≤ (G.countingFunction Q s x : ℝ) := by
  obtain ⟨hx, -, -, ⟨hβ, -⟩, -⟩ := WideningGrid.mem_gridTuples_iff.1 ht
  have hpos := Skeleton.strataSum_pos_of_pos hβ ((ENNReal.ofReal_pos.2 hℓ).trans_le hℓS)
  have hμp0 : 0 ≤ μp := (ENNReal.ofReal_pos.1 ((hpos _).trans_le hμp)).le
  have hμm0 : 0 ≤ μm := (ENNReal.ofReal_pos.1 ((hpos _).trans_le hμm)).le
  obtain ⟨hq, hval⟩ := WideningGrid.qualifies_and_le_value_of_bounds hx hℓ hμp0 hμm0
    (Skeleton.strataSum_ne_top_of_nonneg Q s t.n hβ.le) hℓS hμp hμm hep hem hsum hwin hv
  have hcert : v ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x :=
    hval.trans ((WideningGrid.value_le_certExponent ht hq).trans
      (WideningGrid.certExponent_le_flooredCertExponent g _ x))
  refine ⟨hq, hval, hcert, ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hx.le hcert).trans
    (CertificateFloor.rpow_flooredCertExponent_le_countingFunction hQ s g hx ⟨t, ht, hq⟩)

/-- **The bracket evaluation is a certificate.** At the rows `Q` of a priced law on a skeleton, and
row bounds `P̲ ≤ Q ≤ P̄` entrywise: at a grid tuple, an array `L`, `0` at size `0`, rounded down at
order `β` from bounds `ρ ≤ P̲^β`, and arrays `U₊`, `U₋` rounded up at orders `β − u` and `β + u′`
from bounds `ρ₊ ≥ P̄^{β−u}`, `ρ₋ ≥ P̄^{β+u′}`, each up to the tuple's size, read at the start as
`0 < ℓ ≤ L`, `U₊ ≤ μ₊`, `U₋ ≤ μ₋`, give for every `e±`, `v` as in `le_flooredCertExponent_of_bounds`
that `v` is at most the certificate and `x^v ≤ ν(x)`. -/
theorem le_flooredCertExponent_of_bracket
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (g : WideningGrid) {x : ℝ}
    {Plo Phi : G.ProdFun} (hlo : ∀ (R : V) (p : G.Production R), Plo R p ≤ Q R p)
    (hhi : ∀ (R : V) (p : G.Production R), Q R p ≤ Phi R p)
    {t : WideningGrid.Tuple} (ht : t ∈ g.gridTuples x)
    {L Up Um : V → ℕ → ℝ≥0∞} {ρ ρp ρm : (R : V) → G.Production R → ℝ≥0∞}
    (hρ : ∀ (R : V) (p : G.Production R), ρ R p ≤ ENNReal.ofReal (Plo R p) ^ t.β)
    (hρp : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Phi R p) ^ (t.β - t.u) ≤ ρp R p)
    (hρm : ∀ (R : V) (p : G.Production R), ENNReal.ofReal (Phi R p) ^ (t.β + t.u') ≤ ρm R p)
    (hL0 : ∀ R, L R 0 = 0)
    (hL : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ t.n →
      L R n ≤ ∑ p : G.Production R, ρ R p *
        ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
          ∏ i, L i.1 (f.val i))
    (hUp : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ t.n →
      ∑ p : G.Production R, ρp R p *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, Up i.1 (f.val i) ≤ Up R n)
    (hUm : ∀ (R : V) (n : ℕ), 1 ≤ n → n ≤ t.n →
      ∑ p : G.Production R, ρm R p *
          ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
            ∏ i, Um i.1 (f.val i) ≤ Um R n)
    {ℓ μp μm ep em v : ℝ} (hℓ : 0 < ℓ)
    (hℓL : ENNReal.ofReal ℓ ≤ L s t.n) (hμp : Up s t.n ≤ ENNReal.ofReal μp)
    (hμm : Um s t.n ≤ ENNReal.ofReal μm)
    (hep : Real.exp (-(t.u * (t.a + t.δ) * t.n)) * μp ≤ ep * ℓ)
    (hem : Real.exp (t.u' * (t.a - t.δ) * t.n) * μm ≤ em * ℓ) (hsum : ep + em < 1)
    (hwin : Real.exp ((t.a + t.δ) * t.n) ≤ x)
    (hv : x ^ v ≤ (1 - ep - em) * ℓ * Real.exp (t.β * (t.a - t.δ) * t.n)) :
    v ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ∧
    x ^ v ≤ (G.countingFunction Q s x : ℝ) := by
  obtain ⟨-, -, -, ⟨hβ, -⟩, ⟨hu, huβ⟩, ⟨hu', -⟩, -⟩ := WideningGrid.mem_gridTuples_iff.1 ht
  have hQ0 := (Skeleton.isProperLaw_of_isDrawnRows hQ).1
  have hlow := Skeleton.le_strataSum_of_roundedDown G Q hQ0 t.n L ρ
    (fun R p => (hρ R p).trans
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hlo R p)) hβ.le)) hL0 hL s t.n le_rfl
  have hup := Skeleton.strataSum_le_of_roundedUp G Q hQ0 t.n Up ρp
    (fun R p => (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hhi R p))
      (by linarith)).trans (hρp R p)) hUp s t.n le_rfl
  have hum := Skeleton.strataSum_le_of_roundedUp G Q hQ0 t.n Um ρm
    (fun R p => (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hhi R p))
      (by linarith)).trans (hρm R p)) hUm s t.n le_rfl
  obtain ⟨-, -, h1, h2⟩ := le_flooredCertExponent_of_bounds hQ s g ht hℓ
    (hℓL.trans hlow) (hup.trans hμp) (hum.trans hμm) hep hem hsum hwin hv
  exact ⟨h1, h2⟩

end CertificateRounding

end PricedGrammars
