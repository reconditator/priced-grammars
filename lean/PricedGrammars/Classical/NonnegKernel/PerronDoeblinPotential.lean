/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# The discounted potential at a bounded Perron vector: the simple pole, uniformly

Let `K` be a nonnegative kernel on a countable index type with a bounded Perron vector
`K v = ρ v`, `0 < inf v ≤ sup v < ∞`. For a vector `y ≥ 0` the discounted potential at `s > 0`
is `Σ_m s^{-(m+1)} (K^m y)`.

* Under a Doeblin condition `(Dn)` and `ρ < ∞`, the potential has a simple pole at `s = ρ` with
  residue `v ⟨u, y⟩`, uniformly in the index: for every normalised left eigenvector `u`
  (`u K = ρ u`, `Σ u v = 1`) and every `y ≤ B`,
  `|(s - ρ) Σ_m s^{-(m+1)} (K^m y)(i) - v i ⟨u, y⟩| ≤ (s - ρ) E B` for all `s ∈ (ρ, ∞)` and every
  index `i`, with one constant `E < ∞`.
* At a bounded Perron vector alone, the potential of the constant vector `1` is infinite at every
  `s ∈ (0, ∞)` with `s ≤ ρ`: the growth rate `ρ` is never attained.
* Two rows of masses: if `Σ r ≤ 1`, `Σ t = 1` and `l t ≤ r` entrywise, then every entry of `r` and
  `t` differ by at most `1 - l`.

## Main results

* `NonnegKernel.BoundedPerronVector.exists_sub_mul_discounted_le_add` — the two-sided bound
  `(s - ρ) pot_s(i) ≤ v i ⟨u, y⟩ + (s - ρ) E B`, with `pot_s = Σ_m s^{-(m+1)} (K^m y)`, and
  `v i ⟨u, y⟩ ≤ (s - ρ) pot_s(i) + (s - ρ) E B`, under a bounded Perron vector, `(Dn)` and `ρ < ∞`,
  for `y ≤ B` and `ρ < s < ∞`.
* `NonnegKernel.BoundedPerronVector.tsum_discounted_one_eq_top` — at a bounded Perron vector
  (nothing else), `Σ_m s^{-(m+1)} (K^m 1)(i) = ∞` for `0 < s ≤ ρ`, `s < ∞`.
* `ENNReal.le_add_one_sub_of_mul_le` — the two-row comparison above.

## Modeling decisions

* Vectors and kernels take values in `[0, ∞]`; the left eigenvector is quantified, not defined
  (its existence and uniqueness under `(Dn)` are
  `NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq` and
  `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`).
* The bound is stated with one constant `E` for all normalised `u`, all bounded `y`, all `s` and
  all indices, which is the uniform form of the simple pole; the constant is `C ρ⁻¹ (1 - g)⁻¹` from
  the geometric rate `C g^m` of `NonnegKernel.BoundedPerronVector.exists_pow_smul_le_add`.

## Scope

* No limit as `s ↓ ρ` is stated here as a filter limit; the two-sided bound is linear in `s - ρ`
  and gives the uniform limit at once.
* The residue is stated under `(Dn)` only, and nothing is claimed at `ρ = ∞`.

## Tags

bounded Perron vector, Doeblin condition, discounted potential, resolvent, simple pole, uniform
convergence
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-- **Two rows of masses close in every entry**: if `Σ r ≤ 1`, `Σ t = 1` and `l · t ≤ r`
entrywise, then `t a ≤ r a + (1 - l)` and `r a ≤ t a + (1 - l)` at every entry `a`. -/
theorem le_add_one_sub_of_mul_le {α : Type*} {r t : α → ℝ≥0∞} {l : ℝ≥0∞}
    (hr : ∑' a, r a ≤ 1) (ht : ∑' a, t a = 1) (hl : ∀ a, l * t a ≤ r a) (a : α) :
    t a ≤ r a + (1 - l) ∧ r a ≤ t a + (1 - l) := by
  classical
  have hle1 : ∀ x : ℝ≥0∞, x ≤ 1 → x ≤ l * x + (1 - l) := fun x hx =>
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (l + (1 - l)) := by gcongr; exact le_add_tsub
      _ = l * x + x * (1 - l) := by ring
      _ ≤ l * x + 1 * (1 - l) := by gcongr
      _ = l * x + (1 - l) := by rw [one_mul]
  have hta : t a ≤ 1 := ht ▸ ENNReal.le_tsum a
  refine ⟨(hle1 _ hta).trans (by gcongr; exact hl a), ?_⟩
  set T := ∑' b, if b = a then 0 else t b
  set Rr := ∑' b, if b = a then 0 else r b
  have hT : t a + T = 1 := by rw [← ht, ENNReal.tsum_eq_add_tsum_ite a]
  have hR : r a + Rr ≤ 1 := by rw [← ENNReal.tsum_eq_add_tsum_ite a]; exact hr
  have hlT : l * T ≤ Rr := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => ?_
    split_ifs
    · simp
    · exact hl b
  have hT1 : T ≤ 1 := hT ▸ le_add_self
  have hlTtop : l * T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hlT.trans (le_add_self.trans hR))
  refine ENNReal.le_of_add_le_add_right hlTtop ?_
  calc r a + l * T ≤ r a + Rr := by gcongr
    _ ≤ t a + T := hT ▸ hR
    _ ≤ t a + (l * T + (1 - l)) := by gcongr; exact hle1 T hT1
    _ = t a + (1 - l) + l * T := by ring

/-- The discounted sum of the powers of `ρ`: `(s - ρ) Σ_m s^{-(m+1)} ρ^m = 1` for `ρ < s < ∞`. -/
theorem sub_mul_tsum_inv_pow_mul_pow {ρ s : ℝ≥0∞} (hs : ρ < s) (hst : s ≠ ⊤) :
    (s - ρ) * ∑' m : ℕ, s⁻¹ ^ (m + 1) * ρ ^ m = 1 := by
  have hs0 : s ≠ 0 := (zero_le.trans_lt hs).ne'
  have hq : ρ * s⁻¹ < 1 := by
    rw [← ENNReal.mul_inv_cancel hs0 hst]
    rw [mul_comm ρ, mul_comm s]
    exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 hst) (ENNReal.inv_ne_top.2 hs0) hs
  have hgeo : ∑' m : ℕ, s⁻¹ ^ (m + 1) * ρ ^ m = s⁻¹ * (1 - ρ * s⁻¹)⁻¹ := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun m => by rw [mul_pow, pow_succ]; ring
  have hsub : (s - ρ) * s⁻¹ = 1 - ρ * s⁻¹ := by
    rw [ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.2 hs0), ENNReal.mul_inv_cancel hs0 hst]
  rw [hgeo, ← mul_assoc, hsub]
  exact ENNReal.mul_inv_cancel (tsub_pos_of_lt hq).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)

end ENNReal

namespace NonnegKernel

namespace BoundedPerronVector

variable {ι : Type*} {K : NonnegKernel ι} (P : K.BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞}
  {𝔡 : PMF ι}

/-- **The potential of the constant vector diverges at and below the Perron value**: at a bounded
Perron vector of value `ρ`, `Σ_m s^{-(m+1)} (K^m 1)(i) = ∞` for every `s ∈ (0, ∞)` with `s ≤ ρ`. -/
theorem tsum_discounted_one_eq_top {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) (hsρ : s ≤ P.radius)
    (i : ι) : ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • fun _ : ι => (1 : ℝ≥0∞)) i = ⊤ := by
  have hc : s⁻¹ * ((⨆ j, P.vec j)⁻¹ * P.vec i) ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.2 hs)
      (mul_ne_zero (ENNReal.inv_ne_zero.2 P.iSup_vec_ne_top) (P.vec_pos i).ne')
  refine ENNReal.tsum_eq_top_of_eventually_le (ε := s⁻¹ * ((⨆ j, P.vec j)⁻¹ * P.vec i)) hc
    (Filter.Eventually.of_forall fun m => ?_)
  have h1 : 1 ≤ (P.radius * s⁻¹) ^ m := by
    refine one_le_pow₀ ?_
    rw [← ENNReal.mul_inv_cancel hs0 hs]
    gcongr
  calc s⁻¹ * ((⨆ j, P.vec j)⁻¹ * P.vec i)
      = s⁻¹ * ((⨆ j, P.vec j)⁻¹ * P.vec i) * 1 := (mul_one _).symm
    _ ≤ s⁻¹ * ((⨆ j, P.vec j)⁻¹ * P.vec i) * (P.radius * s⁻¹) ^ m := by gcongr
    _ = s⁻¹ ^ (m + 1) * ((⨆ j, P.vec j)⁻¹ * (P.radius ^ m * P.vec i)) := by ring
    _ ≤ s⁻¹ ^ (m + 1) * (K ^ m • fun _ : ι => (1 : ℝ≥0∞)) i := by
        gcongr; exact P.le_pow_smul_one m i

/-- **The simple pole of the discounted potential, uniformly**: under a Doeblin condition and
`ρ < ∞` there is `E < ∞` such that for every normalised left eigenvector `u`, every `y ≤ B`, every
`s ∈ (ρ, ∞)` and every index `i`, `(s - ρ) Σ_m s^{-(m+1)} (K^m y)(i)` and `v i ⟨u, y⟩` differ by at
most `(s - ρ) E B`. Here `v` is a bounded Perron vector of `K` of value `ρ`. -/
theorem exists_sub_mul_discounted_le_add (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ u : ι → ℝ≥0∞, transpose K • u = P.radius • u →
      ∑' i, u i * P.vec i = 1 → ∀ (y : ι → ℝ≥0∞) (B : ℝ≥0∞), (∀ j, y j ≤ B) →
      ∀ s : ℝ≥0∞, P.radius < s → s ≠ ⊤ → ∀ i,
        (s - P.radius) * ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i ≤
            P.vec i * ∑' j, u j * y j + (s - P.radius) * (E * B) ∧
        P.vec i * ∑' j, u j * y j ≤
            (s - P.radius) * ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i +
              (s - P.radius) * (E * B) := by
  obtain ⟨C, g, hC, hg, h⟩ := P.exists_pow_smul_le_add hρ hD
  have hρ0 := P.radius_ne_zero hD
  refine ⟨C * (P.radius⁻¹ * (1 - g)⁻¹), ENNReal.mul_ne_top hC (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 hρ0) (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hg).ne')),
    fun u hu hu1 y B hy s hs hst i => ?_⟩
  set ρ := P.radius
  set A := P.vec i * ∑' j, u j * y j
  set Gs := ∑' m : ℕ, s⁻¹ ^ (m + 1) * ρ ^ m
  set Hs := ∑' m : ℕ, s⁻¹ ^ (m + 1) * (ρ ^ m * (C * g ^ m * B))
  have hG : (s - ρ) * Gs = 1 := ENNReal.sub_mul_tsum_inv_pow_mul_pow hs hst
  have hH : Hs ≤ C * (ρ⁻¹ * (1 - g)⁻¹) * B := by
    have hterm : ∀ m : ℕ, s⁻¹ ^ (m + 1) * (ρ ^ m * (C * g ^ m * B)) ≤
        ρ⁻¹ * C * B * g ^ m := fun m => by
      have hinv : s⁻¹ ≤ ρ⁻¹ := ENNReal.inv_le_inv.2 hs.le
      have hpow : ρ⁻¹ ^ m * ρ ^ m = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel hρ0 hρ, one_pow]
      calc s⁻¹ ^ (m + 1) * (ρ ^ m * (C * g ^ m * B))
          ≤ ρ⁻¹ ^ (m + 1) * (ρ ^ m * (C * g ^ m * B)) := by gcongr
        _ = ρ⁻¹ * C * B * g ^ m * (ρ⁻¹ ^ m * ρ ^ m) := by ring
        _ = ρ⁻¹ * C * B * g ^ m := by rw [hpow, mul_one]
    calc Hs ≤ ∑' m : ℕ, ρ⁻¹ * C * B * g ^ m := ENNReal.tsum_le_tsum hterm
      _ = C * (ρ⁻¹ * (1 - g)⁻¹) * B := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring
  have hsub : (s - ρ) * Hs ≤ (s - ρ) * (C * (ρ⁻¹ * (1 - g)⁻¹) * B) := by gcongr
  rw [← mul_assoc C] at hsub ⊢
  constructor
  · have hup : ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i ≤ A * Gs + Hs := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun m => ?_
      calc s⁻¹ ^ (m + 1) * (K ^ m • y) i
          ≤ s⁻¹ ^ (m + 1) * (ρ ^ m * (A + C * g ^ m * B)) := by
            gcongr; exact (h u hu hu1 y B hy m i).1
        _ = A * (s⁻¹ ^ (m + 1) * ρ ^ m) + s⁻¹ ^ (m + 1) * (ρ ^ m * (C * g ^ m * B)) := by
            ring
    calc (s - ρ) * ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i ≤ (s - ρ) * (A * Gs + Hs) := by
          gcongr
      _ = A * ((s - ρ) * Gs) + (s - ρ) * Hs := by ring
      _ ≤ A + (s - ρ) * (C * ρ⁻¹ * (1 - g)⁻¹ * B) := by rw [hG, mul_one]; gcongr
  · have hlo : A * Gs ≤ ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i + Hs := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun m => ?_
      calc A * (s⁻¹ ^ (m + 1) * ρ ^ m) = s⁻¹ ^ (m + 1) * (ρ ^ m * A) := by ring
        _ ≤ s⁻¹ ^ (m + 1) * ((K ^ m • y) i + ρ ^ m * (C * g ^ m * B)) := by
            gcongr; exact (h u hu hu1 y B hy m i).2
        _ = s⁻¹ ^ (m + 1) * (K ^ m • y) i + s⁻¹ ^ (m + 1) * (ρ ^ m * (C * g ^ m * B)) := by
            ring
    calc A = A * ((s - ρ) * Gs) := by rw [hG, mul_one]
      _ = (s - ρ) * (A * Gs) := by ring
      _ ≤ (s - ρ) * (∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i + Hs) := by gcongr
      _ = (s - ρ) * ∑' m : ℕ, s⁻¹ ^ (m + 1) * (K ^ m • y) i + (s - ρ) * Hs := by ring
      _ ≤ _ := by gcongr

end BoundedPerronVector

end NonnegKernel

end
