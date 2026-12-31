/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemRotation
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemIrreducibleSizeLaw
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemResidueDelta
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar
import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw

/-!
# The size law on residue classes: period, residues, and the continuation

At a critical irreducible nonlinear proper law the sizes of positive mass from a rule `R` form a
set `S_R`; its **period** is the gcd of the differences of its members. This module states and
proves the residue-class size law (irreducible, periodic): the period `d` is the same at every
rule, and the sizes from `R` lie in one residue class `r_R` modulo `d`, with
`r_R ≡ 1 + Σ_S c_p(S) r_S (mod d)` along every production of positive probability.
The asymptotic along the residue class is derived from the one-point square-root transfer applied
to the residue series `g_R(w) = ∑ₘ a_{r_R+dm} wᵐ`, after continuing `g_R` to a Δ-domain at `w = 1`
through local `d`-th roots (`TreeSystemResidueDelta`).

## Main results

* `Skeleton.exists_period_residues` — (a) a common period `d > 0` and (b) residues `r` with
  `S_R ⊆ r_R + dℤ` and the production congruences.
* `sizePeriod_dvd_of_mem_of_add_mem` — the period of a set of sizes divides the difference of any
  two of its members; `two_dvd_sizePeriod` — the period of a set of odd numbers is even.
* `Skeleton.one_add_sum_mem_sizeSupport` — a production of positive probability and a size at every
  one of its references give a size of its rule.
* `Skeleton.strataSum_eq_zero_of_not_mem` — a size outside `sizeSupport Q R` has zero mass;
  with (b) it gives the vanishing off the residue class inside `Skeleton.residueSizeLaw`.
* `Skeleton.norm_treeFunction_lt_one_of_pow_ne` — the periodic strict circle bound
  `‖y_R(z)‖ < 1` wherever `z^d ≠ 1` on the unit circle.
* `Skeleton.treeFunction_eq_pow_mul_residueSeries`, `Skeleton.treeFunction_rotate` — the identity
  `y_R(z) = z^{r_R} g_R(z^d)` and the rotation identity `y_R(ζ z) = ζ^{r_R} y_R(z)`.
* `Skeleton.exists_analyticOnNhd_deltaDomain_residueSeries` — the Δ-domain extension of `g_R` with
  its square-root expansion at `w = 1`.
* `Skeleton.isEquivalent_strataSum_residue_class` — (c) `a_n(R) ~ d v_R √(⟨u, 𝟙⟩ / (4π B)) n^{-3/2}`
  along `n = r_R + d m`, where `a_n(R)` is the mass of size `n` from `R`, `u`, `v` are the left and
  right fixed vectors of the mean matrix, `𝔉` is the offspring system of the law and
  `B = ½ u·𝔉″(𝟙)[v, v]`.
* `Skeleton.residueSizeLaw` — (a), (b), the vanishing off the class and (c) together.

* `Skeleton.residueSizeLaw_isEquivalent_of_period_one` — at period `d = 1` the asymptotic along the
  residue class `n = r_R + m` is the asymptotic of the aperiodic size law along `n`, with the
  constant of `d = 1` (the shift of an `IsEquivalent` on `atTop`, `isEquivalent_of_shift`).
* `Skeleton.residueSizeLaw_book` — `residueSizeLaw` with the period-one conjunct, as one theorem.

## Modeling decisions

* The period is the generator of the ideal of `ℤ` spanned by the differences of the sizes, taken
  as a natural number (`sizePeriod`); `dvd_sizePeriod_iff` is its defining property. It is the
  gcd of the differences, not of the sizes.
* Positive mass of a size is read through derivations of positive likelihood
  (`mem_sizeSupport_iff`); finishing with probability one is used only to get one positive
  derivation from every rule, through the library's theorem for a proper law with a positive left
  fixed vector.
* The aperiodic form of the period-one statement is the `4π B` form of
  `isEquivalent_toReal_strataSum_of_isIrreducible_four_pi` with `n` the real cast of the natural
  index.
* Criticality is by strictly positive fixed vectors `u`, `v`, as in
  `PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw`; the constant is unchanged under
  `u ↦ a u`, `v ↦ b v`, so no normalisation `u ⬝ᵥ v = 1` is assumed.

## Scope

* Irreducible critical laws on a finite skeleton; nonlinearity is a
  hypothesis. The reducible case (one critical class) is neither stated nor proved here.
* The asymptotic clause (c) is stated along each residue class `n = r_R + d m`, with `d` the
  common period; the continuation of `g_R` uses the circle bound off the `d`-th roots of unity
  and the library's Puiseux branch of the tree function at `z = 1`.
-/

@[expose] public section

open Asymptotics Filter
open scoped ENNReal Matrix Topology

noncomputable section

namespace PricedGrammars

/-- The ideal of `ℤ` spanned by the differences of the members of `S`. -/
def sizeDiffIdeal (S : Set ℕ) : Ideal ℤ :=
  Ideal.span {z | ∃ n ∈ S, ∃ n' ∈ S, z = (n : ℤ) - n'}

/-- The **period** of a set of sizes: the gcd of the differences of its members. -/
def sizePeriod (S : Set ℕ) : ℕ :=
  (Submodule.IsPrincipal.generator (sizeDiffIdeal S)).natAbs

theorem dvd_sizePeriod_iff (S : Set ℕ) (k : ℕ) :
    (k : ℤ) ∣ (sizePeriod S : ℤ) ↔ ∀ n ∈ S, ∀ n' ∈ S, (k : ℤ) ∣ (n : ℤ) - n' := by
  unfold sizePeriod
  rw [Int.dvd_natAbs]
  set g := Submodule.IsPrincipal.generator (sizeDiffIdeal S) with hg
  have hspan : sizeDiffIdeal S = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  constructor
  · intro hk n hn n' hn'
    have hmem : (n : ℤ) - n' ∈ sizeDiffIdeal S := Ideal.subset_span ⟨n, hn, n', hn', rfl⟩
    rw [hspan, Ideal.mem_span_singleton] at hmem
    exact hk.trans hmem
  · intro h
    have hle : sizeDiffIdeal S ≤ Ideal.span {(k : ℤ)} := by
      refine Ideal.span_le.2 ?_
      rintro z ⟨n, hn, n', hn', rfl⟩
      exact Ideal.mem_span_singleton.2 (h n hn n' hn')
    have hgmem : g ∈ sizeDiffIdeal S := Submodule.IsPrincipal.generator_mem _
    exact Ideal.mem_span_singleton.1 (hle hgmem)

theorem sizePeriod_dvd_of_shift {S S' : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n + k ∈ S') :
    sizePeriod S' ∣ sizePeriod S := by
  have := (dvd_sizePeriod_iff S (sizePeriod S')).2 fun n hn n' hn' => by
    have := (dvd_sizePeriod_iff S' (sizePeriod S')).1 dvd_rfl _ (h n hn) _ (h n' hn')
    simpa using this
  exact_mod_cast this

theorem sizePeriod_pos {S : Set ℕ} {n n' : ℕ} (hn : n ∈ S) (hn' : n' ∈ S) (hne : n ≠ n') :
    0 < sizePeriod S := by
  by_contra h0
  have h0' : sizePeriod S = 0 := Nat.eq_zero_of_not_pos h0
  have := (dvd_sizePeriod_iff S 0).1 (by rw [h0']) n hn n' hn'
  simp only [Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at this
  exact hne (by exact_mod_cast this)

/-- The period of a set of sizes divides the difference of any two of its members. -/
theorem sizePeriod_dvd_of_mem_of_add_mem {S : Set ℕ} {n k : ℕ} (hn : n ∈ S) (hk : n + k ∈ S) :
    sizePeriod S ∣ k := by
  have h := (dvd_sizePeriod_iff S (sizePeriod S)).1 dvd_rfl _ hk _ hn
  rw [Nat.cast_add, add_sub_cancel_left] at h
  exact_mod_cast h

/-- The period of a set of odd numbers is even. -/
theorem two_dvd_sizePeriod {S : Set ℕ} (hS : ∀ n ∈ S, n % 2 = 1) : 2 ∣ sizePeriod S := by
  have h := (dvd_sizePeriod_iff S 2).2 fun n hn n' hn' => by
    have h1 := hS n hn
    have h2 := hS n' hn'
    omega
  exact_mod_cast h

/-- **The period annihilates every phase that is constant on `S`.** If `z ≠ 0` has the same
`n`-th power at every `n ∈ S`, then `z ^ sizePeriod S = 1`: the exponent `d` is an integer
combination of differences of sizes. -/
theorem pow_period_eq_one {S : Set ℕ} {z : ℂ} (hz : z ≠ 0)
    (h : ∀ n ∈ S, ∀ n' ∈ S, z ^ n = z ^ n') : z ^ sizePeriod S = 1 := by
  have hall : ∀ x ∈ sizeDiffIdeal S, z ^ x = 1 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => z ^ x = 1) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨n, hn, n', hn', rfl⟩
      rw [zpow_sub₀ hz]
      simp only [zpow_natCast]
      rw [h n hn n' hn', div_self (pow_ne_zero _ hz)]
    · simp
    · intro x y _ _ hx hy
      rw [zpow_add₀ hz, hx, hy, one_mul]
    · intro a x _ hx
      rw [smul_eq_mul, mul_comm, zpow_mul, hx, one_zpow]
  have hg := hall _ (Submodule.IsPrincipal.generator_mem (sizeDiffIdeal S))
  unfold sizePeriod
  set g := Submodule.IsPrincipal.generator (sizeDiffIdeal S)
  rcases Int.natAbs_eq g with h1 | h1
  · rw [h1, zpow_natCast] at hg
    exact hg
  · rw [h1, zpow_neg, zpow_natCast, inv_eq_one] at hg
    exact hg

/-- **Undoing a shift**: two sequences whose shifts `m ↦ a (r + m)` and `m ↦ g (r + m)` are
asymptotically equivalent are themselves asymptotically equivalent. -/
theorem isEquivalent_of_shift {a g : ℕ → ℝ} (r : ℕ)
    (h : IsEquivalent atTop (fun m => a (r + m)) (fun m => g (r + m))) :
    IsEquivalent atTop a g := by
  have h2 := h.comp_tendsto (tendsto_sub_atTop_nat r)
  refine (h2.congr_left ?_).congr_right ?_ <;>
    filter_upwards [eventually_ge_atTop r] with n hn <;> simp [Nat.add_sub_cancel' hn]

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The sizes of positive mass from `R`. -/
def sizeSupport (G : Skeleton V) (Q : G.ProdFun) (R : V) : Set ℕ :=
  {n | 0 < G.strataSum Q R n 1}

theorem mem_sizeSupport_iff {Q : G.ProdFun} {R : V} {n : ℕ} :
    n ∈ G.sizeSupport Q R ↔
      ∃ τ : G.Derivation R, DerivationLaw.nodeCount τ = n ∧ 0 < τ.prob Q := by
  classical
  simp only [sizeSupport, Set.mem_ofPred_eq, pos_iff_ne_zero, Ne, G.strataSum_eq,
    ENNReal.tsum_eq_zero, not_forall, ENNReal.rpow_one]
  constructor
  · rintro ⟨τ, hτ⟩
    by_cases h : DerivationLaw.nodeCount τ = n
    · rw [if_pos h] at hτ
      exact ⟨τ, h, ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hτ)⟩
    · rw [if_neg h] at hτ; exact absurd rfl hτ
  · rintro ⟨τ, h, hp⟩
    exact ⟨τ, by rw [if_pos h]; exact (ENNReal.ofReal_pos.2 hp).ne'⟩

/-- **Sizes at the references of a production give a size.** At a production `p` of `R` of positive
probability let `n S j` be a size of `S` at every reference `(S, j)` of `p`. Then `1 + Σ n S j` is a
size of `R`. -/
theorem one_add_sum_mem_sizeSupport {Q : G.ProdFun} {R : V} {p : G.Production R} (hp : 0 < Q R p)
    (n : ∀ S, Fin (G.mult R p S) → ℕ) (h : ∀ S j, n S j ∈ G.sizeSupport Q S) :
    1 + ∑ S, ∑ j, n S j ∈ G.sizeSupport Q R := by
  choose ch h1 h2 using fun S j => mem_sizeSupport_iff.1 (h S j)
  refine mem_sizeSupport_iff.2 ⟨.node p ch, ?_, ?_⟩
  · rw [DerivationLaw.nodeCount_node, Fintype.sum_sigma]
    simp only [h1]
  · rw [Derivation.prob_node]
    exact mul_pos hp (Finset.prod_pos fun c _ => h2 c.1 c.2)

/-- **One size for each rule referred to gives a size.** At a production `p` of `R` of positive
probability let `n S` be a size of `S` for every rule `S` that `p` refers to. Then
`1 + Σ_S c_p(S) n S` is a size of `R`, `c_p(S)` the number of references of `p` to `S`. -/
theorem one_add_sum_mult_mul_mem_sizeSupport {Q : G.ProdFun} {R : V} {p : G.Production R}
    (hp : 0 < Q R p) {n : V → ℕ} (h : ∀ S, 0 < G.mult R p S → n S ∈ G.sizeSupport Q S) :
    1 + ∑ S, G.mult R p S * n S ∈ G.sizeSupport Q R := by
  simpa using one_add_sum_mem_sizeSupport hp (fun S _ => n S) fun S j => h S j.pos

/-- **A size outside the size support has zero mass**: if `n` is not in `sizeSupport Q R`, the
stratum sum of `R` at size `n` and order one is zero. -/
theorem strataSum_eq_zero_of_not_mem {Q : G.ProdFun} {R : V} {n : ℕ}
    (h : n ∉ G.sizeSupport Q R) : G.strataSum Q R n 1 = 0 := by
  simpa [sizeSupport, pos_iff_ne_zero] using h

section Hyps

variable {Q : G.ProdFun}

/-- At a proper law with irreducible mean matrix `M`, a strictly positive left fixed vector
`u ᵥ* M = u` and a production of positive probability with at least two references, every rule has a
derivation of positive likelihood.
-/
theorem exists_pos_derivation (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    {u : V → ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) (T : V) :
    ∃ τ : G.Derivation T, 0 < τ.prob Q := by
  have h1 := forall_mass_rowsLaw_eq_one_of_vecMul_eq hQ hM hu hum hnl T
  by_contra hcon
  push Not at hcon
  have : DerivationLaw.mass (G.rowsLaw Q hQ) T = 0 := by
    unfold DerivationLaw.mass
    refine ENNReal.tsum_eq_zero.2 fun τ => ?_
    rw [weight_rowsLaw]
    simpa using hcon τ
  rw [h1] at this
  exact one_ne_zero this

/-- **One step shifts the sizes**: if every rule has a derivation of positive likelihood and a
production of `R` of positive probability refers to `S`, there is `k > 0` with `n + k` a size of `R`
for every size `n` of `S`. -/
theorem exists_shift_of_step
    (hpos : ∀ T, ∃ τ : G.Derivation T, 0 < τ.prob Q) {R S : V} {p : G.Production R}
    (hp : 0 < Q R p) (hS : 0 < G.mult R p S) :
    ∃ k, 0 < k ∧ ∀ n ∈ G.sizeSupport Q S, n + k ∈ G.sizeSupport Q R := by
  classical
  choose w hw using hpos
  set z0 : (Σ T : V, Fin (G.mult R p T)) := ⟨S, ⟨0, hS⟩⟩ with hz0
  refine ⟨1 + ∑ z ∈ Finset.univ.erase z0, DerivationLaw.nodeCount (w z.1), by omega, ?_⟩
  intro n hn
  obtain ⟨τ', hτ'n, hτ'p⟩ := mem_sizeSupport_iff.1 hn
  set chS : ∀ z : (Σ T : V, Fin (G.mult R p T)), G.Derivation z.1 :=
    Function.update (fun z => w z.1) z0 τ' with hchS
  refine mem_sizeSupport_iff.2 ⟨.node p fun T i => chS ⟨T, i⟩, ?_, ?_⟩
  · rw [DerivationLaw.nodeCount_node]
    change 1 + ∑ z, DerivationLaw.nodeCount (chS z) = _
    have := Finset.add_sum_erase Finset.univ (fun z => DerivationLaw.nodeCount (chS z))
      (Finset.mem_univ z0)
    have h2 : ∑ z ∈ Finset.univ.erase z0, DerivationLaw.nodeCount (chS z)
        = ∑ z ∈ Finset.univ.erase z0, DerivationLaw.nodeCount (w z.1) :=
      Finset.sum_congr rfl fun z hz => by
        rw [hchS, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    have h3 : DerivationLaw.nodeCount (chS z0) = n := by
      rw [hchS, Function.update_self]; exact hτ'n
    rw [h2, h3] at this
    omega
  · rw [Derivation.prob_node]
    refine mul_pos hp (Finset.prod_pos fun z _ => ?_)
    by_cases hz : z = z0
    · change 0 < (chS z).prob Q
      rw [hz, hchS, Function.update_self]; exact hτ'p
    · change 0 < (chS z).prob Q
      rw [hchS, Function.update_of_ne hz]; exact hw z.1

theorem exists_shift (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hpos : ∀ T, ∃ τ : G.Derivation T, 0 < τ.prob Q) (R S : V) :
    ∃ k, ∀ n ∈ G.sizeSupport Q S, n + k ∈ G.sizeSupport Q R := by
  classical
  have key : ∀ (m : ℕ) (i j : V), 0 < ((G.meanMatrix Q) ^ m) i j →
      ∃ k, ∀ n ∈ G.sizeSupport Q j, n + k ∈ G.sizeSupport Q i := by
    intro m
    induction m with
    | zero =>
      intro i j h
      have : i = j := by
        by_contra hne
        simp [Matrix.one_apply_ne hne] at h
      subst this
      exact ⟨0, fun n hn => by simpa using hn⟩
    | succ m ih =>
      intro i j h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ,
          0 < (G.meanMatrix Q) i l * ((G.meanMatrix Q) ^ m) l j := by
        by_contra hcon
        push Not at hcon
        exact absurd h (not_lt.2 (Finset.sum_nonpos hcon))
      have hnn : ∀ a b, 0 ≤ (G.meanMatrix Q) a b := fun a b => by
        rw [meanMatrix_apply]
        exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 a p) (Nat.cast_nonneg _)
      rcases mul_pos_iff.1 hl with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain ⟨p, -, hp⟩ : ∃ p ∈ Finset.univ, 0 < Q i p * (G.mult i p l : ℝ) := by
          rw [meanMatrix_apply] at h1
          by_contra hcon
          push Not at hcon
          exact absurd h1 (not_lt.2 (Finset.sum_nonpos hcon))
        rcases mul_pos_iff.1 hp with ⟨hq, hm⟩ | ⟨hq, -⟩
        · obtain ⟨k1, -, hk1⟩ := exists_shift_of_step hpos hq (by exact_mod_cast hm)
          obtain ⟨k2, hk2⟩ := ih l j h2
          exact ⟨k2 + k1, fun n hn => by
            have := hk1 _ (hk2 n hn)
            rwa [add_assoc] at this⟩
        · exact absurd hq (not_lt.2 (hQ.1 i p))
      · exact absurd h1 (not_lt.2 (hnn i l))
  obtain ⟨m, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).1 hM R S
  exact key m R S hm.2

/-- **(a) and (b) of the residue-class size law.** At a proper law with irreducible mean matrix, a
strictly positive left fixed vector and a nonlinear production of positive probability, the sizes of
positive mass have the same period `d > 0` from every rule, and there are residues `r_R` with
`S_R ⊆ r_R + dℤ`, `S_R` the set of sizes of positive mass from `R`, and
`r_R ≡ 1 + Σ_S c_p(S) r_S (mod d)` at every production of positive probability.
-/
theorem exists_period_residues (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    {u : V → ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) :
    ∃ d : ℕ, 0 < d ∧ (∀ R, sizePeriod (G.sizeSupport Q R) = d) ∧
      ∃ r : V → ℕ, (∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) ∧
        ∀ R (p : G.Production R), 0 < Q R p →
          r R ≡ 1 + ∑ S, G.mult R p S * r S [MOD d] := by
  classical
  have hpos := exists_pos_derivation hQ hM hu hum hnl
  choose w hw using hpos
  have hwmem : ∀ T, DerivationLaw.nodeCount (w T) ∈ G.sizeSupport Q T := fun T =>
    mem_sizeSupport_iff.2 ⟨w T, rfl, hw T⟩
  obtain ⟨R0, p0, hp0, h2⟩ := hnl
  have hper : ∀ R S, sizePeriod (G.sizeSupport Q R) = sizePeriod (G.sizeSupport Q S) := by
    intro R S
    obtain ⟨k, hk⟩ := exists_shift hQ hM (fun T => ⟨w T, hw T⟩) R S
    obtain ⟨k', hk'⟩ := exists_shift hQ hM (fun T => ⟨w T, hw T⟩) S R
    exact Nat.dvd_antisymm (sizePeriod_dvd_of_shift hk) (sizePeriod_dvd_of_shift hk')
  have hd0 : 0 < sizePeriod (G.sizeSupport Q R0) := by
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun S => G.mult R0 p0 S) (by omega)
    obtain ⟨k1, hk1, hk1'⟩ := exists_shift_of_step (fun T => ⟨w T, hw T⟩) hp0
      (Nat.pos_of_ne_zero hS)
    obtain ⟨s, hs⟩ := exists_shift hQ hM (fun T => ⟨w T, hw T⟩) S R0
    have hn := hwmem R0
    exact sizePeriod_pos hn (hk1' _ (hs _ hn)) (by omega)
  refine ⟨sizePeriod (G.sizeSupport Q R0), hd0, fun R => hper R R0, ?_⟩
  set d := sizePeriod (G.sizeSupport Q R0) with hd
  refine ⟨fun R => DerivationLaw.nodeCount (w R), ?_, ?_⟩
  · intro R n hn
    have h := (dvd_sizePeriod_iff _ d).1 (by rw [hper R R0]) n hn _ (hwmem R)
    exact ((Nat.modEq_iff_dvd.2 (by simpa using h)).symm)
  · have hmod : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ DerivationLaw.nodeCount (w R) [MOD d] := by
      intro R n hn
      have h := (dvd_sizePeriod_iff _ d).1 (by rw [hper R R0]) n hn _ (hwmem R)
      exact (Nat.modEq_iff_dvd.2 (by simpa using h)).symm
    intro R p hp
    set τ : G.Derivation R := .node p fun T _ => w T with hτ
    have hτpos : 0 < τ.prob Q := by
      rw [hτ, Derivation.prob_node]
      exact mul_pos hp (Finset.prod_pos fun c _ => hw c.1)
    have hτmem : DerivationLaw.nodeCount τ ∈ G.sizeSupport Q R :=
      mem_sizeSupport_iff.2 ⟨τ, rfl, hτpos⟩
    have h1 := hmod R _ hτmem
    have h2 : DerivationLaw.nodeCount τ
        = 1 + ∑ S, G.mult R p S * DerivationLaw.nodeCount (w S) := by
      rw [hτ, DerivationLaw.nodeCount_node, Fintype.sum_sigma]
      simp
    rw [h2] at h1
    exact h1.symm

/-- The sizes of positive mass are the exponents of positive tree coefficient. Here `Q` is proper.
-/
theorem mem_sizeSupport_iff_treeCoeff_pos (hQ : G.IsProperLaw Q) {R : V} {n : ℕ} :
    n ∈ G.sizeSupport Q R ↔ 0 < (G.offspringSystem Q hQ.1).treeCoeff R n := by
  simp only [sizeSupport, Set.mem_ofPred_eq]
  rw [strataSum_eq_ofReal_treeCoeff_offspringSystem hQ.1, ENNReal.ofReal_pos]

/-- **The periodic strict circle bound.** If the sizes of positive mass from every rule have period
`d`, then at every point of the unit circle with `z ^ d ≠ 1` the tree function is strictly inside
the closed unit box: `‖y_R(z)‖ < 1` for every rule. Here `Q` is proper. -/
theorem norm_treeFunction_lt_one_of_pow_ne (hQ : G.IsProperLaw Q) {d : ℕ}
    (hper : ∀ R, sizePeriod (G.sizeSupport Q R) = d) {z : ℂ} (hz : ‖z‖ = 1) (hzd : z ^ d ≠ 1)
    (R : V) : ‖(G.offspringSystem Q hQ.1).treeFunction z R‖ < 1 := by
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.evalReal 1 = 1 := isProbabilistic_offspringSystem hQ
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h := MonotonePolySystem.norm_treeFunction_lt_of_ne (F := F) (τ := 1)
    (fun _ => zero_le_one) (fun T => by rw [hF]) hz ?_ R
  · simpa using h
  · intro R'
    by_contra hcon
    push Not at hcon
    refine hzd ?_
    rw [← hper R']
    exact pow_period_eq_one hz0 fun n hn n' hn' =>
      hcon n n' ((mem_sizeSupport_iff_treeCoeff_pos hQ).1 hn)
        ((mem_sizeSupport_iff_treeCoeff_pos hQ).1 hn')

theorem treeCoeff_ne_zero_mod (hQ : G.IsProperLaw Q) {d : ℕ} {r : V → ℕ}
    (hres : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) (R : V) (n : ℕ)
    (h : (G.offspringSystem Q hQ.1).treeCoeff R n ≠ 0) : n % d = r R % d :=
  hres R n ((mem_sizeSupport_iff_treeCoeff_pos hQ).2
    (lt_of_le_of_ne ((G.offspringSystem Q hQ.1).treeCoeff_nonneg R n) (Ne.symm h)))

/-- **The residue-series identity for the tree function**: `y_R(z) = z^{r_R} g_R(z^d)`, where
`g_R(w) = ∑ₘ a_{r_R + dm} wᵐ` is the residue series of the coefficients `a_n(R)`, with the residue
taken in `[0, d)`. Here `Q` is proper, `d > 0`, and every size of positive mass from a rule `R` is
congruent to `r_R` modulo `d`. -/
theorem treeFunction_eq_pow_mul_residueSeries (hQ : G.IsProperLaw Q) {d : ℕ} (hd : 0 < d)
    {r : V → ℕ} (hres : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) (R : V) (z : ℂ) :
    (G.offspringSystem Q hQ.1).treeFunction z R = z ^ (r R % d) *
      Complex.residueSeries (fun n => (G.offspringSystem Q hQ.1).treeCoeff R n) d (r R % d)
        (z ^ d) :=
  Complex.tsum_mul_pow_eq_pow_mul_residueSeries hd (treeCoeff_ne_zero_mod hQ hres R) z

/-- **The rotation identity**: `y_R(ζ z) = ζ^{r_R} y_R(z)` for `ζ^d = 1`. Here `Q` is proper and
every size of positive mass from a rule `R` is congruent to `r_R` modulo `d`. -/
theorem treeFunction_rotate (hQ : G.IsProperLaw Q) {d : ℕ}
    {r : V → ℕ} (hres : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) {ζ : ℂ}
    (hζ : ζ ^ d = 1) (R : V) (z : ℂ) :
    (G.offspringSystem Q hQ.1).treeFunction (ζ * z) R =
      ζ ^ (r R % d) * (G.offspringSystem Q hQ.1).treeFunction z R :=
  Complex.tsum_mul_pow_rotate (treeCoeff_ne_zero_mod hQ hres R) hζ z

/-- The residue series of the size masses is the residue series of the tree coefficients. Here `Q`
is proper. -/
theorem residueSeries_strataSum (hQ : G.IsProperLaw Q) (R : V) (d r : ℕ) :
    Complex.residueSeries (fun n => (G.strataSum Q R n 1).toReal) d r =
      Complex.residueSeries (fun n => (G.offspringSystem Q hQ.1).treeCoeff R n) d r := by
  simp_rw [toReal_strataSum_eq_treeCoeff_offspringSystem hQ.1]

/-- **The Δ-domain of the residue series.** At the hypotheses of the residue-class size law, the
residue series `g_R(w) = ∑ₘ a_{r_R + dm}(R) wᵐ` (residue in `[0, d)`) continues analytically to a
Δ-domain at `w = 1` with `g_R(w) = 1 − c √(1 − w) + O(1 − w)`, `c = v_R √(⟨u, 𝟙⟩ / (B d))`, `B = ½
⟨u, 𝔉″(𝟙)[v, v]⟩`. Proof: `y` continues across the circle off the `d`-th roots of unity
(`exists_local_extension_treeFunction_of_lt` with `norm_treeFunction_lt_one_of_pow_ne`), has the
Puiseux branch at `z = 1` (`exists_sqrt_continuation_treeFunction`), and `y_R(z) = z^{r_R}
g_R(z^d)`; then `Complex.exists_analyticOnNhd_deltaDomain_residue`. Here `Q` is proper with
irreducible mean matrix, `u` and `v` are strictly positive left and right fixed vectors of it, and
some production of positive probability has at least two references. Also `d > 0` is the period of
the sizes of positive mass from every rule, every such size from a rule `R` is congruent to `r_R`
modulo `d`, and `0 < θ < π/2`. -/
theorem exists_analyticOnNhd_deltaDomain_residueSeries (hQ : G.IsProperLaw Q)
    (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* G.meanMatrix Q = u) (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) {d : ℕ} (hd : 0 < d)
    (hper : ∀ R, sizePeriod (G.sizeSupport Q R) = d) {r : V → ℕ}
    (hres : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) (R : V) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ Gf : ℂ → ℂ, AnalyticOnNhd ℂ Gf (Complex.deltaDomain R₂ θ) ∧
      Set.EqOn Gf (Complex.residueSeries (fun n => (G.strataSum Q R n 1).toReal) d (r R % d))
        (Metric.ball 0 1) ∧
      (fun w => Gf w - (1 - ((v R * √((∑ T, u T) / (((∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2) *
          d)) : ℝ) : ℂ) * Complex.sqrt (1 - w))) =O[𝓝[Complex.deltaDomain R₂ θ] 1]
        fun w => 1 - w := by
  classical
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.evalReal 1 = 1 := isProbabilistic_offspringSystem hQ
  have hJ : (1 : ℝ) • F.jacobian 1 = G.meanMatrix Q := by
    rw [one_smul, F.jacobian_one]
    rfl
  have hfix : ∀ T, (1 : ℝ) * F.evalReal 1 T = (1 : V → ℝ) T := fun T => by rw [hF, one_mul]
  have hirr : ((1 : ℝ) • F.jacobian 1).IsIrreducible := by rw [hJ]; exact hM
  have hum' : u ᵥ* ((1 : ℝ) • F.jacobian 1) = u := by rw [hJ]; exact hum
  have hvm' : ((1 : ℝ) • F.jacobian 1) *ᵥ v = v := by rw [hJ]; exact hvm
  have : Nonempty V := ⟨R⟩
  have hrad : spectralRadius ℂ (((1 : ℝ) • F.jacobian 1).map Complex.ofReal) ≤ 1 :=
    (Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hirr hu hum').le
  set a : ℕ → ℝ := fun n => F.treeCoeff R n with hadef
  have ha0 : ∀ n, 0 ≤ a n := fun n => F.treeCoeff_nonneg R n
  have hs : Summable a := MonotonePolySystem.summable_treeCoeff_mul_pow (F := F) (ρ := 1)
    (τ := 1) zero_le_one (fun _ => zero_le_one) (fun T => by rw [hF]; simp) R |>.congr
      fun n => by simp [hadef]
  have hf : AnalyticOnNhd ℂ (Complex.residueSeries a d (r R % d)) (Metric.ball 0 1) := by
    have h := (Complex.hasFPowerSeriesOnBall_residueSeries (r R % d) hd ha0 hs).analyticOnNhd
    rwa [Metric.eball_ofReal] at h
  have hyf : ∀ z : ℂ, ‖z‖ < 1 →
      F.treeFunction z R = z ^ (r R % d) * Complex.residueSeries a d (r R % d) (z ^ d) :=
    fun z _ => treeFunction_eq_pow_mul_residueSeries hQ hd hres R z
  have hloc : ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ^ d ≠ 1 → ∃ ρ > 0, ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (Metric.ball z₀ ρ) ∧
        Set.EqOn (fun z => F.treeFunction z R) ψ (Metric.ball z₀ ρ ∩ Metric.ball 0 1) := by
    intro z₀ hz₀ hzd
    obtain ⟨ρ, hρ, ψ, hψ, heq⟩ :=
      MonotonePolySystem.exists_local_extension_treeFunction_of_lt (F := F) (τ := 1) one_pos
        (fun _ => one_pos) hfix hirr hrad hnl (by simpa using hz₀)
        (fun T => by simpa using norm_treeFunction_lt_one_of_pow_ne hQ hper hz₀ hzd T)
    exact ⟨ρ, hρ, fun z => ψ z R, fun z hz => (analyticAt_pi_iff.1 (hψ z hz)) R,
      fun z hz => congrFun (heq (by simpa using hz)) R⟩
  obtain ⟨r₁, hr₁, h, hha, hh0, -, r', hr', -, -, hfg⟩ :=
    MonotonePolySystem.exists_sqrt_continuation_treeFunction (F := F) (ρ := 1) (τ := 1) one_pos
      (fun _ => one_pos) hfix hirr hu hv hum' hvm' hnl
  have hhR : AnalyticOnNhd ℂ (fun x => h x R) (Metric.ball 0 r₁) := fun x hx =>
    (analyticAt_pi_iff.1 (hha x hx)) R
  have hyh : Set.EqOn (fun z => F.treeFunction z R)
      (fun z => 1 + Complex.sqrt (1 - z) * (fun x => h x R) (Complex.sqrt (1 - z)))
      (Metric.ball 1 r' ∩ Metric.ball 0 1) := fun z hz => by
    have := congrFun (hfg (by simpa using hz)) R
    simpa using this
  have hH : F.hessian 1 v = fun T => ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2) := by
    funext T
    simp [MonotonePolySystem.hessian]
    rfl
  set Hs : ℝ := ∑ T, u T * ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)
    with hHs
  have hdot1 : u ⬝ᵥ F.evalReal 1 = ∑ T, u T := by rw [hF, dotProduct_one]
  have hdotH : u ⬝ᵥ F.hessian 1 v = Hs := by rw [hH]; rfl
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hreal : √(2 * (u ⬝ᵥ F.evalReal 1) / (u ⬝ᵥ F.hessian 1 v)) * v R * (√(d : ℝ))⁻¹ =
      v R * √((∑ T, u T) / (Hs / 2 * d)) := by
    rw [hdot1, hdotH, show (∑ T, u T) / (Hs / 2 * d) = 2 * (∑ T, u T) / Hs / d by
      field_simp, Real.sqrt_div' _ hd']
    ring
  have hc : (fun x => h x R) 0 * ((√(d : ℝ) : ℝ) : ℂ)⁻¹ =
      -((v R * √((∑ T, u T) / (Hs / 2 * d)) : ℝ) : ℂ) := by
    rw [← hreal]
    simp only [hh0]
    push_cast
    ring
  obtain ⟨R₂, hR₂, Gf, hGf, hGeq, hO⟩ :=
    Complex.exists_analyticOnNhd_deltaDomain_residue hd hf hyf hloc hr₁ hr' hhR hyh hc hθ0 hθ
  refine ⟨R₂, hR₂, Gf, hGf, ?_, hO⟩
  rw [residueSeries_strataSum hQ R]
  exact hGeq

/-- The constants of the residue size law: with `d > 0`, `x = ⟨u, 𝟙⟩ > 0`, `B > 0`,
`d K d^{-3/2} = c / (2√π)` for `K = v_R √(x / (4π B))`, `c = v_R √(x / (B d))`. -/
theorem residue_constant {x B vR : ℝ} {d : ℕ} (hx : 0 < x) (hB : 0 < B) (hd : 0 < d) :
    (d : ℝ) * (vR * √(x / (4 * Real.pi * B))) * (d : ℝ) ^ (-(3 / 2) : ℝ) =
      vR * √(x / (B * d)) / (2 * √Real.pi) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hπ := Real.pi_pos
  have h1 : (d : ℝ) ^ (-(3 / 2) : ℝ) = (d : ℝ)⁻¹ * (√d)⁻¹ := by
    rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hd', Real.rpow_neg_one,
      Real.rpow_neg hd'.le, ← Real.sqrt_eq_rpow]
  have h2 : √(x / (4 * Real.pi * B)) = √x / (2 * √Real.pi * √B) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num)]
    congr 2
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : √(x / (B * d)) = √x / (√B * √d) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hB.le]
  have hsd : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hd'.le
  have hsd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd'
  have hsB : 0 < √B := Real.sqrt_pos.2 hB
  have hsπ : 0 < √Real.pi := Real.sqrt_pos.2 hπ
  rw [h1, h2, h3]
  field_simp

/-- **(c) of the residue-class size law, the asymptotic along a residue class.** With the period `d`
and residues `r` of `exists_period_residues`, the mass of size `r_R + d m` from `R` is `~ d v_R
√(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}`, `n = r_R + d m`, `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩`. Derived from
`exists_analyticOnNhd_deltaDomain_residueSeries` and the library's one-point square-root transfer
for the residue series. Here `Q` is proper with irreducible mean matrix, `u` and `v` are strictly
positive left and right fixed vectors of it, and some production of positive probability has at
least two references. -/
theorem isEquivalent_strataSum_residue_class (hQ : G.IsProperLaw Q)
    (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* G.meanMatrix Q = u) (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) {d : ℕ} (hd : 0 < d)
    (hper : ∀ R, sizePeriod (G.sizeSupport Q R) = d) {r : V → ℕ}
    (hres : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) (R : V) :
    IsEquivalent atTop (fun m : ℕ => (G.strataSum Q R (r R + d * m) 1).toReal)
      (fun m : ℕ => d * (v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) *
        ((r R + d * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  classical
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.evalReal 1 = 1 := isProbabilistic_offspringSystem hQ
  have hH : F.hessian 1 v = fun T => ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2) := by
    funext T
    simp [MonotonePolySystem.hessian]
    rfl
  obtain ⟨R0, p0, hp0, hdeg⟩ := hnl
  have hHpos : 0 < ∑ T, u T * ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2) := by
    refine Finset.sum_pos' (fun T _ => mul_nonneg (hu T).le ?_) ⟨R0, Finset.mem_univ _,
      mul_pos (hu R0) ?_⟩
    · have := MonotonePolySystem.hessian_nonneg (F := F) (y := 1) (fun _ => one_pos) hv T
      rwa [hH] at this
    · have := MonotonePolySystem.hessian_pos (F := F) (y := 1) (fun _ => one_pos) hv
        (R := R0) (k := p0) hp0 hdeg
      rwa [hH] at this
  have hsum : 0 < ∑ T, u T := Finset.sum_pos (fun T _ => hu T) ⟨R0, Finset.mem_univ _⟩
  set B : ℝ := (∑ T, u T * ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2
    with hB
  have hBpos : 0 < B := by positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℝ := v R * √((∑ T, u T) / (B * d)) with hc
  have hcpos : 0 < c := mul_pos (hv R) (Real.sqrt_pos.2 (by positivity))
  obtain ⟨R₂, hR₂, Gf, hGf, hGeq, hO⟩ := exists_analyticOnNhd_deltaDomain_residueSeries hQ hM hu hv
    hum hvm ⟨R0, p0, hp0, hdeg⟩ hd hper hres R (θ := Real.pi / 4) (by positivity)
    (by linarith [Real.pi_pos])
  have ha0 : ∀ n, 0 ≤ (G.strataSum Q R n 1).toReal := fun n => ENNReal.toReal_nonneg
  have hs : Summable fun n => (G.strataSum Q R n 1).toReal := by
    have := MonotonePolySystem.summable_treeCoeff_mul_pow (F := F) (ρ := 1) (τ := 1)
      zero_le_one (fun _ => zero_le_one) (fun T => by rw [hF]; simp) R
    simpa [toReal_strataSum_eq_treeCoeff_offspringSystem hQ.1] using this
  have h1 := Complex.isEquivalent_residue_of_deltaDomain (r R % d) hd ha0 hs hR₂ (by positivity)
    (by linarith [Real.pi_pos]) hcpos hGf hGeq hO
  have h2 := Real.isEquivalent_of_residue_const (K := v R * √((∑ T, u T) / (4 * Real.pi * B)))
    (r R % d) hd (residue_constant hsum hBpos hd) h1
  have hq : r R % d + d * (r R / d) = r R := Nat.mod_add_div _ _
  have h3 := h2.comp_tendsto (tendsto_add_atTop_nat (r R / d))
  have hm : ∀ m : ℕ, r R % d + d * (m + r R / d) = r R + d * m := fun m => by
    calc r R % d + d * (m + r R / d) = (r R % d + d * (r R / d)) + d * m := by ring
      _ = r R + d * m := by rw [hq]
  refine h3.congr_left (.of_forall fun m => ?_) |>.congr_right (.of_forall fun m => ?_)
  · simp only [Function.comp_apply, hm]
  · simp only [Function.comp_apply, hm]

/-- **The size law on residue classes.** At a proper law with irreducible mean matrix `M`, strictly
positive fixed vectors `u ᵥ* M = u`, `M *ᵥ v = v` and a nonlinear production of positive
probability: (a) the period `d > 0` of the sizes is the same at every rule; (b) residues `r_R` with
`S_R ⊆ r_R + dℤ`, `S_R` the set of sizes of positive mass from `R`, and the production congruences;
(c) the mass of a size outside the class of `r_R` is zero, and along the class it is
`~ d v_R √(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}`, with `B = ½ u·𝔉″(𝟙)[v, v]`, `𝔉` the offspring system of the
law. -/
theorem residueSizeLaw (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) :
    ∃ d : ℕ, 0 < d ∧ (∀ R, sizePeriod (G.sizeSupport Q R) = d) ∧
      ∃ r : V → ℕ, (∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) ∧
        (∀ R (p : G.Production R), 0 < Q R p →
          r R ≡ 1 + ∑ S, G.mult R p S * r S [MOD d]) ∧
        (∀ R n, ¬ n ≡ r R [MOD d] → G.strataSum Q R n 1 = 0) ∧
        ∀ R, IsEquivalent atTop (fun m : ℕ => (G.strataSum Q R (r R + d * m) 1).toReal)
          (fun m : ℕ => d * (v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T *
            ∑ p : G.Production T, Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 -
              ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) * ((r R + d * m : ℕ) : ℝ) ^
              (-(3 / 2 : ℝ)))) := by
  obtain ⟨d, hd, hper, r, hres, hcong⟩ := exists_period_residues hQ hM hu hum hnl
  refine ⟨d, hd, hper, r, hres, hcong, fun R n hn => ?_, fun R => ?_⟩
  · exact strataSum_eq_zero_of_not_mem fun hmem => hn (hres R n hmem)
  · exact isEquivalent_strataSum_residue_class hQ hM hu hv hum hvm hnl hd hper hres R

/-- **The size law at period one.** At a proper law with irreducible mean matrix `M`, strictly
positive fixed vectors `u ᵥ* M = u`, `M *ᵥ v = v` and a nonlinear production of positive
probability, when the size period is `1` at every rule, the mass of size `n` from `R` is
`~ v_R √(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}` along `n`, with `B = ½ u·𝔉″(𝟙)[v, v]`, `𝔉` the offspring system
of the law. -/
theorem residueSizeLaw_isEquivalent_of_period_one (hQ : G.IsProperLaw Q)
    (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* G.meanMatrix Q = u) (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    (hper : ∀ R, sizePeriod (G.sizeSupport Q R) = 1) {r : V → ℕ}
    (hres : ∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD 1]) (R : V) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
      (fun n : ℕ => v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h := isEquivalent_strataSum_residue_class hQ hM hu hv hum hvm hnl Nat.one_pos hper hres R
  refine isEquivalent_of_shift (r R) ?_
  simpa using h

/-- **The size law on residue classes, with the asymptotic at period one.** The conclusion of
`residueSizeLaw` and, when the period is `1`, the aperiodic form of the asymptotic along `n`. Here
`Q` is proper with irreducible mean matrix, `u` and `v` are strictly positive left and right fixed
vectors of it, and some production of positive probability has at least two references. -/
theorem residueSizeLaw_book (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) :
    let B : ℝ := (∑ T, u T * ∑ p : G.Production T, Q T p *
      ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2
    ∃ d : ℕ, 0 < d ∧ (∀ R, sizePeriod (G.sizeSupport Q R) = d) ∧
      (∀ R n, n ∈ G.sizeSupport Q R → n + 1 ∈ G.sizeSupport Q R → d = 1) ∧
      (∃ r : V → ℕ, (∀ R, ∀ n ∈ G.sizeSupport Q R, n ≡ r R [MOD d]) ∧
        (∀ R (p : G.Production R), 0 < Q R p → r R ≡ 1 + ∑ S, G.mult R p S * r S [MOD d]) ∧
        (∀ R n, ¬ n ≡ r R [MOD d] → G.strataSum Q R n 1 = 0) ∧
        ∀ R, IsEquivalent atTop
          (fun m : ℕ => (G.strataSum Q R (r R + d * m) 1).toReal)
          (fun m : ℕ => d * (v R * √((∑ T, u T) / (4 * Real.pi * B)) *
            ((r R + d * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))) ∧
      (d = 1 → ∀ R, IsEquivalent atTop
        (fun n : ℕ => (G.strataSum Q R n 1).toReal)
        (fun n : ℕ => v R * √((∑ T, u T) / (4 * Real.pi * B)) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  exact (fun ⟨d, hd, hper, r, hres, hrest⟩ => ⟨d, hd, hper, fun R n hn hn1 => (hper R) ▸
    Nat.cast_eq_one.mp (Int.eq_one_of_dvd_one (Nat.cast_nonneg _)
      ((add_sub_cancel_left (n : ℤ) 1) ▸ (Nat.cast_succ (R := ℤ) n).symm ▸
        ((dvd_sizePeriod_iff _ _).mp dvd_rfl (n + 1) hn1 n hn))),
      ⟨r, hres, hrest⟩, fun hd1 => by
        subst hd1
        exact fun R => residueSizeLaw_isEquivalent_of_period_one hQ hM hu hv hum hvm hnl
          hper hres R⟩)
    (residueSizeLaw hQ hM hu hv hum hvm hnl)

end Hyps

end Skeleton

end PricedGrammars
