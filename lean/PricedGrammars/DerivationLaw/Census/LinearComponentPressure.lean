/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.EntropyRate
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronRootDerivative
import PricedGrammars.DerivationLaw.Census.ClosedRuleSetCensus
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StayMassPressureBounds
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The pressure of a closed set of linear rules, and its entropy as an entropy rate

Take a set `C` of rules, closed under references, in which every rule reaches every rule and every
production carries at most one reference. At strictly positive rows `Q` and a real order `β` the
pressure from a rule of `C` is the logarithm of the spectral radius `ρ` of the powered transfer
matrix on `C`. That matrix is irreducible, so `ρ` is differentiable in the order, and its derivative
is read off the left and right Perron vectors `u` and `v`, normalised by `Σ u v = 1`.

The entropy of the pressure, `h(β) = 𝒫(β) − β𝒫'(β)`, is then an average of finite entropies. At a
rule `R` the numbers `Q(p|R)^β v(p) / (ρ v(R))`, with `v(p)` the entry of `v` at the rule that `p`
references and `0` where `p` references none, add up to one over the productions of `R`. The
entropy `h(β)` is the sum over `C` of `u(R) v(R)` times the entropy of the row at `R`. It is zero
exactly when every rule of `C` has exactly one production with a reference: the rules then form one
cycle with no choice of the next rule.

For one rule that references only itself the powered transfer matrix is one number, the powered mass
of the referencing productions, and `h(β)` is the entropy of their normalised powered rows.

## Main results

* `Skeleton.exists_perronVectors_pressure_eq_log` — the pressure, its derivative and its entropy
  from a rule of a closed set of linear rules, with the case of zero entropy.
* `Skeleton.pressure_eq_log_sum_rpow_of_selfReference` — the pressure and its entropy from one
  linear rule that references only itself.
* `Skeleton.exists_perronVectors_pressure_eq_log_of_reach` — the first statement for a whole
  skeleton, from which it is carried.
* `Skeleton.map_sum_mult_mul` — a linear production carries a function of a vector through the one
  entry it references.
* `Skeleton.sum_mul_entropy_eigenRows_eq` — the average entropy of the eigen-rows against `u v`.

## Modeling decisions

* **Any strictly positive rows**, proper or not; the output of a priced grammar is one.
* **Every real order**, negative orders included.
* **The set is a finite set `C` of rules** with two hypotheses: its productions reference rules of
  `C` only, and every rule of `C` reaches every rule of `C` in one or more steps. The other rules of
  the skeleton are arbitrary and may reference `C`.
* **The entry that a production carries** is written `Σ_S c_p(S) v(S)`, which for a production with
  at most one reference is `v` at the rule it references, or zero.
* **One linear rule.** Its pressure is `SelfLoopCensus.pressure_eq_log`, the growth rate of a
  geometric census; the Perron vectors are used for its entropy only.
* **No chain is formed.** The rows with entries `Q(p|R)^β v(p) / (ρ v(R))` are read and nothing is
  installed.

## Scope

A closed set of linear rules that all reach one another, on a productive skeleton. A component that
references rules outside itself is not treated, and neither are several components.

## Tags

skeleton, pressure, linear component, spectral radius, Perron vector, entropy rate, census
-/

@[expose] public section

open Filter Topology Matrix

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V]

/-- **A linear production carries a function of a vector through the one entry it references**: if
`p` carries at most one reference and `f 0 = 0`, then `f (Σ_S c_p(S) v(S)) = Σ_S c_p(S) f(v(S))`. -/
theorem map_sum_mult_mul {G : Skeleton V} {R : V} {p : G.Production R}
    (hp : ∑ S, G.mult R p S ≤ 1) (v : V → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    f (∑ S, (G.mult R p S : ℝ) * v S) = ∑ S, (G.mult R p S : ℝ) * f (v S) := by
  classical
  by_cases h : ∃ T, G.mult R p T ≠ 0
  · obtain ⟨T, hT⟩ := h
    have hle := Finset.sum_erase_add Finset.univ (fun S => G.mult R p S) (Finset.mem_univ T)
    have h1 : G.mult R p T = 1 := by omega
    have h0 : ∀ S, S ≠ T → G.mult R p S = 0 := fun S hS => by
      have := Finset.single_le_sum (f := fun S => G.mult R p S) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hS, Finset.mem_univ S⟩)
      omega
    have hsum : ∀ g : V → ℝ, ∑ S, (G.mult R p S : ℝ) * g S = g T := fun g => by
      rw [Finset.sum_eq_single T (fun S _ hS => by rw [h0 S hS]; simp) (by simp), h1]; simp
    rw [hsum, hsum]
  · push Not at h
    simp [h, hf]

variable [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- For rows `Q`, an order `β`, a vector `v` over the rules and a rule `R`: the powered transfer
matrix of `Q` at `β` applied to `v` is at `R` the sum over the productions `p` of `R` of
`Q(p|R)^β Σ_S c_p(S) v(S)`. -/
private theorem poweredMatrix_mulVec_eq_sum (Q : G.ProdFun) (β : ℝ) (v : V → ℝ) (R : V) :
    (G.poweredMatrix Q β *ᵥ v) R = ∑ p, Q R p ^ β * ∑ S, (G.mult R p S : ℝ) * v S := by
  classical
  simp only [Matrix.mulVec, dotProduct, poweredMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring

omit [DecidableEq V] in
/-- **The average entropy of the eigen-rows of a linear skeleton.** Let every production carry at
most one reference, `Q` be strictly positive rows, `u` a left and `v` a strictly positive right
eigenvector of the powered transfer matrix at `β` with the eigenvalue `ρ ≠ 0`, and `Σ u v = 1`.
With `v(p) = Σ_S c_p(S) v(S)`, the sum over `R` of `u(R) v(R)` times the entropy of the numbers
`Q(p|R)^β v(p) / (ρ v(R))` is `log ρ − (β/ρ) Σ_R u(R) Σ_p Q(p|R)^β log Q(p|R) v(p)`. -/
theorem sum_mul_entropy_eigenRows_eq {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hlin : ∀ R (p : G.Production R), ∑ S, G.mult R p S ≤ 1) {β ρ : ℝ} (hρ : ρ ≠ 0)
    {u v : V → ℝ} (hv : ∀ R, 0 < v R) (hul : u ᵥ* G.poweredMatrix Q β = ρ • u)
    (hvr : ∀ R, (G.poweredMatrix Q β *ᵥ v) R = ρ * v R) (huv : ∑ R, u R * v R = 1) :
    ∑ R, u R * v R * InformationTheory.EntropyRate.entropy
        (fun p => Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) / (ρ * v R)) =
      Real.log ρ - β / ρ *
        ∑ R, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * ∑ S, (G.mult R p S : ℝ) * v S := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ∀ R, G.Production R → ℝ, ∀ R p, c R p = ∑ S, (G.mult R p S : ℝ) * v S :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ∀ R, G.Production R → ℝ, ∀ R p, T R p = Q R p ^ β * c R p / (ρ * v R) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hc]
  have hTR : ∀ R, (fun p => Q R p ^ β * c R p / (ρ * v R)) = T R := fun R =>
    funext fun p => (hT R p).symm
  simp only [hTR]
  have hρv : ∀ R, ρ * v R ≠ 0 := fun R => mul_ne_zero hρ (hv R).ne'
  have hcar : ∀ R (p : G.Production R), 0 ≤ c R p := fun R p => by
    rw [hc]; exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S).le
  have hTsum : ∀ R, ∑ p, T R p = 1 := fun R => by
    simp only [hT, hc]
    rw [← Finset.sum_div, ← poweredMatrix_mulVec_eq_sum, hvr R, div_self (hρv R)]
  have hterm : ∀ R (p : G.Production R),
      u R * v R * (T R p * Real.log (T R p)) =
        β / ρ * (u R * (Q R p ^ β * Real.log (Q R p) * c R p)) +
        1 / ρ * (u R * (Q R p ^ β * ∑ S, (G.mult R p S : ℝ) * (v S * Real.log (v S)))) -
        (Real.log ρ + Real.log (v R)) * (u R * v R) * T R p := by
    intro R p
    rw [← map_sum_mult_mul (hlin R p) v (fun t => t * Real.log t) (by simp), ← hc]
    have hvR := (hv R).ne'
    rcases (hcar R p).eq_or_lt with h | h
    · simp [hT, ← h]
    · have ha : 0 < Q R p ^ β := Real.rpow_pos_of_pos (hQ R p) β
      have hlog : Real.log (T R p) = β * Real.log (Q R p) +
          Real.log (c R p) - (Real.log ρ + Real.log (v R)) := by
        rw [hT, Real.log_div (mul_pos ha h).ne' (hρv R),
          Real.log_mul ha.ne' h.ne', Real.log_mul hρ hvR, Real.log_rpow (hQ R p)]
      rw [hlog, hT]
      field_simp
  have hmid : ∑ R, u R * ∑ p, Q R p ^ β * ∑ S, (G.mult R p S : ℝ) * (v S * Real.log (v S)) =
      ρ * ∑ S, u S * v S * Real.log (v S) := by
    simp only [← poweredMatrix_mulVec_eq_sum]
    change u ⬝ᵥ (G.poweredMatrix Q β *ᵥ fun S => v S * Real.log (v S)) = _
    rw [Matrix.dotProduct_mulVec, hul, smul_dotProduct, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  have h1 : ∀ R, u R * v R * InformationTheory.EntropyRate.entropy (T R) =
      -(β / ρ * (u R * ∑ p, Q R p ^ β * Real.log (Q R p) * c R p)) -
      1 / ρ * (u R * ∑ p, Q R p ^ β * ∑ S, (G.mult R p S : ℝ) * (v S * Real.log (v S))) +
      (Real.log ρ * (u R * v R) + u R * v R * Real.log (v R)) := by
    intro R
    have h2 := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hterm R p
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hTsum R] at h2
    rw [InformationTheory.EntropyRate.entropy, mul_neg, h2]
    ring
  rw [Finset.sum_congr rfl fun R _ => h1 R, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hmid, huv]
  field_simp
  ring

/-- **The pressure of a skeleton of linear rules that all reach one another**: the statement of
`exists_perronVectors_pressure_eq_log` where the set is all of the rules. Here `G` is productive and
`Q` is strictly positive. -/
theorem exists_perronVectors_pressure_eq_log_of_reach [Nonempty V] (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hlin : ∀ R (p : G.Production R), ∑ S, G.mult R p S ≤ 1) (hirr : ∀ R S, ReachByStep G R S)
    (s : V) (β : ℝ) :
    ∃ u v : V → ℝ, 0 < (G.poweredMatrix Q β).realRadius ∧ (∀ R, 0 < u R) ∧ (∀ R, 0 < v R) ∧
      (∀ S, (u ᵥ* G.poweredMatrix Q β) S = (G.poweredMatrix Q β).realRadius * u S) ∧
      (∀ R, (G.poweredMatrix Q β *ᵥ v) R = (G.poweredMatrix Q β).realRadius * v R) ∧
      ∑ R, u R * v R = 1 ∧
      G.pressure Q s β = ((Real.log (G.poweredMatrix Q β).realRadius : ℝ) : EReal) ∧
      HasDerivAt (G.realPressure Q s)
        ((∑ R, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * ∑ S, (G.mult R p S : ℝ) * v S) /
          (G.poweredMatrix Q β).realRadius) β ∧
      (∀ R, ∑ p, Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) /
        ((G.poweredMatrix Q β).realRadius * v R) = 1) ∧
      G.tangentIntercept Q s β = ∑ R, u R * v R * InformationTheory.EntropyRate.entropy
        (fun p => Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) /
          ((G.poweredMatrix Q β).realRadius * v R)) ∧
      0 ≤ G.tangentIntercept Q s β ∧
      (G.tangentIntercept Q s β = 0 ↔ ∀ R, ∃! p : G.Production R, ∃ S, G.mult R p S ≠ 0) := by
  classical
  let M : ℝ → Matrix V V ℝ := fun x => G.poweredMatrix Q x
  have hMnn : ∀ x i j, 0 ≤ M x i j :=
    fun x => SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hQ R p).le) x
  have hMirr : ∀ x, (M x).IsIrreducible := fun x =>
    (Matrix.isIrreducible_iff_exists_pow_pos (hMnn x)).2 fun i j => by
      obtain ⟨k, hk, hk'⟩ := PathClassPressure.exists_pow_pos_of_reach hQ x (hirr i j)
      exact ⟨k, Nat.pos_of_ne_zero hk, hk'⟩
  have hvecR : ∀ x (v : V → ℝ) R,
      (M x *ᵥ v) R = ∑ p, Q R p ^ x * ∑ S, (G.mult R p S : ℝ) * v S := by
    exact fun x v R => poweredMatrix_mulVec_eq_sum Q x v R
  have hval : ∀ x, G.pressure Q s x = ((Real.log (M x).realRadius : ℝ) : EReal) ∧
      0 < (M x).realRadius := by
    intro x
    have hpre : G.IsPreconditioned s := fun R =>
      (G.reach_iff_eq_or_reach).2 (Or.inr (hirr s R))
    have hD := componentRadius_downClosure_of_isPreconditioned hpre (M x)
    have h := pressure_eq_log_componentRadius_of_isPathClassFrom hprod hQ (s := s)
      (fun R _ p => hlin R p) (fun hac => (isAcyclicComponent_iff_not_reach_self G s).1
        (hac s ((mem_downClosure G s s).2 (Or.inl rfl))) (hirr s s)) x
    rw [← hD]
    exact ⟨h.2, h.1⟩
  have hreal : G.realPressure Q s = fun x => Real.log (M x).realRadius :=
    funext fun x => congrArg EReal.toReal (hval x).1
  -- Perron vectors at every order
  have hperron : ∀ x, ∃ u v : V → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      (∀ j, (u ᵥ* M x) j = (M x).realRadius * u j) ∧
      (∀ i, (M x *ᵥ v) i = (M x).realRadius * v i) ∧ ∑ i, u i * v i = 1 := by
    intro x
    obtain ⟨u, v, r, hu, hv, hr, h1, h2, h3, h4⟩ := Matrix.exists_perron_pair (hMirr x)
    have : (M x).realRadius = r := by
      rw [Matrix.realRadius, h4, ENNReal.toReal_ofReal hr.le]
    exact ⟨u, v, hu, hv, by rwa [this], by rwa [this], h3⟩
  obtain ⟨u, v, hu, hv, hul, hvr, huv⟩ := hperron β
  -- a linear production carries a vector through the one entry it references
  let carried : ∀ R, G.Production R → ℝ := fun R p => ∑ S, (G.mult R p S : ℝ) * v S
  set ρ := (M β).realRadius with hρdef
  have hρ : 0 < ρ := (hval β).2
  let T : ∀ R, G.Production R → ℝ := fun R p => Q R p ^ β * carried R p / (ρ * v R)
  -- the derivative of the matrix
  let D : Matrix V V ℝ := Matrix.of fun R S =>
    ∑ p, Q R p ^ β * Real.log (Q R p) * (G.mult R p S : ℝ)
  have hMder : ∀ i j, HasDerivAt (fun x => M x i j) (D i j) β := by
    intro i j
    simp only [M, D, poweredMatrix_apply, Matrix.of_apply]
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.mul_const ?_ _
    have h := (hasDerivAt_id β).const_rpow (hQ i p)
    simpa [mul_comm] using h
  have hρder : HasDerivAt (fun x => (M x).realRadius) (u ⬝ᵥ (D *ᵥ v)) β :=
    Matrix.hasDerivAt_realRadius (Eventually.of_forall hMirr) hMder hu hv
      (funext fun j => hul j) (funext fun i => hvr i) huv
  have hDv : u ⬝ᵥ (D *ᵥ v) = ∑ R, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * carried R p := by
    refine Finset.sum_congr rfl fun R _ => ?_
    congr 1
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, carried, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  have hPder : HasDerivAt (G.realPressure Q s)
      ((∑ R, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * carried R p) / ρ) β := by
    rw [hreal, ← hDv]; exact hρder.log hρ.ne'
  have hul' : u ᵥ* M β = ρ • u := funext fun j => hul j
  have hcar : ∀ R (p : G.Production R), 0 ≤ carried R p := fun R p =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S).le
  have hcarpos : ∀ R (p : G.Production R), (∃ S, G.mult R p S ≠ 0) → 0 < carried R p := by
    rintro R p ⟨S, hS⟩
    exact Finset.sum_pos' (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S).le)
      ⟨S, Finset.mem_univ S, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hS)) (hv S)⟩
  have hT0 : ∀ R p, 0 ≤ T R p := fun R p =>
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hQ R p).le β) (hcar R p)) (mul_pos hρ (hv R)).le
  have hTsum : ∀ R, ∑ p, T R p = 1 := by
    intro R
    simp only [T]
    rw [← Finset.sum_div, ← hvecR β v R, hvr R, div_self (mul_pos hρ (hv R)).ne']
  have hT1 : ∀ R p, T R p ≤ 1 := fun R p => by
    rw [← hTsum R]
    exact Finset.single_le_sum (fun p _ => hT0 R p) (Finset.mem_univ p)
  have hgap : G.tangentIntercept Q s β =
      ∑ R, u R * v R * InformationTheory.EntropyRate.entropy (T R) := by
    have h : ∑ R, u R * v R * InformationTheory.EntropyRate.entropy (T R) =
        Real.log ρ - β / ρ * ∑ R, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * carried R p :=
      sum_mul_entropy_eigenRows_eq hQ hlin hρ.ne' hv hul' hvr huv
    rw [G.tangentIntercept_eq, ConvexPressure.gap_eq_of_hasDerivAt hPder, hreal, h]
    change Real.log ρ - _ = _
    ring
  have hent0 : ∀ R, 0 ≤ InformationTheory.EntropyRate.entropy (T R) := fun R =>
    InformationTheory.EntropyRate.entropy_nonneg (hT0 R) (hT1 R)
  have hTpos : ∀ R p, (∃ S, G.mult R p S ≠ 0) → 0 < T R p := fun R p h =>
    div_pos (mul_pos (Real.rpow_pos_of_pos (hQ R p) β) (hcarpos R p h)) (mul_pos hρ (hv R))
  have hTzero : ∀ R p, (¬ ∃ S, G.mult R p S ≠ 0) → T R p = 0 := by
    intro R p h
    push Not at h
    simp [T, carried, h]
  refine ⟨u, v, hρ, hu, hv, hul, hvr, huv, (hval β).1, hPder, hTsum, hgap, ?_, ?_⟩
  · rw [hgap]
    exact Finset.sum_nonneg fun R _ => mul_nonneg (mul_pos (hu R) (hv R)).le (hent0 R)
  · rw [hgap, Finset.sum_eq_zero_iff_of_nonneg fun R _ =>
      mul_nonneg (mul_pos (hu R) (hv R)).le (hent0 R)]
    constructor
    · intro h R
      have hR := (mul_eq_zero.1 (h R (Finset.mem_univ R))).resolve_left
        (mul_pos (hu R) (hv R)).ne'
      obtain ⟨p, h1⟩ :=
        (InformationTheory.EntropyRate.entropy_eq_zero_iff (hT0 R) (hTsum R)).1 hR
      have hp : ∃ S, G.mult R p S ≠ 0 := by
        by_contra hno
        exact zero_ne_one ((hTzero R p hno).symm.trans h1)
      refine ⟨p, hp, fun q hq => ?_⟩
      by_contra hqp
      have hlt : T R p < 1 := by
        rw [← hTsum R]
        exact Finset.single_lt_sum hqp (Finset.mem_univ p) (Finset.mem_univ q) (hTpos R q hq)
          fun k _ _ => hT0 R k
      exact hlt.ne h1
    · intro h R _
      obtain ⟨p, hp, huniq⟩ := h R
      have hz : ∀ q, q ≠ p → T R q = 0 := fun q hq =>
        hTzero R q fun hS => hq (huniq q hS)
      have h1 : T R p = 1 := by
        rw [← hTsum R]
        exact (Finset.sum_eq_single p (fun q _ hq => hz q hq) (by simp)).symm
      rw [(InformationTheory.EntropyRate.entropy_eq_zero_iff (hT0 R) (hTsum R)).2 ⟨p, h1⟩,
        mul_zero]

/-- **The pressure of a closed set of linear rules.** Let `C` be a set of rules of a productive
skeleton whose productions reference rules of `C` only, each at most one, every rule of `C` reaching
every rule of `C`; let `Q` be strictly positive rows, `s ∈ C` and `β` real. Write `M` for the
powered transfer matrix of `Q` at `β` and `ρ` for its spectral radius on `C`. Then `ρ > 0` and there
are vectors `u` and `v`, strictly positive on `C`, with `Σ_R u(R) M(R, S) = ρ u(S)`,
`Σ_S M(R, S) v(S) = ρ v(R)` and `Σ u v = 1`, all sums over `C`, such that: the pressure from `s` is
`log ρ`; it is differentiable at `β` with derivative
`(1/ρ) Σ_R u(R) Σ_p Q(p|R)^β log Q(p|R) v(p)`, where `v(p) = Σ_S c_p(S) v(S)`; at every rule `R` of
`C` the numbers `Q(p|R)^β v(p) / (ρ v(R))` add up to one; and `h(β) = 𝒫(β) − β𝒫'(β)` is
`Σ_R u(R) v(R)` times the entropy of that row. It is nonnegative, and zero exactly when every rule
of `C` has exactly one production with a reference. -/
theorem exists_perronVectors_pressure_eq_log {C : Finset V}
    (hcl : ∀ R ∈ C, ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ C) (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hlin : ∀ R ∈ C, ∀ p : G.Production R, ∑ S, G.mult R p S ≤ 1)
    (hirr : ∀ R ∈ C, ∀ S ∈ C, ReachByStep G R S) {s : V} (hs : s ∈ C) (β : ℝ) :
    ∃ u v : V → ℝ, 0 < (G.poweredMatrix Q β).componentRadius C ∧
      (∀ R ∈ C, 0 < u R) ∧ (∀ R ∈ C, 0 < v R) ∧
      (∀ S ∈ C, ∑ R ∈ C, u R * G.poweredMatrix Q β R S =
        (G.poweredMatrix Q β).componentRadius C * u S) ∧
      (∀ R ∈ C, ∑ S ∈ C, G.poweredMatrix Q β R S * v S =
        (G.poweredMatrix Q β).componentRadius C * v R) ∧
      ∑ R ∈ C, u R * v R = 1 ∧
      G.pressure Q s β = ((Real.log ((G.poweredMatrix Q β).componentRadius C) : ℝ) : EReal) ∧
      HasDerivAt (G.realPressure Q s)
        ((∑ R ∈ C, u R * ∑ p, Q R p ^ β * Real.log (Q R p) * ∑ S, (G.mult R p S : ℝ) * v S) /
          (G.poweredMatrix Q β).componentRadius C) β ∧
      (∀ R ∈ C, ∑ p, Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) /
        ((G.poweredMatrix Q β).componentRadius C * v R) = 1) ∧
      G.tangentIntercept Q s β = ∑ R ∈ C, u R * v R * InformationTheory.EntropyRate.entropy
        (fun p => Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * v S) /
          ((G.poweredMatrix Q β).componentRadius C * v R)) ∧
      0 ≤ G.tangentIntercept Q s β ∧
      (G.tangentIntercept Q s β = 0 ↔
        ∀ R ∈ C, ∃! p : G.Production R, ∃ S, G.mult R p S ≠ 0) := by
  classical
  let f : C → V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hc : ∀ (w : C) (p : G.Production (f w)) T, G.mult (f w) p T ≠ 0 → ∃ w', f w' = T :=
    fun w p T h => ⟨⟨T, hcl w.1 w.2 p T h⟩, rfl⟩
  have hQ' : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  have : Nonempty C := ⟨⟨s, hs⟩⟩
  let Q' : (G.comapRules f).ProdFun := fun w p => Q (f w) p
  have hsum : ∀ g : V → ℝ, ∑ w : C, g (f w) = ∑ R ∈ C, g R := fun g => Finset.sum_coe_sort C g
  have hlin' : ∀ w (p : (G.comapRules f).Production w), ∑ j, (G.comapRules f).mult w p j ≤ 1 := by
    intro w p
    refine le_trans ?_ (hlin w.1 w.2 p)
    change ∑ j : C, G.mult w.1 p j.1 ≤ _
    rw [Finset.sum_coe_sort C fun S => G.mult w.1 p S]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_perronVectors_pressure_eq_log_of_reach (G := G.comapRules f) (Q := Q')
      (productive_comapRules f hprod) (fun w p => hQ (f w) p) hlin'
      (fun w w' => reachByStep_comapRules hf hc (hirr w.1 w.2 w'.1 w'.2)) ⟨s, hs⟩ β
  rw [← pressure_comapRules hf hc hQ' ⟨s, hs⟩ β] at h7
  rw [← realPressure_comapRules hf hc hQ' ⟨s, hs⟩] at h8
  rw [tangentIntercept_eq, ← realPressure_comapRules hf hc hQ' ⟨s, hs⟩, ← tangentIntercept_eq]
    at h10 h11 h12
  -- the two readings of the radius agree, through the pressure
  have hdown : Condensation.downClosure G s = C := by
    ext R
    rw [mem_downClosure]
    constructor
    · rintro (h | h)
      · rw [h]; exact hs
      · induction h with
        | single hR => obtain ⟨p, hp⟩ := hR; exact hcl s hs p _ hp
        | tail _ hR ih => obtain ⟨p, hp⟩ := hR; exact hcl _ ih p _ hp
    · exact fun h => Or.inr (hirr s hs R h)
  have hrad := pressure_eq_log_componentRadius_of_isPathClassFrom hprod hQ (s := s)
    (fun R hR p => hlin R (hdown ▸ hR) p) (fun hac => (isAcyclicComponent_iff_not_reach_self G s).1
      (hac s ((mem_downClosure G s s).2 (Or.inl rfl))) (hirr s hs s hs)) β
  rw [hdown] at hrad
  have hρ : ((G.comapRules f).poweredMatrix Q' β).realRadius =
      (G.poweredMatrix Q β).componentRadius C := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 hrad.1) ?_
    exact EReal.coe_injective (h7.symm.trans hrad.2)
  rw [hρ] at h1 h7 h8
  simp only [hρ] at h4 h5 h9 h10
  -- the vectors, extended by zero
  let ext : (C → ℝ) → V → ℝ := fun x R => if h : R ∈ C then x ⟨R, h⟩ else 0
  have hext : ∀ (x : C → ℝ) (w : C), ext x (f w) = x w := fun x w => dif_pos w.2
  have hcar : ∀ (w : C) (p : G.Production (f w)),
      ∑ j, ((G.comapRules f).mult w p j : ℝ) * v j = ∑ S, (G.mult (f w) p S : ℝ) * ext v S := by
    intro w p
    rw [← Finset.sum_subset (Finset.subset_univ C) fun S _ hS => by
      rw [show G.mult (f w) p S = 0 by by_contra h; exact hS (hcl w.1 w.2 p S h), Nat.cast_zero,
        zero_mul], ← hsum]
    exact Finset.sum_congr rfl fun j _ => by rw [hext]
  have hent : ∀ w w' : C, (G.comapRules f).poweredMatrix Q' β w w' =
      G.poweredMatrix Q β (f w) (f w') := fun w w' => by
    simp only [poweredMatrix_apply]
    rfl
  refine ⟨ext u, ext v, h1, fun R hR => ?_, fun R hR => ?_, fun S hS => ?_, fun R hR => ?_, ?_, h7,
    ?_, fun R hR => ?_, ?_, h11, h12.trans ?_⟩
  · exact (hext u ⟨R, hR⟩).symm ▸ h2 ⟨R, hR⟩
  · exact (hext v ⟨R, hR⟩).symm ▸ h3 ⟨R, hR⟩
  · rw [← hsum fun R => ext u R * G.poweredMatrix Q β R S]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) ((h4 ⟨S, hS⟩).trans ?_)
    · rw [hext, ← hent w ⟨S, hS⟩]
    · rw [← hext u ⟨S, hS⟩]
  · rw [← hsum fun S => G.poweredMatrix Q β R S * ext v S]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) ((h5 ⟨R, hR⟩).trans ?_)
    · rw [hext, ← hent ⟨R, hR⟩ w]
    · rw [← hext v ⟨R, hR⟩]
  · rw [← hsum fun R => ext u R * ext v R, ← h6]
    exact Finset.sum_congr rfl fun w _ => by rw [hext, hext]
  · rw [← hsum fun R => ext u R * ∑ p, Q R p ^ β * Real.log (Q R p) *
      ∑ S, (G.mult R p S : ℝ) * ext v S]
    convert h8 using 3 with w _
    rw [hext]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [← hcar w p])
  · rw [← h9 ⟨R, hR⟩]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hcar ⟨R, hR⟩ p, ← hext v ⟨R, hR⟩]
  · rw [h10, ← hsum fun R => ext u R * ext v R * InformationTheory.EntropyRate.entropy
      (fun p => Q R p ^ β * (∑ S, (G.mult R p S : ℝ) * ext v S) /
        ((G.poweredMatrix Q β).componentRadius C * ext v R))]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hext, ← hcar]
    rfl
  · constructor
    · intro h R hR
      refine (existsUnique_congr fun p => ⟨?_, ?_⟩).1 (h ⟨R, hR⟩)
      · rintro ⟨j, hj⟩; exact ⟨f j, hj⟩
      · rintro ⟨S, hS⟩; exact ⟨⟨S, hcl R hR p S hS⟩, hS⟩
    · intro h w
      refine (existsUnique_congr fun p => ⟨?_, ?_⟩).1 (h w.1 w.2)
      · rintro ⟨S, hS⟩; exact ⟨⟨S, hcl w.1 w.2 p S hS⟩, hS⟩
      · rintro ⟨j, hj⟩; exact ⟨f j, hj⟩

omit [DecidableEq V] in
/-- **The pressure of one linear rule that references only itself.** Let `R` be a rule of a
productive skeleton that references no other rule, each of its productions referencing it at most
once and one of them once; let `Q` be strictly positive rows. At every real `β` the pressure from
`R` is `log Σ_p Q(p|R)^β` over the productions `p` that reference `R`, and `h(β) = 𝒫(β) − β𝒫'(β)`
is the entropy of the vector of the `Q(p|R)^β` divided by their sum. It is nonnegative, and zero
exactly when one production of `R` references `R`. -/
theorem pressure_eq_log_sum_rpow_of_selfReference (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {R : V} (hcl : ∀ (p : G.Production R) S, S ≠ R → G.mult R p S = 0)
    (hlin : ∀ p : G.Production R, G.mult R p R ≤ 1) (hstay : ∃ p, G.mult R p R = 1) (β : ℝ) :
    G.pressure Q R β =
      ((Real.log (∑ p : {p : G.Production R // G.mult R p R = 1}, Q R p ^ β) : ℝ) : EReal) ∧
    G.tangentIntercept Q R β = InformationTheory.EntropyRate.entropy
      (fun p : {p : G.Production R // G.mult R p R = 1} =>
        Q R p ^ β / ∑ q : {q : G.Production R // G.mult R q R = 1}, Q R q ^ β) ∧
    0 ≤ G.tangentIntercept Q R β ∧
    (G.tangentIntercept Q R β = 0 ↔ ∃! p, G.mult R p R = 1) := by
  classical
  have hsum1 : ∀ p : G.Production R, ∑ S, G.mult R p S = G.mult R p R := fun p =>
    Finset.sum_eq_single R (fun S _ hS => hcl p S hS) (by simp)
  have hreach : ReachByStep G R R := by
    obtain ⟨p, hp⟩ := hstay
    exact Relation.TransGen.single ⟨p, by rw [hp]; exact one_ne_zero⟩
  have hmain := exists_perronVectors_pressure_eq_log (C := {R}) (s := R)
    (fun T hT p S hS => by
      obtain rfl := Finset.mem_singleton.1 hT
      by_contra h
      exact hS (hcl p S fun h' => h (Finset.mem_singleton.2 h')))
    hprod hQ (fun T hT p => by
      obtain rfl := Finset.mem_singleton.1 hT
      exact (hsum1 p).le.trans (hlin p))
    (fun T hT S hS => by
      obtain rfl := Finset.mem_singleton.1 hT
      obtain rfl := Finset.mem_singleton.1 hS
      exact hreach) (Finset.mem_singleton_self R) β
  -- the census is geometric, its ratio the powered mass of the referencing productions
  have hexit : ∃ p, G.mult R p R = 0 := by
    by_contra hno
    push Not at hno
    have key : ∀ S, G.IsProductive S → S ≠ R := by
      intro S hS
      induction hS with
      | @step T p _ ih =>
        rintro rfl
        exact ih T (hno p) rfl
    exact key R (hprod R) rfl
  have hval : ∀ x, G.pressure Q R x =
      ((Real.log (∑ p : {p : G.Production R // G.mult R p R = 1}, Q R p ^ x) : ℝ) : EReal) := by
    intro x
    have hpow : ∀ p : G.Production R, 0 < Q R p ^ x := fun p => Real.rpow_pos_of_pos (hQ R p) x
    have hmass : ∀ A : Finset (G.Production R),
        ∑ p ∈ A, ENNReal.ofReal (Q R p) ^ x = ENNReal.ofReal (∑ p ∈ A, Q R p ^ x) := fun A => by
      rw [ENNReal.ofReal_sum_of_nonneg fun p _ => (hpow p).le]
      exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_rpow_of_pos (hQ R p)
    have hpos : ∀ k, (∃ p, G.mult R p R = k) →
        0 < ∑ p ∈ Finset.univ.filter (fun p => G.mult R p R = k), Q R p ^ x := fun k ⟨p, hp⟩ =>
      Finset.sum_pos (fun q _ => hpow q) ⟨p, by simpa using hp⟩
    rw [SelfLoopCensus.pressure_eq_log Q (fun R p => (hQ R p).le) x
      (Finset.univ.filter fun p => G.mult R p R = 1) (Finset.univ.filter fun p => G.mult R p R = 0)
      (fun p hp T => by
        split_ifs with h
        · rw [h]; exact (Finset.mem_filter.1 hp).2
        · exact hcl p T h)
      (fun p hp T => by
        by_cases h : T = R
        · rw [h]; exact (Finset.mem_filter.1 hp).2
        · exact hcl p T h)
      (fun p => by
        have := hlin p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
      (by rw [hmass]; exact (ENNReal.ofReal_pos.2 (hpos 1 hstay)).ne')
      (by rw [hmass]; exact ENNReal.ofReal_ne_top)
      (by rw [hmass]; exact (ENNReal.ofReal_pos.2 (hpos 0 hexit)).ne')
      (by rw [hmass]; exact ENNReal.ofReal_ne_top),
      hmass, ENNReal.log_ofReal_of_pos (hpos 1 hstay),
      Finset.sum_subtype (p := fun p => G.mult R p R = 1) _ (by simp) fun p => Q R p ^ x]
  obtain ⟨u, v, -, -, -, -, -, -, -, -, -, -, hnn, hiff⟩ := hmain
  have : Nonempty {p : G.Production R // G.mult R p R = 1} := nonempty_subtype.2 hstay
  refine ⟨hval β, ?_, hnn, hiff.trans ?_⟩
  · have hfun : G.realPressure Q R = InformationTheory.EntropyRate.logRateSum
        (fun p : {p : G.Production R // G.mult R p R = 1} => Q R p) :=
      funext fun x => congrArg EReal.toReal (hval x)
    rw [G.tangentIntercept_eq, hfun]
    exact InformationTheory.EntropyRate.gap_logRateSum
      (r := fun p : {p : G.Production R // G.mult R p R = 1} => Q R p) (fun p => hQ R p) β
  · simp only [Finset.mem_singleton, forall_eq]
    refine existsUnique_congr fun p => ⟨?_, fun h => ⟨R, by rw [h]; exact one_ne_zero⟩⟩
    rintro ⟨S, hS⟩
    have hSR : S = R := by by_contra h; exact hS (hcl p S h)
    subst hSR
    have := hlin p
    omega

end Skeleton

end PricedGrammars
