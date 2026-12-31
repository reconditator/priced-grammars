/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.Pricing.StoppedPathPrice
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.Pricing.EnergyGap
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The expected logarithm of the price of a stopped path

The price of every stopped path from `s` is the solved charge `Γ(s)` when the law is the pricing
output and the policy is the solved one. For other pairs it may vary with the stopped path. This
module computes the expectation of its logarithm in two cases. With the pricing output and any
policy it is `ln Γ(s)` minus the expected relative entropy of the policy from the solved one, summed
along the stopped path. With any proper law and the solved policy it is `ln Γ(s)` plus the expected
relative entropy of the rows of the law from those of the pricing output, summed along the stopped
path.

## Main definitions

* `Skeleton.StoppedPath.total` — a sum along a stopped path with one value at the stop and one at
  each step.
* `Skeleton.ConductancePolicy.klDiv` — the relative entropy between two policies at a production.

## Main results

At a positive charge, positive unnormalised shares and a nonnegative fixed point `Γ` of the pricing
map (the solved charge, on a productive skeleton), with `P` the pricing output and `θ*` the solved
policy:

* `Skeleton.hasSum_pathMass_mul_log_pathPrice_policy` — on a productive skeleton, for every policy
  `θ`, the expected logarithm of the price at `(P, θ)` is `ln Γ(s)` minus the expected relative
  entropy of `θ` from `θ*` along the stopped path.
* `Skeleton.hasSum_pathMass_mul_log_pathPrice_law` — for every proper law `Q`, at `(Q, θ*)` it is
  `ln Γ(s)` plus the expected relative entropy of the rows of `Q` from those of `P`.
* `Skeleton.tsum_log_pathPrice_policy_le`, `Skeleton.log_le_tsum_log_pathPrice_law` — the two
  inequalities, the first on a productive skeleton, the second for a proper law;
  `Skeleton.tsum_log_pathPrice_policy_eq_iff`, `Skeleton.tsum_log_pathPrice_law_eq_iff` — with
  equality exactly at the solved policy (on a productive skeleton) and at the pricing output on the
  rules reachable from `s`.
* `Skeleton.tsum_log_pathPrice_law_le_log_energy` — for a proper law `Q` with finite energy at `s`,
  the expected logarithm at `(Q, θ*)` is at most `ln E_Q(s)`.

## Modeling decisions

* The expected logarithms are real, and their summability is part of the two exact statements.
* The fixed point `Γ` is an argument; productivity is asked for only where it is used.
* JUNK VALUE: the logarithm of the price of a stopped path with chance `0` is `0`; such a stopped
  path has probability `0`.

## Scope

* The expected relative entropies are written as sums over the stopped paths. That they are the
  relative entropy of the two laws of stopped paths is not stated here.

## Tags

stopped path, solved charge, policy, relative entropy, expected logarithm, energy
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open StoppedPath

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Sums along a stopped path under the law of stopped paths -/

section Additive

variable {Q : G.ProdFun} {θ : G.ConductancePolicy}

/-- A sum along a stopped path with one value at the stop and one at each step. -/
noncomputable def StoppedPath.total (f : G.ProdFun)
    (g : ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ) :
    ∀ {R : V}, G.StoppedPath R → ℝ
  | R, .stop p => f R p
  | R, .step p o rest => g R p o + StoppedPath.total f g rest

/-- The sum along a stopped path of a function of productions is the sum with that value at the stop
and at every step. -/
theorem StoppedPath.total_eq_sumAlong (f : G.ProdFun) : ∀ {R : V} (π : G.StoppedPath R),
    total f (fun R p _ => f R p) π = sumAlong f π
  | _, .stop _ => rfl
  | _, .step p _ rest => congrArg (f _ p + ·) (total_eq_sumAlong f rest)

/-- **A sum along a stopped path has a finite expectation** when the descent is short on average:
for a proper law `Q`, a policy `θ` and a finite `h ≥ 0` with
`1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule `R`, `o` running over the references of `p`,
every sum with one value at the stop and one at each step is absolutely summable against the law of
stopped paths. -/
theorem summable_pathMass_mul_total (hQ : G.IsProperLaw Q) {h : V → ℝ} (h0 : ∀ R, 0 ≤ h R)
    (hh : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * h o.1 ≤ h R) (f : G.ProdFun)
    (g : ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ) (s : V) :
    Summable fun π : G.StoppedPath s => pathMass Q θ π * total f g π := by
  classical
  -- the expected number of productions is finite
  have hlen : ∀ (k : ℕ) (R : V), ∑' π : G.StoppedPath R, (if π.length ≤ k then
      ENNReal.ofReal (pathMass Q θ π) * (π.length : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (h R) := by
    intro k
    induction k with
    | zero =>
      intro R
      refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun π => ?_) (zero_le)
      cases π <;> simp [length]
    | succ k ih =>
      intro R
      rw [tsum_eq_sum_add_tsum_ennreal]
      have hmass : ∀ (p : G.Production R) (o : Σ S : V, Fin (G.mult R p S))
          (rest : G.StoppedPath o.1), ENNReal.ofReal (pathMass Q θ (.step p o rest)) =
            ENNReal.ofReal (Q R p * θ.step R p o) * ENNReal.ofReal (pathMass Q θ rest) := by
        intro p o rest
        rw [← ENNReal.ofReal_mul (mul_nonneg (hQ.1 R p) (θ.step_nonneg R p o))]
        congr 1
        simp only [pathMass, prodAlong, chance]
        ring
      have hM : ∀ T : V, ∑' π : G.StoppedPath T, ENNReal.ofReal (pathMass Q θ π) = 1 := fun T => by
        rw [← tsum_planMass_of_bound hQ (Θ := fun _ => θ) h0 (fun _ R => hh R) T]
        exact tsum_congr fun π => by rw [pathMass, planChance_const]
      calc _ ≤ ∑ p : G.Production R, (ENNReal.ofReal (Q R p * θ.stop R p) +
            ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (Q R p * θ.step R p o) *
              (1 + ENNReal.ofReal (h o.1))) := by
            refine Finset.sum_le_sum fun p _ => add_le_add ?_ (Finset.sum_le_sum fun o _ => ?_)
            · simp [length, pathMass, prodAlong, chance]
            · calc _ ≤ ∑' rest : G.StoppedPath o.1, ENNReal.ofReal (Q R p * θ.step R p o) *
                    (ENNReal.ofReal (pathMass Q θ rest) + if rest.length ≤ k then
                      ENNReal.ofReal (pathMass Q θ rest) * (rest.length : ℝ≥0∞) else 0) := by
                    refine ENNReal.tsum_le_tsum fun rest => ?_
                    simp only [length, Nat.add_le_add_iff_right, hmass]
                    split_ifs
                    · push_cast; rw [mul_assoc]; gcongr; rw [mul_add, mul_one, add_comm]
                    · exact zero_le
                _ ≤ _ := by
                    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hM]
                    gcongr
                    exact ih o.1
        _ = 1 + ∑ p : G.Production R, ∑ o : (Σ S : V, Fin (G.mult R p S)),
              ENNReal.ofReal (Q R p * θ.step R p o) * ENNReal.ofReal (h o.1) := by
            have e := sum_ofReal_mul_policy hQ θ R
            rw [Finset.sum_add_distrib] at e
            simp only [mul_add, mul_one, Finset.sum_add_distrib, ← add_assoc]
            rw [e]
        _ ≤ _ := one_add_sum_ofReal_le hQ θ h0 (hh R)
  have hlen' : ∑' π : G.StoppedPath s, ENNReal.ofReal (pathMass Q θ π * π.length) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (h s)) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => le_trans ?_ (hlen (F.sup length) s)
    calc _ = ∑ π ∈ F, (if π.length ≤ F.sup length then
          ENNReal.ofReal (pathMass Q θ π) * (π.length : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun π hπ => by
            rw [if_pos (Finset.le_sup (f := length) hπ),
              ENNReal.ofReal_mul (pathMass_nonneg hQ.1 θ π), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.sum_le_tsum F
  have hsl : Summable fun π : G.StoppedPath s => pathMass Q θ π * π.length := by
    refine (ENNReal.summable_toReal hlen').congr fun π => ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (pathMass_nonneg hQ.1 θ π) (Nat.cast_nonneg _))
  -- one bound for the values
  obtain ⟨C, hC0, hCf, hCg⟩ : ∃ C : ℝ, 0 ≤ C ∧ (∀ R (p : G.Production R), |f R p| ≤ C) ∧
      ∀ R (p : G.Production R) o, |g R p o| ≤ C := by
    refine ⟨(∑ R, ∑ p : G.Production R, |f R p|) + ∑ R, ∑ p : G.Production R, ∑ o, |g R p o|,
      by positivity, fun R p => ?_, fun R p o => ?_⟩
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (Finset.single_le_sum (f := fun p => |f R p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)).trans (Finset.single_le_sum
          (f := fun R => ∑ p : G.Production R, |f R p|) (fun _ _ => by positivity)
          (Finset.mem_univ R))
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact ((Finset.single_le_sum (f := fun o => |g R p o|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ o)).trans (Finset.single_le_sum (f := fun p => ∑ o, |g R p o|)
          (fun _ _ => by positivity) (Finset.mem_univ p))).trans (Finset.single_le_sum
            (f := fun R => ∑ p : G.Production R, ∑ o, |g R p o|) (fun _ _ => by positivity)
            (Finset.mem_univ R))
  have htot : ∀ {R : V} (π : G.StoppedPath R), |total f g π| ≤ C * π.length := by
    intro R π
    induction π with
    | stop p => simpa [total, length] using hCf _ p
    | step p o rest ih =>
      simp only [total, length]
      push_cast
      calc _ ≤ |g _ p o| + |total f g rest| := abs_add_le _ _
        _ ≤ _ := by linarith [hCg _ p o]
  refine Summable.of_norm_bounded (hsl.mul_left C) fun π => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pathMass_nonneg hQ.1 θ π)]
  calc _ ≤ pathMass Q θ π * (C * π.length) :=
        mul_le_mul_of_nonneg_left (htot π) (pathMass_nonneg hQ.1 θ π)
    _ = _ := by ring

/-- The probabilities of the stopped paths from a rule add up to one, as real numbers, when the
descent is short on average. Here `Q` is a proper law, `θ` is a policy, and the descent is short on
average when some finite `h ≥ 0` satisfies `1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule,
`o` running over the references of `p`. -/
theorem hasSum_pathMass (hQ : G.IsProperLaw Q) {h : V → ℝ} (h0 : ∀ R, 0 ≤ h R)
    (hh : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * h o.1 ≤ h R) (s : V) :
    HasSum (fun π : G.StoppedPath s => pathMass Q θ π) 1 := by
  have h1 : ∑' π : G.StoppedPath s, ENNReal.ofReal (pathMass Q θ π) = 1 := by
    rw [← tsum_planMass_of_bound hQ (Θ := fun _ => θ) h0 (fun _ R => hh R) s]
    exact tsum_congr fun π => by rw [pathMass, planChance_const]
  have h2 := ENNReal.hasSum_toReal (h1.trans_ne ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, h1, ENNReal.toReal_one] at h2
  simpa only [ENNReal.toReal_ofReal (pathMass_nonneg hQ.1 θ _)] using h2

/-- **The first step of the expectation of a sum along a stopped path**, when the descent is short
on average. Here `Q` is a proper law, `θ` is a policy, and the descent is short on average when some
finite `h ≥ 0` satisfies `1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule, `o` running over
the references of `p`. -/
theorem tsum_pathMass_mul_total (hQ : G.IsProperLaw Q) {h : V → ℝ} (h0 : ∀ R, 0 ≤ h R)
    (hh : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * h o.1 ≤ h R) (f : G.ProdFun)
    (g : ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ) (s : V) :
    ∑' π : G.StoppedPath s, pathMass Q θ π * total f g π = ∑ p : G.Production s, Q s p *
      (θ.stop s p * f s p + ∑ o : (Σ S : V, Fin (G.mult s p S)), θ.step s p o *
        (g s p o + ∑' π : G.StoppedPath o.1, pathMass Q θ π * total f g π)) := by
  have hsum := fun R => summable_pathMass_mul_total hQ h0 hh f g (s := R)
  have h1 : Summable fun c : (Σ c : (Σ p : G.Production s, Σ S : V, Fin (G.mult s p S)),
      G.StoppedPath c.2.1) => pathMass Q θ (.step c.1.1 c.1.2 c.2) *
        total f g (.step c.1.1 c.1.2 c.2) :=
    (hsum s).comp_injective ((equivSum s).symm.injective.comp Sum.inr_injective)
  have h2 : ∀ (p : G.Production s) (o : Σ S : V, Fin (G.mult s p S)), Summable
      fun rest : G.StoppedPath o.1 => pathMass Q θ (.step p o rest) *
        total f g (.step p o rest) := fun p o => h1.sigma_factor ⟨p, o⟩
  rw [tsum_eq_sum_add_tsum (f := fun π => pathMass Q θ π * total f g π) h1 h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  · simp only [pathMass, prodAlong, chance, total]; ring
  · refine Finset.sum_congr rfl fun o _ => ?_
    have h3 : ∀ rest : G.StoppedPath o.1, pathMass Q θ (.step p o rest) *
        total f g (.step p o rest) = Q s p * θ.step s p o * (g s p o * pathMass Q θ rest +
          pathMass Q θ rest * total f g rest) := fun rest => by
      simp only [pathMass, prodAlong, chance, total]; ring
    rw [tsum_congr h3, tsum_mul_left, ((hasSum_pathMass hQ h0 hh o.1).summable.mul_left
      (g s p o)).tsum_add (hsum o.1), tsum_mul_left, (hasSum_pathMass hQ h0 hh o.1).tsum_eq,
      mul_one, mul_assoc]

/-- **Two sums along a stopped path with the same mean at every rule have the same expectation**,
when the descent is short on average; the mean at a rule is over its productions and the choices at
them. Here `Q` is a proper law, `θ` is a policy, and the descent is short on average when some
finite `h ≥ 0` satisfies `1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule, `o` running over
the references of `p`. -/
theorem tsum_pathMass_mul_total_congr (hQ : G.IsProperLaw Q) {h : V → ℝ} (h0 : ∀ R, 0 ≤ h R)
    (hh : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * h o.1 ≤ h R) {f f' : G.ProdFun}
    {g g' : ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ}
    (hfg : ∀ R, ∑ p : G.Production R, Q R p * (θ.stop R p * f R p +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * g R p o) =
      ∑ p : G.Production R, Q R p * (θ.stop R p * f' R p +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * g' R p o)) (s : V) :
    ∑' π : G.StoppedPath s, pathMass Q θ π * total f g π =
      ∑' π : G.StoppedPath s, pathMass Q θ π * total f' g' π := by
  set u : V → ℝ := fun R => ∑' π : G.StoppedPath R, pathMass Q θ π * total f g π -
    ∑' π : G.StoppedPath R, pathMass Q θ π * total f' g' π with hu
  have hustep : ∀ R, u R = ∑ p : G.Production R, Q R p *
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * u o.1 := by
    intro R
    have h1 : ∀ (a : G.ProdFun) (b : ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ)
        (x : V → ℝ), ∑ p : G.Production R, Q R p * (θ.stop R p * a R p +
          ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * (b R p o + x o.1)) =
        ∑ p : G.Production R, Q R p * (θ.stop R p * a R p +
          ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * b R p o) +
        ∑ p : G.Production R, Q R p *
          ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * x o.1 := fun a b x => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    simp only [hu]
    rw [tsum_pathMass_mul_total hQ h0 hh, tsum_pathMass_mul_total hQ h0 hh,
      h1 f g (fun T => ∑' π : G.StoppedPath T, pathMass Q θ π * total f g π),
      h1 f' g' (fun T => ∑' π : G.StoppedPath T, pathMass Q θ π * total f' g' π),
      hfg R, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [← mul_sub, ← Finset.sum_sub_distrib]
  suffices hz : ∀ ε : ℝ, 0 < ε → |u s| ≤ ε * h s by
    have h1 : |u s| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      have h2 := hz (ε / (h s + 1)) (div_pos hε (by linarith [h0 s]))
      refine h2.trans ?_
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith [h0 s])]
      nlinarith [h0 s]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  intro ε hε
  have : Nonempty V := ⟨s⟩
  obtain ⟨R, hR⟩ := Finite.exists_max fun R => |u R| - ε * h R
  suffices h1 : |u R| - ε * h R ≤ 0 by linarith [hR s]
  by_contra hc
  push Not at hc
  set t := |u R| - ε * h R with ht
  have h2 : |u R| ≤ ∑ p : G.Production R, Q R p * (t + ε *
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * h o.1) := by
    rw [hustep R]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_of_nonneg (hQ.1 R p)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (hQ.1 R p)
    calc _ ≤ ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * (t + ε * h o.1) := by
          refine Finset.sum_le_sum fun o _ => ?_
          rw [abs_mul, abs_of_nonneg (θ.step_nonneg R p o)]
          exact mul_le_mul_of_nonneg_left (by linarith [hR o.1]) (θ.step_nonneg R p o)
      _ = (∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o) * t +
            ε * ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * h o.1 := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun o _ => by ring
      _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_left hc.le
            (by linarith [θ.sum_eq_one R p, θ.stop_nonneg R p])
  have h3 : ∑ p : G.Production R, Q R p * (t + ε *
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * h o.1) = t + ε *
        ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
          θ.step R p o * h o.1 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.2 R, one_mul]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h3] at h2
  nlinarith [hh R]

end Additive

/-! ### The expected logarithm of the price of a stopped path -/

section Log

/-- **The relative entropy between two policies at a production**, over the stop and the references:
`θ_{p,0}·ln(θ_{p,0}/θ'_{p,0}) + Σ_i θ_{p,i}·ln(θ_{p,i}/θ'_{p,i})`. A choice with `θ = 0` or `θ' = 0`
enters as `0`. -/
noncomputable def ConductancePolicy.klDiv (θ θ' : G.ConductancePolicy) (R : V)
    (p : G.Production R) : ℝ :=
  θ.stop R p * Real.log (θ.stop R p / θ'.stop R p) +
    ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * Real.log (θ.step R p o / θ'.step R p o)

/-- The relative entropy between two policies as a sum of terms `a·ln(a/b) − a + b`, each
nonnegative where `b > 0`. -/
theorem ConductancePolicy.klDiv_eq_sum (θ θ' : G.ConductancePolicy) (R : V)
    (p : G.Production R) : θ.klDiv θ' R p =
      (θ.stop R p * Real.log (θ.stop R p / θ'.stop R p) - θ.stop R p + θ'.stop R p) +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), (θ.step R p o *
          Real.log (θ.step R p o / θ'.step R p o) - θ.step R p o + θ'.step R p o) := by
  rw [ConductancePolicy.klDiv, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination θ.sum_eq_one R p - θ'.sum_eq_one R p

/-- The relative entropy from a positive policy is nonnegative. -/
theorem ConductancePolicy.klDiv_nonneg {θ θ' : G.ConductancePolicy} {R : V} {p : G.Production R}
    (h0 : 0 < θ'.stop R p) (h : ∀ o, 0 < θ'.step R p o) : 0 ≤ θ.klDiv θ' R p := by
  rw [ConductancePolicy.klDiv_eq_sum]
  exact add_nonneg (InformationTheory.klReal_nonneg (θ.stop_nonneg R p) h0)
    (Finset.sum_nonneg fun o _ => InformationTheory.klReal_nonneg (θ.step_nonneg R p o) (h o))

/-- The relative entropy from a positive policy vanishes at a production exactly when the two
policies agree there. -/
theorem ConductancePolicy.klDiv_eq_zero_iff {θ θ' : G.ConductancePolicy} {R : V}
    {p : G.Production R} (h0 : 0 < θ'.stop R p) (h : ∀ o, 0 < θ'.step R p o) :
    θ.klDiv θ' R p = 0 ↔ θ.stop R p = θ'.stop R p ∧ ∀ o, θ.step R p o = θ'.step R p o := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → (a * Real.log (a / b) - a + b = 0 ↔ a = b) := by
    intro a b ha hb
    rw [← InformationTheory.klTerm_eq_zero_iff ha hb.le, InformationTheory.klTerm_eq_ofReal ha hb,
      ENNReal.ofReal_eq_zero]
    exact ⟨fun h => h.le, fun h => le_antisymm h (InformationTheory.klReal_nonneg ha hb)⟩
  rw [ConductancePolicy.klDiv_eq_sum, add_eq_zero_iff_of_nonneg
    (InformationTheory.klReal_nonneg (θ.stop_nonneg R p) h0)
    (Finset.sum_nonneg fun o _ => InformationTheory.klReal_nonneg (θ.step_nonneg R p o) (h o)),
    Finset.sum_eq_zero_iff_of_nonneg fun o _ =>
      InformationTheory.klReal_nonneg (θ.step_nonneg R p o) (h o)]
  exact and_congr (key (θ.stop_nonneg R p) h0)
    (forall_congr' fun o => by simpa using key (θ.step_nonneg R p o) (h o))

variable {Q γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ)
  (hm : G.IsUnnormalizedShares m) (hΓ : G.IsNonnegFixedPoint γ m Γ)

/-- The logarithm of the quotient of the chances of a stopped path under two policies is the sum of
the logarithms of the quotients along it, when the second policy is positive everywhere and the
first gives the path a nonzero chance. -/
theorem log_chance_div {θ θ' : G.ConductancePolicy} (h0 : ∀ R p, 0 < θ'.stop R p)
    (h : ∀ R p o, 0 < θ'.step R p o) : ∀ {R : V} (π : G.StoppedPath R), chance θ π ≠ 0 →
      Real.log (chance θ π / chance θ' π) =
        total (fun R p => Real.log (θ.stop R p / θ'.stop R p))
          (fun R p o => Real.log (θ.step R p o / θ'.step R p o)) π
  | _, .stop _, _ => rfl
  | R, .step p o rest, hne => by
      have h1 : θ.step R p o ≠ 0 := left_ne_zero_of_mul hne
      have h2 : chance θ rest ≠ 0 := right_ne_zero_of_mul hne
      simp only [chance, total]
      rw [← log_chance_div h0 h rest h2, mul_div_mul_comm, Real.log_mul
        (div_ne_zero h1 (h R p o).ne') (div_ne_zero h2 (chance_pos h0 h rest).ne')]

/-- The logarithm of the quotient of two products along a stopped path is the sum of the logarithms
of the quotients, when the second function is positive and the first product is not zero. -/
theorem log_prodAlong_div {f g : G.ProdFun} (hg : ∀ R p, 0 < g R p) :
    ∀ {R : V} (π : G.StoppedPath R), prodAlong f π ≠ 0 →
      Real.log (prodAlong f π / prodAlong g π) =
        sumAlong (fun R p => Real.log (f R p / g R p)) π
  | _, .stop _, _ => rfl
  | R, .step p o rest, hne => by
      have h1 : f R p ≠ 0 := left_ne_zero_of_mul hne
      have h2 : prodAlong f rest ≠ 0 := right_ne_zero_of_mul hne
      simp only [prodAlong, sumAlong]
      rw [← log_prodAlong_div hg rest h2, mul_div_mul_comm, Real.log_mul
        (div_ne_zero h1 (hg R p).ne') (div_ne_zero h2 (prodAlong_pos hg rest).ne')]

include hm in
/-- **The expected logarithm of the price under a policy, exactly.** At a positive charge, positive
unnormalised shares and a nonnegative fixed point `Γ` on a productive skeleton, let `P` be the
pricing output, `θ*` the solved policy and `θ` any policy. The logarithm of the price at `(P, θ)` is
summable against the law of stopped paths of `(P, θ)` from `s`, and its expectation is `ln Γ(s)`
minus the expected sum, over the productions of the stopped path, of the relative entropy of `θ`
from `θ*`. -/
theorem hasSum_pathMass_mul_log_pathPrice_policy (hG : G.Productive) (θ : G.ConductancePolicy)
    (s : V) :
    HasSum (fun π : G.StoppedPath s => pathMass (G.pricingOutput γ m Γ) θ π *
        Real.log (pathPrice (G.pricingOutput γ m Γ) θ γ m π))
      (Real.log (Γ s) - ∑' π : G.StoppedPath s, pathMass (G.pricingOutput γ m Γ) θ π *
        sumAlong (θ.klDiv (solvedPolicy γ hγ hΓ)) π) := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hs := solvedPolicy_stop_pos hγ hΓ
  have hs' := solvedPolicy_step_pos hm hγ hΓ
  have hΓs := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ s
  obtain ⟨h, h0, hh⟩ := exists_descent_bound hG hP hPp
  set P := G.pricingOutput γ m Γ with hPdef
  set θ' := solvedPolicy γ hγ hΓ with hθ'
  have h1 := (hasSum_pathMass hP h0 (hh θ) s).mul_right (Real.log (Γ s))
  have h2 := (summable_pathMass_mul_total hP h0 (hh θ)
    (fun R p => Real.log (θ.stop R p / θ'.stop R p))
    (fun R p o => Real.log (θ.step R p o / θ'.step R p o)) s).hasSum
  rw [tsum_pathMass_mul_total_congr hP h0 (hh θ) (f' := θ.klDiv θ')
    (g' := fun R p _ => θ.klDiv θ' R p) (fun R => Finset.sum_congr rfl fun p _ => by
      rw [← Finset.sum_mul, ← add_mul, θ.sum_eq_one, one_mul]; rfl) s] at h2
  simp only [total_eq_sumAlong] at h2
  rw [one_mul] at h1
  refine (h1.sub h2).congr_fun fun π => ?_
  by_cases hc : chance θ π = 0
  · simp [pathMass, hc]
  · have h3 := pathPrice_solved hγ hm hΓ π
    have h4 : pathPrice P θ γ m π = Γ s / (chance θ π / chance θ' π) := by
      have h5 := (chance_pos hs hs' π).ne'
      rw [← hPdef, ← hθ'] at h3
      rw [← h3, pathPrice, pathPrice]
      field_simp
    rw [h4, Real.log_div hΓs.ne' (div_ne_zero hc (chance_pos hs hs' π).ne'),
      log_chance_div hs hs' π hc, mul_sub]

include hm in
/-- **The expected logarithm of the price under a law, exactly.** At a positive charge, positive
unnormalised shares and a nonnegative fixed point `Γ`, let `P` be the pricing output, `θ*` the
solved policy and `Q` any proper law. The logarithm of the price at `(Q, θ*)` is summable against
the law of stopped paths of `(Q, θ*)` from `s`, and its expectation is `ln Γ(s)` plus the expected
sum, over the rules the stopped path visits, of the relative entropy of the row of `Q` from the row
of `P`. -/
theorem hasSum_pathMass_mul_log_pathPrice_law (hQ : G.IsProperLaw Q) (s : V) :
    HasSum (fun π : G.StoppedPath s => pathMass Q (solvedPolicy γ hγ hΓ) π *
        Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π))
      (Real.log (Γ s) + ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
        sumAlong (fun R _ => VisitKL.rowKL G Q (G.pricingOutput γ m Γ) R) π) := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hs := solvedPolicy_stop_pos hγ hΓ
  have hΓs := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ s
  obtain ⟨h, h0, hh⟩ := exists_descent_bound_of_stop_pos hQ hs
  set P := G.pricingOutput γ m Γ with hPdef
  set θ' := solvedPolicy γ hγ hΓ with hθ'
  have h1 := (hasSum_pathMass hQ h0 hh s).mul_right (Real.log (Γ s))
  have h2 := (summable_pathMass_mul_total hQ h0 hh (fun R p => Real.log (Q R p / P R p))
    (fun R p _ => Real.log (Q R p / P R p)) s).hasSum
  rw [tsum_pathMass_mul_total_congr hQ h0 hh (f' := fun R _ => VisitKL.rowKL G Q P R)
    (g' := fun R _ _ => VisitKL.rowKL G Q P R) (fun R => by
      simp only [← Finset.sum_mul, ← add_mul, θ'.sum_eq_one, one_mul, hQ.2 R]; rfl) s] at h2
  simp only [total_eq_sumAlong] at h2
  rw [one_mul] at h1
  refine (h1.add h2).congr_fun fun π => ?_
  by_cases hc : prodAlong Q π = 0
  · simp [pathMass, hc]
  · have h4 : pathPrice Q θ' γ m π = Γ s * (prodAlong Q π / prodAlong P π) := by
      have h5 := (chance_solvedPolicy_pos hγ hm hΓ π).ne'
      have h6 := (prodAlong_share_pos hm π).ne'
      have h7 := solved_mul_prodAlong_mul_chance (m := m) hγ hΓ π
      have h8 := (prodAlong_pos hPp π).ne'
      have h9 := prodAlong_useRatio_mul (Q := Q) hm π
      rw [pathPrice, div_eq_iff h5, ← h9]
      field_simp
      linear_combination -prodAlong (useRatio Q m) π * h7
    rw [h4, Real.log_mul hΓs.ne' (div_ne_zero hc (prodAlong_pos hPp π).ne'),
      log_prodAlong_div hPp π hc, mul_add]

include hγ hm hΓ in
/-- **No policy raises the expected logarithm of the price above the logarithm of the solved
charge**, under the pricing output on a productive skeleton. Here the charge is positive, the shares
are positive unnormalised and the solved charge is a nonnegative fixed point `Γ` of the pricing map.
-/
theorem tsum_log_pathPrice_policy_le (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, pathMass (G.pricingOutput γ m Γ) θ π *
      Real.log (pathPrice (G.pricingOutput γ m Γ) θ γ m π) ≤ Real.log (Γ s) := by
  rw [(hasSum_pathMass_mul_log_pathPrice_policy hγ hm hΓ hG θ s).tsum_eq]
  refine sub_le_self _ (tsum_nonneg fun π => mul_nonneg (pathMass_nonneg
    (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ).1 θ π)
    (sumAlong_nonneg (fun R p => ConductancePolicy.klDiv_nonneg (solvedPolicy_stop_pos hγ hΓ R p)
      (solvedPolicy_step_pos hm hγ hΓ R p)) π))

include hm in
/-- **No proper law lowers the expected logarithm of the price below the logarithm of the solved
charge**, under the solved policy. Here the charge is positive, the shares are positive unnormalised
and the solved charge is a nonnegative fixed point `Γ` of the pricing map. -/
theorem log_le_tsum_log_pathPrice_law (hQ : G.IsProperLaw Q) (s : V) :
    Real.log (Γ s) ≤ ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
      Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π) := by
  rw [(hasSum_pathMass_mul_log_pathPrice_law hγ hm hΓ hQ s).tsum_eq]
  refine le_add_of_nonneg_right (tsum_nonneg fun π => mul_nonneg (pathMass_nonneg hQ.1 _ π)
    (sumAlong_nonneg (fun R _ => DivergenceRigidity.rowKL_nonneg hQ
      (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ)
      (UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ) R) π))

include hm in
/-- **The expected logarithm of the price under a law is at most the logarithm of the law's
energy.** At a positive charge, positive unnormalised shares and a nonnegative fixed point of the
pricing map, let `θ*` be the solved policy and `Q` a proper law with finite energy `E_Q(s)` at `s`.
The expected logarithm of the price at `(Q, θ*)` of the stopped paths from `s` is at most
`ln E_Q(s)`. -/
theorem tsum_log_pathPrice_law_le_log_energy (hQ : G.IsProperLaw Q) (s : V)
    (hE : G.energy Q γ m s ≠ ⊤) :
    ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
        Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π) ≤
      Real.log (G.energy Q γ m s).toReal := by
  set θ' := solvedPolicy γ hγ hΓ with hθ'
  have hw0 : ∀ π : G.StoppedPath s, 0 ≤ pathMass Q θ' π := fun π => pathMass_nonneg hQ.1 _ π
  have hx0 : ∀ π : G.StoppedPath s, 0 ≤ pathPrice Q θ' γ m π := fun π =>
    div_nonneg (mul_nonneg (prodAlong_nonneg (fun R p => by
      rw [useRatio_apply]
      exact div_nonneg (mul_nonneg (hQ.1 R p) (Nat.cast_nonneg _)) (hm R p).le) π)
      (stopValue_pos hγ π).le) (chance_nonneg θ' π)
  -- the energy is the expected price
  have hsum : G.energy Q γ m s =
      ∑' π : G.StoppedPath s, ENNReal.ofReal (pathMass Q θ' π * pathPrice Q θ' γ m π) := by
    rw [energy_eq_tsum_stoppedPath hm]
    refine tsum_congr fun π => ?_
    congr 1
    have h1 := (chance_solvedPolicy_pos hγ hm hΓ π).ne'
    have h2 : prodAlong (fun R p => Q R p ^ 2 * (G.n R : ℝ) / m R p) π =
        prodAlong Q π * prodAlong (useRatio Q m) π := by
      rw [← prodAlong_mul]
      congr 1
      funext R p
      rw [useRatio_apply]
      ring
    rw [h2, pathMass, pathPrice, mul_assoc, mul_assoc, mul_div_cancel₀ _ h1]
  have h1 := ENNReal.hasSum_toReal (hsum ▸ hE)
  rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, ← hsum] at h1
  simp only [ENNReal.toReal_ofReal (mul_nonneg (hw0 _) (hx0 _))] at h1
  have hc : 0 < (G.energy Q γ m s).toReal := by
    refine ENNReal.toReal_pos ?_ hE
    rw [energy_eq_mul_one_add_tsum_chiSq hγ hm hΓ hQ s]
    refine mul_ne_zero ?_ (by simp)
    simpa using UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ s
  set c := (G.energy Q γ m s).toReal
  obtain ⟨h, h0, hh⟩ := exists_descent_bound_of_stop_pos hQ (solvedPolicy_stop_pos hγ hΓ)
  have hw := hasSum_pathMass hQ h0 hh s
  have h2 := ((h1.div_const c).sub hw).add (hw.mul_right (Real.log c))
  rw [div_self hc.ne', sub_self, zero_add, one_mul] at h2
  refine hasSum_le (fun π => ?_)
    (hasSum_pathMass_mul_log_pathPrice_law hγ hm hΓ hQ s).summable.hasSum h2
  rcases (hw0 π).eq_or_lt with h3 | h3
  · simp [← hθ', ← h3]
  have h4 : 0 < pathPrice Q θ' γ m π := by
    refine lt_of_le_of_ne (hx0 π) fun h5 => h3.ne' ?_
    have h6 : prodAlong (useRatio Q m) π = 0 := by
      rw [pathPrice, eq_comm, div_eq_zero_iff, mul_eq_zero] at h5
      rcases h5 with (h5 | h5) | h5
      · exact h5
      · exact absurd h5 (stopValue_pos hγ π).ne'
      · exact absurd h5 (chance_solvedPolicy_pos hγ hm hΓ π).ne'
    rw [pathMass, ← prodAlong_useRatio_mul (Q := Q) hm π, h6, zero_mul, zero_mul]
  have h5 := Real.log_le_sub_one_of_pos (div_pos h4 hc)
  rw [Real.log_div h4.ne' hc.ne'] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 h3.le
  rw [← hθ']
  calc _ ≤ pathMass Q θ' π * (pathPrice Q θ' γ m π / c - 1) + pathMass Q θ' π * Real.log c := by
        linarith
    _ = _ := by ring

/-- A sum along the stopped paths from `s` vanishes when its terms vanish at the rules reachable
from `s`. -/
theorem sumAlong_eq_zero_of_reach {f : G.ProdFun} {s : V}
    (h : ∀ R, G.Reach s R → ∀ p : G.Production R, f R p = 0) :
    ∀ {R : V}, G.Reach s R → ∀ π : G.StoppedPath R, sumAlong f π = 0
  | R, hR, .stop p => h R hR p
  | R, hR, .step p o rest => by
      simp only [sumAlong]
      rw [h R hR p, zero_add]
      exact sumAlong_eq_zero_of_reach h
        (G.reach_of_reach_of_mult_ne_zero hR p (by have := o.2.pos; omega)) rest

/-- **An expected sum of nonnegative terms along a stopped path vanishes from `s` exactly when the
terms vanish on the reach of `s`**, if wherever the terms of a rule have mean zero they all vanish
and the law and the policy step into every reference of every production of the rule with positive
probability. Here the law `Q` is proper and the descent under the policy `θ` is short on average:
some finite `h ≥ 0` satisfies `1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule, `o` running
over the references of `p`. -/
theorem tsum_pathMass_mul_sumAlong_eq_zero_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {θ : G.ConductancePolicy} {h : V → ℝ} (h0 : ∀ R, 0 ≤ h R)
    (hh : ∀ R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * h o.1 ≤ h R) {f : G.ProdFun} (hf : ∀ R p, 0 ≤ f R p)
    (hz : ∀ R, ∑ p : G.Production R, Q R p * f R p = 0 → ∀ p : G.Production R,
      f R p = 0 ∧ 0 < Q R p ∧ ∀ o, 0 < θ.step R p o) (s : V) :
    ∑' π : G.StoppedPath s, pathMass Q θ π * sumAlong f π = 0 ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R, f R p = 0 := by
  constructor
  · intro hs
    set u : V → ℝ := fun R => ∑' π : G.StoppedPath R, pathMass Q θ π * sumAlong f π with hu
    have hu0 : ∀ R, 0 ≤ u R := fun R =>
      tsum_nonneg fun π => mul_nonneg (pathMass_nonneg hQ.1 θ π) (sumAlong_nonneg hf π)
    have hstep : ∀ R, u R = ∑ p : G.Production R, Q R p * f R p + ∑ p : G.Production R, Q R p *
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * u o.1 := by
      intro R
      have h1 := tsum_pathMass_mul_total hQ h0 hh f (fun R p _ => f R p) R
      simp only [total_eq_sumAlong] at h1
      rw [← Finset.sum_add_distrib]
      refine h1.trans (Finset.sum_congr rfl fun p _ => ?_)
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu]
      linear_combination Q R p * f R p * θ.sum_eq_one R p
    have key : ∀ R, u R = 0 → ∀ p : G.Production R,
        f R p = 0 ∧ ∀ o : (Σ S : V, Fin (G.mult R p S)), u o.1 = 0 := by
      intro R hR p
      rw [hstep R] at hR
      have h2 : ∀ q : G.Production R, 0 ≤ ∑ o : (Σ S : V, Fin (G.mult R q S)),
          θ.step R q o * u o.1 := fun q =>
        Finset.sum_nonneg fun o _ => mul_nonneg (θ.step_nonneg R q o) (hu0 o.1)
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg
        (Finset.sum_nonneg fun q _ => mul_nonneg (hQ.1 R q) (hf R q))
        (Finset.sum_nonneg fun q _ => mul_nonneg (hQ.1 R q) (h2 q))).1 hR
      obtain ⟨h5, h6, h7⟩ := hz R h3 p
      refine ⟨h5, fun o => ?_⟩
      have h8 := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
        mul_nonneg (hQ.1 R q) (h2 q)).1 h4 p (Finset.mem_univ p))).resolve_left h6.ne'
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (θ.step_nonneg R p i) (hu0 i.1)).1 h8 o (Finset.mem_univ o))).resolve_left
          (h7 o).ne'
    have hreach : ∀ R, G.Reach s R → u R = 0 := by
      intro R hR
      induction hR with
      | refl => exact hs
      | step _ q _ hq ih => exact (key _ ih q).2 ⟨_, ⟨0, Nat.pos_of_ne_zero hq⟩⟩
    exact fun R hR p => (key R (hreach R hR) p).1
  · intro h
    simp only [sumAlong_eq_zero_of_reach h CountFlow.UsedReaches.refl, mul_zero, tsum_zero]

include hm in
/-- **The policy case of equality**: on a productive skeleton, the expected logarithm of the price
at `(P, θ)` from `s` is `ln Γ(s)` exactly when `θ` is the solved policy at every production of every
rule reachable from `s`. Here `P` is the pricing output, the charge is positive, the shares are
positive unnormalised and `Γ` is a nonnegative fixed point of the pricing map. -/
theorem tsum_log_pathPrice_policy_eq_iff (hG : G.Productive) (θ : G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, pathMass (G.pricingOutput γ m Γ) θ π *
        Real.log (pathPrice (G.pricingOutput γ m Γ) θ γ m π) = Real.log (Γ s) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        θ.stop R p = (solvedPolicy γ hγ hΓ).stop R p ∧
          ∀ o, θ.step R p o = (solvedPolicy γ hγ hΓ).step R p o := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hs := solvedPolicy_stop_pos hγ hΓ
  have hs' := solvedPolicy_step_pos hm hγ hΓ
  obtain ⟨h, h0, hh⟩ := exists_descent_bound hG hP hPp
  have hkl := fun R p => ConductancePolicy.klDiv_nonneg (θ := θ) (hs R p) (hs' R p)
  rw [(hasSum_pathMass_mul_log_pathPrice_policy hγ hm hΓ hG θ s).tsum_eq, sub_eq_self,
    tsum_pathMass_mul_sumAlong_eq_zero_iff hP h0 (hh θ) hkl]
  · exact forall_congr' fun R => forall_congr' fun _ => forall_congr' fun p =>
      ConductancePolicy.klDiv_eq_zero_iff (hs R p) (hs' R p)
  · intro R hR p
    have h1 := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      mul_nonneg (hP.1 R q) (hkl R q)).1 hR p (Finset.mem_univ p))).resolve_left (hPp R p).ne'
    refine ⟨h1, hPp R p, fun o => ?_⟩
    rw [((ConductancePolicy.klDiv_eq_zero_iff (hs R p) (hs' R p)).1 h1).2 o]
    exact hs' R p o

include hm in
/-- **The law case of equality**: the expected logarithm of the price at `(Q, θ*)` from `s` is
`ln Γ(s)` exactly when `Q` is the pricing output at every rule reachable from `s`. Here `θ*` is the
solved policy, `Q` is a proper law, the charge is positive, the shares are positive unnormalised and
`Γ` is a nonnegative fixed point of the pricing map. -/
theorem tsum_log_pathPrice_law_eq_iff (hQ : G.IsProperLaw Q) (s : V) :
    ∑' π : G.StoppedPath s, pathMass Q (solvedPolicy γ hγ hΓ) π *
        Real.log (pathPrice Q (solvedPolicy γ hγ hΓ) γ m π) = Real.log (Γ s) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R, Q R p = G.pricingOutput γ m Γ R p := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hs := solvedPolicy_stop_pos hγ hΓ
  obtain ⟨h, h0, hh⟩ := exists_descent_bound_of_stop_pos hQ hs
  have hkl := DivergenceRigidity.rowKL_nonneg hQ hP hPp
  rw [(hasSum_pathMass_mul_log_pathPrice_law hγ hm hΓ hQ s).tsum_eq, add_eq_left,
    tsum_pathMass_mul_sumAlong_eq_zero_iff hQ h0 hh fun R _ => hkl R]
  · refine forall_congr' fun R => forall_congr' fun _ => ⟨fun h1 p => ?_, fun h1 _ => ?_⟩
    · exact DivergenceRigidity.eq_of_rowKL_eq_zero hQ hP hPp
        (h1 (Classical.choice (G.nonempty R))) p
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [h1 p, div_self (hPp R p).ne', Real.log_one, mul_zero]
  · intro R hR p
    rw [← Finset.sum_mul, hQ.2 R, one_mul] at hR
    exact ⟨hR, by rw [DivergenceRigidity.eq_of_rowKL_eq_zero hQ hP hPp hR p]; exact hPp R p,
      solvedPolicy_step_pos hm hγ hΓ R p⟩

end Log

end Skeleton

end PricedGrammars
