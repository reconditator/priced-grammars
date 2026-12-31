/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.DirichletConductance
public import PricedGrammars.Skeleton.DerivationNodes
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound

/-!
# Stopped paths: one descent through a derivation, and where it stops

Walk down from a rule: apply a production, then either stop there or step into one of its
references, and go on. What is recorded is a *stopped path*. A law of productions `Q` and a
policy of descents `θ` together give each stopped path a probability, the product of `Q(p|R)`
along the productions and of the policy's choices. This module sets up the stopped paths, splits
a sum over them by the first step, and gives two conditions under which their probabilities add
up to one.

## Main definitions

* `Skeleton.StoppedPath` — a walk down from a rule that stops at a production.
* `Skeleton.StoppedPath.length`, `prodAlong`, `sumAlong`, `stopValue` — the number of productions
  of a stopped path, the product and the sum of a function of productions along it, and its value at
  the production where it stops.
* `Skeleton.StoppedPath.chance` — the chance of a stopped path under a policy: the product of the
  policy's choices, without the probabilities of the productions;
  `Skeleton.StoppedPath.planChance` — the same under a plan, whose choice may depend on the steps
  already taken.
* `Skeleton.pathMass` — the probability of a stopped path under a law and a policy.

## Main results

* `Skeleton.StoppedPath.tsum_eq_sum_add_tsum_ennreal` — a sum over the stopped paths from a rule,
  split by the first production and the first choice.
* `Skeleton.StoppedPath.tsum_factorProd_le` — a sum over the stopped paths of products of factors
  along each is at most every supersolution of its first-step system.
* `Skeleton.tsum_planMass_of_isPositiveLaw` — under a positive proper law on a productive skeleton,
  with any plan, the stopped paths have total probability one.
* `Skeleton.tsum_pathMass_of_stop_pos` — so they have under any proper law, with a policy that stops
  everywhere with positive probability.

## Modeling decisions

* A stopped path stops at a production, not at a rule: the shortest one applies one production. A
  step records the reference it enters, so two references to one rule give two stopped paths.
* A plan is a function from the steps already taken, the first step first, to a policy. A constant
  plan is a policy; a deterministic plan is one whose policies are `0` or `1`.
* Total probability is a sum in `[0, ∞]`.

## Scope

* The law of stopped paths is given by the probabilities of the single stopped paths and their sums;
  it is not packaged as a measure.
* A walk that never stops is not an object of this module; what is proved is that the stopped paths
  have total probability one, under the conditions of the Main results.

## Tags

stopped path, policy, plan of descent, productive skeleton, total probability
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationNodes (Stepdata)

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The stopped paths -/

/-- **A stopped path** from a rule: apply a production and stop there, or apply a production, step
into one of its references and go on from the referenced rule. -/
inductive StoppedPath (G : Skeleton V) : V → Type _
  /-- Apply `p` and stop. -/
  | stop {R : V} (p : G.Production R) : StoppedPath G R
  /-- Apply `p`, step into the reference `o` and go on. -/
  | step {R : V} (p : G.Production R) (o : Σ S : V, Fin (G.mult R p S))
      (rest : StoppedPath G o.1) : StoppedPath G R

namespace StoppedPath

/-- The number of productions a stopped path applies. -/
def length : ∀ {R : V}, G.StoppedPath R → ℕ
  | _, .stop _ => 1
  | _, .step _ _ rest => rest.length + 1

/-- The product of a function of productions along a stopped path. -/
noncomputable def prodAlong (f : G.ProdFun) : ∀ {R : V}, G.StoppedPath R → ℝ
  | R, .stop p => f R p
  | R, .step p _ rest => f R p * prodAlong f rest

/-- The sum of a function of productions along a stopped path. -/
noncomputable def sumAlong (f : G.ProdFun) : ∀ {R : V}, G.StoppedPath R → ℝ
  | R, .stop p => f R p
  | R, .step p _ rest => f R p + sumAlong f rest

/-- The value of a function of productions at the production where a stopped path stops. -/
noncomputable def stopValue (f : G.ProdFun) : ∀ {R : V}, G.StoppedPath R → ℝ
  | R, .stop p => f R p
  | _, .step _ _ rest => stopValue f rest

/-- **The chance of a stopped path under a policy**: the product of the policy's choices, the
steps and the stop. The probabilities of the productions are not in it. -/
noncomputable def chance (θ : G.ConductancePolicy) : ∀ {R : V}, G.StoppedPath R → ℝ
  | R, .stop p => θ.stop R p
  | R, .step p o rest => θ.step R p o * chance θ rest

/-- **The chance of a stopped path under a plan**: the plan `Θ` gives, for every list of steps
already taken (the first step first), the policy used next. -/
noncomputable def planChance : (List (Stepdata G) → G.ConductancePolicy) →
    ∀ {R : V}, G.StoppedPath R → ℝ
  | Θ, R, .stop p => (Θ []).stop R p
  | Θ, R, .step p o rest =>
      (Θ []).step R p o * planChance (fun h => Θ (⟨⟨R, p⟩, o⟩ :: h)) rest

/-- A constant plan is its policy. -/
theorem planChance_const (θ : G.ConductancePolicy) :
    ∀ {R : V} (π : G.StoppedPath R), planChance (fun _ => θ) π = chance θ π
  | _, .stop _ => rfl
  | _, .step p o rest => congrArg (θ.step _ p o * ·) (planChance_const θ rest)

/-- The product along a stopped path of a positive function is positive. -/
theorem prodAlong_pos {f : G.ProdFun} (hf : ∀ R p, 0 < f R p) :
    ∀ {R : V} (π : G.StoppedPath R), 0 < prodAlong f π
  | R, .stop p => hf R p
  | R, .step p _ rest => mul_pos (hf R p) (prodAlong_pos hf rest)

/-- The product along a stopped path of a nonnegative function is nonnegative. -/
theorem prodAlong_nonneg {f : G.ProdFun} (hf : ∀ R p, 0 ≤ f R p) :
    ∀ {R : V} (π : G.StoppedPath R), 0 ≤ prodAlong f π
  | R, .stop p => hf R p
  | R, .step p _ rest => mul_nonneg (hf R p) (prodAlong_nonneg hf rest)

/-- The sum along a stopped path of a nonnegative function is nonnegative. -/
theorem sumAlong_nonneg {f : G.ProdFun} (hf : ∀ R p, 0 ≤ f R p) :
    ∀ {R : V} (π : G.StoppedPath R), 0 ≤ sumAlong f π
  | R, .stop p => hf R p
  | R, .step p _ rest => add_nonneg (hf R p) (sumAlong_nonneg hf rest)

/-- The value of a positive function where a stopped path stops is positive. -/
theorem stopValue_pos {f : G.ProdFun} (hf : ∀ R p, 0 < f R p) :
    ∀ {R : V} (π : G.StoppedPath R), 0 < stopValue f π
  | R, .stop p => hf R p
  | _, .step _ _ rest => stopValue_pos hf rest

/-- The chance of a stopped path under a policy is nonnegative. -/
theorem chance_nonneg (θ : G.ConductancePolicy) :
    ∀ {R : V} (π : G.StoppedPath R), 0 ≤ chance θ π
  | R, .stop p => θ.stop_nonneg R p
  | R, .step p o rest => mul_nonneg (θ.step_nonneg R p o) (chance_nonneg θ rest)

/-- The chance of a stopped path under a plan is nonnegative. -/
theorem planChance_nonneg : ∀ (Θ : List (Stepdata G) → G.ConductancePolicy) {R : V}
    (π : G.StoppedPath R), 0 ≤ planChance Θ π
  | Θ, R, .stop p => (Θ []).stop_nonneg R p
  | Θ, R, .step p o rest => mul_nonneg ((Θ []).step_nonneg R p o) (planChance_nonneg _ rest)

/-- The chance of a stopped path under a policy with positive choices is positive. -/
theorem chance_pos {θ : G.ConductancePolicy} (h0 : ∀ R p, 0 < θ.stop R p)
    (h : ∀ R p o, 0 < θ.step R p o) : ∀ {R : V} (π : G.StoppedPath R), 0 < chance θ π
  | R, .stop p => h0 R p
  | R, .step p o rest => mul_pos (h R p o) (chance_pos h0 h rest)

/-- The product along a stopped path is multiplicative in the function. -/
theorem prodAlong_mul (f g : G.ProdFun) : ∀ {R : V} (π : G.StoppedPath R),
    prodAlong (fun R p => f R p * g R p) π = prodAlong f π * prodAlong g π
  | _, .stop _ => rfl
  | _, .step p _ rest => by
      simp only [prodAlong]
      rw [prodAlong_mul f g rest]
      ring

/-- A stopped path is a production, or a production, a reference and a stopped path. -/
def equivSum (R : V) : G.StoppedPath R ≃ G.Production R ⊕
    (Σ c : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)), G.StoppedPath c.2.1) where
  toFun
    | .stop p => .inl p
    | .step p o rest => .inr ⟨⟨p, o⟩, rest⟩
  invFun
    | .inl p => .stop p
    | .inr c => .step c.1.1 c.1.2 c.2
  left_inv π := by cases π <;> rfl
  right_inv c := by rcases c with p | ⟨⟨p, o⟩, rest⟩ <;> rfl

/-! ### Sums over the stopped paths -/

/-- **The first step of a sum over stopped paths**, for a summable function with values in a
commutative monoid with a regular Hausdorff topology in which addition is continuous. -/
theorem tsum_eq_sum_add_tsum {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    [T3Space α] {R : V} {f : G.StoppedPath R → α}
    (h1 : Summable fun c : (Σ c : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)),
      G.StoppedPath c.2.1) => f (.step c.1.1 c.1.2 c.2))
    (h2 : ∀ p o, Summable fun rest => f (.step p o rest)) :
    ∑' π, f π = ∑ p : G.Production R, (f (.stop p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ∑' rest, f (.step p o rest)) := by
  have hA : HasSum (fun p : G.Production R => f (.stop p)) (∑ p, f (.stop p)) := hasSum_fintype _
  have hB := h1.hasSum
  have h : HasSum (fun c => f ((equivSum R).symm c)) (∑ p, f (.stop p) +
      ∑' c : (Σ c : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)), G.StoppedPath c.2.1),
        f (.step c.1.1 c.1.2 c.2)) := HasSum.sum hA hB
  rw [((equivSum R).symm.hasSum_iff.1 h).tsum_eq, Finset.sum_add_distrib,
    h1.tsum_sigma' fun c => h2 c.1 c.2, tsum_fintype, Fintype.sum_sigma]

/-- The first step of a sum over stopped paths in `[0, ∞]`. -/
theorem tsum_eq_sum_add_tsum_ennreal {R : V} (f : G.StoppedPath R → ℝ≥0∞) :
    ∑' π, f π = ∑ p : G.Production R, (f (.stop p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ∑' rest, f (.step p o rest)) :=
  tsum_eq_sum_add_tsum ENNReal.summable fun _ _ => ENNReal.summable

/-- The product, in `[0, ∞]`, of factors along a stopped path, `b` at a step and `a` at the stop;
the factors may depend on the steps already taken. -/
noncomputable def factorProd : (List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞) →
    (List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞) →
    ∀ {R : V}, G.StoppedPath R → ℝ≥0∞
  | a, _, R, .stop p => a [] R p
  | a, b, R, .step p o rest => b [] R p o *
      factorProd (fun h => a (⟨⟨R, p⟩, o⟩ :: h)) (fun h => b (⟨⟨R, p⟩, o⟩ :: h)) rest

/-- The first step of the sum of a product of factors. -/
theorem tsum_factorProd (a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞)
    (b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞)
    (R : V) :
    ∑' π : G.StoppedPath R, factorProd a b π = ∑ p : G.Production R, (a [] R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), b [] R p o * ∑' rest : G.StoppedPath o.1,
        factorProd (fun h => a (⟨⟨R, p⟩, o⟩ :: h)) (fun h => b (⟨⟨R, p⟩, o⟩ :: h)) rest) := by
  rw [tsum_eq_sum_add_tsum_ennreal]
  simp only [factorProd, ENNReal.tsum_mul_left]

/-- The sum of a product of factors over the stopped paths of at most `k` productions. -/
noncomputable def shortSum (k : ℕ) (a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞)
    (b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞)
    (R : V) : ℝ≥0∞ :=
  ∑' π : G.StoppedPath R, if π.length ≤ k then factorProd a b π else 0

/-- The sum over the stopped paths of no production is zero: each applies at least one. -/
theorem shortSum_zero (a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞)
    (b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞)
    (R : V) : shortSum 0 a b R = 0 := by
  rw [shortSum, ENNReal.tsum_eq_zero]
  intro π
  cases π <;> simp [length]

/-- The first step of the sum over the stopped paths of at most `k + 1` productions. -/
theorem shortSum_succ (k : ℕ) (a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞)
    (b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞)
    (R : V) :
    shortSum (k + 1) a b R = ∑ p : G.Production R, (a [] R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), b [] R p o *
        shortSum k (fun h => a (⟨⟨R, p⟩, o⟩ :: h)) (fun h => b (⟨⟨R, p⟩, o⟩ :: h)) o.1) := by
  rw [shortSum, tsum_eq_sum_add_tsum_ennreal]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun o _ => ?_)
  · simp [length, factorProd]
  · rw [shortSum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun rest => ?_
    simp only [length, factorProd, Nat.add_le_add_iff_right]
    split_ifs
    exacts [rfl, (mul_zero _).symm]

/-- The sum over the stopped paths of at most `k` productions is at most the whole sum. -/
theorem shortSum_le (k : ℕ) (a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞)
    (b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞)
    (R : V) : shortSum k a b R ≤ ∑' π : G.StoppedPath R, factorProd a b π :=
  ENNReal.tsum_le_tsum fun π => by split_ifs <;> simp

/-- **The sum of a product of factors is the least solution of its first-step system**: it lies
below every `x` with `Σ_p (a_p + Σ_o b_{p,o}·x_o) ≤ x`, the index of `x` being the steps already
taken and the current rule. -/
theorem tsum_factorProd_le {a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞}
    {b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞}
    {x : List (Stepdata G) → V → ℝ≥0∞}
    (hx : ∀ h R, ∑ p : G.Production R, (a h R p + ∑ o : (Σ S : V, Fin (G.mult R p S)),
      b h R p o * x (h ++ [⟨⟨R, p⟩, o⟩]) o.1) ≤ x h R) (R : V) :
    ∑' π : G.StoppedPath R, factorProd a b π ≤ x [] R := by
  have hk : ∀ (k : ℕ) (a : List (Stepdata G) → ∀ R, G.Production R → ℝ≥0∞)
      (b : List (Stepdata G) → ∀ R (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞)
      (x : List (Stepdata G) → V → ℝ≥0∞), (∀ h R, ∑ p : G.Production R, (a h R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), b h R p o * x (h ++ [⟨⟨R, p⟩, o⟩]) o.1) ≤ x h R) →
      ∀ R, shortSum k a b R ≤ x [] R := by
    intro k
    induction k with
    | zero => intro a b x _ R; rw [shortSum_zero]; exact zero_le
    | succ k ih =>
      intro a b x hx R
      rw [shortSum_succ]
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hx [] R)
      gcongr with o _
      exact ih _ _ (fun h => x (⟨⟨R, p⟩, o⟩ :: h)) (fun h T => hx (⟨⟨R, p⟩, o⟩ :: h) T) o.1
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  refine le_trans ?_ (hk (F.sup length) a b x hx R)
  calc ∑ π ∈ F, factorProd a b π
      = ∑ π ∈ F, if π.length ≤ F.sup length then factorProd a b π else 0 :=
        Finset.sum_congr rfl fun π hπ => (if_pos (Finset.le_sup (f := length) hπ)).symm
    _ ≤ _ := ENNReal.sum_le_tsum F

end StoppedPath

open StoppedPath

/-! ### The probability of a stopped path -/

section Mass

variable {Q γ m : G.ProdFun}

/-- **The probability of a stopped path** under a law of productions and a policy of descents. -/
noncomputable def pathMass (Q : G.ProdFun) (θ : G.ConductancePolicy) {R : V}
    (π : G.StoppedPath R) : ℝ := prodAlong Q π * chance θ π

/-- The probability of a stopped path is nonnegative when the function `Q` on productions is. -/
theorem pathMass_nonneg (hQ : ∀ R p, 0 ≤ Q R p) (θ : G.ConductancePolicy) {R : V}
    (π : G.StoppedPath R) : 0 ≤ pathMass Q θ π :=
  mul_nonneg (prodAlong_nonneg hQ π) (chance_nonneg θ π)

/-- The probability of a stopped path under a plan, as a product of factors, for a nonnegative
function `Q` on productions. -/
theorem ofReal_prodAlong_mul_planChance (hQ : ∀ R p, 0 ≤ Q R p) :
    ∀ (Θ : List (Stepdata G) → G.ConductancePolicy) {R : V} (π : G.StoppedPath R),
      ENNReal.ofReal (prodAlong Q π * planChance Θ π) =
        factorProd (fun h R p => ENNReal.ofReal (Q R p * (Θ h).stop R p))
          (fun h R p o => ENNReal.ofReal (Q R p * (Θ h).step R p o)) π
  | _, _, .stop _ => rfl
  | Θ, R, .step p o rest => by
      simp only [prodAlong, planChance, factorProd]
      rw [← ofReal_prodAlong_mul_planChance hQ _ rest,
        ← ENNReal.ofReal_mul (mul_nonneg (hQ R p) ((Θ []).step_nonneg R p o))]
      congr 1
      ring

/-- The probabilities of the choices at one rule add up to one: a production, then the stop or a
reference, under a proper law `Q` and a policy. -/
theorem sum_ofReal_mul_policy (hQ : G.IsProperLaw Q) (θ : G.ConductancePolicy) (R : V) :
    ∑ p : G.Production R, (ENNReal.ofReal (Q R p * θ.stop R p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (Q R p * θ.step R p o)) = 1 := by
  have h1 : ∀ p : G.Production R, ENNReal.ofReal (Q R p * θ.stop R p) +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (Q R p * θ.step R p o) =
        ENNReal.ofReal (Q R p) := fun p => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => mul_nonneg (hQ.1 R p) (θ.step_nonneg R p o),
      ← ENNReal.ofReal_add (mul_nonneg (hQ.1 R p) (θ.stop_nonneg R p))
        (Finset.sum_nonneg fun o _ => mul_nonneg (hQ.1 R p) (θ.step_nonneg R p o)),
      ← Finset.mul_sum, ← mul_add, θ.sum_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun p _ => h1 p,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => hQ.1 R p, hQ.2 R, ENNReal.ofReal_one]

/-- The inequality `1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` for a nonnegative `h`, read in `[0, ∞]`
at a proper law `Q` and a policy `θ`; `h(o)` is the value of `h` at the rule that `o` references. -/
theorem one_add_sum_ofReal_le (hQ : G.IsProperLaw Q) (θ : G.ConductancePolicy) {h : V → ℝ}
    (h0 : ∀ R, 0 ≤ h R) {R : V}
    (hh : 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * h o.1 ≤ h R) :
    1 + ∑ p : G.Production R, ∑ o : (Σ S : V, Fin (G.mult R p S)),
      ENNReal.ofReal (Q R p * θ.step R p o) * ENNReal.ofReal (h o.1) ≤ ENNReal.ofReal (h R) := by
  have hn : ∀ (p : G.Production R) (o : Σ S : V, Fin (G.mult R p S)),
      0 ≤ Q R p * θ.step R p o := fun p o => mul_nonneg (hQ.1 R p) (θ.step_nonneg R p o)
  have h1 : ∀ p : G.Production R, ∑ o : (Σ S : V, Fin (G.mult R p S)),
      ENNReal.ofReal (Q R p * θ.step R p o) * ENNReal.ofReal (h o.1) =
        ENNReal.ofReal (Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * h o.1) := by
    intro p
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun o _ => mul_nonneg (hQ.1 R p)
      (mul_nonneg (θ.step_nonneg R p o) (h0 o.1))]
    exact Finset.sum_congr rfl fun o _ => by rw [← ENNReal.ofReal_mul (hn p o), mul_assoc]
  have h2 : ∀ p : G.Production R,
      0 ≤ Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * h o.1 := fun p =>
    mul_nonneg (hQ.1 R p) (Finset.sum_nonneg fun o _ => mul_nonneg (θ.step_nonneg R p o) (h0 o.1))
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← ENNReal.ofReal_sum_of_nonneg fun p _ => h2 p,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun p _ => h2 p)]
  exact ENNReal.ofReal_le_ofReal hh

/-- **The stopped paths have total probability one when the descent is short on average.** Let `Q`
be a proper law and `Θ` a plan. If a finite `h ≥ 0` satisfies
`1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule for every policy `θ` the plan uses, `o`
running over the references of `p`, then the stopped paths from any rule have total probability one.
-/
theorem tsum_planMass_of_bound (hQ : G.IsProperLaw Q)
    {Θ : List (Stepdata G) → G.ConductancePolicy} {h : V → ℝ} (h0 : ∀ R, 0 ≤ h R)
    (hh : ∀ l R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      (Θ l).step R p o * h o.1 ≤ h R) (s : V) :
    ∑' π : G.StoppedPath s, ENNReal.ofReal (prodAlong Q π * planChance Θ π) = 1 := by
  have hle1 : ∑' π : G.StoppedPath s, ENNReal.ofReal (prodAlong Q π * planChance Θ π) ≤ 1 := by
    simp only [ofReal_prodAlong_mul_planChance hQ.1]
    refine tsum_factorProd_le (x := fun _ _ => 1) (fun l R => ?_) s
    simp only [mul_one]
    exact (sum_ofReal_mul_policy hQ (Θ l) R).le
  have hk : ∀ (k : ℕ) (Θ : List (Stepdata G) → G.ConductancePolicy),
      (∀ l R, 1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
        (Θ l).step R p o * h o.1 ≤ h R) → ∀ R, (k : ℝ≥0∞) ≤ ENNReal.ofReal (h R) +
          ∑ j ∈ Finset.range k, shortSum j
            (fun h R p => ENNReal.ofReal (Q R p * (Θ h).stop R p))
            (fun h R p o => ENNReal.ofReal (Q R p * (Θ h).step R p o)) R := by
    intro k
    induction k with
    | zero => intro Θ _ R; simp
    | succ k ih =>
      intro Θ hh R
      rw [Finset.sum_range_succ', shortSum_zero, add_zero]
      simp only [shortSum_succ]
      rw [Finset.sum_comm]
      calc ((k + 1 : ℕ) : ℝ≥0∞) = 1 + ∑ p : G.Production R,
            (ENNReal.ofReal (Q R p * (Θ []).stop R p) + ∑ o : (Σ S : V, Fin (G.mult R p S)),
              ENNReal.ofReal (Q R p * (Θ []).step R p o)) * k := by
            rw [← Finset.sum_mul, sum_ofReal_mul_policy hQ, one_mul, Nat.cast_add, Nat.cast_one,
              add_comm]
        _ ≤ 1 + ∑ p : G.Production R, (∑ j ∈ Finset.range k,
              ENNReal.ofReal (Q R p * (Θ []).stop R p) + ∑ o : (Σ S : V, Fin (G.mult R p S)),
              ENNReal.ofReal (Q R p * (Θ []).step R p o) * (ENNReal.ofReal (h o.1) +
                ∑ j ∈ Finset.range k, shortSum j
                  (fun h T q => ENNReal.ofReal (Q T q * (Θ (⟨⟨R, p⟩, o⟩ :: h)).stop T q))
                  (fun h T q i => ENNReal.ofReal
                    (Q T q * (Θ (⟨⟨R, p⟩, o⟩ :: h)).step T q i)) o.1)) := by
            gcongr with p _
            rw [add_mul, Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_comm (k : ℝ≥0∞)]
            gcongr with o _
            exact ih (fun h => Θ (⟨⟨R, p⟩, o⟩ :: h)) (fun l T => hh _ T) o.1
        _ = (1 + ∑ p : G.Production R, ∑ o : (Σ S : V, Fin (G.mult R p S)),
              ENNReal.ofReal (Q R p * (Θ []).step R p o) * ENNReal.ofReal (h o.1)) +
            ∑ p : G.Production R, ∑ j ∈ Finset.range k,
              (ENNReal.ofReal (Q R p * (Θ []).stop R p) + ∑ o : (Σ S : V, Fin (G.mult R p S)),
                ENNReal.ofReal (Q R p * (Θ []).step R p o) * shortSum j
                  (fun h T q => ENNReal.ofReal (Q T q * (Θ (⟨⟨R, p⟩, o⟩ :: h)).stop T q))
                  (fun h T q i => ENNReal.ofReal
                    (Q T q * (Θ (⟨⟨R, p⟩, o⟩ :: h)).step T q i)) o.1) := by
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range k)]
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            ring
        _ ≤ _ := by gcongr; exact one_add_sum_ofReal_le hQ (Θ []) h0 (hh [] R)
  refine le_antisymm hle1 (not_lt.1 fun hlt => ?_)
  set M := ∑' π : G.StoppedPath s, ENNReal.ofReal (prodAlong Q π * planChance Θ π) with hM
  have hMt : M ≠ ⊤ := ne_top_of_lt hlt
  have hM1 : M.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hMt ENNReal.one_ne_top).2 hlt
  obtain ⟨k, hk'⟩ := exists_nat_gt (h s / (1 - M.toReal))
  have h1 : (k : ℝ≥0∞) ≤ ENNReal.ofReal (h s) + k * M := by
    refine (hk k Θ hh s).trans ?_
    gcongr
    calc _ ≤ ∑ _j ∈ Finset.range k, M := Finset.sum_le_sum fun j _ => by
          rw [hM]
          simp only [ofReal_prodAlong_mul_planChance hQ.1]
          exact shortSum_le j _ _ s
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hMt⟩) h1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hMt),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (h0 s)] at h2
  rw [div_lt_iff₀ (sub_pos.2 hM1)] at hk'
  linarith

/-- **A strictly positive proper law on a productive skeleton keeps every descent short on
average**: there is one finite nonnegative `h` with `1 + Σ_p P(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` for
every policy `θ` and every rule `R`, `o` running over the references of `p`. -/
theorem exists_descent_bound (hG : G.Productive) {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) :
    ∃ h : V → ℝ, (∀ R, 0 ≤ h R) ∧ ∀ (θ : G.ConductancePolicy) (R : V),
      1 + ∑ p : G.Production R, P R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
        θ.step R p o * h o.1 ≤ h R := by
  classical
  obtain ⟨δ, hδ0, hδ'⟩ := Finite.exists_pos_le_of_forall_pos
    (f := fun c : (Σ R : V, G.Production R) => P c.1 c.2) fun c => hpos _ _
  have hδ : ∀ (R : V) (p : G.Production R), δ ≤ P R p := fun R p => hδ' ⟨R, p⟩
  set D := Finset.univ.sup G.depth with hD
  have hdD : ∀ R, G.depth R ≤ D := fun R => Finset.le_sup (Finset.mem_univ R)
  have hP1 : ∀ (R : V) (p : G.Production R), P R p ≤ 1 := fun R p => by
    rw [← hP.2 R]; exact Finset.single_le_sum (fun q _ => hP.1 R q) (Finset.mem_univ p)
  -- without a rule there is nothing to show; otherwise the floor is at most one
  rcases isEmpty_or_nonempty V with hV | ⟨⟨R₀⟩⟩
  · exact ⟨0, fun R => le_rfl, fun _ R => (hV.false R).elim⟩
  have hδ1 : δ ≤ 1 := (hδ R₀ (Classical.choice (G.nonempty R₀))).trans (hP1 _ _)
  set η := δ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by linarith
  set L := 2 / (δ * η ^ D) with hL
  have hL0 : 0 < L := by positivity
  have hpow1 : ∀ n : ℕ, η ^ n ≤ 1 := fun n => pow_le_one₀ hη0.le hη1
  refine ⟨fun R => L * (1 - η ^ G.depth R),
    fun R => mul_nonneg hL0.le (sub_nonneg.2 (hpow1 _)), fun θ R => ?_⟩
  obtain ⟨p₀, hp₀⟩ := G.exists_witness_production (hG R)
  have hθs : ∀ p : G.Production R, ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ≤ 1 :=
    fun p => by linarith [θ.sum_eq_one R p, θ.stop_nonneg R p]
  have hgen : ∀ (p : G.Production R) (c : ℝ), 0 ≤ c → (∀ o : (Σ S : V, Fin (G.mult R p S)),
      L * (1 - η ^ G.depth o.1) ≤ c) → ∑ o : (Σ S : V, Fin (G.mult R p S)),
        θ.step R p o * (L * (1 - η ^ G.depth o.1)) ≤ c := fun p c hc h => by
    calc _ ≤ ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o * c :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (θ.step_nonneg R p o)
      _ = (∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o) * c := by rw [Finset.sum_mul]
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (hθs p) hc
      _ = c := one_mul c
  have hallL : ∀ p : G.Production R, ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * (L * (1 - η ^ G.depth o.1)) ≤ L := fun p =>
    hgen p L hL0.le fun o => by
      have := pow_pos hη0 (G.depth o.1)
      nlinarith
  -- the depth of `R` is positive
  obtain ⟨e, he⟩ : ∃ e, G.depth R = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have hmem := G.mem_prodStage_depth (hG R)
    rw [h0] at hmem
    simp [prodStage] at hmem
  have hp₀' : ∑ o : (Σ S : V, Fin (G.mult R p₀ S)),
      θ.step R p₀ o * (L * (1 - η ^ G.depth o.1)) ≤ L * (1 - η ^ e) :=
    hgen p₀ _ (mul_nonneg hL0.le (sub_nonneg.2 (hpow1 _))) fun o => by
      have h1 : G.depth o.1 < G.depth R := hp₀ o.1 (by have := o.2.pos; omega)
      have h2 : η ^ e ≤ η ^ G.depth o.1 := pow_le_pow_of_le_one hη0.le hη1 (by omega)
      exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
  have hsum : ∑ p : G.Production R, P R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
      θ.step R p o * (L * (1 - η ^ G.depth o.1)) ≤ L - P R p₀ * (L * η ^ e) := by
    calc _ ≤ ∑ p : G.Production R, (P R p * L - if p = p₀ then P R p₀ * (L * η ^ e) else 0) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hp
          · subst hp
            calc _ ≤ P R p * (L * (1 - η ^ e)) := mul_le_mul_of_nonneg_left hp₀' (hP.1 R p)
              _ = _ := by ring
          · rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hallL p) (hP.1 R p)
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2 R, one_mul, Finset.sum_ite_eq',
            if_pos (Finset.mem_univ _)]
  have h1 : δ * (L * η ^ e) ≤ P R p₀ * (L * η ^ e) :=
    mul_le_mul_of_nonneg_right (hδ R p₀) (by positivity)
  have h2 : 2 ≤ δ * (L * η ^ e) := by
    have h3 : η ^ D ≤ η ^ e := pow_le_pow_of_le_one hη0.le hη1 (by have := hdD R; omega)
    have h4 : δ * (L * η ^ D) = 2 := by rw [hL]; field_simp
    rw [← h4]
    gcongr
  have h5 : L * η ^ G.depth R = δ * (L * η ^ e) / 2 := by rw [he, pow_succ, hη]; ring
  simp only at hsum ⊢
  rw [mul_sub, mul_one, h5]
  linarith

/-- **A policy that stops everywhere with positive probability keeps the descent short on average**
under every proper law `Q`: for such a policy `θ` there is a finite nonnegative `h` with
`1 + Σ_p Q(p|R)·Σ_o θ_{p,o}·h(o) ≤ h(R)` at every rule `R`, `o` running over the references of `p`.
-/
theorem exists_descent_bound_of_stop_pos (hQ : G.IsProperLaw Q) {θ : G.ConductancePolicy}
    (hθ : ∀ R p, 0 < θ.stop R p) :
    ∃ h : V → ℝ, (∀ R, 0 ≤ h R) ∧ ∀ R : V,
      1 + ∑ p : G.Production R, Q R p * ∑ o : (Σ S : V, Fin (G.mult R p S)),
        θ.step R p o * h o.1 ≤ h R := by
  obtain ⟨κ, hκ0, hκ'⟩ := Finite.exists_pos_le_of_forall_pos
    (f := fun c : (Σ R : V, G.Production R) => θ.stop c.1 c.2) fun c => hθ _ _
  have hκ : ∀ (R : V) (p : G.Production R), κ ≤ θ.stop R p := fun R p => hκ' ⟨R, p⟩
  refine ⟨fun _ => 1 / κ, fun _ => by positivity, fun R => ?_⟩
  calc _ ≤ 1 + ∑ p : G.Production R, Q R p * ((1 - κ) * (1 / κ)) := by
        gcongr with p _
        · exact hQ.1 R p
        · rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [θ.sum_eq_one R p, hκ R p]) (by positivity)
    _ = 1 / κ := by rw [← Finset.sum_mul, hQ.2 R]; field_simp; ring

/-- **Every plan of descent stops**, under a positive proper law on a productive skeleton: the
stopped paths from any rule have total probability one, whatever the plan. -/
theorem tsum_planMass_of_isPositiveLaw (hG : G.Productive) {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (Θ : List (Stepdata G) → G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, ENNReal.ofReal (prodAlong P π * planChance Θ π) = 1 := by
  obtain ⟨h, h0, hh⟩ := exists_descent_bound hG hP hpos
  exact tsum_planMass_of_bound hP h0 (fun l R => hh (Θ l) R) s

/-- **A policy that stops everywhere with positive probability stops** under every proper law: the
stopped paths from any rule have total probability one. -/
theorem tsum_pathMass_of_stop_pos (hQ : G.IsProperLaw Q) {θ : G.ConductancePolicy}
    (hθ : ∀ R p, 0 < θ.stop R p) (s : V) :
    ∑' π : G.StoppedPath s, ENNReal.ofReal (pathMass Q θ π) = 1 := by
  obtain ⟨h, h0, hh⟩ := exists_descent_bound_of_stop_pos hQ hθ
  rw [← tsum_planMass_of_bound hQ (Θ := fun _ => θ) h0 (fun _ R => hh R) s]
  exact tsum_congr fun π => by rw [pathMass, planChance_const]

end Mass

end Skeleton

end PricedGrammars
