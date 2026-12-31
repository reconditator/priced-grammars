/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments

/-!
# The production charge at a general charge

The harmonic construction of `PricedGrammars.Skeleton.Basic` prices a production at
`γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)`: the traversal charge `1 + κ_p` plus the
continuation over the references. The traversal charge is *hardwired* there
— every production is charged at least one unit. This file rebuilds the same
construction with the charge as a **parameter**:

    `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`   (`Skeleton.prodCharge γ x`)
    `Φ_γ(x)(R) = n_R / Σ_p γ_x(p)⁻¹`   (`chargedPhi`)
    `P_γ(p∣R) = Γ̄(R) / (n_R·γ_{Γ̄}(p))`   (`chargedP`)

for an arbitrary charge `γ : ∀ R, G.Production R → ℝ`. Nothing about the shape of
the construction changes; what changes is which productions are charged, and
therefore what the fixed point's value at a rule *measures*.

The production charge is `Skeleton.prodCharge γ x`, read at the charge `γ` and
the state `x`; the operator and the assignment are built on it here.

## Main definitions

* `chargedPhi` — the charge-general charged operator `Φ_γ`.
* `chargedP` — the charge-general assignment `P_γ(p∣R)`.
* `IsChargedFixedPoint` — the fixed-point predicate for `Φ_γ`.
* `chargePerNode` — the charge per node `d_γ(R) = Σ_p P(p∣R)·γ_p`.
* `stepCharge` — the traversal charge `γ_p = 1 + κ_p` hardwired into the construction of
  `PricedGrammars.Skeleton.Basic`.

## Main results

### What survives verbatim, and what does not

The per-rule identities below survive, because each is an identity in the production charge
and never inspects it:

* the **equal-share identity** `P_γ(p∣R)·γ_{Γ̄}(p) = Γ̄(R)/n_R`
  (`chargedP_mul_prodCharge`) — an identity of the pricing rule alone, at
  every state, fixed point or not, wherever the production charge of `p` is nonzero;
* the **affine identity** `Γ̄ = d_γ + M·Γ̄` (`eq_chargePerNode_add_mulVec`) with
  `d_γ(R) = Σ_p P_γ(p∣R)·γ_p` (`chargePerNode`) and the *same* mean
  matrix construction `M = meanMatrix P_γ`, which reads the charge only through
  the assignment `P_γ` — on a
  skeleton, at every state with positive production charges, not only at a fixed
  point;
* **normalization** `Σ_p P_γ(p∣R) = 1` at a rule (`sum_chargedP`) — this
  is what the fixed-point equation adds (with positive production charges).

What does not survive is the *free* positivity of the production charge. With the hardwired `1`
every production charge is `≥ 1` at every nonnegative state; with a nonnegative function in place of
the charge a production charge can vanish — at a strictly positive state, at a production with
charge zero and no references — and then its term drops out of the harmonic sum (`0⁻¹ = 0` in
`chargedPhi`); at a nonnegative state the operator is `0` only where every term vanishes. Positivity
of the production charge is therefore a hypothesis here (`prodCharge_pos` gives it at a strictly
positive state for a production that is charged or has a reference); the structural condition that
supplies it is `NoFreeDerivation`, in `PricedGrammars.ChargedOperator.ChargedWellPosed`.

### Joint monotonicity

`ChargedSolveBracket.prodCharge_le_prodCharge` — a production charge is monotone in the
charge and the state jointly: raising either raises `γ_x(p)`.

### The production charge dominates its references

`add_le_prodCharge` — at a nonnegative state, a production charge is at least `c + x(S)`
for every rule `S` the production references, whenever `c` bounds the
production's charge from below. This is the quantitative form of "a charged
production pays for what it references".

### Positive homogeneity

Scaling the charge and the state together by `c > 0` scales the operator:
`Φ_{cγ}(c·x) = c·Φ_γ(x)` (`chargedPhi_smul`, from `prodCharge_smul`). The hardwired `1` of
the step charge breaks this homogeneity.

## Modeling decisions

* **The charge is an arbitrary real function** `γ : ∀ R, G.Production R → ℝ`; signs
  are hypotheses of individual statements, never of the definitions.
* **Equal shares.** `chargedP` is the pricing output at equal shares,
  `P(p∣R) = Γ̄(R) / (n_R · γ_{Γ̄}(p))`: every production of a rule receives the
  same share `Γ̄(R)/n_R` of its production charge (`chargedP_mul_prodCharge`). No other share
  vector appears in this file.
* **Junk values.** `chargedP` is a
  real division and returns `0` where the production charge vanishes — the statements that
  read it assume nonzero or positive production charges.
* **The step instance.** `stepCharge` (`γ_p = 1 + κ_p`) is the charge of the construction
  of `PricedGrammars.Skeleton.Basic`; the objects here are written so that they read
  as
  that construction at this charge, but no lemma of this module states the identification.

## Scope

* Existence, uniqueness and positivity of a charged fixed point are not proved
  here; `sum_chargedP` and the fixed-point statements take the fixed point as a
  hypothesis.
* Production charge positivity is assumed wherever it is needed; this file does not derive
  it from a structural condition on the charge.
* Only equal shares are covered.

## Tags

skeleton, charge, harmonic mean, production charge, fixed point, homogeneity
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The charge-general objects -/

section Definitions

variable (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ)

/-- **The charge-general charged operator**
`Φ_γ(x)(R) = n_R / Σ_p γ_x(p)⁻¹`. JUNK VALUE: a production with `γ_x(p) = 0` enters the sum as `0`,
not `⊤`. -/
noncomputable def chargedPhi (R : V) : ℝ :=
  (G.n R : ℝ) / ∑ p : G.Production R, (G.prodCharge γ x p)⁻¹

/-- **The charge-general assignment** `P_γ(p∣R) = Γ̄(R)/(n_R·γ_{Γ̄}(p))`:
probability priced in inverse proportion to the production charge. JUNK VALUE: `0` where
`γ_{Γ̄}(p) = 0`. -/
noncomputable def chargedP {R : V} (p : G.Production R) : ℝ :=
  x R / ((G.n R : ℝ) * G.prodCharge γ x p)

/-- A state `x` is a *charged fixed point* when `Φ_γ x = x` pointwise. -/
def IsChargedFixedPoint : Prop := ∀ R, G.chargedPhi γ x R = x R

/-- **The charge per node** `d^γ_Q(R) = Σ_p Q(p∣R)·γ_p` of an arbitrary
assignment `Q` (read by the chart when `Q` is an external law): the companion of `meanMatrix`
on the charge axis. -/
noncomputable def chargePerNode (Q : ∀ R, G.Production R → ℝ) : V → ℝ :=
  fun R => ∑ p : G.Production R, Q R p * γ R p

/-- **The charge per node is the row mean** `Skeleton.statRowMean` with the charge as the statistic,
by definition. The row mean is the name at any real statistic. -/
lemma chargePerNode_eq_statRowMean (Q : ∀ R, G.Production R → ℝ) :
    G.chargePerNode γ Q = G.statRowMean Q γ := rfl

end Definitions

/-- **The step charge** `γ_p = 1 + κ_p`: the traversal charge hardwired into
the basic construction. -/
def stepCharge : ∀ R, G.Production R → ℝ := fun R p => 1 + G.cost R p

/-! ### Elementary structure of the production charge -/

section ProductionCharge

variable {G} {γ : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- The production charge is nonnegative at a nonnegative function in place of the charge and a
nonnegative state. -/
lemma prodCharge_nonneg (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    0 ≤ G.prodCharge γ x p :=
  add_nonneg (hγ R p) (Finset.sum_nonneg fun S _ =>
    mul_nonneg (Nat.cast_nonneg _) (hx S))

/-- The production charge is monotone in the state. -/
lemma prodCharge_mono (hxy : ∀ S, x S ≤ y S) {R : V} (p : G.Production R) :
    G.prodCharge γ x p ≤ G.prodCharge γ y p := by
  have h : ∑ S, (G.mult R p S : ℝ) * x S ≤ ∑ S, (G.mult R p S : ℝ) * y S :=
    Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (hxy S) (Nat.cast_nonneg _)
  simp only [prodCharge]
  linarith

/-- **Production charge positivity.** At a strictly positive state, with a nonnegative function in
place of the charge, the production charge of a production is positive as soon as the production is
charged or has a reference — the two ways a production can fail to be free. -/
lemma prodCharge_pos (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hx : ∀ S, 0 < x S) {R : V} {p : G.Production R}
    (hp : γ R p ≠ 0 ∨ ∃ S, G.mult R p S ≠ 0) :
    0 < G.prodCharge γ x p := by
  have hsum : 0 ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S).le
  rcases hp with hc | ⟨S, hS⟩
  · have := lt_of_le_of_ne (hγ R p) (Ne.symm hc)
    simpa only [prodCharge] using add_pos_of_pos_of_nonneg this hsum
  · have hpos : 0 < (G.mult R p S : ℝ) * x S :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hS) (hx S)
    have : 0 < ∑ T, (G.mult R p T : ℝ) * x T :=
      Finset.sum_pos' (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hx T).le)
        ⟨S, Finset.mem_univ S, hpos⟩
    simpa only [prodCharge] using add_pos_of_nonneg_of_pos (hγ R p) this

/-- The denominator of the charged operator is positive at a rule with
positive production charges. -/
lemma sum_inv_prodCharge_pos {R : V}
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p) :
    0 < ∑ p : G.Production R, (G.prodCharge γ x p)⁻¹ := by
  have := G.nonempty R
  exact Finset.sum_pos (fun p _ => inv_pos.mpr (hw p)) Finset.univ_nonempty

/-- At a rule the charged operator is the harmonic mean of the production charges. -/
lemma chargedPhi_apply {R : V} :
    G.chargedPhi γ x R
      = (G.n R : ℝ) / ∑ p : G.Production R, (G.prodCharge γ x p)⁻¹ := by
  rw [chargedPhi]

/-- The charged operator is positive at a rule with positive production charges. -/
lemma chargedPhi_pos {R : V}
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p) :
    0 < G.chargedPhi γ x R := by
  rw [chargedPhi_apply]
  exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Fintype.card_ne_zero (α := G.Production R)))
    (sum_inv_prodCharge_pos hw)

end ProductionCharge

/-! ### The production charge against the charge, and along segments of the state -/

section ChargeComparison

variable {G} {γ γ' : ∀ R, G.Production R → ℝ} {x : V → ℝ}

/-- On the nonnegative orthant the production charge of a production is at least its charge. -/
lemma charge_le_prodCharge (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    γ R p ≤ G.prodCharge γ x p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))

/-- The production charge is nondecreasing in the charge. -/
lemma prodCharge_mono_charge (hγγ' : ∀ R p, γ R p ≤ γ' R p) (x : V → ℝ) {R : V}
    (p : G.Production R) : G.prodCharge γ x p ≤ G.prodCharge γ' x p :=
  add_le_add (hγγ' R p) le_rfl

/-- The production charge is affine in the state: `γ_{a·x + (1−a)·y}(p) = a·γ_x(p) +
(1−a)·γ_y(p)`. -/
lemma prodCharge_convex_comb (γ : ∀ R, G.Production R → ℝ) (x y : V → ℝ) (a : ℝ) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (fun S => a * x S + (1 - a) * y S) p
      = a * G.prodCharge γ x p + (1 - a) * G.prodCharge γ y p := by
  have h : ∑ S, (G.mult R p S : ℝ) * (a * x S + (1 - a) * y S)
      = a * ∑ S, (G.mult R p S : ℝ) * x S + (1 - a) * ∑ S, (G.mult R p S : ℝ) * y S := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp only [prodCharge, h]
  ring

end ChargeComparison

/-! ### The production charge dominates each referenced rule -/

section Domination

variable {G}

/-- **A production charge dominates each referenced rule by the charge floor**: if `x ≥ 0`,
the production `p` references `S`, and `c ≤ γ_p`, then `c + x(S) ≤ γ_x(p)`. -/
lemma add_le_prodCharge {γ : ∀ R, G.Production R → ℝ} {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V}
    {p : G.Production R} {c : ℝ} (hc : c ≤ γ R p) {S : V} (hS : G.mult R p S ≠ 0) :
    c + x S ≤ G.prodCharge γ x p := by
  have h1 : (1 : ℝ) ≤ (G.mult R p S : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
  have h2 : x S ≤ (G.mult R p S : ℝ) * x S := le_mul_of_one_le_left (hx S) h1
  have h3 : (G.mult R p S : ℝ) * x S ≤ ∑ T, (G.mult R p T : ℝ) * x T :=
    Finset.single_le_sum (f := fun T => (G.mult R p T : ℝ) * x T)
      (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hx T)) (Finset.mem_univ S)
  unfold prodCharge
  linarith

end Domination

/-! ### Equal shares, normalization, and the affine identity -/

section Shares

variable {G} {γ : ∀ R, G.Production R → ℝ} {Γ : V → ℝ}

/-- **The equal-share identity.** The charged assignment gives every production of a rule the same
share `Γ(R)/n_R` of the production charge. It is an identity of the pricing rule alone: no fixed
point, no normalization, and no sign condition enters. Here the production charge of the production
is nonzero. -/
theorem chargedP_mul_prodCharge {R : V} {p : G.Production R}
    (hw : G.prodCharge γ Γ p ≠ 0) :
    G.chargedP γ Γ p * G.prodCharge γ Γ p = Γ R / (G.n R : ℝ) := by
  have hn : (G.n R : ℝ) ≠ 0 := by
    have : 0 < G.n R := Fintype.card_pos_iff.mpr ⟨p⟩
    exact_mod_cast this.ne'
  rw [chargedP]
  field_simp

/-- The charged assignment is strictly positive at a strictly positive state
with finite positive production charges. -/
lemma chargedP_pos (hΓ : ∀ S, 0 < Γ S)
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ Γ p) {R : V}
    (p : G.Production R) : 0 < G.chargedP γ Γ p :=
  div_pos (hΓ R) (mul_pos
    (by exact_mod_cast Nat.pos_of_ne_zero (Fintype.card_ne_zero (α := G.Production R)))
    (hw R p))

/-- **The fixed-point equation normalises the rows.** At a charged fixed point with positive
production charges the charged assignment is a probability assignment on every rule. -/
theorem sum_chargedP (hfix : G.IsChargedFixedPoint γ Γ)
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ Γ p) {R : V}
    : ∑ p : G.Production R, G.chargedP γ Γ p = 1 := by
  have hn : (0 : ℝ) < (G.n R : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Fintype.card_ne_zero (α := G.Production R))
  have hD : 0 < ∑ p : G.Production R, (G.prodCharge γ Γ p)⁻¹ :=
    sum_inv_prodCharge_pos (hw R)
  have hΓR : Γ R = (G.n R : ℝ) / ∑ p : G.Production R, (G.prodCharge γ Γ p)⁻¹ := by
    rw [← hfix R, chargedPhi_apply]
  calc ∑ p : G.Production R, G.chargedP γ Γ p
      = Γ R / (G.n R : ℝ) * ∑ p : G.Production R, (G.prodCharge γ Γ p)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [chargedP, ← div_div, div_eq_mul_inv]
    _ = 1 := by
        rw [hΓR]
        have hcancel : ((G.n R : ℝ) / ∑ p : G.Production R, (G.prodCharge γ Γ p)⁻¹)
            / (G.n R : ℝ) = (∑ p : G.Production R, (G.prodCharge γ Γ p)⁻¹)⁻¹ := by
          field_simp
        rw [hcancel, inv_mul_cancel₀ hD.ne']

/-- **The affine identity, expanded per rule.** For any assignment and any
state, `Σ_p P(p∣R)·γ_x(p) = d_γ(R) + (M·x)(R)`: the production charge distributed
through the assignment splits into the charge per node and the mean-matrix
continuation. A pure algebraic identity. -/
lemma sum_mul_prodCharge (P : ∀ R, G.Production R → ℝ)
    (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R : V) :
    ∑ p : G.Production R, P R p * G.prodCharge γ x p
      = G.chargePerNode γ P R + (G.meanMatrix P *ᵥ x) R := by
  calc ∑ p : G.Production R, P R p * G.prodCharge γ x p
      = ∑ p : G.Production R,
          (P R p * γ R p + P R p * ∑ S, (G.mult R p S : ℝ) * x S) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [prodCharge]; ring
    _ = (∑ p : G.Production R, P R p * γ R p)
          + ∑ p : G.Production R, P R p * ∑ S, (G.mult R p S : ℝ) * x S :=
        Finset.sum_add_distrib
    _ = G.chargePerNode γ P R
          + ∑ p : G.Production R, ∑ S, P R p * ((G.mult R p S : ℝ) * x S) := by
        rw [chargePerNode]
        congr 1
        exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    _ = G.chargePerNode γ P R
          + ∑ S, ∑ p : G.Production R, P R p * ((G.mult R p S : ℝ) * x S) := by
        rw [Finset.sum_comm]
    _ = G.chargePerNode γ P R + (G.meanMatrix P *ᵥ x) R := by
        rw [Matrix.mulVec_apply_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [meanMatrix_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring

/-- **Coherence is an identity of the pricing rule.** At ANY state with positive production
charges — fixed point or not — the state solves the affine system induced by its own
charged assignment: `Γ = d_γ + M·Γ`. The mean matrix is the ordinary one; the charge enters only
through `d_γ`. Together with `sum_chargedP` this locates the content of the
fixed-point equation: coherence holds without it, and what the equation adds is
that the assignment is normalized. -/
theorem eq_chargePerNode_add_mulVec
    (hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ Γ p)
    :
    Γ = G.chargePerNode γ (fun _R p => G.chargedP γ Γ p)
      + G.meanMatrix (fun _R p => G.chargedP γ Γ p) *ᵥ Γ := by
  funext R
  have hn : (0 : ℝ) < (G.n R : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Fintype.card_ne_zero (α := G.Production R))
  have hshare : ∑ p : G.Production R, G.chargedP γ Γ p * G.prodCharge γ Γ p
      = Γ R := by
    have hcongr : ∀ p : G.Production R,
        G.chargedP γ Γ p * G.prodCharge γ Γ p = Γ R / (G.n R : ℝ) :=
      fun p => chargedP_mul_prodCharge (hw R p).ne'
    have hcard : (Finset.univ : Finset (G.Production R)).card = G.n R := Finset.card_univ
    rw [Finset.sum_congr rfl fun p _ => hcongr p, Finset.sum_const, hcard,
      nsmul_eq_mul]
    field_simp
  rw [Pi.add_apply, ← sum_mul_prodCharge]
  exact hshare.symm

end Shares

/-! ### Positive homogeneity of the charge axis -/

section Homogeneity

variable {G} (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) {c : ℝ}

/-- Scaling the charge and the state scales the production charge. -/
lemma prodCharge_smul {R : V} (p : G.Production R) :
    G.prodCharge (fun R p => c * γ R p) (fun S => c * x S) p
      = c * G.prodCharge γ x p := by
  simp only [prodCharge, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **The charged operator is positively homogeneous of degree one** in the
charge and the state jointly. -/
lemma chargedPhi_smul (hc : 0 < c) (R : V) :
    G.chargedPhi (fun R p => c * γ R p) (fun S => c * x S) R
      = c * G.chargedPhi γ x R := by
  rw [chargedPhi_apply, chargedPhi_apply,
    Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => by
      rw [prodCharge_smul γ x p, mul_inv],
    ← Finset.mul_sum]
  field_simp

end Homogeneity

end Skeleton

namespace ChargedSolveBracket

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}
variable {γ γ' : ∀ R, G.Production R → ℝ} {x y : V → ℝ}

/-- The production charge is monotone in the charge and the state jointly. -/
theorem prodCharge_le_prodCharge (hγ : ∀ R (p : G.Production R), γ R p ≤ γ' R p) (hxy : ∀ S, x S ≤ y
    S)
    {R : V} (p : G.Production R) : G.prodCharge γ x p ≤ G.prodCharge γ' y p :=
  add_le_add (hγ R p)
    (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hxy S) (Nat.cast_nonneg _))

end ChargedSolveBracket

end PricedGrammars
