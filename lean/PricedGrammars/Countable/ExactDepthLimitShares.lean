/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ExactDepthLimit
import PricedGrammars.Countable.DrawLaw

/-!
# The exact depth limit where every rule has finitely many productions: bounded heights, the copies'
shares, the start shares

Where every rule has finitely many productions a countable skeleton has finitely many derivations of
height at most `n` from each rule (Kőnig's lemma in its plain form, by induction on `n`). So at a
proper law every charge mass of a fixed height, `C_h = Σ_{height τ = h} Q(τ)·Γ(τ)`, is finite, and,
with `q(s) > 0` and a positive fresh-start charge, the start row of the exact depth limit converges,
height by height, to a probability vector exactly when the conditioned law has finite expected
charge, every start share tending to `0` otherwise, with no hypothesis on the `C_h`.

The share vector the chart reads off the law on the exact depth limit at a copy `⟨R, h⟩` is
`Q(e)·(γ(p) + Σ_z E(S_z, c_z))/E(R, h)` at a kept replicated production `e = ⟨p, c⟩`, where
`Q(e) = Q(p|R)·Π_z Q_{S_z}(height = c_z)/Q_R(height = h)` is its row and `E(R, h)` is the expected
charge given the height (`CountableSkeleton.heightExpectedCharge`): no quantity in it reads the
cap, so the copies' share vectors do not depend on the cap.

## Main definitions

* `CountableSkeleton.heightExpectedCharge` — the expected charge given the height,
  `E(R, h) = Σ_{height τ = h} Q(τ)·Γ(τ) / Q_R(height = h)`.

## Main results

* `CountableSkeleton.finite_height_le` — where every rule has finitely many productions, finitely
  many derivations of height at most `n` from every rule.
* `CountableSkeleton.Derivation.height_le_nodeCount` — the height is at most the node count.
* `CountableSkeleton.tsum_ite_mul_accumulatedCharge_ne_top_of_height_le`,
  `CountableSkeleton.tsum_ite_height_eq_mul_accumulatedCharge_ne_top`,
  `CountableSkeleton.tsum_ite_nodeCount_eq_mul_accumulatedCharge_ne_top` — where every rule has
  finitely many productions and a proper law, the charge mass of any set of bounded height is
  finite: `C_h < ∞` at every height, and the charge mass of every size is finite.
* `CountableSkeleton.LabeledCopy.copyMult_sum` — a sum over the reference multiset of a replicated
  production is a sum over its references.
* `CountableSkeleton.LabeledCopy.tendsto_heightStartShare_of_eq_top_of_hasFiniteProductions` — where
  every rule has finitely many productions, where the conditioned law has infinite expected charge
  every start share tends to `0`.
* `CountableSkeleton.LabeledCopy.exists_tendsto_heightStartShare_iff_of_hasFiniteProductions` —
  where every rule has finitely many productions, `q(s) > 0` and a positive fresh-start charge, the
  start shares converge to a probability vector iff `Σ_τ Q(τ)·Γ(τ) < ∞`.
* `CountableSkeleton.LabeledCopy.expectedCharge_exactDepthLimit_some_eq` — the expected
  charge of a copy is `E(R, h)`.
* `CountableSkeleton.LabeledCopy.chartInv_exactDepthLimit_some` — the share vector at a copy, in
  cap-free quantities.

## Modeling decisions

* **Finitely many productions at every rule** is `CountableSkeleton.HasFiniteProductions`; the set
  of rules may be infinite.
* **The expected charge given the height** is a quotient in `[0, ∞]`; at a height of zero mass it
  is the junk value `0/0 = 0`, never read at a copy of the exact depth limit (whose heights have
  nonzero mass).
* **"Does not depend on the cap"** is stated by a formula whose right side does not mention the
  cap; the copy itself is a rule of the live part at the cap `K`, so the statement is at every cap
  at which the copy is reached.

## Scope

* Finitely many productions at every rule is used for the finiteness of `C_h` only; with countably
  many productions at a rule `C_h` may be infinite and the start-row theorem
  `CountableSkeleton.LabeledCopy.exists_tendsto_heightStartShare_iff` keeps `∀ h, C_h < ∞` as a
  hypothesis.
* The share vector at the fresh start is the start share `heightStartShare`, which does depend on
  the cap.

## Tags

exact depth limit, Kőnig's lemma, finitely many productions at every rule, share vector, expected
charge, height
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v

section FiniteRows

variable {V : Type*} {G : CountableSkeleton V}

/-- **Finitely many derivations of bounded height where every rule has finitely many productions**:
when every rule has finitely many productions, every rule has finitely many derivations of height at
most `n`. -/
theorem finite_height_le (hrow : G.HasFiniteProductions) (n : ℕ) (R : V) :
    Finite {τ : G.Derivation R // τ.height ≤ n} := by
  induction n generalizing R with
  | zero =>
    have : IsEmpty {τ : G.Derivation R // τ.height ≤ 0} :=
      ⟨fun τ => by have := τ.1.one_le_height; have := τ.2; omega⟩
    infer_instance
  | succ n ih =>
    have := hrow R
    have hS : ∀ S, Finite {τ : G.Derivation S // τ.height ≤ n} := ih
    let f : {τ : G.Derivation R // τ.height ≤ n + 1} →
        Σ p : G.Production R, ∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
          {τ : G.Derivation x.1.1 // τ.height ≤ n} :=
      fun τ => ⟨(G.derivationEquiv R τ.1).1, fun x =>
        ⟨G.childrenEquiv _ (G.derivationEquiv R τ.1).2 x, by
          obtain ⟨⟨p, ch⟩, h⟩ := τ
          exact (height_node_le_succ_iff p ch n).mp h x⟩⟩
    refine Finite.of_injective f fun τ₁ τ₂ hf => ?_
    obtain ⟨⟨p₁, ch₁⟩, h₁⟩ := τ₁
    obtain ⟨⟨p₂, ch₂⟩, h₂⟩ := τ₂
    simp only [f, Sigma.mk.inj_iff] at hf
    obtain ⟨hp, hc⟩ := hf
    change p₁ = p₂ at hp
    subst hp
    refine Subtype.ext ?_
    change Derivation.node p₁ ch₁ = Derivation.node p₁ ch₂
    congr 1
    refine (G.childrenEquiv p₁).injective (funext fun x => ?_)
    exact congrArg Subtype.val (congrFun (eq_of_heq hc) x)

/-- **A derivation is no higher than it is large**: its height is at most its node count. -/
theorem Derivation.height_le_nodeCount {R : V} (τ : G.Derivation R) : τ.height ≤ τ.nodeCount := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.nodeCount_node_eq_sum_ref, add_comm]
    exact (height_node_le_succ_iff p ch _).mpr fun x => (ih x.1.1 x.2).trans
      (Finset.single_le_sum (f := fun x => (G.childrenEquiv p ch x).nodeCount)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))

/-- **The charge mass of a set of bounded height is finite where every rule has finitely many
productions**: for a proper law, any charge and a property `P` of derivations of height at most `n`,
`Σ_{P τ} Q(τ)·Γ(τ) < ∞`. -/
theorem tsum_ite_mul_accumulatedCharge_ne_top_of_height_le (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (s : V) {P : G.Derivation s → Prop}
    [DecidablePred P] {n : ℕ} (hP : ∀ τ, P τ → τ.height ≤ n) :
    ∑' τ : G.Derivation s,
      (if P τ then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤ := by
  have hfin : {τ : G.Derivation s | τ.height ≤ n}.Finite :=
    Set.finite_coe_iff.mp (finite_height_le hrow n s)
  rw [tsum_eq_sum (s := hfin.toFinset) fun τ hτ => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hτ
    exact if_neg fun h => hτ (hP τ h)]
  refine ENNReal.sum_ne_top.mpr fun τ _ => ?_
  split_ifs
  · exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (extinctionVector_ne_top Q s)
      ((ENNReal.le_tsum τ).trans (tsum_derivMass Q.rows s).le)) (τ.accumulatedCharge_ne_top γ)
  · exact ENNReal.zero_ne_top

open Classical in
/-- **The charge mass of a height is finite where every rule has finitely many productions**: for a
proper law and any charge, `C_h = Σ_{height τ = h} Q(τ)·Γ(τ) < ∞` at every height `h`. -/
theorem tsum_ite_height_eq_mul_accumulatedCharge_ne_top (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (s : V) (h : ℕ) :
    ∑' τ : G.Derivation s,
      (if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤ :=
  tsum_ite_mul_accumulatedCharge_ne_top_of_height_le hrow γ Q s
    (P := fun τ => τ.height = h) fun _ h => h.le

open Classical in
/-- **The charge mass of a size is finite where every rule has finitely many productions**: for a
proper law and any charge, `Σ_{|τ| = n} Q(τ)·Γ(τ) < ∞` at every size `n`. -/
theorem tsum_ite_nodeCount_eq_mul_accumulatedCharge_ne_top (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (s : V) (n : ℕ) :
    ∑' τ : G.Derivation s,
      (if τ.nodeCount = n then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤ :=
  tsum_ite_mul_accumulatedCharge_ne_top_of_height_le hrow γ Q s
    (P := fun τ => τ.nodeCount = n) fun τ h => h ▸ τ.height_le_nodeCount

open Classical in
/-- **The expected charge given the height** `E(R, h)`: the charge mass of the derivations from
`R` of height `h` over their mass, `Σ_{height τ = h} P(τ)·Γ(τ) / P_R(height = h)`. JUNK VALUE: `0`
at a height whose derivations have mass `0`. -/
def heightExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (P : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) (h : ℕ) : ℝ≥0∞ :=
  (∑' τ : G.Derivation R, if τ.height = h then G.derivMass P τ * τ.accumulatedCharge γ else 0) /
    ∑' τ : G.Derivation R, if τ.height = h then G.derivMass P τ else 0

end FiniteRows

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

open Classical in
/-- **With finitely many productions at every rule every start share tends to `0` where the
conditioned law has infinite expected charge**: for a proper law with `Σ_τ Q(τ)·Γ(τ) = ∞`, the start
share of every height of the exact depth limit tends to `0` as the cap grows. -/
theorem tendsto_heightStartShare_of_eq_top_of_hasFiniteProductions (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0) (Q : G.ProperLaw) (s : V)
    (hC : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ = ⊤) (h : ℕ) :
    Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 0) :=
  tendsto_heightStartShare_of_eq_top γ γ₀ Q s hC h
    (tsum_ite_height_eq_mul_accumulatedCharge_ne_top hrow γ Q s h)

open Classical in
/-- **The start rule's shares where every rule has finitely many productions**: for a proper law
with `q(s) > 0` and a positive fresh-start charge, the start shares of the exact depth limit
converge, height by height, to a vector of total one iff `Σ_τ Q(τ)·Γ(τ) < ∞` (and every share tends
to `0` otherwise, `tendsto_heightStartShare_of_eq_top_of_hasFiniteProductions`). -/
theorem exists_tendsto_heightStartShare_iff_of_hasFiniteProductions (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) {γ₀ : ℝ≥0} (Q : G.ProperLaw) (s : V) (hγ₀ : γ₀ ≠ 0)
    (hs : G.extinctionVector Q.rows s ≠ 0) :
    (∃ v : ℕ → ℝ≥0∞, ∑' h, v h = 1 ∧
        ∀ h, Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 (v h))) ↔
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ :=
  exists_tendsto_heightStartShare_iff γ Q s hγ₀ hs
    (tsum_ite_height_eq_mul_accumulatedCharge_ne_top hrow γ Q s)

/-- **A sum over the reference multiset of a replicated production** is a sum over the references of
its base production: `Σ_x c(x)·g(x)` over the multiset is the sum of `g` at their copies. -/
theorem copyMult_sum {Φ : V → Type*} {R : V} (e : ReplicatedProduction G Φ R)
    (g : Option (Σ R : V, Φ R) → ℝ≥0∞) :
    ∑ x ∈ (copyMult G Φ e).support, (copyMult G Φ e x : ℝ≥0∞) * g x =
      ∑ z, g (refTarget G Φ e z) := by
  have h : ∑ x ∈ (copyMult G Φ e).support, (copyMult G Φ e x : ℝ≥0∞) * g x =
      (copyMult G Φ e).sum (fun x k => (k : ℝ≥0∞) * g x) := rfl
  rw [h, copyMult, ← Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by push_cast; ring)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]

variable {Q : G.ProperLaw} {s : V} {K : ℕ}

/-- **The expected charge of a copy of the exact depth limit is the expected charge given the
height** `E(R, h)`; it does not read the cap. -/
theorem expectedCharge_exactDepthLimit_some_eq (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hK : G.heightMass Q.rows K s ≠ 0) (R : V) (h : ℕ)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none (some ⟨R, h⟩)) :
    (exactDepthLimit Q s K hK).expectedCharge (exactDepthLimitCharge Q s K γ γ₀ hK)
        (exactDepthLimitLaw hK).rows ⟨some ⟨R, h⟩, hx⟩ = heightExpectedCharge γ Q.rows R h := by
  rw [expectedCharge_exactDepthLimit_some, evalProb_heightStep]
  rfl

open Classical in
/-- **The copies' share vectors do not depend on the cap**: the share vector the chart reads off
the law on the exact depth limit gives a kept replicated production `e = ⟨p, c⟩` of the copy
`⟨R, h⟩` the share `Q(e)·(γ(p) + Σ_z E(S_z, c_z))/E(R, h)`, with
`Q(e) = Q(p|R)·Π_z Q_{S_z}(height = c_z)/Q_R(height = h)` and `E` the expected charge given the
height; no quantity on the right reads the cap. -/
theorem chartInv_exactDepthLimit_some (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hK : G.heightMass Q.rows K s ≠ 0) (R : V) (h : ℕ)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none (some ⟨R, h⟩))
    (e : (exactDepthLimit Q s K hK).Production ⟨some ⟨R, h⟩, hx⟩) :
    (exactDepthLimit Q s K hK).chartInv (exactDepthLimitCharge Q s K γ γ₀ hK)
        (exactDepthLimitLaw hK) ⟨some ⟨R, h⟩, hx⟩ e =
      Q.rows R e.1.1 * (∏ z, evalProb Q.rows (heightStep G) z.1.1 (e.1.2 z)) /
          evalProb Q.rows (heightStep G) R h *
        ((γ R e.1.1 : ℝ≥0∞) + ∑ z, heightExpectedCharge γ Q.rows z.1.1 (e.1.2 z)) /
          heightExpectedCharge γ Q.rows R h := by
  rw [chartInv_apply, ← ProperLaw.rows_apply, exactDepthLimit_rows_some,
    expectedCharge_exactDepthLimit_some_eq, prodChargeAtExpected, prodCharge,
    sum_livePart_support]
  congr 3
  have hsum : ∀ S ∈ ((rootedCopy G (fun _ => ℕ) s).mult (some ⟨R, h⟩) e.1).support,
      (if hS : (rootedCopy G (fun _ => ℕ) s).IsLive
          ((rootedCopy G (fun _ => ℕ) s).productiveTable
            (maskedTable G (fun _ => ℕ) Q.rows (heightStep G)
              s (heightCapStartWeight K))) none S then
        (((exactDepthLimit Q s K hK).mult ⟨some ⟨R, h⟩, hx⟩ e) ⟨S, hS⟩ : ℝ≥0∞) *
          (exactDepthLimit Q s K hK).expectedCharge (exactDepthLimitCharge Q s K γ γ₀ hK)
            (exactDepthLimitLaw hK).rows ⟨S, hS⟩
        else 0) =
      (copyMult G (fun _ => ℕ) e.1 S : ℝ≥0∞) *
        S.elim 0 fun y => heightExpectedCharge γ Q.rows y.1 y.2 := by
    intro S hS
    have hl := hx.of_mult e.2 (Finsupp.mem_support_iff.mp hS)
    rw [dif_pos hl]
    rw [rootedCopy_mult_some] at hS
    obtain ⟨z, hz⟩ := exists_refTarget_of_copyMult_ne_zero _ (Finsupp.mem_support_iff.mp hS)
    subst hz
    rw [expectedCharge_exactDepthLimit_some_eq]
    rfl
  rw [Finset.sum_congr rfl hsum]
  exact copyMult_sum e.1 _

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
