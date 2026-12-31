/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ExactDepthLimitShares
public import PricedGrammars.Countable.UntruncatedCounter
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.NamedLawDoors

/-!
# The annotations without a cap: the statements whole

The exact depth limit, the uncapped height automaton, the uncapped node counter, the untruncated
ramp and the doors of a weight table are built on the rooted labelled copy of a countable skeleton
`G` with start `s` (`CountableSkeleton.LabeledCopy.constrainedGrammar`, the named law of a weight
table). This module states each of their readings whole, one theorem per statement, from the parts
proved beside the objects: the exact depth limit is a finite admissible grammar whose copies' rows,
share vectors and expected charges do not read the cap; the start row's shares converge to a
probability vector iff the conditioned law has finite expected charge, and tend to `0` otherwise;
the conditioned rows are the law's rows iff the law finishes, the zero row at a rule that cannot
finish; conditioning on finishing is the constraint by an automaton accepting every state, with the
finishing mass at the root and cost `−ln q(s)`; the node counter has the height automaton's
readings; at a positive charge and a positive fresh-start charge, the untruncated ramp of a finite
skeleton, for a base law finishing from `s` with finite expected size, is priced by exactly one
exact profile, and so is that of a countable skeleton with finitely many productions at every rule,
for a base law finishing from `s` with finite expected charge; under a charge floor and ceiling, a
named law of a weight table positive on every production, with finite nonzero tree totals and finite
size-weighted totals, is priced by exactly one exact profile.

## Main results

* `CountableSkeleton.LabeledCopy.exactDepthLimit_admissible` — where every rule has finitely many
  productions and `Q_s(height ≤ K) > 0`: finitely many rules, finitely many productions at every
  rule, productive, every rule reached.
* `CountableSkeleton.LabeledCopy.exactDepthLimit_copies_capFree` — the copies' rows, share vectors
  and expected charges, by formulas that do not read the cap.
* `CountableSkeleton.LabeledCopy.heightStartShare_limits`,
  `CountableSkeleton.LabeledCopy.heightStartShare_limits_of_hasFiniteProductions` — the start shares
  converge to a probability vector iff `Σ_τ Q(τ)·Γ(τ) < ∞`, and every share tends to `0`
  otherwise; `γ₀ > 0`, `q(s) > 0`, and every `C_h` finite (automatic where every rule has finitely
  many productions).
* `CountableSkeleton.extinctionDualRows_eq_rows_iff_isFinishing_and_eq_zero` — at every proper
  law, `Q_fin = Q` iff `Q` finishes, and the conditioned row is the zero row where `q = 0`.
* `CountableSkeleton.LabeledCopy.conditioning_eq_constrain` — for any transition, at a strictly
  positive proper law with `q(s) > 0` and countably many rules: forgetting is a bijection, the
  root's tree total is `Σ_a P_δ(s, a) = q(s)`, the forgotten law is `τ ↦ Q(τ)/q(s)`, and the
  conditioning costs `−ln q(s)`.
* `CountableSkeleton.LabeledCopy.isClassWF_and_exact_constrainedGrammar_sizeStep`,
  `CountableSkeleton.LabeledCopy.nodeCounter_conditioning` — the node counter: class WF, finitely
  many productions at every rule below the root, every profile with the positive rule floor (RF) at
  the fresh start exact with a unique solved charge and a finishing output (finitely many
  productions at every rule, positive charge), and the conditioning readings.
* `CountableSkeleton.LabeledCopy.untruncatedRamp_existsUnique_exact_of_finite` — on finitely many
  rules with finitely many productions at every rule, a positive charge, a law finishing from `s` of
  finite expected size and `γ₀ > 0`: the untruncated ramp's expected values are within `e^{λΛ}` of
  the base's, its law is in `Lfc` and exactly one exact profile prices it.
* `CountableSkeleton.LabeledCopy.untruncatedRamp_existsUnique_exact_of_isPositiveCharge` — finitely
  many productions at every rule, a charge positive on every production and `γ₀ > 0`, with no charge
  floor: the untruncated ramp of a law that finishes from `s` with finite expected charge is priced
  by exactly one exact profile;
  `CountableSkeleton.LabeledCopy.existsUnique_chart_eq_constrainedLaw_sizeStep_of_isPositiveCharge`
  — so is the law of the node counter at any start weight on the sizes at which the root's tree
  total is nonzero and finite and the expected charge is finite.
* `CountableSkeleton.existsUnique_chart_eq_namedLaw_of_le` — under a floor and a ceiling, a weight
  table positive on every production with finite nonzero tree totals and finite size-weighted
  totals: the named law is strictly positive, finishes, has finite expected size, lies in `Lfc`
  and is the pricing output of exactly one exact profile.

## Modeling decisions

* **Packaging.** Each theorem states one reading whole as a conjunction of statements proved
  beside the objects (`CountableSkeleton.LabeledCopy.exactDepthLimit`,
  `CountableSkeleton.LabeledCopy.constrainedLaw`, `CountableSkeleton.namedLaw`); the size
  automaton's exactness mirrors the height automaton's.
* **Finite expected size** of a law is its finite expected charge at the unit charge.
* **The finite skeleton** of the ramp is a countable skeleton with finitely many rules and finitely
  many productions at every rule; its positive charge then has a floor and a ceiling. Every stage
  law of the ramp's draw history is a probability law.

## Scope

* The start-share limits at rules with countably many productions need every `C_h = Σ_{height τ = h}
  Q(τ)·Γ(τ)` finite; where every rule has finitely many productions this is automatic, at rules with
  countably many productions it is a hypothesis.
* The forgetting bijection is onto all derivations at a strictly positive law; at a law with zeros
  it is onto the derivations of nonzero mass (`bijective_forget_liveEmbed_oneStartWeight`).
* The ramp corollary assumes the base's finite expected size; the forms on a countable skeleton are
  `untruncatedRamp_existsUnique_exact`, under a charge floor, and
  `untruncatedRamp_existsUnique_exact_of_isPositiveCharge`, at every positive charge.

## Tags

exact depth limit, height automaton, node counter, constraint, ramp, named law, door, exact profile
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory MarkedGaltonWatson ProbabilityTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v w

/-! ### The conditioned rows -/

/-- **The conditioned rows are the law's rows exactly when the law finishes, and the zero row at a
rule that cannot finish**: at every proper law, `Q_fin = Q` iff `q ≡ 1`, and at a rule with
`q(R) = 0` every conditioned row entry is `0`. -/
theorem extinctionDualRows_eq_rows_iff_isFinishing_and_eq_zero {V : Type*}
    {G : CountableSkeleton V} (Q : G.ProperLaw) :
    (G.extinctionDualRows Q.rows = Q.rows ↔ G.IsFinishing Q.rows) ∧
      ∀ R, G.extinctionVector Q.rows R = 0 → ∀ p, G.extinctionDualRows Q.rows R p = 0 :=
  ⟨extinctionDualRows_eq_rows_iff_isFinishing Q,
    fun _ hR p => extinctionDualRows_eq_zero_of_extinctionVector_eq_zero Q.rows hR p⟩

/-! ### Doors under a ceiling -/

/-- **A named law of finite size-weighted total is priced by exactly one exact profile**: on a
countable skeleton with a charge floor and a charge ceiling `γ ≤ C`, a weight table positive on
every production, with finite nonzero tree totals and `Σ_τ ω(τ)·|τ| < ∞` from every rule, has a
named law that is strictly positive, finishes, has finite expected size (finite expected charge at
the unit charge), lies in `Lfc_γ`, and is the pricing output of exactly one exact share profile. -/
theorem existsUnique_chart_eq_namedLaw_of_le {V : Type*} {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) {C : ℝ≥0}
    (hγC : ∀ R p, γ R p ≤ C) (ω : ∀ R, G.Production R → ℝ≥0∞)
    (h0 : ∀ R, G.extinctionVector ω R ≠ 0) (htop : ∀ R, G.extinctionVector ω R ≠ ⊤)
    (hω : ∀ R p, ω R p ≠ 0)
    (hsize : ∀ R, ∑' τ : G.Derivation R, G.derivMass ω τ * τ.nodeCount ≠ ⊤) :
    IsPositiveLaw (G.namedLaw ω h0 htop) ∧ G.IsFinishing (G.namedLaw ω h0 htop).rows ∧
      G.namedLaw ω h0 htop ∈ G.lawsOfFiniteExpectedCharge G.unitCharge ∧
      G.namedLaw ω h0 htop ∈ G.lawsOfFiniteExpectedCharge γ ∧
      ∃! m, (G.IsShareProfile m ∧ G.IsExactProfile γ m) ∧
        G.chart γ m = (G.namedLaw ω h0 htop).rows := by
  have hC : ∀ R, ∑' τ : G.Derivation R, G.derivMass ω τ * τ.accumulatedCharge γ ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) (hsize R)) (by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_right (τ.accumulatedCharge_le_mul_nodeCount hγC) _)
  refine ⟨isPositiveLaw_namedLaw ω h0 htop hω, ?_,
    namedLaw_mem_lawsOfFiniteExpectedCharge_of_le (C := 1) (fun _ _ => le_rfl) ω h0 htop hω hsize,
    namedLaw_mem_lawsOfFiniteExpectedCharge γ ω h0 htop hω hC,
    existsUnique_chart_eq_namedLaw hfl ω h0 htop hω hC⟩
  rw [namedLaw_rows]
  exact isFinishing_extinctionDualRows ω h0 htop

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-! ### The exact depth limit -/

/-- **The exact depth limit is a finite admissible grammar**: where every rule of `G` has finitely
many productions and `Q_s(height ≤ K) > 0`, the exact depth limit has finitely many rules, finitely
many productions at every rule, is productive, and every rule is reached from its root. -/
theorem exactDepthLimit_admissible {Q : G.ProperLaw} {s : V} {K : ℕ} (hrow : G.HasFiniteProductions)
    (hK : G.heightMass Q.rows K s ≠ 0) :
    Finite {x // (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none x} ∧
      (exactDepthLimit Q s K hK).HasFiniteProductions ∧ (exactDepthLimit Q s K hK).Productive ∧
      (exactDepthLimit Q s K hK).IsPreconditioned
        ((rootedCopy G (fun _ => ℕ) s).liveStart _ none) := by
  refine ⟨finite_exactDepthLimit hrow hK, fun x => ?_, productive_exactDepthLimit hK,
    isPreconditioned_exactDepthLimit hK⟩
  obtain ⟨x, hx⟩ := x
  cases x with
  | none => exact finite_production_exactDepthLimit_root hK
  | some x =>
    exact finite_production_constrainedGrammar_of_lt hrow
      (fun _ _ c z => Nat.lt_succ_of_le (Finset.le_sup (f := c) (Finset.mem_univ z))) _ x.1 x.2 hx

open Classical in
/-- **The copies of the exact depth limit do not move with the cap**: at every copy `⟨R, h⟩` the row
of a kept replicated production `e = ⟨p, c⟩` is `Q(p|R)·Π_z Q_{S_z}(height = c_z)/ Q_R(height = h)`,
its share is that row times `(γ(p) + Σ_z E(S_z, c_z))/E(R, h)`, and the expected charge of the copy
is `E(R, h)`, the expected charge given the height; no right-hand side reads the cap `K`. Here
`Q_s(height ≤ K) > 0`. -/
theorem exactDepthLimit_copies_capFree {Q : G.ProperLaw} {s : V} {K : ℕ}
    (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0) (hK : G.heightMass Q.rows K s ≠ 0) :
    (∀ (R : V) (h : ℕ) (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
        ((rootedCopy G (fun _ => ℕ) s).productiveTable
          (heightTable G Q.rows s (heightCapStartWeight K)))
          none (some ⟨R, h⟩))
        (e : (exactDepthLimit Q s K hK).Production ⟨some ⟨R, h⟩, hx⟩),
      (exactDepthLimitLaw hK).rows ⟨some ⟨R, h⟩, hx⟩ e =
        Q.rows R e.1.1 * (∏ z, evalProb Q.rows (heightStep G) z.1.1 (e.1.2 z)) /
          evalProb Q.rows (heightStep G) R h) ∧
    (∀ (R : V) (h : ℕ) (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
        ((rootedCopy G (fun _ => ℕ) s).productiveTable
          (heightTable G Q.rows s (heightCapStartWeight K)))
          none (some ⟨R, h⟩))
        (e : (exactDepthLimit Q s K hK).Production ⟨some ⟨R, h⟩, hx⟩),
      (exactDepthLimit Q s K hK).chartInv (exactDepthLimitCharge Q s K γ γ₀ hK)
          (exactDepthLimitLaw hK) ⟨some ⟨R, h⟩, hx⟩ e =
        Q.rows R e.1.1 * (∏ z, evalProb Q.rows (heightStep G) z.1.1 (e.1.2 z)) /
            evalProb Q.rows (heightStep G) R h *
          ((γ R e.1.1 : ℝ≥0∞) + ∑ z, heightExpectedCharge γ Q.rows z.1.1 (e.1.2 z)) /
            heightExpectedCharge γ Q.rows R h) ∧
    ∀ (R : V) (h : ℕ) (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
        ((rootedCopy G (fun _ => ℕ) s).productiveTable
          (heightTable G Q.rows s (heightCapStartWeight K)))
          none (some ⟨R, h⟩)),
      (exactDepthLimit Q s K hK).expectedCharge (exactDepthLimitCharge Q s K γ γ₀ hK)
          (exactDepthLimitLaw hK).rows ⟨some ⟨R, h⟩, hx⟩ = heightExpectedCharge γ Q.rows R h :=
  ⟨fun R h hx e => exactDepthLimit_rows_some hK R h hx e,
    fun R h hx e => chartInv_exactDepthLimit_some γ γ₀ hK R h hx e,
    fun R h hx => expectedCharge_exactDepthLimit_some_eq γ γ₀ hK R h hx⟩

open Classical in
/-- **The start rule's shares converge to a probability vector iff the conditioned law has finite
expected charge, and tend to `0` otherwise**: for a proper law with `q(s) > 0`, a positive
fresh-start charge and every `C_h = Σ_{height τ = h} Q(τ)·Γ(τ)` finite, the start shares of the
exact depth limit converge, height by height, to a vector of total one iff `Σ_τ Q(τ)·Γ(τ) < ∞`;
where that sum is infinite every start share tends to `0`. -/
theorem heightStartShare_limits (γ : ∀ R, G.Production R → ℝ≥0) {γ₀ : ℝ≥0}
    (Q : G.ProperLaw) (s : V) (hγ₀ : γ₀ ≠ 0) (hs : G.extinctionVector Q.rows s ≠ 0)
    (hCh : ∀ h : ℕ, ∑' τ : G.Derivation s,
      (if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤) :
    ((∃ v : ℕ → ℝ≥0∞, ∑' h, v h = 1 ∧
        ∀ h, Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 (v h))) ↔
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) ∧
    (∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ = ⊤ →
      ∀ h, Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 0)) :=
  ⟨exists_tendsto_heightStartShare_iff γ Q s hγ₀ hs hCh,
    fun hC h => tendsto_heightStartShare_of_eq_top γ γ₀ Q s hC h (hCh h)⟩

open Classical in
/-- **The start rule's shares where every rule has finitely many productions**: for a proper law
with `q(s) > 0` and a positive fresh-start charge, the start shares of the exact depth limit
converge to a probability vector iff `Σ_τ Q(τ)·Γ(τ) < ∞`, and every start share tends to `0`
otherwise. -/
theorem heightStartShare_limits_of_hasFiniteProductions (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) {γ₀ : ℝ≥0} (Q : G.ProperLaw) (s : V) (hγ₀ : γ₀ ≠ 0)
    (hs : G.extinctionVector Q.rows s ≠ 0) :
    ((∃ v : ℕ → ℝ≥0∞, ∑' h, v h = 1 ∧
        ∀ h, Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 (v h))) ↔
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) ∧
    (∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ = ⊤ →
      ∀ h, Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 0)) :=
  heightStartShare_limits γ Q s hγ₀ hs (tsum_ite_height_eq_mul_accumulatedCharge_ne_top hrow γ Q s)

/-! ### Conditioning on finishing as a constraint -/

section Conditioning

variable {Φ : V → Type w} [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

open Classical ProductionSpace in
/-- **Conditioning on finishing is the constraint by an automaton accepting every state**: for
any transition `δ` (the height, the node count), a strictly positive proper law on a skeleton with
countably many rules and `q(s) > 0`, the constrained grammar at the start weight `1` has these
readings: forgetting the states is a bijection from its derivations from the root onto the
derivations of `G` from `s`; the root's tree total is `Σ_a P_δ(s, a)`, which is `q(s)`; its law,
forgotten to `G`, is the conditioned law `τ ↦ Q(τ)/q(s)`; and the conditioning costs `−ln q(s)`
(the divergence of the tree law conditioned on finishing from the tree law). -/
theorem conditioning_eq_constrain [Countable V]
    (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) (Q : G.ProperLaw)
    (hQ : IsPositiveLaw Q) (s : V) (hs : G.extinctionVector Q.rows s ≠ 0) :
    Function.Bijective (fun τ' : (constrainedGrammar Q.rows δ s (oneStartWeight s)
          ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)).Derivation
        ((rootedCopy G Φ s).liveStart _ none) =>
      (forget s (liveEmbed _ none (constrainedGrammar_h0
        ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)) τ') :
          G.Derivation s)) ∧
    (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s (oneStartWeight s)) none =
      ∑' a, evalProb Q.rows δ s a ∧
    ∑' a, evalProb Q.rows δ s a = G.extinctionVector Q.rows s ∧
    (∀ τ : G.Derivation s,
      ∑' τ' : (constrainedGrammar Q.rows δ s (oneStartWeight s)
            ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)).Derivation
          ((rootedCopy G Φ s).liveStart _ none),
        (if forget s (liveEmbed _ none (constrainedGrammar_h0
            ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)) τ') = τ then
          (constrainedGrammar Q.rows δ s (oneStartWeight s)
            ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)).derivMass
            ((rootedCopy G Φ s).liveLaw _ none (constrainedGrammar_h0
              ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs))
              fun x _ => extinctionVector_productiveTable_maskedTable_ne_top δ s Q
                ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne
                  (extinctionVector_ne_top Q s)) x).rows τ'
          else 0) =
        G.derivMass Q.rows τ / G.extinctionVector Q.rows s) ∧
    InformationTheory.klDiv (Q.productionArrayLaw[|Extinct G.mult s]) Q.productionArrayLaw =
      ENNReal.ofReal (-Real.log (G.extinctionVector Q.rows s).toReal) := by
  refine ⟨bijective_forget_liveEmbed_oneStartWeight_of_isPositiveLaw δ s Q hQ _, ?_,
    tsum_evalProb Q.rows δ s, tsum_liveLaw_forget_oneStartWeight δ s Q hs,
    klDiv_cond_extinct Q s hs⟩
  rw [extinctionVector_maskedTable_none]
  exact tsum_congr fun a => one_mul _

end Conditioning

/-! ### The uncapped node counter -/

/-- **The uncapped node counter gives a well-founded grammar on which every profile is exact**:
where every rule has finitely many productions, for a proper law, a start weight on the sizes at
which the counter is not refused, a charge positive on every production and a share profile with the
positive rule floor (RF) at the fresh start, the constrained grammar of the node counter is in class
WF, every copy has finitely many productions, the profile is exact, its solved charge is the only
one, and its pricing output finishes. No charge floor. -/
theorem isClassWF_and_exact_constrainedGrammar_sizeStep (hrow : G.HasFiniteProductions)
    (Q : G.ProperLaw) {s : V} {π₁ : ℕ → ℝ≥0∞}
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π₁) none ≠ 0)
    {γL : ∀ x, (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).Production x → ℝ≥0}
    (hγ : (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).IsPositiveCharge γL)
    {m : ∀ x, (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).Production x → ℝ≥0∞}
    (hm : (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).IsShareProfile m)
    (hrf : ∀ hx, ∑' p, m ⟨none, hx⟩ p / (γL ⟨none, hx⟩ p : ℝ≥0∞) ≠ ⊤) :
    (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).IsClassWF ∧
      (∀ (R : V) (n : ℕ) (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
          ((rootedCopy G (fun _ => ℕ) s).productiveTable (sizeTable G Q.rows s π₁)) none
            (some ⟨R, n⟩)),
        Finite ((constrainedGrammar Q.rows (sizeStep G) s π₁ hs).Production ⟨_, hx⟩)) ∧
      (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).IsExactProfile γL m ∧
      (∀ y, (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).IsSolvedCharge γL m y ↔
        y = (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).chargedLfp γL m) ∧
      (constrainedGrammar Q.rows (sizeStep G) s π₁ hs).IsFinishing
        ((constrainedGrammar Q.rows (sizeStep G) s π₁ hs).pricingOutput γL m
          ((constrainedGrammar Q.rows (sizeStep G) s π₁ hs).chargedLfp γL m)) := by
  have hδ : ∀ R (p : G.Production R) (c : ValueTuple G (fun _ => ℕ) p) z,
      c z < sizeStep G R p c :=
    fun _ _ c z => Nat.lt_one_add_iff.mpr
      (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))
  exact ⟨isClassWF_constrainedGrammar_sizeStep Q.rows s π₁ hs,
    fun R n hx => finite_production_constrainedGrammar_of_lt hrow hδ hs R n hx,
    constrainedGrammar_exact_of_lt s hrow Q hδ hs hγ hm hrf⟩

open Classical ProductionSpace in
/-- **The same holds for the uncapped node counter**: where every rule has finitely many
productions, at a strictly positive proper law on countably many rules with `q(s) > 0` (so the node
counter's root at the start weight `1` has nonzero tree total), the node counter at the start weight
`1` is in class WF with finitely many productions at every rule below the root, and at a charge
positive on every production every share profile with the positive rule floor (RF) at the fresh
start is exact, with a unique solved charge and a finishing output; forgetting the sizes is a
bijection onto the derivations from `s`, the root's tree total is the size law's total `q(s)`, the
forgotten law is `Q_fin`, and the conditioning costs `−ln q(s)`. -/
theorem nodeCounter_conditioning [Countable V] (hrow : G.HasFiniteProductions) (Q : G.ProperLaw)
    (hQ : IsPositiveLaw Q) (s : V)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (sizeTable G Q.rows s (oneStartWeight (Φ := fun _ => ℕ) s)) none ≠ 0)
    {γL : ∀ x, (constrainedGrammar Q.rows (sizeStep G) s _ hs).Production x → ℝ≥0}
    (hγ : (constrainedGrammar Q.rows (sizeStep G) s _ hs).IsPositiveCharge γL)
    {m : ∀ x, (constrainedGrammar Q.rows (sizeStep G) s _ hs).Production x → ℝ≥0∞}
    (hm : (constrainedGrammar Q.rows (sizeStep G) s _ hs).IsShareProfile m)
    (hrf : ∀ hx, ∑' p, m ⟨none, hx⟩ p / (γL ⟨none, hx⟩ p : ℝ≥0∞) ≠ ⊤) :
    ((constrainedGrammar Q.rows (sizeStep G) s _ hs).IsClassWF ∧
      (∀ (R : V) (n : ℕ) (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
          ((rootedCopy G (fun _ => ℕ) s).productiveTable
            (sizeTable G Q.rows s (oneStartWeight (Φ := fun _ => ℕ) s))) none (some ⟨R, n⟩)),
        Finite ((constrainedGrammar Q.rows (sizeStep G) s _ hs).Production ⟨_, hx⟩)) ∧
      (constrainedGrammar Q.rows (sizeStep G) s _ hs).IsExactProfile γL m ∧
      (∀ y, (constrainedGrammar Q.rows (sizeStep G) s _ hs).IsSolvedCharge γL m y ↔
        y = (constrainedGrammar Q.rows (sizeStep G) s _ hs).chargedLfp γL m) ∧
      (constrainedGrammar Q.rows (sizeStep G) s _ hs).IsFinishing
        ((constrainedGrammar Q.rows (sizeStep G) s _ hs).pricingOutput γL m
          ((constrainedGrammar Q.rows (sizeStep G) s _ hs).chargedLfp γL m))) ∧
    Function.Bijective (fun τ' : (constrainedGrammar Q.rows (sizeStep G) s _ hs).Derivation
        ((rootedCopy G (fun _ => ℕ) s).liveStart _ none) =>
      (forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') : G.Derivation s)) ∧
    (rootedCopy G (fun _ => ℕ) s).extinctionVector
        (sizeTable G Q.rows s (oneStartWeight (Φ := fun _ => ℕ) s)) none =
      ∑' n, evalProb Q.rows (sizeStep G) s n ∧
    ∑' n, evalProb Q.rows (sizeStep G) s n = G.extinctionVector Q.rows s ∧
    (∀ τ : G.Derivation s,
      ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s _ hs).Derivation
          ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
        (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
          (constrainedGrammar Q.rows (sizeStep G) s _ hs).derivMass
            ((rootedCopy G (fun _ => ℕ) s).liveLaw _ none (constrainedGrammar_h0 hs)
              fun x _ => extinctionVector_productiveTable_maskedTable_ne_top (sizeStep G) s Q
                ((extinctionVector_maskedTable_oneStartWeight Q.rows (sizeStep G) s).trans_ne
                  (extinctionVector_ne_top Q s)) x).rows τ'
          else 0) =
        G.derivMass Q.rows τ / G.extinctionVector Q.rows s) ∧
    InformationTheory.klDiv (Q.productionArrayLaw[|Extinct G.mult s]) Q.productionArrayLaw =
      ENNReal.ofReal (-Real.log (G.extinctionVector Q.rows s).toReal) := by
  have hs' : G.extinctionVector Q.rows s ≠ 0 :=
    (extinctionVector_maskedTable_oneStartWeight Q.rows (sizeStep G) s).symm.trans_ne hs
  exact ⟨isClassWF_and_exact_constrainedGrammar_sizeStep hrow Q hs hγ hm hrf,
    conditioning_eq_constrain (sizeStep G) Q hQ s hs'⟩

/-! ### The untruncated ramp on a finite skeleton -/

section Ramp

variable {Q : G.ProperLaw} {s : V} {κ : Type*}
  (h1 : G.extinctionVector Q.rows s = 1) (R : RepeatMeasure (G.Derivation s))
  (F : Occupancy.DrawFamily (G.Derivation s) κ) (m : ℕ)
  (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)

include hF

/-- **On a finite skeleton the untruncated ramp is priced on the uncapped node counter by exactly
one exact profile**: with finitely many rules, finitely many productions at every rule, a charge
positive on every production, a law `Q` finishing from `s` of finite expected size
`Σ_τ Q(τ)·|τ| < ∞` and a positive fresh-start charge, the ramp's expected values are within `e^{λΛ}`
of the base's (its expected size at most `e^{λΛ}·Σ_τ Q(τ)·|τ|`), its law on the counter skeleton is
strictly positive of finite expected charge, and exactly one exact share profile has it as its
pricing output. The charge floor and the bound `Γ ≤ γ_max·|τ|` come from the finiteness. Here `λ` is
the ramp's strength, `Λ` the repeat measure's gradient bound for the stage, and every stage law of
the draw history `F` is a probability law. -/
theorem untruncatedRamp_existsUnique_exact_of_finite [Finite V] (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀)
    (hsize : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.nodeCount ≠ ⊤) :
    (∀ g : G.Derivation s → ℝ≥0∞,
      ∑' τ : G.Derivation s, rampStartWeight h1 R F m lam τ.nodeCount * G.derivMass Q.rows τ * g τ ≤
        ENNReal.ofReal (Real.exp (lam * R.bound F m)) *
          ∑' τ : G.Derivation s, G.derivMass Q.rows τ * g τ) ∧
    constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne ENNReal.one_ne_top) ∈
      (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
          one_ne_zero)).lawsOfFiniteExpectedCharge
        (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)) ∧
    ∃! sp, ((constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).IsShareProfile sp ∧
        (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).IsExactProfile
          (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              one_ne_zero)) sp) ∧
      (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).chart
          (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              one_ne_zero)) sp =
        (constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            ENNReal.one_ne_top)).rows := by
  have : ∀ R, Finite (G.Production R) := hrow
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ R p, γ R p ≤ C := by
    rcases isEmpty_or_nonempty (Σ R, G.Production R) with he | hne
    · exact ⟨0, fun R p => (he.false ⟨R, p⟩).elim⟩
    · obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x : Σ R, G.Production R => γ x.1 x.2
      exact ⟨γ x₀.1 x₀.2, fun R p => hx₀ ⟨R, p⟩⟩
  have hΓ : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) hsize) (by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_right (τ.accumulatedCharge_le_mul_nodeCount hC) _)
  exact untruncatedRamp_existsUnique_exact h1 R F m hF lam hrow
    (IsPositiveCharge.hasChargeFloor_of_finite hrow hγ) hγ₀ hΓ

end Ramp

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LabeledCopy

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-- **The copy charge is positive on every production** at a charge positive on every production
and a positive fresh-start charge, for the constrained grammar of any transition and start
weight. -/
theorem isPositiveCharge_constrainedCharge {Q : G.ProperLaw} {s : V} {Φ : V → Type*}
    [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]
    {δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R} {π : Φ s → ℝ≥0∞}
    {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0} (hγ : G.IsPositiveCharge γ) (hγ₀ : 0 < γ₀)
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ 0) :
    (constrainedGrammar Q.rows δ s π hs).IsPositiveCharge (constrainedCharge Q δ s π γ γ₀ hs) := by
  rintro ⟨x, hx⟩ e
  cases x with
  | none => exact hγ₀
  | some x => exact hγ _ _

/-- **Exactly one exact profile prices the law on the uncapped node counter, without a charge
floor**: where every rule has finitely many productions, at a charge positive on every production, a
positive fresh-start charge and a start weight on the sizes whose member has finite expected charge,
exactly one exact share profile of the counter skeleton has the law on it as its pricing output.
Here the root's tree total at the start weight is nonzero and finite. -/
theorem existsUnique_chart_eq_constrainedLaw_sizeStep_of_isPositiveCharge
    {Q : G.ProperLaw} {s : V} {π : ℕ → ℝ≥0∞} (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0} (hγ : G.IsPositiveCharge γ) (hγ₀ : 0 < γ₀)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (hC : ∑' τ : G.Derivation s,
      π τ.nodeCount * G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    ∃! m, ((constrainedGrammar Q.rows (sizeStep G) s π hs).IsShareProfile m ∧
        (constrainedGrammar Q.rows (sizeStep G) s π hs).IsExactProfile
          (constrainedCharge Q (sizeStep G) s π γ γ₀ hs) m) ∧
      (constrainedGrammar Q.rows (sizeStep G) s π hs).chart
          (constrainedCharge Q (sizeStep G) s π γ γ₀ hs) m =
        (constrainedLaw Q (sizeStep G) s π hs hroot).rows := by
  have hγL := isPositiveCharge_constrainedCharge (δ := sizeStep G) hγ hγ₀ hs
  have hmem := constrainedLaw_sizeStep_mem_lawsOfFiniteExpectedCharge hrow γ γ₀ hs hroot hC
  have hrf : ∀ m, (constrainedGrammar Q.rows (sizeStep G) s π hs).IsShareProfile m →
      ∀ hx, ∑' p, m ⟨none, hx⟩ p /
        (constrainedCharge Q (sizeStep G) s π γ γ₀ hs ⟨none, hx⟩ p : ℝ≥0∞) ≠ ⊤ := by
    intro m hm hx
    have h1 : ∑' p, m ⟨none, hx⟩ p = 1 := hm.2 ⟨none, hx⟩
    change ∑' p, m ⟨none, hx⟩ p / (γ₀ : ℝ≥0∞) ≠ ⊤
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, h1, one_mul]
    exact ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hγ₀.ne')
  have hall := fun m hm => isClassWF_and_exact_constrainedGrammar_sizeStep hrow Q hs hγL
    (m := m) hm (hrf m hm)
  have hsp := isShareProfile_chartInv hγL hmem.1 hmem.2
  have hsol := isSolvedCharge_chartInv hγL hmem.2
  have hlfp := ((hall _ hsp).2.2.2.1 _).mp hsol
  refine ⟨_, ⟨⟨hsp, (hall _ hsp).2.2.1⟩, ?_⟩, ?_⟩
  · unfold chart
    rw [← hlfp]
    exact pricingOutput_lawFamily hγL _ hsol.pos hsol.ne_top
  · rintro m ⟨⟨hm, hex⟩, hch⟩
    have hx := ((hall m hm).2.2.2.1 _).mpr rfl
    rw [← readOffPricedLaw_eq_self_of_isExactProfile hγL hx hm.isClosedShareProfile hex]
    exact readOffPricedLaw_eq_chartInv hch

section Ramp

variable {Q : G.ProperLaw} {s : V} {κ : Type*}
  (h1 : G.extinctionVector Q.rows s = 1) (R : RepeatMeasure (G.Derivation s))
  (F : Occupancy.DrawFamily (G.Derivation s) κ) (m : ℕ)
  (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)

include hF

/-- **The untruncated ramp is priced on the uncapped node counter by exactly one exact profile,
without a charge floor**: where every rule has finitely many productions, at a charge positive on
every production, a positive fresh-start charge and a law `Q` finishing from `s` with finite
expected charge `Σ_τ Q(τ)·Γ(τ) < ∞`, the law of the untruncated ramp on the counter skeleton is
strictly positive of finite expected charge, and exactly one exact share profile has it as its
pricing output. Here every stage law of the ramp's draw history `F` is a probability law. -/
theorem untruncatedRamp_existsUnique_exact_of_isPositiveCharge (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0} (hγ : G.IsPositiveCharge γ) (hγ₀ : 0 < γ₀)
    (hC : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne ENNReal.one_ne_top) ∈
      (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
          one_ne_zero)).lawsOfFiniteExpectedCharge
        (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)) ∧
    ∃! sp, ((constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).IsShareProfile sp ∧
        (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).IsExactProfile
          (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              one_ne_zero)) sp) ∧
      (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).chart
          (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              one_ne_zero)) sp =
        (constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            ENNReal.one_ne_top)).rows := by
  have hC' : ∑' τ : G.Derivation s, rampStartWeight h1 R F m lam τ.nodeCount *
      G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
      (tsum_rampStartWeight_mul_le h1 R F m hF lam _)
  exact ⟨constrainedLaw_sizeStep_mem_lawsOfFiniteExpectedCharge hrow γ γ₀ _ _ hC',
    existsUnique_chart_eq_constrainedLaw_sizeStep_of_isPositiveCharge hrow hγ hγ₀ _ _ hC'⟩

end Ramp

end LabeledCopy

end CountableSkeleton

end PricedGrammars
