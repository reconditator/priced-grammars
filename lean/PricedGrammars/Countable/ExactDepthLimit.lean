/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.AutomatonCopy
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LivePartDerivations
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.WellFoundedClass

/-!
# The exact depth limit on countable skeletons and the conditioned law

Let `Q` be a law on a countable skeleton `G` with start `s`. The *exact depth limit* at the cap
`K` is the constrained grammar of the height automaton whose accepted heights are `1, …, K`: the
live part, from a fresh root, of the productive height table of `Q` with the start weight
`h ↦ 𝟙_{h ≤ K}`. Its copies `⟨R, h⟩` carry the rows `Q(p|R)·Π_i Q_{S_i}(height = c_i) /
Q_R(height = h)` at the productions whose child heights `c_i` have largest value `h − 1`, the same
rows at every cap; its root carries the height law `Q_s(height = h)/Q_s(height ≤ K)`. Where every
rule has finitely many productions it is a finite grammar; it is productive and every copy is
reached from the root.

The conditioned law `Q_fin` is the limit of the height conditionals (proved in
`PricedGrammars/Countable/HeightConditionedLimit.lean`); here its expected charge is reached from
one start: where the start can finish, whatever the other rules do, the expected charge of
`Q(· | height ≤ K)` tends to `Σ_τ Q(τ)·Γ(τ)/q(s)`. At a rule that cannot finish the conditioned row
is the zero row, so the conditioned rows equal the law's rows exactly when the law finishes, at
every proper law.

## Main definitions

* `CountableSkeleton.LabeledCopy.heightCapStartWeight` — the start weight of the heights at most
  `K`.
* `CountableSkeleton.LabeledCopy.exactDepthLimit` — the exact depth limit at a cap.

## Main results

* `CountableSkeleton.extinctionDualRows_eq_zero_of_extinctionVector_eq_zero` — at a rule with
  `q(R) = 0` the conditioned row is the zero row; any row function.
* `CountableSkeleton.extinctionDualRows_ne_rows_of_extinctionVector_eq_zero` — so for a proper law
  with a rule that cannot finish the conditioned rows are not the law's rows.
* `CountableSkeleton.extinctionDualRows_eq_rows_iff_isFinishing` — at every proper law the
  conditioned rows are the law's rows iff the law finishes; no positivity of `q`.
* `CountableSkeleton.tendsto_tsum_heightConditioned_mul_accumulatedCharge_of_ne_zero` — for a row
  function with `0 < q(s) < ∞`, the expected charge of the height conditional tends to
  `Σ_τ Q(τ)·Γ(τ)/q(s)` in `[0, ∞]`.
* `CountableSkeleton.LabeledCopy.extinctionVector_exactDepthLimit_root` — the root's tree total is
  `Q_s(height ≤ K)`.
* `CountableSkeleton.LabeledCopy.finite_exactDepthLimit` — where every rule has finitely many
  productions the exact depth limit has finitely many rules; `Q_s(height ≤ K) > 0` is its only
  hypothesis on `Q` and the cap.
* `CountableSkeleton.LabeledCopy.productive_exactDepthLimit`,
  `CountableSkeleton.LabeledCopy.isPreconditioned_exactDepthLimit` — productive, every rule reached
  from the root.
* `CountableSkeleton.LabeledCopy.exactDepthLimit_rows_some` — the copies' rows, independent of
  the cap.
* `CountableSkeleton.LabeledCopy.exactDepthLimit_rows_root` — the root row, the height law given
  height at most `K`.

## Modeling decisions

* **The cap** enters only through the start weight `heightCapStartWeight K`; the height table at the
  copies does not read it, which is how the copies' rows are independent of the cap.
* **The law on the exact depth limit** is the named law of the table on its live part
  (`CountableSkeleton.liveLaw`); its tree totals are finite because `Q` is a proper law.
* **Conditionals.** As in `PricedGrammars/Countable/HeightConditionedLimit.lean`: the conditionals
  are written on the derivations from `s`, divided by the conditioning mass.

## Scope

* Productivity of `G` and strict positivity of `Q` are not used: the hypothesis is
  `Q_s(height ≤ K) > 0` (which positivity and a cap at least the least height from `s` give,
  `CountableSkeleton.heightMass_ne_zero_of_isPositiveLaw`).
* The identification of the exact depth limit with a finite constrained grammar of a finite
  skeleton is not stated.
* The expected charges of the copies are not computed in this module.

## Tags

exact depth limit, height automaton, conditioned law, labelled copy, finite grammar
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v

/-! ### The conditioned rows at a rule that cannot finish -/

section Conditioned

variable {V : Type*} {G : CountableSkeleton V}

/-- **At a rule that cannot finish the conditioned row is the zero row**: where `q(R) = 0`, the
conditioned rows `Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)` vanish at every production of `R`; any row
function. -/
theorem extinctionDualRows_eq_zero_of_extinctionVector_eq_zero
    (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : G.extinctionVector Q R = 0)
    (p : G.Production R) : G.extinctionDualRows Q R p = 0 := by
  have h := congrFun (generatingMap_extinctionVector Q) R
  rw [generatingMap_apply, hR] at h
  rw [extinctionDualRows_apply, ENNReal.tsum_eq_zero.mp h p, ENNReal.zero_div]

/-- **A law with a rule that cannot finish is not its own conditioned law**: if `q(R) = 0` at some
rule, the conditioned rows differ from the law's rows (the conditioned row at `R` is the zero row,
the law's row sums to one). -/
theorem extinctionDualRows_ne_rows_of_extinctionVector_eq_zero (Q : G.ProperLaw) {R : V}
    (hR : G.extinctionVector Q.rows R = 0) : G.extinctionDualRows Q.rows ≠ Q.rows := by
  intro h
  have h1 := Q.tsum_rows R
  rw [← h] at h1
  simp_rw [extinctionDualRows_eq_zero_of_extinctionVector_eq_zero Q.rows hR] at h1
  simp at h1

/-- **The conditioned law is the law itself exactly when the law finishes**, at every proper law:
`Q_fin = Q` (as row functions) iff `q ≡ 1`. -/
theorem extinctionDualRows_eq_rows_iff_isFinishing (Q : G.ProperLaw) :
    G.extinctionDualRows Q.rows = Q.rows ↔ G.IsFinishing Q.rows := by
  by_cases hq : ∀ R, G.extinctionVector Q.rows R ≠ 0
  · exact extinctionDualRows_eq_iff_isFinishing Q hq
  · push Not at hq
    obtain ⟨R, hR⟩ := hq
    refine ⟨fun h => absurd h (extinctionDualRows_ne_rows_of_extinctionVector_eq_zero Q hR),
      fun h => ?_⟩
    have := congrFun h R
    rw [hR, Pi.one_apply] at this
    exact absurd this zero_ne_one

/-- **The charge mass of the heights at most `K` converges to the charge mass**: for every row
function, `Σ_{height τ ≤ K} Q(τ)·Γ(τ) → Σ_τ Q(τ)·Γ(τ)` in `[0, ∞]` as `K → ∞`. -/
theorem tendsto_tsum_ite_height_le_mul_accumulatedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass Q τ else 0) * τ.accumulatedCharge γ) atTop
      (𝓝 (∑' τ : G.Derivation s, G.derivMass Q τ * τ.accumulatedCharge γ)) := by
  have hmono : ∀ τ : G.Derivation s, Monotone fun K =>
      (if τ.height ≤ K then G.derivMass Q τ else 0) * τ.accumulatedCharge γ := by
    intro τ a b hab
    refine mul_le_mul_left ?_ _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact zero_le
    · exact le_rfl
  have hsup : ∑' τ : G.Derivation s, G.derivMass Q τ * τ.accumulatedCharge γ =
      ⨆ K, ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass Q τ else 0) * τ.accumulatedCharge γ := by
    rw [← ENNReal.tsum_iSup_of_monotone hmono]
    refine tsum_congr fun τ => le_antisymm ?_ (iSup_le fun K => ?_)
    · exact le_iSup_of_le τ.height (by simp)
    · split_ifs <;> simp
  rw [hsup]
  exact tendsto_atTop_iSup fun a b hab => ENNReal.tsum_le_tsum fun τ => hmono τ hab

/-- **The expected charge of the height conditionals, from one start**: for a row function with
`0 < q(s) < ∞`, the expected charge of `Q(· | height ≤ K)` from `s` tends to
`Σ_τ Q(τ)·Γ(τ)/q(s)` over the finite derivations from `s`, in `[0, ∞]`. -/
theorem tendsto_tsum_heightConditioned_mul_accumulatedCharge_of_ne_zero
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) {s : V}
    (hs : G.extinctionVector Q s ≠ 0) (hst : G.extinctionVector Q s ≠ ⊤) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass Q τ else 0) / G.heightMass Q K s *
          τ.accumulatedCharge γ)
      atTop (𝓝 ((∑' τ : G.Derivation s, G.derivMass Q τ * τ.accumulatedCharge γ) /
        G.extinctionVector Q s)) := by
  have hnum := tendsto_tsum_ite_height_le_mul_accumulatedCharge γ Q s
  have hden : Tendsto (fun K => (G.heightMass Q K s)⁻¹) atTop
      (𝓝 (G.extinctionVector Q s)⁻¹) :=
    tendsto_inv_iff.mpr (tendsto_heightMass Q s)
  have hprod := ENNReal.Tendsto.mul hnum (Or.inr (ENNReal.inv_ne_top.mpr hs)) hden
    (Or.inl (ENNReal.inv_ne_zero.mpr hst))
  rw [div_eq_mul_inv]
  refine hprod.congr fun K => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [div_eq_mul_inv]
  ring

end Conditioned

/-! ### The exact depth limit -/

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-- **The start weight of the heights at most `K`**: weight one at the heights `h ≤ K`, zero above.
-/
def heightCapStartWeight (K : ℕ) : ℕ → ℝ≥0∞ := fun h => if h ≤ K then 1 else 0

open Classical in
/-- **The evaluation probability of the height automaton** is the height law:
`P_height(R, h) = Σ_{height τ = h} P(τ)`. -/
theorem evalProb_heightStep (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) (h : ℕ) :
    evalProb P (heightStep G) R h =
      ∑' τ : G.Derivation R, if τ.height = h then G.derivMass P τ else 0 := by
  unfold evalProb
  simp_rw [evalState_heightStep]

/-- **The root of the capped height table carries the mass of the heights at most `K`**:
`Z(root) = P_s(height ≤ K)`. -/
theorem extinctionVector_heightTable_heightCapStartWeight (P : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (K : ℕ) :
    (rootedCopy G (fun _ => ℕ) s).extinctionVector
        (heightTable G P s (heightCapStartWeight K)) none =
      G.heightMass P K s := by
  rw [heightTable, extinctionVector_maskedTable_none_eq_tsum, heightMass]
  refine tsum_congr fun τ => ?_
  rw [evalState_heightStep, heightCapStartWeight]
  split_ifs <;> simp

theorem evalProb_le_extinctionVector (P : ∀ R, G.Production R → ℝ≥0∞)
    {Φ : V → Type*} (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) (R : V) (a : Φ R) :
    evalProb P δ R a ≤ G.extinctionVector P R :=
  (ENNReal.le_tsum (f := fun a => evalProb P δ R a) a).trans (tsum_evalProb P δ R).le

variable (Q : G.ProperLaw) (s : V) (K : ℕ)

/-- **The exact depth limit** of a proper law `Q` at the cap `K`, from the start `s`, where
`Q_s(height ≤ K) > 0`: the constrained grammar of the height automaton accepting the heights at
most `K`. -/
abbrev exactDepthLimit (hK : G.heightMass Q.rows K s ≠ 0) :=
  constrainedGrammar Q.rows (heightStep G) s (heightCapStartWeight K)
    ((extinctionVector_heightTable_heightCapStartWeight Q.rows s K).trans_ne hK)

variable {Q s K}

/-- The tree totals of the capped height table of a proper law are finite. -/
theorem extinctionVector_heightTable_heightCapStartWeight_ne_top
    (x : Option (Σ _ : V, ℕ)) :
    (rootedCopy G (fun _ => ℕ) s).extinctionVector
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        x ≠ ⊤ := by
  rw [extinctionVector_productiveTable]
  cases x with
  | none =>
    rw [extinctionVector_heightTable_heightCapStartWeight]
    exact ne_top_of_le_ne_top (extinctionVector_ne_top Q s)
      ((monotone_heightMass Q.rows s).ge_of_tendsto (tendsto_heightMass Q.rows s) K)
  | some x =>
    rw [heightTable, extinctionVector_maskedTable_some]
    exact ne_top_of_le_ne_top (extinctionVector_ne_top Q x.1) (evalProb_le_extinctionVector _ _ _ _)

/-- **The law on the exact depth limit**: the named law of the capped height table on its live
part. -/
abbrev exactDepthLimitLaw (hK : G.heightMass Q.rows K s ≠ 0) :
    (exactDepthLimit Q s K hK).ProperLaw :=
  (rootedCopy G (fun _ => ℕ) s).liveLaw _ none _
    fun x _ => extinctionVector_heightTable_heightCapStartWeight_ne_top x

/-- The root's tree total in the exact depth limit is `Q_s(height ≤ K)`. -/
theorem extinctionVector_exactDepthLimit_root :
    (rootedCopy G (fun _ => ℕ) s).extinctionVector
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none = G.heightMass Q.rows K s := by
  rw [extinctionVector_productiveTable, extinctionVector_heightTable_heightCapStartWeight]

/-- **The exact depth limit is productive.** -/
theorem productive_exactDepthLimit (hK : G.heightMass Q.rows K s ≠ 0) :
    (exactDepthLimit Q s K hK).Productive :=
  productive_livePart _ _ _

/-- **Every rule of the exact depth limit is reached from its root.** -/
theorem isPreconditioned_exactDepthLimit (hK : G.heightMass Q.rows K s ≠ 0) :
    (exactDepthLimit Q s K hK).IsPreconditioned
      ((rootedCopy G (fun _ => ℕ) s).liveStart _ none) :=
  isPreconditioned_livePart _ _ _

/-- A kept production of a copy of a productive masked table has the copy's state as its
transition value. -/
theorem step_eq_of_productiveTable_ne_zero {Φ : V → Type*} [∀ R, Countable (Φ R)]
    [∀ R, Nonempty (Φ R)] {P : ∀ R, G.Production R → ℝ≥0∞}
    {δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R} {π : Φ s → ℝ≥0∞} {R : V} {a : Φ R}
    {e : (rootedCopy G Φ s).Production (some ⟨R, a⟩)}
    (he : (rootedCopy G Φ s).productiveTable (maskedTable G Φ P δ s π) (some ⟨R, a⟩) e ≠ 0) :
    δ R e.1 e.2 = a := by
  classical
  by_contra hne
  apply he
  unfold productiveTable
  split_ifs
  · rfl
  · exact if_neg hne

/-- **The copies' rows of the exact depth limit**: at the copy `⟨R, h⟩`, a kept replicated
production `⟨p, c⟩` has the row `Q(p|R)·Π_z Q_{S_z}(height = c_z)/Q_R(height = h)`, the product over
the references `z = (S_z, i)` of `p`; the formula does not read the cap. -/
theorem exactDepthLimit_rows_some (hK : G.heightMass Q.rows K s ≠ 0) (R : V) (h : ℕ)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none (some ⟨R, h⟩))
    (e : (exactDepthLimit Q s K hK).Production ⟨some ⟨R, h⟩, hx⟩) :
    (exactDepthLimitLaw hK).rows ⟨some ⟨R, h⟩, hx⟩ e =
      Q.rows R e.1.1 * (∏ z, evalProb Q.rows (heightStep G) z.1.1 (e.1.2 z)) /
        evalProb Q.rows (heightStep G) R h := by
  rw [liveLaw_rows_apply, extinctionDualRows_productiveTable,
    extinctionDualRows_maskedTable_some, if_pos (step_eq_of_productiveTable_ne_zero e.2)]

/-- **The root row of the exact depth limit is the height law given height at most `K`**: the start
height `h` has the row `Q_s(height = h)/Q_s(height ≤ K)` for `h ≤ K`, and `0` above. -/
theorem exactDepthLimit_rows_root (hK : G.heightMass Q.rows K s ≠ 0)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none none)
    (e : (exactDepthLimit Q s K hK).Production ⟨none, hx⟩) :
    (exactDepthLimitLaw hK).rows ⟨none, hx⟩ e =
      heightCapStartWeight K (ULift.down e.1) * evalProb Q.rows (heightStep G) s (ULift.down e.1) /
        G.heightMass Q.rows K s := by
  rw [liveLaw_rows_apply, extinctionDualRows_productiveTable, extinctionDualRows_maskedTable_none]
  congr 1
  exact (extinctionVector_maskedTable_none (Φ := fun _ => ℕ) Q.rows (heightStep G) s
    (heightCapStartWeight K)).symm.trans
      (extinctionVector_heightTable_heightCapStartWeight Q.rows s K)

/-! ### Finiteness where every rule has finitely many productions -/

/-- **Finitely many productions below the root**: where every rule of `G` has finitely many
productions, for a
transition on the states `ℕ` whose value exceeds every child state (the height, the node count),
every copy of the constrained grammar has finitely many productions; any row function and start
weight. -/
theorem finite_production_constrainedGrammar_of_lt (hrow : G.HasFiniteProductions)
    {P : ∀ R, G.Production R → ℝ≥0∞} {δ : ∀ R (p : G.Production R), ValueTuple G (fun _ => ℕ) p → ℕ}
    (hδ : ∀ R (p : G.Production R) (c : ValueTuple G (fun _ => ℕ) p) z, c z < δ R p c)
    {π : ℕ → ℝ≥0∞}
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (maskedTable G (fun _ => ℕ) P δ s π) none ≠ 0)
    (R : V) (h : ℕ)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable (maskedTable G (fun _ => ℕ) P δ s π)) none
        (some ⟨R, h⟩)) :
    Finite ((constrainedGrammar P δ s π hs).Production ⟨some ⟨R, h⟩, hx⟩) := by
  have := hrow R
  let f : (constrainedGrammar P δ s π hs).Production ⟨some ⟨R, h⟩, hx⟩ →
      Σ p : G.Production R, ((Σ S : (G.mult R p).support, Fin (G.mult R p S)) → Fin h) :=
    fun e => ⟨e.1.1, fun z => ⟨e.1.2 z,
      lt_of_lt_of_eq (hδ R e.1.1 e.1.2 z) (step_eq_of_productiveTable_ne_zero e.2)⟩⟩
  refine Finite.of_injective f fun e₁ e₂ hf => ?_
  obtain ⟨⟨p₁, c₁⟩, h₁⟩ := e₁
  obtain ⟨⟨p₂, c₂⟩, h₂⟩ := e₂
  simp only [f, Sigma.mk.inj_iff] at hf
  obtain ⟨rfl, hc⟩ := hf
  have : c₁ = c₂ := funext fun z => congrArg Fin.val (congrFun (eq_of_heq hc) z)
  subst this
  rfl

/-- **The root row of the exact depth limit is finite**: only the heights at most `K` are kept. -/
theorem finite_production_exactDepthLimit_root (hK : G.heightMass Q.rows K s ≠ 0) :
    Finite ((exactDepthLimit Q s K hK).Production
      ((rootedCopy G (fun _ => ℕ) s).liveStart _ none)) := by
  classical
  let f : (exactDepthLimit Q s K hK).Production
      ((rootedCopy G (fun _ => ℕ) s).liveStart _ none) → Fin (K + 1) :=
    fun e => ⟨ULift.down e.1, by
      have he := e.2
      by_contra hlt
      apply he
      unfold productiveTable
      split_ifs
      · rfl
      · change heightCapStartWeight K (ULift.down e.1) = 0
        rw [heightCapStartWeight, if_neg (by omega)]⟩
  refine Finite.of_injective f fun e₁ e₂ hf => ?_
  have h := congrArg Fin.val hf
  exact Subtype.ext (ULift.ext _ _ h)

/-- **Where every rule has finitely many productions the exact depth limit is a finite grammar**:
finitely many rules, given `Q_s(height ≤ K) > 0`; with
`CountableSkeleton.LabeledCopy.productive_exactDepthLimit` and
`CountableSkeleton.LabeledCopy.isPreconditioned_exactDepthLimit` it is a finite productive grammar
reached from its root. -/
theorem finite_exactDepthLimit (hrow : G.HasFiniteProductions) (hK : G.heightMass Q.rows K s ≠ 0) :
    Finite {x // (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none x} := by
  refine (isClassWF_constrainedGrammar_heightStep Q.rows s
        (heightCapStartWeight K) _).finite_of_reach
    (fun x => ?_) (isPreconditioned_exactDepthLimit hK)
  obtain ⟨x, hx⟩ := x
  cases x with
  | none => exact finite_production_exactDepthLimit_root hK
  | some x =>
    exact finite_production_constrainedGrammar_of_lt hrow
      (fun _ _ c z => Nat.lt_succ_of_le (Finset.le_sup (f := c) (Finset.mem_univ z))) _ x.1 x.2 hx

/-! ### The expected charges and the start rule's shares -/

variable (Q s K) in
/-- **The charge of the exact depth limit**: `γ(p)` at a copy's replicated production `⟨p, c⟩`,
and the fresh start's charge `γ₀` at every root production. -/
abbrev exactDepthLimitCharge (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hK : G.heightMass Q.rows K s ≠ 0) :
    ∀ x, (exactDepthLimit Q s K hK).Production x → ℝ≥0 :=
  fun x e => copyCharge (fun _ => ℕ) γ s γ₀ x.1 e.1

open Classical in
/-- **The expected charge of a copy of the exact depth limit is the expected charge given the
height**: at `⟨R, h⟩` it is `Σ_{height τ = h} Q(τ)·Γ(τ) / Q_R(height = h)`, over the derivations of
`G` from `R`; it does not read the cap. -/
theorem expectedCharge_exactDepthLimit_some (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hK : G.heightMass Q.rows K s ≠ 0) (R : V) (h : ℕ)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none (some ⟨R, h⟩)) :
    (exactDepthLimit Q s K hK).expectedCharge (exactDepthLimitCharge Q s K γ γ₀ hK)
        (exactDepthLimitLaw hK).rows ⟨some ⟨R, h⟩, hx⟩ =
      (∑' τ : G.Derivation R,
          if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) /
        evalProb Q.rows (heightStep G) R h := by
  rw [expectedCharge_liveLaw, extinctionVector_productiveTable,
    extinctionVector_maskedTable_some]
  simp_rw [derivMass_productiveTable]
  rw [tsum_derivMass_mul_accumulatedCharge_some]
  congr 1
  refine tsum_congr fun τ => ?_
  rw [fiberMass_maskedTable, evalState_heightStep]
  split_ifs <;> simp

open Classical in
/-- **The expected charge of the root of the exact depth limit**: it is
`Σ_{height τ ≤ K} Q(τ)·(Γ(τ) + γ₀) / Q_s(height ≤ K)`, the fresh start's charge plus the expected
charge given height at most `K`. -/
theorem expectedCharge_exactDepthLimit_root (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hK : G.heightMass Q.rows K s ≠ 0)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none none) :
    (exactDepthLimit Q s K hK).expectedCharge (exactDepthLimitCharge Q s K γ γ₀ hK)
        (exactDepthLimitLaw hK).rows ⟨none, hx⟩ =
      (∑' τ : G.Derivation s,
          if τ.height ≤ K then G.derivMass Q.rows τ * (τ.accumulatedCharge γ + γ₀) else 0) /
        G.heightMass Q.rows K s := by
  rw [expectedCharge_liveLaw]
  change _ / (rootedCopy G (fun _ => ℕ) s).extinctionVector
    ((rootedCopy G (fun _ => ℕ) s).productiveTable
      (heightTable G Q.rows s (heightCapStartWeight K)))
      none = _
  rw [extinctionVector_exactDepthLimit_root]
  simp_rw [derivMass_productiveTable]
  rw [tsum_derivMass_mul_accumulatedCharge_none]
  congr 1
  refine tsum_congr fun τ => ?_
  have hsum : ∑' a : ℕ, heightTable G Q.rows s (heightCapStartWeight K) none (ULift.up a) *
      fiberMass s (heightTable G Q.rows s (heightCapStartWeight K)) τ a =
      heightCapStartWeight K τ.height * G.derivMass Q.rows τ := by
    rw [tsum_eq_single τ.height fun a ha => by
      rw [fiberMass_maskedTable, evalState_heightStep, if_neg (Ne.symm ha), mul_zero]]
    rw [fiberMass_maskedTable, evalState_heightStep, if_pos rfl]
    rfl
  rw [hsum, heightCapStartWeight]
  split_ifs <;> simp

open Classical in
/-- **The start share of a height** at the cap `K`: `(γ₀·Q_s(height = h) + C_h)/(γ₀·Q_s(height ≤ K)
+ C_{≤K})` for `h ≤ K` and `0` above, where `C_h = Σ_{height τ = h} Q(τ)·Γ(τ)` and
`C_{≤K} = Σ_{height τ ≤ K} Q(τ)·Γ(τ)`. It is `(Q(h)/Q(≤ K))·(γ₀ + E_h)/(γ₀ + E_{≤K})` with `E` the
expected charges given the height. The quotient is in `[0, ∞]`: `0/0` and `a/∞` read `0`, so it is
`0` at every height where `C_{≤K} = ∞`. -/
def heightStartShare (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0) (P : ∀ R, G.Production R → ℝ≥0∞)
    (s : V) (K h : ℕ) : ℝ≥0∞ :=
  heightCapStartWeight K h *
    (γ₀ * evalProb P (heightStep G) s h +
      ∑' τ : G.Derivation s, if τ.height = h then G.derivMass P τ * τ.accumulatedCharge γ else 0) /
    (γ₀ * G.heightMass P K s +
      ∑' τ : G.Derivation s, (if τ.height ≤ K then G.derivMass P τ else 0) * τ.accumulatedCharge γ)

/-- A kept root production of the exact depth limit is a height at most `K` with
`Q_s(height = h) ≠ 0`. -/
theorem le_and_evalProb_ne_zero_of_root (hK : G.heightMass Q.rows K s ≠ 0)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none none)
    (e : (exactDepthLimit Q s K hK).Production ⟨none, hx⟩) :
    ULift.down e.1 ≤ K ∧ evalProb Q.rows (heightStep G) s (ULift.down e.1) ≠ 0 := by
  classical
  have he := e.2
  unfold productiveTable at he
  split_ifs at he with hprod
  · exact absurd rfl he
  · refine ⟨?_, ?_⟩
    · by_contra hlt
      apply he
      change heightCapStartWeight K (ULift.down e.1) = 0
      rw [heightCapStartWeight, if_neg hlt]
    · rw [rootedCopy_mult_none, Finsupp.prod_single_index (by rw [pow_zero]), pow_one,
        extinctionVector_maskedTable_some] at hprod
      exact hprod

open Classical in
/-- **The start rule's shares of the exact depth limit**: the exact read-off of the law on the exact
depth limit, at the charge `γ` on the copies and `γ₀` at the fresh start, gives the start height
`h` the share `heightStartShare`, `(γ₀·Q(h) + C_h)/(γ₀·Q(≤ K) + C_{≤K})`; only the start rule's
shares move with the cap. -/
theorem chartInv_exactDepthLimit_root (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hK : G.heightMass Q.rows K s ≠ 0)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none none)
    (e : (exactDepthLimit Q s K hK).Production ⟨none, hx⟩) :
    (exactDepthLimit Q s K hK).chartInv (exactDepthLimitCharge Q s K γ γ₀ hK)
        (exactDepthLimitLaw hK) ⟨none, hx⟩ e =
      heightStartShare γ γ₀ Q.rows s K (ULift.down e.1) := by
  obtain ⟨hle, hq⟩ := le_and_evalProb_ne_zero_of_root hK hx e
  set h := ULift.down e.1 with hh
  have hlive : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable
        (heightTable G Q.rows s (heightCapStartWeight K)))
        none (some ⟨s, h⟩) :=
    hx.of_mult e.2 (by rw [rootedCopy_mult_none, Finsupp.single_eq_same]; exact one_ne_zero)
  rw [chartInv_apply, ← ProperLaw.rows_apply, exactDepthLimit_rows_root, prodChargeAtExpected,
    prodCharge, sum_livePart_support, expectedCharge_exactDepthLimit_root]
  rw [Finset.sum_eq_single (some ⟨s, h⟩)]
  · rw [dif_pos hlive, expectedCharge_exactDepthLimit_some]
    have hbody : (((exactDepthLimit Q s K hK).mult ⟨none, hx⟩ e) ⟨some ⟨s, h⟩, hlive⟩ : ℝ≥0∞) =
        1 := by
      change (((rootedCopy G (fun _ => ℕ) s).mult none e.1 (some ⟨s, h⟩) : ℕ) : ℝ≥0∞) = 1
      rw [rootedCopy_mult_none, Finsupp.single_eq_same, Nat.cast_one]
    have hD : (∑' τ : G.Derivation s, if τ.height ≤ K then
          G.derivMass Q.rows τ * (τ.accumulatedCharge γ + γ₀) else 0) =
        γ₀ * G.heightMass Q.rows K s + ∑' τ : G.Derivation s,
          (if τ.height ≤ K then G.derivMass Q.rows τ else 0) * τ.accumulatedCharge γ := by
      rw [heightMass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_congr fun τ => ?_
      split_ifs <;> ring
    have halg : ∀ a b g c d : ℝ≥0∞, a ≠ 0 → a ≠ ⊤ → b ≠ 0 → b ≠ ⊤ →
        a / b * (g + c / a) / (d / b) = (g * a + c) / d := by
      intro a b g c d ha ha' hb hb'
      have h1 : a * (g + c / a) = g * a + c := by
        rw [mul_add, ENNReal.mul_div_cancel ha ha', mul_comm]
      have h2 : (d / b)⁻¹ = d⁻¹ * b := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hb))
          (Or.inr (ENNReal.inv_ne_zero.mpr hb')), inv_inv]
      rw [div_eq_mul_inv _ (d / b), h2, ← h1, div_eq_mul_inv a b, div_eq_mul_inv _ d]
      calc a * b⁻¹ * (g + c / a) * (d⁻¹ * b) = a * (g + c / a) * d⁻¹ * (b⁻¹ * b) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hb hb', mul_one]
    have hcap : heightCapStartWeight K h = 1 := if_pos hle
    have hqt : evalProb Q.rows (heightStep G) s h ≠ ⊤ :=
      ne_top_of_le_ne_top (extinctionVector_ne_top Q s) (evalProb_le_extinctionVector _ _ _ _)
    have hKt : G.heightMass Q.rows K s ≠ ⊤ := ne_top_of_le_ne_top (extinctionVector_ne_top Q s)
      ((monotone_heightMass Q.rows s).ge_of_tendsto (tendsto_heightMass Q.rows s) K)
    rw [hbody, one_mul, ← hh, hcap, one_mul]
    change _ * ((γ₀ : ℝ≥0∞) + _) / _ = _
    rw [halg _ _ _ _ _ hq hqt hK hKt, hD, heightStartShare, hcap, one_mul, mul_comm]
  · intro b hb hne
    rw [rootedCopy_mult_none] at hb
    exact absurd ((Finsupp.mem_support_single _ _ _).mp hb).1 hne
  · intro hn
    rw [rootedCopy_mult_none] at hn
    exact absurd ((Finsupp.mem_support_single _ _ _).mpr ⟨rfl, one_ne_zero⟩) hn

open Classical in
/-- **The start shares converge where the expected charge of the conditioned law is finite**: for a
proper law with `q(s) > 0`, a positive fresh-start charge and `Σ_τ Q(τ)·Γ(τ) < ∞`, the start share
of every height tends to `(γ₀·Q(h) + C_h)/(γ₀·q(s) + C)`, `C = Σ_τ Q(τ)·Γ(τ)`. -/
theorem tendsto_heightStartShare_of_ne_top (γ : ∀ R, G.Production R → ℝ≥0) {γ₀ : ℝ≥0}
    (Q : G.ProperLaw) (s : V) (hγ₀ : γ₀ ≠ 0) (hs : G.extinctionVector Q.rows s ≠ 0)
    (hC : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) (h : ℕ) :
    Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop
      (𝓝 ((γ₀ * evalProb Q.rows (heightStep G) s h + ∑' τ : G.Derivation s,
          if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) /
        (γ₀ * G.extinctionVector Q.rows s +
          ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ))) := by
  have hden := (ENNReal.Tendsto.const_mul (a := (γ₀ : ℝ≥0∞)) (tendsto_heightMass Q.rows s)
    (Or.inr ENNReal.coe_ne_top)).add
    (tendsto_tsum_ite_height_le_mul_accumulatedCharge γ Q.rows s)
  have hD0 : γ₀ * G.extinctionVector Q.rows s +
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ le_self_add)
    exact ENNReal.mul_pos (by exact_mod_cast hγ₀) hs
  have hDt : γ₀ * G.extinctionVector Q.rows s +
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (extinctionVector_ne_top Q s),
      hC⟩
  refine (ENNReal.Tendsto.div tendsto_const_nhds (Or.inr hD0) hden (Or.inl hDt)).congr' ?_
  filter_upwards [eventually_ge_atTop h] with K hK
  rw [heightStartShare, heightCapStartWeight, if_pos hK, one_mul]

open Classical in
/-- **The limits of the start shares form a probability vector**, for a proper law with `q(s) > 0`
and a positive fresh-start charge, where `C = Σ_τ Q(τ)·Γ(τ) < ∞`:
`Σ_h (γ₀·Q(h) + C_h)/(γ₀·q(s) + C) = 1`. -/
theorem tsum_heightStartShare_limit (γ : ∀ R, G.Production R → ℝ≥0) {γ₀ : ℝ≥0}
    (Q : G.ProperLaw) (s : V) (hγ₀ : γ₀ ≠ 0) (hs : G.extinctionVector Q.rows s ≠ 0)
    (hC : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    ∑' h : ℕ, (γ₀ * evalProb Q.rows (heightStep G) s h + ∑' τ : G.Derivation s,
          if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) /
        (γ₀ * G.extinctionVector Q.rows s +
          ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ) = 1 := by
  have hD0 : γ₀ * G.extinctionVector Q.rows s +
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ le_self_add)
    exact ENNReal.mul_pos (by exact_mod_cast hγ₀) hs
  have hDt : γ₀ * G.extinctionVector Q.rows s +
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (extinctionVector_ne_top Q s),
      hC⟩
  have hsumC : ∑' h : ℕ, (∑' τ : G.Derivation s,
      if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) =
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ := by
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun τ => by
      rw [tsum_eq_single τ.height fun h hh => if_neg (Ne.symm hh), if_pos rfl]
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    tsum_evalProb (Φ := fun _ => ℕ) Q.rows (heightStep G) s, hsumC,
    ENNReal.mul_inv_cancel hD0 hDt]

open Classical in
/-- **The start shares tend to zero where the expected charge of the conditioned law is
infinite**: for a proper law, `Σ_τ Q(τ)·Γ(τ) = ∞` and `C_h < ∞`, the start share of `h` tends to
`0`. -/
theorem tendsto_heightStartShare_of_eq_top (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (Q : G.ProperLaw) (s : V)
    (hC : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ = ⊤) (h : ℕ)
    (hCh : ∑' τ : G.Derivation s,
      (if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤) :
    Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 0) := by
  have hden := (ENNReal.Tendsto.const_mul (a := (γ₀ : ℝ≥0∞)) (tendsto_heightMass Q.rows s)
    (Or.inr ENNReal.coe_ne_top)).add
    (tendsto_tsum_ite_height_le_mul_accumulatedCharge γ Q.rows s)
  rw [hC, add_top] at hden
  have hnt : γ₀ * evalProb Q.rows (heightStep G) s h + ∑' τ : G.Derivation s,
      (if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top
      (extinctionVector_ne_top Q s) (evalProb_le_extinctionVector _ _ _ _)), hCh⟩
  have := ENNReal.Tendsto.div tendsto_const_nhds (Or.inr ENNReal.top_ne_zero) hden (Or.inr hnt)
  rw [ENNReal.div_top] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop h] with K hK
  rw [heightStartShare, heightCapStartWeight, if_pos hK, one_mul]

open Classical in
/-- **The start rule's shares converge to a probability vector iff the conditioned law has finite
expected charge**: for a proper law with `q(s) > 0`, a positive fresh-start charge and every `C_h`
finite, the start shares of the exact depth limit converge, height by height, to a vector of total
one iff `Σ_τ Q(τ)·Γ(τ) < ∞`; otherwise every share tends to `0`
(`CountableSkeleton.LabeledCopy.tendsto_heightStartShare_of_eq_top`). -/
theorem exists_tendsto_heightStartShare_iff (γ : ∀ R, G.Production R → ℝ≥0) {γ₀ : ℝ≥0}
    (Q : G.ProperLaw) (s : V) (hγ₀ : γ₀ ≠ 0) (hs : G.extinctionVector Q.rows s ≠ 0)
    (hCh : ∀ h : ℕ, ∑' τ : G.Derivation s,
      (if τ.height = h then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) ≠ ⊤) :
    (∃ v : ℕ → ℝ≥0∞, ∑' h, v h = 1 ∧
        ∀ h, Tendsto (fun K => heightStartShare γ γ₀ Q.rows s K h) atTop (𝓝 (v h))) ↔
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ := by
  constructor
  · rintro ⟨v, hv, hlim⟩ hC
    have hv0 : v = 0 := funext fun h =>
      tendsto_nhds_unique (hlim h) (tendsto_heightStartShare_of_eq_top γ γ₀ Q s hC h (hCh h))
    rw [hv0] at hv
    simp at hv
  · intro hC
    exact ⟨_, tsum_heightStartShare_limit γ Q s hγ₀ hs hC,
      tendsto_heightStartShare_of_ne_top γ Q s hγ₀ hs hC⟩

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
