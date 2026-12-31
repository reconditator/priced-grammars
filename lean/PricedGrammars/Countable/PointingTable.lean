/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LabeledCopy
public import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SpineRootChoice

/-!
# The pointing table: charge-pointed derivations on the rooted labelled copy

Pointing marks one node of a derivation by a flag annotation on the rooted labelled copy by the
flag set `Bool` (`CountableSkeleton.LabeledCopy.rootedCopy`): the flag of a node says whether the
marked node lies at or below it. The *pointing table* at a row function `P` and a charge `γ` gives
a replicated production `⟨p, c⟩` at an unmarked copy the weight `P(p|R)` when no reference is
flagged, at a marked copy the weight `P(p|R)·γ(p)` when no reference is flagged (the node is the
marked one) and `P(p|R)` when exactly one is, and `0` otherwise (the mask); the fresh root sends
everything to the marked copy of the start. Then a derivation `τ` of `G` has fibre mass `P(τ)` at
the unmarked flag and `P(τ)·Σ_{u∈τ} γ(p_u)` at the marked flag, so the tree total at the marked
copy of `R` is the charge-pointed mass `Σ_τ P(τ)·Σ_{u∈τ} γ(p_u)`, which is the expected charge
`y(R) = Γ̄^γ_P(R)` where `P` is a law finishing from `R`.

## Main definitions

* `CountableSkeleton.LabeledCopy.pointingRow`, `CountableSkeleton.LabeledCopy.pointingTable` — the
  pointing rows and the pointing table.
* `CountableSkeleton.LabeledCopy.singleFlag` — the flags marking exactly one reference.

## Main results

* `CountableSkeleton.LabeledCopy.fiberMass_pointingTable` — the fibre masses `P(τ)` and
  `P(τ)·Σ_{u∈τ} γ(p_u)`; any row function, any charge.
* `CountableSkeleton.LabeledCopy.extinctionVector_pointingTable_false`,
  `CountableSkeleton.LabeledCopy.extinctionVector_pointingTable_true`,
  `CountableSkeleton.LabeledCopy.extinctionVector_pointingTable_none` — the tree totals: the
  tree total of `P` at the unmarked copies, the charge-pointed mass at the marked copies, and
  at the fresh root the total at the marked copy of the start; any row function, any charge.
* `CountableSkeleton.LabeledCopy.extinctionVector_pointingTable_true_eq` — the total at a marked
  copy is `y(R)` for a law finishing from `R`.
* `CountableSkeleton.LabeledCopy.namedLaw_rows_pointingTable_none` — where the tree totals are
  finite and nonzero, the named law leaves the fresh start for `⟨s, true⟩` with probability one.
* `CountableSkeleton.LabeledCopy.tsum_fiber_namedLaw_pointingTable` — for a finishing law with
  tree totals finite and nonzero, the named law of the pointing table gives the derivations from
  `⟨R, true⟩` forgetting to `τ` the mass `P(τ)·Σ_{u∈τ} γ(p_u)/y(R)`.
* `CountableSkeleton.LabeledCopy.tsum_namedLaw_rows_pointingTable` — for a finishing law with tree
  totals finite and nonzero, the root row of that named law at `⟨R, true⟩`, summed over the flags,
  is the exact read-off `P(p|R)·(γ(p) + Σ_S c_p(S)·y(S))/y(R)`.
* `CountableSkeleton.LabeledCopy.pointingTable_theory` — on a productive skeleton with a charge
  floor, at a share profile `sp`: the total `y(s)`, the named law as the normalised charge-pointed
  law, and its root row `rtr(sp)`.
* `CountableSkeleton.LabeledCopy.pointingTable_spine` — at a solved charge `x` of a closed profile
  with `P_x` finishing from `s`: the total plus the harmonic part is `x(s)`, the total over `x(s)`
  is the spine's stopping mass, and that plus the escape probability is one.
* `CountableSkeleton.LabeledCopy.tsum_pointingTable_mul_prod_div` — at a solved charge with a
  finishing output, the table's root masses over `x(R)` are the spine's probabilities of applying
  `p` and then stopping.

## Modeling decisions

* **The flag** is `Bool` at every rule: `true` at a node means the marked node is that node or lies
  below it. A replicated production with two flagged references, or a flagged reference below an
  unmarked node, has weight `0`; the live part of the table drops them.
* **One table for any row function.** The table is defined at every row function `P` and every
  charge, and the fibre masses and tree totals hold at that generality; the reading of the named law
  as the charge-pointed law, and its root row, need a law that finishes, which a priced law under a
  charge floor does (`CountableSkeleton.isFinishing_of_hasFiniteExpectedSize`).
* **The charge-pointed law** is read through forgetting: a derivation of the copy determines the
  derivation `τ` of `G` and its marked node, and the statements sum the named law over the
  derivations forgetting to `τ`, which is the charge-pointed law of `P` with the mark forgotten.
* **Nothing is formed or installed.** The table, its tree totals and its named law are readings of
  `P`; no statement builds a pricing whose output is the named law.

## Scope

The identification of the named law with the charge-pointed law is stated after forgetting the mark
(per derivation of `G`), not per marked node: no node type of a countable derivation is built. The
named law is taken where every tree total of the copy is finite and nonzero, which holds for a
finishing law at a positive charge with finite expected charge. The equalities with `y(R)` need `P`
to finish from `R`; for a law `P` that does not, the total is the charge-pointed mass over the
finite derivations, which is at most `y(R)`
(`CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_le`).

## Tags

pointing, charge-pointed derivation, rooted labelled copy, weight table, named law, spine,
exact read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LabeledCopy

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-! ### The pointing table -/

open Classical in
variable (G) in
/-- **The pointing row** at a copy `⟨R, b⟩` of the flag `b` ("the marked node lies at or below
this node"), at a row function `P` and a charge `γ`: on the replicated production `⟨p, c⟩`, at an
unmarked copy (`b = false`) the weight `P(p|R)` when no reference is flagged and `0` otherwise; at
a marked copy (`b = true`) the weight `P(p|R)·γ(p)` when no reference is flagged (the node is the
marked node), `P(p|R)` when exactly one reference is flagged, and `0` otherwise. -/
def pointingRow (P : ∀ R, G.Production R → ℝ≥0∞) (γ : ∀ R, G.Production R → ℝ≥0) (b : Bool)
    {R : V} (e : ReplicatedProduction G (fun _ => Bool) R) : ℝ≥0∞ :=
  if ∀ z, e.2 z = false then (if b then P R e.1 * γ R e.1 else P R e.1)
  else if b = true ∧ ∃! z, e.2 z = true then P R e.1 else 0

variable (G) in
/-- **The pointing table** at a row function `P` and a charge `γ`: the weight table on the rooted
labelled copy of `G` by the flag `Bool` whose root sends all its weight to the marked copy
`⟨s, true⟩` of the start and whose rows are the pointing rows. -/
def pointingTable (P : ∀ R, G.Production R → ℝ≥0∞) (γ : ∀ R, G.Production R → ℝ≥0) (s : V) :
    ∀ x, (rootedCopy G (fun _ => Bool) s).Production x → ℝ≥0∞
  | none, a => if ULift.down a then 1 else 0
  | some x, e => pointingRow G P γ x.2 e

/-- The pointing table is a weight table on the rooted labelled copy whose start weight is the point
mass at the flag `true`. -/
theorem isWeightTableOn_pointingTable (P : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (s : V) :
    IsWeightTableOn (fun _ => Bool) s (fun b => if b then 1 else 0) (pointingTable G P γ s) :=
  fun _ => rfl

/-! ### Sums over the flags of the references -/

section Flags

variable {R : V} (p : G.Production R)

open Classical in
/-- The flags with exactly the reference `z₀` flagged. -/
def singleFlag (z₀ : Σ S : (G.mult R p).support, Fin (G.mult R p S)) :
    ValueTuple G (fun _ => Bool) p :=
  fun z => decide (z = z₀)

theorem existsUnique_iff_eq_singleFlag (c : ValueTuple G (fun _ => Bool) p) :
    (∃! z, c z = true) ↔ ∃ z₀, c = singleFlag p z₀ := by
  constructor
  · rintro ⟨z₀, hz₀, hu⟩
    refine ⟨z₀, funext fun z => ?_⟩
    by_cases h : z = z₀
    · subst h; simp [singleFlag, hz₀]
    · simp only [singleFlag, h, decide_false]
      exact Bool.eq_false_iff.mpr fun hz => h (hu z hz)
  · rintro ⟨z₀, rfl⟩
    exact ⟨z₀, by simp [singleFlag], fun z hz => by simpa [singleFlag] using hz⟩

theorem singleFlag_injective : Function.Injective (singleFlag p) := by
  intro z₁ z₂ h
  have := congrFun h z₁
  simpa [singleFlag] using this

variable (P : ∀ R, G.Production R → ℝ≥0∞) (γ : ∀ R, G.Production R → ℝ≥0)
  (u v : (Σ S : (G.mult R p).support, Fin (G.mult R p S)) → ℝ≥0∞)

/-- **The unmarked row summed over the flags**: against the product of `v` at the flagged
references and `u` at the others, the pointing row at an unmarked copy sums to `P(p|R)·Π_z u(z)`. -/
theorem tsum_pointingRow_false :
    ∑' c : ValueTuple G (fun _ => Bool) p,
        pointingRow G P γ false ⟨p, c⟩ * ∏ z, (if c z then v z else u z) =
      P R p * ∏ z, u z := by
  rw [tsum_eq_single (fun _ => false)]
  · simp [pointingRow]
  · intro c hc
    have : ¬ ∀ z, c z = false := fun h => hc (funext h)
    simp [pointingRow, this]

open Classical in
/-- **The marked row summed over the flags**: against the product of `v` at the flagged
references and `u` at the others, the pointing row at a marked copy sums to
`P(p|R)·(γ(p)·Π_z u(z) + Σ_{z₀} v(z₀)·Π_{z ≠ z₀} u(z))`: the node itself marked, or the mark
below exactly one reference. -/
theorem tsum_pointingRow_true :
    ∑' c : ValueTuple G (fun _ => Bool) p,
        pointingRow G P γ true ⟨p, c⟩ * ∏ z, (if c z then v z else u z) =
      P R p * (γ R p * ∏ z, u z + ∑ z₀, v z₀ * ∏ z ∈ Finset.univ.erase z₀, u z) := by
  have hpt : ∀ c : ValueTuple G (fun _ => Bool) p,
      pointingRow G P γ true ⟨p, c⟩ * ∏ z, (if c z then v z else u z) =
        (if c = fun _ => false then P R p * γ R p * ∏ z, u z else 0) +
          ∑ z₀, (if c = singleFlag p z₀ then P R p * (v z₀ * ∏ z ∈ Finset.univ.erase z₀, u z)
            else 0) := by
    intro c
    by_cases h0 : ∀ z, c z = false
    · have hc : c = fun _ => false := funext h0
      subst hc
      have hne : ∀ z₀, (fun _ => false) ≠ singleFlag p z₀ := fun z₀ h => by
        simpa [singleFlag] using (congrFun h z₀).symm
      simp [pointingRow, hne]
    · have hne0 : c ≠ fun _ => false := fun h => h0 fun z => by rw [h]
      by_cases h1 : ∃! z, c z = true
      · obtain ⟨z₀, rfl⟩ := (existsUnique_iff_eq_singleFlag p _).mp h1
        rw [Finset.sum_eq_single z₀ (fun z hz hzne => if_neg fun h =>
          hzne (singleFlag_injective p h).symm) (fun h => absurd (Finset.mem_univ _) h),
          if_pos rfl, if_neg hne0, zero_add]
        have hrow : pointingRow G P γ true ⟨p, singleFlag p z₀⟩ = P R p := by
          rw [pointingRow, if_neg h0, if_pos ⟨rfl, h1⟩]
        rw [hrow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z₀)]
        congr 2
        · simp [singleFlag]
        · refine Finset.prod_congr rfl fun z hz => ?_
          simp [singleFlag, (Finset.mem_erase.mp hz).1]
      · have hrow : pointingRow G P γ true ⟨p, c⟩ = 0 := by
          rw [pointingRow, if_neg h0, if_neg fun h => h1 h.2]
        have hne : ∀ z₀, c ≠ singleFlag p z₀ := fun z₀ h =>
          h1 ((existsUnique_iff_eq_singleFlag p c).mpr ⟨z₀, h⟩)
        simp [hrow, hne0, hne]
  rw [tsum_fintype, Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_add_distrib,
    Finset.sum_comm, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_add, Finset.mul_sum, ← mul_assoc]

end Flags

/-! ### Fibre masses and tree totals of the pointing table -/

open Classical in
/-- **The fibre masses of the pointing table**: a derivation `τ` of `G` has fibre mass `P(τ)` at
the unmarked flag and `P(τ)·Σ_{u∈τ} γ(p_u)` at the marked flag; any row function, any charge. -/
theorem fiberMass_pointingTable (P : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (s : V) {R : V} (τ : G.Derivation R) (b : Bool) :
    fiberMass s (pointingTable G P γ s) τ b =
      if b then G.derivMass P τ * τ.accumulatedCharge γ else G.derivMass P τ := by
  induction τ generalizing b with
  | @node R p ch ih =>
    set u : (Σ S : (G.mult R p).support, Fin (G.mult R p S)) → ℝ≥0∞ :=
      fun z => G.derivMass P (G.childrenEquiv p ch z)
    set v : (Σ S : (G.mult R p).support, Fin (G.mult R p S)) → ℝ≥0∞ :=
      fun z => G.derivMass P (G.childrenEquiv p ch z) *
        (G.childrenEquiv p ch z).accumulatedCharge γ
    have hc : ∀ c : ValueTuple G (fun _ => Bool) p,
        pointingTable G P γ s (some ⟨R, b⟩) (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R) *
          ∏ z, fiberMass s (pointingTable G P γ s) (G.childrenEquiv p ch z) (c z) =
        pointingRow G P γ b ⟨p, c⟩ * ∏ z, (if c z then v z else u z) := fun c =>
      congrArg _ (Finset.prod_congr rfl fun z _ => ih z.1.1 z.2 (c z))
    rw [fiberMass_node, tsum_congr hc, derivMass_node_eq_prod_ref]
    cases b with
    | false => exact tsum_pointingRow_false p P γ u v
    | true =>
      rw [tsum_pointingRow_true, Derivation.accumulatedCharge_node_eq_sum_ref, if_pos rfl,
        mul_assoc]
      congr 1
      rw [mul_add, mul_comm (∏ z, u z), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z₀ _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ z₀)]
      simp only [v, u]
      ring

/-- **The tree total at an unmarked copy** is the tree total of `P`:
`Z(⟨R, false⟩) = Σ_τ P(τ) = q_P(R)`; any row function, any charge. -/
theorem extinctionVector_pointingTable_false (P : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (s R : V) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G P γ s)
        (some ⟨R, false⟩) = G.extinctionVector P R := by
  rw [extinctionVector_rootedCopy_some, ← tsum_derivMass]
  exact tsum_congr fun τ => fiberMass_pointingTable P γ s τ false

/-- **The tree total at a marked copy** is the charge-pointed mass:
`Z(⟨R, true⟩) = Σ_τ P(τ)·Σ_{u∈τ} γ(p_u)`, over the finite derivations from `R`; any row function,
any charge. -/
theorem extinctionVector_pointingTable_true (P : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (s R : V) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G P γ s)
        (some ⟨R, true⟩) = ∑' τ : G.Derivation R, G.derivMass P τ * τ.accumulatedCharge γ := by
  rw [extinctionVector_rootedCopy_some]
  exact tsum_congr fun τ => fiberMass_pointingTable P γ s τ true

/-- **The tree total at the fresh start** is the tree total at the marked copy of the start. -/
theorem extinctionVector_pointingTable_none (P : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (s : V) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G P γ s) none =
      (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G P γ s)
        (some ⟨s, true⟩) := by
  rw [(isWeightTableOn_pointingTable P γ s).extinctionVector_none, tsum_bool]
  simp

/-- **The named law of the pointing table leaves the fresh start for the marked copy of the start**
with probability one, where the tree totals are finite and nonzero. -/
theorem namedLaw_rows_pointingTable_none (P : ∀ R, G.Production R → ℝ≥0∞)
    (γ : ∀ R, G.Production R → ℝ≥0) (s : V)
    (h0 : ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G P γ s) x ≠ 0)
    (htop : ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G P γ s) x ≠ ⊤)
    (b : Bool) :
    ((rootedCopy G (fun _ => Bool) s).namedLaw (pointingTable G P γ s) h0 htop).rows none
        (ULift.up b) = if b then 1 else 0 := by
  rw [namedLaw_rows, extinctionDualRows_apply, rootedCopy_mult_none,
    Finsupp.prod_single_index (by rw [pow_zero]), pow_one, extinctionVector_pointingTable_none]
  cases b with
  | false =>
    change (0 : ℝ≥0∞) * _ / _ = 0
    rw [zero_mul, ENNReal.zero_div]
  | true =>
    change (1 : ℝ≥0∞) * _ / _ = 1
    rw [one_mul, ENNReal.div_self (h0 _) (htop _)]

/-! ### At a law that finishes: the expected charge, the named law, the root row -/

/-- **The tree total at a marked copy is the expected charge** `y(R) = Γ̄^γ_Q(R)` where the law `Q`
finishes from `R`. -/
theorem extinctionVector_pointingTable_true_eq (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (s : V) {R : V} (hR : G.extinctionVector Q.rows R = 1) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s)
        (some ⟨R, true⟩) = G.expectedCharge γ Q.rows R := by
  rw [extinctionVector_pointingTable_true]
  exact tsum_derivMass_mul_accumulatedCharge_eq γ Q hR

/-- At a finishing law the tree totals are `1` at the unmarked copies and the expected charge at
the marked copies. -/
theorem extinctionVector_pointingTable_some (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (s : V) (hfin : G.IsFinishing Q.rows) (x : Σ _ : V, Bool) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) (some x) =
      if x.2 then G.expectedCharge γ Q.rows x.1 else 1 := by
  obtain ⟨R, b⟩ := x
  cases b with
  | false => rw [extinctionVector_pointingTable_false, hfin]; rfl
  | true => exact extinctionVector_pointingTable_true_eq γ Q s (congrFun hfin R)

/-- **The tree totals of the pointing table are positive** at a charge positive on every
production and a finishing law. -/
theorem extinctionVector_pointingTable_ne_zero {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) (s : V) (hfin : G.IsFinishing Q.rows) :
    ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ≠ 0 := by
  have hsome : ∀ x : Σ _ : V, Bool,
      (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) (some x) ≠ 0 :=
    fun x => by
      rw [extinctionVector_pointingTable_some γ Q s hfin]
      split_ifs
      · exact (expectedCharge_pos hγ Q x.1).ne'
      · exact one_ne_zero
  intro x
  cases x with
  | none => rw [extinctionVector_pointingTable_none]; exact hsome _
  | some x => exact hsome x

/-- **The tree totals of the pointing table are finite** at a finishing law of finite expected
charge. -/
theorem extinctionVector_pointingTable_ne_top {γ : ∀ R, G.Production R → ℝ≥0} (Q : G.ProperLaw)
    (s : V) (hfin : G.IsFinishing Q.rows) (hy : G.HasFiniteExpectedCharge γ Q.rows) :
    ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ≠ ⊤ := by
  have hsome : ∀ x : Σ _ : V, Bool,
      (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) (some x) ≠ ⊤ :=
    fun x => by
      rw [extinctionVector_pointingTable_some γ Q s hfin]
      split_ifs
      · exact hy x.1
      · exact ENNReal.one_ne_top
  intro x
  cases x with
  | none => rw [extinctionVector_pointingTable_none]; exact hsome _
  | some x => exact hsome x

open Classical in
/-- **The named law of the pointing table is the charge-pointed law normalised by its total**: at a
finishing law `Q`, the derivations from the marked copy `⟨R, true⟩` that forget to `τ` carry, under
the named law of the pointing table, the mass `Q(τ)·Σ_{u∈τ} γ(p_u) / y(R)`, `y = Γ̄^γ_Q`. Here the
tree totals are finite and nonzero. -/
theorem tsum_fiber_namedLaw_pointingTable (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (s : V) (hfin : G.IsFinishing Q.rows)
    (h0 : ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ≠ 0)
    (htop : ∀ x,
      (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ≠ ⊤)
    {R : V} (τ : G.Derivation R) :
    ∑' τ' : (rootedCopy G (fun _ => Bool) s).Derivation (some ⟨R, true⟩),
        (if forget s τ' = τ then (rootedCopy G (fun _ => Bool) s).derivMass
          ((rootedCopy G (fun _ => Bool) s).namedLaw (pointingTable G Q.rows γ s) h0 htop).rows τ'
          else 0) =
      G.derivMass Q.rows τ * τ.accumulatedCharge γ / G.expectedCharge γ Q.rows R := by
  have hdiv : ∀ τ' : (rootedCopy G (fun _ => Bool) s).Derivation (some ⟨R, true⟩),
      (if forget s τ' = τ then (rootedCopy G (fun _ => Bool) s).derivMass
        ((rootedCopy G (fun _ => Bool) s).namedLaw (pointingTable G Q.rows γ s) h0 htop).rows τ'
        else 0) =
      (if forget s τ' = τ then (rootedCopy G (fun _ => Bool) s).derivMass
        (pointingTable G Q.rows γ s) τ' else 0) *
        ((rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s)
          (some ⟨R, true⟩))⁻¹ := by
    intro τ'
    rw [namedLaw_rows, derivMass_extinctionDualRows _ h0 htop, div_eq_mul_inv]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [tsum_congr hdiv, ENNReal.tsum_mul_right, tsum_fiber_eq_fiberMass,
    fiberMass_pointingTable, if_pos rfl, ← div_eq_mul_inv,
    extinctionVector_pointingTable_true_eq γ Q s (congrFun hfin R)]

/-- **The root mass of the pointing table at `p`**: at a finishing law `Q`, the replicated
productions of base `p` at the marked copy `⟨R, true⟩`, each weighted by the tree totals of its
children, carry `Q(p|R)·(γ(p) + Σ_S c_p(S)·y(S)) = Q(p|R)·Γ̄^γ_Q(p)`, `y = Γ̄^γ_Q`. -/
theorem tsum_pointingTable_mul_prod (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (s : V) (hfin : G.IsFinishing Q.rows) {R : V} (p : G.Production R) :
    ∑' c : ValueTuple G (fun _ => Bool) p,
        pointingTable G Q.rows γ s (some ⟨R, true⟩)
            (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R) *
          ((rootedCopy G (fun _ => Bool) s).mult (some ⟨R, true⟩)
              (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R)).prod (fun x k =>
            (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ^ k) =
      Q.rows R p * G.prodChargeAtExpected γ Q.rows R p := by
  set y := G.expectedCharge γ Q.rows
  have hZ := extinctionVector_pointingTable_some γ Q s hfin
  have hterm : ∀ c : ValueTuple G (fun _ => Bool) p,
      pointingTable G Q.rows γ s (some ⟨R, true⟩)
          (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R) *
        ((rootedCopy G (fun _ => Bool) s).mult (some ⟨R, true⟩)
            (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R)).prod (fun x k =>
          (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ^ k) =
        pointingRow G Q.rows γ true ⟨p, c⟩ * ∏ z, (if c z then y z.1.1 else 1) := by
    intro c
    rw [rootedCopy_mult_some, copyMult_prod]
    exact congrArg _ (Finset.prod_congr rfl fun z _ => hZ ⟨z.1.1, c z⟩)
  rw [tsum_congr hterm, tsum_pointingRow_true]
  simp only [Finset.prod_const_one, mul_one]
  rw [prodChargeAtExpected, prodCharge, ← sum_ref p y]

/-- **The root row of the named law of the pointing table is the exact read-off**: at a finishing
law `Q`, the named law of the pointing table chooses at the marked copy `⟨R, true⟩` a replicated
production of base `p` with total probability `Q(p|R)·(γ(p) + Σ_S c_p(S)·y(S))/y(R)`, the exact
read-off of `Q`. Here the tree totals are finite and nonzero. -/
theorem tsum_namedLaw_rows_pointingTable (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (s : V) (hfin : G.IsFinishing Q.rows)
    (h0 : ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ≠ 0)
    (htop : ∀ x,
      (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) x ≠ ⊤)
    {R : V} (p : G.Production R) :
    ∑' c : ValueTuple G (fun _ => Bool) p,
        ((rootedCopy G (fun _ => Bool) s).namedLaw (pointingTable G Q.rows γ s) h0 htop).rows
          (some ⟨R, true⟩) (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R) =
      G.chartInv γ Q R p := by
  simp only [namedLaw_rows, extinctionDualRows_apply, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_pointingTable_mul_prod γ Q s hfin p,
    extinctionVector_pointingTable_true_eq γ Q s (congrFun hfin R), chartInv_apply,
    div_eq_mul_inv]
  rfl

/-! ### Pointing through the labelled-copy door: the exact spine -/

open Classical in
/-- **The pointing table at a profile**: on a productive skeleton with a charge floor, at a share
profile `sp` with output `P = P_sp` and `y = Γ̄^γ_P`, the pointing table of `P` has tree total from
the fresh start `Σ_τ P(τ)·Σ_{u∈τ} γ(p_u) = y(s)`; its tree totals are finite and positive at every
rule, so its named law exists; that named law gives the derivations from `⟨s, true⟩` forgetting to
`τ` the charge-pointed mass of `τ` normalised by `y(s)`; and its root row at `⟨s, true⟩`, summed
over the flags, is the read-off `rtr(sp)`. -/
theorem pointingTable_theory (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (s : V) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G (G.chart γ m) γ s) none =
        ∑' τ : G.Derivation s, G.derivMass (G.chart γ m) τ * τ.accumulatedCharge γ ∧
      ∑' τ : G.Derivation s, G.derivMass (G.chart γ m) τ * τ.accumulatedCharge γ =
        G.expectedCharge γ (G.chart γ m) s ∧
      ∃ (h0 : ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.chart γ m) γ s) x ≠ 0)
        (htop : ∀ x, (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.chart γ m) γ s) x ≠ ⊤),
        (∀ τ : G.Derivation s,
          ∑' τ' : (rootedCopy G (fun _ => Bool) s).Derivation (some ⟨s, true⟩),
            (if forget s τ' = τ then (rootedCopy G (fun _ => Bool) s).derivMass
              ((rootedCopy G (fun _ => Bool) s).namedLaw
                (pointingTable G (G.chart γ m) γ s) h0 htop).rows τ' else 0) =
            G.derivMass (G.chart γ m) τ * τ.accumulatedCharge γ /
              G.expectedCharge γ (G.chart γ m) s) ∧
        ∀ p : G.Production s,
          ∑' c : ValueTuple G (fun _ => Bool) p,
            ((rootedCopy G (fun _ => Bool) s).namedLaw
              (pointingTable G (G.chart γ m) γ s) h0 htop).rows
                (some ⟨s, true⟩) (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) s) =
            G.readOffPricedLaw γ m s p := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hms : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm.2 R).le
  have hfin : G.IsFinishing hx.pricedLaw.rows :=
    isFinishing_of_hasFiniteExpectedSize hx.pricedLaw
      (hx.hasFiniteExpectedSize_pricingOutput hms hfl)
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hy := hx.hasFiniteExpectedCharge_pricingOutput hms
  have hrtr : G.readOffPricedLaw γ m = G.chartInv γ hx.pricedLaw :=
    readOffPricedLaw_eq_chartInv (Q := hx.pricedLaw) rfl
  refine ⟨(extinctionVector_pointingTable_none _ γ s).trans
      (extinctionVector_pointingTable_true _ γ s s),
    tsum_derivMass_mul_accumulatedCharge_eq γ hx.pricedLaw (congrFun hfin s),
    extinctionVector_pointingTable_ne_zero hγ hx.pricedLaw s hfin,
    extinctionVector_pointingTable_ne_top hx.pricedLaw s hfin hy,
    fun τ => tsum_fiber_namedLaw_pointingTable γ hx.pricedLaw s hfin _ _ τ, fun p => ?_⟩
  rw [hrtr]
  exact tsum_namedLaw_rows_pointingTable γ hx.pricedLaw s hfin _ _ p

/-- **The spine is the pointing table divided by the solved charge**: at a solved charge `x` of a
closed share profile, with output `P = P_x` finishing from `s`, the tree total of the pointing
table at the marked copy of `s` misses `x(s)` by exactly the harmonic part, `Z + 𝔥(s) = x(s)`;
divided by `x(s)` it is the spine's stopping mass `Σ_R Σ_k 𝔎^k(s, R)·d(R)/x(R)`; and that ratio
plus the escape probability `𝔥(s)/x(s)` is one. -/
theorem pointingTable_spine {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) (s : V)
    (hs : G.extinctionVector (G.pricingOutput γ m x) s = 1) :
    (rootedCopy G (fun _ => Bool) s).extinctionVector
        (pointingTable G (G.pricingOutput γ m x) γ s) (some ⟨s, true⟩) +
        G.harmonicPart γ m x s = x s ∧
      (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.pricingOutput γ m x) γ s) (some ⟨s, true⟩) / x s =
        ∑' R, (G.spineKernel γ m x).green s R * G.spineKilling γ m x R ∧
      (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.pricingOutput γ m x) γ s) (some ⟨s, true⟩) / x s +
        G.escapeProbability γ m x s = 1 := by
  have hZ : (rootedCopy G (fun _ => Bool) s).extinctionVector
      (pointingTable G (G.pricingOutput γ m x) γ s) (some ⟨s, true⟩) =
      G.expectedCharge γ (G.pricingOutput γ m x) s :=
    extinctionVector_pointingTable_true_eq γ hx.pricedLaw s hs
  rw [hZ]
  exact ⟨congrFun (hx.expectedCharge_add_harmonicPart hm) s,
    (hx.tsum_green_spineKernel_mul_spineKilling s).symm,
    hx.expectedCharge_div_add_escapeProbability hm s⟩

/-- **The root masses of the pointing table divided by the solved charge are the spine's**: at a
solved charge `x` with a finishing output `P = P_x`, the mass of the replicated productions of
base `p` at the marked copy `⟨R, true⟩`, weighted by their children's tree totals and divided by
`x(R)`, is the probability that the spine at `R` applies `p` and then stops. -/
theorem tsum_pointingTable_mul_prod_div {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (s : V)
    (hfin : G.IsFinishing (G.pricingOutput γ m x)) {R : V} (p : G.Production R) :
    (∑' c : ValueTuple G (fun _ => Bool) p,
        pointingTable G (G.pricingOutput γ m x) γ s (some ⟨R, true⟩)
            (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R) *
          ((rootedCopy G (fun _ => Bool) s).mult (some ⟨R, true⟩)
              (⟨p, c⟩ : ReplicatedProduction G (fun _ => Bool) R)).prod (fun y k =>
            (rootedCopy G (fun _ => Bool) s).extinctionVector
              (pointingTable G (G.pricingOutput γ m x) γ s) y ^ k)) / x R =
      m R p * ((γ R p : ℝ≥0∞) / G.prodCharge γ x p) +
        ∑ S ∈ (G.mult R p).support, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) *
          ∑' T, (G.spineKernel γ m x).green S T * G.spineKilling γ m x T := by
  rw [spine_applies_then_stops hx p]
  exact congrArg (· / x R) (tsum_pointingTable_mul_prod γ hx.pricedLaw s hfin p)

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
