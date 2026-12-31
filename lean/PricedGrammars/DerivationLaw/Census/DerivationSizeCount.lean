/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
public import PricedGrammars.Skeleton.NodeCountFiberFinite

/-!
# Counting the derivations of a bounded size

The census of a start rule at size `n` is a count and nothing else: at grade zero every
derivation contributes the weight one, so the stratum sum is the number of derivations that
apply exactly `n` productions. This file makes that reading explicit, introduces the
cumulative count — the derivations that apply *at most* `n` productions — and proves the one
structural estimate every later bound is assembled from: a derivation is its root production
together with the derivations hung at that production's reference occurrences, so the
cumulative count at a rule is at most the number of its productions times the product of the
cumulative counts at its references.

## Main definitions

* `DerivationSizeCount.sizeCount` — the number of complete derivations of a rule that apply at
  most `n` productions.
* `DerivationSizeCount.exactCount` — the number that apply exactly `n` productions.
* `DerivationSizeCount.Code`, `DerivationSizeCount.decode` — a root production together with a
  bounded derivation at each of its reference occurrences, and the derivation it describes.

## Main results

* `DerivationSizeCount.census_eq_exactCount` — the census at size `n` is the number of
  derivations of that exact size, as an extended nonnegative real.
* `DerivationSizeCount.exactCount_le_sizeCount`,
  `DerivationSizeCount.census_le_sizeCount` — hence the census is at most the cumulative count.
* `DerivationSizeCount.sizeCount_mono` — the cumulative count is monotone in the size budget.
* `DerivationSizeCount.sizeCount_zero` — no derivation applies no
  production, so the count at budget zero is zero.
* `DerivationSizeCount.sizeCount_le_offspringBound` — **the root estimate**: with a bound `B` on
  the cumulative count at every reference of every production, and `1 ≤ B`, the cumulative
  count is at most the out-degree times `B` raised to the largest total number of references.
* `DerivationSizeCount.subset_union_range_decode` — the root split: where a given set holds the
  derivations whose root production lies outside a named set of productions, every other derivation
  within the budget is decoded from codes over that set.
* `Skeleton.tsum_eq_tsum_nodeCount_fiber` — summing over the derivations from `s` is
  summing, size by size, over the derivations of each size.

## Modeling decisions

* **The count is a `Nat.card`.** Each cumulative class is finite — a bound on the size of a
  derivation bounds the type — so the natural-number cardinality involves no junk value.
* **Derivations are read through a decoder, never destructured in a definition.** The estimates
  are proved by exhibiting every derivation of a bounded size as the value of an explicit map
  out of a finite type of codes: a root production together with a family of bounded
  derivations at its reference occurrences. Nothing about the shape of a derivation is
  defined by recursion here.
* **The number of references is the crude global one.** The estimate is stated with the out-degree
  of the rule and the largest total number of references of the whole skeleton, not with the number
  of references of each production, because the induction that consumes it runs over rules of many
  kinds.

## Scope

* No lower bound on the count is proved here: the estimate is one-sided.
* Nothing is claimed about how the count grows with the size budget. The estimate is a single
  structural step; turning it into a rate needs the structure of the dependency graph, which
  this file does not read.
* The estimate is not sharp. The product over reference occurrences is padded up to the largest
  total number of references of the skeleton.

## Tags

skeleton, complete derivation, census, total progeny, counting, cardinality
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationSizeCount

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **cumulative count**: the number of complete derivations of `R` that apply at most `n`
productions. -/
noncomputable def sizeCount (G : Skeleton V) (R : V) (n : ℕ) : ℕ :=
  Nat.card {τ : G.Derivation R // nodeCount τ ≤ n}

/-- The **exact count**: the number of complete derivations of `R` that apply exactly `n`
productions. -/
noncomputable def exactCount (G : Skeleton V) (R : V) (n : ℕ) : ℕ :=
  Nat.card {τ : G.Derivation R // nodeCount τ = n}

-- The derivations of a rule of a given size form a finite type: the fiber-finiteness
-- theorem, registered as an instance rather than restated.
attribute [instance] Skeleton.finite_fiber_nodeCount

/-- The derivations of a rule whose size lies in a finite set of sizes form a finite type. -/
instance instFiniteDerivMem (G : Skeleton V) (R : V) (s : Finset ℕ) :
    Finite {τ : G.Derivation R // nodeCount τ ∈ s} := by
  refine Finite.of_injective
    (fun τ : {τ : G.Derivation R // nodeCount τ ∈ s} =>
      (⟨τ.1, Finset.le_sup (f := id) τ.2⟩ : {τ : G.Derivation R // nodeCount τ ≤ s.sup id})) ?_
  intro a b hab
  exact Subtype.ext (by simpa using hab)

/-- **The census counts derivations.** At grade zero every derivation carries weight one, so
the stratum sum at size `n` is the number of derivations of that exact size. -/
theorem census_eq_exactCount (G : Skeleton V) (Q : G.ProdFun) (s : V) (n : ℕ) :
    G.census Q s n = (exactCount G s n : ℝ≥0∞) := by
  classical
  have hfin : Finite {τ : G.Derivation s // nodeCount τ = n} :=
    Skeleton.finite_fiber_nodeCount G n
  have := Fintype.ofFinite {τ : G.Derivation s // nodeCount τ = n}
  rw [G.census_eq Q s n, G.strataSum_eq Q s n 0,
    ← GradedCensusStratum.tsum_stratum (fun τ => ENNReal.ofReal (τ.prob Q) ^ (0 : ℝ)) n]
  simp [GradedCensusStratum.Stratum, tsum_fintype, exactCount, Nat.card_eq_fintype_card]

/-- The derivations of an exact size are among those within the budget. -/
theorem exactCount_le_sizeCount (G : Skeleton V) (R : V) (n : ℕ) :
    exactCount G R n ≤ sizeCount G R n := by
  refine Nat.card_le_card_of_injective
    (fun τ : {τ : G.Derivation R // nodeCount τ = n} => (⟨τ.1, τ.2.le⟩ :
      {τ : G.Derivation R // nodeCount τ ≤ n})) ?_
  intro a b hab
  exact Subtype.ext (by simpa using hab)

/-- The census at size `n` is at most the cumulative count at budget `n`. -/
theorem census_le_sizeCount (G : Skeleton V) (Q : G.ProdFun) (s : V) (n : ℕ) :
    G.census Q s n ≤ (sizeCount G s n : ℝ≥0∞) := by
  rw [census_eq_exactCount]
  exact_mod_cast Nat.cast_le.mpr (exactCount_le_sizeCount G s n)

/-- The cumulative count is monotone in the size budget. -/
theorem sizeCount_mono (G : Skeleton V) (R : V) {m n : ℕ} (h : m ≤ n) :
    sizeCount G R m ≤ sizeCount G R n := by
  refine Nat.card_le_card_of_injective
    (fun τ : {τ : G.Derivation R // nodeCount τ ≤ m} => (⟨τ.1, τ.2.trans h⟩ :
      {τ : G.Derivation R // nodeCount τ ≤ n})) ?_
  intro a b hab
  exact Subtype.ext (by simpa using hab)

/-- **No derivation applies no production on a skeleton.** -/
theorem sizeCount_zero (G : Skeleton V) (R : V) :
    sizeCount G R 0 = 0 := by
  rw [sizeCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun τ => ?_⟩
  obtain ⟨τ, hτ⟩ := τ
  cases τ with
  | node p ch => simp at hτ

/-- A derivation hung at a reference occurrence of the root production is smaller than the
whole derivation: the root itself is one more production. -/
theorem nodeCount_child_lt {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) (U : V) (i : Fin (G.mult R p U)) :
    nodeCount (ch U i) < nodeCount (Skeleton.Derivation.node p ch) := by
  classical
  rw [DerivationLaw.nodeCount_node]
  have : nodeCount (ch U i)
      ≤ ∑ c : Σ U : V, Fin (G.mult R p U), nodeCount (ch c.1 c.2) :=
    Finset.single_le_sum (f := fun c : Σ U : V, Fin (G.mult R p U) => nodeCount (ch c.1 c.2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨U, i⟩ : Σ U : V, Fin (G.mult R p U)))
  omega

/-! ### Codes -/

/-- A **code** for a derivation of `R` at the size budget `n` whose root production is drawn
from `E`: the root production, together with a derivation of size at most `n` at every
reference occurrence of it. -/
def Code (G : Skeleton V) (R : V) (n : ℕ) (E : Finset (G.Production R)) : Type _ :=
  Σ p : {p : G.Production R // p ∈ E},
    ∀ c : Σ U : V, Fin (G.mult R p.1 U), {τ : G.Derivation c.1 // nodeCount τ ≤ n}

/-- The derivation a code describes: apply the root production and hang the coded derivations
at its reference occurrences. -/
def decode (G : Skeleton V) (R : V) (n : ℕ) (E : Finset (G.Production R)) :
    Code G R n E → G.Derivation R :=
  fun x => Skeleton.Derivation.node x.1.1 fun U i => (x.2 ⟨U, i⟩).1

/-- The codes of a rule at a size budget over a finite set of root productions form a finite
type. -/
instance instFiniteCode (G : Skeleton V) (R : V) (n : ℕ) (E : Finset (G.Production R)) :
    Finite (Code G R n E) := by
  unfold Code
  infer_instance

/-- **A derivation with a coded root production is decoded.** -/
theorem mem_range_decode {R : V} {n : ℕ} {E : Finset (G.Production R)} {p : G.Production R} (hp : p
    ∈ E)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U)
    (hn : nodeCount (Skeleton.Derivation.node p ch) ≤ n) :
    Skeleton.Derivation.node p ch ∈ Set.range (decode G R n E) :=
  ⟨⟨⟨p, hp⟩, fun c => ⟨ch c.1 c.2, (nodeCount_child_lt p ch c.1 c.2).le.trans hn⟩⟩, rfl⟩

/-- **The codes over a set of root productions are few.** With `B` a bound on the cumulative count
at every reference of every coded production, where `1 ≤ B` the codes number at most the size of the
production set times `B` raised to the largest total number of references. -/
theorem card_code_le (G : Skeleton V) {R : V} {n B : ℕ} (E : Finset (G.Production R))
    (hB : 1 ≤ B) (h : ∀ p ∈ E, ∀ S : V, G.mult R p S ≠ 0 → sizeCount G S n ≤ B) :
    Nat.card (Code G R n E) ≤ E.card * B ^ G.maxMult := by
  classical
  have hstep : ∀ p : {p : G.Production R // p ∈ E},
      Nat.card (∀ c : Σ U : V, Fin (G.mult R p.1 U), {τ : G.Derivation c.1 // nodeCount τ ≤ n})
        ≤ B ^ G.maxMult := by
    intro p
    rw [Nat.card_pi]
    refine le_trans (Finset.prod_le_pow_card _ _ B ?_) (Nat.pow_le_pow_right hB ?_)
    · rintro ⟨U, i⟩ -
      exact h p.1 p.2 U (Fin.pos i).ne'
    · simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin]
      exact G.sum_mult_le_maxMult p.1
  calc Nat.card (Code G R n E) = ∑ p : {p : G.Production R // p ∈ E},
        Nat.card (∀ c : Σ U : V, Fin (G.mult R p.1 U),
          {τ : G.Derivation c.1 // nodeCount τ ≤ n}) := Nat.card_sigma
    _ ≤ ∑ _p : {p : G.Production R // p ∈ E}, B ^ G.maxMult := Finset.sum_le_sum fun p _ => hstep p
    _ = E.card * B ^ G.maxMult := by
        simp [Finset.sum_const, smul_eq_mul]

/-- With `B ≥ 1` a bound on the cumulative count at every reference of every coded production, the
derivations decoded from the codes number at most the size of the production set times `B` raised to
the largest total number of references. -/
theorem ncard_range_decode_le (G : Skeleton V) {R : V} {n B : ℕ} (E : Finset (G.Production R))
    (hB : 1 ≤ B) (h : ∀ p ∈ E, ∀ S : V, G.mult R p S ≠ 0 → sizeCount G S n ≤ B) :
    (Set.range (decode G R n E)).ncard ≤ E.card * B ^ G.maxMult := by
  refine le_trans ?_ (card_code_le G E hB h)
  rw [← Set.image_univ, ← Set.ncard_univ (Code G R n E)]
  exact Set.ncard_image_le Set.finite_univ

/-- **The root estimate.** With `B ≥ 1` a bound on the cumulative count at every reference of every
production of `R`, the cumulative count at `R` is at most its out-degree times `B` raised to the
largest total number of references. -/
theorem sizeCount_le_offspringBound (G : Skeleton V) {R : V} {n B : ℕ}
    (hB : 1 ≤ B) (h : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → sizeCount G S n ≤ B) :
    sizeCount G R n ≤ G.n R * B ^ G.maxMult := by
  have hsub : {τ : G.Derivation R | nodeCount τ ≤ n}
      ⊆ Set.range (decode G R n (Finset.univ : Finset (G.Production R))) := by
    rintro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ
    cases τ with
    | node p ch => exact mem_range_decode (Finset.mem_univ p) ch hτ
  calc sizeCount G R n ≤ (Set.range (decode G R n (Finset.univ : Finset (G.Production R)))).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ (Finset.univ : Finset (G.Production R)).card * B ^ G.maxMult :=
        ncard_range_decode_le G _ hB fun p _ => h p
    _ = G.n R * B ^ G.maxMult := by rw [Finset.card_univ]; rfl

/-- **The root split.** Where `A` holds every derivation of `R` within the budget whose root
production lies outside `E`, every derivation of `R` within the budget lies in `A` or is decoded
from a code over `E`. -/
theorem subset_union_range_decode {R : V} (n : ℕ) (E : Finset (G.Production R))
    (A : Set (G.Derivation R))
    (hA : ∀ p : G.Production R, p ∉ E → ∀ ch : ∀ U, Fin (G.mult R p U) → G.Derivation U,
        nodeCount (Skeleton.Derivation.node p ch) ≤ n →
          Skeleton.Derivation.node p ch ∈ A) :
    {τ : G.Derivation R | nodeCount τ ≤ n} ⊆ A ∪ Set.range (decode G R n E) := by
  rintro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ
  cases τ with
  | node p ch =>
      by_cases hp : p ∈ E
      · exact Or.inr (mem_range_decode hp ch hτ)
      · exact Or.inl (hA p hp ch hτ)

end DerivationSizeCount

open Filter ExpGrowth in
open DerivationSizeCount in
/-- The derivations of a rule whose size lies in a finite set of sizes number at most the total
of the exact counts at those sizes. -/
theorem DerivationDoubling.card_le_sum_exactCount {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (R : V) (s : Finset ℕ) :
    Nat.card {τ : G.Derivation R // PricedGrammars.DerivationLaw.nodeCount τ ∈ s} ≤
    ∑ m ∈ s, PricedGrammars.DerivationSizeCount.exactCount G R m := by
  classical
  have hsurj : Function.Surjective
      (fun x : (Σ m : s, {τ : G.Derivation R // nodeCount τ = (m : ℕ)}) =>
        (⟨x.2.1, by rw [x.2.2]; exact x.1.2⟩ : {τ : G.Derivation R // nodeCount τ ∈ s})) := by
    rintro ⟨τ, hτ⟩
    exact ⟨⟨⟨nodeCount τ, hτ⟩, ⟨τ, rfl⟩⟩, rfl⟩
  calc Nat.card {τ : G.Derivation R // nodeCount τ ∈ s}
      ≤ Nat.card (Σ m : s, {τ : G.Derivation R // nodeCount τ = (m : ℕ)}) :=
        Nat.card_le_card_of_surjective _ hsurj
    _ = ∑ m ∈ s, exactCount G R m := by
        rw [Nat.card_sigma]
        exact Finset.sum_coe_sort s (fun m => exactCount G R m)

open Filter ExpGrowth MeasureTheory in
open Condensation DerivationSizeCount in
/-- **Summing over derivations by size.** -/
theorem RigidDiscoveryExponent.tsum_of_nodeCount {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (R : V) (f : ℕ → ENNReal) : ∑' (τ :
    G.Derivation R), f (PricedGrammars.DerivationLaw.nodeCount τ) = ∑' (n : ℕ),
    (↑(PricedGrammars.DerivationSizeCount.exactCount G R n) : ENNReal) * f n := by
  classical
  have key : ∀ x : (Σ n : ℕ, {τ : G.Derivation R // nodeCount τ = n}),
      f (nodeCount ((Equiv.sigmaFiberEquiv (fun τ : G.Derivation R => nodeCount τ)) x))
        = f x.1 := by
    rintro ⟨n, τ, hτ⟩
    simp [Equiv.sigmaFiberEquiv, hτ]
  calc ∑' τ : G.Derivation R, f (nodeCount τ)
      = ∑' x : (Σ n : ℕ, {τ : G.Derivation R // nodeCount τ = n}),
          f (nodeCount ((Equiv.sigmaFiberEquiv (fun τ : G.Derivation R => nodeCount τ)) x)) :=
        ((Equiv.sigmaFiberEquiv (fun τ : G.Derivation R => nodeCount τ)).tsum_eq
          (fun τ => f (nodeCount τ))).symm
    _ = ∑' x : (Σ n : ℕ, {τ : G.Derivation R // nodeCount τ = n}), f x.1 := tsum_congr key
    _ = ∑' n : ℕ, ∑' _τ : {τ : G.Derivation R // nodeCount τ = n}, f n :=
        ENNReal.tsum_sigma (fun n _ => f n)
    _ = ∑' n : ℕ, (exactCount G R n : ℝ≥0∞) * f n := by
        refine tsum_congr fun n => ?_
        have := Fintype.ofFinite {τ : G.Derivation R // nodeCount τ = n}
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, exactCount,
          Nat.card_eq_fintype_card]

open Filter ExpGrowth MeasureTheory in
open Condensation DerivationSizeCount in
/-- The census growth rate is the exponential growth rate of the exact counts. -/
theorem CensusShapeTheory.censusGrowth_eq_expGrowthSup {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (Q : G.ProdFun) (s : V) : G.censusGrowth Q s =
    ExpGrowth.expGrowthSup fun n ↦ (↑(PricedGrammars.DerivationSizeCount.exactCount G s n)
    : ENNReal) := by
  rw [G.censusGrowth_eq Q s, G.pressure_eq Q s 0]
  refine congrArg _ (funext fun n => ?_)
  rw [← G.census_eq Q s n, census_eq_exactCount]

open MeasureTheory Filter Topology in
open scoped NNReal in
/-- Summing over derivations is summing, size by size, over the derivations of each size. -/
theorem Skeleton.tsum_eq_tsum_nodeCount_fiber {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (g : G.Derivation s → ENNReal) :
    ∑' (τ : G.Derivation s), g τ = ∑' (n : ℕ) (τ : G.Derivation s),
      if PricedGrammars.DerivationLaw.nodeCount τ = n then g τ
      else (0 : ENNReal) := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (DerivationLaw.nodeCount τ) fun n hn => if_neg (Ne.symm hn), if_pos rfl]

end PricedGrammars
