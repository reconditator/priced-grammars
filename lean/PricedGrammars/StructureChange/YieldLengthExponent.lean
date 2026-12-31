/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.StructureChange.YieldImages
public import PricedGrammars.Sweep.StageClock
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.LogExpansion
import PricedGrammars.Classical.Probability.ImageLawDiscovery
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.ImageDiscovery
import PricedGrammars.StructureChange.PairLabelSynchronizer

/-!
# The string exponent at drawn proper rows: a yield fixed by its length, and few parses to a word

A body assignment reads off each complete derivation its ordered yield, a word of tokens. Every body
has a bounded number of positions and every reference occurs once in its body, so the yield of a
derivation has at most a fixed number of tokens per node. The size of a derivation of proper drawn
rows has an exponential moment; so has the length of its yield. When the yield is a fixed function
of its length — always so over a one-token alphabet — the yield law reads a statistic with a
geometric tail, and its powered sums are finite at every positive order: the string exponent (the
exponent of the image law of the yield map) is `0`.

At the other end, when the number of parses of a word grows slower than every exponential of its
length, for instance polynomially, merging the derivations with one yield costs nothing: the string
exponent is the discovery exponent, and the limit statements of discovery hold for words.

## Main definitions

* `PricedGrammars.Skeleton.BodyAssignment.bodyLengthBound` — the total number of positions of all
  bodies.

## Main results

* `PricedGrammars.Skeleton.Body.length_fill_add_card` — a filled body has as many tokens as its body
  plus the lengths of the words at its references.
* `PricedGrammars.Skeleton.Body.length_fill_le` — a filled body has at most its number of
  positions plus the lengths of the words at its references.
* `PricedGrammars.Skeleton.BodyAssignment.length_yield_le` — the yield has at most
  `bodyLengthBound` tokens per node of the derivation.
* `PricedGrammars.Skeleton.BodyAssignment.lawExponent_map_yield_eq_zero_of_length` — on a
  skeleton, at drawn proper rows, if the yield is a fixed function of its length
  then the image law of the yield map has exponent `0`.
* `PricedGrammars.Skeleton.BodyAssignment.lawExponent_map_yield_eq_zero_of_unit` — over the token
  type `Unit` (one token) the image law of the yield map has exponent `0`, at every body
  assignment.
* `PricedGrammars.Skeleton.BodyAssignment.discovery_map_yield_of_subexponential_parses` — at drawn
  proper rows, if for every `ε > 0` some `C` bounds the number of parses of positive probability of
  every word `w` by `C e^{ε |w|}`, then the string exponent is the discovery exponent, and on a
  productive skeleton with countably many tokens the counting exponent of the string law and the
  almost sure exponent of the number of distinct words are the discovery exponent too;
  `PricedGrammars.Skeleton.BodyAssignment.discovery_map_yield_of_polynomial_parseCount` — the same
  when every word has at most `C (|w| + 1)^d` parses.

## Modeling decisions

* **Bodies and yields** are `Skeleton.Body`, `Skeleton.BodyAssignment` and
  `Skeleton.BodyAssignment.yield`. Each child
  reference occurs once in its body (`Skeleton.Body.nodup_refs`).
* **The bound** `bodyLengthBound` is the sum of the numbers of positions of all bodies, a crude
  but uniform bound on each body's length.
* **The yield law** is the image `(G.derivationMeasure Q hQp s).map β.yield` on `List T`, which
  carries whatever measurable structure with measurable singletons the caller supplies (Mathlib
  puts none on lists).
* **The size tail** is the exponential moment of the node count of a derivation of proper drawn
  rows, `Skeleton.exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows`.

## Scope

* Two cases are covered: a yield determined by its length, and words with few parses. Between them
  only the general bound of the string exponent by the discovery exponent is available
  (`PricedGrammars.ImageDiscovery.lawExponent_map_le_discoveryExponent`).
* The statements assume drawn, proper rows.

## Tags

yield, body, string exponent, exponential moment, one-token alphabet
-/
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {T : Type*}

namespace Body

variable {R : V} {p : G.Production R}

/-- **The length of a filled body**, with one position counted for each reference: it is the number
of tokens of the body plus the lengths of the words standing at its references. -/
theorem length_fill_add_card (b : G.Body T p) (f : ∀ S, Fin (G.mult R p S) → List T) :
    (b.fill f).length + Fintype.card (Σ S : V, Fin (G.mult R p S)) =
      b.items.length + ∑ x : (Σ S : V, Fin (G.mult R p S)), (f x.1 x.2).length := by
  classical
  have key : ∀ l : List (G.BodyItem T p),
      (l.flatMap (BodyItem.fill f)).length + (l.filterMap BodyItem.ref?).length =
        l.length + ((l.filterMap BodyItem.ref?).map fun x => (f x.1 x.2).length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      cases i with
      | token a =>
        simp only [List.flatMap_cons, List.length_append, BodyItem.fill, List.length_cons,
          List.length_nil, List.filterMap_cons, BodyItem.ref?]
        omega
      | ref x =>
        simp only [List.flatMap_cons, List.length_append, BodyItem.fill, List.length_cons,
          List.filterMap_cons, BodyItem.ref?, List.map_cons, List.sum_cons]
        omega
  have huniv : (b.items.filterMap BodyItem.ref?).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (b.mem_refs x)
  have h := key b.items
  rwa [← List.sum_toFinset _ b.nodup_refs, ← List.toFinset_card_of_nodup b.nodup_refs, huniv,
    Finset.card_univ] at h

/-- **The length of a filled body** is at most its number of positions plus the lengths of the
words standing at its references, each reference counted once. -/
theorem length_fill_le (b : G.Body T p) (f : ∀ S, Fin (G.mult R p S) → List T) :
    (b.fill f).length ≤
      b.items.length + ∑ x : (Σ S : V, Fin (G.mult R p S)), (f x.1 x.2).length :=
  (Nat.le_add_right _ _).trans_eq (b.length_fill_add_card f)

end Body

namespace BodyAssignment

/-- **The body length bound** of a body assignment: the total number of positions of all bodies,
an upper bound on the number of positions of each body. -/
noncomputable def bodyLengthBound (β : G.BodyAssignment T) : ℕ :=
  ∑ R, ∑ p : G.Production R, (β.body p).items.length

/-- Every body has at most `bodyLengthBound` positions. -/
theorem length_items_le_bodyLengthBound (β : G.BodyAssignment T) {R : V} (p : G.Production R) :
    (β.body p).items.length ≤ β.bodyLengthBound := by
  classical
  calc (β.body p).items.length ≤ ∑ q : G.Production R, (β.body q).items.length :=
        Finset.single_le_sum (f := fun q => (β.body q).items.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    _ ≤ β.bodyLengthBound :=
        Finset.single_le_sum (f := fun R => ∑ q : G.Production R, (β.body q).items.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ R)

/-- **The yield is at most linear in the size**: a yield has at most `bodyLengthBound` tokens per
node of its derivation. -/
theorem length_yield_le (β : G.BodyAssignment T) {R : V} (τ : G.Derivation R) :
    (β.yield τ).length ≤ β.bodyLengthBound * DerivationLaw.nodeCount τ := by
  induction τ with
  | node p ch ih =>
    rw [β.yield_node, DerivationLaw.nodeCount_node, mul_add, mul_one, Finset.mul_sum]
    refine ((β.body p).length_fill_le _).trans (Nat.add_le_add
      (β.length_items_le_bodyLengthBound p) (Finset.sum_le_sum fun x _ => ih x.1 x.2))

variable [DecidableEq V] {Q : G.ProdFun}

/-- **A yield determined by its length has string exponent zero**: at every priced law from `s`,
if the yield of a derivation is a fixed function of the yield's length, then the image law of the
yield map has exponent `0`. -/
theorem lawExponent_map_yield_eq_zero_of_length
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    [MeasurableSpace (List T)] [MeasurableSingletonClass (List T)] (β : G.BodyAssignment T)
    (F : ℕ → List T) (hF : ∀ τ : G.Derivation s, β.yield τ = F (β.yield τ).length) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) = 0 := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  obtain ⟨t, ht, hmom⟩ := exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows hQ hQp
  set c : ℝ := β.bodyLengthBound + 1 with hc
  have hc0 : 0 < c := by positivity
  have hyield : β.yield (R := s) = F ∘ fun τ => (β.yield τ).length := funext hF
  rw [hyield]
  refine Occupancy.lawExponent_map_comp_eq_zero_of_lintegral_exp _ _ F (div_pos ht hc0)
    (ne_top_of_le_ne_top (hmom s) (lintegral_mono fun τ => ?_))
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hlen : ((β.yield τ).length : ℝ) ≤ c * DerivationLaw.nodeCount τ := by
    have h1 : ((β.yield τ).length : ℝ) ≤ β.bodyLengthBound * DerivationLaw.nodeCount τ := by
      exact_mod_cast β.length_yield_le τ
    have h2 : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
  nlinarith

/-- **Over a one-token alphabet every string exponent is zero**: at every priced law from `s` and
every body assignment over the token type `Unit`, the image law of the yield map has exponent
`0`. -/
theorem lawExponent_map_yield_eq_zero_of_unit
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    [MeasurableSpace (List Unit)] [MeasurableSingletonClass (List Unit)]
    (β : G.BodyAssignment Unit) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) = 0 :=
  lawExponent_map_yield_eq_zero_of_length hQ hQp s β (fun n => List.replicate n ())
    fun _ => List.length_injective (List.length_replicate ..).symm

end BodyAssignment

end PricedGrammars.Skeleton

namespace PricedGrammars.Skeleton.BodyAssignment

/-! ### Few parses to a word -/

open DerivationLaw Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} {T : Type*}
  [MeasurableSpace (List T)] [MeasurableSingletonClass (List T)]

/-- **Discovery of words at subexponential ambiguity**: if for every `ε > 0` there is a constant `C`
such that every word `w` has at most `C e^{ε |w|}` parses of positive probability from `s`, then the
exponent of the string law from `s` is the discovery exponent `β*`; and on a productive skeleton
with countably many tokens the counting exponent of the string law tends to `β*` and, almost surely
along independent draws from the string law, so does the exponent of the number of distinct words.
Here `Q` is proper drawn rows. -/
theorem discovery_map_yield_of_subexponential_parses
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (β : G.BodyAssignment T)
    (hcard : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ w,
      ((β.stringObs s w ∩ {τ | 0 < τ.prob Q}).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * Real.exp (ε * w.length))) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) =
      G.discoveryExponent Q s ∧
    (G.Productive → Countable T →
      Tendsto (fun x : ℝ => Real.log (StageClock.lawCountingFunction
          ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi
          (fun _ : ℕ => (G.derivationMeasure Q hQp s).map (β.yield (R := s))),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  have key := ImageDiscovery.discovery_map_of_subexponential_nodeCount hQ hQp s (β.yield (R := s))
    fun ε hε => ?_
  · exact ⟨key.1, fun hprod _ => key.2 hprod inferInstance⟩
  set c : ℝ := β.bodyLengthBound + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨C, hC⟩ := hcard (ε / c) (by positivity)
  refine ⟨max C 0, fun n w => ?_⟩
  by_cases hw : ∃ τ : G.Derivation s, β.yield τ = w ∧ nodeCount τ = n
  · obtain ⟨τ, hτ, hn⟩ := hw
    have hsub : {τ : G.Derivation s | β.yield τ = w ∧ nodeCount τ = n ∧ 0 < τ.prob Q} ⊆
        β.stringObs s w ∩ {τ | 0 < τ.prob Q} := fun σ hσ => ⟨hσ.1, hσ.2.2⟩
    refine (ENat.toENNReal_mono (Set.encard_le_encard hsub)).trans ((hC w).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have hlen : (w.length : ℝ) ≤ c * n := by
      have h1 : ((β.yield τ).length : ℝ) ≤ β.bodyLengthBound * nodeCount τ := by
        exact_mod_cast β.length_yield_le τ
      rw [hτ, hn] at h1
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rw [hc]
      linarith
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_max_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    nlinarith
  · have : {τ : G.Derivation s | β.yield τ = w ∧ nodeCount τ = n ∧ 0 < τ.prob Q} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ hτ => hw ⟨τ, hτ.1, hτ.2.1⟩
    rw [this]
    simp

/-- **Discovery of words at polynomial ambiguity**: if, for some natural numbers `C` and `d`, every
word `w` has at most `C (|w| + 1)^d` parses from `s`, then the exponent of the string law from `s`
is the discovery exponent `β*`; and on a productive skeleton with countably many tokens the counting
exponent of the string law tends to `β*` and, almost surely along independent draws from the string
law, so does the exponent of the number of distinct words. Here `Q` is proper drawn rows; no bound
of the size of a derivation by the length of its word is asked. -/
theorem discovery_map_yield_of_polynomial_parseCount
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (β : G.BodyAssignment T)
    (C d : ℕ) (hcard : ∀ w, β.parseCount s w ≤ ((C * (w.length + 1) ^ d : ℕ) : ℕ∞)) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) =
      G.discoveryExponent Q s ∧
    (G.Productive → Countable T →
      Tendsto (fun x : ℝ => Real.log (StageClock.lawCountingFunction
          ((G.derivationMeasure Q hQp s).map (β.yield (R := s))) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi
          (fun _ : ℕ => (G.derivationMeasure Q hQp s).map (β.yield (R := s))),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  refine discovery_map_yield_of_subexponential_parses hQ hQp s β fun ε hε => ?_
  refine ⟨C * (d.factorial / ε ^ d * Real.exp ε), fun w => (ENat.toENNReal_mono
    ((Set.encard_le_encard Set.inter_subset_left).trans (hcard w))).trans ?_⟩
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (Real.add_one_pow_le_exp (Nat.cast_nonneg w.length) hε d)
    (Nat.cast_nonneg C)).trans_eq (mul_assoc _ _ _).symm

end PricedGrammars.Skeleton.BodyAssignment
