/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FragmentLiftDivergence
import PricedGrammars.Classical.InformationTheory.FiberDivergenceSandwich
import PricedGrammars.Countable.FragmentLiftCount

/-!
# The expanded law of a lift against the base law, sandwiched at countably many blocks

A derivation of a fragment skeleton expands onto a derivation of `G`
(`CountableSkeleton.fragmentExpand`), and over a derivation `σ` of `G` lie at most `2^{|σ|−1}`
derivations of the fragment skeleton (`CountableSkeleton.card_fragmentExpand_fiber_le`), whatever
the number of fragments. For a law table `μ` on the derivations of the fragment skeleton and a law
table `P` on those of `G` that is positive wherever the expanded table `ex_* μ` is, with the
entropy `H(μ)`, the cross-reading `C(μ ‖ P) = Σ_τ μ_τ·(−ln P(ex τ))`, the conditional entropy of
the segmentation `H(μ | ex)` and the expected base size `𝔼_μ|ex τ|`:

`KL(ex_* μ ‖ P) + H(μ) = C(μ ‖ P) + H(μ | ex)`,
`C(μ ‖ P) ≤ KL(ex_* μ ‖ P) + H(μ) ≤ C(μ ‖ P) + 𝔼_μ[ln #seg(ex τ)]`
`≤ C(μ ‖ P) + ln 2·(𝔼_μ|ex τ| − 1)`,

all in `[0, ∞]`. Where `H(μ)` and `C(μ ‖ P)` are finite this is the sandwich
`max(Δ(μ), 0) ≤ KL(ex_* μ ‖ P) ≤ Δ(μ) + ln 2·(𝔼_μ|ex τ| − 1)`, `Δ(μ) = C(μ ‖ P) − H(μ)`, with any
set of fragments.

## Main results

* `CountableSkeleton.FragmentSystem.tsum_log_card_fragmentExpand_fiber_le` — the expected
  log-number of segmentations is at most `ln 2·(𝔼_μ|ex τ| − 1)`, for a table of total one.
* `CountableSkeleton.FragmentSystem.expanded_divergence_sandwich` — the identity, the lower
  bound, the bracket on `H(μ | ex)` and the two upper bounds, at any fragment system, for tables
  of total one, `P` positive wherever `ex_* μ` is.
* `CountableSkeleton.FragmentSystem.lift_divergence_sandwich` — at a lift: the data-processing
  inequality `KL(P ‖ ex_* μ) ≤ KL(ι_* P ‖ μ)` and the sandwich, in `[0, ∞]`.

## Modeling decisions

* Laws are tables of point masses on the countable sets of derivations, as in
  `PricedGrammars/Countable/FragmentLiftDivergence.lean`; the expanded table is the fibre sum
  `InformationTheory.coverSum`, the divergence `InformationTheory.discDiv`.
* Every quantity is a series in `[0, ∞]`, and the sandwich is written additively, so no
  finiteness hypothesis on `H(μ)`, `C(μ ‖ P)` or `𝔼_μ|ex τ|` is needed; `𝔼_μ|ex τ| − 1` is the
  truncated subtraction of `[0, ∞]`, exact here since `|ex τ| ≥ 1`.
* `#seg(σ)` is `Nat.card` of the fibre of the expansion over `σ`, finite by the count.

## Scope

* The base table `P` is any table of total one positive wherever `ex_* μ` is; `H(μ)` is not
  rewritten in pricing coordinates.
* The real form with `Δ(μ)` as a difference is not restated; it is read off where `H(μ)` and
  `C(μ ‖ P)` are finite.

## Tags

countable skeleton, lift, fragment, relative entropy, conditional entropy, segmentation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace FragmentSystem

open InformationTheory

variable {W : Set V} (K : G.FragmentSystem W)

/-- **The expected log-number of segmentations is at most `ln 2·(𝔼_μ|ex τ| − 1)`**, for a table
`μ` of total one on the derivations of a fragment skeleton, at any set of fragments. -/
theorem tsum_log_card_fragmentExpand_fiber_le {R : W}
    (μ : (fragmentSkeleton K).Derivation R → ℝ≥0∞) (hμ : ∑' τ, μ τ = 1) :
    ∑' τ, μ τ * ENNReal.ofReal (Real.log
        (Nat.card {d : (fragmentSkeleton K).Derivation R //
          fragmentExpand K d = fragmentExpand K τ} : ℝ)) ≤
      ENNReal.ofReal (Real.log 2) *
        (∑' τ, μ τ * ((fragmentExpand K τ).nodeCount : ℝ≥0∞) - 1) := by
  have hpt : ∀ τ : (fragmentSkeleton K).Derivation R,
      ENNReal.ofReal (Real.log (Nat.card {d : (fragmentSkeleton K).Derivation R //
          fragmentExpand K d = fragmentExpand K τ} : ℝ)) ≤
        ENNReal.ofReal (Real.log 2) * (((fragmentExpand K τ).nodeCount - 1 : ℕ) : ℝ≥0∞) := by
    intro τ
    obtain ⟨hfin, hcard⟩ := card_fragmentExpand_fiber_le K (fragmentExpand K τ)
    have hpos : 0 < Nat.card {d : (fragmentSkeleton K).Derivation R //
        fragmentExpand K d = fragmentExpand K τ} :=
      Nat.card_pos_iff.2 ⟨⟨⟨τ, rfl⟩⟩, hfin⟩
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.log (Nat.card {d : (fragmentSkeleton K).Derivation R //
          fragmentExpand K d = fragmentExpand K τ} : ℝ)
        ≤ Real.log ((2 : ℝ) ^ ((fragmentExpand K τ).nodeCount - 1)) :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
      _ = Real.log 2 * (((fragmentExpand K τ).nodeCount - 1 : ℕ) : ℝ) := by
          rw [Real.log_pow, mul_comm]
  have hsub : ∑' τ, μ τ * (((fragmentExpand K τ).nodeCount - 1 : ℕ) : ℝ≥0∞) =
      ∑' τ, μ τ * ((fragmentExpand K τ).nodeCount : ℝ≥0∞) - 1 := by
    refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
    rw [← hμ, ← ENNReal.tsum_add]
    refine tsum_congr fun τ => ?_
    rw [← mul_add_one]
    congr 1
    exact_mod_cast Nat.sub_add_cancel (fragmentExpand K τ).one_le_nodeCount
  calc _ ≤ ∑' τ, μ τ * (ENNReal.ofReal (Real.log 2) *
          (((fragmentExpand K τ).nodeCount - 1 : ℕ) : ℝ≥0∞)) :=
        ENNReal.tsum_le_tsum fun τ => by gcongr; exact hpt τ
    _ = ENNReal.ofReal (Real.log 2) *
          ∑' τ, μ τ * (((fragmentExpand K τ).nodeCount - 1 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun τ => by ring
    _ = _ := by rw [hsub]

/-- **The expanded law against the base law, sandwiched in `[0, ∞]`.** For a table `μ` of total
one on the derivations of a fragment skeleton (any set of fragments) and a table `P` of total one
on those of `G` that is positive wherever `ex_* μ` is:
`KL(ex_* μ ‖ P) + H(μ) = C(μ ‖ P) + H(μ | ex)`; `C(μ ‖ P) ≤ KL(ex_* μ ‖ P) + H(μ)`;
`H(μ | ex) ≤ 𝔼_μ[ln #seg(ex τ)] ≤ ln 2·(𝔼_μ|ex τ| − 1)`; and
`KL(ex_* μ ‖ P) + H(μ) ≤ C(μ ‖ P) + ln 2·(𝔼_μ|ex τ| − 1)`. -/
theorem expanded_divergence_sandwich {R : W} (μ : (fragmentSkeleton K).Derivation R → ℝ≥0∞)
    (P : G.Derivation R → ℝ≥0∞) (hμ : ∑' τ, μ τ = 1) (hP : ∑' σ, P σ = 1)
    (hsupp : ∀ σ, coverSum μ (fragmentExpand K) σ ≠ 0 → P σ ≠ 0) :
    discDiv (coverSum μ (fragmentExpand K)) P +
        ∑' τ, ENNReal.ofReal (Real.negMulLog (μ τ).toReal) =
      ∑' τ, μ τ * ENNReal.ofReal (-Real.log (P (fragmentExpand K τ)).toReal) +
        ∑' τ, μ τ * ENNReal.ofReal (-Real.log ((μ τ).toReal /
          (coverSum μ (fragmentExpand K) (fragmentExpand K τ)).toReal)) ∧
    ∑' τ, μ τ * ENNReal.ofReal (-Real.log (P (fragmentExpand K τ)).toReal) ≤
      discDiv (coverSum μ (fragmentExpand K)) P +
        ∑' τ, ENNReal.ofReal (Real.negMulLog (μ τ).toReal) ∧
    ∑' τ, μ τ * ENNReal.ofReal (-Real.log ((μ τ).toReal /
        (coverSum μ (fragmentExpand K) (fragmentExpand K τ)).toReal)) ≤
      ∑' τ, μ τ * ENNReal.ofReal (Real.log
        (Nat.card {d : (fragmentSkeleton K).Derivation R //
          fragmentExpand K d = fragmentExpand K τ} : ℝ)) ∧
    ∑' τ, μ τ * ENNReal.ofReal (Real.log
        (Nat.card {d : (fragmentSkeleton K).Derivation R //
          fragmentExpand K d = fragmentExpand K τ} : ℝ)) ≤
      ENNReal.ofReal (Real.log 2) *
        (∑' τ, μ τ * ((fragmentExpand K τ).nodeCount : ℝ≥0∞) - 1) ∧
    discDiv (coverSum μ (fragmentExpand K)) P +
        ∑' τ, ENNReal.ofReal (Real.negMulLog (μ τ).toReal) ≤
      ∑' τ, μ τ * ENNReal.ofReal (-Real.log (P (fragmentExpand K τ)).toReal) +
        ENNReal.ofReal (Real.log 2) *
          (∑' τ, μ τ * ((fragmentExpand K τ).nodeCount : ℝ≥0∞) - 1) := by
  have hfin : ∀ σ : G.Derivation R,
      Finite {d : (fragmentSkeleton K).Derivation R // fragmentExpand K d = σ} :=
    fun σ => (card_fragmentExpand_fiber_le K σ).1
  have hbr := condEntropy_le_tsum_log_card_fiber μ (fragmentExpand K)
    (by rw [hμ]; exact ENNReal.one_ne_top) hfin
  have hlog := tsum_log_card_fragmentExpand_fiber_le K μ hμ
  refine ⟨discDiv_coverSum_add_entropy_eq μ _ P hμ hP hsupp,
    cross_le_discDiv_coverSum_add_entropy μ _ P hμ hP hsupp, hbr, hlog, ?_⟩
  rw [discDiv_coverSum_add_entropy_eq μ _ P hμ hP hsupp]
  exact add_le_add_right (hbr.trans hlog) _

/-- **A lift at countably many blocks: both divergence readings in `[0, ∞]`.** For a lift of `G` (a
system on all rules holding every one-node fragment, with any further fragments) and tables of
total one: the data-processing inequality `KL(P ‖ ex_* μ) ≤ KL(ι_* P ‖ μ)`; and, where `P` charges
every derivation `ex_* μ` charges, the identity
`KL(ex_* μ ‖ P) + H(μ) = C(μ ‖ P) + H(μ | ex)` with
`C(μ ‖ P) ≤ KL(ex_* μ ‖ P) + H(μ) ≤ C(μ ‖ P) + ln 2·(𝔼_μ|ex τ| − 1)`. -/
theorem lift_divergence_sandwich (K : G.FragmentSystem Set.univ)
    (hK : ∀ R, ∀ p : G.Production R, ⟨R, Fragment.ofProduction p⟩ ∈ K.frags) {R : V}
    (μ : (fragmentSkeleton K).Derivation ⟨R, trivial⟩ → ℝ≥0∞) (P : G.Derivation R → ℝ≥0∞)
    (hμ : ∑' τ, μ τ = 1) (hP : ∑' σ, P σ = 1) :
    discDiv P (coverSum μ (fragmentExpand K)) ≤ discDiv (coverSum P (oneNodeEmbed K hK)) μ ∧
    ((∀ σ, coverSum μ (fragmentExpand K) σ ≠ 0 → P σ ≠ 0) →
      discDiv (coverSum μ (fragmentExpand K)) P +
          ∑' τ, ENNReal.ofReal (Real.negMulLog (μ τ).toReal) =
        ∑' τ, μ τ * ENNReal.ofReal (-Real.log (P (fragmentExpand K τ)).toReal) +
          ∑' τ, μ τ * ENNReal.ofReal (-Real.log ((μ τ).toReal /
            (coverSum μ (fragmentExpand K) (fragmentExpand K τ)).toReal)) ∧
      ∑' τ, μ τ * ENNReal.ofReal (-Real.log (P (fragmentExpand K τ)).toReal) ≤
        discDiv (coverSum μ (fragmentExpand K)) P +
          ∑' τ, ENNReal.ofReal (Real.negMulLog (μ τ).toReal) ∧
      discDiv (coverSum μ (fragmentExpand K)) P +
          ∑' τ, ENNReal.ofReal (Real.negMulLog (μ τ).toReal) ≤
        ∑' τ, μ τ * ENNReal.ofReal (-Real.log (P (fragmentExpand K τ)).toReal) +
          ENNReal.ofReal (Real.log 2) *
            (∑' τ, μ τ * ((fragmentExpand K τ).nodeCount : ℝ≥0∞) - 1)) := by
  refine ⟨discDiv_coverSum_fragmentExpand_le K hK P μ (by rw [hP]; exact ENNReal.one_ne_top)
    (by rw [hμ]; exact ENNReal.one_ne_top), fun hsupp => ?_⟩
  obtain ⟨h1, h2, -, -, h5⟩ := expanded_divergence_sandwich K μ P hμ hP hsupp
  exact ⟨h1, h2, h5⟩

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end
