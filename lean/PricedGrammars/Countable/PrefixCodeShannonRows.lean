/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChoiceTrie
import PricedGrammars.Classical.InformationTheory.PrefixCodeOfLaw

/-!
# Shannon codes row by row, zero entries allowed elsewhere

A law with no zero entry at a row has, on that row, a prefix code whose mean length is at most the
binary entropy plus one, and strictly below it where the entropy is finite
(`InformationTheory.exists_shannonCode`). This module assembles one prefix code of the skeleton
serving every row with no zero entry at once, whatever the other rows of the law are; on those other
rows the code is any prefix code.

## Main results

* `PricedGrammars.CountableSkeleton.exists_prefixCode_shannon_of_ne_zero` — for every law, some
  prefix code has `ln 2 · Σ_p Q(p|R)|c(p)| ≤ H(Q(·|R)) + ln 2` at every row with no zero entry,
  strictly where the entropy of the row is finite.

## Modeling decisions

* The entropy is the natural-log row entropy `CountableSkeleton.rowEntropy`; the factor `ln 2`
  converts code lengths in bits. Values lie in `[0, ∞]`.

## Scope

* Nothing is claimed at a row with a zero entry; there the within-two bound of
  `PricedGrammars.CountableSkeleton.exists_prefixCode_meanCodeLength_le` holds for every row.
* At a strictly positive law this is
  `PricedGrammars.CountableSkeleton.exists_prefixCode_shannon`.

## Tags

prefix code, Shannon code, row entropy, choice trie
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Shannon codes at the rows with no zero entry**: for every law, one prefix code has, at every
row with no zero entry, mean length at most one bit above the row's binary entropy, strictly where
that entropy is finite. -/
theorem exists_prefixCode_shannon_of_ne_zero (Q : G.ProperLaw) :
    ∃ C : G.PrefixCode, ∀ R, (∀ p, Q.rows R p ≠ 0) →
      ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R ≤
          G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2) ∧
        (G.rowEntropy Q.rows R ≠ ⊤ → ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R <
          G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2)) := by
  classical
  have h : ∀ R, ∃ c : G.Production R → List Bool, Function.Injective c ∧
      InformationTheory.IsPrefixFree (Set.range c) ∧ ((∀ p, Q.rows R p ≠ 0) →
        ENNReal.ofReal (Real.log 2) * ∑' p, Q.rows R p * (c p).length ≤
            G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2) ∧
          (G.rowEntropy Q.rows R ≠ ⊤ →
            ENNReal.ofReal (Real.log 2) * ∑' p, Q.rows R p * (c p).length <
              G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2))) := fun R => by
    by_cases hR : ∀ p, Q.rows R p ≠ 0
    · obtain ⟨c, hc, hpf, -, h1, h2⟩ := InformationTheory.exists_shannonCode (α := Bool)
        (by simp) (Q.rows R) (Q.tsum_rows R) hR
      rw [Fintype.card_bool] at h1 h2
      exact ⟨c, hc, hpf, fun _ => ⟨h1, h2⟩⟩
    · obtain ⟨c, hc, hpf, -⟩ := InformationTheory.exists_isPrefixFree_tsum_mul_length_le
        (α := Bool) (by simp) (Q.rows R) (Q.tsum_rows R)
      exact ⟨c, hc, hpf, fun h => absurd h hR⟩
  choose c hc hpf hsh using h
  exact ⟨⟨c, hc, hpf⟩, fun R hR => hsh R hR⟩

end CountableSkeleton

end PricedGrammars
