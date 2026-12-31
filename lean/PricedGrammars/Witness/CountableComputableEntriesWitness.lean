/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Witness.CountableComputablePresentationWitness

/-!
# Witness: the entries on computable presentations, each as one statement

The witness grammars of computable presentations — the one-rule skeleton `R → a`, the code chains
and their binary form — with each entry's facts joined in one statement, and the one-rule
skeleton read in its share: at a positive charge named by a fraction code the solved charge of
`R → a` is the charge divided by the share, and it is computable exactly when the share is.

## Main results

All in the witness namespace
`PricedGrammars.CountableSkeleton.ComputablePresentationWitness`.

* `chargedLfp_terminalRule_share`: on `R → a` at a charge `c ≠ 0` and a share `s` in
  `[0, ∞]` the solved charge is `c / s`.
  `isLowerSemicomputable_chargedLfp_terminalRule_share_iff`,
  `isUpperSemicomputable_chargedLfp_terminalRule_share_iff`: for a family of shares over
  a coded parameter, at a charge `c ≠ 0` named by a fraction code, the solved charge is lower
  (upper) semicomputable exactly when the share is upper (lower) semicomputable.
* `chargedLfp_terminalRule_share_eq_and_isComputable_iff`: at a charge `c ≠ 0` named by a fraction
  code, the value `c / s` and "the solved charge is computable exactly when the share is", in one
  statement. `chargedLfp_terminalRule_eq_and_isComputable_iff`: at share one, the value `c` and "the
  solved charge is computable exactly when the charge is", in one statement.
* `nonempty_computablePresentation_codeChain_re_not_computable`: the code chains at an input
  have a computable presentation as a family over the codes; productivity is recursively
  enumerable jointly in the code and the rule, and at every level is not a computable predicate
  of the code.
* `isComputable_chargedLfp_codeChain_and_not_computablePred_ne_top`: at the unit charge
  and share one the solved charges of the code chains are a computable family over the code and
  the rule, and at every level finiteness of the solved charge is not a computable predicate of
  the code.
* `exists_computablePresentation_binaryCodeChain_isComputableRow_binaryLaw`: the binary code
  chains at an input have a computable presentation on which the rows of the binary law are a
  computable row.

## Modeling decisions

* **Witness grammars.** `ComputablePresentationWitness.terminalRule`,
  `HaltingChainWitness.codeChain` and `HaltingChainWitness.binaryCodeChain` are witness grammars;
  nothing here is a statement about every skeleton.
* **The share is read.** The share of `R → a` is a given point of `[0, ∞]`, constant on the one
  production; the statements read the solved charge the charged operator returns at it, with no
  positivity, finiteness or normalisation of the share assumed.
* **A charge named by a code.** The charge is fixed, nonzero and named by a fraction code, so
  that only the share varies with the parameter.
* **One statement per entry.** The joined statements are conjunctions of facts proved in the
  module of the presented witness chains and here; they add no mathematics. The share statements
  rest on `ENNReal.isLowerSemicomputable_ofFracCode_div_iff` and
  `ENNReal.isUpperSemicomputable_ofFracCode_div_iff`.

## Scope

* No family of shares that fails to be computable is exhibited: the statements on `R → a` are
  equivalences.
* `R → a` only for the share: nothing is stated about the dependence of the solved charge on the
  shares of a skeleton with several productions or with references.
* The code chains are presented at each fixed input, as families over the codes.

## Tags

witness, computable presentation, solved charge, share, code chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec (Code)

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness

open HaltingChainWitness

/-! ### The one-rule skeleton read in its share -/

/-- **On `R → a` the solved charge is the charge divided by the share**, at a nonzero charge and
any share in `[0, ∞]`. -/
theorem chargedLfp_terminalRule_share {c : ℝ≥0} (hc : c ≠ 0) (s : ℝ≥0∞) :
    terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ s) () = c / s := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  simp only [prodCharge, Finsupp.coe_zero, Pi.zero_apply, Finsupp.support_zero,
    Finset.sum_empty, add_zero, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  exact ENNReal.inv_div (Or.inl ENNReal.coe_ne_top) (Or.inl (ENNReal.coe_ne_zero.2 hc))

section Share

variable {ι : Type*} [Primcodable ι] {c : ℝ≥0} {q : FracCode}

omit [Primcodable ι] in
/-- The solved charges of `R → a` at a nonzero charge named by a fraction code, over a family of
shares, are the code's fraction divided by the shares. -/
theorem chargedLfp_terminalRule_share_family (hc : c ≠ 0)
    (hq : (c : ℝ≥0∞) = ENNReal.ofFracCode q) (s : ι → ℝ≥0∞) :
    (fun p : ι × Unit ↦ terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ s p.1) p.2) =
      fun p ↦ ENNReal.ofFracCode q / s p.1 :=
  funext fun p ↦ (chargedLfp_terminalRule_share hc (s p.1)).trans (by rw [hq])

/-- **On `R → a` the solved charge is lower semicomputable exactly when the share is upper
semicomputable**, for a family of shares over a coded parameter, at a nonzero charge named by a
fraction code. -/
theorem isLowerSemicomputable_chargedLfp_terminalRule_share_iff (hc : c ≠ 0)
    (hq : (c : ℝ≥0∞) = ENNReal.ofFracCode q) (s : ι → ℝ≥0∞) :
    ENNReal.IsLowerSemicomputable (fun p : ι × Unit ↦
      terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ s p.1) p.2) ↔
      ENNReal.IsUpperSemicomputable s := by
  rw [chargedLfp_terminalRule_share_family hc hq,
    ← ENNReal.isLowerSemicomputable_ofFracCode_div_iff (hq ▸ ENNReal.coe_ne_zero.2 hc)
      (hq ▸ ENNReal.coe_ne_top)]
  exact ⟨fun h ↦ h.comp (Computable.id.pair (Computable.const ())),
    fun h ↦ h.comp Computable.fst⟩

/-- **On `R → a` the solved charge is upper semicomputable exactly when the share is lower
semicomputable**, for a family of shares over a coded parameter, at a nonzero charge named by a
fraction code. -/
theorem isUpperSemicomputable_chargedLfp_terminalRule_share_iff (hc : c ≠ 0)
    (hq : (c : ℝ≥0∞) = ENNReal.ofFracCode q) (s : ι → ℝ≥0∞) :
    ENNReal.IsUpperSemicomputable (fun p : ι × Unit ↦
      terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ s p.1) p.2) ↔
      ENNReal.IsLowerSemicomputable s := by
  rw [chargedLfp_terminalRule_share_family hc hq,
    ← ENNReal.isUpperSemicomputable_ofFracCode_div_iff (hq ▸ ENNReal.coe_ne_zero.2 hc)
      (hq ▸ ENNReal.coe_ne_top)]
  exact ⟨fun h ↦ h.comp (Computable.id.pair (Computable.const ())),
    fun h ↦ h.comp Computable.fst⟩

/-- **The one-rule skeleton read in its share**: on `R → a` at a nonzero charge `c` named by a
fraction code, the solved charge at a share `s` is `c / s`, and for a family of shares over a
coded parameter the solved charge is computable exactly when the share is. -/
theorem chargedLfp_terminalRule_share_eq_and_isComputable_iff (hc : c ≠ 0)
    (hq : (c : ℝ≥0∞) = ENNReal.ofFracCode q) (s : ι → ℝ≥0∞) :
    (∀ i, terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ s i) () = c / s i) ∧
      (ENNReal.IsComputable (fun p : ι × Unit ↦
        terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ s p.1) p.2) ↔
        ENNReal.IsComputable s) :=
  ⟨fun i ↦ chargedLfp_terminalRule_share hc (s i),
    (and_congr (isLowerSemicomputable_chargedLfp_terminalRule_share_iff hc hq s)
      (isUpperSemicomputable_chargedLfp_terminalRule_share_iff hc hq s)).trans and_comm⟩

/-- **The one-rule skeleton read in its charge**: on `R → a` at share one the solved charge is
the charge, and for a family of charges over a coded parameter the solved charge is computable
exactly when the charge is. -/
theorem chargedLfp_terminalRule_eq_and_isComputable_iff (c : ι → ℝ≥0) :
    (∀ i, terminalRule.chargedLfp (fun _ _ ↦ c i) (fun _ _ ↦ 1) () = c i) ∧
      (ENNReal.IsComputable (fun p : ι × Unit ↦
        terminalRule.chargedLfp (fun _ _ ↦ c p.1) (fun _ _ ↦ 1) p.2) ↔
        ENNReal.IsComputable fun i ↦ (c i : ℝ≥0∞)) :=
  ⟨fun i ↦ chargedLfp_terminalRule (c i),
    isComputable_chargedLfp_terminalRule_iff c⟩

end Share

/-! ### The code chains, each entry as one statement -/

/-- **The code chains are computably presented, and productivity on them is recursively
enumerable and not computable**: at input `n` the code chains have a computable presentation as
a family over the codes; the pairs of a code and a productive rule form a recursively enumerable
predicate; and at every level `k` the predicate "`R_k` is productive" of the code is not
computable. -/
theorem nonempty_computablePresentation_codeChain_re_not_computable (n : ℕ) :
    Nonempty (ComputablePresentation fun c : Code ↦ codeChain c n) ∧
      REPred (fun q : Code × ℕ ↦ (codeChain q.1 n).IsProductive q.2) ∧
      ∀ k, ¬ ComputablePred fun c ↦ (codeChain c n).IsProductive k :=
  ⟨⟨codeChainComputablePresentation n⟩, isProductive_codeChain_re_not_computable n⟩

/-- **A computable solved charge whose finiteness is not computable**: on the code chains at
input `n`, at the unit charge and share one, the solved charges are a computable family of points
of `[0, ∞]` jointly in the code and the rule, and at every level `k` the predicate "the solved
charge of `R_k` is finite" of the code is not computable. -/
theorem isComputable_chargedLfp_codeChain_and_not_computablePred_ne_top (n : ℕ) :
    ENNReal.IsComputable (fun q : Code × ℕ ↦
      (codeChain q.1 n).chargedLfp (codeChain q.1 n).unitCharge (fun _ _ ↦ 1) q.2) ∧
      ∀ k, ¬ ComputablePred fun c ↦
        (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k ≠ ⊤ :=
  ⟨isComputable_chargedLfp_codeChain n,
    not_computablePred_chargedLfp_codeChain_ne_top n⟩

/-- **The binary code chains are computably presented with their law**: at input `n` the binary
code chains have a computable presentation, as a family over the codes, on which the rows of the
binary law are a computable row. -/
theorem exists_computablePresentation_binaryCodeChain_isComputableRow_binaryLaw (n : ℕ) :
    ∃ P : ComputablePresentation fun c : Code ↦ binaryCodeChain c n,
      P.IsComputableRow fun c k p ↦ (binaryLaw c n).rows k p :=
  ⟨binaryCodeChainComputablePresentation n, isComputableRow_binaryLaw n⟩

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
