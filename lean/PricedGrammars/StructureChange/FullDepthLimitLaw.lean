/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.DepthLimitDerivations
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.StructureChange.HandOnSafety
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.UnionMixtureLaw

/-!
# The full depth limit: its keep vector and the law conditioned on every leaf at depth `K`

The full skeleton `G.fullGrammar s K hnr`, formed at a bound `K` only under the proof `hnr` that it
is not refused (the start at depth `0` derives within the full kept set of the depth replication),
is the restriction of the depth replication along the full kept set: at the copy `(R, d)` it keeps
the copies of the productions of `R` whose child occurrences all go to depth `d + 1`, the terminal
productions (those referencing no rule) only at the deepest level `d = K - 1`, and only the copies
reached from the start at depth `0` along kept productions whose children all derive within the
kept set. So a derivation of the full skeleton from
`(R, d)` is a derivation of `G` from `R` all of whose terminal productions sit `K - 1 - d` levels
below the root: every leaf at depth `K - d`. This file supplies what the full depth limit hands on,
mirroring the grow depth limit (`depthShareRules`):

* **The leaf-depth mass.** `leafDepthMass Q k R` is, under the rows `Q`, the probability that a
  derivation from `R` has every leaf at depth `k`, by the one-step recursion: a production of `R`
  counts at depth `k + 1` exactly when it is terminal iff `k = 0`, its children then needing every
  leaf at depth `k`.
* **The conditioned rows** on the full skeleton: at the copy `(R, d)` and a surviving copy of a
  production `p` of `R`, `Q(p | R) · Π_S z(S)^{c_p(S)} / z(R)` with `z` the leaf-depth mass at the
  bounds `K - d - 1` and `K - d` — the Doob transform of `Q` by the probability of finishing with
  every leaf at depth `K - d`.
* **The offer** `fullShareRules`: KEEP gives every surviving copy `(R, d)` the shares of `R` on the
  surviving copies of its productions, each row rescaled to its production count; LAW is the chart's
  read-off, at a charge of the full skeleton, of the conditioned rows of the pricing of `G`.

## Main definitions

* `Skeleton.leafDepthMass` — the probability of every leaf at a given depth.
* `Skeleton.fullForgetProduction` — a production of the depth replication to the production of
  `G` it copies (`depthForgetProduction`, the spelling at the full skeleton).
* `Skeleton.fullConditionedRows` — the conditioned rows on the full skeleton.
* `Skeleton.fullKeepShares`, `Skeleton.fullLawShares`,
  `Skeleton.fullShareRules` — the keep vector, the law vector and the offer.

## Main results

* `leafDepthMass_nonneg`, `exists_leafLevel_of_leafDepthMass_ne_zero` — for nonnegative rows the
  mass is nonnegative, and a positive mass is witnessed by a derivation whose terminal productions
  all sit at the deepest level (`Derivation.LeafLevel`).
* `leafDepthMass_pos_of_isMaskProductive`, `leafDepthMass_pos` — under a strictly positive law the
  mass at a copy deriving within the full kept set, in particular at every surviving copy of an
  unrefused full depth limit, is positive.
* `sum_fullConditionedRows`, `fullConditionedRows_pos`, `isProperLaw_fullConditionedRows`,
  `isPositiveLaw_fullConditionedRows` — on `G` under a strictly positive law, the
  conditioned rows of an unrefused full depth limit are a strictly positive proper law.
* `fullGrammar_rankDecreasing` — the full skeleton has a decreasing rank, so every proper law on it
  is subcritical (`Skeleton.isSubcriticalLaw_of_rankDecreasing`).
* `isShareVector_fullKeepShares`, `isShareVector_fullLawShares`, `fullShareRules_isSafe` — for an
  admissible `G` at a share vector, an unrefused full depth limit and a positive charge of the full
  skeleton, both offered vectors are share vectors.
* `law_keeps_fullConditionedRows` — the law vector is the only share vector pricing the full
  skeleton, at that charge, to the conditioned rows; and a derivation from its start has the
  probability of its image in `G` divided by the leaf-depth mass of `s` at `K`.
* `prob_fullConditionedRows_forget` — the same likelihood identity from every surviving copy, for
  the conditioned rows of any strictly positive law of `G`.
* `full_namedLaw_door` — for an admissible `G` priced at a share vector and an unrefused full depth
  limit, the conditioned law is the named law of the weights `P(p|R)` of the pricing carried to
  every copy: strictly positive weights, tree total the leaf-depth mass `K - d` at the copy `(R, d)`
  (`treeTotal_fullGrammar`), named law `fullConditionedRows`, finite size-weighted total
  (`sizeTotal_fullGrammar_le`).

## Modeling decisions

* **Pricing coordinates.** The conditioned rows only NAME the target law. What the full depth
  limit installs is the share vector `fullLawShares`, the chart's read-off of the target at a charge
  of the full skeleton supplied by the caller (the family's on each copy); no probability row is
  edited or installed.
* **Leaf depth as the full mask reads it.** "Every leaf at depth `k`" means every node applying a
  terminal production lies `k - 1` levels below the root, the root at level `0`: the condition
  `Derivation.LeafLevel` from the depth `K - k`. The recursion keeps a production at the
  remaining depth `k + 1` exactly when it is terminal iff `k = 0`, which is the full kept set read
  at the copy `(R, K - k - 1)` (`fullForgetProduction_last_iff`); a production of the full skeleton
  is read in `G` by `depthForgetProduction`.
* **Real values.** The mass is a finite recursion and is real-valued; tree totals are compared
  through `ENNReal.ofReal`.
* **The keep vector** is the rescaling of the shares of `R` read on the surviving copies of its
  productions (`rescaleRows`), the grow depth limit's rule read on the full skeleton.
* **The inverse's offer** at KEEP is the recorded shares of `G` themselves, `⟨some m, none⟩`, as for
  the grow depth limit (`Skeleton.fullRecorded`, in another module): the depth limit's keep rule
  does not sum back over the copies.

## Scope

* The leaf-depth mass is defined by its recursion. Its identity with a sum over derivations of `G`
  is not stated; what is proved is that it is the tree total of the carried weights on the full
  skeleton (`treeTotal_fullGrammar`) and the normaliser of the likelihood identity along forgetting
  the depths (`prob_fullConditionedRows_forget`).
* Every law-level result assumes the full depth limit is not refused and a strictly positive law
  on `G`; the offer-level results assume an admissible `G` priced at a share vector.
  The charge of `G` enters only through the pricing output, so they hold at the general charge.
* The finiteness of the size-weighted total is proved by comparison with the expected size of the
  pricing of `G`, not by counting the (finitely many) derivations of the full skeleton.
* Nothing is said about how the conditioned law behaves as the bound grows.

## Tags

depth limit, full grammar, conditioned law, Doob transform, chart, read-off, share vector, named law
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw GrammarCoarsening

/-! ### The leaf-depth mass -/

section LeafDepth

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The leaf-depth mass** `leafDepthMass Q k R`: under the rows `Q`, the probability that a
derivation from `R` has every leaf at depth `k` — every node applying a terminal production lying
`k - 1` levels below the root — by the one-step recursion: `0`
at depth `0`, and at depth `k + 1` the sum over the productions `p` of `R` that are
terminal iff `k = 0` of `Q(p | R) · Π_S leafDepthMass Q k S ^ c_p(S)`. No junk value; for rows
that are not a proper law it is the same polynomial recursion. -/
noncomputable def leafDepthMass (Q : G.ProdFun) : ℕ → V → ℝ
  | 0, _ => 0
  | n + 1, R =>
      ∑ p : G.Production R, if (n = 0 ↔ ∀ S, G.mult R p S = 0) then
        Q R p * ∏ S : V, leafDepthMass Q n S ^ G.mult R p S else 0

variable {G}

/-- The leaf-depth mass at depth `0`. -/
theorem leafDepthMass_zero (Q : G.ProdFun) (R : V) :
    G.leafDepthMass Q 0 R = 0 := rfl

/-- **The one-step recursion** of the leaf-depth mass at a rule. -/
theorem leafDepthMass_succ (Q : G.ProdFun) (n : ℕ) {R : V} :
    G.leafDepthMass Q (n + 1) R = ∑ p : G.Production R, if (n = 0 ↔ ∀ S, G.mult R p S = 0) then
      Q R p * ∏ S : V, G.leafDepthMass Q n S ^ G.mult R p S else 0 := rfl

/-- The leaf-depth mass is nonnegative for nonnegative rows. -/
theorem leafDepthMass_nonneg {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    ∀ (n : ℕ) (R : V), 0 ≤ G.leafDepthMass Q n R
  | 0, R => by rw [leafDepthMass_zero]
  | n + 1, R => by
    rw [leafDepthMass_succ Q n]
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs
    · exact mul_nonneg (hQ R p)
        (Finset.prod_nonneg fun S _ => pow_nonneg (leafDepthMass_nonneg hQ n S) _)
    · exact le_rfl

end LeafDepth

section LeafLevel

variable {V : Type} [Fintype V] {G : Skeleton V}

/-- **A positive leaf-depth mass is witnessed by a derivation**: when the mass at depth `n` is
nonzero at `R`, some derivation from `R`, read from the root depth `k` with `k + n = K`, has all
its terminal productions at the deepest level `K - 1`. -/
theorem exists_leafLevel_of_leafDepthMass_ne_zero {K : ℕ} (Q : G.ProdFun) :
    ∀ (n k : ℕ) {R : V}, k + n = K → G.leafDepthMass Q n R ≠ 0 →
      ∃ τ : G.Derivation R, τ.LeafLevel K k
  | 0, k, R, _, h => by
    exact absurd (leafDepthMass_zero Q R) h
  | n + 1, k, R, hk, h => by
    classical
    rw [leafDepthMass_succ Q n] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hc : (n = 0 ↔ ∀ S, G.mult R p S = 0)
    · rw [if_pos hc] at hp
      have hprod := (mul_ne_zero_iff.1 hp).2
      have hS : ∀ S, G.mult R p S ≠ 0 → G.leafDepthMass Q n S ≠ 0 := fun S hm h0 =>
        Finset.prod_ne_zero_iff.1 hprod S (Finset.mem_univ _) (by rw [h0, zero_pow hm])
      have hw : ∀ S (i : Fin (G.mult R p S)), ∃ τ : G.Derivation S, τ.LeafLevel K (k + 1) :=
        fun S i => exists_leafLevel_of_leafDepthMass_ne_zero Q n (k + 1) (by omega)
          (hS S (Fin.pos i).ne')
      refine ⟨.node p fun S i => (hw S i).choose, (Derivation.leafLevel_node p _ k).2
        ⟨fun ht => ?_, fun S i => (hw S i).choose_spec⟩⟩
      have := hc.2 ht
      omega
    · rw [if_neg hc] at hp
      exact absurd rfl hp

end LeafLevel

/-! ### The full kept set on the depth replication -/

section FullKept

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Forgetting the depth on productions, as read at the full skeleton**: a production of the depth
replication at `⟨R, d⟩` comes from the production of `R` it replicates. It is
`depthForgetProduction` at the full skeleton. -/
abbrev fullForgetProduction {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    (e : (G.depthReplicate K).Production x) : G.Production x.1 :=
  G.depthForgetProduction e

variable {G}

/-- **The full kept set reads the remaining depth**: a production of the depth replication kept at
the copy `⟨R, d⟩` by the full kept set is terminal exactly when no level remains below `d`, i.e.
`K - d - 1 = 0`. -/
theorem fullForgetProduction_last_iff {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    {e : (G.depthReplicate K).Production x} (he : e ∈ G.fullMask K x) :
    (K - x.2 - 1 = 0 ↔ ∀ S, G.mult x.1 (G.depthForgetProduction e) S = 0) := by
  have hd := x.2.isLt
  by_cases hl : (x.2 : ℕ) + 1 = K
  · exact iff_of_true (by omega)
      ((G.mem_depthMask_of_last hl e).1 (G.fullMask_subset K x he))
  · have hlt : (x.2 : ℕ) + 1 < K := by omega
    obtain ⟨S, hS⟩ := ((G.mem_fullMask_of_lt hlt e).1 he).2
    exact iff_of_false (by omega) fun h => hS (h S)

/-- A production of the full kept set referencing a rule lies above the deepest level. -/
theorem succ_lt_of_fullForgetProduction_mult_ne_zero {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    {e : (G.depthReplicate K).Production x} (he : e ∈ G.fullMask K x) {S : V}
    (hm : G.mult x.1 (G.depthForgetProduction e) S ≠ 0) :
    (x.2 : ℕ) + 1 < K := by
  have hd := x.2.isLt
  by_contra hge
  exact hm ((fullForgetProduction_last_iff he).1 (by omega) S)

/-- **The leaf-depth mass is positive at a copy deriving within the full kept set**: under a
strictly positive law, a copy `(R, d)` deriving within the full kept set of `G.depthReplicate K`
gives `R` a positive probability of every leaf at depth `K - d`. -/
theorem leafDepthMass_pos_of_isMaskProductive {K : ℕ} [NeZero K] {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) {y : Σ _ : V, Fin K}
    (h : (G.depthReplicate K).IsMaskProductive (G.fullMask K) y) :
    0 < G.leafDepthMass Q (K - y.2) y.1 := by
  induction h with
  | @step y e he _ ih =>
    obtain ⟨R, d⟩ := y
    have hd := d.isLt
    have hK : K - (d : ℕ) = (K - d - 1) + 1 := by omega
    dsimp only
    rw [hK, leafDepthMass_succ Q _]
    have hnn : ∀ q ∈ (Finset.univ : Finset (G.Production R)),
        0 ≤ if (K - d - 1 = 0 ↔ ∀ S, G.mult R q S = 0) then
          Q R q * ∏ S : V, G.leafDepthMass Q (K - d - 1) S ^ G.mult R q S else 0 := by
      intro q _
      split_ifs
      · exact mul_nonneg (hpos R q).le (Finset.prod_nonneg fun S _ =>
          pow_nonneg (leafDepthMass_nonneg (fun R p => (hpos R p).le) _ S) _)
      · exact le_rfl
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum hnn (Finset.mem_univ (G.depthForgetProduction e)))
    rw [if_pos (fullForgetProduction_last_iff (x := ⟨R, d⟩) he)]
    refine mul_pos (hpos R _) (Finset.prod_pos fun S _ => ?_)
    by_cases hm : G.mult R (G.depthForgetProduction e) S = 0
    · rw [hm, pow_zero]; exact one_pos
    · have hlt : (d : ℕ) + 1 < K :=
        succ_lt_of_fullForgetProduction_mult_ne_zero (x := ⟨R, d⟩) he hm
      have := ih ⟨S, ⟨(d : ℕ) + 1, hlt⟩⟩
        (by rw [G.depthReplicate_mult_succ hlt (G.fullMask_subset K _ he) S]; exact hm)
      refine pow_pos ?_ _
      simpa [Nat.sub_sub] using this

end FullKept

/-! ### The conditioned rows on the full skeleton -/

section FullLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- Every surviving copy of a full depth limit that is not refused derives within the full kept
set of the depth replication. -/
theorem isMaskProductive_fullRule_of_not_isFullRefused {s : V} {K : ℕ} [NeZero K]
    (hnr : ¬ G.IsFullRefused s K) (x : G.FullRule s K hnr) :
    (G.depthReplicate K).IsMaskProductive (G.fullMask K) x.1 :=
  (G.depthReplicate K).isMaskProductive_of_mem_keptReachSet _ _ x.2

/-- **The leaf-depth mass is positive at every surviving copy** of a full depth limit that is not
refused, under a strictly positive law. -/
theorem leafDepthMass_pos {s : V} {K : ℕ} [NeZero K] {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsFullRefused s K) (x : G.FullRule s K hnr) :
    0 < G.leafDepthMass Q (K - x.1.2) x.1.1 :=
  leafDepthMass_pos_of_isMaskProductive hpos (isMaskProductive_fullRule_of_not_isFullRefused hnr x)

variable (G) (s : V) (K : ℕ) [NeZero K]

/-- **The rows of `Q` conditioned on every leaf at depth `K`**, read on the full skeleton: at the
surviving copy `(R, d)` and the surviving copy of a production `p` of `R`,
`Q(p | R) · Π_S leafDepthMass Q (K - d - 1) S ^ c_p(S) / leafDepthMass Q (K - d) R` — the derivation
below a copy at depth `d` conditioned on every leaf at depth `K - d`. They name the target law of
the full depth limit; what a grammar installs is the share vector `fullLawShares` the chart reads
off it, never these rows. JUNK VALUE: `0` at a copy whose leaf-depth mass vanishes. Here the full
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def fullConditionedRows (hnr : ¬ G.IsFullRefused s K) (Q : G.ProdFun) :
    (G.fullGrammar s K hnr).ProdFun :=
  fun x e => Q x.1.1 (G.depthForgetProduction e.1) *
    (∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (G.depthForgetProduction e.1) S) /
      G.leafDepthMass Q (K - x.1.2) x.1.1

/-- **The keep vector of the full depth limit**: every surviving copy `(R, d)` takes the shares of
`R` on the surviving copies of its productions, each row rescaled to its production count. JUNK
VALUE: the rescaling's (`0` on a row summing to `0`). Here the full skeleton from the start `s` is
not refused at the bound `K ≥ 1`. -/
noncomputable def fullKeepShares (hnr : ¬ G.IsFullRefused s K) (m : G.ProdFun) :
    (G.fullGrammar s K hnr).ProdFun :=
  (G.fullGrammar s K hnr).rescaleRows fun x e => m x.1.1 (G.depthForgetProduction e.1)

/-- **The share vector keeping the law conditioned on every leaf at depth `K`**: the chart's
read-off, at a charge `γ'` of the full skeleton (the family's on each copy, supplied by the caller),
of the conditioned rows of the pricing `chart γ m` of `G`. This is the installed object; the rows
only name its target. JUNK VALUE: the junk of `fullConditionedRows` and of `chartInv`. Here the full
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def fullLawShares (hnr : ¬ G.IsFullRefused s K) (γ' : (G.fullGrammar s K hnr).ProdFun)
    (γ m : G.ProdFun) :
    (G.fullGrammar s K hnr).ProdFun :=
  (G.fullGrammar s K hnr).lawShares γ' (G.fullConditionedRows s K hnr (G.chart γ m))

/-- **What a full depth limit offers**: the keep vector, and the share vector at a charge `γ'` of
the full skeleton keeping the old law conditioned on every leaf at depth `K` (`fullLawShares`). Here
the full skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def fullShareRules (hnr : ¬ G.IsFullRefused s K)
    (γ' : (G.fullGrammar s K hnr).ProdFun) (γ m : G.ProdFun) :
    ShareRules (G.fullGrammar s K hnr) where
  keep := some (G.fullKeepShares s K hnr m)
  law := some (G.fullLawShares s K hnr γ' γ m)

variable {G s K}

/-- Unfolding the conditioned rows of the full depth limit. Here the full skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem fullConditionedRows_apply (hnr : ¬ G.IsFullRefused s K) (Q : G.ProdFun)
    (x : G.FullRule s K hnr)
    (e : (G.fullGrammar s K hnr).Production x) :
    G.fullConditionedRows s K hnr Q x e = Q x.1.1 (G.depthForgetProduction e.1) *
      (∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^
        G.mult x.1.1 (G.depthForgetProduction e.1) S) /
        G.leafDepthMass Q (K - x.1.2) x.1.1 := rfl

/-- **The conditioned rows of the full depth limit sum to one** at every surviving copy of positive
leaf-depth mass. Every production of `R` of positive conditioned weight has a surviving copy, so the
sum over the surviving copies is the one-step recursion of the leaf-depth mass. Here the full
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem sum_fullConditionedRows (hnr : ¬ G.IsFullRefused s K) (Q : G.ProdFun)
    (x : G.FullRule s K hnr)
    (hx : G.leafDepthMass Q (K - x.1.2) x.1.1 ≠ 0) :
    ∑ e : (G.fullGrammar s K hnr).Production x, G.fullConditionedRows s K hnr Q x e = 1 := by
  classical
  simp only [fullConditionedRows_apply]
  rw [← Finset.sum_div, div_eq_one_iff_eq hx]
  have hd := x.1.2.isLt
  have hK : K - (x.1.2 : ℕ) = (K - x.1.2 - 1) + 1 := by omega
  conv_rhs => rw [hK, leafDepthMass_succ Q _]
  refine Fintype.sum_of_injective (fun e : (G.fullGrammar s K hnr).Production x
      => G.depthForgetProduction e.1)
    (fun e₁ e₂ h => Subtype.ext (G.eq_of_mem_depthMask
      (G.fullMask_subset K _ ((mem_keptProductiveMask _ _).1 e₁.2).1)
      (G.fullMask_subset K _ ((mem_keptProductiveMask _ _).1 e₂.2).1) h)) _ _ (fun p hp => ?_)
    (fun e => (if_pos (fullForgetProduction_last_iff ((mem_keptProductiveMask _ _).1 e.2).1)).symm)
  by_contra hF
  apply hp
  have hc : (K - x.1.2 - 1 = 0 ↔ ∀ S, G.mult x.1.1 p S = 0) := by
    by_contra hc
    exact hF (if_neg hc)
  rw [if_pos hc] at hF
  have hprod := (mul_ne_zero_iff.1 hF).2
  have hS : ∀ S, G.mult x.1.1 p S ≠ 0 → G.leafDepthMass Q (K - x.1.2 - 1) S ≠ 0 := fun S hm h0 =>
    Finset.prod_ne_zero_iff.1 hprod S (Finset.mem_univ _) (by rw [h0, zero_pow hm])
  have hw : ∀ S (i : Fin (G.mult x.1.1 p S)),
      ∃ τ : G.Derivation S, τ.LeafLevel K ((x.1.2 : ℕ) + 1) := fun S i =>
    exists_leafLevel_of_leafDepthMass_ne_zero Q _ _ (by omega) (hS S (Fin.pos i).ne')
  let ch : ∀ S, Fin (G.mult x.1.1 p S) → G.Derivation S := fun S i => (hw S i).choose
  have hl : (Derivation.node p ch).LeafLevel K (x.1.2 : ℕ) :=
    (Derivation.leafLevel_node p ch _).2
      ⟨fun ht => by have := hc.2 ht; omega, fun S i => (hw S i).choose_spec⟩
  exact ⟨⟨G.depthCopy p x.1.2 (Derivation.succ_lt_of_leafLevel_node p ch hl),
    depthCopy_mem_keptProductiveMask_full p ch x.1.2 hl⟩, rfl⟩

/-- **The conditioned rows of the full depth limit are positive** at every production of every rule
of the full skeleton, under a strictly positive law. Here the full skeleton from the start `s` is
not refused at the bound `K ≥ 1`. -/
theorem fullConditionedRows_pos {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsFullRefused s K) (x : G.FullRule s K hnr)
    (e : (G.fullGrammar s K hnr).Production x) :
    0 < G.fullConditionedRows s K hnr Q x e := by
  have hx := isMaskProductive_fullRule_of_not_isFullRefused hnr x
  rw [fullConditionedRows_apply]
  refine div_pos (mul_pos (hpos _ _) (Finset.prod_pos fun S _ => ?_))
    (leafDepthMass_pos_of_isMaskProductive hpos hx)
  by_cases hm : G.mult x.1.1 (G.depthForgetProduction e.1) S = 0
  · rw [hm, pow_zero]; exact one_pos
  · have he := ((mem_keptProductiveMask _ _).1 e.2).1
    have hlt := succ_lt_of_fullForgetProduction_mult_ne_zero he hm
    have hgen : (G.depthReplicate K).IsMaskProductive (G.fullMask K)
        ⟨S, ⟨(x.1.2 : ℕ) + 1, hlt⟩⟩ :=
      ((mem_keptProductiveMask _ _).1 e.2).2 _ (by
        rw [G.depthReplicate_mult_succ (R := x.1.1) (d := x.1.2) hlt (G.fullMask_subset K _ he) S]
        exact hm)
    have := leafDepthMass_pos_of_isMaskProductive hpos hgen
    refine pow_pos ?_ _
    simpa [Nat.sub_sub] using this

/-- **The conditioned rows of the full depth limit are a proper law** on the full skeleton when
it is not refused, under a strictly positive law, on a skeleton. -/
theorem isProperLaw_fullConditionedRows {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) (hnr : ¬ G.IsFullRefused s K) :
    (G.fullGrammar s K hnr).IsProperLaw (G.fullConditionedRows s K hnr Q) :=
  ⟨fun x e => (fullConditionedRows_pos hpos hnr x e).le,
    fun x => sum_fullConditionedRows hnr Q x (leafDepthMass_pos hpos hnr x).ne'⟩

/-- **The conditioned rows of the full depth limit are strictly positive** on the full skeleton
when it is not refused, under a strictly positive law. -/
theorem isPositiveLaw_fullConditionedRows {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsFullRefused s K) :
    (G.fullGrammar s K hnr).IsPositiveLaw (G.fullConditionedRows s K hnr Q) :=
  fun x e => fullConditionedRows_pos hpos hnr x e

variable (s K) in
/-- **The full skeleton has a decreasing rank**: the number of levels left below a copy, `K - d`,
decreases along every reference, since a copy at depth `d` references only copies at depth `d + 1`.
Here the full skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem fullGrammar_rankDecreasing (hnr : ¬ G.IsFullRefused s K) :
    (G.fullGrammar s K hnr).RankDecreasing fun x => K - (x.1.2 : ℕ) := by
  rintro ⟨⟨R, d⟩, hx⟩ e ⟨⟨S, k⟩, hy⟩ h
  change (G.depthReplicate K).mult ⟨R, d⟩ e.1 ⟨S, k⟩ ≠ 0 at h
  have hk : (k : ℕ) = (d : ℕ) + 1 := (depthReplicate_mult_ne_zero
    (G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1) h).1
  have := k.isLt
  change K - (k : ℕ) < K - (d : ℕ)
  omega

/-- **The conditioned rows of the full depth limit are subcritical** on the full skeleton when it
is not refused, under a strictly positive law, on a skeleton. -/
theorem isSubcriticalLaw_fullConditionedRows {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) (hnr : ¬ G.IsFullRefused s K) :
    (G.fullGrammar s K hnr).IsSubcriticalLaw (G.fullConditionedRows s K hnr Q) :=
  isSubcriticalLaw_of_rankDecreasing (isProperLaw_fullConditionedRows hpos hnr).1
    (fullGrammar_rankDecreasing s K hnr)

end FullLaw

/-! ### The offer -/

section Offer

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) (K : ℕ)
  [NeZero K]

/-- **The keep vector of the full depth limit is a share vector** for positive shares. Here the full
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem isShareVector_fullKeepShares (hnr : ¬ G.IsFullRefused s K) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) :
    (G.fullGrammar s K hnr).IsShareVector (G.fullKeepShares s K hnr m) :=
  isShareVector_rescaleRows fun _ _ => hm _ _

/-- **The law vector of the full depth limit is a share vector**: for an admissible grammar priced
at a share vector and a full depth limit that is not refused, at a positive charge of the full
skeleton. -/
theorem isShareVector_fullLawShares {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hnr : ¬ G.IsFullRefused s K)
    {γ' : (G.fullGrammar s K hnr).ProdFun} (hγ' : (G.fullGrammar s K hnr).IsPositiveCharge γ') :
    (G.fullGrammar s K hnr).IsShareVector (G.fullLawShares s K hnr γ' γ m) := by
  obtain ⟨-, h2, -⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  exact ChargedChartBijection.isShareVector_chartInv hγ'
    (isProperLaw_fullConditionedRows h2 hnr)
    (isPositiveLaw_fullConditionedRows h2 hnr)
    (isSubcriticalLaw_fullConditionedRows h2 hnr)

/-- **What a full depth limit offers is safe**: for an admissible grammar priced at a share vector
and a full depth limit that is not refused, at a positive charge of the full skeleton, the keep
vector and the law vector are share vectors. -/
theorem fullShareRules_isSafe {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hnr : ¬ G.IsFullRefused s K)
    {γ' : (G.fullGrammar s K hnr).ProdFun} (hγ' : (G.fullGrammar s K hnr).IsPositiveCharge γ') :
    (G.fullShareRules s K hnr γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact isShareVector_fullKeepShares s K hnr hm.1
  · rintro k ⟨⟩
    exact isShareVector_fullLawShares s K hadm hm hnr hγ'

/-- **The conditioned rows of a full depth limit give a derivation its conditioned probability**: a
derivation of the full skeleton from the copy `(R, d)` has the probability of its image in `G` under
forgetting the depths (`fullForget`) divided by the leaf-depth mass `K - d` at `R`, and that mass is
positive, for a strictly positive law `Q` of `G`. Here the full skeleton from the start `s` is not
refused at the bound `K ≥ 1`. -/
theorem prob_fullConditionedRows_forget {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) (hnr : ¬ G.IsFullRefused s K) :
    ∀ {x : G.FullRule s K hnr} (τ' : (G.fullGrammar s K hnr).Derivation x),
      τ'.prob (G.fullConditionedRows s K hnr Q) =
        ((G.fullForget s K hnr).forget x τ').prob Q /
          G.leafDepthMass Q (K - x.1.2) x.1.1 ∧ 0 < G.leafDepthMass Q (K - x.1.2) x.1.1 := by
  intro x τ'
  induction τ' with
  | @node x q ch' ih =>
    erw [GrammarCoarsening.Coarsening.forget_node]
    set c := G.fullForget s K hnr with hc
    have hd := x.1.2.isLt
    have hK : K - (x.1.2 : ℕ) = (K - x.1.2 - 1) + 1 := by omega
    have hmass : ∀ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
        G.leafDepthMass Q (K - ((c.ref x q z).1.1.2 : ℕ)) (c.ref x q z).1.1.1 =
          G.leafDepthMass Q (K - x.1.2 - 1) z.1 := by
      intro z
      have h1 : (c.ref x q z).1.1.1 = z.1 := c.ref_fst x q z
      have h2 : ((c.ref x q z).1.1.2 : ℕ) = x.1.2 + 1 :=
        fullGrammar_child_depth x q (c.ref x q z)
      rw [h1, h2, Nat.sub_add_eq]
    have hchild : ∀ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
        Derivation.prob (G.fullConditionedRows s K hnr Q)
            (ch' (c.ref x q z).1 (c.ref x q z).2) =
          Derivation.prob Q (GrammarCoarsening.relabel (c.ref_fst x q z)
            (c.forget (c.ref x q z).1 (ch' (c.ref x q z).1 (c.ref x q z).2))) /
            G.leafDepthMass Q (K - x.1.2 - 1) z.1 ∧
          0 < G.leafDepthMass Q (K - x.1.2 - 1) z.1 := by
      intro z
      obtain ⟨h1, h2⟩ := ih (c.ref x q z).1 (c.ref x q z).2
      rw [hmass z] at h1 h2
      rw [prob_relabel]
      exact ⟨h1, h2⟩
    have hP : 0 < ∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S := by
      refine Finset.prod_pos fun S _ => ?_
      by_cases hm : G.mult x.1.1 (c.emap x q) S = 0
      · rw [hm, pow_zero]; exact one_pos
      · exact pow_pos (hchild ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩).2 _
    have hnn : ∀ n S, 0 ≤ G.leafDepthMass Q n S :=
      fun n S => leafDepthMass_nonneg (fun R p => (hpos R p).le) n S
    have hcond : (K - x.1.2 - 1 = 0 ↔ ∀ S, G.mult x.1.1 (c.emap x q) S = 0) :=
      fullForgetProduction_last_iff ((mem_keptProductiveMask _ _).1 q.2).1
    have hH : 0 < G.leafDepthMass Q (K - x.1.2) x.1.1 := by
      rw [hK, leafDepthMass_succ Q _]
      have hterm : 0 < if (K - x.1.2 - 1 = 0 ↔ ∀ S, G.mult x.1.1 (c.emap x q) S = 0) then
          Q x.1.1 (c.emap x q) * ∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^
            G.mult x.1.1 (c.emap x q) S else 0 := by
        rw [if_pos hcond]; exact mul_pos (hpos _ (c.emap x q)) hP
      refine lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun p : G.Production x.1.1 =>
          if (K - x.1.2 - 1 = 0 ↔ ∀ S, G.mult x.1.1 p S = 0) then
            Q x.1.1 p * ∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 p S else 0)
          (fun p _ => by
            split_ifs
            · exact mul_nonneg (hpos _ p).le (Finset.prod_nonneg fun S _ =>
                pow_nonneg (hnn _ S) _)
            · exact le_rfl) (Finset.mem_univ (c.emap x q)))
    refine ⟨?_, hH⟩
    have hden : ∏ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
        G.leafDepthMass Q (K - x.1.2 - 1) z.1 =
          ∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun S _ => ?_
      change ∏ _y : Fin (G.mult x.1.1 (c.emap x q) S), G.leafDepthMass Q (K - x.1.2 - 1) S = _
      exact Fin.prod_const _ _
    have hprod : ∏ c' : Σ S', Fin ((G.fullGrammar s K hnr).mult x q S'),
        Derivation.prob (G.fullConditionedRows s K hnr Q) (ch' c'.1 c'.2) =
          (∏ z : Σ S : V, Fin (G.mult x.1.1 (c.emap x q) S),
            Derivation.prob Q (GrammarCoarsening.relabel (c.ref_fst x q z)
              (c.forget (c.ref x q z).1 (ch' (c.ref x q z).1 (c.ref x q z).2)))) /
          ∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S := by
      refine (Fintype.prod_equiv (c.ref x q)
        (fun z => Derivation.prob (G.fullConditionedRows s K hnr Q)
          (ch' (c.ref x q z).1 (c.ref x q z).2)) _ fun z => rfl).symm.trans ?_
      refine (Finset.prod_congr rfl fun z _ => (hchild z).1).trans ?_
      refine (Finset.prod_div_distrib (f := fun _ => _) (g := fun _ => _)).trans ?_
      exact congrArg _ hden
    rw [Derivation.prob_node, Derivation.prob_node]
    change Q x.1.1 (c.emap x q) *
      (∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (c.emap x q) S) /
        G.leafDepthMass Q (K - x.1.2) x.1.1 * _ = _
    rw [hprod]
    have h1 := hP.ne'
    have h2 := hH.ne'
    field_simp
    rfl

/-- **The full depth limit keeps the law conditioned on every leaf at depth `K`.** For an
admissible grammar priced at a share vector and a full depth limit that is not refused, at every
positive charge `γ'` of the full skeleton: the offered law vector is a share vector pricing the
full skeleton to the conditioned rows, and the only one; and a derivation from its start has the
probability of its image in `G` (forgetting the depths) divided by the probability, under the
pricing of `G`, of every leaf at depth `K` from `s`. -/
theorem law_keeps_fullConditionedRows (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (K : ℕ)
    [NeZero K] (hnr : ¬ G.IsFullRefused s K) (γ' : (G.fullGrammar s K hnr).ProdFun)
    (hγ' : (G.fullGrammar s K hnr).IsPositiveCharge γ') :
    (∃ m' : (G.fullGrammar s K hnr).ProdFun, (G.fullShareRules s K hnr γ' γ m).law = some m' ∧
      (G.fullGrammar s K hnr).IsShareVector m' ∧
      (G.fullGrammar s K hnr).chart γ' m' = G.fullConditionedRows s K hnr (G.chart γ m) ∧
      ∀ m'' : (G.fullGrammar s K hnr).ProdFun, (G.fullGrammar s K hnr).IsShareVector m'' →
        (G.fullGrammar s K hnr).chart γ' m'' = G.fullConditionedRows s K hnr (G.chart γ m) →
          m'' = m') ∧
    ∀ τ' : (G.fullGrammar s K hnr).Derivation (G.fullStart s K hnr),
      τ'.prob (G.fullConditionedRows s K hnr (G.chart γ m)) =
        (GrammarCoarsening.relabel rfl
            ((G.fullForget s K hnr).forget (G.fullStart s K hnr) τ')).prob (G.chart γ m) /
          G.leafDepthMass (G.chart γ m) K s := by
  obtain ⟨-, hPos, -⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hfull := fullGrammar_isAdmissibleGrammar s hadm.activeCharge hnr
  refine ⟨keepsLaw_of_law_eq_lawShares hfull.productive hγ'
    (isProperLaw_fullConditionedRows hPos hnr)
    (isPositiveLaw_fullConditionedRows hPos hnr)
    (isSubcriticalLaw_fullConditionedRows hPos hnr) rfl, fun τ' => ?_⟩
  rw [prob_relabel]
  exact (prob_fullConditionedRows_forget s K hPos hnr τ').1

end Offer

/-! ### The conditioned law as a named law -/

section Door

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- Over the depth values of a child rule, a production of the copy `⟨R, d⟩` of the depth
replication kept by the full kept set raises the leaf-depth masses at the bounds `K − k` to the
power of its references: the result is the mass at the bound `K − d − 1` raised to the number of
references of the production it comes from. -/
theorem prod_leafDepthMass_pow_fullUnrolled_mult (Q : G.ProdFun) {K : ℕ} [NeZero K] {R : V}
    {d : Fin K} {e : (G.depthReplicate K).Production ⟨R, d⟩} (he : e ∈ G.fullMask K ⟨R, d⟩)
    (S : V) :
    ∏ k : Fin K, ENNReal.ofReal (G.leafDepthMass Q (K - k) S) ^
        (G.depthReplicate K).mult ⟨R, d⟩ e ⟨S, k⟩ =
      ENNReal.ofReal (G.leafDepthMass Q (K - d - 1) S) ^
        G.mult R (G.depthForgetProduction e) S := by
  have hne : ∀ k : Fin K, (k : ℕ) ≠ (d : ℕ) + 1 →
      (G.depthReplicate K).mult ⟨R, d⟩ e ⟨S, k⟩ = 0 := fun k hk =>
    G.depthReplicate_mult_of_ne (G.fullMask_subset K _ he) S k hk
  by_cases hd : (d : ℕ) + 1 < K
  · rw [Finset.prod_eq_single (⟨(d : ℕ) + 1, hd⟩ : Fin K) (fun k _ hk => by
      rw [hne k fun h => hk (Fin.ext h), pow_zero])
      (fun h => absurd (Finset.mem_univ _) h),
      G.depthReplicate_mult_succ hd (G.fullMask_subset K _ he) S, Nat.sub_sub]
    rfl
  · have hlast : K - (d : ℕ) - 1 = 0 := by omega
    have hm : G.mult R (G.depthForgetProduction e) S = 0 :=
      (fullForgetProduction_last_iff (x := ⟨R, d⟩) he).1 hlast S
    rw [hm, pow_zero]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [hne k (by have := k.isLt; omega), pow_zero]

variable (s : V) (K : ℕ) [NeZero K]

/-- On the full skeleton, the product over the rules of the leaf-depth masses at their remaining
bounds, raised to the references of a production of the copy `(R, d)`, is the mass at the bound
`K − d − 1` raised to the numbers of references of the production it comes from. Here the full
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem prod_leafDepthMass_pow_fullGrammar_mult (hnr : ¬ G.IsFullRefused s K) (Q : G.ProdFun)
    (x : G.FullRule s K hnr)
    (e : (G.fullGrammar s K hnr).Production x) :
    ∏ S : G.FullRule s K hnr, ENNReal.ofReal (G.leafDepthMass Q (K - S.1.2) S.1.1) ^
        (G.fullGrammar s K hnr).mult x e S =
      ∏ S : V, ENNReal.ofReal (G.leafDepthMass Q (K - x.1.2 - 1) S) ^
        G.mult x.1.1 (G.depthForgetProduction e.1) S := by
  have h := prod_pow_restrictToKept_mult (G.depthReplicate K) (depthStart s K) (G.fullMask K)
    (isMaskProductive_of_not_isFullRefused hnr) x e
    (fun y => ENNReal.ofReal (G.leafDepthMass Q (K - y.2) y.1))
  refine h.trans ?_
  change ∏ y : Σ _ : V, Fin K, ENNReal.ofReal (G.leafDepthMass Q (K - y.2) y.1) ^
    (G.depthReplicate K).mult x.1 e.1 y = _
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun S _ =>
    prod_leafDepthMass_pow_fullUnrolled_mult (R := x.1.1) (d := x.1.2) Q
      (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1 S

/-- The one-step recursion of the leaf-depth mass read on the full skeleton: at a surviving copy
`(R, d)` the masses at the bound `K − d − 1` below the productions the full skeleton keeps sum,
weighted by `Q`, to the mass at the bound `K − d`. Here the law `Q` is strictly positive, and the
full skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem sum_fullGrammar_leafDepthMass {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsFullRefused s K) (x : G.FullRule s K hnr) :
    ∑ e : (G.fullGrammar s K hnr).Production x, Q x.1.1 (G.depthForgetProduction e.1) *
        ∏ S : V, G.leafDepthMass Q (K - x.1.2 - 1) S ^
          G.mult x.1.1 (G.depthForgetProduction e.1) S =
      G.leafDepthMass Q (K - x.1.2) x.1.1 := by
  have hh := (leafDepthMass_pos hQ hnr x).ne'
  have h := sum_fullConditionedRows hnr Q x hh
  simp only [fullConditionedRows_apply] at h
  rwa [← Finset.sum_div, div_eq_one_iff_eq hh] at h

/-- **The tree total of the full skeleton is the leaf-depth mass**: at a strictly
positive law `Q` carried to every copy, the tree total from the surviving copy `(R, d)` of a
full depth limit that is not refused is the leaf-depth mass of `Q` at `R` and the depth
`K − d`. -/
theorem treeTotal_fullGrammar {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsFullRefused s K) (x : G.FullRule s K hnr) :
    NamedLaw.treeTotal (G := G.fullGrammar s K hnr)
        (fun x e => Q x.1.1 (G.depthForgetProduction e.1)) x
        =
      ENNReal.ofReal (G.leafDepthMass Q (K - x.1.2) x.1.1) := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  set w : ∀ T : G.FullRule s K hnr, (G.fullGrammar s K hnr).Production T → ℝ≥0∞ :=
    fun x e => ENNReal.ofReal (Q x.1.1 (G.depthForgetProduction e.1)) with hw
  set Y : G.FullRule s K hnr → ℝ≥0∞ := fun x => ENNReal.ofReal (G.leafDepthMass Q (K - x.1.2) x.1.1)
    with hY
  have hfix : ∀ x, TreeSystem.treeStep w Y x = Y x := by
    intro x
    rw [TreeSystem.treeStep_apply _ _, hY]
    simp only [prod_leafDepthMass_pow_fullGrammar_mult s K hnr Q x]
    rw [← sum_fullGrammar_leafDepthMass s K hQ hnr x, ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (hQ0 _ _)
        (Finset.prod_nonneg fun S _ => pow_nonneg (leafDepthMass_nonneg hQ0 _ S) _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (hQ0 _ _), ENNReal.ofReal_prod_of_nonneg fun S _ =>
      pow_nonneg (leafDepthMass_nonneg hQ0 _ S) _]
    simp only [ENNReal.ofReal_pow (leafDepthMass_nonneg hQ0 _ _)]
    rfl
  have key : ∀ n : ℕ, ∀ x : G.FullRule s K hnr, K - (x.1.2 : ℕ) ≤ n → TreeSystem.treeTotal w x = Y x
      := by
    intro n
    induction n with
    | zero => intro x hx; have := x.1.2.isLt; omega
    | succ n ih =>
      intro x hx
      rw [← congrFun (TreeSystem.treeStep_treeTotal w) x, ← hfix x,
        TreeSystem.treeStep_apply _ _, TreeSystem.treeStep_apply _ _]
      refine Finset.sum_congr rfl fun e _ => congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
      by_cases hm : (G.fullGrammar s K hnr).mult x e S = 0
      · rw [hm, pow_zero, pow_zero]
      · have hd : (S.1.2 : ℕ) = (x.1.2 : ℕ) + 1 := (depthReplicate_mult_ne_zero
          (G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1)
          (y := S.1) hm).1
        rw [ih S (by omega)]
  exact key _ x le_rfl

/-- **The size-weighted total of the full skeleton is at most that of `G`**: forgetting the depths
sends the derivations from a surviving copy `(R, d)` injectively to derivations of `G` from `R`,
keeping their size and the product of the carried weights. Here the full skeleton from the start `s`
is not refused at the bound `K ≥ 1`. -/
theorem sizeTotal_fullGrammar_le (hnr : ¬ G.IsFullRefused s K) (Q : G.ProdFun)
    (x : G.FullRule s K hnr) :
    NamedLaw.sizeTotal (G := G.fullGrammar s K hnr)
        (fun x e => Q x.1.1 (G.depthForgetProduction e.1)) x
        ≤
      NamedLaw.sizeTotal Q x.1.1 := by
  set c := G.fullForget s K hnr with hc
  have hinj : Function.Injective (c.forget x) := fullForget_forget_injective G s K hnr x
  have hval : ∀ t : (G.fullGrammar s K hnr).Derivation x,
      (nodeCount (c.forget x t) : ℝ≥0∞) * ENNReal.ofReal ((c.forget x t).prob Q) =
        (nodeCount t : ℝ≥0∞) *
          ENNReal.ofReal (Derivation.prob (G := G.fullGrammar s K hnr)
            (fun x e => Q x.1.1 (G.depthForgetProduction e.1)) t) := by
    intro t
    have h2 : nodeCount (c.forget x t) = nodeCount t :=
      (Derivation.card_uses _).symm.trans
        (((congrArg Multiset.card (GrammarCoarsening.Coarsening.uses_forget c x t)).trans
          (Multiset.card_map _ _)).trans (Derivation.card_uses t))
    rw [h2]
    exact congrArg (fun r => (nodeCount t : ℝ≥0∞) * ENNReal.ofReal r)
      (GrammarCoarsening.Coarsening.prob_forget c Q t)
  exact (tsum_congr hval).symm.trans_le (ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun τ : G.Derivation x.1.1 => (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q)))

/-- **The law conditioned on every leaf at depth `K` is a named law.** On an admissible grammar
priced at a share vector, with the full depth limit not refused: the weights `P(p|R)` of the
pricing output carried to every copy of the full skeleton are strictly positive, their tree
total at the copy `(R, d)` is the probability that a derivation from `R` has every leaf at depth
`K − d`, their named law is the conditioned law `fullConditionedRows`, and their size-weighted
total is finite from every copy. -/
theorem full_namedLaw_door (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hnr : ¬ G.IsFullRefused s K) :
    (∀ x (e : (G.fullGrammar s K hnr).Production x),
        0 < G.chart γ m x.1.1 (G.depthForgetProduction e.1))
        ∧
    (∀ x, NamedLaw.treeTotal (G := G.fullGrammar s K hnr)
        (fun x e => G.chart γ m x.1.1 (G.depthForgetProduction e.1)) x =
      ENNReal.ofReal (G.leafDepthMass (G.chart γ m) (K - x.1.2) x.1.1)) ∧
    (G.fullGrammar s K hnr).namedRows (fun x e => G.chart γ m x.1.1 (G.depthForgetProduction e.1)) =
      G.fullConditionedRows s K hnr (G.chart γ m) ∧
    ∀ x, NamedLaw.sizeTotal (G := G.fullGrammar s K hnr)
      (fun x e => G.chart γ m x.1.1 (G.depthForgetProduction e.1)) x ≠ ⊤ := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hZ := treeTotal_fullGrammar s K hPpos hnr
  have hP0 : ∀ R p, 0 ≤ G.chart γ m R p := fun R p => (hPpos R p).le
  refine ⟨fun x e => hPpos _ _, hZ, ?_, fun x => ne_top_of_le_ne_top
    (tsum_nodeCount_mul_ofReal_prob_ne_top hPr hPsub x.1.1)
    (sizeTotal_fullGrammar_le s K hnr (G.chart γ m) x)⟩
  have hω : ∀ (x : G.FullRule s K hnr) (e : (G.fullGrammar s K hnr).Production x),
      0 ≤ G.chart γ m x.1.1 (G.depthForgetProduction e.1) := fun x e => hP0 _ _
  funext x e
  rw [NamedLaw.namedRows_apply_treeTotal _ hω, hZ x]
  simp only [hZ]
  rw [prod_leafDepthMass_pow_fullGrammar_mult s K hnr (G.chart γ m) x e]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (leafDepthMass_nonneg hP0 _ _)]
  rfl

end Door

end Skeleton

end PricedGrammars
