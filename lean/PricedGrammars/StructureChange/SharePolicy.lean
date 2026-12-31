/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.CarriedTriple
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The shares a structure change hands on

A structure change produces a new skeleton `G'`, and the new skeleton must be priced at a share
vector. This file names the generic machinery that chooses that share vector, independent of the
particular change.

* **Rescaling rows to the production count.** A positive production function `f` on `G'` becomes
  a share vector by multiplying each row by one factor so that the row sums to the rule's
  production count: `n_R · f(p) / Σ_q f(q)`.
* **The law-keeping share vector.** Given target rows `Q` on `G'` and a charge `γ`, the share
  vector whose pricing is `Q` is `chartInv γ Q`, the chart's read-off of `Q` (the chart is the
  correspondence between share vectors and safe laws: it prices shares to a law and reads a law
  off as shares); on a productive skeleton, for proper, strictly positive, subcritical
  `Q`, it is a share vector, its chart is `Q`, and it is the only share vector with that chart.
* **Four ways to choose.** A change offers at most two vectors of its own: one carrying the old
  shares (the *keep* vector) and one keeping the old law (the *law* vector). A caller chooses
  among four policies: keep (falling back to equal shares where the change offers no keep
  vector), law (refused where the change offers none), equal shares, or a given vector (refused
  unless it is a share vector).
* **The pricing bases.** Three fixed bases — the unit base (equal shares at the unit charge), the
  flat base (the share vector of the tuned Boltzmann law at the unit charge) and the
  effective-number base (equal shares at the charge that is the reciprocal of the effective number
  of choices a production commits to outside its component) — have shares that can be recomputed on
  any skeleton.

## Main definitions

* `Skeleton.rescaleRows` — `n_R · f(p) / Σ_q f(q)`; junk `0` on a zero-sum row.
* `Skeleton.lawShares` — the chart's read-off of target rows at a charge.
* `Skeleton.SharePolicy` — keep, law, equal, or a given production function.
* `Skeleton.ShareRules` — a change's optional keep vector and optional law vector.
* `Skeleton.ShareRules.IsSafe` — both offered vectors, where present, are share vectors.
* `Skeleton.handOn` — the vector handed on under a policy, or `none` when refused.
* `Skeleton.PricingBase`, `Skeleton.baseShares` — the three fixed bases and their
  shares recomputed on a skeleton.
* `StructureChange.withShares` — a change with its shares replaced.

## Main results

* `Skeleton.isShareVector_rescaleRows` — rescaled rows of a positive function are a share vector;
  `rescaleRows_of_isShareVector` — rescaling fixes a share vector; `rescaleRows_smul_row` — a
  nonzero per-row factor is invisible.
* `Skeleton.isShareVector_lawShares`, `Skeleton.chart_lawShares` — on a productive skeleton at a
  positive charge, for proper, strictly positive, subcritical rows: a share vector, with chart equal
  to the rows (uniqueness is `ImportedLaw.eq_chartInv_of_chart_eq`); `lawShares_chart` — on a
  productive skeleton at a positive charge, the law vector of the pricing of a share vector is that
  share vector.
* `Skeleton.handOn_keep_none`, `handOn_keep_some`, `handOn_law`, `handOn_equal`,
  `handOn_given_of_isShareVector`, `handOn_given_of_not` — the policies unfolded.
* `Skeleton.isShareVector_of_handOn_eq_some` — every handed-on vector is a share vector
  when the change's own vectors are.
* `Skeleton.isShareVector_baseShares_unit`,
  `Skeleton.isShareVector_baseShares_effectiveNumber` — the unit and effective-number bases
  recomputed on any skeleton are share vectors.
* `Skeleton.handOn_safe` — for an offer whose own vectors are share vectors, on a
  productive skeleton at a positive charge: every handed-on vector is a share vector at which the
  from-zero solve is a fixed point and the pricing output is proper, strictly positive and
  subcritical; KEEP and EQUAL are never refused; a given production function is handed on exactly
  when it is a share vector.
* `Skeleton.keepsLaw_of_law_eq_lawShares` — on a productive skeleton at a positive charge, an offer
  whose law vector is the chart's read-off of a proper, strictly positive, subcritical law keeps
  that law: it is a share vector, its pricing is the law, and it is the only share vector so priced.

## Modeling decisions

* **Shares only.** Every object here is a share vector or a production function to be rescaled
  into one. Target rows enter only through `lawShares`, the chart's
  read-off, and the installed object is that share vector, never the rows.
* **Refusal is `none`.** `handOn` returns `Option`: `none` exactly when the policy is law and the
  change offers no law vector, or the policy is a given vector that is not a share vector.
* **Keep falls back to equal shares.** Where a change offers no keep vector, the keep policy hands
  on equal shares.
* **The bases are functions of the skeleton.** `baseShares` reads only the skeleton and the start
  (the flat base needs the start to tune its expected size); the charge each base pairs with is
  the family's business, not this file's.
* **General universes.** Everything is stated over `V : Type*` with `[Fintype V]`; the bases and
  `lawShares` additionally need `[DecidableEq V]` (the chart's read-off `chartInv` does).

## Scope

The generic layer only. No change-specific keep or law vector is defined here, and no statement
about a particular change (round trips, the law carried along a derivation map, agreement of keep
and law) is proved. `isShareVector_lawShares` and `chart_lawShares` are the chart bijection read at
one target; that the target rows of a given change are proper, positive and subcritical is that
change's own obligation. The flat base is a share vector only where its rows are safe; no
unconditional safety lemma for it is claimed. No rule handing a base on in place of a policy's
vector, and no change carrying the handed-on shares, is defined here; the relation of `rescaleRows`
to the face's own share vector on a closed face (`Skeleton.faceMult`) is not stated here.

## Tags

share vector, chart, read-off, row rescaling, structure change, closed face
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Rescale

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Rows rescaled to the production count**: each row of `f` multiplied by one factor so that it
sums to the rule's production count, `n_R · f(p) / Σ_q f(q)`. JUNK VALUE: `0` on a row whose sum
is `0`. -/
noncomputable def rescaleRows (f : G.ProdFun) : G.ProdFun :=
  fun R p => (G.n R : ℝ) * f R p / ∑ q : G.Production R, f R q

/-- Unfolding the row rescaling. -/
theorem rescaleRows_apply (f : G.ProdFun) (R : V) (p : G.Production R) :
    G.rescaleRows f R p = (G.n R : ℝ) * f R p / ∑ q : G.Production R, f R q := rfl

variable {G}

/-- **Rescaled rows of a positive function form a share vector.** -/
theorem isShareVector_rescaleRows {f : G.ProdFun} (hf : G.IsUnnormalizedShares f) :
    G.IsShareVector (G.rescaleRows f) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · have hn : (0 : ℝ) < G.n R := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨p⟩
    have hs : 0 < ∑ q : G.Production R, f R q :=
      Finset.sum_pos (fun q _ => hf R q) ⟨p, Finset.mem_univ _⟩
    exact div_pos (mul_pos hn (hf R p)) hs
  · obtain ⟨p⟩ := G.nonempty R
    have hs : 0 < ∑ q : G.Production R, f R q :=
      Finset.sum_pos (fun q _ => hf R q) ⟨p, Finset.mem_univ _⟩
    simp only [rescaleRows]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hs.ne', mul_one]

/-- **A row already summing to its production count is left unchanged.** -/
theorem rescaleRows_of_sum_eq {f : G.ProdFun} {R : V}
    (hsum : ∑ q : G.Production R, f R q = G.n R) (p : G.Production R) :
    G.rescaleRows f R p = f R p := by
  rw [rescaleRows_apply, hsum,
    mul_div_cancel_left₀ _ (by exact_mod_cast (G.n_ne_zero R) : (G.n R : ℝ) ≠ 0)]

/-- **Rescaling fixes a share vector.** -/
theorem rescaleRows_of_isShareVector {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.rescaleRows m = m := by
  funext R p
  exact rescaleRows_of_sum_eq (hm.2 R) p

/-- **A per-row factor is invisible to the rescaling**: multiplying every entry of row `R` by a
nonzero `c R` leaves the rescaled rows unchanged. -/
theorem rescaleRows_smul_row (f : G.ProdFun) {c : V → ℝ} (hc : ∀ R, c R ≠ 0) :
    G.rescaleRows (fun R p => c R * f R p) = G.rescaleRows f := by
  funext R p
  simp only [rescaleRows_apply]
  rw [← Finset.mul_sum, mul_left_comm, mul_div_mul_left _ _ (hc R)]

end Rescale

section Law

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The law-keeping share vector** of target rows `Q` at a charge `γ`: the chart's read-off
`chartInv γ Q` of `Q`. The installed object is this share vector; the rows `Q` only name the target
law. JUNK VALUE: the junk of `chartInv` (`0` where the expected charge `Γ̄^γ_Q` of the
law `Q` vanishes). -/
noncomputable def lawShares (γ Q : G.ProdFun) : G.ProdFun := G.chartInv γ Q

/-- Unfolding the law-keeping share vector. -/
theorem lawShares_eq_chartInv (γ Q : G.ProdFun) : G.lawShares γ Q = G.chartInv γ Q := rfl

variable {G}

/-- **The law-keeping share vector is a share vector**: on a productive skeleton, at
a positive charge, for proper, strictly positive, subcritical rows `Q`. -/
theorem isShareVector_lawShares (hG : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : G.IsShareVector (G.lawShares γ Q) :=
  ((ChargedChartBijection.chart_bijection G hG γ hγ).2.1 Q hQ hpos hsub).1

/-- **The law-keeping share vector prices to its target**: on a productive skeleton,
at a positive charge, for proper, strictly positive, subcritical rows `Q`, the pricing of
`lawShares γ Q` is `Q`. It is the only share vector priced to `Q`
(`ImportedLaw.eq_chartInv_of_chart_eq`). -/
theorem chart_lawShares (hG : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : G.chart γ (G.lawShares γ Q) = Q :=
  ((ChargedChartBijection.chart_bijection G hG γ hγ).2.1 Q hQ hpos hsub).2.1

/-- **The law vector of a share vector's own pricing is that share vector.** Here `G` is productive
and `γ` a positive charge. -/
theorem lawShares_chart (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) : G.lawShares γ (G.chart γ m) = m :=
  ChargedChartBijection.chartInv_chart hG hγ hm

end Law

section Policy

variable {V : Type*} [Fintype V]

/-- **The four share policies** on a skeleton `G`: carry the old shares by the change's own rule
(`keep`), keep the old law (`law`), equal shares (`equal`), or a production function the caller
supplies (`given`). -/
inductive SharePolicy (G : Skeleton V) : Type _
  /-- Carry the old shares by the change's own rule; equal shares where it has none. -/
  | keep
  /-- The share vector at which the pricing is the old law carried along the change. -/
  | law
  /-- Equal shares. -/
  | equal
  /-- A production function supplied by the caller, accepted only if it is a share vector. -/
  | given (m : G.ProdFun)

/-- **What a change offers** on the new skeleton `G`: its keep vector and its law vector, each
where it has one. -/
structure ShareRules (G : Skeleton V) : Type _ where
  /-- The old shares carried by the change's own rule, where the change has one. -/
  keep : Option G.ProdFun
  /-- The share vector keeping the old law, where one exists. -/
  law : Option G.ProdFun

/-- **The offered vectors are share vectors**: the keep vector and the law vector, where present,
are share vectors of `G`. -/
def ShareRules.IsSafe {G : Skeleton V} (r : ShareRules G) : Prop :=
  (∀ m ∈ r.keep, G.IsShareVector m) ∧ ∀ m ∈ r.law, G.IsShareVector m

open Classical in
/-- **The shares handed on** under a policy, or `none` when the policy is refused: keep hands on
the change's keep vector, falling back to equal shares where it has none; law hands on the law
vector and is refused where there is none; equal hands on equal shares; a given function is
handed on if it is a share vector and refused otherwise. -/
noncomputable def handOn {G : Skeleton V} (r : ShareRules G) :
    SharePolicy G → Option G.ProdFun
  | .keep => some (r.keep.getD G.equalShares)
  | .law => r.law
  | .equal => some G.equalShares
  | .given m => if G.IsShareVector m then some m else none

variable {G : Skeleton V} (r : ShareRules G)

/-- Keep with no keep vector hands on equal shares. -/
theorem handOn_keep_none (h : r.keep = none) : handOn r .keep = some G.equalShares := by
  simp [handOn, h]

/-- Keep with a keep vector hands it on. -/
theorem handOn_keep_some {m : G.ProdFun} (h : r.keep = some m) : handOn r .keep = some m := by
  simp [handOn, h]

/-- Law hands on the law vector, and is refused exactly where there is none. -/
theorem handOn_law : handOn r .law = r.law := rfl

/-- Equal hands on equal shares. -/
theorem handOn_equal : handOn r .equal = some G.equalShares := rfl

/-- A given share vector is handed on. -/
theorem handOn_given_of_isShareVector {m : G.ProdFun} (hm : G.IsShareVector m) :
    handOn r (.given m) = some m := by
  simp [handOn, hm]

/-- A given function that is not a share vector is refused. -/
theorem handOn_given_of_not {m : G.ProdFun} (hm : ¬ G.IsShareVector m) :
    handOn r (.given m) = none := by
  simp [handOn, hm]

/-- **Every handed-on vector is a share vector** when the change's own vectors are. -/
theorem isShareVector_of_handOn_eq_some {r : ShareRules G} (hr : r.IsSafe)
    {π : SharePolicy G} {m : G.ProdFun} (h : handOn r π = some m) : G.IsShareVector m := by
  cases π with
  | keep =>
    cases hk : r.keep with
    | none =>
      rw [handOn_keep_none r hk, Option.some.injEq] at h
      exact h ▸ isShareVector_equalShares
    | some k =>
      rw [handOn_keep_some r hk, Option.some.injEq] at h
      exact h ▸ hr.1 k hk
  | law => exact hr.2 m h
  | equal =>
    rw [handOn_equal, Option.some.injEq] at h
    exact h ▸ isShareVector_equalShares
  | given m' =>
    by_cases hm' : G.IsShareVector m'
    · rw [handOn_given_of_isShareVector r hm', Option.some.injEq] at h
      exact h ▸ hm'
    · rw [handOn_given_of_not r hm'] at h
      exact absurd h (by simp)

end Policy

section Bases

variable {V : Type*} [Fintype V]

/-- **The three fixed pricing bases**: the unit base (equal shares at the unit charge), the flat
base (the share vector of the tuned Boltzmann law at the unit charge, whose expected size is the
unit base's) and the effective-number base (equal shares at the charge that is the reciprocal of
the effective number of choices a production commits to outside its component). -/
inductive PricingBase : Type
  /-- Equal shares at the unit charge. -/
  | unit
  /-- The tuned Boltzmann law's share vector at the unit charge. -/
  | flat
  /-- Equal shares at the effective-number charge. -/
  | effectiveNumber

variable [DecidableEq V] (G : Skeleton V)

/-- **The shares of a fixed base, computed on the skeleton `G` from the start `s`**: equal shares
for the unit base, `boltzmannShares G s` for the flat base, and the base's shares
(equal shares) for the effective-number base. JUNK VALUE: the flat base
inherits the junk of `boltzmannShares` (that of `chartInv`). -/
noncomputable def baseShares (s : V) : PricingBase → G.ProdFun
  | .unit => G.equalShares
  | .flat => G.boltzmannShares s
  | .effectiveNumber => G.diversityBase.shares

variable {G}

/-- The unit base's shares form a share vector. -/
theorem isShareVector_baseShares_unit (s : V) : G.IsShareVector (G.baseShares s .unit) :=
  isShareVector_equalShares

/-- The effective-number base's shares form a share vector. -/
theorem isShareVector_baseShares_effectiveNumber (s : V) :
    G.IsShareVector (G.baseShares s .effectiveNumber) :=
  isShareVector_equalShares

variable (G)

variable {G}

end Bases

end Skeleton

namespace StructureChange

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {s : V}
  {G' : Skeleton V'} {s' : V'}

/-- **A change with its shares replaced** by `m'`; the origin, charge, tree map and start values
are unchanged. -/
def withShares (chg : StructureChange G s G' s') (m' : G'.ProdFun) : StructureChange G s G' s' :=
  { chg with shares := m' }

/-- The shares of a change with its shares replaced are the given ones. -/
@[simp]
theorem withShares_shares (chg : StructureChange G s G' s') (m' : G'.ProdFun) :
    (chg.withShares m').shares = m' := rfl

/-- Replacing the shares keeps the charge. -/
@[simp]
theorem withShares_charge (chg : StructureChange G s G' s') (m' : G'.ProdFun) :
    (chg.withShares m').charge = chg.charge := rfl

/-- Replacing the shares keeps the tree map. -/
@[simp]
theorem withShares_treeMap (chg : StructureChange G s G' s') (m' : G'.ProdFun) :
    (chg.withShares m').treeMap = chg.treeMap := rfl

/-- Replacing the shares keeps the start values at rules with no origin. -/
@[simp]
theorem withShares_newRuleStart (chg : StructureChange G s G' s') (m' : G'.ProdFun) :
    (chg.withShares m').newRuleStart = chg.newRuleStart := rfl

/-- Replacing the shares keeps the origin map. -/
@[simp]
theorem withShares_toGrammarChange (chg : StructureChange G s G' s') (m' : G'.ProdFun) :
    (chg.withShares m').toGrammarChange = chg.toGrammarChange := rfl

end StructureChange

/-- **Every vector a safe offer hands on is a share vector at which the skeleton prices safely.**
On a productive skeleton at a positive charge, for an offer whose keep and law vectors
(where present) are share vectors: whatever the policy, the handed-on vector is a share vector,
the from-zero solve at it is a fixed point, and the pricing output at it is proper, strictly
positive and subcritical; KEEP and EQUAL are never refused; a given production function is handed
on when it is a share vector and refused otherwise. -/
theorem Skeleton.handOn_safe {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hp : G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {r : G.ShareRules} (hr : r.IsSafe) : (∀ (π :
    G.SharePolicy) (m' : G.ProdFun), PricedGrammars.Skeleton.handOn r π = Option.some
    m' → G.IsShareVector m' ∧ G.IsNonnegFixedPoint γ m' (G.chargedLfp γ m')
        ∧ G.IsProperLaw
    (G.chart γ m') ∧ G.IsPositiveLaw (G.chart γ m') ∧ G.IsSubcriticalLaw (G.chart γ m')) ∧ (∃ m',
    PricedGrammars.Skeleton.handOn r
    PricedGrammars.Skeleton.SharePolicy.keep = Option.some m') ∧ (∃ m',
    PricedGrammars.Skeleton.handOn r
    PricedGrammars.Skeleton.SharePolicy.equal = Option.some m') ∧ (∀ (m' :
    G.ProdFun), G.IsShareVector m' → PricedGrammars.Skeleton.handOn r
    (PricedGrammars.Skeleton.SharePolicy.given m') = Option.some m') ∧ ∀ (m' :
    G.ProdFun), ¬G.IsShareVector m' → PricedGrammars.Skeleton.handOn r
    (PricedGrammars.Skeleton.SharePolicy.given m') = Option.none := by
  refine ⟨fun π m' h => ?_, ⟨_, rfl⟩, ⟨_, rfl⟩, fun m' hm' => handOn_given_of_isShareVector r hm',
    fun m' hm' => handOn_given_of_not r hm'⟩
  have hm' := isShareVector_of_handOn_eq_some hr h
  exact ⟨hm',
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm'.1 hp,
    ChargedChartBijection.chart_mem hp hγ hm'⟩

/-- **An offer whose law vector is the chart's read-off of a safe law keeps that law.** On a
productive skeleton at a positive charge, when the offered law vector is `lawShares γ Q`
for a proper, strictly positive, subcritical `Q`, it is a share vector, its pricing is `Q`, and it
is the only share vector priced to `Q`. -/
theorem Skeleton.keepsLaw_of_law_eq_lawShares {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hp : G.Productive)
    {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hP : G.IsProperLaw Q) (hPos : G.IsPositiveLaw Q)
    (hSub : G.IsSubcriticalLaw Q) {r : G.ShareRules} (h : r.law = Option.some (G.lawShares γ Q)) :
    ∃ m', r.law = Option.some m' ∧ G.IsShareVector m' ∧ G.chart γ m' = Q ∧ ∀ (m'' : G.ProdFun),
    G.IsShareVector m'' → G.chart γ m'' = Q → m'' = m' :=
  ⟨_, h, isShareVector_lawShares hp hγ hP hPos hSub, chart_lawShares hp hγ hP hPos hSub,
    fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hp hγ hm hc⟩

end PricedGrammars
