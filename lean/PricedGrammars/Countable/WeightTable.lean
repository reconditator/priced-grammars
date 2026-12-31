/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Countable.FamilyOfALaw

/-!
# The live part of a weight table on a countable skeleton, and its door

A *weight table* `ω` on a countable skeleton gives every production a value in `[0, ∞]`; its tree
total `Z_ω` is the least solution of the tree system of `ω`. From a start `s`, a rule is *live* when
`s` reaches it through productions of nonzero weight. Where every live rule has nonzero tree total,
the *live part* — the live rules with their productions of nonzero weight, references restricted to
the live rules — is a countable skeleton, its tree total is `Z_ω` at every live rule, and where
`Z_ω` is also finite there the *named law* of `ω` on the live part is defined. The door: the live
part is productive and preconditioned at `s`, the named law is strictly positive and finishes, and
at every charge of the live part with a charge floor under which the named law has finite expected
charge, exactly one exact share profile prices to it, its exact read-off.

The live part of the countable layer is the narrowed live part `CountableSkeleton.narrowPart`
(module `PricedGrammars.Countable.NarrowPart`): the kept rules, reached through productions of
positive weight whose every child can finish, each with those productions. `livePart` is the
constructor from which it is formed, `narrowPart ω s hs` being `livePart` of the productive table
of `ω`, where the start's tree total is nonzero; the lemmas here are the constructor's own, and
the narrowed theory instantiates them at the productive table.

## Main definitions

* `CountableSkeleton.IsLive` — the rules reached from the start through productions of nonzero
  weight.
* `CountableSkeleton.livePart`, `CountableSkeleton.liveTable`, `CountableSkeleton.liveStart` — the
  live-part constructor, the table read on it, and its start.
* `CountableSkeleton.liveLaw` — the named law of the table on the constructor's part.

## Main results

* `CountableSkeleton.extinctionVector_liveTable` — the tree total on the live part is `Z_ω` at
  every live rule (where every live rule has nonzero tree total).
* `CountableSkeleton.liveLaw_rows_apply` — the named law on the live part has the rows
  `ω(p)·Π_S Z_ω(S)^{c_p(S)}/Z_ω(R)` of the named law of `ω`.
* `CountableSkeleton.productive_livePart`, `CountableSkeleton.isPreconditioned_livePart` — the live
  part is productive and preconditioned at the start.
* `CountableSkeleton.door_liveLaw` — the door: where `Z_ω` is finite and nonzero at every live
  rule, the named law on the live part is strictly positive and finishes, and at every charge of
  the live part with a charge floor and finite expected charge of the named law, a share vector is
  an exact share profile pricing to the named law iff it is the named law's exact read-off.

## Modeling decisions

* **Nonzero tree totals on the live part.** A countable skeleton has a production at every rule;
  a live rule of nonzero tree total has a production of nonzero weight, so the hypothesis `h0`
  that every live rule has nonzero tree total is what makes the live part a countable skeleton. It
  reads "every rule of the live part has a derivation of nonzero weight". It is the constructor's
  formation condition: at the productive table of `ω` it holds wherever the start's tree total is
  nonzero (`CountableSkeleton.extinctionVector_ne_zero_of_isLive_productiveTable`), and that is how
  the narrowed live part is formed.
* **The pricing of the named law** is the chart of the live part (`CountableSkeleton.chart`) at a
  charge of the live part: a charge on the kept productions, any charge with a floor.
* **Nothing is installed.** The named law is a law read off the table; the exact profile that
  prices it is a theorem, not a construction.

## Scope

The door asks for a charge floor on the live part and finite expected charge of the named law
there; both are hypotheses, not derived from the table. The named law is not built where some live
tree total is `0` or `⊤`. The size-weighted total of the table is not used: finishing of the named
law comes from finite tree totals.

## Tags

weight table, live part, named law, tree total, chart, exact profile, door share vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### The live part -/

/-- A rule is **live** for a weight table `ω` from a start `s` when the start reaches it through
productions of nonzero weight. -/
def IsLive (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) : V → Prop :=
  Relation.ReflTransGen (fun R S => ∃ p : G.Production R, ω R p ≠ 0 ∧ G.mult R p S ≠ 0) s

variable {G}

/-- The start is live. -/
theorem isLive_self (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) : G.IsLive ω s s :=
  Relation.ReflTransGen.refl

/-- A reference of a production of nonzero weight at a live rule is live. -/
theorem IsLive.of_mult {ω : ∀ R, G.Production R → ℝ≥0∞} {s R S : V} (hR : G.IsLive ω s R)
    {p : G.Production R} (hp : ω R p ≠ 0) (hS : G.mult R p S ≠ 0) : G.IsLive ω s S :=
  hR.tail ⟨p, hp, hS⟩

/-- A rule of nonzero tree total has a production of nonzero weight. -/
theorem exists_ne_zero_of_extinctionVector_ne_zero {ω : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h : G.extinctionVector ω R ≠ 0) : ∃ p, ω R p ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h ?_
  rw [← generatingMap_extinctionVector, generatingMap_apply]
  exact ENNReal.tsum_eq_zero.mpr fun p => by rw [hne p, zero_mul]

variable (G) in
/-- **The live part** of a weight table `ω` from a start `s`: the live rules, each with its
productions of nonzero weight, and the references of each restricted to the live rules. It is a
countable skeleton when every live rule has nonzero tree total (`h0`), which gives it a production
of nonzero weight. This is the constructor of the narrowed live part (`narrowPart`, the live part
of the countable layer), formed at the productive table of `ω`; `h0` is its formation condition. -/
def livePart (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (h0 : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0) :
    CountableSkeleton {R // G.IsLive ω s R} where
  Production R := {p : G.Production R.1 // ω R.1 p ≠ 0}
  countable _ := inferInstance
  nonempty R := by
    obtain ⟨p, hp⟩ := exists_ne_zero_of_extinctionVector_ne_zero (h0 R.1 R.2)
    exact ⟨⟨p, hp⟩⟩
  mult R p := (G.mult R.1 p.1).subtypeDomain (G.IsLive ω s)

variable (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
  (h0 : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0)

/-- **The weight table read on its live part**: the weight of every kept production. The narrowed
table `narrowTable` is this read at the productive table. -/
def liveTable : ∀ R, (G.livePart ω s h0).Production R → ℝ≥0∞ := fun R p => ω R.1 p.1

/-- The start, as a rule of the live part. Statements on the narrowed live part spell its start as
this at the productive table. -/
def liveStart : {R // G.IsLive ω s R} := ⟨s, isLive_self ω s⟩

/-- The weight table is nonzero on every production its live part keeps. Here every live rule has
nonzero tree total. -/
theorem liveTable_ne_zero (R : {R // G.IsLive ω s R}) (p : (G.livePart ω s h0).Production R) :
    G.liveTable ω s h0 R p ≠ 0 :=
  p.2

/-- The live part is preconditioned at the start: every live rule is reached from the start inside
the live part. Here every live rule has nonzero tree total. -/
theorem isPreconditioned_livePart :
    (G.livePart ω s h0).IsPreconditioned (G.liveStart ω s) := by
  rintro ⟨R, hR⟩
  induction hR with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨p, hp, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨⟨p, hp⟩, hc⟩

/-- On a production of nonzero weight at a live rule, the product over the restricted reference
multiset is the product over the reference multiset. Here every live rule has nonzero tree total. -/
theorem prod_livePart_mult (R : {R // G.IsLive ω s R}) (p : (G.livePart ω s h0).Production R)
    (g : V → ℝ≥0∞) :
    ((G.livePart ω s h0).mult R p).prod (fun S k => g S.1 ^ k) =
      (G.mult R.1 p.1).prod (fun S k => g S ^ k) :=
  Finsupp.prod_subtypeDomain_index (h := fun S k => g S ^ k) fun _ hS =>
    R.2.of_mult p.2 (Finsupp.mem_support_iff.mp hS)

/-- **The tree total on the live part is the tree total of `ω`** at every live rule. Here every live
rule has nonzero tree total. -/
theorem extinctionVector_liveTable (R : {R // G.IsLive ω s R}) :
    (G.livePart ω s h0).extinctionVector (G.liveTable ω s h0) R = G.extinctionVector ω R.1 := by
  have hle : (G.livePart ω s h0).extinctionVector (G.liveTable ω s h0) ≤
      fun R => G.extinctionVector ω R.1 := by
    refine extinctionVector_le_of_generatingMap_le fun R => ?_
    rw [generatingMap_apply]
    calc ∑' p : (G.livePart ω s h0).Production R, G.liveTable ω s h0 R p *
          ((G.livePart ω s h0).mult R p).prod (fun S k => G.extinctionVector ω S.1 ^ k)
        = ∑' p : {p : G.Production R.1 // ω R.1 p ≠ 0},
            ω R.1 p.1 * (G.mult R.1 p.1).prod (fun S k => G.extinctionVector ω S ^ k) :=
          tsum_congr fun p => by rw [prod_livePart_mult]; rfl
      _ ≤ ∑' p, ω R.1 p * (G.mult R.1 p).prod (fun S k => G.extinctionVector ω S ^ k) :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun p => ω R.1 p * (G.mult R.1 p).prod (fun S k => G.extinctionVector ω S ^ k))
      _ = G.extinctionVector ω R.1 := by
          rw [← generatingMap_apply, generatingMap_extinctionVector]
  refine le_antisymm (hle R) ?_
  classical
  let z : V → ℝ≥0∞ := fun S => if h : G.IsLive ω s S then
    (G.livePart ω s h0).extinctionVector (G.liveTable ω s h0) ⟨S, h⟩ else G.extinctionVector ω S
  have hzZ : z ≤ G.extinctionVector ω := fun S => by
    simp only [z]
    split_ifs with h
    · exact hle ⟨S, h⟩
    · exact le_rfl
  have hfix : G.generatingMap ω z ≤ z := fun S => by
    by_cases h : G.IsLive ω s S
    · simp only [z, dif_pos h]
      rw [generatingMap_apply, ← tsum_subtype_eq_of_support_subset
        (s := {p : G.Production S | ω S p ≠ 0}) fun p hp => ?_]
      · refine le_of_eq ((tsum_congr fun p => ?_).trans (congrFun
          (generatingMap_extinctionVector (G := G.livePart ω s h0) (G.liveTable ω s h0)) ⟨S, h⟩))
        change ω S p.1 * _ = ω S p.1 * _
        congr 1
        refine (prod_livePart_mult ω s h0 ⟨S, h⟩ p _).symm.trans
          (Finsupp.prod_congr fun T _ => ?_)
        rw [dif_pos T.2]
      · intro h0p
        rw [Function.mem_support] at hp
        exact hp (by rw [h0p, zero_mul])
    · calc G.generatingMap ω z S ≤ G.generatingMap ω (G.extinctionVector ω) S :=
            (G.generatingMap ω).monotone hzZ S
        _ = G.extinctionVector ω S := congrFun (generatingMap_extinctionVector ω) S
        _ = z S := by simp only [z, dif_neg h]
  have := extinctionVector_le_of_generatingMap_le hfix R.1
  simpa [z, dif_pos R.2] using this

/-! ### The named law on the live part and the door -/

theorem extinctionVector_liveTable_ne_zero (R : {R // G.IsLive ω s R}) :
    (G.livePart ω s h0).extinctionVector (G.liveTable ω s h0) R ≠ 0 := by
  rw [extinctionVector_liveTable]
  exact h0 R.1 R.2

theorem extinctionVector_liveTable_ne_top
    (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤) (R : {R // G.IsLive ω s R}) :
    (G.livePart ω s h0).extinctionVector (G.liveTable ω s h0) R ≠ ⊤ := by
  rw [extinctionVector_liveTable]
  exact htop R.1 R.2

/-- **The named law of a weight table on its live part**, where the tree total of `ω` is finite
and nonzero at every live rule: the named law of the table read on the live part. The named law
on the narrowed live part, `narrowLaw`, is this law at the productive table. -/
def liveLaw (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤) :
    (G.livePart ω s h0).ProperLaw :=
  (G.livePart ω s h0).namedLaw (G.liveTable ω s h0) (extinctionVector_liveTable_ne_zero ω s h0)
    (extinctionVector_liveTable_ne_top ω s h0 htop)

/-- **The named law on the live part reads the conditioned rows of `ω`**: at a live rule `R`, a kept
production `p` has probability `ω(p)·Π_S Z_ω(S)^{c_p(S)} / Z_ω(R)`, the formula of the named law of
`ω` on the whole skeleton. Here the tree total `Z_ω` of `ω` is finite and nonzero at every live
rule. -/
theorem liveLaw_rows_apply (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤)
    (R : {R // G.IsLive ω s R}) (p : (G.livePart ω s h0).Production R) :
    (G.liveLaw ω s h0 htop).rows R p = G.extinctionDualRows ω R.1 p.1 := by
  rw [liveLaw, namedLaw_rows, extinctionDualRows_apply, extinctionDualRows_apply,
    extinctionVector_liveTable]
  have hf : (fun (S : {R // G.IsLive ω s R}) (k : ℕ) =>
      (G.livePart ω s h0).extinctionVector (G.liveTable ω s h0) S ^ k) =
      fun S k => G.extinctionVector ω S.1 ^ k :=
    funext fun S => funext fun k => by rw [extinctionVector_liveTable]
  rw [hf, prod_livePart_mult]
  rfl

/-- **The live part is productive** when every live rule has nonzero tree total. -/
theorem productive_livePart : (G.livePart ω s h0).Productive := by
  intro R
  have h : ∑' τ : (G.livePart ω s h0).Derivation R,
      (G.livePart ω s h0).derivMass (G.liveTable ω s h0) τ ≠ 0 := by
    rw [tsum_derivMass, extinctionVector_liveTable]
    exact h0 R.1 R.2
  obtain ⟨τ⟩ : Nonempty ((G.livePart ω s h0).Derivation R) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (by rw [tsum_empty])
  exact isProductive_of_derivation _ τ

/-- **The named law on the live part is strictly positive**, where the tree total of `ω` is finite
and nonzero at every live rule. -/
theorem isPositiveLaw_liveLaw (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤) :
    IsPositiveLaw (G.liveLaw ω s h0 htop) :=
  isPositiveLaw_namedLaw _ _ _ fun _ p => p.2

/-- **The named law on the live part finishes** from every live rule, where the tree total of `ω` is
finite and nonzero at every live rule. -/
theorem isFinishing_liveLaw (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤) :
    (G.livePart ω s h0).IsFinishing (G.liveLaw ω s h0 htop).rows :=
  isFinishing_extinctionDualRows _ (extinctionVector_liveTable_ne_zero ω s h0)
    (extinctionVector_liveTable_ne_top ω s h0 htop)

/-- **The door of a weight table**: where the tree total of `ω` is finite and nonzero at every
live rule, the live part is productive and preconditioned at the start, the named law on it is
strictly positive and finishes, and at every charge of the live part with a charge floor under
which the named law has finite expected charge, exactly one exact share profile prices to the
named law: its exact read-off. -/
theorem door_liveLaw (htop : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ ⊤) :
    (G.livePart ω s h0).Productive ∧ (G.livePart ω s h0).IsPreconditioned (G.liveStart ω s) ∧
      IsPositiveLaw (G.liveLaw ω s h0 htop) ∧
      (G.livePart ω s h0).IsFinishing (G.liveLaw ω s h0 htop).rows ∧
      ∀ γL : ∀ R, (G.livePart ω s h0).Production R → ℝ≥0,
        (G.livePart ω s h0).HasChargeFloor γL →
        (G.livePart ω s h0).HasFiniteExpectedCharge γL (G.liveLaw ω s h0 htop).rows →
        ∀ m, ((G.livePart ω s h0).IsShareProfile m ∧ (G.livePart ω s h0).IsExactProfile γL m ∧
            (G.livePart ω s h0).chart γL m = (G.liveLaw ω s h0 htop).rows) ↔
          m = (G.livePart ω s h0).chartInv γL (G.liveLaw ω s h0 htop) := by
  refine ⟨productive_livePart ω s h0, isPreconditioned_livePart ω s h0,
    isPositiveLaw_liveLaw ω s h0 htop, isFinishing_liveLaw ω s h0 htop,
    fun γL hfl hQ m => ⟨fun ⟨hm, hex, hc⟩ => ?_, ?_⟩⟩
  · exact (chartInv_eq_of_isExactProfile (productive_livePart ω s h0) hfl hm hex hc).symm
  · rintro rfl
    exact ⟨isShareProfile_chartInv hfl.hasPerRuleChargeFloor.isPositiveCharge
      (isPositiveLaw_liveLaw ω s h0 htop) hQ, isExactProfile_chartInv hfl hQ,
      chart_chartInv hfl hQ⟩

end CountableSkeleton

end PricedGrammars

end
