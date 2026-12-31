/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ReturnSpliceInjective

/-!
# Splicing into a graft is splicing twice, and the weighted return sums multiply

Substituting one partial derivation at one hole of another, and then plugging a complete derivation
at a hole of the substituted piece, does the same thing as plugging the derivation into the piece
first and the result into the outer partial derivation. That is the interchange law this file
proves, at the level of fragments and then for the composition of completed runs and the graft of
completed returns.

With it the weighted sums of the completed returns of a fixed size are **supermultiplicative**:
grafting a return of one size into a return of another gives a return of the sum of the sizes whose
own factor is the product of the two own factors, and — where no production of a rule of the set
carries two distinct child occurrences inside the set — the graft determines the pair, because
splicing a fixed complete derivation into it exhibits the two returns as two successive cuts, each
unique at its own depth.

## Main definitions

* `Skeleton.CompletedRun.splice` — plugging a complete derivation at the distinguished
  hole of a completed run.

## Main results

* `BlockLift.Fragment.graftHole_ne` — two distinct holes of a grafted fragment stay distinct in the
  graft.
* `BlockLift.Fragment.spliceAt_graft`, `BlockLift.Fragment.spliceAt_plugAt` — **the interchange
  law**: splicing into a graft, resp. into a substitution at one hole, is splicing twice.
* `BlockLift.Fragment.nodeProd_plugAt` — the own factor of a substitution is the product of the two
  own factors.
* `Skeleton.CompletedRun.splice_comp`, `Skeleton.CompletedRun.nodeProd_comp` — the same
  for the composition of completed runs.
* `Skeleton.CompletedRun.eq_of_splice_eq` — at a set of rules no production re-enters twice,
  splicing into a completed run is injective in the pair at equal sizes.
* `Skeleton.CompletedReturn.splice_graft`,
  `Skeleton.CompletedReturn.nodeProd_graft` — the same for the graft of completed returns.
* `Skeleton.CompletedReturn.graft_injective` — at a set of rules no production re-enters twice, the
  graft determines the pair of returns of given sizes, at a rule with a complete derivation.
* `Skeleton.returnSum_mul_returnSum_le` — **supermultiplicativity**: at a set of rules no production
  re-enters twice, strictly positive rows, a nonnegative order and a rule with a complete
  derivation, the weighted return sum at the sum of two sizes is at least the product of the two.

## Modeling decisions

* **Pricing coordinates.** The interchange law is pure combinatorics of derivations and fragments;
  the weighted sums read the caller's rows, whose only hypothesis is strict positivity, and raise a
  product of row entries to the order. No row is edited and no law is indexed by the order.
* **The grafted fragment is named through an equation.** A substitution at one hole produces the
  grafted piece only up to the defining equation of the substituting family, so the interchange law
  takes that equation as an argument rather than transporting along it after the fact; this is the
  same device the map of holes for grafts uses.
* **Branching into the rules outside the set is unrestricted.** The only hypothesis used for
  injectivity is that no production of a rule of the set carries two distinct child occurrences
  whose rules lie in the set; a production may carry any number of references outside it.
* **The order is nonnegative where a power of a product is split**, which is the nonnegative-order
  rule in the extended nonnegative reals.
* **A complete derivation at the rule is data, not a consequence.** Injectivity of grafting is
  proved by splicing a derivation in, so the statement takes one; nothing here produces it.

## Scope

Not proved here: anything when the set of rules *is* re-entered twice by a production — grafting is
then not injective in the pair as stated; submultiplicativity, or any upper bound, for the return
sums; any Fekete limit for them, and no growth rate of any kind is read. No witness grammar is
built.

## Tags

derivation fragment, graft, substitution, splicing, completed return, supermultiplicativity
-/
@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace BlockLift

namespace Fragment

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Two distinct holes of a grafted fragment stay distinct in the graft.** -/
theorem graftHole_ne {R T : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
    (t : β.Hole T) {S W : V} {y : (f T t).Hole S} {x : (f T t).Hole W}
    (h : (⟨S, y⟩ : Σ A, (f T t).Hole A) ≠ ⟨W, x⟩) :
    (⟨S, β.graftHole f t y⟩ : Σ A, (β.graft f).Hole A) ≠ ⟨W, β.graftHole f t x⟩ := by
  intro hEq
  obtain ⟨hSW, hy⟩ := Sigma.mk.inj hEq
  subst hSW
  have h3 : y = x :=
    eq_of_heq (Sigma.mk.inj (eq_of_heq
      (Sigma.mk.inj (graftHole_injective β f t t y x (eq_of_heq hy))).2)).2
  exact h (by rw [h3])

/-- **Splicing a derivation into a graft is splicing twice**: putting a derivation at a hole of one
grafted fragment, inside the graft, is the same as splicing the derivation into that fragment first
and the result into the outer one, provided the outer fragment has no other hole and the grafted one
none but the hole taking the derivation. The grafted fragment is named through an equation, which is
how a substitution at one hole presents it. -/
theorem spliceAt_graft {R T W : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
    (u : β.Hole T) (hβ : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ A, β.Hole A) ≠ ⟨T, u⟩ → False)
    {α : Fragment G T} (hα0 : α = f T u) (x : α.Hole W)
    (hα : ∀ (S : V) (a : α.Hole S), (⟨S, a⟩ : Σ A, α.Hole A) ≠ ⟨W, x⟩ → False)
    (hpl : ∀ (S : V) (z : (β.graft f).Hole S),
      (⟨S, z⟩ : Σ A, (β.graft f).Hole A) ≠ ⟨W, β.graftHoleEq f u hα0 x⟩ → False)
    (τ : G.Derivation W) :
    (β.graft f).spliceAt (β.graftHoleEq f u hα0 x) hpl τ = β.spliceAt u hβ (α.spliceAt x hα τ) := by
  classical
  subst hα0
  simp only [Fragment.spliceAt]
  rw [fill_graft]
  refine congrArg β.fill (funext fun S => funext fun s => ?_)
  by_cases hs : (⟨S, s⟩ : Σ A, β.Hole A) = ⟨T, u⟩
  · obtain ⟨hST, hsu⟩ := Sigma.mk.inj hs
    subst hST
    have hsu' : s = u := eq_of_heq hsu
    subst hsu'
    rw [spliceFun_self β s hβ]
    refine congrArg (f S s).fill (funext fun S' => funext fun y => ?_)
    by_cases hy : (⟨S', y⟩ : Σ A, (f S s).Hole A) = ⟨W, x⟩
    · obtain ⟨hSW, hyx⟩ := Sigma.mk.inj hy
      subst hSW
      have hyx' : y = x := eq_of_heq hyx
      subst hyx'
      rw [spliceFun_self (f S s) y hα]
      exact spliceFun_self _ _ hpl τ
    · exact (hα S' y hy).elim
  · exact (hβ S s hs).elim

/-- **The own factor of a substitution that leaves the other holes open**: the own factor of the
outer fragment times that of the substituted one. -/
theorem nodeProd_plugAt [DecidableEq V] (Q : G.ProdFun) {R T : V} (β : Fragment G R)
    (t : β.Hole T) (α : Fragment G T) :
    (β.plugAt t α fun S => Fragment.hole S).nodeProd Q = β.nodeProd Q * α.nodeProd Q := by
  rw [plugAt, nodeProd_graft, prod_hole_eq_of_eq_one β
    (fun S s => (β.plugFun t α (fun U => Fragment.hole U) S s).nodeProd Q) t
    (fun S s hne => by rw [plugFun_of_ne β t α _ hne, nodeProd_hole]), plugFun_self]

/-- **Splicing a derivation into a substitution is splicing twice**: putting a derivation at the
distinguished hole of the substituted fragment, inside the substitution, is the same as splicing it
into the substituted fragment first and the result into the outer one. Here each of the two
fragments has no hole but the one named. -/
theorem spliceAt_plugAt [DecidableEq V] {R T W : V} (β : Fragment G R) (u : β.Hole T)
    (hβ : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ A, β.Hole A) ≠ ⟨T, u⟩ → False)
    (α : Fragment G T) (x : α.Hole W)
    (hα : ∀ (S : V) (a : α.Hole S), (⟨S, a⟩ : Σ A, α.Hole A) ≠ ⟨W, x⟩ → False)
    (hpl : ∀ (S : V) (z : (β.plugAt u α fun U => Fragment.hole U).Hole S),
      (⟨S, z⟩ : Σ A, (β.plugAt u α fun U => Fragment.hole U).Hole A) ≠
        ⟨W, β.plugHole u α (fun U => Fragment.hole U) x⟩ → False)
    (τ : G.Derivation W) :
    (β.plugAt u α fun U => Fragment.hole U).spliceAt
        (β.plugHole u α (fun U => Fragment.hole U) x) hpl τ
      = β.spliceAt u hβ (α.spliceAt x hα τ) := by
  exact spliceAt_graft β (β.plugFun u α fun U => Fragment.hole U) u hβ
    (plugFun_self β u α _).symm x hα hpl τ

end Fragment

end BlockLift

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V} {C : Finset V}

namespace CompletedRun

/-- **Splicing a derivation into a completed run**: the derivation obtained by putting the
derivation at the run's distinguished hole, its only one. -/
noncomputable def splice {R T : V} (l : G.CompletedRun C R T) (σ : G.Derivation T) :
    G.Derivation R :=
  l.toFragment.spliceAt l.targetHole l.unique_hole σ

/-- The size of a splice is the size of the run plus the size of the derivation. -/
theorem nodeCount_splice {R T : V} (l : G.CompletedRun C R T) (σ : G.Derivation T) :
    DerivationLaw.nodeCount (l.splice σ) = l.size + DerivationLaw.nodeCount σ :=
  Fragment.nodeCount_spliceAt l.toFragment l.targetHole l.unique_hole σ

/-- The likelihood of a splice is the run's own factor times the derivation's. -/
theorem prob_splice (Q : G.ProdFun) {R T : V} (l : G.CompletedRun C R T) (σ : G.Derivation T) :
    (l.splice σ).prob Q = l.toFragment.nodeProd Q * σ.prob Q :=
  Fragment.prob_spliceAt Q l.toFragment l.targetHole l.unique_hole σ

/-- **Splicing into a completed run is injective in the pair, at equal sizes**, when no production
of a rule of the set re-enters it twice: two runs of one size with two derivations plugged in that
give the same derivation are the same run and the same derivation. -/
theorem eq_of_splice_eq (hE : ¬ G.EntersTwice C) {R T : V}
    {l l' : G.CompletedRun C R T} {σ σ' : G.Derivation T} (hsize : l.size = l'.size)
    (h : l.splice σ = l'.splice σ') : l = l' ∧ σ = σ' := by
  have hkey := Fragment.eq_hole_of_fill_eq hE l.toFragment l.targetHole
    (Fragment.spliceFun l.toFragment l.targetHole l.unique_hole σ) l.unique_hole l.path_mem
    l'.toFragment l'.targetHole (Fragment.spliceFun l'.toFragment l'.targetHole l'.unique_hole σ')
    l'.unique_hole l'.path_mem hsize h
  have hfrag : l.toFragment = l'.toFragment := congrArg Sigma.fst hkey
  have hfill : l.toFragment.fill (Fragment.spliceFun l.toFragment l.targetHole l.unique_hole σ)
      = l.toFragment.fill (Fragment.spliceFun l.toFragment l.targetHole l.unique_hole σ') := by
    obtain ⟨β, u, hs, hpm⟩ := l
    obtain ⟨β', u', hs', hpm'⟩ := l'
    cases hfrag
    cases (eq_of_heq (Sigma.mk.inj hkey).2 : u = u')
    exact h
  refine ⟨?_, ?_⟩
  · obtain ⟨β, u, hs, hpm⟩ := l
    obtain ⟨β', u', hs', hpm'⟩ := l'
    cases hfrag
    cases (eq_of_heq (Sigma.mk.inj hkey).2 : u = u')
    rfl
  · have := Fragment.eq_of_fill_eq l.toFragment l.targetHole _ _ hfill
    rwa [Fragment.spliceFun_self, Fragment.spliceFun_self] at this

section Comp

variable [DecidableEq V]

/-- **Splicing into a composition is splicing twice**: a derivation put at the distinguished hole of
a composition of runs is the derivation spliced into the inner run and the result spliced into the
outer one. -/
theorem splice_comp {R T U : V} (l : G.CompletedRun C R T) (m : G.CompletedRun C T U)
    (τ : G.Derivation U) : (l.comp m).splice τ = l.splice (m.splice τ) :=
  Fragment.spliceAt_plugAt l.toFragment l.targetHole l.unique_hole m.toFragment m.targetHole
    m.unique_hole (l.comp m).unique_hole τ

/-- **The own factor of a composition** is the product of the two own factors. -/
theorem nodeProd_comp (Q : G.ProdFun) {R T U : V} (l : G.CompletedRun C R T)
    (m : G.CompletedRun C T U) :
    (l.comp m).toFragment.nodeProd Q = l.toFragment.nodeProd Q * m.toFragment.nodeProd Q :=
  Fragment.nodeProd_plugAt Q l.toFragment l.targetHole m.toFragment

end Comp

end CompletedRun

namespace CompletedReturn

variable [DecidableEq V]

/-- **Splicing into a graft of returns is splicing twice.** -/
theorem splice_graft {R : V} (ρ σ : G.CompletedReturn C R) (τ : G.Derivation R) :
    (ρ.graft σ).splice τ = ρ.splice (σ.splice τ) :=
  CompletedRun.splice_comp ρ.toCompletedRun σ.toCompletedRun τ

/-- **The own factor of a graft of returns** is the product of the two own factors. -/
theorem nodeProd_graft (Q : G.ProdFun) {R : V} (ρ σ : G.CompletedReturn C R) :
    (ρ.graft σ).toFragment.nodeProd Q
      = ρ.toFragment.nodeProd Q * σ.toFragment.nodeProd Q :=
  CompletedRun.nodeProd_comp Q ρ.toCompletedRun σ.toCompletedRun

/-- **Grafting is injective in the pair, at equal sizes**, when no production of a rule of the set
re-enters it twice: splicing a fixed derivation into the graft exhibits the two returns as two
successive cuts, each unique at its own depth. Here the rule has a complete derivation. -/
theorem graft_injective (hE : ¬ G.EntersTwice C) {R : V} (τ : G.Derivation R) {a a' : ℕ}
    {ρ ρ' σ σ' : G.CompletedReturn C R} (hρ : ρ.size = a) (hρ' : ρ'.size = a)
    (hσ : σ.size = a') (hσ' : σ'.size = a') (h : ρ.graft σ = ρ'.graft σ') :
    ρ = ρ' ∧ σ = σ' := by
  have hsp : ρ.splice (σ.splice τ) = ρ'.splice (σ'.splice τ) := by
    rw [← splice_graft, ← splice_graft, h]
  obtain ⟨h1, h2⟩ := eq_of_splice_eq hE (by rw [hρ, hρ']) hsp
  exact ⟨h1, (eq_of_splice_eq hE (by rw [hσ, hσ']) h2).1⟩

end CompletedReturn

/-! ### The weighted return sums are supermultiplicative -/

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **The weighted return sums are supermultiplicative**: grafting a return into a return adds the
sizes, multiplies the own factors, and — no production of the set re-entering it twice — is
injective in the pair, so the return sum at the sum of two sizes is at least the product. Here `Q`
is strictly positive, `β ≥ 0` and the rule `R` has a complete derivation. -/
theorem returnSum_mul_returnSum_le (hE : ¬ G.EntersTwice C) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {R : V} (τ : G.Derivation R) {β : ℝ} (hβ : 0 ≤ β) (a a' : ℕ) :
    G.returnSum Q C R a β * G.returnSum Q C R a' β ≤ G.returnSum Q C R (a + a') β := by
  classical
  have hinj : Function.Injective
      (fun x : {ρ : G.CompletedReturn C R // ρ.size = a} ×
            {ρ : G.CompletedReturn C R // ρ.size = a'} =>
        (⟨x.1.1.graft x.2.1, by rw [CompletedReturn.size_graft, x.1.2, x.2.2]⟩ :
          {ρ : G.CompletedReturn C R // ρ.size = a + a'})) := by
    rintro ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ ⟨⟨ρ', hρ'⟩, ⟨σ', hσ'⟩⟩ hEq
    obtain ⟨h1, h2⟩ :=
      CompletedReturn.graft_injective hE τ hρ hρ' hσ hσ' (Subtype.ext_iff.mp hEq)
    subst h1
    subst h2
    rfl
  have hprod : ∑' x : {ρ : G.CompletedReturn C R // ρ.size = a} ×
        {ρ : G.CompletedReturn C R // ρ.size = a'},
      ENNReal.ofReal (x.1.1.toFragment.nodeProd Q) ^ β *
        ENNReal.ofReal (x.2.1.toFragment.nodeProd Q) ^ β
      = G.returnSum Q C R a β * G.returnSum Q C R a' β := by
    rw [returnSum, returnSum, ENNReal.tsum_prod
      (f := fun (y : {ρ : G.CompletedReturn C R // ρ.size = a})
        (z : {ρ : G.CompletedReturn C R // ρ.size = a'}) =>
          ENNReal.ofReal (y.1.toFragment.nodeProd Q) ^ β *
            ENNReal.ofReal (z.1.toFragment.nodeProd Q) ^ β)]
    exact (tsum_congr fun _ => ENNReal.tsum_mul_left).trans ENNReal.tsum_mul_right
  calc G.returnSum Q C R a β * G.returnSum Q C R a' β
      = ∑' x : {ρ : G.CompletedReturn C R // ρ.size = a} ×
            {ρ : G.CompletedReturn C R // ρ.size = a'},
          ENNReal.ofReal (x.1.1.toFragment.nodeProd Q) ^ β *
            ENNReal.ofReal (x.2.1.toFragment.nodeProd Q) ^ β := hprod.symm
    _ = ∑' x : {ρ : G.CompletedReturn C R // ρ.size = a} ×
            {ρ : G.CompletedReturn C R // ρ.size = a'},
          ENNReal.ofReal ((x.1.1.graft x.2.1).toFragment.nodeProd Q) ^ β := by
        refine tsum_congr fun x => ?_
        rw [CompletedReturn.nodeProd_graft,
          ENNReal.ofReal_mul (BlockLift.Fragment.nodeProd_pos hQ x.1.1.toFragment).le,
          ENNReal.mul_rpow_of_nonneg _ _ hβ]
    _ ≤ ∑' θ : {ρ : G.CompletedReturn C R // ρ.size = a + a'},
          ENNReal.ofReal (θ.1.toFragment.nodeProd Q) ^ β :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = G.returnSum Q C R (a + a') β := rfl

end Skeleton

end PricedGrammars
