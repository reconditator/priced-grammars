/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints

/-!
# Extreme fixed points of semiconjugate monotone maps

Let `f` be a monotone map on a complete lattice `α`, `g` one on a complete lattice `β`, and
`l : β → α` a map with `f ∘ l = l ∘ g` (`l` semiconjugates `g` to `f`). If `l` is a left adjoint
(a Galois connection `l ⊣ u`), the least fixed point of `f` is the image of that of `g`:
`lfp f = l (lfp g)`; dually, if `l` is a right adjoint, `gfp f = l (gfp g)`. No continuity of `f`
or `g` is assumed.

The main instance is precomposition along a map `π : ι → κ` of index sets: `s ↦ s ∘ π` from
`κ → α` to `ι → α` is both a left adjoint (of the infimum over the fibres of `π`) and a right
adjoint (of the supremum over the fibres). So if a monotone map `f` on `ι → α` sends every
function constant on the fibres of `π` to a function constant on the fibres, through a monotone
map `g` on `κ → α` (`f (s ∘ π) = g s ∘ π`), then the least and greatest fixed points of `f` are
constant on the fibres: `lfp f = lfp g ∘ π`, `gfp f = gfp g ∘ π`. This is the order-theoretic core
of lumping a system of equations along a partition of its unknowns.

## Main results

* `OrderHom.lfp_eq_of_semiconj` — `GaloisConnection l u` and `f (l b) = l (g b)` for every `b`
  give `lfp f = l (lfp g)`.
* `OrderHom.gfp_eq_of_semiconj` — `GaloisConnection u l` and `f (l b) = l (g b)` for every `b`
  give `gfp f = l (gfp g)`.
* `OrderHom.lfp_eq_comp_of_semiconj`, `OrderHom.gfp_eq_comp_of_semiconj` — for any map
  `π : ι → κ` (not necessarily surjective) and `f (s ∘ π) = g s ∘ π` for every `s`, the least
  and the greatest fixed points of `f` are those of `g` read through `π`.

## Modeling decisions

* The semiconjugacy is asked for every argument of `g`, as an equation; only the adjunction of
  `l` is used beyond it.

## Scope

Only the least and greatest fixed points are transferred; nothing is claimed about other fixed
points of `f`. Iterates transfer by `Function.Semiconj.iterate_right` in Mathlib and are not
restated.

## References

* B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ch. 7–8.

## Tags

least fixed point, greatest fixed point, Galois connection, semiconjugacy, lumping
-/

@[expose] public section

namespace OrderHom

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- **The least fixed point of a semiconjugate map is the image of the least fixed point**, along a
left adjoint: if `l ⊣ u` and `f ∘ l = l ∘ g`, then `lfp f = l (lfp g)`. Here `f` and `g` are
monotone maps on complete lattices. -/
theorem lfp_eq_of_semiconj {l : β → α} {u : α → β} (gc : GaloisConnection l u) {f : α →o α}
    {g : β →o β} (h : ∀ b, f (l b) = l (g b)) : lfp f = l (lfp g) := by
  refine le_antisymm (lfp_le_fixed f (by rw [h, map_lfp])) ?_
  refine gc.le_iff_le.mpr (lfp_le g ?_)
  refine gc.le_iff_le.mp ?_
  rw [← h]
  exact (f.monotone (gc.l_u_le _)).trans (map_lfp f).le

/-- **The greatest fixed point of a semiconjugate map is the image of the greatest fixed point**,
along a right adjoint: if `u ⊣ l` and `f ∘ l = l ∘ g`, then `gfp f = l (gfp g)`. Here `f` and `g`
are monotone maps on complete lattices. -/
theorem gfp_eq_of_semiconj {l : β → α} {u : α → β} (gc : GaloisConnection u l) {f : α →o α}
    {g : β →o β} (h : ∀ b, f (l b) = l (g b)) : gfp f = l (gfp g) := by
  refine le_antisymm ?_ (le_gfp f (by rw [h, map_gfp]))
  refine gc.le_iff_le.mp (le_gfp g ?_)
  refine gc.le_iff_le.mpr ?_
  rw [← h]
  exact (map_gfp f).ge.trans (f.monotone (gc.le_u_l _))

variable {ι κ : Type*}

/-- Precomposition along `π` is left adjoint to the infimum over the fibres of `π`. -/
theorem galoisConnection_comp_iInf (π : ι → κ) :
    GaloisConnection (fun s : κ → α => s ∘ π) (fun t b => ⨅ (i) (_ : π i = b), t i) :=
  fun _ t => ⟨fun h _ => le_iInf₂ fun i hi => hi ▸ h i,
    fun h i => (h (π i)).trans (iInf₂_le (f := fun j (_ : π j = π i) => t j) i rfl)⟩

/-- Precomposition along `π` is right adjoint to the supremum over the fibres of `π`. -/
theorem galoisConnection_iSup_comp (π : ι → κ) :
    GaloisConnection (fun t b => ⨆ (i) (_ : π i = b), t i) (fun s : κ → α => s ∘ π) :=
  fun t _ => ⟨fun h i => (le_iSup₂ (f := fun j (_ : π j = π i) => t j) i rfl).trans (h (π i)),
    fun h _ => iSup₂_le fun i hi => hi ▸ h i⟩

/-- **Lumping a least fixed point**: if `f (s ∘ π) = g s ∘ π` for every `s : κ → α`, then the least
fixed point of `f` is constant on the fibres of `π`, `lfp f = lfp g ∘ π`. Here `f` and `g` are
monotone maps on complete lattices. -/
theorem lfp_eq_comp_of_semiconj (π : ι → κ) {f : (ι → α) →o (ι → α)} {g : (κ → α) →o (κ → α)}
    (h : ∀ s, f (s ∘ π) = g s ∘ π) : lfp f = lfp g ∘ π :=
  lfp_eq_of_semiconj (galoisConnection_comp_iInf π) h

/-- **Lumping a greatest fixed point**: if `f (s ∘ π) = g s ∘ π` for every `s : κ → α`, then the
greatest fixed point of `f` is constant on the fibres of `π`, `gfp f = gfp g ∘ π`. Here `f` and `g`
are monotone maps on complete lattices. -/
theorem gfp_eq_comp_of_semiconj (π : ι → κ) {f : (ι → α) →o (ι → α)} {g : (κ → α) →o (κ → α)}
    (h : ∀ s, f (s ∘ π) = g s ∘ π) : gfp f = gfp g ∘ π :=
  gfp_eq_of_semiconj (galoisConnection_iSup_comp π) h

end OrderHom
