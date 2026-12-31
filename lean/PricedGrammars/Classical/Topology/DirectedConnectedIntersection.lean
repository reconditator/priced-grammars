/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# A directed intersection of compact connected sets is connected

In a Hausdorff space, the intersection of a family of compact preconnected sets that is directed
downwards (any two members contain a third) is preconnected; when the members are moreover
nonempty, the intersection is connected. For a decreasing sequence of nonempty compact connected
sets this is the connectedness half of the statement that a nested intersection of continua is a
continuum.

## Main results

* `IsPreconnected.iInter_of_directed` — a nonempty index type, a family directed downwards of
  compact preconnected sets in a Hausdorff space: the intersection is preconnected.
* `IsConnected.iInter_of_directed` — the same family of compact connected sets: the intersection
  is connected.

## Modeling decisions

* "Directed downwards" is `Directed (· ⊇ ·)`: for any two indices a third index whose set lies in
  both. A decreasing sequence is the case of the index `ℕ`; no countability is assumed.
* The ambient space is Hausdorff; compact sets are then closed, and two disjoint compact sets
  have disjoint open neighbourhoods, which is what the proof uses.

## Scope

* The index type is nonempty; the empty index is not treated here.
* Every member is compact; nothing is claimed for closed members that are not compact.
* Only connectedness is claimed; nothing is said about path-connectedness of the intersection.

## Tags

connected, preconnected, compact, directed intersection, continuum
-/

@[expose] public section

open Set

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- **A directed intersection of compact preconnected sets is preconnected.** In a Hausdorff
space, if the sets `K i` are compact and preconnected and directed downwards, over a nonempty
index type, their intersection is preconnected. -/
theorem IsPreconnected.iInter_of_directed [Nonempty ι] {K : ι → Set X}
    (hd : Directed (· ⊇ ·) K) (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hAB hKA hKB
  by_contra hne
  inhabit ι
  have hK : IsCompact (⋂ i, K i) :=
    (hc default).of_isClosed_subset (isClosed_iInter fun i ↦ (hc i).isClosed)
      (iInter_subset _ _)
  have hdisj : Disjoint ((⋂ i, K i) ∩ A) ((⋂ i, K i) ∩ B) := by
    rw [Set.disjoint_iff]
    rintro z ⟨⟨hz, hzA⟩, -, hzB⟩
    exact hne ⟨z, hz, hzA, hzB⟩
  obtain ⟨U, W, hU, hW, hAU, hBW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.inter_right hA) (hK.inter_right hB) hdisj
  obtain ⟨i, hi⟩ : ∃ i, K i ⊆ U ∪ W := by
    refine exists_subset_nhds_of_isCompact' hd hc (fun i ↦ (hc i).isClosed) fun z hz ↦ ?_
    rcases hAB hz with hzA | hzB
    · exact Filter.mem_of_superset (hU.mem_nhds (hAU ⟨hz, hzA⟩)) subset_union_left
    · exact Filter.mem_of_superset (hW.mem_nhds (hBW ⟨hz, hzB⟩)) subset_union_right
  obtain ⟨a, haK, haA⟩ := hKA
  obtain ⟨b, hbK, hbB⟩ := hKB
  obtain ⟨z, -, hzU, hzW⟩ := hp i U W hU hW hi
    ⟨a, mem_iInter.mp haK i, hAU ⟨haK, haA⟩⟩ ⟨b, mem_iInter.mp hbK i, hBW ⟨hbK, hbB⟩⟩
  exact hUW.le_bot ⟨hzU, hzW⟩

/-- **A directed intersection of compact connected sets is connected.** In a Hausdorff space, if
the sets `K i` are compact and connected and directed downwards, over a nonempty index type, their
intersection is connected (nonempty by Cantor's intersection theorem). -/
theorem IsConnected.iInter_of_directed [Nonempty ι] {K : ι → Set X}
    (hd : Directed (· ⊇ ·) K) (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, IsConnected (K i)) :
    IsConnected (⋂ i, K i) :=
  ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd
      (fun i ↦ (hK i).nonempty) hc fun i ↦ (hc i).isClosed,
    IsPreconnected.iInter_of_directed hd hc fun i ↦ (hK i).isPreconnected⟩
