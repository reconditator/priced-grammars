/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses

/-!
# The critical classes of the system unrolled by depth

The system unrolled by depth modulo `H` reads each rule together with a depth residue, one step per
reference. Let `C` be a critical class of a polynomial system, `h` its period and `φ` its cyclic
class map: a walk of length `m` inside `C` raises `φ` by `m` modulo `h`. When `h` divides `H` the
depth residue modulo `h` moves along with `φ`, so the difference of the two is constant along the
references inside `C`. This module proves that nothing else separates the rules of `C` in the
unrolled system: its critical classes over `C` are the `h` sets where the difference takes one
value.

## Main results

* `reachable_depthUnrolledMod_iff` — reachability in the unrolled system between two rules of `C`.
* `isCriticalClass_depthUnrolledClass` — each set `depthUnrolledClass` is a critical class of the
  unrolled system.
* `eq_depthUnrolledClass_of_isCriticalClass` — a critical class of the unrolled system that meets
  the rules of `C` is one of them.
* `depthUnrolledClass_injective` — the sets of two residues are different.

## Modeling decisions

* The period is `Matrix.IsPeriod` of the block of the mean matrix on the class, and `φ` a cyclic
  class map of that block (`Matrix.IsCyclicClassMap`).
* A depth residue modulo `H` is read modulo `h` through the ring map `ZMod.castHom`.

## Scope

* Systems with finitely many rules, one critical class at a time, and a modulus `H` that the period
  of the class divides.

## Tags

critical class, period, cyclic classes, depth residue
-/

@[expose] public section

open MonotonePolySystem PricedGrammars

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]
variable {C : Set V} [Fintype C]

/-- **Reachability in the unrolled system between two rules of a class.** Let `h` be the period
of the class `C`, `h ∣ H`, and `φ` its cyclic class map. The pair `(a, i)` reaches `(b, j)` in
the system unrolled modulo `H` exactly when `φ b - j = φ a - i` modulo `h`. -/
theorem reachable_depthUnrolledMod_iff (hC : F.meanMatrix.IsClass C) {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (hdvd : h ∣ H) {φ : C → ZMod h}
    (hφ : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsCyclicClassMap c₀ h φ)
    (a b : C) (i j : ZMod H) :
    (depthUnrolledMod F H).meanMatrix.Reachable ((a : V), i) ((b : V), j) ↔
      φ b - ZMod.castHom hdvd (ZMod h) j = φ a - ZMod.castHom hdvd (ZMod h) i := by
  have hM := F.meanMatrix_nonneg
  have hirr : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsIrreducible := by
    have := isIrreducible_restrict F C hC
    rw [restrictSystem_meanMatrix] at this
    convert this
  constructor
  · rintro ⟨k, -, hk⟩
    rw [meanMatrix_depthUnrolledMod_pow_apply] at hk
    split_ifs at hk with hj
    · have h1 := hφ.pow_apply_pos hirr (hC.pow_pos_submatrix hM k a b hk)
      rw [h1, hj, map_add, map_natCast]
      ring
    · exact absurd hk (lt_irrefl _)
  · intro he
    obtain ⟨l, hl0, hl⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr a b
    have hlφ := hφ.pow_apply_pos hirr hl
    obtain ⟨K, hK⟩ := hφ.exists_pow_pow_apply_pos_of_le hirr hper
    have hH : 0 < H := Nat.pos_of_ne_zero (NeZero.ne H)
    -- a length with the residue of `j - i` modulo `H`, long enough
    obtain ⟨n, hn⟩ : ∃ n, n = (j - i).val + H * (l + h * K) := ⟨_, rfl⟩
    have hln : l + h * K ≤ n := hn ▸ (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_add_left _ _)
    have hnj : (n : ZMod H) = j - i := by
      rw [hn, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hnl : ((n - l : ℕ) : ZMod h) = 0 := by
      have e1 : ((n : ℕ) : ZMod h) = ZMod.castHom hdvd (ZMod h) j -
          ZMod.castHom hdvd (ZMod h) i := by
        rw [← map_sub, ← hnj, map_natCast]
      rw [Nat.cast_sub (by omega), e1]
      linear_combination hlφ - he
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hnl
    have hKm : K ≤ m := by
      refine Nat.le_of_mul_le_mul_left (?_ : h * K ≤ h * m) hper.pos
      rw [← hm]
      omega
    have h1 := hK m hKm a a rfl
    rw [← pow_mul, ← hm] at h1
    have h2 := Matrix.pow_add_apply_pos hirr.nonneg h1 hl
    rw [Nat.sub_add_cancel (by omega)] at h2
    have h3 : 0 < (F.meanMatrix ^ n) (a : V) (b : V) :=
      h2.trans_le (Matrix.pow_submatrix_le hM Subtype.val_injective n a b)
    refine ⟨n, by omega, ?_⟩
    rw [meanMatrix_depthUnrolledMod_pow_apply, if_pos (by rw [hnj, add_sub_cancel])]
    exact h3

/-- **Which critical class of the unrolled system a pair lies in.** A critical class of the unrolled
system that holds a pair `(c, i)` with `c` in the critical class `C` of the system is the set
`depthUnrolledClass` of the residue of that pair. Here the period `h` of `C` divides `H` and the
residue of the pair `(c, i)` is `φ c - i` modulo `h`, `φ` the cyclic class map of `C`. -/
theorem eq_depthUnrolledClass_of_isCriticalClass (hC : IsCriticalClass F.meanMatrix C) {c₀ : C}
    {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (hdvd : h ∣ H) {φ : C → ZMod h}
    (hφ : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsCyclicClassMap c₀ h φ)
    {Ct : Set (V × ZMod H)} (hCt : IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct) (c : C)
      {i : ZMod H}
    (hc : ((c : V), i) ∈ Ct) :
    Ct = depthUnrolledClass hdvd φ (φ c - ZMod.castHom hdvd (ZMod h) i) := by
  obtain ⟨Ct', hCt', hc', hsub⟩ := IsCriticalClass.exists_depthUnrolledMod H hC c.2 i
  obtain rfl : Ct = Ct' := IsClass.eq_of_mem hCt.1 hCt'.1 hc hc'
  ext ⟨S, j⟩
  constructor
  · intro hq
    exact ⟨hsub _ hq, (reachable_depthUnrolledMod_iff hC.1 hper hdvd hφ c ⟨S, hsub _ hq⟩ i j).1
      (hCt.1.connected _ hc _ hq)⟩
  · rintro ⟨hS, he⟩
    have hr := (reachable_depthUnrolledMod_iff hC.1 hper hdvd hφ c ⟨S, hS⟩ i j).2 he
    exact hCt.1.maximal _ ⟨_, hc, reachable_depthUnrolledMod_symm F H hC.1 c.2 hS hr⟩ ⟨_, hc, hr⟩

/-- **The critical classes of the unrolled system over a critical class.** For every residue `s`
modulo the period of the critical class `C`, the set `depthUnrolledClass` of `s` is a critical class
of the unrolled system. Here the period divides `H` and the set is read at a cyclic class map of
`C`. -/
theorem isCriticalClass_depthUnrolledClass (hC : IsCriticalClass F.meanMatrix C) {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (hdvd : h ∣ H) {φ : C → ZMod h}
    (hφ : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsCyclicClassMap c₀ h φ)
    (s : ZMod h) :
      IsCriticalClass (depthUnrolledMod F H).meanMatrix (depthUnrolledClass hdvd φ s) := by
  have hirr : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsIrreducible := by
    have := isIrreducible_restrict F C hC.1
    rw [restrictSystem_meanMatrix] at this
    convert this
  obtain ⟨c, hc⟩ := hφ.surjective hirr hper s
  obtain ⟨Ct, hCt, hcCt, -⟩ := IsCriticalClass.exists_depthUnrolledMod H hC c.2 0
  have h1 := eq_depthUnrolledClass_of_isCriticalClass hC hper hdvd hφ hCt c hcCt
  rw [map_zero, sub_zero, hc] at h1
  exact h1 ▸ hCt

end PricedGrammars.DepthTail

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]
variable {C : Set V} [Fintype C]

/-- The sets `depthUnrolledClass` of two different residues modulo the period of a critical class
are different. Here the period divides `H` and the sets are read at a cyclic class map of the class.
-/
theorem depthUnrolledClass_injective (hC : DepthTail.IsCriticalClass F.meanMatrix C) {c₀ : C}
    {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (hdvd : h ∣ H) {φ : C → ZMod h}
    (hφ : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsCyclicClassMap c₀ h φ) :
    Function.Injective (depthUnrolledClass (H := H) hdvd φ) := by
  intro s s' hs
  obtain ⟨p, hp⟩ := (DepthTail.isCriticalClass_depthUnrolledClass hC hper hdvd hφ s).1.nonempty
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨_, h4⟩ : p ∈ depthUnrolledClass hdvd φ s' :=
    hs ▸ (⟨h1, h2⟩ : p ∈ depthUnrolledClass hdvd φ s)
  exact h2.symm.trans h4

end MonotonePolySystem
