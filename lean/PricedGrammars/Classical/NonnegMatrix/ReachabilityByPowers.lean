/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.Cyclic

/-!
# Reachability through powers of a nonnegative matrix

This module treats the walks of a nonnegative matrix and of its powers: what is reached in steps of
`M ^ H`, closed walks of a common length, the walks inside a class, and the behaviour under a
positive factor.

## Main results

* `reachable_pow_symm`: the return in steps of `M ^ H`.
* `exists_pos_forall_pow_apply_self_pos`: one length of closed walks for every index that reaches
  itself.
* `IsClass.pow_submatrix_pos_iff`: walks inside a class.
* `exists_reached_at_residue_mul_iff`: for a class of `A ^ H`, being reached at a generation of a
  residue modulo `H` is being reached at one of the residue modulo `H K`.

## Modeling decisions

* Reachability is by positive entries, so the matrix is assumed nonnegative where that matters.

## Scope

* No rate and no limit is stated.

## Tags

nonnegative matrix, reachability, class, period
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- A positive entry of a power of exponent at least two has a positive first step, for a
nonnegative matrix. -/
theorem exists_apply_pos_of_pow_succ_pos (hM : ∀ i j, 0 ≤ M i j) {m : ℕ} {a X : V}
    (h : 0 < (M ^ (m + 1 + 1)) a X) :
    ∃ j, 0 < M a j ∧ 0 < (M ^ (m + 1)) j X := by
  rw [pow_succ', Matrix.mul_apply] at h
  obtain ⟨j, hj⟩ : ∃ j, 0 < M a j * (M ^ (m + 1)) j X := by
    by_contra hcon
    exact absurd h (not_lt.2 (Finset.sum_nonpos fun j _ => not_lt.1 fun hj => hcon ⟨j, hj⟩))
  have hpn : 0 ≤ (M ^ (m + 1)) j X := Matrix.pow_apply_nonneg hM _ _ _
  refine ⟨j, ?_, ?_⟩
  · rcases (hM a j).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hj; exact absurd hj (lt_irrefl _)
    · exact h0
  · rcases hpn.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hj; exact absurd hj (lt_irrefl _)
    · exact h0

/-- A positive entry of a power of positive exponent is reachability. -/
theorem reachable_of_pow_succ_pos {m : ℕ} {a X : V} (h : 0 < (M ^ (m + 1)) a X) : M.Reachable a X :=
  show ∃ k, 0 < k ∧ 0 < (M ^ k) a X from ⟨m + 1, Nat.succ_pos m, h⟩

/-- Positivity of a nonnegative `κ` travels backwards along walks to `c` through indices where
`κ = M κ` or `κ` is already positive. Here `M` is nonnegative, `κ c > 0`, and the walks start at
`R₀` or at an index reached from it. -/
theorem pos_of_pow_pos_of_harmonicOn (hM : ∀ i j, 0 ≤ M i j) {κ : V → ℝ} (hκ0 : ∀ S, 0 ≤ κ S)
    {L : Set V}
    (hκL : ∀ R ∈ L, (M *ᵥ κ) R = κ R) {c : V} (hc : 0 < κ c) {R₀ : V}
    (hX : ∀ X, (X = R₀ ∨ M.Reachable R₀ X) → M.Reachable X c → X ∈ L ∨ 0 < κ X) (m : ℕ) :
    ∀ R : V, (R = R₀ ∨ M.Reachable R₀ R) → 0 < (M ^ (m + 1)) R c → 0 < κ R := by
  induction m with
  | zero =>
    intro R hR h
    rcases hX R hR (reachable_of_pow_succ_pos h) with hL | hp
    · rw [zero_add, pow_one] at h
      rw [← hκL R hL]
      exact Finset.sum_pos' (fun S _ => mul_nonneg (hM R S) (hκ0 S))
        ⟨c, Finset.mem_univ c, mul_pos h hc⟩
    · exact hp
  | succ m ih =>
    intro R hR h
    rcases hX R hR (reachable_of_pow_succ_pos h) with hL | hp
    · obtain ⟨j, h1, h2⟩ := exists_apply_pos_of_pow_succ_pos hM h
      have hj' : j = R₀ ∨ M.Reachable R₀ j := Or.inr (by
        rcases hR with heq | hR
        · exact heq ▸ Matrix.reachable_of_apply_pos h1
        · exact hR.trans hM (Matrix.reachable_of_apply_pos h1))
      have hj := ih j hj' h2
      rw [← hκL R hL]
      exact Finset.sum_pos' (fun S _ => mul_nonneg (hM R S) (hκ0 S))
        ⟨j, Finset.mem_univ j, mul_pos h1 hj⟩
    · exact hp

/-- An index reached through steps of `M ^ H` is reached through steps of `M`, for `H > 0`. -/
theorem Reachable.of_pow {H : ℕ} (hH : 0 < H) {i j : V}
    (h : (M ^ H).Reachable i j) : M.Reachable i j := by
  obtain ⟨k, hk, hp⟩ := h
  rw [← pow_mul] at hp
  exact ⟨H * k, Nat.mul_pos hH hk, hp⟩

/-- A closed walk of a nonnegative matrix may be repeated. -/
theorem pow_mul_apply_self_pos (hM : ∀ i j, 0 ≤ M i j) {p : ℕ} {a : V} (h : 0 < (M ^ p) a a)
    (j : ℕ) : 0 < (M ^ (p * j)) a a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ]
    exact Matrix.pow_add_apply_pos hM ih h

/-- **The return in steps of `M ^ H`.** If `a` reaches `b` in steps of `M ^ H` and `b` reaches `a`
in steps of `M`, then `b` reaches `a` in steps of `M ^ H`. Here `M` is nonnegative and `H > 0`. -/
theorem reachable_pow_symm (hM : ∀ i j, 0 ≤ M i j) {H : ℕ} (hH : 0 < H) {a b : V}
    (hab : (M ^ H).Reachable a b) (hba : M.Reachable b a) : (M ^ H).Reachable b a := by
  obtain ⟨k, hk, hp⟩ := hab
  rw [← pow_mul] at hp
  obtain ⟨l, hl, hq⟩ := hba
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have hW : 0 < (M ^ ((h + 1) * k + l)) a a := Matrix.pow_add_apply_pos hM hp hq
  have hWj := pow_mul_apply_self_pos hM hW h
  have h3 := Matrix.pow_add_apply_pos hM hq hWj
  have e : l + ((h + 1) * k + l) * h = (h + 1) * (l + k * h) := by ring
  rw [e, pow_mul] at h3
  exact ⟨l + k * h, by omega, h3⟩

/-- The indices that a self-reaching index `x` reaches and is reached from form its class, for a
nonnegative matrix. -/
theorem isClass_setOf_reachable (hM : ∀ i j, 0 ≤ M i j) {x : V} (hx : M.Reachable x x) :
    M.IsClass {y | M.Reachable x y ∧ M.Reachable y x} :=
  ⟨⟨x, hx, hx⟩, fun _ hi _ hj => hi.2.trans hM hj.1,
    fun _ ⟨_, hc, hvc⟩ ⟨_, hc', hcv⟩ => ⟨hc'.1.trans hM hcv, hvc.trans hM hc.2⟩⟩

/-- Between two indices of a class, the entries of the powers are at most those of the block on the
class, for a nonnegative matrix. -/
theorem pow_le_pow_blockOn (hM : ∀ i j, 0 ≤ M i j) {C : Set V} (hC : M.IsClass C) (k : ℕ) :
    ∀ {a b : V}, a ∈ C → b ∈ C → (M ^ k) a b ≤ ((M.blockOn C) ^ k) a b := by
  induction k with
  | zero => intro a b _ _; simp
  | succ k ih =>
    intro a b ha hb
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ C
    · rw [Matrix.blockOn_of_mem ha hx]
      exact mul_le_mul_of_nonneg_left (ih hx hb) (hM a x)
    · have hz : M a x * (M ^ k) x b = 0 := by
        by_contra hne
        have h1 : 0 < M a x * (M ^ k) x b :=
          lt_of_le_of_ne (mul_nonneg (hM a x) (Matrix.pow_apply_nonneg hM k x b)) (Ne.symm hne)
        have h2 : 0 < M a x := lt_of_le_of_ne (hM a x) fun h0 => by
          rw [← h0, zero_mul] at h1; exact lt_irrefl _ h1
        have h3 : 0 < (M ^ k) x b := (mul_pos_iff_of_pos_left h2).1 h1
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [pow_zero, Matrix.one_apply] at h3
          split_ifs at h3 with hxb
          · exact hx (hxb ▸ hb)
          · exact lt_irrefl _ h3
        · exact hx (hC.maximal x ⟨b, hb, k, hk, h3⟩ ⟨a, ha, Matrix.reachable_of_apply_pos h2⟩)
      rw [hz, Matrix.blockOn_of_notMem_right hx, zero_mul]

/-- The complex spectral radius of a real matrix is one exactly when its real radius is. -/
theorem spectralRadius_eq_one_iff_realRadius (A : Matrix V V ℝ) :
    spectralRadius ℂ (A.map Complex.ofReal) = 1 ↔ A.realRadius = 1 := by
  constructor
  · intro h
    refine le_antisymm ((Matrix.realRadius_le_one_iff A).2 h.le) (not_lt.1 fun hlt => ?_)
    exact absurd ((Matrix.realRadius_lt_one_iff A).1 hlt) (by rw [h]; exact lt_irrefl _)
  · intro h
    refine le_antisymm ((Matrix.realRadius_le_one_iff A).1 h.le) (not_lt.1 fun hlt => ?_)
    exact absurd ((Matrix.realRadius_lt_one_iff A).2 hlt) (by rw [h]; exact lt_irrefl _)

/-- A walk from an index of a class may be continued inside the class to any length, for a
nonnegative matrix. -/
theorem IsClass.exists_pow_pos_of_mem (hM : ∀ i j, 0 ≤ M i j) {C : Set V} (hC : M.IsClass C) {c : V}
    (hc : c ∈ C) (t : ℕ) : ∃ x ∈ C, 0 < (M ^ t) c x := by
  induction t with
  | zero => exact ⟨c, hc, by simp⟩
  | succ t ih =>
    obtain ⟨x, hx, hp⟩ := ih
    obtain ⟨p, hp0, hpp⟩ := hC.connected x hx x hx
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
    rw [pow_succ', Matrix.mul_apply] at hpp
    obtain ⟨y, hy⟩ : ∃ y, 0 < M x y * (M ^ p') y x := by
      by_contra hcon
      exact absurd hpp (not_lt.2 (Finset.sum_nonpos fun j _ => not_lt.1 fun hj => hcon ⟨j, hj⟩))
    have h1 : 0 < M x y := lt_of_le_of_ne (hM x y) fun h0 => by
      rw [← h0, zero_mul] at hy; exact lt_irrefl _ hy
    have h2 : 0 < (M ^ p') y x := (mul_pos_iff_of_pos_left h1).1 hy
    have hyC : y ∈ C := by
      rcases Nat.eq_zero_or_pos p' with rfl | hp'
      · rw [pow_zero, Matrix.one_apply] at h2
        split_ifs at h2 with hyx
        · exact hyx ▸ hx
        · exact absurd h2 (lt_irrefl _)
      · exact hC.maximal y ⟨x, hx, p', hp', h2⟩ ⟨x, hx, Matrix.reachable_of_apply_pos h1⟩
    refine ⟨y, hyC, ?_⟩
    have h3 : 0 < (M ^ 1) x y := by rw [pow_one]; exact h1
    exact Matrix.pow_add_apply_pos hM hp h3

/-- An index that reaches a class in steps of `M` reaches an index of it in steps of `M ^ H`. Here
`M` is nonnegative and `H > 0`. -/
theorem IsClass.exists_reachable_pow (hM : ∀ i j, 0 ≤ M i j) {H : ℕ} (hH : 0 < H) {C : Set V}
    (hC : M.IsClass C) {c R : V} (hc : c ∈ C) (hRc : M.Reachable R c) :
    ∃ x ∈ C, (M ^ H).Reachable R x := by
  obtain ⟨l, hl, hp⟩ := hRc
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  obtain ⟨x, hx, hq⟩ := exists_pow_pos_of_mem hM hC hc (h * l)
  have h3 := Matrix.pow_add_apply_pos hM hp hq
  have e : l + h * l = (h + 1) * l := by ring
  rw [e, pow_mul] at h3
  exact ⟨x, hx, l, hl, h3⟩

/-- **A positive length of closed walks common to every index that reaches itself**, for a
nonnegative matrix. -/
theorem exists_pos_forall_pow_apply_self_pos (hM : ∀ i j, 0 ≤ M i j) :
    ∃ H : ℕ, 0 < H ∧ ∀ c, M.Reachable c c → 0 < (M ^ H) c c := by
  classical
  have hex : ∀ c : V, ∃ p : ℕ, 0 < p ∧ (M.Reachable c c → 0 < (M ^ p) c c) := fun c => by
    by_cases hc : M.Reachable c c
    · obtain ⟨p, hp, h⟩ := hc
      exact ⟨p, hp, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose p hp hpp using hex
  refine ⟨∏ c, p c, Finset.prod_pos fun c _ => hp c, fun c hc => ?_⟩
  have e : ∏ c, p c = p c * ∏ c' ∈ Finset.univ.erase c, p c' :=
    (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ c)).symm
  rw [e]
  exact pow_mul_apply_self_pos hM (hpp c hc) _

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A positive factor does not change reachability. -/
theorem reachable_smul_iff {M : Matrix V V ℝ} {c : ℝ} (hc : 0 < c) {i j : V} :
    (c • M).Reachable i j ↔ M.Reachable i j := by
  have e : ∀ k, ((c • M) ^ k) i j = c ^ k * (M ^ k) i j := fun k => by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [e] at h
    exact ⟨k, hk, (mul_pos_iff_of_pos_left (pow_pos hc k)).1 h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, by rw [e]; exact mul_pos (pow_pos hc k) h⟩

/-- A class of a positive multiple of `M` is a class of `M`. -/
theorem IsClass.of_smul {M : Matrix V V ℝ} {c : ℝ} (hc : 0 < c) {C : Set V}
    (h : (c • M).IsClass C) : M.IsClass C :=
  ⟨h.nonempty, fun i hi j hj => (reachable_smul_iff hc).1 (h.connected i hi j hj),
    fun v ⟨a, ha, hva⟩ ⟨b, hb, hbv⟩ => h.maximal v ⟨a, ha, (reachable_smul_iff hc).2 hva⟩
      ⟨b, hb, (reachable_smul_iff hc).2 hbv⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- The block of a multiple is the multiple of the block. -/
theorem blockOn_smul (M : Matrix V V ℝ) (c : ℝ) (C : Set V) :
    (c • M).blockOn C = c • M.blockOn C := by
  ext i j
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · rw [Matrix.blockOn_of_mem hi hj, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.blockOn_of_mem hi hj]
    · rw [Matrix.blockOn_of_notMem_right hj, Matrix.smul_apply,
        Matrix.blockOn_of_notMem_right hj, smul_zero]
  · rw [Matrix.blockOn_of_notMem_left hi, Matrix.smul_apply, Matrix.blockOn_of_notMem_left hi,
      smul_zero]

/-- A nonnegative matrix of radius at most `ρ > 0`, divided by `ρ`, has spectral radius at most
one. -/
theorem spectralRadius_inv_smul_le_one {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hrad : M.realRadius ≤ ρ) : spectralRadius ℂ ((ρ⁻¹ • M).map Complex.ofReal) ≤ 1 := by
  have hi : 0 < ρ⁻¹ := inv_pos.2 hρ
  rw [← Matrix.realRadius_le_one_iff, Matrix.realRadius_smul_of_nonneg hMnn hi]
  calc ρ⁻¹ * M.realRadius ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left hrad hi.le
    _ = 1 := inv_mul_cancel₀ hρ.ne'

/-- **Reading a residue class more finely changes nothing on a class of `A ^ H`**: such a class is
reached from `R` in `k` steps with `n + k ≡ r` modulo `H` exactly when it is so reached with
`n + k ≡ r` modulo `H K`. Here `A` is nonnegative and `H`, `K` are positive. -/
theorem exists_reached_at_residue_mul_iff {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H K : ℕ}
    (hH : 0 < H)
    (hK : 0 < K) {C : Set V} (hC : (A ^ H).IsClass C) (R : V) (n r : ℕ) :
    (∃ c ∈ C, ∃ k, (n + k) % H = r % H ∧ 0 < (A ^ k) R c) ↔
      ∃ c ∈ C, ∃ k, (n + k) % (H * K) = r % (H * K) ∧ 0 < (A ^ k) R c := by
  constructor
  · rintro ⟨c, hc, k, hk, hp⟩
    have hle : n + k ≤ r + H * K * (n + k) :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hH hK)).trans (Nat.le_add_left _ _)
    have hmod : (n + k) % H = (r + H * K * (n + k)) % H := by
      rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    obtain ⟨x, hx, hcx⟩ := IsClass.exists_pow_pos_of_mem (Matrix.pow_apply_nonneg hA H) hC hc t
    refine ⟨x, hx, k + H * t, ?_, Matrix.pow_add_apply_pos hA hp (by rwa [pow_mul])⟩
    rw [show n + (k + H * t) = r + H * K * (n + k) by omega, Nat.add_mul_mod_self_left]
  · rintro ⟨c, hc, k, hk, hp⟩
    refine ⟨c, hc, k, ?_, hp⟩
    have h := congrArg (· % H) hk
    simpa only [Nat.mod_mul_right_mod] using h

/-- An index whose row is zero off the diagonal has no walk to another index. -/
theorem pow_apply_eq_zero_of_row {M : Matrix V V ℝ} {c : V} (h : ∀ S, S ≠ c → M c S = 0) (n : ℕ)
    {S : V} (hS : S ≠ c) : (M ^ n) c S = 0 := by
  induction n with
  | zero => rw [pow_zero, Matrix.one_apply_ne hS.symm]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : T = c
    · rw [hT, ih, mul_zero]
    · rw [h T hT, zero_mul]

/-- A positive entry of a power ends at the start or at an index reached from it. -/
theorem eq_or_reachable_of_pow_pos {A : Matrix V V ℝ} {n : ℕ} {R S : V} (h : 0 < (A ^ n) R S) :
    S = R ∨ A.Reachable R S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Matrix.one_apply] at h
    by_cases e : R = S
    · exact Or.inl e.symm
    · rw [if_neg e] at h; exact absurd h (lt_irrefl 0)
  · exact Or.inr ⟨n, hn, h⟩

/-- An end that is the start, or reached from it, has a positive entry in some power. -/
theorem exists_pow_pos_of_eq_or_reachable {A : Matrix V V ℝ} {R S : V}
    (h : S = R ∨ A.Reachable R S) : ∃ n, 0 < (A ^ n) R S := by
  rcases h with rfl | ⟨n, -, hn⟩
  · exact ⟨0, by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos⟩
  · exact ⟨n, hn⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- Inside a class, an entry of a power of the submatrix is positive exactly when that of the matrix
is, for a nonnegative matrix. -/
theorem IsClass.pow_submatrix_pos_iff (hA : ∀ i j, 0 ≤ A i j) {C : Set V} [Fintype C]
    (hC : A.IsClass C)
    (k : ℕ) (a b : C) :
    0 < ((A.submatrix (Subtype.val : C → V) Subtype.val) ^ k) a b ↔
      0 < (A ^ k) (a : V) (b : V) := by
  have hB : ∀ x y : C, 0 ≤ (A.submatrix (Subtype.val : C → V) Subtype.val) x y :=
    fun x y => hA _ _
  refine ⟨fun h => ?_, hC.pow_pos_submatrix hA k a b⟩
  induction k generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h ⊢
    by_cases hab : a = b
    · rw [if_pos (congrArg Subtype.val hab)]; exact one_pos
    · rw [if_neg hab] at h; exact absurd h (lt_irrefl 0)
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx
    have h1' := ih x (lt_of_le_of_ne (Matrix.pow_apply_nonneg hB k a x) h1.symm)
    have h2' : 0 < (A ^ 1) (x : V) (b : V) := by
      rw [pow_one]; exact lt_of_le_of_ne (hB x b) h2.symm
    exact Matrix.pow_add_apply_pos hA h1' h2'

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- A set of indices that no nonzero entry leaves holds what its indices reach, for a nonnegative
matrix. -/
theorem mem_of_reachable_of_closed (hM : ∀ i j, 0 ≤ M i j) {U : Set V}
    (hU : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) {R S : V} (hR : R ∈ U) (h : M.Reachable R S) :
    S ∈ U := by
  obtain ⟨n, -, hn⟩ := h
  exact ForwardClosed.mem_of_pow_pos hM
    (fun i hi j hj => by_contra fun hno => hj.ne' (hU i hi j hno)) n hR hn

end

end Matrix
