/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.PerronCertificate
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.ClassDStructure
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.DialClassT
import PricedGrammars.Countable.HubFloorFinishing
import PricedGrammars.Countable.HubFloorRates
import PricedGrammars.Countable.PhaseCells

/-!
# The cells of class D, and the certificates of local survival and of class D

A law in class D (an irreducible mean matrix with a bounded Perron vector `v^pf` of eigenvalue
`ρ_pf`, boundedly many references per production, a finishing floor and a Doeblin condition) has,
when it is strictly positive on a productive skeleton with countably many rules, its phase read by
`ρ_pf` alone: cell 1 iff `ρ_pf < 1`, cell 3 iff `ρ_pf = 1`, cell 7s iff `ρ_pf > 1`, and cells 2, 4,
5, 6 and 7n are empty; the global rate (which is `ρ_pf`) is never attained. Strong local survival
holds because every rule is a hub of the mean matrix (the Doeblin point, then irreducibility),
boundedly many references per production turn each hub into a hub floor, and a floor on avoidance
makes local extinction.

On a productive skeleton, at a strictly positive law, local survival at a rule `o` read from `o` has
a finite certificate: a finite rule set `F ∋ o` whose restricted mean matrix has convergence norm
above one at `o`; where the restricted kernel is irreducible, its infinite entries allowed, that is
a finite vector `cv > 0` on `F` and a factor `r > 1` with `r cv ≤ M_Q|_F cv`. Class D is certified
by its data with the Doeblin condition in hub form.

## Main results

* `CountableSkeleton.IsClassD.not_isGlobalRateAttained` — class D: the global rate is attained at
  no rule (in particular `ρ_glob = 1` is never attained).
* `CountableSkeleton.exists_hubFloor_of_isHub` — at most `bd` references per production, a law: a
  hub of the mean matrix at `o` is a hub floor at `o`.
* `CountableSkeleton.IsClassD.exists_isHub` — class D: every rule is a hub of the mean matrix.
* `CountableSkeleton.IsClassD.hasStrongLocalSurvival` — class D, countably many rules: strong
  local survival.
* `CountableSkeleton.IsClassD.isCell_iff_radius` — productive, strictly positive, class D,
  countably many rules: cell 1 iff `ρ_pf < 1`, cell 3 iff `ρ_pf = 1`, cell 7s iff `ρ_pf > 1`, and
  not cell 2, 4, 5, 6 or 7n.
* `CountableSkeleton.localExtinctionProb_singleton_self_lt_one_iff_exists_mem_finset` —
  productive, strictly positive: local survival at `o` from `o` iff some finite `F ∋ o` has
  `ρ_loc(o) > 1` for `M_Q|_F`.
* `CountableSkeleton.one_lt_convergenceNorm_restrict_iff_exists_le_smul` — any row function,
  `M_Q|_F` irreducible, infinite entries allowed: `ρ_loc > 1` for `M_Q|_F` iff some finite `cv > 0`
  on `F` and `r > 1` have `r cv ≤ M_Q|_F cv`.
* `CountableSkeleton.isClassD_iff_exists_isHub` — class D iff irreducible, a bounded Perron vector,
  boundedly many references per production, a finishing floor and a hub of the mean matrix.

## Modeling decisions

* Class D is `CountableSkeleton.IsClassD`; a hub is `CountableSkeleton.IsHub` (the Doeblin
  condition at a point mass); strong local survival is `CountableSkeleton.HasStrongLocalSurvival`.
* "Inside class D every phase certificate is `v^pf`" is read as
  `CountableSkeleton.IsClassD.isCell_iff_radius`: the bounded Perron vector, with its eigenvalue,
  decides the cell.
* The countability of the rules is the hypothesis under which the derivation tree law (used for
  strong local survival) is built.

## Scope

* The finite certificate of local survival is read from `o` itself; from another start it need not
  exist (`CountableSkeleton.LocalExtinctionCertificateWitness.branchingChain_certificate_survives`).
* Without irreducibility of `M_Q|_F` the vector does not certify growth; that counterexample is a
  witness grammar elsewhere (`PricedGrammars.CountableSkeleton.ReducibleCertificateWitness`).

## Tags

countable skeleton, class D, cells, strong local survival, hub, hub floor, certificate, Perron
vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Hubs and hub floors in class D -/

/-- **A hub of the mean matrix is a hub floor under boundedly many references per production**: for
a law with at most `bd` references per production and `M_Q^n(R, o) ≥ c > 0` at every rule, some `c′
> 0` has `c′ + a_{{o}}(R) ≤ 1` at every rule. -/
theorem exists_hubFloor_of_isHub {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    {n : ℕ} {o : V} {c : ℝ≥0∞} (h : G.IsHub Q.rows n o c) :
    ∃ c' : ℝ≥0∞, 0 < c' ∧ ∀ R, c' + G.avoidanceVector Q.rows {o} R ≤ 1 := by
  have hc0 : c ≠ 0 := ((NonnegKernel.isDoeblin_pure_iff _ n c o).1 h).2.1.ne'
  have key : ∀ R, 0 < c / (bd : ℝ≥0∞) ^ n ∧
      c / (bd : ℝ≥0∞) ^ n + G.avoidanceVector Q.rows {o} R ≤ 1 := fun R =>
    div_pos_and_div_add_le_one hc0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd))
      (avoidanceVector_le_one _ _ R) ((le_pow_mul_one_sub_iterate_of_isHub hbd Q h R).trans
        (mul_le_mul' le_rfl (tsub_le_tsub_left
          (avoidanceVector_le_iterate_generatingMap Q _ n R) 1)))
  exact ⟨c / (bd : ℝ≥0∞) ^ n, (key o).1, fun R => (key R).2⟩

/-- **In class D every rule is a hub**: for a row function in class D and any rule `S`, some
`n ≥ 1` and `c > 0` have `M_Q^n(R, S) ≥ c` at every rule `R`. -/
theorem IsClassD.exists_isHub {Q : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsClassD Q) (S : V) :
    ∃ n c, G.IsHub Q n S c := by
  obtain ⟨hirr, -, -, -, n, c, 𝔡, hn, hc, hD⟩ := h
  set K := G.meanMatrix Q
  obtain ⟨o, ho⟩ := 𝔡.support_nonempty
  have hdo : 𝔡 o ≠ 0 := (PMF.mem_support_iff 𝔡 o).1 ho
  have hgreen : K.green o S ≠ 0 :=
    (NonnegKernel.green_apply_ne_zero_iff K o S).2 (hirr o S).to_reflTransGen
  obtain ⟨m, hm⟩ : ∃ m, (K ^ m) o S ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hgreen (by rw [NonnegKernel.green_apply]; exact ENNReal.tsum_eq_zero.2 hall)
  refine ⟨n + m, c * 𝔡 o * (K ^ m) o S, ?_⟩
  refine (NonnegKernel.isDoeblin_pure_iff _ _ _ S).2
    ⟨le_add_right hn, ENNReal.mul_pos (ENNReal.mul_pos hc.ne' hdo).ne' hm, fun R => ?_⟩
  rw [pow_add, NonnegKernel.mul_apply]
  exact (mul_le_mul' (hD R o) le_rfl).trans
    (ENNReal.le_tsum (f := fun j => (K ^ n) R j * (K ^ m) j S) o)

/-- **Class D has strong local survival**: for a law in class D on countably many rules, every
finite nonempty rule set `A` has `q(R, A) = q(R)` at every rule. -/
theorem IsClassD.hasStrongLocalSurvival [Countable V] {Q : G.ProperLaw} (h : G.IsClassD Q.rows) :
    G.HasStrongLocalSurvival Q.rows := by
  obtain ⟨bd, hbd⟩ := h.2.2.1
  intro A _ hA R
  obtain ⟨S, hS⟩ := hA
  obtain ⟨n, c, hhub⟩ := h.exists_isHub S
  obtain ⟨c', hc', hfloor⟩ := exists_hubFloor_of_isHub hbd Q hhub
  obtain ⟨hlt, hle⟩ := avoidanceVector_le_one_sub_of_hubFloor hc' hfloor
  refine localExtinctionProb_eq_extinctionVector_of_avoidanceVector_le Q A hlt (fun T => ?_) R
  exact (avoidanceVector_anti Q.rows (Set.singleton_subset_iff.2 hS) T).trans (hle T)

/-! ### The global rate of class D is never attained -/

/-- **In class D the global rate is never attained**: for a law in class D, at every rule; in
particular `ρ_glob = 1` is never attained. -/
theorem IsClassD.not_isGlobalRateAttained {Q : G.ProperLaw} (h : G.IsClassD Q.rows) (R : V) :
    ¬ G.IsGlobalRateAttained Q.rows R := by
  obtain ⟨hirr, ⟨P⟩, hbd, -, n, c, 𝔡, hD⟩ := h
  have := 𝔡.support_nonempty.to_type
  have hloc := (localRate_eq_and_globalRate_eq_of_isDoeblin hbd Q hirr P hD R).1
  have h0 : P.radius ≠ 0 := hloc ▸ hirr.convergenceNorm_ne_zero R
  exact P.not_isRowGrowthRateAttained h0 (radius_ne_top_of_hasBoundedRefs hbd Q P) R

/-! ### The cells of class D -/

/-- **The cells of class D are read by the Perron root**: on a productive skeleton with countably
many rules, for a strictly positive law in class D with bounded Perron vector `P`: cell 1 iff
`ρ_pf < 1`, cell 3 iff `ρ_pf = 1`, cell 7s iff `ρ_pf > 1`, and the law is in none of cell 2,
cell 4, cell 5, cell 6, cell 7n. -/
theorem IsClassD.isCell_iff_radius [Countable V] (hG : G.Productive) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (h : G.IsClassD Q.rows)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) :
    (G.IsCell1 Q.rows ↔ P.radius < 1) ∧ (G.IsCell3 Q.rows ↔ P.radius = 1) ∧
      (G.IsCell7s Q.rows ↔ 1 < P.radius) ∧ ¬ G.IsCell2 Q.rows ∧ ¬ G.IsCell4 Q.rows ∧
      ¬ G.IsCell5 Q.rows ∧ ¬ G.IsCell6 Q.rows ∧ ¬ G.IsCell7n Q.rows := by
  obtain ⟨hirr, -, hbd, hT3, n, c, 𝔡, hD⟩ := h
  obtain ⟨R₀, -⟩ := 𝔡.support_nonempty
  have hg : ∀ R, G.globalRate Q.rows R = P.radius :=
    fun R => globalRate_eq_radius_of_boundedPerronVector P R
  have hl : ∀ R, G.localRate Q.rows R = P.radius :=
    fun R => (localRate_eq_and_globalRate_eq_of_isDoeblin hbd Q hirr P hD R).1
  have hna : ∀ R, ¬ G.IsGlobalRateAttained Q.rows R :=
    (show G.IsClassD Q.rows from ⟨hirr, ⟨P⟩, hbd, hT3, n, c, 𝔡, hD⟩).not_isGlobalRateAttained
  have hsls : G.HasStrongLocalSurvival Q.rows :=
    (show G.IsClassD Q.rows from ⟨hirr, ⟨P⟩, hbd, hT3, n, c, 𝔡, hD⟩).hasStrongLocalSurvival
  have hF1 : P.radius = 1 → G.IsFinishing Q.rows := isFinishing_of_radius_eq_one Q P hT3
  have hFlt : P.radius < 1 → G.IsFinishing Q.rows := fun h =>
    (isFinishing_of_globalRate Q hirr R₀).1 (by rw [hg]; exact h)
  have hNF : 1 < P.radius → ¬ G.IsFinishing Q.rows := fun h =>
    not_isFinishing_of_one_lt_localRate hG hpos hirr (o := R₀) (by rw [hl]; exact h)
  simp only [IsCell1, IsCell2, IsCell3, IsCell4, IsCell5, IsCell6, IsCell7s, IsCell7n, IsCell7,
    hg, hl]
  refine ⟨⟨fun h => h R₀, fun h _ => h⟩, ⟨fun h => (h.1 R₀).1, fun h1 =>
      ⟨fun R => ⟨h1, hna R⟩, hF1 h1⟩⟩, ⟨fun h => h.1 R₀, fun h => ⟨fun _ => h, hsls⟩⟩,
    fun h => hna R₀ (h R₀).2, fun h => h.2 (hF1 (h.1 R₀)), fun h => hNF (h.1 R₀) h.2,
    fun h => (h.2.2 R₀).not_gt (h.1 R₀), fun h => h.2 hsls⟩

/-! ### Certificates of local survival and of class D -/

/-- **Local survival at `o` read from `o` has a finite certificate containing `o`**: on a
productive skeleton, for a strictly positive law, `q(o, {o}) < 1` iff some finite rule set
`F ∋ o` has convergence norm above one at `o` for the restricted mean matrix `M_Q|_F`. -/
theorem localExtinctionProb_singleton_self_lt_one_iff_exists_mem_finset (hG : G.Productive)
    {Q : G.ProperLaw} (hpos : IsPositiveLaw Q) (o : V) :
    G.localExtinctionProb Q.rows {o} o < 1 ↔
      ∃ (F : Finset V) (ho : o ∈ F),
        1 < ((G.meanMatrix Q.rows).restrict (F : Set V)).convergenceNorm ⟨o, ho⟩ := by
  classical
  rw [localExtinctionProb_singleton_self_lt_one_iff_exists_finset hG hpos o]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨insert o F, Finset.mem_insert_self o F, ?_⟩
    rw [NonnegKernel.convergenceNorm_restrict_eq_truncation]
    exact hF.trans_le (NonnegKernel.convergenceNorm_mono
      (NonnegKernel.truncation_mono _ (Finset.subset_insert o F)) o)
  · rintro ⟨F, ho, hF⟩
    exact ⟨F, by rwa [NonnegKernel.convergenceNorm_restrict_eq_truncation] at hF⟩

/-- **Where the restricted kernel is irreducible, a vector certifies the growth**: for a row
function and a finite rule set `F` with `M_Q|_F` irreducible, `ρ_loc > 1` for `M_Q|_F` at a rule of
`F` iff some vector `cv > 0`, finite on `F`, and some factor `r > 1` have `r cv ≤ M_Q|_F cv`. A rule
may have infinitely many productions, and an entry of `M_Q|_F` may be infinite. -/
theorem one_lt_convergenceNorm_restrict_iff_exists_le_smul (Q : ∀ R, G.Production R → ℝ≥0∞)
    (F : Finset V) (hirr : ((G.meanMatrix Q).restrict (F : Set V)).IsIrreducible)
    (o : (F : Set V)) :
    1 < ((G.meanMatrix Q).restrict (F : Set V)).convergenceNorm o ↔
      ∃ (cv : ↥(F : Set V) → ℝ≥0∞) (r : ℝ≥0∞), (∀ S, cv S ≠ 0) ∧ (∀ S, cv S ≠ ⊤) ∧ 1 < r ∧
        r • cv ≤ (G.meanMatrix Q).restrict (F : Set V) • cv :=
  have : Nonempty (F : Set V) := ⟨o⟩
  hirr.lt_convergenceNorm_iff_exists_le_smul 1 o

/-- **Class D is certified by its data with a hub**: a row function is in class D iff its mean
matrix is irreducible with a bounded Perron vector, every production has boundedly many references,
it has a finishing floor, and some rule `o` is a hub, `M_Q^n(R, o) ≥ c > 0` at every rule (`n ≥
1`). -/
theorem isClassD_iff_exists_isHub {Q : ∀ R, G.Production R → ℝ≥0∞} :
    G.IsClassD Q ↔ (G.meanMatrix Q).IsIrreducible ∧ Nonempty (G.meanMatrix Q).BoundedPerronVector ∧
      G.HasBoundedRefs ∧ G.HasFinishingFloor Q ∧ ∃ n o c, G.IsHub Q n o c := by
  constructor
  · intro h
    obtain ⟨o, -⟩ := h.2.2.2.2.choose_spec.choose_spec.choose.support_nonempty
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.exists_isHub o).elim fun n hn =>
      hn.elim fun c hc => ⟨n, o, c, hc⟩⟩
  · rintro ⟨h1, h2, h3, h4, n, o, c, hc⟩
    exact ⟨h1, h2, h3, h4, n, c, PMF.pure o, hc⟩

end CountableSkeleton

end PricedGrammars
