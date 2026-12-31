import StoreT0
import Store13
import StoreN
import StoreA2
import StoreA1
import StoreA3
import StoreA5
import StoreA4
import StoreA6
import StoreA8
import StoreB1
import StoreA7
import StoreB2
import StoreB3
import StoreB6
import StoreB7
import StoreB8
import StoreB4
import StoreB5
import StoreC1
import StoreC2
import StoreC3
import StoreC4
/- StoreE1.lean -- values and facts for branches of the statements. -/
open PricedGrammars PricedGrammars.Skeleton MeasureTheory CriticalPair Condensation DepthTail Filter Topology
open scoped ENNReal NNReal Matrix
set_option linter.all false
namespace HY.Store.E1
noncomputable section
section e1a
open CountableSkeleton
/-! a solved charge on finitely many rules is the only one (finding for the "not computable, finitely many rules" row) -/
theorem fin_le {V : Type*} [Finite V] {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hRF : G.HasPositiveRuleFloor γ m) {x y : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hy : G.IsSolvedCharge γ m y) (R : V) : y R ≤ x R := by
  haveI : Nonempty V := ⟨R⟩
  obtain ⟨R0, h0⟩ := Finite.exists_max fun R => y R / x R
  set t := y R0 / x R0 with ht
  have hle : ∀ S, y S ≤ t * x S := fun S => (ENNReal.div_le_iff (hx.pos S).ne' (hx.ne_top S)).1 (h0 S)
  have htt : t ≠ ⊤ := ENNReal.div_ne_top (hy.ne_top _) (hx.pos _).ne'
  by_cases h1 : t ≤ 1
  · exact (hle R).trans (mul_le_of_le_one_left' h1)
  exfalso
  have h1' : 1 < t := not_le.1 h1
  have ht0 : t ≠ 0 := (one_pos.trans h1').ne'
  have e0 : y R0 = t * x R0 := (ENNReal.div_mul_cancel (hx.pos _).ne' (hx.ne_top _)).symm
  have fx := congrFun hx.fixed R0
  have fy := congrFun hy.fixed R0
  rw [chargedPhiAtShares_apply] at fx fy
  have sx : ∑' p, m R0 p / G.prodCharge γ x p = (x R0)⁻¹ := by rw [← fx, inv_inv]
  have sy : ∑' p, m R0 p / G.prodCharge γ y p = (y R0)⁻¹ := by rw [← fy, inv_inv]
  have hB : ∀ p, G.prodCharge γ x (R := R0) p ≠ ⊤ := fun p => by
    unfold CountableSkeleton.prodCharge
    exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx.ne_top S)⟩
  have hs : ∀ p : G.Production R0, ∑ S ∈ (G.mult R0 p).support, (G.mult R0 p S : ℝ≥0∞) * y S ≤ t * ∑ S ∈ (G.mult R0 p).support, (G.mult R0 p S : ℝ≥0∞) * x S := fun p => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => (mul_le_mul' le_rfl (hle S)).trans_eq (by ring)
  have hAB : ∀ p : G.Production R0, G.prodCharge γ y p ≤ t * G.prodCharge γ x p := fun p => by
    unfold CountableSkeleton.prodCharge
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' h1'.le) (hs p)
  have hAB' : ∀ p : G.Production R0, γ R0 p ≠ 0 → G.prodCharge γ y p < t * G.prodCharge γ x p := fun p hp => by
    have hsy : ∑ S ∈ (G.mult R0 p).support, (G.mult R0 p S : ℝ≥0∞) * y S ≠ ⊤ := ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hy.ne_top S)
    unfold CountableSkeleton.prodCharge
    rw [mul_add]
    refine ENNReal.add_lt_add_of_lt_of_le hsy ?_ (hs p)
    calc (γ R0 p : ℝ≥0∞) = 1 * γ R0 p := (one_mul _).symm
      _ < t * γ R0 p := ENNReal.mul_lt_mul_left (ENNReal.coe_ne_zero.2 hp) ENNReal.coe_ne_top h1'
  obtain ⟨p, hp⟩ : ∃ p, m R0 p ≠ 0 := by
    by_contra h
    push Not at h
    have : (x R0)⁻¹ = 0 := by rw [← sx]; simp [h]
    exact hx.ne_top R0 (ENNReal.inv_eq_zero.1 this)
  have hR := hRF R0
  have hγp : γ R0 p ≠ 0 := fun h => hR (ENNReal.tsum_eq_top_of_eq_top ⟨p, by rw [h]; exact ENNReal.div_zero hp⟩)
  have hmp : m R0 p ≠ ⊤ := fun h => hR (ENNReal.tsum_eq_top_of_eq_top ⟨p, by rw [h]; exact ENNReal.top_div_coe⟩)
  have key : ∑' p, m R0 p / (t * G.prodCharge γ x p) < ∑' p, m R0 p / G.prodCharge γ y p := by
    refine ENNReal.tsum_lt_tsum (i := p) ?_ (fun q => ENNReal.div_le_div_left (hAB q) _) ?_
    · refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun q => ENNReal.div_le_div_left (hAB q) _)
      rw [sy]; exact ENNReal.inv_ne_top.2 (hy.pos _).ne'
    · exact ENNReal.div_lt_div_left hp hmp (hAB' p hγp)
  rw [sy, e0] at key
  have e2 : ∑' p, m R0 p / (t * G.prodCharge γ x p) = t⁻¹ * ∑' p, m R0 p / G.prodCharge γ x p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ht0) (Or.inl htt), mul_assoc]
  rw [e2, sx, ENNReal.mul_inv (Or.inl ht0) (Or.inl htt)] at key
  exact lt_irrefl _ key
/-! a hub floor and finishing keep the global rate at the hub at most one (finding for the cell-5 row) -/
theorem ker_E {ι : Type*} (K : NonnegKernel ι) (o : ι) :
    (K.taboo {o}).potential (K • ({o} : Set ι).indicator (1 : ι → ℝ≥0∞)) o = PowerSeries.evalENNReal (K.firstReturnSeries o) 1 := by
  rw [NonnegKernel.potential_apply, NonnegKernel.firstReturnSeries, NonnegKernel.firstPassageSeries, PowerSeries.evalENNReal_mul, show PowerSeries.evalENNReal (PowerSeries.X : PowerSeries ℝ≥0∞) 1 = 1 by rw [PowerSeries.evalENNReal_apply, tsum_eq_single 1 fun n hn => by rw [PowerSeries.coeff_X, if_neg hn, zero_mul]]; simp, one_mul, PowerSeries.evalENNReal_apply]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mk, one_pow, mul_one]
  have e : K • ({o} : Set ι).indicator (1 : ι → ℝ≥0∞) = fun j => K j o * 1 := by
    funext R
    rw [NonnegKernel.smul_apply, tsum_eq_single o fun S hS => by simp [Set.indicator_of_notMem (show S ∉ ({o} : Set ι) from hS)]]
    simp
  rw [e, NonnegKernel.smul_column, mul_one]
theorem ker_T {ι : Type*} (T : NonnegKernel ι) {E : ι → ℝ≥0∞} (hT : T • E ≤ E) (n : ℕ) : T ^ n • E ≤ E := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul]; exact (NonnegKernel.smul_mono_right _ hT).trans ih
theorem ker_c {ι : Type*} (T : NonnegKernel ι) (c : ℝ≥0∞) (o : ι) : (T • fun _ => c) o = (T • fun _ => (1:ℝ≥0∞)) o * c := by
  rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply, ← ENNReal.tsum_mul_right]
  simp only [mul_one]
theorem ker_b {ι : Type*} (K : NonnegKernel ι) (o : ι) {c : ℝ≥0∞} (hc1 : c ≤ 1)
    (h : ∀ R, R ≠ o → c ≤ (K.taboo {o}).potential (K • ({o} : Set ι).indicator (1 : ι → ℝ≥0∞)) R)
    (hf : PowerSeries.evalENNReal (K.firstReturnSeries o) 1 ≤ 1) (n : ℕ) : PowerSeries.coeff n (K.tabooRowSumSeries o) ≤ c⁻¹ := by
  rw [← ker_E] at hf
  generalize hE : (K.taboo {o}).potential (K • ({o} : Set ι).indicator (1 : ι → ℝ≥0∞)) = E at h hf
  have hT : K.taboo {o} • E ≤ E := by
    have hEe := NonnegKernel.potential_eq (K.taboo {o}) (K • ({o} : Set ι).indicator (1 : ι → ℝ≥0∞))
    rw [hE] at hEe
    nth_rewrite 2 [hEe]; exact le_add_self
  have hTc : (K.taboo {o}) • (fun _ => c) ≤ K.taboo {o} • E := fun R => by
    rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
    refine ENNReal.tsum_le_tsum fun S => ?_
    by_cases hS : S = o
    · subst hS; rw [NonnegKernel.taboo_apply_of_mem K (Set.mem_singleton _), zero_mul, zero_mul]
    · exact mul_le_mul' le_rfl (h S hS)
  rw [NonnegKernel.coeff_tabooRowSumSeries]
  rcases n with _ | n
  · rw [pow_zero, one_smul]; exact ENNReal.one_le_inv.2 hc1
  refine ENNReal.le_inv_iff_mul_le.2 ?_
  rw [← ker_c, pow_succ, mul_smul]
  exact ((NonnegKernel.smul_mono_right _ hTc o).trans ((NonnegKernel.smul_mono_right _ hT o).trans (ker_T _ hT n o))).trans hf
theorem hub_rate {V : Type*} {G : CountableSkeleton V} (Q : G.ProperLaw) {o : V} {c : ℝ≥0∞} (hc : 0 < c)
    (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) (hf : G.firstReturnMass Q.rows o ≤ 1) : G.globalRate Q.rows o ≤ 1 := by
  have hc1 : c ≤ 1 := le_of_add_le_left (hfloor o)
  have hb := ker_b (G.meanMatrix Q.rows) o hc1 (fun R hR =>
    (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (avoidanceVector_le_one Q.rows {o} R)) (hfloor R)).trans
      (one_sub_avoidanceVector_le_potential Q o hR)) hf
  rw [globalRate_eq_max Q.rows o fun m => ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hc.ne') (hb m)]
  refine max_le ((NonnegKernel.evalENNReal_firstReturnSeries_one_le_one_iff _ o).1 hf) ?_
  exact PowerSeries.coeffGrowthRate_le_of_coeff_le_mul_pow (C := c⁻¹) (x := 1) (ENNReal.inv_ne_top.2 hc.ne') fun n => by rw [one_pow, mul_one]; exact hb n
end e1a
section e1b
open CountableSkeleton CountableSkeleton.ComputablePresentationWitness
abbrev ec := enumCharge ComputablePresentationWitness.haltEnum
theorem ecF : passStop.HasPositiveRuleFloor ec enumShares := hasPositiveRuleFloor_of_hasFiniteProductions
  ((passStopComputablePresentation Unit).hasFiniteProductions ()) (enumCharge_pos ComputablePresentationWitness.haltEnum) fun R p => (isShareProfile_enumShares.isUnnormalizedShares R p).2
theorem ecS : passStop.IsSolvedCharge ec enumShares (passStop.chargedLfp ec enumShares) := isSolvedCharge_chargedLfp passStop_productive isShareProfile_enumShares.isUnnormalizedShares ecF
abbrev ecN := chargedLfp_haltEnum_not_isComputable.2.2.2.2.2.2.2.2
abbrev ecC := chargedLfp_haltEnum_not_isComputable.2.1
abbrev ecM := chargedLfp_haltEnum_not_isComputable.2.2.1
/-- the stop share is `1/(n+2)²`, so every value of the operator is at most `(n+2)²` -/
theorem ecU (z : ℕ → ℝ≥0∞) (n : ℕ) : passStop.chargedPhiAtShares ec enumShares z n ≤ ((n + 2) ^ 2 : ℕ) := by
  rw [chargedPhiAtShares_apply]
  refine ENNReal.inv_le_iff_inv_le.1 ?_
  refine le_trans ?_ (ENNReal.le_tsum (show passStop.Production n from false))
  have h1 : passStop.prodCharge ec z (R := n) (show passStop.Production n from false) = 1 := by
    unfold CountableSkeleton.prodCharge
    rw [show passStop.mult n false = 0 by simp]
    simp [ec, enumCharge]
  rw [h1, div_one]
  change _ ≤ ENNReal.ofReal ((1 : ℕ) / ((n + 1) * (n + 3) + 1 : ℕ))
  rw [show (n + 1) * (n + 3) + 1 = (n + 2) ^ 2 by ring, Nat.cast_one, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
def ez : ℕ → ℝ≥0∞ := fun n => ((n + 2) ^ 2 : ℕ)
def ezc : ℕ → FracCode := fun n => FracCode.ofNat ((n + 2) ^ 2)
theorem ezC : Computable ezc := by
  have h : Primrec fun n : ℕ => (n + 2) ^ 2 := (Primrec.nat_mul.comp (Primrec.nat_add.comp .id (.const 2)) (Primrec.nat_add.comp .id (.const 2))).of_eq fun n => by simp [sq]
  exact (Primrec.option_some.comp (Primrec.pair h (Primrec.const 0))).to_comp
theorem ezE (n : ℕ) : ez n = ENNReal.ofFracCode (ezc n) := (ENNReal.ofFracCode_ofNat _).symm
theorem ezS : passStop.IsSupersolution ec enumShares ez := by intro n; exact ecU ez n
theorem ezT (n : ℕ) : ez n ≠ ⊤ := ENNReal.natCast_ne_top _
theorem ezI (n : ℕ) : (⨅ k, (⇑(passStop.chargedPhiAtShares ec enumShares))^[k] ez) n ≠ ⊤ := by
  rw [iInf_apply]; exact ne_top_of_le_ne_top (ezT n) (iInf_le _ 0)
theorem ezG (n : ℕ) : OrderHom.gfp (passStop.chargedPhiAtShares ec enumShares) n ≠ ⊤ := by
  rw [← OrderHom.map_gfp]; exact ne_top_of_le_ne_top (ezT n) (ecU _ n)
theorem layN {V : Type*} {G : CountableSkeleton V} (γ m) (A : Set V) (u x : V → ℝ≥0∞) {R : V} (h : R ∉ A) :
    G.layerPhiAtShares γ m A u x R = G.chargedPhiAtShares γ m (@Set.piecewise V (fun _ => ℝ≥0∞) A u x fun _ => Classical.propDecidable _) R := if_neg h
theorem ezL (n : ℕ) : (⨅ N, OrderHom.lfp (passStop.layerPhiAtShares ec enumShares {S | N < (id S : ℕ)} fun _ => ⊤)) n ≠ ⊤ := by
  rw [iInf_apply]
  refine ne_top_of_le_ne_top (ezT n) ((iInf_le _ n).trans ?_)
  rw [← OrderHom.map_lfp]
  have hn : n ∉ {S : ℕ | n < (id S : ℕ)} := fun h => lt_irrefl n h
  rw [layN _ _ _ _ _ hn]
  exact ecU _ n
theorem ezX : passStop.IsSingleExitExhaustion enumShares (fun k => Set.Iic k) (fun k => k + 1) 0 where
  finite k := Set.finite_Iic k
  mono _ _ h := Set.Iic_subset_Iic.2 h
  exhaust R := ⟨R, Set.mem_Iic.2 le_rfl⟩
  exitPoint_notMem k := by simp
  exitPoint_mem_succ k := by simp
  single_exit k R hR p _ S hS := by
    cases p
    · exact absurd (by simp) hS
    · have h : S = R + 1 := by
        by_contra h
        exact hS (Finsupp.single_eq_of_ne h)
      subst h
      rcases (Nat.lt_or_eq_of_le (show R ≤ k from hR)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h])
  start_mem := by simp
  reach R := by
    induction R with
    | zero => exact .refl
    | succ n ih =>
      refine ih.tail ⟨(true : Bool), (isShareProfile_enumShares.isUnnormalizedShares n _).1.ne', ?_⟩
      change (Finsupp.single (n + 1) 1 : ℕ →₀ ℕ) (n + 1) ≠ 0; simp
open ChainTowerWitness in
theorem twU : ∃! y, tower.IsSolvedCharge charge shares y := ⟨_, unique_solvedCharge_not_isComputable.2.2.2.2.2.2.1, unique_solvedCharge_not_isComputable.2.2.2.2.2.2.2.1⟩
theorem enF {V : Type*} [Encodable V] (N : ℕ) : {S : V | Encodable.encode S ≤ N}.Finite := (Set.finite_Iic N).preimage Encodable.encode_injective.injOn
/-! two solved charges on the pass/stop chain -/
def pγ : ∀ n, passStop.Production n → ℝ≥0 := fun n b => if (show Bool from b) then 2⁻¹ ^ n else 1
def pm : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b => if (show Bool from b) then 1 else 2⁻¹ ^ n
theorem pγp : passStop.IsPositiveCharge pγ := fun n b => by unfold pγ; split_ifs <;> positivity
theorem pmu : passStop.IsUnnormalizedShares pm := fun n b => by
  unfold pm; split_ifs
  · exact ⟨one_pos, ENNReal.one_ne_top⟩
  · exact ⟨ENNReal.pow_pos (by simp) _, ENNReal.pow_ne_top (by simp)⟩
theorem pmF : passStop.HasPositiveRuleFloor pγ pm := hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => inferInstanceAs (Finite Bool)) pγp fun R p => (pmu R p).2
theorem ptP : passStop.IsProductionPath (fun n => n) (fun _ => (true : Bool)) := fun n => by
  change (Finsupp.single (n + 1) 1 : ℕ →₀ ℕ) (n + 1) ≠ 0; simp
theorem ptS (n : ℕ) : passStop.productionPathShareProduct pm (fun n => n) (fun _ => (true : Bool)) n = 1 := by
  unfold CountableSkeleton.productionPathShareProduct
  refine Finset.prod_eq_one fun i _ => ?_
  change (1 : ℝ≥0∞) / ((Finsupp.single (i + 1) 1 : ℕ →₀ ℕ) (i + 1) : ℕ) = 1
  simp
theorem tw2 : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := by rw [ENNReal.tsum_geometric]; simp
theorem ptR : ∑' n, passStop.productionPathResistance pγ pm (passStop.structuralBound pγ pm) (fun n => n) (fun _ => (true : Bool)) n ≠ ⊤ := by
  refine ne_top_of_le_ne_top tw2 (ENNReal.tsum_le_tsum fun n => le_of_eq ?_)
  unfold CountableSkeleton.productionPathResistance CountableSkeleton.productionPathOffCharge
  rw [ptS]
  classical
  have h : ∀ D : DecidableEq ℕ, @Finset.erase ℕ D (passStop.mult n (true : Bool)).support (n + 1) = ∅ := fun D => by
    ext S
    simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun h => Finsupp.single_eq_of_ne h
  beta_reduce
  simp only [h, Finset.sum_empty, add_zero]
  simp [pγ, pm, ENNReal.inv_pow]
theorem ptC : ∑' n, passStop.productionPathSideConductance pγ pm (fun n => n) (fun _ => (true : Bool)) n ≠ ⊤ := by
  refine ne_top_of_le_ne_top tw2 (ENNReal.tsum_le_tsum fun n => le_of_eq ?_)
  unfold CountableSkeleton.productionPathSideConductance
  rw [ptS, one_mul]
  refine (tsum_fintype (β := Bool) _).trans ?_
  simp [pγ, pm]
theorem p2x : ∃ x y : ℕ → ℝ≥0∞, passStop.IsSolvedCharge pγ pm x ∧ passStop.IsSolvedCharge pγ pm y ∧ x 0 < y 0 :=
  CountableSkeleton.exists_isSolvedCharge_lt_of_isProductionPath passStop_productive pγp pmu pmF ptP ptR ptC
abbrev px := passStop.chargedLfp pγ pm
def py : ℕ → ℝ≥0∞ := p2x.choose_spec.choose
theorem pxs : passStop.IsSolvedCharge pγ pm px := isSolvedCharge_chargedLfp passStop_productive pmu pmF
theorem pys : passStop.IsSolvedCharge pγ pm py := p2x.choose_spec.choose_spec.2.1
theorem pxl {y : ℕ → ℝ≥0∞} (h : passStop.IsSolvedCharge pγ pm y) : px ≤ y := OrderHom.lfp_le _ h.fixed.le
theorem pxy : px < py := lt_of_le_of_ne (pxl pys) fun h => absurd ((p2x.choose_spec.choose_spec.2.2).trans_le' (pxl p2x.choose_spec.choose_spec.1 0)) (by rw [show p2x.choose_spec.choose = py from rfl, ← h]; exact lt_irrefl _)
theorem pq (n : ℕ) : ∃ q : passStop.Production n, 0 < pγ n q := ⟨(true : Bool), pγp _ _⟩
end e1b
section e1c
open CountableSkeleton
abbrev T1 (R : Unit) (p : haltK.Production R) : p = (default : halt.Production R) := Subsingleton.elim _ _
theorem ts1 (R : Unit) (f : haltK.Production R → ℝ≥0∞) : ∑' p, f p = f (default : halt.Production R) := tsum_eq_single _ fun q hq => absurd (Subsingleton.elim _ _) hq
theorem nr (R S : Unit) : ¬ haltK.Refs R S := fun ⟨p, h⟩ => h (DFunLike.congr_fun (C4.hm0 R p) S)
theorem gf1 (R : Unit) : OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares) R = 1 := by rw [← OrderHom.map_gfp]; exact C4.hphi _ R
theorem gfr : haltK.IsSolvedChargeOnReach () haltKCharge haltKShares (OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares)) := fun R _ =>
  ⟨by rw [gf1]; exact one_pos, by rw [gf1]; exact ENNReal.one_ne_top, congrFun (OrderHom.map_gfp _) R⟩
theorem hkr : haltK.IsSolvedChargeOnReach () haltKCharge haltKShares C4.hks := fun R _ => ⟨haltK_lfp.pos R, haltK_lfp.ne_top R, congrFun haltK_lfp.fixed R⟩
theorem gfe : OrderHom.gfp (haltK.chargedPhiAtShares haltKCharge haltKShares) = haltK.chargedLfp haltKCharge haltKShares := funext fun R => (gf1 R).trans (C4.hks1 R).symm
theorem cs1 (N : ∀ R, haltK.Production R → ℝ≥0∞) : haltK.IsCountSystemSolution haltKCharge N (fun _ => 1) := fun R _ _ => by
  rw [mul_one]; exact tsum_congr fun p => by rw [C4.hp1, mul_one]
theorem ct1 (R : Unit) : haltK.chargeTransform haltKCharge haltKLaw.rows 1 R = 1 := by
  unfold CountableSkeleton.chargeTransform
  simp only [ENNReal.one_rpow, mul_one]
  rw [tsum_derivMass]; exact C4.hxt _ _
theorem hh0 : (haltK.meanMatrix haltKLaw.rows).IsHarmonic (fun _ => 0) := by unfold NonnegKernel.IsHarmonic; rw [C4.hmm]; exact A3.K0_smul _
theorem tb1 {ι : Type*} {l : Filter ι} : Tendsto (fun _ : ι => (1:ℝ≥0∞)) l (𝓝 1) := tendsto_const_nhds
theorem hvQ (Q : haltK.ProperLaw) (R : Unit) : haltK.treeLawVisitation Q.rows () R = 1 := by
  rw [show Q.rows = haltKLaw.rows from funext fun R => funext fun p => (C4.hrw Q R p).trans (C4.hrw _ R p).symm]; exact C4.hvi R
theorem hsK {γ : ∀ R, haltK.Production R → ℝ≥0} {m x} (h : haltK.IsSolvedCharge γ m x) : haltK.IsFinishing (haltK.pricingOutput γ m x) := funext fun R => C4.hxt h.pricedLaw R
theorem kpt : haltK.IsSolvedCharge haltKCharge (haltK.keptShares haltKShares fun R => (∅ : Set (haltK.Production R))ᶜ) C4.hks := by rw [C4.hkp]; exact haltK_lfp
theorem lcb : haltK.IsLowerCutOutputBound haltKCharge haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) C4.hks fun _ => 1 := fun R => ⟨by simp, fun S h => absurd h (nr _ _)⟩
theorem ucb : haltK.IsUpperCutOutputBound haltKCharge haltKShares (fun R => (∅ : Set (haltK.Production R))ᶜ) C4.hks fun _ => 1 := fun R => ⟨by simp, fun S h => absurd h (nr _ _)⟩
theorem lrb : haltK.IsLowerResidualBound haltKCharge haltKShares C4.hks fun _ => 1 := fun R => ⟨by rw [C4.hphi, C4.hks1, one_mul], fun S h => absurd h (nr _ _)⟩
theorem urb : haltK.IsUpperResidualBound haltKCharge haltKShares C4.hks fun _ => 1 := fun R => ⟨by rw [C4.hphi, C4.hks1, one_mul], fun S h => absurd h (nr _ _)⟩
theorem nd1 : ∀ R : Unit, ∑' τ : haltK.Derivation R, haltK.derivMass haltKLaw.rows τ * (τ.nodeCount : ℝ≥0∞) ≠ ⊤ := fun _ => C4.hD2 (fun τ => (τ.nodeCount : ℝ≥0∞)) fun _ => ENNReal.natCast_ne_top _
theorem sz1 : (LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).extinctionVector (LabeledCopy.sizeTable haltK haltKLaw.rows () fun _ => 1) none = 1 := by
  refine (LabeledCopy.extinctionVector_maskedTable_none_eq_tsum _ _ _ _).trans ?_
  simp only [one_mul]
  rw [tsum_derivMass]; exact C4.hxt _ _
theorem sz2 : ∑' τ : haltK.Derivation (), (fun _ : ℕ => (1:ℝ≥0∞)) τ.nodeCount * haltK.derivMass haltKLaw.rows τ * CountableSkeleton.Derivation.accumulatedCharge haltKCharge τ ≠ ⊤ := by
  simp only [one_mul]; exact C4.hD3
theorem ht1 (R : Unit) (τ : haltK.Derivation R) : τ.height = 1 := by
  cases τ with | node p ch =>
    rw [CountableSkeleton.Derivation.height_node, Finset.sup_congr rfl (g := fun _ => 0) fun S hS => absurd (DFunLike.congr_fun (C4.hm0 R p) S) (Finsupp.mem_support_iff.1 hS)]; simp
theorem hM1 (R : Unit) : haltK.heightMass haltKLaw.rows 1 R = 1 := by
  unfold CountableSkeleton.heightMass
  simp only [ht1, le_refl, if_true]
  rw [tsum_derivMass]; exact C4.hxt _ _
theorem hM1' : haltK.heightMass haltKLaw.rows 1 () ≠ 0 := by rw [hM1]; exact one_ne_zero
theorem liv : (LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).IsLive ((LabeledCopy.rootedCopy haltK (fun _ => ℕ) ()).productiveTable (LabeledCopy.heightTable haltK haltKLaw.rows () (LabeledCopy.heightCapStartWeight 1))) none (some ⟨(), 1⟩) := by
  refine Relation.ReflTransGen.single ⟨ULift.up 1, ?_, ?_⟩
  · unfold CountableSkeleton.productiveTable
    rw [if_neg]
    · change LabeledCopy.heightCapStartWeight 1 1 ≠ 0; simp [LabeledCopy.heightCapStartWeight]
    · refine Finset.prod_ne_zero_iff.2 fun S hS => pow_ne_zero _ ?_
      have hS' : S = some ⟨(), 1⟩ := by
        by_contra h
        exact Finsupp.mem_support_iff.1 hS (Finsupp.single_eq_of_ne h)
      subst hS'
      refine C2.ext_pos (⟨(default : halt.Production ()), fun z => 1⟩ : LabeledCopy.ReplicatedProduction haltK (fun _ => ℕ) ()) ?_ fun y hy => ?_
      · have e : LabeledCopy.heightTable haltK haltKLaw.rows () (LabeledCopy.heightCapStartWeight 1) (some ⟨(), 1⟩) (⟨(default : halt.Production ()), fun z => 1⟩ : LabeledCopy.ReplicatedProduction haltK (fun _ => ℕ) ()) = haltKLaw.rows () (default : halt.Production ()) := by
          refine if_pos ?_
          haveI : IsEmpty (Σ S : (haltK.mult () (default : halt.Production ())).support, Fin (haltK.mult () (default : halt.Production ()) S)) := ⟨fun x => (Finsupp.mem_support_iff.1 x.1.2) rfl⟩
          unfold LabeledCopy.heightStep
          rw [Finset.univ_eq_empty, Finset.sup_empty]; rfl
        rw [e, C4.hrw]; exact one_ne_zero
      · refine absurd ?_ hy
        haveI : IsEmpty (Σ S : (haltK.mult () (default : halt.Production ())).support, Fin (haltK.mult () (default : halt.Production ()) S)) := ⟨fun x => (Finsupp.mem_support_iff.1 x.1.2) rfl⟩
        change (LabeledCopy.copyMult haltK (fun _ => ℕ) (R := ()) ⟨(default : halt.Production ()), fun z => 1⟩) y = 0
        unfold LabeledCopy.copyMult
        rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  · change (Finsupp.single (some ⟨(), 1⟩) 1 : Option (Σ _ : Unit, ℕ) →₀ ℕ) (some ⟨(), 1⟩) ≠ 0; simp
theorem bcp : haltKShares ∈ haltK.boundedChargeProfiles haltKCharge := ⟨haltKShares_profile, (iSup_le fun R => (C4.hks1 R).le).trans_lt ENNReal.one_lt_top⟩
theorem s0 : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R : Unit, ENNReal.ofReal |(fun _ : Unit => (0:ℝ)) R| ≤ c * haltK.chargedLfp haltKCharge haltKShares R := ⟨1, ENNReal.one_ne_top, fun R => by simp⟩
theorem lfT (R : Unit) : haltK.chargedLfp haltKCharge haltKShares R ≠ ⊤ := haltK_lfp.ne_top R
theorem tc1 (R : Unit) : 1 * haltK.chargedLfp haltKCharge haltKShares R ≤ haltK.tangentConst haltKCharge haltKShares (haltK.chargedLfp haltKCharge haltKShares) R := by
  rw [one_mul, show haltK.chargedLfp haltKCharge haltKShares R = 1 from C4.hks1 R]
  unfold CountableSkeleton.tangentConst CountableSkeleton.chargePerNode
  rw [ts1]
  beta_reduce
  rw [C4.hphi, C4.hp1, C4.hcl haltKShares_profile.isClosedShareProfile]
  simp [haltKCharge]
theorem sup1 : ⨆ R, haltK.expectedCharge haltKCharge haltKLaw.rows R ≠ ⊤ := by
  rw [ciSup_unique]; exact C4.hec _ _
theorem ctp1 (j : ℕ) : (4:ℝ≥0∞) ^ j ≤ ∑ k ∈ Finset.range 2, (haltK.conductanceTerm haltKCharge haltKShares k ())⁻¹ := by
  rw [Finset.sum_range_succ, C4.hct, ENNReal.inv_zero, add_top]; exact le_top
theorem c41 : 4 * haltK.chargedLfp haltKCharge haltKShares () ≤ 4 ^ 1 := by rw [show haltK.chargedLfp haltKCharge haltKShares () = 1 from C4.hks1 ()]; simp
theorem usc {ι : Type*} [Primcodable ι] : ENNReal.IsUpperSemicomputable fun _ : ι => (1:ℝ≥0∞) := by
  have h := (ENNReal.isComputable_ofFracCode (Computable.const (FracCode.ofNat 1) : Computable fun _ : ι => FracCode.ofNat 1)).2
  exact (congrArg ENNReal.IsUpperSemicomputable (funext fun _ => by simp)).mp h
theorem usl : ENNReal.IsUpperSemicomputable fun q : Unit × Unit => haltK.chargedLfp haltKCharge haltKShares q.2 :=
  (congrArg ENNReal.IsUpperSemicomputable (funext fun q => (C4.hks1 _).symm)).mp usc
/-! prefix codes -/
def c0 : haltK.PrefixCode := ⟨fun _ _ => [], fun R p q _ => Subsingleton.elim p q, fun R u hu v hv _ => by obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv; rfl⟩
def cu {V : Type*} (G : CountableSkeleton V) : G.PrefixCode := G.nonempty_productionEnumeration.some.unaryCode
theorem c0m (R : Unit) : c0.meanCodeLength haltKLaw.rows R ≠ ⊤ := by
  unfold CountableSkeleton.PrefixCode.meanCodeLength; rw [ts1]; simp [c0]
/-! one rule with infinitely many productions -/
instance infN (R : Unit) : Infinite ((C4.hN Unit ℕ).Production R) := inferInstanceAs (Infinite ℕ)
def nD : (C4.hN Unit ℕ).Derivation () := .leafNode (show ℕ from 0) (by ext; rfl)
def nC : (C4.hN Unit ℕ).Corpus () := ⟨1, fun _ => nD, fun _ => 1, fun _ => one_pos⟩
/-! blocks -/
theorem hbk (k : (Set.univ : Set Unit)) : Nonempty (haltK.Block Set.univ (k : Unit)) := C4.hwB k
theorem sdD : ∃ (n : ℕ) (c : ℝ≥0∞) (𝔡 : PMF Unit), (boomC.meanMatrix superLaw.rows).IsDoeblin n c 𝔡 := superLaw_classD.2.2.2.2
theorem emt (R : Unit) : ∃ t : ℝ, 1 < t ∧ ∑' p : haltK.Production R, haltKShares R p * ENNReal.ofReal t ^ haltK.refCount p ≠ ⊤ :=
  ⟨2, one_lt_two, by rw [ts1]; exact ENNReal.mul_ne_top (haltKShares_unnormalized R _).2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩
theorem cfE : ∃ (γ : ∀ R, haltK.Production R → ℝ≥0) (sp : ∀ R, haltK.Production R → ℝ≥0∞), haltK.HasChargeFloor γ ∧ haltK.IsShareProfile sp ∧ haltK.chart γ sp = haltKLaw.rows :=
  ⟨haltKCharge, haltKShares, haltKCharge_floor, haltKShares_profile, funext fun R => funext fun p => (C4.hrw haltK_lfp.pricedLaw R p).trans (C4.hrw _ R p).symm⟩
theorem pdr : ((halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows)).realRadius = 0 := by
  have h : (halt.precondition ()).meanMatrix (halt.restrictProdFun () haltRows) = 0 := by
    ext a b
    unfold Skeleton.meanMatrix
    simp [Skeleton.precondition, halt]
  rw [h]; simp [Matrix.realRadius]
def dT : ↥(halt.reachSet ()) := ⟨(), by simp [Skeleton.reachSet]; exact .refl⟩
theorem hrmU (R : (Set.univ : Set Unit)) : haltK.rowMass (haltK.pricingOutput haltKCharge haltKShares C4.hks) Set.univ (R : Unit) = 1 := by
  unfold CountableSkeleton.rowMass CountableSkeleton.blockLaw
  rw [tsum_derivMass, ← generatingMap_extinctionVector, generatingMap_apply]
  have hm : ∀ p : haltK.Production (R : Unit), (haltK.killedRegion Set.univ).mult (R : Unit) p = 0 := fun p => Finsupp.ext fun S => by
    by_contra h
    exact (C4.hne _ p Set.univ S ⟨0, Nat.pos_of_ne_zero h⟩)
  refine (tsum_congr fun p => by rw [hm p, Finsupp.prod_zero_index, mul_one]).trans ?_
  exact (ts1 _ _).trans (C4.hrw haltK_lfp.pricedLaw _ _)
/-! terminal shares at infinity -/
theorem tpT (R : Unit) : ∑' p : {p : haltK.Production R // haltK.IsTerminal p}, (fun _ _ => ⊤ : ∀ R, haltK.Production R → ℝ≥0∞) R p.1 / (haltKCharge R p.1 : ℝ≥0∞) = ⊤ :=
  ENNReal.tsum_eq_top_of_eq_top ⟨⟨(default : halt.Production R), C4.hm0 _ _⟩, ENNReal.top_div_coe⟩
theorem n1 (R : Unit) (p : haltK.Production R) : haltKLaw.rows R p = haltK.ruleMass haltKLaw.rows R * haltKLaw.rows R p := by
  rw [C4.hrm, C4.hrw]; simp
theorem lwo : haltKLaw.rows = fun _ _ => 1 := funext fun R => funext fun p => C4.hrw _ R p
theorem nfl : haltK.ConservesFlow haltKLaw.rows (Pi.single () 1) := by rw [lwo]; exact C4.hcf
theorem nft (R : Unit) : haltK.ruleMass haltKLaw.rows R ≠ ⊤ := by rw [C4.hrm, C4.hrw]; exact ENNReal.one_ne_top
theorem nf0 (R : Unit) : haltK.ruleMass haltKLaw.rows R ≠ 0 := by rw [C4.hrm, C4.hrw]; exact one_ne_zero
theorem nfs' : ∑' R, haltK.ruleMass haltKLaw.rows R ≠ ⊤ := by rw [lwo]; exact C4.htf
/-! a rule whose references are arbitrarily deep -/
def dp : CountableSkeleton (Option ℕ) where
  Production R := match R with | none => ℕ | some _ => Unit
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult R := match R with
    | none => fun k => Finsupp.single (some k) 1
    | some 0 => fun _ => 0
    | some (n + 1) => fun _ => Finsupp.single (some n) 1
theorem dpp (n : ℕ) : dp.IsProductive (some n) := by
  induction n with
  | zero => exact .step (show dp.Production (some 0) from ()) fun S h => absurd rfl h
  | succ n ih =>
    refine .step (show dp.Production (some (n + 1)) from ()) fun S h => ?_
    have : S = some n := by by_contra h2; exact h (Finsupp.single_eq_of_ne h2)
    subst this; exact ih
theorem dpd (n : ℕ) : n ≤ dp.depth (some n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := (dp.witnessProduction_spec (dpp (n + 1)) (S := some n) (by change (Finsupp.single (some n) 1 : Option ℕ →₀ ℕ) (some n) ≠ 0; simp)).2
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)
theorem dpu (N : ℕ) : ∃ (p : dp.Production none) (S : Option ℕ), dp.mult none p S ≠ 0 ∧ N ≤ dp.depth S :=
  ⟨(N : ℕ), some N, by change (Finsupp.single (some N) 1 : Option ℕ →₀ ℕ) (some N) ≠ 0; simp, dpd N⟩
theorem ple {tol : ℝ} (h : 0 < tol) (R : Unit) (p : haltK.Production R) : ENNReal.ofReal (Real.exp (-tol)) * haltKShares R p ≤ haltKShares R p :=
  mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith)))
theorem sld (e : ℝ≥0∞) : haltK.shareLogDist haltKShares haltKShares ≤ e := by
  unfold CountableSkeleton.shareLogDist
  refine iSup_le fun R => iSup_le fun p => ?_
  simp [logRatioDist]
theorem rq1 (R : Unit) (p : haltK.Production R) : ∃ q : ℚ, 0 < q ∧ ((haltKCharge R p : ℝ≥0) : ℝ) = q := ⟨1, one_pos, by simp [haltKCharge]⟩
theorem rq2 (R : Unit) (p : haltK.Production R) : ∃ q : ℚ, 0 < q ∧ haltKShares R p = ENNReal.ofReal (q : ℝ) := ⟨1, one_pos, by rw [C4.hcl haltKShares_profile.isClosedShareProfile]; simp⟩
/-! a grammar that never finishes -/
def lpQ : C4.lpK.ProperLaw := ⟨fun _ => PMF.pure ()⟩
theorem lpX (Q : C4.lpK.ProperLaw) (R : Unit) : C4.lpK.extinctionVector Q.rows R = 0 := extinctionVector_eq_zero_of_not_isProductive _ (C4.lpN R)
instance lpE (R : Unit) : IsEmpty (C4.lpK.Derivation R) := not_nonempty_iff.1 fun h => C4.lpN R ((C4.lpK.nonempty_derivation_iff R).1 h)
theorem lpZ (R : Unit) : C4.lpK.ruleMass (fun _ _ => 0) R = 0 := by unfold CountableSkeleton.ruleMass; exact tsum_zero
/-! one reference that every choice of productions uses -/
def rf : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := if R then Finsupp.single false 1 else 0
theorem rfm (p : rf.Production true) : rf.mult true p false ≠ 0 := by change (Finsupp.single false 1 : Bool →₀ ℕ) false ≠ 0; simp
/-! fragments of the one-production grammar -/
def fgK : haltK.FragmentSystem Set.univ := FragmentSystem.depthSystem ∅ 0
def fgF : fgK.FragmentSet ⟨(), trivial⟩ := ⟨Fragment.ofProduction (default : halt.Production ()), fun _ _ => rfl⟩
theorem fgE : IsEmpty fgF.1.Hole := ⟨fun h => absurd (DFunLike.congr_fun (C4.hm0 () (default : halt.Production ())) h.1.1.1) (Finsupp.mem_support_iff.1 h.1.1.2)⟩
theorem fgD : Nonempty ((fragmentSkeleton fgK).Derivation ⟨(), trivial⟩) := by
  refine ((fragmentSkeleton fgK).nonempty_derivation_iff _).2 (.step fgF fun S h => absurd ?_ h)
  haveI := fgE
  change (fgF.1.holes) S.1 = 0
  unfold Fragment.holes
  rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
theorem one1 : ∑' σ : haltK.Derivation (), (fun _ => 1 : haltK.Derivation () → ℝ≥0∞) σ = 1 := by
  haveI := C4.hD1 (); haveI : Unique (haltK.Derivation ()) := ⟨⟨C4.hkd⟩, fun _ => Subsingleton.elim _ _⟩
  haveI := Fintype.ofFinite (haltK.Derivation ())
  rw [tsum_fintype]; simp
theorem hrb1 : haltK.RefsBoundedBy 1 := fun R p => (C4.hrb R p).trans zero_le_one
theorem hun (R : Unit) : Tendsto (fun n => ⨆ ρ : ℕ → Unit, ⨆ (_ : ρ 0 = R), ⨆ (_ : ∀ i < n, haltK.Refs (ρ i) (ρ (i + 1))), ∏ i ∈ Finset.range n, (1 - haltK.terminalShare haltKShares (ρ i))) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => (le_antisymm (iSup_le fun ρ => iSup_le fun _ => iSup_le fun h => absurd (h 0 hn) (nr _ _)) bot_le).symm⟩)
theorem frm0 : haltK.firstReturnMass haltKLaw.rows () ≤ 1 := (C4.hfs 1).le
theorem cse : haltK.countingSeries 1 = haltK.extinctionVector haltKLaw.rows := by unfold CountableSkeleton.countingSeries; rw [lwo]
theorem cs0 : haltK.countingSeries 1 () ≠ 0 := by rw [cse, C4.hxt]; exact one_ne_zero
theorem csT : haltK.countingSeries 1 () ≠ ⊤ := by rw [cse, C4.hxt]; exact ENNReal.one_ne_top
theorem exT (n : ℕ) : haltK.exactCount () n ≠ ⊤ := by
  haveI := C4.hD1 (); haveI := Fintype.ofFinite (haltK.Derivation ())
  unfold CountableSkeleton.exactCount
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun τ _ => by split_ifs <;> simp
/-! first entrances into the whole space -/
theorem feU {ι : Type*} (K : NonnegKernel ι) (a b : (Set.univ : Set ι)) : K.firstEntranceKernel Set.univ a b = K a b := by
  have h : K.taboo Set.univ = 0 := funext fun i => funext fun j => NonnegKernel.taboo_apply_of_mem K (Set.mem_univ j) i
  classical
  unfold NonnegKernel.firstEntranceKernel
  rw [h, show (0 : NonnegKernel ι).green = 1 from funext fun i => funext fun j => by rw [A3.K0_green, NonnegKernel.one_apply], one_mul]; rfl
theorem fe0 (a b : (Set.univ : Set Unit)) : (haltK.meanMatrix haltKLaw.rows).firstEntranceKernel Set.univ a b = 0 := by rw [feU, C4.hmm]; rfl
theorem feT (a b : (Set.univ : Set Unit)) : (FamilyOfALawWitness.powerSkeleton.meanMatrix FamilyOfALawWitness.inverseSquareLaw.rows).firstEntranceKernel Set.univ a b = ⊤ := by
  rw [feU]; exact FamilyOfALawWitness.meanMatrix_inverseSquareLaw _ _
end e1c
section e1d
open CountableSkeleton
theorem ag1 {x : Unit → ℝ≥0∞} {P Q : Prop} {R : Prop} (h : (haltK.IsSolvedCharge haltKCharge haltKShares x ∧ P ∧ Q) ∧ R) : AgreeAtInfinity C4.hks x := by
  have e : x = C4.hks := funext fun S => ((congrFun h.1.1.fixed S).symm.trans (C4.hphi _ S)).trans (C4.hks1 S).symm
  rw [e]; exact C4.hag
theorem hRFk : haltK.HasPositiveRuleFloor haltKCharge haltKShares := fun R => by rw [ts1]; exact ENNReal.div_ne_top (haltKShares_unnormalized R _).2 (ENNReal.coe_ne_zero.2 (haltKCharge_pos R _).ne')
theorem nCr : nC.ruleCount () ≠ 0 := by
  have h : nC.count () (show ℕ from 0) ≠ 0 := by
    simp [CountableSkeleton.Corpus.count, nC, nD, CountableSkeleton.Derivation.useCount, CountableSkeleton.Derivation.statisticSum_leafNode]
    refine ⟨by decide, ?_⟩
    exact ne_of_eq_of_ne ((CountableSkeleton.Derivation.statisticSum_leafNode _ _ _).trans (if_pos rfl)) one_ne_zero
  exact fun h0 => h (ENNReal.tsum_eq_zero.1 h0 _)
theorem bmv (T : Unit) : (1:ℝ) = (branchOrHalt.meanMatrix critRows).mulVec (fun _ => 1) T := by
  refine Eq.trans ?_ (Fintype.sum_unique (fun S : Unit => (branchOrHalt.meanMatrix critRows) T S * (1:ℝ))).symm
  rw [show critRows = boomRows (1/2) from rfl, boom_mean_apply]; norm_num
theorem hyU (R : (Set.univ : Set Unit)) : ((haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares C4.hks)).firstEntranceKernel Set.univ).potential
    (fun S => (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares C4.hks) • (Set.univ : Set Unit)ᶜ.indicator fun _ => 0) ↑S) R ≠ ⊤ := by
  have h : (haltK.meanMatrix (haltK.pricingOutput haltKCharge haltKShares C4.hks)).firstEntranceKernel Set.univ = 0 := funext fun a => funext fun b => by rw [feU, C4.hmm]; rfl
  rw [h, A3.pot_zero, C4.hmm, A3.K0_smul]; exact ENNReal.zero_ne_top
theorem arc {p : unitInterval → ℕ → ℝ≥0∞} {R : Prop} (h : Continuous p ∧ Monotone p ∧ p 0 = px ∧ p 1 = py ∧ (∀ t, passStop.IsSolvedCharge pγ pm (p t)) ∧ R) :
    Set.range p ⊆ {y | passStop.IsSolvedCharge pγ pm y ∧ px ≤ y ∧ y ≤ py} := by
  rintro _ ⟨t, rfl⟩
  exact ⟨h.2.2.2.2.1 t, h.2.2.1 ▸ h.2.1 (unitInterval.nonneg' ), h.2.2.2.1 ▸ h.2.1 unitInterval.le_one'⟩
theorem arc2 {p : unitInterval → ℕ → ℝ≥0∞} {R : Prop} (h : Continuous p ∧ Monotone p ∧ R) : IsChain (fun x y => x ≤ y) (Set.range p) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact (le_total s t).imp (fun e => h.2.1 e) fun e => h.2.1 e
theorem isqP : IsPositiveLaw FamilyOfALawWitness.inverseSquareLaw := fun R p => by
  change 0 < FamilyOfALawWitness.inverseSquareRow p
  unfold FamilyOfALawWitness.inverseSquareRow
  by_cases h : (show ℕ from p) = 0
  · rw [if_pos h]; exact lt_of_lt_of_le (by simp) le_add_self
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 ?_) le_self_add
    have : (0:ℝ) < (show ℕ from p) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h)
    have := Real.pi_pos
    positivity
end e1d
theorem psr : CountableSkeleton.passStop.IsPreconditioned 0 := fun R => by
  induction R with
  | zero => exact .refl
  | succ n ih => exact ih.tail ⟨(true : Bool), by change (Finsupp.single (n + 1) 1 : ℕ →₀ ℕ) (n + 1) ≠ 0; simp⟩

end
end HY.Store.E1
