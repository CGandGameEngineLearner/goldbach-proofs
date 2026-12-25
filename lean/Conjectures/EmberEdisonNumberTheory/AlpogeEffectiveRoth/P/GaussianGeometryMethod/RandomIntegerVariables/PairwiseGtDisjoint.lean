module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.IocFilter
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
variable (R : UltrafilterFilterAtTopUniformOnData)

theorem powLeCard_13 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.subInProof i).card := by
  filter_upwards [R.hJImpl.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJImpl : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ hJImpl
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : ResidueGeometry.UltrafilterTendstoAtTopRepData.iocFilter ⌊R.J i ^ 10⌋₊ ⊆ R.subInProof i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.subInProof i).card :=
    (ResidueGeometry.UltrafilterTendstoAtTopRepData.powLeIocFilter hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) hJImpl]

private theorem oneLeCard_5 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.subInProof i).card :=
  (tendstoFilter.eventually_ge_atTop 1).and (R.powLeCard_13.filter_mono R.hU)

private theorem cardStrictBound_8 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.subInProof i).card := by
  filter_upwards [R.oneLeCard_5] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem primeInProof_17 {i P : ℕ} (h : P ∈ R.subInProof i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem tendstoIff_5 {A : Set (ℕ × ℕ)} : A ∈ R.algebraMapGt ↔ Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def filterInProof_10 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.subInProof i).filter fun P => (i, P) ∉ A

private theorem filterIff_17 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.filterInProof_10 A i ↔ P ∈ R.subInProof i ∧ (i, P) ∉ A := by
  simp [filterInProof_10]

private theorem ncardCardEqFilter (A : Set (ℕ × ℕ)) (i : ℕ) : R.ncardCard A i = ((R.filterInProof_10 A i).card : ℝ) / (R.subInProof i).card := by
  rw [ncardCard, ← Set.ncard_coe_finset (R.filterInProof_10 A i)]
  simp only [← R.filterIff_17, Finset.setOfPred_mem]

private theorem powNonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.ncardCard A i := by
  unfold ncardCard
  positivity

private theorem aMembership_36 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.subInProof i, (i, P) ∈ A) :
    A ∈ R.algebraMapGt := by
  refine R.tendstoIff_5.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have hmiss : R.filterInProof_10 A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.filterIff_17.1 hP).2 (hi P (R.filterIff_17.1 hP).1)
  simp [ncardCardEqFilter, hmiss]

instance : R.algebraMapGt.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendstoIff_5.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.cardStrictBound_8.mono fun i hi => ?_)
    have hmiss : R.filterInProof_10 ∅ i = R.subInProof i := Finset.ext fun P => by simp [filterIff_17]
    rw [ncardCardEqFilter, hmiss, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.filterPrimes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.algebraMapGt :=
    R.aMembership_36 (Eventually.of_forall fun _ _ hP => R.primeInProof_17 hP)
  obtain ⟨p, hCoeffMemComap, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hCoeffMemComap⟩

theorem tendstoFilter_4 : Tendsto Prod.fst R.algebraMapGt (R.U : Filter ℕ) := fun _ hS =>
  R.aMembership_36 (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendstoFilterPrimes : Tendsto Prod.fst R.filterPrimes (R.U : Filter ℕ) := R.tendstoFilter_4.comp tendsto_comap

theorem aMembershipEventuallyMem : ∀ᶠ p in R.algebraMapGt, p.2 ∈ R.subInProof p.1 := R.aMembership_36 (Eventually.of_forall fun _ _ hP => hP)

theorem primeLePow {i P : ℕ} (h : P ∈ R.subInProof i) (hJImpl : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have hupImpl : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.primeInProof_17 h, Nat.ceil_le.1 h1, hupImpl, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := hupImpl.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem filterPrimesIffPrime {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.filterPrimes, q p) ↔ ∀ᶠ p in R.algebraMapGt, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [filterPrimes, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem tendstoIffSqueezeZeroNotMem (supportLeLog : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((supportLeLog i).card : ℝ) ≤ δ i * (R.subInProof i).card) :
    ∀ᶠ p in R.algebraMapGt, p.2 ∉ supportLeLog p.1 := by
  refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_ hδ)
  filter_upwards [h, R.cardStrictBound_8] with i hi hpos
  rw [ncardCardEqFilter, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.filterIff_17.1 hP).2

private theorem tendstoConstNhdsDivAtTopNotMem (supportLeLog : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((supportLeLog i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.algebraMapGt, p.2 ∉ supportLeLog p.1 := by
  refine R.tendstoIffSqueezeZeroNotMem supportLeLog (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendstoFilter) ?_
  filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
  have hJImpl : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
  calc ((supportLeLog i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.subInProof i).card := mul_le_mul_of_nonneg_left hIcoInclusion.2 (by positivity)

theorem filterMembership_3 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.algebraMapGt) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subInProof i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.algebraMapGt := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, hSmoothHypersurfacesEqIdx⟩ := tendstoBound_2 R.U R.hU (fun n i => R.ncardCard (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.tendstoIff_5.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.subInProof i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [hSmoothHypersurfacesEqIdx] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [ncardCardEqFilter, ncardCardEqFilter]
    congr 3
    ext P
    simp +contextual [filterIff_17]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem powBoundInProof_579 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subInProof i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.algebraMapGt, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have valuationCondition_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (R.subInProof i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
    have hJImpl : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
    refine (PrimesCardCondition_2.filterLeMul_3 _ (fun _ => R.primeInProof_17) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [hIcoInclusion.1, by norm_num])
  filter_upwards [valuationCondition_94, R.aMembershipEventuallyMem] with p hp hIcoInclusion
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hIcoInclusion, hlt⟩)

theorem logLeSubmodule_2 (u : uniformOnInProof) (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.algebraMapGt, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have valuationCondition_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.oneLeCard_5] with i hi hNeInProof hIcoInclusion
    refine (PrimesCardCondition_2.primeFactorsBound hNeInProof hi).trans ?_
    have hJImpl : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hIcoInclusion.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) hJImpl (zero_le_one.trans hIcoInclusion.1) (abs_nonneg C)])
  filter_upwards [valuationCondition_94, R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually h0] with p hp hIcoInclusion hNeInProof hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.primeInProof_17 hIcoInclusion, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hNeInProof⟩)

theorem powBoundInProof_58 (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.filterPrimes, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subInProof i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i hi0Impl hi
    refine le_trans (le_of_eq ?_) (hi ((R.subInProof i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.primeInProof_17]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (hi0Impl P)]
  refine R.filterPrimesIffPrime.2 ((R.powBoundInProof_579 g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem filterPrimes_2 (u : uniformOnInProof) (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.filterPrimesIffPrime.2 ((R.logLeSubmodule_2 u hu h0).mono fun _ hp _ => hp)

private theorem powLeCard_10 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algebraMapGt) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.tendstoIff_5.1 hS).eventually_le_const one_half_pos, R.cardStrictBound_8, R.oneLeCard_5]
    with i hi hpos hIcoInclusion
  rw [ncardCardEqFilter, div_le_iff₀ hpos] at hi
  set T := R.filterInProof_10 {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.subInProof i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.filterIff_17.2 ⟨hP, hn⟩)
  have hcard : ((R.subInProof i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [hIcoInclusion.2]

private theorem tendstoGtLog_24 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have differentiableOnEqExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendstoFilter
  refine Tendsto.congr' ?_ (by simpa using hconst.add (differentiableOnEqExp.const_mul 10))
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem addLePow_98 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1, tendstoFilter.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem pairwiseGtDisjoint_2 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.subInProof i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt)
    (N : ℕ → ℕ) (hN : R.FilterExpCondition_2 (coeffEqSupport N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algebraMapGt := by
    filter_upwards [hm, R.logLeSubmodule_2 (coeffEqSupport N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have honeImpl : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have hIcoInclusion : ∀ P ∈ S i, P ∈ R.subInProof i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have differentiableOnEqExp : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.primeInProof_17 (hIcoInclusion P hP)).pos) (R.primeLePow (hIcoInclusion P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, hENNRealGt⟩ := PrimesCardCondition_2.pairwiseLeLog (S i) (fun P hP => R.primeInProof_17 (hIcoInclusion P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL differentiableOnEqExp m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => hENNRealGt⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj hENNRealGt using honeImpl
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have logHeightLeFinrank : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.oneLeCard_5, R.addLePow_98 m w, R.powLeCard_10 S hS] with i hJImpl hAddLeFoldl hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le hJImpl.1
    obtain ⟨h1, h2⟩ := hENNRealGt i hJImpl.1 (hAddLeFoldl.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendstoGtLog_24.const_sub w)
    tendsto_const_nhds (logHeightLeFinrank.mono fun _ h => h.1) (logHeightLeFinrank.mono fun _ h => h.2)

end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
