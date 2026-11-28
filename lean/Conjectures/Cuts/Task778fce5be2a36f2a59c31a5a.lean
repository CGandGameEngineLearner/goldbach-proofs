import Mathlib
import Conjectures.Goldbach.LowSkirtFromShortProgressions

/-! BEGIN InnerFloorGeometry.lean; sha256 98b89eceb61c72064eefbe955b847da8b66c3d6c5995347341a1f2977e28a2d2 -/
section
/- Geometry reduction only; this file does not claim the published asymptotic estimate. -/
namespace InnerFloorResearch

def arcSet (B : ℕ) (r n : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ r / ((q : ℝ) * n)}

theorem arcSet_mono {B C : ℕ} {r s n : ℝ}
    (hB : B ≤ C) (hr : r ≤ s) (hn : 0 ≤ n) :
    arcSet B r n ⊆ arcSet C s n := by
  intro t ht
  obtain ⟨q,a,hq,hqb,ha,hcop,hclose⟩ := ht
  exact ⟨q,a,hq,hqb.trans hB,ha,hcop,hclose.trans
    (div_le_div_of_nonneg_right hr (mul_nonneg (Nat.cast_nonneg q) hn))⟩

theorem inner_remainder_eq (Q B : ℕ) (r R u n : ℝ)
    (hr : r ≤ R) (hu : u ≤ R) (hn : 0 ≤ n) :
    (((arcSet B R n \ arcSet Q r n) \
      (arcSet Q R n \ arcSet Q r n)) ∩ arcSet B u n) =
      arcSet B u n \ arcSet Q R n := by
  have hA := arcSet_mono (B := Q) (C := Q) (r := r) (s := R) le_rfl hr hn
  have hI := arcSet_mono (B := B) (C := B) (r := u) (s := R) le_rfl hu hn
  ext t
  constructor
  · rintro ⟨⟨⟨hw,ha⟩,hl⟩,hi⟩
    exact ⟨hi,fun h => hl ⟨h,ha⟩⟩
  · rintro ⟨hi,hl⟩
    have ha : t ∉ arcSet Q r n := fun h => hl (hA h)
    exact ⟨⟨⟨hI hi,ha⟩,fun h => hl h.1⟩,hi⟩

theorem medium_witness (Q B : ℕ) (u R n : ℝ)
    (hu : u ≤ R) (hn : 0 ≤ n) {t : ℝ}
    (ht : t ∈ arcSet B u n \ arcSet Q R n) :
    ∃ q a : ℕ, Q < q ∧ 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ u / ((q : ℝ) * n) := by
  obtain ⟨hi,hl⟩ := ht
  obtain ⟨q,a,hq,hqb,ha,hcop,hclose⟩ := hi
  have hlarge : Q < q := by
    by_contra! hsmall
    apply hl
    exact ⟨q,a,hq,hsmall,ha,hcop,hclose.trans
      (div_le_div_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg q) hn))⟩
  exact ⟨q,a,hlarge,hq,hqb,ha,hcop,hclose⟩


/-- Separation for two reduced rational windows with independently specified widths.
The cross-multiplication argument adapts MajorNumeratorDilation's
cross_eq_of_overlap (Apache-2.0; original separation credited to wzhxzkk, PR 153). -/
theorem overlap_center_eq {q r a b : ℕ} {u v n t : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hn : 0 < n)
    (hc : a.Coprime q) (hd : b.Coprime r)
    (hsmall : u*(r:ℝ)+v*(q:ℝ)<n)
    (ha : |t-(a:ℝ)/q| ≤ u/((q:ℝ)*n))
    (hb : |t-(b:ℝ)/r| ≤ v/((r:ℝ)*n)) :
    q=r ∧ a=b := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hr
  have hprod : 0 < (q:ℝ)*r := mul_pos hqr hrr
  have hrad : u/((q:ℝ)*n)+v/((r:ℝ)*n)<1/((q:ℝ)*r) := by
    calc
      _ = (u*(r:ℝ)+v*(q:ℝ))/((q:ℝ)*r*n) := by
        field_simp
      _ < n/((q:ℝ)*r*n) := (div_lt_div_iff_of_pos_right (by positivity)).2 hsmall
      _ = _ := by field_simp
  have he : a*r=b*q := by
    by_contra hne
    have hsep : 1/((q:ℝ)*r) ≤ |(a:ℝ)/q - b/r| := by
      rw [show (a:ℝ)/q - b/r = (a*r-b*q)/(q*r) by field_simp,
        abs_div, abs_of_pos hprod]
      apply (div_le_div_iff_of_pos_right hprod).2
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hgap : (a:ℝ)*r + 1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt hab
        linarith [neg_le_abs ((a:ℝ)*r-b*q)]
      · have hgap : (b:ℝ)*q + 1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt hba
        linarith [le_abs_self ((a:ℝ)*r-b*q)]
    have ht := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
    rw [abs_sub_comm ((a:ℝ)/q) t] at ht
    linarith
  have hdiv1 : q ∣ r := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hdiv2 : r ∣ q := hd.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hdiv1 hdiv2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩

def mediumBand (Q B : ℕ) (u n : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, Q<q ∧ 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q| ≤ u/((q:ℝ)*n)}

/-- The excluded low-modulus mask can be dropped exactly once the rational
separation inequality holds. This statement makes no estimate of prime sums. -/
theorem masked_medium_eq (Q B : ℕ) (u R n : ℝ)
    (hu : 0≤u) (huR : u≤R) (hn : 0<n)
    (hsmall : u*(Q:ℝ)+R*(B:ℝ)<n) :
    arcSet B u n \ arcSet Q R n = mediumBand Q B u n := by
  ext t
  constructor
  · exact fun ht => medium_witness Q B u R n huR hn.le ht
  · rintro ⟨q,a,hqQ,hq,hqB,ha,hcop,hclose⟩
    refine ⟨⟨q,a,hq,hqB,ha,hcop,hclose⟩,?_⟩
    rintro ⟨r,b,hr,hrQ,hb,hd,hnear⟩
    have hsmall' : u*(r:ℝ)+R*(q:ℝ)<n :=
      (add_le_add
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hrQ) hu)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqB) (hu.trans huR))).trans_lt hsmall
    have he := overlap_center_eq (by omega : 0<q) (by omega : 0<r)
      hn hcop hd hsmall' hclose hnear
    omega

theorem mediumBand_unique (Q B : ℕ) (u n : ℝ) (hu : 0≤u) (hn : 0<n)
    (hsmall : 2*u*(B:ℝ)<n)
    {q r a b : ℕ} {t : ℝ}
    (hq : Q<q) (hr : Q<r) (hqB : q≤B) (hrB : r≤B)
    (hc : a.Coprime q) (hd : b.Coprime r)
    (ha : |t-(a:ℝ)/q| ≤ u/((q:ℝ)*n))
    (hb : |t-(b:ℝ)/r| ≤ u/((r:ℝ)*n)) :
    q=r ∧ a=b := by
  apply overlap_center_eq (by omega : 0<q) (by omega : 0<r) hn hc hd _ ha hb
  have h1 := mul_le_mul_of_nonneg_left (show (q:ℝ)≤B by exact_mod_cast hqB) hu
  have h2 := mul_le_mul_of_nonneg_left (show (r:ℝ)≤B by exact_mod_cast hrB) hu
  linarith

end InnerFloorResearch

end

/-! BEGIN InnerFloorModelTransfer.lean; sha256 d527e1221bbcc5f08a101c5dde1dd1d5616138c7b5d2d6997f32c38c9ebae91a -/
section
open Finset MeasureTheory Filter
open scoped Interval Topology Classical

namespace InnerFloorResearch

noncomputable section
set_option maxHeartbeats 1500000

open GoldbachFourthMoment (phase primeSum)
open GoldbachGRHArcs (center centers mem_centers)
open GoldbachGRHApproximation (integrand)
open GoldbachGRHModel (model model_continuous)

def realRadius (n : ℕ) (u : ℝ) (q : ℕ) : ℝ := u / ((q : ℝ) * (n : ℝ))

def realArc (n : ℕ) (u : ℝ) (i : ℕ × ℕ) : Set ℝ :=
  {t | |t - center i| ≤ realRadius n u i.1}

theorem realArc_eq_Icc (n : ℕ) (u : ℝ) (i : ℕ × ℕ) :
    realArc n u i =
      Set.Icc (center i - realRadius n u i.1) (center i + realRadius n u i.1) := by
  ext t
  change |t - center i| ≤ _ ↔ _
  rw [abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

def mediumIndices (Q A : ℕ) : Finset (ℕ × ℕ) :=
  (centers A).filter (fun i => Q < i.1)

theorem mediumIndices_spec {Q A : ℕ} {i : ℕ × ℕ} :
    i ∈ mediumIndices Q A ↔ Q < i.1 ∧ i.1 ≤ A ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
  simp only [mediumIndices, mem_filter, mem_centers]
  constructor
  · rintro ⟨⟨_, hA, ha, hc⟩, hQ⟩
    exact ⟨hQ, hA, ha, hc⟩
  · rintro ⟨hQ, hA, ha, hc⟩
    exact ⟨⟨by omega, hA, ha, hc⟩, hQ⟩

theorem mediumBand_eq_union (n Q A : ℕ) (u : ℝ) :
    mediumBand Q A u n = ⋃ i ∈ mediumIndices Q A, realArc n u i := by
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q,a,hQ,_,hA,ha,hc,ht⟩
    exact ⟨(q,a), mediumIndices_spec.mpr ⟨hQ,hA,ha,hc⟩, ht⟩
  · rintro ⟨⟨q,a⟩,hi,ht⟩
    obtain ⟨hQ,hA,ha,hc⟩ := mediumIndices_spec.mp hi
    exact ⟨q,a,hQ,by omega,hA,ha,hc,ht⟩

theorem measurable_mediumBand (n Q A : ℕ) (u : ℝ) :
    MeasurableSet (mediumBand Q A u n) := by
  rw [mediumBand_eq_union]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => by
    rw [realArc_eq_Icc]
    exact measurableSet_Icc

def arcCell (n : ℕ) (u : ℝ) (i : ℕ × ℕ) : Set ℝ := realArc n u i ∩ Set.Ioc 0 1

theorem measurable_arcCell (n : ℕ) (u : ℝ) (i : ℕ × ℕ) :
    MeasurableSet (arcCell n u i) := by
  unfold arcCell
  rw [realArc_eq_Icc]
  exact measurableSet_Icc.inter measurableSet_Ioc

theorem arcCells_disjoint {n Q A : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 ≤ u)
    (hsep : 2*u*(A : ℝ) < (n : ℝ)) :
    (↑(mediumIndices Q A) : Set (ℕ × ℕ)).PairwiseDisjoint (arcCell n u) := by
  rintro ⟨q,a⟩ hi ⟨r,b⟩ hj hij
  change Disjoint (arcCell n u (q,a)) (arcCell n u (r,b))
  rw [Set.disjoint_left]
  intro t ht ht'
  obtain ⟨hq,hqA,_,hc⟩ := mediumIndices_spec.mp (show (q,a) ∈ mediumIndices Q A from hi)
  obtain ⟨hr,hrA,_,hd⟩ := mediumIndices_spec.mp (show (r,b) ∈ mediumIndices Q A from hj)
  obtain ⟨hqr,hab⟩ := mediumBand_unique Q A u (n : ℝ) hu (by exact_mod_cast hn)
    hsep hq hr hqA hrA hc hd ht.1 ht'.1
  exact hij (Prod.ext hqr hab)

/-- Interior centers yield the full symmetric beta-window. The singleton
at zero does not contribute to the integral. -/
theorem arcCell_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n q a : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hun : u ≤ n)
    (hq : 2 ≤ q) (ha : a ≤ q) (hc : a.Coprime q) (G : ℝ → E) :
    (∫ t in arcCell n u (q,a), G (t - center (q,a))) =
      ∫ t in -(realRadius n u q)..(realRadius n u q), G t := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha0 : 1 ≤ a := by
    by_contra! h
    have he : a = 0 := by omega
    have h1 := (Nat.coprime_zero_left q).mp (he ▸ hc)
    omega
  have haq : a + 1 ≤ q := by
    by_contra! h
    have he : a = q := by omega
    have h1 : q = 1 := by simpa [he, Nat.Coprime] using hc
    omega
  have hrad : 0 ≤ realRadius n u q := div_nonneg hu (mul_pos hqR hnR).le
  have hr : realRadius n u q ≤ 1/(q : ℝ) := by
    apply (div_le_iff₀ (mul_pos hqR hnR)).2
    convert hun using 1
    field_simp
  have hleft : realRadius n u q ≤ center (q,a) :=
    hr.trans (div_le_div_of_nonneg_right (by exact_mod_cast ha0) hqR.le)
  have hright : center (q,a) + realRadius n u q ≤ 1 := by
    apply (add_le_add_right hr _).trans
    change (a : ℝ)/q + 1/(q : ℝ) ≤ 1
    rw [← add_div, div_le_one hqR]
    exact_mod_cast haq
  have hsub : realArc n u (q,a) ⊆ Set.Icc 0 1 := by
    rw [realArc_eq_Icc]
    exact Set.Icc_subset_Icc (sub_nonneg.mpr hleft) hright
  have he : arcCell n u (q,a) =ᵐ[volume] realArc n u (q,a) := by
    have h : Set.Ioc (0 : ℝ) 1 =ᵐ[volume] Set.Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
    filter_upwards [h] with t ht
    change (t ∈ realArc n u (q,a) ∧ t ∈ Set.Ioc 0 1) ↔ t ∈ realArc n u (q,a)
    exact ⟨And.left, fun hp => ⟨hp, ht.mpr (hsub hp)⟩⟩
  have hInt :
      (∫ t in arcCell n u (q,a), G (t - center (q,a))) =
        ∫ t in realArc n u (q,a), G (t - center (q,a)) :=
    setIntegral_congr_set he
  rw [hInt,
    realArc_eq_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hrad] :
      center (q,a) - realRadius n u q ≤ center (q,a) + realRadius n u q),
    intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

theorem sum_mediumIndices {E : Type*} [AddCommMonoid E] (Q A : ℕ)
    (F : ℕ × ℕ → E) :
    (∑ i ∈ mediumIndices Q A, F i) =
      ∑ q ∈ Ioc Q A, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), F (q,a) := by
  have he : (Icc 1 A).filter (fun q => Q < q) = Ioc Q A := by
    ext q
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [mediumIndices, sum_filter, GoldbachGRHArcs.sum_centers_eq, ← he]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases h : Q < q <;> simp [h]

def mediumIntegral (n Q A : ℕ) (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (mediumBand Q A u n).indicator (integrand n) t

def mediumModel (n Q A : ℕ) (u : ℝ) : ℂ :=
  ∑ i ∈ mediumIndices Q A, ∫ t in arcCell n u i, model n i t ^ 2 * phase (-(n : ℝ)*t)

def mediumCellEnergy (n Q A : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ mediumIndices Q A, ∫ t in arcCell n u i, ‖primeSum n t - model n i t‖^2

theorem mediumIntegral_eq_sum {n Q A : ℕ} {u : ℝ} (hn : 0 < n) (hu : 0 ≤ u)
    (hsep : 2*u*(A : ℝ) < (n : ℝ)) :
    mediumIntegral n Q A u = ∑ i ∈ mediumIndices Q A, ∫ t in arcCell n u i, integrand n t := by
  have hf : Continuous (integrand n) := by unfold integrand primeSum phase; fun_prop
  have hUnion :
      (⋃ i ∈ mediumIndices Q A, arcCell n u i) =
        mediumBand Q A u n ∩ Set.Ioc 0 1 := by
    ext t
    rw [mediumBand_eq_union]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, arcCell]
    constructor
    · rintro ⟨i, hi, ha, ht⟩
      exact ⟨⟨i,hi,ha⟩,ht⟩
    · rintro ⟨⟨i,hi,ha⟩,ht⟩
      exact ⟨i,hi,ha,ht⟩
  rw [mediumIntegral, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator (measurable_mediumBand n Q A u), Set.inter_comm (Set.Ioc 0 1) (mediumBand Q A u n), ← hUnion]
  exact integral_biUnion_finset (mediumIndices Q A) (fun i _ => measurable_arcCell n u i)
    (arcCells_disjoint hn hu hsep) (fun i _ => (hf.intervalIntegrable 0 1).1.mono_set
      Set.inter_subset_right)

theorem mediumModel_re {n Q A : ℕ} {u : ℝ} (hn : 0 < n) (hQ : 1 ≤ Q)
    (hu : 0 ≤ u) (hun : u ≤ (n : ℝ)) :
    (mediumModel n Q A u).re =
      ∑ q ∈ Ioc Q A, (GoldbachExplicitModeledMajor.coefficient q n).re *
        GoldbachGRHKernel.mass n (realRadius n u q) := by
  have he :
      mediumModel n Q A u =
        ∑ q ∈ Ioc Q A, GoldbachExplicitModeledMajor.coefficient q n *
          (GoldbachGRHKernel.mass n (realRadius n u q) : ℂ) := by
    rw [mediumModel, sum_mediumIndices]
    apply sum_congr rfl
    intro q hq
    have hq₂ : 2 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    have hR : ((range (q+1)).filter (fun a => a.Coprime q)) =
        (range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨ha,hc⟩
        have hne : a ≠ q := by
          intro heq
          have h1 : q = 1 := by simpa [heq,Nat.Coprime] using hc
          omega
        exact ⟨by omega,hc⟩
      · rintro ⟨ha,hc⟩
        exact ⟨by omega,hc⟩
    rw [hR, ← GoldbachGRHModelAssembly.sum_signedFactor, sum_mul]
    apply sum_congr rfl
    intro a ha
    obtain ⟨haq,hcop⟩ := mem_filter.mp ha
    simp_rw [GoldbachGRHModelAssembly.model_square_eq]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
      arcCell_translate hn hu hun hq₂ (mem_range.mp haq).le hcop
        (fun t : ℝ => ‖GoldbachGRHKernel.kernel n t‖^2)] <;> rfl
  rw [he]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

/-- The Ramanujan model has the required signed lower floor at arbitrary
real widths up to half the ambient length. The weights are kernel masses
on nested beta-intervals, so the prefix bound is used by summation by parts. -/
theorem realWidthModelFloor (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n Q A : ℕ, 0 < n → Even n → 1 ≤ Q → K ≤ Q → Q ≤ A →
      ∀ u : ℝ, 0 < u → 2*u ≤ (n : ℝ) →
        -(ε*(n : ℝ)) ≤ (mediumModel n Q A u).re := by
  obtain ⟨K,hK⟩ := GoldbachGRHSignedModel.harmonic_suffix_floor (ε/2) (by positivity)
  refine ⟨K, ?_⟩
  intro n Q A hn he hQ hstart hQA u hu hun
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let w (q : ℕ) := GoldbachGRHKernel.mass n (realRadius n u q)
  have hpos (q : ℕ) (hq : Q ≤ q) : 0 < realRadius n u q := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hQ.trans hq
    unfold realRadius
    exact div_pos hu (mul_pos (by linarith) hnR)
  have hmono (q : ℕ) (hq : Q ≤ q) : w (q+1) ≤ w q := by
    apply GoldbachGRHKernel.mass_mono n (hpos (q+1) (by omega)).le
    have hqR : (0 : ℝ) < q := by exact_mod_cast hQ.trans hq
    unfold realRadius
    exact div_le_div_of_nonneg_left hu.le (mul_pos hqR hnR) (by
      push_cast
      nlinarith only [hnR])
  have hw (q : ℕ) (hq : Q ≤ q) : 0 ≤ w q :=
    GoldbachGRHKernel.mass_nonneg n (hpos q hq).le
  have hr : realRadius n u Q ≤ 1/2 := by
    have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    apply (div_le_iff₀ (by positivity : 0 < (Q : ℝ)*(n : ℝ))).2
    nlinarith only [hun, mul_le_mul_of_nonneg_right hQR hnR.le]
  have hwQ : w Q ≤ (n : ℝ)+1 :=
    sub_nonneg.mp (GoldbachGRHKernel.mass_loss n (hpos Q le_rfl) hr).1
  have hweight := BandTail.weighted_prefix_lower Q A
    (fun q => (GoldbachExplicitModeledMajor.coefficient q n).re) w
    (ε/2) hQA (by positivity) hw hmono (by
      intro i hi _
      have hh := hK Q hstart n i he hi
      refine hh.trans (le_of_eq (sum_congr rfl ?_))
      intro q hq
      exact (GoldbachGRHSignedModel.coefficient_re_eq n q
        ((Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1)).symm)
  rw [mediumModel_re hn hQ hu.le (by linarith)]
  change -(ε*(n : ℝ)) ≤ ∑ q ∈ Ioc Q A, _ * w q
  apply le_trans _ hweight
  apply neg_le_neg
  calc
    _ ≤ (ε/2)*((n : ℝ)+1) := mul_le_mul_of_nonneg_left hwQ (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hn1 hε.le]


private theorem narrow_le_log (n : ℕ) (hn : 2 ≤ n) :
    (GoldbachGRHBudget.narrow n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ (Nat.log 2 (n + 2)) ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hraw := Real.log_le_log (by positivity) hpow
  have hin : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    push_cast
    nlinarith only [hnR, sq_nonneg ((n : ℝ) - 2)]
  have hlog := Real.log_le_log (by positivity) hin
  rw [Real.log_pow] at hraw hlog
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl2
    (Nat.cast_nonneg (Nat.log 2 (n + 2)) : 0 ≤ (_ : ℝ))
  have hL : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    push_cast at hraw hlog
    linarith only [hraw, hlog, hm]
  unfold GoldbachGRHBudget.narrow
  push_cast
  calc
    _ ≤ (4 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
    _ = _ := by ring

private theorem eventual_model_params (K : ℕ) : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ 1 ≤ GoldbachGRHBudget.narrow n ∧ K ≤ GoldbachGRHBudget.narrow n ∧
    GoldbachGRHBudget.narrow n ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ∧
    0 < (GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ∧
    2 * ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ (n : ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry,
    GoldbachGRHConcreteFloor.eventually_narrow_ge K,
    GoldbachGRHBudget.eventually_log_pow_le 2 (1 / 5) (1 / 16) (by norm_num) (by norm_num)]
    with n hg hK hlog
  obtain ⟨hn, hQ, hQB, _, h24, _⟩ := hg
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hQA : GoldbachGRHBudget.narrow n ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ := by
    apply Nat.le_floor
    calc
      _ ≤ 16 * (Real.log (n : ℝ)) ^ 2 := narrow_le_log n hn
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by linarith
  have hQR : (1 : ℝ) ≤ GoldbachGRHBudget.narrow n := by exact_mod_cast hQ
  have hu : 0 < (GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hB1 : (1 : ℝ) ≤ GoldbachGRHBudget.cutoff n := by exact_mod_cast hQ.trans hQB
  have h6 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ 2 * (GoldbachGRHBudget.cutoff n : ℝ) := by
    have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 3 : ℝ))
    change (n : ℝ) ^ (1 / 3 : ℝ) < (GoldbachGRHBudget.cutoff n : ℝ) + 1 at hf
    exact (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)).trans
      (show (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (GoldbachGRHBudget.cutoff n : ℝ) by linarith)
  have h24R : (24 : ℝ) * (GoldbachGRHBudget.width n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24
  have hwidth_eq : (GoldbachGRHBudget.width n : ℝ) =
      256 * (GoldbachGRHBudget.cutoff n : ℝ) * (GoldbachGRHBudget.narrow n : ℝ) := by
    unfold GoldbachGRHBudget.width
    push_cast
    ring
  have h2u : 2 * ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ (n : ℝ) := by
    have hQ0 : 0 ≤ (GoldbachGRHBudget.narrow n : ℝ) := Nat.cast_nonneg _
    have hB0 : 0 ≤ (GoldbachGRHBudget.cutoff n : ℝ) := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left h6 hQ0, mul_nonneg hQ0 hB0, h24R, hwidth_eq]
  exact ⟨hn0, hQ, hK, hQA, hu, h2u⟩

end
end InnerFloorResearch
end

theorem Conjectures.Cuts.Task778fce5be2a36f2a59c31a5a : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x4 : ℕ → ℂ := fun (x4 : ℕ) => ∑ x5 ∈ Finset.Ioc (x2 x4) (x3 x4), ∑ x6 ∈ Finset.range (x5 + (1 : ℕ)) with x6.Coprime x5, ∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x8 : ℝ | |x8 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑(x2 x4) : ℝ) * (↑x4 : ℝ) ^ (1 / 6 : ℝ) / ((↑x5 : ℝ) * (↑x4 : ℝ))} ∩ Set.Ioc (0 : ℝ) (1 : ℝ)).indicator (fun (x8 : ℝ) => ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℂ) / (↑x5.totient : ℂ) * ∑ x9 ∈ Finset.range (x4 + (1 : ℕ)), x1 ((↑x9 : ℝ) * (x8 - (↑x6 : ℝ) / (↑x5 : ℝ)))) ^ (2 : ℕ) * x1 (-(↑x4 : ℝ) * x8)) x7; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℕ), ∀ (x8 : ℕ), x7 ≤ x8 → Even x8 → -(x5 * (↑x8 : ℝ)) ≤ (x4 x8).re) := by
  dsimp only
  intro ε hε
  obtain ⟨K, hK⟩ := InnerFloorResearch.realWidthModelFloor ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (InnerFloorResearch.eventual_model_params K)
  refine ⟨N, fun n hn he => ?_⟩
  obtain ⟨hn0, hQ, hKQ, hQA, hu, h2u⟩ := hN n hn
  have hfloor := hK n (GoldbachGRHBudget.narrow n) ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    hn0 he hQ hKQ hQA ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) hu h2u
  have heq :
      InnerFloorResearch.mediumModel n (GoldbachGRHBudget.narrow n) ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
        ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) =
      ∑ x5 ∈ Finset.Ioc (Nat.log 2 (n + 2) ^ 2) ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊,
        ∑ x6 ∈ Finset.range (x5 + 1) with x6.Coprime x5,
          ∫ x7 in (0 : ℝ)..(1 : ℝ),
            ({x8 : ℝ | |x8 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤
              (↑(Nat.log 2 (n + 2) ^ 2) : ℝ) * (↑n : ℝ) ^ (1 / 6 : ℝ) / ((↑x5 : ℝ) * (↑n : ℝ))} ∩
              Set.Ioc (0 : ℝ) (1 : ℝ)).indicator
            (fun x8 =>
              ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℂ) / (↑x5.totient : ℂ) *
                ∑ x9 ∈ Finset.range (n + 1),
                  Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * (x8 - (↑x6 : ℝ) / (↑x5 : ℝ)))) : ℂ) *
                    Complex.I)) ^ 2 *
              Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * x8)) : ℂ) * Complex.I)) x7 := by
    rw [InnerFloorResearch.mediumModel, InnerFloorResearch.sum_mediumIndices]
    refine Finset.sum_congr rfl fun x5 _ => Finset.sum_congr rfl fun x6 _ => ?_
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hmeas : MeasurableSet
        (InnerFloorResearch.arcCell n
          ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) (x5, x6)) :=
      InnerFloorResearch.measurable_arcCell n _ (x5, x6)
    change (∫ x7 in InnerFloorResearch.arcCell n
        ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) (x5, x6),
        GoldbachGRHModel.model n (x5, x6) x7 ^ 2 * GoldbachFourthMoment.phase (-(n : ℝ) * x7)) =
      ∫ x7 in Set.Ioc (0 : ℝ) 1,
        (InnerFloorResearch.arcCell n
          ((GoldbachGRHBudget.narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) (x5, x6)).indicator
        (fun x8 =>
          ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℂ) / (↑x5.totient : ℂ) *
            ∑ x9 ∈ Finset.range (n + 1),
              Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x9 : ℝ) * (x8 - (↑x6 : ℝ) / (↑x5 : ℝ)))) : ℂ) *
                Complex.I)) ^ 2 *
          Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * x8)) : ℂ) * Complex.I)) x7
    rw [MeasureTheory.setIntegral_indicator hmeas, Set.inter_eq_right.mpr Set.inter_subset_right]
    refine MeasureTheory.setIntegral_congr_fun hmeas fun x8 _ => ?_
    simp only [GoldbachGRHModel.model, GoldbachGRHKernel.kernel, GoldbachWindow.poly,
      GoldbachGRHArcs.center, GoldbachFourthMoment.phase, one_mul]
  simpa [heq] using hfloor
