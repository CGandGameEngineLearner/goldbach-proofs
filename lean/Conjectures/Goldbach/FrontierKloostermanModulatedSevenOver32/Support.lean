import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Base

/- The trace comparison below adapts TraceLower and RadialExclusion by
   Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef),
   via the community BlueKloostermanModulationV2.Pack55, under Apache-2.0.
   We use the whole open exceptional interval and a logarithmic diagonal bound. -/

namespace WattDS
noncomputable section

open MeasureTheory Set Filter Erdos287
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.SpectralResolution
open Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.ClassicalDI.Selberg
open Erdos287.MaassPoincare.Conjugation
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1600000

private lemma atom_quadratic_lower {N : ℕ} (hN : 0 < N) {U Y lam c r : ℝ}
    (hU : 1/4 ≤ U) (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) (hlam : lam∈Ioo (0 : ℝ) (1/4))
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re)
    (hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re) :
    c*Y^(2*r)*(surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))).real {lam} ≤
      -(sameSignOrdinaryMaassBandPairing hN U (sourceLogTest Y hY) n n hn hn).re +
        Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) := by
  let g := sourceLogTest Y hY
  let z := bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')
  let μ := surfaceSpectralMeasure hN z
  let F : ℝ → ℝ := fun e => -(sameSignPositiveMultiplier g e).re
  have hi : Integrable F μ :=
    (bandRadialCoefficient_nAtive_integrable hN (by linarith) g hY _ (by exact_mod_cast hn.ne')).re.neg
  have hexc := source_exceptional_nonnegative_of_packet hN z hY hpacket
  have hsub : ({lam} : Set ℝ) ⊆ Ioo 0 (1/4) := by
    intro e he
    rw [mem_singleton_iff.mp he]
    exact hlam
  have hAtom : c*Y^(2*r)*μ.real {lam} ≤ ∫ e in Ioo (0 : ℝ) (1/4), F e ∂μ := by
    calc
      _ ≤ F lam*μ.real {lam} := mul_le_mul_of_nonneg_right hlower measureReal_nonneg
      _ = ∫ e in ({lam} : Set ℝ), F e ∂μ := by
        rw [integral_singleton]
        simp only [Measure.real,smul_eq_mul]
        ring
      _ ≤ _ := setIntegral_mono_set hi.integrableOn hexc (Filter.Eventually.of_forall (fun _ he => hsub he))
  have hpartition : (∫ e, F e ∂μ) =
      (∫ e in Ioo (0 : ℝ) (1/4), F e ∂μ)+(∫ e in Icc (1/4 : ℝ) U, F e ∂μ) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) (1/4)) (Icc (1/4 : ℝ) U) := by
      apply disjoint_left.mpr
      intro e he hR
      exact (not_le_of_gt he.2) hR.1
    have hunion : Ioo (0 : ℝ) (1/4) ∪ Icc (1/4 : ℝ) U = Ioc 0 U := by
      ext e
      constructor
      · rintro (he|he)
        · exact ⟨he.1,he.2.le.trans hU⟩
        · exact ⟨by linarith [he.1],he.2⟩
      · intro he
        by_cases h : e < 1/4
        · exact Or.inl ⟨he.1,h⟩
        · exact Or.inr ⟨le_of_not_gt h,he.2⟩
    rw [← setIntegral_union hdisj measurableSet_Icc hi.integrableOn hi.integrableOn,hunion]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [radial_positive_support hN U (n : ℤ) (by exact_mod_cast hn.ne')] with e he
    exact (indicator_of_mem he F).symm
  have hR := nAtive_regular_integral_abs_bound hN (U:=U) (by linarith) g hY hn
  have hR' : -(∫ e in Icc (1/4 : ℝ) U, F e ∂μ) ≤
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N) := by
    rw [show (∫ e in Icc (1/4 : ℝ) U, F e ∂μ) =
      -(∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re ∂μ) from integral_neg _]
    have h := le_abs_self (∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re ∂μ)
    simpa only [neg_neg] using h.trans hR
  rw [sameSignOrdinaryMaassBandPairing_re]
  have htotal : -(∫ e, (sameSignPositiveMultiplier g e).re ∂μ) = ∫ e, F e ∂μ := (integral_neg _).symm
  change c*Y^(2*r)*μ.real {lam} ≤ -(∫ e, (sameSignPositiveMultiplier g e).re ∂μ)+_
  rw [htotal,hpartition]
  linarith

private lemma atom_geometric_lower {N : ℕ} [NeZero N] (hN : 0 < N)
    {Y lam c r : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) (hlam : lam∈Ioo (0 : ℝ) (1/4))
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re)
    (hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re) :
    c*Y^(2*r)*(surfaceSpectralMeasure hN (bandRadialCoefficient hN (1/4) n (by exact_mod_cast hn.ne'))).real {lam} ≤
      ‖ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(n : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (sourceLogTest Y hY).physical‖ +
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) +
        400*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) := by
  let g := sourceLogTest Y hY
  let R := Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N)
  let H := 400*derivativeBudget g*(1+(n : ℝ)/N)
  let G := ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(n : ℤ)) N
    (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical
  have ht := (nAtive_sameSign_ordinary_trace hN hn hn g hY)
  have hlim : Tendsto (fun j : ℕ =>
      (neumannHolomorphicSpectrum g N n n-sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n n hn hn).re+R+H)
      atTop (𝓝 (G.re+R+H)) :=
    (((Complex.continuous_re.tendsto _).comp ht).add_const R).add_const H
  have hlimBound : c*Y^(2*r)*(surfaceSpectralMeasure hN
      (bandRadialCoefficient hN (1/4) n (by exact_mod_cast hn.ne'))).real {lam} ≤ G.re+R+H := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ha := atom_quadratic_lower hN (by linarith : (1/4 : ℝ) ≤ j) hY hn hlam hpacket hlower
    rw [radial_atom_mass_nested hN (by linarith : (1/4 : ℝ) ≤ j)
      ⟨hlam.1.le,hlam.2.le⟩ (n : ℤ) (by exact_mod_cast hn.ne')] at ha
    have hH := (neg_le_abs (neumannHolomorphicSpectrum g N n n).re).trans
      ((Complex.abs_re_le_norm _).trans (nAtive_holomorphic_abs_bound g hn))
    simp only [Complex.sub_re]
    change _ ≤ -(sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n n hn hn).re+R at ha
    change -(neumannHolomorphicSpectrum g N n n).re ≤ H at hH
    linarith
  exact hlimBound.trans (by have h := Complex.re_le_norm G; linarith)

/-- A fixed exceptional atom would grow like a strictly positive power of the
    test scale. The diagonal estimate and the regular spectrum grow logarithmically. -/
private lemma positive_atom_zero (h : DiagonalBound) {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) (1/4)) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN (1/4) n (by exact_mod_cast hn.ne')) = 0 := by
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [surfaceSpectralProjection_norm_sq]
  let w := (surfaceSpectralMeasure hN
    (bandRadialCoefficient hN (1/4) n (by exact_mod_cast hn.ne'))).real {lam}
  apply le_antisymm _ measureReal_nonneg
  by_contra hw
  have hwpos : 0 < w := lt_of_not_ge hw
  let r := Real.sqrt (1/4 - lam)
  have hd : 0 < 1/4 - lam := sub_pos.mpr hlam.2
  have hrpos : 0 < r := Real.sqrt_pos.mpr hd
  have hrsq : r ^ 2 = 1/4 - lam := Real.sq_sqrt hd.le
  have hrhalf : r < 1/2 := by nlinarith [hlam.1]
  obtain ⟨c,hc,hcY⟩ := ClassicalDI.Bessel.eventually_source_transform_lower hrpos hrhalf
  obtain ⟨C,_,hC⟩ := h hN hn
  let D := (Real.exp 301200+400)*10000000000000*(1+(n : ℝ)/N)
  have hgrowth : ∀ᶠ Y : ℝ in atTop,
      (c*w)*Y^(2*r) ≤ 0*Y^(0 : ℝ)+(C+D)*(1+Real.log (2*Y)) := by
    filter_upwards [hcY,eventually_badPacket_multiplier_nonnegative hN,
      eventually_ge_atTop (1 : ℝ)] with Y hl hp hY
    have hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re := by
      rw [sameSignPositiveMultiplier,ite_eq_right (not_le_of_gt hlam.2)]
      exact hl hY
    have hs := atom_geometric_lower hN hY hn hlam (hp hY) hlower
    have he := source_error_budget (n:=n) hN hY
    change c*Y^(2*r)*w ≤ _ at hs
    rw [add_assoc] at hs
    rw [zero_mul,zero_add,add_mul,mul_right_comm c w]
    exact hs.trans (add_le_add (hC Y hY) he)
  have hr : 0 < 2*r := by positivity
  exact power_log_contradiction hr hr (mul_pos hc hwpos) hgrowth

private lemma positive_integer_atom_zero (h : DiagonalBound) {N : ℕ} [NeZero N]
    (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : 0 < n) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) (1/4)) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN T n hn.ne') = 0 := by
  lift n to ℕ using hn.le
  have hz := positive_atom_zero h hN (n := n) (by exact_mod_cast hn) hlam
  rcases le_total (1/4 : ℝ) T with ht | ht
  · rw [radial_atom_nested hN ht ⟨hlam.1.le,hlam.2.le⟩ (n : ℤ) hn.ne']
    exact hz
  · rw [← bandRadialCoefficient_nested hN ht (n : ℤ) hn.ne',
      surface_projection_commute hN {lam} (Icc 0 T) (measurableSet_singleton lam) measurableSet_Icc,
      hz,map_zero]

private lemma radial_atom_zero (h : DiagonalBound) {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) (1/4)) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN T n hn) = 0 := by
  let : NeZero N := ⟨hN.ne'⟩
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hconj : bandRadialCoefficient hN T n hn =
        conjugate (bandRadialCoefficient hN T (-n) (neg_ne_zero.mpr hn)) := by
      simpa only [neg_neg] using bandRadialCoefficient_conjugate hN T (-n) (neg_ne_zero.mpr hn)
    rw [hconj,surfaceSpectralProjection_conjugate,
      positive_integer_atom_zero h hN T (-n) (neg_pos.mpr hneg) hlam]
    exact conjugate_zero
  · exact positive_integer_atom_zero h hN T n hpos hlam

/-- Compactness is used only below each rational cutoff strictly less than
    one quarter. The endpoint itself stays in the allowed spectrum. -/
theorem band_support (h : DiagonalBound) {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0), e ∈ Icc (1/4) T := by
  let z := bandCoefficientVector hN T I a hn0
  let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1/4}
  have hbad : ∀ᵐ e ∂surfaceSpectralMeasure hN z, ∀ q : Q, e ∉ Ioo 0 (q.val : ℝ) := by
    apply ae_all_iff.mpr
    intro q
    have hp : surfaceSpectralProjection hN (Ioo 0 (q.val : ℝ)) measurableSet_Ioo z = 0 := by
      apply projection_zero_of_atoms hN q.property.1 q.property.2 _ measurableSet_Ioo
        (fun _ he => ⟨he.1.le,he.2.le⟩)
      intro lam hlam
      simp only [z,bandCoefficientVector,map_sum,map_smul]
      apply Finset.sum_eq_zero
      intro n _
      rw [radial_atom_zero h hN T n (hn0 n n.property) ⟨hlam.1,hlam.2.trans q.property.2⟩,smul_zero]
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using
      surfaceMeasure_null_of_projection_zero hN z _ measurableSet_Ioo hp
  filter_upwards [bandCoefficientVector_surface_selberg_support hN T I a hn0,hbad] with e he heq
  refine ⟨le_of_not_gt (fun hlt => ?_),he.2⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  have hepos : 0 < e := by linarith [he.1]
  exact heq ⟨q,(hepos.trans hq).le,hq'⟩ ⟨hepos,hq⟩

end
end WattDS
