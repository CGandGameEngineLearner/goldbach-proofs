import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.LocalRoots
-- SPDX-License-Identifier: Apache-2.0

/-! Realize the spectral eigenvectors by their Laplace parameters
and construct the associated Bessel expansions. -/

/-! ## Joint Graph -/

section
/-! Locating each joint eigenvector at its Laplace eigenvalue. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
open Erdos287.SpectralGap Erdos287.SpectralGap.FullBand Erdos287.KuznetsovRadial
open scoped ComplexConjugate

def laplace (χ : Operators → ℂ) : ℝ := operatorParameter (χ none).re

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma Joint.real (h : Joint u χ) (i : Operators) : ((χ i).re : ℂ) = χ i := by
  apply Complex.conj_eq_iff_re.mp
  have he : Module.End.HasEigenvector (jointOp i).toLinearMap (χ i) u :=
    ⟨Module.End.mem_eigenspace_iff.mpr (h.eigen i), h.nonzero⟩
  exact (joint_self i).isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector he)

lemma Joint.support (h : Joint u χ) :
    ∀ᵐ t : spectrum ℝ (surfaceResolvent (N:=1) one_pos)
      ∂scalarMeasure (surfaceResolvent one_pos) (surfaceResolvent_isSelfAdjoint one_pos) u,
      operatorParameter t.val = laplace χ := by
  have he : surfaceResolvent one_pos u = ((χ none).re : ℂ) • u := by
    rw [h.real]
    exact h.eigen none
  filter_upwards [resolvent_eigen_ae _ (surfaceResolvent_isSelfAdjoint one_pos) u _ he] with t ht
  rw [ht, laplace]

lemma Joint.point (h : Joint u χ) :
    surfaceSpectralProjection one_pos {laplace χ} (measurableSet_singleton _) u = u := by
  apply spectralProjection_eq_self_of_ae_mem
  exact h.support

lemma Joint.graph (h : Joint u χ) :
    (u, (laplace χ : ℂ) • u) ∈ (surfaceLaplacian (N:=1) one_pos).graph := by
  have t := surfaceSpectralProjection_singleton_graph one_pos (laplace χ) u
  rwa [h.point] at t

lemma Joint.positive (h : Joint u χ) : 0 < laplace χ := by
  have hd := LinearPMap.mem_domain_of_mem_graph h.graph
  have he := ((LinearPMap.image_iff hd).mpr h.graph).symm
  have hn := surfaceLaplacian_nonnegative one_pos ⟨u,hd⟩
  rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K] at hn
  have hn' : 0 ≤ laplace χ * ‖u‖^2 := by simpa [sq] using hn
  have a := nonneg_of_mul_nonneg_left hn' (sq_pos_of_pos (norm_pos_iff.mpr h.nonzero))
  refine a.lt_of_ne ?_
  intro hz
  have t := h.point
  rw [← hz] at t
  exact h.nonzero (t.symm.trans h.orthogonal)

lemma Joint.gap (h : Joint u χ) : 3/16 ≤ laplace χ :=
  Erdos287.ClassicalDI.Selberg.surface_eigengraph_selberg one_pos h.positive u h.nonzero h.graph

lemma Normalized.energy_le (h : Normalized T u χ) : laplace χ ≤ T := by
  by_contra a
  have b := projection_eigengraph one_pos h.positive.le u h.graph (Icc 0 T) measurableSet_Icc
  rw [ite_eq_right (fun t => a t.2)] at b
  exact h.nonzero (h.projected.symm.trans b)

lemma Normalized.band_eigen (h : Normalized T u χ) :
    bandLaplacian one_pos T u = (laplace χ : ℂ) • u := by
  have t := surface_band_graph one_pos T u
  change (band T u,bandLaplacian one_pos T u) ∈ _ at t
  rw [h.projected] at t
  have hd := LinearPMap.mem_domain_of_mem_graph t
  exact ((LinearPMap.image_iff hd).mpr t).trans ((LinearPMap.image_iff hd).mpr h.graph).symm

end UniformDivisor.Spectral
end
end

/-! ## Joint Radial -/

section
/-! Scalar Whittaker expansion of the Fourier coefficients in the principal
and the complementary range, using the operator factorization in Erdos287. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
open Erdos287.SpectralGap.FullBand Erdos287.KuznetsovRadial
open scoped ComplexConjugate

lemma spectral_value {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (v : H) (f : BoundedBorelFunction (spectrum ℝ R))
    (b : ℝ) (he : ∀ᵐ t ∂scalarMeasure R hR v, f t = b) :
    boundedBorelCalculus R hR f v = (b:ℂ) • v := by
  let g : BoundedBorelFunction (spectrum ℝ R) := .ofContinuous (ContinuousMap.const _ b)
  have h : boundedBorelCalculus R hR f v = boundedBorelCalculus R hR g v := by
    change cyclicIsometry R hR v ((f.memLp _).toLp f) = cyclicIsometry R hR v ((g.memLp _).toLp g)
    congr 1
    apply Lp.ext
    filter_upwards [(f.memLp (scalarMeasure R hR v)).coeFn_toLp,
      (g.memLp (scalarMeasure R hR v)).coeFn_toLp,he] with t hf hg ht
    rw [hf,hg,ht]
    rfl
  rw [h,boundedBorelCalculus_const _ _ _ b (fun _ => rfl)]
  rfl

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma Joint.borel (h : Joint u χ) (f : BoundedBorelFunction ℝ) :
    surfaceBorelCalculus one_pos f u = (f (laplace χ):ℂ) • u := by
  unfold surfaceBorelCalculus realBoundedBorelCalculus
  apply spectral_value
  filter_upwards [h.support] with t ht
  exact congrArg f ht

def raw (T : ℝ) (u : Surface) (n : ℤ) := inner ℂ (coeff T n) u

lemma raw_zero (T : ℝ) (u : Surface) : raw T u 0 = 0 := by simp [raw,coeff]

lemma Joint.seen_eq (h : Joint u χ) (T : ℝ) (n : ℕ) :
    seen T u n = (rootRho zero_le_one (laplace χ) : ℂ) * raw T u n := by
  let G := surfaceBorelCalculus (N:=1) one_pos (rootRho zero_le_one)
  have s : IsSelfAdjoint G := boundedBorelCalculus_isSelfAdjoint _ _ _
  change inner ℂ (G (coeff T n)) u = _
  have e : inner ℂ (G (coeff T n)) u = inner ℂ (coeff T n) (G u) := s.isSymmetric _ _
  rw [e]
  unfold G
  rw [h.borel,inner_smul_right,raw]

theorem Normalized.raw_first (h : Normalized T u χ) : raw T u 1 ≠ 0 := by
  have e := (h.toJoint.seen_eq T 1).symm.trans h.first_value
  exact right_ne_zero_of_mul (e.trans_ne one_ne_zero)

theorem Normalized.raw_pos (h : Normalized T u χ) (n : ℕ) :
    raw T u n = seen T u n * raw T u 1 := by
  rw [h.toJoint.seen_eq, mul_right_comm]
  have a : (rootRho zero_le_one (laplace χ) : ℂ) * raw T u 1 = 1 :=
    (h.toJoint.seen_eq T 1).symm.trans h.first_value
  rw [a,one_mul]

def radial (r : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  (√y:ℂ)*BesselTransform.K (spectralOrder r) (bandFourierFrequency n*y)

lemma Normalized.physical (h : Normalized T u χ) {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    physicalKOperator (bandLaplacian one_pos T) (bandLaplacian_isSelfAdjoint one_pos T)
      (bandFourierFrequency n) y u = radial (laplace χ) n y • u := by
  unfold physicalKOperator
  rw [← boundedBorelCalculus_continuous]
  have e : radial (laplace χ) n y =
      ((√y * (BesselTransform.K (spectralOrder (laplace χ)) (bandFourierFrequency n*y)).re:ℝ):ℂ) :=
    by rw [Complex.ofReal_mul,K_spectralOrder_real,radial]
  rw [e]
  apply spectral_value
  filter_upwards [resolvent_eigen_ae _ (bandLaplacian_isSelfAdjoint one_pos T) u _ h.band_eigen]
      with t ht
  change whittakerProfile _ _ _ t = _
  rw [whittakerProfile_apply _ (bandFourierFrequency_pos hn) hy,
    show operatorCoordinate _ t = laplace χ from ht]

theorem Normalized.band_whittaker (h : Normalized T u χ) {n : ℤ} (hn : n ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    bandFourier one_pos T n u y = raw T u n * radial (laplace χ) n y := by
  let K := physicalKOperator (bandLaplacian (N:=1) one_pos T) (bandLaplacian_isSelfAdjoint one_pos T)
      (bandFourierFrequency n) y
  have s : IsSelfAdjoint K := real_cfcHom_isSelfAdjoint _ _ _
  have r : K u = radial (laplace χ) n y • u := h.physical hn hy
  have v : inner ℂ (K (coeff T n)) u = inner ℂ (coeff T n) (K u) := s.isSymmetric _ _
  have a : bandRadialVector one_pos T n y = K (coeff T n) := by
    rw [coeff,dite_eq_left hn]
    exact (bandRadialVector_K_factorization one_pos T n hn hy).1
  rw [← bandRadialVector_inner _ _ _ hy,a,v,r,inner_smul_right,mul_comm,raw]

theorem Normalized.whittaker (h : Normalized T u χ) {n : ℤ} (hn : n ≠ 0) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y =
      raw T u n * radial (laplace χ) n y := by
  have a := bandFourier_rep one_pos T n u
  filter_upwards [a] with y hy
  intro p
  have b := hy p
  rw [show surfaceSpectralProjection one_pos (Icc 0 T) measurableSet_Icc u = u from h.projected,
    h.band_whittaker hn p] at b
  exact b

end UniformDivisor.Spectral
end
end

/-! ## Complex Kernel -/

section
/-! Extend the real-order smooth Fourier reconstruction to arbitrary complex
orders by a multiplier of norm at most one. This uses the kernel envelopes
from Erdos287.TauCetiPort.Smooth in BlueKloostermanModulationV2, Pack24. -/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.TauCetiPort.Smooth
open scoped ContDiff Topology

def orderRatio (ν : ℂ) (v : ℝ) : ℂ :=
  Complex.cosh (ν*v) / (Real.cosh (ν.re * v) : ℂ)

lemma orderRatio_continuous (ν : ℂ) : Continuous (orderRatio ν) := by
  have a : Continuous (fun v : ℝ => Complex.cosh (ν*v)) := by fun_prop
  have b : Continuous (fun v : ℝ => (Real.cosh (ν.re*v) : ℂ)) := by fun_prop
  exact a.div b (fun v => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

lemma orderRatio_bound (ν : ℂ) (v : ℝ) : ‖orderRatio ν v‖ ≤ 1 := by
  rw [orderRatio,norm_div,Complex.norm_of_nonneg (Real.cosh_pos _).le,div_le_iff₀ (Real.cosh_pos _),
    one_mul]
  simpa using BesselTransform.norm_cosh_le_real_cosh (ν*v)

def kSource (a : ℤ → ℂ) (ν : ℂ) (p : ℤ × ℝ) (z : ℂ) : ℂ :=
  orderRatio ν p.2 • fourierKernelIntegrand a ν.re p z

def synthesis (a : ℤ → ℂ) (ν : ℂ) (z : ℂ) : ℂ :=
  ∫ p, kSource a ν p z ∂kernelProductMeasure

lemma kSource_smooth (a : ℤ → ℂ) (ν : ℂ) (p : ℤ × ℝ) : ContDiff ℝ ∞ (kSource a ν p) :=
  (fourierKernelIntegrand_contDiff a ν.re p).const_smul _

lemma kSource_jet (a : ℤ → ℂ) (ν : ℂ) (p : ℤ × ℝ) (z : ℂ) (k : ℕ) :
    iteratedFDeriv ℝ k (kSource a ν p) z =
    orderRatio ν p.2 • iteratedFDeriv ℝ k (fourierKernelIntegrand a ν.re p) z :=
  iteratedFDeriv_const_smul_apply'
    ((fourierKernelIntegrand_contDiff a ν.re p).contDiffAt.of_le (by exact_mod_cast le_top))

lemma kSource_jet_continuous (a : ℤ → ℂ) (ν : ℂ) (k : ℕ) (z : ℂ) :
    Continuous (fun p => iteratedFDeriv ℝ k (kSource a ν p) z) := by
  simp_rw [kSource_jet]
  exact ((orderRatio_continuous ν).comp continuous_snd).smul
    (fourierKernelIntegrand_jet_continuous a ν.re k z)

lemma kSource_jet_bound {a : ℤ → ℂ} {C b : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hz : a 0 = 0)
    (ν : ℂ) (hb : 0 < b) (k : ℕ) {p : ℤ × ℝ} (hp : 0 ≤ p.2) {z : ℂ}
    (h : b ≤ z.im) :
    ‖iteratedFDeriv ℝ k (kSource a ν p) z‖ ≤ kernelJetEnvelope C ν.re b k p := by
  rw [kSource_jet,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (orderRatio_bound ν p.2)).trans
    (fourierKernelIntegrand_jet_le hC ha hz hb k hp h)

theorem synthesis_smooth {a : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hz : a 0 = 0)
    (ν : ℂ) {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (synthesis a ν) {z : ℂ | b < z.im} := by
  apply contDiffOn_integral_of_dominated (bound := kernelJetEnvelope C ν.re b)
    (isOpen_lt continuous_const Complex.continuous_im) (kSource_smooth a ν)
    (fun k z => (kSource_jet_continuous a ν k z).aestronglyMeasurable)
    (kernelJetEnvelope_integrable C ν.re hb)
  intro k
  filter_upwards [ae_kernelParameter_nonneg] with p hp z he
  exact kSource_jet_bound hC ha hz ν hb k hp he.le

lemma kSource_integrable {a : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hz : a 0 = 0)
    (ν : ℂ) {z : ℂ} (hy : 0 < z.im) :
    Integrable (fun p => kSource a ν p z) kernelProductMeasure := by
  have e : Continuous (fun p : ℤ × ℝ => fourierKernelIntegrand a ν.re p z) := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    exact (fourierKernelIntegrand_joint_contDiff a ν.re n).continuous.comp (f:=fun v : ℝ => (v,z))
      (continuous_id.prodMk continuous_const)
  apply (kernelJetEnvelope_integrable C ν.re hy 0).mono'
  · exact (((orderRatio_continuous ν).comp continuous_snd).smul e).aestronglyMeasurable
  filter_upwards [ae_kernelParameter_nonneg] with p hp
  simpa only [norm_iteratedFDeriv_zero] using kSource_jet_bound hC ha hz ν hy 0 hp le_rfl

lemma kSource_apply (a : ℤ → ℂ) (ν : ℂ) (z : ℂ) (n : ℤ) (v : ℝ) :
    kSource a ν (n,v) z = (a n * phase n z.re) *
      BesselTransform.kIntegrand ν (2*Real.pi*(n.natAbs:ℝ)*z.im) v := by
  simp only [kSource,orderRatio,fourierKernelIntegrand_eq,smul_eq_mul,BesselTransform.kIntegrand,
    SpectralKernel.integrand,Complex.ofReal_mul]
  have e : (Real.cosh (ν.re*v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  field_simp

lemma kSource_term (a : ℤ → ℂ) (ν : ℂ) (z : ℂ) (n : ℤ) :
    (∫ v in Ici (0:ℝ), kSource a ν (n,v) z) =
      a n * BesselTransform.K ν (2 * Real.pi * (n.natAbs:ℝ) * z.im) * phase n z.re := by
  simp_rw [kSource_apply]
  rw [integral_const_mul,BesselTransform.K]
  ring

lemma synthesis_eq {a : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hz : a 0 = 0)
    (ν : ℂ) {z : ℂ} (hy : 0 < z.im) :
    synthesis a ν z = ∑' n : ℤ, a n * BesselTransform.K ν (2*Real.pi*(n.natAbs:ℝ)*z.im) *
      phase n z.re := by
  have hi := kSource_integrable hC ha hz ν hy
  rw [synthesis, integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp only [count_real_singleton,one_smul,kSource_term]

lemma synthesis_summable {a : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hz : a 0 = 0)
    (ν : ℂ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => ‖a n * BesselTransform.K ν (2*Real.pi*(n.natAbs:ℝ)*y)‖) := by
  have hi := (kSource_integrable hC ha hz ν (z:=(⟨0,y⟩:ℂ)) hy).integral_prod_left
  rw [integrable_count_iff] at hi
  simpa only [kSource_term,phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using hi

end UniformDivisor.Spectral
end
end

/-! ## Joint Signs -/

section
/-! Both signs satisfy the same Hecke recursion on a simultaneous eigenvector. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
open Erdos287.KuznetsovRadial Erdos287.SpectralGap Erdos287.SpectralGap.Hecke
open Erdos287.MaassPoincare.Conjugation
open scoped ComplexConjugate

lemma lift_conjugate {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (conjugate u) =ᵐ[volume] fun z => conj (surfaceL2Lift u z) := by
  have e : surfaceL2MeasurableRep (conjugate u) =ᵐ[quotientArea N]
      fun t => conj (surfaceL2MeasurableRep u t) := by
    filter_upwards [surfaceL2MeasurableRep_ae (conjugate u),surfaceL2MeasurableRep_ae u,
      conjugate_ae u] with t ht hu hv
    exact ht.symm.trans (hv.trans (congrArg _ hu))
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae e] with z hz
  exact hz

lemma conjugate_real_scale {a : ℂ} (h : conj a = a) {u v : Surface} (e : v = conjugate u) :
    a • v = conjugate (a • u) := by
  rw [conjugate_smul,h,e]

set_option maxHeartbeats 1350000 in
lemma prime_conjugate {p : ℕ} (hp : p.Prime) (u : Surface) :
    primeOp hp (conjugate u) = conjugate (primeOp hp u) := by
  let L := levelPullback (dvd_mul_right 1 p) (Nat.mul_pos one_pos hp.pos)
  let D := dilationPullback (N:=1) one_pos hp.pos
  have a (v : Surface) : L (conjugate v) = conjugate (L v) := by
    apply surfaceL2Lift_injective_ae
    have ht (w : Surface) : surfaceL2Lift (L w) =ᵐ[volume] surfaceL2Lift w :=
      surfaceL2Lift_levelPullback_ae _ _ _
    filter_upwards [ht (conjugate v),lift_conjugate (L v),ht v,lift_conjugate v] with z x y t b
    rw [x,y,t,b]
  have b : D (conjugate u) = conjugate (D u) := by
    apply surfaceL2Lift_injective_ae
    have ht (w : Surface) : surfaceL2Lift (D w) =ᵐ[volume]
        fun z => surfaceL2Lift w (widthDilation hp.pos • z) :=
      surfaceL2Lift_dilationPullback_ae _ _ _
    filter_upwards [ht (conjugate u),lift_conjugate (D u),ht u,
      (widthDilation_measurePreserving hp.pos).quasiMeasurePreserving.ae (lift_conjugate u)]
        with z x y t r
    exact x.trans (r.trans ((congrArg _ t).symm.trans y.symm))
  have c : L.adjoint (D (conjugate u)) = conjugate (L.adjoint (D u)) := by
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,conjugate_inner_left,
      ContinuousLinearMap.adjoint_inner_left,b,conjugate_inner_left,a]
  change (√(p:ℝ) : ℂ)⁻¹ • L.adjoint (D (conjugate u)) =
    conjugate ((√(p:ℝ) : ℂ)⁻¹ • L.adjoint (D u))
  have e : conj ((√(p:ℝ) : ℂ)⁻¹) = ((√(p:ℝ) : ℂ)⁻¹) := by rw [map_inv₀,Complex.conj_ofReal]
  exact conjugate_real_scale e c

lemma coeff_minus (T : ℝ) (n : ℤ) : coeff T (-n) = conjugate (coeff T n) := by
  by_cases h : n = 0
  · simp [h,coeff]
  rw [coeff,coeff,dite_eq_left h,dite_eq_left (neg_ne_zero.mpr h)]
  exact bandRadialCoefficient_conjugate one_pos T n h

lemma prime_neg_coeff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (T : ℝ) :
    primeOp hp (coeff T (-(n:ℤ))) =
      (if p ∣ n then coeff T (-(↑(n/p:ℕ):ℤ)) else 0) + coeff T (-(↑(p*n:ℕ):ℤ)) := by
  rw [coeff_minus,prime_conjugate,prime_coeff hp hn,conjugate_add,coeff_minus,coeff_minus]
  split <;> simp

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma Joint.raw_neg_rec (h : Joint u χ) (T : ℝ) {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    raw T u (-(↑(p*n:ℕ):ℤ)) = χ (some ⟨p,hp⟩)*raw T u (-(n:ℤ)) -
      if p ∣ n then raw T u (-(↑(n/p:ℕ):ℤ)) else 0 := by
  have e := (primeOp_self hp).isSymmetric (coeff T (-(n:ℤ))) u
  change inner ℂ (primeOp hp (coeff T (-(n:ℤ)))) u =
    inner ℂ (coeff T (-(n:ℤ))) (jointOp (some ⟨p,hp⟩) u) at e
  rw [h.eigen,inner_smul_right,prime_neg_coeff hp hn,inner_add_left] at e
  rw [eq_sub_iff_add_eq,add_comm]
  unfold raw
  split <;> simp_all only [ite_true,ite_false,inner_zero_left]

theorem Normalized.raw_neg (h : Normalized T u χ) (n : ℕ) :
    raw T u (-(n:ℤ)) = seen T u n * raw T u (-1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [seen_zero,raw_zero]
    by_cases he : n = 1
    · simp [he,h.first_value]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd he
    have t : n / p < n := Nat.div_lt_self hn hp.one_lt
    have f : n = p*(n/p) := (Nat.mul_div_cancel' d).symm
    have hn' : 0 < n/p := pos_quotient hn d
    conv_lhs => arg 3; rw [f]
    conv_rhs => lhs; rw [f]
    rw [h.raw_neg_rec T hp hn',h.recurrence T hp,ih _ t,ih _ ((Nat.div_le_self _ p).trans_lt t)]
    split <;> ring

end UniformDivisor.Spectral
end
end

/-! ## Scalar Coefficients -/

section
/-! The coefficient sequence is real, has linear growth with a vector-dependent
constant and has an explicit absolute quadratic bound. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Erdos287
open scoped ComplexConjugate
variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma Normalized.seen_real (h : Normalized T u χ) (n : ℕ) :
    conj (seen T u n) = seen T u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [seen_zero]
    by_cases e : n = 1
    · simp [e,h.first_value]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    have t : n / p < n := Nat.div_lt_self hn hp.one_lt
    have f : n = p*(n/p) := (Nat.mul_div_cancel' d).symm
    have a := Complex.conj_eq_iff_re.mpr (h.real (some ⟨p,hp⟩))
    rw [f,h.recurrence T hp,map_sub,map_mul,a,ih _ t]
    split
    · rw [ih _ ((Nat.div_le_self _ p).trans_lt t)]
    · rw [map_zero]

lemma Normalized.prime_bound (h : Normalized T u χ) (p : Nat.Primes) :
    ‖χ (some p)‖ + 1 ≤ (p.val:ℝ)^2 := by
  have a : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have b : (1:ℝ) ≤ p.val := by linarith
  have c := Real.one_le_rpow b (by norm_num : (0:ℝ) ≤ 1/4)
  have d := Real.rpow_le_rpow_of_exponent_le b (by norm_num : (1/4:ℝ) ≤ 1)
  rw [Real.rpow_one] at d
  have e := (roots_quarter h p).radius (zero_lt_one.trans_le c)
  nlinarith [inv_le_one_of_one_le₀ c]

lemma Normalized.seen_square (h : Normalized T u χ) (n : ℕ) :
    ‖seen T u n‖ ≤ (n:ℝ)^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [seen_zero]
    by_cases e : n = 1
    · simp [e,h.first_value]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    have t : n / p < n := Nat.div_lt_self hn hp.one_lt
    have f : n = p*(n/p) := (Nat.mul_div_cancel' d).symm
    have a : ‖(if p ∣ n/p then seen T u (n/p/p) else (0:ℂ))‖ ≤ (↑(n/p:ℕ):ℝ)^2 := by
      split
      · exact (ih _ ((Nat.div_le_self _ p).trans_lt t)).trans
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.div_le_self (n/p) p) _)
      · rw [norm_zero]; positivity
    rw [f,h.recurrence T hp,Nat.cast_mul,mul_pow]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih _ t) (norm_nonneg _)) a).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (h.prime_bound ⟨p,hp⟩) (by positivity)

lemma seen_linear (T : ℝ) (u : Surface) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖seen T u n‖ ≤ C*(1+(n:ℝ)) := by
  obtain ⟨C,hC,c⟩ := bandGrowth_quarter.sequence T u (1/2) (by norm_num) le_rfl
  refine ⟨C,hC,fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [seen_zero,norm_zero];positivity
  refine (c n hn).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have e := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
    (show (1/4+1/2/2:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at e
  linarith

lemma Normalized.raw_linear (h : Normalized T u χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖raw T u n‖ ≤ C*(1+(n.natAbs:ℝ)) := by
  obtain ⟨C,hC,c⟩ := seen_linear T u
  refine ⟨C*max ‖raw T u 1‖ ‖raw T u (-1)‖,by positivity,fun n => ?_⟩
  rcases le_total 0 n with a|a
  · have f := h.raw_pos n.natAbs
    rw [Int.natCast_natAbs,abs_of_nonneg a] at f
    rw [f,norm_mul,mul_right_comm C]
    exact mul_le_mul (c _) (le_max_left ..) (norm_nonneg _) (by positivity)
  · have f := h.raw_neg n.natAbs
    rw [Int.natCast_natAbs,abs_of_nonpos a,neg_neg] at f
    rw [f,norm_mul,mul_right_comm C]
    exact mul_le_mul (c _) (le_max_right ..) (norm_nonneg _) (by positivity)

end UniformDivisor.Spectral
end
end
