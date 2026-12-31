import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.SignedTrace
-- SPDX-License-Identifier: Apache-2.0

/-! The low-frequency weights, their sampling bounds and the density
in the zero frequency. -/

/-! ## Low Window -/

section
/-!
Normalized low-frequency windows. The active range of the modulus is
[1/2,3/2] in units of A. The phase is linear in the physical argument
after the two frequency variables have been fixed. The support argument
uses part 054 of DeshouillersIwaniec1982AdditiveDivisor2over3
(Goldbach-Proofs contributors, Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set Filter HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Signed DiAdditiveResearch.Stationary DiAdditiveResearch.Arithmetic
open scoped Topology ContDiff

def invRatio (x y z : ℝ) := z / (2*Real.sqrt (boundedCoordinate x*boundedCoordinate y))

def lowCore (L x y z : ℝ) :=
  ((coordinateGate x*coordinateGate y:ℝ):ℂ) *
    spectralModulusWindow w0 L (boundedCoordinate x) (boundedCoordinate y) z *
    (invRatio x y z:ℂ)

def lowWindowTest (L U V x y z : ℝ) :=
  lowCore L x y z * eC ((U*boundedCoordinate x + V*boundedCoordinate y)*invRatio x y z)

theorem coord_pos (x : ℝ) : 0 < boundedCoordinate x := by
  linarith [(boundedCoordinate_range x).1]

theorem lowCore_support (L x y z : ℝ) (hz : z ∉ Icc (1:ℝ) 8) :
    lowCore L x y z = 0 := by
  have a := boundedCoordinate_range x
  have b := boundedCoordinate_range y
  let u := boundedCoordinate x
  let v := boundedCoordinate y
  have u0 : 0 ≤ u := (coord_pos _).le
  have v0 : 0 ≤ v := (coord_pos _).le
  have low : 7/8 ≤ Real.sqrt (u*v) := Real.le_sqrt_of_sq_le (by
    nlinarith only [mul_le_mul a.1 b.1 (by norm_num : (0:ℝ) ≤ 7/8) u0])
  have high : Real.sqrt (u*v) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by
    nlinarith only [mul_le_mul a.2 b.2 v0 (by norm_num : (0:ℝ) ≤ 2)]⟩
  have ho : modulusRatio u v z ∉ Ioo (1/2:ℝ) (3/2) := by
    intro hin
    by_cases hz0 : 0 < z
    · have h₁ := (lt_div_iff₀ hz0).mp hin.1
      have h₂ := (div_lt_iff₀ hz0).mp hin.2
      exact hz ⟨by linarith,by linarith⟩
    · have hn : modulusRatio u v z ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hz0)
      linarith [hin.1]
  have h : spectralModulusWindow w0 L u v z = 0 := by
    simp [spectralModulusWindow,logWindow,radialTest,radialWindow_support _ ho]
  unfold lowCore
  rw [h,mul_zero,zero_mul]

theorem lowWindow_support (L U V x y z : ℝ) (hz : z ∉ Icc (1:ℝ) 8) :
    lowWindowTest L U V x y z = 0 := by rw [lowWindowTest,lowCore_support L x y z hz,zero_mul]

theorem lowWindow_axes (L U V a t : ℝ) :
    lowWindowTest L U V 0 a t = 0 ∧ lowWindowTest L U V a 0 t = 0 := by
  simp [lowWindowTest,lowCore,coordinateGate_zero]

theorem lowWindow_smooth (L U V x y : ℝ) : ContDiff ℝ ∞ (lowWindowTest L U V x y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ Icc (1:ℝ) 8
  · have zp : z ≠ 0 := (one_pos.trans_le hz.1).ne'
    have a : ContDiffAt ℝ ∞ (modulusRatio (boundedCoordinate x) (boundedCoordinate y)) z :=
      contDiffAt_const.div contDiffAt_id zp
    have b : ContDiffAt ℝ ∞ (spectralModulusWindow w0 L (boundedCoordinate x) (boundedCoordinate y)) z :=
      (logWindow_joint radialTest_smooth radialTest_support w0_contDiff).contDiffAt.comp z
        (f:=fun u => (L,modulusRatio (boundedCoordinate x) (boundedCoordinate y) u))
        (contDiffAt_const.prodMk a)
    have c : ContDiffAt ℝ ∞ (invRatio x y) z := contDiffAt_id.div_const _
    have d : ContDiffAt ℝ ∞ (lowCore L x y) z :=
      (contDiffAt_const.mul b).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z c)
    have e : ContDiffAt ℝ ∞ (fun t => (((U*boundedCoordinate x+V*boundedCoordinate y)*invRatio x y t:ℝ):ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (f:=fun t => (U*boundedCoordinate x+V*boundedCoordinate y)*invRatio x y t) (contDiffAt_const.mul c)
    exact d.mul (((contDiffAt_const (c:=2*(π:ℂ))).mul e).mul (contDiffAt_const (c:=Complex.I))).cexp
  · have h : lowWindowTest L U V x y =ᶠ[𝓝 z] (fun _ => 0) :=
      Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hz)
        (fun t ht => lowWindow_support L U V x y t ht)
    exact contDiffAt_const.congr_of_eventuallyEq h

abbrev LowParameters := ℝ × ℝ × ℝ × ℝ
abbrev LowPoint := LowParameters × ℝ × ℝ × ℝ

def lowAmplitude (q : LowPoint) := lowCore q.1.2.1 q.2.1 q.2.2.1 (Real.exp q.2.2.2)
def lowPhase (q : LowPoint) :=
  (q.1.2.2.1 * boundedCoordinate q.2.1 + q.1.2.2.2 * boundedCoordinate q.2.2.1) *
    invRatio q.2.1 q.2.2.1 (Real.exp q.2.2.2)

set_option maxHeartbeats 1100000 in
theorem low_data_smooth :
    ContDiff ℝ ∞ lowAmplitude ∧ ContDiff ℝ ∞ lowPhase := by
  let a (q : LowPoint) := q.2.1
  let b (q : LowPoint) := q.2.2.1
  let L (q : LowPoint) := q.1.2.1
  let z (q : LowPoint) := Real.exp q.2.2.2
  let α (q : LowPoint) := boundedCoordinate (a q)
  let β (q : LowPoint) := boundedCoordinate (b q)
  have ha : ContDiff ℝ ∞ a := by unfold a;fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b;fun_prop
  have hL : ContDiff ℝ ∞ L := by unfold L;fun_prop
  have hz : ContDiff ℝ ∞ z := by unfold z;fun_prop
  have hd : ContDiff ℝ ∞ (fun q => 2 * Real.sqrt (α q * β q)) :=
    (contDiff_const (c:=(2:ℝ))).mul (((boundedCoordinate_smooth.comp ha).mul
      (boundedCoordinate_smooth.comp hb)).sqrt (fun q => (mul_pos (coord_pos (a q)) (coord_pos (b q))).ne'))
  have hi : ContDiff ℝ ∞ (fun q => invRatio (a q) (b q) (z q)) :=
    hz.div hd (fun q => (mul_pos (by norm_num : (0:ℝ)<2) (Real.sqrt_pos.mpr
      (mul_pos (coord_pos (a q)) (coord_pos (b q))))).ne')
  have ht : ContDiff ℝ ∞ (fun q => modulusRatio (α q) (β q) (z q)) :=
    hd.div hz (fun q => (Real.exp_pos q.2.2.2).ne')
  have hW : ContDiff ℝ ∞ (fun q => spectralModulusWindow w0 (L q) (α q) (β q) (z q)) :=
    (logWindow_joint radialTest_smooth radialTest_support w0_contDiff).comp (f:=fun q : LowPoint => (L q,modulusRatio (α q) (β q) (z q))) (hL.prodMk ht)
  constructor
  · exact ((Complex.ofRealCLM.contDiff.comp ((coordinateGate_smooth.comp ha).mul
      (coordinateGate_smooth.comp hb))).mul hW).mul (Complex.ofRealCLM.contDiff.comp hi)
  · have hU : ContDiff ℝ ∞ (fun q : LowPoint => q.1.2.2.1) := by fun_prop
    have hV : ContDiff ℝ ∞ (fun q : LowPoint => q.1.2.2.2) := by fun_prop
    exact ((hU.mul (boundedCoordinate_smooth.comp ha)).add
      (hV.mul (boundedCoordinate_smooth.comp hb))).mul hi

end UniformDivisor.Spectral
end
end

/-! ## Low Mixed -/

section
/-! Uniform bounds for the low-frequency tests, for both relative signs. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Complex Set Filter HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Signed DiAdditiveResearch.Stationary DiAdditiveResearch.Arithmetic
open scoped Topology ContDiff

def lowBox : Set LowParameters :=
  Icc (0:ℝ) 1 ×ˢ (Icc (-8:ℝ) 8 ×ˢ (Icc (-16:ℝ) 16 ×ˢ Icc (-16:ℝ) 16))

theorem lowBox_compact : IsCompact lowBox :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem uniform_low_mixed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L U V T : ℝ}, 1 ≤ T → |U| ≤ 16*T → |V| ≤ 16*T →
      ∀ j ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8),
      MixedBound (fun x y => logJets (lowWindowTest (clipShift L) U V) j x y u) (C*T^8) := by
  have H := phase_mixed_jets low_data_smooth.1 low_data_smooth.2
    (R:=Prod.fst) contDiff_fst lowBox_compact (isCompact_Icc (a:=(0:ℝ)) (b:=Real.log 8))
  choose C hC c using H
  let D := ∑ j ∈ Finset.range 7, C j
  refine ⟨D,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro L U V T ht hu hv j hj u hue
  have tp := one_pos.trans_le ht
  let p : LowParameters := (T⁻¹,clipShift L,U/T,V/T)
  have h (x : ℝ) (hx : |x| ≤ 16*T) : x/T ∈ Icc (-16:ℝ) 16 := by
    have hy : |x/T| ≤ 16 := by rw [abs_div,abs_of_pos tp,div_le_iff₀ tp];exact hx
    exact abs_le.mp hy
  have hp : p ∈ lowBox :=
    ⟨⟨by positivity,inv_le_one_of_one_le₀ ht⟩,clipShift_mem L,h _ hu,h _ hv⟩
  have bound := c j p hp u hue T ht (mul_inv_cancel₀ tp.ne')
  have id (x y t : ℝ) : T*lowPhase (p,x,y,t) =
      (U*boundedCoordinate x + V*boundedCoordinate y)*invRatio x y (Real.exp t) := by
    dsimp only [lowPhase,p]
    field_simp
  have hD : C j ≤ D := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (by omega))
  simp_rw [id] at bound
  exact mixed_mono bound (mul_le_mul hD (pow_le_pow_right₀ ht (by omega : j+2 ≤ 8))
    (by positivity) ((hC j).trans hD))

end UniformDivisor.Spectral
end
end

/-! ## Low Sample -/

section
/-! Matching the sampled tests to the original arithmetic variables. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Stationary DiAdditiveResearch.Signed DiAdditiveResearch.Arithmetic
open scoped ContDiff Topology ComplexConjugate

def lowTau (d : ℕ) (H K A : ℝ) := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/A

lemma lowTau_pos {d : ℕ} {H K A : ℝ} (hd : 0 < d) (hH : 0 < H) (hK : 0 < K) (hA : 0 < A) :
    0 < lowTau d H K A := by unfold lowTau; positivity

theorem low_ratio {d m n a : ℕ} {H K A : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (ha : 0 < a) (hH : 0 < H) (hK : 0 < K) (hA : 0 < A) :
    modulusRatio ((m:ℝ)/H) ((n:ℝ)/K)
      (argument (d*m) n a / lowTau d H K A) = (a:ℝ)/A := by
  have eq : Real.sqrt ((m:ℝ)/H*((n:ℝ)/K))*Real.sqrt ((d:ℝ)*H*K) =
      Real.sqrt (((d*m:ℕ):ℝ)*n) := by
    rw [←Real.sqrt_mul (by positivity),Nat.cast_mul];congr 1;field_simp
  unfold modulusRatio lowTau argument
  rw [←eq]
  field_simp;norm_num

def lowU (s t : ℤ) (g : ℕ) (A H : ℝ) (p : ℝ × ℝ) :=
  (-(t:ℝ)*s*H*p.2) / ((g:ℝ)*A*p.1)
def lowV (t : ℤ) (A K : ℝ) (p : ℝ × ℝ) := (t:ℝ)*K*p.1/A

def lowSample (s t : ℤ) (h g i : ℕ) (H K : ℝ) (p : ℝ × ℝ) :=
  let A := (2:ℝ)^i
  sampled (lowWindowTest (clipShift (modulusShift g (2^i) h p.2)) (lowU s t g A H p) (lowV t A K p))
    H K (lowTau (h/g) H K A)

def outerWeight (W : ℝ → ℂ) (g : ℕ) (A R : ℝ) (p : ℝ × ℝ) :=
  W p.2*radialTest (p.1/R)*(w0 (Real.log (((g:ℝ)*p.1)^2/p.2)):ℝ) / (((g:ℝ)*p.1*A:ℝ):ℂ)

lemma low_phase {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (s t : ℤ) (g m n a : ℕ)
    (p : ℝ × ℝ) {A : ℝ} (hA : 0 < A) :
    (lowU s t g A H p*((m:ℝ)/H)+lowV t A K p*((n:ℝ)/K))*(A/a) =
      (-((t*s*m:ℤ):ℝ)*p.2/((g:ℝ)*a))/p.1+((t*n:ℤ):ℝ)*p.1/(a:ℝ) := by
  unfold lowU lowV
  push_cast
  rw [div_mul_div_comm,div_mul_div_comm]
  rw [show -(t:ℝ)*s*H*p.2*m/((g*A*p.1)*H) = -(t:ℝ)*s*p.2*m/(g*A*p.1) by
      rw [show -(t:ℝ)*s*H*p.2*m= -(t:ℝ)*s*p.2*m*H by ring,mul_div_mul_right _ _ hH.ne'],
    show (t:ℝ)*K*p.1*n/(A*K)=(t:ℝ)*p.1*n/A by
      rw [show (t:ℝ)*K*p.1*n=(t:ℝ)*p.1*n*K by ring,mul_div_mul_right _ _ hK.ne']]
  rw [show (g:ℝ)*A*p.1=g*p.1*A by ring,←div_div,←add_div,
    div_mul_div_cancel₀ hA.ne'];ring

lemma low_kl (t : ℤ) (ht : t=1 ∨ t= -1) (s : ℤ) (m n d a : ℕ) :
    klDensity (t*s*m*(d:ℤ)) (t*n) a = klDensity (s*(d*m:ℕ)) n a := by
  rcases ht with rfl|rfl
  · simp only [one_mul,Nat.cast_mul];congr 1;ring
  · rw [show -1*s*(m:ℤ)*d= -(s*(d*m:ℕ)) by push_cast;ring,neg_one_mul,klDensity_neg,density_real]

set_option maxHeartbeats 950000 in
theorem low_sample_eq {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (s t : ℤ)
    (h g i m n a : ℕ) (hg : 0 < g) (hd : 0 < h/g) (ha : 0 < a)
    (hm : 0 < m) (hn : 0 < n) (p : ℝ × ℝ) (hx : 0 < p.2)
    (hu : (m:ℝ)/H ∈ Icc (1:ℝ) (3/2)) (hv : (n:ℝ)/K ∈ Icc (1:ℝ) (3/2)) :
    lowSample s t h g i H K p m n (argument (h/g*m) n a) =
    (radialWeight i a:ℂ) * (w0 (Real.log (((g:ℝ)*a)^2/(p.2+h))):ℝ) *
      ((((2:ℝ)^i/a):ℝ):ℂ) *
      eC ((-((t*s*m:ℤ):ℝ)*p.2/((g:ℝ)*a))/p.1+((t*n:ℤ):ℝ)*p.1/(a:ℝ)) := by
  have hh := low_ratio hd hm hn ha hH hK (show 0 < (2:ℝ)^i by positivity)
  have hc := boundedCoordinate_eq hu
  have hc' := boundedCoordinate_eq hv
  let z := argument (h/g*m) n a / lowTau (h/g) H K (2^i)
  have hi : invRatio ((m:ℝ)/H) ((n:ℝ)/K) z = (2:ℝ)^i/a := by
    unfold invRatio
    rw [hc.2,hc'.2,←inv_div (a:=(a:ℝ)) (b:=2^i),←hh]
    rw [modulusRatio,inv_div]
  have he := modulus_shift_identity g a (2^i) h hx hg ha (by positivity)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at he
  dsimp only [lowSample,sampled,lowWindowTest,lowCore,spectralModulusWindow]
  rw [hi,hc.1,hc'.1,hc.2,hc'.2,hh,low_phase hH hK s t g m n a p (by positivity),
    ←divisor_log_clip radialTest_support _ w0 (by simp)]
  simp only [logWindow,he,radialTest,radialWeight,one_mul,Complex.ofReal_one]

end UniformDivisor.Spectral
end
end

/-! ## Low Reduction -/

section
/-! Exact passage from the low frequency rectangle to the geometric sums. -/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch
open DiAdditiveResearch.Stationary DiAdditiveResearch.Signed DiAdditiveResearch.Arithmetic
open scoped ContDiff Topology ComplexConjugate

theorem sum_transfer {τ : ℝ} (ht : 0 < τ) (L m n : ℕ) (F G : ℕ → ℂ)
    (eq : ∀ a, 0 < a → F a = G a)
    (tail : ∀ a, L < a → F a = 0)
    (low : ∀ a, argument m n a < τ → G a = 0) :
    ∑ a ∈ Finset.Icc 1 L, F a = ∑ a ∈ active τ m n, G a := by
  let X := Finset.Icc 1 L
  let Y := active τ m n
  have l : ∑ a ∈ X, F a = ∑ a ∈ X ∪ Y, F a := by
    refine Finset.sum_subset (Finset.subset_union_left ..) fun a ha hx => ?_
    have p := ((active_mem ht m n a).mp ((Finset.mem_union.mp ha).resolve_left hx)).1
    exact tail _ (lt_of_not_ge fun h => hx (Finset.mem_Icc.mpr ⟨p,h⟩))
  have r : ∑ a ∈ Y, F a = ∑ a ∈ X ∪ Y, F a := by
    refine Finset.sum_subset (Finset.subset_union_right ..) fun a ha hy => ?_
    have p := (Finset.mem_Icc.mp ((Finset.mem_union.mp ha).resolve_right hy)).1
    rw [eq a p]
    exact low a (lt_of_not_ge fun h => hy ((active_mem ht m n a).mpr ⟨p,h⟩))
  exact (l.trans r.symm).trans (Finset.sum_congr rfl fun a ha => eq a ((active_mem ht m n a).mp ha).1)

structure InBand (U : Finset ℕ) (H : ℝ) : Prop where
  lower : 1 ≤ H
  pos : ∀ m ∈ U, 0 < m
  bound : ∀ m ∈ U, (m:ℝ)/H ∈ Icc (1:ℝ) (3/2)

lemma InBand.upper {U : Finset ℕ} {H : ℝ} (h : InBand U H) (m : ℕ) (hm : m ∈ U) : (m:ℝ) ≤ 2*H := by
  have hp := one_pos.trans_le h.lower
  linarith [(div_le_iff₀ hp).mp (h.bound _ hm).2]

variable {M R H K : ℝ} {W : ℝ → ℂ} {U V : Finset ℕ}

set_option maxHeartbeats 950000 in
theorem raw_reduction (hW : BoxWeight M W) (s t : ℤ) (ht : t=1 ∨ t= -1) (h g i m n : ℕ)
    (hg : 0 < g) (hd : 0 < h/g) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 < M) (R : ℝ) (hH : 0 < H) (hK : 0 < K)
    (p : ℝ × ℝ) (hx : p.2 ∈ Icc (M/2) (4*M))
    (hu : (m:ℝ)/H ∈ Icc (1:ℝ) (3/2)) (hv : (n:ℝ)/K ∈ Icc (1:ℝ) (3/2)) :
    rawMode W h g i (weilDivisorLimit M h g) (t*s*m) (t*n) R p =
      outerWeight W g (2^i) R p *
      ordPair s (lowTau (h/g) H K (2^i)) (lowSample s t h g i H K p m n) (h/g*m) n := by
  have hτ := lowTau_pos hd hH hK (show 0 < (2:ℝ)^i by positivity)
  unfold rawMode ordPair
  rw [Finset.mul_sum]
  refine sum_transfer hτ _ _ _ _ _ ?_ ?_ ?_
  · intro a ha
    rw [low_kl t ht,ordSlot,low_sample_eq hH hK s t h g i m n a hg hd ha hm hn p
      (by linarith [hx.1]) hu hv]
    dsimp only [outerWeight,rawSlice,continuousRadialCore,longitudinal]
    push_cast
    by_cases hzero : p.1 = 0
    · simp [hzero]
    field_simp [Complex.ofReal_ne_zero.mpr hzero, Nat.cast_ne_zero.mpr hg.ne', Nat.cast_ne_zero.mpr ha.ne']
  · intro a ha
    have h0 := (longitudinal_beyond_modulus hM hx W (hW.smooth.of_le (by decide)) h g a hg ha).1
    simp only [rawSlice,continuousRadialCore,h0,zero_mul,mul_zero,zero_div]
  · intro a ha
    have hz : argument (h/g*m) n a / lowTau (h/g) H K (2^i) ∉ Icc (1:ℝ) 8 :=
      fun he => not_le.mpr ha ((one_le_div hτ).mp he.1)
    dsimp only [ordSlot,lowSample,sampled]
    rw [lowWindow_support _ _ _ _ _ _ hz,mul_zero,mul_zero]

def wholeGrid (W : ℝ → ℂ) (s t : ℤ) (h g i : ℕ) (U V : Finset ℕ) (M R : ℝ) (p : ℝ × ℝ) :=
  ∑ m ∈ U, ∑ n ∈ V, rawMode W h g i (weilDivisorLimit M h g) (t*s*m) (t*n) R p

theorem grid_reduction (hW : BoxWeight M W) (s t : ℤ) (ht : t=1 ∨ t= -1) (h g i : ℕ)
    (hg : 0 < g) (hd : 0 < h/g) (hM : 0 < M) (R : ℝ)
    (p : ℝ × ℝ) (hx : p.2 ∈ Icc (M/2) (4*M)) (hu : InBand U H) (hv : InBand V K) :
    wholeGrid W s t h g i U V M R p =
      outerWeight W g (2^i) R p *
      gridSum s (lowTau (h/g) H K (2^i)) (h/g) U V (fun _ => 1) (fun _ => 1)
        (lowSample s t h g i H K p) := by
  unfold wholeGrid gridSum
  simp only [one_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  exact raw_reduction hW s t ht h g i m n hg hd (hu.pos _ hm) (hv.pos _ hn) hM R
    (one_pos.trans_le hu.lower) (one_pos.trans_le hv.lower) p hx (hu.bound _ hm) (hv.bound _ hn)

def lowBlock (W : ℝ → ℂ) (h g i : ℕ) (M R : ℝ) (k l : ℤ) :=
  (2*(Real.pi:ℂ)*I*k)⁻¹ * frequencyBlock W h g i (weilDivisorLimit M h g) M R k l

lemma sign_ne {s : ℤ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by omega

theorem wholeGrid_integral (hW : BoxWeight M W) (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h g i : ℕ) (hg : 0 < g) (hM : 0 < M) (hR : 0 < R)
    (hu : InBand U H) (V : Finset ℕ) :
    (∑ m ∈ U, ∑ n ∈ V, lowBlock W h g i M R (t*s*m) (t*n)) =
      ∫ p, wholeGrid W s t h g i U V M R p ∂boxMeasure M R := by
  let F (m n : ℕ) (p : ℝ × ℝ) := rawMode W h g i (weilDivisorLimit M h g) (t*s*m) (t*n) R p
  have hi (m n : ℕ) : Integrable (F m n) (boxMeasure M R) :=
    rawMode_integrable hW h g i _ hg hM hR _ _
  unfold wholeGrid
  rw [integral_finsetSum U (f:=fun m p => ∑ n ∈ V, F m n p) (fun m _ => integrable_finsetSum _ fun n _ => hi m n)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum V (f:=F m) (fun n _ => hi m n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact recover_block hW h g i _ hg hM hR _ _ (mul_ne_zero (mul_ne_zero (sign_ne ht) (sign_ne hs))
    (Int.natCast_ne_zero.mpr (hu.pos _ hm).ne'))

end UniformDivisor.Spectral
end
end

/-! ## Budget -/

section
/-! The cost of the geometric sieve with a sparse row. -/
noncomputable section
namespace UniformDivisor
open Real

def budget (M f : ℝ) := max (M^(2/3:ℝ)) (f^(1/4:ℝ)*M^(1/2:ℝ))

theorem budget_ge {M f : ℝ} (hm : 1 ≤ M) : 1 ≤ budget M f :=
  (Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 2/3)).trans (le_max_left ..)

theorem budget_mono {M X f : ℝ} (hm : 0 ≤ M) (hx : M ≤ X) (hf : 0 ≤ f) :
    budget M f ≤ budget X f := by unfold budget; gcongr

theorem budget_two_thirds {M f : ℝ} (hm : 0 < M) (hf : 0 ≤ f) (hu : f ≤ M^(2/3:ℝ)) :
    budget M f = M^(2/3:ℝ) := by
  apply max_eq_left
  apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hf hu
    (by norm_num : (0:ℝ) ≤ 1/4)) (by positivity : 0 ≤ M^(1/2:ℝ))).trans_eq
  rw [← Real.rpow_mul hm.le,← Real.rpow_add hm]
  norm_num

theorem budget_transfer {M f : ℝ} (hm : 0 < M) (hf : 0 ≤ f) :
    budget M f ≤ max (M^(2/3:ℝ)) f := by
  rcases le_total f (M^(2/3:ℝ)) with h|h
  · rw [budget_two_thirds hm hf h];exact le_max_left ..
  · rw [max_eq_right h]
    have hp := (Real.rpow_pos_of_pos hm _).trans_le h
    apply max_le h
    have a : M^(1/2:ℝ) ≤ f^(3/4:ℝ) := by
      apply le_trans _ (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/4))
      rw [←Real.rpow_mul hm.le];norm_num
    exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ f^(1/4:ℝ))).trans_eq
      (by rw [←Real.rpow_add hp];norm_num)

theorem budget_width {ν M f Δ : ℝ} (hm : 1 ≤ M) (hn : 0 < ν)
    (hd : budget M f * M^(2*ν) ≤ Δ) : M^(2/3:ℝ) ≤ Δ :=
  (le_max_left ..).trans ((le_mul_of_one_le_right
    (zero_le_one.trans (budget_ge hm)) (Real.one_le_rpow hm (by positivity))).trans hd)

theorem budget_square {M f : ℝ} (hm : 0 < M) (hf : 0 ≤ f) :
    M * M^(1/3:ℝ) ≤ (budget M f)^2 ∧ √f*M ≤ (budget M f)^2 := by
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_left .. :
      M^(2/3:ℝ) ≤ budget M f) 2)
    conv_lhs => lhs;rw [←Real.rpow_one M]
    rw [sq,← Real.rpow_add hm,← Real.rpow_add hm]
    norm_num
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right .. :
      f^(1/4:ℝ)*M^(1/2:ℝ) ≤ budget M f) 2)
    rw [mul_pow,←Real.rpow_mul_natCast hf,←Real.rpow_mul_natCast hm.le,Real.sqrt_eq_rpow]
    norm_num

end UniformDivisor
end
end

/-! ## Low Domain -/

section
/-!
Scales with M ≤ f ≤ M². Keeping the factor g in the bound for the
modulus is important in controlling the new spectral argument.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem grid_axis_large {h g i : ℕ} {M : ℝ} (hm : 1 ≤ M) (hh : M ≤ (h:ℝ)) (hg : 0 < g)
    (hn : 1 ≤ weilDivisorLimit M h g) (hi : i ∈ radialScales (weilDivisorLimit M h g)) :
    ((g:ℝ)*(2:ℝ)^i)^2 ≤ 400*(h:ℝ) := by
  let N := weilDivisorLimit M h g
  have hm0 := one_pos.trans_le hm
  have hg0 : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ 4*M+h := by positivity
  have a : (N:ℝ)*g ≤ 2*√(4*M+h) := (le_div_iff₀ hg0).mp
    (Nat.floor_le (show 0 ≤ 2*√(4*M+h)/(g:ℝ) by positivity))
  have b : (2:ℝ)^i ≤ 4*N := by
    have e := (box_scale_size hi).2
    push_cast at e
    change (2:ℝ)^i ≤ 2*((N:ℝ)+1) at e
    linarith
  have c : (g:ℝ)*(2:ℝ)^i ≤ 8*√(4*M+h) := by
    nlinarith only [a,mul_le_mul_of_nonneg_left b hg0.le]
  refine (pow_le_pow_left₀ (by positivity) c 2).trans ?_
  rw [mul_pow,Real.sq_sqrt hp]
  linarith

structure LargeBand (M f g d A R T H K : ℝ) : Prop where
  base : 1 ≤ M
  shift : M ≤ f
  range : f ≤ M^2
  divisor : 1 ≤ g
  other : 1 ≤ d
  product : g*d = f
  scale : 1 ≤ A
  radial : 1 ≤ R
  axis : (g*A)^2 ≤ 400*f
  lower : 1 ≤ T
  upper : T ≤ M
  row : 1 ≤ H
  col : 1 ≤ K
  u : H*M ≤ g*A*R*T
  v : K*R ≤ A*T

namespace LargeBand
variable {M f g d A R T H K τ : ℝ} (b : LargeBand M f g d A R T H K)
include b

theorem area : H*K*M ≤ g*A^2*T^2 := by
  apply le_of_mul_le_mul_right _ (one_pos.trans_le b.radial)
  have hr := b.radial
  have hk := b.col
  have hm := b.base
  have hu := b.u
  have hp := b.row
  nlinarith only [mul_le_mul hu b.v (show 0 ≤ K*R by positivity)
    ((show 0 ≤ H*M by positivity).trans hu)]

theorem axis' : g*A^2 ≤ 400*d := by
  apply le_of_mul_le_mul_left _ (one_pos.trans_le b.divisor)
  have hg := b.divisor
  nlinarith only [b.axis,b.product,mul_le_mul_of_nonneg_right hg (sq_nonneg (g*A)),
    mul_le_mul_of_nonneg_right hg (sq_nonneg A),mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ g*A^2)]

theorem length : H*K ≤ 400*M^3 := by
  have hm := b.base
  have hh := b.shift
  have hg := b.divisor
  have hd := b.other
  have ht := b.lower
  have hp := b.row
  have hk := b.col
  have hd' : d ≤ M^2 := (le_mul_of_one_le_left (by positivity) hg).trans (b.product.le.trans b.range)
  apply le_of_mul_le_mul_right _ (one_pos.trans_le hm)
  exact b.area.trans ((mul_le_mul (b.axis'.trans (by gcongr)) (pow_le_pow_left₀
    (by positivity) b.upper 2) (sq_nonneg T) (show 0 ≤ 400*M^2 by positivity)).trans_eq (by ring))

theorem height (eq : τ^2*A^2 = (2*Real.pi)^2*d*H*K) :
    H*K ≤ 400*τ^2 ∧ τ^2 ≤ 64*√f*T^2 := by
  have hm := b.base
  have hf := b.shift
  have hg := b.divisor
  have hd := b.other
  have ha := b.scale
  have ht := b.lower
  have hp := b.row
  have hk := b.col
  have hmin : 1 ≤ (2*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (2*Real.pi-1)]
  have hmax : (2*Real.pi)^2 ≤ 64 := by nlinarith only [Real.pi_lt_four,Real.pi_pos]
  constructor
  · apply le_of_mul_le_mul_left _ (one_pos.trans_le hd)
    have ax := (le_mul_of_one_le_left (sq_nonneg A) hg).trans b.axis'
    nlinarith only [eq,mul_le_mul_of_nonneg_right ax (sq_nonneg τ),
      mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ d*H*K)]
  · have hp' : f ≤ √f*M := by
      have hfm : √f ≤ M := Real.sqrt_le_iff.mpr ⟨by positivity,b.range⟩
      nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ f),
        mul_le_mul_of_nonneg_left hfm (Real.sqrt_nonneg f)]
    apply le_of_mul_le_mul_right _ (show 0 < A^2*M by positivity)
    calc
      _ = (2*Real.pi)^2*d*(H*K*M) := by rw [←mul_assoc,eq];ring
      _ ≤ 64*d*(g*A^2*T^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmax (by positivity)) b.area (by positivity) (by positivity)
      _ = 64*(g*d)*A^2*T^2 := by ring
      _ ≤ 64*(√f*M)*A^2*T^2 := by rw [b.product];gcongr
      _ = _ := by ring

theorem interval (ht : 0 < τ) (eq : τ^2*A^2 = (2*Real.pi)^2*d*H*K) :
    1/128 ≤ τ ∧ (max 1 τ)^2+√d ≤ 65*√f*T^2 ∧
    (max 1 τ)^2+4*K*H ≤ 1601*(max 1 τ)^2 ∧ max 1 τ ≤ 8*M^2 := by
  have hm := b.base
  have hf := hm.trans b.shift
  have hg := b.divisor
  have hd := b.other
  have ht' := b.lower
  have hp := b.row
  have hk := b.col
  have hfk := one_le_mul_of_one_le_of_one_le hp hk
  have hy := le_max_right 1 τ
  have hsq := pow_le_pow_left₀ ht.le hy 2
  obtain ⟨a,c⟩ := b.height eq
  have Hf : 1 ≤ √f := Real.le_sqrt_of_sq_le (by linarith)
  have z : (max 1 τ)^2 ≤ 64*√f*T^2 := by
    rcases max_choice 1 τ with he|he <;> rw [he]
    · nlinarith only [one_le_mul_of_one_le_of_one_le Hf (one_le_pow₀ (n:=2) ht')]
    · exact c
  have hd' : d ≤ f := (le_mul_of_one_le_left (by positivity) hg).trans b.product.le
  refine ⟨?_,?_,by nlinarith only [hsq,a],?_⟩
  · apply le_of_sq_le_sq _ ht.le
    linarith
  · nlinarith only [z,Real.sqrt_le_sqrt hd',
      le_mul_of_one_le_right (Real.sqrt_nonneg f) (one_le_pow₀ (n:=2) ht')]
  · apply le_of_sq_le_sq _ (by positivity)
    have h₁ : √f ≤ M := Real.sqrt_le_iff.mpr ⟨by positivity,b.range⟩
    have h₂ : M ≤ M^2 := le_self_pow₀ hm (by decide)
    refine z.trans ?_
    calc
      _ ≤ 64*M^2*M^2 := by have := h₁.trans h₂; have := b.upper;gcongr
      _ = _ := by ring

theorem losses {ν : ℝ} (hn : 0 ≤ ν) (hn' : ν ≤ 1) (ht : τ ≤ 8*M^2) (ht' : 0 ≤ τ) :
    ((d*H+1)*τ)^ν ≤ 4000*(M^ν)^7 ∧ ((K+1)*τ)^ν ≤ 4000*(M^ν)^7 := by
  have hm := b.base
  have hg := b.divisor
  have hd := b.other
  have hp := b.row
  have hk := b.col
  have hd' : d ≤ M^2 := (le_mul_of_one_le_left (by positivity) hg).trans (b.product.le.trans b.range)
  have hr : d*H ≤ 400*M^5 := by
    have hh := (le_mul_of_one_le_right (show 0 ≤ H by positivity) hk).trans b.length
    exact (mul_le_mul hd' hh (by positivity) (by positivity)).trans_eq (by ring)
  have hq : K ≤ 400*M^5 := ((le_mul_of_one_le_left (by positivity) hp).trans b.length).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 3 ≤ 5)) (by norm_num))
  have step (X : ℝ) (h : X ≤ 400*M^5) (h0 : 0 ≤ X) : ((X+1)*τ)^ν ≤ 4000*(M^ν)^7 := by
    have hX : X+1 ≤ 500*M^5 := by linarith [one_le_pow₀ (n:=5) hm]
    have hc : (4000:ℝ)^ν ≤ 4000 := by simpa using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4000 by norm_num) hn'
    have e : (M^7:ℝ)^ν = (M^ν)^7 := by
      rw [← Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity),mul_comm]
    calc
      _ ≤ (4000*M^7:ℝ)^ν := Real.rpow_le_rpow (by positivity)
        ((mul_le_mul hX ht ht' (by positivity)).trans_eq (by ring)) hn
      _ = 4000^ν*(M^ν)^7 := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4000) (by positivity),e]
      _ ≤ _ := by gcongr
  exact ⟨step _ hr (by positivity),step _ hq (by positivity)⟩

end LargeBand

lemma lowTau_square {d : ℕ} {A H K : ℝ} (ha : 0 < A) (hh : 0 < H) (hk : 0 < K) :
    (lowTau d H K A)^2*A^2 = (2*Real.pi)^2*d*H*K := by
  unfold lowTau
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  ring

end UniformDivisor.Spectral
end
end

/-! ## Low Cost -/

section
/-! The cost of the two-sign formula restricted to the weak modes. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem LargeBand.squared_area {M f g d A R T H K : ℝ} (b : LargeBand M f g d A R T H K) :
    √f*H*K*M^2 ≤ (g*A)^2*(budget M f)^2*T^2 := by
  have hm := one_pos.trans_le b.base
  have hg := b.divisor
  have hf := hm.trans_le b.shift
  have he := (budget_square hm hf.le).2
  have he' : H*K*M ≤ (g*A)^2*T^2 := by
    apply b.area.trans
    nlinarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ g*A^2*T^2)]
  calc
    _ = H*K*M*(√f*M) := by ring
    _ ≤ (g*A)^2*T^2*(budget M f)^2 := mul_le_mul he' he (by positivity) (by positivity)
    _ = _ := by ring

theorem InBand.energy {U : Finset ℕ} {H : ℝ} (h : InBand U H) :
    energy U (fun _ => 1) ≤ 2*H := by
  simpa only [UniformDivisor.Spectral.energy,norm_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using
    positive_band_card (one_pos.trans_le h.lower) U h.pos h.bound

set_option maxHeartbeats 850000 in
theorem low_cost {M f g d A R T H K C D L P Q E F y : ℝ}
    (b : LargeBand M f g d A R T H K)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 ≤ L) (hy : 0 < y)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (h₁ : y^2+√d ≤ 65*√f*T^2) (h₂ : y^2+4*K*H ≤ 1601*y^2)
    (hp : P ≤ L*T^7) (hq : Q ≤ L*T^7) (he : E ≤ 2*H) (hf : F ≤ 2*K) :
    (2/(g*R*A)) * (4*(D*T^8)/y * √(C*(y^2+√d)*P*E) * √(C*(y^2+4*K*H)*Q*F))
    ≤ (8*D*C*L*√(65*1601*4)*budget M f*T^17)/(R*M) := by
  have hM := one_pos.trans_le b.base
  have hg := one_pos.trans_le b.divisor
  have hd0 := one_pos.trans_le b.other
  have hR := one_pos.trans_le b.radial
  have hA := one_pos.trans_le b.scale
  have ht := one_pos.trans_le b.lower
  have hh := one_pos.trans_le b.row
  have hk := one_pos.trans_le b.col
  have hb := one_pos.trans_le (budget_ge (f:=f) b.base)
  have hT : 0 ≤ C*(y^2+4*K*H)*Q*F := by positivity
  have sf : √(C*(y^2+√d)*P*E) * √(C*(y^2+4*K*H)*Q*F)*M ≤
      C*L*√(65*1601*4)*g*A*budget M f*T^9*y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hT]
    calc
      _ ≤ (C*(65*√f*T^2)*(L*T^7)*(2*H)) * (C*(1601*y^2)*(L*T^7)*(2*K))*M^2 := by gcongr
      _ = (C*L*T^8*y)^2*(65*1601*4)*(√f*H*K*M^2) := by ring
      _ ≤ (C*L*T^8*y)^2*(65*1601*4)*((g*A)^2*(budget M f)^2*T^2) :=
        mul_le_mul_of_nonneg_left b.squared_area (by positivity)
      _ = _ := by simp only [mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 65*1601*4 by norm_num)];ring
  apply (le_div_iff₀ (by positivity : 0 < R*M)).mpr
  calc
    _ = (8*D*T^8/(g*A*y)) *
        (√(C*(y^2+√d)*P*E)*√(C*(y^2+4*K*H)*Q*F)*M) := by field_simp;ring
    _ ≤ (8*D*T^8/(g*A*y)) * (C*L*√(65*1601*4)*g*A*budget M f*T^9*y) :=
      mul_le_mul_of_nonneg_left sf (by positivity)
    _ = _ := by field_simp

lemma outerWeight_bound {W : ℝ → ℂ} {g : ℕ} {A R : ℝ} {p : ℝ × ℝ}
    (hW : ‖W p.2‖ ≤ 1) (hg : 0 < g) (ha : 0 < A) (hr : 0 < R) (hp : R/2 ≤ p.1) :
    ‖outerWeight W g A R p‖ ≤ 2/(g*R*A) := by
  have h0 : 0 < p.1 := by linarith
  have ht : ‖radialTest (p.1/R)‖ ≤ 1 := by
    simpa [radialTest,radialWeight] using radialWeight_norm_le 0 (p.1/R)
  have hw (y : ℝ) : ‖(w0 y:ℂ)‖ ≤ 1 := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (w0_nonneg y)] using w0_le_one y
  have hq : 0 < (g:ℝ)*p.1*A := by positivity
  rw [outerWeight,norm_div,norm_mul,norm_mul,show ‖(((g:ℝ)*p.1*A:ℝ):ℂ)‖=(g:ℝ)*p.1*A by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]]
  have h1 := (mul_le_of_le_one_left (norm_nonneg _) hW).trans ht
  apply (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (hw _)) hq.le).trans
  rw [div_le_div_iff₀ hq (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ g*A by positivity)]

lemma real_sign {s : ℤ} (hs : s=1 ∨ s= -1) : |(s:ℝ)| = 1 := by rcases hs with rfl|rfl <;> norm_num

lemma LargeBand.oscillation {M f d A R T H K : ℝ} {g : ℕ}
    (b : LargeBand M f g d A R T H K)
    {s t : ℤ} (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    {p : ℝ × ℝ} (hr : p.1 ∈ Icc (R/2) (4*R)) (hx : p.2 ∈ Icc (M/2) (4*M)) :
    |lowU s t g A H p| ≤ 16*T ∧ |lowV t A K p| ≤ 16*T := by
  have hm := one_pos.trans_le b.base
  have hg := one_pos.trans_le b.divisor
  have hA := one_pos.trans_le b.scale
  have hR := one_pos.trans_le b.radial
  have hT := one_pos.trans_le b.lower
  have hH := one_pos.trans_le b.row
  have hK := one_pos.trans_le b.col
  have hp : 0 < p.1 := by linarith [hr.1]
  have hp' : 0 < p.2 := by linarith [hx.1]
  simp only [lowU,lowV,abs_div,abs_mul,abs_neg,real_sign hs,real_sign ht,abs_of_pos hg,
    abs_of_pos hA,abs_of_pos hH,abs_of_pos hK,abs_of_pos hp,abs_of_pos hp',one_mul]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [b.u,mul_le_mul_of_nonneg_left hx.2 hH.le,
      mul_le_mul_of_nonneg_right hr.1 (show 0 ≤ g*A*T by positivity),
      show 0 ≤ g*A*R*T by positivity]
  · rw [div_le_iff₀ hA]
    nlinarith only [b.v,mul_le_mul_of_nonneg_left hr.2 hK.le,show 0 ≤ A*T by positivity]

end UniformDivisor.Spectral
end
end

/-! ## Low Cell -/

section
/-! Integration over one dyadic rectangle of low frequencies. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set MeasureTheory HeathBrown1979 DiAdditiveResearch.Arithmetic
open DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped ContDiff

theorem box_integral {M R B : ℝ} (hm : 0 < M) (hr : 0 < R) (hb : 0 ≤ B)
    (F : ℝ × ℝ → ℂ)
    (H : ∀ p, p.1 ∈ Icc (R/2) (4*R) → p.2 ∈ Icc (M/2) (4*M) → ‖F p‖ ≤ B/(R*M)) :
    ‖∫ p, F p ∂boxMeasure M R‖ ≤ 16*B := by
  let X := Ioc (R/2) (4*R)
  let Y := Ioc (M/2) (4*M)
  have hfin : (volume.prod volume) (X ×ˢ Y) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hp := norm_setIntegral_le_of_norm_le_const (f:=F) hfin
    (fun p h => H p (Ioc_subset_Icc_self h.1) (Ioc_subset_Icc_self h.2))
  rw [boxMeasure,Measure.prod_restrict]
  apply hp.trans
  rw [measureReal_prod_prod,show volume.real X = 4*R-R/2 from Real.volume_real_Ioc_of_le (by linarith),
    show volume.real Y = 4*M-M/2 from Real.volume_real_Ioc_of_le (by linarith)]
  field_simp
  nlinarith only [hb]

set_option maxHeartbeats 1000000 in
theorem low_cell {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {M R H K : ℝ} {W : ℝ → ℂ} {U V : Finset ℕ},
      BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      ∀ h g i : ℕ,
      LargeBand M h g ((h/g:ℕ):ℝ) (2^i) R (M^ν) H K →
      InBand U H → InBand V K →
      ‖∑ m ∈ U, ∑ n ∈ V, lowBlock W h g i M R (t*s*m) (t*n)‖ ≤ E*budget M h*(M^ν)^17 := by
  obtain ⟨C,hC,hess⟩ := ordinary_hessian hn hn'
  obtain ⟨D,hD,mix⟩ := uniform_low_mixed
  let E := 8*D*C*4000*√(65*1601*4)
  have hE : 0 ≤ E := by unfold E;positivity
  refine ⟨16*E,by positivity,?_⟩
  intro M R H K W U V hW hw s t hs ht h g i b hu hv
  have hm := one_pos.trans_le b.base
  have hg : 0 < g := Nat.cast_pos.mp (one_pos.trans_le b.divisor)
  have hd : 0 < h/g := Nat.cast_pos.mp (one_pos.trans_le b.other)
  have ha := one_pos.trans_le b.scale
  have hr := one_pos.trans_le b.radial
  have hH := one_pos.trans_le b.row
  have hK := one_pos.trans_le b.col
  let τ := lowTau (h/g) H K (2^i)
  let y := max 1 τ
  have hp : 0 < τ := lowTau_pos hd hH hK ha
  have hyp : 0 < y := one_pos.trans_le (le_max_left ..)
  obtain ⟨hτ,hh,hk,hy⟩ := b.interval hp (lowTau_square ha hH hK)
  obtain ⟨loss₁,loss₂⟩ := b.losses hn.le (by linarith) hy hyp.le
  have hb : 0 ≤ budget M h := zero_le_one.trans (budget_ge b.base)
  rw [wholeGrid_integral hW s t hs ht h g i hg hm hr hu V]
  refine (box_integral hm hr (show 0 ≤ E*budget M h*(M^ν)^17 by positivity) _ ?_).trans_eq (by ring)
  intro p hpr hpx
  rw [grid_reduction hW s t ht h g i hg hd hm R p hpx hu hv,norm_mul]
  have hw' := outerWeight_bound (p:=p) (hw p.2) hg ha hr hpr.1
  obtain ⟨u,v⟩ := b.oscillation hs ht hpr hpx
  let L := modulusShift g (2^i) h p.2
  let F := lowWindowTest (clipShift L) (lowU s t g (2^i) H p) (lowV t (2^i) K p)
  have hgrid := hess hτ s hs F H K (D*(M^ν)^8) (h/g) U V (fun _ => 1) (fun _ => 1) hd
    (by linarith [hu.lower]) hK (by positivity)
    (fun m h => ⟨hu.pos _ h,hu.upper _ h⟩) (fun n h => ⟨hv.pos _ h,hv.upper _ h⟩)
    (lowWindow_smooth (clipShift L) _ _) (lowWindow_support (clipShift L) _ _)
    (fun x z => (lowWindow_axes _ _ _ x z).1) (fun x z => (lowWindow_axes _ _ _ x z).2)
    (mix (L:=L) b.lower u v)
  exact (mul_le_mul hw' hgrid (norm_nonneg _) (by positivity)).trans
    (low_cost b hC.le hD (by norm_num : (0:ℝ) ≤ 4000) hyp (by positivity) (by positivity)
      (energy_nonneg ..) (energy_nonneg ..) hh hk loss₁ loss₂ hu.energy hv.energy)

end UniformDivisor.Spectral
end
end

/-! ## Low Signs -/

section
/-!
Signed frequency rectangles and the automatic transverse cutoff.
The dyadic partition uses part 063 of DeshouillersIwaniec1982AdditiveDivisor2over3
by the Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem abs_nat_cast (k : ℤ) : (k.natAbs:ℝ) = |(k:ℝ)| := by
  cases k with
  | ofNat t => simp [abs_of_nonneg]
  | negSucc t =>
    simp only [Int.natAbs_negSucc,Nat.cast_succ,Int.cast_negSucc]
    rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) t; linarith)]
    ring

structure LowRange (M : ℝ) (h g i j : ℕ) (ν : ℝ) : Prop where
  base : 400 ≤ M
  large : M ≤ h
  range : (h:ℝ) ≤ M^2
  div : g ∈ h.divisors
  count : 1 ≤ weilDivisorLimit M h g
  scale : (i,j) ∈ radialGrid (weilDivisorLimit M h g)
  pos : 0 < ν
  small : ν ≤ 1/2

namespace LowRange
variable {M ν : ℝ} {h g i j : ℕ} (r : LowRange M h g i j ν)
include r

theorem band {H K : ℝ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (u : H*M ≤ g*2^i*(2:ℝ)^j*M^ν) (v : K*2^j ≤ (2:ℝ)^i*M^ν) :
    LargeBand M h g ((h/g:ℕ):ℝ) (2^i) (2^j) (M^ν) H K := by
  have hm : 1 ≤ M := by linarith [r.base]
  have hg := Nat.pos_of_mem_divisors r.div
  have hh := Nat.pos_of_ne_zero (Nat.mem_divisors.mp r.div).2
  have dvd := Nat.dvd_of_mem_divisors r.div
  have hd : 1 ≤ h/g := Nat.div_pos (Nat.le_of_dvd hh dvd) hg
  exact ⟨hm,r.large,r.range,by exact_mod_cast hg,by exact_mod_cast hd,
    by exact_mod_cast Nat.mul_div_cancel' dvd,one_le_pow₀ (by norm_num),one_le_pow₀ (by norm_num),
    grid_axis_large hm r.large hg r.count (Finset.mem_product.mp r.scale).1,
    Real.one_le_rpow hm r.pos.le,(by simpa using Real.rpow_le_rpow_of_exponent_le hm (show ν ≤ 1 by linarith [r.small])),hH,hK,u,v⟩

theorem cap {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (u : |(k:ℝ)| *M ≤ g*2^i*(2:ℝ)^j*M^ν) (v : |(l:ℝ)| *2^j ≤ (2:ℝ)^i*M^ν) :
    k.natAbs ≤ ⌊M^6⌋₊ ∧ l.natAbs ≤ ⌊M^6⌋₊ := by
  have hK : 1 ≤ |(k:ℝ)| := by rw [← abs_nat_cast];exact_mod_cast Int.natAbs_pos.mpr hk
  have hL : 1 ≤ |(l:ℝ)| := by rw [← abs_nat_cast];exact_mod_cast Int.natAbs_pos.mpr hl
  have hm : 1 ≤ M := by linarith [r.base]
  have a := (r.band hK hL u v).length
  have e : 400*M^3 ≤ M^6 := by
    have he : 400 ≤ M^3 := r.base.trans (le_self_pow₀ hm (by decide))
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ M^3)).trans_eq (by ring)
  constructor
  · apply Nat.le_floor;rw [abs_nat_cast]
    exact (le_mul_of_one_le_right (abs_nonneg _) hL).trans (a.trans e)
  · apply Nat.le_floor;rw [abs_nat_cast]
    exact (le_mul_of_one_le_left (abs_nonneg _) hK).trans (a.trans e)

theorem transverse {k l : ℤ} (v : |(l:ℝ)| *2^j ≤ (2:ℝ)^i*M^ν) :
    l ∈ Finset.Icc (-⌊transverseCutoff M 1 (2^j) g i k⌋) ⌊transverseCutoff M 1 (2^j) g i k⌋ := by
  have hm : 1 ≤ M := by linarith [r.base]
  have ht : Real.pi*M^ν ≤ M := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hm r.small
    rw [←Real.sqrt_eq_rpow] at h1
    have h2 : 4 ≤ √M := Real.le_sqrt_of_sq_le (by linarith [r.base])
    have h3 := Real.mul_self_sqrt (show 0 ≤ M by positivity)
    exact (mul_le_mul Real.pi_lt_four.le h1 (by positivity) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_eq h3)
  have b : |(l:ℝ)| ≤ transverseCutoff M 1 (2^j) g i k := by
    apply le_max_of_le_right
    apply le_max_of_le_right
    rw [Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left v Real.pi_pos.le,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^i by positivity)]
  rw [Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg]
  exact ⟨(neg_le_abs _).trans b,(le_abs_self _).trans b⟩

end LowRange

lemma band_interval (a : ℕ × Bool) (U : Finset ℕ) (hU : ∀ m ∈ U, 0 < m) :
    InBand (bandFiber U a) (bandScale a) := by
  refine ⟨?_,fun m hm => hU _ (Finset.mem_filter.mp hm).1,?_⟩
  · unfold bandScale
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by split <;> norm_num)
  · intro m hm
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hm
    rw [←h']
    exact (subBand_ratio (hU _ h)).2

theorem pair_partition (F : ℕ → ℕ → ℂ) (U V : Finset ℕ) (N : ℕ)
    (hu : ∀ u ∈ U, u ≤ N) (hv : ∀ v ∈ V, v ≤ N) :
    (∑ m ∈ U, ∑ n ∈ V, F m n) =
      ∑ a ∈ bandLabels N, ∑ c ∈ bandLabels N, ∑ m ∈ bandFiber U a, ∑ n ∈ bandFiber V c, F m n := by
  have mem {u : ℕ} (h : u ≤ N) : subBand u ∈ bandLabels N := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) h)),Finset.mem_univ _⟩
  rw [←Finset.sum_fiberwise_of_maps_to (g:=subBand) (t:=bandLabels N) (fun u uu => mem (hu u uu))]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.sum_comm (s:=bandLabels N)]
  apply Finset.sum_congr rfl;intro u _
  exact (Finset.sum_fiberwise_of_maps_to (g:=subBand) (t:=bandLabels N) (fun b bb => mem (hv b bb)) _).symm

end UniformDivisor.Spectral
end
end

/-! ## Low Band -/

section
/-! Partition into signed rectangles. Empty fibers require no scale hypotheses. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set HeathBrown1979 DiAdditiveResearch.Arithmetic

theorem signs_bound {S : Finset ℤ} {N : ℕ} (F : ℤ → ℂ) {E : ℝ}
    (hs : ∀ k ∈ S, k ≠ 0 ∧ k.natAbs ≤ N)
    (h : ∀ (t : ℤ), t=1 ∨ t= -1 → ∀ (U : Finset ℕ), U ⊆ Finset.Icc 1 N →
      (∀ m ∈ U, t*m ∈ S) → ‖∑ m ∈ U, F (t*m)‖ ≤ E) :
    ‖∑ k ∈ S, F k‖ ≤ 2*E := by
  have hp := h 1 (Or.inl rfl) (signedRows S N true) (Finset.filter_subset ..)
    (fun m hm => by simpa [orientedK] using (Finset.mem_filter.mp hm).2)
  have hn := h (-1) (Or.inr rfl) (signedRows S N false) (Finset.filter_subset ..)
    (fun m hm => by simpa [orientedK] using (Finset.mem_filter.mp hm).2)
  rw [signed_rows_total S N F hs,two_mul]
  exact (norm_add_le ..).trans (by simpa only [orientedK,ite_false,ite_true,Bool.false_eq_true,neg_one_mul,one_mul] using add_le_add hn hp)

set_option maxHeartbeats 700000 in
theorem low_band {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : ℝ} {h g i j : ℕ} {W : ℝ → ℂ},
      LowRange M h g i j ν → BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      ∀ U V : Finset ℕ, U ⊆ Finset.Icc 1 ⌊M^6⌋₊ → V ⊆ Finset.Icc 1 ⌊M^6⌋₊ →
      (∀ m ∈ U, (m:ℝ)*M ≤ g*2^i*(2:ℝ)^j*M^ν) →
      (∀ n ∈ V, (n:ℝ)*2^j ≤ (2:ℝ)^i*M^ν) →
      ‖∑ m ∈ U, ∑ n ∈ V, lowBlock W h g i M (2^j) (t*s*m) (t*n)‖ ≤
        D*budget M h*(M^ν)^19 := by
  obtain ⟨E,hE,he⟩ := low_cell hn hn'
  obtain ⟨L,hL,hl⟩ := band_labels_bound hn
  refine ⟨L^2*E,by positivity,?_⟩
  intro M h g i j W r hW hw s t hs ht U V hu hv u v
  have hm : 1 ≤ M := by linarith [r.base]
  have hb : 0 ≤ budget M h := zero_le_one.trans (budget_ge hm)
  let N := ⌊M^6⌋₊
  let T := M^ν
  have ht' : 0 < T := by dsimp [T];positivity
  let B := E*budget M h*T^17
  have hB : 0 ≤ B := by dsimp only [B];positivity
  let F (m n : ℕ) := lowBlock W h g i M (2^j) (t*s*m) (t*n)
  have cell (a c : ℕ × Bool) :
      ‖∑ m ∈ bandFiber U a, ∑ n ∈ bandFiber V c, F m n‖ ≤ B := by
    rcases (bandFiber U a).eq_empty_or_nonempty with hx|⟨m,hx⟩
    · simpa [hx] using hB
    rcases (bandFiber V c).eq_empty_or_nonempty with hy|⟨n,hy⟩
    · simpa [hy] using hB
    have x := band_interval a U (fun _ h => (Finset.mem_Icc.mp (hu h)).1)
    have y := band_interval c V (fun _ h => (Finset.mem_Icc.mp (hv h)).1)
    have lm := (one_le_div (one_pos.trans_le x.lower)).mp (x.bound m hx).1
    have ln := (one_le_div (one_pos.trans_le y.lower)).mp (y.bound n hy).1
    have b := r.band x.lower y.lower ((mul_le_mul_of_nonneg_right lm (by positivity)).trans
      (u _ (Finset.mem_filter.mp hx).1)) ((mul_le_mul_of_nonneg_right ln (by positivity)).trans
      (v _ (Finset.mem_filter.mp hy).1))
    exact he hW hw s t hs ht h g i b x y
  have hcard := hl M (by linarith [r.base])
  change ‖∑ m ∈ U,∑ n ∈ V,F m n‖ ≤ _
  rw [pair_partition F U V N (fun _ h => (Finset.mem_Icc.mp (hu h)).2)
    (fun _ h => (Finset.mem_Icc.mp (hv h)).2)]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun a _ => (norm_sum_le ..).trans
    (Finset.sum_le_sum (fun c _ => cell a c)))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard hB) (by positivity)
    (by positivity)).trans_eq
  dsimp only [B,T];ring

set_option maxHeartbeats 750000 in
theorem low_signed_rectangle {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : ℝ} {h g i j : ℕ} {W : ℝ → ℂ},
      LowRange M h g i j ν → BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) →
      ∀ S P : Finset ℤ, (∀ k ∈ S,k ≠ 0 ∧ |(k:ℝ)| * M ≤ g*2^i*(2:ℝ)^j*M^ν) →
      (∀ l ∈ P,l ≠ 0 ∧ |(l:ℝ)| * 2^j ≤ (2:ℝ)^i*M^ν) →
      ‖∑ k ∈ S, ∑ l ∈ P, lowBlock W h g i M (2^j) k l‖ ≤
        D*budget M h*(M^ν)^19 := by
  obtain ⟨D,hD,H⟩ := low_band hn hn'
  refine ⟨4*D,by positivity,?_⟩
  intro M h g i j W r hW hw S P hu hv
  have hm : 1 ≤ M := by linarith [r.base]
  have hb : 0 ≤ budget M h := zero_le_one.trans (budget_ge hm)
  have h0 : 0 ≤ 4*D*budget M h*(M^ν)^19 := by positivity
  rcases S.eq_empty_or_nonempty with hx|⟨k,hk⟩
  · simpa [hx] using h0
  rcases P.eq_empty_or_nonempty with hy|⟨l,hl⟩
  · simpa [hy] using h0
  let N := ⌊M^6⌋₊
  have hu' (x : ℤ) (hx : x ∈ S) : x ≠ 0 ∧ x.natAbs ≤ N :=
    ⟨(hu _ hx).1,(r.cap (hu _ hx).1 (hv _ hl).1 (hu _ hx).2 (hv _ hl).2).1⟩
  have hv' (x : ℤ) (hx : x ∈ P) : x ≠ 0 ∧ x.natAbs ≤ N :=
    ⟨(hv _ hx).1,(r.cap (hu _ hk).1 (hv _ hx).1 (hu _ hk).2 (hv _ hx).2).2⟩
  rw [show 4*D*budget M h*(M^ν)^19=2*(2*(D*budget M h*(M^ν)^19)) by ring]
  apply signs_bound _ hu'
  intro a ha U hU u
  rw [Finset.sum_comm]
  apply signs_bound _ hv'
  intro t ht V hV v
  rw [Finset.sum_comm]
  have hs : t*a=1 ∨ t*a= -1 := by rcases ha with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num
  have e : t*(t*a)=a := by rw [←mul_assoc];rcases ht with rfl|rfl <;>simp
  have hu'' (m : ℕ) (hm : m ∈ U) : (m:ℝ)*M ≤ g*2^i*(2:ℝ)^j*M^ν := by
    simpa only [Int.cast_mul,Int.cast_natCast,abs_mul,real_sign ha,one_mul,Nat.abs_cast] using (hu _ (u m hm)).2
  have hv'' (n : ℕ) (hn : n ∈ V) : (n:ℝ)*2^j ≤ (2:ℝ)^i*M^ν := by
    simpa only [Int.cast_mul,Int.cast_natCast,abs_mul,real_sign ht,one_mul,Nat.abs_cast] using (hv _ (v n hn)).2
  simpa only [e] using H r hW hw (t*a) t hs ht U V hU hV hu'' hv''

end UniformDivisor.Spectral
end
end

/-! ## Low Portion -/

section
/-! Sum over all low-frequency boxes with nonzero transverse index. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Set Complex HeathBrown1979 DiAdditiveResearch.Arithmetic
open Classical

theorem wide_limit {M : ℝ} {h g : ℕ} (hm : 1 ≤ M) (hh : (h:ℝ) ≤ M^2) (hg : 0 < g) :
    (weilDivisorLimit M h g:ℝ) ≤ 6*M := by
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have h0 := one_pos.trans_le hm
  have h1 : √(4*M+h) ≤ 3*M := Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith only [hh,mul_le_mul_of_nonneg_right hm h0.le,h0]⟩
  have hl := Nat.floor_le (show 0 ≤ 2*√(4*M+h)/(g:ℝ) by positivity)
  exact hl.trans ((div_le_self (by positivity) hg').trans (by linarith))

theorem grid_combine {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {h : ℕ} {B : ℝ}, 400 ≤ M → M ≤ h → (h:ℝ) ≤ M^2 →
    0 ≤ B → ∀ (F : ℕ → ℕ × ℕ → ℂ),
      (∀ g ∈ h.divisors, weilDivisorLimit M h g = 0 → ∀ s, F g s = 0) →
      (∀ g i j, LowRange M h g i j ν → ‖F g (i,j)‖ ≤ B) →
      ‖4*∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g), F g s‖ ≤
        C*h.divisors.card*(M^ν)^2*B := by
  obtain ⟨G,hG,H⟩ := radial_grid_log_budget hn
  refine ⟨4*G,by positivity,?_⟩
  intro M h B hm hh hf hb F hz he
  have hm1 : 1 ≤ M := by linarith
  have total (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), F g s‖ ≤ G*(M^ν)^2*B := by
    have hc := H (weilDivisorLimit M h g) M hm1
      ((wide_limit hm1 hf (Nat.pos_of_mem_divisors hg)).trans (by linarith))
    by_cases hN : 1 ≤ weilDivisorLimit M h g
    · refine (norm_sum_le ..).trans ((Finset.sum_le_sum
        (fun s hs => he g s.1 s.2 ⟨hm,hh,hf,hg,hN,hs,hn,hn'⟩)).trans ?_)
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hb
    · simp only [hz g hg (by omega),Finset.sum_const_zero,norm_zero]
      positivity
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum total))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul];ring

def weakCols (M ν : ℝ) (g i j : ℕ) (k : ℤ) :=
  (Finset.Icc (-⌊transverseCutoff M 1 (2^j) g i k⌋) ⌊transverseCutoff M 1 (2^j) g i k⌋).filter
    (weakMode M (M^ν) g (i,j) k)
def lowRows (M ν H : ℝ) (g i j : ℕ) :=
  (boxFrequencies H).filter (fun k : ℤ => |(k:ℝ)| * M ≤ g*2^i*(2:ℝ)^j*M^ν)
def lowCols (M ν : ℝ) (i j : ℕ) := boxFrequencies ((2:ℝ)^i*M^ν/2^j)

lemma lowCols_mem {M ν : ℝ} {i j : ℕ} {l : ℤ} : l ∈ lowCols M ν i j ↔
    l ≠ 0 ∧ |(l:ℝ)| * 2^j ≤ (2:ℝ)^i*M^ν := by
  rw [lowCols,boxFrequencies,Finset.mem_erase,Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg,
    ←le_div_iff₀ (by positivity),abs_le,neg_le]

theorem exact_low_box {M ν : ℝ} {h g i j : ℕ} (r : LowRange M h g i j ν) (H : ℝ)
    (F : ℤ → ℤ → ℂ) :
    (∑ k ∈ boxFrequencies H, ∑ l ∈ weakCols M ν g i j k,F k l) =
      ∑ k ∈ lowRows M ν H g i j, ∑ l ∈ lowCols M ν i j,F k l := by
  have hg := Nat.pos_of_mem_divisors r.div
  have eq (k l : ℤ) : weakMode M (M^ν) g (i,j) k l ↔
      l ≠ 0 ∧ |(k:ℝ)| * M ≤ g*2^i*(2:ℝ)^j*M^ν ∧ |(l:ℝ)| * 2^j ≤ (2:ℝ)^i*M^ν := by
    simp only [weakMode,boxOscillation,max_le_iff,div_le_iff₀ (by positivity : 0 < (g:ℝ)*2^i*2^j),
      div_le_iff₀ (by positivity : 0 < (2:ℝ)^i),mul_comm (M^ν)]
  unfold lowRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  split
  next hu =>
    have he : weakCols M ν g i j k = lowCols M ν i j := by
      ext l;rw [weakCols,Finset.mem_filter,eq,lowCols_mem]
      exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩,fun h => ⟨r.transverse h.2,h.1,hu,h.2⟩⟩
    rw [he]
  next hu =>
    have he : weakCols M ν g i j k = ∅ := by
      exact Finset.eq_empty_of_forall_notMem (fun l hl => hu ((eq _ _).mp (Finset.mem_filter.mp hl).2).2.1)
    rw [he,Finset.sum_empty]

set_option maxHeartbeats 900000 in
theorem wide_weak {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ} {h : ℕ} {W : ℝ → ℂ}, 400 ≤ M → M ≤ h → (h:ℝ) ≤ M^2 →
    BoxWeight M W → (∀ x, ‖W x‖ ≤ 1) → ∀ Δ : ℝ,
    ‖modePortion W h M Δ 1 (weakMode M (M^ν))‖ ≤ C*h.divisors.card*budget M h*(M^ν)^21 := by
  obtain ⟨D,hD,H⟩ := low_signed_rectangle hn hn'
  obtain ⟨G,hG,sum⟩ := grid_combine hn hn'
  refine ⟨G*D,by positivity,?_⟩
  intro M h W hm hh hf hW hw Δ
  have hm1 : 1 ≤ M := by linarith
  have hb := zero_le_one.trans (budget_ge (f:=h) hm1)
  let F (g : ℕ) (s : ℕ × ℕ) := ∑ k ∈ boxFrequencies (gridCutoff M Δ 1 g s),
    (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ weakCols M ν g s.1 s.2 k,
      frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have hz (g : ℕ) (_ : g ∈ h.divisors) (h0 : weilDivisorLimit M h g = 0) (s : ℕ × ℕ) :
      F g s = 0 := by simp [F,frequencyBlock,h0]
  have b (g i j : ℕ) (r : LowRange M h g i j ν) : ‖F g (i,j)‖ ≤ D*budget M h*(M^ν)^19 := by
    let X := gridCutoff M Δ 1 g (i,j)
    have e := exact_low_box r X (lowBlock W h g i M (2^j))
    dsimp only [F]
    simp only [Finset.mul_sum]
    change ‖∑ k ∈ boxFrequencies X, ∑ l ∈ weakCols M ν g i j k, lowBlock W h g i M (2^j) k l‖ ≤ _
    rw [e]
    exact H r hW hw (lowRows M ν X g i j) (lowCols M ν i j) (fun _ hk => ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1,
      (Finset.mem_filter.mp hk).2⟩) (fun _ hl => lowCols_mem.mp hl)
  exact (sum hm hh hf (show 0 ≤ D*budget M h*(M^ν)^19 by positivity) F hz b).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Density -/

section
/-! The untruncated bilinear logarithmic density for two distinct arguments. -/

noncomputable section
open private HeathBrown1979.summable_ramanujan_log_piece
  from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTermCore
namespace UniformDivisor
open Real Filter MeasureTheory HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped Topology

def density (γ : ℝ) (f : ℕ) (x : ℝ) : ℝ :=
  ramanujanLogSum 0 f * (Real.log x + 2*γ) * (Real.log (x+f) + 2*γ) -
  2 * ramanujanLogSum 1 f * (Real.log x + Real.log (x+f) + 4*γ) +
  4 * ramanujanLogSum 2 f

def full (γ : ℝ) (f : ℕ) (M : ℝ) : ℝ := ∫ x in (1:ℝ)..M, density γ f x

def summand (γ : ℝ) (f : ℕ) (x : ℝ) (q : ℕ) : ℝ :=
  (ramanujanSumReal q f / (q : ℝ)^2) * (factor γ q x * factor γ q (x+f))

theorem density_continuous {x : ℝ} (hx : 0 < x) (γ : ℝ) (f : ℕ) :
    ContinuousAt (density γ f) x := by
  have hf : x + f ≠ 0 := by positivity
  have h := hx.ne'
  unfold density
  fun_prop

theorem density_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (γ : ℝ) (f : ℕ) :
    IntervalIntegrable (density γ f) volume a b :=
  (continuousOn_of_forall_continuousAt fun x (hx : x ∈ Set.Icc a b) =>
    density_continuous (ha.trans_le hx.1) γ f).intervalIntegrable_of_Icc hab

theorem ram_moment {f : ℕ} (hf : 1 ≤ f) (k : ℕ) :
    HasSum (fun q : ℕ =>
      if q = 0 then (0:ℝ) else ramanujanSumReal q f * Real.log (q:ℝ)^k / (q:ℝ)^2)
      (ramanujanLogSum k f) := by
  apply Summable.hasSum
  have hs := summable_sum (s := f.divisors) (fun d hd =>
    (HeathBrown1979.summable_ramanujan_log_piece (k := k) (Nat.pos_of_mem_divisors hd)).1)
  apply hs.congr
  intro q
  by_cases hq : q = 0
  · simp [hq]
  simp only [hq, ↓reduceIte]
  rw [ramanujanSumReal_eq_sum_divisors (by omega) hf, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by split <;> simp

theorem density_series (γ : ℝ) {f : ℕ} (hf : 1 ≤ f) (x : ℝ) :
    HasSum (summand γ f x) (density γ f x) := by
  let A := (Real.log x + 2*γ) * (Real.log (x+f) + 2*γ)
  let B := 2 * (Real.log x + Real.log (x+f) + 4*γ)
  have hs := (((ram_moment hf 0).mul_left A).sub
    ((ram_moment hf 1).mul_left B)).add ((ram_moment hf 2).mul_left 4)
  have hv : A * ramanujanLogSum 0 f - B * ramanujanLogSum 1 f +
      4 * ramanujanLogSum 2 f = density γ f x := by
    unfold A B density
    ring
  rw [hv] at hs
  convert hs using 1
  funext q
  by_cases hq : q = 0
  · simp [hq,summand]
  simp only [hq, ↓reduceIte, summand, factor, A, B]
  ring

theorem density_deviation (f : ℕ) (x : ℝ) :
    density Real.eulerMascheroniConstant f x - sharpDensity f x =
      (ramanujanLogSum 0 f * (Real.log x + 2*Real.eulerMascheroniConstant) -
        2 * ramanujanLogSum 1 f) * (Real.log (x+f) - Real.log x) := by
  unfold density sharpDensity estermannC2 estermannC1 estermannC0
  ring

theorem divisor_majorant {s : ℝ} (hs : s < -1) {f : ℕ} (_hf : 1 ≤ f)
    (U : Finset ℕ) :
    ∑ q ∈ U, ∑ d ∈ f.divisors, (if d ∣ q then (d:ℝ) else 0) * (q:ℝ)^s ≤
      f.divisors.card * ∑' n : ℕ, (n:ℝ)^s := by
  let Z := ∑' n : ℕ, (n:ℝ)^s
  have hz : Summable (fun n : ℕ => (n:ℝ)^s) := Real.summable_nat_rpow.mpr hs
  have row (d : ℕ) (hd : d ∈ f.divisors) :
      ∑ q ∈ U, (if d ∣ q then (d:ℝ) else 0) * (q:ℝ)^s ≤ Z := by
    have hdp := Nat.pos_of_mem_divisors hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdp
    have hd0 : (0:ℝ) < d := by positivity
    let V := U.filter (d ∣ ·)
    have hdiv (q : ℕ) (hq : q ∈ V) : d * (q / d) = q :=
      Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2
    have inj : Set.InjOn (fun q : ℕ => q / d) (V : Set ℕ) := by
      intro a ha b hb e
      exact (hdiv a ha).symm.trans ((congrArg (d * ·) e).trans (hdiv b hb))
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    calc
      _ ≤ ∑ q ∈ V, ((q / d : ℕ):ℝ)^s := by
        refine Finset.sum_le_sum fun q hq => ?_
        have eq : (q:ℝ)^s = (d:ℝ)^s * ((q / d : ℕ):ℝ)^s := by
          rw [← Real.mul_rpow hd0.le (Nat.cast_nonneg _), ← Nat.cast_mul, hdiv q hq]
        have hle := Real.rpow_le_rpow_of_exponent_le hd1 hs.le
        rw [Real.rpow_neg_one] at hle
        rw [eq, ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity)
          ((mul_le_mul_of_nonneg_left hle hd0.le).trans_eq (mul_inv_cancel₀ hd0.ne'))
      _ = ∑ n ∈ V.image (fun q => q / d), (n:ℝ)^s := (Finset.sum_image (f:=fun n : ℕ => (n:ℝ)^s) inj).symm
      _ ≤ Z := hz.sum_le_tsum _ (fun _ _ => by positivity)
  rw [Finset.sum_comm]
  simpa [Z] using Finset.sum_le_sum row

/-- A bound on a finite collection of Ramanujan sums, with no dependence on
the largest modulus or the largest common divisor. -/
theorem ramanujan_majorant {s : ℝ} (hs : s < -1) {f : ℕ} (hf : 1 ≤ f)
    (U : Finset ℕ) :
    ∑ q ∈ U, |ramanujanSumReal q f| * (q:ℝ)^s ≤
      f.divisors.card * ∑' n : ℕ, (n:ℝ)^s := by
  calc
    _ ≤ ∑ q ∈ U, ∑ d ∈ f.divisors, (if d ∣ q then (d:ℝ) else 0) * (q:ℝ)^s := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rcases eq_or_ne q 0 with rfl|h
      · simp only [ramanujanSumReal, ↓reduceIte, abs_zero]
        exact Finset.sum_nonneg fun _ _ => by split <;> positivity
      exact abs_ramanujanSumReal_le (by omega) hf
    _ ≤ _ := divisor_majorant hs hf U

end UniformDivisor
end
end
