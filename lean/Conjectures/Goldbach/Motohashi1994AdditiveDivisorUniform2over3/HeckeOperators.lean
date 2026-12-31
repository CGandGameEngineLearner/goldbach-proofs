import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.PrimePowers
-- SPDX-License-Identifier: Apache-2.0

/-! The Hecke correspondences on the modular surface and their
joint spectral subspaces. -/

/-! ## Horizontal -/

section
/-! Horizontal Fourier coefficients under the two branches of a prime
Hecke correspondence. All integrals here are ordinary interval integrals. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Erdos287.MaassPoincare

def horiz (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0:ℝ)..1, f x * phase (-(n:ℤ)) x

lemma horiz_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    horiz (fun x => f x + g x) n = horiz f n + horiz g n := by
  simp only [horiz,add_mul]
  exact intervalIntegral.integral_add ((hf.mul (phase_continuous _)).intervalIntegrable ..)
    ((hg.mul (phase_continuous _)).intervalIntegrable ..)

lemma horiz_const (f : ℝ → ℂ) (n : ℕ) (c : ℂ) :
    horiz (fun x => c*f x) n = c*horiz f n := by
  simp only [horiz,mul_assoc,intervalIntegral.integral_const_mul]

lemma phase_scale (n p : ℕ) (x : ℝ) :
    phase (-((p*n:ℕ):ℤ)) x = phase (-(n:ℤ)) (p*x) := by
  unfold phase
  push_cast
  congr 1
  ring

lemma no_period {p n : ℕ} (hp : 0 < p) (h : ¬p ∣ n) :
    phase (-(n:ℤ)) (1/(p:ℝ)) ≠ 1 := by
  intro t
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp t
  have ha : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have ep : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : -(n:ℂ) = (p:ℂ)*k := by
    push_cast at hk
    field_simp at hk
    exact hk
  have u : (n:ℤ) = (p:ℤ)*(-k) := by
    have q : (n:ℂ) = (p:ℂ)*(-(k:ℂ)) := by linear_combination -e
    exact_mod_cast q
  exact h (by exact_mod_cast (show (p:ℤ) ∣ (n:ℤ) from ⟨_,u⟩))

lemma periodic_phase {f : ℝ → ℂ} (h : Function.Periodic f 1) (n : ℕ) :
    Function.Periodic (fun x => f x*phase (-(n:ℤ)) x) 1 := by
  intro x
  have e := phase_add_int (-(n:ℤ)) 1 x
  rw [Int.cast_one] at e
  dsimp
  rw [h x,e]

lemma horiz_dilate_nd {f : ℝ → ℂ} (h : Function.Periodic f 1)
    {p n : ℕ} (hp : 0 < p) (hn : ¬p ∣ n) :
    horiz (fun x => f (p*x)) n = 0 := by
  have u : Function.Periodic (fun x => f (p*x)) 1 := by
    intro x
    dsimp only
    rw [mul_add]
    exact h.nat_mul p _
  let F := fun x => f (p*x)*phase (-(n:ℤ)) x
  let t := 1/(p:ℝ)
  have e (x : ℝ) : F (x+t) = F x * phase (-(n:ℤ)) t := by
    have c : (p:ℝ)*t = 1 := by unfold t;field_simp
    unfold F
    rw [mul_add,c,h _,phase_add,mul_assoc]
  have a : (∫ x in (0:ℝ)..1, F (x+t)) = ∫ x in (0:ℝ)..1, F x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ)]
    simpa using (periodic_phase u n).intervalIntegral_add_eq t 0
  simp_rw [e,intervalIntegral.integral_mul_const] at a
  by_contra ne
  exact no_period hp hn (mul_left_cancel₀ ne (a.trans (mul_one _).symm))

lemma horiz_dilate_dvd {f : ℝ → ℂ} (hf : Continuous f) (h : Function.Periodic f 1)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    horiz (fun x => f (p*x)) (p*n) = horiz f n := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  let F := fun x => f x * phase (-(n:ℤ)) x
  have a : (∫ x in (0:ℝ)..(p:ℝ), F x) = (p:ℝ) • ∫ x in (0:ℝ)..1, F x := by
    have e := (periodic_phase h n).intervalIntegral_add_zsmul_eq p 0
      (fun _ _ => (hf.mul (phase_continuous _)).intervalIntegrable ..)
    simpa only [zsmul_eq_mul,Int.cast_natCast,zero_add,mul_one,Complex.real_smul,
      Complex.ofReal_natCast,F] using e
  simp only [horiz,phase_scale]
  change (∫ x in (0:ℝ)..1, F ((p:ℝ)*x)) = _
  rw [intervalIntegral.integral_comp_mul_left F hp0,mul_zero,mul_one,a,inv_smul_smul₀ hp0]

lemma horiz_dilate {f : ℝ → ℂ} (hf : Continuous f) (h : Function.Periodic f 1)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    horiz (fun x => f (p*x)) n = if p ∣ n then horiz f (n/p) else 0 := by
  split_ifs with hn
  · obtain ⟨m,rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ hp,horiz_dilate_dvd hf h hp]
  exact horiz_dilate_nd h hp hn

lemma horiz_translate {f : ℝ → ℂ} (hf : Continuous f) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    horiz (fun x => ∑ j : Fin p, f ((x+j.val)/p)) n = p*horiz f (p*n) := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  let F (x : ℝ) := f (x/p)*phase (-(n:ℤ)) x
  have hF : Continuous F := (hf.comp (continuous_id.div_const _)).mul (phase_continuous _)
  have e (x : ℝ) (j : ℕ) :
      f ((x+j)/p)*phase (-(n:ℤ)) x = F (x+j) := by
    have a := phase_add_int (-(n:ℤ)) j x
    rw [Int.cast_natCast] at a
    unfold F
    rw [a]
  have cut : (∑ j ∈ Finset.range p, ∫ x in (0:ℝ)..1, F (x+j)) =
      ∫ x in (0:ℝ)..(p:ℝ), F x := by
    simp_rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ)]
    simpa using (intervalIntegral.sum_integral_adjacent_intervals (a:=fun i : ℕ => (i:ℝ))
      (n:=p) (μ:=volume) (fun i _ => hF.intervalIntegrable ..))
  have d (x : ℝ) : F x = f (x/p)*phase (-((p*n:ℕ):ℤ)) (x/p) := by
    unfold F
    rw [phase_scale,mul_div_cancel₀ _ hp0]
  unfold horiz
  have eq (x : ℝ) : (∑ j : Fin p, f ((x+j.val)/p)) =
      ∑ j ∈ Finset.range p, f ((x+j)/p) :=
    Fin.sum_univ_eq_sum_range (fun j => f ((x+j)/p)) p
  simp_rw [eq,Finset.sum_mul,e]
  rw [intervalIntegral.integral_finsetSum (f:=fun i : ℕ => fun x : ℝ => F (x+i))
    (fun i _ => (hF.comp (continuous_id.add continuous_const)).intervalIntegrable ..),cut]
  simp_rw [d]
  rw [intervalIntegral.integral_comp_div (fun t => f t * phase (-((p*n:ℕ):ℤ)) t) hp0,
    zero_div,div_self hp0,Complex.real_smul,Complex.ofReal_natCast]

end UniformDivisor.Spectral
end
end

/-! ## Height Hecke -/

section
/-! The normalized prime correspondence on a horocycle. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Erdos287 Erdos287.MaassPoincare Erdos287.SpectralProbe
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke

def dilated (a : ℝ) (u : ℝ → ℂ) (y : ℝ) : ℂ := (√a:ℂ)⁻¹ * u (a*y)

lemma upper_row {p : ℕ} (hp : 0 < p) (j : ℕ) (x y : ℝ) (hy : 0 < y) :
    upperReal hp j • horocyclePoint x y hy =
      horocyclePoint ((x+j)/p) (y/p) (div_pos hy (by positivity)) := by
  apply UpperHalfPlane.ext
  rw [coe_upperReal_smul,div_eq_iff (Nat.cast_ne_zero.mpr hp.ne' : (p:ℂ) ≠ 0)]
  apply Complex.ext <;> simp [horocyclePoint,Complex.mul_re,Complex.mul_im] <;> field_simp

lemma smooth_height (F : smoothL2Domain 1) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F.val n y =
      horiz (fun x => F.val (horocyclePoint x y hy)) n :=
  heightFourierCoefficient_eq _ _ hy

lemma smooth_horizontal (F : smoothL2Domain 1) {p : ℕ} (hp : p.Prime)
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (smoothHeckeCorrespondence one_pos hp.pos F).val n y =
      (√(p:ℝ):ℂ)⁻¹ * ((if p ∣ n then heightFourierCoefficient F.val (n/p:ℕ) (p*y) else 0)
        + (p:ℂ) * heightFourierCoefficient F.val (p*n:ℕ) (y/p)) := by
  let y₁ := (p:ℝ)*y
  let y₂ := y/(p:ℝ)
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have a := mul_pos pp hy
  have b := div_pos hy pp
  let f := fun x => F.val (horocyclePoint x y₁ a)
  let g := fun x => F.val (horocyclePoint x y₂ b)
  have hf : Continuous f := F.property.2.1.continuous.comp (horocyclePoint_continuous a)
  have hg : Continuous g := F.property.2.1.continuous.comp (horocyclePoint_continuous b)
  have hper : Function.Periodic f 1 := horocycleRow_periodic F.val
    (fun z => by simpa using smooth_horizontal_periodic F 1 z) a
  let u := fun x : ℝ => f (p*x)
  let v := fun x : ℝ => ∑ j : Fin p, g ((x+j.val)/p)
  have hu : Continuous u := by unfold u;fun_prop
  have hv : Continuous v := by unfold v;fun_prop
  have e (x : ℝ) :
      (smoothHeckeCorrespondence one_pos hp.pos F).val (horocyclePoint x y hy) =
      (√(p:ℝ):ℂ)⁻¹ * (u x + v x) := by
    rw [smoothHeckeCorrespondence_val _ hp (Nat.coprime_one_right _)]
    simp only [normalisedPrimeFunction,primeFunction,dilationFunction,dilation_horocyclePoint,
      upperSum,upper_row,u,v,f,g,y₁,y₂]
  rw [smooth_height _ _ hy,smooth_height _ _ a,smooth_height _ _ b]
  simp_rw [e]
  rw [horiz_const,horiz_add hu hv]
  exact congrArg (fun z => (√(p:ℝ):ℂ)⁻¹ * z)
    (congrArg₂ (· + ·) (horiz_dilate hf hper hp.pos n) (horiz_translate hg hp.pos n))

theorem normalized_height (F : smoothL2Domain 1) {p : ℕ} (hp : p.Prime)
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (smoothHeckeCorrespondence one_pos hp.pos F).val n y =
      (if p ∣ n then dilated p (heightFourierCoefficient F.val (n/p:ℕ)) y else 0) +
        dilated (p:ℝ)⁻¹ (heightFourierCoefficient F.val (p*n:ℕ)) y := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h : (√(p:ℝ):ℂ)^2 = p := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt pp.le,Complex.ofReal_natCast]
  have e : (√(p:ℝ):ℂ)⁻¹ * (p:ℂ) = (√(p:ℝ):ℂ) := by
    rw [← show (√(p:ℝ):ℂ)^2 = (p:ℂ) from h,sq,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos pp).ne')]
  rw [smooth_horizontal _ hp _ hy,mul_add,←mul_assoc,e]
  simp only [dilated,Real.sqrt_inv,Complex.ofReal_inv,inv_inv,inv_mul_eq_div]
  split <;> simp_all only [zero_div]

end UniformDivisor.Spectral
end
end

/-! ## Probe Hecke -/

section
/-! Hecke action on the scaled Poincaré vectors. The square root
in the seed cancels the Jacobian and the Hecke normalization. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.PoincareBound Erdos287.MaassPoincare Erdos287.SpectralProbe
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke
open scoped ComplexConjugate

abbrev Surface := Lp ℂ 2 (quotientArea 1)

def primeOp {p : ℕ} (hp : p.Prime) : Surface →L[ℂ] Surface :=
  heckeCorrespondence one_pos hp.pos

theorem primeOp_self {p : ℕ} (hp : p.Prime) : IsSelfAdjoint (primeOp hp) :=
  heckeCorrespondence_isSelfAdjoint one_pos hp.pos (Nat.coprime_one_right _)

structure Probe where
  g : ℝ → ℂ
  continuous : Continuous g
  l : ℝ
  u : ℝ
  positive : 0 < l
  cut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ u

namespace Probe
variable (P : Probe)

def series (n : ℕ) : Surface :=
  if hn : 0 < n then
    poincareL2 one_pos n (sqrtProfile_continuous P.continuous n)
      (div_pos P.positive (by positivity : (0:ℝ) < n))
      (fun _ h => sqrtProfile_heightSupport (by positivity : 0 < (n:ℝ)) P.cut h)
  else 0

def term (n : ℕ) (v : ℝ → ℂ) (y : ℝ) :=
  (1/y^2:ℝ) • (sqrtProfile P.g n y * conj (v y))

lemma integrable {n : ℕ} (hn : 0 < n) {v : ℝ → ℂ} (hv : ContinuousOn v (Ioi 0)) :
    IntegrableOn (P.term n v) (Ioi (0:ℝ)) := by
  have hp : 0 < P.l/n := div_pos P.positive (by positivity)
  have hs : Function.support (P.term n v) ⊆ Icc (P.l/n) (P.u/n) := by
    intro y hy
    apply sqrtProfile_heightSupport (by positivity : (0:ℝ) < n) P.cut
    intro e
    exact hy (by simp [term,e])
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply ContinuousOn.integrableOn_Icc
  have hxy : Icc (P.l/n) (P.u/n) ⊆ Ioi (0:ℝ) := fun _ h => hp.trans_le h.1
  refine ContinuousOn.smul (continuousOn_const.div (continuousOn_id.pow 2) ?_)
    ((sqrtProfile_continuous P.continuous n).continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn (hv.mono hxy)))
  exact fun _ h => pow_ne_zero _ (hp.trans_le h.1).ne'

lemma continuous_dilated {a : ℝ} (ha : 0 < a) {v : ℝ → ℂ} (hv : ContinuousOn v (Ioi 0)) :
    ContinuousOn (dilated a v) (Ioi 0) :=
  continuousOn_const.mul (hv.comp (continuousOn_const.mul continuousOn_id)
    (fun _ h => mul_pos ha h))

lemma pairing (F : smoothL2Domain 1) {n : ℕ} (hn : 0 < n) :
    inner ℂ (smoothL2Embedding 1 F) (P.series n) =
      ∫ y in Ioi 0, P.term n (heightFourierCoefficient F.val n) y := by
  rw [series,dite_eq_left hn]
  exact continuousSurfaceVector_inner_poincare one_pos F.property.2.1.continuous
    F.property.1 F.property.2.2 _ _ _ _

lemma scale {a : ℝ} (ha : 0 < a) (m n : ℕ) (he : (m:ℝ)*a = n) (v : ℝ → ℂ) :
    (∫ y in Ioi 0, P.term n (dilated a v) y) = ∫ y in Ioi 0, P.term m v y := by
  have h0 : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 : (√a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos ha).ne'
  have h2 : (√a:ℂ)^2 = a := by rw [←Complex.ofReal_pow,Real.sq_sqrt ha.le]
  have e (y : ℝ) (hy : 0 < y) :
      P.term n (dilated a v) y = a • P.term m v (a*y) := by
    have y0 : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    simp only [term,sqrtProfile,dilated,Real.sqrt_mul ha.le,←mul_assoc (m:ℝ) a,he,
      Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_mul,map_mul,map_inv₀,Complex.conj_ofReal]
    field_simp
    rw [h2]
    ring
  calc
    _ = ∫ y in Ioi 0, a • P.term m v (a*y) :=
        setIntegral_congr_fun measurableSet_Ioi (fun _ hy => e _ hy)
    _ = _ := by
      rw [integral_smul,integral_comp_mul_left_Ioi (P.term m v) 0 ha,
        mul_zero,smul_inv_smul₀ ha.ne']

theorem paired_prime (F : smoothL2Domain 1) {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    inner ℂ (primeOp hp (smoothL2Embedding 1 F)) (P.series n) =
      inner ℂ (smoothL2Embedding 1 F) ((if p ∣ n then P.series (n/p) else 0)+P.series (p*n)) := by
  have pp := hp.pos
  have pp' := (show 0 < (p:ℝ) by positivity)
  have prim : primeOp hp (smoothL2Embedding 1 F) =
      smoothL2Embedding 1 (smoothHeckeCorrespondence one_pos hp.pos F) :=
    (smoothHeckeCorrespondence_embedding _ _ _).symm
  let D := fun m : ℕ => heightFourierCoefficient F.val m
  have dc (m : ℕ) : ContinuousOn (D m) (Ioi 0) :=
    (heightFourierCoefficient_contDiffOn F.property.2.1 _).continuousOn
  let v := if p ∣ n then dilated p (D (n/p)) else (0:ℝ → ℂ)
  let u := dilated (p:ℝ)⁻¹ (D (p*n))
  have hc : ContinuousOn v (Ioi 0) := by
    unfold v
    split
    · exact continuous_dilated pp' (dc _)
    · exact continuousOn_const
  have hd : ContinuousOn u (Ioi 0) := continuous_dilated (inv_pos.mpr pp') (dc _)
  have e (y : ℝ) (hy : 0 < y) :
      P.term n (heightFourierCoefficient (smoothHeckeCorrespondence one_pos hp.pos F).val n) y =
      P.term n v y + P.term n u y := by
    simp only [term,normalized_height F hp n hy,v,u,D]
    split <;> simp only [Pi.zero_apply,map_add,mul_add,smul_add]
  rw [prim,P.pairing _ hn,inner_add_right,P.pairing _ (Nat.mul_pos pp hn)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hy => e _ hy),
    integral_add (P.integrable hn hc) (P.integrable hn hd)]
  congr 1
  · unfold v
    by_cases t : p ∣ n
    · rw [ite_eq_left t,ite_eq_left t,P.pairing _ (pos_quotient hn t)]
      exact P.scale pp' _ _ (by exact_mod_cast Nat.div_mul_cancel t) _
    · simp [t,term]
  · exact P.scale (inv_pos.mpr pp') _ _ (by push_cast;field_simp) _

theorem prime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    primeOp hp (P.series n) = (if p ∣ n then P.series (n/p) else 0) + P.series (p*n) := by
  apply ext_inner_left ℂ
  intro u
  refine (smoothL2Embedding_denseRange one_pos).induction_on u ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro F
  exact ((primeOp_self hp).isSymmetric _ _).symm.trans (P.paired_prime F hp hn)

end Probe
end UniformDivisor.Spectral
end
end

/-! ## Probe Family -/

section
/-! A countable family of compact height tests separates the entire
real Laplace spectrum. No choice of a basis of Maass forms is needed. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralProbe
open Erdos287.KuznetsovRadial Erdos287.SpectralResolution

def baseProbe : Probe where
  g := scaledProbe 10000
  continuous := scaledProbe_continuous _
  l := 10000
  u := 2 * 10000
  positive := by norm_num
  cut _ := scaledProbe_support (by norm_num)

def chirp (n : ℕ) : Probe where
  g := chirpedProbe ((n:ℝ)/2) (1/1000)
  continuous := chirpedProbe_continuous _ (by norm_num)
  l := 1/1000
  u := 2*(1/1000)
  positive := by norm_num
  cut _ := chirpedProbe_support _ (by norm_num)

lemma detect_probe {X : Type*} [TopologicalSpace X] [CompactSpace X] (p : C(X,ℝ)) (r : X)
    (hb : nAtiveProbeProfile p baseProbe.g r = 0)
    (hc : ∀ n, nAtiveProbeProfile p (chirp n).g r = 0) : False := by
  change nAtiveProbeProfile p (scaledProbe 10000) r = 0 at hb
  rcases le_total (p r) (1/4) with t|t
  · rw [nAtiveProbeProfile_exceptional _ t (by norm_num),Complex.ofReal_eq_zero] at hb
    exact (SpectralGap.besselAverage_pos_all _ (by norm_num : (0:ℝ) < 10000)).ne' hb
  let x := √(p r-1/4)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have b : 0 < 1/Real.cosh (Real.pi*x) := one_div_pos.mpr (Real.cosh_pos _)
  rcases le_total x 10 with h|h
  · rw [nAtiveProbeProfile_low_regular p t] at hb
    have a := regularAverage_weight_lower (show |x| ≤ 10 by rwa [abs_of_nonneg hx])
    change (regularAverage x 10000:ℂ) = 0 at hb
    rw [hb,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at a
    exact b.not_ge a
  let n := ⌊2*x⌋₊
  have hn : |(n:ℝ)/2-x| ≤ 1/2 := by
    have l := Nat.floor_le (show 0 ≤ 2*x by positivity)
    have u := Nat.lt_floor_add_one (2*x)
    unfold n
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e := hc n
  change nAtiveProbeProfile p (chirpedProbe ((n:ℝ)/2) (1/1000)) r = 0 at e
  rw [nAtiveProbeProfile_high_regular p _ t] at e
  have a := highPhysicalAverage_weight_lower h (by positivity) hn
  change highPhysicalAverage x ((n:ℝ)/2) = 0 at e
  rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at a
  exact b.not_ge a

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Probe.operator (P : Probe) (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :=
  complexContinuousCalculus R hR (nAtiveProbeProfile (operatorCoordinate R) P.g)

lemma probe_separates (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (v : H)
    (h : ∀ P : Probe, P.operator R hR v = 0) : v = 0 := by
  let μ := scalarMeasure R hR v
  let F (P : Probe) := nAtiveProbeProfile (operatorCoordinate R) P.g
  have van (P : Probe) : ∀ᵐ t ∂μ, F P t = 0 := by
    have a := complexContinuousCalculus_norm_sq R hR (F P) v
    change ‖P.operator R hR v‖^2 = ∫ t, ‖F P t‖^2 ∂μ at a
    rw [h P,norm_zero,zero_pow (by decide : 2 ≠ 0)] at a
    have hin : Integrable (fun t => ‖F P t‖^2) μ :=
      ((F P).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have z := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖F P t‖) hin).mp a.symm
    filter_upwards [z] with t ht
    simpa using ht
  have no : ∀ᵐ _t ∂μ, False := by
    filter_upwards [van baseProbe,ae_all_iff.mpr (fun n => van (chirp n))] with t hb hc
    exact detect_probe (operatorCoordinate R) t hb hc
  have e : μ Set.univ = 0 := by simpa [ae_iff] using no
  have a := scalarMeasure_mass R hR v
  change μ.real Set.univ = ‖v‖ ^ 2 at a
  simpa [Measure.real,e] using a.symm

end UniformDivisor.Spectral
end
end

/-! ## Maass Recurrence -/

section
/-! The Hecke recurrence on the full projected spectral vector.
This retains continuous as well as cuspidal spectrum. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralProbe
open Erdos287.KuznetsovRadial Erdos287.SpectralResolution Erdos287.PoincareBound
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.MaassPoincare.Conjugation
open BlueMod.FI

def coeff (T : ℝ) (m : ℤ) : Surface :=
  if h : m ≠ 0 then bandRadialCoefficient one_pos T m h else 0

def band (T : ℝ) : Surface →L[ℂ] Surface :=
  surfaceSpectralProjection one_pos (Icc 0 T) measurableSet_Icc

lemma primeOp_resolvent {p : ℕ} (hp : p.Prime) :
    Commute (surfaceResolvent (N:=1) one_pos) (primeOp hp) := by
  apply ContinuousLinearMap.ext
  intro u
  exact surfaceResolvent_heckeCorrespondence one_pos hp.pos u

lemma primeOp_band {p : ℕ} (hp : p.Prime) (T : ℝ) :
    Commute (bandLaplacian (N:=1) one_pos T) (primeOp hp) := by
  apply ContinuousLinearMap.ext
  intro u
  exact surfaceBorelCalculus_commuting one_pos _ (primeOp_resolvent hp) (spectralBandMoment T) u

lemma Probe.project (P : Probe) (T : ℝ) {n : ℕ} (hn : 0 < n) :
    P.operator (bandLaplacian one_pos T) (bandLaplacian_isSelfAdjoint one_pos T)
      (coeff T n) = band T (P.series n) := by
  have ne : (n:ℤ) ≠ 0 := by omega
  rw [coeff,dite_eq_left ne,Probe.series,dite_eq_left hn,band]
  have h := band_project_scaledPoincare_eq_nAtive_calculus one_pos T n ne
    P.continuous P.positive P.cut
    (div_pos P.positive (by positivity : (0:ℝ) < (n:ℤ).natAbs))
    (fun y h => sqrtProfile_heightSupport (by positivity : 0 < ((n:ℤ).natAbs:ℝ)) P.cut h)
    (N:=1)
  simpa only [Int.natAbs_natCast,Probe.operator] using h.symm

set_option maxHeartbeats 800000 in
theorem prime_coeff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (T : ℝ) :
    primeOp hp (coeff T n) =
      (if p ∣ n then coeff T (n/p:ℕ) else 0) + coeff T (p*n:ℕ) := by
  apply sub_eq_zero.mp
  apply probe_separates (bandLaplacian one_pos T) (bandLaplacian_isSelfAdjoint one_pos T)
  intro P
  let M := bandLaplacian (N:=1) one_pos T
  let V := P.operator M (bandLaplacian_isSelfAdjoint one_pos T)
  have c : Commute V (primeOp hp) := complexContinuousCalculus_commute _ _ _ (primeOp_band hp T) _
  have d : V (primeOp hp (coeff T n)) = primeOp hp (V (coeff T n)) :=
    congrArg (fun f : Surface →L[ℂ] Surface => f (coeff T n)) c.eq
  have a : primeOp hp (band T (P.series n)) = band T (primeOp hp (P.series n)) :=
    (surfaceSpectralProjection_commuting _ _ (primeOp_resolvent hp) _ _ _).symm
  have e : V (if p ∣ n then coeff T (n/p:ℕ) else 0) =
      band T (if p ∣ n then P.series (n/p) else 0) := by
    split_ifs with hd
    · exact P.project T (pos_quotient hn hd)
    · rw [map_zero,map_zero]
  change V _ = _
  rw [map_sub,d,map_add,e]
  unfold V M
  rw [P.project T hn,P.project T (Nat.mul_pos hp.pos hn),a,P.prime hp hn,map_add,sub_self]

def rootRho {y : ℝ} (hy : 0 ≤ y) : BoundedBorelFunction ℝ where
  toFun r := √(rho y r)
  measurable := (measurable_rho y).sqrt
  bound := 1
  norm_le r := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (rho_le_one hy r)

def weighted (T : ℝ) {y : ℝ} (hy : 0 ≤ y) (m : ℤ) : Surface :=
  surfaceBorelCalculus one_pos (rootRho hy) (coeff T m)

theorem prime_weighted {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (T : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    primeOp hp (weighted T hy n) =
      (if p ∣ n then weighted T hy (n/p:ℕ) else 0) + weighted T hy (p*n:ℕ) := by
  unfold weighted
  rw [← surfaceBorelCalculus_commuting one_pos _ (primeOp_resolvent hp),prime_coeff hp hn,
    map_add]
  split <;> simp

lemma singleton_eq {m : ℤ} (hm : m ≠ 0) (T : ℝ)
    (h : ∀ n ∈ ({m}:Finset ℤ), n ≠ 0) :
    bandCoefficientVector (N:=1) one_pos T {m} BlueMod.FI.one h = coeff T m := by
  have hs : ({m}:Finset ℤ).attach = {⟨m,Finset.mem_singleton_self m⟩} := by
    ext n
    simp only [Finset.mem_attach,Finset.mem_singleton,Subtype.ext_iff,true_iff]
    exact Finset.mem_singleton.mp n.2
  rw [bandCoefficientVector,← Finset.attach_eq_univ,hs,Finset.sum_singleton]
  simp [coeff,hm,BlueMod.FI.one]

theorem maassRow_norm {m : ℤ} (hm : m ≠ 0) (T : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    maassRow m T y = ‖weighted T hy m‖^2 := by
  have hs : ∀ n ∈ ({m} : Finset ℤ), n ≠ 0 := by simpa using hm
  rw [maassRow,massM,BlueMod.FI.KuzOpp.specModel_mu (R:=1) rfl one_pos _ _ hs,
    singleton_eq hm T hs,weighted,surfaceBorelCalculus_norm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r => (Real.sq_sqrt (rho_nonneg hy r)).symm)

theorem maassRow_neg {m : ℤ} (hm : m ≠ 0) (T : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    maassRow (-m) T y = maassRow m T y := by
  rw [maassRow_norm (neg_ne_zero.mpr hm) T hy,maassRow_norm hm T hy]
  unfold weighted coeff
  rw [dite_eq_left (neg_ne_zero.mpr hm),dite_eq_left hm,bandRadialCoefficient_conjugate,
    surfaceBorelCalculus_conjugate,conjugate_norm]

end UniformDivisor.Spectral
end
end

/-! ## Vector Ladder -/

section
/-! Cauchy inequality for a self-adjoint Hecke correspondence. -/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Real BlueMod.FI

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vector_cross {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {v : ℕ → H}
    (hz : A (v 0) = v 1) (hs : ∀ k, A (v (k+1)) = v k + v (k+2)) :
    ∀ k : ℕ, ‖v (k+1)‖^2 = ‖v 0‖^2 + (inner ℂ (v k) (v (k+2))).re := by
    intro k
    induction k with
    | zero =>
      have e : inner ℂ (A (v 0)) (v 1) = inner ℂ (v 0) (A (v 1)) :=
        ha.isSymmetric _ _
      rw [hz,hs 0,inner_add_right] at e
      rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ)]
      exact congrArg Complex.re e
    | succ k ih =>
      have e : inner ℂ (A (v (k+1))) (v (k+2)) =
          inner ℂ (v (k+1)) (A (v (k+2))) := ha.isSymmetric _ _
      rw [hs k,hs (k+1),inner_add_right,inner_add_left] at e
      have a := congrArg Complex.re e
      have re (u : H) : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
      simp only [Complex.add_re,re,show k+1+2=k+3 by omega] at a
      change ‖v (k+2)‖^2 = ‖v 0‖^2 + (inner ℂ (v (k+1)) (v (k+3))).re
      linarith only [ih,a]

theorem vector_ladder {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {v : ℕ → H}
    (hz : A (v 0) = v 1) (hs : ∀ k, A (v (k+1)) = v k + v (k+2)) :
    Ladder (fun k => ‖v k‖) := by
  have hh := vector_cross ha hz hs
  intro k
  exact (hh k).trans_le (add_le_add le_rfl ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)))

end

theorem maassRow_ladder (T : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    PrimeLadders (fun m => √(maassRow m T y)) := by
  intro p n hp hn hd
  let v (k : ℕ) := weighted T hy (p^k*n:ℕ)
  have vz : primeOp hp (v 0) = v 1 := by
    simp only [v,pow_zero,one_mul,prime_weighted hp hn,ite_eq_right hd,zero_add,pow_one]
  have pp := hp.pos
  have vs (k : ℕ) : primeOp hp (v (k+1)) = v k + v (k+2) := by
    have u : 0 < p^(k+1)*n := by positivity
    have a : p^(k+1)*n = p*(p^k*n) := by ring
    have b : p ∣ p^(k+1)*n := by rw [a];exact dvd_mul_right ..
    unfold v
    rw [prime_weighted hp u,ite_eq_left b,show p^(k+1)*n/p=p^k*n by
      rw [a,Nat.mul_div_cancel_left _ pp],show p*(p^(k+1)*n)=p^(k+2)*n by ring]
  have e : (fun k : ℕ => √(maassRow (p^k*n:ℕ) T y)) = (fun k => ‖v k‖) := by
    funext k
    rw [maassRow_norm (by positivity) T hy,Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  exact vector_ladder (primeOp_self hp) vz vs

lemma maassRow_compare {y : ℝ} (hy : 1 ≤ y) (m : ℤ) (T : ℝ) :
    maassRow m T y ≤ y^3 * maassRow m T 1 := by
  let μ := specModel.μ 1 {m} BlueMod.FI.one T
  have : IsFiniteMeasure μ := specModel.finite _ _ _ _
  have h : Integrable (rho 1) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (measurable_rho 1).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun r => by
      rw [Real.norm_of_nonneg (rho_nonneg zero_le_one r)];exact rho_le_one zero_le_one r)
  unfold maassRow massM
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall (rho_nonneg (zero_le_one.trans hy)))
    (h.const_mul _) (Filter.Eventually.of_forall (fun r => by simpa using rho_dil one_pos hy r))

theorem maass_power (H : LocalMaass) : MaassPower := by
  intro ε he he'
  obtain ⟨C,hC,h⟩ := mside_maass he he'
  obtain ⟨D,hD,d⟩ := tau_bound (show 0 < ε/4 by positivity)
  refine ⟨2*C*D^2,by positivity,?_⟩
  intro m T y hm hy
  have y0 := (one_pos.trans_le hy).le
  have u : WeilEnergy (fun n => maassRow n T y) y ε C := by
    intro n hn
    simpa only [maassRow,Int.natAbs_natCast,Nat.gcd_one_left,Nat.cast_one,one_mul,div_one]
      using h 1 n T y one_pos (by omega : (n:ℤ) ≠ 0) hy
  have e : maassRow m T y = maassRow (m.natAbs:ℤ) T y := by
    rcases Int.natAbs_eq m with a|a
    · rw [← a]
    · rw [show (m.natAbs:ℤ) = -m by omega,maassRow_neg hm T y0]
  rw [e]
  exact uniform_energy he he' hC hD d hy (fun n => massM_nonneg _ _ _ _ _ y0)
    u (maassRow_ladder T y0) ((H T).mono (by positivity : 0 ≤ y^3)
      (fun i _ => maassRow_compare hy i T)) _ (Int.natAbs_pos.mpr hm)

end UniformDivisor.Spectral
end
end

/-! ## Row Mass -/

section
/-! A sharp bound for both branches of the prime correspondence on a horocycle. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke

lemma mean_dilation {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ} (hf : Continuous f)
    (h : Function.Periodic f 1) :
    (∫ x in (0:ℝ)..1, f (p*x)) = ∫ x in (0:ℝ)..1, f x := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have a : (∫ x in (0:ℝ)..(p:ℝ), f x) = (p:ℝ) • ∫ x in (0:ℝ)..1, f x := by
    have e := h.intervalIntegral_add_zsmul_eq p 0 (fun _ _ => hf.intervalIntegrable ..)
    simpa only [zsmul_eq_mul,Int.cast_natCast,zero_add,mul_one,smul_eq_mul] using e
  rw [intervalIntegral.integral_comp_mul_left f hp0,mul_zero,mul_one,a,inv_smul_smul₀ hp0]

lemma mean_branches {p : ℕ} (hp : 0 < p) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, ∑ j : Fin p, g ((x+j.val)/p)) =
      (p:ℝ) * ∫ x in (0:ℝ)..1, g x := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  let F (x : ℝ) := g (x/p)
  have hF : Continuous F := hg.comp (continuous_id.div_const _)
  have eq (x : ℝ) : (∑ j : Fin p, g ((x+j.val)/p)) = ∑ j ∈ Finset.range p, F (x+j) :=
    Fin.sum_univ_eq_sum_range (fun j => F (x+j)) p
  have cut : (∑ j ∈ Finset.range p, ∫ x in (0:ℝ)..1, F (x+j)) =
      ∫ x in (0:ℝ)..(p:ℝ), F x := by
    simp_rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ)]
    simpa using (intervalIntegral.sum_integral_adjacent_intervals (a:=fun i : ℕ => (i:ℝ))
      (n:=p) (μ:=volume) (fun i _ => hF.intervalIntegrable ..))
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (f:=fun i : ℕ => fun x : ℝ => F (x+i))
    (fun i _ => (hF.comp (continuous_id.add continuous_const)).intervalIntegrable ..),cut]
  unfold F
  rw [intervalIntegral.integral_comp_div g hp0,zero_div,div_self hp0,smul_eq_mul]

lemma prime_branch_sq {p : ℕ} (hp : 0 < p) (u : ℂ) (w : Fin p → ℂ) :
    ‖(√(p:ℝ):ℂ)⁻¹ * (u + ∑ j, w j)‖^2 ≤
      2*((p:ℝ)⁻¹*‖u‖^2 + ∑ j, ‖w j‖^2) := by
  have h : ‖∑ j, w j‖^2 ≤ (p:ℝ) * ∑ j, ‖w j‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin p => (1:ℝ)) (fun i => ‖w i‖)
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u (∑ j, w j)) 2
  have b : ‖u + ∑ j, w j‖^2 ≤ 2*(‖u‖^2+(p:ℝ)*(∑ j, ‖w j‖^2)) := by
    nlinarith only [a,h,sq_nonneg (‖u‖-‖∑ j, w j‖)]
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (p:ℝ)⁻¹)).trans_eq
    (by field_simp)

lemma mean_prime {p : ℕ} (hp : 0 < p) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : Function.Periodic f 1) :
    (∫ x in (0:ℝ)..1, ‖(√(p:ℝ):ℂ)⁻¹ *
      (f (p*x) + ∑ j : Fin p, g ((x+j.val)/p))‖^2) ≤
      2*((p:ℝ)⁻¹*(∫ x in (0:ℝ)..1, ‖f x‖^2) + (p:ℝ)*(∫ x in (0:ℝ)..1, ‖g x‖^2)) := by
  let v := fun x : ℝ => ∑ j : Fin p, ‖g ((x+j.val)/p)‖^2
  let u := fun x : ℝ => (p:ℝ)⁻¹*‖f (p*x)‖^2
  have hv : Continuous v := by unfold v;fun_prop
  have hu : Continuous u := by unfold u;fun_prop
  calc
    _ ≤ ∫ x in (0:ℝ)..1, 2*(u x + v x) := by
      apply intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) ..)
        ((continuous_const.mul (hu.add hv)).intervalIntegrable ..)
      exact fun x _ => prime_branch_sq hp _ (fun j => g ((x+j.val)/p))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hu.intervalIntegrable ..)
        (hv.intervalIntegrable ..)]
      unfold u v
      rw [intervalIntegral.integral_const_mul,mean_dilation (f:=fun t => ‖f t‖^2) hp (hf.norm.pow 2)
        (fun x => by simp only [h x]),mean_branches (g:=fun t => ‖g t‖^2) hp (hg.norm.pow 2)]

end UniformDivisor.Spectral
end
end

/-! ## Strip Mass -/

section
/-! Separate the modular surface into a compact core and a rectangular cusp.
The core restriction is compact on each bounded Laplace band. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke
open Erdos287.MaassPoincare.SmallBandCompactness
open scoped Pointwise

def stripTail (b : ℝ) := rectangle (Ioo (-(1/2:ℝ)) (1/2)) (Ioi b)

def stripMass (F : smoothL2Domain 1) (y : ℝ) :=
  (∫ x in (0:ℝ)..1, ‖F.val (UpperHalfPlane.ofComplex ⟨x,y⟩)‖^2)/y^2

abbrev Cell := Lp ℂ 2 (volume.restrict (congruenceDomain 1))
def cutMap (b : ℝ) : Surface →L[ℂ] Cell :=
  (domainCoreCut one_pos _ (isCompact_congruenceCore one_pos b).measurableSet).comp
    (surfaceDomainInclusion 1).toContinuousLinearMap

lemma modular_inv (F : smoothL2Domain 1) (g : effectiveModular) (z : UpperHalfPlane) :
    F.val (g • z) = F.val z :=
  F.property.1 ⟨g,by rw [effectiveGamma0_one];trivial⟩ z

lemma modular_mass (F : smoothL2Domain 1) :
    IntegrableOn (fun z => ‖F.val z‖^2) ModularGroup.fdo ∧
    ‖smoothL2Embedding 1 F‖^2 = ∫ z in ModularGroup.fdo, ‖F.val z‖^2 := by
  let q : CongruenceCoset 1 := congruenceClass 1
  have hmass : IntegrableOn (fun z => ‖F.val z‖^2) (congruenceDomain 1) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hq : q.out • ModularGroup.fdo ⊆ congruenceDomain 1 := subset_iUnion
    (fun v : CongruenceCoset 1 => v.out • ModularGroup.fdo) q
  constructor
  · have e := (integrable_cell_pullback_iff q.out ModularGroup.fdo
      (fun z => ‖F.val z‖^2)).mpr (hmass.mono_set hq)
    simpa only [modular_inv] using e
  · let := congruenceCoset_one_subsingleton
    rw [smoothL2Embedding_norm_sq_integral,integral_congruenceDomain_eq_tsum hmass,
      tsum_eq_single q (fun r hr => False.elim (hr (Subsingleton.elim r q)))]
    simp only [modular_inv]

lemma stripTail_sub {b : ℝ} (hb : 2 ≤ b) : stripTail b ⊆ ModularGroup.fdo := by
  intro z hz
  exact modularHighStrip_subset_fdo ⟨hz.1,hb.trans (le_of_lt hz.2)⟩

lemma modular_cut_le (F : smoothL2Domain 1) (b : ℝ) :
    (∫ z in ModularGroup.fdo ∩ {z | z.im ≤ b}, ‖F.val z‖^2) ≤ ‖cutMap b (smoothL2Embedding 1 F)‖^2 := by
  let q : CongruenceCoset 1 := congruenceClass 1
  let D := ModularGroup.fdo ∩ {z : UpperHalfPlane | z.im ≤ b}
  have hD : q.out • D ⊆ congruenceCore 1 b ∩ congruenceDomain 1 := by
    rintro z ⟨w,hw,rfl⟩
    exact ⟨mem_iUnion.mpr ⟨q,w,⟨ModularGroup.fdo_subset_fd hw.1,hw.2⟩,rfl⟩,
      mem_iUnion.mpr ⟨q,w,hw.1,rfl⟩⟩
  have hmass : IntegrableOn (fun z => ‖F.val z‖^2) (congruenceDomain 1) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hi := integral_cell_pullback q.out D (fun z => ‖F.val z‖^2)
  simp only [modular_inv] at hi
  simp only [cutMap,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
    surfaceDomainInclusion_smooth,domainCoreCut_smooth_norm_sq]
  exact hi.trans_le (setIntegral_mono_set (hmass.mono_set inter_subset_right)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hD))

lemma stripMass_horo (F : smoothL2Domain 1) {y : ℝ} (hy : 0 < y) :
    stripMass F y = (∫ x in (0:ℝ)..1, ‖F.val (horocyclePoint x y hy)‖^2)/y^2 := by
  unfold stripMass
  have e (x : ℝ) : UpperHalfPlane.ofComplex ⟨x,y⟩ = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
    rfl
  simp_rw [e]

lemma product_mass (F : smoothL2Domain 1) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioo (-(1/2:ℝ)) (1/2), productAreaIntegrand (fun z => ‖F.val z‖^2) (x,y)) =
      stripMass F y := by
  let v (x : ℝ) := ‖F.val (UpperHalfPlane.ofComplex ⟨x,y⟩)‖^2
  have hper : Function.Periodic (fun x => F.val (horocyclePoint x y hy)) 1 :=
    horocycleRow_periodic F.val (fun z => by simpa using smooth_horizontal_periodic F 1 z) hy
  have hv : Function.Periodic v 1 := by
    intro x
    unfold v
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x+1,y⟩) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
    exact congrArg (fun z : ℂ => ‖z‖^2) (hper x)
  have h := hv.intervalIntegral_add_eq (-(1/2:ℝ)) 0
  rw [show -(1/2:ℝ)+1=1/2 by norm_num,zero_add] at h
  simp_rw [productAreaIntegrand_mass]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    intervalIntegral.integral_div]
  exact congrArg (fun r => r/y^2) h

lemma stripMass_integral (F : smoothL2Domain 1) {b : ℝ} (hb : 2 ≤ b) :
    IntegrableOn (stripMass F) (Ioi b) ∧
    (∫ z in stripTail b, ‖F.val z‖^2) = ∫ y in Ioi b, stripMass F y := by
  have h : Ioi b ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (by linarith)
  have hi := (integrable_rectangle_iff_product measurableSet_Ioo measurableSet_Ioi h _).mp
    ((modular_mass F).1.mono_set (stripTail_sub hb))
  have e : (fun y => ∫ x in Ioo (-(1/2:ℝ)) (1/2),
    productAreaIntegrand (fun z => ‖F.val z‖^2) (x,y)) =ᵐ[volume.restrict (Ioi b)] stripMass F :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy => product_mass F (h hy)
  refine ⟨hi.integral_prod_right.congr e,?_⟩
  rw [stripTail,integral_rectangle_eq_product measurableSet_Ioo measurableSet_Ioi h,
    integral_prod_symm _ hi]
  exact integral_congr_ae e

theorem stripMass_estimates (F : smoothL2Domain 1) {b : ℝ} (hb : 2 ≤ b) :
    (∫ y in Ioi b, stripMass F y) ≤ ‖smoothL2Embedding 1 F‖^2 ∧
    ‖smoothL2Embedding 1 F‖^2 ≤ ‖cutMap b (smoothL2Embedding 1 F)‖^2 +
      ∫ y in Ioi b, stripMass F y := by
  let D := ModularGroup.fdo ∩ {z : UpperHalfPlane | z.im ≤ b}
  have hsub : D ⊆ ModularGroup.fdo := inter_subset_left
  have e : ModularGroup.fdo = D ∪ stripTail b := by
    ext z
    constructor
    · intro hz
      rcases le_or_gt z.im b with u|u
      · exact Or.inl ⟨hz,u⟩
      · exact Or.inr ⟨abs_lt.mp hz.2,u⟩
    · exact fun hz => hz.elim (fun h => h.1) (fun u => stripTail_sub hb u)
  have a := (modular_mass F).1
  have d : Disjoint D (stripTail b) :=
    Set.disjoint_left.mpr (fun z h t => not_lt_of_ge (show z.im ≤ b from h.2) (show b < z.im from t.2))
  have i := setIntegral_union d (measurableSet_rectangle measurableSet_Ioo measurableSet_Ioi)
    (a.mono_set hsub) (a.mono_set (stripTail_sub hb))
  rw [← e] at i
  rw [← (stripMass_integral F hb).2,(modular_mass F).2]
  exact ⟨setIntegral_mono_set a (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (stripTail_sub hb)),i.trans_le (add_le_add_left (modular_cut_le F b) _)⟩

end UniformDivisor.Spectral
end
end

/-! ## Tail Hecke -/

section
/-! After removing a compact restriction, a normalized prime Hecke operator
has norm at most two on every bounded Laplacian band. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.TauCetiPort.Hecke
open Erdos287.MaassPoincare.SmallBandCompactness Erdos287.KuznetsovRadial

lemma prime_stripMass (F : smoothL2Domain 1) {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 0 < y) :
    stripMass (smoothHeckeCorrespondence one_pos hp.pos F) y ≤
      2*((p:ℝ)*stripMass F (p*y)+(p:ℝ)⁻¹*stripMass F ((p:ℝ)⁻¹*y)) := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have a := mul_pos pp hy
  have b := div_pos hy pp
  let f := fun x => F.val (horocyclePoint x (p*y) a)
  let g := fun x => F.val (horocyclePoint x (y/p) b)
  have hf : Continuous f := F.property.2.1.continuous.comp (horocyclePoint_continuous a)
  have hg : Continuous g := F.property.2.1.continuous.comp (horocyclePoint_continuous b)
  have hper : Function.Periodic f 1 := horocycleRow_periodic F.val
    (fun z => by simpa using smooth_horizontal_periodic F 1 z) a
  have e (x : ℝ) :
      (smoothHeckeCorrespondence one_pos hp.pos F).val (horocyclePoint x y hy) =
      (√(p:ℝ):ℂ)⁻¹ * (f (p*x) + ∑ j : Fin p, g ((x+j.val)/p)) := by
    rw [smoothHeckeCorrespondence_val _ hp (Nat.coprime_one_right _)]
    simp only [normalisedPrimeFunction,primeFunction,dilationFunction,dilation_horocyclePoint,
      upperSum,upper_row,f,g]
  rw [show (p:ℝ)⁻¹*y=y/p from inv_mul_eq_div _ _,stripMass_horo _ hy,stripMass_horo F a,stripMass_horo F b]
  simp_rw [e]
  apply (div_le_div_of_nonneg_right (mean_prime hp.pos hf hg hper) (sq_nonneg y)).trans_eq
  unfold f g
  field_simp

lemma scale_stripMass (F : smoothL2Domain 1) {b c : ℝ} (hc : 0 < c) (hb : 2 ≤ c*b) :
    IntegrableOn (fun y => c * stripMass F (c*y)) (Ioi b) ∧
      (∫ y in Ioi b, c * stripMass F (c*y)) ≤ ‖smoothL2Embedding 1 F‖^2 := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff _ b hc).mpr (stripMass_integral F hb).1
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ b hc,smul_eq_mul,mul_inv_cancel_left₀ hc.ne']
  exact (stripMass_estimates F hb).1

lemma prime_smooth_norm (F : smoothL2Domain 1) {p : ℕ} (hp : p.Prime) :
    ‖primeOp hp (smoothL2Embedding 1 F)‖^2 ≤
    ‖cutMap (2*p) (primeOp hp (smoothL2Embedding 1 F))‖^2 + 4*‖smoothL2Embedding 1 F‖^2 := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hb : 2 ≤ (2:ℝ)*p := by linarith
  let G := smoothHeckeCorrespondence one_pos hp.pos F
  have ht := (stripMass_estimates G hb).2
  have e : primeOp hp (smoothL2Embedding 1 F) = smoothL2Embedding 1 G :=
    (smoothHeckeCorrespondence_embedding _ _ _).symm
  rw [e]
  apply ht.trans
  gcongr
  obtain ⟨hA,a⟩ := scale_stripMass F (b:=2*p) pp (hb.trans
    (le_mul_of_one_le_left (by positivity) h1))
  obtain ⟨hB,b⟩ := scale_stripMass F (b:=2*p) (inv_pos.mpr pp) (by field_simp;exact le_rfl)
  have i := integral_mono_ae (stripMass_integral G hb).1 ((hA.add hB).const_mul 2)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      prime_stripMass F hp (show 0 < y by exact lt_trans (show 0 < (2:ℝ)*p by positivity) hy))
  simp only [Pi.add_apply,integral_const_mul,integral_add hA hB] at i
  rw [integral_const_mul] at a b
  exact i.trans (by linarith only [a,b])

theorem prime_tail_norm {p : ℕ} (hp : p.Prime) (u : Surface) :
    ‖primeOp hp u‖^2 ≤ ‖cutMap (2*p) (primeOp hp u)‖^2 + 4*‖u‖^2 := by
  refine (smoothL2Embedding_denseRange one_pos).induction_on u ?_ (fun F => prime_smooth_norm F hp)
  exact isClosed_le (by fun_prop) (by fun_prop)

def primeCore {p : ℕ} (hp : p.Prime) (T : ℝ) : Surface →L[ℂ] Cell :=
  (cutMap (2*p)).comp ((band T).comp (primeOp hp))

theorem primeCore_compact {p : ℕ} (hp : p.Prime) (T : ℝ) :
    IsCompactOperator (primeCore hp T) := by
  have r := surfaceFormCoreRestriction_isCompactOperator one_pos
    (isCompact_congruenceCore one_pos (2*p))
  have e : primeCore hp T =
      (surfaceFormCoreRestriction one_pos _ (isCompact_congruenceCore one_pos (2*p)).measurableSet).comp
      ((surfaceBandFormLift one_pos T).comp (primeOp hp)) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [primeCore,cutMap,band,surfaceFormCoreRestriction,ContinuousLinearMap.comp_apply,
      surfaceBandFormLift_value]
  rw [e]
  exact r.comp_clm _

end UniformDivisor.Spectral
end
end

/-! ## Spectral Cut -/

section
/-! Cutting the spectrum of a bounded self-adjoint operator at a norm threshold. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.SpectralResolution Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H} (h : IsSelfAdjoint A) (a : ℝ)

def exterior (a : ℝ) := {x : ℝ | a^2 ≤ x^2}
lemma meas_exterior (a : ℝ) : MeasurableSet (exterior a) :=
  (isClosed_le continuous_const (continuous_id.pow 2)).measurableSet

def heavy : H →L[ℂ] H := realProjection A h (exterior a) (meas_exterior a)

lemma heavy_fixed (v : H) : heavy h a (heavy h a v) = heavy h a v :=
  congrArg (fun M : H →L[ℂ] H => M v)
    (realProjection_isStarProjection A h _ (meas_exterior a)).isIdempotentElem

lemma heavy_commute {S : H →L[ℂ] H} (c : Commute A S) (v : H) :
    heavy h a (S v) = S (heavy h a v) :=
  realProjection_commuting _ h S c _ _ v

lemma scalar_norm_integrable (v : H) :
    Integrable (fun x : spectrum ℝ A => (x:ℝ)^2) (scalarMeasure A h v) :=
  (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma scalar_norm_eq (v : H) :
    ‖A v‖^2 = ∫ x, (x:ℝ)^2 ∂scalarMeasure A h v := by
  let f : C(spectrum ℝ A, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ A)
  have e : cfcHom h f = A := cfcHom_id h
  have s := continuousOrbit_norm_sq A h v f
  change ‖cfcHom h f v‖^2 = _ at s
  rw [e] at s
  exact s

lemma scalar_const_eq (v : H) :
    (a*‖v‖)^2 = ∫ _x, a^2 ∂scalarMeasure A h v := by
  rw [integral_const,scalarMeasure_mass,smul_eq_mul,mul_pow,mul_comm]

lemma heavy_lower (v : H) (hv : heavy h a v = v) : (a*‖v‖)^2 ≤ ‖A v‖^2 := by
  rw [scalar_const_eq h,scalar_norm_eq h]
  have e := scalarMeasure_spectralProjection_ae_mem A h
    (Subtype.val ⁻¹' exterior a) ((meas_exterior a).preimage measurable_subtype_coe) v
  change ∀ᵐ x : spectrum ℝ A ∂scalarMeasure A h (heavy h a v), a^2 ≤ (x:ℝ)^2 at e
  rw [hv] at e
  exact integral_mono_ae (integrable_const _) (scalar_norm_integrable h v) e

lemma heavy_upper (v : H) (hv : heavy h a v = 0) (ha : 0 ≤ a) : ‖A v‖ ≤ a*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [scalar_const_eq h,scalar_norm_eq h]
  let S := ((Subtype.val : spectrum ℝ A → ℝ) ⁻¹' exterior a)
  have e := spectralProjection_re_inner A h S ((meas_exterior a).preimage measurable_subtype_coe) v
  change (inner ℂ v (heavy h a v)).re = _ at e
  rw [hv,inner_zero_right,Complex.zero_re] at e
  have z : scalarMeasure A h v S = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp e.symm |>.resolve_right (measure_ne_top _ _)
  have t : ∀ᵐ x ∂scalarMeasure A h v, x ∉ S := by
    rw [ae_iff];simp only [not_not];exact z
  apply integral_mono_ae (scalar_norm_integrable h v) (integrable_const _)
  exact t.mono fun x hx => le_of_not_ge hx

end UniformDivisor.Spectral
end
end

/-! ## Finite Outliers -/

section
/-! Outside [-2,2], only finite-dimensional Hecke spectrum remains in
each bounded Laplacian band at positive distance from the interval. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.KuznetsovRadial
open Erdos287.MaassPoincare.SmallBandCompactness

def atomZero : Surface →L[ℂ] Surface :=
  surfaceSpectralProjection one_pos {0} (measurableSet_singleton _)

def isolated {p : ℕ} (hp : p.Prime) (T a : ℝ) : Submodule ℂ Surface :=
  surfaceBandSpace one_pos T ⊓ atomZero.ker ⊓
    (heavy (primeOp_self hp) a - ContinuousLinearMap.id ℂ Surface).ker

lemma mem_isolated {p : ℕ} (hp : p.Prime) (T a : ℝ) (u : Surface) :
    u ∈ isolated hp T a ↔ (band T u = u ∧ atomZero u = 0) ∧ heavy (primeOp_self hp) a u = u := by
  change (u ∈ surfaceBandSpace one_pos T ∧ atomZero u = 0) ∧
    heavy (primeOp_self hp) a u - u = 0 ↔ _
  rw [mem_surfaceBandSpace_iff,sub_eq_zero]
  rfl

lemma band_commute {B : Surface →L[ℂ] Surface} (c : Commute (surfaceResolvent (N:=1) one_pos) B)
    (T : ℝ) (u : Surface) : band T (B u) = B (band T u) :=
  surfaceSpectralProjection_commuting _ B c _ _ u

lemma atomZero_commute {B : Surface →L[ℂ] Surface} (c : Commute (surfaceResolvent (N:=1) one_pos) B)
    (u : Surface) : atomZero (B u) = B (atomZero u) :=
  surfaceSpectralProjection_commuting _ B c _ _ u

lemma isolated_closed {p : ℕ} (hp : p.Prime) (T a : ℝ) :
    IsClosed (isolated hp T a : Set Surface) :=
  ((surfaceBandSpace_isClosed one_pos T).inter (ContinuousLinearMap.isClosed_ker atomZero)).inter
    (ContinuousLinearMap.isClosed_ker _)

lemma isolated_control {p : ℕ} (hp : p.Prime) (T a : ℝ) (u : isolated hp T a) :
    (a^2-4)*‖u.val‖^2 ≤ ‖primeCore hp T u.val‖^2 := by
  obtain ⟨⟨hf,_⟩,hu⟩ := (mem_isolated hp T a u.val).mp u.property
  have l := heavy_lower (primeOp_self hp) a u.val hu
  have v := prime_tail_norm hp u.val
  simp only [primeCore,ContinuousLinearMap.comp_apply,band_commute (primeOp_resolvent hp),hf]
  nlinarith only [l,v]

theorem finite_isolated {p : ℕ} (hp : p.Prime) (T : ℝ) {a : ℝ} (ha : 2 < a) :
    FiniteDimensional ℂ (isolated hp T a) := by
  let S := isolated hp T a
  let : CompleteSpace S := (isolated_closed hp T a).completeSpace_coe
  let R : S →L[ℂ] Cell := (primeCore hp T).domRestrict S
  have r : IsCompactOperator R := (primeCore_compact hp T).comp_clm S.subtypeL
  have d : 0 < a^2-4 := by nlinarith
  apply finiteDimensional_of_compact_control R r (Real.sqrt_nonneg (1/(a^2-4)))
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),one_div,←div_eq_inv_mul]
  exact (le_div_iff₀ d).mpr ((mul_comm ..).trans_le (isolated_control hp T a u))

set_option maxHeartbeats 750000 in
lemma isolated_invariant {p : ℕ} (hp : p.Prime) {B : Surface →L[ℂ] Surface}
    (hr : Commute (surfaceResolvent (N:=1) one_pos) B) (hh : Commute (primeOp hp) B)
    (T a : ℝ) (u : isolated hp T a) : B u.val ∈ isolated hp T a := by
  obtain ⟨⟨hf,hz⟩,hu⟩ := (mem_isolated hp T a u.val).mp u.property
  apply (mem_isolated hp T a _).mpr
  exact ⟨⟨(band_commute hr T u.val).trans (congrArg B hf),
    (atomZero_commute hr u.val).trans ((congrArg B hz).trans (map_zero B))⟩,
    (heavy_commute (primeOp_self hp) a hh u.val).trans (congrArg B hu)⟩

set_option maxHeartbeats 750000 in
lemma isolated_projection {p : ℕ} (hp : p.Prime) (T a : ℝ) {u : Surface}
    (hf : band T u = u) (hz : atomZero u = 0) :
    heavy (primeOp_self hp) a u ∈ isolated hp T a := by
  have c : Commute (surfaceResolvent (N:=1) one_pos) (heavy (primeOp_self hp) a) := by
    apply Commute.symm
    apply ContinuousLinearMap.ext
    intro v
    exact heavy_commute (primeOp_self hp) a (primeOp_resolvent hp).symm v
  let B := heavy (primeOp_self hp) a
  apply (mem_isolated hp T a _).mpr
  exact ⟨⟨(band_commute c T u).trans (congrArg B hf),
    (atomZero_commute c u).trans ((congrArg B hz).trans (map_zero B))⟩,
    heavy_fixed (primeOp_self hp) a u⟩

end UniformDivisor.Spectral
end
end

/-! ## Joint Eigen -/

section
/-! Joint diagonalization of the resolvent and all the normalized prime correspondences. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.KuznetsovRadial
open Module.End

theorem joint_eigen {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (hV : V ≠ ⊥)
    (A : ι → E →L[ℂ] E) (hs : ∀ i, IsSelfAdjoint (A i))
    (hc : ∀ i j, Commute (A i) (A j)) (h : ∀ i (v : V), A i v.val ∈ V) :
    ∃ (v : E) (χ : ι → ℂ), v ≠ 0 ∧ v ∈ V ∧ ∀ i, A i v = χ i • v := by
  let T (i : ι) := (((A i).domRestrict V).codRestrict V (h i)).toLinearMap
  have ht (i) : (T i).IsSymmetric := fun v w => (hs i).isSymmetric v.val w.val
  have ct : Pairwise fun i j => Commute (T i) (T j) := by
    intro i j _
    apply LinearMap.ext
    intro v
    exact Subtype.ext (congrArg (fun B : E →L[ℂ] E => B v.val) (hc i j).eq)
  have e := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht ct
  let S (χ : ι → ℂ) := ⨅ i, eigenspace (T i) (χ i)
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hvv : (⟨v,hv⟩ : V) ∈ ⨆ χ, S χ := by rw [show (⨆ χ, S χ) = ⊤ from e];trivial
  have hn : ∃ χ, S χ ≠ ⊥ := by
    by_contra! hn
    simp only [hn,iSup_bot,Submodule.mem_bot] at hvv
    exact hv' (congrArg Subtype.val hvv)
  obtain ⟨χ,hχ⟩ := hn
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine ⟨u.val,χ,fun e => hu' (Subtype.ext e),u.property,?_⟩
  intro i
  have t : u ∈ eigenspace (T i) (χ i) := (iInf_le (fun j => eigenspace (T j) (χ j)) i) hu
  have g := Module.End.mem_eigenspace_iff.mp t
  exact congrArg Subtype.val g

abbrev Operators := Option Nat.Primes

def jointOp : Operators → Surface →L[ℂ] Surface
  | none => surfaceResolvent one_pos
  | some p => primeOp p.property

lemma joint_self (i : Operators) : IsSelfAdjoint (jointOp i) := by
  cases i with
  | none => exact surfaceResolvent_isSelfAdjoint one_pos
  | some p => exact primeOp_self p.property

lemma joint_commute (i j : Operators) : Commute (jointOp i) (jointOp j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Commute.refl _
    | some q => exact primeOp_resolvent q.property
  | some p =>
    cases j with
    | none => exact (primeOp_resolvent p.property).symm
    | some q =>
      by_cases h : p = q
      · subst q;exact Commute.refl _
      have co : p.val.Coprime q.val :=
        (Nat.coprime_primes p.property q.property).mpr (fun e => h (Subtype.ext e))
      exact heckeCorrespondence_commute one_pos p.property q.property
        (Nat.coprime_one_right _) (Nat.coprime_one_right _) co

/-- A nonconstant joint eigenvector on the level-one modular surface. -/
structure Joint (u : Surface) (χ : Operators → ℂ) : Prop where
  nonzero : u ≠ 0
  orthogonal : atomZero u = 0
  eigen : ∀ i, jointOp i u = χ i • u

theorem exists_joint {p : ℕ} (hp : p.Prime) (T : ℝ) {a : ℝ} (ha : 2 < a)
    (h : isolated hp T a ≠ ⊥) :
    ∃ u χ, Joint u χ ∧ a ≤ ‖χ (some ⟨p,hp⟩)‖ := by
  let : FiniteDimensional ℂ (isolated hp T a) := finite_isolated hp T ha
  obtain ⟨u,χ,ne,mem,he⟩ := joint_eigen (isolated hp T a) h jointOp joint_self joint_commute
    (fun i v => isolated_invariant hp (joint_commute none i) (joint_commute (some ⟨p,hp⟩) i) T a v)
  obtain ⟨⟨_,hz⟩,hu⟩ := (mem_isolated hp T a u).mp mem
  refine ⟨u,χ,⟨ne,hz,he⟩,?_⟩
  have l := heavy_lower (primeOp_self hp) a u hu
  have e : primeOp hp u = χ (some ⟨p,hp⟩) • u := he (some ⟨p,hp⟩)
  rw [e,norm_smul] at l
  exact le_of_mul_le_mul_right (le_of_sq_le_sq l (by positivity)) (norm_pos_iff.mpr ne)

end UniformDivisor.Spectral
end
end

/-! ## Vector Growth -/

section
/-! Controlling prime powers by a spectral radius. The energy difference
removes the smaller root of the second-order inequality. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real

lemma bounded_growth {b : ℝ} (hb : 1 < b) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (h : ∀ k, u (k+2) + u k ≤ (b+b⁻¹)*u (k+1) + 2*u 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, u k ≤ C*b^k := by
  have b0 := one_pos.trans hb
  have bp := sub_pos.mpr hb
  let d := 2*u 0/(b-1)
  let A := u 1+d
  let B := u 0+A/(b-1)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) (hu 0)) bp.le
  have ha : 0 ≤ A := add_nonneg (hu 1) hd
  have hB : 0 ≤ B := add_nonneg (hu 0) (by positivity)
  have e : d*(b-1) = 2*u 0 := div_mul_cancel₀ _ bp.ne'
  have e' : A+B ≤ B*b := by
    unfold B
    nlinarith only [div_mul_cancel₀ A bp.ne',mul_nonneg (hu 0) bp.le]
  have j (k : ℕ) : u (k+1) - b⁻¹*u k + d ≤ A*b^k := by
    induction k with
    | zero =>
      simp only [pow_zero,mul_one,A]
      linarith only [mul_nonneg (inv_nonneg.mpr b0.le) (hu 0)]
    | succ k ih =>
      rw [pow_succ]
      nlinarith only [h k,e,mul_le_mul_of_nonneg_right ih b0.le,
        show b*b⁻¹*u k = u k by rw [mul_inv_cancel₀ b0.ne',one_mul]]
  refine ⟨B,hB,?_⟩
  intro k
  induction k with
  | zero => rw [pow_zero,mul_one];exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have s := mul_le_of_le_one_left (hu k) ((inv_le_one₀ b0).mpr hb.le)
    rw [pow_succ]
    nlinarith only [s,ih,hd,j k,mul_le_mul_of_nonneg_right e' (pow_nonneg b0.le k)]

theorem vector_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} (ha : IsSelfAdjoint A) {v : ℕ → E}
    (hz : A (v 0) = v 1) (hs : ∀ k, A (v (k+1)) = v k + v (k+2))
    {q : ℝ} (hq : 1 < q) (h : ∀ k, ‖A (v k)‖ ≤ (q+q⁻¹)*‖v k‖) :
    ∃ C : ℝ, ∀ k : ℕ, ‖v k‖ ≤ C*q^k := by
  have q0 := one_pos.trans hq
  have a : (q+q⁻¹)^2 = q^2+(q^2)⁻¹+2 := by field_simp;ring
  have u (k : ℕ) : ‖v (k+2)‖^2 + ‖v k‖^2 ≤ (q^2+(q^2)⁻¹)*‖v (k+1)‖^2 + 2*‖v 0‖^2 := by
    have b := pow_le_pow_left₀ (norm_nonneg _) (h (k+1)) 2
    rw [hs,norm_add_sq (𝕜:=ℂ),mul_pow,a] at b
    have t := vector_cross ha hz hs k
    change ‖v k‖^2 + 2*(inner ℂ (v k) (v (k+2))).re + ‖v (k+2)‖^2 ≤ _ at b
    nlinarith only [b,t]
  obtain ⟨C,hC,c⟩ := bounded_growth (u:=fun k => ‖v k‖^2)
    (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)) (fun _ => sq_nonneg _) u
  refine ⟨√C,fun k => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,Real.sq_sqrt hC,←pow_mul,mul_comm k,pow_mul]
  exact c k

end UniformDivisor.Spectral
end
end
