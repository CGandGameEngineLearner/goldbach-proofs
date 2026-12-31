import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.MainTerm
-- SPDX-License-Identifier: Apache-2.0

/-! Define the two spectral mass bounds and evaluate their contribution
to the signed trace with a smooth weight. -/

/-! ## Profile -/

section
/-! Local spectral mass conditions at level one. The density condition
needed for the oscillatory part follows by interpolating a power bound
with the unconditional fixed-index estimate. -/

noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Real BlueMod.FI
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight

def maassRow (m : ℤ) (U y : ℝ) : ℝ :=
  massM specModel 1 {m} BlueMod.FI.one U y

def holRow (m : ℕ) (k : ℕ) (y : ℝ) : ℝ :=
  massH specModel 1 {(m:ℤ)} BlueMod.FI.one k y

def MaassPower : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℤ) (U y : ℝ), m ≠ 0 → 1 ≤ y →
    maassRow m U y ≤ C*(y^2*(m.natAbs:ℝ)^(0:ℝ))*((m.natAbs:ℝ)*y)^ε

def HolPower : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ C : ℝ, 0 < C ∧
    ∀ (m k : ℕ) (y : ℝ), 0 < m → 1 ≤ y →
    holRow m k y ≤ C*(y^2*(m:ℝ)^(0:ℝ))*((m:ℝ)*y)^ε

def HybridMass : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℤ) (U y : ℝ), m ≠ 0 → 1 ≤ y →
    maassRow m U y ≤ C*(y^2+y*(m.natAbs:ℝ)^(1/4:ℝ))*((m.natAbs:ℝ)*y)^ε

theorem hybrid_of_power (H : MaassPower) : HybridMass := by
  intro ε he he'
  obtain ⟨A,hA,a⟩ := H ε he he'
  refine ⟨A,hA,?_⟩
  intro m U y hm hy
  have b := a m U y hm hy
  rw [Real.rpow_zero,mul_one] at b
  have yp := one_pos.trans_le hy
  exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hA.le) (by positivity))

theorem hybrid_singleton (H : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y U : ℝ) (hm : m ≠ 0), 1 ≤ y →
      (∫ r, rho y r ∂scalarMeasure (bandLaplacian (N:=1) one_pos U)
        (bandLaplacian_isSelfAdjoint (N:=1) one_pos U)
        (bandCoefficientVector (N:=1) one_pos U {m} BlueMod.FI.one (by simpa using hm)))
      ≤ C*(y^2+y*(m.natAbs:ℝ)^(1/4:ℝ))*((m.natAbs:ℝ)*y)^ε := by
  obtain ⟨C,hC,h⟩ := H ε he he'
  refine ⟨C,hC,?_⟩
  intro m y U hm hy
  have hneg : ∀ n ∈ ({m} : Finset ℤ), n ≠ 0 := by simpa using hm
  rw [KuzOpp.integral_band_scalar (N:=1) one_pos U _
    (bandCoefficientVector_projection one_pos U _ _ hneg) (measurable_rho y),
    ← KuzOpp.specModel_mu (R:=1) rfl one_pos _ _ hneg U]
  exact h m U y hm hy

end UniformDivisor.Spectral
end
end

/-! ## Profile Row -/

section
/-!
A single index and one arbitrary coefficient vector in the opposite-sign
Kuznetsov formula. We use the fixed-index mass of BlueKloostermanModulationV2
on the singleton side. The spectral pairing follows part 037 of
DeshouillersIwaniec1982AdditiveDivisor2over3 by the Goldbach-Proofs
contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Filter Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight DiAdditiveResearch.Signed
open scoped Topology ComplexConjugate

open private DiAdditiveResearch.Signed.simple_cs from
  Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part037

set_option maxHeartbeats 700000 in
theorem profile_opposite_singleton (hmass : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {a b : ℝ} (_ha : 0 < a) (g : WinTest a b)
      (v P y B : ℝ) (m : ℤ) (J : Finset ℤ) (c : ℤ → ℂ),
      m < 0 → 0 < P → 1 ≤ y → 0 ≤ B →
      (∀ n ∈ J, 0 < n ∧ (n.natAbs:ℝ) ≤ 2*P) →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      ‖∑ n ∈ J, c n * pair a (phaseWeight g v) m.natAbs n.natAbs‖ ≤
        B*Real.sqrt (A*(y^2+y*(m.natAbs:ℝ)^(1/4:ℝ))*((m.natAbs:ℝ)*y)^ε) *
          Real.sqrt (C*(y^2+P)*((P+1)*y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨A,hA,H⟩ := hybrid_singleton hmass he he'
  obtain ⟨C,hC,h⟩ := signed_soft_sieve he he'
  refine ⟨A,C,hA,hC,?_⟩
  intro a b ha g v P y B m J c hm hP hy hB hj hkernel
  let M := ({m} : Finset ℤ)
  have hM : ∀ i ∈ M, i < 0 := by simpa only [M,Finset.mem_singleton,forall_eq] using hm
  have hJ : ∀ n ∈ J, 0 < n := fun n hn => (hj n hn).1
  have hn (n : ℤ) (h : n ∈ J) : n ≠ 0 := (hJ n h).ne'
  have hneg (n : ℤ) (h : n ∈ M) : n ≠ 0 := (hM n h).ne
  have hy0 : 0 ≤ y := by linarith
  let ψ := (modulateWindow g v).physical
  have hψ : Continuous ψ := ((modulateWindow g v).physical_contDiff ha).continuous
  have Hψ : ψ = fun t : ℝ => Complex.exp (I*v*t)*g.physical t := funext (modulate_physical g v)
  have eq : (∑ i ∈ M.attach, conj (BlueMod.FI.one i) * ∑ n ∈ J.attach, c n *
      modulatedSignedSum ha g v n i (hJ n n.2).ne' (hM i i.2).ne) =
      ∑ n ∈ J, c n * pair a (phaseWeight g v) m.natAbs n.natAbs := by
    let F (i : ℤ) := ∑ n ∈ J, c n * pair a (phaseWeight g v) i.natAbs n.natAbs
    calc
      _ = ∑ i ∈ M.attach, F i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [BlueMod.FI.one,map_one,one_mul]
        unfold F
        rw [← Finset.sum_attach J]
        exact Finset.sum_congr rfl fun (n : ↥J) _ => congrArg (fun t => c n*t)
          (pair_eq_int ha g v (hM i i.2) (hJ n n.2)).symm
      _ = _ := by rw [Finset.sum_attach];simp [M,F]
  rw [←eq]
  apply le_of_tendsto' (paired_modulated_trace ha g v J M c BlueMod.FI.one hJ hM).norm
  intro j
  have hh := DiAdditiveResearch.Signed.simple_cs (bandLaplacian (N:=1) one_pos (j:ℝ)) (bandLaplacian_isSelfAdjoint (N:=1) one_pos (j:ℝ))
    ψ hψ ha (modulateWindow g v).physical_cut hy0 hB hkernel
    (bandCoefficientVector (N:=1) one_pos (j:ℝ) M BlueMod.FI.one hneg)
    (bandCoefficientVector (N:=1) one_pos (j:ℝ) J c hn)
    ((KuzOpp.bandCoefficientVector_selberg_support one_pos (j:ℝ) M BlueMod.FI.one hneg).mono (fun _ hr => hr.1))
    ((KuzOpp.bandCoefficientVector_selberg_support one_pos (j:ℝ) J c hn).mono (fun _ hr => hr.1))
  rw [Hψ] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (H m y j hm.ne hy)) hB)
    (Real.sqrt_le_sqrt (h P y j J c hn hP hy (fun n hn => (hj n hn).2)))
    (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))


theorem profile_combine_energies {B A C Y d m P Z U ε : ℝ} (hB : 0 ≤ B)
    (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y) (hp : 0 < P) (hm : 0 ≤ m)
    (hd : m ≤ d) (hZ : d ≤ Z) (hz : P+1 ≤ Z) (hu : 0 ≤ U) (he : 0 ≤ ε) :
    B*Real.sqrt (A*(Y^2+Y*m^(1/4:ℝ))*(m*Y)^ε) *
      Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε*U) ≤
    (Real.sqrt A * Real.sqrt C * B * Real.sqrt (Y^2+Y*d^(1/4:ℝ)) * Real.sqrt (Y^2+P) *
      (Z*Y)^ε)*Real.sqrt U := by
  have h1 : 0 ≤ d := hm.trans hd
  have h2 := h1.trans hZ
  calc
    _ ≤ B*Real.sqrt (A*(Y^2+Y*d^(1/4:ℝ))*(Z*Y)^ε) *
        Real.sqrt (C*(Y^2+P)*(Z*Y)^ε*U) := by
      have h := hd.trans hZ
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ A*(Y^2+Y*d^(1/4:ℝ))),
        Real.sqrt_mul (by positivity : 0 ≤ A),
        Real.sqrt_mul (by positivity : 0 ≤ C*(Y^2+P)*(Z*Y)^ε),
        Real.sqrt_mul (by positivity : 0 ≤ C*(Y^2+P)),
        Real.sqrt_mul (by positivity : 0 ≤ C)]
      have h := Real.sq_sqrt (show 0 ≤ (Z*Y)^ε by positivity)
      linear_combination Real.sqrt A * Real.sqrt C * B * Real.sqrt (Y^2+Y*d^(1/4:ℝ)) *
        Real.sqrt (Y^2+P) * Real.sqrt U * h

theorem profile_singleton_row (hmass : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (_ha : 0 < a) (g : WinTest a b) (v P y B Z : ℝ) (d : ℕ),
      0 < P → 1 ≤ y → 0 ≤ B → (d:ℝ) ≤ Z → P+1 ≤ Z →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      RowEstimate (pair a (phaseWeight g v)) d P
        (C * B * Real.sqrt (y^2+y*(d:ℝ)^(1/4:ℝ)) * Real.sqrt (y^2+P) * (Z*y)^ε) := by
  obtain ⟨A,C,hA,hC,H⟩ := profile_opposite_singleton hmass he he'
  refine ⟨Real.sqrt A*Real.sqrt C,by positivity,?_⟩
  intro a b ha g v P y B Z d hp hy hb hd hz hψ m hm hmd J c hj
  let J' := J.image (fun n : ℕ => (n:ℤ))
  let c' := fun n : ℤ => c n.natAbs
  have hj' (n : ℤ) (hn : n ∈ J') : 0 < n ∧ (n.natAbs:ℝ) ≤ 2*P := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨p,q⟩ := hj k hk
    exact ⟨by exact_mod_cast p,(by simpa only [Int.natAbs_natCast] using (q.trans (show P ≤ 2*P by linarith)))⟩
  have h := H ha g v P y B (-(m:ℤ)) J' c' (by omega) hp hy hb hj' hψ
  have inj : Set.InjOn (fun n : ℕ => (n:ℤ)) J := fun _ _ _ _ h => Int.ofNat_inj.mp h
  unfold J' c' at h
  rw [Finset.sum_image inj,Finset.sum_image inj] at h
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at h
  exact h.trans (profile_combine_energies hb hA hC (one_pos.trans_le hy) hp (Nat.cast_nonneg _)
    (by exact_mod_cast hmd) hd hz (Finset.sum_nonneg fun _ _ => sq_nonneg _) he.le)

end UniformDivisor.Spectral
end
end

/-! ## Laplace Window -/

section
/-!
Moments of a compact window under a complex exponential.
A window on [1,8] with six controlled derivatives gives rapid decay
in the closed left half-plane. Differentiating along a curve increases
the moment order by one.

The compact parameter argument is adapted from part 004 of
DeshouillersIwaniec1982AdditiveDivisor2over3 by the Goldbach-Proofs
contributors (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Real Complex Set Filter DiAdditiveResearch DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff

def monoPower (j : ℕ) (t : ℝ) := (t:ℂ)^j

theorem monoPower_smooth (j : ℕ) : ContDiff ℝ ∞ (monoPower j) :=
  Complex.ofRealCLM.contDiff.pow j

def lapMoment (w : ℝ → ℂ) (j : ℕ) (z : ℂ) :=
  ∫ t in (1:ℝ)..8, (monoPower j t*w t)*Complex.exp (z*(t:ℂ))

theorem lapMoment_deriv {w γ γ' : ℝ → ℂ} (hw : Continuous w)
    (hc : Continuous γ') (hd : ∀ u : ℝ, HasDerivAt γ (γ' u) u) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun v => lapMoment w j (γ v)) (γ' u * lapMoment w (j+1) (γ u)) u := by
  let T (s t : ℝ) := (monoPower j t*w t)*Complex.exp (γ s*(t:ℂ))
  let G (s t : ℝ) := γ' s * ((monoPower (j+1) t*w t)*Complex.exp (γ s*(t:ℂ)))
  have hm := (monoPower_smooth j).continuous
  have hm' := (monoPower_smooth (j+1)).continuous
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G;fun_prop
  have hT (s : ℝ) : Continuous (T s) := by unfold T;fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=u-1) (b:=u+1) |>.prod
    (isCompact_uIcc (a:=(1:ℝ)) (b:=8))).exists_bound_of_continuousOn hG.continuousOn
  have d (s t : ℝ) : HasDerivAt (fun v => T v t) (G s t) s := by
    have h := (((hd s).mul_const (t:ℂ)).cexp).const_mul (monoPower j t*w t)
    convert h using 1
    unfold G monoPower
    ring
  have hder := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=T) (F':=G) (a:=(1:ℝ)) (b:=8) (bound:=fun _ => C)
    (Ioo_mem_nhds (by linarith : u-1<u) (by linarith : u<u+1))
    (Eventually.of_forall fun t => (hT t).aestronglyMeasurable)
    ((hT u).intervalIntegrable _ _) ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y hy s hs => hC (s,y) ⟨Ioo_subset_Icc_self hs,uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const (Eventually.of_forall fun y _ s _ => d s y)).2
  unfold lapMoment
  rw [← intervalIntegral.integral_const_mul]
  exact hder

def derivativeMass (j n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * ‖iteratedDeriv i (monoPower j) t‖

theorem derivativeMass_continuous (j n : ℕ) : Continuous (derivativeMass j n) := by
  unfold derivativeMass
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact ((monoPower_smooth j).continuous_iteratedDeriv i (by simp)).norm

theorem monomial_weight_bound {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (j n : ℕ) (t : ℝ)
    {W : ℝ} (h : ∀ i ≤ n, ‖iteratedDeriv i w t‖ ≤ W) :
    ‖iteratedDeriv n (monoPower j * w) t‖ ≤ derivativeMass j n t * W := by
  rw [iteratedDeriv_mul ((monoPower_smooth j).of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)).contDiffAt
    (hw.of_le (by simp)).contDiffAt]
  unfold derivativeMass
  rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le ..)) (by positivity)

theorem monomial_weight_boundary {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (j n : ℕ) {t : ℝ}
    (h : ∀ i, iteratedDeriv i w t = 0) :
    iteratedDeriv n (monoPower j * w) t = 0 := by
  rw [iteratedDeriv_mul ((monoPower_smooth j).of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)).contDiffAt
    (hw.of_le (by simp)).contDiffAt]
  simp only [h,mul_zero,Finset.sum_const_zero]

theorem lapMoment_decay (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {τ : ℝ}, 0 < τ → ∀ g : WinTest τ (8*τ), ∀ {W : ℝ},
      physicalJetBound g 6 W → ∀ z : ℂ, z.re ≤ 0 →
      ‖lapMoment (intrinsicWeight g) j z‖ * (1+‖z‖)^6 ≤ D*W := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=8)).exists_bound_of_continuousOn
    (derivativeMass_continuous j 6).continuousOn
  let B := max 1 (8^j + |D|)
  have hb : 1 ≤ B := le_max_left ..
  have hb0 := one_pos.trans_le hb
  have b8 : (8:ℝ)^j ≤ B := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right ..)
  have bD : D ≤ B := (le_abs_self _).trans ((le_add_of_nonneg_left (by positivity)).trans (le_max_right ..))
  refine ⟨7*B*2^6,by positivity,?_⟩
  intro τ ht g W hW z hz
  have w0 := (norm_nonneg _).trans (hW 0 (by decide) 1 (by norm_num))
  let w := intrinsicWeight g
  let f := monoPower j * w
  have hw := intrinsicWeight_smooth ht g
  have hf : ContDiff ℝ ∞ f := (monoPower_smooth j).mul hw
  have h6 (t : ℝ) (h : t ∈ Icc (1:ℝ) 8) : ‖iteratedDeriv 6 f t‖ ≤ B*W :=
    (monomial_weight_bound hw j 6 t (fun i hi => hW i hi t h)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hD t h).trans bD)) w0)
  have he (n : ℕ) : iteratedDeriv n f 1 = 0 ∧ iteratedDeriv n f 8 = 0 :=
    ⟨monomial_weight_boundary hw j n (fun i => (intrinsicWeight_jets_boundary ht g i).1),
      monomial_weight_boundary hw j n (fun i => (intrinsicWeight_jets_boundary ht g i).2)⟩
  rcases le_or_gt ‖z‖ 1 with h|h
  · have bound (t : ℝ) (ht' : t ∈ uIoc (1:ℝ) 8) :
        ‖(monoPower j t*w t)*Complex.exp (z*(t:ℂ))‖ ≤ B*W := by
      rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 8)] at ht'
      have t0 : 0 ≤ t := by linarith [ht'.1]
      have wm : ‖w t‖ ≤ W := by simpa [w] using hW 0 (by decide) t ⟨ht'.1.le,ht'.2⟩
      have pm : ‖monoPower j t‖ ≤ B := by
        rw [monoPower,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t0]
        exact (pow_le_pow_left₀ t0 ht'.2 _).trans b8
      rw [norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz t0))).trans
          (mul_le_mul pm wm (by positivity) hb0.le)
    have a := intervalIntegral.norm_integral_le_of_norm_le_const bound
    rw [abs_of_pos (by norm_num : 0 < (8:ℝ)-1)] at a
    exact (mul_le_mul a (pow_le_pow_left₀ (by positivity)
      (show 1+‖z‖ ≤ 2 by linarith) 6) (by positivity) (by norm_num;positivity)).trans_eq (by ring)
  · have z0 := one_pos.trans h
    have e := damped_oscillation (by norm_num : (1:ℝ) ≤ 8) z (norm_pos_iff.mp z0)
      hz 6 (fun i => iteratedDeriv i f)
      (fun i _ t _ => hasDerivAt_compact_iteratedDeriv hf i t)
      (fun i _ => (hf.continuous_iteratedDeriv i (by simp)).continuousOn) (fun i _ => he i) h6
    simp only [iteratedDeriv_zero,mul_one] at e
    have le : ‖lapMoment w j z‖ * ‖z‖^6 ≤ 7*B*W := by
      have a := (le_div_iff₀ (pow_pos z0 6)).mp e
      apply a.trans
      exact (mul_le_of_le_one_right (by norm_num;positivity)
        (Real.exp_le_one_iff.mpr hz)).trans_eq (by ring)
    calc
      _ ≤ ‖lapMoment w j z‖ * (2*‖z‖)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = 2^6 * (‖lapMoment w j z‖ * ‖z‖^6) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2^6)).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Hyperbolic Weight -/

section
/-!
A positive integrable majorant for integration on a horizontal line
in the K-Bessel representation. The substitution x = z + a sinh u
turns its integral into the integral of the Cauchy kernel.
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Real Complex Erdos287.KuznetsovRadial
open scoped Topology

def curveX (z a u : ℝ) := z + a * Real.sinh u

def curveMajor (z a u : ℝ) := a * Real.cosh u * (1+(curveX z a u)^2)⁻¹

lemma curveMajor_pos {a : ℝ} (ha : 0 < a) (z u : ℝ) : 0 < curveMajor z a u := by
  unfold curveMajor
  have := Real.cosh_pos u
  positivity

theorem curveMajor_mass {a : ℝ} (ha : 0 < a) (z : ℝ) :
    Integrable (curveMajor z a) ∧ (∫ u, curveMajor z a u) = π := by
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (curveX z a) (a*Real.cosh x) univ x :=
    (((Real.hasDerivAt_sinh x).const_mul a).const_add z).hasDerivWithinAt
  have hi : InjOn (curveX z a) univ := by
    intro x _ y _ h
    exact Real.sinh_injective (mul_left_cancel₀ ha.ne' (add_left_cancel h))
  have hs : curveX z a '' univ = univ := by
    apply eq_univ_of_forall
    intro y
    refine ⟨Real.arsinh ((y-z)/a),mem_univ _,?_⟩
    rw [curveX,Real.sinh_arsinh,mul_div_cancel₀ _ ha.ne']
    ring
  let f (x : ℝ) := (1+x^2)⁻¹
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hi f
  have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi f
  have h (x : ℝ) : |a*Real.cosh x| • f (curveX z a x) = curveMajor z a x := by
    rw [abs_of_pos (mul_pos ha (Real.cosh_pos x)),smul_eq_mul]
    rfl
  simp only [hs,integrableOn_univ,setIntegral_univ,h] at h1 h2
  exact ⟨h1.mp integrable_inv_one_add_sq,h2.symm.trans integral_univ_inv_one_add_sq⟩

def lineArg (θ u : ℝ) := (u:ℂ) + (θ:ℂ) * Complex.I
def lineC (τ θ u : ℝ) := -(τ:ℂ) * Complex.cosh (lineArg θ u)
def lineB (τ θ u : ℝ) := -(τ:ℂ) * Complex.sinh (lineArg θ u)
def lineLam (z τ θ u : ℝ) := Complex.I * (z:ℂ) + lineC τ θ u

theorem lineB_norm {τ : ℝ} (ht : 0 ≤ τ) (θ u : ℝ) :
    ‖lineB τ θ u‖ ≤ τ * Real.cosh u := by
  rw [lineB,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (by simpa [lineArg] using norm_sinh_le_real_cosh (lineArg θ u)) ht

theorem lineC_norm {τ : ℝ} (ht : 0 ≤ τ) (θ u : ℝ) :
    ‖lineC τ θ u‖ ≤ τ * Real.cosh u := by
  rw [lineC,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (by
    simpa [lineArg] using Erdos287.BesselTransform.norm_cosh_le_real_cosh (lineArg θ u)) ht

theorem lineC_deriv (τ θ u : ℝ) : HasDerivAt (lineC τ θ) (lineB τ θ u) u := by
  have h : HasDerivAt (lineArg θ) 1 u := Complex.ofRealCLM.hasDerivAt.add_const _
  simpa only [lineC,lineB,Function.comp_def,mul_one] using!
    (((Complex.hasDerivAt_cosh _).comp u h).const_mul (-(τ:ℂ)))

theorem lineB_deriv (τ θ u : ℝ) : HasDerivAt (lineB τ θ) (lineC τ θ u) u := by
  have h : HasDerivAt (lineArg θ) 1 u := Complex.ofRealCLM.hasDerivAt.add_const _
  simpa only [lineC,lineB,Function.comp_def,mul_one] using!
    (((Complex.hasDerivAt_sinh _).comp u h).const_mul (-(τ:ℂ)))

theorem lineLam_deriv (z τ θ u : ℝ) :
    HasDerivAt (lineLam z τ θ) (lineB τ θ u) u :=
  (lineC_deriv τ θ u).const_add _

theorem lineLam_im (z τ θ u : ℝ) :
    (lineLam z τ θ u).im = curveX z (-τ * Real.sin θ) u := by
  rw [lineLam,lineC,lineArg,cosh_shift_explicit]
  simp only [curveX,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

structure LineData (z τ θ Z : ℝ) : Prop where
  size : 1 ≤ Z
  low : 1/800 ≤ τ
  osc : |z| ≤ Z
  high : τ ≤ 2*Z
  joint : Z ≤ |z| + τ
  angle : θ ∈ Ioo (-(π/2)) (π/2)
  sine : Real.sin θ ≤ -(1/2)

namespace LineData
variable {z τ θ Z : ℝ} (h : LineData z τ θ Z)
include h

lemma tpos : 0 < τ := lt_of_lt_of_le (by norm_num) h.low
lemma zpos : 0 < Z := one_pos.trans_le h.size
lemma slope : τ/2 ≤ -τ * Real.sin θ := by
  nlinarith [mul_le_mul_of_nonneg_left h.sine h.tpos.le]

lemma apos : 0 < -τ * Real.sin θ := lt_of_lt_of_le (half_pos h.tpos) h.slope

lemma line_re (u : ℝ) : (lineLam z τ θ u).re ≤ 0 := by
  have hc := Real.cos_pos_of_mem_Ioo h.angle
  have hp := h.tpos
  have hu := Real.cosh_pos u
  rw [lineLam,lineC,lineArg,cosh_shift_explicit]
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,zero_add,add_zero,zero_mul,neg_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (by positivity)

lemma speed_upper (u : ℝ) :
    1+τ * Real.cosh u ≤ 7 * Z * (1+‖lineLam z τ θ u‖) := by
  let x := curveX z (-τ * Real.sin θ) u
  have hx : |x| ≤ ‖lineLam z τ θ u‖ := by
    simpa only [lineLam_im] using abs_im_le_norm (lineLam z τ θ u)
  have hu : Real.cosh u ≤ 1 + |Real.sinh u| := by
    have eq := Real.cosh_sq_sub_sinh_sq u
    nlinarith [sq_abs (Real.sinh u),abs_nonneg (Real.sinh u),Real.cosh_pos u]
  have hm : τ/2*|Real.sinh u| ≤ ‖lineLam z τ θ u‖ + Z := by
    calc
      _ ≤ -τ*Real.sin θ*|Real.sinh u| :=
        mul_le_mul_of_nonneg_right h.slope (abs_nonneg _)
      _ = |x - z| := by
        unfold x curveX
        rw [add_sub_cancel_left,abs_mul,abs_of_pos h.apos]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hx h.osc)
  have h0 := mul_le_mul_of_nonneg_left hu h.tpos.le
  linarith [h.high,h.size,norm_nonneg (lineLam z τ θ u),mul_le_mul_of_nonneg_right h.size (norm_nonneg (lineLam z τ θ u))]

lemma speed_lower (u : ℝ) :
    Z ≤ 2000 * (-τ*Real.sin θ * Real.cosh u) * (1+‖lineLam z τ θ u‖) := by
  let x := curveX z (-τ * Real.sin θ) u
  have hx : |x| ≤ ‖lineLam z τ θ u‖ := by
    simpa only [lineLam_im] using abs_im_le_norm (lineLam z τ θ u)
  have hu : |Real.sinh u| ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u,sq_abs (Real.sinh u),
      abs_nonneg (Real.sinh u),Real.cosh_pos u]
  have hs : |z| ≤ ‖lineLam z τ θ u‖ + -τ*Real.sin θ * Real.cosh u := by
    calc
      _ = |x - (-τ*Real.sin θ) * Real.sinh u| := by unfold x curveX; rw [add_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hx (by
        rw [abs_mul,abs_of_pos h.apos]
        exact mul_le_mul_of_nonneg_left hu h.apos.le))
  have hc := mul_le_mul_of_nonneg_left (Real.one_le_cosh u) h.apos.le
  have hv : 1 ≤ 1600 * (-τ*Real.sin θ * Real.cosh u) := by linarith [h.low,h.slope]
  have h0 := mul_le_mul_of_nonneg_right hv (norm_nonneg (lineLam z τ θ u))
  linarith [h.joint,h.slope,h.low,norm_nonneg (lineLam z τ θ u)]

lemma majorization (u : ℝ) (k : ℕ) (hk : k ≤ 3) {b D : ℝ} (hb : 0 ≤ b)
    (hL : b * (1+‖lineLam z τ θ u‖)^6 ≤ D) :
    b * (1+τ*Real.cosh u)^k ≤
      (D * (7*Z)^k * 2000 / Z) * curveMajor z (-τ*Real.sin θ) u := by
  let L := 1+‖lineLam z τ θ u‖
  let x := curveX z (-τ*Real.sin θ) u
  let a := -τ*Real.sin θ * Real.cosh u
  have l : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  have z0 := h.zpos
  have a0 : 0 < a := mul_pos h.apos (Real.cosh_pos _)
  have l0 := one_pos.trans_le l
  have x0 : 0 < 1+x^2 := by positivity
  have v : 1+x^2 ≤ L^2 := by
    have a1 : |x| ≤ ‖lineLam z τ θ u‖ := by
      simpa only [lineLam_im] using abs_im_le_norm (lineLam z τ θ u)
    unfold L
    nlinarith [sq_abs x,abs_nonneg x,norm_nonneg (lineLam z τ θ u)]
  have r : (1 + τ * Real.cosh u)^k ≤ (7*Z)^k * L^3 := by
    have ht := h.tpos
    have hc := Real.cosh_pos u
    apply (pow_le_pow_left₀ (by positivity) (h.speed_upper u) k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l hk) (by positivity)
  have s : Z ≤ 2000*a*L := h.speed_lower u
  have ht := h.tpos
  have hc := Real.cosh_pos u
  change _ ≤ _ * (a * (1+x^2)⁻¹)
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ x0,div_mul_eq_mul_div,le_div_iff₀ z0]
  calc
    _ ≤ b * ((7*Z)^k * L^3) * L^2 * (2000*a*L) := by gcongr
    _ = b * L^6 * (7*Z)^k * 2000 * a := by ring
    _ ≤ _ := by gcongr

end LineData
end UniformDivisor.Spectral
end
end

/-! ## Shifted Jet -/

section
/-!
The compact window integrated first gives a differentiable function of
the variable on the shifted contour. Bounds up to order three suffice for
the spectral tail. The constants are independent of the contour angle.
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Real Complex DiAdditiveResearch DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff

def lineJ (w : ℝ → ℂ) (z τ θ : ℝ) (j : ℕ) (u : ℝ) :=
  lapMoment w j (lineLam z τ θ u)

def lineJet (w : ℝ → ℂ) (z τ θ : ℝ) : ℕ → ℝ → ℂ
  | 0 => lineJ w z τ θ 0
  | 1 => fun u => lineB τ θ u * lineJ w z τ θ 1 u
  | 2 => fun u => lineC τ θ u * lineJ w z τ θ 1 u + lineB τ θ u ^ 2 * lineJ w z τ θ 2 u
  | _ => fun u => lineB τ θ u * lineJ w z τ θ 1 u +
      3 * lineB τ θ u * lineC τ θ u * lineJ w z τ θ 2 u +
      lineB τ θ u ^ 3 * lineJ w z τ θ 3 u

section
variable {w : ℝ → ℂ} (hw : Continuous w) (z τ θ : ℝ)
include hw

theorem lineJ_deriv (j : ℕ) (u : ℝ) :
    HasDerivAt (lineJ w z τ θ j) (lineB τ θ u * lineJ w z τ θ (j+1) u) u := by
  have hc : Continuous (lineB τ θ) :=
    continuous_iff_continuousAt.mpr fun y => (lineB_deriv τ θ y).continuousAt
  exact lapMoment_deriv hw hc (lineLam_deriv z τ θ) j u

theorem lineJet_deriv (j : ℕ) (hj : j < 3) (u : ℝ) :
    HasDerivAt (lineJet w z τ θ j) (lineJet w z τ θ (j+1) u) u := by
  have a := lineJ_deriv hw z τ θ
  have b := lineB_deriv τ θ u
  have c := lineC_deriv τ θ u
  interval_cases j
  · exact a 0 u
  · convert! b.mul (a 1 u) using 1
    simp only [lineJet]
    ring
  · convert! (c.mul (a 1 u)).add ((b.pow 2).mul (a 2 u)) using 1
    simp only [lineJet,Pi.pow_apply]
    ring

theorem lineJet_continuous (j : ℕ) : Continuous (lineJet w z τ θ j) := by
  have a (i : ℕ) : Continuous (lineJ w z τ θ i) :=
    continuous_iff_continuousAt.mpr fun y => (lineJ_deriv hw z τ θ i y).continuousAt
  have b : Continuous (lineB τ θ) :=
    continuous_iff_continuousAt.mpr fun y => (lineB_deriv τ θ y).continuousAt
  have c : Continuous (lineC τ θ) :=
    continuous_iff_continuousAt.mpr fun y => (lineC_deriv τ θ y).continuousAt
  match j with
  | 0 => exact a 0
  | 1 => exact b.mul (a 1)
  | 2 => exact (c.mul (a 1)).add ((b.pow 2).mul (a 2))
  | j+3 =>
    exact ((b.mul (a 1)).add (((continuous_const.mul b).mul c).mul (a 2))).add ((b.pow 3).mul (a 3))
end

theorem lineJet_size {τ : ℝ} (ht : 0 < τ) (w : ℝ → ℂ) (z θ u : ℝ) (k : ℕ) (hk : k ≤ 3) :
    ‖lineJet w z τ θ k u‖ ≤
      (‖lineJ w z τ θ 0 u‖ + ‖lineJ w z τ θ 1 u‖ +
       3 * ‖lineJ w z τ θ 2 u‖ + ‖lineJ w z τ θ 3 u‖) * (1+τ*Real.cosh u)^k := by
  let A := 1 + τ * Real.cosh u
  have a0 := Real.cosh_pos u
  have a1 : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have a2 : 0 < A := one_pos.trans_le a1
  have b : ‖lineB τ θ u‖ ≤ A := (lineB_norm ht.le θ u).trans (le_add_of_nonneg_left zero_le_one)
  have c : ‖lineC τ θ u‖ ≤ A := (lineC_norm ht.le θ u).trans (le_add_of_nonneg_left zero_le_one)
  have h (i : ℕ) : 0 ≤ ‖lineJ w z τ θ i u‖ := norm_nonneg _
  interval_cases k
  · simp only [lineJet,pow_zero,mul_one]
    linarith [h 1,h 2,h 3]
  · simp only [lineJet,norm_mul,pow_one]
    rw [mul_comm ‖lineB _ _ _‖]
    exact mul_le_mul (by linarith [h 0,h 2,h 3]) b (norm_nonneg _) (by positivity)
  · apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_pow]
    calc
      _ ≤ A^2 * ‖lineJ w z τ θ 1 u‖ + A^2 * ‖lineJ w z τ θ 2 u‖ := by
        have c' := c.trans (le_self_pow₀ a1 (by decide : (2:ℕ) ≠ 0))
        gcongr
      _ = (‖lineJ w z τ θ 1 u‖ + ‖lineJ w z τ θ 2 u‖) * A^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h 0,h 2,h 3]) (by positivity)
  · apply (norm_add_le ..).trans
    apply (add_le_add (norm_add_le ..) le_rfl).trans
    simp only [norm_mul,norm_pow,show ‖(3:ℂ)‖ = 3 by norm_num]
    have b' := b.trans (le_self_pow₀ a1 (by decide : (3:ℕ) ≠ 0))
    have bc : 3 * ‖lineB τ θ u‖ * ‖lineC τ θ u‖ ≤ 3*A^3 := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (mul_le_mul b c (norm_nonneg _) a2.le).trans
        (by rw [←sq]; exact pow_le_pow_right₀ a1 (by decide))
    calc
      _ ≤ A^3 * ‖lineJ w z τ θ 1 u‖ + 3*A^3 * ‖lineJ w z τ θ 2 u‖ +
          A^3 * ‖lineJ w z τ θ 3 u‖ := by
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right b' (norm_nonneg _))
              (mul_le_mul_of_nonneg_right bc (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b _) (norm_nonneg _))
      _ = (‖lineJ w z τ θ 1 u‖ + 3*‖lineJ w z τ θ 2 u‖ + ‖lineJ w z τ θ 3 u‖) * A^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h 0]) (by positivity)

theorem lineJet_major :
    ∃ D : ℝ, 0 < D ∧ ∀ {z τ θ Z : ℝ}, LineData z τ θ Z →
      ∀ g : WinTest τ (8*τ), ∀ {W : ℝ}, physicalJetBound g 6 W →
      ∀ k : ℕ, k ≤ 3 → ∀ u : ℝ, ‖lineJet (intrinsicWeight g) z τ θ k u‖ ≤
        (D*W*(7*Z)^k/Z) * curveMajor z (-τ*Real.sin θ) u := by
  obtain ⟨A,hA,a⟩ := lapMoment_decay 0
  obtain ⟨B,hB,b⟩ := lapMoment_decay 1
  obtain ⟨C,hC,c⟩ := lapMoment_decay 2
  obtain ⟨D,hD,d⟩ := lapMoment_decay 3
  refine ⟨(A+B+3*C+D)*2000,by positivity,?_⟩
  intro z τ θ Z H g W hw k hk u
  have i := H.line_re u
  have la := a H.tpos g hw _ i
  have lb := b H.tpos g hw _ i
  have lc := c H.tpos g hw _ i
  have ld := d H.tpos g hw _ i
  apply (lineJet_size H.tpos _ _ _ _ _ hk).trans
  rw [show (A+B+3*C+D)*2000*W*(7*Z)^k = (A+B+3*C+D)*W*(7*Z)^k*2000 by ring]
  apply H.majorization u k hk (by positivity)
  unfold lineJ
  linarith only [la,lb,lc,ld]

theorem lineJet_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ {z τ θ Z : ℝ}, LineData z τ θ Z →
      ∀ g : WinTest τ (8*τ), ∀ {W : ℝ}, physicalJetBound g 6 W →
      ∀ k : ℕ, k ≤ 3 →
        Integrable (lineJet (intrinsicWeight g) z τ θ k) ∧
        (∫ u, ‖lineJet (intrinsicWeight g) z τ θ k u‖) ≤ D*W*(7*Z)^k/Z := by
  obtain ⟨C,hC,c⟩ := lineJet_major
  refine ⟨C*π,by positivity,?_⟩
  intro z τ θ Z H g W hw k hk
  obtain ⟨hi,he⟩ := curveMajor_mass H.apos z
  have int := hi.const_mul (C*W*(7*Z)^k/Z)
  have cont := lineJet_continuous (intrinsicWeight_smooth H.tpos g).continuous z τ θ k
  have h := int.mono' cont.aestronglyMeasurable (Filter.Eventually.of_forall (c H g hw k hk))
  refine ⟨h,(integral_mono h.norm int (c H g hw k hk)).trans_eq ?_⟩
  rw [integral_const_mul,he]
  ring

end UniformDivisor.Spectral
end
end

/-! ## Contour Trace -/

section
/-!
Three integrations by parts on the shifted line.
The window variable is integrated before estimating the Fourier transform.
The argument justifying the order of integration follows part 041 of the
Goldbach-Proofs Deshouillers-Iwaniec development (Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Real Complex Filter DiAdditiveResearch DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial Erdos287.BesselTransform BlueMod.CRK
open scoped Topology ContDiff

def phaseMean (f : ℝ → ℂ) (t : ℝ) := ∫ u, f u * kShiftPhase t u

theorem phaseMean_norm (f : ℝ → ℂ) (t : ℝ) : ‖phaseMean f t‖ ≤ ∫ u, ‖f u‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul,norm_kShiftPhase,mul_one]

theorem phaseMean_deriv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ u, HasDerivAt f (g u) u) (t : ℝ) :
    Complex.I * (t:ℂ) * phaseMean f t = phaseMean g t := by
  let v := kShiftPhase t
  let v' := fun u => (-Complex.I*(t:ℂ))*v u
  have hv : Continuous v := continuous_iff_continuousAt.mpr
    (fun u => (hasDerivAt_kShiftPhase t u).continuousAt)
  have h {w : ℝ → ℂ} (hw : Integrable w) : Integrable (w * v) := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    exact Eventually.of_forall fun u => by simp [v,norm_kShiftPhase]
  have hi : Integrable (f * v') := by
    convert (h hf).const_mul (-Complex.I*(t:ℂ)) using 1
    ext u
    simp only [v',Pi.mul_apply]
    ring
  have h0 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=f) (v:=v) (u':=g) (v':=v') (fun x _ => hd x)
    (fun x _ => hasDerivAt_kShiftPhase t x) hi (h hg) (h hf)
  have eq : (fun u => f u * v' u) = (fun u => (-Complex.I*(t:ℂ))*(f u * v u)) := by
    funext u
    unfold v'
    ring
  rw [eq,integral_const_mul,neg_mul,neg_mul,neg_inj] at h0
  exact h0

theorem phaseMean_line :
    ∃ D : ℝ, 0 < D ∧ ∀ {z τ θ Z : ℝ}, LineData z τ θ Z →
      ∀ g : WinTest τ (8*τ), ∀ {W : ℝ}, physicalJetBound g 6 W →
      ∀ T : ℝ, 0 ≤ T →
      let J := phaseMean (lineJet (intrinsicWeight g) z τ θ 0) T
      ‖J‖ ≤ D*W/Z ∧ T^3 * ‖J‖ ≤ D*W*(7*Z)^3/Z := by
  obtain ⟨D,hD,d⟩ := lineJet_mass
  refine ⟨D,hD,?_⟩
  intro z τ θ Z H g W hw T hT J
  let w := intrinsicWeight g
  let f := lineJet w z τ θ
  have h (j : ℕ) (hj : j ≤ 3) : Integrable (f j) := (d H g hw j hj).1
  have eq (j : ℕ) (hj : j < 3) : Complex.I * (T:ℂ) * phaseMean (f j) T = phaseMean (f (j+1)) T :=
    phaseMean_deriv (h j hj.le) (h _ hj) (lineJet_deriv
      (intrinsicWeight_smooth H.tpos g).continuous z τ θ j hj) T
  have eq3 : (Complex.I * (T:ℂ))^3 * J = phaseMean (f 3) T := by
    change _ * phaseMean (f 0) T = _
    rw [←eq 2 (by decide),←eq 1 (by decide),←eq 0 (by decide)]
    ring
  have b (j : ℕ) (hj : j ≤ 3) : ‖phaseMean (f j) T‖ ≤ D*W*(7*Z)^j/Z :=
    (phaseMean_norm _ _).trans (d H g hw j hj).2
  refine ⟨by simpa using b 0 (by decide),?_⟩
  have h3 := b 3 le_rfl
  rw [←eq3,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hT] at h3
  exact h3

def windowK (w : ℝ → ℂ) (z τ : ℝ) (ν : ℂ) :=
  2 * ∫ t in (1:ℝ)..8, w t * Complex.exp (((z*t:ℝ):ℂ)*Complex.I) * K ν (τ*t)

def pairIntegrand (w : ℝ → ℂ) (z τ θ T : ℝ) (p : ℝ × ℝ) :=
  w p.1 * Complex.exp (((z*p.1:ℝ):ℂ)*Complex.I) * kShiftFourierKernel (τ*p.1) θ T p.2

theorem pairIntegrand_integrable {w : ℝ → ℂ} (hw : Continuous w) {τ θ : ℝ}
    (ht : 0 < τ) (ha : θ ∈ Ioo (-(π/2)) (π/2)) (z T : ℝ) :
    Integrable (pairIntegrand w z τ θ T) ((volume.restrict (Ioc 1 8)).prod volume) := by
  have hc := Real.cos_pos_of_mem_Ioo ha
  have hcont : Continuous (pairIntegrand w z τ θ T) := by
    unfold pairIntegrand kShiftFourierKernel kShiftHeat kShiftPhase
    fun_prop
  let μ := volume.restrict (Ioc (1:ℝ) 8)
  have hdom : Integrable (fun p : ℝ × ℝ => ‖w p.1‖ * ‖kShiftHeat τ θ p.2‖) (μ.prod volume) :=
    Integrable.mul_prod ((hw.norm.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (kShiftHeat_integrable ht hc).norm
  apply hdom.mono' hcont.aestronglyMeasurable
  have hae := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=(volume : Measure ℝ))).ae
    (show ∀ᵐ t : ℝ ∂μ, t ∈ Ioc 1 8 from ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with p hp
  change 1 < p.1 ∧ p.1 ≤ 8 at hp
  simp only [pairIntegrand,kShiftFourierKernel,norm_mul,Complex.norm_exp_ofReal_mul_I,
    norm_kShiftPhase,mul_one,norm_kShiftHeat]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht.le hp.1.le) hc.le))
    (Real.cosh_pos _).le

theorem contour_trace {w : ℝ → ℂ} (hw : Continuous w) {τ θ : ℝ}
    (ht : 0 < τ) (ha : θ ∈ Ioo (-(π/2)) (π/2)) (z T : ℝ) :
    phaseMean (lineJet w z τ θ 0) T =
      (Real.exp (-T*θ):ℂ) * windowK w z τ ((T:ℂ)*Complex.I) := by
  let μ := volume.restrict (Ioc (1:ℝ) 8)
  let F := pairIntegrand w z τ θ T
  have h1 (u : ℝ) :
      lineJet w z τ θ 0 u * kShiftPhase T u = ∫ t, F (t,u) ∂μ := by
    change lapMoment w 0 (lineLam z τ θ u) * _ = _
    rw [lapMoment,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 8),← integral_mul_const]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    have e : Complex.exp (lineLam z τ θ u * (t:ℂ)) =
        Complex.exp (((z*t:ℝ):ℂ)*Complex.I) * kShiftHeat (τ*t) θ u := by
      rw [kShiftHeat,←Complex.exp_add]
      congr 1
      unfold lineLam lineC lineArg
      push_cast
      ring
    simp only [e,monoPower,pow_zero,one_mul,F,pairIntegrand,kShiftFourierKernel]
    ring
  unfold phaseMean
  simp_rw [h1]
  have h2 := integral_integral_swap (μ:=μ) (ν:=volume) (f:=fun t u => F (t,u))
    (pairIntegrand_integrable hw ht ha z T)
  rw [←h2,windowK,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 8),
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(1:ℝ)) (b:=8))] with t ht'
  change (∫ u, w t * Complex.exp (((z*t:ℝ):ℂ)*Complex.I) * kShiftFourierKernel (τ*t) θ T u) = _
  rw [integral_const_mul]
  change _ * kShiftFourier (τ*t) θ T = _
  rw [kShiftFourier_eq_exp_K (mul_pos ht (one_pos.trans ht'.1)) ha]
  ring

end UniformDivisor.Spectral
end
end

/-! ## Principal Window -/

section
/-!
The boundary value of the shifted integral supplies the full exponential
spectral weight. No restriction is placed on the upper size of τ.
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex Filter DiAdditiveResearch DiAdditiveResearch.Signed
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralProbe BlueMod.CRK BlueMod.FI
open scoped Topology ContDiff

lemma cosh_le_exp_pos {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

theorem approach_angle {z τ Z : ℝ} (hsize : 1 ≤ Z) (hτ : 1/800 ≤ τ)
    (hz : |z| ≤ Z) (hu : τ ≤ 2*Z) (hl : Z ≤ |z|+τ) :
    ∀ᶠ θ in 𝓝[>] (-(π/2)), LineData z τ θ Z := by
  have hs : ∀ᶠ θ in 𝓝[>] (-(π/2)), Real.sin θ < -(1/2) :=
    (Real.continuous_sin.continuousWithinAt).eventually
      (gt_mem_nhds (by rw [Real.sin_neg,Real.sin_pi_div_two];norm_num))
  have hp : -(π/2) < π/2 := by linarith [Real.pi_pos]
  filter_upwards [hs,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
    with θ h1 h2 h3
  exact ⟨hsize,hτ,hz,hu,hl,⟨h2,h3⟩,h1.le⟩

theorem windowK_principal :
    ∃ D : ℝ, 0 < D ∧ ∀ {z τ Z : ℝ}, 1 ≤ Z → 1/800 ≤ τ → |z| ≤ Z →
      τ ≤ 2*Z → Z ≤ |z|+τ →
      ∀ g : WinTest τ (8*τ), ∀ {W : ℝ}, physicalJetBound g 6 W →
      ∀ t : ℝ, 0 ≤ t →
        Real.cosh (π*t)*‖windowK (intrinsicWeight g) z τ ((↑(2*t:ℝ))*Complex.I)‖ ≤
          D*W/Z*wdec (8*Z) t := by
  obtain ⟨D,hD,d⟩ := phaseMean_line
  refine ⟨D,hD,?_⟩
  intro z τ Z hsize hτ hz hu hl g W hw t ht
  let V := ‖windowK (intrinsicWeight g) z τ ((↑(2*t:ℝ))*Complex.I)‖
  have v0 : 0 ≤ V := norm_nonneg _
  have w0 := (norm_nonneg _).trans (hw 0 (by decide) 1 (by norm_num))
  have z0 := one_pos.trans_le hsize
  have hh : ∀ᶠ θ in 𝓝[>] (-(π/2)),
      Real.exp (-(2*t)*θ)*V ≤ D*W/Z ∧ (2*t)^3*(Real.exp (-(2*t)*θ)*V) ≤ D*W*(7*Z)^3/Z := by
    filter_upwards [approach_angle hsize hτ hz hu hl] with θ H
    have a := d H g hw (2*t) (by positivity)
    dsimp only at a
    rw [contour_trace (intrinsicWeight_smooth H.tpos g).continuous H.tpos H.angle,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at a
    exact a
  have hlim : Tendsto (fun θ => Real.exp (-(2*t)*θ)*V) (𝓝[>] (-(π/2))) (𝓝 (Real.exp (π*t)*V)) := by
    rw [show π*t = -(2*t)*(-(π/2)) by ring]
    exact (continuous_iff_continuousAt.mp
      (show Continuous (fun θ => Real.exp (-(2*t)*θ)*V) by fun_prop) _).continuousWithinAt
  have b0 := le_of_tendsto hlim (hh.mono fun _ h => h.1)
  have b3 := le_of_tendsto (hlim.const_mul ((2*t)^3)) (hh.mono fun _ h => h.2)
  have e := mul_le_mul_of_nonneg_right (cosh_le_exp_pos (mul_nonneg Real.pi_pos.le ht)) v0
  apply e.trans
  unfold wdec
  rcases le_or_gt t (8*Z) with le|gt
  · rw [max_eq_left le,div_self (by positivity : 8*Z ≠ 0),one_pow,mul_one]
    exact b0
  · have hp : 0 < t := lt_trans (by positivity) gt
    rw [max_eq_right gt.le,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    calc
      _ ≤ (2*t)^3*(Real.exp (π*t)*V) := by gcongr; linarith
      _ ≤ D*W*(7*Z)^3/Z := b3
      _ = D*W/Z*(7*Z)^3 := by ring
      _ ≤ _ := by gcongr;linarith

theorem multiplier_principal :
    ∃ D : ℝ, 0 < D ∧ ∀ {v τ Z : ℝ}, 1 ≤ Z → 1/800 ≤ τ → |v*τ| ≤ Z →
      τ ≤ 2*Z → Z ≤ |v*τ|+τ →
      ∀ g : WinTest τ (8*τ), ∀ {W : ℝ}, physicalJetBound g 6 W →
      ∀ r : ℝ, 1/4 ≤ r →
        ‖multOpp (modulateWindow g v).physical r‖ ≤ D*W/(8*Z)*rho (8*Z) r := by
  obtain ⟨D,hD,d⟩ := windowK_principal
  refine ⟨8*D,by positivity,?_⟩
  intro v τ Z hsize hτ hz hu hl g W hw r hr
  have ht : 0 < τ := by linarith
  have he : 2*spectralOrder r = ((2*tpar r:ℝ):ℂ)*Complex.I := by
    rw [KuzOpp.spectralOrder_eq]
    have h0 : thpar r = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr)
    rw [h0]
    push_cast
    ring
  rw [multiplier_normalized ht,he,rho]
  have hb := d hsize hτ hz hu hl g hw (tpar r) (Real.sqrt_nonneg _)
  have hc := Real.cosh_pos (π*tpar r)
  exact ((le_div_iff₀ hc).mpr ((mul_comm ..).trans_le hb)).trans_eq (by ring)

end UniformDivisor.Spectral
end
end

/-! ## Complementary Window -/

section
/-!
The complementary spectrum is treated on the real contour. The direct
bound and a single integration by parts give a uniform estimate in
both the physical scale and the modulation.
-/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Real Complex Filter DiAdditiveResearch DiAdditiveResearch.Signed
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralProbe BlueMod.CRK BlueMod.FI
open scoped Topology ContDiff

def kernelBase := SpectralKernel.K (1/2) (1/1600)

lemma kernelBase_pos : 0 < kernelBase := SpectralKernel.K_pos _ (by norm_num)

theorem real_kernel_bound {τ α : ℝ} (ht : 1/800 ≤ τ) (ha : |α| ≤ 1/2) :
    (1+τ) * SpectralKernel.K α τ ≤ 2 * kernelBase := by
  have hp : 0 < τ := by linarith
  unfold kernelBase SpectralKernel.K
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono ((SpectralKernel.integrable_integrand α hp).const_mul _)
    ((SpectralKernel.integrable_integrand (1/2) (by norm_num : (0:ℝ)<1/1600)).const_mul _)
  intro u
  have h1 : (1+τ)*Real.exp (-τ*Real.cosh u) ≤ 2*Real.exp (-(1/1600)*Real.cosh u) := by
    have hle : 1+τ ≤ 2*Real.exp (τ/2) := by linarith [Real.add_one_le_exp (τ/2)]
    apply (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh u)
      (show 0 ≤ τ-1/1600 by linarith)]
  have h2 : Real.cosh (α*u) ≤ Real.cosh (1/2*u) := by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  dsimp only [SpectralKernel.integrand]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul h1 h2 (Real.cosh_pos _).le (by positivity)

theorem elementary_window_bound {v τ : ℝ} (ht : 0 < τ) (hv : v*τ ≠ 0)
    (g : WinTest τ (8*τ)) {W : ℝ} (hw : physicalJetBound g 6 W)
    (r : ℝ) (n : ℕ) (hn : n ≤ 6) :
    ‖multOpp (modulateWindow g v).physical r‖ * |v*τ|^n ≤
      14*W * SpectralKernel.K (2*spectralOrder r).re τ := by
  let w (j : ℕ) := iteratedDeriv j (intrinsicWeight g)
  have h := intrinsicWeight_smooth ht g
  have d := oscillatory_K_integral (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 8)
    ht hv n w (by simpa [w] using h.continuous)
    (fun j _ t _ => hasDerivAt_compact_iteratedDeriv h j t)
    (fun j _ => (h.continuous_iteratedDeriv j (by simp)).continuousOn)
    (fun j _ => intrinsicWeight_jets_boundary ht g j) (hw n hn) (2*spectralOrder r)
  simp only [w,iteratedDeriv_zero,intrinsicWeight,mul_one] at d
  rw [multiplier_normalized ht,norm_mul,Complex.norm_ofNat]
  have h1 := mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2)
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |v*τ|^n)).trans_eq
  field_simp [(abs_pos.mpr hv).ne']
  ring

theorem multiplier_complementary {v τ Z : ℝ} (hsize : 1 ≤ Z) (ht : 1/800 ≤ τ)
    (hv : v*τ ≠ 0) (hl : Z ≤ |v*τ|+τ)
    (g : WinTest τ (8*τ)) {W : ℝ} (hw : physicalJetBound g 6 W)
    (r : ℝ) (hr : 3/16 ≤ r) (hr' : r ≤ 1/4) :
    ‖multOpp (modulateWindow g v).physical r‖ ≤
      (448*kernelBase)*W/(8*Z)*rho (8*Z) r := by
  have hp : 0 < τ := by linarith
  have hz := one_pos.trans_le hsize
  have w0 := (norm_nonneg _).trans (hw 0 (by decide) 1 (by norm_num))
  have hs : |(2*spectralOrder r).re| ≤ 1/2 := by
    have he : (2*spectralOrder r).re = 2*thpar r := by rw [KuzOpp.spectralOrder_eq];norm_num
    have hh : 0 ≤ thpar r := Real.sqrt_nonneg _
    have hth : thpar r ≤ 1/4 := by
      unfold thpar
      apply Real.sqrt_le_iff.mpr
      constructor <;> linarith
    rw [he,abs_of_nonneg (by positivity)]
    linarith
  have a := real_kernel_bound ht hs
  have d0 := elementary_window_bound hp hv g hw r 0 (by decide)
  have d1 := elementary_window_bound hp hv g hw r 1 (by decide)
  rw [pow_zero,mul_one] at d0
  rw [pow_one] at d1
  have he : tpar r = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr')
  rw [rho,he,wdec,mul_zero,Real.cosh_zero,div_one,max_eq_left (by positivity),
    div_self (by positivity),one_pow,mul_one,mul_one,le_div_iff₀ (by positivity)]
  have b := add_le_add d1 (mul_le_mul_of_nonneg_right d0 hp.le)
  have h := mul_le_mul_of_nonneg_left hl (norm_nonneg (multOpp (modulateWindow g v).physical r))
  have c := mul_le_mul_of_nonneg_left a (show 0 ≤ 14*W by positivity)
  have k := kernelBase_pos
  linarith only [h,b,c,mul_nonneg k.le w0]

theorem multiplier_large_scale :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {v τ Z : ℝ}, 1 ≤ Z → 1/800 ≤ τ → v*τ ≠ 0 →
      |v*τ| ≤ Z → τ ≤ 2*Z → Z ≤ |v*τ|+τ →
      ∀ g : WinTest τ (8*τ), ∀ {W : ℝ}, physicalJetBound g 6 W →
      ∀ r : ℝ, 3/16 ≤ r →
        ‖multOpp (modulateWindow g v).physical r‖ ≤ D*W/(8*Z)*rho (8*Z) r := by
  obtain ⟨D,hD,d⟩ := multiplier_principal
  let C := max 1 (max D (448*kernelBase))
  refine ⟨C,le_max_left ..,?_⟩
  intro v τ Z hsize ht hv hz hu hl g W hw r hr
  have w0 := (norm_nonneg _).trans (hw 0 (by decide) 1 (by norm_num))
  have z0 := one_pos.trans_le hsize
  have up (c : ℝ) (hc : c ≤ C) : c*W/(8*Z)*rho (8*Z) r ≤ C*W/(8*Z)*rho (8*Z) r :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc w0) (by positivity)) (rho_nonneg (by positivity) r)
  rcases le_total (1/4) r with h|h
  · exact (d hsize ht hz hu hl g hw r h).trans (up _ ((le_max_left ..).trans (le_max_right ..)))
  · exact (multiplier_complementary hsize ht hv hl g hw r hr h).trans
      (up _ ((le_max_right ..).trans (le_max_right ..)))

end UniformDivisor.Spectral
end
end

/-! ## Window Sieve -/

section
/-!
Sparse geometric sieve on all Bessel scales. The small scale input uses
the multiplier of DeshouillersIwaniec1982AdditiveDivisor2over3 part 048
(Goldbach-Proofs contributors, Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex DiAdditiveResearch.Signed BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate ContDiff

lemma window_dominates {W U : ℝ} (hw : 0 ≤ W) (hu : 0 ≤ U) : W ≤ windowConstant W U := by
  have h : W ≤ 112*Real.cosh (π/2)*W := le_mul_of_one_le_left hw
    (by linarith [Real.one_le_cosh (π/2)])
  unfold windowConstant
  exact (h.trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem window_multiplier :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {τ : ℝ} (_hτ : 0 < τ) (g : WinTest τ (8*τ))
      (v W U : ℝ) (N : ℕ), 6 ≤ N → physicalJetBound g N W → logJetBound g U →
      1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      let Y := 8*max |v*τ| (τ/2)
      ∀ r : ℝ, 3/16 ≤ r →
      ‖multOpp (modulateWindow g v).physical r‖ ≤
        (A*(windowConstant W U*(2+max 0 (Real.log (2/τ)))/Y))*rho Y r := by
  obtain ⟨A,hA,ha⟩ := multiplier_large_scale
  refine ⟨A,hA,?_⟩
  intro τ hτ g v W U N hN hW hU hz hab Y r hr
  have hY0 : 0 < Y := by unfold Y; positivity
  have hw := (norm_nonneg _).trans (hW 0 (Nat.zero_le N) 1 (by norm_num))
  have hu := (norm_nonneg _).trans (hU (Real.log τ)
    (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
  have hD := windowConstant_nonneg hw hu
  have a0 := one_pos.trans_le hA
  rcases le_total (8*τ) (1/100) with hcut|hcut
  · have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
    rw [max_eq_right hlog]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (absorb_window_budget hτ hcut hz hw hu (by omega) hab) hY0.le).trans
      (le_mul_of_one_le_left (by positivity) hA)) (rho_nonneg hY0.le r))
    rw [show Y = 8*|v*τ| from congrArg (8*·) (max_eq_left (by linarith))]
    have hs := intrinsicWeight_smooth hτ g
    apply uniform_physical_multiplier hτ hcut hz g N (by omega) (fun j => iteratedDeriv j (intrinsicWeight g))
    · funext t; simp [intrinsicWeight]
    · simpa using hs.continuous
    · intro j hj t _
      rw [iteratedDeriv_succ]
      exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt
    · intro j _; exact (hs.continuous_iteratedDeriv j (by simp)).continuousOn
    · intro j _; exact intrinsicWeight_jets_boundary hτ g j
    · exact hW
    · exact hU
    · exact hr
  · have h1 := hz.trans (le_max_left |v*τ| (τ/2))
    have h2 : τ ≤ 2*max |v*τ| (τ/2) := by linarith [le_max_right |v*τ| (τ/2)]
    have h3 : max |v*τ| (τ/2) ≤ |v*τ| + τ := max_le (by linarith) (by linarith)
    have h4 : physicalJetBound g 6 W := fun j hj => hW j (hj.trans hN)
    apply (ha h1 (by linarith) (abs_pos.mp (one_pos.trans_le hz)) (le_max_left ..)
      h2 h3 g h4 r hr).trans
    apply mul_le_mul_of_nonneg_right _ (rho_nonneg hY0.le r)
    rw [← mul_div_assoc]
    have h5 := (window_dominates hw hu).trans (le_mul_of_one_le_right hD
      (show 1 ≤ 2+max 0 (Real.log (2/τ)) by linarith [le_max_left 0 (Real.log (2/τ))]))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 a0.le) hY0.le

theorem sparse_window_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ))
      (v P Q W U : ℝ) (N : ℕ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0) (s : ℕ),
      0 < s → (s:ℝ) ≤ 2*Q → (∀ m ∈ M, s ∣ m.natAbs) →
      6 ≤ N → physicalJetBound g N W → logJetBound g U →
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*max |v*τ| (τ/2)
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum hτ g v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
      (windowConstant W U*(2+max 0 (Real.log (2/τ)))/Y)*
        √(C*(Y^2+√s)*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        √(C*(Y^2+4*P*Q/s)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨C,hC,H⟩ := sparse_geometric_bound he he'
  obtain ⟨A,hA,a⟩ := window_multiplier
  have a0 := one_pos.trans_le hA
  refine ⟨A*C,by positivity,?_⟩
  intro τ hτ g v P Q W U N J M c d hJ hM s hs hsQ hd hN hW hU hP hQ hz hab hj hm Y
  have hw := (norm_nonneg _).trans (hW 0 (Nat.zero_le N) 1 (by norm_num))
  have hu := (norm_nonneg _).trans (hU (Real.log τ)
    (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
  have hD := windowConstant_nonneg hw hu
  have hY : 1 ≤ Y := by unfold Y;linarith [le_max_left |v*τ| (τ/2)]
  have hY0 := one_pos.trans_le hY
  have t := a hτ g v W U N hN hW hU hz hab
  apply (H hτ g v P Q Y _ J M c d hJ hM s hs hsQ hd hP hQ hY _ hj hm t).trans_eq
  · have e (x y w : ℝ) : √(A*C*x*y*w) = √A * √(C*x*y*w) := by
      rw [show A*C*x*y*w=A*(C*x*y*w) by ring,Real.sqrt_mul a0.le]
    rw [e,e]
    have eq (b u v : ℝ) : A*b*u*v=b*(√A*u)*(√A*v) := by
      linear_combination -b*u*v * Real.sq_sqrt a0.le
    exact eq _ _ _
  · positivity

end UniformDivisor.Spectral
end
end

/-! ## Profile Signed -/

section
/-! Interpolated level-one bounds with an oscillating opposite-sign multiplier. -/
noncomputable section
namespace UniformDivisor.Spectral
open DiAdditiveResearch.Signed Real Complex Set BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate

set_option maxHeartbeats 900000 in
theorem profile_sparse_geometric_bound (hmass : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v P Q y B : ℝ)
      (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0) (D : ℕ),
      0 < D → (D:ℝ) ≤ 2*Q → (∀ m ∈ M, D ∣ m.natAbs) →
      0 < P → 0 < Q → 1 ≤ y → 0 ≤ B →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
        B*√(C*(y^2+y*(D:ℝ)^(1/4:ℝ))*((Q+1)*y)^ε * ∑ m ∈ M, ‖d m‖^2) *
          √(C*(y^2+4*P*Q/D)*((P+1)*y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  have he0 : 0 < ε/8 := by positivity
  obtain ⟨C,hC,H⟩ := profile_singleton_row hmass he0 (by linarith)
  obtain ⟨G,hG,τ⟩ := tau_bound he0
  let A := 1+G
  have hA : 1 ≤ A := le_add_of_nonneg_right hG.le
  have hA' := one_pos.trans_le hA
  refine ⟨4*A^3*C,by positivity,?_⟩
  intro a b ha g v P Q y B J M c d hJ hM D hD hd hdiv hP hQ hy hB hj hm hψ
  let Z := 4*(Q+1)*(P+1)
  let t := (Z*y)^(ε/8)
  obtain ⟨z1,zp,zq,zr,zx,zd,ze⟩ := sparse_ranges hP hQ hD hd
  have z0 : 0 < Z := one_pos.trans_le z1
  have y0 := one_pos.trans_le hy
  have t1 : 1 ≤ t := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le z1 hy) he0.le
  have t0 := one_pos.trans_le t1
  have ct : DivisorCost Z (A*t) := by
    intro n hn hu
    apply (τ n hn).trans
    exact mul_le_mul (le_add_of_nonneg_left one_pos.le)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hu.trans (le_mul_of_one_le_right z0.le hy)) he0.le)
      (by positivity) hA'.le
  have pos : 0 < 4*P*Q/D := by positivity
  have Hrow := H ha g v _ y B Z D pos hy hB zd zx hψ
  have s := sparse_int (pair_selberg ha _) Hrow (by positivity) (by positivity) ct hD zd M J d c
    (fun m h => ⟨hM _ h,(hm _ h).trans zq,hdiv _ h⟩) (fun n h => ⟨hJ _ h,(hj _ h).trans zp⟩)
    (fun m i n j => by
      have l : (m.natAbs:ℝ)*n.natAbs ≤ 4*P*Q :=
        (mul_le_mul (hm m i) (hj n j) (by positivity) (by positivity)).trans_eq (by ring)
      exact ⟨l.trans zr,l.trans_eq ze.symm⟩)
  have eq : (∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
      modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne) =
      ∑ m ∈ M, conj (d m) * ∑ n ∈ J, c n * pair a (phaseWeight g v) m.natAbs n.natAbs := by
    rw [←Finset.sum_attach M]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [←Finset.sum_attach J]
    exact congrArg (fun z => conj (d m)*z) (Finset.sum_congr rfl fun (n : ↥J) _ =>
      congrArg (fun z => c n*z) (pair_eq_int ha g v (hM m m.2) (hJ n n.2)).symm)
  rw [eq]
  exact s.trans (spectral_product hC.le hA'.le (by positivity) (by positivity)
    hP hQ hy hB he he' t rfl (one_le_mul_of_one_le_of_one_le hA t1))

theorem profile_sparse_window_sieve (hmass : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ))
      (v P Q W U : ℝ) (N : ℕ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0) (s : ℕ),
      0 < s → (s:ℝ) ≤ 2*Q → (∀ m ∈ M, s ∣ m.natAbs) →
      6 ≤ N → physicalJetBound g N W → logJetBound g U →
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*max |v*τ| (τ/2)
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum hτ g v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
      (windowConstant W U*(2+max 0 (Real.log (2/τ)))/Y)*
        √(C*(Y^2+Y*(s:ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        √(C*(Y^2+4*P*Q/s)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨C,hC,H⟩ := profile_sparse_geometric_bound hmass he he'
  obtain ⟨A,hA,a⟩ := window_multiplier
  have a0 := one_pos.trans_le hA
  refine ⟨A*C,by positivity,?_⟩
  intro τ hτ g v P Q W U N J M c d hJ hM s hs hsQ hd hN hW hU hP hQ hz hab hj hm Y
  have hw := (norm_nonneg _).trans (hW 0 (Nat.zero_le N) 1 (by norm_num))
  have hu := (norm_nonneg _).trans (hU (Real.log τ)
    (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
  have hD := windowConstant_nonneg hw hu
  have hY : 1 ≤ Y := by unfold Y;linarith [le_max_left |v*τ| (τ/2)]
  have hY0 := one_pos.trans_le hY
  have t := a hτ g v W U N hN hW hU hz hab
  apply (H hτ g v P Q Y _ J M c d hJ hM s hs hsQ hd hP hQ hY _ hj hm t).trans_eq
  · have e (x y w : ℝ) : √(A*C*x*y*w) = √A * √(C*x*y*w) := by
      rw [show A*C*x*y*w=A*(C*x*y*w) by ring,Real.sqrt_mul a0.le]
    rw [e,e]
    have eq (b u v : ℝ) : A*b*u*v=b*(√A*u)*(√A*v) := by
      linear_combination -b*u*v * Real.sq_sqrt a0.le
    exact eq _ _ _
  · positivity

end UniformDivisor.Spectral
end
end

/-! ## Profile Grid -/

section
/-!
Application to a nonseparable weight and to arithmetic rectangles.

Adapted from the Goldbach-Proofs contributors,
DeshouillersIwaniec1982AdditiveDivisor2over3, parts 049, 054 and 057
(Apache-2.0).
-/
noncomputable section
namespace UniformDivisor.Spectral
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open DiAdditiveResearch.Signed DiAdditiveResearch.Arithmetic BlueMod.FI BlueMod.CRK
open scoped Topology ContDiff ComplexConjugate

set_option maxHeartbeats 1300000 in
theorem profile_sparse_joint_sieve (hmass : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (v P Q : ℝ) (N A B : ℕ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
      (F : ℕ → ℕ → ℝ → ℂ) (g : ℕ → ℕ → WinTest τ (8*τ)) (W U : ℕ → ℕ → ℝ),
      (∀ m t, F 0 m t = 0) → (∀ n t, F n 0 t = 0) →
      (∀ a < A, ∀ b < B, (g a b).physical = mixedStep F a b) →
      (∀ n ∈ J, n.natAbs ≤ A) → (∀ m ∈ M, m.natAbs ≤ B) →
      ∀ s : ℕ, 0 < s → (s:ℝ) ≤ 2*Q → (∀ m ∈ M, s ∣ m.natAbs) → 6 ≤ N →
      (∀ a < A, ∀ b < B, physicalJetBound (g a b) N (W a b) ∧ logJetBound (g a b) (U a b)) →
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*max |v*τ| (τ/2)
      ‖jointModulatedSum hτ v J M c d hJ hM F‖ ≤
      (∑ a ∈ Finset.range A,∑ b ∈ Finset.range B,windowConstant (W a b) (U a b))*
        ((2+max 0 (Real.log (2/τ)))/Y*
        Real.sqrt (C*(Y^2+Y*(s:ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2)) := by
  obtain ⟨C,hC,hs⟩ := profile_sparse_window_sieve hmass he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ v P Q N A B J M c d hJ hM F g W U h₁ h₂ hg hA hB s hpos hcap hdiv hN hjets hP hQ hz hab hj hm
  let Y := 8*max |v*τ| (τ/2)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hlog := le_max_left 0 (Real.log (2/τ))
  let T := ((2+max 0 (Real.log (2/τ)))/Y*
        Real.sqrt (C*(Y^2+Y*(s:ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2))
  rw [jointModulatedSum_decompose hτ v J M c d hJ hM F h₁ h₂ A B hA hB g hg]
  apply le_trans (norm_sum_le _ _)
  calc _ ≤ ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,windowConstant (W a b) (U a b)*T := by
            apply Finset.sum_le_sum
            intro a ha
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
            intro b hb
            obtain ⟨hw,hu⟩ := hjets a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
            have hW0 := (norm_nonneg _).trans (hw 0 (Nat.zero_le N) 1 (by norm_num))
            have hU0 := (norm_nonneg _).trans (hu (Real.log τ)
              (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
            have hD := windowConstant_nonneg hW0 hU0
            have hB0 : 0 ≤ windowConstant (W a b) (U a b)*(2+max 0 (Real.log (2/τ)))/Y := by positivity
            have h := hs hτ (g a b) v P Q (W a b) (U a b) N J M (aboveIndex a c) (aboveIndex b d)
              hJ hM s hpos hcap hdiv hN hw hu hP hQ hz hab hj hm
            dsimp only at h
            refine h.trans ?_
            dsimp only [T]
            calc _ ≤ (windowConstant (W a b) (U a b)*(2+max 0 (Real.log (2/τ)))/Y) *
                        Real.sqrt (C*(Y^2+Y*(s:ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
                        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
                      have eqv (p b : ℝ) (hp : 0 < p) (hb : 0 ≤ b) (S : Finset ℤ) (k : ℕ) (f : ℤ → ℂ) :
                          Real.sqrt (C*(Y^2+b)*((p+1)*Y)^ε * ∑ n ∈ S, ‖aboveIndex k f n‖^2) ≤
                          Real.sqrt (C*(Y^2+b)*((p+1)*Y)^ε * ∑ n ∈ S, ‖f n‖^2) :=
                        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mask_energy_le k f S) (by positivity))
                      exact mul_le_mul (mul_le_mul_of_nonneg_left (eqv Q (Y*(s:ℝ)^(1/4:ℝ)) hQ (by positivity) M b d) hB0) (eqv P (4*P*Q/(s:ℝ)) hP (by positivity) J a c)
                        (Real.sqrt_nonneg _) (mul_nonneg hB0 (Real.sqrt_nonneg _))
                 _ = _ := by ring
       _ = _ := by simp only [Finset.sum_mul,T,Y]

set_option maxHeartbeats 1300000 in
theorem profile_sparse_hessian_sieve (hmass : HybridMass) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (v P Q D U : ℝ) (N A B : ℕ)
      (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
      (F : ℝ → ℝ → ℝ → ℂ),
      (∀ x y, ContDiff ℝ ∞ (F x y)) → (∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0) →
      (∀ y t, F 0 y t = 0) → (∀ x t, F x 0 t = 0) →
      0 < P → 0 < Q → (A:ℝ) ≤ 2*P → (B:ℝ) ≤ 2*Q →
      (∀ n ∈ J, n.natAbs ≤ A) → (∀ m ∈ M, m.natAbs ≤ B) →
      ∀ s : ℕ, 0 < s → (s:ℝ) ≤ 2*Q → (∀ m ∈ M, s ∣ m.natAbs) → 6 ≤ N → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      0 ≤ D → 0 ≤ U →
      (∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun x y => inJets F l x y t) D) →
      (∀ l ≤ 6, ∀ u ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun x y => logJets F l x y u) U) →
      let Y := 8*max |v*τ| (τ/2)
      ‖jointModulatedSum hτ v J M c d hJ hM (fun n m t => F ((n:ℝ)/P) ((m:ℝ)/Q) (t/τ))‖ ≤
        4*windowConstant D U*((2+max 0 (Real.log (2/τ)))/Y*
        Real.sqrt (C*(Y^2+Y*(s:ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε*∑ m ∈ M, ‖d m‖^2)*
        Real.sqrt (C*(Y^2+4*P*Q/(s:ℝ))*((P+1)*Y)^ε*∑ n ∈ J, ‖c n‖^2)) := by
  obtain ⟨C,hC,H⟩ := profile_sparse_joint_sieve hmass he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ v P Q D U N A B J M c d hJ hM F hF hs h₁ h₂ hP hQ hA hB hJ' hM' s hpos hcap hdiv hN hz hab hD hU hphys hlog
  let S (n m : ℕ) (t : ℝ) := F ((n:ℝ)/P) ((m:ℝ)/Q) (t/τ)
  let g (i j : ℕ) := windowOfNormalized hτ
    (cellDifference F (i/P) (((i:ℝ)+1)/P) (j/Q) (((j:ℝ)+1)/Q)) (cell_smooth hF _ _ _ _) (cell_support hs _ _ _ _)
  have hg (i j : ℕ) : (g i j).physical = mixedStep S i j := by
    funext t
    change (windowOfNormalized _ _ _ _).physical _ = _
    rw [windowOfNormalized_physical]
    simp only [cellDifference,mixedStep,S,Nat.cast_add,Nat.cast_one]
  have hbound := H hτ v P Q N A B J M c d hJ hM S g (fun _ _ => D/(P*Q)) (fun _ _ => U/(P*Q))
    (by intro n t; simpa [S] using h₁ ((n:ℝ)/Q) (t/τ))
    (by intro n t; simpa [S] using h₂ ((n:ℝ)/P) (t/τ))
    (fun i _ j _ => hg i j) hJ' hM' s hpos hcap hdiv hN
    (fun i hi j hj => sampled_window_jets hτ hP hQ F hF hs N i j
      (le_trans (by exact_mod_cast hi : (i:ℝ)+1 ≤ A) hA)
      (le_trans (by exact_mod_cast hj : (j:ℝ)+1 ≤ B) hB) hphys hlog)
    hP hQ hz hab
    (fun n hn => (by exact_mod_cast hJ' n hn : (n.natAbs:ℝ) ≤ A).trans hA)
    (fun m hm => (by exact_mod_cast hM' m hm : (m.natAbs:ℝ) ≤ B).trans hB)
  dsimp only at hbound ⊢
  have hfactor : 0 ≤ (2+max 0 (Real.log (2/τ)))/(8*max |v*τ| (τ/2)) := by
    positivity
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hfactor (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hwin := windowConstant_nonneg hD hU
  have hw : windowConstant (D/(P*Q)) (U/(P*Q)) = windowConstant D U/(P*Q) := by unfold windowConstant; ring
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hw]
  have hprod : (A:ℝ)*(B:ℝ) ≤ 4*(P*Q) := (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right hprod (div_nonneg hwin (mul_pos hP hQ).le)
  calc _ = ((A:ℝ)*(B:ℝ))*(windowConstant D U/(P*Q)) := by ring
       _ ≤ _ := hh
       _ = _ := by field_simp [hP.ne',hQ.ne']

set_option maxHeartbeats 1300000 in
theorem profile_sparse_arithmetic_rectangle (hmass : HybridMass) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i : ℕ) (M R x H K : ℝ),
    0 < M → x ∈ Icc (M/2) (4*M) → 0 < R → 0 < H → 0 < K → 0 < g → 0 < h/g →
    ∀ (U B : Finset ℕ) (flip : Bool), (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let d := h/g
    let Q := (d:ℝ)*H
    let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
    let v := orientation flip*Real.sqrt (x/((g:ℝ)*d))
    let p := Real.sqrt (H*x/((g:ℝ)*K))/R
    let F := smoothBoxWindow W h g i R x p (v*τ/2)
    let Y := 8*max |v*τ| (τ/2)
    ∀ (N : ℕ) (D E : ℝ), 6 ≤ N → 0 ≤ D → 0 ≤ E → 1/2 ≤ H →
      1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun a b => inJets F l a b t) D) →
      (∀ l ≤ 6, ∀ t ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun a b => logJets F l a b t) E) →
      ‖arithmeticRectangle W h g i M R x flip U B‖ ≤
        4*windowConstant D E*((2+max 0 (Real.log (2/τ)))/Y*
          Real.sqrt (C*(Y^2+Y*(d:ℝ)^(1/4:ℝ))*((Q+1)*Y)^ε*(∑ u ∈ U,‖frequencyCoeff flip u‖^2))*
          Real.sqrt (C*(Y^2+4*K*Q/(d:ℝ))*((K+1)*Y)^ε*(B.card:ℝ))) := by
  obtain ⟨C,hC,S⟩ := profile_sparse_hessian_sieve hmass hε hε'
  refine ⟨C,hC,?_⟩
  intro W hW h g i M R x H K hM hx hR hH hK hg hd U B flip hu hb hU hB
  dsimp only
  intro N D E hN hD hE hhalf hz hab phys logs
  let d := h/g
  let Q := (d:ℝ)*H
  let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
  let v := orientation flip*Real.sqrt (x/((g:ℝ)*d))
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  let F := smoothBoxWindow W h g i R x p (v*τ/2)
  have hτ : 0 < τ := by dsimp only [τ,d];positivity
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr hd) hH
  have w₁ : ∀ n ∈ transverseIndices B,n.natAbs ≤ ⌊2*K⌋₊ := by
    intro n hn;obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hn
    simp only [Int.natAbs_natCast];apply Nat.le_floor
    linarith [(div_le_iff₀ hK).mp (hB b hb').2]
  have w₂ : ∀ m ∈ spectralIndices d U,m.natAbs ≤ ⌊2*Q⌋₊ := by
    intro m hm;obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hm
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast];apply Nat.le_floor;push_cast
    have hd' : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    have hu' := (div_le_iff₀ hH).mp (hU u hu').2
    dsimp only [Q]; nlinarith only [mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ 2*H by linarith) hd']
  have eq := arithmetic_rectangle_smooth_spectral W hW h g i hM hx hR hH hK hg hd U B hu hb flip hU hB
  rw [eq]
  have hcap : (d:ℝ) ≤ 2*Q := by
    dsimp only [Q]
    nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  have hdiv (m : ℤ) (hm : m ∈ spectralIndices d U) : d ∣ m.natAbs := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact dvd_mul_left d u
  have estimate := S hτ v K Q D E N ⌊2*K⌋₊ ⌊2*Q⌋₊ (transverseIndices B) (spectralIndices d U)
    (fun _ => 1) (fun m => conj (frequencyCoeff flip (m.natAbs/d))) (transverseIndices_pos hb) (spectralIndices_neg hd hu) F
    (smoothBoxWindow_frequency_smooth W h g i R x p (v*τ/2)) (fun _ _ _ ht => smoothBoxWindow_support _ _ _ _ _ _ _ _ _ _ ht)
    (fun s t => (smoothBoxWindow_axes W h g i R x p (v*τ/2) s t).1) (fun s t => (smoothBoxWindow_axes W h g i R x p (v*τ/2) s t).2)
    hK hQ (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) w₁ w₂ d hd hcap hdiv hN hz hab hD hE phys logs
  have inj {u v : ℕ} (he : -(u:ℤ)*(d:ℤ) = -(v:ℤ)*(d:ℤ)) : u=v := by
    have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact_mod_cast neg_injective ((mul_left_inj' hd').mp he)
  dsimp only at estimate
  unfold spectralIndices transverseIndices at estimate
  simp only [Complex.norm_conj,norm_one,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at estimate
  rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)] at estimate
  have dd : 0 < d := hd
  have ecard : (B.image (fun b : ℕ => (b:ℤ))).card = B.card := Finset.card_image_of_injective B (fun a b eq => Int.natCast_inj.mp eq)
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Nat.mul_div_cancel _ dd,ecard] at estimate
  simpa only [Q,τ,d,v,p,F,transverseIndices,spectralIndices] using estimate

end UniformDivisor.Spectral
end
end
