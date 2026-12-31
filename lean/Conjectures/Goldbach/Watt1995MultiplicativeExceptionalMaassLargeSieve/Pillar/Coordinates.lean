import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.CuspMeans
-- SPDX-License-Identifier: Apache-2.0

/-! ### ApexBasic -/

/-! Classical coordinates for the smooth representatives and normalized prime correspondences. -/

noncomputable section
namespace WattSum.Cusps.Apex
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ContDiff Laplacian

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}


lemma chart_smooth (F : smoothL2Domain N) :
    ContDiffOn ℝ ∞ (F.val ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  fun z hz => (F.property.2.1 (⟨z,hz⟩:ℍ)).contDiffWithinAt

lemma chart_lap (F : smoothL2Domain N) (z : ℍ) :
    -z.im ^ 2 * Δ (F.val ∘ ofComplex) z = hyperbolicLaplacian F.val z := by
  rw [hyperbolicLaplacian_eq_nAtive ((F.property.2.1 z).of_le (by simp)),
    Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow]
  rfl

lemma chart_modular (F : smoothL2Domain N) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 N) (z : ℍ) :
    F.val (g • z) = (1 : DirichletCharacter ℂ N) (g 1 1) * F.val z := by
  have hd : (g.val 0 0 : ZMod N) * g.val 1 1 = 1 := by
    have hm := congrArg (Int.cast (R := ZMod N)) g.property
    rw [Matrix.det_fin_two] at hm
    simpa only [Int.cast_sub, Int.cast_mul,Int.cast_one, Gamma0_mem.mp hg,
      mul_zero,sub_zero] using hm
  have hu : IsUnit (g.val 1 1:ZMod N) :=
    isUnit_of_mul_isUnit_right (hd.symm ▸ isUnit_one)
  rw [MulChar.one_apply hu,one_mul]
  have hi := F.property.1 ⟨effectiveProjection g,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩ z
  change F.val (effectiveProjection g • z) = F.val z at hi
  rwa [effectiveProjection_smul] at hi

lemma chart_hecke (hN : 0 < N) (F : smoothL2Domain N) (hp : p.Prime) (hpN : ¬p ∣ N)
    {a : ℂ} (h : heckeCorrespondence hN hp.pos (smoothL2Embedding N F) =
      a • smoothL2Embedding N F) (z : ℍ) :
    ((1 : DirichletCharacter ℂ N) p * F.val (ofComplex (p * z)) +
      ∑ b ∈ range p, F.val (ofComplex ((z + b) / p))) / √p = a * F.val z := by
  have hc := hp.coprime_iff_not_dvd.mpr hpN
  have he : smoothHeckeCorrespondence hN hp.pos F = a • F :=
    smoothL2Embedding_injective N (by rw [smoothHeckeCorrespondence_embedding,h,map_smul])
  have hf := congrFun (smoothHeckeCorrespondence_val hN hp hc F).symm z
  rw [he] at hf
  refine Eq.trans ?_ hf
  rw [MulChar.one_apply (ZMod.isUnit_iff_coprime _ _ |>.mpr hc),one_mul,div_eq_inv_mul,
    normalisedPrimeFunction,primeFunction,dilationFunction,upperSum,← coe_widthDilation_smul hp.pos,
    ofComplex_apply, Finset.sum_range]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← Int.cast_natCast,← coe_upperReal_smul hp.pos, ofComplex_apply]

lemma chart_cuspidal (hN : 0 < N) (hc : IsAllCuspidal hN F) (g : SL(2,ℤ)) (z : ℍ) :
    ∫ x in (0 : ℝ)..N, F.val (g • (x +ᵥ z)) = 0 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh := modularCusp_affine_integral hN F g z.im_pos (inv_pos.mpr hn)
    ((N:ℝ)⁻¹*z.re) N 1 (by simp [hn.ne'])
  rw [hc _ _ (mul_pos (inv_pos.mpr hn) z.im_pos),mul_zero] at hh
  refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_) hh
  unfold modularCuspChart
  apply congrArg F.val
  apply congrArg (fun w : ℍ => g • w)
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (x +ᵥ z).re = (widthDilation hN • _ : ℍ).re
    rw [widthDilation_re]
    simp [horocyclePoint,mul_add,←mul_assoc,hn.ne',add_comm]
  · change (x +ᵥ z).im = (widthDilation hN • _ : ℍ).im
    rw [widthDilation_im]
    simp [horocyclePoint,←mul_assoc,hn.ne']

end WattSum.Cusps.Apex
end

/-! ### ApexDecay -/

/-! Polynomial growth at the inverse height scale, from the full Fourier expansion. -/

noncomputable section
namespace WattSum.Cusps.Apex
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ContDiff Laplacian

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}


open SpectralKernel
open scoped Real
open Set
variable {n' m : ℕ} {j : ℤ} {C : ℝ} {a : ℤ → ℂ}

section
variable {n : ℕ}
open Real
variable {u : ℝ}

lemma exponential_moment (hx : 0 < x) (n : ℕ) :
    x^n * exp (-x) ≤ n.factorial := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (n.factorial:ℝ)]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp x hx.le n)

lemma cosh_weight (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hu : 0 ≤ u) (hn : 2 ≤ n) :
    cosh (r*u)*exp u ≤ 2*cosh u^n := by
  have he : cosh (r*u) ≤ cosh u := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (mul_nonneg hr hu),abs_of_nonneg hu]; nlinarith)
  have hh : exp u ≤ 2*cosh u := by
    rw [cosh_eq]
    linarith [exp_pos (-u)]
  have ho := one_le_cosh u
  calc
    _ ≤ cosh u*(2*cosh u) := mul_le_mul he hh (exp_pos _).le (cosh_pos _).le
    _ = 2*cosh u^2 := by ring
    _ ≤ _ := by gcongr

lemma point_bound (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hu : 0 ≤ u) (hn : 2 ≤ n) (hx : 0 < x) :
    x^n * integrand r x u ≤ (2*n.factorial)*exp (-u) := by
  rw [integrand,neg_mul,exp_neg u,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ = x^n * exp (-(x*cosh u)) * (cosh (r*u) * exp u) := by ring
    _ ≤ x^n * exp (-(x*cosh u)) * (2*cosh u^n) := mul_le_mul_of_nonneg_left (cosh_weight hr hr' hu hn) (by positivity)
    _ = 2 * ((x*cosh u)^n * exp (-(x*cosh u))) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact exponential_moment (mul_pos hx (cosh_pos _)) n

theorem kernel_bound (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hn : 2 ≤ n) (hx : 0 < x) :
    x^n * K r x ≤ 2*n.factorial := by
  have hi := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi 0)
  have ht := integral_mono_ae ((integrable_integrand r hx).const_mul (x^n))
    (hi.const_mul (2*(n.factorial:ℝ)))
    ((ae_restrict_mem measurableSet_Ici).mono fun u hu => point_bound hr hr' hu hn hx)
  rw [integral_const_mul,integral_const_mul,integral_Ici_eq_integral_Ioi (f:=fun x => exp (-x)),
    integral_exp_neg_Ioi_zero,mul_one] at ht
  exact ht


end

def major (j : ℤ) := ((j.natAbs:ℝ)^2)⁻¹

lemma major_sum : Summable major := by
  have h := (Real.summable_nat_pow_inv (p:=2)).mpr (by decide)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa [major] using And.intro h h

lemma major_nonneg (j : ℤ) : 0 ≤ major j := by unfold major; positivity


lemma kernel_cost (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hy : 0 < y) (hp : (1:ℝ) ≤ x) :
    x^3 * y^3 * Real.sqrt y * K r (2*π*x*y) ≤ 60 := by
  have hx : 0 < x := by linarith
  have hd : x*y ≤ 2*π*x*y := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hx.le (by linarith [Real.pi_gt_three])) hy.le
  have ht := Real.sq_sqrt hy.le
  have h₁ : 0 < 2*π*x*y := by positivity
  rcases le_total y 1 with he | he
  · have he' : Real.sqrt y ≤ 1 := by nlinarith [Real.sqrt_nonneg y]
    have h₃ := kernel_bound hr hr' (by decide : 2 ≤ 3) h₁
    norm_num [Nat.factorial] at h₃
    apply le_trans _ (show (2*π*x*y)^3 * K r (2*π*x*y) ≤ 60 by linarith)
    apply mul_le_mul_of_nonneg_right _ (K_pos r h₁).le
    rw [←mul_pow]
    exact (mul_le_of_le_one_right (by positivity) he').trans (pow_le_pow_left₀ (by positivity) hd 3)
  have he' : Real.sqrt y ≤ x*y := by
    nlinarith [Real.sqrt_nonneg y,mul_le_mul_of_nonneg_right hp hy.le]
  have h₄ := kernel_bound hr hr' (by decide : 2 ≤ 4) h₁
  norm_num [Nat.factorial] at h₄
  apply le_trans _ (show (2*π*x*y)^4 * K r (2*π*x*y) ≤ 60 by linarith)
  apply mul_le_mul_of_nonneg_right _ (K_pos r h₁).le
  rw [←mul_pow,pow_succ _ 3]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hd _) (he'.trans hd) (by positivity) (by positivity)

lemma term_cost (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hy : 0 < y)
    (ha : a 0 = 0) (hC : 0 ≤ C) (hb : ∀ j : ℤ, ‖a j‖ ≤ C*j.natAbs) (x : ℝ) (j : ℤ) :
    ‖Cusps.term r a x y j‖ ≤ 60*C*(y⁻¹)^3 * major j := by
  by_cases hj : j=0
  · simp [hj,ha,Cusps.term,major]
  have hp : (1:ℝ) ≤ j.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hj
  have hn : (0:ℝ) < j.natAbs := by linarith
  have ht := K_pos r (by positivity : 0 < 2*π*j.natAbs*y)
  rw [Cusps.term,norm_mul,TauCetiPort.SmoothBridge.phase_norm,mul_one,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Complex.norm_real,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _)
    (Real.sqrt_nonneg _)) ht.le).trans ?_
  have hh := mul_le_mul_of_nonneg_left (kernel_cost hr hr' hy hp) hC
  generalize K r (2*π*j.natAbs*y) = Q at hh ⊢
  unfold major
  field_simp
  linear_combination hh


lemma chart_decay (hN : 0 < N) (w : (surfaceLaplacian hN).domain)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (he : surfaceLaplacian hN w = ((1/4-r^2:ℝ):ℂ) • w.val)
    (hF : smoothL2Embedding N F = w.val) (hc : IsAllCuspidal hN F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ‖F.val z‖ ≤ C*(z.im⁻¹)^3 := by
  let a := exceptionalCoefficient hN w.val r
  let D := ‖w.val‖ * singleVectorGrowth N / besselAverage r (1/100)
  have hd : 0 ≤ D := div_nonneg
    (mul_nonneg (norm_nonneg _) (singleVectorGrowth_pos N).le)
    (SpectralGap.besselAverage_pos_all r (by norm_num)).le
  have ha : a 0 = 0 := exceptionalCoefficient_zero ..
  have hb (j : ℤ) : ‖a j‖ ≤ (2*D)*j.natAbs := by
    by_cases hj : j = 0
    · simp [hj,ha]
    have hp : (1:ℝ) ≤ j.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hj
    refine (exceptionalCoefficient_norm_le hN w.val r j).trans ?_
    change D * _ ≤ _
    nlinarith
  have hm : 0 ≤ ∑' j, major j := tsum_nonneg major_nonneg
  refine ⟨60*(2*D)*(∑' j, major j),by positivity,fun z => ?_⟩
  rw [←series_eq hN w hr (by linarith) he hF hc]
  have ht := series_abs hN w.val r z.re z.im_pos
  refine (norm_tsum_le_tsum_norm ht).trans
    ((ht.tsum_le_tsum (term_cost hr hr' z.im_pos ha (by positivity) hb z.re)
      (major_sum.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left]
  ring

end WattSum.Cusps.Apex
end

/-! ### ApexGrowth -/

/-! Uniform growth at every cusp after reduction by translations of width N. -/

noncomputable section
namespace WattSum.Cusps.Apex
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory Filter CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Classical ComplexConjugate ContDiff Laplacian

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}


def cuspCost (N : ℕ) (g : SL(2,ℤ)) : ℝ :=
  ‖(g.val 1 0:ℂ)‖ * (N+1) + ‖(g.val 1 1:ℂ)‖

lemma cusp_inv (g : SL(2,ℤ)) (z : ℍ) (hy : 1 ≤ z.im)
    (hz : 0 ≤ z.re) (hz' : z.re ≤ N) :
    (g • z).im⁻¹ ≤ cuspCost N g ^ 2 * z.im := by
  have hb : ‖(z:ℂ)‖ ≤ (N+1)*z.im := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re|+|z.im| ≤ _
    rw [abs_of_nonneg hz,abs_of_pos z.im_pos]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have hd : ‖(g.val 1 0:ℂ)*(z:ℂ)+g.val 1 1‖ ≤ cuspCost N g * z.im := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,cuspCost,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      (le_mul_of_one_le_right (norm_nonneg _) hy)
  rw [ModularGroup.im_smul_eq_div_normSq,inv_div,ModularGroup.denom_apply,
    Complex.normSq_eq_norm_sq,div_le_iff₀ z.im_pos]
  exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by ring)

lemma chart_growth (hN : 0 < N) (F : smoothL2Domain N)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ‖F.val z‖ ≤ C*(z.im⁻¹)^3)
    (g : SL(2,ℤ)) : ∃ n : ℕ, (fun z => F.val (g • z)) =O[atImInfty] fun z => z.im ^ n := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨3,Asymptotics.isBigO_iff.mpr ⟨C*(cuspCost N g ^ 2)^3,?_⟩⟩
  filter_upwards [(tendsto_comap : Tendsto im atImInfty atTop).eventually (eventually_ge_atTop 1)]
    with z hz
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  let k := ⌊z.re/N⌋
  let w := ((((N : ℤ)*(-k) : ℤ):ℝ) +ᵥ z)
  have hw : w.im = z.im := vadd_im ..
  have hr : w.re = -(N:ℝ)*k + z.re := by simp [w]
  have hl : 0 ≤ w.re := by
    rw [hr]
    linarith [(le_div_iff₀ hn).mp (Int.floor_le (z.re/N))]
  have hu : w.re ≤ N := by
    rw [hr]
    linarith [(div_lt_iff₀ hn).mp (Int.lt_floor_add_one (z.re/N))]
  have hi : F.val (g • w) = F.val (g • z) := modular_cusp_period N F g (-k) z
  rw [←hi]
  refine (hb _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (g • w).im_pos.le)
      (cusp_inv g w (hw.symm ▸ hz) hl hu) 3) hC).trans_eq ?_)
  rw [hw,mul_pow,Real.norm_of_nonneg (pow_nonneg z.im_pos.le 3),mul_assoc]

end WattSum.Cusps.Apex
end
