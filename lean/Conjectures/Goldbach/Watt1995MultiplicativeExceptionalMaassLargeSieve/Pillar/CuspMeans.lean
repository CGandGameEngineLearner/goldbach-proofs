import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Correspondences
-- SPDX-License-Identifier: Apache-2.0

/-! ### CuspBranch -/

/-! Primes congruent to one take every cusp to itself up to a horizontal translation. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}


lemma scale_mod {a : ℕ} (hp : p.Prime) (hpN : (p : ZMod N) = 1) (ha : a ∣ p) :
    (a : ZMod N) = 1 := by
  rcases hp.eq_one_or_self_of_dvd _ ha with rfl|rfl
  · simp
  exact hpN

lemma same_base (hp : p.Prime) (hpN : (p : ZMod N) = 1)
    (i : Option (Fin p)) (g : SL(2, ℤ)) :
    let δ := primeCuspTarget hp.pos g i
    let U := primeCuspUpper hp.pos g i
    ∀ j, ((δ * ModularGroup.T ^ U.b) 1 j : ZMod N) = (g 1 j : ZMod N) := by
  let δ := primeCuspTarget hp.pos g i
  let U := primeCuspUpper hp.pos g i
  have h₁ := scale_mod hp hpN (a:=U.a) ⟨U.d,U.det.symm⟩
  have h₂ := scale_mod hp hpN (a:=U.d) ⟨U.a,by rw [mul_comm,U.det]⟩
  have h := primeCusp_factor hp.pos g i
  let A : Matrix (Fin 2) (Fin 2) ℤ := i.elim (diagMatrix p) (fun j => upperMatrix p ↑j.val)
  have hd : A.det = (p:ℤ) := by cases i <;> simp [A]
  have he : primeReal hp.pos i = integralSL hp.pos A hd := by
    cases i
    · exact (integralSL_diagMatrix _).symm
    · rfl
  rw [he] at h
  have hu := integralSL_matrix_eq hp.pos A U.matrix hd U.det_matrix g δ h
  have h₃ : (↑(A 1 0) : ZMod N) = 0 := by cases i <;> simp [A,diagMatrix,upperMatrix]
  have h₄ : (↑(A 1 1) : ZMod N) = 1 := by cases i <;> simp [A,diagMatrix,upperMatrix,hpN]
  change ∀ j, ((δ * ModularGroup.T ^ U.b) 1 j : ZMod N) = (g 1 j : ZMod N)
  intro j
  have hz := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => (B 1 j : ZMod N)) hu
  fin_cases j <;>
    simpa [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow,UpperIntegral.matrix,
      Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂,h₃,h₄] using hz.symm

lemma base_equiv (g δ : SL(2, ℤ)) (h : ∀ j, (δ 1 j : ZMod N) = (g 1 j : ZMod N)) :
    δ*g⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
  apply CongruenceSubgroup.Gamma0_mem.mpr
  have hh := congrArg (fun B : SL(2, ℤ) => (B 1 0 : ZMod N)) (mul_inv_cancel g)
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at hh ⊢
  simpa [h] using hh

end WattSum.Cusps
end

/-! ### CuspShift -/

/-! At primes in the identity class each branch preserves the cusp mean coefficient. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}


lemma chart_eq (hN : 0 < N) (F : smoothL2Domain N)
    (hd : δ*g⁻¹ ∈ CongruenceSubgroup.Gamma0 N) :
    modularCuspChart hN F δ = modularCuspChart hN F g := by
  funext z
  have hm : effectiveProjection (δ*g⁻¹) ∈ effectiveGamma0 N :=
    Subgroup.mem_map.mpr ⟨_,hd,rfl⟩
  have he := F.property.1 ⟨_, hm⟩ (g • (widthDilation hN • z))
  simpa only [Subgroup.mk_smul,effectiveProjection_smul,mul_smul,inv_smul_smul,
    modularCuspChart] using he

lemma translate (hN : 0 < N) (b : ℤ) (z : UpperHalfPlane) :
    ModularGroup.T ^ b • (widthDilation hN • z) =
      widthDilation hN • (((b:ℝ)/N) +ᵥ z) := by
  rw [UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul,UpperHalfPlane.coe_vadd]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp
  <;> ring

lemma coeff_shift (hN : 0 < N) (F : smoothL2Domain N) (δ : SL(2, ℤ)) (b : ℤ) :
    cuspMeanCoefficient hN F (δ*ModularGroup.T ^ b) = cuspMeanCoefficient hN F δ := by
  have hh := modularCusp_affine_integral hN F δ zero_lt_one zero_lt_one ((b:ℝ)/N)
    1 1 (by norm_num)
  simp only [one_mul,Complex.ofReal_one] at hh
  rw [cuspMeanCoefficient,cuspMeanCoefficient,modularCusp_mean_eq_integral hN _ _ zero_lt_one,
    ← hh]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [modularCuspChart,mul_smul,translate,horocyclePoint_add]

theorem prime_coeff (hN : 0 < N) (F : smoothL2Domain N)
    (hp : p.Prime) (hpN : (p:ZMod N) = 1) (g : SL(2, ℤ)) (i : Option (Fin p)) :
    cuspMeanCoefficient hN F (primeCuspTarget hp.pos g i) = cuspMeanCoefficient hN F g := by
  have he := chart_eq hN F (base_equiv _ _ (same_base hp hpN i g))
  rw [← coeff_shift hN F _ (primeCuspUpper hp.pos g i).b, cuspMeanCoefficient,he]
  rfl

end WattSum.Cusps
end

/-! ### CuspLower -/

/-! A nonzero constant term forces Hecke eigenvalues of size at least p to the complementary order. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}


def scalar (hp : 0 < p) (r : ℝ) (g : SL(2,ℤ)) : ℝ :=
  (Real.sqrt p)⁻¹ * ∑ i : Option (Fin p),
    ((primeCuspUpper hp g i).affineScale : ℝ) ^ (1/2-r)

lemma prime_scale_bound (hp : p.Prime) (U : UpperIntegral p) :
    (p:ℝ)⁻¹ ≤ (U.affineScale:ℝ) := by
  rcases prime_upper_scale_cases hp U with h|h <;> rw [h] <;> push_cast
  · have h₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact (inv_le_one_of_one_le₀ h₁).trans h₁
  exact le_rfl

lemma scalar_lower (hp : p.Prime) (hr : r ≤ 1/2) (g : SL(2,ℤ)) :
    (p:ℝ)^r ≤ scalar hp.pos r g := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  let a := ((p:ℝ)⁻¹)^(1/2-r)
  have hb : a * p ≤ ∑ i : Option (Fin p),
      ((primeCuspUpper hp.pos g i).affineScale : ℝ) ^ (1/2-r) := calc
    _ ≤ a * ((p:ℝ)+1) := by
      have : 0 ≤ a := by unfold a; positivity
      linarith
    _ = ∑ _ : Option (Fin p), a := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (inv_nonneg.mpr h.le) (prime_scale_bound hp _) (sub_nonneg.mpr hr)
  rw [scalar]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  change _ ≤ (Real.sqrt p)⁻¹ * (((p:ℝ)⁻¹)^(1/2-r)*p)
  rw [Real.sqrt_eq_rpow,Real.inv_rpow h.le,← Real.rpow_neg h.le,← Real.rpow_neg h.le,
    ← mul_assoc,← Real.rpow_add h,← Real.rpow_add_one h.ne']
  exact le_of_eq (by congr 1; ring)

lemma scalar_action (hN : 0 < N) (hp : p.Prime) (hpN : (p:ZMod N) = 1)
    (F : smoothL2Domain N) (r : ℝ) (q : CongruenceCoset N) :
    finiteCuspHecke hN hp.pos r (smoothCuspCoefficients hN F) q =
    (scalar hp.pos r (cuspChartRepresentative q):ℂ) * smoothCuspCoefficients hN F q := by
  let g := cuspChartRepresentative q
  have he (i : Option (Fin p)) :
      smoothCuspCoefficients hN F (congruenceClass
        (effectiveProjection (primeCuspTarget hp.pos g i))) = smoothCuspCoefficients hN F q := by
    rw [← cuspMeanCoefficient_eq_finite,prime_coeff hN F hp hpN]
    rfl
  simp only [finiteCuspHecke,LinearMap.coe_mk,AddHom.coe_mk,he,scalar,ZeroMode.power,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,←Finset.mul_sum,g]
  ring


lemma good_prime (hp : p.Prime) (hpN : (p : ZMod N) = 1) :
    p.Coprime N := by
  rw [← ZMod.isUnit_iff_coprime, hpN]
  exact isUnit_one

open Hecke in
theorem eigen_lower (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (u : residualEigenSpace hN (lam:ℂ))
    (hne : residualCuspCoefficients hN lam h0.le hlt.le u ≠ 0)
    (hp : p.Prime) (hpN : (p:ZMod N) = 1) (χ : ℂ)
    (he : heckeCorrespondence hN hp.pos u.val = χ • u.val) :
    (p:ℝ)^Real.sqrt (1/4-lam) ≤ ‖χ‖ := by
  let v : originalEigenSpace hN (lam:ℂ) := ⟨u.val,u.property.1⟩
  let F := eigenSmooth hN lam h0.le hlt.le v
  obtain ⟨q,hq⟩ : ∃ q, smoothCuspCoefficients hN F q ≠ 0 := by
    by_contra! hz
    exact hne (funext hz)
  have hact : originalEigenHecke hN hp.pos (lam : ℂ) v = χ • v := Subtype.ext he
  let r := Real.sqrt (1/4-lam)
  have huv := eigenCuspCoefficients_hecke hN hp (good_prime hp hpN) lam h0.le hlt v
  rw [hact,map_smul] at huv
  have hx : χ * smoothCuspCoefficients hN F q =
      finiteCuspHecke hN hp.pos r (smoothCuspCoefficients hN F) q := congrFun huv q
  rw [scalar_action hN hp hpN] at hx
  have hr : r ≤ 1/2 := by
    unfold r
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  rw [mul_right_cancel₀ hq hx,Complex.norm_real,Real.norm_eq_abs]
  exact (scalar_lower hp hr _).trans (le_abs_self _)

end WattSum.Cusps
end

/-! ### CuspFrequency -/

/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Adapted from github.com/Galuisss/erdos-287-lean, commit
5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, Apache-2.0.
The declarations already furnished by BlueKloostermanModulationV2 are omitted.
-/

-- Adapted from Erdos287/TauCetiPort/Hecke/FourierIntegral.lean, modified.
section
namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare

noncomputable section

def horizontalCoefficient (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, g x * phase (-n) x

lemma phase_int_mul (k n : ℤ) (x : ℝ) :
    phase (k * n) x = phase n ((k : ℝ) * x) := by
  unfold phase
  congr 1
  push_cast
  ring

lemma phase_div_nat_add {p : ℕ} (hp : 0 < p) (n j : ℤ) (x : ℝ) :
    phase (-((p : ℤ) * n)) ((x + j) / p) = phase (-n) x := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show -((p : ℤ) * n) = (p : ℤ) * (-n) by ring, phase_int_mul]
  simp only [Int.cast_natCast]
  have he : (p : ℝ) * ((x + (j : ℝ)) / p) = x + j := by field_simp
  rw [he, phase_add_int]

lemma integral_partition_nat {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ) (hg : Continuous g) :
    (∑ j : Fin p, ∫ x in (j : ℝ) / p..((j : ℝ) + 1) / p, g x) =
      ∫ x in (0 : ℝ)..1, g x := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  calc
    _ = ∑ j ∈ Finset.range p, ∫ x in (j : ℝ) / p..((j : ℝ) + 1) / p, g x :=
      Fin.sum_univ_eq_sum_range _ _
    _ = ∫ x in ((0 : ℕ) : ℝ) / p..(p : ℝ) / p, g x := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun j : ℕ => (j : ℝ) / p) (n := p)
          (fun j _ => hg.intervalIntegrable _ _))
    _ = _ := by simp [hpR]

theorem horizontalCoefficient_upper_sum {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ)
    (hg : Continuous g) (n : ℤ) :
    horizontalCoefficient (fun x => ∑ j : Fin p, g ((x + (j : ℝ)) / p)) n =
      (p : ℂ) * horizontalCoefficient g ((p : ℤ) * n) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  let H : ℝ → ℂ := fun x => g x * phase (-((p : ℤ) * n)) x
  have hH : Continuous H := hg.mul (phase_continuous _)
  have he (j : Fin p) :
      (∫ x in (0 : ℝ)..1, g ((x + (j : ℝ)) / p) * phase (-n) x) =
        (p : ℂ) * ∫ x in (j : ℝ) / p..((j : ℝ) + 1) / p, H x := by
    have hfun : (fun x : ℝ => g ((x + (j : ℝ)) / p) * phase (-n) x) =
        fun x => H (x / p + (j : ℝ) / p) := by
      funext x
      rw [← add_div]
      dsimp [H]
      have hphase := phase_div_nat_add hp n (j : ℕ) x
      push_cast at hphase
      rw [hphase]
    rw [hfun, intervalIntegral.integral_comp_div_add H hpR]
    simp only [zero_div, zero_add]
    rw [show (1 : ℝ) / p + (j : ℝ) / p = ((j : ℝ) + 1) / p by ring]
    rfl
  unfold horizontalCoefficient
  simp_rw [Finset.sum_mul]
  have hint (j : Fin p) : IntervalIntegrable
      (fun x : ℝ => g ((x + (j : ℝ)) / p) * phase (-n) x) volume 0 1 :=
    ((hg.comp ((continuous_id.add continuous_const).div_const (p : ℝ))).mul
      (phase_continuous (-n))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  simp_rw [he]
  rw [← Finset.mul_sum, integral_partition_nat hp H hH]

lemma phase_fraction_eq_one_iff {p : ℕ} (hp : 0 < p) (n : ℤ) :
    phase n (1 / (p : ℝ)) = 1 ↔ (p : ℤ) ∣ n := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have he : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
      apply mul_right_cancel₀ hc
      convert hk using 1 <;> push_cast <;> ring
    have he' : (n : ℂ) = (p : ℂ) * k := by
      have hh := (div_eq_iff hpC).mp he
      simpa only [mul_comm] using hh
    exact ⟨k, by exact_mod_cast he'⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    field_simp [hpC]

lemma horizontalCoefficient_dilate_mul {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ)
    (hg : Continuous g) (hper : Function.Periodic g 1) (n : ℤ) :
    horizontalCoefficient (fun x => g ((p : ℝ) * x)) ((p : ℤ) * n) =
      horizontalCoefficient g n := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let H : ℝ → ℂ := fun x => g x * phase (-n) x
  have hH : Continuous H := hg.mul (phase_continuous _)
  have hperiod : Function.Periodic H 1 := by
    intro x
    dsimp [H]
    rw [hper x, show phase (-n) (x + 1) = phase (-n) x by
      simpa only [Int.cast_one] using phase_add_int (-n) 1 x]
  have he : (fun x : ℝ => g ((p : ℝ) * x) * phase (-((p : ℤ) * n)) x) =
      fun x => H ((p : ℝ) * x) := by
    funext x
    dsimp [H]
    rw [show -((p : ℤ) * n) = (p : ℤ) * (-n) by ring, phase_int_mul]
    rfl
  have hlong := hperiod.intervalIntegral_add_zsmul_eq (p : ℤ) 0
    (fun a b => hH.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hlong
  unfold horizontalCoefficient
  rw [he, intervalIntegral.integral_comp_mul_left H hpR, mul_zero, mul_one, hlong]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
  rfl

theorem horizontalCoefficient_dilate {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ)
    (hg : Continuous g) (hper : Function.Periodic g 1) (n : ℤ) :
    horizontalCoefficient (fun x => g ((p : ℝ) * x)) n =
      if (p : ℤ) ∣ n then horizontalCoefficient g (n / (p : ℤ)) else 0 := by
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨m, hm⟩ := hn
    rw [if_pos ⟨m, hm⟩, hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]
    exact horizontalCoefficient_dilate_mul hp g hg hper m
  · rw [if_neg hn]
    let H : ℝ → ℂ := fun x => g ((p : ℝ) * x) * phase (-n) x
    have hpper : Function.Periodic g (p : ℝ) := by
      simpa only [nsmul_eq_mul, mul_one] using hper.nsmul p
    have hperiod : Function.Periodic H 1 := by
      intro x
      have hgshift : g ((p : ℝ) * (x + 1)) = g ((p : ℝ) * x) := by
        convert hpper ((p : ℝ) * x) using 1 <;> ring
      dsimp [H]
      rw [hgshift, show phase (-n) (x + 1) = phase (-n) x by
        simpa only [Int.cast_one] using phase_add_int (-n) 1 x]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hshift (x : ℝ) : H (x + 1 / (p : ℝ)) = H x * phase (-n) (1 / (p : ℝ)) := by
      have harg : (p : ℝ) * (x + 1 / (p : ℝ)) = (p : ℝ) * x + 1 := by field_simp [hpR]
      dsimp [H]
      rw [harg, hper ((p : ℝ) * x), phase_add]
      ring
    have hi : (∫ x in (0 : ℝ)..1, H (x + 1 / (p : ℝ))) = ∫ x in (0 : ℝ)..1, H x := by
      rw [intervalIntegral.integral_comp_add_right]
      simpa only [zero_add, add_comm (1 : ℝ)] using
        hperiod.intervalIntegral_add_eq (1 / (p : ℝ)) 0
    simp_rw [hshift] at hi
    rw [intervalIntegral.integral_mul_const] at hi
    have hne : phase (-n) (1 / (p : ℝ)) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h => hn (dvd_neg.mp ((phase_fraction_eq_one_iff hp (-n)).mp h)))
    have hz : (∫ x in (0 : ℝ)..1, H x) * (phase (-n) (1 / (p : ℝ)) - 1) = 0 := by
      linear_combination hi
    exact (mul_eq_zero.mp hz).resolve_right hne
end

end Erdos287.TauCetiPort.Hecke
end

-- Adapted from Erdos287/TauCetiPort/Hecke/FourierSum.lean, modified.
section
namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare

noncomputable section

theorem horizontalCoefficient_const_mul (c : ℂ) (g : ℝ → ℂ) (n : ℤ) :
    horizontalCoefficient (fun x => c * g x) n = c * horizontalCoefficient g n := by
  unfold horizontalCoefficient
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul c _

theorem horizontalCoefficient_add (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) (n : ℤ) :
    horizontalCoefficient (fun x => g x + h x) n =
      horizontalCoefficient g n + horizontalCoefficient h n := by
  unfold horizontalCoefficient
  simp_rw [add_mul]
  exact intervalIntegral.integral_add
    ((hg.mul (phase_continuous _)).intervalIntegrable 0 1)
    ((hh.mul (phase_continuous _)).intervalIntegrable 0 1)

theorem horizontalCoefficient_hecke {p : ℕ} (hp : 0 < p) (c : ℂ) (g h : ℝ → ℂ)
    (hg : Continuous g) (hh : Continuous h) (hper : Function.Periodic g 1) (n : ℤ) :
    horizontalCoefficient
      (fun x => c * (g ((p : ℝ) * x) + ∑ j : Fin p, h ((x + (j : ℝ)) / p))) n =
      c * ((if (p : ℤ) ∣ n then horizontalCoefficient g (n / (p : ℤ)) else 0) +
        (p : ℂ) * horizontalCoefficient h ((p : ℤ) * n)) := by
  rw [horizontalCoefficient_const_mul, horizontalCoefficient_add]
  · rw [horizontalCoefficient_dilate hp g hg hper, horizontalCoefficient_upper_sum hp h hh]
  · exact hg.comp (continuous_const.mul continuous_id)
  · exact continuous_finsetSum _ (fun j _ =>
      hh.comp ((continuous_id.add continuous_const).div_const (p : ℝ)))
end

end Erdos287.TauCetiPort.Hecke
end

-- Adapted from Erdos287/TauCetiPort/Hecke/FourierHeight.lean, modified.
section
namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare SpectralGap

noncomputable section

lemma heightFourierCoefficient_eq_horizontal (F : UpperHalfPlane → ℂ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F n y = horizontalCoefficient (fun x => F (horocyclePoint x y hy)) n := by
  rw [heightFourierCoefficient_eq F n hy]
  rfl

lemma upperReal_horocyclePoint {p : ℕ} (hp : 0 < p) (j : ℤ) (x y : ℝ) (hy : 0 < y) :
    upperReal hp j • horocyclePoint x y hy =
      horocyclePoint ((x + j) / (p : ℝ)) (y / (p : ℝ))
        (div_pos hy (by exact_mod_cast hp)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply UpperHalfPlane.ext
  rw [coe_upperReal_smul]
  apply Complex.ext <;> simp [horocyclePoint, Complex.div_re, Complex.div_im]
  all_goals field_simp [hpR]

theorem heightFourierCoefficient_normalisedPrimeFunction {p : ℕ} (hp : 0 < p)
    (F : UpperHalfPlane → ℂ) (hF : Continuous F)
    (hper : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (normalisedPrimeFunction hp F) n y =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ((if (p : ℤ) ∣ n then heightFourierCoefficient F (n / (p : ℤ)) ((p : ℝ) * y) else 0) +
          (p : ℂ) * heightFourierCoefficient F ((p : ℤ) * n) (y / (p : ℝ))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpy : 0 < (p : ℝ) * y := mul_pos hpR hy
  have hyp : 0 < y / (p : ℝ) := div_pos hy hpR
  let g : ℝ → ℂ := fun x => F (horocyclePoint x ((p : ℝ) * y) hpy)
  let h : ℝ → ℂ := fun x => F (horocyclePoint x (y / (p : ℝ)) hyp)
  have hg : Continuous g := hF.comp (horocyclePoint_continuous hpy)
  have hh : Continuous h := hF.comp (horocyclePoint_continuous hyp)
  have hrow : (fun x => normalisedPrimeFunction hp F (horocyclePoint x y hy)) =
      fun x => (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        (g ((p : ℝ) * x) + ∑ j : Fin p, h ((x + (j : ℝ)) / p)) := by
    funext x
    unfold normalisedPrimeFunction primeFunction dilationFunction upperSum
    rw [dilation_horocyclePoint]
    simp_rw [upperReal_horocyclePoint]
    push_cast
    rfl
  rw [heightFourierCoefficient_eq_horizontal _ n hy, hrow]
  have he := horizontalCoefficient_hecke hp (Real.sqrt (p : ℝ) : ℂ)⁻¹ g h hg hh
    (horocycleRow_periodic F hper hpy) n
  dsimp [g, h] at he
  rw [← heightFourierCoefficient_eq_horizontal F (n / (p : ℤ)) hpy,
    ← heightFourierCoefficient_eq_horizontal F ((p : ℤ) * n) hyp] at he
  exact he

theorem heightFourierCoefficient_heckeEigen {p : ℕ} (hp : 0 < p)
    (F : UpperHalfPlane → ℂ) (hF : Continuous F)
    (hper : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) (chi : ℂ)
    (hT : normalisedPrimeFunction hp F = fun z => chi * F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    chi * heightFourierCoefficient F n y = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      ((if (p : ℤ) ∣ n then heightFourierCoefficient F (n / (p : ℤ)) ((p : ℝ) * y) else 0) +
        (p : ℂ) * heightFourierCoefficient F ((p : ℤ) * n) (y / (p : ℝ))) := by
  have he := heightFourierCoefficient_normalisedPrimeFunction hp F hF hper n hy
  rw [hT] at he
  have hc : heightFourierCoefficient (fun z => chi * F z) n y =
      chi * heightFourierCoefficient F n y := by
    unfold heightFourierCoefficient
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul chi _
  rw [hc] at he
  exact he
end

end Erdos287.TauCetiPort.Hecke
end

-- Adapted from Erdos287/TauCetiPort/Hecke/FourierSmooth.lean, modified.
section
namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare SpectralGap

noncomputable section

theorem smoothHecke_heightFourierCoefficient {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (SpectralGap.Hecke.smoothHeckeCorrespondence hN hp.pos F).val n y =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ((if (p : ℤ) ∣ n then heightFourierCoefficient F.val (n / (p : ℤ)) ((p : ℝ) * y) else 0) +
          (p : ℂ) * heightFourierCoefficient F.val ((p : ℤ) * n) (y / (p : ℝ))) := by
  rw [SpectralGap.Hecke.smoothHeckeCorrespondence_val hN hp hpN F]
  apply heightFourierCoefficient_normalisedPrimeFunction hp.pos F.val F.property.2.1.continuous _ n hy
  intro z
  have hh := F.property.1 (gammaEffectiveProjection N (translation N 1)) z
  rw [gammaEffectiveProjection_smul] at hh
  change F.val ((ModularGroup.T ^ (1 : ℤ)) • z) = F.val z at hh
  rw [UpperHalfPlane.modular_T_zpow_smul] at hh
  simpa only [Int.cast_one] using hh
end

end Erdos287.TauCetiPort.Hecke
end

-- Adapted from Erdos287/SpectralGap/Hecke/CoefficientScaling.lean, modified.
section
namespace Erdos287.SpectralGap.Hecke

noncomputable section

def fourierKProfile (r : ℝ) (n : ℤ) (y : ℝ) : ℝ :=
  Real.sqrt y * SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y))

lemma fourierKProfile_pos (r : ℝ) {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    0 < fourierKProfile r n y := by
  apply mul_pos (Real.sqrt_pos.mpr hy)
  apply SpectralKernel.K_pos
  have hnR : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  positivity

lemma fourierKProfile_mul_index (r : ℝ) {p : ℕ} (hp : 0 < p) (n : ℤ)
    {y : ℝ} (hy : 0 ≤ y) :
    fourierKProfile r ((p : ℤ) * n) (y / (p : ℝ)) =
      (Real.sqrt (p : ℝ))⁻¹ * fourierKProfile r n y := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have habs : ((((p : ℤ) * n).natAbs : ℕ) : ℝ) = (p : ℝ) * (n.natAbs : ℝ) := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
  have harg : 2 * Real.pi * (((((p : ℤ) * n).natAbs : ℕ) : ℝ) * (y / (p : ℝ))) =
      2 * Real.pi * ((n.natAbs : ℝ) * y) := by rw [habs]; field_simp
  rw [fourierKProfile, harg, Real.sqrt_div hy, fourierKProfile]
  ring

lemma fourierKProfile_div_index (r : ℝ) {p : ℕ} (hp : 0 < p) {n : ℤ} (hdvd : (p : ℤ) ∣ n)
    (y : ℝ) :
    fourierKProfile r (n / (p : ℤ)) ((p : ℝ) * y) =
      Real.sqrt (p : ℝ) * fourierKProfile r n y := by
  have ha := congrArg Int.natAbs (Int.ediv_mul_cancel hdvd)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  have habs : ((n / (p : ℤ)).natAbs : ℝ) * (p : ℝ) = (n.natAbs : ℝ) := by exact_mod_cast ha
  have harg : 2 * Real.pi * (((n / (p : ℤ)).natAbs : ℝ) * ((p : ℝ) * y)) =
      2 * Real.pi * ((n.natAbs : ℝ) * y) := by
    calc
      _ = 2 * Real.pi * ((((n / (p : ℤ)).natAbs : ℝ) * (p : ℝ)) * y) := by ring
      _ = _ := by rw [habs]
  rw [fourierKProfile, harg, Real.sqrt_mul (Nat.cast_nonneg p), fourierKProfile]
  ring
end

end Erdos287.SpectralGap.Hecke
end

-- Adapted from Erdos287/SpectralGap/Hecke/CoefficientRecurrence.lean, modified.
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section

set_option maxHeartbeats 600000 in

theorem surfaceEigenvector_hecke_fullCoefficient {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (F : smoothL2Domain N) (hF : smoothL2Embedding N F = u.val)
    (chi : ℂ) (hT : heckeCorrespondence hN hp.pos u.val = chi • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    chi * exceptionalCoefficient hN u.val r n =
      exceptionalCoefficient hN u.val r ((p : ℤ) * n) +
        if (p : ℤ) ∣ n then exceptionalCoefficient hN u.val r (n / (p : ℤ)) else 0 := by
  let ρ : ℤ → ℂ := exceptionalCoefficient hN u.val r
  let s : ℂ := Real.sqrt (p : ℝ)
  let K : ℂ := fourierKProfile r n 1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos))
  have hsq : s ^ 2 = (p : ℂ) := by
    change (Real.sqrt (p : ℝ) : ℂ) ^ 2 = (p : ℂ)
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (fourierKProfile_pos r hn (by norm_num)).ne'
  have hcoef (m : ℤ) (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
      heightFourierCoefficient F.val m y = ρ m * (fourierKProfile r m y : ℂ) := by
    rw [smoothEigenvector_fourier_fullCoefficient hN u hr hr' heig F hF hm hy]
    simp only [fourierKProfile, Complex.ofReal_mul]
    ring
  have hS : smoothHeckeCorrespondence hN hp.pos F = chi • F := by
    apply smoothL2Embedding_injective N
    rw [smoothHeckeCorrespondence_embedding, map_smul, hF]
    exact hT
  have he := TauCetiPort.Hecke.smoothHecke_heightFourierCoefficient hN hp hpN F n
    (y := 1) (by norm_num)
  rw [hS] at he
  change heightFourierCoefficient (fun z => chi * F.val z) n 1 = _ at he
  have hc : heightFourierCoefficient (fun z => chi * F.val z) n 1 =
      chi * heightFourierCoefficient F.val n 1 := by
    unfold heightFourierCoefficient
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul chi _
  rw [hc, hcoef n hn 1 (by norm_num)] at he
  have hpn : (p : ℤ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne_zero) hn
  rw [hcoef ((p : ℤ) * n) hpn (1 / (p : ℝ)) (by positivity),
    fourierKProfile_mul_index r hp.pos n (by norm_num : (0 : ℝ) ≤ 1)] at he
  have hfirst : (if (p : ℤ) ∣ n then heightFourierCoefficient F.val (n / (p : ℤ)) (p : ℝ) else 0) =
      s * (if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K := by
    by_cases hd : (p : ℤ) ∣ n
    · have hdiv : n / (p : ℤ) ≠ 0 := by
        intro hz
        have hh := Int.ediv_mul_cancel hd
        rw [hz, zero_mul] at hh
        exact hn hh.symm
      rw [if_pos hd, if_pos hd, hcoef (n / (p : ℤ)) hdiv (p : ℝ) (by exact_mod_cast hp.pos)]
      have hprof := fourierKProfile_div_index r hp.pos hd 1
      simp only [mul_one] at hprof
      rw [hprof, Complex.ofReal_mul]
      ring
    · simp only [if_neg hd, mul_zero, zero_mul]
  simp only [mul_one] at he
  rw [hfirst, Complex.ofReal_mul, Complex.ofReal_inv] at he
  change chi * (ρ n * K) = s⁻¹ *
    (s * (if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K + (p : ℂ) * (ρ ((p : ℤ) * n) * (s⁻¹ * K))) at he
  rw [← hsq] at he
  have ha : s⁻¹ * (s * (if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K +
      s ^ 2 * (ρ ((p : ℤ) * n) * (s⁻¹ * K))) =
      (ρ ((p : ℤ) * n) + if (p : ℤ) ∣ n then ρ (n / (p : ℤ)) else 0) * K := by
    field_simp [hs]
    ring
  rw [ha, ← mul_assoc] at he
  exact mul_right_cancel₀ hK he
end

end Erdos287.SpectralGap.Hecke
end

/-! ### CuspSieve -/

/-! The large sieve bounds the projection of each finite radial sum, uniformly in its support. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralResolution ClassicalDI KuznetsovRadial PoincareBound


variable {u : Lp ℂ 2 (quotientArea N)}

def op (hN : 0 < N) : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  complexContinuousCalculus (bandLaplacian hN (1/4)) (bandLaplacian_isSelfAdjoint hN (1/4))
    (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN (1/4))) (scaledProbe (1/100)))

lemma op_proj (hN : 0 < N) (n : ℤ) (hn : n ≠ 0) :
    op hN (surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
      (bandRadialCoefficient hN (1/4) n hn)) =
    surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand (singleVector hN n hn) := by
  let I : Finset ℤ := {n}
  have hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith
  have hh := subband_project_scaledCombination_eq_nAtive_calculus hN (1/4) Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
    Selberg.exceptionalSpectralBand_subset_band I (fun _=>1)
    (scaledProbe (1/100)) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ)<1/100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound
  rw [bandCoefficientVector_singleton hN (1/4) n hn hI,Selberg.singleProbe_scaledCombination hN n hn] at hh
  exact hh

def coord (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) : ℂ :=
  if hn : n = 0 then 0 else inner ℂ u (singleVector hN n hn)

lemma op_proj_inner (hN : 0 < N) (hfix : surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand u = u)
    (n : ℤ) (hn : n ≠ 0) :
    inner ℂ u (op hN (surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
      (bandRadialCoefficient hN (1/4) n hn))) = coord hN u n := by
  have hsym := (surfaceSpectralProjection_isStarProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand).isSelfAdjoint.isSymmetric
    u (singleVector hN n hn)
  change inner ℂ (surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand u)
    (singleVector hN n hn) = inner ℂ u
      (surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand (singleVector hN n hn)) at hsym
  rw [op_proj,← hsym,hfix,coord,dite_eq_right hn]

lemma proj_norm (hN : 0 < N) (hP : (N:ℝ) ≤ P)
    (I : Finset ℤ) (a : ℤ → ℂ) (hz : ∀ n∈I, n≠0) (hb : ∀ n∈I, (n.natAbs:ℝ)≤2*P) :
    ‖surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
      (bandCoefficientVector hN (1/4) I (fun n => conj (a n)) hz)‖ ^2 ≤
        100000000 * (1+P/N) * ∑ n∈I, ‖a n‖^2 := by
  have hp : 0 < P := lt_of_lt_of_le (by exact_mod_cast hN) hP
  have he := Selberg.fixed_exceptional_surface_large_sieve hN I a hp hz hb
  rw [Selberg.surfaceSpectralProjection_norm_sq]
  simpa only [max_eq_left ((div_le_one hp).mpr hP),Real.one_rpow,setIntegral_const,
    smul_eq_mul,mul_one] using he


lemma energy_eq (hN : 0 < N) (hfix : surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand u = u)
    (I : Finset ℤ) (hz : ∀ n∈I, n≠0) :
    inner ℂ u (op hN (surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
      (bandCoefficientVector hN (1/4) I (fun n => conj (coord hN u n)) hz))) =
    ((∑ n∈I, ‖coord hN u n‖^2 : ℝ):ℂ) := by
  rw [← Finset.sum_attach I,Complex.ofReal_sum]
  simp only [bandCoefficientVector,map_sum,map_smul,inner_sum,inner_smul_right,
    op_proj_inner hN hfix,Finset.attach_eq_univ]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma energy_le (hN : 0 < N) (hfix : surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand u = u)
    (hP : (N:ℝ) ≤ P)
    (I : Finset ℤ) (hz : ∀ n∈I, n≠0) (hb : ∀ n∈I, (n.natAbs:ℝ)≤2*P) :
    ∑ n∈I, ‖coord hN u n‖^2 ≤
      (‖u‖ * ‖op hN‖)^2 * (100000000 * (1+P/N)) := by
  let t := ∑ n∈I, ‖coord hN u n‖^2
  let v := surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
    (bandCoefficientVector hN (1/4) I (fun n => conj (coord hN u n)) hz)
  have ht : 0 ≤ t := by unfold t; positivity
  have h : t ≤ ‖u‖ * ‖op hN‖ * ‖v‖ := calc
    _ = ‖(t:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    _ = ‖inner ℂ u (op hN v)‖ := congrArg norm (energy_eq hN hfix I hz).symm
    _ ≤ ‖u‖ * ‖op hN v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * ‖op hN‖ * ‖v‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((op hN).le_opNorm v) (norm_nonneg _)
  rcases ht.eq_or_lt with ht'|ht'
  · rw [show (∑ n∈I, ‖coord hN u n‖^2) = 0 from ht'.symm]
    have hp : 0 ≤ P := (Nat.cast_nonneg N).trans hP
    positivity
  apply le_of_mul_le_mul_right _ ht'
  rw [←sq,mul_assoc]
  exact (pow_le_pow_left₀ ht h 2).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (proj_norm hN hP I _ hz hb) (sq_nonneg _))

end WattSum.Cusps
end

/-! ### CuspRatio -/

/-! The ratio of two probe coordinates recovers the absolute Hecke eigenvalue at good primes. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralResolution ClassicalDI KuznetsovRadial PoincareBound


variable {u : Lp ℂ 2 (quotientArea N)}

def ratio (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) (k : ℕ) : ℝ :=
    ‖coord hN u (k*n)‖^2 / ‖coord hN u n‖^2

lemma coord_ne (hc : exceptionalCoefficient hN u r n ≠ 0) :
    coord hN u n ≠ 0 := by
  intro h
  apply hc
  by_cases hn : n = 0
  · simp [exceptionalCoefficient,hn]
  rw [coord,dite_eq_right hn] at h
  simp [exceptionalCoefficient,hn,h]

lemma ratio_eq (hc : exceptionalCoefficient hN u r n ≠ 0)
    {χ : ℂ} (he : χ * exceptionalCoefficient hN u r n =
      exceptionalCoefficient hN u r (p*n)) (hn : n ≠ 0) (hp : 0 < p) :
    ratio hN u n p = ‖χ‖^2 := by
  have hpn : (p:ℤ)*n ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') hn
  have hd : (besselAverage r (1/100) : ℂ) ≠ 0 := by
    intro h
    apply hc
    simp only [exceptionalCoefficient,dite_eq_right hn,h,div_zero]
  simp only [exceptionalCoefficient,dite_eq_right hn,dite_eq_right hpn,←mul_div_assoc] at he
  have hh : χ * conj (coord hN u n) = conj (coord hN u (p*n)) := by
    simp only [coord,dite_eq_right hn,dite_eq_right hpn]
    exact (div_left_inj₀ hd).mp he
  have heq := congrArg norm hh
  simp only [norm_mul,RCLike.norm_conj] at heq
  rw [ratio,← heq,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (coord_ne hc)))]

lemma energy_mul (hN : 0 < N) (hfix : surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand u = u)
    (hn : n ≠ 0) (Y : ℕ) (hY : 0 < Y) :
    ∑ p∈Ico Y (2*Y), ‖coord hN u (p*n)‖^2 ≤
    ((‖u‖*‖op hN‖)^2 * (100000000 * (2+(n.natAbs:ℝ)/N))) * Y := by
  let I := (Ico Y (2*Y)).image (fun p : ℕ => (p:ℤ)*n)
  let P := (N:ℝ)+Y*n.natAbs
  have hP : (N:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have hz : ∀ m ∈ I, m ≠ 0 := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have h : 0 < p := hY.trans_le (mem_Ico.mp hp).1
    exact mul_ne_zero (by exact_mod_cast h.ne') hn
  have hb : ∀ m ∈ I, (m.natAbs:ℝ) ≤ 2*P := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have h : (p:ℝ) ≤ 2*Y := by exact_mod_cast (mem_Ico.mp hp).2.le
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,P]
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n.natAbs)]
  have h := energy_le hN hfix hP I hz hb
  unfold I at h
  rw [sum_image (fun i _ j _ hij => by exact_mod_cast mul_right_cancel₀ hn hij)] at h
  refine h.trans ?_
  rw [mul_assoc _ _ (Y:ℝ),mul_assoc 100000000 _ (Y:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show P/N = 1+Y*((n.natAbs:ℝ)/N) by unfold P; field_simp]
  nlinarith

theorem ratio_linear (hN : 0 < N) (hfix : surfaceSpectralProjection hN Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand u = u)
    (hn : n ≠ 0) :
    ∃ C : ℝ, ∀ Y : ℕ, 0 < Y → ∑ p∈Ico Y (2*Y), ratio hN u n p ≤ C*Y := by
  refine ⟨(‖u‖*‖op hN‖)^2 * (100000000 * (2+(n.natAbs:ℝ)/N)) / ‖coord hN u n‖^2,?_⟩
  intro Y hy
  simp only [ratio,←sum_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (energy_mul hN hfix hn Y hy) (sq_nonneg _)

end WattSum.Cusps
end

/-! ### CuspDyadic -/

/-! A dyadic estimate with a power saving contradicts Dirichlet's theorem in weighted form. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}


theorem summable_of_dyadic {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hr : 0 < r) (C : ℝ)
    (hd : ∀ Y : ℕ, 0 < Y → ∑ n∈Ico Y (2*Y), f n ≤ C / (Y:ℝ)^r) :
    Summable f := by
  let a := ((2:ℝ)^r)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hr)
  have hs := (summable_geometric_of_lt_one ha hb).mul_left C
  have h : ∀ k : ℕ, ∑ n∈range (2^k), f n ≤ f 0 + ∑ j∈range k, C * a^j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hd (2^k) (by positivity)
      rw [show (↑((2:ℕ)^k) : ℝ)^r = ((2:ℝ)^r)^k by
        push_cast
        rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (k : ℝ),
          Real.rpow_mul_natCast (by norm_num)]] at hh
      rw [pow_succ',←sum_range_add_sum_Ico _ (by omega : 2^k ≤ 2 * 2^k),
        sum_range_succ,←add_assoc]
      refine add_le_add ih ?_
      simpa only [a,div_eq_mul_inv,inv_pow] using hh
  apply summable_of_sum_range_le (c:=f 0 + ∑' j : ℕ, C*a^j) hf
  intro n
  have hC : 0 ≤ C := by
    have h := (sum_nonneg (s:=Ico 1 (2*1)) (fun i _ => hf i)).trans (hd 1 one_pos)
    simpa using h
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n:=n)).le)
    (fun i _ _ => hf i)).trans ((h n).trans (add_le_add_right
      (hs.sum_le_tsum (range n) (fun j _ => mul_nonneg hC (pow_nonneg ha _))) _))

open ArithmeticFunction ArithmeticFunction.vonMangoldt

def ap (N M p : ℕ) : ℝ :=
  if M < p then (if p.Prime then residueClass (1:ZMod N) p else 0) / p else 0

lemma ap_nonneg (N M n : ℕ) : 0 ≤ ap N M n := by
  unfold ap
  split
  · exact div_nonneg (by split; exact residueClass_nonneg _ _; exact le_rfl) (Nat.cast_nonneg _)
  exact le_rfl

lemma ap_diverges (hN : 0 < N) (M : ℕ) : ¬ Summable (ap N M) := by
  letI : NeZero N := ⟨hN.ne'⟩
  intro h
  apply not_summable_residueClass_prime_div (a:=(1:ZMod N)) isUnit_one
  apply (summable_congr_atTop (f₁:=ap N M) _).mp h
  filter_upwards [Filter.eventually_gt_atTop M] with n hn
  simp [ap,hn]


lemma ap_point {M Y : ℕ} {f : ℕ → ℝ} (hp : Y ≤ p) (hy : 0 < Y)
    (hf : 0 ≤ f p) (hr : 0 < r)
    (h : M < p → p.Prime → (p:ZMod N) = 1 → ((p:ℝ)^r)^2 ≤ f p) :
    ap N M p ≤ f p / (r*Y*(Y:ℝ)^r) := by
  have hY : 0 < (Y:ℝ) := by exact_mod_cast hy
  have hP : 0 < (p:ℝ) := by exact_mod_cast hy.trans_le hp
  have hYP : (Y:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 ≤ f p / (r*Y*(Y:ℝ)^r) := by positivity
  by_cases hm : M < p
  · by_cases hp' : p.Prime
    · by_cases hc : (p:ZMod N) = 1
      · have hh := h hm hp' hc
        simp only [ap,ite_eq_left hm,ite_eq_left hp',residueClass,Set.indicator_of_mem
          (show p ∈ {n:ℕ | (n:ZMod N) = 1} from hc),vonMangoldt_apply_prime hp']
        calc
          _ ≤ (p:ℝ)^r/r/p := div_le_div_of_nonneg_right
            (Real.log_le_rpow_div hP.le hr) hP.le
          _ = ((p:ℝ)^r)^2 / (r * p * (p:ℝ)^r) := by field_simp
          _ ≤ _ := div_le_div₀ hf hh (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left hYP hr.le)
              (Real.rpow_le_rpow hY.le hYP hr.le) (by positivity) (by positivity))
      simpa [ap,hm,hp',residueClass,hc] using hpos
    simpa [ap,hm,hp'] using hpos
  simpa [ap,hm] using hpos

theorem impossible {f : ℕ → ℝ} (hN : 0 < N) (M : ℕ) (hr : 0 < r)
    (hf : ∀ p, 0 ≤ f p) (h : ∀ p : ℕ, M < p → p.Prime → (p:ZMod N) = 1 →
      ((p:ℝ)^r)^2 ≤ f p)
    (C : ℝ) (hc : ∀ Y : ℕ, 0 < Y → ∑ p∈Ico Y (2*Y), f p ≤ C * Y) : False := by
  apply ap_diverges hN M
  apply summable_of_dyadic (ap_nonneg N M) hr (C/r)
  intro Y hy
  have hY : 0 < (Y:ℝ) := by exact_mod_cast hy
  calc
    _ ≤ ∑ p ∈ Ico Y (2*Y), f p / (r*Y*(Y:ℝ)^r) := sum_le_sum fun p hp =>
      ap_point (mem_Ico.mp hp).1 hy (hf p) hr (h p)
    _ = (∑ p ∈ Ico Y (2*Y), f p) / (r*Y*(Y:ℝ)^r) := by rw [sum_div]
    _ ≤ C*Y / (r*Y*(Y:ℝ)^r) :=
      div_le_div_of_nonneg_right (hc Y hy) (by positivity)
    _ = _ := by field_simp

end WattSum.Cusps
end

/-! ### CuspResidual -/

/-! Elimination of the positive residual spectrum below one quarter by Hecke growth. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralResolution ClassicalDI KuznetsovRadial PoincareBound


variable {u : Lp ℂ 2 (quotientArea N)}

open SpectralGap.Hecke

lemma no_large_system (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hu : u ≠ 0) (hg : (u,(lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph)
    (hr : 0 < r)
    (h : ∀ (p : ℕ) (hp : p.Prime), (p:ZMod N) = 1 → ∃ χ : ℂ,
      heckeCorrespondence hN hp.pos u = χ • u ∧ (p:ℝ)^r ≤ ‖χ‖) : False := by
  have hl := Selberg.surface_eigengraph_selberg hN h0 u hu hg
  have hlam : lam ∈ Selberg.exceptionalSpectralBand := ⟨hl,hlt.le⟩
  have hfix := FullBand.projection_eigengraph hN h0.le u hg Selberg.exceptionalSpectralBand Selberg.measurableSet_exceptionalSpectralBand
  rw [ite_eq_left hlam] at hfix
  let t := Real.sqrt (1/4-lam)
  have ht : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hs : t^2 = 1/4-lam := Real.sq_sqrt (by linarith)
  have ht' : t < 1/2 := by nlinarith
  let v : originalEigenSpace hN (lam:ℂ) := ⟨u,hg⟩
  let w := eigenDomain hN (lam:ℂ) v
  have he : surfaceLaplacian hN w = ((1/4-t^2:ℝ):ℂ) • w.val := by
    rw [show 1/4-t^2=lam by linarith]
    exact eigenDomain_eigen hN _ v
  obtain ⟨n,hn,hc⟩ := exists_nonzero_fullCoefficient_of_positive hN w ht ht' he hu
  obtain ⟨C,hC⟩ := ratio_linear hN hfix hn
  refine impossible (f:=ratio hN u n) hN n.natAbs hr (fun k => by unfold ratio; positivity) ?_ C hC
  intro p hp' hp hm
  have hnd : ¬(p:ℤ) ∣ n := by
    intro hd
    have hh : p ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (not_le_of_gt hp') (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh)
  obtain ⟨χ,hχ,hx⟩ := h p hp hm
  have hrec := surfaceEigenvector_hecke_fullCoefficient hN hp (good_prime hp hm)
    w ht.le (by linarith) he (eigenSmooth hN lam h0.le hlt.le v)
    (eigenSmooth_embedding hN lam h0.le hlt.le v) χ hχ hn
  rw [ite_eq_right hnd,add_zero] at hrec
  exact (pow_le_pow_left₀ (by positivity) hx 2).trans_eq (ratio_eq hc hrec hn hp.pos).symm

theorem residual_bottom (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4) :
    residualEigenSpace hN (lam:ℂ) = ⊥ := by
  by_contra he
  obtain ⟨χ,v,hv,hc,hχ⟩ := exists_residual_jointEigenvector hN lam h0.le hlt he
  apply no_large_system hN h0 hlt hv v.property.1 (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
  intro p hp hm
  let a : GoodPrime N := ⟨p,hp,good_prime hp hm⟩
  exact ⟨χ a,hχ a,eigen_lower hN h0 hlt v hc hp hm _ (hχ a)⟩

end WattSum.Cusps
end

/-! ### CuspAll -/

/-! Every positive exceptional eigenvector is cuspidal at every cusp of Γ₀(N). -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralResolution ClassicalDI KuznetsovRadial PoincareBound


variable {u : Lp ℂ 2 (quotientArea N)}

lemma proj_graph (hN : 0 < N) (h0 : 0 ≤ lam)
    (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    allCuspProjection hN u ∈ originalEigenSpace hN (lam:ℂ) := by
  have hcomm : Commute (surfaceResolvent hN) (allCuspProjection hN) := by
    apply ContinuousLinearMap.ext
    intro f
    exact (allCuspProjection_surfaceResolvent hN f).symm
  have he := KuznetsovRadial.surfaceSpectralProjection_commuting hN
    (allCuspProjection hN) hcomm {lam} (measurableSet_singleton lam) u
  have hfix := FullBand.projection_eigengraph hN h0 u hg {lam} (measurableSet_singleton lam)
  rw [ite_eq_left (Set.mem_singleton lam)] at hfix
  rw [hfix] at he
  rw [←he]
  exact surfaceSpectralProjection_singleton_graph hN lam _

theorem cuspidal (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    u ∈ allCuspSurfaceSpace hN := by
  have he : u - allCuspProjection hN u ∈ residualEigenSpace hN (lam:ℂ) :=
    ⟨(originalEigenSpace hN (lam:ℂ)).sub_mem hg (proj_graph hN h0.le hg),
      (allCuspSurfaceSpace hN).sub_starProjection_mem_orthogonal _⟩
  rw [residual_bottom hN h0 hlt,Submodule.mem_bot,sub_eq_zero] at he
  exact (allCuspSurfaceSpace hN).starProjection_eq_self_iff.mp he.symm

theorem full_eigen (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4) :
    originalEigenSpace hN (lam:ℂ) = allCuspLaplacianEigenSpace hN (lam:ℂ) :=
  le_antisymm (fun _ hu => ⟨cuspidal hN h0 hlt hu,hu⟩) (fun _ hu => hu.2)

theorem smooth_cuspidal (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph)
    (hF : smoothL2Embedding N F = u) :
    IsAllCuspidal hN F := by
  rw [← smooth_mem_allCuspSurfaceSpace_iff,hF]
  exact cuspidal hN h0 hlt hg

end WattSum.Cusps
end

/-! ### CuspFourier -/

/-! The full Fourier–Bessel series of a positive exceptional eigenform has no extra term. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}

lemma zero_mean (hN : 0 < N) (hc : IsAllCuspidal hN F) (hy : 0 < y) :
    heightFourierCoefficient F.val 0 y = 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he := hc 1 _ (div_pos hy hn)
  rw [normalized_infinity_mean hN F (div_pos hy hn),mul_div_cancel₀ y hn.ne'] at he
  exact he

lemma reconstruction (hN : 0 < N) (w : (surfaceLaplacian hN).domain)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : surfaceLaplacian hN w = ((1/4-r^2:ℝ):ℂ) • w.val)
    (hF : smoothL2Embedding N F = w.val) (hc : IsAllCuspidal hN F) (z : UpperHalfPlane) :
    F.val z = exceptionalFourierReconstruction hN w.val r z := by
  have hrep : F = originalEigenvectorSmoothRepresentative hN w hr hr' he :=
    smoothL2Embedding_injective N (hF.trans
      (originalEigenvectorSmoothRepresentative_embedding hN w hr hr' he).symm)
  have hz := zero_mean hN hc z.im_pos
  rw [hrep] at hz ⊢
  change heightFourierCoefficient (originalEigenfunction hN w r he) 0 z.im = 0 at hz
  change originalEigenfunction hN w r he z = _
  unfold originalEigenfunction at hz ⊢
  rw [heightFourierCoefficient_add_height
    (exceptionalFourierReconstruction_coordinateSmooth hN w.val r).continuous _ _ z.im_pos,
    exceptionalFourierReconstruction_fourier hN w.val r z.im_pos] at hz
  simp only [exceptionalReconstructionCoefficient,exceptionalCoefficient_zero,
    mul_zero,zero_mul,↓reduceIte,zero_add] at hz
  rw [hz,add_zero]

def term (r : ℝ) (a : ℤ → ℂ) (x y : ℝ) (n : ℤ) : ℂ :=
  (Real.sqrt y : ℂ)*a n*(SpectralKernel.K r (2*Real.pi*n.natAbs*y) : ℂ)*phase n x

def series (r : ℝ) (a : ℤ → ℂ) (x y : ℝ) := ∑' n : ℤ, term r a x y n

theorem series_eq (hN : 0 < N) (w : (surfaceLaplacian hN).domain)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : surfaceLaplacian hN w = ((1/4-r^2:ℝ):ℂ) • w.val)
    (hF : smoothL2Embedding N F = w.val) (hc : IsAllCuspidal hN F) (z : UpperHalfPlane) :
    series r (exceptionalCoefficient hN w.val r) z.re z.im = F.val z := by
  rw [reconstruction hN w hr hr' he hF hc,exceptionalFourierReconstruction_eq_tsum]
  rfl

theorem series_abs (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) (r x : ℝ)
    (hy : 0 < y) :
    Summable (fun n : ℤ => ‖term r (exceptionalCoefficient hN u r) x y n‖) := by
  apply (exceptionalFourierReconstruction_summable hN u r hy).congr
  intro n
  simp only [term,norm_mul, TauCetiPort.SmoothBridge.phase_norm,mul_one]

end WattSum.Cusps
end

/-! ### CuspSystem -/

/-! A normalized real Hecke system extracted from the all-cusp eigenspace. -/

noncomputable section
namespace WattSum.Cusps
open Erdos287 Erdos287.SpectralGap Erdos287.SpectralGap.Residual
open Erdos287.MaassPoincare
open CuspNormalizer
open Erdos287.TauCetiPort.Hecke Erdos287.SpectralProbe
open Finset MeasureTheory
open scoped MatrixGroups Classical ComplexConjugate

variable {N p : ℕ} {n : ℤ} {r lam P : ℝ} {g δ : SL(2, ℤ)}
  {F : smoothL2Domain N} {hN : 0 < N}

open SpectralGap.Hecke TauCetiPort.Smooth
variable {u : Lp ℂ 2 (quotientArea N)} {x y : ℝ}

variable {a : ℤ → ℂ} {h : ℕ} {χ : ℕ → ℝ}

def HasRecurrence (N : ℕ) (χ : ℕ → ℝ) (a : ℤ → ℂ) : Prop :=
    ∀ (p : ℕ), p.Prime → p.Coprime N → ∀ n : ℤ, n ≠ 0 →
      (χ p:ℂ) * a n = a (p*n) + if (p:ℤ) ∣ n then a (n/p) else 0

structure BesselSystem (N : ℕ) (r : ℝ) (χ : ℕ → ℝ) (a : ℤ → ℂ) : Prop where
  zero : a 0 = 0
  nontrivial : ∃ n : ℤ, n ≠ 0 ∧ a n ≠ 0
  hecke : HasRecurrence N χ a
  linear : ∀ n : ℤ, n ≠ 0 → ∃ C : ℝ, ∀ Y : ℕ, 0 < Y →
    ∑ p∈Ico Y (2*Y), ‖a ((p:ℤ)*n)‖^2 ≤ C*Y
  abs : ∀ x y : ℝ, 0 < y → Summable (fun n : ℤ => ‖term r a x y n‖)
  inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : UpperHalfPlane,
    series r a (g • z).re (g • z).im = series r a z.re z.im

open Module.End in
theorem good_system (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hu : u ≠ 0) (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    ∃ (χ : ℕ → ℝ) (v : Lp ℂ 2 (quotientArea N)),
      v ≠ 0 ∧ (v,(lam:ℂ) • v) ∈ (surfaceLaplacian hN).graph ∧
        ∀ (p : ℕ) (hp : p.Prime), p.Coprime N →
          heckeCorrespondence hN hp.pos v = (χ p:ℂ) • v := by
  have he : allCuspLaplacianEigenSpace hN (lam:ℂ) ≠ ⊥ := by
    rw [← full_eigen hN h0 hlt]
    intro h
    have hv : u ∈ originalEigenSpace hN (lam:ℂ) := hg
    rw [h,Submodule.mem_bot] at hv
    exact hu hv
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0.le
  letI : Nontrivial (allCuspLaplacianEigenSpace hN (lam:ℂ)) :=
    Submodule.nontrivial_iff_ne_bot.mpr he
  obtain ⟨χ,v,hv,heig⟩ := OldNew.exists_complex_joint_eigenvector
    (fun p => (smallEigenHecke hN lam h0.le hlt.le p).toLinearMap)
    (smallEigenHecke_pairwise_commute hN lam h0.le hlt.le)
  have hr (p : GoodPrime N) : ((χ p).re:ℂ) = χ p :=
    Complex.conj_eq_iff_re.mp ((smallEigenHecke_isSymmetric hN lam h0.le hlt.le p).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (heig p),hv⟩))
  refine ⟨fun p => if hp : p.Prime ∧ p.Coprime N then (χ ⟨p,hp⟩).re else 0,
    v.val,fun h => hv (Subtype.ext h),v.property.2,?_⟩
  intro p hp hpN
  dsimp only
  rw [dite_eq_left (And.intro hp hpN)]
  change _ = (↑(χ (⟨p,hp,hpN⟩:GoodPrime N)).re:ℂ) • v.val
  exact (congrArg Subtype.val (heig ⟨p,hp,hpN⟩)).trans
    (congrArg (fun c : ℂ => c • v.val) (hr ⟨p,hp,hpN⟩).symm)

lemma coeff_coord (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (n : ℤ) :
    ‖exceptionalCoefficient hN u r n‖^2 =
      ‖coord hN u n‖^2 / ‖(besselAverage r (1/100):ℂ)‖^2 := by
  by_cases hn : n = 0
  · simp [exceptionalCoefficient,coord,hn]
  simp only [exceptionalCoefficient,coord,dite_eq_right hn,norm_div,RCLike.norm_conj,div_pow]


theorem realization_of_exceptional (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hu : u ≠ 0) (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    ∃ (χ : ℕ → ℝ) (v : Lp ℂ 2 (quotientArea N)),
      BesselSystem N (Real.sqrt (1/4-lam)) χ (exceptionalCoefficient hN v (Real.sqrt (1/4-lam))) := by
  obtain ⟨χ,v,hv,hv',hc⟩ := good_system hN h0 hlt hu hg
  let r := Real.sqrt (1/4-lam)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hr' : r < 1/2 := by
    have hs : r^2 = 1/4-lam := Real.sq_sqrt (by linarith)
    nlinarith
  let w : (surfaceLaplacian hN).domain := ⟨v,LinearPMap.mem_domain_of_mem_graph hv'⟩
  have he : surfaceLaplacian hN w = ((1/4-r^2:ℝ):ℂ) • w.val := by
    rw [show 1/4-r^2=lam by unfold r; rw [Real.sq_sqrt (by linarith)]; ring]
    exact ((LinearPMap.image_iff w.property).mpr hv').symm
  obtain ⟨F,hF⟩ := surface_eigengraph_exists_smooth hN v lam h0.le hlt.le hv'
  have hFu := smooth_cuspidal hN h0 hlt hv' hF
  have h1 : r ≤ 1 := by linarith
  refine ⟨χ,v, exceptionalCoefficient_zero ..,
    exists_nonzero_fullCoefficient_of_positive hN w hr hr' he hv, ?_, ?_,fun x _ => series_abs hN v r x,?_⟩
  · intro p hp hpN n hn
    exact surfaceEigenvector_hecke_fullCoefficient hN hp hpN w hr.le h1 he F hF _ (hc p hp hpN) hn
  · intro n hn
    have hlam : lam ∈ ClassicalDI.Selberg.exceptionalSpectralBand :=
      ⟨ClassicalDI.Selberg.surface_eigengraph_selberg hN h0 v hv hv',hlt.le⟩
    have hfix := FullBand.projection_eigengraph hN h0.le v hv' _
      ClassicalDI.Selberg.measurableSet_exceptionalSpectralBand
    rw [ite_eq_left hlam] at hfix
    refine ⟨(‖v‖*‖op hN‖)^2*(100000000*(2+(n.natAbs:ℝ)/N)) /
      ‖(besselAverage r (1/100):ℂ)‖^2,?_⟩
    intro Y hy
    simp only [coeff_coord,←sum_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (energy_mul hN hfix hn Y hy) (sq_nonneg _)
  intro g h z
  have hi := F.property.1 ⟨effectiveProjection g,Subgroup.mem_map.mpr ⟨g,h,rfl⟩⟩ z
  change F.val (effectiveProjection g • z) = F.val z at hi
  rw [effectiveProjection_smul] at hi
  have hs : ∀ z : UpperHalfPlane, series r (exceptionalCoefficient hN v r) z.re z.im =
      F.val z := series_eq hN w hr.le h1 he hF hFu
  rw [hs,hs,hi]

theorem system_of_exceptional (hN : 0 < N) (h0 : 0 < lam) (hlt : lam < 1/4)
    (hu : u ≠ 0) (hg : (u,(lam:ℂ) • u) ∈ (surfaceLaplacian hN).graph) :
    ∃ (χ : ℕ → ℝ) (a : ℤ → ℂ), BesselSystem N (Real.sqrt (1/4-lam)) χ a := by
  obtain ⟨χ,v,h⟩ := realization_of_exceptional hN h0 hlt hu hg
  exact ⟨χ,_,h⟩

end WattSum.Cusps
end
