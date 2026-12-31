import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.MaassReconstruction
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity
-- SPDX-License-Identifier: Apache-2.0

/-! Fourier expansion of the Hecke sum at arbitrary integral weight.
The two convergence lemmas come from MordellHecke. The identification of
the three exponential parameters follows MordellHecke.expansionD. -/
noncomputable section
namespace UniformDivisor.Spectral
open Erdos287.HolomorphicSieve
open Complex Function UpperHalfPlane ModularForm

variable {k : ℕ} (F : Forms 1 k)

lemma form_series (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun j => qCoefficient F j * Periodic.qParam 1 w ^ j)
      (F (ofComplex w)) := by
  simpa [qCoefficient,ofComplex_apply_of_im_pos hw] using
    ModularForm.hasSum_qExpansion F one_pos (one_mem_strictPeriods 1) (⟨w,hw⟩ : ℍ)

lemma hecke_coeff {p : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (h : HeckeData (normalizedQ k F)) (m : ℕ) :
    qCoefficient F (p*m) +
      (if p ∣ m then (p:ℂ)^((k:ℤ)-1)*qCoefficient F (m/p) else 0) =
        (normalizedQ k F p * scaleK k p) * qCoefficient F m := by
  have t := congrFun (h.eigen p hp) m
  simp only [heckeShift_apply,Pi.smul_apply,smul_eq_mul] at t
  have q (n : ℕ) : qCoefficient F n = normalizedQ k F n * scaleK k n := by
    rw [normalizedQ_apply]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [q_zero]
    exact (div_mul_cancel₀ _ (scaleK_ne _ hn)).symm
  simp only [q,scaleK_mul,show (k:ℤ)-1 = (↑(k-1:ℕ):ℤ) by omega,zpow_natCast,←scaleK_sq]
  by_cases d : p ∣ m
  · have e : scaleK k m = scaleK k p * scaleK k (m/p) := by
      rw [← scaleK_mul,Nat.mul_div_cancel' d]
    rw [ite_eq_left d] at t ⊢
    rw [e]
    linear_combination (scaleK k p ^ 2 * scaleK k (m/p)) * t
  · rw [ite_eq_right d,add_zero] at t ⊢
    rw [t]
    ring

set_option maxHeartbeats 1400000 in
theorem hol_hecke_function {p : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (h : HeckeData (normalizedQ k F)) (z : ℍ) :
    (p:ℂ)^((k:ℤ)-1) * F (ofComplex (p*z)) +
      (∑ b ∈ Finset.range p, F (ofComplex (((z:ℂ)+b)/p))) / p =
        (normalizedQ k F p * scaleK k p) * F z := by
  let t : ℂ := 2*(Real.pi:ℂ)*Complex.I
  let u := exp (t*(z:ℂ)/p)
  let ζ := exp (t/p)
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qu : u^p = Periodic.qParam 1 z := by
    simp [u,Periodic.qParam,← exp_nat_mul,t]
    congr 1
    field_simp
  have qt (b : ℕ) : ζ^b*u = Periodic.qParam 1 (((z:ℂ)+b)/p) := by
    simp only [ζ,u,← exp_nat_mul,← exp_add,Periodic.qParam,Complex.ofReal_one,div_one,t]
    congr 1
    ring
  have qb : (u^p)^p = Periodic.qParam 1 ((p:ℂ)*z) := by
    rw [qu]
    simp only [Periodic.qParam,Complex.ofReal_one,div_one,← exp_nat_mul]
    congr 1
    ring
  have d := MordellHecke.dilated_series p hp.pos (u^p) (F (ofComplex ((p:ℂ)*z)))
    (qCoefficient F) (qb ▸ form_series F _ (by simp [Complex.mul_im]; positivity))
  have a := MordellHecke.translated_average p hp.pos ζ u
    (fun l => (Complex.isPrimitiveRoot_exp p hp.ne_zero).pow_eq_one_iff_dvd l)
    (qCoefficient F) (fun b => F (ofComplex (((z:ℂ)+b)/p)))
    (fun b _ => qt b ▸ form_series F _ (by simp [Complex.div_im,Complex.normSq_apply]; positivity))
  rw [div_eq_inv_mul]
  apply ((d.mul_left ((p:ℂ)^((k:ℤ)-1))).add a).unique
  have e := (form_series F z z.im_pos).mul_left (normalizedQ k F p * scaleK k p)
  rw [ofComplex_apply] at e
  apply e.congr_fun
  intro j
  simp only [qu,← mul_assoc,← hecke_coeff F hp hk h]
  by_cases hj : p ∣ j <;> simp [hj]
  ring

end UniformDivisor.Spectral
end
