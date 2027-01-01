import Conjectures.LanglandsBridges.UnitAdjointEulerReconstruction
namespace IE
open UnitEuler PowerSeries

theorem rsC (z x : ℂ) : rescale z (C x) = C x := by
  ext n
  rw [coeff_rescale,coeff_C]
  split <;> simp_all

theorem rsP (z : ℂ) (p : Polynomial ℂ) :
    ((p.comp (Polynomial.C z * Polynomial.X)) : PowerSeries ℂ) = rescale z p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp,Polynomial.coe_add,hp,hq,Polynomial.coe_add,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp]
    simp only [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,
      map_mul,rsC,map_pow,rescale_X]

theorem fac {r : ℕ} {m : ℕ → ℕ} (t : ∀ d : ℕ, Fin (m d) → Fin r → ℂ)
    (ht : ∀ d v i, ‖t d v i‖ = 1) (z : ℂ) (j : ℕ) :
    (∏ d ∈ Finset.Icc 1 j, ∏ v : Fin (m d), ∏ i : Fin r,
      (1 - C (t d v i * z ^ d) * X^d) * (1 - C (t d v i) * X^d)⁻¹) *
      (cut t j : PowerSeries ℂ) = rescale z (cut t j) := by
  rw [cut,← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d hd
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : constantCoeff (1 - C (t d v i) * X^d) ≠ 0 := by
    have hh : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
    simp [zero_pow hh]
  rw [Polynomial.coeToPowerSeries.ringHom_apply,lin,trim,if_pos (ht d v i),
    Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,
    Polynomial.coe_X,mul_assoc,PowerSeries.inv_mul_cancel _ h,mul_one,map_sub,map_one,
    map_mul (rescale z),rsC,map_pow,rescale_X,mul_pow,map_mul,map_pow,mul_assoc]

theorem series {r : ℕ} {m : ℕ → ℕ} (t : ∀ d : ℕ, Fin (m d) → Fin r → ℂ)
    (z : ℂ) (g : ℕ → PowerSeries ℂ)
    (hg : ∀ j, g j * (cut t j : PowerSeries ℂ) = rescale z (cut t j)) :
    ∃ u : PowerSeries ℂ, u * rescale z (euler t) = euler t ∧
      ∀ (j : ℕ) (T : PowerSeries ℂ), coeff j (T * g j) = coeff j (T*u) := by
  let E := euler t
  let H := rescale z E
  have hh : constantCoeff H ≠ 0 := by
    have eq := euler_cut t 0 0 le_rfl
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,cut_one,mul_one,coeff_zero_eq_constantCoeff_apply,map_one] at eq
    unfold H E
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,eq]
    exact one_ne_zero
  refine ⟨E * H⁻¹,by change E * H⁻¹ * H = E;rw [mul_assoc, PowerSeries.inv_mul_cancel _ hh,mul_one],?_⟩
  intro j T
  let B : PowerSeries ℂ := cut t j
  have h1 : ∀ i ≤ j, coeff i (E*B) = coeff i (1 : PowerSeries ℂ) := fun i hi => euler_cut t j i hi
  have h2 : ∀ i ≤ j, coeff i (rescale z (E*B)) = coeff i (1 : PowerSeries ℂ) := by
    intro i hi
    rw [coeff_rescale,h1 i hi,← coeff_rescale,map_one]
  have h3 : E*B*(T*g j) = rescale z (E*B) * (T * (E * H⁻¹)) := by
    calc
      _ = E * T * (g j * B) := by ring
      _ = E * T * rescale z B := by rw [show g j * B = rescale z B from hg j]
      _ = E * T * rescale z B * (H⁻¹ * H) := by rw [PowerSeries.inv_mul_cancel _ hh,mul_one]
      _ = _ := by rw [map_mul];unfold H;ring
  have h4 := congrArg (coeff j) h3
  rwa [coeff_congr_mul _ _ _ j h1,coeff_congr_mul _ _ _ j h2,one_mul,one_mul] at h4
end IE