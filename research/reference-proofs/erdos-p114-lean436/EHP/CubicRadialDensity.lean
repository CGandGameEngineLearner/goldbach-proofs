module

public import EHP.CubicRayMajorant

@[expose] public section

noncomputable section

open Real

namespace EHP

theorem cubic_radial_density_identity (A B ρ : ℝ) (hA : 0<A) (hB : 0<B)
    (hρ : 0<ρ) (hρ3 : ρ^3=B/A) :
    (3*ρ+ρ⁻¹^3)/(A*B)=
      3*(A^2)^(-(2/3:ℝ))*(B^2)^(-(1/3:ℝ))+1/B^2 := by
  have hfirst : ρ/(A*B)=(A^2)^(-(2/3:ℝ))*(B^2)^(-(1/3:ℝ)) := by
    apply (pow_left_inj₀ (by positivity) (by positivity)
      (by norm_num : (3:ℕ)≠0)).mp
    simp only [div_pow,mul_pow]
    rw [←Real.rpow_mul_natCast (sq_nonneg A),
      ←Real.rpow_mul_natCast (sq_nonneg B),hρ3]
    norm_num [Real.rpow_neg (sq_nonneg A),Real.rpow_neg (sq_nonneg B)]
    field_simp
  have hsecond : ρ⁻¹^3/(A*B)=1/B^2 := by
    rw [inv_pow,hρ3]
    field_simp
  calc
    (3*ρ+ρ⁻¹^3)/(A*B)=3*(ρ/(A*B))+ρ⁻¹^3/(A*B) := by ring
    _=_ := by rw [hfirst,hsecond]; ring

end EHP
