module

public import EHP.CubicPhaseCoordinates

@[expose] public section

noncomputable section

namespace EHP

/-- The product used in the cubic test loses the target phase. This
identity permits its interval enclosure to be computed directly,
without multiplying two dependent wide coefficient intervals. -/
theorem cubicCoordinate_product (n : ℕ) (hn : 2 ≤ n) (A u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 := by
  have hu' : u⁻¹ * star (u⁻¹) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_inv, hu]
    norm_num
  have hv' : v ^ (n - 2) * star (v ^ (n - 2)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hv]
    norm_num
  have hp : v ^ n = v ^ (n - 2) * v ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    _ = (u⁻¹ * star (u⁻¹)) * (v ^ (n - 2) * star (v ^ (n - 2))) *
        star A * v ^ 2 := by simp only [hp, star_mul]; ring
    _ = _ := by rw [hu', hv', one_mul, one_mul]

end EHP
