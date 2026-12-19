import Conjectures.Goldbach.F8Direct.FixedPointIntervals

namespace F8Direct.FixedPoint

def InvSqrtCheck (D : Int) (n : Nat) (b : Bounds) : Prop :=
  0 < n ∧ 0 ≤ b.lo ∧ 0 ≤ b.hi ∧ b.lo^2*(n:Int) ≤ D^2 ∧ D^2 ≤ b.hi^2*(n:Int)

instance (D : Int) (n : Nat) (b : Bounds) : Decidable (InvSqrtCheck D n b) := by
  unfold InvSqrtCheck
  infer_instance

theorem inverse_sqrt_sound {D : Int} (hD : 0 < D) {n : Nat} {b : Bounds}
    (hc : InvSqrtCheck D n b) : Contains D b (Real.sqrt (n:ℝ))⁻¹ := by
  rcases hc with ⟨hn,hl,hu,hlsq,husq⟩
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hlr : (0:ℝ) ≤ b.lo := by exact_mod_cast hl
  have hur : (0:ℝ) ≤ b.hi := by exact_mod_cast hu
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnr
  have h1 : ((b.lo:ℝ)*Real.sqrt (n:ℝ))^2 ≤ (D:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt hnr.le]
    exact_mod_cast hlsq
  have h2 : (D:ℝ)^2 ≤ ((b.hi:ℝ)*Real.sqrt (n:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt hnr.le]
    exact_mod_cast husq
  have h3 : (b.lo:ℝ)*Real.sqrt (n:ℝ) ≤ D :=
    (sq_le_sq₀ (mul_nonneg hlr hs.le) hDr.le).mp h1
  have h4 : (D:ℝ) ≤ (b.hi:ℝ)*Real.sqrt (n:ℝ) :=
    (sq_le_sq₀ hDr.le (mul_nonneg hur hs.le)).mp h2
  constructor
  · rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hs).mpr h3
  · rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hs).mpr h4

end F8Direct.FixedPoint
