import Conjectures.Bsd.ClosureDotPort01.Dot1LocalUniformizer
noncomputable section
namespace Dot1Sha.LocalUniformizer
open Conjectures.Bsd.SeedPlace NumberField Module Filter Real
open scoped Conjectures.Bsd.SeedPlace
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma norm_power (v : FinEmb K p) (x : K) (hx : x ≠ 0) :
    ∃ j : ℤ, ‖v x‖ ^ ee v = (p.val : ℝ) ^ j := by
  obtain ⟨uniform,hπ⟩ := exists_uniform_int v
  have hπ0 : (uniform:K) ≠ 0 := by
    intro h
    have hh : 0 < ‖v (uniform:K)‖ := hπ.symm ▸ rad_pos v
    simpa [h] using hh
  have hpos : 0 < ‖v x‖ := norm_pos_iff.mpr ((map_ne_zero v).2 hx)
  have hr : Real.log (rad v) < 0 := Real.log_neg (rad_pos v) (rad_lt v)
  let t := Real.log ‖v x‖ / Real.log (rad v)
  let n : ℤ := ⌊t⌋
  let y : K := x / (uniform:K)^n
  have hy0 : y ≠ 0 := div_ne_zero hx (zpow_ne_zero _ hπ0)
  have hypos : 0 < ‖v y‖ := norm_pos_iff.mpr ((map_ne_zero v).2 hy0)
  have hylog : Real.log ‖v y‖ = (t-(n:ℝ))*Real.log (rad v) := by
    dsimp [y,t]
    rw [map_div₀,map_zpow₀,norm_div,norm_zpow,hπ,Real.log_div (ne_of_gt hpos) (zpow_ne_zero _ (rad_pos v).ne'),Real.log_zpow]
    field_simp [hr.ne] <;> ring
  have hf : 0 ≤ t-(n:ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hf' : t-(n:ℝ) < 1 := by have h := Int.lt_floor_add_one t; linarith
  have hylog0 : Real.log ‖v y‖ ≤ 0 := by rw [hylog]; exact mul_nonpos_of_nonneg_of_nonpos hf hr.le
  have hylogr : Real.log (rad v) < Real.log ‖v y‖ := by rw [hylog]; nlinarith only [mul_lt_mul_of_neg_right hf' hr]
  have hy1 : ‖v y‖ ≤ 1 := (Real.log_le_log_iff hypos zero_lt_one).mp (by simpa using hylog0)
  have hyr : rad v < ‖v y‖ := (Real.log_lt_log_iff (rad_pos v) hypos).mp hylogr
  have hy_eq : ‖v y‖ = 1 := le_antisymm hy1 (le_of_not_gt fun hh => (not_le_of_gt hyr) (le_rad v hh))
  have hxy : ‖v x‖ = rad v ^ n := by
    dsimp [y] at hy_eq
    rw [map_div₀,map_zpow₀,norm_div,norm_zpow,hπ] at hy_eq
    exact (div_eq_one_iff_eq (zpow_ne_zero _ (rad_pos v).ne')).mp hy_eq
  refine ⟨-n,?_⟩
  rw [hxy,← zpow_natCast,← zpow_mul, mul_comm, zpow_mul, zpow_natCast, rad_pow,cp_norm_p,inv_zpow,← zpow_neg]
end Dot1Sha.LocalUniformizer
