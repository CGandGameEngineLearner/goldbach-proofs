import Conjectures.TriangleLogSaving.Gv04.Defs


open Filter Finset
namespace LiftM

theorem prices (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1024 ≤ n →
    let L := Real.log n
    let H := ⌈8*Real.sqrt L⌉₊
    1 ≤ L ∧ (2*H+1:ℝ)*(n/L^((11:ℝ)/4)) + (2*H+1:ℝ)^2*(n/L^((13:ℝ)/4)) ≤ ε/4 * Y n := by
  have lim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have large := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp lim
  filter_upwards [lim.eventually_ge_atTop 1,large.eventually_ge_atTop (1520/ε)] with n hl hb
  intro hn L H
  change 1 ≤ L at hl
  change 1520 / ε ≤ L^((1:ℝ)/4) at hb
  refine ⟨hl,?_⟩
  have hp : 0 < L := by linarith
  have hs : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hl
  have ht : 2*(H:ℝ)+1 ≤ 19*Real.sqrt L := by
    have hh : (H:ℝ) < 8 * Real.sqrt L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm : L^((11:ℝ)/4) = Real.sqrt L * (L^2 * L^((1:ℝ)/4)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_add hp,← Real.rpow_add hp]
    norm_num
  have hd : L^((13:ℝ)/4) = (Real.sqrt L)^2 * (L^2 * L^((1:ℝ)/4)) := by
    rw [Real.sq_sqrt hp.le,← Real.rpow_two,← Real.rpow_add hp,mul_comm L,← Real.rpow_add_one hp.ne']
    norm_num
  have hq : (0:ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < n by omega)
  have hY : (n:ℝ)/L^2 ≤ Y n := by
    unfold Y
    rw [le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le n) (by positivity)
  calc
    _ ≤ 19*Real.sqrt L * (n/L^((11:ℝ)/4)) + (19*Real.sqrt L)^2 * (n/L^((13:ℝ)/4)) := by gcongr
    _ = 380 / L^((1:ℝ)/4) * (n/L^2) := by
      rw [hm,hd]
      field_simp
      ring
    _ ≤ ε/4 * Y n := by
      apply mul_le_mul _ hY (by positivity) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ he] at hb
      linarith
end LiftM
