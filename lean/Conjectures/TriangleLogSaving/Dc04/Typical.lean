import Conjectures.TriangleLogSaving.Dc04.Tail
import Conjectures.TriangleLogSaving.Dc04.World

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

theorem typical : ∀ᶠ T : ℕ in atTop, ∀ Y : ℕ, World T Y →
    (((pop Y).filter (fun n => ¬ mild T n)).card:ℝ) * (T:ℝ)^10 ≤ Y := by
  obtain ⟨C, hc, hfull⟩ := full_bound
  obtain ⟨D, _, htail⟩ := tail_sum
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16*C)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D)] with T ht hd
  intro Y h
  have ht0 : 0 < T := by have := h.big; omega
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast ht0
  have hy : T^400 ≤ Y := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ ht1 (by decide : 400 ≤ 50000)).trans h.size
  have hy2 : 2 ≤ Y := by
    have hty : T ≤ T^400 := le_self_pow₀ ht0 (by decide)
    have := h.big
    omega
  let f (n : ℕ) := |series (T^400) n - full n|
  have hbad (n : ℕ) (hn : n ∈ (pop Y).filter fun n => ¬ mild T n) :
      1 ≤ f n * (T:ℝ)^10 := by
    obtain ⟨hn, hno⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    obtain ⟨ha,hb⟩ := hfull n (hy2.trans hl)
    by_contra! hsmall
    refine hno ⟨hsmall.le,ha,hb.trans ?_⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hl0 := Real.log_nonneg hn1
    have hl1 : Real.log n ≤ T := by
      have hle : (n:ℝ) ≤ 2*Y := by exact_mod_cast hu.le
      exact (Real.log_le_log (by linarith) (show (n:ℝ) ≤ 128*Y by linarith)).trans h.logs
    calc
      _ ≤ C * (2*(T:ℝ))^4 := by gcongr; linarith
      _ = 16*C * (T:ℝ)^4 := by ring
      _ ≤ T * (T:ℝ)^4 := by gcongr
      _ = _ := by ring
  have hs : (T:ℝ)^21 ≤ √((T^400:ℕ):ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, Nat.cast_pow]
    exact pow_le_pow_right₀ ht1 (by decide)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < T)
  calc
    _ ≤ (∑ n ∈ (pop Y).filter (fun n => ¬ mild T n), f n * (T:ℝ)^10) *
        (T:ℝ)^10 * T := by
      have hsum := sum_le_sum hbad
      simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
      gcongr
    _ ≤ (∑ n ∈ pop Y, f n * (T:ℝ)^10) * (T:ℝ)^10 * T := by
      gcongr
      · exact filter_subset _ _
    _ = (∑ n ∈ pop Y, f n) * (T:ℝ)^21 := by rw [← sum_mul]; ring
    _ ≤ (∑ n ∈ pop Y, f n) * √((T^400:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ D * Y := htail Y _ hy2 (pow_pos ht0 _) hy
    _ ≤ _ := by rw [mul_comm]; gcongr

end DR
