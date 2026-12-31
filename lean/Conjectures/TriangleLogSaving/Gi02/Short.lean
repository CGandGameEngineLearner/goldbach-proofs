import Conjectures.TriangleLogSaving.Gi02.Base
import Conjectures.TriangleLogSaving.Gv03.Progress

-- Our GV03 Progress uses GRH by Levent Alpöge with Claude and the community GrhProgressionError.
open Finset Filter Real DR
open scoped Topology Classical
namespace PhaseWin

private theorem shortAux (x n s u : ℕ) (hn : 1024 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hl : 1 ≤ log n) (D : ℝ)
    (hd : (∑ z ∈ Ico s u, CellP.tw z) ≤ D) :
    (((Ico s u).filter Nat.Prime).card : ℝ) * log x ≤
      2*D + sqrt n * log n := by
  let S := (Ico s u).filter Nat.Prime
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog := log_le_log (by linarith : 0 < (x : ℝ)) (show (x : ℝ) ≤ n by exact_mod_cast hxn)
  have hsum : ∑ z ∈ S, log z ≤ D := by
    simpa only [S, sum_filter, CellP.tw] using hd
  have hsmall : ∑ z ∈ S, (if (z : ℝ) ≤ sqrt n then log n else 0) ≤ sqrt n * log n := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    refine le_trans ?_ (Nat.floor_le (sqrt_nonneg (n : ℝ)))
    norm_cast
    refine le_trans (b := (Icc 1 ⌊sqrt n⌋₊).card) ?_ (by simp [Nat.card_Icc])
    apply card_le_card
    intro z hz
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨(mem_filter.mp hz).2.one_le, Nat.le_floor hz'⟩
  calc
    _ = ∑ _z ∈ S, log x := by simp [S]
    _ ≤ ∑ z ∈ S, (2*log z + if (z : ℝ) ≤ sqrt n then log n else 0) := by
      refine sum_le_sum fun z hz => ?_
      have hzp : (1 : ℝ) ≤ z := by exact_mod_cast (mem_filter.mp hz).2.one_le
      split
      · linarith [log_nonneg hzp]
      · rename_i h
        have hsq := log_le_log (show 0 < (n : ℝ) by positivity)
          ((Real.sqrt_lt (by positivity) (by positivity)).mp (lt_of_not_ge h)).le
        rw [Real.log_pow] at hsq
        norm_num at hsq
        linarith
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; linarith

theorem shortP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((primes x).card : ℝ)*log x ≤ C*x ∧
    ∀ s t : ℕ, t ≤ 2*x → t ≤ s+4*wh x →
      (((Icc s t).filter Nat.Prime).card:ℝ)*log x ≤ C*wh x := by
  obtain ⟨C, hc, H⟩ := CellP.progress
  refine ⟨16 + 8*C, by positivity, ?_⟩
  have ht : Tendsto (fun x : ℕ => ((4*x : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id) (fun x => by simp; omega) tendsto_id)
  filter_upwards [eventually_ge_atTop 1024, (tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 1), ht.eventually ((isLittleO_log_rpow_rpow_atTop 3
      (show (0:ℝ) < 1/2 by norm_num)).bound (show (0:ℝ) < 1 by norm_num))] with x hx hl he
  let n := 4*x
  change 1 ≤ log n at hl
  change ‖log n ^ (3:ℝ)‖ ≤ 1 * ‖(n:ℝ) ^ ((1:ℝ)/2)‖ at he
  rw [one_mul, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _),
    show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_of_nonneg (by positivity)] at he
  have hn : 1024 ≤ n := by unfold n; omega
  have hxn : x ≤ n := by unfold n; omega
  have hL : log x ≤ log n := log_le_log (by positivity) (by exact_mod_cast hxn)
  have hn4 : (n:ℝ) = 4*x := by simp [n]
  have hlog : 0 < log x := log_pos (by exact_mod_cast (show 1 < x by omega))
  have hs : sqrt (log x) ≤ log n := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hwh : (x:ℝ) ≤ wh x * log n :=
    ((div_le_iff₀ (by positivity : 0 < sqrt (log x))).mp
      (Nat.le_ceil ((x:ℝ) / sqrt (log x)))).trans (by unfold wh; gcongr)
  have he3 : log n ^ 2 * sqrt n * log n ≤ (n:ℝ) := by
    convert mul_le_mul_of_nonneg_right he (sqrt_nonneg n) using 1
    · ring
    · rw [Real.mul_self_sqrt (by positivity)]
  have he1 : log n ^ 2 * sqrt n ≤ 4*(x:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ log n ^ 2 * sqrt n by positivity)]
  have he2 : log n ^ 2 * sqrt n ≤ 4*(wh x:ℝ) := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log n)
    linarith
  have he0 : sqrt n * log n ≤ log n ^ 2 * sqrt n := by
    nlinarith [mul_le_mul_of_nonneg_right (show log n ≤ log n ^ 2 by nlinarith) (sqrt_nonneg n)]
  have aux (s u : ℕ) (hsu : s ≤ u) (hu : u ≤ n) := by
    have h := (abs_le.mp (H n 1 0 s u hn (by decide) (by omega) (by simp) hsu hu)).2
    simp only [Nat.mod_one, filter_true, Nat.totient_one, Nat.cast_one, div_one,
      CellP.tau, show sqrt (log n) ^ 4 = log n ^ 2 by
        rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (by linarith)]] at h
    exact shortAux x n s u hn (by omega) hxn hl _ (sub_le_iff_le_add.mp h)
  constructor
  · have ha := aux 0 (2*x) (by omega) (by unfold n; omega)
    rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at ha
    push_cast at ha
    unfold primes
    linarith [mul_le_mul_of_nonneg_left he1 hc.le]
  · intro s t ht' ht''
    have ha := aux (min s (t+1)) (t+1) (min_le_right _ _) (by unfold n; omega)
    rw [show Ico (min s (t+1)) (t+1) = Icc s t by
      ext z; simp only [mem_Ico, mem_Icc]; omega] at ha
    have hw : (1:ℝ) ≤ wh x := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < (x:ℝ)/sqrt (log x))
    have hb : ((t+1 - min s (t+1) : ℕ) : ℝ) ≤ 4*(wh x:ℝ)+1 := by
      exact_mod_cast (show t+1 - min s (t+1) ≤ 4*wh x+1 by omega)
    linarith [mul_le_mul_of_nonneg_left he2 hc.le]

end PhaseWin
