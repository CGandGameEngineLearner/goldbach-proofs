import Conjectures.TriangleLogSaving.Gi02.PriorBase
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.TriangleLogSaving.Dc04.Fourier
import Conjectures.TriangleLogSaving.Gv03.Progress

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses the registry seed EstermannAlmostAllPolylog, our DC04 and GV03,
-- and via GV03 the GRH work of Levent Alpöge with Claude and the community AP estimate.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

private def weighted (a : ℝ) (q : ℕ) := (CellP.tw q : ℂ) * e (a*q)

private theorem periodicW (a : ℝ) (q : ℕ) :
    e ((q:ℝ) * Int.fract a) = e (a*q) := by
  have hz (z : ℤ) : e z = 1 := by
    cases z with
    | ofNat m => simpa using e_nat m
    | negSucc m => rw [Int.cast_negSucc, e_neg, e_nat, star_one]
  conv => rhs; rw [show a*q = q * Int.fract a + ((⌊a⌋ * q : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring]
  rw [e_add, hz, mul_one]

private theorem endW : ∀ᶠ n : ℕ in atTop, ∀ T, big T n → ∀ a, ¬near n a (T^400) →
    ∀ m : ℕ, n ≤ 8*m → m+2 ≤ n →
      ‖∑ q ∈ range (m+1), weighted a q‖ * log n ≤ n := by
  obtain ⟨N,H⟩ := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachEstermann.uniformMinorSum
    3 (by norm_num)
  filter_upwards [eventually_ge_atTop (8*N+8)] with n hn
  intro T h a ha m hm hm'
  have hn8 : 8 ≤ n := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0:ℝ) < n := by positivity
  have hmn : (n:ℝ) ≤ 8*m := by exact_mod_cast hm
  have hT : (8:ℝ) ≤ T := by exact_mod_cast (show 8 ≤ T by have := h.1; omega)
  have h1 : (1:ℝ) ≤ T := by linarith
  have hL : 512 ≤ log n := by
    have : (1024:ℝ) ≤ T := by exact_mod_cast h.1
    linarith [h.2.2.1]
  have hlog : log n ≤ 3 + log m := by
    have := log_le_log hn0 hmn
    rw [log_mul (by norm_num) hm0.ne', show (8:ℝ) = 2^3 by norm_num, log_pow] at this
    norm_num at this
    linarith [log_two_lt_d9]
  have hM : 1 ≤ log m := by linarith
  have hQ : (8:ℝ) * (Nat.log 2 (m+2) : ℝ)^22 ≤ (T:ℝ)^400 := by
    have hp : (2:ℝ)^Nat.log 2 (m+2) ≤ n := by
      exact_mod_cast (Nat.pow_log_le_self 2 (show m+2 ≠ 0 by omega)).trans hm'
    have hd := log_le_log (by positivity) hp
    rw [log_pow] at hd
    have hb : (Nat.log 2 (m+2) : ℝ) ≤ (T:ℝ)^2 := by
      have hb' : (Nat.log 2 (m+2) : ℝ) ≤ 2*T := by
        nlinarith [log_two_gt_d9, h.2.1, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m+2))]
      nlinarith
    calc
      _ ≤ (T:ℝ) * ((T:ℝ)^2)^22 := by gcongr
      _ = (T:ℝ)^45 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hh := H m (by omega) (Int.fract a)
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hw := hh (by
    rintro ⟨q,b,hq,hq',_,_,hb⟩
    apply ha
    norm_num [Nat.ceil_ofNat] at hq' hb
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    refine ⟨q,hq, hq'.trans ?_, b + ⌊a⌋ * q, ?_⟩
    · exact_mod_cast (show (Nat.log 2 (m+2):ℝ)^22 ≤ (T:ℝ)^400 by
        linarith [show (0:ℝ) ≤ (Nat.log 2 (m+2):ℝ)^22 by positivity])
    rw [le_div_iff₀ (by positivity)] at hb
    rw [show a*q - ((b + ⌊a⌋ * q : ℤ):ℝ) = (Int.fract a - b/q)*q by
      rw [Int.fract]; push_cast; field_simp; ring, abs_mul, abs_of_pos hq0]
    calc
      _ ≤ |Int.fract a - b / (q:ℝ)| * q * (8*m) := by gcongr
      _ = 8 * (|Int.fract a - b / (q:ℝ)| * (q*m)) := by ring
      _ ≤ _ := by push_cast; linarith only [hb, hQ])
  have hw' : ‖∑ q ∈ range (m+1), weighted a q‖ ≤ (m:ℝ) * log m ^ (-(3:ℝ)) := by
    simp_rw [weighted, ← periodicW]
    exact hw.2
  rw [rpow_neg (by linarith), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast,
    ← div_eq_mul_inv] at hw'
  have h3 : log n ≤ log m ^ 3 := by
    have hx : 4 ≤ log m := by linarith only [hL,hlog]
    have hy : 4 * log m ≤ log m ^ 2 := by nlinarith only [hx]
    linarith only [hy, hx, hlog, pow_le_pow_right₀ hM (show 2 ≤ 3 by decide)]
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans
    (((le_div_iff₀ (by positivity)).mp hw').trans (by exact_mod_cast (show m ≤ n by omega)))

private theorem zeroW : ∀ᶠ n : ℕ in atTop, ∀ T, big T n →
    (∑ q ∈ win n 1, CellP.tw q) ≤ 2*n := by
  obtain ⟨C,hC,H⟩ := CellP.progress
  filter_upwards [eventually_ge_atTop (1024:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)]
    with n hn hC'
  change C ≤ log n at hC'
  intro T h
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by have := h.1; omega)
  have hs : (T:ℝ)^3 ≤ √(n:ℝ) := by
    rw [le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact (pow_le_pow_right₀ hT (by decide : 3*2 ≤ 1000000)).trans h.2.2.2
  have hb : C * CellP.tau n ^ 4 ≤ √(n:ℝ) := by
    unfold CellP.tau
    rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt (by linarith)]
    refine le_trans ?_ hs
    rw [show (T:ℝ)^3 = T * (T:ℝ)^2 by ring]
    exact mul_le_mul (hC'.trans h.2.1) (pow_le_pow_left₀ (by linarith) h.2.1 2) (sq_nonneg _) (by positivity)
  have hh := H n 1 0 0 n hn (by decide) (by omega) (by decide) (by omega) le_rfl
  rw [filter_true_of_mem (fun z _ => by simp [Nat.mod_one]), Nat.sub_zero, Nat.totient_one,
    Nat.cast_one, div_one] at hh
  have hd := (le_abs_self _).trans hh
  have he := mul_le_mul_of_nonneg_right hb (sqrt_nonneg (n:ℝ))
  rw [mul_self_sqrt (by positivity)] at he
  refine le_trans (b := ∑ q ∈ Ico 0 n, CellP.tw q) ?_ (by linarith)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    simp only [win, mem_filter, mem_Icc, one_mul] at hq
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro q _ _
    unfold CellP.tw
    split
    · next hp => exact log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl

private theorem diffW {n : ℕ} (a : ℝ) (hn : 512 ≤ log n) :
    ‖signal n 1 a * (log n : ℂ) - ∑ q ∈ win n 1, weighted a q‖ * log n ≤
      6 * ∑ q ∈ win n 1, CellP.tw q := by
  simp only [signal, one_mul, sum_mul, ← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by linarith))
    ?_
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun q hq => ?_
  simp only [win, mem_filter, mem_Icc, one_mul] at hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu := log_le_log hn0 (show (n:ℝ) ≤ 4*q by exact_mod_cast hq.2.2.1)
  rw [log_mul (by norm_num) hq0.ne'] at hu
  have hl := log_le_log hq0 (show (q:ℝ) ≤ n by exact_mod_cast hq.1.2)
  rw [weighted, CellP.tw, ite_eq_left hq.2.1, mul_comm (e _), ← sub_mul, ← Complex.ofReal_sub,
    norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
  have h4 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right (show log n - log q ≤ 3 by linarith)
    (show 0 ≤ log n by linarith)]

private theorem piecesW (n : ℕ) (a : ℝ) :
    ∑ q ∈ win n 1, weighted a q =
      (∑ q ∈ range ((n-1)/2+1), weighted a q) - ∑ q ∈ range ((n-1)/4+1), weighted a q := by
  rw [← sum_sdiff_eq_sub (range_mono (by omega : (n-1)/4+1 ≤ (n-1)/2+1))]
  apply sum_subset
  · intro q hq
    simp only [win, mem_filter, mem_Icc, one_mul] at hq
    simp only [Finset.mem_sdiff, mem_range]
    omega
  intro q hq hh
  simp only [Finset.mem_sdiff, mem_range] at hq
  have hp : ¬q.Prime := by
    intro hp
    apply hh
    have := hp.two_le
    simp only [win, mem_filter, mem_Icc, one_mul]
    exact ⟨⟨this, by omega⟩, hp, by omega, by omega⟩
  simp [weighted, CellP.tw, hp]

theorem minorSignal : ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ), big T n → ∀ a : ℝ,
    ¬near n a (T^400) → ‖signal n 1 a‖*(log n)^2 ≤ 1000*(n:ℝ) := by
  filter_upwards [zeroW, endW, eventually_ge_atTop (16:ℕ)] with n hz hw hn
  intro T h a ha
  have hL : 512 ≤ log n := by
    have : (1024:ℝ) ≤ T := by exact_mod_cast h.1
    linarith only [this,h.2.2.1]
  have h0 : 0 ≤ log n := by linarith
  have hu := hw T h a ha ((n-1)/2) (by omega) (by omega)
  have hl := hw T h a ha ((n-1)/4) (by omega) (by omega)
  let W := ∑ q ∈ win n 1, weighted a q
  have hw' : ‖W‖ * log n ≤ 2*n := by
    unfold W
    rw [piecesW]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) h0) ?_
    rw [add_mul]
    linarith only [hu, hl]
  have hh := mul_le_mul_of_nonneg_right
    (norm_le_norm_sub_add (signal n 1 a * (log n : ℂ)) W) h0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, add_mul] at hh
  unfold W at hh hw'
  linarith only [hh, hw', diffW a hL, hz T h, Nat.cast_nonneg (α := ℝ) n]

end FArc
