import Conjectures.TriangleLogSaving.Gp01.Progress

open Finset Filter Real
open scoped Classical
noncomputable section
namespace ConeM

private theorem removeLog (s : Finset ℕ) (z e t : ℝ)
    (he : 0 < e) (he' : e ≤ 1) (ht : 0 ≤ t) (hz : 0 < z)
    (hv : 16 / e + 4 ≤ log z)
    (hs : ∀ k ∈ s, z / 4 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 8 * z)
    (hw : |(∑ k ∈ s, tw k) - s.card| ≤ e / 4 * t) :
    Fine (log z) s (e * (s.card + t)) := by
  let P := s.filter Nat.Prime
  have hsum : (∑ k ∈ s, tw k) = ∑ k ∈ P, log k := by
    simp [P, sum_filter, tw]
  have hh : |(P.card:ℝ) * log z - ∑ k ∈ s, tw k| ≤
      e / 4 * ∑ k ∈ s, tw k := by
    rw [hsum, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k hk
    obtain ⟨hl, hu⟩ := hs k (mem_filter.mp hk).1
    have hk' : 0 < (k : ℝ) := by linarith
    have h1 := log_le_log (by positivity : 0 < z / 4) hl
    have h2 := log_le_log hk' hu
    rw [log_div hz.ne' (by norm_num), show (4 : ℝ) = 2^2 by norm_num, log_pow] at h1
    rw [log_mul (by norm_num) hz.ne', show (8 : ℝ) = 2^3 by norm_num, log_pow] at h2
    norm_num at h1 h2
    have hu2 := Real.log_two_lt_d9
    have h3 : 16 / e ≤ log k := by linarith
    have h4 := (div_le_iff₀ he).mp h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply (abs_sub_le _ (∑ k ∈ s, tw k) _).trans
  apply (add_le_add hh hw).trans
  have h1 := (abs_le.mp hw).2
  have h2 : (∑ k ∈ s, tw k) ≤ s.card + t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le, mul_nonneg he.le
    (Nat.cast_nonneg (α := ℝ) s.card)]

private theorem logBudget (a e C : ℝ) (he : 0 < e) (hC : 0 < C) :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℝ, sqrt x ≤ z → z ≤ x →
      ∀ n : ℕ, 1024 ≤ n → (n:ℝ) ≤ 9*z →
      C * tau n ^ 4 * sqrt n ≤ e / 4 * (z / D a x) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2+a) (show (0:ℝ) < 1/4 by norm_num)).bound
    (show 0 < e/(48*C) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop 9] with x hx hx9
  intro z hz hzx n hn hnz
  have hx' : (9:ℝ) ≤ x := by exact_mod_cast hx9
  have hl := log_pos (show 1 < (x:ℝ) by linarith)
  have hz0 := (sqrt_nonneg _).trans hz
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hln : log n ≤ 2 * log x := by
    have hnx : (n:ℝ) ≤ (x:ℝ)^2 := by nlinarith
    simpa [log_pow] using log_le_log (by linarith : 0 < (n:ℝ)) hnx
  have hs : sqrt n ≤ 3 * sqrt z := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_sqrt hz0]⟩
  have ht : tau n ^ 4 ≤ (2 * log x)^2 := by
    rw [tau, show 4 = 2*2 by rfl, pow_mul, sq_sqrt (log_nonneg hn1)]
    exact pow_le_pow_left₀ (log_nonneg hn1) hln _
  change ‖log x ^ ((2:ℝ)+a)‖ ≤ e/(48*C) * ‖(x:ℝ)^((1:ℝ)/4)‖ at hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_add hl, Real.rpow_two] at hx
  have hp : (x:ℝ)^((1:ℝ)/4) ≤ sqrt z := by
    apply le_trans _ (sqrt_le_sqrt hz)
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (by positivity)]
    norm_num
  have hb : 48*C*(log x ^ 2 * D a x) ≤ e * sqrt z := by
    have hh := hx.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hh
    exact (mul_comm _ _).le.trans hh
  have hD : 0 < D a x := by unfold D; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht hC.le) hs
    (sqrt_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_right hb (sqrt_nonneg z),
    congrArg (fun u => e * u) (sq_sqrt hz0)]

theorem accurate (a δ : ℝ) (ha : 0 < a) (hd : 0 < δ) :
  ∀ᶠ x : ℕ in atTop, ∀ (i j : ℕ) (z v : ℝ),
    (z = Real.sqrt x ∧ v = Real.log x / 2 ∨ z = x ∧ v = Real.log x) →
    (∀ k ∈ Ioc i j, z / 4 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 8 * z) →
    Fine v (Ioc i j) (δ * (((Ioc i j).card:ℝ) + z / D a x)) := by
  obtain ⟨C,hC,H⟩ := progress
  let e := min δ 1
  have he : 0 < e := lt_min hd one_pos
  have _ := ha
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [logBudget a e C he hC, hlog.eventually
    (eventually_ge_atTop (2 * (16 / e + 4))), eventually_ge_atTop (4096^2)] with x hb hl hx
  intro i j z v hv hs
  change 2 * (16 / e + 4) ≤ log x at hl
  have hsx : 4096 ≤ sqrt x := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hx
  have hx' : sqrt x ≤ x := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) x)]
  have hz : sqrt x ≤ z ∧ z ≤ x ∧ v = log z ∧ 16 / e + 4 ≤ log z := by
    rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [log_sqrt (by positivity)]
      exact ⟨le_rfl,hx',rfl,by linarith⟩
    · exact ⟨hx',le_rfl,rfl,by linarith [show 0 < 16 / e by positivity]⟩
  rw [hz.2.2.1]
  have hz0 : 0 < z := by linarith [hz.1]
  have hD : 0 < D a x := by
    unfold D
    exact Real.rpow_pos_of_pos (log_pos (by linarith [hz.2.1])) a
  unfold Fine
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (min_le_left δ 1) (by positivity))
  apply removeLog _ _ _ _ he (min_le_right _ _) (by positivity) hz0 hz.2.2.2 hs
  by_cases hij : i < j
  · obtain ⟨hlj,huj⟩ := hs j (mem_Ioc.mpr ⟨hij,le_rfl⟩)
    have hn : 1024 ≤ j+1 := by
      have hj : (1024:ℝ) ≤ j := by linarith [hz.1]
      exact_mod_cast (show (1024:ℝ) ≤ (j:ℝ)+1 by linarith)
    have htop : ((j+1:ℕ):ℝ) ≤ 9*z := by push_cast; linarith [hz.1]
    have eq : Ico (i+1) (j+1) = Ioc i j := by
      ext k
      simp only [mem_Ico, mem_Ioc]
      omega
    have hh := H (j+1) 1 0 (i+1) (j+1) hn one_pos (by omega)
      (by simp) (by omega) le_rfl
    apply le_trans _ (hb z hz.1 hz.2.1 _ hn htop)
    simpa [eq, Nat.card_Ioc, sum_filter, Nat.mod_one] using hh
  · rw [Ioc_eq_empty (by omega)]
    simp only [sum_empty, card_empty, Nat.cast_zero, sub_zero, abs_zero]
    positivity

end ConeM
