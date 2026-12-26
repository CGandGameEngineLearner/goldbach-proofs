import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.ZeroMass

noncomputable section
namespace Quarter
open MeasureTheory Complex Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open Conjectures.TriangleLogSaving.Pv06.ExplicitKernel
open AnalyticNumberTheory.RiemannZeta

def summand (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^2

lemma summand_pos (n : ℕ) : 0 < summand n := by unfold summand; positivity
lemma summand_sum : Summable summand := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  exact h.congr fun n => by simp [summand,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]

lemma triv_piece {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    ‖V X s (trivialZetaZero n)‖ ≤ (1200 * X^(1/2-s.re)) * summand n := by
  have hX0 : 0 < X := by linarith
  have hz : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
    simp [trivialZetaZero,Complex.mul_re]
  have hn : (n:ℝ) ≤ ‖trivialZetaZero n - s‖ := by
    have h := (abs_le.mp (abs_re_le_norm (trivialZetaZero n - s))).1
    rw [sub_re,hz] at h
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [V_norm hX0]
  calc _ ≤ X^(1/2-s.re) * (1200 / (1+‖trivialZetaZero n-s‖)^2) := by
           refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hX ?_) (W_bound ?_)
             (norm_nonneg _) (by positivity)
           · linarith [Nat.cast_nonneg (α:=ℝ) n]
           · rw [sub_re,hz]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    _ ≤ X^(1/2-s.re) * (1200 / ((n:ℝ)+1)^2) := by
         rw [add_comm (n:ℝ)]; gcongr
    _ = _ := by unfold summand; ring

lemma mang_twist (hRH : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 0 ≤ s.re →
    ‖(∑' n, mang X s n) - V X s 1‖ ≤ B * X^(1/2-s.re) * Real.log (2+|s.im|) := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨C,hC,h⟩ := zero_sum hRH Z
  have hn : 0 < ∑' n, summand n := summand_sum.tsum_pos (fun i => (summand_pos i).le) 0 (summand_pos 0)
  refine ⟨C + 2400 * (∑' n, summand n),by positivity,?_⟩
  intro X hX s hs
  have hX0 : 0 < X := by linarith
  obtain ⟨_,_,ht,hf⟩ := explicit_twist Z hX hs
  have htr : ‖∑' n, V X s (trivialZetaZero n)‖ ≤ 1200 * X^(1/2-s.re) * ∑' n, summand n := by
    rw [←tsum_mul_left]
    exact (norm_tsum_le_tsum_norm ht.norm).trans
      (ht.norm.tsum_le_tsum (triv_piece hX hs) (summand_sum.mul_left _))
  rw [hf,show ∀ a b c : ℂ, a-b-c-a = -(b+c) by intros; ring,norm_neg]
  refine (norm_add_le ..).trans ((add_le_add (h hX hs) htr).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left (height_min s.im)
    (show 0 ≤ X^(1/2-s.re)*(∑' n, summand n) by positivity)]

lemma win_range {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 0 < n)
    (h : win (Real.log n - Real.log X) ≠ 0) : X < n ∧ (n:ℝ) < 2*X := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have hr := win_in h
  exact ⟨(Real.log_lt_log_iff hX hn0).mp (by linarith [hr.1]),
    (Real.log_lt_log_iff hn0 (by positivity)).mp
      (by rw [Real.log_mul (by norm_num) hX.ne']; linarith [hr.2,Real.log_two_gt_d9])⟩

lemma mang_support {X : ℝ} (hX : 0 < X) {s : ℂ} {n : ℕ} (h : mang X s n ≠ 0) :
    0 < n ∧ X < n ∧ (n:ℝ) < 2*X := by
  have hn : n ≠ 0 := by rintro rfl; simp [mang,ArithmeticFunction.map_zero] at h
  exact ⟨by omega,win_range hX (by omega) (fun e => h (by simp [mang,e]))⟩

lemma mang_bound {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    ‖mang X s n‖ ≤ (4 * X^(-s.re)) * Λ n := by
  have han := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  by_cases h : mang X s n = 0
  · rw [h,norm_zero]; positivity
  have hb := mang_support hX h
  have hn : 0 < (n:ℝ) := hX.trans hb.2.1
  rw [mang,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg han (win_bound _).1),
    ←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn,neg_re]
  calc _ ≤ (Λ n * 4) * X^(-s.re) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left (win_bound _).2 han)
              (Real.rpow_le_rpow_of_nonpos hX hb.2.1.le (by linarith)) (by positivity) (by positivity)
    _ = _ := by ring

lemma prime_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 0 ≤ s.re →
    ‖∑ n ∈ (Ioc 0 ⌊2*X⌋₊).filter (fun n => ¬ n.Prime), mang X s n‖ ≤
      C * X^(1/2-s.re) := by
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨4*(|B|+1)*Real.sqrt 2,by positivity,?_⟩
  intro X hX s hs
  have hp : 0 < X := by linarith
  have hu := hB (2*X)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at hu
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun n _ => mang_bound hp hs n)).trans
  rw [←mul_sum]
  calc _ ≤ 4 * X^(-s.re) * ((|B|+1)*Real.sqrt (2*X)) := by
             exact mul_le_mul_of_nonneg_left
               (hu.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (by positivity))) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow X,
                   sub_eq_add_neg,Real.rpow_add hp]; ring
end Quarter
