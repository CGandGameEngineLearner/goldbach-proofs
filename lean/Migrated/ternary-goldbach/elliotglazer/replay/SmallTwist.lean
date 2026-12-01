import SmallWindow
import RationalCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Finset TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy

private theorem small_geometry {δ : ℝ} (hd : |δ| ≤ 1/16) :
    1 ≤ ‖twistRate δ‖ ∧ ‖twistRate δ‖ ≤ 2 ∧ |(twistRate δ).arg| ≤ 1/2 := by
  let z := twistRate δ
  have hre : z.re=1 := by simp [z,twistRate]
  have him : |z.im| ≤ 1/2 := by
    have e : z.im = -(2*π*δ) := by simp [z,twistRate]
    rw [e,abs_neg,abs_mul,abs_of_pos (show 0<2*π by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hd (show 0≤2*π by positivity),Real.pi_lt_four]
  have hangle : |z.arg|<π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; norm_num))
  have htan : |Real.tan z.arg| ≤ 1/2 := by rwa [Complex.tan_arg,hre,div_one]
  have ha : |z.arg| ≤ 1/2 := by
    rcases le_or_gt 0 z.arg with h|h
    · rw [abs_of_nonneg h] at hangle ⊢
      exact (Real.le_tan h hangle).trans ((le_abs_self _).trans htan)
    · rw [abs_of_neg h] at hangle ⊢
      have ht := Real.le_tan (neg_nonneg.mpr h.le) hangle
      rw [Real.tan_neg] at ht
      exact ht.trans ((neg_le_abs _).trans htan)
  refine ⟨?_,?_,ha⟩
  · simpa [hre] using Complex.abs_re_le_norm z
  · have h := Complex.norm_le_abs_re_add_abs_im z
    change ‖z‖≤2; rw [hre,abs_one] at h; linarith

private theorem small_DN {q : ℕ} [NeZero q] (hq : q≤2200) : DN q ≤ 90 := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let v : ℚ := 512*2200^9*(2200+1)/(355/1000)
  have hc := upper_log_certificate 90 0 v (by norm_num [v]) (by norm_num) (by norm_num) (by norm_num [v,expPoly])
  have hq' : (q:ℝ)≤2200 := by exact_mod_cast hq
  have he : 512*(q:ℝ)^9*((q:ℝ)+1)/0.355 ≤ (v:ℝ) := by dsimp [v]; push_cast; gcongr <;> norm_num
  apply (Real.log_le_log (by positivity : (0:ℝ)<512*(q:ℝ)^9*((q:ℝ)+1)/0.355) he).trans
  simpa using hc

private theorem small_character {q : ℕ} [NeZero q] (hq : q≤2200) {D N δ : ℝ} (hD : D≤90)
    (hn : 2*10^19≤N) (hlog : Real.log N ≤ 45) (hd : |δ|≤1/16) :
    charBudget q D N δ oneCell oneCell ≤ 1400*Real.sqrt N + 30000 := by
  obtain ⟨hz0,hz1,harg⟩ := small_geometry hd
  have hN : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hrN : 1≤Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt (show 1≤N from le_trans (by norm_num) hn)
  have hrz : Real.sqrt ‖twistRate δ‖ ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hgap : 1≤gapAngle (twistRate δ) := by unfold gapAngle; linarith [Real.pi_gt_three]
  have hl2 : 1/2 ≤ Real.log 2 := by
    have h := lower_log_certificate 0 (1/2) 2 (by norm_num) (by norm_num) (by norm_num [expPoly])
    simpa using h
  have hleft : leftCoeff D ≤ 2300 := by
    unfold leftCoeff
    have hd' : 2/Real.log 2 ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hpos : 0 ≤ 2/Real.log 2+4.8 := by positivity
    have hh := mul_le_mul_of_nonneg_left (show 2*(D+37)+2.6≤257 by linarith) hpos
    linarith
  have hpi : Real.sqrt (2*π) ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have invN : N^(-(1/2):ℝ) = (Real.sqrt N)⁻¹ := by rw [Real.rpow_neg hN.le,← Real.sqrt_eq_rpow]
  have hfac : (Real.sqrt ‖twistRate δ‖+Real.sqrt N)*N^(-(1/2):ℝ) ≤ 3 := by
    rw [invN,← div_eq_mul_inv,div_le_iff₀ (by linarith)]; linarith
  have hfac0 : 0≤(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*N^(-(1/2):ℝ) := by positivity
  have hgap' : 2/gapAngle (twistRate δ)≤2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hcont : contourBudget D N δ/(2*π) ≤ 20700 := by
    unfold contourBudget
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul (mul_le_mul hleft hpi (Real.sqrt_nonneg _) (by norm_num)) hfac hfac0 (by norm_num)
    have hh' := mul_le_mul hh hgap' (by positivity : 0≤2/gapAngle (twistRate δ)) (by norm_num)
    linarith only [hh',Real.pi_gt_three]
  have hlogz : ‖Complex.log (twistRate δ)‖ ≤ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.log (twistRate δ))
    rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg hz0)] at h
    have hh := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hz0)
    linarith
  have hlogN : ‖Complex.log (N:ℂ)‖ = Real.log N := by
    rw [← Complex.ofReal_log hN.le,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hhlog : ‖Complex.log (N:ℂ)-Complex.log (twistRate δ)‖ ≤ 47 := by
    have h := norm_sub_le (Complex.log (N:ℂ)) (Complex.log (twistRate δ)); rw [hlogN] at h; linarith
  have hden : 1≤Real.log (10/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
  have hzero : Real.log (BP q 0/0.355)/Real.log (10/2) ≤ 123 := by
    rw [div_le_iff₀ (by linarith)]; linarith only [small_bp hq (y:=0) (by norm_num),hden]
  have hres := mul_le_mul hzero hhlog (norm_nonneg _) (by norm_num)
  have hmain := mul_le_mul_of_nonneg_left (gamma_small_twist hq _ hz0 harg) (Real.sqrt_nonneg N)
  have hunit := gamma_small_twist hq 1 (by simp) (by simp)
  unfold charBudget residueBudget
  linarith only [hres,hmain,hunit,hcont]

/-- A whole major-arc parameter region, with both tilings specified. -/
theorem small_twisted_budget {N δ : ℝ} (hn : 2*10^19≤N) (hlog : Real.log N ≤ 45)
    (q : ℕ) (hq0 : 0<q) (hq : q≤2200) (hd : |δ|≤1/16) :
    twistedBudget N q δ oneCell oneCell ≤ 0.001*N/Real.log N := by
  letI : NeZero q := ⟨hq0.ne'⟩
  let C := 1400*Real.sqrt N+30000
  have hn1 : 1<N := lt_of_lt_of_le (by norm_num) hn
  have hl := Real.log_pos hn1
  have hq' : (0:ℝ)<q := by exact_mod_cast hq0
  have hqmax : (q:ℝ)≤2200 := by exact_mod_cast hq
  have hc : conductorBudget q N δ oneCell oneCell ≤ C := by
    unfold conductorBudget; apply max_le
    · exact small_character (by decide) (by norm_num) hn hlog hd
    · apply sup'_le; intro d hmem
      have hdq : d≤q := by
        rcases mem_insert.mp hmem with e|e
        · subst d; omega
        · exact Nat.le_of_dvd hq0 (Nat.mem_divisors.mp e).1
      have hd0 : 0<d := by
        rcases mem_insert.mp hmem with e|e
        · omega
        · exact Nat.pos_of_mem_divisors e
      letI : NeZero d := ⟨hd0.ne'⟩
      exact small_character (hdq.trans hq) (small_DN (hdq.trans hq)) hn hlog hd
  have hs : Real.sqrt q ≤ 47 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h2 : 1/2 ≤ Real.log 2 := by
    have h := lower_log_certificate 0 (1/2) 2 (by norm_num) (by norm_num) (by norm_num [expPoly])
    simpa using h
  have h8 : Real.log q ≤ 8 := by
    have h := upper_log_certificate 8 0 2200 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
    exact (Real.log_le_log hq' hqmax).trans (by simpa using h)
  let D := Real.log q/Real.log 2*(1+Real.log N)
  have hD : D ≤ 736 := by
    have h' : Real.log q/Real.log 2 ≤ 16 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp only [D]; nlinarith only [mul_le_mul h' (show 1+Real.log N≤46 by linarith) (by linarith) (by norm_num)]
  have hf : Real.sqrt q*(conductorBudget q N δ oneCell oneCell+D) ≤ 47*(C+736) :=
    (mul_le_mul_of_nonneg_left (add_le_add hc hD) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hs (by dsimp [C]; positivity))
  have hx : (4400000000:ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have hx2 := Real.sq_sqrt (le_of_lt (lt_trans zero_lt_one hn1))
  have hscaled : 45*(736+47*(C+736)) ≤ 0.001*N := by
    dsimp only [C]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (Real.sqrt_nonneg N),hx,hx2]
  change D+Real.sqrt q*(conductorBudget q N δ oneCell oneCell+D) ≤ _
  apply ((add_le_add hD hf).trans _)
  rw [le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left hlog (by dsimp [C]; positivity)).trans (by linarith only [hscaled])

#print axioms small_twisted_budget
end GoldbachEnergy
