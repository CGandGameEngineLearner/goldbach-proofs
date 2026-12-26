import Mathlib
import Conjectures.Goldbach.SelbergSharpLargeSieve

/- We use the separated dual large sieve from the verified SelbergSharpLargeSieve
   module. We interpolate between the logarithmic phases of 3y and 3y+1. -/
noncomputable section
open Finset
open Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachBDHSharp.OAI.Ostmann
namespace CollatzDriftPairs

def phase (v : ℕ) : ℝ := Real.log (v : ℝ) / Real.log 2

def slope (y : ℕ) : ℝ := phase (3*y+1) - phase (3*y)

def line (y : ℕ) (t : ℝ) : ℝ := phase (3*y) + t * slope y

theorem log_two_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]

theorem slope_bounds {Y y : ℕ} (hY : 1 ≤ Y) (hy : Y ≤ y) :
    0 ≤ slope y ∧ slope y ≤ 1 / (Y : ℝ) := by
  have hp : (0 : ℝ) < Y := by exact_mod_cast hY
  have hh : (Y : ℝ) ≤ y := by exact_mod_cast hy
  have hy' : 0 < (y : ℝ) := hp.trans_le hh
  unfold slope phase
  push_cast
  rw [← sub_div]
  have hL := log_two_pos
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))) hL.le
  · have he := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (3*y+1)/(3*y) from by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at he
    apply (div_le_iff₀ hL).mpr
    refine he.trans ?_
    calc
      _ = 1 / (3 * (y : ℝ)) := by field_simp; ring
      _ ≤ 1 / (3 * (Y : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ 1 / (Y : ℝ) * Real.log 2 := by
        field_simp
        linarith [Real.log_two_gt_d9]

private theorem phase_gap {a b Y : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 12*Y) :
    1 / (12 * (Y : ℝ)) ≤ phase b - phase a := by
  have a0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have a1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have b0 : 0 < (b : ℝ) := by linarith
  have b1 : (b : ℝ) ≤ 12*Y := by exact_mod_cast hb
  have he := Real.log_le_sub_one_of_pos (div_pos a0 b0)
  rw [Real.log_div a0.ne' b0.ne'] at he
  unfold phase
  rw [← sub_div]
  refine (one_div_le_one_div_of_le b0 b1).trans ?_
  apply (le_div_iff₀ log_two_pos).mpr
  calc
    _ ≤ 1 / (b : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 1 - (a : ℝ) / b := by field_simp; linarith
    _ ≤ _ := by linarith

private theorem phase_double {a : ℕ} (ha : 0 < a) : phase (2*a) = 1 + phase a := by
  have hL := log_two_pos
  unfold phase
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), add_div, div_self hL.ne']

private theorem line_bounds {Y y : ℕ} {t : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phase (3*y) ≤ line y t ∧ line y t ≤ phase (3*y+1) := by
  have hd := (slope_bounds hY hy).1
  have h := mul_le_mul_of_nonneg_right ht.2 hd
  have hh := mul_nonneg ht.1 hd
  unfold line
  unfold slope at *
  constructor <;> linarith

private theorem line_dist {Y y z : ℕ} {t : ℝ} (hY : 1 ≤ Y)
    (hy : Y ≤ y ∧ y < 2 * Y) (hz : Y ≤ z ∧ z < 2 * Y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hyz : z < y) (m : ℤ) :
    1 / (12 * (Y : ℝ)) ≤ |line y t - line z t - (m : ℝ)| := by
  obtain ⟨y₁,y₂⟩ := line_bounds hY hy.1 ht
  obtain ⟨z₁,z₂⟩ := line_bounds hY hz.1 ht
  by_cases hm : m ≤ 0
  · have hmr : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have hh := phase_gap (a:=3*z+1) (b:=3*y) (Y:=Y) (by omega) (by omega) (by omega)
    exact le_trans (by linarith) (le_abs_self _)
  · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
    have hh := phase_gap (a:=3*y+1) (b:=2*(3*z)) (Y:=Y) (by omega) (by omega) (by omega)
    rw [phase_double (by omega)] at hh
    exact le_trans (by linarith) (neg_le_abs _)

theorem spacing {Y : ℕ} {S : Finset ℕ} {t : ℝ} (hY : 1 ≤ Y)
    (hs : ∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CircleSeparated (fun y : S => line y t) (1 / (12 * (Y : ℝ))) := by
  intro y z hne m
  rcases lt_or_gt_of_ne (show y.val ≠ z.val from fun e => hne (Subtype.ext e)) with hl|hl
  · have hh := line_dist hY (hs z z.property) (hs y y.property) ht hl (-m)
    rw [Int.cast_neg, show line z t - line y t - -(m : ℝ) = -(line y t - line z t - m)
      by ring, abs_neg] at hh
    exact hh
  · exact line_dist hY (hs y y.property) (hs z z.property) ht hl m

def freq (h : ℕ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * h

def signal (S : Finset ℕ) (a : ℕ → ℂ) (h : ℕ) (t : ℝ) : ℂ :=
  ∑ y ∈ S, a y * Complex.exp (freq h * (line y t : ℂ))

theorem sieve {H Y : ℕ} {S : Finset ℕ} {t : ℝ} (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hs : ∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : ℕ → ℂ) :
    ∑ h ∈ range (2*H+1), ‖signal S a h t‖ ^ 2 ≤
      12 * ((H:ℝ) + Y) * ∑ y ∈ S, ‖a y‖ ^ 2 := by
  have yp : (0 : ℝ) < Y := by exact_mod_cast hY
  have hu := sieve_dual_energy_bound _ _ (by positivity) (spacing hY hs ht)
    (fun y : S => a y) (2*H+1) 0
  have e (h : ℕ) (x : ℝ) :
      sieveHalfPhase (2 * (0 + (h : ℝ)) * x) = Complex.exp (freq h * x) := by
    rw [phase_exp_two_zero]
    congr 1
    unfold freq
    push_cast
    ring
  have es (h : ℕ) := Finset.sum_attach S
    (fun y => a y * Complex.exp (freq h * (line y t : ℂ)))
  simp only [e, ← Finset.attach_eq_univ, es,
    Finset.sum_attach S (fun y => ‖a y‖ ^ 2)] at hu
  refine hu.trans ?_
  gcongr
  rw [one_div, inv_div, div_one]
  have hr : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  push_cast
  linarith

def velocity (a : ℕ → ℂ) (y : ℕ) : ℂ := a y * slope y

theorem velocity_sq {Y : ℕ} {S : Finset ℕ} (hY : 1 ≤ Y)
    (hs : ∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) (a : ℕ → ℂ) :
    ∑ y ∈ S, ‖velocity a y‖ ^ 2 ≤ (1 / (Y:ℝ))^2 * ∑ y ∈ S, ‖a y‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hp,hb⟩ := slope_bounds hY (hs y hy).1
  rw [velocity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
    mul_pow, mul_comm]
  gcongr

theorem signal_deriv (S : Finset ℕ) (a : ℕ → ℂ) (h : ℕ) (t : ℝ) :
    HasDerivAt (signal S a h) (freq h * signal S (velocity a) h t) t := by
  unfold signal
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (fun y _ => ?_)
  have hh : HasDerivAt (line y) (slope y) t := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' t).mul_const (slope y)).const_add (phase (3*y)))
  convert ((hh.ofReal_comp.const_mul (freq h)).cexp.const_mul (a y)) using 1
  unfold velocity
  ring

theorem energy_sub_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C) (f g : ℕ → ℝ → ℂ)
    (hd : ∀ h t, HasDerivAt (f h) (g h t) t)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ h ∈ range N, ‖g h t‖ ^ 2 ≤ C) :
    ∑ h ∈ range N, ‖f h 1 - f h 0‖ ^ 2 ≤ C := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℂ)).symm
  let F := fun t => E (fun h => f h.val t)
  let G := fun t => E (fun h => g h.val t)
  have hfg (t : ℝ) : HasDerivAt F (G t) t := by
    have he : HasDerivAt (fun t (h : Fin N) => f h.val t) (fun h => g h.val t) t :=
      hasDerivAt_pi.mpr (fun h => hd h.val t)
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t he
  have hle : ‖F 1 - F 0‖ ≤ Real.sqrt C := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := G) (fun t _ => (hfg t).hasDerivWithinAt)
    intro t ht
    apply Real.le_sqrt_of_sq_le
    rw [PiLp.norm_sq_eq_of_L2]
    have hh := hg t ⟨ht.1,ht.2.le⟩
    rw [← Fin.sum_univ_eq_sum_range] at hh
    exact hh
  have hh := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [Real.sq_sqrt hC, PiLp.norm_sq_eq_of_L2] at hh
  rw [← Fin.sum_univ_eq_sum_range]
  exact hh


private theorem freq_bound {H h : ℕ} (hh : h ∈ range (2 * H + 1)) :
    ‖freq h‖ ≤ 4 * Real.pi * H := by
  have hN : h ≤ 2 * H := Nat.le_of_lt_succ (mem_range.mp hh)
  have hR : (h:ℝ) ≤ 2 * H := by exact_mod_cast hN
  simp only [freq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat, Complex.norm_I, Complex.norm_natCast]
  nlinarith [Real.pi_pos]

private theorem change_small {H Y : ℕ} {S : Finset ℕ} (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hs : ∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) (a : ℕ → ℂ) :
    (∑ h ∈ range (2*H+1), ‖signal S a h 1 - signal S a h 0‖ ^ 2) ≤
      (12 * (4 * Real.pi)^2) * ((H:ℝ) + Y) * ((H:ℝ) / Y)^2 *
        ∑ y ∈ S, ‖a y‖ ^ 2 := by
  apply energy_sub_le (g := fun h t => freq h * signal S (velocity a) h t)
    (by positivity) (signal S a) (signal_deriv S a)
  intro t ht
  calc
    _ ≤ (4 * Real.pi * H)^2 *
        ∑ h ∈ range (2*H+1), ‖signal S (velocity a) h t‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun h hh => ?_)
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (freq_bound hh) _) (sq_nonneg _)
    _ ≤ (4 * Real.pi * H)^2 *
        (12 * ((H:ℝ) + Y) * ((1 / (Y:ℝ))^2 * ∑ y ∈ S, ‖a y‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left ((sieve hH hY hs ht (velocity a)).trans
        (mul_le_mul_of_nonneg_left (velocity_sq hY hs a) (by positivity))) (by positivity)
    _ = _ := by rw [div_pow, div_pow]; ring

private theorem change_large {H Y : ℕ} {S : Finset ℕ} (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hs : ∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) (a : ℕ → ℂ) :
    (∑ h ∈ range (2*H+1), ‖signal S a h 1 - signal S a h 0‖ ^ 2) ≤
      48 * ((H:ℝ) + Y) * ∑ y ∈ S, ‖a y‖ ^ 2 := by
  have hh (z w : ℂ) : ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2).trans
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  refine (Finset.sum_le_sum (fun h _ => hh (signal S a h 1) (signal S a h 0))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [sieve hH hY hs (t:=1) ⟨zero_le_one,le_rfl⟩ a,
    sieve hH hY hs (t:=0) ⟨le_rfl,zero_le_one⟩ a]

def atom (x : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (phase x : ℂ))

private theorem atom_pow (x h : ℕ) :
    Complex.exp (freq h * (phase x : ℂ)) = (atom x) ^ h := by
  unfold freq atom
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem estimate {H Y : ℕ} {S : Finset ℕ} (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hs : ∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) (a : ℕ → ℂ) :
    (∑ h ∈ Icc 1 (2*H), ‖∑ y ∈ S, a y * ((atom (3*y+1)) ^ h - (atom (3*y)) ^ h)‖ ^ 2) ≤
      (48 + 12 * (4 * Real.pi)^2) * ((H:ℝ) + Y) * (min 1 ((H:ℝ) / Y))^2 *
        ∑ y ∈ S, ‖a y‖ ^ 2 := by
  have hel (h : ℕ) :
      (∑ y ∈ S, a y * ((atom (3*y+1)) ^ h - (atom (3*y)) ^ h)) =
      signal S a h 1 - signal S a h 0 := by
    have h1 (y : ℕ) : line y 1 = phase (3*y+1) := by unfold line slope; ring
    have h0 (y : ℕ) : line y 0 = phase (3*y) := by unfold line; ring
    simp only [signal, h1, h0, atom_pow, mul_sub, Finset.sum_sub_distrib]
  simp_rw [hel]
  have hs' : Icc 1 (2 * H) ⊆ range (2 * H + 1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _)).trans ?_
  rcases le_total ((H : ℝ) / Y) 1 with h|h
  · rw [min_eq_right h]
    refine (change_small hH hY hs a).trans ?_
    gcongr
    linarith
  · rw [min_eq_left h, one_pow, mul_one]
    refine (change_large hH hY hs a).trans ?_
    gcongr
    nlinarith [sq_nonneg (4 * Real.pi)]

end CollatzDriftPairs
end

theorem Conjectures.Collatz.DriftPairs : (by
  classical
  exact (let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℕ, 1 ≤ H → 1 ≤ Y → ∀ S : Finset ℕ, (∀ y ∈ S, Y ≤ y ∧ y < 2 * Y) → ∀ a : ℕ → ℂ, (∑ h ∈ Finset.Icc 1 (2 * H), ‖∑ y ∈ S, a y * ((U (3 * y + 1)) ^ h - (U (3 * y)) ^ h)‖ ^ 2) ≤ C * ((H : ℝ) + (Y : ℝ)) * (min 1 ((H : ℝ) / (Y : ℝ))) ^ 2 * (∑ y ∈ S, ‖a y‖ ^ 2))) := by
  classical
  exact ⟨48 + 12 * (4 * Real.pi)^2, by positivity,
    fun _ _ hH hY _ hs a => CollatzDriftPairs.estimate hH hY hs a⟩
