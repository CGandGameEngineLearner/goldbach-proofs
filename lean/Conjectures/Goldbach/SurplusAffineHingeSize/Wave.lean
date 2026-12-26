import Conjectures.Goldbach.SurplusAffineHingeSize.Moment

noncomputable section
open scoped Classical
namespace SASH

/- Three successive first differences of the periodic Bernoulli polynomial
   give a zero-mean periodic continuation of the positive part on [-1,1].
   The period four leaves room for all three shifts. -/
open Real (pi)
def wave (m : ℕ) (t : ℝ) := Complex.exp ((2*pi*m*(t/4) : ℝ) * Complex.I)

set_option maxHeartbeats 2500000 in
lemma wave_add (m : ℕ) (t u : ℝ) : wave m (t+u) = wave m t * wave m u := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_norm (m : ℕ) (t : ℝ) : ‖wave m t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

def bs (m : ℕ) (t : ℝ) : ℝ :=
  (1 / (m:ℝ)^2 * (wave m t).re) / pi^2

set_option maxHeartbeats 2500000 in
lemma bs_sum {z : ℝ} (h0 : 0 ≤ z) (h4 : z ≤ 4) :
    HasSum (fun n => bs n z) (bernoulliFun 2 (z/4)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (show z/4 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  change HasSum (fun n : ℕ => 1 / (n:ℝ)^2 * Real.cos (2*pi*n*(z/4)))
    ((-1:ℝ)^2 * (2*pi)^2 / 2 / ((Nat.factorial 2 : ℕ):ℝ) * bernoulliFun 2 (z/4)) at h
  convert! h.div_const (pi^2) using 1
  · ext n
    simp [bs,wave,Complex.exp_re]
  · norm_num [Nat.factorial]
    field_simp
    <;> ring

set_option maxHeartbeats 2500000 in
lemma bs_left {z : ℝ} (hz : -4 ≤ z) (hz' : z ≤ 0) :
    HasSum (fun n => bs n z) ((z/4)^2 + z/4 + 6⁻¹) := by
  have h := bs_sum (show 0 ≤ z+4 by linarith) (by linarith)
  have hw (n : ℕ) : wave n 4 = 1 := by
    unfold wave
    convert Complex.exp_nat_mul_two_pi_mul_I n using 2
    push_cast
    ring
  simp only [bs,wave_add,hw,mul_one,bernoulliFun_two] at h
  unfold bs
  convert h using 1
  ring

set_option maxHeartbeats 2500000 in
lemma bs_both {z : ℝ} (h0 : -1 ≤ z) (h1 : z ≤ 1) :
    HasSum (fun n => bs n z) ((z/4)^2 + z/4 + 6⁻¹ - max 0 z / 2) := by
  rcases le_total z 0 with h|h
  · rw [max_eq_left h, zero_div,sub_zero]
    exact bs_left (by linarith) h
  · have hs := bs_sum h (by linarith)
    rw [bernoulliFun_two] at hs
    rw [max_eq_right h]
    convert hs using 1
    ring

def amp (m : ℕ) : ℂ :=
  ((-2 / pi^2 / (m:ℝ)^2 : ℝ):ℂ) *
    (1 - 3 * wave m (-1) + 3 * wave m (-2) - wave m (-3))

set_option maxHeartbeats 2500000 in
lemma wave_positive_part {z : ℝ} (h0 : -1 ≤ z) (h1 : z ≤ 1) :
    HasSum (fun n => (amp n * wave n z).re) (max 0 z) := by
  have ha := bs_both h0 h1
  have hb := bs_left (show -4 ≤ z + -1 by linarith) (by linarith)
  have hc := bs_left (show -4 ≤ z + -2 by linarith) (by linarith)
  have hd := bs_left (show -4 ≤ z + -3 by linarith) (by linarith)
  have h := (((ha.sub (hb.mul_left 3)).add (hc.mul_left 3)).sub hd).mul_left (-2)
  convert h using 1
  · ext m
    simp only [amp,bs,wave_add,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.add_re,Complex.one_re,Complex.sub_im,Complex.add_im,Complex.one_im,
      Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  · ring
end SASH
