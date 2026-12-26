import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace Gap963

def wave (u : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * u) * Complex.I)

def energy (S : Finset ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ‖∑ x ∈ S, wave ((x : ℝ) * n * t)‖ ^ 2

def grid (K R j : ℕ) : ℝ := ((R : ℝ) + j) / (8 * K * R)

def close (s : ℕ) (t : ℝ) (x : ℕ) : Prop :=
  ∃ z : ℤ, |t * x - z| ≤ 1 / (2 * (s : ℝ))

private theorem sieve_wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sieve_wave_conj (x : ℝ) : (starRingEnd ℂ) (wave x) = wave (-x) := by
  unfold wave
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

private theorem sieve_wave_mul (x : ℝ) (j : ℕ) : wave (x * j) = wave x ^ j := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem sieve_wave_eq_one (x : ℝ) : wave x = 1 ↔ ∃ z : ℤ, x = z := by
  rw [wave, Complex.exp_eq_one_iff]
  apply exists_congr
  intro z
  constructor
  · intro he
    have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hπ
    rw [Complex.ofReal_intCast, ← he]
    push_cast
    ring
  · rintro rfl
    push_cast
    ring

private theorem sieve_pure {P a b : ℕ} (ha : a < P) (hb : b < P) (hne : a ≠ b) :
    (∑ j ∈ range P, wave (((a : ℝ) - b) / P * j)) = 0 := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have ha' : (a : ℝ) < P := by exact_mod_cast ha
  have hb' : (b : ℝ) < P := by exact_mod_cast hb
  have hne' : (a : ℝ) ≠ b := by exact_mod_cast hne
  have hx : wave (((a : ℝ) - b) / P) ≠ 1 := by
    intro he
    obtain ⟨z, hz⟩ := (sieve_wave_eq_one _).mp he
    have hs : |(z : ℝ)| < 1 := by
      rw [← hz, abs_div, abs_of_pos hp, div_lt_iff₀ hp, one_mul, abs_lt]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hs)
    rw [hz0, Int.cast_zero] at hz
    exact div_ne_zero (sub_ne_zero.mpr hne') hp.ne' hz
  have hn : wave (((a : ℝ) - b) / P) ^ P = 1 := by
    rw [← sieve_wave_mul, div_mul_cancel₀ _ hp.ne', sieve_wave_eq_one]
    exact ⟨(a : ℤ) - b, by push_cast; rfl⟩
  simp_rw [sieve_wave_mul]
  rw [geom_sum_eq hx, hn, sub_self, zero_div]

private theorem sieve_inner {P a b : ℕ} (ha : a < P) (hb : b < P)
    (hne : a ≠ b) (c d : ℝ) :
    (∑ j ∈ range P, wave (c + (a : ℝ) * j / P) *
      (starRingEnd ℂ) (wave (d + (b : ℝ) * j / P))) = 0 := by
  calc
    _ = wave (c - d) * ∑ j ∈ range P, wave (((a : ℝ) - b) / P * j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [sieve_wave_conj, ← sieve_wave_add, ← sieve_wave_add]
      congr 1
      ring
    _ = 0 := by rw [sieve_pure ha hb hne, mul_zero]

/-- Distinct frequencies modulo the grid size are orthogonal, even with phase offsets. -/
private theorem sieve_parseval {α : Type*} (T : Finset α) (P : ℕ)
    (u : α → ℕ) (v : α → ℝ) (hu : ∀ a ∈ T, u a < P) (hi : Set.InjOn u ↑T) :
    (∑ j ∈ range P, ‖∑ a ∈ T, wave (v a + (u a : ℝ) * j / P)‖ ^ 2) =
      (P : ℝ) * T.card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ T, (P : ℂ) := by
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm, sum_eq_single_of_mem a ha]
      · simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, wave,
          Complex.norm_exp_ofReal_mul_I]
        simp
      · intro b hb hba
        exact sieve_inner (hu a ha) (hu b hb) (fun e => hba (hi ha hb e).symm) _ _
    _ = _ := by simp [mul_comm]

/-- The first K characters have real part at least one half throughout the short band. -/
private theorem sieve_window {K R j : ℕ} (hK : 0 < K) (hR : 0 < R) (hj : j < R) :
    (K : ℝ) / 2 ≤ ‖∑ h ∈ range K, wave ((h : ℝ) * j / (8 * K * R))‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ = ∑ _h ∈ range K, (1 : ℝ) / 2 := by simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun h hh => ?_
      rw [wave, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      have hm : (h : ℝ) * j ≤ (K : ℝ) * R := by
        exact_mod_cast Nat.mul_le_mul (mem_range.mp hh).le hj.le
      have hx : (h : ℝ) * j / (8 * K * R) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hm]
      linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le, Real.pi_pos]

theorem band_energy (S : Finset ℕ) (K R n : ℕ) (hK : 0 < K) (hR : 0 < R) (hn : 0 < n)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + K ≤ y)
    (hbound : ∀ x ∈ S, n * x + K < 8 * K * R) :
    (∑ j ∈ range R, energy S (grid K R j) n) ≤ 32 * (R : ℝ) * S.card := by
  -- Expand the kernel into disjoint blocks of K frequencies, one for each x.
  let P := 8 * K * R
  let T := S ×ˢ range K
  let u : ℕ × ℕ → ℕ := fun a => n * a.1 + a.2
  let v : ℕ × ℕ → ℝ := fun a => (a.1 : ℝ) * n * R / P
  have hu : ∀ a ∈ T, u a < P := by
    rintro ⟨x, h⟩ ha
    obtain ⟨hx, hh⟩ := mem_product.mp ha
    exact (Nat.add_lt_add_left (mem_range.mp hh) (n * x)).trans (hbound x hx)
  have hi : Set.InjOn u ↑T := by
    rintro ⟨x, h⟩ ha ⟨y, i⟩ hb he
    obtain ⟨hx, hh⟩ := mem_product.mp ha
    obtain ⟨hy, hi⟩ := mem_product.mp hb
    have hh' : h < K := mem_range.mp hh
    have hi' : i < K := mem_range.mp hi
    change n * x + h = n * y + i at he
    have hk := Nat.le_mul_of_pos_left K hn
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · have hs := Nat.mul_le_mul_left n (hsep x hx y hy hlt)
        rw [Nat.mul_add] at hs
        omega
      · exact heq
      · have hs := Nat.mul_le_mul_left n (hsep y hy x hx hgt)
        rw [Nat.mul_add] at hs
        omega
    subst y
    exact Prod.ext rfl (Nat.add_left_cancel he)
  -- Only the original frequencies take the shift R in the sampling grid.
  have hpoint (j : ℕ) (hj : j ∈ range R) :
      ((K : ℝ) / 2) ^ 2 * energy S (grid K R j) n ≤
        ‖∑ a ∈ T, wave (v a + (u a : ℝ) * j / P)‖ ^ 2 := by
    have hprod : (∑ a ∈ T, wave (v a + (u a : ℝ) * j / P)) =
        (∑ x ∈ S, wave ((x : ℝ) * n * grid K R j)) *
          ∑ h ∈ range K, wave ((h : ℝ) * j / (8 * K * R)) := by
      rw [sum_mul_sum]
      dsimp [T, u, v, grid, P]
      rw [sum_product]
      refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
      rw [← sieve_wave_add]
      congr 1
      push_cast
      ring
    rw [hprod, norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (sieve_window hK hR (mem_range.mp hj)) 2)
      (sq_nonneg _)
  have hRP : R ≤ P := Nat.le_mul_of_pos_left R (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ((K : ℝ) / 2) ^ 2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range R, ‖∑ a ∈ T, wave (v a + (u a : ℝ) * j / P)‖ ^ 2 :=
      sum_le_sum hpoint
    _ ≤ ∑ j ∈ range P, ‖∑ a ∈ T, wave (v a + (u a : ℝ) * j / P)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono hRP) fun _ _ _ => sq_nonneg _
    _ = (P : ℝ) * T.card := sieve_parseval T P u v hu hi
    _ = _ := by simp [T, P]; ring

private def peak_D (a : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ range a, wave u ^ j

private def peak_row (S : Finset ℕ) (t : ℝ) (i : ℕ) : ℂ :=
  ∑ x ∈ S, wave ((x : ℝ) * (↑(i+1) : ℝ) * t)

private theorem peak_norm (u : ℝ) : ‖wave u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

-- Jordan's inequality at the nearest integer controls the geometric denominator.
private theorem peak_dist (u : ℝ) :
    4 * |u - ↑(round u)| ≤ ‖wave u - 1‖ := by
  have hcos : (wave u).re = Real.cos (2 * Real.pi * u) :=
    Complex.exp_ofReal_mul_I_re _
  have hnorm : ‖wave u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, peak_norm]
    simp only [map_one, mul_one, hcos]
    rw [mul_assoc 2 Real.pi u, Real.cos_two_mul', Real.cos_sq', mul_pow, sq_abs]
    ring
  have hsin : |Real.sin (Real.pi * |u - ↑(round u)|)| =
      |Real.sin (Real.pi * u)| := by
    calc
      _ = |Real.sin (Real.pi * (u - ↑(round u)))| := by
        rcases le_total 0 (u - ↑(round u)) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
      _ = _ := by
        rw [show Real.pi * (u - ↑(round u)) =
              Real.pi * u - ↑(round u) * Real.pi by ring,
            Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hp := Real.pi_pos
  have hj : 2 * |u - ↑(round u)| ≤ |Real.sin (Real.pi * u)| := by
    rw [← hsin]
    calc
      _ = 2 / Real.pi * (Real.pi * |u - ↑(round u)|) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
      _ ≤ Real.sin (Real.pi * |u - ↑(round u)|) := by
        apply Real.mul_le_sin (by positivity)
        linarith [mul_le_mul_of_nonneg_left (abs_sub_round u) hp.le]
      _ ≤ _ := le_abs_self _
  rw [hnorm]
  linarith

private theorem peak_far (a s x : ℕ) (t : ℝ) (hs : 0 < s)
    (hn : ¬ close s t x) :
    ‖peak_D a (t * x)‖ ≤ (s : ℝ) := by
  let u := t * (x : ℝ)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hd : 1 / (2 * (s : ℝ)) < |u - ↑(round u)| :=
    lt_of_not_ge (fun h => hn ⟨round u, h⟩)
  have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp hd
  have h2 : 2 ≤ (s : ℝ) * ‖wave u - 1‖ := by
    linarith [mul_le_mul_of_nonneg_left (peak_dist u) hs'.le]
  have hz : 0 < ‖wave u - 1‖ := by
    by_contra! h0
    linarith [mul_nonpos_of_nonneg_of_nonpos hs'.le h0]
  apply le_of_mul_le_mul_right _ hz
  refine le_trans ?_ h2
  change ‖peak_D a u‖ * ‖wave u - 1‖ ≤ 2
  rw [← norm_mul, peak_D, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by norm_num [norm_pow, peak_norm])

private theorem peak_upper (S : Finset ℕ) (a s : ℕ) (t : ℝ) (hs : 0 < s) :
    (∑ x ∈ S, ‖peak_D a (t * x)‖ ^ 2) ≤
      (a : ℝ)^2 * (S.filter (close s t)).card + (S.card : ℝ) * (s : ℝ)^2 := by
  calc
    _ ≤ ∑ x ∈ S, ((if close s t x then (a : ℝ)^2 else 0) + (s : ℝ)^2) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : close s t x
      · rw [ite_eq_left hx]
        have hD : ‖peak_D a (t * x)‖ ≤ (a : ℝ) := by
          unfold peak_D
          exact (norm_sum_le _ _).trans (by simp [norm_pow, peak_norm])
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hD).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · rw [ite_eq_right hx, zero_add]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (peak_far a s x t hs hx)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_comm _ ((a : ℝ)^2)]

private theorem peak_bound (S : Finset ℕ) (t : ℝ) (a : ℕ)
    (h : 16 * (a : ℝ) * (∑ i ∈ range a, energy S t (i+1)) ≤ (S.card : ℝ)^2) :
    (∑ i ∈ range a, ‖peak_row S t i‖) ≤ (S.card : ℝ) / 4 := by
  have hc := sum_mul_sq_le_sq_mul_sq (range a) (fun _ => (1 : ℝ))
    (fun i => ‖peak_row S t i‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  change 16 * (a : ℝ) * (∑ i ∈ range a, ‖peak_row S t i‖ ^ 2) ≤ (S.card : ℝ)^2 at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith

-- Adding one term by D (m+1) = wave * D m + 1 uses only positive frequencies.
private theorem peak_step (m x : ℕ) (t : ℝ) :
    ‖peak_D (m+1) (t * x)‖ ^ 2 =
      ‖peak_D m (t * x)‖ ^ 2 + 1 +
        2 * ∑ i ∈ range m, (wave ((x : ℝ) * (↑(i+1) : ℝ) * t)).re := by
  have hr : peak_D (m+1) (t * x) = wave (t * x) * peak_D m (t * x) + 1 := by
    rw [peak_D, sum_range_succ', peak_D, mul_sum, pow_zero]
    simp only [pow_succ']
  have he : wave (t * x) * peak_D m (t * x) =
      ∑ i ∈ range m, wave ((x : ℝ) * (↑(i+1) : ℝ) * t) := by
    rw [peak_D, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_succ', wave, wave, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hr, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, norm_mul,
      peak_norm, one_mul]
  simp only [map_one, mul_one, he, Complex.re_sum]

private theorem peak_growth (S : Finset ℕ) (m : ℕ) (t : ℝ) :
    (∑ x ∈ S, ‖peak_D (m+1) (t * x)‖ ^ 2) =
      (∑ x ∈ S, ‖peak_D m (t * x)‖ ^ 2) + (S.card : ℝ) +
        2 * ∑ i ∈ range m, (peak_row S t i).re := by
  simp only [peak_step, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    ← mul_sum, peak_row, Complex.re_sum]
  rw [sum_comm (s := S) (t := range m)]

-- The same Cauchy bound applies to every initial segment of the frequency sum.
private theorem peak_lower (S : Finset ℕ) (t : ℝ) (a : ℕ)
    (hb : (∑ i ∈ range a, ‖peak_row S t i‖) ≤ (S.card : ℝ) / 4)
    (m : ℕ) (hm : m ≤ a) :
    (m : ℝ) * (S.card : ℝ) / 2 ≤ ∑ x ∈ S, ‖peak_D m (t * x)‖ ^ 2 := by
  induction m with
  | zero => simp [peak_D]
  | succ m ih =>
    have hm' : m ≤ a := by omega
    have hs : (∑ i ∈ range m, ‖peak_row S t i‖) ≤ (S.card : ℝ) / 4 :=
      (sum_le_sum_of_subset_of_nonneg (range_mono hm') (fun i _ _ => norm_nonneg _)).trans hb
    have hr : -((S.card : ℝ) / 4) ≤ ∑ i ∈ range m, (peak_row S t i).re := by
      refine le_trans (neg_le_neg hs) ?_
      rw [← sum_neg_distrib]
      exact sum_le_sum fun i _ => (abs_le.mp (Complex.abs_re_le_norm _)).1
    rw [peak_growth, Nat.cast_succ]
    linarith [ih hm']

theorem plentiful (S : Finset ℕ) (s : ℕ) (t : ℝ) (hs : 0 < s)
    (h : 16 * (4 * (s : ℝ)^2) * (∑ i ∈ range (4 * s^2), energy S t (i+1)) ≤ (S.card : ℝ)^2) :
    S.card ≤ 16 * s^2 * (S.filter (close s t)).card := by
  let a := 4 * s^2
  have ha : (a : ℝ) = 4 * (s : ℝ)^2 := by simp [a]
  have hb := peak_bound S t a (by rw [ha]; exact h)
  have hl := peak_lower S t a hb a le_rfl
  have hu := peak_upper S a s t hs
  rw [ha] at hl hu
  have hc : (S.card : ℝ) ≤ 16 * (s : ℝ)^2 * (S.filter (close s t)).card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (s : ℝ)^2)
    linarith
  exact_mod_cast hc

end Gap963
end
