import Conjectures.TriangleLogSaving.Bn03.Select

/-! Bound the variation on a block X/4 < n ≤ X. All estimates use
only the strip up to height 9X/10. -/
noncomputable section
namespace WindowBN
open VariationBI

def band (X : ℕ) := Finset.Ioc (X/4) X

lemma band_sub (X : ℕ) : band X ⊆ Finset.Icc 1 X := by
  intro n hn
  obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hn
  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩

private lemma band_card (X : ℕ) : ((band X).card : ℝ) ≤ X := by
  have h := Finset.card_le_card (band_sub X)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

private lemma scale_wave (D : ℂ → ℂ) (σ : ℝ) {n : ℕ} (hn : 1 ≤ n) (l r : ℕ → ℝ) :
    ‖∫ t in l n..r n, D (vert σ t) * (n : ℂ) ^ (vert σ t)‖ =
      (n:ℝ)^σ * ‖raw (fun t => D (vert σ t)) l r n‖ := by
  have he : (∫ t in l n..r n, D (vert σ t) * (n : ℂ) ^ (vert σ t)) =
      (((n:ℝ)^σ : ℝ) : ℂ) * raw (fun t => D (vert σ t)) l r n := by
    rw [raw, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [cpow_vert_at n hn, mul_left_comm]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

private lemma scaled_sq {X n : ℕ} (hn : n ∈ band X) {C σ M : ℝ}
    (hC : 0 < C) (hs : 0 < σ) (D : ℂ → ℂ) (P : ℕ → Bool) (l r : ℕ → ℝ)
    (hh : (n:ℝ) * |delta P n| ≤ C *
      (‖∫ t in l n..r n, D (vert σ t) * (n : ℂ) ^ (vert σ t)‖ + M)) :
    (X:ℝ)^2 * delta P n ^ 2 ≤
      2*(4*C)^2 * (((X:ℝ)^σ)^2 * ‖raw (fun t => D (vert σ t)) l r n‖^2 + M^2) := by
  have hh' := Finset.mem_Ioc.mp hn
  obtain ⟨hn1,hnX⟩ := Finset.mem_Icc.mp (band_sub X hn)
  rw [scale_wave D σ hn1 l r] at hh
  have hXn : (X:ℝ) ≤ 4*n := by exact_mod_cast (show X ≤ 4*n by omega)
  let z := ‖raw (fun t => D (vert σ t)) l r n‖
  have h1 : (X:ℝ) * |delta P n| ≤ 4*C * ((X:ℝ)^σ * z + M) := by
    have he : (n:ℝ)^σ ≤ (X:ℝ)^σ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnX) hs.le
    have he' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (show 0 ≤ z from norm_nonneg _)) hC.le
    have hx := mul_le_mul_of_nonneg_right hXn (abs_nonneg (delta P n))
    unfold z at *
    linarith only [hx, he', hh]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, sq_abs, mul_pow] at h2
  refine h2.trans ?_
  rw [mul_assoc 2, mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold z
  nlinarith only [sq_nonneg ((X:ℝ)^σ * ‖raw (fun t => D (vert σ t)) l r n‖ - M)]

private lemma band_energy {X : ℕ} (hx : 0 < X) {C σ M : ℝ}
    (hC : 0 < C) (hs : 0 < σ) {D : ℂ → ℂ} {P : ℕ → Bool}
    (hf : ContinuousOn (fun t => D (vert σ t)) (closedWindow X))
    (hf' : ∀ t ∈ closedWindow X, ‖D (vert σ t)‖ ≤ M)
    (hw : ∀ n ∈ band X, Witness D σ M C P n) :
    (∑ n ∈ band X, delta P n ^ 2) ≤ 34*(4*C)^2 * ((X:ℝ)^σ)^2 * height X * M^2 := by
  unfold Witness at hw
  choose! l r h using hw
  have hl : ∀ n ∈ band X, allowed l r n :=
    fun n hn => ⟨(h n hn).1, (h n hn).2.1, (h n hn).2.2.1⟩
  let f (t : ℝ) := D (vert σ t)
  have he := mean_window hx hf hf' (band_sub X) hl
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hy : 1 ≤ ((X:ℝ)^σ)^2 := one_le_pow₀ (Real.one_le_rpow hx1 hs.le)
  have hh := height_ge_one (Nat.cast_nonneg (α := ℝ) X)
  have hc : ((band X).card:ℝ) ≤ ((X:ℝ)^σ)^2 * (X:ℝ)^2 * height X := by
    refine (band_card X).trans ?_
    have h2 : (X:ℝ) ≤ (X:ℝ)^2 := by nlinarith
    exact (h2.trans (le_mul_of_one_le_left (sq_nonneg _) hy)).trans
      (le_mul_of_one_le_right (by positivity) hh)
  apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)^2 by positivity)
  calc
    _ ≤ ∑ n ∈ band X, 2*(4*C)^2 * (((X:ℝ)^σ)^2 * ‖raw f l r n‖^2 + M^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn => scaled_sq hn hC hs D P l r (h n hn).2.2.2
    _ = 2*(4*C)^2 * (((X:ℝ)^σ)^2 * (∑ n ∈ band X, ‖raw f l r n‖^2) +
        ((band X).card:ℝ)*M^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2*(4*C)^2 * (((X:ℝ)^σ)^2 * (16 * (X:ℝ)^2 * height X * M^2) +
        (((X:ℝ)^σ)^2 * (X:ℝ)^2 * height X) * M^2) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) (by positivity)
    _ = _ := by ring

theorem band_variation {X : ℕ} (hx : 0 < X) {C σ M : ℝ}
    (hC : 0 < C) (hs : 0 < σ) (hs' : σ ≤ 4) {D : ℂ → ℂ} {P : ℕ → Bool}
    (hd : StripData P D σ M X)
    (hw : ∀ n ∈ band X, Witness D σ M C P n) :
    (∑ n ∈ band X, |delta P n|) ≤
      (34*(4*C)^2 / Real.log 2) * ((X:ℝ)^σ)^2 * height X * M^2 := by
  have hi (t : ℝ) (ht : t ∈ closedWindow X) : |(vert σ t).im| ≤ 9/10*(X:ℝ) := by
    rw [vert_im, abs_le]
    exact ⟨by rw [← neg_mul]; exact ht.1, ht.2⟩
  have hf : ContinuousOn (fun t => D (vert σ t)) (closedWindow X) := by
    intro t ht
    have h := (hd.1 (vert σ t) (by simp) (by simpa) (hi t ht)).1
    exact (h.continuousAt.comp (f := vert σ) (by unfold vert; fun_prop)).continuousWithinAt
  have hf' (t : ℝ) (ht : t ∈ closedWindow X) : ‖D (vert σ t)‖ ≤ M :=
    (hd.1 (vert σ t) (by simp) (by simpa) (hi t ht)).2
  have h := band_energy hx hC hs hf hf' hw
  have hlo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_of_mul_le_mul_left _ hlo
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun n _ => gapBI P n).trans (h.trans ?_)
  exact le_of_eq (by field_simp)

end WindowBN
end
