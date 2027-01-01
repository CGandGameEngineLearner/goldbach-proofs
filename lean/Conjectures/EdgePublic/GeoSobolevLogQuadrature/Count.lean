import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Chart

noncomputable section
namespace GSQ
open GeoLogCrit CapScale Finset

variable {n : ℕ}

lemma w4_ball {t : ℝ} (ht : 0 < t) (x y : S 2) (hd : dist x y ≤ t) :
    1 / 16 ≤ W 4 t x y := by
  have h : bracket (dist x y / t) ≤ 2 := by
    have hp : 0 ≤ dist x y / t := div_nonneg dist_nonneg ht.le
    have hq := (div_le_one ht).mpr hd
    unfold bracket
    nlinarith
  calc
    1 / 16 = (2 : ℝ) ^ (-(4:ℝ)) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (bracket_pos _) h (by norm_num)

lemma count_disk (x : Fin n → S 2) (a : S 2) {t : ℝ} (ht : 0 < t) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, dist (x i) a ≤ t) :
    (s.card : ℝ) ≤ 16 * disk (particles x) 4 t a := by
  rw [disk, particlesInt]
  have h := calc
    (s.card : ℝ) * (1 / 16) = ∑ _i ∈ s, (1 / 16 : ℝ) := by simp
    _ ≤ ∑ i ∈ s, W 4 t (x i) a := sum_le_sum fun i hi => w4_ball ht _ _ (hs i hi)
    _ ≤ ∑ i, W 4 t (x i) a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => (Wpos _ _ _ _).le)
  linarith

theorem cap_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → S 2, Opt 0 x →
      ∀ a : S 2, ∀ r : ℝ, 1 ≤ r → ∀ s : Finset (Fin n),
      (∀ i ∈ s, dist (x i) a * Real.sqrt n ≤ r) → (s.card : ℝ) ≤ C * r^2 := by
  obtain ⟨K, hk, hK⟩ := GCV.disk_bound_four
  have hm := moment_pos (d := 2) le_rfl 4
  refine ⟨1 + 16 * (K + moment 2 4), by positivity, ?_⟩
  intro n hn x ho a r hr s hs
  let R := Real.sqrt n
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  have hR2 : R^2 = n := Real.sq_sqrt hp.le
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ht := div_pos hr0 hR
  by_cases h : r/R ≤ 2
  · have he := hK n hn x ho a (r/R) (by change 1 ≤ R * _; rwa [mul_div_cancel₀ _ hR.ne']) h
    change |disk _ _ _ _ - _| ≤ K * (R * (r/R)) ^ _ at he
    rw [mul_div_cancel₀ _ hR.ne'] at he
    have h1 := count_disk x a ht s (fun i hi => (le_div_iff₀ hR).mpr (hs i hi))
    have h2 : (n:ℝ) * w0 2 4 (r/R) ≤ moment 2 4 * r^2 := by
      have hub : w0 2 4 (r/R) ≤ moment 2 4 * (r/R)^2 :=
        Wupper le_rfl (by norm_num) ht (e0 2)
      refine (mul_le_mul_of_nonneg_left hub hp.le).trans_eq ?_
      rw [← hR2]
      field_simp
    have h3 : r^((1:ℝ)/4) ≤ r^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    nlinarith only [sq_nonneg r, h1, h2, (le_abs_self _).trans he, mul_le_mul_of_nonneg_left h3 hk.le]
  · have h1 : (s.card : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le s
    have h2 : 2*R < r := (lt_div_iff₀ hR).mp (lt_of_not_ge h)
    have h3 : R^2 ≤ r^2 := pow_le_pow_left₀ hR.le (by linarith) _
    nlinarith [mul_nonneg (add_pos hk hm).le (sq_nonneg r)]

end GSQ
