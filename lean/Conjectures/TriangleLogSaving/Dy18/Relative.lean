import Conjectures.TriangleLogSaving.Dy18.SparseTransfer

/-! Remove the finite average of marks after summing the conditional
    estimate over the triples. All error terms retain the factor G. -/

namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior
noncomputable section
variable {N k : ℕ} {t : ℝ}

theorem sum_removal
    (hfar : ∀ z ∈ triples N, Far N (modulus z))
    (hG : (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N)
    (h : ∀ d : ℕ, Far N d →
      |mean N (fun n => (averageMark k N n - 1) * Unmark.hit d n)| ≤ t / (d : ℝ)) :
    |mean N (fun n => (averageMark k N n - 1) * hits N n)| ≤ t * G N := by
  let F (z : ℕ × ℕ × ℕ) (n : ℕ) := (averageMark k N n - 1) * Unmark.hit (modulus z) n
  have heq : (fun n => (averageMark k N n - 1) * hits N n) =
      (fun n => ∑ z ∈ triples N, F z n) := by
    funext n
    rw [hits, mul_sum]
  rw [heq, mean_finset (triples N) F, ← hG, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  rw [mul_one_div]
  exact h _ (hfar z hz)

theorem one_far (hN : Dyadic N) : Far N 1 := by
  refine ⟨le_rfl, ?_, fun p hp hd => (hp.not_dvd_one hd).elim⟩
  rw [Nat.cast_one]
  exact Real.one_le_rpow hN.one_le (by norm_num)

theorem mean_loss
    (hN : Dyadic N) (hpos : 0 < G N)
    (hfar : ∀ z ∈ triples N, Far N (modulus z))
    (hG : (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N)
    (h : ∀ d : ℕ, Far N d →
      |mean N (fun n => (averageMark k N n - 1) * Unmark.hit d n)| ≤ t / (d : ℝ))
    (hm : |mean N (fun n => averageMark k N n * (hits N n - G N))| ≤ t * G N) :
    |mean N (hits N) - G N * density N| ≤ 3 * t * G N := by
  have hsum := sum_removal hfar hG h
  have h1 : |mean N (fun n => averageMark k N n - 1)| ≤ t := by
    simpa only [Unmark.hit, one_dvd, ite_true, mul_one, Nat.cast_one, div_one]
      using h 1 (one_far hN)
  have h2 : |mean N (fun n => G N * (averageMark k N n - 1))| ≤ G N * t := by
    rw [mean_mul, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left h1 hpos.le
  have heq : (fun n => averageMark k N n * (hits N n - G N)) =
      fun n => (averageMark k N n - 1) * hits N n -
        G N * (averageMark k N n - 1) + (hits N n - G N) := by
    funext n
    ring
  rw [heq, mean_add, mean_sub, mean_sub, mean_const] at hm
  rw [abs_le] at hsum h2 hm ⊢
  constructor <;> linarith only [hsum.1, hsum.2, h2.1, h2.2, hm.1, hm.2]

theorem relative_mean (hII : BilinearInput) (hShape : Shape) (hG : DensityInput)
    (hr : Removal) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (hits N) - G N * density N| ≤ 3 * t * G N := by
  obtain ⟨k, hk, hK⟩ := hr t ht
  have hm := average_relative hII hShape hG hk ht
  obtain ⟨_,_, hG'⟩ := hG
  filter_upwards [hShape, hK, hm, hG' t ht] with N hD hr' hm' hG''
  intro hd
  obtain ⟨hfar,_,_,he,_⟩ := hD hd
  exact mean_loss hd (hG'' hd).1 hfar he (hr' hd) (hm' hd)

theorem width_eq (hN : Dyadic N) : width N = 1 / 4 + 1 / (N : ℝ) := by
  rw [width, central_eq hN, ResidueTable.window_card hN.eight, Nat.cast_add, Nat.cast_one]
  have he : ((N / 4 : ℕ) : ℝ) * 4 = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_trans (by decide : 4 ∣ 8) hN.eight)
  have hn := hN.pos
  field_simp
  linarith

theorem density_quarter (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → |density N - 1 / 4| ≤ t := by
  obtain ⟨C,hC,h⟩ := hap
  have h1 := scale_budget (show (1 / 2 : ℝ) < 1 by norm_num) 2 hC (half_pos ht)
  have h2 := scale_budget (show (0 : ℝ) < 1 by norm_num) 0 (show (0 : ℝ) < 1 by norm_num)
    (half_pos ht)
  filter_upwards [h1, h2] with N he hN
  intro hd
  rw [Real.rpow_one] at he
  rw [Real.rpow_zero, Real.rpow_one, pow_zero, one_mul, mul_one] at hN
  have hsmall : apError C N ≤ t / 2 := by
    rw [apError, div_le_iff₀ hd.pos, Real.sqrt_eq_rpow]
    exact he
  have hw : |width N - 1 / 4| ≤ t / 2 := by
    rw [width_eq hd, add_sub_cancel_left, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N),
      div_le_iff₀ hd.pos]
    exact hN
  exact (abs_sub_le _ (width N) _).trans ((add_le_add ((density_estimate h hd).trans hsmall) hw).trans_eq
    (add_halves t))

theorem relative_finish {x y g h ρ : ℝ} (hx : 0 < x) (ht : 0 < t) (hg : 0 < g)
    (hgh : g ≤ h) (hh : h ≤ (1 + t) * g) (hρ : |ρ - 1 / 4| ≤ t)
    (hy : |y - g * ρ| ≤ 3 * t * g) :
    |x * y - x / 4 * h| ≤ 20 * t * (x / 4 * h) := by
  have hdiff : |g * ρ - g * (1 / 4)| ≤ g * t := by
    rw [← mul_sub, abs_mul, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left hρ hg.le
  have htgh := mul_le_mul_of_nonneg_left hgh ht.le
  have h0 : 0 ≤ t * g := mul_nonneg ht.le hg.le
  have hy' : |y - h / 4| ≤ 20 * t * (h / 4) := by
    rw [abs_le] at hy hdiff ⊢
    constructor <;> linarith only [hgh,hh,hdiff.1,hdiff.2,hy.1,hy.2,htgh,h0]
  rw [show x * y - x / 4 * h = x * (y - h / 4) by ring, abs_mul, abs_of_pos hx]
  exact (mul_le_mul_of_nonneg_left hy' hx.le).trans_eq (by ring)

theorem triple_average (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hII : BilinearInput) (hShape : Shape) (hG : DensityInput) (hr : Removal)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let N := 2 ^ k
      0 < H N ∧ |tripleSum N - ((N : ℝ) / 4) * H N| ≤ ε * (((N : ℝ) / 4) * H N) := by
  let t := ε / 20
  have ht : 0 < t := by unfold t; positivity
  have hm := relative_mean hII hShape hG hr ht
  obtain ⟨_, _, hden⟩ := hG
  have h : ∀ᶠ N : ℕ in atTop, Dyadic N →
      0 < H N ∧ |tripleSum N - ((N : ℝ) / 4) * H N| ≤ ε * (((N : ℝ) / 4) * H N) := by
    filter_upwards [hm, hden t ht, hShape, density_quarter hap ht] with N hmN hG' hs hρ
    intro hd
    obtain ⟨hg,_,hgh,hh,_⟩ := hG' hd
    have hres := relative_finish hd.pos ht hg hgh hh (hρ hd) (hmN hd)
    rw [show 20 * t = ε by unfold t; ring] at hres
    rw [(hs hd).2.2.2.2]
    exact ⟨hg.trans_le hgh, hres⟩
  obtain ⟨K, _, hK⟩ := dyadic_eventually h
  exact ⟨max 34 K, le_max_left _ _, fun k hk => hK k ((le_max_right _ _).trans hk)⟩

end
end TriangleDensity.Thin
