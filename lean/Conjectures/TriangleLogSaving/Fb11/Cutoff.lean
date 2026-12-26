import Conjectures.TriangleLogSaving.Fb11.Physical
import Conjectures.TriangleLogSaving.Fb13.Harmonic

noncomputable section
namespace FB11
open Finset Filter
open Real (log)
open scoped Classical

private lemma co_prime_count :
    ∀ᶠ u : ℝ in atTop, ((smallPrimes u).card:ℝ) ≤ 4*u/log u := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop (1:ℝ)] with u hc hu
  have hs : smallPrimes u ⊆ Nat.primesLE ⌊u⌋₊ := by
    intro p hp
    obtain ⟨hm,hpr⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hm).2,hpr⟩
  have hcard := card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  refine (Nat.cast_le.mpr hcard).trans (hc.trans ?_)
  apply div_le_div_of_nonneg_right _ (Real.log_pos hu).le
  apply mul_le_mul_of_nonneg_right _ (zero_lt_one.trans hu).le
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

private lemma co_box_le {Y x : ℕ} (hx : x ∈ box Y) : x ≤ Y :=
  (mem_Ioc.mp hx).2.trans (Nat.div_le_self _ _)

theorem prime_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ Y : ℕ in atTop,
    (((box Y).filter Nat.Prime).card:ℝ) ≤ C * Y / L Y := by
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually co_prime_count] with Y hu
  have hs : (box Y).filter Nat.Prime ⊆ smallPrimes Y := by
    intro p hp
    obtain ⟨hm,hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos, by rw [Nat.floor_natCast]; exact co_box_le hm⟩,hpr⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans hu

private lemma co_factor (a : ℝ) (ha : 1/3 ≤ a) :
    ∀ᶠ Y : ℕ in atTop, ((smallPrimes (4*(Y:ℝ)^a)).card:ℝ) ≤
      48 * (Y:ℝ)^a / L Y := by
  have ht : Tendsto (fun Y : ℕ => 4*(Y:ℝ)^a) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < a)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ) < 4)
  filter_upwards [ht.eventually co_prime_count, eventually_gt_atTop 1] with Y hc hY
  have h1 : 1 < (Y:ℝ) := by exact_mod_cast hY
  have hY0 := zero_lt_one.trans h1
  have hL := Real.log_pos h1
  have hlog : log Y / 3 ≤ log (4*(Y:ℝ)^a) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hY0]
    linarith only [mul_le_mul_of_nonneg_right ha hL.le,
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  refine hc.trans (le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog) ?_)
  unfold L
  exact le_of_eq (by ring)

private lemma co_thin (a : ℝ) (ha : 1/3 ≤ a) (hb : a ≤ 2/3) :
    ∀ᶠ Y : ℕ in atTop, ((thin Y a).card:ℝ) ≤ 2304 * Y / (L Y)^2 := by
  filter_upwards [co_factor a ha, co_factor (1-a) (by linarith),
    eventually_gt_atTop 1] with Y h₁ h₂ hY
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hL : 0 < L Y := Real.log_pos (by exact_mod_cast hY)
  unfold thin
  refine le_trans (Nat.cast_le.mpr card_image_le) ?_
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [div_mul_div_comm, mul_mul_mul_comm, ← Real.rpow_add hY0,
    show a + (1-a) = 1 by ring, Real.rpow_one, ← sq (L Y)]
  norm_num

theorem thin_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ Y : ℕ in atTop,
    ((bad Y).card:ℝ) ≤ C * Y / (L Y)^2 := by
  refine ⟨6912, by norm_num, ?_⟩
  filter_upwards [co_thin (1/3) le_rfl (by norm_num),
    co_thin (2/5) (by norm_num) (by norm_num),
    co_thin (1/2) (by norm_num) (by norm_num)] with Y h₁ h₂ h₃
  have hu : (bad Y).card ≤
      (thin Y (1/3)).card + (thin Y (2/5)).card + (thin Y (1/2)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hh : ((bad Y).card:ℝ) ≤
      ((thin Y (1/3)).card:ℝ) + (thin Y (2/5)).card + (thin Y (1/2)).card := by
    exact_mod_cast hu
  exact (hh.trans (add_le_add (add_le_add h₁ h₂) h₃)).trans_eq (by ring)


private lemma co_band_le {b : ℝ} (hb : exponent b) {Y p : ℕ}
    (hY : 1 ≤ (Y:ℝ)) (hp : p ∈ band Y b) :
    (p:ℝ) ≤ (Y:ℝ)^(1/2:ℝ) := by
  have h : b ≤ 1/2 := by rcases hb with rfl|rfl <;> norm_num
  exact ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
    (Real.rpow_le_rpow_of_exponent_le hY h)

private lemma co_band_sum (b : ℝ) (hb : exponent b) :
    ∀ᶠ Y : ℕ in atTop, (∑ p ∈ band Y b, 1/(p:ℝ)) ≤ 3 := by
  have hp := FB.prime_harmonic
  unfold FB.Harmonic at hp
  obtain ⟨K,hK⟩ := eventually_atTop.mp hp
  have ht : Tendsto (fun Y : ℕ => (Y:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop (K:ℝ)),
    hl.eventually (eventually_ge_atTop 3)] with Y hY hk hL
  let N := ⌊(Y:ℝ)^(1/3:ℝ)⌋₊ + 1
  have hy : 1 < (Y:ℝ) := by exact_mod_cast hY
  have hy0 := zero_lt_one.trans hy
  have hn0 : 0 < (N:ℝ) := by unfold N; positivity
  have hn : (Y:ℝ)^(1/3:ℝ) ≤ N := by
    unfold N
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have hkn : K ≤ N := Nat.cast_le.mp (hk.trans hn)
  have hny : N ≤ Y := by
    change ⌊(Y:ℝ)^(1/3:ℝ)⌋₊ < Y
    rw [Nat.floor_lt (by positivity)]
    exact (Real.rpow_lt_rpow_of_exponent_lt hy (by norm_num : (1/3:ℝ) < 1)).trans_eq
      (Real.rpow_one _)
  have hg := Real.log_le_log (show 0 < (Y:ℝ)^(1/3:ℝ) by positivity) hn
  rw [Real.log_rpow hy0] at hg
  have hn1 : 1 ≤ log N := by linarith only [hL,hg]
  have hn2 := zero_lt_one.trans_le hn1
  have hyn : Y ≤ N^6 := by
    suffices (Y:ℝ) ≤ (N:ℝ)^6 by exact_mod_cast this
    rw [← Real.log_le_log_iff hy0 (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [hg, hn1]
  have hs : band Y b ⊆ (Icc N Y).filter Nat.Prime := by
    intro p hp'
    have h1 := (mem_filter.mp hp').1
    have h2 := co_band_le hb hy.le hp'
    have h3 := Real.rpow_le_rpow_of_exponent_le hy.le (show (1/2:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h3
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ioc.mp h1).1,
      Nat.cast_le.mp (h2.trans h3)⟩, (mem_filter.mp hp').2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans ?_
  have hd : log Y / log N ≤ 3 := (div_le_iff₀ hn2).mpr (by linarith only [hg])
  have hdiff := Real.log_le_sub_one_of_pos (div_pos (Real.log_pos hy) hn2)
  rw [Real.log_div (Real.log_pos hy).ne' hn2.ne'] at hdiff
  have herr := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hn1 (n := 2)))
  have hest := (abs_le.mp (hK N hkn Y hny hyn)).2
  linarith only [hest, herr,hdiff,hd]

private lemma co_count_multiples {Y p : ℕ} (hp : 0 < p) :
    (∑ x ∈ box Y, if p ∣ x ∧ (x/p).Prime then (1:ℝ) else 0) ≤
      ((smallPrimes ((Y:ℝ)/p)).card:ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun x => x/p) ?_ ?_)
  · intro x hx
    obtain ⟨hm, hd, hpr⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos, ?_⟩,hpr⟩
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_cancel hd).le.trans (co_box_le hm)
  · intro x hx y hy he
    have hx' := Nat.mul_div_cancel' (mem_filter.mp hx).2.1
    have hy' := Nat.mul_div_cancel' (mem_filter.mp hy).2.1
    exact hx'.symm.trans ((congrArg (p * ·) he).trans hy')

private lemma co_weight (b : ℝ) (hb : exponent b) :
    ∀ᶠ Y : ℕ in atTop, ∀ p ∈ band Y b,
      (∑ x ∈ box Y, if p ∣ x ∧ (x/p).Prime then (1:ℝ) else 0)
        ≤ 8 * Y / L Y * (1 / (p:ℝ)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp co_prime_count
  have ht : Tendsto (fun Y : ℕ => (Y:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop K)]
    with Y hY hk p hp
  have hy : 1 < (Y:ℝ) := by exact_mod_cast hY
  have hy0 := zero_lt_one.trans hy
  have hL : 0 < L Y := Real.log_pos hy
  have hp' := (mem_filter.mp hp).2.pos
  have h1 : (Y:ℝ)^(1/2:ℝ) ≤ (Y:ℝ)/p := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (co_band_le hb hy.le hp) (by positivity)).trans
    rw [← Real.rpow_add hy0, show (1/2:ℝ)+1/2 = 1 by norm_num, Real.rpow_one]
  have h2 : L Y / 2 ≤ log ((Y:ℝ)/p) := by
    have h := Real.log_le_log (by positivity) h1
    rw [Real.log_rpow hy0] at h
    unfold L
    linarith only [h]
  refine ((co_count_multiples hp').trans (hK _ (hk.trans h1))).trans ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2) ?_
  exact le_of_eq (by ring)

theorem semi_bound (b : ℝ) (hb : exponent b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ Y : ℕ in atTop, (∑ x ∈ box Y, semi Y b x) ≤ C * Y / L Y := by
  refine ⟨24, by norm_num, ?_⟩
  filter_upwards [co_band_sum b hb, co_weight b hb, eventually_gt_atTop 1] with Y hs hw hY
  have hL : 0 < L Y := Real.log_pos (by exact_mod_cast hY)
  unfold semi
  rw [sum_comm]
  refine (sum_le_sum hw).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end FB11
end
