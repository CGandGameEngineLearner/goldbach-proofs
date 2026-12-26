import Conjectures.TriangleLogSaving.Dy14.UnmarkCauchy
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison

/-! Prime progression counts and the first two moments of the normalized marks.
We use ProgressionEstimate from KcTargetThm12Existence.InteriorWeighted and
the growth and endpoint lemmas from KcTargetThm12Existence.InteriorComparison,
based on zicanc, Apache-2.0. -/

namespace TriangleDensity
namespace Unmark

open Finset Filter KcSieveInterior
open scoped Classical
noncomputable section

private def lengthRatio (N : ℕ) : ℝ :=
  ((v0 eta N + 1 - u0 eta N : ℕ) : ℝ) / (N : ℝ)

private def apError (C : ℝ) (N : ℕ) : ℝ :=
  C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)

private def cap (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 100)

private def pairMass (e d : ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Aset e N bands, ∑ b ∈ Aset d N bands, density (Nat.lcm a b)

private theorem cap_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ cap N :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)

private theorem cap_sq_le {N : ℕ} (hN : 2 ≤ N) : cap N * cap N ≤ (N : ℝ) := by
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  unfold cap
  rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
  calc
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = _ := Real.rpow_one _

private theorem error_nonneg {C : ℝ} (hC : 0 < C) (N : ℕ) : 0 ≤ apError C N := by
  unfold apError
  positivity

set_option maxHeartbeats 600000 in
/-- Two powers of the cardinality bound still leave room for both logarithms. -/
private theorem small_error (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, cap N * cap N * apError C N ≤ t := by
  obtain ⟨N₀, h₀⟩ := compare_ev_log_le_rpow (1 / 8) (by norm_num) (C / t)
  obtain ⟨N₁, h₁⟩ := compare_ev_log_le_rpow (1 / 8) (by norm_num) 1
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁,
    eventually_ge_atTop 2] with N hN₀ hN₁ hN
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 := zero_lt_one.trans_le hx
  let y := (N : ℝ) ^ ((1 : ℝ) / 8)
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcap : 0 ≤ cap N := zero_le_one.trans (cap_ge_one hN)
  have hK : C * Real.log (N : ℝ) ≤ t * y := by
    have h := h₀ N hN₀
    rw [div_mul_eq_mul_div, div_le_iff₀ ht, mul_comm _ t] at h
    exact h
  have hL : Real.log (N : ℝ) ≤ y := by
    simpa only [one_mul] using h₁ N hN₁
  have hpow : cap N * cap N * Real.sqrt (N : ℝ) * y * y ≤ (N : ℝ) := by
    unfold cap y
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := Real.rpow_one _
  unfold apError
  rw [← mul_div_assoc, div_le_iff₀ hx0]
  calc
    _ = cap N * cap N * Real.sqrt (N : ℝ) * (C * Real.log (N : ℝ)) *
        Real.log (N : ℝ) := by ring
    _ ≤ cap N * cap N * Real.sqrt (N : ℝ) * (t * y) * y :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (by positivity)) hL
        (Real.log_natCast_nonneg _) (by positivity)
    _ = t * (cap N * cap N * Real.sqrt (N : ℝ) * y * y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow ht.le

private theorem upper_lt {N : ℕ} (hN : 2 ≤ N) : v0 eta N < N :=
  compare_v0_lt eta (by norm_num [eta]) (by norm_num [eta]) N (by omega)

private theorem endpoints (N : ℕ) : u0 eta N ≤ v0 eta N + 1 := by
  unfold u0
  rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
  have hv : (1 - eta) * (N : ℝ) < (v0 eta N : ℝ) + 1 := Nat.lt_floor_add_one _
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num [eta]) (Nat.cast_nonneg _)) hv.le

private theorem ratio_nonneg (N : ℕ) : 0 ≤ lengthRatio N := by
  unfold lengthRatio
  positivity

private theorem ratio_le_one {N : ℕ} (hN : 2 ≤ N) : lengthRatio N ≤ 1 := by
  have hx : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold lengthRatio
  apply (div_le_one hx).mpr
  exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.succ_le_of_lt (upper_lt hN)))

/-- A divisibility constraint on the reflected variable selects one progression. -/
private theorem count_hit {C : ℝ} (hap : ProgressionEstimate C)
    {N M : ℕ} (hN : 2 ≤ N) (hM : 0 < M) (hMN : M ≤ N) (hcop : M.Coprime N) :
    |mean N (hit M) - lengthRatio N * density M| ≤ apError C N := by
  have hvN := upper_lt hN
  have h := hap M N (u0 eta N) (v0 eta N) N hM hcop.symm
    (endpoints N) hvN.le hMN hN
  have hsum : (∑ v ∈ central N, primeLog v * hit M (N - v)) =
      ∑ q ∈ (Icc (u0 eta N) (v0 eta N)).filter
        (fun q => q.Prime ∧ Nat.mod q M = Nat.mod N M), Real.log (q : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun v hv => ?_
    have hv' : v ≤ N := (mem_Icc.mp hv).2.trans hvN.le
    have hiff : Nat.mod v M = Nat.mod N M ↔ M ∣ N - v := Nat.modEq_iff_dvd' hv'
    simp only [primeLog, hit, hiff]
    by_cases hp : v.Prime <;> by_cases hd : M ∣ N - v <;> simp [hp, hd]
  have hmain : lengthRatio N * density M =
      ((v0 eta N + 1 - u0 eta N : ℕ) : ℝ) / (M.totient : ℝ) / (N : ℝ) := by
    unfold lengthRatio density
    ring
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold mean
  rw [hsum, hmain, ← sub_div, abs_div, abs_of_nonneg hN0]
  exact div_le_div_of_nonneg_right h hN0

private theorem count_pair {C e d : ℝ} {N a b : ℕ} (hap : ProgressionEstimate C)
    (hN : 2 ≤ N) (A : AGood zeta e N bands) (D : AGood zeta d N bands)
    (ha : a ∈ Aset e N bands) (hb : b ∈ Aset d N bands) :
    |mean N (hit (Nat.lcm a b)) - lengthRatio N * density (Nat.lcm a b)| ≤
      apError C N := by
  have hdvd : Nat.lcm a b ∣ a * b :=
    Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
  have hcop : (a * b).Coprime N :=
    Nat.coprime_mul_iff_left.mpr ⟨A.cop a ha, D.cop b hb⟩
  have hprod : a * b ≤ N := by
    have hr : (a : ℝ) * (b : ℝ) ≤ (N : ℝ) :=
      (mul_le_mul (A.small a ha) (D.small b hb) (Nat.cast_nonneg _)
        (zero_le_one.trans (cap_ge_one hN))).trans (cap_sq_le hN)
    exact_mod_cast hr
  have hp := Nat.mul_pos (Aset_pos ha) (Aset_pos hb)
  exact count_hit hap hN (Nat.lcm_pos (Aset_pos ha) (Aset_pos hb))
    ((Nat.le_of_dvd hp hdvd).trans hprod) (Nat.Coprime.of_dvd_left hdvd hcop)

private theorem sum_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {E : ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ E) :
    |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| ≤ (s.card : ℝ) * E := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

private theorem div_error {a b c t : ℝ} (hc : 0 < c) (h : |a - b| ≤ t * c) :
    |a / c - b / c| ≤ t := by
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact h

private theorem first_error {C e : ℝ} {N : ℕ} (hC : 0 < C) (hap : ProgressionEstimate C)
    (hN : 2 ≤ N) (A : AGood zeta e N bands) :
    |(∑ a ∈ Aset e N bands, mean N (hit a)) - lengthRatio N * total e N| ≤
      cap N * cap N * apError C N := by
  have hc := cap_ge_one hN
  have hcard : ((Aset e N bands).card : ℝ) ≤ cap N * cap N :=
    A.card_le.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hc)
  rw [total, mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (error_nonneg hC N))
  exact sum_error _ _ _ fun a ha => count_hit hap hN (Aset_pos ha) (Aset_le ha) (A.cop a ha)

private theorem second_error {C e d : ℝ} {N : ℕ} (hC : 0 < C) (hap : ProgressionEstimate C)
    (hN : 2 ≤ N) (A : AGood zeta e N bands) (D : AGood zeta d N bands) :
    |(∑ a ∈ Aset e N bands, ∑ b ∈ Aset d N bands, mean N (hit (Nat.lcm a b))) -
      lengthRatio N * pairMass e d N| ≤ cap N * cap N * apError C N := by
  have hcard : ((Aset e N bands).card : ℝ) * ((Aset d N bands).card : ℝ) ≤ cap N * cap N :=
    mul_le_mul A.card_le D.card_le (Nat.cast_nonneg _) (zero_le_one.trans (cap_ge_one hN))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (error_nonneg hC N))
  rw [mul_assoc, pairMass, mul_sum]
  refine sum_error _ _ _ fun a ha => ?_
  rw [mul_sum]
  exact sum_error _ _ _ fun b hb => count_pair hap hN A D ha hb

/-- The same interval ratio occurs in the mass and the individual moments. -/
private structure Moments (N : ℕ) (t : ℝ) : Prop where
  large : 2 ≤ N
  mass : |mean N (fun _ => 1) - lengthRatio N| ≤ t
  single : ∀ e, AGood zeta e N bands → |mean N (weight e N) - lengthRatio N| ≤ t
  pairs : ∀ e d, AGood zeta e N bands → AGood zeta d N bands →
    |mean N (fun n => weight e N n * weight d N n) -
      lengthRatio N * pairMass e d N / (total e N * total d N)| ≤ t

set_option maxHeartbeats 600000 in
private theorem moments {C t : ℝ} (hC : 0 < C) (hap : ProgressionEstimate C) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Moments N t := by
  have hl := lower_pos
  let δ := min t (min (t * lower) (t * (lower * lower)))
  have hδ : 0 < δ := lt_min ht (lt_min (mul_pos ht hl) (mul_pos ht (mul_pos hl hl)))
  filter_upwards [small_error C hδ, eventually_ge_atTop 2] with N h hN
  simp only [δ, le_min_iff] at h
  refine ⟨hN, ?_, ?_, ?_⟩
  · have h1 := count_hit hap hN (show 0 < 1 by norm_num) (by omega) (Nat.coprime_one_left N)
    have hhit : hit 1 = fun _ => 1 := by funext n; simp [hit]
    rw [hhit, show density 1 = 1 by simp [density], mul_one] at h1
    have hc := cap_ge_one hN
    exact h1.trans ((le_mul_of_one_le_left (error_nonneg hC N)
      (one_le_mul_of_one_le_of_one_le hc hc)).trans h.1)
  · intro e A
    rw [mean_weight]
    have hu := div_error (total_pos A) ((first_error hC hap hN A).trans
      (h.2.1.trans (mul_le_mul_of_nonneg_left (total_lower A) ht.le)))
    rw [mul_div_cancel_right₀ _ (total_pos A).ne'] at hu
    exact hu
  · intro e d A D
    rw [mean_pair]
    have hden := mul_le_mul (total_lower A) (total_lower D) hl.le (total_pos A).le
    exact div_error (mul_pos (total_pos A) (total_pos D)) ((second_error hC hap hN A D).trans
      (h.2.2.trans (mul_le_mul_of_nonneg_left hden ht.le)))

private theorem diagonal {N : ℕ} {e B : ℝ} (H : Moments N 1)
    (A : AGood zeta e N bands) (hB : 0 < B) (hs : pairMass e e N ≤ B) :
    mean N (fun n => (weight e N n - 1) * (weight e N n - 1)) ≤
      B / (lower * lower) + 4 := by
  have hn : lengthRatio N * pairMass e e N ≤ B :=
    (mul_le_mul_of_nonneg_left hs (ratio_nonneg N)).trans
      (mul_le_of_le_one_left hB.le (ratio_le_one H.large))
  have hd := mul_le_mul (total_lower A) (total_lower A) lower_pos.le (total_pos A).le
  have hu : lengthRatio N * pairMass e e N / (total e N * total e N) ≤
      B / (lower * lower) :=
    (div_le_div_of_nonneg_right hn (mul_self_nonneg _)).trans
      (div_le_div_of_nonneg_left hB.le (mul_pos lower_pos lower_pos) hd)
  rw [mean_centered]
  linarith only [hu, (abs_le.mp (H.pairs e e A A)).2, (abs_le.mp (H.single e A)).1,
    (abs_le.mp H.mass).2, ratio_nonneg N]

private theorem off_diagonal {N : ℕ} {e d t : ℝ} (H : Moments N (t / 4))
    (A : AGood zeta e N bands) (D : AGood zeta d N bands)
    (hcop : ∀ a ∈ Aset e N bands, ∀ b ∈ Aset d N bands, a.Coprime b) :
    mean N (fun n => (weight e N n - 1) * (weight d N n - 1)) ≤ t := by
  have hp := H.pairs e d A D
  rw [pairMass, factor_pair hcop, mul_div_cancel_right₀ _ (mul_pos (total_pos A)
    (total_pos D)).ne'] at hp
  rw [mean_centered]
  linarith only [(abs_le.mp hp).2, (abs_le.mp (H.single e A)).1,
    (abs_le.mp (H.single d D)).1, (abs_le.mp H.mass).2]

/-- The only additional inputs needed are the two multiplier pair estimates. -/
theorem of_pairs {f : ℕ → ℕ → ℝ}
    (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    (hg : ∀ e : ℝ, 0 < e → e < 1 / 10 →
      ∀ᶠ N : ℕ in atTop, Dyadic N → AGood zeta e N bands)
    (hf : ∀ᶠ N : ℕ in atTop, Dyadic N → ∀ n : ℕ, |f N n| ≤ 1)
    (hm : MarkedSmall f)
    (hsame : ∃ B : ℝ, 0 < B ∧ ∀ (e : ℝ) (N : ℕ), 0 < lg N → AGood zeta e N bands →
      (∑ a ∈ Aset e N bands, ∑ b ∈ Aset e N bands, density (Nat.lcm a b)) ≤ B)
    (hdiff : ∀ {e d : ℝ}, 0 < e → e < 1 / 10 → 0 < d → d < 1 / 10 → e ≠ d →
      ∀ᶠ N : ℕ in atTop, ∀ a ∈ Aset e N bands, ∀ b ∈ Aset d N bands, a.Coprime b) :
    SmallMean f := by
  obtain ⟨C, hC, hp⟩ := hap
  obtain ⟨B, hB, hs⟩ := hsame
  have hl := lower_pos
  have h1 := moments hC hp zero_lt_one
  refine remove_family (B := B / (lower * lower) + 4) weight (by positivity)
    ?_ hf (weight_small hg hm) ?_ ?_
  · filter_upwards [h1] with N H
    linarith only [ratio_le_one H.large, (abs_le.mp H.mass).2]
  · intro e he he'
    filter_upwards [h1, hg e he he'] with N H hA
    intro hdy
    have hlog : 0 < lg N := Real.log_pos (by exact_mod_cast (show 1 < N from H.large))
    exact diagonal H (hA hdy) hB (hs e N hlog (hA hdy))
  · intro e d he he' hd hd' hne t ht
    filter_upwards [moments hC hp (show 0 < t / 4 by positivity), hg e he he',
      hg d hd hd', hdiff he he' hd hd' hne] with N H hA hD hcop
    intro hdy
    exact off_diagonal H (hA hdy) (hD hdy) hcop

end
end Unmark
end TriangleDensity
