import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.TriangleLogSaving.Dy14.PrimeRemoval

/-! On dyadic scales, the central interval is invariant under reflection.
    The linear functional below uses the complementary prime as its variable. -/

namespace TriangleDensity
open Finset KcSieveInterior
noncomputable section

variable {N n k : ℕ}

theorem Dyadic.eight (hN : Dyadic N) : 8 ∣ N := by
  obtain ⟨k, hk, rfl⟩ := hN
  exact ResidueTable.dyadic_eight (by omega)

theorem Dyadic.large (hN : Dyadic N) : 4096 ≤ N := by
  obtain ⟨k, hk, rfl⟩ := hN
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk

theorem Dyadic.even_scale (hN : Dyadic N) : Even N :=
  even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) hN.eight)

theorem Dyadic.log_pos (hN : Dyadic N) : 0 < lg N := by
  have h := hN.large
  exact Real.log_pos (by exact_mod_cast (show 1 < N by omega))

theorem Dyadic.pos (hN : Dyadic N) : (0 : ℝ) < (N : ℝ) := by
  have h := hN.large
  exact_mod_cast (show 0 < N by omega)

theorem Dyadic.endpoints (hN : Dyadic N) :
    u0 eta N = 3 * N / 8 ∧ v0 eta N = 5 * N / 8 := by
  obtain ⟨x, rfl⟩ := hN.eight
  have ha : 3 * (8 * x) / 8 = 3 * x := by omega
  have hb : 5 * (8 * x) / 8 = 5 * x := by omega
  have ha' : eta * ((8 * x : ℕ) : ℝ) = ((3 * x : ℕ) : ℝ) := by
    unfold eta
    push_cast
    ring
  have hb' : (1 - eta) * ((8 * x : ℕ) : ℝ) = ((5 * x : ℕ) : ℝ) := by
    unfold eta
    push_cast
    ring
  rw [u0, v0, ha', hb', Nat.ceil_natCast, Nat.floor_natCast, ha, hb]
  exact ⟨rfl, rfl⟩

theorem central_eq (hN : Dyadic N) : central N = ResidueTable.window N := by
  rw [central, hN.endpoints.1, hN.endpoints.2]
  rfl

theorem central_reflect (hN : Dyadic N) (hn : n ∈ central N) : N - n ∈ central N := by
  rw [central_eq hN] at hn ⊢
  exact ResidueTable.reflect_mem_window hN.eight hn

theorem central_range (hN : Dyadic N) (hn : n ∈ central N) : 1 ≤ n ∧ n < N := by
  rw [central_eq hN, ResidueTable.mem_window] at hn
  have h := hN.large
  omega

theorem central_lower (hn : n ∈ central N) : eta * (N : ℝ) ≤ (n : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Icc.mp hn).1)

theorem mirror_sum (hN : Dyadic N) (f : ℕ → ℝ) :
    ∑ m ∈ central N, f (N - m) = ∑ v ∈ central N, f v := by
  refine sum_bij' (fun m _ => N - m) (fun v _ => N - v)
    (fun _ hm => central_reflect hN hm) (fun _ hv => central_reflect hN hv) ?_ ?_
    (fun _ _ => rfl)
  · exact fun _ hm => Nat.sub_sub_self (central_range hN hm).2.le
  · exact fun _ hv => Nat.sub_sub_self (central_range hN hv).2.le

theorem primeLog_nonneg (v : ℕ) : 0 ≤ primeLog v := by
  unfold primeLog
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem mean_mirror (hN : Dyadic N) (f : ℕ → ℝ) :
    mean N f =
      (∑ m ∈ ResidueTable.window N, primeLog (N - m) * f m) / (N : ℝ) := by
  rw [mean, ← central_eq hN, ← mirror_sum hN (fun v => primeLog v * f (N - v))]
  congr 1
  exact sum_congr rfl fun m hm => by rw [Nat.sub_sub_self (central_range hN hm).2.le]

theorem mean_primes (N : ℕ) (f : ℕ → ℝ) :
    mean N f =
      (∑ v ∈ ResidueTable.primes (central N), Real.log (v : ℝ) * f (N - v)) / (N : ℝ) := by
  simp only [mean, primeLog, ResidueTable.primes, sum_filter, ite_mul, zero_mul]

theorem mean_congr {f g : ℕ → ℝ} (hN : Dyadic N) (h : ∀ n ∈ central N, f n = g n) :
    mean N f = mean N g := by
  unfold mean
  congr 1
  exact sum_congr rfl fun v hv => by rw [h _ (central_reflect hN hv)]

theorem mean_mono {f g : ℕ → ℝ} (hN : Dyadic N) (h : ∀ n ∈ central N, f n ≤ g n) :
    mean N f ≤ mean N g := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun v hv => ?_) hN.pos.le
  exact mul_le_mul_of_nonneg_left (h _ (central_reflect hN hv)) (primeLog_nonneg _)

theorem mean_add (N : ℕ) (f g : ℕ → ℝ) :
    mean N (fun n => f n + g n) = mean N f + mean N g := by
  simp only [mean, mul_add, sum_add_distrib, add_div]

theorem mean_sub (N : ℕ) (f g : ℕ → ℝ) :
    mean N (fun n => f n - g n) = mean N f - mean N g := by
  simp only [mean, mul_sub, sum_sub_distrib, sub_div]

theorem mean_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mean N (fun n => c * f n) = c * mean N f := by
  unfold mean
  rw [← mul_div_assoc, mul_sum]
  exact congrArg (· / (N : ℝ)) (sum_congr rfl fun v _ => mul_left_comm _ _ _)

theorem mean_finset {α : Type*} (S : Finset α) (f : α → ℕ → ℝ) :
    mean N (fun n => ∑ p ∈ S, f p n) = ∑ p ∈ S, mean N (f p) := by
  simp only [mean, mul_sum, ← sum_div]
  rw [sum_comm]

def density (N : ℕ) : ℝ := mean N (fun _ => 1)

theorem mean_const (N : ℕ) (c : ℝ) : mean N (fun _ => c) = c * density N := by
  simpa only [density, mul_one] using mean_mul N c (fun _ => 1)

theorem density_mirror (hN : Dyadic N) :
    density N = (∑ m ∈ ResidueTable.window N, primeLog (N - m)) / (N : ℝ) := by
  rw [density, mean_mirror hN]
  simp only [mul_one]

theorem abs_mean_le {f g : ℕ → ℝ} (hN : Dyadic N)
    (h : ∀ n ∈ central N, |f n| ≤ g n) : |mean N f| ≤ mean N g := by
  unfold mean
  rw [abs_div, abs_of_pos hN.pos]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hN.pos.le
  refine sum_le_sum fun v hv => ?_
  rw [abs_mul, abs_of_nonneg (primeLog_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h _ (central_reflect hN hv)) (primeLog_nonneg _)

theorem dyadic_eventually {P : ℕ → Prop} (hp : ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → P N) :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k → P (2 ^ k) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hp
  refine ⟨max 12 n, le_max_left _ _, fun k hk => hn _ ?_ ⟨k, (le_max_left _ _).trans hk, rfl⟩⟩
  exact le_trans ((le_max_right _ _).trans hk) (Nat.lt_two_pow_self).le

end
end TriangleDensity
