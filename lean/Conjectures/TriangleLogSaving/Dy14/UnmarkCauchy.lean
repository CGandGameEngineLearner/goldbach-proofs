import Conjectures.TriangleLogSaving.Dy14.Defs

/-! A finite family argument for the central prime measure. -/

namespace TriangleDensity
namespace Unmark

open Finset Filter KcSieveInterior
open scoped Classical
noncomputable section

theorem mean_add (N : ℕ) (f g : ℕ → ℝ) :
    mean N (fun n => f n + g n) = mean N f + mean N g := by
  simp only [mean, mul_add, sum_add_distrib, add_div]

theorem mean_sub (N : ℕ) (f g : ℕ → ℝ) :
    mean N (fun n => f n - g n) = mean N f - mean N g := by
  simp only [mean, mul_sub, sum_sub_distrib, sub_div]

theorem mean_mul_left (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mean N (fun n => c * f n) = c * mean N f := by
  unfold mean
  rw [← mul_div_assoc, mul_sum]
  exact congrArg (fun x : ℝ => x / (N : ℝ))
    (sum_congr rfl fun v _ => mul_left_comm _ _ _)

theorem mean_div (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    mean N (fun n => f n / c) = mean N f / c := by
  rw [show (fun n => f n / c) = (fun n => c⁻¹ * f n) from
    funext fun n => by rw [div_eq_mul_inv, mul_comm], mean_mul_left, div_eq_mul_inv, mul_comm]

theorem mean_sum {ι : Type*} (N : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    mean N (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, mean N (F i) := by
  unfold mean
  simp only [mul_sum, ← Finset.sum_div]
  rw [sum_comm]

theorem mean_mono (N : ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    mean N f ≤ mean N g := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left (h _)
  unfold primeLog
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

/-- Completing a square gives Cauchy with the mass upper bound built in. -/
private theorem mean_cauchy {N : ℕ} {f : ℕ → ℝ} (S : ℕ → ℝ)
    (hmass : mean N (fun _ => 1) ≤ 2) (hf : ∀ n, |f n| ≤ 1) :
    mean N (fun n => S n * f n) ^ 2 ≤ 2 * mean N (fun n => S n * S n) := by
  let a := mean N (fun n => S n * f n)
  have h : mean N (fun n => 4 * a * (S n * f n)) ≤
      mean N (fun n => 4 * (S n * S n) + a ^ 2 * 1) := by
    apply mean_mono
    intro n
    have hx : f n ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf n) 2
    nlinarith only [sq_nonneg (2 * S n - a * f n),
      mul_le_mul_of_nonneg_left hx (sq_nonneg a)]
  rw [mean_mul_left, mean_add, mean_mul_left, mean_mul_left] at h
  change 4 * a * a ≤ 4 * mean N (fun n => S n * S n) + a ^ 2 * mean N (fun _ => 1) at h
  change a ^ 2 ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_left hmass (sq_nonneg a)]

/-- Each row costs at most the diagonal bound plus one. -/
private theorem square_sum {k N : ℕ} {B : ℝ} (hk : 0 < (k : ℝ))
    (G : Fin k → ℕ → ℝ)
    (hdiag : ∀ i, mean N (fun n => G i n * G i n) ≤ B)
    (hcross : ∀ i j, i ≠ j → mean N (fun n => G i n * G j n) ≤ 1 / (k : ℝ)) :
    mean N (fun n => (∑ i, G i n) * (∑ j, G j n)) ≤ (k : ℝ) * (B + 1) := by
  have hrow (i : Fin k) : (∑ j, mean N (fun n => G i n * G j n)) ≤ B + 1 := by
    calc
      _ ≤ ∑ j : Fin k, ((if i = j then B else 0) + 1 / (k : ℝ)) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl]
          exact le_add_of_le_of_nonneg (hdiag i) (by positivity)
        · rw [ite_eq_right hij, zero_add]
          exact hcross i j hij
      _ = B + 1 := by
        rw [sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one_div, div_self hk.ne']
  calc
    _ = ∑ i, ∑ j, mean N (fun n => G i n * G j n) := by
      simp only [sum_mul, mul_sum, mean_sum]
      rw [sum_comm]
    _ ≤ ∑ _i : Fin k, (B + 1) := sum_le_sum fun i _ => hrow i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
/-- The parameters of the finite family are fixed before choosing the large integer. -/
private theorem finite_bound {k N : ℕ} {B t : ℝ} {f : ℕ → ℝ} (W : Fin k → ℕ → ℝ)
    (ht : 0 < t) (hk : 0 < (k : ℝ)) (hsize : 8 * (B + 1) ≤ (k : ℝ) * t ^ 2)
    (hmass : mean N (fun _ => 1) ≤ 2) (hf : ∀ n, |f n| ≤ 1)
    (hw : ∀ i, |mean N (fun n => W i n * f n)| ≤ t / 2)
    (hdiag : ∀ i, mean N (fun n => (W i n - 1) * (W i n - 1)) ≤ B)
    (hcross : ∀ i j, i ≠ j →
      mean N (fun n => (W i n - 1) * (W j n - 1)) ≤ 1 / (k : ℝ)) :
    |mean N f| ≤ t := by
  let G (i : Fin k) (n : ℕ) := W i n - 1
  let S (n : ℕ) := ∑ i, G i n
  have hs : mean N (fun n => S n * S n) ≤ (k : ℝ) * (B + 1) :=
    square_sum hk G hdiag hcross
  have hsf : |mean N (fun n => S n * f n)| ≤ (k : ℝ) * (t / 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine (mean_cauchy S hmass hf).trans ?_
    nlinarith only [hs, mul_le_mul_of_nonneg_left hsize hk.le]
  have hwf : |∑ i, mean N (fun n => W i n * f n)| ≤ (k : ℝ) * (t / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, t / 2 := sum_le_sum fun i _ => hw i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hid : mean N (fun n => S n * f n) =
      (∑ i, mean N (fun n => W i n * f n)) - (k : ℝ) * mean N f := by
    simp only [S, G, sum_mul, sub_mul, one_mul, mean_sum, mean_sub]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hid, abs_le] at hsf
  rw [abs_le] at hwf
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hk
    linarith only [hwf.1, hsf.2]
  · apply le_of_mul_le_mul_left _ hk
    linarith only [hwf.2, hsf.1]

private def parameter {k : ℕ} (i : Fin k) : ℝ := 1 / ((i.val : ℝ) + 11)

private theorem parameter_range {k : ℕ} (i : Fin k) :
    0 < parameter i ∧ parameter i < 1 / 10 := by
  unfold parameter
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) i.val]

private theorem parameter_inj {k : ℕ} : Function.Injective (@parameter k) := by
  intro i j h
  unfold parameter at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  apply Fin.ext
  have hij : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast hij

set_option maxHeartbeats 800000 in
/-- Almost orthogonal normalized marks suffice, with all limits along the dyadic inputs. -/
theorem remove_family {f : ℕ → ℕ → ℝ} (W : ℝ → ℕ → ℕ → ℝ) {B : ℝ}
    (hB : 0 < B)
    (hmass : ∀ᶠ N : ℕ in atTop, mean N (fun _ => 1) ≤ 2)
    (hf : ∀ᶠ N : ℕ in atTop, Dyadic N → ∀ n : ℕ, |f N n| ≤ 1)
    (hw : ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ t : ℝ, 0 < t →
      ∀ᶠ N : ℕ in atTop, Dyadic N → |mean N (fun n => W e N n * f N n)| ≤ t)
    (hdiag : ∀ e : ℝ, 0 < e → e < 1 / 10 →
      ∀ᶠ N : ℕ in atTop, Dyadic N →
        mean N (fun n => (W e N n - 1) * (W e N n - 1)) ≤ B)
    (hcross : ∀ e d : ℝ, 0 < e → e < 1 / 10 → 0 < d → d < 1 / 10 → e ≠ d →
      ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop, Dyadic N →
        mean N (fun n => (W e N n - 1) * (W d N n - 1)) ≤ t) :
    SmallMean f := by
  intro t ht
  obtain ⟨k, hlarge⟩ := exists_nat_gt (8 * (B + 1) / t ^ 2)
  have hk : 0 < (k : ℝ) := lt_trans (by positivity) hlarge
  have hsize := (div_lt_iff₀ (sq_pos_of_pos ht)).mp hlarge
  have hw' : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k, Dyadic N →
      |mean N (fun n => W (parameter i) N n * f N n)| ≤ t / 2 := by
    exact Filter.eventually_all.mpr fun i =>
      hw _ (parameter_range i).1 (parameter_range i).2 _ (by positivity)
  have hd' : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k, Dyadic N →
      mean N (fun n => (W (parameter i) N n - 1) * (W (parameter i) N n - 1)) ≤ B := by
    exact Filter.eventually_all.mpr fun i =>
      hdiag _ (parameter_range i).1 (parameter_range i).2
  have hc' : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin k, i ≠ j → Dyadic N →
      mean N (fun n => (W (parameter i) N n - 1) * (W (parameter j) N n - 1)) ≤
        1 / (k : ℝ) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · filter_upwards [hcross _ _ (parameter_range i).1 (parameter_range i).2
        (parameter_range j).1 (parameter_range j).2 (fun h => hij (parameter_inj h))
        (1 / (k : ℝ)) (by positivity)] with N hN
      exact fun _ => hN
  filter_upwards [hmass, hf, hw', hd', hc'] with N hN hfN hwN hdN hcN
  intro hdy
  exact finite_bound (fun i : Fin k => W (parameter i) N) ht hk hsize.le hN (hfN hdy)
    (fun i => hwN i hdy) (fun i => hdN i hdy) (fun i j hij => hcN i j hij hdy)

/-! The normalization uses the multiplier set and Vn of
KcTargetThm12Existence.InteriorTypeDefs, based on zicanc, Apache-2.0. -/

def lower : ℝ := (1 / 2 : ℝ) ^ bands

theorem lower_pos : 0 < lower := by
  unfold lower
  positivity

def density (a : ℕ) : ℝ := 1 / (a.totient : ℝ)

def total (e : ℝ) (N : ℕ) : ℝ := ∑ a ∈ Aset e N bands, density a

def hit (a n : ℕ) : ℝ := if a ∣ n then 1 else 0

def raw (e : ℝ) (N n : ℕ) : ℝ := ∑ a ∈ Aset e N bands, hit a n

def weight (e : ℝ) (N n : ℕ) : ℝ := raw e N n / total e N

theorem V_le_total {e : ℝ} {N : ℕ} (h : AGood zeta e N bands) :
    Vn e N bands ≤ total e N := by
  rw [← h.sum_inv]
  refine sum_le_sum fun a ha => ?_
  have hp : 0 < (a.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Aset_pos ha)
  exact one_div_le_one_div_of_le hp (Nat.cast_le.mpr (Nat.totient_le a))

theorem total_lower {e : ℝ} {N : ℕ} (h : AGood zeta e N bands) :
    lower ≤ total e N := h.V_lo.trans (V_le_total h)

theorem total_pos {e : ℝ} {N : ℕ} (h : AGood zeta e N bands) :
    0 < total e N := lower_pos.trans_le (total_lower h)

theorem weight_small {f : ℕ → ℕ → ℝ}
    (hg : ∀ e : ℝ, 0 < e → e < 1 / 10 →
      ∀ᶠ N : ℕ in atTop, Dyadic N → AGood zeta e N bands)
    (hm : MarkedSmall f) (e : ℝ) (he : 0 < e) (he' : e < 1 / 10) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → |mean N (fun n => weight e N n * f N n)| ≤ t := by
  filter_upwards [hg e he he', hm e he he' t ht] with N hgN hmN
  intro hdy
  have h := hgN hdy
  have hV : 0 < Vn e N bands := lower_pos.trans_le h.V_lo
  have hT := total_pos h
  have hratio := (div_le_one hT).mpr (V_le_total h)
  have hid : (fun n => weight e N n * f N n) =
      (fun n => Vn e N bands / total e N * (marks e N n * f N n)) := by
    funext n
    unfold weight raw marks hit
    rw [Finset.natCast_card_filter]
    field_simp
  rw [hid, mean_mul_left, abs_mul, abs_of_pos (div_pos hV hT)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hratio).trans (hmN hdy)

private theorem hit_mul (a b n : ℕ) :
    hit a n * hit b n = hit (Nat.lcm a b) n := by
  have h : Nat.lcm a b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  unfold hit
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [h, ha, hb]

theorem mean_weight (e : ℝ) (N : ℕ) :
    mean N (weight e N) = (∑ a ∈ Aset e N bands, mean N (hit a)) / total e N := by
  change mean N (fun n => raw e N n / total e N) = _
  rw [mean_div]
  exact congrArg (fun x => x / total e N) (mean_sum N (Aset e N bands) hit)

theorem mean_pair (e d : ℝ) (N : ℕ) :
    mean N (fun n => weight e N n * weight d N n) =
      (∑ a ∈ Aset e N bands, ∑ b ∈ Aset d N bands, mean N (hit (Nat.lcm a b))) /
        (total e N * total d N) := by
  simp only [weight, div_mul_div_comm, mean_div, raw, sum_mul, mul_sum, hit_mul, mean_sum]
  rw [sum_comm]

theorem factor_pair {e d : ℝ} {N : ℕ}
    (h : ∀ a ∈ Aset e N bands, ∀ b ∈ Aset d N bands, a.Coprime b) :
    (∑ a ∈ Aset e N bands, ∑ b ∈ Aset d N bands, density (Nat.lcm a b)) =
      total e N * total d N := by
  unfold total
  rw [sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hab := h a ha b hb
  have hl := Nat.gcd_mul_lcm a b
  rw [hab.gcd_eq_one, one_mul] at hl
  unfold density
  rw [hl, Nat.totient_mul hab, Nat.cast_mul, div_mul_div_comm, one_mul]

theorem mean_centered (N : ℕ) (W U : ℕ → ℝ) :
    mean N (fun n => (W n - 1) * (U n - 1)) =
      mean N (fun n => W n * U n) - mean N W - mean N U + mean N (fun _ => 1) := by
  have hid : (fun n => (W n - 1) * (U n - 1)) =
      (fun n => W n * U n - W n - U n + 1) := by
    funext n
    ring
  rw [hid, mean_add, mean_sub, mean_sub]

end
end Unmark
end TriangleDensity
