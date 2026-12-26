import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.TriangleLogSaving.Dy14.SieveProductPure

/-!
Subtract the pure integer sieves for a and a times p. We count the
multiples of p in the original closed interval, so even a quotient
interval with no elements has the required endpoint estimate.

The reindexing and prime divisor arguments use the patterns of
Conjectures.Goldbach.KcTargetThm12Existence modules InteriorReindex and
InteriorComparison, based on zicanc, KcTargetThm12Asymptotic, Apache-2.0.
-/

namespace TriangleDensity

open Finset Filter KcSieveParameters KcSieveInterior

private theorem productSieve_mem {p l r t : ℕ} (hp : 0 < p) (hl : 1 ≤ l) :
    t ∈ Icc ((l - 1) / p + 1) (r / p) ↔ p * t ∈ Icc l r := by
  rw [mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hp, Nat.mul_comm p t]
  have hlt : (l - 1) / p < t ↔ l - 1 < t * p := Nat.div_lt_iff_lt_mul hp
  omega

theorem productSieve_multiples {p l r : ℕ} (hp : 0 < p) (hl : 1 ≤ l) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc l r).filter (fun n => p ∣ n), f n =
      ∑ t ∈ Icc ((l - 1) / p + 1) (r / p), f (p * t) := by
  refine Finset.sum_nbij' (fun n => n / p) (fun t => p * t) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    apply (productSieve_mem hp hl).mpr
    rw [Nat.mul_div_cancel' hd]
    exact hn
  · intro t ht
    exact mem_filter.mpr ⟨(productSieve_mem hp hl).mp ht, Nat.dvd_mul_right p t⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro t _
    exact Nat.mul_div_cancel_left t hp
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

private theorem productSieve_length {p l r : ℕ} (hp : 0 < p) (hl : 1 ≤ l) (hlr : l ≤ r) :
    |((r / p + 1 - ((l - 1) / p + 1) : ℕ) : ℝ) - ((r + 1 - l : ℕ) : ℝ) / p| ≤ 1 := by
  have hset : (Icc l r).filter (fun n => Nat.mod n p = Nat.mod 0 p) =
      (Icc l r).filter (fun n => p ∣ n) := by
    exact Finset.filter_congr (fun _ _ => Nat.modEq_zero_iff_dvd)
  have hcard := productSieve_multiples (r := r) hp hl (fun _ => (1 : ℝ))
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, Nat.card_Icc] at hcard
  rw [← hcard, ← hset]
  exact sieveM_count_class p 0 l r hp (by omega)

private theorem productSieve_split {N a h l r p : ℕ} (hp : 0 < p) (hl : 1 ≤ l) :
    localSum N a h l r (fun n => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) =
      localSum N (a * p) h ((l - 1) / p + 1) (r / p) (fun _ => 1) -
        localSum N a h l r (fun _ => 1) / (p : ℝ) := by
  let F := fun n : ℕ => if h ∣ N - a * n ∧
    (∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)) then (1 : ℝ) else 0
  calc
    _ = (∑ n ∈ (Icc l r).filter (fun n => p ∣ n), F n) -
        localSum N a h l r (fun _ => 1) / (p : ℝ) := by
      unfold localSum
      rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [F]
      split_ifs <;> simp
    _ = _ := by
      rw [productSieve_multiples hp hl F]
      simp only [F, localSum, Nat.mul_assoc]

theorem productSieve_primes {N a p : ℕ}
    (hzp : ∀ q : ℕ, q.Prime → q ∣ p → zz zeta N < (q : ℝ)) :
    PA zeta N (a * p) = PA zeta N a := by
  ext q
  constructor
  · intro h
    obtain ⟨hle, hq, hqa, hqN⟩ := sieveP_mem_PA.mp h
    exact sieveP_mem_PA.mpr ⟨hle, hq, fun hd => hqa (hd.mul_right p), hqN⟩
  · intro h
    obtain ⟨hle, hq, hqa, hqN⟩ := sieveP_mem_PA.mp h
    refine sieveP_mem_PA.mpr ⟨hle, hq, ?_, hqN⟩
    intro hd
    have hqp := (hq.dvd_mul.mp hd).resolve_left hqa
    exact (not_le.mpr (hzp q hq hqp)) (sieveM_mem_PA h).2.2.2

/-- The error in the lengths costs at most one, since V is a density. -/
private theorem productSieve_subtract {x y m n V h p A B : ℝ}
    (hp : 1 ≤ p) (hh : 1 ≤ h) (hV : 0 ≤ V ∧ V ≤ 1) (hB : 0 ≤ B)
    (hx : |x - m / h * V| ≤ A + B) (hy : |y - n / h * V| ≤ A / p + B)
    (hlen : |n - m / p| ≤ 1) :
    |y - x / p| ≤ 2 * (A / p) + (2 * B + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hd : |(n - m / p) * (V / h)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hV.1 hh0.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hh0).mpr (hV.2.trans hh))).trans hlen
  have hx' : |(x - m / h * V) / p| ≤ A / p + B := by
    rw [abs_div, abs_of_pos hp0]
    refine (div_le_div_of_nonneg_right hx hp0.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (div_le_self hB hp)
  have heq : y - x / p =
      (y - n / h * V) + (n - m / p) * (V / h) - (x - m / h * V) / p := by ring
  rw [heq, abs_le]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx'
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  constructor <;> linarith only [hx1, hx2, hy1, hy2, hd1, hd2]

private theorem productSieve_absorb {s : ℝ} {N a h p : ℕ}
    (hN : 0 < (N : ℝ)) (hL : 2 ≤ lg N) (hB : 3 ≤ (N : ℝ) ^ (s / 2)) :
    2 * ((N : ℝ) / ((a : ℝ) * h * lg N ^ 13) / p) + (2 * (N : ℝ) ^ (s / 2) + 1) ≤
      (N : ℝ) / ((a : ℝ) * h * p * lg N ^ 12) + (N : ℝ) ^ s := by
  refine add_le_add ?_ ?_
  · calc
      _ = (N : ℝ) / ((a : ℝ) * h * p * lg N ^ 12) * (2 / lg N) := by
        rw [div_div, div_mul_div_comm, ← mul_div_assoc, mul_comm (2 : ℝ)]
        congr 1
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr hL)
  · have heq : (N : ℝ) ^ s = (N : ℝ) ^ (s / 2) * (N : ℝ) ^ (s / 2) := by
      rw [← Real.rpow_add hN, add_halves]
    rw [heq]
    nlinarith only [hB, sq_nonneg ((N : ℝ) ^ (s / 2) - 3)]

theorem productSieve_large_prime {s : ℝ} {N p : ℕ} (hs' : s ≤ 1 / 4000)
    (hN : 1 ≤ (N : ℝ)) (hNp : N < p ^ 2) : (N : ℝ) ^ (2 * s) < p := by
  have hN0 := zero_lt_one.trans_le hN
  have hNp' : (N : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hNp
  by_contra! hle
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg p) hle 2
  rw [sq ((N : ℝ) ^ (2 * s)), ← Real.rpow_add hN0] at hsq
  exact (not_le.mpr hNp') (hsq.trans
    ((Real.rpow_le_rpow_of_exponent_le hN (by linarith : 2 * s + 2 * s ≤ 1)).trans_eq
      (Real.rpow_one _)))

/-- The multiplier p can be composite. Its prime factors need only
    exceed the auxiliary moduli and the sieve cutoff. -/
theorem local_divisor_error {s : ℝ} (hs : 0 < s) :
  ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
    ∀ a h l r p : ℕ, 1 ≤ a → (a : ℝ) ≤ (N : ℝ) ^ s → a.Coprime N →
    (∀ q ∈ a.primeFactors, (q : ℝ) ≤ zz zeta N) →
    1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ (2 * s) → h.Coprime N →
    (∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ)) →
    1 ≤ l → l ≤ r → a * r < N → 1 ≤ p →
    (∀ q : ℕ, q.Prime → q ∣ p → (N : ℝ) ^ (2 * s) < (q : ℝ)) →
    |localSum N a h l r (fun n => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))| ≤
      (N : ℝ) / ((a : ℝ) * h * p * lg N ^ 12) + (N : ℝ) ^ s := by
  have hz0 : 0 < zeta := by norm_num [zeta]
  have hz1 : zeta < 1 := by norm_num [zeta]
  have hlog : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (s / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hs)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_estimates hz0 hz1 (half_pos hs) 13,
    hlog.eventually_ge_atTop 2, hpow.eventually_ge_atTop 3] with N E hL hB
  intro hD a h l r p ha _ haN hap hh hhs hhN hhp hl hlr har hp hps
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by have := E.large; omega)
  obtain ⟨hz2, hzsmall⟩ := sieve_product_cutoff E
  have hzp (q : ℕ) (hq : q.Prime) (hd : q ∣ p) : zz zeta N < (q : ℝ) :=
    (hzsmall.trans (Real.rpow_le_rpow_of_exponent_le hN1
      (by linarith : s / 2 ≤ 2 * s))).trans_lt (hps q hq hd)
  have hph : p.Coprime h := by
    refine Nat.coprime_of_dvd fun q hq hd hqh => ?_
    exact (not_le.mpr (hhs.trans_lt (hps q hq hd))) (Nat.cast_le.mpr (Nat.le_of_dvd hh hqh))
  have hpN : p.Coprime N := by
    refine Nat.coprime_of_dvd fun q hq hd hqN => ?_
    have hqz := hzp q hq hd
    rw [sieve_product_dyadic_factor hD hq hqN, Nat.cast_ofNat] at hqz
    exact (not_lt.mpr hz2) hqz
  have hah := sieveM_coprime_smooth_rough ha hh hap hhp
  have hx := sieve_product_interval E hD ha haN hah hh hhN hhp hl (by omega : l ≤ r + 1) har
  have hlen : (l - 1) / p + 1 ≤ r / p + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le l 1).trans hlr))
  have hapr : a * p * (r / p) < N := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left a (Nat.mul_div_le r p)).trans_lt har
  have hy := sieve_product_interval E hD (Nat.mul_pos ha hp) (haN.mul_left hpN)
    (hah.mul_left hph) hh hhN hhp (Nat.succ_pos ((l - 1) / p)) hlen hapr
  have hV : V2 zeta N (a * p) = V2 zeta N a := by
    unfold V2
    rw [productSieve_primes hzp]
  have heq : (N : ℝ) / (((a * p : ℕ) : ℝ) * h * lg N ^ 13) =
      (N : ℝ) / ((a : ℝ) * h * lg N ^ 13) / p := by
    rw [Nat.cast_mul, div_div]
    congr 1
    ring
  rw [hV, heq] at hy
  rw [productSieve_split hp hl]
  exact (productSieve_subtract (by exact_mod_cast hp : (1 : ℝ) ≤ p)
    (by exact_mod_cast hh : (1 : ℝ) ≤ h) (sieve_product_density N a)
    (Real.rpow_nonneg (Nat.cast_nonneg N) (s / 2)) hx hy
    (productSieve_length hp hl hlr)).trans
      (productSieve_absorb (zero_lt_one.trans_le hN1) hL hB)

theorem local_prime_error {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
  ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
    ∀ a h l r p : ℕ, 1 ≤ a → (a : ℝ) ≤ (N : ℝ) ^ s → a.Coprime N →
    (∀ q ∈ a.primeFactors, (q : ℝ) ≤ zz zeta N) →
    1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ (2 * s) → h.Coprime N →
    (∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ)) →
    1 ≤ l → l ≤ r → a * r < N → p.Prime → N < p ^ 2 →
    |localSum N a h l r (fun n => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))| ≤
      (N : ℝ) / ((a : ℝ) * h * p * lg N ^ 12) + (N : ℝ) ^ s := by
  filter_upwards [local_divisor_error hs, eventually_ge_atTop (1 : ℕ)] with N hD hn
  intro hd a h l r p ha has haN hap hh hhs hhN hhp hl hlr har hp hNp
  apply hD hd a h l r p ha has haN hap hh hhs hhN hhp hl hlr har hp.one_le
  intro q hq hqp
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
  exact productSieve_large_prime hs' (by exact_mod_cast hn) hNp

private theorem productSieve_expand {N a h l r : ℕ} (P : Finset ℕ) (w : ℕ → ℝ)
    (ha : 1 ≤ a) (hl : 1 ≤ l) (har : a * r < N) :
    localSum N a h l r (centered N P w) =
      ∑ p ∈ P, w p *
        localSum N a h l r (fun n => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) := by
  unfold localSum
  simp only [← Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hln, hnr⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hnN : n ≤ N := hnr.trans ((Nat.le_mul_of_pos_left r ha).trans har.le)
  rw [centered, ite_eq_left ⟨hl.trans hln, hnN⟩, score, mass, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hd : p ∣ n <;> simp only [hd, ite_true, ite_false] <;> ring

private theorem productSieve_card {s : ℝ} {N : ℕ} {P : Finset ℕ}
    (hs : 0 < s) (hN : 1 ≤ (N : ℝ)) (hP : PrimeBand s N P) :
    (P.card : ℝ) * (N : ℝ) ^ s ≤ (N : ℝ) ^ (1 - 5 * s) := by
  have hsub : P ⊆ Icc 1 ⌊(N : ℝ) ^ (1 - 1000 * s)⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(hP p hp).1.one_lt.le, Nat.le_floor (hP p hp).2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hbound : (P.card : ℝ) ≤ (N : ℝ) ^ (1 - 1000 * s) :=
    (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ (N : ℝ) ^ (1 - 1000 * s) * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (N : ℝ) ^ (1 - 1000 * s + s) := (Real.rpow_add (zero_lt_one.trans_le hN) ..).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

theorem local_centered {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
  ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → ∀ (P : Finset ℕ) (w : ℕ → ℝ),
    PrimeBand s N P → (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) → mass P w ≤ 1 →
    LocalControl s N (centered N P w) := by
  filter_upwards [local_prime_error hs hs', eventually_ge_atTop (1 : ℕ)] with N hprime hN
  intro hD P w hP hw hm a h l r ha has haN hap hh hhs hhN hhp hl hlr har
  let A := (N : ℝ) / ((a : ℝ) * h * lg N ^ 12)
  let B := (N : ℝ) ^ s
  let f := fun p n : ℕ => (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint : ∀ p ∈ P, |w p * localSum N a h l r (f p)| ≤ w p / (p : ℝ) * A + B := by
    intro p hp
    obtain ⟨hp', hNp, -⟩ := hP p hp
    obtain ⟨hw0, hw1⟩ := hw p hp
    have hbound := hprime hD a h l r p ha has haN hap hh hhs hhN hhp hl hlr har hp' hNp
    have heq : (N : ℝ) / ((a : ℝ) * h * p * lg N ^ 12) = A / p := by
      dsimp only [A]
      rw [div_div]
      congr 1
      ring
    rw [heq] at hbound
    rw [abs_mul, abs_of_nonneg hw0]
    refine (mul_le_mul_of_nonneg_left hbound hw0).trans ?_
    rw [mul_add]
    exact add_le_add (le_of_eq (by ring)) (mul_le_of_le_one_left hB hw1)
  rw [productSieve_expand P w ha hl har]
  calc
    _ ≤ ∑ p ∈ P, |w p * localSum N a h l r (f p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (w p / (p : ℝ) * A + B) := Finset.sum_le_sum hpoint
    _ = mass P w * A + (P.card : ℝ) * B := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mass]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left hA hm)
      (productSieve_card hs (by exact_mod_cast hN) hP)

end TriangleDensity
