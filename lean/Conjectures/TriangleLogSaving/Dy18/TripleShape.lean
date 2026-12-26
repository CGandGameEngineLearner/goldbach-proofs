import Conjectures.TriangleLogSaving.Dy18.Defs
import Conjectures.TriangleLogSaving.Dy14.SieveProduct

/-!
Each window has a fixed lower exponent. The logarithmic budget controls
the number of divisors hitting a window even if the windows overlap.
-/

namespace TriangleDensity.Thin

open Finset Filter

namespace TripleShape

variable {N b n p : ℕ}

private theorem hundredth_pow (N b : ℕ) :
    ((N : ℝ) ^ ((b : ℝ) / 100)) ^ (100 : ℕ) = (N : ℝ) ^ b := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N),
    show (b : ℝ) / 100 * ((100 : ℕ) : ℝ) = (b : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private theorem pool_prime (hp : p ∈ pool N b) : p.Prime :=
  (mem_filter.mp hp).2.1

private theorem pool_lower (hN : Dyadic N) (hb : 10 ≤ b) (hp : p ∈ pool N b) :
    (N : ℝ) ^ (1 / 10 : ℝ) < (p : ℝ) := by
  have hpos : 0 < N := by have := hN.large; omega
  have hlo : N ^ 10 < p ^ 100 :=
    (Nat.pow_le_pow_right hpos hb).trans_lt (mem_filter.mp hp).2.2.1
  have hpow : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (100 : ℕ) = (N : ℝ) ^ (10 : ℕ) := by
    rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ) / 100 by norm_num]
    exact hundredth_pow N 10
  by_contra! hle
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 100
  rw [hpow] at h
  exact hlo.not_ge (by exact_mod_cast h)

private theorem pool_upper (hlarge : 2 ^ 100 ≤ N) (hp : p ∈ pool N b) :
    (p : ℝ) ≤ (N : ℝ) ^ (((b + 1 : ℕ) : ℝ) / 100) := by
  have hu : p ^ 100 ≤ N ^ (b + 1) := by
    rw [pow_succ N b, Nat.mul_comm (N ^ b)]
    exact (mem_filter.mp hp).2.2.2.trans (Nat.mul_le_mul_right _ hlarge)
  apply le_of_pow_le_pow_left₀ (by norm_num : (100 : ℕ) ≠ 0) (by positivity)
  rw [hundredth_pow]
  exact_mod_cast hu

private theorem pool_card (hlarge : 2 ^ 100 ≤ N) (b : ℕ) :
    ((pool N b).card : ℝ) ≤ (N : ℝ) ^ (((b + 1 : ℕ) : ℝ) / 100) := by
  have hsub : pool N b ⊆ Icc 1 ⌊(N : ℝ) ^ (((b + 1 : ℕ) : ℝ) / 100)⌋₊ :=
    fun _ hp => mem_Icc.mpr ⟨(pool_prime hp).one_le, Nat.le_floor (pool_upper hlarge hp)⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

/-- The three upper exponents sum to sixty-three hundredths. -/
private theorem product_bound (hN : Dyadic N) {x y z : ℕ}
    (hx : (x : ℝ) ≤ (N : ℝ) ^ (((18 : ℕ) : ℝ) / 100))
    (hy : (y : ℝ) ≤ (N : ℝ) ^ (((21 : ℕ) : ℝ) / 100))
    (hz : (z : ℝ) ≤ (N : ℝ) ^ (((24 : ℕ) : ℝ) / 100)) :
    ((x * y * z : ℕ) : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity)) hz
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add hN.pos, ← Real.rpow_add hN.pos]
  exact Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num)

private theorem far (hN : Dyadic N) (hlarge : 2 ^ 100 ≤ N) :
    ∀ z ∈ triples N, Far N (modulus z) := by
  rintro ⟨p, q, r⟩ hz
  obtain ⟨hp, hqr⟩ := mem_product.mp hz
  obtain ⟨hq, hr⟩ := mem_product.mp hqr
  have hp' := pool_prime hp
  have hq' := pool_prime hq
  have hr' := pool_prime hr
  change Far N (p * q * r)
  refine ⟨Nat.mul_pos (Nat.mul_pos hp'.pos hq'.pos) hr'.pos,
    product_bound hN (pool_upper hlarge hp) (pool_upper hlarge hq) (pool_upper hlarge hr), ?_⟩
  intro a ha hd
  rcases ha.dvd_mul.mp hd with hpq | har
  · rcases ha.dvd_mul.mp hpq with hap | haq
    · rw [(Nat.prime_dvd_prime_iff_eq ha hp').mp hap]
      exact pool_lower hN (by norm_num) hp
    · rw [(Nat.prime_dvd_prime_iff_eq ha hq').mp haq]
      exact pool_lower hN (by norm_num) hq
  · rw [(Nat.prime_dvd_prime_iff_eq ha hr').mp har]
    exact pool_lower hN (by norm_num) hr

private theorem card_bound (hN : Dyadic N) (hlarge : 2 ^ 100 ≤ N) :
    ((triples N).card : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) := by
  rw [triples, card_product, card_product, ← Nat.mul_assoc]
  exact product_bound hN (pool_card hlarge 17) (pool_card hlarge 20) (pool_card hlarge 23)

private theorem pool_divisor_count (hN : Dyadic N) (hb : 10 ≤ b)
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    ((pool N b).filter (fun p => p ∣ n)).card ≤ 10 := by
  have hlow : (((pool N b).filter (fun p => p ∣ n)).card : ℝ) * (1 / 10 : ℝ) ≤
      score (pool N b) (tp N) n := by
    rw [score_filter]
    calc
      _ = ∑ _p ∈ (pool N b).filter (fun p => p ∣ n), (1 / 10 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        have hp' := (mem_filter.mp hp).1
        exact (lt_of_not_ge fun hle =>
          (pool_lower hN hb hp').not_ge ((tp_le hN (pool_prime hp').pos).mp hle)).le
  have hhigh := log_budget (P := pool N b) hN hn hnN (fun _ hp => pool_prime hp)
  have hcard : (((pool N b).filter (fun p => p ∣ n)).card : ℝ) ≤ 10 := by
    linarith only [hlow, hhigh]
  exact_mod_cast hcard

/-- Divisibility by the product implies three individual divisibilities. -/
private theorem hits_bound (hN : Dyadic N) (hn : 1 ≤ n) (hnN : n ≤ N) :
    0 ≤ hits N n ∧ hits N n ≤ 1000 := by
  let A (b : ℕ) := (pool N b).filter (fun p => p ∣ n)
  let T := (triples N).filter (fun z => modulus z ∣ n)
  have hsub : T ⊆ A 17 ×ˢ A 20 ×ˢ A 23 := by
    rintro ⟨p, q, r⟩ hz
    obtain ⟨hz, hd⟩ := mem_filter.mp hz
    obtain ⟨hp, hqr⟩ := mem_product.mp hz
    obtain ⟨hq, hr⟩ := mem_product.mp hqr
    change p * q * r ∣ n at hd
    have hpq : p * q ∣ n := (Nat.dvd_mul_right _ _).trans hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, (Nat.dvd_mul_right _ _).trans hpq⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hq, (Nat.dvd_mul_left _ _).trans hpq⟩,
        mem_filter.mpr ⟨hr, (Nat.dvd_mul_left _ _).trans hd⟩⟩⟩
  have hcard : T.card ≤ 1000 := by
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_product]
    have hcount (b : ℕ) (hb : 10 ≤ b) : (A b).card ≤ 10 :=
      pool_divisor_count hN hb hn hnN
    exact Nat.mul_le_mul (hcount 17 (by norm_num))
      (Nat.mul_le_mul (hcount 20 (by norm_num)) (hcount 23 (by norm_num)))
  have he : hits N n = (T.card : ℝ) := by
    unfold T hits Unmark.hit
    rw [Finset.natCast_card_filter]
  rw [he]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hcard⟩

private theorem expand (N : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ triples N, f (modulus z)) =
      ∑ p ∈ pool N 17, ∑ q ∈ pool N 20, ∑ r ∈ pool N 23, f (p * q * r) := by
  simp only [triples, modulus, sum_product]

private theorem mass (N : ℕ) :
    (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N := by
  rw [expand N (fun d => 1 / (d : ℝ))]
  unfold G g
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul, Nat.cast_mul, Nat.cast_mul]

private theorem multiples (hN : Dyadic N) {d : ℕ} (hd : 0 < d) :
    (∑ m ∈ ResidueTable.window N, primeLog (N - m) * Unmark.hit d m) =
      ∑ t ∈ (Icc 1 N).filter (fun t => 3 * N ≤ 8 * (d * t) ∧ 8 * (d * t) ≤ 5 * N),
        primeLog (N - d * t) := by
  have hl : 1 ≤ 3 * N / 8 := by have := hN.large; omega
  have he : Icc ((3 * N / 8 - 1) / d + 1) (5 * N / 8 / d) =
      (Icc 1 N).filter (fun t => 3 * N ≤ 8 * (d * t) ∧ 8 * (d * t) ≤ 5 * N) := by
    ext t
    rw [mem_Icc, mem_filter, mem_Icc, Nat.le_div_iff_mul_le hd, Nat.mul_comm t d]
    have hlt : (3 * N / 8 - 1) / d < t ↔ 3 * N / 8 - 1 < d * t := by
      rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm t d]
    rw [Nat.succ_le_iff, hlt]
    have hzero : t = 0 → d * t = 0 := by
      intro ht
      rw [ht, Nat.mul_zero]
    have hle : t ≤ d * t := Nat.le_mul_of_pos_left t hd
    obtain ⟨k, hk⟩ := hN.eight
    omega
  calc
    _ = ∑ m ∈ (Icc (3 * N / 8) (5 * N / 8)).filter (fun m => d ∣ m), primeLog (N - m) := by
      simp only [ResidueTable.window, Unmark.hit, sum_filter, mul_ite, mul_one, mul_zero]
    _ = _ := by rw [productSieve_multiples hd hl, he]

private theorem total (hN : Dyadic N) (hf : ∀ z ∈ triples N, Far N (modulus z)) :
    tripleSum N = (N : ℝ) * mean N (hits N) := by
  let Y (d : ℕ) := ∑ t ∈ (Icc 1 N).filter (fun t =>
    3 * N ≤ 8 * (d * t) ∧ 8 * (d * t) ≤ 5 * N), primeLog (N - d * t)
  have hs : tripleSum N = ∑ z ∈ triples N, Y (modulus z) := by
    rw [expand N Y]
    rfl
  rw [hs, mean_mirror hN, ← mul_div_assoc, mul_div_cancel_left₀ _ hN.pos.ne']
  simp only [hits, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  exact (multiples hN (hf z hz).1).symm

end TripleShape

theorem triple_shape :
    ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
    (∀ z ∈ triples N, Far N (modulus z)) ∧
    ((triples N).card : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ N → 0 ≤ hits N n ∧ hits N n ≤ 1000) ∧
    (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N ∧
    tripleSum N = (N : ℝ) * mean N (hits N) := by
  filter_upwards [eventually_ge_atTop (2 ^ 100 : ℕ)] with N hlarge
  intro hN
  have hf := TripleShape.far hN hlarge
  exact ⟨hf, TripleShape.card_bound hN hlarge, fun _ hn hnN => TripleShape.hits_bound hN hn hnN,
    TripleShape.mass N, TripleShape.total hN hf⟩

end TriangleDensity.Thin
