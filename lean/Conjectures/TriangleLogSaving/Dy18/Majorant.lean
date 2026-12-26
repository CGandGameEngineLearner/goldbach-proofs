import Conjectures.TriangleLogSaving.Dy18.Defs
import Conjectures.TriangleLogSaving.Dy14.SieveProduct

/-!
A nonnegative weight for a fixed far divisor, with the same coefficient
for all smooth divisibility tests. We use the pure interval sieve from
Dy14.SieveProductPure and the reindexing lemma from Dy14.SieveProduct.
The totient calculation follows KcTargetThm12Existence.InteriorComparison,
based on zicanc, KcTargetThm12Asymptotic at d0eb482f7, Apache-2.0.
-/

namespace TriangleDensity.Thin

open Finset Filter KcSieveInterior KcSieveParameters
noncomputable section

namespace MajorantProof

variable {N d a M h : ℕ} {C t : ℝ} {J : Finset ℕ} {c : ℕ → ℝ}

private def sifted (N : ℕ) (J : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) : ℝ :=
  if ∀ q ∈ v.primeFactors, zz zeta N < (q : ℝ) then sievePoly J c v else 0

private def weight (N d : ℕ) (J : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  (d : ℝ) * lg N / (N : ℝ) * Unmark.hit d n * sifted N J c (N - n)

private def mainCoeff (N : ℕ) (J : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  lg N * V2 zeta N 1 * ∑ h ∈ J, c h / (h : ℝ)

private def count (N M h : ℕ) : ℝ :=
  localSum N M h 1 ((N - 1) / M) (fun _ => 1)

private theorem hit_nonneg (d n : ℕ) : 0 ≤ Unmark.hit d n := by
  unfold Unmark.hit
  split <;> simp

private theorem sifted_nonneg (hb : SelbergBound C N J c) (v : ℕ) :
    0 ≤ sifted N J c v := by
  unfold sifted
  split
  · exact hb.2.1 v
  · exact le_rfl

private theorem weight_nonneg (hN : Dyadic N) (hb : SelbergBound C N J c) (d n : ℕ) :
    0 ≤ weight N d J c n :=
  mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hN.log_pos.le)
    hN.pos.le) (hit_nonneg d n)) (sifted_nonneg hb _)

private theorem prime_le (hN : Dyadic N) (hb : SelbergBound C N J c)
    (hz : zz zeta N < eta * (N : ℝ)) {v : ℕ} (hv : v ∈ central N) :
    primeLog v ≤ lg N * sifted N J c v := by
  unfold primeLog
  split_ifs with hp
  · have hrough : ∀ q ∈ v.primeFactors, zz zeta N < (q : ℝ) := by
      intro q hq
      have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
        (Nat.dvd_of_mem_primeFactors hq)
      rw [heq]
      exact hz.trans_le (central_lower hv)
    rw [sifted, ite_eq_left hrough]
    exact (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
      (Nat.cast_le.mpr (central_range hN hv).2.le)).trans
        (le_mul_of_one_le_right hN.log_pos.le (hb.2.2.1 v hv hp))
  · exact mul_nonneg hN.log_pos.le (sifted_nonneg hb _)

private theorem dominates (hN : Dyadic N) (hb : SelbergBound C N J c)
    (hz : zz zeta N < eta * (N : ℝ)) (d : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (d : ℝ) * mean N (fun n => Unmark.hit d n * f n) ≤ avg N (weight N d J c) f := by
  rw [mean_mirror hN, ← central_eq hN, avg, Finset.sum_div, Finset.mul_sum]
  have hsub : central N ⊆ Icc 1 (N - 1) := by
    intro n hn
    obtain ⟨h1, h2⟩ := central_range hN hn
    exact mem_Icc.mpr ⟨h1, by omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => mul_nonneg (weight_nonneg hN hb d n) (hf n)))
  refine sum_le_sum fun n hn => ?_
  calc
    _ ≤ (d : ℝ) * ((lg N * sifted N J c (N - n) * (Unmark.hit d n * f n)) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (prime_le hN hb hz (central_reflect hN hn)) (mul_nonneg (hit_nonneg d n) (hf n)))
          hN.pos.le) (Nat.cast_nonneg _)
    _ = _ := by unfold weight; ring

private theorem far_rough (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hd : Far N d) : ∀ q : ℕ, q.Prime → q ∣ d → zz zeta N < (q : ℝ) := by
  intro q hq hqd
  exact ((sieve_product_cutoff E).2.trans
    (Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num : (1 / 100 : ℝ) ≤ 1 / 10))).trans_lt
      (hd.2.2 q hq hqd)

private theorem far_coprime (hd : Far N d) (hh : 1 ≤ h)
    (hsmall : (h : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) : d.Coprime h := by
  apply Nat.coprime_of_dvd
  intro q hq hqd hqh
  exact (not_le.mpr (hd.2.2 q hq hqd))
    ((Nat.cast_le.mpr (Nat.le_of_dvd hh hqh)).trans hsmall)

private theorem rough_coprime (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hr : ∀ q : ℕ, q.Prime → q ∣ h → zz zeta N < (q : ℝ)) : h.Coprime N := by
  apply Nat.coprime_of_dvd
  intro q hq hqh hqN
  have hbig := hr q hq hqh
  rw [sieve_product_dyadic_factor hN hq hqN, Nat.cast_ofNat] at hbig
  exact (not_lt.mpr (sieve_product_cutoff E).1) hbig

/-- All the prime factors of the smooth test are removed from the sieve,
and the far multiplier does not change it. -/
private theorem primes_partition (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hd : Far N d) (ha : Smooth N a) :
    PA zeta N 1 = PA zeta N (d * a) ∪ a.primeFactors ∧
      Disjoint (PA zeta N (d * a)) a.primeFactors := by
  rw [Nat.mul_comm d a, productSieve_primes (far_rough hN E hd)]
  refine ⟨?_, Finset.disjoint_left.mpr (fun q hq hqa =>
    (sieveM_mem_PA hq).2.1 (Nat.dvd_of_mem_primeFactors hqa))⟩
  ext q
  constructor
  · intro hq
    obtain ⟨hle, hp, -, hqN⟩ := sieveP_mem_PA.mp hq
    by_cases hqa : q ∣ a
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hqa, Nat.ne_of_gt ha.1⟩)
    · exact mem_union_left _ (sieveP_mem_PA.mpr ⟨hle, hp, hqa, hqN⟩)
  · intro hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨hle, hp, -, hqN⟩ := sieveP_mem_PA.mp hq
      exact sieveP_mem_PA.mpr ⟨hle, hp, hp.not_dvd_one, hqN⟩
    · obtain ⟨hp, hqa, -⟩ := Nat.mem_primeFactors.mp hq
      exact sieveP_mem_PA.mpr ⟨Nat.le_floor (ha.2.2.2 q hq), hp, hp.not_dvd_one,
        fun hqN => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hqa hqN ha.2.1⟩

private theorem density_identity (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hd : Far N d) (ha : Smooth N a) :
    V2 zeta N (d * a) * (a.totient : ℝ) = V2 zeta N 1 * (a : ℝ) := by
  have hφ : (a.totient : ℝ) = (a : ℝ) * ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hrat : ((a.totient : ℚ) : ℝ) =
        (((a : ℚ) * ∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [Nat.totient_eq_mul_prod_factors]
    push_cast at hrat
    simpa only [one_div] using hrat
  obtain ⟨heq, hdisj⟩ := primes_partition hN E hd ha
  unfold V2
  rw [heq, prod_union hdisj, hφ]
  ring

private theorem multiples (hd : Far N d) (ha : Smooth N a) (hda : d.Coprime a)
    (J : Finset ℕ) (c : ℕ → ℝ) :
    avg N (weight N d J c) (Unmark.hit a) =
      (d : ℝ) * lg N / (N : ℝ) * ∑ h ∈ J, c h * count N (d * a) h := by
  let F := fun n : ℕ => sifted N J c (N - n)
  have hprod : ∀ n : ℕ, d * a ∣ n ↔ d ∣ n ∧ a ∣ n := fun n =>
    ⟨fun h => ⟨(Nat.dvd_mul_right _ _).trans h, (Nat.dvd_mul_left _ _).trans h⟩,
      fun h => hda.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  calc
    _ = (d : ℝ) * lg N / (N : ℝ) *
        ∑ n ∈ (Icc 1 (N - 1)).filter (fun n => d * a ∣ n), F n := by
      rw [avg, sum_filter, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold weight Unmark.hit
      by_cases hdn : d ∣ n <;> by_cases han : a ∣ n <;> simp [F, hprod, hdn, han]
    _ = _ := by
      rw [productSieve_multiples (Nat.mul_pos hd.1 ha.1) le_rfl F]
      simp only [Nat.sub_self, Nat.zero_div, zero_add]
      congr 1
      unfold count localSum
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m _ => ?_
      dsimp only [F, sifted]
      by_cases hr : ∀ q ∈ (N - d * a * m).primeFactors, zz zeta N < (q : ℝ)
      · rw [ite_eq_left hr, sievePoly]
        refine sum_congr rfl fun h _ => ?_
        by_cases hh : h ∣ N - d * a * m
        · rw [ite_eq_left hh, ite_eq_left ⟨hh, hr⟩, mul_one]
        · have hno : ¬ (h ∣ N - d * a * m ∧
              ∀ q ∈ (N - d * a * m).primeFactors, zz zeta N < (q : ℝ)) :=
            fun hcond => hh hcond.1
          rw [ite_eq_right hh, ite_eq_right hno, mul_zero]
      · rw [ite_eq_right hr]
        symm
        refine sum_eq_zero fun h _ => ?_
        have hno : ¬ (h ∣ N - d * a * m ∧
            ∀ q ∈ (N - d * a * m).primeFactors, zz zeta N < (q : ℝ)) :=
          fun hcond => hr hcond.2
        rw [ite_eq_right hno, mul_zero]

private theorem rounding (N : ℕ) (hM : 1 ≤ M) :
    |(((N - 1) / M : ℕ) : ℝ) - (N : ℝ) / M| ≤ 1 := by
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlow : (((N - 1) / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
    apply (le_div_iff₀ hM0).mpr
    exact_mod_cast (Nat.div_mul_le_self (N - 1) M).trans (Nat.sub_le N 1)
  have hhigh : (N : ℝ) / M ≤ (((N - 1) / M : ℕ) : ℝ) + 1 := by
    have h1 : N - 1 < ((N - 1) / M + 1) * M :=
      (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
    have h2 : N ≤ ((N - 1) / M + 1) * M := by omega
    apply (div_le_iff₀ hM0).mpr
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- Use N divided by M throughout, absorbing the endpoint error only once. -/
private theorem count_error (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hM : 1 ≤ M) (hMN : M.Coprime N) (hMh : M.Coprime h)
    (hh : 1 ≤ h) (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ)) :
    |count N M h - (N : ℝ) / M * V2 zeta N M / h| ≤
      (N : ℝ) / M / lg N ^ 13 / h + 2 * (N : ℝ) ^ (1 / 100 : ℝ) := by
  have hhN := rough_coprime (h := h) hN E (fun q hp hqh =>
    hhp q (Nat.mem_primeFactors.mpr ⟨hp, hqh, Nat.ne_of_gt hh⟩))
  have hr : M * ((N - 1) / M) < N :=
    (Nat.mul_div_le _ _).trans_lt (Nat.sub_lt (by have := hN.large; omega) (by decide))
  have hcount := sieve_product_interval E hN hM hMN hMh hh hhN hhp le_rfl
    (Nat.succ_pos ((N - 1) / M)) hr
  rw [Nat.add_sub_cancel] at hcount
  have hV := sieve_product_density N M
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hround : |(((N - 1) / M : ℕ) : ℝ) / h * V2 zeta N M -
      (N : ℝ) / M * V2 zeta N M / h| ≤ 1 := by
    rw [show (((N - 1) / M : ℕ) : ℝ) / h * V2 zeta N M -
        (N : ℝ) / M * V2 zeta N M / h =
        ((((N - 1) / M : ℕ) : ℝ) - (N : ℝ) / M) * (V2 zeta N M / h) by ring,
      abs_mul, abs_of_nonneg (div_nonneg hV.1 (Nat.cast_nonneg h))]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (zero_lt_one.trans_le hh1)).mpr (hV.2.trans hh1))).trans (rounding N hM)
  have hsplit : (N : ℝ) / ((M : ℝ) * h * lg N ^ 13) = (N : ℝ) / M / lg N ^ 13 / h := by
    rw [div_div, div_div]
    congr 1
    ring
  rw [hsplit] at hcount
  refine (abs_sub_le _ _ _).trans ((add_le_add hcount hround).trans ?_)
  linarith [Real.one_le_rpow hN.one_le (by norm_num : (0 : ℝ) ≤ 1 / 100)]

private theorem polynomial_error (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hd : Far N d) (ha : Smooth N a) (hb : SelbergBound C N J c) :
    |(∑ h ∈ J, c h * count N (d * a) h) -
      (N : ℝ) / ((d * a : ℕ) : ℝ) * V2 zeta N (d * a) * (∑ h ∈ J, c h / (h : ℝ))| ≤
      (N : ℝ) / ((d * a : ℕ) : ℝ) / lg N ^ 13 * (1 + lg N) ^ 4 +
        2 * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
  let M := d * a
  let X := (N : ℝ) / (M : ℝ) / lg N ^ 13
  let Y := 2 * (N : ℝ) ^ (1 / 100 : ℝ)
  have hMN : M.Coprime N := (rough_coprime hN E (far_rough hN E hd)).mul_left ha.2.1
  have hX : 0 ≤ X := by dsimp [X]; have := hN.log_pos; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ J, (X * (|c h| / (h : ℝ)) + Y * |c h|) := by
      refine sum_le_sum fun h hj => ?_
      obtain ⟨hh, hsmall, hhp⟩ := hb.1 h hj
      have hdh := far_coprime hd hh (hsmall.trans
        (Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num : (1 / 20 : ℝ) ≤ 1 / 10)))
      have hah := sieveM_coprime_smooth_rough ha.1 hh ha.2.2.2 hhp
      have hcnt := count_error hN E (Nat.mul_pos hd.1 ha.1) hMN (hdh.mul_left hah) hh hhp
      calc
        _ = |c h| * |count N M h - (N : ℝ) / M * V2 zeta N M / h| := by
          rw [← abs_mul]
          congr 1
          dsimp only [M]
          ring
        _ ≤ |c h| * (X / h + Y) := mul_le_mul_of_nonneg_left hcnt (abs_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hb.2.2.2.2.1 hX)
        (mul_le_mul_of_nonneg_left hb.2.2.2.1 hY)

private theorem log_error {L : ℝ} (ht : 0 < t) (hL : 1 ≤ L) (hlarge : 32 / t ≤ L) :
    L / L ^ 13 * (1 + L) ^ 4 ≤ t / 2 := by
  have hL0 := zero_lt_one.trans_le hL
  calc
    _ ≤ L / L ^ 13 * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity)
    _ = 16 / L ^ 8 := by field_simp; ring
    _ ≤ 16 / L := div_le_div_of_nonneg_left (by norm_num) hL0
      (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 8))
    _ ≤ _ := by
      rw [div_le_iff₀ hL0]
      linarith [(div_le_iff₀ ht).mp hlarge]

private theorem budget (hN : Dyadic N) (hd : Far N d) (ha : Smooth N a)
    (ht : 0 < t) (hL : 1 ≤ lg N) (hlarge : 32 / t ≤ lg N)
    (hpower : 2 * (N : ℝ) ^ (39 / 50 : ℝ) * lg N ≤ t / 2 * (N : ℝ)) :
    ((d * a : ℕ) : ℝ) * lg N / (N : ℝ) *
      ((N : ℝ) / ((d * a : ℕ) : ℝ) / lg N ^ 13 * (1 + lg N) ^ 4 +
        2 * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) ≤ t := by
  have hM : 0 < ((d * a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd.1 ha.1)
  have hN0 := hN.pos
  have hL0 := hN.log_pos
  have hprod : ((d * a : ℕ) : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) ≤
      (N : ℝ) ^ (39 / 50 : ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (N : ℝ) ^ (7 / 10 : ℝ) * (N : ℝ) ^ (1 / 50 : ℝ) *
          (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hd.2.1 ha.2.2.1 (Nat.cast_nonneg a) (by positivity)) (by positivity))
          (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        norm_num
  rw [mul_add]
  refine le_trans ?_ (add_halves t).le
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (log_error ht hL hlarge)
    field_simp
  · calc
      _ = 2 * (((d * a : ℕ) : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) *
          (N : ℝ) ^ (1 / 20 : ℝ)) * lg N / (N : ℝ) := by ring
      _ ≤ 2 * (N : ℝ) ^ (39 / 50 : ℝ) * lg N / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by norm_num)) hL0.le) hN0.le
      _ ≤ _ := (div_le_iff₀ hN0).mpr hpower

private theorem normalized (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (J : Finset ℕ) (c : ℕ → ℝ) (hd : Far N d) (ha : Smooth N a) :
    (a : ℝ) * (avg N (weight N d J c) (Unmark.hit a) - mainCoeff N J c * Unmark.density a) =
      ((d * a : ℕ) : ℝ) * lg N / (N : ℝ) *
        ((∑ h ∈ J, c h * count N (d * a) h) -
          (N : ℝ) / ((d * a : ℕ) : ℝ) * V2 zeta N (d * a) * (∑ h ∈ J, c h / (h : ℝ))) := by
  have hda := far_coprime hd ha.1 (ha.2.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num : (1 / 50 : ℝ) ≤ 1 / 10)))
  have hφ : 0 < (a.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha.1)
  have hM : 0 < ((d * a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd.1 ha.1)
  have hN0 := hN.pos
  have hV : V2 zeta N (d * a) = V2 zeta N 1 * (a : ℝ) / a.totient :=
    (eq_div_iff hφ.ne').mpr (density_identity hN E hd ha)
  rw [multiples hd ha hda, mainCoeff, Unmark.density, hV, mul_sub, mul_sub]
  congr 1
  · rw [Nat.cast_mul]
    ring
  · field_simp

private theorem tests (hN : Dyadic N) (E : Estimates zeta (1 / 100) 13 N)
    (hb : SelbergBound C N J c) (hd : Far N d) (ht : 0 < t) (hlarge : 32 / t ≤ lg N)
    (hpower : 2 * (N : ℝ) ^ (39 / 50 : ℝ) * lg N ≤ t / 2 * (N : ℝ))
    (a : ℕ) (ha : Smooth N a) :
    |avg N (weight N d J c) (Unmark.hit a) - mainCoeff N J c * Unmark.density a| ≤
      t * Unmark.density a := by
  have ha0 : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.1
  have hφ : 0 < (a.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha.1)
  have hfac : 0 ≤ ((d * a : ℕ) : ℝ) * lg N / (N : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hN.log_pos.le) hN.pos.le
  have hscaled :
      (a : ℝ) * |avg N (weight N d J c) (Unmark.hit a) - mainCoeff N J c * Unmark.density a| ≤ t := by
    rw [← abs_of_pos ha0, ← abs_mul, normalized hN E J c hd ha, abs_mul, abs_of_nonneg hfac]
    exact (mul_le_mul_of_nonneg_left (polynomial_error hN E hd ha hb) hfac).trans
      (budget hN hd ha ht E.log_large hlarge hpower)
  rw [show t * Unmark.density a = t / (a.totient : ℝ) by rw [Unmark.density, mul_one_div]]
  exact ((le_div_iff₀ ha0).mpr (by rw [mul_comm]; exact hscaled)).trans
    (div_le_div_of_nonneg_left ht.le hφ (Nat.cast_le.mpr (Nat.totient_le a)))

end MajorantProof

open MajorantProof

theorem majorant (h : SelbergInput) : MajorantInput := by
  obtain ⟨C, hC, hSel⟩ := h
  refine ⟨C, hC, fun t ht => ?_⟩
  have hlog : Tendsto lg atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscale := scale_budget (by norm_num : (39 / 50 : ℝ) < 1) 1
    (by norm_num : (0 : ℝ) < 2) (half_pos ht)
  have hest := eventually_estimates (by norm_num [zeta] : 0 < zeta)
    (by norm_num [zeta] : zeta < 1) (by norm_num : (0 : ℝ) < 1 / 100) 13
  filter_upwards [hSel, hest, root_lt_window, hlog.eventually_ge_atTop (32 / t), hscale]
    with N hSelN E hroot hlarge hpower
  intro hN d hd
  obtain ⟨J, c, hb⟩ := hSelN hN
  have hz : zz zeta N < eta * (N : ℝ) :=
    ((sieve_product_cutoff E).2.trans (Real.rpow_le_rpow_of_exponent_le hN.one_le
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 2))).trans_lt hroot
  rw [pow_one, Real.rpow_one] at hpower
  exact ⟨mainCoeff N J c, weight N d J c, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2,
    fun n _ => weight_nonneg hN hb d n, dominates hN hb hz d,
    tests hN E hb hd ht hlarge hpower⟩

end
end TriangleDensity.Thin
