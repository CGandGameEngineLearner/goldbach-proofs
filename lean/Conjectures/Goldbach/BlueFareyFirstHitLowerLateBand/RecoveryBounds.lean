import Conjectures.Goldbach.BlueFareyFirstHitLowerLateBand.RecoveryFramework
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows

namespace Conjectures.Goldbach.BlueFareyRecovery

open Finset

private def selbergKernel (x : ℝ) : ℝ := (max (1 - 2 * x) 0) ^ 2

private lemma selbergKernel_nonneg (x : ℝ) : 0 ≤ selbergKernel x := sq_nonneg _

private lemma selbergKernel_antitone : Antitone selbergKernel := by
  intro x y hxy
  unfold selbergKernel
  refine pow_le_pow_left₀ (le_max_right _ _) ?_ 2
  exact max_le_max (by linarith) le_rfl

private lemma selbergKernel_half {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    selbergKernel x = 0 := by
  unfold selbergKernel
  rw [max_eq_right (by linarith : 1 - 2 * x ≤ 0)]
  norm_num

private lemma one_sub_selbergKernel_le_four {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    1 - selbergKernel a ≤ 4 * a := by
  unfold selbergKernel
  rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * a)]
  nlinarith

private lemma rank_two_kernel_le {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hsum : a + b = 1) :
    1 - selbergKernel a - selbergKernel b ≤ 4 * a := by
  have hb : (1 / 2 : ℝ) ≤ b := by linarith
  have hah : a ≤ (1 / 2 : ℝ) := by linarith
  rw [selbergKernel_half hb]
  have h := one_sub_selbergKernel_le_four ha0 hah
  linarith

private lemma rank_three_kernel_le {x y z : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x + y + z = 1) :
    1 - selbergKernel x - selbergKernel y - selbergKernel z +
        selbergKernel (x + y) + selbergKernel (x + z) + selbergKernel (y + z) -
        selbergKernel 1 ≤ 4 * x := by
  have hxhalf : x ≤ (1 / 2 : ℝ) := by linarith
  have hyhalf : y ≤ (1 / 2 : ℝ) := by linarith
  have hK : ∀ {t : ℝ}, t ≤ (1 / 2 : ℝ) → selbergKernel t = (1 - 2 * t) ^ 2 := by
    intro t ht
    unfold selbergKernel
    rw [max_eq_left (by linarith : 0 ≤ 1 - 2 * t)]
  by_cases hz : (1 / 2 : ℝ) ≤ z
  · have hxyhalf : x + y ≤ (1 / 2 : ℝ) := by linarith
    have hxzhalf : (1 / 2 : ℝ) ≤ x + z := by linarith
    have hyzhalf : (1 / 2 : ℝ) ≤ y + z := by linarith
    rw [selbergKernel_half hz, selbergKernel_half hxzhalf,
      selbergKernel_half hyzhalf,
      selbergKernel_half (show (1 / 2 : ℝ) ≤ (1 : ℝ) by norm_num),
      hK hxhalf, hK hyhalf, hK hxyhalf]
    have hmain :
        1 - (1 - 2 * x) ^ 2 - (1 - 2 * y) ^ 2 + (1 - 2 * (x + y)) ^ 2 =
          8 * x * y := by
      ring
    simp only [sub_zero, add_zero, zero_add]
    rw [hmain]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hyhalf)]
  · have hzle : z ≤ (1 / 2 : ℝ) := le_of_not_ge hz
    have hxyhalf : (1 / 2 : ℝ) ≤ x + y := by linarith
    have hxzhalf : (1 / 2 : ℝ) ≤ x + z := by linarith
    have hyzhalf : (1 / 2 : ℝ) ≤ y + z := by linarith
    rw [selbergKernel_half hxyhalf, selbergKernel_half hxzhalf,
      selbergKernel_half hyzhalf,
      selbergKernel_half (show (1 / 2 : ℝ) ≤ (1 : ℝ) by norm_num),
      hK hxhalf, hK hyhalf, hK hzle]
    nlinarith [hsum, sq_nonneg (y - z), sq_nonneg x]

private lemma sum_divisors_mul {m n : ℕ} (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hmn : Nat.Coprime m n) (f : ℕ → ℝ) :
    (∑ d ∈ (m * n).divisors, f d) =
      ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, f (a * b) := by
  have hbij :
      (∑ x ∈ m.divisors ×ˢ n.divisors, f (x.1 * x.2)) =
        ∑ d ∈ (m * n).divisors, f d := by
    refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors ha)
        (Nat.dvd_of_mem_divisors hb), mul_ne_zero hm0 hn0⟩
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hEq
      exact hmn.mul_injOn_divisors hab hab' hEq
    · intro d hd
      have hd' := hd
      rw [Nat.Coprime.divisors_mul hmn] at hd'
      rcases Finset.mem_map.mp hd' with ⟨x, hx, hxd⟩
      refine ⟨x.1, ?_, hxd⟩
      exact x.2
    · intro x _
      rfl
  have hprod := Finset.sum_product' m.divisors n.divisors (fun a b => f (a * b))
  exact hbij.symm.trans hprod

private lemma primeFactors_card_eq_rank {m : ℕ} (hm : Squarefree m) :
    m.primeFactors.card = Recov.rank m := by
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
    ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne_zero).mp hm)]
  rfl

private lemma divisor_card_eq_two_pow_rank {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ Recov.rank m := by
  have h : m.primeFactors.card = Recov.rank m := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne_zero).mp hm)]
    rfl
  rw [Nat.card_divisors hm.ne_zero, ← h, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp, hp', _⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hm hp hp']

private lemma abs_moebius_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private lemma divisor_sum_bound (m : ℕ) {f : ℕ → ℝ} {t : ℝ}
    (hf : ∀ d ∈ m.divisors, |f d| ≤ t) :
    |∑ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) * f d| ≤
        (m.divisors.card : ℝ) * t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun d hd => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_moebius_le_one d)).trans (hf d hd)

private lemma W_pair_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Recov.W (p * q) ≤
      4 * Real.log (p : ℝ) / Real.log (((p * q : ℕ) : ℝ)) := by
  let a := Real.log (p : ℝ) / Real.log (((p * q : ℕ) : ℝ))
  let b := Real.log (q : ℝ) / Real.log (((p * q : ℕ) : ℝ))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hm1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hlogm : 0 < Real.log (((p * q : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast hm1)
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hlogm.le
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hp0 (by exact_mod_cast hpq.le)) hlogm.le
  have hLpq : Real.log (p : ℝ) + Real.log (q : ℝ) ≠ 0 := by
    rw [← Real.log_mul hp0.ne' hq0.ne']
    simpa [Nat.cast_mul] using hlogm.ne'
  have hsum : a + b = 1 := by
    dsimp [a, b]
    rw [Nat.cast_mul, Real.log_mul hp0.ne' hq0.ne', ← add_div]
    exact div_self hLpq
  have hk := rank_two_kernel_le ha0 hab hsum
  have hmu : ArithmeticFunction.moebius (p * q) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).mpr hpq.ne)]
    rw [ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  have hsumDiv :
      (∑ d ∈ (p * q).divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (max (1 - 2 * Real.log (d : ℝ) /
            Real.log (((p * q : ℕ) : ℝ))) 0) ^ 2) =
        1 - selbergKernel a - selbergKernel b := by
    have hratioNat :
        Real.log (((p * q : ℕ) : ℝ)) /
          Real.log (((p * q : ℕ) : ℝ)) = 1 :=
      div_self hlogm.ne'
    have hratioReal :
        Real.log ((p : ℝ) * (q : ℝ)) /
          Real.log ((p : ℝ) * (q : ℝ)) = 1 := by
      rw [show (p : ℝ) * (q : ℝ) = ((p * q : ℕ) : ℝ) by norm_num]
      exact hratioNat
    rw [sum_divisors_mul hp.ne_zero hq.ne_zero
      ((Nat.coprime_primes hp hq).mpr hpq.ne)]
    simp_rw [mul_div_assoc]
    simp_rw [hq.sum_divisors, hp.sum_divisors]
    dsimp [a, b]
    simp [selbergKernel, hmu, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq, hratioNat, hratioReal]
    ring
  unfold Recov.W
  rw [hsumDiv]
  refine max_le ?_ ?_
  · simpa [a, mul_div_assoc] using hk
  · exact div_nonneg
      (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hp.one_le))) hlogm.le

private lemma W_triple_le {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    Recov.W (p * q * r) ≤
      4 * Real.log (p : ℝ) / Real.log (((p * q * r : ℕ) : ℝ)) := by
  let M := p * q * r
  let L := Real.log (M : ℝ)
  let x := Real.log (p : ℝ) / L
  let y := Real.log (q : ℝ) / L
  let z := Real.log (r : ℝ) / L
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hM1 : 1 < M := by
    have hpq1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
    dsimp [M]
    nlinarith [hpq1, hr.two_le]
  have hlogM : 0 < L := by
    dsimp [L]
    exact Real.log_pos (by exact_mod_cast hM1)
  have hcastM : (M : ℝ) = (p : ℝ) * (q : ℝ) * (r : ℝ) := by
    dsimp [M]
    push_cast
    ring
  have hlog_prod : L = Real.log (p : ℝ) + Real.log (q : ℝ) + Real.log (r : ℝ) := by
    dsimp [L]
    rw [hcastM, Real.log_mul (mul_ne_zero hp0.ne' hq0.ne') hr0.ne',
      Real.log_mul hp0.ne' hq0.ne']
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hlogM.le
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hp0 (by exact_mod_cast hpq.le)) hlogM.le
  have hyz : y ≤ z := by
    dsimp [y, z]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hq0 (by exact_mod_cast hqr.le)) hlogM.le
  have hsum : x + y + z = 1 := by
    dsimp [x, y, z]
    rw [← add_div, ← add_div, ← hlog_prod]
    exact div_self hlogM.ne'
  have hpr : p < r := hpq.trans hqr
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hcop_pr : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr.ne
  have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hcop_pq_r : Nat.Coprime (p * q) r :=
    Nat.coprime_mul_iff_left.mpr ⟨hcop_pr, hcop_qr⟩
  have hmu_pq : ArithmeticFunction.moebius (p * q) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq,
      ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  have hmu_pr : ArithmeticFunction.moebius (p * r) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pr,
      ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hr]
    norm_num
  have hmu_qr : ArithmeticFunction.moebius (q * r) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_qr,
      ArithmeticFunction.moebius_apply_prime hq,
      ArithmeticFunction.moebius_apply_prime hr]
    norm_num
  have hmu_M : ArithmeticFunction.moebius ((p * q) * r) = -1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq_r,
      hmu_pq, ArithmeticFunction.moebius_apply_prime hr]
    norm_num
  have hlog_pq :
      Real.log (((p * q : ℕ) : ℝ)) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hp0.ne' hq0.ne']
  have hlog_pr :
      Real.log (((p * r : ℕ) : ℝ)) = Real.log (p : ℝ) + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hp0.ne' hr0.ne']
  have hlog_qr :
      Real.log (((q * r : ℕ) : ℝ)) = Real.log (q : ℝ) + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hq0.ne' hr0.ne']
  have hratio_p :
      Real.log (p : ℝ) / Real.log (((p * q * r : ℕ) : ℝ)) = x := rfl
  have hratio_q :
      Real.log (q : ℝ) / Real.log (((p * q * r : ℕ) : ℝ)) = y := rfl
  have hratio_r :
      Real.log (r : ℝ) / Real.log (((p * q * r : ℕ) : ℝ)) = z := rfl
  have hratio_pq :
      Real.log (((p * q : ℕ) : ℝ)) /
        Real.log (((p * q * r : ℕ) : ℝ)) = x + y := by
    rw [hlog_pq]
    exact add_div _ _ _
  have hratio_pr :
      Real.log (((p * r : ℕ) : ℝ)) /
        Real.log (((p * q * r : ℕ) : ℝ)) = x + z := by
    rw [hlog_pr]
    exact add_div _ _ _
  have hratio_qr :
      Real.log (((q * r : ℕ) : ℝ)) /
        Real.log (((p * q * r : ℕ) : ℝ)) = y + z := by
    rw [hlog_qr]
    exact add_div _ _ _
  have hratio_M :
      Real.log (((p * q * r : ℕ) : ℝ)) /
        Real.log (((p * q * r : ℕ) : ℝ)) = 1 :=
    div_self (by dsimp [L] at hlogM; exact hlogM.ne')
  have hratio_one :
      Real.log (1 : ℝ) / Real.log (((p * q * r : ℕ) : ℝ)) = 0 := by
    simp
  have hdivsum :
      (∑ d ∈ M.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          (max (1 - 2 * Real.log (d : ℝ) / Real.log (M : ℝ)) 0) ^ 2) =
        1 - selbergKernel x - selbergKernel y - selbergKernel z +
          selbergKernel (x + y) + selbergKernel (x + z) + selbergKernel (y + z) -
          selbergKernel 1 := by
    dsimp only [M]
    rw [sum_divisors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero hcop_pq_r]
    simp_rw [hr.sum_divisors]
    rw [sum_divisors_mul hp.ne_zero hq.ne_zero hcop_pq]
    simp_rw [hq.sum_divisors, hp.sum_divisors, mul_div_assoc]
    simp only [Nat.mul_one, Nat.one_mul, one_mul]
    simp only [hratio_p, hratio_q, hratio_r, hratio_pq, hratio_pr,
      hratio_qr, hratio_M, hratio_one]
    simp [selbergKernel, ArithmeticFunction.moebius_apply_one,
      hmu_pq, hmu_pr, hmu_qr, hmu_M,
      ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq,
      ArithmeticFunction.moebius_apply_prime hr]
    ring_nf
  have hk := rank_three_kernel_le hx0 hxy hyz hsum
  unfold Recov.W
  rw [hdivsum]
  refine max_le ?_ ?_
  · change
      1 - selbergKernel x - selbergKernel y - selbergKernel z +
          selbergKernel (x + y) + selbergKernel (x + z) +
          selbergKernel (y + z) - selbergKernel 1 ≤
        4 * Real.log (p : ℝ) / Real.log (M : ℝ)
    have hR :
        4 * Real.log (p : ℝ) / Real.log (M : ℝ) = 4 * x := by
      dsimp [x, L]
      rw [mul_div_assoc]
    rw [hR]
    exact hk
  · exact div_nonneg
      (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hp.one_le))) hlogM.le

private lemma W_le_four_minFac_ratio {m : ℕ} (hm : Squarefree m)
    (hk : Recov.rank m = 2 ∨ Recov.rank m = 3) :
    Recov.W m ≤
      4 * Real.log (m.minFac : ℝ) / Real.log (m : ℝ) := by
  rcases hk with hk | hk
  · obtain ⟨p, q, h⟩ :=
      List.length_eq_two.mp (show m.primeFactorsList.length = 2 from hk)
    have hp : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
    have hq : q.Prime :=
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
    have hu := (Nat.primeFactorsList_sorted m).pairwise
    have hv := (Nat.squarefree_iff_nodup_primeFactorsList hm.ne_zero).mp hm
    simp [h] at hu hv
    have hpq : p < q := by omega
    have hmq : m = p * q := by
      simpa [h] using (Nat.prod_primeFactorsList hm.ne_zero).symm
    have hpmin_m : m.minFac = p := by
      have hmem := (Nat.mem_primeFactorsList hm.ne_zero).mpr
        ⟨Nat.minFac_prime (by
          rw [hmq]
          nlinarith [hp.two_le, hq.two_le]),
          Nat.minFac_dvd m⟩
      have hle0 : Nat.minFac (p * q) ≤ p :=
        Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
      have hle : m.minFac ≤ p := by simpa [hmq] using hle0
      simp [h] at hmem
      omega
    have hpmin : Nat.minFac (p * q) = p := by simpa [hmq] using hpmin_m
    rw [hmq, hpmin]
    exact W_pair_le hp hq hpq
  · obtain ⟨p, q, r, h⟩ :=
      List.length_eq_three.mp (show m.primeFactorsList.length = 3 from hk)
    have hp : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
    have hq : q.Prime :=
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
    have hr : r.Prime :=
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
    have hu := (Nat.primeFactorsList_sorted m).pairwise
    have hv := (Nat.squarefree_iff_nodup_primeFactorsList hm.ne_zero).mp hm
    have hpList := Nat.prod_primeFactorsList hm.ne_zero
    simp [h, mul_assoc] at hu hv hpList
    have hpq : p < q := by omega
    have hqr : q < r := by omega
    have hmq : m = p * q * r := by
      rw [← hpList, mul_assoc]
    have hpmin_m : m.minFac = p := by
      have hmem := (Nat.mem_primeFactorsList hm.ne_zero).mpr
        ⟨Nat.minFac_prime (by
          have hpq2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
          have hm1 : 1 < p * q * r := by nlinarith [hpq2, hr.two_le]
          rw [hmq]
          omega),
          Nat.minFac_dvd m⟩
      have hpdiv : p ∣ p * q * r := ⟨q * r, by ring⟩
      have hle0 : Nat.minFac (p * q * r) ≤ p :=
        Nat.minFac_le_of_dvd hp.two_le hpdiv
      have hle : m.minFac ≤ p := by simpa [hmq] using hle0
      simp [h] at hmem
      omega
    have hpmin : Nat.minFac (p * q * r) = p := by simpa [hmq] using hpmin_m
    rw [hmq, hpmin]
    exact W_triple_le hp hq hr hpq hqr

private lemma intervalIntegral_rpow_neg_half (a b : ℝ) :
    (∫ x in a..b, x ^ (-(1 / 2 : ℝ))) =
      2 * (Real.sqrt b - Real.sqrt a) := by
  calc
    (∫ x in a..b, x ^ (-(1 / 2 : ℝ)))
        = (b ^ (-(1 / 2 : ℝ) + 1) - a ^ (-(1 / 2 : ℝ) + 1)) /
            (-(1 / 2 : ℝ) + 1) :=
          integral_rpow (a := a) (b := b)
            (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    _ = 2 * (Real.sqrt b - Real.sqrt a) := by
          rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num]
          rw [Real.sqrt_eq_rpow b, Real.sqrt_eq_rpow a]
          norm_num
          ring

private lemma inner_layer_integral_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) :
    (∫ y in Set.Icc (max x 0) (min ((1 - x) / 2) 1),
      x / (y * (1 - x - y))) ≤ 6 * Real.sqrt x := by
  by_cases hxzero : x = 0
  · subst x
    simp
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
  have hxup : x ≤ (1 - x) / 2 := by linarith
  rw [max_eq_left hx0, min_eq_left (by linarith : (1 - x) / 2 ≤ 1),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxup]
  let b := (1 - x) / 2
  have hfcont : ContinuousOn (fun y : ℝ => x / (y * (1 - x - y)))
      (Set.Icc x b) := by
    apply continuousOn_const.div
    · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    · intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le hxpos hy.1
      have hyb : y ≤ (1 - x) / 2 := by simpa [b] using hy.2
      have hgap : 0 < 1 - x - y := by nlinarith [hx, hyb]
      exact ne_of_gt (mul_pos hy0 hgap)
  have hpowcont : ContinuousOn (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) (Set.Icc x b) := by
    refine continuousOn_id.rpow_const ?_
    intro y hy
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hxpos hy.1))
  have hgcont : ContinuousOn
      (fun y : ℝ => (3 * Real.sqrt x) * y ^ (-(1 / 2 : ℝ))) (Set.Icc x b) :=
    continuousOn_const.mul hpowcont
  have hfint : IntervalIntegrable (fun y : ℝ => x / (y * (1 - x - y)))
      MeasureTheory.volume x b := hfcont.intervalIntegrable_of_Icc hxup
  have hgint : IntervalIntegrable
      (fun y : ℝ => (3 * Real.sqrt x) * y ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume x b := hgcont.intervalIntegrable_of_Icc hxup
  have hle : ∀ y ∈ Set.Icc x b,
      x / (y * (1 - x - y)) ≤
        (3 * Real.sqrt x) * y ^ (-(1 / 2 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hxpos hy.1
    have hyb : y ≤ (1 - x) / 2 := by simpa [b] using hy.2
    have hgap : (1 / 3 : ℝ) ≤ 1 - x - y := by nlinarith [hx, hyb]
    have hsqrtxy : Real.sqrt x * Real.sqrt y ≤ y := by
      have hsq : (Real.sqrt x * Real.sqrt y) ^ 2 ≤ y ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hy0.le]
        nlinarith [hy.1]
      exact (sq_le_sq₀
        (mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
        hy0.le).mp hsq
    have hleft : Real.sqrt x * (Real.sqrt x * Real.sqrt y) ≤ Real.sqrt x * y :=
      mul_le_mul_of_nonneg_left hsqrtxy (Real.sqrt_nonneg x)
    have hleft' : x * Real.sqrt y ≤ Real.sqrt x * y := by
      calc
        x * Real.sqrt y = (Real.sqrt x * Real.sqrt x) * Real.sqrt y := by
          rw [Real.mul_self_sqrt hx0]
        _ = Real.sqrt x * (Real.sqrt x * Real.sqrt y) := by ring
        _ ≤ Real.sqrt x * y := hleft
    have hthree : (1 : ℝ) ≤ 3 * (1 - x - y) := by linarith
    have hy_le : y ≤ 3 * y * (1 - x - y) := by
      calc
        y = y * 1 := by ring
        _ ≤ y * (3 * (1 - x - y)) :=
          mul_le_mul_of_nonneg_left hthree hy0.le
        _ = 3 * y * (1 - x - y) := by ring
    have hright : Real.sqrt x * y ≤
        3 * Real.sqrt x * (y * (1 - x - y)) := by
      have := mul_le_mul_of_nonneg_left hy_le (Real.sqrt_nonneg x)
      nlinarith
    have hyrpow : y ^ (-(1 / 2 : ℝ)) = (Real.sqrt y)⁻¹ := by
      rw [Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
    rw [hyrpow, show (3 * Real.sqrt x) * (Real.sqrt y)⁻¹ =
      3 * Real.sqrt x / Real.sqrt y by rw [div_eq_mul_inv],
      div_le_div_iff₀ (mul_pos hy0 (by linarith)) (Real.sqrt_pos.2 hy0)]
    nlinarith
  have hmono := intervalIntegral.integral_mono_on hxup hfint hgint hle
  calc
    (∫ y in x..b, x / (y * (1 - x - y)))
        ≤ ∫ y in x..b, (3 * Real.sqrt x) * y ^ (-(1 / 2 : ℝ)) := hmono
    _ = (3 * Real.sqrt x) *
          ∫ y in x..b, y ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul]
    _ = 6 * Real.sqrt x * (Real.sqrt b - Real.sqrt x) := by
        rw [intervalIntegral_rpow_neg_half]
        ring
    _ ≤ 6 * Real.sqrt x := by
        have hb1 : Real.sqrt b ≤ 1 :=
          Real.sqrt_le_one.mpr (by dsimp [b]; linarith)
        have hdiff : Real.sqrt b - Real.sqrt x ≤ 1 := by
          linarith [Real.sqrt_nonneg x, hb1]
        calc
          6 * Real.sqrt x * (Real.sqrt b - Real.sqrt x)
              ≤ 6 * Real.sqrt x * 1 := by
                exact mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = 6 * Real.sqrt x := by ring

private lemma inner_layer_integral_nonneg (x : ℝ) (hx0 : 0 ≤ x) :
    0 ≤ ∫ y in Set.Icc (max x 0) (min ((1 - x) / 2) 1),
      x / (y * (1 - x - y)) := by
  by_cases hxzero : x = 0
  · subst x
    simp
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
  by_cases hx : x ≤ 1 / 3
  · rw [max_eq_left hx0, min_eq_left (by linarith : (1 - x) / 2 ≤ 1)]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Icc
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hxpos hy.1
    have hgap : 0 < 1 - x - y := by linarith [hy.2, hx]
    exact div_nonneg hx0 (mul_pos hy0 hgap).le
  · have hempty : Set.Icc (max x 0) (min ((1 - x) / 2) 1) = ∅ := by
      rw [max_eq_left hx0, min_eq_left (by linarith : (1 - x) / 2 ≤ 1)]
      exact Set.Icc_eq_empty_of_lt (by linarith)
    rw [hempty]
    simp

private lemma model_layer_integral_le_fourteen {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    (∫ x in Set.Icc η (1 / 2),
      (x / (1 - x) +
        (∫ y in Set.Icc (max x 0) (min ((1 - x) / 2) 1),
          x / (y * (1 - x - y)))) / x) ≤ 14 := by
  let J : ℝ → ℝ := fun x =>
    ∫ y in Set.Icc (max x 0) (min ((1 - x) / 2) 1),
      x / (y * (1 - x - y))
  change (∫ x in Set.Icc η (1 / 2),
    (x / (1 - x) + J x) / x) ≤ 14
  let F : ℝ → ℝ := fun x => (x / (1 - x) + J x) / x
  let G : ℝ → ℝ := fun x => 2 + 6 * x ^ (-(1 / 2 : ℝ))
  have hFnonneg : ∀ x ∈ Set.Icc η (1 / 2), 0 ≤ F x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hη0 hx.1
    have hleft : 0 ≤ x / (1 - x) :=
      div_nonneg hxpos.le (by linarith [hx.2])
    have hright := inner_layer_integral_nonneg x hxpos.le
    exact div_nonneg (add_nonneg hleft hright) hxpos.le
  have hFG : ∀ x ∈ Set.Icc η (1 / 2), F x ≤ G x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hη0 hx.1
    have hxhalf : x ≤ 1 / 2 := hx.2
    have hsplit : F x = 1 / (1 - x) + J x / x := by
      dsimp [F]
      field_simp [hxpos.ne', (by linarith : 1 - x ≠ 0)]
    have hone : 1 / (1 - x) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    by_cases hx3 : x ≤ 1 / 3
    · have hJ := inner_layer_integral_le hxpos.le hx3
      have hJdiv : J x / x ≤ 6 * x ^ (-(1 / 2 : ℝ)) := by
        have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
        have hsqrtne : Real.sqrt x ≠ 0 := ne_of_gt hsqrtpos
        rw [div_le_iff₀ hxpos]
        have hpow : 6 * x ^ (-(1 / 2 : ℝ)) = 6 / Real.sqrt x := by
          rw [Real.rpow_neg hxpos.le, ← Real.sqrt_eq_rpow,
            div_eq_mul_inv]
        rw [hpow]
        calc
          J x ≤ 6 * Real.sqrt x := hJ
          _ = (6 / Real.sqrt x) * x := by
              symm
              calc
                (6 / Real.sqrt x) * x
                    = (6 / Real.sqrt x) *
                        (Real.sqrt x * Real.sqrt x) := by
                      rw [Real.mul_self_sqrt hxpos.le]
                _ = ((6 / Real.sqrt x) * Real.sqrt x) *
                      Real.sqrt x := by ring
                _ = 6 * Real.sqrt x := by
                      rw [div_mul_cancel₀ _ hsqrtne]
      rw [hsplit]
      dsimp [G]
      exact add_le_add hone hJdiv
    · have hx3' : 1 / 3 < x := lt_of_not_ge hx3
      have hempty : Set.Icc (max x 0) (min ((1 - x) / 2) 1) = ∅ := by
        rw [max_eq_left hxpos.le, min_eq_left (by linarith : (1 - x) / 2 ≤ 1)]
        exact Set.Icc_eq_empty_of_lt (by linarith)
      have hJzero : J x = 0 := by
        dsimp [J]
        rw [hempty]
        simp
      rw [hsplit, hJzero]
      have hpow : 0 ≤ 6 * x ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hxpos.le _)
      dsimp [G]
      simp only [zero_div, add_zero]
      linarith
  have hrpowcont : ContinuousOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      (Set.Icc η (1 / 2)) := by
    refine continuousOn_id.rpow_const ?_
    intro x hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hη0 hx.1))
  have hGcont : ContinuousOn G (Set.Icc η (1 / 2)) := by
    dsimp [G]
    exact continuousOn_const.add (continuousOn_const.mul hrpowcont)
  have hGint : MeasureTheory.IntegrableOn G (Set.Icc η (1 / 2))
      MeasureTheory.volume :=
    hGcont.integrableOn_Icc
  have hmono : (∫ x in Set.Icc η (1 / 2), F x) ≤
      ∫ x in Set.Icc η (1 / 2), G x :=
    MeasureTheory.setIntegral_mono_of_nonneg hFnonneg hFG hGint
  have hpowint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume η (1 / 2) := hrpowcont.intervalIntegrable_of_Icc hη
  have hsixint : IntervalIntegrable
      (fun x : ℝ => 6 * x ^ (-(1 / 2 : ℝ))) MeasureTheory.volume η (1 / 2) :=
    hpowint.const_mul 6
  calc
    (∫ x in Set.Icc η (1 / 2), F x)
        ≤ ∫ x in Set.Icc η (1 / 2), G x := hmono
    _ = ∫ x in η..(1 / 2), G x := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hη]
    _ = 2 * (1 / 2 - η) + 6 * (2 * Real.sqrt (1 / 2) - 2 * Real.sqrt η) := by
        dsimp [G]
        rw [intervalIntegral.integral_add intervalIntegrable_const hsixint,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          intervalIntegral_rpow_neg_half]
        norm_num
        ring
    _ ≤ 14 := by
        have hs : Real.sqrt (1 / 2) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
        have hηs : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
        nlinarith [hη0.le]

private noncomputable def roughLayerP (η : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun p : ℕ =>
    p.Prime ∧ ¬ p ∣ N ∧ (N : ℝ) ^ η ≤ p ∧ p ^ 2 ≤ N)

private noncomputable def roughLayerA (η : ℝ) (N p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun n : ℕ =>
    n.minFac = p ∧ n.Coprime N ∧ Squarefree n ∧
      (N : ℝ) ≤ n * (Real.log (N : ℝ)) ^ 3 ∧
      (N : ℝ) ≤ (N - n : ℕ) * (Real.log (N : ℝ)) ^ 3 ∧
      (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3))

private lemma roughLayerV_eq {η : ℝ} {N p n : ℕ}
    (hp : p ∈ roughLayerP η N) (hn : n ∈ roughLayerA η N p) :
    (let L := Real.log (N : ℝ)
     let X := fun d : ℕ => Real.log (d : ℝ) / L
     let y := X (n / p).minFac
     if n.primeFactors.card = 2 then X p
     else if 0 ≤ y ∧ y ≤ 1 then X p else 0) =
      Real.log (p : ℝ) / Real.log (N : ℝ) := by
  dsimp only
  rcases Finset.mem_filter.mp hn with ⟨hnIco, hnmin, _, _, _, _, _⟩
  rcases Finset.mem_filter.mp hp with ⟨_, hpPrime, _, _, _⟩
  by_cases htwo : n.primeFactors.card = 2
  · simp [htwo]
  · have hnIco' := Finset.mem_Ico.mp hnIco
    have hnpos : 0 < n := by omega
    have hpLeN : p ≤ n := by
      rw [← hnmin]
      exact Nat.minFac_le hnpos
    have hquotpos : 0 < n / p := Nat.div_pos hpLeN hpPrime.pos
    have hdpos : 0 < (n / p).minFac := Nat.minFac_pos _
    have hdN : (n / p).minFac ≤ N := by
      exact (Nat.minFac_le hquotpos).trans
        ((Nat.div_le_self n p).trans (Nat.le_of_lt hnIco'.2))
    have hlogNpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogd0 : 0 ≤ Real.log (((n / p).minFac : ℕ) : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ (n / p).minFac by omega))
    have hlogdN :
        Real.log (((n / p).minFac : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      exact Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hdN)
    have hy0 : 0 ≤ Real.log (((n / p).minFac : ℕ) : ℝ) /
        Real.log (N : ℝ) := div_nonneg hlogd0 hlogNpos.le
    have hy1 : Real.log (((n / p).minFac : ℕ) : ℝ) /
        Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogNpos]
      exact hlogdN
    simp [htwo, hy0, hy1]

private lemma roughLayerB_eq {η : ℝ} {N p : ℕ}
    (hp : p ∈ roughLayerP η N) :
    Real.log (N : ℝ) / (N : ℝ) *
        ∑ n ∈ (roughLayerA η N p).filter
          (fun n : ℕ => (n : ℝ) ≤ (1 : ℝ) * (N : ℝ)),
          (let L := Real.log (N : ℝ)
           let X := fun d : ℕ => Real.log (d : ℝ) / L
           let y := X (n / p).minFac
           if n.primeFactors.card = 2 then X p
           else if 0 ≤ y ∧ y ≤ 1 then X p else 0) =
      Real.log (N : ℝ) / (N : ℝ) *
        ∑ n ∈ roughLayerA η N p, Real.log (p : ℝ) / Real.log (N : ℝ) := by
  congr 1
  have hfilt :
      (roughLayerA η N p).filter
          (fun n : ℕ => (n : ℝ) ≤ (1 : ℝ) * (N : ℝ)) =
        roughLayerA η N p := by
    apply Finset.filter_true_of_mem
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIco, _⟩
    have hnN := (Finset.mem_Ico.mp hnIco).2
    norm_num
    exact_mod_cast hnN.le
  rw [hfilt]
  exact Finset.sum_congr rfl fun n hn => roughLayerV_eq hp hn

private noncomputable def roughLayerJ (x : ℝ) : ℝ :=
  ∫ y in Set.Icc (max x 0) (min ((1 - x) / 2) 1),
    x / (y * (1 - x - y))

private lemma roughLayerU_eq_biUnion (η : ℝ) (N : ℕ) :
    Recov.U η N =
      (roughLayerP η N).biUnion (roughLayerA η N) := by
  ext n
  constructor
  · intro hn
    rcases Finset.mem_filter.mp hn with ⟨hnA, hnrank⟩
    rcases Finset.mem_filter.mp hnA with
      ⟨hnIco, hsq, hcop, hwin₁, hwin₂, hminLower⟩
    have hnIco' := Finset.mem_Ico.mp hnIco
    have hnpos : 0 < n := by omega
    let p := n.minFac
    have hpPrime : p.Prime := by
      dsimp [p]
      exact Nat.minFac_prime (by omega : n ≠ 1)
    have hpDvd : p ∣ n := by
      dsimp [p]
      exact Nat.minFac_dvd n
    have hpLe : p ≤ n := by
      dsimp [p]
      exact Nat.minFac_le hnpos
    have hpIco : p ∈ Finset.Ico 2 N :=
      Finset.mem_Ico.mpr ⟨hpPrime.two_le, hpLe.trans_lt hnIco'.2⟩
    have hpNotDvd : ¬ p ∣ N := by
      intro hpN
      have hpGcd : p ∣ Nat.gcd n N := Nat.dvd_gcd hpDvd hpN
      rw [hcop.gcd_eq_one] at hpGcd
      exact hpPrime.not_dvd_one hpGcd
    have hnotPrime : ¬ n.Prime := by
      intro hnPrime
      have hlist : n.primeFactorsList = [n] := Nat.primeFactorsList_prime hnPrime
      have hlen : Recov.rank n = 1 := by simp [Recov.rank, hlist]
      rcases hnrank with h2 | h3
      · omega
      · omega
    have hpSq : p ^ 2 ≤ N := by
      have hsqLe : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hnpos hnotPrime
      exact hsqLe.trans (Nat.le_of_lt hnIco'.2)
    have hpP : p ∈ roughLayerP η N := by
      apply Finset.mem_filter.mpr
      exact ⟨hpIco, hpPrime, hpNotDvd, hminLower, hpSq⟩
    have hnA' : n ∈ roughLayerA η N p := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_, hcop, hsq, hwin₁, hwin₂, ?_⟩
      · exact Finset.mem_Ico.mpr ⟨by omega, hnIco'.2⟩
      · rfl
      · rw [primeFactors_card_eq_rank hsq]
        exact hnrank
    exact Finset.mem_biUnion.mpr ⟨p, hpP, hnA'⟩
  · intro hn
    rcases Finset.mem_biUnion.mp hn with ⟨p, hpP, hnA⟩
    rcases Finset.mem_filter.mp hpP with
      ⟨_, hpPrime, _, hpLower, _⟩
    rcases Finset.mem_filter.mp hnA with
      ⟨hnIco, hnmin, hcop, hsq, hwin₁, hwin₂, hcard⟩
    have hnIco' := Finset.mem_Ico.mp hnIco
    have hnpos : 0 < n := by omega
    have hpDvd : p ∣ n := by
      rw [← hnmin]
      exact Nat.minFac_dvd n
    have hpLe : p ≤ n := Nat.le_of_dvd hnpos hpDvd
    have hnTwo : 2 ≤ n := hpPrime.two_le.trans hpLe
    have hnIcoTwo : n ∈ Finset.Ico 2 N :=
      Finset.mem_Ico.mpr ⟨hnTwo, hnIco'.2⟩
    have hminLower : (N : ℝ) ^ η ≤ n.minFac := by
      rw [hnmin]
      exact hpLower
    have hnA : n ∈ Recov.A η N := by
      apply Finset.mem_filter.mpr
      exact ⟨hnIcoTwo, hsq, hcop, hwin₁, hwin₂, hminLower⟩
    have hnRank : Recov.rank n = 2 ∨ Recov.rank n = 3 := by
      rw [← primeFactors_card_eq_rank hsq]
      exact hcard
    exact Finset.mem_filter.mpr ⟨hnA, hnRank⟩

private lemma roughLayerSum_eq (η : ℝ) (N : ℕ) :
    (∑ n ∈ Recov.U η N, Real.log (n.minFac : ℝ) / Real.log (N : ℝ)) =
      ∑ p ∈ roughLayerP η N,
        ∑ n ∈ roughLayerA η N p,
          Real.log (p : ℝ) / Real.log (N : ℝ) := by
  rw [roughLayerU_eq_biUnion]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hnmin, _, _, _, _, _⟩
    rw [hnmin]
  · intro p _ q _ hpq
    refine Finset.disjoint_left.mpr ?_
    intro n hnp hnq
    rcases Finset.mem_filter.mp hnp with ⟨_, hpmin, _, _, _, _, _⟩
    rcases Finset.mem_filter.mp hnq with ⟨_, hqmin, _, _, _, _, _⟩
    exact hpq (hpmin.symm.trans hqmin)

private lemma roughLayerDistribution :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
        |(Real.log (N : ℝ) / (N : ℝ)) *
            (∑ p ∈ roughLayerP η N,
              ∑ n ∈ roughLayerA η N p,
                Real.log (p : ℝ) / Real.log (N : ℝ)) -
          (∫ x in Set.Icc η (1 / 2),
            (x / (1 - x) + roughLayerJ x) / x)| ≤
          2 * C / (η ^ 3 * Real.log (N : ℝ)) := by
  obtain ⟨C, hC, N₀, hrough⟩ :=
    Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN hN2 η hη0 hηhalf
  have hdist := hrough N hN hN2 η 1 hη0 hηhalf (by norm_num)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let W : ℝ → ℝ := fun x => x
  let a : ℝ → ℝ := fun _ => 0
  let b : ℝ → ℝ := fun _ => 1
  let R : ℝ → ℝ → ℝ := fun x _ => x
  have hcond :
      ∀ x ∈ I, |W x| ≤ 1 ∧ a x ∈ I ∧ b x ∈ I ∧
        (∀ y ∈ I, |R x y| ≤ 1) ∧
        (∀ y ∈ I, ∀ v ∈ I, |R x y - R x v| ≤ 1 * |y - v|) := by
    intro x hx
    have hxnonneg : 0 ≤ x := hx.1
    have hxone : x ≤ 1 := hx.2
    refine ⟨?_, by norm_num [I, a], by norm_num [I, b], ?_, ?_⟩
    · simpa [W, abs_of_nonneg hxnonneg] using hxone
    · intro y hy
      simpa [R, W, abs_of_nonneg hxnonneg] using hxone
    · intro y hy v hv
      simp [R]
  have hbase := hdist W a b R hcond
  have hlipW : ∀ x ∈ I, ∀ u ∈ I, |W x - W u| ≤ 1 * |x - u| := by
    intro x hx u hu
    simp [W]
  have hlipa : ∀ x ∈ I, ∀ u ∈ I, |a x - a u| ≤ 1 * |x - u| := by
    intro x hx u hu
    simp [a]
  have hlipb : ∀ x ∈ I, ∀ u ∈ I, |b x - b u| ≤ 1 * |x - u| := by
    intro x hx u hu
    simp [b]
  have hlipR : ∀ y ∈ I, ∀ x ∈ I, ∀ u ∈ I,
      |R x y - R u y| ≤ 1 * |x - u| := by
    intro y hy x hx u hu
    simp [R]
  have hAt1 := hbase.2 hlipW hlipa hlipb hlipR 1 (by norm_num)
  have hsum :
      (∑ p ∈ roughLayerP η N,
        Real.log (N : ℝ) / (N : ℝ) *
          ∑ n ∈ (roughLayerA η N p).filter
            (fun n : ℕ => (n : ℝ) ≤ (1 : ℝ) * (N : ℝ)),
            (let L := Real.log (N : ℝ)
             let X := fun d : ℕ => Real.log (d : ℝ) / L
             let y := X (n / p).minFac
             if n.primeFactors.card = 2 then X p
             else if 0 ≤ y ∧ y ≤ 1 then X p else 0)) =
        Real.log (N : ℝ) / (N : ℝ) *
          ∑ p ∈ roughLayerP η N,
            ∑ n ∈ roughLayerA η N p,
              Real.log (p : ℝ) / Real.log (N : ℝ) := by
    calc
      (∑ p ∈ roughLayerP η N,
        Real.log (N : ℝ) / (N : ℝ) *
          ∑ n ∈ (roughLayerA η N p).filter
            (fun n : ℕ => (n : ℝ) ≤ (1 : ℝ) * (N : ℝ)),
            (let L := Real.log (N : ℝ)
             let X := fun d : ℕ => Real.log (d : ℝ) / L
             let y := X (n / p).minFac
             if n.primeFactors.card = 2 then X p
             else if 0 ≤ y ∧ y ≤ 1 then X p else 0))
          = ∑ p ∈ roughLayerP η N,
              Real.log (N : ℝ) / (N : ℝ) *
                ∑ n ∈ roughLayerA η N p,
                  Real.log (p : ℝ) / Real.log (N : ℝ) := by
            exact Finset.sum_congr rfl fun p hp => roughLayerB_eq hp
      _ = Real.log (N : ℝ) / (N : ℝ) *
          ∑ p ∈ roughLayerP η N,
            ∑ n ∈ roughLayerA η N p,
              Real.log (p : ℝ) / Real.log (N : ℝ) := by
            rw [Finset.mul_sum]
  have hmain :
      |(Real.log (N : ℝ) / (N : ℝ)) *
          (∑ p ∈ roughLayerP η N,
            ∑ n ∈ roughLayerA η N p,
              Real.log (p : ℝ) / Real.log (N : ℝ)) -
        ∫ x in Set.Icc η (1 / 2),
          (x / (1 - x) + roughLayerJ x) / x| ≤
        C * (1 + 1) / (η ^ 3 * Real.log (N : ℝ)) := by
    rw [← hsum]
    simpa [I, W, a, b, R, roughLayerP, roughLayerA, roughLayerJ,
      mul_assoc] using hAt1
  simpa [mul_assoc, mul_comm, mul_left_comm,
    show (1 : ℝ) + 1 = 2 by norm_num] using hmain

private lemma exists_nat_log_ge (a : ℝ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → a ≤ Real.log (N : ℝ) := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, a ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop a)
  rcases Filter.eventually_atTop.mp hev with ⟨b, hb⟩
  obtain ⟨K, hK⟩ := exists_nat_gt b
  refine ⟨max K 1, fun N hN => ?_⟩
  have hKN : K ≤ N := (le_max_left K 1).trans hN
  have hbN : b ≤ (N : ℝ) := hK.le.trans (by exact_mod_cast hKN)
  exact hb (N : ℝ) hbN

private lemma W_le_eight_layer_weight {η : ℝ} {N n : ℕ}
    (hn : n ∈ Recov.U η N) (hL : 144 ≤ Real.log (N : ℝ)) :
    Recov.W n ≤
      8 * (Real.log (n.minFac : ℝ) / Real.log (N : ℝ)) := by
  rcases Finset.mem_filter.mp hn with ⟨hnA, hnrank⟩
  rcases Finset.mem_filter.mp hnA with
    ⟨hnIco, hsq, _, hwin, _, _⟩
  have hnIco' := Finset.mem_Ico.mp hnIco
  have hnpos : 0 < n := by omega
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  let L := Real.log (N : ℝ)
  have hlogL : Real.log L ≤ L / 6 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    have hsqrt_ge : (12 : ℝ) ≤ Real.sqrt L := by
      have hsq : (12 : ℝ) ^ 2 ≤ L := by
        have hL' := hL
        norm_num at hL' ⊢
        exact hL'
      calc
        (12 : ℝ) = Real.sqrt ((12 : ℝ) ^ 2) :=
          (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hsq
    have hsq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hLpos.le
    have hsqrt_le : Real.sqrt L ≤ L / 12 := by nlinarith [hsqrt_ge, hsq]
    have hlog_sqrt : Real.log (Real.sqrt L) = Real.log L / 2 :=
      Real.log_sqrt hLpos.le
    have hlog_le : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
      Real.log_le_self hsqrt_nonneg
    linarith
  have hL3pos : 0 < L ^ 3 := pow_pos hLpos 3
  have hratio : (N : ℝ) / L ^ 3 ≤ (n : ℝ) := by
    exact (div_le_iff₀ hL3pos).mpr (by simpa [L] using hwin)
  have hlog_window : Real.log ((N : ℝ) / L ^ 3) ≤ Real.log (n : ℝ) := by
    exact Real.log_le_log (div_pos (by exact_mod_cast (show 0 < N by omega)) hL3pos)
      hratio
  have hlog_window' : L - 3 * Real.log L ≤ Real.log (n : ℝ) := by
    have hNreal : (N : ℝ) ≠ 0 := by
      exact_mod_cast (show N ≠ 0 by omega)
    have hL3ne : L ^ 3 ≠ 0 := ne_of_gt hL3pos
    rw [Real.log_div hNreal hL3ne, Real.log_pow] at hlog_window
    norm_num at hlog_window
    linarith [hlog_window]
  have hlogn_half : L / 2 ≤ Real.log (n : ℝ) := by nlinarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by linarith) hlogn_half
  have hn_ne_one : n ≠ 1 := by
    intro hnone
    subst n
    have hrankone : Recov.rank 1 = 0 := by simp [Recov.rank]
    rcases hnrank with htwo | hthree <;> omega
  have hplog_nonneg : 0 ≤ Real.log (n.minFac : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime hn_ne_one).one_le)
  have hW := W_le_four_minFac_ratio hsq hnrank
  have hratio_le :
      4 * Real.log (n.minFac : ℝ) / Real.log (n : ℝ) ≤
        8 * Real.log (n.minFac : ℝ) / L := by
    rw [div_le_div_iff₀ hlogn_pos hLpos]
    have hmul := mul_le_mul_of_nonneg_left hlogn_half
      (by nlinarith : 0 ≤ 8 * Real.log (n.minFac : ℝ))
    nlinarith
  calc
    Recov.W n ≤ 4 * Real.log (n.minFac : ℝ) / Real.log (n : ℝ) := hW
    _ ≤ 8 * Real.log (n.minFac : ℝ) / L := hratio_le
    _ = 8 * (Real.log (n.minFac : ℝ) / L) := by ring

lemma W_le_eight {m : ℕ} (hm : Squarefree m)
    (hk : Recov.rank m = 2 ∨ Recov.rank m = 3) :
    Recov.W m ≤ 8 := by
  have h (d : ℕ) (_ : d ∈ m.divisors) :
      |(max (1 - 2 * Real.log (d : ℝ) / Real.log (m : ℝ)) 0)^2| ≤ 1 := by
    have he : 0 ≤ 2 * Real.log (d : ℝ) / Real.log (m : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg d))
        (Real.log_natCast_nonneg m)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (le_max_right _ _)
      (max_le (sub_le_self _ he) zero_le_one)
  unfold Recov.W
  refine max_le ((le_abs_self _).trans ((divisor_sum_bound m h).trans ?_))
    (by norm_num)
  rw [divisor_card_eq_two_pow_rank hm]
  rcases hk with hk | hk <;> rw [hk] <;> norm_num

lemma W_le_eight_of_mem_U {η : ℝ} {N m : ℕ} (hm : m ∈ Recov.U η N) :
    Recov.W m ≤ 8 := by
  have hA := (Finset.mem_filter.mp hm).1
  have hsq : Squarefree m := (Finset.mem_filter.mp hA).2.1
  have hk : Recov.rank m = 2 ∨ Recov.rank m = 3 :=
    (Finset.mem_filter.mp hm).2
  exact W_le_eight hsq hk

lemma M_le_eight_card (η : ℝ) (N : ℕ) :
    Recov.M η N ≤
      Real.log (N : ℝ) / (N : ℝ) * ((Recov.U η N).card : ℝ) * 8 := by
  unfold Recov.M
  have hsum :
      (∑ n ∈ Recov.U η N, Recov.W n) ≤
        ∑ _n ∈ Recov.U η N, (8 : ℝ) := by
    exact Finset.sum_le_sum fun n hn => W_le_eight_of_mem_U hn
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hlog : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)) hpos.le
  calc
    Real.log (N : ℝ) / (N : ℝ) * (∑ n ∈ Recov.U η N, Recov.W n)
        ≤ Real.log (N : ℝ) / (N : ℝ) *
            (((Recov.U η N).card : ℝ) * 8) := by
          gcongr
    _ = Real.log (N : ℝ) / (N : ℝ) * ((Recov.U η N).card : ℝ) * 8 := by
          ring

lemma bound_of_uniform_rough_count (C : ℝ) (hC : 0 < C)
    (hcount : ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        ((Recov.U η N).card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ)) :
    Recov.Bound := by
  refine ⟨max 1 (8 * C), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro η hη hη'
  obtain ⟨K, hK⟩ := hcount η hη hη'
  refine ⟨max K 2, fun N hN hEven => ?_⟩
  have hNK : K ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hM := M_le_eight_card η N
  have hc := hK N hNK hEven
  have hcoef : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
    div_nonneg hlogpos.le hNpos.le
  calc
    Recov.M η N
        ≤ Real.log (N : ℝ) / (N : ℝ) * ((Recov.U η N).card : ℝ) * 8 := hM
    _ ≤ Real.log (N : ℝ) / (N : ℝ) *
          (C * (N : ℝ) / Real.log (N : ℝ)) * 8 := by
        gcongr
    _ = 8 * C := by
        field_simp [hNpos.ne', hlogpos.ne']
    _ ≤ max 1 (8 * C) := le_max_right _ _

lemma recoveryBound : Recov.Bound := by
  obtain ⟨C, hC, N₀, hdist⟩ := roughLayerDistribution
  refine ⟨120, by norm_num, ?_⟩
  intro η hη0 hη01
  have hηhalf : η ≤ 1 / 2 := by linarith
  have hη3pos : 0 < η ^ 3 := pow_pos hη0 3
  obtain ⟨Klog, hKlog⟩ :=
    exists_nat_log_ge (max 144 (2 * C / η ^ 3))
  refine ⟨max (max N₀ 2) Klog, ?_⟩
  intro N hN _
  have hNmid : max N₀ 2 ≤ N := (le_max_left _ _).trans hN
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hNmid
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hNmid
  have hKlogN : Klog ≤ N := (le_max_right _ _).trans hN
  have hlogmax : max 144 (2 * C / η ^ 3) ≤ Real.log (N : ℝ) :=
    hKlog N hKlogN
  have hlog144 : 144 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogmax
  have hlogErr : 2 * C / η ^ 3 ≤ Real.log (N : ℝ) :=
    (le_max_right _ _).trans hlogmax
  let L := Real.log (N : ℝ)
  let S : ℝ := L / (N : ℝ) *
    ∑ p ∈ roughLayerP η N,
      ∑ n ∈ roughLayerA η N p, Real.log (p : ℝ) / L
  have hLpos : 0 < L := by linarith
  have hD := hdist N hN₀ hN2 η hη0 hηhalf
  have hmul : 2 * C ≤ η ^ 3 * L := by
    simpa [mul_comm] using (div_le_iff₀ hη3pos).mp hlogErr
  have herr : 2 * C / (η ^ 3 * L) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos hη3pos hLpos)]
    simpa using hmul
  have hD' : |S - ∫ x in Set.Icc η (1 / 2),
      (x / (1 - x) + roughLayerJ x) / x| ≤ 1 := by
    have h : |S - ∫ x in Set.Icc η (1 / 2),
        (x / (1 - x) + roughLayerJ x) / x| ≤ 2 * C / (η ^ 3 * L) := by
      simpa [S, L] using hD
    exact h.trans herr
  have hS_le : S ≤ 15 := by
    have hI := model_layer_integral_le_fourteen hη0 hηhalf
    have hI' :
        (∫ x in Set.Icc η (1 / 2),
          (x / (1 - x) + roughLayerJ x) / x) ≤ 14 := by
      simpa [roughLayerJ] using hI
    have hdiff := (le_abs_self (S - ∫ x in Set.Icc η (1 / 2),
      (x / (1 - x) + roughLayerJ x) / x))
    have hdiff' : S - ∫ x in Set.Icc η (1 / 2),
      (x / (1 - x) + roughLayerJ x) / x ≤ 1 := hdiff.trans hD'
    linarith [hI', hdiff']
  have hWsum : (∑ n ∈ Recov.U η N, Recov.W n) ≤
      8 * ∑ n ∈ Recov.U η N,
        Real.log (n.minFac : ℝ) / Real.log (N : ℝ) := by
    calc
      (∑ n ∈ Recov.U η N, Recov.W n)
          ≤ ∑ n ∈ Recov.U η N,
              8 * (Real.log (n.minFac : ℝ) / Real.log (N : ℝ)) := by
            exact Finset.sum_le_sum fun n hn =>
              W_le_eight_layer_weight hn hlog144
      _ = 8 * ∑ n ∈ Recov.U η N,
            Real.log (n.minFac : ℝ) / Real.log (N : ℝ) := by
            rw [Finset.mul_sum]
  have hcoef : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
    div_nonneg hLpos.le (by positivity)
  have hM_le : Recov.M η N ≤ 8 * S := by
    unfold Recov.M
    calc
      Real.log (N : ℝ) / (N : ℝ) * ∑ n ∈ Recov.U η N, Recov.W n
          ≤ Real.log (N : ℝ) / (N : ℝ) *
              (8 * ∑ n ∈ Recov.U η N,
                Real.log (n.minFac : ℝ) / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hWsum hcoef
      _ = 8 * S := by
            dsimp [S, L]
            rw [roughLayerSum_eq]
            ring
  calc
    Recov.M η N ≤ 8 * S := hM_le
    _ ≤ 8 * 15 := by gcongr
    _ = 120 := by norm_num

end Conjectures.Goldbach.BlueFareyRecovery
