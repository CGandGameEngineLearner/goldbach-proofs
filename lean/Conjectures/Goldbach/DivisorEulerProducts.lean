import Mathlib

/-!
# Divisor Euler identities for the 2/(p-2) sieve weight

Tool module derived from verified work on the movan.tech Goldbach desk
(derivation session 2026-11-30). All contents depend only on `Mathlib`.

Reusable items live in the namespace `Conjectures.Goldbach.DivisorEulerProducts_aux`:

* `gval` : the multiplicative local weight `k ↦ ∏_{p | k} 2 / (p - 2)`,
  its prime value `2 / (p - 2)`, multiplicativity on coprime factors, and
  nonnegativity.
* `sum_divisors_mul_prime` : the divisor-sum split
  `Σ_{d | qP} f d = Σ_{a | q} Σ_{b | P} f (a * b)` for a prime `q` coprime to `P`.
* `euler_sum_prod` / `euler_sum_prod_mul` : the Euler product identities
  `Σ_{d | ∏ P} gval d = ∏_{p ∈ P} (1 + 2 / (p - 2))` and its `d`-weighted form.
* `rankin_tail` : the Rankin tail bound — divisors of any `P` beyond `z` are
  controlled by `z⁻¹` times the `d`-weighted full divisor sum (needs `0 < z`).
* `prod_primes_squarefree` / `two_not_dvd_prod_primes` : products of distinct
  primes are squarefree, and odd when `2` is not among them.
* `Gsf` / `bigPrimes` / `Gsf_ge_short_divisors` : the weighted odd-squarefree
  cumulative sum used in dimension-2 sieve bookkeeping, and the short-divisor
  inclusion into it.

中文说明：本模块把「二维筛法局部权重 g(k) = ∏_{p|k} 2/(p−2)」的乘性、
除数和分裂恒等式、两条欧拉乘积恒等式、Rankin 尾界与无平方乘积事实整理为
可直接引用的工具模块；仅依赖 Mathlib。

## Main results
- `Conjectures.Goldbach.DivisorEulerProducts`
-/

namespace Conjectures.Goldbach.DivisorEulerProducts_aux

open Finset Filter


/-- The local weight `g(k) = ∏_{p | k} 2/(p-2)`. -/
noncomputable def gval (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

/-- The weighted odd-squarefree sum over `k ≤ z`. -/
noncomputable def Gsf (z : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (z + 1)).filter (fun k => 0 < k ∧ Squarefree k ∧ k % 2 = 1),
    gval k

/-- Odd primes between `5` and `y`. -/
noncomputable def bigPrimes (y : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 5 ≤ p)

lemma gval_one : gval 1 = 1 := by
  simp [gval]

lemma gval_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    gval (m * n) = gval m * gval n := by
  unfold gval
  rw [hmn.primeFactors_mul]
  exact Finset.prod_union hmn.disjoint_primeFactors

lemma gval_prime {p : ℕ} (hp : p.Prime) :
    gval p = 2 / ((p : ℝ) - 2) := by
  unfold gval
  rw [hp.primeFactors]
  simp

lemma gval_nonneg (k : ℕ) : 0 ≤ gval k := by
  unfold gval
  apply Finset.prod_nonneg
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  apply div_nonneg (by norm_num)
  linarith

/-- Rankin tail bound: the divisors exceeding `z` contribute at most `z⁻¹` times
the `d`-weighted divisor sum. -/
lemma rankin_tail (Py z : ℕ) (hz : 0 < z) :
    ∑ d ∈ Py.divisors.filter (fun d => z < d), gval d
      ≤ (z : ℝ)⁻¹ * ∑ d ∈ Py.divisors, (d : ℝ) * gval d := by
  rw [Finset.mul_sum]
  have h1 : ∑ d ∈ Py.divisors.filter (fun d => z < d), gval d
      ≤ ∑ d ∈ Py.divisors.filter (fun d => z < d),
          (z : ℝ)⁻¹ * ((d : ℝ) * gval d) := by
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter] at hd
    have hzd : (z : ℝ) < (d : ℝ) := by exact_mod_cast hd.2
    have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hg : 0 ≤ gval d := gval_nonneg d
    have hinv : (1 : ℝ) ≤ (d : ℝ) * (z : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hz0]
      linarith
    calc gval d = 1 * gval d := (one_mul _).symm
      _ ≤ ((d : ℝ) * (z : ℝ)⁻¹) * gval d := mul_le_mul_of_nonneg_right hinv hg
      _ = (z : ℝ)⁻¹ * ((d : ℝ) * gval d) := by ring
  refine h1.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro d _ _
  have hg : 0 ≤ gval d := gval_nonneg d
  positivity

/-- Prime split of a divisor sum: for a prime `q` coprime to `P`,
`Σ_{d | qP} f d = Σ_{a | q} Σ_{b | P} f (a·b)`. -/
lemma sum_divisors_mul_prime {q P : ℕ} (hq : q.Prime) (hqP : q.Coprime P) (f : ℕ → ℝ) :
    ∑ d ∈ (q * P).divisors, f d
      = ∑ a ∈ q.divisors, ∑ b ∈ P.divisors, f (a * b) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hqP
    exact hq.ne_one hqP
  have hqP' : ¬ q ∣ P := (hq.coprime_iff_not_dvd).mp hqP
  have hset : (q * P).divisors = P.divisors ∪ P.divisors.image (fun b => q * b) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hqd : q ∣ d
      · obtain ⟨b, rfl⟩ := hqd
        have hb : b ∣ P := (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
        exact Or.inr ⟨b, ⟨hb, hP0⟩, rfl⟩
      · left
        refine ⟨?_, hP0⟩
        have hcopqd : q.Coprime d := (hq.coprime_iff_not_dvd).mpr hqd
        have h : d ∣ P * q := by rw [mul_comm P q]; exact hdvd
        exact hcopqd.symm.dvd_of_dvd_mul_right h
    · rintro (⟨hdvd, _⟩ | ⟨b, ⟨hbP, _⟩, rfl⟩)
      · exact ⟨hdvd.trans (dvd_mul_left P q), mul_ne_zero hq0 hP0⟩
      · exact ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mpr hbP, mul_ne_zero hq0 hP0⟩
  have hdisj : Disjoint P.divisors (P.divisors.image (fun b => q * b)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨b', hb'P, hbb'⟩ := Finset.mem_image.mp hb'
    have hbP : b ∣ P := (Nat.mem_divisors.mp hb).1
    have hqb : q ∣ b := hbb'.symm ▸ dvd_mul_right q b'
    exact hqP' (hqb.trans hbP)
  rw [hset, Finset.sum_union hdisj, Finset.sum_image]
  · rw [hq.divisors]
    rw [Finset.sum_insert (by simpa using hq.ne_one.symm), Finset.sum_singleton]
    simp only [one_mul]
  · intro a _ b _ hab
    exact Nat.mul_left_cancel hq.pos hab

/-- Euler product identity for `gval` over divisors of a product of distinct primes. -/
lemma euler_sum_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, gval d
      = ∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton]
    exact gval_one
  | insert q s hq ih =>
    have hqs : q.Prime := hs q (Finset.mem_insert_self q s)
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hP0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hss p hp).ne_zero
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqs (hss p hp)).mpr (by
        intro h
        exact hq (h ▸ hp))
    rw [Finset.prod_insert hq, sum_divisors_mul_prime hqs hcop]
    have h1 : ∑ b ∈ (∏ p ∈ s, p).divisors, gval (1 * b)
        = ∑ b ∈ (∏ p ∈ s, p).divisors, gval b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [one_mul]
    have h2 : ∑ b ∈ (∏ p ∈ s, p).divisors, gval (q * b)
        = gval q * ∑ b ∈ (∏ p ∈ s, p).divisors, gval b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [gval_mul_of_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb))]
    rw [hqs.divisors,
      Finset.sum_insert (by simpa using hqs.ne_one.symm), Finset.sum_singleton]
    rw [h1, h2, ih hss, Finset.prod_insert hq, gval_prime hqs]
    ring

/-- Euler product identity for the `d`-weighted sum. -/
lemma euler_sum_prod_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, (d : ℝ) * gval d
      = ∏ p ∈ s, (1 + (p : ℝ) * (2 / ((p : ℝ) - 2))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton]
    norm_num [gval_one]
  | insert q s hq ih =>
    have hqs : q.Prime := hs q (Finset.mem_insert_self q s)
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hP0 : ∏ p ∈ s, p ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact (hss p hp).ne_zero
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqs (hss p hp)).mpr (by
        intro h
        exact hq (h ▸ hp))
    rw [Finset.prod_insert hq,
      sum_divisors_mul_prime hqs hcop (fun d => (d : ℝ) * gval d)]
    have h1 : ∑ b ∈ (∏ p ∈ s, p).divisors, (((1 * b : ℕ)) : ℝ) * gval (1 * b)
        = ∑ b ∈ (∏ p ∈ s, p).divisors, (b : ℝ) * gval b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [one_mul]
    have h2 : ∑ b ∈ (∏ p ∈ s, p).divisors, (((q * b : ℕ)) : ℝ) * gval (q * b)
        = ((q : ℝ) * gval q) * ∑ b ∈ (∏ p ∈ s, p).divisors,
            (b : ℝ) * gval b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [gval_mul_of_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)),
        Nat.cast_mul]
      ring
    rw [hqs.divisors,
      Finset.sum_insert (by simpa using hqs.ne_one.symm), Finset.sum_singleton]
    rw [h1, h2, ih hss, Finset.prod_insert hq, gval_prime hqs]
    ring

lemma prod_primes_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hpq)
    fun _ hp => (hs _ hp).prime.squarefree

lemma two_not_dvd_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h2 : ∀ p ∈ s, p ≠ 2) : ¬ (2 ∣ ∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hss : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hq2 : q ≠ 2 := h2 q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hq]
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h' | h'
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
        (hs q (Finset.mem_insert_self q s))).mp h').symm
    · exact ih hss (fun p hp => h2 p (Finset.mem_insert_of_mem hp)) h' 

lemma bigPrimes_prime (y : ℕ) : ∀ p ∈ bigPrimes y, p.Prime := by
  intro p hp
  simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp
  exact hp.2.1

lemma bigPrimes_ne_two (y : ℕ) : ∀ p ∈ bigPrimes y, p ≠ 2 := by
  intro p hp
  simp only [bigPrimes, Finset.mem_filter, Finset.mem_range] at hp
  omega

lemma bigPrimes_prod_ne_zero (y : ℕ) : ∏ p ∈ bigPrimes y, p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (bigPrimes_prime y p hp).ne_zero

/-- Any divisor of the big-prime product below `z` is counted by `Gsf z`. -/
lemma Gsf_ge_short_divisors (z y : ℕ) :
    ∑ d ∈ (∏ p ∈ bigPrimes y, p).divisors.filter (fun d => d ≤ z), gval d
      ≤ Gsf z := by
  unfold Gsf
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, _⟩, hdz⟩ := hd
    have hPsf : Squarefree (∏ p ∈ bigPrimes y, p) :=
      prod_primes_squarefree _ (bigPrimes_prime y)
    have hPodd : ¬ (2 ∣ ∏ p ∈ bigPrimes y, p) :=
      two_not_dvd_prod_primes _ (bigPrimes_prime y) (bigPrimes_ne_two y)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero (bigPrimes_prod_ne_zero y))
    refine ⟨?_, hd0, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdz)
    · exact hPsf.squarefree_of_dvd hdvd
    · rcases Nat.mod_two_eq_zero_or_one d with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h |>.trans hdvd) hPodd
      · exact h
  · intro d _ _
    exact gval_nonneg d

end Conjectures.Goldbach.DivisorEulerProducts_aux

namespace Conjectures.Goldbach

open Finset

/-- Root theorem of the module: multiplicativity of `gval`, the divisor-sum
split, both Euler product identities, the Rankin tail bound, and squarefree
products of distinct primes. -/
theorem DivisorEulerProducts :
    (∀ (m n : ℕ), Nat.Coprime m n →
        DivisorEulerProducts_aux.gval (m * n)
          = DivisorEulerProducts_aux.gval m * DivisorEulerProducts_aux.gval n)
      ∧ (∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
          ∑ d ∈ (∏ p ∈ s, p).divisors, DivisorEulerProducts_aux.gval d
            = ∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)))
      ∧ (∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
          ∑ d ∈ (∏ p ∈ s, p).divisors, (d : ℝ) * DivisorEulerProducts_aux.gval d
            = ∏ p ∈ s, (1 + (p : ℝ) * (2 / ((p : ℝ) - 2))))
      ∧ (∀ (Py z : ℕ), 0 < z →
          ∑ d ∈ Py.divisors.filter (fun d => z < d), DivisorEulerProducts_aux.gval d
            ≤ (z : ℝ)⁻¹ * ∑ d ∈ Py.divisors,
                (d : ℝ) * DivisorEulerProducts_aux.gval d)
      ∧ (∀ (q P : ℕ), q.Prime → q.Coprime P → ∀ f : ℕ → ℝ,
          ∑ d ∈ (q * P).divisors, f d
            = ∑ a ∈ q.divisors, ∑ b ∈ P.divisors, f (a * b))
      ∧ (∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
          Squarefree (∏ p ∈ s, p)) :=
  ⟨fun m n h => DivisorEulerProducts_aux.gval_mul_of_coprime (m := m) (n := n) h,
   fun s hs => DivisorEulerProducts_aux.euler_sum_prod s hs,
   fun s hs => DivisorEulerProducts_aux.euler_sum_prod_mul s hs,
   fun Py z hz => DivisorEulerProducts_aux.rankin_tail Py z hz,
   fun q P hq hqP f => DivisorEulerProducts_aux.sum_divisors_mul_prime (q := q) (P := P) hq hqP f,
   fun s hs => DivisorEulerProducts_aux.prod_primes_squarefree s hs⟩

end Conjectures.Goldbach
