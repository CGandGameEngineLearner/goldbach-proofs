import Mathlib

/-!
Sub-polynomial growth of the divisor-count function.

For every real exponent with positive value there is a constant such that the
divisor count of every natural number is bounded by that constant times the
number raised to the exponent. This is the classical Wigert / Ramanujan
estimate, proved here without logarithms: the prime factors are split at the
threshold given by a power of two, the small primes are absorbed by a
geometric Bernoulli bound, and the large primes are handled directly through
the valuation split.

The auxiliary namespace also publishes the elementary Tier-one companions:
sub-multiplicativity of the divisor count, the exact prime-power count, the
pairing bound by the square root, and the real-power rearrangements used by
the analytic argument.
-/

open Nat Finset
open scoped BigOperators Pointwise

namespace Conjectures.Goldbach.DivisorsSubpoly_aux

/-- `tau (m * n) <= tau m * tau n`.  The map sending a pair of divisors to
their product covers the divisor set of the product. -/
theorem divisors_mul_le (m n : ℕ) :
    (Nat.divisors (m * n)).card ≤ (Nat.divisors m).card * (Nat.divisors n).card := by
  classical
  calc (Nat.divisors (m * n)).card
    _ = (Nat.divisors m * Nat.divisors n).card := by rw [Nat.divisors_mul]
    _ = ((Nat.divisors m ×ˢ Nat.divisors n).image (fun p : ℕ × ℕ => p.1 * p.2)).card :=
        by rw [Finset.mul_def]
    _ ≤ (Nat.divisors m ×ˢ Nat.divisors n).card := Finset.card_image_le
    _ = (Nat.divisors m).card * (Nat.divisors n).card := by rw [Finset.card_product]

/-- `tau (p ^ k) = k + 1` for a prime `p`. -/
theorem divisors_prime_pow_card {p k : ℕ} (pp : p.Prime) :
    (Nat.divisors (p ^ k)).card = k + 1 := by
  classical
  rw [Nat.divisors_prime_pow pp, Finset.card_map, Finset.card_range]

/-- `tau (p ^ k) <= 2 ^ k` for prime `p`. -/
theorem divisors_prime_pow_le_two_pow {p k : ℕ} (pp : p.Prime) :
    (Nat.divisors (p ^ k)).card ≤ 2 ^ k := by
  rw [divisors_prime_pow_card pp]
  exact Nat.succ_le_of_lt Nat.lt_two_pow_self

/-- For every divisor `d > n.sqrt` of a nonzero `n`, the complementary divisor
`n / d` satisfies `n / d <= n.sqrt`. -/
lemma divisors_complement_le_sqrt {n d : ℕ} (hn : n ≠ 0) (hd : d ∈ Nat.divisors n)
    (hgt : n.sqrt < d) : n / d ≤ n.sqrt := by
  by_contra hc
  have hpos : d ≤ n := Nat.divisor_le hd
  have hk : n / d > n.sqrt := Nat.lt_of_not_le hc
  have h1 : n.sqrt + 1 ≤ d := by omega
  have h2 : n.sqrt + 1 ≤ n / d := by omega
  have hsq : (n.sqrt + 1) * (n.sqrt + 1) ≤ n :=
    Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.mul_div_le n d)
  have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  omega

/-- Elementary pairing bound: `tau n <= 2 * n.sqrt + 1` for all `n`. -/
theorem divisors_le_two_mul_sqrt (n : ℕ) :
    (Nat.divisors n).card ≤ 2 * n.sqrt + 1 := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp
  · set s := Nat.divisors n with hs
    have hle : s ⊆ (Finset.Icc 1 n.sqrt).biUnion (fun a => ({a, n / a} : Finset ℕ)) := by
      intro d hd
      rw [hs] at hd
      have hdv := Nat.mem_divisors.mp hd
      have hpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hdv.1)
      rw [Finset.mem_biUnion]
      obtain (hs'|hs') := Nat.lt_or_ge d (n.sqrt + 1)
      · have hs2 : d ≤ n.sqrt := Nat.lt_succ_iff.mp hs'
        exact ⟨d, Finset.mem_Icc.mpr ⟨hpos, hs2⟩, by simpa using hd⟩
      · have hns : ¬ d ≤ n.sqrt := by omega
        refine ⟨n / d, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.div_pos (Nat.divisor_le hd) hpos),
          divisors_complement_le_sqrt hn hd (Nat.lt_of_not_le hns)⟩, ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        right
        have hdvd : d ∣ n := hdv.1
        have hq : n / (n / d) = d :=
          Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.divisor_le hd) hpos)
            ((Nat.div_mul_cancel hdvd).symm.trans (Nat.mul_comm (n / d) d))
        rw [hq]
    have h2 : ((Finset.Icc 1 n.sqrt).biUnion (fun a => ({a, n / a} : Finset ℕ))).card
        ≤ 2 * n.sqrt := by
      calc ((Finset.Icc 1 n.sqrt).biUnion (fun a => ({a, n / a} : Finset ℕ))).card
        _ ≤ ∑ a ∈ Finset.Icc 1 n.sqrt, ({a, n / a} : Finset ℕ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ a ∈ Finset.Icc 1 n.sqrt, 2 :=
            Finset.sum_le_sum fun a _ => by
              have := Finset.card_insert_le a ({n / a} : Finset ℕ)
              rw [Finset.card_singleton] at this
              omega
        _ = 2 * (Finset.Icc 1 n.sqrt).card := by
            rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
        _ = 2 * n.sqrt := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Finset.card_le_card hle).trans (by
      simpa using h2) |>.trans (by omega)

/-- `tau n = 0` if and only if `n = 0` (empty-divisors convention). -/
theorem divisors_eq_zero_iff {n : ℕ} : (Nat.divisors n).card = 0 ↔ n = 0 := by
  classical
  rw [Finset.card_eq_zero, Nat.divisors_eq_empty]

/-- `p ^ (n.factorization p) <= n` for prime `p` and nonzero `n`. -/
theorem pow_valuation_le {p n : ℕ} (pp : p.Prime) (hn : n ≠ 0) :
    p ^ (n.factorization p) ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) <|
    (Nat.Prime.pow_dvd_iff_le_factorization pp hn).mpr (Nat.le_refl _)

/-- `(n : ℝ) ^ eps >= 1` for `n >= 1` and `eps >= 0`. -/
theorem one_le_rpow_nat {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ^ ε :=
  Real.one_le_rpow (by exact_mod_cast hn) hε

/-- For any finset and natural-valued function, the sum is at most the product
of the values shifted by one. -/
theorem sum_le_prod_add_one {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a) ≤ ∏ a ∈ s, (f a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hpos : 0 < ∏ x ∈ s, (f x + 1) :=
        Finset.prod_pos fun x _ => by omega
      have hP : 1 ≤ ∏ x ∈ s, (f x + 1) := Nat.succ_le_of_lt hpos
      have hstep : f a + ∏ x ∈ s, (f x + 1) ≤ (f a + 1) * ∏ x ∈ s, (f x + 1) := by
        have : f a * 1 ≤ f a * ∏ x ∈ s, (f x + 1) := Nat.mul_le_mul_left (f a) hP
        calc f a + ∏ x ∈ s, (f x + 1) = f a * 1 + ∏ x ∈ s, (f x + 1) := by rw [Nat.mul_one]
          _ ≤ f a * ∏ x ∈ s, (f x + 1) + ∏ x ∈ s, (f x + 1) := Nat.add_le_add_right this _
          _ = (f a + 1) * ∏ x ∈ s, (f x + 1) := by ring
      exact (Nat.add_le_add_left ih (f a)).trans hstep

/-- For a real base at least one, every natural power is at least one. -/
lemma one_le_pow' (x : ℝ) (hx : 1 ≤ x) : ∀ n : ℕ, (1 : ℝ) ≤ x ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      refine ih.trans (le_mul_of_one_le_right ?_ hx)
      nlinarith

/-- Monotonicity of the natural power in its base for nonnegative reals. -/
lemma pow_le_pow_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) k)

/-- A linear function is dominated by any geometric one: for `1 < r` there is
a positive constant with `k + 1 <= C * r ^ k` for every natural `k`. -/
theorem linear_le_geom (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ((k : ℝ) + 1) ≤ C * r ^ k := by
  classical
  set a := 1 / (r - 1) with harw
  have hpos : 0 < r - 1 := by linarith
  have ha : 0 < a := by positivity
  have hstep : a + 1 = a * r := by
    dsimp [a]
    rw [add_comm]
    field_simp
    ring
  have hrge : (1 : ℝ) ≤ r := le_of_lt hr
  have hmk : ∀ k : ℕ, (k : ℝ) ≤ a * r ^ k := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, pow_zero, mul_one]; exact le_of_lt ha
    | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one]
        calc (k : ℝ) + 1 ≤ a * r ^ k + 1 := by linarith [ih]
          _ ≤ a * r ^ k + r ^ k := by linarith [one_le_pow' r hrge k]
          _ = (a + 1) * r ^ k := by ring
          _ = a * r ^ (k + 1) := by
              rw [hstep, mul_assoc, show r * r ^ k = r ^ (k + 1) by
                rw [pow_succ, mul_comm]]
  refine ⟨a + 1, by positivity, fun k => ?_⟩
  calc ((k : ℝ) + 1) ≤ a * r ^ k + 1 := by linarith [hmk k]
    _ ≤ a * r ^ k + r ^ k := by linarith [one_le_pow' r hrge k]
    _ = (a + 1) * r ^ k := by ring

/-- Commute a real exponent with a natural exponent: `(x ^ a) ^ (n : ℝ) = (x ^ n) ^ a`. -/
lemma rpow_nat_exp_comm (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ (n : ℝ) = (x ^ n) ^ a := by
  calc (x ^ a) ^ (n : ℝ) = x ^ (a * n) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (n * a) := by rw [mul_comm]
    _ = (x ^ (n : ℝ)) ^ a := Real.rpow_mul hx _ _
    _ = (x ^ n) ^ a := by rw [Real.rpow_natCast]

/-- Commute a real exponent with a natural exponent, natural power on the left. -/
lemma rpow_nat_exp_comm' (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = (x ^ n) ^ a := by
  rw [show (x ^ a) ^ n = (x ^ a) ^ (n : ℝ) by rw [Real.rpow_natCast]]
  exact rpow_nat_exp_comm x hx a n

/-- Distribute a real power across a finite product of nonnegative terms. -/
lemma prod_rpow_nat {α : Type*} [DecidableEq α] (s : Finset α) (a : ℝ) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∏ x ∈ s, f x) ^ a = ∏ x ∈ s, (f x) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      rw [Real.mul_rpow (hf x (Finset.mem_insert_self x s))
        (Finset.prod_nonneg fun y hy => hf y (Finset.mem_insert_of_mem hy))]
      rw [ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))]

/-- **Wigert / Ramanujan.** For every real `eps > 0` there is `C > 0` with
`tau n <= C * n ^ eps` for all `n`. -/
theorem divisors_subpoly :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  intro ε hε
  set δ := ε / 2 with hdδ
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨C0, hC0p, hC0⟩ := linear_le_geom ((2 : ℝ) ^ δ)
    (by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hδ
      rwa [Real.rpow_zero] at this)
  set C := max C0 1 with hCrw
  have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
  have hC0p' : 0 < C := lt_of_lt_of_le hC0p (le_max_left _ _)
  have hC0le : C0 ≤ C := le_max_left _ _
  set B := Nat.ceil ((2 : ℝ) ^ ((1 : ℝ) / δ)) with hBrw
  have hBpos : 0 < B := Nat.ceil_pos.mpr (by positivity)
  refine ⟨C ^ B, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    rw [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    have hz : (0 : ℝ) ^ ε = 0 := Real.zero_rpow (ne_of_gt hε)
    simp only [hz]
    positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_iff_ne_zero.mpr hn
    have htau : ((Nat.divisors n).card : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      rw [Nat.card_divisors hn]
      exact_mod_cast rfl
    set s := n.primeFactors.filter (fun (p : ℕ) => ¬ ((p : ℝ) ^ δ < 2)) with hs
    set t := n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) ^ δ < 2) with ht
    have hst : s ∪ t = n.primeFactors := by
      classical
      apply Finset.ext
      intro p
      simp only [hs, ht, Finset.mem_union, Finset.mem_filter]
      rcases em ((p : ℝ) ^ δ < 2) with h | h <;> simp [h]
    have hsd : Disjoint s t := by
      classical
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [hs, ht, Finset.mem_filter] at h1 h2
      exact absurd h2.2 h1.2
    have hsum : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = (n : ℝ) := by
      classical
      norm_cast
      exact (Nat.prod_primeFactors_pow_factorization hn).symm
    refine le_of_eq_of_le (htau.trans (by rw [← hst, Finset.prod_union hsd])) ?_
    have hs : (∏ p ∈ s, ((n.factorization p + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ δ := by
      refine le_trans (Finset.prod_le_prod₀
        (f := fun p => ((n.factorization p + 1 : ℕ) : ℝ))
        (g := fun p => ((p : ℝ) ^ n.factorization p) ^ δ)
        (fun _ _ => by positivity) fun p hp => ?_) ?_
      · rcases Finset.mem_filter.mp hp with ⟨hpf, hpnot⟩
        have hge : (2 : ℝ) ≤ (p : ℝ) ^ δ := not_lt.mp hpnot
        calc ((n.factorization p + 1 : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ n.factorization p := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
          _ ≤ ((p : ℝ) ^ δ) ^ n.factorization p :=
              pow_le_pow_nonneg (by norm_num) hge _
          _ = ((p : ℝ) ^ n.factorization p) ^ δ :=
              rpow_nat_exp_comm' (p : ℝ) (by positivity) δ (n.factorization p)
      · calc (∏ p ∈ s, ((p : ℝ) ^ n.factorization p) ^ δ)
          _ = (∏ p ∈ s, ((p : ℝ) ^ n.factorization p)) ^ δ :=
              (prod_rpow_nat s δ (fun q : ℕ => (q : ℝ) ^ n.factorization q)
                (fun q _ => by positivity)).symm
          _ ≤ (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p)) ^ δ :=
              Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity)
                (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
                  (fun _ _ => by positivity) fun i hi _ => by
                    rcases Nat.mem_primeFactors.mp hi with ⟨hp, _, _⟩
                    exact one_le_pow' (i : ℝ)
                      (by exact_mod_cast (Nat.Prime.one_lt hp).le) _) (le_of_lt hδ)
          _ = (n : ℝ) ^ δ := by rw [hsum]
    have ht : (∏ p ∈ t, ((n.factorization p + 1 : ℕ) : ℝ)) ≤
        C ^ B * (n : ℝ) ^ δ := by
      refine le_trans (Finset.prod_le_prod₀
        (f := fun p => ((n.factorization p + 1 : ℕ) : ℝ))
        (g := fun p => C * ((p : ℝ) ^ n.factorization p) ^ δ)
        (fun _ _ => by positivity) fun p hp => ?_) ?_
      · rcases Finset.mem_filter.mp hp with ⟨hpf, _⟩
        rcases Nat.mem_primeFactors.mp hpf with ⟨hpp, _, _⟩
        have hrv : ((p : ℝ) ^ δ) ^ n.factorization p =
            ((p : ℝ) ^ n.factorization p) ^ δ :=
          rpow_nat_exp_comm' (p : ℝ) (by positivity) δ (n.factorization p)
        calc ((n.factorization p + 1 : ℕ) : ℝ)
            ≤ C0 * ((2 : ℝ) ^ δ) ^ n.factorization p := by simpa using hC0 (n.factorization p)
          _ ≤ C0 * ((p : ℝ) ^ δ) ^ n.factorization p := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC0p)
              refine pow_le_pow_nonneg (by positivity) ?_ _
              exact Real.rpow_le_rpow (by norm_num)
                (Nat.cast_le.mpr (Nat.Prime.two_le hpp)) (le_of_lt hδ)
          _ = C0 * ((p : ℝ) ^ n.factorization p) ^ δ := by rw [hrv]
          _ ≤ C * ((p : ℝ) ^ n.factorization p) ^ δ := by
              refine mul_le_mul_of_nonneg_right hC0le ?_
              positivity
      · have hsub : t ⊆ Finset.range B := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpf, hlt⟩
          have hA : (p : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / δ) := by
            have two_eq : ((2 : ℝ) ^ ((1 : ℝ) / δ)) ^ δ = (2 : ℝ) := by
              rw [← Real.rpow_mul (le_of_lt (by norm_num : (0 : ℝ) < 2)),
                div_mul_cancel₀ (1 : ℝ) (ne_of_gt hδ), Real.rpow_one]
            refine (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hδ).mp ?_
            rw [two_eq]
            exact hlt
          have hB : (p : ℝ) < (B : ℝ) := lt_of_lt_of_le hA (Nat.le_ceil _)
          rw [Finset.mem_range]
          exact_mod_cast hB
        have hcard : t.card ≤ B :=
          Nat.le_trans (Finset.card_le_card hsub) (Nat.le_of_eq (Finset.card_range B))
        obtain ⟨d, hd⟩ : ∃ d, B = t.card + d := Nat.exists_eq_add_of_le hcard
        have hcpow : C ^ t.card ≤ C ^ B := by
          rw [hd, pow_add]
          have h1d : (1 : ℝ) ≤ C ^ d := one_le_pow' C hC1 d
          exact le_mul_of_one_le_right (pow_nonneg (le_of_lt hC0p') _) h1d
        calc (∏ p ∈ t, C * ((p : ℝ) ^ n.factorization p) ^ δ)
          _ = (∏ p ∈ t, C) * ∏ p ∈ t, ((p : ℝ) ^ n.factorization p) ^ δ :=
                Finset.prod_mul_distrib
          _ = C ^ t.card * (∏ p ∈ t, ((p : ℝ) ^ n.factorization p)) ^ δ := by
              rw [Finset.prod_const,
                (prod_rpow_nat t δ (fun q : ℕ => (q : ℝ) ^ n.factorization q)
                  (fun q _ => by positivity)).symm]
          _ ≤ C ^ B * (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p)) ^ δ := by
              refine mul_le_mul hcpow
                (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity)
                  (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
                    (fun _ _ => by positivity) fun i hi _ => by
                      rcases Nat.mem_primeFactors.mp hi with ⟨hp, _, _⟩
                      exact one_le_pow' (i : ℝ)
                        (by exact_mod_cast (Nat.Prime.one_lt hp).le) _) (le_of_lt hδ))
                (by positivity) (by positivity)
          _ = C ^ B * (n : ℝ) ^ δ := by rw [hsum]
    exact calc (∏ p ∈ s, ((n.factorization p + 1 : ℕ) : ℝ)) *
            (∏ p ∈ t, ((n.factorization p + 1 : ℕ) : ℝ))
        _ ≤ (n : ℝ) ^ δ * (C ^ B * (n : ℝ) ^ δ) := by
            refine mul_le_mul hs ht (by positivity) (by positivity)
        _ = C ^ B * ((n : ℝ) ^ δ * (n : ℝ) ^ δ) := by ring
        _ = C ^ B * (n : ℝ) ^ (δ + δ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        _ = C ^ B * (n : ℝ) ^ ε := by
            rw [show δ + δ = ε from by
              dsimp [δ]
              ring]

end Conjectures.Goldbach.DivisorsSubpoly_aux

theorem Conjectures.Goldbach.DivisorsSubpoly : (
by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε
) := by
  exact Conjectures.Goldbach.DivisorsSubpoly_aux.divisors_subpoly
