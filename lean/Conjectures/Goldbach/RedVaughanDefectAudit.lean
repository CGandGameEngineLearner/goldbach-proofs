import Mathlib

private lemma sum_moebius_divisors_eq (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
  have hL : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : m / d ≠ 0 := by
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hmul := Nat.mul_div_cancel' hdiv
      intro h0; rw [h0, mul_zero] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hd0]
  have hR : (1 : ArithmeticFunction ℤ) m = if m = 1 then 1 else 0 := by
    simp [ArithmeticFunction.one_apply]
  have hZ : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
    rw [← hL, h, hR]
  have hcast : ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hZ
  simpa using hcast

private lemma sum_vonMangoldt_divisors_eq_log (m : ℕ) :
    ∑ e ∈ m.divisors, ArithmeticFunction.vonMangoldt e = Real.log (m : ℝ) :=
  ArithmeticFunction.vonMangoldt_sum

private lemma vaughan_pointwise (cut x : ℕ) (hcut : cut < x) :
    (∑ d ∈ x.divisors.filter (· ≤ cut),
      (ArithmeticFunction.moebius d : ℝ) *
        (Real.log ((x / d : ℕ) : ℝ) -
          ∑ e ∈ (x / d).divisors.filter (· ≤ cut), ArithmeticFunction.vonMangoldt e)) +
    (∑ e ∈ x.divisors.filter (cut < ·),
      (∑ k ∈ (x / e).divisors.filter (cut < ·), (ArithmeticFunction.moebius k : ℝ)) *
        ArithmeticFunction.vonMangoldt e) =
    ArithmeticFunction.vonMangoldt x := by
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le cut) hcut
  have h1 : (∑ d ∈ x.divisors.filter (· ≤ cut),
      (ArithmeticFunction.moebius d : ℝ) *
        (Real.log ((x / d : ℕ) : ℝ) -
          ∑ e ∈ (x / d).divisors.filter (· ≤ cut), ArithmeticFunction.vonMangoldt e)) =
    ∑ d ∈ x.divisors.filter (· ≤ cut),
      ∑ e ∈ (x / d).divisors.filter (cut < ·),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e := by
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsplit : (∑ e ∈ (x / d).divisors.filter (· ≤ cut), ArithmeticFunction.vonMangoldt e) +
        (∑ e ∈ (x / d).divisors.filter (cut < ·), ArithmeticFunction.vonMangoldt e) =
        ∑ e ∈ (x / d).divisors, ArithmeticFunction.vonMangoldt e := by
      have hdisj : Disjoint ((x / d).divisors.filter (· ≤ cut)) ((x / d).divisors.filter (cut < ·)) := by
        refine Finset.disjoint_filter.mpr fun e _ hle hgt => by omega
      have hunion : (x / d).divisors.filter (· ≤ cut) ∪ (x / d).divisors.filter (cut < ·) =
          (x / d).divisors := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : e ≤ cut
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hsub : Real.log ((x / d : ℕ) : ℝ) -
        ∑ e ∈ (x / d).divisors.filter (· ≤ cut), ArithmeticFunction.vonMangoldt e =
        ∑ e ∈ (x / d).divisors.filter (cut < ·), ArithmeticFunction.vonMangoldt e := by
      linarith [sum_vonMangoldt_divisors_eq_log (x / d), hsplit]
    rw [hsub, Finset.mul_sum]
  have hswap : (∑ d ∈ x.divisors.filter (· ≤ cut),
      ∑ e ∈ (x / d).divisors.filter (cut < ·),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e) =
    ∑ e ∈ x.divisors.filter (cut < ·),
      ∑ d ∈ (x / e).divisors.filter (· ≤ cut),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e := by
    have hL : (∑ d ∈ x.divisors.filter (· ≤ cut),
        ∑ e ∈ (x / d).divisors.filter (cut < ·),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e) =
      ∑ d ∈ x.divisors.filter (· ≤ cut),
        ∑ e ∈ x.divisors.filter (cut < ·),
          if d * e ∣ x then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ x := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨he_dvd, _⟩, hgt⟩
        refine ⟨⟨⟨he_dvd.trans (Nat.div_dvd_of_dvd hd_dvd), by omega⟩, hgt⟩, ?_⟩
        rcases he_dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc x = d * (x / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * (e * k) := by rw [hk]
          _ = d * e * k := by ring
      · rintro ⟨⟨⟨_, _⟩, hgt⟩, hde⟩
        refine ⟨⟨?_, ?_⟩, hgt⟩
        · rcases hde with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hx0
          have : d * (x / d) = d * (e * k) := by
            calc d * (x / d) = x := Nat.mul_div_cancel' hd_dvd
              _ = d * e * k := hk
              _ = d * (e * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hd0 this
        · intro h0
          have hmul := Nat.mul_div_cancel' hd_dvd
          rw [h0, mul_zero] at hmul
          omega
    have hR : (∑ e ∈ x.divisors.filter (cut < ·),
        ∑ d ∈ (x / e).divisors.filter (· ≤ cut),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e) =
      ∑ e ∈ x.divisors.filter (cut < ·),
        ∑ d ∈ x.divisors.filter (· ≤ cut),
          if d * e ∣ x then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he_dvd : e ∣ x := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd_dvd, _⟩, hle⟩
        refine ⟨⟨⟨hd_dvd.trans (Nat.div_dvd_of_dvd he_dvd), by omega⟩, hle⟩, ?_⟩
        rcases hd_dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc x = e * (x / e) := (Nat.mul_div_cancel' he_dvd).symm
          _ = e * (d * k) := by rw [hk]
          _ = d * e * k := by ring
      · rintro ⟨⟨⟨_, _⟩, hle⟩, hde⟩
        refine ⟨⟨?_, ?_⟩, hle⟩
        · rcases hde with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have he0 : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hx0
          have : e * (x / e) = e * (d * k) := by
            calc e * (x / e) = x := Nat.mul_div_cancel' he_dvd
              _ = d * e * k := hk
              _ = e * (d * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left he0 this
        · have hmul := Nat.mul_div_cancel' he_dvd
          intro h0
          rw [h0, mul_zero] at hmul
          omega
    rw [hL, hR, Finset.sum_comm]
  rw [h1, hswap]
  have hcomb : (∑ e ∈ x.divisors.filter (cut < ·),
      ∑ d ∈ (x / e).divisors.filter (· ≤ cut),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e) +
    (∑ e ∈ x.divisors.filter (cut < ·),
      (∑ k ∈ (x / e).divisors.filter (cut < ·), (ArithmeticFunction.moebius k : ℝ)) *
        ArithmeticFunction.vonMangoldt e) =
    ∑ e ∈ x.divisors.filter (cut < ·),
      (∑ d ∈ (x / e).divisors, (ArithmeticFunction.moebius d : ℝ)) *
        ArithmeticFunction.vonMangoldt e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, ← add_mul]
    congr 1
    have hdisj : Disjoint ((x / e).divisors.filter (· ≤ cut)) ((x / e).divisors.filter (cut < ·)) := by
      refine Finset.disjoint_filter.mpr fun d _ hle hgt => by omega
    have hunion : (x / e).divisors.filter (· ≤ cut) ∪ (x / e).divisors.filter (cut < ·) =
        (x / e).divisors := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : d ≤ cut
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
  rw [hcomb]
  have hcollapse : ∀ e ∈ x.divisors.filter (cut < ·),
      (∑ d ∈ (x / e).divisors, (ArithmeticFunction.moebius d : ℝ)) *
        ArithmeticFunction.vonMangoldt e =
      if e = x then ArithmeticFunction.vonMangoldt e else 0 := by
    intro e he
    have he_dvd : e ∣ x := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hx0
    have hq_pos : 0 < x / e := by
      have hmul := Nat.mul_div_cancel' he_dvd
      by_contra h0; push_neg at h0; simp [Nat.le_zero.mp h0] at hmul; omega
    rw [sum_moebius_divisors_eq (x / e) hq_pos]
    have hiff : x / e = 1 ↔ e = x := by
      constructor
      · intro h1; have := Nat.mul_div_cancel' he_dvd; rw [h1, mul_one] at this; exact this
      · intro hx; subst hx; exact Nat.div_self hx0
    by_cases hex : e = x
    · rw [if_pos (hiff.mpr hex), if_pos hex, one_mul]
    · rw [if_neg (fun h => hex (hiff.mp h)), if_neg hex, zero_mul]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
  have hmem : x ∈ x.divisors.filter (cut < ·) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, hcut⟩
  rw [if_pos hmem]

private lemma list_prod_ge_pow_length (L : List ℕ) (b : ℕ) (h : ∀ q ∈ L, b ≤ q) :
    b ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (List.mem_cons_self)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private lemma parity_weight_of_fifth_rough (m n : ℕ) (hm1 : 1 < m) (hmn : m < n)
    (hrough : n < m.minFac ^ 5) :
    (-1 : ℝ) ^ m.primeFactorsList.length +
      2 * (if m.primeFactorsList.length = 3 then (1 : ℝ) else 0) +
      2 * (if m.Prime then (1 : ℝ) else 0) = 1 := by
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_ge : 2 ≤ m.minFac := hmin_prime.two_le
  have hall : ∀ q ∈ m.primeFactorsList, m.minFac ≤ q := fun q hq =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      (Nat.dvd_of_mem_primeFactorsList hq)
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  have hpow_lt : m.minFac ^ m.primeFactorsList.length < m.minFac ^ 5 := by
    calc m.minFac ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
        list_prod_ge_pow_length _ _ hall
      _ = m := hprod
      _ < n := hmn
      _ < m.minFac ^ 5 := hrough
  have hlen_lt : m.primeFactorsList.length < 5 := by
    by_contra hge
    push_neg at hge
    have : m.minFac ^ 5 ≤ m.minFac ^ m.primeFactorsList.length :=
      Nat.pow_le_pow_right (by omega) hge
    omega
  have hlen_pos : 0 < m.primeFactorsList.length := by
    by_contra h0
    push_neg at h0
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.prod_nil] at hprod
    omega
  have hprime_iff : Nat.Prime m ↔ m.primeFactorsList.length = 1 := by
    constructor
    · intro hp
      have hall_eq : ∀ q ∈ m.primeFactorsList, m ≤ q := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactorsList hq
        have hqd := Nat.dvd_of_mem_primeFactorsList hq
        have := (Nat.dvd_prime hp).mp hqd
        rcases this with rfl | rfl
        · exact absurd hqp Nat.not_prime_one
        · exact le_rfl
      have hpow : m ^ m.primeFactorsList.length ≤ m := by
        calc m ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
            list_prod_ge_pow_length _ _ hall_eq
          _ = m := hprod
      have hm2 : 2 ≤ m := hp.two_le
      by_contra hne
      have hge2 : 2 ≤ m.primeFactorsList.length := by omega
      have : m ^ 2 ≤ m ^ m.primeFactorsList.length := Nat.pow_le_pow_right (by omega) hge2
      have : m * m ≤ m := by simpa [pow_two] using this.trans hpow
      nlinarith
    · intro hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨p, hp⟩
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
      have hmp : m = p := by rw [← hprod, hp, List.prod_singleton]
      exact hmp ▸ hp_prime
  have hcases : m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 ∨
      m.primeFactorsList.length = 3 ∨ m.primeFactorsList.length = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · rw [if_neg (by omega), if_pos (hprime_iff.mpr h1), h1]; norm_num
  · rw [if_neg (by omega), if_neg (fun hp => by have := hprime_iff.mp hp; omega), h2]; norm_num
  · rw [if_pos h3, if_neg (fun hp => by have := hprime_iff.mp hp; omega), h3]; norm_num
  · rw [if_neg (by omega), if_neg (fun hp => by have := hprime_iff.mp hp; omega), h4]; norm_num

theorem Conjectures.Goldbach.RedVaughanDefectAudit : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let wt (m : ℕ) : ℝ := (2 - (ad m:ℝ))*(1-lam m)
  let A (n : ℕ) := ∑ p ∈ P n, wt (n-p)
  let B (n : ℕ) := ∑ p ∈ P n, l p / l n
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let loss (n : ℕ) := ((T n).filter fun p => ad (n-p) = 3).card
  let band (m : ℕ) (n : ℕ) : ℕ :=
    if m.minFac^40 ≤ n^9 then 0 else if m.minFac^4 ≤ n then 1 else 2
  let tri (n j : ℕ) := ((T n).filter fun p => band (n-p) n = j).card
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let I₁ (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x) / l n
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  let pair (n : ℕ) := ((P n).filter fun p => (n-p).Prime).card
  let Y (n : ℕ) := ∑ x ∈ P n, lam (n-x) * (l x/l n)
  let Z (n : ℕ) := ∑ x ∈ (P n).filter (fun x => (n-x).Prime), l x/l n
  let D (n : ℕ) := ∑ x ∈ T n, l x/l n
  let E (n : ℕ) := pp n / l n
  exact Ev fun n => |I₁ n + I₂ n + 2*D n + 2*Z n - B n| ≤ E n) := by
  classical
  refine ⟨40003, le_rfl, ?_⟩
  intro n hn _heven
  set W : Finset ℕ := (Finset.range n).filter fun p => n < 3 * p ∧ 3 * p < 2 * n
  set R : Finset ℕ := W.filter fun p => 1 < n - p ∧ n < (n - p).minFac ^ 5
  set P : Finset ℕ := R.filter Nat.Prime
  set l : ℕ → ℝ := fun k => Real.log k
  set om : ℕ → ℕ := fun m => m.primeFactorsList.length
  set lam : ℕ → ℝ := fun m => (-1 : ℝ) ^ om m
  set T : Finset ℕ := P.filter fun p => om (n - p) = 3
  set cut : ℕ := Nat.sqrt (Nat.sqrt n)
  set v : ℕ → ℝ := fun x => ∑ d ∈ x.divisors.filter (· ≤ cut),
    (ArithmeticFunction.moebius d : ℝ) *
      (l (x / d) - ∑ e ∈ (x / d).divisors.filter (· ≤ cut), ArithmeticFunction.vonMangoldt e)
  set a : ℕ → ℝ := fun d => ∑ k ∈ d.divisors.filter (cut < ·), (ArithmeticFunction.moebius k : ℝ)
  set I₁ : ℝ := ∑ x ∈ R, v x * lam (n - x) / l n
  set I₂ : ℝ := ∑ x ∈ R, ∑ e ∈ x.divisors.filter (cut < ·),
    a (x / e) * ArithmeticFunction.vonMangoldt e * lam (n - x) / l n
  set pp : ℝ := ∑ x ∈ R.filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  set Y : ℝ := ∑ x ∈ P, lam (n - x) * (l x / l n)
  set Z : ℝ := ∑ x ∈ P.filter (fun x => (n - x).Prime), l x / l n
  set D : ℝ := ∑ x ∈ T, l x / l n
  set B : ℝ := ∑ x ∈ P, l x / l n
  set E : ℝ := pp / l n
  have hln_pos : 0 < l n := by
    dsimp only [l]
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n)
  have hcut_ge : 3 ≤ cut := by
    dsimp only [cut]
    have h1 : 9 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hcut_pow4 : cut ^ 4 ≤ n := by
    dsimp only [cut]
    have h1 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    calc (Nat.sqrt (Nat.sqrt n)) ^ 4
        = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) *
            (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
      _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
      _ ≤ n := h2
  have hcut_lt : ∀ x ∈ R, cut < x := by
    intro x hx
    have hW := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    have h3 : 3 * cut ≤ cut ^ 4 := by
      have : 3 ≤ cut ^ 3 := by
        calc 3 ≤ 3 ^ 3 := by norm_num
          _ ≤ cut ^ 3 := Nat.pow_le_pow_left hcut_ge 3
      calc 3 * cut ≤ cut ^ 3 * cut := Nat.mul_le_mul_right cut this
        _ = cut ^ 4 := by ring
    omega
  have hI_sum : I₁ + I₂ = ∑ x ∈ R, ArithmeticFunction.vonMangoldt x * lam (n - x) / l n := by
    dsimp only [I₁, I₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hfac : ∑ e ∈ x.divisors.filter (cut < ·),
        a (x / e) * ArithmeticFunction.vonMangoldt e * lam (n - x) / l n =
      (∑ e ∈ x.divisors.filter (cut < ·), a (x / e) * ArithmeticFunction.vonMangoldt e) *
        lam (n - x) / l n := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hfac, ← add_div, ← add_mul, vaughan_pointwise cut x (hcut_lt x hx)]
  have hI_split : I₁ + I₂ - Y =
      ∑ x ∈ R.filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x * lam (n - x) / l n := by
    rw [hI_sum]
    have hpart : (∑ x ∈ R.filter Nat.Prime, ArithmeticFunction.vonMangoldt x * lam (n - x) / l n) +
        (∑ x ∈ R.filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x * lam (n - x) / l n) =
        ∑ x ∈ R, ArithmeticFunction.vonMangoldt x * lam (n - x) / l n := by
      have hdisj : Disjoint (R.filter Nat.Prime) (R.filter (fun x => ¬ x.Prime)) :=
        Finset.disjoint_filter.mpr fun _ _ h hn => hn h
      have hunion : R.filter Nat.Prime ∪ R.filter (fun x => ¬ x.Prime) = R := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hp : x.Prime
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hp⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hprime_eq : ∑ x ∈ R.filter Nat.Prime, ArithmeticFunction.vonMangoldt x * lam (n - x) / l n = Y := by
      dsimp only [Y, P]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hp : x.Prime := (Finset.mem_filter.mp hx).2
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      dsimp only [l]
      ring
    linarith [hpart, hprime_eq]
  have hI_bd : |I₁ + I₂ - Y| ≤ E := by
    rw [hI_split]
    calc |∑ x ∈ R.filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x * lam (n - x) / l n|
        ≤ ∑ x ∈ R.filter (fun x => ¬ x.Prime),
            |ArithmeticFunction.vonMangoldt x * lam (n - x) / l n| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R.filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x / l n := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hlam : |lam (n - x)| = 1 := by simp [lam]
          have hvm : 0 ≤ ArithmeticFunction.vonMangoldt x := ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_div, abs_mul, hlam, mul_one, abs_of_nonneg hvm, abs_of_pos hln_pos]
      _ = E := by
          dsimp only [E, pp]
          rw [← Finset.sum_div]
  have hYZDB : Y + 2 * D + 2 * Z = B := by
    dsimp only [Y, D, Z, B, T]
    rw [Finset.sum_filter (s := P), Finset.sum_filter (s := P), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hR := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    have hW := Finset.mem_filter.mp hR.1
    have hm1 : 1 < n - x := hR.2.1
    have hrough : n < (n - x).minFac ^ 5 := hR.2.2
    have hmn : n - x < n := by omega
    have hw := parity_weight_of_fifth_rough (n - x) n hm1 hmn hrough
    have hterm : lam (n - x) + 2 * (if om (n - x) = 3 then (1 : ℝ) else 0) +
        2 * (if (n - x).Prime then (1 : ℝ) else 0) = 1 := hw
    have : lam (n - x) * (l x / l n) +
        2 * (if om (n - x) = 3 then l x / l n else 0) +
        2 * (if (n - x).Prime then l x / l n else 0) =
      (lam (n - x) + 2 * (if om (n - x) = 3 then (1 : ℝ) else 0) +
        2 * (if (n - x).Prime then (1 : ℝ) else 0)) * (l x / l n) := by
      split_ifs <;> ring
    rw [this, hterm, one_mul]
  have heq : I₁ + I₂ + 2 * D + 2 * Z - B = I₁ + I₂ - Y := by linarith [hYZDB]
  rw [heq]
  exact hI_bd
