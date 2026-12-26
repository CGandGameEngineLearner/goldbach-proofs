import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.RoughFifthSquareError

theorem Conjectures.Goldbach.RedFifthSquarelessMiss : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ 1 < n-x ∧ n < (n-x).minFac^5
  let M (n : ℕ) : ℝ := (C n).card
  let L (n : ℕ) := ∑ x ∈ C n, (ArithmeticFunction.liouville (n-x) : ℝ)
  let T (n k : ℕ) : ℝ := ((C n).filter fun x => ArithmeticFunction.cardFactors (n-x) = k).card
  let P (n : ℕ) := (C n).filter fun x => (n-x).Prime
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => (P n).card = 0 → L n ≤ 2/5*M n →
    (3/10-ε)*M n ≤ (((C n).filter fun x => ArithmeticFunction.cardFactors (n-x) = 3 ∧ Squarefree (n-x)).card:ℝ)) := by
  classical
  intro Ev C M L T P ε hε
  obtain ⟨c, hc_pos, N0, hmass⟩ := Conjectures.Goldbach.RoughFifthMass
  let δ : ℝ := min (c * ε) 1
  have hδ_pos : 0 < δ := lt_min (mul_pos hc_pos hε) one_pos
  have hδ_le_ce : δ ≤ c * ε := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  let γ : ℝ := Real.sqrt (δ / 2)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hγ_sq : γ ^ 2 = δ / 2 := Real.sq_sqrt (by positivity)
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ γ * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound hγ_pos
    have hcomp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlo
    filter_upwards [hcomp, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
    have hrp_nn : 0 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hln_nn, abs_of_nonneg hrp_nn] using hn
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hlog_ev
  refine ⟨max (max (max N0 N1) 40003) 4,
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro n hn heven hP_zero hL_le
  have hn0 : N0 ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn
  have hn1 : N1 ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hn
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))
      (by exact_mod_cast hn4)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Part 1: Squarefree error bound using RoughFifthSquareError + RoughFifthMass
  let z : ℕ := ⌈(Real.log (n : ℝ)) ^ 2 / δ⌉₊
  have hz_ge : (Real.log (n : ℝ)) ^ 2 / δ ≤ (z : ℝ) := Nat.le_ceil _
  have hz_pos : 1 ≤ z := by
    have : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
    exact_mod_cast (Nat.pos_of_ne_zero (by
      intro h0; rw [h0, Nat.cast_zero] at this; linarith))
  have hz_le : (z : ℝ) ≤ (2 / δ) * (Real.log (n : ℝ)) ^ 2 := by
    have hlt : (z : ℝ) < (Real.log (n : ℝ)) ^ 2 / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / δ := by
      rw [le_div_iff₀ hδ_pos]
      nlinarith
    have h2eq : (2 / δ) * (Real.log (n : ℝ)) ^ 2 =
        (Real.log (n : ℝ)) ^ 2 / δ + (Real.log (n : ℝ)) ^ 2 / δ := by ring
    linarith
  have hz5_le : z ^ 5 ≤ n := by
    have hln_bd : Real.log (n : ℝ) ≤ γ * (n : ℝ) ^ (1 / 10 : ℝ) := hN1 n hn1
    have hpow10 : (Real.log (n : ℝ)) ^ 10 ≤ γ ^ 10 * (n : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ 10 ≤ (γ * (n : ℝ) ^ (1 / 10 : ℝ)) ^ 10 :=
        pow_le_pow_left₀ hlog_pos.le hln_bd 10
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 10 : ℝ)) 10,
        ← Real.rpow_mul hnR_pos.le] at h1
      simpa only [Nat.cast_ofNat, show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one] using h1
    have hγ10 : γ ^ 10 = (δ / 2) ^ 5 := by
      calc γ ^ 10 = (γ ^ 2) ^ 5 := by ring
        _ = (δ / 2) ^ 5 := by rw [hγ_sq]
    have hz5R : (z : ℝ) ^ 5 ≤ (n : ℝ) := by
      calc (z : ℝ) ^ 5
          ≤ ((2 / δ) * (Real.log (n : ℝ)) ^ 2) ^ 5 :=
            pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 5
        _ = (2 / δ) ^ 5 * (Real.log (n : ℝ)) ^ 10 := by ring
        _ ≤ (2 / δ) ^ 5 * ((δ / 2) ^ 5 * (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rwa [hγ10] at hpow10
        _ = ((2 / δ) * (δ / 2)) ^ 5 * (n : ℝ) := by ring
        _ = (n : ℝ) := by
            rw [show (2 / δ) * (δ / 2) = 1 by field_simp [hδ_pos.ne'], one_pow, one_mul]
    exact_mod_cast hz5R
  have hsq_err : (z : ℝ) * (((C n).filter fun x => ¬ Squarefree (n - x)).card : ℝ) ≤ (n : ℝ) := by
    have h := Conjectures.Goldbach.RoughFifthSquareError n z hz_pos hz5_le
    exact_mod_cast h
  have hmass_n : c * (n : ℝ) ≤ M n * (Real.log (n : ℝ)) ^ 2 := hmass n hn0 heven
  have hbad_le : (((C n).filter fun x => ¬ Squarefree (n - x)).card : ℝ) ≤ ε * M n := by
    set B : ℝ := (((C n).filter fun x => ¬ Squarefree (n - x)).card : ℝ)
    have hB_nn : 0 ≤ B := Nat.cast_nonneg _
    have h1 : B * (Real.log (n : ℝ)) ^ 2 ≤ ε * (M n * (Real.log (n : ℝ)) ^ 2) := by
      have hlog_le_dz : (Real.log (n : ℝ)) ^ 2 ≤ δ * (z : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp hz_ge
        linarith
      calc B * (Real.log (n : ℝ)) ^ 2
          ≤ B * (δ * (z : ℝ)) := mul_le_mul_of_nonneg_left hlog_le_dz hB_nn
        _ = δ * ((z : ℝ) * B) := by ring
        _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hsq_err hδ_pos.le
        _ ≤ (c * ε) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_le_ce hnR_pos.le
        _ = ε * (c * (n : ℝ)) := by ring
        _ ≤ ε * (M n * (Real.log (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hmass_n hε.le
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hlog_pos 2)
  -- Part 2: Parity identity L n = M n - 2 * T n 3
  have hlist_pow : ∀ (l : List ℕ) (m : ℕ), (∀ p ∈ l, m ≤ p) → m ^ l.length ≤ l.prod := by
    intro l m
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))
  have hL_eq : L n = M n - 2 * T n 3 := by
    have hpt : ∀ x ∈ C n,
        (ArithmeticFunction.liouville (n - x) : ℝ) =
        1 - 2 * (if ArithmeticFunction.cardFactors (n - x) = 3 then (1 : ℝ) else 0) := by
      intro x hx
      have hmem := (Finset.mem_filter.mp hx).2
      have hgt1 : 1 < n - x := hmem.2.2.2.1
      have hrough : n < (n - x).minFac ^ 5 := hmem.2.2.2.2
      have hnot_prime : ¬ (n - x).Prime := by
        intro hp
        have hmemP : x ∈ P n := Finset.mem_filter.mpr ⟨hx, hp⟩
        have hne : (P n).card ≠ 0 := Finset.card_ne_zero.mpr ⟨x, hmemP⟩
        exact hne hP_zero
      have hlt5 : ArithmeticFunction.cardFactors (n - x) < 5 := by
        have hne0 : n - x ≠ 0 := by omega
        have hmf_ge2 : 2 ≤ (n - x).minFac := (Nat.minFac_prime (by omega : n - x ≠ 1)).two_le
        have hprod_ge : (n - x).minFac ^ ArithmeticFunction.cardFactors (n - x) ≤ n - x := by
          rw [ArithmeticFunction.cardFactors_apply]
          calc (n - x).minFac ^ (n - x).primeFactorsList.length
              ≤ (n - x).primeFactorsList.prod := hlist_pow (n - x).primeFactorsList (n - x).minFac fun p hp => by
                have hp_prime := Nat.prime_of_mem_primeFactorsList hp
                have hp_dvd := Nat.dvd_of_mem_primeFactorsList hp
                exact Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd
            _ = n - x := Nat.prod_primeFactorsList hne0
        have hlt_pow : (n - x).minFac ^ ArithmeticFunction.cardFactors (n - x) <
            (n - x).minFac ^ 5 := lt_of_le_of_lt hprod_ge (lt_of_lt_of_le (by omega : n - x < n) (le_of_lt hrough))
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < (n - x).minFac)).mp hlt_pow
      have hge2 : 2 ≤ ArithmeticFunction.cardFactors (n - x) := by
        have hne0 : n - x ≠ 0 := by omega
        have hlen_eq : ArithmeticFunction.cardFactors (n - x) = (n - x).primeFactorsList.length :=
          ArithmeticFunction.cardFactors_apply
        rw [hlen_eq]
        match hl : (n - x).primeFactorsList with
        | [] =>
          have hprod := Nat.prod_primeFactorsList hne0
          rw [hl, List.prod_nil] at hprod
          omega
        | [p] =>
          have hprod := Nat.prod_primeFactorsList hne0
          rw [hl, List.prod_singleton] at hprod
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n - x) (by rw [hl]; simp)
          rw [← hprod] at hnot_prime
          exact False.elim (hnot_prime hp_pr)
        | p :: q :: rest =>
          simp only [List.length_cons]
          omega
      have hlio : ArithmeticFunction.liouville (n - x) =
          (-1 : ℤ) ^ ArithmeticFunction.cardFactors (n - x) :=
        ArithmeticFunction.liouville_apply (by omega : n - x ≠ 0)
      rw [hlio]
      have hcases : ArithmeticFunction.cardFactors (n - x) = 2 ∨
          ArithmeticFunction.cardFactors (n - x) = 3 ∨
          ArithmeticFunction.cardFactors (n - x) = 4 := by omega
      rcases hcases with h2 | h3 | h4
      · simp [h2]
      · simp [h3]; norm_num
      · simp [h4]
    change (∑ x ∈ C n, (ArithmeticFunction.liouville (n - x) : ℝ)) = _
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hM_eq : ∑ _x ∈ C n, (1 : ℝ) = M n := by
      simp [M]
    have hT_eq : ∑ x ∈ C n, (if ArithmeticFunction.cardFactors (n - x) = 3 then (1 : ℝ) else 0) = T n 3 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hM_eq, hT_eq]
  have hT3_ge : (3 / 10 : ℝ) * M n ≤ T n 3 := by linarith
  -- Part 3: Remove non-squarefree rows
  have hsub : ((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3) ⊆
      ((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3 ∧ Squarefree (n - x)) ∪
      ((C n).filter fun x => ¬ Squarefree (n - x)) := by
    intro x hx
    rw [Finset.mem_union]
    have hxC := (Finset.mem_filter.mp hx).1
    have hx3 := (Finset.mem_filter.mp hx).2
    by_cases hsf : Squarefree (n - x)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxC, hx3, hsf⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hxC, hsf⟩)
  have hcard_le : T n 3 ≤
      (((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3 ∧ Squarefree (n - x)).card : ℝ) +
      (((C n).filter fun x => ¬ Squarefree (n - x)).card : ℝ) := by
    have hnat : ((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3).card ≤
        ((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3 ∧ Squarefree (n - x)).card +
        ((C n).filter fun x => ¬ Squarefree (n - x)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (((C n).filter fun x => ArithmeticFunction.cardFactors (n - x) = 3).card : ℝ) ≤ _
    rw [← Nat.cast_add]
    exact_mod_cast hnat
  linarith
