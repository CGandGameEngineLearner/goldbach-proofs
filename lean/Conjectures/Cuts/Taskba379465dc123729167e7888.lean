import Mathlib

section JSPart0

namespace Conjectures.Goldbach.ExplicitPsiSubTheta_aux

open Finset

theorem psi_sum_eq_chebyshev (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [Chebyshev.psi, hIcc]

theorem theta_sum_eq_chebyshev (x : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [Chebyshev.theta]
  simp only [Finset.sum_filter]
  rw [hIcc]

theorem bound {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlog hlog2.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hdiv
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
    ring
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
        ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
    by_cases hN : 2 ≤ N
    · have h2 : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
      calc (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
          = f 2 + ∑ n ∈ Finset.Ioc 2 N, f n :=
            (Finset.add_sum_Ioc_eq_sum_Icc (f := f) hN).symm
        _ = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
              ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
            rw [h2]
            norm_num [f]
        _ ≤ _ := le_rfl
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      exact add_nonneg (Chebyshev.theta_nonneg _)
        (Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _)
  have hsq : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ Real.log 4 * Real.sqrt x := by
    calc Chebyshev.theta (x ^ ((1 : ℝ) / 2))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 2) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2))
      _ = Real.log 4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
  have hhigh : (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
      intro n hn
      have hn3 : (3 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / n) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (n : ℝ)))
        _ ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
            gcongr
    have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N + 1 - 3 ≤ N)
      linarith
    calc (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
        ≤ ∑ _n ∈ Finset.Icc 3 N, Real.log 4 * x ^ (1 / 3 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
  have hmain : Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    calc Chebyshev.psi x - Chebyshev.theta x
        = ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hdiff
      _ ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
            ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hsplit
      _ ≤ Real.log 4 * Real.sqrt x +
            (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
          rw [hlog4]
          field_simp
  exact ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), hmain⟩

end Conjectures.Goldbach.ExplicitPsiSubTheta_aux

theorem Conjectures.Goldbach.ExplicitPsiSubTheta :
    let ψ := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n; let θ := fun x : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ); ∀ x : ℝ, 2 ≤ x → 0 ≤ ψ x - θ x ∧ ψ x - θ x ≤ Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  dsimp only
  intro x hx
  rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
    Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev]
  exact Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx
end JSPart0

section JSPart1

namespace GMlarge

lemma prod_ratio_le_card_add_one :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨m, hmS, hmax⟩ : ∃ m, m ∈ S ∧ ∀ p ∈ S, p ≤ m :=
        ⟨S.max' hne, Finset.max'_mem S hne, fun p hp => Finset.le_max' S p hp⟩
      have h2m : 2 ≤ m := hS m hmS
      have hmcast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hcard : S.card ≤ m - 1 := by
        have hsub : S ⊆ Finset.Icc 2 m := fun p hp =>
          Finset.mem_Icc.mpr ⟨hS p hp, hmax p hp⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        omega
      have hkey : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by
        have hr : (S.card : ℝ) ≤ (m : ℝ) - 1 := by
          have h2 : (S.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hsplit : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ)
            = (S.card : ℝ) + (S.card : ℝ) / ((m : ℝ) - 1) := by
          field_simp [hm1.ne']
          ring
        have h4 : (S.card : ℝ) / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hr
        rw [hsplit]
        linarith
      have hIH : ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ((S.erase m).card : ℝ) + 1 :=
        IH (S.erase m) (Finset.erase_ssubset hmS)
          (fun p hp => hS p (Finset.mem_of_mem_erase hp))
      calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
          = (∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))) * ((m : ℝ) / ((m : ℝ) - 1)) :=
            (Finset.prod_erase_mul S (fun p => (p : ℝ) / ((p : ℝ) - 1)) hmS).symm
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1)) := by
            ring
        _ ≤ ((m : ℝ) / ((m : ℝ) - 1)) * (((S.erase m).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hIH (div_pos hm0 hm1).le
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) := by
            have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨m, hmS⟩
            rw [Finset.card_erase_of_mem hmS, Nat.cast_sub h1]
            ring
        _ ≤ (S.card : ℝ) + 1 := hkey

lemma one_le_prod_pred :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) → (1 : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hS
    rw [Finset.prod_insert ha]
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hS a (Finset.mem_insert_self a s)
    nlinarith [ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]

theorem totient_ratio_le (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + Real.log q / Real.log 2 := by
  have hqpos : 0 < q := by omega
  have hmem : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hphi : (Nat.totient q : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    exact h1.ne'
  have hB1 : (1 : ℝ) ≤ ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    one_le_prod_pred q.primeFactors hmem
  have hB : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hB1))
  have hpred : ∀ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 :=
    fun p hp => by rw [Nat.cast_sub (by have := hmem p hp; omega), Nat.cast_one]
  have heq : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ))
      = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := Finset.prod_congr rfl hpred
  have hcast : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
      = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    calc (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
        = ((Nat.totient q * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
          rw [Nat.totient_mul_prod_primeFactors]
      _ = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_prod, heq]
  have hmain : (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
    refine (div_eq_div_iff hphi hB).mpr ?_
    calc (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1)
        = (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) := hcast.symm
      _ = (∏ p ∈ q.primeFactors, (p : ℝ)) * (Nat.totient q : ℝ) := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card = ∏ _ ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod (fun p hp => hmem p hp)
      _ ≤ q := Nat.le_of_dvd hqpos (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have h1 : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by
      have h1' : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpow
      simpa using h1'
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    exact h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  calc (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := hmain
    _ = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [Finset.prod_div_distrib]
    _ ≤ (q.primeFactors.card : ℝ) + 1 := prod_ratio_le_card_add_one q.primeFactors hmem
    _ ≤ 1 + Real.log q / Real.log 2 := by linarith

end GMlarge

theorem Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc : ∀ (x1 : ℝ) (x2 x3 : ℕ), (100 : ℝ) ≤ x1 → √x1 ≤ ↑x2 → |∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with x6 ≡ x3 [MOD x2], ArithmeticFunction.vonMangoldt x6 - x1 / ↑x2.totient| ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2) := by
  intro x q a hx hq
  let L := Real.log x
  let Q := Real.log (q:ℝ)
  let s := Real.sqrt x
  let B := L^2/(8*Real.pi) + Q*L/(2*Real.pi) + 3/4*L + 1/2*Q
  have hx0 : 0 < x := by linarith
  have hs : 10 ≤ s := by dsimp [s]; exact (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < (q:ℝ) := by change s ≤ _ at hq; linarith
  have hqn : 0 < q := by exact_mod_cast hq0
  have hsq : s*s=x := Real.mul_self_sqrt hx0.le
  have hL : 4 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^6) (by linarith : (2:ℝ)^6≤x)
    rw [Real.log_pow] at h; norm_num at h; dsimp [L]; linarith [Real.log_two_gt_d9]
  have hQ : L/2 ≤ Q := by simpa [s,L,Q,Real.log_sqrt hx0.le] using Real.log_le_log hs0 hq
  have hQ0 : 0 ≤ Q := by linarith
  have hquad : L/8 ≤ L^2/(8*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L-Real.pi by linarith [Real.pi_lt_four])]
  have hcross : Q/2 ≤ Q*L/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hQ0 (show 0 ≤ L-Real.pi by linarith [Real.pi_lt_four])]
  have hB : (11/10:ℝ)*L ≤ B := by dsimp [B]; linarith
  have hfrac : x / (q:ℝ) ≤ s := by
    apply (div_le_iff₀ hq0).2
    rw [←hsq]; exact mul_le_mul_of_nonneg_left hq hs0.le
  let T := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])
  have hcard : T.card ≤ ⌊x⌋₊ / q + 1 := by
    have H : T.card ≤ (Finset.range (⌊x⌋₊ / q+1)).card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => n/q)
      · intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
      · intro n hn m hm he
        have hmod := (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
        change n % q = m % q at hmod
        have h1 := Nat.div_add_mod n q
        have h2 := Nat.div_add_mod m q
        change n/q=m/q at he
        rw [he,hmod] at h1
        omega
    simpa using H
  have hd' : ((⌊x⌋₊/q:ℕ):ℝ) ≤ x/q := by
    apply (le_div_iff₀ hq0).2
    refine le_trans ?_ (Nat.floor_le hx0.le)
    exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ q
  have hcount : (T.card:ℝ) ≤ s+1 := by
    have : (T.card:ℝ) ≤ ((⌊x⌋₊/q:ℕ):ℝ)+1 := by exact_mod_cast hcard
    linarith
  have hsum : (∑ n ∈ T, ArithmeticFunction.vonMangoldt n) ≤ s*B := by
    calc
      _ ≤ ∑ _n ∈ T, L := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0<n by omega)) ?_)
        exact (show (n:ℝ) ≤ (⌊x⌋₊:ℝ) by exact_mod_cast h2).trans (Nat.floor_le hx0.le)
      _ ≤ (s+1)*L := by simpa using mul_le_mul_of_nonneg_right hcount (by linarith : 0≤L)
      _ ≤ s*B := by
        nlinarith [mul_le_mul_of_nonneg_left hB hs0.le, mul_nonneg (show (0:ℝ)≤ s - 10 by linarith) (show (0:ℝ)≤L by linarith)]
  have hmain : x / (q.totient:ℝ) ≤ s*B := by
    have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqn
    have hr := GMlarge.totient_ratio_le q (by omega)
    have hlog2 := Real.log_two_gt_d9
    have hb : Q/Real.log 2 ≤ (3/2:ℝ)*Q := by
      apply (div_le_iff₀ (by linarith)).2
      nlinarith [mul_nonneg hQ0 (show 0 ≤ Real.log 2-2/3 by linarith)]
    have hr' : (q:ℝ)/q.totient ≤ 1+3/2*Q := by change _ ≤ 1+Q/_ at hr; linarith
    have fact : x / (q.totient:ℝ) = (x/q)*((q:ℝ)/q.totient) := by field_simp
    rw [fact]
    by_cases hqx : (q:ℝ) ≤ x
    · have hl : Q≤L := Real.log_le_log hq0 hqx
      have hbr : 1+3/2*Q ≤ B := by dsimp [B]; linarith
      exact mul_le_mul hfrac (hr'.trans hbr) (by positivity) hs0.le
    · have hf : x/(q:ℝ) ≤ 1 := (div_le_one hq0).2 (le_of_not_ge hqx)
      have hbr : 1+3/2*Q ≤ s*B := by
        have he : 1+Q/2 ≤ B := by dsimp [B]; linarith
        nlinarith [mul_le_mul_of_nonneg_left he hs0.le,mul_nonneg (show (0:ℝ)≤ s - 10 by linarith) hQ0]
      exact (mul_le_mul hf hr' (by positivity) zero_le_one).trans (by simpa using hbr)
  have hnon : 0 ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n := Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  change |(∑ n ∈ T, ArithmeticFunction.vonMangoldt n)-x/(q.totient:ℝ)| ≤ s*B
  rw [abs_le]; constructor <;> linarith [show 0 ≤ x/(q.totient:ℝ) by positivity]
end JSPart1

section JSPart2

open Finset Real MeasureTheory
namespace JSAbel
noncomputable def theta (d a : ℕ) (t : ℝ) :=
  ∑ n ∈ (Icc 0 ⌊t⌋₊).filter (fun n : ℕ => n.Prime ∧ n ≡ a [MOD d]), log (n:ℝ)
noncomputable def count (d a : ℕ) (t : ℝ) := ((range (⌊t⌋₊+1)).filter (fun n : ℕ => n.Prime ∧ n ≡ a [MOD d])).card
noncomputable def error (d a : ℕ) (t : ℝ) := (theta d a t - t/(d.totient:ℝ))/(t*(log t)^2)

theorem thetaInt (d a : ℕ) (x : ℝ) : IntegrableOn (fun t => theta d a t/(t*log t^2)) (Set.Icc 2 x) volume := by
  conv => arg 1; ext; rw [theta, div_eq_mul_one_div,mul_comm,sum_filter]
  refine integrableOn_mul_sum_Icc _ (by simp) <| ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
  have h0 : t≠0 := by linarith [ht.1]
  have h1 : log t≠0 := (log_pos (by linarith [ht.1])).ne'
  have hden : t*log t^2 ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ h1)
  fun_prop (disch := assumption)

theorem count_eq (d a : ℕ) {x : ℝ} (hx : 2≤x) :
    (count d a x : ℝ) = theta d a x/log x + ∫ t in 2..x, theta d a t/(t*log t^2) := by
  let w : ℕ → ℝ := fun n => if n.Prime ∧ n ≡ a [MOD d] then log n else 0
  have hw (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, w n = theta d a t := by simp [theta,w,sum_filter]
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * w n
  · rw [count,card_eq_sum_ones,Nat.range_succ_eq_Icc_zero,sum_filter]
    push_cast
    apply sum_congr rfl; intro n hn
    by_cases h : n.Prime ∧ n ≡ a [MOD d]
    · have hlog : log (n:ℝ)≠0 := log_ne_zero_of_pos_of_ne_one (by exact_mod_cast h.1.pos) (by exact_mod_cast h.1.ne_one)
      simp [h,w,hlog]
    · simp [h,w]
  rw [sum_mul_eq_sub_integral_mul₁ w (f:=fun t : ℝ => (log t)⁻¹) (by simp [w]) (by simp [w]),←intervalIntegral.integral_of_le hx]
  · simp_rw [hw]
    have H : (∫ t in 2..x, deriv (fun z => (log z)⁻¹) t * theta d a t) =
        ∫ t in 2..x, -(theta d a t/(t*log t^2)) := intervalIntegral.integral_congr fun t _ => by simp [field]
    rw [H,intervalIntegral.integral_neg]; ring
  · intro t ht
    have h0 : t≠0 := by linarith [ht.1]
    have hl : log t≠0 := (log_pos (by linarith [ht.1])).ne'
    fun_prop (disch := assumption)
  · refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_ (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
    have h0 : t≠0 := by linarith [ht.1]
    have hlog : log t ^ 2 ≠ 0 := pow_ne_zero 2 (log_pos (by linarith [ht.1] : 1<t)).ne'
    exact ContinuousAt.continuousWithinAt <| by fun_prop (disch:=assumption)

theorem error_int (d a : ℕ) {x : ℝ} (hx : 2≤x) : IntervalIntegrable (error d a) volume 2 x := by
  have hθ : IntervalIntegrable (fun t => theta d a t/(t*log t^2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2 (thetaInt d a x)
  have hv := (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num : (1:ℝ)<2) (by linarith : 1<x)).div_const (d.totient:ℝ)
  apply (hθ.sub hv).congr
  intro t ht
  rw [Set.uIoc_of_le hx] at ht
  have h0 : t≠0 := by linarith [ht.1]
  unfold error; by_cases hp : (d.totient:ℝ)=0 <;> simp [hp,field]

theorem identity (d a : ℕ) {x : ℝ} (hx : 2≤x) :
    (count d a x:ℝ) - (∫ t in (2:ℝ)..x, 1/log t)/(d.totient:ℝ) =
      (theta d a x-x/(d.totient:ℝ))/log x + (∫ t in 2..x, error d a t) + 2/(log 2*(d.totient:ℝ)) := by
  let U := fun t : ℝ => 1/log t
  let V := fun t : ℝ => 1/log t^2
  have hU : IntervalIntegrable U volume 2 x := by
    apply ContinuousOn.intervalIntegrable; intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have h0 : t≠0 := by linarith [ht.1]
    have hl : log t≠0 := (log_pos (by linarith [ht.1])).ne'
    apply ContinuousAt.continuousWithinAt; unfold U; fun_prop (disch:=assumption)
  have hV : IntervalIntegrable V volume 2 x := Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have main := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t:ℝ => t/log t) (f':=fun t => U t-V t)
    (a:=2) (b:=x) (fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      have h0 : t≠0 := by linarith [ht.1]
      have hl : log t≠0 := (log_pos (by linarith [ht.1])).ne'
      convert (hasDerivAt_id t).div (Real.hasDerivAt_log h0) hl using 1
      · rfl
      · unfold U V; simp; field_simp) (hU.sub hV)
  rw [intervalIntegral.integral_sub hU hV] at main
  have hθ : IntervalIntegrable (fun t => theta d a t/(t*log t^2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2 (thetaInt d a x)
  have herr : (∫ t in 2..x,error d a t) = (∫ t in 2..x,theta d a t/(t*log t^2)) - (∫ t in 2..x,V t)/(d.totient:ℝ) := by
    rw [←intervalIntegral.integral_div, ←intervalIntegral.integral_sub hθ (hV.div_const _)]
    apply intervalIntegral.integral_congr; intro t ht; rw [Set.uIcc_of_le hx] at ht
    have h0 : t≠0 := by linarith [ht.1]
    unfold error V; by_cases hp : (d.totient:ℝ)=0 <;> simp [hp,field]
  rw [count_eq d a hx,herr]
  change _ - (∫ t in 2..x,U t)/(d.totient:ℝ) = _
  rw [sub_eq_iff_eq_add.mp main]
  ring
theorem theta_basic (d a : ℕ) (t : ℝ) (ht : 2≤t) : 0≤theta d a t ∧ theta d a t≤t*log t := by
  let S := (Icc 0 ⌊t⌋₊).filter (fun n : ℕ => n.Prime ∧ n ≡ a [MOD d])
  have hsub : S ⊆ Icc 1 ⌊t⌋₊ := by
    intro n hn; obtain ⟨hn',hnp,_⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hnp.pos,(mem_Icc.mp hn').2⟩
  have hc : S.card ≤ ⌊t⌋₊ := (card_le_card hsub).trans (by simp)
  have hl : 0≤log t := log_nonneg (by linarith)
  constructor
  · apply sum_nonneg; intro n hn; exact log_nonneg (by exact_mod_cast (mem_filter.mp hn).2.1.pos)
  · calc
      _ ≤ ∑ _n ∈ S, log t := by
        apply sum_le_sum; intro n hn
        apply log_le_log (by exact_mod_cast (mem_filter.mp hn).2.1.pos)
        exact (Nat.cast_le.mpr (mem_Icc.mp (hsub hn)).2).trans (Nat.floor_le (by linarith))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))) hl

theorem low (d a : ℕ) (hd : 3≤d) (t : ℝ) (ht : 2≤t) : |error d a t| ≤ 3 := by
  obtain ⟨hθ₀,hθ⟩ := theta_basic d a t ht
  have ht0 : 0<t := by linarith
  have hlog : 2/3 ≤ log t := by linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ)<2) ht]
  have hl0 : 0 < log t := by linarith
  have hc : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
  have hmain := div_le_self ht0.le hc
  have hmain0 : 0≤t/(d.totient:ℝ) := by positivity
  unfold error; rw [abs_div,abs_of_pos (mul_pos ht0 (sq_pos_of_pos hl0)),div_le_iff₀ (mul_pos ht0 (sq_pos_of_pos hl0))]
  have he : log t ≤ 3*log t^2 := by nlinarith [mul_nonneg hl0.le (show 0≤3*log t-1 by linarith)]
  have hb : 1 ≤ 3*log t^2 := by nlinarith [sq_nonneg (log t-2/3)]
  apply abs_le.mpr
  constructor <;> nlinarith only [hθ₀,hθ,hmain,hmain0,mul_le_mul_of_nonneg_left he ht0.le,mul_le_mul_of_nonneg_left hb ht0.le]

theorem middle (d a : ℕ) (hd : 3≤d) (x t : ℝ) (hx : 0<x) (hL : 42≤log x)
    (ht : sqrt (sqrt x) ≤ t) (ht2 : 2≤t) : |error d a t| ≤ 4/log x := by
  obtain ⟨hθ₀,hθ⟩ := theta_basic d a t ht2
  have ht0 : 0<t := by linarith
  have hlog := log_le_log (sqrt_pos.2 (sqrt_pos.2 hx)) ht
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hx.le] at hlog
  have h1 : 1 ≤ log t := by linarith
  have hl0 : 0 < log t := by linarith
  have hc : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
  have hmain := div_le_self ht0.le hc
  have hmain0 : 0≤t/(d.totient:ℝ) := by positivity
  have ht' := le_mul_of_one_le_right ht0.le h1
  have hnum : |theta d a t - t/(d.totient:ℝ)| ≤ t*log t := by
    apply abs_le.mpr; constructor <;> linarith
  unfold error; rw [abs_div,abs_of_pos (mul_pos ht0 (sq_pos_of_pos hl0))]
  calc
    _ ≤ (t*log t)/(t*log t^2) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1/log t := by field_simp
    _ ≤ _ := (div_le_div_iff₀ hl0 (by linarith : 0<log x)).2 (by linarith)

end JSAbel
end JSPart2

section JSPart3
open Real Set MeasureTheory
namespace AbelThree
theorem bound (x : ℝ) (f : ℝ → ℝ) (hx : 4*10^18 ≤ x)
    (hf : IntervalIntegrable f volume 2 x)
    (h1 : ∀ t ∈ Icc 2 (sqrt (sqrt x)), |f t| ≤ 3)
    (h2 : ∀ t ∈ Icc (sqrt (sqrt x)) (sqrt x), |f t| ≤ 4/log x)
    (h3 : ∀ t ∈ Icc (sqrt x) x, |f t| ≤ (5/24 + (21/8)/log x + 8/(log x)^2)/sqrt t) :
    |∫ t in (2:ℝ)..x, f t| ≤ sqrt x*(0.001 + 5/12 + (37/4)/log x + 16/(log x)^2) := by
  let Y := sqrt x
  let Z := sqrt Y
  let A := 5/24 + (21/8)/log x + 8/(log x)^2
  have hx0 : 0 ≤ x := by linarith
  have hlog := log_pos (by linarith : 1 < x)
  have hy0 : 2000000000 ≤ Y := (Real.le_sqrt (by norm_num) hx0).mpr (by linarith)
  have hz0 : 3000 ≤ Z := (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)).mpr (by linarith)
  have hzsq : Z^2=Y := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hysq : Y^2=x := Real.sq_sqrt hx0
  have h2z : 2 ≤ Z := by linarith
  have hzy : Z ≤ Y := by nlinarith [mul_nonneg (by linarith : 0≤Z) (by linarith : 0≤Z-1)]
  have hyx : Y ≤ x := by nlinarith [mul_nonneg (by linarith : 0≤Y) (by linarith : 0≤Y-1)]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have seg {a b : ℝ} (ha : 2≤a) (hab : a≤b) (hb : b≤x) : IntervalIntegrable f volume a b :=
    hf.mono_set (by rw [uIcc_of_le hab,uIcc_of_le (by linarith : 2≤x)]; exact Icc_subset_Icc ha hb)
  have hlow := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=(2:ℝ)) (b:=Z) (C:=3)
    (fun t ht => by rw [uIoc_of_le h2z] at ht; exact (Real.norm_eq_abs _).trans_le (h1 t ⟨ht.1.le,ht.2⟩))
  have hmid := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=Z) (b:=Y) (C:=4/log x)
    (fun t ht => by rw [uIoc_of_le hzy] at ht; exact (Real.norm_eq_abs _).trans_le (h2 t ⟨ht.1.le,ht.2⟩))
  have hint : IntervalIntegrable (fun t : ℝ => A/sqrt t) volume Y x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hyx] at ht
    have hpos : 0<t := by linarith [ht.1]
    exact (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
  have hd (t : ℝ) (ht : t∈uIcc Y x) :
      HasDerivAt (fun s : ℝ => (2*A)*sqrt s) (A/sqrt t) t := by
    rw [uIcc_of_le hyx] at ht
    have hpos : 0<t := by linarith [ht.1]
    convert (Real.hasDerivAt_sqrt hpos.ne').const_mul (2*A) using 1 <;> ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le (f:=f) (μ:=volume) hyx
    (Filter.Eventually.of_forall (fun t ht => (Real.norm_eq_abs _).trans_le (h3 t ⟨ht.1.le,ht.2⟩))) hint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h2z)] at hlow
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hzy)] at hmid
  have hlow' : |∫ t in (2:ℝ)..Z, f t| ≤ 0.001*Y := by
    nlinarith [mul_nonneg (by linarith : 0≤Z) (by linarith : 0≤Z-3000)]
  have hmid' := hmid.trans (mul_le_mul_of_nonneg_left (show Y-Z ≤ Y by linarith) (by positivity))
  have hhigh' : |∫ t in Y..x, f t| ≤ 2*A*Y := by
    change _ ≤ 2*A*Y-2*A*sqrt Y at hh
    exact hh.trans (sub_le_self _ (by positivity))
  rw [← intervalIntegral.integral_add_adjacent_intervals (seg (by norm_num) (h2z.trans hzy) hyx) (seg (h2z.trans hzy) hyx le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (seg (by norm_num) h2z (hzy.trans hyx)) (seg h2z hzy hyx)]
  calc
    _ ≤ |(∫ t in (2:ℝ)..Z, f t) + (∫ t in Z..Y, f t)| + |∫ t in Y..x, f t| := abs_add_le _ _
    _ ≤ (|∫ t in (2:ℝ)..Z, f t| + |∫ t in Z..Y, f t|) + |∫ t in Y..x, f t| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hlow' hmid') hhigh'
    _ = _ := by dsimp [A,Y]; ring
end AbelThree
end JSPart3

section JSPart4

namespace JSBudget

theorem absorb (L : ℝ) (hL : 42 ≤ L) :
    1 + 0.002 + 2/L + 0.001 + 5/12 + (37/4)/L + 16/L^2 + 0.001 ≤
      (6 + 1/Real.pi)/4 + 6/L := by
  have hpi : (1:ℝ)/4 ≤ 1/Real.pi :=
    one_div_le_one_div_of_le Real.pi_pos (le_of_lt (lt_of_lt_of_le Real.pi_lt_d4 (by norm_num)))
  have h1 : (21/4 : ℝ)/L ≤ (21/4)/42 := by gcongr
  have h2 : (16 : ℝ)/L^2 ≤ 16/42^2 := by gcongr
  have he : 2/L + (37/4)/L = 6/L + (21/4)/L := by ring
  linarith

theorem combine (s L L₀ : ℝ) (hs : 0 ≤ s) (h₀ : 42 ≤ L₀) (hL : L₀ ≤ L) :
    s*(3*L/(8*Real.pi)+1+0.002+2/L) +
      s*(0.001+5/12+(37/4)/L+16/L^2) + 0.001*s ≤
      (3/(8*Real.pi) + (6+1/Real.pi)/(4*L₀) + 6/L₀^2)*s*L := by
  have hpos : 0 < L := by linarith
  have h₀pos : 0 < L₀ := by linarith
  have hn := absorb L (h₀.trans hL)
  have hcomp : (3/(8*Real.pi)+(6+1/Real.pi)/(4*L)+6/L^2) ≤
      3/(8*Real.pi)+(6+1/Real.pi)/(4*L₀)+6/L₀^2 := by gcongr
  calc
    _ ≤ s*(3*L/(8*Real.pi)+(6+1/Real.pi)/4+6/L) := by
      have h := mul_le_mul_of_nonneg_left hn hs
      linarith only [h]
    _ = (3/(8*Real.pi)+(6+1/Real.pi)/(4*L)+6/L^2)*s*L := by
      field_simp [hpos.ne', Real.pi_pos.ne']
    _ ≤ _ := by gcongr

theorem liTwo_nonneg : 0 ≤ Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' k : ℕ, Real.log 2^(k+1) / (((k+1:ℕ) : ℝ) * ((k+1).factorial : ℝ)) := by
  have h : (2/3:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log 2 := by linarith
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hb
  have hi : (Real.log 2)⁻¹ ≤ 3/2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    linarith
  apply add_nonneg _ (tsum_nonneg fun k => by positivity)
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem log_lower {x : ℝ} (hx : 4*10^18 ≤ x) : 42 ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).2
  have h : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp 42 = (Real.exp 1)^42 := by
      simp
    _ ≤ (2.72:ℝ)^42 := pow_le_pow_left₀ (Real.exp_pos 1).le h _
    _ ≤ 4*10^18 := by norm_num
    _ ≤ x := hx

theorem base_bound {x : ℝ} {d : ℕ} (hx : 4*10^18 ≤ x) (hd : 0 < d) :
    2 / (Real.log 2 * (d.totient:ℝ)) ≤ 0.001 * Real.sqrt x := by
  have hφ : (1:ℝ) ≤ (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hden : 1/2 ≤ Real.log 2 * (d.totient:ℝ) := by
    simpa using mul_le_mul hlog hφ (by norm_num) (by positivity)
  have hs : (4000:ℝ) ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  calc
    2 / (Real.log 2 * (d.totient:ℝ)) ≤ (4:ℝ) := (div_le_iff₀ (by linarith only [hden])).2 (by linarith only [hden])
    _ ≤ _ := by linarith

end JSBudget
end JSPart4

section JSPart5

open Finset Real
namespace JSTheta
noncomputable def psi (d a : ℕ) (t : ℝ) := ∑ n ∈ (Icc 1 ⌊t⌋₊).filter (fun n => n ≡ a [MOD d]), ArithmeticFunction.vonMangoldt n

def GM : Prop := ∀ (t : ℝ) (d a : ℕ), 100 ≤ t → 3 ≤ d → (d:ℝ) < √t → a.Coprime d →
    |psi d a t-t/d.totient| ≤ √t*(log t^2/(8*π)+log d*log t/(2*π)+3/4*log t+1/2*log d)

private theorem gm_all (h : GM) {t : ℝ} {d a : ℕ} (ht : 100 ≤ t) (hd : 3 ≤ d) (hc : a.Coprime d) :
    |psi d a t-t/d.totient| ≤ √t*(log t^2/(8*π)+log d*log t/(2*π)+3/4*log t+1/2*log d) := by
  rcases lt_or_ge (d:ℝ) (√t) with hh|hh
  · exact h _ _ _ ht hd hh hc
  · exact Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc _ _ _ ht hh

theorem gap (d a : ℕ) (t : ℝ) (ht : 2 ≤ t) :
    0 ≤ psi d a t - JSAbel.theta d a t ∧
    psi d a t - JSAbel.theta d a t ≤ log 4 * √t + 2*t^(1/3:ℝ)*log t := by
  let I := Icc 1 ⌊t⌋₊
  let S := I.filter (fun n => n ≡ a [MOD d])
  let w (n : ℕ) : ℝ := if n.Prime then log n else 0
  let e (n : ℕ) := ArithmeticFunction.vonMangoldt n - w n
  have he (n : ℕ) : 0 ≤ e n := by
    by_cases hp : n.Prime
    · simp [e,w,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simpa [e,w,hp] using ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  have hset : (Icc 0 ⌊t⌋₊).filter (fun n : ℕ => n.Prime ∧ n ≡ a [MOD d]) = S.filter Nat.Prime := by
    ext n
    simp only [S,I,mem_filter,mem_Icc,zero_le,true_and]
    constructor
    · rintro ⟨hu,hp,hm⟩; exact ⟨⟨⟨hp.one_le,hu⟩,hm⟩,hp⟩
    · rintro ⟨⟨⟨_,hu⟩,hm⟩,hp⟩; exact ⟨hu,hp,hm⟩
  have hsum : psi d a t - JSAbel.theta d a t = ∑ n ∈ S,e n := by
    unfold JSAbel.theta; rw [hset,sum_filter]
    exact (sum_sub_distrib ..).symm
  rw [hsum]
  constructor
  · exact sum_nonneg fun n _ => he n
  · have hall := (Conjectures.Goldbach.ExplicitPsiSubTheta t ht).2
    dsimp only at hall
    rw [sum_filter] at hall
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => he n)).trans (by
      simpa only [e,w,I,sum_sub_distrib] using hall)

private theorem sixth {t K : ℝ} (hK : 0 < K) (ht : K^6 ≤ t) :
    K*t^(1/3:ℝ) ≤ √t := by
  have ht' : 0 ≤ t := (pow_nonneg hK.le _).trans ht
  have hh := Real.rpow_le_rpow (pow_nonneg hK.le _) ht (by norm_num : (0:ℝ)≤1/6)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le] at hh
  norm_num at hh
  calc K*t^(1/3:ℝ) ≤ t^(1/6:ℝ)*t^(1/3:ℝ) := mul_le_mul_of_nonneg_right hh (by positivity)
       _ = √t := by rw [←Real.rpow_add' ht' (by norm_num),Real.sqrt_eq_rpow]; norm_num

private theorem raw (h : GM) {t K : ℝ} {d a : ℕ} (ht : 100 ≤ t) (hd : 3 ≤ d)
    (hc : a.Coprime d) (hK : 0<K) (htK : K^6 ≤ t) :
    |JSAbel.theta d a t-t/d.totient| ≤ √t * (log t^2/(8*π)+log d*log t/(2*π)+3/4*log t+1/2*log d+2+2*log t/K) := by
  have hg := gap d a t (by linarith)
  have hh := gm_all h ht hd hc
  have hl : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hl0 := Real.log_nonneg (show 1≤t by linarith)
  have hf := sixth hK htK
  have hp : 2*t^(1/3:ℝ)*log t ≤ √t*(2*log t/K) := by
    rw [mul_div_assoc',le_div_iff₀ hK]
    nlinarith only [mul_le_mul_of_nonneg_right hf hl0]
  rw [abs_le] at hh ⊢
  have h4 := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg t)
  constructor <;> nlinarith only [hh.1,hh.2,hg.1,hg.2,h4,hp,show 0 ≤ √t*(2*log t/K) by positivity,Real.sqrt_nonneg t]

theorem endpoint (h : GM) {x : ℝ} {d a : ℕ} (hx : 4*10^18 ≤ x) (hd : 3≤d)
    (hdx : (d:ℝ) ≤ √x) (hc : a.Coprime d) :
    |(JSAbel.theta d a x - x/d.totient)/log x| ≤
      √x*(3*log x/(8*π)+1+0.002+2/log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hq := Real.log_le_log hd0 hdx
  rw [Real.log_sqrt hx0.le] at hq
  have hh := raw h (K:=1000) (t:=x) (by linarith) hd hc (by norm_num) (by linarith)
  have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hl.le) (show (0:ℝ)≤2*π by positivity)
  rw [abs_div,abs_of_pos hl,div_le_iff₀ hl]
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hh' : log x ^ 2 / (8 * π) + (log x/2)*log x/(2*π)+3/4*log x+1/2*(log x/2)+2+2*log x/1000
      = (3*log x/(8*π)+1+0.002+2/log x)*log x := by field_simp; ring
  linarith


theorem high (h : GM) {x t : ℝ} {d a : ℕ} (hx : 4*10^18 ≤ x) (hd : 3≤d)
    (hdx : (d:ℝ) ≤ √x) (hc : a.Coprime d) (ht : √x ≤ t) :
    |JSAbel.error d a t| ≤ (5/24+(21/8)/(log x)+8/(log x)^2)/√t := by
  have hx0 : 0<x := by linarith
  have hs : 2000000000 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have ht' : 2000000000 ≤ t := hs.trans ht
  have ht0 : 0<t := by linarith
  have hlx : 0<log x := Real.log_pos (by linarith)
  have hl : 0<log t := Real.log_pos (by linarith)
  have hlt := Real.log_le_log (Real.sqrt_pos.mpr hx0) ht
  rw [Real.log_sqrt hx0.le] at hlt
  have hq := Real.log_le_log (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d) (hdx.trans ht)
  have hh := raw h (K:=32) (t:=t) (by linarith) hd hc (by norm_num) (by linarith)
  have hprod := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hl.le) (show (0:ℝ)≤2*π by positivity)
  have hcoef : log t^2/(8*π)+log d*log t/(2*π)+3/4*log t+1/2*log d+2+2*log t/32
       ≤ (5/(8*π))*log t^2+(21/16)*log t+2 := by
    have hr : log t^2/(8*π)+log t*log t/(2*π)=5/(8*π)*log t^2 := by ring
    linarith
  have hpi : (5:ℝ)/(8*π) ≤ 5/24 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.pi_gt_three]
  have hf1 : (21/16:ℝ)/log t ≤ (21/8)/log x := by
    rw [div_le_div_iff₀ hl hlx]; linarith
  have hf2 : (2:ℝ)/log t^2 ≤ 8/log x^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ log x/2) hl.le |>.mpr hlt]
  have hnorm : (5/(8*π))+(21/16)/log t + 2/log t^2 ≤ 5/24+(21/8)/log x+8/log x^2 := by linarith
  have hs0 := Real.sqrt_pos.mpr ht0
  unfold JSAbel.error
  rw [abs_div,abs_of_pos (mul_pos ht0 (pow_pos hl 2))]
  calc
    _ ≤ (√t*((5/(8*π))*log t^2+(21/16)*log t+2))/(t*log t^2) :=
      div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hcoef hs0.le)) (by positivity)
    _ = ((5/(8*π))+(21/16)/log t+2/log t^2)/√t := by
      field_simp [hl.ne',ht0.ne',hs0.ne']; nlinarith only [Real.sq_sqrt ht0.le]
    _ ≤ _ := div_le_div_of_nonneg_right hnorm hs0.le
end JSTheta
end JSPart5

open MeasureTheory

theorem Conjectures.Cuts.Taskba379465dc123729167e7888 : ((∀ (x1 : ℝ) (x2 x3 : ℕ), (100 : ℝ) ≤ x1 → (3 : ℕ) ≤ x2 → ↑x2 < √x1 → x3.Coprime x2 → |∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with x8 ≡ x3 [MOD x2], ArithmeticFunction.vonMangoldt x8 - x1 / ↑x2.totient| ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) →   have x2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log (2 : ℝ)) + ∑' (x2 : ℕ), Real.log (2 : ℝ) ^ (x2 + (1 : ℕ)) / (↑(x2 + (1 : ℕ)) * ↑(x2 + (1 : ℕ)).factorial);   ∀ (x3 : ℝ),     (4 : ℝ) * (10 : ℝ) ^ (18 : ℕ) ≤ x3 →       have x5 : ℝ := (3 : ℝ) / ((8 : ℝ) * Real.pi) + ((6 : ℝ) + (1 : ℝ) / Real.pi) / ((4 : ℝ) * Real.log x3) + (6 : ℝ) / Real.log x3 ^ (2 : ℕ) + x2 / (√x3 * Real.log x3);       ∀ (x6 : ℝ), x3 ≤ x6 → ∀ (x8 x9 : ℕ), (3 : ℕ) ≤ x8 → ↑x8 ≤ √x6 → x9.Coprime x8 → |↑{x13 ∈ Finset.range (⌊x6⌋₊ + (1 : ℕ)) | Nat.Prime x13 ∧ x13 ≡ x9 [MOD x8]}.card - (∫ (x13 : ℝ) in (2 : ℝ)..x6, (1 : ℝ) / Real.log x13) / ↑x8.totient| ≤ x5 * √x6 * Real.log x6) := by
  intro gm c X hX C x hx d a hd hdX ha
  have hbig := hX.trans hx
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hlogX := JSBudget.log_lower hX
  have hX0 : 0 < X := by linarith
  have hLX := Real.log_le_log hX0 hx
  have hL := hlogX.trans hLX
  have hs : 4 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).2 (by linarith)
  have hz : 2 ≤ Real.sqrt (Real.sqrt x) := (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)).2 (by linarith)
  have hinteg := AbelThree.bound x (JSAbel.error d a) hbig (JSAbel.error_int d a hx2)
    (fun t ht => JSAbel.low d a hd t ht.1)
    (fun t ht => JSAbel.middle d a hd x t hx0 hL ht.1 (hz.trans ht.1))
    (fun t ht => JSTheta.high gm hbig hd hdX ha ht.1)
  have hend := JSTheta.endpoint gm hbig hd hdX ha
  have hbase := JSBudget.base_bound (d := d) hbig (by omega)
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbabs : |2/(Real.log 2*(d.totient:ℝ))| ≤ 0.001*Real.sqrt x := by
    rwa [abs_of_nonneg (by positivity)]
  have hc : 0 ≤ c := JSBudget.liTwo_nonneg
  have hlogpos : 0 ≤ Real.log X := by linarith
  have hcoef : 3/(8*Real.pi)+(6+1/Real.pi)/(4*Real.log X)+6/(Real.log X)^2 ≤ C :=
    le_add_of_nonneg_right (div_nonneg hc (mul_nonneg (Real.sqrt_nonneg X) hlogpos))
  change |(JSAbel.count d a x:ℝ) - (∫ t in (2:ℝ)..x,1/Real.log t)/(d.totient:ℝ)| ≤ _
  rw [JSAbel.identity d a hx2]
  have tri (a b c : ℝ) : |a+b+c| ≤ |a|+|b|+|c| :=
    (abs_add_le (a+b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))
  exact (tri _ _ _).trans <| (add_le_add (add_le_add hend hinteg) hbabs).trans <|
    (JSBudget.combine (Real.sqrt x) (Real.log x) (Real.log X) (Real.sqrt_nonneg _) hlogX hLX).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) (by linarith)