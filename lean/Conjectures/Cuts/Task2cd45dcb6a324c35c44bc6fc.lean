import Mathlib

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
