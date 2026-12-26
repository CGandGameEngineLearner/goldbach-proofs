import Mathlib

theorem Conjectures.Goldbach.RoughDoublyLogSmoothSquarefreeLowerBound : (by
  classical
  exact
    (∀ (k : ℕ), 1 ≤ k →
      ((k.factorial : ℕ) : ℝ) ≤
        Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) ∧
    (∀ (y k : ℕ),
      let Pset := (Finset.Icc 2 y).filter Nat.Prime
      1 ≤ k → k ≤ Pset.card →
      Nat.choose Pset.card k ≤
        ((Finset.Icc 1 (y ^ k)).filter
          (fun s => Squarefree s ∧ ∀ p : ℕ, Nat.Prime p → p ∣ s → p ≤ y)).card) ∧
    (∀ (P k : ℕ) (y : ℝ), 1 ≤ k → 2 * k ≤ P → 1 ≤ y →
      (1 / (Real.exp 1 * (k : ℝ))) *
          ((Real.exp 1 * ((P : ℝ) - (k : ℝ))) / ((k : ℝ) * Real.sqrt y)) ^ k ≤
        ((Nat.choose P k : ℕ) : ℝ) / Real.sqrt (y ^ k)) ∧
    (∀ (c₁ C₁ : ℝ), 0 < c₁ → 0 < C₁ →
      ∃ A : ℝ, 0 < A ∧ ∃ U₀ : ℝ, 4 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
        let y : ℝ := A * U ^ 2 * (Real.log U) ^ 2
        16 ≤ y ∧
        C₁ * (Real.exp U) ^ 3 <
          Real.exp (c₁ * Real.sqrt y / Real.log y) / (Real.exp 1 * y) ∧
        Real.exp (c₁ * Real.sqrt y) ≤ Real.exp (Real.exp U) / 2000)) := by
  classical
  have h1 : ∀ (k : ℕ), 1 ≤ k →
      ((k.factorial : ℕ) : ℝ) ≤
        Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have he : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
      simp [he]
    | succ k hk ih =>
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hstep : Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
        have hadd := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
        have hbase : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))) := by
          have : -(1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            field_simp [hk1pos.ne']
            ring
          linarith
        have hpow : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤
            (Real.exp (-(1 / ((k + 1 : ℕ) : ℝ)))) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hbase (k + 1)
        have hexp : (Real.exp (-(1 / ((k + 1 : ℕ) : ℝ)))) ^ (k + 1) = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_nat_mul]
          have : ((k + 1 : ℕ) : ℝ) * -(1 / ((k + 1 : ℕ) : ℝ)) = -1 := by
            field_simp [hk1pos.ne']
          rw [this, Real.exp_neg]
        rw [hexp, div_pow] at hpow
        have hpow' : (k : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤ 1 / Real.exp 1 := by
          simpa [one_div] using hpow
        rw [div_le_div_iff₀ (by positivity) hepos] at hpow'
        linarith
      have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hfac]
      calc ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
            mul_le_mul_of_nonneg_left ih hk1pos.le
        _ = (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) *
              ((Real.exp 1 * (k : ℝ) ^ (k + 1)) / (Real.exp 1) ^ (k + 1)) := by
            rw [div_pow, pow_succ, pow_succ]
            field_simp [hepos.ne']
        _ ≤ (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) *
              (((k + 1 : ℕ) : ℝ) ^ (k + 1) / (Real.exp 1) ^ (k + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right hstep (by positivity)
        _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
            rw [div_pow]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro y k
    dsimp only
    intro _hk _hkcard
    set Pset := (Finset.Icc 2 y).filter Nat.Prime
    have hcard : Nat.choose Pset.card k = (Pset.powersetCard k).card :=
      (Finset.card_powersetCard k Pset).symm
    rw [hcard]
    have hdvd_prod : ∀ {p : ℕ} {S : Finset ℕ}, Nat.Prime p → p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
      intro p S hp
      induction S using Finset.induction_on with
      | empty =>
        intro hd
        simp at hd
        exact (hp.ne_one hd).elim
      | @insert a S ha ih =>
        intro hd
        rw [Finset.prod_insert ha] at hd
        rcases hp.dvd_mul.mp hd with hpa | hpS
        · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
        · rcases ih hpS with ⟨q, hq, hpq⟩
          exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
    refine Finset.card_le_card_of_injOn (fun B => ∏ p ∈ B, p) ?_ ?_
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      rcases hB with ⟨hBsub, hBcard⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hprimes : ∀ p ∈ B, Nat.Prime p ∧ 2 ≤ p ∧ p ≤ y := by
        intro p hp
        have hp' := hBsub hp
        rw [Finset.mem_filter, Finset.mem_Icc] at hp'
        exact ⟨hp'.2, hp'.1.1, hp'.1.2⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.one_le_prod fun p hp => by
          have := (hprimes p hp).2.1
          omega
      · calc ∏ p ∈ B, p
            ≤ ∏ _p ∈ B, y := Finset.prod_le_prod (fun p hp => (hprimes p hp).2.2)
          _ = y ^ B.card := Finset.prod_const y
          _ = y ^ k := by rw [hBcard]
      · have hsq : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → Squarefree (∏ p ∈ S, p) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            simp
          | @insert a S ha ih =>
            intro hS
            rw [Finset.prod_insert ha]
            have haP : Nat.Prime a := hS a (Finset.mem_insert_self a S)
            have hSP : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
              rw [Nat.coprime_prod_right_iff]
              intro p hp
              rw [haP.coprime_iff_not_dvd]
              intro hdvd
              have hpeq : a = p := (Nat.prime_dvd_prime_iff_eq haP (hSP p hp)).mp hdvd
              exact ha (hpeq ▸ hp)
            exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih hSP⟩
        exact hsq B fun p hp => (hprimes p hp).1
      · intro p hp hdvd
        rcases hdvd_prod hp hdvd with ⟨q, hq, hpq⟩
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hprimes q hq).1).mp hpq
        rw [hpeq]
        exact (hprimes q hq).2.2
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
      have hsub : ∀ A B : Finset ℕ, A ⊆ Pset → B ⊆ Pset →
          (∏ p ∈ A, p) = (∏ p ∈ B, p) → A ⊆ B := by
        intro A B hA hB hprod p hp
        have hpA : Nat.Prime p := (Finset.mem_filter.mp (hA hp)).2
        have hdvd : p ∣ ∏ q ∈ B, q := by
          rw [← hprod]
          exact Finset.dvd_prod_of_mem id hp
        rcases hdvd_prod hpA hdvd with ⟨q, hq, hpq⟩
        have hqB : Nat.Prime q := (Finset.mem_filter.mp (hB hq)).2
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpA hqB).mp hpq
        exact hpeq ▸ hq
      exact Finset.Subset.antisymm (hsub B₁ B₂ hB₁.1 hB₂.1 heq) (hsub B₂ B₁ hB₂.1 hB₁.1 heq.symm)
  · intro P k y hk h2k hy
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hsypos : (0 : ℝ) < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
    have hsyk : Real.sqrt (y ^ k) = (Real.sqrt y) ^ k := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt hy0]
    have hfac_pos : (0 : ℝ) < ((k.factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdesc : ∀ m : ℕ, (P - m) ^ m ≤ Nat.descFactorial P m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, pow_succ]
        calc (P - (m + 1)) ^ m * (P - (m + 1))
            ≤ (P - m) ^ m * (P - m) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) m) (by omega)
          _ ≤ Nat.descFactorial P m * (P - m) := Nat.mul_le_mul_right _ ih
          _ = (P - m) * Nat.descFactorial P m := Nat.mul_comm _ _
    have hchoose_mul : Nat.descFactorial P k = Nat.choose P k * k.factorial :=
      Nat.descFactorial_eq_factorial_mul_choose P k |>.trans (Nat.mul_comm _ _)
    have hchoose_lb : (((P - k : ℕ) : ℝ) ^ k) ≤ ((Nat.choose P k : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) := by
      have : (P - k) ^ k ≤ Nat.choose P k * k.factorial := (hdesc k).trans_eq hchoose_mul
      exact_mod_cast this
    have hPsub : ((P - k : ℕ) : ℝ) = (P : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hPsub] at hchoose_lb
    have hfac_ub := h1 k hk
    have hPmk_nn : (0 : ℝ) ≤ (P : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show k ≤ P by omega)
      linarith
    rw [hsyk]
    have hmul_eq : (1 / (Real.exp 1 * (k : ℝ))) *
          ((Real.exp 1 * ((P : ℝ) - (k : ℝ))) / ((k : ℝ) * Real.sqrt y)) ^ k =
        (((P : ℝ) - (k : ℝ)) ^ k / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)) /
          (Real.sqrt y) ^ k := by
      rw [div_pow, mul_pow, mul_pow, div_pow]
      field_simp [hepos.ne', hkpos.ne', hsypos.ne']
    rw [hmul_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ((P : ℝ) - (k : ℝ)) ^ k
        ≤ ((Nat.choose P k : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) := hchoose_lb
      _ ≤ ((Nat.choose P k : ℕ) : ℝ) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left hfac_ub (Nat.cast_nonneg _)
  · intro c₁ C₁ hc₁ hC₁
    refine ⟨(20 / c₁) ^ 2, by positivity, ?_⟩
    let A : ℝ := (20 / c₁) ^ 2
    have hApos : 0 < A := by positivity
    let U₀ : ℝ := max 186 (max A (max (16 / A) (720 * C₁ * Real.exp 1 + 1)))
    refine ⟨U₀, le_trans (by norm_num) (le_max_left _ _), ?_⟩
    intro U hU
    dsimp only
    set y : ℝ := A * U ^ 2 * (Real.log U) ^ 2
    have hU186 : 186 ≤ U := le_trans (le_max_left _ _) hU
    have hUA : A ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU
    have hU16A : 16 / A ≤ U :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hU
    have hUC : 720 * C₁ * Real.exp 1 + 1 ≤ U :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hU
    have hUpos : 0 < U := by linarith
    have he1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlogU_ge1 : 1 ≤ Real.log U := by
      rw [Real.le_log_iff_exp_le hUpos]
      linarith
    have hlogU_pos : 0 < Real.log U := by linarith
    have hlogU_leU : Real.log U ≤ U := by
      have := Real.log_le_sub_one_of_pos hUpos
      linarith
    have hy16 : 16 ≤ y := by
      have h16le : 16 ≤ A * U := by
        have := mul_le_mul_of_nonneg_left hU16A hApos.le
        field_simp [hApos.ne'] at this
        linarith
      have hU_le_U2 : U ≤ U ^ 2 := by nlinarith
      have h1_le_log2 : 1 ≤ (Real.log U) ^ 2 := by nlinarith
      calc (16 : ℝ) ≤ A * U := h16le
        _ ≤ A * U ^ 2 := mul_le_mul_of_nonneg_left hU_le_U2 hApos.le
        _ ≤ A * U ^ 2 * (Real.log U) ^ 2 := le_mul_of_one_le_right (by positivity) h1_le_log2
    have hypos : 0 < y := by linarith
    have hylt : 1 < y := by linarith
    have hlogy_pos : 0 < Real.log y := Real.log_pos hylt
    have hy_le_U5 : y ≤ U ^ 5 := by
      have h1 : A * U ^ 2 ≤ U * U ^ 2 := mul_le_mul_of_nonneg_right hUA (by positivity)
      have h2 : (Real.log U) ^ 2 ≤ U ^ 2 := by nlinarith
      calc y = A * U ^ 2 * (Real.log U) ^ 2 := rfl
        _ ≤ (U * U ^ 2) * U ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = U ^ 5 := by ring
    have hlogy_le : Real.log y ≤ 5 * Real.log U := by
      calc Real.log y ≤ Real.log (U ^ 5) := Real.log_le_log hypos hy_le_U5
        _ = 5 * Real.log U := by rw [Real.log_pow]; norm_num
    have hsqrty : c₁ * Real.sqrt y = 20 * U * Real.log U := by
      have hy_sq : y = ((20 / c₁) * U * Real.log U) ^ 2 := by
        simp only [y, A]
        ring
      rw [hy_sq, Real.sqrt_sq (by positivity)]
      field_simp [hc₁.ne']
    have hratio : 4 * U ≤ c₁ * Real.sqrt y / Real.log y := by
      rw [hsqrty, le_div_iff₀ hlogy_pos]
      nlinarith
    refine ⟨hy16, ?_, ?_⟩
    · have hpow6 : U ^ 6 / 720 ≤ Real.exp U := by
        have := Real.pow_div_factorial_le_exp U hUpos.le 6
        norm_num [Nat.factorial] at this
        exact this
      have hmain : C₁ * Real.exp 1 * y < Real.exp U := by
        have h1 : C₁ * Real.exp 1 * y ≤ C₁ * Real.exp 1 * U ^ 5 := by
          have : 0 < C₁ * Real.exp 1 := by positivity
          nlinarith
        have h2 : C₁ * Real.exp 1 * U ^ 5 < U ^ 6 / 720 := by
          have : 720 * C₁ * Real.exp 1 < U := by linarith
          have hU5 : 0 < U ^ 5 := by positivity
          nlinarith
        linarith
      rw [lt_div_iff₀ (by positivity)]
      calc C₁ * (Real.exp U) ^ 3 * (Real.exp 1 * y)
          = (C₁ * Real.exp 1 * y) * (Real.exp U) ^ 3 := by ring
        _ < Real.exp U * (Real.exp U) ^ 3 :=
            mul_lt_mul_of_pos_right hmain (by positivity)
        _ = Real.exp (4 * U) := by
            rw [show (4 : ℝ) * U = U + 3 * U by ring, Real.exp_add]
            congr 1
            rw [show (3 : ℝ) * U = (3 : ℕ) * U by norm_num, Real.exp_nat_mul]
        _ ≤ Real.exp (c₁ * Real.sqrt y / Real.log y) := Real.exp_le_exp.mpr hratio
    · have h2le : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h2000 : (2000 : ℝ) ≤ Real.exp 11 := by
        calc (2000 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) h2le 11
          _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow3 : U ^ 3 / 6 ≤ Real.exp U := by
        have := Real.pow_div_factorial_le_exp U hUpos.le 3
        norm_num [Nat.factorial] at this
        exact this
      have hexp_bound : 11 + c₁ * Real.sqrt y ≤ Real.exp U := by
        rw [hsqrty]
        have h1 : 20 * U * Real.log U ≤ 20 * U ^ 2 := by nlinarith
        have h2 : 11 + 20 * U ^ 2 ≤ U ^ 3 / 6 := by nlinarith
        linarith
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)]
      calc Real.exp (c₁ * Real.sqrt y) * 2000
          ≤ Real.exp (c₁ * Real.sqrt y) * Real.exp 11 :=
            mul_le_mul_of_nonneg_left h2000 (by positivity)
        _ = Real.exp (11 + c₁ * Real.sqrt y) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (Real.exp U) := Real.exp_le_exp.mpr hexp_bound
