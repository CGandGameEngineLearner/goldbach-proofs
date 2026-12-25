import Mathlib

private def chi4Aux (d : ℕ) : ℝ :=
  if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1

private def chi4SumAux (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, chi4Aux d

private lemma chi4Aux_mul (a b : ℕ) : chi4Aux (a * b) = chi4Aux a * chi4Aux b := by
  unfold chi4Aux
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  have hab2 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by
    rw [Nat.mul_mod, ha2, hb2, ← Nat.mul_mod]
  have hab4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := by
    rw [Nat.mul_mod]
  rw [hab2, hab4, ha2, hb2]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

private lemma chi4SumAux_mul_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    chi4SumAux (a * b) = chi4SumAux a * chi4SumAux b := by
  unfold chi4SumAux
  rw [Nat.divisors_mul, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun d _ => (Nat.gcd d a, Nat.gcd d b)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_mul] at hd
    rcases hd with ⟨da, hda, db, hdb, rfl⟩
    rw [Finset.mem_product]
    constructor
    · rw [Nat.mem_divisors] at hda ⊢
      exact ⟨Nat.gcd_dvd_right _ _, hda.2⟩
    · rw [Nat.mem_divisors] at hdb ⊢
      exact ⟨Nat.gcd_dvd_right _ _, hdb.2⟩
  · intro d1 hd1 d2 hd2 heq
    rw [Prod.mk.injEq] at heq
    rw [Finset.mem_mul] at hd1 hd2
    rcases hd1 with ⟨da1, hda1, db1, hdb1, rfl⟩
    rcases hd2 with ⟨da2, hda2, db2, hdb2, rfl⟩
    rw [Nat.mem_divisors] at hda1 hdb1 hda2 hdb2
    have h1a : Nat.gcd (da1 * db1) a = da1 := by
      have hcb : Nat.Coprime db1 a := hcop.symm.coprime_dvd_left hdb1.1
      rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left hda1.1]
    have h1b : Nat.gcd (da1 * db1) b = db1 := by
      have hca : Nat.Coprime da1 b := hcop.coprime_dvd_left hda1.1
      rw [hca.gcd_mul_left_cancel, Nat.gcd_eq_left hdb1.1]
    have h2a : Nat.gcd (da2 * db2) a = da2 := by
      have hcb : Nat.Coprime db2 a := hcop.symm.coprime_dvd_left hdb2.1
      rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left hda2.1]
    have h2b : Nat.gcd (da2 * db2) b = db2 := by
      have hca : Nat.Coprime da2 b := hcop.coprime_dvd_left hda2.1
      rw [hca.gcd_mul_left_cancel, Nat.gcd_eq_left hdb2.1]
    rw [h1a, h2a] at heq
    rw [h1b, h2b] at heq
    rw [heq.1, heq.2]
  · intro p hp
    rw [Finset.mem_product] at hp
    refine ⟨p.1 * p.2, ?_, ?_⟩
    · rw [Finset.mem_mul]
      exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
    · have h1 := (Nat.mem_divisors.mp hp.1).1
      have h2 := (Nat.mem_divisors.mp hp.2).1
      apply Prod.ext
      · have hcb : Nat.Coprime p.2 a := hcop.symm.coprime_dvd_left h2
        rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left h1]
      · have hca : Nat.Coprime p.1 b := hcop.coprime_dvd_left h1
        rw [hca.gcd_mul_left_cancel, Nat.gcd_eq_left h2]
  · intro d hd
    rw [Finset.mem_mul] at hd
    rcases hd with ⟨da, hda, db, hdb, rfl⟩
    rw [Nat.mem_divisors] at hda hdb
    have h1a : Nat.gcd (da * db) a = da := by
      have hcb : Nat.Coprime db a := hcop.symm.coprime_dvd_left hdb.1
      rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left hda.1]
    have h1b : Nat.gcd (da * db) b = db := by
      have hca : Nat.Coprime da b := hcop.coprime_dvd_left hda.1
      rw [hca.gcd_mul_left_cancel, Nat.gcd_eq_left hdb.1]
    rw [h1a, h1b, chi4Aux_mul]

private lemma chi4SumAux_prime_pow (p e : ℕ) (hp : p.Prime) :
    0 ≤ chi4SumAux (p ^ e) := by
  unfold chi4SumAux
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  by_cases hp2 : p = 2
  · subst hp2
    have hsum : ∑ x ∈ Finset.range (e + 1), chi4Aux (2 ^ x) = 1 := by
      induction e with
      | zero => simp [chi4Aux]
      | succ e ih =>
        rw [Finset.sum_range_succ, ih]
        have h0 : chi4Aux (2 ^ (e + 1)) = 0 := by
          unfold chi4Aux
          have hdvd : 2 ∣ 2 ^ (e + 1) := dvd_pow_self 2 (Nat.succ_ne_zero e)
          have hmod : 2 ^ (e + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [hmod]
        linarith
    linarith
  · have hpodd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have hpm : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hpm with h1 | h3
    · have hnn : ∀ x ∈ Finset.range (e + 1), 0 ≤ chi4Aux (p ^ x) := by
        intro x _
        unfold chi4Aux
        have hxmod4 : p ^ x % 4 = 1 := by
          rw [Nat.pow_mod, h1, one_pow]
          norm_num
        have hxmod2 : p ^ x % 2 = 1 := by omega
        simp [hxmod2, hxmod4]
      exact Finset.sum_nonneg hnn
    · have hval : ∀ x : ℕ, chi4Aux (p ^ x) = (-1 : ℝ) ^ x := by
        intro x
        induction x with
        | zero => simp [chi4Aux]
        | succ x ih =>
          rw [pow_succ, chi4Aux_mul, ih, pow_succ]
          have hpval : chi4Aux p = -1 := by
            unfold chi4Aux
            simp [hpodd, h3]
          rw [hpval]
      have hgeom : ∀ m : ℕ, 0 ≤ ∑ x ∈ Finset.range (m + 1), (-1 : ℝ) ^ x := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          by_cases hm : Even m
          · rcases hm with ⟨t, rfl⟩
            have hstep : ∑ x ∈ Finset.range (t + t + 1 + 1), (-1 : ℝ) ^ x =
                (∑ x ∈ Finset.range (t + t + 1), (-1 : ℝ) ^ x) + (-1 : ℝ) ^ (t + t + 1) :=
              Finset.sum_range_succ _ _
            rw [hstep]
            have hprev : ∑ x ∈ Finset.range (t + t + 1), (-1 : ℝ) ^ x = 1 := by
              clear ih hstep
              induction t with
              | zero => simp
              | succ t iht =>
                have : (t + 1) + (t + 1) + 1 = (t + t + 1) + 1 + 1 := by omega
                rw [this, Finset.sum_range_succ, Finset.sum_range_succ, iht]
                have hodd : (-1 : ℝ) ^ (t + t + 1) = -1 := by
                  rw [show t + t + 1 = 2 * t + 1 by omega, pow_add, pow_mul]
                  norm_num
                have hev : (-1 : ℝ) ^ (t + t + 1 + 1) = 1 := by
                  rw [show t + t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
                  norm_num
                rw [hodd, hev]
                ring
            rw [hprev]
            have hodd : (-1 : ℝ) ^ (t + t + 1) = -1 := by
              rw [show t + t + 1 = 2 * t + 1 by omega, pow_add, pow_mul]
              norm_num
            rw [hodd]
            norm_num
          · have hodd_m : Odd m := Nat.not_even_iff_odd.mp hm
            rcases hodd_m with ⟨t, rfl⟩
            rw [Finset.sum_range_succ]
            have hev : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
              rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
              norm_num
            rw [hev]
            linarith
      simpa only [hval] using hgeom e

private lemma chi4SumAux_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ chi4SumAux n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      simp [chi4SumAux, chi4Aux]
    · set p := n.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime h1
      set e := n.factorization p with he_def
      have hdvd_pe : p ^ e ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ e with hm_def
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' hdvd_pe
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hm_pos : 1 ≤ m := by
        by_contra h
        push Not at h
        have hm0 : m = 0 := Nat.lt_one_iff.mp h
        rw [hm0, mul_zero] at hmul
        omega
      have hp_not_dvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ e) m := by
        exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left e
      have hpe_ge2 : 2 ≤ p ^ e := by
        have he_pos : 1 ≤ e := by
          have : p ∣ n := Nat.minFac_dvd n
          exact Nat.Prime.factorization_pos_of_dvd hp (by omega) this
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
          _ = n := hmul
      rw [← hmul, chi4SumAux_mul_coprime hcop]
      exact mul_nonneg (chi4SumAux_prime_pow p e hp) (ih m hm_lt hm_pos)

private lemma chi4SumAux_le_card (n : ℕ) : chi4SumAux n ≤ (n.divisors.card : ℝ) := by
  unfold chi4SumAux
  have hle : ∀ d ∈ n.divisors, chi4Aux d ≤ (1 : ℝ) := by
    intro d _
    unfold chi4Aux
    split_ifs <;> norm_num
  calc ∑ d ∈ n.divisors, chi4Aux d
      ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum hle
    _ = (n.divisors.card : ℝ) := by simp

private lemma abel_prime_removal (f : ℕ → ℝ) (n₀ H : ℕ) (M : ℝ)
    (hn₀ : 2 ≤ n₀) (hH : n₀ + 1 < H) (_hM : 0 ≤ M)
    (hbound : ∀ n ∈ Finset.Ico n₀ H,
      |∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) * f p| ≤ M) :
    |∑ p ∈ (Finset.Ioo n₀ H).filter Nat.Prime, f p| ≤
      2 * M / Real.log ((n₀ + 1 : ℕ) : ℝ) := by
  set S : ℕ → ℝ := fun n => ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) * f p
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := by
    intro k hk
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < k)
  have hlog_mono : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      1 / Real.log (b : ℝ) ≤ 1 / Real.log (a : ℝ) := by
    intro a b ha hab
    have hpa : 0 < Real.log (a : ℝ) := hlog_pos a ha
    have hle : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)
    exact one_div_le_one_div_of_le hpa hle
  have hsbp : ∀ m : ℕ, n₀ + 1 ≤ m →
      ∑ p ∈ (Finset.Ioo n₀ (m + 1)).filter Nat.Prime, f p =
        S m / Real.log (m : ℝ) - S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (n₀ + 1) m,
          S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hset : (Finset.Ioo n₀ (n₀ + 1 + 1)).filter Nat.Prime =
          if (n₀ + 1).Prime then {n₀ + 1} else ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        split_ifs with hp
        · simp only [Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨⟨by omega, by omega⟩, hp⟩
        · simp only [Finset.notMem_empty, iff_false, not_and]
          intro h hp'
          have : p = n₀ + 1 := by omega
          exact hp (this ▸ hp')
      rw [hset]
      have hIco : Finset.Ico (n₀ + 1) (n₀ + 1) = ∅ := by simp
      rw [hIco, Finset.sum_empty, add_zero]
      have hSdiff : S (n₀ + 1) - S n₀ =
          if (n₀ + 1).Prime then Real.log ((n₀ + 1 : ℕ) : ℝ) * f (n₀ + 1) else 0 := by
        dsimp only [S]
        have hins : Finset.Icc 2 (n₀ + 1) = insert (n₀ + 1) (Finset.Icc 2 n₀) := by
          ext p
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hins, Finset.filter_insert]
        split_ifs with hp
        · have hnot : n₀ + 1 ∉ (Finset.Icc 2 n₀).filter Nat.Prime := by
            simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
            intro h; omega
          rw [Finset.sum_insert hnot]
          ring
        · ring
      have hlogne : Real.log ((n₀ + 1 : ℕ) : ℝ) ≠ 0 := (hlog_pos (n₀ + 1) (by omega)).ne'
      rw [← sub_div, hSdiff]
      split_ifs with hp
      · simp only [Finset.sum_singleton]
        field_simp [hlogne]
      · simp only [Finset.sum_empty, zero_div]
    | succ m hm ih =>
      have hsplit : (Finset.Ioo n₀ (m + 1 + 1)).filter Nat.Prime =
          (if (m + 1).Prime then insert (m + 1) else id)
            ((Finset.Ioo n₀ (m + 1)).filter Nat.Prime) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        split_ifs with hp
        · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo]
          constructor
          · intro ⟨⟨h1, h2⟩, hpp⟩
            by_cases hpm : p = m + 1
            · left; exact hpm
            · right; exact ⟨⟨h1, by omega⟩, hpp⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hpp⟩)
            · exact ⟨⟨by omega, by omega⟩, hp⟩
            · exact ⟨⟨h1, by omega⟩, hpp⟩
        · simp only [id_eq, Finset.mem_filter, Finset.mem_Ioo]
          constructor
          · intro ⟨⟨h1, h2⟩, hpp⟩
            have hne : p ≠ m + 1 := by intro h; exact hp (h ▸ hpp)
            exact ⟨⟨h1, by omega⟩, hpp⟩
          · intro ⟨⟨h1, h2⟩, hpp⟩
            exact ⟨⟨h1, by omega⟩, hpp⟩
      have hSdiff : S (m + 1) - S m =
          if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) * f (m + 1) else 0 := by
        dsimp only [S]
        have hins : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext p
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hins, Finset.filter_insert]
        split_ifs with hp
        · have hnot : m + 1 ∉ (Finset.Icc 2 m).filter Nat.Prime := by
            simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
            intro h; omega
          rw [Finset.sum_insert hnot]
          ring
        · ring
      have hstep_sum :
          ∑ p ∈ (Finset.Ioo n₀ (m + 1 + 1)).filter Nat.Prime, f p =
            (∑ p ∈ (Finset.Ioo n₀ (m + 1)).filter Nat.Prime, f p) +
              (S (m + 1) - S m) / Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [hsplit, hSdiff]
        have hlogne : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 := (hlog_pos (m + 1) (by omega)).ne'
        split_ifs with hp
        · have hnot : m + 1 ∉ (Finset.Ioo n₀ (m + 1)).filter Nat.Prime := by
            simp only [Finset.mem_filter, Finset.mem_Ioo, not_and]
            intro h; omega
          rw [Finset.sum_insert hnot]
          field_simp [hlogne]
          ring
        · simp only [id_eq, zero_div, add_zero]
      have hIco_step : Finset.Ico (n₀ + 1) (m + 1) = insert m (Finset.Ico (n₀ + 1) m) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hm_not : m ∉ Finset.Ico (n₀ + 1) m := by
        simp only [Finset.mem_Ico, not_and]
        intro _; omega
      rw [hstep_sum, ih, hIco_step, Finset.sum_insert hm_not]
      ring
  have hH_eq : H = (H - 1) + 1 := by omega
  have hmain := hsbp (H - 1) (by omega)
  rw [← hH_eq] at hmain
  rw [hmain]
  have hlogH : 0 < Real.log ((H - 1 : ℕ) : ℝ) := hlog_pos (H - 1) (by omega)
  have hlogn : 0 < Real.log ((n₀ + 1 : ℕ) : ℝ) := hlog_pos (n₀ + 1) (by omega)
  have hbound_H : |S (H - 1) / Real.log ((H - 1 : ℕ) : ℝ)| ≤ M / Real.log ((H - 1 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos hlogH]
    exact div_le_div_of_nonneg_right (hbound (H - 1) (by simp only [Finset.mem_Ico]; omega)) hlogH.le
  have hbound_n : |S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ)| ≤ M / Real.log ((n₀ + 1 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos hlogn]
    exact div_le_div_of_nonneg_right (hbound n₀ (by simp only [Finset.mem_Ico]; omega)) hlogn.le
  have hbound_sum :
      |∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
        S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
      M * (1 / Real.log ((n₀ + 1 : ℕ) : ℝ) - 1 / Real.log ((H - 1 : ℕ) : ℝ)) := by
    calc |∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
            S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
            |S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
            M * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (hlog_mono k (k + 1) (by omega) (by omega))
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_right (hbound k (by simp only [Finset.mem_Ico]; omega)) hdiff_nn
      _ = M * ∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ = M * (1 / Real.log ((n₀ + 1 : ℕ) : ℝ) - 1 / Real.log ((H - 1 : ℕ) : ℝ)) := by
          congr 1
          have htel : ∀ a b : ℕ, a ≤ b →
              ∑ k ∈ Finset.Ico a b,
                (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ b hab ihb =>
              have hstep : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
                ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnot : b ∉ Finset.Ico a b := by
                simp only [Finset.mem_Ico, not_and]; intro _; omega
              rw [hstep, Finset.sum_insert hnot, ihb]
              ring
          exact htel (n₀ + 1) (H - 1) (by omega)
  have htri :
      |S (H - 1) / Real.log ((H - 1 : ℕ) : ℝ) - S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
          S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤
      |S (H - 1) / Real.log ((H - 1 : ℕ) : ℝ)| +
        |S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ)| +
        |∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
          S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| := by
    calc _ ≤ |S (H - 1) / Real.log ((H - 1 : ℕ) : ℝ) - S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ)| +
            |∑ k ∈ Finset.Ico (n₀ + 1) (H - 1),
              S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| := abs_add_le _ _
      _ ≤ _ := by
        have hsub :
            |S (H - 1) / Real.log ((H - 1 : ℕ) : ℝ) - S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ)| ≤
            |S (H - 1) / Real.log ((H - 1 : ℕ) : ℝ)| + |S n₀ / Real.log ((n₀ + 1 : ℕ) : ℝ)| :=
          abs_sub _ _
        linarith
  calc _ ≤ M / Real.log ((H - 1 : ℕ) : ℝ) + M / Real.log ((n₀ + 1 : ℕ) : ℝ) +
          M * (1 / Real.log ((n₀ + 1 : ℕ) : ℝ) - 1 / Real.log ((H - 1 : ℕ) : ℝ)) := by linarith
    _ = 2 * M / Real.log ((n₀ + 1 : ℕ) : ℝ) := by ring

private lemma abs_g_le_one (isLiouville : Bool) (n : ℕ) :
    |if isLiouville then (ArithmeticFunction.liouville n : ℝ)
     else (ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  cases isLiouville
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast h
  · simp only [↓reduceIte]
    by_cases hn : n = 0
    · subst hn
      simp [ArithmeticFunction.liouville]
    · rw [ArithmeticFunction.liouville_apply]
      have h : |(((-1 : ℤ) ^ ArithmeticFunction.cardFactors n : ℤ) : ℝ)| = 1 := by
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      exact le_of_eq h
      exact hn

private lemma log_pow_le_sqrt (m : ℕ) (hm : 1 ≤ m) (H : ℕ)
    (hH : (4 * m) ^ (4 * m) ≤ H) :
    (Real.log (H : ℝ)) ^ m ≤ Real.sqrt (H : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have : 1 ≤ (4 * m) ^ (4 * m) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by omega : 0 < H)
  have hδ_pos : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by
    positivity
  have hlog_step : Real.log (H : ℝ) ≤ (4 * (m : ℝ)) * (H : ℝ) ^ (1 / (4 * (m : ℝ))) := by
    have h1 : Real.log ((H : ℝ) ^ (1 / (4 * (m : ℝ)))) ≤ (H : ℝ) ^ (1 / (4 * (m : ℝ))) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos _)
    rw [Real.log_rpow hH_pos] at h1
    have h2 : (1 / (4 * (m : ℝ))) * Real.log (H : ℝ) ≤ (H : ℝ) ^ (1 / (4 * (m : ℝ))) := by
      linarith
    have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 h4m_pos.le
    have hcancel : (4 * (m : ℝ)) * (1 / (4 * (m : ℝ)) * Real.log (H : ℝ)) = Real.log (H : ℝ) := by
      field_simp [h4m_pos.ne']
    linarith
  have hlog_nn : 0 ≤ Real.log (H : ℝ) :=
    Real.log_nonneg (by
      have : 1 ≤ (4 * m) ^ (4 * m) := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast (by omega : 1 ≤ H))
  have hpow : (Real.log (H : ℝ)) ^ m ≤
      (4 * (m : ℝ)) ^ m * (H : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (Real.log (H : ℝ)) ^ m
        ≤ ((4 * (m : ℝ)) * (H : ℝ) ^ (1 / (4 * (m : ℝ)))) ^ m := by
          gcongr
      _ = (4 * (m : ℝ)) ^ m * ((H : ℝ) ^ (1 / (4 * (m : ℝ)))) ^ m := mul_pow _ _ _
      _ = (4 * (m : ℝ)) ^ m * (H : ℝ) ^ ((1 / (4 * (m : ℝ))) * (m : ℝ)) := by
          rw [← Real.rpow_natCast ((H : ℝ) ^ (1 / (4 * (m : ℝ)))) m, ← Real.rpow_mul hH_pos.le]
      _ = (4 * (m : ℝ)) ^ m * (H : ℝ) ^ ((1 : ℝ) / 4) := by
          congr 2
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne]
  have hbase : (4 * (m : ℝ)) ^ m ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    have hH_ge : ((4 * (m : ℝ)) ^ m) ^ (4 : ℕ) ≤ (H : ℝ) := by
      have : ((4 * (m : ℝ)) ^ m) ^ (4 : ℕ) = (4 * (m : ℝ)) ^ (4 * m) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [this]
      exact_mod_cast hH
    have hpow_le : (((4 * (m : ℝ)) ^ m) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hH_ge (by positivity)
    have hlhs : (((4 * (m : ℝ)) ^ m) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (4 * (m : ℝ)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hpow_le
  calc (Real.log (H : ℝ)) ^ m
      ≤ (4 * (m : ℝ)) ^ m * (H : ℝ) ^ ((1 : ℝ) / 4) := hpow
    _ ≤ (H : ℝ) ^ ((1 : ℝ) / 4) * (H : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hH_pos.le _)
    _ = (H : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) := (Real.rpow_add hH_pos _ _).symm
    _ = Real.sqrt (H : ℝ) := by
        rw [show (1 : ℝ) / 4 + (1 : ℝ) / 4 = (1 : ℝ) / 2 by norm_num, Real.sqrt_eq_rpow]

private lemma log_ge_two_of_ge_eight {H : ℕ} (hH : 8 ≤ H) : 2 ≤ Real.log (H : ℝ) := by
  have h1 : Real.log (8 : ℝ) ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

private lemma cs_bound_helper {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (B₁ B₂ : ℝ)
    (hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
    (hw : ∑ i ∈ s, (w i) ^ 2 ≤ B₁)
    (ha : ∑ i ∈ s, (a i) ^ 2 ≤ B₂) :
    |∑ i ∈ s, w i * a i| ≤ Real.sqrt (B₁ * B₂) := by
  have hcs : (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, (w i) ^ 2) * (∑ i ∈ s, (a i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s w a
  have hprod : (∑ i ∈ s, w i * a i) ^ 2 ≤ B₁ * B₂ :=
    hcs.trans (mul_le_mul hw ha (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hB₁)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hprod

private lemma sqrt_mul_sq_div_pow_le {A h L : ℝ} {m n : ℕ}
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hL : 1 ≤ L) (hmn : 2 * m ≤ n) :
    Real.sqrt (A * h ^ 2 / L ^ n) ≤ Real.sqrt A * h / L ^ m := by
  have hL_pos : 0 < L := by linarith
  have hpow : L ^ (2 * m) ≤ L ^ n := pow_le_pow_right₀ hL hmn
  have h1 : A * h ^ 2 / L ^ n ≤ A * (h / L ^ m) ^ 2 := by
    have heq : (L ^ m) ^ 2 = L ^ (2 * m) := by rw [← pow_mul, mul_comm]
    rw [div_pow, heq, mul_div_assoc (a := A)]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg h) (pow_pos hL_pos (2 * m)) hpow) hA
  calc Real.sqrt (A * h ^ 2 / L ^ n)
      ≤ Real.sqrt (A * (h / L ^ m) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt A * Real.sqrt ((h / L ^ m) ^ 2) := Real.sqrt_mul hA _
    _ = Real.sqrt A * (h / L ^ m) := by rw [Real.sqrt_sq (div_nonneg hh (pow_pos hL_pos m).le)]
    _ = Real.sqrt A * h / L ^ m := (mul_div_assoc _ _ _).symm

theorem Conjectures.Goldbach.RoughSignedTitchmarshAndTwoSquaresParity : (by
  classical
  exact
    let g : Bool → ℕ → ℝ := fun isLiouville n =>
      if isLiouville then (ArithmeticFunction.liouville n : ℝ)
      else (ArithmeticFunction.moebius n : ℝ)
    let chi4 : ℕ → ℝ := fun d =>
      if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1
    let chi4Sum : ℕ → ℝ := fun n => ∑ d ∈ n.divisors, chi4 d
    let factSet (k r : ℕ) : Finset (Fin k → Fin (r + 1)) :=
      (Finset.univ : Finset (Fin k → Fin (r + 1))).filter (fun m =>
        (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = r)
    let tauK (k r : ℕ) : ℕ := (factSet k r).card
    ((∀ n : ℕ, 1 ≤ n → 0 ≤ chi4Sum n ∧ chi4Sum n ≤ (n.divisors.card : ℝ)) ∧
     (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
       chi4Sum (a * b) = chi4Sum a * chi4Sum b)) ∧
    (∀ (k H : ℕ) (e : ℕ → ℕ → ℝ) (isLiouville : Bool),
      ∑ p ∈ (Finset.range H).filter Nat.Prime,
        g isLiouville (H - p) * (tauK k (H - p) : ℝ) =
      (∑ p ∈ (Finset.range H).filter Nat.Prime,
        ∑ m ∈ factSet k (H - p),
          g isLiouville (H - p) * ∏ i : Fin k, e H (m i : ℕ)) +
      (∑ p ∈ (Finset.range H).filter Nat.Prime,
        ∑ m ∈ factSet k (H - p),
          g isLiouville (H - p) * (1 - ∏ i : Fin k, e H (m i : ℕ)))) ∧
    (∀ (f : ℕ → ℝ) (n₀ H : ℕ) (M : ℝ),
      2 ≤ n₀ → n₀ + 1 < H → 0 ≤ M →
      (∀ n ∈ Finset.Ico n₀ H,
        |∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) * f p| ≤ M) →
      |∑ p ∈ (Finset.Ioo n₀ H).filter Nat.Prime, f p| ≤
        2 * M / Real.log ((n₀ + 1 : ℕ) : ℝ)) ∧
    (∀ (A_Y : ℕ → Finset ℕ) (Y : ℕ → ℝ),
      (∀ H : ℕ, 4 ≤ H → 1 ≤ Y H ∧ Y H ≤ (H : ℝ)) →
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        ∀ isLiouville : Bool,
          ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
            (∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
              g isLiouville a * ArithmeticFunction.vonMangoldt (H - a * q)) ^ 2 ≤
          C * (H : ℝ) * Y H / (Real.log (H : ℝ)) ^ A) →
      (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊, ((tauK k q : ℝ)) ^ 2 ≤
          C * ((H : ℝ) / Y H) * (Real.log (H : ℝ)) ^ (k ^ 2 - 1)) →
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ (W_k : ℕ → ℕ → ℕ → ℝ) (Exc_k Sq_k : ℕ → ℕ → Bool → ℝ),
        (∀ H n q : ℕ, |W_k H n q| ≤ (tauK k q : ℝ)) →
        (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          ∀ n ∈ Finset.Ico ⌊(H : ℝ) / (Real.log (H : ℝ)) ^ (2 * k)⌋₊ H,
          ∀ isLiouville : Bool,
            ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
              Real.log (p : ℝ) * g isLiouville (H - p) * (tauK k (H - p) : ℝ) =
              Exc_k H n isLiouville + Sq_k H n isLiouville +
              ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                W_k H n q * g isLiouville q *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    g isLiouville a * ArithmeticFunction.vonMangoldt (H - a * q) ∧
            |Exc_k H n isLiouville| ≤
              C * (H : ℝ) * (Real.log (H : ℝ)) ^ ((k : ℝ) / 2 - 1 + ε / 2) ∧
            |Sq_k H n isLiouville| ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)) →
        (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          ∑ p ∈ (Finset.range (⌊(H : ℝ) / (Real.log (H : ℝ)) ^ (2 * k)⌋₊ + 1)).filter Nat.Prime,
            (tauK k (H - p) : ℝ) ≤
          C * (H : ℝ) * (Real.log (H : ℝ)) ^ ((k : ℝ) / 2 - 2 + ε)) →
        ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          ∀ isLiouville : Bool,
            |∑ p ∈ (Finset.range H).filter Nat.Prime,
              g isLiouville (H - p) * (tauK k (H - p) : ℝ)| ≤
            C * (H : ℝ) * (Real.log (H : ℝ)) ^ ((k : ℝ) / 2 - 2 + ε)) ∧
    (∀ (A_Y : ℕ → Finset ℕ) (Y : ℕ → ℝ),
      (∀ H : ℕ, 4 ≤ H → 1 ≤ Y H ∧ Y H ≤ (H : ℝ)) →
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        ∀ isLiouville : Bool,
          ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
            (∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
              g isLiouville a * ArithmeticFunction.vonMangoldt (H - a * q)) ^ 2 ≤
          C * (H : ℝ) * Y H / (Real.log (H : ℝ)) ^ A) →
      (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊, ((q.divisors.card : ℝ)) ^ 2 ≤
          C * ((H : ℝ) / Y H) * (Real.log (H : ℝ)) ^ (3 : ℕ)) →
      ∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) →
        ∀ (W₂ : ℕ → ℕ → ℝ) (Exc₂ Sq₂ : ℕ → Bool → ℝ),
        (∀ H q : ℕ, |W₂ H q| ≤ 4 * (q.divisors.card : ℝ)) →
        (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          ∀ isLiouville : Bool,
            ∑ p ∈ (Finset.range H).filter Nat.Prime,
              Real.log (p : ℝ) * (4 * chi4Sum (H - p)) * g isLiouville (H - p) =
              Exc₂ H isLiouville + Sq₂ H isLiouville +
              ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                W₂ H q * g isLiouville q *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    g isLiouville a * ArithmeticFunction.vonMangoldt (H - a * q) ∧
            |Exc₂ H isLiouville| ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2 - ε / 2) ∧
            |Sq₂ H isLiouville| ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)) →
        (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          ∑ p ∈ (Finset.range H).filter Nat.Prime,
            Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4Sum (H - p)) ≤
          C * (H : ℝ) / (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2 - ε / 2)) →
        ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          ∀ isLiouville : Bool,
            |∑ p ∈ (Finset.range H).filter Nat.Prime,
              (4 * chi4Sum (H - p)) * g isLiouville (H - p)| ≤
            C * (H : ℝ) / (Real.log (H : ℝ)) ^ ((3 : ℝ) / 2 - ε))) := by
  classical
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨chi4SumAux_nonneg n hn, chi4SumAux_le_card n⟩
  · intro a b _ _ hcop
    exact chi4SumAux_mul_coprime hcop
  · intro k H e isLiouville
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_add_distrib]
    have hinner :
        ∀ m : Fin k → Fin (H - p + 1),
          (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
           else (ArithmeticFunction.moebius (H - p) : ℝ)) * ∏ i : Fin k, e H (m i : ℕ) +
          (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
           else (ArithmeticFunction.moebius (H - p) : ℝ)) * (1 - ∏ i : Fin k, e H (m i : ℕ)) =
          (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
           else (ArithmeticFunction.moebius (H - p) : ℝ)) := by
      intro m; ring
    simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro f n₀ H M hn₀ hH hM hbound
    exact abel_prime_removal f n₀ H M hn₀ hH hM hbound
  · intro A_Y Y hY hSY hTau k hk ε hε hε1 W_k Exc_k Sq_k hWk hDecomp hHead
    have hA_pos : (0 : ℝ) < (k ^ 2 : ℝ) + 100 := by positivity
    rcases hSY ((k ^ 2 : ℝ) + 100) hA_pos with ⟨C_E, hCE_pos, H_E, hHE4, hE_bd⟩
    rcases hTau k hk with ⟨C_T, hCT_pos, H_T, hHT4, hT_bd⟩
    rcases hDecomp with ⟨C_D, hCD_pos, H_D, hHD4, hD_bd⟩
    rcases hHead with ⟨C_H, hCH_pos, H_H, hHH4, hH_bd⟩
    set C_CS : ℝ := Real.sqrt (C_T * C_E)
    set C_M : ℝ := C_D + C_D + C_CS
    set C_fin : ℝ := 4 * C_M + C_H
    refine ⟨C_fin, by positivity, max (max (max H_E H_T) (max H_D H_H)) (max 8 ((8 * k) ^ (8 * k))),
      by omega, ?_⟩
    intro H hH hEven isLiouville
    have hH_E : H ≥ H_E := by omega
    have hH_T : H ≥ H_T := by omega
    have hH_D : H ≥ H_D := by omega
    have hH_H : H ≥ H_H := by omega
    have hH_8 : 8 ≤ H := by omega
    have hH_pow : (8 * k) ^ (8 * k) ≤ H := by omega
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hY_b := hY H (by omega)
    have hY_pos : 0 < Y H := by linarith
    set L : ℝ := Real.log (H : ℝ)
    have hL2 : 2 ≤ L := log_ge_two_of_ge_eight hH_8
    have hL1 : 1 ≤ L := by linarith
    have hL_pos : 0 < L := by linarith
    set n₀ : ℕ := ⌊(H : ℝ) / L ^ (2 * k)⌋₊
    have hLpow_le_sqrt : L ^ (2 * k) ≤ Real.sqrt (H : ℝ) := by
      have h8k : 4 * (2 * k) = 8 * k := by omega
      have := log_pow_le_sqrt (2 * k) (by omega) H (by rw [h8k]; exact hH_pow)
      simpa [L] using this
    have hdiv_ge_sqrt : Real.sqrt (H : ℝ) ≤ (H : ℝ) / L ^ (2 * k) := by
      rw [le_div_iff₀ (pow_pos hL_pos (2 * k))]
      calc Real.sqrt (H : ℝ) * L ^ (2 * k)
          ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) :=
            mul_le_mul_of_nonneg_left hLpow_le_sqrt (Real.sqrt_nonneg _)
        _ = (H : ℝ) := Real.mul_self_sqrt hH_pos.le
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (H : ℝ) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ H))
    have hn₀_ge2 : 2 ≤ n₀ := by
      exact Nat.le_floor (by linarith)
    have hLpow_ge2 : (2 : ℝ) ≤ L ^ (2 * k) := by
      calc (2 : ℝ) ≤ L := hL2
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (2 * k) := pow_le_pow_right₀ hL1 (by omega)
    have hn₀_lt : n₀ + 1 < H := by
      have h1 : (n₀ : ℝ) ≤ (H : ℝ) / L ^ (2 * k) := Nat.floor_le (by positivity)
      have h2 : (H : ℝ) / L ^ (2 * k) ≤ (H : ℝ) / 2 :=
        div_le_div_of_nonneg_left hH_pos.le (by norm_num) hLpow_ge2
      have h3 : (n₀ : ℝ) + 1 < (H : ℝ) := by
        have hH_r : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_8
        linarith
      exact_mod_cast h3
    have hlog_n₀ : L / 2 ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) := by
      have hlt : (H : ℝ) / L ^ (2 * k) < ((n₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one ((H : ℝ) / L ^ (2 * k))
      have hsqrt_le : Real.sqrt (H : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by linarith
      have hlog_s : Real.log (Real.sqrt (H : ℝ)) ≤ Real.log ((n₀ + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Real.sqrt_pos.mpr hH_pos) hsqrt_le
      rw [Real.log_sqrt hH_pos.le] at hlog_s
      linarith
    set M : ℝ := C_M * (H : ℝ) * L ^ ((k : ℝ) / 2 - 1 + ε / 2)
    have hM_nn : 0 ≤ M := by positivity
    have hpartial : ∀ n ∈ Finset.Ico n₀ H,
        |∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
          Real.log (p : ℝ) *
            ((if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
              else (ArithmeticFunction.moebius (H - p) : ℝ)) *
             (((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
               (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ))| ≤ M := by
      intro n hn
      rcases hD_bd H hH_D hEven n hn isLiouville with ⟨heq, hExc, hSq⟩
      have hsum_eq :
          ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
            Real.log (p : ℝ) *
              ((if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
                else (ArithmeticFunction.moebius (H - p) : ℝ)) *
               (((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
                 (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ)) =
          ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
            Real.log (p : ℝ) *
              (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
               else (ArithmeticFunction.moebius (H - p) : ℝ)) *
              (((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
                (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ) := by
        apply Finset.sum_congr rfl; intro p _; ring
      rw [hsum_eq, heq]
      have hCS_val :
          |∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
            W_k H n q *
              (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
               else (ArithmeticFunction.moebius q : ℝ)) *
              ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                (if isLiouville then (ArithmeticFunction.liouville a : ℝ)
                 else (ArithmeticFunction.moebius a : ℝ)) *
                ArithmeticFunction.vonMangoldt (H - a * q)| ≤
          C_CS * (H : ℝ) / L ^ (50 : ℕ) := by
        have hw_bd :
            ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
              (W_k H n q *
                (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                 else (ArithmeticFunction.moebius q : ℝ))) ^ 2 ≤
            C_T * ((H : ℝ) / Y H) * L ^ (k ^ 2 - 1) := by
          calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                  ((((Finset.univ : Finset (Fin k → Fin (q + 1))).filter (fun m =>
                    (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = q)).card : ℝ)) ^ 2 := by
                apply Finset.sum_le_sum
                intro q _
                rw [mul_pow]
                have h1 : (W_k H n q) ^ 2 ≤
                    ((((Finset.univ : Finset (Fin k → Fin (q + 1))).filter (fun m =>
                      (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = q)).card : ℝ)) ^ 2 := by
                  have h := hWk H n q
                  rw [← sq_abs (W_k H n q)]
                  exact pow_le_pow_left₀ (abs_nonneg _) h 2
                have h2 :
                    (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                     else (ArithmeticFunction.moebius q : ℝ)) ^ 2 ≤ 1 := by
                  have h := abs_g_le_one isLiouville q
                  rw [← sq_abs (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                    else (ArithmeticFunction.moebius q : ℝ))]
                  calc _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
                    _ = 1 := one_pow 2
                calc (W_k H n q) ^ 2 *
                      (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                       else (ArithmeticFunction.moebius q : ℝ)) ^ 2
                    ≤ (W_k H n q) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
                  _ = (W_k H n q) ^ 2 := mul_one _
                  _ ≤ _ := h1
            _ ≤ C_T * ((H : ℝ) / Y H) * L ^ (k ^ 2 - 1) := hT_bd H hH_T
        have hcs := cs_bound_helper (Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊) _ _
          (C_T * ((H : ℝ) / Y H) * L ^ (k ^ 2 - 1))
          (C_E * (H : ℝ) * Y H / L ^ ((k ^ 2 : ℝ) + 100))
          (by positivity) (by positivity) hw_bd (hE_bd H hH_E hEven isLiouville)
        have hprod_eq :
            C_T * ((H : ℝ) / Y H) * L ^ (k ^ 2 - 1) *
              (C_E * (H : ℝ) * Y H / L ^ ((k ^ 2 : ℝ) + 100)) =
            (C_T * C_E) * (H : ℝ) ^ 2 / L ^ (101 : ℕ) := by
          have hk2_ge1 : 1 ≤ k ^ 2 := by nlinarith
          have hL_cast : L ^ (k ^ 2 - 1) = L ^ (((k ^ 2 - 1 : ℕ) : ℝ)) := (Real.rpow_natCast L _).symm
          have hL_sub : ((k ^ 2 - 1 : ℕ) : ℝ) - ((k ^ 2 : ℝ) + 100) = -101 := by
            rw [Nat.cast_sub hk2_ge1, Nat.cast_pow]
            ring
          rw [hL_cast]
          have hYne : Y H ≠ 0 := hY_pos.ne'
          field_simp [hYne]
          rw [show L ^ (((k ^ 2 - 1 : ℕ) : ℝ)) * L ^ (101 : ℕ) = L ^ ((k ^ 2 : ℝ) + 100) by
            rw [← Real.rpow_natCast L 101, ← Real.rpow_add hL_pos]
            congr 1
            rw [Nat.cast_sub hk2_ge1, Nat.cast_pow]
            ring]
        have hsqrt_bd :
            Real.sqrt ((C_T * C_E) * (H : ℝ) ^ 2 / L ^ (101 : ℕ)) ≤ C_CS * (H : ℝ) / L ^ (50 : ℕ) :=
          sqrt_mul_sq_div_pow_le (mul_nonneg hCT_pos.le hCE_pos.le) hH_pos.le hL1 (by omega)
        rw [hprod_eq] at hcs
        exact hcs.trans hsqrt_bd
      have hSq_le : C_D * (H : ℝ) / L ^ (10 : ℕ) ≤
          C_D * (H : ℝ) * L ^ ((k : ℝ) / 2 - 1 + ε / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast L 10, ← Real.rpow_neg hL_pos.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hL1
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hCS_le : C_CS * (H : ℝ) / L ^ (50 : ℕ) ≤
          C_CS * (H : ℝ) * L ^ ((k : ℝ) / 2 - 1 + ε / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast L 50, ← Real.rpow_neg hL_pos.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hL1
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h1 := abs_add_le (Exc_k H n isLiouville + Sq_k H n isLiouville)
        (∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
          W_k H n q *
            (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
             else (ArithmeticFunction.moebius q : ℝ)) *
            ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
              (if isLiouville then (ArithmeticFunction.liouville a : ℝ)
               else (ArithmeticFunction.moebius a : ℝ)) *
              ArithmeticFunction.vonMangoldt (H - a * q))
      have h2 := abs_add_le (Exc_k H n isLiouville) (Sq_k H n isLiouville)
      have hM_eq : C_D * (H : ℝ) * L ^ ((k : ℝ) / 2 - 1 + ε / 2) +
          C_D * (H : ℝ) * L ^ ((k : ℝ) / 2 - 1 + ε / 2) +
          C_CS * (H : ℝ) * L ^ ((k : ℝ) / 2 - 1 + ε / 2) = M := by
        dsimp only [M, C_M]; ring
      linarith
    have htail_bd := abel_prime_removal _ n₀ H M hn₀_ge2 hn₀_lt hM_nn hpartial
    have htail_simp : 2 * M / Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
        4 * C_M * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) := by
      calc 2 * M / Real.log ((n₀ + 1 : ℕ) : ℝ)
          ≤ 2 * M / (L / 2) := div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_n₀
        _ = 4 * C_M * (H : ℝ) * (L ^ ((k : ℝ) / 2 - 1 + ε / 2) / L) := by
            dsimp only [M]; ring
        _ = 4 * C_M * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε / 2) := by
            congr 1
            have : L ^ ((k : ℝ) / 2 - 1 + ε / 2) / L =
                L ^ (((k : ℝ) / 2 - 1 + ε / 2) - 1) := by
              conv_lhs => arg 2; rw [← Real.rpow_one L]
              rw [← Real.rpow_sub hL_pos]
            rw [this]
            congr 1
            ring
        _ ≤ 4 * C_M * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.rpow_le_rpow_of_exponent_le hL1
            linarith
    have hhead_abs :
        |∑ p ∈ (Finset.range (n₀ + 1)).filter Nat.Prime,
          (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
           else (ArithmeticFunction.moebius (H - p) : ℝ)) *
          (((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
            (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ)| ≤
        C_H * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) := by
      calc _ ≤ ∑ p ∈ (Finset.range (n₀ + 1)).filter Nat.Prime,
              |(if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
                else (ArithmeticFunction.moebius (H - p) : ℝ)) *
               (((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
                 (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.range (n₀ + 1)).filter Nat.Prime,
              (((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
                (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro p _
            rw [abs_mul, abs_of_nonneg (a := ((((Finset.univ : Finset (Fin k → Fin (H - p + 1))).filter (fun m =>
              (∀ i : Fin k, 0 < (m i : ℕ)) ∧ (∏ i : Fin k, (m i : ℕ)) = H - p)).card : ℝ))) (Nat.cast_nonneg _)]
            calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (abs_g_le_one isLiouville (H - p)) (Nat.cast_nonneg _)
              _ = _ := one_mul _
        _ ≤ C_H * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) := hH_bd H hH_H hEven
    have hsplit_set :
        (Finset.range H).filter Nat.Prime =
          (Finset.range (n₀ + 1)).filter Nat.Prime ∪ (Finset.Ioo n₀ H).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      constructor
      · intro ⟨hpH, hp⟩
        by_cases hle : p ≤ n₀
        · left; exact ⟨by omega, hp⟩
        · right; exact ⟨⟨by omega, hpH⟩, hp⟩
      · rintro (⟨hpl, hp⟩ | ⟨⟨_, hpH⟩, hp⟩)
        · exact ⟨by omega, hp⟩
        · exact ⟨hpH, hp⟩
    have hdisj : Disjoint ((Finset.range (n₀ + 1)).filter Nat.Prime)
        ((Finset.Ioo n₀ H).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at h1 h2
      omega
    rw [hsplit_set, Finset.sum_union hdisj]
    calc _ ≤ |∑ p ∈ (Finset.range (n₀ + 1)).filter Nat.Prime, _| +
            |∑ p ∈ (Finset.Ioo n₀ H).filter Nat.Prime, _| := abs_add_le _ _
      _ ≤ C_H * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) +
          4 * C_M * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) := by linarith
      _ = C_fin * (H : ℝ) * L ^ ((k : ℝ) / 2 - 2 + ε) := by dsimp only [C_fin]; ring
  · intro A_Y Y hY hSY hTau2 ε hε hεhalf W₂ Exc₂ Sq₂ hW₂ hDecomp hTail
    rcases hSY 100 (by norm_num) with ⟨C_E, hCE_pos, H_E, hHE4, hE_bd⟩
    rcases hTau2 with ⟨C_T, hCT_pos, H_T, hHT4, hT_bd⟩
    rcases hDecomp with ⟨C_D, hCD_pos, H_D, hHD4, hD_bd⟩
    rcases hTail with ⟨C_L, hCL_pos, H_L, hHL4, hL_bd⟩
    set C_CS : ℝ := Real.sqrt (16 * C_T * C_E)
    set C_M : ℝ := C_D + C_D + C_CS
    set C_fin : ℝ := C_M + C_L
    refine ⟨C_fin, by positivity, max (max (max H_E H_T) (max H_D H_L)) 4, by omega, ?_⟩
    intro H hH hEven isLiouville
    have hH_E : H ≥ H_E := by omega
    have hH_T : H ≥ H_T := by omega
    have hH_D : H ≥ H_D := by omega
    have hH_L : H ≥ H_L := by omega
    have hH_4 : 4 ≤ H := by omega
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hY_b := hY H hH_4
    have hY_pos : 0 < Y H := by linarith
    set L : ℝ := Real.log (H : ℝ)
    have hL1 : 1 ≤ L := by
      have h1 : Real.log (4 : ℝ) ≤ Real.log (H : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hH_4)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith [Real.log_two_gt_d9]
    have hL_pos : 0 < L := by linarith
    rcases hD_bd H hH_D hEven isLiouville with ⟨heq, hExc, hSq⟩
    have hCS_val :
        |∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
          W₂ H q *
            (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
             else (ArithmeticFunction.moebius q : ℝ)) *
            ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
              (if isLiouville then (ArithmeticFunction.liouville a : ℝ)
               else (ArithmeticFunction.moebius a : ℝ)) *
              ArithmeticFunction.vonMangoldt (H - a * q)| ≤
        C_CS * (H : ℝ) / L ^ (48 : ℕ) := by
      have hw_bd :
          ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
            (W₂ H q *
              (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
               else (ArithmeticFunction.moebius q : ℝ))) ^ 2 ≤
          16 * C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ) := by
        calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊, 16 * ((q.divisors.card : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum
              intro q _
              rw [mul_pow]
              have h1 : (W₂ H q) ^ 2 ≤ 16 * ((q.divisors.card : ℝ)) ^ 2 := by
                have h := hW₂ H q
                calc (W₂ H q) ^ 2 = |W₂ H q| ^ 2 := (sq_abs _).symm
                  _ ≤ (4 * (q.divisors.card : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
                  _ = 16 * ((q.divisors.card : ℝ)) ^ 2 := by ring
              have h2 :
                  (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                   else (ArithmeticFunction.moebius q : ℝ)) ^ 2 ≤ 1 := by
                have h := abs_g_le_one isLiouville q
                calc _ = |if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                    else (ArithmeticFunction.moebius q : ℝ)| ^ 2 := (sq_abs _).symm
                  _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
                  _ = 1 := one_pow 2
              calc (W₂ H q) ^ 2 *
                    (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
                     else (ArithmeticFunction.moebius q : ℝ)) ^ 2
                  ≤ (W₂ H q) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
                _ = (W₂ H q) ^ 2 := mul_one _
                _ ≤ _ := h1
          _ = 16 * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊, ((q.divisors.card : ℝ)) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ 16 * (C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ)) :=
              mul_le_mul_of_nonneg_left (hT_bd H hH_T) (by norm_num)
          _ = 16 * C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ) := by ring
      have hcs := cs_bound_helper (Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊) _ _
        (16 * C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ))
        (C_E * (H : ℝ) * Y H / L ^ (100 : ℝ))
        (by positivity) (by positivity) hw_bd (hE_bd H hH_E hEven isLiouville)
      have hprod_eq :
          16 * C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ) *
            (C_E * (H : ℝ) * Y H / L ^ (100 : ℝ)) =
          (16 * C_T * C_E) * (H : ℝ) ^ 2 / L ^ (97 : ℕ) := by
        rw [show L ^ (100 : ℝ) = L ^ (100 : ℕ) by exact_mod_cast Real.rpow_natCast L 100]
        have hYne : Y H ≠ 0 := hY_pos.ne'
        have hLne : L ≠ 0 := hL_pos.ne'
        field_simp [hYne, hLne]
      have hsqrt_bd :
          Real.sqrt ((16 * C_T * C_E) * (H : ℝ) ^ 2 / L ^ (97 : ℕ)) ≤
          C_CS * (H : ℝ) / L ^ (48 : ℕ) :=
        sqrt_mul_sq_div_pow_le (by positivity) hH_pos.le hL1 (by omega)
      rw [hprod_eq] at hcs
      exact hcs.trans hsqrt_bd
    have hSq_le : C_D * (H : ℝ) / L ^ (10 : ℕ) ≤
        C_D * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Real.rpow_natCast L 10]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    have hCS_le : C_CS * (H : ℝ) / L ^ (48 : ℕ) ≤
        C_CS * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Real.rpow_natCast L 48]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    have hS1_bd :
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
          Real.log (p : ℝ) * (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ))| ≤
        C_M * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
      dsimp only [chi4SumAux, chi4Aux]
      rw [heq]
      have h1 := abs_add_le (Exc₂ H isLiouville + Sq₂ H isLiouville)
        (∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
          W₂ H q *
            (if isLiouville then (ArithmeticFunction.liouville q : ℝ)
             else (ArithmeticFunction.moebius q : ℝ)) *
            ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
              (if isLiouville then (ArithmeticFunction.liouville a : ℝ)
               else (ArithmeticFunction.moebius a : ℝ)) *
              ArithmeticFunction.vonMangoldt (H - a * q))
      have h2 := abs_add_le (Exc₂ H isLiouville) (Sq₂ H isLiouville)
      have hCM_eq : C_D * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) +
          C_D * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) +
          C_CS * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) =
          C_M * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
        dsimp only [C_M]; ring
      linarith
    have hS2_bd :
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
          Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ))| ≤
        C_L * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
      calc _ ≤ ∑ p ∈ (Finset.range H).filter Nat.Prime,
              |Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4SumAux (H - p)) *
                (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
                 else (ArithmeticFunction.moebius (H - p) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.range H).filter Nat.Prime,
              Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4SumAux (H - p)) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            have hlog_nn : 0 ≤ Real.log ((H : ℝ) / (p : ℝ)) := by
              apply Real.log_nonneg
              rw [le_div_iff₀ (by exact_mod_cast hp.2.pos), one_mul]
              exact_mod_cast (by omega : p ≤ H)
            have hchi_nn : 0 ≤ chi4SumAux (H - p) := chi4SumAux_nonneg (H - p) (by omega)
            rw [abs_mul, abs_of_nonneg (mul_nonneg hlog_nn (by linarith))]
            calc _ ≤ (Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4SumAux (H - p))) * 1 :=
                  mul_le_mul_of_nonneg_left (abs_g_le_one isLiouville (H - p))
                    (mul_nonneg hlog_nn (by linarith))
              _ = _ := mul_one _
        _ ≤ C_L * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := hL_bd H hH_L hEven
    have hlog_decomp :
        L * ∑ p ∈ (Finset.range H).filter Nat.Prime,
          (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ)) =
        (∑ p ∈ (Finset.range H).filter Nat.Prime,
          Real.log (p : ℝ) * (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ))) +
        (∑ p ∈ (Finset.range H).filter Nat.Prime,
          Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have hlog_eq : Real.log (p : ℝ) + Real.log ((H : ℝ) / (p : ℝ)) = L := by
        rw [Real.log_div hH_pos.ne' hp_pos.ne']
        ring
      rw [← hlog_eq]
      ring
    have habs_mul :
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
          (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ))| * L ≤
        C_fin * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
      have habs_eq :
          |∑ p ∈ (Finset.range H).filter Nat.Prime,
            (4 * chi4SumAux (H - p)) *
              (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
               else (ArithmeticFunction.moebius (H - p) : ℝ))| * L =
          |L * ∑ p ∈ (Finset.range H).filter Nat.Prime,
            (4 * chi4SumAux (H - p)) *
              (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
               else (ArithmeticFunction.moebius (H - p) : ℝ))| := by
        rw [abs_mul, abs_of_pos hL_pos, mul_comm]
      rw [habs_eq, hlog_decomp]
      calc _ ≤ |∑ p ∈ (Finset.range H).filter Nat.Prime,
              Real.log (p : ℝ) * (4 * chi4SumAux (H - p)) * _| +
            |∑ p ∈ (Finset.range H).filter Nat.Prime,
              Real.log ((H : ℝ) / (p : ℝ)) * (4 * chi4SumAux (H - p)) * _| := abs_add_le _ _
        _ ≤ C_M * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) +
            C_L * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by linarith
        _ = C_fin * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by dsimp only [C_fin]; ring
    have hdiv_L :
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
          (4 * chi4SumAux (H - p)) *
            (if isLiouville then (ArithmeticFunction.liouville (H - p) : ℝ)
             else (ArithmeticFunction.moebius (H - p) : ℝ))| ≤
        C_fin * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε / 2) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2 - ε / 2))).mp habs_mul
      calc _ * L ^ ((3 : ℝ) / 2 - ε / 2)
          = _ * (L * L ^ ((1 : ℝ) / 2 - ε / 2)) := by
            congr 1
            rw [← Real.rpow_one_add' hL_pos.le (by linarith)]
            congr 1
            ring
        _ = (_ * L) * L ^ ((1 : ℝ) / 2 - ε / 2) := by ring
        _ ≤ C_fin * (H : ℝ) := h1
    exact hdiv_L.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
