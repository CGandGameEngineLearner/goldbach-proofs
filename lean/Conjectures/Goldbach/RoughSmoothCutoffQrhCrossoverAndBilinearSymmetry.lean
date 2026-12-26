import Mathlib

theorem Conjectures.Goldbach.RoughSmoothCutoffQrhCrossoverAndBilinearSymmetry : (by
  classical
  exact
    (∀ c1 c2 : ℝ, 0 < c1 → 0 < c2 →
      c1 * Real.log (2 * Real.exp 1 / c1) + c2 * Real.log (2 * Real.exp 1 / c2) ≤ 4 ∧
      (c1 * Real.log (2 * Real.exp 1 / c1) + c2 * Real.log (2 * Real.exp 1 / c2) = 4 ↔
        c1 = 2 ∧ c2 = 2)) ∧
    (∀ theta : ℝ, (1 / 2 : ℝ) < theta → theta < 1 →
      1 / (1 - theta) < 2 * theta / (1 - theta) ∧
      (2 * theta / (1 - theta)) / (1 / (1 - theta)) = 2 * theta) ∧
    ((∀ theta : ℝ, (1 / 2 : ℝ) < theta → theta < (9 / 16 : ℝ) →
        1 / (1 - theta) < (16 / 7 : ℝ)) ∧
      (1 / (1 - (9 / 16 : ℝ)) = (16 / 7 : ℝ)) ∧
      (∀ theta : ℝ, (9 / 16 : ℝ) < theta → theta ≤ (3 / 5 : ℝ) →
        (16 / 7 : ℝ) < 1 / (1 - theta))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Q A : ℕ, 1 ≤ Q → 1 ≤ A →
      (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) ^ (2 * A)) / ((Nat.totient q : ℝ) ^ 2)) ≤
        C * (Q : ℝ) ^ (2 * A - 1))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsingle : ∀ c : ℝ, 0 < c → c * Real.log (2 * Real.exp 1 / c) ≤ 2 ∧
        (c * Real.log (2 * Real.exp 1 / c) < 2 ↔ c ≠ 2) := by
      intro c hc
      have hpos : 0 < 2 / c := by positivity
      have heq : 2 * Real.exp 1 / c = (2 / c) * Real.exp 1 := by ring
      have hlog : Real.log (2 * Real.exp 1 / c) = Real.log (2 / c) + 1 := by
        rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_exp]
      rw [hlog]
      refine ⟨?_, ?_⟩
      · have h := Real.log_le_sub_one_of_pos hpos
        have h1 : c * (Real.log (2 / c) + 1) ≤ c * (2 / c) := by
          nlinarith
        have h2 : c * (2 / c) = 2 := by field_simp
        linarith
      · constructor
        · intro hlt h2
          subst h2
          norm_num at hlt
        · intro hne
          have hne1 : 2 / c ≠ 1 := by
            intro h1
            have : (2 : ℝ) = c := by
              field_simp at h1
              linarith
            exact hne this.symm
          have h := Real.log_lt_sub_one_of_pos hpos hne1
          have h1 : c * (Real.log (2 / c) + 1) < c * (2 / c) := by
            nlinarith
          have h2 : c * (2 / c) = 2 := by field_simp
          linarith
    intro c1 c2 hc1 hc2
    obtain ⟨h1le, h1lt⟩ := hsingle c1 hc1
    obtain ⟨h2le, h2lt⟩ := hsingle c2 hc2
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hsum
      constructor
      · by_contra hne
        have := h1lt.mpr hne
        linarith
      · by_contra hne
        have := h2lt.mpr hne
        linarith
    · rintro ⟨rfl, rfl⟩
      norm_num [Real.log_exp]
  · intro theta h1 h2
    have hpos : 0 < 1 - theta := by linarith
    constructor
    · rw [div_lt_div_iff_of_pos_right hpos]
      linarith
    · field_simp
  · refine ⟨?_, ?_, ?_⟩
    · intro theta h1 h2
      have hpos : 0 < 1 - theta := by linarith
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    · norm_num
    · intro theta h1 h2
      have hpos : 0 < 1 - theta := by linarith
      rw [div_lt_div_iff₀ (by norm_num) hpos]
      linarith
  · refine ⟨Real.exp 4, Real.exp_pos 4, ?_⟩
    intro Q A hQ hA
    let f : ℕ → ℝ := fun p => (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2
    have hf_nonneg : ∀ p : ℕ, 2 ≤ p → 0 ≤ f p := by
      intro p hp
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
      dsimp [f]
      exact div_nonneg (by linarith) (by positivity)
    have hterm : ∀ q : ℕ, 1 ≤ q →
        ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 =
          ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, f p := by
      intro q hq
      have hq0 : q ≠ 0 := by omega
      have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hq
      have hq_div_φ : (q : ℝ) / (Nat.totient q : ℝ) =
          ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        have htot := Nat.totient_eq_mul_prod_factors q
        have htotR : (Nat.totient q : ℝ) =
            (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ)⁻¹)) := by
          have := congr_arg (fun x : ℚ => (x : ℝ)) htot
          simpa [Nat.cast_prod, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using this
        have hprod_pos : ∀ p ∈ q.primeFactors, (p : ℝ) - 1 ≠ 0 := by
          intro p hp
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        have hprod_eq : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) =
            ∏ p ∈ q.primeFactors, (((p : ℝ) - 1) / (p : ℝ)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp0 : (p : ℝ) ≠ 0 := by
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            have : (2 : ℝ) ≤ p := by exact_mod_cast this
            linarith
          field_simp
        rw [htotR, hprod_eq]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
        rw [div_eq_iff (mul_ne_zero hqR (Finset.prod_ne_zero_iff.mpr fun p hp =>
          div_ne_zero (hprod_pos p hp) (by
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            have : (2 : ℝ) ≤ p := by exact_mod_cast this
            linarith)))]
        rw [← mul_assoc, mul_comm (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) (q : ℝ),
          mul_assoc, ← Finset.prod_mul_distrib]
        have h1 : ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ))) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          have hp0 : (p : ℝ) ≠ 0 := by
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            have : (2 : ℝ) ≤ p := by exact_mod_cast this
            linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := hprod_pos p hp
          field_simp
        rw [h1, mul_one]
      rw [hq_div_φ, ← Finset.prod_pow, ← Finset.prod_one_add]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        linarith
      dsimp [f]
      field_simp
      ring
    let P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
    have hcount : ∀ d : ℕ, 1 ≤ d →
        (((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
      intro d hd
      have hcard : ((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card ≤ Q / d := by
        have hsub : (Finset.Icc 1 Q).filter (fun q => d ∣ q) ⊆
            (Finset.Icc 1 (Q / d)).image (fun k => d * k) := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hq
          obtain ⟨⟨hq1, hqQ⟩, k, rfl⟩ := hq
          refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
          simp only [Finset.mem_Icc]
          refine ⟨?_, ?_⟩
          · exact Nat.pos_of_ne_zero (by rintro rfl; omega)
          · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
        calc ((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card
            ≤ ((Finset.Icc 1 (Q / d)).image (fun k => d * k)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (Q / d)).card := Finset.card_image_le
          _ = Q / d := by simp
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      have hdiv : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdR]
        exact_mod_cast Nat.div_mul_le_self Q d
      exact le_trans (by exact_mod_cast hcard) hdiv
    have hsum_sq : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 ≤
        (Q : ℝ) * Real.exp 4 := by
      have hstep1 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 =
          ∑ q ∈ Finset.Icc 1 Q, ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, f p := by
        refine Finset.sum_congr rfl fun q hq => ?_
        exact hterm q (Finset.mem_Icc.mp hq).1
      have hstep2 : ∑ q ∈ Finset.Icc 1 Q, ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, f p ≤
          ∑ t ∈ P.powerset, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => (∏ p ∈ t, p) ∣ q),
            ∏ p ∈ t, f p := by
        have hlhs : ∑ q ∈ Finset.Icc 1 Q, ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, f p =
            ∑ q ∈ Finset.Icc 1 Q, ∑ t ∈ P.powerset,
              if (∏ p ∈ t, p) ∣ q then ∏ p ∈ t, f p else 0 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
          have hq0 : q ≠ 0 := by omega
          have hsub : q.primeFactors.powerset ⊆ P.powerset := by
            intro t ht
            simp only [Finset.mem_powerset] at ht ⊢
            intro p hp
            have hpq := ht hp
            simp only [P, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨(Nat.prime_of_mem_primeFactors hpq).one_le, ?_⟩,
              Nat.prime_of_mem_primeFactors hpq⟩
            exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpq)) hqQ
          symm
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun t ht => ?_
            have htp : ∀ p ∈ t, Nat.Prime p ∧ p ∣ q := fun p hp => by
              have hpq := (Finset.mem_powerset.mp ht) hp
              exact ⟨Nat.prime_of_mem_primeFactors hpq, Nat.dvd_of_mem_primeFactors hpq⟩
            have hdvd : (∏ p ∈ t, p) ∣ q := by
              clear * - htp
              induction t using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha]
                have hap := htp a (Finset.mem_insert_self a s)
                have hsp : ∀ p ∈ s, Nat.Prime p ∧ p ∣ q := fun p hp =>
                  htp p (Finset.mem_insert_of_mem hp)
                have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
                  Nat.Coprime.prod_right fun p hp =>
                    (Nat.coprime_primes hap.1 (hsp p hp).1).mpr (fun h => ha (h ▸ hp))
                exact hcop.mul_dvd_of_dvd_of_dvd hap.2 (ih hsp)
            simp [hdvd]
          · intro t ht htnot
            by_cases hdvd : (∏ p ∈ t, p) ∣ q
            · exfalso
              apply htnot
              simp only [Finset.mem_powerset] at ht ⊢
              intro p hp
              have hpP := ht hp
              simp only [P, Finset.mem_filter, Finset.mem_Icc] at hpP
              exact Nat.mem_primeFactors.mpr ⟨hpP.2,
                dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd, hq0⟩
            · simp [hdvd]
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.sum_filter]
      have hstep3 : ∑ t ∈ P.powerset, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => (∏ p ∈ t, p) ∣ q),
            ∏ p ∈ t, f p ≤
          (Q : ℝ) * ∑ t ∈ P.powerset, ∏ p ∈ t, (f p / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hd_pos : 1 ≤ ∏ p ∈ t, p := by
          refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
          have hpP := (Finset.mem_powerset.mp ht) hp
          exact (Finset.mem_filter.mp hpP).2.ne_zero
        have hf_t_nonneg : 0 ≤ ∏ p ∈ t, f p := Finset.prod_nonneg fun p hp => by
          have hpP := (Finset.mem_powerset.mp ht) hp
          exact hf_nonneg p (Finset.mem_filter.mp hpP).2.two_le
        calc (((Finset.Icc 1 Q).filter (fun q => (∏ p ∈ t, p) ∣ q)).card : ℝ) * ∏ p ∈ t, f p
            ≤ ((Q : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)) * ∏ p ∈ t, f p :=
              mul_le_mul_of_nonneg_right (hcount _ hd_pos) hf_t_nonneg
          _ = (Q : ℝ) * ((∏ p ∈ t, f p) / (∏ p ∈ t, (p : ℝ))) := by
              rw [Nat.cast_prod]; ring
          _ = (Q : ℝ) * ∏ p ∈ t, (f p / (p : ℝ)) := by
              rw [← Finset.prod_div_distrib]
      have hstep4 : ∑ t ∈ P.powerset, ∏ p ∈ t, (f p / (p : ℝ)) ≤ Real.exp 4 := by
        rw [← Finset.prod_one_add]
        calc ∏ p ∈ P, (1 + f p / (p : ℝ))
            ≤ ∏ p ∈ P, Real.exp (f p / (p : ℝ)) := by
              have hP : ∀ p ∈ P, 2 ≤ p := fun p hp => (Finset.mem_filter.mp hp).2.two_le
              clear * - hf_nonneg hP
              have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
                  ∏ p ∈ S, (1 + f p / (p : ℝ)) ≤ ∏ p ∈ S, Real.exp (f p / (p : ℝ)) := by
                intro S hS
                induction S using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
                  have hs : ∀ p ∈ s, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
                  have hnonneg_a : 0 ≤ 1 + f a / (a : ℝ) := by
                    have := hf_nonneg a ha2; positivity
                  have hle_a : 1 + f a / (a : ℝ) ≤ Real.exp (f a / (a : ℝ)) := by
                    linarith [Real.add_one_le_exp (f a / (a : ℝ))]
                  have hnonneg_s : 0 ≤ ∏ p ∈ s, (1 + f p / (p : ℝ)) :=
                    Finset.prod_nonneg fun p hp => by have := hf_nonneg p (hs p hp); positivity
                  exact mul_le_mul hle_a (ih hs) hnonneg_s (Real.exp_nonneg _)
              exact hprod P hP
          _ = Real.exp (∑ p ∈ P, f p / (p : ℝ)) := by rw [← Real.exp_sum]
          _ ≤ Real.exp 4 := by
              refine Real.exp_le_exp.mpr ?_
              have hle1 : ∑ p ∈ P, f p / (p : ℝ) ≤
                  ∑ p ∈ P, (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
                have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
                have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hpm1]
                dsimp [f]
                rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos (by linarith) 2) (by linarith))
                  (pow_pos (by linarith) 2)]
                nlinarith
              have hsub : P ⊆ Finset.Icc 2 (Q + 1) := by
                intro p hp
                simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
                exact Finset.mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
              have hle2 : ∑ p ∈ P, (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) ≤
                  ∑ p ∈ Finset.Icc 2 (Q + 1), (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              have hle3 : ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
                induction Q with
                | zero => simp
                | succ n ih =>
                  have htel : ∀ m : ℕ, 1 ≤ m →
                      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
                    intro m hm
                    induction m with
                    | zero => omega
                    | succ r ihr =>
                      cases r with
                      | zero => norm_num
                      | succ s =>
                        have hsplit : Finset.Icc 1 (s + 2) =
                            insert (s + 2) (Finset.Icc 1 (s + 1)) := by
                          ext x; simp; omega
                        rw [hsplit, Finset.sum_insert (by simp)]
                        have hstep : (1 : ℝ) / (((s + 2 : ℕ) : ℝ) ^ 2) ≤
                            1 / ((s + 1 : ℕ) : ℝ) - 1 / ((s + 2 : ℕ) : ℝ) := by
                          have hs1 : (0 : ℝ) < (s + 1 : ℕ) := by positivity
                          have hs2 : (0 : ℝ) < (s + 2 : ℕ) := by positivity
                          have heq : ((s + 2 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
                          rw [div_sub_div _ _ hs1.ne' hs2.ne',
                            div_le_div_iff₀ (by positivity) (by positivity)]
                          nlinarith
                        have hprev := ihr (by omega)
                        linarith
                  have hm := htel (n + 1) (by omega)
                  have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
                  linarith
              have hshift : ∑ p ∈ Finset.Icc 2 (Q + 1), (2 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2) =
                  2 * ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / ((k : ℝ) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
                · intro p hp
                  simp only [Finset.mem_Icc] at hp ⊢
                  omega
                · intro p1 hp1 p2 hp2 h
                  simp only [Finset.mem_Icc] at hp1 hp2
                  omega
                · intro k hk
                  simp only [Finset.mem_Icc] at hk
                  exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro p _
                  ring
              linarith
      calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2
          = ∑ q ∈ Finset.Icc 1 Q, ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, f p := hstep1
        _ ≤ ∑ t ∈ P.powerset, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => (∏ p ∈ t, p) ∣ q),
            ∏ p ∈ t, f p := hstep2
        _ ≤ (Q : ℝ) * ∑ t ∈ P.powerset, ∏ p ∈ t, (f p / (p : ℝ)) := hstep3
        _ ≤ (Q : ℝ) * Real.exp 4 := mul_le_mul_of_nonneg_left hstep4 (by positivity)
    calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) ^ (2 * A)) / ((Nat.totient q : ℝ) ^ 2)
        ≤ ∑ q ∈ Finset.Icc 1 Q, (Q : ℝ) ^ (2 * A - 2) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
          have hpow_eq : (q : ℝ) ^ (2 * A) = (q : ℝ) ^ (2 * A - 2) * (q : ℝ) ^ 2 := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow_eq, div_pow]
          have : (q : ℝ) ^ (2 * A - 2) * (q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 =
              (q : ℝ) ^ (2 * A - 2) * ((q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hqQ (2 * A - 2)) (by positivity)
      _ = (Q : ℝ) ^ (2 * A - 2) * ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (Q : ℝ) ^ (2 * A - 2) * ((Q : ℝ) * Real.exp 4) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = Real.exp 4 * (Q : ℝ) ^ (2 * A - 1) := by
          have : (Q : ℝ) ^ (2 * A - 2) * (Q : ℝ) = (Q : ℝ) ^ (2 * A - 1) := by
            rw [← pow_succ]
            congr 1
            omega
          rw [← mul_assoc, this, mul_comm]
