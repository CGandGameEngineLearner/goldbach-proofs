import Mathlib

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

theorem Conjectures.Goldbach.RoughFordMiddleDivisorAndMultilinearReduction : (by
  classical
  exact
    let g : Bool → ℕ → ℝ := fun isLiouville n =>
      if isLiouville then (ArithmeticFunction.liouville n : ℝ)
      else (ArithmeticFunction.moebius n : ℝ)
    let tupleProd {k H : ℕ} (m : Fin k → Fin H) : ℕ := ∏ i : Fin k, (m i : ℕ)
    let tupleSign {k H : ℕ} (m : Fin k → Fin H) : ℝ :=
      ∏ i : Fin k, (ArithmeticFunction.moebius (m i : ℕ) : ℝ)
    let winTuples (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) (dyadic : Bool) : Finset (Fin k → Fin H) :=
      Finset.univ.filter (fun m =>
        (∀ i : Fin k, 0 < (m i : ℕ) ∧
          (if dyadic then M i < (m i : ℕ) else M i ≤ (m i : ℕ)) ∧
          ((m i : ℕ) : ℝ) ≤ M i * Δ) ∧ tupleProd m < H)
    let winDivCount (H r : ℕ) : ℕ :=
      (r.divisors.filter (fun d : ℕ => Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ))).card
    let fordSum (H : ℕ) : ℝ :=
      ∑ p ∈ (Finset.range H).filter Nat.Prime,
        (ArithmeticFunction.moebius (H - p) : ℝ) * (winDivCount H (H - p) : ℝ)
    (∀ (k H : ℕ) (M : Fin k → ℝ) (Δ : ℝ) (e : ℕ → ℕ → ℝ) (b : Bool),
      (∑ m ∈ (winTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProd m)), tupleSign m =
        (∑ m ∈ (winTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProd m)),
          tupleSign m * ∏ i : Fin k, e H (m i : ℕ)) +
        (∑ m ∈ (winTuples k H M Δ false).filter (fun m => Nat.Prime (H - tupleProd m)),
          tupleSign m * (1 - ∏ i : Fin k, e H (m i : ℕ)))) ∧
      (∑ m ∈ winTuples k H M 2 true, tupleSign m * g b (H - tupleProd m) =
        (∑ m ∈ winTuples k H M 2 true,
          tupleSign m * g b (H - tupleProd m) * (e H (H - tupleProd m) * ∏ i : Fin k, e H (m i : ℕ))) +
        (∑ m ∈ winTuples k H M 2 true,
          tupleSign m * g b (H - tupleProd m) * (1 - ∏ i : Fin k, e H (m i : ℕ))) +
        (∑ m ∈ winTuples k H M 2 true,
          tupleSign m * g b (H - tupleProd m) *
            ((1 - e H (H - tupleProd m)) * ∏ i : Fin k, e H (m i : ℕ))))) ∧
    (∀ (A_Y : ℕ → Finset ℕ) (Y : ℕ → ℝ),
      (∀ H : ℕ, 4 ≤ H → 1 ≤ Y H ∧ Y H ≤ (H : ℝ)) →
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
          (∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
            (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)) ^ 2 ≤
          C * (H : ℝ) * Y H / (Real.log (H : ℝ)) ^ A) →
      (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊, ((q.divisors.card : ℝ)) ^ 2 ≤
          C * ((H : ℝ) / Y H) * (Real.log (H : ℝ)) ^ (3 : ℕ)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ (tail : ℕ → ℝ) (J : ℕ → ℕ) (boxExc boxSq : ℕ → ℕ → ℝ) (Wbox : ℕ → ℕ → ℕ → ℝ),
        (∀ H : ℕ, 4 ≤ H → (J H : ℝ) ≤ 10 * Real.log (Real.log (H : ℝ)) + 10) →
        (∀ H j q : ℕ, |Wbox H j q| ≤ (q.divisors.card : ℝ)) →
        (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          fordSum H = tail H + ∑ j ∈ Finset.range (J H),
            (boxExc H j + boxSq H j +
              (1 / Real.log (H : ℝ)) *
                ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                  Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                    ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                      (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)) ∧
          |tail H| ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε / 2) ∧
          (∑ j ∈ Finset.range (J H), |boxExc H j|) ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε / 2) ∧
          (∑ j ∈ Finset.range (J H), |boxSq H j|) ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (10 : ℕ)) →
        (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          |fordSum H| ≤ C * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε)) ∧
        (∀ c_pi : ℝ, 0 < c_pi →
          (∃ H₁ : ℕ, ∀ H ≥ H₁, c_pi * (H : ℝ) / Real.log (H : ℝ) ≤
            (((Finset.range H).filter Nat.Prime).card : ℝ)) →
          ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
            |fordSum H| ≤ C * (((Finset.range H).filter Nat.Prime).card : ℝ) /
              (Real.log (H : ℝ)) ^ (1 - ε)))) := by
  classical
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k H M Δ e b
    constructor
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
  · intro A_Y Y hY hSY hTau2 ε hε hε1 tail J boxExc boxSq Wbox hJbd hWbox hDecomp
    rcases hSY 100 (by norm_num) with ⟨C_E, hCE_pos, H_E, hHE4, hE_bd⟩
    rcases hTau2 with ⟨C_T, hCT_pos, H_T, hHT4, hT_bd⟩
    rcases hDecomp with ⟨C_D, hCD_pos, H_D, hHD4, hD_bd⟩
    set C_CS : ℝ := Real.sqrt (C_T * C_E)
    set C_fin : ℝ := C_D + C_D + C_D + 20 * C_CS
    have hmain_bd : ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
          (ArithmeticFunction.moebius (H - p) : ℝ) *
            (((H - p).divisors.filter (fun d : ℕ =>
              Real.sqrt (H : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ))).card : ℝ)| ≤
        C * (H : ℝ) / (Real.log (H : ℝ)) ^ (2 - ε) := by
      refine ⟨C_fin, by positivity, max (max H_E H_T) (max H_D 4), by omega, ?_⟩
      intro H hH hEven
      have hH_E : H ≥ H_E := by omega
      have hH_T : H ≥ H_T := by omega
      have hH_D : H ≥ H_D := by omega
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
      have hJ_le : (J H : ℝ) ≤ 20 * L := by
        have hll : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL_pos
        have hJ := hJbd H hH_4
        linarith
      rcases hD_bd H hH_D hEven with ⟨heq, htail_bd, hExc_bd, hSq_bd⟩
      rw [heq]
      have hbox_cs : ∀ j ∈ Finset.range (J H),
          |(1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
            Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
              ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)| ≤
          C_CS * (H : ℝ) / L ^ (49 : ℕ) := by
        intro j _
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
        have hw_bd :
            ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
              (Wbox H j q * (ArithmeticFunction.moebius q : ℝ)) ^ 2 ≤
            C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ) := by
          calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊, ((q.divisors.card : ℝ)) ^ 2 := by
                apply Finset.sum_le_sum
                intro q _
                rw [mul_pow]
                have h1 : (Wbox H j q) ^ 2 ≤ ((q.divisors.card : ℝ)) ^ 2 := by
                  rw [← sq_abs (Wbox H j q)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hWbox H j q) 2
                have h2 : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
                  have hmu : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
                    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
                  rw [← sq_abs (ArithmeticFunction.moebius q : ℝ)]
                  calc _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmu 2
                    _ = 1 := one_pow 2
                calc (Wbox H j q) ^ 2 * (ArithmeticFunction.moebius q : ℝ) ^ 2
                    ≤ (Wbox H j q) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
                  _ = (Wbox H j q) ^ 2 := mul_one _
                  _ ≤ _ := h1
            _ ≤ C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ) := hT_bd H hH_T
        have hcs := cs_bound_helper (Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊) _ _
          (C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ))
          (C_E * (H : ℝ) * Y H / L ^ (100 : ℝ))
          (by positivity) (by positivity) hw_bd (hE_bd H hH_E hEven)
        have hprod_eq :
            C_T * ((H : ℝ) / Y H) * L ^ (3 : ℕ) *
              (C_E * (H : ℝ) * Y H / L ^ (100 : ℝ)) =
            (C_T * C_E) * (H : ℝ) ^ 2 / L ^ (97 : ℕ) := by
          rw [show L ^ (100 : ℝ) = L ^ (100 : ℕ) by exact_mod_cast Real.rpow_natCast L 100]
          have hYne : Y H ≠ 0 := hY_pos.ne'
          have hLne : L ≠ 0 := hL_pos.ne'
          field_simp [hYne, hLne]
        rw [hprod_eq] at hcs
        have hsqrt_bd :
            Real.sqrt ((C_T * C_E) * (H : ℝ) ^ 2 / L ^ (97 : ℕ)) ≤
            C_CS * (H : ℝ) / L ^ (48 : ℕ) :=
          sqrt_mul_sq_div_pow_le (mul_nonneg hCT_pos.le hCE_pos.le) hH_pos.le hL1 (by omega)
        calc (1 / L) * _ ≤ (1 / L) * (C_CS * (H : ℝ) / L ^ (48 : ℕ)) :=
              mul_le_mul_of_nonneg_left (hcs.trans hsqrt_bd) (one_div_pos.mpr hL_pos).le
          _ = C_CS * (H : ℝ) / L ^ (49 : ℕ) := by
              field_simp [hL_pos.ne']
      have hsum_abs :
          |∑ j ∈ Finset.range (J H),
            (boxExc H j + boxSq H j +
              (1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q))| ≤
          (∑ j ∈ Finset.range (J H), |boxExc H j|) +
          (∑ j ∈ Finset.range (J H), |boxSq H j|) +
          20 * C_CS * (H : ℝ) / L ^ (48 : ℕ) := by
        have hcs_sum :
            ∑ j ∈ Finset.range (J H),
              |(1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)| ≤
            20 * C_CS * (H : ℝ) / L ^ (48 : ℕ) := by
          calc _ ≤ ∑ _j ∈ Finset.range (J H), C_CS * (H : ℝ) / L ^ (49 : ℕ) :=
                Finset.sum_le_sum hbox_cs
            _ = (J H : ℝ) * (C_CS * (H : ℝ) / L ^ (49 : ℕ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (20 * L) * (C_CS * (H : ℝ) / L ^ (49 : ℕ)) :=
                mul_le_mul_of_nonneg_right hJ_le (by positivity)
            _ = 20 * C_CS * (H : ℝ) / L ^ (48 : ℕ) := by
                rw [show (49 : ℕ) = 48 + 1 by omega, pow_succ]
                field_simp [hL_pos.ne']
        have htri_each : ∀ j ∈ Finset.range (J H),
            |boxExc H j + boxSq H j +
              (1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)| ≤
            |boxExc H j| + |boxSq H j| +
              |(1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)| := by
          intro j _
          have h1 := abs_add_le (boxExc H j + boxSq H j)
            ((1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
              Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                  (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q))
          have h2 := abs_add_le (boxExc H j) (boxSq H j)
          linarith
        calc _ ≤ ∑ j ∈ Finset.range (J H),
              |boxExc H j + boxSq H j +
                (1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                  Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                    ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                      (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (J H),
              (|boxExc H j| + |boxSq H j| +
                |(1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                  Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                    ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                      (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)|) :=
              Finset.sum_le_sum htri_each
          _ = (∑ j ∈ Finset.range (J H), |boxExc H j|) +
              (∑ j ∈ Finset.range (J H), |boxSq H j|) +
              (∑ j ∈ Finset.range (J H),
                |(1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                  Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                    ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                      (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)|) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ ≤ _ := by linarith
      have hSq_le : C_D * (H : ℝ) / L ^ (10 : ℕ) ≤ C_D * (H : ℝ) / L ^ (2 - ε / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos _)
        rw [← Real.rpow_natCast L 10]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
      have hCS_le : 20 * C_CS * (H : ℝ) / L ^ (48 : ℕ) ≤
          20 * C_CS * (H : ℝ) / L ^ (2 - ε / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL_pos _)
        rw [← Real.rpow_natCast L 48]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
      have htri_top := abs_add_le (tail H)
        (∑ j ∈ Finset.range (J H),
          (boxExc H j + boxSq H j +
            (1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
              Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                  (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q)))
      have hCfin_eq :
          C_D * (H : ℝ) / L ^ (2 - ε / 2) +
          C_D * (H : ℝ) / L ^ (2 - ε / 2) +
          C_D * (H : ℝ) / L ^ (2 - ε / 2) +
          20 * C_CS * (H : ℝ) / L ^ (2 - ε / 2) =
          C_fin * (H : ℝ) / L ^ (2 - ε / 2) := by
        dsimp only [C_fin]; ring
      have hbd_half :
          |tail H + ∑ j ∈ Finset.range (J H),
            (boxExc H j + boxSq H j +
              (1 / L) * ∑ q ∈ Finset.Icc 1 ⌊(H : ℝ) / Y H⌋₊,
                Wbox H j q * (ArithmeticFunction.moebius q : ℝ) *
                  ∑ a ∈ (A_Y H).filter (fun a => a * q < H ∧ Nat.Coprime a q),
                    (ArithmeticFunction.moebius a : ℝ) * ArithmeticFunction.vonMangoldt (H - a * q))| ≤
          C_fin * (H : ℝ) / L ^ (2 - ε / 2) := by linarith
      exact hbd_half.trans (div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hL_pos _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
    refine ⟨hmain_bd, ?_⟩
    intro c_pi hc_pi ⟨H₁, hpi⟩
    rcases hmain_bd with ⟨C, hC_pos, H₀, hH₀4, hbd⟩
    refine ⟨C / c_pi, by positivity, max H₀ H₁, by omega, ?_⟩
    intro H hH hEven
    have hH0 : H ≥ H₀ := by omega
    have hH1 : H ≥ H₁ := by omega
    have hH4 : 4 ≤ H := by omega
    set L : ℝ := Real.log (H : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    have h1 := hbd H hH0 hEven
    have h2 := hpi H hH1
    have hL_split : L ^ (2 - ε) = L * L ^ (1 - ε) := by
      rw [← Real.rpow_one_add' hL_pos.le (by linarith)]
      congr 1
      ring
    calc _ ≤ C * (H : ℝ) / L ^ (2 - ε) := h1
      _ = (C / c_pi) * (c_pi * (H : ℝ) / L) / L ^ (1 - ε) := by
          rw [hL_split]
          have hc_ne : c_pi ≠ 0 := hc_pi.ne'
          have hL_ne : L ≠ 0 := hL_pos.ne'
          have hLp_ne : L ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
          field_simp [hc_ne, hL_ne, hLp_ne]
      _ ≤ (C / c_pi) * (((Finset.range H).filter Nat.Prime).card : ℝ) / L ^ (1 - ε) := by
          apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hL_pos _).le
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
