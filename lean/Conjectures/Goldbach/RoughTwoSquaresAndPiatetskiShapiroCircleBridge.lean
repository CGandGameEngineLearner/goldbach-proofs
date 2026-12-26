import Mathlib

theorem Conjectures.Goldbach.RoughTwoSquaresAndPiatetskiShapiroCircleBridge : (by
  classical
  exact
    (∀ J : ℕ,
      ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) / ((1 + ((2 : ℝ) ^ j) ^ 2) ^ 2) ≤ (1 : ℝ) / 2) ∧
    (∀ (Θ N M Q L C_main C_gal C_min C_l2 TermI TermII TermMin : ℝ),
      (1 : ℝ) / 2 ≤ Θ → Θ < 1 → 1 ≤ N → 1 ≤ M → 1 ≤ Q → 1 ≤ L →
      0 < C_main → 0 ≤ C_gal → 0 ≤ C_min → 0 ≤ C_l2 →
      let A : ℝ := C_gal * Q * N ^ (2 * Θ) * L ^ 2
      TermI ≤ A →
      TermII ≤ 2 * Real.sqrt (C_l2 * N * M ^ 2) * Real.sqrt A →
      TermMin ≤ C_min * N * M ^ 2 * L / Q →
      C_min * L / Q ≤ C_main / 4 →
      A ≤ (C_main / 4) * N * M ^ 2 →
      4 * C_l2 * A ≤ (C_main / 4) ^ 2 * N * M ^ 2 →
      (1 : ℝ) / 4 * C_main * N * M ^ 2 ≤
        C_main * N * M ^ 2 - (TermI + TermII + TermMin)) ∧
    (∀ (Θ N L C_main C_gal C_min C_l2 : ℝ),
      (1 : ℝ) / 2 ≤ Θ → Θ < 1 → 1 ≤ N → 1 ≤ L →
      0 < C_main → 0 ≤ C_gal → 0 ≤ C_min → 0 ≤ C_l2 →
      let K_Q : ℝ := max 1 (4 * C_min / C_main)
      let Q : ℝ := K_Q * L
      let K_M : ℝ := max 1 (Real.sqrt ((4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q))
      let M : ℝ := K_M * N ^ (Θ - (1 : ℝ) / 2) * L ^ ((3 : ℝ) / 2)
      let A : ℝ := C_gal * Q * N ^ (2 * Θ) * L ^ 2
      1 ≤ Q ∧ 1 ≤ M ∧
      C_min * L / Q ≤ C_main / 4 ∧
      A ≤ (C_main / 4) * N * M ^ 2 ∧
      4 * C_l2 * A ≤ (C_main / 4) ^ 2 * N * M ^ 2) ∧
    (∀ N : ℤ,
      ∑ q ∈ ({1, 2} : Finset ℕ),
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) ^ 2)) *
          (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            Complex.exp (-2 * Real.pi * Complex.I * ((2 * N : ℤ) : ℂ) * (a : ℂ) / (q : ℂ))).re =
        2)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J
    cases J with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      have h0 : ((2 : ℝ) ^ 0) / ((1 + ((2 : ℝ) ^ 0) ^ 2) ^ 2) = 1 / 4 := by norm_num
      rw [h0]
      have htail : ∑ j ∈ Finset.range k,
          ((2 : ℝ) ^ (j + 1)) / ((1 + ((2 : ℝ) ^ (j + 1)) ^ 2) ^ 2) ≤
          ∑ j ∈ Finset.range k, (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro j _
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        have hden : ((2 : ℝ) ^ (j + 1)) ^ 4 ≤ (1 + ((2 : ℝ) ^ (j + 1)) ^ 2) ^ 2 := by
          nlinarith
        have h1 : ((2 : ℝ) ^ (j + 1)) / ((1 + ((2 : ℝ) ^ (j + 1)) ^ 2) ^ 2) ≤
            ((2 : ℝ) ^ (j + 1)) / (((2 : ℝ) ^ (j + 1)) ^ 4) := by
          exact div_le_div_of_nonneg_left hpos.le (by positivity) hden
        have h2 : ((2 : ℝ) ^ (j + 1)) / (((2 : ℝ) ^ (j + 1)) ^ 4) =
            (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ j) := by
          field_simp
          have hpow8 : (1 / 8 : ℝ) ^ j * (2 : ℝ) ^ (j * 3) = 1 := by
            rw [show (2 : ℝ) ^ (j * 3) = (8 : ℝ) ^ j by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm]]
            rw [← mul_pow]
            norm_num
          have : ((2 : ℝ) ^ (j + 1)) ^ 3 = 8 * (2 : ℝ) ^ (j * 3) := by
            rw [← pow_mul, show (j + 1) * 3 = j * 3 + 3 by ring, pow_add]
            norm_num
            ring
          rw [this]
          linarith [show (8 : ℝ) * (2 : ℝ) ^ (j * 3) * (1 / 8 : ℝ) ^ j = 8 by
            calc (8 : ℝ) * (2 : ℝ) ^ (j * 3) * (1 / 8 : ℝ) ^ j
                = 8 * ((1 / 8 : ℝ) ^ j * (2 : ℝ) ^ (j * 3)) := by ring
              _ = 8 * 1 := by rw [hpow8]
              _ = 8 := by ring]
        have h3 : (1 / 8 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j := by
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
        linarith
      have hgeom : ∑ j ∈ Finset.range k, (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ j) ≤
          1 / 4 - (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
        clear htail
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m) - (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1)) =
              (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ m) := by ring
          linarith
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) := by positivity
      linarith
  · intro Θ N M Q L C_main C_gal C_min C_l2 TermI TermII TermMin
      hΘ1 hΘ2 hN hM hQ hL hCm hCg hCmin hCl2 A hTI hTII hTmin hMin hA hL2
    have hN0 : 0 < N := by linarith
    have hQ0 : 0 < Q := by linarith
    have hA0 : 0 ≤ A := by
      dsimp only [A]
      positivity
    have hTermI : TermI ≤ (C_main / 4) * N * M ^ 2 := le_trans hTI hA
    have hTermMin : TermMin ≤ (C_main / 4) * N * M ^ 2 := by
      calc TermMin ≤ C_min * N * M ^ 2 * L / Q := hTmin
        _ = (C_min * L / Q) * (N * M ^ 2) := by ring
        _ ≤ (C_main / 4) * (N * M ^ 2) :=
            mul_le_mul_of_nonneg_right hMin (by positivity)
        _ = (C_main / 4) * N * M ^ 2 := by ring
    have hsq : (2 * Real.sqrt (C_l2 * N * M ^ 2) * Real.sqrt A) ^ 2 ≤
        ((C_main / 4) * N * M ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hA0]
      nlinarith
    have hTermII_rhs : 2 * Real.sqrt (C_l2 * N * M ^ 2) * Real.sqrt A ≤
        (C_main / 4) * N * M ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.sqrt (C_l2 * N * M ^ 2) * Real.sqrt A -
        (C_main / 4) * N * M ^ 2), show 0 ≤ (C_main / 4) * N * M ^ 2 by positivity,
        show 0 ≤ 2 * Real.sqrt (C_l2 * N * M ^ 2) * Real.sqrt A by positivity]
    have hTermII : TermII ≤ (C_main / 4) * N * M ^ 2 := le_trans hTII hTermII_rhs
    linarith
  · intro Θ N L C_main C_gal C_min C_l2 hΘ1 hΘ2 hN hL hCm hCg hCmin hCl2
      K_Q Q K_M M A
    have hN0 : 0 < N := by linarith
    have hL0 : 0 < L := by linarith
    have hKQ1 : 1 ≤ K_Q := le_max_left _ _
    have hKQ0 : 0 < K_Q := by linarith
    have hKM1 : 1 ≤ K_M := le_max_left _ _
    have hQ1 : 1 ≤ Q := by
      dsimp only [Q]
      nlinarith
    have hNpow1 : 1 ≤ N ^ (Θ - (1 : ℝ) / 2) :=
      Real.one_le_rpow hN (by linarith)
    have hLpow1 : 1 ≤ L ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hL (by norm_num)
    have hM1 : 1 ≤ M := by
      dsimp only [M]
      have h12 : 1 ≤ K_M * N ^ (Θ - (1 : ℝ) / 2) := by nlinarith
      nlinarith
    have hMin : C_min * L / Q ≤ C_main / 4 := by
      have hKQ_ge : 4 * C_min / C_main ≤ K_Q := le_max_right _ _
      have hQpos : 0 < Q := by linarith
      rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 4)]
      dsimp only [Q]
      have : 4 * C_min ≤ C_main * K_Q := by
        rw [div_le_iff₀ hCm] at hKQ_ge
        linarith
      nlinarith
    have hKM_sq : (4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q ≤ K_M ^ 2 := by
      have harg0 : 0 ≤ (4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q := by
        positivity
      have hle : Real.sqrt ((4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q) ≤ K_M :=
        le_max_right _ _
      calc (4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q
          = (Real.sqrt ((4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q)) ^ 2 :=
            (Real.sq_sqrt harg0).symm
        _ ≤ K_M ^ 2 := by nlinarith [Real.sqrt_nonneg ((4 * C_gal / C_main + 64 * C_l2 * C_gal / C_main ^ 2) * K_Q)]
    have hNM2 : N * M ^ 2 = K_M ^ 2 * N ^ (2 * Θ) * L ^ 3 := by
      dsimp only [M]
      rw [mul_pow, mul_pow]
      have hNsq : (N ^ (Θ - (1 : ℝ) / 2)) ^ 2 = N ^ (2 * Θ - 1) := by
        rw [← Real.rpow_natCast (N ^ (Θ - (1 : ℝ) / 2)) 2, ← Real.rpow_mul hN0.le]
        ring_nf
      have hNmul : N * N ^ (2 * Θ - 1) = N ^ (2 * Θ) := by
        calc N * N ^ (2 * Θ - 1)
            = N ^ (1 : ℝ) * N ^ (2 * Θ - 1) := by rw [Real.rpow_one]
          _ = N ^ (1 + (2 * Θ - 1)) := (Real.rpow_add hN0 1 (2 * Θ - 1)).symm
          _ = N ^ (2 * Θ) := by ring_nf
      have hLsq : (L ^ ((3 : ℝ) / 2)) ^ 2 = L ^ 3 := by
        rw [← Real.rpow_natCast (L ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hL0.le]
        norm_num
      rw [hNsq, hLsq]
      calc N * (K_M ^ 2 * N ^ (2 * Θ - 1) * L ^ 3)
          = K_M ^ 2 * (N * N ^ (2 * Θ - 1)) * L ^ 3 := by ring
        _ = K_M ^ 2 * N ^ (2 * Θ) * L ^ 3 := by rw [hNmul]
    have hAeq : A = C_gal * K_Q * N ^ (2 * Θ) * L ^ 3 := by
      dsimp only [A, Q]
      ring
    have hS0 : 0 ≤ N ^ (2 * Θ) * L ^ 3 := by positivity
    have hA_le : A ≤ (C_main / 4) * N * M ^ 2 := by
      rw [hAeq, mul_assoc (C_main / 4) N (M ^ 2), hNM2]
      have hterm1 : 4 * C_gal / C_main * K_Q ≤ K_M ^ 2 := by
        have h2 : 0 ≤ 64 * C_l2 * C_gal / C_main ^ 2 * K_Q := by positivity
        linarith
      have hc : C_gal * K_Q ≤ (C_main / 4) * K_M ^ 2 := by
        have : 4 * C_gal * K_Q ≤ C_main * K_M ^ 2 := by
          have := (mul_le_mul_iff_of_pos_left hCm).mpr hterm1
          field_simp at this
          linarith
        linarith
      have := mul_le_mul_of_nonneg_right hc hS0
      linarith
    have hL2_le : 4 * C_l2 * A ≤ (C_main / 4) ^ 2 * N * M ^ 2 := by
      rw [hAeq, mul_assoc ((C_main / 4) ^ 2) N (M ^ 2), hNM2]
      have hterm2 : 64 * C_l2 * C_gal / C_main ^ 2 * K_Q ≤ K_M ^ 2 := by
        have h1 : 0 ≤ 4 * C_gal / C_main * K_Q := by positivity
        linarith
      have hc : 4 * C_l2 * C_gal * K_Q ≤ (C_main / 4) ^ 2 * K_M ^ 2 := by
        have hCm2 : 0 < C_main ^ 2 := by positivity
        have : 64 * C_l2 * C_gal * K_Q ≤ C_main ^ 2 * K_M ^ 2 := by
          have := (mul_le_mul_iff_of_pos_left hCm2).mpr hterm2
          field_simp at this
          linarith
        linarith
      have := mul_le_mul_of_nonneg_right hc hS0
      linarith
    exact ⟨hQ1, hM1, hMin, hA_le, hL2_le⟩
  · intro N
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hf1 : (Finset.Icc 1 1).filter (fun a => Nat.Coprime a 1) = {1} := by decide
    have hf2 : (Finset.Icc 1 2).filter (fun a => Nat.Coprime a 2) = {1} := by decide
    rw [hf1, hf2]
    simp only [Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      Nat.totient_one, Nat.totient_two, Nat.cast_one, Int.cast_one, Int.cast_neg]
    have he1 : Complex.exp (-2 * Real.pi * Complex.I * ((2 * N : ℤ) : ℂ) * (1 : ℂ) / (1 : ℂ)) = 1 := by
      have : -2 * Real.pi * Complex.I * ((2 * N : ℤ) : ℂ) * (1 : ℂ) / (1 : ℂ) =
          ((-2 * N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I (-2 * N)
    have he2 : Complex.exp (-2 * Real.pi * Complex.I * ((2 * N : ℤ) : ℂ) * (1 : ℂ) / (2 : ℂ)) = 1 := by
      have : -2 * Real.pi * Complex.I * ((2 * N : ℤ) : ℂ) * (1 : ℂ) / (2 : ℂ) =
          ((-N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I (-N)
    push_cast at he1 he2 ⊢
    rw [he1, he2]
    norm_num
