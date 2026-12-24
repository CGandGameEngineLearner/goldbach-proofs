import Conjectures.Kourovka.OddClassSpectrum.Core

namespace OddSpectrum.Upper.Analytic

-- Section 8.1: Pure-rational norm approximation lemma

private theorem sq_mod16_eq (u : ℕ) : (u * u) % 16 = ((u % 8) * (u % 8)) % 16 := by
  have h : u = 8 * (u / 8) + u % 8 := (Nat.div_add_mod u 8).symm
  conv_lhs => rw [h]
  have hmul : (8 * (u / 8) + u % 8) * (8 * (u / 8) + u % 8) =
      16 * (4 * (u / 8) * (u / 8) + (u / 8) * (u % 8)) + (u % 8) * (u % 8) := by ring
  rw [hmul, Nat.mul_add_mod]

private theorem gap_u_1 {m : ℕ} (hm : 1 ≤ m) :
    ∃ u : ℕ, (u * u) % 16 = 1 ∧ u % 3 ≠ 0 ∧ u ≤ m ∧ m < u + 10 := by
  by_cases h0 : m % 24 = 0
  · refine ⟨m - 1, ?_, by omega, by omega, by omega⟩
    rw [sq_mod16_eq, show (m - 1) % 8 = 7 by omega]
  · by_cases h1 : m % 24 < 7
    · refine ⟨m - (m % 24 - 1), ?_, by omega, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 24 - 1)) % 8 = 1 by omega]
    · by_cases h2 : m % 24 < 17
      · refine ⟨m - (m % 24 - 7), ?_, by omega, by omega, by omega⟩
        rw [sq_mod16_eq, show (m - (m % 24 - 7)) % 8 = 7 by omega]
      · by_cases h3 : m % 24 < 23
        · refine ⟨m - (m % 24 - 17), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 17)) % 8 = 1 by omega]
        · refine ⟨m, ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show m % 8 = 7 by omega]

private theorem gap_u_9 {m : ℕ} (hm : 5 ≤ m) :
    ∃ u : ℕ, (u * u) % 16 = 9 ∧ u % 3 ≠ 0 ∧ u ≤ m ∧ m < u + 10 := by
  by_cases h0 : m % 24 < 5
  · refine ⟨m - (m % 24 + 5), ?_, by omega, by omega, by omega⟩
    rw [sq_mod16_eq, show (m - (m % 24 + 5)) % 8 = 3 by omega]
  · by_cases h1 : m % 24 < 11
    · refine ⟨m - (m % 24 - 5), ?_, by omega, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 24 - 5)) % 8 = 5 by omega]
    · by_cases h2 : m % 24 < 13
      · refine ⟨m - (m % 24 - 11), ?_, by omega, by omega, by omega⟩
        rw [sq_mod16_eq, show (m - (m % 24 - 11)) % 8 = 3 by omega]
      · by_cases h3 : m % 24 < 19
        · refine ⟨m - (m % 24 - 13), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 13)) % 8 = 5 by omega]
        · refine ⟨m - (m % 24 - 19), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 19)) % 8 = 3 by omega]

private theorem gap_u_0 {m : ℕ} (hm : 4 ≤ m) :
    ∃ u : ℕ, (u * u) % 16 = 0 ∧ u % 3 ≠ 0 ∧ u ≤ m ∧ m < u + 8 := by
  by_cases h0 : m % 24 < 4
  · refine ⟨m - (m % 24 + 4), ?_, by omega, by omega, by omega⟩
    rw [sq_mod16_eq, show (m - (m % 24 + 4)) % 8 = 4 by omega]
  · by_cases h1 : m % 24 < 8
    · refine ⟨m - (m % 24 - 4), ?_, by omega, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 24 - 4)) % 8 = 4 by omega]
    · by_cases h2 : m % 24 < 16
      · refine ⟨m - (m % 24 - 8), ?_, by omega, by omega, by omega⟩
        rw [sq_mod16_eq, show (m - (m % 24 - 8)) % 8 = 0 by omega]
      · by_cases h3 : m % 24 < 20
        · refine ⟨m - (m % 24 - 16), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 16)) % 8 = 0 by omega]
        · refine ⟨m - (m % 24 - 20), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 20)) % 8 = 4 by omega]

private theorem gap_u_4 {m : ℕ} (hm : 2 ≤ m) :
    ∃ u : ℕ, (u * u) % 16 = 4 ∧ u % 3 ≠ 0 ∧ u ≤ m ∧ m < u + 8 := by
  by_cases h0 : m % 24 < 2
  · refine ⟨m - (m % 24 + 2), ?_, by omega, by omega, by omega⟩
    rw [sq_mod16_eq, show (m - (m % 24 + 2)) % 8 = 6 by omega]
  · by_cases h1 : m % 24 < 10
    · refine ⟨m - (m % 24 - 2), ?_, by omega, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 24 - 2)) % 8 = 2 by omega]
    · by_cases h2 : m % 24 < 14
      · refine ⟨m - (m % 24 - 10), ?_, by omega, by omega, by omega⟩
        rw [sq_mod16_eq, show (m - (m % 24 - 10)) % 8 = 2 by omega]
      · by_cases h3 : m % 24 < 22
        · refine ⟨m - (m % 24 - 14), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 14)) % 8 = 6 by omega]
        · refine ⟨m - (m % 24 - 22), ?_, by omega, by omega, by omega⟩
          rw [sq_mod16_eq, show (m - (m % 24 - 22)) % 8 = 6 by omega]

private theorem gap_v_0 {m : ℕ} :
    ∃ v : ℕ, (v * v) % 16 = 0 ∧ v ≤ m ∧ m < v + 4 := by
  refine ⟨m - m % 4, ?_, by omega, by omega⟩
  rw [sq_mod16_eq]
  have h8 : (m - m % 4) % 8 = 0 ∨ (m - m % 4) % 8 = 4 := by omega
  rcases h8 with h | h <;> rw [h]

private theorem gap_v_4 {m : ℕ} (hm : 2 ≤ m) :
    ∃ v : ℕ, (v * v) % 16 = 4 ∧ v ≤ m ∧ m < v + 4 := by
  by_cases h0 : m % 4 < 2
  · refine ⟨m - (m % 4 + 2), ?_, by omega, by omega⟩
    rw [sq_mod16_eq]
    have h8 : (m - (m % 4 + 2)) % 8 = 2 ∨ (m - (m % 4 + 2)) % 8 = 6 := by omega
    rcases h8 with h | h <;> rw [h]
  · refine ⟨m - (m % 4 - 2), ?_, by omega, by omega⟩
    rw [sq_mod16_eq]
    have h8 : (m - (m % 4 - 2)) % 8 = 2 ∨ (m - (m % 4 - 2)) % 8 = 6 := by omega
    rcases h8 with h | h <;> rw [h]

private theorem gap_v_1 {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : ℕ, (v * v) % 16 = 1 ∧ v ≤ m ∧ m < v + 6 := by
  by_cases h0 : m % 8 = 0
  · refine ⟨m - 1, ?_, by omega, by omega⟩
    rw [sq_mod16_eq, show (m - 1) % 8 = 7 by omega]
  · by_cases h1 : m % 8 < 7
    · refine ⟨m - (m % 8 - 1), ?_, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 8 - 1)) % 8 = 1 by omega]
    · refine ⟨m, ?_, by omega, by omega⟩
      rw [sq_mod16_eq, show m % 8 = 7 by omega]

private theorem gap_v_9 {m : ℕ} (hm : 3 ≤ m) :
    ∃ v : ℕ, (v * v) % 16 = 9 ∧ v ≤ m ∧ m < v + 6 := by
  by_cases h0 : m % 8 < 3
  · refine ⟨m - (m % 8 + 3), ?_, by omega, by omega⟩
    rw [sq_mod16_eq, show (m - (m % 8 + 3)) % 8 = 5 by omega]
  · by_cases h1 : m % 8 < 5
    · refine ⟨m - (m % 8 - 3), ?_, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 8 - 3)) % 8 = 3 by omega]
    · refine ⟨m - (m % 8 - 5), ?_, by omega, by omega⟩
      rw [sq_mod16_eq, show (m - (m % 8 - 5)) % 8 = 5 by omega]

private theorem choose_coord {Z : ℚ} (hZ : 0 ≤ Z) {c d w0 : ℕ} (hc : 0 < c)
    (hw0 : w0 * w0 ≤ ⌊Z⌋₊ / c)
    {P : ℕ → Prop} (hgap : ∀ m : ℕ, w0 ≤ m → ∃ w : ℕ, P w ∧ w ≤ m ∧ m < w + d) :
    ∃ w : ℕ, P w ∧ ((c * w * w : ℕ) : ℚ) ≤ Z ∧ Z < (c : ℚ) * ((w : ℚ) + (d : ℚ)) ^ 2 := by
  let M := ⌊Z⌋₊
  have hMZ : (M : ℚ) ≤ Z := Nat.floor_le hZ
  have hZM : Z < (M : ℚ) + 1 := Nat.lt_floor_add_one Z
  let m := Nat.sqrt (M / c)
  have hm0 : w0 ≤ m := Nat.le_sqrt.mpr hw0
  obtain ⟨w, hPw, hwm, hmw⟩ := hgap m hm0
  refine ⟨w, hPw, ?_, ?_⟩
  · have h1 : c * w * w ≤ M := by
      have hsq : m * m ≤ M / c := Nat.sqrt_le (M / c)
      have hwsq : w * w ≤ m * m := Nat.mul_le_mul hwm hwm
      have hcm : c * (w * w) ≤ c * (M / c) := Nat.mul_le_mul_left c (hwsq.trans hsq)
      have hdiv : c * (M / c) ≤ M := Nat.mul_div_le M c
      calc c * w * w = c * (w * w) := by ring
        _ ≤ M := hcm.trans hdiv
    exact (Nat.cast_le.mpr h1).trans hMZ
  · have hlt_div : M / c < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (M / c)
    have hle_wd : m + 1 ≤ w + d := by omega
    have hdiv_lt : M / c < (w + d) * (w + d) :=
      lt_of_lt_of_le hlt_div (Nat.mul_le_mul hle_wd hle_wd)
    have hM_lt : M + 1 ≤ c * ((w + d) * (w + d)) := by
      have hdm : c * (M / c) + M % c = M := Nat.div_add_mod M c
      have hmod : M % c < c := Nat.mod_lt M hc
      have hstep : M / c + 1 ≤ (w + d) * (w + d) := hdiv_lt
      have hmul : c * (M / c + 1) ≤ c * ((w + d) * (w + d)) := Nat.mul_le_mul_left c hstep
      have hcm : M + 1 ≤ c * (M / c + 1) := by
        rw [mul_add, mul_one]
        omega
      exact hcm.trans hmul
    have hcast : (M : ℚ) + 1 ≤ (c : ℚ) * ((w : ℚ) + (d : ℚ)) ^ 2 := by
      have hq : ((M + 1 : ℕ) : ℚ) ≤ ((c * ((w + d) * (w + d)) : ℕ) : ℚ) :=
        Nat.cast_le.mpr hM_lt
      push_cast at hq
      have hsq : ((w : ℚ) + (d : ℚ)) * ((w : ℚ) + (d : ℚ)) = ((w : ℚ) + (d : ℚ)) ^ 2 := by ring
      linarith [hq, hsq]
    exact lt_of_lt_of_le hZM hcast

private theorem quad_step_172 {a Y : ℚ} (hY0 : 0 ≤ Y) (hYa : Y ≤ a + 172) :
    80 * Y ^ 2 ≤ 81 * a ^ 2 + 6480 * 172 ^ 2 := by
  have hsq : Y ^ 2 ≤ (a + 172) ^ 2 :=
    mul_le_mul hYa hYa hY0 (by linarith) |> fun h => by
      calc Y ^ 2 = Y * Y := by ring
        _ ≤ (a + 172) * (a + 172) := h
        _ = (a + 172) ^ 2 := by ring
  have hnonneg : (0 : ℚ) ≤ (a - 80 * 172) ^ 2 := sq_nonneg _
  have hexp : 81 * a ^ 2 + 6480 * 172 ^ 2 - 80 * (a + 172) ^ 2 = (a - 80 * 172) ^ 2 := by ring
  linarith

private theorem norm_step_core {X : ℚ} (hX : (610000 : ℚ) ≤ X)
    {c1 d1 c2 d2 w1 w2 : ℕ}
    (h1lo : ((c1 * w1 * w1 : ℕ) : ℚ) ≤ X - 64)
    (h1hi : X - 64 < (c1 : ℚ) * ((w1 : ℚ) + (d1 : ℚ)) ^ 2)
    (hc1a : (2 * (c1 : ℚ) * (d1 : ℚ)) ^ 2 ≤ 432 * (c1 : ℚ))
    (hc1b : (c1 : ℚ) * (d1 : ℚ) ^ 2 ≤ 108)
    (h2lo : ((c2 * w2 * w2 : ℕ) : ℚ) ≤ X - ((c1 * w1 * w1 : ℕ) : ℚ))
    (h2hi : X - ((c1 * w1 * w1 : ℕ) : ℚ) < (c2 : ℚ) * ((w2 : ℚ) + (d2 : ℚ)) ^ 2)
    (hc2 : (c2 : ℚ) * (d2 : ℚ) ^ 2 ≤ 64) :
    ((c1 * w1 * w1 + c2 * w2 * w2 : ℕ) : ℚ) ≤ X ∧
    (X - ((c1 * w1 * w1 + c2 * w2 * w2 : ℕ) : ℚ)) ^ 4 ≤ (74 : ℚ) ^ 4 * X := by
  let Y : ℚ := X - ((c1 * w1 * w1 : ℕ) : ℚ)
  have hY64 : (64 : ℚ) ≤ Y := by dsimp [Y]; linarith
  have hYpos : (0 : ℚ) ≤ Y := by linarith
  have hc2nn : (0 : ℚ) ≤ (c2 : ℚ) := Nat.cast_nonneg c2
  have hw2nn : (0 : ℚ) ≤ (w2 : ℚ) := Nat.cast_nonneg w2
  have hd2nn : (0 : ℚ) ≤ (d2 : ℚ) := Nat.cast_nonneg d2
  let a : ℚ := 2 * (c1 : ℚ) * (d1 : ℚ) * (w1 : ℚ)
  have hcast1 : ((c1 * w1 * w1 : ℕ) : ℚ) = (c1 : ℚ) * (w1 : ℚ) ^ 2 := by push_cast; ring
  have hY_le : Y ≤ a + 172 := by
    have hexp : (c1 : ℚ) * ((w1 : ℚ) + (d1 : ℚ)) ^ 2 - (c1 : ℚ) * (w1 : ℚ) ^ 2 =
        a + (c1 : ℚ) * (d1 : ℚ) ^ 2 := by dsimp [a]; ring
    dsimp [Y]
    rw [hcast1]
    linarith
  have ha2 : a ^ 2 ≤ 432 * X := by
    have hc1w : (c1 : ℚ) * (w1 : ℚ) ^ 2 ≤ X := by linarith
    have ha_eq : a ^ 2 = (2 * (c1 : ℚ) * (d1 : ℚ)) ^ 2 * (w1 : ℚ) ^ 2 := by dsimp [a]; ring
    rw [ha_eq]
    have hmul : (2 * (c1 : ℚ) * (d1 : ℚ)) ^ 2 * (w1 : ℚ) ^ 2 ≤
        432 * (c1 : ℚ) * (w1 : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right hc1a (sq_nonneg _)
    linarith
  have hYsq : 100 * Y ^ 2 ≤ 211 ^ 2 * X := by
    have h1 := quad_step_172 hYpos hY_le
    linarith
  let A : ℚ := Y - ((c2 * w2 * w2 : ℕ) : ℚ)
  have hAnn : (0 : ℚ) ≤ A := by dsimp [A, Y]; linarith
  have hcast2 : ((c2 * w2 * w2 : ℕ) : ℚ) = (c2 : ℚ) * (w2 : ℚ) ^ 2 := by push_cast; ring
  have hsub_le : (c2 : ℚ) * ((w2 : ℚ) - (d2 : ℚ)) ^ 2 ≤ Y := by
    by_cases hwd : (d2 : ℚ) ≤ (w2 : ℚ)
    · have hdiff : (0 : ℚ) ≤ (d2 : ℚ) * (2 * (w2 : ℚ) - (d2 : ℚ)) :=
        mul_nonneg hd2nn (by linarith)
      have hsq : ((w2 : ℚ) - (d2 : ℚ)) ^ 2 ≤ (w2 : ℚ) ^ 2 := by linarith [hdiff]
      have hmul := mul_le_mul_of_nonneg_left hsq hc2nn
      dsimp [Y] at h2lo ⊢
      rw [hcast2] at h2lo
      linarith
    · have hdiff : (0 : ℚ) ≤ (w2 : ℚ) * (2 * (d2 : ℚ) - (w2 : ℚ)) :=
        mul_nonneg hw2nn (by linarith)
      have hsq : ((w2 : ℚ) - (d2 : ℚ)) ^ 2 ≤ (d2 : ℚ) ^ 2 := by linarith [hdiff]
      have hmul := mul_le_mul_of_nonneg_left hsq hc2nn
      linarith
  have hA2 : A ^ 2 ≤ 256 * Y := by
    let B : ℚ := (c2 : ℚ) * (d2 : ℚ) ^ 2
    have hBnn : (0 : ℚ) ≤ B := by positivity
    have hB64 : B ≤ 64 := hc2
    have hf1 : (0 : ℚ) ≤ Y - (c2 : ℚ) * ((w2 : ℚ) - (d2 : ℚ)) ^ 2 := by linarith
    have hf2 : Y - (c2 : ℚ) * ((w2 : ℚ) + (d2 : ℚ)) ^ 2 ≤ 0 := by
      dsimp [Y]
      linarith
    have hprod : (Y - (c2 : ℚ) * ((w2 : ℚ) - (d2 : ℚ)) ^ 2) *
        (Y - (c2 : ℚ) * ((w2 : ℚ) + (d2 : ℚ)) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hf1 hf2
    have hid : (Y - (c2 : ℚ) * ((w2 : ℚ) - (d2 : ℚ)) ^ 2) *
        (Y - (c2 : ℚ) * ((w2 : ℚ) + (d2 : ℚ)) ^ 2) =
        A ^ 2 + 2 * A * B + B ^ 2 - 4 * B * Y := by
      dsimp [A, B]
      rw [hcast2]
      ring
    rw [hid] at hprod
    have h2AB : (0 : ℚ) ≤ 2 * A * B := by positivity
    have hB2 : (0 : ℚ) ≤ B ^ 2 := sq_nonneg B
    have h4BY : 4 * B * Y ≤ 256 * Y := mul_le_mul_of_nonneg_right (by linarith) hYpos
    linarith
  have hAsum : A = X - ((c1 * w1 * w1 + c2 * w2 * w2 : ℕ) : ℚ) := by
    dsimp [A, Y]
    push_cast
    ring
  refine ⟨by linarith, ?_⟩
  rw [← hAsum]
  have hA4 : A ^ 4 ≤ 256 ^ 2 * Y ^ 2 := by
    have hsq := mul_le_mul hA2 hA2 (sq_nonneg A) (by positivity)
    calc A ^ 4 = A ^ 2 * A ^ 2 := by ring
      _ ≤ (256 * Y) * (256 * Y) := hsq
      _ = 256 ^ 2 * Y ^ 2 := by ring
  linarith

private theorem coprime_norm_six {U V0 h : ℕ} (hodd : Odd h)
    (hmod : (U * U + 3 * V0 * V0) % 16 = h) (hU3 : U % 3 ≠ 0) :
    Nat.Coprime (U * U + 3 * V0 * V0) 6 := by
  have h2 : Nat.Coprime (U * U + 3 * V0 * V0) 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    rw [Nat.odd_iff] at hodd
    omega
  have h3 : Nat.Coprime (U * U + 3 * V0 * V0) 3 := by
    rw [Nat.coprime_comm]
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ?_
    intro hdvd
    have hrem : (U * U + 3 * V0 * V0) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h3v : (3 * V0 * V0) % 3 = 0 := by
      rw [show 3 * V0 * V0 = 3 * (V0 * V0) by ring]
      omega
    have hU2 : (U * U) % 3 = 0 := by omega
    have hUm : ((U % 3) * (U % 3)) % 3 = 0 := by
      rw [← Nat.mul_mod]
      exact hU2
    have hcases : U % 3 = 1 ∨ U % 3 = 2 := by omega
    rcases hcases with h1 | h1 <;> rw [h1] at hUm <;> norm_num at hUm
  exact h2.mul_right h3

private theorem norm_gt_one {X : ℚ} (hX : (610000 : ℚ) ≤ X) {s : ℕ}
    (h4 : (X - (s : ℚ)) ^ 4 ≤ (74 : ℚ) ^ 4 * X) : 1 < s := by
  by_contra hle
  have hs1 : (s : ℚ) ≤ 1 := by
    have : s ≤ 1 := by omega
    exact_mod_cast this
  have hdiff : X - 1 ≤ X - (s : ℚ) := by linarith
  have hpos : (0 : ℚ) ≤ X - 1 := by linarith
  have hpow : (X - 1) ^ 4 ≤ (X - (s : ℚ)) ^ 4 := pow_le_pow_left₀ hpos hdiff 4
  have hbig : (74 : ℚ) ^ 4 * X < (X - 1) ^ 4 := by
    have h1 : (609999 : ℚ) ≤ X - 1 := by linarith
    have h2 : (609999 : ℚ) ^ 3 ≤ (X - 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    have h3 : (609999 : ℚ) ^ 3 * (X - 1) ≤ (X - 1) ^ 3 * (X - 1) :=
      mul_le_mul_of_nonneg_right h2 hpos
    have h4eq : (X - 1) ^ 3 * (X - 1) = (X - 1) ^ 4 := by ring
    linarith
  linarith

private theorem norm_mod16_combine {U V0 ru rv h : ℕ}
    (hU : (U * U) % 16 = ru) (hV : (V0 * V0) % 16 = rv) (hrv : (ru + 3 * rv) % 16 = h) :
    (U * U + 3 * V0 * V0) % 16 = h := by
  have hV' : V0 * V0 ≡ rv [MOD 16] := by
    change (V0 * V0) % 16 = rv % 16
    have hrv16 : rv < 16 := by rw [← hV]; exact Nat.mod_lt _ (by decide)
    rw [hV, Nat.mod_eq_of_lt hrv16]
  have hU' : U * U ≡ ru [MOD 16] := by
    change (U * U) % 16 = ru % 16
    have hru16 : ru < 16 := by rw [← hU]; exact Nat.mod_lt _ (by decide)
    rw [hU, Nat.mod_eq_of_lt hru16]
  have hcomb : (U * U + 3 * (V0 * V0)) % 16 = (ru + 3 * rv) % 16 :=
    hU'.add (hV'.mul_left 3)
  rw [show U * U + 3 * V0 * V0 = U * U + 3 * (V0 * V0) by ring]
  exact hcomb.trans hrv

private theorem norm_approx_case1 {X : ℚ} (hX : (610000 : ℚ) ≤ X)
    {h ru rv u0 v0 : ℕ} (hodd : Odd h) (hu0 : u0 ≤ 5) (hv0 : v0 ≤ 2)
    (hrv : (ru + 3 * rv) % 16 = h)
    (hgu : ∀ m : ℕ, u0 ≤ m → ∃ u : ℕ, (u * u) % 16 = ru ∧ u % 3 ≠ 0 ∧ u ≤ m ∧ m < u + 10)
    (hgv : ∀ m : ℕ, v0 ≤ m → ∃ v : ℕ, (v * v) % 16 = rv ∧ v ≤ m ∧ m < v + 4) :
    ∃ U V0 : ℕ,
      let s := U * U + 3 * V0 * V0
      1 < s ∧ Nat.Coprime s 6 ∧ s % 16 = h ∧
      (s : ℚ) ≤ X ∧ (X - (s : ℚ)) ^ 4 ≤ (74 : ℚ) ^ 4 * X := by
  have hX64 : (0 : ℚ) ≤ X - 64 := by linarith
  have hfl1 : 609936 ≤ ⌊X - 64⌋₊ := by
    rw [Nat.le_floor_iff hX64]
    norm_num
    linarith
  have hu0sq : u0 * u0 ≤ ⌊X - 64⌋₊ / 1 := by
    rw [Nat.div_one]
    have h25 : u0 * u0 ≤ 25 := Nat.mul_le_mul hu0 hu0
    omega
  obtain ⟨U, ⟨hUmod, hU3⟩, hUlo, hUhi⟩ :=
    choose_coord hX64 (c := 1) (d := 10) (by decide) hu0sq
      (P := fun u => (u * u) % 16 = ru ∧ u % 3 ≠ 0)
      (fun m hm => by
        obtain ⟨u, h1, h2, h3, h4⟩ := hgu m hm
        exact ⟨u, ⟨h1, h2⟩, h3, h4⟩)
  let Y : ℚ := X - ((1 * U * U : ℕ) : ℚ)
  have hY64 : (64 : ℚ) ≤ Y := by dsimp [Y]; linarith
  have hYnn : (0 : ℚ) ≤ Y := by linarith
  have hfl2 : 64 ≤ ⌊Y⌋₊ := by
    rw [Nat.le_floor_iff hYnn]
    norm_num
    exact hY64
  have hv0sq : v0 * v0 ≤ ⌊Y⌋₊ / 3 := by
    have h4 : v0 * v0 ≤ 4 := Nat.mul_le_mul hv0 hv0
    omega
  obtain ⟨V0, hVmod, hVlo, hVhi⟩ :=
    choose_coord hYnn (c := 3) (d := 4) (by decide) hv0sq
      (P := fun v => (v * v) % 16 = rv) hgv
  have hcore := norm_step_core hX (c1 := 1) (d1 := 10) (c2 := 3) (d2 := 4)
    hUlo hUhi (by norm_num) (by norm_num) hVlo hVhi (by norm_num)
  simp only [one_mul] at hcore
  have hsmod : (U * U + 3 * V0 * V0) % 16 = h := norm_mod16_combine hUmod hVmod hrv
  exact ⟨U, V0, norm_gt_one hX hcore.2, coprime_norm_six hodd hsmod hU3, hsmod, hcore.1, hcore.2⟩

private theorem norm_approx_case3 {X : ℚ} (hX : (610000 : ℚ) ≤ X)
    {h ru rv u0 v0 : ℕ} (hodd : Odd h) (hu0 : u0 ≤ 4) (hv0 : v0 ≤ 3)
    (hrv : (ru + 3 * rv) % 16 = h)
    (hgu : ∀ m : ℕ, u0 ≤ m → ∃ u : ℕ, (u * u) % 16 = ru ∧ u % 3 ≠ 0 ∧ u ≤ m ∧ m < u + 8)
    (hgv : ∀ m : ℕ, v0 ≤ m → ∃ v : ℕ, (v * v) % 16 = rv ∧ v ≤ m ∧ m < v + 6) :
    ∃ U V0 : ℕ,
      let s := U * U + 3 * V0 * V0
      1 < s ∧ Nat.Coprime s 6 ∧ s % 16 = h ∧
      (s : ℚ) ≤ X ∧ (X - (s : ℚ)) ^ 4 ≤ (74 : ℚ) ^ 4 * X := by
  have hX64 : (0 : ℚ) ≤ X - 64 := by linarith
  have hfl1 : 609936 ≤ ⌊X - 64⌋₊ := by
    rw [Nat.le_floor_iff hX64]
    norm_num
    linarith
  have hv0sq : v0 * v0 ≤ ⌊X - 64⌋₊ / 3 := by
    have h9 : v0 * v0 ≤ 9 := Nat.mul_le_mul hv0 hv0
    omega
  obtain ⟨V0, hVmod, hVlo, hVhi⟩ :=
    choose_coord hX64 (c := 3) (d := 6) (by decide) hv0sq
      (P := fun v => (v * v) % 16 = rv) hgv
  let Y : ℚ := X - ((3 * V0 * V0 : ℕ) : ℚ)
  have hY64 : (64 : ℚ) ≤ Y := by dsimp [Y]; linarith
  have hYnn : (0 : ℚ) ≤ Y := by linarith
  have hfl2 : 64 ≤ ⌊Y⌋₊ := by
    rw [Nat.le_floor_iff hYnn]
    norm_num
    exact hY64
  have hu0sq : u0 * u0 ≤ ⌊Y⌋₊ / 1 := by
    rw [Nat.div_one]
    have h16 : u0 * u0 ≤ 16 := Nat.mul_le_mul hu0 hu0
    omega
  obtain ⟨U, ⟨hUmod, hU3⟩, hUlo, hUhi⟩ :=
    choose_coord hYnn (c := 1) (d := 8) (by decide) hu0sq
      (P := fun u => (u * u) % 16 = ru ∧ u % 3 ≠ 0)
      (fun m hm => by
        obtain ⟨u, h1, h2, h3, h4⟩ := hgu m hm
        exact ⟨u, ⟨h1, h2⟩, h3, h4⟩)
  have hcore := norm_step_core hX (c1 := 3) (d1 := 6) (c2 := 1) (d2 := 8)
    hVlo hVhi (by norm_num) (by norm_num) hUlo hUhi (by norm_num)
  have hcomm : 3 * V0 * V0 + 1 * U * U = U * U + 3 * V0 * V0 := by ring
  rw [hcomm] at hcore
  have hsmod : (U * U + 3 * V0 * V0) % 16 = h := norm_mod16_combine hUmod hVmod hrv
  exact ⟨U, V0, norm_gt_one hX hcore.2, coprime_norm_six hodd hsmod hU3, hsmod, hcore.1, hcore.2⟩

theorem norm_approx {X : ℚ} (hX : (610000 : ℚ) ≤ X) {h : ℕ} (hodd : Odd h) (hh : h < 16) :
    ∃ U V0 : ℕ,
      let s := U * U + 3 * V0 * V0
      1 < s ∧ Nat.Coprime s 6 ∧ s % 16 = h ∧
      (s : ℚ) ≤ X ∧ (X - (s : ℚ)) ^ 4 ≤ (74 : ℚ) ^ 4 * X := by
  have hcases : h = 1 ∨ h = 3 ∨ h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 11 ∨ h = 13 ∨ h = 15 := by
    rw [Nat.odd_iff] at hodd
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact norm_approx_case1 hX hodd (u0 := 1) (v0 := 0) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_1 hm) (fun _ _ => gap_v_0)
  · exact norm_approx_case3 hX hodd (u0 := 4) (v0 := 1) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_0 hm) (fun _ hm => gap_v_1 hm)
  · exact norm_approx_case1 hX hodd (u0 := 5) (v0 := 2) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_9 hm) (fun _ hm => gap_v_4 hm)
  · exact norm_approx_case3 hX hodd (u0 := 2) (v0 := 1) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_4 hm) (fun _ hm => gap_v_1 hm)
  · exact norm_approx_case1 hX hodd (u0 := 5) (v0 := 0) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_9 hm) (fun _ _ => gap_v_0)
  · exact norm_approx_case3 hX hodd (u0 := 4) (v0 := 3) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_0 hm) (fun _ hm => gap_v_9 hm)
  · exact norm_approx_case1 hX hodd (u0 := 1) (v0 := 2) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_1 hm) (fun _ hm => gap_v_4 hm)
  · exact norm_approx_case3 hX hodd (u0 := 2) (v0 := 3) (by decide) (by decide) (by decide)
      (fun _ hm => gap_u_4 hm) (fun _ hm => gap_v_9 hm)

-- Section 8.2: Abstract Word-Table Interval Theorem

def AdjAll {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: tl => R a b ∧ AdjAll R (b :: tl)

def StepCond (I J lo hi : ℕ) (p q : ℕ × ℕ) : Prop :=
  p.1 % 16 = q.1 % 16 ∧
  p.2 % 16 = q.2 % 16 ∧
  16 * (2 * hi + 8) + p.1 ≤ 16 * (I + J) + q.1 ∧
  199 * lo * (16 * (2 * hi + 8) + p.1) + 1600 * p.2 ≤
    199 * lo * (16 * (I + J) + q.1) + 1600 * q.2

def StepCondInt (I J lo hi : ℕ) (p q : ℕ × ℕ) : Prop :=
  16 ∣ ((p.1 : ℤ) - (q.1 : ℤ)) ∧
  16 ∣ ((p.2 : ℤ) - (q.2 : ℤ)) ∧
  1600 * max 0 (((p.2 : ℤ) - (q.2 : ℤ)) / 16) ≤
    199 * (lo : ℤ) * ((I + J : ℤ) - 2 * (hi : ℤ) - 8 - ((p.1 : ℤ) - (q.1 : ℤ)) / 16)

theorem stepCond_of_stepCondInt {I J lo hi : ℕ} (hlo : 0 < lo) {p q : ℕ × ℕ}
    (h : StepCondInt I J lo hi p q) : StepCond I J lo hi p q := by
  rcases h with ⟨hd1, hd2, hineq⟩
  have hmod1 : p.1 % 16 = q.1 % 16 := by
    obtain ⟨k, hk⟩ := hd1
    omega
  have hmod2 : p.2 % 16 = q.2 % 16 := by
    obtain ⟨k, hk⟩ := hd2
    omega
  have hmul1 : 16 * (((p.1 : ℤ) - (q.1 : ℤ)) / 16) = (p.1 : ℤ) - (q.1 : ℤ) :=
    Int.mul_ediv_cancel' hd1
  have hmul2 : 16 * (((p.2 : ℤ) - (q.2 : ℤ)) / 16) = (p.2 : ℤ) - (q.2 : ℤ) :=
    Int.mul_ediv_cancel' hd2
  have h0 : (0 : ℤ) ≤ 199 * (lo : ℤ) * ((I + J : ℤ) - 2 * (hi : ℤ) - 8 -
      ((p.1 : ℤ) - (q.1 : ℤ)) / 16) := by
    have hm : (0 : ℤ) ≤ max 0 (((p.2 : ℤ) - (q.2 : ℤ)) / 16) := le_max_left _ _
    linarith
  have hdiff_nn : (0 : ℤ) ≤ (I + J : ℤ) - 2 * (hi : ℤ) - 8 - ((p.1 : ℤ) - (q.1 : ℤ)) / 16 := by
    have hpos : (0 : ℤ) < 199 * (lo : ℤ) := by positivity
    exact nonneg_of_mul_nonneg_right h0 hpos
  have hstep1 : 16 * (2 * hi + 8) + p.1 ≤ 16 * (I + J) + q.1 := by
    have h16 : (0 : ℤ) ≤ 16 * ((I + J : ℤ) - 2 * (hi : ℤ) - 8) - ((p.1 : ℤ) - (q.1 : ℤ)) := by
      linarith [hmul1]
    omega
  have hstep2 : 199 * lo * (16 * (2 * hi + 8) + p.1) + 1600 * p.2 ≤
      199 * lo * (16 * (I + J) + q.1) + 1600 * q.2 := by
    have hm : ((p.2 : ℤ) - (q.2 : ℤ)) / 16 ≤ max 0 (((p.2 : ℤ) - (q.2 : ℤ)) / 16) :=
      le_max_right _ _
    have h1 : 1600 * (((p.2 : ℤ) - (q.2 : ℤ)) / 16) ≤
        199 * (lo : ℤ) * ((I + J : ℤ) - 2 * (hi : ℤ) - 8 - ((p.1 : ℤ) - (q.1 : ℤ)) / 16) := by
      linarith
    have h16 : 1600 * ((p.2 : ℤ) - (q.2 : ℤ)) ≤
        199 * (lo : ℤ) * (16 * ((I + J : ℤ) - 2 * (hi : ℤ) - 8) - ((p.1 : ℤ) - (q.1 : ℤ))) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 16)
      have hl : 16 * (1600 * (((p.2 : ℤ) - (q.2 : ℤ)) / 16)) =
          1600 * ((p.2 : ℤ) - (q.2 : ℤ)) := by
        calc 16 * (1600 * (((p.2 : ℤ) - (q.2 : ℤ)) / 16))
            = 1600 * (16 * (((p.2 : ℤ) - (q.2 : ℤ)) / 16)) := by ring
          _ = 1600 * ((p.2 : ℤ) - (q.2 : ℤ)) := by rw [hmul2]
      have hr : 16 * (199 * (lo : ℤ) * ((I + J : ℤ) - 2 * (hi : ℤ) - 8 -
          ((p.1 : ℤ) - (q.1 : ℤ)) / 16)) =
          199 * (lo : ℤ) * (16 * ((I + J : ℤ) - 2 * (hi : ℤ) - 8) - ((p.1 : ℤ) - (q.1 : ℤ))) := by
        calc 16 * (199 * (lo : ℤ) * ((I + J : ℤ) - 2 * (hi : ℤ) - 8 -
              ((p.1 : ℤ) - (q.1 : ℤ)) / 16))
            = 199 * (lo : ℤ) * (16 * ((I + J : ℤ) - 2 * (hi : ℤ) - 8) -
              16 * (((p.1 : ℤ) - (q.1 : ℤ)) / 16)) := by ring
          _ = 199 * (lo : ℤ) * (16 * ((I + J : ℤ) - 2 * (hi : ℤ) - 8) -
              ((p.1 : ℤ) - (q.1 : ℤ))) := by rw [hmul1]
      linarith
    zify
    linarith
  exact ⟨hmod1, hmod2, hstep1, hstep2⟩

theorem adjAll_mono {α : Type*} {R S : α → α → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {xs : List α}, AdjAll R xs → AdjAll S xs
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2⟩ => ⟨hRS _ _ h1, adjAll_mono hRS h2⟩

theorem adjAll_of_getElem {α : Type*} {R : α → α → Prop} :
    ∀ {xs : List α}, (∀ k : ℕ, (hk : k + 1 < xs.length) → R xs[k] xs[k + 1]) → AdjAll R xs
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => by
    refine ⟨h 0 (by simp), adjAll_of_getElem (fun k hk => ?_)⟩
    exact h (k + 1) (by simp at hk ⊢; omega)

private theorem adjAll_const_last {α β : Type*} {f : α → β} :
    ∀ {xs : List α} {last : α},
      xs.getLast? = some last →
      AdjAll (fun p q => f p = f q) xs →
      ∀ p ∈ xs, f p = f last
  | [], _, hlast, _, _, _ => by simp at hlast
  | [x], last, hlast, _, p, hp => by
    simp at hlast hp
    subst last p
    rfl
  | x :: y :: tl, last, hlast, ⟨hxy, hrest⟩, p, hp => by
    have hlast' : (y :: tl).getLast? = some last := by
      simpa using hlast
    have ih := adjAll_const_last hlast' hrest
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hxy.trans (ih y (List.mem_cons_self))
    · exact ih p hmem

private theorem adjAll_ivp {α : Type*} {f : α → ℤ} {loD hiD : ℤ} :
    ∀ {xs : List α} {hd last : α},
      xs.head? = some hd →
      xs.getLast? = some last →
      f hd ≤ hiD →
      loD ≤ f last →
      AdjAll (fun p q => f q - f p ≤ hiD - loD) xs →
      ∃ p ∈ xs, loD ≤ f p ∧ f p ≤ hiD
  | [], _, _, hhd, _, _, _, _ => by simp at hhd
  | [x], hd, last, hhd, hlast, hfhd, hflast, _ => by
    simp at hhd hlast
    subst hd last
    exact ⟨x, by simp, hflast, hfhd⟩
  | x :: y :: tl, hd, last, hhd, hlast, hfhd, hflast, ⟨hxy, hrest⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hd
    by_cases hlo : loD ≤ f x
    · exact ⟨x, by simp, hlo, hfhd⟩
    · have hfy : f y ≤ hiD := by omega
      have hlast' : (y :: tl).getLast? = some last := by
        simpa using hlast
      obtain ⟨p, hp, hplo, hphi⟩ := adjAll_ivp rfl hlast' hfy hflast hrest
      exact ⟨p, List.mem_cons_of_mem x hp, hplo, hphi⟩

private theorem odd_pow4_mod16 {a : ℕ} (ha : Odd a) : (a ^ 4) % 16 = 1 := by
  rw [Nat.odd_iff] at ha
  have h16 : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 7 ∨
      a % 16 = 9 ∨ a % 16 = 11 ∨ a % 16 = 13 ∨ a % 16 = 15 := by omega
  rw [Nat.pow_mod]
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h]

private theorem coprime_add_eight_of_odd {s : ℕ} (hs : Odd s) : Nat.Coprime (s + 8) s := by
  rw [Nat.coprime_comm, Nat.coprime_self_add_right]
  have h2 : Nat.Coprime s 2 := (Nat.coprime_two_right).mpr hs
  exact h2.pow_right 3

private theorem step_residual_diff {I J lo hi s t : ℕ} {p q : ℕ × ℕ}
    (hsleI : s ≤ I) (hslehi : s ≤ hi) (hs_gelo : 199 * lo ≤ 200 * s)
    (hstep : StepCond I J lo hi p q) :
    let D : ℕ × ℕ → ℤ := fun x => ((t : ℤ) - (s : ℤ) * (x.1 : ℤ) - 8 * (x.2 : ℤ)) / 16
    let r := s + 8
    let loD : ℤ := ((r * s : ℕ) : ℤ)
    let hiD : ℤ := ((r * I + s * J : ℕ) : ℤ) - ((r * s : ℕ) : ℤ)
    D q - D p ≤ hiD - loD := by
  dsimp only
  rcases hstep with ⟨hm1, hm2, hrl, h199⟩
  have hd1 : (16 : ℤ) ∣ ((p.1 : ℤ) - (q.1 : ℤ)) := by omega
  have hd2 : (16 : ℤ) ∣ (8 * ((p.2 : ℤ) - (q.2 : ℤ))) := by omega
  have hdiff_mod : (16 : ℤ) ∣ ((s : ℤ) * ((p.1 : ℤ) - (q.1 : ℤ)) +
      8 * ((p.2 : ℤ) - (q.2 : ℤ))) := dvd_add (dvd_mul_of_dvd_right hd1 _) hd2
  have hDp_mod : (t : ℤ) - (s : ℤ) * (q.1 : ℤ) - 8 * (q.2 : ℤ) =
      ((t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ)) +
        ((s : ℤ) * ((p.1 : ℤ) - (q.1 : ℤ)) + 8 * ((p.2 : ℤ) - (q.2 : ℤ))) := by ring
  have hDq_sub : ((t : ℤ) - (s : ℤ) * (q.1 : ℤ) - 8 * (q.2 : ℤ)) / 16 -
      ((t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ)) / 16 =
      ((s : ℤ) * ((p.1 : ℤ) - (q.1 : ℤ)) + 8 * ((p.2 : ℤ) - (q.2 : ℤ))) / 16 := by
    rw [hDp_mod, Int.add_ediv_of_dvd_right hdiff_mod]
    ring
  have h16Dq : 16 * (((t : ℤ) - (s : ℤ) * (q.1 : ℤ) - 8 * (q.2 : ℤ)) / 16 -
      ((t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ)) / 16) =
      (s : ℤ) * ((p.1 : ℤ) - (q.1 : ℤ)) + 8 * ((p.2 : ℤ) - (q.2 : ℤ)) := by
    rw [hDq_sub, Int.mul_ediv_cancel' hdiff_mod]
  have hgap : (s : ℤ) * (16 * ((I : ℤ) + (J : ℤ)) - 16 * (2 * (hi : ℤ) + 8)) ≤
      16 * ((((s + 8) * I + s * J : ℕ) : ℤ) - (((s + 8) * s : ℕ) : ℤ) - (((s + 8) * s : ℕ) : ℤ)) := by
    have hdiff : 16 * ((((s + 8) * I + s * J : ℕ) : ℤ) - (((s + 8) * s : ℕ) : ℤ) -
        (((s + 8) * s : ℕ) : ℤ)) -
        (s : ℤ) * (16 * ((I : ℤ) + (J : ℤ)) - 16 * (2 * (hi : ℤ) + 8)) =
        128 * ((I : ℤ) - (s : ℤ)) + 32 * (s : ℤ) * ((hi : ℤ) - (s : ℤ)) := by
      push_cast
      ring
    have h1 : (0 : ℤ) ≤ 128 * ((I : ℤ) - (s : ℤ)) := by omega
    have h2 : (0 : ℤ) ≤ 32 * (s : ℤ) * ((hi : ℤ) - (s : ℤ)) :=
      mul_nonneg (by positivity) (by omega)
    linarith
  have hleft_right : 8 * ((p.2 : ℤ) - (q.2 : ℤ)) ≤
      (s : ℤ) * ((16 * ((I : ℤ) + (J : ℤ)) + (q.1 : ℤ)) -
        (16 * (2 * (hi : ℤ) + 8) + (p.1 : ℤ))) := by
    have hlr_z : (0 : ℤ) ≤ (16 * ((I : ℤ) + (J : ℤ)) + (q.1 : ℤ)) -
        (16 * (2 * (hi : ℤ) + 8) + (p.1 : ℤ)) := by omega
    have h199_z : 1600 * ((p.2 : ℤ) - (q.2 : ℤ)) ≤
        199 * (lo : ℤ) * ((16 * ((I : ℤ) + (J : ℤ)) + (q.1 : ℤ)) -
          (16 * (2 * (hi : ℤ) + 8) + (p.1 : ℤ))) := by
      have h199' : (199 * (lo : ℤ)) * (16 * (2 * (hi : ℤ) + 8) + (p.1 : ℤ)) + 1600 * (p.2 : ℤ) ≤
          (199 * (lo : ℤ)) * (16 * ((I : ℤ) + (J : ℤ)) + (q.1 : ℤ)) + 1600 * (q.2 : ℤ) := by
        exact_mod_cast h199
      linarith
    have h200s : 199 * (lo : ℤ) ≤ 200 * (s : ℤ) := by exact_mod_cast hs_gelo
    have hmul := mul_le_mul_of_nonneg_right h200s hlr_z
    linarith
  have hrearr : (s : ℤ) * ((p.1 : ℤ) - (q.1 : ℤ)) + 8 * ((p.2 : ℤ) - (q.2 : ℤ)) ≤
      (s : ℤ) * (16 * ((I : ℤ) + (J : ℤ)) - 16 * (2 * (hi : ℤ) + 8)) := by
    linarith
  linarith

private theorem first_row_residual_upper {I J W s : ℕ} {C D0 D1 : ℚ}
    (hCpos : 0 < C) (hsleC : (s : ℚ) ≤ C) (hsleI : s ≤ I)
    (hD0_le : D0 ≤ D1 - (s : ℚ) * (W : ℚ))
    (hD1_hi : D1 + C ^ 2 ≤ (s : ℚ) * ((I + J + W : ℕ) : ℚ)) :
    D0 ≤ ((((s + 8) * I + s * J : ℕ) : ℤ) - (((s + 8) * s : ℕ) : ℤ) : ℚ) := by
  have hhiD_q : ((((s + 8) * I + s * J : ℕ) : ℤ) - (((s + 8) * s : ℕ) : ℤ) : ℚ) =
      ((s : ℚ) + 8) * (I : ℚ) + (s : ℚ) * (J : ℚ) - ((s : ℚ) + 8) * (s : ℚ) := by
    push_cast
    ring
  have hIJW_cast : (s : ℚ) * ((I + J + W : ℕ) : ℚ) =
      (s : ℚ) * (I : ℚ) + (s : ℚ) * (J : ℚ) + (s : ℚ) * (W : ℚ) := by
    push_cast
    ring
  have hsI_q : (s : ℚ) ≤ (I : ℚ) := Nat.cast_le.mpr hsleI
  have hs2_le : (s : ℚ) ^ 2 ≤ C ^ 2 := by
    have h := mul_le_mul hsleC hsleC (Nat.cast_nonneg s) hCpos.le
    calc (s : ℚ) ^ 2 = (s : ℚ) * (s : ℚ) := by ring
      _ ≤ C * C := h
      _ = C ^ 2 := by ring
  rw [hhiD_q]
  rw [hIJW_cast] at hD1_hi
  have hdiff : ((s : ℚ) + 8) * (I : ℚ) + (s : ℚ) * (J : ℚ) - ((s : ℚ) + 8) * (s : ℚ) -
      ((s : ℚ) * (I : ℚ) + (s : ℚ) * (J : ℚ) - (s : ℚ) ^ 2) =
      8 * ((I : ℚ) - (s : ℚ)) := by ring
  linarith

theorem word_table_cover
    {rows : List (ℕ × ℕ)} {X0 Y0 T Y1 N I J lo hi : ℕ}
    (hhead : rows.head? = some (X0, Y0))
    (hlast : rows.getLast? = some (T, Y1))
    (hreal : ∀ p ∈ rows, ∀ U V0 : ℕ,
      1 < U * U + 3 * V0 * V0 → Nat.Coprime (U * U + 3 * V0 * V0) 6 →
      ∀ i ≤ I, ∀ j ≤ J,
        HasCount ((U * U + 3 * V0 * V0) * p.1 + 8 * p.2 +
          16 * ((U * U + 3 * V0 * V0 + 8) * i + (U * U + 3 * V0 * V0) * j)))
    (hTodd : Odd T)
    (hTge : 9 ^ 7 * N ≤ T)
    (hYle : Y1 ≤ Y0)
    (hTleX0 : T ≤ X0)
    (hlo : 620000 ≤ lo)
    (hhiN : 2 * hi ≤ 7 * N)
    (hhiI : hi ≤ I)
    (hhiJ : hi + 8 ≤ J)
    (hSpos : 825 * hi < 398 * (I + J + (X0 - T) / 16))
    (hquart : (1850 * T) ^ 4 ≤ (398 * (I + J + (X0 - T) / 16) - 825 * hi) ^ 4 * lo ^ 3)
    (hadj : AdjAll (StepCond I J lo hi) rows) :
    ∀ t : ℕ, Odd t → lo * T + 8 * Y1 ≤ t → t ≤ hi * T + 8 * Y1 → HasCount t := by
  intro t htodd htlo hthi
  let W := (X0 - T) / 16
  let S := 398 * (I + J + W) - 825 * hi
  have hTpos_nat : 0 < T := hTodd.pos
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hTpos_nat
  let C : ℚ := ((t : ℚ) - 8 * (Y1 : ℚ)) / (T : ℚ)
  have hloC : (lo : ℚ) ≤ C := by
    dsimp [C]
    rw [le_div_iff₀ hTpos]
    have hq : ((lo * T + 8 * Y1 : ℕ) : ℚ) ≤ (t : ℚ) := Nat.cast_le.mpr htlo
    push_cast at hq
    linarith
  have hChi : C ≤ (hi : ℚ) := by
    dsimp [C]
    rw [div_le_iff₀ hTpos]
    have hq : (t : ℚ) ≤ ((hi * T + 8 * Y1 : ℕ) : ℚ) := Nat.cast_le.mpr hthi
    push_cast at hq
    linarith
  have hC620 : (620000 : ℚ) ≤ C := by
    have : (620000 : ℚ) ≤ (lo : ℚ) := by exact_mod_cast hlo
    linarith
  have hCpos : (0 : ℚ) < C := by linarith
  have hCT : C * (T : ℚ) = (t : ℚ) - 8 * (Y1 : ℚ) := div_mul_cancel₀ _ hTpos.ne'
  have h17C : 170000 * C ≤ (T : ℚ) := by
    have h1 : 2 * C ≤ 7 * (N : ℚ) := by
      have : (2 * hi : ℚ) ≤ (7 * N : ℚ) := by exact_mod_cast hhiN
      linarith
    have h2 : (9 ^ 7 : ℚ) * (N : ℚ) ≤ (T : ℚ) := by exact_mod_cast hTge
    have h3 : 2 * (9 ^ 7 : ℚ) * C ≤ 7 * (T : ℚ) := by
      have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℚ) ≤ 9 ^ 7)
      have hb := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℚ) ≤ 7)
      linarith
    linarith
  let X : ℚ := C - 17 * C ^ 2 / (T : ℚ)
  have hXleC : X ≤ C := by
    dsimp [X]
    have hnn : (0 : ℚ) ≤ 17 * C ^ 2 / (T : ℚ) := by positivity
    linarith
  have hXge : (9999 : ℚ) / 10000 * C ≤ X := by
    dsimp [X]
    have h1 : 17 * C ^ 2 / (T : ℚ) ≤ C / 10000 := by
      rw [div_le_div_iff₀ hTpos (by norm_num : (0 : ℚ) < 10000)]
      have hmul := mul_le_mul_of_nonneg_right h17C hCpos.le
      linarith
    linarith
  have hX610 : (610000 : ℚ) ≤ X := by linarith
  let h : ℕ := ((t + 8 * Y1) * T ^ 3) % 16
  have hhlt : h < 16 := Nat.mod_lt _ (by decide)
  have hhodd : Odd h := by
    rw [Nat.odd_iff] at htodd hTodd ⊢
    dsimp [h]
    have h2 : (((t + 8 * Y1) * T ^ 3) % 16) % 2 = ((t + 8 * Y1) * T ^ 3) % 2 := by omega
    rw [h2, Nat.mul_mod, Nat.add_mod, htodd, show (8 * Y1) % 2 = 0 by omega,
      Nat.pow_mod, hTodd]
  have hT4 : (T ^ 4) % 16 = 1 := odd_pow4_mod16 hTodd
  have hcong_h : (h * T + 8 * Y1) % 16 = t % 16 := by
    dsimp [h]
    have h1 : (((t + 8 * Y1) * T ^ 3) % 16 * T + 8 * Y1) % 16 =
        ((t + 8 * Y1) * T ^ 4 + 8 * Y1) % 16 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1
      ring
    rw [h1, Nat.add_mod, Nat.mul_mod, hT4, mul_one, Nat.mod_mod, ← Nat.add_mod]
    have h16 : t + 8 * Y1 + 8 * Y1 = t + 16 * Y1 := by ring
    rw [h16, Nat.add_mul_mod_self_left]
  obtain ⟨U, V0, hs1, hcop6, hsmod, hsleX, hs4⟩ := norm_approx hX610 hhodd hhlt
  let s : ℕ := U * U + 3 * V0 * V0
  change 1 < s at hs1
  change Nat.Coprime s 6 at hcop6
  change s % 16 = h at hsmod
  change (s : ℚ) ≤ X at hsleX
  change (X - (s : ℚ)) ^ 4 ≤ (74 : ℚ) ^ 4 * X at hs4
  have hs_odd : Odd s := by
    rw [Nat.odd_iff] at hhodd ⊢
    omega
  have hsleC : (s : ℚ) ≤ C := hsleX.trans hXleC
  have hslehi : s ≤ hi := by
    have : (s : ℚ) ≤ (hi : ℚ) := hsleC.trans hChi
    exact_mod_cast this
  have hsleI : s ≤ I := hslehi.trans hhiI
  let r : ℕ := s + 8
  have hrleJ : r ≤ J := by dsimp [r]; omega
  have hcop_rs : Nat.Coprime r s := coprime_add_eight_of_odd hs_odd
  have hXs_le : X - (s : ℚ) ≤ (49 : ℚ) / 10000 * C := by
    have hpow4 : (X - (s : ℚ)) ^ 4 ≤ ((49 : ℚ) / 10000 * C) ^ 4 := by
      have hC3 : (620000 : ℚ) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ (by norm_num) hC620 3
      have hconst : (74 : ℚ) ^ 4 ≤ ((49 : ℚ) / 10000) ^ 4 * (620000 : ℚ) ^ 3 := by norm_num
      have hmul3 := mul_le_mul_of_nonneg_left hC3 (by positivity : (0 : ℚ) ≤ ((49 : ℚ) / 10000) ^ 4)
      have hconstC : (74 : ℚ) ^ 4 ≤ ((49 : ℚ) / 10000) ^ 4 * C ^ 3 := hconst.trans hmul3
      calc (X - (s : ℚ)) ^ 4
          ≤ (74 : ℚ) ^ 4 * X := hs4
        _ ≤ (74 : ℚ) ^ 4 * C := mul_le_mul_of_nonneg_left hXleC (by norm_num)
        _ ≤ (((49 : ℚ) / 10000) ^ 4 * C ^ 3) * C := mul_le_mul_of_nonneg_right hconstC hCpos.le
        _ = ((49 : ℚ) / 10000 * C) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
  have hs_geC : (199 : ℚ) / 200 * C ≤ (s : ℚ) := by linarith
  have hs_gelo : 199 * lo ≤ 200 * s := by
    have hq : (199 : ℚ) * (lo : ℚ) ≤ 200 * (s : ℚ) := by linarith
    exact_mod_cast hq
  have hmod1_all : ∀ p ∈ rows, p.1 % 16 = T % 16 :=
    adjAll_const_last (f := fun p : ℕ × ℕ => p.1 % 16) hlast
      (adjAll_mono (fun _ _ h => h.1) hadj)
  have hmod2_all : ∀ p ∈ rows, p.2 % 16 = Y1 % 16 :=
    adjAll_const_last (f := fun p : ℕ × ℕ => p.2 % 16) hlast
      (adjAll_mono (fun _ _ h => h.2.1) hadj)
  have hX0_mem : (X0, Y0) ∈ rows := List.mem_of_head? hhead
  have hX0mod : X0 % 16 = T % 16 := hmod1_all (X0, Y0) hX0_mem
  have hW_eq : 16 * W = X0 - T := by
    dsimp [W]
    omega
  let D : ℕ × ℕ → ℤ := fun p => ((t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ)) / 16
  have hD_exact : ∀ p ∈ rows, 16 * D p = (t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ) := by
    intro p hp
    have hp1 : p.1 % 16 = T % 16 := hmod1_all p hp
    have hp2 : p.2 % 16 = Y1 % 16 := hmod2_all p hp
    have hcong : (s * p.1 + 8 * p.2) % 16 = t % 16 := by
      have hsp : (s * p.1) % 16 = (h * T) % 16 := by
        rw [Nat.mul_mod, hsmod, hp1, Nat.mul_mod h T, Nat.mod_eq_of_lt hhlt]
      have h8p : (8 * p.2) % 16 = (8 * Y1) % 16 := by
        rw [Nat.mul_mod, hp2, Nat.mul_mod 8 Y1]
      have h1 : (s * p.1 + 8 * p.2) % 16 = (h * T + 8 * Y1) % 16 := by omega
      exact h1.trans hcong_h
    have hdvd : (16 : ℤ) ∣ ((t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ)) := by omega
    exact Int.mul_ediv_cancel' hdvd
  have hT_mem : (T, Y1) ∈ rows := List.mem_of_getLast? hlast
  have hD1_q : (D (T, Y1) : ℚ) = (C - (s : ℚ)) * (T : ℚ) / 16 := by
    have h16 : (16 : ℚ) * (D (T, Y1) : ℚ) = (t : ℚ) - (s : ℚ) * (T : ℚ) - 8 * (Y1 : ℚ) := by
      exact_mod_cast hD_exact (T, Y1) hT_mem
    linarith
  have hD1_lo : ((r * s : ℕ) : ℤ) ≤ D (T, Y1) := by
    have hq : ((r * s : ℕ) : ℚ) ≤ (D (T, Y1) : ℚ) := by
      have h1 : (17 : ℚ) * C ^ 2 ≤ (C - (s : ℚ)) * (T : ℚ) := by
        have hcs : 17 * C ^ 2 / (T : ℚ) ≤ C - (s : ℚ) := by dsimp [X] at hsleX; linarith
        have hmul := mul_le_mul_of_nonneg_right hcs hTpos.le
        rwa [div_mul_cancel₀ _ hTpos.ne'] at hmul
      have h2 : 16 * ((r * s : ℕ) : ℚ) ≤ 17 * C ^ 2 := by
        have hrq : ((r * s : ℕ) : ℚ) = ((s : ℚ) + 8) * (s : ℚ) := by dsimp [r]; push_cast; ring
        have hs2 : (s : ℚ) * (s : ℚ) ≤ C * C :=
          mul_le_mul hsleC hsleC (Nat.cast_nonneg s) hCpos.le
        have h128 : 128 * (s : ℚ) ≤ C * C := by
          have := mul_le_mul (by linarith : (128 : ℚ) ≤ C) hsleC (Nat.cast_nonneg s) hCpos.le
          linarith
        have hsq : C * C = C ^ 2 := by ring
        rw [hrq]
        linarith
      linarith
    exact_mod_cast hq
  have hD1_hi : (D (T, Y1) : ℚ) + C ^ 2 ≤ (s : ℚ) * ((I + J + W : ℕ) : ℚ) := by
    have hD1_split : (D (T, Y1) : ℚ) = 17 / 16 * C ^ 2 + (X - (s : ℚ)) * (T : ℚ) / 16 := by
      rw [hD1_q]
      have hCX : (C - X) * (T : ℚ) = 17 * C ^ 2 := by
        dsimp [X]
        field_simp [hTpos.ne']
        ring
      have hdecomp : (C - (s : ℚ)) * (T : ℚ) = (C - X) * (T : ℚ) + (X - (s : ℚ)) * (T : ℚ) := by
        ring
      rw [hdecomp, hCX]
      ring
    have hS_cast : (S : ℚ) = 398 * ((I + J + W : ℕ) : ℚ) - 825 * (hi : ℚ) := by
      dsimp [S]
      rw [Nat.cast_sub hSpos.le]
      push_cast
      ring
    have h25_le : 25 * (X - (s : ℚ)) * (T : ℚ) ≤ C * (S : ℚ) := by
      have hpow4 : (25 * (X - (s : ℚ)) * (T : ℚ)) ^ 4 ≤ (C * (S : ℚ)) ^ 4 := by
        have hq_quart : ((1850 : ℚ) * (T : ℚ)) ^ 4 ≤ (S : ℚ) ^ 4 * (lo : ℚ) ^ 3 := by
          have hq : (((1850 * T) ^ 4 : ℕ) : ℚ) ≤ ((S ^ 4 * lo ^ 3 : ℕ) : ℚ) :=
            Nat.cast_le.mpr hquart
          push_cast at hq
          exact hq
        have hlo3 : (lo : ℚ) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg lo) hloC 3
        calc (25 * (X - (s : ℚ)) * (T : ℚ)) ^ 4
            = (25 * (T : ℚ)) ^ 4 * (X - (s : ℚ)) ^ 4 := by ring
          _ ≤ (25 * (T : ℚ)) ^ 4 * ((74 : ℚ) ^ 4 * X) :=
              mul_le_mul_of_nonneg_left hs4 (by positivity)
          _ = ((1850 : ℚ) * (T : ℚ)) ^ 4 * X := by ring
          _ ≤ ((1850 : ℚ) * (T : ℚ)) ^ 4 * C :=
              mul_le_mul_of_nonneg_left hXleC (by positivity)
          _ ≤ ((S : ℚ) ^ 4 * (lo : ℚ) ^ 3) * C :=
              mul_le_mul_of_nonneg_right hq_quart hCpos.le
          _ ≤ ((S : ℚ) ^ 4 * C ^ 3) * C := by
              have h1 := mul_le_mul_of_nonneg_left hlo3 (by positivity : (0 : ℚ) ≤ (S : ℚ) ^ 4)
              exact mul_le_mul_of_nonneg_right h1 hCpos.le
          _ = (C * (S : ℚ)) ^ 4 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
    have hCS : C * (S : ℚ) ≤ C * (398 * ((I + J + W : ℕ) : ℚ) - 825 * C) := by
      rw [hS_cast]
      exact mul_le_mul_of_nonneg_left (by linarith) hCpos.le
    have hs_IJW : (199 : ℚ) / 200 * C * ((I + J + W : ℕ) : ℚ) ≤
        (s : ℚ) * ((I + J + W : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right hs_geC (Nat.cast_nonneg _)
    linarith
  let loD : ℤ := ((r * s : ℕ) : ℤ)
  let hiD : ℤ := ((r * I + s * J : ℕ) : ℤ) - ((r * s : ℕ) : ℤ)
  have hD0_hi : D (X0, Y0) ≤ hiD := by
    have hdiff : 16 * (D (T, Y1) - D (X0, Y0)) =
        (s : ℤ) * ((X0 : ℤ) - (T : ℤ)) + 8 * ((Y0 : ℤ) - (Y1 : ℤ)) := by
      have h1 := hD_exact (T, Y1) hT_mem
      have h2 := hD_exact (X0, Y0) hX0_mem
      linarith
    have hX0T : (X0 : ℤ) - (T : ℤ) = 16 * (W : ℤ) := by omega
    rw [hX0T] at hdiff
    have hD0_le_q : (D (X0, Y0) : ℚ) ≤ (D (T, Y1) : ℚ) - (s : ℚ) * (W : ℚ) := by
      have h1 : D (X0, Y0) ≤ D (T, Y1) - (s : ℤ) * (W : ℤ) := by
        have hY_z : (Y1 : ℤ) ≤ (Y0 : ℤ) := Int.ofNat_le.mpr hYle
        linarith
      exact_mod_cast h1
    have hD0_q : (D (X0, Y0) : ℚ) ≤ (hiD : ℚ) := by
      have h1 := first_row_residual_upper hCpos hsleC hsleI hD0_le_q hD1_hi
      simpa only [hiD, r, Int.cast_sub, Int.cast_natCast] using h1
    exact Int.cast_le.mp hD0_q
  have hstep_ivp : AdjAll (fun p q => D q - D p ≤ hiD - loD) rows :=
    adjAll_mono (fun _ _ hstep => step_residual_diff hsleI hslehi hs_gelo hstep) hadj
  obtain ⟨p, hp_mem, hplo, hphi⟩ := adjAll_ivp hhead hlast hD0_hi hD1_lo hstep_ivp
  have hDp_nn : (0 : ℤ) ≤ D p := le_trans (Int.natCast_nonneg (r * s)) hplo
  let v : ℕ := (D p).toNat
  have hv_eq : (v : ℤ) = D p := Int.toNat_of_nonneg hDp_nn
  have hv_lo : r * s ≤ v := by omega
  have hv_hi : v + r * s ≤ r * I + s * J := by
    dsimp [hiD] at hphi
    omega
  obtain ⟨i, j, hiI, hjJ, hij⟩ :=
    rect_cover_closed (by dsimp [r]; omega) (by omega) hcop_rs hsleI hrleJ hv_lo hv_hi
  have ht_eq : t = s * p.1 + 8 * p.2 + 16 * ((s + 8) * i + s * j) := by
    have hex := hD_exact p hp_mem
    have h16v : 16 * (v : ℤ) = (t : ℤ) - (s : ℤ) * (p.1 : ℤ) - 8 * (p.2 : ℤ) := by
      rw [hv_eq]
      exact hex
    have hij_z : (((s + 8) * i + s * j : ℕ) : ℤ) = (v : ℤ) := by
      dsimp [r] at hij
      exact_mod_cast hij
    have ht_z : (t : ℤ) = ((s * p.1 + 8 * p.2 + 16 * ((s + 8) * i + s * j) : ℕ) : ℤ) := by
      push_cast at hij_z ⊢
      linarith
    exact_mod_cast ht_z
  rw [ht_eq]
  exact hreal p hp_mem U V0 hs1 hcop6 i hiI j hjJ

theorem word_table_cover_int
    {rows : List (ℕ × ℕ)} {X0 Y0 T Y1 N I J lo hi : ℕ}
    (hhead : rows.head? = some (X0, Y0))
    (hlast : rows.getLast? = some (T, Y1))
    (hreal : ∀ p ∈ rows, ∀ U V0 : ℕ,
      1 < U * U + 3 * V0 * V0 → Nat.Coprime (U * U + 3 * V0 * V0) 6 →
      ∀ i ≤ I, ∀ j ≤ J,
        HasCount ((U * U + 3 * V0 * V0) * p.1 + 8 * p.2 +
          16 * ((U * U + 3 * V0 * V0 + 8) * i + (U * U + 3 * V0 * V0) * j)))
    (hTodd : Odd T)
    (hTge : 9 ^ 7 * N ≤ T)
    (hYle : Y1 ≤ Y0)
    (hTleX0 : T ≤ X0)
    (hlo : 620000 ≤ lo)
    (hhiN : 2 * hi ≤ 7 * N)
    (hhiI : hi ≤ I)
    (hhiJ : hi + 8 ≤ J)
    (hSpos : 825 * hi < 398 * (I + J + (X0 - T) / 16))
    (hquart : (1850 * T) ^ 4 ≤ (398 * (I + J + (X0 - T) / 16) - 825 * hi) ^ 4 * lo ^ 3)
    (hadj : AdjAll (StepCondInt I J lo hi) rows) :
    ∀ t : ℕ, Odd t → lo * T + 8 * Y1 ≤ t → t ≤ hi * T + 8 * Y1 → HasCount t :=
  word_table_cover hhead hlast hreal hTodd hTge hYle hTleX0 hlo hhiN hhiI hhiJ hSpos hquart
    (adjAll_mono (fun _ _ h => stepCond_of_stepCondInt (by omega) h) hadj)

-- Section 8.4: Infinite Tail Theorem (L >= 11)

private def U3 (L : ℕ) : ℕ :=
  3 * (4880000 * 9 ^ L) + 20177 * 11 ^ (L + 1)

private theorem U3_step (L : ℕ) : U3 (L + 1) ≤ 11 * U3 L := by
  dsimp [U3]
  have h9 : 9 ^ (L + 1) = 9 * 9 ^ L := by ring
  have h11 : 11 ^ (L + 1 + 1) = 11 * 11 ^ (L + 1) := by ring
  rw [h9, h11]
  have hpow : 9 * 9 ^ L ≤ 11 * 9 ^ L := Nat.mul_le_mul_right (9 ^ L) (by decide)
  omega

private theorem nine_pow_ge11 {L : ℕ} (hL : 11 ≤ L) : 9 ^ 11 ≤ 9 ^ L :=
  Nat.pow_le_pow_right (by decide) hL

private theorem eight_dvd_nine_pow_sub_one (L : ℕ) : 8 * ((9 ^ L - 1) / 8) + 1 = 9 ^ L := by
  have hdvd : 8 ∣ (9 ^ L - 1) := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by decide)
      obtain ⟨q, hq⟩ := ih
      refine ⟨9 * q + 1, ?_⟩
      have hstep : 9 ^ (k + 1) = 9 * 9 ^ k := by ring
      omega
  have h1 : 1 ≤ 9 ^ L := Nat.one_le_pow L 9 (by decide)
  have hmul : 8 * ((9 ^ L - 1) / 8) = 9 ^ L - 1 := Nat.mul_div_cancel' hdvd
  omega

private theorem tail_quart1 (L : ℕ) (hL : 11 ≤ L) :
    (1850000 * U3 L) ^ 4 * 33 ^ 3 ≤ 8866806 ^ 4 * (9 ^ L) ^ 7 := by
  induction L, hL using Nat.le_induction with
  | base =>
    dsimp [U3]
    norm_num
  | succ k hk ih =>
    have hU : U3 (k + 1) ≤ 11 * U3 k := U3_step k
    have h1 : (1850000 * U3 (k + 1)) ^ 4 * 33 ^ 3 ≤
        11 ^ 4 * ((1850000 * U3 k) ^ 4 * 33 ^ 3) := by
      have hmul : 1850000 * U3 (k + 1) ≤ 11 * (1850000 * U3 k) := by omega
      have hpow := Nat.pow_le_pow_left hmul 4
      calc (1850000 * U3 (k + 1)) ^ 4 * 33 ^ 3
          ≤ (11 * (1850000 * U3 k)) ^ 4 * 33 ^ 3 := Nat.mul_le_mul_right _ hpow
        _ = 11 ^ 4 * ((1850000 * U3 k) ^ 4 * 33 ^ 3) := by ring
    have h2 : 11 ^ 4 * (8866806 ^ 4 * (9 ^ k) ^ 7) ≤ 8866806 ^ 4 * (9 ^ (k + 1)) ^ 7 := by
      have h11_9 : 11 ^ 4 ≤ 9 ^ 7 := by decide
      calc 11 ^ 4 * (8866806 ^ 4 * (9 ^ k) ^ 7)
          ≤ 9 ^ 7 * (8866806 ^ 4 * (9 ^ k) ^ 7) := Nat.mul_le_mul_right _ h11_9
        _ = 8866806 ^ 4 * (9 ^ (k + 1)) ^ 7 := by ring
    exact h1.trans ((Nat.mul_le_mul_left (11 ^ 4) ih).trans h2)

private theorem tail_quart2 (L : ℕ) (hL : 11 ≤ L) :
    (1850000 * U3 L) ^ 4 ≤ 2679306 ^ 4 * (9 ^ L) ^ 7 := by
  induction L, hL using Nat.le_induction with
  | base =>
    dsimp [U3]
    norm_num
  | succ k hk ih =>
    have hU : U3 (k + 1) ≤ 11 * U3 k := U3_step k
    have h1 : (1850000 * U3 (k + 1)) ^ 4 ≤ 11 ^ 4 * (1850000 * U3 k) ^ 4 := by
      have hmul : 1850000 * U3 (k + 1) ≤ 11 * (1850000 * U3 k) := by omega
      calc (1850000 * U3 (k + 1)) ^ 4
          ≤ (11 * (1850000 * U3 k)) ^ 4 := Nat.pow_le_pow_left hmul 4
        _ = 11 ^ 4 * (1850000 * U3 k) ^ 4 := by ring
    have h2 : 11 ^ 4 * (2679306 ^ 4 * (9 ^ k) ^ 7) ≤ 2679306 ^ 4 * (9 ^ (k + 1)) ^ 7 := by
      have h11_9 : 11 ^ 4 ≤ 9 ^ 7 := by decide
      calc 11 ^ 4 * (2679306 ^ 4 * (9 ^ k) ^ 7)
          ≤ 9 ^ 7 * (2679306 ^ 4 * (9 ^ k) ^ 7) := Nat.mul_le_mul_right _ h11_9
        _ = 2679306 ^ 4 * (9 ^ (k + 1)) ^ 7 := by ring
    exact h1.trans ((Nat.mul_le_mul_left (11 ^ 4) ih).trans h2)

theorem tail_layer_cover
    {T_L Y_L : ℕ → ℕ} {L : ℕ} (hL : 11 ≤ L)
    (hodd : Odd (T_L L))
    (hTge : 9 ^ 7 * 9 ^ L ≤ T_L L)
    (hTle : 3 * T_L L ≤ 3 * (4880000 * 9 ^ L) + 20177 * 11 ^ (L + 1))
    (hreal : ∀ U V0 : ℕ,
      1 < U * U + 3 * V0 * V0 → Nat.Coprime (U * U + 3 * V0 * V0) 6 →
      ∀ i ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L,
      ∀ j ≤ 3 * ((9 ^ L - 1) / 8) + 5 * 9 ^ L,
        HasCount ((U * U + 3 * V0 * V0) * T_L L + 8 * Y_L L +
          16 * ((U * U + 3 * V0 * V0 + 8) * i + (U * U + 3 * V0 * V0) * j))) :
    ∀ t : ℕ, Odd t →
      (9 ^ L / 32) * T_L L + 8 * Y_L L ≤ t →
      t ≤ (7 * 9 ^ L / 2) * T_L L + 8 * Y_L L →
      HasCount t := by
  intro t htodd htlo hthi
  let N := 9 ^ L
  let P := (N - 1) / 8
  let I := 9 * P + 3 * N
  let J := 3 * P + 5 * N
  have hN11 : 9 ^ 11 ≤ N := nine_pow_ge11 hL
  have h8P : 8 * P + 1 = N := eight_dvd_nine_pow_sub_one L
  have hIJ : 9499 * N ≤ 1000 * (I + J) := by
    have h2 : 2 * (I + J) = 19 * N - 3 := by dsimp [I, J]; omega
    omega
  have hreal_list : ∀ p ∈ [(T_L L, Y_L L)], ∀ U V0 : ℕ,
      1 < U * U + 3 * V0 * V0 → Nat.Coprime (U * U + 3 * V0 * V0) 6 →
      ∀ i ≤ I, ∀ j ≤ J,
        HasCount ((U * U + 3 * V0 * V0) * p.1 + 8 * p.2 +
          16 * ((U * U + 3 * V0 * V0 + 8) * i + (U * U + 3 * V0 * V0) * j)) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact hreal
  have hW0 : (T_L L - T_L L) / 16 = 0 := by simp
  by_cases hmid : t ≤ N * T_L L + 8 * Y_L L
  · have hS1_lb : 2955602 * N ≤ 1000 * (398 * (I + J + 0) - 825 * N) := by omega
    have hS1_pos : 825 * N < 398 * (I + J + (T_L L - T_L L) / 16) := by
      rw [hW0]
      omega
    have hq1 : (1850 * T_L L) ^ 4 ≤
        (398 * (I + J + (T_L L - T_L L) / 16) - 825 * N) ^ 4 * (N / 32) ^ 3 := by
      rw [hW0]
      let S1 := 398 * (I + J + 0) - 825 * N
      have h33 : N ≤ 33 * (N / 32) := by omega
      have hU3 : 3 * T_L L ≤ U3 L := hTle
      have hbase := tail_quart1 L hL
      have hscale : (1850 * T_L L) ^ 4 * (3 ^ 4 * 1000 ^ 4 * 33 ^ 3) ≤
          (S1 ^ 4 * (N / 32) ^ 3) * (3 ^ 4 * 1000 ^ 4 * 33 ^ 3) := by
        have hl : (1850 * T_L L) ^ 4 * (3 ^ 4 * 1000 ^ 4 * 33 ^ 3) ≤
            (1850000 * U3 L) ^ 4 * 33 ^ 3 := by
          have hm : 1850000 * (3 * T_L L) ≤ 1850000 * U3 L := Nat.mul_le_mul_left _ hU3
          have hp := Nat.pow_le_pow_left hm 4
          calc (1850 * T_L L) ^ 4 * (3 ^ 4 * 1000 ^ 4 * 33 ^ 3)
              = (1850000 * (3 * T_L L)) ^ 4 * 33 ^ 3 := by ring
            _ ≤ (1850000 * U3 L) ^ 4 * 33 ^ 3 := Nat.mul_le_mul_right _ hp
        have hr : 8866806 ^ 4 * N ^ 7 ≤
            (S1 ^ 4 * (N / 32) ^ 3) * (3 ^ 4 * 1000 ^ 4 * 33 ^ 3) := by
          have hs_mul : 8866806 * N ≤ 3 * (1000 * S1) := by dsimp [S1]; omega
          have hp4 : (8866806 * N) ^ 4 ≤ (3 * (1000 * S1)) ^ 4 := Nat.pow_le_pow_left hs_mul 4
          have hp3 : N ^ 3 ≤ (33 * (N / 32)) ^ 3 := Nat.pow_le_pow_left h33 3
          calc 8866806 ^ 4 * N ^ 7
              = (8866806 * N) ^ 4 * N ^ 3 := by ring
            _ ≤ (3 * (1000 * S1)) ^ 4 * (33 * (N / 32)) ^ 3 := Nat.mul_le_mul hp4 hp3
            _ = (S1 ^ 4 * (N / 32) ^ 3) * (3 ^ 4 * 1000 ^ 4 * 33 ^ 3) := by ring
        exact hl.trans (hbase.trans hr)
      exact Nat.le_of_mul_le_mul_right hscale (by positivity)
    exact word_table_cover
      (rows := [(T_L L, Y_L L)]) (X0 := T_L L) (Y0 := Y_L L) (T := T_L L) (Y1 := Y_L L)
      (N := N) (I := I) (J := J) (lo := N / 32) (hi := N)
      rfl rfl hreal_list hodd hTge le_rfl le_rfl
      (by omega) (by omega) (by dsimp [I]; omega) (by dsimp [J]; omega)
      hS1_pos hq1 trivial t htodd htlo hmid
  · have hmid_lo : N * T_L L + 8 * Y_L L ≤ t := by omega
    let hi2 := 7 * N / 2
    have h2hi2 : 2 * hi2 ≤ 7 * N := Nat.mul_div_le (7 * N) 2
    have hS2_lb : 893102 * N ≤ 1000 * (398 * (I + J + 0) - 825 * hi2) := by omega
    have hS2_pos : 825 * hi2 < 398 * (I + J + (T_L L - T_L L) / 16) := by
      rw [hW0]
      omega
    have hq2 : (1850 * T_L L) ^ 4 ≤
        (398 * (I + J + (T_L L - T_L L) / 16) - 825 * hi2) ^ 4 * N ^ 3 := by
      rw [hW0]
      let S2 := 398 * (I + J + 0) - 825 * hi2
      have hU3 : 3 * T_L L ≤ U3 L := hTle
      have hbase := tail_quart2 L hL
      have hscale : (1850 * T_L L) ^ 4 * (3 ^ 4 * 1000 ^ 4) ≤
          (S2 ^ 4 * N ^ 3) * (3 ^ 4 * 1000 ^ 4) := by
        have hl : (1850 * T_L L) ^ 4 * (3 ^ 4 * 1000 ^ 4) ≤ (1850000 * U3 L) ^ 4 := by
          have hm : 1850000 * (3 * T_L L) ≤ 1850000 * U3 L := Nat.mul_le_mul_left _ hU3
          calc (1850 * T_L L) ^ 4 * (3 ^ 4 * 1000 ^ 4)
              = (1850000 * (3 * T_L L)) ^ 4 := by ring
            _ ≤ (1850000 * U3 L) ^ 4 := Nat.pow_le_pow_left hm 4
        have hr : 2679306 ^ 4 * N ^ 7 ≤ (S2 ^ 4 * N ^ 3) * (3 ^ 4 * 1000 ^ 4) := by
          have hs_mul : 2679306 * N ≤ 3 * (1000 * S2) := by dsimp [S2]; omega
          have hp4 : (2679306 * N) ^ 4 ≤ (3 * (1000 * S2)) ^ 4 := Nat.pow_le_pow_left hs_mul 4
          calc 2679306 ^ 4 * N ^ 7
              = (2679306 * N) ^ 4 * N ^ 3 := by ring
            _ ≤ (3 * (1000 * S2)) ^ 4 * N ^ 3 := Nat.mul_le_mul_right _ hp4
            _ = (S2 ^ 4 * N ^ 3) * (3 ^ 4 * 1000 ^ 4) := by ring
        exact hl.trans (hbase.trans hr)
      exact Nat.le_of_mul_le_mul_right hscale (by positivity)
    have hhi2_I : hi2 ≤ I := by dsimp [hi2, I]; omega
    have hhi2_J : hi2 + 8 ≤ J := by dsimp [hi2, J]; omega
    exact word_table_cover
      (rows := [(T_L L, Y_L L)]) (X0 := T_L L) (Y0 := Y_L L) (T := T_L L) (Y1 := Y_L L)
      (N := N) (I := I) (J := J) (lo := N) (hi := hi2)
      rfl rfl hreal_list hodd hTge le_rfl le_rfl
      (by omega) h2hi2 hhi2_I hhi2_J
      hS2_pos hq2 trivial t htodd hmid_lo hthi

theorem infinite_tail_cover
    {T_L Y_L : ℕ → ℕ}
    (hodd : ∀ L : ℕ, 11 ≤ L → Odd (T_L L))
    (hTge : ∀ L : ℕ, 11 ≤ L → 9 ^ 7 * 9 ^ L ≤ T_L L)
    (hYle : ∀ L : ℕ, 11 ≤ L → Y_L L ≤ T_L L)
    (hTlb : ∀ L : ℕ, 11 ≤ L →
      3 * (4700000 * 9 ^ L) + 20177 * 11 ^ (L + 1) ≤ 3 * T_L L)
    (hTub : ∀ L : ℕ, 11 ≤ L →
      3 * T_L L ≤ 3 * (4880000 * 9 ^ L) + 20177 * 11 ^ (L + 1))
    (hreal : ∀ L : ℕ, 11 ≤ L → ∀ U V0 : ℕ,
      1 < U * U + 3 * V0 * V0 → Nat.Coprime (U * U + 3 * V0 * V0) 6 →
      ∀ i ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L,
      ∀ j ≤ 3 * ((9 ^ L - 1) / 8) + 5 * 9 ^ L,
        HasCount ((U * U + 3 * V0 * V0) * T_L L + 8 * Y_L L +
          16 * ((U * U + 3 * V0 * V0 + 8) * i + (U * U + 3 * V0 * V0) * j))) :
    ∀ t : ℕ, Odd t → 170877318093435562898103872 ≤ t → HasCount t := by
  let loE : ℕ → ℕ := fun L => (9 ^ L / 32) * T_L L + 8 * Y_L L
  let hiE : ℕ → ℕ := fun L => (7 * 9 ^ L / 2) * T_L L + 8 * Y_L L
  have hTstep : ∀ L : ℕ, 11 ≤ L → T_L (L + 1) ≤ 11 * T_L L := by
    intro L hL
    have hub := hTub (L + 1) (by omega)
    have hlb := hTlb L hL
    have h9 : 9 ^ (L + 1) = 9 * 9 ^ L := by ring
    have h11 : 11 ^ (L + 1 + 1) = 11 * 11 ^ (L + 1) := by ring
    rw [h9, h11] at hub
    omega
  have hoverlap : ∀ L : ℕ, 11 ≤ L → loE (L + 1) ≤ hiE L := by
    intro L hL
    let N := 9 ^ L
    have hN11 : 9 ^ 11 ≤ N := nine_pow_ge11 hL
    have hNodd : Odd N := (by decide : Odd 9).pow
    have h9 : 9 ^ (L + 1) = 9 * N := by dsimp [N]; ring
    have hT11 : T_L (L + 1) ≤ 11 * T_L L := hTstep L hL
    have hY1 : Y_L (L + 1) ≤ T_L (L + 1) := hYle (L + 1) (by omega)
    have h32lo : 32 * loE (L + 1) ≤ (99 * N + 2816) * T_L L := by
      have hdiv : 32 * (9 * N / 32) ≤ 9 * N := Nat.mul_div_le (9 * N) 32
      have h1 : 32 * loE (L + 1) ≤ (9 * N + 256) * T_L (L + 1) := by
        dsimp [loE]
        rw [h9]
        have hmul1 : 32 * (9 * N / 32) * T_L (L + 1) ≤ (9 * N) * T_L (L + 1) :=
          Nat.mul_le_mul_right _ hdiv
        have hmul2 : 256 * Y_L (L + 1) ≤ 256 * T_L (L + 1) :=
          Nat.mul_le_mul_left 256 hY1
        calc 32 * ((9 * N / 32) * T_L (L + 1) + 8 * Y_L (L + 1))
            = 32 * (9 * N / 32) * T_L (L + 1) + 256 * Y_L (L + 1) := by ring
          _ ≤ 9 * N * T_L (L + 1) + 256 * T_L (L + 1) := Nat.add_le_add hmul1 hmul2
          _ = (9 * N + 256) * T_L (L + 1) := by ring
      have h2 : (9 * N + 256) * T_L (L + 1) ≤ (9 * N + 256) * (11 * T_L L) :=
        Nat.mul_le_mul_left _ hT11
      have h3 : (9 * N + 256) * (11 * T_L L) = (99 * N + 2816) * T_L L := by ring
      linarith
    have h32hi : (112 * N - 16) * T_L L ≤ 32 * hiE L := by
      have h7odd : (7 * N) % 2 = 1 := by
        rw [Nat.odd_iff] at hNodd
        omega
      have h2div : 2 * (7 * N / 2) = 7 * N - 1 := by omega
      have h32div : 32 * (7 * N / 2) = 112 * N - 16 := by omega
      have h1 : (112 * N - 16) * T_L L = 32 * ((7 * N / 2) * T_L L) := by
        calc (112 * N - 16) * T_L L = (32 * (7 * N / 2)) * T_L L := by rw [h32div]
          _ = 32 * ((7 * N / 2) * T_L L) := by ring
      change (112 * N - 16) * T_L L ≤ 32 * ((7 * N / 2) * T_L L + 8 * Y_L L)
      omega
    have hcoeff : 99 * N + 2816 ≤ 112 * N - 16 := by omega
    have hcomb : 32 * loE (L + 1) ≤ 32 * hiE L :=
      h32lo.trans ((Nat.mul_le_mul_right (T_L L) hcoeff).trans h32hi)
    omega
  have hlo11 : loE 11 ≤ 170877318093435562898103872 := by
    have hY11 : Y_L 11 ≤ T_L 11 := hYle 11 le_rfl
    have hT11 : 3 * T_L 11 ≤ U3 11 := hTub 11 le_rfl
    have hdiv : 32 * (9 ^ 11 / 32) ≤ 9 ^ 11 := Nat.mul_div_le (9 ^ 11) 32
    have h96 : 96 * loE 11 ≤ (9 ^ 11 + 256) * U3 11 := by
      dsimp [loE]
      have h1 := Nat.mul_le_mul hdiv hT11
      have h2 : 256 * (3 * Y_L 11) ≤ 256 * U3 11 := Nat.mul_le_mul_left 256 (by omega)
      calc 96 * ((9 ^ 11 / 32) * T_L 11 + 8 * Y_L 11)
          = (32 * (9 ^ 11 / 32)) * (3 * T_L 11) + 256 * (3 * Y_L 11) := by ring
        _ ≤ 9 ^ 11 * U3 11 + 256 * U3 11 := Nat.add_le_add h1 h2
        _ = (9 ^ 11 + 256) * U3 11 := by ring
    have hnum : (9 ^ 11 + 256) * U3 11 ≤ 96 * 170877318093435562898103872 := by
      dsimp [U3]
      norm_num
    omega
  have hprefix : ∀ L : ℕ, 11 ≤ L →
      ∀ t : ℕ, Odd t → loE 11 ≤ t → t ≤ hiE L → HasCount t := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base =>
      intro t htodd h1 h2
      exact tail_layer_cover le_rfl (hodd 11 le_rfl) (hTge 11 le_rfl)
        (hTub 11 le_rfl) (hreal 11 le_rfl) t htodd h1 h2
    | succ k hk ih =>
      intro t htodd h1 h2
      by_cases hle : t ≤ hiE k
      · exact ih t htodd h1 hle
      · have hlo_next : loE (k + 1) ≤ t := (hoverlap k hk).trans (by omega)
        exact tail_layer_cover (by omega) (hodd (k + 1) (by omega)) (hTge (k + 1) (by omega))
          (hTub (k + 1) (by omega)) (hreal (k + 1) (by omega)) t htodd hlo_next h2
  intro t htodd htge
  let M := max 11 t
  have hM11 : 11 ≤ M := le_max_left 11 t
  have hMt : t ≤ M := le_max_right 11 t
  have hpow : M < 9 ^ M := by
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h29 : 2 ^ M ≤ 9 ^ M := Nat.pow_le_pow_left (by decide) M
    omega
  have hTpos : 1 ≤ T_L M := (hodd M hM11).pos
  have hhiM : t ≤ hiE M := by
    dsimp [hiE]
    have hdiv : 9 ^ M ≤ 7 * 9 ^ M / 2 := by omega
    have hmul : 9 ^ M * 1 ≤ (7 * 9 ^ M / 2) * T_L M := Nat.mul_le_mul hdiv hTpos
    omega
  exact hprefix M hM11 t htodd (hlo11.trans htge) hhiM

end OddSpectrum.Upper.Analytic
