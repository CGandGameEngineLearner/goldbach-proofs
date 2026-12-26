import Mathlib

theorem Conjectures.Goldbach.RoughS0ZeroSwitchParityAndFareySplitCore : (by
  classical
  exact
    (∀ (X z y n : ℕ),
      2 ≤ z → z < y → y < X → n < X → X ≤ z * y ^ 2 → X ≤ y ^ 4 →
      Squarefree n → (∀ p ∈ n.primeFactors, z < p) →
      let P := n.primeFactors
      let cLow : ℕ := (P.filter (fun p => p ≤ y)).card
      let parOdd : ℝ := if Odd P.card then 1 else 0
      let W : ℝ := parOdd * (1 - (1 / 2 : ℝ) * (cLow : ℝ))
      (n.Prime → y < n → W = 1) ∧
      (Even P.card → W = 0) ∧
      (P.card = 3 → W ≤ 0) ∧
      (5 ≤ P.card → W ≤ 0) ∧
      W ≤ (if n.Prime then (1 : ℝ) else 0)) ∧
    (∀ (X z n : ℕ),
      2 ≤ z → n < X → X ≤ z ^ 3 →
      Squarefree n → (∀ p ∈ n.primeFactors, z < p) →
      n.primeFactors.card ≤ 2 ∧ (n.Prime ↔ Odd n.primeFactors.card)) ∧
    (∀ (v θ : ℝ), 3 < v → 1 / 2 + 1 / (2 * v) < θ →
      let uCap : ℝ := (1 - 1 / v) / 2
      1 / v < uCap ∧ uCap < 1 / 2 ∧ uCap < θ ∧ 1 < v * (θ - uCap)) ∧
    (∀ (X L : ℝ), 0 < X → 2 ≤ L →
      let Q : ℝ := Real.sqrt X / L ^ 3
      let Q1 : ℝ := Real.sqrt X * L
      (Q * Q1 = X / L ^ 2 ∧ Q / Q1 = 1 / L ^ 4) ∧
      (∀ (a1 a2 : ℤ) (q1 q2 : ℕ), 1 ≤ q1 → 1 ≤ q2 →
        (q1 : ℝ) ≤ Q → (q2 : ℝ) ≤ Q → (a1 : ℝ) / q1 ≠ (a2 : ℝ) / q2 →
        1 / ((q1 : ℝ) * Q1) + 1 / ((q2 : ℝ) * Q1) < |(a1 : ℝ) / q1 - (a2 : ℝ) / q2|) ∧
      (∀ (Etot Emaj Emin ε : ℝ),
        Emaj + Emin = Etot → Etot = X * L →
        |Emaj - (1 / 2 : ℝ) * X * L| ≤ ε * X * L →
        |Emin - (1 / 2 : ℝ) * X * L| ≤ ε * X * L))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X z y n hz hzy hyX hnX hXzy2 hXy4 hsq hzmin
    intro P cLow parOdd W
    have hprod : ∏ p ∈ P, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hsplit_card :
        cLow + (P.filter (fun p => ¬ p ≤ y)).card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p ≤ y)
    have hsplit_prod :
        (∏ p ∈ P.filter (fun p => p ≤ y), p) * (∏ p ∈ P.filter (fun p => ¬ p ≤ y), p) = n := by
      rw [← hprod]
      exact Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ y) id
    have hlow_lb : z ^ cLow ≤ ∏ p ∈ P.filter (fun p => p ≤ y), p := by
      calc z ^ cLow
          = ∏ _p ∈ P.filter (fun p => p ≤ y), z := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ P.filter (fun p => p ≤ y), p :=
            Finset.prod_le_prod (fun p hp => (hzmin p (Finset.mem_filter.mp hp).1).le)
    have hhigh_lb : (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card ≤
        ∏ p ∈ P.filter (fun p => ¬ p ≤ y), p := by
      calc (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card
          = ∏ _p ∈ P.filter (fun p => ¬ p ≤ y), (y + 1) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ P.filter (fun p => ¬ p ≤ y), p :=
            Finset.prod_le_prod (fun p hp => by
              have := (Finset.mem_filter.mp hp).2
              omega)
    have hmul_lb : z ^ cLow * (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card ≤ n := by
      rw [← hsplit_prod]
      exact Nat.mul_le_mul hlow_lb hhigh_lb
    have hcLow_ge_two_3 : P.card = 3 → 2 ≤ cLow := by
      intro h3
      by_contra hlt
      have hc : cLow ≤ 1 := by omega
      have hhigh : 2 ≤ (P.filter (fun p => ¬ p ≤ y)).card := by omega
      have h1 : z * y ^ 2 < z ^ cLow * (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card := by
        have hch : (y + 1) ^ 2 ≤ (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card :=
          Nat.pow_le_pow_right (by omega) hhigh
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1c
        · have hhigh3 : 3 ≤ (P.filter (fun p => ¬ p ≤ y)).card := by omega
          have hch3 : (y + 1) ^ 3 ≤ (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card :=
            Nat.pow_le_pow_right (by omega) hhigh3
          rw [h0, pow_zero, one_mul]
          calc z * y ^ 2 < y * y ^ 2 := Nat.mul_lt_mul_of_pos_right hzy (pow_pos (by omega) 2)
            _ = y ^ 3 := by ring
            _ < (y + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
            _ ≤ (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card := hch3
        · rw [h1c, pow_one]
          have : y ^ 2 < (y + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le this hch) (by omega)
      omega
    have hcLow_ge_two_5 : 5 ≤ P.card → 2 ≤ cLow := by
      intro h5
      by_contra hlt
      have hhigh : 4 ≤ (P.filter (fun p => ¬ p ≤ y)).card := by omega
      have hzpow : 1 ≤ z ^ cLow := Nat.one_le_pow _ _ (by omega)
      have h1 : y ^ 4 < z ^ cLow * (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card := by
        calc y ^ 4 < (y + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          _ ≤ (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card :=
              Nat.pow_le_pow_right (by omega) hhigh
          _ = 1 * (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card := by ring
          _ ≤ z ^ cLow * (y + 1) ^ (P.filter (fun p => ¬ p ≤ y)).card :=
              Nat.mul_le_mul_right _ hzpow
      omega
    have hW_nonpos_of_two : 2 ≤ cLow → W ≤ 0 := by
      intro h2
      have hpar : 0 ≤ parOdd := by
        dsimp only [parOdd]
        split_ifs <;> norm_num
      have hcR : (2 : ℝ) ≤ (cLow : ℝ) := by exact_mod_cast h2
      have hfac : 1 - (1 / 2 : ℝ) * (cLow : ℝ) ≤ 0 := by linarith
      dsimp only [W]
      exact mul_nonpos_of_nonneg_of_nonpos hpar hfac
    have hEven : Even P.card → W = 0 := by
      intro he
      have hno : ¬ Odd P.card := Nat.not_odd_iff_even.mpr he
      dsimp only [W, parOdd]
      simp [hno]
    refine ⟨?_, hEven, fun h3 => hW_nonpos_of_two (hcLow_ge_two_3 h3),
      fun h5 => hW_nonpos_of_two (hcLow_ge_two_5 h5), ?_⟩
    · intro hp hyn
      have hP : P = {n} := hp.primeFactors
      have hcard : P.card = 1 := by rw [hP, Finset.card_singleton]
      have hodd : Odd P.card := by rw [hcard]; exact odd_one
      have hc0 : cLow = 0 := by
        dsimp only [cLow]
        rw [hP, Finset.filter_singleton, ite_eq_right (not_le.mpr hyn), Finset.card_empty]
      dsimp only [W, parOdd]
      simp [hodd, hc0]
    · split_ifs with hp
      · have hc_nn : (0 : ℝ) ≤ (cLow : ℝ) := Nat.cast_nonneg _
        have hfac : 1 - (1 / 2 : ℝ) * (cLow : ℝ) ≤ 1 := by linarith
        dsimp only [W, parOdd]
        split_ifs <;> linarith
      · by_cases he : Even P.card
        · rw [hEven he]
        · have ho : Odd P.card := Nat.not_even_iff_odd.mp he
          have hne1 : P.card ≠ 1 := by
            intro h1
            obtain ⟨p, hpP⟩ := Finset.card_eq_one.mp h1
            have hnp : n = p := by rw [← hprod, hpP, Finset.prod_singleton]
            have hpm : p ∈ n.primeFactors := by rw [show n.primeFactors = P from rfl, hpP]; simp
            exact hp (hnp ▸ Nat.prime_of_mem_primeFactors hpm)
          rcases ho with ⟨k, hk⟩
          have h3le : 3 ≤ P.card := by omega
          by_cases h3 : P.card = 3
          · exact hW_nonpos_of_two (hcLow_ge_two_3 h3)
          · exact hW_nonpos_of_two (hcLow_ge_two_5 (by omega))
  · intro X z n hz hnX hXz3 hsq hzmin
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hlb : (z + 1) ^ n.primeFactors.card ≤ n := by
      calc (z + 1) ^ n.primeFactors.card
          = ∏ _p ∈ n.primeFactors, (z + 1) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => by have := hzmin p hp; omega)
        _ = n := hprod
    have hcard_le : n.primeFactors.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ n.primeFactors.card := by omega
      have hlt : z ^ 3 < (z + 1) ^ n.primeFactors.card := by
        calc z ^ 3 < (z + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          _ ≤ (z + 1) ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) h3
      omega
    refine ⟨hcard_le, ?_, ?_⟩
    · intro hp
      rw [hp.primeFactors, Finset.card_singleton]
      exact odd_one
    · intro ho
      have hcard1 : n.primeFactors.card = 1 := by
        rcases ho with ⟨k, hk⟩
        omega
      obtain ⟨p, hpP⟩ := Finset.card_eq_one.mp hcard1
      have hnp : n = p := by rw [← hprod, hpP, Finset.prod_singleton]
      have hpm : p ∈ n.primeFactors := by rw [hpP]; simp
      exact hnp ▸ Nat.prime_of_mem_primeFactors hpm
  · intro v θ hv hθ uCap
    have hv_pos : (0 : ℝ) < v := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [uCap]; field_simp; linarith
    · dsimp only [uCap]; field_simp; linarith
    · dsimp only [uCap]
      have : (0 : ℝ) < 1 / v := by positivity
      have : (0 : ℝ) < 1 / (2 * v) := by positivity
      linarith
    · dsimp only [uCap]
      have h1 : v * (1 / 2 + 1 / (2 * v)) < v * θ := mul_lt_mul_of_pos_left hθ hv_pos
      have h2 : v * (1 / 2 + 1 / (2 * v)) = v / 2 + 1 / 2 := by field_simp
      have h3 : v * ((1 - 1 / v) / 2) = v / 2 - 1 / 2 := by field_simp
      linarith
  · intro X L hX hL Q Q1
    have hL_pos : (0 : ℝ) < L := by linarith
    have hsX_pos : (0 : ℝ) < Real.sqrt X := Real.sqrt_pos.mpr hX
    have hQ1_pos : (0 : ℝ) < Q1 := by dsimp only [Q1]; positivity
    have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp only [Q, Q1]
      field_simp
      nlinarith [hsqX]
    · dsimp only [Q, Q1]
      field_simp
    · intro a1 a2 q1 q2 hq1 hq2 hq1Q hq2Q hne
      have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
      have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
      set d : ℤ := a1 * (q2 : ℤ) - a2 * (q1 : ℤ)
      have hd_ne : d ≠ 0 := by
        intro hd
        apply hne
        have hdR : (a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ) = 0 := by
          have := congrArg (fun x : ℤ => (x : ℝ)) hd
          push_cast [d] at this
          exact this
        field_simp
        linarith
      have hd_abs : (1 : ℝ) ≤ |(d : ℝ)| := by
        have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd_ne
        exact_mod_cast this
      have hdiff : |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| = |(d : ℝ)| / ((q1 : ℝ) * q2) := by
        have hsub : (a1 : ℝ) / q1 - (a2 : ℝ) / q2 = (d : ℝ) / ((q1 : ℝ) * q2) := by
          dsimp only [d]
          push_cast
          field_simp
        rw [hsub, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
      have hlower : 1 / ((q1 : ℝ) * q2) ≤ |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| := by
        rw [hdiff]
        exact div_le_div_of_nonneg_right hd_abs (mul_pos hq1_pos hq2_pos).le
      have h2L4 : (2 : ℝ) < L ^ 4 := by
        have h16 : (16 : ℝ) ≤ L ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 4
          norm_num at this
          exact this
        linarith
      have h2Q_lt_Q1 : 2 * Q < Q1 := by
        dsimp only [Q, Q1]
        rw [show 2 * (Real.sqrt X / L ^ 3) = 2 * Real.sqrt X / L ^ 3 by ring]
        rw [div_lt_iff₀ (pow_pos hL_pos 3)]
        have : Real.sqrt X * L * L ^ 3 = L ^ 4 * Real.sqrt X := by ring
        rw [this]
        exact mul_lt_mul_of_pos_right h2L4 hsX_pos
      have hsum_lt : (q1 : ℝ) + (q2 : ℝ) < Q1 := by linarith
      have hlhs :
          1 / ((q1 : ℝ) * Q1) + 1 / ((q2 : ℝ) * Q1) =
            ((q1 : ℝ) + q2) / ((q1 : ℝ) * q2 * Q1) := by
        field_simp
        ring
      rw [hlhs]
      calc ((q1 : ℝ) + q2) / ((q1 : ℝ) * q2 * Q1)
          < Q1 / ((q1 : ℝ) * q2 * Q1) :=
            div_lt_div_of_pos_right hsum_lt (mul_pos (mul_pos hq1_pos hq2_pos) hQ1_pos)
        _ = 1 / ((q1 : ℝ) * q2) := by
            field_simp
        _ ≤ |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| := hlower
    · intro Etot Emaj Emin ε hsum hEtot hMaj
      have hEq : Emin - (1 / 2 : ℝ) * X * L = -(Emaj - (1 / 2 : ℝ) * X * L) := by linarith
      rw [hEq, abs_neg]
      exact hMaj
