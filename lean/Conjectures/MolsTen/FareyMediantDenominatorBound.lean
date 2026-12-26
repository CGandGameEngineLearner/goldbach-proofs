import Mathlib

theorem Conjectures.MolsTen.FareyMediantDenominatorBound : ∀ (a c p : ℤ) (b d q : ℕ), 0 < b → 0 < d → 0 < q → (b : ℤ) * c - a * (d : ℤ) = 1 → (a : ℚ) / (b : ℚ) < (p : ℚ) / (q : ℚ) → (p : ℚ) / (q : ℚ) < (c : ℚ) / (d : ℚ) → b + d ≤ q := by
  intro a c p b d q hb hd hq hdet h1 h2
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have hnum1 : 1 ≤ (b : ℤ) * p - a * (q : ℤ) := by
    have h : (a : ℚ) * q < (p : ℚ) * b := by
      have hmul := mul_lt_mul_of_pos_right h1 (mul_pos hbq hqq)
      have e1 : ((a : ℚ) / b) * ((b : ℚ) * q) = (a : ℚ) * q := by
        field_simp
      have e2 : ((p : ℚ) / q) * ((b : ℚ) * q) = (p : ℚ) * b := by
        field_simp
      rwa [e1, e2] at hmul
    have h' : a * (q : ℤ) < (b : ℤ) * p := by
      have hcast : ((a * (q : ℤ) : ℤ) : ℚ) < (((b : ℤ) * p : ℤ) : ℚ) := by
        push_cast
        convert h using 1 <;> ring
      exact_mod_cast hcast
    omega
  have hnum2 : 1 ≤ (q : ℤ) * c - (d : ℤ) * p := by
    have h : (p : ℚ) * d < (c : ℚ) * q := by
      have hmul := mul_lt_mul_of_pos_right h2 (mul_pos hqq hdq)
      have e1 : ((p : ℚ) / q) * ((q : ℚ) * d) = (p : ℚ) * d := by
        field_simp
      have e2 : ((c : ℚ) / d) * ((q : ℚ) * d) = (c : ℚ) * q := by
        field_simp
      rwa [e1, e2] at hmul
    have h' : (d : ℤ) * p < (q : ℤ) * c := by
      have hcast : (((d : ℤ) * p : ℤ) : ℚ) < (((q : ℤ) * c : ℤ) : ℚ) := by
        push_cast
        convert h using 1 <;> ring
      exact_mod_cast hcast
    omega
  have hgap1 : (1 : ℚ) / ((b : ℚ) * q) ≤ (p : ℚ) / q - (a : ℚ) / b := by
    have heq : (p : ℚ) / q - (a : ℚ) / b
        = (((b : ℤ) * p - a * (q : ℤ) : ℤ) : ℚ) / ((b : ℚ) * q) := by
      field_simp
      push_cast
      ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    · exact_mod_cast hnum1
  have hgap2 : (1 : ℚ) / ((d : ℚ) * q) ≤ (c : ℚ) / d - (p : ℚ) / q := by
    have heq : (c : ℚ) / d - (p : ℚ) / q
        = (((q : ℤ) * c - (d : ℤ) * p : ℤ) : ℚ) / ((d : ℚ) * q) := by
      field_simp
      push_cast
      ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    · exact_mod_cast hnum2
  have htotal : (c : ℚ) / d - (a : ℚ) / b = 1 / ((b : ℚ) * d) := by
    have hdetq : (b : ℚ) * c - a * d = 1 := by
      have hcast : (((b : ℤ) * c - a * (d : ℤ) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        rw [hdet]
      push_cast at hcast
      convert hcast using 1 <;> ring
    field_simp
    linarith [hdetq]
  have hsum : (1 : ℚ) / ((b : ℚ) * q) + 1 / ((d : ℚ) * q) ≤ 1 / ((b : ℚ) * d) := by
    have h := add_le_add hgap1 hgap2
    have heq : ((p : ℚ) / q - (a : ℚ) / b) + ((c : ℚ) / d - (p : ℚ) / q)
        = (c : ℚ) / d - (a : ℚ) / b := by ring
    rw [heq, htotal] at h
    exact h
  have hfrac : ((b : ℚ) + d) / ((b : ℚ) * d * q) ≤ 1 / ((b : ℚ) * d) := by
    have heq : (1 : ℚ) / ((b : ℚ) * q) + 1 / ((d : ℚ) * q)
        = ((b : ℚ) + d) / ((b : ℚ) * d * q) := by
      field_simp
      ring
    rw [heq] at hsum
    exact hsum
  have hle : (b : ℚ) + d ≤ q := by
    have h := (div_le_iff₀ (by positivity : (0 : ℚ) < (b : ℚ) * d * q)).mp hfrac
    have e : (1 / ((b : ℚ) * d)) * ((b : ℚ) * d * q) = (q : ℚ) := by
      field_simp
    rwa [e] at h
  have hle' : ((b + d : ℕ) : ℚ) ≤ (q : ℚ) := by
    push_cast
    exact hle
  exact_mod_cast hle'
