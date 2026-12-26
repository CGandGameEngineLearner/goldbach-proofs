import Mathlib

theorem Conjectures.MolsTen.FrobeniusCoinProblem : ∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b → ∀ m : ℕ, a * b - a - b < m → ∃ x y : ℕ, m = a * x + b * y := by
  intro a b ha hb hcop m hm
  classical
  by_cases ha1 : a = 1
  · exact ⟨m, 0, by simp [ha1]⟩
  by_cases hb1 : b = 1
  · exact ⟨0, m, by simp [hb1]⟩
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hle_int : (a : ℤ) + b ≤ a * b := by
    have h : (0 : ℤ) ≤ ((a : ℤ) - 1) * (b - 1) - 1 := by
      have h1 : (1 : ℤ) ≤ ((a : ℤ) - 1) * (b - 1) :=
        one_le_mul_of_one_le_of_one_le (by omega) (by omega)
      omega
    nlinarith
  have hle : a + b ≤ a * b := by exact_mod_cast hle_int
  -- Multiplication by b permutes the residues modulo a.
  set f : Fin a → Fin a := fun y => ⟨(b * y.val) % a, Nat.mod_lt _ ha⟩ with hf
  have hfinj : Function.Injective f := by
    intro y1 y2 h
    have hmod : b * y1.val ≡ b * y2.val [MOD a] := by
      have hval : (b * y1.val) % a = (b * y2.val) % a := by
        have := congrArg Fin.val h
        simpa [hf] using this
      exact hval
    have hcancel : y1.val ≡ y2.val [MOD a] :=
      Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmod
    apply Fin.ext
    have h1 : y1.val % a = y1.val := Nat.mod_eq_of_lt y1.isLt
    have h2 : y2.val % a = y2.val := Nat.mod_eq_of_lt y2.isLt
    rw [← h1, ← h2]
    exact hcancel
  have hfsurj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp hfinj
  obtain ⟨y, hy⟩ := hfsurj ⟨m % a, Nat.mod_lt _ ha⟩
  have hmod : b * y.val ≡ m [MOD a] := by
    have hval : (b * y.val) % a = m % a := by
      have := congrArg Fin.val hy
      simpa [hf] using this
    exact hval
  have hdvd : (a : ℤ) ∣ (m : ℤ) - b * y.val := by
    have h2 : ((b * y.val : ℕ) : ℤ) ≡ (m : ℤ) [ZMOD a] := by
      exact_mod_cast hmod
    rw [Nat.cast_mul] at h2
    exact Int.modEq_iff_dvd.mp h2
  obtain ⟨x, hx⟩ := hdvd
  have hm' : (a : ℤ) * b - a - b + 1 ≤ m := by
    have hnat : a * b - a - b + 1 ≤ m := hm
    have hcast : ((a * b - a - b + 1 : ℕ) : ℤ) ≤ m := by
      exact_mod_cast hnat
    have hsub : ((a * b - a - b + 1 : ℕ) : ℤ)
        = (a : ℤ) * b - a - b + 1 := by
      rw [Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : b ≤ a * b - a),
        Nat.cast_sub (by nlinarith [hle] : a ≤ a * b)]
      push_cast
      ring
    omega
  have hby : (b : ℤ) * y.val ≤ b * (a - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by omega : (0 : ℤ) ≤ b)
    have : y.val ≤ a - 1 := by omega
    omega
  have hxnonneg : 0 ≤ x := by
    by_contra hneg
    push_neg at hneg
    have hle2 : (a : ℤ) * x ≤ a * (-1) :=
      mul_le_mul_of_nonneg_left (by omega : x ≤ -1) (by omega)
    nlinarith
  refine ⟨x.toNat, y.val, ?_⟩
  have hcast : ((a * x.toNat + b * y.val : ℕ) : ℤ) = m := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Int.toNat_of_nonneg hxnonneg]
    omega
  exact_mod_cast hcast.symm
