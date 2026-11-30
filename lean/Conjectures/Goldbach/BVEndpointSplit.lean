import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.BVEndpointSplit :
  let E := fun (X q a : ℕ) => |∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod a q), (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n - (X : ℝ) / (q.totient : ℝ)|
  (∀ A : ℝ, 0 < A → ∀ b : ℝ, 0 < b → ∃ B : ℕ → ℝ, ∃ X0 : ℕ, ∀ X ≥ X0,
    (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
    ∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ + 1) ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A) →
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℕ, (X : ℝ) ≥ X0 →
    ∃ B : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, ∀ a, Nat.Coprime a q → E X q a ≤ B q) ∧
    ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊, B q ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  intro E htop A hA
  obtain ⟨b, hb, M, hM, x0, hx0, hBV⟩ := OAI.LargePrimeGaps.roughFifthBV A hA
  obtain ⟨Bt, Xt, htop'⟩ := htop A hA b hb
  refine ⟨M + 1, by linarith, max x0 (max (Xt : ℝ) 3), fun X hX => ?_⟩
  have hXx0 : x0 ≤ (X : ℝ) := le_of_max_le_left hX
  have hXt : Xt ≤ X := by
    have : (Xt : ℝ) ≤ (X : ℝ) := le_of_max_le_left (le_of_max_le_right hX)
    exact_mod_cast this
  have hX3 : 3 ≤ X := by
    have : (3 : ℝ) ≤ (X : ℝ) := le_of_max_le_right (le_of_max_le_right hX)
    exact_mod_cast this
  set Qs := ⌊(X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b)⌋₊ with hQs
  set T := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ with hT
  have hlogpos : 0 < Real.log (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have : Real.log 3 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) h3
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hsmall : ∀ q ∈ Finset.Icc 1 Qs, ∀ a, Nat.Coprime a q → E X q a ≤ (OAI.LargePrimeGaps.endpointError (X : ℝ) q : ℝ) := by
    intro q hq a ha
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hc : Nat.mod a q < q := Nat.mod_lt a (by omega)
    have hg : Nat.gcd (Nat.mod a q) q = Nat.gcd a q :=
      ((Nat.gcd_rec q a).symm).trans (Nat.gcd_comm q a)
    have hcop : Nat.Coprime (Nat.mod a q) q := by
      rwa [Nat.coprime_iff_gcd_eq_one, hg, ← Nat.coprime_iff_gcd_eq_one]
    have heq : (Finset.Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod a q) = (Finset.Ioc 0 X).filter (fun n => Nat.mod n q = Nat.mod a q) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hthis := OAI.LargePrimeGaps.endpointClassError_le X hc hcop
    change |∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.mod n q = Nat.mod a q), (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n - (X : ℝ) / (q.totient : ℝ)| ≤ _
    rw [heq]
    exact hthis
  let B : ℕ → ℝ := fun q => if q ≤ Qs then (OAI.LargePrimeGaps.endpointError (X : ℝ) q : ℝ) else Bt q
  refine ⟨B, ?_, ?_⟩
  · intro q hq a ha
    by_cases hqs : q ≤ Qs
    · simp only [B, hqs, ite_true]
      exact hsmall q (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, hqs⟩) a ha
    · have hn : Qs + 1 ≤ q := by omega
      have hq' : q ∈ Finset.Icc (Qs + 1) T := Finset.mem_Icc.mpr ⟨hn, (Finset.mem_Icc.mp hq).2⟩
      simp only [B, hqs, ite_false]
      exact (htop' X hXt).1 q hq' a ha
  · have hsumS : ∑ q ∈ Finset.Icc 1 Qs, (OAI.LargePrimeGaps.endpointError (X : ℝ) q : ℝ) ≤ M * (X : ℝ) / Real.log (X : ℝ) ^ A := by
      simpa [hQs, Real.rpow_neg (le_of_lt hlogpos), div_eq_mul_inv] using hBV (X : ℝ) hXx0
    have hsumT : ∑ q ∈ Finset.Icc (Qs + 1) T, Bt q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A := (htop' X hXt).2
    have hsplit : ∑ q ∈ Finset.Icc 1 T, B q = ∑ q ∈ Finset.Icc 1 Qs, (OAI.LargePrimeGaps.endpointError (X : ℝ) q : ℝ) + ∑ q ∈ Finset.Icc (Qs + 1) T, B q := by
      have hu : Finset.Icc 1 T = Finset.Icc 1 Qs ∪ Finset.Icc (Qs + 1) T := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : n ≤ Qs
          · exact Or.inl ⟨h1, h⟩
          · have hQ : Qs + 1 ≤ n := by omega
            exact Or.inr ⟨hQ, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hT : Qs ≤ T := by
              simp only [hQs, hT]
              apply Nat.floor_mono
              have hpow : (Real.log (X : ℝ)) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by
                have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
                have he : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_three]
                have := Real.log_le_log (Real.exp_pos 1) he
                rwa [Real.log_exp] at this) (by linarith)
              calc (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-b) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * 1 := by gcongr
                _ = (X : ℝ) ^ (1 / 2 : ℝ) := by ring
            exact ⟨h1, by omega⟩
          · exact ⟨by omega, h2⟩
      have hd : Disjoint (Finset.Icc 1 Qs) (Finset.Icc (Qs + 1) T) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have : n ≤ Qs := (Finset.mem_Icc.mp h1).2
        have : Qs + 1 ≤ n := (Finset.mem_Icc.mp h2).1
        omega
      rw [hu, Finset.sum_union hd]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      have hqle : q ≤ Qs := (Finset.mem_Icc.mp hq).2
      simp only [B, hqle, ite_true]
    have hsecond : ∑ q ∈ Finset.Icc (Qs + 1) T, B q ≤ (X : ℝ) / Real.log (X : ℝ) ^ A := by
      have hB : ∀ q ∈ Finset.Icc (Qs + 1) T, B q = Bt q := by
        intro q hq
        have hn : ¬ q ≤ Qs := by
          have : Qs + 1 ≤ q := (Finset.mem_Icc.mp hq).1
          omega
        simp only [B, hn, ite_false]
      calc ∑ q ∈ Finset.Icc (Qs + 1) T, B q
          = ∑ q ∈ Finset.Icc (Qs + 1) T, Bt q := Finset.sum_congr rfl hB
        _ ≤ (X : ℝ) / Real.log (X : ℝ) ^ A := hsumT
    calc ∑ q ∈ Finset.Icc 1 T, B q
        = ∑ q ∈ Finset.Icc 1 Qs, (OAI.LargePrimeGaps.endpointError (X : ℝ) q : ℝ) + ∑ q ∈ Finset.Icc (Qs + 1) T, B q := hsplit
      _ ≤ M * (X : ℝ) / Real.log (X : ℝ) ^ A + (X : ℝ) / Real.log (X : ℝ) ^ A := add_le_add hsumS hsecond
      _ = (M + 1) * (X : ℝ) / Real.log (X : ℝ) ^ A := by ring