import Mathlib

/-! The assembled twin-Chen target is recorded as a composition task: two range
statements plus the published twin-prime counting table imply the full range.
This file supplies that composition proof. -/

namespace GoldbachResearch.TwinChen

private abbrev Twin (y : ℕ) (D : DecidablePred fun p : ℕ => p.Prime ∧ (p + 2).Prime) : ℕ :=
  (@Finset.filter ℕ (fun p : ℕ => p.Prime ∧ (p + 2).Prime) D (Finset.range y)).card

private abbrev Chen (x : ℕ)
    (D : DecidablePred fun p : ℕ => p.Prime ∧ Squarefree (p + 2) ∧
      (p + 2).primeFactorsList.length ≤ 2) : ℕ :=
  (@Finset.filter ℕ (fun p : ℕ => p.Prime ∧ Squarefree (p + 2) ∧
      (p + 2).primeFactorsList.length ≤ 2) D (Finset.range (x + 1))).card

private lemma log_ten_big : (2.3025 : ℝ) < Real.log 10 := by
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  rw [Real.log_ten_eq]
  linarith

private lemma twin_le_chen {x y : ℕ} (hxy : y ≤ x)
    {D1 : DecidablePred fun p : ℕ => p.Prime ∧ (p + 2).Prime}
    {D2 : DecidablePred fun p : ℕ => p.Prime ∧ Squarefree (p + 2) ∧
      (p + 2).primeFactorsList.length ≤ 2} :
    Twin y D1 ≤ Chen x D2 := by
  classical
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Twin, Chen, Finset.mem_filter, Finset.mem_range] at hp ⊢
  obtain ⟨hp1, hpp, hq⟩ := hp
  exact ⟨by omega, hpp, hq.squarefree, by rw [Nat.primeFactorsList_prime hq]; simp⟩

private lemma log_ge {k x : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ k ≤ x) :
    (k : ℝ) * 2.3025 ≤ Real.log (x : ℝ) := by
  have hx1 : 1 < x := by
    have h10 : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h10' : (10 : ℕ) ^ 1 = 10 := by norm_num
    omega
  have hpow : (10 : ℝ) ^ k ≤ (x : ℝ) := by
    have h : ((10 ^ k : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlo
    simpa [Nat.cast_pow] using h
  have hpos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have hmono : Real.log ((10 : ℝ) ^ k) ≤ Real.log (x : ℝ) := Real.log_le_log hpos hpow
  rw [Real.log_pow] at hmono
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have : (k : ℝ) * 2.3025 ≤ (k : ℝ) * Real.log 10 :=
    mul_le_mul_of_nonneg_left (le_of_lt log_ten_big) hk0
  linarith

private lemma rhs_of_bound {x : ℕ} {k N : ℕ} {B : ℝ} (hk : 1 ≤ k) (hlo : 10 ^ k ≤ x)
    (hhi : (x : ℝ) < B) (hB : 0 < B)
    (hN : B / (250 * ((k : ℝ) * 2.3025) ^ 2) ≤ (N : ℝ)) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (N : ℝ) := by
  have hx1 : 1 < x := by
    have h10 : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h10' : (10 : ℕ) ^ 1 = 10 := by norm_num
    omega
  have hlog1 : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hlogk : (k : ℝ) * 2.3025 ≤ Real.log (x : ℝ) := log_ge hk hlo
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hMpos : (0 : ℝ) < ((k : ℝ) * 2.3025) ^ 2 := by positivity
  have hLpos : (0 : ℝ) < (Real.log (x : ℝ)) ^ 2 := by positivity
  have hsq : ((k : ℝ) * 2.3025) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith
  have hxle : (x : ℝ) ≤ B := le_of_lt hhi
  have hstep : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2
      ≤ (1 / 250 : ℝ) * B / ((k : ℝ) * 2.3025) ^ 2 := by
    rw [div_le_div_iff₀ hLpos hMpos]
    have hkey : (x : ℝ) * ((k : ℝ) * 2.3025) ^ 2 ≤ B * (Real.log (x : ℝ)) ^ 2 := by
      calc (x : ℝ) * ((k : ℝ) * 2.3025) ^ 2
          ≤ B * ((k : ℝ) * 2.3025) ^ 2 := by
            exact mul_le_mul_of_nonneg_right hxle (le_of_lt hMpos)
        _ ≤ B * (Real.log (x : ℝ)) ^ 2 := by
            exact mul_le_mul_of_nonneg_left hsq (le_of_lt hB)
    nlinarith [hkey]
  have hfin : (1 / 250 : ℝ) * B / ((k : ℝ) * 2.3025) ^ 2
      = B / (250 * ((k : ℝ) * 2.3025) ^ 2) := by
    field_simp
  linarith [hstep, hfin, hN]

private lemma chen_lower {x k N : ℕ} (hlo : 10 ^ k ≤ x)
    {D1 : DecidablePred fun p : ℕ => p.Prime ∧ (p + 2).Prime}
    {D2 : DecidablePred fun p : ℕ => p.Prime ∧ Squarefree (p + 2) ∧
      (p + 2).primeFactorsList.length ≤ 2}
    (hcert : N ≤ Twin (10 ^ k) D1) : (N : ℝ) ≤ (Chen x D2 : ℝ) := by
  have h := twin_le_chen hlo (D1 := D1) (D2 := D2)
  have hc : N ≤ Chen x D2 := le_trans hcert h
  exact_mod_cast hc

private lemma chen_pos_three {x : ℕ} (hx : 3 ≤ x)
    {D2 : DecidablePred fun p : ℕ => p.Prime ∧ Squarefree (p + 2) ∧
      (p + 2).primeFactorsList.length ≤ 2} : (1 : ℝ) ≤ (Chen x D2 : ℝ) := by
  classical
  have hpos : 0 < Chen x D2 := by
    refine Finset.card_pos.mpr ⟨3, ?_⟩
    simp only [Chen, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by norm_num, (by norm_num : Nat.Prime 5).squarefree, by
      rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5)]
      simp⟩
  have : (1 : ℕ) ≤ Chen x D2 := hpos
  exact_mod_cast this

end GoldbachResearch.TwinChen

open GoldbachResearch.TwinChen

theorem Conjectures.TwinPrimes.ChenAllRangeReduction : letI := Classical.propDecidable;
((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4 * 10 ^ 20 ≤ x → Real.log (x : ℝ) ≤ 4600 → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4600 ≤ Real.log (x : ℝ) → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) → (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ k ∈ ([(1, 2), (2, 8), (3, 35), (4, 205), (5, 1224), (6, 8169), (7, 58980), (8, 440312), (9, 3424506), (10, 27412679), (11, 224376048), (12, 1870585220), (13, 15834664872), (14, 135780321665), (15, 1177209242304), (16, 10304195697298), (17, 90948839353159), (18, 808675888577436)] : List (ℕ × ℕ)), k.2 ≤ ((Finset.range (10 ^ k.1)).filter fun p => p.Prime ∧ (p + 2).Prime).card) → ∀ x : ℕ, 3 ≤ x → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ) := by
  classical
  intro hmid htail hgrh hcerts x hx3
  rcases lt_or_ge (x : ℝ) (4 * 10 ^ 20) with hRlt | hRge
  · -- x < 4 * 10^20: everything is covered by the finite table
    rcases lt_or_ge x 10 with hsmall | hge10
    · have hx1 : 1 < x := by omega
      have hlog1 : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx1)
      have hlog3 : (1 : ℝ) < Real.log (x : ℝ) := by
        have h3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
        have hmono : Real.log 3 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) h3
        have hgt : (1 : ℝ) < Real.log 3 := by have h := Real.log_three_gt_d9; linarith
        linarith
      have hlt : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 < 1 := by
        have hsq : (1 : ℝ) < (Real.log (x : ℝ)) ^ 2 := by nlinarith
        have hxle : (x : ℝ) < 10 := by exact_mod_cast hsmall
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      exact le_trans (le_of_lt hlt) (chen_pos_three hx3)
    · -- x >= 10
      rcases lt_or_ge x (10 ^ 2) with hlt1 | hge1
      · -- x lies in [10^1, 10^2)
        have hlo : 10 ^ 1 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 2 := by exact_mod_cast hlt1
        have hB : (0 : ℝ) < (10 : ℝ) ^ 2 := by positivity
        have hN : (10 : ℝ) ^ 2 / (250 * ((1 : ℝ) * 2.3025) ^ 2) ≤ (2 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (2 : ℝ) :=
          rhs_of_bound (x := x) (k := 1) (N := 2) (B := (10 : ℝ) ^ 2)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (1, 2) (by simp)))

      rcases lt_or_ge x (10 ^ 3) with hlt2 | hge2
      · -- x lies in [10^2, 10^3)
        have hlo : 10 ^ 2 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 3 := by exact_mod_cast hlt2
        have hB : (0 : ℝ) < (10 : ℝ) ^ 3 := by positivity
        have hN : (10 : ℝ) ^ 3 / (250 * ((2 : ℝ) * 2.3025) ^ 2) ≤ (8 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (8 : ℝ) :=
          rhs_of_bound (x := x) (k := 2) (N := 8) (B := (10 : ℝ) ^ 3)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (2, 8) (by simp)))

      rcases lt_or_ge x (10 ^ 4) with hlt3 | hge3
      · -- x lies in [10^3, 10^4)
        have hlo : 10 ^ 3 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 4 := by exact_mod_cast hlt3
        have hB : (0 : ℝ) < (10 : ℝ) ^ 4 := by positivity
        have hN : (10 : ℝ) ^ 4 / (250 * ((3 : ℝ) * 2.3025) ^ 2) ≤ (35 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (35 : ℝ) :=
          rhs_of_bound (x := x) (k := 3) (N := 35) (B := (10 : ℝ) ^ 4)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (3, 35) (by simp)))

      rcases lt_or_ge x (10 ^ 5) with hlt4 | hge4
      · -- x lies in [10^4, 10^5)
        have hlo : 10 ^ 4 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 5 := by exact_mod_cast hlt4
        have hB : (0 : ℝ) < (10 : ℝ) ^ 5 := by positivity
        have hN : (10 : ℝ) ^ 5 / (250 * ((4 : ℝ) * 2.3025) ^ 2) ≤ (205 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (205 : ℝ) :=
          rhs_of_bound (x := x) (k := 4) (N := 205) (B := (10 : ℝ) ^ 5)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (4, 205) (by simp)))

      rcases lt_or_ge x (10 ^ 6) with hlt5 | hge5
      · -- x lies in [10^5, 10^6)
        have hlo : 10 ^ 5 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 6 := by exact_mod_cast hlt5
        have hB : (0 : ℝ) < (10 : ℝ) ^ 6 := by positivity
        have hN : (10 : ℝ) ^ 6 / (250 * ((5 : ℝ) * 2.3025) ^ 2) ≤ (1224 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (1224 : ℝ) :=
          rhs_of_bound (x := x) (k := 5) (N := 1224) (B := (10 : ℝ) ^ 6)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (5, 1224) (by simp)))

      rcases lt_or_ge x (10 ^ 7) with hlt6 | hge6
      · -- x lies in [10^6, 10^7)
        have hlo : 10 ^ 6 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 7 := by exact_mod_cast hlt6
        have hB : (0 : ℝ) < (10 : ℝ) ^ 7 := by positivity
        have hN : (10 : ℝ) ^ 7 / (250 * ((6 : ℝ) * 2.3025) ^ 2) ≤ (8169 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (8169 : ℝ) :=
          rhs_of_bound (x := x) (k := 6) (N := 8169) (B := (10 : ℝ) ^ 7)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (6, 8169) (by simp)))

      rcases lt_or_ge x (10 ^ 8) with hlt7 | hge7
      · -- x lies in [10^7, 10^8)
        have hlo : 10 ^ 7 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 8 := by exact_mod_cast hlt7
        have hB : (0 : ℝ) < (10 : ℝ) ^ 8 := by positivity
        have hN : (10 : ℝ) ^ 8 / (250 * ((7 : ℝ) * 2.3025) ^ 2) ≤ (58980 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (58980 : ℝ) :=
          rhs_of_bound (x := x) (k := 7) (N := 58980) (B := (10 : ℝ) ^ 8)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (7, 58980) (by simp)))

      rcases lt_or_ge x (10 ^ 9) with hlt8 | hge8
      · -- x lies in [10^8, 10^9)
        have hlo : 10 ^ 8 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 9 := by exact_mod_cast hlt8
        have hB : (0 : ℝ) < (10 : ℝ) ^ 9 := by positivity
        have hN : (10 : ℝ) ^ 9 / (250 * ((8 : ℝ) * 2.3025) ^ 2) ≤ (440312 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (440312 : ℝ) :=
          rhs_of_bound (x := x) (k := 8) (N := 440312) (B := (10 : ℝ) ^ 9)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (8, 440312) (by simp)))

      rcases lt_or_ge x (10 ^ 10) with hlt9 | hge9
      · -- x lies in [10^9, 10^10)
        have hlo : 10 ^ 9 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 10 := by exact_mod_cast hlt9
        have hB : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
        have hN : (10 : ℝ) ^ 10 / (250 * ((9 : ℝ) * 2.3025) ^ 2) ≤ (3424506 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (3424506 : ℝ) :=
          rhs_of_bound (x := x) (k := 9) (N := 3424506) (B := (10 : ℝ) ^ 10)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (9, 3424506) (by simp)))

      rcases lt_or_ge x (10 ^ 11) with hlt10 | hge10
      · -- x lies in [10^10, 10^11)
        have hlo : 10 ^ 10 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 11 := by exact_mod_cast hlt10
        have hB : (0 : ℝ) < (10 : ℝ) ^ 11 := by positivity
        have hN : (10 : ℝ) ^ 11 / (250 * ((10 : ℝ) * 2.3025) ^ 2) ≤ (27412679 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (27412679 : ℝ) :=
          rhs_of_bound (x := x) (k := 10) (N := 27412679) (B := (10 : ℝ) ^ 11)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (10, 27412679) (by simp)))

      rcases lt_or_ge x (10 ^ 12) with hlt11 | hge11
      · -- x lies in [10^11, 10^12)
        have hlo : 10 ^ 11 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 12 := by exact_mod_cast hlt11
        have hB : (0 : ℝ) < (10 : ℝ) ^ 12 := by positivity
        have hN : (10 : ℝ) ^ 12 / (250 * ((11 : ℝ) * 2.3025) ^ 2) ≤ (224376048 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (224376048 : ℝ) :=
          rhs_of_bound (x := x) (k := 11) (N := 224376048) (B := (10 : ℝ) ^ 12)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (11, 224376048) (by simp)))

      rcases lt_or_ge x (10 ^ 13) with hlt12 | hge12
      · -- x lies in [10^12, 10^13)
        have hlo : 10 ^ 12 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 13 := by exact_mod_cast hlt12
        have hB : (0 : ℝ) < (10 : ℝ) ^ 13 := by positivity
        have hN : (10 : ℝ) ^ 13 / (250 * ((12 : ℝ) * 2.3025) ^ 2) ≤ (1870585220 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (1870585220 : ℝ) :=
          rhs_of_bound (x := x) (k := 12) (N := 1870585220) (B := (10 : ℝ) ^ 13)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (12, 1870585220) (by simp)))

      rcases lt_or_ge x (10 ^ 14) with hlt13 | hge13
      · -- x lies in [10^13, 10^14)
        have hlo : 10 ^ 13 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 14 := by exact_mod_cast hlt13
        have hB : (0 : ℝ) < (10 : ℝ) ^ 14 := by positivity
        have hN : (10 : ℝ) ^ 14 / (250 * ((13 : ℝ) * 2.3025) ^ 2) ≤ (15834664872 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (15834664872 : ℝ) :=
          rhs_of_bound (x := x) (k := 13) (N := 15834664872) (B := (10 : ℝ) ^ 14)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (13, 15834664872) (by simp)))

      rcases lt_or_ge x (10 ^ 15) with hlt14 | hge14
      · -- x lies in [10^14, 10^15)
        have hlo : 10 ^ 14 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 15 := by exact_mod_cast hlt14
        have hB : (0 : ℝ) < (10 : ℝ) ^ 15 := by positivity
        have hN : (10 : ℝ) ^ 15 / (250 * ((14 : ℝ) * 2.3025) ^ 2) ≤ (135780321665 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (135780321665 : ℝ) :=
          rhs_of_bound (x := x) (k := 14) (N := 135780321665) (B := (10 : ℝ) ^ 15)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (14, 135780321665) (by simp)))

      rcases lt_or_ge x (10 ^ 16) with hlt15 | hge15
      · -- x lies in [10^15, 10^16)
        have hlo : 10 ^ 15 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 16 := by exact_mod_cast hlt15
        have hB : (0 : ℝ) < (10 : ℝ) ^ 16 := by positivity
        have hN : (10 : ℝ) ^ 16 / (250 * ((15 : ℝ) * 2.3025) ^ 2) ≤ (1177209242304 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (1177209242304 : ℝ) :=
          rhs_of_bound (x := x) (k := 15) (N := 1177209242304) (B := (10 : ℝ) ^ 16)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (15, 1177209242304) (by simp)))

      rcases lt_or_ge x (10 ^ 17) with hlt16 | hge16
      · -- x lies in [10^16, 10^17)
        have hlo : 10 ^ 16 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 17 := by exact_mod_cast hlt16
        have hB : (0 : ℝ) < (10 : ℝ) ^ 17 := by positivity
        have hN : (10 : ℝ) ^ 17 / (250 * ((16 : ℝ) * 2.3025) ^ 2) ≤ (10304195697298 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (10304195697298 : ℝ) :=
          rhs_of_bound (x := x) (k := 16) (N := 10304195697298) (B := (10 : ℝ) ^ 17)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (16, 10304195697298) (by simp)))

      rcases lt_or_ge x (10 ^ 18) with hlt17 | hge17
      · -- x lies in [10^17, 10^18)
        have hlo : 10 ^ 17 ≤ x := by omega
        have hhi : (x : ℝ) < (10 : ℝ) ^ 18 := by exact_mod_cast hlt17
        have hB : (0 : ℝ) < (10 : ℝ) ^ 18 := by positivity
        have hN : (10 : ℝ) ^ 18 / (250 * ((17 : ℝ) * 2.3025) ^ 2) ≤ (90948839353159 : ℝ) := by
          norm_num
        have hle : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (90948839353159 : ℝ) :=
          rhs_of_bound (x := x) (k := 17) (N := 90948839353159) (B := (10 : ℝ) ^ 18)
            (by norm_num) hlo hhi hB hN
        exact le_trans hle (chen_lower hlo (hcerts (17, 90948839353159) (by simp)))
      · -- x >= 10^18, numeric range complete
        have hlo18 : 10 ^ 18 ≤ x := by omega
        have hle18 : (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2
            ≤ (808675888577436 : ℝ) := by
          rcases lt_or_ge x (10 ^ 19) with hlt19 | hge19
          · have hhi : (x : ℝ) < (10 : ℝ) ^ 19 := by exact_mod_cast hlt19
            have hB : (0 : ℝ) < (10 : ℝ) ^ 19 := by positivity
            have hN : (10 : ℝ) ^ 19 / (250 * ((18 : ℝ) * 2.3025) ^ 2)
                ≤ (808675888577436 : ℝ) := by norm_num
            exact rhs_of_bound (x := x) (k := 18) (N := 808675888577436)
              (B := (10 : ℝ) ^ 19) (by norm_num) hlo18 hhi hB hN
          · rcases lt_or_ge x (10 ^ 20) with hlt20 | hge20
            · have hhi : (x : ℝ) < (10 : ℝ) ^ 20 := by exact_mod_cast hlt20
              have hB : (0 : ℝ) < (10 : ℝ) ^ 20 := by positivity
              have hN : (10 : ℝ) ^ 20 / (250 * ((19 : ℝ) * 2.3025) ^ 2)
                  ≤ (808675888577436 : ℝ) := by norm_num
              exact rhs_of_bound (x := x) (k := 19) (N := 808675888577436)
                (B := (10 : ℝ) ^ 20) (by norm_num) hge19 hhi hB hN
            · have hB : (0 : ℝ) < 4 * 10 ^ 20 := by positivity
              have hN : 4 * 10 ^ 20 / (250 * ((20 : ℝ) * 2.3025) ^ 2)
                  ≤ (808675888577436 : ℝ) := by norm_num
              exact rhs_of_bound (x := x) (k := 20) (N := 808675888577436)
                (B := 4 * 10 ^ 20) (by norm_num) hge20 hRlt hB hN
        exact le_trans hle18 (chen_lower hlo18 (hcerts (18, 808675888577436) (by simp)))

  · -- x >= 4 * 10^20: the two range statements apply
    have hxR : (4 : ℝ) * 10 ^ 20 ≤ (x : ℝ) := hRge
    have hnat : 4 * 10 ^ 20 ≤ x := by exact_mod_cast hxR
    by_cases hlog : Real.log (x : ℝ) ≤ 4600
    · exact hmid hgrh x hnat hlog
    · push Not at hlog
      exact htail hgrh x (le_of_lt hlog)
