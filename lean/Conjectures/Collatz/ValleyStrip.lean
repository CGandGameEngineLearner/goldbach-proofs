import Mathlib
import Conjectures.Collatz.ValleyProduct

theorem Conjectures.Collatz.ValleyStrip : (by
  classical
  exact (
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    
    x m = x 0 →
    ∀ (X M q P D : ℕ) (u v : ℤ) (r : ℝ), 0 < X →
    (∀ i : ℕ, i < m → X ≤ x i) → K k m ≤ M → M < q →
    u * P + v * q = 1 →
    |(P : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ r →
    (q : ℝ) * m / X + M * r ≤ (D + 1 : ℝ) * Real.log 2 →
    let row : ℤ → ℤ × ℤ := fun d =>
      let h := (-u * d) % (q : ℤ)
      (h, (d + P * h) / (q : ℤ))
    ∃! d : ℤ, d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ) ∧
      row d = ((K k m : ℤ), (N k e m : ℤ)))) := by
  classical
  dsimp only
  intro m x k e hm hpath hxm X M q P D u v r hX hXi hKM hMq hbez habs hineq
  have hxpos : ∀ i : ℕ, i ≤ m → 0 < x i := by
    intro i hi
    have hodd := hpath.1 i hi
    omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hqpos : 0 < q := by omega
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  let K : ℕ := ∑ i ∈ Finset.range m, k i
  let N : ℕ := ∑ i ∈ Finset.range m, (k i + e i)
  let G : ℝ := (2 : ℝ) ^ N * (x m : ℝ) / ((3 : ℝ) ^ K * (x 0 : ℝ))
  let S : ℝ := (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  let E : ℝ := (P : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3
  change ∃! d : ℤ, d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ) ∧
    (let h := (-u * d) % (q : ℤ)
     (h, (d + P * h) / (q : ℤ))) = ((K : ℤ), (N : ℤ))
  have hv := Conjectures.Collatz.ValleyProduct m x k e hm hpath
  have hloggt : 0 < Real.log G := by simpa [K, N, G] using hv.2.2.1
  have hloglt : Real.log G < ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ) := by
    simpa [K, N, G] using hv.2.2.2
  have hx0ne : (x 0 : ℝ) ≠ 0 := by
    have h0 : 0 < x 0 := hxpos 0 (Nat.le_of_lt hm)
    exact_mod_cast (ne_of_gt h0)
  have hGeq : G = (2 : ℝ) ^ N / (3 : ℝ) ^ K := by
    dsimp only [G]
    rw [hxm]
    field_simp [hx0ne]
  have hlogeq : Real.log G = (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    rw [hGeq, Real.log_div (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow]
  have hsum_le : ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ) ≤ (m : ℝ) / (X : ℝ) := by
    calc
      ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ) ≤
          ∑ _i ∈ Finset.range m, (1 : ℝ) / (X : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i < m := Finset.mem_range.mp hi
        have hXleN : X ≤ x i := hXi i hi'
        have hXle : (X : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hXleN
        exact one_div_le_one_div_of_le hXpos hXle
      _ = (m : ℝ) * ((1 : ℝ) / (X : ℝ)) := by simp
      _ = (m : ℝ) / (X : ℝ) := by ring
  have hSpos : 0 < S := by
    dsimp only [S]
    linarith [hloggt, hlogeq]
  have hSlt : S < (m : ℝ) / (X : ℝ) := by
    linarith [hloglt, hlogeq, hsum_le]
  have hSltq : (q : ℝ) * S < (q : ℝ) * ((m : ℝ) / (X : ℝ)) := by
    exact mul_lt_mul_of_pos_left hSlt hqposR
  have hEabs := abs_le.mp habs
  have hE_low : -r ≤ E := hEabs.1
  have hE_high : E ≤ r := hEabs.2
  have hr_nonneg : 0 ≤ r := by
    have := abs_nonneg E
    linarith
  have hKleM_R : (K : ℝ) ≤ (M : ℝ) := by
    have : K ≤ M := by simpa [K] using hKM
    exact_mod_cast this
  have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  let d : ℤ := (q : ℤ) * (N : ℤ) - (P : ℤ) * (K : ℤ)
  have hdreal : (d : ℝ) * Real.log 2 = (q : ℝ) * S - (K : ℝ) * E := by
    dsimp only [d, S, E]
    push_cast
    ring
  have hnegEK_le : -((K : ℝ) * E) ≤ (M : ℝ) * r := by
    have h1 : -E ≤ r := by linarith
    have h2 : (K : ℝ) * (-E) ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left h1 hKnonneg
    have h3 : (K : ℝ) * r ≤ (M : ℝ) * r := mul_le_mul_of_nonneg_right hKleM_R hr_nonneg
    nlinarith [h2, h3]
  have hnegEK_ge : -((M : ℝ) * r) ≤ -((K : ℝ) * E) := by
    have h1 : (K : ℝ) * E ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hE_high hKnonneg
    have h2 : (K : ℝ) * r ≤ (M : ℝ) * r := mul_le_mul_of_nonneg_right hKleM_R hr_nonneg
    linarith
  have hd_gt_real : -((D : ℝ) + 1) * Real.log 2 < (d : ℝ) * Real.log 2 := by
    have hqSpos : 0 < (q : ℝ) * S := mul_pos hqposR hSpos
    have hineq' : (q : ℝ) * ((m : ℝ) / (X : ℝ)) + (M : ℝ) * r ≤
        ((D : ℝ) + 1) * Real.log 2 := by
      simpa [mul_div_assoc] using hineq
    have hmul_nonneg : 0 ≤ (q : ℝ) * ((m : ℝ) / (X : ℝ)) := by positivity
    linarith [hdreal, hqSpos, hnegEK_ge, hineq', hmul_nonneg]
  have hd_gt_one : (-(D : ℤ) - 1 : ℤ) < d := by
    have hcast : ((-(D : ℤ) - 1 : ℤ) : ℝ) < (d : ℝ) := by
      push_cast
      have hreal : (-(D : ℝ) - 1) * Real.log 2 < (d : ℝ) * Real.log 2 := by
        linarith [hd_gt_real]
      exact lt_of_mul_lt_mul_right hreal (le_of_lt hlog2pos)
    exact_mod_cast hcast
  have hd_ge_low : -(D : ℤ) ≤ d := by omega
  have hd_lt_real : (d : ℝ) * Real.log 2 < ((D : ℝ) + 1) * Real.log 2 := by
    have hqSlt : (q : ℝ) * S < (q : ℝ) * ((m : ℝ) / (X : ℝ)) := hSltq
    have hineq' : (q : ℝ) * ((m : ℝ) / (X : ℝ)) + (M : ℝ) * r ≤
        ((D : ℝ) + 1) * Real.log 2 := by
      simpa [mul_div_assoc] using hineq
    linarith [hdreal, hqSlt, hnegEK_le, hineq']
  have hd_lt_succ : d < (D : ℤ) + 1 := by
    have hcast : (d : ℝ) < ((D : ℤ) + 1 : ℤ) := by
      push_cast
      exact lt_of_mul_lt_mul_right hd_lt_real (le_of_lt hlog2pos)
    exact_mod_cast hcast
  have hd_high : d ≤ (D : ℤ) := by omega
  have hqne : (q : ℤ) ≠ 0 := by omega
  have hKnonnegZ : (0 : ℤ) ≤ (K : ℤ) := by exact_mod_cast Nat.zero_le K
  have hKltqZ : (K : ℤ) < (q : ℤ) := by
    have hKqN : K < q := lt_of_le_of_lt (by simpa [K] using hKM) hMq
    exact_mod_cast hKqN
  have hT : (-u * d) = (K : ℤ) + (q : ℤ) * (-u * (N : ℤ) - v * (K : ℤ)) := by
    dsimp only [d]
    have huP : u * (P : ℤ) = 1 - v * (q : ℤ) := by linarith
    calc
      -u * ((q : ℤ) * (N : ℤ) - (P : ℤ) * (K : ℤ)) =
          -u * (q : ℤ) * (N : ℤ) + (u * (P : ℤ)) * (K : ℤ) := by ring
      _ = (K : ℤ) + (q : ℤ) * (-u * (N : ℤ) - v * (K : ℤ)) := by
          rw [huP]
          ring
  have hmod : (-u * d) % (q : ℤ) = (K : ℤ) := by
    rw [hT, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hKnonnegZ hKltqZ]
  refine ⟨d, ?_, ?_⟩
  · refine ⟨Finset.mem_Icc.mpr ⟨hd_ge_low, hd_high⟩, ?_⟩
    dsimp only
    rw [hmod]
    have hdiv : (d + (P : ℤ) * (K : ℤ)) / (q : ℤ) = (N : ℤ) := by
      have hdPN : d + (P : ℤ) * (K : ℤ) = (q : ℤ) * (N : ℤ) := by
        dsimp only [d]
        ring
      rw [hdPN]
      exact Int.mul_ediv_cancel_left (N : ℤ) hqne
    rw [hdiv]
  · intro d' hd'
    obtain ⟨hmem', hrow'⟩ := hd'
    dsimp only at hrow'
    have hh : (-u * d') % (q : ℤ) = (K : ℤ) := congrArg Prod.fst hrow'
    have hdiv' : (d' + (P : ℤ) * ((-u * d') % (q : ℤ))) / (q : ℤ) = (N : ℤ) :=
      congrArg Prod.snd hrow'
    rw [hh] at hdiv'
    have hKm : (K : ℤ) % (q : ℤ) = (K : ℤ) :=
      Int.emod_eq_of_lt hKnonnegZ hKltqZ
    have hzero : (-u * d' - (K : ℤ)) % (q : ℤ) = 0 := by
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      rw [hh, hKm]
    have hdvd1 : (q : ℤ) ∣ (-u * d' - (K : ℤ)) := by
      rw [Int.dvd_iff_emod_eq_zero]
      exact hzero
    have hdvd : (q : ℤ) ∣ d' + (P : ℤ) * (K : ℤ) := by
      obtain ⟨t, ht⟩ := hdvd1
      refine ⟨-(P * t) + v * d', ?_⟩
      have hmain : u * (P : ℤ) * d' + (P : ℤ) * (K : ℤ) =
          (q : ℤ) * (-(P * t)) := by
        calc
          u * (P : ℤ) * d' + (P : ℤ) * (K : ℤ) =
              -((P : ℤ) * ((-u * d' - (K : ℤ)))) := by ring
          _ = -((P : ℤ) * ((q : ℤ) * t)) := by rw [ht]
          _ = (q : ℤ) * (-(P * t)) := by ring
      calc
        d' + (P : ℤ) * (K : ℤ) =
            (u * (P : ℤ) + v * (q : ℤ)) * d' + (P : ℤ) * (K : ℤ) := by
          rw [hbez]
          ring
        _ = (u * (P : ℤ) * d' + (P : ℤ) * (K : ℤ)) + (q : ℤ) * (v * d') := by ring
        _ = (q : ℤ) * (-(P * t)) + (q : ℤ) * (v * d') := by rw [hmain]
        _ = (q : ℤ) * (-(P * t) + v * d') := by ring
    have hprod := Int.ediv_mul_cancel_of_dvd hdvd
    rw [hdiv'] at hprod
    dsimp only [d]
    nlinarith [hprod]
