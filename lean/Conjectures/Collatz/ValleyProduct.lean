import Mathlib

theorem Conjectures.Collatz.ValleyProduct : (by
  classical
  exact (
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    let G : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun m x k e =>
      (2 : ℝ) ^ (N k e m) * (x m : ℝ) / (3 ^ (K k m) * (x 0 : ℝ))
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    
    let d : ℕ → ℝ := fun i => (1 - (2 / 3 : ℝ) ^ k i) / (x i : ℝ)
    G m x k e = (∏ i ∈ Finset.range m, (1 + d i)) ∧
    (1 - (2 / 3 : ℝ) ^ K k m) ≤ (G m x k e - 1) * x 0 ∧
    0 < Real.log (G m x k e) ∧
    Real.log (G m x k e) < ∑ i ∈ Finset.range m, (1 : ℝ) / x i)) := by
  classical
  dsimp only
  intro m x k e hm hpath
  let Ks : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, k i
  let Ns : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, (k i + e i)
  let P : ℕ → ℝ := fun j => ∏ i ∈ Finset.range j,
    (1 + (1 - (2 / 3 : ℝ) ^ k i) / (x i : ℝ))
  let R : ℕ → ℝ := fun j => (2 / 3 : ℝ) ^ Ks j
  let Gm : ℝ := (2 : ℝ) ^ (Ns m) * (x m : ℝ) / ((3 : ℝ) ^ (Ks m) * (x 0 : ℝ))
  change Gm = P m ∧ (1 - R m) ≤ (Gm - 1) * (x 0 : ℝ) ∧
    0 < Real.log Gm ∧ Real.log Gm < ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ)
  have hxpos : ∀ i : ℕ, i ≤ m → 0 < x i := by
    intro i hi
    have hodd := hpath.1 i hi
    omega
  have hx0pos : (0 : ℝ) < (x 0 : ℝ) := by
    exact_mod_cast hxpos 0 (Nat.zero_le m)
  have hx0ne : (x 0 : ℝ) ≠ 0 := ne_of_gt hx0pos
  have hstep := hpath.2
  have hfac : ∀ i : ℕ, i < m →
      (3 : ℝ) ^ (k i) * (x i : ℝ) *
        (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) =
      (2 : ℝ) ^ (k i + e i) * (x (i + 1) : ℝ) := by
    intro i hi
    have hxi : (x i : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hxpos i (Nat.le_of_lt hi)))
    have hnat := (hstep i hi).2.2
    have hcast : (2 : ℝ) ^ (k i) * ((2 : ℝ) ^ (e i) * (x (i + 1) : ℝ) + 1) =
        (3 : ℝ) ^ (k i) * ((x i : ℝ) + 1) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at h
      simpa using h
    have hxpow : (3 : ℝ) ^ (k i) * ((2 : ℝ) / 3) ^ (k i) = (2 : ℝ) ^ (k i) := by
      rw [← mul_pow]
      norm_num
    calc
      (3 : ℝ) ^ (k i) * (x i : ℝ) *
          (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) =
          (3 : ℝ) ^ (k i) * ((x i : ℝ) + 1 - (2 / 3 : ℝ) ^ (k i)) := by
        field_simp [hxi]
        ring
      _ = (3 : ℝ) ^ (k i) * (x i : ℝ) + (3 : ℝ) ^ (k i) -
            (3 : ℝ) ^ (k i) * ((2 : ℝ) / 3) ^ (k i) := by ring
      _ = (3 : ℝ) ^ (k i) * (x i : ℝ) + (3 : ℝ) ^ (k i) - (2 : ℝ) ^ (k i) := by
        rw [hxpow]
      _ = (2 : ℝ) ^ (k i + e i) * (x (i + 1) : ℝ) := by
        rw [pow_add]
        ring_nf at hcast ⊢
        linarith [hcast]
  have hcross : ∀ j : ℕ, j ≤ m →
      (2 : ℝ) ^ (Ns j) * (x j : ℝ) = P j * ((3 : ℝ) ^ (Ks j) * (x 0 : ℝ)) := by
    intro j hj
    induction j with
    | zero =>
      simp [P, Ks, Ns]
    | succ j ih =>
      have hjm : j < m := Nat.lt_of_succ_le hj
      have hprev := ih (Nat.le_of_lt hjm)
      have hfacj := hfac j hjm
      rw [pow_add] at hfacj
      have hPsucc : P (j + 1) =
          P j * (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) := by
        simp [P, Finset.prod_range_succ]
      have hKsucc : Ks (j + 1) = Ks j + k j := by
        simp [Ks, Finset.sum_range_succ]
      have hNsucc : Ns (j + 1) = Ns j + (k j + e j) := by
        simp [Ns, Finset.sum_range_succ]
      rw [hPsucc, hKsucc, hNsucc]
      simp only [pow_add]
      calc
        (2 : ℝ) ^ (Ns j) * ((2 : ℝ) ^ (k j) * (2 : ℝ) ^ (e j)) * (x (j + 1) : ℝ) =
            (2 : ℝ) ^ (Ns j) * (((2 : ℝ) ^ (k j) * (2 : ℝ) ^ (e j)) * (x (j + 1) : ℝ)) := by ring
        _ = (2 : ℝ) ^ (Ns j) *
              ((3 : ℝ) ^ (k j) * (x j : ℝ) *
                (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ))) := by rw [hfacj]
        _ = ((2 : ℝ) ^ (Ns j) * (x j : ℝ)) *
              ((3 : ℝ) ^ (k j) *
                (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ))) := by ring
        _ = (P j * ((3 : ℝ) ^ (Ks j) * (x 0 : ℝ))) *
              ((3 : ℝ) ^ (k j) *
                (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ))) := by rw [hprev]
        _ = (P j * (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ))) *
              ((3 : ℝ) ^ (Ks j) * (3 : ℝ) ^ (k j) * (x 0 : ℝ)) := by ring
  have hGm : Gm = P m := by
    have hc := hcross m (le_refl m)
    have hden : ((3 : ℝ) ^ (Ks m) * (x 0 : ℝ)) ≠ 0 := by positivity
    dsimp only [Gm]
    rw [div_eq_iff hden]
    exact hc
  have hdi_pos : ∀ i : ℕ, i < m →
      0 < (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ) := by
    intro i hi
    have hxi : 0 < (x i : ℝ) := by
      have := hxpos i (Nat.le_of_lt hi)
      exact_mod_cast this
    have hki : k i ≠ 0 := by
      have := (hstep i hi).1
      omega
    have hpowlt : (2 / 3 : ℝ) ^ (k i) < 1 := by
      apply pow_lt_one₀ (by norm_num) (by norm_num) hki
    have hnum : 0 < 1 - (2 / 3 : ℝ) ^ (k i) := by linarith
    exact div_pos hnum hxi
  have hNK : ∀ j : ℕ, Ks j ≤ Ns j := by
    intro j
    simp [Ks, Ns]
    apply Finset.sum_le_sum
    intro i hi
    omega
  have hlow : ∀ j : ℕ, j ≤ m → 1 - R j ≤ (P j - 1) * (x 0 : ℝ) := by
    intro j hj
    induction j with
    | zero =>
      simp [P, Ks, R]
    | succ j ih =>
      have hjm : j < m := Nat.lt_of_succ_le hj
      have hprev := ih (Nat.le_of_lt hjm)
      have hxir : 0 < (x j : ℝ) := by
        have := hxpos j (Nat.le_of_lt hjm)
        exact_mod_cast this
      have hxirne : (x j : ℝ) ≠ 0 := ne_of_gt hxir
      have hkj : k j ≠ 0 := by
        have := (hstep j hjm).1
        omega
      have hrnonneg : 0 ≤ 1 - (2 / 3 : ℝ) ^ (k j) := by
        have hrle : (2 / 3 : ℝ) ^ (k j) ≤ 1 := by
          apply pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hPj_eq : P j * (x 0 : ℝ) =
          (2 : ℝ) ^ (Ns j) * (x j : ℝ) / (3 : ℝ) ^ (Ks j) := by
        have hc := hcross j (Nat.le_of_lt hjm)
        have h3ne : (3 : ℝ) ^ (Ks j) ≠ 0 := by positivity
        rw [eq_div_iff h3ne]
        calc
          P j * (x 0 : ℝ) * (3 : ℝ) ^ (Ks j) =
              P j * ((3 : ℝ) ^ (Ks j) * (x 0 : ℝ)) := by ring
          _ = (2 : ℝ) ^ (Ns j) * (x j : ℝ) := hc.symm
      have hPjd : P j * ((1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) * (x 0 : ℝ) =
          ((2 : ℝ) ^ (Ns j) / (3 : ℝ) ^ (Ks j)) * (1 - (2 / 3 : ℝ) ^ (k j)) := by
        have h3ne : (3 : ℝ) ^ (Ks j) ≠ 0 := by positivity
        calc
          P j * ((1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) * (x 0 : ℝ) =
              (P j * (x 0 : ℝ)) * ((1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) := by ring
          _ = ((2 : ℝ) ^ (Ns j) * (x j : ℝ) / (3 : ℝ) ^ (Ks j)) *
                ((1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) := by rw [hPj_eq]
          _ = ((2 : ℝ) ^ (Ns j) / (3 : ℝ) ^ (Ks j)) *
                (1 - (2 / 3 : ℝ) ^ (k j)) := by field_simp [hxirne, h3ne]
      have hRle : R j ≤ (2 : ℝ) ^ (Ns j) / (3 : ℝ) ^ (Ks j) := by
        have hpow2 : (2 : ℝ) ^ (Ks j) ≤ (2 : ℝ) ^ (Ns j) :=
          pow_le_pow_right₀ (by norm_num) (hNK j)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (Ks j) := by positivity
        have hR_eq : R j = (2 : ℝ) ^ (Ks j) / (3 : ℝ) ^ (Ks j) := by
          simp [R, div_pow]
        rw [hR_eq]
        exact div_le_div_of_nonneg_right hpow2 (le_of_lt h3pos)
      have hPjd_ge : R j * (1 - (2 / 3 : ℝ) ^ (k j)) ≤
          P j * ((1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) * (x 0 : ℝ) := by
        rw [hPjd]
        exact mul_le_mul_of_nonneg_right hRle hrnonneg
      have hPsucc : P (j + 1) =
          P j * (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) := by
        simp [P, Finset.prod_range_succ]
      have hRsucc : R (j + 1) = R j * (2 / 3 : ℝ) ^ (k j) := by
        simp [R, Ks, Finset.sum_range_succ, pow_add]
      have hlin : (P j * (1 + (1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) - 1) *
            (x 0 : ℝ) =
          (P j - 1) * (x 0 : ℝ) +
            P j * ((1 - (2 / 3 : ℝ) ^ (k j)) / (x j : ℝ)) * (x 0 : ℝ) := by ring
      have hkey : R j * (2 / 3 : ℝ) ^ (k j) =
          R j - R j * (1 - (2 / 3 : ℝ) ^ (k j)) := by ring
      rw [hRsucc, hPsucc, hlin, hkey]
      linarith [hprev, hPjd_ge]
  have hprodgt : (1 : ℝ) < P m := by
    have h0mem : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm
    dsimp only [P]
    rw [← Finset.mul_prod_erase (Finset.range m)
      (fun i : ℕ => 1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) h0mem]
    let d0 : ℝ := (1 - (2 / 3 : ℝ) ^ (k 0)) / (x 0 : ℝ)
    let Q : ℝ := ∏ i ∈ (Finset.range m).erase 0,
      (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ))
    have hd0pos : 0 < d0 := hdi_pos 0 hm
    have hQ : (1 : ℝ) ≤ Q := by
      apply Finset.one_le_prod₀
      intro i hi
      have hdi := hdi_pos i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
      linarith
    have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
    have hmulpos : 0 < d0 * Q := mul_pos hd0pos hQpos
    change (1 : ℝ) < (1 + d0) * Q
    nlinarith [hQ, hmulpos]
  have hlogprod : Real.log (P m) =
      ∑ i ∈ Finset.range m,
        Real.log (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) := by
    dsimp only [P]
    apply Real.log_prod
    intro i hi
    have hdi := hdi_pos i (Finset.mem_range.mp hi)
    linarith
  have hterm : ∀ i ∈ Finset.range m,
      Real.log (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) <
        (1 : ℝ) / (x i : ℝ) := by
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    have hdi := hdi_pos i hi'
    have hxir : 0 < (x i : ℝ) := by
      have := hxpos i (Nat.le_of_lt hi')
      exact_mod_cast this
    have hloglt : Real.log (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) <
        (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ) := by
      have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) <
          1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) (by linarith)
      linarith
    have hpospow : 0 < (2 / 3 : ℝ) ^ (k i) := by positivity
    have hnumlt : 1 - (2 / 3 : ℝ) ^ (k i) < 1 := by linarith
    have hdlt : (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ) <
        (1 : ℝ) / (x i : ℝ) := by
      exact div_lt_div_of_pos_right hnumlt hxir
    linarith
  refine ⟨hGm, ?_, ?_, ?_⟩
  · rw [hGm]
    exact hlow m (le_refl m)
  · rw [hGm]
    exact Real.log_pos hprodgt
  · rw [hGm, hlogprod]
    have hsumlt : ∑ i ∈ Finset.range m,
        Real.log (1 + (1 - (2 / 3 : ℝ) ^ (k i)) / (x i : ℝ)) <
        ∑ i ∈ Finset.range m, (1 : ℝ) / (x i : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact le_of_lt (hterm i hi)
      · exact ⟨0, Finset.mem_range.mpr hm, hterm 0 (Finset.mem_range.mpr hm)⟩
    exact hsumlt
