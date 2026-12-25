import Mathlib

namespace SRPAux

theorem diff_identity (n : ℕ) (x y a : ℕ → ℕ)
    (hx : ∀ j < n, 2 ^ a j * x j = 3 * x (j + 1) + 1)
    (hy : ∀ j < n, 2 ^ a j * y j = 3 * y (j + 1) + 1) :
    ∀ j ≤ n, (2 : ℤ) ^ (∑ k ∈ Finset.range j, a k) * ((x 0 : ℤ) - y 0)
      = 3 ^ j * ((x j : ℤ) - y j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hxj : (2 : ℤ) ^ a j * x j = 3 * x (j + 1) + 1 := by exact_mod_cast hx j (by omega)
    have hyj : (2 : ℤ) ^ a j * y j = 3 * y (j + 1) + 1 := by exact_mod_cast hy j (by omega)
    rw [Finset.sum_range_succ, pow_add]
    calc (2 : ℤ) ^ (∑ k ∈ Finset.range j, a k) * 2 ^ a j * ((x 0 : ℤ) - y 0)
        = 2 ^ a j * ((2 : ℤ) ^ (∑ k ∈ Finset.range j, a k) * ((x 0 : ℤ) - y 0)) := by ring
      _ = 2 ^ a j * (3 ^ j * ((x j : ℤ) - y j)) := by rw [h1]
      _ = 3 ^ j * ((2 : ℤ) ^ a j * x j - 2 ^ a j * y j) := by ring
      _ = 3 ^ (j + 1) * ((x (j + 1) : ℤ) - y (j + 1)) := by rw [hxj, hyj]; ring

theorem eq_of_same (n : ℕ) (x y a : ℕ → ℕ)
    (hx : ∀ j < n, 2 ^ a j * x j = 3 * x (j + 1) + 1)
    (hy : ∀ j < n, 2 ^ a j * y j = 3 * y (j + 1) + 1)
    (hx0 : x 0 % 2 = 1) (hy0 : y 0 % 2 = 1) (hxl : x 0 < 2 * 3 ^ n) (hyl : y 0 < 2 * 3 ^ n) :
    x 0 = y 0 := by
  have key := diff_identity n x y a hx hy n le_rfl
  have hdvd : (3 : ℤ) ^ n ∣ (2 : ℤ) ^ (∑ k ∈ Finset.range n, a k) * ((x 0 : ℤ) - y 0) :=
    ⟨_, key⟩
  have hcop : IsCoprime ((3 : ℤ) ^ n) ((2 : ℤ) ^ (∑ k ∈ Finset.range n, a k)) := by
    apply IsCoprime.pow
    exact ⟨1, -1, by norm_num⟩
  have h3 : (3 : ℤ) ^ n ∣ ((x 0 : ℤ) - y 0) := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨t, ht⟩ := h3
  have hNodd : ((3 : ℤ) ^ n) % 2 = 1 := Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
  have hNpos : (0 : ℤ) < 3 ^ n := by positivity
  have hxl' : (x 0 : ℤ) < 2 * 3 ^ n := by exact_mod_cast hxl
  have hyl' : (y 0 : ℤ) < 2 * 3 ^ n := by exact_mod_cast hyl
  have hx0' : (x 0 : ℤ) % 2 = 1 := by exact_mod_cast hx0
  have hy0' : (y 0 : ℤ) % 2 = 1 := by exact_mod_cast hy0
  have hxp : (0 : ℤ) ≤ x 0 := by positivity
  have hyp : (0 : ℤ) ≤ y 0 := by positivity
  generalize (3 : ℤ) ^ n = N at ht hNodd hNpos hxl' hyl'
  have ht1 : t < 2 := by
    by_contra h
    push_neg at h
    have : N * 2 ≤ N * t := mul_le_mul_of_nonneg_left h hNpos.le
    linarith
  have ht2 : -2 < t := by
    by_contra h
    push_neg at h
    have : N * t ≤ N * (-2) := mul_le_mul_of_nonneg_left h hNpos.le
    linarith
  interval_cases t <;> omega

theorem sum_le (n M : ℕ) (S : Finset ℕ) (a : ℕ → ℕ → ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hinj : ∀ i ∈ S, ∀ i' ∈ S, (∀ j < n, a i j = a i' j) → i = i')
    (hb : ∀ i ∈ S, ∀ j < n, 1 ≤ a i j ∧ a i j ≤ M) :
    ∑ i ∈ S, ∏ j ∈ Finset.range n, f (a i j) ≤ (∑ k ∈ Finset.Icc 1 M, f k) ^ n := by
  classical
  let φ : ℕ → (Fin n → ℕ) := fun i j => a i j
  have hφ : Set.InjOn φ ↑S := by
    intro i hi i' hi' h
    exact hinj i hi i' hi' (fun j hj => congrFun h ⟨j, hj⟩)
  have h1 : ∀ i ∈ S, ∏ j ∈ Finset.range n, f (a i j) = ∏ j : Fin n, f (φ i j) := by
    intro i _
    exact (Fin.prod_univ_eq_prod_range (fun j => f (a i j)) n).symm
  have hsub : S.image φ ⊆ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 M) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact hb i hi j j.isLt
  calc ∑ i ∈ S, ∏ j ∈ Finset.range n, f (a i j)
      = ∑ i ∈ S, ∏ j : Fin n, f (φ i j) := Finset.sum_congr rfl h1
    _ = ∑ v ∈ S.image φ, ∏ j : Fin n, f (v j) := (Finset.sum_image (f := fun v => ∏ j : Fin n, f (v j)) hφ).symm
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 M), ∏ j : Fin n, f (v j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun v _ _ => Finset.prod_nonneg (fun j _ => hf _))
    _ = ∏ j : Fin n, ∑ k ∈ Finset.Icc 1 M, f k :=
        (Finset.prod_univ_sum (fun _ : Fin n => Finset.Icc 1 M) (fun _ k => f k)).symm
    _ = (∑ k ∈ Finset.Icc 1 M, f k) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem geo (M : ℕ) : ∑ k ∈ Finset.Icc 1 M, ((7 : ℝ) / 5) ^ k * ((1 : ℝ) / 65536) ^ (k - 2)
    ≤ 7 / 5 + 49 / 25 * (1 / (1 - 7 / 327680)) := by
  have hr0 : (0 : ℝ) ≤ 7 / 327680 := by norm_num
  have hr1 : (7 : ℝ) / 327680 < 1 := by norm_num
  rcases M with _ | m
  · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    norm_num
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show m + 1 + 1 - 1 = m + 1 by omega, Finset.sum_range_succ']
    have hgeo : ∑ k ∈ Finset.range m,
        ((7 : ℝ) / 5) ^ (1 + (k + 1)) * ((1 : ℝ) / 65536) ^ (1 + (k + 1) - 2)
        = 49 / 25 * ∑ k ∈ Finset.range m, ((7 : ℝ) / 327680) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show 1 + (k + 1) - 2 = k by omega, show 1 + (k + 1) = k + 2 by omega, pow_add,
        show (7 : ℝ) / 327680 = (7 / 5) * (1 / 65536) by norm_num, mul_pow]
      ring
    have hgs : ∑ k ∈ Finset.range m, ((7 : ℝ) / 327680) ^ k ≤ 1 / (1 - 7 / 327680) := by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hr0 hr1
      rwa [← Finset.range_eq_Ico, pow_zero] at this
    rw [hgeo]
    norm_num
    nlinarith [hgs]

theorem numeric (α : ℝ) (hα : 19 / 12 ≤ α) :
    (7 / 5 + 49 / 25 * (1 / (1 - 7 / 327680)) : ℝ) ≤ 1973 / 1000 * ((7 : ℝ) / 5) ^ α := by
  have h1 : ((7 : ℝ) / 5) ^ ((19 : ℝ) / 12) ≤ ((7 : ℝ) / 5) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have hb : (0 : ℝ) ≤ ((7 : ℝ) / 5) ^ ((19 : ℝ) / 12) := by positivity
  have h2 : (7 / 5 + 49 / 25 * (1 / (1 - 7 / 327680)) : ℝ) / (1973 / 1000)
      ≤ ((7 : ℝ) / 5) ^ ((19 : ℝ) / 12) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hb (by norm_num : (12 : ℕ) ≠ 0)]
    rw [← Real.rpow_natCast (((7 : ℝ) / 5) ^ ((19 : ℝ) / 12)) 12, ← Real.rpow_mul (by norm_num),
      show ((19 : ℝ) / 12) * ((12 : ℕ) : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h3 := h2.trans h1
  rw [div_le_iff₀ (by norm_num)] at h3
  linarith


theorem rp (n : ℕ) (S : Finset ℕ) (x a : ℕ → ℕ → ℕ)
    (hS : ∀ i ∈ S, (∀ j ≤ n, x i j % 2 = 1) ∧ x i 0 < 2 * 3 ^ n ∧
        ∀ j < n, 0 < a i j ∧ 2 ^ a i j * x i j = 3 * x i (j+1) + 1)
    (hinj : Set.InjOn (fun i => x i 0) (↑S : Set ℕ)) :
    (∑ i ∈ S, ((7 : ℝ) / 5) ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - Real.log 3 / Real.log 2 * n) *
        ((1 : ℝ) / 65536) ^ (∑ j ∈ Finset.range n, (a i j - 2))) ≤ ((1973 : ℝ) / 1000) ^ n := by
  generalize hαdef : Real.log 3 / Real.log 2 = α
  have hα : (19 : ℝ) / 12 ≤ α := by
    rw [← hαdef, le_div_iff₀ (Real.log_pos one_lt_two)]
    have h1 : Real.log ((2 : ℝ) ^ 19) ≤ Real.log ((3 : ℝ) ^ 12) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hinj' : ∀ i ∈ S, ∀ i' ∈ S, (∀ j < n, a i j = a i' j) → i = i' := by
    intro i hi i' hi' hsame
    have hS1 := hS i hi
    have hS2 := hS i' hi'
    apply hinj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hi')
    show x i 0 = x i' 0
    exact eq_of_same n (x i) (x i') (a i)
      (fun j hj => (hS1.2.2 j hj).2)
      (fun j hj => by rw [hsame j hj]; exact (hS2.2.2 j hj).2)
      (hS1.1 0 (Nat.zero_le n)) (hS2.1 0 (Nat.zero_le n)) hS1.2.1 hS2.2.1
  have hb : ∀ i ∈ S, ∀ j < n, 1 ≤ a i j ∧ a i j ≤ S.sup (fun i => (Finset.range n).sup (a i)) := by
    intro i hi j hj
    refine ⟨((hS i hi).2.2 j hj).1, ?_⟩
    exact le_trans (Finset.le_sup (f := a i) (Finset.mem_range.mpr hj))
      (Finset.le_sup (f := fun i => (Finset.range n).sup (a i)) hi)
  have hsum_eq : (∑ i ∈ S, ((7 : ℝ) / 5) ^ ((∑ j ∈ Finset.range n, (a i j : ℝ)) - α * n) *
        ((1 : ℝ) / 65536) ^ (∑ j ∈ Finset.range n, (a i j - 2)))
      = ((((7 : ℝ) / 5) ^ α) ^ n)⁻¹ * ∑ i ∈ S, ∏ j ∈ Finset.range n,
          (((7 : ℝ) / 5) ^ (a i j) * ((1 : ℝ) / 65536) ^ (a i j - 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have e1 : (∑ j ∈ Finset.range n, (a i j : ℝ)) = ((∑ j ∈ Finset.range n, a i j : ℕ) : ℝ) :=
      (Nat.cast_sum (Finset.range n) (a i)).symm
    have e2 : ((7 : ℝ) / 5) ^ (α * (n : ℝ)) = (((7 : ℝ) / 5) ^ α) ^ n := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [Real.rpow_sub (by norm_num), e1, Real.rpow_natCast, e2, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_pow_eq_pow_sum, div_eq_inv_mul, mul_assoc, ← Finset.prod_mul_distrib]
  rw [hsum_eq]
  have hA := sum_le n (S.sup (fun i => (Finset.range n).sup (a i))) S a
    (fun k => ((7 : ℝ) / 5) ^ k * ((1 : ℝ) / 65536) ^ (k - 2)) (fun k => by positivity) hinj' hb
  have hB := geo (S.sup (fun i => (Finset.range n).sup (a i)))
  have hC := numeric α hα
  have hq0 : 0 < ((7 : ℝ) / 5) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  calc ((((7 : ℝ) / 5) ^ α) ^ n)⁻¹ * ∑ i ∈ S, ∏ j ∈ Finset.range n,
          (((7 : ℝ) / 5) ^ (a i j) * ((1 : ℝ) / 65536) ^ (a i j - 2))
      ≤ ((((7 : ℝ) / 5) ^ α) ^ n)⁻¹ * (∑ k ∈ Finset.Icc 1 (S.sup (fun i => (Finset.range n).sup (a i))),
          ((7 : ℝ) / 5) ^ k * ((1 : ℝ) / 65536) ^ (k - 2)) ^ n :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ ((((7 : ℝ) / 5) ^ α) ^ n)⁻¹ * ((1973 / 1000) * ((7 : ℝ) / 5) ^ α) ^ n := by
        gcongr
        exact hB.trans hC
    _ = ((1973 : ℝ) / 1000) ^ n := by
        rw [mul_pow, mul_comm (((1973 : ℝ) / 1000) ^ n), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]

end SRPAux

namespace SLEAux

theorem tangent (a x : ℝ) : (2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 * (x - a) ≤ (2 : ℝ) ^ x := by
  have e : (2 : ℝ) ^ x = (2 : ℝ) ^ a * (2 : ℝ) ^ (x - a) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have e2 : (2 : ℝ) ^ (x - a) = Real.exp (Real.log 2 * (x - a)) :=
    Real.rpow_def_of_pos (by norm_num) _
  have h := Real.add_one_le_exp (Real.log 2 * (x - a))
  have hp : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  rw [e, e2]
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

theorem jensen1 (R : Finset ℕ) (X : ℕ → ℝ) (L : ℝ) (hL : L ≤ ∑ i ∈ R, X i) (hR : 0 < R.card) :
    (R.card : ℝ) * (2 : ℝ) ^ (L / R.card) ≤ ∑ i ∈ R, (2 : ℝ) ^ (X i) := by
  have hP : (0 : ℝ) < R.card := by exact_mod_cast hR
  have h1 : ∑ i ∈ R, ((2 : ℝ) ^ (L / R.card) +
      (2 : ℝ) ^ (L / R.card) * Real.log 2 * (X i - L / R.card)) ≤ ∑ i ∈ R, (2 : ℝ) ^ (X i) :=
    Finset.sum_le_sum (fun i _ => tangent _ (X i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have hPa : (R.card : ℝ) * (L / R.card) = L := by field_simp
  have hs : 0 ≤ (2 : ℝ) ^ (L / R.card) * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have q1 : (2 : ℝ) ^ (L / R.card) * Real.log 2 * ((R.card : ℝ) * (L / R.card)) =
      (2 : ℝ) ^ (L / R.card) * Real.log 2 * L := by rw [hPa]
  have q2 := mul_nonneg hs (sub_nonneg.mpr hL)
  nlinarith [h1, q1, q2]

theorem jensen2 (R : Finset ℕ) (X : ℕ → ℝ) (T B C : ℝ) (hPT : (R.card : ℝ) ≤ T) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hL : -(B + C * (T - R.card)) ≤ ∑ i ∈ R, X i) :
    T * (2 : ℝ) ^ (-B / T) ≤ ∑ i ∈ R, (2 : ℝ) ^ (X i) + (1 + C) * (T - R.card) := by
  have hsum0 : 0 ≤ ∑ i ∈ R, (2 : ℝ) ^ (X i) := Finset.sum_nonneg (fun i _ => by positivity)
  by_cases hT : T = 0
  · have hc0 : (R.card : ℝ) = 0 := le_antisymm (hT ▸ hPT) (Nat.cast_nonneg _)
    rw [hT, hc0]
    simp only [zero_mul, sub_self, mul_zero, add_zero]
    exact hsum0
  have hT0 : 0 < T := lt_of_le_of_ne (le_trans (Nat.cast_nonneg _) hPT) (Ne.symm hT)
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = -B / T := ⟨_, rfl⟩
  rw [← ha_def]
  have ha : a ≤ 0 := by rw [ha_def]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hT0.le
  have hTa : T * a = -B := by rw [ha_def]; field_simp
  have h1 : ∑ i ∈ R, ((2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 * (X i - a)) ≤
      ∑ i ∈ R, (2 : ℝ) ^ (X i) :=
    Finset.sum_le_sum (fun i _ => tangent a (X i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have hzero := tangent a 0
  rw [Real.rpow_zero] at hzero
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpa1 : (2 : ℝ) ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ha
  have hpa0 : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs0 : 0 ≤ (2 : ℝ) ^ a * Real.log 2 := mul_nonneg hpa0.le hl0
  have hs1 : (2 : ℝ) ^ a * Real.log 2 ≤ 1 := by
    calc (2 : ℝ) ^ a * Real.log 2 ≤ 1 * 1 := mul_le_mul hpa1 hlog2 hl0 zero_le_one
      _ = 1 := by ring
  have q1 : 0 ≤ (T - R.card) * (1 - (2 : ℝ) ^ a + (2 : ℝ) ^ a * Real.log 2 * a) :=
    mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ C * (T - R.card) * (1 - (2 : ℝ) ^ a * Real.log 2) :=
    mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  have q3 : 0 ≤ (2 : ℝ) ^ a * Real.log 2 * (∑ i ∈ R, X i - (-(B + C * (T - R.card)))) :=
    mul_nonneg hs0 (by linarith)
  have q4 : (2 : ℝ) ^ a * Real.log 2 * (T * a) = (2 : ℝ) ^ a * Real.log 2 * (-B) := by rw [hTa]
  nlinarith [h1, q1, q2, q3, q4]

theorem chain (n : ℕ) (y b : ℕ → ℕ) (h : ∀ j < n, 2 ^ b j * y j = 3 * y (j + 1) + 1) :
    3 ^ n * y n ≤ 2 ^ (∑ j ∈ Finset.range n, b j) * y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have hn := h n (by omega)
    calc 3 ^ (n + 1) * y (n + 1) = 3 ^ n * (3 * y (n + 1)) := by ring
      _ ≤ 3 ^ n * (2 ^ b n * y n) := by rw [hn]; exact Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ b n * (3 ^ n * y n) := by ring
      _ ≤ 2 ^ b n * (2 ^ (∑ j ∈ Finset.range n, b j) * y 0) := Nat.mul_le_mul_left _ ih'
      _ = 2 ^ (∑ j ∈ Finset.range (n + 1), b j) * y 0 := by
          rw [Finset.sum_range_succ, pow_add]; ring

theorem core (K : ℕ) (x a : ℕ → ℕ) (hinj : Set.InjOn x (Set.Iio K))
    (hodd : ∀ i < K, x i % 2 = 1)
    (hstep : ∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (n Y : ℕ) (hY : 0 < Y) (hY2 : Y < 2 * 3 ^ n)
    (R : Finset ℕ) (hR : ∀ i ∈ R, i < K ∧ x i ≤ Y ∧ n ≤ i) :
    ∃ X : ℕ → ℝ, (∑ i ∈ R, (2 : ℝ) ^ (X i) ≤ ((1973 : ℝ) / 1000) ^ n) ∧
      -(Real.log (7 / 5) / Real.log 2 * (Real.log Y / Real.log 2) *
          ((((Finset.range K).filter fun i => x i ≤ Y).card : ℝ) - R.card)) -
        16 * ((∑ i ∈ R, ∑ j ∈ Finset.range n, (a (i - 1 - j) - 2) : ℕ) : ℝ) ≤ ∑ i ∈ R, X i := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (7 / 5) / Real.log 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Real.log Y / Real.log 2 := ⟨_, rfl⟩
  rw [← hc, ← hN]
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le
  have hN0 : 0 ≤ N := by
    rw [hN]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hY)) hlog2.le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ k, ℓ k = Real.log (x k) / Real.log 2 := ⟨_, fun k => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ k, H k = min (ℓ k) N := ⟨_, fun k => rfl⟩
  have hpath : ∀ i ∈ R, (∀ j ≤ n, x (i - j) % 2 = 1) ∧ x (i - 0) < 2 * 3 ^ n ∧
      ∀ j < n, 0 < a (i - 1 - j) ∧ 2 ^ a (i - 1 - j) * x (i - j) = 3 * x (i - (j + 1)) + 1 := by
    intro i hi
    obtain ⟨hiK, hxY, hni⟩ := hR i hi
    refine ⟨fun j _ => hodd _ (by omega), ?_, fun j hj => ?_⟩
    · rw [Nat.sub_zero]; exact lt_of_le_of_lt hxY hY2
    · have h1 := hstep (i - 1 - j) (by omega)
      rw [show i - 1 - j + 1 = i - j by omega] at h1
      rw [show i - (j + 1) = i - 1 - j by omega]
      exact h1
  refine ⟨fun i => c * (H (i - n) - ℓ i) +
    (-16) * ((∑ j ∈ Finset.range n, (a (i - 1 - j) - 2) : ℕ) : ℝ), ?_, ?_⟩
  · have hrp := SRPAux.rp n R (fun i j => x (i - j)) (fun i j => a (i - 1 - j)) hpath (by
      intro i hi i' hi' heq
      simp only [Nat.sub_zero] at heq
      exact hinj (Set.mem_Iio.mpr (hR i hi).1) (Set.mem_Iio.mpr (hR i' hi').1) heq)
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hrp
    show (2 : ℝ) ^ (c * (H (i - n) - ℓ i) +
        (-16) * ((∑ j ∈ Finset.range n, (a (i - 1 - j) - 2) : ℕ) : ℝ)) ≤
      ((7 : ℝ) / 5) ^ ((∑ j ∈ Finset.range n, (a (i - 1 - j) : ℝ)) - Real.log 3 / Real.log 2 * n) *
        ((1 : ℝ) / 65536) ^ (∑ j ∈ Finset.range n, (a (i - 1 - j) - 2))
    obtain ⟨hiK, hxY, hni⟩ := hR i hi
    have hch := chain n (fun j => x (i - j)) (fun j => a (i - 1 - j))
      (fun j hj => ((hpath i hi).2.2 j hj).2)
    simp only [Nat.sub_zero] at hch
    have hx0 : (0 : ℝ) < x i := by
      have := hodd i hiK; exact_mod_cast (show 0 < x i by omega)
    have hxn : (0 : ℝ) < x (i - n) := by
      have := hodd (i - n) (by omega); exact_mod_cast (show 0 < x (i - n) by omega)
    have hchR : (3 : ℝ) ^ n * x (i - n) ≤ (2 : ℝ) ^ (∑ j ∈ Finset.range n, a (i - 1 - j)) * x i := by
      exact_mod_cast hch
    have hlogs := Real.log_le_log (by positivity) hchR
    rw [Real.log_mul (by positivity) hxn.ne', Real.log_mul (by positivity) hx0.ne', Real.log_pow,
      Real.log_pow] at hlogs
    have hexp : H (i - n) - ℓ i ≤
        (∑ j ∈ Finset.range n, (a (i - 1 - j) : ℝ)) - Real.log 3 / Real.log 2 * n := by
      have hH1 : H (i - n) ≤ ℓ (i - n) := by rw [hH]; exact min_le_left _ _
      rw [← Nat.cast_sum]
      have key : Real.log (x (i - n)) - Real.log (x i) ≤
          ((∑ j ∈ Finset.range n, a (i - 1 - j) : ℕ) : ℝ) * Real.log 2 - n * Real.log 3 := by
        linarith
      have e1 : ℓ (i - n) - ℓ i = (Real.log (x (i - n)) - Real.log (x i)) / Real.log 2 := by
        rw [hℓ, hℓ]; ring
      have e2 : ((∑ j ∈ Finset.range n, a (i - 1 - j) : ℕ) : ℝ) - Real.log 3 / Real.log 2 * n =
          (((∑ j ∈ Finset.range n, a (i - 1 - j) : ℕ) : ℝ) * Real.log 2 - n * Real.log 3) /
            Real.log 2 := by
        field_simp
      have h3 := div_le_div_of_nonneg_right key hlog2.le
      rw [← e1, ← e2] at h3
      linarith
    have hpow2 : ∀ r : ℝ, (2 : ℝ) ^ (c * r) = ((7 : ℝ) / 5) ^ r := by
      intro r
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hc,
        show Real.log 2 * (Real.log (7 / 5) / Real.log 2) = Real.log (7 / 5) by field_simp]
      exact Real.exp_log (by norm_num)
    have hpow16 : (2 : ℝ) ^ ((-16 : ℝ) * ((∑ j ∈ Finset.range n, (a (i - 1 - j) - 2) : ℕ) : ℝ)) =
        ((1 : ℝ) / 65536) ^ (∑ j ∈ Finset.range n, (a (i - 1 - j) - 2)) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      congr 1
      rw [Real.rpow_neg (by norm_num), show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hpow16]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← hpow2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hexp hc0)
  · obtain ⟨L, hLdef⟩ : ∃ L : Finset ℕ, L = (Finset.range K).filter fun i => x i ≤ Y :=
      ⟨_, rfl⟩
    rw [← hLdef]
    have hmemL : ∀ k, k ∈ L ↔ k < K ∧ x k ≤ Y := by
      intro k; rw [hLdef, Finset.mem_filter, Finset.mem_range]
    have hRL : R ⊆ L := by
      intro i hi
      exact (hmemL i).mpr ⟨(hR i hi).1, (hR i hi).2.1⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ k, φ k = H k - N := ⟨_, fun k => rfl⟩
    have hℓ0 : ∀ k < K, 0 ≤ ℓ k := by
      intro k hk
      rw [hℓ]
      have h1 : (1 : ℝ) ≤ x k := by
        have := hodd k hk; exact_mod_cast (show 1 ≤ x k by omega)
      exact div_nonneg (Real.log_nonneg h1) hlog2.le
    have hφle : ∀ k, φ k ≤ 0 := fun k => by rw [hφ, hH]; linarith [min_le_right (ℓ k) N]
    have hφL : ∀ k ∈ L, -N ≤ φ k := by
      intro k hk
      have hkK := ((hmemL k).mp hk).1
      rw [hφ, hH]
      have := le_min (hℓ0 k hkK) hN0
      linarith
    have hφout : ∀ k < K, k ∉ L → φ k = 0 := by
      intro k hk hkL
      have hxk : Y < x k := by
        by_contra hcon
        push_neg at hcon
        exact hkL ((hmemL k).mpr ⟨hk, hcon⟩)
      rw [hφ, hH]
      have hNl : N ≤ ℓ k := by
        rw [hℓ, hN]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hY)
          (by exact_mod_cast hxk.le)) hlog2.le
      rw [min_eq_right hNl]
      ring
    have hHR : ∀ i ∈ R, ℓ i = φ i + N := by
      intro i hi
      rw [hφ, hH]
      have hl : ℓ i ≤ N := by
        rw [hℓ, hN]
        have h1 : (0 : ℝ) < x i := by
          have := hodd i (hR i hi).1; exact_mod_cast (show 0 < x i by omega)
        exact div_le_div_of_nonneg_right (Real.log_le_log h1 (by exact_mod_cast (hR i hi).2.1))
          hlog2.le
      rw [min_eq_left hl]
      ring
    have hinjC : Set.InjOn (fun i => i - n) ↑R := by
      intro i hi i' hi' h
      have h1 := (hR i hi).2.2
      have h2 := (hR i' hi').2.2
      simp only at h
      omega
    have hsumC : ∑ i ∈ R, φ (i - n) = ∑ j ∈ R.image (fun i => i - n), φ j :=
      (Finset.sum_image hinjC).symm
    have hCK : ∀ j ∈ R.image (fun i => i - n), j < K := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have := (hR i hi).1
      omega
    have h1 : ∑ j ∈ L, φ j ≤ ∑ j ∈ R.image (fun i => i - n), φ j := by
      have e : ∑ j ∈ R.image (fun i => i - n), φ j =
          ∑ j ∈ R.image (fun i => i - n) ∩ L, φ j := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro j hj hj'
        apply hφout j (hCK j hj)
        intro hjL
        exact hj' (Finset.mem_inter.mpr ⟨hj, hjL⟩)
      have e2 := Finset.sum_inter_add_sum_sdiff L (R.image (fun i => i - n)) φ
      have hneg : ∑ j ∈ L \ R.image (fun i => i - n), φ j ≤ 0 :=
        Finset.sum_nonpos (fun j _ => hφle j)
      rw [e, Finset.inter_comm]
      linarith
    have h2 : ∑ i ∈ R, φ i - N * ((L.card : ℝ) - R.card) ≤ ∑ j ∈ L, φ j := by
      have e := Finset.sum_sdiff hRL (f := φ)
      have hcd : ((L \ R).card : ℝ) = L.card - R.card := by
        rw [Finset.card_sdiff_of_subset hRL, Nat.cast_sub (Finset.card_le_card hRL)]
      have hb : ∑ j ∈ L \ R, (-N) ≤ ∑ j ∈ L \ R, φ j :=
        Finset.sum_le_sum (fun j hj => hφL j (Finset.mem_sdiff.mp hj).1)
      rw [Finset.sum_const, nsmul_eq_mul, hcd] at hb
      linarith
    have hdrift : -(N * ((L.card : ℝ) - R.card)) ≤ ∑ i ∈ R, (H (i - n) - ℓ i) := by
      have e3 : ∑ i ∈ R, (H (i - n) - ℓ i) = ∑ i ∈ R, φ (i - n) - ∑ i ∈ R, φ i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hHR i hi, hφ (i - n)]
        ring
      rw [e3, hsumC]
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum]
    have := mul_le_mul_of_nonneg_left hdrift hc0
    linarith

theorem c_le_half : Real.log (7 / 5) / Real.log 2 ≤ 1 / 2 := by
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  have h := Real.log_le_log (by norm_num) (by norm_num : ((7 : ℝ) / 5) ^ 2 ≤ 2)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

end SLEAux

theorem Conjectures.Collatz.ShellCleanEntropy : (by
  classical
  exact (let arc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      0 < K ∧ Set.InjOn x (Set.Iio K) ∧ (∀ i < K, x i % 2 = 1) ∧
      (∀ i < K - 1, 0 < a i ∧ 2 ^ a i * x (i+1) = 3 * x i + 1);
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
    ∀ (n Y : ℕ), 0 < n → 0 < Y → Y < 2 * 3 ^ n →
    let V := ((Finset.range K).filter fun i => x i ≤ Y).card;
    let J := (Finset.range (K - 1)).filter fun j =>
      ∃ i < K, j < i ∧ i ≤ j + n ∧ x i ≤ Y;
    let b := (J.filter fun j => 3 ≤ a j).card;
    let P := V - (n + n * b);
    (P : ℝ) * (2 : ℝ) ^ (-((1 : ℝ) + (8 : ℝ) / 5 * n) * (V - P : ℝ) / (2 * P)) ≤
      ((1973 : ℝ) / 1000) ^ n)) := by
  classical
  dsimp only
  intro K x a harc n Y hn hY hY2
  obtain ⟨hK, hinj, hodd, hstep⟩ := harc
  set L := (Finset.range K).filter fun i => x i ≤ Y with hL
  set J := (Finset.range (K - 1)).filter fun j => ∃ i < K, j < i ∧ i ≤ j + n ∧ x i ≤ Y with hJ
  set Jb := J.filter fun j => 3 ≤ a j with hJb
  set P := L.card - (n + n * Jb.card) with hP
  set G := L.filter (fun i => n ≤ i ∧ ∀ j < n, a (i - 1 - j) ≤ 2) with hG
  have hGL : G ⊆ L := Finset.filter_subset _ _
  have hbad : (L \ G).card ≤ n + n * Jb.card := by
    have hsub : L \ G ⊆ Finset.range n ∪ Jb.biUnion (fun k => Finset.Ioc k (k + n)) := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      obtain ⟨hiL, hiG⟩ := hi
      have hiL' := hiL
      rw [hL, Finset.mem_filter, Finset.mem_range] at hiL'
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
      by_cases hni : i < n
      · left
        exact hni
      · right
        have hnot : ¬ ∀ j < n, a (i - 1 - j) ≤ 2 := by
          intro hall
          exact hiG (by rw [hG, Finset.mem_filter]; exact ⟨hiL, by omega, hall⟩)
        push_neg at hnot
        obtain ⟨j, hj, haj⟩ := hnot
        refine ⟨i - 1 - j, ?_, ?_⟩
        · rw [hJb, Finset.mem_filter, hJ, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨by omega, i, hiL'.1, by omega, by omega, hiL'.2⟩, by omega⟩
        · rw [Finset.mem_Ioc]
          omega
    calc (L \ G).card
        ≤ (Finset.range n ∪ Jb.biUnion (fun k => Finset.Ioc k (k + n))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range n).card + (Jb.biUnion (fun k => Finset.Ioc k (k + n))).card :=
          Finset.card_union_le _ _
      _ ≤ n + ∑ k ∈ Jb, (Finset.Ioc k (k + n)).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ = n + n * Jb.card := by
          simp only [Nat.card_Ioc, Nat.add_sub_cancel_left, Finset.sum_const, smul_eq_mul]
          ring
  have hPG : P ≤ G.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hGL
    omega
  obtain ⟨R, hRG, hRcard⟩ := Finset.exists_subset_card_eq hPG
  have hRL : R ⊆ L := hRG.trans hGL
  have hR : ∀ i ∈ R, i < K ∧ x i ≤ Y ∧ n ≤ i := by
    intro i hi
    have hiG := hRG hi
    rw [hG, Finset.mem_filter, hL, Finset.mem_filter, Finset.mem_range] at hiG
    exact ⟨hiG.1.1, hiG.1.2, hiG.2.1⟩
  have hR2 : ∀ i ∈ R, ∀ j < n, a (i - 1 - j) ≤ 2 := by
    intro i hi
    have hiG := hRG hi
    rw [hG, Finset.mem_filter] at hiG
    exact hiG.2.2
  obtain ⟨X, hX1, hX2⟩ := SLEAux.core K x a hinj hodd hstep n Y hY hY2 R hR
  rw [← hL] at hX2
  have hE0 : (∑ i ∈ R, ∑ j ∈ Finset.range n, (a (i - 1 - j) - 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have := hR2 i hi j hj
    omega
  rw [hE0] at hX2
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hX2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (7 / 5) / Real.log 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Real.log Y / Real.log 2 := ⟨_, rfl⟩
  rw [← hc, ← hN] at hX2
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le
  have hc2 : c ≤ 1 / 2 := by rw [hc]; exact SLEAux.c_le_half
  have hN0 : 0 ≤ N := by
    rw [hN]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hY)) hlog2.le
  have hN2 : N ≤ 1 + 8 / 5 * n := by
    rw [hN, div_le_iff₀ hlog2]
    have hY3 : (Y : ℝ) ≤ 2 * 3 ^ n := by exact_mod_cast hY2.le
    have h5 := Real.log_le_log (by exact_mod_cast hY) hY3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h5
    have h35 : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
      have h6 := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 ≤ 2 ^ 8)
      rw [Real.log_pow, Real.log_pow] at h6
      push_cast at h6
      linarith
    have h7 := mul_le_mul_of_nonneg_left h35 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith
  have hcN : c * N ≤ (1 + 8 / 5 * n) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc2 hN0]
  rw [← hRcard]
  by_cases hP0 : R.card = 0
  · rw [hP0]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have hRpos : 0 < R.card := Nat.pos_of_ne_zero hP0
  have hJ1 := SLEAux.jensen1 R X _ hX2 hRpos
  have hPpos : (0 : ℝ) < R.card := by exact_mod_cast hRpos
  have hVP : 0 ≤ (L.card : ℝ) - R.card := by
    have : (R.card : ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hRL
    linarith
  have hexp : -((1 : ℝ) + 8 / 5 * n) * ((L.card : ℝ) - R.card) / (2 * R.card) ≤
      -(c * N * ((L.card : ℝ) - R.card)) / R.card := by
    rw [div_le_div_iff₀ (by positivity) hPpos]
    nlinarith [mul_le_mul_of_nonneg_right hcN (mul_nonneg hVP hPpos.le)]
  calc (R.card : ℝ) * (2 : ℝ) ^ (-((1 : ℝ) + 8 / 5 * n) * ((L.card : ℝ) - R.card) / (2 * R.card))
      ≤ (R.card : ℝ) * (2 : ℝ) ^ (-(c * N * ((L.card : ℝ) - R.card)) / R.card) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          hPpos.le
    _ ≤ ∑ i ∈ R, (2 : ℝ) ^ (X i) := hJ1
    _ ≤ ((1973 : ℝ) / 1000) ^ n := hX1
