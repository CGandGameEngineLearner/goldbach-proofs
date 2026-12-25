import Mathlib

namespace Conjectures.Goldbach.RoughQuadraticWeylDifferencingAndMinorArcSumHelpers

private noncomputable def eAdd (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private noncomputable def dInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

private noncomputable def gCap (M : ℕ) (t : ℝ) : ℝ :=
  if dInt t = 0 then (M : ℝ) else min (M : ℝ) (1 / (2 * dInt t))

private lemma dInt_nonneg (t : ℝ) : 0 ≤ dInt t := abs_nonneg _

private lemma dInt_le_half (t : ℝ) : dInt t ≤ 1 / 2 := abs_sub_round t

private lemma dInt_le_abs_sub_int (t : ℝ) (k : ℤ) : dInt t ≤ |t - (k : ℝ)| := by
  unfold dInt
  by_cases h : k = round t
  · subst h; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (round t : ℝ)| := by
      have : (1 : ℤ) ≤ |k - round t| := Int.one_le_abs (sub_ne_zero.mpr h)
      exact_mod_cast this
    have h2 : |(k : ℝ) - (round t : ℝ)| ≤ |t - (k : ℝ)| + |t - (round t : ℝ)| := by
      have := abs_sub (t - (round t : ℝ)) (t - (k : ℝ))
      simp only [sub_sub_sub_cancel_left] at this
      linarith
    have h3 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    linarith

private lemma dInt_add_int (t : ℝ) (k : ℤ) : dInt (t + (k : ℝ)) = dInt t := by
  apply le_antisymm
  · calc dInt (t + (k : ℝ)) ≤ |t + (k : ℝ) - ((round t + k : ℤ) : ℝ)| :=
          dInt_le_abs_sub_int _ _
      _ = |t - (round t : ℝ)| := by push_cast; ring_nf
  · calc dInt t ≤ |t - ((round (t + (k : ℝ)) - k : ℤ) : ℝ)| :=
          dInt_le_abs_sub_int _ _
      _ = |t + (k : ℝ) - (round (t + (k : ℝ)) : ℝ)| := by push_cast; ring_nf

private lemma dInt_sub_ge (x y : ℝ) : dInt x - |y| ≤ dInt (x + y) := by
  have h := dInt_le_abs_sub_int x (round (x + y))
  have htri : |x - (round (x + y) : ℝ)| ≤ |x + y - (round (x + y) : ℝ)| + |y| := by
    have := abs_add_le (x + y - (round (x + y) : ℝ)) (-y)
    rw [abs_neg] at this
    have heq : x + y - (round (x + y) : ℝ) + -y = x - (round (x + y) : ℝ) := by ring
    rwa [heq] at this
  unfold dInt at h ⊢
  linarith

private lemma dInt_int_div (m : ℤ) (q : ℕ) (hq : 0 < q) :
    dInt ((m : ℝ) / (q : ℝ)) =
      ((min (m.emod (q : ℤ)).toNat (q - (m.emod (q : ℤ)).toNat) : ℕ) : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set r : ℤ := m.emod (q : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by exact_mod_cast hq.ne')
  have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hq)
  set u : ℕ := r.toNat
  have hu_eq : (u : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hu_lt : u < q := by omega
  have hm_eq : (m : ℝ) / (q : ℝ) = (u : ℝ) / (q : ℝ) + ((m.ediv (q : ℤ) : ℤ) : ℝ) := by
    have hdiv : m = r + (q : ℤ) * m.ediv (q : ℤ) := by
      have := Int.emod_add_mul_ediv m (q : ℤ)
      exact this.symm
    have hdivR : (m : ℝ) = (u : ℝ) + (q : ℝ) * ((m.ediv (q : ℤ) : ℤ) : ℝ) := by
      have : (m : ℝ) = (r : ℝ) + (q : ℝ) * ((m.ediv (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdiv
      rw [← hu_eq] at this
      exact_mod_cast this
    field_simp [hqR.ne']
    linarith
  rw [hm_eq, dInt_add_int]
  set t : ℕ := min u (q - u)
  have ht_le : (t : ℝ) / (q : ℝ) ≤ 1 / 2 := by
    have : 2 * t ≤ q := by omega
    have h2 : (2 : ℝ) * (t : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
    rw [div_le_div_iff₀ hqR (by norm_num : (0 : ℝ) < 2)]
    linarith
  apply le_antisymm
  · by_cases h : u ≤ q - u
    · have ht : t = u := min_eq_left h
      rw [ht]
      calc dInt ((u : ℝ) / (q : ℝ)) ≤ |(u : ℝ) / (q : ℝ) - ((0 : ℤ) : ℝ)| :=
            dInt_le_abs_sub_int _ 0
        _ = (u : ℝ) / (q : ℝ) := by simp [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hqR.le)]
    · have ht : t = q - u := min_eq_right (by omega)
      rw [ht]
      calc dInt ((u : ℝ) / (q : ℝ)) ≤ |(u : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ)| :=
            dInt_le_abs_sub_int _ 1
        _ = ((q - u : ℕ) : ℝ) / (q : ℝ) := by
            push_cast [Nat.cast_sub hu_lt.le]
            rw [show (u : ℝ) / (q : ℝ) - 1 = -(((q : ℝ) - (u : ℝ)) / (q : ℝ)) by
              field_simp [hqR.ne']; ring]
            rw [abs_neg, abs_of_nonneg (div_nonneg (by
              exact sub_nonneg.mpr (by exact_mod_cast hu_lt.le)) hqR.le)]
  · set k : ℤ := round ((u : ℝ) / (q : ℝ))
    have hk_bound : |((u : ℝ) / (q : ℝ)) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hk_cases : k = 0 ∨ k = 1 := by
      have h0 : -(1 / 2 : ℝ) ≤ (u : ℝ) / (q : ℝ) - (k : ℝ) := (abs_le.mp hk_bound).1
      have h1 : (u : ℝ) / (q : ℝ) - (k : ℝ) ≤ 1 / 2 := (abs_le.mp hk_bound).2
      have hu0 : (0 : ℝ) ≤ (u : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqR.le
      have hu1 : (u : ℝ) / (q : ℝ) < 1 := by
        rw [div_lt_one hqR]; exact_mod_cast hu_lt
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : (k : ℝ) < 2 := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have : k < (2 : ℤ) := by exact_mod_cast hk_lt
      omega
    rcases hk_cases with hk0 | hk1
    · unfold dInt
      have ht : (t : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.min_le_left u (q - u)
      have hround : round ((u : ℝ) / (q : ℝ)) = 0 := hk0
      rw [hround]
      have : |(u : ℝ) / (q : ℝ) - ((0 : ℤ) : ℝ)| = (u : ℝ) / (q : ℝ) := by
        simp [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hqR.le)]
      rw [this]
      exact div_le_div_of_nonneg_right ht hqR.le
    · unfold dInt
      have ht : (t : ℝ) ≤ ((q - u : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_right u (q - u)
      have hround : round ((u : ℝ) / (q : ℝ)) = 1 := hk1
      rw [hround]
      have : |(u : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ)| = ((q - u : ℕ) : ℝ) / (q : ℝ) := by
        push_cast [Nat.cast_sub hu_lt.le]
        rw [show (u : ℝ) / (q : ℝ) - 1 = -(((q : ℝ) - (u : ℝ)) / (q : ℝ)) by
          field_simp [hqR.ne']; ring]
        rw [abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hu_lt.le)) hqR.le)]
      rw [this]
      exact div_le_div_of_nonneg_right ht hqR.le

private lemma eAdd_add (s t : ℝ) : eAdd (s + t) = eAdd s * eAdd t := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eAdd_zero : eAdd 0 = 1 := by simp [eAdd]

private lemma eAdd_int (k : ℤ) : eAdd (k : ℝ) = 1 := by
  unfold eAdd
  have : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma norm_eAdd (t : ℝ) : ‖eAdd t‖ = 1 := by
  unfold eAdd
  have : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma conj_eAdd (t : ℝ) : starRingEnd ℂ (eAdd t) = eAdd (-t) := by
  unfold eAdd
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private lemma norm_eAdd_sub_one_ge (t : ℝ) : 4 * dInt t ≤ ‖eAdd t - 1‖ := by
  have ht : eAdd t = eAdd (t - (round t : ℝ)) := by
    have := eAdd_add (t - (round t : ℝ)) (round t : ℝ)
    rw [sub_add_cancel, eAdd_int, mul_one] at this
    exact this
  rw [ht]
  set x : ℝ := t - (round t : ℝ)
  have hx_abs : |x| = dInt t := rfl
  have hx_le : |x| ≤ 1 / 2 := abs_sub_round t
  have hnorm : ‖eAdd x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
    have h1 : eAdd x - 1 = eAdd (x / 2) * (eAdd (x / 2) - eAdd (-(x / 2))) := by
      rw [mul_sub, ← eAdd_add, ← eAdd_add]
      rw [show x / 2 + x / 2 = x by ring, show x / 2 + -(x / 2) = 0 by ring, eAdd_zero]
    have h2 : eAdd (x / 2) - eAdd (-(x / 2)) = 2 * Complex.I * ↑(Real.sin (Real.pi * x)) := by
      unfold eAdd
      have ha : 2 * Real.pi * Complex.I * ((x / 2 : ℝ) : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : 2 * Real.pi * Complex.I * ((-(x / 2) : ℝ) : ℂ) = ((-Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [show -Real.pi * x = -(Real.pi * x) by ring, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, norm_mul, norm_eAdd, one_mul, h2, norm_mul, norm_mul]
    simp only [Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    have hpi : 0 ≤ Real.pi * |x| := by positivity
    have hpi2 : Real.pi * |x| ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hnn : 0 ≤ Real.sin (Real.pi * |x|) := Real.sin_nonneg_of_nonneg_of_le_pi hpi hpi2
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hnn ⊢; exact abs_of_nonneg hnn
    · rw [abs_of_neg (lt_of_not_ge hx)] at hnn ⊢
      rw [show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg] at hnn ⊢
      rw [abs_of_nonpos (by linarith)]
  rw [hsin_eq]
  have hjordan : 2 / Real.pi * (Real.pi * |x|) ≤ Real.sin (Real.pi * |x|) := by
    apply Real.mul_le_sin
    · positivity
    · nlinarith [Real.pi_pos]
  have : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
    field_simp [Real.pi_ne_zero]
  rw [this, hx_abs] at hjordan
  rw [hx_abs]
  linarith

private lemma gCap_nonneg (M : ℕ) (t : ℝ) : 0 ≤ gCap M t := by
  unfold gCap
  split_ifs with h
  · positivity
  · apply le_min (Nat.cast_nonneg _)
    have : 0 < dInt t := lt_of_le_of_ne (dInt_nonneg t) (Ne.symm h)
    positivity

private lemma gCap_le_M (M : ℕ) (t : ℝ) : gCap M t ≤ (M : ℝ) := by
  unfold gCap
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma gCap_mono_M {L M : ℕ} (h : L ≤ M) (t : ℝ) : gCap L t ≤ gCap M t := by
  unfold gCap
  have hLM : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
  split_ifs
  · exact hLM
  · exact min_le_min_right _ hLM

private lemma norm_geom_eAdd_le (L : ℕ) (t : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 L, eAdd (t * (m : ℝ))‖ ≤ gCap L t := by
  have htriv : ‖∑ m ∈ Finset.Icc 1 L, eAdd (t * (m : ℝ))‖ ≤ (L : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 L, eAdd (t * (m : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc 1 L, ‖eAdd (t * (m : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc 1 L, (1 : ℝ) := by simp [norm_eAdd]
      _ = (L : ℝ) := by simp
  unfold gCap
  split_ifs with h0
  · exact htriv
  · apply le_min htriv
    have hd_pos : 0 < dInt t := lt_of_le_of_ne (dInt_nonneg t) (Ne.symm h0)
    have hden_ge : 4 * dInt t ≤ ‖eAdd t - 1‖ := norm_eAdd_sub_one_ge t
    have hden_pos : 0 < ‖eAdd t - 1‖ := by linarith
    have hne : eAdd t ≠ 1 := by
      intro heq
      rw [heq, sub_self, norm_zero] at hden_pos
      exact lt_irrefl 0 hden_pos
    have hsum : ∑ m ∈ Finset.Icc 1 L, eAdd (t * (m : ℝ)) =
        eAdd t * ∑ k ∈ Finset.range L, (eAdd t) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm; omega
      · intro k hk; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hpow : ∀ n : ℕ, (eAdd t) ^ n = eAdd (t * (n : ℝ)) := by
          intro n; induction n with
          | zero => simp [eAdd_zero]
          | succ n ih => rw [pow_succ, ih, ← eAdd_add]; congr 1; push_cast; ring
        rw [hpow (m - 1), ← eAdd_add]
        congr 1
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hm.1)
        rw [← this]; ring
    rw [hsum, norm_mul, norm_eAdd, one_mul, geom_sum_eq hne, norm_div]
    have hnum : ‖(eAdd t) ^ L - 1‖ ≤ 2 := by
      calc ‖(eAdd t) ^ L - 1‖ ≤ ‖(eAdd t) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp [norm_pow, norm_eAdd]
        _ = 2 := by norm_num
    calc ‖(eAdd t) ^ L - 1‖ / ‖eAdd t - 1‖
        ≤ 2 / (4 * dInt t) := by
          apply div_le_div₀ (by norm_num) hnum (by positivity) hden_ge
      _ = 1 / (2 * dInt t) := by field_simp [hd_pos.ne']; ring

private lemma part_a (M : ℕ) (α : ℝ) (_hM : 1 ≤ M) :
    ‖∑ m ∈ Finset.Icc 1 M, eAdd (2 * α * ((m : ℝ) ^ 2))‖ ^ 2 ≤
      (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (M - 1), gCap M (4 * α * (h : ℝ)) := by
  set S : ℂ := ∑ m ∈ Finset.Icc 1 M, eAdd (2 * α * ((m : ℝ) ^ 2))
  have hnorm_sq : (‖S‖ ^ 2 : ℝ) =
      ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
        (eAdd (2 * α * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2))).re := by
    have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : S * starRingEnd ℂ S =
        ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
          eAdd (2 * α * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2)) := by
      simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      rw [conj_eAdd, ← eAdd_add]; congr 1; ring
    have hre := congrArg Complex.re (h1.trans h2)
    have hleft : (((‖S‖ ^ 2 : ℝ) : ℂ)).re = ‖S‖ ^ 2 := Complex.ofReal_re _
    rw [hleft] at hre
    simpa [Complex.re_sum] using hre
  rw [hnorm_sq]
  -- Split each pair (m₁, m₂) into m₁ = m₂, m₁ < m₂, m₂ < m₁
  set f : ℕ → ℕ → ℝ := fun m₁ m₂ => (eAdd (2 * α * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2))).re
  have hsym : ∀ m₁ m₂, f m₁ m₂ = f m₂ m₁ := by
    intro m₁ m₂
    simp only [f]
    have : 2 * α * ((m₂ : ℝ) ^ 2 - (m₁ : ℝ) ^ 2) = -(2 * α * ((m₁ : ℝ) ^ 2 - (m₂ : ℝ) ^ 2)) := by ring
    rw [this, ← conj_eAdd, Complex.conj_re]
  have hdiag : ∀ m, f m m = 1 := by
    intro m; simp [f, eAdd_zero]
  have hsplit : ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M, f m₁ m₂ =
      (∑ m ∈ Finset.Icc 1 M, f m m) +
      2 * ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.sum_product']
    set P := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
    set P_eq := P.filter (fun p => p.1 = p.2)
    set P_lt := P.filter (fun p => p.1 < p.2)
    set P_gt := P.filter (fun p => p.2 < p.1)
    have hdisj1 : Disjoint P_eq P_lt := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hdisj2 : Disjoint (P_eq ∪ P_lt) P_gt := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [P_eq, P_lt, P_gt, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      omega
    have hunion : P = P_eq ∪ P_lt ∪ P_gt := by
      ext p; simp only [P_eq, P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · left; right; exact ⟨hp, h⟩
        · left; left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
      · intro hp; rcases hp with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have h_eq : ∑ p ∈ P_eq, f p.1 p.2 = ∑ m ∈ Finset.Icc 1 M, f m m := by
      refine Finset.sum_nbij' (fun p => p.1) (fun m => (m, m)) ?_ ?_ ?_ ?_ ?_
      · intro p hp; simp only [P_eq, P, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro m hm; simp only [P_eq, P, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hm, hm⟩, trivial⟩
      · intro p hp; simp only [P_eq, Finset.mem_filter] at hp; exact Prod.ext rfl (by dsimp; exact hp.2)
      · intro m _; rfl
      · intro p hp; simp only [P_eq, Finset.mem_filter] at hp; simp [hp.2]
    have h_gt : ∑ p ∈ P_gt, f p.1 p.2 = ∑ p ∈ P_lt, f p.1 p.2 := by
      refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp; simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p hp; simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p _; simp
      · intro p _; simp
      · intro p _; exact hsym p.1 p.2
    rw [h_eq, h_gt]; ring
  change ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M, f m₁ m₂ ≤ _
  rw [hsplit]
  have hdiag_sum : ∑ m ∈ Finset.Icc 1 M, f m m = (M : ℝ) := by simp [hdiag]
  rw [hdiag_sum]
  gcongr
  set P_lt := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 < p.2)
  have hreidx : ∑ p ∈ P_lt, f p.1 p.2 =
      ∑ h ∈ Finset.Icc 1 (M - 1), ∑ m ∈ Finset.Icc 1 (M - h), f m (m + h) := by
    let T := (Finset.Icc 1 (M - 1)).sigma (fun h => Finset.Icc 1 (M - h))
    have hsig : ∑ h ∈ Finset.Icc 1 (M - 1), ∑ m ∈ Finset.Icc 1 (M - h), f m (m + h) =
        ∑ s ∈ T, f s.2 (s.2 + s.1) :=
      (Finset.sum_sigma (Finset.Icc 1 (M - 1)) (fun h => Finset.Icc 1 (M - h))
        (fun s => f s.2 (s.2 + s.1))).symm
    rw [hsig]
    refine Finset.sum_nbij'
      (fun p => ⟨p.2 - p.1, p.1⟩)
      (fun s => (s.2, s.2 + s.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [T, Finset.mem_sigma, Finset.mem_Icc]
      omega
    · intro s hs
      simp only [T, Finset.mem_sigma, Finset.mem_Icc] at hs
      simp only [P_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · intro p hp
      simp only [P_lt, Finset.mem_filter] at hp
      apply Prod.ext <;> dsimp only <;> omega
    · intro s _
      rcases s with ⟨h, m⟩
      dsimp only
      rw [Nat.add_sub_cancel_left]
    · intro p hp
      simp only [P_lt, Finset.mem_filter] at hp
      dsimp only; congr 1; omega
  rw [hreidx]
  refine Finset.sum_le_sum fun h hh => ?_
  simp only [Finset.mem_Icc] at hh
  have hinner : ∑ m ∈ Finset.Icc 1 (M - h), f m (m + h) =
      (eAdd (-(2 * α * ((h : ℝ) ^ 2))) *
        ∑ m ∈ Finset.Icc 1 (M - h), eAdd (-(4 * α * (h : ℝ)) * (m : ℝ))).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [f]
    rw [← eAdd_add]; congr 2; push_cast; ring
  rw [hinner]
  calc (eAdd (-(2 * α * ((h : ℝ) ^ 2))) *
          ∑ m ∈ Finset.Icc 1 (M - h), eAdd (-(4 * α * (h : ℝ)) * (m : ℝ))).re
      ≤ ‖eAdd (-(2 * α * ((h : ℝ) ^ 2))) *
          ∑ m ∈ Finset.Icc 1 (M - h), eAdd (-(4 * α * (h : ℝ)) * (m : ℝ))‖ := Complex.re_le_norm _
    _ = ‖∑ m ∈ Finset.Icc 1 (M - h), eAdd (-(4 * α * (h : ℝ)) * (m : ℝ))‖ := by
        rw [norm_mul, norm_eAdd, one_mul]
    _ ≤ gCap (M - h) (-(4 * α * (h : ℝ))) := norm_geom_eAdd_le (M - h) (-(4 * α * (h : ℝ)))
    _ = gCap (M - h) (4 * α * (h : ℝ)) := by
        unfold gCap
        have hd_neg : dInt (-(4 * α * (h : ℝ))) = dInt (4 * α * (h : ℝ)) := by
          apply le_antisymm
          · calc dInt (-(4 * α * (h : ℝ))) ≤
                  |-(4 * α * (h : ℝ)) - ((-round (4 * α * (h : ℝ)) : ℤ) : ℝ)| :=
                dInt_le_abs_sub_int _ _
              _ = dInt (4 * α * (h : ℝ)) := by
                unfold dInt; push_cast
                rw [show -(4 * α * (h : ℝ)) - -(round (4 * α * (h : ℝ)) : ℝ) =
                  -(4 * α * (h : ℝ) - (round (4 * α * (h : ℝ)) : ℝ)) by ring, abs_neg]
          · calc dInt (4 * α * (h : ℝ)) ≤
                  |4 * α * (h : ℝ) - ((-round (-(4 * α * (h : ℝ))) : ℤ) : ℝ)| :=
                dInt_le_abs_sub_int _ _
              _ = dInt (-(4 * α * (h : ℝ))) := by
                unfold dInt; push_cast
                rw [show 4 * α * (h : ℝ) - -(round (-(4 * α * (h : ℝ))) : ℝ) =
                  -(-(4 * α * (h : ℝ)) - (round (-(4 * α * (h : ℝ))) : ℝ)) by ring, abs_neg]
        simp [hd_neg]
    _ ≤ gCap M (4 * α * (h : ℝ)) := gCap_mono_M (Nat.sub_le M h) _

private lemma harmonic_sum_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (q : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [← Real.log_div (by positivity) hnR.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hnR)
      have heq : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hnR.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      linarith
    linarith

private lemma one_le_log_two_q_add_two (q : ℕ) (hq : 1 ≤ q) :
    1 ≤ Real.log (2 * (q : ℝ) + 2) := by
  have h1 : (4 : ℝ) ≤ 2 * (q : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h2 : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * (q : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (h2.trans h1)

private lemma block_bound (M q : ℕ) (a : ℤ) (θ : ℝ) (k : ℕ)
    (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) ^ 2)) :
    ∑ r ∈ Finset.Icc 1 q, gCap M (θ * ((k * q + r : ℕ) : ℝ)) ≤
      20 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set β : ℝ := θ - (a : ℝ) / (q : ℝ)
  set δ : ℝ := β * (k : ℝ) * (q : ℝ)
  set j : ℤ := round ((q : ℝ) * δ)
  set ε : ℝ := δ - (j : ℝ) / (q : ℝ)
  have hε : |ε| ≤ 1 / (2 * (q : ℝ)) := by
    have hr := abs_sub_round ((q : ℝ) * δ)
    have : ε = ((q : ℝ) * δ - (j : ℝ)) / (q : ℝ) := by
      simp only [ε]; field_simp [hqR.ne']
    rw [this, abs_div, abs_of_pos hqR]
    calc |(q : ℝ) * δ - (j : ℝ)| / (q : ℝ)
        ≤ (1 / 2) / (q : ℝ) := div_le_div_of_nonneg_right hr hqR.le
      _ = 1 / (2 * (q : ℝ)) := by field_simp [hqR.ne']
  -- Map each r ∈ Icc 1 q to its residue u ∈ range q
  let uOf (r : ℕ) : ℕ := ((a * (r : ℤ) + j).emod (q : ℤ)).toNat
  let tOf (r : ℕ) : ℕ := min (uOf r) (q - uOf r)
  have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hu_lt : ∀ r, uOf r < q := by
    intro r
    have hnn : 0 ≤ (a * (r : ℤ) + j).emod (q : ℤ) := Int.emod_nonneg _ hq_ne
    have hlt : (a * (r : ℤ) + j).emod (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    have hlt' : (a * (r : ℤ) + j).emod (q : ℤ) < ((q : ℕ) : ℤ) := hlt
    exact (Int.toNat_lt hnn).mpr hlt'
  have hu_inj : Set.InjOn uOf (Finset.Icc 1 q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
    have hnn₁ : 0 ≤ (a * (r₁ : ℤ) + j).emod (q : ℤ) := Int.emod_nonneg _ hq_ne
    have hnn₂ : 0 ≤ (a * (r₂ : ℤ) + j).emod (q : ℤ) := Int.emod_nonneg _ hq_ne
    have hmod : (a * (r₁ : ℤ) + j).emod (q : ℤ) = (a * (r₂ : ℤ) + j).emod (q : ℤ) := by
      have : ((uOf r₁ : ℕ) : ℤ) = ((uOf r₂ : ℕ) : ℤ) := by exact_mod_cast heq
      simpa [uOf, Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] using this
    have hdvd : (q : ℤ) ∣ a * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have d1 : (a * (r₁ : ℤ) + j).emod (q : ℤ) + (q : ℤ) * (a * (r₁ : ℤ) + j).ediv (q : ℤ) =
          a * (r₁ : ℤ) + j := Int.emod_add_mul_ediv _ _
      have d2 : (a * (r₂ : ℤ) + j).emod (q : ℤ) + (q : ℤ) * (a * (r₂ : ℤ) + j).ediv (q : ℤ) =
          a * (r₂ : ℤ) + j := Int.emod_add_mul_ediv _ _
      refine ⟨(a * (r₁ : ℤ) + j).ediv (q : ℤ) - (a * (r₂ : ℤ) + j).ediv (q : ℤ), ?_⟩
      linarith
    have hdvd_nat : q ∣ a.natAbs * ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_mul] using this
    have hdvd_r : q ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs :=
      hcop.symm.dvd_of_dvd_mul_left hdvd_nat
    have hlt_abs : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs < q := by omega
    have hzero : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt_abs
    omega
  -- Split Icc 1 q into tOf < 10 and 10 ≤ tOf
  set S_small := (Finset.Icc 1 q).filter (fun r => tOf r < 10)
  set S_large := (Finset.Icc 1 q).filter (fun r => 10 ≤ tOf r)
  have hpart : ∑ r ∈ Finset.Icc 1 q, gCap M (θ * ((k * q + r : ℕ) : ℝ)) =
      ∑ r ∈ S_small, gCap M (θ * ((k * q + r : ℕ) : ℝ)) +
      ∑ r ∈ S_large, gCap M (θ * ((k * q + r : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 q) (fun r => tOf r < 10)]
    congr 1; apply Finset.sum_congr ?_ (fun _ _ => rfl); ext r; simp [S_large]
  rw [hpart]
  -- Bound S_small: at most 20 elements
  have hcard_small : S_small.card ≤ 20 := by
    have hcard_u : (S_small.image uOf).card = S_small.card :=
      Finset.card_image_of_injOn (hu_inj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
    rw [← hcard_u]
    set U1 := Finset.range 10
    set U2 := (Finset.range 10).image (fun t => q - t)
    have hsub : S_small.image uOf ⊆ U1 ∪ U2 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      have ht : tOf r < 10 := (Finset.mem_filter.mp hr).2
      simp only [Finset.mem_union, U1, U2, Finset.mem_range, Finset.mem_image]
      by_cases h : uOf r ≤ q - uOf r
      · left; simpa [tOf, min_eq_left h] using ht
      · right
        refine ⟨q - uOf r, ?_, ?_⟩
        · dsimp only [tOf] at ht; rw [min_eq_right (by omega)] at ht; exact ht
        · have := hu_lt r; omega
    calc (S_small.image uOf).card ≤ (U1 ∪ U2).card := Finset.card_le_card hsub
      _ ≤ U1.card + U2.card := Finset.card_union_le _ _
      _ ≤ 10 + 10 := by
          apply Nat.add_le_add (by simp [U1])
          calc U2.card ≤ (Finset.range 10).card := Finset.card_image_le
            _ = 10 := by simp
      _ = 20 := by norm_num
  have hsmall : ∑ r ∈ S_small, gCap M (θ * ((k * q + r : ℕ) : ℝ)) ≤ 20 * (M : ℝ) := by
    calc ∑ r ∈ S_small, gCap M (θ * ((k * q + r : ℕ) : ℝ))
        ≤ ∑ _r ∈ S_small, (M : ℝ) := Finset.sum_le_sum fun r _ => gCap_le_M M _
      _ = (S_small.card : ℝ) * (M : ℝ) := by simp
      _ ≤ 20 * (M : ℝ) := by gcongr; exact_mod_cast hcard_small
  -- Bound S_large
  have hlarge_term : ∀ r ∈ S_large,
      gCap M (θ * ((k * q + r : ℕ) : ℝ)) ≤ (q : ℝ) / ((tOf r : ℕ) : ℝ) := by
    intro r hr
    have hr_mem : r ∈ Finset.Icc 1 q := (Finset.mem_filter.mp hr).1
    have ht10 : 10 ≤ tOf r := (Finset.mem_filter.mp hr).2
    have hr_le : r ≤ q := (Finset.mem_Icc.mp hr_mem).2
    have hθ_eq : θ * ((k * q + r : ℕ) : ℝ) =
        ((a * (r : ℤ) + j : ℤ) : ℝ) / (q : ℝ) + (ε + β * (r : ℝ)) + ((a * (k : ℤ) : ℤ) : ℝ) := by
      have hθ : θ = (a : ℝ) / (q : ℝ) + β := by simp [β]
      rw [hθ]; simp only [ε, δ]; push_cast; field_simp [hqR.ne']; ring
    have hd_eq : dInt (θ * ((k * q + r : ℕ) : ℝ)) =
        dInt (((a * (r : ℤ) + j : ℤ) : ℝ) / (q : ℝ) + (ε + β * (r : ℝ))) := by
      rw [hθ_eq, dInt_add_int]
    have hβr : |β * (r : ℝ)| ≤ 4 / (q : ℝ) := by
      rw [abs_mul, abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
      calc |β| * (r : ℝ) ≤ (4 / (q : ℝ) ^ 2) * (q : ℝ) := by
            apply mul_le_mul happrox (by exact_mod_cast hr_le) (Nat.cast_nonneg r) (by positivity)
        _ = 4 / (q : ℝ) := by field_simp [hqR.ne']
    have herr : |ε + β * (r : ℝ)| ≤ 5 / (q : ℝ) := by
      calc |ε + β * (r : ℝ)| ≤ |ε| + |β * (r : ℝ)| := abs_add_le _ _
        _ ≤ 1 / (2 * (q : ℝ)) + 4 / (q : ℝ) := add_le_add hε hβr
        _ = (9 : ℝ) / (2 * (q : ℝ)) := by field_simp [hqR.ne']; ring
        _ ≤ 5 / (q : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hqR]; linarith
    have hd_ge : ((tOf r : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ dInt (θ * ((k * q + r : ℕ) : ℝ)) := by
      rw [hd_eq]
      have hsub := dInt_sub_ge (((a * (r : ℤ) + j : ℤ) : ℝ) / (q : ℝ)) (ε + β * (r : ℝ))
      have hint : dInt (((a * (r : ℤ) + j : ℤ) : ℝ) / (q : ℝ)) = ((tOf r : ℕ) : ℝ) / (q : ℝ) :=
        dInt_int_div (a * (r : ℤ) + j) q hq
      rw [hint] at hsub
      have ht10R : (10 : ℝ) ≤ (tOf r : ℝ) := by exact_mod_cast ht10
      have hcalc : (tOf r : ℝ) / (2 * (q : ℝ)) ≤ (tOf r : ℝ) / (q : ℝ) - 5 / (q : ℝ) := by
        rw [show (tOf r : ℝ) / (q : ℝ) - 5 / (q : ℝ) = ((tOf r : ℝ) - 5) / (q : ℝ) by ring]
        rw [div_le_div_iff₀ (by positivity) hqR]
        nlinarith
      linarith
    have ht_pos : (0 : ℝ) < (tOf r : ℝ) := by exact_mod_cast (by omega : 0 < tOf r)
    have hd_pos : 0 < dInt (θ * ((k * q + r : ℕ) : ℝ)) := lt_of_lt_of_le (by positivity) hd_ge
    unfold gCap
    rw [ite_eq_right hd_pos.ne']
    calc min (M : ℝ) (1 / (2 * dInt (θ * ((k * q + r : ℕ) : ℝ))))
        ≤ 1 / (2 * dInt (θ * ((k * q + r : ℕ) : ℝ))) := min_le_right _ _
      _ ≤ 1 / (2 * ((tOf r : ℝ) / (2 * (q : ℝ)))) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (q : ℝ) / (tOf r : ℝ) := by field_simp [hqR.ne', ht_pos.ne']
  have hlarge : ∑ r ∈ S_large, gCap M (θ * ((k * q + r : ℕ) : ℝ)) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    calc ∑ r ∈ S_large, gCap M (θ * ((k * q + r : ℕ) : ℝ))
        ≤ ∑ r ∈ S_large, (q : ℝ) / (tOf r : ℝ) := Finset.sum_le_sum hlarge_term
      _ = ∑ u ∈ S_large.image uOf, (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) := by
          symm
          exact Finset.sum_image (hu_inj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1))
      _ ≤ ∑ u ∈ Finset.Icc 1 (q - 1), (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
          have ht : 10 ≤ tOf r := (Finset.mem_filter.mp hr).2
          have hlt : uOf r < q := hu_lt r
          simp only [Finset.mem_Icc]
          have : 0 < uOf r := by dsimp only [tOf] at ht; omega
          omega
      _ ≤ ∑ t ∈ Finset.Icc 1 q, 2 * ((q : ℝ) / (t : ℝ)) := by
          -- Split into u ≤ q - u and q - u < u
          set A := (Finset.Icc 1 (q - 1)).filter (fun u => u ≤ q - u)
          set B := (Finset.Icc 1 (q - 1)).filter (fun u => ¬(u ≤ q - u))
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (q - 1)) (fun u => u ≤ q - u)]
          have hA : ∑ u ∈ A, (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) ≤ ∑ t ∈ Finset.Icc 1 q, (q : ℝ) / (t : ℝ) := by
            have heq : ∑ u ∈ A, (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) = ∑ u ∈ A, (q : ℝ) / (u : ℝ) :=
              Finset.sum_congr rfl fun u hu => by rw [min_eq_left (Finset.mem_filter.mp hu).2]
            rw [heq]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro u hu; simp only [A, Finset.mem_filter, Finset.mem_Icc] at hu ⊢; omega
          have hB : ∑ u ∈ B, (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) ≤ ∑ t ∈ Finset.Icc 1 q, (q : ℝ) / (t : ℝ) := by
            have heq : ∑ u ∈ B, (q : ℝ) / ((min u (q - u) : ℕ) : ℝ) =
                ∑ t ∈ B.image (fun u => q - u), (q : ℝ) / (t : ℝ) := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun u hu => by
                  have hnu : ¬(u ≤ q - u) := (Finset.mem_filter.mp hu).2
                  rw [min_eq_right (by omega)]
              · intro u₁ hu₁ u₂ hu₂ heq
                have h1 : 1 ≤ u₁ ∧ u₁ ≤ q - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
                have h2 : 1 ≤ u₂ ∧ u₂ ≤ q - 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1
                dsimp only at heq
                omega
            rw [heq]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
            simp only [B, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
            omega
          rw [show ∑ t ∈ Finset.Icc 1 q, 2 * ((q : ℝ) / (t : ℝ)) =
            (∑ t ∈ Finset.Icc 1 q, (q : ℝ) / (t : ℝ)) + (∑ t ∈ Finset.Icc 1 q, (q : ℝ) / (t : ℝ)) by
            rw [← Finset.sum_add_distrib]; congr 1; ext t; ring]
          exact add_le_add hA hB
      _ = 2 * (q : ℝ) * ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
          gcongr; exact harmonic_sum_le q hq
  linarith

private lemma part_b :
    ∃ C : ℝ, 0 < C ∧ ∀ (M q : ℕ) (a : ℤ) (θ : ℝ),
      1 ≤ M → 1 ≤ q → Nat.Coprime a.natAbs q →
      |θ - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) ^ 2) →
      ∑ h ∈ Finset.Icc 1 M, gCap M (θ * (h : ℝ)) ≤
        C * ((M : ℝ) + (q : ℝ) + ((M : ℝ) ^ 2) / (q : ℝ)) *
          Real.log (2 * (q : ℝ) + 2) := by
  refine ⟨24, by norm_num, fun M q a θ _hM hq hcop happrox => ?_⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog1 : 1 ≤ Real.log (2 * (q : ℝ) + 2) := one_le_log_two_q_add_two q hq
  have hlog_ge : 1 + Real.log (q : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) + 2) := by
    have : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ) + 2) :=
      Real.log_le_log hqR (by linarith)
    linarith
  set K : ℕ := M / q + 1
  have hcover : Finset.Icc 1 M ⊆
      (Finset.range K).biUnion (fun k => (Finset.Icc 1 q).image (fun r => k * q + r)) := by
    intro h hh
    simp only [Finset.mem_Icc] at hh
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    refine ⟨(h - 1) / q, ?_, (h - 1) % q + 1, ⟨by omega, ?_⟩, ?_⟩
    · have : (h - 1) / q ≤ M / q := Nat.div_le_div_right (by omega)
      omega
    · have hmod := Nat.mod_lt (h - 1) hq
      omega
    · have hdiv := Nat.div_add_mod (h - 1) q
      have hcomm : (h - 1) / q * q = q * ((h - 1) / q) := Nat.mul_comm _ _
      omega
  calc ∑ h ∈ Finset.Icc 1 M, gCap M (θ * (h : ℝ))
      ≤ ∑ h ∈ (Finset.range K).biUnion (fun k => (Finset.Icc 1 q).image (fun r => k * q + r)),
          gCap M (θ * (h : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => gCap_nonneg M _)
    _ = ∑ k ∈ Finset.range K, ∑ h ∈ (Finset.Icc 1 q).image (fun r => k * q + r),
          gCap M (θ * (h : ℝ)) := by
        refine Finset.sum_biUnion ?_
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨r₂, hr₂, heq⟩
        simp only [Finset.mem_Icc] at hr₁ hr₂
        have : k₁ = k₂ := by
          by_contra hk
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · have : (k₁ + 1) * q ≤ k₂ * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
            nlinarith
          · have : (k₂ + 1) * q ≤ k₁ * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hgt)
            nlinarith
        exact hne this
    _ = ∑ k ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 q, gCap M (θ * ((k * q + r : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    _ ≤ ∑ _k ∈ Finset.range K, (20 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun k _ => block_bound M q a θ k hq hcop happrox
    _ = (K : ℝ) * (20 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (20 * (M : ℝ) + 4 * (q : ℝ) * Real.log (2 * (q : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
        nlinarith
    _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (20 * (M : ℝ) + 4 * (q : ℝ) * Real.log (2 * (q : ℝ) + 2)) := by
        have hK : (K : ℝ) ≤ (M : ℝ) / (q : ℝ) + 1 := by
          simp only [K]; push_cast
          have : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hqR]
            exact_mod_cast Nat.div_mul_le_self M q
          linarith
        gcongr
    _ ≤ 24 * ((M : ℝ) + (q : ℝ) + ((M : ℝ) ^ 2) / (q : ℝ)) * Real.log (2 * (q : ℝ) + 2) := by
        have hexp : ((M : ℝ) / (q : ℝ) + 1) * (20 * (M : ℝ) + 4 * (q : ℝ) * Real.log (2 * (q : ℝ) + 2)) =
            20 * (((M : ℝ) ^ 2) / (q : ℝ) + (M : ℝ)) +
            4 * ((M : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ) + 2) := by
          field_simp [hqR.ne']
        rw [hexp]
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hM2q : (0 : ℝ) ≤ ((M : ℝ) ^ 2) / (q : ℝ) := by positivity
        nlinarith

private lemma dirichlet_approx (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ N ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * ((N : ℝ) + 1)) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hraw : ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ N ∧
      |(q : ℝ) * α - (a : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
    by_cases hlow : ∃ k ∈ Finset.Icc 1 N, Int.fract ((k : ℝ) * α) < 1 / ((N : ℝ) + 1)
    · rcases hlow with ⟨k, hk, hlt⟩
      simp only [Finset.mem_Icc] at hk
      refine ⟨k, ⌊(k : ℝ) * α⌋, hk.1, hk.2, ?_⟩
      have hf : (k : ℝ) * α - (⌊(k : ℝ) * α⌋ : ℝ) = Int.fract ((k : ℝ) * α) := rfl
      rw [hf, abs_of_nonneg (Int.fract_nonneg _)]
      exact hlt.le
    · by_cases hhigh : ∃ k ∈ Finset.Icc 1 N,
          (N : ℝ) / ((N : ℝ) + 1) ≤ Int.fract ((k : ℝ) * α)
      · rcases hhigh with ⟨k, hk, hge⟩
        simp only [Finset.mem_Icc] at hk
        refine ⟨k, ⌊(k : ℝ) * α⌋ + 1, hk.1, hk.2, ?_⟩
        have hf : (k : ℝ) * α - ((⌊(k : ℝ) * α⌋ + 1 : ℤ) : ℝ) =
            Int.fract ((k : ℝ) * α) - 1 := by push_cast; unfold Int.fract; ring
        rw [hf, abs_of_nonpos (by linarith [Int.fract_lt_one ((k : ℝ) * α)])]
        have : 1 - (N : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) := by
          field_simp [hN1_pos.ne']; ring
        linarith
      · push Not at hlow hhigh
        let b : ℕ → ℕ := fun k => ⌊((N : ℝ) + 1) * Int.fract ((k : ℝ) * α)⌋₊
        have hmaps : Set.MapsTo b (Finset.Icc 1 N : Set ℕ) (Finset.Ico 1 N : Set ℕ) := by
          intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          simp only [Finset.mem_coe, Finset.mem_Ico, b]
          have h1 : 1 ≤ ((N : ℝ) + 1) * Int.fract ((k : ℝ) * α) := by
            have := hlow k (Finset.mem_Icc.mpr hk)
            rw [div_le_iff₀ hN1_pos] at this
            linarith
          have h2 : ((N : ℝ) + 1) * Int.fract ((k : ℝ) * α) < (N : ℝ) := by
            have := hhigh k (Finset.mem_Icc.mpr hk)
            rw [lt_div_iff₀ hN1_pos] at this
            linarith
          exact ⟨Nat.le_floor h1, (Nat.floor_lt (R := ℝ) (by linarith)).mpr h2⟩
        have hcard : (Finset.Ico 1 N).card < (Finset.Icc 1 N).card := by
          simp only [Nat.card_Ico, Nat.card_Icc]; omega
        rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps with
          ⟨i, hi, j, hj, hne, hbeq⟩
        simp only [Finset.mem_Icc] at hi hj
        have hclose : ∀ x y : ℕ, x < y → b x = b y →
            |Int.fract ((y : ℝ) * α) - Int.fract ((x : ℝ) * α)| ≤ 1 / ((N : ℝ) + 1) := by
          intro x y _ hbxy
          have hx_nn : 0 ≤ ((N : ℝ) + 1) * Int.fract ((x : ℝ) * α) :=
            mul_nonneg hN1_pos.le (Int.fract_nonneg _)
          have hy_nn : 0 ≤ ((N : ℝ) + 1) * Int.fract ((y : ℝ) * α) :=
            mul_nonneg hN1_pos.le (Int.fract_nonneg _)
          have hx_lo : (b x : ℝ) ≤ ((N : ℝ) + 1) * Int.fract ((x : ℝ) * α) := Nat.floor_le hx_nn
          have hx_hi : ((N : ℝ) + 1) * Int.fract ((x : ℝ) * α) < (b x : ℝ) + 1 := Nat.lt_floor_add_one _
          have hy_lo : (b y : ℝ) ≤ ((N : ℝ) + 1) * Int.fract ((y : ℝ) * α) := Nat.floor_le hy_nn
          have hy_hi : ((N : ℝ) + 1) * Int.fract ((y : ℝ) * α) < (b y : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [hbxy] at hx_lo hx_hi
          have habs : ((N : ℝ) + 1) * |Int.fract ((y : ℝ) * α) - Int.fract ((x : ℝ) * α)| ≤ 1 := by
            rw [← abs_of_pos hN1_pos, ← abs_mul, abs_le]
            constructor <;> nlinarith
          rw [← le_div_iff₀' hN1_pos] at habs
          exact habs
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨j - i, ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋, by omega, by omega, ?_⟩
          have heq : ((j - i : ℕ) : ℝ) * α - ((⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋ : ℤ) : ℝ) =
              Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
            push_cast [Nat.cast_sub hlt.le]; unfold Int.fract; ring
          rw [heq]; exact hclose i j hlt hbeq
        · refine ⟨i - j, ⌊(i : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋, by omega, by omega, ?_⟩
          have heq : ((i - j : ℕ) : ℝ) * α - ((⌊(i : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋ : ℤ) : ℝ) =
              Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α) := by
            push_cast [Nat.cast_sub hgt.le]; unfold Int.fract; ring
          rw [heq]; exact hclose j i hgt hbeq.symm
  rcases hraw with ⟨q, a, hq_pos, hq_le, happrox⟩
  set d : ℕ := Nat.gcd a.natAbs q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a.natAbs hq_pos
  have hd_dvd_a : (d : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a.natAbs q)
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right a.natAbs q
  set q₁ : ℕ := q / d
  set a₁ : ℤ := a / (d : ℤ)
  have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd hq_pos hd_dvd_q) hd_pos
  have hq₁_le : q₁ ≤ N := le_trans (Nat.div_le_self q d) hq_le
  have hcop : Nat.Coprime a₁.natAbs q₁ := by
    have ha_nat : a₁.natAbs = a.natAbs / d := by
      have h := Int.ediv_mul_cancel hd_dvd_a
      have hna := congrArg Int.natAbs h
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
      exact Nat.eq_div_of_mul_eq_left hd_pos.ne' hna
    rw [ha_nat]
    exact Nat.coprime_div_gcd_div_gcd hd_pos
  have hfrac : (a₁ : ℝ) / (q₁ : ℝ) = (a : ℝ) / (q : ℝ) := by
    have hd_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hq₁_R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
    have hq_eq : (q : ℝ) = (d : ℝ) * (q₁ : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_dvd_q).symm
    have ha_eq : (a : ℝ) = (a₁ : ℝ) * (d : ℝ) := by
      exact_mod_cast (Int.ediv_mul_cancel hd_dvd_a).symm
    rw [hq_eq, ha_eq]; field_simp [hd_R.ne', hq₁_R.ne']
  refine ⟨q₁, a₁, hq₁_pos, hq₁_le, hcop, ?_⟩
  rw [hfrac]
  have hq_R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq₁_R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq₁_le_q : (q₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q d
  calc |α - (a : ℝ) / (q : ℝ)|
      = |(q : ℝ) * α - (a : ℝ)| / (q : ℝ) := by
          rw [show α - (a : ℝ) / (q : ℝ) = ((q : ℝ) * α - (a : ℝ)) / (q : ℝ) by field_simp [hq_R.ne'],
            abs_div, abs_of_pos hq_R]
    _ ≤ (1 / ((N : ℝ) + 1)) / (q : ℝ) := div_le_div_of_nonneg_right happrox hq_R.le
    _ = 1 / ((q : ℝ) * ((N : ℝ) + 1)) := by field_simp [hq_R.ne', hN1_pos.ne']
    _ ≤ 1 / ((q₁ : ℝ) * ((N : ℝ) + 1)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_right hq₁_le_q hN1_pos.le

private lemma part_c :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M Q : ℕ) (α : ℝ),
      2 ≤ M → 1 ≤ Q → Q ≤ M →
      (∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Nat.Coprime a.natAbs q →
        (Q : ℝ) / ((q : ℝ) * ((M : ℝ) ^ 2)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖∑ m ∈ Finset.Icc 1 M, eAdd (2 * α * ((m : ℝ) ^ 2))‖ ^ 2 ≤
        C₀ * (((M : ℝ) ^ 2) / (Q : ℝ)) * Real.log (2 * (M : ℝ)) := by
  rcases part_b with ⟨C, hC_pos, hC⟩
  refine ⟨1 + 24 * C, by linarith, fun M Q α hM hQ hQM hminor => ?_⟩
  set N : ℕ := M ^ 2 / Q
  have hN_ge : 1 ≤ N := by
    have : Q ≤ M ^ 2 := le_trans hQM (by nlinarith)
    exact Nat.div_pos this hQ
  rcases dirichlet_approx α N hN_ge with ⟨q₁, a₁, hq₁_pos, hq₁_le, hcop₁, happrox₁⟩
  have hN_succ_gt : (M : ℝ) ^ 2 / (Q : ℝ) < (N : ℝ) + 1 := by
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    rw [div_lt_iff₀ hQR]
    have : M ^ 2 < (N + 1) * Q := by
      have := Nat.lt_div_mul_add (a := M ^ 2) hQ
      have hcomm : N * Q = M ^ 2 / Q * Q := rfl
      rw [Nat.add_mul, one_mul]
      linarith
    exact_mod_cast this
  have hq₁_R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have happrox_lt : |α - (a₁ : ℝ) / (q₁ : ℝ)| < (Q : ℝ) / ((q₁ : ℝ) * ((M : ℝ) ^ 2)) := by
    calc |α - (a₁ : ℝ) / (q₁ : ℝ)|
        ≤ 1 / ((q₁ : ℝ) * ((N : ℝ) + 1)) := happrox₁
      _ < 1 / ((q₁ : ℝ) * ((M : ℝ) ^ 2 / (Q : ℝ))) := by
          apply div_lt_div_of_pos_left (by norm_num) (by positivity)
          exact mul_lt_mul_of_pos_left hN_succ_gt hq₁_R
      _ = (Q : ℝ) / ((q₁ : ℝ) * ((M : ℝ) ^ 2)) := by field_simp [hq₁_R.ne', hQR.ne', hMR.ne']
  have hq₁_gt_Q : Q < q₁ := by
    by_contra h
    exact lt_irrefl _ (lt_trans (hminor q₁ a₁ hq₁_pos (le_of_not_gt h) hcop₁) happrox_lt)
  have hq₁_le_R : (q₁ : ℝ) ≤ (M : ℝ) ^ 2 / (Q : ℝ) := by
    rw [le_div_iff₀ hQR]
    exact_mod_cast (le_trans (Nat.mul_le_mul_right Q hq₁_le) (Nat.div_mul_le_self (M ^ 2) Q))
  have happrox_sq : |α - (a₁ : ℝ) / (q₁ : ℝ)| ≤ 1 / ((q₁ : ℝ) ^ 2) := by
    calc |α - (a₁ : ℝ) / (q₁ : ℝ)|
        ≤ (Q : ℝ) / ((q₁ : ℝ) * ((M : ℝ) ^ 2)) := happrox_lt.le
      _ ≤ 1 / ((q₁ : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (q₁ : ℝ) * (Q : ℝ) ≤ (M : ℝ) ^ 2 := (le_div_iff₀ hQR).mp hq₁_le_R
          nlinarith
  -- Reduce 4 * a₁ / q₁
  set g : ℕ := Nat.gcd 4 q₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₁ (by norm_num)
  have hg_dvd_4 : g ∣ 4 := Nat.gcd_dvd_left 4 q₁
  have hg_dvd_q : g ∣ q₁ := Nat.gcd_dvd_right 4 q₁
  have hg_le_4 : g ≤ 4 := Nat.le_of_dvd (by norm_num) hg_dvd_4
  set q' : ℕ := q₁ / g
  set a' : ℤ := ((4 / g : ℕ) : ℤ) * a₁
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq₁_pos hg_dvd_q) hg_pos
  have hq'_le : q' ≤ q₁ := Nat.div_le_self q₁ g
  have hcop' : Nat.Coprime a'.natAbs q' := by
    have h1 : Nat.Coprime (4 / g) (q₁ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have h2 : Nat.Coprime a₁.natAbs (q₁ / g) := hcop₁.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_q)
    have hna : a'.natAbs = (4 / g) * a₁.natAbs := by
      simp only [a', Int.natAbs_mul, Int.natAbs_natCast]
    rw [hna]
    exact h1.mul_left h2
  have hfrac : (a' : ℝ) / (q' : ℝ) = 4 * ((a₁ : ℝ) / (q₁ : ℝ)) := by
    have hq'_R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
    have hg_R : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hq1_eq : (q₁ : ℝ) = (g : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    have h4_eq : (4 : ℝ) = (g : ℝ) * ((4 / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_4).symm
    have ha_eq : (a' : ℝ) = ((4 / g : ℕ) : ℝ) * (a₁ : ℝ) := by
      simp only [a', Int.cast_mul, Int.cast_natCast]
    rw [ha_eq, hq1_eq, h4_eq]
    field_simp [hq'_R.ne', hg_R.ne']
  have happrox' : |4 * α - (a' : ℝ) / (q' : ℝ)| ≤ 4 / ((q' : ℝ) ^ 2) := by
    rw [hfrac, show 4 * α - 4 * ((a₁ : ℝ) / (q₁ : ℝ)) = 4 * (α - (a₁ : ℝ) / (q₁ : ℝ)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hq'_R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
    calc 4 * |α - (a₁ : ℝ) / (q₁ : ℝ)|
        ≤ 4 * (1 / ((q₁ : ℝ) ^ 2)) := by gcongr
      _ = 4 / ((q₁ : ℝ) ^ 2) := by ring
      _ ≤ 4 / ((q' : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have : (q' : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq'_le
          nlinarith
  have hq'_R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hq'_ge_Q4 : (Q : ℝ) / 4 ≤ (q' : ℝ) := by
    have : q₁ ≤ 4 * q' := by
      calc q₁ = g * q' := (Nat.mul_div_cancel' hg_dvd_q).symm
        _ ≤ 4 * q' := Nat.mul_le_mul_right q' hg_le_4
    have : (Q : ℝ) ≤ 4 * (q' : ℝ) := by exact_mod_cast (le_trans hq₁_gt_Q.le this)
    linarith
  have hq'_le_M2Q : (q' : ℝ) ≤ (M : ℝ) ^ 2 / (Q : ℝ) :=
    le_trans (by exact_mod_cast hq'_le) hq₁_le_R
  have hM2_div_q' : (M : ℝ) ^ 2 / (q' : ℝ) ≤ 4 * ((M : ℝ) ^ 2 / (Q : ℝ)) := by
    rw [div_le_iff₀ hq'_R]
    calc (M : ℝ) ^ 2 = 4 * ((M : ℝ) ^ 2 / (Q : ℝ)) * ((Q : ℝ) / 4) := by field_simp [hQR.ne']
      _ ≤ 4 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (q' : ℝ) := by gcongr
  have hM_le_M2Q : (M : ℝ) ≤ (M : ℝ) ^ 2 / (Q : ℝ) := by
    rw [le_div_iff₀ hQR]
    have : (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hQM
    nlinarith
  have hlog_bound : Real.log (2 * (q' : ℝ) + 2) ≤ 2 * Real.log (2 * (M : ℝ)) := by
    have hq'_le_M2 : (q' : ℝ) ≤ (M : ℝ) ^ 2 := by
      calc (q' : ℝ) ≤ (M : ℝ) ^ 2 / (Q : ℝ) := hq'_le_M2Q
        _ ≤ (M : ℝ) ^ 2 / 1 := by
            apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
            exact_mod_cast hQ
        _ = (M : ℝ) ^ 2 := div_one _
    have hM2_le : 2 * (q' : ℝ) + 2 ≤ (2 * (M : ℝ)) ^ 2 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    calc Real.log (2 * (q' : ℝ) + 2)
        ≤ Real.log ((2 * (M : ℝ)) ^ 2) := Real.log_le_log (by positivity) hM2_le
      _ = 2 * Real.log (2 * (M : ℝ)) := by rw [Real.log_pow]; ring
  have hlog_ge_1 : 1 ≤ Real.log (2 * (M : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have he : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log (Real.exp_pos 1) (he.trans h4)
  calc ‖∑ m ∈ Finset.Icc 1 M, eAdd (2 * α * ((m : ℝ) ^ 2))‖ ^ 2
      ≤ (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (M - 1), gCap M (4 * α * (h : ℝ)) :=
        part_a M α (by omega)
    _ ≤ (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, gCap M (4 * α * (h : ℝ)) := by
        gcongr
        · exact fun _ _ _ => gCap_nonneg M _
        · exact Nat.sub_le M 1
    _ ≤ (M : ℝ) + 2 * (C * ((M : ℝ) + (q' : ℝ) + (M : ℝ) ^ 2 / (q' : ℝ)) *
          Real.log (2 * (q' : ℝ) + 2)) := by
        gcongr
        exact hC M q' a' (4 * α) (by omega) hq'_pos hcop' happrox'
    _ ≤ (M : ℝ) + 2 * (C * (6 * ((M : ℝ) ^ 2 / (Q : ℝ))) * (2 * Real.log (2 * (M : ℝ)))) := by
        have hlog_nn : 0 ≤ Real.log (2 * (q' : ℝ) + 2) := by
          linarith [one_le_log_two_q_add_two q' hq'_pos]
        gcongr
        linarith
    _ ≤ (1 + 24 * C) * ((M : ℝ) ^ 2 / (Q : ℝ)) * Real.log (2 * (M : ℝ)) := by
        have hpos : 0 ≤ (M : ℝ) ^ 2 / (Q : ℝ) := by positivity
        nlinarith

end Conjectures.Goldbach.RoughQuadraticWeylDifferencingAndMinorArcSumHelpers

theorem Conjectures.Goldbach.RoughQuadraticWeylDifferencingAndMinorArcSum : (by
  classical
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  let distInt : ℝ → ℝ := fun t => |t - (round t : ℝ)|
  let geomCap : ℕ → ℝ → ℝ := fun M t =>
    if distInt t = 0 then (M : ℝ) else min (M : ℝ) (1 / (2 * distInt t))
  exact
    (∀ (M : ℕ) (α : ℝ), 1 ≤ M →
      ‖∑ m ∈ Finset.Icc 1 M, e (2 * α * ((m : ℝ) ^ 2))‖ ^ 2 ≤
        (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (M - 1), geomCap M (4 * α * (h : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (M q : ℕ) (a : ℤ) (θ : ℝ),
      1 ≤ M → 1 ≤ q → Nat.Coprime a.natAbs q →
      |θ - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) ^ 2) →
      ∑ h ∈ Finset.Icc 1 M, geomCap M (θ * (h : ℝ)) ≤
        C * ((M : ℝ) + (q : ℝ) + ((M : ℝ) ^ 2) / (q : ℝ)) *
          Real.log (2 * (q : ℝ) + 2)) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M Q : ℕ) (α : ℝ),
      2 ≤ M → 1 ≤ Q → Q ≤ M →
      (∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Nat.Coprime a.natAbs q →
        (Q : ℝ) / ((q : ℝ) * ((M : ℝ) ^ 2)) < |α - (a : ℝ) / (q : ℝ)|) →
      ‖∑ m ∈ Finset.Icc 1 M, e (2 * α * ((m : ℝ) ^ 2))‖ ^ 2 ≤
        C₀ * (((M : ℝ) ^ 2) / (Q : ℝ)) * Real.log (2 * (M : ℝ)))) := by
  exact ⟨Conjectures.Goldbach.RoughQuadraticWeylDifferencingAndMinorArcSumHelpers.part_a,
         Conjectures.Goldbach.RoughQuadraticWeylDifferencingAndMinorArcSumHelpers.part_b,
         Conjectures.Goldbach.RoughQuadraticWeylDifferencingAndMinorArcSumHelpers.part_c⟩
