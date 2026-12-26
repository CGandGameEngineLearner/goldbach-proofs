import Mathlib

namespace CollatzDriftReconstructionProof

open Polynomial

noncomputable def eUnit (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

noncomputable def Ufn (x : ℕ) : ℂ :=
  eUnit (Real.log (x : ℝ) / Real.log 2)

lemma eUnit_zero : eUnit 0 = 1 := by
  simp [eUnit]

lemma eUnit_one : eUnit 1 = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma eUnit_add (x y : ℝ) : eUnit (x + y) = eUnit x * eUnit y := by
  unfold eUnit
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

lemma conj_eUnit (x : ℝ) : starRingEnd ℂ (eUnit x) = eUnit (-x) := by
  unfold eUnit
  rw [← Complex.exp_conj]
  apply congrArg Complex.exp
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-x : ℝ) : ℂ) =
      -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h1, h2, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma eUnit_neg_one : eUnit (-1) = 1 := by
  rw [← conj_eUnit, eUnit_one, map_one]

lemma eUnit_int (m : ℤ) : eUnit (m : ℝ) = 1 := by
  induction m using Int.induction_on with
  | zero => simp [eUnit_zero]
  | succ k ih =>
    push_cast at ih ⊢
    rw [eUnit_add, ih, eUnit_one, one_mul]
  | pred k ih =>
    push_cast at ih ⊢
    rw [sub_eq_add_neg, eUnit_add, ih, eUnit_neg_one, one_mul]

lemma norm_eUnit (x : ℝ) : ‖eUnit x‖ = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eUnit_re (x : ℝ) : (eUnit x).re = Real.cos (2 * Real.pi * x) := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma eUnit_im (x : ℝ) : (eUnit x).im = Real.sin (2 * Real.pi * x) := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

lemma norm_eUnit_sub_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤ ‖eUnit x - 1‖ := by
  have hsplit : eUnit x - 1 = eUnit (x / 2) * (eUnit (x / 2) - eUnit (-(x / 2))) := by
    rw [mul_sub, ← eUnit_add, ← eUnit_add]
    have h1 : x / 2 + x / 2 = x := by ring
    have h2 : x / 2 + -(x / 2) = 0 := by ring
    rw [h1, h2, eUnit_zero]
  have hdiff : eUnit (x / 2) - eUnit (-(x / 2)) =
      ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, eUnit_re, mul_zero, zero_mul, sub_zero]
      have harg : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
      have harg' : 2 * Real.pi * -(x / 2) = -(Real.pi * x) := by ring
      rw [harg, harg', Real.cos_neg, sub_self]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, eUnit_im, mul_one, zero_mul, add_zero]
      have harg : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
      have harg' : 2 * Real.pi * -(x / 2) = -(Real.pi * x) := by ring
      rw [harg, harg', Real.sin_neg]
      ring
  rw [hsplit, norm_mul, norm_eUnit, one_mul, hdiff, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0)
      (mul_le_of_le_one_right Real.pi_pos.le hx1)
  rw [abs_of_nonneg (by linarith)]
  by_cases hhalf : x ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have hsin := Real.mul_le_sin (x := Real.pi * x)
      (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp [Real.pi_pos.ne']
    linarith
  · rw [min_eq_right (by linarith)]
    have hsub : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsub]
    have h1x0 : 0 ≤ 1 - x := by linarith
    have h1xhalf : 1 - x ≤ 1 / 2 := by linarith
    have hsin := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le h1x0) (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp [Real.pi_pos.ne']
    linarith

lemma norm_Ufn (x : ℕ) : ‖Ufn x‖ = 1 :=
  norm_eUnit _

lemma Ufn_one : Ufn 1 = 1 := by
  simp [Ufn, eUnit_zero]

lemma Ufn_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Ufn (a * b) = Ufn a * Ufn b := by
  unfold Ufn
  rw [← eUnit_add]
  apply congrArg eUnit
  have ha' : ((a : ℝ)) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  rw [Real.log_mul ha' hb', add_div]

lemma Ufn_two : Ufn 2 = 1 := by
  unfold Ufn
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiv : Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 1 := by
    push_cast
    exact div_self hlog2
  rw [hdiv, eUnit_one]

lemma Ufn_pow_two_mul (j : ℕ) {x : ℕ} (hx : 0 < x) : Ufn (2 ^ j * x) = Ufn x := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (by positivity) hx
    have heq : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by ring
    rw [heq, Ufn_mul (by norm_num) hpos, Ufn_two, one_mul, ih]

lemma Ufn_prod (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ S, 0 < f x) :
    Ufn (∏ x ∈ S, f x) = ∏ x ∈ S, Ufn (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ufn_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hs_pos : ∀ x ∈ s, 0 < f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod_pos : 0 < ∏ x ∈ s, f x := Finset.prod_pos hs_pos
    rw [Ufn_mul ha_pos hprod_pos, ih hs_pos]

lemma factor_two_odd : ∀ u : ℕ, 0 < u →
    ∃ k u' : ℕ, u = 2 ^ k * u' ∧ 0 < u' ∧ u' ≤ u ∧ u' % 2 = 1 := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, by simp, hn, le_rfl, hodd⟩
    · have heven : n % 2 = 0 := by omega
      have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      rcases ih (n / 2) hhalf_lt hhalf_pos with ⟨k, u', heq, hu'pos, hu'le, hu'odd⟩
      refine ⟨k + 1, u', ?_, hu'pos, by omega, hu'odd⟩
      have : n = 2 * (n / 2) := by omega
      calc n = 2 * (n / 2) := this
        _ = 2 * (2 ^ k * u') := by rw [heq]
        _ = 2 ^ (k + 1) * u' := by ring

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_two_lt_d9
  linarith

lemma log_ratio_lower {a b B : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : b < a) (haB : a ≤ B) :
    1 / (B : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2 := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := log_two_lt_one
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hba : (b : ℝ) + 1 ≤ (a : ℝ) := by
    have : b + 1 ≤ a := by omega
    exact_mod_cast this
  have hratio_gt1 : 1 < (a : ℝ) / (b : ℝ) := (one_lt_div hb_pos).mpr (by linarith)
  have hlog_ge : 1 - ((a : ℝ) / (b : ℝ))⁻¹ ≤ Real.log ((a : ℝ) / (b : ℝ)) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have hdiv_ge : Real.log ((a : ℝ) / (b : ℝ)) ≤ Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    have hlogpos : 0 ≤ Real.log ((a : ℝ) / (b : ℝ)) := (Real.log_pos hratio_gt1).le
    nlinarith
  have hfrac : 1 - ((a : ℝ) / (b : ℝ))⁻¹ = ((a : ℝ) - (b : ℝ)) / (a : ℝ) := by
    rw [inv_div]
    field_simp [ha_pos.ne']
  have ha_le_B : (a : ℝ) ≤ (B : ℝ) := by exact_mod_cast haB
  have hstep : 1 / (B : ℝ) ≤ ((a : ℝ) - (b : ℝ)) / (a : ℝ) := by
    rw [div_le_div_iff₀ hB_pos ha_pos]
    nlinarith
  linarith

lemma log2_eq_pow_mul_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    Real.log (a : ℝ) / Real.log 2 - Real.log (b : ℝ) / Real.log 2 - (r : ℝ) =
      Real.log ((a : ℝ) / ((2 ^ r * b : ℕ) : ℝ)) / Real.log 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < ((2 ^ r * b : ℕ) : ℝ) := by
    have : 0 < 2 ^ r * b := Nat.mul_pos (by positivity) hb
    exact_mod_cast this
  rw [Real.log_div ha_pos.ne' hden_pos.ne']
  have hmul : Real.log ((2 ^ r * b : ℕ) : ℝ) = (r : ℝ) * Real.log 2 + Real.log (b : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity : (0 : ℝ) < (2 : ℝ) ^ r).ne' hb_pos.ne', Real.log_pow]
  rw [hmul]
  field_simp [hlog2pos.ne']
  ring

lemma log2_add_pow_eq_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    Real.log (a : ℝ) / Real.log 2 - Real.log (b : ℝ) / Real.log 2 + (r : ℝ) =
      Real.log (((2 ^ r * a : ℕ) : ℝ) / (b : ℝ)) / Real.log 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum_pos : (0 : ℝ) < ((2 ^ r * a : ℕ) : ℝ) := by
    have : 0 < 2 ^ r * a := Nat.mul_pos (by positivity) ha
    exact_mod_cast this
  rw [Real.log_div hnum_pos.ne' hb_pos.ne']
  have hmul : Real.log ((2 ^ r * a : ℕ) : ℝ) = (r : ℝ) * Real.log 2 + Real.log (a : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity : (0 : ℝ) < (2 : ℝ) ^ r).ne' ha_pos.ne', Real.log_pow]
  rw [hmul]
  field_simp [hlog2pos.ne']
  ring

lemma norm_Ufn_sub_ge {M u v : ℕ} (hM : 0 < M)
    (hu0 : 0 < u) (huM : u ≤ 4 * M)
    (hv0 : 0 < v) (hvM : v ≤ M) (hv_odd : v % 2 = 1)
    (hneq : ∀ j : ℕ, u ≠ 2 ^ j * v) :
    1 / (2 * (M : ℝ)) ≤ ‖Ufn u - Ufn v‖ := by
  rcases factor_two_odd u hu0 with ⟨k, u', hu_eq, hu'0, hu'le, hu'odd⟩
  have hu'M : u' ≤ 4 * M := le_trans hu'le huM
  have hu'_ne_v : u' ≠ v := by
    intro h
    exact hneq k (by rw [hu_eq, h])
  have hUu : Ufn u = Ufn u' := by
    rw [hu_eq]
    exact Ufn_pow_two_mul k hu'0
  rw [hUu]
  let θ : ℝ := Real.log (u' : ℝ) / Real.log 2 - Real.log (v : ℝ) / Real.log 2
  let m : ℤ := ⌊θ⌋
  let δ : ℝ := θ - (m : ℝ)
  have hδ0 : 0 ≤ δ := by
    dsimp only [δ, m]
    linarith [Int.floor_le θ]
  have hδ1 : δ < 1 := by
    dsimp only [δ, m]
    linarith [Int.lt_floor_add_one θ]
  have hnorm_eq : ‖Ufn u' - Ufn v‖ = ‖eUnit δ - 1‖ := by
    have hsplit : Ufn u' - Ufn v = Ufn v * (eUnit δ - 1) := by
      rw [mul_sub, mul_one]
      have hmul : Ufn v * eUnit δ = Ufn u' := by
        unfold Ufn
        rw [← eUnit_add]
        have hstep : Real.log (v : ℝ) / Real.log 2 + δ =
            Real.log (u' : ℝ) / Real.log 2 + ((-m : ℤ) : ℝ) := by
          dsimp only [δ, θ]
          push_cast
          ring
        rw [hstep, eUnit_add, eUnit_int (-m), mul_one]
      rw [hmul]
    rw [hsplit, norm_mul, norm_Ufn, one_mul]
  rw [hnorm_eq]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu'_pos : (0 : ℝ) < (u' : ℝ) := by exact_mod_cast hu'0
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv0
  have hδ_lb : 1 / (8 * (M : ℝ)) ≤ δ := by
    by_cases hm : 0 ≤ m
    · let r : ℕ := m.toNat
      have hmr : (m : ℝ) = (r : ℝ) := by
        have : (m : ℤ) = (r : ℤ) := (Int.toNat_of_nonneg hm).symm
        exact_mod_cast this
      have hδ_eq : δ = Real.log ((u' : ℝ) / ((2 ^ r * v : ℕ) : ℝ)) / Real.log 2 := by
        dsimp only [δ, θ]
        rw [hmr]
        exact log2_eq_pow_mul_ratio hu'0 hv0 r
      have hden_pos : 0 < 2 ^ r * v := Nat.mul_pos (by positivity) hv0
      have hden_pos_r : (0 : ℝ) < ((2 ^ r * v : ℕ) : ℝ) := by exact_mod_cast hden_pos
      have hratio_ge1 : 1 ≤ (u' : ℝ) / ((2 ^ r * v : ℕ) : ℝ) := by
        have hlog_nn : 0 ≤ Real.log ((u' : ℝ) / ((2 ^ r * v : ℕ) : ℝ)) := by
          have : 0 ≤ δ * Real.log 2 := mul_nonneg hδ0 hlog2pos.le
          rw [hδ_eq, div_mul_cancel₀ _ hlog2pos.ne'] at this
          exact this
        by_contra hlt
        push_neg at hlt
        have := Real.log_neg (div_pos hu'_pos hden_pos_r) hlt
        linarith
      have hle_nat : 2 ^ r * v ≤ u' := by
        have h1 : ((2 ^ r * v : ℕ) : ℝ) ≤ (u' : ℝ) := (one_le_div hden_pos_r).mp hratio_ge1
        exact_mod_cast h1
      have hne_nat : 2 ^ r * v ≠ u' := by
        intro heq
        by_cases hr : r = 0
        · rw [hr] at heq
          simp at heq
          exact hu'_ne_v heq.symm
        · have heven : (2 ^ r * v) % 2 = 0 := by
            have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 hr
            exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd v)
          omega
      have hlt_nat : 2 ^ r * v < u' := lt_of_le_of_ne hle_nat hne_nat
      have h8M : ((8 * M : ℕ) : ℝ) = 8 * (M : ℝ) := by push_cast; ring
      rw [hδ_eq, ← h8M]
      exact log_ratio_lower (B := 8 * M) hu'0 hden_pos hlt_nat (by omega)
    · push_neg at hm
      let r : ℕ := (-m).toNat
      have hr_pos : 0 < r := by omega
      have hmr : (m : ℝ) = -((r : ℝ)) := by
        have : (-m : ℤ) = (r : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have h1 : (m : ℤ) = -(r : ℤ) := by omega
        exact_mod_cast h1
      have hδ_eq : δ = Real.log (((2 ^ r * u' : ℕ) : ℝ) / (v : ℝ)) / Real.log 2 := by
        dsimp only [δ, θ]
        rw [hmr, sub_neg_eq_add]
        exact log2_add_pow_eq_ratio hu'0 hv0 r
      have hnum_pos : 0 < 2 ^ r * u' := Nat.mul_pos (by positivity) hu'0
      have hnum_pos_r : (0 : ℝ) < ((2 ^ r * u' : ℕ) : ℝ) := by exact_mod_cast hnum_pos
      have hratio_ge1 : 1 ≤ ((2 ^ r * u' : ℕ) : ℝ) / (v : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (((2 ^ r * u' : ℕ) : ℝ) / (v : ℝ)) := by
          have : 0 ≤ δ * Real.log 2 := mul_nonneg hδ0 hlog2pos.le
          rw [hδ_eq, div_mul_cancel₀ _ hlog2pos.ne'] at this
          exact this
        by_contra hlt
        push_neg at hlt
        have := Real.log_neg (div_pos hnum_pos_r hv_pos) hlt
        linarith
      have hratio_lt2 : ((2 ^ r * u' : ℕ) : ℝ) / (v : ℝ) < 2 := by
        have hlog_lt : Real.log (((2 ^ r * u' : ℕ) : ℝ) / (v : ℝ)) < Real.log 2 := by
          have : δ * Real.log 2 < 1 * Real.log 2 := mul_lt_mul_of_pos_right hδ1 hlog2pos
          rw [hδ_eq, div_mul_cancel₀ _ hlog2pos.ne', one_mul] at this
          exact this
        by_contra hge
        push_neg at hge
        have := Real.log_le_log (by norm_num) hge
        linarith
      have hle_nat : v ≤ 2 ^ r * u' := by
        have h1 : (v : ℝ) ≤ ((2 ^ r * u' : ℕ) : ℝ) := (one_le_div hv_pos).mp hratio_ge1
        exact_mod_cast h1
      have hlt2_nat : 2 ^ r * u' < 2 * v := by
        have h1 : ((2 ^ r * u' : ℕ) : ℝ) < 2 * (v : ℝ) := (div_lt_iff₀ hv_pos).mp hratio_lt2
        exact_mod_cast h1
      have hne_nat : v ≠ 2 ^ r * u' := by
        intro heq
        have heven : (2 ^ r * u') % 2 = 0 := by
          have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 hr_pos.ne'
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd u')
        omega
      have hlt_nat : v < 2 ^ r * u' := lt_of_le_of_ne hle_nat hne_nat
      have h8M : ((8 * M : ℕ) : ℝ) = 8 * (M : ℝ) := by push_cast; ring
      rw [hδ_eq, ← h8M]
      exact log_ratio_lower (B := 8 * M) hnum_pos hv0 hlt_nat (by omega)
  have h1δ_lb : 1 / (8 * (M : ℝ)) ≤ 1 - δ := by
    by_cases hm1 : 0 ≤ m + 1
    · let r : ℕ := (m + 1).toNat
      have hmr : (m : ℝ) + 1 = (r : ℝ) := by
        have : (m + 1 : ℤ) = (r : ℤ) := (Int.toNat_of_nonneg hm1).symm
        exact_mod_cast this
      have h1δ_eq : 1 - δ = Real.log (((2 ^ r * v : ℕ) : ℝ) / (u' : ℝ)) / Real.log 2 := by
        have h1 : 1 - δ = -(θ - (r : ℝ)) := by
          dsimp only [δ]
          linarith [hmr]
        rw [h1]
        dsimp only [θ]
        rw [log2_eq_pow_mul_ratio hu'0 hv0 r]
        have hden_pos : (0 : ℝ) < ((2 ^ r * v : ℕ) : ℝ) := by
          have : 0 < 2 ^ r * v := Nat.mul_pos (by positivity) hv0
          exact_mod_cast this
        rw [← neg_div, ← Real.log_inv, inv_div]
      have hnum_pos : 0 < 2 ^ r * v := Nat.mul_pos (by positivity) hv0
      have hnum_pos_r : (0 : ℝ) < ((2 ^ r * v : ℕ) : ℝ) := by exact_mod_cast hnum_pos
      have hratio_gt1 : 1 < ((2 ^ r * v : ℕ) : ℝ) / (u' : ℝ) := by
        have hlog_pos : 0 < Real.log (((2 ^ r * v : ℕ) : ℝ) / (u' : ℝ)) := by
          have : 0 < (1 - δ) * Real.log 2 := mul_pos (by linarith) hlog2pos
          rw [h1δ_eq, div_mul_cancel₀ _ hlog2pos.ne'] at this
          exact this
        by_contra hle
        push_neg at hle
        have := Real.log_nonpos (div_pos hnum_pos_r hu'_pos).le hle
        linarith
      have hratio_le2 : ((2 ^ r * v : ℕ) : ℝ) / (u' : ℝ) ≤ 2 := by
        have hlog_le : Real.log (((2 ^ r * v : ℕ) : ℝ) / (u' : ℝ)) ≤ Real.log 2 := by
          have : (1 - δ) * Real.log 2 ≤ 1 * Real.log 2 :=
            mul_le_mul_of_nonneg_right (by linarith) hlog2pos.le
          rw [h1δ_eq, div_mul_cancel₀ _ hlog2pos.ne', one_mul] at this
          exact this
        by_contra hgt
        push_neg at hgt
        have := Real.log_lt_log (by norm_num) hgt
        linarith
      have hlt_nat : u' < 2 ^ r * v := by
        have h1 : (u' : ℝ) < ((2 ^ r * v : ℕ) : ℝ) := (one_lt_div hu'_pos).mp hratio_gt1
        exact_mod_cast h1
      have hle2_nat : 2 ^ r * v ≤ 2 * u' := by
        have h1 : ((2 ^ r * v : ℕ) : ℝ) ≤ 2 * (u' : ℝ) := (div_le_iff₀ hu'_pos).mp hratio_le2
        exact_mod_cast h1
      have h8M : ((8 * M : ℕ) : ℝ) = 8 * (M : ℝ) := by push_cast; ring
      rw [h1δ_eq, ← h8M]
      exact log_ratio_lower (B := 8 * M) hnum_pos hu'0 hlt_nat (by omega)
    · push_neg at hm1
      let r : ℕ := (-(m + 1)).toNat
      have hr_pos : 0 < r := by omega
      have hmr : (m : ℝ) + 1 = -((r : ℝ)) := by
        have : (-(m + 1) : ℤ) = (r : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have h1 : (m + 1 : ℤ) = -(r : ℤ) := by omega
        exact_mod_cast h1
      have h1δ_eq : 1 - δ = Real.log ((v : ℝ) / ((2 ^ r * u' : ℕ) : ℝ)) / Real.log 2 := by
        have h1 : 1 - δ = -(θ + (r : ℝ)) := by
          dsimp only [δ]
          linarith [hmr]
        rw [h1]
        dsimp only [θ]
        rw [log2_add_pow_eq_ratio hu'0 hv0 r]
        rw [← neg_div, ← Real.log_inv, inv_div]
      have hden_pos : 0 < 2 ^ r * u' := Nat.mul_pos (by positivity) hu'0
      have hden_pos_r : (0 : ℝ) < ((2 ^ r * u' : ℕ) : ℝ) := by exact_mod_cast hden_pos
      have hratio_gt1 : 1 < (v : ℝ) / ((2 ^ r * u' : ℕ) : ℝ) := by
        have hlog_pos : 0 < Real.log ((v : ℝ) / ((2 ^ r * u' : ℕ) : ℝ)) := by
          have : 0 < (1 - δ) * Real.log 2 := mul_pos (by linarith) hlog2pos
          rw [h1δ_eq, div_mul_cancel₀ _ hlog2pos.ne'] at this
          exact this
        by_contra hle
        push_neg at hle
        have := Real.log_nonpos (div_pos hv_pos hden_pos_r).le hle
        linarith
      have hlt_nat : 2 ^ r * u' < v := by
        have h1 : ((2 ^ r * u' : ℕ) : ℝ) < (v : ℝ) := (one_lt_div hden_pos_r).mp hratio_gt1
        exact_mod_cast h1
      have h8M : ((8 * M : ℕ) : ℝ) = 8 * (M : ℝ) := by push_cast; ring
      rw [h1δ_eq, ← h8M]
      exact log_ratio_lower (B := 8 * M) hv0 hden_pos hlt_nat (by omega)
  have hmin_ge : 1 / (8 * (M : ℝ)) ≤ min δ (1 - δ) := le_min hδ_lb h1δ_lb
  have hlb := norm_eUnit_sub_one δ hδ0 hδ1.le
  have h4 : 1 / (2 * (M : ℝ)) = 4 * (1 / (8 * (M : ℝ))) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    field_simp [hMpos.ne']
    ring
  linarith

-- Polynomial machinery for Direction 2
noncomputable def polyP (S : Finset ℕ) (u : ℕ → ℂ) : ℂ[X] :=
  ∏ x ∈ S, (X - C (u x))

noncomputable def polyQ (S : Finset ℕ) (u : ℕ → ℂ) : ℂ[X] :=
  ∏ x ∈ S, (1 - C (u x) * X)

lemma polyP_natDegree_le (S : Finset ℕ) (u : ℕ → ℂ) :
    (polyP S u).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyP]
  | insert a s ha ih =>
    unfold polyP at ih ⊢
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdeg1 : (X - C (u a)).natDegree = 1 := Polynomial.natDegree_X_sub_C (u a)
    exact le_trans Polynomial.natDegree_mul_le (by omega)

lemma polyQ_natDegree_le (S : Finset ℕ) (u : ℕ → ℂ) :
    (polyQ S u).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyQ]
  | insert a s ha ih =>
    unfold polyQ at ih ⊢
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdeg1 : (1 - C (u a) * X).natDegree ≤ 1 := by
      calc (1 - C (u a) * X).natDegree
          ≤ max (1 : ℂ[X]).natDegree (C (u a) * X).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max 0 1 := by
            simp only [Polynomial.natDegree_one]
            exact max_le_max le_rfl (le_trans (Polynomial.natDegree_mul_le) (by simp))
        _ = 1 := by norm_num
    exact le_trans Polynomial.natDegree_mul_le (by omega)

lemma polyQ_coeff_zero (S : Finset ℕ) (u : ℕ → ℂ) :
    (polyQ S u).coeff 0 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyQ]
  | insert a s ha ih =>
    unfold polyQ at ih ⊢
    rw [Finset.prod_insert ha, sub_mul, one_mul, Polynomial.coeff_sub,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ih]

lemma polyP_coeff_eq_polyQ_coeff (S : Finset ℕ) (u : ℕ → ℂ) :
    ∀ k ≤ S.card, (polyP S u).coeff (S.card - k) = (polyQ S u).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.card_empty] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [polyP, polyQ]
  | insert a s ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    have hP : polyP (insert a s) u = X * polyP s u - C (u a) * polyP s u := by
      unfold polyP
      rw [Finset.prod_insert ha, sub_mul]
    have hQ : polyQ (insert a s) u = polyQ s u - C (u a) * (X * polyQ s u) := by
      unfold polyQ
      rw [Finset.prod_insert ha, sub_mul, one_mul, mul_assoc]
    rw [hP, hQ, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hPgt : (polyP s u).coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyP_natDegree_le s u) (by omega))
    have hQgt : (polyQ s u).coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyQ_natDegree_le s u) (by omega))
    rcases k with _ | k'
    · simp only [Nat.sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, hPgt,
        mul_zero, sub_zero]
      exact ih 0 (Nat.zero_le _)
    · by_cases hk' : k' = s.card
      · subst hk'
        simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, hQgt,
          zero_sub]
        rw [← ih s.card le_rfl]
        simp
      · have hkle : k' + 1 ≤ s.card := by omega
        have hsub : s.card + 1 - (k' + 1) = (s.card - (k' + 1)) + 1 := by omega
        rw [hsub, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
        have hsub2 : s.card - (k' + 1) + 1 = s.card - k' := by omega
        rw [hsub2, ih (k' + 1) hkle, ih k' (by omega)]

lemma polyP_palindromic (S : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ x ∈ S, ‖u x‖ = 1) :
    ∀ k ≤ S.card,
      (polyP S u).coeff k =
        (-1 : ℂ) ^ S.card * (∏ x ∈ S, u x) * starRingEnd ℂ ((polyP S u).coeff (S.card - k)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [Finset.card_empty] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [polyP]
  | insert a s ha ih =>
    intro k hk
    have hua : ‖u a‖ = 1 := hu a (Finset.mem_insert_self a s)
    have hus : ∀ x ∈ s, ‖u x‖ = 1 := fun x hx => hu x (Finset.mem_insert_of_mem hx)
    have hmul_conj : u a * starRingEnd ℂ (u a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hua]
      norm_num
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    rw [Finset.prod_insert ha]
    have hP : polyP (insert a s) u = X * polyP s u - C (u a) * polyP s u := by
      unfold polyP
      rw [Finset.prod_insert ha, sub_mul]
    rw [hP, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, map_sub, map_mul]
    have hPgt : (polyP s u).coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyP_natDegree_le s u) (by omega))
    rcases k with _ | k'
    · simp only [Nat.sub_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, hPgt,
        zero_sub, map_zero, mul_zero, sub_zero]
      rw [ih hus 0 (Nat.zero_le _)]
      simp only [Nat.sub_zero, pow_succ]
      ring
    · by_cases hk' : k' = s.card
      · subst hk'
        simp only [Nat.sub_self, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, hPgt,
          mul_zero, sub_zero, zero_sub, map_zero, map_neg]
        rw [ih hus s.card le_rfl]
        simp only [Nat.sub_self, pow_succ]
        have hstep : (-1 : ℂ) ^ s.card * -1 * (u a * ∏ x ∈ s, u x) *
            -(starRingEnd ℂ (u a) * starRingEnd ℂ ((polyP s u).coeff 0)) =
            (u a * starRingEnd ℂ (u a)) *
              ((-1 : ℂ) ^ s.card * (∏ x ∈ s, u x) * starRingEnd ℂ ((polyP s u).coeff 0)) := by
          ring
        rw [hstep, hmul_conj, one_mul]
      · have hkle : k' + 1 ≤ s.card := by omega
        have hsub : s.card + 1 - (k' + 1) = (s.card - (k' + 1)) + 1 := by omega
        rw [hsub, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
        have hsub2 : s.card - (k' + 1) + 1 = s.card - k' := by omega
        rw [hsub2, ih hus k' (by omega), ih hus (k' + 1) hkle]
        rw [pow_succ]
        have hstep : (-1 : ℂ) ^ s.card * -1 * (u a * ∏ x ∈ s, u x) *
            (starRingEnd ℂ ((polyP s u).coeff (s.card - (k' + 1))) -
              starRingEnd ℂ (u a) * starRingEnd ℂ ((polyP s u).coeff (s.card - k'))) =
            (u a * starRingEnd ℂ (u a)) *
              ((-1 : ℂ) ^ s.card * (∏ x ∈ s, u x) * starRingEnd ℂ ((polyP s u).coeff (s.card - k'))) -
            u a * ((-1 : ℂ) ^ s.card * (∏ x ∈ s, u x) *
              starRingEnd ℂ ((polyP s u).coeff (s.card - (k' + 1)))) := by
          ring
        rw [hstep, hmul_conj, one_mul]

lemma polyQ_coeff_norm_sum_le (S : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ x ∈ S, ‖u x‖ = 1) :
    ∑ m ∈ Finset.range (S.card + 1), ‖(polyQ S u).coeff m‖ ≤ 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyQ]
  | insert a s ha ih =>
    have hua : ‖u a‖ = 1 := hu a (Finset.mem_insert_self a s)
    have hus : ∀ x ∈ s, ‖u x‖ = 1 := fun x hx => hu x (Finset.mem_insert_of_mem hx)
    rw [Finset.card_insert_of_notMem ha]
    have hQ : polyQ (insert a s) u = polyQ s u - C (u a) * (X * polyQ s u) := by
      unfold polyQ
      rw [Finset.prod_insert ha, sub_mul, one_mul, mul_assoc]
    rw [Finset.sum_range_succ']
    have h0 : ‖(polyQ (insert a s) u).coeff 0‖ = ‖(polyQ s u).coeff 0‖ := by
      rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, sub_zero]
    rw [h0]
    have hstep : ∑ m ∈ Finset.range (s.card + 1), ‖(polyQ (insert a s) u).coeff (m + 1)‖ ≤
        ∑ m ∈ Finset.range (s.card + 1), (‖(polyQ s u).coeff (m + 1)‖ + ‖(polyQ s u).coeff m‖) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      calc ‖(polyQ s u).coeff (m + 1) - u a * (polyQ s u).coeff m‖
          ≤ ‖(polyQ s u).coeff (m + 1)‖ + ‖u a * (polyQ s u).coeff m‖ := norm_sub_le _ _
        _ = ‖(polyQ s u).coeff (m + 1)‖ + ‖(polyQ s u).coeff m‖ := by
            rw [norm_mul, hua, one_mul]
    rw [Finset.sum_add_distrib] at hstep
    have hshift : (∑ m ∈ Finset.range (s.card + 1), ‖(polyQ s u).coeff (m + 1)‖) +
        ‖(polyQ s u).coeff 0‖ =
        ∑ m ∈ Finset.range (s.card + 1), ‖(polyQ s u).coeff m‖ := by
      have hlast : (polyQ s u).coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyQ_natDegree_le s u) (by omega))
      have h1 : ∑ m ∈ Finset.range (s.card + 2), ‖(polyQ s u).coeff m‖ =
          (∑ m ∈ Finset.range (s.card + 1), ‖(polyQ s u).coeff (m + 1)‖) + ‖(polyQ s u).coeff 0‖ :=
        Finset.sum_range_succ' _ _
      have h2 : ∑ m ∈ Finset.range (s.card + 2), ‖(polyQ s u).coeff m‖ =
          (∑ m ∈ Finset.range (s.card + 1), ‖(polyQ s u).coeff m‖) + ‖(polyQ s u).coeff (s.card + 1)‖ :=
        Finset.sum_range_succ _ _
      rw [hlast, norm_zero, add_zero] at h2
      linarith
    have ihs := ih hus
    rw [pow_succ]
    linarith

lemma polyQ_coeff_norm_le (S : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ x ∈ S, ‖u x‖ = 1) (m : ℕ) :
    ‖(polyQ S u).coeff m‖ ≤ 2 ^ S.card := by
  by_cases hm : m < S.card + 1
  · have hmem : m ∈ Finset.range (S.card + 1) := Finset.mem_range.mpr hm
    exact le_trans
      (Finset.single_le_sum (f := fun i => ‖(polyQ S u).coeff i‖) (fun _ _ => norm_nonneg _) hmem)
      (polyQ_coeff_norm_sum_le S u hu)
  · have hzero : (polyQ S u).coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyQ_natDegree_le S u) (by omega))
    rw [hzero, norm_zero]
    positivity

lemma Icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

lemma Icc_one_succ_left (k : ℕ) :
    Finset.Icc 1 (k + 2) = insert 1 ((Finset.Icc 1 (k + 1)).image (fun j => j + 1)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hx
    by_cases hx1 : x = 1
    · left; exact hx1
    · right; exact ⟨x - 1, by omega, by omega⟩
  · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega

lemma polyQ_insert_telescope (s : Finset ℕ) (u : ℕ → ℂ) (a : ℕ) (ha : a ∉ s) :
    ∀ k : ℕ,
      ∑ j ∈ Finset.Icc 1 (k + 1), (u a) ^ j * (polyQ (insert a s) u).coeff (k + 1 - j) =
        u a * (polyQ s u).coeff k := by
  intro k
  have hQ : polyQ (insert a s) u = polyQ s u - C (u a) * (X * polyQ s u) := by
    unfold polyQ
    rw [Finset.prod_insert ha, sub_mul, one_mul, mul_assoc]
  induction k with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.sub_self]
    rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
      mul_zero, sub_zero]
  | succ m ih =>
    rw [Icc_one_succ_left m, Finset.sum_insert]
    · have himg : ∑ j ∈ (Finset.Icc 1 (m + 1)).image (fun j => j + 1),
          (u a) ^ j * (polyQ (insert a s) u).coeff (m + 2 - j) =
          u a * ∑ j ∈ Finset.Icc 1 (m + 1),
            (u a) ^ j * (polyQ (insert a s) u).coeff (m + 1 - j) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
          rw [hsub, pow_succ]
          ring
        · intro x _ y _ hxy
          dsimp only at hxy
          omega
      rw [himg, ih]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, pow_one, hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      ring
    · simp only [Finset.mem_image, Finset.mem_Icc]
      rintro ⟨j, hj, h⟩
      omega

lemma polyQ_newton (S : Finset ℕ) (u : ℕ → ℂ) :
    ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * (polyQ S u).coeff (k + 1) =
        - ∑ j ∈ Finset.Icc 1 (k + 1), (∑ x ∈ S, (u x) ^ j) * (polyQ S u).coeff (k + 1 - j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    have hcoeff : (polyQ ∅ u).coeff (k + 1) = 0 := by
      simp [polyQ, Polynomial.coeff_one]
    simp [hcoeff]
  | insert a s ha ih =>
    intro k
    have hQ : polyQ (insert a s) u = polyQ s u - C (u a) * (X * polyQ s u) := by
      unfold polyQ
      rw [Finset.prod_insert ha, sub_mul, one_mul, mul_assoc]
    have hsplit_sum : ∑ j ∈ Finset.Icc 1 (k + 1),
        (∑ x ∈ insert a s, (u x) ^ j) * (polyQ (insert a s) u).coeff (k + 1 - j) =
        (∑ j ∈ Finset.Icc 1 (k + 1), (u a) ^ j * (polyQ (insert a s) u).coeff (k + 1 - j)) +
        (∑ j ∈ Finset.Icc 1 (k + 1),
          (∑ x ∈ s, (u x) ^ j) * (polyQ (insert a s) u).coeff (k + 1 - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_insert ha, add_mul]
    rw [hsplit_sum, polyQ_insert_telescope s u a ha k]
    have hT2 : ∑ j ∈ Finset.Icc 1 (k + 1),
        (∑ x ∈ s, (u x) ^ j) * (polyQ (insert a s) u).coeff (k + 1 - j) =
        -((k + 1 : ℕ) : ℂ) * (polyQ s u).coeff (k + 1) +
          u a * ((k : ℕ) : ℂ) * (polyQ s u).coeff k := by
      rw [Icc_one_succ k, Finset.sum_insert (by simp)]
      have htop : (polyQ (insert a s) u).coeff (k + 1 - (k + 1)) = (polyQ s u).coeff 0 := by
        simp only [Nat.sub_self]
        rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
          mul_zero, sub_zero]
      rw [htop]
      have hrest : ∑ j ∈ Finset.Icc 1 k,
          (∑ x ∈ s, (u x) ^ j) * (polyQ (insert a s) u).coeff (k + 1 - j) =
          (∑ j ∈ Finset.Icc 1 k, (∑ x ∈ s, (u x) ^ j) * (polyQ s u).coeff (k + 1 - j)) -
          u a * (∑ j ∈ Finset.Icc 1 k, (∑ x ∈ s, (u x) ^ j) * (polyQ s u).coeff (k - j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        ring
      rw [hrest]
      have hfull : (∑ x ∈ s, (u x) ^ (k + 1)) * (polyQ s u).coeff 0 +
          ∑ j ∈ Finset.Icc 1 k, (∑ x ∈ s, (u x) ^ j) * (polyQ s u).coeff (k + 1 - j) =
          ∑ j ∈ Finset.Icc 1 (k + 1), (∑ x ∈ s, (u x) ^ j) * (polyQ s u).coeff (k + 1 - j) := by
        rw [Icc_one_succ k, Finset.sum_insert (by simp)]
        simp only [Nat.sub_self]
      have hih_k1 : ∑ j ∈ Finset.Icc 1 (k + 1),
          (∑ x ∈ s, (u x) ^ j) * (polyQ s u).coeff (k + 1 - j) =
          -(((k + 1 : ℕ) : ℂ) * (polyQ s u).coeff (k + 1)) := by
        have := ih k
        linear_combination this
      have hih_k : ∑ j ∈ Finset.Icc 1 k, (∑ x ∈ s, (u x) ^ j) * (polyQ s u).coeff (k - j) =
          -(((k : ℕ) : ℂ) * (polyQ s u).coeff k) := by
        rcases k with _ | m
        · simp
        · have := ih m
          linear_combination this
      linear_combination hfull + hih_k1 - u a * hih_k
    rw [hT2, hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    push_cast
    ring

lemma polyQ_diff_bound (S : Finset ℕ) (u v : ℕ → ℂ)
    (hu : ∀ x ∈ S, ‖u x‖ = 1) (hv : ∀ x ∈ S, ‖v x‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsum : ∀ h : ℕ, 0 < h → 2 * h ≤ S.card →
      ‖∑ x ∈ S, ((u x) ^ h - (v x) ^ h)‖ ≤ ε) :
    ∀ k : ℕ, 2 * k ≤ S.card →
      ‖(polyQ S u).coeff k - (polyQ S v).coeff k‖ ≤
        (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1) ^ k * ε := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | m
    · rw [polyQ_coeff_zero, polyQ_coeff_zero, sub_self, norm_zero]
      positivity
    · have hnewt_u := polyQ_newton S u m
      have hnewt_v := polyQ_newton S v m
      have hdiff : ((m + 1 : ℕ) : ℂ) * ((polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1)) =
          - ∑ j ∈ Finset.Icc 1 (m + 1),
              ((∑ x ∈ S, ((u x) ^ j - (v x) ^ j)) * (polyQ S u).coeff (m + 1 - j) +
               (∑ x ∈ S, (v x) ^ j) *
                 ((polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j))) := by
        have hsub : ((m + 1 : ℕ) : ℂ) * ((polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1)) =
            ((m + 1 : ℕ) : ℂ) * (polyQ S u).coeff (m + 1) -
            ((m + 1 : ℕ) : ℂ) * (polyQ S v).coeff (m + 1) := by ring
        rw [hsub, hnewt_u, hnewt_v]
        have hcomb : - (∑ j ∈ Finset.Icc 1 (m + 1), (∑ x ∈ S, (u x) ^ j) * (polyQ S u).coeff (m + 1 - j)) -
            - (∑ j ∈ Finset.Icc 1 (m + 1), (∑ x ∈ S, (v x) ^ j) * (polyQ S v).coeff (m + 1 - j)) =
            - ∑ j ∈ Finset.Icc 1 (m + 1),
                ((∑ x ∈ S, (u x) ^ j) * (polyQ S u).coeff (m + 1 - j) -
                 (∑ x ∈ S, (v x) ^ j) * (polyQ S v).coeff (m + 1 - j)) := by
          rw [Finset.sum_sub_distrib]
          ring
        rw [hcomb]
        apply congrArg Neg.neg
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_sub_distrib]
        ring
      have hnorm_lhs : ((m + 1 : ℕ) : ℝ) * ‖(polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1)‖ ≤
          ∑ j ∈ Finset.Icc 1 (m + 1),
            (ε * (2 : ℝ) ^ S.card +
              (S.card : ℝ) * ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖) := by
        have h1 : ‖((m + 1 : ℕ) : ℂ) * ((polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1))‖ =
            ((m + 1 : ℕ) : ℝ) * ‖(polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1)‖ := by
          rw [norm_mul, Complex.norm_natCast]
        rw [← h1, hdiff, norm_neg]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
        simp only [Finset.mem_Icc] at hj
        have htri : ‖(∑ x ∈ S, ((u x) ^ j - (v x) ^ j)) * (polyQ S u).coeff (m + 1 - j) +
            (∑ x ∈ S, (v x) ^ j) *
              ((polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j))‖ ≤
            ‖∑ x ∈ S, ((u x) ^ j - (v x) ^ j)‖ * ‖(polyQ S u).coeff (m + 1 - j)‖ +
            ‖∑ x ∈ S, (v x) ^ j‖ *
              ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖ := by
          calc _ ≤ ‖(∑ x ∈ S, ((u x) ^ j - (v x) ^ j)) * (polyQ S u).coeff (m + 1 - j)‖ +
                   ‖(∑ x ∈ S, (v x) ^ j) *
                     ((polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j))‖ :=
                 norm_add_le _ _
            _ = _ := by rw [norm_mul, norm_mul]
        have hp_diff : ‖∑ x ∈ S, ((u x) ^ j - (v x) ^ j)‖ ≤ ε :=
          hsum j (by omega) (by omega)
        have hq_bd : ‖(polyQ S u).coeff (m + 1 - j)‖ ≤ (2 : ℝ) ^ S.card :=
          polyQ_coeff_norm_le S u hu (m + 1 - j)
        have hp_v : ‖∑ x ∈ S, (v x) ^ j‖ ≤ (S.card : ℝ) := by
          calc ‖∑ x ∈ S, (v x) ^ j‖
              ≤ ∑ x ∈ S, ‖(v x) ^ j‖ := norm_sum_le _ _
            _ = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
                  rw [norm_pow, hv x hx, one_pow]
            _ = (S.card : ℝ) := by simp
        have hmul1 : ‖∑ x ∈ S, ((u x) ^ j - (v x) ^ j)‖ * ‖(polyQ S u).coeff (m + 1 - j)‖ ≤
            ε * (2 : ℝ) ^ S.card :=
          mul_le_mul hp_diff hq_bd (norm_nonneg _) hε
        have hmul2 : ‖∑ x ∈ S, (v x) ^ j‖ *
            ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖ ≤
            (S.card : ℝ) * ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖ :=
          mul_le_mul_of_nonneg_right hp_v (norm_nonneg _)
        linarith
      have hcard_Icc : (Finset.Icc 1 (m + 1)).card = m + 1 := by simp
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard_Icc, nsmul_eq_mul, ← Finset.mul_sum] at hnorm_lhs
      have hih_sum : ∑ j ∈ Finset.Icc 1 (m + 1),
          ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖ ≤
          (2 : ℝ) ^ S.card * ε * ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r := by
        have hterm_le : ∀ j ∈ Finset.Icc 1 (m + 1),
            ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖ ≤
              (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1) ^ (m + 1 - j) * ε := by
          intro j hj
          simp only [Finset.mem_Icc] at hj
          exact ih (m + 1 - j) (by omega) (by omega)
        have hbij : ∑ j ∈ Finset.Icc 1 (m + 1), ((S.card : ℝ) + 1) ^ (m + 1 - j) =
            ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r := by
          have himg : (Finset.Icc 1 (m + 1)).image (fun j => m + 1 - j) = Finset.range (m + 1) := by
            ext r
            simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro hr; exact ⟨m + 1 - r, by omega, by omega⟩
          rw [← himg, Finset.sum_image]
          intro a ha b hb hab
          dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          omega
        calc ∑ j ∈ Finset.Icc 1 (m + 1),
              ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖
            ≤ ∑ j ∈ Finset.Icc 1 (m + 1),
                (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1) ^ (m + 1 - j) * ε :=
              Finset.sum_le_sum hterm_le
          _ = (2 : ℝ) ^ S.card * ε *
                ∑ j ∈ Finset.Icc 1 (m + 1), ((S.card : ℝ) + 1) ^ (m + 1 - j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = (2 : ℝ) ^ S.card * ε * ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r := by
              rw [hbij]
      have hgeom : (S.card : ℝ) * ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r =
          ((S.card : ℝ) + 1) ^ (m + 1) - 1 := by
        have h := geom_sum_mul ((S.card : ℝ) + 1) (m + 1)
        linarith
      have hterm0 : (polyQ S u).coeff 0 - (polyQ S v).coeff 0 = 0 := by
        rw [polyQ_coeff_zero, polyQ_coeff_zero, sub_self]
      -- Note: even simpler, m + 1 ≤ S.card and (S.card : ℝ) * ∑_{r=0}^m = (n+1)^(m+1) - 1,
      -- and we get (m + 1) + (n + 1)^(m + 1) - 1 ≤ (m + 1) * (n + 1)^(m + 1)!
      have hbound1 : ((m + 1 : ℕ) : ℝ) * ‖(polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1)‖ ≤
          (2 : ℝ) ^ S.card * ε * (((m + 1 : ℕ) : ℝ) + ((S.card : ℝ) + 1) ^ (m + 1) - 1) := by
        have hmul_s : (S.card : ℝ) *
            ∑ j ∈ Finset.Icc 1 (m + 1),
              ‖(polyQ S u).coeff (m + 1 - j) - (polyQ S v).coeff (m + 1 - j)‖ ≤
            (S.card : ℝ) *
              ((2 : ℝ) ^ S.card * ε * ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r) :=
          mul_le_mul_of_nonneg_left hih_sum (Nat.cast_nonneg _)
        have heq_rhs : (S.card : ℝ) *
            ((2 : ℝ) ^ S.card * ε * ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r) =
            (2 : ℝ) ^ S.card * ε * (((S.card : ℝ) + 1) ^ (m + 1) - 1) := by
          calc _ = (2 : ℝ) ^ S.card * ε *
                    ((S.card : ℝ) * ∑ r ∈ Finset.range (m + 1), ((S.card : ℝ) + 1) ^ r) := by ring
            _ = _ := by rw [hgeom]
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ ((S.card : ℝ) + 1) ^ (m + 1) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S.card])
      have hfactor_le : ((m + 1 : ℕ) : ℝ) + ((S.card : ℝ) + 1) ^ (m + 1) - 1 ≤
          ((m + 1 : ℕ) : ℝ) * ((S.card : ℝ) + 1) ^ (m + 1) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        nlinarith
      have hnonneg : 0 ≤ (2 : ℝ) ^ S.card * ε := by positivity
      have hbound2 : ((m + 1 : ℕ) : ℝ) * ‖(polyQ S u).coeff (m + 1) - (polyQ S v).coeff (m + 1)‖ ≤
          ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ S.card * ((S.card : ℝ) + 1) ^ (m + 1) * ε) := by
        have hmul := mul_le_mul_of_nonneg_left hfactor_le hnonneg
        linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact le_of_mul_le_mul_left hbound2 hm1_pos

lemma nat_add_one_lt_eight_pow (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) < (8 : ℝ) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hih := ih (by omega)
      push_cast at hih ⊢
      rw [pow_succ]
      nlinarith

end CollatzDriftReconstructionProof

theorem Conjectures.Collatz.DriftReconstruction : (by
  classical
  exact (let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); ∀ (M : ℕ) (S : Finset ℕ), 0 < M → (∀ x ∈ S, 0 < x ∧ x ≤ M ∧ x % 2 = 1) → (let n := S.card; ((∀ y ∈ S, ∃ x ∈ S, ∃ j : ℕ, 0 < j ∧ 3 * x + 1 = 2 ^ j * y) ↔ ((∃ a : ℕ, (∏ x ∈ S, (3 * x + 1)) = 2 ^ a * (∏ x ∈ S, x)) ∧ (∀ h : ℕ, 0 < h → 2 * h ≤ n → (64 * (M : ℝ) ^ 2) ^ n * ‖∑ x ∈ S, ((U (3 * x + 1)) ^ h - (U x) ^ h)‖ ≤ 1)))))) := by
  classical
  dsimp only
  intro M S hM hS
  have hU_eq : ∀ x : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)) =
        CollatzDriftReconstructionProof.Ufn x := fun _ => rfl
  simp_rw [hU_eq]
  constructor
  · -- Direction 1: closure implies product identity and vanishing power sums
    intro hclosed
    choose g hgS j hjpos hgj using fun y (hy : y ∈ S) => hclosed y hy
    let g' : ℕ → ℕ := fun y => if hy : y ∈ S then g y hy else 0
    let j' : ℕ → ℕ := fun y => if hy : y ∈ S then j y hy else 0
    have hgj' : ∀ y ∈ S, g' y ∈ S ∧ 0 < j' y ∧ 3 * g' y + 1 = 2 ^ j' y * y := by
      intro y hy
      simp only [g', j', dif_pos hy]
      exact ⟨hgS y hy, hjpos y hy, hgj y hy⟩
    have hinj : Set.InjOn g' S := by
      intro y1 hy1 y2 hy2 heq
      have hy1S : y1 ∈ S := hy1
      have hy2S : y2 ∈ S := hy2
      have h1 := (hgj' y1 hy1S).2.2
      have h2 := (hgj' y2 hy2S).2.2
      rw [heq] at h1
      have heq2 : 2 ^ j' y1 * y1 = 2 ^ j' y2 * y2 := by omega
      have hodd1 : y1 % 2 = 1 := (hS y1 hy1S).2.2
      have hodd2 : y2 % 2 = 1 := (hS y2 hy2S).2.2
      have hj_eq : j' y1 = j' y2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : 2 ^ j' y1 * y1 = 2 ^ j' y1 * (2 ^ (j' y2 - j' y1) * y2) := by
            rw [← mul_assoc, ← pow_add]
            have : j' y1 + (j' y2 - j' y1) = j' y2 := by omega
            rw [this, heq2]
          have hcancel : y1 = 2 ^ (j' y2 - j' y1) * y2 :=
            Nat.eq_of_mul_eq_mul_left (by positivity) hd
          have h2dvd : 2 ∣ 2 ^ (j' y2 - j' y1) := dvd_pow_self 2 (by omega)
          have : y1 % 2 = 0 := by
            rw [hcancel]
            exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd y2)
          omega
        · have hd : 2 ^ j' y2 * (2 ^ (j' y1 - j' y2) * y1) = 2 ^ j' y2 * y2 := by
            rw [← mul_assoc, ← pow_add]
            have : j' y2 + (j' y1 - j' y2) = j' y1 := by omega
            rw [this, heq2]
          have hcancel : 2 ^ (j' y1 - j' y2) * y1 = y2 :=
            Nat.eq_of_mul_eq_mul_left (by positivity) hd
          have h2dvd : 2 ∣ 2 ^ (j' y1 - j' y2) := dvd_pow_self 2 (by omega)
          have : y2 % 2 = 0 := by
            rw [← hcancel]
            exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd y1)
          omega
      rw [hj_eq] at heq2
      exact Nat.eq_of_mul_eq_mul_left (by positivity) heq2
    have hmaps : Set.MapsTo g' S S := fun y hy => (hgj' y hy).1
    have hbij : Set.BijOn g' S S :=
      ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le g' hmaps hinj le_rfl⟩
    constructor
    · refine ⟨∑ y ∈ S, j' y, ?_⟩
      have hprod_reindex : ∏ x ∈ S, (3 * x + 1) = ∏ y ∈ S, (3 * g' y + 1) :=
        (Finset.prod_bij (fun y _ => g' y) (fun y hy => (hgj' y hy).1)
          (fun y1 hy1 y2 hy2 h => hinj hy1 hy2 h)
          (fun x hx => by
            rcases hbij.2.2 hx with ⟨y, hy, rfl⟩
            exact ⟨y, hy, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hprod_reindex]
      have hprod_eq : ∏ y ∈ S, (3 * g' y + 1) = ∏ y ∈ S, (2 ^ j' y * y) :=
        Finset.prod_congr rfl fun y hy => (hgj' y hy).2.2
      rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    · intro h _ _
      have hsum_reindex : ∑ x ∈ S, CollatzDriftReconstructionProof.Ufn (3 * x + 1) ^ h =
          ∑ y ∈ S, CollatzDriftReconstructionProof.Ufn (3 * g' y + 1) ^ h :=
        (Finset.sum_bij (fun y _ => g' y) (fun y hy => (hgj' y hy).1)
          (fun y1 hy1 y2 hy2 h => hinj hy1 hy2 h)
          (fun x hx => by
            rcases hbij.2.2 hx with ⟨y, hy, rfl⟩
            exact ⟨y, hy, rfl⟩)
          (fun _ _ => rfl)).symm
      have hsum_eq : ∑ y ∈ S, CollatzDriftReconstructionProof.Ufn (3 * g' y + 1) ^ h =
          ∑ y ∈ S, CollatzDriftReconstructionProof.Ufn y ^ h := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [(hgj' y hy).2.2, CollatzDriftReconstructionProof.Ufn_pow_two_mul _ (hS y hy).1]
      rw [Finset.sum_sub_distrib, hsum_reindex, hsum_eq, sub_self, norm_zero, mul_zero]
      norm_num
  · -- Direction 2: product identity + small power sums imply closure
    rintro ⟨⟨a, hprod⟩, hsum⟩
    intro y hy
    by_contra hno
    push_neg at hno
    let n : ℕ := S.card
    have hn_pos : 1 ≤ n := Finset.card_pos.mpr ⟨y, hy⟩
    have hn_le_M : n ≤ M := by
      have hsub : S ⊆ Finset.Icc 1 M := by
        intro x hx
        simp only [Finset.mem_Icc]
        have hx' := hS x hx
        omega
      calc n = S.card := rfl
        _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
        _ = M := by simp
    let u : ℕ → ℂ := fun x => CollatzDriftReconstructionProof.Ufn (3 * x + 1)
    let v : ℕ → ℂ := fun x => CollatzDriftReconstructionProof.Ufn x
    have hu_norm : ∀ x ∈ S, ‖u x‖ = 1 := fun x _ => CollatzDriftReconstructionProof.norm_Ufn _
    have hv_norm : ∀ x ∈ S, ‖v x‖ = 1 := fun x _ => CollatzDriftReconstructionProof.norm_Ufn _
    -- Step A: Equal products of roots
    have hroot_prod : ∏ x ∈ S, u x = ∏ x ∈ S, v x := by
      have hpos1 : ∀ x ∈ S, 0 < 3 * x + 1 := fun _ _ => by omega
      have hpos2 : ∀ x ∈ S, 0 < x := fun x hx => (hS x hx).1
      rw [← CollatzDriftReconstructionProof.Ufn_prod S (fun x => 3 * x + 1) hpos1,
        ← CollatzDriftReconstructionProof.Ufn_prod S (fun x => x) hpos2, hprod]
      exact CollatzDriftReconstructionProof.Ufn_pow_two_mul a (Finset.prod_pos hpos2)
    have hprod_norm : ‖∏ x ∈ S, u x‖ = 1 := by
      rw [Complex.norm_prod]
      calc ∏ x ∈ S, ‖u x‖ = ∏ _x ∈ S, (1 : ℝ) := Finset.prod_congr rfl fun x hx => hu_norm x hx
        _ = 1 := by simp
    -- Step B: Upper bound on ‖(polyP S u).eval (v y)‖
    let B : ℝ := (64 * (M : ℝ) ^ 2) ^ n
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hBpos : 0 < B := by positivity
    let ε : ℝ := 1 / B
    have hε_nn : 0 ≤ ε := by positivity
    have hsum_eps : ∀ h : ℕ, 0 < h → 2 * h ≤ S.card →
        ‖∑ x ∈ S, ((u x) ^ h - (v x) ^ h)‖ ≤ ε := by
      intro h hh1 hh2
      have h1 := hsum h hh1 hh2
      rw [le_div_iff₀ hBpos]
      linarith
    have hQ_diff := CollatzDriftReconstructionProof.polyQ_diff_bound S u v hu_norm hv_norm hε_nn hsum_eps
    have hP_coeff_bd : ∀ k ∈ Finset.range (n + 1),
        ‖(CollatzDriftReconstructionProof.polyP S u).coeff k -
          (CollatzDriftReconstructionProof.polyP S v).coeff k‖ ≤
        (4 * (M : ℝ)) ^ n * ε := by
      intro k hk
      have hkle : k ≤ S.card := by
        simp only [Finset.mem_range, n] at hk
        omega
      have hstep_r : ∀ r : ℕ, 2 * r ≤ S.card →
          ‖(CollatzDriftReconstructionProof.polyQ S u).coeff r -
            (CollatzDriftReconstructionProof.polyQ S v).coeff r‖ ≤
          (4 * (M : ℝ)) ^ n * ε := by
        intro r hr
        have h1 := hQ_diff r hr
        have hr_le : r ≤ n := by omega
        have hn1_le : (S.card : ℝ) + 1 ≤ 2 * (M : ℝ) := by
          have : S.card ≤ M := hn_le_M
          have h1 : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith
        have hpow_le : ((S.card : ℝ) + 1) ^ r ≤ (2 * (M : ℝ)) ^ n := by
          have h2M_ge1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            linarith
          calc ((S.card : ℝ) + 1) ^ r
              ≤ (2 * (M : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hn1_le r
            _ ≤ (2 * (M : ℝ)) ^ n := pow_le_pow_right₀ h2M_ge1 hr_le
        have hmul : (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1) ^ r ≤ (4 * (M : ℝ)) ^ n := by
          calc (2 : ℝ) ^ S.card * ((S.card : ℝ) + 1) ^ r
              ≤ (2 : ℝ) ^ n * (2 * (M : ℝ)) ^ n :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = (4 * (M : ℝ)) ^ n := by
                rw [← mul_pow]
                ring
        exact le_trans h1 (mul_le_mul_of_nonneg_right hmul hε_nn)
      by_cases h2k : 2 * k ≤ S.card
      · have hpal_u := CollatzDriftReconstructionProof.polyP_palindromic S u hu_norm k hkle
        have hpal_v := CollatzDriftReconstructionProof.polyP_palindromic S v hv_norm k hkle
        rw [hpal_u, hpal_v, ← hroot_prod, ← mul_sub, ← map_sub, norm_mul, norm_mul,
          norm_pow, norm_neg, norm_one, one_pow, one_mul, hprod_norm, one_mul, Complex.norm_conj,
          CollatzDriftReconstructionProof.polyP_coeff_eq_polyQ_coeff S u k hkle,
          CollatzDriftReconstructionProof.polyP_coeff_eq_polyQ_coeff S v k hkle]
        exact hstep_r k h2k
      · have h2nk : 2 * (S.card - k) ≤ S.card := by omega
        have hk_eq : k = S.card - (S.card - k) := by omega
        rw [hk_eq,
          CollatzDriftReconstructionProof.polyP_coeff_eq_polyQ_coeff S u (S.card - k) (by omega),
          CollatzDriftReconstructionProof.polyP_coeff_eq_polyQ_coeff S v (S.card - k) (by omega)]
        exact hstep_r (S.card - k) h2nk
    have hB_eval_zero : (CollatzDriftReconstructionProof.polyP S v).eval (v y) = 0 := by
      unfold CollatzDriftReconstructionProof.polyP
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hy (by simp)
    have hA_eval_upper : ‖(CollatzDriftReconstructionProof.polyP S u).eval (v y)‖ ≤
        ((n : ℝ) + 1) * (4 * (M : ℝ)) ^ n * ε := by
      have hdiff_eval : (CollatzDriftReconstructionProof.polyP S u).eval (v y) =
          ∑ k ∈ Finset.range (n + 1),
            ((CollatzDriftReconstructionProof.polyP S u).coeff k -
              (CollatzDriftReconstructionProof.polyP S v).coeff k) * (v y) ^ k := by
        have h1 : (CollatzDriftReconstructionProof.polyP S u).eval (v y) =
            (CollatzDriftReconstructionProof.polyP S u).eval (v y) -
              (CollatzDriftReconstructionProof.polyP S v).eval (v y) := by
          rw [hB_eval_zero, sub_zero]
        rw [h1,
          Polynomial.eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt
            (CollatzDriftReconstructionProof.polyP_natDegree_le S u) (Nat.lt_succ_self S.card)),
          Polynomial.eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt
            (CollatzDriftReconstructionProof.polyP_natDegree_le S v) (Nat.lt_succ_self S.card)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdiff_eval]
      calc ‖∑ k ∈ Finset.range (n + 1),
              ((CollatzDriftReconstructionProof.polyP S u).coeff k -
                (CollatzDriftReconstructionProof.polyP S v).coeff k) * (v y) ^ k‖
          ≤ ∑ k ∈ Finset.range (n + 1),
              ‖((CollatzDriftReconstructionProof.polyP S u).coeff k -
                (CollatzDriftReconstructionProof.polyP S v).coeff k) * (v y) ^ k‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (n + 1),
              ‖(CollatzDriftReconstructionProof.polyP S u).coeff k -
                (CollatzDriftReconstructionProof.polyP S v).coeff k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_pow, hv_norm y hy, one_pow, mul_one]
        _ ≤ ∑ _k ∈ Finset.range (n + 1), ((4 * (M : ℝ)) ^ n * ε) :=
            Finset.sum_le_sum hP_coeff_bd
        _ = ((n : ℝ) + 1) * (4 * (M : ℝ)) ^ n * ε := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    -- Step C: Lower bound on ‖(polyP S u).eval (v y)‖ from phase separation
    have hA_eval_lower : (1 / (2 * (M : ℝ))) ^ n ≤
        ‖(CollatzDriftReconstructionProof.polyP S u).eval (v y)‖ := by
      unfold CollatzDriftReconstructionProof.polyP
      rw [Polynomial.eval_prod, Complex.norm_prod]
      have hfactor : ∀ x ∈ S, 1 / (2 * (M : ℝ)) ≤ ‖Polynomial.eval (v y) (Polynomial.X - Polynomial.C (u x))‖ := by
        intro x hx
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [norm_sub_rev]
        have hx' := hS x hx
        have hy' := hS y hy
        have hneq_all : ∀ j : ℕ, 3 * x + 1 ≠ 2 ^ j * y := by
          intro j
          rcases j with _ | j'
          · simp
            omega
          · exact hno x hx (j' + 1) (by omega)
        exact CollatzDriftReconstructionProof.norm_Ufn_sub_ge hM
          (by omega) (by omega) hy'.1 hy'.2.1 hy'.2.2 hneq_all
      have hprod_ge : ∀ (T : Finset ℕ), (∀ x ∈ T, 1 / (2 * (M : ℝ)) ≤
          ‖Polynomial.eval (v y) (Polynomial.X - Polynomial.C (u x))‖) →
          (1 / (2 * (M : ℝ))) ^ T.card ≤
            ∏ x ∈ T, ‖Polynomial.eval (v y) (Polynomial.X - Polynomial.C (u x))‖ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hT
          rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
          have ha_le := hT a (Finset.mem_insert_self a s)
          have hs_le := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
          have hc_nn : (0 : ℝ) ≤ 1 / (2 * (M : ℝ)) := by positivity
          exact mul_le_mul ha_le hs_le (pow_nonneg hc_nn _) (le_trans hc_nn ha_le)
      exact hprod_ge S hfactor
    -- Step D: Contradiction between upper and lower bounds
    have hineq : (1 / (2 * (M : ℝ))) ^ n ≤ ((n : ℝ) + 1) * (4 * (M : ℝ)) ^ n * ε :=
      le_trans hA_eval_lower hA_eval_upper
    have hmulB : (1 / (2 * (M : ℝ))) ^ n * B ≤ ((n : ℝ) + 1) * (4 * (M : ℝ)) ^ n := by
      have h1 := mul_le_mul_of_nonneg_right hineq hBpos.le
      have hcancel : ((n : ℝ) + 1) * (4 * (M : ℝ)) ^ n * ε * B =
          ((n : ℝ) + 1) * (4 * (M : ℝ)) ^ n := by
        dsimp only [ε]
        field_simp [hBpos.ne']
      linarith
    have hlhs : (1 / (2 * (M : ℝ))) ^ n * B = (8 : ℝ) ^ n * (4 * (M : ℝ)) ^ n := by
      dsimp only [B]
      rw [← mul_pow, ← mul_pow]
      apply congrArg (fun z : ℝ => z ^ n)
      field_simp [hMpos.ne']
      ring
    rw [hlhs] at hmulB
    have h4M_pos : (0 : ℝ) < (4 * (M : ℝ)) ^ n := by positivity
    have h8_le : (8 : ℝ) ^ n ≤ (n : ℝ) + 1 := le_of_mul_le_mul_right hmulB h4M_pos
    have h8_gt := CollatzDriftReconstructionProof.nat_add_one_lt_eight_pow n hn_pos
    linarith
