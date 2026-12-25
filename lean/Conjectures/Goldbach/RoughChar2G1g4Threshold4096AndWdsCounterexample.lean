import Mathlib

private noncomputable def CentDef (x : ℝ) : ℝ := x ^ x / (x - 1) ^ (x - 1)
private noncomputable def RfnDef (z : ℝ) : ℝ := (1 + z) / (1 - z)
private noncomputable def LfnDef (z : ℝ) : ℝ := (2 : ℝ) ^ (z / (1 - z)) * CentDef (RfnDef z)
private noncomputable def MfnDef (z : ℝ) : ℝ := CentDef (RfnDef z)
private noncomputable def EfnDef (x : ℝ) : ℝ := 2 * CentDef x

private noncomputable def hasse2Def (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.Icc 2 p.natDegree,
    Polynomial.C ((Nat.choose k 2 : ZMod 2) * p.coeff k) * Polynomial.X ^ (k - 2)

private lemma cent_pos {x : ℝ} (hx : 1 < x) : 0 < CentDef x := by
  unfold CentDef
  exact div_pos (Real.rpow_pos_of_pos (by linarith) x) (Real.rpow_pos_of_pos (by linarith) (x - 1))

private lemma pow_c_eval (b c h : ℕ) (hc : 0 < c) (hcb : c < b) :
    ((2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ))) ^ (c : ℝ) =
      ((2 ^ h * b ^ b : ℕ) : ℝ) / ((c ^ c * (b - c) ^ (b - c) : ℕ) : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans hc hcb
  have hbc_nat : 0 < b - c := Nat.sub_pos_of_lt hcb
  have hbc_pos : (0 : ℝ) < ((b - c : ℕ) : ℝ) := by exact_mod_cast hbc_nat
  have hbc_cast : ((b - c : ℕ) : ℝ) = (b : ℝ) - (c : ℝ) := Nat.cast_sub (le_of_lt hcb)
  have hsub : (b : ℝ) / (c : ℝ) - 1 = ((b - c : ℕ) : ℝ) / (c : ℝ) := by
    rw [hbc_cast]
    field_simp [ne_of_gt hc_pos]
  have hcent_pos : 0 < CentDef ((b : ℝ) / (c : ℝ)) := by
    apply cent_pos
    rw [one_lt_div hc_pos]
    exact_mod_cast hcb
  rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt hcent_pos)]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ (ne_of_gt hc_pos)]
  unfold CentDef
  rw [hsub]
  rw [Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos (div_pos hb_pos hc_pos) _))
      (le_of_lt (Real.rpow_pos_of_pos (div_pos hbc_pos hc_pos) _))]
  rw [← Real.rpow_mul (le_of_lt (div_pos hb_pos hc_pos)), div_mul_cancel₀ _ (ne_of_gt hc_pos)]
  rw [← Real.rpow_mul (le_of_lt (div_pos hbc_pos hc_pos)), div_mul_cancel₀ _ (ne_of_gt hc_pos)]
  rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  rw [div_pow, div_pow]
  have hc_pow : (c : ℝ) ^ b = (c : ℝ) ^ c * (c : ℝ) ^ (b - c) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hcb)]
  push_cast
  rw [hc_pow]
  field_simp [ne_of_gt hc_pos, ne_of_gt hbc_pos]

private lemma part1_reduction :
    ∀ b c h t : ℕ, 0 < c → c < b → 1 ≤ t →
      ((2 ^ h * b ^ b : ℕ) : ℝ) ^ t <
        (2 : ℝ) ^ (6 * c * t - 1) * (((c ^ c * (b - c) ^ (b - c) : ℕ) : ℝ) ^ t) →
      (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ)) <
        (2 : ℝ) ^ (6 - 1 / ((c : ℝ) * (t : ℝ))) ∧
      (2 : ℝ) ^ (6 - 1 / ((c : ℝ) * (t : ℝ))) < 64 := by
  intro b c h t hc hcb ht hlt
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hct_pos : (0 : ℝ) < (c : ℝ) * (t : ℝ) := mul_pos hc_pos ht_pos
  have hbc_pos : (0 : ℝ) < ((b - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcb
  have hden_pos : (0 : ℝ) < ((c ^ c * (b - c) ^ (b - c) : ℕ) : ℝ) := by
    push_cast
    exact mul_pos (pow_pos hc_pos c) (pow_pos hbc_pos (b - c))
  have hlhs_pos : 0 < (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ)) := by
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (cent_pos ?_)
    rw [one_lt_div hc_pos]
    exact_mod_cast hcb
  have hrhs_pos : 0 < (2 : ℝ) ^ (6 - 1 / ((c : ℝ) * (t : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · have hpow_lt :
        ((2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ))) ^ ((c : ℝ) * (t : ℝ)) <
        ((2 : ℝ) ^ (6 - 1 / ((c : ℝ) * (t : ℝ)))) ^ ((c : ℝ) * (t : ℝ)) := by
      rw [Real.rpow_mul (le_of_lt hlhs_pos), pow_c_eval b c h hc hcb, Real.rpow_natCast, div_pow]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (6 - 1 / ((c : ℝ) * (t : ℝ))) * ((c : ℝ) * (t : ℝ)) = ((6 * c * t - 1 : ℕ) : ℝ) := by
        have h1 : 1 ≤ 6 * c * t := by nlinarith
        rw [Nat.cast_sub h1]
        push_cast
        field_simp [ne_of_gt hct_pos]
      rw [hexp, Real.rpow_natCast, div_lt_iff₀ (pow_pos hden_pos t)]
      exact hlt
    by_contra hge
    push Not at hge
    have hpow_ge := Real.rpow_le_rpow (le_of_lt hrhs_pos) hge (le_of_lt hct_pos)
    linarith
  · have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
    rw [h6]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
      have : 0 < 1 / ((c : ℝ) * (t : ℝ)) := div_pos zero_lt_one hct_pos
      linarith)

private lemma strictMonoOn_cent : StrictMonoOn CentDef (Set.Ioi 1) := by
  let g : ℝ → ℝ := fun x => x * Real.log x - (x - 1) * Real.log (x - 1)
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt g (Real.log x - Real.log (x - 1)) x := by
    intro x hx
    have hx1 : 1 < x := hx
    have hx0 : x ≠ 0 := by linarith
    have hx10 : x - 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hlogsub : HasDerivAt (fun t : ℝ => Real.log (t - 1)) ((x - 1)⁻¹ * 1) x := by
      convert hsub.log hx10 using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log (t - 1))
        (1 * Real.log (x - 1) + (x - 1) * ((x - 1)⁻¹ * 1)) x :=
      hsub.mul hlogsub
    convert hd1.sub hd2 using 1
    field_simp [hx0, hx10]
    ring
  have hg_mono : StrictMonoOn g (Set.Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx1 : 1 < x := interior_subset hx
      rw [(hderiv x hx1).deriv]
      exact sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  intro x hx y hy hxy
  have hgx : Real.exp (g x) = CentDef x := by
    have hx1 : 1 < x := hx
    dsimp only [g, CentDef]
    rw [Real.exp_sub, Real.rpow_def_of_pos (by linarith : 0 < x),
        Real.rpow_def_of_pos (by linarith : 0 < x - 1), mul_comm x, mul_comm (x - 1)]
  have hgy : Real.exp (g y) = CentDef y := by
    have hy1 : 1 < y := hy
    dsimp only [g, CentDef]
    rw [Real.exp_sub, Real.rpow_def_of_pos (by linarith : 0 < y),
        Real.rpow_def_of_pos (by linarith : 0 < y - 1), mul_comm y, mul_comm (y - 1)]
  rw [← hgx, ← hgy]
  exact Real.exp_lt_exp.mpr (hg_mono hx hy hxy)

private lemma strictMonoOn_Rfn : StrictMonoOn RfnDef (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  unfold RfnDef
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  rw [div_lt_div_iff₀ hx1 hy1]
  nlinarith

private lemma Rfn_gt_one {z : ℝ} (hz : z ∈ Set.Ioo 0 1) : 1 < RfnDef z := by
  unfold RfnDef
  rw [one_lt_div (by linarith [hz.2])]
  linarith [hz.1]

private lemma strictMonoOn_Mfn : StrictMonoOn MfnDef (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  unfold MfnDef
  exact strictMonoOn_cent (Rfn_gt_one hx) (Rfn_gt_one hy) (strictMonoOn_Rfn hx hy hxy)

private lemma strictMonoOn_Lfn : StrictMonoOn LfnDef (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  unfold LfnDef
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hexp : x / (1 - x) < y / (1 - y) := by
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  have h1 : (2 : ℝ) ^ (x / (1 - x)) < (2 : ℝ) ^ (y / (1 - y)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have h2 : CentDef (RfnDef x) < CentDef (RfnDef y) := strictMonoOn_Mfn hx hy hxy
  exact mul_lt_mul'' h1 h2 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    (le_of_lt (cent_pos (Rfn_gt_one hx)))

private lemma bound_lt_64_of_nat (b c h : ℕ) (hc : 0 < c) (hcb : c < b)
    (hineq : 2 ^ h * b ^ b < 64 ^ c * (c ^ c * (b - c) ^ (b - c))) :
    (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ)) < 64 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hbc_pos : (0 : ℝ) < ((b - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcb
  have hden_pos : (0 : ℝ) < ((c ^ c * (b - c) ^ (b - c) : ℕ) : ℝ) := by
    push_cast
    exact mul_pos (pow_pos hc_pos c) (pow_pos hbc_pos (b - c))
  have hlhs_pos : 0 < (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ)) := by
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (cent_pos ?_)
    rw [one_lt_div hc_pos]
    exact_mod_cast hcb
  have hpow : ((2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ))) ^ (c : ℝ) <
      (64 : ℝ) ^ (c : ℝ) := by
    rw [pow_c_eval b c h hc hcb, Real.rpow_natCast, div_lt_iff₀ hden_pos]
    exact_mod_cast hineq
  by_contra hge
  push Not at hge
  have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hge (le_of_lt hc_pos)
  linarith

private lemma bound_gt_two_11_2_of_nat (b c h : ℕ) (hc : 0 < c) (hcb : c < b)
    (hineq : 2 ^ (11 * c) * (c ^ c * (b - c) ^ (b - c)) ^ 2 < (2 ^ h * b ^ b) ^ 2) :
    (2 : ℝ) ^ ((11 : ℝ) / 2) < (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have h2c_pos : (0 : ℝ) < 2 * (c : ℝ) := by linarith
  have hbc_pos : (0 : ℝ) < ((b - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcb
  have hden_pos : (0 : ℝ) < ((c ^ c * (b - c) ^ (b - c) : ℕ) : ℝ) := by
    push_cast
    exact mul_pos (pow_pos hc_pos c) (pow_pos hbc_pos (b - c))
  have hrhs_pos : 0 < (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ)) := by
    refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (cent_pos ?_)
    rw [one_lt_div hc_pos]
    exact_mod_cast hcb
  have hpow : ((2 : ℝ) ^ ((11 : ℝ) / 2)) ^ (2 * (c : ℝ)) <
      ((2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * CentDef ((b : ℝ) / (c : ℝ))) ^ (2 * (c : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((11 : ℝ) / 2) * (2 * (c : ℝ)) = ((11 * c : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    rw [mul_comm (2 : ℝ) (c : ℝ), Real.rpow_mul (le_of_lt hrhs_pos), pow_c_eval b c h hc hcb,
        Real.rpow_two, div_pow, lt_div_iff₀ (pow_pos hden_pos 2)]
    exact_mod_cast hineq
  by_contra hle
  push Not at hle
  have := Real.rpow_le_rpow (le_of_lt hrhs_pos) hle (le_of_lt h2c_pos)
  linarith

private lemma part1_nums :
    LfnDef (6914 / 10000) < 64 ∧ MfnDef (92 / 100) < 64 ∧ EfnDef (49 / 4) < 64 := by
  refine ⟨?_, ?_, ?_⟩
  · have hstep : LfnDef (6914 / 10000) < LfnDef (65 / 94) :=
      strictMonoOn_Lfn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have h65 : LfnDef (65 / 94) < 64 := by
      have h1 := bound_lt_64_of_nat 159 29 65 (by norm_num) (by norm_num) (by norm_num)
      convert h1 using 1
      unfold LfnDef RfnDef
      norm_num
    linarith
  · have h1 := bound_lt_64_of_nat 24 1 0 (by norm_num) (by norm_num) (by norm_num)
    convert h1 using 1
    unfold MfnDef RfnDef
    norm_num
  · have h1 := bound_lt_64_of_nat 49 4 4 (by norm_num) (by norm_num) (by norm_num)
    convert h1 using 1
    unfold EfnDef
    norm_num

private lemma part2_all :
    StrictMonoOn CentDef (Set.Ioi 1) ∧
    StrictMonoOn LfnDef (Set.Ioo 0 1) ∧
    StrictMonoOn MfnDef (Set.Ioo 0 1) ∧
    (2 : ℝ) ^ ((11 : ℝ) / 2) < LfnDef (66 / 100) ∧
    (2 : ℝ) ^ ((11 : ℝ) / 2) < MfnDef (89 / 100) ∧
    (2 : ℝ) ^ ((11 : ℝ) / 2) < EfnDef 16 ∧
    ¬ ∃ y z : ℝ, 0 < z ∧ z < y ∧ y < 1 ∧ 1 < y + z ∧
      LfnDef y < (2 : ℝ) ^ ((11 : ℝ) / 2) ∧
      MfnDef (z / y) < (2 : ℝ) ^ ((11 : ℝ) / 2) ∧
      EfnDef (4 / (y + z - 1)) < (2 : ℝ) ^ ((11 : ℝ) / 2) := by
  have hL66 : (2 : ℝ) ^ ((11 : ℝ) / 2) < LfnDef (66 / 100) := by
    have h1 := bound_gt_two_11_2_of_nat 83 17 33 (by norm_num) (by norm_num) (by norm_num)
    convert h1 using 1
    unfold LfnDef RfnDef
    norm_num
  have hM89 : (2 : ℝ) ^ ((11 : ℝ) / 2) < MfnDef (89 / 100) := by
    have h1 := bound_gt_two_11_2_of_nat 189 11 0 (by norm_num) (by norm_num) (by norm_num)
    convert h1 using 1
    unfold MfnDef RfnDef
    norm_num
  have hE16 : (2 : ℝ) ^ ((11 : ℝ) / 2) < EfnDef 16 := by
    have h1 := bound_gt_two_11_2_of_nat 16 1 1 (by norm_num) (by norm_num) (by norm_num)
    convert h1 using 1
    unfold EfnDef
    norm_num
  refine ⟨strictMonoOn_cent, strictMonoOn_Lfn, strictMonoOn_Mfn, hL66, hM89, hE16, ?_⟩
  rintro ⟨y, z, hz0, hzy, hy1, hyz1, hLy, hMzy, hEyz⟩
  have hy_lt : y < 66 / 100 := by
    by_contra hge
    push Not at hge
    have hle : LfnDef (66 / 100) ≤ LfnDef y :=
      strictMonoOn_Lfn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hy1⟩ hge
    linarith
  have hzy_lt : z / y < 89 / 100 := by
    by_contra hge
    push Not at hge
    have hzy_mem : z / y ∈ Set.Ioo 0 1 := ⟨div_pos hz0 (by linarith), (div_lt_one (by linarith)).mpr hzy⟩
    have hle : MfnDef (89 / 100) ≤ MfnDef (z / y) :=
      strictMonoOn_Mfn.monotoneOn ⟨by norm_num, by norm_num⟩ hzy_mem hge
    linarith
  have hz_lt : z < (89 / 100) * y := (div_lt_iff₀ (by linarith : 0 < y)).mp hzy_lt
  have hyz_lt : y + z - 1 < 1 / 4 := by linarith
  have h16_lt : 16 < 4 / (y + z - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hE_gt : EfnDef 16 < EfnDef (4 / (y + z - 1)) := by
    unfold EfnDef
    have hc := strictMonoOn_cent (Set.mem_Ioi.mpr (by norm_num : (1 : ℝ) < 16))
      (Set.mem_Ioi.mpr (by linarith : (1 : ℝ) < 4 / (y + z - 1))) h16_lt
    linarith
  linarith

private lemma char2_two_poly : (2 : Polynomial (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat Polynomial.C 2, h, map_zero]

private lemma deriv_sq_char2 (p : Polynomial (ZMod 2)) :
    Polynomial.derivative (p ^ 2) = 0 := by
  rw [sq, Polynomial.derivative_mul]
  have : Polynomial.derivative p * p + p * Polynomial.derivative p =
      (2 : Polynomial (ZMod 2)) * (p * Polynomial.derivative p) := by ring
  rw [this, char2_two_poly, zero_mul]

private lemma deriv_X_even_char2 (m : ℕ) :
    Polynomial.derivative ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m)) = 0 := by
  have h : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m) = (Polynomial.X ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [h]
  exact deriv_sq_char2 _

private lemma choose_four_sub_two_mod2 (l : ℕ) (hl : 2 ≤ l) :
    (Nat.choose (4 * l - 2) 2 : ZMod 2) = 1 := by
  have hmul : 2 * Nat.choose (4 * l - 2) 2 = (4 * l - 2) * (4 * l - 3) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (4 * l - 2)).two_dvd
  have hval : Nat.choose (4 * l - 2) 2 = (2 * l - 1) * (4 * l - 3) := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    rw [hmul]
    have h4 : 4 * l - 2 = 2 * (2 * l - 1) := by omega
    rw [h4, mul_assoc]
  rw [hval]
  have h1 : (2 * l - 1) % 2 = 1 := by omega
  have h2 : (4 * l - 3) % 2 = 1 := by omega
  have hodd : ((2 * l - 1) * (4 * l - 3)) % 2 = 1 := by
    rw [Nat.mul_mod, h1, h2]
  rw [← ZMod.natCast_mod ((2 * l - 1) * (4 * l - 3)) 2, hodd]
  rfl

private lemma poly_zmod2_eq_of_ring {p q : Polynomial (ZMod 2)}
    (h : p - q = 0) : p = q := sub_eq_zero.mp h

private lemma part3_berlekamp :
    (∀ l : ℕ, 2 ≤ l →
      let QT : Polynomial (ZMod 2) := Polynomial.X ^ l * (Polynomial.X ^ (2 * l) + Polynomial.X + 1)
      let f0 : Polynomial (ZMod 2) := 1 + Polynomial.X ^ 2 + Polynomial.X * QT ^ 2
      let f1 : Polynomial (ZMod 2) := f0 + Polynomial.X ^ (4 * l - 2)
      f0.natDegree = 6 * l + 1 ∧ f1.natDegree = 6 * l + 1 ∧
      Polynomial.derivative f0 = QT ^ 2 ∧ Polynomial.derivative f1 = QT ^ 2 ∧
      (hasse2Def f0).coeff 0 = 1 ∧ hasse2Def f1 - hasse2Def f0 = Polynomial.X ^ (4 * l - 4)) ∧
    (let QT2 : Polynomial (ZMod 2) := Polynomial.X ^ 2 * (Polynomial.X ^ 4 + Polynomial.X + 1)
     let f02 : Polynomial (ZMod 2) := 1 + Polynomial.X ^ 2 + Polynomial.X * QT2 ^ 2
     let f12 : Polynomial (ZMod 2) := f02 + Polynomial.X ^ 6
     IsCoprime f02 QT2 ∧ IsCoprime f12 QT2) := by
  constructor
  · intro l hl QT f0 f1
    have hinner_deg : (Polynomial.X ^ (2 * l) + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 * l := by
      have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree < (Polynomial.X ^ (2 * l) : Polynomial (ZMod 2)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hle : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 := by
          calc (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree
              ≤ max (Polynomial.X : Polynomial (ZMod 2)).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 1 := by simp
        omega
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hinner_ne : (Polynomial.X ^ (2 * l) + Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinner_deg
      omega
    have hXl_ne : (Polynomial.X ^ l : Polynomial (ZMod 2)) ≠ 0 := pow_ne_zero l Polynomial.X_ne_zero
    have hQT_deg : QT.natDegree = 3 * l := by
      dsimp only [QT]
      rw [Polynomial.natDegree_mul hXl_ne hinner_ne, Polynomial.natDegree_X_pow, hinner_deg]
      omega
    have hQT_ne : QT ≠ 0 := mul_ne_zero hXl_ne hinner_ne
    have hQT2_deg : (QT ^ 2).natDegree = 6 * l := by
      rw [Polynomial.natDegree_pow, hQT_deg]
      omega
    have hXQT2_deg : (Polynomial.X * QT ^ 2).natDegree = 6 * l + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hQT_ne),
          Polynomial.natDegree_X, hQT2_deg]
      omega
    have h1X2_deg : (1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 2 := by
      calc (1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree
          ≤ max (1 : Polynomial (ZMod 2)).natDegree (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 2 := by simp
    have hf0_deg : f0.natDegree = 6 * l + 1 := by
      dsimp only [f0]
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega : (1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree < (Polynomial.X * QT ^ 2).natDegree)]
      exact hXQT2_deg
    have hf1_deg : f1.natDegree = 6 * l + 1 := by
      dsimp only [f1]
      have hlt : (Polynomial.X ^ (4 * l - 2) : Polynomial (ZMod 2)).natDegree < f0.natDegree := by
        rw [Polynomial.natDegree_X_pow, hf0_deg]
        omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
      exact hf0_deg
    have hderiv0 : Polynomial.derivative f0 = QT ^ 2 := by
      dsimp only [f0]
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_one,
          deriv_sq_char2 Polynomial.X, Polynomial.derivative_mul, Polynomial.derivative_X,
          deriv_sq_char2 QT]
      simp
    have hderiv1 : Polynomial.derivative f1 = QT ^ 2 := by
      dsimp only [f1]
      have heven : 4 * l - 2 = 2 * (2 * l - 1) := by omega
      rw [Polynomial.derivative_add, hderiv0, heven, deriv_X_even_char2, add_zero]
    have hhasse0 : (hasse2Def f0).coeff 0 = 1 := by
      unfold hasse2Def
      rw [hf0_deg]
      change (Polynomial.lcoeff (ZMod 2) 0) _ = 1
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      have h2mem : (2 : ℕ) ∈ Finset.Icc 2 (6 * l + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [Finset.sum_eq_single_of_mem 2 h2mem]
      · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero]
        have hc2 : (Nat.choose 2 2 : ZMod 2) = 1 := by decide
        rw [hc2, one_mul]
        have hXQT_coeff2 : (Polynomial.X * QT ^ 2).coeff 2 = 0 := by
          have hdvd : Polynomial.X ^ (2 * l + 1) ∣ Polynomial.X * QT ^ 2 := by
            dsimp only [QT]
            refine ⟨(Polynomial.X ^ (2 * l) + Polynomial.X + 1) ^ 2, ?_⟩
            ring
          rcases hdvd with ⟨g, hg⟩
          rw [hg, Polynomial.coeff_X_pow_mul']
          have : ¬ 2 * l + 1 ≤ 2 := by omega
          simp [this]
        dsimp only [f0]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, hXQT_coeff2, add_zero,
            Polynomial.coeff_one, Polynomial.coeff_X_pow]
        simp
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have : 0 ≠ k - 2 := by omega
        simp [this]
    have hhasse_diff : hasse2Def f1 - hasse2Def f0 = Polynomial.X ^ (4 * l - 4) := by
      unfold hasse2Def
      rw [hf1_deg, hf0_deg, ← Finset.sum_sub_distrib]
      have hmem : 4 * l - 2 ∈ Finset.Icc 2 (6 * l + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single_of_mem (4 * l - 2) hmem]
      · have hsub_coeff : f1.coeff (4 * l - 2) - f0.coeff (4 * l - 2) = 1 := by
          dsimp only [f1]
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
          simp
        rw [← sub_mul, ← map_sub, ← mul_sub, hsub_coeff, mul_one, choose_four_sub_two_mod2 l hl,
            map_one, one_mul, Nat.sub_sub]
      · intro k _ hne
        have hsub_coeff : f1.coeff k - f0.coeff k = 0 := by
          dsimp only [f1]
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
          simp [hne]
        rw [← sub_mul, ← map_sub, ← mul_sub, hsub_coeff, mul_zero, map_zero, zero_mul]
    exact ⟨hf0_deg, hf1_deg, hderiv0, hderiv1, hhasse0, hhasse_diff⟩
  · dsimp only
    set QT2 : Polynomial (ZMod 2) := Polynomial.X ^ 2 * (Polynomial.X ^ 4 + Polynomial.X + 1)
    set f02 : Polynomial (ZMod 2) := 1 + Polynomial.X ^ 2 + Polynomial.X * QT2 ^ 2
    set f12 : Polynomial (ZMod 2) := f02 + Polynomial.X ^ 6
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := char2_two_poly
    have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
      have : (3 : Polynomial (ZMod 2)) = 2 + 1 := by norm_num
      rw [this, h2, zero_add]
    have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
      have : (4 : Polynomial (ZMod 2)) = 2 * 2 := by norm_num
      rw [this, h2, zero_mul]
    have h5 : (5 : Polynomial (ZMod 2)) = 1 := by
      have : (5 : Polynomial (ZMod 2)) = 4 + 1 := by norm_num
      rw [this, h4, zero_add]
    have h6 : (6 : Polynomial (ZMod 2)) = 0 := by
      have : (6 : Polynomial (ZMod 2)) = 3 * 2 := by norm_num
      rw [this, h2, mul_zero]
    constructor
    · refine ⟨1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 5,
        Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 +
          Polynomial.X ^ 8 + Polynomial.X ^ 10 + Polynomial.X ^ 12, ?_⟩
      dsimp only [f02, QT2]
      ring_nf
      simp only [h2, h3, h4, h5, h6, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
    · refine ⟨1 + Polynomial.X ^ 4,
        1 + Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 8 + Polynomial.X ^ 11, ?_⟩
      dsimp only [f12, f02, QT2]
      ring_nf
      simp only [h2, h3, h4, h5, h6, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]

private lemma part4_wds :
    ∀ F0 F1 : Polynomial (ZMod 2),
      F0.eval 0 = 1 → F1.eval 0 = 1 → 1 ≤ F1.natDegree → IsCoprime F0 F1 →
      let F : Polynomial (ZMod 2) := F0 ^ 2 + Polynomial.X * F1 ^ 2
      let Ft : Polynomial (ZMod 2) := (F0 + F1) ^ 2 + Polynomial.X * F1 ^ 2
      F1 ∣ (F0 + F1) - F0 ∧
      Polynomial.derivative Ft = F1 ^ 2 ∧ Polynomial.derivative F = F1 ^ 2 ∧
      IsCoprime Ft F1 ∧ Polynomial.X ∣ Ft ∧ Squarefree Ft ∧ ¬ Irreducible Ft := by
  intro F0 F1 hF0 hF1 hdeg1 hcop F Ft
  have hdvd_diff : F1 ∣ (F0 + F1) - F0 := by
    rw [add_sub_cancel_left]
  have hderivF : Polynomial.derivative F = F1 ^ 2 := by
    dsimp only [F]
    rw [Polynomial.derivative_add, deriv_sq_char2 F0, Polynomial.derivative_mul,
        Polynomial.derivative_X, deriv_sq_char2 F1]
    simp
  have hderivFt : Polynomial.derivative Ft = F1 ^ 2 := by
    dsimp only [Ft]
    rw [Polynomial.derivative_add, deriv_sq_char2 (F0 + F1), Polynomial.derivative_mul,
        Polynomial.derivative_X, deriv_sq_char2 F1]
    simp
  have hcopFt : IsCoprime Ft F1 := by
    rcases hcop with ⟨u, v, huv⟩
    have hcop_sum : IsCoprime (F0 + F1) F1 := ⟨u, v - u, by linear_combination huv⟩
    have hcop_sq : IsCoprime ((F0 + F1) ^ 2) F1 := hcop_sum.pow_left
    rcases hcop_sq with ⟨a, b, hab⟩
    exact ⟨a, b - a * Polynomial.X * F1, by dsimp only [Ft]; linear_combination hab⟩
  have hXdvd : Polynomial.X ∣ Ft := by
    have hroot : Ft.IsRoot 0 := by
      dsimp only [Ft, Polynomial.IsRoot]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, hF0, hF1]
      decide
    have := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa only [map_zero, sub_zero] using this
  have hsq : Squarefree Ft := by
    have hsep : Polynomial.Separable Ft := by
      rw [Polynomial.Separable, hderivFt]
      exact hcopFt.pow_right
    exact hsep.squarefree
  have hnotirr : ¬ Irreducible Ft := by
    intro hirr
    rcases hXdvd with ⟨G, hG⟩
    rcases hirr.isUnit_or_isUnit hG with hXu | hGu
    · exact Polynomial.not_isUnit_X hXu
    · have hF1_ne : F1 ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hdeg1
        omega
      have hderiv_deg : (Polynomial.derivative Ft).natDegree = 2 * F1.natDegree := by
        rw [hderivFt, Polynomial.natDegree_pow]
      have hFt_deg_ge : 2 * F1.natDegree + 1 ≤ Ft.natDegree := by
        have hle := Polynomial.natDegree_derivative_le Ft
        rw [hderiv_deg] at hle
        omega
      have hG_deg : G.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hGu
      have hFt_deg_le : Ft.natDegree ≤ 1 := by
        rw [hG]
        calc (Polynomial.X * G).natDegree
            ≤ (Polynomial.X : Polynomial (ZMod 2)).natDegree + G.natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 := by rw [Polynomial.natDegree_X, hG_deg]
      omega
  exact ⟨hdvd_diff, hderivFt, hderivF, hcopFt, hXdvd, hsq, hnotirr⟩

theorem Conjectures.Goldbach.RoughChar2G1g4Threshold4096AndWdsCounterexample : (by
  classical
  let Cent (x : ℝ) : ℝ := x ^ x / (x - 1) ^ (x - 1)
  let Rfn (z : ℝ) : ℝ := (1 + z) / (1 - z)
  let Lfn (z : ℝ) : ℝ := (2 : ℝ) ^ (z / (1 - z)) * Cent (Rfn z)
  let Mfn (z : ℝ) : ℝ := Cent (Rfn z)
  let Efn (x : ℝ) : ℝ := 2 * Cent x
  let hasse2 (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
    ∑ k ∈ Finset.Icc 2 p.natDegree,
      Polynomial.C ((Nat.choose k 2 : ZMod 2) * p.coeff k) * Polynomial.X ^ (k - 2)
  exact
    ((∀ b c h t : ℕ, 0 < c → c < b → 1 ≤ t →
      ((2 ^ h * b ^ b : ℕ) : ℝ) ^ t <
        (2 : ℝ) ^ (6 * c * t - 1) * (((c ^ c * (b - c) ^ (b - c) : ℕ) : ℝ) ^ t) →
      (2 : ℝ) ^ ((h : ℝ) / (c : ℝ)) * Cent ((b : ℝ) / (c : ℝ)) <
        (2 : ℝ) ^ (6 - 1 / ((c : ℝ) * (t : ℝ))) ∧
      (2 : ℝ) ^ (6 - 1 / ((c : ℝ) * (t : ℝ))) < 64) ∧
      Lfn (6914 / 10000) < 64 ∧ Mfn (92 / 100) < 64 ∧ Efn (49 / 4) < 64) ∧
    (StrictMonoOn Cent (Set.Ioi 1) ∧
      StrictMonoOn Lfn (Set.Ioo 0 1) ∧
      StrictMonoOn Mfn (Set.Ioo 0 1) ∧
      (2 : ℝ) ^ ((11 : ℝ) / 2) < Lfn (66 / 100) ∧
      (2 : ℝ) ^ ((11 : ℝ) / 2) < Mfn (89 / 100) ∧
      (2 : ℝ) ^ ((11 : ℝ) / 2) < Efn 16 ∧
      ¬ ∃ y z : ℝ, 0 < z ∧ z < y ∧ y < 1 ∧ 1 < y + z ∧
        Lfn y < (2 : ℝ) ^ ((11 : ℝ) / 2) ∧
        Mfn (z / y) < (2 : ℝ) ^ ((11 : ℝ) / 2) ∧
        Efn (4 / (y + z - 1)) < (2 : ℝ) ^ ((11 : ℝ) / 2)) ∧
    ((∀ l : ℕ, 2 ≤ l →
      let QT : Polynomial (ZMod 2) := Polynomial.X ^ l * (Polynomial.X ^ (2 * l) + Polynomial.X + 1)
      let f0 : Polynomial (ZMod 2) := 1 + Polynomial.X ^ 2 + Polynomial.X * QT ^ 2
      let f1 : Polynomial (ZMod 2) := f0 + Polynomial.X ^ (4 * l - 2)
      f0.natDegree = 6 * l + 1 ∧ f1.natDegree = 6 * l + 1 ∧
      Polynomial.derivative f0 = QT ^ 2 ∧ Polynomial.derivative f1 = QT ^ 2 ∧
      (hasse2 f0).coeff 0 = 1 ∧ hasse2 f1 - hasse2 f0 = Polynomial.X ^ (4 * l - 4)) ∧
      (let QT2 : Polynomial (ZMod 2) := Polynomial.X ^ 2 * (Polynomial.X ^ 4 + Polynomial.X + 1)
       let f02 : Polynomial (ZMod 2) := 1 + Polynomial.X ^ 2 + Polynomial.X * QT2 ^ 2
       let f12 : Polynomial (ZMod 2) := f02 + Polynomial.X ^ 6
       IsCoprime f02 QT2 ∧ IsCoprime f12 QT2)) ∧
    (∀ F0 F1 : Polynomial (ZMod 2),
      F0.eval 0 = 1 → F1.eval 0 = 1 → 1 ≤ F1.natDegree → IsCoprime F0 F1 →
      let F : Polynomial (ZMod 2) := F0 ^ 2 + Polynomial.X * F1 ^ 2
      let Ft : Polynomial (ZMod 2) := (F0 + F1) ^ 2 + Polynomial.X * F1 ^ 2
      F1 ∣ (F0 + F1) - F0 ∧
      Polynomial.derivative Ft = F1 ^ 2 ∧ Polynomial.derivative F = F1 ^ 2 ∧
      IsCoprime Ft F1 ∧ Polynomial.X ∣ Ft ∧ Squarefree Ft ∧ ¬ Irreducible Ft)) := by
  exact ⟨⟨part1_reduction, part1_nums⟩, part2_all, part3_berlekamp, part4_wds⟩
