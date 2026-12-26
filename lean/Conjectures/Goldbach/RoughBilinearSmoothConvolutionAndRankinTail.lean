import Mathlib

private noncomputable def eDef (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private noncomputable def distIntDef (t : ℝ) : ℝ := |t - (round t : ℝ)|

private noncomputable def geomCapDef (H₁ : ℕ) (t : ℝ) : ℝ :=
  if distIntDef t = 0 then (H₁ : ℝ) else min (H₁ : ℝ) (1 / (2 * distIntDef t))

private lemma e_norm_one (t : ℝ) : ‖eDef t‖ = 1 := by
  dsimp only [eDef]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma e_add (x y : ℝ) : eDef (x + y) = eDef x * eDef y := by
  dsimp only [eDef]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_sub (x y : ℝ) : eDef (x - y) = eDef x * starRingEnd ℂ (eDef y) := by
  dsimp only [eDef]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma e_nat_mul (t : ℝ) (n : ℕ) : eDef (t * (n : ℝ)) = (eDef t) ^ n := by
  dsimp only [eDef]
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma e_add_int (t : ℝ) (k : ℤ) : eDef (t + (k : ℝ)) = eDef t := by
  rw [e_add]
  have h1 : eDef (k : ℝ) = 1 := by
    dsimp only [eDef]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h1, mul_one]

private lemma distInt_add_int (t : ℝ) (k : ℤ) : distIntDef (t + (k : ℝ)) = distIntDef t := by
  dsimp only [distIntDef]
  rw [round_add_intCast]
  push_cast; congr 1; ring

private lemma distInt_le_abs_sub_int (t : ℝ) (z : ℤ) : distIntDef t ≤ |t - (z : ℝ)| := by
  dsimp only [distIntDef]
  have hr := abs_sub_round t
  by_contra hlt
  push Not at hlt
  have hne : round t ≠ z := by intro heq; subst heq; linarith
  have hdist : (1 : ℝ) ≤ |(round t : ℝ) - (z : ℝ)| := by
    have : (1 : ℤ) ≤ |round t - z| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast this
  have htri : |(round t : ℝ) - (z : ℝ)| ≤ |t - (round t : ℝ)| + |t - (z : ℝ)| := by
    calc |(round t : ℝ) - (z : ℝ)| = |(t - (z : ℝ)) - (t - (round t : ℝ))| := by congr 1; ring
    _ ≤ |t - (z : ℝ)| + |t - (round t : ℝ)| := abs_sub _ _
    _ = _ := by ring
  linarith

private lemma distInt_neg (t : ℝ) : distIntDef (-t) = distIntDef t := by
  have h1 : distIntDef (-t) ≤ distIntDef t := by
    calc distIntDef (-t) ≤ |-t - ((-round t : ℤ) : ℝ)| := distInt_le_abs_sub_int (-t) (-round t)
    _ = distIntDef t := by dsimp only [distIntDef]; push_cast; rw [← abs_neg]; congr 1; ring
  have h2 : distIntDef t ≤ distIntDef (-t) := by
    calc distIntDef t ≤ |t - ((-round (-t) : ℤ) : ℝ)| := distInt_le_abs_sub_int t (-round (-t))
    _ = distIntDef (-t) := by dsimp only [distIntDef]; push_cast; rw [← abs_neg]; congr 1; ring
  exact le_antisymm h1 h2

private lemma geomCap_neg (H₁ : ℕ) (t : ℝ) : geomCapDef H₁ (-t) = geomCapDef H₁ t := by
  simp only [geomCapDef, distInt_neg]

private lemma geomCap_nonneg (H₁ : ℕ) (t : ℝ) : 0 ≤ geomCapDef H₁ t := by
  dsimp only [geomCapDef]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_min (Nat.cast_nonneg _) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (abs_nonneg _)))

private lemma norm_e_sub_one_ge (t : ℝ) : 4 * distIntDef t ≤ ‖eDef t - 1‖ := by
  set d : ℝ := t - (round t : ℝ)
  have hd_abs : |d| = distIntDef t := rfl
  have hd_le : |d| ≤ 1 / 2 := abs_sub_round t
  have he_eq : eDef t = eDef d := by
    have : t = d + ((round t : ℤ) : ℝ) := by dsimp only [d]; ring
    conv_lhs => rw [this]
    exact e_add_int d (round t)
  rw [he_eq]
  have hnorm_eq : ‖eDef d - 1‖ = 2 * |Real.sin (Real.pi * d)| := by
    dsimp only [eDef]
    have hfac : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ)) - 1 =
        Complex.exp ((Real.pi * d : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * d : ℝ) * Complex.I) -
          Complex.exp ((-(Real.pi * d) : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · have : ((Real.pi * d : ℝ) : ℂ) * Complex.I + ((-(Real.pi * d) : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp ((Real.pi * d : ℝ) * Complex.I) -
        Complex.exp ((-(Real.pi * d) : ℝ) * Complex.I) =
        (2 * Real.sin (Real.pi * d) : ℝ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      have hc : Complex.cos (-(Real.pi * d) : ℂ) = Complex.cos (Real.pi * d : ℂ) :=
        Complex.cos_neg _
      have hs : Complex.sin (-(Real.pi * d) : ℂ) = -Complex.sin (Real.pi * d : ℂ) :=
        Complex.sin_neg _
      push_cast at hc hs ⊢
      rw [hc, hs]
      ring
    rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hnorm_eq, ← hd_abs]
  have hsin_ge : 2 * |d| ≤ |Real.sin (Real.pi * d)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0 : 0 ≤ Real.pi * |d| := by positivity
    have h1 : Real.pi * |d| ≤ Real.pi / 2 := by nlinarith
    have hms := Real.mul_le_sin h0 h1
    have hmul_abs : |Real.sin (Real.pi * d)| = Real.sin (Real.pi * |d|) := by
      rcases le_total 0 d with h | h
      · have hd_hi : d ≤ 1 / 2 := (abs_le.mp hd_le).2
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))]
      · have hd_lo : -(1 / 2) ≤ d := (abs_le.mp hd_le).1
        rw [abs_of_nonpos h, show Real.pi * -d = -(Real.pi * d) by ring, Real.sin_neg, abs_of_nonpos]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(Real.pi * d)) (by nlinarith) (by nlinarith)
        rw [Real.sin_neg] at this; linarith
    rw [hmul_abs]
    have hcancel : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by field_simp
    linarith [hms, hcancel]
  linarith

private lemma geom_sum_e_le (H₁ : ℕ) (t : ℝ) :
    ‖∑ u ∈ Finset.Icc 1 H₁, eDef (t * (u : ℝ))‖ ≤ geomCapDef H₁ t := by
  have htriv : ‖∑ u ∈ Finset.Icc 1 H₁, eDef (t * (u : ℝ))‖ ≤ (H₁ : ℝ) := by
    calc ‖∑ u ∈ Finset.Icc 1 H₁, eDef (t * (u : ℝ))‖
        ≤ ∑ u ∈ Finset.Icc 1 H₁, ‖eDef (t * (u : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _u ∈ Finset.Icc 1 H₁, (1 : ℝ) := Finset.sum_congr rfl fun u _ => e_norm_one _
      _ = (H₁ : ℝ) := by simp
  dsimp only [geomCapDef]
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hd_pos : 0 < distIntDef t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have hden_ge : 4 * distIntDef t ≤ ‖eDef t - 1‖ := norm_e_sub_one_ge t
    have hne : eDef t ≠ 1 := by
      intro heq; rw [heq, sub_self, norm_zero] at hden_ge; linarith
    have hrew : ∑ u ∈ Finset.Icc 1 H₁, eDef (t * (u : ℝ)) =
        eDef t * ∑ k ∈ Finset.range H₁, (eDef t) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro u₁ hu₁ u₂ hu₂ heq; rcases Finset.mem_Icc.mp hu₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hu₂ with ⟨h2, _⟩; omega
      · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        rcases Finset.mem_Icc.mp hu with ⟨h1, _⟩
        rw [e_nat_mul]
        have : u = (u - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hrew, norm_mul, e_norm_one, one_mul, geom_sum_eq hne, norm_div]
    have hnum_le : ‖(eDef t) ^ H₁ - 1‖ ≤ 2 := by
      calc ‖(eDef t) ^ H₁ - 1‖ ≤ ‖(eDef t) ^ H₁‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, e_norm_one, one_pow, norm_one]
      _ = 2 := by norm_num
    have hden_pos : 0 < ‖eDef t - 1‖ := by linarith
    calc ‖(eDef t) ^ H₁ - 1‖ / ‖eDef t - 1‖
        ≤ 2 / ‖eDef t - 1‖ := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      _ ≤ 2 / (4 * distIntDef t) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hden_ge
      _ = 1 / (2 * distIntDef t) := by field_simp; ring

private lemma part1_core (H₁ : ℕ) (U : Finset ℕ) (α : ℝ) (hU : U ⊆ Finset.Icc 1 H₁) :
    ‖∑ u ∈ U, ∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 ≤
      (U.card : ℝ) ^ 2 *
        ((H₁ : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ))) := by
  have hcs : ‖∑ u ∈ U, ∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 ≤
      (U.card : ℝ) * ∑ u ∈ U, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 := by
    have htri : ‖∑ u ∈ U, ∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ≤
        ∑ u ∈ U, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ := norm_sum_le _ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq U
      (fun u => ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hext : ∑ u ∈ U, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 ≤
      ∑ u ∈ Finset.Icc 1 H₁, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)
  have hexpand : ((∑ u ∈ Finset.Icc 1 H₁, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ v₁ ∈ U, ∑ v₂ ∈ U, ∑ u ∈ Finset.Icc 1 H₁, eDef ((2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) * (u : ℝ)) := by
    rw [Complex.ofReal_sum]
    have hstep : ∀ u ∈ Finset.Icc 1 H₁,
        ((‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ v₁ ∈ U, ∑ v₂ ∈ U, eDef ((2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) * (u : ℝ)) := by
      intro u _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [← e_sub]
      congr 1; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
  have hnorm_bd : ∑ u ∈ Finset.Icc 1 H₁, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 ≤
      ∑ v₁ ∈ U, ∑ v₂ ∈ U, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) := by
    have hnn : 0 ≤ ∑ u ∈ Finset.Icc 1 H₁, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ u ∈ Finset.Icc 1 H₁, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 =
        ‖((∑ u ∈ Finset.Icc 1 H₁, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [h1, hexpand]
    calc _ ≤ ∑ v₁ ∈ U, ‖∑ v₂ ∈ U, ∑ u ∈ Finset.Icc 1 H₁,
            eDef ((2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) * (u : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ v₁ ∈ U, ∑ v₂ ∈ U, ‖∑ u ∈ Finset.Icc 1 H₁,
            eDef ((2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) * (u : ℝ))‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ v₁ ∈ U, ∑ v₂ ∈ U, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => geom_sum_e_le H₁ _
  have hrow : ∀ v₁ ∈ U,
      ∑ v₂ ∈ U, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) ≤
      (H₁ : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ)) := by
    intro v₁ hv₁
    have hv₁_I := hU hv₁
    rcases Finset.mem_Icc.mp hv₁_I with ⟨hv₁_1, hv₁_H⟩
    rw [← Finset.add_sum_erase U _ hv₁]
    have hdiag : geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₁ : ℝ))) = (H₁ : ℝ) := by
      simp [geomCapDef, distIntDef]
    rw [hdiag]
    set Ulo := (U.erase v₁).filter (fun v₂ => v₂ < v₁)
    set Uhi := (U.erase v₁).filter (fun v₂ => v₁ < v₂)
    have hpart : U.erase v₁ = Ulo ∪ Uhi := by
      ext v₂
      simp only [Ulo, Uhi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hm⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨⟨hne, hm⟩, hlt⟩
        · right; exact ⟨⟨hne, hm⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint Ulo Uhi := by
      rw [Finset.disjoint_left]
      intro v₂ hL hH
      simp only [Ulo, Uhi, Finset.mem_filter] at hL hH
      omega
    have hlo : ∑ v₂ ∈ Ulo, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) ≤
        ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ)) := by
      have himg : ∑ v₂ ∈ Ulo, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) =
          ∑ h ∈ Ulo.image (fun v₂ => v₁ - v₂), geomCapDef H₁ (2 * α * (h : ℝ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
          have hlt : v₂ < v₁ := (Finset.mem_filter.mp hv₂).2
          have hcast : ((v₁ - v₂ : ℕ) : ℝ) = (v₁ : ℝ) - (v₂ : ℝ) := by
            have : (v₁ - v₂) + v₂ = v₁ := by omega
            have h' : ((v₁ - v₂ : ℕ) : ℝ) + (v₂ : ℝ) = (v₁ : ℝ) := by exact_mod_cast this
            linarith
          rw [hcast]
        · intro a ha b hb heq
          dsimp only at heq
          simp only [Finset.mem_coe, Ulo, Finset.mem_filter] at ha hb
          omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => geomCap_nonneg _ _)
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨v₂, hv₂, rfl⟩
      simp only [Ulo, Finset.mem_filter, Finset.mem_erase] at hv₂
      have hv₂_I := hU hv₂.1.2
      rcases Finset.mem_Icc.mp hv₂_I with ⟨_, _⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hhi : ∑ v₂ ∈ Uhi, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) ≤
        ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ)) := by
      have himg : ∑ v₂ ∈ Uhi, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) =
          ∑ h ∈ Uhi.image (fun v₂ => v₂ - v₁), geomCapDef H₁ (2 * α * (h : ℝ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
          have hlt : v₁ < v₂ := (Finset.mem_filter.mp hv₂).2
          have hcast : ((v₂ - v₁ : ℕ) : ℝ) = (v₂ : ℝ) - (v₁ : ℝ) := by
            have : (v₂ - v₁) + v₁ = v₂ := by omega
            have h' : ((v₂ - v₁ : ℕ) : ℝ) + (v₁ : ℝ) = (v₂ : ℝ) := by exact_mod_cast this
            linarith
          rw [hcast, show 2 * α * ((v₁ : ℝ) - (v₂ : ℝ)) = -(2 * α * ((v₂ : ℝ) - (v₁ : ℝ))) by ring,
              geomCap_neg]
        · intro a ha b hb heq
          dsimp only at heq
          simp only [Finset.mem_coe, Uhi, Finset.mem_filter] at ha hb
          omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => geomCap_nonneg _ _)
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨v₂, hv₂, rfl⟩
      simp only [Uhi, Finset.mem_filter, Finset.mem_erase] at hv₂
      have hv₂_I := hU hv₂.1.2
      rcases Finset.mem_Icc.mp hv₂_I with ⟨_, _⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hpart, Finset.sum_union hdisj]
    linarith
  have hsum_row : ∑ v₁ ∈ U, ∑ v₂ ∈ U, geomCapDef H₁ (2 * α * ((v₁ : ℝ) - (v₂ : ℝ))) ≤
      (U.card : ℝ) * ((H₁ : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ))) := by
    calc _ ≤ ∑ _v₁ ∈ U, ((H₁ : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ))) :=
        Finset.sum_le_sum hrow
      _ = _ := by simp [mul_add]
  calc _ ≤ (U.card : ℝ) * ∑ u ∈ U, ‖∑ v ∈ U, eDef (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 := hcs
    _ ≤ (U.card : ℝ) * ((U.card : ℝ) *
        ((H₁ : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 H₁, geomCapDef H₁ (2 * α * (h : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hext.trans (hnorm_bd.trans hsum_row)) (Nat.cast_nonneg _)
    _ = _ := by ring

private lemma part2_core (u v : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 3 ∣ u * v)) ∧
    (Nat.Coprime u v → Squarefree (u * v)) := by
  refine ⟨?_, fun hcop => (Nat.squarefree_mul hcop).mpr ⟨hu, hv⟩⟩
  intro p hp hdvd
  have hpu : ¬ (p * p ∣ u) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hu p h))
  have hpv : ¬ (p * p ∣ v) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hv p h))
  have hp_dvd : p ∣ u * v := (by exact ⟨p ^ 2, by ring⟩ : p ∣ p ^ 3).trans hdvd
  rcases hp.dvd_mul.mp hp_dvd with h1 | h2
  · rcases h1 with ⟨u', rfl⟩
    have hnu' : ¬ (p ∣ u') := fun h => hpu (mul_dvd_mul_left p h)
    have hdiv : p ^ 2 ∣ u' * v := by
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k, by
        have : p * (p ^ 2 * k) = p * (u' * v) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp.pos this.symm⟩
    have hcop_pu' : Nat.Coprime (p ^ 2) u' := (hp.coprime_iff_not_dvd.mpr hnu').pow_left 2
    have hppv : p * p ∣ v := by
      have := hcop_pu'.dvd_of_dvd_mul_left hdiv
      simpa [pow_two] using this
    exact hpv hppv
  · rcases h2 with ⟨v', rfl⟩
    have hnv' : ¬ (p ∣ v') := fun h => hpv (mul_dvd_mul_left p h)
    have hdiv : p ^ 2 ∣ u * v' := by
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k, by
        have : p * (p ^ 2 * k) = p * (u * v') := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp.pos this.symm⟩
    have hcop_pv' : Nat.Coprime (p ^ 2) v' := (hp.coprime_iff_not_dvd.mpr hnv').pow_left 2
    have hppu : p * p ∣ u := by
      have := hcop_pv'.dvd_of_dvd_mul_right hdiv
      simpa [pow_two] using this
    exact hpu hppu

private lemma part3_core (H M_tot L B_log : ℝ)
    (hH : 1 ≤ H) (hM : 1 ≤ M_tot) (hL : 1 ≤ L) (hB : 1 ≤ B_log) :
    let Q : ℝ := (H / M_tot) * L ^ 2 * B_log ^ 2
    M_tot ^ ((1 : ℝ) / 2) * Q ^ ((3 : ℝ) / 2) * L ^ 2 * B_log ^ ((1 : ℝ) / 2) /
        H ^ ((1 : ℝ) / 2) =
      M_tot * (Real.sqrt H * L ^ ((5 : ℝ) / 2) * B_log ^ ((7 : ℝ) / 4) / M_tot) ^ 2 := by
  dsimp only
  have hH_pos : 0 < H := by linarith
  have hM_pos : 0 < M_tot := by linarith
  have hL_pos : 0 < L := by linarith
  have hB_pos : 0 < B_log := by linarith
  have hQ_rpow : ((H / M_tot) * L ^ 2 * B_log ^ 2) ^ ((3 : ℝ) / 2) =
      H ^ ((3 : ℝ) / 2) / M_tot ^ ((3 : ℝ) / 2) * L ^ (3 : ℝ) * B_log ^ (3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (le_of_lt hH_pos) (le_of_lt hM_pos),
        ← Real.rpow_natCast L 2, ← Real.rpow_mul (le_of_lt hL_pos),
        ← Real.rpow_natCast B_log 2, ← Real.rpow_mul (le_of_lt hB_pos)]
    norm_num
  rw [hQ_rpow]
  have hH_lhs : H ^ ((3 : ℝ) / 2) / H ^ ((1 : ℝ) / 2) = H := by
    rw [← Real.rpow_sub hH_pos]; norm_num
  have hM_lhs : M_tot ^ ((1 : ℝ) / 2) / M_tot ^ ((3 : ℝ) / 2) = 1 / M_tot := by
    rw [← Real.rpow_sub hM_pos, show (1 : ℝ) / 2 - 3 / 2 = -1 by norm_num,
        Real.rpow_neg_one, one_div]
  have hL_lhs : L ^ (3 : ℝ) * L ^ 2 = L ^ (5 : ℝ) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; norm_num
  have hB_lhs : B_log ^ (3 : ℝ) * B_log ^ ((1 : ℝ) / 2) = B_log ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_add hB_pos]; norm_num
  have hlhs : M_tot ^ ((1 : ℝ) / 2) *
      (H ^ ((3 : ℝ) / 2) / M_tot ^ ((3 : ℝ) / 2) * L ^ (3 : ℝ) * B_log ^ (3 : ℝ)) *
      L ^ 2 * B_log ^ ((1 : ℝ) / 2) / H ^ ((1 : ℝ) / 2) =
      H * L ^ (5 : ℝ) * B_log ^ ((7 : ℝ) / 2) / M_tot := by
    calc _ = (M_tot ^ ((1 : ℝ) / 2) / M_tot ^ ((3 : ℝ) / 2)) *
            (H ^ ((3 : ℝ) / 2) / H ^ ((1 : ℝ) / 2)) *
            (L ^ (3 : ℝ) * L ^ 2) * (B_log ^ (3 : ℝ) * B_log ^ ((1 : ℝ) / 2)) := by ring
      _ = (1 / M_tot) * H * L ^ (5 : ℝ) * B_log ^ ((7 : ℝ) / 2) := by
          rw [hM_lhs, hH_lhs, hL_lhs, hB_lhs]
      _ = H * L ^ (5 : ℝ) * B_log ^ ((7 : ℝ) / 2) / M_tot := by ring
  have hrhs : M_tot * (Real.sqrt H * L ^ ((5 : ℝ) / 2) * B_log ^ ((7 : ℝ) / 4) / M_tot) ^ 2 =
      H * L ^ (5 : ℝ) * B_log ^ ((7 : ℝ) / 2) / M_tot := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hH_pos),
        ← Real.rpow_natCast (L ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hL_pos),
        ← Real.rpow_natCast (B_log ^ ((7 : ℝ) / 4)) 2, ← Real.rpow_mul (le_of_lt hB_pos)]
    norm_num
    have hM_ne : M_tot ≠ 0 := ne_of_gt hM_pos
    field_simp
  rw [hlhs, hrhs]

private lemma part4_core (c y U V : ℝ) (hc : 0 < c) (hy : 0 < y) (hU : 0 < U) (hV : 0 < V)
    (h : ((5 : ℝ) / (2 * c)) ^ 2 * U ^ 2 * V ^ 2 ≤ y) :
    ((5 : ℝ) / 4) * U ≤ c * Real.sqrt y / (2 * V) := by
  have hsq : ((5 : ℝ) / (2 * c) * U * V) ^ 2 ≤ (Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hy)]
    linarith [show ((5 : ℝ) / (2 * c) * U * V) ^ 2 = ((5 : ℝ) / (2 * c)) ^ 2 * U ^ 2 * V ^ 2 by ring]
  have hrt : (5 : ℝ) / (2 * c) * U * V ≤ Real.sqrt y := by
    nlinarith [Real.sqrt_nonneg y, show 0 ≤ (5 : ℝ) / (2 * c) * U * V by positivity]
  rw [le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hrt (le_of_lt hc)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hlhs : c * ((5 : ℝ) / (2 * c) * U * V) = (5 : ℝ) / 4 * U * (2 * V) := by
    field_simp; ring
  linarith

theorem Conjectures.Goldbach.RoughBilinearSmoothConvolutionAndRankinTail : (by
  classical
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  let distInt : ℝ → ℝ := fun t => |t - (round t : ℝ)|
  let geomCap : ℕ → ℝ → ℝ := fun H₁ t =>
    if distInt t = 0 then (H₁ : ℝ) else min (H₁ : ℝ) (1 / (2 * distInt t))
  exact
    (∀ (H₁ : ℕ) (U : Finset ℕ) (α : ℝ), U ⊆ Finset.Icc 1 H₁ →
      ‖∑ u ∈ U, ∑ v ∈ U, e (2 * α * (u : ℝ) * (v : ℝ))‖ ^ 2 ≤
        (U.card : ℝ) ^ 2 *
          ((H₁ : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 H₁, geomCap H₁ (2 * α * (h : ℝ)))) ∧
    (∀ u v : ℕ, Squarefree u → Squarefree v →
      (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 3 ∣ u * v)) ∧
      (Nat.Coprime u v → Squarefree (u * v))) ∧
    (∀ (H M_tot L B_log : ℝ), 1 ≤ H → 1 ≤ M_tot → 1 ≤ L → 1 ≤ B_log →
      let Q : ℝ := (H / M_tot) * L ^ 2 * B_log ^ 2
      M_tot ^ ((1 : ℝ) / 2) * Q ^ ((3 : ℝ) / 2) * L ^ 2 * B_log ^ ((1 : ℝ) / 2) /
          H ^ ((1 : ℝ) / 2) =
        M_tot * (Real.sqrt H * L ^ ((5 : ℝ) / 2) * B_log ^ ((7 : ℝ) / 4) / M_tot) ^ 2) ∧
    (∀ (c y U V : ℝ), 0 < c → 0 < y → 0 < U → 0 < V →
      ((5 : ℝ) / (2 * c)) ^ 2 * U ^ 2 * V ^ 2 ≤ y →
      ((5 : ℝ) / 4) * U ≤ c * Real.sqrt y / (2 * V))) := by
  classical
  exact ⟨part1_core, part2_core, part3_core, part4_core⟩
