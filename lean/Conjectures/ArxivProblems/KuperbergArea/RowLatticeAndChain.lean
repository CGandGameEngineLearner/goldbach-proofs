import Conjectures.ArxivProblems.KuperbergArea.RowLatticeCompact

namespace KuperbergArea

/-! ### Section 4: Lemma 3.5 (Common Supporting Line Across a Gap) -/

/-- Any nonzero linear functional on a compact convex body attains its maximum at an extreme point. -/
lemma exists_extremePoint_maximizing {K : Set Pt} (hK : Body K) {n : Pt} (hn : n ≠ 0) :
    ∃ z ∈ K.extremePoints ℝ, dot2 n z = suppFun K n := by
  set F : Set Pt := { X ∈ K | dot2 n X = suppFun K n }
  have hF_comp : IsCompact F :=
    hK.compact.inter_right (isClosed_eq (rl_continuous_dot2_right n) continuous_const)
  have hF_ne : F.Nonempty := by
    obtain ⟨x, hxK, hx⟩ := rl_exists_mem_K_dot2_eq_suppFun hK n
    exact ⟨x, hxK, hx⟩
  obtain ⟨z, hzF, hz_max⟩ := hF_comp.exists_isMaxOn hF_ne
    (rl_continuous_dot2_right (rot90 n)).continuousOn
  have hnn : 0 < dot2 n n := by
    by_contra h; push Not at h
    exact hn (rl_eq_zero_of_dot2_self_eq_zero (le_antisymm h (rl_dot2_self_nonneg n)))
  refine ⟨z, ?_, hzF.2⟩
  rw [mem_extremePoints]
  refine ⟨hzF.1, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hdot_n : a * dot2 n x₁ + b * dot2 n x₂ = suppFun K n := by
    have := congrArg (dot2 n) hcomb
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right, hzF.2] at this
    exact this
  have hle1 : dot2 n x₁ ≤ suppFun K n := rl_dot2_le_suppFun hK n hx₁
  have hle2 : dot2 n x₂ ≤ suppFun K n := rl_dot2_le_suppFun hK n hx₂
  have hx1_n : dot2 n x₁ = suppFun K n := by
    by_contra hne
    have hlt : dot2 n x₁ < suppFun K n := lt_of_le_of_ne hle1 hne
    have p1 : a * dot2 n x₁ < a * suppFun K n := mul_lt_mul_of_pos_left hlt ha
    have p2 : b * dot2 n x₂ ≤ b * suppFun K n := mul_le_mul_of_nonneg_left hle2 (le_of_lt hb)
    have hs : a * suppFun K n + b * suppFun K n = suppFun K n := by
      rw [← add_mul, hab, one_mul]
    linarith only [hdot_n, p1, p2, hs]
  have hx2_n : dot2 n x₂ = suppFun K n := by
    by_contra hne
    have hlt : dot2 n x₂ < suppFun K n := lt_of_le_of_ne hle2 hne
    have p1 : a * dot2 n x₁ ≤ a * suppFun K n := mul_le_mul_of_nonneg_left hle1 (le_of_lt ha)
    have p2 : b * dot2 n x₂ < b * suppFun K n := mul_lt_mul_of_pos_left hlt hb
    have hs : a * suppFun K n + b * suppFun K n = suppFun K n := by
      rw [← add_mul, hab, one_mul]
    linarith only [hdot_n, p1, p2, hs]
  have hr1 : dot2 (rot90 n) x₁ ≤ dot2 (rot90 n) z := hz_max ⟨hx₁, hx1_n⟩
  have hr2 : dot2 (rot90 n) x₂ ≤ dot2 (rot90 n) z := hz_max ⟨hx₂, hx2_n⟩
  have hdot_r : a * dot2 (rot90 n) x₁ + b * dot2 (rot90 n) x₂ = dot2 (rot90 n) z := by
    have := congrArg (dot2 (rot90 n)) hcomb
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right] at this
    exact this
  have hx1_r : dot2 (rot90 n) x₁ = dot2 (rot90 n) z := by
    by_contra hne
    have hlt : dot2 (rot90 n) x₁ < dot2 (rot90 n) z := lt_of_le_of_ne hr1 hne
    have p1 := mul_lt_mul_of_pos_left hlt ha
    have p2 := mul_le_mul_of_nonneg_left hr2 (le_of_lt hb)
    have hs : a * dot2 (rot90 n) z + b * dot2 (rot90 n) z = dot2 (rot90 n) z := by
      rw [← add_mul, hab, one_mul]
    linarith only [hdot_r, p1, p2, hs]
  have hx2_r : dot2 (rot90 n) x₂ = dot2 (rot90 n) z := by
    by_contra hne
    have hlt : dot2 (rot90 n) x₂ < dot2 (rot90 n) z := lt_of_le_of_ne hr2 hne
    have p1 := mul_le_mul_of_nonneg_left hr1 (le_of_lt ha)
    have p2 := mul_lt_mul_of_pos_left hlt hb
    have hs : a * dot2 (rot90 n) z + b * dot2 (rot90 n) z = dot2 (rot90 n) z := by
      rw [← add_mul, hab, one_mul]
    linarith only [hdot_r, p1, p2, hs]
  have heq_of_orth : ∀ u : Pt, dot2 n u = dot2 n z → dot2 (rot90 n) u = dot2 (rot90 n) z → u = z := by
    intro u h1 h2
    have h1' : n.1 * (u.1 - z.1) + n.2 * (u.2 - z.2) = 0 := by unfold dot2 at h1; linarith only [h1]
    have h2' : -n.2 * (u.1 - z.1) + n.1 * (u.2 - z.2) = 0 := by unfold dot2 rot90 at h2; linarith only [h2]
    have hnn' : n.1 * n.1 + n.2 * n.2 ≠ 0 := ne_of_gt hnn
    have hx : (n.1 * n.1 + n.2 * n.2) * (u.1 - z.1) = 0 := by linear_combination n.1 * h1' - n.2 * h2'
    have hy : (n.1 * n.1 + n.2 * n.2) * (u.2 - z.2) = 0 := by linear_combination n.2 * h1' + n.1 * h2'
    ext
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hnn')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hnn')
  exact ⟨heq_of_orth x₁ (hx1_n.trans hzF.2.symm) hx1_r, heq_of_orth x₂ (hx2_n.trans hzF.2.symm) hx2_r⟩

/-- Lemma 3.5 (p. 7): midpoints `N_i, M_i` at the endpoints `α < β` of a gap share a common
    supporting line with normal angle in `[α.θ i, β.θ i]`. -/
theorem lemma3_5_common_support {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    (hExt : ∀ z ∈ K.extremePoints ℝ, ∃ (γ : PreRow) (j : ℤ), IsOptRow K γ ∧ midPt K γ j = z)
    {α β : PreRow} (hgap : IsRowGap K α β) (i : ℤ) :
    ∃ c ∈ Set.Icc (α.θ i) (β.θ i),
      midPt K α i ∈ suppLine K c ∧ midPt K β i ∈ suppLine K c := by
  set a : ℝ := α.θ i
  set b : ℝ := β.θ i
  set x : Pt := midPt K α i
  set y : Pt := midPt K β i
  have hab_le : a ≤ b := (le_of_lt hgap.2.2.1) i
  by_cases heq_ab : a = b
  · refine ⟨a, ⟨le_refl _, hab_le⟩, midPt_mem_suppLine K α i, ?_⟩
    rw [heq_ab]; exact midPt_mem_suppLine K β i
  have hab : a < b := lt_of_le_of_ne hab_le heq_ab
  have hba_pi : b - a < Real.pi := hgap.2.2.2.1 i
  have hsin_ba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hba_pi
  have hxK : x ∈ K := hgap.1.2 i
  have hyK : y ∈ K := hgap.2.1.2 i
  have hxa : dot2 (unitVec a) x = suppFun K (unitVec a) := midPt_mem_suppLine K α i
  have hyb : dot2 (unitVec b) y = suppFun K (unitVec b) := midPt_mem_suppLine K β i
  -- Three exclusions for any optimal row `γ`
  have hclamp : ∀ γ : PreRow, IsOptRow K γ →
      minRow β (maxRow α γ) = α ∨ minRow β (maxRow α γ) = β := fun γ hγ => by
    have hρ : IsOptRow K (minRow β (maxRow α γ)) :=
      lemma3_4_minRow hK hOpt hgap.2.1 (lemma3_4_maxRow hK hOpt hgap.1 hγ)
    have hlo : α ≤ minRow β (maxRow α γ) := fun k =>
      le_min ((le_of_lt hgap.2.2.1) k) (le_max_left _ _)
    have hhi : minRow β (maxRow α γ) ≤ β := fun k => min_le_left _ _
    exact hgap.2.2.2.2 _ hρ hlo hhi
  have hexcl1 : ∀ γ : PreRow, IsOptRow K γ → ¬(a < γ.θ i ∧ γ.θ i < b) := by
    intro γ hγ ⟨h1, h2⟩
    rcases hclamp γ hγ with hα_eq | hβ_eq
    · have hEq := congrArg (fun r : PreRow => r.θ i) hα_eq
      change min b (max a (γ.θ i)) = a at hEq
      rw [max_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)] at hEq
      linarith only [hEq, h1]
    · have hEq := congrArg (fun r : PreRow => r.θ i) hβ_eq
      change min b (max a (γ.θ i)) = b at hEq
      rw [max_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)] at hEq
      linarith only [hEq, h2]
  have hexcl2 : ∀ γ : PreRow, IsOptRow K γ → γ.θ i = a →
      dot2 (tanVec a) (midPt K γ i) ≤ dot2 (tanVec a) x := by
    intro γ hγ hγa
    have hρ_eq : minRow β (maxRow α γ) = α := by
      rcases hclamp γ hγ with h | h
      · exact h
      · exfalso
        have hEq := congrArg (fun r : PreRow => r.θ i) h
        change min b (max a (γ.θ i)) = b at hEq
        rw [hγa, max_self, min_eq_right (le_of_lt hab)] at hEq
        linarith only [hEq, hab]
    have hord := lemma3_4_order hK hOpt hγ hgap.2.1 i (by linarith only [hγa, hab])
    have hprev : γ.θ (i - 1) ≤ α.θ (i - 1) := by
      have h1 := congrArg (fun r : PreRow => r.θ (i - 1)) hρ_eq
      simp only [minRow, maxRow] at h1
      have hmax_le : max (α.θ (i - 1)) (γ.θ (i - 1)) ≤ β.θ (i - 1) :=
        max_le ((le_of_lt hgap.2.2.1) (i - 1)) hord.1
      rw [min_eq_right hmax_le] at h1
      exact le_trans (le_max_right _ _) (le_of_eq h1)
    have hnext : γ.θ (i + 1) ≤ α.θ (i + 1) := by
      have h1 := congrArg (fun r : PreRow => r.θ (i + 1)) hρ_eq
      simp only [minRow, maxRow] at h1
      have hmax_le : max (α.θ (i + 1)) (γ.θ (i + 1)) ≤ β.θ (i + 1) :=
        max_le ((le_of_lt hgap.2.2.1) (i + 1)) hord.2
      rw [min_eq_right hmax_le] at h1
      exact le_trans (le_max_right _ _) (le_of_eq h1)
    have hm := midPt_tan_mono hK hγa hprev hnext
    rwa [hγa] at hm
  have hexcl3 : ∀ γ : PreRow, IsOptRow K γ → γ.θ i = b →
      dot2 (tanVec b) y ≤ dot2 (tanVec b) (midPt K γ i) := by
    intro γ hγ hγb
    have hρ_eq : minRow β (maxRow α γ) = β := by
      rcases hclamp γ hγ with h | h
      · exfalso
        have hEq := congrArg (fun r : PreRow => r.θ i) h
        change min b (max a (γ.θ i)) = a at hEq
        rw [hγb, max_eq_right (le_of_lt hab), min_self] at hEq
        linarith only [hEq, hab]
      · exact h
    have hord := lemma3_4_order hK hOpt hgap.1 hγ i (by linarith only [hγb, hab])
    have hprev : β.θ (i - 1) ≤ γ.θ (i - 1) := by
      have h1 := congrArg (fun r : PreRow => r.θ (i - 1)) hρ_eq
      simp only [minRow, maxRow, max_eq_right hord.1] at h1
      exact le_trans (le_of_eq h1.symm) (min_le_right _ _)
    have hnext : β.θ (i + 1) ≤ γ.θ (i + 1) := by
      have h1 := congrArg (fun r : PreRow => r.θ (i + 1)) hρ_eq
      simp only [minRow, maxRow, max_eq_right hord.2] at h1
      exact le_trans (le_of_eq h1.symm) (min_le_right _ _)
    exact midPt_tan_mono hK hγb.symm hprev hnext
  -- Check if `L_a` or `L_b` already contains both `x` and `y`
  have hya_le : dot2 (unitVec a) (y - x) ≤ 0 := by
    rw [dot2_sub_right, hxa]; linarith only [rl_dot2_le_suppFun hK (unitVec a) hyK]
  have hyb_ge : 0 ≤ dot2 (unitVec b) (y - x) := by
    rw [dot2_sub_right, hyb]; linarith only [rl_dot2_le_suppFun hK (unitVec b) hxK]
  by_cases ha0 : dot2 (unitVec a) (y - x) = 0
  · refine ⟨a, ⟨le_refl _, hab_le⟩, hxa, ?_⟩
    rw [dot2_sub_right, hxa] at ha0; change dot2 (unitVec a) y = suppFun K (unitVec a)
    linarith only [ha0]
  by_cases hb0 : dot2 (unitVec b) (y - x) = 0
  · refine ⟨b, ⟨hab_le, le_refl _⟩, ?_, hyb⟩
    rw [dot2_sub_right, hyb] at hb0; change dot2 (unitVec b) x = suppFun K (unitVec b)
    linarith only [hb0]
  set p : ℝ := dot2 (unitVec b) (y - x)
  set q : ℝ := -dot2 (unitVec a) (y - x)
  have hp : 0 < p := lt_of_le_of_ne hyb_ge (Ne.symm hb0)
  have hq : 0 < q := by
    have : dot2 (unitVec a) (y - x) < 0 := lt_of_le_of_ne hya_le ha0
    linarith only [this]
  set n : Pt := p • unitVec a + q • unitVec b
  obtain ⟨c, hcIoo, r, hr_pos, hn_eq0⟩ := rl_exists_angle_of_pos_comb hab hba_pi hp hq
  have hn_eq : n = r • unitVec c := hn_eq0
  have hnx_ny : dot2 n x = dot2 n y := by
    have h0 : dot2 n (y - x) = 0 := by
      simp only [n, dot2_add_left, dot2_smul_left]; simp only [p, q]; ring
    rw [dot2_sub_right] at h0; linarith only [h0]
  by_cases hmax_n : suppFun K n ≤ dot2 n x
  · refine ⟨c, ⟨le_of_lt hcIoo.1, le_of_lt hcIoo.2⟩, ?_, ?_⟩
    · change dot2 (unitVec c) x = suppFun K (unitVec c)
      have h1 : r * dot2 (unitVec c) x = dot2 n x := by rw [← dot2_smul_left, ← hn_eq]
      have h2 : suppFun K n = r * suppFun K (unitVec c) := by
        rw [hn_eq, rl_suppFun_nonneg_smul hK (le_of_lt hr_pos)]
      have hle := rl_dot2_le_suppFun hK (unitVec c) hxK
      nlinarith only [h1, h2, hmax_n, hle, hr_pos]
    · change dot2 (unitVec c) y = suppFun K (unitVec c)
      have h1 : r * dot2 (unitVec c) y = dot2 n y := by rw [← dot2_smul_left, ← hn_eq]
      have h2 : suppFun K n = r * suppFun K (unitVec c) := by
        rw [hn_eq, rl_suppFun_nonneg_smul hK (le_of_lt hr_pos)]
      have hle := rl_dot2_le_suppFun hK (unitVec c) hyK
      nlinarith only [h1, h2, hmax_n, hnx_ny, hle, hr_pos]
  exfalso
  push Not at hmax_n
  have hn_ne : n ≠ 0 := by
    intro h0
    have := congrArg (fun v => dot2 v v) h0
    rw [hn_eq, dot2_smul_left, dot2_smul_right, unitVec_dot_self] at this
    have hzero : dot2 (0 : Pt) 0 = 0 := by unfold dot2; simp
    nlinarith only [this, hzero, hr_pos]
  obtain ⟨z, hz_ext, hz_n⟩ := exists_extremePoint_maximizing hK hn_ne
  have hzK : z ∈ K := hz_ext.1
  have hnz_x : 0 < dot2 n (z - x) := by rw [dot2_sub_right, hz_n]; linarith only [hmax_n]
  have hnz_y : 0 < dot2 n (z - y) := by rw [dot2_sub_right, hz_n, ← hnx_ny]; linarith only [hmax_n]
  have hna_zx : dot2 (unitVec a) (z - x) ≤ 0 := by
    rw [dot2_sub_right, hxa]; linarith only [rl_dot2_le_suppFun hK (unitVec a) hzK]
  have hnb_zy : dot2 (unitVec b) (z - y) ≤ 0 := by
    rw [dot2_sub_right, hyb]; linarith only [rl_dot2_le_suppFun hK (unitVec b) hzK]
  have hnb_zx : 0 < dot2 (unitVec b) (z - x) := by
    have h1 : dot2 n (z - x) = p * dot2 (unitVec a) (z - x) + q * dot2 (unitVec b) (z - x) := by
      simp only [n, dot2_add_left, dot2_smul_left]
    nlinarith only [h1, hnz_x, hna_zx, hp, hq]
  have hna_zy : 0 < dot2 (unitVec a) (z - y) := by
    have h1 : dot2 n (z - y) = p * dot2 (unitVec a) (z - y) + q * dot2 (unitVec b) (z - y) := by
      simp only [n, dot2_add_left, dot2_smul_left]
    nlinarith only [h1, hnz_y, hnb_zy, hp, hq]
  -- Obtain optimal row `γ` with `midPt K γ i = z` and `γ.θ i ∈ [a, a + 2π)`
  obtain ⟨γ₀, j, hγ₀_opt, hγ₀_mid⟩ := hExt z hz_ext
  let γ₁ : PreRow := cyclicShiftRow (j - i) γ₀
  have hγ₁_opt : IsOptRow K γ₁ := isOptRow_cyclicShiftRow (j - i) hγ₀_opt
  have hγ₁_mid : midPt K γ₁ i = z := by
    rw [midPt_cyclicShiftRow]
    have hij : i + (j - i) = j := by ring
    rw [hij, hγ₀_mid]
  set kLift : ℤ := -⌊(γ₁.θ i - a) / (2 * Real.pi)⌋
  let γ : PreRow := addTwoPiRow kLift γ₁
  have hγ_opt : IsOptRow K γ := isOptRow_addTwoPiRow kLift hγ₁_opt
  have hγ_mid : midPt K γ i = z := by rw [midPt_addTwoPiRow, hγ₁_mid]
  set c' : ℝ := γ.θ i
  have hc'_lo : a ≤ c' := by
    have hfl := Int.floor_le ((γ₁.θ i - a) / (2 * Real.pi))
    have hpi2 : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hpi2)
    rw [div_mul_cancel₀ _ (ne_of_gt hpi2)] at hmul
    change a ≤ γ₁.θ i + (kLift : ℝ) * (2 * Real.pi)
    simp only [kLift, Int.cast_neg]; linarith only [hmul]
  have hc'_hi : c' < a + 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one ((γ₁.θ i - a) / (2 * Real.pi))
    have hpi2 : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hmul := mul_lt_mul_of_pos_right hfl hpi2
    rw [div_mul_cancel₀ _ (ne_of_gt hpi2)] at hmul
    change γ₁.θ i + (kLift : ℝ) * (2 * Real.pi) < a + 2 * Real.pi
    simp only [kLift, Int.cast_neg]; linarith only [hmul]
  have hv_supp : z ∈ suppLine K c' := hγ_mid ▸ midPt_mem_suppLine K γ i
  have hv_ge : ∀ X ∈ K, 0 ≤ dot2 (unitVec c') (z - X) := fun X hXK => by
    rw [dot2_sub_right]
    have h1 : dot2 (unitVec c') z = suppFun K (unitVec c') := hv_supp
    linarith only [h1, rl_dot2_le_suppFun hK (unitVec c') hXK]
  -- Deduce `0 ≤ sin (c' - a)` and `sin (c' - b) ≤ 0`
  have hsin_ca_nonneg : 0 ≤ Real.sin (c' - a) := by
    set l1 : ℝ := dot2 (unitVec a) (z - y)
    set l2 : ℝ := -dot2 (unitVec a) (z - x)
    set wa : Pt := l1 • (z - x) + l2 • (z - y)
    have hwa_a : dot2 (unitVec a) wa = 0 := by
      simp only [wa, dot2_add_right, dot2_smul_right, l1, l2]; ring
    have hwa_tan : wa = dot2 (tanVec a) wa • tanVec a := by
      conv_lhs => rw [rl_pt_decomp_basis a wa]
      rw [hwa_a, zero_smul, zero_add]
    have hn_wa : 0 < dot2 n wa := by
      simp only [wa, dot2_add_right, dot2_smul_right]
      exact add_pos_of_pos_of_nonneg (mul_pos hna_zy hnz_x) (mul_nonneg (by linarith only [hna_zx]) (le_of_lt hnz_y))
    have hn_Ta : dot2 n (tanVec a) = q * Real.sin (b - a) := by
      simp only [n, dot2_add_left, dot2_smul_left, rl_dot2_unitVec_tanVec, mul_zero, zero_add,
        dot2_comm (unitVec b), rl_dot2_tanVec_unitVec_diff]
    have htwa_pos : 0 < dot2 (tanVec a) wa := by
      have h1 : dot2 n wa = dot2 (tanVec a) wa * (q * Real.sin (b - a)) := by
        conv_lhs => rw [hwa_tan]
        rw [dot2_smul_right, hn_Ta]
      exact pos_of_mul_pos_left (h1 ▸ hn_wa) (le_of_lt (mul_pos hq hsin_ba))
    have hv_wa : 0 ≤ dot2 (unitVec c') wa := by
      simp only [wa, dot2_add_right, dot2_smul_right]
      exact add_nonneg (mul_nonneg (le_of_lt hna_zy) (hv_ge x hxK))
        (mul_nonneg (by linarith only [hna_zx]) (hv_ge y hyK))
    have h1 : dot2 (unitVec c') wa = dot2 (tanVec a) wa * Real.sin (c' - a) := by
      conv_lhs => rw [hwa_tan]
      rw [dot2_smul_right, dot2_comm (unitVec c') (tanVec a), rl_dot2_tanVec_unitVec_diff]
    exact nonneg_of_mul_nonneg_right (h1 ▸ hv_wa) htwa_pos
  have hsin_cb_nonpos : Real.sin (c' - b) ≤ 0 := by
    set m1 : ℝ := -dot2 (unitVec b) (z - y)
    set m2 : ℝ := dot2 (unitVec b) (z - x)
    set wb : Pt := m1 • (z - x) + m2 • (z - y)
    have hwb_b : dot2 (unitVec b) wb = 0 := by
      simp only [wb, dot2_add_right, dot2_smul_right, m1, m2]; ring
    have hwb_tan : wb = dot2 (tanVec b) wb • tanVec b := by
      conv_lhs => rw [rl_pt_decomp_basis b wb]
      rw [hwb_b, zero_smul, zero_add]
    have hn_wb : 0 < dot2 n wb := by
      simp only [wb, dot2_add_right, dot2_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hnb_zy]) (le_of_lt hnz_x))
        (mul_pos hnb_zx hnz_y)
    have hn_Tb : dot2 n (tanVec b) = -p * Real.sin (b - a) := by
      simp only [n, dot2_add_left, dot2_smul_left, rl_dot2_unitVec_tanVec, mul_zero, add_zero,
        rl_dot2_unitVec_tanVec_diff]; ring
    have htwb_neg : dot2 (tanVec b) wb < 0 := by
      have h1 : dot2 n wb = (-dot2 (tanVec b) wb) * (p * Real.sin (b - a)) := by
        conv_lhs => rw [hwb_tan]
        rw [dot2_smul_right, hn_Tb]; ring
      have hpos := pos_of_mul_pos_left (h1 ▸ hn_wb) (le_of_lt (mul_pos hp hsin_ba))
      linarith only [hpos]
    have hv_wb : 0 ≤ dot2 (unitVec c') wb := by
      simp only [wb, dot2_add_right, dot2_smul_right]
      exact add_nonneg (mul_nonneg (by linarith only [hnb_zy]) (hv_ge x hxK))
        (mul_nonneg (le_of_lt hnb_zx) (hv_ge y hyK))
    have h1 : dot2 (unitVec c') wb = (-dot2 (tanVec b) wb) * (-Real.sin (c' - b)) := by
      conv_lhs => rw [hwb_tan]
      rw [dot2_smul_right, dot2_comm (unitVec c') (tanVec b), rl_dot2_tanVec_unitVec_diff]; ring
    have hnn := nonneg_of_mul_nonneg_right (h1 ▸ hv_wb) (by linarith only [htwb_neg])
    linarith only [hnn]
  have hc'_le_pi : c' - a ≤ Real.pi := by
    by_contra hgt; push Not at hgt
    have h1 : 0 < Real.sin (c' - a - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hgt]) (by linarith only [hc'_hi])
    rw [Real.sin_sub_pi] at h1; linarith only [h1, hsin_ca_nonneg]
  have hc'_le_b : c' ≤ b := by
    by_contra hgt; push Not at hgt
    have h1 : 0 < Real.sin (c' - b) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hgt]) (by linarith only [hc'_le_pi, hab])
    linarith only [h1, hsin_cb_nonpos]
  -- Eliminate all three cases in `[a, b]`
  by_cases hca_eq : c' = a
  · have hle := hexcl2 γ hγ_opt hca_eq
    rw [hγ_mid] at hle
    have hzx_tan : z - x = dot2 (tanVec a) (z - x) • tanVec a := by
      have hza : dot2 (unitVec a) z = suppFun K (unitVec a) := hca_eq ▸ hv_supp
      exact rl_sub_eq_tanVec_smul (hxa.trans hza.symm)
    have h1 : dot2 (unitVec b) (z - x) = dot2 (tanVec a) (z - x) * Real.sin (b - a) := by
      conv_lhs => rw [hzx_tan]
      rw [dot2_smul_right, dot2_comm (unitVec b) (tanVec a), rl_dot2_tanVec_unitVec_diff]
    have hpos := pos_of_mul_pos_left (h1 ▸ hnb_zx) (le_of_lt hsin_ba)
    rw [dot2_sub_right] at hpos; linarith only [hpos, hle]
  by_cases hcb_eq : c' = b
  · have hge := hexcl3 γ hγ_opt hcb_eq
    rw [hγ_mid] at hge
    have hzy_tan : z - y = dot2 (tanVec b) (z - y) • tanVec b := by
      have hzb : dot2 (unitVec b) z = suppFun K (unitVec b) := hcb_eq ▸ hv_supp
      exact rl_sub_eq_tanVec_smul (hyb.trans hzb.symm)
    have h1 : dot2 (unitVec a) (z - y) = (-dot2 (tanVec b) (z - y)) * Real.sin (b - a) := by
      conv_lhs => rw [hzy_tan]
      rw [dot2_smul_right, rl_dot2_unitVec_tanVec_diff]; ring
    have hpos := pos_of_mul_pos_left (h1 ▸ hna_zy) (le_of_lt hsin_ba)
    rw [dot2_sub_right] at hpos; linarith only [hpos, hge]
  exact hexcl1 γ hγ_opt ⟨lt_of_le_of_ne hc'_lo (Ne.symm hca_eq), lt_of_le_of_ne hc'_le_b hcb_eq⟩

/-! ### Section 5: Pivot Analysis (Lemma 3.2) and Exact Gap Anatomy (Lemma 3.6) -/

/-- Row `α` admits a CCW pivot at side `i`: `midPt K α i` has a supporting angle in `(α.θ i, α.θ i + π)`. -/
def CanPivotUp (K : Set Pt) (α : PreRow) (i : ℤ) : Prop :=
  ∃ c : ℝ, α.θ i < c ∧ c < α.θ i + Real.pi ∧ midPt K α i ∈ suppLine K c

/-- Row `α` admits a CW pivot at side `i`: `midPt K α i` has a supporting angle in `(α.θ i - π, α.θ i)`. -/
def CanPivotDown (K : Set Pt) (α : PreRow) (i : ℤ) : Prop :=
  ∃ c : ℝ, α.θ i - Real.pi < c ∧ c < α.θ i ∧ midPt K α i ∈ suppLine K c

lemma mem_suppLine_of_between {K : Set Pt} (hK : Body K) {a c b : ℝ}
    (hac : a < c) (hcb : c < b) (hba : b - a < Real.pi)
    {X : Pt} (hXK : X ∈ K) (ha : X ∈ suppLine K a) (hb : X ∈ suppLine K b) :
    X ∈ suppLine K c := by
  have hsin_ba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hac, hcb]) hba
  have hsin_bc : 0 < Real.sin (b - c) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hcb) (by linarith only [hac, hba])
  have hsin_ca : 0 < Real.sin (c - a) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hac) (by linarith only [hcb, hba])
  change dot2 (unitVec c) X = suppFun K (unitVec c)
  apply le_antisymm (rl_dot2_le_suppFun hK (unitVec c) hXK)
  apply csSup_le ((rl_body_nonempty hK).image _)
  rintro _ ⟨Y, hYK, rfl⟩
  dsimp only
  have hlin := rl_unitVec_linComb_three a c b
  have hdot := congrArg (fun v => dot2 v (X - Y)) hlin
  simp only [dot2_add_left, dot2_smul_left, dot2_sub_right] at hdot
  have hXa : dot2 (unitVec a) X = suppFun K (unitVec a) := ha
  have hXb : dot2 (unitVec b) X = suppFun K (unitVec b) := hb
  have hYa : dot2 (unitVec a) Y ≤ dot2 (unitVec a) X := hXa ▸ rl_dot2_le_suppFun hK _ hYK
  have hYb : dot2 (unitVec b) Y ≤ dot2 (unitVec b) X := hXb ▸ rl_dot2_le_suppFun hK _ hYK
  have hnn : 0 ≤ Real.sin (b - a) * (dot2 (unitVec c) X - dot2 (unitVec c) Y) := by
    have p1 := mul_nonneg (le_of_lt hsin_bc) (sub_nonneg.mpr hYa)
    have p2 := mul_nonneg (le_of_lt hsin_ca) (sub_nonneg.mpr hYb)
    linarith only [hdot, p1, p2]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hsin_ba)

lemma rl_sin_pivot_id (u a c v : ℝ) :
    Real.sin (a - u) * Real.sin (v - c) - Real.sin (v - a) * Real.sin (c - u) =
      -Real.sin (c - a) * Real.sin (v - u) := by
  have h1 : v - c = (v - a) - (c - a) := by ring
  have h2 : c - u = (a - u) + (c - a) := by ring
  have h3 : v - u = (v - a) + (a - u) := by ring
  rw [h1, h2, h3]
  rw [Real.sin_sub (v - a), Real.sin_add (a - u), Real.sin_add (v - a)]
  ring

lemma rl_sin_ptolemy (t0 t1 t2 t3 : ℝ) :
    Real.sin (t2 - t0) * Real.sin (t3 - t1) - Real.sin (t1 - t0) * Real.sin (t3 - t2) =
      Real.sin (t2 - t1) * Real.sin (t3 - t0) := by
  have h1 : t2 - t0 = (t2 - t1) + (t1 - t0) := by ring
  have h2 : t3 - t1 = (t3 - t2) + (t2 - t1) := by ring
  have h3 : t3 - t0 = (t3 - t2) + (t2 - t1) + (t1 - t0) := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_add, Real.sin_add, Real.sin_add, Real.cos_add]
  have hcs := Real.sin_sq_add_cos_sq (t2 - t1)
  linear_combination Real.sin (t1 - t0) * Real.sin (t3 - t2) * hcs

/-- Exact doubled area change when pivoting side `i` around any point `m ∈ suppLine K c`
    lying on `suppLine K (α.θ i)` at signed offsets `-a₂` and `+b₂` from the endpoints. -/
lemma doubleAreaRow_pivot_point (K : Set Pt) (α : PreRow) (i : ℤ) (c : ℝ)
    (h1 : α.θ (i - 1) < c) (h2 : c < α.θ (i + 1))
    (h3 : c - α.θ (i - 1) < Real.pi) (h4 : α.θ (i + 1) - c < Real.pi)
    {m : Pt} {a₂ b₂ : ℝ}
    (hp_m : interPt K (α.θ (i - 1)) (α.θ i) - m = (-a₂) • tanVec (α.θ i))
    (hz_m : interPt K (α.θ i) (α.θ (i + 1)) - m = b₂ • tanVec (α.θ i))
    (hm_c : m ∈ suppLine K c) :
    doubleAreaRow K (replaceAngle α i c h1 h2 h3 h4) - doubleAreaRow K α =
      Real.sin (c - α.θ i) *
        (a₂ ^ 2 * Real.sin (α.θ i - α.θ (i - 1)) / Real.sin (c - α.θ (i - 1)) -
          b₂ ^ 2 * Real.sin (α.θ (i + 1) - α.θ i) / Real.sin (α.θ (i + 1) - c)) := by
  set u := α.θ (i - 1)
  set a := α.θ i
  set v := α.θ (i + 1)
  set p := interPt K u a
  set z := interPt K a v
  set P := interPt K u c
  set Z := interPt K c v
  have hscu : Real.sin (c - u) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) h3)
  have hsvc : Real.sin (v - c) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2) h4)
  have hsau : Real.sin (a - u) ≠ 0 := α.prev_step_sin_ne_zero i
  have hsva : Real.sin (v - a) ≠ 0 := α.step_sin_ne_zero i
  set s1 : ℝ := dot2 (tanVec c) (P - m)
  set s2 : ℝ := dot2 (tanVec c) (Z - m)
  have hPm : P - m = s1 • tanVec c :=
    rl_sub_eq_tanVec_smul (hm_c.trans (dot2_unitVec_interPt_right K hscu).symm)
  have hZm : Z - m = s2 • tanVec c :=
    rl_sub_eq_tanVec_smul (hm_c.trans (dot2_unitVec_interPt_left K hsvc).symm)
  have hs1 : s1 = -a₂ * Real.sin (a - u) / Real.sin (c - u) := by
    have hdot : dot2 (unitVec u) (P - m) = dot2 (unitVec u) (p - m) := by
      rw [dot2_sub_right, dot2_sub_right, dot2_unitVec_interPt_left K hscu,
        dot2_unitVec_interPt_left K hsau]
    rw [hPm, hp_m, dot2_smul_right, dot2_smul_right,
      rl_dot2_unitVec_tanVec_diff, rl_dot2_unitVec_tanVec_diff] at hdot
    field_simp [hscu]; linarith only [hdot]
  have hs2 : s2 = b₂ * Real.sin (v - a) / Real.sin (v - c) := by
    have hdot : dot2 (unitVec v) (Z - m) = dot2 (unitVec v) (z - m) := by
      rw [dot2_sub_right, dot2_sub_right, dot2_unitVec_interPt_right K hsvc,
        dot2_unitVec_interPt_right K hsva]
    rw [hZm, hz_m, dot2_smul_right, dot2_smul_right,
      rl_dot2_unitVec_tanVec_diff, rl_dot2_unitVec_tanVec_diff] at hdot
    have hvc' : Real.sin (c - v) = -Real.sin (v - c) := by rw [← Real.sin_neg]; ring_nf
    have hva' : Real.sin (a - v) = -Real.sin (v - a) := by rw [← Real.sin_neg]; ring_nf
    rw [hvc', hva'] at hdot
    field_simp [hsvc]; linarith only [hdot]
  have hΔ := doubleAreaRow_replaceAngle_sub K α i c h1 h2 h3 h4
  dsimp only at hΔ
  have hloop : det2 (P - p) (Z - z) - 2 * det2 (z - p) ((1 / 2 : ℝ) • (P + Z) - p) =
      det2 (p - m) (P - m) + det2 (P - m) (Z - m) + det2 (Z - m) (z - m) + det2 (z - m) (p - m) := by
    unfold det2; simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hΔ, hloop, hp_m, hz_m, hPm, hZm]
  simp only [det2_smul_left, det2_smul_right, det2_self, mul_zero, add_zero, rl_det2_tanVec_tanVec]
  have hca' : Real.sin (a - c) = -Real.sin (c - a) := by rw [← Real.sin_neg]; ring_nf
  rw [hca', hs1, hs2]
  field_simp [hscu, hsvc]; ring

/-- Exact doubled area change when pivoting side `i` around its midpoint `midPt K α i`. -/
lemma doubleAreaRow_pivot_one (K : Set Pt) (α : PreRow) (i : ℤ) (c : ℝ)
    (h1 : α.θ (i - 1) < c) (h2 : c < α.θ (i + 1))
    (h3 : c - α.θ (i - 1) < Real.pi) (h4 : α.θ (i + 1) - c < Real.pi)
    (hm_c : midPt K α i ∈ suppLine K c) :
    doubleAreaRow K (replaceAngle α i c h1 h2 h3 h4) - doubleAreaRow K α =
      -(sideLen K α i / 2) ^ 2 * (Real.sin (c - α.θ i)) ^ 2 *
        Real.sin (α.θ (i + 1) - α.θ (i - 1)) /
          (Real.sin (c - α.θ (i - 1)) * Real.sin (α.θ (i + 1) - c)) := by
  set h : ℝ := sideLen K α i / 2
  have hsub := rowVert_sub_prev_eq_sideLen_smul K α i
  have hmid : midPt K α i = (1 / 2 : ℝ) • (interPt K (α.θ (i - 1)) (α.θ i) +
      interPt K (α.θ i) (α.θ (i + 1))) := rfl
  have hsub' : interPt K (α.θ i) (α.θ (i + 1)) - interPt K (α.θ (i - 1)) (α.θ i) =
      sideLen K α i • tanVec (α.θ i) := by
    unfold rowVert at hsub
    have heq : i - 1 + 1 = i := by ring
    rwa [heq] at hsub
  have hp_m : interPt K (α.θ (i - 1)) (α.θ i) - midPt K α i = (-h) • tanVec (α.θ i) := by
    rw [hmid]
    have h1' := congrArg Prod.fst hsub'
    have h2' := congrArg Prod.snd hsub'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2'
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h]; linarith only [h1']
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h]; linarith only [h2']
  have hz_m : interPt K (α.θ i) (α.θ (i + 1)) - midPt K α i = h • tanVec (α.θ i) := by
    rw [hmid]
    have h1' := congrArg Prod.fst hsub'
    have h2' := congrArg Prod.snd hsub'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2'
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h]; linarith only [h1']
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h]; linarith only [h2']
  rw [doubleAreaRow_pivot_point K α i c h1 h2 h3 h4 hp_m hz_m hm_c]
  have hscu : Real.sin (c - α.θ (i - 1)) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) h3)
  have hsvc : Real.sin (α.θ (i + 1) - c) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2) h4)
  have hid := rl_sin_pivot_id (α.θ (i - 1)) (α.θ i) c (α.θ (i + 1))
  field_simp [hscu, hsvc]
  linear_combination h ^ 2 * Real.sin (c - α.θ i) * hid

lemma det2_tanVec_opposite (α : PreRow) (i : ℤ) :
    det2 (tanVec (α.θ (i + 1))) (tanVec (α.θ (i + 3))) =
      -det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) := by
  rw [rl_det2_tanVec_tanVec, rl_det2_tanVec_tanVec]
  have h3 : α.θ (i + 3) = α.θ (i - 1) + 2 * Real.pi := by
    have : i + 3 = (i - 1) + 4 := by ring
    rw [this, α.periodic]
  rw [h3]
  have hsub : α.θ (i - 1) + 2 * Real.pi - α.θ (i + 1) = (α.θ (i - 1) - α.θ (i + 1)) + 2 * Real.pi := by ring
  rw [hsub, Real.sin_add_two_pi, ← Real.sin_neg]; ring_nf

/-- Lemma 3.2 (part 1): at any available pivot of a nondegenerate optimal row, `[T_-, T_+] ≤ 0`. -/
lemma pivot_det_nonpos {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : IsOptRow K α) {i : ℤ} (hlen : 0 < sideLen K α i)
    (hpiv : CanPivotUp K α i ∨ CanPivotDown K α i) :
    det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) ≤ 0 := by
  rw [rl_det2_tanVec_tanVec]
  have hpos_of_c : ∀ c' : ℝ,
      α.θ (i - 1) < c' → c' < α.θ (i + 1) →
      c' - α.θ (i - 1) < Real.pi → α.θ (i + 1) - c' < Real.pi →
      Real.sin (c' - α.θ i) ≠ 0 → midPt K α i ∈ suppLine K c' →
      Real.sin (α.θ (i + 1) - α.θ (i - 1)) ≤ 0 := by
    intro c' h1 h2 h3 h4 hsc hm_c
    have hΔ := doubleAreaRow_pivot_one K α i c' h1 h2 h3 h4 hm_c
    have hge : 0 ≤ doubleAreaRow K (replaceAngle α i c' h1 h2 h3 h4) - doubleAreaRow K α := by
      linarith only [hOpt (replaceAngle α i c' h1 h2 h3 h4), hα.1]
    rw [hΔ] at hge
    have hden : 0 < Real.sin (c' - α.θ (i - 1)) * Real.sin (α.θ (i + 1) - c') :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) h3)
        (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2) h4)
    have hnum : 0 ≤ -(sideLen K α i / 2) ^ 2 * (Real.sin (c' - α.θ i)) ^ 2 *
        Real.sin (α.θ (i + 1) - α.θ (i - 1)) := by
      have hm := mul_nonneg hge (le_of_lt hden)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at hm
    have hcoeff : 0 < (sideLen K α i / 2) ^ 2 * (Real.sin (c' - α.θ i)) ^ 2 :=
      mul_pos (sq_pos_of_pos (half_pos hlen)) (sq_pos_of_ne_zero hsc)
    nlinarith only [hnum, hcoeff]
  rcases hpiv with ⟨c, hca, hcpi, hmc⟩ | ⟨c, hcpi, hca, hmc⟩
  · set bnd := min c (min (α.θ (i + 1)) (α.θ (i - 1) + Real.pi))
    have hbnd : α.θ i < bnd :=
      lt_min hca (lt_min (by linarith only [α.step_pos i]) (by linarith only [α.prev_step_lt_pi i]))
    set c' := (α.θ i + bnd) / 2
    have h1' : α.θ i < c' := by simp only [c']; linarith only [hbnd]
    have h2' : c' < bnd := by simp only [c']; linarith only [hbnd]
    have hc'c : c' < c := lt_of_lt_of_le h2' (min_le_left _ _)
    have hc'v : c' < α.θ (i + 1) := lt_of_lt_of_le (lt_of_lt_of_le h2' (min_le_right _ _)) (min_le_left _ _)
    have hc'u : c' < α.θ (i - 1) + Real.pi :=
      lt_of_lt_of_le (lt_of_lt_of_le h2' (min_le_right _ _)) (min_le_right _ _)
    have hm_c' := mem_suppLine_of_between hK h1' hc'c (by linarith only [hcpi])
      (hα.2 i) (midPt_mem_suppLine K α i) hmc
    have hsc : Real.sin (c' - α.θ i) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1') (by linarith only [hc'c, hcpi]))
    exact hpos_of_c c' (by linarith only [α.prev_step_pos i, h1']) hc'v
      (by linarith only [hc'u]) (by linarith only [α.step_lt_pi i, h1']) hsc hm_c'
  · set bnd := max c (max (α.θ (i - 1)) (α.θ (i + 1) - Real.pi))
    have hbnd : bnd < α.θ i :=
      max_lt hca (max_lt (by linarith only [α.prev_step_pos i]) (by linarith only [α.step_lt_pi i]))
    set c' := (bnd + α.θ i) / 2
    have h1' : bnd < c' := by simp only [c']; linarith only [hbnd]
    have h2' : c' < α.θ i := by simp only [c']; linarith only [hbnd]
    have hcc' : c < c' := lt_of_le_of_lt (le_max_left _ _) h1'
    have huc' : α.θ (i - 1) < c' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h1'
    have hvc' : α.θ (i + 1) - Real.pi < c' :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h1'
    have hm_c' := mem_suppLine_of_between hK hcc' h2' (by linarith only [hcpi])
      (hα.2 i) hmc (midPt_mem_suppLine K α i)
    have hsc : Real.sin (c' - α.θ i) ≠ 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h2') (by linarith only [hcc', hcpi])
      have hneg : Real.sin (c' - α.θ i) = -Real.sin (α.θ i - c') := by rw [← Real.sin_neg]; ring_nf
      rw [hneg]; linarith only [hpos]
    exact hpos_of_c c' huc' (by linarith only [α.step_pos i, h2'])
      (by linarith only [α.prev_step_lt_pi i, h2']) (by linarith only [hvc']) hsc hm_c'

/-- Equation (3.4) (upward pivot): across a gap `α < β`, any upward pivot in `α` at a changed
    position has strict negative determinant `[T_-, T_+] < 0`. -/
lemma pivot_det_neg_of_gap_up {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α β : PreRow} (hgap : IsRowGap K α β) {i : ℤ}
    (hlt : α.θ i < β.θ i) (hpiv : CanPivotUp K α i) :
    det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) < 0 := by
  have hle := pivot_det_nonpos hK hOpt hgap.1 (sideLen_pos_of_isOptRow hK hArea hOpt hgap.1 i)
    (Or.inl hpiv)
  apply lt_of_le_of_ne hle
  intro heq0
  rw [rl_det2_tanVec_tanVec] at heq0
  obtain ⟨c, hca, hcpi, hmc⟩ := hpiv
  set bnd := min (min c (β.θ i)) (min (α.θ (i + 1)) (α.θ (i - 1) + Real.pi))
  have hbnd : α.θ i < bnd :=
    lt_min (lt_min hca hlt)
      (lt_min (by linarith only [α.step_pos i]) (by linarith only [α.prev_step_lt_pi i]))
  set c' := (α.θ i + bnd) / 2
  have h1' : α.θ i < c' := by simp only [c']; linarith only [hbnd]
  have h2' : c' < bnd := by simp only [c']; linarith only [hbnd]
  have hc'c : c' < c := lt_of_lt_of_le (lt_of_lt_of_le h2' (min_le_left _ _)) (min_le_left _ _)
  have hc'b : c' < β.θ i := lt_of_lt_of_le (lt_of_lt_of_le h2' (min_le_left _ _)) (min_le_right _ _)
  have hc'v : c' < α.θ (i + 1) := lt_of_lt_of_le (lt_of_lt_of_le h2' (min_le_right _ _)) (min_le_left _ _)
  have hc'u : c' < α.θ (i - 1) + Real.pi :=
    lt_of_lt_of_le (lt_of_lt_of_le h2' (min_le_right _ _)) (min_le_right _ _)
  have hm_c' := mem_suppLine_of_between hK h1' hc'c (by linarith only [hcpi])
    (hgap.1.2 i) (midPt_mem_suppLine K α i) hmc
  let α' := replaceAngle α i c' (by linarith only [α.prev_step_pos i, h1']) hc'v
    (by linarith only [hc'u]) (by linarith only [α.step_lt_pi i, h1'])
  have hΔ := doubleAreaRow_pivot_one K α i c' (by linarith only [α.prev_step_pos i, h1']) hc'v
    (by linarith only [hc'u]) (by linarith only [α.step_lt_pi i, h1']) hm_c'
  rw [heq0, mul_zero, zero_div] at hΔ
  have hα'_opt : IsOptRow K α' := isOptRow_of_doubleAreaRow_eq hK hOpt (by linarith only [hΔ, hgap.1.1])
  have hle1 : α ≤ α' := fun j => by
    by_cases hm : (j - i) % 4 = 0
    · change α.θ j ≤ if (j - i) % 4 = 0 then c' + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) else α.θ j
      simp only [hm, ↓reduceIte]
      have hj : j = i + 4 * ((j - i) / 4) := by omega
      have hαj : α.θ j = α.θ i + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hj]
        exact α.periodic_mul i ((j - i) / 4)
      rw [hαj]; linarith only [h1']
    · rw [replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ hm]
  have hle2 : α' ≤ β := fun j => by
    by_cases hm : (j - i) % 4 = 0
    · change (if (j - i) % 4 = 0 then c' + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) else α.θ j) ≤ β.θ j
      simp only [hm, ↓reduceIte]
      have hj : j = i + 4 * ((j - i) / 4) := by omega
      have hβj : β.θ j = β.θ i + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hj]
        exact β.periodic_mul i ((j - i) / 4)
      rw [hβj]; linarith only [hc'b]
    · rw [replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ hm]; exact (le_of_lt hgap.2.2.1) j
  rcases hgap.2.2.2.2 α' hα'_opt hle1 hle2 with h | h
  · have := congrArg (fun r : PreRow => r.θ i) h
    rw [replaceAngle_self] at this; linarith only [this, h1']
  · have := congrArg (fun r : PreRow => r.θ i) h
    rw [replaceAngle_self] at this; linarith only [this, hc'b]

/-- Equation (3.4) (downward pivot): across a gap `α < β`, any downward pivot in `β` at a changed
    position has strict negative determinant `[T_-, T_+] < 0`. -/
lemma pivot_det_neg_of_gap_down {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α β : PreRow} (hgap : IsRowGap K α β) {i : ℤ}
    (hlt : α.θ i < β.θ i) (hpiv : CanPivotDown K β i) :
    det2 (tanVec (β.θ (i - 1))) (tanVec (β.θ (i + 1))) < 0 := by
  have hle := pivot_det_nonpos hK hOpt hgap.2.1 (sideLen_pos_of_isOptRow hK hArea hOpt hgap.2.1 i)
    (Or.inr hpiv)
  apply lt_of_le_of_ne hle
  intro heq0
  rw [rl_det2_tanVec_tanVec] at heq0
  obtain ⟨c, hcpi, hcb, hmc⟩ := hpiv
  set bnd := max (max c (α.θ i)) (max (β.θ (i - 1)) (β.θ (i + 1) - Real.pi))
  have hbnd : bnd < β.θ i :=
    max_lt (max_lt hcb hlt)
      (max_lt (by linarith only [β.prev_step_pos i]) (by linarith only [β.step_lt_pi i]))
  set c' := (bnd + β.θ i) / 2
  have h1' : bnd < c' := by simp only [c']; linarith only [hbnd]
  have h2' : c' < β.θ i := by simp only [c']; linarith only [hbnd]
  have hcc' : c < c' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h1'
  have hac' : α.θ i < c' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h1'
  have huc' : β.θ (i - 1) < c' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h1'
  have hvc' : β.θ (i + 1) - Real.pi < c' :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h1'
  have hm_c' := mem_suppLine_of_between hK hcc' h2' (by linarith only [hcpi])
    (hgap.2.1.2 i) hmc (midPt_mem_suppLine K β i)
  let β' := replaceAngle β i c' huc' (by linarith only [β.step_pos i, h2'])
    (by linarith only [β.prev_step_lt_pi i, h2']) (by linarith only [hvc'])
  have hΔ := doubleAreaRow_pivot_one K β i c' huc' (by linarith only [β.step_pos i, h2'])
    (by linarith only [β.prev_step_lt_pi i, h2']) (by linarith only [hvc']) hm_c'
  rw [heq0, mul_zero, zero_div] at hΔ
  have hβ'_opt : IsOptRow K β' := isOptRow_of_doubleAreaRow_eq hK hOpt (by linarith only [hΔ, hgap.2.1.1])
  have hle1 : α ≤ β' := fun j => by
    by_cases hm : (j - i) % 4 = 0
    · change α.θ j ≤ if (j - i) % 4 = 0 then c' + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) else β.θ j
      simp only [hm, ↓reduceIte]
      have hj : j = i + 4 * ((j - i) / 4) := by omega
      have hαj : α.θ j = α.θ i + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hj]
        exact α.periodic_mul i ((j - i) / 4)
      rw [hαj]; linarith only [hac']
    · rw [replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ hm]; exact (le_of_lt hgap.2.2.1) j
  have hle2 : β' ≤ β := fun j => by
    by_cases hm : (j - i) % 4 = 0
    · change (if (j - i) % 4 = 0 then c' + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) else β.θ j) ≤ β.θ j
      simp only [hm, ↓reduceIte]
      have hj : j = i + 4 * ((j - i) / 4) := by omega
      have hβj : β.θ j = β.θ i + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hj]
        exact β.periodic_mul i ((j - i) / 4)
      rw [hβj]; linarith only [h2']
    · rw [replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ hm]
  rcases hgap.2.2.2.2 β' hβ'_opt hle1 hle2 with h | h
  · have := congrArg (fun r : PreRow => r.θ i) h
    rw [replaceAngle_self] at this; linarith only [this, hac']
  · have := congrArg (fun r : PreRow => r.θ i) h
    rw [replaceAngle_self] at this; linarith only [this, h2']

private lemma rl_tendsto_sin_mul_div (c : ℝ) :
    Filter.Tendsto (fun t : ℝ => Real.sin (c * t) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have hd : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
    simpa [mul_zero, Real.cos_zero] using h1
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  simpa [smul_eq_mul, div_eq_inv_mul, mul_zero, Real.sin_zero, zero_add, sub_zero] using ht

private lemma rl_tendsto_sin_affine (a b : ℝ) :
    Filter.Tendsto (fun t : ℝ => Real.sin (a + b * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin a)) := by
  have ht0 : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Filter.Tendsto (fun t : ℝ => a + b * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).mul ht0)
    simpa [mul_zero, add_zero] using this
  exact (Real.continuous_sin.tendsto a).comp hlin

private lemma rl_tendsto_pivot_ratio (t0 t1 t2 t3 h1 h2 sgn k1 k2 : ℝ)
    (hs01 : Real.sin (t1 - t0) ≠ 0) (hs12 : Real.sin (t2 - t1) ≠ 0) (hs23 : Real.sin (t3 - t2) ≠ 0)
    (hsgn2 : sgn ^ 2 = 1) :
    Filter.Tendsto (fun t : ℝ =>
      -h1 ^ 2 * (Real.sin (sgn * k1 * t) / t) ^ 2 * Real.sin (t2 - t0) /
          (Real.sin (t1 + sgn * k1 * t - t0) * Real.sin (t2 - (t1 + sgn * k1 * t))) -
      2 * h1 * h2 * (Real.sin (sgn * k1 * t) / t) * (Real.sin (sgn * k2 * t) / t) /
          Real.sin (t2 + sgn * k2 * t - (t1 + sgn * k1 * t)) +
      h1 ^ 2 * (Real.sin (sgn * k1 * t) / t) ^ 2 * Real.sin (sgn * k2 * t) /
          (Real.sin (t2 - (t1 + sgn * k1 * t)) * Real.sin (t2 + sgn * k2 * t - (t1 + sgn * k1 * t))) -
      h2 ^ 2 * (Real.sin (sgn * k2 * t) / t) ^ 2 * Real.sin (t3 - (t1 + sgn * k1 * t)) /
          (Real.sin (t2 + sgn * k2 * t - (t1 + sgn * k1 * t)) * Real.sin (t3 - (t2 + sgn * k2 * t))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-h1 ^ 2 * Real.sin (t2 - t0) / (Real.sin (t1 - t0) * Real.sin (t2 - t1))) * k1 ^ 2 -
        2 * (h1 * h2 / Real.sin (t2 - t1)) * k1 * k2 +
        (-h2 ^ 2 * Real.sin (t3 - t1) / (Real.sin (t2 - t1) * Real.sin (t3 - t2))) * k2 ^ 2)) := by
  have hte1 := rl_tendsto_sin_mul_div (sgn * k1)
  have hte2 := rl_tendsto_sin_mul_div (sgn * k2)
  have hce2 : Filter.Tendsto (fun t : ℝ => Real.sin (sgn * k2 * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [zero_add, Real.sin_zero] using rl_tendsto_sin_affine 0 (sgn * k2)
  have h1a : Filter.Tendsto (fun t : ℝ => Real.sin (t1 + sgn * k1 * t - t0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin (t1 - t0))) := by
    have hfun : (fun t : ℝ => Real.sin (t1 + sgn * k1 * t - t0)) =
        fun t => Real.sin ((t1 - t0) + (sgn * k1) * t) := funext fun t => by ring_nf
    rw [hfun]; exact rl_tendsto_sin_affine (t1 - t0) (sgn * k1)
  have h1b : Filter.Tendsto (fun t : ℝ => Real.sin (t2 - (t1 + sgn * k1 * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin (t2 - t1))) := by
    have hfun : (fun t : ℝ => Real.sin (t2 - (t1 + sgn * k1 * t))) =
        fun t => Real.sin ((t2 - t1) + (-(sgn * k1)) * t) := funext fun t => by ring_nf
    rw [hfun]; exact rl_tendsto_sin_affine (t2 - t1) (-(sgn * k1))
  have h2a : Filter.Tendsto (fun t : ℝ => Real.sin (t2 + sgn * k2 * t - (t1 + sgn * k1 * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin (t2 - t1))) := by
    have hfun : (fun t : ℝ => Real.sin (t2 + sgn * k2 * t - (t1 + sgn * k1 * t))) =
        fun t => Real.sin ((t2 - t1) + (sgn * k2 - sgn * k1) * t) := funext fun t => by ring_nf
    rw [hfun]; exact rl_tendsto_sin_affine (t2 - t1) (sgn * k2 - sgn * k1)
  have h4a : Filter.Tendsto (fun t : ℝ => Real.sin (t3 - (t2 + sgn * k2 * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin (t3 - t2))) := by
    have hfun : (fun t : ℝ => Real.sin (t3 - (t2 + sgn * k2 * t))) =
        fun t => Real.sin ((t3 - t2) + (-(sgn * k2)) * t) := funext fun t => by ring_nf
    rw [hfun]; exact rl_tendsto_sin_affine (t3 - t2) (-(sgn * k2))
  have hnum4 : Filter.Tendsto (fun t : ℝ => Real.sin (t3 - (t1 + sgn * k1 * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin (t3 - t1))) := by
    have hfun : (fun t : ℝ => Real.sin (t3 - (t1 + sgn * k1 * t))) =
        fun t => Real.sin ((t3 - t1) + (-(sgn * k1)) * t) := funext fun t => by ring_nf
    rw [hfun]; exact rl_tendsto_sin_affine (t3 - t1) (-(sgn * k1))
  have ht1' := (((tendsto_const_nhds (x := -h1 ^ 2)).mul (hte1.pow 2)).mul
    (tendsto_const_nhds (x := Real.sin (t2 - t0)))).div (h1a.mul h1b) (mul_ne_zero hs01 hs12)
  have ht2' := (((tendsto_const_nhds (x := 2 * h1 * h2)).mul hte1).mul hte2).div h2a hs12
  have ht3' := (((tendsto_const_nhds (x := h1 ^ 2)).mul (hte1.pow 2)).mul hce2).div
    (h1b.mul h2a) (mul_ne_zero hs12 hs12)
  have ht4' := (((tendsto_const_nhds (x := h2 ^ 2)).mul (hte2.pow 2)).mul hnum4).div
    (h2a.mul h4a) (mul_ne_zero hs12 hs23)
  have hcomb := ((ht1'.sub ht2').add ht3').sub ht4'
  have hlim : -h1 ^ 2 * (sgn * k1) ^ 2 * Real.sin (t2 - t0) / (Real.sin (t1 - t0) * Real.sin (t2 - t1)) -
      2 * h1 * h2 * (sgn * k1) * (sgn * k2) / Real.sin (t2 - t1) +
      h1 ^ 2 * (sgn * k1) ^ 2 * 0 / (Real.sin (t2 - t1) * Real.sin (t2 - t1)) -
      h2 ^ 2 * (sgn * k2) ^ 2 * Real.sin (t3 - t1) / (Real.sin (t2 - t1) * Real.sin (t3 - t2)) =
      (-h1 ^ 2 * Real.sin (t2 - t0) / (Real.sin (t1 - t0) * Real.sin (t2 - t1))) * k1 ^ 2 -
        2 * (h1 * h2 / Real.sin (t2 - t1)) * k1 * k2 +
        (-h2 ^ 2 * Real.sin (t3 - t1) / (Real.sin (t2 - t1) * Real.sin (t3 - t2))) * k2 ^ 2 := by
    have hk12 : 2 * h1 * h2 * (sgn * k1) * (sgn * k2) = 2 * h1 * h2 * k1 * k2 := by
      linear_combination 2 * h1 * h2 * k1 * k2 * hsgn2
    rw [mul_pow, mul_pow, hsgn2, one_mul, one_mul, hk12]
    field_simp [hs01, hs12, hs23]
    ring
  rw [hlim] at hcomb
  exact hcomb

private lemma rl_pivot_two_alg (t0 t1 t2 t3 h1 h2 e1v e2v t : ℝ)
    (hd1 : Real.sin (t1 + e1v - t0) ≠ 0)
    (hd2 : Real.sin (t2 - (t1 + e1v)) ≠ 0)
    (hd3 : Real.sin (t2 + e2v - (t1 + e1v)) ≠ 0)
    (hd4 : Real.sin (t3 - (t2 + e2v)) ≠ 0)
    (ht0 : t ≠ 0) :
    (-h1 ^ 2 * Real.sin e1v ^ 2 * Real.sin (t2 - t0) /
        (Real.sin (t1 + e1v - t0) * Real.sin (t2 - (t1 + e1v)))) +
    Real.sin e2v *
        ((h2 - h1 * Real.sin e1v / Real.sin (t2 - (t1 + e1v))) ^ 2 *
            Real.sin (t2 - (t1 + e1v)) / Real.sin (t2 + e2v - (t1 + e1v)) -
          h2 ^ 2 * Real.sin (t3 - t2) / Real.sin (t3 - (t2 + e2v))) =
    t ^ 2 * (
      -h1 ^ 2 * (Real.sin e1v / t) ^ 2 * Real.sin (t2 - t0) /
          (Real.sin (t1 + e1v - t0) * Real.sin (t2 - (t1 + e1v))) -
      2 * h1 * h2 * (Real.sin e1v / t) * (Real.sin e2v / t) /
          Real.sin (t2 + e2v - (t1 + e1v)) +
      h1 ^ 2 * (Real.sin e1v / t) ^ 2 * Real.sin e2v /
          (Real.sin (t2 - (t1 + e1v)) * Real.sin (t2 + e2v - (t1 + e1v))) -
      h2 ^ 2 * (Real.sin e2v / t) ^ 2 * Real.sin (t3 - (t1 + e1v)) /
          (Real.sin (t2 + e2v - (t1 + e1v)) * Real.sin (t3 - (t2 + e2v)))) := by
  have hid2 := rl_sin_pivot_id (t1 + e1v) t2 (t2 + e2v) t3
  have he2s : t2 + e2v - t2 = e2v := by ring
  rw [he2s] at hid2
  field_simp [hd1, hd2, hd3, hd4, ht0]
  linear_combination h2 ^ 2 * Real.sin e2v * Real.sin (t1 + e1v - t0) * Real.sin (t2 - (t1 + e1v)) * hid2

/-- Lemma 3.2 (part 2, unified): no nondegenerate optimal row admits two adjacent pivots in the
    same rotational direction (`sgn = 1` for upward, `sgn = -1` for downward). -/
private lemma not_adjacent_pivot_same_dir {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : IsOptRow K α) (i : ℤ)
    (hlen1 : 0 < sideLen K α i) (hlen2 : 0 < sideLen K α (i + 1))
    {sgn c1 c2 : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hc1_pos : 0 < sgn * (c1 - α.θ i)) (hc1_pi : sgn * (c1 - α.θ i) < Real.pi)
    (hm1_c : midPt K α i ∈ suppLine K c1)
    (hc2_pos : 0 < sgn * (c2 - α.θ (i + 1))) (hc2_pi : sgn * (c2 - α.θ (i + 1)) < Real.pi)
    (hm2_c : midPt K α (i + 1) ∈ suppLine K c2) : False := by
  set t0 := α.θ (i - 1)
  set t1 := α.θ i
  set t2 := α.θ (i + 1)
  set t3 := α.θ (i + 2)
  have ht01 : 0 < t1 - t0 := α.prev_step_pos i
  have ht01' : t1 - t0 < Real.pi := α.prev_step_lt_pi i
  have ht12 : 0 < t2 - t1 := α.step_pos i
  have ht12' : t2 - t1 < Real.pi := α.step_lt_pi i
  have ht23 : 0 < t3 - t2 := by
    have h := α.step_pos (i + 1)
    have h12 : i + 1 + 1 = i + 2 := by ring
    rwa [h12] at h
  have ht23' : t3 - t2 < Real.pi := by
    have h := α.step_lt_pi (i + 1)
    have h12 : i + 1 + 1 = i + 2 := by ring
    rwa [h12] at h
  have ht34 : 0 < t0 + 2 * Real.pi - t3 := by
    have h3 : α.θ (i + 3) = t0 + 2 * Real.pi := by
      have hi3 : i + 3 = (i - 1) + 4 := by ring
      rw [hi3, α.periodic]
    rw [← h3]
    have h := α.step_pos (i + 2)
    have h23 : i + 2 + 1 = i + 3 := by ring
    rwa [h23] at h
  have ht34' : t0 + 2 * Real.pi - t3 < Real.pi := by
    have h3 : α.θ (i + 3) = t0 + 2 * Real.pi := by
      have hi3 : i + 3 = (i - 1) + 4 := by ring
      rw [hi3, α.periodic]
    rw [← h3]
    have h := α.step_lt_pi (i + 2)
    have h23 : i + 2 + 1 = i + 3 := by ring
    rwa [h23] at h
  have hs01 : 0 < Real.sin (t1 - t0) := Real.sin_pos_of_pos_of_lt_pi ht01 ht01'
  have hs12 : 0 < Real.sin (t2 - t1) := Real.sin_pos_of_pos_of_lt_pi ht12 ht12'
  have hs23 : 0 < Real.sin (t3 - t2) := Real.sin_pos_of_pos_of_lt_pi ht23 ht23'
  have hs34 : 0 < Real.sin (t0 + 2 * Real.pi - t3) := Real.sin_pos_of_pos_of_lt_pi ht34 ht34'
  have hs30_neg : Real.sin (t3 - t0) < 0 := by
    have h1 : t0 + 2 * Real.pi - t3 = (t0 - t3) + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_two_pi] at hs34
    have h2 : Real.sin (t3 - t0) = -Real.sin (t0 - t3) := by rw [← Real.sin_neg]; ring_nf
    linarith only [hs34, h2]
  have hpiv1 : CanPivotUp K α i ∨ CanPivotDown K α i := by
    rcases hsgn with rfl | rfl
    · left; exact ⟨c1, by linarith only [hc1_pos], by linarith only [hc1_pi], hm1_c⟩
    · right; exact ⟨c1, by linarith only [hc1_pi], by linarith only [hc1_pos], hm1_c⟩
  have hpiv2 : CanPivotUp K α (i + 1) ∨ CanPivotDown K α (i + 1) := by
    rcases hsgn with rfl | rfl
    · left; exact ⟨c2, by linarith only [hc2_pos], by linarith only [hc2_pi], hm2_c⟩
    · right; exact ⟨c2, by linarith only [hc2_pi], by linarith only [hc2_pos], hm2_c⟩
  have hs20_np : Real.sin (t2 - t0) ≤ 0 := by
    have := pivot_det_nonpos hK hOpt hα hlen1 hpiv1
    rwa [rl_det2_tanVec_tanVec] at this
  have hs31_np : Real.sin (t3 - t1) ≤ 0 := by
    have := pivot_det_nonpos hK hOpt hα hlen2 hpiv2
    have h1 : i + 1 - 1 = i := by ring
    have h2 : i + 1 + 1 = i + 2 := by ring
    rw [h1, h2, rl_det2_tanVec_tanVec] at this; exact this
  set h1 := sideLen K α i / 2
  set h2 := sideLen K α (i + 1) / 2
  have hh1 : 0 < h1 := half_pos hlen1
  have hh2 : 0 < h2 := half_pos hlen2
  set A1 : ℝ := -h1 ^ 2 * Real.sin (t2 - t0) / (Real.sin (t1 - t0) * Real.sin (t2 - t1))
  set A2 : ℝ := -h2 ^ 2 * Real.sin (t3 - t1) / (Real.sin (t2 - t1) * Real.sin (t3 - t2))
  set B : ℝ := h1 * h2 / Real.sin (t2 - t1)
  have hA1_nn : 0 ≤ A1 :=
    div_nonneg (by nlinarith only [sq_nonneg h1, hs20_np]) (le_of_lt (mul_pos hs01 hs12))
  have hA2_nn : 0 ≤ A2 :=
    div_nonneg (by nlinarith only [sq_nonneg h2, hs31_np]) (le_of_lt (mul_pos hs12 hs23))
  have hB_pos : 0 < B := div_pos (mul_pos hh1 hh2) hs12
  have hdisc : A1 * A2 - B ^ 2 < 0 := by
    have hpt := rl_sin_ptolemy t0 t1 t2 t3
    have hnum_neg : Real.sin (t2 - t0) * Real.sin (t3 - t1) -
        Real.sin (t1 - t0) * Real.sin (t3 - t2) < 0 := by
      rw [hpt]; exact mul_neg_of_pos_of_neg hs12 hs30_neg
    have hcalc : A1 * A2 - B ^ 2 =
        h1 ^ 2 * h2 ^ 2 * (Real.sin (t2 - t0) * Real.sin (t3 - t1) -
          Real.sin (t1 - t0) * Real.sin (t3 - t2)) /
          (Real.sin (t1 - t0) * Real.sin (t2 - t1) ^ 2 * Real.sin (t3 - t2)) := by
      simp only [A1, A2, B]
      field_simp [ne_of_gt hs01, ne_of_gt hs12, ne_of_gt hs23]
    rw [hcalc]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hh1) (sq_pos_of_pos hh2)) hnum_neg)
      (mul_pos (mul_pos hs01 (sq_pos_of_pos hs12)) hs23)
  obtain ⟨k1, k2, hk1, hk2, hQ_neg⟩ :
      ∃ k1 k2 : ℝ, 0 < k1 ∧ 0 < k2 ∧ A1 * k1 ^ 2 - 2 * B * k1 * k2 + A2 * k2 ^ 2 < 0 := by
    by_cases hA10 : A1 = 0
    · refine ⟨A2 / B + 1, 1, add_pos_of_nonneg_of_pos (div_nonneg hA2_nn (le_of_lt hB_pos)) one_pos,
        one_pos, ?_⟩
      rw [hA10]; have hB0 : B ≠ 0 := ne_of_gt hB_pos
      have : 0 * (A2 / B + 1) ^ 2 - 2 * B * (A2 / B + 1) * 1 + A2 * 1 ^ 2 = -A2 - 2 * B := by
        field_simp [hB0]; ring
      rw [this]; linarith only [hA2_nn, hB_pos]
    · have hA1_pos : 0 < A1 := lt_of_le_of_ne hA1_nn (Ne.symm hA10)
      refine ⟨B, A1, hB_pos, hA1_pos, ?_⟩
      have : A1 * B ^ 2 - 2 * B * B * A1 + A2 * A1 ^ 2 = A1 * (A1 * A2 - B ^ 2) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg hA1_pos hdisc
  -- Asymptotic ratio `g(t) = (Δ₁ + Δ₂) / t² → Q(k1, k2) < 0` as `t → 0⁺`
  let e1 : ℝ → ℝ := fun t => sgn * k1 * t
  let e2 : ℝ → ℝ := fun t => sgn * k2 * t
  let g : ℝ → ℝ := fun t =>
    -h1 ^ 2 * (Real.sin (e1 t) / t) ^ 2 * Real.sin (t2 - t0) /
        (Real.sin (t1 + e1 t - t0) * Real.sin (t2 - (t1 + e1 t))) -
    2 * h1 * h2 * (Real.sin (e1 t) / t) * (Real.sin (e2 t) / t) /
        Real.sin (t2 + e2 t - (t1 + e1 t)) +
    h1 ^ 2 * (Real.sin (e1 t) / t) ^ 2 * Real.sin (e2 t) /
        (Real.sin (t2 - (t1 + e1 t)) * Real.sin (t2 + e2 t - (t1 + e1 t))) -
    h2 ^ 2 * (Real.sin (e2 t) / t) ^ 2 * Real.sin (t3 - (t1 + e1 t)) /
        (Real.sin (t2 + e2 t - (t1 + e1 t)) * Real.sin (t3 - (t2 + e2 t)))
  have hg_tend : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds (A1 * k1 ^ 2 - 2 * B * k1 * k2 + A2 * k2 ^ 2)) := by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    exact rl_tendsto_pivot_ratio t0 t1 t2 t3 h1 h2 sgn k1 k2
      (ne_of_gt hs01) (ne_of_gt hs12) (ne_of_gt hs23) hsgn2
  -- Pick small `t > 0` where `g t < 0` and all angle steps stay in `(0, π)`
  obtain ⟨δ, hδ_pos, hδ_g⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_tend (-(A1 * k1 ^ 2 - 2 * B * k1 * k2 + A2 * k2 ^ 2) / 2)
    (by linarith only [hQ_neg])
  set Kmax := k1 + k2
  have hKmax : 0 < Kmax := add_pos hk1 hk2
  set gap := min (min (sgn * (c1 - t1)) (sgn * (c2 - t2)))
    (min (min (min (t1 - t0) (Real.pi - (t1 - t0))) (min (t2 - t1) (Real.pi - (t2 - t1))))
      (min (t3 - t2) (Real.pi - (t3 - t2))))
  have hgap_pos : 0 < gap :=
    lt_min (lt_min hc1_pos hc2_pos)
      (lt_min (lt_min (lt_min ht01 (sub_pos.mpr ht01')) (lt_min ht12 (sub_pos.mpr ht12')))
        (lt_min ht23 (sub_pos.mpr ht23')))
  set t : ℝ := min δ (gap / (2 * Kmax)) / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ_pos (div_pos hgap_pos (mul_pos two_pos hKmax)))
  have ht_δ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ_pos (div_pos hgap_pos (mul_pos two_pos hKmax)))) (min_le_left _ _)
  have hKt : Kmax * t < gap / 2 := by
    have h1 : t < gap / (2 * Kmax) :=
      lt_of_lt_of_le (half_lt_self (lt_min hδ_pos (div_pos hgap_pos (mul_pos two_pos hKmax)))) (min_le_right _ _)
    have h2 : t * (2 * Kmax) < gap := (lt_div_iff₀ (mul_pos two_pos hKmax)).mp h1
    linarith only [h2]
  have hgt_neg : g t < 0 := by
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_δ
    have hd := hδ_g (x := t) ht_pos ht_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hd.2, hQ_neg]
  have he1_bd : |e1 t| < gap / 2 := by
    have hsabs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    simp only [e1, abs_mul, hsabs, one_mul, abs_of_pos hk1, abs_of_pos ht_pos]
    have : k1 * t < Kmax * t := mul_lt_mul_of_pos_right (by linarith only [hk2]) ht_pos
    linarith only [this, hKt]
  have he2_bd : |e2 t| < gap / 2 := by
    have hsabs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    simp only [e2, abs_mul, hsabs, one_mul, abs_of_pos hk2, abs_of_pos ht_pos]
    have : k2 * t < Kmax * t := mul_lt_mul_of_pos_right (by linarith only [hk1]) ht_pos
    linarith only [this, hKt]
  have hgap1 : gap ≤ sgn * (c1 - t1) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hgap2 : gap ≤ sgn * (c2 - t2) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hgR : gap ≤ min (min (min (t1 - t0) (Real.pi - (t1 - t0))) (min (t2 - t1) (Real.pi - (t2 - t1))))
      (min (t3 - t2) (Real.pi - (t3 - t2))) := min_le_right _ _
  have hgt01 : gap ≤ t1 - t0 := le_trans hgR (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hgt01' : gap ≤ Real.pi - (t1 - t0) := le_trans hgR (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hgt12 : gap ≤ t2 - t1 := le_trans hgR (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hgt12' : gap ≤ Real.pi - (t2 - t1) := le_trans hgR (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hgt23 : gap ≤ t3 - t2 := le_trans hgR (le_trans (min_le_right _ _) (min_le_left _ _))
  have hgt23' : gap ≤ Real.pi - (t3 - t2) := le_trans hgR (le_trans (min_le_right _ _) (min_le_right _ _))
  have he1_l := (abs_lt.mp he1_bd).1; have he1_r := (abs_lt.mp he1_bd).2
  have he2_l := (abs_lt.mp he2_bd).1; have he2_r := (abs_lt.mp he2_bd).2
  have h1_a : t0 < t1 + e1 t := by linarith only [he1_l, hgt01, hgap_pos]
  have h1_b : t1 + e1 t < t2 := by linarith only [he1_r, hgt12, hgap_pos]
  have h1_c : t1 + e1 t - t0 < Real.pi := by linarith only [he1_r, hgt01', hgap_pos]
  have h1_d : t2 - (t1 + e1 t) < Real.pi := by linarith only [he1_l, hgt12', hgap_pos]
  have hm1_e1 : midPt K α i ∈ suppLine K (t1 + e1 t) := by
    rcases hsgn with rfl | rfl
    · exact mem_suppLine_of_between hK (by simp only [e1]; nlinarith only [hk1, ht_pos])
        (by linarith only [he1_r, hgap1, hgap_pos]) (by linarith only [hc1_pi])
        (hα.2 i) (midPt_mem_suppLine K α i) hm1_c
    · exact mem_suppLine_of_between hK (by linarith only [he1_l, hgap1, hgap_pos])
        (by simp only [e1]; nlinarith only [hk1, ht_pos]) (by linarith only [hc1_pi])
        (hα.2 i) hm1_c (midPt_mem_suppLine K α i)
  have hm2_e2 : midPt K α (i + 1) ∈ suppLine K (t2 + e2 t) := by
    rcases hsgn with rfl | rfl
    · exact mem_suppLine_of_between hK (by simp only [e2]; nlinarith only [hk2, ht_pos])
        (by linarith only [he2_r, hgap2, hgap_pos]) (by linarith only [hc2_pi])
        (hα.2 (i + 1)) (midPt_mem_suppLine K α (i + 1)) hm2_c
    · exact mem_suppLine_of_between hK (by linarith only [he2_l, hgap2, hgap_pos])
        (by simp only [e2]; nlinarith only [hk2, ht_pos]) (by linarith only [hc2_pi])
        (hα.2 (i + 1)) hm2_c (midPt_mem_suppLine K α (i + 1))
  -- Step 1: pivot side `i` to `t1 + e1 t`
  let α1 := replaceAngle α i (t1 + e1 t) h1_a h1_b h1_c h1_d
  have hΔ1 := doubleAreaRow_pivot_one K α i (t1 + e1 t) h1_a h1_b h1_c h1_d hm1_e1
  have hα1_m : α1.θ ((i + 1) - 1) = t1 + e1 t := by
    have hi1 : i + 1 - 1 = i := by ring
    rw [hi1]
    exact replaceAngle_self _ _ _ _ _ _ _
  have hα1_0 : α1.θ (i + 1) = t2 := replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ (by omega)
  have hα1_p : α1.θ ((i + 1) + 1) = t3 := by
    have hi2 : i + 1 + 1 = i + 2 := by ring
    rw [hi2]
    exact replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ (by omega)
  have h2_a : α1.θ ((i + 1) - 1) < t2 + e2 t := by rw [hα1_m]; linarith only [he1_r, he2_l, hgt12]
  have h2_b : t2 + e2 t < α1.θ ((i + 1) + 1) := by rw [hα1_p]; linarith only [he2_r, hgt23, hgap_pos]
  have h2_c : t2 + e2 t - α1.θ ((i + 1) - 1) < Real.pi := by rw [hα1_m]; linarith only [he1_l, he2_r, hgt12']
  have h2_d : α1.θ ((i + 1) + 1) - (t2 + e2 t) < Real.pi := by rw [hα1_p]; linarith only [he2_l, hgt23', hgap_pos]
  -- Compute shift `u1` of vertex `interPt K (t1 + e1 t) t2` along `L_{t2}`
  set u1 : ℝ := h1 * Real.sin (e1 t) / Real.sin (t2 - (t1 + e1 t))
  have hs_21e : Real.sin (t2 - (t1 + e1 t)) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1_b) h1_d)
  have hW1_shift : interPt K (t1 + e1 t) t2 - interPt K t1 t2 = u1 • tanVec t2 := by
    have hV_m1 : interPt K t1 t2 - midPt K α i = h1 • tanVec t1 := by
      have hsub := rowVert_sub_prev_eq_sideLen_smul K α i
      unfold rowVert at hsub
      have heq : i - 1 + 1 = i := by ring
      rw [heq] at hsub
      have h1' := congrArg Prod.fst hsub; have h2' := congrArg Prod.snd hsub
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2'
      ext
      · simp only [midPt, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1]; linarith only [h1']
      · simp only [midPt, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1]; linarith only [h2']
    have hcol : interPt K (t1 + e1 t) t2 - interPt K t1 t2 =
        dot2 (tanVec t2) (interPt K (t1 + e1 t) t2 - interPt K t1 t2) • tanVec t2 :=
      rl_sub_eq_tanVec_smul
        ((dot2_unitVec_interPt_right K (ne_of_gt hs12)).trans
          (dot2_unitVec_interPt_right K hs_21e).symm)
    have hdot : dot2 (unitVec (t1 + e1 t)) (interPt K (t1 + e1 t) t2 - interPt K t1 t2) =
        -h1 * Real.sin (e1 t) := by
      have h1' : dot2 (unitVec (t1 + e1 t)) (interPt K (t1 + e1 t) t2 - midPt K α i) = 0 := by
        rw [dot2_sub_right, dot2_unitVec_interPt_left K hs_21e]
        have : dot2 (unitVec (t1 + e1 t)) (midPt K α i) = suppFun K (unitVec (t1 + e1 t)) := hm1_e1
        linarith only [this]
      have h2' : interPt K (t1 + e1 t) t2 - interPt K t1 t2 =
          (interPt K (t1 + e1 t) t2 - midPt K α i) - (interPt K t1 t2 - midPt K α i) := by abel
      rw [h2', dot2_sub_right, h1', zero_sub, hV_m1, dot2_smul_right, rl_dot2_unitVec_tanVec_diff]
      have : Real.sin (t1 - (t1 + e1 t)) = -Real.sin (e1 t) := by rw [← Real.sin_neg]; ring_nf
      rw [this]; ring
    have hdot2 : dot2 (unitVec (t1 + e1 t)) (interPt K (t1 + e1 t) t2 - interPt K t1 t2) =
        dot2 (tanVec t2) (interPt K (t1 + e1 t) t2 - interPt K t1 t2) * (-Real.sin (t2 - (t1 + e1 t))) := by
      conv_lhs => rw [hcol]
      rw [dot2_smul_right, rl_dot2_unitVec_tanVec_diff]
    have hu1_eq : dot2 (tanVec t2) (interPt K (t1 + e1 t) t2 - interPt K t1 t2) = u1 := by
      simp only [u1]; field_simp [hs_21e]; linarith only [hdot, hdot2]
    rw [← hu1_eq]; exact hcol
  -- Step 2: pivot side `i + 1` in `α1` to `t2 + e2 t` around `midPt K α (i + 1)`
  have hsub2 := rowVert_sub_prev_eq_sideLen_smul K α (i + 1)
  have hsub2' : interPt K t2 t3 - interPt K t1 t2 = sideLen K α (i + 1) • tanVec t2 := by
    unfold rowVert at hsub2
    have h1' : i + 1 - 1 = i := by ring
    have h2' : i + 1 + 1 = i + 2 := by ring
    rwa [h1', h2'] at hsub2
  have hp2_m : interPt K (α1.θ ((i + 1) - 1)) (α1.θ (i + 1)) - midPt K α (i + 1) =
      (-(h2 - u1)) • tanVec (α1.θ (i + 1)) := by
    rw [hα1_m, hα1_0]
    have h1' := congrArg Prod.fst hsub2'; have h2' := congrArg Prod.snd hsub2'
    have h3' := congrArg Prod.fst hW1_shift; have h4' := congrArg Prod.snd hW1_shift
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2' h3' h4'
    have hm2_eq : midPt K α (i + 1) = (1 / 2 : ℝ) • (interPt K t1 t2 + interPt K t2 t3) := by
      unfold midPt
      have ha : i + 1 - 1 = i := by ring
      have hb : i + 1 + 1 = i + 2 := by ring
      rw [ha, hb]
    rw [hm2_eq]
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h2]; linarith only [h1', h3']
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2]; linarith only [h2', h4']
  have hz2_m : interPt K (α1.θ (i + 1)) (α1.θ ((i + 1) + 1)) - midPt K α (i + 1) =
      h2 • tanVec (α1.θ (i + 1)) := by
    rw [hα1_0, hα1_p]
    have h1' := congrArg Prod.fst hsub2'; have h2' := congrArg Prod.snd hsub2'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2'
    have hm2_eq : midPt K α (i + 1) = (1 / 2 : ℝ) • (interPt K t1 t2 + interPt K t2 t3) := by
      unfold midPt
      have ha : i + 1 - 1 = i := by ring
      have hb : i + 1 + 1 = i + 2 := by ring
      rw [ha, hb]
    rw [hm2_eq]
    ext
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h2]; linarith only [h1']
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2]; linarith only [h2']
  let α2 := replaceAngle α1 (i + 1) (t2 + e2 t) h2_a h2_b h2_c h2_d
  have hΔ2 := doubleAreaRow_pivot_point K α1 (i + 1) (t2 + e2 t) h2_a h2_b h2_c h2_d hp2_m hz2_m hm2_e2
  rw [hα1_m, hα1_0, hα1_p] at hΔ2
  have htot : doubleAreaRow K α2 - doubleAreaRow K α = t ^ 2 * g t := by
    have hadd : doubleAreaRow K α2 - doubleAreaRow K α =
        (doubleAreaRow K α1 - doubleAreaRow K α) + (doubleAreaRow K α2 - doubleAreaRow K α1) := by ring
    have he1s : t1 + e1 t - t1 = e1 t := by ring
    have he2s : t2 + e2 t - t2 = e2 t := by ring
    have hΔ1' : doubleAreaRow K α1 - doubleAreaRow K α =
        -h1 ^ 2 * Real.sin (e1 t) ^ 2 * Real.sin (t2 - t0) /
          (Real.sin (t1 + e1 t - t0) * Real.sin (t2 - (t1 + e1 t))) := by
      change doubleAreaRow K α1 - doubleAreaRow K α =
        -h1 ^ 2 * Real.sin (t1 + e1 t - t1) ^ 2 * Real.sin (t2 - t0) /
          (Real.sin (t1 + e1 t - t0) * Real.sin (t2 - (t1 + e1 t))) at hΔ1
      rwa [he1s] at hΔ1
    have hΔ2' : doubleAreaRow K α2 - doubleAreaRow K α1 =
        Real.sin (e2 t) *
          ((h2 - h1 * Real.sin (e1 t) / Real.sin (t2 - (t1 + e1 t))) ^ 2 *
              Real.sin (t2 - (t1 + e1 t)) / Real.sin (t2 + e2 t - (t1 + e1 t)) -
            h2 ^ 2 * Real.sin (t3 - t2) / Real.sin (t3 - (t2 + e2 t))) := by
      rwa [he2s] at hΔ2
    have hd1 : Real.sin (t1 + e1 t - t0) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1_a) h1_c)
    have hd3 : Real.sin (t2 + e2 t - (t1 + e1 t)) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by rw [← hα1_m]; exact sub_pos.mpr h2_a) (by rw [← hα1_m]; exact h2_c))
    have hd4 : Real.sin (t3 - (t2 + e2 t)) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by rw [← hα1_p]; exact sub_pos.mpr h2_b) (by rw [← hα1_p]; exact h2_d))
    rw [hadd, hΔ1', hΔ2']
    exact rl_pivot_two_alg t0 t1 t2 t3 h1 h2 (e1 t) (e2 t) t hd1 hs_21e hd3 hd4 (ne_of_gt ht_pos)
  have hneg : doubleAreaRow K α2 - doubleAreaRow K α < 0 := by
    rw [htot]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hgt_neg
  linarith only [hneg, hα.1, hOpt α2]

lemma not_adjacent_pivotUp {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : IsOptRow K α) (i : ℤ) :
    ¬(CanPivotUp K α i ∧ CanPivotUp K α (i + 1)) := by
  rintro ⟨⟨c1, h1a, h1b, hm1⟩, ⟨c2, h2a, h2b, hm2⟩⟩
  exact not_adjacent_pivot_same_dir hK hOpt hα i
    (sideLen_pos_of_isOptRow hK hArea hOpt hα i)
    (sideLen_pos_of_isOptRow hK hArea hOpt hα (i + 1))
    (sgn := 1) (Or.inl rfl)
    (by linarith only [h1a]) (by linarith only [h1b]) hm1
    (by linarith only [h2a]) (by linarith only [h2b]) hm2

lemma not_adjacent_pivotDown {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : IsOptRow K α) (i : ℤ) :
    ¬(CanPivotDown K α i ∧ CanPivotDown K α (i + 1)) := by
  rintro ⟨⟨c1, h1a, h1b, hm1⟩, ⟨c2, h2a, h2b, hm2⟩⟩
  exact not_adjacent_pivot_same_dir hK hOpt hα i
    (sideLen_pos_of_isOptRow hK hArea hOpt hα i)
    (sideLen_pos_of_isOptRow hK hArea hOpt hα (i + 1))
    (sgn := -1) (Or.inr rfl)
    (by linarith only [h1b]) (by linarith only [h1a]) hm1
    (by linarith only [h2b]) (by linarith only [h2a]) hm2

/-- Impossibility of a single-angle change across a gap (p. 8):
    `u * v * [T_-, T_+] = [P - p, Z - z] = 2 * [z - p, (P + Z)/2 - p] ≥ 0`. -/
lemma gap_not_single_change {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α β : PreRow} (hgap : IsRowGap K α β) (i : ℤ)
    (hlt : α.θ i < β.θ i)
    (hfix : ∀ j : ℤ, (j - i) % 4 ≠ 0 → α.θ j = β.θ j)
    (hdet_neg : det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) < 0) : False := by
  have hu_eq : α.θ (i - 1) = β.θ (i - 1) := hfix (i - 1) (by omega)
  have hv_eq : α.θ (i + 1) = β.θ (i + 1) := hfix (i + 1) (by omega)
  have hb_gt_u : α.θ (i - 1) < β.θ i := by rw [hu_eq]; linarith only [β.prev_step_pos i]
  have hb_lt_v : β.θ i < α.θ (i + 1) := by rw [hv_eq]; linarith only [β.step_pos i]
  have hb_u_pi : β.θ i - α.θ (i - 1) < Real.pi := by rw [hu_eq]; exact β.prev_step_lt_pi i
  have hv_b_pi : α.θ (i + 1) - β.θ i < Real.pi := by rw [hv_eq]; exact β.step_lt_pi i
  have hβ_eq : β = replaceAngle α i (β.θ i) hb_gt_u hb_lt_v hb_u_pi hv_b_pi := by
    apply PreRow.ext; intro j
    by_cases hm : (j - i) % 4 = 0
    · change β.θ j = if (j - i) % 4 = 0 then β.θ i + (((j - i) / 4 : ℤ) : ℝ) * (2 * Real.pi) else α.θ j
      simp only [hm, ↓reduceIte]
      have hj : j = i + 4 * ((j - i) / 4) := by omega
      conv_lhs => rw [hj]
      exact β.periodic_mul i ((j - i) / 4)
    · rw [replaceAngle_ne_mod4 _ _ _ _ _ _ _ _ hm]; exact (hfix j hm).symm
  set p := interPt K (α.θ (i - 1)) (α.θ i)
  set z := interPt K (α.θ i) (α.θ (i + 1))
  set P := interPt K (α.θ (i - 1)) (β.θ i)
  set Z := interPt K (β.θ i) (α.θ (i + 1))
  have hΔ := doubleAreaRow_replaceAngle_sub K α i (β.θ i) hb_gt_u hb_lt_v hb_u_pi hv_b_pi
  dsimp only at hΔ
  rw [← hβ_eq, hgap.1.1, hgap.2.1.1, sub_self] at hΔ
  set u := dot2 (tanVec (α.θ (i - 1))) (P - p)
  set v := dot2 (tanVec (α.θ (i + 1))) (Z - z)
  have hPp : P - p = u • tanVec (α.θ (i - 1)) :=
    rl_sub_eq_tanVec_smul
      ((dot2_unitVec_interPt_left K (α.prev_step_sin_ne_zero i)).trans
        (dot2_unitVec_interPt_left K (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hb_gt_u) hb_u_pi))).symm)
  have hZz : Z - z = v • tanVec (α.θ (i + 1)) :=
    rl_sub_eq_tanVec_smul
      ((dot2_unitVec_interPt_right K (α.step_sin_ne_zero i)).trans
        (dot2_unitVec_interPt_right K (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hb_lt_v) hv_b_pi))).symm)
  have hu_nn : 0 ≤ u := by
    simp only [u, dot2_sub_right]
    have ha : α.θ i = α.θ (i - 1) + (α.θ i - α.θ (i - 1)) := by ring
    have hb : β.θ i = α.θ (i - 1) + (β.θ i - α.θ (i - 1)) := by ring
    have hm := interPt_tan_mono_pos hK (α.θ (i - 1)) (α.prev_step_pos i)
      (by linarith only [hlt]) hb_u_pi
    rw [← ha, ← hb] at hm; linarith only [hm]
  have hv_nn : 0 ≤ v := by
    simp only [v, dot2_sub_right]
    have ha : α.θ i = α.θ (i + 1) + (α.θ i - α.θ (i + 1)) := by ring
    have hb : β.θ i = α.θ (i + 1) + (β.θ i - α.θ (i + 1)) := by ring
    have hm := interPt_tan_mono_neg hK (α.θ (i + 1))
      (δ₁ := α.θ i - α.θ (i + 1)) (δ₂ := β.θ i - α.θ (i + 1))
      (by linarith only [α.step_lt_pi i]) (by linarith only [hlt]) (by linarith only [hb_lt_v])
    rw [← ha, ← hb, interPt_symm K (α.θ i) (α.θ (i + 1)), interPt_symm K (β.θ i) (α.θ (i + 1))] at hm
    linarith only [hm]
  set M := (1 / 2 : ℝ) • (P + Z)
  have hM_eq : M = midPt K β i := by unfold M midPt P Z; rw [hu_eq, hv_eq]
  have hL_pos : 0 < sideLen K α i := sideLen_pos_of_isOptRow hK hArea hOpt hgap.1 i
  have hzp : z - p = sideLen K α i • tanVec (α.θ i) := by
    have hsub := rowVert_sub_prev_eq_sideLen_smul K α i
    unfold rowVert at hsub
    have heq : i - 1 + 1 = i := by ring
    rwa [heq] at hsub
  have hrhs_eq : 2 * det2 (z - p) (M - p) =
      2 * sideLen K α i * (suppFun K (unitVec (α.θ i)) - dot2 (unitVec (α.θ i)) M) := by
    rw [hzp, det2_smul_left, rl_det2_tanVec_left, dot2_sub_right,
      dot2_unitVec_interPt_right K (α.prev_step_sin_ne_zero i)]; ring
  have hmargin_nn : 0 ≤ suppFun K (unitVec (α.θ i)) - dot2 (unitVec (α.θ i)) M :=
    sub_nonneg.mpr (rl_dot2_le_suppFun hK _ (hM_eq ▸ hgap.2.1.2 i))
  have hlhs_eq : det2 (P - p) (Z - z) =
      u * v * det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) := by
    rw [hPp, hZz, det2_smul_left, det2_smul_right]; ring
  have hprod_eq : u * v * det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) =
      2 * sideLen K α i * (suppFun K (unitVec (α.θ i)) - dot2 (unitVec (α.θ i)) M) := by
    linarith only [hΔ, hlhs_eq, hrhs_eq]
  have hle0 : u * v * det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu_nn hv_nn) (le_of_lt hdet_neg)
  have hge0 : 0 ≤ 2 * sideLen K α i * (suppFun K (unitVec (α.θ i)) - dot2 (unitVec (α.θ i)) M) :=
    mul_nonneg (mul_nonneg zero_le_two (le_of_lt hL_pos)) hmargin_nn
  have huv0 : u * v = 0 := by
    have : u * v * det2 (tanVec (α.θ (i - 1))) (tanVec (α.θ (i + 1))) = 0 := by
      linarith only [hprod_eq, hle0, hge0]
    exact (mul_eq_zero.mp this).resolve_right (ne_of_lt hdet_neg)
  have hMa : M ∈ suppLine K (α.θ i) := by
    have h0 : 2 * sideLen K α i * (suppFun K (unitVec (α.θ i)) - dot2 (unitVec (α.θ i)) M) = 0 := by
      linarith only [hprod_eq, hle0, hge0]
    have h2L : 2 * sideLen K α i ≠ 0 := ne_of_gt (mul_pos two_pos hL_pos)
    have hsub0 := (mul_eq_zero.mp h0).resolve_left h2L
    change dot2 (unitVec (α.θ i)) M = suppFun K (unitVec (α.θ i))
    linarith only [hsub0]
  have hMb : M ∈ suppLine K (β.θ i) := hM_eq ▸ midPt_mem_suppLine K β i
  have hsin_ab : Real.sin (β.θ i - α.θ i) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (hgap.2.2.2.1 i))
  have hM_inter : M = interPt K (α.θ i) (β.θ i) :=
    eq_interPt_of_mem_suppLine K hsin_ab hMa hMb
  have hPZ_eq : P = Z := by
    rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · have hPeqp : P = p := by rw [hu0, zero_smul, sub_eq_zero] at hPp; exact hPp
      have hPa : P ∈ suppLine K (α.θ i) :=
        hPeqp ▸ interPt_mem_suppLine_right K (α.prev_step_sin_ne_zero i)
      have hPb : P ∈ suppLine K (β.θ i) :=
        interPt_mem_suppLine_right K (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hb_gt_u) hb_u_pi))
      have hPM : P = M := (eq_interPt_of_mem_suppLine K hsin_ab hPa hPb).trans hM_inter.symm
      ext
      · have := congrArg Prod.fst hPM; simp only [M, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this; linarith only [this]
      · have := congrArg Prod.snd hPM; simp only [M, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this; linarith only [this]
    · have hZeqz : Z = z := by rw [hv0, zero_smul, sub_eq_zero] at hZz; exact hZz
      have hZa : Z ∈ suppLine K (α.θ i) :=
        hZeqz ▸ interPt_mem_suppLine_left K (α.step_sin_ne_zero i)
      have hZb : Z ∈ suppLine K (β.θ i) :=
        interPt_mem_suppLine_left K (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hb_lt_v) hv_b_pi))
      have hZM : Z = M := (eq_interPt_of_mem_suppLine K hsin_ab hZa hZb).trans hM_inter.symm
      ext
      · have := congrArg Prod.fst hZM; simp only [M, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this; linarith only [this]
      · have := congrArg Prod.snd hZM; simp only [M, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this; linarith only [this]
  have hβ_len : 0 < sideLen K β i := sideLen_pos_of_isOptRow hK hArea hOpt hgap.2.1 i
  rw [sideLen_eq, ← hu_eq, ← hv_eq] at hβ_len
  change 0 < dot2 (tanVec (β.θ i)) Z - dot2 (tanVec (β.θ i)) P at hβ_len
  rw [hPZ_eq, sub_self] at hβ_len
  exact lt_irrefl 0 hβ_len

private lemma rl_fin4_pair_cases (i j : Fin 4) :
    i = j ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma rl_fin4_add_two_val (k : Fin 4) :
    ((k + 2 : Fin 4) : ℤ) = ((k : ℤ) + 2) % 4 := by
  fin_cases k <;> decide

private lemma rl_det2_tanVec_add_two_fin4 (r : PreRow) (k : Fin 4) :
    det2 (tanVec (r.θ (((k + 2 : Fin 4) : ℤ) - 1))) (tanVec (r.θ (((k + 2 : Fin 4) : ℤ) + 1))) =
      det2 (tanVec (r.θ ((k : ℤ) + 1))) (tanVec (r.θ ((k : ℤ) + 3))) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ =>
    have h1 : r.θ ((2 : ℤ) + 1) = r.θ (-1) + 2 * Real.pi := by
      have heq : (2 : ℤ) + 1 = (-1) + 4 := by norm_num
      rw [heq, r.periodic]
    have h2 : r.θ ((2 : ℤ) + 3) = r.θ 1 + 2 * Real.pi := by
      have heq : (2 : ℤ) + 3 = 1 + 4 := by norm_num
      rw [heq, r.periodic]
    change det2 (tanVec (r.θ ((0 : ℤ) - 1))) (tanVec (r.θ ((0 : ℤ) + 1))) =
      det2 (tanVec (r.θ ((2 : ℤ) + 1))) (tanVec (r.θ ((2 : ℤ) + 3)))
    rw [h1, h2, rl_tanVec_add_two_pi, rl_tanVec_add_two_pi]
    norm_num
  | ⟨3, _⟩ =>
    have h1 : r.θ ((3 : ℤ) + 1) = r.θ 0 + 2 * Real.pi := by
      have heq : (3 : ℤ) + 1 = 0 + 4 := by norm_num
      rw [heq, r.periodic]
    have h2 : r.θ ((3 : ℤ) + 3) = r.θ 2 + 2 * Real.pi := by
      have heq : (3 : ℤ) + 3 = 2 + 4 := by norm_num
      rw [heq, r.periodic]
    change det2 (tanVec (r.θ ((1 : ℤ) - 1))) (tanVec (r.θ ((1 : ℤ) + 1))) =
      det2 (tanVec (r.θ ((3 : ℤ) + 1))) (tanVec (r.θ ((3 : ℤ) + 3)))
    rw [h1, h2, rl_tanVec_add_two_pi, rl_tanVec_add_two_pi]
    norm_num

private lemma rl_det2_tanVec_opposite_fin4 (r : PreRow) (k : Fin 4) :
    det2 (tanVec (r.θ (((k + 2 : Fin 4) : ℤ) - 1))) (tanVec (r.θ (((k + 2 : Fin 4) : ℤ) + 1))) =
      -det2 (tanVec (r.θ ((k : ℤ) - 1))) (tanVec (r.θ ((k : ℤ) + 1))) := by
  rw [rl_det2_tanVec_add_two_fin4, det2_tanVec_opposite]

/-- Lemma 3.6 (pp. 7–8): across any gap `α < β`, exactly two adjacent normal angles (mod 4) change;
    at one only `α` admits an upward pivot, and at the other only `β` admits a downward pivot. -/
theorem lemma3_6_gap_anatomy {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    (hExt : ∀ z ∈ K.extremePoints ℝ, ∃ (γ : PreRow) (j : ℤ), IsOptRow K γ ∧ midPt K γ j = z)
    {α β : PreRow} (hgap : IsRowGap K α β) :
    ∃ i_α i_β : Fin 4,
      (i_β = i_α + 1 ∨ i_α = i_β + 1) ∧
      (∀ j : Fin 4, α.θ (j : ℤ) < β.θ (j : ℤ) ↔ j = i_α ∨ j = i_β) ∧
      (∀ j : Fin 4, j ≠ i_α → j ≠ i_β → α.θ (j : ℤ) = β.θ (j : ℤ)) ∧
      CanPivotUp K α (i_α : ℤ) ∧ ¬CanPivotDown K β (i_α : ℤ) ∧
      det2 (tanVec (α.θ ((i_α : ℤ) - 1))) (tanVec (α.θ ((i_α : ℤ) + 1))) < 0 ∧
      midPt K α (i_α : ℤ) ∈ suppLine K (β.θ (i_α : ℤ)) ∧
      midPt K α (i_α : ℤ) ≠ midPt K β (i_α : ℤ) ∧
      CanPivotDown K β (i_β : ℤ) ∧ ¬CanPivotUp K α (i_β : ℤ) ∧
      det2 (tanVec (β.θ ((i_β : ℤ) - 1))) (tanVec (β.θ ((i_β : ℤ) + 1))) < 0 ∧
      midPt K β (i_β : ℤ) ∈ suppLine K (α.θ (i_β : ℤ)) ∧
      midPt K α (i_β : ℤ) ≠ midPt K β (i_β : ℤ) := by
  -- Helper: periodicity of CanPivotUp / CanPivotDown by 4
  have hup_per : ∀ (r : PreRow) (i : ℤ), CanPivotUp K r (i + 4) ↔ CanPivotUp K r i := fun r i => by
    constructor <;> rintro ⟨c, h1, h2, hm⟩
    · refine ⟨c - 2 * Real.pi, by linarith only [h1, r.periodic i], by linarith only [h2, r.periodic i], ?_⟩
      rw [← midPt_add_four K r i]
      change dot2 (unitVec (c - 2 * Real.pi)) _ = suppFun K (unitVec (c - 2 * Real.pi))
      have hsub : c - 2 * Real.pi = c + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hsub, rl_unitVec_add_int_mul_two_pi]; exact hm
    · refine ⟨c + 2 * Real.pi, by linarith only [h1, r.periodic i], by linarith only [h2, r.periodic i], ?_⟩
      rw [midPt_add_four K r i]
      change dot2 (unitVec (c + 2 * Real.pi)) _ = suppFun K (unitVec (c + 2 * Real.pi))
      rw [rl_unitVec_add_two_pi]; exact hm
  have hdn_per : ∀ (r : PreRow) (i : ℤ), CanPivotDown K r (i + 4) ↔ CanPivotDown K r i := fun r i => by
    constructor <;> rintro ⟨c, h1, h2, hm⟩
    · refine ⟨c - 2 * Real.pi, by linarith only [h1, r.periodic i], by linarith only [h2, r.periodic i], ?_⟩
      rw [← midPt_add_four K r i]
      change dot2 (unitVec (c - 2 * Real.pi)) _ = suppFun K (unitVec (c - 2 * Real.pi))
      have hsub : c - 2 * Real.pi = c + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hsub, rl_unitVec_add_int_mul_two_pi]; exact hm
    · refine ⟨c + 2 * Real.pi, by linarith only [h1, r.periodic i], by linarith only [h2, r.periodic i], ?_⟩
      rw [midPt_add_four K r i]
      change dot2 (unitVec (c + 2 * Real.pi)) _ = suppFun K (unitVec (c + 2 * Real.pi))
      rw [rl_unitVec_add_two_pi]; exact hm
  -- At every changed position, at least one pivot towards the gap exists
  have hchanged_piv : ∀ j : Fin 4, α.θ (j : ℤ) < β.θ (j : ℤ) →
      CanPivotUp K α (j : ℤ) ∨ CanPivotDown K β (j : ℤ) := by
    intro j hj
    obtain ⟨c, ⟨hca, hcb⟩, hma, hmb⟩ := lemma3_5_common_support hK hOpt hExt hgap (j : ℤ)
    by_cases heq : c = α.θ (j : ℤ)
    · right; exact ⟨c, by linarith only [hgap.2.2.2.1 (j : ℤ), hca], by linarith only [heq, hj], hmb⟩
    · left; exact ⟨c, lt_of_le_of_ne hca (Ne.symm heq), by linarith only [hgap.2.2.2.1 (j : ℤ), hcb], hma⟩
  -- At most one changed position in `Fin 4` admits `CanPivotUp K α`
  have hup_uniq : ∀ i j : Fin 4, α.θ (i : ℤ) < β.θ (i : ℤ) → α.θ (j : ℤ) < β.θ (j : ℤ) →
      CanPivotUp K α (i : ℤ) → CanPivotUp K α (j : ℤ) → i = j := by
    intro i j hi hj hpi hpj
    have hnot_adj : ∀ k : Fin 4, ¬(CanPivotUp K α (k : ℤ) ∧ CanPivotUp K α (((k + 1 : Fin 4) : ℤ))) := by
      intro k ⟨h1, h2⟩
      match k with
      | ⟨0, _⟩ => exact not_adjacent_pivotUp hK hArea hOpt hgap.1 0 ⟨h1, h2⟩
      | ⟨1, _⟩ => exact not_adjacent_pivotUp hK hArea hOpt hgap.1 1 ⟨h1, h2⟩
      | ⟨2, _⟩ => exact not_adjacent_pivotUp hK hArea hOpt hgap.1 2 ⟨h1, h2⟩
      | ⟨3, _⟩ => exact not_adjacent_pivotUp hK hArea hOpt hgap.1 3 ⟨h1, (hup_per α 0).mpr h2⟩
    rcases rl_fin4_pair_cases i j with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd ⟨hpi, hpj⟩ (hnot_adj i)
    · exact absurd ⟨hpj, hpi⟩ (hnot_adj j)
    · exfalso
      have hd1 := pivot_det_neg_of_gap_up hK hArea hOpt hgap hi hpi
      have hd2 := pivot_det_neg_of_gap_up hK hArea hOpt hgap hj hpj
      have hopp := rl_det2_tanVec_opposite_fin4 α i
      linarith only [hd1, hd2, hopp]
  -- At most one changed position in `Fin 4` admits `CanPivotDown K β`
  have hdn_uniq : ∀ i j : Fin 4, α.θ (i : ℤ) < β.θ (i : ℤ) → α.θ (j : ℤ) < β.θ (j : ℤ) →
      CanPivotDown K β (i : ℤ) → CanPivotDown K β (j : ℤ) → i = j := by
    intro i j hi hj hpi hpj
    have hnot_adj : ∀ k : Fin 4, ¬(CanPivotDown K β (k : ℤ) ∧ CanPivotDown K β (((k + 1 : Fin 4) : ℤ))) := by
      intro k ⟨h1, h2⟩
      match k with
      | ⟨0, _⟩ => exact not_adjacent_pivotDown hK hArea hOpt hgap.2.1 0 ⟨h1, h2⟩
      | ⟨1, _⟩ => exact not_adjacent_pivotDown hK hArea hOpt hgap.2.1 1 ⟨h1, h2⟩
      | ⟨2, _⟩ => exact not_adjacent_pivotDown hK hArea hOpt hgap.2.1 2 ⟨h1, h2⟩
      | ⟨3, _⟩ => exact not_adjacent_pivotDown hK hArea hOpt hgap.2.1 3 ⟨h1, (hdn_per β 0).mpr h2⟩
    rcases rl_fin4_pair_cases i j with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd ⟨hpi, hpj⟩ (hnot_adj i)
    · exact absurd ⟨hpj, hpi⟩ (hnot_adj j)
    · exfalso
      have hd1 := pivot_det_neg_of_gap_down hK hArea hOpt hgap hi hpi
      have hd2 := pivot_det_neg_of_gap_down hK hArea hOpt hgap hj hpj
      have hopp := rl_det2_tanVec_opposite_fin4 β i
      linarith only [hd1, hd2, hopp]
  -- No single changed position is possible
  have hnot_single : ∀ i₀ : Fin 4, α.θ (i₀ : ℤ) < β.θ (i₀ : ℤ) →
      (∀ j : Fin 4, j ≠ i₀ → α.θ (j : ℤ) = β.θ (j : ℤ)) → False := by
    intro i₀ hi₀ hother
    have hfix : ∀ k : ℤ, (k - (i₀ : ℤ)) % 4 ≠ 0 → α.θ k = β.θ k := by
      intro k hk
      set r : ℤ := k % 4; set q : ℤ := k / 4
      have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
      have hr4 : r < 4 := Int.emod_lt_of_pos k (by norm_num)
      let j : Fin 4 := ⟨r.toNat, by omega⟩
      have hj : (j : ℤ) = r := by simp [j]; omega
      have hne : j ≠ i₀ := by intro heq; subst heq; omega
      have hk_eq : k = (j : ℤ) + 4 * q := by rw [hj]; exact (Int.emod_add_mul_ediv k 4).symm
      rw [hk_eq, α.periodic_mul, β.periodic_mul, hother j hne]
    have hdet_neg : det2 (tanVec (α.θ ((i₀ : ℤ) - 1))) (tanVec (α.θ ((i₀ : ℤ) + 1))) < 0 := by
      rcases hchanged_piv i₀ hi₀ with hup | hdn
      · exact pivot_det_neg_of_gap_up hK hArea hOpt hgap hi₀ hup
      · have h1 := pivot_det_neg_of_gap_down hK hArea hOpt hgap hi₀ hdn
        rw [hfix ((i₀ : ℤ) - 1) (by omega), hfix ((i₀ : ℤ) + 1) (by omega)]; exact h1
    exact gap_not_single_change hK hArea hOpt hgap (i₀ : ℤ) hi₀ hfix hdet_neg
  -- Extract the two distinct changed positions `i_α` (upward pivot) and `i_β` (downward pivot)
  obtain ⟨k0, hk0⟩ := (PreRow.lt_iff_fin4.mp hgap.2.2.1).2
  have hex_two : ∃ i_α i_β : Fin 4, i_α ≠ i_β ∧
      α.θ (i_α : ℤ) < β.θ (i_α : ℤ) ∧ α.θ (i_β : ℤ) < β.θ (i_β : ℤ) ∧
      CanPivotUp K α (i_α : ℤ) ∧ CanPivotDown K β (i_β : ℤ) := by
    have hex_other : ∃ k1 : Fin 4, k1 ≠ k0 ∧ α.θ (k1 : ℤ) < β.θ (k1 : ℤ) := by
      by_contra h; push Not at h
      exact hnot_single k0 hk0 (fun j hj => le_antisymm ((le_of_lt hgap.2.2.1) (j : ℤ)) (h j hj))
    obtain ⟨k1, hk1_ne, hk1⟩ := hex_other
    rcases hchanged_piv k0 hk0 with h0u | h0d
    · rcases hchanged_piv k1 hk1 with h1u | h1d
      · exact absurd (hup_uniq k0 k1 hk0 hk1 h0u h1u) hk1_ne.symm
      · exact ⟨k0, k1, hk1_ne.symm, hk0, hk1, h0u, h1d⟩
    · rcases hchanged_piv k1 hk1 with h1u | h1d
      · exact ⟨k1, k0, hk1_ne, hk1, hk0, h1u, h0d⟩
      · exact absurd (hdn_uniq k0 k1 hk0 hk1 h0d h1d) hk1_ne.symm
  obtain ⟨i_α, i_β, hne_αβ, hlt_α, hlt_β, hup_α, hdn_β⟩ := hex_two
  have hiff : ∀ j : Fin 4, α.θ (j : ℤ) < β.θ (j : ℤ) ↔ j = i_α ∨ j = i_β := by
    intro j; constructor
    · intro hj
      rcases hchanged_piv j hj with hu | hd
      · exact Or.inl (hup_uniq j i_α hj hlt_α hu hup_α)
      · exact Or.inr (hdn_uniq j i_β hj hlt_β hd hdn_β)
    · rintro (rfl | rfl)
      · exact hlt_α
      · exact hlt_β
  have heq_other : ∀ j : Fin 4, j ≠ i_α → j ≠ i_β → α.θ (j : ℤ) = β.θ (j : ℤ) := by
    intro j h1 h2
    apply le_antisymm ((le_of_lt hgap.2.2.1) (j : ℤ))
    by_contra h; push Not at h
    rcases (hiff j).mp h with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  -- Rule out opposite positions `i_β = i_α + 2`
  have hadj : i_β = i_α + 1 ∨ i_α = i_β + 1 := by
    rcases rl_fin4_pair_cases i_α i_β with h | h | h | hopp
    · exact absurd h hne_αβ
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hfix_z : ∀ k : ℤ, (k - (i_α : ℤ)) % 4 = 1 ∨ (k - (i_α : ℤ)) % 4 = 3 → α.θ k = β.θ k := by
        intro k hk
        set r : ℤ := k % 4; set q : ℤ := k / 4
        have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
        have hr4 : r < 4 := Int.emod_lt_of_pos k (by norm_num)
        let j : Fin 4 := ⟨r.toNat, by omega⟩
        have hj : (j : ℤ) = r := by simp [j]; omega
        have hne1 : j ≠ i_α := by
          intro heq
          have hjα : (j : ℤ) = (i_α : ℤ) := congrArg (fun x : Fin 4 => (x : ℤ)) heq
          omega
        have hne2 : j ≠ i_β := by
          intro heq
          have hjβ : (j : ℤ) = ((i_α + 2 : Fin 4) : ℤ) := by rw [heq, hopp]
          have hval := rl_fin4_add_two_val i_α
          omega
        have hk_eq : k = (j : ℤ) + 4 * q := by rw [hj]; exact (Int.emod_add_mul_ediv k 4).symm
        rw [hk_eq, α.periodic_mul, β.periodic_mul, heq_other j hne1 hne2]
      have hd1 := pivot_det_neg_of_gap_up hK hArea hOpt hgap hlt_α hup_α
      have hd2 := pivot_det_neg_of_gap_down hK hArea hOpt hgap hlt_β hdn_β
      have hopp_det := det2_tanVec_opposite α (i_α : ℤ)
      have hm1 : α.θ ((i_α : ℤ) + 1) = β.θ ((i_α : ℤ) + 1) := hfix_z _ (Or.inl (by omega))
      have hm3 : α.θ ((i_α : ℤ) + 3) = β.θ ((i_α : ℤ) + 3) := hfix_z _ (Or.inr (by omega))
      rw [hm1] at hd1
      rw [hm1, hm3] at hopp_det
      have hβ_det_eq : det2 (tanVec (β.θ ((i_β : ℤ) - 1))) (tanVec (β.θ ((i_β : ℤ) + 1))) =
          det2 (tanVec (β.θ ((i_α : ℤ) + 1))) (tanVec (β.θ ((i_α : ℤ) + 3))) := by
        rw [hopp]; exact rl_det2_tanVec_add_two_fin4 β i_α
      linarith only [hd1, hd2, hopp_det, hβ_det_eq]
  have hnot_dn_α : ¬CanPivotDown K β (i_α : ℤ) :=
    fun h => hne_αβ (hdn_uniq i_α i_β hlt_α hlt_β h hdn_β)
  have hnot_up_β : ¬CanPivotUp K α (i_β : ℤ) :=
    fun h => hne_αβ.symm (hup_uniq i_β i_α hlt_β hlt_α h hup_α)
  have hdet_α := pivot_det_neg_of_gap_up hK hArea hOpt hgap hlt_α hup_α
  have hdet_β := pivot_det_neg_of_gap_down hK hArea hOpt hgap hlt_β hdn_β
  have hmid_α_line : midPt K α (i_α : ℤ) ∈ suppLine K (β.θ (i_α : ℤ)) := by
    obtain ⟨c, ⟨hca, hcb⟩, hma, hmb⟩ := lemma3_5_common_support hK hOpt hExt hgap (i_α : ℤ)
    have hceq : c = β.θ (i_α : ℤ) := by
      by_contra hne
      exact hnot_dn_α ⟨c, by linarith only [hgap.2.2.2.1 (i_α : ℤ), hca],
        lt_of_le_of_ne hcb hne, hmb⟩
    exact hceq ▸ hma
  have hmid_β_line : midPt K β (i_β : ℤ) ∈ suppLine K (α.θ (i_β : ℤ)) := by
    obtain ⟨c, ⟨hca, hcb⟩, hma, hmb⟩ := lemma3_5_common_support hK hOpt hExt hgap (i_β : ℤ)
    have hceq : c = α.θ (i_β : ℤ) := by
      by_contra hne
      exact hnot_up_β ⟨c, lt_of_le_of_ne hca (Ne.symm hne),
        by linarith only [hgap.2.2.2.1 (i_β : ℤ), hcb], hma⟩
    exact hceq ▸ hmb
  have hmid_α_ne : midPt K α (i_α : ℤ) ≠ midPt K β (i_α : ℤ) := by
    intro heq
    exact hnot_dn_α ⟨α.θ (i_α : ℤ), by linarith only [hgap.2.2.2.1 (i_α : ℤ)], hlt_α,
      heq ▸ midPt_mem_suppLine K α (i_α : ℤ)⟩
  have hmid_β_ne : midPt K α (i_β : ℤ) ≠ midPt K β (i_β : ℤ) := by
    intro heq
    exact hnot_up_β ⟨β.θ (i_β : ℤ), hlt_β, by linarith only [hgap.2.2.2.1 (i_β : ℤ)],
      heq.symm ▸ midPt_mem_suppLine K β (i_β : ℤ)⟩
  exact ⟨i_α, i_β, hadj, hiff, heq_other, hup_α, hnot_dn_α, hdet_α, hmid_α_line, hmid_α_ne,
    hdn_β, hnot_up_β, hdet_β, hmid_β_line, hmid_β_ne⟩

end KuperbergArea
