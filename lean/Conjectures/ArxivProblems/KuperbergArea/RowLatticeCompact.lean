import Conjectures.ArxivProblems.KuperbergArea.RowLatticeBase

namespace KuperbergArea

/-- Key strict crossing inequality of Lemma 3.4 (p. 6):
    `sin (e - a) * (F(a,e) + F(b,d) - F(a,d) - F(b,e)) = A * x + B * y > 0`. -/
lemma cornerF_crossing_pos {K : Set Pt} (hK : Body K) (P : ℝ → Pt)
    (hP_mem : ∀ c : ℝ, P c ∈ suppLine K c)
    {a b d e : ℝ} (hab : a < b) (hbd : b < d) (hde : d < e) (hea : e < a + Real.pi)
    {Mb Md : Pt} (hMbK : Mb ∈ K) (hMbb : Mb ∈ suppLine K b)
    (hMb_le : dot2 (tanVec b) Mb ≤ dot2 (tanVec b) (interPt K b d))
    (hMdK : Md ∈ K) (hMdd : Md ∈ suppLine K d)
    (hMd_ge : dot2 (tanVec d) (interPt K b d) ≤ dot2 (tanVec d) Md)
    (hstrict : dot2 (tanVec b) Mb < dot2 (tanVec b) (interPt K b d) ∨
      dot2 (tanVec d) (interPt K b d) < dot2 (tanVec d) Md) :
    0 < cornerF K P a e + cornerF K P b d - cornerF K P a d - cornerF K P b e := by
  set Zad := interPt K a d
  set Zae := interPt K a e
  set Zbe := interPt K b e
  set Zbd := interPt K b d
  have hsin_ea : 0 < Real.sin (e - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_da : 0 < Real.sin (d - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_eb : 0 < Real.sin (e - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_db : 0 < Real.sin (d - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ed : 0 < Real.sin (e - d) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Express LHS as signed double area of circuit `Zad, Zae, Zbe, Zbd`
  have hcircuit :
      cornerF K P a e + cornerF K P b d - cornerF K P a d - cornerF K P b e =
        det2 Zad Zae + det2 Zae Zbe + det2 Zbe Zbd + det2 Zbd Zad := by
    unfold cornerF
    have hca : det2 Zad (P a) + det2 (P a) Zae = det2 Zad Zae :=
      collinear_det2_add
        ((dot2_unitVec_interPt_left K (ne_of_gt hsin_da)).trans (hP_mem a).symm)
        ((dot2_unitVec_interPt_left K (ne_of_gt hsin_da)).trans
          (dot2_unitVec_interPt_left K (ne_of_gt hsin_ea)).symm)
    have hce : det2 Zae (P e) + det2 (P e) Zbe = det2 Zae Zbe :=
      collinear_det2_add
        ((dot2_unitVec_interPt_right K (ne_of_gt hsin_ea)).trans (hP_mem e).symm)
        ((dot2_unitVec_interPt_right K (ne_of_gt hsin_ea)).trans
          (dot2_unitVec_interPt_right K (ne_of_gt hsin_eb)).symm)
    have hcb : det2 Zbe (P b) + det2 (P b) Zbd = det2 Zbe Zbd :=
      collinear_det2_add
        ((dot2_unitVec_interPt_left K (ne_of_gt hsin_eb)).trans (hP_mem b).symm)
        ((dot2_unitVec_interPt_left K (ne_of_gt hsin_eb)).trans
          (dot2_unitVec_interPt_left K (ne_of_gt hsin_db)).symm)
    have hcd : det2 Zbd (P d) + det2 (P d) Zad = det2 Zbd Zad :=
      collinear_det2_add
        ((dot2_unitVec_interPt_right K (ne_of_gt hsin_db)).trans (hP_mem d).symm)
        ((dot2_unitVec_interPt_right K (ne_of_gt hsin_db)).trans
          (dot2_unitVec_interPt_right K (ne_of_gt hsin_da)).symm)
    have ha1 : det2 (P a) Zad = -det2 Zad (P a) := det2_antisymm _ _
    have he1 : det2 Zbe (P e) = -det2 (P e) Zbe := det2_antisymm _ _
    have hb1 : det2 (P b) Zbe = -det2 Zbe (P b) := det2_antisymm _ _
    have hd1 : det2 Zad (P d) = -det2 (P d) Zad := det2_antisymm _ _
    linarith
  -- Affine coordinates `Φ(X) = (h_a - n_a · X, h_e - n_e · X)`
  let Φ : Pt → Pt := fun X =>
    (suppFun K (unitVec a) - dot2 (unitVec a) X, suppFun K (unitVec e) - dot2 (unitVec e) X)
  have hΦ_det : ∀ Q₀ Q₁ Q₂ Q₃ : Pt,
      det2 (Φ Q₀) (Φ Q₁) + det2 (Φ Q₁) (Φ Q₂) + det2 (Φ Q₂) (Φ Q₃) + det2 (Φ Q₃) (Φ Q₀) =
        Real.sin (e - a) * (det2 Q₀ Q₁ + det2 Q₁ Q₂ + det2 Q₂ Q₃ + det2 Q₃ Q₀) := by
    intro Q₀ Q₁ Q₂ Q₃
    simp only [Φ, det2, dot2, unitVec]
    rw [Real.sin_sub]
    ring
  set A : ℝ := suppFun K (unitVec e) - dot2 (unitVec e) Zad
  set B : ℝ := suppFun K (unitVec a) - dot2 (unitVec a) Zbe
  set x : ℝ := suppFun K (unitVec a) - dot2 (unitVec a) Zbd
  set y : ℝ := suppFun K (unitVec e) - dot2 (unitVec e) Zbd
  have hΦ_ad : Φ Zad = (0, A) := by
    ext
    · simp only [Φ, Zad, dot2_unitVec_interPt_left K (ne_of_gt hsin_da), sub_self]
    · rfl
  have hΦ_ae : Φ Zae = (0, 0) := by
    ext
    · simp only [Φ, Zae, dot2_unitVec_interPt_left K (ne_of_gt hsin_ea), sub_self]
    · simp only [Φ, Zae, dot2_unitVec_interPt_right K (ne_of_gt hsin_ea), sub_self]
  have hΦ_be : Φ Zbe = (B, 0) := by
    ext
    · rfl
    · simp only [Φ, Zbe, dot2_unitVec_interPt_right K (ne_of_gt hsin_eb), sub_self]
  have hΦ_bd : Φ Zbd = (x, y) := rfl
  have hAxBy :
      Real.sin (e - a) * (cornerF K P a e + cornerF K P b d - cornerF K P a d - cornerF K P b e) =
        A * x + B * y := by
    rw [hcircuit, ← hΦ_det Zad Zae Zbe Zbd, hΦ_ad, hΦ_ae, hΦ_be, hΦ_bd]
    unfold det2; ring
  -- Signs of `x` and `y`
  set t : ℝ := dot2 (tanVec b) (Zbd - Mb)
  set s : ℝ := dot2 (tanVec d) (Md - Zbd)
  have ht_nonneg : 0 ≤ t := by simp only [t, dot2_sub_right]; linarith
  have hs_nonneg : 0 ≤ s := by simp only [s, dot2_sub_right]; linarith
  have hZbd_Mb : Zbd - Mb = t • tanVec b :=
    rl_sub_eq_tanVec_smul (hMbb.trans (dot2_unitVec_interPt_left K (ne_of_gt hsin_db)).symm)
  have hMd_Zbd : Md - Zbd = s • tanVec d :=
    rl_sub_eq_tanVec_smul ((dot2_unitVec_interPt_right K (ne_of_gt hsin_db)).trans hMdd.symm)
  have hx_eq : x = (suppFun K (unitVec a) - dot2 (unitVec a) Mb) + t * Real.sin (b - a) := by
    have hdot : dot2 (unitVec a) (Zbd - Mb) = -t * Real.sin (b - a) := by
      rw [hZbd_Mb, dot2_smul_right, rl_dot2_unitVec_tanVec_diff]
      ring
    rw [dot2_sub_right] at hdot
    simp only [x]; linarith
  have hy_eq : y = (suppFun K (unitVec e) - dot2 (unitVec e) Md) + s * Real.sin (e - d) := by
    have hdot : dot2 (unitVec e) (Md - Zbd) = s * Real.sin (e - d) := by
      rw [hMd_Zbd, dot2_smul_right, rl_dot2_unitVec_tanVec_diff]
      have : Real.sin (d - e) = -Real.sin (e - d) := by rw [← Real.sin_neg]; ring_nf
      rw [this]; ring
    rw [dot2_sub_right] at hdot
    simp only [y]; linarith
  have hx_nonneg : 0 ≤ x := by
    rw [hx_eq]
    have hm : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) Mb := by
      linarith [rl_dot2_le_suppFun hK (unitVec a) hMbK]
    exact add_nonneg hm (mul_nonneg ht_nonneg (le_of_lt hsin_ba))
  have hy_nonneg : 0 ≤ y := by
    rw [hy_eq]
    have hm : 0 ≤ suppFun K (unitVec e) - dot2 (unitVec e) Md := by
      linarith [rl_dot2_le_suppFun hK (unitVec e) hMdK]
    exact add_nonneg hm (mul_nonneg hs_nonneg (le_of_lt hsin_ed))
  have hxy_pos : 0 < x ∨ 0 < y := by
    rcases hstrict with htb | htd
    · left
      have ht_pos : 0 < t := by simp only [t, dot2_sub_right]; linarith
      have hm : 0 ≤ suppFun K (unitVec a) - dot2 (unitVec a) Mb := by
        linarith [rl_dot2_le_suppFun hK (unitVec a) hMbK]
      rw [hx_eq]
      exact add_pos_of_nonneg_of_pos hm (mul_pos ht_pos hsin_ba)
    · right
      have hs_pos : 0 < s := by simp only [s, dot2_sub_right]; linarith
      have hm : 0 ≤ suppFun K (unitVec e) - dot2 (unitVec e) Md := by
        linarith [rl_dot2_le_suppFun hK (unitVec e) hMdK]
      rw [hy_eq]
      exact add_pos_of_nonneg_of_pos hm (mul_pos hs_pos hsin_ed)
  -- Compute `A` and `B` via the 3-normal linear relation
  have hA_rel : Real.sin (d - a) * A = Real.sin (d - a) * y + Real.sin (e - d) * x := by
    have hlin := rl_unitVec_linComb_three a d e
    have hdot : dot2 (Real.sin (e - a) • unitVec d) (Zbd - Zad) = 0 := by
      rw [dot2_smul_left, dot2_sub_right,
        dot2_unitVec_interPt_right K (ne_of_gt hsin_db),
        dot2_unitVec_interPt_right K (ne_of_gt hsin_da), sub_self, mul_zero]
    rw [hlin, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_sub_right, dot2_sub_right,
      dot2_unitVec_interPt_left K (ne_of_gt hsin_da)] at hdot
    simp only [A, x, y] at hdot ⊢
    linarith
  have hB_rel : Real.sin (e - b) * B = Real.sin (e - b) * x + Real.sin (b - a) * y := by
    have hlin := rl_unitVec_linComb_three a b e
    have hdot : dot2 (Real.sin (e - a) • unitVec b) (Zbd - Zbe) = 0 := by
      rw [dot2_smul_left, dot2_sub_right,
        dot2_unitVec_interPt_left K (ne_of_gt hsin_db),
        dot2_unitVec_interPt_left K (ne_of_gt hsin_eb), sub_self, mul_zero]
    rw [hlin, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_sub_right, dot2_sub_right,
      dot2_unitVec_interPt_right K (ne_of_gt hsin_eb)] at hdot
    simp only [B, x, y] at hdot ⊢
    linarith
  have hA_pos : 0 < A := by
    have hprod : 0 < Real.sin (d - a) * A := by
      rw [hA_rel]
      rcases hxy_pos with hx | hy
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hsin_da) hy_nonneg) (mul_pos hsin_ed hx)
      · exact add_pos_of_pos_of_nonneg (mul_pos hsin_da hy) (mul_nonneg (le_of_lt hsin_ed) hx_nonneg)
    exact pos_of_mul_pos_right hprod (le_of_lt hsin_da)
  have hB_pos : 0 < B := by
    have hprod : 0 < Real.sin (e - b) * B := by
      rw [hB_rel]
      rcases hxy_pos with hx | hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hsin_eb hx) (mul_nonneg (le_of_lt hsin_ba) hy_nonneg)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hsin_eb) hx_nonneg) (mul_pos hsin_ba hy)
    exact pos_of_mul_pos_right hprod (le_of_lt hsin_eb)
  have hsum_pos : 0 < A * x + B * y := by
    rcases hxy_pos with hx | hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hA_pos hx) (mul_nonneg (le_of_lt hB_pos) hy_nonneg)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hA_pos) hx_nonneg) (mul_pos hB_pos hy)
  exact pos_of_mul_pos_right (hAxBy ▸ hsum_pos) (le_of_lt hsin_ea)

/-- No two consecutive sides of an optimal row can both have zero length. -/
lemma not_both_sideLen_zero {K : Set Pt} (hK : Body K) {α : PreRow}
    (harea : doubleAreaRow K α = 2 * qVal K) (i : ℤ) :
    0 < sideLen K α i ∨ 0 < sideLen K α (i + 1) := by
  by_contra h
  push Not at h
  have h1 : sideLen K α i = 0 := le_antisymm h.1 (sideLen_nonneg hK α i)
  have h2 : sideLen K α (i + 1) = 0 := le_antisymm h.2 (sideLen_nonneg hK α (i + 1))
  have hv1 : rowVert K α i = rowVert K α (i - 1) := by
    have := rowVert_sub_prev_eq_sideLen_smul K α i
    rw [h1, zero_smul, sub_eq_zero] at this
    exact this
  have hv2 : rowVert K α (i + 1) = rowVert K α i := by
    have := rowVert_sub_prev_eq_sideLen_smul K α (i + 1)
    have hsub : i + 1 - 1 = i := by ring
    rw [hsub, h2, zero_smul, sub_eq_zero] at this
    exact this
  have h3 : rowVert K α (i + 3) = rowVert K α (i - 1) := by
    have : i + 3 = (i - 1) + 4 := by ring
    rw [this, rowVert_add_four]
  have h0 : doubleAreaRow K α = 0 := by
    rw [doubleAreaRow_eq_sum_from K α i, h3, hv2, hv1, det2_self,
      det2_antisymm (rowVert K α (i + 2)) (rowVert K α (i - 1))]
    ring
  have hq := rl_qVal_pos hK
  linarith

/-- Lemma 3.4, inequality (3.3): strict comparison cannot reverse at neighbouring indices. -/
lemma lemma3_4_order {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {θ φ : PreRow} (hθ : IsOptRow K θ) (hφ : IsOptRow K φ) :
    ∀ i : ℤ, θ.θ i < φ.θ i → θ.θ (i - 1) ≤ φ.θ (i - 1) ∧ θ.θ (i + 1) ≤ φ.θ (i + 1) := by
  have hno_rev : ∀ (α β : PreRow), IsOptRow K α → IsOptRow K β →
      ∀ j : ℤ, ¬(α.θ j < β.θ j ∧ β.θ (j + 1) < α.θ (j + 1)) := by
    intro α β hα hβ j hrev
    set mn := minRow α β
    set mx := maxRow α β
    have hF_le : ∀ k : Fin 4,
        cornerF K (stdLinePt K) (mn.θ (k : ℤ)) (mn.θ ((k : ℤ) + 1)) +
        cornerF K (stdLinePt K) (mx.θ (k : ℤ)) (mx.θ ((k : ℤ) + 1)) ≤
        cornerF K (stdLinePt K) (α.θ (k : ℤ)) (α.θ ((k : ℤ) + 1)) +
        cornerF K (stdLinePt K) (β.θ (k : ℤ)) (β.θ ((k : ℤ) + 1)) := by
      intro k
      have hterm : ∀ (r₁ r₂ : PreRow), IsOptRow K r₁ → IsOptRow K r₂ →
          r₁.θ (k : ℤ) < r₂.θ (k : ℤ) → r₂.θ ((k : ℤ) + 1) < r₁.θ ((k : ℤ) + 1) →
          cornerF K (stdLinePt K) (r₁.θ (k : ℤ)) (r₂.θ ((k : ℤ) + 1)) +
          cornerF K (stdLinePt K) (r₂.θ (k : ℤ)) (r₁.θ ((k : ℤ) + 1)) <
          cornerF K (stdLinePt K) (r₁.θ (k : ℤ)) (r₁.θ ((k : ℤ) + 1)) +
          cornerF K (stdLinePt K) (r₂.θ (k : ℤ)) (r₂.θ ((k : ℤ) + 1)) := by
        intro r₁ r₂ _ hr₂ hlt1 hlt2
        have hlen := not_both_sideLen_zero hK hr₂.1 (k : ℤ)
        have hMb_tan : dot2 (tanVec (r₂.θ (k : ℤ))) (midPt K r₂ (k : ℤ)) =
            dot2 (tanVec (r₂.θ (k : ℤ))) (interPt K (r₂.θ (k : ℤ)) (r₂.θ ((k : ℤ) + 1))) -
              sideLen K r₂ (k : ℤ) / 2 := by
          unfold midPt; rw [sideLen_eq, dot2_smul_right, dot2_add_right]; ring
        have hMd_tan : dot2 (tanVec (r₂.θ ((k : ℤ) + 1))) (midPt K r₂ ((k : ℤ) + 1)) =
            dot2 (tanVec (r₂.θ ((k : ℤ) + 1))) (interPt K (r₂.θ (k : ℤ)) (r₂.θ ((k : ℤ) + 1))) +
              sideLen K r₂ ((k : ℤ) + 1) / 2 := by
          unfold midPt; rw [sideLen_eq, dot2_smul_right, dot2_add_right]
          have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
          rw [hsub]; ring
        have hpos := cornerF_crossing_pos hK (stdLinePt K) (stdLinePt_mem_suppLine K)
          hlt1 (by linarith [r₂.step_pos (k : ℤ)]) hlt2 (by linarith [r₁.step_lt_pi (k : ℤ)])
          (hr₂.2 (k : ℤ)) (midPt_mem_suppLine K r₂ (k : ℤ))
          (by linarith [sideLen_nonneg hK r₂ (k : ℤ)])
          (hr₂.2 ((k : ℤ) + 1)) (midPt_mem_suppLine K r₂ ((k : ℤ) + 1))
          (by linarith [sideLen_nonneg hK r₂ ((k : ℤ) + 1)])
          (by rcases hlen with h1 | h2
              · left; linarith
              · right; linarith)
        linarith
      rcases lt_trichotomy (α.θ (k : ℤ)) (β.θ (k : ℤ)) with h1 | h1 | h1
      · rcases le_or_gt (α.θ ((k : ℤ) + 1)) (β.θ ((k : ℤ) + 1)) with h2 | h2
        · simp only [mn, mx, minRow, maxRow, min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
            min_eq_left h2, max_eq_right h2, le_refl]
        · simp only [mn, mx, minRow, maxRow, min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
            min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]
          exact le_of_lt (hterm α β hα hβ h1 h2)
      · rcases le_total (α.θ ((k : ℤ) + 1)) (β.θ ((k : ℤ) + 1)) with h2 | h2
        · simp only [mn, mx, minRow, maxRow, h1, min_self, max_self,
            min_eq_left h2, max_eq_right h2, le_refl]
        · simp only [mn, mx, minRow, maxRow, h1, min_self, max_self,
            min_eq_right h2, max_eq_left h2]
          linarith
      · rcases le_or_gt (β.θ ((k : ℤ) + 1)) (α.θ ((k : ℤ) + 1)) with h2 | h2
        · simp only [mn, mx, minRow, maxRow, min_eq_right (le_of_lt h1), max_eq_left (le_of_lt h1),
            min_eq_right h2, max_eq_left h2]
          linarith
        · simp only [mn, mx, minRow, maxRow, min_eq_right (le_of_lt h1), max_eq_left (le_of_lt h1),
            min_eq_left (le_of_lt h2), max_eq_right (le_of_lt h2)]
          have := hterm β α hβ hα h1 h2
          linarith
    -- Reduce `j` modulo 4 to get a strict inequality at some `k₀ : Fin 4`
    set r : ℤ := j % 4
    set q : ℤ := j / 4
    have hr0 : 0 ≤ r := Int.emod_nonneg j (by norm_num)
    have hr4 : r < 4 := Int.emod_lt_of_pos j (by norm_num)
    have hj : j = r + 4 * q := (Int.emod_add_mul_ediv j 4).symm
    let k₀ : Fin 4 := ⟨r.toNat, by omega⟩
    have hk₀ : (k₀ : ℤ) = r := by simp [k₀]; omega
    have hrev_k0 : α.θ (k₀ : ℤ) < β.θ (k₀ : ℤ) ∧ β.θ ((k₀ : ℤ) + 1) < α.θ ((k₀ : ℤ) + 1) := by
      have h1 : α.θ j = α.θ (k₀ : ℤ) + (q : ℝ) * (2 * Real.pi) := by
        rw [hj, α.periodic_mul, ← hk₀]
      have h2 : β.θ j = β.θ (k₀ : ℤ) + (q : ℝ) * (2 * Real.pi) := by
        rw [hj, β.periodic_mul, ← hk₀]
      have h3 : α.θ (j + 1) = α.θ ((k₀ : ℤ) + 1) + (q : ℝ) * (2 * Real.pi) := by
        have : j + 1 = ((k₀ : ℤ) + 1) + 4 * q := by omega
        rw [this, α.periodic_mul]
      have h4 : β.θ (j + 1) = β.θ ((k₀ : ℤ) + 1) + (q : ℝ) * (2 * Real.pi) := by
        have : j + 1 = ((k₀ : ℤ) + 1) + 4 * q := by omega
        rw [this, β.periodic_mul]
      exact ⟨by linarith [hrev.1], by linarith [hrev.2]⟩
    have hF_lt_k0 :
        cornerF K (stdLinePt K) (mn.θ (k₀ : ℤ)) (mn.θ ((k₀ : ℤ) + 1)) +
        cornerF K (stdLinePt K) (mx.θ (k₀ : ℤ)) (mx.θ ((k₀ : ℤ) + 1)) <
        cornerF K (stdLinePt K) (α.θ (k₀ : ℤ)) (α.θ ((k₀ : ℤ) + 1)) +
        cornerF K (stdLinePt K) (β.θ (k₀ : ℤ)) (β.θ ((k₀ : ℤ) + 1)) := by
      simp only [mn, mx, minRow, maxRow, min_eq_left (le_of_lt hrev_k0.1),
        max_eq_right (le_of_lt hrev_k0.1), min_eq_right (le_of_lt hrev_k0.2),
        max_eq_left (le_of_lt hrev_k0.2)]
      have hlen := not_both_sideLen_zero hK hβ.1 (k₀ : ℤ)
      have hMb_tan : dot2 (tanVec (β.θ (k₀ : ℤ))) (midPt K β (k₀ : ℤ)) =
          dot2 (tanVec (β.θ (k₀ : ℤ))) (interPt K (β.θ (k₀ : ℤ)) (β.θ ((k₀ : ℤ) + 1))) -
            sideLen K β (k₀ : ℤ) / 2 := by
        unfold midPt; rw [sideLen_eq, dot2_smul_right, dot2_add_right]; ring
      have hMd_tan : dot2 (tanVec (β.θ ((k₀ : ℤ) + 1))) (midPt K β ((k₀ : ℤ) + 1)) =
          dot2 (tanVec (β.θ ((k₀ : ℤ) + 1))) (interPt K (β.θ (k₀ : ℤ)) (β.θ ((k₀ : ℤ) + 1))) +
            sideLen K β ((k₀ : ℤ) + 1) / 2 := by
        unfold midPt; rw [sideLen_eq, dot2_smul_right, dot2_add_right]
        have hsub : (k₀ : ℤ) + 1 - 1 = (k₀ : ℤ) := by ring
        rw [hsub]; ring
      have hpos := cornerF_crossing_pos hK (stdLinePt K) (stdLinePt_mem_suppLine K)
        hrev_k0.1 (by linarith [β.step_pos (k₀ : ℤ)]) hrev_k0.2 (by linarith [α.step_lt_pi (k₀ : ℤ)])
        (hβ.2 (k₀ : ℤ)) (midPt_mem_suppLine K β (k₀ : ℤ))
        (by linarith [sideLen_nonneg hK β (k₀ : ℤ)])
        (hβ.2 ((k₀ : ℤ) + 1)) (midPt_mem_suppLine K β ((k₀ : ℤ) + 1))
        (by linarith [sideLen_nonneg hK β ((k₀ : ℤ) + 1)])
        (by rcases hlen with h1 | h2
            · left; linarith
            · right; linarith)
      linarith
    have hsum_lt : doubleAreaRow K mn + doubleAreaRow K mx <
        doubleAreaRow K α + doubleAreaRow K β := by
      rw [doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
            (stdLinePt_mem_suppLine K) mn,
          doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
            (stdLinePt_mem_suppLine K) mx,
          doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
            (stdLinePt_mem_suppLine K) α,
          doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
            (stdLinePt_mem_suppLine K) β,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun k _ => hF_le k) ⟨k₀, Finset.mem_univ k₀, hF_lt_k0⟩
    have hopt_mn := hOpt mn
    have hopt_mx := hOpt mx
    linarith [hα.1, hβ.1]
  intro i hi
  constructor
  · by_contra h
    push Not at h
    have hi' : (i - 1) + 1 = i := by ring
    exact hno_rev φ θ hφ hθ (i - 1) ⟨h, by rwa [hi']⟩
  · by_contra h
    push Not at h
    exact hno_rev θ φ hθ hφ i ⟨hi, h⟩

/-- Lemma 3.4: componentwise minimum and maximum of two optimal rows are optimal rows. -/
lemma lemma3_4_min_max {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {θ φ : PreRow} (hθ : IsOptRow K θ) (hφ : IsOptRow K φ) :
    IsOptRow K (minRow θ φ) ∧ IsOptRow K (maxRow θ φ) := by
  have hord := lemma3_4_order hK hOpt hθ hφ
  have hord' := lemma3_4_order hK hOpt hφ hθ
  set mn := minRow θ φ
  set mx := maxRow θ φ
  have hF_eq : ∀ k : Fin 4,
      cornerF K (stdLinePt K) (mn.θ (k : ℤ)) (mn.θ ((k : ℤ) + 1)) +
      cornerF K (stdLinePt K) (mx.θ (k : ℤ)) (mx.θ ((k : ℤ) + 1)) =
      cornerF K (stdLinePt K) (θ.θ (k : ℤ)) (θ.θ ((k : ℤ) + 1)) +
      cornerF K (stdLinePt K) (φ.θ (k : ℤ)) (φ.θ ((k : ℤ) + 1)) := by
    intro k
    rcases lt_trichotomy (θ.θ (k : ℤ)) (φ.θ (k : ℤ)) with h1 | h1 | h1
    · have h2 : θ.θ ((k : ℤ) + 1) ≤ φ.θ ((k : ℤ) + 1) := (hord (k : ℤ) h1).2
      simp only [mn, mx, minRow, maxRow, min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
        min_eq_left h2, max_eq_right h2]
    · rcases le_total (θ.θ ((k : ℤ) + 1)) (φ.θ ((k : ℤ) + 1)) with h2 | h2
      · simp only [mn, mx, minRow, maxRow, h1, min_self, max_self, min_eq_left h2, max_eq_right h2]
      · simp only [mn, mx, minRow, maxRow, h1, min_self, max_self, min_eq_right h2, max_eq_left h2]
        ring
    · have h2 : φ.θ ((k : ℤ) + 1) ≤ θ.θ ((k : ℤ) + 1) := (hord' (k : ℤ) h1).2
      simp only [mn, mx, minRow, maxRow, min_eq_right (le_of_lt h1), max_eq_left (le_of_lt h1),
        min_eq_right h2, max_eq_left h2]
      ring
  have hsum_eq : doubleAreaRow K mn + doubleAreaRow K mx =
      doubleAreaRow K θ + doubleAreaRow K φ := by
    rw [doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
          (stdLinePt_mem_suppLine K) mn,
        doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
          (stdLinePt_mem_suppLine K) mx,
        doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
          (stdLinePt_mem_suppLine K) θ,
        doubleAreaRow_eq_sum_cornerF K (stdLinePt K) (stdLinePt_add_two_pi K)
          (stdLinePt_mem_suppLine K) φ,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => hF_eq k)
  have hmn_area : doubleAreaRow K mn = 2 * qVal K := by
    linarith [hOpt mn, hOpt mx, hθ.1, hφ.1]
  have hmx_area : doubleAreaRow K mx = 2 * qVal K := by
    linarith [hOpt mn, hOpt mx, hθ.1, hφ.1]
  exact ⟨isOptRow_of_doubleAreaRow_eq hK hOpt hmn_area,
    isOptRow_of_doubleAreaRow_eq hK hOpt hmx_area⟩

lemma lemma3_4_minRow {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {θ φ : PreRow} (hθ : IsOptRow K θ) (hφ : IsOptRow K φ) :
    IsOptRow K (minRow θ φ) :=
  (lemma3_4_min_max hK hOpt hθ hφ).1

lemma lemma3_4_maxRow {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {θ φ : PreRow} (hθ : IsOptRow K θ) (hφ : IsOptRow K φ) :
    IsOptRow K (maxRow θ φ) :=
  (lemma3_4_min_max hK hOpt hθ hφ).2

/-! ### Section 3: Nondegenerate Optimal Rows, Compactness, and Zorn Maximal Chain -/

/-- Build a `PreRow` from its four base angles `v 0, v 1, v 2, v 3`. -/
noncomputable def PreRow.ofFin4 (v : Fin 4 → ℝ)
    (h01 : 0 < v 1 - v 0) (h01' : v 1 - v 0 < Real.pi)
    (h12 : 0 < v 2 - v 1) (h12' : v 2 - v 1 < Real.pi)
    (h23 : 0 < v 3 - v 2) (h23' : v 3 - v 2 < Real.pi)
    (h30 : 0 < v 0 + 2 * Real.pi - v 3) (h30' : v 0 + 2 * Real.pi - v 3 < Real.pi) :
    PreRow where
  θ i := v ⟨(i % 4).toNat, by omega⟩ + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi)
  periodic i := by
    have hm : (i + 4) % 4 = i % 4 := by omega
    have hd : (i + 4) / 4 = i / 4 + 1 := by omega
    simp only [hm, hd]
    push_cast; ring
  step_pos i := by
    have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hcases with hm | hm | hm | hm
    · have hm1 : (i + 1) % 4 = 1 := by omega
      have hd1 : (i + 1) / 4 = i / 4 := by omega
      simp only [hm, hm1, hd1]
      change 0 < v 1 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi) - (v 0 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi))
      linarith only [h01]
    · have hm1 : (i + 1) % 4 = 2 := by omega
      have hd1 : (i + 1) / 4 = i / 4 := by omega
      simp only [hm, hm1, hd1]
      change 0 < v 2 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi) - (v 1 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi))
      linarith only [h12]
    · have hm1 : (i + 1) % 4 = 3 := by omega
      have hd1 : (i + 1) / 4 = i / 4 := by omega
      simp only [hm, hm1, hd1]
      change 0 < v 3 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi) - (v 2 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi))
      linarith only [h23]
    · have hm1 : (i + 1) % 4 = 0 := by omega
      have hd1 : (i + 1) / 4 = i / 4 + 1 := by omega
      simp only [hm, hm1, hd1]
      change 0 < v 0 + (((i / 4 + 1 : ℤ) : ℝ)) * (2 * Real.pi) - (v 3 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi))
      push_cast; linarith only [h30]
  step_lt_pi i := by
    have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hcases with hm | hm | hm | hm
    · have hm1 : (i + 1) % 4 = 1 := by omega
      have hd1 : (i + 1) / 4 = i / 4 := by omega
      simp only [hm, hm1, hd1]
      change v 1 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi) - (v 0 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi)) < Real.pi
      linarith only [h01']
    · have hm1 : (i + 1) % 4 = 2 := by omega
      have hd1 : (i + 1) / 4 = i / 4 := by omega
      simp only [hm, hm1, hd1]
      change v 2 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi) - (v 1 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi)) < Real.pi
      linarith only [h12']
    · have hm1 : (i + 1) % 4 = 3 := by omega
      have hd1 : (i + 1) / 4 = i / 4 := by omega
      simp only [hm, hm1, hd1]
      change v 3 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi) - (v 2 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi)) < Real.pi
      linarith only [h23']
    · have hm1 : (i + 1) % 4 = 0 := by omega
      have hd1 : (i + 1) / 4 = i / 4 + 1 := by omega
      simp only [hm, hm1, hd1]
      change v 0 + (((i / 4 + 1 : ℤ) : ℝ)) * (2 * Real.pi) - (v 3 + ((i / 4 : ℤ) : ℝ) * (2 * Real.pi)) < Real.pi
      push_cast; linarith only [h30']

lemma PreRow.toFin4_ofFin4 (v : Fin 4 → ℝ)
    (h01 : 0 < v 1 - v 0) (h01' : v 1 - v 0 < Real.pi)
    (h12 : 0 < v 2 - v 1) (h12' : v 2 - v 1 < Real.pi)
    (h23 : 0 < v 3 - v 2) (h23' : v 3 - v 2 < Real.pi)
    (h30 : 0 < v 0 + 2 * Real.pi - v 3) (h30' : v 0 + 2 * Real.pi - v 3 < Real.pi) :
    PreRow.toFin4 (PreRow.ofFin4 v h01 h01' h12 h12' h23 h23' h30 h30') = v := by
  funext k
  fin_cases k <;> simp [PreRow.toFin4, PreRow.ofFin4]

lemma rl_eq_of_dot2_unitVec_eq {a b : ℝ} (hs : Real.sin (b - a) ≠ 0) {P Q : Pt}
    (ha : dot2 (unitVec a) P = dot2 (unitVec a) Q)
    (hb : dot2 (unitVec b) P = dot2 (unitVec b) Q) : P = Q := by
  have h1 : Real.cos a * (P.1 - Q.1) + Real.sin a * (P.2 - Q.2) = 0 := by
    unfold dot2 unitVec at ha; linarith only [ha]
  have h2 : Real.cos b * (P.1 - Q.1) + Real.sin b * (P.2 - Q.2) = 0 := by
    unfold dot2 unitVec at hb; linarith only [hb]
  have hx : Real.sin (b - a) * (P.1 - Q.1) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.sin b * h1 - Real.sin a * h2
  have hy : Real.sin (b - a) * (P.2 - Q.2) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.cos a * h2 - Real.cos b * h1
  ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hs)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hs)

/-- Doubled signed area of the enclosing triangle formed by supporting lines at angles `a, b, c`. -/
noncomputable def doubleAreaTri (K : Set Pt) (a b c : ℝ) : ℝ :=
  det2 (interPt K c a) (interPt K a b) +
  det2 (interPt K a b) (interPt K b c) +
  det2 (interPt K b c) (interPt K c a)

lemma doubleAreaTri_cycle (K : Set Pt) (a b c : ℝ) :
    doubleAreaTri K b c (a + 2 * Real.pi) = doubleAreaTri K a b c := by
  unfold doubleAreaTri
  rw [interPt_add_two_pi_left, interPt_add_two_pi_right]
  ring

lemma triangle_encloses_K {K : Set Pt} (hK : Body K) {a b c : ℝ}
    (hab : 0 < b - a) (hab' : b - a < Real.pi)
    (hbc : 0 < c - b) (hbc' : c - b < Real.pi)
    (hca : 0 < a + 2 * Real.pi - c) (hca' : a + 2 * Real.pi - c < Real.pi) :
    K ⊆ convexHull ℝ ({interPt K a b, interPt K b c, interPt K c a} : Set Pt) := by
  set Vab : Pt := interPt K a b
  set Vbc : Pt := interPt K b c
  set Vca : Pt := interPt K c a
  set w1 : ℝ := Real.sin (c - b)
  set w2 : ℝ := Real.sin (a + 2 * Real.pi - c)
  set w3 : ℝ := Real.sin (b - a)
  have hw1 : 0 < w1 := Real.sin_pos_of_pos_of_lt_pi hbc hbc'
  have hw2 : 0 < w2 := Real.sin_pos_of_pos_of_lt_pi hca hca'
  have hw3 : 0 < w3 := Real.sin_pos_of_pos_of_lt_pi hab hab'
  have hsin_ca : Real.sin (a - c) = w2 := by
    have h : a + 2 * Real.pi - c = (a - c) + 2 * Real.pi := by ring
    simp only [w2, h, Real.sin_add_two_pi]
  have hw2_neg : w2 = -Real.sin (c - a) := by
    rw [← hsin_ca, ← Real.sin_neg]; ring_nf
  have hlin0 : w1 • unitVec a + w2 • unitVec b + w3 • unitVec c = 0 := by
    have h := rl_unitVec_linComb_three a b c
    rw [hw2_neg]
    ext
    · have := congrArg Prod.fst h
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this ⊢
      linarith only [this]
    · have := congrArg Prod.snd h
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this ⊢
      linarith only [this]
  set D : ℝ := w1 * suppFun K (unitVec a) + w2 * suppFun K (unitVec b) + w3 * suppFun K (unitVec c)
  have hD_pos : 0 < D := by
    obtain ⟨x₀, r, hr, hmarg⟩ := rl_body_exists_strict_support_margin hK
    have h0 : w1 * dot2 (unitVec a) x₀ + w2 * dot2 (unitVec b) x₀ + w3 * dot2 (unitVec c) x₀ = 0 := by
      have := congrArg (fun v => dot2 v x₀) hlin0
      simp only [dot2_add_left, dot2_smul_left] at this
      have hzero : dot2 (0 : Pt) x₀ = 0 := by unfold dot2; simp
      linarith only [this, hzero]
    have hD_eq : D = w1 * (suppFun K (unitVec a) - dot2 (unitVec a) x₀) +
        w2 * (suppFun K (unitVec b) - dot2 (unitVec b) x₀) +
        w3 * (suppFun K (unitVec c) - dot2 (unitVec c) x₀) := by linarith only [h0]
    rw [hD_eq]
    have m1 := mul_le_mul_of_nonneg_left (hmarg a) (le_of_lt hw1)
    have m2 := mul_le_mul_of_nonneg_left (hmarg b) (le_of_lt hw2)
    have m3 := mul_le_mul_of_nonneg_left (hmarg c) (le_of_lt hw3)
    have hpos : 0 < (w1 + w2 + w3) * r := mul_pos (by linarith only [hw1, hw2, hw3]) hr
    linarith only [m1, m2, m3, hpos]
  have hca_ne : Real.sin (a - c) ≠ 0 := by rw [hsin_ca]; exact ne_of_gt hw2
  have hVab_a : dot2 (unitVec a) Vab = suppFun K (unitVec a) := dot2_unitVec_interPt_left K (ne_of_gt hw3)
  have hVab_b : dot2 (unitVec b) Vab = suppFun K (unitVec b) := dot2_unitVec_interPt_right K (ne_of_gt hw3)
  have hVbc_b : dot2 (unitVec b) Vbc = suppFun K (unitVec b) := dot2_unitVec_interPt_left K (ne_of_gt hw1)
  have hVbc_c : dot2 (unitVec c) Vbc = suppFun K (unitVec c) := dot2_unitVec_interPt_right K (ne_of_gt hw1)
  have hVca_c : dot2 (unitVec c) Vca = suppFun K (unitVec c) := dot2_unitVec_interPt_left K hca_ne
  have hVca_a : dot2 (unitVec a) Vca = suppFun K (unitVec a) := dot2_unitVec_interPt_right K hca_ne
  have hVbc_a : w1 * dot2 (unitVec a) Vbc = w1 * suppFun K (unitVec a) - D := by
    have := congrArg (fun v => dot2 v Vbc) hlin0
    simp only [dot2_add_left, dot2_smul_left, hVbc_b, hVbc_c] at this
    have hzero : dot2 (0 : Pt) Vbc = 0 := by unfold dot2; simp
    linarith only [this, hzero]
  have hVca_b : w2 * dot2 (unitVec b) Vca = w2 * suppFun K (unitVec b) - D := by
    have := congrArg (fun v => dot2 v Vca) hlin0
    simp only [dot2_add_left, dot2_smul_left, hVca_a, hVca_c] at this
    have hzero : dot2 (0 : Pt) Vca = 0 := by unfold dot2; simp
    linarith only [this, hzero]
  intro X hXK
  set s1 : ℝ := suppFun K (unitVec a) - dot2 (unitVec a) X
  set s2 : ℝ := suppFun K (unitVec b) - dot2 (unitVec b) X
  set s3 : ℝ := suppFun K (unitVec c) - dot2 (unitVec c) X
  have hs1 : 0 ≤ s1 := sub_nonneg.mpr (rl_dot2_le_suppFun hK _ hXK)
  have hs2 : 0 ≤ s2 := sub_nonneg.mpr (rl_dot2_le_suppFun hK _ hXK)
  have hs3 : 0 ≤ s3 := sub_nonneg.mpr (rl_dot2_le_suppFun hK _ hXK)
  have hsum_s : w1 * s1 + w2 * s2 + w3 * s3 = D := by
    have := congrArg (fun v => dot2 v X) hlin0
    simp only [dot2_add_left, dot2_smul_left] at this
    have hzero : dot2 (0 : Pt) X = 0 := by unfold dot2; simp
    linarith only [this, hzero]
  set t1 : ℝ := w1 * s1 / D
  set t2 : ℝ := w2 * s2 / D
  set t3 : ℝ := w3 * s3 / D
  have ht1 : 0 ≤ t1 := div_nonneg (mul_nonneg (le_of_lt hw1) hs1) (le_of_lt hD_pos)
  have ht2 : 0 ≤ t2 := div_nonneg (mul_nonneg (le_of_lt hw2) hs2) (le_of_lt hD_pos)
  have ht3 : 0 ≤ t3 := div_nonneg (mul_nonneg (le_of_lt hw3) hs3) (le_of_lt hD_pos)
  have ht_sum : t1 + t2 + t3 = 1 := by
    have hD0 : D ≠ 0 := ne_of_gt hD_pos
    simp only [t1, t2, t3]; field_simp [hD0]; exact hsum_s
  set Y : Pt := t1 • Vbc + t2 • Vca + t3 • Vab
  have hY_eq_X : Y = X := by
    apply rl_eq_of_dot2_unitVec_eq (ne_of_gt hw3)
    · simp only [Y, dot2_add_right, dot2_smul_right, hVca_a, hVab_a]
      have hD0 : D ≠ 0 := ne_of_gt hD_pos
      have hw10 : w1 ≠ 0 := ne_of_gt hw1
      have h1 : t1 * dot2 (unitVec a) Vbc = t1 * suppFun K (unitVec a) - s1 := by
        simp only [t1]; field_simp [hD0, hw10]
        linear_combination s1 * hVbc_a
      have h2 : (t1 + t2 + t3) * suppFun K (unitVec a) = suppFun K (unitVec a) := by
        rw [ht_sum, one_mul]
      linarith only [h1, h2]
    · simp only [Y, dot2_add_right, dot2_smul_right, hVbc_b, hVab_b]
      have hD0 : D ≠ 0 := ne_of_gt hD_pos
      have hw20 : w2 ≠ 0 := ne_of_gt hw2
      have h1 : t2 * dot2 (unitVec b) Vca = t2 * suppFun K (unitVec b) - s2 := by
        simp only [t2]; field_simp [hD0, hw20]
        linear_combination s2 * hVca_b
      have h2 : (t1 + t2 + t3) * suppFun K (unitVec b) = suppFun K (unitVec b) := by
        rw [ht_sum, one_mul]
      linarith only [h1, h2]
  rw [← hY_eq_X]
  have hmem_ab : Vab ∈ convexHull ℝ ({Vab, Vbc, Vca} : Set Pt) :=
    subset_convexHull ℝ _ (by simp)
  have hmem_bc : Vbc ∈ convexHull ℝ ({Vab, Vbc, Vca} : Set Pt) :=
    subset_convexHull ℝ _ (by simp)
  have hmem_ca : Vca ∈ convexHull ℝ ({Vab, Vbc, Vca} : Set Pt) :=
    subset_convexHull ℝ _ (by simp)
  by_cases h12 : t1 + t2 = 0
  · have ht10 : t1 = 0 := by linarith only [ht1, ht2, h12]
    have ht20 : t2 = 0 := by linarith only [ht1, ht2, h12]
    have ht31 : t3 = 1 := by linarith only [ht_sum, h12]
    have hY_ab : Y = Vab := by simp only [Y, ht10, ht20, ht31, zero_smul, zero_add, one_smul]
    rw [hY_ab]
    exact hmem_ab
  · have h12_pos : 0 < t1 + t2 := lt_of_le_of_ne (add_nonneg ht1 ht2) (Ne.symm h12)
    have hW : (t1 / (t1 + t2)) • Vbc + (t2 / (t1 + t2)) • Vca ∈
        convexHull ℝ ({Vab, Vbc, Vca} : Set Pt) :=
      convex_convexHull ℝ _ hmem_bc hmem_ca
        (div_nonneg ht1 (le_of_lt h12_pos)) (div_nonneg ht2 (le_of_lt h12_pos))
        (by field_simp [h12])
    have hY' := convex_convexHull ℝ _ hW hmem_ab (le_of_lt h12_pos) ht3 (by linarith only [ht_sum])
    have heqY : (t1 + t2) • ((t1 / (t1 + t2)) • Vbc + (t2 / (t1 + t2)) • Vca) + t3 • Vab = Y := by
      ext
      · simp only [Y, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [h12]
      · simp only [Y, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [h12]
    rw [← heqY]
    exact hY'

private lemma cut_triangle_corner_lt {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α : PreRow, 2 * qVal K ≤ doubleAreaRow K α)
    {a b c : ℝ} (hab : 0 < b - a) (hab' : b - a < Real.pi)
    (hbc : 0 < c - b) (hbc' : c - b < Real.pi)
    (hca : 0 < a + 2 * Real.pi - c) (hca' : a + 2 * Real.pi - c < Real.pi)
    (hVab : interPt K a b ∉ K) :
    2 * qVal K < doubleAreaTri K a b c := by
  set γ : ℝ := (a + b) / 2
  set Vab : Pt := interPt K a b
  set Vbc : Pt := interPt K b c
  set Vca : Pt := interPt K c a
  set A : Pt := interPt K a γ
  set B : Pt := interPt K γ b
  have hga : 0 < γ - a := by simp only [γ]; linarith only [hab]
  have hga' : γ - a < Real.pi := by simp only [γ]; linarith only [hab', Real.pi_pos]
  have hbg : 0 < b - γ := by simp only [γ]; linarith only [hab]
  have hbg' : b - γ < Real.pi := by simp only [γ]; linarith only [hab', Real.pi_pos]
  have hsin_ba : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi hab hab'
  have hsin_ga : 0 < Real.sin (γ - a) := Real.sin_pos_of_pos_of_lt_pi hga hga'
  have hsin_bg : 0 < Real.sin (b - γ) := Real.sin_pos_of_pos_of_lt_pi hbg hbg'
  have hsin_cb : 0 < Real.sin (c - b) := Real.sin_pos_of_pos_of_lt_pi hbc hbc'
  have hsin_ac : Real.sin (a - c) ≠ 0 := by
    have h1 : 0 < Real.sin (a + 2 * Real.pi - c) := Real.sin_pos_of_pos_of_lt_pi hca hca'
    have h2 : a + 2 * Real.pi - c = (a - c) + 2 * Real.pi := by ring
    rw [h2, Real.sin_add_two_pi] at h1
    exact ne_of_gt h1
  -- Strict margin `h_γ < n_γ · Vab`
  have hmarg : suppFun K (unitVec γ) < dot2 (unitVec γ) Vab := by
    obtain ⟨X, hXK, hXγ⟩ := rl_exists_mem_suppLine hK γ
    have hXa : dot2 (unitVec a) X ≤ suppFun K (unitVec a) := rl_dot2_le_suppFun hK _ hXK
    have hXb : dot2 (unitVec b) X ≤ suppFun K (unitVec b) := rl_dot2_le_suppFun hK _ hXK
    have hstrict : dot2 (unitVec a) X < suppFun K (unitVec a) ∨
        dot2 (unitVec b) X < suppFun K (unitVec b) := by
      by_contra h; push Not at h
      have heq : X = Vab := eq_interPt_of_mem_suppLine K (ne_of_gt hsin_ba)
        (le_antisymm hXa h.1) (le_antisymm hXb h.2)
      exact hVab (heq ▸ hXK)
    have hlin := rl_unitVec_linComb_three a γ b
    have hdot := congrArg (fun v => dot2 v (Vab - X)) hlin
    simp only [dot2_add_left, dot2_smul_left, dot2_sub_right] at hdot
    have hVa : dot2 (unitVec a) Vab = suppFun K (unitVec a) :=
      dot2_unitVec_interPt_left K (ne_of_gt hsin_ba)
    have hVb : dot2 (unitVec b) Vab = suppFun K (unitVec b) :=
      dot2_unitVec_interPt_right K (ne_of_gt hsin_ba)
    have hXγ' : dot2 (unitVec γ) X = suppFun K (unitVec γ) := hXγ
    rw [hVa, hVb, hXγ'] at hdot
    have hpos : 0 < Real.sin (b - γ) * (suppFun K (unitVec a) - dot2 (unitVec a) X) +
        Real.sin (γ - a) * (suppFun K (unitVec b) - dot2 (unitVec b) X) := by
      rcases hstrict with h1 | h2
      · exact add_pos_of_pos_of_nonneg (mul_pos hsin_bg (sub_pos.mpr h1))
          (mul_nonneg (le_of_lt hsin_ga) (sub_nonneg.mpr hXb))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hsin_bg) (sub_nonneg.mpr hXa))
          (mul_pos hsin_ga (sub_pos.mpr h2))
    have hprod : 0 < Real.sin (b - a) * (dot2 (unitVec γ) Vab - suppFun K (unitVec γ)) := by
      linarith only [hdot, hpos]
    exact sub_pos.mp (pos_of_mul_pos_right hprod (le_of_lt hsin_ba))
  -- Build PreRow `α` with angles `(a, γ, b, c)`
  let α : PreRow := PreRow.ofFin4 ![a, γ, b, c] hga hga' hbg hbg' hbc hbc' hca hca'
  have hθ0 : α.θ 0 = a := by simp [α, PreRow.ofFin4]
  have hθ1 : α.θ 1 = γ := by simp [α, PreRow.ofFin4]
  have hθ2 : α.θ 2 = b := by simp [α, PreRow.ofFin4]
  have hθ3 : α.θ 3 = c := by simp [α, PreRow.ofFin4]
  have hθ4 : α.θ 4 = a + 2 * Real.pi := by
    have : (4 : ℤ) = 0 + 4 := by norm_num
    rw [this, α.periodic, hθ0]
  have harea_α : doubleAreaRow K α =
      det2 Vca A + det2 A B + det2 B Vbc + det2 Vbc Vca := by
    rw [doubleAreaRow_eq_sum_rowVert]
    have hrv_m1 : rowVert K α (-1) = Vca := by
      have h1 : (-1 : ℤ) + 4 = 3 := by norm_num
      have := rowVert_add_four K α (-1)
      rw [h1] at this
      rw [← this]
      unfold rowVert
      have h31 : (3 : ℤ) + 1 = 4 := by norm_num
      rw [h31, hθ3, hθ4, interPt_add_two_pi_right]
    have hrv0 : rowVert K α 0 = A := by
      unfold rowVert; have h : (0 : ℤ) + 1 = 1 := rfl; rw [h, hθ0, hθ1]
    have hrv1 : rowVert K α 1 = B := by
      unfold rowVert; have h : (1 : ℤ) + 1 = 2 := rfl; rw [h, hθ1, hθ2]
    have hrv2 : rowVert K α 2 = Vbc := by
      unfold rowVert; have h : (2 : ℤ) + 1 = 3 := rfl; rw [h, hθ2, hθ3]
    have hrv3 : rowVert K α 3 = Vca := by
      unfold rowVert; have h : (3 : ℤ) + 1 = 4 := rfl; rw [h, hθ3, hθ4, interPt_add_two_pi_right]
    rw [hrv_m1, hrv0, hrv1, hrv2, hrv3]
  have hcol_a : det2 Vca A + det2 A Vab = det2 Vca Vab :=
    collinear_det2_add
      ((dot2_unitVec_interPt_right K hsin_ac).trans (dot2_unitVec_interPt_left K (ne_of_gt hsin_ga)).symm)
      ((dot2_unitVec_interPt_right K hsin_ac).trans (dot2_unitVec_interPt_left K (ne_of_gt hsin_ba)).symm)
  have hcol_b : det2 Vab B + det2 B Vbc = det2 Vab Vbc :=
    collinear_det2_add
      ((dot2_unitVec_interPt_right K (ne_of_gt hsin_ba)).trans (dot2_unitVec_interPt_right K (ne_of_gt hsin_bg)).symm)
      ((dot2_unitVec_interPt_right K (ne_of_gt hsin_ba)).trans (dot2_unitVec_interPt_left K (ne_of_gt hsin_cb)).symm)
  have hdiff : doubleAreaTri K a b c - doubleAreaRow K α = det2 (Vab - A) (B - Vab) := by
    rw [harea_α]; unfold doubleAreaTri
    have halg : det2 A Vab + det2 Vab B - det2 A B = det2 (Vab - A) (B - Vab) := by
      unfold det2; simp; ring
    linarith only [hcol_a, hcol_b, halg]
  set s : ℝ := dot2 (tanVec a) (Vab - A)
  set t : ℝ := dot2 (tanVec b) (B - Vab)
  have hVA : Vab - A = s • tanVec a :=
    rl_sub_eq_tanVec_smul
      ((dot2_unitVec_interPt_left K (ne_of_gt hsin_ga)).trans
        (dot2_unitVec_interPt_left K (ne_of_gt hsin_ba)).symm)
  have hBV : B - Vab = t • tanVec b :=
    rl_sub_eq_tanVec_smul
      ((dot2_unitVec_interPt_right K (ne_of_gt hsin_ba)).trans
        (dot2_unitVec_interPt_right K (ne_of_gt hsin_bg)).symm)
  have hs_pos : 0 < s := by
    have h1 : dot2 (unitVec γ) (Vab - A) = s * Real.sin (γ - a) := by
      rw [hVA, dot2_smul_right, dot2_comm, rl_dot2_tanVec_unitVec_diff]
    rw [dot2_sub_right, dot2_unitVec_interPt_right K (ne_of_gt hsin_ga)] at h1
    exact pos_of_mul_pos_left (h1 ▸ sub_pos.mpr hmarg) (le_of_lt hsin_ga)
  have ht_pos : 0 < t := by
    have h1 : dot2 (unitVec γ) (B - Vab) = -t * Real.sin (b - γ) := by
      rw [hBV, dot2_smul_right, dot2_comm, rl_dot2_tanVec_unitVec_diff]
      have : Real.sin (γ - b) = -Real.sin (b - γ) := by rw [← Real.sin_neg]; ring_nf
      rw [this]; ring
    rw [dot2_sub_right, dot2_unitVec_interPt_left K (ne_of_gt hsin_bg)] at h1
    have h2 : t * Real.sin (b - γ) = dot2 (unitVec γ) Vab - suppFun K (unitVec γ) := by
      linarith only [h1]
    exact pos_of_mul_pos_left (h2 ▸ sub_pos.mpr hmarg) (le_of_lt hsin_bg)
  have hdet_pos : 0 < det2 (Vab - A) (B - Vab) := by
    rw [hVA, hBV, det2_smul_left, det2_smul_right, rl_det2_tanVec_tanVec]
    exact mul_pos hs_pos (mul_pos ht_pos hsin_ba)
  linarith only [hOpt α, hdiff, hdet_pos]

/-- When `area K < qVal K`, no enclosing triangle can achieve area `≤ qVal K`. -/
lemma no_optimal_triangle {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α : PreRow, 2 * qVal K ≤ doubleAreaRow K α)
    {a b c : ℝ} (hab : 0 < b - a) (hab' : b - a < Real.pi)
    (hbc : 0 < c - b) (hbc' : c - b < Real.pi)
    (hca : 0 < a + 2 * Real.pi - c) (hca' : a + 2 * Real.pi - c < Real.pi) :
    2 * qVal K < doubleAreaTri K a b c := by
  by_cases h1 : interPt K a b ∈ K
  · by_cases h2 : interPt K b c ∈ K
    · by_cases h3 : interPt K c a ∈ K
      · exfalso
        have hsub1 := triangle_encloses_K hK hab hab' hbc hbc' hca hca'
        have hsub2 : convexHull ℝ ({interPt K a b, interPt K b c, interPt K c a} : Set Pt) ⊆ K :=
          convexHull_min (by
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3) hK.convex
        have heqK : convexHull ℝ ({interPt K a b, interPt K b c, interPt K c a} : Set Pt) = K :=
          Set.Subset.antisymm hsub2 hsub1
        let q : Fin 4 → Pt := ![interPt K a b, interPt K b c, interPt K c a, interPt K c a]
        have hrange : Set.range q = ({interPt K a b, interPt K b c, interPt K c a} : Set Pt) := by
          ext x
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        have hq_le : qVal K ≤ area K := by
          unfold qVal
          apply csInf_le
          · refine ⟨0, ?_⟩
            rintro _ ⟨_, _, rfl⟩
            unfold area; exact ENNReal.toReal_nonneg
          · exact ⟨q, by rw [hrange, heqK], by rw [hrange, heqK]⟩
        linarith only [hArea, hq_le]
      · rw [← doubleAreaTri_cycle K a b c, ← doubleAreaTri_cycle K b c (a + 2 * Real.pi)]
        have hVca : interPt K c (a + 2 * Real.pi) ∉ K := by
          rwa [interPt_add_two_pi_right]
        exact cut_triangle_corner_lt hK hOpt hca hca' (by linarith only [hab])
          (by linarith only [hab']) (by linarith only [hbc]) (by linarith only [hbc']) hVca
    · rw [← doubleAreaTri_cycle K a b c]
      exact cut_triangle_corner_lt hK hOpt hbc hbc' hca hca'
        (by linarith only [hab]) (by linarith only [hab']) h2
  · exact cut_triangle_corner_lt hK hOpt hab hab' hbc hbc' hca hca' h1

/-- Every side of an optimal row has strictly positive length when `area K < qVal K`. -/
lemma sideLen_pos_of_isOptRow {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : PreRow} (hα : IsOptRow K α) (i : ℤ) :
    0 < sideLen K α i := by
  by_contra h
  push Not at h
  have hlen0 : sideLen K α i = 0 := le_antisymm h (sideLen_nonneg hK α i)
  have hV_eq : rowVert K α i = rowVert K α (i - 1) := by
    have := rowVert_sub_prev_eq_sideLen_smul K α i
    rw [hlen0, zero_smul, sub_eq_zero] at this
    exact this
  set V : Pt := rowVert K α i
  have hVm1 : V ∈ suppLine K (α.θ (i - 1)) := by
    rw [hV_eq]; exact rowVert_mem_suppLine_left K α (i - 1)
  have hV0 : V ∈ suppLine K (α.θ i) := rowVert_mem_suppLine_left K α i
  have hV1 : V ∈ suppLine K (α.θ (i + 1)) :=
    interPt_mem_suppLine_right K (α.step_sin_ne_zero i)
  -- Show `α.θ (i + 1) - α.θ (i - 1) < π`
  have hspan_lt_pi : α.θ (i + 1) - α.θ (i - 1) < Real.pi := by
    by_contra hge
    push Not at hge
    have hlt2pi : α.θ (i + 1) - α.θ (i - 1) < 2 * Real.pi := by
      linarith only [α.prev_step_lt_pi i, α.step_lt_pi i]
    have hsin_nonpos : Real.sin (α.θ (i + 1) - α.θ (i - 1)) ≤ 0 := by
      have h1 : 0 ≤ (α.θ (i + 1) - α.θ (i - 1)) - Real.pi := by linarith only [hge]
      have h2 : (α.θ (i + 1) - α.θ (i - 1)) - Real.pi ≤ Real.pi := by linarith only [hlt2pi]
      have h3 : 0 ≤ Real.sin ((α.θ (i + 1) - α.θ (i - 1)) - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_sub_pi] at h3
      linarith only [h3]
    obtain ⟨x₀, r, hr, hmarg⟩ := rl_body_exists_strict_support_margin hK
    have hlin := rl_unitVec_linComb_three (α.θ (i - 1)) (α.θ i) (α.θ (i + 1))
    have hdot := congrArg (fun v => dot2 v (V - x₀)) hlin
    simp only [dot2_add_left, dot2_smul_left, dot2_sub_right] at hdot
    have hm1 : dot2 (unitVec (α.θ (i - 1))) V = suppFun K (unitVec (α.θ (i - 1))) := hVm1
    have hm0 : dot2 (unitVec (α.θ i)) V = suppFun K (unitVec (α.θ i)) := hV0
    have hm2 : dot2 (unitVec (α.θ (i + 1))) V = suppFun K (unitVec (α.θ (i + 1))) := hV1
    rw [hm1, hm0, hm2] at hdot
    have c1 : 0 < Real.sin (α.θ (i + 1) - α.θ i) := α.step_sin_pos i
    have c2 : 0 < Real.sin (α.θ i - α.θ (i - 1)) := α.prev_step_sin_pos i
    have p1 : 0 < Real.sin (α.θ (i + 1) - α.θ i) *
        (suppFun K (unitVec (α.θ (i - 1))) - dot2 (unitVec (α.θ (i - 1))) x₀) :=
      mul_pos c1 (lt_of_lt_of_le hr (hmarg _))
    have p2 : 0 < Real.sin (α.θ i - α.θ (i - 1)) *
        (suppFun K (unitVec (α.θ (i + 1))) - dot2 (unitVec (α.θ (i + 1))) x₀) :=
      mul_pos c2 (lt_of_lt_of_le hr (hmarg _))
    have p3 : Real.sin (α.θ (i + 1) - α.θ (i - 1)) *
        (suppFun K (unitVec (α.θ i)) - dot2 (unitVec (α.θ i)) x₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsin_nonpos (le_trans (le_of_lt hr) (hmarg _))
    linarith only [hdot, p1, p2, p3]
  have hspan_pos : 0 < α.θ (i + 1) - α.θ (i - 1) := by
    linarith only [α.prev_step_pos i, α.step_pos i]
  have hV_inter : V = interPt K (α.θ (i - 1)) (α.θ (i + 1)) :=
    eq_interPt_of_mem_suppLine K (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hspan_pos hspan_lt_pi))
      hVm1 hV1
  have h3_per : α.θ (i + 3) = α.θ (i - 1) + 2 * Real.pi := by
    have : i + 3 = (i - 1) + 4 := by ring
    rw [this, α.periodic]
  have hgap3_pos : 0 < α.θ (i - 1) + 2 * Real.pi - α.θ (i + 2) := by
    rw [← h3_per]
    have h := α.step_pos (i + 2)
    have h23 : i + 2 + 1 = i + 3 := by ring
    rwa [h23] at h
  have hgap3_lt : α.θ (i - 1) + 2 * Real.pi - α.θ (i + 2) < Real.pi := by
    rw [← h3_per]
    have h := α.step_lt_pi (i + 2)
    have h23 : i + 2 + 1 = i + 3 := by ring
    rwa [h23] at h
  have hgap2_pos : 0 < α.θ (i + 2) - α.θ (i + 1) := by
    have h := α.step_pos (i + 1)
    have h12 : i + 1 + 1 = i + 2 := by ring
    rwa [h12] at h
  have hgap2_lt : α.θ (i + 2) - α.θ (i + 1) < Real.pi := by
    have h := α.step_lt_pi (i + 1)
    have h12 : i + 1 + 1 = i + 2 := by ring
    rwa [h12] at h
  have htri_eq : doubleAreaRow K α = doubleAreaTri K (α.θ (i - 1)) (α.θ (i + 1)) (α.θ (i + 2)) := by
    rw [doubleAreaRow_eq_sum_from K α i, ← hV_eq]
    have hrv3 : rowVert K α (i + 3) = V := by
      have : i + 3 = (i - 1) + 4 := by ring
      rw [this, rowVert_add_four, ← hV_eq]
    have hrv2 : rowVert K α (i + 2) = interPt K (α.θ (i + 2)) (α.θ (i - 1)) := by
      unfold rowVert
      have h23 : i + 2 + 1 = i + 3 := by ring
      rw [h23, h3_per, interPt_add_two_pi_right]
    have hrv1 : rowVert K α (i + 1) = interPt K (α.θ (i + 1)) (α.θ (i + 2)) := by
      unfold rowVert
      have h12 : i + 1 + 1 = i + 2 := by ring
      rw [h12]
    rw [hrv3, hrv2, hrv1, det2_self, zero_add]
    change det2 V (interPt K (α.θ (i + 1)) (α.θ (i + 2))) +
      det2 (interPt K (α.θ (i + 1)) (α.θ (i + 2))) (interPt K (α.θ (i + 2)) (α.θ (i - 1))) +
      det2 (interPt K (α.θ (i + 2)) (α.θ (i - 1))) V = _
    rw [hV_inter]
    unfold doubleAreaTri; ring
  have hlt := no_optimal_triangle hK hArea hOpt hspan_pos hspan_lt_pi
    hgap2_pos hgap2_lt hgap3_pos hgap3_lt
  linarith only [hα.1, htri_eq, hlt]

lemma exists_rowVert_bound {K : Set Pt} (hK : Body K) :
    ∃ M : ℝ, 0 < M ∧ ∀ (α : PreRow), IsOptRow K α → ∀ i : ℤ,
      |(rowVert K α i).1| ≤ M ∧ |(rowVert K α i).2| ≤ M := by
  obtain ⟨R, hR, hbound⟩ := rl_body_exists_bound hK
  obtain ⟨x₀, r, hr, hmarg⟩ := rl_body_exists_strict_support_margin hK
  have hq : 0 < qVal K := rl_qVal_pos hK
  refine ⟨R + qVal K / r + 1, by positivity, fun α hα i => ?_⟩
  -- Reduce `i` modulo 4
  set rem : ℤ := i % 4
  set quot : ℤ := i / 4
  have hi_eq : i = rem + 4 * quot := (Int.emod_add_mul_ediv i 4).symm
  let j : Fin 4 := ⟨rem.toNat, by omega⟩
  have hj : (j : ℤ) = rem := by simp [j]; omega
  have hrv_eq : rowVert K α i = rowVert K α (j : ℤ) := by
    rw [hi_eq, rowVert_add_four_mul, ← hj]
  have hlen_le : sideLen K α (j : ℤ) ≤ 2 * qVal K / r := by
    have hsum := doubleAreaRow_eq_sum_sideLen_dist K α x₀
    have hterm_nonneg : ∀ k : Fin 4,
        0 ≤ (suppFun K (unitVec (α.θ (k : ℤ))) - dot2 (unitVec (α.θ (k : ℤ))) x₀) *
          sideLen K α (k : ℤ) := fun k =>
      mul_nonneg (le_trans (le_of_lt hr) (hmarg _)) (sideLen_nonneg hK α (k : ℤ))
    have hsingle : (suppFun K (unitVec (α.θ (j : ℤ))) - dot2 (unitVec (α.θ (j : ℤ))) x₀) *
        sideLen K α (j : ℤ) ≤ doubleAreaRow K α := by
      rw [hsum]
      exact Finset.single_le_sum (fun k _ => hterm_nonneg k) (Finset.mem_univ j)
    have hrmul : r * sideLen K α (j : ℤ) ≤ 2 * qVal K := by
      have hm := mul_le_mul_of_nonneg_right (hmarg (α.θ (j : ℤ))) (sideLen_nonneg hK α (j : ℤ))
      linarith only [hm, hsingle, hα.1]
    rw [le_div_iff₀ hr]; linarith only [hrmul]
  have hvert_eq : rowVert K α (j : ℤ) =
      midPt K α (j : ℤ) + (sideLen K α (j : ℤ) / 2) • tanVec (α.θ (j : ℤ)) := by
    have hsub := rowVert_sub_prev_eq_sideLen_smul K α (j : ℤ)
    have hmid : midPt K α (j : ℤ) = (1 / 2 : ℝ) • (rowVert K α ((j : ℤ) - 1) + rowVert K α (j : ℤ)) := by
      unfold midPt rowVert
      have h : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
      rw [h]
    rw [hmid]
    have h1 := congrArg Prod.fst hsub
    have h2 := congrArg Prod.snd hsub
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith only [h1]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith only [h2]
  have ⟨hm1, hm2⟩ := hbound (midPt K α (j : ℤ)) (hα.2 (j : ℤ))
  have hs0 : 0 ≤ sideLen K α (j : ℤ) / 2 := div_nonneg (sideLen_nonneg hK α (j : ℤ)) zero_le_two
  have hlen_half : sideLen K α (j : ℤ) / 2 ≤ qVal K / r := by
    rw [div_le_iff₀ two_pos]
    have hmul : 2 * qVal K / r = qVal K / r * 2 := by ring
    linarith only [hlen_le, hmul]
  rw [hrv_eq, hvert_eq]
  constructor
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, tanVec]
    have htri := abs_add_le (midPt K α (j : ℤ)).1 (sideLen K α (j : ℤ) / 2 * -Real.sin (α.θ (j : ℤ)))
    rw [abs_mul, abs_neg, abs_of_nonneg hs0] at htri
    have hbd := mul_le_of_le_one_right hs0 (Real.abs_sin_le_one (α.θ (j : ℤ)))
    linarith only [htri, hm1, hbd, hlen_half]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, tanVec]
    have htri := abs_add_le (midPt K α (j : ℤ)).2 (sideLen K α (j : ℤ) / 2 * Real.cos (α.θ (j : ℤ)))
    rw [abs_mul, abs_of_nonneg hs0] at htri
    have hbd := mul_le_of_le_one_right hs0 (Real.abs_cos_le_one (α.θ (j : ℤ)))
    linarith only [htri, hm2, hbd, hlen_half]

/-- Uniform upper angle gap: consecutive normal angles of any optimal row stay bounded away from `π`. -/
lemma exists_step_upper_gap {K : Set Pt} (hK : Body K) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (α : PreRow), IsOptRow K α → ∀ i : ℤ,
      α.θ (i + 1) - α.θ i ≤ Real.pi - δ₁ := by
  obtain ⟨M, hM, hvert⟩ := exists_rowVert_bound hK
  obtain ⟨x₀, r, hr, hmarg⟩ := rl_body_exists_strict_support_margin hK
  set B : ℝ := M + |x₀.1| + |x₀.2| + 1
  have hB : 0 < B := by positivity
  refine ⟨r / B, div_pos hr hB, fun α hα i => ?_⟩
  set a : ℝ := α.θ i
  set b : ℝ := α.θ (i + 1)
  set V : Pt := rowVert K α i
  set Δ : ℝ := Real.pi - (b - a)
  have hΔ_pos : 0 < Δ := sub_pos.mpr (α.step_lt_pi i)
  have hdot_ge : 2 * r ≤ dot2 (unitVec a + unitVec b) (V - x₀) := by
    rw [dot2_add_left, dot2_sub_right, dot2_sub_right]
    have hVa : dot2 (unitVec a) V = suppFun K (unitVec a) :=
      dot2_unitVec_interPt_left K (α.step_sin_ne_zero i)
    have hVb : dot2 (unitVec b) V = suppFun K (unitVec b) :=
      dot2_unitVec_interPt_right K (α.step_sin_ne_zero i)
    rw [hVa, hVb]
    linarith only [hmarg a, hmarg b]
  have hnorm_u : dot2 (unitVec a + unitVec b) (unitVec a + unitVec b) ≤ Δ ^ 2 := by
    have h1 : dot2 (unitVec a + unitVec b) (unitVec a + unitVec b) = 2 + 2 * Real.cos (b - a) := by
      rw [dot2_add_left, dot2_add_right, dot2_add_right, unitVec_dot_self, unitVec_dot_self,
        dot2_unitVec, dot2_comm (unitVec b), dot2_unitVec]; ring
    have hcos : Real.cos (b - a) = -Real.cos Δ := by
      have : b - a = Real.pi - Δ := by simp only [Δ]; ring
      rw [this, Real.cos_pi_sub]
    have hhalf : 1 - Real.cos Δ = 2 * (Real.sin (Δ / 2)) ^ 2 := by
      have h2 : Δ = Δ / 2 + Δ / 2 := by ring
      have hc := Real.cos_add (Δ / 2) (Δ / 2)
      rw [← h2] at hc
      have hcs := Real.sin_sq_add_cos_sq (Δ / 2)
      linarith only [hc, hcs]
    have hsin_le : Real.sin (Δ / 2) ≤ Δ / 2 := le_of_lt (Real.sin_lt (half_pos hΔ_pos))
    have hsin_nonneg : 0 ≤ Real.sin (Δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt (half_pos hΔ_pos))
        (by linarith only [α.step_pos i, Real.pi_pos])
    have hsq : (Real.sin (Δ / 2)) ^ 2 ≤ (Δ / 2) ^ 2 :=
      pow_le_pow_left₀ hsin_nonneg hsin_le 2
    rw [h1, hcos]; linarith only [hhalf, hsq]
  have hnorm_v : dot2 (V - x₀) (V - x₀) ≤ 2 * B ^ 2 := by
    have ⟨hV1, hV2⟩ := hvert α hα i
    have hB_eq : B = M + |x₀.1| + |x₀.2| + 1 := rfl
    have hd1 : |V.1 - x₀.1| ≤ B := by
      have := abs_sub V.1 x₀.1; linarith only [this, hV1, hB_eq, abs_nonneg x₀.2]
    have hd2 : |V.2 - x₀.2| ≤ B := by
      have := abs_sub V.2 x₀.2; linarith only [this, hV2, hB_eq, abs_nonneg x₀.1]
    have hsq1 : (V.1 - x₀.1) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have hsq2 : (V.2 - x₀.2) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
    change (V.1 - x₀.1) * (V.1 - x₀.1) + (V.2 - x₀.2) * (V.2 - x₀.2) ≤ 2 * B ^ 2
    linarith only [hsq1, hsq2]
  have hcs : (dot2 (unitVec a + unitVec b) (V - x₀)) ^ 2 ≤
      dot2 (unitVec a + unitVec b) (unitVec a + unitVec b) * dot2 (V - x₀) (V - x₀) := by
    set u := unitVec a + unitVec b
    set w := V - x₀
    unfold dot2
    nlinarith only [sq_nonneg (u.1 * w.2 - u.2 * w.1)]
  have hsq_ge : (2 * r) ^ 2 ≤ (dot2 (unitVec a + unitVec b) (V - x₀)) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hr]) hdot_ge 2
  have hprod_le : dot2 (unitVec a + unitVec b) (unitVec a + unitVec b) * dot2 (V - x₀) (V - x₀) ≤
      Δ ^ 2 * (2 * B ^ 2) :=
    mul_le_mul hnorm_u hnorm_v (rl_dot2_self_nonneg _) (sq_nonneg _)
  have hsq_final : (r / B) ^ 2 ≤ Δ ^ 2 := by
    have hB0 : B ≠ 0 := ne_of_gt hB
    have h1 : 4 * r ^ 2 ≤ 2 * (Δ * B) ^ 2 := by linarith only [hsq_ge, hcs, hprod_le]
    have h2 : r ^ 2 ≤ (Δ * B) ^ 2 := by nlinarith only [h1]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hB)]
    linarith only [h2]
  have hrB_le : r / B ≤ Δ := by
    nlinarith only [hsq_final, div_pos hr hB, hΔ_pos]
  linarith only [hrB_le]

/-- Order interval of optimal rows between `θ₀` and `shiftRow θ₀`. -/
def OptInterval (K : Set Pt) (θ₀ : PreRow) : Set PreRow :=
  { α : PreRow | IsOptRow K α ∧ θ₀ ≤ α ∧ α ≤ shiftRow θ₀ }

/-- Compactness of `OptInterval K θ₀` given a uniform angle gap `ε > 0`. -/
lemma isCompact_optInterval_of_angle_gap {K : Set Pt} (hK : Body K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    (θ₀ : PreRow) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ α ∈ OptInterval K θ₀, ∀ i : ℤ,
      ε ≤ α.θ (i + 1) - α.θ i ∧ α.θ (i + 1) - α.θ i ≤ Real.pi - ε) :
    IsCompact (OptInterval K θ₀) := by
  rw [PreRow.isEmbedding_toFin4.isCompact_iff]
  set S : Set (Fin 4 → ℝ) := PreRow.toFin4 '' OptInterval K θ₀
  set Box : Set (Fin 4 → ℝ) :=
    Set.pi Set.univ (fun i : Fin 4 => Set.Icc (θ₀.θ (i : ℤ)) ((shiftRow θ₀).θ (i : ℤ)))
  have hBox_comp : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hS_sub : S ⊆ Box := by
    rintro _ ⟨α, hα, rfl⟩ i _
    exact ⟨hα.2.1 (i : ℤ), hα.2.2 (i : ℤ)⟩
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u w hu htend
    have hpick : ∀ n, ∃ α ∈ OptInterval K θ₀, PreRow.toFin4 α = u n := fun n => hu n
    choose α hα hα_eq using hpick
    have ht : ∀ i : Fin 4, Filter.Tendsto (fun n => (α n).θ (i : ℤ)) Filter.atTop (nhds (w i)) := by
      intro i
      have h1 := (continuous_apply i).continuousAt.tendsto.comp htend
      simpa [Function.comp_def, ← hα_eq, PreRow.toFin4] using h1
    have hle_lim : ∀ (f g : ℕ → ℝ) (a b : ℝ),
        Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto g Filter.atTop (nhds b) →
        (∀ n, f n ≤ g n) → a ≤ b := fun f g a b hf hg hfg => le_of_tendsto_of_tendsto hf hg (.of_forall hfg)
    have h01 : ε ≤ w 1 - w 0 ∧ w 1 - w 0 ≤ Real.pi - ε :=
      ⟨hle_lim _ _ _ _ tendsto_const_nhds ((ht 1).sub (ht 0)) (fun n => (hgap (α n) (hα n) 0).1),
       hle_lim _ _ _ _ ((ht 1).sub (ht 0)) tendsto_const_nhds (fun n => (hgap (α n) (hα n) 0).2)⟩
    have h12 : ε ≤ w 2 - w 1 ∧ w 2 - w 1 ≤ Real.pi - ε :=
      ⟨hle_lim _ _ _ _ tendsto_const_nhds ((ht 2).sub (ht 1)) (fun n => (hgap (α n) (hα n) 1).1),
       hle_lim _ _ _ _ ((ht 2).sub (ht 1)) tendsto_const_nhds (fun n => (hgap (α n) (hα n) 1).2)⟩
    have h23 : ε ≤ w 3 - w 2 ∧ w 3 - w 2 ≤ Real.pi - ε :=
      ⟨hle_lim _ _ _ _ tendsto_const_nhds ((ht 3).sub (ht 2)) (fun n => (hgap (α n) (hα n) 2).1),
       hle_lim _ _ _ _ ((ht 3).sub (ht 2)) tendsto_const_nhds (fun n => (hgap (α n) (hα n) 2).2)⟩
    have h30 : ε ≤ w 0 + 2 * Real.pi - w 3 ∧ w 0 + 2 * Real.pi - w 3 ≤ Real.pi - ε := by
      have ht4 : Filter.Tendsto (fun n => (α n).θ 4 - (α n).θ 3) Filter.atTop
          (nhds (w 0 + 2 * Real.pi - w 3)) := by
        have h4 : ∀ n, (α n).θ 4 = (α n).θ 0 + 2 * Real.pi := fun n => by
          have h40 : (4 : ℤ) = 0 + 4 := by norm_num
          rw [h40, (α n).periodic]
        simp only [h4]
        exact ((ht 0).add tendsto_const_nhds).sub (ht 3)
      exact ⟨hle_lim _ _ _ _ tendsto_const_nhds ht4 (fun n => (hgap (α n) (hα n) 3).1),
        hle_lim _ _ _ _ ht4 tendsto_const_nhds (fun n => (hgap (α n) (hα n) 3).2)⟩
    let β : PreRow := PreRow.ofFin4 w
      (by linarith only [hε, h01.1]) (by linarith only [hε, h01.2])
      (by linarith only [hε, h12.1]) (by linarith only [hε, h12.2])
      (by linarith only [hε, h23.1]) (by linarith only [hε, h23.2])
      (by linarith only [hε, h30.1]) (by linarith only [hε, h30.2])
    have hβ_fin : PreRow.toFin4 β = w := PreRow.toFin4_ofFin4 w _ _ _ _ _ _ _ _
    have hα_tend : Filter.Tendsto α Filter.atTop (nhds β) := by
      rw [PreRow.isInducing_toFin4.tendsto_nhds_iff, hβ_fin]
      simpa [Function.comp_def, hα_eq] using htend
    have harea_β : doubleAreaRow K β = 2 * qVal K := by
      have htA := (continuous_doubleAreaRow hK).continuousAt.tendsto.comp hα_tend
      have hconst : (fun n => doubleAreaRow K (α n)) = fun _ => 2 * qVal K :=
        funext (fun n => (hα n).1.1)
      rw [Function.comp_def, hconst] at htA
      exact tendsto_nhds_unique htA tendsto_const_nhds
    have hlo : θ₀ ≤ β := by
      rw [PreRow.le_iff_fin4]
      intro i
      change θ₀.θ (i : ℤ) ≤ PreRow.toFin4 β i
      rw [hβ_fin]
      exact hle_lim _ _ _ _ tendsto_const_nhds (ht i) (fun n => (hα n).2.1 (i : ℤ))
    have hhi : β ≤ shiftRow θ₀ := by
      rw [PreRow.le_iff_fin4]
      intro i
      change PreRow.toFin4 β i ≤ (shiftRow θ₀).θ (i : ℤ)
      rw [hβ_fin]
      exact hle_lim _ _ _ _ (ht i) tendsto_const_nhds (fun n => (hα n).2.2 (i : ℤ))
    exact ⟨β, ⟨isOptRow_of_doubleAreaRow_eq hK hOpt harea_β, hlo, hhi⟩, hβ_fin⟩
  exact hBox_comp.of_isClosed_subset hS_closed hS_sub

private lemma rl_tendsto_interPt {K : Set Pt} (hK : Body K) {f g : ℕ → ℝ} {a b : ℝ}
    (hs : Real.sin (b - a) ≠ 0)
    (hf : Filter.Tendsto f Filter.atTop (nhds a))
    (hg : Filter.Tendsto g Filter.atTop (nhds b)) :
    Filter.Tendsto (fun n => interPt K (f n) (g n)) Filter.atTop (nhds (interPt K a b)) := by
  unfold interPt
  have h1 : Filter.Tendsto (fun n => suppFun K (unitVec (f n))) Filter.atTop
      (nhds (suppFun K (unitVec a))) :=
    ((rl_continuous_suppFun_unitVec hK).tendsto a).comp hf
  have h2 : Filter.Tendsto (fun n => suppFun K (unitVec (g n))) Filter.atTop
      (nhds (suppFun K (unitVec b))) :=
    ((rl_continuous_suppFun_unitVec hK).tendsto b).comp hg
  have hcf : Filter.Tendsto (fun n => Real.cos (f n)) Filter.atTop (nhds (Real.cos a)) :=
    (Real.continuous_cos.tendsto a).comp hf
  have hcg : Filter.Tendsto (fun n => Real.cos (g n)) Filter.atTop (nhds (Real.cos b)) :=
    (Real.continuous_cos.tendsto b).comp hg
  have hsf : Filter.Tendsto (fun n => Real.sin (f n)) Filter.atTop (nhds (Real.sin a)) :=
    (Real.continuous_sin.tendsto a).comp hf
  have hsg : Filter.Tendsto (fun n => Real.sin (g n)) Filter.atTop (nhds (Real.sin b)) :=
    (Real.continuous_sin.tendsto b).comp hg
  have hden : Filter.Tendsto (fun n => Real.sin (g n - f n)) Filter.atTop (nhds (Real.sin (b - a))) :=
    (Real.continuous_sin.tendsto (b - a)).comp (hg.sub hf)
  exact (((h1.mul hsg).sub (h2.mul hsf)).div hden hs).prodMk_nhds
    (((hcf.mul h2).sub (hcg.mul h1)).div hden hs)

private lemma rl_tendsto_det2 {f g : ℕ → Pt} {p q : Pt}
    (hf : Filter.Tendsto f Filter.atTop (nhds p))
    (hg : Filter.Tendsto g Filter.atTop (nhds q)) :
    Filter.Tendsto (fun n => det2 (f n) (g n)) Filter.atTop (nhds (det2 p q)) := by
  unfold det2
  have hf1 : Filter.Tendsto (fun n => (f n).1) Filter.atTop (nhds p.1) :=
    (continuous_fst.tendsto p).comp hf
  have hf2 : Filter.Tendsto (fun n => (f n).2) Filter.atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hf
  have hg1 : Filter.Tendsto (fun n => (g n).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hg
  have hg2 : Filter.Tendsto (fun n => (g n).2) Filter.atTop (nhds q.2) :=
    (continuous_snd.tendsto q).comp hg
  exact (hf1.mul hg2).sub (hf2.mul hg1)

private lemma rl_tendsto_dot2_unitVec {f : ℕ → ℝ} {g : ℕ → Pt} {a : ℝ} {W : Pt}
    (hf : Filter.Tendsto f Filter.atTop (nhds a))
    (hg : Filter.Tendsto g Filter.atTop (nhds W)) :
    Filter.Tendsto (fun n => dot2 (unitVec (f n)) (g n)) Filter.atTop
      (nhds (dot2 (unitVec a) W)) := by
  unfold dot2 unitVec
  have hcos : Filter.Tendsto (fun n => Real.cos (f n)) Filter.atTop (nhds (Real.cos a)) :=
    (Real.continuous_cos.tendsto a).comp hf
  have hsin : Filter.Tendsto (fun n => Real.sin (f n)) Filter.atTop (nhds (Real.sin a)) :=
    (Real.continuous_sin.tendsto a).comp hf
  have hg1 : Filter.Tendsto (fun n => (g n).1) Filter.atTop (nhds W.1) :=
    (continuous_fst.tendsto W).comp hg
  have hg2 : Filter.Tendsto (fun n => (g n).2) Filter.atTop (nhds W.2) :=
    (continuous_snd.tendsto W).comp hg
  exact (hcos.mul hg1).add (hsin.mul hg2)

private lemma rl_tendsto_doubleAreaRow_four {K : Set Pt} {β : ℕ → PreRow} {V0 V1 V2 V3 : Pt}
    (h0 : Filter.Tendsto (fun n => rowVert K (β n) (-1)) Filter.atTop (nhds V3))
    (h1 : Filter.Tendsto (fun n => rowVert K (β n) 0) Filter.atTop (nhds V0))
    (h2 : Filter.Tendsto (fun n => rowVert K (β n) 1) Filter.atTop (nhds V1))
    (h3 : Filter.Tendsto (fun n => rowVert K (β n) 2) Filter.atTop (nhds V2))
    (h4 : Filter.Tendsto (fun n => rowVert K (β n) 3) Filter.atTop (nhds V3)) :
    Filter.Tendsto (fun n => doubleAreaRow K (β n)) Filter.atTop
      (nhds (det2 V3 V0 + det2 V0 V1 + det2 V1 V2 + det2 V2 V3)) := by
  have hfun : (fun n => doubleAreaRow K (β n)) = fun n =>
      det2 (rowVert K (β n) (-1)) (rowVert K (β n) 0) +
      det2 (rowVert K (β n) 0) (rowVert K (β n) 1) +
      det2 (rowVert K (β n) 1) (rowVert K (β n) 2) +
      det2 (rowVert K (β n) 2) (rowVert K (β n) 3) :=
    funext fun n => doubleAreaRow_eq_sum_rowVert K (β n)
  rw [hfun]
  exact (((rl_tendsto_det2 h0 h1).add (rl_tendsto_det2 h1 h2)).add
    (rl_tendsto_det2 h2 h3)).add (rl_tendsto_det2 h3 h4)

/-- Auxiliary: a sequence of optimal rows cannot converge to 4 angles with a zero consecutive gap
    when `area K < qVal K`. -/
private lemma optRow_seq_no_zero_step {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    {α : ℕ → PreRow} (hα : ∀ n, IsOptRow K (α n))
    {w : Fin 4 → ℝ} (ht : ∀ i : Fin 4, Filter.Tendsto (fun n => (α n).θ (i : ℤ)) Filter.atTop (nhds (w i)))
    (_h01_lt : w 1 - w 0 < Real.pi) (h12_lt : w 2 - w 1 < Real.pi)
    (h23_lt : w 3 - w 2 < Real.pi) (h30_lt : w 0 + 2 * Real.pi - w 3 < Real.pi)
    (h01_eq : w 1 = w 0) : False := by
  have h12_nonneg : 0 ≤ w 2 - w 1 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((ht 2).sub (ht 1))
      (.of_forall fun n => le_of_lt ((α n).step_pos 1))
  have h23_nonneg : 0 ≤ w 3 - w 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((ht 3).sub (ht 2))
      (.of_forall fun n => le_of_lt ((α n).step_pos 2))
  have h30_nonneg : 0 ≤ w 0 + 2 * Real.pi - w 3 := by
    have ht4 : Filter.Tendsto (fun n => (α n).θ 4 - (α n).θ 3) Filter.atTop
        (nhds (w 0 + 2 * Real.pi - w 3)) := by
      have h4 : ∀ n, (α n).θ 4 = (α n).θ 0 + 2 * Real.pi := fun n => by
        have h40 : (4 : ℤ) = 0 + 4 := by norm_num
        rw [h40, (α n).periodic]
      simp only [h4]; exact ((ht 0).add tendsto_const_nhds).sub (ht 3)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht4
      (.of_forall fun n => le_of_lt ((α n).step_pos 3))
  have h12_pos : 0 < w 2 - w 1 := by
    by_contra h; push Not at h; linarith only [h, h01_eq, h23_lt, h30_lt]
  have h23_pos : 0 < w 3 - w 2 := by
    by_contra h; push Not at h; linarith only [h, h01_eq, h12_lt, h30_lt]
  have h30_pos : 0 < w 0 + 2 * Real.pi - w 3 := by
    by_contra h; push Not at h; linarith only [h, h01_eq, h12_lt, h23_lt]
  obtain ⟨M, _, hvert⟩ := exists_rowVert_bound hK
  set Box : Set Pt := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hBox_comp : IsCompact Box := isCompact_Icc.prod isCompact_Icc
  have hrv0_mem : ∀ n, rowVert K (α n) 0 ∈ Box := fun n => by
    have ⟨h1, h2⟩ := hvert (α n) (hα n) 0
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  obtain ⟨W, _, φ, hφ_mono, hW_tend0⟩ := hBox_comp.tendsto_subseq hrv0_mem
  have hW_tend : Filter.Tendsto (fun n => rowVert K (α (φ n)) 0) Filter.atTop (nhds W) := hW_tend0
  have ht_sub : ∀ i : Fin 4,
      Filter.Tendsto (fun n => (α (φ n)).θ (i : ℤ)) Filter.atTop (nhds (w i)) :=
    fun i => (ht i).comp hφ_mono.tendsto_atTop
  have hW_supp : W ∈ suppLine K (w 1) := by
    have ht1_sub : Filter.Tendsto (fun n => (α (φ n)).θ 1) Filter.atTop (nhds (w 1)) := ht_sub 1
    have hL := rl_tendsto_dot2_unitVec ht1_sub hW_tend
    have hR : Filter.Tendsto (fun n => suppFun K (unitVec ((α (φ n)).θ 1)))
        Filter.atTop (nhds (suppFun K (unitVec (w 1)))) :=
      (rl_continuous_suppFun_unitVec hK).continuousAt.tendsto.comp ht1_sub
    have heq : (fun n => dot2 (unitVec ((α (φ n)).θ 1)) (rowVert K (α (φ n)) 0)) =
        fun n => suppFun K (unitVec ((α (φ n)).θ 1)) := funext fun n => by
      have h : rowVert K (α (φ n)) (1 - 1) ∈ suppLine K ((α (φ n)).θ 1) :=
        rowVert_prev_mem_suppLine K (α (φ n)) 1
      norm_num at h; exact h
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  have hsin12 : Real.sin (w 2 - w 1) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h12_pos h12_lt)
  have hsin23 : Real.sin (w 3 - w 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h23_pos h23_lt)
  have hsin30 : Real.sin (w 0 + 2 * Real.pi - w 3) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h30_pos h30_lt)
  have hsin31 : Real.sin (w 1 - w 3) ≠ 0 := by
    have h1 : 0 < Real.sin (w 1 + 2 * Real.pi - w 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [h01_eq, h30_pos])
        (by linarith only [h01_eq, h30_lt])
    have h2 : w 1 + 2 * Real.pi - w 3 = (w 1 - w 3) + 2 * Real.pi := by ring
    rw [h2, Real.sin_add_two_pi] at h1
    exact ne_of_gt h1
  have hV1_tend : Filter.Tendsto (fun n => rowVert K (α (φ n)) 1) Filter.atTop
      (nhds (interPt K (w 1) (w 2))) := by
    have hfun : (fun n => rowVert K (α (φ n)) 1) =
        fun n => interPt K ((α (φ n)).θ 1) ((α (φ n)).θ 2) := funext fun n => by
      unfold rowVert; norm_num
    rw [hfun]; exact rl_tendsto_interPt hK hsin12 (ht_sub 1) (ht_sub 2)
  have hV2_tend : Filter.Tendsto (fun n => rowVert K (α (φ n)) 2) Filter.atTop
      (nhds (interPt K (w 2) (w 3))) := by
    have hfun : (fun n => rowVert K (α (φ n)) 2) =
        fun n => interPt K ((α (φ n)).θ 2) ((α (φ n)).θ 3) := funext fun n => by
      unfold rowVert; norm_num
    rw [hfun]; exact rl_tendsto_interPt hK hsin23 (ht_sub 2) (ht_sub 3)
  have hV3_tend : Filter.Tendsto (fun n => rowVert K (α (φ n)) (-1)) Filter.atTop
      (nhds (interPt K (w 3) (w 1))) := by
    have ht4 : Filter.Tendsto (fun n => (α (φ n)).θ 4) Filter.atTop (nhds (w 0 + 2 * Real.pi)) := by
      have h4 : ∀ n, (α (φ n)).θ 4 = (α (φ n)).θ 0 + 2 * Real.pi := fun n => by
        have h40 : (4 : ℤ) = 0 + 4 := by norm_num
        rw [h40, (α (φ n)).periodic]
      simp only [h4]; exact (ht_sub 0).add tendsto_const_nhds
    have hlim : interPt K (w 3) (w 0 + 2 * Real.pi) = interPt K (w 3) (w 1) := by
      rw [interPt_add_two_pi_right, h01_eq]
    have hfun : (fun n => rowVert K (α (φ n)) (-1)) =
        fun n => interPt K ((α (φ n)).θ 3) ((α (φ n)).θ 4) := funext fun n => by
      have h1 : (-1 : ℤ) + 4 = 3 := by norm_num
      have := rowVert_add_four K (α (φ n)) (-1)
      rw [h1] at this; rw [← this]; unfold rowVert; norm_num
    rw [hfun, ← hlim]
    exact rl_tendsto_interPt hK hsin30 (ht_sub 3) ht4
  have hV3'_tend : Filter.Tendsto (fun n => rowVert K (α (φ n)) 3) Filter.atTop
      (nhds (interPt K (w 3) (w 1))) := by
    have hfun : (fun n => rowVert K (α (φ n)) 3) = fun n => rowVert K (α (φ n)) (-1) :=
      funext fun n => by
        have h31 : (3 : ℤ) = (-1) + 4 := by norm_num
        rw [h31, rowVert_add_four]
    rw [hfun]; exact hV3_tend
  have hsum_tend := rl_tendsto_doubleAreaRow_four (β := fun n => α (φ n))
    hV3_tend hW_tend hV1_tend hV2_tend hV3'_tend
  have hconst : (fun n => doubleAreaRow K (α (φ n))) = fun _ => 2 * qVal K :=
    funext fun n => (hα (φ n)).1
  rw [hconst] at hsum_tend
  have hlim_eq := tendsto_nhds_unique tendsto_const_nhds hsum_tend
  have hcol : det2 (interPt K (w 3) (w 1)) W + det2 W (interPt K (w 1) (w 2)) =
      det2 (interPt K (w 3) (w 1)) (interPt K (w 1) (w 2)) :=
    collinear_det2_add
      ((dot2_unitVec_interPt_right K hsin31).trans hW_supp.symm)
      ((dot2_unitVec_interPt_right K hsin31).trans (dot2_unitVec_interPt_left K hsin12).symm)
  have htri_eq : 2 * qVal K = doubleAreaTri K (w 1) (w 2) (w 3) := by
    unfold doubleAreaTri
    rw [hlim_eq, hcol]
  have hlt := no_optimal_triangle hK hArea hOpt h12_pos h12_lt h23_pos h23_lt
    (by linarith only [h01_eq, h30_pos]) (by linarith only [h01_eq, h30_lt])
  linarith only [htri_eq, hlt]

/-- Compactness of `OptInterval K θ₀` directly from `Body K`, `area K < qVal K`, and optimality. -/
lemma isCompact_optInterval {K : Set Pt} (hK : Body K)
    (hArea : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    (θ₀ : PreRow) :
    IsCompact (OptInterval K θ₀) := by
  obtain ⟨δ₁, hδ₁, hupper⟩ := exists_step_upper_gap hK
  rw [PreRow.isEmbedding_toFin4.isCompact_iff]
  set S : Set (Fin 4 → ℝ) := PreRow.toFin4 '' OptInterval K θ₀
  set Box : Set (Fin 4 → ℝ) :=
    Set.pi Set.univ (fun i : Fin 4 => Set.Icc (θ₀.θ (i : ℤ)) ((shiftRow θ₀).θ (i : ℤ)))
  have hBox_comp : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hS_sub : S ⊆ Box := by
    rintro _ ⟨α, hα, rfl⟩ i _
    exact ⟨hα.2.1 (i : ℤ), hα.2.2 (i : ℤ)⟩
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro u w hu htend
    have hpick : ∀ n, ∃ α ∈ OptInterval K θ₀, PreRow.toFin4 α = u n := fun n => hu n
    choose α hα hα_eq using hpick
    have ht : ∀ i : Fin 4, Filter.Tendsto (fun n => (α n).θ (i : ℤ)) Filter.atTop (nhds (w i)) := by
      intro i
      have h1 := (continuous_apply i).continuousAt.tendsto.comp htend
      simpa [Function.comp_def, ← hα_eq, PreRow.toFin4] using h1
    have ht4 : Filter.Tendsto (fun n => (α n).θ 4 - (α n).θ 3) Filter.atTop
        (nhds (w 0 + 2 * Real.pi - w 3)) := by
      have h4 : ∀ n, (α n).θ 4 = (α n).θ 0 + 2 * Real.pi := fun n => by
        have h40 : (4 : ℤ) = 0 + 4 := by norm_num
        rw [h40, (α n).periodic]
      simp only [h4]; exact ((ht 0).add tendsto_const_nhds).sub (ht 3)
    have h01_nonneg : 0 ≤ w 1 - w 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ((ht 1).sub (ht 0))
        (.of_forall fun n => le_of_lt ((α n).step_pos 0))
    have h12_nonneg : 0 ≤ w 2 - w 1 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ((ht 2).sub (ht 1))
        (.of_forall fun n => le_of_lt ((α n).step_pos 1))
    have h23_nonneg : 0 ≤ w 3 - w 2 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ((ht 3).sub (ht 2))
        (.of_forall fun n => le_of_lt ((α n).step_pos 2))
    have h30_nonneg : 0 ≤ w 0 + 2 * Real.pi - w 3 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht4
        (.of_forall fun n => le_of_lt ((α n).step_pos 3))
    have h01_lt : w 1 - w 0 < Real.pi := by
      have hle := le_of_tendsto_of_tendsto ((ht 1).sub (ht 0)) tendsto_const_nhds
        (.of_forall fun n => hupper (α n) (hα n).1 0)
      linarith only [hle, hδ₁]
    have h12_lt : w 2 - w 1 < Real.pi := by
      have hle := le_of_tendsto_of_tendsto ((ht 2).sub (ht 1)) tendsto_const_nhds
        (.of_forall fun n => hupper (α n) (hα n).1 1)
      linarith only [hle, hδ₁]
    have h23_lt : w 3 - w 2 < Real.pi := by
      have hle := le_of_tendsto_of_tendsto ((ht 3).sub (ht 2)) tendsto_const_nhds
        (.of_forall fun n => hupper (α n) (hα n).1 2)
      linarith only [hle, hδ₁]
    have h30_lt : w 0 + 2 * Real.pi - w 3 < Real.pi := by
      have hle := le_of_tendsto_of_tendsto ht4 tendsto_const_nhds
        (.of_forall fun n => hupper (α n) (hα n).1 3)
      linarith only [hle, hδ₁]
    have h01_pos : 0 < w 1 - w 0 := by
      by_contra h; push Not at h
      exact optRow_seq_no_zero_step hK hArea hOpt (fun n => (hα n).1) ht
        h01_lt h12_lt h23_lt h30_lt (by linarith only [h, h01_nonneg])
    have h12_pos : 0 < w 2 - w 1 := by
      by_contra h; push Not at h
      let α1 : ℕ → PreRow := fun n => cyclicShiftRow 1 (α n)
      let w1 : Fin 4 → ℝ := ![w 1, w 2, w 3, w 0 + 2 * Real.pi]
      have ht1 : ∀ i : Fin 4, Filter.Tendsto (fun n => (α1 n).θ (i : ℤ)) Filter.atTop (nhds (w1 i)) := by
        intro i; fin_cases i
        · simpa [α1, w1, cyclicShiftRow] using ht 1
        · simpa [α1, w1, cyclicShiftRow] using ht 2
        · simpa [α1, w1, cyclicShiftRow] using ht 3
        · have hfun : (fun n => (α1 n).θ 3) = fun n => (α n).θ 0 + 2 * Real.pi := funext fun n => by
            dsimp only [α1, cyclicShiftRow]
            have h31 : (3 : ℤ) + 1 = 0 + 4 := by norm_num
            rw [h31, (α n).periodic]
          simpa [w1, hfun] using (ht 0).add tendsto_const_nhds
      exact optRow_seq_no_zero_step hK hArea hOpt (fun n => isOptRow_cyclicShiftRow 1 (hα n).1) ht1
        (by dsimp [w1]; exact h12_lt) (by dsimp [w1]; exact h23_lt)
        (by dsimp [w1]; exact h30_lt) (by dsimp [w1]; linarith only [h01_lt])
        (by dsimp [w1]; linarith only [h, h12_nonneg])
    have h23_pos : 0 < w 3 - w 2 := by
      by_contra h; push Not at h
      let α2 : ℕ → PreRow := fun n => cyclicShiftRow 2 (α n)
      let w2 : Fin 4 → ℝ := ![w 2, w 3, w 0 + 2 * Real.pi, w 1 + 2 * Real.pi]
      have ht2 : ∀ i : Fin 4, Filter.Tendsto (fun n => (α2 n).θ (i : ℤ)) Filter.atTop (nhds (w2 i)) := by
        intro i; fin_cases i
        · simpa [α2, w2, cyclicShiftRow] using ht 2
        · simpa [α2, w2, cyclicShiftRow] using ht 3
        · have hfun : (fun n => (α2 n).θ 2) = fun n => (α n).θ 0 + 2 * Real.pi := funext fun n => by
            dsimp only [α2, cyclicShiftRow]
            have h22 : (2 : ℤ) + 2 = 0 + 4 := by norm_num
            rw [h22, (α n).periodic]
          simpa [w2, hfun] using (ht 0).add tendsto_const_nhds
        · have hfun : (fun n => (α2 n).θ 3) = fun n => (α n).θ 1 + 2 * Real.pi := funext fun n => by
            dsimp only [α2, cyclicShiftRow]
            have h32 : (3 : ℤ) + 2 = 1 + 4 := by norm_num
            rw [h32, (α n).periodic]
          simpa [w2, hfun] using (ht 1).add tendsto_const_nhds
      exact optRow_seq_no_zero_step hK hArea hOpt (fun n => isOptRow_cyclicShiftRow 2 (hα n).1) ht2
        (by dsimp [w2]; exact h23_lt) (by dsimp [w2]; exact h30_lt)
        (by dsimp [w2]; linarith only [h01_lt])
        (by dsimp [w2]; linarith only [h12_lt])
        (by dsimp [w2]; linarith only [h, h23_nonneg])
    have h30_pos : 0 < w 0 + 2 * Real.pi - w 3 := by
      by_contra h; push Not at h
      let α3 : ℕ → PreRow := fun n => cyclicShiftRow 3 (α n)
      let w3 : Fin 4 → ℝ := ![w 3, w 0 + 2 * Real.pi, w 1 + 2 * Real.pi, w 2 + 2 * Real.pi]
      have ht3 : ∀ i : Fin 4, Filter.Tendsto (fun n => (α3 n).θ (i : ℤ)) Filter.atTop (nhds (w3 i)) := by
        intro i; fin_cases i
        · simpa [α3, w3, cyclicShiftRow] using ht 3
        · have hfun : (fun n => (α3 n).θ 1) = fun n => (α n).θ 0 + 2 * Real.pi := funext fun n => by
            dsimp only [α3, cyclicShiftRow]
            have h13 : (1 : ℤ) + 3 = 0 + 4 := by norm_num
            rw [h13, (α n).periodic]
          simpa [w3, hfun] using (ht 0).add tendsto_const_nhds
        · have hfun : (fun n => (α3 n).θ 2) = fun n => (α n).θ 1 + 2 * Real.pi := funext fun n => by
            dsimp only [α3, cyclicShiftRow]
            have h23' : (2 : ℤ) + 3 = 1 + 4 := by norm_num
            rw [h23', (α n).periodic]
          simpa [w3, hfun] using (ht 1).add tendsto_const_nhds
        · have hfun : (fun n => (α3 n).θ 3) = fun n => (α n).θ 2 + 2 * Real.pi := funext fun n => by
            dsimp only [α3, cyclicShiftRow]
            have h33 : (3 : ℤ) + 3 = 2 + 4 := by norm_num
            rw [h33, (α n).periodic]
          simpa [w3, hfun] using (ht 2).add tendsto_const_nhds
      exact optRow_seq_no_zero_step hK hArea hOpt (fun n => isOptRow_cyclicShiftRow 3 (hα n).1) ht3
        (by dsimp [w3]; exact h30_lt)
        (by dsimp [w3]; linarith only [h01_lt])
        (by dsimp [w3]; linarith only [h12_lt])
        (by dsimp [w3]; linarith only [h23_lt])
        (by dsimp [w3]; linarith only [h, h30_nonneg])
    let β : PreRow := PreRow.ofFin4 w h01_pos h01_lt h12_pos h12_lt h23_pos h23_lt h30_pos h30_lt
    have hβ_fin : PreRow.toFin4 β = w := PreRow.toFin4_ofFin4 w _ _ _ _ _ _ _ _
    have hα_tend : Filter.Tendsto α Filter.atTop (nhds β) := by
      rw [PreRow.isInducing_toFin4.tendsto_nhds_iff, hβ_fin]
      simpa [Function.comp_def, hα_eq] using htend
    have harea_β : doubleAreaRow K β = 2 * qVal K := by
      have htA := (continuous_doubleAreaRow hK).continuousAt.tendsto.comp hα_tend
      have hconst : (fun n => doubleAreaRow K (α n)) = fun _ => 2 * qVal K :=
        funext (fun n => (hα n).1.1)
      rw [Function.comp_def, hconst] at htA
      exact tendsto_nhds_unique htA tendsto_const_nhds
    have hlo : θ₀ ≤ β := by
      rw [PreRow.le_iff_fin4]; intro i
      change θ₀.θ (i : ℤ) ≤ PreRow.toFin4 β i; rw [hβ_fin]
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (ht i) (.of_forall fun n => (hα n).2.1 (i : ℤ))
    have hhi : β ≤ shiftRow θ₀ := by
      rw [PreRow.le_iff_fin4]; intro i
      change PreRow.toFin4 β i ≤ (shiftRow θ₀).θ (i : ℤ); rw [hβ_fin]
      exact le_of_tendsto_of_tendsto (ht i) tendsto_const_nhds (.of_forall fun n => (hα n).2.2 (i : ℤ))
    exact ⟨β, ⟨isOptRow_of_doubleAreaRow_eq hK hOpt harea_β, hlo, hhi⟩, hβ_fin⟩
  exact hBox_comp.of_isClosed_subset hS_closed hS_sub

/-- Zorn's lemma: existence of a maximal chain of optimal rows in `[θ₀, shiftRow θ₀]`. -/
lemma exists_maximal_optChain {K : Set Pt} {θ₀ : PreRow}
    (hθ₀ : IsOptRow K θ₀) (hcomp : IsCompact (OptInterval K θ₀)) :
    ∃ 𝒞 : Set PreRow,
      𝒞 ⊆ OptInterval K θ₀ ∧
      IsChain (· ≤ ·) 𝒞 ∧
      (∀ C' : Set PreRow, C' ⊆ OptInterval K θ₀ → IsChain (· ≤ ·) C' → 𝒞 ⊆ C' → C' = 𝒞) ∧
      θ₀ ∈ 𝒞 ∧
      shiftRow θ₀ ∈ 𝒞 ∧
      IsClosed 𝒞 ∧
      IsCompact 𝒞 := by
  set 𝒜 : Set (Set PreRow) := { C : Set PreRow | C ⊆ OptInterval K θ₀ ∧ IsChain (· ≤ ·) C }
  have hzorn : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset (fun s hs => (hc hs).1)
    · rintro α ⟨s₁, hs₁, hα⟩ β ⟨s₂, hs₂, hβ⟩ hne
      rcases hchain.total hs₁ hs₂ with hsub | hsub
      · exact (hc hs₂).2 (hsub hα) hβ hne
      · exact (hc hs₁).2 hα (hsub hβ) hne
  obtain ⟨𝒞, h𝒞_mem, h𝒞_max⟩ := zorn_subset 𝒜 hzorn
  have hmax : ∀ C' : Set PreRow, C' ⊆ OptInterval K θ₀ → IsChain (· ≤ ·) C' → 𝒞 ⊆ C' → C' = 𝒞 :=
    fun C' hsub hch hle => Set.Subset.antisymm (h𝒞_max ⟨hsub, hch⟩ hle) hle
  have hθ₀_int : θ₀ ∈ OptInterval K θ₀ := ⟨hθ₀, le_refl _, le_of_lt (lt_shiftRow θ₀)⟩
  have hSθ₀_int : shiftRow θ₀ ∈ OptInterval K θ₀ :=
    ⟨isOptRow_shiftRow hθ₀, le_of_lt (lt_shiftRow θ₀), le_refl _⟩
  have hθ₀_in : θ₀ ∈ 𝒞 := by
    have hch : IsChain (· ≤ ·) (insert θ₀ 𝒞) := by
      rintro α hα β hβ hne
      rcases hα with rfl | hα <;> rcases hβ with rfl | hβ
      · exact absurd rfl hne
      · exact Or.inl (h𝒞_mem.1 hβ).2.1
      · exact Or.inr (h𝒞_mem.1 hα).2.1
      · exact h𝒞_mem.2 hα hβ hne
    have heq := hmax (insert θ₀ 𝒞) (Set.insert_subset hθ₀_int h𝒞_mem.1) hch (Set.subset_insert _ _)
    rw [← heq]; exact Set.mem_insert _ _
  have hSθ₀_in : shiftRow θ₀ ∈ 𝒞 := by
    have hch : IsChain (· ≤ ·) (insert (shiftRow θ₀) 𝒞) := by
      rintro α hα β hβ hne
      rcases hα with rfl | hα <;> rcases hβ with rfl | hβ
      · exact absurd rfl hne
      · exact Or.inr (h𝒞_mem.1 hβ).2.2
      · exact Or.inl (h𝒞_mem.1 hα).2.2
      · exact h𝒞_mem.2 hα hβ hne
    have heq := hmax (insert (shiftRow θ₀) 𝒞) (Set.insert_subset hSθ₀_int h𝒞_mem.1) hch
      (Set.subset_insert _ _)
    rw [← heq]; exact Set.mem_insert _ _
  have h𝒞_closed : IsClosed 𝒞 := by
    rw [← closure_subset_iff_isClosed]
    intro α hα
    have hα_int : α ∈ OptInterval K θ₀ :=
      (hcomp.isClosed.closure_subset_iff.mpr h𝒞_mem.1) hα
    have hcomp_all : ∀ γ ∈ 𝒞, α ≤ γ ∨ γ ≤ α := by
      intro γ hγ
      have hcl_le : IsClosed { β : PreRow | β ≤ γ } := by
        have heq : { β : PreRow | β ≤ γ } = ⋂ i : Fin 4, { β : PreRow | β.θ (i : ℤ) ≤ γ.θ (i : ℤ) } := by
          ext β; simp [PreRow.le_iff_fin4]
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le (PreRow.continuous_eval (i : ℤ)) continuous_const
      have hcl_ge : IsClosed { β : PreRow | γ ≤ β } := by
        have heq : { β : PreRow | γ ≤ β } = ⋂ i : Fin 4, { β : PreRow | γ.θ (i : ℤ) ≤ β.θ (i : ℤ) } := by
          ext β; simp [PreRow.le_iff_fin4]
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (PreRow.continuous_eval (i : ℤ))
      have hcl : IsClosed { β : PreRow | β ≤ γ ∨ γ ≤ β } := hcl_le.union hcl_ge
      have hsub : 𝒞 ⊆ { β : PreRow | β ≤ γ ∨ γ ≤ β } := fun β hβ => h𝒞_mem.2.total hβ hγ
      exact (hcl.closure_subset_iff.mpr hsub) hα
    have hch : IsChain (· ≤ ·) (insert α 𝒞) := by
      rintro x hx y hy hne
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hne
      · exact hcomp_all y hy
      · exact (hcomp_all x hx).symm
      · exact h𝒞_mem.2 hx hy hne
    have heq := hmax (insert α 𝒞) (Set.insert_subset hα_int h𝒞_mem.1) hch (Set.subset_insert _ _)
    rw [← heq]; exact Set.mem_insert _ _
  have h𝒞_comp : IsCompact 𝒞 := hcomp.of_isClosed_subset h𝒞_closed h𝒞_mem.1
  exact ⟨𝒞, h𝒞_mem.1, h𝒞_mem.2, hmax, hθ₀_in, hSθ₀_in, h𝒞_closed, h𝒞_comp⟩

/-- Normalized total angle advancement `t(α) = (1 / (2π)) * ∑_{i=0}^3 (α_i - θ₀_i)`. -/
noncomputable def chainTime (θ₀ α : PreRow) : ℝ :=
  (1 / (2 * Real.pi)) * ∑ i : Fin 4, (α.θ (i : ℤ) - θ₀.θ (i : ℤ))

lemma chainTime_self (θ₀ : PreRow) : chainTime θ₀ θ₀ = 0 := by
  simp [chainTime]

lemma chainTime_shiftRow (θ₀ : PreRow) : chainTime θ₀ (shiftRow θ₀) = 1 := by
  unfold chainTime
  rw [Fin.sum_univ_four]
  simp only [shiftRow, cyclicShiftRow, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num
  have h4 : θ₀.θ 4 = θ₀.θ 0 + 2 * Real.pi := by
    have h40 : (4 : ℤ) = 0 + 4 := by norm_num
    rw [h40, θ₀.periodic]
  rw [h4]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]; ring

lemma continuous_chainTime (θ₀ : PreRow) : Continuous (chainTime θ₀) := by
  have hfn : chainTime θ₀ = fun α =>
      (1 / (2 * Real.pi)) *
        ((α.θ 0 - θ₀.θ 0) + (α.θ 1 - θ₀.θ 1) + (α.θ 2 - θ₀.θ 2) + (α.θ 3 - θ₀.θ 3)) := by
    funext α
    unfold chainTime
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
  rw [hfn]
  have hc : ∀ k : ℤ, Continuous (fun α : PreRow => α.θ k - θ₀.θ k) :=
    fun k => (PreRow.continuous_eval k).sub continuous_const
  exact continuous_const.mul ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3))

lemma strictMono_chainTime (θ₀ : PreRow) : StrictMono (chainTime θ₀) := by
  intro α β hlt
  rw [PreRow.lt_iff_fin4] at hlt
  unfold chainTime
  apply mul_lt_mul_of_pos_left _ (div_pos one_pos (mul_pos two_pos Real.pi_pos))
  exact Finset.sum_lt_sum (fun i _ => sub_le_sub_right (hlt.1 i) _)
    (let ⟨i, hi⟩ := hlt.2; ⟨i, Finset.mem_univ i, sub_lt_sub_right hi _⟩)

lemma chainTime_image_props {K : Set Pt} {θ₀ : PreRow} {𝒞 : Set PreRow}
    (hsub : 𝒞 ⊆ OptInterval K θ₀) (h0 : θ₀ ∈ 𝒞) (h1 : shiftRow θ₀ ∈ 𝒞)
    (hcomp : IsCompact 𝒞) :
    chainTime θ₀ '' 𝒞 ⊆ Set.Icc (0 : ℝ) 1 ∧
    (0 : ℝ) ∈ chainTime θ₀ '' 𝒞 ∧
    (1 : ℝ) ∈ chainTime θ₀ '' 𝒞 ∧
    IsCompact (chainTime θ₀ '' 𝒞) ∧
    IsClosed (chainTime θ₀ '' 𝒞) := by
  have himg_comp : IsCompact (chainTime θ₀ '' 𝒞) := hcomp.image (continuous_chainTime θ₀)
  refine ⟨?_, ⟨θ₀, h0, chainTime_self θ₀⟩, ⟨shiftRow θ₀, h1, chainTime_shiftRow θ₀⟩,
    himg_comp, himg_comp.isClosed⟩
  rintro _ ⟨α, hα, rfl⟩
  have hmono := (strictMono_chainTime θ₀).monotone
  exact ⟨by rw [← chainTime_self θ₀]; exact hmono (hsub hα).2.1,
    by rw [← chainTime_shiftRow θ₀]; exact hmono (hsub hα).2.2⟩

/-- A gap `(α, β)`: adjacent optimal rows with `β_i - α_i < π` and no optimal row strictly between. -/
def IsRowGap (K : Set Pt) (α β : PreRow) : Prop :=
  IsOptRow K α ∧ IsOptRow K β ∧ α < β ∧
  (∀ i : ℤ, β.θ i - α.θ i < Real.pi) ∧
  (∀ γ : PreRow, IsOptRow K γ → α ≤ γ → γ ≤ β → γ = α ∨ γ = β)

/-- Every point `t₀ ∈ [0, 1] \ chainTime θ₀ '' 𝒞` lies in a unique open gap `(t(α), t(β))`
    whose endpoints `α < β` in `𝒞` satisfy `IsRowGap K α β`. -/
lemma exists_gap_of_not_mem_chainTime_image {K : Set Pt} {θ₀ : PreRow} {𝒞 : Set PreRow}
    (hsub : 𝒞 ⊆ OptInterval K θ₀)
    (hchain : IsChain (· ≤ ·) 𝒞)
    (hmax : ∀ C' : Set PreRow, C' ⊆ OptInterval K θ₀ → IsChain (· ≤ ·) C' → 𝒞 ⊆ C' → C' = 𝒞)
    (h0 : θ₀ ∈ 𝒞) (h1 : shiftRow θ₀ ∈ 𝒞) (hcomp : IsCompact 𝒞)
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₀_not : t₀ ∉ chainTime θ₀ '' 𝒞) :
    ∃ α ∈ 𝒞, ∃ β ∈ 𝒞,
      chainTime θ₀ α < t₀ ∧ t₀ < chainTime θ₀ β ∧
      Set.Ioo (chainTime θ₀ α) (chainTime θ₀ β) ∩ (chainTime θ₀ '' 𝒞) = ∅ ∧
      IsRowGap K α β := by
  set T : Set ℝ := chainTime θ₀ '' 𝒞
  have ⟨hT_sub, h0T, h1T, _, hT_closed⟩ := chainTime_image_props hsub h0 h1 hcomp
  set Lset : Set ℝ := T ∩ Set.Iic t₀
  set Rset : Set ℝ := T ∩ Set.Ici t₀
  have hL_ne : Lset.Nonempty := ⟨0, h0T, ht₀_mem.1⟩
  have hR_ne : Rset.Nonempty := ⟨1, h1T, ht₀_mem.2⟩
  have hL_bdd : BddAbove Lset := ⟨t₀, fun _ hx => hx.2⟩
  have hR_bdd : BddBelow Rset := ⟨t₀, fun _ hx => hx.2⟩
  have hL_closed : IsClosed Lset := hT_closed.inter isClosed_Iic
  have hR_closed : IsClosed Rset := hT_closed.inter isClosed_Ici
  set tL : ℝ := sSup Lset
  set tR : ℝ := sInf Rset
  have htL_mem : tL ∈ Lset := hL_closed.csSup_mem hL_ne hL_bdd
  have htR_mem : tR ∈ Rset := hR_closed.csInf_mem hR_ne hR_bdd
  have htL_lt : tL < t₀ := lt_of_le_of_ne htL_mem.2 (fun h => ht₀_not (h ▸ htL_mem.1))
  have htR_gt : t₀ < tR := lt_of_le_of_ne htR_mem.2 (fun h => ht₀_not (h.symm ▸ htR_mem.1))
  obtain ⟨α, hα𝒞, hα_t⟩ := htL_mem.1
  obtain ⟨β, hβ𝒞, hβ_t⟩ := htR_mem.1
  have hIoo_empty : Set.Ioo tL tR ∩ T = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro t ⟨⟨ht1, ht2⟩, htT⟩
    rcases le_total t t₀ with hle | hge
    · exact not_lt_of_ge (le_csSup hL_bdd ⟨htT, hle⟩) ht1
    · exact not_lt_of_ge (csInf_le hR_bdd ⟨htT, hge⟩) ht2
  have hα_lt_β : α < β := by
    rcases hchain.total hα𝒞 hβ𝒞 with hle | hge
    · refine lt_of_le_of_ne hle (fun heq => ?_)
      rw [heq] at hα_t; linarith only [hα_t, hβ_t, htL_lt, htR_gt]
    · have := (strictMono_chainTime θ₀).monotone hge
      linarith only [this, hα_t, hβ_t, htL_lt, htR_gt]
  have hgap_pi : ∀ i : ℤ, β.θ i - α.θ i < Real.pi := fun i => by
    have h1' : θ₀.θ i ≤ α.θ i := (hsub hα𝒞).2.1 i
    have h2' : β.θ i ≤ (shiftRow θ₀).θ i := (hsub hβ𝒞).2.2 i
    have h3' : (shiftRow θ₀).θ i - θ₀.θ i = θ₀.θ (i + 1) - θ₀.θ i := rfl
    linarith only [h1', h2', h3', θ₀.step_lt_pi i]
  have hno_mid : ∀ γ : PreRow, IsOptRow K γ → α ≤ γ → γ ≤ β → γ = α ∨ γ = β := by
    intro γ hγ hαγ hγβ
    have hγ_int : γ ∈ OptInterval K θ₀ :=
      ⟨hγ, le_trans (hsub hα𝒞).2.1 hαγ, le_trans hγβ (hsub hβ𝒞).2.2⟩
    have hγ_comp : ∀ δ ∈ 𝒞, γ ≤ δ ∨ δ ≤ γ := by
      intro δ hδ
      rcases hchain.total hδ hα𝒞 with hδα | hαδ
      · exact Or.inr (le_trans hδα hαγ)
      · rcases hchain.total hβ𝒞 hδ with hβδ | hδβ
        · exact Or.inl (le_trans hγβ hβδ)
        · by_cases h1' : δ = α
          · exact Or.inr (h1' ▸ hαγ)
          · by_cases h2' : δ = β
            · exact Or.inl (h2' ▸ hγβ)
            · exfalso
              have hlt1 : chainTime θ₀ α < chainTime θ₀ δ :=
                strictMono_chainTime θ₀ (lt_of_le_of_ne hαδ (Ne.symm h1'))
              have hlt2 : chainTime θ₀ δ < chainTime θ₀ β :=
                strictMono_chainTime θ₀ (lt_of_le_of_ne hδβ h2')
              have hmem : chainTime θ₀ δ ∈ Set.Ioo tL tR ∩ T :=
                ⟨⟨by linarith only [hα_t, hlt1], by linarith only [hβ_t, hlt2]⟩, ⟨δ, hδ, rfl⟩⟩
              rw [hIoo_empty] at hmem; exact hmem
    have hch' : IsChain (· ≤ ·) (insert γ 𝒞) := by
      rintro x hx y hy hne
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hne
      · exact hγ_comp y hy
      · exact (hγ_comp x hx).symm
      · exact hchain hx hy hne
    have hγ𝒞 : γ ∈ 𝒞 := by
      have heq := hmax (insert γ 𝒞) (Set.insert_subset hγ_int hsub) hch' (Set.subset_insert _ _)
      rw [← heq]; exact Set.mem_insert _ _
    by_contra hne
    push Not at hne
    have hlt1 : chainTime θ₀ α < chainTime θ₀ γ :=
      strictMono_chainTime θ₀ (lt_of_le_of_ne hαγ (Ne.symm hne.1))
    have hlt2 : chainTime θ₀ γ < chainTime θ₀ β :=
      strictMono_chainTime θ₀ (lt_of_le_of_ne hγβ hne.2)
    have hmem : chainTime θ₀ γ ∈ Set.Ioo tL tR ∩ T :=
      ⟨⟨by linarith only [hα_t, hlt1], by linarith only [hβ_t, hlt2]⟩, ⟨γ, hγ𝒞, rfl⟩⟩
    rw [hIoo_empty] at hmem; exact hmem
  exact ⟨α, hα𝒞, β, hβ𝒞, hα_t.symm ▸ htL_lt, hβ_t.symm ▸ htR_gt,
    by rw [hα_t, hβ_t]; exact hIoo_empty,
    ⟨(hsub hα𝒞).1, (hsub hβ𝒞).1, hα_lt_β, hgap_pi, hno_mid⟩⟩

end KuperbergArea
