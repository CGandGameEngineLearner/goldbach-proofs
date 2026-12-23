import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-!
# Cap Elimination and Global Contradiction (Sections 5.5 and 5.6)

This module formalizes the cap-elimination engine and global contradiction argument:
1. Elementary pairwise coupling (`min_quad_coupling`) and consecutive-cap coupling
   (`Splus_add_Sminus_le`).
2. Five-cycle nonadjacent-concentration theorem (`five_cycle_quad_max` and
   `five_cycle_quad_max_of_le`).
3. Single-cap contact bound (`single_cap_bound`, equation (5.16)) covering both
   endpoint-contact cases and the two-interior-contacts four-corner maximization.
4. Global master inequality (`kuperberg_master_ineq`, equation (5.19)), cap vanishing
   (`kuperberg_caps_vanish`), and strict contradiction (`strict_kuperberg_contradiction`,
   `strict_kuperberg_contradiction_of_edges`).
-/

/-! ### Elementary Numerical and Quadratic Helpers -/

lemma r5_pos : (0 : ℝ) < r5 := by
  unfold r5
  norm_num

lemma gGold_gt_588 : (588 / 1000 : ℝ) < gGold := by
  unfold gGold
  linarith [sqrt5_gt]

/-- Quadratic upper bound function `0.032 * (x + 0.95)^2` from Section 5.5. -/
noncomputable def phiQuad (x : ℝ) : ℝ := (32 / 1000 : ℝ) * (x + 95 / 100) ^ 2

/-- Elementary rational-to-quadratic comparison used at corners `(H, 0)` and `(0, H)`. -/
lemma phiQuad_bound {x u : ℝ} (hux : (736 / 1000 : ℝ) + x ≤ 1 + u) :
    (665 / 1000 : ℝ) * r5 * (max x 0 / (1 + u)) ≤ phiQuad x := by
  unfold phiQuad
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    have hden : (0 : ℝ) < 736 / 1000 + x := by linarith
    have hdiv : x / (1 + u) ≤ x / (736 / 1000 + x) :=
      div_le_div_of_nonneg_left hx hden hux
    have hcoeff : (0 : ℝ) ≤ (665 / 1000 : ℝ) * r5 := by
      unfold r5
      norm_num
    have h1 : (665 / 1000 : ℝ) * r5 * (x / (1 + u)) ≤
        (665 / 1000 : ℝ) * r5 * (x / (736 / 1000 + x)) :=
      mul_le_mul_of_nonneg_left hdiv hcoeff
    have h2 : (665 / 1000 : ℝ) * r5 * (x / (736 / 1000 + x)) ≤
        (224 / 10000 : ℝ) * (4 * x + 1) := by
      rw [← mul_div_assoc, div_le_iff₀ hden]
      unfold r5
      nlinarith [sq_nonneg (x - 767739 / 1792000)]
    have h3 : (224 / 10000 : ℝ) * (4 * x + 1) ≤ (32 / 1000 : ℝ) * (x + 95 / 100) ^ 2 := by
      nlinarith [sq_nonneg (x - 45 / 100)]
    linarith
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [max_eq_right (le_of_lt hx')]
    simp only [zero_div, mul_zero]
    positivity

/-- A convex quadratic on `[0, H]` attains its maximum at one of the endpoints `0` or `H`. -/
lemma quad_le_max_endpoints {A B C H x : ℝ} (hA : 0 ≤ A) (hx0 : 0 ≤ x) (hxH : x ≤ H) :
    A * x ^ 2 + B * x + C ≤ max C (A * H ^ 2 + B * H + C) := by
  rcases eq_or_lt_of_le (le_trans hx0 hxH) with hH0 | hHpos
  · have hx : x = 0 := by linarith
    subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    exact le_max_left _ _
  · set M := max C (A * H ^ 2 + B * H + C)
    have h1 : (H - x) * C ≤ (H - x) * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hxH)
    have h2 : x * (A * H ^ 2 + B * H + C) ≤ x * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hx0
    have h3 : 0 ≤ H * (A * x * (H - x)) :=
      mul_nonneg (le_of_lt hHpos) (mul_nonneg (mul_nonneg hA hx0) (sub_nonneg.mpr hxH))
    have hkey : H * (A * x ^ 2 + B * x + C) ≤ H * M := by
      have hid : H * (A * x ^ 2 + B * x + C) =
          (H - x) * C + x * (A * H ^ 2 + B * H + C) - H * (A * x * (H - x)) := by ring
      linarith
    nlinarith

/-! ### 1. Elementary Pairwise Coupling Lemma -/

/-- Pairwise coupling inequality from Section 5.6:
`min (C * x^2 / 2) (A * x * y) + min (D * y^2 / 2) (B * x * y) ≥ min (min A B) (min C D) * x * y`. -/
theorem min_quad_coupling {A B C D x y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (min A B) (min C D) * x * y ≤
      min (C * x ^ 2 / 2) (A * x * y) + min (D * y ^ 2 / 2) (B * x * y) := by
  set M := min (min A B) (min C D)
  have hMA : M ≤ A := le_trans (min_le_left _ _) (min_le_left _ _)
  have hMB : M ≤ B := le_trans (min_le_left _ _) (min_le_right _ _)
  have hMC : M ≤ C := le_trans (min_le_right _ _) (min_le_left _ _)
  have hMD : M ≤ D := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM0 : 0 ≤ M := le_min (le_min hA hB) (le_min hC hD)
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have h1 : 0 ≤ min (C * x ^ 2 / 2) (A * x * y) := le_min (by positivity) (by positivity)
  have h2 : 0 ≤ min (D * y ^ 2 / 2) (B * x * y) := le_min (by positivity) (by positivity)
  rcases le_total (C * x ^ 2 / 2) (A * x * y) with hcx | hax
  · rcases le_total (D * y ^ 2 / 2) (B * x * y) with hdy | hby
    · rw [min_eq_left hcx, min_eq_left hdy]
      have hsq : 0 ≤ M * (x - y) ^ 2 := mul_nonneg hM0 (sq_nonneg (x - y))
      have hx2 : M * x ^ 2 ≤ C * x ^ 2 := mul_le_mul_of_nonneg_right hMC (sq_nonneg x)
      have hy2 : M * y ^ 2 ≤ D * y ^ 2 := mul_le_mul_of_nonneg_right hMD (sq_nonneg y)
      linarith
    · rw [min_eq_right hby]
      have hBxy : M * (x * y) ≤ B * (x * y) := mul_le_mul_of_nonneg_right hMB hxy
      linarith
  · rw [min_eq_right hax]
    have hAxy : M * (x * y) ≤ A * (x * y) := mul_le_mul_of_nonneg_right hMA hxy
    linarith

/-! ### 2. Five-Cycle Nonadjacent-Concentration Lemma -/

/-- The five-cycle quadratic objective appearing in (5.19). -/
def fiveCycleObj (J Ghat H : Fin 5 → ℝ) : ℝ :=
  ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1))

private lemma fiveCycleObj_nonadj_step (J Ghat H : Fin 5 → ℝ)
    (hH : ∀ j, 0 ≤ H j) (a : Fin 5) :
    ∃ H' : Fin 5 → ℝ,
      (∀ j, 0 ≤ H' j) ∧
      (∑ j, H' j = ∑ j, H j) ∧
      fiveCycleObj J Ghat H ≤ fiveCycleObj J Ghat H' ∧
      (H' a = 0 ∨ H' (a + 2) = 0) ∧
      (∀ j, j ≠ a → j ≠ a + 2 → H' j = H j) := by
  let H1 : Fin 5 → ℝ := fun j =>
    if j = a then H a + H (a + 2) else if j = a + 2 then 0 else H j
  let H2 : Fin 5 → ℝ := fun j =>
    if j = a then 0 else if j = a + 2 then H a + H (a + 2) else H j
  have hne : a + 2 ≠ a := by fin_cases a <;> decide
  have hH1_nn : ∀ j, 0 ≤ H1 j := by
    intro j
    dsimp only [H1]
    split_ifs <;> linarith [hH a, hH (a + 2), hH j]
  have hH2_nn : ∀ j, 0 ≤ H2 j := by
    intro j
    dsimp only [H2]
    split_ifs <;> linarith [hH a, hH (a + 2), hH j]
  have hsum1 : ∑ j, H1 j = ∑ j, H j := by
    fin_cases a <;> simp [H1, Fin.sum_univ_five] <;> ring
  have hsum2 : ∑ j, H2 j = ∑ j, H j := by
    fin_cases a <;> simp [H2, Fin.sum_univ_five] <;> ring
  have hlin : (H a + H (a + 2)) * fiveCycleObj J Ghat H =
      H a * fiveCycleObj J Ghat H1 + H (a + 2) * fiveCycleObj J Ghat H2 := by
    fin_cases a <;> simp [fiveCycleObj, H1, H2, Fin.sum_univ_five] <;> ring
  have hHa : 0 ≤ H a := hH a
  have hHb : 0 ≤ H (a + 2) := hH (a + 2)
  rcases eq_or_lt_of_le (add_nonneg hHa hHb) with hzero | hpos
  · have hHa0 : H a = 0 := by linarith
    have hHb0 : H (a + 2) = 0 := by linarith
    refine ⟨H, hH, rfl, le_refl _, Or.inl hHa0, fun _ _ _ => rfl⟩
  · rcases le_total (fiveCycleObj J Ghat H1) (fiveCycleObj J Ghat H2) with h12 | h21
    · refine ⟨H2, hH2_nn, hsum2, ?_, Or.inl (by simp [H2]), ?_⟩
      · have hmul : (H a + H (a + 2)) * fiveCycleObj J Ghat H ≤
            (H a + H (a + 2)) * fiveCycleObj J Ghat H2 := by
          nlinarith
        nlinarith
      · intro j hj1 hj2
        simp [H2, hj1, hj2]
    · refine ⟨H1, hH1_nn, hsum1, ?_, Or.inr (by simp [H1, hne]), ?_⟩
      · have hmul : (H a + H (a + 2)) * fiveCycleObj J Ghat H ≤
            (H a + H (a + 2)) * fiveCycleObj J Ghat H1 := by
          nlinarith
        nlinarith
      · intro j hj1 hj2
        simp [H1, hj1, hj2]

private lemma fin5_zero_of_three {H : Fin 5 → ℝ} {a b c j0 j : Fin 5}
    (ha : H a = 0) (hb : H b = 0) (hc : H c = 0)
    (hcov : j ≠ j0 → j ≠ j0 + 1 → j = a ∨ j = b ∨ j = c)
    (hj1 : j ≠ j0) (hj2 : j ≠ j0 + 1) : H j = 0 := by
  rcases hcov hj1 hj2 with rfl | rfl | rfl <;> assumption

private lemma fiveCycleObj_concentrate_path (J Ghat H : Fin 5 → ℝ)
    (hH : ∀ j, 0 ≤ H j) (k : Fin 5) (hk : H k = 0) :
    ∃ (j0 : Fin 5) (H' : Fin 5 → ℝ),
      (∀ j, 0 ≤ H' j) ∧
      (∑ j, H' j = ∑ j, H j) ∧
      fiveCycleObj J Ghat H ≤ fiveCycleObj J Ghat H' ∧
      (∀ j, j ≠ j0 → j ≠ j0 + 1 → H' j = 0) := by
  have hk_ne1 : k ≠ k + 1 := by fin_cases k <;> decide
  have hk_ne3 : k ≠ k + 3 := by fin_cases k <;> decide
  have hk13_eq : k + 1 + 2 = k + 3 := by fin_cases k <;> decide
  obtain ⟨H1, hH1_nn, hH1_sum, hH1_le, hH1_zero, hH1_eq⟩ :=
    fiveCycleObj_nonadj_step J Ghat H hH (k + 1)
  rw [hk13_eq] at hH1_zero hH1_eq
  have hH1_k : H1 k = 0 := by rw [hH1_eq k hk_ne1 hk_ne3, hk]
  rcases hH1_zero with hH1_1 | hH1_3
  · have hk24_eq : k + 2 + 2 = k + 4 := by fin_cases k <;> decide
    obtain ⟨H2, hH2_nn, hH2_sum, hH2_le, hH2_zero, hH2_eq⟩ :=
      fiveCycleObj_nonadj_step J Ghat H1 hH1_nn (k + 2)
    rw [hk24_eq] at hH2_zero hH2_eq
    have hH2_k : H2 k = 0 := by
      rw [hH2_eq k (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH1_k]
    have hH2_1 : H2 (k + 1) = 0 := by
      rw [hH2_eq (k + 1) (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH1_1]
    rcases hH2_zero with hH2_2 | hH2_4
    · refine ⟨k + 3, H2, hH2_nn, hH2_sum.trans hH1_sum, le_trans hH1_le hH2_le, ?_⟩
      intro j hj1 hj2
      exact fin5_zero_of_three hH2_k hH2_1 hH2_2 (by fin_cases k <;> fin_cases j <;> decide) hj1 hj2
    · refine ⟨k + 2, H2, hH2_nn, hH2_sum.trans hH1_sum, le_trans hH1_le hH2_le, ?_⟩
      intro j hj1 hj2
      exact fin5_zero_of_three hH2_k hH2_1 hH2_4 (by fin_cases k <;> fin_cases j <;> decide) hj1 hj2
  · have hk41_eq : k + 4 + 2 = k + 1 := by fin_cases k <;> decide
    obtain ⟨H2, hH2_nn, hH2_sum, hH2_le, hH2_zero, hH2_eq⟩ :=
      fiveCycleObj_nonadj_step J Ghat H1 hH1_nn (k + 4)
    rw [hk41_eq] at hH2_zero hH2_eq
    have hH2_k : H2 k = 0 := by
      rw [hH2_eq k (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH1_k]
    have hH2_3 : H2 (k + 3) = 0 := by
      rw [hH2_eq (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH1_3]
    rcases hH2_zero with hH2_4 | hH2_1
    · refine ⟨k + 1, H2, hH2_nn, hH2_sum.trans hH1_sum, le_trans hH1_le hH2_le, ?_⟩
      intro j hj1 hj2
      exact fin5_zero_of_three hH2_k hH2_3 hH2_4 (by fin_cases k <;> fin_cases j <;> decide) hj1 hj2
    · have hk24_eq : k + 2 + 2 = k + 4 := by fin_cases k <;> decide
      obtain ⟨H3, hH3_nn, hH3_sum, hH3_le, hH3_zero, hH3_eq⟩ :=
        fiveCycleObj_nonadj_step J Ghat H2 hH2_nn (k + 2)
      rw [hk24_eq] at hH3_zero hH3_eq
      have hH3_k : H3 k = 0 := by
        rw [hH3_eq k (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH2_k]
      have hH3_1 : H3 (k + 1) = 0 := by
        rw [hH3_eq (k + 1) (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH2_1]
      have hH3_3 : H3 (k + 3) = 0 := by
        rw [hH3_eq (k + 3) (by fin_cases k <;> decide) (by fin_cases k <;> decide), hH2_3]
      rcases hH3_zero with hH3_2 | hH3_4
      · refine ⟨k + 4, H3, hH3_nn, hH3_sum.trans (hH2_sum.trans hH1_sum),
          le_trans hH1_le (le_trans hH2_le hH3_le), ?_⟩
        intro j hj1 hj2
        exact fin5_zero_of_three hH3_1 hH3_2 hH3_3
          (by fin_cases k <;> fin_cases j <;> decide) hj1 hj2
      · refine ⟨k + 2, H3, hH3_nn, hH3_sum.trans (hH2_sum.trans hH1_sum),
          le_trans hH1_le (le_trans hH2_le hH3_le), ?_⟩
        intro j hj1 hj2
        exact fin5_zero_of_three hH3_k hH3_1 hH3_4
          (by fin_cases k <;> fin_cases j <;> decide) hj1 hj2

private lemma fiveCycleObj_concentrate (J Ghat H : Fin 5 → ℝ) (hH : ∀ j, 0 ≤ H j) :
    ∃ (j0 : Fin 5) (H' : Fin 5 → ℝ),
      (∀ j, 0 ≤ H' j) ∧
      (∑ j, H' j = ∑ j, H j) ∧
      fiveCycleObj J Ghat H ≤ fiveCycleObj J Ghat H' ∧
      (∀ j, j ≠ j0 → j ≠ j0 + 1 → H' j = 0) := by
  obtain ⟨H1, hH1_nn, hH1_sum, hH1_le, hH1_zero, _⟩ :=
    fiveCycleObj_nonadj_step J Ghat H hH 0
  rcases hH1_zero with h0 | h2
  · obtain ⟨j0, H', hnn, hsum, hle, hsupp⟩ :=
      fiveCycleObj_concentrate_path J Ghat H1 hH1_nn 0 h0
    exact ⟨j0, H', hnn, hsum.trans hH1_sum, le_trans hH1_le hle, hsupp⟩
  · obtain ⟨j0, H', hnn, hsum, hle, hsupp⟩ :=
      fiveCycleObj_concentrate_path J Ghat H1 hH1_nn (0 + 2) h2
    exact ⟨j0, H', hnn, hsum.trans hH1_sum, le_trans hH1_le hle, hsupp⟩

/-- Five-cycle nonadjacent-concentration theorem from Section 5.6. -/
theorem five_cycle_quad_max (J Ghat H : Fin 5 → ℝ)
    (hH : ∀ j, 0 ≤ H j)
    (hHstar : 0 < ∑ j, H j)
    (hpair : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑ k, H k) * Ghat j * x * (1 - x) < x * J j + (1 - x) * J (j + 1)) :
    ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) < 0 := by
  change fiveCycleObj J Ghat H < 0
  obtain ⟨j0, H', hH'_nn, hH'_sum, hle, hsupp⟩ := fiveCycleObj_concentrate J Ghat H hH
  set Hstar := ∑ k, H k
  have hpair_sum : H' j0 + H' (j0 + 1) = Hstar := by
    have hs : ∑ j, H' j = H' j0 + H' (j0 + 1) := by
      fin_cases j0
      · simp [Fin.sum_univ_five, hsupp 2 (by decide) (by decide),
          hsupp 3 (by decide) (by decide), hsupp 4 (by decide) (by decide)]
      · simp [Fin.sum_univ_five, hsupp 0 (by decide) (by decide),
          hsupp 3 (by decide) (by decide), hsupp 4 (by decide) (by decide)]
      · simp [Fin.sum_univ_five, hsupp 0 (by decide) (by decide),
          hsupp 1 (by decide) (by decide), hsupp 4 (by decide) (by decide)]
      · simp [Fin.sum_univ_five, hsupp 0 (by decide) (by decide),
          hsupp 1 (by decide) (by decide), hsupp 2 (by decide) (by decide)]
      · simp [Fin.sum_univ_five, hsupp 1 (by decide) (by decide),
          hsupp 2 (by decide) (by decide), hsupp 3 (by decide) (by decide)]
        ring
    linarith [hH'_sum]
  have hobj_eq : fiveCycleObj J Ghat H' =
      -J j0 * H' j0 - J (j0 + 1) * H' (j0 + 1) + Ghat j0 * H' j0 * H' (j0 + 1) := by
    fin_cases j0
    · simp [fiveCycleObj, Fin.sum_univ_five, hsupp 2 (by decide) (by decide),
        hsupp 3 (by decide) (by decide), hsupp 4 (by decide) (by decide)]
      ring
    · simp [fiveCycleObj, Fin.sum_univ_five, hsupp 0 (by decide) (by decide),
        hsupp 3 (by decide) (by decide), hsupp 4 (by decide) (by decide)]
      ring
    · simp [fiveCycleObj, Fin.sum_univ_five, hsupp 0 (by decide) (by decide),
        hsupp 1 (by decide) (by decide), hsupp 4 (by decide) (by decide)]
      ring
    · simp [fiveCycleObj, Fin.sum_univ_five, hsupp 0 (by decide) (by decide),
        hsupp 1 (by decide) (by decide), hsupp 2 (by decide) (by decide)]
      ring
    · simp [fiveCycleObj, Fin.sum_univ_five, hsupp 1 (by decide) (by decide),
        hsupp 2 (by decide) (by decide), hsupp 3 (by decide) (by decide)]
      ring
  set x := H' j0 / Hstar
  have hx0 : 0 ≤ x := div_nonneg (hH'_nn j0) (le_of_lt hHstar)
  have hx1 : x ≤ 1 := by
    rw [div_le_one hHstar]
    linarith [hH'_nn (j0 + 1)]
  have hHj0 : H' j0 = x * Hstar := by
    dsimp only [x]
    field_simp [ne_of_gt hHstar]
  have hHj1 : H' (j0 + 1) = (1 - x) * Hstar := by linarith
  have hstrict : Hstar * Ghat j0 * x * (1 - x) < x * J j0 + (1 - x) * J (j0 + 1) :=
    hpair j0 x ⟨hx0, hx1⟩
  have hneg : fiveCycleObj J Ghat H' < 0 := by
    rw [hobj_eq, hHj0, hHj1]
    have hfac : -J j0 * (x * Hstar) - J (j0 + 1) * ((1 - x) * Hstar) +
        Ghat j0 * (x * Hstar) * ((1 - x) * Hstar) =
        Hstar * (Hstar * Ghat j0 * x * (1 - x) - (x * J j0 + (1 - x) * J (j0 + 1))) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg hHstar (sub_neg.mpr hstrict)
  exact lt_of_le_of_lt hle hneg

/-- Specialization of `five_cycle_quad_max` using `∑ H ≤ r`, `0 ≤ Ghat`, and (5.14). -/
theorem five_cycle_quad_max_of_le (J Ghat H : Fin 5 → ℝ) {r : ℝ}
    (hH : ∀ j, 0 ≤ H j)
    (hG : ∀ j, 0 ≤ Ghat j)
    (hHstar_pos : 0 < ∑ j, H j)
    (hHstar_le : ∑ j, H j ≤ r)
    (h514 : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      r * Ghat j * x * (1 - x) < x * J j + (1 - x) * J (j + 1)) :
    ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) < 0 := by
  apply five_cycle_quad_max J Ghat H hH hHstar_pos
  intro j x hx
  have hnonneg : 0 ≤ Ghat j * x * (1 - x) :=
    mul_nonneg (mul_nonneg (hG j) hx.1) (sub_nonneg.mpr hx.2)
  have hcmp : (∑ k, H k) * (Ghat j * x * (1 - x)) ≤ r * (Ghat j * x * (1 - x)) :=
    mul_le_mul_of_nonneg_right hHstar_le hnonneg
  have hlt := h514 j x hx
  linarith

/-! ### 3. Single-Cap Contact Bound (Section 5.5, equation (5.16)) -/

/-- Lemma 5.3 contact alternative at a single cap side:
either an endpoint contact (`c0 ≤ 0 ∧ Δ ≤ 0`), or an interior contact with `δ > 0`,
or an interior contact with `δ ≤ 0` and `τ = c0`, `Δ ≤ U0 * y`. -/
def ContactProp (L0 U0 c0 δ τ y Δ : ℝ) : Prop :=
  (c0 ≤ 0 ∧ Δ ≤ 0) ∨
  (0 < δ ∧ Δ ≤ 2 * (L0 - τ) * y - 2 * (τ - c0) ^ 2 / δ) ∨
  (δ ≤ 0 ∧ τ = c0 ∧ Δ ≤ U0 * y)

/-- Local ear, weight, cap, and contact parameters for a single pentagon edge. -/
structure EdgeCapData where
  a : ℝ
  u : ℝ
  v : ℝ
  b : ℝ
  c : ℝ
  L : ℝ
  U : ℝ
  V : ℝ
  R : ℝ
  W : ℝ
  Q_val : ℝ
  Cstar : ℝ
  T_val : ℝ
  J_val : ℝ
  H : ℝ
  Hplus : ℝ
  Hminus : ℝ
  bcap : ℝ
  τ : ℝ
  y : ℝ
  Δ : ℝ
  τ' : ℝ
  y' : ℝ
  Δ' : ℝ

namespace EdgeCapData

noncomputable def Z (e : EdgeCapData) : ℝ := phiGold - e.a - e.b

noncomputable def lam (e : EdgeCapData) : ℝ := e.T_val / ((1 + e.u) * (1 + e.v))

noncomputable def δ (e : EdgeCapData) : ℝ := (e.v - e.b) / ((1 + e.v) * e.Z)

noncomputable def δ' (e : EdgeCapData) : ℝ := (e.u - e.a) / ((1 + e.u) * e.Z)

noncomputable def r0 (e : EdgeCapData) : ℝ := (1 + e.a) / e.Z

noncomputable def r0' (e : EdgeCapData) : ℝ := (1 + e.b) / e.Z

noncomputable def ρ (e : EdgeCapData) : ℝ := e.Hplus / (1 + e.v)

noncomputable def ρ' (e : EdgeCapData) : ℝ := e.Hminus / (1 + e.u)

noncomputable def L0 (e : EdgeCapData) : ℝ := 1 + e.ρ

noncomputable def L0' (e : EdgeCapData) : ℝ := 1 + e.ρ'

noncomputable def U0 (e : EdgeCapData) : ℝ := e.L0 + e.r0

noncomputable def U0' (e : EdgeCapData) : ℝ := e.L0' + e.r0'

noncomputable def c0 (e : EdgeCapData) : ℝ := (e.L0 - e.r0) / 2

noncomputable def c0' (e : EdgeCapData) : ℝ := (e.L0' - e.r0') / 2

noncomputable def h (e : EdgeCapData) : ℝ := (e.L + e.R) / 2

def s (e : EdgeCapData) : ℝ := e.u + e.v

def w (e : EdgeCapData) : ℝ := e.a + e.b

def t (e : EdgeCapData) : ℝ := e.u - e.v

def d (e : EdgeCapData) : ℝ := e.a - e.b

noncomputable def B_val (e : EdgeCapData) : ℝ :=
  e.Z * (e.Q_val / r5 + e.Cstar - 2 * e.h - e.W - e.J_val)

noncomputable def l1 (e : EdgeCapData) : ℝ :=
  e.L * (S5 - 1 - e.b) - e.h * (S5 - 1 - e.a)

noncomputable def l1' (e : EdgeCapData) : ℝ :=
  e.R * (S5 - 1 - e.a) - e.h * (S5 - 1 - e.b)

noncomputable def l2 (e : EdgeCapData) : ℝ :=
  e.L * (S5 - 1 - e.b) - 2 * e.h * e.Z

noncomputable def l2' (e : EdgeCapData) : ℝ :=
  e.R * (S5 - 1 - e.a) - 2 * e.h * e.Z

noncomputable def D_val (e : EdgeCapData) : ℝ :=
  (2 / 100 : ℝ) * e.d ^ 2 + (5 / 1000 : ℝ) * e.t ^ 2

noncomputable def Phi2 (e : EdgeCapData) : ℝ :=
  (16 / 1000 : ℝ) * ((e.s - e.w) ^ 2 + (e.t - e.d) ^ 2)

noncomputable def Phi1 (e : EdgeCapData) : ℝ :=
  (608 / 10000 : ℝ) * (e.s - e.w + 95 / 100)

noncomputable def ν (e : EdgeCapData) : ℝ := (e.L + e.R + e.W / 2) * e.lam

noncomputable def μplus (e : EdgeCapData) : ℝ := min e.L e.h / (1 + e.v)

noncomputable def μminus (e : EdgeCapData) : ℝ := min e.R e.h / (1 + e.u)

noncomputable def Wscript (e : EdgeCapData) : ℝ :=
  (3 / 2 : ℝ) * (e.L + e.W) + (1 / 2 : ℝ) * (e.U + e.R)

noncomputable def G_val (e : EdgeCapData) : ℝ := e.Wscript / (1 + e.v)

noncomputable def I_val (e : EdgeCapData) : ℝ :=
  e.L * e.Δ + e.R * e.Δ' + e.W * (e.H - e.lam * e.H ^ 2 / 2) - e.Cstar * e.bcap

noncomputable def Splus (e : EdgeCapData) : ℝ :=
  (e.L + e.h) / (1 + e.v) * e.H * e.Hplus -
    min (e.ν * e.H ^ 2 / 2) (e.μplus * e.H * e.Hplus)

noncomputable def Sminus (e : EdgeCapData) : ℝ :=
  (e.R + e.h) / (1 + e.u) * e.H * e.Hminus -
    min (e.ν * e.H ^ 2 / 2) (e.μminus * e.H * e.Hminus)

/-- Edge orientation reversal: `(a, u, v, b, c) ↦ (b, v, u, a, c)` and forward/reverse swap. -/
def reverse (e : EdgeCapData) : EdgeCapData where
  a := e.b
  u := e.v
  v := e.u
  b := e.a
  c := e.c
  L := e.R
  U := e.V
  V := e.U
  R := e.L
  W := e.W
  Q_val := e.Q_val
  Cstar := e.Cstar
  T_val := e.T_val
  J_val := e.J_val
  H := e.H
  Hplus := e.Hminus
  Hminus := e.Hplus
  bcap := e.bcap
  τ := e.τ'
  y := e.y'
  Δ := e.Δ'
  τ' := e.τ
  y' := e.y
  Δ' := e.Δ

lemma reverse_Z (e : EdgeCapData) : e.reverse.Z = e.Z := by
  simp only [Z, reverse]; ring

lemma reverse_lam (e : EdgeCapData) : e.reverse.lam = e.lam := by
  simp only [lam, reverse]; ring

lemma reverse_δ (e : EdgeCapData) : e.reverse.δ = e.δ' := by
  unfold δ δ'; rw [reverse_Z]; rfl

lemma reverse_δ' (e : EdgeCapData) : e.reverse.δ' = e.δ := by
  unfold δ δ'; rw [reverse_Z]; rfl

lemma reverse_r0 (e : EdgeCapData) : e.reverse.r0 = e.r0' := by
  unfold r0 r0'; rw [reverse_Z]; rfl

lemma reverse_r0' (e : EdgeCapData) : e.reverse.r0' = e.r0 := by
  unfold r0 r0'; rw [reverse_Z]; rfl

lemma reverse_ρ (e : EdgeCapData) : e.reverse.ρ = e.ρ' := by
  simp only [ρ, ρ', reverse]

lemma reverse_ρ' (e : EdgeCapData) : e.reverse.ρ' = e.ρ := by
  simp only [ρ, ρ', reverse]

lemma reverse_L0 (e : EdgeCapData) : e.reverse.L0 = e.L0' := by
  simp only [L0, L0', reverse_ρ]

lemma reverse_L0' (e : EdgeCapData) : e.reverse.L0' = e.L0 := by
  simp only [L0, L0', reverse_ρ']

lemma reverse_U0 (e : EdgeCapData) : e.reverse.U0 = e.U0' := by
  simp only [U0, U0', reverse_L0, reverse_r0]

lemma reverse_U0' (e : EdgeCapData) : e.reverse.U0' = e.U0 := by
  simp only [U0, U0', reverse_L0', reverse_r0']

lemma reverse_c0 (e : EdgeCapData) : e.reverse.c0 = e.c0' := by
  simp only [c0, c0', reverse_L0, reverse_r0]

lemma reverse_c0' (e : EdgeCapData) : e.reverse.c0' = e.c0 := by
  simp only [c0, c0', reverse_L0', reverse_r0']

lemma reverse_h (e : EdgeCapData) : e.reverse.h = e.h := by
  simp only [h, reverse]; ring

lemma reverse_s (e : EdgeCapData) : e.reverse.s = e.s := by
  simp only [s, reverse]; ring

lemma reverse_w (e : EdgeCapData) : e.reverse.w = e.w := by
  simp only [w, reverse]; ring

lemma reverse_t (e : EdgeCapData) : e.reverse.t = -e.t := by
  simp only [t, reverse]; ring

lemma reverse_d (e : EdgeCapData) : e.reverse.d = -e.d := by
  simp only [d, reverse]; ring

lemma reverse_B_val (e : EdgeCapData) : e.reverse.B_val = e.B_val := by
  unfold B_val; rw [reverse_Z, reverse_h]; rfl

lemma reverse_l1 (e : EdgeCapData) : e.reverse.l1 = e.l1' := by
  unfold l1 l1'; rw [reverse_h]; rfl

lemma reverse_l1' (e : EdgeCapData) : e.reverse.l1' = e.l1 := by
  unfold l1 l1'; rw [reverse_h]; rfl

lemma reverse_l2 (e : EdgeCapData) : e.reverse.l2 = e.l2' := by
  unfold l2 l2'; rw [reverse_Z, reverse_h]; rfl

lemma reverse_l2' (e : EdgeCapData) : e.reverse.l2' = e.l2 := by
  unfold l2 l2'; rw [reverse_Z, reverse_h]; rfl

lemma reverse_D_val (e : EdgeCapData) : e.reverse.D_val = e.D_val := by
  simp only [D_val, reverse_d, reverse_t]; ring

lemma reverse_Phi2 (e : EdgeCapData) : e.reverse.Phi2 = e.Phi2 := by
  simp only [Phi2, reverse_s, reverse_w, reverse_t, reverse_d]; ring

lemma reverse_Phi1 (e : EdgeCapData) : e.reverse.Phi1 = e.Phi1 := by
  simp only [Phi1, reverse_s, reverse_w]

lemma reverse_ν (e : EdgeCapData) : e.reverse.ν = e.ν := by
  unfold ν; rw [reverse_lam]; change (e.R + e.L + e.W / 2) * e.lam = _; ring

lemma reverse_μplus (e : EdgeCapData) : e.reverse.μplus = e.μminus := by
  unfold μplus μminus; rw [reverse_h]; rfl

lemma reverse_μminus (e : EdgeCapData) : e.reverse.μminus = e.μplus := by
  unfold μplus μminus; rw [reverse_h]; rfl

lemma reverse_I_val (e : EdgeCapData) : e.reverse.I_val = e.I_val := by
  unfold I_val; rw [reverse_lam]
  change e.R * e.Δ' + e.L * e.Δ + e.W * (e.H - e.lam * e.H ^ 2 / 2) - e.Cstar * e.bcap = _
  ring

lemma reverse_Splus (e : EdgeCapData) : e.reverse.Splus = e.Sminus := by
  unfold Splus Sminus; rw [reverse_h, reverse_ν, reverse_μplus]; rfl

lemma reverse_Sminus (e : EdgeCapData) : e.reverse.Sminus = e.Splus := by
  unfold Splus Sminus; rw [reverse_h, reverse_ν, reverse_μminus]; rfl

/-- Geometric and algebraic hypotheses (Lemma 5.3, (5.12), Lemma 5.4 (5.13), and (5.18))
for a single edge cap. -/
structure Valid (e : EdgeCapData) : Prop where
  ha_lb : -z5 ≤ e.a
  hb_lb : -z5 ≤ e.b
  hu_pos : 0 < 1 + e.u
  hv_pos : 0 < 1 + e.v
  habv : e.a + e.b + e.v ≤ 588 / 1000
  huab : e.u + e.a + e.b ≤ 588 / 1000
  hZ : 0 < e.Z
  hL_pos : 0 < e.L
  hR_pos : 0 < e.R
  hW_nonneg : 0 ≤ e.W
  hL_le : e.L ≤ 133 / 100
  hR_le : e.R ≤ 133 / 100
  hT_nonneg : 0 ≤ e.T_val
  hH_nonneg : 0 ≤ e.H
  hHplus_nonneg : 0 ≤ e.Hplus
  hHminus_nonneg : 0 ≤ e.Hminus
  hH_le_bcap : e.H ≤ e.bcap
  hH_le_r5 : e.H ≤ r5
  hy_nonneg : 0 ≤ e.y
  hy_le_H : e.y ≤ e.H
  hy'_nonneg : 0 ≤ e.y'
  hy'_le_H : e.y' ≤ e.H
  hcontact_fwd : ContactProp e.L0 e.U0 e.c0 e.δ e.τ e.y e.Δ
  hcontact_rev : ContactProp e.L0' e.U0' e.c0' e.δ' e.τ' e.y' e.Δ'
  hdouble : (1 - e.τ') * e.y + (1 - e.τ) * e.y' + e.lam * e.y * e.y' ≤ e.bcap
  h513_t : (2 / 100 : ℝ) * e.t ^ 2 ≤ e.B_val
  h513_l2 : e.l2 ≤ e.B_val
  h513_l2' : e.l2' ≤ e.B_val
  h513_l1 : e.l1 + e.D_val + e.Phi2 +
      max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0 ≤ e.B_val
  h513_l1' : e.l1' + e.D_val + e.Phi2 +
      max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0 ≤ e.B_val
  h518_W : (133 / 100 : ℝ) * e.T_val ≤ e.W * e.lam * e.Z
  h518_l1 : e.l1 + e.l1' ≤
      -(34 / 100 : ℝ) * e.d ^ 2 + (105 / 1000 : ℝ) * |e.t * e.d|
  h518_D : (r5 * e.Z / 8) * max (max e.δ 0 / e.L) (max e.δ' 0 / e.R) *
      (e.L - e.R) ^ 2 ≤ e.D_val

lemma Valid.reverse {e : EdgeCapData} (hv : e.Valid) : e.reverse.Valid where
  ha_lb := hv.hb_lb
  hb_lb := hv.ha_lb
  hu_pos := hv.hv_pos
  hv_pos := hv.hu_pos
  habv := by
    change e.b + e.a + e.u ≤ 588 / 1000
    linarith [hv.huab]
  huab := by
    change e.v + e.b + e.a ≤ 588 / 1000
    linarith [hv.habv]
  hZ := by rw [reverse_Z]; exact hv.hZ
  hL_pos := hv.hR_pos
  hR_pos := hv.hL_pos
  hW_nonneg := hv.hW_nonneg
  hL_le := hv.hR_le
  hR_le := hv.hL_le
  hT_nonneg := hv.hT_nonneg
  hH_nonneg := hv.hH_nonneg
  hHplus_nonneg := hv.hHminus_nonneg
  hHminus_nonneg := hv.hHplus_nonneg
  hH_le_bcap := hv.hH_le_bcap
  hH_le_r5 := hv.hH_le_r5
  hy_nonneg := hv.hy'_nonneg
  hy_le_H := hv.hy'_le_H
  hy'_nonneg := hv.hy_nonneg
  hy'_le_H := hv.hy_le_H
  hcontact_fwd := by
    rw [reverse_L0, reverse_U0, reverse_c0, reverse_δ]
    exact hv.hcontact_rev
  hcontact_rev := by
    rw [reverse_L0', reverse_U0', reverse_c0', reverse_δ']
    exact hv.hcontact_fwd
  hdouble := by
    change (1 - e.τ) * e.y' + (1 - e.τ') * e.y + e.reverse.lam * e.y' * e.y ≤ e.bcap
    rw [reverse_lam]
    linarith [hv.hdouble]
  h513_t := by
    rw [reverse_t, reverse_B_val]
    have hsq : (-e.t) ^ 2 = e.t ^ 2 := by ring
    rw [hsq]
    exact hv.h513_t
  h513_l2 := by rw [reverse_l2, reverse_B_val]; exact hv.h513_l2'
  h513_l2' := by rw [reverse_l2', reverse_B_val]; exact hv.h513_l2
  h513_l1 := by
    rw [reverse_l1, reverse_D_val, reverse_Phi2, reverse_Phi1, reverse_B_val]
    exact hv.h513_l1'
  h513_l1' := by
    rw [reverse_l1', reverse_D_val, reverse_Phi2, reverse_Phi1, reverse_B_val]
    exact hv.h513_l1
  h518_W := by
    rw [reverse_lam, reverse_Z]
    exact hv.h518_W
  h518_l1 := by
    rw [reverse_l1, reverse_l1', reverse_d, reverse_t]
    have h1 : e.l1' + e.l1 = e.l1 + e.l1' := by ring
    have h2 : (-e.d) ^ 2 = e.d ^ 2 := by ring
    have h3 : (-e.t) * (-e.d) = e.t * e.d := by ring
    rw [h1, h2, h3]
    exact hv.h518_l1
  h518_D := by
    rw [reverse_Z, reverse_δ, reverse_δ', reverse_D_val]
    change (r5 * e.Z / 8) * max (max e.δ' 0 / e.R) (max e.δ 0 / e.L) *
        (e.R - e.L) ^ 2 ≤ e.D_val
    rw [max_comm]
    have hsq : (e.R - e.L) ^ 2 = (e.L - e.R) ^ 2 := by ring
    rw [hsq]
    exact hv.h518_D

/-! #### Algebraic Identities and Lower Bounds for `EdgeCapData` -/

lemma h_pos {e : EdgeCapData} (hv : e.Valid) : 0 < e.h := by
  unfold h
  linarith [hv.hL_pos, hv.hR_pos]

lemma lam_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.lam := by
  unfold lam
  exact div_nonneg hv.hT_nonneg (mul_nonneg (le_of_lt hv.hu_pos) (le_of_lt hv.hv_pos))

lemma ρ_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.ρ :=
  div_nonneg hv.hHplus_nonneg (le_of_lt hv.hv_pos)

lemma ρ'_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.ρ' :=
  div_nonneg hv.hHminus_nonneg (le_of_lt hv.hu_pos)

lemma U0_pos {e : EdgeCapData} (hv : e.Valid) : 0 < e.U0 := by
  unfold U0 L0 r0
  have ha : (0 : ℝ) < 1 + e.a := by
    have hz : z5 = 264 / 1000 := rfl
    linarith [hv.ha_lb]
  have h1 : 0 ≤ e.ρ := ρ_nonneg hv
  have h2 : 0 < (1 + e.a) / e.Z := div_pos ha hv.hZ
  linarith

lemma B_val_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.B_val := by
  have h0 : (0 : ℝ) ≤ (2 / 100 : ℝ) * e.t ^ 2 := by positivity
  linarith [hv.h513_t]

lemma ν_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.ν := by
  unfold ν
  have h1 : 0 ≤ e.L + e.R + e.W / 2 := by linarith [hv.hL_pos, hv.hR_pos, hv.hW_nonneg]
  exact mul_nonneg h1 (lam_nonneg hv)

lemma μplus_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.μplus := by
  unfold μplus
  exact div_nonneg (le_min (le_of_lt hv.hL_pos) (le_of_lt (h_pos hv))) (le_of_lt hv.hv_pos)

lemma μminus_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.μminus := by
  unfold μminus
  exact div_nonneg (le_min (le_of_lt hv.hR_pos) (le_of_lt (h_pos hv))) (le_of_lt hv.hu_pos)

lemma Splus_eq_ρ {e : EdgeCapData} :
    e.Splus = (e.L + e.h) * e.ρ * e.H - min (e.ν * e.H ^ 2 / 2) (min e.L e.h * e.ρ * e.H) := by
  unfold Splus ρ μplus
  have h1 : (e.L + e.h) / (1 + e.v) * e.H * e.Hplus =
      (e.L + e.h) * (e.Hplus / (1 + e.v)) * e.H := by ring
  have h2 : min e.L e.h / (1 + e.v) * e.H * e.Hplus =
      min e.L e.h * (e.Hplus / (1 + e.v)) * e.H := by ring
  rw [h1, h2]

lemma Sminus_eq_ρ' {e : EdgeCapData} :
    e.Sminus = (e.R + e.h) * e.ρ' * e.H - min (e.ν * e.H ^ 2 / 2) (min e.R e.h * e.ρ' * e.H) := by
  unfold Sminus ρ' μminus
  have h1 : (e.R + e.h) / (1 + e.u) * e.H * e.Hminus =
      (e.R + e.h) * (e.Hminus / (1 + e.u)) * e.H := by ring
  have h2 : min e.R e.h / (1 + e.u) * e.H * e.Hminus =
      min e.R e.h * (e.Hminus / (1 + e.u)) * e.H := by ring
  rw [h1, h2]

lemma Splus_ge_L_mul {e : EdgeCapData} (hv : e.Valid) :
    e.L * e.ρ * e.H ≤ e.Splus := by
  rw [Splus_eq_ρ]
  have h1 : min (e.ν * e.H ^ 2 / 2) (min e.L e.h * e.ρ * e.H) ≤ min e.L e.h * e.ρ * e.H :=
    min_le_right _ _
  have h2 : min e.L e.h * (e.ρ * e.H) ≤ e.h * (e.ρ * e.H) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg (ρ_nonneg hv) hv.hH_nonneg)
  linarith

lemma Splus_ge_h_mul {e : EdgeCapData} (hv : e.Valid) :
    e.h * e.ρ * e.H ≤ e.Splus := by
  rw [Splus_eq_ρ]
  have h1 : min (e.ν * e.H ^ 2 / 2) (min e.L e.h * e.ρ * e.H) ≤ min e.L e.h * e.ρ * e.H :=
    min_le_right _ _
  have h2 : min e.L e.h * (e.ρ * e.H) ≤ e.L * (e.ρ * e.H) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg (ρ_nonneg hv) hv.hH_nonneg)
  linarith

lemma Splus_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.Splus := by
  have h0 : 0 ≤ e.L * e.ρ * e.H :=
    mul_nonneg (mul_nonneg (le_of_lt hv.hL_pos) (ρ_nonneg hv)) hv.hH_nonneg
  linarith [Splus_ge_L_mul hv]

lemma Sminus_ge_R_mul {e : EdgeCapData} (hv : e.Valid) :
    e.R * e.ρ' * e.H ≤ e.Sminus := by
  have hrev := Splus_ge_L_mul hv.reverse
  rw [reverse_ρ, reverse_Splus] at hrev
  exact hrev

lemma Sminus_ge_h_mul {e : EdgeCapData} (hv : e.Valid) :
    e.h * e.ρ' * e.H ≤ e.Sminus := by
  have hrev := Splus_ge_h_mul hv.reverse
  rw [reverse_h, reverse_ρ, reverse_Splus] at hrev
  exact hrev

lemma Sminus_nonneg {e : EdgeCapData} (hv : e.Valid) : 0 ≤ e.Sminus := by
  have hrev := Splus_nonneg hv.reverse
  rw [reverse_Splus] at hrev
  exact hrev

lemma Splus_add_Sminus_ge_quad {e : EdgeCapData} :
    (e.L + e.h) * e.ρ * e.H + (e.R + e.h) * e.ρ' * e.H - e.ν * e.H ^ 2 ≤
      e.Splus + e.Sminus := by
  rw [Splus_eq_ρ, Sminus_eq_ρ']
  have h1 : min (e.ν * e.H ^ 2 / 2) (min e.L e.h * e.ρ * e.H) ≤ e.ν * e.H ^ 2 / 2 :=
    min_le_left _ _
  have h2 : min (e.ν * e.H ^ 2 / 2) (min e.R e.h * e.ρ' * e.H) ≤ e.ν * e.H ^ 2 / 2 :=
    min_le_left _ _
  linarith

private lemma Z_add_one_add_a (e : EdgeCapData) : e.Z + 1 + e.a = S5 - 1 - e.b := by
  unfold Z phiGold S5
  ring

private lemma Z_add_one_add_b (e : EdgeCapData) : e.Z + 1 + e.b = S5 - 1 - e.a := by
  unfold Z phiGold S5
  ring

private lemma coeff_l2_id {e : EdgeCapData} (hZ : e.Z ≠ 0) :
    e.L * e.U0 - 2 * e.h = e.l2 / e.Z + e.L * e.ρ := by
  unfold U0 L0 r0 l2
  have hZab := Z_add_one_add_a e
  field_simp [hZ]
  rw [← hZab]
  ring

private lemma coeff_l1_id {e : EdgeCapData} (hZ : e.Z ≠ 0) :
    e.L * e.U0 - 2 * e.h + 2 * e.h * e.c0' = e.l1 / e.Z + e.L * e.ρ + e.h * e.ρ' := by
  unfold U0 L0 r0 c0' L0' r0' l1
  have hZa := Z_add_one_add_a e
  have hZb := Z_add_one_add_b e
  field_simp [hZ]
  rw [← hZa, ← hZb]
  ring

private lemma coeff_l1'_id {e : EdgeCapData} (hZ : e.Z ≠ 0) :
    e.R * e.U0' - 2 * e.h + 2 * e.h * e.c0 = e.l1' / e.Z + e.R * e.ρ' + e.h * e.ρ := by
  have hrev := coeff_l1_id (e := e.reverse) (by rw [reverse_Z]; exact hZ)
  rw [reverse_U0, reverse_h, reverse_c0', reverse_l1, reverse_Z, reverse_ρ, reverse_ρ'] at hrev
  exact hrev

private lemma phiQuad_sum_eq (e : EdgeCapData) :
    phiQuad (e.u - e.a) + phiQuad (e.v - e.b) = e.Phi2 + e.Phi1 := by
  unfold phiQuad Phi2 Phi1 s w t d
  ring

private lemma core_to_516 {e : EdgeCapData} (hZ : e.Z ≠ 0)
    (hcore : e.L * e.Δ + e.R * e.Δ' - 2 * e.h * e.bcap - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Splus + e.Sminus) :
    e.I_val + (e.Cstar - 2 * e.h) * (e.bcap - e.H) ≤
      (e.Q_val / r5 - e.J_val) * e.H + e.Splus + e.Sminus := by
  unfold I_val
  have hBZ : e.B_val / e.Z = e.Q_val / r5 + e.Cstar - 2 * e.h - e.W - e.J_val := by
    unfold B_val
    field_simp [hZ]
  rw [hBZ] at hcore
  linarith

/-! #### Endpoint Contact Case -/

private lemma core_bound_rev_endpoint {e : EdgeCapData} (hv : e.Valid)
    (hc0' : e.c0' ≤ 0) (hΔ' : e.Δ' ≤ 0) :
    e.L * e.Δ + e.R * e.Δ' - 2 * e.h * e.bcap - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Splus + e.Sminus := by
  have hZpos : 0 < e.Z := hv.hZ
  have hZne : e.Z ≠ 0 := ne_of_gt hZpos
  -- From c0' ≤ 0, deduce 1 + b ≥ Z, hence a + 2*b ≥ gGold > 0.588 ≥ a + b + v, so δ < 0.
  have hZb : e.Z ≤ 1 + e.b := by
    have hL0r0 : e.L0' ≤ e.r0' := by
      unfold c0' at hc0'
      linarith
    have h1r0 : 1 ≤ (1 + e.b) / e.Z := by
      unfold L0' r0' at hL0r0
      linarith [ρ'_nonneg hv]
    exact (one_le_div hZpos).mp h1r0
  have hvb : e.v < e.b := by
    have hab2 : gGold ≤ e.a + 2 * e.b := by
      unfold Z phiGold at hZb
      linarith
    linarith [gGold_gt_588, hv.habv]
  have hδ_neg : e.δ < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hvb) (mul_pos hv.hv_pos hZpos)
  -- Forward contact then yields Δ ≤ U0 * y in every branch.
  have hΔ_le : e.Δ ≤ e.U0 * e.y := by
    rcases hv.hcontact_fwd with ⟨_, hΔ0⟩ | ⟨hδpos, _⟩ | ⟨_, _, hΔU⟩
    · exact le_trans hΔ0 (mul_nonneg (le_of_lt (U0_pos hv)) hv.hy_nonneg)
    · linarith
    · exact hΔU
  have hRΔ' : e.R * e.Δ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv.hR_pos) hΔ'
  have hyb : e.y ≤ e.bcap := le_trans hv.hy_le_H hv.hH_le_bcap
  have h2hb : 2 * e.h * e.y ≤ 2 * e.h * e.bcap :=
    mul_le_mul_of_nonneg_left hyb (by linarith [h_pos hv])
  have hLΔ : e.L * e.Δ ≤ e.L * (e.U0 * e.y) :=
    mul_le_mul_of_nonneg_left hΔ_le (le_of_lt hv.hL_pos)
  have hstep1 : e.L * e.Δ + e.R * e.Δ' - 2 * e.h * e.bcap ≤
      (e.l2 / e.Z + e.L * e.ρ) * e.y := by
    rw [← coeff_l2_id hZne]
    linarith
  have hl2B : e.l2 / e.Z ≤ e.B_val / e.Z :=
    div_le_div_of_nonneg_right hv.h513_l2 (le_of_lt hZpos)
  have hcoeff_nn : 0 ≤ e.B_val / e.Z + e.L * e.ρ := by
    exact add_nonneg (div_nonneg (B_val_nonneg hv) (le_of_lt hZpos))
      (mul_nonneg (le_of_lt hv.hL_pos) (ρ_nonneg hv))
  have hstep2 : (e.l2 / e.Z + e.L * e.ρ) * e.y ≤ (e.B_val / e.Z + e.L * e.ρ) * e.H := by
    calc (e.l2 / e.Z + e.L * e.ρ) * e.y
        ≤ (e.B_val / e.Z + e.L * e.ρ) * e.y :=
          mul_le_mul_of_nonneg_right (by linarith) hv.hy_nonneg
      _ ≤ (e.B_val / e.Z + e.L * e.ρ) * e.H :=
          mul_le_mul_of_nonneg_left hv.hy_le_H hcoeff_nn
  have hWquad : 0 ≤ e.W * e.lam * e.H ^ 2 / 2 := by
    have h1 := hv.hW_nonneg
    have h2 := lam_nonneg hv
    positivity
  have hSp := Splus_ge_L_mul hv
  have hSm := Sminus_nonneg hv
  linarith

/-! #### Two Interior Contacts Case -/

/-- Forward `ε`-elimination step in (5.17). -/
private lemma interior_elim_fwd {e : EdgeCapData} (hv : e.Valid)
    (hint : (0 < e.δ ∧ e.Δ ≤ 2 * (e.L0 - e.τ) * e.y - 2 * (e.τ - e.c0) ^ 2 / e.δ) ∨
            (e.δ ≤ 0 ∧ e.τ = e.c0 ∧ e.Δ ≤ e.U0 * e.y)) :
    e.L * e.Δ + 2 * e.h * (e.τ - e.c0) * e.y' ≤
      e.L * e.U0 * e.y + max e.δ 0 / (2 * e.L) * (e.h * e.y' - e.L * e.y) ^ 2 := by
  rcases hint with ⟨hδpos, hΔ⟩ | ⟨hδle, hτeq, hΔ⟩
  · rw [max_eq_left (le_of_lt hδpos)]
    have hU0 : 2 * (e.L0 - e.c0) = e.U0 := by
      unfold U0 c0
      ring
    have h2Lpos : 0 < 2 * e.L := by linarith [hv.hL_pos]
    have hLΔ : e.L * e.Δ ≤
        e.L * (2 * (e.L0 - e.τ) * e.y - 2 * (e.τ - e.c0) ^ 2 / e.δ) :=
      mul_le_mul_of_nonneg_left hΔ (le_of_lt hv.hL_pos)
    have hsq : 0 ≤ (2 * e.L * (e.τ - e.c0) - e.δ * (e.h * e.y' - e.L * e.y)) ^ 2 /
        (2 * e.L * e.δ) := by
      exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h2Lpos) (le_of_lt hδpos))
    have hcomp :
        e.L * (2 * (e.L0 - e.τ) * e.y - 2 * (e.τ - e.c0) ^ 2 / e.δ) +
          2 * e.h * (e.τ - e.c0) * e.y' =
        e.L * e.U0 * e.y + e.δ / (2 * e.L) * (e.h * e.y' - e.L * e.y) ^ 2 -
          (2 * e.L * (e.τ - e.c0) - e.δ * (e.h * e.y' - e.L * e.y)) ^ 2 /
            (2 * e.L * e.δ) := by
      have hLne : e.L ≠ 0 := ne_of_gt hv.hL_pos
      have hδne : e.δ ≠ 0 := ne_of_gt hδpos
      rw [← hU0]
      field_simp [hLne, hδne]
      ring
    linarith
  · rw [max_eq_right hδle, hτeq]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_div]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hΔ (le_of_lt hv.hL_pos)

/-- The biquadratic polynomial on the right-hand side of (5.17). -/
noncomputable def quadRHS (e : EdgeCapData) (Y Y' : ℝ) : ℝ :=
  (e.l1 / e.Z + e.L * e.ρ + e.h * e.ρ') * Y +
  (e.l1' / e.Z + e.R * e.ρ' + e.h * e.ρ) * Y' -
  2 * e.h * e.lam * Y * Y' +
  max e.δ 0 / (2 * e.L) * (e.h * Y' - e.L * Y) ^ 2 +
  max e.δ' 0 / (2 * e.R) * (e.h * Y - e.R * Y') ^ 2

private lemma reverse_quadRHS (e : EdgeCapData) (Y Y' : ℝ) :
    e.reverse.quadRHS Y Y' = e.quadRHS Y' Y := by
  unfold quadRHS
  rw [reverse_l1, reverse_l1', reverse_Z, reverse_h, reverse_ρ, reverse_ρ',
    reverse_lam, reverse_δ, reverse_δ']
  change (e.l1' / e.Z + e.R * e.ρ' + e.h * e.ρ) * Y +
    (e.l1 / e.Z + e.L * e.ρ + e.h * e.ρ') * Y' -
    2 * e.h * e.lam * Y * Y' +
    max e.δ' 0 / (2 * e.R) * (e.h * Y' - e.R * Y) ^ 2 +
    max e.δ 0 / (2 * e.L) * (e.h * Y - e.L * Y') ^ 2 = _
  ring

/-- Inequality (5.17) for two interior contacts. -/
private lemma two_interior_517 {e : EdgeCapData} (hv : e.Valid)
    (hfwd : (0 < e.δ ∧ e.Δ ≤ 2 * (e.L0 - e.τ) * e.y - 2 * (e.τ - e.c0) ^ 2 / e.δ) ∨
            (e.δ ≤ 0 ∧ e.τ = e.c0 ∧ e.Δ ≤ e.U0 * e.y))
    (hrev : (0 < e.δ' ∧ e.Δ' ≤ 2 * (e.L0' - e.τ') * e.y' - 2 * (e.τ' - e.c0') ^ 2 / e.δ') ∨
            (e.δ' ≤ 0 ∧ e.τ' = e.c0' ∧ e.Δ' ≤ e.U0' * e.y')) :
    e.L * e.Δ + e.R * e.Δ' - 2 * e.h * e.bcap ≤ e.quadRHS e.y e.y' := by
  have hZne : e.Z ≠ 0 := ne_of_gt hv.hZ
  have h1 := interior_elim_fwd hv hfwd
  have h2 : e.R * e.Δ' + 2 * e.h * (e.τ' - e.c0') * e.y ≤
      e.R * e.U0' * e.y' + max e.δ' 0 / (2 * e.R) * (e.h * e.y - e.R * e.y') ^ 2 := by
    have h2' := interior_elim_fwd hv.reverse (by
      rw [reverse_L0, reverse_U0, reverse_c0, reverse_δ]
      exact hrev)
    rw [reverse_U0, reverse_h, reverse_c0, reverse_δ] at h2'
    exact h2'
  have h512 : 2 * e.h * ((1 - e.τ') * e.y + (1 - e.τ) * e.y' + e.lam * e.y * e.y') ≤
      2 * e.h * e.bcap :=
    mul_le_mul_of_nonneg_left hv.hdouble (by linarith [h_pos hv])
  have hc1 := coeff_l1_id hZne
  have hc2 := coeff_l1'_id hZne
  unfold quadRHS
  rw [← hc1, ← hc2]
  linarith

/-- Corner reduction: `quadRHS` is convex in each variable separately on `[0, H]^2`. -/
private lemma quadRHS_le_max_corners {e : EdgeCapData} (hv : e.Valid)
    {Y Y' : ℝ} (hY0 : 0 ≤ Y) (hYH : Y ≤ e.H) (hY'0 : 0 ≤ Y') (hY'H : Y' ≤ e.H) :
    e.quadRHS Y Y' ≤
      max (max (e.quadRHS 0 0) (e.quadRHS e.H 0))
          (max (e.quadRHS 0 e.H) (e.quadRHS e.H e.H)) := by
  have hquad_Y : ∀ z : ℝ, e.quadRHS Y z ≤ max (e.quadRHS 0 z) (e.quadRHS e.H z) := by
    intro z
    set A := max e.δ 0 / (2 * e.L) * e.L ^ 2 + max e.δ' 0 / (2 * e.R) * e.h ^ 2
    set B := (e.l1 / e.Z + e.L * e.ρ + e.h * e.ρ') - 2 * e.h * e.lam * z -
      max e.δ 0 / (2 * e.L) * (2 * e.h * e.L * z) -
      max e.δ' 0 / (2 * e.R) * (2 * e.h * e.R * z)
    set C := e.quadRHS 0 z
    have hA : 0 ≤ A := by
      have hL := hv.hL_pos
      have hR := hv.hR_pos
      have h1 : 0 ≤ max e.δ 0 := le_max_right _ _
      have h2 : 0 ≤ max e.δ' 0 := le_max_right _ _
      positivity
    have hform : ∀ t : ℝ, e.quadRHS t z = A * t ^ 2 + B * t + C := by
      intro t
      dsimp only [A, B, C, quadRHS]
      ring
    rw [hform Y, hform e.H]
    exact quad_le_max_endpoints hA hY0 hYH
  have hquad_Y' : ∀ x : ℝ, e.quadRHS x Y' ≤ max (e.quadRHS x 0) (e.quadRHS x e.H) := by
    intro x
    have hrev := quad_le_max_endpoints (H := e.H) (x := Y')
      (A := max e.δ 0 / (2 * e.L) * e.h ^ 2 + max e.δ' 0 / (2 * e.R) * e.R ^ 2)
      (B := (e.l1' / e.Z + e.R * e.ρ' + e.h * e.ρ) - 2 * e.h * e.lam * x -
        max e.δ 0 / (2 * e.L) * (2 * e.h * e.L * x) -
        max e.δ' 0 / (2 * e.R) * (2 * e.h * e.R * x))
      (C := e.quadRHS x 0)
      (by
        have hL := hv.hL_pos
        have hR := hv.hR_pos
        have h1 : 0 ≤ max e.δ 0 := le_max_right _ _
        have h2 : 0 ≤ max e.δ' 0 := le_max_right _ _
        positivity) hY'0 hY'H
    have hform : ∀ t : ℝ, e.quadRHS x t =
        (max e.δ 0 / (2 * e.L) * e.h ^ 2 + max e.δ' 0 / (2 * e.R) * e.R ^ 2) * t ^ 2 +
        ((e.l1' / e.Z + e.R * e.ρ' + e.h * e.ρ) - 2 * e.h * e.lam * x -
          max e.δ 0 / (2 * e.L) * (2 * e.h * e.L * x) -
          max e.δ' 0 / (2 * e.R) * (2 * e.h * e.R * x)) * t +
        e.quadRHS x 0 := by
      intro t
      dsimp only [quadRHS]
      ring
    rw [hform Y', hform e.H]
    exact hrev
  have hstep1 := hquad_Y Y'
  have hstep2 := hquad_Y' 0
  have hstep3 := hquad_Y' e.H
  exact le_trans hstep1 (max_le (le_trans hstep2 (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))))
    (le_trans hstep3 (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-- Corner `(0, 0)` bound. -/
private lemma corner_00 {e : EdgeCapData} (hv : e.Valid) :
    e.quadRHS 0 0 - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Splus + e.Sminus := by
  have h00 : e.quadRHS 0 0 = 0 := by unfold quadRHS; ring
  rw [h00]
  have hWquad : 0 ≤ e.W * e.lam * e.H ^ 2 / 2 := by
    have h1 := hv.hW_nonneg
    have h2 := lam_nonneg hv
    positivity
  have hBH : 0 ≤ e.B_val / e.Z * e.H :=
    mul_nonneg (div_nonneg (B_val_nonneg hv) (le_of_lt hv.hZ)) hv.hH_nonneg
  linarith [Splus_nonneg hv, Sminus_nonneg hv]

/-- Corner `(H, H)` bound. -/
private lemma corner_HH {e : EdgeCapData} (hv : e.Valid) :
    e.quadRHS e.H e.H - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Splus + e.Sminus := by
  have hZpos : 0 < e.Z := hv.hZ
  have hZne : e.Z ≠ 0 := ne_of_gt hZpos
  have hr5 : 0 < r5 := r5_pos
  -- Exact rewrite of quadRHS H H - W * lam * H^2 / 2
  have hexpand : e.quadRHS e.H e.H - e.W * e.lam * e.H ^ 2 / 2 =
      (e.l1 + e.l1') / e.Z * e.H +
      ((e.L + e.h) * e.ρ * e.H + (e.R + e.h) * e.ρ' * e.H - e.ν * e.H ^ 2) +
      (max e.δ 0 / (8 * e.L) + max e.δ' 0 / (8 * e.R)) * (e.L - e.R) ^ 2 * e.H ^ 2 := by
    unfold quadRHS ν h
    ring
  -- Bound the two squares by 2 * D_val / Z * H using H ≤ r5 and (5.18)
  have hsquares :
      (max e.δ 0 / (8 * e.L) + max e.δ' 0 / (8 * e.R)) * (e.L - e.R) ^ 2 * e.H ^ 2 ≤
        2 * e.D_val / e.Z * e.H := by
    set M := max (max e.δ 0 / e.L) (max e.δ' 0 / e.R)
    have hM_nn : 0 ≤ M :=
      le_trans (div_nonneg (le_max_right _ _) (le_of_lt hv.hL_pos)) (le_max_left _ _)
    have hsum_le : max e.δ 0 / (8 * e.L) + max e.δ' 0 / (8 * e.R) ≤ M / 4 := by
      have h1 : max e.δ 0 / e.L ≤ M := le_max_left _ _
      have h2 : max e.δ' 0 / e.R ≤ M := le_max_right _ _
      have h1' : max e.δ 0 / (8 * e.L) = max e.δ 0 / e.L / 8 := by ring
      have h2' : max e.δ' 0 / (8 * e.R) = max e.δ' 0 / e.R / 8 := by ring
      linarith
    have hH2 : e.H ^ 2 ≤ r5 * e.H := by
      nlinarith [hv.hH_nonneg, hv.hH_le_r5]
    have hstep1 :
        (max e.δ 0 / (8 * e.L) + max e.δ' 0 / (8 * e.R)) * (e.L - e.R) ^ 2 * e.H ^ 2 ≤
          M / 4 * (e.L - e.R) ^ 2 * (r5 * e.H) := by
      have hA : (max e.δ 0 / (8 * e.L) + max e.δ' 0 / (8 * e.R)) * (e.L - e.R) ^ 2 ≤
          M / 4 * (e.L - e.R) ^ 2 :=
        mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
      calc (max e.δ 0 / (8 * e.L) + max e.δ' 0 / (8 * e.R)) * (e.L - e.R) ^ 2 * e.H ^ 2
          ≤ M / 4 * (e.L - e.R) ^ 2 * e.H ^ 2 :=
            mul_le_mul_of_nonneg_right hA (sq_nonneg e.H)
        _ ≤ M / 4 * (e.L - e.R) ^ 2 * (r5 * e.H) :=
            mul_le_mul_of_nonneg_left hH2 (mul_nonneg (by linarith) (sq_nonneg _))
    have hstep2 : M / 4 * (e.L - e.R) ^ 2 * (r5 * e.H) =
        2 * ((r5 * e.Z / 8) * M * (e.L - e.R) ^ 2) / e.Z * e.H := by
      field_simp [hZne]
      ring
    have hstep3 : 2 * ((r5 * e.Z / 8) * M * (e.L - e.R) ^ 2) / e.Z * e.H ≤
        2 * e.D_val / e.Z * e.H := by
      have hD := hv.h518_D
      have hdiv : 2 * ((r5 * e.Z / 8) * M * (e.L - e.R) ^ 2) / e.Z ≤ 2 * e.D_val / e.Z :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hZpos)
      exact mul_le_mul_of_nonneg_right hdiv hv.hH_nonneg
    linarith
  -- Bound l1 + l1' + 2 * D_val ≤ 0.02 * t^2 ≤ B_val
  have hl1D : e.l1 + e.l1' + 2 * e.D_val ≤ e.B_val := by
    have hquad : (0 : ℝ) ≤ (1 / 10 * |e.t| - 525 / 1000 * |e.d|) ^ 2 := sq_nonneg _
    have habs : |e.t * e.d| = |e.t| * |e.d| := abs_mul e.t e.d
    have ht2 : |e.t| ^ 2 = e.t ^ 2 := sq_abs e.t
    have hd2 : |e.d| ^ 2 = e.d ^ 2 := sq_abs e.d
    have hDdef : e.D_val = (2 / 100 : ℝ) * e.d ^ 2 + (5 / 1000 : ℝ) * e.t ^ 2 := rfl
    have hle_t : e.l1 + e.l1' + 2 * e.D_val ≤ (2 / 100 : ℝ) * e.t ^ 2 := by
      nlinarith [hv.h518_l1]
    exact le_trans hle_t hv.h513_t
  have hlin : (e.l1 + e.l1') / e.Z * e.H + 2 * e.D_val / e.Z * e.H ≤ e.B_val / e.Z * e.H := by
    have heq : (e.l1 + e.l1') / e.Z * e.H + 2 * e.D_val / e.Z * e.H =
        (e.l1 + e.l1' + 2 * e.D_val) / e.Z * e.H := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hl1D (le_of_lt hZpos)) hv.hH_nonneg
  have hS := Splus_add_Sminus_ge_quad (e := e)
  linarith

/-- Corner `(H, 0)` bound. -/
private lemma corner_H0 {e : EdgeCapData} (hv : e.Valid) :
    e.quadRHS e.H 0 - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Splus + e.Sminus := by
  have hZpos : 0 < e.Z := hv.hZ
  have hZne : e.Z ≠ 0 := ne_of_gt hZpos
  have hLne : e.L ≠ 0 := ne_of_gt hv.hL_pos
  have hRne : e.R ≠ 0 := ne_of_gt hv.hR_pos
  have hr5 : 0 < r5 := r5_pos
  have hr5Z : 0 < r5 * e.Z := mul_pos hr5 hZpos
  -- Rewrite quadRHS H 0 - W * lam * H^2 / 2
  have hexpand : e.quadRHS e.H 0 - e.W * e.lam * e.H ^ 2 / 2 =
      e.l1 / e.Z * e.H + (e.L * e.ρ + e.h * e.ρ') * e.H +
      e.H ^ 2 / 2 * (e.L * max e.δ 0 + e.h ^ 2 / e.R * max e.δ' 0 - e.W * e.lam) := by
    unfold quadRHS
    field_simp [hLne, hRne]
    ring
  -- Decomposition h^2 / R = L + (L - R)^2 / (4 * R)
  have hhR : e.h ^ 2 / e.R = e.L + (e.L - e.R) ^ 2 / (4 * e.R) := by
    unfold h
    field_simp [hRne]
    ring
  -- Bound Z * max δ 0 and Z * max δ' 0 via phiQuad_bound
  have hZδ : e.Z * max e.δ 0 = max (e.v - e.b) 0 / (1 + e.v) := by
    unfold δ
    have hden : 0 < (1 + e.v) * e.Z := mul_pos hv.hv_pos hZpos
    by_cases hvb : 0 ≤ e.v - e.b
    · have h0 : 0 ≤ (e.v - e.b) / ((1 + e.v) * e.Z) := div_nonneg hvb (le_of_lt hden)
      rw [max_eq_left h0, max_eq_left hvb]
      field_simp [hZne, ne_of_gt hv.hv_pos]
    · have hvb' : e.v - e.b < 0 := lt_of_not_ge hvb
      have h0 : (e.v - e.b) / ((1 + e.v) * e.Z) ≤ 0 :=
        le_of_lt (div_neg_of_neg_of_pos hvb' hden)
      rw [max_eq_right h0, max_eq_right (le_of_lt hvb')]
      simp
  have hZδ' : e.Z * max e.δ' 0 = max (e.u - e.a) 0 / (1 + e.u) := by
    unfold δ'
    have hden : 0 < (1 + e.u) * e.Z := mul_pos hv.hu_pos hZpos
    by_cases hua : 0 ≤ e.u - e.a
    · have h0 : 0 ≤ (e.u - e.a) / ((1 + e.u) * e.Z) := div_nonneg hua (le_of_lt hden)
      rw [max_eq_left h0, max_eq_left hua]
      field_simp [hZne, ne_of_gt hv.hu_pos]
    · have hua' : e.u - e.a < 0 := lt_of_not_ge hua
      have h0 : (e.u - e.a) / ((1 + e.u) * e.Z) ≤ 0 :=
        le_of_lt (div_neg_of_neg_of_pos hua' hden)
      rw [max_eq_right h0, max_eq_right (le_of_lt hua')]
      simp
  have hphi_u : (665 / 1000 : ℝ) * r5 * (e.Z * max e.δ' 0) ≤ phiQuad (e.u - e.a) := by
    rw [hZδ']
    apply phiQuad_bound
    have hz : z5 = 264 / 1000 := rfl
    linarith [hv.ha_lb]
  have hphi_v : (665 / 1000 : ℝ) * r5 * (e.Z * max e.δ 0) ≤ phiQuad (e.v - e.b) := by
    rw [hZδ]
    apply phiQuad_bound
    have hz : z5 = 264 / 1000 := rfl
    linarith [hv.hb_lb]
  -- Bound r5 * Z / 2 * (L * δ+ + h^2/R * δ'+ - W * lam)
  have hbrack :
      r5 * e.Z / 2 * (e.L * max e.δ 0 + e.h ^ 2 / e.R * max e.δ' 0 - e.W * e.lam) ≤
        e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0 := by
    rw [hhR]
    have hsum_δ_nn : 0 ≤ max e.δ 0 + max e.δ' 0 := by
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hLterm :
        r5 * e.Z / 2 * (e.L * (max e.δ 0 + max e.δ' 0)) ≤
          (665 / 1000 : ℝ) * r5 * (e.Z * max e.δ 0 + e.Z * max e.δ' 0) := by
      have h1 : e.L * (max e.δ 0 + max e.δ' 0) ≤ (133 / 100 : ℝ) * (max e.δ 0 + max e.δ' 0) :=
        mul_le_mul_of_nonneg_right hv.hL_le hsum_δ_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ r5 * e.Z / 2 by positivity)
      linarith
    have hDterm :
        r5 * e.Z / 2 * ((e.L - e.R) ^ 2 / (4 * e.R) * max e.δ' 0) ≤ e.D_val := by
      have h1 : max e.δ' 0 / e.R ≤ max (max e.δ 0 / e.L) (max e.δ' 0 / e.R) := le_max_right _ _
      have h2 : (r5 * e.Z / 8) * (max e.δ' 0 / e.R) * (e.L - e.R) ^ 2 ≤
          (r5 * e.Z / 8) * max (max e.δ 0 / e.L) (max e.δ' 0 / e.R) * (e.L - e.R) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by positivity)) (sq_nonneg _)
      have heq : r5 * e.Z / 2 * ((e.L - e.R) ^ 2 / (4 * e.R) * max e.δ' 0) =
          (r5 * e.Z / 8) * (max e.δ' 0 / e.R) * (e.L - e.R) ^ 2 := by ring
      linarith [hv.h518_D]
    have hWterm : (665 / 1000 : ℝ) * r5 * e.T_val ≤ r5 * e.Z / 2 * (e.W * e.lam) := by
      have h1 := mul_le_mul_of_nonneg_left hv.h518_W (show (0 : ℝ) ≤ r5 / 2 by positivity)
      linarith
    have hphisum := phiQuad_sum_eq e
    have hmax : e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val ≤
        max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0 := le_max_left _ _
    have hrearr :
        r5 * e.Z / 2 * (e.L * max e.δ 0 + (e.L + (e.L - e.R) ^ 2 / (4 * e.R)) * max e.δ' 0 -
          e.W * e.lam) =
        r5 * e.Z / 2 * (e.L * (max e.δ 0 + max e.δ' 0)) +
        r5 * e.Z / 2 * ((e.L - e.R) ^ 2 / (4 * e.R) * max e.δ' 0) -
        r5 * e.Z / 2 * (e.W * e.lam) := by ring
    linarith
  -- Multiply by H^2 / (r5 * Z) and use H^2 / r5 ≤ H
  have hquad_le :
      e.H ^ 2 / 2 * (e.L * max e.δ 0 + e.h ^ 2 / e.R * max e.δ' 0 - e.W * e.lam) ≤
        (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) / e.Z * e.H := by
    have hfac :
        e.H ^ 2 / 2 * (e.L * max e.δ 0 + e.h ^ 2 / e.R * max e.δ' 0 - e.W * e.lam) =
          e.H ^ 2 / (r5 * e.Z) *
            (r5 * e.Z / 2 * (e.L * max e.δ 0 + e.h ^ 2 / e.R * max e.δ' 0 - e.W * e.lam)) := by
      field_simp [ne_of_gt hr5, hZne]
    rw [hfac]
    have hstep1 :
        e.H ^ 2 / (r5 * e.Z) *
            (r5 * e.Z / 2 * (e.L * max e.δ 0 + e.h ^ 2 / e.R * max e.δ' 0 - e.W * e.lam)) ≤
          e.H ^ 2 / (r5 * e.Z) *
            (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) :=
      mul_le_mul_of_nonneg_left hbrack (div_nonneg (sq_nonneg e.H) (le_of_lt hr5Z))
    have hpos_rhs : 0 ≤ e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0 := by
      have hD0 : 0 ≤ e.D_val := by unfold D_val; positivity
      have hP20 : 0 ≤ e.Phi2 := by unfold Phi2; positivity
      have hm0 : 0 ≤ max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0 := le_max_right _ _
      linarith
    have hH2Z : e.H ^ 2 / (r5 * e.Z) ≤ e.H / e.Z := by
      rw [div_le_div_iff₀ hr5Z hZpos]
      have hH2 : e.H ^ 2 ≤ r5 * e.H := by nlinarith [hv.hH_nonneg, hv.hH_le_r5]
      nlinarith
    have hstep2 :
        e.H ^ 2 / (r5 * e.Z) *
            (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) ≤
          e.H / e.Z *
            (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) :=
      mul_le_mul_of_nonneg_right hH2Z hpos_rhs
    have heq :
        e.H / e.Z * (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) =
          (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) / e.Z * e.H := by
      ring
    linarith
  have h513 :
      (e.l1 + (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0)) / e.Z * e.H ≤
        e.B_val / e.Z * e.H := by
    have h1 : e.l1 + (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) ≤
        e.B_val := by linarith [hv.h513_l1]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (le_of_lt hZpos)) hv.hH_nonneg
  have hS1 := Splus_ge_L_mul hv
  have hS2 := Sminus_ge_h_mul hv
  have hlin_comb :
      e.l1 / e.Z * e.H +
        (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0) / e.Z * e.H =
      (e.l1 + (e.D_val + e.Phi2 + max (e.Phi1 - (665 / 1000 : ℝ) * r5 * e.T_val) 0)) / e.Z * e.H :=
    by ring
  linarith

/-- Corner `(0, H)` bound obtained by edge reversal. -/
private lemma corner_0H {e : EdgeCapData} (hv : e.Valid) :
    e.quadRHS 0 e.H - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Splus + e.Sminus := by
  have hrev := corner_H0 hv.reverse
  rw [reverse_quadRHS, reverse_lam, reverse_B_val, reverse_Z, reverse_Splus, reverse_Sminus] at hrev
  change e.quadRHS 0 e.H - e.W * e.lam * e.H ^ 2 / 2 ≤
      e.B_val / e.Z * e.H + e.Sminus + e.Splus at hrev
  linarith

end EdgeCapData

/-- Single-cap contact bound (Section 5.5, equation (5.16)):
covers both endpoint-contact cases and the two-interior-contacts four-corner bound. -/
theorem single_cap_bound (e : EdgeCapData) (hv : e.Valid) :
    e.I_val + (e.Cstar - 2 * e.h) * (e.bcap - e.H) ≤
      (e.Q_val / r5 - e.J_val) * e.H + e.Splus + e.Sminus := by
  apply EdgeCapData.core_to_516 (ne_of_gt hv.hZ)
  rcases hv.hcontact_rev with ⟨hc0', hΔ'⟩ | hrev_int
  · exact EdgeCapData.core_bound_rev_endpoint hv hc0' hΔ'
  · rcases hv.hcontact_fwd with ⟨hc0, hΔ⟩ | hfwd_int
    · have hrev := EdgeCapData.core_bound_rev_endpoint hv.reverse
        (by rw [EdgeCapData.reverse_c0']; exact hc0) hΔ
      rw [EdgeCapData.reverse_h, EdgeCapData.reverse_lam, EdgeCapData.reverse_B_val,
        EdgeCapData.reverse_Z, EdgeCapData.reverse_Splus, EdgeCapData.reverse_Sminus] at hrev
      change e.R * e.Δ' + e.L * e.Δ - 2 * e.h * e.bcap - e.W * e.lam * e.H ^ 2 / 2 ≤
        e.B_val / e.Z * e.H + e.Sminus + e.Splus at hrev
      linarith
    · have h517 := EdgeCapData.two_interior_517 hv hfwd_int hrev_int
      have hmax := EdgeCapData.quadRHS_le_max_corners hv
        hv.hy_nonneg hv.hy_le_H hv.hy'_nonneg hv.hy'_le_H
      have hc00 := EdgeCapData.corner_00 hv
      have hcH0 := EdgeCapData.corner_H0 hv
      have hc0H := EdgeCapData.corner_0H hv
      have hcHH := EdgeCapData.corner_HH hv
      have hbound : max (max (e.quadRHS 0 0) (e.quadRHS e.H 0))
          (max (e.quadRHS 0 e.H) (e.quadRHS e.H e.H)) ≤
          e.W * e.lam * e.H ^ 2 / 2 + (e.B_val / e.Z * e.H + e.Splus + e.Sminus) := by
        exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
      linarith

/-! ### Consecutive-Cap Coupling Helper -/

/-- Effective residual coupling coefficient `Ghat = G_j - min {μ+_j, μ-_{j+1}, ν_j, ν_{j+1}}`. -/
noncomputable def GhatPair (e₁ e₂ : EdgeCapData) : ℝ :=
  e₁.G_val - min (min e₁.μplus e₂.μminus) (min e₁.ν e₂.ν)

/-- Nonnegativity of `Ghat_j` (Section 5.4: `G_j ≥ μ+_j`). -/
lemma GhatPair_nonneg {e₁ e₂ : EdgeCapData} (hv₁ : e₁.Valid) (hU₁ : 0 ≤ e₁.U) :
    0 ≤ GhatPair e₁ e₂ := by
  unfold GhatPair EdgeCapData.G_val EdgeCapData.Wscript EdgeCapData.μplus
  have hmin : min (min (min e₁.L e₁.h / (1 + e₁.v)) e₂.μminus) (min e₁.ν e₂.ν) ≤
      min e₁.L e₁.h / (1 + e₁.v) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hnum : min e₁.L e₁.h ≤ (3 / 2 : ℝ) * (e₁.L + e₁.W) + (1 / 2 : ℝ) * (e₁.U + e₁.R) := by
    have h1 : min e₁.L e₁.h ≤ e₁.L := min_le_left _ _
    linarith [hv₁.hL_pos, hv₁.hR_pos, hv₁.hW_nonneg]
  have hdiv : min e₁.L e₁.h / (1 + e₁.v) ≤
      ((3 / 2 : ℝ) * (e₁.L + e₁.W) + (1 / 2 : ℝ) * (e₁.U + e₁.R)) / (1 + e₁.v) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hv₁.hv_pos)
  linarith

/-- Consecutive-cap coupling `S+_j + S-_{j+1} ≤ Ghat_j * H_j * H_{j+1}` from Section 5.6. -/
theorem Splus_add_Sminus_le {e₁ e₂ : EdgeCapData}
    (hv₁ : e₁.Valid) (hv₂ : e₂.Valid)
    (hu_eq : e₂.u = e₁.v) (hL_eq : e₂.L = e₁.U) (hR_eq : e₂.R = e₁.W)
    (hHp : e₁.Hplus = e₂.H) (hHm : e₂.Hminus = e₁.H) :
    e₁.Splus + e₂.Sminus ≤ GhatPair e₁ e₂ * e₁.H * e₂.H := by
  have hpos_part :
      (e₁.L + e₁.h) / (1 + e₁.v) * e₁.H * e₁.Hplus +
        (e₂.R + e₂.h) / (1 + e₂.u) * e₂.H * e₂.Hminus =
      e₁.G_val * e₁.H * e₂.H := by
    rw [hu_eq, hHp, hHm]
    unfold EdgeCapData.G_val EdgeCapData.Wscript EdgeCapData.h
    rw [hL_eq, hR_eq]
    ring
  have hneg_part := min_quad_coupling
    (EdgeCapData.μplus_nonneg hv₁) (EdgeCapData.μminus_nonneg hv₂)
    (EdgeCapData.ν_nonneg hv₁) (EdgeCapData.ν_nonneg hv₂)
    hv₁.hH_nonneg hv₂.hH_nonneg
  unfold EdgeCapData.Splus EdgeCapData.Sminus GhatPair
  have hswap : e₂.μminus * e₂.H * e₂.Hminus = e₂.μminus * e₁.H * e₂.H := by
    rw [hHm]; ring
  have hHp_eq : e₁.μplus * e₁.H * e₁.Hplus = e₁.μplus * e₁.H * e₂.H := by
    rw [hHp]
  rw [hswap, hHp_eq]
  linarith

/-! ### 4. Global Master Inequality and Contradiction Theorem (Section 5.6) -/

private lemma sum_fin5_shift (f : Fin 5 → ℝ) :
    ∑ j : Fin 5, f (j + 1) = ∑ j : Fin 5, f j := by
  simp [Fin.sum_univ_five]
  ring

/-- Master inequality (5.19) obtained by summing (5.16) over the 5 edges and coupling
adjacent `S+_j + S-_{j+1}` terms. -/
theorem kuperberg_master_ineq
    (w A A0 I H bcap J Ghat Splus Sminus h_edge : Fin 5 → ℝ)
    (areaK Q_val Cstar : ℝ)
    (h515 : ∑ i : Fin 5, w i * (A i - kappa * areaK) =
      (∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2)) + ∑ j : Fin 5, I j)
    (hQ_bound : ∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2) ≤ -Q_val)
    (h516 : ∀ j : Fin 5,
      I j + (Cstar - 2 * h_edge j) * (bcap j - H j) ≤
        (Q_val / r5 - J j) * H j + Splus j + Sminus j)
    (hcouple : ∀ j : Fin 5, Splus j + Sminus (j + 1) ≤ Ghat j * H j * H (j + 1)) :
    ∑ i : Fin 5, w i * (A i - kappa * areaK) ≤
      -Q_val * (1 - (∑ j : Fin 5, H j) / r5) -
      ∑ j : Fin 5, (Cstar - 2 * h_edge j) * (bcap j - H j) +
      ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) := by
  have hsum516 :
      ∑ j : Fin 5, (I j + (Cstar - 2 * h_edge j) * (bcap j - H j)) ≤
        ∑ j : Fin 5, ((Q_val / r5 - J j) * H j + Splus j + Sminus j) :=
    Finset.sum_le_sum (fun j _ => h516 j)
  have hS_sum :
      ∑ j : Fin 5, Splus j + ∑ j : Fin 5, Sminus j ≤
        ∑ j : Fin 5, Ghat j * H j * H (j + 1) := by
    rw [← sum_fin5_shift Sminus, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => hcouple j)
  have hQ_sum : ∑ j : Fin 5, (Q_val / r5) * H j = Q_val * ((∑ j : Fin 5, H j) / r5) := by
    rw [← Finset.mul_sum]
    ring
  have hrhs_split :
      ∑ j : Fin 5, ((Q_val / r5 - J j) * H j + Splus j + Sminus j) =
        (∑ j : Fin 5, (Q_val / r5) * H j) +
        (∑ j : Fin 5, (-J j * H j)) +
        (∑ j : Fin 5, Splus j + ∑ j : Fin 5, Sminus j) := by
    have hpt : ∀ j : Fin 5, (Q_val / r5 - J j) * H j + Splus j + Sminus j =
        (Q_val / r5) * H j + (-J j * H j) + (Splus j + Sminus j) := fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  have hquad_split :
      ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) =
        (∑ j : Fin 5, (-J j * H j)) + ∑ j : Fin 5, Ghat j * H j * H (j + 1) :=
    Finset.sum_add_distrib
  rw [Finset.sum_add_distrib] at hsum516
  linarith

/-- Equality-case cap vanishing (Section 5.6): when `A_i ≥ κ |K|` and `2 * h_j < Cstar`,
all heights `H_j`, cap areas `b_j`, and pentagon advantage `Q` vanish. -/
theorem kuperberg_caps_vanish
    (w A A0 I H bcap J Ghat Splus Sminus h_edge : Fin 5 → ℝ)
    (areaK Q_val Cstar : ℝ)
    (hw : ∀ i : Fin 5, 0 < w i)
    (hA : ∀ i : Fin 5, kappa * areaK ≤ A i)
    (h515 : ∑ i : Fin 5, w i * (A i - kappa * areaK) =
      (∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2)) + ∑ j : Fin 5, I j)
    (hQ_bound : ∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2) ≤ -Q_val)
    (hQ_nonneg : 0 ≤ Q_val)
    (hH_nonneg : ∀ j : Fin 5, 0 ≤ H j)
    (hH_le_b : ∀ j : Fin 5, H j ≤ bcap j)
    (hsum_H_le : ∑ j : Fin 5, H j ≤ r5)
    (hC_gt : ∀ j : Fin 5, 2 * h_edge j < Cstar)
    (hG_nonneg : ∀ j : Fin 5, 0 ≤ Ghat j)
    (h516 : ∀ j : Fin 5,
      I j + (Cstar - 2 * h_edge j) * (bcap j - H j) ≤
        (Q_val / r5 - J j) * H j + Splus j + Sminus j)
    (hcouple : ∀ j : Fin 5, Splus j + Sminus (j + 1) ≤ Ghat j * H j * H (j + 1))
    (h514 : ∀ j : Fin 5, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      r5 * Ghat j * x * (1 - x) < x * J j + (1 - x) * J (j + 1)) :
    Q_val = 0 ∧ (∀ j : Fin 5, H j = 0) ∧ (∀ j : Fin 5, bcap j = 0) := by
  have hLHS : 0 ≤ ∑ i : Fin 5, w i * (A i - kappa * areaK) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hw i)) (sub_nonneg.mpr (hA i)))
  have hmaster := kuperberg_master_ineq w A A0 I H bcap J Ghat Splus Sminus h_edge
    areaK Q_val Cstar h515 hQ_bound h516 hcouple
  have hQterm : -Q_val * (1 - (∑ j : Fin 5, H j) / r5) ≤ 0 := by
    have hdiv : (∑ j : Fin 5, H j) / r5 ≤ 1 := div_le_one_of_le₀ hsum_H_le (le_of_lt r5_pos)
    nlinarith
  have hbterm : 0 ≤ ∑ j : Fin 5, (Cstar - 2 * h_edge j) * (bcap j - H j) :=
    Finset.sum_nonneg (fun j _ =>
      mul_nonneg (sub_nonneg.mpr (le_of_lt (hC_gt j))) (sub_nonneg.mpr (hH_le_b j)))
  have hquad_nn : 0 ≤ ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) := by linarith
  have hsum_nn : 0 ≤ ∑ j : Fin 5, H j := Finset.sum_nonneg (fun j _ => hH_nonneg j)
  have hsum_zero : ∑ j : Fin 5, H j = 0 := by
    rcases eq_or_lt_of_le hsum_nn with h0 | hpos
    · exact h0.symm
    · have hneg := five_cycle_quad_max_of_le J Ghat H hH_nonneg hG_nonneg hpos hsum_H_le h514
      linarith
  have hH_zero : ∀ j : Fin 5, H j = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hH_nonneg k)).mp hsum_zero j
      (Finset.mem_univ j)
  have hquad_zero : ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) = 0 := by
    simp [hH_zero]
  have hb_eq : ∑ j : Fin 5, (Cstar - 2 * h_edge j) * (bcap j - H j) =
      ∑ j : Fin 5, (Cstar - 2 * h_edge j) * bcap j := by
    simp [hH_zero]
  rw [hsum_zero, zero_div, sub_zero, mul_one, hquad_zero, add_zero, hb_eq] at hmaster
  have hb_nn : 0 ≤ ∑ j : Fin 5, (Cstar - 2 * h_edge j) * bcap j := by
    rw [← hb_eq]; exact hbterm
  have hQ0 : Q_val = 0 := by linarith
  have hbsum0 : ∑ j : Fin 5, (Cstar - 2 * h_edge j) * bcap j = 0 := by linarith
  have hb_zero : ∀ j : Fin 5, bcap j = 0 := by
    intro j
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin 5)),
        0 ≤ (Cstar - 2 * h_edge k) * bcap k := by
      intro k _
      have hb0 : 0 ≤ bcap k := by linarith [hH_zero k, hH_le_b k]
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hC_gt k))) hb0
    have hterm0 : (Cstar - 2 * h_edge j) * bcap j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hbsum0 j (Finset.mem_univ j)
    have hCpos : 0 < Cstar - 2 * h_edge j := sub_pos.mpr (hC_gt j)
    exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hCpos)
  exact ⟨hQ0, hH_zero, hb_zero⟩

/-- Global strict contradiction theorem (Section 5.6):
from strict `κ |K| < A_i` and equations (5.14), (5.15), (5.16), derives `False` via (5.19). -/
theorem strict_kuperberg_contradiction
    (w A A0 I H bcap J Ghat Splus Sminus h_edge : Fin 5 → ℝ)
    (areaK Q_val Cstar : ℝ)
    (hw : ∀ i : Fin 5, 0 < w i)
    (hA : ∀ i : Fin 5, kappa * areaK < A i)
    (h515 : ∑ i : Fin 5, w i * (A i - kappa * areaK) =
      (∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2)) + ∑ j : Fin 5, I j)
    (hQ_bound : ∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2) ≤ -Q_val)
    (hQ_nonneg : 0 ≤ Q_val)
    (hH_nonneg : ∀ j : Fin 5, 0 ≤ H j)
    (hH_le_b : ∀ j : Fin 5, H j ≤ bcap j)
    (hsum_H_le : ∑ j : Fin 5, H j ≤ r5)
    (hC_ge : ∀ j : Fin 5, 2 * h_edge j ≤ Cstar)
    (hG_nonneg : ∀ j : Fin 5, 0 ≤ Ghat j)
    (h516 : ∀ j : Fin 5,
      I j + (Cstar - 2 * h_edge j) * (bcap j - H j) ≤
        (Q_val / r5 - J j) * H j + Splus j + Sminus j)
    (hcouple : ∀ j : Fin 5, Splus j + Sminus (j + 1) ≤ Ghat j * H j * H (j + 1))
    (h514 : ∀ j : Fin 5, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      r5 * Ghat j * x * (1 - x) < x * J j + (1 - x) * J (j + 1)) :
    False := by
  have hLHS : 0 < ∑ i : Fin 5, w i * (A i - kappa * areaK) :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (sub_pos.mpr (hA i))) Finset.univ_nonempty
  have hmaster := kuperberg_master_ineq w A A0 I H bcap J Ghat Splus Sminus h_edge
    areaK Q_val Cstar h515 hQ_bound h516 hcouple
  have hQterm : -Q_val * (1 - (∑ j : Fin 5, H j) / r5) ≤ 0 := by
    have hdiv : (∑ j : Fin 5, H j) / r5 ≤ 1 := div_le_one_of_le₀ hsum_H_le (le_of_lt r5_pos)
    nlinarith
  have hbterm : 0 ≤ ∑ j : Fin 5, (Cstar - 2 * h_edge j) * (bcap j - H j) :=
    Finset.sum_nonneg (fun j _ =>
      mul_nonneg (sub_nonneg.mpr (hC_ge j)) (sub_nonneg.mpr (hH_le_b j)))
  have hquad_pos : 0 < ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) := by linarith
  have hsum_nn : 0 ≤ ∑ j : Fin 5, H j := Finset.sum_nonneg (fun j _ => hH_nonneg j)
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · have hH_zero : ∀ j : Fin 5, H j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hH_nonneg k)).mp h0.symm j
        (Finset.mem_univ j)
    have hquad_zero : ∑ j : Fin 5, (-J j * H j + Ghat j * H j * H (j + 1)) = 0 := by
      simp [hH_zero]
    linarith
  · have hneg := five_cycle_quad_max_of_le J Ghat H hH_nonneg hG_nonneg hpos hsum_H_le h514
    linarith

/-- End-to-end strict contradiction directly from five cyclically linked `EdgeCapData` records. -/
theorem strict_kuperberg_contradiction_of_edges
    (e : Fin 5 → EdgeCapData) (w A A0 : Fin 5 → ℝ)
    (areaK Q_val Cstar : ℝ)
    (he_valid : ∀ j : Fin 5, (e j).Valid)
    (he_U_nn : ∀ j : Fin 5, 0 ≤ (e j).U)
    (he_u : ∀ j : Fin 5, (e (j + 1)).u = (e j).v)
    (he_L : ∀ j : Fin 5, (e (j + 1)).L = (e j).U)
    (he_R : ∀ j : Fin 5, (e (j + 1)).R = (e j).W)
    (he_Hp : ∀ j : Fin 5, (e j).Hplus = (e (j + 1)).H)
    (he_Hm : ∀ j : Fin 5, (e (j + 1)).Hminus = (e j).H)
    (he_Q : ∀ j : Fin 5, (e j).Q_val = Q_val)
    (he_C : ∀ j : Fin 5, (e j).Cstar = Cstar)
    (hw : ∀ i : Fin 5, 0 < w i)
    (hA : ∀ i : Fin 5, kappa * areaK < A i)
    (h515 : ∑ i : Fin 5, w i * (A i - kappa * areaK) =
      (∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2)) + ∑ j : Fin 5, (e j).I_val)
    (hQ_bound : ∑ i : Fin 5, w i * (A0 i - kappa * S5 / 2) ≤ -Q_val)
    (hQ_nonneg : 0 ≤ Q_val)
    (hsum_H_le : ∑ j : Fin 5, (e j).H ≤ r5)
    (hC_ge : ∀ j : Fin 5, 2 * (e j).h ≤ Cstar)
    (h514 : ∀ j : Fin 5, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      r5 * GhatPair (e j) (e (j + 1)) * x * (1 - x) <
        x * (e j).J_val + (1 - x) * (e (j + 1)).J_val) :
    False := by
  refine strict_kuperberg_contradiction w A A0
    (fun j => (e j).I_val) (fun j => (e j).H) (fun j => (e j).bcap)
    (fun j => (e j).J_val) (fun j => GhatPair (e j) (e (j + 1)))
    (fun j => (e j).Splus) (fun j => (e j).Sminus) (fun j => (e j).h)
    areaK Q_val Cstar hw hA h515 hQ_bound hQ_nonneg
    (fun j => (he_valid j).hH_nonneg) (fun j => (he_valid j).hH_le_bcap)
    hsum_H_le hC_ge
    (fun j => GhatPair_nonneg (he_valid j) (he_U_nn j))
    (fun j => by
      have h := single_cap_bound (e j) (he_valid j)
      rw [he_Q j, he_C j] at h
      exact h)
    (fun j => Splus_add_Sminus_le (he_valid j) (he_valid (j + 1))
      (he_u j) (he_L j) (he_R j) (he_Hp j) (he_Hm j))
    h514

end KuperbergArea
