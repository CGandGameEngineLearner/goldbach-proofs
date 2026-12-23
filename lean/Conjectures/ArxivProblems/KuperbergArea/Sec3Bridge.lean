import Conjectures.ArxivProblems.KuperbergArea.Defs
import Conjectures.ArxivProblems.KuperbergArea.AreaPolygon
import Conjectures.ArxivProblems.KuperbergArea.ExistenceMaximizer
import Conjectures.ArxivProblems.KuperbergArea.EnclosureContact
import Conjectures.ArxivProblems.KuperbergArea.RowLatticeBase
import Conjectures.ArxivProblems.KuperbergArea.RowLatticeCompact
import Conjectures.ArxivProblems.KuperbergArea.RowLatticeAndChain
import Conjectures.ArxivProblems.KuperbergArea.GapInterpolation

open Set Filter
open scoped Pointwise Topology

namespace KuperbergArea

/-! ### Part 0: Index Reduction, Frontier, and Varignon Helpers -/

private lemma s3b_int_eq_intMod4_add (k : ℤ) :
    k = ((intMod4 k : Fin 4) : ℤ) + 4 * (k / 4) := by
  have h1 : k = k % 4 + 4 * (k / 4) := (Int.emod_add_mul_ediv k 4).symm
  have h2 : ((intMod4 k : Fin 4) : ℤ) = k % 4 := by
    simp only [intMod4]
    have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
    omega
  linarith

private lemma s3b_theta_eq_intMod4 (α : PreRow) (k : ℤ) :
    α.θ k = α.θ ((intMod4 k : Fin 4) : ℤ) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
  conv_lhs => rw [s3b_int_eq_intMod4_add k]
  exact α.periodic_mul ((intMod4 k : Fin 4) : ℤ) (k / 4)

private lemma s3b_unitVec_theta_intMod4 (α : PreRow) (k : ℤ) :
    unitVec (α.θ k) = unitVec (α.θ ((intMod4 k : Fin 4) : ℤ)) := by
  rw [s3b_theta_eq_intMod4, rl_unitVec_add_int_mul_two_pi]

private lemma s3b_tanVec_theta_intMod4 (α : PreRow) (k : ℤ) :
    tanVec (α.θ k) = tanVec (α.θ ((intMod4 k : Fin 4) : ℤ)) := by
  rw [s3b_theta_eq_intMod4, rl_tanVec_add_int_mul_two_pi]

private lemma s3b_suppLine_add_int_mul_two_pi (K : Set Pt) (a : ℝ) (q : ℤ) :
    suppLine K (a + (q : ℝ) * (2 * Real.pi)) = suppLine K a := by
  ext x
  simp only [suppLine, Set.mem_ofPred_eq, rl_unitVec_add_int_mul_two_pi]

private lemma s3b_suppLine_theta_intMod4 (K : Set Pt) (α : PreRow) (k : ℤ) :
    suppLine K (α.θ k) = suppLine K (α.θ ((intMod4 k : Fin 4) : ℤ)) := by
  rw [s3b_theta_eq_intMod4, s3b_suppLine_add_int_mul_two_pi]

private lemma s3b_midPt_add_four_mul (K : Set Pt) (α : PreRow) (i q : ℤ) :
    midPt K α (i + 4 * q) = midPt K α i := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : i + 4 * ((n : ℤ) + 1) = (i + 4 * (n : ℤ)) + 4 := by ring
    rw [h1, midPt_add_four, ih]
  | pred n ih =>
    have h1 : (i + 4 * (-(n : ℤ) - 1)) + 4 = i + 4 * (-(n : ℤ)) := by ring
    have h2 := midPt_add_four K α (i + 4 * (-(n : ℤ) - 1))
    rw [h1, ih] at h2
    exact h2.symm

private lemma s3b_midPt_intMod4 (K : Set Pt) (α : PreRow) (k : ℤ) :
    midPt K α k = midPt K α ((intMod4 k : Fin 4) : ℤ) := by
  conv_lhs => rw [s3b_int_eq_intMod4_add k]
  exact s3b_midPt_add_four_mul K α ((intMod4 k : Fin 4) : ℤ) (k / 4)

private lemma s3b_rowVert_intMod4 (K : Set Pt) (α : PreRow) (k : ℤ) :
    rowVert K α k = rowVert K α ((intMod4 k : Fin 4) : ℤ) := by
  conv_lhs => rw [s3b_int_eq_intMod4_add k]
  exact rowVert_add_four_mul K α ((intMod4 k : Fin 4) : ℤ) (k / 4)

private lemma s3b_intMod4_fin4_add (i s : Fin 4) :
    intMod4 ((i : ℤ) + (s : ℤ)) = i + s := by
  fin_cases i <;> fin_cases s <;> rfl

private lemma s3b_intMod4_fin4_sub_one (i : Fin 4) :
    intMod4 ((i : ℤ) - 1) = i + 3 := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_fin4_add_one (i : Fin 4) :
    intMod4 ((i : ℤ) + 1) = i + 1 := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_0_add (i : Fin 4) : intMod4 (0 + (i : ℤ)) = i := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_1_add (i : Fin 4) : intMod4 (1 + (i : ℤ)) = i + 1 := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_2_add (i : Fin 4) : intMod4 (2 + (i : ℤ)) = i + 2 := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_3_add (i : Fin 4) : intMod4 (3 + (i : ℤ)) = i + 3 := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_succ_sub_one (i : Fin 4) :
    intMod4 (((i + 1 : Fin 4) : ℤ) - 1) = i := by
  fin_cases i <;> rfl

private lemma s3b_intMod4_succ_add_one (i : Fin 4) :
    intMod4 (((i + 1 : Fin 4) : ℤ) + 1) = i + 2 := by
  fin_cases i <;> rfl

private lemma s3b_fin4_add2_ne_self (i : Fin 4) : i + 2 ≠ i := by
  fin_cases i <;> decide

private lemma s3b_fin4_add2_ne_succ (i : Fin 4) : i + 2 ≠ i + 1 := by
  fin_cases i <;> decide

private lemma s3b_fin4_add3_ne_self (i : Fin 4) : i + 3 ≠ i := by
  fin_cases i <;> decide

private lemma s3b_fin4_add3_ne_succ (i : Fin 4) : i + 3 ≠ i + 1 := by
  fin_cases i <;> decide

private lemma s3b_midPt_cyclicShift_fin4 (K : Set Pt) (s i : Fin 4) (α : PreRow) :
    midPt K (cyclicShiftRow (s : ℤ) α) (i : ℤ) = midPt K α (((i + s : Fin 4) : ℤ)) := by
  rw [midPt_cyclicShiftRow, s3b_midPt_intMod4, s3b_intMod4_fin4_add]

private lemma s3b_mem_frontier_of_mem_K_suppLine {K : Set Pt} (hK : Body K)
    {a : ℝ} {x : Pt} (hxK : x ∈ K) (hxa : x ∈ suppLine K a) :
    x ∈ frontier K := by
  refine ⟨subset_closure hxK, fun hxInt => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxInt
  rcases hxInt with ⟨r, hr, hball⟩
  let y : Pt := x + (r / 2) • unitVec a
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist y.1 x.1 = (r / 2) * |Real.cos a| := by
      rw [Real.dist_eq]
      have : y.1 - x.1 = (r / 2) * Real.cos a := by simp [y, unitVec]
      rw [this, abs_mul, abs_of_pos (half_pos hr)]
    have h2 : dist y.2 x.2 = (r / 2) * |Real.sin a| := by
      rw [Real.dist_eq]
      have : y.2 - x.2 = (r / 2) * Real.sin a := by simp [y, unitVec]
      rw [this, abs_mul, abs_of_pos (half_pos hr)]
    rw [h1, h2]
    exact max_lt (by nlinarith [Real.abs_cos_le_one a]) (by nlinarith [Real.abs_sin_le_one a])
  have hyK : y ∈ K := hball hy_ball
  have hle := rl_dot2_le_suppFun hK (unitVec a) hyK
  have hdot : dot2 (unitVec a) y = suppFun K (unitVec a) + r / 2 := by
    have hxa' : dot2 (unitVec a) x = suppFun K (unitVec a) := hxa
    simp only [y, dot2_add_right, dot2_smul_right, unitVec_dot_self, mul_one, hxa']
  linarith

private lemma s3b_midPt_varignon_par (K : Set Pt) (α : PreRow) :
    midPt K α 0 + midPt K α 2 = midPt K α 1 + midPt K α 3 := by
  have hv3 : rowVert K α 3 = rowVert K α (-1) := by
    have : (3 : ℤ) = (-1) + 4 := by norm_num
    rw [this, rowVert_add_four]
  have hm0 : midPt K α 0 = (1 / 2 : ℝ) • (rowVert K α 3 + rowVert K α 0) := by
    rw [hv3]; unfold midPt rowVert; norm_num
  have hm1 : midPt K α 1 = (1 / 2 : ℝ) • (rowVert K α 0 + rowVert K α 1) := by
    unfold midPt rowVert; norm_num
  have hm2 : midPt K α 2 = (1 / 2 : ℝ) • (rowVert K α 1 + rowVert K α 2) := by
    unfold midPt rowVert; norm_num
  have hm3 : midPt K α 3 = (1 / 2 : ℝ) • (rowVert K α 2 + rowVert K α 3) := by
    unfold midPt rowVert; norm_num
  rw [hm0, hm1, hm2, hm3]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma s3b_midPt_varignon_area (K : Set Pt) (α : PreRow) :
    det2 (midPt K α 1 - midPt K α 0) (midPt K α 3 - midPt K α 0) =
      doubleAreaRow K α / 4 := by
  have hv3 : rowVert K α 3 = rowVert K α (-1) := by
    have : (3 : ℤ) = (-1) + 4 := by norm_num
    rw [this, rowVert_add_four]
  have hm0 : midPt K α 0 = (1 / 2 : ℝ) • (rowVert K α 3 + rowVert K α 0) := by
    rw [hv3]; unfold midPt rowVert; norm_num
  have hm1 : midPt K α 1 = (1 / 2 : ℝ) • (rowVert K α 0 + rowVert K α 1) := by
    unfold midPt rowVert; norm_num
  have hm3 : midPt K α 3 = (1 / 2 : ℝ) • (rowVert K α 2 + rowVert K α 3) := by
    unfold midPt rowVert; norm_num
  rw [hm0, hm1, hm3, doubleAreaRow_eq_sum_rowVert, ← hv3]
  unfold det2
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-! ### Part 1: Optimal Quadrilaterals, Optimal Rows, and Extreme Points -/

private lemma s3b_row_encloses_K {K : Set Pt} (hK : Body K) (α : PreRow) :
    K ⊆ convexHull ℝ (Set.range (fun i : Fin 4 => rowVert K α (i : ℤ))) := by
  let V : Fin 4 → Pt := fun i => rowVert K α (i : ℤ)
  let P : Set Pt := convexHull ℝ (Set.range V)
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_comp : IsCompact P := (Set.finite_range V).isCompact_convexHull (𝕜 := ℝ)
  have hP_ne : P.Nonempty := ⟨V 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  intro x hxK
  rw [mem_iff_forall_unitVec_dot2_le_suppFun hP_conv hP_comp hP_ne]
  intro a
  set k : ℤ := ⌊(a - α.θ 0) / (2 * Real.pi)⌋
  set a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hu_eq : unitVec a = unitVec a' := by
    have ha_eq : a = a' + (k : ℝ) * (2 * Real.pi) := by simp only [a']; ring
    rw [ha_eq, rl_unitVec_add_int_mul_two_pi]
  have ha'_lo : α.θ 0 ≤ a' := by
    have hfl := Int.floor_le ((a - α.θ 0) / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hpi2)
    rw [div_mul_cancel₀ _ (ne_of_gt hpi2)] at hmul
    simp only [a']; linarith
  have ha'_hi : a' < α.θ 4 := by
    have h4 : α.θ 4 = α.θ 0 + 2 * Real.pi := by
      have : (4 : ℤ) = 0 + 4 := by norm_num
      rw [this, α.periodic]
    have hfl := Int.lt_floor_add_one ((a - α.θ 0) / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_right hfl hpi2
    rw [div_mul_cancel₀ _ (ne_of_gt hpi2)] at hmul
    rw [h4]; simp only [a']; linarith
  have hinterval : ∃ i : Fin 4, α.θ (i : ℤ) ≤ a' ∧ a' < α.θ ((i : ℤ) + 1) := by
    by_cases h1 : a' < α.θ 1
    · exact ⟨0, ha'_lo, h1⟩
    · push Not at h1
      by_cases h2 : a' < α.θ 2
      · exact ⟨1, h1, h2⟩
      · push Not at h2
        by_cases h3 : a' < α.θ 3
        · exact ⟨2, h2, h3⟩
        · push Not at h3
          exact ⟨3, h3, ha'_hi⟩
  obtain ⟨i, hi_lo, hi_hi⟩ := hinterval
  rw [hu_eq]
  have hVi_P : V i ∈ P := subset_convexHull ℝ _ ⟨i, rfl⟩
  have hle_P : dot2 (unitVec a') (V i) ≤ suppFun P (unitVec a') :=
    le_suppFun hP_comp hVi_P (unitVec a')
  have hVi_left : dot2 (unitVec (α.θ (i : ℤ))) (V i) = suppFun K (unitVec (α.θ (i : ℤ))) :=
    dot2_unitVec_interPt_left K (α.step_sin_ne_zero (i : ℤ))
  have hVi_right : dot2 (unitVec (α.θ ((i : ℤ) + 1))) (V i) =
      suppFun K (unitVec (α.θ ((i : ℤ) + 1))) :=
    dot2_unitVec_interPt_right K (α.step_sin_ne_zero (i : ℤ))
  rcases eq_or_lt_of_le hi_lo with heq | hi_lt
  · rw [← heq]
    have h1 := rl_dot2_le_suppFun hK (unitVec (α.θ (i : ℤ))) hxK
    rw [← heq] at hle_P
    linarith
  · have hstep_lt : α.θ ((i : ℤ) + 1) - α.θ (i : ℤ) < Real.pi := α.step_lt_pi (i : ℤ)
    have hs0 : 0 < Real.sin (α.θ ((i : ℤ) + 1) - α.θ (i : ℤ)) := α.step_sin_pos (i : ℤ)
    have hs1 : 0 < Real.sin (α.θ ((i : ℤ) + 1) - a') :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hi_hi) (by linarith)
    have hs2 : 0 < Real.sin (a' - α.θ (i : ℤ)) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hi_lt) (by linarith)
    have hlin := rl_unitVec_linComb_three (α.θ (i : ℤ)) a' (α.θ ((i : ℤ) + 1))
    have hdot := congrArg (fun u => dot2 u (V i - x)) hlin
    simp only [dot2_add_left, dot2_smul_left, dot2_sub_right, hVi_left, hVi_right] at hdot
    have hm1 : 0 ≤ suppFun K (unitVec (α.θ (i : ℤ))) - dot2 (unitVec (α.θ (i : ℤ))) x :=
      sub_nonneg.mpr (rl_dot2_le_suppFun hK _ hxK)
    have hm2 : 0 ≤ suppFun K (unitVec (α.θ ((i : ℤ) + 1))) -
        dot2 (unitVec (α.θ ((i : ℤ) + 1))) x :=
      sub_nonneg.mpr (rl_dot2_le_suppFun hK _ hxK)
    have hnn : 0 ≤ Real.sin (α.θ ((i : ℤ) + 1) - α.θ (i : ℤ)) *
        (dot2 (unitVec a') (V i) - dot2 (unitVec a') x) := by
      have p1 := mul_nonneg (le_of_lt hs1) hm1
      have p2 := mul_nonneg (le_of_lt hs2) hm2
      linarith
    have hdiff := nonneg_of_mul_nonneg_right hnn hs0
    linarith

private lemma s3b_two_qVal_le_doubleAreaRow {K : Set Pt} (hK : Body K) (α : PreRow) :
    2 * qVal K ≤ doubleAreaRow K α := by
  let V : Fin 4 → Pt := fun i => rowVert K α (i : ℤ)
  have hv3 : V 3 = rowVert K α (-1) := by
    change rowVert K α 3 = rowVert K α (-1)
    have : (3 : ℤ) = (-1) + 4 := by norm_num
    rw [this, rowVert_add_four]
  have he1 : V 1 - V 0 = sideLen K α 1 • tanVec (α.θ 1) := by
    simpa [V] using rowVert_sub_prev_eq_sideLen_smul K α 1
  have he2 : V 2 - V 1 = sideLen K α 2 • tanVec (α.θ 2) := by
    simpa [V] using rowVert_sub_prev_eq_sideLen_smul K α 2
  have he3 : V 3 - V 2 = sideLen K α 3 • tanVec (α.θ 3) := by
    simpa [V] using rowVert_sub_prev_eq_sideLen_smul K α 3
  have he0 : V 0 - V 3 = sideLen K α 0 • tanVec (α.θ 0) := by
    rw [hv3]
    simpa [V] using rowVert_sub_prev_eq_sideLen_smul K α 0
  have hccw : ∀ i j k : Fin 4, i < j → j < k → 0 ≤ det2 (V j - V i) (V k - V i) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk
    rw [Fin.lt_def] at hij hjk
    dsimp only at hij hjk
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hEq : det2 (V 1 - V 0) (V 2 - V 0) = det2 (V 1 - V 0) (V 2 - V 1) := by
        unfold det2; simp; ring
      change 0 ≤ det2 (V 1 - V 0) (V 2 - V 0)
      rw [hEq, he1, he2, det2_smul_left, det2_smul_right, rl_det2_tanVec_tanVec]
      exact mul_nonneg (sideLen_nonneg hK α 1)
        (mul_nonneg (sideLen_nonneg hK α 2) (le_of_lt (α.step_sin_pos 1)))
    · have hEq : det2 (V 1 - V 0) (V 3 - V 0) = det2 (V 0 - V 3) (V 1 - V 0) := by
        unfold det2; simp; ring
      change 0 ≤ det2 (V 1 - V 0) (V 3 - V 0)
      rw [hEq, he0, he1, det2_smul_left, det2_smul_right, rl_det2_tanVec_tanVec]
      exact mul_nonneg (sideLen_nonneg hK α 0)
        (mul_nonneg (sideLen_nonneg hK α 1) (le_of_lt (α.step_sin_pos 0)))
    · have hEq : det2 (V 2 - V 0) (V 3 - V 0) = det2 (V 3 - V 2) (V 0 - V 3) := by
        unfold det2; simp; ring
      change 0 ≤ det2 (V 2 - V 0) (V 3 - V 0)
      rw [hEq, he3, he0, det2_smul_left, det2_smul_right]
      have htan4 : tanVec (α.θ 0) = tanVec (α.θ 4) := by
        have h4 : α.θ 4 = α.θ 0 + 2 * Real.pi := by
          have : (4 : ℤ) = 0 + 4 := by norm_num
          rw [this, α.periodic]
        rw [h4, rl_tanVec_add_two_pi]
      rw [htan4, rl_det2_tanVec_tanVec]
      exact mul_nonneg (sideLen_nonneg hK α 3)
        (mul_nonneg (sideLen_nonneg hK α 0) (le_of_lt (α.step_sin_pos 3)))
    · have hEq : det2 (V 2 - V 1) (V 3 - V 1) = det2 (V 2 - V 1) (V 3 - V 2) := by
        unfold det2; simp; ring
      change 0 ≤ det2 (V 2 - V 1) (V 3 - V 1)
      rw [hEq, he2, he3, det2_smul_left, det2_smul_right, rl_det2_tanVec_tanVec]
      exact mul_nonneg (sideLen_nonneg hK α 2)
        (mul_nonneg (sideLen_nonneg hK α 3) (le_of_lt (α.step_sin_pos 2)))
  have hpoly := area_ccw_polygon (by norm_num) V hccw
  have hsum : ∑ i : Fin 4, det2 (V i) (V (i + 1)) = doubleAreaRow K α := by
    rw [Fin.sum_univ_four, doubleAreaRow_eq_sum_rowVert, ← hv3]
    change det2 (V 0) (V 1) + det2 (V 1) (V 2) + det2 (V 2) (V 3) + det2 (V 3) (V 0) =
      det2 (V 3) (V 0) + det2 (V 0) (V 1) + det2 (V 1) (V 2) + det2 (V 2) (V 3)
    ring
  have hq := qVal_le_of_enclosure (s3b_row_encloses_K hK α)
  linarith

private lemma s3b_area_of_weakCCWQuad (q : Fin 4 → Pt) (hq : IsWeakCCWQuad q) :
    area (convexHull ℝ (Set.range q)) = quadArea2 q / 2 := by
  have hccw : ∀ i j k : Fin 4, i < j → j < k → 0 ≤ det2 (q j - q i) (q k - q i) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk
    rw [Fin.lt_def] at hij hjk
    dsimp only at hij hjk
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hq 0
    · change 0 ≤ det2 (q 1 - q 0) (q 3 - q 0)
      have hEq : det2 (q 1 - q 0) (q 3 - q 0) = det2 (q 0 - q 3) (q 1 - q 3) := by
        unfold det2; simp; ring
      rw [hEq]
      exact hq 3
    · change 0 ≤ det2 (q 2 - q 0) (q 3 - q 0)
      have hEq : det2 (q 2 - q 0) (q 3 - q 0) = det2 (q 3 - q 2) (q 0 - q 2) := by
        unfold det2; simp; ring
      rw [hEq]
      exact hq 2
    · exact hq 1
  have hpoly := area_ccw_polygon (by norm_num) q hccw
  rw [Fin.sum_univ_four] at hpoly
  change 2 * area (convexHull ℝ (Set.range q)) = quadArea2 q at hpoly
  linarith

private lemma s3b_angle_step {a : ℝ} {w : Pt} (hw : dot2 w w = 1)
    (hdet : 0 < det2 (unitVec a) w) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ unitVec (a + δ) = w := by
  set x : ℝ := dot2 (unitVec a) w
  set y : ℝ := det2 (unitVec a) w
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq a
    have hw' : w.1 ^ 2 + w.2 ^ 2 = 1 := by unfold dot2 at hw; nlinarith
    simp only [x, y, dot2, det2, unitVec]
    nlinarith
  have hx_lt1 : x < 1 := by nlinarith
  have hx_gt : -1 < x := by nlinarith
  set δ : ℝ := Real.arccos x
  have hcos : Real.cos δ = x := Real.cos_arccos (le_of_lt hx_gt) (le_of_lt hx_lt1)
  have hsin : Real.sin δ = y := by
    rw [Real.sin_arccos]
    have h1 : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (le_of_lt hdet)]
  have hδ_pos : 0 < δ := by
    have hnn := Real.arccos_nonneg x
    by_contra h; push Not at h
    have h0 : δ = 0 := le_antisymm h hnn
    rw [h0, Real.sin_zero] at hsin
    linarith
  have hδ_lt : δ < Real.pi := by
    have hle := Real.arccos_le_pi x
    by_contra h; push Not at h
    have hpi : δ = Real.pi := le_antisymm hle h
    rw [hpi, Real.sin_pi] at hsin
    linarith
  refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
  rw [rl_unitVec_add, hcos, hsin]
  conv_rhs => rw [rl_pt_decomp_basis a w]
  have htan : dot2 (tanVec a) w = y := by
    rw [← rot90_unitVec, dot2_rot90_left]
  rw [htan]

private lemma s3b_lift_unitVecs (u : Fin 4 → Pt)
    (hu : ∀ i, dot2 (u i) (u i) = 1)
    (hdet : ∀ i, 0 < det2 (u i) (u (i + 1))) :
    ∃ α : PreRow, ∀ i : Fin 4, unitVec (α.θ (i : ℤ)) = u i := by
  obtain ⟨a0, ha0⟩ := exists_unitVec_of_dot2_eq_one (hu 0)
  obtain ⟨δ0, hδ0_pos, hδ0_pi, ha1⟩ := s3b_angle_step (hu 1) (ha0.symm ▸ hdet 0)
  set a1 : ℝ := a0 + δ0
  obtain ⟨δ1, hδ1_pos, hδ1_pi, ha2⟩ := s3b_angle_step (hu 2) (ha1.symm ▸ hdet 1)
  set a2 : ℝ := a1 + δ1
  obtain ⟨δ2, hδ2_pos, hδ2_pi, ha3⟩ := s3b_angle_step (hu 3) (ha2.symm ▸ hdet 2)
  set a3 : ℝ := a2 + δ2
  obtain ⟨δ3, hδ3_pos, hδ3_pi, ha4⟩ := s3b_angle_step (hu 0) (ha3.symm ▸ hdet 3)
  set a4 : ℝ := a3 + δ3
  set S : ℝ := a4 - a0
  have hS_pos : 0 < S := by simp only [S, a4, a3, a2, a1]; linarith
  have hS_lt : S < 4 * Real.pi := by simp only [S, a4, a3, a2, a1]; linarith
  have hS_eq : a0 + S = a4 := by simp only [S]; ring
  have hcos_S : Real.cos S = 1 := by
    have h1 := dot2_unitVec a0 a4
    rw [ha0, ha4, hu 0] at h1
    exact h1.symm
  have hsin_S : Real.sin S = 0 := by
    have h1 := det2_unitVec a0 a4
    rw [ha0, ha4, det2_self] at h1
    exact h1.symm
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_S
  have hk_pos : (0 : ℤ) < k := by
    have : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk_lt : k < 4 := by
    have : (k : ℝ) < 4 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk_eq2 : k = 2 := by
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hS : S = Real.pi := by push_cast at hk; linarith [hk]
      rw [hS, Real.cos_pi] at hcos_S; linarith
    · rfl
    · have hS : S = Real.pi + 2 * Real.pi := by push_cast at hk; linarith
      rw [hS, Real.cos_add_two_pi, Real.cos_pi] at hcos_S; linarith
  have hS_2pi : S = 2 * Real.pi := by
    rw [hk_eq2] at hk; push_cast at hk; linarith
  have h30_pos : 0 < a0 + 2 * Real.pi - a3 := by
    have : a0 + 2 * Real.pi - a3 = δ3 := by linarith [hS_2pi]
    linarith
  have h30_pi : a0 + 2 * Real.pi - a3 < Real.pi := by
    have : a0 + 2 * Real.pi - a3 = δ3 := by linarith [hS_2pi]
    linarith
  let α : PreRow := PreRow.ofFin4 ![a0, a1, a2, a3]
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, a1]; linarith)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, a1]; linarith)
    (by simp only [Matrix.cons_val_one, Matrix.cons_val, a2]; linarith)
    (by simp only [Matrix.cons_val_one, Matrix.cons_val, a2]; linarith)
    (by simp only [Matrix.cons_val, a3]; linarith)
    (by simp only [Matrix.cons_val, a3]; linarith)
    h30_pos h30_pi
  refine ⟨α, fun i => ?_⟩
  fin_cases i
  · simpa [α, PreRow.ofFin4] using ha0
  · simpa [α, PreRow.ofFin4] using ha1
  · simpa [α, PreRow.ofFin4] using ha2
  · simpa [α, PreRow.ofFin4] using ha3

private lemma s3b_isOptRow_of_isOptimalQuad {K : Set Pt} (hK : Body K)
    {q : Fin 4 → Pt} (hq : IsOptimalQuad K q) :
    ∃ α : PreRow, IsOptRow K α ∧ ∀ i : Fin 4, midPt K α (i : ℤ) = quadMidpoint q i := by
  let e : Fin 4 → Pt := fun i => q (i + 1) - q i
  let n : Fin 4 → Pt := fun i => -rot90 (e i)
  have hdet_e : ∀ i : Fin 4, 0 < det2 (e i) (e (i + 1)) := by
    intro i
    have h2 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have hEq : det2 (e i) (e (i + 1)) = det2 (q (i + 1) - q i) (q (i + 2) - q i) := by
      simp only [e, h2]; unfold det2; simp; ring
    rw [hEq]
    exact hq.1 i
  have hdet_n : ∀ i : Fin 4, 0 < det2 (n i) (n (i + 1)) := by
    intro i
    have hEq : det2 (n i) (n (i + 1)) = det2 (e i) (e (i + 1)) := by
      simp only [n, rot90, det2]; simp; ring
    rw [hEq]
    exact hdet_e i
  have hnn_pos : ∀ i : Fin 4, 0 < dot2 (n i) (n i) := by
    intro i
    have hne : n i ≠ 0 := by
      intro h0
      have hpos := hdet_n i
      rw [h0] at hpos
      simp [det2] at hpos
    by_contra hle; push Not at hle
    exact hne (rl_eq_zero_of_dot2_self_eq_zero (le_antisymm hle (rl_dot2_self_nonneg _)))
  let r : Fin 4 → ℝ := fun i => Real.sqrt (dot2 (n i) (n i))
  have hr_pos : ∀ i : Fin 4, 0 < r i := fun i => Real.sqrt_pos.mpr (hnn_pos i)
  let u : Fin 4 → Pt := fun i => (r i)⁻¹ • n i
  have hu_norm : ∀ i : Fin 4, dot2 (u i) (u i) = 1 := by
    intro i
    simp only [u, dot2_smul_left, dot2_smul_right]
    have hsq : r i ^ 2 = dot2 (n i) (n i) := Real.sq_sqrt (le_of_lt (hnn_pos i))
    have hne : r i ≠ 0 := ne_of_gt (hr_pos i)
    field_simp [hne]
    linarith
  have hu_det : ∀ i : Fin 4, 0 < det2 (u i) (u (i + 1)) := by
    intro i
    dsimp only [u]
    rw [det2_smul_left, det2_smul_right]
    exact mul_pos (inv_pos.mpr (hr_pos i)) (mul_pos (inv_pos.mpr (hr_pos (i + 1))) (hdet_n i))
  obtain ⟨α, hα_u⟩ := s3b_lift_unitVecs u hu_norm hu_det
  have harea_strict : ∀ q' : Fin 4 → Pt, IsStrictCCWQuad q' →
      area (convexHull ℝ (Set.range q')) = quadArea2 q' / 2 :=
    fun q' hq' => s3b_area_of_weakCCWQuad q' hq'.isWeak
  have hmid_K : ∀ i : Fin 4, quadMidpoint q i ∈ K := fun i =>
    (midpoint_must_contact hK.convex hK.compact harea_strict hq i).1
  have hq_supp_eq : ∀ i : Fin 4,
      dot2 (unitVec (α.θ (i : ℤ))) (q i) = suppFun K (unitVec (α.θ (i : ℤ))) ∧
      dot2 (unitVec (α.θ (i : ℤ))) (q (i + 1)) = suppFun K (unitVec (α.θ (i : ℤ))) := by
    intro i
    have hdot_le : ∀ p ∈ K, dot2 (u i) p ≤ dot2 (u i) (q i) := by
      intro p hpK
      have hpQ : p ∈ convexHull ℝ (Set.range q) := hq.2.1 hpK
      rw [convexHull_strictCCWQuad_eq_halfPlanes hq.1] at hpQ
      have hge : 0 ≤ det2 (e i) (p - q i) := hpQ i
      have hdn : dot2 (n i) (p - q i) = -det2 (e i) (p - q i) := by
        simp only [n, dot2_neg_rot90_left]
      have hdu : dot2 (u i) (p - q i) ≤ 0 := by
        simp only [u, dot2_smul_left, hdn]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (hr_pos i))) (by linarith)
      rw [dot2_sub_right] at hdu
      linarith
    have hdot_eq1 : dot2 (u i) (q (i + 1)) = dot2 (u i) (q i) := by
      have h0 : dot2 (n i) (q (i + 1) - q i) = 0 := by
        simp only [n, e, dot2_neg_rot90_left, det2_self, neg_zero]
      have h1 : dot2 (u i) (q (i + 1) - q i) = 0 := by
        simp only [u, dot2_smul_left, h0, mul_zero]
      rw [dot2_sub_right] at h1; linarith
    have hdot_mid : dot2 (u i) (quadMidpoint q i) = dot2 (u i) (q i) := by
      unfold quadMidpoint
      rw [dot2_smul_right, dot2_add_right, hdot_eq1]; ring
    have hsupp_eq : suppFun K (u i) = dot2 (u i) (q i) := by
      apply le_antisymm
      · exact suppFun_le (rl_body_nonempty hK) hdot_le
      · rw [← hdot_mid]
        exact rl_dot2_le_suppFun hK (u i) (hmid_K i)
    rw [hα_u i, hsupp_eq]
    exact ⟨rfl, hdot_eq1⟩
  have hrv : ∀ i : Fin 4, rowVert K α (i : ℤ) = q (i + 1) := by
    intro i
    have h1 : q (i + 1) ∈ suppLine K (α.θ (i : ℤ)) := (hq_supp_eq i).2
    have h2 : q (i + 1) ∈ suppLine K (α.θ ((i : ℤ) + 1)) := by
      rw [s3b_suppLine_theta_intMod4, s3b_intMod4_fin4_add_one]
      exact (hq_supp_eq (i + 1)).1
    exact (eq_interPt_of_mem_suppLine K (α.step_sin_ne_zero (i : ℤ)) h1 h2).symm
  have hrv_m1 : rowVert K α (-1) = q 0 := by
    have h3 : rowVert K α 3 = rowVert K α (-1) := by
      have : (3 : ℤ) = (-1) + 4 := by norm_num
      rw [this, rowVert_add_four]
    rw [← h3]
    simpa using hrv 3
  have hrv0 : rowVert K α 0 = q 1 := hrv 0
  have hrv1 : rowVert K α 1 = q 2 := hrv 1
  have hrv2 : rowVert K α 2 = q 3 := hrv 2
  have hrv3 : rowVert K α 3 = q 0 := hrv 3
  have hmid_eq : ∀ i : Fin 4, midPt K α (i : ℤ) = quadMidpoint q i := by
    intro i
    fin_cases i
    · change (1 / 2 : ℝ) • (rowVert K α (-1) + rowVert K α 0) = quadMidpoint q 0
      rw [hrv_m1, hrv0]; rfl
    · change (1 / 2 : ℝ) • (rowVert K α 0 + rowVert K α 1) = quadMidpoint q 1
      rw [hrv0, hrv1]; rfl
    · change (1 / 2 : ℝ) • (rowVert K α 1 + rowVert K α 2) = quadMidpoint q 2
      rw [hrv1, hrv2]; rfl
    · change (1 / 2 : ℝ) • (rowVert K α 2 + rowVert K α 3) = quadMidpoint q 3
      rw [hrv2, hrv3]; rfl
  have harea_eq : doubleAreaRow K α = 2 * qVal K := by
    rw [doubleAreaRow_eq_sum_rowVert, hrv_m1, hrv0, hrv1, hrv2, hrv3]
    change quadArea2 q = 2 * qVal K
    have hq_area := harea_strict q hq.1
    rw [hq.2.2] at hq_area
    linarith
  have hopt : IsOptRow K α :=
    isOptRow_of_doubleAreaRow_eq hK (s3b_two_qVal_le_doubleAreaRow hK) harea_eq
  exact ⟨α, hopt, hmid_eq⟩

private lemma s3b_combo_mem_interior {K : Set Pt} (hK : Convex ℝ K)
    {x₀ x : Pt} (hx₀ : x₀ ∈ interior K) (hx : x ∈ K) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (1 - c) • x₀ + c • x ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀ ⊢
  rcases hx₀ with ⟨r, hr, hball⟩
  refine ⟨(1 - c) * r, mul_pos (by linarith) hr, fun z hz => ?_⟩
  let y : Pt := x₀ + (1 - c)⁻¹ • (z - ((1 - c) • x₀ + c • x))
  have hy_ball : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hz ⊢
    have hd : dist y x₀ = (1 - c)⁻¹ * dist z ((1 - c) • x₀ + c • x) := by
      simp only [y, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (by linarith : 0 < 1 - c)]
    rw [hd]
    calc
      (1 - c)⁻¹ * dist z ((1 - c) • x₀ + c • x) < (1 - c)⁻¹ * ((1 - c) * r) :=
        mul_lt_mul_of_pos_left hz (inv_pos.mpr (by linarith))
      _ = r := by field_simp [show (1 : ℝ) - c ≠ 0 by linarith]
  have hz_eq : z = (1 - c) • y + c • x := by
    simp only [y, smul_add, smul_smul, mul_inv_cancel₀ (show (1 : ℝ) - c ≠ 0 by linarith), one_smul]
    abel
  rw [hz_eq]
  exact hK (hball hy_ball) hx (by linarith) (le_of_lt hc0) (by ring)

private lemma s3b_extreme_point_is_optRow_midPt {K : Set Pt} (hK : Body K)
    (hlt : area K < qVal K)
    (hmax : ∀ L : Set Pt, Body L → qVal L / area L ≤ qVal K / area K) :
    ∀ z ∈ K.extremePoints ℝ, ∃ (γ : PreRow) (j : ℤ), IsOptRow K γ ∧ midPt K γ j = z := by
  intro z hz
  have hcontract : ∃ B : Set Pt, Body B ∧ B ⊆ interior K ∧ area K < qVal B := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_int
    have hAK : 0 < area K := area_pos_of_body hK
    have hqK : 0 < qVal K := lt_trans hAK hlt
    set t : ℝ := (area K + qVal K) / (2 * qVal K)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_lt1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    set c : ℝ := Real.sqrt t
    have hc_pos : 0 < c := Real.sqrt_pos.mpr ht_pos
    have hc_sq : c ^ 2 = t := Real.sq_sqrt (le_of_lt ht_pos)
    have hc_lt1 : c < 1 := by nlinarith
    let M : Matrix (Fin 2) (Fin 2) ℝ := c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hMdet : M.det = c ^ 2 := by simp [M]
    have hMne : M.det ≠ 0 := by rw [hMdet]; exact pow_ne_zero 2 (ne_of_gt hc_pos)
    let B : Set Pt := affMap M ((1 - c) • x₀) '' K
    refine ⟨B, hK.image_affMap hMne ((1 - c) • x₀), ?_, ?_⟩
    · rintro _ ⟨y, hyK, rfl⟩
      have hEq : affMap M ((1 - c) • x₀) y = (1 - c) • x₀ + c • y := by
        ext <;> simp [affMap, matMulPt, M]
      rw [hEq]
      exact s3b_combo_mem_interior hK.convex hx₀ hyK hc_pos hc_lt1
    · rw [qVal_affMap hMne, hMdet, abs_of_nonneg (sq_nonneg c), hc_sq]
      simp only [t]
      have hcalc : (area K + qVal K) / (2 * qVal K) * qVal K = (area K + qVal K) / 2 := by
        field_simp [ne_of_gt hqK]
      linarith
  have hattain : ∀ L : Set Pt, Body L → area L < qVal L → ∃ q : Fin 4 → Pt, IsOptimalQuad L q := by
    intro L hL hLlt
    obtain ⟨w, hsub, harea, hdet⟩ := exists_strict_ccw_optimal_quad_enclosure hL hLlt
    refine ⟨w, fun i => ?_, hsub, harea⟩
    have hEq : det2 (w (i + 1) - w i) (w (i + 2) - w i) =
        det2 (w (i + 1) - w i) (w (i + 2) - w (i + 1)) := by
      unfold det2; simp; ring
    rw [hEq]
    exact hdet i
  have hbound : ∀ (B : Set Pt), Body B → ∀ M : ℝ, ∃ R : ℝ,
      ∀ q : Fin 4 → Pt, B ⊆ convexHull ℝ (Set.range q) →
        area (convexHull ℝ (Set.range q)) ≤ M → ∀ i : Fin 4, ‖q i‖ ≤ R := by
    intro B hB M
    obtain ⟨o, ho⟩ := hB.nonempty_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ho
    rcases ho with ⟨r, hr, hball⟩
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hcb : Metric.closedBall o ρ ⊆ B :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    refine ⟨M / ρ + ‖o‖, fun q hBq harea i => ?_⟩
    have hd := enclosure_vertex_dist_le hρ hcb hBq harea i
    have htri : dist (q i) 0 ≤ dist (q i) o + dist o 0 := dist_triangle (q i) o 0
    simp only [dist_zero_right] at htri
    linarith
  have hgenuine : ∀ q : Fin 4 → Pt, IsWeakCCWQuad q → K ⊆ convexHull ℝ (Set.range q) →
      area (convexHull ℝ (Set.range q)) = qVal K → IsStrictCCWQuad q := by
    intro q hq hKq harea
    have hccw' : ∀ i : Fin 4, 0 ≤ det2 (q (i + 1) - q i) (q (i + 2) - q (i + 1)) := by
      intro i
      have hEq : det2 (q (i + 1) - q i) (q (i + 2) - q (i + 1)) =
          det2 (q (i + 1) - q i) (q (i + 2) - q i) := by
        unfold det2; simp; ring
      rw [hEq]; exact hq i
    have hst := strict_ccw_of_ccw_optimal_quad_enclosure hK hlt hKq harea hccw'
    intro i
    have hEq : det2 (q (i + 1) - q i) (q (i + 2) - q i) =
        det2 (q (i + 1) - q i) (q (i + 2) - q (i + 1)) := by
      unfold det2; simp; ring
    rw [hEq]; exact hst i
  obtain ⟨q, hq_opt, hq_mid⟩ := extreme_point_is_midpoint hK hlt hmax hz
    s3b_area_of_weakCCWQuad hcontract hattain hbound hgenuine
  obtain ⟨γ, hγ_opt, hγ_mid⟩ := s3b_isOptRow_of_isOptimalQuad hK hq_opt
  refine ⟨γ, 0, hγ_opt, ?_⟩
  simpa using (hγ_mid 0).trans hq_mid

/-! ### Part 2: Maximal Chain Time Inverse and Gap Anatomy Bundle -/

private structure s3b_GapBundle (K : Set Pt) (α β : PreRow) where
  G : GeneralGapEndpoints K
  hGN : G.N = fun i : Fin 4 => midPt K α (i : ℤ)
  hGM : G.M = fun i : Fin 4 => midPt K β (i : ℤ)
  ang : Fin 4 → ℝ
  hang_lo : ∀ i : Fin 4, α.θ (i : ℤ) ≤ ang i
  hang_hi : ∀ i : Fin 4, ang i ≤ β.θ (i : ℤ)
  hang_seg : ∀ i : Fin 4,
    segment ℝ (midPt K α (i : ℤ)) (midPt K β (i : ℤ)) ⊆ suppLine K (ang i)
  hang_tan : ∀ i : Fin 4,
    0 ≤ dot2 (tanVec (ang i)) (midPt K β (i : ℤ) - midPt K α (i : ℤ))

private lemma s3b_mkGapEndpoints {K : Set Pt} (hK : Body K)
    {ρN ρM : PreRow} (hρN : IsOptRow K ρN) (hρM : IsOptRow K ρM)
    (hfix2 : ρN.θ 2 = ρM.θ 2) (hfix3 : ρN.θ 3 = ρM.θ 3)
    (h0_line : midPt K ρM 0 ∈ suppLine K (ρN.θ 0))
    (h1_line : midPt K ρN 1 ∈ suppLine K (ρM.θ 1))
    {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hc0_pos : 0 < σ * dot2 (tanVec (ρN.θ 0)) (midPt K ρM 0 - midPt K ρN 0))
    (hc1_pos : 0 < σ * dot2 (tanVec (ρM.θ 1)) (midPt K ρM 1 - midPt K ρN 1))
    (hdet02 : det2 (tanVec (ρN.θ 0)) (tanVec (ρN.θ 2)) < 0)
    (hdet31 : det2 (tanVec (ρM.θ 3)) (tanVec (ρM.θ 1)) < 0) :
    ∃ G : GapEndpoints K,
      G.N = (fun i : Fin 4 => midPt K ρN (i : ℤ)) ∧
      G.M = (fun i : Fin 4 => midPt K ρM (i : ℤ)) := by
  let N : Fin 4 → Pt := fun i => midPt K ρN (i : ℤ)
  let M : Fin 4 → Pt := fun i => midPt K ρM (i : ℤ)
  let O : Pt := rowVert K ρN 2
  have hOM : rowVert K ρM 2 = O := by
    unfold O rowVert
    have h21 : (2 : ℤ) + 1 = 3 := by norm_num
    rw [h21, hfix2, hfix3]
  let T0 : Pt := tanVec (ρN.θ 0)
  let T1 : Pt := tanVec (ρM.θ 1)
  let T2 : Pt := tanVec (ρN.θ 2)
  let T3 : Pt := tanVec (ρN.θ 3)
  let D : Fin 4 → Pt := fun i => M i - N i
  have hT23 : 0 < det2 T2 T3 := by
    dsimp only [T2, T3]
    rw [rl_det2_tanVec_tanVec]
    exact ρN.step_sin_pos 2
  have hT23_ne : det2 T2 T3 ≠ 0 := ne_of_gt hT23
  have hparN : N 0 + N 2 = N 1 + N 3 := s3b_midPt_varignon_par K ρN
  have hparM : M 0 + M 2 = M 1 + M 3 := s3b_midPt_varignon_par K ρM
  have hparD : D 0 + D 2 = D 1 + D 3 := by
    dsimp only [D]
    have h1 := congrArg Prod.fst hparN; have h2 := congrArg Prod.fst hparM
    have h3 := congrArg Prod.snd hparN; have h4 := congrArg Prod.snd hparM
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3 h4
    ext
    · simp only [Prod.fst_add, Prod.fst_sub]; linarith
    · simp only [Prod.snd_add, Prod.snd_sub]; linarith
  have hD0_col : D 0 = dot2 T0 (D 0) • T0 :=
    rl_sub_eq_tanVec_smul ((midPt_mem_suppLine K ρN 0).trans h0_line.symm)
  have hD1_col : D 1 = dot2 T1 (D 1) • T1 :=
    rl_sub_eq_tanVec_smul (h1_line.trans (midPt_mem_suppLine K ρM 1).symm)
  have hD2_col : D 2 = dot2 T2 (D 2) • T2 := by
    have hM2 : M 2 ∈ suppLine K (ρN.θ 2) := by
      dsimp only [M]; rw [hfix2]; exact midPt_mem_suppLine K ρM 2
    exact rl_sub_eq_tanVec_smul ((midPt_mem_suppLine K ρN 2).trans hM2.symm)
  have hD3_col : D 3 = dot2 T3 (D 3) • T3 := by
    have hM3 : M 3 ∈ suppLine K (ρN.θ 3) := by
      dsimp only [M]; rw [hfix3]; exact midPt_mem_suppLine K ρM 3
    exact rl_sub_eq_tanVec_smul ((midPt_mem_suppLine K ρN 3).trans hM3.symm)
  have hT0_decomp := basis_decomp_cramer hT23_ne T0
  have hT1_decomp := basis_decomp_cramer hT23_ne T1
  have hdet_T0_T3 : det2 T0 T3 < 0 := by
    dsimp only [T0, T3]
    have h4 : ρN.θ 4 = ρN.θ 0 + 2 * Real.pi := by
      have : (4 : ℤ) = 0 + 4 := by norm_num
      rw [this, ρN.periodic]
    have htan4 : tanVec (ρN.θ 0) = tanVec (ρN.θ 4) := by rw [h4, rl_tanVec_add_two_pi]
    rw [htan4, det2_antisymm, rl_det2_tanVec_tanVec]
    have hs := ρN.step_sin_pos 3
    norm_num at hs
    linarith
  have hdet_T2_T0 : 0 < det2 T2 T0 := by
    rw [det2_antisymm]; linarith [hdet02]
  have hdet_T1_T3 : 0 < det2 T1 T3 := by
    dsimp only [T1, T3]
    rw [hfix3, det2_antisymm]; linarith [hdet31]
  have hdet_T2_T1 : det2 T2 T1 < 0 := by
    dsimp only [T1, T2]
    rw [hfix2, det2_antisymm, rl_det2_tanVec_tanVec]
    have hs := ρM.step_sin_pos 1
    norm_num at hs
    linarith
  set c0 : ℝ := σ * dot2 T0 (D 0)
  set c1 : ℝ := σ * dot2 T1 (D 1)
  have hc0 : 0 < c0 := hc0_pos
  have hc1 : 0 < c1 := hc1_pos
  set h : ℝ := c0 * (-det2 T0 T3 / det2 T2 T3)
  set j : ℝ := c0 * (det2 T2 T0 / det2 T2 T3)
  set k : ℝ := c1 * (det2 T1 T3 / det2 T2 T3)
  set l : ℝ := c1 * (-det2 T2 T1 / det2 T2 T3)
  have hh : 0 < h := mul_pos hc0 (div_pos (by linarith) hT23)
  have hj : 0 < j := mul_pos hc0 (div_pos hdet_T2_T0 hT23)
  have hk : 0 < k := mul_pos hc1 (div_pos hdet_T1_T3 hT23)
  have hl : 0 < l := mul_pos hc1 (div_pos (by linarith) hT23)
  have hσD0 : σ • D 0 = (-h) • T2 + j • T3 := by
    rw [hD0_col, smul_smul]
    change c0 • T0 = (-h) • T2 + j • T3
    conv_lhs => rw [hT0_decomp]
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, h, j]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, h, j]; ring
  have hσD1 : σ • D 1 = k • T2 + (-l) • T3 := by
    rw [hD1_col, smul_smul]
    change c1 • T1 = k • T2 + (-l) • T3
    conv_lhs => rw [hT1_decomp]
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, k, l]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, k, l]; ring
  obtain ⟨hdet23, a, b, ha0, ha1, hb0, hb1, hD0_eq, hD1_eq⟩ :=
    basis_decomp_of_parallelogram_signs hT23 hσ hh hj hk hl hparD hσD0 hσD1 hD2_col hD3_col
  have hseg_K : ∀ i : Fin 4, segment ℝ (N i) (M i) ⊆ K := fun i =>
    hK.convex.segment_subset (hρN.2 (i : ℤ)) (hρM.2 (i : ℤ))
  have hseg_fr : ∀ i : Fin 4, segment ℝ (N i) (M i) ⊆ frontier K := by
    intro i x hx
    have hxK : x ∈ K := hseg_K i hx
    fin_cases i
    · exact s3b_mem_frontier_of_mem_K_suppLine hK hxK
        (segment_subset_suppLine (midPt_mem_suppLine K ρN 0) h0_line hx)
    · exact s3b_mem_frontier_of_mem_K_suppLine hK hxK
        (segment_subset_suppLine h1_line (midPt_mem_suppLine K ρM 1) hx)
    · have hM2 : M 2 ∈ suppLine K (ρN.θ 2) := by
        dsimp only [M]; rw [hfix2]; exact midPt_mem_suppLine K ρM 2
      exact s3b_mem_frontier_of_mem_K_suppLine hK hxK
        (segment_subset_suppLine (midPt_mem_suppLine K ρN 2) hM2 hx)
    · have hM3 : M 3 ∈ suppLine K (ρN.θ 3) := by
        dsimp only [M]; rw [hfix3]; exact midPt_mem_suppLine K ρM 3
      exact s3b_mem_frontier_of_mem_K_suppLine hK hxK
        (segment_subset_suppLine (midPt_mem_suppLine K ρN 3) hM3 hx)
  have hO2 : det2 (N 2 - O) (M 2 - N 2) = 0 := by
    have hO_l2 : O ∈ suppLine K (ρN.θ 2) := rowVert_mem_suppLine_left K ρN 2
    have hNO : N 2 - O = dot2 T2 (N 2 - O) • T2 :=
      rl_sub_eq_tanVec_smul (hO_l2.trans (midPt_mem_suppLine K ρN 2).symm)
    change det2 (N 2 - O) (D 2) = 0
    rw [hNO, hD2_col, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hO3 : det2 (N 3 - O) (M 3 - N 3) = 0 := by
    have hO_l3 : O ∈ suppLine K (ρN.θ 3) := by
      have h := rowVert_prev_mem_suppLine K ρN 3
      norm_num at h; exact h
    have hNO : N 3 - O = dot2 T3 (N 3 - O) • T3 :=
      rl_sub_eq_tanVec_smul (hO_l3.trans (midPt_mem_suppLine K ρN 3).symm)
    change det2 (N 3 - O) (D 3) = 0
    rw [hNO, hD3_col, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hstart : det2 ((N 0 - O) - 2 • (N 3 - O)) (M 0 - N 0) = 0 := by
    have hN3_eq : N 3 = (1 / 2 : ℝ) • (O + rowVert K ρN 3) := by
      dsimp only [N, O]; unfold midPt rowVert; norm_num
    have hvec : (N 0 - O) - 2 • (N 3 - O) = N 0 - rowVert K ρN 3 := by
      rw [two_smul, hN3_eq]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hV3_l0 : rowVert K ρN 3 ∈ suppLine K (ρN.θ 0) := by
      have h3 : rowVert K ρN 3 = rowVert K ρN (-1) := by
        have : (3 : ℤ) = (-1) + 4 := by norm_num
        rw [this, rowVert_add_four]
      rw [h3]
      have h := rowVert_prev_mem_suppLine K ρN 0
      norm_num at h; exact h
    have hcol : N 0 - rowVert K ρN 3 = dot2 T0 (N 0 - rowVert K ρN 3) • T0 :=
      rl_sub_eq_tanVec_smul (hV3_l0.trans (midPt_mem_suppLine K ρN 0).symm)
    change det2 ((N 0 - O) - 2 • (N 3 - O)) (D 0) = 0
    rw [hvec, hcol, hD0_col, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hfinish : det2 ((M 1 - O) - 2 • (M 2 - O)) (M 1 - N 1) = 0 := by
    have hM2_eq : M 2 = (1 / 2 : ℝ) • (rowVert K ρM 1 + O) := by
      rw [← hOM]; dsimp only [M]; unfold midPt rowVert; norm_num
    have hvec : (M 1 - O) - 2 • (M 2 - O) = M 1 - rowVert K ρM 1 := by
      rw [two_smul, hM2_eq]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hV1_l1 : rowVert K ρM 1 ∈ suppLine K (ρM.θ 1) := rowVert_mem_suppLine_left K ρM 1
    have hcol : M 1 - rowVert K ρM 1 = dot2 T1 (M 1 - rowVert K ρM 1) • T1 :=
      rl_sub_eq_tanVec_smul (hV1_l1.trans (midPt_mem_suppLine K ρM 1).symm)
    change det2 ((M 1 - O) - 2 • (M 2 - O)) (D 1) = 0
    rw [hvec, hcol, hD1_col, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  refine ⟨{
    N := N
    M := M
    O := O
    a := a
    b := b
    ha0 := ha0
    ha1 := ha1
    hb0 := hb0
    hb1 := hb1
    hparN := hparN
    hparM := hparM
    hareaN := by rw [show det2 (N 1 - N 0) (N 3 - N 0) = doubleAreaRow K ρN / 4 from
        s3b_midPt_varignon_area K ρN, hρN.1]; ring
    hareaM := by rw [show det2 (M 1 - M 0) (M 3 - M 0) = doubleAreaRow K ρM / 4 from
        s3b_midPt_varignon_area K ρM, hρM.1]; ring
    hseg_K := hseg_K
    hseg_frontier := hseg_fr
    hdet23 := hdet23
    hD0 := hD0_eq
    hD1 := hD1_eq
    hO2 := hO2
    hO3 := hO3
    hstart := hstart
    hfinish := hfinish
  }, rfl, rfl⟩

private lemma s3b_tan_pos_of_common_supp_hi {K : Set Pt} (hK : Body K)
    {a b : ℝ} (hab : a < b) (hba : b - a < Real.pi)
    {x y : Pt} (hyK : y ∈ K) (hxa : x ∈ suppLine K a)
    (hxb : x ∈ suppLine K b) (hyb : y ∈ suppLine K b) (hne : x ≠ y) :
    0 < dot2 (tanVec b) (y - x) := by
  have hcol : y - x = dot2 (tanVec b) (y - x) • tanVec b :=
    rl_sub_eq_tanVec_smul (hxb.trans hyb.symm)
  have hle : dot2 (unitVec a) (y - x) ≤ 0 := by
    rw [dot2_sub_right]
    have hxa' : dot2 (unitVec a) x = suppFun K (unitVec a) := hxa
    linarith [rl_dot2_le_suppFun hK (unitVec a) hyK]
  have hdot : dot2 (unitVec a) (y - x) = -dot2 (tanVec b) (y - x) * Real.sin (b - a) := by
    conv_lhs => rw [hcol]
    rw [dot2_smul_right, rl_dot2_unitVec_tanVec_diff]; ring
  have hsin : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hba
  have hnn : 0 ≤ dot2 (tanVec b) (y - x) := by nlinarith
  apply lt_of_le_of_ne hnn
  intro h0
  rw [← h0, zero_smul, sub_eq_zero] at hcol
  exact hne hcol.symm

private lemma s3b_tan_pos_of_common_supp_lo {K : Set Pt} (hK : Body K)
    {a b : ℝ} (hab : a < b) (hba : b - a < Real.pi)
    {x y : Pt} (hxK : x ∈ K) (hxa : x ∈ suppLine K a)
    (hya : y ∈ suppLine K a) (hyb : y ∈ suppLine K b) (hne : x ≠ y) :
    0 < dot2 (tanVec a) (y - x) := by
  have hcol : y - x = dot2 (tanVec a) (y - x) • tanVec a :=
    rl_sub_eq_tanVec_smul (hxa.trans hya.symm)
  have hge : 0 ≤ dot2 (unitVec b) (y - x) := by
    rw [dot2_sub_right]
    have hyb' : dot2 (unitVec b) y = suppFun K (unitVec b) := hyb
    linarith [rl_dot2_le_suppFun hK (unitVec b) hxK]
  have hdot : dot2 (unitVec b) (y - x) = dot2 (tanVec a) (y - x) * Real.sin (b - a) := by
    conv_lhs => rw [hcol]
    rw [dot2_smul_right, dot2_comm (unitVec b) (tanVec a), rl_dot2_tanVec_unitVec_diff]
  have hsin : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hba
  have hnn : 0 ≤ dot2 (tanVec a) (y - x) := by nlinarith
  apply lt_of_le_of_ne hnn
  intro h0
  rw [← h0, zero_smul, sub_eq_zero] at hcol
  exact hne hcol.symm

private lemma s3b_gapGen_rev {K : Set Pt} (hK : Body K)
    {α β : PreRow} (hα : IsOptRow K α) (hβ : IsOptRow K β)
    {i_α i_β : Fin 4} (hβα : i_β = i_α + 1)
    (hfix : ∀ j : Fin 4, j ≠ i_α → j ≠ i_β → α.θ (j : ℤ) = β.θ (j : ℤ))
    (hdet_α : det2 (tanVec (α.θ ((i_α : ℤ) - 1))) (tanVec (α.θ ((i_α : ℤ) + 1))) < 0)
    (hmid_α_line : midPt K α (i_α : ℤ) ∈ suppLine K (β.θ (i_α : ℤ)))
    (hdet_β : det2 (tanVec (β.θ ((i_β : ℤ) - 1))) (tanVec (β.θ ((i_β : ℤ) + 1))) < 0)
    (hmid_β_line : midPt K β (i_β : ℤ) ∈ suppLine K (α.θ (i_β : ℤ)))
    (htan_α_pos : 0 < dot2 (tanVec (β.θ (i_α : ℤ))) (midPt K β (i_α : ℤ) - midPt K α (i_α : ℤ)))
    (htan_β_pos : 0 < dot2 (tanVec (α.θ (i_β : ℤ))) (midPt K β (i_β : ℤ) - midPt K α (i_β : ℤ))) :
    ∃ G : GeneralGapEndpoints K,
      G.N = (fun i : Fin 4 => midPt K α (i : ℤ)) ∧
      G.M = (fun i : Fin 4 => midPt K β (i : ℤ)) := by
  have hfix_z : ∀ k : ℤ, intMod4 k ≠ i_α → intMod4 k ≠ i_β → α.θ k = β.θ k := by
    intro k h1 h2
    rw [s3b_theta_eq_intMod4 α k, s3b_theta_eq_intMod4 β k, hfix (intMod4 k) h1 h2]
  let ρN : PreRow := cyclicShiftRow (i_α : ℤ) β
  let ρM : PreRow := cyclicShiftRow (i_α : ℤ) α
  have hm0 : (0 : ℤ) + (i_α : ℤ) = (i_α : ℤ) := zero_add _
  have hm1 : intMod4 (1 + (i_α : ℤ)) = i_β := by rw [hβα, s3b_intMod4_1_add]
  have hm2 : intMod4 (2 + (i_α : ℤ)) = i_α + 2 := s3b_intMod4_2_add i_α
  have hm3 : intMod4 (3 + (i_α : ℤ)) = i_α + 3 := s3b_intMod4_3_add i_α
  have hfix2 : ρN.θ 2 = ρM.θ 2 :=
    (hfix_z (2 + (i_α : ℤ)) (hm2 ▸ s3b_fin4_add2_ne_self i_α)
      (hm2 ▸ hβα ▸ s3b_fin4_add2_ne_succ i_α)).symm
  have hfix3 : ρN.θ 3 = ρM.θ 3 :=
    (hfix_z (3 + (i_α : ℤ)) (hm3 ▸ s3b_fin4_add3_ne_self i_α)
      (hm3 ▸ hβα ▸ s3b_fin4_add3_ne_succ i_α)).symm
  have h0_line : midPt K ρM 0 ∈ suppLine K (ρN.θ 0) := by
    change midPt K (cyclicShiftRow (i_α : ℤ) α) 0 ∈ suppLine K (β.θ (0 + (i_α : ℤ)))
    rw [midPt_cyclicShiftRow, hm0]; exact hmid_α_line
  have h1_line : midPt K ρN 1 ∈ suppLine K (ρM.θ 1) := by
    change midPt K (cyclicShiftRow (i_α : ℤ) β) 1 ∈ suppLine K (α.θ (1 + (i_α : ℤ)))
    rw [midPt_cyclicShiftRow, s3b_midPt_intMod4, s3b_suppLine_theta_intMod4, hm1]
    exact hmid_β_line
  have hc0_pos : 0 < (-1 : ℝ) * dot2 (tanVec (ρN.θ 0)) (midPt K ρM 0 - midPt K ρN 0) := by
    change 0 < (-1 : ℝ) * dot2 (tanVec (β.θ (0 + (i_α : ℤ))))
      (midPt K (cyclicShiftRow (i_α : ℤ) α) 0 - midPt K (cyclicShiftRow (i_α : ℤ) β) 0)
    rw [midPt_cyclicShiftRow, midPt_cyclicShiftRow, hm0, dot2_sub_right]
    rw [dot2_sub_right] at htan_α_pos
    linarith
  have hc1_pos : 0 < (-1 : ℝ) * dot2 (tanVec (ρM.θ 1)) (midPt K ρM 1 - midPt K ρN 1) := by
    change 0 < (-1 : ℝ) * dot2 (tanVec (α.θ (1 + (i_α : ℤ))))
      (midPt K (cyclicShiftRow (i_α : ℤ) α) 1 - midPt K (cyclicShiftRow (i_α : ℤ) β) 1)
    rw [midPt_cyclicShiftRow, midPt_cyclicShiftRow, s3b_tanVec_theta_intMod4,
      s3b_midPt_intMod4 K α, s3b_midPt_intMod4 K β, hm1, dot2_sub_right]
    rw [dot2_sub_right] at htan_β_pos
    linarith
  have hdet02 : det2 (tanVec (ρN.θ 0)) (tanVec (ρN.θ 2)) < 0 := by
    change det2 (tanVec (β.θ (0 + (i_α : ℤ)))) (tanVec (β.θ (2 + (i_α : ℤ)))) < 0
    rw [s3b_tanVec_theta_intMod4 β (0 + (i_α : ℤ)), s3b_tanVec_theta_intMod4 β (2 + (i_α : ℤ)),
      s3b_intMod4_0_add, s3b_intMod4_2_add]
    rw [s3b_tanVec_theta_intMod4 β ((i_β : ℤ) - 1), s3b_tanVec_theta_intMod4 β ((i_β : ℤ) + 1),
      hβα, s3b_intMod4_succ_sub_one, s3b_intMod4_succ_add_one] at hdet_β
    exact hdet_β
  have hdet31 : det2 (tanVec (ρM.θ 3)) (tanVec (ρM.θ 1)) < 0 := by
    change det2 (tanVec (α.θ (3 + (i_α : ℤ)))) (tanVec (α.θ (1 + (i_α : ℤ)))) < 0
    rw [s3b_tanVec_theta_intMod4 α (3 + (i_α : ℤ)), s3b_tanVec_theta_intMod4 α (1 + (i_α : ℤ)),
      s3b_intMod4_3_add, s3b_intMod4_1_add]
    rw [s3b_tanVec_theta_intMod4 α ((i_α : ℤ) - 1), s3b_tanVec_theta_intMod4 α ((i_α : ℤ) + 1),
      s3b_intMod4_fin4_sub_one, s3b_intMod4_fin4_add_one] at hdet_α
    exact hdet_α
  obtain ⟨Gcan, hGcanN, hGcanM⟩ := s3b_mkGapEndpoints hK
    (isOptRow_cyclicShiftRow (i_α : ℤ) hβ)
    (isOptRow_cyclicShiftRow (i_α : ℤ) hα)
    hfix2 hfix3 h0_line h1_line (σ := -1) (by norm_num) hc0_pos hc1_pos hdet02 hdet31
  refine ⟨{
    N := fun i : Fin 4 => midPt K α (i : ℤ)
    M := fun i : Fin 4 => midPt K β (i : ℤ)
    shift := i_α
    rev := true
    canonical := Gcan
    hN := by
      rw [hGcanN]; funext i; simp only [↓reduceIte]
      exact s3b_midPt_cyclicShift_fin4 K i_α i β
    hM := by
      rw [hGcanM]; funext i; simp only [↓reduceIte]
      exact s3b_midPt_cyclicShift_fin4 K i_α i α
  }, rfl, rfl⟩

private lemma s3b_gapGen_fwd {K : Set Pt} (hK : Body K)
    {α β : PreRow} (hα : IsOptRow K α) (hβ : IsOptRow K β)
    {i_α i_β : Fin 4} (hαβ : i_α = i_β + 1)
    (hfix : ∀ j : Fin 4, j ≠ i_α → j ≠ i_β → α.θ (j : ℤ) = β.θ (j : ℤ))
    (hdet_α : det2 (tanVec (α.θ ((i_α : ℤ) - 1))) (tanVec (α.θ ((i_α : ℤ) + 1))) < 0)
    (hmid_α_line : midPt K α (i_α : ℤ) ∈ suppLine K (β.θ (i_α : ℤ)))
    (hdet_β : det2 (tanVec (β.θ ((i_β : ℤ) - 1))) (tanVec (β.θ ((i_β : ℤ) + 1))) < 0)
    (hmid_β_line : midPt K β (i_β : ℤ) ∈ suppLine K (α.θ (i_β : ℤ)))
    (htan_α_pos : 0 < dot2 (tanVec (β.θ (i_α : ℤ))) (midPt K β (i_α : ℤ) - midPt K α (i_α : ℤ)))
    (htan_β_pos : 0 < dot2 (tanVec (α.θ (i_β : ℤ))) (midPt K β (i_β : ℤ) - midPt K α (i_β : ℤ))) :
    ∃ G : GeneralGapEndpoints K,
      G.N = (fun i : Fin 4 => midPt K α (i : ℤ)) ∧
      G.M = (fun i : Fin 4 => midPt K β (i : ℤ)) := by
  have hfix_z : ∀ k : ℤ, intMod4 k ≠ i_α → intMod4 k ≠ i_β → α.θ k = β.θ k := by
    intro k h1 h2
    rw [s3b_theta_eq_intMod4 α k, s3b_theta_eq_intMod4 β k, hfix (intMod4 k) h1 h2]
  let ρN : PreRow := cyclicShiftRow (i_β : ℤ) α
  let ρM : PreRow := cyclicShiftRow (i_β : ℤ) β
  have hm0 : (0 : ℤ) + (i_β : ℤ) = (i_β : ℤ) := zero_add _
  have hm1 : intMod4 (1 + (i_β : ℤ)) = i_α := by rw [hαβ, s3b_intMod4_1_add]
  have hm2 : intMod4 (2 + (i_β : ℤ)) = i_β + 2 := s3b_intMod4_2_add i_β
  have hm3 : intMod4 (3 + (i_β : ℤ)) = i_β + 3 := s3b_intMod4_3_add i_β
  have hfix2 : ρN.θ 2 = ρM.θ 2 :=
    hfix_z (2 + (i_β : ℤ)) (hm2 ▸ hαβ ▸ s3b_fin4_add2_ne_succ i_β)
      (hm2 ▸ s3b_fin4_add2_ne_self i_β)
  have hfix3 : ρN.θ 3 = ρM.θ 3 :=
    hfix_z (3 + (i_β : ℤ)) (hm3 ▸ hαβ ▸ s3b_fin4_add3_ne_succ i_β)
      (hm3 ▸ s3b_fin4_add3_ne_self i_β)
  have h0_line : midPt K ρM 0 ∈ suppLine K (ρN.θ 0) := by
    change midPt K (cyclicShiftRow (i_β : ℤ) β) 0 ∈ suppLine K (α.θ (0 + (i_β : ℤ)))
    rw [midPt_cyclicShiftRow, hm0]; exact hmid_β_line
  have h1_line : midPt K ρN 1 ∈ suppLine K (ρM.θ 1) := by
    change midPt K (cyclicShiftRow (i_β : ℤ) α) 1 ∈ suppLine K (β.θ (1 + (i_β : ℤ)))
    rw [midPt_cyclicShiftRow, s3b_midPt_intMod4, s3b_suppLine_theta_intMod4, hm1]
    exact hmid_α_line
  have hc0_pos : 0 < (1 : ℝ) * dot2 (tanVec (ρN.θ 0)) (midPt K ρM 0 - midPt K ρN 0) := by
    change 0 < (1 : ℝ) * dot2 (tanVec (α.θ (0 + (i_β : ℤ))))
      (midPt K (cyclicShiftRow (i_β : ℤ) β) 0 - midPt K (cyclicShiftRow (i_β : ℤ) α) 0)
    rw [midPt_cyclicShiftRow, midPt_cyclicShiftRow, hm0, one_mul]
    exact htan_β_pos
  have hc1_pos : 0 < (1 : ℝ) * dot2 (tanVec (ρM.θ 1)) (midPt K ρM 1 - midPt K ρN 1) := by
    change 0 < (1 : ℝ) * dot2 (tanVec (β.θ (1 + (i_β : ℤ))))
      (midPt K (cyclicShiftRow (i_β : ℤ) β) 1 - midPt K (cyclicShiftRow (i_β : ℤ) α) 1)
    rw [midPt_cyclicShiftRow, midPt_cyclicShiftRow, one_mul, s3b_tanVec_theta_intMod4,
      s3b_midPt_intMod4 K β, s3b_midPt_intMod4 K α, hm1]
    exact htan_α_pos
  have hdet02 : det2 (tanVec (ρN.θ 0)) (tanVec (ρN.θ 2)) < 0 := by
    change det2 (tanVec (α.θ (0 + (i_β : ℤ)))) (tanVec (α.θ (2 + (i_β : ℤ)))) < 0
    rw [s3b_tanVec_theta_intMod4 α (0 + (i_β : ℤ)), s3b_tanVec_theta_intMod4 α (2 + (i_β : ℤ)),
      s3b_intMod4_0_add, s3b_intMod4_2_add]
    rw [s3b_tanVec_theta_intMod4 α ((i_α : ℤ) - 1), s3b_tanVec_theta_intMod4 α ((i_α : ℤ) + 1),
      hαβ, s3b_intMod4_succ_sub_one, s3b_intMod4_succ_add_one] at hdet_α
    exact hdet_α
  have hdet31 : det2 (tanVec (ρM.θ 3)) (tanVec (ρM.θ 1)) < 0 := by
    change det2 (tanVec (β.θ (3 + (i_β : ℤ)))) (tanVec (β.θ (1 + (i_β : ℤ)))) < 0
    rw [s3b_tanVec_theta_intMod4 β (3 + (i_β : ℤ)), s3b_tanVec_theta_intMod4 β (1 + (i_β : ℤ)),
      s3b_intMod4_3_add, s3b_intMod4_1_add]
    rw [s3b_tanVec_theta_intMod4 β ((i_β : ℤ) - 1), s3b_tanVec_theta_intMod4 β ((i_β : ℤ) + 1),
      s3b_intMod4_fin4_sub_one, s3b_intMod4_fin4_add_one] at hdet_β
    exact hdet_β
  obtain ⟨Gcan, hGcanN, hGcanM⟩ := s3b_mkGapEndpoints hK
    (isOptRow_cyclicShiftRow (i_β : ℤ) hα)
    (isOptRow_cyclicShiftRow (i_β : ℤ) hβ)
    hfix2 hfix3 h0_line h1_line (σ := 1) (by norm_num) hc0_pos hc1_pos hdet02 hdet31
  refine ⟨{
    N := fun i : Fin 4 => midPt K α (i : ℤ)
    M := fun i : Fin 4 => midPt K β (i : ℤ)
    shift := i_β
    rev := false
    canonical := Gcan
    hN := by
      rw [hGcanN]; funext i; simp only [Bool.false_eq_true, ↓reduceIte]
      exact s3b_midPt_cyclicShift_fin4 K i_β i α
    hM := by
      rw [hGcanM]; funext i; simp only [Bool.false_eq_true, ↓reduceIte]
      exact s3b_midPt_cyclicShift_fin4 K i_β i β
  }, rfl, rfl⟩

private lemma s3b_exists_gapBundle {K : Set Pt} (hK : Body K)
    (hlt : area K < qVal K)
    (hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α')
    (hExt : ∀ z ∈ K.extremePoints ℝ, ∃ (γ : PreRow) (j : ℤ), IsOptRow K γ ∧ midPt K γ j = z)
    {α β : PreRow} (hgap : IsRowGap K α β) :
    Nonempty (s3b_GapBundle K α β) := by
  obtain ⟨i_α, i_β, hadj, hiff, hfix, _hup_α, _hndn_α, hdet_α, hmid_α_line, hmid_α_ne,
    _hdn_β, _hnup_β, hdet_β, hmid_β_line, hmid_β_ne⟩ :=
    lemma3_6_gap_anatomy hK hlt hOpt hExt hgap
  have hlt_α : α.θ (i_α : ℤ) < β.θ (i_α : ℤ) := (hiff i_α).mpr (Or.inl rfl)
  have hlt_β : α.θ (i_β : ℤ) < β.θ (i_β : ℤ) := (hiff i_β).mpr (Or.inr rfl)
  have htan_α_pos : 0 < dot2 (tanVec (β.θ (i_α : ℤ)))
      (midPt K β (i_α : ℤ) - midPt K α (i_α : ℤ)) :=
    s3b_tan_pos_of_common_supp_hi hK hlt_α (hgap.2.2.2.1 (i_α : ℤ))
      (hgap.2.1.2 (i_α : ℤ)) (midPt_mem_suppLine K α (i_α : ℤ))
      hmid_α_line (midPt_mem_suppLine K β (i_α : ℤ)) hmid_α_ne
  have htan_β_pos : 0 < dot2 (tanVec (α.θ (i_β : ℤ)))
      (midPt K β (i_β : ℤ) - midPt K α (i_β : ℤ)) :=
    s3b_tan_pos_of_common_supp_lo hK hlt_β (hgap.2.2.2.1 (i_β : ℤ))
      (hgap.1.2 (i_β : ℤ)) (midPt_mem_suppLine K α (i_β : ℤ))
      hmid_β_line (midPt_mem_suppLine K β (i_β : ℤ)) hmid_β_ne
  let ang : Fin 4 → ℝ := fun j => if j = i_α then β.θ (j : ℤ) else α.θ (j : ℤ)
  have hang_lo : ∀ j : Fin 4, α.θ (j : ℤ) ≤ ang j := by
    intro j; dsimp only [ang]; split_ifs with hj
    · subst hj; exact le_of_lt hlt_α
    · exact le_refl _
  have hang_hi : ∀ j : Fin 4, ang j ≤ β.θ (j : ℤ) := by
    intro j; dsimp only [ang]; split_ifs with hj
    · exact le_refl _
    · exact (le_of_lt hgap.2.2.1) (j : ℤ)
  have hang_seg : ∀ j : Fin 4,
      segment ℝ (midPt K α (j : ℤ)) (midPt K β (j : ℤ)) ⊆ suppLine K (ang j) := by
    intro j; dsimp only [ang]; split_ifs with hj
    · subst hj
      exact segment_subset_suppLine hmid_α_line (midPt_mem_suppLine K β (j : ℤ))
    · by_cases hjβ : j = i_β
      · subst hjβ
        exact segment_subset_suppLine (midPt_mem_suppLine K α (j : ℤ)) hmid_β_line
      · have heq := hfix j hj hjβ
        exact segment_subset_suppLine (midPt_mem_suppLine K α (j : ℤ))
          (heq ▸ midPt_mem_suppLine K β (j : ℤ))
  have hang_tan : ∀ j : Fin 4,
      0 ≤ dot2 (tanVec (ang j)) (midPt K β (j : ℤ) - midPt K α (j : ℤ)) := by
    intro j; dsimp only [ang]; split_ifs with hj
    · subst hj; exact le_of_lt htan_α_pos
    · by_cases hjβ : j = i_β
      · subst hjβ; exact le_of_lt htan_β_pos
      · have heq := hfix j hj hjβ
        have hm := midPt_tan_mono hK heq ((le_of_lt hgap.2.2.1) ((j : ℤ) - 1))
          ((le_of_lt hgap.2.2.1) ((j : ℤ) + 1))
        rw [dot2_sub_right]; linarith
  rcases hadj with hβα | hαβ
  · obtain ⟨Ggen, hGN, hGM⟩ := s3b_gapGen_rev hK hgap.1 hgap.2.1 hβα hfix
      hdet_α hmid_α_line hdet_β hmid_β_line htan_α_pos htan_β_pos
    exact ⟨⟨Ggen, hGN, hGM, ang, hang_lo, hang_hi, hang_seg, hang_tan⟩⟩
  · obtain ⟨Ggen, hGN, hGM⟩ := s3b_gapGen_fwd hK hgap.1 hgap.2.1 hαβ hfix
      hdet_α hmid_α_line hdet_β hmid_β_line htan_α_pos htan_β_pos
    exact ⟨⟨Ggen, hGN, hGM, ang, hang_lo, hang_hi, hang_seg, hang_tan⟩⟩

private lemma s3b_generalGap_interp_diff {K : Set Pt} (G : GeneralGapEndpoints K)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Icc (0 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (0 : ℝ) 1)
    (hle : w₁ ≤ w₂) (i : Fin 4) :
    ∃ c : ℝ, 0 ≤ c ∧ G.interp w₂ i - G.interp w₁ i = c • (G.M i - G.N i) := by
  have hmono := (strictMonoOn_gapParam G.canonical.ha0 G.canonical.ha1
    G.canonical.hb0 G.canonical.hb1 (i - G.shift)).monotoneOn
  unfold GeneralGapEndpoints.interp GapEndpoints.interp
  cases hrev : G.rev
  · simp only [Bool.false_eq_true, ↓reduceIte, G.hN, G.hM, hrev, sub_add_cancel]
    refine ⟨gapParam G.canonical.a G.canonical.b (i - G.shift) w₂ -
        gapParam G.canonical.a G.canonical.b (i - G.shift) w₁,
      sub_nonneg.mpr (hmono hw₁ hw₂ hle), ?_⟩
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · simp only [↓reduceIte, G.hN, G.hM, hrev, sub_add_cancel]
    have hw₁' : 1 - w₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩
    have hw₂' : 1 - w₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hw₂.2], by linarith [hw₂.1]⟩
    refine ⟨gapParam G.canonical.a G.canonical.b (i - G.shift) (1 - w₁) -
        gapParam G.canonical.a G.canonical.b (i - G.shift) (1 - w₂),
      sub_nonneg.mpr (hmono hw₂' hw₁' (by linarith)), ?_⟩
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-! ### Part 3 & 4: Gluing Chain + Gaps and Supporting Angles into `MovingFrame K` -/

private lemma s3b_chainTime_injOn {θ₀ : PreRow} {𝒞 : Set PreRow}
    (hchain : IsChain (· ≤ ·) 𝒞) : Set.InjOn (chainTime θ₀) 𝒞 := by
  intro α hα β hβ heq
  by_contra hne
  rcases hchain hα hβ hne with hle | hge
  · have hlt := strictMono_chainTime θ₀ (lt_of_le_of_ne hle hne)
    linarith
  · have hlt := strictMono_chainTime θ₀ (lt_of_le_of_ne hge (Ne.symm hne))
    linarith

private lemma s3b_continuousOn_rowOfTime {θ₀ : PreRow} {𝒞 : Set PreRow}
    (hchain : IsChain (· ≤ ·) 𝒞) (hcomp : IsCompact 𝒞)
    (rowOfTime : ℝ → PreRow)
    (hmem : ∀ t ∈ chainTime θ₀ '' 𝒞, rowOfTime t ∈ 𝒞)
    (hright : ∀ t ∈ chainTime θ₀ '' 𝒞, chainTime θ₀ (rowOfTime t) = t) :
    ContinuousOn rowOfTime (chainTime θ₀ '' 𝒞) := by
  set C : Set ℝ := chainTime θ₀ '' 𝒞
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro F hF
  have hpre : Set.domRestrict C rowOfTime ⁻¹' F =
      ((↑) : C → ℝ) ⁻¹' (chainTime θ₀ '' (𝒞 ∩ F)) := by
    ext ⟨t, ht⟩
    simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_image, Set.mem_inter_iff]
    constructor
    · intro hrowF
      exact ⟨rowOfTime t, ⟨hmem t ht, hrowF⟩, hright t ht⟩
    · rintro ⟨α, ⟨hα𝒞, hαF⟩, hαt⟩
      have heq : α = rowOfTime t :=
        s3b_chainTime_injOn hchain hα𝒞 (hmem t ht) (hαt.trans (hright t ht).symm)
      rwa [← heq]
  rw [hpre]
  have himg_closed : IsClosed (chainTime θ₀ '' (𝒞 ∩ F)) :=
    ((hcomp.inter_right hF).image (continuous_chainTime θ₀)).isClosed
  exact himg_closed.preimage continuous_subtype_val

/-- Main Section 3 integration theorem: any maximizer `K` of `qVal / area` with `area K < qVal K`
admits a continuous 4-periodic `MovingFrame K`. -/
theorem exists_moving_frame_of_maximizer {K : Set Pt} (hK : Body K)
    (hlt : area K < qVal K)
    (hmax : ∀ L : Set Pt, Body L → qVal L / area L ≤ qVal K / area K) :
    Nonempty (MovingFrame K) := by
  classical
  -- Step 1: Optimality lower bound, initial optimal row `θ₀`, and extreme-point coverage `hExt`.
  have hOpt : ∀ α' : PreRow, 2 * qVal K ≤ doubleAreaRow K α' := s3b_two_qVal_le_doubleAreaRow hK
  have hExt : ∀ z ∈ K.extremePoints ℝ, ∃ (γ : PreRow) (j : ℤ), IsOptRow K γ ∧ midPt K γ j = z :=
    s3b_extreme_point_is_optRow_midPt hK hlt hmax
  obtain ⟨w₀, hw₀_sub, hw₀_area, hw₀_det⟩ := exists_strict_ccw_optimal_quad_enclosure hK hlt
  have hw₀_opt : IsOptimalQuad K w₀ := ⟨fun i => by
    have hEq : det2 (w₀ (i + 1) - w₀ i) (w₀ (i + 2) - w₀ i) =
        det2 (w₀ (i + 1) - w₀ i) (w₀ (i + 2) - w₀ (i + 1)) := by
      unfold det2; simp; ring
    rw [hEq]; exact hw₀_det i, hw₀_sub, hw₀_area⟩
  obtain ⟨θ₀, hθ₀, _⟩ := s3b_isOptRow_of_isOptimalQuad hK hw₀_opt
  -- Step 2: Zorn maximal chain `𝒞 ⊆ OptInterval K θ₀` and compact time set `C = chainTime θ₀ '' 𝒞`.
  have hcomp_int : IsCompact (OptInterval K θ₀) := isCompact_optInterval hK hlt hOpt θ₀
  obtain ⟨𝒞, h𝒞_sub, h𝒞_chain, h𝒞_max, hθ₀_mem, hSθ₀_mem, _h𝒞_closed, h𝒞_comp⟩ :=
    exists_maximal_optChain hθ₀ hcomp_int
  set C : Set ℝ := chainTime θ₀ '' 𝒞
  obtain ⟨hC_sub, h0C, h1C, hC_comp, hC_closed⟩ :=
    chainTime_image_props h𝒞_sub hθ₀_mem hSθ₀_mem h𝒞_comp
  have hinj : Set.InjOn (chainTime θ₀) 𝒞 := s3b_chainTime_injOn h𝒞_chain
  let rowOfTime : ℝ → PreRow := fun t => if ht : t ∈ C then Classical.choose ht else θ₀
  have hrow_mem : ∀ t ∈ C, rowOfTime t ∈ 𝒞 := fun t ht => by
    simp only [rowOfTime, ht, ↓reduceDIte]; exact (Classical.choose_spec ht).1
  have hrow_time : ∀ t ∈ C, chainTime θ₀ (rowOfTime t) = t := fun t ht => by
    simp only [rowOfTime, ht, ↓reduceDIte]; exact (Classical.choose_spec ht).2
  have hrow_of_chain : ∀ α ∈ 𝒞, rowOfTime (chainTime θ₀ α) = α := fun α hα =>
    hinj (hrow_mem _ ⟨α, hα, rfl⟩) hα (hrow_time _ ⟨α, hα, rfl⟩)
  have hrow_zero : rowOfTime 0 = θ₀ := by
    simpa [chainTime_self] using hrow_of_chain θ₀ hθ₀_mem
  have hrow_one : rowOfTime 1 = shiftRow θ₀ := by
    simpa [chainTime_shiftRow] using hrow_of_chain (shiftRow θ₀) hSθ₀_mem
  have hrow_opt : ∀ t ∈ C, IsOptRow K (rowOfTime t) := fun t ht => (h𝒞_sub (hrow_mem t ht)).1
  have hrow_mono : ∀ {s t : ℝ}, s ∈ C → t ∈ C → s ≤ t → rowOfTime s ≤ rowOfTime t := by
    intro s t hs ht hst
    rcases h𝒞_chain.total (hrow_mem s hs) (hrow_mem t ht) with hle | hge
    · exact hle
    · rcases eq_or_lt_of_le hge with heq | hlt'
      · exact le_of_eq heq.symm
      · exfalso
        have h1 := strictMono_chainTime θ₀ hlt'
        rw [hrow_time t ht, hrow_time s hs] at h1
        linarith
  have hrow_cont : ContinuousOn rowOfTime C :=
    s3b_continuousOn_rowOfTime h𝒞_chain h𝒞_comp rowOfTime hrow_mem hrow_time
  -- Every `IsGap C u v` yields `IsRowGap K (rowOfTime u) (rowOfTime v)`.
  have hisRowGap : ∀ {u v : ℝ}, IsGap C u v → IsRowGap K (rowOfTime u) (rowOfTime v) := by
    intro u v hgap
    set m : ℝ := (u + v) / 2
    have hm_oo : m ∈ Set.Ioo u v := ⟨by simp only [m]; linarith [hgap.2.2.1],
      by simp only [m]; linarith [hgap.2.2.1]⟩
    have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (hC_sub hgap.1).1 (le_of_lt hm_oo.1), le_trans (le_of_lt hm_oo.2) (hC_sub hgap.2.1).2⟩
    have hm_not : m ∉ C := Set.disjoint_left.mp hgap.2.2.2 hm_oo
    obtain ⟨α', hα'𝒞, β', hβ'𝒞, hα'm, hmβ', hIoo_emp, hrg⟩ :=
      exists_gap_of_not_mem_chainTime_image h𝒞_sub h𝒞_chain h𝒞_max hθ₀_mem hSθ₀_mem h𝒞_comp
        hm_Icc hm_not
    have hα'_u : chainTime θ₀ α' = u := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp hgap.2.2.2 ⟨hgt, lt_trans hα'm hm_oo.2⟩ ⟨α', hα'𝒞, rfl⟩
      · by_contra hlt'; push Not at hlt'
        have hu_mem : u ∈ Set.Ioo (chainTime θ₀ α') (chainTime θ₀ β') ∩ C :=
          ⟨⟨hlt', lt_trans hm_oo.1 hmβ'⟩, hgap.1⟩
        rw [hIoo_emp] at hu_mem; exact hu_mem
    have hβ'_v : chainTime θ₀ β' = v := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hv_mem : v ∈ Set.Ioo (chainTime θ₀ α') (chainTime θ₀ β') ∩ C :=
          ⟨⟨lt_trans hα'm hm_oo.2, hgt⟩, hgap.2.1⟩
        rw [hIoo_emp] at hv_mem; exact hv_mem
      · by_contra hlt'; push Not at hlt'
        exact Set.disjoint_left.mp hgap.2.2.2 ⟨lt_trans hm_oo.1 hmβ', hlt'⟩ ⟨β', hβ'𝒞, rfl⟩
    have hα_eq : α' = rowOfTime u := by rw [← hα'_u, hrow_of_chain α' hα'𝒞]
    have hβ_eq : β' = rowOfTime v := by rw [← hβ'_v, hrow_of_chain β' hβ'𝒞]
    rwa [← hα_eq, ← hβ_eq]
  -- Step 3: Build `X`, gap bundles, `Z`, and `D : ChainGapData K`.
  let X : Fin 4 → ℝ → Pt := fun i t => midPt K (rowOfTime t) (i : ℤ)
  let gapBundle : ∀ {u v : ℝ}, IsGap C u v → s3b_GapBundle K (rowOfTime u) (rowOfTime v) :=
    fun h => Classical.choice (s3b_exists_gapBundle hK hlt hOpt hExt (hisRowGap h))
  let Z : ℝ → ℝ → ℝ → Fin 4 → Pt := fun u v s =>
    if h : IsGap C u v then reparamGap u v (gapBundle h).G.interp s else fun _ => (0, 0)
  have hZ_eq : ∀ {u v : ℝ} (h : IsGap C u v) (s : ℝ),
      Z u v s = reparamGap u v (gapBundle h).G.interp s := fun h s => by
    simp only [Z, h, ↓reduceDIte]
  let D : ChainGapData K := {
    C := C
    hC_compact := hC_comp
    hC_sub := hC_sub
    h0 := h0C
    h1 := h1C
    X := X
    hX_cont := fun i => (continuous_midPt hK (i : ℤ)).comp_continuousOn hrow_cont
    hX_match := fun i => by
      dsimp only [X]
      rw [hrow_one, hrow_zero]
      change midPt K (cyclicShiftRow 1 θ₀) (i : ℤ) = midPt K θ₀ ((i + 1 : Fin 4) : ℤ)
      rw [midPt_cyclicShiftRow, s3b_midPt_intMod4, s3b_intMod4_fin4_add_one]
    hX_K := fun t ht i => (hrow_opt t ht).2 (i : ℤ)
    hX_frontier := fun t ht i =>
      s3b_mem_frontier_of_mem_K_suppLine hK ((hrow_opt t ht).2 (i : ℤ))
        (midPt_mem_suppLine K (rowOfTime t) (i : ℤ))
    hX_par := fun t _ => s3b_midPt_varignon_par K (rowOfTime t)
    hX_area := fun t ht => by
      change det2 (midPt K (rowOfTime t) 1 - midPt K (rowOfTime t) 0)
        (midPt K (rowOfTime t) 3 - midPt K (rowOfTime t) 0) = qVal K / 2
      rw [s3b_midPt_varignon_area K (rowOfTime t), (hrow_opt t ht).1]; ring
    Z := Z
    hZ_cont := fun u v h i => by
      have hfun : (fun s => Z u v s i) = fun s => reparamGap u v (gapBundle h).G.interp s i :=
        funext fun s => congrFun (hZ_eq h s) i
      rw [hfun]
      exact reparamGap_continuousOn h.2.2.1 (gapBundle h).G.interp_continuousOn i
    hZ_left := fun u v h i => by
      rw [hZ_eq h, reparamGap_left h.2.2.1, GeneralGapEndpoints.interp_zero, (gapBundle h).hGN]
    hZ_right := fun u v h i => by
      rw [hZ_eq h, reparamGap_right h.2.2.1, GeneralGapEndpoints.interp_one, (gapBundle h).hGM]
    hZ_seg := fun u v h s hs i => by
      rw [hZ_eq h]
      have hmem := (gapBundle h).G.interp_mem_segment (reparamGap_arg_mem_Icc h.2.2.1 hs) i
      rw [(gapBundle h).hGN, (gapBundle h).hGM] at hmem
      exact hmem
    hZ_K := fun u v h s hs i => by
      rw [hZ_eq h]
      exact (gapBundle h).G.interp_mem_K (reparamGap_arg_mem_Icc h.2.2.1 hs) i
    hZ_frontier := fun u v h s hs i => by
      rw [hZ_eq h]
      exact (gapBundle h).G.interp_mem_frontier (reparamGap_arg_mem_Icc h.2.2.1 hs) i
    hZ_par := fun u v h s _ => by
      simp only [hZ_eq h]
      exact (gapBundle h).G.interp_parallelogram _
    hZ_area := fun u v h s hs => by
      simp only [hZ_eq h]
      exact (gapBundle h).G.interp_area (reparamGap_arg_mem_Icc h.2.2.1 hs)
  }
  -- Step 4: Piecewise-constant supporting angles `β` on `[0, 1]` and glued angles `α = glueAngles β`.
  let β : ℝ → Fin 4 → ℝ := fun r i =>
    if r ∈ C then (rowOfTime r).θ (i : ℤ)
    else if h : IsGap C (gapLeft C r) (gapRight C r) then (gapBundle h).ang i
    else θ₀.θ (i : ℤ)
  have hβ_mem : ∀ {r : ℝ}, r ∈ C → ∀ i : Fin 4, β r i = (rowOfTime r).θ (i : ℤ) := by
    intro r hr i; simp only [β, hr, ↓reduceIte]
  have hβ_gap : ∀ {u v r : ℝ} (h : IsGap C u v), r ∈ Set.Ioo u v →
      ∀ i : Fin 4, β r i = (gapBundle h).ang i := by
    intro u v r h hr i
    have hrC : r ∉ C := Set.disjoint_left.mp h.2.2.2 hr
    have hu : gapLeft C r = u := gapLeft_eq_of_isGap h hr
    have hv : gapRight C r = v := gapRight_eq_of_isGap h hr
    simp only [β, hrC, ↓reduceIte]
    have h' : IsGap C (gapLeft C r) (gapRight C r) := by rwa [hu, hv]
    simp only [h', ↓reduceDIte]
    subst hu; subst hv; rfl
  have hβ_mono : ∀ i : Fin 4, MonotoneOn (fun r => β r i) (Set.Icc (0 : ℝ) 1) := by
    intro i r₁ hr₁ r₂ hr₂ hle
    dsimp only
    by_cases h1 : r₁ ∈ C <;> by_cases h2 : r₂ ∈ C
    · rw [hβ_mem h1, hβ_mem h2]
      exact hrow_mono h1 h2 hle (i : ℤ)
    · obtain ⟨hgap₂, hoo₂⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₂ h2
      have h1u : r₁ ≤ gapLeft C r₂ := le_csSup ⟨r₂, fun _ hy => hy.2⟩ ⟨h1, hle⟩
      rw [hβ_mem h1, hβ_gap hgap₂ hoo₂]
      exact le_trans (hrow_mono h1 hgap₂.1 h1u (i : ℤ)) ((gapBundle hgap₂).hang_lo i)
    · obtain ⟨hgap₁, hoo₁⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₁ h1
      have hv2 : gapRight C r₁ ≤ r₂ := csInf_le ⟨r₁, fun _ hy => hy.2⟩ ⟨h2, hle⟩
      rw [hβ_gap hgap₁ hoo₁, hβ_mem h2]
      exact le_trans ((gapBundle hgap₁).hang_hi i) (hrow_mono hgap₁.2.1 h2 hv2 (i : ℤ))
    · obtain ⟨hgap₁, hoo₁⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₁ h1
      obtain ⟨hgap₂, hoo₂⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₂ h2
      by_cases hsame : r₂ < gapRight C r₁
      · have hr₂_oo : r₂ ∈ Set.Ioo (gapLeft C r₁) (gapRight C r₁) :=
          ⟨lt_of_lt_of_le hoo₁.1 hle, hsame⟩
        rw [hβ_gap hgap₁ hoo₁, hβ_gap hgap₁ hr₂_oo]
      · push Not at hsame
        have hv1u2 : gapRight C r₁ ≤ gapLeft C r₂ :=
          le_csSup ⟨r₂, fun _ hy => hy.2⟩ ⟨hgap₁.2.1, hsame⟩
        rw [hβ_gap hgap₁ hoo₁, hβ_gap hgap₂ hoo₂]
        exact le_trans ((gapBundle hgap₁).hang_hi i)
          (le_trans (hrow_mono hgap₁.2.1 hgap₂.1 hv1u2 (i : ℤ)) ((gapBundle hgap₂).hang_lo i))
  let α : ℝ → ℝ := glueAngles β
  have hα_per : ∀ s : ℝ, α (s + 4) = α s + 2 * Real.pi := glueAngles_periodic β
  have hα_mono : Monotone α := by
    refine glueAngles_monotone hβ_mono ?_ ?_ ?_ ?_
    · rw [hβ_mem h1C, hβ_mem h0C, hrow_one, hrow_zero]; rfl
    · rw [hβ_mem h1C, hβ_mem h0C, hrow_one, hrow_zero]; rfl
    · rw [hβ_mem h1C, hβ_mem h0C, hrow_one, hrow_zero]; rfl
    · rw [hβ_mem h1C, hβ_mem h0C, hrow_one, hrow_zero]
      change θ₀.θ (3 + 1) ≤ θ₀.θ 0 + 2 * Real.pi
      have h4 : (3 : ℤ) + 1 = 0 + 4 := by norm_num
      rw [h4, θ₀.periodic]
  have hXfull_supp : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 4,
      D.Xfull r i ∈ suppLine K (β r i) := by
    intro r hr i
    by_cases hrC : r ∈ C
    · rw [ChainGapData.Xfull, gluePath_of_mem hrC, hβ_mem hrC]
      exact midPt_mem_suppLine K (rowOfTime r) (i : ℤ)
    · obtain ⟨hgap, hoo⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr hrC
      rw [ChainGapData.Xfull, gluePath_of_isGap hgap hoo, hβ_gap hgap hoo]
      exact (gapBundle hgap).hang_seg i
        (D.hZ_seg _ _ hgap r ⟨le_of_lt hoo.1, le_of_lt hoo.2⟩ i)
  have hsupp_line : ∀ s : ℝ, gluePeriodic D.Xfull s ∈ suppLine K (α s) := by
    intro s
    unfold gluePeriodic α glueAngles
    rw [s3b_suppLine_add_int_mul_two_pi]
    exact hXfull_supp ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩ (intMod4 ⌊s⌋)
  have hsupp : ∀ s t : ℝ,
      dot2 (unitVec (α t)) (gluePeriodic D.Xfull s) ≤
        dot2 (unitVec (α t)) (gluePeriodic D.Xfull t) :=
    supp_ineq_of_suppLine hK.compact
      (fun s => D.Xfull_mem_K ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩ _)
      hsupp_line
  -- Tangential monotonicity on `[0, 1]` for each coordinate `i : Fin 4`.
  have htan_gap_seg : ∀ {u v : ℝ} (h : IsGap C u v) {s₁ s₂ : ℝ},
      s₁ ∈ Set.Icc u v → s₂ ∈ Set.Icc u v → s₁ ≤ s₂ → ∀ i : Fin 4,
      0 ≤ dot2 (tanVec ((gapBundle h).ang i)) (D.Xfull s₂ i - D.Xfull s₁ i) := by
    intro u v h s₁ s₂ hs₁ hs₂ hle i
    have hX_on : ∀ s ∈ Set.Icc u v, D.Xfull s i = Z u v s i := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with hsu | hgt
      · rw [← hsu, ChainGapData.Xfull, gluePath_of_mem h.1, ← D.hZ_left u v h i]
      · rcases eq_or_lt_of_le hs.2 with hsv | hlt'
        · rw [hsv, ChainGapData.Xfull, gluePath_of_mem h.2.1, ← D.hZ_right u v h i]
        · rw [ChainGapData.Xfull, gluePath_of_isGap h ⟨hgt, hlt'⟩]
    rw [hX_on s₁ hs₁, hX_on s₂ hs₂, hZ_eq h s₁, hZ_eq h s₂]
    unfold reparamGap
    have hw₁ := reparamGap_arg_mem_Icc h.2.2.1 hs₁
    have hw₂ := reparamGap_arg_mem_Icc h.2.2.1 hs₂
    have hwle : (s₁ - u) / (v - u) ≤ (s₂ - u) / (v - u) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt (sub_pos.mpr h.2.2.1))
    obtain ⟨c, hc0, hdiff⟩ := s3b_generalGap_interp_diff (gapBundle h).G hw₁ hw₂ hwle i
    rw [hdiff, (gapBundle h).hGN, (gapBundle h).hGM, dot2_smul_right]
    exact mul_nonneg hc0 ((gapBundle h).hang_tan i)
  have htan_C : ∀ {r₁ r₂ : ℝ}, r₁ ∈ C → r₂ ∈ C → r₁ ≤ r₂ →
      ∀ i : Fin 4, β r₁ i = β r₂ i →
      0 ≤ dot2 (tanVec (β r₁ i)) (D.Xfull r₂ i - D.Xfull r₁ i) := by
    intro r₁ r₂ h1 h2 hle i heq
    rw [hβ_mem h1, hβ_mem h2] at heq
    rw [ChainGapData.Xfull, gluePath_of_mem h1, gluePath_of_mem h2, hβ_mem h1, dot2_sub_right]
    have hrm := hrow_mono h1 h2 hle
    have hm := midPt_tan_mono hK heq (hrm ((i : ℤ) - 1)) (hrm ((i : ℤ) + 1))
    linarith
  have htan_unit : ∀ i : Fin 4, ∀ {r₁ r₂ : ℝ},
      r₁ ∈ Set.Icc (0 : ℝ) 1 → r₂ ∈ Set.Icc (0 : ℝ) 1 → r₁ ≤ r₂ → β r₁ i = β r₂ i →
      0 ≤ dot2 (tanVec (β r₁ i)) (D.Xfull r₂ i - D.Xfull r₁ i) := by
    intro i r₁ r₂ hr₁ hr₂ hle heq
    have hconst : ∀ r ∈ Set.Icc r₁ r₂, β r i = β r₁ i := fun r hr => by
      have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hr₁.1 hr.1, le_trans hr.2 hr₂.2⟩
      exact le_antisymm (heq ▸ hβ_mono i hr01 hr₂ hr.2) (hβ_mono i hr₁ hr01 hr.1)
    by_cases h1 : r₁ ∈ C <;> by_cases h2 : r₂ ∈ C
    · exact htan_C h1 h2 hle i heq
    · obtain ⟨hgap₂, hoo₂⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₂ h2
      set u₂ := gapLeft C r₂
      have h1u : r₁ ≤ u₂ := le_csSup ⟨r₂, fun _ hy => hy.2⟩ ⟨h1, hle⟩
      have hu_eq : β u₂ i = β r₁ i := hconst u₂ ⟨h1u, le_of_lt hoo₂.1⟩
      have hgap_ang : (gapBundle hgap₂).ang i = β r₁ i := by
        rw [← hβ_gap hgap₂ hoo₂ i, heq]
      have hpart1 := htan_C h1 hgap₂.1 h1u i hu_eq.symm
      have hpart2 := htan_gap_seg hgap₂ ⟨le_refl u₂, le_of_lt hgap₂.2.2.1⟩
        ⟨le_of_lt hoo₂.1, le_of_lt hoo₂.2⟩ (le_of_lt hoo₂.1) i
      rw [hgap_ang] at hpart2
      have hsplit : D.Xfull r₂ i - D.Xfull r₁ i =
          (D.Xfull r₂ i - D.Xfull u₂ i) + (D.Xfull u₂ i - D.Xfull r₁ i) := by abel
      rw [hsplit, dot2_add_right]
      exact add_nonneg hpart2 hpart1
    · obtain ⟨hgap₁, hoo₁⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₁ h1
      set v₁ := gapRight C r₁
      have hv2 : v₁ ≤ r₂ := csInf_le ⟨r₁, fun _ hy => hy.2⟩ ⟨h2, hle⟩
      have hv_eq : β v₁ i = β r₁ i := hconst v₁ ⟨le_of_lt hoo₁.2, hv2⟩
      have hgap_ang : (gapBundle hgap₁).ang i = β r₁ i := (hβ_gap hgap₁ hoo₁ i).symm
      have hpart1 := htan_gap_seg hgap₁ ⟨le_of_lt hoo₁.1, le_of_lt hoo₁.2⟩
        ⟨le_of_lt hgap₁.2.2.1, le_refl v₁⟩ (le_of_lt hoo₁.2) i
      rw [hgap_ang] at hpart1
      have hpart2 := htan_C hgap₁.2.1 h2 hv2 i (hv_eq.trans heq)
      rw [hv_eq] at hpart2
      have hsplit : D.Xfull r₂ i - D.Xfull r₁ i =
          (D.Xfull r₂ i - D.Xfull v₁ i) + (D.Xfull v₁ i - D.Xfull r₁ i) := by abel
      rw [hsplit, dot2_add_right]
      exact add_nonneg hpart2 hpart1
    · obtain ⟨hgap₁, hoo₁⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₁ h1
      obtain ⟨hgap₂, hoo₂⟩ := isGap_gapLeft_gapRight hC_closed h0C h1C hr₂ h2
      by_cases hsame : r₂ < gapRight C r₁
      · have hr₂_oo : r₂ ∈ Set.Ioo (gapLeft C r₁) (gapRight C r₁) :=
          ⟨lt_of_lt_of_le hoo₁.1 hle, hsame⟩
        have hgap_ang : (gapBundle hgap₁).ang i = β r₁ i := (hβ_gap hgap₁ hoo₁ i).symm
        have hpart := htan_gap_seg hgap₁ ⟨le_of_lt hoo₁.1, le_of_lt hoo₁.2⟩
          ⟨le_of_lt hr₂_oo.1, le_of_lt hr₂_oo.2⟩ hle i
        rwa [hgap_ang] at hpart
      · push Not at hsame
        set v₁ := gapRight C r₁
        set u₂ := gapLeft C r₂
        have hv1u2 : v₁ ≤ u₂ := le_csSup ⟨r₂, fun _ hy => hy.2⟩ ⟨hgap₁.2.1, hsame⟩
        have hv_eq : β v₁ i = β r₁ i := hconst v₁ ⟨le_of_lt hoo₁.2, hsame⟩
        have hu_eq : β u₂ i = β r₁ i :=
          hconst u₂ ⟨le_trans (le_of_lt hoo₁.2) hv1u2, le_of_lt hoo₂.1⟩
        have hgap₁_ang : (gapBundle hgap₁).ang i = β r₁ i := (hβ_gap hgap₁ hoo₁ i).symm
        have hgap₂_ang : (gapBundle hgap₂).ang i = β r₁ i := by
          rw [← hβ_gap hgap₂ hoo₂ i, heq]
        have hpart1 := htan_gap_seg hgap₁ ⟨le_of_lt hoo₁.1, le_of_lt hoo₁.2⟩
          ⟨le_of_lt hgap₁.2.2.1, le_refl v₁⟩ (le_of_lt hoo₁.2) i
        rw [hgap₁_ang] at hpart1
        have hpart2 := htan_C hgap₁.2.1 hgap₂.1 hv1u2 i (hv_eq.trans hu_eq.symm)
        rw [hv_eq] at hpart2
        have hpart3 := htan_gap_seg hgap₂ ⟨le_refl u₂, le_of_lt hgap₂.2.2.1⟩
          ⟨le_of_lt hoo₂.1, le_of_lt hoo₂.2⟩ (le_of_lt hoo₂.1) i
        rw [hgap₂_ang] at hpart3
        have hsplit : D.Xfull r₂ i - D.Xfull r₁ i =
            (D.Xfull r₂ i - D.Xfull u₂ i) + (D.Xfull u₂ i - D.Xfull v₁ i) +
              (D.Xfull v₁ i - D.Xfull r₁ i) := by abel
        rw [hsplit, dot2_add_right, dot2_add_right]
        exact add_nonneg (add_nonneg hpart3 hpart2) hpart1
  -- Global tangential monotonicity across `ℝ` (handling same floor and adjacent floors).
  have hα_int : ∀ k : ℤ, α (k : ℝ) = θ₀.θ k := by
    intro k
    unfold α glueAngles
    rw [Int.fract_intCast, Int.floor_intCast, hβ_mem h0C, hrow_zero, ← s3b_theta_eq_intMod4]
  have htan : ∀ s t : ℝ, s ≤ t → α s = α t →
      0 ≤ dot2 (tanVec (α s)) (gluePeriodic D.Xfull t - gluePeriodic D.Xfull s) := by
    intro s t hst hαeq
    set k : ℤ := ⌊s⌋
    set m : ℤ := ⌊t⌋
    have hkm : k ≤ m := Int.floor_mono hst
    have hlt_k2 : m ≤ k + 1 := by
      by_contra hgt; push Not at hgt
      have h1 : s ≤ ((k + 1 : ℤ) : ℝ) := le_of_lt (by push_cast; exact Int.lt_floor_add_one s)
      have h2 : ((k + 2 : ℤ) : ℝ) ≤ t := by
        have hm2 : (k + 2 : ℤ) ≤ m := by omega
        have h3 : ((k + 2 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        exact le_trans h3 (Int.floor_le t)
      have ha1 : α s ≤ θ₀.θ (k + 1) := by rw [← hα_int (k + 1)]; exact hα_mono h1
      have ha2 : θ₀.θ (k + 2) ≤ α t := by rw [← hα_int (k + 2)]; exact hα_mono h2
      have hstep := θ₀.step_pos (k + 1)
      have h12 : k + 1 + 1 = k + 2 := by ring
      rw [h12] at hstep
      linarith
    have hcases : m = k ∨ m = k + 1 := by omega
    rcases hcases with hmk | hmk1
    · unfold gluePeriodic
      have hfs : ⌊s⌋ = k := rfl
      have hft : ⌊t⌋ = k := hmk
      have hfr_le : Int.fract s ≤ Int.fract t := by
        rw [Int.fract, Int.fract, hfs, hft]; linarith
      have hβeq : β (Int.fract s) (intMod4 k) = β (Int.fract t) (intMod4 k) := by
        unfold α glueAngles at hαeq
        rw [hfs, hft] at hαeq; linarith
      have htan_eq : tanVec (α s) = tanVec (β (Int.fract s) (intMod4 k)) := by
        unfold α glueAngles
        rw [hfs, rl_tanVec_add_int_mul_two_pi]
      rw [hfs, hft, htan_eq]
      exact htan_unit (intMod4 k)
        ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩
        ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩ hfr_le hβeq
    · have hsk1 : s ≤ ((k + 1 : ℤ) : ℝ) := le_of_lt (by push_cast; exact Int.lt_floor_add_one s)
      have hk1t : ((k + 1 : ℤ) : ℝ) ≤ t := by rw [← hmk1]; exact Int.floor_le t
      have hα_mid : α ((k + 1 : ℤ) : ℝ) = α s :=
        le_antisymm (hαeq ▸ hα_mono hk1t) (hα_mono hsk1)
      have hβ1_eq : β (Int.fract s) (intMod4 k) = β 1 (intMod4 k) := by
        have h1 : α ((k + 1 : ℤ) : ℝ) = β 1 (intMod4 k) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hα_int (k + 1), hβ_mem h1C, hrow_one]
          exact s3b_theta_eq_intMod4 (shiftRow θ₀) k
        rw [h1] at hα_mid
        unfold α glueAngles at hα_mid
        have hfs : ⌊s⌋ = k := rfl
        rw [hfs] at hα_mid
        linarith
      have hβ2_eq : β 0 (intMod4 (k + 1)) = β (Int.fract t) (intMod4 (k + 1)) := by
        have h2 : α ((k + 1 : ℤ) : ℝ) = α t := hα_mid.trans hαeq
        unfold α glueAngles at h2
        rw [Int.fract_intCast, Int.floor_intCast, show ⌊t⌋ = k + 1 from hmk1] at h2
        linarith
      have htan1_eq : tanVec (α s) = tanVec (β (Int.fract s) (intMod4 k)) := by
        unfold α glueAngles
        rw [show ⌊s⌋ = k from rfl, rl_tanVec_add_int_mul_two_pi]
      have htan2_eq : tanVec (α s) = tanVec (β 0 (intMod4 (k + 1))) := by
        rw [← hα_mid]
        unfold α glueAngles
        rw [Int.fract_intCast, Int.floor_intCast, rl_tanVec_add_int_mul_two_pi]
      have hp1 : gluePeriodic D.Xfull ((k + 1 : ℤ) : ℝ) = D.Xfull 1 (intMod4 k) := by
        unfold gluePeriodic
        rw [Int.fract_intCast, Int.floor_intCast, intMod4_add_one, ← D.Xfull_match]
      have hp2 : gluePeriodic D.Xfull ((k + 1 : ℤ) : ℝ) = D.Xfull 0 (intMod4 (k + 1)) := by
        unfold gluePeriodic
        rw [Int.fract_intCast, Int.floor_intCast]
      have hpart1 : 0 ≤ dot2 (tanVec (α s))
          (gluePeriodic D.Xfull ((k + 1 : ℤ) : ℝ) - gluePeriodic D.Xfull s) := by
        rw [htan1_eq, hp1]
        unfold gluePeriodic
        rw [show ⌊s⌋ = k from rfl]
        exact htan_unit (intMod4 k)
          ⟨Int.fract_nonneg s, le_of_lt (Int.fract_lt_one s)⟩
          ⟨zero_le_one, le_refl 1⟩ (le_of_lt (Int.fract_lt_one s)) hβ1_eq
      have hpart2 : 0 ≤ dot2 (tanVec (α s))
          (gluePeriodic D.Xfull t - gluePeriodic D.Xfull ((k + 1 : ℤ) : ℝ)) := by
        rw [htan2_eq, hp2]
        unfold gluePeriodic
        rw [show ⌊t⌋ = k + 1 from hmk1]
        exact htan_unit (intMod4 (k + 1))
          ⟨le_refl 0, zero_le_one⟩
          ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩ (Int.fract_nonneg t) hβ2_eq
      have hsplit : gluePeriodic D.Xfull t - gluePeriodic D.Xfull s =
          (gluePeriodic D.Xfull t - gluePeriodic D.Xfull ((k + 1 : ℤ) : ℝ)) +
            (gluePeriodic D.Xfull ((k + 1 : ℤ) : ℝ) - gluePeriodic D.Xfull s) := by abel
      rw [hsplit, dot2_add_right]
      exact add_nonneg hpart2 hpart1
  exact ⟨build_moving_frame D α hα_mono hα_per hsupp htan⟩

end KuperbergArea
