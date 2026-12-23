import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-! ### Section 4.1: Symmetric Matrix Along the Moving Frame (Proposition 4.1) -/

/-- The 2x2 matrix built from opposite-edge normal differences `d 0 - d 2` and `d 1 - d 3`. -/
def quadMatrix (d : Fin 4 → Pt) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(d 0 - d 2).1, (d 0 - d 2).2; (d 1 - d 3).1, (d 1 - d 3).2]

/-- Interlaced octagon vertices `Y 0, X 0, Y 1, X 1, Y 2, X 2, Y 3, X 3`. -/
def octVerts (Y X : Fin 4 → Pt) : Fin 8 → Pt :=
  ![Y 0, X 0, Y 1, X 1, Y 2, X 2, Y 3, X 3]

/-- Fundamental identity `d_i · X = [Y_i, X] + [X, Y_{i+1}]` for `d_i = -rot90 (Y_{i+1} - Y_i)`. -/
lemma dot2_d_eq_det (Y : Fin 4 → Pt) (i : Fin 4) (X : Pt) :
    dot2 (-rot90 (Y (i + 1) - Y i)) X = det2 (Y i) X + det2 X (Y (i + 1)) := by
  unfold dot2 rot90 det2
  simp
  ring

lemma dot2_d_self_left (Y : Fin 4 → Pt) (i : Fin 4) :
    dot2 (-rot90 (Y (i + 1) - Y i)) (Y i) = det2 (Y i) (Y (i + 1)) := by
  rw [dot2_d_eq_det, det2_self, zero_add]

lemma dot2_d_self_right (Y : Fin 4 → Pt) (i : Fin 4) :
    dot2 (-rot90 (Y (i + 1) - Y i)) (Y (i + 1)) = det2 (Y i) (Y (i + 1)) := by
  rw [dot2_d_eq_det, det2_self, add_zero]

lemma dot2_d_sub_det2 (Y : Fin 4 → Pt) (i : Fin 4) (X : Pt) :
    dot2 (-rot90 (Y (i + 1) - Y i)) X - det2 (Y i) (Y (i + 1)) =
      det2 (X - Y i) (Y (i + 1) - Y i) := by
  unfold dot2 rot90 det2
  simp
  ring

lemma dot2_d_le_endpoint (Y : Fin 4 → Pt) (i : Fin 4) (X : Pt)
    (h : 0 ≤ det2 (Y (i + 1) - Y i) (X - Y i)) :
    dot2 (-rot90 (Y (i + 1) - Y i)) X ≤ det2 (Y i) (Y (i + 1)) := by
  have h1 := dot2_d_sub_det2 Y i X
  have h2 := det2_antisymm (X - Y i) (Y (i + 1) - Y i)
  linarith

lemma sum_dot2_d_eq_det (Y X : Fin 4 → Pt) :
    ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (X i) =
      ∑ i : Fin 4, (det2 (Y i) (X i) + det2 (X i) (Y (i + 1))) := by
  refine Finset.sum_congr rfl fun i _ => dot2_d_eq_det Y i (X i)

lemma sum_det2_octVerts (Y X : Fin 4 → Pt) :
    ∑ k : Fin 8, det2 (octVerts Y X k) (octVerts Y X (k + 1)) =
      ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (X i) := by
  rw [sum_dot2_d_eq_det, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp [octVerts]
  ring

lemma sum_edgeNormal_eq_zero (Y : Fin 4 → Pt) :
    ∑ i : Fin 4, (-rot90 (Y (i + 1) - Y i)) = 0 := by
  rw [Fin.sum_univ_four]
  ext <;> simp [rot90]

lemma det2_neg_rot90 (u v : Pt) :
    det2 (-rot90 u) (-rot90 v) = det2 u v := by
  unfold det2 rot90
  simp
  ring

lemma det2_edgeNormal_sum (Y : Fin 4 → Pt) :
    det2 (-rot90 (Y 1 - Y 0)) (-rot90 (Y 2 - Y 1)) +
      det2 (-rot90 (Y 3 - Y 2)) (-rot90 (Y 0 - Y 3)) =
      ∑ i : Fin 4, det2 (Y i) (Y (i + 1)) := by
  rw [Fin.sum_univ_four]
  unfold det2 rot90
  simp
  ring

lemma MovingFrame.P_add_two {K : Set Pt} (F : MovingFrame K) (s : ℝ) :
    F.P (s + 2) = -(F.P s) := by
  have h2 : s + 2 = (s + 1) + 1 := by ring
  rw [h2, F.shift_P, F.shift_P, Matrix.mul_assoc, matJ_sq, Matrix.mul_neg, Matrix.mul_one]

lemma quadMatrix_mul_P_trace {K : Set Pt} (F : MovingFrame K)
    (d : Fin 4 → Pt) (hd : ∑ i : Fin 4, d i = 0) (s : ℝ) :
    ∑ i : Fin 4, dot2 (d i) (F.p (s + (i : ℕ))) = (quadMatrix d * F.P s).trace := by
  have hsum : d 0 + d 1 + d 2 + d 3 = 0 := by
    simpa [Fin.sum_univ_four] using hd
  have h1 : (d 0).1 + (d 1).1 + (d 2).1 + (d 3).1 = 0 := by
    simpa using congrArg Prod.fst hsum
  have h2 : (d 0).2 + (d 1).2 + (d 2).2 + (d 3).2 = 0 := by
    simpa using congrArg Prod.snd hsum
  simp_rw [F.eq_frame]
  rw [Fin.sum_univ_four]
  simp [AVert, matMulPt, dot2, quadMatrix, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (F.c s).1 * h1 + (F.c s).2 * h2

lemma quadMatrix_det (d : Fin 4 → Pt) (hd : ∑ i : Fin 4, d i = 0) :
    (quadMatrix d).det = 2 * (det2 (d 0) (d 1) + det2 (d 2) (d 3)) := by
  have hsum : d 0 + d 1 + d 2 + d 3 = 0 := by
    simpa [Fin.sum_univ_four] using hd
  have h1 : (d 0).1 + (d 1).1 + (d 2).1 + (d 3).1 = 0 := by
    simpa using congrArg Prod.fst hsum
  have h2 : (d 0).2 + (d 1).2 + (d 2).2 + (d 3).2 = 0 := by
    simpa using congrArg Prod.snd hsum
  simp only [quadMatrix, Matrix.det_fin_two, det2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_sub, Prod.snd_sub]
  have hd3_1 : (d 3).1 = -((d 0).1 + (d 1).1 + (d 2).1) := by linarith
  have hd3_2 : (d 3).2 = -((d 0).2 + (d 1).2 + (d 2).2) := by linarith
  rw [hd3_1, hd3_2]
  ring

lemma symm_trace_sq_eq (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Z 0 1 = Z 1 0) :
    Z.trace ^ 2 = 4 * Z.det + (Z 0 0 - Z 1 1) ^ 2 + 4 * Z 0 1 ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two]
  rw [← hZ]
  ring

lemma symm_four_det_le_trace_sq (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : Z 0 1 = Z 1 0) :
    4 * Z.det ≤ Z.trace ^ 2 := by
  have h := symm_trace_sq_eq Z hZ
  nlinarith [sq_nonneg (Z 0 0 - Z 1 1), sq_nonneg (Z 0 1)]

lemma exists_symm_nonneg_trace {K : Set Pt} (F : MovingFrame K)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ s₀ : ℝ, (S * F.P s₀) 0 1 = (S * F.P s₀) 1 0 ∧ 0 ≤ (S * F.P s₀).trace := by
  let g : ℝ → ℝ := fun s => (S * F.P s) 0 1 - (S * F.P s) 1 0
  have hP_entry : ∀ i j : Fin 2, Continuous (fun s => F.P s i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp F.cont_P)
  have hg_cont : Continuous g := by
    have hmul : ∀ i j : Fin 2, Continuous (fun s => (S * F.P s) i j) := fun i j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact (continuous_const.mul (hP_entry 0 j)).add (continuous_const.mul (hP_entry 1 j))
    exact (hmul 0 1).sub (hmul 1 0)
  have hflip : ∀ s : ℝ, S * F.P (s + 2) = -(S * F.P s) := fun s => by
    rw [F.P_add_two, Matrix.mul_neg]
  have hg_flip : ∀ s : ℝ, g (s + 2) = -g s := fun s => by
    simp only [g, hflip, Matrix.neg_apply]
    ring
  have hg2 : g 2 = -g 0 := by
    simpa using hg_flip 0
  have hzero : ∃ s₁ : ℝ, g s₁ = 0 := by
    rcases le_total (g 0) 0 with h0 | h0
    · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 2) := ⟨h0, by linarith⟩
      obtain ⟨s₁, _, hs₁⟩ :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hg_cont.continuousOn hmem
      exact ⟨s₁, hs₁⟩
    · have hmem : (0 : ℝ) ∈ Set.Icc (g 2) (g 0) := ⟨by linarith, h0⟩
      obtain ⟨s₁, _, hs₁⟩ :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hg_cont.continuousOn hmem
      exact ⟨s₁, hs₁⟩
  obtain ⟨s₁, hs₁⟩ := hzero
  by_cases htr : 0 ≤ (S * F.P s₁).trace
  · exact ⟨s₁, sub_eq_zero.mp hs₁, htr⟩
  · refine ⟨s₁ + 2, ?_, ?_⟩
    · have hs₂ : g (s₁ + 2) = 0 := by
        rw [hg_flip, hs₁, neg_zero]
      exact sub_eq_zero.mp hs₂
    · rw [hflip, Matrix.trace_neg]
      linarith

/-- Core linear-algebra and IVT bound (Proposition 4.1) stated for edge normal vectors `d`. -/
theorem quad_bound_of_normals {K : Set Pt} (F : MovingFrame K)
    (d : Fin 4 → Pt) (m4 : ℝ)
    (hd_sum : ∑ i : Fin 4, d i = 0)
    (hd_area : det2 (d 0) (d 1) + det2 (d 2) (d 3) = 2 * m4)
    (h_oct : ∀ X : Fin 4 → Pt, (∀ i, X i ∈ K) →
      ∑ i : Fin 4, dot2 (d i) (X i) ≤ 2 * area K) :
    qVal K * m4 ≤ (area K) ^ 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := quadMatrix d
  obtain ⟨s₀, hsymm, htr_nonneg⟩ := exists_symm_nonneg_trace F S
  let Z : Matrix (Fin 2) (Fin 2) ℝ := S * F.P s₀
  have htr_le : Z.trace ≤ 2 * area K := by
    have htr_eq : ∑ i : Fin 4, dot2 (d i) (F.p (s₀ + (i : ℕ))) = Z.trace :=
      quadMatrix_mul_P_trace F d hd_sum s₀
    rw [← htr_eq]
    exact h_oct (fun i => F.p (s₀ + (i : ℕ))) (fun i => F.mem_K _)
  have hdet_S : S.det = 4 * m4 := by
    rw [quadMatrix_det d hd_sum, hd_area]
    ring
  have hdet_Z : Z.det = qVal K * m4 := by
    change (S * F.P s₀).det = qVal K * m4
    rw [Matrix.det_mul, hdet_S, F.det_P]
    ring
  have h4det : 4 * Z.det ≤ Z.trace ^ 2 := symm_four_det_le_trace_sq Z hsymm
  have htr_sq : Z.trace ^ 2 ≤ (2 * area K) ^ 2 := by
    nlinarith
  nlinarith

/-- Core Proposition 4.1 bound for an inscribed quadrilateral `Y` of signed area `m4`
satisfying the octagon bound `(4.1)`. -/
theorem quad_bound_core {K : Set Pt} (F : MovingFrame K)
    (Y : Fin 4 → Pt) (m4 : ℝ)
    (hY_area : ∑ i : Fin 4, det2 (Y i) (Y (i + 1)) = 2 * m4)
    (h_oct : ∀ X : Fin 4 → Pt, (∀ i, X i ∈ K) →
      ∑ i : Fin 4, dot2 (-rot90 (Y (i + 1) - Y i)) (X i) ≤ 2 * area K) :
    qVal K * m4 ≤ (area K) ^ 2 := by
  refine quad_bound_of_normals F (fun i => -rot90 (Y (i + 1) - Y i)) m4
    (sum_edgeNormal_eq_zero Y) ?_ h_oct
  rw [← hY_area]
  exact det2_edgeNormal_sum Y

/-- Proposition 4.1 (`qVal K * mVal 4 K ≤ (area K)^2`), parameterized by a maximizing
quadrilateral `Y` satisfying the shoelace area formula and the octagon bound `(4.1)`. -/
theorem prop_4_1 {K : Set Pt} {P : (Fin 4 → Pt) → Prop} (F : MovingFrame K)
    (h_max : ∃ Y : Fin 4 → Pt, P Y ∧
      ∑ i : Fin 4, det2 (Y i) (Y (i + 1)) = 2 * mVal 4 K)
    (h_oct : ∀ Y : Fin 4 → Pt, P Y → ∀ X : Fin 4 → Pt, (∀ i, X i ∈ K) →
      ∑ i : Fin 4, (det2 (Y i) (X i) + det2 (X i) (Y (i + 1))) ≤ 2 * area K) :
    qVal K * mVal 4 K ≤ (area K) ^ 2 := by
  obtain ⟨Y, hPY, hY_area⟩ := h_max
  refine quad_bound_core F Y (mVal 4 K) hY_area fun X hX => ?_
  rw [sum_dot2_d_eq_det]
  exact h_oct Y hPY X hX

/-- Proposition 4.1 (`qVal K * mVal 4 K ≤ (area K)^2`), parameterized directly by
maximizer existence and polygon area formulas. -/
theorem prop_4_1_of_area {K : Set Pt} {P : (Fin 4 → Pt) → Prop} (F : MovingFrame K)
    (h_max : ∃ Y : Fin 4 → Pt, P Y ∧ area (convexHull ℝ (Set.range Y)) = mVal 4 K)
    (h_shoelace : ∀ Y : Fin 4 → Pt, P Y →
      ∑ i : Fin 4, det2 (Y i) (Y (i + 1)) = 2 * area (convexHull ℝ (Set.range Y)))
    (h_oct : ∀ Y : Fin 4 → Pt, P Y → ∀ X : Fin 4 → Pt, (∀ i, X i ∈ K) →
      ∑ i : Fin 4, (det2 (Y i) (X i) + det2 (X i) (Y (i + 1))) ≤ 2 * area K) :
    qVal K * mVal 4 K ≤ (area K) ^ 2 := by
  obtain ⟨Y, hPY, hY_max⟩ := h_max
  refine prop_4_1 F ⟨Y, hPY, ?_⟩ h_oct
  rw [h_shoelace Y hPY, hY_max]

end KuperbergArea
