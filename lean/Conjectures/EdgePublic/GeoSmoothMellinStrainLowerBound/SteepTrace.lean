import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea

/-!
  Steep-Gaussian trace sum bound (LB13) and degree-6 rigidity at good vertices.
  Follows EDGE-Public D1/paper.md section LB5.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal RealInnerProductSpace Matrix
open GeoCD.VertexStar (D)

/-- Rescaled chord length between vertices `i` and `j`. -/
def edgeLen {n : ℕ} (x : Fin n → X) (i j : Fin n) : ℝ :=
  H n * chord (x i) (x j)

lemma edgeLen_symm {n : ℕ} (x : Fin n → X) (i j : Fin n) :
    edgeLen x i j = edgeLen x j i := by
  simp [edgeLen, chord_symm]

lemma edgeLen_nonneg {n : ℕ} (x : Fin n → X) (i j : Fin n) :
    0 ≤ edgeLen x i j :=
  mul_nonneg (H_nonneg n) (chord_nonneg _ _)

/-- Metric distortion matrix `C_T = F_Tᵀ F_T - I` for ordered face `(i, j, k)`. -/
def triC {n : ℕ} (x : Fin n → X) (i j k : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r12 := edgeLen x i j ^ 2
  let r13 := edgeLen x i k ^ 2
  let r23 := edgeLen x j k ^ 2
  ![![r12 - 1, (r13 - r23) / Real.sqrt 3],
    ![(r13 - r23) / Real.sqrt 3, (2 / 3 : ℝ) * r13 + (2 / 3 : ℝ) * r23 - (1 / 3 : ℝ) * r12 - 1]]

/-- Trace of `triC x i j k`. -/
def triTrace {n : ℕ} (x : Fin n → X) (i j k : Fin n) : ℝ :=
  (2 / 3 : ℝ) * (edgeLen x i j ^ 2 + edgeLen x j k ^ 2 + edgeLen x k i ^ 2 - 3)

/-- Rescaled flat triangle area `(b / 2) * √(det(I + C_T))`. -/
def triArea {n : ℕ} (x : Fin n → X) (i j k : Fin n) : ℝ :=
  (b / 2) * Real.sqrt ((1 + triC x i j k 0 0) * (1 + triC x i j k 1 1) - triC x i j k 0 1 ^ 2)

/-- Bad edge predicate: edge length deviates from `1` by more than `1 / 100`. -/
def badEdge {n : ℕ} (x : Fin n → X) (i j : Fin n) : Prop :=
  edge x i j ∧ (1 / 100 : ℝ) < |edgeLen x i j - 1|

lemma badEdge_symm {n : ℕ} {x : Fin n → X} {i j : Fin n} (h : badEdge x i j) :
    badEdge x j i :=
  ⟨h.1.symm, by rw [edgeLen_symm]; exact h.2⟩

lemma triC_trace_eq {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    triC x i j k 0 0 + triC x i j k 1 1 = triTrace x i j k := by
  simp only [triC, triTrace, Matrix.cons_val_zero, Matrix.cons_val_one, edgeLen_symm x k i]
  ring

lemma triC_symm {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    triC x i j k 0 1 = triC x i j k 1 0 := by
  simp [triC]

lemma triC_det_one_eq_cross {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    (1 + triC x i j k 0 0) * (1 + triC x i j k 1 1) - triC x i j k 0 1 ^ 2 =
      (4 / 3 : ℝ) * H n ^ 4 * (((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i))) := by
  set u := x j - x i
  set w := x k - x i
  have h12 : edgeLen x i j ^ 2 = H n ^ 2 * (u ⬝ᵥ u) := by
    rw [edgeLen, mul_pow, chord_sq, show x i - x j = -u by simp [u], neg_dotProduct, dotProduct_neg, neg_neg]
  have h13 : edgeLen x i k ^ 2 = H n ^ 2 * (w ⬝ᵥ w) := by
    rw [edgeLen, mul_pow, chord_sq, show x i - x k = -w by simp [w], neg_dotProduct, dotProduct_neg, neg_neg]
  have h23 : edgeLen x j k ^ 2 = H n ^ 2 * ((u - w) ⬝ᵥ (u - w)) := by
    rw [edgeLen, mul_pow, chord_sq, show x j - x k = u - w by dsimp [u, w]; abel]
  have hdiff : (u - w) ⬝ᵥ (u - w) = u ⬝ᵥ u - 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w u]; ring
  have hcr := cross_dot_cross u w u w
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [triC, Matrix.cons_val_zero, Matrix.cons_val_one, h12, h13, h23, hdiff, hcr, div_pow, hs3,
    dotProduct_comm w u]
  ring

lemma triArea_eq_cross {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    triArea x i j k =
      (H n ^ 2 / 2) * Real.sqrt (((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i))) := by
  unfold triArea
  rw [triC_det_one_eq_cross]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (4 / 3 : ℝ) * H n ^ 4),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
      show H n ^ 4 = (H n ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hb_mul : (b / 2) * Real.sqrt (4 / 3 : ℝ) = 1 / 2 := by
    have h1 : 0 ≤ (b / 2) * Real.sqrt (4 / 3 : ℝ) := mul_nonneg (by linarith [b_pos]) (Real.sqrt_nonneg _)
    have hsq : ((b / 2) * Real.sqrt (4 / 3 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, b_sq, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [h1, hsq]
  calc (b / 2) * (Real.sqrt (4 / 3) * H n ^ 2 *
          Real.sqrt (((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i))))
      = ((b / 2) * Real.sqrt (4 / 3)) * H n ^ 2 *
          Real.sqrt (((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i))) := by ring
    _ = (H n ^ 2 / 2) *
          Real.sqrt (((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i))) := by rw [hb_mul]; ring

lemma triC_quad_eq {n : ℕ} (x : Fin n → X) (i j k : Fin n) (a c : ℝ) :
    let e1 := H n • (x j - x i)
    let e2 := (b⁻¹ : ℝ) • (H n • (x k - x i) - (1 / 2 : ℝ) • e1)
    let v := a • e1 + c • e2
    v ⬝ᵥ v = (a ^ 2 + c ^ 2) +
      (a ^ 2 * triC x i j k 0 0 + 2 * a * c * triC x i j k 0 1 + c ^ 2 * triC x i j k 1 1) := by
  intro e1 e2 v
  set u := x j - x i
  set w := x k - x i
  have h12 : edgeLen x i j ^ 2 = H n ^ 2 * (u ⬝ᵥ u) := by
    rw [edgeLen, mul_pow, chord_sq, show x i - x j = -u by simp [u], neg_dotProduct, dotProduct_neg, neg_neg]
  have h13 : edgeLen x i k ^ 2 = H n ^ 2 * (w ⬝ᵥ w) := by
    rw [edgeLen, mul_pow, chord_sq, show x i - x k = -w by simp [w], neg_dotProduct, dotProduct_neg, neg_neg]
  have h23 : edgeLen x j k ^ 2 = H n ^ 2 * ((u - w) ⬝ᵥ (u - w)) := by
    rw [edgeLen, mul_pow, chord_sq, show x j - x k = u - w by dsimp [u, w]; abel]
  have hdiff : (u - w) ⬝ᵥ (u - w) = u ⬝ᵥ u - 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w u]; ring
  have hv_exp : v ⬝ᵥ v =
      a ^ 2 * (H n ^ 2 * (u ⬝ᵥ u)) +
      2 * a * c * (b⁻¹ * H n ^ 2 * (u ⬝ᵥ w - (1 / 2 : ℝ) * (u ⬝ᵥ u))) +
      c ^ 2 * (b⁻¹ ^ 2 * H n ^ 2 * (w ⬝ᵥ w - u ⬝ᵥ w + (1 / 4 : ℝ) * (u ⬝ᵥ u))) := by
    dsimp only [v, e1, e2]
    change (a • (H n • u) + c • (b⁻¹ • (H n • w - (1 / 2 : ℝ) • (H n • u)))) ⬝ᵥ
      (a • (H n • u) + c • (b⁻¹ • (H n • w - (1 / 2 : ℝ) • (H n • u)))) = _
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w u]
    ring
  have hb_eq : b⁻¹ = 2 / Real.sqrt 3 := by unfold b; field_simp
  have hb2 : b⁻¹ ^ 2 = 4 / 3 := by rw [inv_pow, b_sq]; norm_num
  rw [hv_exp, hb2]
  simp only [triC, Matrix.cons_val_zero, Matrix.cons_val_one, h12, h13, h23, hdiff]
  rw [hb_eq]; ring

lemma triC_entry_bounds {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x) {i j k : Fin n} (hf : face x i j k) :
    let C := triC x i j k
    let S := faceStrain x i j k
    |C 0 0| ≤ (2 * Q + 1) * Real.sqrt S ∧
    |C 0 1| ≤ 2 * (2 * Q + 1) * Real.sqrt S ∧
    |C 1 1| ≤ 2 * (2 * Q + 1) * Real.sqrt S ∧
    |C 0 0 * C 1 1 - C 0 1 ^ 2| ≤ 6 * (2 * Q + 1) ^ 2 * S ∧
    |triTrace x i j k| ≤ 3 * (2 * Q + 1) * Real.sqrt S := by
  intro C S
  have hQ_nn : 0 ≤ Q := by
    have b0 := (hf.edge hx hQ h4).bounds hx
    have hq0 : 0 ≤ H n * chord (x i) (x j) := mul_nonneg (H_nonneg n) (chord_nonneg _ _)
    linarith only [b0.2, hq0]
  have hsq_bd : ∀ a c : Fin n, edge x a c →
      |edgeLen x a c ^ 2 - 1| ≤ (2 * Q + 1) * |edgeLen x a c - 1| := fun a c he => by
    have hb := he.bounds hx
    rw [show edgeLen x a c ^ 2 - 1 = (edgeLen x a c + 1) * (edgeLen x a c - 1) by ring,
        abs_mul, abs_of_nonneg (by linarith [edgeLen_nonneg x a c])]
    exact mul_le_mul_of_nonneg_right (by linarith only [hb.2] : H n * chord (x a) (x c) + 1 ≤ 2 * Q + 1) (abs_nonneg _)
  have ha_le : ∀ r : ℝ, r ^ 2 ≤ S → |r| ≤ Real.sqrt S := fun r hr => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hr
  have hd12 : |edgeLen x i j ^ 2 - 1| ≤ (2 * Q + 1) * Real.sqrt S :=
    (hsq_bd i j (hf.edge hx hQ h4)).trans (mul_le_mul_of_nonneg_left
      (ha_le _ (by dsimp only [S, faceStrain, edgeLen]; linarith only [sq_nonneg (H n * chord (x j) (x k) - 1), sq_nonneg (H n * chord (x k) (x i) - 1)])) (by linarith))
  have hd23 : |edgeLen x j k ^ 2 - 1| ≤ (2 * Q + 1) * Real.sqrt S :=
    (hsq_bd j k (hf.cycle.edge hx hQ h4)).trans (mul_le_mul_of_nonneg_left
      (ha_le _ (by dsimp only [S, faceStrain, edgeLen]; linarith only [sq_nonneg (H n * chord (x i) (x j) - 1), sq_nonneg (H n * chord (x k) (x i) - 1)])) (by linarith))
  have hd13 : |edgeLen x i k ^ 2 - 1| ≤ (2 * Q + 1) * Real.sqrt S := by
    rw [edgeLen_symm x i k]
    exact (hsq_bd k i (hf.cycle.cycle.edge hx hQ h4)).trans (mul_le_mul_of_nonneg_left
      (ha_le _ (by dsimp only [S, faceStrain, edgeLen]; linarith only [sq_nonneg (H n * chord (x i) (x j) - 1), sq_nonneg (H n * chord (x j) (x k) - 1)])) (by linarith))
  have h00 : |C 0 0| ≤ (2 * Q + 1) * Real.sqrt S := by simpa [C, triC] using hd12
  have h01 : |C 0 1| ≤ 2 * (2 * Q + 1) * Real.sqrt S := by
    have heq : C 0 1 = ((edgeLen x i k ^ 2 - 1) - (edgeLen x j k ^ 2 - 1)) / Real.sqrt 3 := by
      simp [C, triC]
    rw [heq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_self (abs_nonneg _) hs3).trans ((abs_sub _ _).trans (by linarith only [hd13, hd23]))
  have h11 : |C 1 1| ≤ 2 * (2 * Q + 1) * Real.sqrt S := by
    have heq : C 1 1 = (2 / 3 : ℝ) * (edgeLen x i k ^ 2 - 1) +
        (2 / 3 : ℝ) * (edgeLen x j k ^ 2 - 1) - (1 / 3 : ℝ) * (edgeLen x i j ^ 2 - 1) := by
      simp [C, triC]; ring
    rw [heq]
    have h1 := abs_sub ((2 / 3 : ℝ) * (edgeLen x i k ^ 2 - 1) + (2 / 3 : ℝ) * (edgeLen x j k ^ 2 - 1))
      ((1 / 3 : ℝ) * (edgeLen x i j ^ 2 - 1))
    have h2 := abs_add_le ((2 / 3 : ℝ) * (edgeLen x i k ^ 2 - 1)) ((2 / 3 : ℝ) * (edgeLen x j k ^ 2 - 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h1 h2
    have hnn : 0 ≤ (2 * Q + 1) * Real.sqrt S := mul_nonneg (by linarith only [hQ_nn]) (Real.sqrt_nonneg _)
    linarith only [h1, h2, hd12, hd13, hd23, hnn]
  have hdet : |C 0 0 * C 1 1 - C 0 1 ^ 2| ≤ 6 * (2 * Q + 1) ^ 2 * S := by
    have hS_nn : 0 ≤ S := faceStrain_nonneg x i j k
    have hm1 : |C 0 0 * C 1 1| ≤ 2 * (2 * Q + 1) ^ 2 * S := by
      rw [abs_mul]
      calc |C 0 0| * |C 1 1|
          ≤ ((2 * Q + 1) * Real.sqrt S) * (2 * (2 * Q + 1) * Real.sqrt S) :=
            mul_le_mul h00 h11 (abs_nonneg _) (by positivity)
        _ = 2 * (2 * Q + 1) ^ 2 * Real.sqrt S ^ 2 := by ring
        _ = 2 * (2 * Q + 1) ^ 2 * S := by rw [Real.sq_sqrt hS_nn]
    have hm2 : C 0 1 ^ 2 ≤ 4 * (2 * Q + 1) ^ 2 * S := by
      rw [← sq_abs]
      calc |C 0 1| ^ 2 ≤ (2 * (2 * Q + 1) * Real.sqrt S) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h01 2
        _ = 4 * (2 * Q + 1) ^ 2 * Real.sqrt S ^ 2 := by ring
        _ = 4 * (2 * Q + 1) ^ 2 * S := by rw [Real.sq_sqrt hS_nn]
    have hs := abs_sub (C 0 0 * C 1 1) (C 0 1 ^ 2)
    rw [abs_of_nonneg (sq_nonneg (C 0 1))] at hs
    linarith only [hs, hm1, hm2]
  have htr : |triTrace x i j k| ≤ 3 * (2 * Q + 1) * Real.sqrt S := by
    rw [← triC_trace_eq]
    exact (abs_add_le _ _).trans (by linarith only [h00, h11])
  exact ⟨h00, h01, h11, hdet, htr⟩

lemma triArea_approx {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hq : 0 < q) (hQ1 : 1 ≤ Q) (hQ : Q < H n) (h4 : noFour x)
    {i j k : Fin n} (hf : face x i j k) :
    let c_lo := Real.sqrt (q ^ 6 / (3 * Q ^ 2))
    let K := (b / 2) * max ((6 * (2 * Q + 1) ^ 2 + (9 / 4) * (2 * Q + 1) ^ 2) / c_lo)
        (((5 * Q ^ 2 + 1) / 4 + 1 / 4) * 9 * (2 * Q + 1) ^ 2)
    |triArea x i j k - (b / 2) * (1 + triTrace x i j k / 2)| ≤ K * faceStrain x i j k := by
  intro c_lo K
  set C := triC x i j k
  set tr := triTrace x i j k
  set detC := C 0 0 * C 1 1 - C 0 1 ^ 2
  set S := faceStrain x i j k
  have hS_nn : 0 ≤ S := faceStrain_nonneg x i j k
  have hQ_pos : 0 < Q := by linarith
  have hc_lo_pos : 0 < c_lo := Real.sqrt_pos.mpr (by positivity)
  have hdet_eq : (1 + C 0 0) * (1 + C 1 1) - C 0 1 ^ 2 = 1 + tr + detC := by
    dsimp only [detC, tr]; rw [← triC_trace_eq]; ring
  have hdet_lo : c_lo ^ 2 ≤ 1 + tr + detC := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ q ^ 6 / (3 * Q ^ 2)), ← hdet_eq, triC_det_one_eq_cross]
    have ha := hf.area_bound hx hq
    have hcr_eq : ((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i)) =
        ((x i - x k) ⨯₃ (x j - x k)) ⬝ᵥ ((x i - x k) ⨯₃ (x j - x k)) := by
      have : (x i - x k) ⨯₃ (x j - x k) = (x j - x i) ⨯₃ (x k - x i) := by
        ext l; fin_cases l <;> simp [cross_apply] <;> ring
      rw [this]
    rw [hcr_eq]
    rw [div_le_iff₀ (by positivity : 0 < 3 * Q ^ 2)]
    linarith only [ha]
  have hsqrt_lo : c_lo ≤ Real.sqrt (1 + tr + detC) :=
    Real.le_sqrt_of_sq_le hdet_lo
  have hsqrt_hi : Real.sqrt (1 + tr + detC) ≤ 5 * Q ^ 2 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← hdet_eq]
    have h12 := (hf.edge hx hQ h4).bounds hx
    have h23 := (hf.cycle.edge hx hQ h4).bounds hx
    have h31 := (hf.cycle.cycle.edge hx hQ h4).bounds hx
    have h00_le : 1 + C 0 0 ≤ 4 * Q ^ 2 := by
      simp only [C, triC, Matrix.cons_val_zero]
      have : edgeLen x i j ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ (edgeLen_nonneg _ _ _) h12.2 2
      linarith only [this]
    have h11_le : 1 + C 1 1 ≤ 6 * Q ^ 2 := by
      simp only [C, triC, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : edgeLen x i k ^ 2 ≤ (2 * Q) ^ 2 := by
        rw [edgeLen_symm]; exact pow_le_pow_left₀ (edgeLen_nonneg _ _ _) h31.2 2
      have h2 : edgeLen x j k ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ (edgeLen_nonneg _ _ _) h23.2 2
      have h3 : 0 ≤ edgeLen x i j ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, h3, hQ1]
    have h00_nn : 0 ≤ 1 + C 0 0 := by simp [C, triC]; exact sq_nonneg _
    nlinarith only [h00_le, h11_le, h00_nn, sq_nonneg (C 0 1), hQ1]
  obtain ⟨_, _, _, hdet_bd, htr_bd⟩ := triC_entry_bounds hx hQ h4 hf
  have htr2_bd : tr ^ 2 ≤ 9 * (2 * Q + 1) ^ 2 * S := by
    rw [← sq_abs]
    calc |tr| ^ 2 ≤ (3 * (2 * Q + 1) * Real.sqrt S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htr_bd 2
      _ = 9 * (2 * Q + 1) ^ 2 * Real.sqrt S ^ 2 := by ring
      _ = 9 * (2 * Q + 1) ^ 2 * S := by rw [Real.sq_sqrt hS_nn]
  have hcore : |Real.sqrt (1 + tr + detC) - (1 + tr / 2)| ≤
      max ((6 * (2 * Q + 1) ^ 2 + (9 / 4) * (2 * Q + 1) ^ 2) / c_lo)
        (((5 * Q ^ 2 + 1) / 4 + 1 / 4) * 9 * (2 * Q + 1) ^ 2) * S := by
    by_cases hpos : 0 ≤ 1 + tr / 2
    · have hden_ge : c_lo ≤ Real.sqrt (1 + tr + detC) + (1 + tr / 2) := by linarith only [hsqrt_lo, hpos]
      have hden_pos : 0 < Real.sqrt (1 + tr + detC) + (1 + tr / 2) := by linarith only [hc_lo_pos, hden_ge]
      have hnum_eq : (Real.sqrt (1 + tr + detC) - (1 + tr / 2)) *
          (Real.sqrt (1 + tr + detC) + (1 + tr / 2)) = detC - tr ^ 2 / 4 := by
        have hsq := Real.sq_sqrt (le_trans (sq_nonneg c_lo) hdet_lo)
        linarith only [hsq]
      have habs_eq : |Real.sqrt (1 + tr + detC) - (1 + tr / 2)| =
          |detC - tr ^ 2 / 4| / (Real.sqrt (1 + tr + detC) + (1 + tr / 2)) := by
        rw [eq_div_iff hden_pos.ne', ← abs_of_pos hden_pos, ← abs_mul, hnum_eq]
      have hnum_le : |detC - tr ^ 2 / 4| ≤ (6 * (2 * Q + 1) ^ 2 + (9 / 4) * (2 * Q + 1) ^ 2) * S := by
        have := abs_sub detC (tr ^ 2 / 4)
        rw [abs_of_nonneg (by positivity : 0 ≤ tr ^ 2 / 4)] at this
        linarith only [this, hdet_bd, htr2_bd]
      calc |Real.sqrt (1 + tr + detC) - (1 + tr / 2)|
          ≤ ((6 * (2 * Q + 1) ^ 2 + (9 / 4) * (2 * Q + 1) ^ 2) * S) / c_lo := by
            rw [habs_eq]
            exact div_le_div₀ (by positivity) hnum_le hc_lo_pos hden_ge
        _ = ((6 * (2 * Q + 1) ^ 2 + (9 / 4) * (2 * Q + 1) ^ 2) / c_lo) * S := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn
    · push Not at hpos
      have htr_lt : tr < -2 := by linarith only [hpos]
      have htr2_gt : 4 < tr ^ 2 := by nlinarith only [htr_lt]
      have habs : |Real.sqrt (1 + tr + detC) - (1 + tr / 2)| ≤
          5 * Q ^ 2 + (1 + tr ^ 2 / 4) := by
        have h1 : 0 ≤ Real.sqrt (1 + tr + detC) - (1 + tr / 2) := by
          linarith only [Real.sqrt_nonneg (1 + tr + detC), hpos]
        rw [abs_of_nonneg h1]
        have h2 : -1 - tr / 2 ≤ tr ^ 2 / 4 := by nlinarith only [htr_lt, sq_nonneg (tr + 2)]
        linarith only [hsqrt_hi, h2]
      calc |Real.sqrt (1 + tr + detC) - (1 + tr / 2)|
          ≤ ((5 * Q ^ 2 + 1) / 4 + 1 / 4) * tr ^ 2 := by nlinarith only [habs, htr2_gt, hQ1]
        _ ≤ ((5 * Q ^ 2 + 1) / 4 + 1 / 4) * (9 * (2 * Q + 1) ^ 2 * S) :=
            mul_le_mul_of_nonneg_left htr2_bd (by positivity)
        _ = (((5 * Q ^ 2 + 1) / 4 + 1 / 4) * 9 * (2 * Q + 1) ^ 2) * S := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn
  have heq : triArea x i j k - (b / 2) * (1 + tr / 2) =
      (b / 2) * (Real.sqrt (1 + tr + detC) - (1 + tr / 2)) := by
    unfold triArea; rw [hdet_eq]; ring
  rw [heq, abs_mul, abs_of_pos (by linarith [b_pos] : 0 < b / 2)]
  calc (b / 2) * |Real.sqrt (1 + tr + detC) - (1 + tr / 2)|
      ≤ (b / 2) * (max _ _ * S) := mul_le_mul_of_nonneg_left hcore (by linarith [b_pos])
    _ = K * S := by dsimp only [K]; ring

private lemma vol_standard_simplex :
    volume {s : Fin 3 → ℝ | 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧ s 0 + s 1 + s 2 < 1} =
      ENNReal.ofReal (1 / 6 : ℝ) := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ))))
  let T : Set (ℝ × (ℝ × ℝ)) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < 1}
  have hTm : MeasurableSet T := by
    have h0 : Measurable (fun p : ℝ × ℝ × ℝ => p.1) := measurable_fst
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
    have hs1 : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const h0
    have hs2 : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.2.1} := measurableSet_lt measurable_const h1
    have hs3 : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.2.2} := measurableSet_lt measurable_const h2
    have hs4 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 < 1} :=
      measurableSet_lt ((h0.add h1).add h2) measurable_const
    exact hs1.inter (hs2.inter (hs3.inter hs4))
  have hpre : e ⁻¹' T = {s : Fin 3 → ℝ | 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧ s 0 + s 1 + s 2 < 1} := by
    ext s; simp only [mem_preimage, mem_ofPred_eq, T, e]; rfl
  rw [← hpre, hmp.measure_preimage hTm.nullMeasurableSet]
  have h1 : volume T = ∫⁻ a : ℝ, ∫⁻ c : ℝ, ∫⁻ d : ℝ, T.indicator 1 (a, (c, d)) := by
    rw [← lintegral_indicator_one hTm, Measure.volume_eq_prod]
    rw [lintegral_prod (T.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞)) (measurable_const.indicator hTm).aemeasurable]
    congr 1; funext a
    rw [Measure.volume_eq_prod]
    exact lintegral_prod (fun p : ℝ × ℝ => T.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, p))
      ((measurable_const.indicator hTm).comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [h1]
  have hinner : ∀ a : ℝ, (∫⁻ c : ℝ, ∫⁻ d : ℝ, T.indicator 1 (a, (c, d))) =
      (Ioo (0 : ℝ) 1).indicator (fun a => ENNReal.ofReal ((1 - a) ^ 2 / 2)) a := by
    intro a
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ha]
      have hcd : ∀ c : ℝ, (∫⁻ d : ℝ, T.indicator 1 (a, (c, d))) =
          (Ioo (0 : ℝ) (1 - a)).indicator (fun c => ENNReal.ofReal (1 - a - c)) c := by
        intro c
        by_cases hc : c ∈ Ioo (0 : ℝ) (1 - a)
        · rw [Set.indicator_of_mem hc]
          have hset : (fun d : ℝ => T.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, (c, d))) =
              (Ioo (0 : ℝ) (1 - a - c)).indicator 1 := by
            ext d; by_cases hd : d ∈ Ioo (0 : ℝ) (1 - a - c)
            · have hm : (a, (c, d)) ∈ T := ⟨ha.1, hc.1, hd.1, by linarith only [hd.2]⟩
              rw [Set.indicator_of_mem hm, Set.indicator_of_mem hd]; rfl
            · have hm : (a, (c, d)) ∉ T := fun hm' => hd ⟨hm'.2.2.1, by linarith only [hm'.2.2.2]⟩
              rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hd]
          rw [hset, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
        · rw [Set.indicator_of_notMem hc]
          have hset : (fun d : ℝ => T.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, (c, d))) = 0 := by
            ext d; have hm : (a, (c, d)) ∉ T := fun hm' => hc ⟨hm'.2.1, by linarith only [hm'.2.2.1, hm'.2.2.2]⟩
            exact Set.indicator_of_notMem hm _
          rw [hset]; exact lintegral_zero
      simp_rw [hcd]
      rw [lintegral_indicator measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal
          ((Continuous.integrableOn_Ioc (by fun_prop : Continuous fun c : ℝ => 1 - a - c)).mono_set Ioo_subset_Ioc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun c hc => by linarith only [hc.2] :
            ∀ᵐ c ∂volume.restrict (Ioo 0 (1 - a)), 0 ≤ 1 - a - c)]
      congr 1
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith only [ha.2])]
      have hfd := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun c : ℝ => -((1 - a - c) ^ 2 / 2))
        (f' := fun c : ℝ => 1 - a - c)
        (a := 0) (b := 1 - a)
        (fun c _ => (((((hasDerivAt_id c).const_sub (1 - a)).pow 2).div_const 2).neg).congr_deriv
          (by simp only [id_eq]; ring))
        (by exact (by fun_prop : Continuous fun c : ℝ => 1 - a - c).intervalIntegrable _ _)
      rw [hfd]; ring
    · rw [Set.indicator_of_notMem ha]
      have h0 : ∀ c d : ℝ, T.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (a, (c, d)) = 0 := fun c d => by
        have hm : (a, (c, d)) ∉ T := fun hm' => ha ⟨hm'.1, by linarith only [hm'.2.1, hm'.2.2.1, hm'.2.2.2]⟩
        simp [hm]
      simp [h0]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Ioc (by fun_prop : Continuous fun a : ℝ => (1 - a) ^ 2 / 2)).mono_set Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun a _ => by positivity)]
  congr 1
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hfd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun a : ℝ => -((1 - a) ^ 3 / 6))
    (f' := fun a : ℝ => (1 - a) ^ 2 / 2)
    (a := 0) (b := 1)
    (fun a _ => (((((hasDerivAt_id a).const_sub 1).pow 3).div_const 6).neg).congr_deriv
      (by simp only [id_eq]; ring))
    (by exact (by fun_prop : Continuous fun a : ℝ => (1 - a) ^ 2 / 2).intervalIntegrable _ _)
  rw [hfd]; norm_num

private lemma vol_tetrahedron (a c d : X) :
    volume {v : X | ∃ s : Fin 3 → ℝ, 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧ s 0 + s 1 + s 2 < 1 ∧
      v = s 0 • a + s 1 • c + s 2 • d} =
    ENNReal.ofReal (|D a c d| / 6) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun l j => (![a, c, d] j) l
  let L : X →ₗ[ℝ] X := Matrix.toLin' M
  have hS_eq : {v : X | ∃ s : Fin 3 → ℝ, 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧ s 0 + s 1 + s 2 < 1 ∧
      v = s 0 • a + s 1 • c + s 2 • d} =
      L '' {s : Fin 3 → ℝ | 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧ s 0 + s 1 + s 2 < 1} := by
    ext v; constructor
    · rintro ⟨s, h0, h1, h2, hsum, rfl⟩
      refine ⟨s, ⟨h0, h1, h2, hsum⟩, ?_⟩
      ext l; change (M.mulVec s) l = _
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · rintro ⟨s, ⟨h0, h1, h2, hsum⟩, rfl⟩
      refine ⟨s, h0, h1, h2, hsum, ?_⟩
      ext l; change (M.mulVec s) l = _
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [hS_eq, Measure.addHaar_image_linearMap volume L, vol_standard_simplex, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  have hdet : LinearMap.det L = D a c d := by
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp only [M, D, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet]; ring

private lemma vol_sph_cone_eq {R : ℝ} (hR : 0 < R) {A : Set X} (hAm : MeasurableSet A) :
    let dom : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    volume {v : X | ∃ r ∈ Ioo (0 : ℝ) R, ∃ p ∈ dom, cyl p ∈ A ∧ v = r • cyl p} =
      ENNReal.ofReal (4 * Real.pi * R ^ 3 / 3) * s2Prob A := by
  intro dom
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ))))
  let S : Set (Fin 3 → ℝ) := {q | q 0 ∈ Ioo (0 : ℝ) R ∧ (q 1, q 2) ∈ dom ∧ cyl (q 1, q 2) ∈ A}
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
      (((measurableSet_Ioo.prod measurableSet_Ioo).preimage
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))).inter
        (hAm.preimage (cyl_measurable.comp ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)))))
  let F : (Fin 3 → ℝ) → X := fun q => q 0 • cyl (q 1, q 2)
  have hF_eq : F '' S = {v : X | ∃ r ∈ Ioo (0 : ℝ) R, ∃ p ∈ dom, cyl p ∈ A ∧ v = r • cyl p} := by
    ext v; constructor
    · rintro ⟨q, ⟨hr, hp, hA⟩, rfl⟩; exact ⟨q 0, hr, (q 1, q 2), hp, hA, rfl⟩
    · rintro ⟨r, hr, ⟨t, θ⟩, hp, hA, rfl⟩
      refine ⟨![r, t, θ], ⟨hr, hp, hA⟩, rfl⟩
  have hF_inj : InjOn F S := by
    intro q1 h1 q2 h2 heq
    have hs1 : sphere (cyl (q1 1, q1 2)) := cyl_sphere (abs_le.mpr ⟨h1.2.1.1.1.le, h1.2.1.1.2.le⟩)
    have hs2 : sphere (cyl (q2 1, q2 2)) := cyl_sphere (abs_le.mpr ⟨h2.2.1.1.1.le, h2.2.1.1.2.le⟩)
    have hnorm : ∀ q : Fin 3 → ℝ, sphere (cyl (q 1, q 2)) → 0 < q 0 →
        dot (F q) (F q) = q 0 ^ 2 := fun q hs hr => by
      dsimp only [F, sphere, dot] at hs ⊢
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ i : Fin 3, q 0 * cyl (q 1, q 2) i * (q 0 * cyl (q 1, q 2) i) =
          q 0 ^ 2 * ∑ i : Fin 3, cyl (q 1, q 2) i * cyl (q 1, q 2) i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hs, mul_one]
    have hr_eq : q1 0 = q2 0 := by
      have hsq : q1 0 ^ 2 = q2 0 ^ 2 := by
        rw [← hnorm q1 hs1 h1.1.1, heq, hnorm q2 hs2 h2.1.1]
      nlinarith only [hsq, h1.1.1, h2.1.1]
    have hcyl_eq : cyl (q1 1, q1 2) = cyl (q2 1, q2 2) := by
      ext l; have := congrFun heq l; dsimp only [F] at this
      simp only [Pi.smul_apply, smul_eq_mul, hr_eq] at this
      exact mul_left_cancel₀ h2.1.1.ne' this
    have ht_eq : q1 1 = q2 1 := congrFun hcyl_eq 2
    have hρ_pos : 0 < Real.sqrt (1 - q1 1 ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith only [h1.2.1.1.1, h1.2.1.1.2])
    have hc_eq : Real.cos (q1 2) = Real.cos (q2 2) := by
      have h := congrFun hcyl_eq 0; simp only [cyl, ht_eq] at h
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (by nlinarith only [h2.2.1.1.1, h2.2.1.1.2])).ne' h
    have hs_eq : Real.sin (q1 2) = Real.sin (q2 2) := by
      have h := congrFun hcyl_eq 1; simp only [cyl, ht_eq] at h
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (by nlinarith only [h2.2.1.1.1, h2.2.1.1.2])).ne' h
    have hθ_eq : q1 2 = q2 2 := by
      have hexp : Complex.exp ((q1 2 : ℂ) * Complex.I) = Complex.exp ((q2 2 : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc_eq, hs_eq]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him := congrArg Complex.im hk; simp [Complex.mul_im] at him
      have hk0 : k = 0 := by
        by_contra hne
        have h1' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2' : |q1 2 - q2 2| < 2 * Real.pi :=
          abs_lt.mpr ⟨by linarith [h1.2.1.2.1, h2.2.1.2.2], by linarith [h1.2.1.2.2, h2.2.1.2.1]⟩
        have : |q1 2 - q2 2| = |(k : ℝ)| * (2 * Real.pi) := by
          rw [show q1 2 - q2 2 = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
            abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      subst hk0; simp at him; linarith
    ext l; fin_cases l <;> assumption
  let JM : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun q =>
    let s := Real.sqrt (1 - q 1 ^ 2)
    ![![s * Real.cos (q 2), -(q 0 * (q 1 / s) * Real.cos (q 2)), -(q 0 * s * Real.sin (q 2))],
      ![s * Real.sin (q 2), -(q 0 * (q 1 / s) * Real.sin (q 2)),   q 0 * s * Real.cos (q 2)],
      ![q 1, q 0, 0]]
  have hF_fd : ∀ q ∈ S, HasFDerivAt F (Matrix.toLin' (JM q)).toContinuousLinearMap q := by
    intro q hq
    have hpos : 0 < 1 - q 1 ^ 2 := by nlinarith only [hq.2.1.1.1, hq.2.1.1.2]
    have hs_pos : 0 < Real.sqrt (1 - q 1 ^ 2) := Real.sqrt_pos.mpr hpos
    let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    have hrad : HasFDerivAt (fun x : Fin 3 → ℝ => x 0 * Real.sqrt (1 - x 1 ^ 2))
        (Real.sqrt (1 - q 1 ^ 2) • p0 + (-(q 0 * (q 1 / Real.sqrt (1 - q 1 ^ 2)))) • p1) q := by
      have hs : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sqrt (1 - x 1 ^ 2))
          ((-(q 1 / Real.sqrt (1 - q 1 ^ 2))) • p1) q := by
        have hsub : HasFDerivAt (fun x : Fin 3 → ℝ => 1 - x 1 ^ 2) ((-(2 * q 1)) • p1) q :=
          ((hasFDerivAt_const (1 : ℝ) q).sub ((p1.hasFDerivAt (x := q)).pow 2)).congr_fderiv
            (by ext v; simp [p1])
        exact ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt q hsub).congr_fderiv
          (by ext v; simp [p1]; field_simp [hs_pos.ne'])
      exact ((p0.hasFDerivAt (x := q)).mul hs).congr_fderiv (by ext v; simp [p0, p1]; ring)
    have hcos : HasFDerivAt (Real.cos ∘ ⇑p2) ((-Real.sin (q 2)) • p2) q :=
      (Real.hasDerivAt_cos (q 2)).comp_hasFDerivAt q (p2.hasFDerivAt (x := q))
    have hsin : HasFDerivAt (Real.sin ∘ ⇑p2) (Real.cos (q 2) • p2) q :=
      (Real.hasDerivAt_sin (q 2)).comp_hasFDerivAt q (p2.hasFDerivAt (x := q))
    have hpi : HasFDerivAt F
        (ContinuousLinearMap.pi fun l : Fin 3 =>
          (ContinuousLinearMap.proj l).comp (Matrix.toLin' (JM q)).toContinuousLinearMap) q := by
      rw [hasFDerivAt_pi]; intro l; fin_cases l
      · exact ((hrad.mul hcos).congr_fderiv (by
          ext v
          change (q 0 * Real.sqrt (1 - q 1 ^ 2)) * (-Real.sin (q 2) * v 2) +
              Real.cos (q 2) * (Real.sqrt (1 - q 1 ^ 2) * v 0 + -(q 0 * (q 1 / Real.sqrt (1 - q 1 ^ 2))) * v 1) =
            (Matrix.toLin' (JM q) v) 0
          rw [Matrix.toLin'_apply]
          simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => by
            change x 0 * (Real.sqrt (1 - x 1 ^ 2) * Real.cos (x 2)) = (x 0 * Real.sqrt (1 - x 1 ^ 2)) * Real.cos (x 2)
            ring)
      · exact ((hrad.mul hsin).congr_fderiv (by
          ext v
          change (q 0 * Real.sqrt (1 - q 1 ^ 2)) * (Real.cos (q 2) * v 2) +
              Real.sin (q 2) * (Real.sqrt (1 - q 1 ^ 2) * v 0 + -(q 0 * (q 1 / Real.sqrt (1 - q 1 ^ 2))) * v 1) =
            (Matrix.toLin' (JM q) v) 1
          rw [Matrix.toLin'_apply]
          simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          ring)).congr_of_eventuallyEq (Eventually.of_forall fun x => by
            change x 0 * (Real.sqrt (1 - x 1 ^ 2) * Real.sin (x 2)) = (x 0 * Real.sqrt (1 - x 1 ^ 2)) * Real.sin (x 2)
            ring)
      · exact ((p0.hasFDerivAt (x := q)).mul (p1.hasFDerivAt (x := q))).congr_fderiv (by
          ext v
          change q 0 * v 1 + q 1 * v 0 = (Matrix.toLin' (JM q) v) 2
          rw [Matrix.toLin'_apply]
          simp only [JM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          ring)
    exact hpi.congr_fderiv (by ext v l; simp)
  have hdet : ∀ q ∈ S, ENNReal.ofReal |(Matrix.toLin' (JM q)).toContinuousLinearMap.det| =
      ENNReal.ofReal (q 0 ^ 2) := by
    intro q hq
    congr 1
    have hpos : 0 < 1 - q 1 ^ 2 := by nlinarith only [hq.2.1.1.1, hq.2.1.1.2]
    set s := Real.sqrt (1 - q 1 ^ 2)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hs_sq : s ^ 2 = 1 - q 1 ^ 2 := Real.sq_sqrt hpos.le
    have hcs := Real.cos_sq_add_sin_sq (q 2)
    change |LinearMap.det (Matrix.toLin' (JM q))| = q 0 ^ 2
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp only [JM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hval :
        s * Real.cos (q 2) * (-(q 0 * (q 1 / s) * Real.sin (q 2)) * 0 - q 0 * s * Real.cos (q 2) * q 0) -
        -(q 0 * (q 1 / s) * Real.cos (q 2)) * (s * Real.sin (q 2) * 0 - q 0 * s * Real.cos (q 2) * q 1) +
        -(q 0 * s * Real.sin (q 2)) * (s * Real.sin (q 2) * q 0 - -(q 0 * (q 1 / s) * Real.sin (q 2)) * q 1) =
        -(q 0 ^ 2 * (s ^ 2 + q 1 ^ 2) * (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2)) := by
      field_simp [hs_ne]; ring
    have hdet_eq :
        s * Real.cos (q 2) * -(q 0 * (q 1 / s) * Real.sin (q 2)) * 0 -
        s * Real.cos (q 2) * (q 0 * s * Real.cos (q 2)) * q 0 -
        -(q 0 * (q 1 / s) * Real.cos (q 2)) * (s * Real.sin (q 2)) * 0 +
        -(q 0 * (q 1 / s) * Real.cos (q 2)) * (q 0 * s * Real.cos (q 2)) * q 1 +
        -(q 0 * s * Real.sin (q 2)) * (s * Real.sin (q 2)) * q 0 -
        -(q 0 * s * Real.sin (q 2)) * -(q 0 * (q 1 / s) * Real.sin (q 2)) * q 1 =
        -(q 0 ^ 2 * (s ^ 2 + q 1 ^ 2) * (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2)) := by
      linarith only [hval]
    rw [hdet_eq, hs_sq, hcs]; ring_nf; rw [abs_neg, abs_of_nonneg (sq_nonneg (q 0))]
  have hlint := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
    (fun q hq => (hF_fd q hq).hasFDerivWithinAt) hF_inj (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hlint
  rw [← hF_eq, hlint, setLIntegral_congr_fun hSm hdet]
  have hprod_eq : (∫⁻ q in S, ENNReal.ofReal (q 0 ^ 2)) =
      (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ 2)) * volume (dom ∩ cyl ⁻¹' A) := by
    have hPm : MeasurableSet (dom ∩ cyl ⁻¹' A) :=
      (measurableSet_Ioo.prod measurableSet_Ioo).inter (hAm.preimage cyl_measurable)
    let g_p : ℝ × (ℝ × ℝ) → ℝ≥0∞ :=
      (Ioo (0 : ℝ) R ×ˢ (dom ∩ cyl ⁻¹' A)).indicator fun p => ENNReal.ofReal (p.1 ^ 2)
    have hgp_m : Measurable g_p :=
      (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2)).indicator
        (measurableSet_Ioo.prod hPm)
    rw [← lintegral_indicator hSm,
      show (S.indicator fun q : Fin 3 → ℝ => ENNReal.ofReal (q 0 ^ 2)) = fun q => g_p (e q) by
          funext q; dsimp only [g_p]; by_cases hq : q ∈ S
          · have he : e q ∈ Ioo (0 : ℝ) R ×ˢ (dom ∩ cyl ⁻¹' A) := ⟨hq.1, hq.2.1, hq.2.2⟩
            rw [Set.indicator_of_mem hq, Set.indicator_of_mem he]; rfl
          · have he : e q ∉ Ioo (0 : ℝ) R ×ˢ (dom ∩ cyl ⁻¹' A) := fun h => hq ⟨h.1, h.2.1, h.2.2⟩
            rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem he],
      hmp.lintegral_comp_emb e.measurableEmbedding g_p,
      Measure.volume_eq_prod, lintegral_prod g_p hgp_m.aemeasurable]
    have hstep : ∀ t : ℝ, (∫⁻ p : ℝ × ℝ, g_p (t, p)) =
        (Ioo (0 : ℝ) R).indicator (fun t => ENNReal.ofReal (t ^ 2) * volume (dom ∩ cyl ⁻¹' A)) t := fun t => by
      by_cases ht : t ∈ Ioo (0 : ℝ) R
      · rw [Set.indicator_of_mem ht]
        have heq : (fun p : ℝ × ℝ => g_p (t, p)) =
            (dom ∩ cyl ⁻¹' A).indicator (fun _ => ENNReal.ofReal (t ^ 2)) := by
          funext p; dsimp only [g_p]; by_cases hp : p ∈ dom ∩ cyl ⁻¹' A
          · rw [Set.indicator_of_mem hp]
            exact Set.indicator_of_mem (s := Ioo (0 : ℝ) R ×ˢ (dom ∩ cyl ⁻¹' A)) ⟨ht, hp⟩
              (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2))
          · rw [Set.indicator_of_notMem hp]
            exact Set.indicator_of_notMem (s := Ioo (0 : ℝ) R ×ˢ (dom ∩ cyl ⁻¹' A)) (fun h => hp h.2)
              (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2))
        rw [heq, lintegral_indicator hPm, lintegral_const, Measure.restrict_apply_univ]
      · rw [Set.indicator_of_notMem ht]
        have heq : (fun p : ℝ × ℝ => g_p (t, p)) = fun _ => 0 := by
          funext p; dsimp only [g_p]
          exact Set.indicator_of_notMem (s := Ioo (0 : ℝ) R ×ˢ (dom ∩ cyl ⁻¹' A)) (fun h => ht h.1)
            (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2))
        rw [heq, lintegral_zero]
    simp_rw [hstep]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by fun_prop)]
  rw [hprod_eq]
  have hrad_int : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (R ^ 3 / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Ioc (by fun_prop : Continuous fun r : ℝ => r ^ 2)).mono_set Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r _ => sq_nonneg r)]
    congr 1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
    have hfd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => r ^ 3 / 3) (f' := fun r : ℝ => r ^ 2) (a := 0) (b := R)
      (fun r _ => (((hasDerivAt_id r).pow 3).div_const 3).congr_deriv (by simp only [id_eq]; ring))
      ((by fun_prop : Continuous fun r : ℝ => r ^ 2).intervalIntegrable _ _)
    rw [hfd]; ring
  rw [hrad_int]
  have hs2 : volume (dom ∩ cyl ⁻¹' A) = ENNReal.ofReal (4 * Real.pi) * s2Prob A := by
    unfold s2Prob
    rw [smul_apply, smul_eq_mul, Measure.map_apply cyl_measurable hAm,
      Measure.restrict_apply (cyl_measurable hAm), Set.inter_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top, one_mul]
  rw [hs2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ 3 / 3)]
  congr 2; ring

private lemma measurableSet_faceTriSet {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    MeasurableSet (faceTriSet x i j k) := by
  have hm : ∀ u : X, MeasurableSet {w : X | 0 < dot u w} := fun u => by
    have hmeas : Measurable (fun w : X => dot u w) := by
      have : (fun w : X => dot u w) = fun w => u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
        ext w; simp [dot, Fin.sum_univ_three]
      rw [this]; fun_prop
    exact measurableSet_lt measurable_const hmeas
  exact (hm _).inter ((hm _).inter (hm _))

lemma face_area_vs_sph_area {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h2Q : 2 * Q ^ 2 ≤ H n ^ 2)
    (_hQ_nn : 0 ≤ Q) (hn : 0 < n) {i j k : Fin n} (hf : face x i j k) :
    |triArea x i j k - 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal| ≤
      8 * Real.pi * Q ^ 2 * (s2Prob (faceTriSet x i j k)).toReal := by
  have hHp : 0 < H n := H_pos hn
  obtain ⟨z, r, hz, hzi, hzj, hzk, hzl, _, hr_bd, _⟩ := hf.radius_bound hx
  have hr_pos : 0 < r := by
    have hzl' : ∀ l : Fin n, dot z (x l) ≤ dot z (x i) := fun l => by rw [hzi]; exact hzl l
    have hl := hx.support hz hzl'
    have hch : chord z (x i) < 1 := by
      have : H n * chord z (x i) < H n * 1 := by linarith only [hl, hQ]
      exact lt_of_mul_lt_mul_left this hHp.le
    have hsq := chord_sq_sphere hz (hx.1.1 i)
    have : 1 / 2 < dot z (x i) := by nlinarith only [hch, chord_nonneg z (x i), hsq]
    linarith only [this, hzi]
  have hr_le1 : r ≤ 1 := by
    have h1 : ‖toE3 z‖ = 1 := by have := norm_sq_toE3 z; rw [hz] at this; nlinarith only [this, norm_nonneg (toE3 z)]
    have h2 : ‖toE3 (x i)‖ = 1 := by have := norm_sq_toE3 (x i); rw [hx.1.1 i] at this; nlinarith only [this, norm_nonneg (toE3 (x i))]
    have h := abs_real_inner_le_norm (toE3 z) (toE3 (x i))
    rw [inner_toE3, h1, h2, mul_one] at h; linarith only [(abs_le.mp h).2, hzi]
  have hr_lo : 1 - Q ^ 2 / H n ^ 2 ≤ r := by
    have h1 : 1 - r ^ 2 ≤ Q ^ 2 / H n ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hHp)]; linarith only [hr_bd]
    have h2 : Q ^ 2 / H n ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hHp)]; linarith only [h2Q]
    nlinarith only [h1, h2, hr_pos, hr_le1]
  have hD_eq : |D (x i) (x j) (x k)| =
      r * Real.sqrt (((x j - x i) ⨯₃ (x k - x i)) ⬝ᵥ ((x j - x i) ⨯₃ (x k - x i))) := by
    set c := (x j - x i) ⨯₃ (x k - x i)
    have hc_dot_ij : c ⬝ᵥ (x j - x i) = 0 := by simp [c, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    have hc_dot_ik : c ⬝ᵥ (x k - x i) = 0 := by simp [c, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    have hc_dot_xi : c ⬝ᵥ x i = D (x i) (x j) (x k) := by
      simp [c, D, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    have hpar : c = (c ⬝ᵥ z) • z := by
      have hcross_z : c ⨯₃ z = 0 := by
        have hbac : ∀ u w t : X, (u ⨯₃ w) ⨯₃ t = (u ⬝ᵥ t) • w - (w ⬝ᵥ t) • u := fun u w t => by
          ext l; fin_cases l <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
        have h1 : (x j - x i) ⬝ᵥ z = 0 := by
          rw [sub_dotProduct, dotProduct_comm (x j), dotProduct_comm (x i)]
          change dot z (x j) - dot z (x i) = 0; linarith only [hzi, hzj]
        have h2 : (x k - x i) ⬝ᵥ z = 0 := by
          rw [sub_dotProduct, dotProduct_comm (x k), dotProduct_comm (x i)]
          change dot z (x k) - dot z (x i) = 0; linarith only [hzi, hzk]
        change ((x j - x i) ⨯₃ (x k - x i)) ⨯₃ z = 0
        rw [hbac, h1, h2]; simp
      have hlag : (c ⨯₃ z) ⬝ᵥ (c ⨯₃ z) = (c ⬝ᵥ c) * (z ⬝ᵥ z) - (c ⬝ᵥ z) ^ 2 := by
        rw [cross_dot_cross c z c z, dotProduct_comm z c]; ring
      rw [hcross_z, zero_dotProduct, show z ⬝ᵥ z = 1 from hz, mul_one] at hlag
      set v := c - (c ⬝ᵥ z) • z
      have hv_sq : v ⬝ᵥ v = 0 := by
        simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, show z ⬝ᵥ z = 1 from hz, dotProduct_comm z c]
        linarith only [hlag]
      have hsum0 : ∑ l : Fin 3, (v l) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hv_sq
      ext l
      have hl := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg (v m)).mp hsum0 l (Finset.mem_univ l)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)
    rw [hpar, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show z ⬝ᵥ z = 1 from hz, mul_one, ← sq, Real.sqrt_sq_eq_abs, ← hc_dot_xi, hpar,
      smul_dotProduct, smul_eq_mul, show z ⬝ᵥ x i = r from hzi, abs_mul, abs_of_pos hr_pos]
    rw [show ((c ⬝ᵥ z) • z) ⬝ᵥ z = c ⬝ᵥ z by rw [smul_dotProduct, smul_eq_mul, show z ⬝ᵥ z = 1 from hz, mul_one],
      mul_comm]
  have hD_ne : D (x i) (x j) (x k) ≠ 0 := hf.det_ne hx hQ
  have hns1 := faceNormal_spec hx hQ hf.cycle
  have hns2 := faceNormal_spec hx hQ hf.cycle.cycle
  have hns3 := faceNormal_spec hx hQ hf
  -- Cramer expansion of any v : X in the basis (x i, x j, x k)
  have hcramer : ∀ v : X,
      let s0 := D v (x j) (x k) / D (x i) (x j) (x k)
      let s1 := D (x i) v (x k) / D (x i) (x j) (x k)
      let s2 := D (x i) (x j) v / D (x i) (x j) (x k)
      v = s0 • x i + s1 • x j + s2 • x k ∧
      (0 < s0 ↔ 0 < dot (faceNormal x j k i) v) ∧
      (0 < s1 ↔ 0 < dot (faceNormal x k i j) v) ∧
      (0 < s2 ↔ 0 < dot (faceNormal x i j k) v) := by
    intro v s0 s1 s2
    have hlin : v = s0 • x i + s1 • x j + s2 • x k := by
      ext l; dsimp only [s0, s1, s2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hD_ne]
      fin_cases l <;> simp [D, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring
    have hdot_iff : ∀ (u : X) (a c d : X) (sa : ℝ),
        dot u c = 0 → dot u d = 0 → 0 < dot u a →
        (v = sa • a + ((dot u c) * 0 + 0) • c → True) →
        ∀ (sb sc : ℝ), v = sa • a + sb • c + sc • d → (0 < sa ↔ 0 < dot u v) := by
      intro u a c d sa hc hd ha _ sb sc hv
      have : dot u v = sa * dot u a := by
        rw [hv]; simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc hd ⊢
        linear_combination sb * hc + sc * hd
      rw [this]; exact ⟨fun hs => mul_pos hs ha, fun h => pos_of_mul_pos_left h ha.le⟩
    refine ⟨hlin,
      hdot_iff (faceNormal x j k i) (x i) (x j) (x k) s0 hns1.2.1 hns1.2.2.1 hns1.2.2.2 (fun _ => trivial) s1 s2 hlin,
      hdot_iff (faceNormal x k i j) (x j) (x k) (x i) s1 hns2.2.1 hns2.2.2.1 hns2.2.2.2 (fun _ => trivial) s2 s0
        (by rw [hlin]; abel),
      hdot_iff (faceNormal x i j k) (x k) (x i) (x j) s2 hns3.2.1 hns3.2.2.1 hns3.2.2.2 (fun _ => trivial) s0 s1
        (by rw [hlin]; abel)⟩
  let dom : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let tet : Set X := {v : X | ∃ s : Fin 3 → ℝ, 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2 ∧ s 0 + s 1 + s 2 < 1 ∧
    v = s 0 • x i + s 1 • x j + s 2 • x k}
  let cone : ℝ → Set X := fun R =>
    {v : X | ∃ t ∈ Ioo (0 : ℝ) R, ∃ p ∈ dom, cyl p ∈ faceTriSet x i j k ∧ v = t • cyl p}
  have hsub_lo : cone r ⊆ tet := by
    rintro v ⟨t, ht, p, hp, htri, rfl⟩
    have hw_sph : sphere (cyl p) := cyl_sphere (abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩)
    obtain ⟨hlin, h0, h1, h2⟩ := hcramer (t • cyl p)
    have hdot_pos : ∀ u : X, 0 < dot u (cyl p) → 0 < dot u (t • cyl p) := fun u hu => by
      have : dot u (t • cyl p) = t * dot u (cyl p) := by
        simp [dot, Fin.sum_univ_three]; ring
      rw [this]; exact mul_pos ht.1 hu
    refine ⟨![D (t • cyl p) (x j) (x k) / D (x i) (x j) (x k),
        D (x i) (t • cyl p) (x k) / D (x i) (x j) (x k),
        D (x i) (x j) (t • cyl p) / D (x i) (x j) (x k)],
      h0.mpr (hdot_pos _ htri.1), h1.mpr (hdot_pos _ htri.2.1), h2.mpr (hdot_pos _ htri.2.2), ?_, hlin⟩
    have hdz : dot z (t • cyl p) = (D (t • cyl p) (x j) (x k) / D (x i) (x j) (x k) +
        D (x i) (t • cyl p) (x k) / D (x i) (x j) (x k) +
        D (x i) (x j) (t • cyl p) / D (x i) (x j) (x k)) * r := by
      conv_lhs => rw [hlin]
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzi hzj hzk ⊢
      linear_combination
        (D (t • cyl p) (x j) (x k) / D (x i) (x j) (x k)) * hzi +
        (D (x i) (t • cyl p) (x k) / D (x i) (x j) (x k)) * hzj +
        (D (x i) (x j) (t • cyl p) / D (x i) (x j) (x k)) * hzk
    have hdz_le : dot z (t • cyl p) ≤ t := by
      have : dot z (t • cyl p) = t * dot z (cyl p) := by simp [dot, Fin.sum_univ_three]; ring
      rw [this]
      have hna : ‖toE3 z‖ = 1 := by have := norm_sq_toE3 z; rw [hz] at this; nlinarith only [this, norm_nonneg (toE3 z)]
      have hnb : ‖toE3 (cyl p)‖ = 1 := by have := norm_sq_toE3 (cyl p); rw [hw_sph] at this; nlinarith only [this, norm_nonneg (toE3 (cyl p))]
      have hcs := abs_real_inner_le_norm (toE3 z) (toE3 (cyl p))
      rw [inner_toE3, hna, hnb, mul_one] at hcs
      nlinarith only [(abs_le.mp hcs).2, ht.1]
    have : (D (t • cyl p) (x j) (x k) / D (x i) (x j) (x k) +
        D (x i) (t • cyl p) (x k) / D (x i) (x j) (x k) +
        D (x i) (x j) (t • cyl p) / D (x i) (x j) (x k)) * r < 1 * r := by
      linarith only [hdz, hdz_le, ht.2]
    exact lt_of_mul_lt_mul_right this hr_pos.le
  have hsub_hi : tet ⊆ cone 1 ∪ {v : X | v 1 = 0} := by
    rintro v ⟨s, hs0, hs1, hs2, hsum, rfl⟩
    set v := s 0 • x i + s 1 • x j + s 2 • x k
    have hv_norm_pos : 0 < ‖toE3 v‖ := by
      have hdz : dot z v = (s 0 + s 1 + s 2) * r := by
        simp only [v, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzi hzj hzk ⊢
        linear_combination s 0 * hzi + s 1 * hzj + s 2 * hzk
      have hpos : 0 < dot z v := by rw [hdz]; exact mul_pos (by linarith only [hs0, hs1, hs2]) hr_pos
      have hna : ‖toE3 z‖ = 1 := by have := norm_sq_toE3 z; rw [hz] at this; nlinarith only [this, norm_nonneg (toE3 z)]
      have hcs := abs_real_inner_le_norm (toE3 z) (toE3 v)
      rw [inner_toE3, hna, one_mul] at hcs
      linarith only [hpos, (abs_le.mp hcs).2]
    have hv_norm_lt : ‖toE3 v‖ < 1 := by
      have hnu : ∀ l : Fin n, ‖toE3 (x l)‖ = 1 := fun l => by
        have := norm_sq_toE3 (x l); rw [hx.1.1 l] at this; nlinarith only [this, norm_nonneg (toE3 (x l))]
      have hv_eq : toE3 v = s 0 • toE3 (x i) + s 1 • toE3 (x j) + s 2 • toE3 (x k) := rfl
      rw [hv_eq]
      calc ‖s 0 • toE3 (x i) + s 1 • toE3 (x j) + s 2 • toE3 (x k)‖
          ≤ ‖s 0 • toE3 (x i) + s 1 • toE3 (x j)‖ + ‖s 2 • toE3 (x k)‖ := norm_add_le _ _
        _ ≤ ‖s 0 • toE3 (x i)‖ + ‖s 1 • toE3 (x j)‖ + ‖s 2 • toE3 (x k)‖ := by
            linarith only [norm_add_le (s 0 • toE3 (x i)) (s 1 • toE3 (x j))]
        _ = s 0 + s 1 + s 2 := by
            simp only [norm_smul, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hs1.le,
              Real.norm_of_nonneg hs2.le, hnu, mul_one]
        _ < 1 := hsum
    by_cases hv1 : v 1 = 0
    · exact Or.inr hv1
    · left
      set t := ‖toE3 v‖
      set w := t⁻¹ • v
      have hw_sph : sphere w := by
        unfold sphere; rw [← norm_sq_toE3, show toE3 w = t⁻¹ • toE3 v from rfl, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le), inv_mul_cancel₀ hv_norm_pos.ne', one_pow]
      have hw1_ne : w 1 ≠ 0 := mul_ne_zero (inv_ne_zero hv_norm_pos.ne') hv1
      have hw2_lt : |w 2| < 1 := by
        have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three, sq] using hw_sph
        have : 0 < w 1 ^ 2 := sq_pos_of_ne_zero hw1_ne
        exact abs_lt.mpr ⟨by nlinarith only [hsq, this, sq_nonneg (w 0)], by nlinarith only [hsq, this, sq_nonneg (w 0)]⟩
      set θ := Complex.arg ⟨w 0, w 1⟩
      have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi :=
        ⟨Complex.neg_pi_lt_arg _,
          lt_of_le_of_ne (Complex.arg_le_pi _) (fun he => hw1_ne (Complex.arg_eq_pi_iff.mp he).2)⟩
      have hcyl : cyl (w 2, θ) = w := by
        have hr_eq : ‖(⟨w 0, w 1⟩ : ℂ)‖ = Real.sqrt (1 - w 2 ^ 2) := by
          have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by simpa [sphere, dot, Fin.sum_univ_three, sq] using hw_sph
          rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; linarith only [hsq]
        have hr_pos' : 0 < ‖(⟨w 0, w 1⟩ : ℂ)‖ :=
          norm_pos_iff.mpr fun h0 => hw1_ne (congrArg Complex.im h0)
        ext l; fin_cases l
        · change Real.sqrt (1 - w 2 ^ 2) * Real.cos θ = w 0
          rw [← hr_eq, Complex.cos_arg (norm_pos_iff.mp hr_pos'), mul_div_cancel₀ _ hr_pos'.ne']
        · change Real.sqrt (1 - w 2 ^ 2) * Real.sin θ = w 1
          rw [← hr_eq, Complex.sin_arg, mul_div_cancel₀ _ hr_pos'.ne']
        · rfl
      have hw_tri : w ∈ faceTriSet x i j k := by
        have hd : ∀ (u : X) (a c d : X) (sa sb sc : ℝ),
            dot u c = 0 → dot u d = 0 → 0 < dot u a → 0 < sa →
            v = sa • a + sb • c + sc • d → 0 < dot u w := fun u a c d sa sb sc hc hd ha hsa hv => by
          have : dot u w = t⁻¹ * (sa * dot u a) := by
            rw [show w = t⁻¹ • v from rfl, hv]
            simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc hd ⊢
            linear_combination t⁻¹ * sb * hc + t⁻¹ * sc * hd
          rw [this]; exact mul_pos (inv_pos.mpr hv_norm_pos) (mul_pos hsa ha)
        exact ⟨hd _ _ _ _ (s 0) (s 1) (s 2) hns1.2.1 hns1.2.2.1 hns1.2.2.2 hs0 rfl,
               hd _ _ _ _ (s 1) (s 2) (s 0) hns2.2.1 hns2.2.2.1 hns2.2.2.2 hs1 (by dsimp [v]; abel),
               hd _ _ _ _ (s 2) (s 0) (s 1) hns3.2.1 hns3.2.2.1 hns3.2.2.2 hs2 (by dsimp [v]; abel)⟩
      exact ⟨t, ⟨hv_norm_pos, hv_norm_lt⟩, (w 2, θ), ⟨abs_lt.mp hw2_lt, hθ_mem⟩,
        hcyl.symm ▸ hw_tri, by
          rw [hcyl]; dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_norm_pos.ne', one_smul]⟩
  have hplane_zero : volume {v : X | v 1 = 0} = 0 := by
    let S : Submodule ℝ X := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)
    have hS_ne : S ≠ ⊤ := fun htop => by
      have : (![0, 1, 0] : X) ∈ S := htop ▸ Submodule.mem_top
      change (![0, 1, 0] : X) 1 = 0 at this; norm_num at this
    exact Measure.addHaar_submodule volume S hS_ne
  have hvol_lo : ENNReal.ofReal (4 * Real.pi * r ^ 3 / 3) * s2Prob (faceTriSet x i j k) ≤
      ENNReal.ofReal (|D (x i) (x j) (x k)| / 6) := by
    rw [← vol_sph_cone_eq hr_pos (measurableSet_faceTriSet x i j k), ← vol_tetrahedron (x i) (x j) (x k)]
    exact measure_mono hsub_lo
  have hvol_hi : ENNReal.ofReal (|D (x i) (x j) (x k)| / 6) ≤
      ENNReal.ofReal (4 * Real.pi / 3) * s2Prob (faceTriSet x i j k) := by
    have h1 := vol_sph_cone_eq (R := 1) one_pos (measurableSet_faceTriSet x i j k)
    simp only [one_pow, mul_one] at h1
    rw [← vol_tetrahedron (x i) (x j) (x k), ← h1]
    exact (measure_mono hsub_hi).trans ((measure_union_le _ _).trans (by rw [hplane_zero, add_zero]))
  have hs2_fin : s2Prob (faceTriSet x i j k) ≠ ⊤ := by
    have := isProbabilityMeasure_s2Prob; exact measure_ne_top _ _
  have hlo_r : 4 * Real.pi * r ^ 3 / 3 * (s2Prob (faceTriSet x i j k)).toReal ≤
      |D (x i) (x j) (x k)| / 6 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_lo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  have hhi_r : |D (x i) (x j) (x k)| / 6 ≤
      4 * Real.pi / 3 * (s2Prob (faceTriSet x i j k)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs2_fin) hvol_hi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  set Asph := 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal
  set Atri := triArea x i j k
  have hD_tri : H n ^ 2 / 2 * |D (x i) (x j) (x k)| = r * Atri := by
    rw [hD_eq, show Atri = (H n ^ 2 / 2) * Real.sqrt _ from triArea_eq_cross x i j k]; ring
  have hsand_lo : r ^ 3 * Asph ≤ r * Atri := by
    have := mul_le_mul_of_nonneg_left hlo_r (by positivity : 0 ≤ 3 * H n ^ 2)
    linarith only [this, hD_tri]
  have hsand_hi : r * Atri ≤ Asph := by
    have := mul_le_mul_of_nonneg_left hhi_r (by positivity : 0 ≤ 3 * H n ^ 2)
    linarith only [this, hD_tri]
  have hr2_Asph : r ^ 2 * Asph ≤ Atri := by
    have : r * (r ^ 2 * Asph) ≤ r * Atri := by linarith only [hsand_lo]
    exact le_of_mul_le_mul_left this hr_pos
  have hAtri_le : Atri ≤ Asph / r := (le_div_iff₀ hr_pos).mpr (by linarith only [hsand_hi])
  have hAsph_nn : 0 ≤ Asph := by positivity
  have heps_le : Q ^ 2 / H n ^ 2 ≤ 1 / 2 := (div_le_iff₀ (sq_pos_of_pos hHp)).mpr (by linarith only [h2Q])
  have hdiff_lo : -(2 * Q ^ 2 / H n ^ 2 * Asph) ≤ Atri - Asph := by
    have hr2_ge : 1 - 2 * Q ^ 2 / H n ^ 2 ≤ r ^ 2 := by
      have h1 : 1 - r ^ 2 ≤ Q ^ 2 / H n ^ 2 := (le_div_iff₀ (sq_pos_of_pos hHp)).mpr (by linarith only [hr_bd])
      have hd_pos : 0 ≤ Q ^ 2 / H n ^ 2 := by positivity
      rw [show 2 * Q ^ 2 / H n ^ 2 = 2 * (Q ^ 2 / H n ^ 2) by ring]
      linarith only [h1, hd_pos]
    nlinarith only [hr2_Asph, hr2_ge, hAsph_nn]
  have hdiff_hi : Atri - Asph ≤ 2 * Q ^ 2 / H n ^ 2 * Asph := by
    have hinv : 1 / r ≤ 1 + 2 * Q ^ 2 / H n ^ 2 := by
      rw [div_le_iff₀ hr_pos, show 2 * Q ^ 2 / H n ^ 2 = 2 * (Q ^ 2 / H n ^ 2) by ring]
      have hd_pos : 0 ≤ Q ^ 2 / H n ^ 2 := by positivity
      have h_eq : (1 + 2 * (Q ^ 2 / H n ^ 2)) * (1 - Q ^ 2 / H n ^ 2) =
          1 + (Q ^ 2 / H n ^ 2) * (1 - 2 * (Q ^ 2 / H n ^ 2)) := by ring
      have hprod_ge : 1 ≤ (1 + 2 * (Q ^ 2 / H n ^ 2)) * (1 - Q ^ 2 / H n ^ 2) := by
        rw [h_eq]; exact le_add_of_nonneg_right (mul_nonneg hd_pos (by linarith only [heps_le]))
      have hm : (1 + 2 * (Q ^ 2 / H n ^ 2)) * (1 - Q ^ 2 / H n ^ 2) ≤ (1 + 2 * (Q ^ 2 / H n ^ 2)) * r :=
        mul_le_mul_of_nonneg_left hr_lo (by linarith only [hd_pos])
      linarith only [hprod_ge, hm]
    have : Asph / r ≤ (1 + 2 * Q ^ 2 / H n ^ 2) * Asph := by
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by rwa [one_div] at hinv) hAsph_nn
    linarith only [hAtri_le, this]
  have hbound_eq : 2 * Q ^ 2 / H n ^ 2 * Asph = 8 * Real.pi * Q ^ 2 * (s2Prob (faceTriSet x i j k)).toReal := by
    dsimp only [Asph]; field_simp [hHp.ne']; ring
  rw [hbound_eq] at hdiff_lo hdiff_hi
  exact abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩

/-- LB13: Signed sum of metric-distortion traces over all ordered Delaunay faces is `O_{q,Q}(1 + S_r)`. -/
lemma lb13_trace_sum_bound {q Q : ℝ} (hq : 0 < q) (hQ1 : 1 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 3 ≤ n → 2 * Q < H n →
      ∀ x : Fin n → X, net q Q n x → noFour x →
        |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if face x i j k then triTrace x i j k else 0| ≤
          C * (1 + ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0) := by
  set c_lo := Real.sqrt (q ^ 6 / (3 * Q ^ 2))
  set K := (b / 2) * max ((6 * (2 * Q + 1) ^ 2 + (9 / 4) * (2 * Q + 1) ^ 2) / c_lo)
      (((5 * Q ^ 2 + 1) / 4 + 1 / 4) * 9 * (2 * Q + 1) ^ 2)
  have hK_nn : 0 ≤ K := by
    dsimp only [K]; exact mul_nonneg (by linarith [b_pos]) (le_trans (by positivity) (le_max_right _ _))
  refine ⟨max ((48 * Real.pi * Q ^ 2 + 12 * b) * (4 / b)) (6 * K * (4 / b)) + 1, by positivity, ?_⟩
  intro n hn h2QH x hx h4
  have hQ : Q < H n := by linarith
  have h2Q : 2 * Q ^ 2 ≤ H n ^ 2 := by nlinarith
  obtain ⟨hsum_s2, _, hFord, _⟩ := delaunay_face_summary hx hn hQ h4
  have h1 : |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then (triArea x i j k - 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal) else 0| ≤
      48 * Real.pi * Q ^ 2 := by
    calc _ ≤ ∑ i, ∑ j, ∑ k, |if face x i j k then (triArea x i j k - 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal) else 0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i, ∑ j, ∑ k, if face x i j k then 8 * Real.pi * Q ^ 2 * (s2Prob (faceTriSet x i j k)).toReal else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            split_ifs with hf
            · exact face_area_vs_sph_area hx hQ h2Q (by linarith) (by omega) hf
            · simp
      _ = 8 * Real.pi * Q ^ 2 * ∑ i, ∑ j, ∑ k, if face x i j k then (s2Prob (faceTriSet x i j k)).toReal else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ = 48 * Real.pi * Q ^ 2 := by rw [hsum_s2]; ring
  have hsum_sph : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal else 0) = 6 * b * (n : ℝ) := by
    have : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if face x i j k then 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal else 0) =
        4 * Real.pi * H n ^ 2 * ∑ i, ∑ j, ∑ k, if face x i j k then (s2Prob (faceTriSet x i j k)).toReal else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [this, hsum_s2, four_pi_H_sq n]; ring
  have hsum_half : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then (b / 2) else 0) = 6 * b * (n : ℝ) - 12 * b := by
    have : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (b / 2) else 0) =
        (b / 2) * ∑ i, ∑ j, ∑ k, if face x i j k then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [this, hFord]; ring
  have h2 : |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if face x i j k then (triArea x i j k - (b / 2) * (1 + triTrace x i j k / 2)) else 0| ≤
      6 * K * (∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0) := by
    calc _ ≤ ∑ i, ∑ j, ∑ k, |if face x i j k then (triArea x i j k - (b / 2) * (1 + triTrace x i j k / 2)) else 0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i, ∑ j, ∑ k, if face x i j k then K * faceStrain x i j k else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            split_ifs with hf
            · exact triArea_approx hx hq hQ1 hQ h4 hf
            · simp
      _ = K * ∑ i, ∑ j, ∑ k, if face x i j k then faceStrain x i j k else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ = 6 * K * ∑ i, ∑ j, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0 := by
          have hfs := net.face_sum hx hQ h4 (fun a c => (edgeLen x a c - 1) ^ 2)
          have hstr : ∀ i j k : Fin n, faceStrain x i j k =
              (edgeLen x i j - 1) ^ 2 + (edgeLen x j k - 1) ^ 2 + (edgeLen x k i - 1) ^ 2 := fun _ _ _ => rfl
          simp_rw [← hstr] at hfs; rw [hfs]; ring
  set S_tr := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then triTrace x i j k else 0
  set S_r := ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0
  have hcomb : (b / 4) * S_tr =
      (∑ i, ∑ j, ∑ k, if face x i j k then (triArea x i j k - 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal) else 0) -
      (∑ i, ∑ j, ∑ k, if face x i j k then (triArea x i j k - (b / 2) * (1 + triTrace x i j k / 2)) else 0) +
      12 * b := by
    have hsplit : ∀ f g : Fin n → Fin n → Fin n → ℝ,
        (∑ i, ∑ j, ∑ k, if face x i j k then (f i j k - g i j k) else 0) =
        (∑ i, ∑ j, ∑ k, if face x i j k then f i j k else 0) -
        (∑ i, ∑ j, ∑ k, if face x i j k then g i j k else 0) := fun f g => by
      simp_rw [show ∀ i j k, (if face x i j k then f i j k - g i j k else 0) =
        (if face x i j k then f i j k else 0) - (if face x i j k then g i j k else 0) from fun i j k => by split_ifs <;> ring]
      simp [Finset.sum_sub_distrib]
    have hsp2 : (∑ i, ∑ j, ∑ k, if face x i j k then (b / 2) * (1 + triTrace x i j k / 2) else 0) =
        (∑ i, ∑ j, ∑ k, if face x i j k then (b / 2) else 0) + (b / 4) * S_tr := by
      simp_rw [show ∀ i j k, (if face x i j k then (b / 2) * (1 + triTrace x i j k / 2) else 0) =
        (if face x i j k then (b / 2) else 0) + (b / 4) * (if face x i j k then triTrace x i j k else 0) from
          fun i j k => by split_ifs <;> ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [hsplit, hsplit, hsum_sph, hsp2, hsum_half]; ring
  have hS_tr_bd : |S_tr| ≤ (4 / b) * (48 * Real.pi * Q ^ 2 + 12 * b + 6 * K * S_r) := by
    have hb4 : 0 < b / 4 := by linarith [b_pos]
    have habs : |(b / 4) * S_tr| ≤ 48 * Real.pi * Q ^ 2 + 12 * b + 6 * K * S_r := by
      rw [hcomb]
      have ha1 := abs_add_le
        ((∑ i, ∑ j, ∑ k, if face x i j k then (triArea x i j k - 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal) else 0) -
         (∑ i, ∑ j, ∑ k, if face x i j k then (triArea x i j k - (b / 2) * (1 + triTrace x i j k / 2)) else 0))
        (12 * b)
      have ha2 := abs_sub
        (∑ i, ∑ j, ∑ k, if face x i j k then (triArea x i j k - 4 * Real.pi * H n ^ 2 * (s2Prob (faceTriSet x i j k)).toReal) else 0)
        (∑ i, ∑ j, ∑ k, if face x i j k then (triArea x i j k - (b / 2) * (1 + triTrace x i j k / 2)) else 0)
      rw [abs_of_pos (by linarith [b_pos] : 0 < 12 * b)] at ha1
      linarith only [ha1, ha2, h1, h2]
    rw [abs_mul, abs_of_pos hb4] at habs
    have := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 4 / b)
    field_simp [b_pos.ne'] at this ⊢; linarith only [this]
  have hS_r_nn : 0 ≤ S_r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc |S_tr| ≤ (48 * Real.pi * Q ^ 2 + 12 * b) * (4 / b) * 1 + 6 * K * (4 / b) * S_r := by linarith only [hS_tr_bd]
    _ ≤ (max ((48 * Real.pi * Q ^ 2 + 12 * b) * (4 / b)) (6 * K * (4 / b)) + 1) * (1 + S_r) := by
        nlinarith only [le_max_left ((48 * Real.pi * Q ^ 2 + 12 * b) * (4 / b)) (6 * K * (4 / b)),
          le_max_right ((48 * Real.pi * Q ^ 2 + 12 * b) * (4 / b)) (6 * K * (4 / b)), hS_r_nn]

/-- Directed count of bad edges is at most `10000 * S_r`. -/
lemma badEdge_card_le {n : ℕ} (x : Fin n → X) :
    (∑ i : Fin n, ∑ j : Fin n, if badEdge x i j then (1 : ℝ) else 0) ≤
      10000 * ∑ i : Fin n, ∑ j : Fin n, if edge x i j then (edgeLen x i j - 1) ^ 2 else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hbad : badEdge x i j
  · rw [ite_eq_left hbad, ite_eq_left hbad.1]
    have hgt : (1 / 100 : ℝ) < |edgeLen x i j - 1| := hbad.2
    have hsq : (1 / 10000 : ℝ) ≤ (edgeLen x i j - 1) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hgt, abs_nonneg (edgeLen x i j - 1)]
    linarith only [hsq]
  · rw [ite_eq_right hbad]; split_ifs <;> positivity

/-- Every vertex incident only to good edges (in a face-good star) has spherical face angle in `(2π/7, 2π/5)`. -/
lemma faceAngle_bounds_of_good {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (hH : 10 ≤ H n) {i j k : Fin n} (hf : face x i j k)
    (h12 : |edgeLen x i j - 1| ≤ 1 / 100)
    (h13 : |edgeLen x i k - 1| ≤ 1 / 100)
    (h23 : |edgeLen x j k - 1| ≤ 1 / 100) :
    2 * Real.pi / 7 < faceAngle x i j k ∧ faceAngle x i j k < 2 * Real.pi / 5 := by
  have hHp : 0 < H n := by linarith
  have hns_k := faceNormal_spec hx hQ hf.cycle.cycle
  have hns_i := faceNormal_spec hx hQ hf
  have hcos_eq : Real.cos (faceAngle x i j k) =
      -dot (faceNormal x k i j) (faceNormal x i j k) := by
    unfold faceAngle
    rw [Real.cos_pi_sub, Real.cos_arccos]
    · have h1 := norm_sq_toE3 (faceNormal x k i j); rw [hns_k.1] at h1
      have h2 := norm_sq_toE3 (faceNormal x i j k); rw [hns_i.1] at h2
      have hn1 : ‖toE3 (faceNormal x k i j)‖ = 1 := by nlinarith only [h1, norm_nonneg (toE3 (faceNormal x k i j))]
      have hn2 : ‖toE3 (faceNormal x i j k)‖ = 1 := by nlinarith only [h2, norm_nonneg (toE3 (faceNormal x i j k))]
      have hcs := abs_real_inner_le_norm (toE3 (faceNormal x k i j)) (toE3 (faceNormal x i j k))
      rw [inner_toE3, hn1, hn2, mul_one] at hcs
      exact (abs_le.mp hcs).1
    · have h1 := norm_sq_toE3 (faceNormal x k i j); rw [hns_k.1] at h1
      have h2 := norm_sq_toE3 (faceNormal x i j k); rw [hns_i.1] at h2
      have hn1 : ‖toE3 (faceNormal x k i j)‖ = 1 := by nlinarith only [h1, norm_nonneg (toE3 (faceNormal x k i j))]
      have hn2 : ‖toE3 (faceNormal x i j k)‖ = 1 := by nlinarith only [h2, norm_nonneg (toE3 (faceNormal x i j k))]
      have hcs := abs_real_inner_le_norm (toE3 (faceNormal x k i j)) (toE3 (faceNormal x i j k))
      rw [inner_toE3, hn1, hn2, mul_one] at hcs
      exact (abs_le.mp hcs).2
  -- Relate -dot (n_k) (n_i) to dot tj tk where tj, tk are tangent vectors at x i!
  let tj := x j - (dot (x i) (x j)) • x i
  let tk := x k - (dot (x i) (x k)) • x i
  have hdot_ij : dot (x i) (x j) = 1 - edgeLen x i j ^ 2 / (2 * H n ^ 2) := by
    have := chord_sq_sphere (hx.1.1 i) (hx.1.1 j)
    unfold edgeLen; rw [mul_pow, this]; field_simp [hHp.ne']; ring
  have hdot_ik : dot (x i) (x k) = 1 - edgeLen x i k ^ 2 / (2 * H n ^ 2) := by
    have := chord_sq_sphere (hx.1.1 i) (hx.1.1 k)
    unfold edgeLen; rw [mul_pow, this]; field_simp [hHp.ne']; ring
  have hdot_jk : dot (x j) (x k) = 1 - edgeLen x j k ^ 2 / (2 * H n ^ 2) := by
    have := chord_sq_sphere (hx.1.1 j) (hx.1.1 k)
    unfold edgeLen; rw [mul_pow, this]; field_simp [hHp.ne']; ring
  have htj_sq : H n ^ 2 * (tj ⬝ᵥ tj) = edgeLen x i j ^ 2 * (1 - edgeLen x i j ^ 2 / (4 * H n ^ 2)) := by
    have hs : tj ⬝ᵥ tj = 1 - dot (x i) (x j) ^ 2 := by
      have hi1 : x i ⬝ᵥ x i = 1 := hx.1.1 i
      have hj1 : x j ⬝ᵥ x j = 1 := hx.1.1 j
      simp only [tj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hi1, hj1, dotProduct_comm (x j) (x i)]
      change 1 - dot (x i) (x j) * dot (x i) (x j) - dot (x i) (x j) * (dot (x i) (x j) - dot (x i) (x j) * 1) = _
      ring
    rw [hs, hdot_ij]; field_simp [hHp.ne']; ring
  have htk_sq : H n ^ 2 * (tk ⬝ᵥ tk) = edgeLen x i k ^ 2 * (1 - edgeLen x i k ^ 2 / (4 * H n ^ 2)) := by
    have hs : tk ⬝ᵥ tk = 1 - dot (x i) (x k) ^ 2 := by
      have hi1 : x i ⬝ᵥ x i = 1 := hx.1.1 i
      have hk1 : x k ⬝ᵥ x k = 1 := hx.1.1 k
      simp only [tk, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hi1, hk1, dotProduct_comm (x k) (x i)]
      change 1 - dot (x i) (x k) * dot (x i) (x k) - dot (x i) (x k) * (dot (x i) (x k) - dot (x i) (x k) * 1) = _
      ring
    rw [hs, hdot_ik]; field_simp [hHp.ne']; ring
  have htjk_dot : H n ^ 2 * (tj ⬝ᵥ tk) =
      (edgeLen x i j ^ 2 + edgeLen x i k ^ 2 - edgeLen x j k ^ 2) / 2 -
        edgeLen x i j ^ 2 * edgeLen x i k ^ 2 / (4 * H n ^ 2) := by
    have hs : tj ⬝ᵥ tk = dot (x j) (x k) - dot (x i) (x j) * dot (x i) (x k) := by
      have hi1 : x i ⬝ᵥ x i = 1 := hx.1.1 i
      simp only [tj, tk, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hi1, dotProduct_comm (x j) (x i)]
      change x j ⬝ᵥ x k - dot (x i) (x j) * (x i ⬝ᵥ x k) -
        dot (x i) (x k) * (x i ⬝ᵥ x j - dot (x i) (x j) * 1) = _
      change dot (x j) (x k) - dot (x i) (x j) * dot (x i) (x k) -
        dot (x i) (x k) * (dot (x i) (x j) - dot (x i) (x j) * 1) = _
      ring
    rw [hs, hdot_ij, hdot_ik, hdot_jk]; field_simp [hHp.ne']; ring
  -- Verify -dot n_k n_i = (tj · tk) / √((tj · tj)(tk · tk))
  have hcos_val : Real.cos (faceAngle x i j k) = (tj ⬝ᵥ tk) / Real.sqrt ((tj ⬝ᵥ tj) * (tk ⬝ᵥ tk)) := by
    rw [hcos_eq]
    have htjo : tj ⬝ᵥ x i = 0 := by
      have hi1 : x i ⬝ᵥ x i = 1 := hx.1.1 i
      simp only [tj, sub_dotProduct, smul_dotProduct, smul_eq_mul, hi1, dotProduct_comm (x j) (x i)]
      change dot (x i) (x j) - dot (x i) (x j) * 1 = 0; ring
    have htko : tk ⬝ᵥ x i = 0 := by
      have hi1 : x i ⬝ᵥ x i = 1 := hx.1.1 i
      simp only [tk, sub_dotProduct, smul_dotProduct, smul_eq_mul, hi1, dotProduct_comm (x k) (x i)]
      change dot (x i) (x k) - dot (x i) (x k) * 1 = 0; ring
    have hs1 : faceNormal x i j k = (chord ((x j - x i) ⨯₃ x i) 0)⁻¹ •
        ((if 0 < dot ((x j - x i) ⨯₃ x i) (x k) then (1 : ℝ) else -1) • ((x j - x i) ⨯₃ x i)) := rfl
    have hs2 : faceNormal x k i j = (chord ((x i - x k) ⨯₃ x k) 0)⁻¹ •
        ((if 0 < dot ((x i - x k) ⨯₃ x k) (x j) then (1 : ℝ) else -1) • ((x i - x k) ⨯₃ x k)) := rfl
    have hr1 : (x j - x i) ⨯₃ x i = tj ⨯₃ x i := by
      ext l; fin_cases l <;> simp [tj, cross_apply]
    have hr2 : (x i - x k) ⨯₃ x k = x i ⨯₃ tk := by
      ext l; fin_cases l <;> (simp [tk, cross_apply]; ring)
    have hsg_same :
        (if 0 < dot ((x j - x i) ⨯₃ x i) (x k) then (1 : ℝ) else -1) =
        (if 0 < dot ((x i - x k) ⨯₃ x k) (x j) then (1 : ℝ) else -1) := by
      have heq_d : dot ((x j - x i) ⨯₃ x i) (x k) = dot ((x i - x k) ⨯₃ x k) (x j) := by
        simp [dot, Fin.sum_univ_three, cross_apply]; ring
      rw [heq_d]
    set sg : ℝ := if 0 < dot ((x i - x k) ⨯₃ x k) (x j) then 1 else -1
    have hsg_sq : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
    have hcr_dot : (tj ⨯₃ x i) ⬝ᵥ (x i ⨯₃ tk) = -(tj ⬝ᵥ tk) := by
      have hlag : (tj ⨯₃ x i) ⬝ᵥ (x i ⨯₃ tk) = (tj ⬝ᵥ x i) * (x i ⬝ᵥ tk) - (tj ⬝ᵥ tk) * (x i ⬝ᵥ x i) := by
        simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
      rw [hlag, htjo, show x i ⬝ᵥ x i = 1 from hx.1.1 i]; ring
    have hlen1 : chord ((x j - x i) ⨯₃ x i) 0 = Real.sqrt (tj ⬝ᵥ tj) := by
      rw [hr1, show chord (tj ⨯₃ x i) 0 = Real.sqrt ((tj ⨯₃ x i) ⬝ᵥ (tj ⨯₃ x i)) by simp [chord, dotProduct, sq]]
      congr 1; rw [cross_dot_cross, htjo, show x i ⬝ᵥ x i = 1 from hx.1.1 i]; ring
    have hlen2 : chord ((x i - x k) ⨯₃ x k) 0 = Real.sqrt (tk ⬝ᵥ tk) := by
      rw [hr2, show chord (x i ⨯₃ tk) 0 = Real.sqrt ((x i ⨯₃ tk) ⬝ᵥ (x i ⨯₃ tk)) by simp [chord, dotProduct, sq]]
      congr 1; rw [cross_dot_cross, dotProduct_comm (x i) tk, htko, show x i ⬝ᵥ x i = 1 from hx.1.1 i]; ring
    rw [hs1, hs2, hsg_same, hlen1, hlen2, hr1, hr2]
    change -(((Real.sqrt (tk ⬝ᵥ tk))⁻¹ • (sg • (x i ⨯₃ tk))) ⬝ᵥ
      ((Real.sqrt (tj ⬝ᵥ tj))⁻¹ • (sg • (tj ⨯₃ x i)))) = _
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (x i ⨯₃ tk) (tj ⨯₃ x i), hcr_dot]
    have htjj_nn : 0 ≤ tj ⬝ᵥ tj := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [Real.sqrt_mul htjj_nn]
    calc -((Real.sqrt (tj ⬝ᵥ tj))⁻¹ * (sg * ((Real.sqrt (tk ⬝ᵥ tk))⁻¹ * (sg * -(tj ⬝ᵥ tk)))))
        = sg ^ 2 * ((tj ⬝ᵥ tk) / (Real.sqrt (tj ⬝ᵥ tj) * Real.sqrt (tk ⬝ᵥ tk))) := by ring
      _ = (tj ⬝ᵥ tk) / (Real.sqrt (tj ⬝ᵥ tj) * Real.sqrt (tk ⬝ᵥ tk)) := by rw [hsg_sq, one_mul]
  -- Numerical bounds: cos α ∈ (0.44, 0.56) ⇒ α ∈ (2π/7, 2π/5)!
  have hb12 := abs_le.mp h12
  have hb13 := abs_le.mp h13
  have hb23 := abs_le.mp h23
  have hsq12 : (0.98 : ℝ) ≤ edgeLen x i j ^ 2 ∧ edgeLen x i j ^ 2 ≤ 1.03 := by
    constructor <;> nlinarith only [hb12.1, hb12.2]
  have hsq13 : (0.98 : ℝ) ≤ edgeLen x i k ^ 2 ∧ edgeLen x i k ^ 2 ≤ 1.03 := by
    constructor <;> nlinarith only [hb13.1, hb13.2]
  have hsq23 : (0.98 : ℝ) ≤ edgeLen x j k ^ 2 ∧ edgeLen x j k ^ 2 ≤ 1.03 := by
    constructor <;> nlinarith only [hb23.1, hb23.2]
  have hH400 : (400 : ℝ) ≤ 4 * H n ^ 2 := by nlinarith only [hH]
  have hnum_bd : (0.45 : ℝ) ≤ H n ^ 2 * (tj ⬝ᵥ tk) ∧ H n ^ 2 * (tj ⬝ᵥ tk) ≤ 0.55 := by
    rw [htjk_dot]
    have hq_le : edgeLen x i j ^ 2 * edgeLen x i k ^ 2 / (4 * H n ^ 2) ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hsq12.2, hsq13.2, hH400]
    have hq_nn : 0 ≤ edgeLen x i j ^ 2 * edgeLen x i k ^ 2 / (4 * H n ^ 2) := by positivity
    exact ⟨by linarith only [hsq12.1, hsq13.1, hsq23.2, hq_le],
      by linarith only [hsq12.2, hsq13.2, hsq23.1, hq_nn]⟩
  have hden_bd : (0.97 : ℝ) ≤ H n ^ 2 * (tj ⬝ᵥ tj) ∧ H n ^ 2 * (tj ⬝ᵥ tj) ≤ 1.03 ∧
      (0.97 : ℝ) ≤ H n ^ 2 * (tk ⬝ᵥ tk) ∧ H n ^ 2 * (tk ⬝ᵥ tk) ≤ 1.03 := by
    have h1 : edgeLen x i j ^ 2 / (4 * H n ^ 2) ≤ 0.005 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hsq12.2, hH400]
    have h2 : edgeLen x i k ^ 2 / (4 * H n ^ 2) ≤ 0.005 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hsq13.2, hH400]
    rw [htj_sq, htk_sq]
    refine ⟨by nlinarith only [hsq12.1, h1], by nlinarith only [hsq12.2, show 0 ≤ edgeLen x i j ^ 2 / (4 * H n ^ 2) by positivity],
      by nlinarith only [hsq13.1, h2], by nlinarith only [hsq13.2, show 0 ≤ edgeLen x i k ^ 2 / (4 * H n ^ 2) by positivity]⟩
  have hcos_bd : (0.43 : ℝ) < Real.cos (faceAngle x i j k) ∧ Real.cos (faceAngle x i j k) < 0.57 := by
    rw [hcos_val, show (tj ⬝ᵥ tk) / Real.sqrt ((tj ⬝ᵥ tj) * (tk ⬝ᵥ tk)) =
      (H n ^ 2 * (tj ⬝ᵥ tk)) / Real.sqrt ((H n ^ 2 * (tj ⬝ᵥ tj)) * (H n ^ 2 * (tk ⬝ᵥ tk))) by
      rw [show (H n ^ 2 * (tj ⬝ᵥ tj)) * (H n ^ 2 * (tk ⬝ᵥ tk)) = (H n ^ 2) ^ 2 * ((tj ⬝ᵥ tj) * (tk ⬝ᵥ tk)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
      field_simp [hHp.ne']]
    have hsq_pos : 0 < Real.sqrt ((H n ^ 2 * (tj ⬝ᵥ tj)) * (H n ^ 2 * (tk ⬝ᵥ tk))) :=
      Real.sqrt_pos.mpr (by nlinarith only [hden_bd.1, hden_bd.2.2.1])
    have hs_hi : Real.sqrt ((H n ^ 2 * (tj ⬝ᵥ tj)) * (H n ^ 2 * (tk ⬝ᵥ tk))) ≤ 1.03 := by
      apply Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hden_bd.1, hden_bd.2.1, hden_bd.2.2.1, hden_bd.2.2.2]⟩
    have hs_lo : (0.97 : ℝ) ≤ Real.sqrt ((H n ^ 2 * (tj ⬝ᵥ tj)) * (H n ^ 2 * (tk ⬝ᵥ tk))) := by
      apply Real.le_sqrt_of_sq_le; nlinarith only [hden_bd.1, hden_bd.2.2.1]
    constructor
    · rw [lt_div_iff₀ hsq_pos]; nlinarith only [hnum_bd.1, hs_hi]
    · rw [div_lt_iff₀ hsq_pos]; nlinarith only [hnum_bd.2, hs_lo]
  have hmem : faceAngle x i j k ∈ Icc (0 : ℝ) Real.pi := by
    unfold faceAngle; exact ⟨by linarith [Real.arccos_le_pi (dot (faceNormal x k i j) (faceNormal x i j k))],
      by linarith [Real.arccos_nonneg (dot (faceNormal x k i j) (faceNormal x i j k))]⟩
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hs3_lo : (1.7 : ℝ) ≤ Real.sqrt 3 := by apply Real.le_sqrt_of_sq_le; norm_num
  have hsin_01 : (0.095 : ℝ) ≤ Real.sin (0.1 : ℝ) := by
    have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.1)
    linarith only [this]
  have hcos_01 : (0.99 : ℝ) ≤ Real.cos (0.1 : ℝ) := by
    have := Real.one_sub_sq_div_two_le_cos (x := (0.1 : ℝ))
    linarith only [this]
  have hcos_sub_ge : (0.57 : ℝ) ≤ Real.cos (Real.pi / 3 - 0.1) := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith only [hs3_lo, hsin_01, hcos_01]
  have hcos_add_le : Real.cos (Real.pi / 3 + 0.1) ≤ (0.43 : ℝ) := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith only [hs3_lo, hsin_01, hcos_01, Real.cos_le_one (0.1 : ℝ)]
  have h1_lt : 2 * Real.pi / 7 < Real.pi / 3 - 0.1 := by linarith only [hpi_lo]
  have h2_lt : Real.pi / 3 + 0.1 < 2 * Real.pi / 5 := by linarith only [hpi_lo]
  have hm1 : Real.pi / 3 - 0.1 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith only [hpi_lo], by linarith only [hpi_lo]⟩
  have hm2 : Real.pi / 3 + 0.1 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith only [hpi_lo], by linarith only [hpi_lo]⟩
  constructor
  · have hlt : Real.pi / 3 - 0.1 < faceAngle x i j k := by
      by_contra hle; push Not at hle
      have := Real.strictAntiOn_cos.antitoneOn hmem hm1 hle
      linarith only [this, hcos_sub_ge, hcos_bd.2]
    linarith only [h1_lt, hlt]
  · have hlt : faceAngle x i j k < Real.pi / 3 + 0.1 := by
      by_contra hle; push Not at hle
      have := Real.strictAntiOn_cos.antitoneOn hm2 hmem hle
      linarith only [this, hcos_add_le, hcos_bd.1]
    linarith only [h2_lt, hlt]

/-- Any vertex whose incident faces contain no bad edges has Delaunay degree exactly `6`. -/
lemma good_vertex_deg_six {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ : Q < H n) (hH : 10 ≤ H n) (h4 : noFour x)
    (i : Fin n)
    (hgood : ∀ j k : Fin n, face x i j k →
      ¬ badEdge x i j ∧ ¬ badEdge x i k ∧ ¬ badEdge x j k) :
    (Finset.univ.filter (edge x i)).card = 6 := by
  have hsum_ang := (delaunay_face_summary hx hn hQ h4).2.1 i
  have hcnt : (∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
      2 * ((Finset.univ.filter (edge x i)).card : ℝ) := by
    have hper : ∀ j : Fin n, (∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
        if edge x i j then (2 : ℝ) else 0 := by
      intro j
      by_cases he : edge x i j
      · rw [ite_eq_left he]
        obtain ⟨k1, k2, hne, h1, h2, hiff⟩ := he.exactly_two hx hQ h4
        have hS : Finset.univ.filter (fun k : Fin n => face x i j k) = {k1, k2} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]; exact hiff k
        rw [← Finset.sum_filter, hS, Finset.sum_pair hne]; norm_num
      · rw [ite_eq_right he]
        exact Finset.sum_eq_zero fun k _ => by
          rw [ite_eq_right fun hf => he (hf.edge hx hQ h4)]
    simp_rw [hper, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hdeg_pos : 0 < (Finset.univ.filter (edge x i)).card := by
    by_contra h0; push Not at h0
    have hc0 : ((Finset.univ.filter (edge x i)).card : ℝ) = 0 := by
      exact_mod_cast Nat.eq_zero_of_le_zero h0
    rw [hc0, mul_zero] at hcnt
    have hzero : (∑ j : Fin n, ∑ k : Fin n, if face x i j k then faceAngle x i j k else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
        by_contra hne
        split_ifs at hne with hf
        · have hge : (1 : ℝ) ≤ ∑ a : Fin n, ∑ c : Fin n, if face x i a c then (1 : ℝ) else 0 :=
            le_trans (by simp [hf]) (Finset.single_le_sum (f := fun a => ∑ c, if face x i a c then (1 : ℝ) else 0)
              (fun a _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j) |>.trans'
              (Finset.single_le_sum (f := fun c => if face x i j c then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ k)))
          linarith only [hcnt, hge]
        · exact hne rfl
    linarith only [hsum_ang, hzero, Real.pi_pos]
  have hlo : 2 * Real.pi / 7 * (2 * ((Finset.univ.filter (edge x i)).card : ℝ)) < 4 * Real.pi := by
    rw [← hcnt, Finset.mul_sum, ← hsum_ang]
    have hterm : ∀ j k : Fin n, (if face x i j k then 2 * Real.pi / 7 else 0) ≤
        (if face x i j k then faceAngle x i j k else 0) := fun j k => by
      split_ifs with hf
      · obtain ⟨hb1, hb2, hb3⟩ := hgood j k hf
        have h12 : |edgeLen x i j - 1| ≤ 1 / 100 := by
          by_contra h; push Not at h; exact hb1 ⟨hf.edge hx hQ h4, h⟩
        have h13 : |edgeLen x i k - 1| ≤ 1 / 100 := by
          by_contra h; push Not at h; exact hb2 ⟨hf.cycle.cycle.edge hx hQ h4 |>.symm, h⟩
        have h23 : |edgeLen x j k - 1| ≤ 1 / 100 := by
          by_contra h; push Not at h; exact hb3 ⟨hf.cycle.edge hx hQ h4, h⟩
        exact (faceAngle_bounds_of_good hx hQ hH hf h12 h13 h23).1.le
      · rfl
    have hstrict : ∃ j k : Fin n, face x i j k := by
      have : 0 < ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0 := by
        rw [hcnt]; exact_mod_cast Nat.mul_pos (by norm_num) hdeg_pos
      by_contra hno; push Not at hno
      have : (∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hno j k]
      linarith
    obtain ⟨j0, k0, hf0⟩ := hstrict
    have hrew : 2 * Real.pi / 7 * (∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if face x i j k then 2 * Real.pi / 7 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [← Finset.mul_sum, hrew]
    refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun k _ => hterm j k) ⟨j0, Finset.mem_univ _, ?_⟩
    apply Finset.sum_lt_sum (fun k _ => hterm j0 k) ⟨k0, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left hf0, ite_eq_left hf0]
    obtain ⟨hb1, hb2, hb3⟩ := hgood j0 k0 hf0
    have h12 : |edgeLen x i j0 - 1| ≤ 1 / 100 := by
      by_contra h; push Not at h; exact hb1 ⟨hf0.edge hx hQ h4, h⟩
    have h13 : |edgeLen x i k0 - 1| ≤ 1 / 100 := by
      by_contra h; push Not at h; exact hb2 ⟨hf0.cycle.cycle.edge hx hQ h4 |>.symm, h⟩
    have h23 : |edgeLen x j0 k0 - 1| ≤ 1 / 100 := by
      by_contra h; push Not at h; exact hb3 ⟨hf0.cycle.edge hx hQ h4, h⟩
    exact (faceAngle_bounds_of_good hx hQ hH hf0 h12 h13 h23).1
  have hhi : 4 * Real.pi < 2 * Real.pi / 5 * (2 * ((Finset.univ.filter (edge x i)).card : ℝ)) := by
    rw [← hcnt, Finset.mul_sum, ← hsum_ang]
    have hterm : ∀ j k : Fin n, (if face x i j k then faceAngle x i j k else 0) ≤
        (if face x i j k then 2 * Real.pi / 5 else 0) := fun j k => by
      split_ifs with hf
      · obtain ⟨hb1, hb2, hb3⟩ := hgood j k hf
        have h12 : |edgeLen x i j - 1| ≤ 1 / 100 := by
          by_contra h; push Not at h; exact hb1 ⟨hf.edge hx hQ h4, h⟩
        have h13 : |edgeLen x i k - 1| ≤ 1 / 100 := by
          by_contra h; push Not at h; exact hb2 ⟨hf.cycle.cycle.edge hx hQ h4 |>.symm, h⟩
        have h23 : |edgeLen x j k - 1| ≤ 1 / 100 := by
          by_contra h; push Not at h; exact hb3 ⟨hf.cycle.edge hx hQ h4, h⟩
        exact (faceAngle_bounds_of_good hx hQ hH hf h12 h13 h23).2.le
      · rfl
    have hstrict : ∃ j k : Fin n, face x i j k := by
      have : 0 < ∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0 := by
        rw [hcnt]; exact_mod_cast Nat.mul_pos (by norm_num) hdeg_pos
      by_contra hno; push Not at hno
      have : (∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hno j k]
      linarith
    obtain ⟨j0, k0, hf0⟩ := hstrict
    have hrew : 2 * Real.pi / 5 * (∑ j : Fin n, ∑ k : Fin n, if face x i j k then (1 : ℝ) else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if face x i j k then 2 * Real.pi / 5 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [← Finset.mul_sum, hrew]
    refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun k _ => hterm j k) ⟨j0, Finset.mem_univ _, ?_⟩
    apply Finset.sum_lt_sum (fun k _ => hterm j0 k) ⟨k0, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left hf0, ite_eq_left hf0]
    obtain ⟨hb1, hb2, hb3⟩ := hgood j0 k0 hf0
    have h12 : |edgeLen x i j0 - 1| ≤ 1 / 100 := by
      by_contra h; push Not at h; exact hb1 ⟨hf0.edge hx hQ h4, h⟩
    have h13 : |edgeLen x i k0 - 1| ≤ 1 / 100 := by
      by_contra h; push Not at h; exact hb2 ⟨hf0.cycle.cycle.edge hx hQ h4 |>.symm, h⟩
    have h23 : |edgeLen x j0 k0 - 1| ≤ 1 / 100 := by
      by_contra h; push Not at h; exact hb3 ⟨hf0.cycle.edge hx hQ h4, h⟩
    exact (faceAngle_bounds_of_good hx hQ hH hf0 h12 h13 h23).2
  set d := (Finset.univ.filter (edge x i)).card
  have hd_lt : (d : ℝ) < 7 := by nlinarith only [hlo, Real.pi_pos]
  have hd_gt : (5 : ℝ) < (d : ℝ) := by nlinarith only [hhi, Real.pi_pos]
  have h1 : d < 7 := by exact_mod_cast hd_lt
  have h2 : 5 < d := by exact_mod_cast hd_gt
  omega

end GeoSmoothMellin
