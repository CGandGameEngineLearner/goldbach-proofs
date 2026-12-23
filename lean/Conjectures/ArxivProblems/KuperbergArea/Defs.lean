import Mathlib

namespace KuperbergArea

abbrev Pt := ℝ × ℝ

def det2 (u v : Pt) : ℝ := u.1 * v.2 - u.2 * v.1

def dot2 (u v : Pt) : ℝ := u.1 * v.1 + u.2 * v.2

def rot90 (u : Pt) : Pt := (-u.2, u.1)

def AVert : Fin 4 → Pt := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

noncomputable def kappa : ℝ := 3 / Real.sqrt 5

noncomputable def gGold : ℝ := (Real.sqrt 5 - 1) / 2

noncomputable def phiGold : ℝ := 1 + gGold

noncomputable def S5 : ℝ := 3 + gGold

noncomputable def n5 : ℝ := 7 / 2 + 2 * gGold

noncomputable def r5 : ℝ := 2483 / 10000

noncomputable def z5 : ℝ := 264 / 1000

noncomputable def unitVec (a : ℝ) : Pt := (Real.cos a, Real.sin a)

noncomputable def tanVec (a : ℝ) : Pt := (-Real.sin a, Real.cos a)

noncomputable def area (S : Set Pt) : ℝ := (MeasureTheory.volume S).toReal

structure Body (K : Set Pt) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  nonempty_int : (interior K).Nonempty

noncomputable def qVal (K : Set Pt) : ℝ :=
  sInf { a : ℝ | ∃ q : Fin 4 → Pt, K ⊆ convexHull ℝ (Set.range q) ∧
    a = area (convexHull ℝ (Set.range q)) }

noncomputable def mVal (j : ℕ) (K : Set Pt) : ℝ :=
  sSup { a : ℝ | ∃ q : Fin j → Pt, (∀ i, q i ∈ K) ∧
    a = area (convexHull ℝ (Set.range q)) }

noncomputable def suppFun (K : Set Pt) (v : Pt) : ℝ :=
  sSup ((fun x => dot2 v x) '' K)

def halfPlane (K : Set Pt) (a : ℝ) : Set Pt :=
  { x : Pt | dot2 (unitVec a) x ≤ suppFun K (unitVec a) }

def suppLine (K : Set Pt) (a : ℝ) : Set Pt :=
  { x : Pt | dot2 (unitVec a) x = suppFun K (unitVec a) }

def matMulPt (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Pt) : Pt :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

def matJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

structure MovingFrame (K : Set Pt) where
  p : ℝ → Pt
  c : ℝ → Pt
  P : ℝ → Matrix (Fin 2) (Fin 2) ℝ
  cont_p : Continuous p
  cont_c : Continuous c
  cont_P : Continuous P
  mem_K : ∀ s, p s ∈ K
  mem_frontier : ∀ s, p s ∈ frontier K
  periodic_p : ∀ s, p (s + 4) = p s
  periodic_c : ∀ s, c (s + 1) = c s
  shift_P : ∀ s, P (s + 1) = P s * matJ
  det_P : ∀ s, (P s).det = qVal K / 4
  eq_frame : ∀ s (i : Fin 4), p (s + (i : ℕ)) = c s + matMulPt (P s) (AVert i)
  ccw : ∀ s₀ s₁ s₂, s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s₀ + 4 →
    0 ≤ det2 (p s₁ - p s₀) (p s₂ - p s₀)

structure InterlacedData (K : Set Pt) where
  frame : MovingFrame K
  tau : ℝ
  htau0 : 0 < tau
  htau1 : tau < 1
  u : ℝ
  k : ℝ
  e : ℝ
  d : ℝ
  hA : ∀ i : Fin 4, frame.p (i : ℕ) = AVert i
  hc0 : frame.c 0 = (0, 0)
  hP0 : frame.P 0 = 1
  hcTau : frame.c tau = (u, 0)
  hPTau : frame.P tau = !![k + e, -k + d; k + d, k - e]
  hk_pos : 0 < 4 * k
  hk_le : 4 * k ≤ area K
  hdet : (2 * k) ^ 2 = 2 + (e + d) ^ 2 + (e - d) ^ 2
  hEF : (e + d) ^ 2 + (e - d) ^ 2 ≤ 2 / 9
  hu : 0 ≤ u
  hE : 0 ≤ e + d
  huE : u + (e + d) ≤ 2 * k - 1

structure PentagonEars where
  α : Fin 5 → ℝ
  hz : ∀ i, -z5 ≤ α i
  hsum : ∑ i : Fin 5, α i = gGold * (∑ i : Fin 5, α i * α (i + 1))
  hnonadj : ∀ i : Fin 5, (α (i - 1) + z5) + (α (i + 1) + z5) ≤ phiGold + 2 * z5

/-! ### Basic Golden Ratio & 2D Linear Algebra Identities -/

lemma sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt5_gt : (22360679 / 10000000 : ℝ) < Real.sqrt 5 := by
  have h : ((22360679 / 10000000 : ℝ)) ^ 2 < 5 := by norm_num
  have h0 : (0 : ℝ) ≤ 22360679 / 10000000 := by norm_num
  nlinarith [sqrt5_sq, sqrt5_pos]

lemma sqrt5_lt : Real.sqrt 5 < (22360680 / 10000000 : ℝ) := by
  have h : (5 : ℝ) < ((22360680 / 10000000 : ℝ)) ^ 2 := by norm_num
  nlinarith [sqrt5_sq, sqrt5_pos]

lemma gGold_sq : gGold ^ 2 = 1 - gGold := by
  unfold gGold
  nlinarith [sqrt5_sq]

lemma gGold_pos : 0 < gGold := by
  unfold gGold
  linarith [sqrt5_gt]

lemma gGold_lt_one : gGold < 1 := by
  unfold gGold
  linarith [sqrt5_lt]

lemma phiGold_mul_gGold : phiGold * gGold = 1 := by
  unfold phiGold
  nlinarith [gGold_sq]

lemma kappa_mul_S5 : kappa * S5 = S5 + 2 * gGold := by
  unfold kappa S5 gGold
  have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  field_simp [h5]
  nlinarith [sqrt5_sq]

lemma kappa_gt_one : 1 < kappa := by
  unfold kappa
  rw [one_lt_div sqrt5_pos]
  linarith [sqrt5_lt]

lemma kappa_pos : 0 < kappa := by
  linarith [kappa_gt_one]

lemma det2_self (u : Pt) : det2 u u = 0 := by
  unfold det2; ring

lemma det2_antisymm (u v : Pt) : det2 u v = -det2 v u := by
  unfold det2; ring

lemma det2_add_left (u v w : Pt) : det2 (u + v) w = det2 u w + det2 v w := by
  unfold det2; simp; ring

lemma det2_add_right (u v w : Pt) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp; ring

lemma det2_sub_left (u v w : Pt) : det2 (u - v) w = det2 u w - det2 v w := by
  unfold det2; simp; ring

lemma det2_sub_right (u v w : Pt) : det2 u (v - w) = det2 u v - det2 u w := by
  unfold det2; simp; ring

lemma det2_smul_left (c : ℝ) (u v : Pt) : det2 (c • u) v = c * det2 u v := by
  unfold det2; simp; ring

lemma det2_smul_right (c : ℝ) (u v : Pt) : det2 u (c • v) = c * det2 u v := by
  unfold det2; simp; ring

lemma dot2_comm (u v : Pt) : dot2 u v = dot2 v u := by
  unfold dot2; ring

lemma dot2_add_left (u v w : Pt) : dot2 (u + v) w = dot2 u w + dot2 v w := by
  unfold dot2; simp; ring

lemma dot2_add_right (u v w : Pt) : dot2 u (v + w) = dot2 u v + dot2 u w := by
  unfold dot2; simp; ring

lemma dot2_sub_left (u v w : Pt) : dot2 (u - v) w = dot2 u w - dot2 v w := by
  unfold dot2; simp; ring

lemma dot2_sub_right (u v w : Pt) : dot2 u (v - w) = dot2 u v - dot2 u w := by
  unfold dot2; simp; ring

lemma dot2_smul_left (c : ℝ) (u v : Pt) : dot2 (c • u) v = c * dot2 u v := by
  unfold dot2; simp; ring

lemma dot2_smul_right (c : ℝ) (u v : Pt) : dot2 u (c • v) = c * dot2 u v := by
  unfold dot2; simp; ring

lemma dot2_rot90_left (u v : Pt) : dot2 (rot90 u) v = det2 u v := by
  unfold dot2 rot90 det2; ring

lemma dot2_neg_rot90_left (u v : Pt) : dot2 (-rot90 u) v = -det2 u v := by
  unfold dot2 rot90 det2; simp; ring

lemma det2_rot90_left (u v : Pt) : det2 (rot90 u) v = -dot2 u v := by
  unfold dot2 rot90 det2; ring

lemma rot90_rot90 (u : Pt) : rot90 (rot90 u) = -u := by
  ext <;> simp [rot90]

lemma matMulPt_add (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Pt) :
    matMulPt M (u + v) = matMulPt M u + matMulPt M v := by
  ext <;> simp [matMulPt] <;> ring

lemma matMulPt_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (u : Pt) :
    matMulPt M (c • u) = c • matMulPt M u := by
  ext <;> simp [matMulPt] <;> ring

lemma matMulPt_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (u : Pt) :
    matMulPt (M * N) u = matMulPt M (matMulPt N u) := by
  ext <;> simp [matMulPt, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matMulPt_one (u : Pt) : matMulPt 1 u = u := by
  ext <;> simp [matMulPt]

lemma matMulPt_matJ (u : Pt) : matMulPt matJ u = rot90 u := by
  ext <;> simp [matMulPt, matJ, rot90]

lemma det2_matMulPt (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Pt) :
    det2 (matMulPt M u) (matMulPt M v) = M.det * det2 u v := by
  simp [det2, matMulPt, Matrix.det_fin_two]
  ring

lemma matJ_sq : matJ * matJ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matJ, Matrix.mul_apply, Fin.sum_univ_two]

lemma matJ_det : matJ.det = 1 := by
  simp [matJ, Matrix.det_fin_two]

lemma unitVec_dot_self (a : ℝ) : dot2 (unitVec a) (unitVec a) = 1 := by
  unfold dot2 unitVec
  have h := Real.cos_sq_add_sin_sq a
  linarith

lemma det2_unitVec (a b : ℝ) : det2 (unitVec a) (unitVec b) = Real.sin (b - a) := by
  unfold det2 unitVec
  rw [Real.sin_sub]
  ring

lemma dot2_unitVec (a b : ℝ) : dot2 (unitVec a) (unitVec b) = Real.cos (b - a) := by
  unfold dot2 unitVec
  rw [Real.cos_sub]
  ring

lemma rot90_unitVec (a : ℝ) : rot90 (unitVec a) = tanVec a := by
  ext <;> simp [rot90, unitVec, tanVec]

end KuperbergArea
