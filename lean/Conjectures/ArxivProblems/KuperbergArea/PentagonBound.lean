import Conjectures.ArxivProblems.KuperbergArea.Defs
import Conjectures.ArxivProblems.KuperbergArea.AreaPolygon
import Conjectures.ArxivProblems.KuperbergArea.TwoTimesFrame
import Conjectures.ArxivProblems.KuperbergArea.PolyCert4Base
import Conjectures.ArxivProblems.KuperbergArea.PolyCert4

/-!
# Proposition 4.2: Inscribed Pentagon Area Bound (`mVal 5 K > 279 / 100`)

This file formalizes Sections 4.2–4.5 of Fukuoka (2026), proving Proposition 4.2:
for a planar convex body `K` normalized to `qVal K = 4` with `area K ≤ 4 * √5 / 3`
and carrying a moving frame (or normalized interlaced data), we have `279 / 100 < mVal 5 K`.
-/

open scoped Pointwise

namespace KuperbergArea

noncomputable section

/-! ### Section 1: Parameter Definitions, Octagon Vertices, and Scaled Geometry -/

private def pE {K : Set Pt} (I : InterlacedData K) : ℝ := I.e + I.d
private def pF {K : Set Pt} (I : InterlacedData K) : ℝ := I.e - I.d
private def pL {K : Set Pt} (I : InterlacedData K) : ℝ := 2 * I.k
private def pC {K : Set Pt} (I : InterlacedData K) : ℝ := pL I - pF I
private def pR {K : Set Pt} (I : InterlacedData K) : ℝ := I.u * pC I

private def octTime {K : Set Pt} (I : InterlacedData K) : Fin 8 → ℝ
  | 0 => 0
  | 1 => I.tau
  | 2 => 1
  | 3 => I.tau + 1
  | 4 => 2
  | 5 => I.tau + 2
  | 6 => 3
  | 7 => I.tau + 3

private def octTimeNext {K : Set Pt} (I : InterlacedData K) (j : Fin 8) : ℝ :=
  if j = 7 then 4 else octTime I (j + 1)

private def octZ {K : Set Pt} (I : InterlacedData K) (j : Fin 8) : Pt :=
  I.frame.p (octTime I j)

private def octN {K : Set Pt} (I : InterlacedData K) : Fin 10 → Pt
  | 0 => -rot90 (octZ I 1 - octZ I 0)
  | 1 => -rot90 (octZ I 2 - octZ I 1)
  | 2 => -rot90 (octZ I 3 - octZ I 2)
  | 3 => -rot90 (octZ I 4 - octZ I 3)
  | 4 => -rot90 (octZ I 5 - octZ I 4)
  | 5 => -rot90 (octZ I 6 - octZ I 5)
  | 6 => -rot90 (octZ I 7 - octZ I 6)
  | 7 => -rot90 (octZ I 0 - octZ I 7)
  | 8 => -rot90 (octZ I 4 - octZ I 1)
  | 9 => -rot90 (octZ I 7 - octZ I 4)

private def octH {K : Set Pt} (I : InterlacedData K) (j : Fin 8) : ℝ :=
  det2 (octZ I j) (octZ I (j + 1))

private lemma octN_edge {K : Set Pt} (I : InterlacedData K) (j : Fin 8) :
    octN I ⟨j.1, by omega⟩ = -rot90 (octZ I (j + 1) - octZ I j) := by
  fin_cases j <;> rfl

private lemma p_octTimeNext {K : Set Pt} (I : InterlacedData K) (j : Fin 8) :
    I.frame.p (octTimeNext I j) = octZ I (j + 1) := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | 7 =>
    change I.frame.p 4 = I.frame.p 0
    have h4 : (4 : ℝ) = 0 + 4 := by ring
    rw [h4, I.frame.periodic_p 0]

private lemma a4_eq {K : Set Pt} (I : InterlacedData K) :
    a4 (pE I) (pC I) = I.k - I.e := by
  unfold a4 pE pC pL pF; ring

private lemma b4_eq {K : Set Pt} (I : InterlacedData K) :
    b4 (pE I) (pC I) = I.k + I.d := by
  unfold b4 pE pC pL pF; ring

private lemma two_mul_pL_mul_pC {K : Set Pt} (I : InterlacedData K) :
    2 * pL I * pC I = 2 + (pE I) ^ 2 + (pC I) ^ 2 := by
  have hd : (pL I) ^ 2 = 2 + (pE I) ^ 2 + (pF I) ^ 2 := I.hdet
  unfold pC
  nlinarith

private lemma pL_mul_pC_eq_ab {K : Set Pt} (I : InterlacedData K) :
    pL I * pC I = 1 + (a4 (pE I) (pC I)) ^ 2 + (b4 (pE I) (pC I)) ^ 2 := by
  have h := two_mul_pL_mul_pC I
  unfold a4 b4
  linarith

private lemma octZ_even {K : Set Pt} (I : InterlacedData K) (i : Fin 4) :
    octZ I ⟨2 * i.1, by omega⟩ = AVert i := by
  match i with
  | 0 => simpa [octZ, octTime] using I.hA 0
  | 1 => simpa [octZ, octTime] using I.hA 1
  | 2 => simpa [octZ, octTime] using I.hA 2
  | 3 => simpa [octZ, octTime] using I.hA 3

private lemma octZ_0 {K : Set Pt} (I : InterlacedData K) : octZ I 0 = (1, 0) := by
  simpa [AVert] using octZ_even I 0

private lemma octZ_2 {K : Set Pt} (I : InterlacedData K) : octZ I 2 = (0, 1) := by
  simpa [AVert] using octZ_even I 1

private lemma octZ_4 {K : Set Pt} (I : InterlacedData K) : octZ I 4 = (-1, 0) := by
  simpa [AVert] using octZ_even I 2

private lemma octZ_6 {K : Set Pt} (I : InterlacedData K) : octZ I 6 = (0, -1) := by
  simpa [AVert] using octZ_even I 3

private lemma octZ_1 {K : Set Pt} (I : InterlacedData K) :
    octZ I 1 = (I.u + pL I - a4 (pE I) (pC I), b4 (pE I) (pC I)) := by
  have h := I.frame.eq_frame I.tau 0
  rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, Nat.cast_zero, add_zero, I.hcTau, I.hPTau] at h
  change I.frame.p I.tau = _
  rw [h]
  ext
  · simp [matMulPt, AVert, pL, a4_eq]; ring
  · simp [matMulPt, AVert, b4_eq]

private lemma octZ_3 {K : Set Pt} (I : InterlacedData K) :
    octZ I 3 = (I.u - pL I + b4 (pE I) (pC I), a4 (pE I) (pC I)) := by
  have h := I.frame.eq_frame I.tau 1
  rw [show ((1 : Fin 4) : ℕ) = 1 from rfl, Nat.cast_one, I.hcTau, I.hPTau] at h
  change I.frame.p (I.tau + 1) = _
  rw [h]
  ext
  · simp [matMulPt, AVert, pL, b4_eq]; ring
  · simp [matMulPt, AVert, a4_eq]

private lemma octZ_5 {K : Set Pt} (I : InterlacedData K) :
    octZ I 5 = (I.u - pL I + a4 (pE I) (pC I), -b4 (pE I) (pC I)) := by
  have h := I.frame.eq_frame I.tau 2
  rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, Nat.cast_ofNat, I.hcTau, I.hPTau] at h
  change I.frame.p (I.tau + 2) = _
  rw [h]
  ext
  · simp [matMulPt, AVert, pL, a4_eq]; ring
  · simp [matMulPt, AVert, b4_eq]

private lemma octZ_7 {K : Set Pt} (I : InterlacedData K) :
    octZ I 7 = (I.u + pL I - b4 (pE I) (pC I), -a4 (pE I) (pC I)) := by
  have h := I.frame.eq_frame I.tau 3
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, I.hcTau, I.hPTau] at h
  change I.frame.p (I.tau + 3) = _
  rw [h]
  ext
  · simp [matMulPt, AVert, pL, b4_eq]; ring
  · simp [matMulPt, AVert, a4_eq]

private lemma Q0_smul_octZ {K : Set Pt} (I : InterlacedData K) (j : Fin 8) :
    Q0_4 (pC I) • octZ I j = QZ4 (pE I) (pC I) (pR I) j := by
  have hLC := two_mul_pL_mul_pC I
  match j with
  | 0 => rw [octZ_0]; ext <;> simp [QZ4, Q0_4]
  | 1 =>
    rw [octZ_1]; ext
    · simp only [Prod.smul_fst, smul_eq_mul, QZ4, Q0_4, pR, a4, b4]; linarith
    · simp only [Prod.smul_snd, smul_eq_mul, QZ4, Q0_4]
  | 2 => rw [octZ_2]; ext <;> simp [QZ4, Q0_4]
  | 3 =>
    rw [octZ_3]; ext
    · simp only [Prod.smul_fst, smul_eq_mul, QZ4, Q0_4, pR, a4, b4]; linarith
    · simp only [Prod.smul_snd, smul_eq_mul, QZ4, Q0_4]
  | 4 => rw [octZ_4]; ext <;> simp [QZ4, Q0_4]
  | 5 =>
    rw [octZ_5]; ext
    · simp only [Prod.smul_fst, smul_eq_mul, QZ4, Q0_4, pR, a4, b4]; linarith
    · simp only [Prod.smul_snd, smul_eq_mul, QZ4, Q0_4]; ring
  | 6 => rw [octZ_6]; ext <;> simp [QZ4, Q0_4]
  | 7 =>
    rw [octZ_7]; ext
    · simp only [Prod.smul_fst, smul_eq_mul, QZ4, Q0_4, pR, a4, b4]; linarith
    · simp only [Prod.smul_snd, smul_eq_mul, QZ4, Q0_4]; ring

private lemma neg_rot90_smul (c : ℝ) (u : Pt) :
    -rot90 (c • u) = c • (-rot90 u) := by
  ext <;> simp [rot90]

private lemma Q0_smul_octN {K : Set Pt} (I : InterlacedData K) (j : Fin 10) :
    Q0_4 (pC I) • octN I j = Qn4 (pE I) (pC I) (pR I) j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp only [octN, Qn4, ← neg_rot90_smul, smul_sub, Q0_smul_octZ]

private lemma Q0_mul_octH {K : Set Pt} (I : InterlacedData K) (j : Fin 8) :
    Q0_4 (pC I) * octH I j = Qh4 (pE I) (pC I) (pR I) j := by
  match j with
  | 0 =>
    change Q0_4 (pC I) * det2 (octZ I 0) (octZ I 1) = det2 (AVert 0) (QZ4 (pE I) (pC I) (pR I) 1)
    rw [← det2_smul_right, Q0_smul_octZ, octZ_0]; rfl
  | 1 =>
    change Q0_4 (pC I) * det2 (octZ I 1) (octZ I 2) = det2 (QZ4 (pE I) (pC I) (pR I) 1) (AVert 1)
    rw [← det2_smul_left, Q0_smul_octZ, octZ_2]; rfl
  | 2 =>
    change Q0_4 (pC I) * det2 (octZ I 2) (octZ I 3) = det2 (AVert 1) (QZ4 (pE I) (pC I) (pR I) 3)
    rw [← det2_smul_right, Q0_smul_octZ, octZ_2]; rfl
  | 3 =>
    change Q0_4 (pC I) * det2 (octZ I 3) (octZ I 4) = det2 (QZ4 (pE I) (pC I) (pR I) 3) (AVert 2)
    rw [← det2_smul_left, Q0_smul_octZ, octZ_4]; rfl
  | 4 =>
    change Q0_4 (pC I) * det2 (octZ I 4) (octZ I 5) = det2 (AVert 2) (QZ4 (pE I) (pC I) (pR I) 5)
    rw [← det2_smul_right, Q0_smul_octZ, octZ_4]; rfl
  | 5 =>
    change Q0_4 (pC I) * det2 (octZ I 5) (octZ I 6) = det2 (QZ4 (pE I) (pC I) (pR I) 5) (AVert 3)
    rw [← det2_smul_left, Q0_smul_octZ, octZ_6]; rfl
  | 6 =>
    change Q0_4 (pC I) * det2 (octZ I 6) (octZ I 7) = det2 (AVert 3) (QZ4 (pE I) (pC I) (pR I) 7)
    rw [← det2_smul_right, Q0_smul_octZ, octZ_6]; rfl
  | 7 =>
    change Q0_4 (pC I) * det2 (octZ I 7) (octZ I 0) = det2 (QZ4 (pE I) (pC I) (pR I) 7) (AVert 0)
    rw [← det2_smul_left, Q0_smul_octZ, octZ_0]; rfl

private lemma det2_octZ7_octZ1 {K : Set Pt} (I : InterlacedData K) :
    det2 (octZ I 7) (octZ I 1) = 1 + pR I := by
  have hLC := pL_mul_pC_eq_ab I
  rw [octZ_7, octZ_1]
  simp only [det2, pR]
  have hab : a4 (pE I) (pC I) + b4 (pE I) (pC I) = pC I := by unfold a4 b4; ring
  linear_combination (I.u + pL I) * hab + hLC

private lemma det2_corner {K : Set Pt} (I : InterlacedData K) :
    det2 (octZ I 0 - octZ I 7) (octZ I 1 - octZ I 0) = D4 (pC I) (pR I) := by
  have h71 := det2_octZ7_octZ1 I
  have h70 : det2 (octZ I 7) (octZ I 0) = a4 (pE I) (pC I) := by
    rw [octZ_7, octZ_0]; simp [det2]
  have h01 : det2 (octZ I 0) (octZ I 1) = b4 (pE I) (pC I) := by
    rw [octZ_0, octZ_1]; simp [det2]
  have hid : det2 (octZ I 0 - octZ I 7) (octZ I 1 - octZ I 0) =
      det2 (octZ I 7) (octZ I 0) + det2 (octZ I 0) (octZ I 1) - det2 (octZ I 7) (octZ I 1) := by
    unfold det2; simp; ring
  rw [hid, h70, h01, h71]
  unfold D4 a4 b4
  ring

private lemma pD_nonneg {K : Set Pt} (I : InterlacedData K) :
    0 ≤ D4 (pC I) (pR I) := by
  have hccw := I.frame.ccw (I.tau + 3) 4 (I.tau + 4)
    (by linarith [I.htau1]) (by linarith [I.htau0]) (by linarith)
  have hp4 : I.frame.p 4 = octZ I 0 := by
    have h4 : (4 : ℝ) = 0 + 4 := by ring
    rw [h4, I.frame.periodic_p 0]; rfl
  have hpT4 : I.frame.p (I.tau + 4) = octZ I 1 := by
    rw [I.frame.periodic_p I.tau]; rfl
  have h7 : I.frame.p (I.tau + 3) = octZ I 7 := rfl
  rw [hp4, hpT4, h7] at hccw
  have hid : det2 (octZ I 0 - octZ I 7) (octZ I 1 - octZ I 7) =
      det2 (octZ I 0 - octZ I 7) (octZ I 1 - octZ I 0) := by
    unfold det2; simp; ring
  rw [hid, det2_corner] at hccw
  exact hccw

private lemma param_bounds {K : Set Pt} (I : InterlacedData K)
    (harea : area K ≤ 4 * Real.sqrt 5 / 3) :
    0 ≤ pE I ∧ pE I ≤ 1 / 2 ∧
    1 < pC I ∧ pC I < 2 ∧
    0 < a4 (pE I) (pC I) ∧ a4 (pE I) (pC I) ≤ b4 (pE I) (pC I) ∧
    a4 (pE I) (pC I) < 1 ∧ 1 / 2 < b4 (pE I) (pC I) ∧
    pL I < 3 / 2 ∧ 1 + pE I < pL I ∧
    pE I + pR I + D4 (pC I) (pR I) ≤ 7 / 6 ∧
    0 ≤ pR I ∧ pR I ≤ 1 ∧ 0 ≤ D4 (pC I) (pR I) ∧
    0 ≤ R4 (pE I) (pC I) ∧ 2 * area K < 5963 / 1000 := by
  have hL_pos : 0 < pL I := by unfold pL; linarith [I.hk_pos]
  have hdet : (pL I) ^ 2 = 2 + (pE I) ^ 2 + (pF I) ^ 2 := I.hdet
  have hEF : (pE I) ^ 2 + (pF I) ^ 2 ≤ 2 / 9 := I.hEF
  have hE0 : 0 ≤ pE I := I.hE
  have hE1 : pE I < 1 / 2 := by nlinarith [sq_nonneg (pF I)]
  have hF_lo : -(1 / 2 : ℝ) < pF I := by nlinarith [sq_nonneg (pE I)]
  have hF_hi : pF I < 1 / 2 := by nlinarith [sq_nonneg (pE I)]
  have hL_hi : pL I < 3 / 2 := by nlinarith
  have hL_gt_1F : 1 + pF I < pL I := by nlinarith [sq_nonneg (pE I)]
  have hL_gt_1E : 1 + pE I < pL I := by nlinarith [sq_nonneg (pF I)]
  have hC1 : 1 < pC I := by unfold pC; linarith
  have hC2 : pC I < 2 := by unfold pC; linarith
  have ha0 : 0 < a4 (pE I) (pC I) := by unfold a4; linarith
  have hab : a4 (pE I) (pC I) ≤ b4 (pE I) (pC I) := by unfold a4 b4; linarith
  have ha1 : a4 (pE I) (pC I) < 1 := by unfold a4; linarith
  have hb_half : 1 / 2 < b4 (pE I) (pC I) := by unfold b4; linarith
  have hEF_diff : pE I - pF I ≤ 2 / 3 := by
    have hsq : (pE I - pF I) ^ 2 ≤ 4 / 9 := by nlinarith [sq_nonneg (pE I + pF I)]
    nlinarith
  have hsum : pE I + pR I + D4 (pC I) (pR I) ≤ 7 / 6 := by
    unfold D4 pC; linarith
  have hr0 : 0 ≤ pR I := mul_nonneg I.hu (by linarith)
  have hD0 : 0 ≤ D4 (pC I) (pR I) := pD_nonneg I
  have hr1 : pR I ≤ 1 := by unfold D4 at hD0; linarith
  have h2area : 2 * area K < 5963 / 1000 := by
    have h5 := sqrt5_lt
    linarith
  have h4L : 4 * pL I < 5963 / 1000 := by
    have hk := I.hk_le
    unfold pL
    linarith
  have hR0 : 0 ≤ R4 (pE I) (pC I) := by
    have hLC := two_mul_pL_mul_pC I
    unfold R4 Q0_4
    nlinarith
  exact ⟨hE0, le_of_lt hE1, hC1, hC2, ha0, hab, ha1, hb_half, hL_hi, hL_gt_1E,
    hsum, hr0, hr1, hD0, hR0, h2area⟩

/-! ### Section 2: Intermediate Times `t0 ∈ (0, tau)` and `t1 ∈ (tau, 1)` -/

private def frameAlpha {K : Set Pt} (F : MovingFrame K) (t : ℝ) : ℝ :=
  (F.P t 0 0 + F.P t 1 1) / 2

private def frameBeta {K : Set Pt} (F : MovingFrame K) (t : ℝ) : ℝ :=
  (F.P t 1 0 - F.P t 0 1) / 2

private def frameX {K : Set Pt} (F : MovingFrame K) (t : ℝ) : ℝ :=
  (F.P t 1 1 - F.P t 0 0) / 2

private def frameY {K : Set Pt} (F : MovingFrame K) (t : ℝ) : ℝ :=
  -(F.P t 0 1 + F.P t 1 0) / 2

private lemma continuous_frame_entry {K : Set Pt} (F : MovingFrame K) (i j : Fin 2) :
    Continuous (fun t => F.P t i j) := by
  have h1 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i) := continuous_apply i
  have h2 : Continuous (fun v : Fin 2 → ℝ => v j) := continuous_apply j
  exact (h2.comp h1).comp F.cont_P

private lemma frame_hyperboloid {K : Set Pt} (F : MovingFrame K) (hq : qVal K = 4) (t : ℝ) :
    (frameAlpha F t) ^ 2 + (frameBeta F t) ^ 2 = 1 + (frameX F t) ^ 2 + (frameY F t) ^ 2 := by
  have hd : (F.P t).det = 1 := by rw [F.det_P t, hq]; norm_num
  rw [Matrix.det_fin_two] at hd
  unfold frameAlpha frameBeta frameX frameY
  nlinarith

private lemma frame_P_eq {K : Set Pt} (F : MovingFrame K) (t : ℝ) :
    F.P t = !![frameAlpha F t - frameX F t, -frameBeta F t - frameY F t;
               frameBeta F t - frameY F t, frameAlpha F t + frameX F t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameAlpha, frameBeta, frameX, frameY] <;> ring

private lemma frame_alpha_beta_nonneg {K : Set Pt} (I : InterlacedData K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ frameAlpha I.frame t ∧ 0 ≤ frameBeta I.frame t := by
  have hA0 : AVert 0 = (1, 0) := rfl
  have hA1 : AVert 1 = (0, 1) := rfl
  have hA2 : AVert 2 = (-1, 0) := rfl
  have hA3 : AVert 3 = (0, -1) := rfl
  have hp0 : I.frame.p 0 = (1, 0) := by simpa [hA0] using I.hA 0
  have hp1 : I.frame.p 1 = (0, 1) := by simpa [hA1] using I.hA 1
  have hp2 : I.frame.p 2 = (-1, 0) := by simpa [hA2] using I.hA 2
  have hp3 : I.frame.p 3 = (0, -1) := by simpa [hA3] using I.hA 3
  have hp4 : I.frame.p 4 = (1, 0) := by
    have h : (4 : ℝ) = 0 + 4 := by ring
    rw [h, I.frame.periodic_p 0, hp0]
  have hp5 : I.frame.p 5 = (0, 1) := by
    have h : (5 : ℝ) = 1 + 4 := by ring
    rw [h, I.frame.periodic_p 1, hp1]
  have hpt0 : I.frame.p (t + 4) = I.frame.p t := I.frame.periodic_p t
  have hx0 : 0 ≤ (I.frame.p t).1 := by
    have hc := I.frame.ccw 3 (t + 4) 5 (by linarith) (by linarith) (by linarith)
    rw [hp3, hp5, hpt0] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hy0 : 0 ≤ (I.frame.p t).2 := by
    have hc := I.frame.ccw 0 t 2 (by linarith) (by linarith) (by linarith)
    rw [hp0, hp2] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hy1 : 0 ≤ (I.frame.p (t + 1)).2 := by
    have hc := I.frame.ccw 0 (t + 1) 2 (by linarith) (by linarith) (by linarith)
    rw [hp0, hp2] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hx1 : 0 ≤ -(I.frame.p (t + 1)).1 := by
    have hc := I.frame.ccw 1 (t + 1) 3 (by linarith) (by linarith) (by linarith)
    rw [hp1, hp3] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hx2 : 0 ≤ -(I.frame.p (t + 2)).1 := by
    have hc := I.frame.ccw 1 (t + 2) 3 (by linarith) (by linarith) (by linarith)
    rw [hp1, hp3] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hy2 : 0 ≤ -(I.frame.p (t + 2)).2 := by
    have hc := I.frame.ccw 2 (t + 2) 4 (by linarith) (by linarith) (by linarith)
    rw [hp2, hp4] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hy3 : 0 ≤ -(I.frame.p (t + 3)).2 := by
    have hc := I.frame.ccw 2 (t + 3) 4 (by linarith) (by linarith) (by linarith)
    rw [hp2, hp4] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hx3 : 0 ≤ (I.frame.p (t + 3)).1 := by
    have hc := I.frame.ccw 3 (t + 3) 5 (by linarith) (by linarith) (by linarith)
    rw [hp3, hp5] at hc
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc; linarith
  have hf0 := I.frame.eq_frame t 0
  have hf1 := I.frame.eq_frame t 1
  have hf2 := I.frame.eq_frame t 2
  have hf3 := I.frame.eq_frame t 3
  rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, Nat.cast_zero, add_zero, hA0] at hf0
  rw [show ((1 : Fin 4) : ℕ) = 1 from rfl, Nat.cast_one, hA1] at hf1
  rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, Nat.cast_ofNat, hA2] at hf2
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, hA3] at hf3
  rw [hf0] at hx0 hy0
  rw [hf1] at hx1 hy1
  rw [hf2] at hx2 hy2
  rw [hf3] at hx3 hy3
  simp only [Prod.fst_add, Prod.snd_add, matMulPt, mul_one, mul_zero, add_zero, zero_add,
    mul_neg] at hx0 hy0 hx1 hy1 hx2 hy2 hx3 hy3
  unfold frameAlpha frameBeta
  constructor <;> linarith

private lemma exists_frame_time {K : Set Pt} (I : InterlacedData K) (hq : qVal K = 4)
    {tL tR rho sigma : ℝ}
    (htL0 : 0 ≤ tL) (htLR : tL ≤ tR) (htR1 : tR ≤ 1)
    (hrho : 0 < rho) (hunit : rho ^ 2 + sigma ^ 2 = 1)
    (hL_neg : rho * frameBeta I.frame tL - sigma * frameAlpha I.frame tL < 0)
    (hR_pos : 0 < rho * frameBeta I.frame tR - sigma * frameAlpha I.frame tR) :
    ∃ t, tL < t ∧ t < tR ∧ ∃ g x y : ℝ,
      g ^ 2 = 1 + x ^ 2 + y ^ 2 ∧ 1 ≤ g ∧
      I.frame.P t = !![g * rho - x, -g * sigma - y;
                       g * sigma - y, g * rho + x] := by
  let φ : ℝ → ℝ := fun t => rho * frameBeta I.frame t - sigma * frameAlpha I.frame t
  have hα_cont : Continuous (frameAlpha I.frame) :=
    ((continuous_frame_entry I.frame 0 0).add (continuous_frame_entry I.frame 1 1)).div_const 2
  have hβ_cont : Continuous (frameBeta I.frame) :=
    ((continuous_frame_entry I.frame 1 0).sub (continuous_frame_entry I.frame 0 1)).div_const 2
  have hφ_cont : Continuous φ :=
    (continuous_const.mul hβ_cont).sub (continuous_const.mul hα_cont)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ tL) (φ tR) := ⟨le_of_lt hL_neg, le_of_lt hR_pos⟩
  obtain ⟨t, ht_mem, hφt⟩ := intermediate_value_Icc htLR hφ_cont.continuousOn h0_mem
  have htL : tL < t := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
  have htR : t < tR := lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith)
  have hαβ_nn := frame_alpha_beta_nonneg I (le_trans htL0 ht_mem.1) (le_trans ht_mem.2 htR1)
  have hhyp := frame_hyperboloid I.frame hq t
  set x : ℝ := frameX I.frame t
  set y : ℝ := frameY I.frame t
  set g : ℝ := Real.sqrt (1 + x ^ 2 + y ^ 2)
  have hg_sq : g ^ 2 = 1 + x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hg_ge : 1 ≤ g := by
    have hg0 : 0 ≤ g := Real.sqrt_nonneg _
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hratio : rho * frameBeta I.frame t = sigma * frameAlpha I.frame t := by
    dsimp [φ] at hφt; linarith
  have hα_sq : (frameAlpha I.frame t) ^ 2 = (g * rho) ^ 2 := by
    have h1 : (frameAlpha I.frame t) ^ 2 * (rho ^ 2 + sigma ^ 2) =
        ((frameAlpha I.frame t) ^ 2 + (frameBeta I.frame t) ^ 2) * rho ^ 2 := by
      linear_combination -(sigma * frameAlpha I.frame t + rho * frameBeta I.frame t) * hratio
    rw [hunit, mul_one, hhyp, ← hg_sq] at h1
    linarith
  have hgr_pos : 0 < g * rho := mul_pos (by linarith) hrho
  have hα_eq : frameAlpha I.frame t = g * rho := by
    nlinarith [hαβ_nn.1, hgr_pos, hα_sq]
  have hβ_eq : frameBeta I.frame t = g * sigma := by
    have h1 : rho * frameBeta I.frame t = rho * (g * sigma) := by
      rw [hratio, hα_eq]; ring
    exact mul_left_cancel₀ (ne_of_gt hrho) h1
  refine ⟨t, htL, htR, g, x, y, hg_sq, hg_ge, ?_⟩
  rw [frame_P_eq I.frame t, hα_eq, hβ_eq, ← neg_mul]

private lemma exists_time_even {K : Set Pt} (I : InterlacedData K) (hq : qVal K = 4) :
    ∃ t0, 0 < t0 ∧ t0 < I.tau ∧ ∃ g0 x0 y0 : ℝ,
      g0 ^ 2 = 1 + x0 ^ 2 + y0 ^ 2 ∧ 1 ≤ g0 ∧
      I.frame.P t0 = !![g0 * rho0_4 - x0, -g0 * sigma0_4 - y0;
                        g0 * sigma0_4 - y0, g0 * rho0_4 + x0] := by
  have hα0 : frameAlpha I.frame 0 = 1 := by
    simp [frameAlpha, I.hP0]
  have hβ0 : frameBeta I.frame 0 = 0 := by
    simp [frameBeta, I.hP0]
  have hαT : frameAlpha I.frame I.tau = I.k := by
    simp [frameAlpha, I.hPTau]
  have hβT : frameBeta I.frame I.tau = I.k := by
    simp [frameBeta, I.hPTau]
  refine exists_frame_time I hq le_rfl (le_of_lt I.htau0) (le_of_lt I.htau1)
    (by unfold rho0_4; norm_num) (by unfold rho0_4 sigma0_4; norm_num) ?_ ?_
  · rw [hα0, hβ0]; unfold rho0_4 sigma0_4; norm_num
  · rw [hαT, hβT]; unfold rho0_4 sigma0_4; linarith [I.hk_pos]

private lemma exists_time_odd {K : Set Pt} (I : InterlacedData K) (hq : qVal K = 4) :
    ∃ t1, I.tau < t1 ∧ t1 < 1 ∧ ∃ g1 x1 y1 : ℝ,
      g1 ^ 2 = 1 + x1 ^ 2 + y1 ^ 2 ∧ 1 ≤ g1 ∧
      I.frame.P t1 = !![g1 * rho1_4 - x1, -g1 * sigma1_4 - y1;
                        g1 * sigma1_4 - y1, g1 * rho1_4 + x1] := by
  have hP1 : I.frame.P 1 = matJ := by
    have h := I.frame.shift_P 0
    rw [zero_add, I.hP0, Matrix.one_mul] at h
    exact h
  have hαT : frameAlpha I.frame I.tau = I.k := by
    simp [frameAlpha, I.hPTau]
  have hβT : frameBeta I.frame I.tau = I.k := by
    simp [frameBeta, I.hPTau]
  have hα1 : frameAlpha I.frame 1 = 0 := by
    simp [frameAlpha, hP1, matJ]
  have hβ1 : frameBeta I.frame 1 = 1 := by
    simp [frameBeta, hP1, matJ]
  refine exists_frame_time I hq (le_of_lt I.htau0) (le_of_lt I.htau1) le_rfl
    (by unfold rho1_4; norm_num) (by unfold rho1_4 sigma1_4; norm_num) ?_ ?_
  · rw [hαT, hβT]; unfold rho1_4 sigma1_4; linarith [I.hk_pos]
  · rw [hα1, hβ1]; unfold rho1_4 sigma1_4; norm_num

/-! ### Section 3: Linear Inequalities (4.3), (4.4), (4.5) and Upper Bound (4.11) -/

private lemma monotone_of_le_succ {n : ℕ} (f : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, f i.castSucc ≤ f i.succ) : Monotone f := by
  intro a b hab
  have aux : ∀ k : ℕ, ∀ (ha : a.1 + k < n + 1), f a ≤ f ⟨a.1 + k, ha⟩ := by
    intro k
    induction k with
    | zero => intro ha; exact le_of_eq (congrArg f (Fin.ext (by simp)))
    | succ k ih =>
      intro ha
      have hlt : a.1 + k < n := by omega
      have h1 := ih (by omega)
      have h2 := h ⟨a.1 + k, hlt⟩
      exact le_trans h1 (by simpa [Fin.castSucc, Fin.succ, Nat.add_assoc] using h2)
  have hsub : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_of_le hab
  have hb := aux (b.1 - a.1) (by omega)
  have heq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (n + 1)) = b := Fin.ext hsub
  rwa [heq] at hb

private lemma dot2_edge_sub_det2 (z0 z1 u : Pt) :
    dot2 (-rot90 (z1 - z0)) u - det2 z0 z1 = det2 (u - z0) (z1 - z0) := by
  unfold dot2 rot90 det2; simp; ring

private lemma det2_pair_eq_dot2_edge (z0 z1 u : Pt) :
    det2 z0 u + det2 u z1 = dot2 (-rot90 (z1 - z0)) u := by
  unfold dot2 rot90 det2; simp; ring

private def uTime (t0 t1 : ℝ) : Fin 8 → ℝ
  | 0 => t0
  | 1 => t1
  | 2 => t0 + 1
  | 3 => t1 + 1
  | 4 => t0 + 2
  | 5 => t1 + 2
  | 6 => t0 + 3
  | 7 => t1 + 3

private def time16 (tau t0 t1 : ℝ) (i : Fin 16) : ℝ :=
  match i.1 with
  | 0 => 0
  | 1 => t0
  | 2 => tau
  | 3 => t1
  | 4 => 1
  | 5 => t0 + 1
  | 6 => tau + 1
  | 7 => t1 + 1
  | 8 => 2
  | 9 => t0 + 2
  | 10 => tau + 2
  | 11 => t1 + 2
  | 12 => 3
  | 13 => t0 + 3
  | 14 => tau + 3
  | _ => t1 + 3

private lemma sum_fin16_pairs (f : Fin 16 → ℝ) :
    ∑ m : Fin 16, f m =
      ∑ j : Fin 8, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  rw [Fin.sum_univ_eight]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
      (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + 0))))))))))))))) =
    (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) +
    (f 8 + f 9) + (f 10 + f 11) + (f 12 + f 13) + (f 14 + f 15)
  ring

private lemma octTime_monotone {K : Set Pt} (I : InterlacedData K) :
    Monotone (octTime I) := by
  refine monotone_of_le_succ (octTime I) fun i => ?_
  fin_cases i <;> dsimp [octTime] <;> linarith [I.htau0, I.htau1]

private lemma time16_monotone {tau t0 t1 : ℝ}
    (ht0 : 0 < t0) (ht0T : t0 < tau) (hTt1 : tau < t1) (ht1 : t1 < 1) :
    Monotone (time16 tau t0 t1) := by
  refine monotone_of_le_succ (time16 tau t0 t1) fun i => ?_
  fin_cases i <;> simp [time16] <;> linarith

private lemma octTime_lt_uTime_lt_next {K : Set Pt} (I : InterlacedData K)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1)
    (j : Fin 8) :
    octTime I j < uTime t0 t1 j ∧ uTime t0 t1 j < octTimeNext I j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    dsimp [octTime, octTimeNext, uTime]; constructor <;> linarith

private lemma octTime_bounds {K : Set Pt} (I : InterlacedData K) (j : Fin 8) :
    0 ≤ octTime I j ∧ octTimeNext I j ≤ 4 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    dsimp [octTime, octTimeNext]; constructor <;> linarith [I.htau0, I.htau1]

private lemma uTime_bounds {t0 t1 : ℝ}
    (ht0 : 0 < t0) (ht0T : t0 < t1) (ht1 : t1 < 1) (i : Fin 8) :
    0 < uTime t0 t1 i ∧ uTime t0 t1 i < 4 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    dsimp [uTime]; constructor <;> linarith

private lemma slack_nonneg {K : Set Pt} (I : InterlacedData K)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1)
    (j : Fin 8) :
    0 ≤ dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 j)) - octH I j := by
  rw [octN_edge, octH, dot2_edge_sub_det2]
  have hord := octTime_lt_uTime_lt_next I ht0 ht0T hTt1 ht1 j
  have hb := octTime_bounds I j
  have hc := I.frame.ccw (octTime I j) (uTime t0 t1 j) (octTimeNext I j)
    (le_of_lt hord.1) (le_of_lt hord.2) (by linarith)
  rwa [p_octTimeNext] at hc

private lemma offdiag_dot_le {K : Set Pt} (I : InterlacedData K)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1)
    (i j : Fin 8) (hij : i ≠ j) :
    dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 i)) ≤ octH I j := by
  have hsub : dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 i)) - octH I j =
      -det2 (octZ I (j + 1) - octZ I j) (I.frame.p (uTime t0 t1 i) - octZ I j) := by
    rw [octN_edge, octH, dot2_edge_sub_det2, det2_antisymm]
  have hmono := octTime_monotone I
  have hjb := octTime_bounds I j
  have hjord := octTime_lt_uTime_lt_next I ht0 ht0T hTt1 ht1 j
  have hiord := octTime_lt_uTime_lt_next I ht0 ht0T hTt1 ht1 i
  have hib := uTime_bounds ht0 (lt_trans ht0T hTt1) ht1 i
  have hccw_pos : 0 ≤ det2 (octZ I (j + 1) - octZ I j) (I.frame.p (uTime t0 t1 i) - octZ I j) := by
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hij_lt | hji_lt
    · have hi_ne7 : i ≠ 7 := by intro h; subst h; omega
      have hnext_i : octTimeNext I i = octTime I (i + 1) := by simp [octTimeNext, hi_ne7]
      have hi1_le_j : (i + 1 : Fin 8) ≤ j := by
        change (i.1 + 1) % 8 ≤ j.1
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have h1 : uTime t0 t1 i < octTime I j :=
        lt_of_lt_of_le (hnext_i ▸ hiord.2) (hmono hi1_le_j)
      have hc := I.frame.ccw (octTime I j) (octTimeNext I j) (uTime t0 t1 i + 4)
        (le_of_lt (lt_trans hjord.1 hjord.2)) (by linarith) (by linarith)
      rwa [p_octTimeNext, I.frame.periodic_p] at hc
    · have hj_ne7 : j ≠ 7 := by intro h; subst h; omega
      have hnext_j : octTimeNext I j = octTime I (j + 1) := by simp [octTimeNext, hj_ne7]
      have hj1_le_i : (j + 1 : Fin 8) ≤ i := by
        change (j.1 + 1) % 8 ≤ i.1
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have h1 : octTimeNext I j ≤ uTime t0 t1 i := by
        rw [hnext_j]
        exact le_trans (hmono hj1_le_i) (le_of_lt hiord.1)
      have hc := I.frame.ccw (octTime I j) (octTimeNext I j) (uTime t0 t1 i)
        (le_of_lt (lt_trans hjord.1 hjord.2)) h1 (by linarith)
      rwa [p_octTimeNext] at hc
  linarith

private lemma sum_slack_le_area {K : Set Pt} (hK : Body K) (I : InterlacedData K)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1) :
    (∑ j : Fin 8, (dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 j)) - octH I j)) +
      (∑ j : Fin 8, octH I j) ≤ 2 * area K := by
  let s16 := time16 I.tau t0 t1
  have hmono : Monotone s16 := time16_monotone ht0 ht0T hTt1 ht1
  have hspan : ∀ a b : Fin 16, a ≤ b → s16 b ≤ s16 a + 4 := by
    intro a b _
    have h1 : s16 b ≤ s16 15 := hmono (Fin.le_last b)
    have h2 : s16 0 ≤ s16 a := hmono (Fin.zero_le a)
    have h0 : s16 0 = 0 := rfl
    have h15 : s16 15 = t1 + 3 := rfl
    linarith
  have harea16 := two_area_le_of_movingFrame hK I.frame (by norm_num) s16 hmono hspan
  have hpair : ∀ j : Fin 8,
      det2 (I.frame.p (s16 ⟨2 * j.1, by omega⟩)) (I.frame.p (s16 (⟨2 * j.1, by omega⟩ + 1))) +
        det2 (I.frame.p (s16 ⟨2 * j.1 + 1, by omega⟩)) (I.frame.p (s16 (⟨2 * j.1 + 1, by omega⟩ + 1))) =
      (dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 j)) - octH I j) + octH I j := by
    intro j
    have heq : det2 (I.frame.p (s16 ⟨2 * j.1, by omega⟩))
          (I.frame.p (s16 (⟨2 * j.1, by omega⟩ + 1))) +
        det2 (I.frame.p (s16 ⟨2 * j.1 + 1, by omega⟩))
          (I.frame.p (s16 (⟨2 * j.1 + 1, by omega⟩ + 1))) =
        det2 (octZ I j) (I.frame.p (uTime t0 t1 j)) +
          det2 (I.frame.p (uTime t0 t1 j)) (octZ I (j + 1)) := by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    rw [heq, octN_edge, det2_pair_eq_dot2_edge]
    ring
  have hsum_eq : ∑ m : Fin 16, det2 (I.frame.p (s16 m)) (I.frame.p (s16 (m + 1))) =
      (∑ j : Fin 8, (dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 j)) - octH I j)) +
        (∑ j : Fin 8, octH I j) := by
    rw [sum_fin16_pairs, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hpair j
  linarith

private lemma area_le_mVal {K : Set Pt} (hK : Body K) {j : ℕ}
    (V : Fin j → Pt) (hV : ∀ i, V i ∈ K) :
    area (convexHull ℝ (Set.range V)) ≤ mVal j K := by
  refine le_csSup ?_ ⟨V, hV, rfl⟩
  refine ⟨area K, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine area_mono_of_body ?_ hK
  refine convexHull_min ?_ hK.convex
  rintro _ ⟨i, rfl⟩
  exact hq i

private lemma pentagon_ineq {K : Set Pt} (hK : Body K) (I : InterlacedData K)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1)
    (hm5 : mVal 5 K ≤ 279 / 100) :
    dot2 (octN I 8) (I.frame.p (uTime t0 t1 2)) +
      dot2 (octN I 9) (I.frame.p (uTime t0 t1 5)) ≤ 458 / 100 - pR I := by
  let t5 : Fin 5 → ℝ := ![I.tau, t0 + 1, 2, t1 + 2, I.tau + 3]
  have ht5_mono : Monotone t5 := by
    refine monotone_of_le_succ t5 fun i => ?_
    fin_cases i <;> dsimp [t5] <;> linarith
  have ht5_span : ∀ a b : Fin 5, a ≤ b → t5 b ≤ t5 a + 4 := by
    intro a b _
    have h1 : t5 b ≤ t5 4 := ht5_mono (Fin.le_last b)
    have h2 : t5 0 ≤ t5 a := ht5_mono (Fin.zero_le a)
    have h0 : t5 0 = I.tau := rfl
    have h4 : t5 4 = I.tau + 3 := rfl
    linarith
  let V5 : Fin 5 → Pt := fun i => I.frame.p (t5 i)
  have hccw : ∀ a b c : Fin 5, a < b → b < c → 0 ≤ det2 (V5 b - V5 a) (V5 c - V5 a) :=
    fun a b c hab hbc =>
      I.frame.ccw (t5 a) (t5 b) (t5 c) (ht5_mono (le_of_lt hab))
        (ht5_mono (le_of_lt hbc)) (ht5_span a c (le_of_lt (lt_trans hab hbc)))
  have harea := area_ccw_polygon (by norm_num) V5 hccw
  have hm := area_le_mVal hK V5 (fun i => I.frame.mem_K (t5 i))
  have hshoelace : ∑ i : Fin 5, det2 (V5 i) (V5 (i + 1)) =
      dot2 (octN I 8) (I.frame.p (uTime t0 t1 2)) +
        dot2 (octN I 9) (I.frame.p (uTime t0 t1 5)) + (1 + pR I) := by
    rw [Fin.sum_univ_five]
    have hV0 : V5 0 = octZ I 1 := rfl
    have hV1 : V5 1 = I.frame.p (uTime t0 t1 2) := rfl
    have hV2 : V5 2 = octZ I 4 := rfl
    have hV3 : V5 3 = I.frame.p (uTime t0 t1 5) := rfl
    have hV4 : V5 4 = octZ I 7 := rfl
    change det2 (V5 0) (V5 1) + det2 (V5 1) (V5 2) + det2 (V5 2) (V5 3) +
        det2 (V5 3) (V5 4) + det2 (V5 4) (V5 0) = _
    rw [hV0, hV1, hV2, hV3, hV4, det2_octZ7_octZ1]
    have h8 := det2_pair_eq_dot2_edge (octZ I 1) (octZ I 4) (I.frame.p (uTime t0 t1 2))
    have h9 := det2_pair_eq_dot2_edge (octZ I 4) (octZ I 7) (I.frame.p (uTime t0 t1 5))
    change _ = dot2 (-rot90 (octZ I 4 - octZ I 1)) (I.frame.p (uTime t0 t1 2)) +
      dot2 (-rot90 (octZ I 7 - octZ I 4)) (I.frame.p (uTime t0 t1 5)) + (1 + pR I)
    linarith
  linarith

private lemma corner_det2_alg (a b X1 X7 x0 y0 x7 y7 : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    det2 (((1, 0) - (x7, y7)) + (1 + y7 / a) • ((1, 0) - (X7, -a)))
         (((x0, y0) - (1, 0)) + (1 - y0 / b) • ((X1, b) - (1, 0))) =
      ((1 - X7) * b - a * (X1 - 1)) -
        (a / b) * ((x0 - 1) * b - y0 * (X1 - 1)) -
        (b / a) * ((x7 - X7) * a - (y7 + a) * (1 - X7)) := by
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [ha, hb]
  ring

private lemma corner_ineq_lt_one {K : Set Pt} (I : InterlacedData K)
    (harea : area K ≤ 4 * Real.sqrt 5 / 3)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1)
    (hb1 : b4 (pE I) (pC I) < 1) :
    (1 - 2 * pE I) * (dot2 (octN I 0) (I.frame.p (uTime t0 t1 0)) - octH I 0) +
      (dot2 (octN I 7) (I.frame.p (uTime t0 t1 7)) - octH I 7) ≤ D4 (pC I) (pR I) := by
  have hbds := param_bounds I harea
  rcases hbds with ⟨hE0, _, _, _, ha0, hab, ha1, hb_half, _, hL_gt_1E, _, _, _, _, _, _⟩
  set a := a4 (pE I) (pC I)
  set b := b4 (pE I) (pC I)
  set X1 := I.u + pL I - a
  set X7 := I.u + pL I - b
  set U0 := I.frame.p (uTime t0 t1 0)
  set U7 := I.frame.p (uTime t0 t1 7)
  set s0 := dot2 (octN I 0) U0 - octH I 0
  set s7 := dot2 (octN I 7) U7 - octH I 7
  have hZ0 := octZ_0 I
  have hZ1 : octZ I 1 = (X1, b) := octZ_1 I
  have hZ2 := octZ_2 I
  have hZ6 := octZ_6 I
  have hZ7 : octZ I 7 = (X7, -a) := octZ_7 I
  have hs0_nn : 0 ≤ s0 := slack_nonneg I ht0 ht0T hTt1 ht1 0
  have hs7_nn : 0 ≤ s7 := slack_nonneg I ht0 ht0T hTt1 ht1 7
  have hs0_eq : s0 = (U0.1 - 1) * b - U0.2 * (X1 - 1) := by
    change dot2 (octN I ⟨(0 : Fin 8).1, by omega⟩) U0 - octH I 0 = _
    rw [octN_edge, octH, dot2_edge_sub_det2]
    change det2 (U0 - octZ I 0) (octZ I 1 - octZ I 0) = _
    rw [hZ0, hZ1]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hs7_eq : s7 = (U7.1 - X7) * a - (U7.2 + a) * (1 - X7) := by
    change dot2 (octN I ⟨(7 : Fin 8).1, by omega⟩) U7 - octH I 7 = _
    rw [octN_edge, octH, dot2_edge_sub_det2]
    change det2 (U7 - octZ I 7) (octZ I 0 - octZ I 7) = _
    rw [hZ0, hZ7]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hU0_le_b : U0.2 ≤ b := by
    have hB := I.frame.ccw t0 I.tau 1 (le_of_lt ht0T) (le_of_lt I.htau1) (by linarith)
    change 0 ≤ det2 (octZ I 1 - U0) (octZ I 2 - U0) at hB
    rw [hZ1, hZ2] at hB
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hB
    have hcomb : (1 - b) * s0 + b * ((X1 - U0.1) * (1 - U0.2) - (b - U0.2) * (0 - U0.1)) =
        (X1 + b - 1) * (b - U0.2) := by
      rw [hs0_eq]; ring
    have hpos : 0 < X1 + b - 1 := by
      have hba : b - a = pE I := by unfold a b a4 b4; ring
      have : X1 + b - 1 = I.u + pL I + pE I - 1 := by simp only [X1]; linarith
      linarith [I.hu]
    have hprod : 0 ≤ (X1 + b - 1) * (b - U0.2) := by
      have h1 : 0 ≤ (1 - b) * s0 := mul_nonneg (by linarith) hs0_nn
      have h2 : 0 ≤ b * ((X1 - U0.1) * (1 - U0.2) - (b - U0.2) * (0 - U0.1)) :=
        mul_nonneg (by linarith) hB
      linarith
    have hdiff : 0 ≤ b - U0.2 := nonneg_of_mul_nonneg_right hprod hpos
    linarith
  have hU7_ge_neg_a : 0 ≤ a + U7.2 := by
    have hC := I.frame.ccw 3 (I.tau + 3) (t1 + 3)
      (by linarith [I.htau0]) (by linarith) (by linarith)
    change 0 ≤ det2 (octZ I 7 - octZ I 6) (U7 - octZ I 6) at hC
    rw [hZ6, hZ7] at hC
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hC
    have hcomb : a * ((X7 - 0) * (U7.2 - -1) - (-a - -1) * (U7.1 - 0)) + (1 - a) * s7 =
        (X7 + a - 1) * (a + U7.2) := by
      rw [hs7_eq]; ring
    have hpos : 0 < X7 + a - 1 := by
      have hba : b - a = pE I := by unfold a b a4 b4; ring
      have : X7 + a - 1 = I.u + pL I - pE I - 1 := by simp only [X7]; linarith
      linarith [I.hu]
    have hprod : 0 ≤ (X7 + a - 1) * (a + U7.2) := by
      have h1 : 0 ≤ a * ((X7 - 0) * (U7.2 - -1) - (-a - -1) * (U7.1 - 0)) :=
        mul_nonneg (le_of_lt ha0) hC
      have h2 : 0 ≤ (1 - a) * s7 := mul_nonneg (by linarith) hs7_nn
      linarith
    exact nonneg_of_mul_nonneg_right hprod hpos
  have hp4 : I.frame.p 4 = octZ I 0 := by
    have h4 : (4 : ℝ) = 0 + 4 := by ring
    rw [h4, I.frame.periodic_p 0]; rfl
  have hp4t0 : I.frame.p (t0 + 4) = U0 := I.frame.periodic_p t0
  have hp4T : I.frame.p (I.tau + 4) = octZ I 1 := I.frame.periodic_p I.tau
  have hU7_def : I.frame.p (t1 + 3) = U7 := rfl
  have hZ7_def : I.frame.p (I.tau + 3) = octZ I 7 := rfl
  have hv7v0 : 0 ≤ det2 (octZ I 0 - U7) (U0 - octZ I 0) := by
    have hc := I.frame.ccw (t1 + 3) 4 (t0 + 4) (by linarith) (by linarith) (by linarith)
    rw [hp4, hp4t0, hU7_def] at hc
    have hid : det2 (octZ I 0 - U7) (U0 - U7) = det2 (octZ I 0 - U7) (U0 - octZ I 0) := by
      unfold det2; simp; ring
    rwa [hid] at hc
  have hv7w0 : 0 ≤ det2 (octZ I 0 - U7) (octZ I 1 - octZ I 0) := by
    have hc := I.frame.ccw (t1 + 3) 4 (I.tau + 4) (by linarith) (by linarith) (by linarith)
    rw [hp4, hp4T, hU7_def] at hc
    have hid : det2 (octZ I 0 - U7) (octZ I 1 - U7) = det2 (octZ I 0 - U7) (octZ I 1 - octZ I 0) := by
      unfold det2; simp; ring
    rwa [hid] at hc
  have hw7v0 : 0 ≤ det2 (octZ I 0 - octZ I 7) (U0 - octZ I 0) := by
    have hc := I.frame.ccw (I.tau + 3) 4 (t0 + 4) (by linarith) (by linarith) (by linarith)
    rw [hp4, hp4t0, hZ7_def] at hc
    have hid : det2 (octZ I 0 - octZ I 7) (U0 - octZ I 7) =
        det2 (octZ I 0 - octZ I 7) (U0 - octZ I 0) := by
      unfold det2; simp; ring
    rwa [hid] at hc
  have hw7w0 : 0 ≤ det2 (octZ I 0 - octZ I 7) (octZ I 1 - octZ I 0) := by
    rw [det2_corner]; exact pD_nonneg I
  set lam7 : ℝ := 1 + U7.2 / a
  set lam0 : ℝ := 1 - U0.2 / b
  have hb_pos : 0 < b := lt_of_lt_of_le ha0 hab
  have hlam7 : 0 ≤ lam7 := by
    have : lam7 = (a + U7.2) / a := by simp only [lam7]; field_simp [ne_of_gt ha0]
    rw [this]; exact div_nonneg hU7_ge_neg_a (le_of_lt ha0)
  have hlam0 : 0 ≤ lam0 := by
    have : lam0 = (b - U0.2) / b := by simp only [lam0]; field_simp [ne_of_gt hb_pos]
    rw [this]; exact div_nonneg (by linarith) (le_of_lt hb_pos)
  let P : Pt := (octZ I 0 - U7) + lam7 • (octZ I 0 - octZ I 7)
  let Q : Pt := (U0 - octZ I 0) + lam0 • (octZ I 1 - octZ I 0)
  have hPQ_nn : 0 ≤ det2 P Q := by
    simp only [P, Q, det2_add_left, det2_add_right, det2_smul_left, det2_smul_right]
    have h1 : 0 ≤ lam0 * det2 (octZ I 0 - U7) (octZ I 1 - octZ I 0) := mul_nonneg hlam0 hv7w0
    have h2 : 0 ≤ lam7 * det2 (octZ I 0 - octZ I 7) (U0 - octZ I 0) := mul_nonneg hlam7 hw7v0
    have h3 : 0 ≤ lam7 * (lam0 * det2 (octZ I 0 - octZ I 7) (octZ I 1 - octZ I 0)) :=
      mul_nonneg hlam7 (mul_nonneg hlam0 hw7w0)
    linarith
  have hD_eq : D4 (pC I) (pR I) = (1 - X7) * b - a * (X1 - 1) := by
    rw [← det2_corner, hZ0, hZ1, hZ7]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hPQ_eq : det2 P Q = D4 (pC I) (pR I) - (a / b) * s0 - (b / a) * s7 := by
    have halg := corner_det2_alg a b X1 X7 U0.1 U0.2 U7.1 U7.2 (ne_of_gt ha0) (ne_of_gt hb_pos)
    have hP : P = ((1, 0) - (U7.1, U7.2)) + (1 + U7.2 / a) • ((1, 0) - (X7, -a)) := by
      simp only [P, lam7, hZ0, hZ7, Prod.mk.eta]
    have hQ : Q = ((U0.1, U0.2) - (1, 0)) + (1 - U0.2 / b) • ((X1, b) - (1, 0)) := by
      simp only [Q, lam0, hZ0, hZ1, Prod.mk.eta]
    rw [hP, hQ, halg, ← hD_eq, ← hs0_eq, ← hs7_eq]
  have hcoef0 : 1 - 2 * pE I ≤ a / b := by
    have hba : b - a = pE I := by unfold a b a4 b4; ring
    have hEb : 0 ≤ pE I * (2 * b - 1) := mul_nonneg hE0 (by linarith)
    rw [le_div_iff₀ hb_pos]
    linarith
  have hcoef7 : 1 ≤ b / a := (one_le_div ha0).mpr hab
  have hle0 : (1 - 2 * pE I) * s0 ≤ (a / b) * s0 := mul_le_mul_of_nonneg_right hcoef0 hs0_nn
  have hle7 : 1 * s7 ≤ (b / a) * s7 := mul_le_mul_of_nonneg_right hcoef7 hs7_nn
  linarith

private lemma corner_ineq_ge_one {K : Set Pt} (hK : Body K) (I : InterlacedData K)
    (harea : area K ≤ 4 * Real.sqrt 5 / 3)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1)
    (hb1 : 1 ≤ b4 (pE I) (pC I)) :
    (1 - 2 * pE I) * (dot2 (octN I 0) (I.frame.p (uTime t0 t1 0)) - octH I 0) +
      (dot2 (octN I 7) (I.frame.p (uTime t0 t1 7)) - octH I 7) ≤ D4 (pC I) (pR I) := by
  have hbds := param_bounds I harea
  rcases hbds with ⟨hE0, _, hC1, _, _, _, _, _, hL_hi, _, _, _, _, _, _, h2area⟩
  set s : Fin 8 → ℝ := fun j => dot2 (octN I ⟨j.1, by omega⟩) (I.frame.p (uTime t0 t1 j)) - octH I j
  have hs_nn : ∀ j : Fin 8, 0 ≤ s j := fun j => slack_nonneg I ht0 ht0T hTt1 ht1 j
  have hsum_h : ∑ j : Fin 8, octH I j = 4 * pL I := by
    have hQpos : 0 < Q0_4 (pC I) := by unfold Q0_4; linarith
    have h1 : Q0_4 (pC I) * ∑ j : Fin 8, octH I j = Q0_4 (pC I) * (4 * pL I) := by
      rw [Finset.mul_sum]
      simp_rw [Q0_mul_octH]
      rw [sum_Qh4, ← two_mul_pL_mul_pC]
      unfold Q0_4; ring
    exact mul_left_cancel₀ (ne_of_gt hQpos) h1
  have hsum_s_le : ∑ j : Fin 8, s j ≤ 5963 / 1000 - 4 * pL I := by
    have h := sum_slack_le_area hK I ht0 ht0T hTt1 ht1
    linarith
  have h07_le_sum : s 0 + s 7 ≤ ∑ j : Fin 8, s j := by
    rw [Fin.sum_univ_eight]
    linarith [hs_nn 1, hs_nn 2, hs_nn 3, hs_nn 4, hs_nn 5, hs_nn 6]
  have hD_ge : 4 * pC I * (3 / 2 - pL I) ≤ D4 (pC I) (pR I) := by
    have hLC := pL_mul_pC_eq_ab I
    have huE : 0 ≤ pL I - 1 - I.u - pE I := by unfold pL pE; linarith [I.huE]
    have hid : D4 (pC I) (pR I) - 4 * pC I * (3 / 2 - pL I) =
        pC I * (pL I - 1 - I.u - pE I) + 2 * (1 - a4 (pE I) (pC I)) ^ 2 +
          4 * b4 (pE I) (pC I) * (b4 (pE I) (pC I) - 1) := by
      unfold D4 pR
      have hab : a4 (pE I) (pC I) + b4 (pE I) (pC I) = pC I := by unfold a4 b4; ring
      have hba : b4 (pE I) (pC I) - a4 (pE I) (pC I) = pE I := by unfold a4 b4; ring
      nlinarith
    have h1 : 0 ≤ pC I * (pL I - 1 - I.u - pE I) := mul_nonneg (by linarith) huE
    have h2 : 0 ≤ 2 * (1 - a4 (pE I) (pC I)) ^ 2 := by positivity
    have h3 : 0 ≤ 4 * b4 (pE I) (pC I) * (b4 (pE I) (pC I) - 1) := by nlinarith
    linarith
  have h4C : 5963 / 1000 - 4 * pL I ≤ 4 * pC I * (3 / 2 - pL I) := by nlinarith
  have h12E : (1 - 2 * pE I) * s 0 + s 7 ≤ s 0 + s 7 := by nlinarith [hs_nn 0]
  exact le_trans h12E (le_trans h07_le_sum (le_trans hsum_s_le (le_trans h4C hD_ge)))

private lemma corner_ineq {K : Set Pt} (hK : Body K) (I : InterlacedData K)
    (harea : area K ≤ 4 * Real.sqrt 5 / 3)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1) :
    (1 - 2 * pE I) * (dot2 (octN I 0) (I.frame.p (uTime t0 t1 0)) - octH I 0) +
      (dot2 (octN I 7) (I.frame.p (uTime t0 t1 7)) - octH I 7) ≤ D4 (pC I) (pR I) := by
  by_cases hb : b4 (pE I) (pC I) < 1
  · exact corner_ineq_lt_one I harea ht0 ht0T hTt1 ht1 hb
  · exact corner_ineq_ge_one hK I harea ht0 ht0T hTt1 ht1 (not_lt.mp hb)

private lemma dot2_sum_left {ι : Type*} (s : Finset ι) (v : ι → Pt) (u : Pt) :
    dot2 (∑ i ∈ s, v i) u = ∑ i ∈ s, dot2 (v i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot2]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, dot2_add_left, ih, Finset.sum_insert hat]

private lemma dot2_ite_smul {P : Prop} [Decidable P] (c : ℝ) (v u : Pt) :
    dot2 (if P then c • v else 0) u = if P then c * dot2 v u else 0 := by
  split_ifs
  · exact dot2_smul_left c v u
  · simp [dot2]

private lemma upper_bound_L_val4 {K : Set Pt} (hK : Body K) (I : InterlacedData K)
    (harea : area K ≤ 4 * Real.sqrt 5 / 3) (hm5 : mVal 5 K ≤ 279 / 100)
    {t0 t1 : ℝ} (ht0 : 0 < t0) (ht0T : t0 < I.tau) (hTt1 : I.tau < t1) (ht1 : t1 < 1) :
    L_val4 (pE I) (pC I) (pR I) (fun j => I.frame.p (uTime t0 t1 j)) ≤
      P_bound4 (pE I) (pC I) (pR I) := by
  have hbds := param_bounds I harea
  rcases hbds with ⟨hE0, _, hC1, _, _, _, _, _, _, _, hS, hr0, _, hD0, _, h2area⟩
  have hQpos : 0 < Q0_4 (pC I) := by unfold Q0_4; linarith
  have hsigns := simplex_signs4 hE0 hr0 hD0 rfl hS
  rcases hsigns with ⟨hmu, htheta, hnu, hw_off, hw_diag⟩
  set U : Fin 8 → Pt := fun j => I.frame.p (uTime t0 t1 j)
  set s : Fin 8 → ℝ := fun j => dot2 (octN I ⟨j.1, by omega⟩) (U j) - octH I j
  set Qs : Fin 8 → ℝ := fun j => Q0_4 (pC I) * s j
  have hQs_nn : ∀ j : Fin 8, 0 ≤ Qs j := fun j =>
    mul_nonneg (le_of_lt hQpos) (slack_nonneg I ht0 ht0T hTt1 ht1 j)
  have hQs_eq : ∀ j : Fin 8,
      dot2 (Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) (U j) = Qh4 (pE I) (pC I) (pR I) j + Qs j := by
    intro j
    rw [← Q0_smul_octN, dot2_smul_left, ← Q0_mul_octH]
    simp only [Qs, s]; ring
  have hQoff : ∀ i j : Fin 8, i ≠ j →
      dot2 (Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) (U i) ≤ Qh4 (pE I) (pC I) (pR I) j := by
    intro i j hij
    rw [← Q0_smul_octN, dot2_smul_left, ← Q0_mul_octH]
    exact mul_le_mul_of_nonneg_left (offdiag_dot_le I ht0 ht0T hTt1 ht1 i j hij) (le_of_lt hQpos)
  have hL_expand : L_val4 (pE I) (pC I) (pR I) U =
      (∑ i : Fin 8, ∑ j : Fin 8,
          w4 (pE I) (pC I) (pR I) i j * dot2 (Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) (U i)) +
        nu4 (pE I) (pC I) (pR I) *
          (dot2 (Qn4 (pE I) (pC I) (pR I) 8) (U 2) + dot2 (Qn4 (pE I) (pC I) (pR I) 9) (U 5)) := by
    unfold L_val4 dVec4
    have hterm : ∀ i : Fin 8,
        dot2 ((∑ j : Fin 8, w4 (pE I) (pC I) (pR I) i j • Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) +
          (if i = 2 then nu4 (pE I) (pC I) (pR I) • Qn4 (pE I) (pC I) (pR I) 8 else 0) +
          (if i = 5 then nu4 (pE I) (pC I) (pR I) • Qn4 (pE I) (pC I) (pR I) 9 else 0)) (U i) =
        (∑ j : Fin 8, w4 (pE I) (pC I) (pR I) i j *
            dot2 (Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) (U i)) +
          (if i = 2 then nu4 (pE I) (pC I) (pR I) * dot2 (Qn4 (pE I) (pC I) (pR I) 8) (U i) else 0) +
          (if i = 5 then nu4 (pE I) (pC I) (pR I) * dot2 (Qn4 (pE I) (pC I) (pR I) 9) (U i) else 0) := by
      intro i
      rw [dot2_add_left, dot2_add_left, dot2_sum_left, dot2_ite_smul, dot2_ite_smul]
      simp_rw [dot2_smul_left]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hrow : ∀ i : Fin 8,
      ∑ j : Fin 8, w4 (pE I) (pC I) (pR I) i j * dot2 (Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) (U i) ≤
        (∑ j : Fin 8, w4 (pE I) (pC I) (pR I) i j * Qh4 (pE I) (pC I) (pR I) j) +
          w4 (pE I) (pC I) (pR I) i i * Qs i := by
    intro i
    have hsplit : (∑ j : Fin 8, w4 (pE I) (pC I) (pR I) i j * Qh4 (pE I) (pC I) (pR I) j) +
        w4 (pE I) (pC I) (pR I) i i * Qs i =
        ∑ j : Fin 8, (w4 (pE I) (pC I) (pR I) i j * Qh4 (pE I) (pC I) (pR I) j +
          if j = i then w4 (pE I) (pC I) (pR I) i i * Qs i else 0) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : j = i
    · subst hij
      simp only [ite_true, hQs_eq]
      ring_nf; exact le_rfl
    · simp only [hij, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (hQoff i j (Ne.symm hij)) (hw_off i j (Ne.symm hij))
  have hsum_rows : ∑ i : Fin 8, ∑ j : Fin 8,
      w4 (pE I) (pC I) (pR I) i j * dot2 (Qn4 (pE I) (pC I) (pR I) ⟨j.1, by omega⟩) (U i) ≤
      (∑ i : Fin 8, ∑ j : Fin 8, w4 (pE I) (pC I) (pR I) i j * Qh4 (pE I) (pC I) (pR I) j) +
        ∑ i : Fin 8, w4 (pE I) (pC I) (pR I) i i * Qs i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hrow i
  have hdiag : ∑ i : Fin 8, w4 (pE I) (pC I) (pR I) i i * Qs i ≤
      mu4 (pE I) (pC I) (pR I) * (∑ i : Fin 8, Qs i) +
        theta4 (pE I) (pC I) (pR I) * (∑ i : Fin 8, gamma4 (pE I) i * Qs i) := by
    have hstep : ∑ i : Fin 8, w4 (pE I) (pC I) (pR I) i i * Qs i ≤
        ∑ i : Fin 8, (mu4 (pE I) (pC I) (pR I) + gamma4 (pE I) i * theta4 (pE I) (pC I) (pR I)) * Qs i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw_diag i) (hQs_nn i)
    have hrew : ∑ i : Fin 8,
        (mu4 (pE I) (pC I) (pR I) + gamma4 (pE I) i * theta4 (pE I) (pC I) (pR I)) * Qs i =
        mu4 (pE I) (pC I) (pR I) * (∑ i : Fin 8, Qs i) +
          theta4 (pE I) (pC I) (pR I) * (∑ i : Fin 8, gamma4 (pE I) i * Qs i) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have hQs_sum_le : ∑ i : Fin 8, Qs i ≤ R4 (pE I) (pC I) := by
    have h16 := sum_slack_le_area hK I ht0 ht0T hTt1 ht1
    have hmul := mul_le_mul_of_nonneg_left h16 (le_of_lt hQpos)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
    simp_rw [Q0_mul_octH] at hmul
    rw [sum_Qh4] at hmul
    unfold R4
    have hlt : Q0_4 (pC I) * (2 * area K) ≤ (5963 / 1000 : ℝ) * Q0_4 (pC I) := by nlinarith
    linarith
  have hQcorner : ∑ i : Fin 8, gamma4 (pE I) i * Qs i ≤ Q0_4 (pC I) * D4 (pC I) (pR I) := by
    have hsum_g : ∑ i : Fin 8, gamma4 (pE I) i * Qs i =
        Q0_4 (pC I) * ((1 - 2 * pE I) * s 0 + s 7) := by
      rw [Fin.sum_univ_eight]
      simp only [gamma4, Qs]
      ring
    rw [hsum_g]
    exact mul_le_mul_of_nonneg_left (corner_ineq hK I harea ht0 ht0T hTt1 ht1) (le_of_lt hQpos)
  have hQpent : dot2 (Qn4 (pE I) (pC I) (pR I) 8) (U 2) +
      dot2 (Qn4 (pE I) (pC I) (pR I) 9) (U 5) ≤ Q0_4 (pC I) * (458 / 100 - pR I) := by
    rw [← Q0_smul_octN I 8, ← Q0_smul_octN I 9, dot2_smul_left, dot2_smul_left, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pentagon_ineq hK I ht0 ht0T hTt1 ht1 hm5) (le_of_lt hQpos)
  have h1 := mul_le_mul_of_nonneg_left hQs_sum_le hmu
  have h2 := mul_le_mul_of_nonneg_left hQcorner htheta
  have h3 := mul_le_mul_of_nonneg_left hQpent hnu
  unfold P_bound4
  linarith

/-! ### Section 4: Proposition 4.2 -/

theorem prop_4_2_interlaced {K : Set Pt} (hK : Body K)
    (hq : qVal K = 4) (harea : area K ≤ 4 * Real.sqrt 5 / 3)
    (I : InterlacedData K) :
    (279 / 100 : ℝ) < mVal 5 K := by
  by_contra hle
  push Not at hle
  obtain ⟨t0, ht0, ht0T, g0, x0, y0, hg0_sq, hg0_ge, hP0⟩ := exists_time_even I hq
  obtain ⟨t1, hTt1, ht1, g1, x1, y1, hg1_sq, hg1_ge, hP1⟩ := exists_time_odd I hq
  have hbds := param_bounds I harea
  rcases hbds with ⟨hE0, hE1, hC1, hC2, _, _, _, _, _, _, _, hr0, hr1, hD0, hR0, _⟩
  let U : Fin 8 → Pt := fun j => I.frame.p (uTime t0 t1 j)
  have hUpper : L_val4 (pE I) (pC I) (pR I) U ≤ P_bound4 (pE I) (pC I) (pR I) :=
    upper_bound_L_val4 hK I harea hle ht0 ht0T hTt1 ht1
  have hU_even : ∀ i : Fin 4, U ⟨2 * i.1, by omega⟩ =
      I.frame.c t0 + matMulPt (I.frame.P t0) (AVert i) := by
    intro i
    have ht : uTime t0 t1 ⟨2 * i.1, by omega⟩ = t0 + (i : ℕ) := by
      fin_cases i <;> simp [uTime]
    simp only [U, ht]
    exact I.frame.eq_frame t0 i
  have hU_odd : ∀ i : Fin 4, U ⟨2 * i.1 + 1, by omega⟩ =
      I.frame.c t1 + matMulPt (I.frame.P t1) (AVert i) := by
    intro i
    have ht : uTime t0 t1 ⟨2 * i.1 + 1, by omega⟩ = t1 + (i : ℕ) := by
      fin_cases i <;> simp [uTime]
    simp only [U, ht]
    exact I.frame.eq_frame t1 i
  have hLower0 : ∑ i : Fin 4,
      dot2 (dVec4 (pE I) (pC I) (pR I) ⟨2 * i.1, by omega⟩) (U ⟨2 * i.1, by omega⟩) =
      T0_4 (pE I) (pC I) (pR I) * g0 + B0_4 (pE I) (pC I) (pR I) * x0 + N0_4 (pE I) (pC I) (pR I) * y0 := by
    simp_rw [hU_even]
    exact lower_repr4_even (pE I) (pC I) (pR I) g0 x0 y0 (I.frame.c t0) (I.frame.P t0) hP0
  have hLower1 : ∑ i : Fin 4,
      dot2 (dVec4 (pE I) (pC I) (pR I) ⟨2 * i.1 + 1, by omega⟩) (U ⟨2 * i.1 + 1, by omega⟩) =
      T1_4 (pE I) (pC I) (pR I) * g1 + B1_4 (pE I) (pC I) (pR I) * x1 + N1_4 (pE I) (pC I) (pR I) * y1 := by
    simp_rw [hU_odd]
    exact lower_repr4_odd (pE I) (pC I) (pR I) g1 x1 y1 (I.frame.c t1) (I.frame.P t1) hP1
  exact polycert4_contradiction (pE I) (pC I) (pR I) (D4 (pC I) (pR I)) (R4 (pE I) (pC I))
    hE0 hE1 (le_of_lt hC1) (le_of_lt hC2) hr0 hr1 hD0 rfl hR0
    (by unfold R4 Q0_4; ring)
    g0 x0 y0 g1 x1 y1 hg0_sq hg0_ge hg1_sq hg1_ge U hUpper hLower0 hLower1

private def time8 (s tau : ℝ) : Fin 8 → ℝ
  | 0 => s
  | 1 => s + tau
  | 2 => s + 1
  | 3 => s + 1 + tau
  | 4 => s + 2
  | 5 => s + 2 + tau
  | 6 => s + 3
  | 7 => s + 3 + tau

private lemma shoelace8_le_two_area {K : Set Pt} (hK : Body K) (F : MovingFrame K)
    (s tau : ℝ) (htau0 : 0 < tau) (htau1 : tau < 1) :
    shoelace8 F.p s tau ≤ 2 * area K := by
  let s8 := time8 s tau
  have hmono : Monotone s8 := by
    refine monotone_of_le_succ s8 fun i => ?_
    fin_cases i <;> dsimp [s8, time8] <;> linarith
  have hspan : ∀ a b : Fin 8, a ≤ b → s8 b ≤ s8 a + 4 := by
    intro a b _
    have h1 : s8 b ≤ s8 7 := hmono (Fin.le_last b)
    have h2 : s8 0 ≤ s8 a := hmono (Fin.zero_le a)
    have h0 : s8 0 = s := rfl
    have h7 : s8 7 = s + 3 + tau := rfl
    linarith
  have hle := two_area_le_of_movingFrame hK F (by norm_num) s8 hmono hspan
  have hsum : ∑ i : Fin 8, det2 (F.p (s8 i)) (F.p (s8 (i + 1))) = shoelace8 F.p s tau := by
    unfold shoelace8
    rw [Fin.sum_univ_eight, Fin.sum_univ_four]
    have hs0 : s8 0 = s := rfl
    have hs1 : s8 1 = s + tau := rfl
    have hs2 : s8 2 = s + 1 := rfl
    have hs3 : s8 3 = s + 1 + tau := rfl
    have hs4 : s8 4 = s + 2 := rfl
    have hs5 : s8 5 = s + 2 + tau := rfl
    have hs6 : s8 6 = s + 3 := rfl
    have hs7 : s8 7 = s + 3 + tau := rfl
    change det2 (F.p (s8 0)) (F.p (s8 1)) + det2 (F.p (s8 1)) (F.p (s8 2)) +
        det2 (F.p (s8 2)) (F.p (s8 3)) + det2 (F.p (s8 3)) (F.p (s8 4)) +
        det2 (F.p (s8 4)) (F.p (s8 5)) + det2 (F.p (s8 5)) (F.p (s8 6)) +
        det2 (F.p (s8 6)) (F.p (s8 7)) + det2 (F.p (s8 7)) (F.p (s8 0)) = _
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
    have h11 : s + 1 + (1 : ℝ) = s + 2 := by ring
    have h21 : s + 2 + (1 : ℝ) = s + 3 := by ring
    have h31 : s + 3 + (1 : ℝ) = s + 4 := by ring
    rw [h11, h21, h31, F.periodic_p s]
    ring
  linarith

theorem prop_4_2 {K : Set Pt} (hK : Body K)
    (hq : qVal K = 4) (harea : area K ≤ 4 * Real.sqrt 5 / 3)
    (F : MovingFrame K) :
    (279 / 100 : ℝ) < mVal 5 K := by
  have h_aff_inv : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Pt), |M.det| = 1 →
      area ((fun x => b + matMulPt M x) '' K) = area K ∧
      qVal ((fun x => b + matMulPt M x) '' K) = qVal K := by
    intro M b hM
    have hMne : M.det ≠ 0 := abs_ne_zero.mp (by rw [hM]; norm_num)
    have hfun : (fun x => b + matMulPt M x) = affMap M b := rfl
    rw [hfun, area_affMap, qVal_affMap hMne b K, hM, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  obtain ⟨M, b, hM, ⟨I⟩⟩ :=
    exists_interlaced_of_frame K F hq harea h_aff_inv (shoelace8_le_two_area hK F)
  have hMne : M.det ≠ 0 := abs_ne_zero.mp (by rw [hM]; norm_num)
  let K' : Set Pt := affMap M b '' K
  have hK' : Body K' := hK.image_affMap hMne b
  have hq' : qVal K' = 4 := by
    rw [qVal_affMap hMne b K, hM, one_mul, hq]
  have harea' : area K' ≤ 4 * Real.sqrt 5 / 3 := by
    rw [area_affMap, hM, one_mul]
    exact harea
  have hm' : (279 / 100 : ℝ) < mVal 5 K' := prop_4_2_interlaced hK' hq' harea' I
  rwa [mVal_affMap 5 hMne b K, hM, one_mul] at hm'

private def smulMovingFrame {K : Set Pt} (F : MovingFrame K) {lam : ℝ} (hlam : 0 < lam) :
    MovingFrame (lam • K) where
  p s := lam • F.p s
  c s := lam • F.c s
  P s := lam • F.P s
  cont_p := (continuous_const_smul lam).comp F.cont_p
  cont_c := (continuous_const_smul lam).comp F.cont_c
  cont_P := continuous_pi fun i => continuous_pi fun j =>
    continuous_const.mul (continuous_frame_entry F i j)
  mem_K s := Set.smul_mem_smul_set (F.mem_K s)
  mem_frontier s := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hMdet : M.det ≠ 0 := by
      have h : M.det = lam ^ 2 := by simp [M]
      rw [h]
      exact pow_ne_zero 2 (ne_of_gt hlam)
    let e : Pt ≃ₜ Pt := affMapHomeomorph hMdet 0
    have he_apply : ∀ x : Pt, e x = lam • x := by
      intro x; ext <;> simp [e, affMapHomeomorph, affMap, matMulPt, M]
    have himgK : e '' K = lam • K := by
      ext x
      simp only [Set.mem_image, Set.mem_smul_set, he_apply]
    have hfr : e '' frontier K = frontier (e '' K) := by
      rw [frontier, frontier, Set.image_sdiff e.injective, e.image_closure, e.image_interior]
    rw [← himgK, ← hfr, ← he_apply]
    exact ⟨F.p s, F.mem_frontier s, rfl⟩
  periodic_p s := by rw [F.periodic_p]
  periodic_c s := by rw [F.periodic_c]
  shift_P s := by rw [F.shift_P, Matrix.smul_mul]
  det_P s := by
    have hdet : (lam • F.P s).det = lam ^ 2 * (F.P s).det := by
      simp [Matrix.det_fin_two]
    rw [hdet, F.det_P s, qVal_smul (ne_of_gt hlam) K]
    ring
  eq_frame s i := by
    rw [F.eq_frame s i, smul_add]
    congr 1
    ext <;> simp [matMulPt] <;> ring
  ccw s0 s1 s2 h01 h12 h20 := by
    rw [← smul_sub, ← smul_sub, det2_smul_left, det2_smul_right]
    have hlam2 : 0 ≤ lam * lam := mul_nonneg (le_of_lt hlam) (le_of_lt hlam)
    nlinarith [F.ccw s0 s1 s2 h01 h12 h20]

theorem prop_4_2_homog {K : Set Pt} (hK : Body K)
    (hkappa : kappa * area K ≤ qVal K)
    (F : MovingFrame K) :
    279 * qVal K < 400 * mVal 5 K := by
  have harea_pos : 0 < area K := area_pos_of_body hK
  have hq_pos : 0 < qVal K := lt_of_lt_of_le (mul_pos kappa_pos harea_pos) hkappa
  set c : ℝ := Real.sqrt (4 / qVal K)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) hq_pos)
  have hc_sq : c ^ 2 = 4 / qVal K := Real.sq_sqrt (le_of_lt (div_pos (by norm_num) hq_pos))
  have hK' : Body (c • K) := hK.smul (ne_of_gt hc_pos)
  have hq' : qVal (c • K) = 4 := by
    rw [qVal_smul (ne_of_gt hc_pos) K, hc_sq]
    field_simp [ne_of_gt hq_pos]
  have harea' : area (c • K) ≤ 4 * Real.sqrt 5 / 3 := by
    rw [area_smul_set, hc_sq]
    unfold kappa at hkappa
    have h5 : 0 < Real.sqrt 5 := sqrt5_pos
    have h1 : 3 * area K ≤ qVal K * Real.sqrt 5 := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ h5] at hkappa
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hm' : (279 / 100 : ℝ) < mVal 5 (c • K) :=
    prop_4_2 hK' hq' harea' (smulMovingFrame F hc_pos)
  rw [mVal_smul 5 (ne_of_gt hc_pos) K, hc_sq] at hm'
  have hm1 := mul_lt_mul_of_pos_right hm' hq_pos
  have hm2 : (4 / qVal K * mVal 5 K) * qVal K = 4 * mVal 5 K := by
    field_simp [ne_of_gt hq_pos]
  linarith

end

end KuperbergArea
