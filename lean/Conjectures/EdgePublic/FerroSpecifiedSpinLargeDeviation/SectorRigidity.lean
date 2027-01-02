import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.TMonAlgebra

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section SectorRigidity

lemma W_tot_eq_sum_K_op (l : ℕ) (b : ℝ) (τ : Mat l) :
    W_tot l b τ = ∑ a : Fin 3, qExpR τ (K_op l b a a) := by
  unfold W_tot K_op
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (qExpR_sum τ _ _).symm

lemma qExpR_L_op_quad_le {l q : ℕ} {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ)
    (a c : Fin 3) :
    qExpR τ ((L_op l c * L_op l a)ᴴ * (L_op l c * L_op l a)) ≤ casEig l q ^ 2 := by
  have hdiff_psd : (L_op l a * L_sq l * L_op l a -
      (L_op l c * L_op l a)ᴴ * (L_op l c * L_op l a)).PosSemidef := by
    have heq : L_op l a * L_sq l * L_op l a - (L_op l c * L_op l a)ᴴ * (L_op l c * L_op l a) =
        ∑ d ∈ Finset.univ.erase c, (L_op l d * L_op l a)ᴴ * (L_op l d * L_op l a) := by
      unfold L_sq
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hterm : ∀ d : Fin 3, L_op l a * (L_op l d * L_op l d) * L_op l a =
          (L_op l d * L_op l a)ᴴ * (L_op l d * L_op l a) := fun d => by
        rw [Matrix.conjTranspose_mul, (L_op_herm l a).eq, (L_op_herm l d).eq]; simp only [mul_assoc]
      simp_rw [hterm]; abel
    rw [heq]
    exact Finset.sum_induction _ (fun M : Mat l => M.PosSemidef) (fun _ _ h1 h2 => h1.add h2)
      Matrix.PosSemidef.zero fun d _ => Matrix.posSemidef_conjTranspose_mul_self _
  have hmono := qExpR_mono hτ.psd hdiff_psd
  have hcas_nn : 0 ≤ casEig l q := by
    rw [← qExpR_L_sq_of_supp hτ hsupp]; exact qExpR_nonneg_of_posSemidef hτ.psd (L_sq_psd l)
  have hLsq_eq : qExpR τ (L_op l a * L_sq l * L_op l a) = casEig l q * qExpR τ (L_op l a * L_op l a) := by
    have hcomm : L_op l a * L_sq l * L_op l a = L_sq l * (L_op l a * L_op l a) := by
      rw [L_op_comm_L_sq l a, mul_assoc]
    rw [hcomm, ← qExpR_sandwich_of_supp hτ hsupp,
      show P_sec l q * (L_sq l * (L_op l a * L_op l a)) * P_sec l q =
        (casEig l q : ℂ) • (P_sec l q * (L_op l a * L_op l a) * P_sec l q) by
        rw [show P_sec l q * (L_sq l * (L_op l a * L_op l a)) * P_sec l q =
          (P_sec l q * L_sq l) * (L_op l a * L_op l a) * P_sec l q by simp only [mul_assoc],
          P_sec_mul_L_sq, Matrix.smul_mul, Matrix.smul_mul],
      qExpR_smul, qExpR_sandwich_of_supp hτ hsupp]
  have hLa_le : qExpR τ (L_op l a * L_op l a) ≤ casEig l q := by
    have hsub_psd : (L_sq l - L_op l a * L_op l a).PosSemidef := by
      have heq : L_sq l - L_op l a * L_op l a = ∑ d ∈ Finset.univ.erase a, (L_op l d)ᴴ * L_op l d := by
        unfold L_sq; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp_rw [(L_op_herm l _).eq]; abel
      rw [heq]
      exact Finset.sum_induction _ (fun M : Mat l => M.PosSemidef) (fun _ _ h1 h2 => h1.add h2)
        Matrix.PosSemidef.zero fun d _ => Matrix.posSemidef_conjTranspose_mul_self _
    have h1 := qExpR_mono hτ.psd hsub_psd
    rw [qExpR_L_sq_of_supp hτ hsupp] at h1; exact h1
  calc qExpR τ ((L_op l c * L_op l a)ᴴ * (L_op l c * L_op l a))
      ≤ casEig l q * qExpR τ (L_op l a * L_op l a) := hmono.trans_eq hLsq_eq
    _ ≤ casEig l q * casEig l q := mul_le_mul_of_nonneg_left hLa_le hcas_nn
    _ = casEig l q ^ 2 := (sq _).symm

private lemma mat_mul4_poly {n : Type*} [Fintype n]
    (A B C D : Matrix n n ℂ) : (A * B) * (C * D) = A * (B * C) * D := by
  simp only [Matrix.mul_assoc]

private lemma trace_comm_L_poly {n : Type*} [Fintype n]
    (τ La Lc M : Matrix n n ℂ) (hcomm : τ * La = La * τ) :
    qExpR τ (La * M * Lc) = qExpR τ (M * (Lc * La)) := by
  unfold qExpR
  refine congrArg Complex.re ?_
  calc (τ * (La * M * Lc)).trace
      = ((τ * La) * (M * Lc)).trace := by simp only [Matrix.mul_assoc]
    _ = ((La * τ) * (M * Lc)).trace := by rw [hcomm]
    _ = (La * (τ * (M * Lc))).trace := by simp only [Matrix.mul_assoc]
    _ = (τ * (M * Lc) * La).trace := Matrix.trace_mul_comm _ _
    _ = (τ * (M * (Lc * La))).trace := by simp only [Matrix.mul_assoc]

private lemma trace_comm_LL_poly {n : Type*} [Fintype n]
    (τ La Lc D : Matrix n n ℂ) (ha : τ * La = La * τ) (hc : τ * Lc = Lc * τ) :
    qExp τ ((Lc * La) * D) = qExp τ (D * (Lc * La)) := by
  unfold qExp
  calc (τ * ((Lc * La) * D)).trace
      = ((τ * Lc) * (La * D)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Lc * τ) * (La * D)).trace := by rw [hc]
    _ = (Lc * (τ * (La * D))).trace := by simp only [Matrix.mul_assoc]
    _ = (τ * (La * D) * Lc).trace := Matrix.trace_mul_comm _ _
    _ = ((τ * La) * (D * Lc)).trace := by simp only [Matrix.mul_assoc]
    _ = ((La * τ) * (D * Lc)).trace := by rw [ha]
    _ = (La * (τ * (D * Lc))).trace := by simp only [Matrix.mul_assoc]
    _ = (τ * (D * Lc) * La).trace := Matrix.trace_mul_comm _ _
    _ = (τ * (D * (Lc * La))).trace := by simp only [Matrix.mul_assoc]

private lemma mat_sub_sandwich_poly {n : Type*} [Fintype n]
    (La Lc K C : Matrix n n ℂ) : La * K * Lc - La * C * Lc = La * (K - C) * Lc := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]

private lemma W_stay_sum_op (l : ℕ) (b : ℝ) :
    ∑ idx : Fin 9,
      (∑ a : Fin 3, A_helix l b idx a * L_op l a) * (∑ c : Fin 3, A_helix l b idx c * L_op l c) =
    ∑ a : Fin 3, ∑ c : Fin 3, L_op l a * K_op l b a c * L_op l c := by
  have hrew_idx : ∀ idx : Fin 9,
      (∑ a : Fin 3, A_helix l b idx a * L_op l a) * (∑ c : Fin 3, A_helix l b idx c * L_op l c) =
      ∑ a : Fin 3, ∑ c : Fin 3, L_op l a * (A_helix l b idx a * A_helix l b idx c) * L_op l c := by
    intro idx
    have hA_rv := A_helix_isRotVec l b idx
    have hLA : ∑ a : Fin 3, L_op l a * A_helix l b idx a = ∑ a : Fin 3, A_helix l b idx a * L_op l a := by
      have hh := (rotVec_scalar_herm hA_rv).eq
      rw [Matrix.conjTranspose_sum] at hh
      have hcongr : ∑ a : Fin 3, (A_helix l b idx a * L_op l a)ᴴ = ∑ a : Fin 3, L_op l a * A_helix l b idx a :=
        Finset.sum_congr rfl fun a _ => by rw [Matrix.conjTranspose_mul, (L_op_herm l a).eq, (hA_rv.1 a).eq]
      exact hcongr.symm.trans hh
    conv_lhs => arg 1; rw [← hLA]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ =>
      mat_mul4_poly (L_op l a) (A_helix l b idx a) (A_helix l b idx c) (L_op l c)
  simp_rw [hrew_idx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold K_op; rw [Finset.mul_sum, Finset.sum_mul]

private lemma W_stay_diag_L (l : ℕ) (b_t : ℝ) :
    ∑ a : Fin 3, ∑ c : Fin 3,
      L_op l a * (((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) * L_op l c =
    ((b_t ^ 2 : ℝ) : ℂ) • L_sq l := by
  unfold L_sq; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  · intro c _ hca; simp [hca.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma qExpR_double_sub_poly {n : Type*} [Fintype n] [DecidableEq n]
    (τ : Matrix n n ℂ) (L : Fin 3 → Matrix n n ℂ) (K C : Fin 3 → Fin 3 → Matrix n n ℂ)
    (hcomm : ∀ a, τ * L a = L a * τ) :
    (∑ a : Fin 3, ∑ c : Fin 3, qExpR τ (L a * K a c * L c)) -
    (∑ a : Fin 3, ∑ c : Fin 3, qExpR τ (L a * C a c * L c)) =
    ∑ a : Fin 3, ∑ c : Fin 3, qExpR τ ((K a c - C a c) * (L c * L a)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← qExpR_sub, mat_sub_sandwich_poly]
  exact trace_comm_L_poly τ (L a) (L c) (K a c - C a c) (hcomm a)

private lemma W_stay_sub_eq {l q : ℕ} (hq : 2 * q < V l) (b b_t : ℝ)
    {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ)
    (hcommL : ∀ a : Fin 3, τ * L_op l a = L_op l a * τ) :
    W_stay l b τ q - b_t ^ 2 =
      (casEig l q)⁻¹ * ∑ a : Fin 3, ∑ c : Fin 3,
        qExpR τ ((K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) * (L_op l c * L_op l a)) := by
  have hcas_pos : 0 < casEig l q := by
    unfold casEig jVal
    have : (2 * (q : ℝ)) < V l := by exact_mod_cast hq
    nlinarith only [this]
  have hstay := (W_stay_eq l b hτ hq.le hsupp).2 hq
  have h1 : W_stay l b τ q = (casEig l q)⁻¹ * ∑ a : Fin 3, ∑ c : Fin 3,
      qExpR τ (L_op l a * K_op l b a c * L_op l c) := by
    rw [hstay, ← qExpR_sum, W_stay_sum_op, qExpR_sum]
    exact congrArg ((casEig l q)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => qExpR_sum τ _ _)
  have h2 : b_t ^ 2 = (casEig l q)⁻¹ * ∑ a : Fin 3, ∑ c : Fin 3,
      qExpR τ (L_op l a * (((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) * L_op l c) := by
    have hs : ∑ a : Fin 3, ∑ c : Fin 3,
        qExpR τ (L_op l a * (((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) * L_op l c) =
        b_t ^ 2 * casEig l q := by
      have hsum_q : ∑ a : Fin 3, ∑ c : Fin 3,
          qExpR τ (L_op l a * (((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) * L_op l c) =
          qExpR τ (∑ a : Fin 3, ∑ c : Fin 3,
            L_op l a * (((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) * L_op l c) := by
        rw [qExpR_sum]; exact Finset.sum_congr rfl fun a _ => (qExpR_sum τ _ _).symm
      rw [hsum_q, W_stay_diag_L, qExpR_smul, qExpR_L_sq_of_supp hτ hsupp]
    rw [hs]; field_simp [hcas_pos.ne']
  conv_lhs => rw [h1, h2, ← mul_sub]
  exact congrArg ((casEig l q)⁻¹ * ·) (qExpR_double_sub_poly τ (L_op l) (K_op l b)
    (fun a c => ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • (1 : Mat l)) hcommL)

lemma W_stay_sub_le_sum_sqrt {l q : ℕ} (hq : 2 * q < V l) (b b_t : ℝ)
    {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ)
    (hcommL : ∀ a : Fin 3, τ * L_op l a = L_op l a * τ) :
    |W_stay l b τ q - b_t ^ 2| ≤
      ∑ a : Fin 3, ∑ c : Fin 3,
        Real.sqrt (qExpR τ ((K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1)ᴴ *
          (K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1))) := by
  have hcas_pos : 0 < casEig l q := by
    unfold casEig jVal
    have : (2 * (q : ℝ)) < V l := by exact_mod_cast hq
    nlinarith only [this]
  rw [W_stay_sub_eq hq b b_t hτ hsupp hcommL, abs_mul, abs_of_pos (inv_pos.mpr hcas_pos)]
  have hterm : ∀ a c : Fin 3,
      |qExpR τ ((K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1) * (L_op l c * L_op l a))| ≤
      casEig l q * Real.sqrt (qExpR τ ((K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1)ᴴ *
        (K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1))) := fun a c => by
    set D : Mat l := K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1
    have hre : |qExpR τ (D * (L_op l c * L_op l a))| ≤ ‖qExp τ (D * (L_op l c * L_op l a))‖ :=
      Complex.abs_re_le_norm _
    have htr_swap : qExp τ ((L_op l c * L_op l a) * D) = qExp τ (D * (L_op l c * L_op l a)) :=
      trace_comm_LL_poly τ (L_op l a) (L_op l c) D (hcommL a) (hcommL c)
    have hcs3 := qExp_cauchy_schwarz_sqrt hτ.psd (L_op l c * L_op l a) D
    have hL2 : Real.sqrt (qExpR τ ((L_op l c * L_op l a) * (L_op l c * L_op l a)ᴴ)) ≤ casEig l q := by
      have heq : (L_op l c * L_op l a) * (L_op l c * L_op l a)ᴴ = (L_op l a * L_op l c)ᴴ * (L_op l a * L_op l c) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (L_op_herm l a).eq, (L_op_herm l c).eq]
      rw [heq]
      calc _ ≤ Real.sqrt (casEig l q ^ 2) := Real.sqrt_le_sqrt (qExpR_L_op_quad_le hτ hsupp c a)
        _ = casEig l q := Real.sqrt_sq hcas_pos.le
    rw [htr_swap] at hcs3
    exact (hre.trans hcs3).trans (mul_le_mul_of_nonneg_right hL2 (Real.sqrt_nonneg _))
  have hsum_le : |∑ a : Fin 3, ∑ c : Fin 3,
      qExpR τ ((K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1) * (L_op l c * L_op l a))| ≤
      casEig l q * ∑ a : Fin 3, ∑ c : Fin 3,
        Real.sqrt (qExpR τ ((K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1)ᴴ *
          (K_op l b a c - ((if a = c then b_t ^ 2 else 0 : ℝ) : ℂ) • 1))) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => hterm a c)
  calc (casEig l q)⁻¹ * |∑ a : Fin 3, ∑ c : Fin 3, _|
      ≤ (casEig l q)⁻¹ * (casEig l q * ∑ a : Fin 3, ∑ c : Fin 3, _) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcas_pos.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hcas_pos.ne', one_mul]

lemma W_lower_from_W_tot_W_stay (l : ℕ) {b b_q εW : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {τ : Mat l} (hτ : IsDensity τ) {q : ℕ} (hq : 2 * q ≤ V l) (hsupp : P_sec l q * τ = τ)
    (hWtot : |W_tot l b τ - 3 * b_q ^ 2| ≤ εW)
    (hWstay : 2 * q < V l → |W_stay l b τ q - b_q ^ 2| ≤ εW)
    (hbal_err : 13824 / (b ^ 2 * (V l : ℝ)) ≤ εW)
    (hεW : 24 * εW ≤ b_q ^ 2) :
    (1 ≤ q → b_q ^ 2 / 4 ≤ W_plus l b τ q) ∧
    (2 * (q + 1) ≤ V l → b_q ^ 2 / 4 ≤ W_minus l b τ q) := by
  have hsum := W_sum_eq_W_tot l b hτ hq hsupp
  have hbal := (W_balance_bound l hb0 hb1 hτ hq hsupp).1
  have hεW_nn : 0 ≤ εW := (abs_nonneg _).trans hWtot
  set j := jVal l q
  have hj_nn : 0 ≤ j := by
    dsimp only [j]; unfold jVal
    have h2 : (2 * (q : ℝ)) ≤ V l := by exact_mod_cast hq
    linarith only [h2]
  have h2j1_pos : 0 < 2 * j + 1 := by linarith only [hj_nn]
  have hbal_le : |j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q| ≤ (j + 1) * εW := by
    refine hbal.trans ?_
    rw [show 13824 * (j + 1) / (b ^ 2 * (V l : ℝ)) = (j + 1) * (13824 / (b ^ 2 * (V l : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left hbal_err (by linarith only [hj_nn])
  constructor
  · intro h1q
    by_cases heq : 2 * q = V l
    · have hst0 : W_stay l b τ q = 0 := (W_stay_eq l b hτ hq hsupp).1 heq
      have hmn0 : W_minus l b τ q = 0 := by unfold W_minus W_sec; rw [if_neg (by omega)]
      linarith only [hsum, hst0, hmn0, (abs_le.mp hWtot).1, hεW, hεW_nn]
    · have hlt : 2 * q < V l := by omega
      have hst := abs_le.mp (hWstay hlt)
      have hwt := abs_le.mp hWtot
      have hbl := abs_le.mp hbal_le
      have hid : (2 * j + 1) * W_plus l b τ q =
          (j + 1) * (W_tot l b τ - W_stay l b τ q) + W_stay l b τ q +
          (j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q) := by
        linear_combination (j + 1) * hsum
      have hlb : (2 * j + 1) * (b_q ^ 2 / 4) ≤ (2 * j + 1) * W_plus l b τ q := by
        nlinarith only [hid, hwt.1, hst.1, hst.2, hbl.1, hj_nn, hεW, hεW_nn]
      exact le_of_mul_le_mul_left hlb h2j1_pos
  · intro hq1
    have hlt : 2 * q < V l := by omega
    have hj1 : 1 ≤ j := by
      dsimp only [j]; unfold jVal
      have h2 : (2 * (q : ℝ) + 2) ≤ V l := by exact_mod_cast hq1
      linarith only [h2]
    have hst := abs_le.mp (hWstay hlt)
    have hwt := abs_le.mp hWtot
    have hbl := abs_le.mp hbal_le
    have hid : (2 * j + 1) * W_minus l b τ q =
        j * (W_tot l b τ - W_stay l b τ q) - W_stay l b τ q -
        (j * W_plus l b τ q - W_stay l b τ q - (j + 1) * W_minus l b τ q) := by
      linear_combination j * hsum
    have hlb : (2 * j + 1) * (b_q ^ 2 / 4) ≤ (2 * j + 1) * W_minus l b τ q := by
      nlinarith only [hid, hwt.1, hst.1, hst.2, hbl.2, hj1, hεW, hεW_nn]
    exact le_of_mul_le_mul_left hlb h2j1_pos

lemma KMacro_change_b_le {l : ℕ} {b b_q : ℝ} (hb : 0 < b) (hbq : 0 < b_q)
    {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (a c : Fin 3) :
    |KMacro l b u a c - KMacro l b_q u a c| ≤ 48 * |b ^ 2 - b_q ^ 2| / (b ^ 2 * b_q ^ 2) := by
  have hdiff : KMacro l b u a c - KMacro l b_q u a c =
      (b⁻¹ ^ 2 - b_q⁻¹ ^ 2) * ∑ k : Fin 3,
        vcross (cVec l u k) (sVec l u k) a * vcross (cVec l u k) (sVec l u k) c := by
    unfold KMacro bVec
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff, abs_mul]
  have hsum48 : |∑ k : Fin 3, vcross (cVec l u k) (sVec l u k) a * vcross (cVec l u k) (sVec l u k) c| ≤ 48 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin 3, |vcross (cVec l u k) (sVec l u k) a * vcross (cVec l u k) (sVec l u k) c|
        ≤ ∑ _k : Fin 3, (16 : ℝ) := Finset.sum_le_sum fun k _ => by
          have hc4 : vnormSq (cVec l u k) ≤ 4 := by rw [← vnorm_sq]; nlinarith only [vnorm_cVec_le hu k, vnorm_nonneg (cVec l u k)]
          have hs4 : vnormSq (sVec l u k) ≤ 4 := by rw [← vnorm_sq]; nlinarith only [vnorm_sVec_le hu k, vnorm_nonneg (sVec l u k)]
          have hcr : vnormSq (vcross (cVec l u k) (sVec l u k)) ≤ 16 :=
            (vnormSq_vcross_le _ _).trans (by nlinarith only [hc4, hs4, vnormSq_nonneg (cVec l u k), vnormSq_nonneg (sVec l u k)])
          exact (abs_mul_coord_le_vnormSq _ a c).trans hcr
      _ = 48 := by simp; norm_num
  have hinv : |b⁻¹ ^ 2 - b_q⁻¹ ^ 2| = |b ^ 2 - b_q ^ 2| / (b ^ 2 * b_q ^ 2) := by
    rw [show b⁻¹ ^ 2 - b_q⁻¹ ^ 2 = -(b ^ 2 - b_q ^ 2) / (b ^ 2 * b_q ^ 2) by field_simp [hb.ne', hbq.ne']; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos (pow_pos hb 2) (pow_pos hbq 2))]
  rw [hinv]
  exact (mul_le_mul_of_nonneg_left hsum48 (by positivity)).trans_eq (by ring)

private lemma avg_higherModeMass_le {l q K : ℕ} (hl : 9 ≤ l) (hq : 2 * q ≤ V l)
    (hK1 : 1 ≤ K) (hK4 : 4 * K ≤ l + 3) {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0) (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    {η0 pBad η_ex η_err CK M_scale D_meas G_err Q_bd δ_m δ_s : ℝ}
    (hη0_pos : 0 < η0) (hpBad_pos : 0 < pBad) (hηex_pos : 0 < η_ex) (hηex_le : η_ex ≤ η0 * pBad / 8)
    (hηerr_pos : 0 < η_err) (hηerr_100 : η_err ≤ 1 / 100)
    (hCK_nn : 0 ≤ CK) (hMs_pos : 0 < M_scale) (hM1 : 1 ≤ M_scale)
    (hMs_ge : 1 + CK + CK ^ 2 + CK ^ 3 ≤ M_scale)
    (hηerr_lin : η_err ≤ η0 * pBad / (10000000 * M_scale))
    (hK_ge : 30000 / (η0 * pBad) ≤ (K : ℝ))
    (hD_nn : 0 ≤ D_meas) (hG_nn : 0 ≤ G_err) (hQ_nn : 0 ≤ Q_bd) (hδm_nn : 0 ≤ δ_m) (hδs_nn : 0 ≤ δ_s)
    (hRinv : 1 / R l ≤ η_err) (hD_le : D_meas ≤ η_err) (hG_le : G_err ≤ η_err)
    (hQ_sqrt_le : Real.sqrt Q_bd ≤ η_err) (hQ_le_η : Q_bd ≤ η_err)
    (hδm_le : δ_m ≤ η_err) (hδs_le : δ_s ≤ η_err) (hVinv_le : 1 / (V l : ℝ) ≤ η_err)
    (hE0_Q : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hE0_drift : ∀ ω0 x c, 0 < E0.prob ω0 → |mBar ω0 x c - qExpR (E0.state ω0) (sigma l x c)| ≤ δ_m)
    (hE0_supp : ∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
      |E0.avgExpR A - qExpR τ A| ≤ 136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A * δ_s)
    (hGrad_tot : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e) ≤ G_err + 50)
    (h2Q_avg : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) ≤ 2 * Q_bd + 4 * δ_m)
    (hE_rhs : (1 / 8 : ℝ) * R l ^ 2 * ∑ ω0 : Ω0, E0.prob ω0 *
      (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) ≤
      Real.pi ^ 2 / 2 * (1 - (1 - 2 * (q : ℝ) / (V l : ℝ)) ^ 2) + η_ex + D_meas +
      (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l)) :
    ∑ ω0 : Ω0, E0.prob ω0 * higherModeMass l (mBar ω0) ≤ η0 * pBad / 3 := by
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  set r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
  have hrq_nn : 0 ≤ r_q := by
    dsimp only [r_q]
    have h2 : (2 * (q : ℝ)) ≤ V l := by exact_mod_cast hq
    rw [sub_nonneg, div_le_one hVpos]; exact h2
  have hrq_le1 : r_q ≤ 1 := by
    dsimp only [r_q]
    have h0 : (0 : ℝ) ≤ 2 * (q : ℝ) / (V l : ℝ) := by positivity
    linarith only [h0]
  have hpt : ∀ ω0 : Ω0, higherModeMass l (mBar ω0) ≤
      2 * ((2 * gap l)⁻¹ * (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
        ((V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) - vnormSq (mZero l (mBar ω0)))) +
      (72 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e)) := fun ω0 =>
    energy_excess_controls_higherModeMass hl hK1 hK4 (hmBar ω0)
  have hsum := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt ω0) (E0.prob_nn ω0)
  have hgap_lb := gap_lower_bound l
  have hR10 : 10 ≤ R l := by unfold R; exact_mod_cast (show 10 ≤ l + 3 by omega)
  have hpi3 : (4 : ℝ) ≤ (1 / 4 : ℝ) * R l ^ 2 * gap l := by
    have hp9 : 9 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hp16 : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
    have hdiv : Real.pi ^ 2 / (3 * R l ^ 2) ≤ 16 / 300 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hp16, hR10]
    nlinarith only [hgap_lb, hp9, hdiv]
  have hpi_lb : (Real.pi ^ 2 / 2) * (1 - 6 / R l ^ 2) ≤ (1 / 4 : ℝ) * R l ^ 2 * gap l := by
    have hp16 : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
    have h1 : Real.pi ^ 2 / (3 * R l ^ 2) ≤ 6 / R l ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hp16, sq_nonneg (R l)]
    nlinarith only [hgap_lb, h1, show 0 ≤ Real.pi ^ 2 / 2 by positivity]
  have hgap_pos : 0 < gap l := by rw [gap_eq_gap]; exact FerroSpinGap.gap_pos l
  have h2g_eq : (2 * gap l)⁻¹ * (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) =
      ((1 / 4 : ℝ) * R l ^ 2 * gap l)⁻¹ * ((1 / 8 : ℝ) * R l ^ 2 *
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) := by
    field_simp [hgap_pos.ne', hRpos.ne']; ring
  set E_rem : ℝ := η_ex + D_meas + (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l)
  have hE_rhs' : (1 / 8 : ℝ) * R l ^ 2 * ∑ ω0 : Ω0, E0.prob ω0 *
      (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) ≤
      Real.pi ^ 2 / 2 * (1 - r_q ^ 2) + E_rem := by
    dsimp only [E_rem, r_q]; linarith only [hE_rhs]
  have hE_div : (2 * gap l)⁻¹ * (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) ≤
      (1 - r_q ^ 2) + 12 / R l ^ 2 + E_rem / 4 := by
    rw [h2g_eq]
    have hden_pos : 0 < (1 / 4 : ℝ) * R l ^ 2 * gap l := by positivity
    have h1 := mul_le_mul_of_nonneg_left hE_rhs' (inv_nonneg.mpr hden_pos.le)
    rw [mul_add] at h1
    have h_main : ((1 / 4 : ℝ) * R l ^ 2 * gap l)⁻¹ * (Real.pi ^ 2 / 2 * (1 - r_q ^ 2)) ≤
        (1 - r_q ^ 2) + 12 / R l ^ 2 := by
      rw [inv_mul_le_iff₀ hden_pos]
      have h1m_nn : 0 ≤ 1 - r_q ^ 2 := by nlinarith only [hrq_nn, hrq_le1]
      have h1m_le1 : 1 - r_q ^ 2 ≤ 1 := by linarith only [sq_nonneg r_q]
      have hp16 : Real.pi ^ 2 / 2 ≤ 8 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
      have hprod1 := mul_le_mul_of_nonneg_right hpi_lb h1m_nn
      have hprod2 := mul_le_mul_of_nonneg_right hpi3 (show (0 : ℝ) ≤ 12 / R l ^ 2 by positivity)
      have hrem : (Real.pi ^ 2 / 2) * (6 / R l ^ 2) * (1 - r_q ^ 2) ≤ 48 / R l ^ 2 := by
        have ha : (Real.pi ^ 2 / 2) * (6 / R l ^ 2) ≤ 48 / R l ^ 2 := by
          have := mul_le_mul_of_nonneg_right hp16 (show (0 : ℝ) ≤ 6 / R l ^ 2 by positivity)
          linarith only [this, show 8 * (6 / R l ^ 2) = 48 / R l ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_left h1m_le1 (by positivity)).trans (by linarith only [ha])
      linarith only [hprod1, hprod2, hrem,
        show (Real.pi ^ 2 / 2) * (1 - 6 / R l ^ 2) * (1 - r_q ^ 2) =
          Real.pi ^ 2 / 2 * (1 - r_q ^ 2) - (Real.pi ^ 2 / 2) * (6 / R l ^ 2) * (1 - r_q ^ 2) by ring,
        show (1 / 4 : ℝ) * R l ^ 2 * gap l * (1 - r_q ^ 2 + 12 / R l ^ 2) =
          (1 / 4 : ℝ) * R l ^ 2 * gap l * (1 - r_q ^ 2) + (1 / 4 : ℝ) * R l ^ 2 * gap l * (12 / R l ^ 2) by ring,
        show 4 * (12 / R l ^ 2) = 48 / R l ^ 2 by ring]
    have h_rem_nn : 0 ≤ E_rem := by dsimp only [E_rem]; positivity
    have h_inv4 : ((1 / 4 : ℝ) * R l ^ 2 * gap l)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ hden_pos (by norm_num)]; norm_num; exact hpi3
    have h_rem : ((1 / 4 : ℝ) * R l ^ 2 * gap l)⁻¹ * E_rem ≤ E_rem / 4 :=
      (mul_le_mul_of_nonneg_right h_inv4 h_rem_nn).trans_eq (by ring)
    linarith only [h1, h_main, h_rem]
  have hRHS_rew : ∑ ω0 : Ω0, E0.prob ω0 *
      (2 * ((2 * gap l)⁻¹ * (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
          ((V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) - vnormSq (mZero l (mBar ω0)))) +
        (72 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e))) =
      2 * ((2 * gap l)⁻¹ * (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
        (1 - ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)))) +
        ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0))) +
      (72 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e)) := by
    have h1 : ∀ ω0 : Ω0, (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) =
        1 - (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) := fun ω0 => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul,
        mul_one, mul_sub, inv_mul_cancel₀ hVpos.ne']; ring
    have h2 : ∀ ω0 : Ω0, E0.prob ω0 *
        (2 * ((2 * gap l)⁻¹ * (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
            ((V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) - vnormSq (mZero l (mBar ω0)))) +
          (72 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e))) =
        (2 * (2 * gap l)⁻¹) * (E0.prob ω0 * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
        2 * E0.prob ω0 +
        2 * (E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)))) +
        2 * (E0.prob ω0 * vnormSq (mZero l (mBar ω0))) +
        ((72 : ℝ) / (K : ℝ) * (R l / (V l : ℝ))) * (E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e)) := fun ω0 => by
      rw [h1 ω0]; ring
    rw [Finset.sum_congr rfl fun ω0 _ => h2 ω0,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      E0.prob_sum]
    ring
  rw [hRHS_rew] at hsum
  have hm0_diff : ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2 ≤
      2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := by
    have h := avg_mZero_sq_approx hq hτ hsupp E0 n0 mBar hn0 hmBar
      hQ_nn hδm_nn hδs_nn hE0_Q hE0_drift hE0_supp
    change |∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2| ≤ _ at h
    exact (abs_le.mp h).2
  have hK_bd : (72 : ℝ) / (K : ℝ) * (G_err + 50) ≤ η0 * pBad / 6 := by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hG51 : G_err + 50 ≤ 51 := by linarith only [hG_le, hηerr_100]
    have hinv : 1 / (K : ℝ) ≤ η0 * pBad / 30000 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num)]
      have := (div_le_iff₀ (mul_pos hη0_pos hpBad_pos)).mp hK_ge
      linarith only [this]
    calc (72 : ℝ) / (K : ℝ) * (G_err + 50) ≤ (72 * (1 / (K : ℝ))) * 51 := by
          rw [show (72 : ℝ) / (K : ℝ) = 72 * (1 / (K : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hG51 (by positivity)
      _ ≤ (72 * (η0 * pBad / 30000)) * 51 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by norm_num)
      _ ≤ η0 * pBad / 6 := by
          have hnn : 0 ≤ η0 * pBad := by positivity
          linarith only [hnn, show (72 * (η0 * pBad / 30000)) * 51 = (3672 / 30000 : ℝ) * (η0 * pBad) by ring,
            show η0 * pBad / 6 = (5000 / 30000 : ℝ) * (η0 * pBad) by ring]
  have hK_term := (mul_le_mul_of_nonneg_left hGrad_tot (by positivity : (0 : ℝ) ≤ 72 / (K : ℝ))).trans hK_bd
  have hηex_bd : η_ex / 2 ≤ η0 * pBad / 16 := by linarith only [hηex_le]
  have hrest_bd : 24 / R l ^ 2 +
      (D_meas + (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l)) / 2 +
      2 * (∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)))) +
      2 * (2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m)) ≤
      η0 * pBad / 10 := by
    have hR2 : 1 / R l ^ 2 ≤ η_err := by
      have hsq := pow_le_pow_left₀ (by positivity) hRinv 2
      rw [div_pow, one_pow] at hsq
      nlinarith only [hsq, hηerr_pos, hηerr_100]
    have hCK_part : D_meas + (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l) ≤
        M_scale * η_err := by
      have h1 : D_meas ≤ 1 * η_err := by linarith only [hD_le]
      have h2 : (CK / 4) * G_err ≤ CK * η_err := by nlinarith only [hCK_nn, hG_le, hηerr_pos]
      have h3 : CK ^ 2 * Real.sqrt Q_bd ≤ CK ^ 2 * η_err := mul_le_mul_of_nonneg_left hQ_sqrt_le (sq_nonneg CK)
      have h4 : CK ^ 3 / (4 * R l) ≤ CK ^ 3 * η_err := by
        have h4a := mul_le_mul_of_nonneg_left hRinv (pow_nonneg hCK_nn 3)
        have h4b : CK ^ 3 / (4 * R l) ≤ CK ^ 3 * (1 / R l) := by
          have hnn : 0 ≤ CK ^ 3 / R l := by positivity
          linarith only [hnn, show CK ^ 3 / (4 * R l) = (1 / 4 : ℝ) * (CK ^ 3 / R l) by ring,
            show CK ^ 3 * (1 / R l) = CK ^ 3 / R l by ring]
        linarith only [h4a, h4b]
      have hm := mul_le_mul_of_nonneg_right hMs_ge hηerr_pos.le
      linarith only [h1, h2, h3, h4, hm, show (1 + CK + CK ^ 2 + CK ^ 3) * η_err =
        1 * η_err + CK * η_err + CK ^ 2 * η_err + CK ^ 3 * η_err by ring]
    have htot_le : 24 / R l ^ 2 +
        (D_meas + (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l)) / 2 +
        2 * (∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)))) +
        2 * (2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m)) ≤
        250000 * M_scale * η_err := by
      have h1M : η_err ≤ M_scale * η_err := by nlinarith only [hM1, hηerr_pos]
      have hR24 : 24 / R l ^ 2 ≤ 24 * η_err := by
        linarith only [hR2, show 24 / R l ^ 2 = 24 * (1 / R l ^ 2) by ring]
      linarith only [hR24, hCK_part, h2Q_avg, hQ_le_η, hVinv_le, hQ_sqrt_le,
        hδm_le, hδs_le, h1M, hηerr_pos,
        show 2 / (V l : ℝ) = 2 * (1 / (V l : ℝ)) by ring,
        show 8 / (V l : ℝ) = 8 * (1 / (V l : ℝ)) by ring]
    have hfin : 250000 * M_scale * η_err ≤ η0 * pBad / 10 := by
      have hm := mul_le_mul_of_nonneg_left hηerr_lin (by positivity : (0 : ℝ) ≤ 250000 * M_scale)
      have heq : 250000 * M_scale * (η0 * pBad / (10000000 * M_scale)) = (1 / 40 : ℝ) * (η0 * pBad) := by
        field_simp [hMs_pos.ne']; ring
      rw [heq] at hm
      have hnn : 0 ≤ η0 * pBad := by positivity
      linarith only [hm, hnn]
    linarith only [htot_le, hfin]
  have hErem_eq : E_rem / 2 = η_ex / 2 +
      (D_meas + (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l)) / 2 := by
    dsimp only [E_rem]; ring
  linarith only [hsum, hE_div, hm0_diff, hK_term, hηex_bd, hrest_bd, hErem_eq,
    mul_pos hη0_pos hpBad_pos, show 2 * (12 / R l ^ 2) = 24 / R l ^ 2 by ring]

private lemma oracle_W_from_rigidity_avgs {l q : ℕ} (hl : 9 ≤ l) (hq : 2 * q ≤ V l)
    {b_min b b_q η0 pBad δ_b η_err Q_bd δ_m δ_s : ℝ}
    (hb_min : 0 < b_min) (hb_min1 : b_min ≤ 1)
    (hb_lo : b_min ≤ b) (hb_hi : b ≤ 1) (hbq_lo : b_min ≤ b_q) (hbq_le1 : b_q ≤ 1)
    (hη0_pos : 0 < η0) (hpBad_pos : 0 < pBad) (hpBad_def : pBad = b_min ^ 8 / 2000000000)
    (hδb_def : δ_b = b_min ^ 6 / 100000) (hbbq : |b ^ 2 - b_q ^ 2| ≤ δ_b)
    (hηerr_pos : 0 < η_err) (hηerr_b8 : η_err ≤ b_min ^ 8 / 100000000000000000000)
    (hQ_nn : 0 ≤ Q_bd) (hδm_nn : 0 ≤ δ_m) (hδs_nn : 0 ≤ δ_s)
    (hQ_sqrt_le : Real.sqrt Q_bd ≤ η_err) (hδm_le : δ_m ≤ η_err) (hδs_le : δ_s ≤ η_err)
    (hVinv_le : 1 / (V l : ℝ) ≤ η_err)
    {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ)
    (hcommL : ∀ a : Fin 3, τ * L_op l a = L_op l a * τ)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0) (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    (hE0_Q : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hE0_drift : ∀ ω0 x c, 0 < E0.prob ω0 → |mBar ω0 x c - qExpR (E0.state ω0) (sigma l x c)| ≤ δ_m)
    (hE0_supp : ∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
      |E0.avgExpR A - qExpR τ A| ≤ 136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A * δ_s)
    (hKrig : ∀ (u : Field l), (∀ x : X l, vnorm (u x) ≤ 1) →
      (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) ≤ η0 →
      |vnormSq (mZero l u) - (1 - b_q ^ 2)| ≤ η0 →
      higherModeMass l u ≤ η0 →
      ∀ a c : Fin 3, |KMacro l b_q u a c - (if a = c then b_q ^ 2 else 0)| ≤ b_min ^ 2 / 2000)
    (havg1 : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) ≤ η0 * pBad / 3)
    (havg2 : ∑ ω0 : Ω0, E0.prob ω0 * |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)| ≤ η0 * pBad / 3)
    (havg3 : ∑ ω0 : Ω0, E0.prob ω0 * higherModeMass l (mBar ω0) ≤ η0 * pBad / 3) :
    (1 ≤ q → b_min ^ 2 / 4 ≤ W_plus l b τ q) ∧
    (2 * (q + 1) ≤ V l → b_min ^ 2 / 4 ≤ W_minus l b τ q) := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hb0 : 0 < b := lt_of_lt_of_le hb_min hb_lo
  have hbq0 : 0 < b_q := lt_of_lt_of_le hb_min hbq_lo
  let good : Finset Ω0 := Finset.univ.filter fun ω0 =>
    (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) ≤ η0 ∧
    |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)| ≤ η0 ∧
    higherModeMass l (mBar ω0) ≤ η0
  let bad : Finset Ω0 := Finset.univ \ good
  have hbad_prob : ∑ ω0 ∈ bad, E0.prob ω0 ≤ pBad := by
    have hq1_nn : ∀ ω0 : Ω0, 0 ≤ (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) := fun ω0 =>
      mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun x _ => by
        rw [← vnorm_sq]; nlinarith only [hmBar ω0 x, vnorm_nonneg (mBar ω0 x)])
    have hq3_nn : ∀ ω0 : Ω0, 0 ≤ higherModeMass l (mBar ω0) := fun ω0 =>
      Finset.sum_nonneg fun k _ => fHatNormSq_nonneg l (mBar ω0) k
    have hbad_ge : ∀ ω0 ∈ bad, η0 ≤
        (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) +
        |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)| +
        higherModeMass l (mBar ω0) := by
      intro ω0 hω
      have hng : ω0 ∉ good := (Finset.mem_sdiff.mp hω).2
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hng
      rcases hng with h1 | h2 | h3
      · linarith only [h1, abs_nonneg (vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)), hq3_nn ω0]
      · linarith only [h2, hq1_nn ω0, hq3_nn ω0]
      · linarith only [h3, hq1_nn ω0, abs_nonneg (vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2))]
    have hmarkov : η0 * ∑ ω0 ∈ bad, E0.prob ω0 ≤ η0 * pBad := by
      rw [Finset.mul_sum]
      calc ∑ ω0 ∈ bad, η0 * E0.prob ω0
          ≤ ∑ ω0 ∈ bad, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) +
              |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)| + higherModeMass l (mBar ω0)) :=
            Finset.sum_le_sum fun ω0 hω => by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hbad_ge ω0 hω) (E0.prob_nn ω0)
        _ ≤ ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) +
              |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)| + higherModeMass l (mBar ω0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω0 _ _ =>
              mul_nonneg (E0.prob_nn ω0) (by linarith only [hq1_nn ω0, abs_nonneg (vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)), hq3_nn ω0])
        _ = (∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)))) +
            (∑ ω0 : Ω0, E0.prob ω0 * |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)|) +
            (∑ ω0 : Ω0, E0.prob ω0 * higherModeMass l (mBar ω0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ η0 * pBad := by linarith only [havg1, havg2, havg3]
    exact le_of_mul_le_mul_left hmarkov hη0_pos
  have hK_good : ∀ ω0 ∈ good, ∀ a c : Fin 3,
      |KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)| ≤ b_min ^ 2 / 1000 := by
    intro ω0 hω a c
    have hg := (Finset.mem_filter.mp hω).2
    have hrig := hKrig (mBar ω0) (hmBar ω0) hg.1 hg.2.1 hg.2.2 a c
    have hch := KMacro_change_b_le hb0 hbq0 (hmBar ω0) a c
    have hch_bd : 48 * |b ^ 2 - b_q ^ 2| / (b ^ 2 * b_q ^ 2) ≤ b_min ^ 2 / 2000 := by
      have hb4 : b_min ^ 4 ≤ b ^ 2 * b_q ^ 2 := by
        have h1 : b_min ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb_min.le hb_lo 2
        have h2 : b_min ^ 2 ≤ b_q ^ 2 := pow_le_pow_left₀ hb_min.le hbq_lo 2
        calc b_min ^ 4 = b_min ^ 2 * b_min ^ 2 := by ring
          _ ≤ b ^ 2 * b_q ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      calc 48 * |b ^ 2 - b_q ^ 2| / (b ^ 2 * b_q ^ 2)
          ≤ 48 * δ_b / b_min ^ 4 := div_le_div₀ (by rw [hδb_def]; positivity) (by linarith only [hbbq]) (pow_pos hb_min 4) hb4
        _ = (48 / 100000 : ℝ) * b_min ^ 2 := by rw [hδb_def]; field_simp [hb_min.ne']; try ring
        _ ≤ b_min ^ 2 / 2000 := by have hnn : 0 ≤ b_min ^ 2 := sq_nonneg b_min; linarith only [hnn]
    have htri := abs_sub_le (KMacro l b (mBar ω0) a c) (KMacro l b_q (mBar ω0) a c) (if a = c then b_q ^ 2 else 0)
    linarith only [htri, hrig, hch, hch_bd]
  have hK_all : ∀ ω0 : Ω0, ∀ a c : Fin 3,
      |KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)| ≤ 73 / b_min ^ 2 := by
    intro ω0 a c
    have ha := KMacro_abs_le b (hmBar ω0) a c
    have hb2 : b_min ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb_min.le hb_lo 2
    have hbm2 : b_min ^ 2 ≤ 1 := by nlinarith only [hb_min, hb_min1]
    have h1_le : (1 : ℝ) ≤ 1 / b_min ^ 2 := by rw [le_div_iff₀ (pow_pos hb_min 2)]; linarith only [hbm2]
    have hinv_le : b⁻¹ ^ 2 ≤ 1 / b_min ^ 2 := by
      rw [inv_pow, one_div]; exact inv_anti₀ (pow_pos hb_min 2) hb2
    have ht_le : |(if a = c then b_q ^ 2 else 0)| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hbq0, hbq_le1]
      · simp
    have htri := abs_sub (KMacro l b (mBar ω0) a c) (if a = c then b_q ^ 2 else 0)
    linarith only [htri, ha, ht_le, h1_le, hinv_le, show 73 / b_min ^ 2 = 73 * (1 / b_min ^ 2) by ring]
  have hK_cl_sq : ∀ a c : Fin 3,
      ∑ ω0 : Ω0, E0.prob ω0 * (KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)) ^ 2 ≤
        b_min ^ 4 / 200000 := by
    intro a c
    have hsplit_s : ∑ ω0 : Ω0, E0.prob ω0 * (KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)) ^ 2 =
        (∑ ω0 ∈ good, E0.prob ω0 * (KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)) ^ 2) +
        (∑ ω0 ∈ bad, E0.prob ω0 * (KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)) ^ 2) :=
      (Finset.sum_sdiff (Finset.subset_univ good)).symm.trans (add_comm _ _)
    rw [hsplit_s]
    have hg_bd : ∑ ω0 ∈ good, E0.prob ω0 * (KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)) ^ 2 ≤
        (b_min ^ 2 / 1000) ^ 2 := by
      calc _ ≤ ∑ ω0 ∈ good, E0.prob ω0 * (b_min ^ 2 / 1000) ^ 2 := Finset.sum_le_sum fun ω0 hω =>
            mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_good ω0 hω a c) 2) (E0.prob_nn ω0)
        _ = (∑ ω0 ∈ good, E0.prob ω0) * (b_min ^ 2 / 1000) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (b_min ^ 2 / 1000) ^ 2 := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) fun ω0 _ _ => E0.prob_nn ω0).trans_eq E0.prob_sum)
            (sq_nonneg _)
        _ = (b_min ^ 2 / 1000) ^ 2 := one_mul _
    have hb_bd : ∑ ω0 ∈ bad, E0.prob ω0 * (KMacro l b (mBar ω0) a c - (if a = c then b_q ^ 2 else 0)) ^ 2 ≤
        (73 / b_min ^ 2) ^ 2 * pBad := by
      calc _ ≤ ∑ ω0 ∈ bad, E0.prob ω0 * (73 / b_min ^ 2) ^ 2 := Finset.sum_le_sum fun ω0 _ =>
            mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_all ω0 a c) 2) (E0.prob_nn ω0)
        _ = (∑ ω0 ∈ bad, E0.prob ω0) * (73 / b_min ^ 2) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ pBad * (73 / b_min ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hbad_prob (sq_nonneg _)
        _ = (73 / b_min ^ 2) ^ 2 * pBad := mul_comm _ _
    have hnum : (b_min ^ 2 / 1000) ^ 2 + (73 / b_min ^ 2) ^ 2 * pBad ≤ b_min ^ 4 / 200000 := by
      have heq : (73 / b_min ^ 2) ^ 2 * pBad = (5329 / 2000000000 : ℝ) * b_min ^ 4 := by
        rw [hpBad_def]; field_simp [hb_min.ne']; try ring
      rw [heq]
      have hnn : 0 ≤ b_min ^ 4 := pow_nonneg hb_min.le 4
      linarith only [hnn, show (b_min ^ 2 / 1000) ^ 2 = (1 / 1000000 : ℝ) * b_min ^ 4 by ring]
    linarith only [hg_bd, hb_bd, hnum]
  have hD_q_sq : ∀ a c : Fin 3,
      qExpR τ ((K_op l b a c - ((if a = c then b_q ^ 2 else 0 : ℝ) : ℂ) • 1)ᴴ *
        (K_op l b a c - ((if a = c then b_q ^ 2 else 0 : ℝ) : ℂ) • 1)) ≤ (b_min ^ 2 / 400) ^ 2 := by
    intro a c
    set t : ℝ := if a = c then b_q ^ 2 else 0
    have ht_le : |t| ≤ 1 := by
      dsimp only [t]; split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hbq0, hbq_le1]
      · simp
    have happrox := sum_TMon_approx hτ E0 n0 mBar hn0 hmBar hQ_nn hδm_nn hδs_nn
      hE0_Q hE0_drift hE0_supp 8 (D_sq_mons l b a c t) (D_sq_mons_deg l b a c t)
    rw [D_sq_mons_op, show (fun ω0 => E0.prob ω0 * ((D_sq_mons l b a c t).map (fun m => m.cl (mBar ω0))).sum) =
      (fun ω0 => E0.prob ω0 * (KMacro l b (mBar ω0) a c - t) ^ 2) by
        funext ω0; rw [D_sq_mons_cl]] at happrox
    have hcoeff : ((D_sq_mons l b a c t).map (fun m => |m.coeff|)).sum ≤ 361 / b_min ^ 4 :=
      (D_sq_mons_coeff l hb0 hb_hi a c ht_le).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hb_min 4) (pow_le_pow_left₀ hb_min.le hb_lo 4))
    have herr_8 : (2 : ℝ) ^ 8 * (136 * (4 : ℝ) ^ 8 * (8 : ℝ) ^ 2 * δ_s +
        2 * (8 : ℝ) ^ 2 / (V l : ℝ) + 5 * (8 : ℝ) * Real.sqrt Q_bd + (8 : ℝ) * δ_m) ≤
        200000000000 * η_err := by
      linarith only [hVinv_le, hQ_sqrt_le, hδm_le, hδs_le, hηerr_pos,
        show 2 * (8 : ℝ) ^ 2 / (V l : ℝ) = 128 * (1 / (V l : ℝ)) by ring]
    have hdiff_bd : |qExpR τ ((K_op l b a c - (t : ℂ) • (1 : Mat l))ᴴ *
          (K_op l b a c - (t : ℂ) • (1 : Mat l))) -
        ∑ ω0 : Ω0, E0.prob ω0 * (KMacro l b (mBar ω0) a c - t) ^ 2| ≤ b_min ^ 4 / 1000000 := by
      refine happrox.trans ?_
      have hm := mul_le_mul hcoeff herr_8 (by positivity) (by positivity)
      refine hm.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hηerr_b8 (by positivity : (0 : ℝ) ≤ (361 / b_min ^ 4) * 200000000000)
      have heq : (361 / b_min ^ 4) * 200000000000 * (b_min ^ 8 / 100000000000000000000) =
          (722 / 1000000000 : ℝ) * b_min ^ 4 := by field_simp [hb_min.ne']; try ring
      rw [heq] at h1
      have hnn : 0 ≤ b_min ^ 4 := pow_nonneg hb_min.le 4
      linarith only [h1, hnn, show (361 / b_min ^ 4) * (200000000000 * η_err) =
        (361 / b_min ^ 4) * 200000000000 * η_err by ring]
    have hcl := hK_cl_sq a c
    have hnn : 0 ≤ b_min ^ 4 := pow_nonneg hb_min.le 4
    linarith only [(abs_le.mp hdiff_bd).2, hcl, hnn, show (b_min ^ 2 / 400) ^ 2 = b_min ^ 4 / 160000 by ring]
  have hWtot_bd : |W_tot l b τ - 3 * b_q ^ 2| ≤ b_min ^ 2 / 24 := by
    rw [W_tot_eq_sum_K_op, show 3 * b_q ^ 2 = ∑ _a : Fin 3, b_q ^ 2 by simp,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdiag : ∀ a : Fin 3, |qExpR τ (K_op l b a a) - b_q ^ 2| ≤ b_min ^ 2 / 100 := fun a => by
      have happrox := sum_TMon_approx hτ E0 n0 mBar hn0 hmBar hQ_nn hδm_nn hδs_nn
        hE0_Q hE0_drift hE0_supp 4 (K_mons l b a a) (K_mons_deg l b a a)
      rw [K_mons_op, show (fun ω0 => E0.prob ω0 * ((K_mons l b a a).map (fun m => m.cl (mBar ω0))).sum) =
        (fun ω0 => E0.prob ω0 * KMacro l b (mBar ω0) a a) by funext ω0; rw [K_mons_cl]] at happrox
      have hcoeff : ((K_mons l b a a).map (fun m => |m.coeff|)).sum ≤ 18 / b_min ^ 2 :=
        (K_mons_coeff l hb0 hb_hi a a).trans
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos hb_min 2) (pow_le_pow_left₀ hb_min.le hb_lo 2))
      have herr_4 : (2 : ℝ) ^ 4 * (136 * (4 : ℝ) ^ 4 * (4 : ℝ) ^ 2 * δ_s +
          2 * (4 : ℝ) ^ 2 / (V l : ℝ) + 5 * (4 : ℝ) * Real.sqrt Q_bd + (4 : ℝ) * δ_m) ≤
          10000000 * η_err := by
        linarith only [hVinv_le, hQ_sqrt_le, hδm_le, hδs_le, hηerr_pos,
          show 2 * (4 : ℝ) ^ 2 / (V l : ℝ) = 32 * (1 / (V l : ℝ)) by ring]
      have hq_cl : |qExpR τ (K_op l b a a) - ∑ ω0 : Ω0, E0.prob ω0 * KMacro l b (mBar ω0) a a| ≤
          b_min ^ 2 / 1000 := by
        refine happrox.trans ?_
        have hm := mul_le_mul hcoeff herr_4 (by positivity) (by positivity)
        refine hm.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hηerr_b8 (by positivity : (0 : ℝ) ≤ (18 / b_min ^ 2) * 10000000)
        have hb4 : b_min ^ 6 ≤ b_min ^ 2 := by
          have hb2 : b_min ^ 2 ≤ 1 := by nlinarith only [hb_min, hb_min1]
          have hb4' : b_min ^ 4 ≤ 1 := by nlinarith only [hb2, sq_nonneg b_min]
          nlinarith only [hb4', sq_nonneg b_min]
        have heq : (18 / b_min ^ 2) * 10000000 * (b_min ^ 8 / 100000000000000000000) =
            (18 / 10000000000000 : ℝ) * b_min ^ 6 := by field_simp [hb_min.ne']; try ring
        rw [heq] at h1
        have hnn : 0 ≤ b_min ^ 2 := sq_nonneg b_min
        linarith only [h1, hb4, hnn, show (18 / b_min ^ 2) * (10000000 * η_err) =
          (18 / b_min ^ 2) * 10000000 * η_err by ring]
      have hcl_bd : |∑ ω0 : Ω0, E0.prob ω0 * KMacro l b (mBar ω0) a a - b_q ^ 2| ≤ b_min ^ 2 / 400 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun ω0 : Ω0 => Real.sqrt (E0.prob ω0))
          (fun ω0 : Ω0 => Real.sqrt (E0.prob ω0) * (KMacro l b (mBar ω0) a a - b_q ^ 2))
        have hl1 : ∑ ω0 : Ω0, Real.sqrt (E0.prob ω0) *
            (Real.sqrt (E0.prob ω0) * (KMacro l b (mBar ω0) a a - b_q ^ 2)) =
            ∑ ω0 : Ω0, E0.prob ω0 * KMacro l b (mBar ω0) a a - b_q ^ 2 := by
          have h1 : ∀ ω0 : Ω0, Real.sqrt (E0.prob ω0) *
              (Real.sqrt (E0.prob ω0) * (KMacro l b (mBar ω0) a a - b_q ^ 2)) =
              E0.prob ω0 * KMacro l b (mBar ω0) a a - E0.prob ω0 * b_q ^ 2 := fun ω0 => by
            rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn ω0)]; ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, E0.prob_sum, one_mul]
        have hr1 : ∑ ω0 : Ω0, Real.sqrt (E0.prob ω0) ^ 2 = 1 := by
          simp_rw [Real.sq_sqrt (E0.prob_nn _)]; exact E0.prob_sum
        have hr2 : ∑ ω0 : Ω0, (Real.sqrt (E0.prob ω0) * (KMacro l b (mBar ω0) a a - b_q ^ 2)) ^ 2 =
            ∑ ω0 : Ω0, E0.prob ω0 * (KMacro l b (mBar ω0) a a - b_q ^ 2) ^ 2 :=
          Finset.sum_congr rfl fun ω0 _ => by rw [mul_pow, Real.sq_sqrt (E0.prob_nn ω0)]
        rw [hl1, hr1, one_mul, hr2] at hcs
        have hsq := hK_cl_sq a a
        simp only [↓reduceIte] at hsq
        have hsq2 : (∑ ω0 : Ω0, E0.prob ω0 * KMacro l b (mBar ω0) a a - b_q ^ 2) ^ 2 ≤ (b_min ^ 2 / 400) ^ 2 := by
          have hnn : 0 ≤ b_min ^ 4 := pow_nonneg hb_min.le 4
          linarith only [hcs, hsq, hnn, show (b_min ^ 2 / 400) ^ 2 = b_min ^ 4 / 160000 by ring]
        rw [← sq_abs] at hsq2
        nlinarith only [hsq2, abs_nonneg (∑ ω0 : Ω0, E0.prob ω0 * KMacro l b (mBar ω0) a a - b_q ^ 2),
          show 0 ≤ b_min ^ 2 / 400 by positivity]
      have htri := abs_sub_le (qExpR τ (K_op l b a a)) (∑ ω0 : Ω0, E0.prob ω0 * KMacro l b (mBar ω0) a a) (b_q ^ 2)
      have hnn : 0 ≤ b_min ^ 2 := sq_nonneg b_min
      linarith only [htri, hq_cl, hcl_bd, hnn]
    calc ∑ a : Fin 3, |qExpR τ (K_op l b a a) - b_q ^ 2|
        ≤ ∑ _a : Fin 3, (b_min ^ 2 / 100) := Finset.sum_le_sum fun a _ => hdiag a
      _ = 3 * (b_min ^ 2 / 100) := by simp
      _ ≤ b_min ^ 2 / 24 := by have hnn : 0 ≤ b_min ^ 2 := sq_nonneg b_min; linarith only [hnn]
  have hWstay_bd : 2 * q < V l → |W_stay l b τ q - b_q ^ 2| ≤ b_min ^ 2 / 24 := fun hq_lt => by
    have hs := W_stay_sub_le_sum_sqrt hq_lt b b_q hτ hsupp hcommL
    refine hs.trans ?_
    calc ∑ a : Fin 3, ∑ c : Fin 3, Real.sqrt _
        ≤ ∑ _a : Fin 3, ∑ _c : Fin 3, (b_min ^ 2 / 400) := Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun c _ => (Real.sqrt_le_sqrt (hD_q_sq a c)).trans_eq (Real.sqrt_sq (by positivity))
      _ = 9 * (b_min ^ 2 / 400) := by simp; ring
      _ ≤ b_min ^ 2 / 24 := by have hnn : 0 ≤ b_min ^ 2 := sq_nonneg b_min; linarith only [hnn]
  have hbal_err : 13824 / (b ^ 2 * (V l : ℝ)) ≤ b_min ^ 2 / 24 := by
    have hb2 : b_min ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb_min.le hb_lo 2
    have h1 : 13824 / (b ^ 2 * (V l : ℝ)) ≤ (13824 / b_min ^ 2) * η_err := by
      have hdiv : 13824 / (b ^ 2 * (V l : ℝ)) = (13824 / b ^ 2) * (1 / (V l : ℝ)) := by ring
      rw [hdiv]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos hb_min 2) hb2) hVinv_le (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hηerr_b8 (by positivity : (0 : ℝ) ≤ 13824 / b_min ^ 2)
    have hb6 : b_min ^ 6 ≤ b_min ^ 2 := by
      have hbm2 : b_min ^ 2 ≤ 1 := by nlinarith only [hb_min, hb_min1]
      have hbm4 : b_min ^ 4 ≤ 1 := by nlinarith only [hbm2, sq_nonneg b_min]
      nlinarith only [hbm4, sq_nonneg b_min]
    have heq : (13824 / b_min ^ 2) * (b_min ^ 8 / 100000000000000000000) =
        (13824 / 100000000000000000000 : ℝ) * b_min ^ 6 := by field_simp [hb_min.ne']; try ring
    rw [heq] at h2
    have hnn : 0 ≤ b_min ^ 2 := sq_nonneg b_min
    linarith only [h1, h2, hb6, hnn]
  have h24 : 24 * (b_min ^ 2 / 24) ≤ b_q ^ 2 := by
    have : b_min ^ 2 ≤ b_q ^ 2 := pow_le_pow_left₀ hb_min.le hbq_lo 2
    linarith only [this]
  have hlow_W := W_lower_from_W_tot_W_stay l hb0 hb_hi hτ hq hsupp hWtot_bd hWstay_bd hbal_err h24
  have hbm_le : b_min ^ 2 / 4 ≤ b_q ^ 2 / 4 := by
    have : b_min ^ 2 ≤ b_q ^ 2 := pow_le_pow_left₀ hb_min.le hbq_lo 2
    linarith only [this]
  exact ⟨fun h1q => hbm_le.trans (hlow_W.1 h1q), fun hq1 => hbm_le.trans (hlow_W.2 hq1)⟩

theorem sector_W_oracle_rigidity (b_min : ℝ) (hb_min : 0 < b_min) (hb_min1 : b_min ≤ 1) :
    ∃ η_ex δ_b : ℝ, 0 < η_ex ∧ 0 < δ_b ∧
    ∃ K : ℕ, 1 ≤ K ∧
    ∃ η_err : ℝ, 0 < η_err ∧
    ∀ (l sMin s0 : ℕ) (β d b : ℝ) (q : ℕ),
      9 ≤ l → 2 * q ≤ V l → 2 ≤ β → 0 < d →
      1 ≤ sMin → sMin ≤ s0 → 8 * s0 ≤ l + 3 →
      (s0 : ℝ) * Real.sqrt d ≤ 1 → 16 ≤ (sMin : ℝ) ^ 5 * d →
      4 * K ≤ l + 3 →
      20 / R l ^ 2 + (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) * β ^ (-(5 : ℝ) / 2) ≤ d →
      b_min ≤ b → b ≤ 1 →
      let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
      let b_q : ℝ := Real.sqrt (1 - r_q ^ 2)
      b_min ≤ b_q →
      |b ^ 2 - b_q ^ 2| ≤ δ_b →
      -Real.log (pr l β q) / (β * R l) ≤ Real.pi ^ 2 / 2 * (1 - r_q ^ 2) + η_ex →
      (let M0 := M_of d s0
       let D0_bd := 10 * β * R l + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
       let D_meas := (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
         108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l)
       let G_err := R l * (30000000 * (sMin : ℝ) * d +
         4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))) +
           252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
           210000000 / (sMin : ℝ) ^ 4 +
           200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
           50000 / ((sMin : ℝ) ^ 9 * d)))
       let Q_bd := 90000000000 * (s0 : ℝ) ^ 2 * d
       let δ_m := 1088 / ((sMin : ℝ) ^ 8 * d)
       let δ_s := 1 / ((s0 : ℝ) ^ 8 * d)
       1 / R l ≤ η_err ∧ D_meas ≤ η_err ∧ G_err ≤ η_err ∧ Real.sqrt Q_bd ≤ η_err ∧
         δ_m ≤ η_err ∧ δ_s ≤ η_err) →
      (1 ≤ q → b_min ^ 2 / 4 ≤ W_plus l b (tau_sec l β q) q) ∧
      (2 * (q + 1) ≤ V l → b_min ^ 2 / 4 ≤ W_minus l b (tau_sec l β q) q) := by
  set εK : ℝ := b_min ^ 2 / 2000
  have hεK_pos : 0 < εK := by dsimp only [εK]; positivity
  rcases KMacro_rigidity_eps b_min hb_min εK hεK_pos with ⟨η0, hη0_pos, hKrig⟩
  set pBad : ℝ := b_min ^ 8 / 2000000000
  have hpBad_pos : 0 < pBad := by dsimp only [pBad]; positivity
  set δ_b : ℝ := b_min ^ 6 / 100000
  have hδb_pos : 0 < δ_b := by dsimp only [δ_b]; positivity
  set η_ex : ℝ := min 1 (η0 * pBad / 8)
  have hηex_pos : 0 < η_ex := lt_min zero_lt_one (by positivity)
  set K : ℕ := max 1 (Nat.ceil (30000 / (η0 * pBad)))
  have hK1 : 1 ≤ K := le_max_left 1 _
  set CK : ℝ := C_lowGrad K
  have hCK_nn : 0 ≤ CK := C_lowGrad_nonneg K
  set M_scale : ℝ := 1 + CK + CK ^ 2 + CK ^ 3 + 1000000000000 / b_min ^ 6
  have hMs_pos : 0 < M_scale := by dsimp only [M_scale]; positivity
  set η_err : ℝ := min (1 / 100) (min (min (η0 * pBad / (10000000 * M_scale))
      ((η0 * pBad) ^ 2 / (10000000000 * M_scale ^ 2))) (b_min ^ 8 / 100000000000000000000))
  have hηerr_pos : 0 < η_err := lt_min (by norm_num) (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  refine ⟨η_ex, δ_b, hηex_pos, hδb_pos, K, hK1, η_err, hηerr_pos, ?_⟩
  intro l sMin s0 β d b q hl hq hβ hd hsMin hs0_ge hs0_le h_s0_d h_sMin_d hK4 hd_ge hb_lo hb_hi
  intro r_q b_q hbq_lo hbbq hF_le hsmall
  dsimp only at hsmall
  set M0 := M_of d s0
  set D0_bd := 10 * β * R l + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
  set D_meas := (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
    108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l)
  set G_err := R l * (30000000 * (sMin : ℝ) * d +
    4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))) +
      252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
      210000000 / (sMin : ℝ) ^ 4 +
      200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
      50000 / ((sMin : ℝ) ^ 9 * d)))
  set Q_bd := 90000000000 * (s0 : ℝ) ^ 2 * d
  set δ_m := 1088 / ((sMin : ℝ) ^ 8 * d)
  set δ_s := 1 / ((s0 : ℝ) ^ 8 * d)
  change 1 / R l ≤ η_err ∧ D_meas ≤ η_err ∧ G_err ≤ η_err ∧ Real.sqrt Q_bd ≤ η_err ∧
    δ_m ≤ η_err ∧ δ_s ≤ η_err at hsmall
  have hβpos : 0 < β := by linarith only [hβ]
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hb0 : 0 < b := lt_of_lt_of_le hb_min hb_lo
  have hbq0 : 0 < b_q := lt_of_lt_of_le hb_min hbq_lo
  have hrq_nn : 0 ≤ r_q := by
    dsimp only [r_q]
    have h2 : (2 * (q : ℝ)) ≤ V l := by exact_mod_cast hq
    rw [sub_nonneg, div_le_one hVpos]; exact h2
  have hrq_le1 : r_q ≤ 1 := by
    dsimp only [r_q]
    have h0 : (0 : ℝ) ≤ 2 * (q : ℝ) / (V l : ℝ) := by positivity
    linarith only [h0]
  have hbq_sq : b_q ^ 2 = 1 - r_q ^ 2 := Real.sq_sqrt (by nlinarith only [hrq_nn, hrq_le1])
  have hbq_le1 : b_q ≤ 1 := by
    have : b_q ^ 2 ≤ 1 := by nlinarith only [hbq_sq, sq_nonneg r_q]
    nlinarith only [this, hbq0]
  have hF10 : -Real.log (pr l β q) / (β * R l) ≤ 10 := by
    have hpi8 : Real.pi ^ 2 / 2 * (1 - r_q ^ 2) ≤ 8 := by
      have hp : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
      nlinarith only [hp, sq_nonneg r_q]
    have h1 : η_ex ≤ 1 := min_le_left _ _
    linarith only [hF_le, hpi8, h1]
  set τ : Mat l := tau_sec l β q
  have hτ : IsDensity τ := tau_sec_dens l β hβpos hq
  have hrel_eq : relEntGibbs hτ.hermitian (H_R_herm l) β = -Real.log (pr l β q) :=
    tau_sec_relEnt l β hβpos hq
  have hrel_10 : relEntGibbs hτ.hermitian (H_R_herm l) β ≤ 10 * β * R l := by
    rw [hrel_eq]; linarith only [(div_le_iff₀ (mul_pos hβpos hRpos)).mp hF10]
  have hE_init : qExpR τ (H_R l) ≤ (V l : ℝ) * d := by
    have hgb := gibbs_energy_uniform_bound l hβ hτ
    have h1 : (2 / (β * (V l : ℝ))) * relEntGibbs hτ.hermitian (H_R_herm l) β ≤ 20 / R l ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hrel_10 (by positivity : (0 : ℝ) ≤ 2 / (β * (V l : ℝ)))
      exact hm.trans_eq (by rw [hVR]; field_simp [hβpos.ne', hRpos.ne']; ring)
    have hdiv : qExpR τ (H_R l) / (V l : ℝ) ≤ d := by linarith only [hgb, h1, hd_ge]
    exact ((div_le_iff₀ hVpos).mp hdiv).trans_eq (mul_comm d (V l : ℝ))
  rcases multiscale_coarse_ensemble hτ hβpos hd hsMin hs0_ge hs0_le h_s0_d h_sMin_d hE_init with
    ⟨Ω0, inst0, E0, n0, mBar, hn0, hmBar, hE0_D, hE0_Q, hE0_drift, hE0_grad, hE0_supp⟩
  letI : Fintype Ω0 := inst0
  have hηerr_100 : η_err ≤ 1 / 100 := min_le_left _ _
  have hηerr_lin : η_err ≤ η0 * pBad / (10000000 * M_scale) :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hηerr_sq : η_err ≤ (η0 * pBad) ^ 2 / (10000000000 * M_scale ^ 2) :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hηerr_b8 : η_err ≤ b_min ^ 8 / 100000000000000000000 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hQ_nn : 0 ≤ Q_bd := by dsimp only [Q_bd]; positivity
  have hδm_nn : 0 ≤ δ_m := by dsimp only [δ_m]; positivity
  have hδs_nn : 0 ≤ δ_s := by dsimp only [δ_s]; positivity
  have hQ_le_η : Q_bd ≤ η_err := by
    have h1 := hsmall.2.2.2.1
    have hsq : Real.sqrt Q_bd ^ 2 ≤ η_err ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hQ_nn] at hsq
    nlinarith only [hsq, hηerr_pos, hηerr_100]
  have hVinv_le : 1 / (V l : ℝ) ≤ η_err := by
    have h1 := hsmall.1
    have hR1 : 1 ≤ R l := by linarith only [R_ge_three l]
    have hRV : R l ≤ (V l : ℝ) := by rw [hVR]; nlinarith only [hR1, sq_nonneg (R l)]
    exact (one_div_le_one_div_of_le hRpos hRV).trans h1
  have hD_rel : E0.avgRelEnt β / (β * R l) ≤ Real.pi ^ 2 / 2 * (1 - r_q ^ 2) + η_ex + D_meas := by
    have hd1 := div_le_div_of_nonneg_right hE0_D (mul_pos hβpos hRpos).le
    rw [hrel_eq] at hd1
    dsimp only [D_meas]
    have hadd : (-Real.log (pr l β q) + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
        108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l) =
        -Real.log (pr l β q) / (β * R l) +
        (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
          108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l) := by ring
    linarith only [hd1, hadd, hF_le]
  have hD_tot_le : E0.avgRelEnt β / (β * R l) ≤ 11 := by
    have h1 : E0.avgRelEnt β / (β * R l) ≤ 10 + D_meas := by
      have hd1 := div_le_div_of_nonneg_right hE0_D (mul_pos hβpos hRpos).le
      rw [hrel_eq] at hd1
      dsimp only [D_meas]
      have hadd : (-Real.log (pr l β q) + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
          108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l) =
          -Real.log (pr l β q) / (β * R l) +
          (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
            108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l) := by ring
      linarith only [hd1, hadd, hF10]
    linarith only [h1, hsmall.2.1, hηerr_100]
  have hG_bd : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      vnorm (fun a => gradF (mBar ω0) e a +
        4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤ G_err := by
    have hD0_le : relEntGibbs hτ.hermitian (H_R_herm l) β +
        3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) ≤ D0_bd := by
      dsimp only [D0_bd]; linarith only [hrel_10]
    have hD0_nn : 0 ≤ D0_bd := by
      dsimp only [D0_bd]
      have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
      positivity
    have hsqrt_le : Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
        3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ) ≤
        Real.sqrt (D0_bd / (β * (V l : ℝ))) := by
      have h1 := div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD0_le hVpos.le) hβpos.le)) hVpos.le
      have heq : Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ) = Real.sqrt (D0_bd / (β * (V l : ℝ))) := by
        have hsq : (Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ)) ^ 2 =
            Real.sqrt (D0_bd / (β * (V l : ℝ))) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hVpos.ne', hβpos.ne']
        nlinarith only [hsq, show 0 ≤ Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ) by positivity,
          Real.sqrt_nonneg (D0_bd / (β * (V l : ℝ)))]
      linarith only [h1, heq]
    have hm := mul_le_mul_of_nonneg_left hE0_grad (div_nonneg hRpos.le hVpos.le)
    have hrew : (R l / (V l : ℝ)) * (30000000 * (V l : ℝ) * (sMin : ℝ) * d +
        4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) +
          252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
          210000000 * (V l : ℝ) / (sMin : ℝ) ^ 4 +
          200000 * (V l : ℝ) / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
          50000 * (V l : ℝ) / ((sMin : ℝ) ^ 9 * d))) =
        R l * (30000000 * (sMin : ℝ) * d +
        4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ)) +
          252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
          210000000 / (sMin : ℝ) ^ 4 +
          200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
          50000 / ((sMin : ℝ) ^ 9 * d))) := by field_simp [hVpos.ne']
    rw [hrew] at hm
    have hmono := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)))
    dsimp only [G_err]
    linarith only [hm, hmono,
      show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)) *
          (Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ)) =
          R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ)))) by ring,
      show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)) * Real.sqrt (D0_bd / (β * (V l : ℝ))) =
          R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))))) by ring]
  have hlow := low_energy_from_ensemble (K := K) hβpos hQ_nn E0 n0 mBar hn0 hmBar
    (hE0_Q.trans_eq (by dsimp only [Q_bd]; ring)) hG_bd
  have hJ_avg : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) ≤ 50 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω0 × E l))
      (fun p => Real.sqrt (E0.prob p.1))
      (fun p => Real.sqrt (E0.prob p.1) * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c)))
    have hl_eq : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) *
        (Real.sqrt (E0.prob p.1) * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) =
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω0 _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn ω0)]
    have hr1 : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) ^ 2 = 3 * (V l : ℝ) := by
      simp_rw [Real.sq_sqrt (E0.prob_nn _)]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, card_E_eq_three_V, nsmul_eq_mul, ← Finset.mul_sum,
        E0.prob_sum, mul_one]; push_cast; ring
    have hr2 : ∑ p : Ω0 × E l, (Real.sqrt (E0.prob p.1) *
        vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 ≤
        4 * (E0.avgRelEnt β / β) := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ ω0 : Ω0, ∑ e : E l, (Real.sqrt (E0.prob ω0) *
          vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) ^ 2 =
          E0.prob ω0 * ∑ e : E l, ∑ c : Fin 3, qExpR (E0.state ω0) (J_bond l e.1 (tip e) c) ^ 2 := fun ω0 => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [mul_pow, Real.sq_sqrt (E0.prob_nn ω0), vnorm_sq]; unfold vnormSq vdot
        exact congrArg (E0.prob ω0 * ·) (Finset.sum_congr rfl fun c _ => (sq _).symm)
      simp_rw [h1]
      calc ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, ∑ c : Fin 3, qExpR (E0.state ω0) (J_bond l e.1 (tip e) c) ^ 2
          ≤ ∑ ω0 : Ω0, E0.prob ω0 * (4 * (relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / β)) :=
            Finset.sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left (current_l2_bound l (E0.state_dens ω0) hβpos) (E0.prob_nn ω0)
        _ = 4 * (E0.avgRelEnt β / β) := by
            unfold Ensemble.avgRelEnt; rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω0 _ => by ring
    rw [hl_eq, hr1] at hcs
    have h4pull : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) =
        4 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω0 _ => by rw [← Finset.mul_sum]; ring
    rw [h4pull]
    have hsq : ((R l / (V l : ℝ)) * (4 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)))) ^ 2 ≤ 50 ^ 2 := by
      rw [mul_pow, mul_pow]
      have h12 := hcs.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
      have h2 : (R l / (V l : ℝ)) ^ 2 * (4 ^ 2 * (3 * (V l : ℝ) * (4 * (E0.avgRelEnt β / β)))) =
          192 * (E0.avgRelEnt β / (β * R l)) := by rw [hVR]; field_simp [hRpos.ne', hβpos.ne']; ring
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 4 ^ 2)) (sq_nonneg (R l / (V l : ℝ)))
      rw [h2] at h3
      linarith only [h3, hD_tot_le]
    have hnn1 : 0 ≤ (R l / (V l : ℝ)) * (4 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) :=
      mul_nonneg (div_nonneg hRpos.le hVpos.le) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun ω0 _ => mul_nonneg (E0.prob_nn ω0) (Finset.sum_nonneg fun e _ => vnorm_nonneg _)))
    nlinarith only [hsq, hnn1]
  have hGrad_tot : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e) ≤ G_err + 50 := by
    have hpt : ∀ ω0 : Ω0, ∀ e : E l, vnorm (gradF (mBar ω0) e) ≤
        vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) +
        4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := fun ω0 e => by
      have h1 := vnorm_sub_le_add
        (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)
        (fun a => 4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)
      have heq : (fun a => (gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) -
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) =
          gradF (mBar ω0) e := funext fun a => by ring
      rw [heq, vnorm_smul_vec, show |(4 : ℝ)| = 4 by norm_num] at h1
      have hvn : vnorm (n0 ω0 e.1) = 1 := by unfold vnorm; rw [hn0 ω0 e.1, Real.sqrt_one]
      have hcr := (vnorm_vcross_le (n0 ω0 e.1)
        (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))).trans_eq (by rw [hvn, one_mul])
      linarith only [h1, hcr]
    have hsum := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt ω0 e) (E0.prob_nn ω0)
    have hsplit : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        (vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) +
          4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) =
        (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) +
        (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω0 _ => by rw [← mul_add, ← Finset.sum_add_distrib]
    rw [hsplit] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hRpos.le hVpos.le)
    rw [mul_add] at hm
    linarith only [hm, hG_bd, hJ_avg]
  have h2Q_avg : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) ≤
      2 * Q_bd + 4 * δ_m := by
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      have hsq : Real.sqrt 3 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 3]
    have hpt : ∀ ω0 : Ω0, 0 < E0.prob ω0 → ∀ x : X l,
        1 - vnormSq (mBar ω0 x) ≤ 2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m := fun ω0 hp x => by
      have hvn : vnorm (n0 ω0 x) = 1 := by unfold vnorm; rw [hn0 ω0 x, Real.sqrt_one]
      have hdot : vdot (n0 ω0 x) (mBar ω0 x) ≤ vnorm (mBar ω0 x) :=
        (vdot_le_vnorm_mul (n0 ω0 x) (mBar ω0 x)).trans_eq (by rw [hvn, one_mul])
      have hdiff_v : vnorm (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)) ≤ 2 * δ_m :=
        (vnorm_le_of_coord_le _ hδm_nn (fun a => hE0_drift ω0 x a hp)).trans
          ((mul_le_mul_of_nonneg_left hsqrt3 hδm_nn).trans_eq (mul_comm δ_m 2))
      have hdot_diff : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a)) -
          vdot (n0 ω0 x) (mBar ω0 x) ≤ 2 * δ_m := by
        have heq : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a)) -
            vdot (n0 ω0 x) (mBar ω0 x) =
            vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) := by
          unfold vdot; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [heq]
        have hcs := (vdot_le_vnorm_mul (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a)).trans_eq
          (by rw [hvn, one_mul])
        have hsym : vnorm (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) =
            vnorm (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)) := by
          rw [← vnorm_neg (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a))]
          congr 1; funext a; ring
        linarith only [hcs, hsym, hdiff_v]
      have hqs := q_site_eq_one_sub_vdot l (E0.state_dens ω0) x (n0 ω0 x)
      rw [← vnorm_sq]
      nlinarith only [hdot, hdot_diff, hqs, hmBar ω0 x, vnorm_nonneg (mBar ω0 x)]
    have hsum : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) ≤
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m) :=
      Finset.sum_le_sum fun ω0 _ => by
        by_cases hp : 0 < E0.prob ω0
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt ω0 hp x) hp.le
        · have h0 : E0.prob ω0 = 0 := le_antisymm (not_lt.mp hp) (E0.prob_nn ω0); simp [h0]
    have hl1 : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) =
        (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω0 _ => by ring
    have hr : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l,
          (2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m) =
        2 * ((V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x)) + 4 * δ_m := by
      have h1 : ∀ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m) =
          2 * (E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x)) + E0.prob ω0 * ((V l : ℝ) * (4 * δ_m)) := fun ω0 => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_X_eq_V,
          nsmul_eq_mul]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, E0.prob_sum, one_mul]
      field_simp [hVpos.ne']
    have hQ_div : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ Q_bd :=
      (mul_le_mul_of_nonneg_left hE0_Q (inv_nonneg.mpr hVpos.le)).trans_eq
        (by dsimp only [Q_bd]; field_simp [hVpos.ne'])
    rw [hl1]; linarith only [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hVpos.le), hr, hQ_div]
  have hM1_global : 1 ≤ M_scale := by
    dsimp only [M_scale]
    have hnn : 0 ≤ CK + CK ^ 2 + CK ^ 3 + 1000000000000 / b_min ^ 6 := by positivity
    linarith only [hnn]
  have havg1 : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) ≤
      η0 * pBad / 3 := by
    have h6η : 6 * η_err ≤ η0 * pBad / 3 := by
      have h1 : η_err ≤ η0 * pBad / 10000000 :=
        hηerr_lin.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hM1_global]))
      linarith only [h1, mul_pos hη0_pos hpBad_pos]
    linarith only [h2Q_avg, hQ_le_η, hsmall.2.2.2.2.1, h6η]
  have havg2 : ∑ ω0 : Ω0, E0.prob ω0 * |vnormSq (mZero l (mBar ω0)) - (1 - b_q ^ 2)| ≤
      η0 * pBad / 3 := by
    have hrq2 : 1 - b_q ^ 2 = r_q ^ 2 := by linarith only [hbq_sq]
    rw [hrq2]
    have hvar := avg_mZero_sq_var_approx hq hτ (tau_sec_supp l β q) E0 n0 mBar hn0 hmBar
      hQ_nn hδm_nn hδs_nn (hE0_Q.trans_eq (by dsimp only [Q_bd]; ring)) hE0_drift
      (fun S A hA => (hE0_supp S A hA).trans_eq (by dsimp only [δ_s]; ring))
    change ∑ ω0 : Ω0, E0.prob ω0 * (vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ^ 2 ≤ _ at hvar
    have hvar_bd : ∑ ω0 : Ω0, E0.prob ω0 * (vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ^ 2 ≤
        (η0 * pBad / 3) ^ 2 := by
      have h1 : η_err ≤ (η0 * pBad) ^ 2 / 10000000000 :=
        hηerr_sq.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [hM1_global]))
      have hsum_c : 12 / (V l : ℝ) +
          24 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
          144 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m) ≤ 100000000 * η_err := by
        linarith only [hVinv_le, hsmall.2.2.2.1, hsmall.2.2.2.2.1, hsmall.2.2.2.2.2, hηerr_pos,
          show 12 / (V l : ℝ) = 12 * (1 / (V l : ℝ)) by ring,
          show 8 / (V l : ℝ) = 8 * (1 / (V l : ℝ)) by ring,
          show 32 / (V l : ℝ) = 32 * (1 / (V l : ℝ)) by ring]
      have h2 : 100000000 * η_err ≤ (η0 * pBad / 3) ^ 2 := by
        linarith only [h1, sq_nonneg (η0 * pBad), show (η0 * pBad / 3) ^ 2 = (η0 * pBad) ^ 2 / 9 by ring]
      linarith only [hvar, hsum_c, h2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω0 : Ω0 => Real.sqrt (E0.prob ω0))
      (fun ω0 : Ω0 => Real.sqrt (E0.prob ω0) * |vnormSq (mZero l (mBar ω0)) - r_q ^ 2|)
    have hl_eq : ∑ ω0 : Ω0, Real.sqrt (E0.prob ω0) *
        (Real.sqrt (E0.prob ω0) * |vnormSq (mZero l (mBar ω0)) - r_q ^ 2|) =
        ∑ ω0 : Ω0, E0.prob ω0 * |vnormSq (mZero l (mBar ω0)) - r_q ^ 2| :=
      Finset.sum_congr rfl fun ω0 _ => by rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn ω0)]
    have hr1 : ∑ ω0 : Ω0, Real.sqrt (E0.prob ω0) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (E0.prob_nn _)]; exact E0.prob_sum
    have hr2 : ∑ ω0 : Ω0, (Real.sqrt (E0.prob ω0) * |vnormSq (mZero l (mBar ω0)) - r_q ^ 2|) ^ 2 =
        ∑ ω0 : Ω0, E0.prob ω0 * (vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun ω0 _ => by rw [mul_pow, Real.sq_sqrt (E0.prob_nn ω0), sq_abs]
    rw [hl_eq, hr1, one_mul, hr2] at hcs
    have hnn : 0 ≤ ∑ ω0 : Ω0, E0.prob ω0 * |vnormSq (mZero l (mBar ω0)) - r_q ^ 2| :=
      Finset.sum_nonneg fun ω0 _ => mul_nonneg (E0.prob_nn ω0) (abs_nonneg _)
    nlinarith only [hcs, hvar_bd, hnn, show 0 ≤ η0 * pBad / 3 by positivity]
  have havg3 : ∑ ω0 : Ω0, E0.prob ω0 * higherModeMass l (mBar ω0) ≤ η0 * pBad / 3 := by
    have hD_nn : 0 ≤ D_meas := by
      dsimp only [D_meas]
      have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
      positivity
    have hG_nn : 0 ≤ G_err := by
      dsimp only [G_err, D0_bd]
      have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
      positivity
    have hMs_ge : 1 + CK + CK ^ 2 + CK ^ 3 ≤ M_scale := by
      dsimp only [M_scale]; linarith only [show 0 ≤ 1000000000000 / b_min ^ 6 by positivity]
    have hK_ge : 30000 / (η0 * pBad) ≤ (K : ℝ) := by
      have h1 : Nat.ceil (30000 / (η0 * pBad)) ≤ K := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hE_rhs : (1 / 8 : ℝ) * R l ^ 2 * ∑ ω0 : Ω0, E0.prob ω0 *
        (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) ≤
        Real.pi ^ 2 / 2 * (1 - (1 - 2 * (q : ℝ) / (V l : ℝ)) ^ 2) + η_ex + D_meas +
        (CK / 4) * G_err + CK ^ 2 * Real.sqrt Q_bd + CK ^ 3 / (4 * R l) := by
      dsimp only [r_q] at hD_rel
      linarith only [hlow, hD_rel]
    exact avg_higherModeMass_le hl hq hK1 hK4 hτ (tau_sec_supp l β q) E0 n0 mBar hn0 hmBar
      hη0_pos hpBad_pos hηex_pos (min_le_right _ _) hηerr_pos hηerr_100 hCK_nn hMs_pos hM1_global
      hMs_ge hηerr_lin hK_ge hD_nn hG_nn hQ_nn hδm_nn hδs_nn hsmall.1 hsmall.2.1 hsmall.2.2.1
      hsmall.2.2.2.1 hQ_le_η hsmall.2.2.2.2.1 hsmall.2.2.2.2.2 hVinv_le
      (hE0_Q.trans_eq (by dsimp only [Q_bd]; ring)) hE0_drift
      (fun S A hA => (hE0_supp S A hA).trans_eq (by dsimp only [δ_s]; ring))
      hGrad_tot h2Q_avg hE_rhs
  exact oracle_W_from_rigidity_avgs hl hq hb_min hb_min1 hb_lo hb_hi hbq_lo hbq_le1
    hη0_pos hpBad_pos rfl rfl hbbq hηerr_pos hηerr_b8 hQ_nn hδm_nn hδs_nn
    hsmall.2.2.2.1 hsmall.2.2.2.2.1 hsmall.2.2.2.2.2 hVinv_le hτ (tau_sec_supp l β q)
    (tau_sec_comm_L_op l β q) E0 n0 mBar hn0 hmBar
    (hE0_Q.trans_eq (by dsimp only [Q_bd]; ring)) hE0_drift
    (fun S A hA => (hE0_supp S A hA).trans_eq (by dsimp only [δ_s]; ring))
    (fun u hu h1 h2 h3 a c => hKrig l (by omega) b_q hbq_lo hbq_le1 u hu h1 h2 h3 a c)
    havg1 havg2 havg3

end SectorRigidity

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
