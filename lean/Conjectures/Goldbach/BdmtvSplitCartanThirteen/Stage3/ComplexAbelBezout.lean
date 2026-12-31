import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelResidue

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Bézout Degree-Count Completeness, Holomorphic Divided Differences & Parametrized IFT)

Provides the three clean analytic-algebraic engines used by `Stage3/ComplexAbelAddition.lean`:
1. `cubicDetPoly_natDegree_le` & `cubic_zeros_complete_and_simple`: given `m` distinct unramified
   affine zeros of a cubic `F` on `Q_f(x, y, 1) = 0` with `cubicDetPoly F ≠ 0`, bounds
   `deg_Y(cubicDetPoly F) ≤ 12 - k₀ - k₁ - k₂` from large-`‖y‖` asymptotics and simultaneously
   deduces completeness (`hAll`), simplicity (`hSimple`), and automatic non-degeneracy at infinity.
2. `divDiff`: holomorphic divided difference `∫_0^1 deriv φ (a + s (b - a)) ds` with
   `divDiff_self`, `divDiff_mul_sub`, `divDiff_continuousOn`, and coord derivatives.
3. `holo_implicit_param`: multi-parameter holomorphic implicit function theorem on `E × ℂ → ℂ`
   via `HasStrictFDerivAt.toOpenPartialHomeomorph`.
-/

open Polynomial Set Filter Topology
open scoped Classical

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Polynomial Degree Bounds and Bézout Completeness for Cubics on `Q_f(ℂ)` -/

/-- If `‖p.eval y‖ ≤ C * ‖y‖ ^ d` for all `y : ℂ` with `R ≤ ‖y‖`, then `p.natDegree ≤ d`. -/
lemma natDegree_le_of_poly_bound (p : ℂ[X]) {d : ℕ} {C R : ℝ}
    (hbd : ∀ y : ℂ, R ≤ ‖y‖ → ‖p.eval y‖ ≤ C * ‖y‖ ^ d) :
    p.natDegree ≤ d := by
  by_cases hp : p = 0
  · simp [hp]
  · by_contra hgt
    push Not at hgt
    set lc := ‖p.leadingCoeff‖
    have hlc : 0 < lc := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    set Ssum : ℝ := ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖
    have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => norm_nonneg _
    set M : ℝ := max (max (max R 1) (2 * Ssum / lc + 1)) (2 * (max C 0 + 1) / lc + 1)
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    set y : ℂ := (M : ℂ)
    have hy_norm : ‖y‖ = M := by
      simp [y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    have hsplit : p.eval y = p.leadingCoeff * y ^ p.natDegree +
        ∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
    have htail : ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i‖ ≤ (lc / 2) * M ^ p.natDegree := by
      cases hdeg : p.natDegree with
      | zero => simp; positivity
      | succ k =>
        have h1 : ‖∑ i ∈ Finset.range (k + 1), p.coeff i * y ^ i‖ ≤
            ∑ i ∈ Finset.range (k + 1), ‖p.coeff i‖ * M ^ i := by
          calc _ ≤ ∑ i ∈ Finset.range (k + 1), ‖p.coeff i * y ^ i‖ := norm_sum_le _ _
            _ = _ := by congr 1; ext i; rw [norm_mul, norm_pow, hy_norm]
        have h2 : ∑ i ∈ Finset.range (k + 1), ‖p.coeff i‖ * M ^ i ≤ Ssum * M ^ k := by
          have hSe : Ssum = ∑ i ∈ Finset.range (k + 1), ‖p.coeff i‖ := by dsimp [Ssum]; rw [hdeg]
          rw [hSe, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
            (norm_nonneg _)
        have hM_big : 2 * Ssum / lc < M :=
          lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
        have hS_lt : Ssum ≤ (lc / 2) * M := by
          have := (div_lt_iff₀ hlc).mp hM_big; linarith
        have h3 : Ssum * M ^ k ≤ (lc / 2) * M ^ (k + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg hMpos.le k]
        exact le_trans h1 (le_trans h2 h3)
    have hlow : (lc / 2) * M ^ p.natDegree ≤ ‖p.eval y‖ := by
      have hrev := norm_sub_norm_le (p.leadingCoeff * y ^ p.natDegree)
        (-(∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i))
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_mul, norm_pow, hy_norm] at hrev
      linarith
    have hup := hbd y (by rw [hy_norm]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    rw [hy_norm] at hup
    have hC_le : C * M ^ d ≤ (max C 0 + 1) * M ^ d :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (by positivity)
    have hpow : M ^ (d + 1) ≤ M ^ p.natDegree := pow_le_pow_right₀ hM1 (by omega)
    have h1 : (lc / 2) * M ^ (d + 1) ≤ (max C 0 + 1) * M ^ d :=
      le_trans (mul_le_mul_of_nonneg_left hpow (by positivity)) (le_trans hlow (le_trans hup hC_le))
    rw [pow_succ] at h1
    have hMd : 0 < M ^ d := by positivity
    have h2 : (lc / 2) * M ≤ max C 0 + 1 :=
      le_of_mul_le_mul_right (by linarith : ((lc / 2) * M) * M ^ d ≤ (max C 0 + 1) * M ^ d) hMd
    have hM2 : 2 * (max C 0 + 1) / lc < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hM3 : 2 * (max C 0 + 1) < M * lc := (div_lt_iff₀ hlc).mp hM2
    linarith

/-- The resultant polynomial `D_F(Y) = det(M_F) ∈ ℂ[Y]` of a cubic `F : Fin 10 → ℂ` with `Q_f`. -/
noncomputable def cubicDetPoly (F : Fin 10 → ℂ) : ℂ[X] :=
  let F_red : (ℂ[X])[X] := Polynomial.modByMonic (evalV3PolyY F) (Stage2.qfPolyY ℂ)
  let a₂ : ℂ[X] := -Polynomial.X ^ 2 - 3
  let a₁ : ℂ[X] := Polynomial.X ^ 3 + 2 * Polynomial.X + 1
  let a₀ : ℂ[X] := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  (mulMatCubic a₂ a₁ a₀ (F_red.coeff 0) (F_red.coeff 1) (F_red.coeff 2)).det

/-- `cubicDetPoly F` evaluates at every `y : ℂ` to `F(r₀, y, 1) * F(r₁, y, 1) * F(r₂, y, 1)`. -/
lemma cubicDetPoly_eval_roots (F : Fin 10 → ℂ) (y r₀ r₁ r₂ : ℂ)
    (hfac : qfAtY y = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂))
    (ha2 : -(r₀ + r₁ + r₂) = -y ^ 2 - 3)
    (ha1 : r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = y ^ 3 + 2 * y + 1)
    (ha0 : -(r₀ * r₁ * r₂) = y ^ 2 - 3 * y + 1) :
    (cubicDetPoly F).eval y = evalV3 F r₀ y 1 * evalV3 F r₁ y 1 * evalV3 F r₂ y 1 := by
  let F_red : (ℂ[X])[X] := Polynomial.modByMonic (evalV3PolyY F) (Stage2.qfPolyY ℂ)
  have hF_red_eval : ∀ x : ℂ, qfPoly x y 1 = 0 →
      (F_red.coeff 0).eval y + (F_red.coeff 1).eval y * x + (F_red.coeff 2).eval y * x ^ 2 =
        evalV3 F x y 1 := by
    intro x hQxy
    have hdeg_lt : F_red.degree < (Stage2.qfPolyY ℂ).degree :=
      Polynomial.degree_modByMonic_lt _ (Stage2.qfPolyY_monic ℂ)
    have hnat_lt : F_red.natDegree < 3 := by
      by_cases h0 : F_red = 0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0,
          Polynomial.degree_eq_natDegree (Stage2.qfPolyY_monic ℂ).ne_zero,
          Stage2.qfPolyY_natDegree] at hdeg_lt
        exact WithBot.coe_lt_coe.mp hdeg_lt
    have hdiv := Polynomial.modByMonic_add_div (evalV3PolyY F) (Stage2.qfPolyY ℂ)
    have hev := congrArg (fun P : (ℂ[X])[X] => (P.map (Polynomial.evalRingHom y)).eval x) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      evalV3PolyY_eval] at hev
    have hq0 : ((Stage2.qfPolyY ℂ).map (Polynomial.evalRingHom y)).eval x = 0 := by
      change (qfAtY y).eval x = 0; rw [qfAtY_eval, hQxy]
    rw [hq0, zero_mul, add_zero] at hev
    have hF_sum : (F_red.map (Polynomial.evalRingHom y)).eval x =
        (F_red.coeff 0).eval y + (F_red.coeff 1).eval y * x + (F_red.coeff 2).eval y * x ^ 2 := by
      rw [Polynomial.eval_eq_sum_range' (n := 3) (by
        calc (F_red.map (Polynomial.evalRingHom y)).natDegree ≤ F_red.natDegree := Polynomial.natDegree_map_le
          _ < 3 := hnat_lt)]
      simp [Finset.sum_range_succ, Polynomial.coeff_map]
    rw [← hF_sum, hev]
  have hQr0 : qfPoly r₀ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
  have hQr1 : qfPoly r₁ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
  have hQr2 : qfPoly r₂ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
  dsimp only [cubicDetPoly]
  rw [show ((mulMatCubic (-Polynomial.X ^ 2 - 3) (Polynomial.X ^ 3 + 2 * Polynomial.X + 1)
      (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) (F_red.coeff 0) (F_red.coeff 1) (F_red.coeff 2)).det).eval y =
      ((mulMatCubic (-Polynomial.X ^ 2 - 3) (Polynomial.X ^ 3 + 2 * Polynomial.X + 1)
      (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) (F_red.coeff 0) (F_red.coeff 1) (F_red.coeff 2)).map
        (Polynomial.evalRingHom y)).det from RingHom.map_det (Polynomial.evalRingHom y) _]
  rw [mulMatCubic_map]
  have ea2 : Polynomial.evalRingHom y (-Polynomial.X ^ 2 - 3 : ℂ[X]) = -(r₀ + r₁ + r₂) := by
    simp [ha2]
  have ea1 : Polynomial.evalRingHom y (Polynomial.X ^ 3 + 2 * Polynomial.X + 1 : ℂ[X]) =
      r₀ * r₁ + r₀ * r₂ + r₁ * r₂ := by simp [ha1]
  have ea0 : Polynomial.evalRingHom y (Polynomial.X ^ 2 - 3 * Polynomial.X + 1 : ℂ[X]) =
      -(r₀ * r₁ * r₂) := by simp [ha0]
  rw [ea2, ea1, ea0, mulMatCubic_det_roots]
  simp only [Polynomial.coe_evalRingHom, hF_red_eval r₀ hQr0, hF_red_eval r₁ hQr1, hF_red_eval r₂ hQr2]

/-- Order-of-vanishing bound for `evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)` along `s * v + O(s²)`. -/
private lemma evalV3_order_upper (F : Fin 10 → ℂ) (x₀ y₀ z₀ vx vy vz : ℂ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (C δ : ℝ), 0 < δ ∧ 0 ≤ C ∧ ∀ (s dx dy dz : ℂ), ‖s‖ ≤ δ →
      ‖dx - s * vx‖ ≤ M * ‖s‖ ^ 2 → ‖dy - s * vy‖ ≤ M * ‖s‖ ^ 2 → ‖dz - s * vz‖ ≤ M * ‖s‖ ^ 2 →
      ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ ≤
        C * ‖s‖ ^ (if evalV3 F x₀ y₀ z₀ ≠ 0 then 0 else
          if evalV3Dx F x₀ y₀ z₀ * vx + evalV3Dy F x₀ y₀ z₀ * vy + evalV3Dz F x₀ y₀ z₀ * vz ≠ 0
          then 1 else 2) := by
  obtain ⟨KF, hKF0, hKF⟩ := evalV3_taylor_bound F x₀ y₀ z₀
  set V : ℝ := ‖vx‖ + ‖vy‖ + ‖vz‖ + 1
  have hV : 1 ≤ V := by dsimp [V]; linarith [norm_nonneg vx, norm_nonneg vy, norm_nonneg vz]
  set L_F : ℝ := ‖evalV3Dx F x₀ y₀ z₀‖ + ‖evalV3Dy F x₀ y₀ z₀‖ + ‖evalV3Dz F x₀ y₀ z₀‖ + 1
  have hLF : 1 ≤ L_F := by
    dsimp [L_F]; linarith [norm_nonneg (evalV3Dx F x₀ y₀ z₀), norm_nonneg (evalV3Dy F x₀ y₀ z₀),
      norm_nonneg (evalV3Dz F x₀ y₀ z₀)]
  set δ : ℝ := min 1 (1 / (V + M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  set C : ℝ := ‖evalV3 F x₀ y₀ z₀‖ + L_F * (V + M) + 3 * KF * (V + M) ^ 2
  refine ⟨C, δ, hδ, by dsimp [C]; positivity, fun s dx dy dz hs hdx hdy hdz => ?_⟩
  have hs1 : ‖s‖ ≤ 1 := le_trans hs (min_le_left _ _)
  have hs2 : ‖s‖ ≤ 1 / (V + M + 1) := le_trans hs (min_le_right _ _)
  have hVM_le : (V + M) * ‖s‖ ≤ 1 := by
    have h1 : (V + M + 1) * ‖s‖ ≤ 1 := (le_div_iff₀' (by linarith)).mp hs2 |>.trans_eq (by ring)
    nlinarith [norm_nonneg s]
  have hs_sq : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
  have hbx : ‖dx‖ ≤ (V + M) * ‖s‖ := by
    have h := norm_add_le (dx - s * vx) (s * vx); rw [sub_add_cancel, norm_mul] at h
    have hv : ‖vx‖ ≤ V := by dsimp [V]; linarith [norm_nonneg vy, norm_nonneg vz]
    nlinarith [norm_nonneg s]
  have hby : ‖dy‖ ≤ (V + M) * ‖s‖ := by
    have h := norm_add_le (dy - s * vy) (s * vy); rw [sub_add_cancel, norm_mul] at h
    have hv : ‖vy‖ ≤ V := by dsimp [V]; linarith [norm_nonneg vx, norm_nonneg vz]
    nlinarith [norm_nonneg s]
  have hbz : ‖dz‖ ≤ (V + M) * ‖s‖ := by
    have h := norm_add_le (dz - s * vz) (s * vz); rw [sub_add_cancel, norm_mul] at h
    have hv : ‖vz‖ ≤ V := by dsimp [V]; linarith [norm_nonneg vx, norm_nonneg vy]
    nlinarith [norm_nonneg s]
  have hF_t := hKF dx dy dz (le_trans hbx hVM_le) (le_trans hby hVM_le) (le_trans hbz hVM_le)
  have hsq_sum : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2 ≤ 3 * (V + M) ^ 2 * ‖s‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg dx) hbx 2
    have h2 := pow_le_pow_left₀ (norm_nonneg dy) hby 2
    have h3 := pow_le_pow_left₀ (norm_nonneg dz) hbz 2
    linarith [show ((V + M) * ‖s‖) ^ 2 = (V + M) ^ 2 * ‖s‖ ^ 2 by ring]
  have hrem2 : KF * (‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2) ≤ 3 * KF * (V + M) ^ 2 * ‖s‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq_sum hKF0).trans_eq (by ring)
  split_ifs with h0 h1
  · simp only [pow_zero, mul_one]
    have hlin : ‖evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz‖ ≤
        L_F * (V + M) := by
      have ha := norm_add_le (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy) (evalV3Dz F x₀ y₀ z₀ * dz)
      have hb := norm_add_le (evalV3Dx F x₀ y₀ z₀ * dx) (evalV3Dy F x₀ y₀ z₀ * dy)
      simp only [norm_mul] at ha hb
      have hVM_s : (V + M) * ‖s‖ ≤ V + M := mul_le_of_le_one_right (by linarith) hs1
      have hx' := mul_le_mul_of_nonneg_left (le_trans hbx hVM_s) (norm_nonneg (evalV3Dx F x₀ y₀ z₀))
      have hy' := mul_le_mul_of_nonneg_left (le_trans hby hVM_s) (norm_nonneg (evalV3Dy F x₀ y₀ z₀))
      have hz' := mul_le_mul_of_nonneg_left (le_trans hbz hVM_s) (norm_nonneg (evalV3Dz F x₀ y₀ z₀))
      dsimp only [L_F]; linarith
    have hrem0 : 3 * KF * (V + M) ^ 2 * ‖s‖ ^ 2 ≤ 3 * KF * (V + M) ^ 2 :=
      mul_le_of_le_one_right (by positivity) (le_trans hs_sq hs1)
    have htri := norm_add_le
      (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
        (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz))
      (evalV3 F x₀ y₀ z₀ + (evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz))
    have hrew : (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
        (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)) +
        (evalV3 F x₀ y₀ z₀ + (evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)) =
        evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) := by ring
    rw [hrew] at htri
    have htri2 := norm_add_le (evalV3 F x₀ y₀ z₀)
      (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)
    dsimp only [C]; linarith
  · push Not at h0
    simp only [pow_one]
    have hlin : ‖evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz‖ ≤
        L_F * (V + M) * ‖s‖ := by
      have ha := norm_add_le (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy) (evalV3Dz F x₀ y₀ z₀ * dz)
      have hb := norm_add_le (evalV3Dx F x₀ y₀ z₀ * dx) (evalV3Dy F x₀ y₀ z₀ * dy)
      simp only [norm_mul] at ha hb
      have hx' := mul_le_mul_of_nonneg_left hbx (norm_nonneg (evalV3Dx F x₀ y₀ z₀))
      have hy' := mul_le_mul_of_nonneg_left hby (norm_nonneg (evalV3Dy F x₀ y₀ z₀))
      have hz' := mul_le_mul_of_nonneg_left hbz (norm_nonneg (evalV3Dz F x₀ y₀ z₀))
      have hposVM : 0 ≤ (V + M) * ‖s‖ := by positivity
      dsimp only [L_F]; linarith
    have hrem1 : 3 * KF * (V + M) ^ 2 * ‖s‖ ^ 2 ≤ 3 * KF * (V + M) ^ 2 * ‖s‖ :=
      mul_le_mul_of_nonneg_left hs_sq (by positivity)
    have htri := norm_add_le
      (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
        (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz))
      (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)
    have hrew : (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
        (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)) +
        (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz) =
        evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) := by rw [h0]; ring
    rw [hrew] at htri
    have hC1 : (L_F * (V + M) + 3 * KF * (V + M) ^ 2) * ‖s‖ ≤ C * ‖s‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [norm_nonneg (evalV3 F x₀ y₀ z₀)]) (norm_nonneg s)
    linarith
  · push Not at h0 h1
    have herr : ‖evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) +
        evalV3Dy F x₀ y₀ z₀ * (dy - s * vy) + evalV3Dz F x₀ y₀ z₀ * (dz - s * vz)‖ ≤
        L_F * M * ‖s‖ ^ 2 := by
      have ha := norm_add_le
        (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) + evalV3Dy F x₀ y₀ z₀ * (dy - s * vy))
        (evalV3Dz F x₀ y₀ z₀ * (dz - s * vz))
      have hb := norm_add_le
        (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx)) (evalV3Dy F x₀ y₀ z₀ * (dy - s * vy))
      simp only [norm_mul] at ha hb
      have hx' := mul_le_mul_of_nonneg_left hdx (norm_nonneg (evalV3Dx F x₀ y₀ z₀))
      have hy' := mul_le_mul_of_nonneg_left hdy (norm_nonneg (evalV3Dy F x₀ y₀ z₀))
      have hz' := mul_le_mul_of_nonneg_left hdz (norm_nonneg (evalV3Dz F x₀ y₀ z₀))
      have hposM : 0 ≤ M * ‖s‖ ^ 2 := by positivity
      dsimp only [L_F]; linarith
    have hrew : evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) =
        (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
          (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
            evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)) +
        (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) +
          evalV3Dy F x₀ y₀ z₀ * (dy - s * vy) + evalV3Dz F x₀ y₀ z₀ * (dz - s * vz)) := by
      have hlin0 : evalV3Dx F x₀ y₀ z₀ * (s * vx) + evalV3Dy F x₀ y₀ z₀ * (s * vy) +
          evalV3Dz F x₀ y₀ z₀ * (s * vz) = 0 := by
        calc _ = s * (evalV3Dx F x₀ y₀ z₀ * vx + evalV3Dy F x₀ y₀ z₀ * vy +
              evalV3Dz F x₀ y₀ z₀ * vz) := by ring
          _ = 0 := by rw [h1, mul_zero]
      rw [h0]; linear_combination hlin0
    have htri := norm_add_le
      (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
        (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
          evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz))
      (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) +
        evalV3Dy F x₀ y₀ z₀ * (dy - s * vy) + evalV3Dz F x₀ y₀ z₀ * (dz - s * vz))
    rw [← hrew] at htri
    have hC2 : (L_F * M + 3 * KF * (V + M) ^ 2) * ‖s‖ ^ 2 ≤ C * ‖s‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖s‖)
      dsimp only [C]; nlinarith [norm_nonneg (evalV3 F x₀ y₀ z₀)]
    linarith

/-- For `‖y‖ ≥ 100`, the 3 roots of `qfAtY y` can be ordered `(x₁, x₂, x₀)` so that
`x₁` is near `0`, `x₂` is near `y + 1`, and `x₀` is near `y² - y + 2`. -/
private lemma large_y_three_ordered_roots {y : ℂ} (hy : 100 ≤ ‖y‖) :
    ∃ x₁ x₂ x₀ : ℂ,
      qfAtY y = (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C x₀) ∧
      -(x₁ + x₂ + x₀) = -y ^ 2 - 3 ∧
      x₁ * x₂ + x₁ * x₀ + x₂ * x₀ = y ^ 3 + 2 * y + 1 ∧
      -(x₁ * x₂ * x₀) = y ^ 2 - 3 * y + 1 ∧
      ‖x₁‖ ≤ 30 / ‖y‖ ∧ ‖x₂ - (y + 1)‖ ≤ 30 / ‖y‖ ∧ ‖x₀ - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖ := by
  have hy_pos : 0 < ‖y‖ := by linarith
  have h30 : 30 / ‖y‖ ≤ 1 := by rw [div_le_iff₀ hy_pos]; linarith
  obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
  have hsum : r₀ + r₁ + r₂ = y ^ 2 + 3 := by linear_combination -ha2
  have hQ0 : qfPoly r₀ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
  have hQ1 : qfPoly r₁ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
  have hQ2 : qfPoly r₂ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
  have hsmall_of_12 : ∀ r : ℂ, (‖r‖ ≤ 30 / ‖y‖ ∨ ‖r - (y + 1)‖ ≤ 30 / ‖y‖) → ‖r‖ ≤ 2 * ‖y‖ := by
    rintro r (h | h)
    · linarith
    · have h1 := norm_add_le (r - (y + 1)) (y + 1); rw [sub_add_cancel] at h1
      have h2 := norm_add_le y 1; simp only [norm_one] at h2
      linarith
  have hy2_norm : ‖y ^ 2 - y + 2‖ ≤ 1.1 * ‖y‖ ^ 2 ∧ 0.9 * ‖y‖ ^ 2 ≤ ‖y ^ 2 - y + 2‖ := by
    have ht : ‖-y + 2‖ ≤ 0.1 * ‖y‖ ^ 2 := by
      have := norm_add_le (-y) 2; simp only [norm_neg, Complex.norm_ofNat] at this; nlinarith
    have ha := norm_add_le (y ^ 2) (-y + 2)
    have hb := norm_sub_norm_le (y ^ 2) (y - 2)
    have hneg : ‖y - 2‖ = ‖-y + 2‖ := by rw [← norm_neg]; congr 1; ring
    have hadd : y ^ 2 + (-y + 2) = y ^ 2 - y + 2 := by ring
    have hsub : y ^ 2 - (y - 2) = y ^ 2 - y + 2 := by ring
    rw [hadd, norm_pow] at ha; rw [hsub, norm_pow, hneg] at hb
    constructor <;> linarith
  -- Pair (b, c) with sum close to y + 1 splits into one near 0 and one near y + 1!
  have hpair : ∀ b c : ℂ, (‖b‖ ≤ 30 / ‖y‖ ∨ ‖b - (y + 1)‖ ≤ 30 / ‖y‖) →
      (‖c‖ ≤ 30 / ‖y‖ ∨ ‖c - (y + 1)‖ ≤ 30 / ‖y‖) →
      ‖(b + c) - (y + 1)‖ ≤ 1 →
      (‖b‖ ≤ 30 / ‖y‖ ∧ ‖c - (y + 1)‖ ≤ 30 / ‖y‖) ∨
      (‖c‖ ≤ 30 / ‖y‖ ∧ ‖b - (y + 1)‖ ≤ 30 / ‖y‖) := by
    intro b c hb hc hbc
    have hy1_ge : 99 ≤ ‖y + 1‖ := by
      have := norm_sub_norm_le y (-1 : ℂ); simp at this; linarith
    rcases hb with hb1 | hb2 <;> rcases hc with hc1 | hc2
    · exfalso
      have h1 := norm_add_le b c
      have h2 := norm_sub_norm_le (y + 1) (b + c); rw [norm_sub_rev] at h2
      linarith
    · exact Or.inl ⟨hb1, hc2⟩
    · exact Or.inr ⟨hc1, hb2⟩
    · exfalso
      have hrew : (b - (y + 1)) + (c - (y + 1)) = ((b + c) - (y + 1)) - (y + 1) := by ring
      have h1 := norm_add_le (b - (y + 1)) (c - (y + 1))
      rw [hrew] at h1
      have h2 : ‖y + 1‖ - ‖(b + c) - (y + 1)‖ ≤ ‖((b + c) - (y + 1)) - (y + 1)‖ := by
        rw [norm_sub_rev ((b + c) - (y + 1)) (y + 1)]
        exact norm_sub_norm_le (y + 1) ((b + c) - (y + 1))
      linarith
  -- Helper: given a in B0 and b, c NOT in B0, finish!
  have hfinish : ∀ a b c : ℂ,
      qfAtY y = (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c) *
        (Polynomial.X - Polynomial.C a) →
      a + b + c = y ^ 2 + 3 →
      -(b + c + a) = -y ^ 2 - 3 →
      b * c + b * a + c * a = y ^ 3 + 2 * y + 1 →
      -(b * c * a) = y ^ 2 - 3 * y + 1 →
      ‖a - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖ →
      (‖b‖ ≤ 30 / ‖y‖ ∨ ‖b - (y + 1)‖ ≤ 30 / ‖y‖) →
      (‖c‖ ≤ 30 / ‖y‖ ∨ ‖c - (y + 1)‖ ≤ 30 / ‖y‖) →
      ∃ x₁ x₂ x₀ : ℂ,
        qfAtY y = (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
          (Polynomial.X - Polynomial.C x₀) ∧
        -(x₁ + x₂ + x₀) = -y ^ 2 - 3 ∧
        x₁ * x₂ + x₁ * x₀ + x₂ * x₀ = y ^ 3 + 2 * y + 1 ∧
        -(x₁ * x₂ * x₀) = y ^ 2 - 3 * y + 1 ∧
        ‖x₁‖ ≤ 30 / ‖y‖ ∧ ‖x₂ - (y + 1)‖ ≤ 30 / ‖y‖ ∧ ‖x₀ - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖ := by
    intro a b c hf hs h2 h1 h0 ha hb hc
    have hbc_sum : (b + c) - (y + 1) = -(a - (y ^ 2 - y + 2)) := by linear_combination hs
    have hbc_le : ‖(b + c) - (y + 1)‖ ≤ 1 := by rw [hbc_sum, norm_neg]; linarith
    rcases hpair b c hb hc hbc_le with ⟨hb1, hc2⟩ | ⟨hc1, hb2⟩
    · exact ⟨b, c, a, hf, h2, h1, h0, hb1, hc2, ha⟩
    · exact ⟨c, b, a, by rw [hf]; ring, by linear_combination h2, by linear_combination h1,
        by linear_combination h0, hc1, hb2, ha⟩
  -- Helper: two roots in B0 is impossible!
  have hno_two_B0 : ∀ a b c : ℂ, a + b + c = y ^ 2 + 3 →
      ‖a - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖ → ‖b - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖ →
      (‖c‖ ≤ 30 / ‖y‖ ∨ ‖c - (y + 1)‖ ≤ 30 / ‖y‖ ∨ ‖c - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖) → False := by
    intro a b c hs ha hb hc
    rcases hc with hc12 | hc12 | hc0
    · have hcs := hsmall_of_12 c (Or.inl hc12)
      have hrew : y ^ 2 - 2 * y + 1 = ((a + b + c) - (y ^ 2 + 3)) -
          ((a - (y ^ 2 - y + 2)) + (b - (y ^ 2 - y + 2)) + c) := by ring
      rw [hs, sub_self, zero_sub] at hrew
      have hup : ‖y ^ 2 - 2 * y + 1‖ ≤ 2 + 2 * ‖y‖ := by
        rw [hrew, norm_neg]
        have h1 := norm_add_le ((a - (y ^ 2 - y + 2)) + (b - (y ^ 2 - y + 2))) c
        have h2 := norm_add_le (a - (y ^ 2 - y + 2)) (b - (y ^ 2 - y + 2))
        linarith
      have hlow : ‖y‖ ^ 2 - 2 * ‖y‖ - 1 ≤ ‖y ^ 2 - 2 * y + 1‖ := by
        have h1 := norm_sub_norm_le (y ^ 2) (2 * y - 1)
        have h2 := norm_sub_le (2 * y) 1
        simp only [norm_pow, norm_mul, Complex.norm_ofNat, norm_one] at h1 h2
        have heq : y ^ 2 - (2 * y - 1) = y ^ 2 - 2 * y + 1 := by ring
        rw [heq] at h1; linarith
      nlinarith
    · have hcs := hsmall_of_12 c (Or.inr hc12)
      have hrew : y ^ 2 - 2 * y + 1 = ((a + b + c) - (y ^ 2 + 3)) -
          ((a - (y ^ 2 - y + 2)) + (b - (y ^ 2 - y + 2)) + c) := by ring
      rw [hs, sub_self, zero_sub] at hrew
      have hup : ‖y ^ 2 - 2 * y + 1‖ ≤ 2 + 2 * ‖y‖ := by
        rw [hrew, norm_neg]
        have h1 := norm_add_le ((a - (y ^ 2 - y + 2)) + (b - (y ^ 2 - y + 2))) c
        have h2 := norm_add_le (a - (y ^ 2 - y + 2)) (b - (y ^ 2 - y + 2))
        linarith
      have hlow : ‖y‖ ^ 2 - 2 * ‖y‖ - 1 ≤ ‖y ^ 2 - 2 * y + 1‖ := by
        have h1 := norm_sub_norm_le (y ^ 2) (2 * y - 1)
        have h2 := norm_sub_le (2 * y) 1
        simp only [norm_pow, norm_mul, Complex.norm_ofNat, norm_one] at h1 h2
        have heq : y ^ 2 - (2 * y - 1) = y ^ 2 - 2 * y + 1 := by ring
        rw [heq] at h1; linarith
      nlinarith
    · have hrew : 2 * y ^ 2 - 3 * y + 3 =
          ((a + b + c) - (y ^ 2 + 3)) - ((a - (y ^ 2 - y + 2)) + (b - (y ^ 2 - y + 2)) + (c - (y ^ 2 - y + 2))) := by ring
      rw [hs, sub_self, zero_sub] at hrew
      have hup : ‖2 * y ^ 2 - 3 * y + 3‖ ≤ 3 := by
        rw [hrew, norm_neg]
        have h1 := norm_add_le ((a - (y ^ 2 - y + 2)) + (b - (y ^ 2 - y + 2))) (c - (y ^ 2 - y + 2))
        have h2 := norm_add_le (a - (y ^ 2 - y + 2)) (b - (y ^ 2 - y + 2))
        linarith
      have hlow : 2 * ‖y‖ ^ 2 - 3 * ‖y‖ - 3 ≤ ‖2 * y ^ 2 - 3 * y + 3‖ := by
        have h1 := norm_sub_norm_le (2 * y ^ 2) (3 * y - 3)
        have h2 := norm_sub_le (3 * y) 3
        simp only [norm_mul, norm_pow, Complex.norm_ofNat] at h1 h2
        have heq : 2 * y ^ 2 - (3 * y - 3) = 2 * y ^ 2 - 3 * y + 3 := by ring
        rw [heq] at h1; linarith
      nlinarith
  have hc0 := large_y_branch_classification hy hQ0
  have hc1 := large_y_branch_classification hy hQ1
  have hc2 := large_y_branch_classification hy hQ2
  rcases hc0 with h0_12 | h0_12 | h0_0
  · rcases hc1 with h1_12 | h1_12 | h1_0
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inl h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inl h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inl h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inl h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inl h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inr h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exact hfinish r₂ r₀ r₁ hfac (by linear_combination hsum) ha2 ha1 ha0 h2_0 (Or.inl h0_12) (Or.inl h1_12)
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inl h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inr h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inl h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inl h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inr h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inr h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exact hfinish r₂ r₀ r₁ hfac (by linear_combination hsum) ha2 ha1 ha0 h2_0 (Or.inl h0_12) (Or.inr h1_12)
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exact hfinish r₁ r₀ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h1_0 (Or.inl h0_12) (Or.inl h2_12)
      · exact hfinish r₁ r₀ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h1_0 (Or.inl h0_12) (Or.inr h2_12)
      · exact absurd (hno_two_B0 r₁ r₂ r₀ (by linear_combination hsum) h1_0 h2_0 (Or.inl h0_12)) id
  · rcases hc1 with h1_12 | h1_12 | h1_0
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inr h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inl h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inl h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inr h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inl h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inr h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exact hfinish r₂ r₀ r₁ hfac (by linear_combination hsum) ha2 ha1 ha0 h2_0 (Or.inr h0_12) (Or.inl h1_12)
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inr h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inr h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inl h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exfalso
        have s0 := hsmall_of_12 r₀ (Or.inr h0_12)
        have s1 := hsmall_of_12 r₁ (Or.inr h1_12)
        have s2 := hsmall_of_12 r₂ (Or.inr h2_12)
        have h1 := norm_add_le (r₀ + r₁) r₂; have h2 := norm_add_le r₀ r₁
        rw [hsum] at h1
        have hlow := norm_sub_norm_le (y ^ 2) (-3 : ℂ); simp at hlow
        nlinarith
      · exact hfinish r₂ r₀ r₁ hfac (by linear_combination hsum) ha2 ha1 ha0 h2_0 (Or.inr h0_12) (Or.inr h1_12)
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exact hfinish r₁ r₀ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h1_0 (Or.inr h0_12) (Or.inl h2_12)
      · exact hfinish r₁ r₀ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h1_0 (Or.inr h0_12) (Or.inr h2_12)
      · exact absurd (hno_two_B0 r₁ r₂ r₀ (by linear_combination hsum) h1_0 h2_0 (Or.inr (Or.inl h0_12))) id
  · rcases hc1 with h1_12 | h1_12 | h1_0
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exact hfinish r₀ r₁ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h0_0 (Or.inl h1_12) (Or.inl h2_12)
      · exact hfinish r₀ r₁ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h0_0 (Or.inl h1_12) (Or.inr h2_12)
      · exact absurd (hno_two_B0 r₀ r₂ r₁ (by linear_combination hsum) h0_0 h2_0 (Or.inl h1_12)) id
    · rcases hc2 with h2_12 | h2_12 | h2_0
      · exact hfinish r₀ r₁ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h0_0 (Or.inr h1_12) (Or.inl h2_12)
      · exact hfinish r₀ r₁ r₂ (by rw [hfac]; ring) (by linear_combination hsum) (by linear_combination ha2)
          (by linear_combination ha1) (by linear_combination ha0) h0_0 (Or.inr h1_12) (Or.inr h2_12)
      · exact absurd (hno_two_B0 r₀ r₂ r₁ (by linear_combination hsum) h0_0 h2_0 (Or.inr (Or.inl h1_12))) id
    · exact absurd (hno_two_B0 r₀ r₁ r₂ (by linear_combination hsum) h0_0 h1_0 hc2) id

/-- Sharp degree bound on `cubicDetPoly F` from vanishing orders at `P₀, P₁, P₂`! -/
theorem cubicDetPoly_natDegree_le (F : Fin 10 → ℂ) :
    (cubicDetPoly F).natDegree ≤
      12 -
      (if evalV3 F 1 0 0 ≠ 0 then 0 else if evalV3Dy F 1 0 0 ≠ 0 then 1 else 2) -
      (if evalV3 F 0 1 0 ≠ 0 then 0 else if evalV3Dz F 0 1 0 ≠ 0 then 1 else 2) -
      (if evalV3 F 1 1 0 ≠ 0 then 0 else if evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 then 1 else 2) := by
  set k0 := if evalV3 F 1 0 0 ≠ 0 then 0 else if evalV3Dy F 1 0 0 ≠ 0 then 1 else 2
  set k1 := if evalV3 F 0 1 0 ≠ 0 then 0 else if evalV3Dz F 0 1 0 ≠ 0 then 1 else 2
  set k2 := if evalV3 F 1 1 0 ≠ 0 then 0 else if evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 then 1 else 2
  obtain ⟨C0, δ0, hδ0, hC0, hP0⟩ := evalV3_order_upper F 1 0 0 0 1 0 50 (by norm_num)
  obtain ⟨C1, δ1, hδ1, hC1, hP1⟩ := evalV3_order_upper F 0 1 0 0 0 1 50 (by norm_num)
  obtain ⟨C2, δ2, hδ2, hC2, hP2⟩ := evalV3_order_upper F 1 1 0 1 0 1 50 (by norm_num)
  have hk0_eq : (if evalV3 F 1 0 0 ≠ 0 then 0 else
      if evalV3Dx F 1 0 0 * 0 + evalV3Dy F 1 0 0 * 1 + evalV3Dz F 1 0 0 * 0 ≠ 0 then 1 else 2) = k0 := by
    simp [k0]
  have hk1_eq : (if evalV3 F 0 1 0 ≠ 0 then 0 else
      if evalV3Dx F 0 1 0 * 0 + evalV3Dy F 0 1 0 * 0 + evalV3Dz F 0 1 0 * 1 ≠ 0 then 1 else 2) = k1 := by
    simp [k1]
  have hk2_eq : (if evalV3 F 1 1 0 ≠ 0 then 0 else
      if evalV3Dx F 1 1 0 * 1 + evalV3Dy F 1 1 0 * 0 + evalV3Dz F 1 1 0 * 1 ≠ 0 then 1 else 2) = k2 := by
    simp [k2]
  rw [hk0_eq] at hP0; rw [hk1_eq] at hP1; rw [hk2_eq] at hP2
  set R : ℝ := max 100 (max (1 / δ0) (max (1 / δ1) (1 / δ2)))
  refine natDegree_le_of_poly_bound (cubicDetPoly F) (C := (C1 + 1) * (C2 + 1) * (8 * C0 + 1)) (R := R) fun y hy => ?_
  have hy100 : 100 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < ‖y‖ := by linarith
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hs0 : ‖y⁻¹‖ ≤ δ0 := by
    rw [norm_inv]
    have : 1 / δ0 ≤ ‖y‖ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hy)
    exact (inv_le_iff_one_le_mul₀ hy_pos).mpr ((div_le_iff₀ hδ0).mp this |>.trans_eq (mul_comm _ _))
  have hs1 : ‖y⁻¹‖ ≤ δ1 := by
    rw [norm_inv]
    have : 1 / δ1 ≤ ‖y‖ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy))
    exact (inv_le_iff_one_le_mul₀ hy_pos).mpr ((div_le_iff₀ hδ1).mp this |>.trans_eq (mul_comm _ _))
  have hs2 : ‖y⁻¹‖ ≤ δ2 := by
    rw [norm_inv]
    have : 1 / δ2 ≤ ‖y‖ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy))
    exact (inv_le_iff_one_le_mul₀ hy_pos).mpr ((div_le_iff₀ hδ2).mp this |>.trans_eq (mul_comm _ _))
  obtain ⟨x₁, x₂, x₀, hfac, ha2, ha1, ha0, hx1, hx2, hx0⟩ := large_y_three_ordered_roots hy100
  have hB1 : ‖evalV3 F x₁ y 1‖ ≤ (C1 + 1) * ‖y‖ ^ (3 - k1) := by
    have hdx : ‖x₁ / y - y⁻¹ * 0‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      rw [mul_zero, sub_zero, norm_div, norm_inv, inv_pow, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : 0 ≤ ‖y‖⁻¹)
      have hr : 30 / ‖y‖ * ‖y‖⁻¹ = 30 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
      linarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    have hsc : evalV3 F (0 + x₁ / y) (1 + 0) (0 + y⁻¹) = (y⁻¹) ^ 3 * evalV3 F x₁ y 1 := by
      have ha : 0 + x₁ / y = y⁻¹ * x₁ := by field_simp [hy_ne]; ring
      have hb : (1 + 0 : ℂ) = y⁻¹ * y := by field_simp [hy_ne]; ring
      have hc : 0 + y⁻¹ = y⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hb := hP1 y⁻¹ (x₁ / y) 0 y⁻¹ hs1 hdx (by simp) (by simp)
    simp only [hsc, norm_mul, norm_pow, norm_inv, inv_pow] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖y‖ ^ 3)
    have hL : ‖y‖ ^ 3 * ((‖y‖ ^ 3)⁻¹ * ‖evalV3 F x₁ y 1‖) = ‖evalV3 F x₁ y 1‖ := by field_simp [hy_pos.ne']
    have hk1_le : k1 ≤ 2 := by dsimp [k1]; split_ifs <;> omega
    have hR : ‖y‖ ^ 3 * (C1 * (‖y‖ ^ k1)⁻¹) = C1 * ‖y‖ ^ (3 - k1) := by
      have hpow : ‖y‖ ^ 3 = ‖y‖ ^ (3 - k1) * ‖y‖ ^ k1 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [hy_pos.ne']
    rw [hL, hR] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hB2 : ‖evalV3 F x₂ y 1‖ ≤ (C2 + 1) * ‖y‖ ^ (3 - k2) := by
    have hdx : ‖(x₂ / y - 1) - y⁻¹ * 1‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      have hrew : (x₂ / y - 1) - y⁻¹ * 1 = (x₂ - (y + 1)) / y := by field_simp [hy_ne]; ring
      rw [hrew, norm_div, norm_inv, inv_pow, div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hx2 (by positivity : 0 ≤ ‖y‖⁻¹)
      have hr : 30 / ‖y‖ * ‖y‖⁻¹ = 30 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
      linarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    have hsc : evalV3 F (1 + (x₂ / y - 1)) (1 + 0) (0 + y⁻¹) = (y⁻¹) ^ 3 * evalV3 F x₂ y 1 := by
      have ha : 1 + (x₂ / y - 1) = y⁻¹ * x₂ := by field_simp [hy_ne]; ring
      have hb : (1 + 0 : ℂ) = y⁻¹ * y := by field_simp [hy_ne]; ring
      have hc : 0 + y⁻¹ = y⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hb := hP2 y⁻¹ (x₂ / y - 1) 0 y⁻¹ hs2 hdx (by simp) (by simp)
    simp only [hsc, norm_mul, norm_pow, norm_inv, inv_pow] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖y‖ ^ 3)
    have hL : ‖y‖ ^ 3 * ((‖y‖ ^ 3)⁻¹ * ‖evalV3 F x₂ y 1‖) = ‖evalV3 F x₂ y 1‖ := by field_simp [hy_pos.ne']
    have hk2_le : k2 ≤ 2 := by dsimp [k2]; split_ifs <;> omega
    have hR : ‖y‖ ^ 3 * (C2 * (‖y‖ ^ k2)⁻¹) = C2 * ‖y‖ ^ (3 - k2) := by
      have hpow : ‖y‖ ^ 3 = ‖y‖ ^ (3 - k2) * ‖y‖ ^ k2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [hy_pos.ne']
    rw [hL, hR] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hB0 : ‖evalV3 F x₀ y 1‖ ≤ (8 * C0 + 1) * ‖y‖ ^ (6 - k0) := by
    set e : ℂ := x₀ - (y ^ 2 - y + 2)
    have he1 : ‖e‖ ≤ 1 := le_trans hx0 (by rw [div_le_iff₀ hy_pos]; linarith)
    have hx_eq : x₀ = y ^ 2 - y + 2 + e := by dsimp [e]; ring
    have hx_low : ‖y‖ ^ 2 / 2 ≤ ‖x₀‖ := by
      have ht : ‖-y + 2 + e‖ ≤ ‖y‖ ^ 2 / 2 := by
        have h1 := norm_add_le (-y + 2) e; have h2 := norm_add_le (-y) 2
        simp only [norm_neg, Complex.norm_ofNat] at h2; nlinarith
      have hrev := norm_sub_norm_le (y ^ 2) (-(-y + 2 + e))
      rw [sub_neg_eq_add, norm_neg, norm_pow] at hrev
      have hrew : y ^ 2 + (-y + 2 + e) = x₀ := by rw [hx_eq]; ring
      rw [hrew] at hrev; linarith
    have hx_up : ‖x₀‖ ≤ 2 * ‖y‖ ^ 2 := by
      rw [hx_eq]
      have h1 := norm_add_le (y ^ 2 - y + 2) e; have h2 := norm_add_le (y ^ 2 - y) 2
      have h3 := norm_sub_le (y ^ 2) y
      simp only [Complex.norm_ofNat, norm_pow] at h2 h3; nlinarith
    have hx_ne : x₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx_low)
    have hdy : ‖y / x₀ - y⁻¹ * 1‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      have hnum : y ^ 2 - x₀ = y - 2 - e := by rw [hx_eq]; ring
      have hrew : y / x₀ - y⁻¹ * 1 = (y - 2 - e) / (y * x₀) := by field_simp [hy_ne, hx_ne]; linear_combination hnum
      rw [hrew, norm_div, norm_mul, norm_inv, inv_pow]
      have hnum_le : ‖y - 2 - e‖ ≤ 2 * ‖y‖ := by
        have h1 := norm_sub_le (y - 2) e; have h2 := norm_sub_le y 2
        simp only [Complex.norm_ofNat] at h2; linarith
      calc ‖y - 2 - e‖ / (‖y‖ * ‖x₀‖) ≤ (2 * ‖y‖) / (‖y‖ * (‖y‖ ^ 2 / 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) (mul_le_mul_of_nonneg_left hx_low hy_pos.le)
        _ = 4 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']; ring
        _ ≤ 50 * (‖y‖ ^ 2)⁻¹ := by nlinarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    have hdz : ‖x₀⁻¹ - y⁻¹ * 0‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      rw [mul_zero, sub_zero, norm_inv, norm_inv, inv_pow]
      calc ‖x₀‖⁻¹ ≤ (‖y‖ ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hx_low
        _ = 2 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
        _ ≤ 50 * (‖y‖ ^ 2)⁻¹ := by nlinarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    have hsc : evalV3 F (1 + 0) (0 + y / x₀) (0 + x₀⁻¹) = (x₀⁻¹) ^ 3 * evalV3 F x₀ y 1 := by
      have ha : (1 + 0 : ℂ) = x₀⁻¹ * x₀ := by field_simp [hx_ne]; ring
      have hb : 0 + y / x₀ = x₀⁻¹ * y := by field_simp [hx_ne]; ring
      have hc : 0 + x₀⁻¹ = x₀⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hb := hP0 y⁻¹ 0 (y / x₀) x₀⁻¹ hs0 (by simp) hdy hdz
    simp only [hsc, norm_mul, norm_pow, norm_inv, inv_pow] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖x₀‖ ^ 3)
    have hL : ‖x₀‖ ^ 3 * ((‖x₀‖ ^ 3)⁻¹ * ‖evalV3 F x₀ y 1‖) = ‖evalV3 F x₀ y 1‖ := by
      field_simp [norm_ne_zero_iff.mpr hx_ne]
    rw [hL] at hmul
    have hx3 : ‖x₀‖ ^ 3 ≤ 8 * ‖y‖ ^ 6 := by
      calc ‖x₀‖ ^ 3 ≤ (2 * ‖y‖ ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg x₀) hx_up 3
        _ = 8 * ‖y‖ ^ 6 := by ring
    have hk0_le : k0 ≤ 2 := by dsimp [k0]; split_ifs <;> omega
    have hR : 8 * ‖y‖ ^ 6 * (C0 * (‖y‖ ^ k0)⁻¹) = 8 * C0 * ‖y‖ ^ (6 - k0) := by
      have hpow : ‖y‖ ^ 6 = ‖y‖ ^ (6 - k0) * ‖y‖ ^ k0 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [hy_pos.ne']
    have hstep : ‖evalV3 F x₀ y 1‖ ≤ 8 * C0 * ‖y‖ ^ (6 - k0) := by
      calc ‖evalV3 F x₀ y 1‖ ≤ ‖x₀‖ ^ 3 * (C0 * (‖y‖ ^ k0)⁻¹) := hmul
        _ ≤ 8 * ‖y‖ ^ 6 * (C0 * (‖y‖ ^ k0)⁻¹) := mul_le_mul_of_nonneg_right hx3 (by positivity)
        _ = 8 * C0 * ‖y‖ ^ (6 - k0) := hR
    exact le_trans hstep (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [cubicDetPoly_eval_roots F y x₁ x₂ x₀ hfac ha2 ha1 ha0, norm_mul, norm_mul]
  have hm1 : ‖evalV3 F x₁ y 1‖ * ‖evalV3 F x₂ y 1‖ ≤ ((C1 + 1) * ‖y‖ ^ (3 - k1)) * ((C2 + 1) * ‖y‖ ^ (3 - k2)) :=
    mul_le_mul hB1 hB2 (norm_nonneg _) (by positivity)
  have hm2 : ‖evalV3 F x₁ y 1‖ * ‖evalV3 F x₂ y 1‖ * ‖evalV3 F x₀ y 1‖ ≤
      ((C1 + 1) * ‖y‖ ^ (3 - k1)) * ((C2 + 1) * ‖y‖ ^ (3 - k2)) * ((8 * C0 + 1) * ‖y‖ ^ (6 - k0)) :=
    mul_le_mul hm1 hB0 (norm_nonneg _) (by positivity)
  have hk0_le : k0 ≤ 2 := by dsimp [k0]; split_ifs <;> omega
  have hk1_le : k1 ≤ 2 := by dsimp [k1]; split_ifs <;> omega
  have hk2_le : k2 ≤ 2 := by dsimp [k2]; split_ifs <;> omega
  have hexp : (3 - k1) + (3 - k2) + (6 - k0) = 12 - k0 - k1 - k2 := by omega
  calc ‖evalV3 F x₁ y 1‖ * ‖evalV3 F x₂ y 1‖ * ‖evalV3 F x₀ y 1‖
      ≤ ((C1 + 1) * ‖y‖ ^ (3 - k1)) * ((C2 + 1) * ‖y‖ ^ (3 - k2)) * ((8 * C0 + 1) * ‖y‖ ^ (6 - k0)) := hm2
    _ = (C1 + 1) * (C2 + 1) * (8 * C0 + 1) * (‖y‖ ^ (3 - k1) * ‖y‖ ^ (3 - k2) * ‖y‖ ^ (6 - k0)) := by ring
    _ = (C1 + 1) * (C2 + 1) * (8 * C0 + 1) * ‖y‖ ^ (12 - k0 - k1 - k2) := by
        rw [← pow_add, ← pow_add, hexp]

/-- **Universal Bézout Completeness & Simplicity Theorem on `Q_f(ℂ)`**:
If `D := cubicDetPoly F ≠ 0` has `D.natDegree ≤ m`, and `Z : Fin m → ℂ × ℂ` lists `m` affine
zeros of `F` on `Q_f(x, y, 1) = 0` with pairwise distinct unramified `y`-coordinates, then:
1. `hAll`: EVERY affine zero `(x, y)` of `F` on `Q_f(x, y, 1) = 0` equals `Z j` for some `j`.
2. `hSimple`: EVERY `Z j` is a simple zero of `F` along `Q_f`.
3. `D.natDegree = m` (so `k0 + k1 + k2 ≤ 12 - m`, forcing automatic non-degeneracy at `P₀, P₁, P₂`!). -/
theorem cubic_zeros_complete_and_simple (F : Fin 10 → ℂ) {m : ℕ} (Z : Fin m → ℂ × ℂ)
    (hD_ne : cubicDetPoly F ≠ 0)
    (hdeg : (cubicDetPoly F).natDegree ≤ m)
    (hQ : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0)
    (hF : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0)
    (hInjY : Function.Injective (fun j => (Z j).2))
    (hUnram : ∀ (j : Fin m) (x : ℂ), qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0) :
    (cubicDetPoly F).natDegree = m ∧
    (∀ x y : ℂ, qfPoly x y 1 = 0 → evalV3 F x y 1 = 0 → ∃ j, Z j = (x, y)) ∧
    (∀ j : Fin m, evalV3Dy F (Z j).1 (Z j).2 1 -
      evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1) ≠ 0) := by
  set D := cubicDetPoly F
  let S : Finset ℂ := Finset.univ.image (fun j => (Z j).2)
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hInjY, Finset.card_fin]
  have hD_root_j : ∀ j : Fin m, D.eval (Z j).2 = 0 := by
    intro j
    obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots (Z j).2
    rw [cubicDetPoly_eval_roots F (Z j).2 r₀ r₁ r₂ hfac ha2 ha1 ha0]
    have h0 : (qfAtY (Z j).2).eval (Z j).1 = 0 := by rw [qfAtY_eval]; exact hQ j
    rw [hfac] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    rcases mul_eq_zero.mp h0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0' | h1'
      · rw [← sub_eq_zero.mp h0', hF j, zero_mul, zero_mul]
      · rw [← sub_eq_zero.mp h1', hF j, mul_zero, zero_mul]
    · rw [← sub_eq_zero.mp h2, hF j, mul_zero]
  have hS_sub : S ⊆ D.roots.toFinset := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (hD_root_j j))
  have hcard_roots : D.roots.card ≤ m := le_trans (Polynomial.card_roots' D) hdeg
  have hle_toFinset : m ≤ D.roots.toFinset.card := hS_card ▸ Finset.card_le_card hS_sub
  have hcard_eq : D.roots.toFinset.card = D.roots.card := by
    have h1 := Multiset.toFinset_card_le D.roots; omega
  have hS_eq : S = D.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hnodup : D.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hcard_eq
  have hdeg_eq : D.natDegree = m := by
    have h1 : m ≤ D.roots.card := by omega
    have h2 := Polynomial.card_roots' D
    omega
  -- Every root y of D is in S AND has multiplicity 1 (so D.derivative.eval y ≠ 0)!
  have hD_deriv_ne : ∀ j : Fin m, D.derivative.eval (Z j).2 ≠ 0 := by
    intro j h0
    have h2 : 2 ≤ D.rootMultiplicity (Z j).2 := by
      -- Since D(y₀) = 0 and D'(y₀) = 0, (X - C y₀)^2 ∣ D!
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hD_root_j j)
      have hq0 : q.eval (Z j).2 = 0 := by
        have hd := congrArg (fun P => P.derivative.eval (Z j).2) hq
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
        rw [h0] at hd
        exact hd.symm
      obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
      have hdvd2 : (Polynomial.X - Polynomial.C (Z j).2) ^ 2 ∣ D :=
        ⟨q₂, by rw [hq, hq₂]; ring⟩
      exact (Polynomial.le_rootMultiplicity_iff hD_ne).mpr hdvd2
    have hcnt : Multiset.count (Z j).2 D.roots ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup (Z j).2
    rw [← Polynomial.count_roots] at h2
    omega
  -- Compute D.derivative.eval (Z j).2 = dF_dy(Z j) * F(x1, y₀, 1) * F(x2, y₀, 1) at each j!
  have hlocal_j : ∀ j : Fin m,
      (∀ x : ℂ, qfPoly x (Z j).2 1 = 0 → evalV3 F x (Z j).2 1 = 0 → x = (Z j).1) ∧
      (evalV3Dy F (Z j).1 (Z j).2 1 -
        evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1) ≠ 0) := by
    intro j
    set x₀ := (Z j).1; set y₀ := (Z j).2
    obtain ⟨r₀, r₁, r₂, hfac0, _, _, _⟩ := qfAtY_exists_roots y₀
    have hx₀_root : x₀ = r₀ ∨ x₀ = r₁ ∨ x₀ = r₂ := by
      have h0 : (qfAtY y₀).eval x₀ = 0 := by rw [qfAtY_eval]; exact hQ j
      rw [hfac0] at h0
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0' | h1'
        · exact Or.inl (sub_eq_zero.mp h0')
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
    obtain ⟨x1, x2, hfac_y0⟩ : ∃ x1 x2 : ℂ,
        qfAtY y₀ = (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x1) *
          (Polynomial.X - Polynomial.C x2) := by
      rcases hx₀_root with rfl | rfl | rfl
      · exact ⟨r₁, r₂, hfac0⟩
      · exact ⟨r₀, r₂, by rw [hfac0]; ring⟩
      · exact ⟨r₀, r₁, by rw [hfac0]; ring⟩
    have hQ1 : qfPoly x1 y₀ 1 = 0 := by rw [← qfAtY_eval, hfac_y0]; simp
    have hQ2 : qfPoly x2 y₀ 1 = 0 := by rw [← qfAtY_eval, hfac_y0]; simp
    have hDx0 : qfDx x₀ y₀ 1 ≠ 0 := hUnram j x₀ (hQ j)
    have hDx1 : qfDx x1 y₀ 1 ≠ 0 := hUnram j x1 hQ1
    have hDx2 : qfDx x2 y₀ 1 ≠ 0 := hUnram j x2 hQ2
    have h01 : x₀ ≠ x1 := fun h => hDx0 (by rw [← qfAtY_deriv_eval, hfac_y0, h]; simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have h02 : x₀ ≠ x2 := fun h => hDx0 (by rw [← qfAtY_deriv_eval, hfac_y0, h]; simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have h12 : x1 ≠ x2 := fun h => hDx1 (by rw [← qfAtY_deriv_eval, hfac_y0, h]; simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have hG_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 q.1 1) := by unfold qfPoly; fun_prop
    obtain ⟨rb0, _, f0, hrb0, _, hf0_0, hf0_p, _, hf0_sm, hf0_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x₀ hG_sm hasFDerivAt_qf_z1_yx' (hQ j) hDx0
    obtain ⟨rb1, _, f1, hrb1, _, hf1_0, hf1_p, _, hf1_sm, hf1_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x1 hG_sm hasFDerivAt_qf_z1_yx' hQ1 hDx1
    obtain ⟨rb2, _, f2, hrb2, _, hf2_0, hf2_p, _, hf2_sm, hf2_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x2 hG_sm hasFDerivAt_qf_z1_yx' hQ2 hDx2
    have hf0_c : ContinuousAt f0 y₀ := hf0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb0)
    have hf1_c : ContinuousAt f1 y₀ := hf1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb1)
    have hf2_c : ContinuousAt f2 y₀ := hf2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb2)
    have hne01 : { y | f0 y - f1 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf1_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf1_0]; exact h01)))
    have hne02 : { y | f0 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf2_0]; exact h02)))
    have hne12 : { y | f1 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf1_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf1_0, hf2_0]; exact h12)))
    have hD_ev : (fun y => D.eval y) =ᶠ[𝓝 y₀]
        (fun y => evalV3 F (f0 y) y 1 * evalV3 F (f1 y) y 1 * evalV3 F (f2 y) y 1) := by
      filter_upwards [Metric.ball_mem_nhds y₀ hrb0, Metric.ball_mem_nhds y₀ hrb1,
        Metric.ball_mem_nhds y₀ hrb2, hne01, hne02, hne12] with y hy0 hy1 hy2 h01' h02' h12'
      have h01y : f0 y ≠ f1 y := sub_ne_zero.mp h01'
      have h02y : f0 y ≠ f2 y := sub_ne_zero.mp h02'
      have h12y : f1 y ≠ f2 y := sub_ne_zero.mp h12'
      have hcop : ∀ {a b : ℂ}, a ≠ b → IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
        intro a b hab
        refine ⟨Polynomial.C ((b - a)⁻¹), Polynomial.C (-(b - a)⁻¹), ?_⟩
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
              Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
            = Polynomial.C ((b - a)⁻¹ * (b - a)) := by simp only [map_sub, map_mul, map_neg]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      have hdvd : (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y)) ∣ qfAtY y :=
        ((hcop h02y).mul_left (hcop h12y)).mul_dvd
          ((hcop h01y).mul_dvd
            (Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf0_p y hy0).1))
            (Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf1_p y hy1).1)))
          (Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf2_p y hy2).1))
      obtain ⟨q, hq⟩ := hdvd
      have hmonP : ((Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y))).Monic :=
        ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
      have hdegP : ((Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y))).natDegree = 3 := by
        rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero
          (Polynomial.monic_X_sub_C _).ne_zero,
          Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      have hq_ne : q ≠ 0 := fun h0 => (qfAtY_monic y).ne_zero (by rw [hq, h0, mul_zero])
      have hdeg_q : q.natDegree = 0 := by
        have hsum := Polynomial.natDegree_mul hmonP.ne_zero hq_ne
        rw [← hq, qfAtY_natDegree, hdegP] at hsum; omega
      have hlc_q : q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hq
        rw [(qfAtY_monic y).leadingCoeff, Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, one_mul] at this
        exact this.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
        have : q.coeff 0 = 1 := by rw [← hdeg_q]; exact hlc_q
        rw [this, map_one]
      have hfac : qfAtY y = (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y)) := by rw [hq, hq1, mul_one]
      have hval : ∀ x : ℂ, x ^ 3 + (-y ^ 2 - 3) * x ^ 2 + (y ^ 3 + 2 * y + 1) * x + (y ^ 2 - 3 * y + 1) =
          x ^ 3 + (-(f0 y + f1 y + f2 y)) * x ^ 2 +
            (f0 y * f1 y + f0 y * f2 y + f1 y * f2 y) * x + (-(f0 y * f1 y * f2 y)) := by
        intro x
        have h1 := qfAtY_eval x y
        rw [hfac] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
        unfold qfPoly at h1; linear_combination -h1
      exact cubicDetPoly_eval_roots F y (f0 y) (f1 y) (f2 y) hfac
        (by linear_combination -(hval 1 + hval (-1)) / 2 + hval 0)
        (by linear_combination -(hval 1 - hval (-1)) / 2)
        (by linear_combination -hval 0)
    have hF_deriv : ∀ (f : ℂ → ℂ) (f' : ℂ), HasDerivAt f f' y₀ →
        HasDerivAt (fun y => evalV3 F (f y) y 1)
          (evalV3Dy F (f y₀) y₀ 1 + evalV3Dx F (f y₀) y₀ 1 * f') y₀ := by
      intro f f' hf
      unfold evalV3 evalV3Dy evalV3Dx
      simp only [one_pow, mul_one]
      have h1 := hasDerivAt_id y₀
      have hc := fun k : Fin 10 => hasDerivAt_const y₀ (F k)
      have hd := (((((((((hc 0).add
        ((hc 1).mul h1)).add
        ((hc 2).mul (h1.pow 2))).add
        ((hc 3).mul (h1.pow 3))).add
        ((hc 4).mul hf)).add
        (((hc 5).mul hf).mul h1)).add
        (((hc 6).mul hf).mul (h1.pow 2))).add
        ((hc 7).mul (hf.pow 2))).add
        (((hc 8).mul (hf.pow 2)).mul h1)).add
        ((hc 9).mul (hf.pow 3))
      exact hd.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; ring)
    have hd_prod := ((hF_deriv f0 _ (hf0_d y₀ (Metric.mem_ball_self hrb0))).mul
      (hF_deriv f1 _ (hf1_d y₀ (Metric.mem_ball_self hrb1)))).mul
      (hF_deriv f2 _ (hf2_d y₀ (Metric.mem_ball_self hrb2)))
    have huniq := ((D.hasDerivAt y₀).congr_of_eventuallyEq hD_ev.symm).unique hd_prod
    simp only [Pi.mul_apply] at huniq
    rw [hf0_0, hf1_0, hf2_0] at huniq
    have hF0z : evalV3 F x₀ y₀ 1 = 0 := hF j
    rw [hF0z] at huniq
    have hD'_eq : D.derivative.eval y₀ =
        (evalV3Dy F x₀ y₀ 1 - evalV3Dx F x₀ y₀ 1 * (qfDy x₀ y₀ 1 / qfDx x₀ y₀ 1)) *
        evalV3 F x1 y₀ 1 * evalV3 F x2 y₀ 1 := by linear_combination huniq
    have hD'_ne := hD_deriv_ne j
    rw [hD'_eq] at hD'_ne
    have hSimp : evalV3Dy F x₀ y₀ 1 - evalV3Dx F x₀ y₀ 1 * (qfDy x₀ y₀ 1 / qfDx x₀ y₀ 1) ≠ 0 :=
      fun h0 => hD'_ne (by rw [h0, zero_mul, zero_mul])
    have hF1_ne : evalV3 F x1 y₀ 1 ≠ 0 := fun h0 => hD'_ne (by rw [h0, mul_zero, zero_mul])
    have hF2_ne : evalV3 F x2 y₀ 1 ≠ 0 := fun h0 => hD'_ne (by rw [h0, mul_zero])
    refine ⟨fun x hQx hFx => ?_, hSimp⟩
    have hx_mem : x = x₀ ∨ x = x1 ∨ x = x2 := by
      have h0 : (qfAtY y₀).eval x = 0 := by rw [qfAtY_eval]; exact hQx
      rw [hfac_y0] at h0
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01' | h2'
      · rcases mul_eq_zero.mp h01' with h0' | h1'
        · exact Or.inl (sub_eq_zero.mp h0')
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h2'))
    rcases hx_mem with rfl | rfl | rfl
    · rfl
    · exact absurd hFx hF1_ne
    · exact absurd hFx hF2_ne
  refine ⟨hdeg_eq, ?_, fun j => (hlocal_j j).2⟩
  intro x y hQx hFx
  have hDy : D.eval y = 0 := by
    obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
    rw [cubicDetPoly_eval_roots F y r₀ r₁ r₂ hfac ha2 ha1 ha0]
    have h0 : (qfAtY y).eval x = 0 := by rw [qfAtY_eval]; exact hQx
    rw [hfac] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    rcases mul_eq_zero.mp h0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0' | h1'
      · rw [← sub_eq_zero.mp h0', hFx, zero_mul, zero_mul]
      · rw [← sub_eq_zero.mp h1', hFx, mul_zero, zero_mul]
    · rw [← sub_eq_zero.mp h2, hFx, mul_zero]
  have hyS : y ∈ S := by
    rw [hS_eq]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hDy)
  obtain ⟨j, _, hjy⟩ := Finset.mem_image.mp hyS
  have hx_eq : x = (Z j).1 := (hlocal_j j).1 x (hjy ▸ hQx) (hjy ▸ hFx)
  exact ⟨j, Prod.ext hx_eq.symm hjy⟩

/-! ## 2. Holomorphic Divided Difference `divDiff` -/

/-- Holomorphic divided difference `divDiff φ a b = ∫_0^1 φ'(a + s (b - a)) ds`. -/
noncomputable def divDiff (φ : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, deriv φ (a + (s : ℂ) * (b - a))

lemma divDiff_self (φ : ℂ → ℂ) (a : ℂ) : divDiff φ a a = deriv φ a := by
  simp [divDiff]

lemma divDiff_mul_sub {φ : ℂ → ℂ} {r : ℝ} (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r) :
    (b - a) * divDiff φ a b = φ b - φ a := by
  have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ Metric.ball 0 r := by
    intro s hs
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
    have hconv := convex_ball (0 : ℂ) r ha hb (show 0 ≤ 1 - s by linarith) hs01.1 (by ring)
    have heq : (1 - s) • a + s • b = a + (s : ℂ) * (b - a) := by
      simp only [Complex.real_smul]; push_cast; ring
    rwa [heq] at hconv
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => φ (a + (t : ℂ) * (b - a)))
        (deriv φ (a + (s : ℂ) * (b - a)) * (b - a)) s := by
    intro s hs
    have hφ_at : HasDerivAt φ (deriv φ (a + (s : ℂ) * (b - a))) (a + (s : ℂ) * (b - a)) :=
      ((hφ.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hseg s hs))).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => a + (t : ℂ) * (b - a)) (b - a) s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have h2 := (hasDerivAt_const s a).add (h1.mul_const (b - a))
      exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    exact ((hφ_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin).congr_deriv (by simp [mul_comm])
  have hφ' : ContDiffOn ℂ (1 : ℕ∞) (deriv φ) (Metric.ball 0 r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) Metric.isOpen_ball).mp
      (hφ.of_le (by norm_cast))).2.2
  have hcont : ContinuousOn (fun s : ℝ => deriv φ (a + (s : ℂ) * (b - a)) * (b - a)) (Set.uIcc 0 1) := by
    have hmap_cont : Continuous (fun s : ℝ => a + (s : ℂ) * (b - a)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hφ'.continuousOn.comp hmap_cont.continuousOn hseg).mul continuousOn_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hmul : ∫ s in (0 : ℝ)..1, deriv φ (a + (s : ℂ) * (b - a)) * (b - a) =
      (b - a) * divDiff φ a b := by
    rw [intervalIntegral.integral_mul_const, mul_comm]; rfl
  rw [hmul] at hint
  simpa using hint

/-- `divDiff φ` is symmetric: `divDiff φ a b = divDiff φ b a`. -/
lemma divDiff_symm (φ : ℂ → ℂ) (a b : ℂ) : divDiff φ a b = divDiff φ b a := by
  dsimp only [divDiff]
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ => deriv φ (a + (s : ℂ) * (b - a))) (1 : ℝ)
    (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 1; push_cast; ring

set_option maxHeartbeats 600000 in
/-- Differentiability of `b ↦ divDiff φ a b` (and hence also `a ↦ divDiff φ a b` by symmetry)
plus joint continuity on `ball 0 r × ball 0 r`. -/
lemma divDiff_hasDerivAt_right {φ : ℂ → ℂ} {r : ℝ}
    (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r) :
    HasDerivAt (fun w => divDiff φ a w)
      (∫ s in (0 : ℝ)..1, (s : ℂ) * deriv (deriv φ) (a + (s : ℂ) * (b - a))) b := by
  have hφ' : ContDiffOn ℂ ((0 : ℕ∞) + 1) (deriv φ) (Metric.ball 0 r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := ((0 : ℕ∞) + 1 : WithTop ℕ∞)) Metric.isOpen_ball).mp
      (hφ.of_le (by norm_cast))).2.2
  have hφ'' : ContinuousOn (deriv (deriv φ)) (Metric.ball 0 r) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp hφ').2.2).continuousOn
  -- Choose ε > 0 so the closed ball around [a, b] stays inside Metric.ball 0 r
  let maxN : ℝ := max ‖a‖ ‖b‖
  have hmax_lt : maxN < r := max_lt (by simpa [Metric.mem_ball, dist_zero_right] using ha)
    (by simpa [Metric.mem_ball, dist_zero_right] using hb)
  let ε : ℝ := (r - maxN) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hclosed_sub : Metric.closedBall (0 : ℂ) (maxN + ε) ⊆ Metric.ball 0 r := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖z‖ ≤ maxN + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    dsimp [ε] at this; linarith
  have hseg_in : ∀ w ∈ Metric.ball b ε, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a + (s : ℂ) * (w - a) ∈ Metric.closedBall (0 : ℂ) (maxN + ε) := by
    intro w hw s hs
    have hw_norm : ‖w‖ ≤ maxN + ε := by
      have h1 := norm_add_le (w - b) b; rw [sub_add_cancel] at h1
      have h2 : ‖w - b‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h3 : ‖b‖ ≤ maxN := le_max_right _ _
      linarith
    have ha_norm : ‖a‖ ≤ maxN + ε := le_trans (le_max_left _ _) (by linarith)
    have hrew : a + (s : ℂ) * (w - a) = ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * w := by push_cast; ring
    rw [Metric.mem_closedBall, dist_zero_right, hrew]
    have h1 := norm_add_le (((1 - s : ℝ) : ℂ) * a) ((s : ℂ) * w)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at h1
    nlinarith [hs.1, hs.2]
  -- Bound ‖deriv (deriv φ)‖ on the compact closedBall 0 (maxN + ε)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (maxN + ε)).exists_bound_of_continuousOn
    (hφ''.mono hclosed_sub)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (F := fun w (s : ℝ) => deriv φ (a + (s : ℂ) * (w - a)))
    (F' := fun w (s : ℝ) => (s : ℂ) * deriv (deriv φ) (a + (s : ℂ) * (w - a)))
    (bound := fun _ => max M 0)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (x₀ := b) (s := Metric.ball b ε)
    (Metric.ball_mem_nhds b hε)
    (by
      filter_upwards [Metric.ball_mem_nhds b hε] with w hw
      have hcont : ContinuousOn (fun s : ℝ => deriv φ (a + (s : ℂ) * (w - a))) (Set.uIcc 0 1) :=
        hφ'.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hclosed_sub (hseg_in w hw s (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      have hcont : ContinuousOn (fun s : ℝ => deriv φ (a + (s : ℂ) * (b - a))) (Set.uIcc 0 1) :=
        hφ'.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hclosed_sub (hseg_in b (Metric.mem_ball_self hε) s
            (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      exact hcont.intervalIntegrable)
    (by
      have hcont : ContinuousOn (fun s : ℝ => (s : ℂ) * deriv (deriv φ) (a + (s : ℂ) * (b - a))) (Set.uIcc 0 1) :=
        (Complex.continuous_ofReal.continuousOn).mul
          (hφ''.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            fun s hs => hclosed_sub (hseg_in b (Metric.mem_ball_self hε) s
              (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)))
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      filter_upwards with s hs w hw
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by
        have h := Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
        exact h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs01.1]
      have hbd := le_trans (hM _ (hseg_in w hw s hs01)) (le_max_left M 0)
      calc s * ‖deriv (deriv φ) (a + (s : ℂ) * (w - a))‖ ≤ 1 * max M 0 :=
            mul_le_mul hs01.2 hbd (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _)
    intervalIntegrable_const
    (by
      filter_upwards with s hs w hw
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
      have hd_at : DifferentiableAt ℂ (deriv φ) (a + (s : ℂ) * (w - a)) :=
        (hφ'.differentiableOn (by simp)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hclosed_sub (hseg_in w hw s hs01)))
      have hlin : HasDerivAt (fun z : ℂ => a + (s : ℂ) * (z - a)) (s : ℂ) w := by
        have h1 := (hasDerivAt_const w a).add (((hasDerivAt_id w).sub_const a).const_mul (s : ℂ))
        exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      exact (hd_at.hasDerivAt.comp w hlin).congr_deriv (mul_comm _ _))
  exact hmain.2

lemma divDiff_continuousAt {φ : ℂ → ℂ} {r : ℝ}
    (hφ : ContDiffOn ℂ (⊤ : ℕ∞) φ (Metric.ball 0 r))
    {a b : ℂ} (ha : a ∈ Metric.ball 0 r) (hb : b ∈ Metric.ball 0 r) :
    ContinuousAt (fun p : ℂ × ℂ => divDiff φ p.1 p.2) (a, b) := by
  have hφ' : ContinuousOn (deriv φ) (Metric.ball 0 r) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ∞)) Metric.isOpen_ball).mp
      (hφ.of_le (by norm_cast))).2.2).continuousOn
  let maxN : ℝ := max ‖a‖ ‖b‖
  have hmax_lt : maxN < r := max_lt (by simpa [Metric.mem_ball, dist_zero_right] using ha)
    (by simpa [Metric.mem_ball, dist_zero_right] using hb)
  let ε : ℝ := (r - maxN) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hclosed_sub : Metric.closedBall (0 : ℂ) (maxN + ε) ⊆ Metric.ball 0 r := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖z‖ ≤ maxN + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    dsimp [ε] at this; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (maxN + ε)).exists_bound_of_continuousOn
    (hφ'.mono hclosed_sub)
  have hseg : ∀ p : ℂ × ℂ, p ∈ Metric.ball (a, b) ε → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      p.1 + (s : ℂ) * (p.2 - p.1) ∈ Metric.closedBall (0 : ℂ) (maxN + ε) := by
    intro p hp s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    have h1 : ‖p.1‖ ≤ maxN + ε := by
      have ha' := norm_add_le (p.1 - a) a; rw [sub_add_cancel] at ha'
      have hd : ‖p.1 - a‖ < ε := by simpa [dist_eq_norm] using hp.1
      linarith [le_max_left ‖a‖ ‖b‖]
    have h2 : ‖p.2‖ ≤ maxN + ε := by
      have hb' := norm_add_le (p.2 - b) b; rw [sub_add_cancel] at hb'
      have hd : ‖p.2 - b‖ < ε := by simpa [dist_eq_norm] using hp.2
      linarith [le_max_right ‖a‖ ‖b‖]
    have hrew : p.1 + (s : ℂ) * (p.2 - p.1) = ((1 - s : ℝ) : ℂ) * p.1 + (s : ℂ) * p.2 := by push_cast; ring
    rw [Metric.mem_closedBall, dist_zero_right, hrew]
    have ht := norm_add_le (((1 - s : ℝ) : ℂ) * p.1) ((s : ℂ) * p.2)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at ht
    nlinarith [hs.1, hs.2]
  exact intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (p : ℂ × ℂ) (s : ℝ) => deriv φ (p.1 + (s : ℂ) * (p.2 - p.1)))
    (bound := fun _ => max M 0)
    (by
      filter_upwards [Metric.ball_mem_nhds (a, b) hε] with p hp
      have hc : ContinuousOn (fun s : ℝ => deriv φ (p.1 + (s : ℂ) * (p.2 - p.1))) (Set.uIcc 0 1) :=
        hφ'.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun s hs => hclosed_sub (hseg p hp s (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      filter_upwards [Metric.ball_mem_nhds (a, b) hε] with p hp
      filter_upwards with s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
      exact le_trans (hM _ (hseg p hp s hs01)) (le_max_left M 0))
    intervalIntegrable_const
    (by
      filter_upwards with s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs)
      have hc_arg : ContinuousAt (fun p : ℂ × ℂ => p.1 + (s : ℂ) * (p.2 - p.1)) (a, b) := by fun_prop
      have hmem : a + (s : ℂ) * (b - a) ∈ Metric.ball 0 r :=
        hclosed_sub (hseg (a, b) (Metric.mem_ball_self hε) s hs01)
      exact ContinuousAt.comp (g := deriv φ) (f := fun p : ℂ × ℂ => p.1 + (s : ℂ) * (p.2 - p.1))
        (hφ'.continuousAt (Metric.isOpen_ball.mem_nhds hmem)) hc_arg)

/-! ## 3. Multi-Parameter Holomorphic Implicit Function Theorem (`E × ℂ → ℂ`) -/

/-- Lower-triangular continuous linear equivalence on `E × ℂ` for `(p, w) ↦ (p, L p + c * w)`
with `c ≠ 0`. -/
noncomputable def lowerTriEquivParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0) : (E × ℂ) ≃L[ℂ] (E × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℂ E ℂ).prod (L.comp (ContinuousLinearMap.fst ℂ E ℂ) +
      c • ContinuousLinearMap.snd ℂ E ℂ))
    ((ContinuousLinearMap.fst ℂ E ℂ).prod ((-(c⁻¹) • L).comp (ContinuousLinearMap.fst ℂ E ℂ) +
      c⁻¹ • ContinuousLinearMap.snd ℂ E ℂ))
    (fun ⟨p, w⟩ => by
      ext
      · rfl
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, add_apply, smul_apply,
          smul_eq_mul, neg_mul]
        field_simp [hc]; ring)
    (fun ⟨p, w⟩ => by
      ext
      · rfl
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, add_apply, smul_apply,
          smul_eq_mul, neg_mul]
        field_simp [hc]; ring)

/-- Multi-parameter holomorphic implicit function theorem for `G : E × ℂ → ℂ` with
`G(p₀, w₀) = 0`, `HasStrictFDerivAt G (L ∘ fst + c • snd) (p₀, w₀)`, and `c ≠ 0`. -/
theorem holo_implicit_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : E × ℂ → ℂ) (p₀ : E) (w₀ : ℂ) (L : E →L[ℂ] ℂ) (c : ℂ)
    (hG_strict : HasStrictFDerivAt G
      (L.comp (ContinuousLinearMap.fst ℂ E ℂ) + c • ContinuousLinearMap.snd ℂ E ℂ) (p₀, w₀))
    (hG0 : G (p₀, w₀) = 0) (hc : c ≠ 0) :
    ∃ (r δ : ℝ) (w : E → ℂ), 0 < r ∧ 0 < δ ∧ w p₀ = w₀ ∧
      (∀ p ∈ Metric.ball p₀ r, G (p, w p) = 0 ∧ ‖w p - w₀‖ < δ) ∧
      (∀ p ∈ Metric.ball p₀ r, ∀ w' : ℂ, ‖w' - w₀‖ < δ → G (p, w') = 0 → w' = w p) ∧
      HasStrictFDerivAt w (-(c⁻¹) • L) p₀ ∧
      (∀ p ∈ Metric.ball p₀ r, ∀ (Lp : E →L[ℂ] ℂ) (cp : ℂ), cp ≠ 0 →
        HasFDerivAt G (Lp.comp (ContinuousLinearMap.fst ℂ E ℂ) +
          cp • ContinuousLinearMap.snd ℂ E ℂ) (p, w p) →
        HasFDerivAt w (-(cp⁻¹) • Lp) p) := by
  let Φ : E × ℂ → E × ℂ := fun q => (q.1, G q)
  let e := lowerTriEquivParam L c hc
  have hΦ_strict : HasStrictFDerivAt Φ (e : (E × ℂ) →L[ℂ] (E × ℂ)) (p₀, w₀) :=
    hasStrictFDerivAt_fst.prodMk hG_strict
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hφ_target : (p₀, (0 : ℂ)) ∈ φ.target := by
    have hmem : (p₀, w₀) ∈ φ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hmap := φ.map_source hmem
    have hval : φ (p₀, w₀) = (p₀, 0) := by
      show Φ (p₀, w₀) = (p₀, 0); simp [Φ, hG0]
    rwa [hval] at hmap
  have hφ_symm_eq : φ.symm (p₀, 0) = (p₀, w₀) := by
    have hmem : (p₀, w₀) ∈ φ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hleft := φ.left_inv hmem
    have hval : φ (p₀, w₀) = (p₀, 0) := by show Φ (p₀, w₀) = (p₀, 0); simp [Φ, hG0]
    rwa [hval] at hleft
  let w : E → ℂ := fun p => (φ.symm (p, 0)).2
  have hw0 : w p₀ = w₀ := by dsimp [w]; rw [hφ_symm_eq]
  have hφ_symm_strict : HasStrictFDerivAt φ.symm (e.symm : (E × ℂ) →L[ℂ] (E × ℂ)) (p₀, 0) := by
    have h := hΦ_strict.to_localInverse
    have hval : Φ (p₀, w₀) = (p₀, 0) := by simp [Φ, hG0]
    rw [hval] at h
    exact h
  have hsrc_open : IsOpen φ.source := φ.open_source
  have htgt_open : IsOpen φ.target := φ.open_target
  obtain ⟨ρs, hρs, hsrc_ball⟩ := Metric.isOpen_iff.mp hsrc_open (p₀, w₀)
    hΦ_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨ρt, hρt, htgt_ball⟩ := Metric.isOpen_iff.mp htgt_open (p₀, 0) hφ_target
  have hw_cont : ContinuousAt w p₀ := by
    have h1 : ContinuousAt (fun p : E => (p, (0 : ℂ))) p₀ := continuousAt_id.prodMk continuousAt_const
    exact continuousAt_snd.comp
      (ContinuousAt.comp (g := φ.symm) (f := fun p : E => (p, (0 : ℂ))) hφ_symm_strict.continuousAt h1)
  have hw_nhds : { p : E | ‖w p - w₀‖ < ρs } ∈ 𝓝 p₀ :=
    ((hw_cont.sub continuousAt_const).norm).preimage_mem_nhds
      (Iio_mem_nhds (show ‖w p₀ - w₀‖ < ρs by rw [hw0, sub_self, norm_zero]; exact hρs))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hw_nhds
  set r : ℝ := min (min ρs ρt) r₁
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_le_s : r ≤ ρs := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_le_t : r ≤ ρt := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_le_1 : r ≤ r₁ := min_le_right _ _
  have hpt_tgt : ∀ p ∈ Metric.ball p₀ r, (p, (0 : ℂ)) ∈ φ.target := fun p hp => by
    apply htgt_ball
    rw [Metric.mem_ball, Prod.dist_eq]
    have hp' : dist p p₀ < r := Metric.mem_ball.mp hp
    simp [lt_of_lt_of_le hp' hr_le_t]
  have hsymm_fst : ∀ p ∈ Metric.ball p₀ r, (φ.symm (p, 0)).1 = p ∧ G (p, w p) = 0 := fun p hp => by
    have hr := φ.right_inv (hpt_tgt p hp)
    change Φ (φ.symm (p, 0)) = (p, 0) at hr
    have h1 : (φ.symm (p, 0)).1 = p := congrArg Prod.fst hr
    have h2 : G (φ.symm (p, 0)) = 0 := congrArg Prod.snd hr
    have hpair : φ.symm (p, 0) = (p, w p) := Prod.ext h1 rfl
    rw [hpair] at h2
    exact ⟨h1, h2⟩
  have hw_strict : HasStrictFDerivAt w (-(c⁻¹) • L) p₀ := by
    have h1 : HasStrictFDerivAt (fun p : E => (p, (0 : ℂ)))
        ((ContinuousLinearMap.id ℂ E).prod 0) p₀ :=
      (hasStrictFDerivAt_id p₀).prodMk (hasStrictFDerivAt_const (0 : ℂ) p₀)
    have h2 := (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := E) (F := ℂ)).comp p₀
      (hφ_symm_strict.comp p₀ h1)
    have hlin : (ContinuousLinearMap.snd ℂ E ℂ).comp
        ((e.symm : (E × ℂ) →L[ℂ] (E × ℂ)).comp ((ContinuousLinearMap.id ℂ E).prod 0)) = -(c⁻¹) • L := by
      apply ContinuousLinearMap.ext; intro v
      simp [e, lowerTriEquivParam]
    exact hlin ▸ h2
  refine ⟨r, ρs, w, hr, hρs, hw0, fun p hp => ⟨(hsymm_fst p hp).2, hr₁_sub (Metric.ball_subset_ball hr_le_1 hp)⟩,
    fun p hp w' hw' hG' => ?_, hw_strict, fun p hp Lp cp hcp hGp => ?_⟩
  · have hmem_src : (p, w') ∈ φ.source := by
      apply hsrc_ball
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) hr_le_s) (by simpa [dist_eq_norm] using hw')
    have hleft := φ.left_inv hmem_src
    have hval : φ (p, w') = (p, 0) := by show Φ (p, w') = (p, 0); simp [Φ, hG']
    rw [hval] at hleft
    exact (congrArg Prod.snd hleft).symm
  · -- At p ∈ ball p₀ r, Φ has fderiv ep at (p, w p), so φ.symm has fderiv ep.symm at (p, 0)!
    let ep := lowerTriEquivParam Lp cp hcp
    have hΦ_at : HasFDerivAt Φ (ep : (E × ℂ) →L[ℂ] (E × ℂ)) (φ.symm (p, 0)) := by
      have h2 : φ.symm (p, 0) = (p, w p) := Prod.ext (hsymm_fst p hp).1 rfl
      rw [h2]
      exact hasFDerivAt_fst.prodMk hGp
    have hinv_fd : HasFDerivAt φ.symm (ep.symm : (E × ℂ) →L[ℂ] (E × ℂ)) (p, 0) :=
      φ.hasFDerivAt_symm (hpt_tgt p hp) hΦ_at
    have h1 : HasFDerivAt (fun x : E => (x, (0 : ℂ))) ((ContinuousLinearMap.id ℂ E).prod 0) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : ℂ) p)
    have h2 := (hasFDerivAt_snd (𝕜 := ℂ) (E := E) (F := ℂ)).comp p (hinv_fd.comp p h1)
    have hlin : (ContinuousLinearMap.snd ℂ E ℂ).comp
        ((ep.symm : (E × ℂ) →L[ℂ] (E × ℂ)).comp ((ContinuousLinearMap.id ℂ E).prod 0)) = -(cp⁻¹) • Lp := by
      apply ContinuousLinearMap.ext; intro v
      simp [ep, lowerTriEquivParam]
    exact hlin ▸ h2

end BdmtvSplitCartan13.Stage3
