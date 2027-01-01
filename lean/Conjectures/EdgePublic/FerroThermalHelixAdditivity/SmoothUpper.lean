import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.Bridge
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothUpperBox

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Window upper bound `window_upper` for `FerroThermalHelixAdditivity`,
following Chapter 30 §§3-4 of LUOLINGc325/EDGE-Public
papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section WindowUpper

private lemma bval_ratio_bound {β : ℕ → ℝ} {l p : ℕ} {ε : ℝ}
    (hβ : 0 < β l) (hε : 0 < ε) (h2p : 2 * p ≤ V (torus l))
    (hB_lo : (ε / 2) * Q β l ≤ Bval l (β l) p) :
    R l ^ 2 / (β l) ^ ((5 : ℝ) / 2) ≤ 2 * Real.pi ^ 2 / ε := by
  have hR : 0 < R l := R_pos l
  have hV : (V (torus l) : ℝ) = R l ^ 3 := V_eq_R_pow l
  have h2p' : 2 * (p : ℝ) ≤ R l ^ 3 := by
    rw [← hV]; exact_mod_cast h2p
  have hgap_nn : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) (gap_bounds l).1
  have hB_hi : Bval l (β l) p ≤ Real.pi ^ 2 * β l * R l := by
    unfold Bval
    calc β l * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ))
        ≤ β l * FerroSpinGap.gap l * (p : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (p : ℝ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (gap_bounds l).2 hβ.le) (Nat.cast_nonneg p)
      _ ≤ β l * (2 * Real.pi ^ 2 / R l ^ 2) * (R l ^ 3 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [h2p']) (by positivity)
      _ = Real.pi ^ 2 * β l * R l := by field_simp
  have hQ_eq : Q β l = R l ^ 3 / (β l) ^ ((3 : ℝ) / 2) := by
    unfold Q; rw [hV, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hβ.le, ← div_eq_mul_inv]
  have hcomb : (ε / 2) * (R l ^ 3 / (β l) ^ ((3 : ℝ) / 2)) ≤ Real.pi ^ 2 * β l * R l := by
    rw [← hQ_eq]; exact hB_lo.trans hB_hi
  have hpow_mul : (β l) ^ ((3 : ℝ) / 2) * β l = (β l) ^ ((5 : ℝ) / 2) := by
    conv_rhs => rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num]
    rw [Real.rpow_add hβ, Real.rpow_one]
  have hpos3 : 0 < (β l) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hβ _
  have hpos5 : 0 < (β l) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hβ _
  have h1 : (ε / 2) * R l ^ 3 ≤ Real.pi ^ 2 * (β l) ^ ((5 : ℝ) / 2) * R l := by
    have := mul_le_mul_of_nonneg_right hcomb hpos3.le
    have hL : (ε / 2) * (R l ^ 3 / (β l) ^ ((3 : ℝ) / 2)) * (β l) ^ ((3 : ℝ) / 2) =
        (ε / 2) * R l ^ 3 := by field_simp
    have hR' : Real.pi ^ 2 * β l * R l * (β l) ^ ((3 : ℝ) / 2) =
        Real.pi ^ 2 * (β l) ^ ((5 : ℝ) / 2) * R l := by
      rw [← hpow_mul]; ring
    linarith only [this, hL, hR']
  have h2 : (ε / 2) * R l ^ 2 ≤ Real.pi ^ 2 * (β l) ^ ((5 : ℝ) / 2) := by
    nlinarith only [h1, hR]
  rw [div_le_div_iff₀ hpos5 hε]
  linarith only [h2]

private lemma rpow_delta_factor {δ : ℝ} (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    (1 + δ) ^ ((3 : ℝ) / 2) ≤ 1 + 2 * δ ∧
    (1 + δ) ^ ((3 : ℝ) / 2) * ((1 - 2 * δ) * (1 - δ)) ^ (-(3 : ℝ) / 2) ≤ 1 + 20 * δ := by
  have h1 : (1 + δ) ^ ((3 : ℝ) / 2) ≤ (1 + δ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hδ]) (by norm_num)
  have hsq1 : (1 + δ) ^ (2 : ℝ) = (1 + δ) ^ 2 := Real.rpow_natCast (1 + δ) 2
  have ha : (1 + δ) ^ ((3 : ℝ) / 2) ≤ 1 + 2 * δ := by
    have h3 : (1 + δ) ^ ((3 : ℝ) / 2) ≤ (1 + δ) ^ (3 / 2 : ℝ) := le_rfl
    have hle : ((1 + δ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (1 + 2 * δ) ^ 2 := by
      have hsq : ((1 + δ) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + δ) ^ 3 := by
        rw [← Real.rpow_natCast ((1 + δ) ^ _) 2, ← Real.rpow_mul (by linarith only [hδ])]
        norm_num
      rw [hsq]; nlinarith only [hδ, hδ16, sq_nonneg δ]
    nlinarith only [hle, Real.rpow_nonneg (show 0 ≤ 1 + δ by linarith only [hδ]) ((3 : ℝ) / 2), hδ]
  have hprod_lo : 1 - 3 * δ ≤ (1 - 2 * δ) * (1 - δ) := by nlinarith only [hδ, sq_nonneg δ]
  have h13_pos : 0 < 1 - 3 * δ := by linarith only [hδ16]
  have hneg : ((1 - 2 * δ) * (1 - δ)) ^ (-(3 : ℝ) / 2) ≤ (1 - 3 * δ) ^ (-(3 : ℝ) / 2) := by
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg (by nlinarith only [hδ, hδ16]), Real.rpow_neg h13_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h13_pos _)
      (Real.rpow_le_rpow h13_pos.le hprod_lo (by norm_num))
  have h2 : (1 + δ) ^ ((3 : ℝ) / 2) * ((1 - 2 * δ) * (1 - δ)) ^ (-(3 : ℝ) / 2) ≤
      (1 + δ) ^ 2 * (1 - 3 * δ) ^ (-2 : ℝ) := by
    have hneg2 : (1 - 3 * δ) ^ (-(3 : ℝ) / 2) ≤ (1 - 3 * δ) ^ (-2 : ℝ) := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg h13_pos.le, Real.rpow_neg h13_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h13_pos _)
        (Real.rpow_le_rpow_of_exponent_ge h13_pos (by linarith only [hδ]) (by norm_num))
    exact mul_le_mul (h1.trans_eq hsq1) (hneg.trans hneg2)
      (Real.rpow_nonneg (by nlinarith only [hδ, hδ16]) _) (sq_nonneg _)
  have h3 : (1 + δ) ^ 2 * (1 - 3 * δ) ^ (-2 : ℝ) ≤ 1 + 20 * δ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg h13_pos.le, Real.rpow_two,
      ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos h13_pos)]
    have hpoly : (1 + 20 * δ) * (1 - 3 * δ) ^ 2 - (1 + δ) ^ 2 =
        δ * (12 - 112 * δ + 180 * δ ^ 2) := by ring
    have hpos : 0 ≤ δ * (12 - 112 * δ + 180 * δ ^ 2) :=
      mul_nonneg hδ.le (by nlinarith only [hδ, hδ16, sq_nonneg δ])
    linarith only [hpoly, hpos]
  exact ⟨ha, h2.trans h3⟩

private lemma opMat_avg_quad {G : Board} {T : Type} [Fintype T] {p : ℕ}
    (w : T → ℝ) (Ks : T → X G → X G → ℝ) (v : HSec G p → ℝ) :
    dotProduct v (opMat G (fun x y => ∑ τ : T, w τ * Ks τ x y) p *ᵥ v) =
      ∑ τ : T, w τ * dotProduct v (opMat G (Ks τ) p *ᵥ v) := by
  rw [opMat_quad]
  have hsw : ∑ x : X G, ∑ y : X G, (∑ τ : T, w τ * Ks τ x y) *
        ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      ∑ τ : T, w τ * ∑ x : X G, ∑ y : X G, Ks τ x y *
        ∑ A : HSec G p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hsw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [opMat_quad]; ring

private lemma kerSpTrace_eq_of_opMat {G : Board} {K1 K2 : X G → X G → ℝ} {p : ℕ}
    (h : opMat G K1 p = opMat G K2 p) :
    kerSpTrace G K1 p = kerSpTrace G K2 p :=
  le_antisymm
    (kerSpTrace_mono fun v _ => by rw [h])
    (kerSpTrace_mono fun v _ => by rw [h])

private lemma upper_quad_arith {αT βl β'l δ ε c B err gL2 qH qR vv : ℝ}
    (_hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hδ_ε : 8 * δ ≤ ε)
    (hαT_lo : 1 - 5 * δ ≤ αT) (hβl : 0 < βl) (hβ' : β'l = βl / (1 + δ))
    (hc_eq : c = 1 + 3 * αT * gL2) (hc_ge1 : 1 ≤ c) (hc_le : c ≤ 1 + δ)
    (hB_nn : 0 ≤ B) (herr : err ≤ δ * B) (hqR_nn : 0 ≤ qR) (hvv_nn : 0 ≤ vv)
    (hV_comb : αT * (1 - δ) * B * vv - 3 * αT * βl * gL2 * qH - err * vv ≤ βl * (qH - qR)) :
    (1 - ε) * B * vv + β'l * qR ≤ βl * qH := by
  have hc_pos : 0 < c := by linarith only [hc_ge1]
  have hB_t : (1 - 6 * δ) * B ≤ αT * (1 - δ) * B := by
    have h1 : (1 - 5 * δ) * (1 - δ) ≤ αT * (1 - δ) :=
      mul_le_mul_of_nonneg_right hαT_lo (by linarith only [hδ16])
    have h2 : 1 - 6 * δ ≤ (1 - 5 * δ) * (1 - δ) := by nlinarith only [sq_nonneg δ]
    exact mul_le_mul_of_nonneg_right (h2.trans h1) hB_nn
  have hnum_lo : (1 - 7 * δ) * B ≤ αT * (1 - δ) * B - err := by linarith only [hB_t, herr]
  have hcinv_lo : 1 - δ ≤ c⁻¹ := by
    have hmul : (1 - δ) * c ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hc_le (by linarith only [hδ16] : 0 ≤ 1 - δ)
      nlinarith only [h1, sq_nonneg δ]
    rw [← one_mul c⁻¹]
    exact (le_mul_inv_iff₀ hc_pos).mpr hmul
  have hnum_nn : 0 ≤ (1 - 7 * δ) * B := mul_nonneg (by linarith only [hδ16]) hB_nn
  have h18 : 1 - ε ≤ (1 - δ) * (1 - 7 * δ) := by nlinarith only [hδ_ε, sq_nonneg δ]
  have hcoef_B : (1 - ε) * B ≤ c⁻¹ * (αT * (1 - δ) * B - err) :=
    calc (1 - ε) * B
        ≤ (1 - δ) * (1 - 7 * δ) * B := mul_le_mul_of_nonneg_right h18 hB_nn
      _ = (1 - δ) * ((1 - 7 * δ) * B) := mul_assoc _ _ _
      _ ≤ c⁻¹ * ((1 - 7 * δ) * B) := mul_le_mul_of_nonneg_right hcinv_lo hnum_nn
      _ ≤ c⁻¹ * (αT * (1 - δ) * B - err) := mul_le_mul_of_nonneg_left hnum_lo (inv_nonneg.mpr hc_pos.le)
  have hstep1 : βl * qR + (αT * (1 - δ) * B - err) * vv ≤ c * βl * qH := by
    have : c * βl * qH = βl * qH + 3 * αT * βl * gL2 * qH := by rw [hc_eq]; ring
    linarith only [hV_comb, this]
  have hdiv := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hc_pos.le)
  have hβ'_le : β'l ≤ c⁻¹ * βl := by
    rw [hβ', div_eq_mul_inv, mul_comm βl]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hc_le) hβl.le
  have hres_mul := mul_le_mul_of_nonneg_right hβ'_le hqR_nn
  have hB_mul := mul_le_mul_of_nonneg_right hcoef_B hvv_nn
  have hR_simp : c⁻¹ * (c * βl * qH) = βl * qH := by field_simp
  linarith only [hdiv, hres_mul, hB_mul, hR_simp]

private lemma VMat_quad_nonneg {l l0v nv p : ℕ} (hnl_pos : 1 ≤ nv) (v : HSec (torus l) p → ℝ) :
    0 ≤ dotProduct v (VMat l l0v nv p *ᵥ v) := by
  unfold VMat; simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  exact mul_nonneg (inv_nonneg.mpr (le_trans (by positivity) (stepVar_bounds hnl_pos).1))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (stepProb_nonneg nv _) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (FerroPermCmp.muKernel_nonneg _ _ _) (Finset.sum_nonneg fun x _ =>
          hSwapMat_quad_nonneg l p x _ v)))

private lemma upper_avg_quad {l p qv mv nv l0v : ℕ} {β'l α : ℝ}
    (hql_pos : 0 < qv) (hl_div : qv * mv ≤ l + 3) (hu_div : l + 3 ≤ qv * (mv + 1))
    (hsum_w : ∑ _τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ = 1)
    (Ks : (Fin 3 → ZMod (l + 3)) → X (torus l) → X (torus l) → ℝ)
    (hKs : ∀ τ x y, Ks τ x y = β'l * symBoardKernel (torus l) x y -
      α * β'l * vGridKernel (l := l) (l0 := l0v) (n := nv) (m := mv) (q := qv) hql_pos hl_div hu_div τ x y)
    (Kavg : X (torus l) → X (torus l) → ℝ)
    (hKavg : ∀ x y, Kavg x y = ∑ τ, (V (torus l) : ℝ)⁻¹ * Ks τ x y)
    (v : HSec (torus l) p → ℝ) :
    dotProduct v (opMat (torus l) Kavg p *ᵥ v) =
      β'l * dotProduct v (HMat (torus l) p *ᵥ v) -
      α * β'l * ((V (torus l) : ℝ)⁻¹ * ∑ τ : (Fin 3 → ZMod (l + 3)),
        dotProduct v (VGridMat (l0 := l0v) (n := nv) (p := p) hql_pos hl_div hu_div τ *ᵥ v)) := by
  have hKeq : Kavg = fun x y => ∑ τ, (V (torus l) : ℝ)⁻¹ * Ks τ x y := funext fun x => funext fun y => hKavg x y
  rw [hKeq, opMat_avg_quad]
  have hterm : ∀ τ : (Fin 3 → ZMod (l + 3)), dotProduct v (opMat (torus l) (Ks τ) p *ᵥ v) =
      β'l * dotProduct v (HMat (torus l) p *ᵥ v) -
      α * β'l * dotProduct v (VGridMat (l0 := l0v) (n := nv) (p := p) hql_pos hl_div hu_div τ *ᵥ v) := fun τ => by
    have hKτ : Ks τ = fun x y => β'l * symBoardKernel (torus l) x y -
        α * β'l * vGridKernel (l := l) (l0 := l0v) (n := nv) (m := mv) (q := qv) hql_pos hl_div hu_div τ x y :=
      funext fun x => funext fun y => hKs τ x y
    rw [hKτ]
    have hvsm : opMat (torus l) (fun x y => α * β'l * vGridKernel (l := l) (l0 := l0v) (n := nv) (m := mv) (q := qv) hql_pos hl_div hu_div τ x y) p =
        (α * β'l) • opMat (torus l) (vGridKernel (l := l) (l0 := l0v) (n := nv) (m := mv) (q := qv) hql_pos hl_div hu_div τ) p :=
      opMat_smul (torus l) (α * β'l) _ p
    rw [opMat_sub, opMat_smul, hvsm, opMat_symBoardKernel,
      Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, opMat_vGridKernel_quad]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ _τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ * (β'l * dotProduct v (HMat (torus l) p *ᵥ v))) =
      β'l * dotProduct v (HMat (torus l) p *ᵥ v) := by
    rw [← Finset.sum_mul, hsum_w, one_mul]
  have h2 : (∑ τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ * (α * β'l * dotProduct v (VGridMat (l0 := l0v) (n := nv) (p := p) hql_pos hl_div hu_div τ *ᵥ v))) =
      α * β'l * ((V (torus l) : ℝ)⁻¹ * ∑ τ : (Fin 3 → ZMod (l + 3)),
        dotProduct v (VGridMat (l0 := l0v) (n := nv) (p := p) hql_pos hl_div hu_div τ *ᵥ v)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]

private lemma upper_add_c_combine {δ ε α αT βl β'l c gL2 B err sFrac κval qH qV qG vv : ℝ}
    (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hδ_ε : 8 * δ ≤ ε)
    (hκ_l : κval ≤ δ / 2) (hα0 : 0 ≤ α) (hα_le : α * (1 + δ / 2) ≤ 1 - 3 * δ)
    (hαT_eq : αT = α * (1 - δ)) (hαT_nn : 0 ≤ αT) (hαT_lo : 1 - 5 * δ ≤ αT)
    (hβl : 0 < βl) (hβ' : β'l = βl / (1 + δ))
    (hc_eq : c = 1 + 3 * αT * gL2) (hc_ge1 : 1 ≤ c) (hc_le : c ≤ 1 + δ)
    (hshift_f : sFrac ≤ δ) (herr_p : αT * err ≤ δ * B)
    (hH_nn : 0 ≤ qH) (hV_nn : 0 ≤ qV) (hvv_nn : 0 ≤ vv) (hB_nn : 0 ≤ B)
    (hV_lb : (1 - δ) * B * vv - 3 * βl * gL2 * qH - err * vv ≤ βl * qV)
    (hsh_lo_in : (1 - sFrac) * qV ≤ qG) (hsh_hi_in : qG ≤ qV)
    (hV_hi : qV ≤ (1 + κval) * qH) :
    β'l * qH - α * β'l * qG + (1 - ε) * B * vv ≤ βl * qH := by
  have hres_nn : 0 ≤ qH - α * qG := by
    have h1 : qG ≤ (1 + δ / 2) * qH :=
      hsh_hi_in.trans (hV_hi.trans (mul_le_mul_of_nonneg_right (by linarith only [hκ_l]) hH_nn))
    have h2 := mul_le_mul_of_nonneg_left h1 hα0
    have h3 := mul_le_mul_of_nonneg_right hα_le hH_nn
    nlinarith only [h2, h3, hδ, hH_nn]
  have hsh_lo : αT * qV ≤ α * qG := by
    have h1 : (1 - δ) * qV ≤ qG :=
      (mul_le_mul_of_nonneg_right (by linarith only [hshift_f]) hV_nn).trans hsh_lo_in
    have h2 := mul_le_mul_of_nonneg_left h1 hα0
    rw [hαT_eq]; linarith only [h2]
  have hV_comb : αT * (1 - δ) * B * vv - 3 * αT * βl * gL2 * qH - αT * err * vv ≤
      βl * (qH - (qH - α * qG)) := by
    have h1 := mul_le_mul_of_nonneg_left hV_lb hαT_nn
    have h2 := mul_le_mul_of_nonneg_left hsh_lo hβl.le
    linarith only [h1, h2]
  have hres := upper_quad_arith hδ hδ16 hδ_ε hαT_lo hβl hβ' hc_eq hc_ge1 hc_le hB_nn herr_p hres_nn hvv_nn hV_comb
  linarith only [hres]

private lemma kerSpTrace_le_topZMat (G : Board) (K : X G → X G → ℝ) {p : ℕ} (h2p : 2 * p ≤ V G) :
    kerSpTrace G K p ≤ topZMat G K 0 := by
  let f : ℕ → ℝ := fun r => Real.exp (-(0 : ℝ) * (r : ℝ)) * kerSpTrace G K r
  have hf_nn : ∀ r ∈ Finset.range (V G / 2 + 1), 0 ≤ f r :=
    fun r _ => mul_nonneg (Real.exp_pos _).le (kerSpTrace_nonneg_of_eq_W G K r)
  have h1 : f p ≤ ∑ r ∈ Finset.range (V G / 2 + 1), f r :=
    Finset.single_le_sum hf_nn (Finset.mem_range.mpr (by omega))
  have hfp : f p = kerSpTrace G K p := by dsimp [f]; simp
  rwa [hfp] at h1

private lemma upper_final_ineq {δ δF ε F cN P0 βl Rl ql Ql Bbox Bv logW : ℝ}
    (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hδF : 0 < δF) (hδF_δ : δF ≤ δ / 4)
    (hε : 0 < ε) (hP0_pos : 0 < P0) (hδ_P : 20 * δ * P0 ≤ ε / 5) (hδF_P : 4 * δF * (1 + 20 * δ) * P0 ≤ ε / 5)
    (hF_pos : 0 < F) (hcN_pos : 0 < cN) (hβl : 0 < βl) (hQp : 0 < Ql)
    (hQ_eq : Ql = Rl ^ 3 * βl ^ (-(3 : ℝ) / 2))
    (hqr_hi : (ql : ℝ) ≤ (1 + δF) * (Rl / (F * Real.sqrt (βl / (1 + δ)))))
    (hBbox_div : Bbox / F ^ 3 ≤ cN ^ (-(3 : ℝ) / 2) * P0 + ε / 8)
    (hrp1 : (1 + δ) ^ ((3 : ℝ) / 2) ≤ 1 + 2 * δ)
    (hrp2 : (1 + δ) ^ ((3 : ℝ) / 2) * cN ^ (-(3 : ℝ) / 2) ≤ 1 + 20 * δ)
    (hlog_W : logW ≤ ql ^ 3 * Bbox - (1 - ε) * Bv) (hq_nn : 0 ≤ ql) (_hRl_nn : 0 ≤ Rl) :
    logW ≤ Ql * (P0 + ε) - (1 - ε) * Bv := by
  have hβ'l : 0 < βl / (1 + δ) := div_pos hβl (by linarith only [hδ])
  have hs : 0 < Real.sqrt (βl / (1 + δ)) := Real.sqrt_pos.mpr hβ'l
  have hq3_bd : ql ^ 3 * F ^ 3 ≤ (1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) * Ql := by
    have h1 := pow_le_pow_left₀ hq_nn hqr_hi 3
    have hQβ' : (Rl / Real.sqrt (βl / (1 + δ))) ^ 3 = (1 + δ) ^ ((3 : ℝ) / 2) * Ql := by
      have hsq3 : (Real.sqrt (βl / (1 + δ))) ^ 3 = (βl / (1 + δ)) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hβ'l.le]; norm_num
      rw [div_pow, hsq3, hQ_eq, Real.div_rpow hβl.le (by linarith only [hδ]),
        show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hβl.le,
        div_div_eq_mul_div, div_eq_mul_inv, mul_comm (Rl ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2))]
      ring
    calc ql ^ 3 * F ^ 3
        ≤ ((1 + δF) * (Rl / (F * Real.sqrt (βl / (1 + δ))))) ^ 3 * F ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hF_pos.le 3)
      _ = (1 + δF) ^ 3 * (Rl / Real.sqrt (βl / (1 + δ))) ^ 3 := by
          rw [mul_pow, div_pow, mul_pow]
          field_simp [(pow_pos hF_pos 3).ne', (pow_pos hs 3).ne']
      _ = (1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) * Ql := by rw [hQβ']; ring
  have h1dF_3 : (1 + δF) ^ 3 ≤ 1 + 4 * δF := by
    have : δF ≤ 1 / 64 := by linarith only [hδF_δ, hδ16]
    nlinarith only [hδF, this, sq_nonneg δF]
  have hfinal_c : (1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) *
      (cN ^ (-(3 : ℝ) / 2) * P0 + ε / 8) ≤ P0 + ε := by
    have hP_part : (1 + δF) ^ 3 * ((1 + δ) ^ ((3 : ℝ) / 2) * cN ^ (-(3 : ℝ) / 2)) * P0 ≤ P0 + ε / 2 := by
      have h1 : (1 + δF) ^ 3 * ((1 + δ) ^ ((3 : ℝ) / 2) * cN ^ (-(3 : ℝ) / 2)) ≤ (1 + 4 * δF) * (1 + 20 * δ) :=
        mul_le_mul h1dF_3 hrp2 (by have := Real.rpow_nonneg hcN_pos.le (-(3 : ℝ) / 2); positivity) (by linarith only [hδF])
      have h2 := mul_le_mul_of_nonneg_right h1 hP0_pos.le
      nlinarith only [h2, hδ_P, hδF_P, hδ, hδ16, hδF, hP0_pos]
    have hε_part : (1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) * (ε / 8) ≤ ε / 2 := by
      have h1 : (1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) ≤ (1 + 4 * δF) * (1 + 2 * δ) :=
        mul_le_mul h1dF_3 hrp1 (Real.rpow_nonneg (by linarith only [hδ]) _) (by linarith only [hδF])
      have h4 : (1 + 4 * δF) * (1 + 2 * δ) ≤ 4 := by nlinarith only [hδF, hδF_δ, hδ16]
      nlinarith only [h1, h4, hε]
    linarith only [hP_part, hε_part]
  have hmain_q : ql ^ 3 * Bbox ≤ Ql * (P0 + ε) := by
    by_cases hsign : 0 ≤ Bbox
    · calc ql ^ 3 * Bbox
          = (ql ^ 3 * F ^ 3) * (Bbox / F ^ 3) := by field_simp
        _ ≤ ((1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) * Ql) * (cN ^ (-(3 : ℝ) / 2) * P0 + ε / 8) :=
            mul_le_mul hq3_bd hBbox_div (div_nonneg hsign (by positivity)) (by positivity)
        _ = Ql * ((1 + δF) ^ 3 * (1 + δ) ^ ((3 : ℝ) / 2) * (cN ^ (-(3 : ℝ) / 2) * P0 + ε / 8)) := by ring
        _ ≤ Ql * (P0 + ε) := mul_le_mul_of_nonneg_left hfinal_c hQp.le
    · push Not at hsign
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq_nn 3) hsign.le).trans
        (mul_nonneg hQp.le (by linarith only [hP0_pos, hε]))
  linarith only [hlog_W, hmain_q]

private lemma upper_add_c {l p qv mv nv l0v : ℕ} {βl β'l δ ε α αT c : ℝ}
    (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hδ16 : δ ≤ 1 / 16) (hδ_ε : 8 * δ ≤ ε)
    (hκ_bd : ∀ r : ℝ, 0 ≤ r → r ≤ (l0v : ℝ) / (nv : ℝ) → 12 * r + 9 * r ^ 2 ≤ δ / 2)
    (hα0 : 0 ≤ α) (hα_le : α * (1 + δ / 2) ≤ 1 - 3 * δ)
    (hαT_eq : αT = α * (1 - δ)) (hαT_nn : 0 ≤ αT) (hαT_lo : 1 - 5 * δ ≤ αT)
    (hβl : 0 < βl) (hβ' : β'l = βl / (1 + δ))
    (hc_eq : c = 1 + 3 * αT * FerroSpinGap.gap l * (l0v : ℝ) ^ 2)
    (hc_ge1 : 1 ≤ c) (hc_le : c ≤ 1 + δ)
    (hql_pos : 0 < qv) (hml_pos : 1 ≤ mv) (hnl_pos : 1 ≤ nv) (hl0l_pos : 1 ≤ l0v)
    (hl_div : qv * mv ≤ l + 3) (hu_div : l + 3 ≤ qv * (mv + 1))
    (hl0_le_n : l0v ≤ nv) (h3n_lt : 3 * nv < l + 3) (hl0R : l0v < l + 3)
    (h2p : 2 * p ≤ V (torus l))
    (hshift_f : (3 * (nv : ℝ) + 2 * (l0v : ℝ)) / (mv : ℝ) ≤ δ)
    (herr_p : 3 * αT * βl * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3) ≤ δ * Bval l βl p)
    (hn_big_l : 300 ≤ (nv : ℝ) * Real.sqrt (12 * δ))
    (hsmall_l : 8 * Real.pi ^ 2 * ((nv : ℝ) / R l) ^ 2 ≤
      min ((Real.sqrt (12 * δ) / 32) ^ 2 * (Real.sqrt (12 * δ) / (128 * Real.pi))) (1 / 2))
    (hsum_w : ∑ _τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ = 1)
    (Ks : (Fin 3 → ZMod (l + 3)) → X (torus l) → X (torus l) → ℝ)
    (hKs : ∀ τ x y, Ks τ x y = β'l * symBoardKernel (torus l) x y -
      α * β'l * vGridKernel (l := l) (l0 := l0v) (n := nv) (m := mv) (q := qv) hql_pos hl_div hu_div τ x y)
    (Kavg : X (torus l) → X (torus l) → ℝ)
    (hKavg : ∀ x y, Kavg x y = ∑ τ, (V (torus l) : ℝ)⁻¹ * Ks τ x y) :
    kerSpTrace (torus l) (fun x y => βl * symBoardKernel (torus l) x y) p ≤
      Real.exp (-((1 - ε) * Bval l βl p)) * kerSpTrace (torus l) Kavg p := by
  refine kerSpTrace_add_const fun v hv => ?_
  have hker : ∀ (r : ℕ) (hr : p = r + 1), Sp (torus l) r (hr ▸ v) = 0 := fun r hr => by
    subst hr; exact LinearMap.mem_ker.mp hv
  have hV_lb := VMat_ker_lb hl0l_pos hl0R hnl_pos h2p hδ (by linarith only [hδ8]) hn_big_l hsmall_l v hker
  have hsh := shift_avg_bounds hql_pos hml_pos hnl_pos hl_div hu_div hl0_le_n h3n_lt v
  have hV_hi := VMat_le_HMat hl0l_pos hnl_pos v
  have hH_nn : 0 ≤ dotProduct v (HMat (torus l) p *ᵥ v) := quad_HMat_nonneg v
  have hV_nn : 0 ≤ dotProduct v (VMat l l0v nv p *ᵥ v) := VMat_quad_nonneg hnl_pos v
  generalize hqH_eq : dotProduct v (HMat (torus l) p *ᵥ v) = qH
  generalize hqV_eq : dotProduct v (VMat l l0v nv p *ᵥ v) = qV
  generalize hqG_eq : (V (torus l) : ℝ)⁻¹ * ∑ τ : (Fin 3 → ZMod (l + 3)),
    dotProduct v (VGridMat (l0 := l0v) (n := nv) (p := p) hql_pos hl_div hu_div τ *ᵥ v) = qG
  have hH_nn' : 0 ≤ qH := hqH_eq ▸ hH_nn
  have hV_nn' : 0 ≤ qV := hqV_eq ▸ hV_nn
  have hV_lb' : (1 - δ) * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) * dotProduct v v -
      3 * FerroSpinGap.gap l * (l0v : ℝ) ^ 2 * qH -
      3 * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3) * dotProduct v v ≤ qV := by
    rwa [hqH_eq, hqV_eq] at hV_lb
  have hsh' : (1 - (3 * (nv : ℝ) + 2 * (l0v : ℝ)) / (mv : ℝ)) * qV ≤ qG ∧ qG ≤ qV := by
    rwa [hqV_eq, hqG_eq] at hsh
  have hV_hi' : qV ≤ (1 + 12 * ((l0v : ℝ) / (nv : ℝ)) + 9 * ((l0v : ℝ) / (nv : ℝ)) ^ 2) * qH := by
    rwa [hqV_eq, hqH_eq] at hV_hi
  have havg_eq : dotProduct v (opMat (torus l) Kavg p *ᵥ v) = β'l * qH - α * β'l * qG := by
    rw [← hqH_eq, ← hqG_eq]; exact upper_avg_quad hql_pos hl_div hu_div hsum_w Ks hKs Kavg hKavg v
  have hRHS_eq : dotProduct v (opMat (torus l) (fun x y => βl * symBoardKernel (torus l) x y) p *ᵥ v) = βl * qH := by
    rw [← hqH_eq, opMat_smul, opMat_symBoardKernel, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [havg_eq, hRHS_eq]
  have hκ_l : 12 * ((l0v : ℝ) / (nv : ℝ)) + 9 * ((l0v : ℝ) / (nv : ℝ)) ^ 2 ≤ δ / 2 :=
    hκ_bd _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) le_rfl
  have hV_lb_s : (1 - δ) * Bval l βl p * dotProduct v v -
      3 * βl * (FerroSpinGap.gap l * (l0v : ℝ) ^ 2) * qH -
      (3 * βl * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3)) * dotProduct v v ≤ βl * qV := by
    have h1 := mul_le_mul_of_nonneg_left hV_lb' hβl.le
    have heqB : βl * ((1 - δ) * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) * dotProduct v v) =
        (1 - δ) * Bval l βl p * dotProduct v v := by unfold Bval; ring
    have heqH : βl * (3 * FerroSpinGap.gap l * (l0v : ℝ) ^ 2 * qH) =
        3 * βl * (FerroSpinGap.gap l * (l0v : ℝ) ^ 2) * qH := by ring
    have heqE : βl * (3 * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3) * dotProduct v v) =
        (3 * βl * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3)) * dotProduct v v := by ring
    linarith only [h1, heqB, heqH, heqE]
  have herr_p' : αT * (3 * βl * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3)) ≤ δ * Bval l βl p := by
    linarith only [herr_p, show αT * (3 * βl * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3)) =
      3 * αT * βl * (p : ℝ) / (stepVar nv * (l0v : ℝ) ^ 3) by ring]
  exact upper_add_c_combine hδ hδ16 hδ_ε hκ_l hα0 hα_le hαT_eq hαT_nn hαT_lo hβl hβ'
    (hc_eq.trans (by ring)) hc_ge1 hc_le hshift_f herr_p' hH_nn' hV_nn'
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Bval_nonneg hβl.le h2p) hV_lb_s hsh'.1 hsh'.2
    (hV_hi'.trans_eq (by ring))

private lemma upper_finish_at_l {l p qv mv nv l0v : ℕ}
    {βl β'l δ δF ε α F G cN P0 Ql : ℝ}
    (hβl : 0 < βl) (hβ'l : 0 < β'l) (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hδ16 : δ ≤ 1 / 16)
    (hδF : 0 < δF) (hδF_δ : 4 * δF ≤ δ) (hε : 0 < ε) (hP0_pos : 0 < P0)
    (hδ_P : 20 * δ * P0 ≤ ε / 5) (hδF_P : 4 * δF * (1 + 20 * δ) * P0 ≤ ε / 5)
    (hF_pos : 0 < F) (hcN_pos : 0 < cN) (hα0 : 0 ≤ α) (hQp : 0 < Ql)
    (hQ_eq : Ql = R l ^ 3 * βl ^ (-(3 : ℝ) / 2)) (hβ'_eq : β'l = βl / (1 + δ))
    (hql_pos : 0 < qv) (hml_pos : 1 ≤ mv) (hnl_pos : 1 ≤ nv)
    (hl_div : qv * mv ≤ l + 3) (hu_div : l + 3 ≤ qv * (mv + 1))
    (h2p : 2 * p ≤ V (torus l)) (hV_pos : (0 : ℝ) < V (torus l))
    (hw_box : (mv : ℝ) + 1 ≤ 2 * F * Real.sqrt β'l)
    (hqr_hi : (qv : ℝ) ≤ (1 + δF) * (R l / (F * Real.sqrt β'l)))
    (hF_N : neumannLog 0 cN F / F ^ 3 ≤ cN ^ (-(3 : ℝ) / 2) * P0 + ε / 32)
    (hG_bose : 1152 / (G ^ 2 * δ * Real.sqrt δ) ≤ ε / 32)
    (hF_cost : 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|) / F ^ 3 ≤ ε / 32)
    (hrp1 : (1 + δ) ^ ((3 : ℝ) / 2) ≤ 1 + 2 * δ)
    (hrp2 : (1 + δ) ^ ((3 : ℝ) / 2) * cN ^ (-(3 : ℝ) / 2) ≤ 1 + 20 * δ)
    (hsum_w : ∑ _τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ = 1)
    (Ks : (Fin 3 → ZMod (l + 3)) → X (torus l) → X (torus l) → ℝ)
    (hKs : ∀ τ x y, Ks τ x y = β'l * symBoardKernel (torus l) x y -
      α * β'l * vGridKernel (l0 := l0v) (n := nv) hql_pos hl_div hu_div τ x y)
    (Kavg : X (torus l) → X (torus l) → ℝ)
    (hKavg : ∀ x y, Kavg x y = ∑ τ, (V (torus l) : ℝ)⁻¹ * Ks τ x y)
    (hadd_c : kerSpTrace (torus l) (fun x y => βl * symBoardKernel (torus l) x y) p ≤
      Real.exp (-((1 - ε) * Bval l βl p)) * kerSpTrace (torus l) Kavg p)
    (hboxl : ∀ bs : Fin 3 → ℕ, (∀ i, mv ≤ bs i ∧ bs i ≤ mv + 1) →
      Real.log (topZMat (rectBox bs)
        (fun x y => (1 - δ) * β'l * symBoardKernel (rectBox bs) x y -
          α * β'l * vBoxKernel l l0v nv bs x y) 0) ≤
      neumannLog 0 ((1 - 2 * δ) * (1 - δ)) F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 + F ^ 3 * (ε / 32))
    (hcN_eq : cN = (1 - 2 * δ) * (1 - δ)) :
    Real.log (W (torus l) βl p) ≤ Ql * (P0 + ε) - (1 - ε) * Bval l βl p := by
  have hW_eq : W (torus l) βl p =
      kerSpTrace (torus l) (fun x y => βl * symBoardKernel (torus l) x y) p := by
    rw [← kerSpTrace_scale_HMat (torus l) p h2p βl]
    exact kerSpTrace_eq_of_opMat (by rw [opMat_smul, opMat_smul, opMat_boardKernel, opMat_symBoardKernel])
  have hjen : kerSpTrace (torus l) Kavg p ≤ ∑ τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ * kerSpTrace (torus l) (Ks τ) p :=
    kerSpTrace_jensen (fun _ : (Fin 3 → ZMod (l + 3)) => (V (torus l) : ℝ)⁻¹)
      (fun _ => inv_nonneg.mpr hV_pos.le) hsum_w Kavg Ks
      (fun v _ => (by
        have hKeq : Kavg = fun x y => ∑ τ, (V (torus l) : ℝ)⁻¹ * Ks τ x y :=
          funext fun x => funext fun y => hKavg x y
        rw [hKeq]; exact (opMat_avg_quad _ Ks v).ge))
  let Bbox : ℝ := neumannLog 0 cN F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 + F ^ 3 * (ε / 32)
  have hlog_tau : ∀ τ : (Fin 3 → ZMod (l + 3)),
      kerSpTrace (torus l) (Ks τ) p ≤
        Real.exp ((qv : ℝ) ^ 3 * (Bbox + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|))) := by
    intro τ
    have hle_top : kerSpTrace (torus l) (Ks τ) p ≤ topZMat (torus l) (Ks τ) 0 :=
      kerSpTrace_le_topZMat (torus l) (Ks τ) h2p
    have hKeq : Ks τ = fun x y => β'l * symBoardKernel (torus l) x y -
        α * β'l * vGridKernel (l0 := l0v) (n := nv) hql_pos hl_div hu_div τ x y :=
      funext fun x => funext fun y => hKs τ x y
    have hcp := coarse_pot_bound (l0 := l0v) hql_pos (by omega : 0 < mv) hnl_pos hl_div hu_div
      hβ'l hδ (by linarith only [hδ8]) hα0 hF_pos hw_box τ
      (fun b => by
        have h := hboxl (fun i => blockLen l mv qv (b i)) (fun i => by
          unfold blockLen; split_ifs <;> omega)
        exact h)
    rw [← hKeq, ← hcN_eq] at hcp
    exact hle_top.trans (by
      have := Real.exp_le_exp.mpr hcp
      rwa [Real.exp_log (topZMat_pos _ _ _)] at this)
  have hW_tot : W (torus l) βl p ≤
      Real.exp ((qv : ℝ) ^ 3 * (Bbox + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|)) -
        (1 - ε) * Bval l βl p) := by
    calc W (torus l) βl p
        ≤ Real.exp (-((1 - ε) * Bval l βl p)) *
            ∑ τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ * kerSpTrace (torus l) (Ks τ) p := by
          rw [hW_eq]; exact hadd_c.trans (mul_le_mul_of_nonneg_left hjen (Real.exp_pos _).le)
      _ ≤ Real.exp (-((1 - ε) * Bval l βl p)) *
            ∑ _τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ *
              Real.exp ((qv : ℝ) ^ 3 * (Bbox + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hlog_tau τ) (inv_nonneg.mpr hV_pos.le))
            (Real.exp_pos _).le
      _ = Real.exp ((qv : ℝ) ^ 3 * (Bbox + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|)) -
            (1 - ε) * Bval l βl p) := by
          rw [← Finset.sum_mul, hsum_w, one_mul, ← Real.exp_add]; congr 1; ring
  have hlog_W : Real.log (W (torus l) βl p) ≤
      (qv : ℝ) ^ 3 * (Bbox + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|)) -
        (1 - ε) * Bval l βl p := by
    have := Real.log_le_log (W_pos h2p βl) hW_tot
    rwa [Real.log_exp] at this
  have hBbox_div : (Bbox + 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|)) / F ^ 3 ≤
      cN ^ (-(3 : ℝ) / 2) * P0 + ε / 8 := by
    dsimp [Bbox]
    have heq : (neumannLog 0 cN F + 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 + F ^ 3 * (ε / 32) +
          1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|)) / F ^ 3 =
        neumannLog 0 cN F / F ^ 3 + 1152 / (G ^ 2 * δ * Real.sqrt δ) + ε / 32 +
          1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|) / F ^ 3 := by field_simp
    rw [heq]; linarith only [hF_N, hG_bose, hF_cost]
  rw [hβ'_eq] at hqr_hi
  exact upper_final_ineq hδ hδ16 hδF (by linarith only [hδF_δ]) hε hP0_pos hδ_P hδF_P hF_pos hcN_pos hβl hQp
    hQ_eq hqr_hi hBbox_div hrp1 hrp2 hlog_W (Nat.cast_nonneg _) (by unfold R; positivity)

private lemma upper_choose_F {δ ε G P0 : ℝ} (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε : 0 < ε) (hP0_pos : 0 < P0) :
    let cN : ℝ := (1 - 2 * δ) * (1 - δ)
    ∃ F : ℝ, 0 < cN ∧ max (20 * G) (12 * G / δ) ≤ F ∧ 1 ≤ F ∧
      1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|) / F ^ 3 ≤ ε / 32 ∧
      neumannLog 0 cN F / F ^ 3 ≤ cN ^ (-(3 : ℝ) / 2) * pressure 0 + ε / 32 ∧
      12 * G / F ≤ δ := by
  have _ := hP0_pos
  let cN : ℝ := (1 - 2 * δ) * (1 - δ)
  have hcN_pos : 0 < cN := mul_pos (by linarith only [hδ16]) (by linarith only [hδ16])
  have hNlim := neumannLog_limit (b := 0) le_rfl hcN_pos
  have hcost_lim : Tendsto (fun F : ℝ => 1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|) / F ^ 3)
      atTop (𝓝 0) := by
    have hlog_eq : ∀ᶠ F : ℝ in atTop,
        |Real.log (δ / (10000 * F ^ 2))| ≤ |Real.log (δ / 10000)| + 2 * F := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with F hF
      rw [show δ / (10000 * F ^ 2) = (δ / 10000) / F ^ 2 by ring,
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      have hlg : |Real.log F| ≤ F := by
        have h1 : Real.log F ≤ F := (Real.log_le_sub_one_of_pos (by linarith only [hF])).trans (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg hF)]; exact h1
      have := abs_sub (Real.log (δ / 10000)) (2 * Real.log F)
      rw [Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at *
      linarith only [this, hlg]
    refine squeeze_zero_norm' (a := fun F => 1000 * (1 + |Real.log (δ / 10000)| + 2 * F) / F ^ 3) ?_ ?_
    · filter_upwards [hlog_eq, eventually_ge_atTop (1 : ℝ)] with F hF hF1
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith only [hF]) (by positivity)
    · have h1 : Tendsto (fun F : ℝ => (1000 * (1 + |Real.log (δ / 10000)|)) * (F ^ 3)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))).const_mul
          (1000 * (1 + |Real.log (δ / 10000)|))
      have h2 : Tendsto (fun F : ℝ => (2000 : ℝ) * (F ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (2000 : ℝ)
      have hsum := h1.add h2; rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with F hF
      have hF0 : F ≠ 0 := by linarith only [hF]
      field_simp; ring
  have hF_ev : ∀ᶠ F : ℝ in atTop,
      max (20 * G) (12 * G / δ) ≤ F ∧ 1 ≤ F ∧
      1000 * (1 + |Real.log (δ / (10000 * F ^ 2))|) / F ^ 3 ≤ ε / 32 ∧
      neumannLog 0 cN F / F ^ 3 ≤ cN ^ (-(3 : ℝ) / 2) * pressure 0 + ε / 32 := by
    filter_upwards [eventually_ge_atTop (max (max (20 * G) (12 * G / δ)) 1),
      hcost_lim.eventually (gt_mem_nhds (show 0 < ε / 32 by positivity)),
      hNlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < ε / 32 by positivity)))]
      with F hF1 hF2 hF3
    exact ⟨le_trans (le_max_left _ _) hF1, le_trans (le_max_right _ _) hF1, hF2.le, hF3.le⟩
  obtain ⟨F, hFG, hF1, hF_cost, hF_N⟩ := hF_ev.exists
  have hF_shift : 12 * G / F ≤ δ := by
    have h1 : 12 * G / δ ≤ F := le_trans (le_max_right _ _) hFG
    have h2 : 12 * G ≤ F * δ := (div_le_iff₀ hδ).mp h1
    rw [div_le_iff₀ (by linarith only [hF1])]; linarith only [h2]
  exact ⟨F, hcN_pos, hFG, hF1, hF_cost, hF_N, hF_shift⟩

/-- **Uniform window upper bound** (`hwin_hi` for `Bridge.helix_of_window`). -/
theorem window_upper {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      (ε / 2) * Q β l ≤ Bval l (β l) p → Bval l (β l) p ≤ C * Q β l →
      Real.log (W (torus l) (β l) p) ≤ Q β l * (pressure 0 + ε) - (1 - ε) * Bval l (β l) p := by
  intro ε hε _C _hC
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [upper_thermal hp hβ hh hε] with l hl p h2p hBlo _hBhi
    have hBp : 0 ≤ Bval l (β l) p := Bval_nonneg (hp l).le h2p
    have hSe : entropy ((p : ℝ) / Q β l) ≤ pressure 0 := by
      unfold entropy
      refine csInf_le ⟨0, fun z ⟨b, hb, hz⟩ => by
        rw [hz]; exact add_nonneg (pressure_pos hb).le (mul_nonneg hb (div_nonneg (Nat.cast_nonneg p) (Q_pos hp l).le))⟩
        ⟨0, le_rfl, by simp⟩
    have h1 := hl p h2p
    nlinarith only [h1, hSe, Q_pos hp l, hBp, hε1]
  push Not at hε1
  have hP0_pos : 0 < pressure 0 := pressure_pos le_rfl
  have ⟨δ, hδ, hδ_ε, hδ16, hδ8, hδ_P⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * δ ≤ ε ∧ δ ≤ 1 / 16 ∧ δ < 1 / 8 ∧
      20 * δ * pressure 0 ≤ ε / 5 := by
    let δ : ℝ := min (ε / 16) (min (1 / 16) (ε / (100 * (pressure 0 + 1))))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have hδ_ε : 8 * δ ≤ ε := by linarith only [hε, min_le_left (ε / 16) (min (1 / 16) (ε / (100 * (pressure 0 + 1))))]
    have hδ16 : δ ≤ 1 / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ8 : δ < 1 / 8 := by linarith only [hδ16]
    have hδ_P : 20 * δ * pressure 0 ≤ ε / 5 := by
      have h1 : δ ≤ ε / (100 * (pressure 0 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : δ * (pressure 0 + 1) ≤ ε / 100 := by
        have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (pressure 0 + 1))).mp h1
        linarith only [h2']
      nlinarith only [h2, hδ, hP0_pos]
    exact ⟨δ, hδ, hδ_ε, hδ16, hδ8, hδ_P⟩
  have ⟨κ, hκ, hκ_le1, hκ_bd⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 12 * κ + 9 * κ ^ 2 ≤ δ / 2 := by
    let κ : ℝ := min (δ / 60) (1 / 20)
    have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
    have hκ_le1 : κ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have hκ_bd : 12 * κ + 9 * κ ^ 2 ≤ δ / 2 := by
      have h1 : κ ≤ δ / 60 := min_le_left _ _
      have hsq : κ ^ 2 ≤ κ := by nlinarith only [hκ, hκ_le1]
      nlinarith only [h1, hsq, hκ]
    exact ⟨κ, hκ, hκ_le1, hκ_bd⟩
  have ⟨α, hα0, hα1, hα_le, hα_lo⟩ : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ α * (1 + δ / 2) ≤ 1 - 3 * δ ∧ 1 - 4 * δ ≤ α := by
    let α : ℝ := (1 - 3 * δ) / (1 + δ / 2)
    have hα0 : 0 ≤ α := div_nonneg (by linarith only [hδ16]) (by linarith only [hδ])
    have hα1 : α ≤ 1 := (div_le_one (by linarith only [hδ])).mpr (by linarith only [hδ])
    have hα_le : α * (1 + δ / 2) ≤ 1 - 3 * δ :=
      (div_mul_cancel₀ _ (by linarith only [hδ] : (1 + δ / 2 : ℝ) ≠ 0)).le
    have hα_lo : 1 - 4 * δ ≤ α := by
      rw [le_div_iff₀ (by linarith only [hδ])]; nlinarith only [hδ, sq_nonneg δ]
    exact ⟨α, hα0, hα1, hα_le, hα_lo⟩
  -- Choose `G` large enough for both `bose_low_tail_le` and `VMat_ker_lb`.
  have ⟨G, hG2, hG1, hGκ, hG_bose, hG_err⟩ : ∃ G : ℝ, 2 ≤ G ∧ 1 ≤ G ∧ 2 ≤ κ * G ∧
      1152 / (G ^ 2 * δ * Real.sqrt δ) ≤ ε / 32 ∧ 6144 / (ε * G ^ 5 * κ ^ 3) ≤ δ := by
    let G : ℝ := max (max 2 (2 / κ)) (max (32 * 1152 / (ε * δ * Real.sqrt δ) + 1) (6144 / (ε * δ * κ ^ 3) + 1))
    have hG2 : 2 ≤ G := le_trans (le_max_left _ _) (le_max_left _ _)
    have hG1 : 1 ≤ G := by linarith only [hG2]
    have hGκ : 2 ≤ κ * G := by
      have : 2 / κ ≤ G := le_trans (le_max_right _ _) (le_max_left _ _)
      rwa [div_le_iff₀ hκ, mul_comm] at this
    have hG_bose : 1152 / (G ^ 2 * δ * Real.sqrt δ) ≤ ε / 32 := by
      have h1 : 32 * 1152 / (ε * δ * Real.sqrt δ) ≤ G := by
        have hm : 32 * 1152 / (ε * δ * Real.sqrt δ) + 1 ≤ G :=
          le_trans (le_max_left (32 * 1152 / (ε * δ * Real.sqrt δ) + 1) (6144 / (ε * δ * κ ^ 3) + 1))
            (le_max_right (max 2 (2 / κ)) (max (32 * 1152 / (ε * δ * Real.sqrt δ) + 1) (6144 / (ε * δ * κ ^ 3) + 1)))
        linarith only [hm]
      have h2 : G ≤ G ^ 2 := by nlinarith only [hG1]
      have hpos : 0 < ε * δ * Real.sqrt δ := by positivity
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
      have h3 : 32 * 1152 ≤ G * (ε * δ * Real.sqrt δ) := (div_le_iff₀ hpos).mp h1
      have h4 : G * (ε * δ * Real.sqrt δ) ≤ G ^ 2 * (ε * δ * Real.sqrt δ) :=
        mul_le_mul_of_nonneg_right h2 hpos.le
      rw [show ε * (G ^ 2 * δ * Real.sqrt δ) = G ^ 2 * (ε * δ * Real.sqrt δ) by ring]
      linarith only [h3, h4]
    have hG_err : 6144 / (ε * G ^ 5 * κ ^ 3) ≤ δ := by
      have h1 : 6144 / (ε * δ * κ ^ 3) ≤ G := by
        have hm : 6144 / (ε * δ * κ ^ 3) + 1 ≤ G :=
          le_trans (le_max_right (32 * 1152 / (ε * δ * Real.sqrt δ) + 1) (6144 / (ε * δ * κ ^ 3) + 1))
            (le_max_right (max 2 (2 / κ)) (max (32 * 1152 / (ε * δ * Real.sqrt δ) + 1) (6144 / (ε * δ * κ ^ 3) + 1)))
        linarith only [hm]
      have h2 : G ≤ G ^ 5 := by nlinarith only [hG1, sq_nonneg (G - 1), pow_nonneg (by linarith only [hG1] : 0 ≤ G) 3]
      have hpos : 0 < ε * δ * κ ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have h3 : 6144 ≤ G * (ε * δ * κ ^ 3) := (div_le_iff₀ hpos).mp h1
      have h4 : G * (ε * δ * κ ^ 3) ≤ G ^ 5 * (ε * δ * κ ^ 3) :=
        mul_le_mul_of_nonneg_right h2 hpos.le
      rw [show δ * (ε * G ^ 5 * κ ^ 3) = G ^ 5 * (ε * δ * κ ^ 3) by ring]
      linarith only [h3, h4]
    exact ⟨G, hG2, hG1, hGκ, hG_bose, hG_err⟩
  -- Choose `F` large enough for `shift_avg_bounds`, `coarse_pot_bound`, and `neumannLog_limit`.
  let cN : ℝ := (1 - 2 * δ) * (1 - δ)
  obtain ⟨F, hcN_pos, hFG, hF1, hF_cost, hF_N, hF_shift⟩ := upper_choose_F (G := G) hδ hδ16 hε hP0_pos
  have hF_pos : 0 < F := by linarith only [hF1]
  -- Define sequences at rescaled inverse temperature `β' l = β l / (1 + δ)`.
  let β' : ℕ → ℝ := fun l => β l / (1 + δ)
  have hβ' : ∀ l, 0 < β' l := fun l => div_pos (hp l) (by linarith only [hδ])
  have hβ'_top : Tendsto β' atTop atTop := by
    simpa [β', div_eq_mul_inv] using hβ.atTop_mul_const (inv_pos.mpr (by linarith only [hδ]))
  have hsqrt_top : Tendsto (fun l => Real.sqrt (β' l)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hβ'_top
  have hh' : Tendsto (fun l => β' l / R l ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun l => div_nonneg (hβ' l).le (sq_nonneg _)) (fun l => ?_) hh
    exact div_le_div_of_nonneg_right (div_le_self (hp l).le (by linarith only [hδ])) (sq_nonneg _)
  have hsqrt_R : Tendsto (fun l => Real.sqrt (β' l) / R l) atTop (𝓝 0) := by
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hh'
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun l => ?_
    rw [Function.comp_apply, Real.sqrt_div (hβ' l).le, Real.sqrt_sq (R_pos l).le]
  let m0 : ℕ → ℕ := fun l => Nat.floor (F * Real.sqrt (β' l))
  let q : ℕ → ℕ := fun l => (l + 3) / m0 l
  let m : ℕ → ℕ := fun l => (l + 3) / q l
  let n : ℕ → ℕ := fun l => Nat.floor (G * Real.sqrt (β' l))
  let l0 : ℕ → ℕ := fun l => Nat.floor (κ * (n l : ℝ))
  have hm0_top : Tendsto (fun l => (m0 l : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun l => (Nat.sub_one_lt_floor _).le) ?_
    exact (hsqrt_top.const_mul_atTop hF_pos).atTop_add tendsto_const_nhds
  have hm0_ratio : Tendsto (fun l => (m0 l : ℝ) / Real.sqrt (β' l)) atTop (𝓝 F) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun l => F - (Real.sqrt (β' l))⁻¹) (h := fun _ => F) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hsqrt_top)
    · filter_upwards [hsqrt_top.eventually_gt_atTop 0] with l hs
      have hfl := (Nat.sub_one_lt_floor (F * Real.sqrt (β' l))).le
      have := div_le_div_of_nonneg_right hfl hs.le
      have heq : (F * Real.sqrt (β' l) - 1) / Real.sqrt (β' l) = F - (Real.sqrt (β' l))⁻¹ := by
        field_simp
      linarith only [this, heq]
    · filter_upwards [hsqrt_top.eventually_gt_atTop 0] with l hs
      exact (div_le_iff₀ hs).mpr (Nat.floor_le (by positivity))
  have hq_ratio : Tendsto (fun l => (q l : ℝ) / (R l / (F * Real.sqrt (β' l)))) atTop (𝓝 1) := by
    have hRq : Tendsto (fun l => R l / (F * Real.sqrt (β' l))) atTop atTop := by
      refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hsqrt_R.const_mul F) (Eventually.of_forall fun l => by
          change 0 < F * (Real.sqrt (β' l) / R l); exact mul_pos hF_pos (div_pos (Real.sqrt_pos.mpr (hβ' l)) (R_pos l))))).congr fun l => ?_
      change (F * (Real.sqrt (β' l) / R l))⁻¹ = R l / (F * Real.sqrt (β' l)); field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun l => 1 - (R l / (F * Real.sqrt (β' l)))⁻¹)
      (h := fun l => F / ((m0 l : ℝ) / Real.sqrt (β' l))) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hRq)
    · have h := (tendsto_const_nhds (x := F)).div hm0_ratio hF_pos.ne'
      rw [div_self hF_pos.ne'] at h; exact h.congr fun _ => rfl
    · filter_upwards [hm0_top.eventually_ge_atTop 1, hsqrt_top.eventually_gt_atTop 0] with l hm01 hs
      have hm0p : 0 < m0 l := by exact_mod_cast (by linarith only [hm01] : (0 : ℝ) < m0 l)
      have hdiv_lb : R l / (m0 l : ℝ) - 1 < (q l : ℝ) := by
        have hlt : l + 3 < (q l + 1) * m0 l := by
          dsimp [q]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hm0p
        have hlt' : R l < ((q l : ℝ) + 1) * (m0 l : ℝ) := by unfold R; exact_mod_cast hlt
        have := (div_lt_iff₀ (show (0 : ℝ) < m0 l by positivity)).mpr hlt'
        linarith only [this]
      have h1 : R l / (F * Real.sqrt (β' l)) ≤ R l / (m0 l : ℝ) :=
        div_le_div_of_nonneg_left (R_pos l).le (by positivity) (Nat.floor_le (by positivity))
      have h2 : R l / (F * Real.sqrt (β' l)) - 1 ≤ (q l : ℝ) := by linarith only [hdiv_lb, h1]
      have hpos : 0 < R l / (F * Real.sqrt (β' l)) := by have := R_pos l; positivity
      have := div_le_div_of_nonneg_right h2 hpos.le
      have heq : (R l / (F * Real.sqrt (β' l)) - 1) / (R l / (F * Real.sqrt (β' l))) =
          1 - (R l / (F * Real.sqrt (β' l)))⁻¹ := by
        have hR0 : R l ≠ 0 := (R_pos l).ne'; field_simp
      linarith only [this, heq]
    · filter_upwards [hm0_top.eventually_ge_atTop 1, hsqrt_top.eventually_gt_atTop 0] with l hm01 hs
      have hm0p : (0 : ℝ) < m0 l := by linarith only [hm01]
      have hq_le : (q l : ℝ) * (m0 l : ℝ) ≤ R l := by
        unfold R; exact_mod_cast Nat.div_mul_le_self (l + 3) (m0 l)
      have h1 : (q l : ℝ) ≤ R l / (m0 l : ℝ) := (le_div_iff₀ hm0p).mpr hq_le
      have hpos : 0 < R l / (F * Real.sqrt (β' l)) := by have := R_pos l; positivity
      calc (q l : ℝ) / (R l / (F * Real.sqrt (β' l)))
          ≤ (R l / (m0 l : ℝ)) / (R l / (F * Real.sqrt (β' l))) := div_le_div_of_nonneg_right h1 hpos.le
        _ = F / ((m0 l : ℝ) / Real.sqrt (β' l)) := by have := R_pos l; field_simp
  have hm_ratio : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β' l)) atTop (𝓝 F) := by
    have hinv_q : Tendsto (fun l => F / ((q l : ℝ) / (R l / (F * Real.sqrt (β' l))))) atTop (𝓝 F) := by
      have h := (tendsto_const_nhds (x := F)).div hq_ratio one_ne_zero
      rw [div_one] at h; exact h.congr fun _ => rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun l => F / ((q l : ℝ) / (R l / (F * Real.sqrt (β' l)))) - (Real.sqrt (β' l))⁻¹)
      (h := fun l => F / ((q l : ℝ) / (R l / (F * Real.sqrt (β' l))))) ?_ hinv_q ?_ ?_
    · simpa using hinv_q.sub (tendsto_inv_atTop_zero.comp hsqrt_top)
    · filter_upwards [hq_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hsqrt_top.eventually_gt_atTop 0] with l hqr hs
      have hpos_r : 0 < R l / (F * Real.sqrt (β' l)) := by have := R_pos l; positivity
      have hq_pos : 0 < q l := by
        have hq0 : (0 : ℝ) < (q l : ℝ) / (R l / (F * Real.sqrt (β' l))) := by linarith only [hqr]
        have : (0 : ℝ) < (q l : ℝ) := (lt_div_iff₀ hpos_r).mp hq0 |> fun h => by linarith only [h]
        exact_mod_cast this
      have hlt : l + 3 < (m l + 1) * q l := by
        dsimp [m]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hq_pos
      have hlt' : R l < ((m l : ℝ) + 1) * (q l : ℝ) := by unfold R; exact_mod_cast hlt
      have hlb : R l / (q l : ℝ) - 1 < (m l : ℝ) := by
        have := (div_lt_iff₀ (show (0 : ℝ) < q l by positivity)).mpr hlt'; linarith only [this]
      have := div_le_div_of_nonneg_right hlb.le hs.le
      have heq : (R l / (q l : ℝ) - 1) / Real.sqrt (β' l) =
          F / ((q l : ℝ) / (R l / (F * Real.sqrt (β' l)))) - (Real.sqrt (β' l))⁻¹ := by
        have hR0 : R l ≠ 0 := (R_pos l).ne'
        have hq0 : (q l : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        field_simp [hR0, hq0, hs.ne', hF_pos.ne']
      linarith only [this, heq]
    · filter_upwards [hq_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hsqrt_top.eventually_gt_atTop 0] with l hqr hs
      have hpos_r : 0 < R l / (F * Real.sqrt (β' l)) := by have := R_pos l; positivity
      have hq_pos : (0 : ℝ) < q l := by
        have hq0 : (0 : ℝ) < (q l : ℝ) / (R l / (F * Real.sqrt (β' l))) := by linarith only [hqr]
        have := (lt_div_iff₀ hpos_r).mp hq0; linarith only [this]
      have hle : (m l : ℝ) * (q l : ℝ) ≤ R l := by
        unfold R; exact_mod_cast Nat.div_mul_le_self (l + 3) (q l)
      calc (m l : ℝ) / Real.sqrt (β' l)
          ≤ (R l / (q l : ℝ)) / Real.sqrt (β' l) := div_le_div_of_nonneg_right ((le_div_iff₀ hq_pos).mpr hle) hs.le
        _ = F / ((q l : ℝ) / (R l / (F * Real.sqrt (β' l)))) := by
            have := R_pos l; field_simp
  have hm_top : Tendsto m atTop atTop := by
    have hr_top : Tendsto (fun l => (m l : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hsqrt_top.const_mul_atTop (show 0 < F / 2 by positivity))
      filter_upwards [hm_ratio.eventually (lt_mem_nhds (by linarith only [hF_pos] : F / 2 < F)),
        hsqrt_top.eventually_gt_atTop 0] with l hr hs
      exact ((lt_div_iff₀ hs).mp hr).le
    exact tendsto_atTop.mpr fun K => by
      filter_upwards [hr_top.eventually_ge_atTop (K : ℝ)] with l hl; exact_mod_cast hl
  have hn_ratio : Tendsto (fun l => (n l : ℝ) / Real.sqrt (β' l)) atTop (𝓝 G) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun l => G - (Real.sqrt (β' l))⁻¹) (h := fun _ => G) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hsqrt_top)
    · filter_upwards [hsqrt_top.eventually_gt_atTop 0] with l hs
      have hfl := (Nat.sub_one_lt_floor (G * Real.sqrt (β' l))).le
      have := div_le_div_of_nonneg_right hfl hs.le
      have heq : (G * Real.sqrt (β' l) - 1) / Real.sqrt (β' l) = G - (Real.sqrt (β' l))⁻¹ := by field_simp
      linarith only [this, heq]
    · filter_upwards [hsqrt_top.eventually_gt_atTop 0] with l hs
      exact (div_le_iff₀ hs).mpr (Nat.floor_le (by positivity))
  have hl0_ratio : Tendsto (fun l => (l0 l : ℝ) / Real.sqrt (β' l)) atTop (𝓝 (κ * G)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun l => κ * ((n l : ℝ) / Real.sqrt (β' l)) - (Real.sqrt (β' l))⁻¹)
      (h := fun l => κ * ((n l : ℝ) / Real.sqrt (β' l))) ?_ (hn_ratio.const_mul κ) ?_ ?_
    · simpa using (hn_ratio.const_mul κ).sub (tendsto_inv_atTop_zero.comp hsqrt_top)
    · filter_upwards [hsqrt_top.eventually_gt_atTop 0] with l hs
      have hfl := (Nat.sub_one_lt_floor (κ * (n l : ℝ))).le
      have := div_le_div_of_nonneg_right hfl hs.le
      have heq : (κ * (n l : ℝ) - 1) / Real.sqrt (β' l) =
          κ * ((n l : ℝ) / Real.sqrt (β' l)) - (Real.sqrt (β' l))⁻¹ := by ring
      linarith only [this, heq]
    · filter_upwards [hsqrt_top.eventually_gt_atTop 0] with l hs
      exact (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hs.le).trans_eq (by ring)
  have hl0_top : Tendsto (fun l => (l0 l : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hsqrt_top.const_mul_atTop (show 0 < 1 by norm_num))
    filter_upwards [hl0_ratio.eventually (lt_mem_nhds (by linarith only [hGκ] : (1 : ℝ) < κ * G)),
      hsqrt_top.eventually_gt_atTop 0] with l hr hs
    exact ((lt_div_iff₀ hs).mp hr).le
  have hn_top : Tendsto (fun l => (n l : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hsqrt_top.const_mul_atTop (show 0 < 1 by norm_num))
    filter_upwards [hn_ratio.eventually (lt_mem_nhds (by linarith only [hG2] : (1 : ℝ) < G)),
      hsqrt_top.eventually_gt_atTop 0] with l hr hs
    exact ((lt_div_iff₀ hs).mp hr).le
  -- Single-box residual upper bound at `β' l`.
  have hbox_ev := single_box_res_upper (m := m) (l0 := l0) (n := n) (β := β')
    (F := F) (δ := δ) (α := α) (G := G) (ε := F ^ 3 * (ε / 32))
    hm_top hβ' hβ'_top hm_ratio
    (by
      filter_upwards [hl0_top.eventually_ge_atTop 1,
        hl0_ratio.eventually (lt_mem_nhds (by linarith only [hGκ] : (1 : ℝ) < κ * G)),
        hsqrt_top.eventually_gt_atTop 0,
        hsqrt_R.eventually (gt_mem_nhds (show 0 < 1 / (8 * (κ * G)) by positivity))] with l hl1 hr hs hsr
      have h1 : 1 ≤ l0 l := by exact_mod_cast hl1
      have hlb : Real.sqrt (β' l) ≤ (l0 l : ℝ) := by
        have := ((lt_div_iff₀ hs).mp hr).le; linarith only [this]
      have h2 : 2 * (l0 l : ℝ) < R l := by
        have hub : (l0 l : ℝ) ≤ κ * G * Real.sqrt (β' l) := by
          have h1' : (l0 l : ℝ) ≤ κ * (n l : ℝ) := Nat.floor_le (by positivity)
          have h2' : (n l : ℝ) ≤ G * Real.sqrt (β' l) := Nat.floor_le (by positivity)
          have h3' := mul_le_mul_of_nonneg_left h2' hκ.le
          linarith only [h1', h3']
        have hlt := (div_lt_iff₀ (R_pos l)).mp hsr
        have hpos : 0 < κ * G := by linarith only [hGκ]
        have : 2 * (κ * G * Real.sqrt (β' l)) < R l := by
          have hmul := mul_lt_mul_of_pos_right hlt (show 0 < 8 * (κ * G) by positivity)
          have hL : 1 / (8 * (κ * G)) * R l * (8 * (κ * G)) = R l := by field_simp
          nlinarith only [hmul, hL, hpos, hs]
        linarith only [hub, this]
      have h2' : 2 * l0 l < l + 3 := by unfold R at h2; exact_mod_cast h2
      have h3 : Real.sqrt (β' l) ≤ (l0 l : ℝ) * (4 * F) := by
        nlinarith only [hlb, hF1, Nat.cast_nonneg (α := ℝ) (l0 l)]
      exact ⟨h1, h2', h3⟩)
    hl0_top
    (by
      filter_upwards [hn_top.eventually_ge_atTop 2,
        hn_ratio.eventually (lt_mem_nhds (by linarith only [hG2] : G / 2 < G)),
        hsqrt_top.eventually_gt_atTop 0,
        hsqrt_R.eventually (gt_mem_nhds (show 0 < 1 / (8 * G) by positivity))] with l hn2 hr hs hsr
      have h1 : 1 ≤ n l := by exact_mod_cast (by linarith only [hn2] : (1 : ℝ) ≤ n l)
      have hl0_le : l0 l ≤ n l := by
        have h : (l0 l : ℝ) ≤ (n l : ℝ) := (Nat.floor_le (by positivity)).trans
          (mul_le_of_le_one_left (Nat.cast_nonneg _) hκ_le1)
        exact_mod_cast h
      have hn_ub : (n l : ℝ) ≤ G * Real.sqrt (β' l) := Nat.floor_le (by positivity)
      have h2 : 2 * (n l : ℝ) + (l0 l : ℝ) < R l := by
        have hlt := (div_lt_iff₀ (R_pos l)).mp hsr
        have : 3 * G * Real.sqrt (β' l) < R l := by
          have := mul_lt_mul_of_pos_right hlt (show 0 < 8 * G by positivity)
          have hL : 1 / (8 * G) * R l * (8 * G) = R l := by field_simp
          linarith only [this, hL, mul_pos (show 0 < G by linarith only [hG1]) hs]
        have hl0_r : (l0 l : ℝ) ≤ (n l : ℝ) := by exact_mod_cast hl0_le
        linarith only [hn_ub, hl0_r, this]
      have h2' : 2 * n l + l0 l < l + 3 := by unfold R at h2; exact_mod_cast h2
      have hlb : G / 2 * Real.sqrt (β' l) ≤ (n l : ℝ) := ((lt_div_iff₀ hs).mp hr).le
      have h3 : G ^ 2 * β' l ≤ 4 * stepVar (n l) := by
        have hsv := (stepVar_bounds h1).1
        have hsq : G ^ 2 * β' l ≤ 4 * (n l : ℝ) ^ 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) hlb 2
          rw [mul_pow, Real.sq_sqrt (hβ' l).le] at hpow
          linarith only [hpow]
        linarith only [hsv, hsq]
      exact ⟨h1, h2', h3⟩)
    (by
      filter_upwards [hm_ratio.eventually (gt_mem_nhds (by linarith only [hF_pos] : F < 2 * F)),
        hn_ratio.eventually (gt_mem_nhds (by linarith only [hG1] : G < 2 * G)),
        hsqrt_top.eventually_ge_atTop 1,
        hsqrt_R.eventually (gt_mem_nhds (show 0 < 1 / (4 * F + 12 * G) by positivity))] with l hmr hnr hs hsr
      have hs_pos : 0 < Real.sqrt (β' l) := by linarith only [hs]
      have hm_ub : (m l : ℝ) ≤ 2 * F * Real.sqrt (β' l) := ((div_lt_iff₀ hs_pos).mp hmr).le
      have hn_ub : (n l : ℝ) ≤ 2 * G * Real.sqrt (β' l) := ((div_lt_iff₀ hs_pos).mp hnr).le
      have hl0_ub : (l0 l : ℝ) ≤ (n l : ℝ) := (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hκ_le1)
      have hlt := (div_lt_iff₀ (R_pos l)).mp hsr
      have htot : (m l : ℝ) + 1 + (2 * (n l : ℝ) + (l0 l : ℝ)) < R l := by
        have hmul := mul_lt_mul_of_pos_right hlt (show 0 < 4 * F + 12 * G by positivity)
        have hL : 1 / (4 * F + 12 * G) * R l * (4 * F + 12 * G) = R l := by field_simp
        have h1 : (m l : ℝ) + 1 + (2 * (n l : ℝ) + (l0 l : ℝ)) ≤
            (2 * F + 1 + 6 * G) * Real.sqrt (β' l) := by linarith only [hm_ub, hn_ub, hl0_ub, hs]
        have h2 : (2 * F + 1 + 6 * G) * Real.sqrt (β' l) ≤
            (4 * F + 12 * G) * Real.sqrt (β' l) :=
          mul_le_mul_of_nonneg_right (by linarith only [hF_pos, hG1]) hs_pos.le
        linarith only [h1, h2, hmul, hL]
      unfold R at htot; exact_mod_cast htot)
    (by
      filter_upwards [hn_top.eventually_ge_atTop 1] with l hn1
      have hnp : (0 : ℝ) < n l := by linarith only [hn1]
      have hrat : (l0 l : ℝ) / (n l : ℝ) ≤ κ :=
        (div_le_iff₀ hnp).mpr (Nat.floor_le (by positivity))
      have hnn : 0 ≤ (l0 l : ℝ) / (n l : ℝ) := div_nonneg (Nat.cast_nonneg _) hnp.le
      nlinarith only [hrat, hnn, hκ_bd])
    hF_pos hδ hδ8 hα0 hα1 hα_le hG1 (by positivity)
  -- Assemble all eventual conditions!
  have ⟨δF, hδF, hδF_δ, hδF_P⟩ : ∃ δF : ℝ, 0 < δF ∧ 4 * δF ≤ δ ∧ 12 * δF * pressure 0 ≤ ε / 4 := by
    let δF : ℝ := min (δ / 4) (ε / (64 * (pressure 0 + 1)))
    have hδF : 0 < δF := lt_min (by positivity) (by positivity)
    have hδF_δ : 4 * δF ≤ δ := by linarith only [min_le_left (δ / 4) (ε / (64 * (pressure 0 + 1)))]
    have hδF_P : 12 * δF * pressure 0 ≤ ε / 4 := by
      have h1 : δF ≤ ε / (64 * (pressure 0 + 1)) := min_le_right _ _
      have h2 : δF * (pressure 0 + 1) ≤ ε / 64 := by
        have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (pressure 0 + 1))).mp h1
        linarith only [h2']
      nlinarith only [h2, hδF, hP0_pos]
    exact ⟨δF, hδF, hδF_δ, hδF_P⟩
  let ηV : ℝ := Real.sqrt (12 * δ)
  have hsmall_c : 0 < min ((ηV / 32) ^ 2 * (ηV / (128 * Real.pi))) (1 / 2) := by
    have : 0 < ηV := Real.sqrt_pos.mpr (by positivity); positivity
  filter_upwards [hbox_ev, hq_ratio.eventually (gt_mem_nhds (by linarith only [hδF] : (1 : ℝ) < 1 + δF)),
    hq_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hm_ratio.eventually (gt_mem_nhds (by linarith only [hF_pos] : F < 3 / 2 * F)),
    hm_ratio.eventually (lt_mem_nhds (by linarith only [hF_pos] : F / 2 < F)),
    hn_ratio.eventually (gt_mem_nhds (by linarith only [hG1] : G < 6 / 5 * G)),
    hn_ratio.eventually (lt_mem_nhds (by linarith only [hG1] : G / 2 < G)),
    hl0_ratio.eventually (lt_mem_nhds (by linarith only [hGκ] : κ * G / 2 < κ * G)),
    hl0_top.eventually_ge_atTop 1,
    hn_top.eventually_ge_atTop (max 2 (300 / ηV)),
    hsqrt_top.eventually_ge_atTop (2 / F),
    hsqrt_R.eventually (gt_mem_nhds (show 0 < 1 / (8 * G) by positivity)),
    hh.eventually (gt_mem_nhds (show 0 < min (δ / (6 * Real.pi ^ 2 * (κ * G) ^ 2))
      (min ((ηV / 32) ^ 2 * (ηV / (128 * Real.pi))) (1 / 2) / (32 * Real.pi ^ 2 * G ^ 2)) by
      have : 0 < ηV := Real.sqrt_pos.mpr (by positivity); positivity))]
    with l hboxl hqr_hi hqr_lo hmr_hi hmr_lo hnr_hi hnr_lo hl0r_lo hl01 hnbig hsf hsr hhl
  intro p h2p hBlo _hBhi
  have hβl := hp l
  have hβ'l := hβ' l
  have hs := Real.sqrt_pos.mpr hβ'l
  have hR := R_pos l
  have hql_pos : 0 < q l := by
    have hpos_r : 0 < R l / (F * Real.sqrt (β' l)) := by positivity
    have hq0 : (0 : ℝ) < (q l : ℝ) / (R l / (F * Real.sqrt (β' l))) := by linarith only [hqr_lo]
    have : (0 : ℝ) < q l := by
      have := (lt_div_iff₀ hpos_r).mp hq0; linarith only [this]
    exact_mod_cast this
  have hml_pos : 1 ≤ m l := by
    have hm0 : (0 : ℝ) < (m l : ℝ) / Real.sqrt (β' l) := by linarith only [hmr_lo, hF_pos]
    have : (0 : ℝ) < m l := by
      have := (lt_div_iff₀ hs).mp hm0; linarith only [this]
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 0 < m l)
  have hnl_pos : 1 ≤ n l := by
    have := le_trans (le_max_left _ _) hnbig
    exact_mod_cast (by linarith only [this] : (1 : ℝ) ≤ n l)
  have hl0l_pos : 1 ≤ l0 l := by exact_mod_cast hl01
  have hl_div : q l * m l ≤ l + 3 := by
    dsimp [m]; rw [mul_comm]; exact Nat.div_mul_le_self (l + 3) (q l)
  have hu_div : l + 3 ≤ q l * (m l + 1) := by
    have h := Nat.lt_div_mul_add hql_pos (a := l + 3)
    dsimp [m]; linarith only [h]
  have hl0_le_n : l0 l ≤ n l := by
    have : (l0 l : ℝ) ≤ (n l : ℝ) := (Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hκ_le1)
    exact_mod_cast this
  have h3n_lt : 3 * n l < l + 3 := by
    have hub : (n l : ℝ) ≤ G * Real.sqrt (β' l) := Nat.floor_le (by positivity)
    have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hR).mp hsr) (show 0 < 8 * G by positivity)
    have hL : 1 / (8 * G) * R l * (8 * G) = R l := by field_simp
    have hlt : 3 * (n l : ℝ) < R l := by nlinarith only [hub, hmul, hL, hG1, hs]
    unfold R at hlt; exact_mod_cast hlt
  have hl0R : l0 l < l + 3 := by omega
  have hw_box : (m l : ℝ) + 1 ≤ 2 * F * Real.sqrt (β' l) := by
    have h1 : (m l : ℝ) ≤ 3 / 2 * F * Real.sqrt (β' l) := ((div_lt_iff₀ hs).mp hmr_hi).le
    have h2 : (1 : ℝ) ≤ F / 2 * Real.sqrt (β' l) := by
      have := (div_le_iff₀ hF_pos).mp hsf; linarith only [this]
    linarith only [h1, h2]
  have hshift_f : (3 * (n l : ℝ) + 2 * (l0 l : ℝ)) / (m l : ℝ) ≤ δ := by
    have h1 : (l0 l : ℝ) ≤ (n l : ℝ) := by exact_mod_cast hl0_le_n
    have h2 : (n l : ℝ) ≤ 6 / 5 * G * Real.sqrt (β' l) := ((div_lt_iff₀ hs).mp hnr_hi).le
    have h3 : F / 2 * Real.sqrt (β' l) ≤ (m l : ℝ) := ((lt_div_iff₀ hs).mp hmr_lo).le
    have h4 : 3 * (n l : ℝ) + 2 * (l0 l : ℝ) ≤ 6 * G * Real.sqrt (β' l) := by linarith only [h1, h2]
    have h5 : (3 * (n l : ℝ) + 2 * (l0 l : ℝ)) / (m l : ℝ) ≤ 12 * G / F := by
      rw [div_le_div_iff₀ (by exact_mod_cast hml_pos) hF_pos]
      nlinarith only [h3, h4, hF_pos, hG1, hs]
    exact h5.trans hF_shift
  have hV_pos : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos hR 3
  let αT : ℝ := α * (1 - δ)
  have hαT_nn : 0 ≤ αT := mul_nonneg hα0 (by linarith only [hδ16])
  have hαT_le1 : αT ≤ 1 := by dsimp [αT]; nlinarith only [hα0, hα1, hδ, hδ16]
  have hαT_lo : 1 - 5 * δ ≤ αT := by nlinarith only [hα_lo, hδ, hδ16]
  let c : ℝ := 1 + 3 * αT * FerroSpinGap.gap l * (l0 l : ℝ) ^ 2
  have hgap_pos : 0 ≤ FerroSpinGap.gap l := le_trans (by positivity) (gap_bounds l).1
  have hc_ge1 : 1 ≤ c := by dsimp [c]; linarith only [show 0 ≤ 3 * αT * FerroSpinGap.gap l * (l0 l : ℝ) ^ 2 by positivity]
  have hc_le : c ≤ 1 + δ := by
    have hl0_ub : (l0 l : ℝ) ≤ κ * G * Real.sqrt (β' l) := by
      have h1' : (l0 l : ℝ) ≤ κ * (n l : ℝ) := Nat.floor_le (by positivity)
      have h2' : (n l : ℝ) ≤ G * Real.sqrt (β' l) := Nat.floor_le (by positivity)
      have h3' := mul_le_mul_of_nonneg_left h2' hκ.le
      linarith only [h1', h3']
    have hl0_sq : (l0 l : ℝ) ^ 2 ≤ (κ * G) ^ 2 * β l := by
      have h1 : (l0 l : ℝ) ^ 2 ≤ (κ * G) ^ 2 * β' l := by
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hl0_ub 2
        rwa [mul_pow, Real.sq_sqrt hβ'l.le] at hpow
      exact h1.trans (mul_le_mul_of_nonneg_left (div_le_self hβl.le (by linarith only [hδ])) (sq_nonneg _))
    have hgb := (gap_bounds l).2
    have hhh : β l / R l ^ 2 ≤ δ / (6 * Real.pi ^ 2 * (κ * G) ^ 2) := (le_trans (le_of_lt hhl) (min_le_left _ _))
    have hprod : 3 * αT * FerroSpinGap.gap l * (l0 l : ℝ) ^ 2 ≤ δ := by
      calc 3 * αT * FerroSpinGap.gap l * (l0 l : ℝ) ^ 2
          ≤ 3 * 1 * (2 * Real.pi ^ 2 / R l ^ 2) * ((κ * G) ^ 2 * β l) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith only [hαT_le1] : 3 * αT ≤ 3 * 1) hgb hgap_pos (by norm_num))
              (sq_nonneg (l0 l : ℝ))
            exact this.trans (mul_le_mul_of_nonneg_left hl0_sq (by positivity))
        _ = 6 * Real.pi ^ 2 * (κ * G) ^ 2 * (β l / R l ^ 2) := by ring
        _ ≤ 6 * Real.pi ^ 2 * (κ * G) ^ 2 * (δ / (6 * Real.pi ^ 2 * (κ * G) ^ 2)) :=
            mul_le_mul_of_nonneg_left hhh (by positivity)
        _ = δ := by
            have hne : 6 * Real.pi ^ 2 * (κ * G) ^ 2 ≠ 0 :=
              (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
                (sq_pos_of_pos (by linarith only [hGκ] : 0 < κ * G))).ne'
            exact mul_div_cancel₀ δ hne
    dsimp [c]; linarith only [hprod]
  -- Error term `3 * αT * β l * p / (stepVar (n l) * l0^3) ≤ δ * Bval l (β l) p`.
  have herr_p : 3 * αT * β l * (p : ℝ) / (stepVar (n l) * (l0 l : ℝ) ^ 3) ≤ δ * Bval l (β l) p := by
    have hrat := bval_ratio_bound hβl hε h2p hBlo
    have hβ'_lo : β l / 2 ≤ β' l := by
      dsimp [β']; exact div_le_div_of_nonneg_left hβl.le (by linarith only [hδ]) (by linarith only [hδ16])
    have hs_lo : Real.sqrt (β l) / 2 ≤ Real.sqrt (β' l) := by
      have : Real.sqrt (β l / 4) ≤ Real.sqrt (β' l) :=
        Real.sqrt_le_sqrt (by linarith only [hβ'_lo, hβl])
      rwa [Real.sqrt_div hβl.le, show Real.sqrt 4 = 2 by norm_num] at this
    have hsv_lo : G ^ 2 * β l / 8 ≤ stepVar (n l) := by
      have h1 : G / 2 * Real.sqrt (β' l) ≤ (n l : ℝ) := ((lt_div_iff₀ hs).mp hnr_lo).le
      have h2 : G ^ 2 * β' l ≤ 4 * (n l : ℝ) ^ 2 := by
        have hpow := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, Real.sq_sqrt hβ'l.le] at hpow; linarith only [hpow]
      linarith only [(stepVar_bounds hnl_pos).1, h2, mul_le_mul_of_nonneg_left hβ'_lo (sq_nonneg G)]
    have hl0_lo : κ * G / 4 * Real.sqrt (β l) ≤ (l0 l : ℝ) := by
      have h1 : κ * G / 2 * Real.sqrt (β' l) ≤ (l0 l : ℝ) := ((lt_div_iff₀ hs).mp hl0r_lo).le
      nlinarith only [h1, hs_lo, show 0 < κ * G by linarith only [hGκ]]
    have hl03 : (κ * G / 4) ^ 3 * (β l) ^ ((3 : ℝ) / 2) ≤ (l0 l : ℝ) ^ 3 := by
      have hnn : 0 ≤ κ * G / 4 * Real.sqrt (β l) :=
        mul_nonneg (div_nonneg (by linarith only [hGκ]) (by norm_num)) (Real.sqrt_nonneg _)
      have hpow := pow_le_pow_left₀ hnn hl0_lo 3
      rw [mul_pow] at hpow
      have hsq3 : (Real.sqrt (β l)) ^ 3 = (β l) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hβl.le]; norm_num
      rwa [hsq3] at hpow
    have hden_lo : G ^ 5 * κ ^ 3 / 512 * (β l) ^ ((5 : ℝ) / 2) ≤ stepVar (n l) * (l0 l : ℝ) ^ 3 := by
      have hmul := mul_le_mul hsv_lo hl03
        (mul_nonneg (pow_nonneg (div_nonneg (by linarith only [hGκ] : 0 ≤ κ * G) (by norm_num)) 3)
          (Real.rpow_nonneg hβl.le _))
        (le_trans (by positivity : 0 ≤ G ^ 2 * β l / 8) hsv_lo)
      have hpow : β l * (β l) ^ ((3 : ℝ) / 2) = (β l) ^ ((5 : ℝ) / 2) := by
        conv_rhs => rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num]
        rw [Real.rpow_add hβl, Real.rpow_one]
      have he : G ^ 2 * β l / 8 * ((κ * G / 4) ^ 3 * (β l) ^ ((3 : ℝ) / 2)) =
          G ^ 5 * κ ^ 3 / 512 * (β l * (β l) ^ ((3 : ℝ) / 2)) := by ring
      rw [he, hpow] at hmul; exact hmul
    have hB_lb : (1 / 2 : ℝ) * β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ) ≤ Bval l (β l) p := by
      have hpV : (p : ℝ) / (V (torus l) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hV_pos (by norm_num : (0 : ℝ) < 2)]
        have : 2 * (p : ℝ) ≤ V (torus l) := by exact_mod_cast h2p
        linarith only [this]
      unfold Bval
      calc (1 / 2 : ℝ) * β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ)
          = β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ) * (1 / 2) := by ring
        _ ≤ β l * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (gap_bounds l).1 hβl.le) (Nat.cast_nonneg p))
              (by linarith only [hpV]) (by norm_num) (by positivity)
    have hcoeff : 3 * αT * β l * (p : ℝ) / (stepVar (n l) * (l0 l : ℝ) ^ 3) ≤
        (6144 / (ε * G ^ 5 * κ ^ 3)) * ((1 / 2 : ℝ) * β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ)) := by
      have hden_pos : 0 < G ^ 5 * κ ^ 3 / 512 * (β l) ^ ((5 : ℝ) / 2) := by
        have := Real.rpow_pos_of_pos hβl ((5 : ℝ) / 2); positivity
      calc 3 * αT * β l * (p : ℝ) / (stepVar (n l) * (l0 l : ℝ) ^ 3)
          ≤ 3 * 1 * β l * (p : ℝ) / (G ^ 5 * κ ^ 3 / 512 * (β l) ^ ((5 : ℝ) / 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hαT_le1]) hβl.le) (Nat.cast_nonneg p))
              hden_pos hden_lo
        _ = (3072 / (Real.pi ^ 2 * G ^ 5 * κ ^ 3)) * (R l ^ 2 / (β l) ^ ((5 : ℝ) / 2)) *
              ((1 / 2 : ℝ) * β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ)) := by
            have := Real.pi_pos; have := Real.rpow_pos_of_pos hβl ((5 : ℝ) / 2); field_simp; ring
        _ ≤ (3072 / (Real.pi ^ 2 * G ^ 5 * κ ^ 3)) * (2 * Real.pi ^ 2 / ε) *
              ((1 / 2 : ℝ) * β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrat (by positivity)) (by positivity)
        _ = (6144 / (ε * G ^ 5 * κ ^ 3)) * ((1 / 2 : ℝ) * β l * (Real.pi ^ 2 / R l ^ 2) * (p : ℝ)) := by
            have := Real.pi_pos; field_simp; ring
    exact hcoeff.trans (mul_le_mul hG_err hB_lb (by positivity) hδ.le)
  -- Define shifted kernels and apply `kerSpTrace_add_const` + `kerSpTrace_jensen`.
  let Ks : (Fin 3 → ZMod (l + 3)) → X (torus l) → X (torus l) → ℝ := fun τ x y =>
    β' l * symBoardKernel (torus l) x y -
      α * β' l * vGridKernel (l0 := l0 l) (n := n l) hql_pos hl_div hu_div τ x y
  let Kavg : X (torus l) → X (torus l) → ℝ := fun x y =>
    ∑ τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ * Ks τ x y
  have hsum_w : ∑ _τ : (Fin 3 → ZMod (l + 3)), (V (torus l) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin 3 → ZMod (l + 3)) : ℝ) = V (torus l) := by
      simp [V, torus]
    rw [hcard, mul_inv_cancel₀ hV_pos.ne']
  have hn_big_l : 300 ≤ (n l : ℝ) * ηV := by
    have h1 : 300 / ηV ≤ (n l : ℝ) := le_trans (le_max_right _ _) hnbig
    have hη_pos : 0 < ηV := Real.sqrt_pos.mpr (by positivity)
    rwa [div_le_iff₀ hη_pos] at h1
  have hsmall_l : 8 * Real.pi ^ 2 * ((n l : ℝ) / R l) ^ 2 ≤
      min ((ηV / 32) ^ 2 * (ηV / (128 * Real.pi))) (1 / 2) := by
    have hn_ub : (n l : ℝ) ≤ 2 * G * Real.sqrt (β' l) := by
      have := ((div_lt_iff₀ hs).mp hnr_hi).le; linarith only [this, mul_pos (show 0 < G by linarith only [hG1]) hs]
    have hsq : ((n l : ℝ) / R l) ^ 2 ≤ 4 * G ^ 2 * (β l / R l ^ 2) := by
      have h1 : (n l : ℝ) ^ 2 ≤ 4 * G ^ 2 * β' l := by
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_ub 2
        rw [mul_pow, Real.sq_sqrt hβ'l.le, show (2 * G) ^ 2 = 4 * G ^ 2 by ring] at hpow
        exact hpow
      have h2 : (n l : ℝ) ^ 2 ≤ 4 * G ^ 2 * β l :=
        h1.trans (mul_le_mul_of_nonneg_left (div_le_self hβl.le (by linarith only [hδ]))
          (mul_nonneg (by norm_num) (sq_nonneg G)))
      rw [div_pow, show 4 * G ^ 2 * (β l / R l ^ 2) = 4 * G ^ 2 * β l / R l ^ 2 by ring]
      exact div_le_div_of_nonneg_right h2 (sq_nonneg (R l))
    have hhh : β l / R l ^ 2 ≤ min ((ηV / 32) ^ 2 * (ηV / (128 * Real.pi))) (1 / 2) / (32 * Real.pi ^ 2 * G ^ 2) :=
      le_trans (le_of_lt hhl) (min_le_right _ _)
    have hpiG_nn : 0 ≤ 32 * Real.pi ^ 2 * G ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) (sq_nonneg G)
    calc 8 * Real.pi ^ 2 * ((n l : ℝ) / R l) ^ 2
        ≤ 8 * Real.pi ^ 2 * (4 * G ^ 2 * (β l / R l ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) (sq_nonneg Real.pi))
      _ = 32 * Real.pi ^ 2 * G ^ 2 * (β l / R l ^ 2) := by ring
      _ ≤ 32 * Real.pi ^ 2 * G ^ 2 * (min ((ηV / 32) ^ 2 * (ηV / (128 * Real.pi))) (1 / 2) / (32 * Real.pi ^ 2 * G ^ 2)) :=
          mul_le_mul_of_nonneg_left hhh hpiG_nn
      _ = min ((ηV / 32) ^ 2 * (ηV / (128 * Real.pi))) (1 / 2) :=
          mul_div_cancel₀ _ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
            (sq_pos_of_pos (by linarith only [hG1] : 0 < G))).ne'
  have hadd_c : kerSpTrace (torus l) (fun x y => β l * symBoardKernel (torus l) x y) p ≤
      Real.exp (-((1 - ε) * Bval l (β l) p)) * kerSpTrace (torus l) Kavg p :=
    upper_add_c hδ (by linarith only [hδ8]) hδ16 hδ_ε
      (fun r hnn hle => by
        have hrat : (l0 l : ℝ) / (n l : ℝ) ≤ κ :=
          (div_le_iff₀ (by exact_mod_cast hnl_pos)).mpr (Nat.floor_le (by positivity))
        nlinarith only [hle, hrat, hnn, hκ_bd])
      hα0 hα_le rfl hαT_nn hαT_lo hβl rfl rfl hc_ge1 hc_le
      hql_pos hml_pos hnl_pos hl0l_pos hl_div hu_div hl0_le_n h3n_lt hl0R h2p
      hshift_f herr_p hn_big_l hsmall_l hsum_w Ks (fun _ _ _ => rfl) Kavg (fun _ _ => rfl)
  have ⟨hrp1, hrp2⟩ := rpow_delta_factor hδ hδ16
  exact upper_finish_at_l hβl hβ'l hδ (by linarith only [hδ8]) hδ16 hδF hδF_δ hε hP0_pos hδ_P
    (by
      have h1 : (1 + 20 * δ) ≤ 9 / 4 := by linarith only [hδ16]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * δF)) hP0_pos.le
      nlinarith only [h2, hδF_P, hε, hδF, hP0_pos])
    hF_pos hcN_pos hα0 (Q_pos hp l) (by unfold Q; rw [V_eq_R_pow]) rfl hql_pos hml_pos hnl_pos
    hl_div hu_div h2p hV_pos hw_box ((div_le_iff₀ (by positivity)).mp hqr_hi.le)
    hF_N hG_bose hF_cost hrp1 hrp2 hsum_w Ks (fun _ _ _ => rfl) Kavg (fun _ _ => rfl) hadd_c hboxl rfl

end WindowUpper

end FerroHelix
