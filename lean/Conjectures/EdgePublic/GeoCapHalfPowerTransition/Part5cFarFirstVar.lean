import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aStressOps
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aLinErr
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5bStressLocal
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5bStressAvg

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Far-Field First Variation Bound -/

private lemma gamma_le_half_and_lt_aexp_far {d : ℕ} {s p γ : ℝ}
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2)) :
    γ ≤ 1 / 2 ∧ γ < 1 ∧ γ < 2 * p - ((d : ℝ) - s) := by
  by_cases ha : 2 * p - ((d : ℝ) - s) ≤ 1
  · have h1 := hγ_hi.1 ha
    exact ⟨by linarith, by linarith, by linarith⟩
  · push Not at ha
    have h2 := hγ_hi.2 ha
    exact ⟨h2, by linarith, by linarith⟩

/-! ## Section 3: Far-Field First Variation and `(§S10)` Master `first_var_bound` -/

/-- Smooth dyadic-shell gradient kernel `H_r μ w = (-s) * (w μ * rieszShellK (s + 2) r w)`. -/
private noncomputable def farGradShellK {d : ℕ} (s r : ℝ) (μ : Fin (d + 1)) (w : Amb d) : ℝ :=
  (-s) * (w μ * rieszShellK (s + 2) r w)

private lemma farGradShellK_contDiff_and_bounds {d : ℕ} {s : ℝ} (hs_pos : 0 < s) (m : ℕ) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ {r : ℝ}, 0 < r → ∀ (μ : Fin (d + 1)),
        ContDiff ℝ ∞ (farGradShellK (d := d) s r μ) ∧
        (∀ w : Amb d, ‖w‖ ≤ r / 2 ∨ 2 * r ≤ ‖w‖ → farGradShellK (d := d) s r μ w = 0) ∧
        ∀ l ≤ m, ∀ w : Amb d,
          ‖iteratedFDeriv ℝ l (farGradShellK (d := d) s r μ) w‖ ≤
            C_H * r ^ (-s - 1) * r ^ (-(l : ℝ)) := by
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) (s + 2) m
  let C_H : ℝ := s * ((2 + (m : ℝ)) * C_rsh) + 1
  refine ⟨C_H, by positivity, fun {r} hr μ => ?_⟩
  let Lμ : Amb d →L[ℝ] ℝ := EuclideanSpace.proj μ
  have hLμ_norm : ‖Lμ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w μ| ≤ 1 * ‖w‖; rw [one_mul]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w μ
  have hcd : ContDiff ℝ ∞ (farGradShellK (d := d) s r μ) :=
    contDiff_const.mul (Lμ.contDiff.mul (rieszShellK_contDiff hr))
  have hsupp : ∀ w : Amb d, ‖w‖ ≤ r / 2 ∨ 2 * r ≤ ‖w‖ → farGradShellK (d := d) s r μ w = 0 := fun w hw => by
    simp [farGradShellK, rieszShellK_supp hr hw]
  refine ⟨hcd, hsupp, fun l hl w => ?_⟩
  by_cases hw : 2 * r < ‖w‖
  · have hopen : IsOpen {u : Amb d | 2 * r < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hev : farGradShellK (d := d) s r μ =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun u hu => hsupp u (Or.inr hu.le)
    rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simp; positivity
    | succ l' => rw [iteratedFDeriv_const_zero_of_pos (Nat.succ_pos l'), norm_zero]; positivity
  · push Not at hw
    have hsmul : iteratedFDeriv ℝ l (farGradShellK (d := d) s r μ) w =
        (-s) • iteratedFDeriv ℝ l (fun u : Amb d => Lμ u * rieszShellK (s + 2) r u) w :=
      iteratedFDeriv_const_smul_apply' (i := l) (a := -s) (x := w)
        ((Lμ.contDiff.mul (rieszShellK_contDiff hr)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
    have hleib := norm_iteratedFDeriv_mul_le (Lμ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
      ((rieszShellK_contDiff (d := d) (s := s + 2) hr).of_le (WithTop.coe_le_coe.mpr le_top)) w (n := l) (by exact_mod_cast le_rfl)
    have hLμ_ge2 : ∀ i : ℕ, 2 ≤ i → ‖iteratedFDeriv ℝ i Lμ w‖ = 0 := fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have h0 : iteratedFDeriv ℝ (j + 2) Lμ w = 0 := by
        rw [show j + 2 = (j + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          show fderiv ℝ Lμ = fun _ => Lμ from funext fun _ => Lμ.fderiv,
          iteratedFDeriv_const_zero_of_pos (by omega)]
        exact LinearIsometryEquiv.map_zero _
      rw [h0, norm_zero]
    have hterm_sum : ∑ i ∈ Finset.range (l + 1),
        (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i Lμ w‖ * ‖iteratedFDeriv ℝ (l - i) (rieszShellK (s + 2) r) w‖ ≤
        (2 + (m : ℝ)) * C_rsh * r ^ (-s - 1) * r ^ (-(l : ℝ)) := by
      cases l with
      | zero =>
        rw [Finset.sum_range_one]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero,
          Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
        have hLw : |Lμ w| ≤ 2 * r := (by simpa [Lμ, Real.norm_eq_abs] using PiLp.norm_apply_le w μ : |Lμ w| ≤ ‖w‖).trans hw
        have hr0 := hrsh hr 0 (Nat.zero_le _) w
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hr0
        have hpow : r * r ^ (-(s + 2)) = r ^ (-s - 1) := by
          calc r * r ^ (-(s + 2)) = r ^ (1 : ℝ) * r ^ (-(s + 2)) := by rw [Real.rpow_one]
            _ = r ^ (1 + -(s + 2)) := (Real.rpow_add hr _ _).symm
            _ = r ^ (-s - 1) := by congr 1; ring
        calc |Lμ w| * |rieszShellK (s + 2) r w|
            ≤ (2 * r) * (C_rsh * r ^ (-(s + 2))) := mul_le_mul hLw hr0 (abs_nonneg _) (by positivity)
          _ = 2 * C_rsh * (r * r ^ (-(s + 2))) := by ring
          _ = 2 * C_rsh * r ^ (-s - 1) := by rw [hpow]
          _ ≤ (2 + (m : ℝ)) * C_rsh * r ^ (-s - 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith only [hC_rsh])) (by positivity)
      | succ l' =>
        have hsplit : ∀ f : ℕ → ℝ, (∀ i ≥ 2, f i = 0) →
            ∑ i ∈ Finset.range (l' + 2), f i = f 0 + f 1 := fun f hf => by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have h0 : ∑ k ∈ Finset.range l', f (k + 1 + 1) = 0 :=
            Finset.sum_eq_zero fun k _ => hf (k + 1 + 1) (by omega)
          rw [h0, zero_add]; ring
        rw [hsplit _ (fun i hi => by rw [hLμ_ge2 i hi, mul_zero, zero_mul])]
        have h0_term : ((l' + 1).choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 Lμ w‖ *
            ‖iteratedFDeriv ℝ (l' + 1 - 0) (rieszShellK (s + 2) r) w‖ ≤
            2 * C_rsh * r ^ (-s - 1) * r ^ (-((l' + 1 : ℕ) : ℝ)) := by
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          have hLw : |Lμ w| ≤ 2 * r := (by simpa [Lμ, Real.norm_eq_abs] using PiLp.norm_apply_le w μ : |Lμ w| ≤ ‖w‖).trans hw
          have hr1 := hrsh hr (l' + 1) (by omega) w
          have hpow : r * r ^ (-(s + 2)) = r ^ (-s - 1) := by
            calc r * r ^ (-(s + 2)) = r ^ (1 : ℝ) * r ^ (-(s + 2)) := by rw [Real.rpow_one]
              _ = r ^ (1 + -(s + 2)) := (Real.rpow_add hr _ _).symm
              _ = r ^ (-s - 1) := by congr 1; ring
          calc |Lμ w| * ‖iteratedFDeriv ℝ (l' + 1) (rieszShellK (s + 2) r) w‖
              ≤ (2 * r) * (C_rsh * r ^ (-(s + 2)) * r ^ (-((l' + 1 : ℕ) : ℝ))) :=
                mul_le_mul hLw hr1 (norm_nonneg _) (by positivity)
            _ = 2 * C_rsh * (r * r ^ (-(s + 2))) * r ^ (-((l' + 1 : ℕ) : ℝ)) := by ring
            _ = 2 * C_rsh * r ^ (-s - 1) * r ^ (-((l' + 1 : ℕ) : ℝ)) := by rw [hpow]
        have h1_term : ((l' + 1).choose 1 : ℝ) * ‖iteratedFDeriv ℝ 1 Lμ w‖ *
            ‖iteratedFDeriv ℝ (l' + 1 - 1) (rieszShellK (s + 2) r) w‖ ≤
            (m : ℝ) * C_rsh * r ^ (-s - 1) * r ^ (-((l' + 1 : ℕ) : ℝ)) := by
          simp only [Nat.choose_one_right, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          have hr2 := hrsh hr l' (by omega) w
          have hl'_le : ((l' + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hl
          have hpow : r ^ (-(s + 2)) * r ^ (-(l' : ℝ)) = r ^ (-s - 1) * r ^ (-((l' + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; push_cast; ring
          calc ((l' + 1 : ℕ) : ℝ) * ‖Lμ‖ * ‖iteratedFDeriv ℝ l' (rieszShellK (s + 2) r) w‖
              ≤ (m : ℝ) * 1 * (C_rsh * r ^ (-(s + 2)) * r ^ (-(l' : ℝ))) :=
                mul_le_mul (mul_le_mul hl'_le hLμ_norm (norm_nonneg _) (Nat.cast_nonneg m)) hr2
                  (norm_nonneg _) (by positivity)
            _ = (m : ℝ) * C_rsh * (r ^ (-(s + 2)) * r ^ (-(l' : ℝ))) := by ring
            _ = (m : ℝ) * C_rsh * r ^ (-s - 1) * r ^ (-((l' + 1 : ℕ) : ℝ)) := by rw [hpow]; ring
        linarith
    calc s * ‖iteratedFDeriv ℝ l (fun u : Amb d => Lμ u * rieszShellK (s + 2) r u) w‖
        ≤ s * ((2 + (m : ℝ)) * C_rsh * r ^ (-s - 1) * r ^ (-(l : ℝ))) :=
          mul_le_mul_of_nonneg_left (hleib.trans hterm_sum) hs_pos.le
      _ = (s * ((2 + (m : ℝ)) * C_rsh)) * r ^ (-s - 1) * r ^ (-(l : ℝ)) := by ring
      _ ≤ C_H * r ^ (-s - 1) * r ^ (-(l : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_H]; linarith) (by positivity)) (by positivity)

/-- Single dyadic-shell far gradient potential derivative bound for `2 * T ≤ r ≤ 16 * R`. -/
private lemma far_single_shell_pot_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hC_sc : 0 < C_sc) :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T r : ℝ} (_ : 1 ≤ T) (_ : 2 * T ≤ r) (_ : r ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (μ : Fin (d + 1)),
        let g_r : Amb d → ℝ := fun a => nuEval d N x (fun b => farGradShellK s r μ (a - b))
        ContDiff ℝ (m_ord : ℕ) g_r ∧
        ∀ j ≤ m_ord, ∀ a : Amb d, ‖a - x₀‖ ≤ 2 * T →
          ‖iteratedFDeriv ℝ j g_r a‖ ≤ C_g * r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp_pos : 0 < p := by linarith
  obtain ⟨C_H, hC_H, hH⟩ := farGradShellK_contDiff_and_bounds (d := d) hs_pos (2 * m_ord)
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m_ord
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  let C_small : ℝ := C_sc * C_H * (3 : ℝ) ^ (m_ord : ℝ) * (3 : ℝ) ^ ((d : ℝ) - p)
  let C_big : ℝ := (C_pk * (2 : ℝ) ^ d) * C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
    (C_H * (2 ^ m_ord : ℝ))) * (2 : ℝ) ^ ((d : ℝ) - p) * max 1 ((16 : ℝ) ^ (p - (d : ℝ)))
  let C_g : ℝ := max C_small C_big
  refine ⟨C_g, by positivity, fun {N x} hcfg {x₀} hx₀ {T r} hT1 h2Tr hr16R μ => ?_⟩
  intro g_r
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
  have hr_pos : 0 < r := by linarith
  obtain ⟨hH_cd_inf, hH_supp, hH_bd⟩ := hH hr_pos μ
  have hK_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (farGradShellK (d := d) s r μ) :=
    hH_cd_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  let f_sum : Amb d → ℝ := fun a => ∑ i : Fin N, farGradShellK s r μ (a - R • (x i : Amb d))
  let f_int : Amb d → ℝ := fun a => ∫ y : S d, farGradShellK s r μ (a - R • (y : Amb d)) ∂(sigma d)
  have hf_eq : g_r = fun a => f_sum a - (N : ℝ) * f_int a := rfl
  have hf_sum_cd : ContDiff ℝ (m_ord : ℕ) f_sum :=
    ContDiff.sum fun i _ => (hK_cd.of_le (by exact_mod_cast (show m_ord ≤ 2 * m_ord by omega))).comp
      (contDiff_id.sub contDiff_const)
  have hshift_deriv : ∀ j ≤ m_ord, ∀ a b : Amb d,
      iteratedFDeriv ℝ j (fun a' => farGradShellK s r μ (a' - b)) a =
        iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b) := fun j _ a b => by
    have h1 : (fun a' => farGradShellK s r μ (a' - b)) = fun a' => farGradShellK s r μ (a' + (-b)) := by
      ext a'; simp [sub_eq_add_neg]
    rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-b) a (f := farGradShellK s r μ), ← sub_eq_add_neg]
  have hf_int_info := contDiffOn_integral_finiteMeasure (μ := sigma d) (s := Set.univ) isOpen_univ
    (m := m_ord) (f := fun a (y : S d) => farGradShellK s r μ (a - R • (y : Amb d)))
    (M := fun j => C_H * r ^ (-s - 1) * r ^ (-(j : ℝ)))
    (fun y => ((hK_cd.of_le (by exact_mod_cast (show m_ord ≤ 2 * m_ord by omega))).comp
      (contDiff_id.sub contDiff_const)).contDiffOn)
    (fun a _ j hj => by
      have heq : (fun y : S d => iteratedFDeriv ℝ j (fun a' => farGradShellK s r μ (a' - R • (y : Amb d))) a) =
          fun y : S d => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - R • (y : Amb d)) :=
        funext fun y => hshift_deriv j hj a (R • (y : Amb d))
      rw [heq]
      exact ((hK_cd.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ 2 * m_ord by omega))).comp
        (continuous_const.sub (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
    (fun y a _ j hj => by rw [hshift_deriv j hj a (R • (y : Amb d))]; exact hH_bd j (by omega) _)
  have hf_int_cd : ContDiff ℝ (m_ord : ℕ) f_int := contDiffOn_univ.mp hf_int_info.1
  have hf_cd : ContDiff ℝ (m_ord : ℕ) g_r := by
    rw [hf_eq]; exact hf_sum_cd.sub (contDiff_const.mul hf_int_cd)
  refine ⟨hf_cd, fun j hj a ha2T => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hsum_d : iteratedFDeriv ℝ j f_sum a v =
      ∑ i : Fin N, iteratedFDeriv ℝ j (farGradShellK s r μ) (a - R • (x i : Amb d)) v := by
    have hs := iteratedFDeriv_sum (u := Finset.univ)
      (f := fun i a' => farGradShellK s r μ (a' - R • (x i : Amb d))) (i := j)
      (fun i _ => (hK_cd.of_le (by exact_mod_cast (show j ≤ 2 * m_ord by omega))).comp (contDiff_id.sub contDiff_const))
    change iteratedFDeriv ℝ j (fun a' => ∑ i : Fin N, farGradShellK s r μ (a' - R • (x i : Amb d))) a v = _
    rw [hs, Finset.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hshift_deriv j hj a (R • (x i : Amb d))]
  have hint_d : iteratedFDeriv ℝ j f_int a v =
      ∫ y : S d, iteratedFDeriv ℝ j (farGradShellK s r μ) (a - R • (y : Amb d)) v ∂(sigma d) := by
    have hd_i := iteratedFDeriv_integral_finiteMeasure_apply (μ := sigma d) (s := Set.univ) isOpen_univ
      (m := m_ord) (f := fun a' (y : S d) => farGradShellK s r μ (a' - R • (y : Amb d)))
      (M := fun i => C_H * r ^ (-s - 1) * r ^ (-(i : ℝ)))
      (fun y => ((hK_cd.of_le (by exact_mod_cast (show m_ord ≤ 2 * m_ord by omega))).comp
        (contDiff_id.sub contDiff_const)).contDiffOn)
      (fun a' _ i hi => by
        have heq : (fun y : S d => iteratedFDeriv ℝ i (fun a'' => farGradShellK s r μ (a'' - R • (y : Amb d))) a') =
            fun y : S d => iteratedFDeriv ℝ i (farGradShellK s r μ) (a' - R • (y : Amb d)) :=
          funext fun y => hshift_deriv i hi a' (R • (y : Amb d))
        rw [heq]
        exact ((hK_cd.continuous_iteratedFDeriv (by exact_mod_cast (show i ≤ 2 * m_ord by omega))).comp
          (continuous_const.sub (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
      (fun y a' _ i hi => by rw [hshift_deriv i hi a' (R • (y : Amb d))]; exact hH_bd i (by omega) _)
      (Set.mem_univ a) hj v
    dsimp only [f_int] at hd_i ⊢
    rw [hd_i]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only; rw [hshift_deriv j hj a (R • (y : Amb d))])
  have hf_d : iteratedFDeriv ℝ j g_r a v =
      nuEval d N x (fun b => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b) v) := by
    have hsub := congr_fun (iteratedFDeriv_sub (hf_sum_cd.of_le (by exact_mod_cast hj))
      (((contDiff_const (c := (N : ℝ))).mul hf_int_cd).of_le (by exact_mod_cast hj))) a
    have hsmul := iteratedFDeriv_const_smul_apply' (i := j) (a := (N : ℝ)) (x := a)
      (hf_int_cd.contDiffAt.of_le (by exact_mod_cast hj))
    have h1 : iteratedFDeriv ℝ j g_r a = iteratedFDeriv ℝ j f_sum a - (N : ℝ) • iteratedFDeriv ℝ j f_int a := by
      rw [hf_eq]; change iteratedFDeriv ℝ j (f_sum - fun a' => (N : ℝ) * f_int a') a = _
      rw [hsub, Pi.sub_apply]; exact congr_arg (iteratedFDeriv ℝ j f_sum a - ·) hsmul
    rw [h1, sub_apply, smul_apply, smul_eq_mul, hsum_d, hint_d]; rfl
  rw [Real.norm_eq_abs, hf_d]
  let P : ℝ := ∏ k : Fin j, ‖v k‖
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun k _ => norm_nonneg _
  let evalV : (ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun T => T v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } P (fun T => by rw [mul_comm]; exact T.le_opNorm v)
  have hevalV_norm : ‖evalV‖ ≤ P :=
    ContinuousLinearMap.opNorm_le_bound _ hP_nn fun T => by
      change |T v| ≤ P * ‖T‖; rw [mul_comm, ← Real.norm_eq_abs]; exact T.le_opNorm v
  let G : Amb d → ℝ := fun b => evalV (iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b))
  have hKj_cd : ContDiff ℝ (m_ord : ℕ) (iteratedFDeriv ℝ j (farGradShellK (d := d) s r μ)) :=
    hK_cd.iteratedFDeriv_right (by norm_cast; omega)
  have hG_cd : ContDiff ℝ (m_ord : ℕ) G := evalV.contDiff.comp (hKj_cd.comp (contDiff_const.sub contDiff_id))
  have hG_bd : ∀ l ≤ m_ord, ∀ b : Amb d,
      ‖iteratedFDeriv ℝ l G b‖ ≤ (P * C_H * r ^ (-s - 1 - (j : ℝ))) * r ^ (-(l : ℝ)) := by
    intro l hl b
    have hclm := evalV.norm_iteratedFDeriv_comp_left
      ((hKj_cd.comp ((contDiff_const (c := a)).sub contDiff_id)).contDiffAt (x := b))
      (n := l) (by exact_mod_cast hl)
    change ‖iteratedFDeriv ℝ l (evalV ∘ fun b' => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b')) b‖ ≤ _
    refine hclm.trans ?_
    have hsub_eq : ‖iteratedFDeriv ℝ l (fun b' => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b')) b‖ =
        ‖iteratedFDeriv ℝ (l + j) (farGradShellK s r μ) (a - b)‖ := by
      have hcomp_sub : iteratedFDeriv ℝ l (fun b' => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b')) b =
          (-1 : ℝ) ^ l • iteratedFDeriv ℝ l (iteratedFDeriv ℝ j (farGradShellK s r μ)) (a - b) := by
        have h1 : (fun b' => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b')) =
            fun b' => (fun w => iteratedFDeriv ℝ j (farGradShellK s r μ) (a + w)) ((-1 : ℝ) • b') := by
          ext b'; simp [sub_eq_add_neg]
        rw [h1]
        have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := l) (-1 : ℝ)
          ((hKj_cd.comp ((contDiff_const (c := a)).add contDiff_id)).of_le (by exact_mod_cast hl))) b
        have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) l a ((-1 : ℝ) • b)
          (f := iteratedFDeriv ℝ j (farGradShellK s r μ))
        simpa [sub_eq_add_neg] using hc.trans (congr_arg ((-1 : ℝ) ^ l • ·) hadd)
      have hnest : ∀ (k₁ k₂ : ℕ) (g : Amb d → ℝ) (w : Amb d),
          ‖iteratedFDeriv ℝ k₁ (iteratedFDeriv ℝ k₂ g) w‖ = ‖iteratedFDeriv ℝ (k₁ + k₂) g w‖ := by
        intro k₁
        induction k₁ with
        | zero => intro k₂ g w; rw [norm_iteratedFDeriv_zero, zero_add]
        | succ k₁ ih =>
          intro k₂ g w
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
            fderiv_iteratedFDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (k₂ + 1),
            show k₁ + (k₂ + 1) = k₁ + 1 + k₂ by omega]
      rw [hcomp_sub, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, hnest]
    change ‖evalV‖ * ‖iteratedFDeriv ℝ l (fun b' => iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b')) b‖ ≤ _
    rw [hsub_eq]
    have hpow : r ^ (-s - 1) * r ^ (-((l + j : ℕ) : ℝ)) = r ^ (-s - 1 - (j : ℝ)) * r ^ (-(l : ℝ)) := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
    calc ‖evalV‖ * ‖iteratedFDeriv ℝ (l + j) (farGradShellK s r μ) (a - b)‖
        ≤ P * (C_H * r ^ (-s - 1) * r ^ (-((l + j : ℕ) : ℝ))) :=
          mul_le_mul hevalV_norm (hH_bd (l + j) (by omega) _) (norm_nonneg _) hP_nn
      _ = P * C_H * (r ^ (-s - 1) * r ^ (-((l + j : ℕ) : ℝ))) := by ring
      _ = (P * C_H * r ^ (-s - 1 - (j : ℝ))) * r ^ (-(l : ℝ)) := by rw [hpow]; ring
  have hG_supp : ∀ b : Amb d, 2 * r < ‖a - b‖ → G b = 0 := by
    intro b hb
    have hopen : IsOpen {w : Amb d | 2 * r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : Filter.EventuallyEq (𝓝 (a - b)) (farGradShellK s r μ) (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hb) fun w hw => hH_supp w (Or.inr hw.le)
    have h0 : iteratedFDeriv ℝ j (farGradShellK s r μ) (a - b) = 0 := by
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => ext _; simp
      | succ j' => exact iteratedFDeriv_const_zero_of_pos (Nat.succ_pos j') (0 : ℝ) (a - b)
    simp [G, h0]
  by_cases hrR : r ≤ R
  · have hG_supp3 : ∀ b : Amb d, 3 * r < ‖b - x₀‖ → G b = 0 := fun b hb => by
      apply hG_supp b
      have htri := norm_add_le (b - a) (a - x₀)
      rw [sub_add_sub_cancel, norm_sub_rev b a] at htri; linarith
    have hG_bd3 : ∀ l ≤ m_ord, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ l G b‖ ≤ (P * C_H * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))) * (3 * r) ^ (-(l : ℝ)) := by
      intro l hl b
      have h1 := hG_bd l hl b
      have h3 : r ^ (-(l : ℝ)) = (3 : ℝ) ^ (l : ℝ) * (3 * r) ^ (-(l : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero, one_mul]
      have h3l : (3 : ℝ) ^ (l : ℝ) ≤ (3 : ℝ) ^ (m_ord : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hl)
      rw [h3] at h1
      exact h1.trans (by
        calc P * C_H * r ^ (-s - 1 - (j : ℝ)) * ((3 : ℝ) ^ (l : ℝ) * (3 * r) ^ (-(l : ℝ)))
            = (P * C_H * (3 : ℝ) ^ (l : ℝ) * r ^ (-s - 1 - (j : ℝ))) * (3 * r) ^ (-(l : ℝ)) := by ring
          _ ≤ (P * C_H * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))) * (3 * r) ^ (-(l : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h3l (by positivity)) (by positivity)) (by positivity))
    have hc := hcfg.hcount x₀ (3 * r) (P * C_H * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))) G
      hx₀ (by linarith) (by linarith) (by positivity) hG_cd hG_supp3 hG_bd3
    refine hc.trans ?_
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    have hexp : r ^ (-s - 1 - (j : ℝ)) * r ^ ((d : ℝ) - p) = r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    calc C_sc * (P * C_H * (3 : ℝ) ^ (m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))) *
          ((3 : ℝ) ^ ((d : ℝ) - p) * r ^ ((d : ℝ) - p))
        = C_small * r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) * P := by rw [← hexp]; dsimp only [C_small]; ring
      _ ≤ C_g * r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hP_nn
  · push Not at hrR
    obtain ⟨A_net, ζ, _, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
      hpou Set.univ R 1 hR_pos one_pos (by norm_num)
    have hdecomp : nuEval d N x G = ∑ c ∈ A_net, nuEval d N x (fun b => ζ c b * G b) := by
      have hpt : ∀ y : S d, G (R • (y : Amb d)) = ∑ c ∈ A_net, ζ c (R • (y : Amb d)) * G (R • (y : Amb d)) := fun y => by
        rw [← Finset.sum_mul, hζ_sum y (Set.mem_univ y), one_mul]
      have hint_c : ∀ c ∈ A_net, Integrable (fun y : S d => ζ c (R • (y : Amb d)) * G (R • (y : Amb d))) (sigma d) :=
        fun c _ => (((hζ_cd c).of_le (by simp) |>.mul hG_cd).continuous.comp
          (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hs1 : (∑ i : Fin N, G (R • (x i : Amb d))) =
          ∑ c ∈ A_net, ∑ i : Fin N, ζ c (R • (x i : Amb d)) * G (R • (x i : Amb d)) := by
        rw [Finset.sum_congr rfl fun i _ => hpt (x i), Finset.sum_comm]
      have hi1 : ∫ y : S d, G (R • (y : Amb d)) ∂(sigma d) =
          ∑ c ∈ A_net, ∫ y : S d, ζ c (R • (y : Amb d)) * G (R • (y : Amb d)) ∂(sigma d) := by
        rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ hint_c]
      change (∑ i : Fin N, G (R • (x i : Amb d))) - (N : ℝ) * ∫ y : S d, G (R • (y : Amb d)) ∂(sigma d) =
        ∑ c ∈ A_net, ((∑ i : Fin N, ζ c (R • (x i : Amb d)) * G (R • (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, ζ c (R • (y : Amb d)) * G (R • (y : Amb d)) ∂(sigma d))
      rw [hs1, hi1, Finset.sum_sub_distrib, Finset.mul_sum]
    have hcard_net : (A_net.card : ℝ) ≤ C_pk * (2 : ℝ) ^ d := by
      have h0 := hpk (northPole d) 1 2 A_net one_pos (by norm_num) (by norm_num)
        (fun c _ => norm_sub_le_two_on_sphere c (northPole d)) hA_sep
      simpa using h0
    have heach : ∀ c ∈ A_net, |nuEval d N x (fun b => ζ c b * G b)| ≤
        C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) * (P * C_H * (2 ^ m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ)))) *
          (2 * R) ^ ((d : ℝ) - p) := by
      intro c hc
      have hRc_norm : ‖R • (c : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp c.2, mul_one]
      have hζ_bd2 : ∀ l ≤ m_ord, ∀ b : Amb d,
          ‖iteratedFDeriv ℝ l (ζ c) b‖ ≤ (C_pou * (2 ^ m_ord : ℝ)) * (2 * R) ^ (-(l : ℝ)) := fun l hl b => by
        have h1 := hζ_bd c hc l hl b; rw [one_mul] at h1
        have h2 : R ^ (-(l : ℝ)) = (2 : ℝ) ^ (l : ℝ) * (2 * R) ^ (-(l : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hR_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
        have h2l : (2 : ℝ) ^ (l : ℝ) ≤ (2 ^ m_ord : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hl
        rw [h2] at h1
        exact h1.trans (by
          calc C_pou * ((2 : ℝ) ^ (l : ℝ) * (2 * R) ^ (-(l : ℝ)))
              = (C_pou * (2 : ℝ) ^ (l : ℝ)) * (2 * R) ^ (-(l : ℝ)) := by ring
            _ ≤ (C_pou * (2 ^ m_ord : ℝ)) * (2 * R) ^ (-(l : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2l (by linarith)) (by positivity))
      have hG_bd2 : ∀ l ≤ m_ord, ∀ b : Amb d,
          ‖iteratedFDeriv ℝ l G b‖ ≤ (P * C_H * (2 ^ m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))) * (2 * R) ^ (-(l : ℝ)) := fun l hl b => by
        have h1 := hG_bd l hl b
        have hr_le : r ^ (-(l : ℝ)) ≤ R ^ (-(l : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hR_pos hrR.le (by simp)
        have h2 : R ^ (-(l : ℝ)) = (2 : ℝ) ^ (l : ℝ) * (2 * R) ^ (-(l : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hR_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
        have h2l : (2 : ℝ) ^ (l : ℝ) ≤ (2 ^ m_ord : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hl
        calc ‖iteratedFDeriv ℝ l G b‖
            ≤ (P * C_H * r ^ (-s - 1 - (j : ℝ))) * R ^ (-(l : ℝ)) :=
              h1.trans (mul_le_mul_of_nonneg_left hr_le (by positivity))
          _ = (P * C_H * (2 : ℝ) ^ (l : ℝ) * r ^ (-s - 1 - (j : ℝ))) * (2 * R) ^ (-(l : ℝ)) := by rw [h2]; ring
          _ ≤ (P * C_H * (2 ^ m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))) * (2 * R) ^ (-(l : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2l (by positivity)) (by positivity)) (by positivity)
      exact hcfg.hcount (R • (c : Amb d)) (2 * R)
        ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) * (P * C_H * (2 ^ m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ))))
        (fun b => ζ c b * G b) hRc_norm (by linarith) (by linarith) (by positivity)
        (((hζ_cd c).of_le (by exact_mod_cast le_top)).mul hG_cd)
        (fun b hb => by
          have h1 : 2 * (1 * R) < ‖b - R • (c : Amb d)‖ := by linarith
          rw [hζ_supp c b h1, zero_mul])
        (fun l hl b => norm_iteratedFDeriv_mul_rescaled (by positivity) (by positivity) (by positivity)
          ((hζ_cd c).of_le (by exact_mod_cast le_top)) hG_cd hζ_bd2 hG_bd2 hl b)
    have hR_vs_r : R ^ ((d : ℝ) - p) ≤ max 1 ((16 : ℝ) ^ (p - (d : ℝ))) * r ^ ((d : ℝ) - p) := by
      by_cases hdp : 0 ≤ (d : ℝ) - p
      · calc R ^ ((d : ℝ) - p) ≤ r ^ ((d : ℝ) - p) := Real.rpow_le_rpow hR_pos.le hrR.le hdp
          _ = 1 * r ^ ((d : ℝ) - p) := (one_mul _).symm
          _ ≤ max 1 ((16 : ℝ) ^ (p - (d : ℝ))) * r ^ ((d : ℝ) - p) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at hdp
        have h1 : R ^ ((d : ℝ) - p) ≤ (r / 16) ^ ((d : ℝ) - p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hdp.le
        rw [Real.div_rpow hr_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), show -((d : ℝ) - p) = p - (d : ℝ) by ring, mul_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hexp : r ^ (-s - 1 - (j : ℝ)) * r ^ ((d : ℝ) - p) = r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    change |nuEval d N x G| ≤ _
    rw [hdecomp]
    calc |∑ c ∈ A_net, nuEval d N x (fun b => ζ c b * G b)|
        ≤ ∑ c ∈ A_net, |nuEval d N x (fun b => ζ c b * G b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (A_net.card : ℝ) * (C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
            (P * C_H * (2 ^ m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ)))) * (2 * R) ^ ((d : ℝ) - p)) :=
          (Finset.sum_le_sum heach).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (C_pk * (2 : ℝ) ^ d) * (C_sc * ((2 ^ m_ord : ℝ) * (C_pou * (2 ^ m_ord : ℝ)) *
            (P * C_H * (2 ^ m_ord : ℝ) * r ^ (-s - 1 - (j : ℝ)))) *
            ((2 : ℝ) ^ ((d : ℝ) - p) * (max 1 ((16 : ℝ) ^ (p - (d : ℝ))) * r ^ ((d : ℝ) - p)))) := by
          rw [Real.mul_rpow (by norm_num) hR_pos.le]
          exact mul_le_mul hcard_net
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_vs_r (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = C_big * (r ^ (-s - 1 - (j : ℝ)) * r ^ ((d : ℝ) - p)) * P := by dsimp only [C_big]; ring
      _ = C_big * r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) * P := by rw [hexp]
      _ ≤ C_g * r ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hP_nn

/-- Symmetrization and iteration helper for `nuDouble` of a continuous split kernel `K_far a b = K_half a b + K_half b a`. -/
private lemma far_nuDouble_eq_twice_iter {d N : ℕ} (x : Fin N → S d)
    (K_far K_half : Amb d → Amb d → ℝ)
    (hKfar_split : ∀ a b : Amb d, K_far a b = K_half a b + K_half b a)
    (hKh_diag : ∀ a : Amb d, K_half a a = 0)
    (hKh_cont : Continuous (fun p : S d × S d =>
      K_half ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d)))) :
    nuDouble d N x K_far = 2 * nuEval d N x (fun a => nuEval d N x (K_half a)) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hKh_int : Integrable (fun p : S d × S d => K_half (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) ((sigma d).prod (sigma d)) :=
    hKh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKh_symm_int : Integrable (fun p : S d × S d => K_half (R • (p.2 : Amb d)) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
    (hKh_cont.comp continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKh_s1 : ∀ a : S d, Integrable (fun b : S d => K_half (R • (a : Amb d)) (R • (b : Amb d))) (sigma d) := fun a =>
    (hKh_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKh_s2 : ∀ b : S d, Integrable (fun a : S d => K_half (R • (a : Amb d)) (R • (b : Amb d))) (sigma d) := fun b =>
    (hKh_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnu_twice : nuDouble d N x K_far = 2 * nuDouble d N x K_half := by
    have hs1 : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_far (R • (x i : Amb d)) (R • (x j : Amb d))) =
        2 * ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_half (R • (x i : Amb d)) (R • (x j : Amb d)) := by
      have hsp_ite : ∀ i j : Fin N,
          (if i = j then (0 : ℝ) else K_far (R • (x i : Amb d)) (R • (x j : Amb d))) =
          (if i = j then (0 : ℝ) else K_half (R • (x i : Amb d)) (R • (x j : Amb d))) +
          (if i = j then (0 : ℝ) else K_half (R • (x j : Amb d)) (R • (x i : Amb d))) := fun i j => by
        by_cases hij : i = j
        · simp only [hij, ite_true, add_zero]
        · simp only [hij, ite_false]; exact hKfar_split _ _
      simp_rw [hsp_ite, Finset.sum_add_distrib]
      have hsw : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_half (R • (x j : Amb d)) (R • (x i : Amb d))) =
          ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_half (R • (x i : Amb d)) (R • (x j : Amb d)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [eq_comm]
      rw [hsw]; ring
    have hs2 : (∑ i : Fin N, ∫ y : S d, K_far (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) =
        (∑ i : Fin N, ∫ y : S d, K_half (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)) +
        ∑ i : Fin N, ∫ y : S d, K_half (R • (y : Amb d)) (R • (x i : Amb d)) ∂(sigma d) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp_rw [hKfar_split]; exact integral_add (hKh_s1 (x i)) (hKh_s2 (x i))
    have hs3 : (∑ j : Fin N, ∫ y : S d, K_far (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) =
        (∑ j : Fin N, ∫ y : S d, K_half (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) +
        ∑ j : Fin N, ∫ y : S d, K_half (R • (x j : Amb d)) (R • (y : Amb d)) ∂(sigma d) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        simp_rw [hKfar_split]; exact integral_add (hKh_s2 (x j)) (hKh_s1 (x j))
    have hs4 : (∫ y₁ : S d, ∫ y₂ : S d, K_far (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) =
        2 * ∫ y₁ : S d, ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d) := by
      have hin : ∀ y₁ : S d, (∫ y₂ : S d, K_far (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d)) =
          (∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d)) +
          ∫ y₂ : S d, K_half (R • (y₂ : Amb d)) (R • (y₁ : Amb d)) ∂(sigma d) := fun y₁ => by
        simp_rw [hKfar_split]; exact integral_add (hKh_s1 y₁) (hKh_s2 y₁)
      simp_rw [hin]
      have hi1 : Integrable (fun y₁ : S d => ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d)) (sigma d) :=
        hKh_int.integral_prod_left
      have hi2 : Integrable (fun y₁ : S d => ∫ y₂ : S d, K_half (R • (y₂ : Amb d)) (R • (y₁ : Amb d)) ∂(sigma d)) (sigma d) :=
        hKh_symm_int.integral_prod_left
      have hsw2 := MeasureTheory.integral_integral_swap
        (f := fun y₁ y₂ : S d => K_half (R • (y₂ : Amb d)) (R • (y₁ : Amb d))) hKh_symm_int
      rw [integral_add hi1 hi2, hsw2]; ring
    change ((∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_far (R • (x i : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K_far (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
        (N : ℝ) * ∑ j : Fin N, ∫ y : S d, K_far (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, K_far (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      2 * ((∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_half (R • (x i : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K_half (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
        (N : ℝ) * ∑ j : Fin N, ∫ y : S d, K_half (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d))
    rw [hs1, hs2, hs3, hs4]; ring
  have hnu_iter : nuDouble d N x K_half = nuEval d N x (fun a => nuEval d N x (K_half a)) := by
    have hdiag : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_half (R • (x i : Amb d)) (R • (x j : Amb d))) =
        ∑ i : Fin N, ∑ j : Fin N, K_half (R • (x i : Amb d)) (R • (x j : Amb d)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases hij : i = j
        · subst hij; simp only [ite_true, hKh_diag]
        · simp only [hij, ite_false]
    have hsum_sub : (∑ i : Fin N, ((∑ j : Fin N, K_half (R • (x i : Amb d)) (R • (x j : Amb d))) -
          (N : ℝ) * ∫ y : S d, K_half (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d))) =
        (∑ i : Fin N, ∑ j : Fin N, K_half (R • (x i : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K_half (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hint_sub : (∫ y₁ : S d, ((∑ j : Fin N, K_half (R • (y₁ : Amb d)) (R • (x j : Amb d))) -
          (N : ℝ) * ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d)) ∂(sigma d)) =
        (∑ j : Fin N, ∫ y₁ : S d, K_half (R • (y₁ : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) -
        (N : ℝ) * ∫ y₁ : S d, ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d) := by
      rw [integral_sub (integrable_finsetSum _ fun j _ => hKh_s2 (x j)) (hKh_int.integral_prod_left.const_mul _),
        integral_finsetSum _ (fun j _ => hKh_s2 (x j)), integral_const_mul]
    change ((∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_half (R • (x i : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K_half (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
        (N : ℝ) * ∑ j : Fin N, ∫ y : S d, K_half (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      (∑ i : Fin N, ((∑ j : Fin N, K_half (R • (x i : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∫ y : S d, K_half (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d))) -
      (N : ℝ) * ∫ y₁ : S d, ((∑ j : Fin N, K_half (R • (y₁ : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∫ y₂ : S d, K_half (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d)) ∂(sigma d)
    rw [hdiag, hsum_sub, hint_sub]; ring
  rw [hnu_twice, hnu_iter]

/-- Far-field first-variation bound: pairs at distance `≥ T` contribute `≤ C_far * B * T ^ (d - γ)`. -/
lemma far_first_var_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hC_sc : 0 < C_sc) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T) (_ : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (_ : 0 ≤ B)
        {v : Amb d → Amb d}
        (_ : ContDiff ℝ (m_ord : ℕ) v)
        (_ : ∀ y : Amb d, T < ‖y - x₀‖ → v y = 0)
        (_ : ∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j v y‖ ≤ B * T ^ (1 - (j : ℝ))),
        |nuDouble d N x (fun a b =>
          (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ)| ≤
          C_far * B * T ^ ((d : ℝ) - γ) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨_, _, hγ_lta⟩ := gamma_le_half_and_lt_aexp_far (d := d) (s := s) (p := p) hγ_pos hγ_hi
  obtain ⟨C_g, hC_g, hg_bd⟩ := far_single_shell_pot_bound hd hs_gt hsd hp_lo m_ord (c_sep := c_sep) (C_cov := C_cov) hC_sc
  obtain ⟨_, _, hH⟩ := farGradShellK_contDiff_and_bounds (d := d) hs_pos 0
  let C_far : ℝ := 2 * ((d + 1 : ℕ) : ℝ) * C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g)) + 1
  refine ⟨C_far, by positivity, fun {N x} hcfg {x₀} hx₀ {T B} hT1 hT3R hB {v} hv_cd hv_supp hv_bd => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hT_pos : 0 < T := by linarith
  let K_far : Amb d → Amb d → ℝ := fun a b =>
    (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ
  -- If `2 * R ≤ T`, `stressChi (‖a - b‖ / T) = 1` on `S_R^d × S_R^d`, so `nuDouble = 0`!
  by_cases h2RT : 2 * R ≤ T
  · have hzero : ∀ y₁ y₂ : S d, K_far (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) = 0 := fun y₁ y₂ => by
      have hdist : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * R := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le_two_on_sphere y₁ y₂) hR_pos.le).trans_eq (mul_comm _ _)
      have hchi : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / T) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one hT_pos).mpr (hdist.trans h2RT))
      dsimp only [K_far]; rw [hchi, sub_self, zero_mul, zero_mul, zero_mul]
    have hnu0 : nuDouble d N x K_far = 0 := by
      change ((∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K_far (R • (x i : Amb d)) (R • (x j : Amb d))) -
        (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K_far (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) -
        (N : ℝ) * ∑ j : Fin N, ∫ y : S d, K_far (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, K_far (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)) = 0
      simp_rw [hzero]; simp
    rw [hnu0, abs_zero]; positivity
  push Not at h2RT
  -- Choose `K_top : ℕ` with `4 * R ≤ 2 ^ K_top * T` and `2 ^ K_top * T ≤ 8 * R`
  let q_nat : ℕ := Nat.ceil (4 * R / T)
  let K_top : ℕ := Nat.clog 2 q_nat
  have hq_ge : 2 ≤ q_nat := by
    have h2 : (2 : ℝ) ≤ 4 * R / T := by rw [le_div_iff₀ hT_pos]; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hK_lo : 4 * R ≤ (2 : ℝ) ^ K_top * T := by
    have h1 : (q_nat : ℝ) ≤ (2 : ℝ) ^ K_top := by exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) q_nat
    have h2 : 4 * R / T ≤ (q_nat : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hT_pos).mp (h2.trans h1)
  have hK_hi : (2 : ℝ) ^ K_top * T ≤ 8 * R := by
    have hK_pos : 0 < K_top := by
      by_contra h0; push Not at h0
      have hK0 : K_top = 0 := Nat.eq_zero_of_le_zero h0
      have h1 : q_nat ≤ 2 ^ 0 := hK0 ▸ Nat.le_pow_clog (by omega : 1 < 2) q_nat
      omega
    have hlt : 2 ^ (K_top - 1) < q_nat := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega)
    have hlt_r : (2 : ℝ) ^ (K_top - 1) < 4 * R / T := by
      by_contra hge; push Not at hge
      have hq_le : q_nat ≤ 2 ^ (K_top - 1) := Nat.ceil_le.mpr (by exact_mod_cast hge)
      omega
    have h1 : (2 : ℝ) ^ (K_top - 1) * T ≤ 4 * R := ((lt_div_iff₀ hT_pos).mp hlt_r).le
    have h2 : (2 : ℝ) ^ K_top = 2 * (2 : ℝ) ^ (K_top - 1) := by
      conv_lhs => rw [show K_top = (K_top - 1) + 1 by omega, pow_succ']
    rw [h2]; linarith
  -- Define smooth telescoped far gradient `G_far μ a = ∑ k < K_top, nuEval (farGradShellK (2^(k+1) * T) μ (a - ·))`
  let r_k : ℕ → ℝ := fun k => (2 : ℝ) ^ (k + 1) * T
  let g_k : Fin (d + 1) → ℕ → Amb d → ℝ := fun μ k a => nuEval d N x (fun b => farGradShellK s (r_k k) μ (a - b))
  let G_far : Fin (d + 1) → Amb d → ℝ := fun μ a => ∑ k ∈ Finset.range K_top, g_k μ k a
  have hrk_bounds : ∀ k ∈ Finset.range K_top, 2 * T ≤ r_k k ∧ r_k k ≤ 16 * R := fun k hk => by
    have hk_lt : k < K_top := Finset.mem_range.mp hk
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K_top := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [r_k]
    exact ⟨by nlinarith, by nlinarith⟩
  -- Telescoping identity on `S_R^d × S_R^d`
  have htele_pt : ∀ a b : Amb d, ‖a - b‖ ≤ 4 * R →
      (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a, a - b⟫_ℝ =
      ∑ μ : Fin (d + 1), v a μ * ∑ k ∈ Finset.range K_top, farGradShellK s (r_k k) μ (a - b) := fun a b hab => by
    have hchi_top : stressChi (‖a - b‖ / T / (2 : ℝ) ^ K_top) = 1 := by
      rw [div_div, mul_comm T]
      exact stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (hab.trans hK_lo))
    have h1 : 1 - stressChi (‖a - b‖ / T) = ∑ k ∈ Finset.range K_top, shellBump (‖a - b‖ / r_k k) := by
      have ht := shellBump_telescoping (‖a - b‖ / T) K_top
      rw [hchi_top] at ht
      have hsub : 1 - stressChi (‖a - b‖ / T) = ∑ k ∈ Finset.range K_top, shellBump (‖a - b‖ / T / (2 : ℝ) ^ (k + 1)) := by
        linarith
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; dsimp only [r_k]; rw [div_div, mul_comm T]
    have hinn : ⟪v a, a - b⟫_ℝ = ∑ μ : Fin (d + 1), v a μ * (a - b) μ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [h1, hinn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [farGradShellK, rieszShellK]
    rw [show -(s + 2) = -s - 2 by ring]; ring
  -- Express `nuDouble d N x K_far = 2 * ∑ μ, nuEval d N x (fun a => v a μ * G_far μ a)`
  have hnu_eq : nuDouble d N x K_far = 2 * ∑ μ : Fin (d + 1), nuEval d N x (fun a => v a μ * G_far μ a) := by
    let K_half : Amb d → Amb d → ℝ := fun a b =>
      (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a, a - b⟫_ℝ
    have hKfar_split : ∀ a b : Amb d, K_far a b = K_half a b + K_half b a := fun a b => by
      dsimp only [K_far, K_half]
      rw [norm_sub_rev b a, show ⟪v b, b - a⟫_ℝ = -⟪v b, a - b⟫_ℝ by rw [← inner_neg_right, neg_sub],
        inner_sub_left]; ring
    have hKh_diag : ∀ a : Amb d, K_half a a = 0 := fun a => by
      dsimp only [K_half]
      rw [sub_self, norm_zero, zero_div, stressChi_one_of_Icc le_rfl zero_le_one, sub_self, zero_mul, zero_mul, zero_mul]
    have hKh_cont : Continuous (fun p : S d × S d => K_half (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) := by
      have heq : (fun p : S d × S d => K_half (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) =
          fun p : S d × S d => ∑ μ : Fin (d + 1), v (R • (p.1 : Amb d)) μ *
            ∑ k ∈ Finset.range K_top, farGradShellK s (r_k k) μ (R • (p.1 : Amb d) - R • (p.2 : Amb d)) := funext fun p => by
        apply htele_pt
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le_two_on_sphere p.1 p.2) hR_pos.le).trans (by linarith)
      rw [heq]
      refine continuous_finsetSum _ fun μ _ => ?_
      refine ((EuclideanSpace.proj μ).continuous.comp (hv_cd.continuous.comp (continuous_subtype_val.const_smul R |>.comp continuous_fst))).mul ?_
      refine continuous_finsetSum _ fun k hk => ?_
      have hrk_pos : 0 < r_k k := by linarith [(hrk_bounds k hk).1]
      exact (hH hrk_pos μ).1.continuous.comp ((continuous_subtype_val.const_smul R |>.comp continuous_fst).sub
        (continuous_subtype_val.const_smul R |>.comp continuous_snd))
    have hnu_twice_iter : nuDouble d N x K_far = 2 * nuEval d N x (fun a => nuEval d N x (K_half a)) :=
      far_nuDouble_eq_twice_iter x K_far K_half hKfar_split hKh_diag hKh_cont
    have hinner_eq : ∀ y : S d, nuEval d N x (K_half (R • (y : Amb d))) =
        ∑ μ : Fin (d + 1), v (R • (y : Amb d)) μ * G_far μ (R • (y : Amb d)) := fun y => by
      have hpt : ∀ w : S d, K_half (R • (y : Amb d)) (R • (w : Amb d)) =
          ∑ μ : Fin (d + 1), v (R • (y : Amb d)) μ *
            ∑ k ∈ Finset.range K_top, farGradShellK s (r_k k) μ (R • (y : Amb d) - R • (w : Amb d)) := fun w => by
        apply htele_pt
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le_two_on_sphere y w) hR_pos.le).trans (by linarith)
      have hint_μk : ∀ μ : Fin (d + 1), ∀ k ∈ Finset.range K_top,
          Integrable (fun w : S d => farGradShellK s (r_k k) μ (R • (y : Amb d) - R • (w : Amb d))) (sigma d) := fun μ k hk =>
        ((hH (by linarith [(hrk_bounds k hk).1]) μ).1.continuous.comp
          (continuous_const.sub (continuous_subtype_val.const_smul R))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      unfold nuEval; dsimp only [G_far, g_k]
      have hs : (∑ j : Fin N, K_half (R • (y : Amb d)) (R • (x j : Amb d))) =
          ∑ μ : Fin (d + 1), v (R • (y : Amb d)) μ *
            ∑ k ∈ Finset.range K_top, ∑ j : Fin N, farGradShellK s (r_k k) μ (R • (y : Amb d) - R • (x j : Amb d)) := by
        simp_rw [hpt]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      have hi : (∫ w : S d, K_half (R • (y : Amb d)) (R • (w : Amb d)) ∂(sigma d)) =
          ∑ μ : Fin (d + 1), v (R • (y : Amb d)) μ *
            ∑ k ∈ Finset.range K_top, ∫ w : S d, farGradShellK s (r_k k) μ (R • (y : Amb d) - R • (w : Amb d)) ∂(sigma d) := by
        rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ (fun μ _ =>
            (integrable_finsetSum _ fun k hk => hint_μk μ k hk).const_mul _)]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [integral_const_mul, integral_finsetSum _ (fun k hk => hint_μk μ k hk)]
      rw [hs, hi, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rfl
    have houter_eq : nuEval d N x (fun a => nuEval d N x (K_half a)) =
        ∑ μ : Fin (d + 1), nuEval d N x (fun a => v a μ * G_far μ a) := by
      have hint_μ : ∀ μ : Fin (d + 1), Integrable (fun y : S d => v (R • (y : Amb d)) μ * G_far μ (R • (y : Amb d))) (sigma d) := fun μ => by
        have hG_cont : Continuous (G_far μ) := continuous_finsetSum _ fun k hk =>
          (hg_bd hcfg hx₀ hT1 (hrk_bounds k hk).1 (hrk_bounds k hk).2 μ).1.continuous
        exact (((EuclideanSpace.proj μ).continuous.comp hv_cd.continuous).mul hG_cont |>.comp
          (continuous_subtype_val.const_smul R)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ((∑ i : Fin N, nuEval d N x (K_half (R • (x i : Amb d)))) -
        (N : ℝ) * ∫ y : S d, nuEval d N x (K_half (R • (y : Amb d))) ∂(sigma d)) =
        ∑ μ : Fin (d + 1), ((∑ i : Fin N, v (R • (x i : Amb d)) μ * G_far μ (R • (x i : Amb d))) -
        (N : ℝ) * ∫ y : S d, v (R • (y : Amb d)) μ * G_far μ (R • (y : Amb d)) ∂(sigma d))
      simp_rw [hinner_eq]
      rw [Finset.sum_comm, integral_finsetSum _ (fun μ _ => hint_μ μ), Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hnu_twice_iter, houter_eq]
  -- Bound each coordinate `μ` by applying `hcfg.hcount` to `a ↦ v a μ * G_far μ a`
  have hcoord_bd : ∀ μ : Fin (d + 1),
      |nuEval d N x (fun a => v a μ * G_far μ a)| ≤
        C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g)) * B * T ^ ((d : ℝ) - γ) := by
    intro μ
    have hG_cd : ContDiff ℝ (m_ord : ℕ) (G_far μ) :=
      ContDiff.sum fun k hk => (hg_bd hcfg hx₀ hT1 (hrk_bounds k hk).1 (hrk_bounds k hk).2 μ).1
    have hG_bd_ball : ∀ j ≤ m_ord, ∀ a : Amb d, ‖a - x₀‖ ≤ 2 * T →
        ‖iteratedFDeriv ℝ j (G_far μ) a‖ ≤ (2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * T ^ (-(j : ℝ)) := by
      intro j hj a ha
      have hsum_d := congr_fun (iteratedFDeriv_sum (u := Finset.range K_top)
        (f := fun k => g_k μ k) (i := j)
        (fun k hk => ((hg_bd hcfg hx₀ hT1 (hrk_bounds k hk).1 (hrk_bounds k hk).2 μ).1).of_le (by exact_mod_cast hj))) a
      change ‖iteratedFDeriv ℝ j (fun a' => ∑ k ∈ Finset.range K_top, g_k μ k a') a‖ ≤ _
      rw [hsum_d, Finset.sum_apply]
      have hexp_le : (d : ℝ) - s - p - 1 - (j : ℝ) ≤ -1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hgeom : ∑ k ∈ Finset.range K_top, (r_k k) ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) ≤
          2 * T ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := by
        have heach_k : ∀ k ∈ Finset.range K_top,
            (r_k k) ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) ≤ ((1 / 2 : ℝ) ^ k) * T ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := fun k _ => by
          dsimp only [r_k]
          rw [Real.mul_rpow (by positivity) hT_pos.le]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : ((2 : ℝ) ^ (k + 1)) ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) ≤ ((2 : ℝ) ^ (k + 1)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hexp_le
          refine h1.trans ?_
          rw [Real.rpow_neg_one, ← inv_pow, pow_succ, one_div]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
        calc ∑ k ∈ Finset.range K_top, (r_k k) ^ ((d : ℝ) - s - p - 1 - (j : ℝ))
            ≤ ∑ k ∈ Finset.range K_top, ((1 / 2 : ℝ) ^ k) * T ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := Finset.sum_le_sum heach_k
          _ = (∑ k ∈ Finset.range K_top, (1 / 2 : ℝ) ^ k) * T ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * T ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hdiv : ((1 / 2 : ℝ) ^ K_top - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K_top := by ring
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ K_top := by positivity
              rw [hdiv]; linarith
      have hpow : T ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) = T ^ ((d : ℝ) - s - p - 1) * T ^ (-(j : ℝ)) := by
        rw [← Real.rpow_add hT_pos, sub_eq_add_neg]
      calc ‖∑ k ∈ Finset.range K_top, iteratedFDeriv ℝ j (g_k μ k) a‖
          ≤ ∑ k ∈ Finset.range K_top, ‖iteratedFDeriv ℝ j (g_k μ k) a‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K_top, C_g * (r_k k) ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) :=
            Finset.sum_le_sum fun k hk => (hg_bd hcfg hx₀ hT1 (hrk_bounds k hk).1 (hrk_bounds k hk).2 μ).2 j hj a ha
        _ = C_g * ∑ k ∈ Finset.range K_top, (r_k k) ^ ((d : ℝ) - s - p - 1 - (j : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_g * (2 * T ^ ((d : ℝ) - s - p - 1 - (j : ℝ))) := mul_le_mul_of_nonneg_left hgeom hC_g.le
        _ = (2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * T ^ (-(j : ℝ)) := by rw [hpow]; ring
    let Lμ : Amb d →L[ℝ] ℝ := EuclideanSpace.proj μ
    have hLμ_norm : ‖Lμ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      change |w μ| ≤ 1 * ‖w‖; rw [one_mul]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w μ
    have hvμ_cd : ContDiff ℝ (m_ord : ℕ) (fun a => v a μ) :=
      (Lμ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hv_cd
    have hvμ_bd : ∀ j ≤ m_ord, ∀ a : Amb d, ‖iteratedFDeriv ℝ j (fun a' => v a' μ) a‖ ≤ (B * T) * T ^ (-(j : ℝ)) := fun j hj a => by
      have h1 := Lμ.norm_iteratedFDeriv_comp_left (hv_cd.contDiffAt (x := a)) (n := j) (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (Lμ ∘ v) a‖ ≤ _
      have hpow : B * T ^ (1 - (j : ℝ)) = (B * T) * T ^ (-(j : ℝ)) := by
        rw [show (1 : ℝ) - (j : ℝ) = 1 + -(j : ℝ) by ring, Real.rpow_add hT_pos, Real.rpow_one]; ring
      exact h1.trans ((mul_le_mul hLμ_norm (hv_bd j hj a) (norm_nonneg _) zero_le_one).trans_eq (by rw [one_mul, hpow]))
    have hprod_bd : ∀ j ≤ m_ord, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ j (fun a' => v a' μ * G_far μ a') a‖ ≤
          ((2 ^ m_ord : ℝ) * (B * T) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1))) * T ^ (-(j : ℝ)) := by
      intro j hj a
      by_cases ha : ‖a - x₀‖ ≤ 2 * T
      · refine (norm_iteratedFDeriv_mul_le hvμ_cd hG_cd a (n := j) (by exact_mod_cast hj)).trans ?_
        have hsum_ch : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
          have := Nat.sum_range_choose j
          exact_mod_cast this
        calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun a' => v a' μ) a‖ *
              ‖iteratedFDeriv ℝ (j - i) (G_far μ) a‖
            ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                ((B * T) * T ^ (-(i : ℝ))) * ((2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * T ^ (-((j - i : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun i hi => by
                have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hvμ_bd i (by omega) a) (Nat.cast_nonneg _))
                  (hG_bd_ball (j - i) (by omega) a ha) (norm_nonneg _) (by positivity)
          _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
                ((B * T) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * T ^ (-(j : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hpow : T ^ (-(i : ℝ)) * T ^ (-((j - i : ℕ) : ℝ)) = T ^ (-(j : ℝ)) := by
                rw [← Real.rpow_add hT_pos]; congr 1
                have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
                rw [hcast]; ring
              calc (j.choose i : ℝ) * (B * T * T ^ (-(i : ℝ))) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1) * T ^ (-((j - i : ℕ) : ℝ)))
                  = (j.choose i : ℝ) * (B * T * (2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * (T ^ (-(i : ℝ)) * T ^ (-((j - i : ℕ) : ℝ)))) := by ring
                _ = _ := by rw [hpow]
          _ = (2 : ℝ) ^ j * ((B * T) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * T ^ (-(j : ℝ))) := by rw [hsum_ch]
          _ ≤ (2 ^ m_ord : ℝ) * ((B * T) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1)) * T ^ (-(j : ℝ))) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
          _ = _ := by ring
      · push Not at ha
        have hopen : IsOpen {u : Amb d | T < ‖u - x₀‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        have hev : (fun a' : Amb d => v a' μ * G_far μ a') =ᶠ[𝓝 a] fun _ => (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds (by change T < ‖a - x₀‖; linarith)) fun u hu => by
            have hu' : T < ‖u - x₀‖ := hu
            rw [hv_supp u hu']; simp
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero => simp; positivity
        | succ j' => rw [iteratedFDeriv_const_zero_of_pos (Nat.succ_pos j'), norm_zero]; positivity
    have hcnt := hcfg.hcount x₀ T ((2 ^ m_ord : ℝ) * (B * T) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1)))
      (fun a => v a μ * G_far μ a) hx₀ hT1 hT3R (by positivity) (hvμ_cd.mul hG_cd)
      (fun a ha => by rw [hv_supp a ha]; simp) hprod_bd
    have hT_exp : T * T ^ ((d : ℝ) - s - p - 1) * T ^ ((d : ℝ) - p) = T ^ ((d : ℝ) - (2 * p - ((d : ℝ) - s))) := by
      calc T * T ^ ((d : ℝ) - s - p - 1) * T ^ ((d : ℝ) - p)
          = T ^ (1 : ℝ) * T ^ ((d : ℝ) - s - p - 1) * T ^ ((d : ℝ) - p) := by rw [Real.rpow_one]
        _ = T ^ (1 + ((d : ℝ) - s - p - 1) + ((d : ℝ) - p)) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        _ = T ^ ((d : ℝ) - (2 * p - ((d : ℝ) - s))) := by congr 1; ring
    have hT_gam : T ^ ((d : ℝ) - (2 * p - ((d : ℝ) - s))) ≤ T ^ ((d : ℝ) - γ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    refine hcnt.trans ?_
    calc C_sc * ((2 ^ m_ord : ℝ) * (B * T) * (2 * C_g * T ^ ((d : ℝ) - s - p - 1))) * T ^ ((d : ℝ) - p)
        = C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g)) * B * (T * T ^ ((d : ℝ) - s - p - 1) * T ^ ((d : ℝ) - p)) := by ring
      _ = C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g)) * B * T ^ ((d : ℝ) - (2 * p - ((d : ℝ) - s))) := by rw [hT_exp]
      _ ≤ C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g)) * B * T ^ ((d : ℝ) - γ) :=
          mul_le_mul_of_nonneg_left hT_gam (by positivity)
  rw [hnu_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∑ μ : Fin (d + 1), nuEval d N x (fun a => v a μ * G_far μ a)|
      ≤ 2 * ∑ μ : Fin (d + 1), |nuEval d N x (fun a => v a μ * G_far μ a)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ _μ : Fin (d + 1), (C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g)) * B * T ^ ((d : ℝ) - γ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hcoord_bd μ) (by norm_num)
    _ = (2 * ((d + 1 : ℕ) : ℝ) * C_sc * ((2 ^ m_ord : ℝ) * (2 * C_g))) * B * T ^ ((d : ℝ) - γ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C_far * B * T ^ ((d : ℝ) - γ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_far]; linarith) hB) (by positivity)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
