import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3eInitialCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aPotFromDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6bCapDiscrepancy

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3eInitialCount

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountKern

/-! ### 1. Potential Bound Interface and Smooth Positive Regularization -/

/-- Ambient potential average bound at regularity `m_pot`, cutoff radius ratio `c_pot`,
constant `C_pot`, and gain exponent `γ > 0` (the output of `Part6aPotFromDiv`). -/
def PotBound (d : ℕ) (s : ℝ) (N : ℕ) (x : Fin N → S d)
    (m_pot : ℕ) (c_pot C_pot γ : ℝ) : Prop :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  ∀ (z : S d) {T B : ℝ} (ψ : Amb d → ℝ),
    1 ≤ T → T ≤ c_pot * R → 0 ≤ B →
    ContDiff ℝ (m_pot : ℕ) ψ →
    (∀ a : Amb d, T < ‖a - R • (z : Amb d)‖ → ψ a = 0) →
    (∀ j ≤ m_pot, ∀ a : Amb d, ‖iteratedFDeriv ℝ j ψ a‖ ≤ B * T ^ (-(j : ℝ))) →
    |R ^ d * ∫ y : S d, F0 s x y * ψ (R • (y : Amb d)) ∂(surfMeasure d)| ≤
      C_pot * B * T ^ ((d : ℝ) - γ)

/-- Globally smooth lower-bounded regularization of `t ↦ t`:
equals `t` for `t ≥ 1/2` and stays `≥ 1/4` everywhere on `ℝ`. -/
private noncomputable def smoothDenom (t : ℝ) : ℝ :=
  t * Real.smoothTransition (4 * t - 1) + (1 - Real.smoothTransition (4 * t - 1))

private lemma smoothDenom_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothDenom := by
  unfold smoothDenom
  have hst : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.smoothTransition (4 * t - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_id.mul hst).add (contDiff_const.sub hst)

private lemma smoothDenom_ge (t : ℝ) : (1 / 4 : ℝ) ≤ smoothDenom t := by
  unfold smoothDenom
  by_cases ht : t ≤ 1 / 4
  · have hz : Real.smoothTransition (4 * t - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz]; norm_num
  · push Not at ht
    have h0 : 0 ≤ Real.smoothTransition (4 * t - 1) := Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition (4 * t - 1) ≤ 1 := Real.smoothTransition.le_one _
    nlinarith

private lemma smoothDenom_pos (t : ℝ) : 0 < smoothDenom t :=
  lt_of_lt_of_le (by norm_num) (smoothDenom_ge t)

private lemma smoothDenom_eq_self {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : smoothDenom t = t := by
  unfold smoothDenom
  have h1 : Real.smoothTransition (4 * t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [h1]; ring

/-- Globally smooth ambient stereographic inverse profile (independent of `h` and `R`). -/
private noncomputable def invDenom1D (t : ℝ) : ℝ := 2 / smoothDenom (1 + t)

/-- Globally smooth ambient stereographic weight profile `b^(d + α)` on the unit sphere. -/
private noncomputable def weightPow1D (d : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  (2 / smoothDenom (1 + t)) ^ (((d : ℝ) + α) / 2)

private lemma invDenom1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) invDenom1D :=
  contDiff_const.div (smoothDenom_contDiff.comp (contDiff_const.add contDiff_id))
    fun t => (smoothDenom_pos (1 + t)).ne'

private lemma weightPow1D_contDiff (d : ℕ) (α : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (weightPow1D d α) := by
  unfold weightPow1D
  exact invDenom1D_contDiff.rpow_const_of_ne fun t =>
    (div_pos (by norm_num) (smoothDenom_pos (1 + t))).ne'

/-- Continuous linear map version of `tangentProj U`, with operator norm `≤ 1`. -/
private noncomputable def tangentProjCLM {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) : Amb d →L[ℝ] Ed d :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentProj U
      map_add' := (tangentProj_linear U).1
      map_smul' := fun c x => (tangentProj_linear U).2 c x }

private lemma tangentProjCLM_opNorm_le_one {d : ℕ} (U : Ed d →ₗᵢ[ℝ] Amb d) :
    ‖tangentProjCLM U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change ‖tangentProj U v‖ ≤ ‖v‖
  have horth : ⟪v - U (tangentProj U v), U (tangentProj U v)⟫ = 0 := by
    rw [inner_sub_left, ← inner_tangentProj U v (tangentProj U v),
      LinearIsometry.inner_map_map, sub_self]
  have hsq : ‖v‖ ^ 2 = ‖v - U (tangentProj U v)‖ ^ 2 + ‖tangentProj U v‖ ^ 2 := by
    have hv : v = (v - U (tangentProj U v)) + U (tangentProj U v) := by abel
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, U.norm_map]
  nlinarith [sq_nonneg ‖v - U (tangentProj U v)‖, norm_nonneg (tangentProj U v), norm_nonneg v]

/-- Globally smooth ambient inverse stereographic map on unit scale. -/
noncomputable def stereoInvAmb {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (v : Amb d) : Ed d :=
  invDenom1D ⟪v, (z : Amb d)⟫ • tangentProjCLM U v

/-- Globally smooth ambient stereographic weight `b^(d + α)` on unit scale. -/
noncomputable def stereoWeightAmb (d : ℕ) (α : ℝ) (z : S d) (v : Amb d) : ℝ :=
  weightPow1D d α ⟪v, (z : Amb d)⟫

lemma stereoInvAmb_contDiff {d : ℕ} (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) :
    ContDiff ℝ (⊤ : ℕ∞) (stereoInvAmb z U) := by
  unfold stereoInvAmb
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun v : Amb d => ⟪v, (z : Amb d)⟫) :=
    contDiff_id.inner ℝ contDiff_const
  exact (invDenom1D_contDiff.comp hlin).smul (tangentProjCLM U).contDiff

lemma stereoWeightAmb_contDiff (d : ℕ) (α : ℝ) (z : S d) :
    ContDiff ℝ (⊤ : ℕ∞) (stereoWeightAmb d α z) := by
  unfold stereoWeightAmb
  exact (weightPow1D_contDiff d α).comp (contDiff_id.inner ℝ contDiff_const)

lemma stereoInvAmb_and_weight_eq_on_cap {d : ℕ} (α : ℝ)
    (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
    {h : ℝ} (hh : 0 < h) {y : S d} (hy : ‖(y : Amb d) - (z : Amb d)‖ ≤ 1 / 2) :
    h⁻¹ • stereoInvAmb z U (y : Amb d) = stereoInv z U h (y : Amb d) ∧
    stereoWeightAmb d α z (y : Amb d) =
      (stereoWeight h (stereoInv z U h (y : Amb d))) ^ ((d : ℝ) + α) := by
  have hy1 : ‖(y : Amb d)‖ = 1 := by simp
  have hz1 : ‖(z : Amb d)‖ = 1 := by simp
  have hsq : ‖(y : Amb d) - (z : Amb d)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [norm_sub_sq_real, hy1, hz1] at hsq
  have h1c_ge : (1 / 2 : ℝ) ≤ 1 + ⟪(y : Amb d), (z : Amb d)⟫ := by linarith
  have h1c_pos : 0 < 1 + ⟪(y : Amb d), (z : Amb d)⟫ := by linarith
  have hsd : smoothDenom (1 + ⟪(y : Amb d), (z : Amb d)⟫) = 1 + ⟪(y : Amb d), (z : Amb d)⟫ :=
    smoothDenom_eq_self h1c_ge
  have hne : (y : Amb d) ≠ -(z : Amb d) := by
    intro heq
    have hinner : ⟪(y : Amb d), (z : Amb d)⟫ = -1 := by
      rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hz1]; norm_num
    linarith
  refine ⟨?_, ?_⟩
  · unfold stereoInvAmb invDenom1D stereoInv
    rw [hsd, smul_smul]
    congr 1
    field_simp [hh.ne', h1c_pos.ne']
  · unfold stereoWeightAmb weightPow1D
    rw [hsd, stereoWeight_stereoInv z U hU hh hne, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg (by norm_num) h1c_pos.le)]
    congr 1; ring

private lemma norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : ℕ) (v : E) :
    ‖iteratedFDeriv ℝ j L v‖ ≤ if j = 0 then ‖L‖ * ‖v‖ else if j = 1 then ‖L‖ else 0 := by
  cases j with
  | zero =>
    simp only [↓reduceIte, norm_iteratedFDeriv_zero]
    exact L.le_opNorm v
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [norm_iteratedFDeriv_one, L.fderiv]
    | succ m =>
      have hf : fderiv ℝ (fun x : E => L x) = fun _ => L := funext fun x => L.fderiv
      have h0 : iteratedFDeriv ℝ (m + 2) L v = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hf]
        rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero m) L) v,
          Pi.zero_apply, LinearIsometryEquiv.map_zero]
      simp [h0]

private lemma norm_iteratedFDeriv_comp_inner_le {d : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (z : S d) (j : ℕ), j ≤ m → ∀ v : Amb d, ‖v‖ ≤ 2 →
      ‖iteratedFDeriv ℝ j (fun x : Amb d => g ⟪x, (z : Amb d)⟫) v‖ ≤ M := by
  have h1D : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedFDeriv ℝ j g t‖ ≤ Cj :=
    fun j => by
      have hcont : Continuous (fun t : ℝ => ‖iteratedFDeriv ℝ j g t‖) :=
        (hg.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm
      obtain ⟨t0, _, ht0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
        ⟨0, by norm_num⟩ hcont.continuousOn
      exact ⟨‖iteratedFDeriv ℝ j g t0‖, norm_nonneg _, fun t ht => ht0 ht⟩
  choose Cj hCj_nn hCj using h1D
  let M : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), Cj j
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ j ∈ Finset.range (m + 1), Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, fun z j hj v hv => ?_⟩
  let Lz : Amb d →L[ℝ] ℝ := innerSL ℝ (z : Amb d)
  have hLz_apply : ∀ x : Amb d, Lz x = ⟪x, (z : Amb d)⟫ := fun x => by
    dsimp only [Lz]; rw [innerSL_apply_apply, real_inner_comm]
  have hLz_norm : ‖Lz‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, hLz_apply, Real.norm_eq_abs]
    calc |⟪x, (z : Amb d)⟫| ≤ ‖x‖ * ‖(z : Amb d)‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by simp
  have heq : (fun x : Amb d => g ⟪x, (z : Amb d)⟫) = g ∘ Lz := funext fun x => by
    simp [hLz_apply]
  rw [heq, Lz.iteratedFDeriv_comp_right (f := g) (x := v) (hg.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))) le_rfl]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j g (Lz v)) (fun _ : Fin j => Lz)
  have hprod : (∏ _ : Fin j, ‖Lz‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg Lz) hLz_norm
  have hmem : Lz v ∈ Set.Icc (-2 : ℝ) 2 := by
    have habs : |Lz v| ≤ 2 := by
      have := Lz.le_opNorm v
      rw [Real.norm_eq_abs] at this
      calc |Lz v| ≤ ‖Lz‖ * ‖v‖ := this
        _ ≤ 1 * 2 := mul_le_mul hLz_norm hv (norm_nonneg v) zero_le_one
        _ = 2 := one_mul 2
    exact abs_le.mp habs
  have hg_le : ‖iteratedFDeriv ℝ j g (Lz v)‖ ≤ M := by
    have h1 : ‖iteratedFDeriv ℝ j g (Lz v)‖ ≤ Cj j := hCj j (Lz v) hmem
    have h2 : Cj j ≤ ∑ i ∈ Finset.range (m + 1), Cj i :=
      Finset.single_le_sum (fun i _ => hCj_nn i) (Finset.mem_range.mpr (by omega))
    dsimp only [M]; linarith
  calc ‖(iteratedFDeriv ℝ j g (Lz v)).compContinuousLinearMap fun _ => Lz‖
      ≤ ‖iteratedFDeriv ℝ j g (Lz v)‖ * ∏ _ : Fin j, ‖Lz‖ := hcomp
    _ ≤ M * 1 := mul_le_mul hg_le hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_pos.le
    _ = M := mul_one M

lemma stereoInvAmb_deriv_bounds (d m : ℕ) :
    ∃ C_si : ℝ, 1 ≤ C_si ∧ ∀ (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (j : ℕ), j ≤ m →
      ∀ v : Amb d, ‖v‖ ≤ 2 → ‖iteratedFDeriv ℝ j (stereoInvAmb z U) v‖ ≤ C_si := by
  obtain ⟨M, hM_pos, hM⟩ := norm_iteratedFDeriv_comp_inner_le (d := d) invDenom1D_contDiff m
  let C_si : ℝ := max 1 (2 * (2 : ℝ) ^ m * M)
  refine ⟨C_si, le_max_left _ _, fun z U j hj v hv => ?_⟩
  have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ)
    (f := fun x : Amb d => invDenom1D ⟪x, (z : Amb d)⟫) (g := tangentProjCLM U)
    (invDenom1D_contDiff.comp (contDiff_id.inner ℝ contDiff_const))
    (tangentProjCLM U).contDiff v (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
  have htp_bd : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (tangentProjCLM U) v‖ ≤ 2 := fun k => by
    have h1 := norm_iteratedFDeriv_clm_le (tangentProjCLM U) k v
    have hU1 := tangentProjCLM_opNorm_le_one U
    split_ifs at h1
    · exact h1.trans (by nlinarith [norm_nonneg v])
    · exact h1.trans (by linarith)
    · exact h1.trans (by norm_num)
  calc ‖iteratedFDeriv ℝ j (stereoInvAmb z U) v‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x : Amb d => invDenom1D ⟪x, (z : Amb d)⟫) v‖ *
          ‖iteratedFDeriv ℝ (j - i) (tangentProjCLM U) v‖ := hleib
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : Amb d => invDenom1D ⟪x, (z : Amb d)⟫) v‖ ≤
            (j.choose i : ℝ) * M :=
          mul_le_mul_of_nonneg_left (hM z i (by omega) v hv) (Nat.cast_nonneg _)
        exact mul_le_mul h1 (htp_bd (j - i)) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (2 * M) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (2 : ℝ) ^ j * (2 * M) := by rw [hsum]
    _ ≤ (2 : ℝ) ^ m * (2 * M) := mul_le_mul_of_nonneg_right h2j (by positivity)
    _ = 2 * (2 : ℝ) ^ m * M := by ring
    _ ≤ C_si := le_max_right _ _

lemma stereoWeightAmb_deriv_bounds (d : ℕ) (α : ℝ) (m : ℕ) :
    ∃ C_sw : ℝ, 1 ≤ C_sw ∧ ∀ (z : S d) (j : ℕ), j ≤ m →
      ∀ v : Amb d, ‖v‖ ≤ 2 → ‖iteratedFDeriv ℝ j (stereoWeightAmb d α z) v‖ ≤ C_sw := by
  obtain ⟨M, hM_pos, hM⟩ := norm_iteratedFDeriv_comp_inner_le (d := d) (weightPow1D_contDiff d α) m
  exact ⟨max 1 M, le_max_left _ _, fun z j hj v hv => (hM z j hj v hv).trans (le_max_right _ _)⟩

/-! ### 2. Globally Smooth Regularized Ambient Riesz Kernel and Far-Field Integral -/

/-- Ambient Riesz kernel `‖w‖^(-(d + α))` on `Amb d`. -/
private noncomputable def ambRieszKern (d : ℕ) (α : ℝ) (w : Amb d) : ℝ :=
  ‖w‖ ^ (-((d : ℝ) + α))

/-- Globally smooth regularized ambient Riesz kernel at scale `ρ > 0`:
equals `ambRieszKern d α w` for all `‖w‖ ≥ ρ`. -/
private noncomputable def regRieszKern (d : ℕ) (α ρ : ℝ) (w : Amb d) : ℝ :=
  (ρ ^ 2 * smoothDenom (‖w‖ ^ 2 / ρ ^ 2)) ^ (-((d : ℝ) + α) / 2)

private lemma regRieszKern_contDiff (d : ℕ) (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (regRieszKern d α ρ) := by
  unfold regRieszKern
  have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun w : Amb d => ‖w‖ ^ 2) := by
    have : (fun w : Amb d => ‖w‖ ^ 2) = fun w => ⟪w, w⟫ := funext fun w => (real_inner_self_eq_norm_sq w).symm
    rw [this]; exact contDiff_id.inner ℝ contDiff_id
  have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun w : Amb d => ρ ^ 2 * smoothDenom (‖w‖ ^ 2 / ρ ^ 2)) :=
    contDiff_const.mul (smoothDenom_contDiff.comp (hnsq.div_const (ρ ^ 2)))
  exact hbase.rpow_const_of_ne fun w =>
    (mul_pos (sq_pos_of_pos hρ) (smoothDenom_pos _)).ne'

private lemma regRieszKern_eq_amb {d : ℕ} {α ρ : ℝ} (hρ : 0 < ρ) {w : Amb d} (hw : ρ ≤ ‖w‖) :
    regRieszKern d α ρ w = ambRieszKern d α w := by
  unfold regRieszKern ambRieszKern
  have hge1 : (1 / 2 : ℝ) ≤ ‖w‖ ^ 2 / ρ ^ 2 := by
    have hsq : ρ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hρ.le hw 2
    have h1 : (1 : ℝ) ≤ ‖w‖ ^ 2 / ρ ^ 2 := (one_le_div (sq_pos_of_pos hρ)).mpr hsq
    linarith
  rw [smoothDenom_eq_self hge1, mul_div_cancel₀ _ (sq_pos_of_pos hρ).ne',
    ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
  congr 1; push_cast; ring

private lemma ambRieszKern_contDiffAt {d : ℕ} {α : ℝ} (hα0 : 0 < α) {w : Amb d} (hw : w ≠ 0) (n : ℕ) :
    ContDiffAt ℝ (n : ℕ) (ambRieszKern d α) w := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have heq : ambRieszKern d α = fun v : Amb d => (‖v‖ ^ 2) ^ (-((d : ℝ) + α) / 2) := funext fun v => by
    unfold ambRieszKern
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hp
    · rw [← h0, sq, mul_zero, Real.zero_rpow (by linarith : -((d : ℝ) + α) ≠ 0),
        Real.zero_rpow (by linarith : -((d : ℝ) + α) / 2 ≠ 0)]
    · rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
  rw [heq]
  have hsq : ContDiffAt ℝ (n : ℕ) (fun v : Amb d => ‖v‖ ^ 2) w :=
    ((contDiff_id.inner ℝ contDiff_id).of_le le_top).contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (real_inner_self_eq_norm_sq v).symm)
  exact (Real.contDiffAt_rpow_const (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne')).comp w hsq

private lemma ambRieszKern_iteratedFDeriv_smul {d : ℕ} {α : ℝ} (hα0 : 0 < α) :
    ∀ (j : ℕ) {r : ℝ}, 0 < r → ∀ {w : Amb d}, w ≠ 0 →
      iteratedFDeriv ℝ j (ambRieszKern d α) (r • w) =
        r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (ambRieszKern d α) w := by
  intro j; induction j with
  | zero =>
    intro r hr w _
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_smul]
    congr 1; unfold ambRieszKern
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg w), smul_eq_mul,
      Nat.cast_zero, add_zero]
  | succ j ih =>
    intro r hr w hw
    have hopen : IsOpen ({0}ᶜ : Set (Amb d)) := isClosed_singleton.isOpen_compl
    have hev : (fun v : Amb d => iteratedFDeriv ℝ j (ambRieszKern d α) (r • v)) =ᶠ[𝓝 w]
        (fun v : Amb d => r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (ambRieszKern d α) v) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => ih hr hv
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_smul (𝕜 := ℝ) r] at hfd
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j (ambRieszKern d α)) w :=
      ((ambRieszKern_contDiffAt hα0 hw (j + 1)).iteratedFDeriv_right (m := (1 : ℕ))
        (by exact_mod_cast (by omega : 1 + j ≤ j + 1))).differentiableAt (by simp)
    rw [show (fun v => r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (ambRieszKern d α) v) =
        r ^ (-((d : ℝ) + α + (j : ℝ))) • iteratedFDeriv ℝ j (ambRieszKern d α) from rfl,
      fderiv_const_smul hdiff] at hfd
    have hfd' : fderiv ℝ (iteratedFDeriv ℝ j (ambRieszKern d α)) (r • w) =
        r ^ (-((d : ℝ) + α + ((j + 1 : ℕ) : ℝ))) • fderiv ℝ (iteratedFDeriv ℝ j (ambRieszKern d α)) w := by
      have h1 := congr_arg (fun T : Amb d →L[ℝ] (Amb d [×j]→L[ℝ] ℝ) => r⁻¹ • T) hfd
      rw [inv_smul_smul₀ hr.ne', smul_smul] at h1
      rw [h1]; congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; push_cast; ring
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply, hfd', map_smul]

private lemma ambRieszKern_iteratedFDeriv_bound {d : ℕ} {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Amb d, w ≠ 0 →
      ‖iteratedFDeriv ℝ j (ambRieszKern d α) w‖ ≤ C * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ j (ambRieszKern d α)) (Metric.sphere (0 : Amb d) 1) :=
    fun u hu => by
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hune : u ≠ 0 := norm_pos_iff.mp (by rw [hu1]; exact zero_lt_one)
      exact ((ambRieszKern_contDiffAt hα0 hune j).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  rcases (isCompact_sphere (0 : Amb d) 1).exists_bound_of_continuousOn hcont with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun w hw => ?_⟩
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : Amb d := ‖w‖⁻¹ • w
  have hu_mem : u ∈ Metric.sphere (0 : Amb d) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hwp.ne']
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
    rw [hu1]; exact zero_lt_one)
  have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwp.ne']
  calc ‖iteratedFDeriv ℝ j (ambRieszKern d α) w‖
      = ‖iteratedFDeriv ℝ j (ambRieszKern d α) (‖w‖ • u)‖ := by rw [← hw_eq]
    _ = ‖iteratedFDeriv ℝ j (ambRieszKern d α) u‖ * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
        rw [ambRieszKern_iteratedFDeriv_smul hα0 j hwp hu_ne, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hwp.le _), mul_comm]
    _ ≤ max C 0 * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) :=
        mul_le_mul_of_nonneg_right ((hC u hu_mem).trans (le_max_left _ _)) (Real.rpow_nonneg hwp.le _)

private lemma regRieszKern_iteratedFDeriv_eq_amb {d : ℕ} {α ρ : ℝ} (hρ : 0 < ρ)
    (j : ℕ) {w : Amb d} (hw : ρ < ‖w‖) :
    iteratedFDeriv ℝ j (regRieszKern d α ρ) w = iteratedFDeriv ℝ j (ambRieszKern d α) w := by
  have hopen : IsOpen {v : Amb d | ρ < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hev : regRieszKern d α ρ =ᶠ[𝓝 w] ambRieszKern d α :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => regRieszKern_eq_amb hρ hv.le
  exact (hev.iteratedFDeriv ℝ j).eq_of_nhds

/-- Globally smooth far-field ambient integral on `Amb d` regularized at scale `T`. -/
noncomputable def farFieldReg (d : ℕ) (α R T : ℝ) (ψ : Amb d → ℝ) (a : Amb d) : ℝ :=
  -R ^ d * ∫ y : S d, ψ (y : Amb d) * regRieszKern d α T (a - R • (y : Amb d)) ∂(surfMeasure d)

/-- Differentiation under the sphere integral for any `C^∞` kernel `K : V → E`
on a proper normed space `V`. -/
private lemma sphere_param_integral_contDiff_iteratedFDeriv {d : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {f : S d → ℝ} (hf : Continuous f) {g : S d → V} (hg : Continuous g) :
    ∀ (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {K : V → E}, ContDiff ℝ (⊤ : ℕ∞) K →
      ContDiff ℝ (k : ℕ) (fun a : V => ∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) ∧
      ∀ j ≤ k, ∀ a : V,
        iteratedFDeriv ℝ j (fun x : V => ∫ y : S d, f y • K (x - g y) ∂(surfMeasure d)) a =
          ∫ y : S d, f y • iteratedFDeriv ℝ j K (a - g y) ∂(surfMeasure d) := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ K hK
    have hcont : Continuous (fun a : V => ∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) := by
      refine continuous_iff_continuousAt.mpr fun a₀ => ?_
      have hcomp_c : Continuous (fun p : V × S d => f p.2 • K (p.1 - g p.2)) :=
        (hf.comp continuous_snd).smul
          (hK.continuous.comp (continuous_fst.sub (hg.comp continuous_snd)))
      have hK_c : IsCompact (Metric.closedBall a₀ 1 ×ˢ (Set.univ : Set (S d))) :=
        (isCompact_closedBall a₀ 1).prod isCompact_univ
      obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn hcomp_c.continuousOn
      refine continuousAt_of_dominated (bound := fun _ : S d => max M 0)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ zero_lt_one) fun a _ =>
          ((hf.smul (hK.continuous.comp ((continuous_const (y := a)).sub hg))).aestronglyMeasurable))
        (Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ zero_lt_one) fun a ha =>
          ae_of_all _ fun y => (hM (a, y) ⟨Metric.ball_subset_closedBall ha, Set.mem_univ y⟩).trans
            (le_max_left _ _))
        (integrable_const (max M 0))
        (ae_of_all _ fun y => ((continuous_const (y := f y)).smul
          (hK.continuous.comp (continuous_id.sub (continuous_const (y := g y))))).continuousAt)
    refine ⟨contDiff_zero.mpr hcont, fun j hj a => ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hint : Integrable (fun y : S d => f y • K (a - g y)) (surfMeasure d) :=
      (hf.smul (hK.continuous.comp ((continuous_const (y := a)).sub hg))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change L (∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) = _
    rw [← L.integral_comp_comm hint]
    exact integral_congr_ae (ae_of_all _ fun y => by
      dsimp only; rw [map_smul]; simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]; rfl)
  | succ k ih =>
    intro E _ _ _ K hK
    have hKf_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (by simp)
    have hhas : ∀ a₀ : V,
        HasFDerivAt (fun a : V => ∫ y : S d, f y • K (a - g y) ∂(surfMeasure d))
          (∫ y : S d, f y • fderiv ℝ K (a₀ - g y) ∂(surfMeasure d)) a₀ := fun a₀ => by
      have hcomp_c : Continuous (fun p : V × S d => f p.2 • fderiv ℝ K (p.1 - g p.2)) :=
        (hf.comp continuous_snd).smul
          (hKf_cd.continuous.comp (continuous_fst.sub (hg.comp continuous_snd)))
      obtain ⟨M, hM⟩ := ((isCompact_closedBall a₀ 1).prod (isCompact_univ (X := S d))).exists_bound_of_continuousOn
        hcomp_c.continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball a₀ 1)
        (Metric.ball_mem_nhds a₀ zero_lt_one)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ zero_lt_one) fun a _ =>
          (hf.smul (hK.continuous.comp ((continuous_const (y := a)).sub hg))).aestronglyMeasurable)
        ((hf.smul (hK.continuous.comp ((continuous_const (y := a₀)).sub hg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hf.smul (hKf_cd.continuous.comp ((continuous_const (y := a₀)).sub hg))).aestronglyMeasurable)
        (ae_of_all _ fun y a ha => (hM (a, y) ⟨Metric.ball_subset_closedBall ha, Set.mem_univ y⟩).trans
          (le_max_left _ _))
        (integrable_const (max M 0))
        (ae_of_all _ fun y a _ => ?_)
      have hd1 := ((hK.differentiable (by simp)) (a - g y)).hasFDerivAt
      have hd2 := hd1.comp a ((hasFDerivAt_id a).sub_const (g y))
      rw [ContinuousLinearMap.comp_id] at hd2
      exact hd2.const_smul (f y)
    have hdiff : Differentiable ℝ (fun a : V => ∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) :=
      fun a => (hhas a).differentiableAt
    have hfd_eq : fderiv ℝ (fun a : V => ∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) =
        fun a : V => ∫ y : S d, f y • fderiv ℝ K (a - g y) ∂(surfMeasure d) :=
      funext fun a => (hhas a).fderiv
    obtain ⟨hcd_d, hiter_d⟩ := ih hKf_cd
    have hcd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞)
        (fun a : V => ∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) := by
      rw [show (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((k : ℕ∞) : WithTop ℕ∞) + 1 by norm_cast]
      exact contDiff_succ_iff_fderiv.mpr ⟨hdiff, fun h => by simp at h, hfd_eq ▸ hcd_d⟩
    refine ⟨hcd, fun j hj a => ?_⟩
    cases j with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      let L := (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hint : Integrable (fun y : S d => f y • K (a - g y)) (surfMeasure d) :=
        (hf.smul (hK.continuous.comp ((continuous_const (y := a)).sub hg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change L (∫ y : S d, f y • K (a - g y) ∂(surfMeasure d)) = _
      rw [← L.integral_comp_comm hint]
      exact integral_congr_ae (ae_of_all _ fun y => by
        dsimp only; rw [map_smul]; simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]; rfl)
    | succ j =>
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd_eq, hiter_d j (by omega) a]
      let L := (continuousMultilinearCurryRightEquiv' ℝ j V E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hL : ∀ v, (continuousMultilinearCurryRightEquiv' ℝ j V E).symm v = L v := fun _ => rfl
      have hG_cont : Continuous (iteratedFDeriv ℝ j (fderiv ℝ K)) :=
        hKf_cd.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
      have hint_j : Integrable (fun y : S d => f y • iteratedFDeriv ℝ j (fderiv ℝ K) (a - g y))
          (surfMeasure d) :=
        (hf.smul (hG_cont.comp ((continuous_const (y := a)).sub hg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hL, ← L.integral_comp_comm hint_j]
      exact integral_congr_ae (ae_of_all _ fun y => by
        dsimp only; rw [map_smul]; simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]; rfl)

private lemma surfMeasure_cap_toReal {d : ℕ} (hd : 2 ≤ d) (z : S d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    (surfMeasure d {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r}).toReal =
      sphereArea d * (capArea d r / capArea d 2) := by
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  let cap : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r}
  have hsig : sigma d cap = ENNReal.ofReal (capArea d r / capArea d 2) :=
    sigma_closedBall_eq_capArea hd z hr0 hr2
  have h1 : sigma d cap = (ENNReal.ofReal (sphereArea d))⁻¹ * surfMeasure d cap := by
    unfold sphereArea; simp only [sigma, smul_apply, smul_eq_mul, Measure.real_def]
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : surfMeasure d cap = ENNReal.ofReal (sphereArea d * (capArea d r / capArea d 2)) := by
    rw [ENNReal.ofReal_mul hA_pos.le, ← hsig, h1, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [show {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ r} = cap from rfl, h2,
    ENNReal.toReal_ofReal (mul_nonneg hA_pos.le
      (div_nonneg (capArea_nonneg hd hr0 hr2) (capArea_two_pos hd).le))]

/-- Pointwise `j`-th derivative bound for the regularized far-field integral. -/
private lemma farFieldReg_deriv_pt_le {d : ℕ} (hd : 2 ≤ d) {α R T B c₂ Cj : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R) (hB : 0 ≤ B)
    (hcap : ∀ r, 0 ≤ r → r ≤ 2 → capArea d r / capArea d 2 ≤ c₂ * r ^ d)
    (hCj_nn : 0 ≤ Cj) (j : ℕ)
    (hCj : ∀ w : Amb d, w ≠ 0 → ‖iteratedFDeriv ℝ j (ambRieszKern d α) w‖ ≤ Cj * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))))
    (hα0 : 0 < α) (z : S d) {ψ : Amb d → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ y : S d, T / R < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0)
    (hψ_bd : ∀ y : S d, |ψ (y : Amb d)| ≤ B)
    {a : Amb d} (ha : 2 * T < ‖a - R • (z : Amb d)‖) :
    R ^ d * ‖∫ y : S d, ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d)) ∂(surfMeasure d)‖ ≤
      (sphereArea d * c₂ * (Cj * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)))) *
        B * T ^ (d : ℝ) * ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  have hK_cd := regRieszKern_contDiff d α hT
  let capT : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ T / R}
  have hcapT_m : MeasurableSet capT :=
    measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
  have hzero_out : ∀ y : S d, y ∉ capT →
      ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d)) = 0 :=
    fun y hy => by
      have hgt : T / R < ‖(y : Amb d) - (z : Amb d)‖ := by simpa [capT, not_le] using hy
      rw [hψ_supp y hgt, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have ha_pos : 0 < ‖a - R • (z : Amb d)‖ := lt_trans (by positivity) ha
  let M_bd : ℝ := Cj * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * B *
    ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ)))
  have hM_nn : 0 ≤ M_bd := mul_nonneg (mul_nonneg (mul_nonneg hCj_nn (by positivity)) hB)
    (Real.rpow_nonneg ha_pos.le _)
  have hpt : ∀ y ∈ capT,
      ‖ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d))‖ ≤ M_bd :=
    fun y hy => by
      have hy_le : ‖R • (y : Amb d) - R • (z : Amb d)‖ ≤ T := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
        exact (le_div_iff₀' hR).mp hy
      have hdist_ge : ‖a - R • (z : Amb d)‖ / 2 ≤ ‖a - R • (y : Amb d)‖ := by
        have htri : ‖a - R • (z : Amb d)‖ ≤ ‖a - R • (y : Amb d)‖ + ‖R • (y : Amb d) - R • (z : Amb d)‖ := by
          rw [show a - R • (z : Amb d) = (a - R • (y : Amb d)) + (R • (y : Amb d) - R • (z : Amb d)) by abel]
          exact norm_add_le _ _
        linarith
      have hgtT : T < ‖a - R • (y : Amb d)‖ := by linarith
      have hne : a - R • (y : Amb d) ≠ 0 := norm_pos_iff.mp (lt_trans hT hgtT)
      rw [regRieszKern_iteratedFDeriv_eq_amb hT j hgtT, norm_smul, Real.norm_eq_abs]
      have hkern : ‖iteratedFDeriv ℝ j (ambRieszKern d α) (a - R • (y : Amb d))‖ ≤
          Cj * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) *
            ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
        refine (hCj (a - R • (y : Amb d)) hne).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hCj_nn
        have hexp : -((d : ℝ) + α + (j : ℝ)) ≤ 0 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        calc ‖a - R • (y : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ)))
            ≤ (‖a - R • (z : Amb d)‖ / 2) ^ (-((d : ℝ) + α + (j : ℝ))) :=
              Real.rpow_le_rpow_of_nonpos (half_pos ha_pos) hdist_ge hexp
          _ = (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
              rw [div_eq_mul_inv, Real.mul_rpow ha_pos.le (by norm_num),
                Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
      dsimp only [M_bd]
      calc |ψ (y : Amb d)| * ‖iteratedFDeriv ℝ j (ambRieszKern d α) (a - R • (y : Amb d))‖
          ≤ B * (Cj * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) *
              ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ)))) :=
            mul_le_mul (hψ_bd y) hkern (norm_nonneg _) hB
        _ = Cj * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) * B *
              ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by ring
  have hint_norm : IntegrableOn
      (fun y : S d => ‖ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d))‖)
      capT (surfMeasure d) := by
    have hK_j_cont : Continuous (iteratedFDeriv ℝ j (regRieszKern d α T)) :=
      hK_cd.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    exact (((hψ_cont.comp continuous_subtype_val).smul
      (hK_j_cont.comp ((continuous_const (y := a)).sub
        ((continuous_const (y := R)).smul continuous_subtype_val)))).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hcap_meas : (surfMeasure d capT).toReal ≤ sphereArea d * c₂ * (T / R) ^ d := by
    have hTR2 : T / R ≤ 2 := by
      have : T / R ≤ 1 := (div_le_one hR).mpr hTR
      linarith
    rw [surfMeasure_cap_toReal hd z (by positivity) hTR2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcap (T / R) (by positivity) hTR2) hA_pos.le
  have hstep1 : ‖∫ y in capT, ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d))
      ∂(surfMeasure d)‖ ≤ (surfMeasure d capT).toReal * M_bd := by
    calc ‖∫ y in capT, ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d)) ∂(surfMeasure d)‖
        ≤ ∫ y in capT, ‖ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d))‖ ∂(surfMeasure d) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _y in capT, M_bd ∂(surfMeasure d) :=
          setIntegral_mono_on hint_norm (integrableOn_const (measure_ne_top _ _)) hcapT_m hpt
      _ = (surfMeasure d capT).toReal * M_bd := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  calc R ^ d * ‖∫ y in capT, ψ (y : Amb d) • iteratedFDeriv ℝ j (regRieszKern d α T) (a - R • (y : Amb d)) ∂(surfMeasure d)‖
      ≤ R ^ d * ((surfMeasure d capT).toReal * M_bd) :=
        mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hR.le d)
    _ ≤ R ^ d * ((sphereArea d * c₂ * (T / R) ^ d) * M_bd) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap_meas hM_nn) (pow_nonneg hR.le d)
    _ = (sphereArea d * c₂ * (Cj * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)))) *
          B * T ^ (d : ℝ) * ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
        dsimp only [M_bd]; rw [div_pow, Real.rpow_natCast T d]; field_simp [(pow_pos hR d).ne']

/-- Derivative bounds for `farFieldReg` in the exterior region `‖a - R • z‖ ≥ 2 * T`. -/
lemma farFieldReg_contDiff_and_bounds {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (m : ℕ) :
    ∃ C_ff : ℝ, 0 < C_ff ∧
      ∀ {R T B : ℝ} (z : S d) (ψ : Amb d → ℝ),
        0 < R → 0 < T → T ≤ R → 0 ≤ B → Continuous ψ →
        (∀ y : S d, T / R < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
        (∀ y : S d, |ψ (y : Amb d)| ≤ B) →
        ContDiff ℝ (m : ℕ) (farFieldReg d α R T ψ) ∧
        ∀ j ≤ m, ∀ a : Amb d, 2 * T < ‖a - R • (z : Amb d)‖ →
          ‖iteratedFDeriv ℝ j (farFieldReg d α R T ψ) a‖ ≤
            C_ff * B * T ^ (d : ℝ) * ‖a - R • (z : Amb d)‖ ^ (-((d : ℝ) + α + (j : ℝ))) := by
  obtain ⟨_, c₂, _, hc₂, hcap⟩ := capArea_bounds hd
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  have hK_ex : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ w : Amb d, w ≠ 0 →
      ‖iteratedFDeriv ℝ j (ambRieszKern d α) w‖ ≤ Cj * ‖w‖ ^ (-((d : ℝ) + α + (j : ℝ))) :=
    fun j => ambRieszKern_iteratedFDeriv_bound hα0 j
  choose Cj hCj_nn hCj using hK_ex
  let C_ff : ℝ := 1 + sphereArea d * c₂ *
    ∑ j ∈ Finset.range (m + 1), Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ))
  have hCff_pos : 0 < C_ff := by
    have : 0 ≤ ∑ j ∈ Finset.range (m + 1), Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hCj_nn j) (by positivity)
    dsimp only [C_ff]; positivity
  refine ⟨C_ff, hCff_pos, fun {R T B} z ψ hR hT hTR hB hψ_cont hψ_supp hψ_bd => ?_⟩
  have hK_cd := regRieszKern_contDiff d α hT
  obtain ⟨hcd_int, hiter_int⟩ :=
    sphere_param_integral_contDiff_iteratedFDeriv
      (f := fun y : S d => ψ (y : Amb d)) (hψ_cont.comp continuous_subtype_val)
      (g := fun y : S d => R • (y : Amb d)) ((continuous_const (y := R)).smul continuous_subtype_val)
      m hK_cd
  have hff_eq : farFieldReg d α R T ψ = fun a =>
      (-R ^ d) • ∫ y : S d, ψ (y : Amb d) • regRieszKern d α T (a - R • (y : Amb d)) ∂(surfMeasure d) := by
    ext a; unfold farFieldReg; simp [smul_eq_mul]
  refine ⟨by rw [hff_eq]; exact (contDiff_const (c := (-R ^ d))).smul hcd_int, fun j hj a ha => ?_⟩
  rw [hff_eq]
  have hsmul := iteratedFDeriv_const_smul_apply' (x := a) (a := (-R ^ d))
    (hcd_int.contDiffAt.of_le (by exact_mod_cast hj))
  rw [hsmul, hiter_int j hj a, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (pow_pos hR d)]
  have hpt_le := farFieldReg_deriv_pt_le hd hR hT hTR hB (fun r hr0 hr2 => (hcap r hr0 hr2).2)
    (hCj_nn j) j (hCj j) hα0 z hψ_cont hψ_supp hψ_bd ha
  have hC_ge : sphereArea d * c₂ * (Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ))) ≤ C_ff := by
    have h1 : Cj j * (2 : ℝ) ^ ((d : ℝ) + α + (j : ℝ)) ≤
        ∑ i ∈ Finset.range (m + 1), Cj i * (2 : ℝ) ^ ((d : ℝ) + α + (i : ℝ)) :=
      Finset.single_le_sum (f := fun i : ℕ => Cj i * (2 : ℝ) ^ ((d : ℝ) + α + (i : ℝ)))
        (fun i _ => mul_nonneg (hCj_nn i) (by positivity))
        (Finset.mem_range.mpr (by omega))
    dsimp only [C_ff]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA_pos.le hc₂.le)
    linarith
  have ha_pos : 0 < ‖a - R • (z : Amb d)‖ := lt_trans (by positivity) ha
  exact hpt_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge hB) (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg ha_pos.le _))

/-- Exact stereographic identity on the exterior region `‖R • stereo u - R • z‖ > 2 * T`:
`(stereoWeight h u)^(d + α) * fracOp d α φ u = farFieldReg d α R T ψ (R • stereo u)`. -/
lemma stereo_farFieldReg_eq {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (hU : ∀ u, ⟪U u, (z : Amb d)⟫ = 0)
    {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 1 ≤ T) (hTh : T * h0 d N ≤ 1 / 4)
    {ψ : Amb d → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0)
    {u : Ed d} (hu_far : 4 * T ≤ ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • stereo z U (h0 d N) u -
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (z : Amb d)‖) :
    let α : ℝ := (d : ℝ) - s
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let h : ℝ := h0 d N
    let φ : Ed d → ℝ := fun w => (stereoWeight h w) ^ (-s) * ψ (stereo z U h w)
    (stereoWeight h u) ^ ((d : ℝ) + α) * Part3aFracOp.fracOp d α φ u =
      farFieldReg d α R T ψ (R • stereo z U h u) := by
  intro α R h φ
  have hh : 0 < h := h0_pos (by omega)
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hRh : R * h = 1 := Part4bClippedEnergy.scaleR_mul_inv hN
  have hT_pos : 0 < T := by linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hdist_u : 4 * T * h ≤ ‖stereo z U h u - (z : Amb d)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le] at hu_far
    calc 4 * T * h = (4 * T) * h := rfl
      _ ≤ (R * ‖stereo z U h u - (z : Amb d)‖) * h := mul_le_mul_of_nonneg_right hu_far hh.le
      _ = (R * h) * ‖stereo z U h u - (z : Amb d)‖ := by ring
      _ = ‖stereo z U h u - (z : Amb d)‖ := by rw [hRh, one_mul]
  have hu_ge : 4 * T ≤ ‖u‖ := by
    have h1 := stereo_dist_center z U hU hh u
    have hbw1 : 1 ≤ stereoWeight h u := by
      unfold stereoWeight; exact Real.one_le_sqrt.mpr (by linarith [show 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 by positivity])
    have h2 : 4 * T ≤ ‖stereo z U h u - (z : Amb d)‖ / h := (le_div_iff₀ hh).mpr hdist_u
    rw [h1] at h2
    calc 4 * T ≤ ‖u‖ / stereoWeight h u := h2
      _ ≤ ‖u‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg u) zero_lt_one hbw1
      _ = ‖u‖ := div_one _
  have hφ_zero : ∀ w : Ed d, 2 * T < ‖w‖ → φ w = 0 := fun w hw => by
    have hdist : T * h < ‖stereo z U h w - (z : Amb d)‖ := by
      rw [← lt_div_iff₀ hh, stereo_dist_center z U hU hh w, lt_div_iff₀ (stereoWeight_pos h w)]
      have hsq : (T * stereoWeight h w) ^ 2 < ‖w‖ ^ 2 := by
        rw [mul_pow, stereoWeight_sq]
        have hT2 : (2 * T) ^ 2 < ‖w‖ ^ 2 := pow_lt_pow_left₀ hw (by positivity) (by norm_num)
        have hTh2 : T ^ 2 * h ^ 2 ≤ 1 / 16 := by
          have := pow_le_pow_left₀ (by positivity) hTh 2; nlinarith
        have h1 : T ^ 2 * (1 + h ^ 2 * ‖w‖ ^ 2 / 4) = T ^ 2 + (T ^ 2 * h ^ 2 / 4) * ‖w‖ ^ 2 := by ring
        rw [h1]
        have h2 : (T ^ 2 * h ^ 2 / 4) * ‖w‖ ^ 2 ≤ (1 / 64) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        nlinarith [sq_nonneg T]
      nlinarith [mul_nonneg hT_pos.le (stereoWeight_pos h w).le, norm_nonneg w]
    have hψ0 : ψ (stereo z U h w) = 0 := hψ_supp (stereoS z U hU h w) hdist
    simp only [φ, hψ0, mul_zero]
  have hvan : ∀ w ∈ Metric.ball u T, φ w = 0 := fun w hw => by
    apply hφ_zero
    have huw : ‖w - u‖ < T := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖u‖ ≤ ‖w‖ + ‖w - u‖ := by
      calc ‖u‖ = ‖w - (w - u)‖ := by congr 1; abel
        _ ≤ ‖w‖ + ‖w - u‖ := norm_sub_le _ _
    linarith
  rw [Part3aFracOp.fracOp_eq_neg_integral_outside hT_pos hvan, mul_neg, ← integral_const_mul]
  let fS : S d → ℝ := fun y =>
    ψ (y : Amb d) * regRieszKern d α T (R • stereo z U h u - R • (y : Amb d))
  have hfS_meas : Measurable fS :=
    (hψ_cont.comp continuous_subtype_val).measurable.mul
      ((regRieszKern_contDiff d α hT_pos).continuous.comp
        ((continuous_const (y := R • stereo z U h u)).sub
          ((continuous_const (y := R)).smul continuous_subtype_val))).measurable
  have hfS_int : Integrable fS (surfMeasure d) :=
    ((hψ_cont.comp continuous_subtype_val).mul
      ((regRieszKern_contDiff d α hT_pos).continuous.comp
        ((continuous_const (y := R • stereo z U h u)).sub
          ((continuous_const (y := R)).smul continuous_subtype_val)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcov := stereo_change_of_var_integral hd z U hU hh hfS_meas hfS_int
  have hR_pow_eq : R ^ d = h ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hh.le, Real.rpow_natCast, ← inv_pow]
    congr 1
    exact eq_inv_of_mul_eq_one_left hRh
  unfold farFieldReg
  rw [neg_mul, hR_pow_eq, hcov.2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only [fS, φ, stereoS]
  by_cases hψw : ψ (stereo z U h w) = 0
  · simp [hψw]
  · have hw_le : ‖stereo z U h w - (z : Amb d)‖ ≤ T * h := by
      by_contra hgt; push Not at hgt
      exact hψw (hψ_supp (stereoS z U hU h w) hgt)
    have hRw_le : ‖R • stereo z U h w - R • (z : Amb d)‖ ≤ T := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
      calc R * ‖stereo z U h w - (z : Amb d)‖ ≤ R * (T * h) := mul_le_mul_of_nonneg_left hw_le hR.le
        _ = (R * h) * T := by ring
        _ = T := by rw [hRh, one_mul]
    have hRuw_ge : 3 * T ≤ ‖R • stereo z U h u - R • stereo z U h w‖ := by
      have htri : ‖R • stereo z U h u - R • (z : Amb d)‖ ≤
          ‖R • stereo z U h u - R • stereo z U h w‖ + ‖R • stereo z U h w - R • (z : Amb d)‖ := by
        rw [show R • stereo z U h u - R • (z : Amb d) =
            (R • stereo z U h u - R • stereo z U h w) + (R • stereo z U h w - R • (z : Amb d)) by abel]
        exact norm_add_le _ _
      linarith
    rw [regRieszKern_eq_amb hT_pos (by linarith)]
    unfold ambRieszKern
    have hch := stereo_chord_dist z U hU hh u w
    have hdist_eq : ‖R • stereo z U h u - R • stereo z U h w‖ =
        ‖u - w‖ / (stereoWeight h u * stereoWeight h w) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
        show R = h⁻¹ from eq_inv_of_mul_eq_one_left hRh, inv_mul_eq_div]
      exact hch
    rw [hdist_eq]
    have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
    have hbw : 0 < stereoWeight h w := stereoWeight_pos h w
    have huw_pos : 0 < ‖u - w‖ := by
      have h1 : 0 < ‖R • stereo z U h u - R • stereo z U h w‖ := by linarith
      rw [hdist_eq] at h1
      exact (div_pos_iff_of_pos_right (mul_pos hbu hbw)).mp h1
    rw [Real.div_rpow huw_pos.le (mul_pos hbu hbw).le,
      Real.rpow_neg (mul_pos hbu hbw).le, div_inv_eq_mul,
      Real.mul_rpow hbu.le hbw.le, Real.rpow_neg huw_pos.le, div_eq_mul_inv]
    have hbw_exp : (stereoWeight h w) ^ ((d : ℝ) + α) * (stereoWeight h w) ^ (-2 * (d : ℝ)) =
        (stereoWeight h w) ^ (-s) := by
      rw [← Real.rpow_add hbw]; congr 1; dsimp [α]; ring
    calc (stereoWeight h u) ^ ((d : ℝ) + α) *
          ((stereoWeight h w) ^ (-s) * ψ (stereo z U h w) * (‖u - w‖ ^ ((d : ℝ) + α))⁻¹)
        = (stereoWeight h u) ^ ((d : ℝ) + α) * (‖u - w‖ ^ ((d : ℝ) + α))⁻¹ *
            ψ (stereo z U h w) * (stereoWeight h w) ^ (-s) := by ring
      _ = (stereoWeight h u) ^ ((d : ℝ) + α) * (‖u - w‖ ^ ((d : ℝ) + α))⁻¹ *
            ψ (stereo z U h w) * ((stereoWeight h w) ^ ((d : ℝ) + α) * (stereoWeight h w) ^ (-2 * (d : ℝ))) := by
          rw [hbw_exp]
      _ = ψ (stereo z U h w) * ((‖u - w‖ ^ ((d : ℝ) + α))⁻¹ *
            ((stereoWeight h u) ^ ((d : ℝ) + α) * (stereoWeight h w) ^ ((d : ℝ) + α))) *
            (stereoWeight h w) ^ (-2 * (d : ℝ)) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aCountKern
