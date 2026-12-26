import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.SkyCounterexample

open MeasureTheory Filter Topology Set
open scoped BigOperators Classical Quaternion RealInnerProductSpace

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC07 (QGroup Z kappa)
open Conjectures.Bsd.SeedC08 (Profile)
open Conjectures.Bsd.LowerWaveFV1

/-! ### Full unit quaternion phase group `qTop` -/

def qTop : QGroup where
  carrier := {q : ℍ | ‖q‖ = 1}
  norm_eq_one' h := h
  isClosed' := isClosed_eq continuous_norm continuous_const
  one_mem' := by change ‖(1 : ℍ)‖ = 1; simp
  mul_mem' {p q} hp hq := by
    change ‖p‖ = 1 at hp
    change ‖q‖ = 1 at hq
    change ‖p * q‖ = 1
    rw [norm_mul, hp, hq, mul_one]
  inv_mem' {q} hq := by
    change ‖q‖ = 1 at hq
    change ‖q⁻¹‖ = 1
    rw [norm_inv, hq, inv_one]

private lemma norm_eq_one_of_normSq {q : ℍ} (h : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  have h1 : ‖q‖ * ‖q‖ = 1 := by rw [← Quaternion.normSq_eq_norm_mul_self, h]
  nlinarith [norm_nonneg q]

def q1 : qTop := ⟨(1 : ℍ), by change ‖(1 : ℍ)‖ = 1; simp⟩
def qNeg1 : qTop := ⟨(-1 : ℍ), by change ‖(-1 : ℍ)‖ = 1; simp⟩
def qI : qTop := ⟨⟨0, 1, 0, 0⟩, norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num)⟩
def qJ : qTop := ⟨⟨0, 0, 1, 0⟩, norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num)⟩
def qK : qTop := ⟨⟨0, 0, 0, 1⟩, norm_eq_one_of_normSq (by rw [Quaternion.normSq_def']; norm_num)⟩

private lemma qTop_integral_mul_left (u : qTop) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : qTop → E) :
    ∫ g : qTop, f (u * g) ∂(QGroup.haar qTop) = ∫ g : qTop, f g ∂(QGroup.haar qTop) :=
  MeasureTheory.integral_mul_left_eq_self f u

private lemma quat_inner_eq (x y : ℍ) :
    ⟪x, y⟫ = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK := by
  rw [Quaternion.inner_def]
  change (x * star y).re = _
  simp

private lemma qTop_integral_coe :
    (∫ g : qTop, (g : ℍ) ∂(QGroup.haar qTop)) = 0 := by
  have h := qTop_integral_mul_left qNeg1 (fun g : qTop => (g : ℍ))
  have hneg : (fun g : qTop => ((qNeg1 * g : qTop) : ℍ)) = fun g : qTop => -(g : ℍ) := by
    ext g : 1
    change (-1 : ℍ) * (g : ℍ) = -(g : ℍ)
    simp
  rw [hneg, integral_neg] at h
  have h2 : (∫ g : qTop, (g : ℍ) ∂(QGroup.haar qTop)) +
      (∫ g : qTop, (g : ℍ) ∂(QGroup.haar qTop)) = 0 := by
    nth_rw 1 [← h]
    exact neg_add_cancel _
  rw [← two_smul ℝ] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma qTop_mul_qI (g : qTop) :
    ((qI * g : qTop) : ℍ) = ⟨-(g : ℍ).imI, (g : ℍ).re, -(g : ℍ).imK, (g : ℍ).imJ⟩ := by
  change (qI : ℍ) * (g : ℍ) = _
  ext <;> simp [qI]

private lemma qTop_mul_qJ (g : qTop) :
    ((qJ * g : qTop) : ℍ) = ⟨-(g : ℍ).imJ, (g : ℍ).imK, (g : ℍ).re, -(g : ℍ).imI⟩ := by
  change (qJ : ℍ) * (g : ℍ) = _
  ext <;> simp [qJ]

private lemma qTop_mul_qK (g : qTop) :
    ((qK * g : qTop) : ℍ) = ⟨-(g : ℍ).imK, -(g : ℍ).imJ, (g : ℍ).imI, (g : ℍ).re⟩ := by
  change (qK : ℍ) * (g : ℍ) = _
  ext <;> simp [qK]

private lemma qTop_left_flip_zero (u : qTop) (f : qTop → ℝ)
    (hflip : ∀ g : qTop, f (u * g) = -f g) :
    ∫ g : qTop, f g ∂(QGroup.haar qTop) = 0 := by
  have h := qTop_integral_mul_left u f
  simp_rw [hflip, integral_neg] at h
  linarith

private lemma qTop_diag_eq :
    (∫ g : qTop, (g : ℍ).re * (g : ℍ).re ∂(QGroup.haar qTop)) = 4⁻¹ ∧
    (∫ g : qTop, (g : ℍ).imI * (g : ℍ).imI ∂(QGroup.haar qTop)) = 4⁻¹ ∧
    (∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imJ ∂(QGroup.haar qTop)) = 4⁻¹ ∧
    (∫ g : qTop, (g : ℍ).imK * (g : ℍ).imK ∂(QGroup.haar qTop)) = 4⁻¹ := by
  let μ := QGroup.haar qTop
  have hI : ∫ g : qTop, (g : ℍ).imI * (g : ℍ).imI ∂μ =
      ∫ g : qTop, (g : ℍ).re * (g : ℍ).re ∂μ := by
    have h := qTop_integral_mul_left qI (fun g : qTop => (g : ℍ).re * (g : ℍ).re)
    simpa [qTop_mul_qI] using h
  have hJ : ∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imJ ∂μ =
      ∫ g : qTop, (g : ℍ).re * (g : ℍ).re ∂μ := by
    have h := qTop_integral_mul_left qJ (fun g : qTop => (g : ℍ).re * (g : ℍ).re)
    simpa [qTop_mul_qJ] using h
  have hK : ∫ g : qTop, (g : ℍ).imK * (g : ℍ).imK ∂μ =
      ∫ g : qTop, (g : ℍ).re * (g : ℍ).re ∂μ := by
    have h := qTop_integral_mul_left qK (fun g : qTop => (g : ℍ).re * (g : ℍ).re)
    simpa [qTop_mul_qK] using h
  have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
  have hint_re : Integrable (fun g : qTop => (g : ℍ).re * (g : ℍ).re) μ :=
    ((Quaternion.continuous_re.comp hci).mul (Quaternion.continuous_re.comp hci)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_imI : Integrable (fun g : qTop => (g : ℍ).imI * (g : ℍ).imI) μ :=
    ((Quaternion.continuous_imI.comp hci).mul (Quaternion.continuous_imI.comp hci)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_imJ : Integrable (fun g : qTop => (g : ℍ).imJ * (g : ℍ).imJ) μ :=
    ((Quaternion.continuous_imJ.comp hci).mul (Quaternion.continuous_imJ.comp hci)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_imK : Integrable (fun g : qTop => (g : ℍ).imK * (g : ℍ).imK) μ :=
    ((Quaternion.continuous_imK.comp hci).mul (Quaternion.continuous_imK.comp hci)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ g : qTop, (((g : ℍ).re * (g : ℍ).re + (g : ℍ).imI * (g : ℍ).imI) +
      ((g : ℍ).imJ * (g : ℍ).imJ + (g : ℍ).imK * (g : ℍ).imK)) ∂μ = 1 := by
    have h1 : ∀ g : qTop, ((g : ℍ).re * (g : ℍ).re + (g : ℍ).imI * (g : ℍ).imI) +
        ((g : ℍ).imJ * (g : ℍ).imJ + (g : ℍ).imK * (g : ℍ).imK) = (1 : ℝ) := by
      intro g
      have hn := QGroup.normSq_coe g
      rw [Quaternion.normSq_def'] at hn
      nlinarith
    simp_rw [h1]
    simp [μ]
  have h12 : Integrable (fun g : qTop => (g : ℍ).re * (g : ℍ).re + (g : ℍ).imI * (g : ℍ).imI) μ :=
    hint_re.add hint_imI
  have h34 : Integrable (fun g : qTop => (g : ℍ).imJ * (g : ℍ).imJ + (g : ℍ).imK * (g : ℍ).imK) μ :=
    hint_imJ.add hint_imK
  rw [integral_add h12 h34, integral_add hint_re hint_imI, integral_add hint_imJ hint_imK,
      hI, hJ, hK] at hsum
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma qTop_cov (x : ℍ) :
    (∫ g : qTop, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂(QGroup.haar qTop)) = (4⁻¹ : ℝ) • x := by
  let μ := QGroup.haar qTop
  have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
  have hcfn : Continuous (fun g : qTop => ⟪(g : ℍ), x⟫ • (g : ℍ)) :=
    Continuous.smul (f := fun g : qTop => ⟪(g : ℍ), x⟫) (g := fun g : qTop => (g : ℍ))
      (continuous_inner.comp (hci.prodMk continuous_const)) hci
  have hint_fn : Integrable (fun g : qTop => ⟪(g : ℍ), x⟫ • (g : ℍ)) μ :=
    hcfn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoord : ∀ (L : ℍ →L[ℝ] ℝ),
      L (∫ g : qTop, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂μ) = ∫ g : qTop, ⟪(g : ℍ), x⟫ * L (g : ℍ) ∂μ := by
    intro L
    rw [← L.integral_comp_comm hint_fn]
    congr 1; ext g; simp [smul_eq_mul]
  obtain ⟨hre, himI, himJ, himK⟩ := qTop_diag_eq
  have hab : ∫ g : qTop, (g : ℍ).re * (g : ℍ).imI ∂μ = 0 :=
    qTop_left_flip_zero qI _ fun g => by rw [qTop_mul_qI]; dsimp; ring
  have hcd : ∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imK ∂μ = 0 :=
    qTop_left_flip_zero qI _ fun g => by rw [qTop_mul_qI]; dsimp; ring
  have hac : ∫ g : qTop, (g : ℍ).re * (g : ℍ).imJ ∂μ = 0 :=
    qTop_left_flip_zero qJ _ fun g => by rw [qTop_mul_qJ]; dsimp; ring
  have hbd : ∫ g : qTop, (g : ℍ).imI * (g : ℍ).imK ∂μ = 0 :=
    qTop_left_flip_zero qJ _ fun g => by rw [qTop_mul_qJ]; dsimp; ring
  have had : ∫ g : qTop, (g : ℍ).re * (g : ℍ).imK ∂μ = 0 :=
    qTop_left_flip_zero qK _ fun g => by rw [qTop_mul_qK]; dsimp; ring
  have hbc : ∫ g : qTop, (g : ℍ).imI * (g : ℍ).imJ ∂μ = 0 :=
    qTop_left_flip_zero qK _ fun g => by rw [qTop_mul_qK]; dsimp; ring
  have hint_prod : ∀ (a b : ℍ → ℝ), Continuous a → Continuous b →
      Integrable (fun g : qTop => a (g : ℍ) * b (g : ℍ)) μ := fun a b ha hb =>
    ((ha.comp hci).mul (hb.comp hci)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let hLre : ContinuousLinearMap (RingHom.id ℝ) ℍ ℝ :=
    { toFun := QuaternionAlgebra.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := Quaternion.continuous_re }
  let hLimI : ContinuousLinearMap (RingHom.id ℝ) ℍ ℝ :=
    { toFun := QuaternionAlgebra.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := Quaternion.continuous_imI }
  let hLimJ : ContinuousLinearMap (RingHom.id ℝ) ℍ ℝ :=
    { toFun := QuaternionAlgebra.imJ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := Quaternion.continuous_imJ }
  let hLimK : ContinuousLinearMap (RingHom.id ℝ) ℍ ℝ :=
    { toFun := QuaternionAlgebra.imK, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := Quaternion.continuous_imK }
  have h_eval : ∀ (L : ℍ →L[ℝ] ℝ) (hL : Continuous L),
      ∫ g : qTop, ⟪(g : ℍ), x⟫ * L (g : ℍ) ∂μ =
        x.re * (∫ g : qTop, (g : ℍ).re * L (g : ℍ) ∂μ) +
        x.imI * (∫ g : qTop, (g : ℍ).imI * L (g : ℍ) ∂μ) +
        x.imJ * (∫ g : qTop, (g : ℍ).imJ * L (g : ℍ) ∂μ) +
        x.imK * (∫ g : qTop, (g : ℍ).imK * L (g : ℍ) ∂μ) := by
    intro L hL
    have heq : (fun g : qTop => ⟪(g : ℍ), x⟫ * L (g : ℍ)) =
        fun g : qTop =>
          (x.re * ((g : ℍ).re * L (g : ℍ)) + x.imI * ((g : ℍ).imI * L (g : ℍ))) +
          (x.imJ * ((g : ℍ).imJ * L (g : ℍ)) + x.imK * ((g : ℍ).imK * L (g : ℍ))) := by
      ext g; rw [quat_inner_eq]; ring
    rw [heq]
    have i1 := (hint_prod _ _ Quaternion.continuous_re hL).const_mul x.re
    have i2 := (hint_prod _ _ Quaternion.continuous_imI hL).const_mul x.imI
    have i3 := (hint_prod _ _ Quaternion.continuous_imJ hL).const_mul x.imJ
    have i4 := (hint_prod _ _ Quaternion.continuous_imK hL).const_mul x.imK
    have i12 : Integrable (fun g : qTop => x.re * ((g : ℍ).re * L (g : ℍ)) + x.imI * ((g : ℍ).imI * L (g : ℍ))) μ :=
      i1.add i2
    have i34 : Integrable (fun g : qTop => x.imJ * ((g : ℍ).imJ * L (g : ℍ)) + x.imK * ((g : ℍ).imK * L (g : ℍ))) μ :=
      i3.add i4
    rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  ext
  · change hLre (∫ g : qTop, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂μ) = 4⁻¹ * x.re
    rw [hcoord hLre, h_eval hLre Quaternion.continuous_re]
    change x.re * (∫ g : qTop, (g : ℍ).re * (g : ℍ).re ∂μ) +
      x.imI * (∫ g : qTop, (g : ℍ).imI * (g : ℍ).re ∂μ) +
      x.imJ * (∫ g : qTop, (g : ℍ).imJ * (g : ℍ).re ∂μ) +
      x.imK * (∫ g : qTop, (g : ℍ).imK * (g : ℍ).re ∂μ) = 4⁻¹ * x.re
    have hab' : ∫ g : qTop, (g : ℍ).imI * (g : ℍ).re ∂μ = 0 := by simpa [mul_comm] using hab
    have hac' : ∫ g : qTop, (g : ℍ).imJ * (g : ℍ).re ∂μ = 0 := by simpa [mul_comm] using hac
    have had' : ∫ g : qTop, (g : ℍ).imK * (g : ℍ).re ∂μ = 0 := by simpa [mul_comm] using had
    rw [hre, hab', hac', had']; ring
  · change hLimI (∫ g : qTop, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂μ) = 4⁻¹ * x.imI
    rw [hcoord hLimI, h_eval hLimI Quaternion.continuous_imI]
    change x.re * (∫ g : qTop, (g : ℍ).re * (g : ℍ).imI ∂μ) +
      x.imI * (∫ g : qTop, (g : ℍ).imI * (g : ℍ).imI ∂μ) +
      x.imJ * (∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imI ∂μ) +
      x.imK * (∫ g : qTop, (g : ℍ).imK * (g : ℍ).imI ∂μ) = 4⁻¹ * x.imI
    have hbc' : ∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imI ∂μ = 0 := by simpa [mul_comm] using hbc
    have hbd' : ∫ g : qTop, (g : ℍ).imK * (g : ℍ).imI ∂μ = 0 := by simpa [mul_comm] using hbd
    rw [hab, himI, hbc', hbd']; ring
  · change hLimJ (∫ g : qTop, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂μ) = 4⁻¹ * x.imJ
    rw [hcoord hLimJ, h_eval hLimJ Quaternion.continuous_imJ]
    change x.re * (∫ g : qTop, (g : ℍ).re * (g : ℍ).imJ ∂μ) +
      x.imI * (∫ g : qTop, (g : ℍ).imI * (g : ℍ).imJ ∂μ) +
      x.imJ * (∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imJ ∂μ) +
      x.imK * (∫ g : qTop, (g : ℍ).imK * (g : ℍ).imJ ∂μ) = 4⁻¹ * x.imJ
    have hcd' : ∫ g : qTop, (g : ℍ).imK * (g : ℍ).imJ ∂μ = 0 := by simpa [mul_comm] using hcd
    rw [hac, hbc, himJ, hcd']; ring
  · change hLimK (∫ g : qTop, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂μ) = 4⁻¹ * x.imK
    rw [hcoord hLimK, h_eval hLimK Quaternion.continuous_imK]
    change x.re * (∫ g : qTop, (g : ℍ).re * (g : ℍ).imK ∂μ) +
      x.imI * (∫ g : qTop, (g : ℍ).imI * (g : ℍ).imK ∂μ) +
      x.imJ * (∫ g : qTop, (g : ℍ).imJ * (g : ℍ).imK ∂μ) +
      x.imK * (∫ g : qTop, (g : ℍ).imK * (g : ℍ).imK ∂μ) = 4⁻¹ * x.imK
    rw [had, hbd, hcd, himK]; ring

private lemma exists_orth_unit (v : ℍ) : ∃ w : ℍ, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  by_cases h1 : v.re ≠ 0 ∨ v.imI ≠ 0
  · let w' : ℍ := ⟨-v.imI, v.re, 0, 0⟩
    have hw' : w' ≠ 0 := by
      intro h0
      have hre : -v.imI = 0 := congrArg QuaternionAlgebra.re h0
      have him : v.re = 0 := congrArg QuaternionAlgebra.imI h0
      rcases h1 with ha | hb
      · exact ha him
      · exact hb (neg_eq_zero.mp hre)
    refine ⟨‖w'‖⁻¹ • w', ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')]
    · rw [inner_smul_right, quat_inner_eq]
      dsimp [w']
      ring
  · have hre0 : v.re = 0 := by
      by_contra hne; exact h1 (Or.inl hne)
    refine ⟨(1 : ℍ), by simp, ?_⟩
    rw [quat_inner_eq, hre0]
    simp

private lemma qTop_sum (x : ℍ) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : Fin n → qTop, ∑ i, (g i : ℍ) = x := by
  let m : ℕ := Nat.ceil (‖x‖ / 2) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hceil : ‖x‖ / 2 ≤ m := by
    have h1 : ‖x‖ / 2 ≤ (Nat.ceil (‖x‖ / 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (‖x‖ / 2) : ℝ) ≤ m := by exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  let v : ℍ := (m : ℝ)⁻¹ • x
  let h : ℍ := (2 : ℝ)⁻¹ • v
  have hh_norm : ‖h‖ ≤ 1 := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    have : (2 : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ‖x‖) = (‖x‖ / 2) / m := by ring
    rw [this, div_le_one hm_real]
    exact hceil
  obtain ⟨w, hw_norm, hw_orth⟩ := exists_orth_unit h
  let r : ℝ := Real.sqrt (1 - ‖h‖ ^ 2)
  have hr_sq : r ^ 2 = 1 - ‖h‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg h, hh_norm])
  let u1 : ℍ := h + r • w
  let u2 : ℍ := h - r • w
  have hu1 : ‖u1‖ = 1 := by
    have hsq : ‖u1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul r w, Real.norm_of_nonneg (show 0 ≤ r from Real.sqrt_nonneg _), hw_norm,
          mul_one, inner_smul_right, hw_orth, mul_zero, mul_zero, add_zero, hr_sq]
      ring
    nlinarith [norm_nonneg u1]
  have hu2 : ‖u2‖ = 1 := by
    have hsq : ‖u2‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul r w, Real.norm_of_nonneg (show 0 ≤ r from Real.sqrt_nonneg _), hw_norm,
          mul_one, inner_smul_right, hw_orth, mul_zero, mul_zero, sub_zero, hr_sq]
      ring
    nlinarith [norm_nonneg u2]
  let g1 : qTop := ⟨u1, hu1⟩
  let g2 : qTop := ⟨u2, hu2⟩
  refine ⟨2 * m, by omega, fun i => if i.val < m then g1 else g2, ?_⟩
  have hsum : (∑ i : Fin (2 * m), (if i.val < m then u1 else u2)) = (m : ℝ) • (u1 + u2) := by
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      (finSumFinEquiv).trans (finCongr (by omega))
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_sum_type]
    have hL : ∀ j : Fin m, (e (Sum.inl j)).val < m := fun j => by
      simp [e, finSumFinEquiv]
    have hR : ∀ j : Fin m, ¬ (e (Sum.inr j)).val < m := fun j => by
      simp [e, finSumFinEquiv]
    simp_rw [if_pos (hL _), if_neg (hR _)]
    simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_add]
  have hcoe : (∑ i : Fin (2 * m), ((if i.val < m then g1 else g2 : qTop) : ℍ)) =
      ∑ i : Fin (2 * m), (if i.val < m then u1 else u2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [hcoe]
  rw [hsum]
  have huv : u1 + u2 = v := by
    ext <;> simp [u1, u2, h] <;> ring
  rw [huv]
  simp only [v, smul_smul, mul_inv_cancel₀ hm_real.ne', one_smul]

theorem qTop_full : qTop.Full where
  neg_one_mem := by change ‖(-1 : ℍ)‖ = 1; simp
  integral_coe := qTop_integral_coe
  cov := qTop_cov
  sum := qTop_sum

/-! ### Packet integral recovery and quadratic harmonic discriminator on `qTop` -/

private lemma kappa_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z qTop → E} (hf : Integrable f (kappa qTop)) :
    ∫ z : Z qTop, f z ∂(kappa qTop) =
      ∫ t : ℝ, ∫ g : qTop, f ⟨t, g⟩ ∂(QGroup.haar qTop) := by
  have he : MeasurableEmbedding (Z.equivProd (G := qTop)).symm :=
    (Z.equivProd (G := qTop)).symm.toHomeomorph.measurableEmbedding
  have hf' : Integrable (fun p : ℝ × qTop => f ((Z.equivProd (G := qTop)).symm p))
      ((volume : Measure ℝ).prod (QGroup.haar qTop)) :=
    (he.integrable_map_iff).mp hf
  unfold kappa
  rw [he.integral_map]
  exact integral_prod _ hf'

private lemma qTop_integral_inner (x : ℍ) :
    ∫ g : qTop, ⟪(g : ℍ), x⟫ ∂(QGroup.haar qTop) = 0 := by
  have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
  have hint : Integrable (fun g : qTop => (g : ℍ)) (QGroup.haar qTop) :=
    hci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_inner (𝕜 := ℝ) (μ := QGroup.haar qTop) hint x
  rw [qTop_integral_coe, inner_zero_right] at h
  have hcomm : (fun g : qTop => ⟪(g : ℍ), x⟫) = fun g : qTop => ⟪x, (g : ℍ)⟫ :=
    funext fun g => real_inner_comm x (g : ℍ)
  rw [hcomm, h]

private lemma integral_Ioo_exp_neg_half {a b : ℝ} (hab : a < b) :
    ∫ t in Set.Ioo a b, Real.exp (-t / 2) = 2 * (Real.exp (-a / 2) - Real.exp (-b / 2)) := by
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => -2 * Real.exp (-s / 2)) (Real.exp (-t / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t :=
      ((hasDerivAt_id t).neg.div_const 2)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / 2)) (Real.exp (-t / 2) * (-1 / 2)) t :=
      h1.exp
    convert h2.const_mul (-2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_neg.div_const 2)).intervalIntegrable a b)]
  ring

private lemma integral_Ioo_exp_pos_half {a b : ℝ} (hab : a < b) :
    ∫ t in Set.Ioo a b, Real.exp (t / 2) = 2 * (Real.exp (b / 2) - Real.exp (a / 2)) := by
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => 2 * Real.exp (s / 2)) (Real.exp (t / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t :=
      (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t :=
      h1.exp
    convert h2.const_mul 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).intervalIntegrable a b)]
  ring

private lemma wave_profile_mass (u : Wave) : (u.profile qTop).mass = u.mass := by
  unfold Profile.mass
  rw [kappa_integral_eq (u.profile qTop).integrable]
  have hinner : ∀ t : ℝ,
      ∫ g : qTop, (u.profile qTop) ⟨t, g⟩ ∂(QGroup.haar qTop) =
        (Set.Ioo u.left u.right).indicator (fun s => Real.exp (-s / 2) * u.b / u.L) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo u.left u.right
    · rw [indicator_of_mem ht]
      have hfun : (fun g : qTop => (u.profile qTop) ⟨t, g⟩) =
          fun g : qTop => (Real.exp (-t / 2) / u.L) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) := by
        ext g
        change (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩ = _
        rw [indicator_of_mem (show (⟨t, g⟩ : Z qTop) ∈ Z.t ⁻¹' u.I from ht)]
        unfold Wave.density Wave.harmonic
        ring
      rw [hfun, integral_const_mul]
      have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
      have hint1 : Integrable (fun _ : qTop => u.b) (QGroup.haar qTop) := integrable_const _
      have hint2 : Integrable (fun g : qTop => 4 * ⟪(g : ℍ), u.q⟫) (QGroup.haar qTop) :=
        ((continuous_inner.comp (hci.prodMk continuous_const)).const_mul 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint1 hint2, integral_const, integral_const_mul, qTop_integral_inner]
      simp [smul_eq_mul]
      ring
    · rw [indicator_of_notMem ht]
      have hfun : (fun g : qTop => (u.profile qTop) ⟨t, g⟩) = fun _ => 0 := by
        ext g
        change (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩ = 0
        exact indicator_of_notMem (show (⟨t, g⟩ : Z qTop) ∉ Z.t ⁻¹' u.I from ht) _
      rw [hfun, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator isOpen_Ioo.measurableSet]
  have hfac : (fun s : ℝ => Real.exp (-s / 2) * u.b / u.L) =
      fun s => (u.b / u.L) * Real.exp (-s / 2) := by ext s; ring
  rw [hfac, integral_const_mul, integral_Ioo_exp_neg_half (by linarith [u.len])]
  unfold Wave.mass
  ring

private lemma wave_profile_comass (u : Wave) : (u.profile qTop).comass = u.comass := by
  unfold Profile.comass
  rw [kappa_integral_eq (u.profile qTop).integrable_R]
  have hinner : ∀ t : ℝ,
      ∫ g : qTop, (⟨t, g⟩ : Z qTop).R * (u.profile qTop) ⟨t, g⟩ ∂(QGroup.haar qTop) =
        (Set.Ioo u.left u.right).indicator (fun s => Real.exp (s / 2) * u.b / u.L) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo u.left u.right
    · rw [indicator_of_mem ht]
      have hfun : (fun g : qTop => (⟨t, g⟩ : Z qTop).R * (u.profile qTop) ⟨t, g⟩) =
          fun g : qTop => (Real.exp (t / 2) / u.L) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) := by
        ext g
        change Real.exp t * (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩ = _
        rw [indicator_of_mem (show (⟨t, g⟩ : Z qTop) ∈ Z.t ⁻¹' u.I from ht)]
        unfold Wave.density Wave.harmonic
        have hexp : Real.exp t * Real.exp (-t / 2) = Real.exp (t / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp t * (Real.exp (-t / 2) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L)
            = (Real.exp t * Real.exp (-t / 2)) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L := by ring
          _ = Real.exp (t / 2) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L := by rw [hexp]
          _ = Real.exp (t / 2) / u.L * (u.b + 4 * ⟪(g : ℍ), u.q⟫) := by ring
      rw [hfun, integral_const_mul]
      have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
      have hint1 : Integrable (fun _ : qTop => u.b) (QGroup.haar qTop) := integrable_const _
      have hint2 : Integrable (fun g : qTop => 4 * ⟪(g : ℍ), u.q⟫) (QGroup.haar qTop) :=
        ((continuous_inner.comp (hci.prodMk continuous_const)).const_mul 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint1 hint2, integral_const, integral_const_mul, qTop_integral_inner]
      simp [smul_eq_mul]
      ring
    · rw [indicator_of_notMem ht]
      have hfun : (fun g : qTop => (⟨t, g⟩ : Z qTop).R * (u.profile qTop) ⟨t, g⟩) = fun _ => 0 := by
        ext g
        change Real.exp t * (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩ = 0
        rw [indicator_of_notMem (show (⟨t, g⟩ : Z qTop) ∉ Z.t ⁻¹' u.I from ht), mul_zero]
      rw [hfun, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator isOpen_Ioo.measurableSet]
  have hfac : (fun s : ℝ => Real.exp (s / 2) * u.b / u.L) =
      fun s => (u.b / u.L) * Real.exp (s / 2) := by ext s; ring
  rw [hfac, integral_const_mul, integral_Ioo_exp_pos_half (by linarith [u.len])]
  change (u.b / u.L) * (2 * (Real.exp (u.right / 2) - Real.exp (u.left / 2))) =
    2 * (Real.exp (-(-u.right) / 2) - Real.exp (-(-u.left) / 2)) * u.b / (-u.left - -u.right)
  have hL : -u.left - -u.right = u.L := by unfold Wave.L; ring
  rw [hL, neg_neg, neg_neg]
  ring

def quatMom (P : Profile qTop) : ℍ :=
  ∫ z : Z qTop, (Real.exp (z.t / 2) * P z) • (z.g : ℍ) ∂(kappa qTop)

private lemma integrable_quatMom (P : Profile qTop) :
    Integrable (fun z : Z qTop => (Real.exp (z.t / 2) * P z) • (z.g : ℍ)) (kappa qTop) := by
  let Q : Profile qTop :=
    P.weight (fun z => Real.exp (z.t / 2))
      (Real.continuous_exp.comp (Conjectures.Bsd.SeedC07.Z.continuous_t.div_const 2))
      (fun z => (Real.exp_pos _).le)
  have hQ : Integrable Q (kappa qTop) := Q.integrable
  refine hQ.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact (Q.measurable.smul
      (continuous_subtype_val.comp Conjectures.Bsd.SeedC07.Z.continuous_g).measurable).aestronglyMeasurable
  · rw [norm_smul, QGroup.norm_coe, mul_one]
    exact le_of_eq (Real.norm_of_nonneg (Q.nonneg z))

private lemma quatMom_add (P Q : Profile qTop) :
    quatMom (P + Q) = quatMom P + quatMom Q := by
  unfold quatMom
  have h : (fun z : Z qTop => (Real.exp (z.t / 2) * (P + Q) z) • (z.g : ℍ)) =
      fun z => (Real.exp (z.t / 2) * P z) • (z.g : ℍ) + (Real.exp (z.t / 2) * Q z) • (z.g : ℍ) := by
    funext z
    show (Real.exp (z.t / 2) * (P z + Q z)) • (z.g : ℍ) = _
    rw [mul_add, add_smul]
  rw [h, integral_add (integrable_quatMom P) (integrable_quatMom Q)]

private lemma quatMom_zero : quatMom 0 = 0 := by
  unfold quatMom
  simp

private lemma wave_profile_quatMom (u : Wave) : quatMom (u.profile qTop) = u.q := by
  unfold quatMom
  rw [kappa_integral_eq (integrable_quatMom (u.profile qTop))]
  have hL_pos : 0 < u.L := by unfold Wave.L; linarith [u.len]
  have hinner : ∀ t : ℝ,
      ∫ g : qTop, (Real.exp (t / 2) * (u.profile qTop) ⟨t, g⟩) • (g : ℍ) ∂(QGroup.haar qTop) =
        (Set.Ioo u.left u.right).indicator (fun _ => u.L⁻¹ • u.q) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo u.left u.right
    · rw [indicator_of_mem ht]
      have hfun : (fun g : qTop => (Real.exp (t / 2) * (u.profile qTop) ⟨t, g⟩) • (g : ℍ)) =
          fun g : qTop => u.L⁻¹ • (u.b • (g : ℍ) + (4 : ℝ) • (⟪(g : ℍ), u.q⟫ • (g : ℍ))) := by
        funext g
        change (Real.exp (t / 2) * (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩) • (g : ℍ) = _
        rw [indicator_of_mem (show (⟨t, g⟩ : Z qTop) ∈ Z.t ⁻¹' u.I from ht)]
        unfold Wave.density Wave.harmonic
        have hexp : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
          rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
        have hc : Real.exp (t / 2) * (Real.exp (-t / 2) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L) =
            u.L⁻¹ * (u.b + 4 * ⟪(g : ℍ), u.q⟫) := by
          calc Real.exp (t / 2) * (Real.exp (-t / 2) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L)
              = (Real.exp (t / 2) * Real.exp (-t / 2)) * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L := by ring
            _ = 1 * (u.b + 4 * ⟪(g : ℍ), u.q⟫) / u.L := by rw [hexp]
            _ = u.L⁻¹ * (u.b + 4 * ⟪(g : ℍ), u.q⟫) := by ring
        rw [hc, mul_smul, add_smul, mul_smul]
      rw [hfun, integral_smul]
      have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
      have hc1 : Continuous (fun g : qTop => u.b • (g : ℍ)) :=
        Continuous.smul (f := fun _ : qTop => u.b) continuous_const hci
      have hint1 : Integrable (fun g : qTop => u.b • (g : ℍ)) (QGroup.haar qTop) :=
        hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hc2 : Continuous (fun g : qTop => (4 : ℝ) • (⟪(g : ℍ), u.q⟫ • (g : ℍ))) :=
        Continuous.smul (f := fun _ : qTop => (4 : ℝ)) continuous_const
          (Continuous.smul (f := fun g : qTop => ⟪(g : ℍ), u.q⟫)
            (continuous_inner.comp (hci.prodMk continuous_const)) hci)
      have hint2 : Integrable (fun g : qTop => (4 : ℝ) • (⟪(g : ℍ), u.q⟫ • (g : ℍ))) (QGroup.haar qTop) :=
        hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint1 hint2, integral_smul, integral_smul, qTop_integral_coe, qTop_cov]
      simp [smul_smul]
    · rw [indicator_of_notMem ht]
      have hfun : (fun g : qTop => (Real.exp (t / 2) * (u.profile qTop) ⟨t, g⟩) • (g : ℍ)) =
          fun _ => 0 := by
        funext g
        change (Real.exp (t / 2) * (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩) • (g : ℍ) = 0
        rw [indicator_of_notMem (show (⟨t, g⟩ : Z qTop) ∉ Z.t ⁻¹' u.I from ht), mul_zero, zero_smul]
      rw [hfun, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator isOpen_Ioo.measurableSet, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [u.len])]
  change u.L • (u.L⁻¹ • u.q) = u.q
  rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]

def quadKern (g : qTop) : ℝ := (g : ℍ).re * (g : ℍ).re - (g : ℍ).imI * (g : ℍ).imI

def badDisc (P : Profile qTop) : ℝ :=
  ∫ z : Z qTop, quadKern z.g * P z ∂(kappa qTop)

private lemma quadKern_abs_le_one (g : qTop) : |quadKern g| ≤ 1 := by
  have hn := QGroup.normSq_coe g
  rw [Quaternion.normSq_def'] at hn
  unfold quadKern
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g : ℍ).re, sq_nonneg (g : ℍ).imI,
    sq_nonneg (g : ℍ).imJ, sq_nonneg (g : ℍ).imK]

private lemma integrable_badDisc (P : Profile qTop) :
    Integrable (fun z : Z qTop => quadKern z.g * P z) (kappa qTop) := by
  have hcg : Continuous (fun z : Z qTop => quadKern z.g) := by
    have hc : Continuous (fun z : Z qTop => (z.g : ℍ)) :=
      continuous_subtype_val.comp Conjectures.Bsd.SeedC07.Z.continuous_g
    exact ((Quaternion.continuous_re.comp hc).mul (Quaternion.continuous_re.comp hc)).sub
      ((Quaternion.continuous_imI.comp hc).mul (Quaternion.continuous_imI.comp hc))
  refine P.integrable.mono' (hcg.measurable.mul P.measurable).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg z)]
  have h1 := quadKern_abs_le_one z.g
  nlinarith [P.nonneg z, abs_nonneg (quadKern z.g)]

private lemma badDisc_add (P Q : Profile qTop) : badDisc (P + Q) = badDisc P + badDisc Q := by
  unfold badDisc
  have h : (fun z : Z qTop => quadKern z.g * (P + Q) z) =
      fun z => quadKern z.g * P z + quadKern z.g * Q z := by
    ext z; change quadKern z.g * (P z + Q z) = _; ring
  rw [h, integral_add (integrable_badDisc P) (integrable_badDisc Q)]

private lemma badDisc_zero : badDisc 0 = 0 := by
  unfold badDisc; simp

private lemma wave_profile_badDisc (u : Wave) : badDisc (u.profile qTop) = 0 := by
  unfold badDisc
  rw [kappa_integral_eq (integrable_badDisc (u.profile qTop))]
  have hinner : ∀ t : ℝ,
      ∫ g : qTop, quadKern g * (u.profile qTop) ⟨t, g⟩ ∂(QGroup.haar qTop) = 0 := by
    intro t
    by_cases ht : t ∈ Set.Ioo u.left u.right
    · have hfun : (fun g : qTop => quadKern g * (u.profile qTop) ⟨t, g⟩) =
          fun g : qTop => (Real.exp (-t / 2) / u.L) * (u.b * quadKern g + 4 * (quadKern g * ⟪(g : ℍ), u.q⟫)) := by
        ext g
        change quadKern g * (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩ = _
        rw [indicator_of_mem (show (⟨t, g⟩ : Z qTop) ∈ Z.t ⁻¹' u.I from ht)]
        unfold Wave.density Wave.harmonic
        ring
      rw [hfun, integral_const_mul]
      have hci : Continuous (fun g : qTop => (g : ℍ)) := continuous_subtype_val
      have hck : Continuous quadKern :=
        ((Quaternion.continuous_re.comp hci).mul (Quaternion.continuous_re.comp hci)).sub
          ((Quaternion.continuous_imI.comp hci).mul (Quaternion.continuous_imI.comp hci))
      have hint1 : Integrable (fun g : qTop => u.b * quadKern g) (QGroup.haar qTop) :=
        (hck.const_mul u.b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun g : qTop => 4 * (quadKern g * ⟪(g : ℍ), u.q⟫)) (QGroup.haar qTop) :=
        ((hck.mul (continuous_inner.comp (hci.prodMk continuous_const))).const_mul 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hq0 : ∫ g : qTop, quadKern g ∂(QGroup.haar qTop) = 0 := by
        obtain ⟨hre, himI, _, _⟩ := qTop_diag_eq
        have hr : Integrable (fun g : qTop => (g : ℍ).re * (g : ℍ).re) (QGroup.haar qTop) :=
          ((Quaternion.continuous_re.comp hci).mul (Quaternion.continuous_re.comp hci)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi : Integrable (fun g : qTop => (g : ℍ).imI * (g : ℍ).imI) (QGroup.haar qTop) :=
          ((Quaternion.continuous_imI.comp hci).mul (Quaternion.continuous_imI.comp hci)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        unfold quadKern
        rw [integral_sub hr hi, hre, himI, sub_self]
      have hq1 : ∫ g : qTop, quadKern g * ⟪(g : ℍ), u.q⟫ ∂(QGroup.haar qTop) = 0 := by
        refine qTop_left_flip_zero qNeg1 _ fun g => ?_
        have hng : ((qNeg1 * g : qTop) : ℍ) = -(g : ℍ) := by
          change (-1 : ℍ) * (g : ℍ) = -(g : ℍ); simp
        have hk : quadKern (qNeg1 * g) = quadKern g := by
          unfold quadKern; rw [hng]; simp
        rw [hk, hng, inner_neg_left, mul_neg]
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, hq0, hq1]
      ring
    · have hfun : (fun g : qTop => quadKern g * (u.profile qTop) ⟨t, g⟩) = fun _ => 0 := by
        ext g
        change quadKern g * (Z.t ⁻¹' u.I).indicator u.density ⟨t, g⟩ = 0
        rw [indicator_of_notMem (show (⟨t, g⟩ : Z qTop) ∉ Z.t ⁻¹' u.I from ht), mul_zero]
      rw [hfun, integral_zero]
  simp_rw [hinner]
  exact integral_zero _ _

private lemma profile_mass_add (P Q : Profile qTop) : (P + Q).mass = P.mass + Q.mass :=
  integral_add P.integrable Q.integrable

private lemma profile_mass_zero : (0 : Profile qTop).mass = 0 := by
  unfold Profile.mass; simp

private lemma profile_comass_add (P Q : Profile qTop) : (P + Q).comass = P.comass + Q.comass := by
  unfold Profile.comass
  have h : (fun z : Z qTop => z.R * (P + Q) z) = fun z => z.R * P z + z.R * Q z := by
    ext z; change z.R * (P z + Q z) = _; ring
  rw [h, integral_add P.integrable_R Q.integrable_R]

private lemma profile_comass_zero : (0 : Profile qTop).comass = 0 := by
  unfold Profile.comass; simp

private lemma packet_profile_mass (p : Packet) : (p.profile qTop).mass = p.mass := by
  refine Multiset.induction_on p profile_mass_zero fun u (s : Packet) ih => ?_
  have h1 : Packet.profile qTop (u ::ₘ s) = u.profile qTop + Packet.profile qTop s := by
    unfold Packet.profile Packet.fold; simp
  have h2 : Packet.mass (u ::ₘ s) = u.mass + Packet.mass s := by
    unfold Packet.mass Packet.fold; simp
  rw [h1, h2, profile_mass_add, wave_profile_mass, ih]

private lemma packet_profile_comass (p : Packet) : (p.profile qTop).comass = p.comass := by
  refine Multiset.induction_on p profile_comass_zero fun u (s : Packet) ih => ?_
  have h1 : Packet.profile qTop (u ::ₘ s) = u.profile qTop + Packet.profile qTop s := by
    unfold Packet.profile Packet.fold; simp
  have h2 : Packet.comass (u ::ₘ s) = u.comass + Packet.comass s := by
    unfold Packet.comass Packet.fold; simp
  rw [h1, h2, profile_comass_add, wave_profile_comass, ih]

private lemma packet_profile_quatMom (p : Packet) : quatMom (p.profile qTop) = p.q := by
  refine Multiset.induction_on p quatMom_zero fun u (s : Packet) ih => ?_
  have h1 : Packet.profile qTop (u ::ₘ s) = u.profile qTop + Packet.profile qTop s := by
    unfold Packet.profile Packet.fold; simp
  have h2 : Packet.q (u ::ₘ s) = u.q + Packet.q s := by
    unfold Packet.q Packet.fold; simp
  rw [h1, h2, quatMom_add, wave_profile_quatMom, ih]

private lemma packet_profile_badDisc (p : Packet) : badDisc (p.profile qTop) = 0 := by
  refine Multiset.induction_on p badDisc_zero fun u (s : Packet) ih => ?_
  have h1 : Packet.profile qTop (u ::ₘ s) = u.profile qTop + Packet.profile qTop s := by
    unfold Packet.profile Packet.fold; simp
  rw [h1, badDisc_add, wave_profile_badDisc, ih, add_zero]

/-! ### Non-packet Lsc profile `badProfile` with `0 < badDisc badProfile` -/

def badSet : Set (Z qTop) :=
  {z : Z qTop | 0 < z.t ∧ z.t < 1 ∧ (3 / 4 : ℝ) < (z.g : ℍ).re}

private lemma isOpen_badSet : IsOpen badSet := by
  have h1 : IsOpen {z : Z qTop | (0 : ℝ) < z.t} :=
    isOpen_lt continuous_const Conjectures.Bsd.SeedC07.Z.continuous_t
  have h2 : IsOpen {z : Z qTop | z.t < (1 : ℝ)} :=
    isOpen_lt Conjectures.Bsd.SeedC07.Z.continuous_t continuous_const
  have h3 : IsOpen {z : Z qTop | (3 / 4 : ℝ) < (z.g : ℍ).re} :=
    isOpen_lt continuous_const
      (Quaternion.continuous_re.comp
        (continuous_subtype_val.comp Conjectures.Bsd.SeedC07.Z.continuous_g))
  exact h1.inter (h2.inter h3)

def badProfile : Profile qTop where
  toFun := badSet.indicator (fun _ => (1 : ℝ))
  nonneg _ := indicator_nonneg (fun _ _ => zero_le_one) _
  measurable := measurable_const.indicator isOpen_badSet.measurableSet
  bddAbove := Profile.bddAbove_of_le 1 fun z => by
    by_cases hz : z ∈ badSet
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; exact zero_le_one
  hasCompactSupport := by
    have hcmp : IsCompact (Z.t (G := qTop) ⁻¹' Set.Icc 0 1) := by
      have he : Z.t (G := qTop) ⁻¹' Set.Icc 0 1 =
          (Conjectures.Bsd.SeedC07.Z.equivProd (G := qTop)).symm ''
            (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set qTop)) := by
        ext z
        constructor
        · intro hz; exact ⟨(z.t, z.g), ⟨hz, Set.mem_univ _⟩, rfl⟩
        · rintro ⟨⟨t, g⟩, ⟨ht, _⟩, rfl⟩; exact ht
      rw [he]
      exact (isCompact_Icc.prod isCompact_univ).image
        (Conjectures.Bsd.SeedC07.Z.equivProd (G := qTop)).symm.continuous
    refine .of_support_subset_isCompact hcmp ?_
    refine support_indicator_subset.trans ?_
    intro z hz
    exact ⟨hz.1.le, hz.2.1.le⟩

private lemma badProfile_lsc : badProfile.Lsc := by
  intro z y hy
  by_cases hy0 : y < 0
  · exact Filter.Eventually.of_forall fun z' => hy0.trans_le (badProfile.nonneg z')
  · have hz : z ∈ badSet := by
      by_contra hnot
      have h0 : badProfile z = 0 := indicator_of_notMem hnot (fun _ => (1 : ℝ))
      linarith
    have hy1 : y < 1 := by
      have h1 : badProfile z = 1 := indicator_of_mem hz (fun _ => (1 : ℝ))
      linarith
    filter_upwards [isOpen_badSet.mem_nhds hz] with z' hz'
    have h1 : badProfile z' = 1 := indicator_of_mem hz' (fun _ => (1 : ℝ))
    linarith

private lemma badProfile_mass_bounds : 0 < badProfile.mass ∧ badProfile.mass ≤ 1 := by
  unfold Profile.mass
  rw [kappa_integral_eq badProfile.integrable]
  let S : Set qTop := {g : qTop | (3 / 4 : ℝ) < (g : ℍ).re}
  have hS_open : IsOpen S :=
    isOpen_lt continuous_const (Quaternion.continuous_re.comp continuous_subtype_val)
  have hinner : ∀ t : ℝ,
      ∫ g : qTop, badProfile ⟨t, g⟩ ∂(QGroup.haar qTop) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ => (QGroup.haar qTop).real S) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      have hfun : (fun g : qTop => badProfile ⟨t, g⟩) = S.indicator (fun _ => (1 : ℝ)) := by
        ext g
        by_cases hg : g ∈ S
        · have hmem : (⟨t, g⟩ : Z qTop) ∈ badSet := ⟨ht.1, ht.2, hg⟩
          change badSet.indicator (fun _ => (1 : ℝ)) ⟨t, g⟩ = _
          rw [indicator_of_mem hmem, indicator_of_mem hg]
        · have hnot : (⟨t, g⟩ : Z qTop) ∉ badSet := fun h => hg h.2.2
          change badSet.indicator (fun _ => (1 : ℝ)) ⟨t, g⟩ = _
          rw [indicator_of_notMem hnot, indicator_of_notMem hg]
      rw [hfun, integral_indicator_const _ hS_open.measurableSet, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem ht]
      have hfun : (fun g : qTop => badProfile ⟨t, g⟩) = fun _ => 0 := by
        ext g
        have hnot : (⟨t, g⟩ : Z qTop) ∉ badSet := fun h => ht ⟨h.1, h.2.1⟩
        change badSet.indicator (fun _ => (1 : ℝ)) ⟨t, g⟩ = 0
        exact indicator_of_notMem hnot _
      rw [hfun, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator isOpen_Ioo.measurableSet, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  constructor
  · rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    exact (hS_open.measure_pos (QGroup.haar qTop) ⟨q1, by change (3 / 4 : ℝ) < 1; norm_num⟩).ne'
  · have hle : (QGroup.haar qTop).real S ≤ (QGroup.haar qTop).real Set.univ := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ S))
    simpa using hle

private lemma badDisc_badProfile_pos : 0 < badDisc badProfile := by
  have hm_pos : 0 < badProfile.mass := badProfile_mass_bounds.1
  have hle : (1 / 8 : ℝ) * badProfile.mass ≤ badDisc badProfile := by
    unfold badDisc Profile.mass
    rw [← integral_const_mul]
    refine integral_mono (badProfile.integrable.const_mul (1 / 8)) (integrable_badDisc badProfile)
      fun z => ?_
    by_cases hz : z ∈ badSet
    · have h1 : badProfile z = 1 := indicator_of_mem hz (fun _ => (1 : ℝ))
      rw [h1, mul_one, mul_one]
      have hre : (3 / 4 : ℝ) < (z.g : ℍ).re := hz.2.2
      have hn := QGroup.normSq_coe z.g
      rw [Quaternion.normSq_def'] at hn
      unfold quadKern
      nlinarith [sq_nonneg (z.g : ℍ).imJ, sq_nonneg (z.g : ℍ).imK]
    · have h0 : badProfile z = 0 := indicator_of_notMem hz (fun _ => (1 : ℝ))
      rw [h0, mul_zero, mul_zero]
  linarith

/-! ### Counterexample `badSky` -/

private lemma wave_profile_lsc (u : Wave) : (u.profile qTop).Lsc := by
  intro z y hy
  by_cases hy0 : y < 0
  · exact Filter.Eventually.of_forall fun z' => hy0.trans_le ((u.profile qTop).nonneg z')
  · have hz : z ∈ Z.t ⁻¹' u.I := by
      by_contra hnot
      have h0 : (u.profile qTop) z = 0 := indicator_of_notMem hnot _
      linarith
    have hcont : Continuous (u.density (G := qTop)) := by
      unfold Wave.density Wave.harmonic
      exact ((Real.continuous_exp.comp (Conjectures.Bsd.SeedC07.Z.continuous_t.neg.div_const 2)).mul
        (continuous_const.add (continuous_const.mul
          (continuous_inner.comp
            ((continuous_subtype_val.comp Conjectures.Bsd.SeedC07.Z.continuous_g).prodMk
              continuous_const))))).div_const _
    have hlt : y < u.density z := by
      have heq : (u.profile qTop) z = u.density z := indicator_of_mem hz _
      linarith
    have hopen : IsOpen (Z.t (G := qTop) ⁻¹' u.I) :=
      isOpen_Ioo.preimage Conjectures.Bsd.SeedC07.Z.continuous_t
    filter_upwards [hopen.mem_nhds hz, hcont.continuousAt.eventually (lt_mem_nhds hlt)] with z' hz' hdz'
    change (Z.t ⁻¹' u.I).indicator u.density z' > y
    rw [indicator_of_mem hz']
    exact hdz'

private lemma packet_profile_lsc (p : Packet) : (p.profile qTop).Lsc := by
  refine Multiset.induction_on p lowerSemicontinuous_const fun u (s : Packet) ih => ?_
  have h1 : Packet.profile qTop (u ::ₘ s) = u.profile qTop + Packet.profile qTop s := by
    unfold Packet.profile Packet.fold; simp
  rw [h1]
  exact (wave_profile_lsc u).add ih

def badPenalty : ℝ :=
  (badProfile.mass * badProfile.comass + ‖quatMom badProfile‖ ^ 2 + 1000) / badDisc badProfile

def badPrice (w : ℝ) (P : Profile qTop) : ℝ :=
  (w - P.mass) * P.comass + ‖quatMom P‖ ^ 2 - badPenalty * badDisc P

def badLayer (w : ℝ) (P Q : Profile qTop) : Measure ℝ :=
  if P.mass < Q.mass then
    ENNReal.ofReal (Q.mass - P.mass) •
      Measure.dirac ((badPrice w Q - badPrice w P) / (Q.mass - P.mass))
  else
    0

def badSky : Sky qTop 1 where
  vol {ι} _ _ k := let _ := Fintype.ofFinite ι; ∏ i : ι, max (k i) 0
  regular P := P.Lsc
  price := badPrice
  layer := badLayer
  C := 0

private lemma badSky_vol_eq {ι : Type} [Fintype ι] (E : ProfileEdges ι qTop) (k : ι → ℝ) :
    badSky.vol E k = ∏ i : ι, max (k i) 0 := by
  dsimp [badSky]
  exact congrArg (fun (inst : Fintype ι) => @Finset.prod ι ℝ _ (@Finset.univ ι inst) (fun i => max (k i) 0))
    (Subsingleton.elim _ _)

private lemma ae_eq_of_le_mass_eq {P Q : Profile qTop} (hle : P ≤ Q) (hm : P.mass = Q.mass) :
    (P : Z qTop → ℝ) =ᵐ[kappa qTop] (Q : Z qTop → ℝ) := by
  have hsub_nonneg : 0 ≤ᶠ[ae (kappa qTop)] (fun z => Q z - P z) :=
    Eventually.of_forall fun z => sub_nonneg.mpr (hle z)
  have hsub_int : Integrable (fun z => Q z - P z) (kappa qTop) := Q.integrable.sub P.integrable
  have hsub_zero : ∫ z, (Q z - P z) ∂(kappa qTop) = 0 := by
    rw [integral_sub Q.integrable P.integrable]
    change Q.mass - P.mass = 0
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).mp hsub_zero
  filter_upwards [hae] with z hz
  change Q z - P z = 0 at hz
  linarith

private lemma badSky_basic : badSky.Basic where
  full' := qTop_full
  pos' := zero_lt_one
  C_nonneg' := le_rfl
  nonneg {ι} _ _ k := by
    let _ := Fintype.ofFinite ι
    exact Finset.prod_nonneg fun _ _ => le_max_right _ _
  bound {ι} _ _ _ k := le_of_eq (badSky_vol_eq _ k)
  zero {ι} _ k := badSky_vol_eq _ k
  secant {ι} _ E _ k i {s} hs := by
    let _ := Fintype.ofFinite ι
    have hprod_eq : ∀ f : ι → ℝ,
        (∏ j : ι, max (f j) 0) = max (f i) 0 * ∏ j : {j : ι // j ≠ i}, max (f j.1) 0 := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ (fun j => max (f j) 0) (Finset.mem_univ i)]
      congr 1
      refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : ι // j ≠ i}))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro ⟨b, hb⟩ _; exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, rfl⟩
    have hA : badSky.vol E (k + atOne i s) =
        max (k i + s) 0 * badSky.vol (E.erase i) (verase k i) := by
      rw [badSky_vol_eq, hprod_eq, badSky_vol_eq]
      have hi : (k + atOne i s) i = k i + s := by simp [atOne]
      rw [hi]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : (k + atOne i s) j.1 = k j.1 := by simp [atOne, j.2]
      rw [hj]; rfl
    have hB : badSky.vol E k = max (k i) 0 * badSky.vol (E.erase i) (verase k i) := by
      rw [badSky_vol_eq, hprod_eq, badSky_vol_eq]
      rfl
    have hP_nonneg : 0 ≤ badSky.vol (E.erase i) (verase k i) := by
      rw [badSky_vol_eq]; exact Finset.prod_nonneg fun _ _ => le_max_right _ _
    rw [hA, hB, ← sub_mul]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr (max_le_max_right 0 (by linarith))) hP_nonneg
    · refine mul_le_mul_of_nonneg_right ?_ hP_nonneg
      have h1 : max (k i + s) 0 ≤ max (k i) 0 + s := by
        refine max_le ?_ ?_
        · linarith [le_max_left (k i) 0]
        · linarith [le_max_right (k i) 0]
      linarith
  convex {ι} _ E _ k i := by
    let _ := Fintype.ofFinite ι
    have hA : ∀ s : ℝ, badSky.vol E (k + atOne i s) =
        max (k i + s) 0 * (∏ j ∈ Finset.univ.erase i, max (k j) 0) := by
      intro s
      rw [badSky_vol_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : (k + atOne i s) i = k i + s := by simp [atOne]
      rw [hi]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [atOne, hne]
    have hc : 0 ≤ ∏ j ∈ Finset.univ.erase i, max (k j) 0 :=
      Finset.prod_nonneg fun _ _ => le_max_right _ _
    have hfn : (fun s : ℝ => badSky.vol E (k + atOne i s)) =
        fun s : ℝ => (∏ j ∈ Finset.univ.erase i, max (k j) 0) * max (k i + s) 0 := by
      ext s; rw [hA s, mul_comm]
    rw [hfn]
    refine ConvexOn.smul hc ?_
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    change max (k i + (a * x + b * y)) 0 ≤ a * max (k i + x) 0 + b * max (k i + y) 0
    have hlin : k i + (a * x + b * y) = a * (k i + x) + b * (k i + y) := by
      calc k i + (a * x + b * y) = (a + b) * k i + (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (k i + x) + b * (k i + y) := by ring
    rw [hlin]
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  reindex {ι κ} _ _ E _ f k := by
    let _ := Fintype.ofFinite ι
    let _ := Fintype.ofFinite κ
    rw [badSky_vol_eq, badSky_vol_eq]
    exact Equiv.prod_comp f (fun i => max (k i) 0)
  block {ι κ} _ _ E F _ _ k l := by
    let _ := Fintype.ofFinite ι
    let _ := Fintype.ofFinite κ
    rw [badSky_vol_eq, badSky_vol_eq, badSky_vol_eq]
    exact Fintype.prod_sum_type (fun z => max (Sum.elim k l z) 0)
  raw_le {ι} _ E F _ _ hle w := by
    let _ := Fintype.ofFinite ι
    change badSky.vol F (w - F.cost) ≤ badSky.vol E (w - E.cost)
    rw [badSky_vol_eq, badSky_vol_eq]
    have hpt : ∀ i : ι, max (w i - F.cost i) 0 ≤ max (w i - E.cost i) 0 := fun i => by
      refine max_le_max_right 0 ?_
      have hcost : E.cost i ≤ F.cost i := by
        unfold ProfileEdges.cost
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        exact Finset.sum_le_sum fun j _ => Profile.mass_mono (hle j i)
      linarith
    refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun a s ha ih => ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hpt a) ih (Finset.prod_nonneg fun i _ => le_max_right _ 0) (le_max_right _ 0)
  scale {ι} _ B k r := by
    change badSky.vol _ (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * badSky.vol _ k
    rw [badSky_vol_eq, badSky_vol_eq, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
  energy_est p {t} _ := by
    unfold Sky.energy
    change (badPrice (t + p.mass) (p.profile qTop) - t * p.comass) - (1 : ℕ) * ‖p.q‖ ^ 2 ∈
      Set.Icc 0 (0 * p.δ ^ 2)
    rw [badPrice, packet_profile_mass, packet_profile_comass, packet_profile_quatMom,
        packet_profile_badDisc]
    simp
  regular_lsc h := h
  regular_profile p := packet_profile_lsc p
  layer_law {P Q} _ _ hle {w} _ := by
    change IsFiniteMeasure (badLayer w P Q) ∧
      (badLayer w P Q).real Set.univ = Q.mass - P.mass ∧
      Integrable id (badLayer w P Q) ∧
      (∫ x, x ∂badLayer w P Q) = badPrice w Q - badPrice w P
    by_cases hlt : P.mass < Q.mass
    · rw [badLayer, if_pos hlt]
      have hsub : 0 < Q.mass - P.mass := sub_pos.mpr hlt
      refine ⟨⟨by simp [ENNReal.ofReal_lt_top]⟩, ?_, ?_, ?_⟩
      · simp [Measure.real_def, ENNReal.toReal_ofReal hsub.le]
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hsub.le, smul_eq_mul,
            mul_div_cancel₀ _ hsub.ne']
    · rw [badLayer, if_neg hlt]
      have hm : P.mass = Q.mass := le_antisymm (Profile.mass_mono hle) (not_lt.mp hlt)
      have hae := ae_eq_of_le_mass_eq hle hm
      have hcom : P.comass = Q.comass :=
        integral_congr_ae (hae.mono fun z hz => by dsimp; rw [hz])
      have hqm : quatMom P = quatMom Q :=
        integral_congr_ae (hae.mono fun z hz => by dsimp; rw [hz])
      have hbd : badDisc P = badDisc Q :=
        integral_congr_ae (hae.mono fun z hz => by dsimp; rw [hz])
      have hp : badPrice w Q = badPrice w P := by
        unfold badPrice; rw [hm, hcom, hqm, hbd]
      refine ⟨inferInstance, ?_, integrable_zero_measure, ?_⟩
      · simp [hm]
      · simp [hp]

theorem not_skyLawService_of_coh (W : Coh) [W.Core] : ¬ SkyLawService := by
  intro hSvc
  let L : WeaverSpec W qTop :=
    { cloth := fun _ => PEmpty
      masked := True
      ready := True
      shaded := True
      normal := True
      width := fun c => PEmpty.elim c
      secLen := fun c => PEmpty.elim c }
  have hLink : WeaverLink L badSky :=
    { normal := trivial
      ready := trivial
      shaded := trivial
      len_sec := fun c => PEmpty.elim c }
  have : badSky.Basic := badSky_basic
  have hLaws : badSky.Laws := hSvc.proveLaws hLink
  let E : ProfileEdges (Fin 1) qTop := ProfileEdges.zeroEdge
  let p0 : Fin 1 → Profile qTop := fun _ => 0
  let p1 : Fin 1 → Profile qTop := fun _ => badProfile
  let wv : Fin 1 → ℝ := fun _ => 1
  have hm_pos : 0 < badProfile.mass := badProfile_mass_bounds.1
  have hm_le : badProfile.mass ≤ 1 := badProfile_mass_bounds.2
  have hproj := hLaws.project (i := (0 : Fin 1)) E E
    (fun _ _ => lowerSemicontinuous_const)
    (fun _ _ => lowerSemicontinuous_const)
    (fun _ _ => by
      change LowerSemicontinuous (fun _ : Z qTop => (0 : ℝ) + 0)
      exact lowerSemicontinuous_const)
    (by
      unfold ProfileEdges.erase ProfileEdges.zeroEdge
      congr 1)
    p0 p1
    (fun _ => lowerSemicontinuous_const)
    badProfile_lsc
    (fun j hj => (hj (Fin.eq_zero j)).elim)
    (fun z => badProfile.nonneg z)
    (fun j hj => (hj (Fin.eq_zero j)).elim)
    wv (W := 2 * badProfile.mass) (by linarith)
  have hraw0 : badSky.raw (E.aug p0) (vaug wv (2 * badProfile.mass)) = 2 * badProfile.mass := by
    change badSky.vol (E.aug p0) (vaug wv (2 * badProfile.mass) - (E.aug p0).cost) = _
    rw [badSky_vol_eq, Fintype.prod_sum_type]
    have hc : ∀ x : Fin 1 ⊕ Unit, (E.aug p0).cost x = 0 := by
      intro x
      unfold ProfileEdges.cost
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_eq_zero fun j _ => ?_
      cases j <;> cases x <;> exact profile_mass_zero
    simp [vaug, wv, hc, max_eq_left (by linarith : (0 : ℝ) ≤ 2 * badProfile.mass)]
  have hraw1 : badSky.raw (E.aug p1) (vaug wv (2 * badProfile.mass)) =
      (1 - badProfile.mass) * badProfile.mass := by
    change badSky.vol (E.aug p1) (vaug wv (2 * badProfile.mass) - (E.aug p1).cost) = _
    rw [badSky_vol_eq, Fintype.prod_sum_type]
    have hc_inl : (E.aug p1).cost (Sum.inl 0) = badProfile.mass := by
      unfold ProfileEdges.cost
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
      simp [E, p1, ProfileEdges.aug, ProfileEdges.zeroEdge, profile_mass_zero]
    have hc_inr : (E.aug p1).cost (Sum.inr ()) = badProfile.mass := by
      unfold ProfileEdges.cost
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
      simp [E, p1, ProfileEdges.aug, ProfileEdges.zeroEdge, profile_mass_zero]
    simp [vaug, wv, hc_inl, hc_inr]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - badProfile.mass),
        max_eq_left (by linarith : (0 : ℝ) ≤ 2 * badProfile.mass - badProfile.mass)]
    ring
  have hprice0 : badPrice (2 * badProfile.mass) 0 = 0 := by
    unfold badPrice
    rw [profile_mass_zero, profile_comass_zero, quatMom_zero, badDisc_zero]
    simp
  have hprice1 : badPrice (2 * badProfile.mass) badProfile = -1000 := by
    unfold badPrice badPenalty
    rw [div_mul_cancel₀ _ badDisc_badProfile_pos.ne']
    ring
  have hrhs : (∫ x, badSky.raw (E.addEdge E) (wv + atOne 0 x) ∂badSky.layer (2 * badProfile.mass) (p0 0) (p1 0)) = 0 := by
    have hlt : (p0 0).mass < (p1 0).mass := by simpa [p0, p1, profile_mass_zero] using hm_pos
    change ∫ x, badSky.raw (E.addEdge E) (wv + atOne 0 x) ∂badLayer (2 * badProfile.mass) 0 badProfile = 0
    rw [badLayer, if_pos (by simpa [profile_mass_zero] using hm_pos)]
    rw [integral_smul_measure, integral_dirac, profile_mass_zero, sub_zero, hprice0, hprice1, sub_zero]
    have hraw_pt : badSky.raw (E.addEdge E) (wv + atOne 0 (-1000 / badProfile.mass)) = 0 := by
      change badSky.vol (E.addEdge E) ((wv + atOne 0 (-1000 / badProfile.mass)) - (E.addEdge E).cost) = 0
      rw [badSky_vol_eq]
      have hc0 : (E.addEdge E).cost 0 = 0 := by
        unfold ProfileEdges.cost
        rw [finsum_eq_sum_of_fintype]
        simp [E, ProfileEdges.addEdge, ProfileEdges.zeroEdge, profile_mass_zero]
      simp [wv, atOne, hc0]
      have h1 : (1000 : ℝ) / badProfile.mass ≥ 1000 := by
        rw [ge_iff_le, le_div_iff₀ hm_pos]
        linarith
      have h2 : (-1000 : ℝ) / badProfile.mass = -(1000 / badProfile.mass) := neg_div _ _
      linarith
    rw [hraw_pt, smul_zero]
  rw [hraw0, hraw1, hrhs] at hproj
  nlinarith

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.SkyCounterexample
