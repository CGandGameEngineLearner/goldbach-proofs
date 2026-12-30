import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62

/- The final trace estimate adapts BlueMod.Exc.kls from Pack62
   (Exceptional/Spectral.lean, Apache-2.0). We use the support at 1/4
   to choose the two Cauchy scales independently of the mass estimates. -/

namespace WattDS

open MeasureTheory Filter Topology
open BlueMod BlueMod.Exc
open Erdos287.BesselTransform (LogTest)

/-- Selberg support on both sides of the spectral Cauchy inequality. -/
def FullSupport : Prop :=
  (∀ (R : ℕ) (n : ℤ) (U : ℕ), 0 < R → n ≠ 0 →
    ∀ᵐ r ∂repoSpecData.μ R n U, (1 : ℝ) / 4 ≤ r) ∧
  (∀ (R : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ), 0 < R → 1 / 2 ≤ J →
    (s = 1 ∨ s = -1) → ∀ᵐ r ∂repoSpecData.ν R s J β U, (1 : ℝ) / 4 ≤ r)

/-- The possible atom at the endpoint has weight one at every scale. -/
private theorem excMass_eq (μ : Measure ℝ) (hμ : ∀ᵐ r ∂μ, (1 : ℝ) / 4 ≤ r) (Y X : ℝ) :
    (∫ r in excBand, excW Y r ∂μ) = ∫ r in excBand, excW X r ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hμ] with r hr
  simp only [excW, Real.sqrt_eq_zero'.mpr (sub_nonpos.mpr hr), mul_zero, Real.rpow_zero]

/-- Choose both Cauchy scales equal to the geometric scale, then change the
    two exceptional weights independently using the support condition. -/
private theorem regularMaass (h : FullSupport)
    (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ)
    (hpt : TracePt R m s J Y) :
    ‖repoSpecData.maass R m s J β Y g U‖ ≤ Dg g *
      Real.sqrt (∫ r in excBand, excW (Xm R m) r ∂repoSpecData.μ R m U +
        ∫ r in regBand, regW 1 r ∂repoSpecData.μ R m U) *
      Real.sqrt (∫ r in excBand, excW (XJ R J) r ∂repoSpecData.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂repoSpecData.ν R s J β U) := by
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  have hb := maass_bound repoSpecData b_cauchy b_support b_profile R m s J β Y g U Y Y
    ⟨hR, hm, hJ, hs, hY⟩ hY hY
  have hp : 0 < Y := zero_lt_one.trans_le hY
  have hG : max 1 (Y ^ 2 / (Y * Y)) ^ (1/4 : ℝ) = 1 := by
    rw [sq, div_self (mul_pos hp hp).ne', max_self, Real.one_rpow]
  have hμ := h.1 R (m : ℤ) U hR (by exact_mod_cast hm.ne')
  have hν := h.2 R s J β U hR hJ hs
  rw [hG, mul_one, excMass_eq _ hμ Y (Xm R m), excMass_eq _ hν Y (XJ R J)] at hb
  exact hb

set_option maxHeartbeats 1200000 in
/-- The regular-spectrum version of BlueMod.Exc.kls.
    The fixed-index and holomorphic estimates follow the argument in Pack62. -/
theorem kls (h : FullSupport) (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y), TracePt R m s J Y →
      ‖geomSum R m s J g β‖ ≤ K * Dg g *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R)) *
        Real.sqrt (1 + J / R) * Anorm J β := by
  let D := repoSpecData
  obtain ⟨KM, hKM, hM⟩ := fixedIndexMass D b_excCoercive b_regWindows δ hδ
  obtain ⟨KH, hKH, hHol⟩ := fixedIndexHolo D b_petDiag δ hδ
  obtain ⟨Kj, hKj, hj⟩ := b_jSide
  obtain ⟨Kh, hKh, hh⟩ := b_holo
  refine ⟨2 * (Kh * Real.sqrt (1 + KH) + Real.sqrt (4 * KM) * Real.sqrt Kj), by positivity, ?_⟩
  intro R m s J β Y g hpt
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hXm : 1 ≤ Xm R m := le_max_left _ _
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set A : ℝ := Anorm J β with hAdef
  set Fm : ℝ := ((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R) with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hDg : 0 ≤ Dg g := Dg_nonneg g hY
  have hFm1 : 1 ≤ Fm := by
    have h1 : 1 ≤ ((R : ℝ) * m * Xm R m) ^ δ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR1 hm1) hXm) hδ.le
    have h2 : 1 ≤ 1 + Real.sqrt (gR R m * m * Xm R m) / R := by
      have : 0 ≤ Real.sqrt (gR R m * m * Xm R m) / R := by positivity
      linarith
    nlinarith

  have hMm : ∀ U : ℕ, ∫ r in excBand, excW (Xm R m) r ∂D.μ R m U +
      ∫ r in regBand, regW 1 r ∂D.μ R m U ≤ 4 * KM * Fm := by
    intro U
    have h := hM R (m : ℤ) U (Xm R m) 1 hR (by exact_mod_cast hm.ne') hXm le_rfl
    simp only [Int.natAbs_natCast] at h
    refine h.trans (le_of_eq ?_)
    rw [hFdef]; ring

  have hmaass : ∀ U : ℕ, ‖D.maass R m s J β Y g U‖ ≤
      Dg g * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) := by
    intro U
    refine (regularMaass h R m s J β Y g U ⟨hR, hm, hJ, hs, hY⟩).trans ?_
    have s1 : Real.sqrt (∫ r in excBand, excW (Xm R m) r ∂D.μ R m U +
        ∫ r in regBand, regW 1 r ∂D.μ R m U) ≤ Real.sqrt (4 * KM) * Real.sqrt Fm := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hMm U)
    have s2 : Real.sqrt (∫ r in excBand, excW (XJ R J) r ∂D.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂D.ν R s J β U) ≤ Real.sqrt Kj * W * A := by
      calc _ ≤ Real.sqrt (Kj * (1 + J / R) * A ^ 2) := Real.sqrt_le_sqrt (hj R s J β U hR hJ hs)
        _ = Real.sqrt Kj * W * A := by
          have : 0 ≤ 1 + J / (R : ℝ) := by
            have : 0 ≤ J / (R : ℝ) := by
              have hJ0 : 0 ≤ J := by linarith
              positivity
            linarith
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKj.le, Real.sqrt_sq hA0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left s1 hDg) s2 (Real.sqrt_nonneg _)
      (mul_nonneg hDg (by positivity))

  have hpetB : ∀ w : ℕ, 1 ≤ w → D.pet R m w ≤ KH * Fm := by
    intro w hw
    obtain ⟨-, h⟩ := hHol R m w hR hm hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hKH.le)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hXm) hδ.le
    · have : Real.sqrt (gR R m * m) ≤ Real.sqrt (gR R m * m * Xm R m) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hXm)
      have h' : Real.sqrt (gR R m * m) / R ≤ Real.sqrt (gR R m * m * Xm R m) / R :=
        div_le_div_of_nonneg_right this (by positivity)
      linarith
  have hholo := hh R m s J β Y g (KH * Fm) ⟨hR, hm, hJ, hs, hY⟩ (by positivity) hpetB
  have hsq : Real.sqrt (1 + KH * Fm) ≤ Real.sqrt (1 + KH) * Real.sqrt Fm := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hholo' : ‖D.holo R m s J β Y g‖ ≤ Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A := by
    refine hholo.trans ?_
    have h0 : 0 ≤ Kh * Dg g := mul_nonneg hKh.le hDg
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq h0) le_rfl hW0
      (mul_nonneg h0 (by positivity))) le_rfl hA0 (by positivity)

  set V : ℝ := Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A +
    Dg g * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) with hVdef
  have hV : ∀ U : ℕ, ‖D.holo R m s J β Y g - D.maass R m s J β Y g U‖ ≤ V := fun U =>
    (norm_sub_le _ _).trans (add_le_add hholo' (hmaass U))
  have hle : ‖sgnC s * geomSum R m s J g β‖ ≤ V :=
    le_of_tendsto' (b_trace R m s J β Y g ⟨hR, hm, hJ, hs, hY⟩).norm hV
  rw [norm_mul] at hle
  have hsg := half_le_norm_sgnC s hs
  have hgeo : ‖geomSum R m s J g β‖ ≤ 2 * V := by
    nlinarith [norm_nonneg (geomSum R m s J g β)]
  refine hgeo.trans_eq ?_
  rw [hVdef]
  ring

end WattDS
