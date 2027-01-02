import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12

/-!
Scale estimates for removing the exceptional spectral factor.
Uses the notation and the arithmetic estimates of BlueMod.Exc.LeafArith.
-/

namespace WattDS

open BlueMod BlueMod.Exc
open Erdos287.BesselTransform (LogTest derivativeBudget derivativeBudget_nonneg)

/-- The estimate on individual log tests required by the Mellin inversion step. -/
def RegularEstimate : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y), TracePt R m s J Y →
      ‖geomSum R m s J g β‖ ≤ K * Dg g *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R)) *
        Real.sqrt (1 + J / R) * Anorm J β

private theorem shape_factor (κ ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) :
    shape κ ε R m H J τ γ = (1 + Tsh R m H J) ^ κ * shape 0 ε R m H J τ γ := by
  simp only [shape, Tsh, gR, Real.rpow_zero]
  ring

/-- Below the Mellin threshold the half-power loss is bounded by an absolute constant. -/
private theorem bounded_scale (half : Target (1/2)) :
    RegionBound (fun R m H J _ => Zpar R m H J < Z0) 0 := by
  intro ω hω ε hε
  obtain ⟨K,hK,h⟩ := half ω hω ε hε
  have h0 : 0 < 1 + Z0 := by norm_num [Z0]
  refine ⟨K * (1 + Z0) ^ (1/2 : ℝ), by positivity, ?_⟩
  intro R m H J τ s γ ha hz
  obtain ⟨hR, hm, hH, hJ, hsign⟩ := ha
  have hH' : 0 < H := by linarith
  have hJ' : 0 < J := by linarith
  have hT : Tsh R m H J ≤ Zpar R m H J := by
    unfold Tsh Zpar
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (le_max_left _ _))
      (Real.sqrt_le_sqrt (le_max_left _ _)) (by positivity) (by positivity)
  have hT0 : 0 ≤ Tsh R m H J := by unfold Tsh; positivity
  have hfac := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + Tsh R m H J)
    (add_le_add_right (hT.trans hz.le) 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine (h R m H J τ s γ ⟨hR,hm,hH,hJ,hsign⟩ trivial).trans ?_
  rw [shape_factor (1/2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hK.le)
    (shape_nonneg _ _ _ _ _ _ _ _ hR hH hJ)

open BlueMod.Exc.LeafArith in
private theorem scale_budget (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (H J : ℝ),
    0 < R → 0 < m → 1 ≤ H → 1/2 ≤ J → Z0 ≤ Zpar R m H J →
    (1 + Real.log (2 * Ypar R m H J)) *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R))
      ≤ K * (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε *
          Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) := by
  have hδ : 0 < 7 * ε / 8 := by positivity
  refine ⟨(1 + 1 / (7 * ε / 8)) * 2 ^ (ε / 8) * Real.sqrt 2, by positivity, ?_⟩
  intro R m H J hR hm hH hJ hZ
  obtain ⟨hY, hYP, hRP⟩ := P_bounds hR hm hH hJ hZ
  let P := (R : ℝ) * m * J * (H * Real.sqrt R)
  have hP : 0 < P := by dsimp [P]; linarith
  have hlog := log_le hδ hY hYP
  have hfixed := third_le hR hm hε hP hRP
  have hexp : P ^ (7 * ε / 8) * P ^ (ε / 8) = P ^ ε := by
    rw [← Real.rpow_add hP]; congr 1; ring
  refine (mul_le_mul hlog hfixed (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  change (1 + 1 / (7 * ε / 8)) * P ^ (7 * ε / 8) * _ =
    _ * (P ^ ε * Real.sqrt (1 + Real.sqrt (gR R m * m) / R))
  rw [← hexp]; ring

noncomputable def flatShape (ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) : ℝ :=
  (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε *
    (H * Real.sqrt R) * Anorm J γ * Real.sqrt (1 + Real.sqrt (gR R m * m) / R) *
      Real.sqrt (1 + J / R)

private theorem flatShape_le (ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ)
    (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1/2 ≤ J) (hZ : Z0 ≤ Zpar R m H J) :
    flatShape ε R m H J τ γ ≤ 2 * shape 0 ε R m H J τ γ := by
  have hH0 : 0 < H := by linarith
  have hJ0 : 0 < J := by linarith
  let C := H * Real.sqrt R
  let M := (m : ℝ) * J
  have hc : 0 < C := by dsimp [C]; positivity
  have hm0 : 0 < M := by dsimp [M]; positivity
  have hs : Real.sqrt M ≤ C := by
    have hL : 1 ≤ C / Real.sqrt M := le_trans (by norm_num [Z0] : (1 : ℝ) ≤ Z0) hZ
    exact (one_le_div (by positivity)).mp hL
  have ha : 0 ≤ Anorm J γ := Real.sqrt_nonneg _
  have key : C * Anorm J γ ≤ 2 * (C ^ 2 * Anorm J γ / (C + Real.sqrt M)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hc.le ha) (sub_nonneg.mpr hs)]
  have hq : 0 ≤ M / C ^ 2 := by positivity
  have hu := Real.sqrt_le_sqrt (add_le_add_left (le_add_of_nonneg_right hq)
    (Real.sqrt (gR R m * m) / (R : ℝ)) : 1 + Real.sqrt (gR R m * m) / R ≤
    1 + M / C ^ 2 + Real.sqrt (gR R m * m) / R)
  have hv := Real.sqrt_le_sqrt (show 1 + J / R ≤ 1 + M / C ^ 2 + J / R by linarith)
  let P := (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * C) ^ ε
  have hp : 0 ≤ P := by dsimp [P]; positivity
  calc
    _ = P * (C * Anorm J γ) * Real.sqrt (1 + Real.sqrt (gR R m * m) / R) *
        Real.sqrt (1 + J / R) := by unfold flatShape P C; ring
    _ ≤ P * (2 * (C ^ 2 * Anorm J γ / (C + Real.sqrt M))) *
        Real.sqrt (1 + M / C ^ 2 + Real.sqrt (gR R m * m) / R) *
        Real.sqrt (1 + M / C ^ 2 + J / R) := by gcongr
    _ = _ := by simp only [P, C, M, shape, gR, Real.rpow_zero]; ring

/-- Apply the community Mellin argument at every large scale, including level one.
    Adapted from BlueMod.Exc.exc_main_Zlarge (Pack62). -/
private theorem large_scale (hregular : RegularEstimate)
    (hcoef : ∀ (J : ℝ) (β γ : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
      Anorm J β ≤ 2 * Anorm J γ) :
    RegionBound (fun R m H J _ => Z0 ≤ Zpar R m H J) 0 := by
  intro ω hω ε hε
  obtain ⟨KM, hKM, hMel⟩ := exc_mellin' ω hω
  obtain ⟨KS, hKS, hS⟩ := hregular (ε / 8) (by positivity)
  obtain ⟨KA, hKA, hAr⟩ := scale_budget ε hε
  refine ⟨KM * KS * (2 * Real.exp 200) * 2 * KA * 2, by positivity, ?_⟩
  intro R m H J τ s γ hA hZ'
  obtain ⟨hR, hm, hH, hJ, hs⟩ := hA
  have hY : 1 ≤ Ypar R m H J := by
    unfold Ypar; unfold Z0 at hZ'; linarith
  set Y : ℝ := Ypar R m H J with hYdef
  set Fm : ℝ := ((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R)
    with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  set A : ℝ := Anorm J γ with hAdef
  set Lg : ℝ := 1 + Real.log (2 * Y) with hLgdef
  have hLg : 0 ≤ Lg := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)
    linarith
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set B : ℝ := KS * (2 * Real.exp 200) * Lg * Real.sqrt Fm * W * (2 * A) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hhyp : ∀ (g : LogTest Y) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
      ‖geomSum R m s J g β‖ ≤ B * derivativeBudget g := by
    intro g β hβ
    have h := hS R m s J β Y g ⟨hR, hm, hJ, hs, hY⟩
    have hAβ := hcoef J β γ hβ
    have hdb := derivativeBudget_nonneg g
    have hc : 0 ≤ KS * Dg g * Real.sqrt Fm * W := by
      unfold Dg; positivity
    calc ‖geomSum R m s J g β‖ ≤ KS * Dg g * Real.sqrt Fm * W * Anorm J β := h
      _ ≤ KS * Dg g * Real.sqrt Fm * W * (2 * A) := mul_le_mul_of_nonneg_left hAβ hc
      _ = B * derivativeBudget g := by rw [hBdef, hLgdef]; unfold Dg; ring
  have hL := hMel R m H J τ s γ B ⟨hR, hm, hH, hJ, hs⟩ hZ' hB0 hhyp
  have hAr' := hAr R m H J hR hm hH hJ hZ'
  have hstar := flatShape_le ε R m H J τ γ hR hm hH hJ hZ'
  have hC0 : 0 ≤ (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A := by
    have : 0 ≤ H := by linarith
    positivity
  have hK0 : 0 ≤ KM * KS * (2 * Real.exp 200) * 2 := by positivity
  calc LHS ω R m H J τ s γ ≤ KM * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := hL
    _ = (KM * KS * (2 * Real.exp 200) * 2) * (((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (Lg * Real.sqrt Fm)) := by rw [hBdef]; ring
    _ ≤ (KM * KS * (2 * Real.exp 200) * 2) * (((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (KA * (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε *
            Real.sqrt (1 + Real.sqrt (gR R m * m) / R)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAr' hC0) hK0
    _ = (KM * KS * (2 * Real.exp 200) * 2 * KA) * flatShape ε R m H J τ γ := by
        rw [hWdef, hAdef]; unfold flatShape; ring
    _ ≤ (KM * KS * (2 * Real.exp 200) * 2 * KA) * (2 * shape 0 ε R m H J τ γ) :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = KM * KS * (2 * Real.exp 200) * 2 * KA * 2 * shape 0 ε R m H J τ γ := by ring


/-- The Mellin step loses no power once the log-test bound is independent of Y
    apart from the logarithm in Dg. -/
theorem remove_loss (half : Target (1/2)) (hregular : RegularEstimate)
    (hcoef : ∀ (J : ℝ) (β γ : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
      Anorm J β ≤ 2 * Anorm J γ) : Target 0 :=
  ((bounded_scale half).or (large_scale hregular hcoef)).mono
    fun _ _ _ _ _ _ => lt_or_ge _ _

end WattDS
