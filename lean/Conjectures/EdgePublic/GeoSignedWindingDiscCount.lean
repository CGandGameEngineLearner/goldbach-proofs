import Mathlib
import Conjectures.EdgePublic.GeoSignedWindingDiscCount.MV1Flux
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MollifyExt

theorem Conjectures.EdgePublic.GeoSignedWindingDiscCount : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let jac := fun (U : Field) z => dx (fun w => (U.1 w).re) z * dy (fun w => (U.1 w).im) z -
 dy (fun w => (U.1 w).re) z * dx (fun w => (U.1 w).im) z

∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω → IsCompact (closure Ω) →
 (∀ z ∈ frontier Ω, ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ⊤ f ∧
 f z = 0 ∧ (dx f z ≠ 0 ∨ dy f z ≠ 0) ∧ ∀ w ∈ Metric.ball z r, (w ∈ Ω ↔ f w < 0)) →
let avg := fun (D : Set ℂ) (f : ℂ → ℝ) => ∫ z in D, f z

let G := fun (K h : ℝ) (U : Field) z =>
 (‖X U z‖^2 + ‖Y U z‖^2 + (B U z-h)^2 + K^2*(1-‖U.1 z‖^2)^2/4)/2
let minim := fun K h U => ok U ∧ ∀ W, ok W → avg Ω (G K h U) ≤ avg Ω (G K h W)
let Z := fun (U : Field) => {z ∈ closure Ω | U.1 z = 0}

let winding := fun (U : Field) (z : ℂ) (r : ℝ) =>
 let f := fun t : ℝ => U.1 (z+(r:ℂ)*Complex.exp (Complex.I*(t:ℂ)))
 (∫ t in (0:ℝ)..(2*Real.pi), (deriv f t / f t).im)/(2*Real.pi)
∀ l u : ℝ, 0 < l → l ≤ u → u < 1 →
 ∃ C D M : ℝ, 0 < C ∧ 0 < D ∧ 0 < M ∧
 ∀ κ b : ℝ, M ≤ κ → b ∈ Set.Icc l u →
 let h := b*κ^2
 ∀ U, minim (Real.sqrt 2 * κ) h U → ∀ (z : ℂ) (R : ℝ), 0 < R →
 Metric.ball z ((R+D)/Real.sqrt h) ⊆ Ω →
 let A := Z U ∩ Metric.ball z (R/Real.sqrt h)
 ∃ hf : A.Finite, ∃ d : ℂ → ℤ,
 (∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r,
    (∀ y : ℂ, dist y x = t → U.1 y ≠ 0) ∧ winding U x t = d x) ∧
 |2*Real.pi*(∑ x ∈ hf.toFinset, (d x:ℝ))-Real.pi*R^2| ≤ C*(1+R))) := by
  classical
  dsimp only
  intro Ω hΩ_open hΩ_conn hΩ_comp hΩ_bdy l u hl hlu hu
  have hΩ_sm : GeoFreeBdy.SmoothDom Ω := ⟨hΩ_open, hΩ_conn, hΩ_comp, fun z hz => by
    obtain ⟨f, r, hr, hf, hfz, hgrad, hiff⟩ := hΩ_bdy z hz
    exact ⟨f, r, hr, hf.of_le GeoFreeBdy.smTop_le_top, hfz, hgrad, hiff⟩⟩
  obtain ⟨C, D, M, hC, hD, hM, hmain⟩ := GeoMV1.mv1_signed_winding_disc_count hΩ_sm hl hlu hu
  refine ⟨C, D, M, hC, hD, hM, fun κ b hκ hb U hmin z R hR hball => ?_⟩
  have hK_pos : 0 < Real.sqrt 2 * κ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (lt_of_lt_of_le hM hκ)
  have hU_sm : GeoFreeBdy.okS U :=
    ⟨hmin.1.1.of_le GeoFreeBdy.smTop_le_top,
     hmin.1.2.1.of_le GeoFreeBdy.smTop_le_top,
     hmin.1.2.2.of_le GeoFreeBdy.smTop_le_top⟩
  have hE_eq : ∀ W : GeoFreeBdy.Field,
      (∫ w in Ω, (‖GeoFreeBdy.covX W w‖ ^ 2 + ‖GeoFreeBdy.covY W w‖ ^ 2 +
        (GeoFreeBdy.B W w - b * κ ^ 2) ^ 2 +
        (Real.sqrt 2 * κ) ^ 2 * (1 - ‖W.1 w‖ ^ 2) ^ 2 / 4) / 2) =
      GeoMovingDisc.hEnergy Ω (Real.sqrt 2 * κ) (b * κ ^ 2) W := fun W => by
    unfold GeoMovingDisc.hEnergy GeoFreeBdy.energy
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w =>
      (GeoMovingDisc.hDens_eq (Real.sqrt 2 * κ) (b * κ ^ 2) W w).symm)
  have hmin_sm : GeoMovingDisc.hMin Ω (Real.sqrt 2 * κ) (b * κ ^ 2) U :=
    ⟨hU_sm, fun W hW =>
      GeoFreeBdy.Mollify.analytic_min_implies_smooth_min hΩ_sm
        (GeoMovingDisc.hCoeffsOk Ω hK_pos (b * κ ^ 2))
        (fun V hV => by
          have hv := hmin.2 V hV
          change GeoMovingDisc.hEnergy Ω (Real.sqrt 2 * κ) (b * κ ^ 2) U ≤
            GeoMovingDisc.hEnergy Ω (Real.sqrt 2 * κ) (b * κ ^ 2) V
          rw [← hE_eq U, ← hE_eq V]
          exact hv)
        hW⟩
  exact hmain κ b hκ hb U hmin_sm z R hR hball
