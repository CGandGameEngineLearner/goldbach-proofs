import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MollifyExt
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MQ1Assembly

theorem Conjectures.EdgePublic.GeoMovingDiscOscillation : (by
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

∃ A C : ℝ, 0 < A ∧ 0 < C ∧

∀ K h : ℕ → ℝ, (∀ n, 1 < K n ∧ 0 < h n) → Filter.Tendsto K Filter.atTop Filter.atTop →
 Filter.Tendsto (fun n => Real.log (K n)/h n) Filter.atTop (nhds 0) →
 Filter.Tendsto (fun n => h n/(K n)^2) Filter.atTop (nhds 0) →
∃ n₀ : ℕ, 
∀ n : ℕ, n ≥ n₀ → ∀ U, minim (K n) (h n) U →
 let r := 1/Real.sqrt (h n)
 let L := Real.log (K n*r)

 ∀ z : ℂ, let t := A*r*Real.sqrt L
 Metric.closedBall z t ⊆ Ω →
 let vals := (B U) '' Metric.ball z t
 L - 2*Real.log L - C ≤ sSup vals - sInf vals ∧ sSup vals - sInf vals ≤ L + Real.log L/2+C)) := by
  classical
  dsimp only
  intro Ω hOpen hConn hComp hFr
  have hΩ : GeoFreeBdy.SmoothDom Ω :=
    ⟨hOpen, hConn, hComp, fun z hz => by
      obtain ⟨f, r, hr, hf, hf0, hgrad, hiff⟩ := hFr z hz
      exact ⟨f, r, hr, hf.of_le GeoFreeBdy.smTop_le_top, hf0, hgrad, hiff⟩⟩
  obtain ⟨A, C, hA, hC, hmain⟩ := GeoMovingDisc.mq1_moving_disc_oscillation hΩ
  refine ⟨A, C, hA, hC, fun K h hKh hKtop hlogh hhK2 => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain K h hKh hKtop hlogh hhK2
  refine ⟨n₀, fun n hn U hU => ?_⟩
  have hK_pos : 0 < K n := by linarith only [(hKh n).1]
  have hU_S : GeoFreeBdy.okS U :=
    ⟨hU.1.1.of_le GeoFreeBdy.smTop_le_top, hU.1.2.1.of_le GeoFreeBdy.smTop_le_top,
      hU.1.2.2.of_le GeoFreeBdy.smTop_le_top⟩
  have hE_eq : ∀ W : GeoFreeBdy.Field,
      (∫ z in Ω, (‖GeoFreeBdy.covX W z‖ ^ 2 + ‖GeoFreeBdy.covY W z‖ ^ 2 +
        (GeoFreeBdy.B W z - h n) ^ 2 + (K n) ^ 2 * (1 - ‖W.1 z‖ ^ 2) ^ 2 / 4) / 2) =
      GeoMovingDisc.hEnergy Ω (K n) (h n) W := fun W => by
    dsimp only [GeoMovingDisc.hEnergy, GeoFreeBdy.energy]
    congr 1; ext z; exact (GeoMovingDisc.hDens_eq (K n) (h n) W z).symm
  have hU_min : GeoMovingDisc.hMin Ω (K n) (h n) U :=
    ⟨hU_S, fun W hW => GeoFreeBdy.Mollify.analytic_min_implies_smooth_min hΩ
      (GeoMovingDisc.hCoeffsOk Ω hK_pos (h n))
      (fun V hV => by
        change GeoMovingDisc.hEnergy Ω (K n) (h n) U ≤ GeoMovingDisc.hEnergy Ω (K n) (h n) V
        rw [← hE_eq U, ← hE_eq V]
        exact hU.2 V hV)
      hW⟩
  exact hn₀ n hn U hU_min
