import Mathlib
import Conjectures.EdgePublic.GeoFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoFreeBoundaryFieldBarrier.IntegerProj
import Conjectures.EdgePublic.GeoFreeBoundaryFieldBarrier.StrictPos
import Conjectures.EdgePublic.GeoFreeBoundaryFieldBarrier.StrictPosUpper

theorem Conjectures.EdgePublic.GeoFreeBoundaryFieldBarrier : (by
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

∀ k a s q H : ℂ → ℝ, (∀ f ∈ ({k,a,s,q,H} : Set (ℂ → ℝ)), ContDiff ℝ ⊤ f) →
 (∀ z ∈ closure Ω, 0 < k z ∧ 0 < a z ∧ 0 < s z ∧ 0 < q z) →
 let E := fun (U : Field) => avg Ω (fun z => (k z*(‖X U z‖^2+‖Y U z‖^2) +
   (a z*B U z-H z)^2/a z+s z/4*(q z-‖U.1 z‖^2)^2)/2)
 ∀ U, ok U → (∀ W, ok W → E U ≤ E W) → ∀ z ∈ closure Ω,
 |a z*B U z-H z| ≤ sSup ((fun x => |H x|) '' closure Ω) ∧
 ∀ h : ℝ, 0 < h → (∀ x ∈ closure Ω, H x = h) → 0 < a z*B U z ∧ a z*B U z < 2*h)) := by
  classical
  dsimp only
  intro Ω hΩ_open hΩ_conn hΩ_comp hΩ_bdy k a s q H hcd hpos U hU hmin z hz
  have hΩ : GeoFreeBdy.SmoothDom Ω :=
    ⟨hΩ_open, hΩ_conn, hΩ_comp, fun w hw => by
      obtain ⟨f, r, hr, hf, hfw, hgrad, hiff⟩ := hΩ_bdy w hw
      exact ⟨f, r, hr, hf.of_le GeoFreeBdy.smTop_le_top, hfw, hgrad, hiff⟩⟩
  have hC : GeoFreeBdy.CoeffsOk Ω k a s q H :=
    ⟨(hcd k (by simp)).of_le GeoFreeBdy.smTop_le_top,
     (hcd a (by simp)).of_le GeoFreeBdy.smTop_le_top,
     (hcd s (by simp)).of_le GeoFreeBdy.smTop_le_top,
     (hcd q (by simp)).of_le GeoFreeBdy.smTop_le_top,
     (hcd H (by simp)).of_le GeoFreeBdy.smTop_le_top,
     hpos⟩
  have hU_ok : GeoFreeBdy.okS U :=
    ⟨hU.1.of_le GeoFreeBdy.smTop_le_top,
     hU.2.1.of_le GeoFreeBdy.smTop_le_top,
     hU.2.2.of_le GeoFreeBdy.smTop_le_top⟩
  have hminS : ∀ W : GeoFreeBdy.Field, GeoFreeBdy.okS W →
      GeoFreeBdy.energy Ω k a s q H U ≤ GeoFreeBdy.energy Ω k a s q H W :=
    fun _ hW => GeoFreeBdy.Mollify.analytic_min_implies_smooth_min hΩ hC hmin hW
  have hne : ((fun x => |H x|) '' closure Ω).Nonempty := ⟨|H z|, z, hz, rfl⟩
  have hbdd : BddAbove ((fun x => |H x|) '' closure Ω) :=
    (hΩ_comp.image (hcd H (by simp)).continuous.abs).bddAbove
  have hMH_nn : 0 ≤ sSup ((fun x => |H x|) '' closure Ω) :=
    (abs_nonneg (H z)).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  refine ⟨GeoFreeBdy.IntProj.mb1_pointwise_barrier hΩ hC hU_ok hminS hMH_nn
      (fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩) z hz, ?_⟩
  intro h hh hH
  exact ⟨GeoFreeBdy.StrictPos.mb2_strict_pos hΩ hC hH hh hU_ok hminS z hz,
         GeoFreeBdy.StrictPos.mb2_strict_upper hΩ hC hH hh hU_ok hminS z hz⟩
