import Mathlib
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.DefsAndWitness
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetIsoper

/- Uses the verified comparison theorem and analytic witnesses from
   Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.  Keep the
   analytic radial infimum throughout and relax only the competitor. -/

theorem Conjectures.EdgePublic.GeoTypeOneRadialAttainment : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z

let radial := fun (n : ℤ) (U : Field) => ∃ f a : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ a ∧
 (∀ z : ℂ, U.1 z = (f ‖z‖:ℂ)*Complex.exp (Complex.I*(n:ℂ)*(Complex.arg z:ℂ))) ∧
 (∀ z : ℂ, z ≠ 0 → U.2.1 z = -a ‖z‖*z.im/(‖z‖^2) ∧ U.2.2 z = a ‖z‖*z.re/(‖z‖^2))
let allInf := fun (ell : ℝ) (n : ℤ) => sInf {e : ℝ | ∃ U : Field, ok U ∧ MeasureTheory.Integrable (dens ell U) ∧ MeasureTheory.Integrable (degreeDensity U) ∧ deg U = (n:ℝ) ∧ en ell U = e}
let radInf := fun (ell : ℝ) (n : ℤ) => sInf {e : ℝ | ∃ U : Field, ok U ∧ radial n U ∧ MeasureTheory.Integrable (dens ell U) ∧ MeasureTheory.Integrable (degreeDensity U) ∧ deg U = (n:ℝ) ∧ en ell U = e}
∀ ell : ℝ, 0 < ell → ell < 1 → ∀ n : ℤ, 0 < n → allInf ell n = radInf ell n)) := by
  classical
  dsimp only
  intro ell hpos hsmall n hn
  change GeoSmoothTypeOne.allInf ell n = GeoSmoothTypeOne.radInf ell n
  have hrad := GeoSmoothTypeOne.radSet_nonempty hpos.le hn
  have hall := hrad.mono (GeoSmoothTypeOne.radSet_subset_allSet ell n)
  apply le_antisymm (GeoSmoothTypeOne.allInf_le_radInf hpos.le hrad)
  refine le_csInf hall ?_
  rintro e ⟨U, hu, hd, hi, hdeg, he⟩
  rw [← he]
  exact GeoSmoothTypeOne.radInf_le_en hpos hsmall hn
    (GeoSmoothTypeOne.ok_to_okS hu) hd hi hdeg
