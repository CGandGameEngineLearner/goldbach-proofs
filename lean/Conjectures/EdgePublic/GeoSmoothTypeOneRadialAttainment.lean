import Mathlib
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.DefsAndWitness
import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetIsoper

/-!
  Global minimality of smooth (`C^∞`) radial equivariant vortices for type-I magnetic
  Ginzburg-Landau (`0 < ell < 1`, all winding numbers `n > 0`).
  Reduces to the `C^1`-level lower bound `radInf ell n ≤ en ell U` and `stdWitness` (`ω ≤ C^∞`).
-/

theorem Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment : (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1 ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.1 ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.2
let trunc := fun (U : Field) (z : ℂ) => if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖:ℂ)
let dxT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*trunc U z
let dyT := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => trunc U (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*trunc U z
let dens := fun (ell : ℝ) (U : Field) (z : ℂ) => (‖X U z‖^2+‖Y U z‖^2+B U z^2+ell*(1-‖U.1 z‖^2)^2/4)/2
let en := fun ell U => ∫ z : ℂ, dens ell U z
let degreeDensity := fun (U : Field) (z : ℂ) => (B U z*(1-‖trunc U z‖^2)+2*Complex.im (starRingEnd ℂ (dxT U z)*dyT U z))/(2*Real.pi)
let deg := fun U => ∫ z : ℂ, degreeDensity U z

let radial := fun (n : ℤ) (U : Field) => ∃ f a : ℝ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧ ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a ∧
 (∀ z : ℂ, U.1 z = (f ‖z‖:ℂ)*Complex.exp (Complex.I*(n:ℂ)*(Complex.arg z:ℂ))) ∧
 (∀ z : ℂ, z ≠ 0 → U.2.1 z = -a ‖z‖*z.im/(‖z‖^2) ∧ U.2.2 z = a ‖z‖*z.re/(‖z‖^2))
let allInf := fun (ell : ℝ) (n : ℤ) => sInf {e : ℝ | ∃ U : Field, ok U ∧ MeasureTheory.Integrable (dens ell U) ∧ MeasureTheory.Integrable (degreeDensity U) ∧ deg U = (n:ℝ) ∧ en ell U = e}
let radInf := fun (ell : ℝ) (n : ℤ) => sInf {e : ℝ | ∃ U : Field, ok U ∧ radial n U ∧ MeasureTheory.Integrable (dens ell U) ∧ MeasureTheory.Integrable (degreeDensity U) ∧ deg U = (n:ℝ) ∧ en ell U = e}
∀ ell : ℝ, 0 < ell → ell < 1 → ∀ n : ℤ, 0 < n → allInf ell n = radInf ell n)) := by
  dsimp only
  intro ell hell hell1 n hn
  change GeoSmoothTypeOne.allInfS ell n = GeoSmoothTypeOne.radInfS ell n
  have hne_rad : (GeoSmoothTypeOne.radSetS ell n).Nonempty := GeoSmoothTypeOne.radSetS_nonempty hell.le hn
  have hne_all : (GeoSmoothTypeOne.allSetS ell n).Nonempty := hne_rad.mono (GeoSmoothTypeOne.radSetS_subset_allSetS ell n)
  apply le_antisymm
  · exact GeoSmoothTypeOne.allInfS_le_radInfS hell.le hne_rad
  · refine le_csInf hne_all fun e ⟨U, hok, hden, hdeg_int, hdeg, heq⟩ => ?_
    rw [← heq]
    exact (GeoSmoothTypeOne.radInfS_le_radInf hell.le hn).trans
      (GeoSmoothTypeOne.radInf_le_en hell hell1 hn hok hden hdeg_int hdeg)
