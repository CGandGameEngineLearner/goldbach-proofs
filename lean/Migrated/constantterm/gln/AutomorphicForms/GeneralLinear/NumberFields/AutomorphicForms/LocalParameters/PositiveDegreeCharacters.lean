-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import GaussianModel.Foundations.SlidingFunctions.Packets.Torus
import GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

namespace Pos
theorem back {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (x : G) {f f' : G → ℂ} (c : Continuous f) (c' : Continuous f')
    (h : ∀ᶠ m : ℕ in atTop, f (x ^ m) = f' (x ^ m)) : f 1 = f' 1 :=
  (isClosed_eq c c').mem_of_mapClusterPt (mapClusterPt_one_atTop_pow x) h

theorem back_sum {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) (β : Multiset ℂ) (x c : ℂ → ℂ) (hx : ∀ z ∈ β, ‖x z‖ = 1)
    (h : ∀ m : ℕ+, ((U ^ (m : ℕ)).val * B).trace = (β.map fun z => x z ^ (m : ℕ) * c z).sum) : B.trace = (β.map c).sum := by
  have e : ∀ f : ℂ → ℂ, (β.map f).sum = ∑ z : β, f z := fun f => by rw [← Multiset.map_univ]; rfl
  simp only [e] at h ⊢
  simpa using back (G := unitaryGroup (Fin d) ℂ × (β → Circle)) (U, fun z => ⟨x z, mem_sphere_zero_iff_norm.2 (hx z Multiset.coe_mem)⟩)
    (f := fun y => (y.1.val * B).trace) (f' := fun y => ∑ z : β, y.2 z * c z) (by fun_prop) (by fun_prop)
    ((eventually_gt_atTop 0).mono fun m hm => h ⟨m, hm⟩)
end Pos

end GeneralLinearForms.Local
