-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.Basic
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.ProjectionFormula

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology Multi
variable {A B C : Multi} {n : ℕ} {u : ℕ → ℕ} {X : ℕ → Sys (MultiSurfaceFunctions n A.k)} {j : Fin n} {α : (A.S j).SystemClass₂}

namespace Fibre

theorem sys_comp (g : B.Hom C) (f : A.Hom B) (Z : Sys (MultiSurfaceFunctions n A.k)) : (g.comp f).sys Z = g.sys (f.sys Z) := by
  obtain ⟨N, M, rfl⟩ := Z.exists_rep; simp [MultiSurfaceFunctions.map_map]

end Fibre

namespace Multi
open Fibre

theorem Hom.curve_mem (g : A.Hom B) {Γ} (h : Γ ∈ A.curves u n) [NeZero n] : g.curve Γ ∈ B.curves u n := by
  refine Submodule.topologicalClosure_minimal _ (t := (B.curves u n).comap (.funLeft _ ℝ fun t : B.Test n => (⟨t.B, t.f.comp g, t.X⟩ : A.Test n))) (Submodule.span_le.2 ?_)
    (isClosed_closure.preimage (continuous_pi fun _ => continuous_apply _)) h
  rintro _ ⟨Z, z, rfl⟩
  exact subset_closure (Submodule.subset_span ⟨_, Fixed.map z g, funext fun t => by simp only [LinearMap.funLeft_apply, Fibre.sys_comp]⟩)

theorem curve_map {Γ} (h : Γ ∈ C.curves u n) [NeZero n] (g : C.Hom A) (f : A.Hom B) (x : (A.scaled u n).Rational X) : Γ ⟨B, f.comp g, fun i => f.sys (X i)⟩ = Γ ⟨A, g, X⟩ := by
  refine Submodule.topologicalClosure_minimal _ (t := LinearMap.eqLocus (LinearMap.proj (φ := fun _ : C.Test n => ℝ) ⟨B, f.comp g, fun i => f.sys (X i)⟩) (.proj ⟨A, g, X⟩))
    (Submodule.span_le.2 ?_) (isClosed_eq (continuous_apply _) (continuous_apply _)) h
  rintro _ ⟨Z, z, rfl⟩
  refine Eq.trans (by rw [rest_id, mul_one]; rfl) (((f.arrow u n).inter (c := (A.line u (g.sys Z)).toChow ^ (2 * n - 1) * (Varieties.cls _ X).toChow)
    (c' := (B.line u ((f.comp g).sys Z)).toChow ^ (2 * n - 1) * (Varieties.cls _ fun i => f.sys (X i)).toChow) ?_).trans (by rw [rest_id, mul_one]; rfl))
  simp only [map_mul, map_pow, Arrow.chow_cls _ x, Arrow.chow_cls _ (rational_line (Fixed.map z g) u), Fibre.sys_comp]

@[simp] theorem Hom.curve_slot (g : A.Hom B) (j : Fin n) (α) : g.curve (slot u j α) = slot u j (g.cl j α) :=
  funext fun t => congrArg (dot · _) (Ground.Hom.cl_comp (t.f.ground j) (g.ground j) α)

end Multi
end RankTwoForms.Hybrid
