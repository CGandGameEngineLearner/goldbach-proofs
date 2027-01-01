import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Basic
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Select
namespace HSS
variable {A V R : Type} [Group A] [CommRing R] [AddCommGroup V] [Module ℂ V] [Module R V]
  [Algebra ℂ R] [IsScalarTower ℂ R V]
theorem compute (δ : A → V) (ev : R →ₐ[ℂ] ℂ) (r : A → Finset A) (d : ℕ)
    (ha : ∃ (p : A → Fin d → R) (u : Fin d → A → V),
      ∀ x g, (∑ a∈r g, δ (x*a*g)) = ∑ j, p x j • u j g)
    (f : A → ℂ) (hf : f ∈ solutions δ ev) :
    FiniteDimensional ℂ (col r f) ∧
      ∀ x g : Fin (d+1) → A, (Matrix.of fun i j => av r f (g j) (x i)).det = 0 := by
  obtain ⟨p,u,hpu⟩ := ha
  obtain ⟨e,he,rfl⟩ := hf
  apply col_fin d _ (fun x j => ev (p x j)) (fun j g => e (u j g))
  intro x g
  change (∑ a∈r g, e (δ (x*a*g))) = ∑ j, ev (p x j) * e (u j g)
  rw [← map_sum,hpu,map_sum]
  exact Finset.sum_congr rfl fun j _ => he _ _

theorem factor {Ω : Type} (δ : A → V) (lab : A → Ω) (hl : ∀ x y, lab x = lab y → δ x = δ y)
    (e : Module.Dual ℂ V) :
    ∃ f : Ω → ℂ, ∀ x, f (lab x) = e (δ x) := by
  classical
  refine ⟨fun i => if h : ∃ x, lab x = i then e (δ h.choose) else 0,fun x => ?_⟩
  have h : ∃ y, lab y = lab x := ⟨x,rfl⟩
  dsimp only
  rw [dif_pos h,hl _ _ h.choose_spec]
end HSS