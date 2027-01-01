import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Fixed
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
open HFD.Cyclic
namespace CPR
variable {A : Type} [Group A]
theorem vanish (f : A → ℂ) (rad : A → Prop) (S : Finset A → Finset A)
    (hs : ∀ W, (S W).Nonempty ∧ ∀ a∈S W, rad a)
    (he : ∀ W : Finset A, ∀ x∈W, ∀ y, rad y → (∑ a∈S W, f (a*y*x)) = 0)
    (h : A → ℂ) (hh : h ∈ Submodule.span ℂ (Set.range fun g : A => fun x => f (x*g))) (W₀ : Finset A) :
    ∃ W : Finset A, W.Nonempty ∧ (∀ a∈W, rad a) ∧
      ∀ x∈W₀, ∀ y, rad y → (∑ a∈W, h (a*y*x)) = 0 := by
  classical
  have aux : ∃ L : Finset A, ∀ W : Finset A, L ⊆ W → ∀ x∈W₀, ∀ y, rad y → (∑ a∈S W, h (a*y*x)) = 0 := by
    induction hh using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,rfl⟩ := hu
      refine ⟨W₀.image (· * g),?_⟩
      intro W hw x hx y hy
      simpa only [mul_assoc] using he W (x*g) (hw (Finset.mem_image_of_mem (fun u => u*g) hx)) y hy
    | zero => exact ⟨∅,fun _ _ _ _ _ _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨L,hL⟩ := hu
      obtain ⟨L',hL'⟩ := hv
      refine ⟨L ∪ L',?_⟩
      intro W hw x hx y hy
      rw [Finset.union_subset_iff] at hw
      simp only [Pi.add_apply, Finset.sum_add_distrib, hL W hw.1 x hx y hy, hL' W hw.2 x hx y hy, add_zero]
    | smul c u _ hu =>
      obtain ⟨L,hL⟩ := hu
      refine ⟨L,?_⟩
      intro W hw x hx y hy
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hL W hw x hx y hy,mul_zero]
  obtain ⟨W,hW⟩ := aux
  exact ⟨S W,(hs W).1,(hs W).2,hW W (Finset.Subset.refl W)⟩

theorem admiss (V : Submodule ℂ (A → ℂ)) (L : Subgroup A)
    (J : ℕ → Subgroup A) (t : ℕ) (ht : J t ≤ L)
    (hfd : FiniteDimensional ℂ (fixed V (J t))) :
    ∃ U : Submodule ℂ (A → ℂ), FiniteDimensional ℂ U ∧ ∀ h, h∈U ↔ h∈V ∧ ∀ g∈L, T g h = h := by
  have le : fixed V L ≤ fixed V (J t) := by
    intro g hg
    have e : g ∈ V ∧ ∀ a∈L, T a g = g := hg
    exact ⟨e.1,fun a ha => e.2 a (ht ha)⟩
  exact ⟨fixed V L,FiniteDimensional.of_injective (Submodule.inclusion le)
    (Submodule.inclusion_injective le), fun _ => Iff.rfl⟩
end CPR