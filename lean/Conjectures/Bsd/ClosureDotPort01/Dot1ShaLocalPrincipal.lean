import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Conjectures.Bsd.ClosureShaLocalCoboundary
noncomputable section
open CategoryTheory TopRep ContinuousCohomology
open OAI.NumberTheory.ShaCohomology
namespace Dot1ShaS2
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep ℤ G}
theorem rep_difference_principal_iff (x y : continuousCohomology 1 X) :
    x = y ↔ ∃ P : X, ∀ g : G,
      eval (rep x) g - eval (rep y) g = X.ρ g P - P := by
  have hπ : (π X 1).hom (rep x - rep y) = x - y := by
    rw [map_sub, pi_rep, pi_rep]
  have h := OAI.NumberTheory.ShaCohomology.zero_iff (rep x - rep y)
  rw [hπ] at h
  have heval (g : G) : eval (rep x - rep y) g =
      eval (rep x) g - eval (rep y) g := by
    change (((homogeneousCochains X).iCycles 1).hom (rep x - rep y)).val 1 g =
      (((homogeneousCochains X).iCycles 1).hom (rep x)).val 1 g -
      (((homogeneousCochains X).iCycles 1).hom (rep y)).val 1 g
    rw [map_sub] <;> rfl
  constructor
  · intro hxy
    obtain ⟨P, hP⟩ := h.mp (sub_eq_zero.mpr hxy)
    exact ⟨P, fun g => (heval g).symm.trans (hP g)⟩
  · rintro ⟨P, hP⟩
    exact sub_eq_zero.mp (h.mpr ⟨P, fun g => (heval g).trans (hP g)⟩)
theorem sha_local_principal_all {K V : Type} [Field K]
    (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    (x : continuousCohomology 1 A)
    (hx : x ∈ tateShafarevich f A 1) :
    ∀ v : V, ∃ P : A, ∀ g : Field.absoluteGaloisGroup (f v),
      eval (rep x) (Field.absoluteGaloisGroup.map (algebraMap K (f v)) g) =
        A.ρ (Field.absoluteGaloisGroup.map (algebraMap K (f v)) g) P - P := by
  intro v
  exact OAI.NumberTheory.ShaCohomology.local_zero x
    (Field.absoluteGaloisGroup.map (algebraMap K (f v)))
    ((mem_tateShafarevich f A 1 x).mp hx v)
end Dot1ShaS2
