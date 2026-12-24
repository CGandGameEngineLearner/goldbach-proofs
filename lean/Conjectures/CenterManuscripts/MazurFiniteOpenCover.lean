import Mathlib

theorem Conjectures.CenterManuscripts.MazurFiniteOpenCover : (by
  classical
  exact ∀ (X G : Type) [AddCommGroup G] (e : X ≃ G) (S : Set X), S.Finite → Sᶜ.Finite → ∀ φ : X → G, ∀ x, φ x ∈ AddCommGroup.torsion G) := by
  intro X G _ e S hs hc φ x
  haveI : Finite X := Set.finite_univ_iff.mp (by simpa using hs.union hc)
  haveI : Finite G := Finite.of_surjective e e.surjective
  exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_of_finite _)
