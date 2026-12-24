import Conjectures.Bsd.ClosureDotPort01.Dot1QbarRestrict
import Conjectures.Bsd.ClosureShaLocalCoboundary

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   OAI/NumberTheory/ShaFiniteness/Descent/Lift.lean (Apache-2.0).
   Continuous homogeneous cochain evaluation and exact Krull basis are used. -/
noncomputable section
namespace DOT1.CanonicalSmooth
open CategoryTheory TopRep ContinuousCohomology Filter
open OAI.NumberTheory.ShaCohomology OAI.NumberTheory.ShaFiniteness
open scoped Topology

theorem eval_smooth (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {X : TopRep ℤ (Field.absoluteGaloisGroup ℚ)} [DiscreteTopology X]
    (a : cocycles X 1) :
    ∃ K : Amb, NumberField K ∧ ∀ g : AutC, Fixes g K →
      eval a (Dot1ShaS2.qbar_restrict j g) = 0 := by
  have h0 : eval a (1 : Field.absoluteGaloisGroup ℚ) = 0 := by
    have he := OAI.NumberTheory.ShaCohomology.diff a 1 1
    change eval a 1 = eval a 1 - eval a 1 at he
    simpa only [sub_self] using he
  have hc : IsLocallyConstant (fun σ : Field.absoluteGaloisGroup ℚ => eval a σ) :=
    (IsLocallyConstant.iff_continuous _).mpr (eval a).continuous
  obtain ⟨L,hfin,h⟩ := (krullTopology_mem_nhds_one_iff ℚ (AlgebraicClosure ℚ) _).1
    (hc.eventually_eq 1)
  letI : FiniteDimensional ℚ L := hfin
  letI : FiniteDimensional ℚ (L.map j) := (L.equivMap j).toLinearEquiv.finiteDimensional
  refine ⟨L.map j, NumberField.of_module_finite ℚ _, ?_⟩
  intro g hg
  have hmem : Dot1ShaS2.qbar_restrict j g ∈ L.fixingSubgroup := by
    apply (L.mem_fixingSubgroup_iff _).2
    intro x hx
    apply j.injective
    exact (Dot1ShaS2.qbar_restrict_spec j g x).trans (hg _ ⟨x,hx,rfl⟩)
  exact (h hmem).trans h0

theorem canonical_rep_smooth (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    {X : TopRep ℤ (Field.absoluteGaloisGroup ℚ)} [DiscreteTopology X]
    (ξ : continuousCohomology 1 X) {P : Type*} [AddMonoid P] (ι : X →+ P) :
    ∃ K : Amb, NumberField K ∧ ∀ g : AutC, Fixes g K →
      ι (eval (rep ξ) (Dot1ShaS2.qbar_restrict j g)) = 0 := by
  obtain ⟨K,hK,h⟩ := eval_smooth j (rep ξ)
  exact ⟨K,hK,fun g hg => (congrArg ι (h g hg)).trans (map_zero ι)⟩

end DOT1.CanonicalSmooth
