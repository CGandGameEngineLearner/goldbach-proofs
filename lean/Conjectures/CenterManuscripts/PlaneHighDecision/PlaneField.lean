import Conjectures.CenterManuscripts.PlaneHighDecision.Pole
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem linear_irred (a : K) : Irreducible (X (0 : Fin 2) - C a : PlaneRing K) := by
  apply irreducible_of_totalDegree_eq_one
  · rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
    simp
  · intro r hr
    by_contra hn
    have hz : r = 0 := not_not.mp (fun h => hn (isUnit_iff_ne_zero.mpr h))
    have h := hr (Finsupp.single 0 1)
    have hnz : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro he
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
      simp at this
    simp [hz, coeff_X, coeff_C, hnz] at h

theorem no_two_constants (p : PlaneRing K) (hp : Irreducible p) (a b : K)
    (h₀ : p ∣ X 0 - C a) (h₁ : p ∣ X 1 - C b) : False := by
  have h := (Irreducible.dvd_irreducible_iff_associated hp (linear_irred a)).mp h₀
  obtain ⟨q, hq⟩ := h.symm.dvd.trans h₁
  have he := congrArg (eval ![a,b+1]) hq
  simp at he

theorem two_dependent (v : Fin 2 → F) (hn : ¬AlgebraicIndependent K v)
    {i j : Fin 2} (hne : i ≠ j) (hi : Transcendental K (v i)) :
    IsAlgebraic K⟮v i⟯ (v j) := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra h
  apply hn
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image j).mpr
  have hall : ∀ k : Fin 2, k ≠ j → k = i := by
    intro k hk
    omega
  constructor
  · let : Unique {k : Fin 2 // k ≠ j} :=
      ⟨⟨⟨i, hne⟩⟩, fun k => Subtype.ext (hall _ k.prop)⟩
    exact algebraicIndependent_unique_type_iff.mpr hi
  · have he : v '' ({j} : Set (Fin 2))ᶜ = {v i} := by
      ext u
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact congrArg v (hall k hk)
      · rintro rfl
        exact ⟨i, hne, rfl⟩
    rw [he]
    exact h

theorem dim_of_finite {t : F} (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ F] :
    dimensionOne K F := by
  let g : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
  let : Algebra (RatFunc K) F := g.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  let e := RatFunc.algEquivOfTranscendental t ht
  have he : algebraMap (RatFunc K) F =
      (algebraMap K⟮t⟯ F).comp e.toAlgHom.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
    apply RingHom.ext
    intro p
    change g (algebraMap (Polynomial K) (RatFunc K) p) = (e (algebraMap _ _ p) : F)
    rw [show g (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.aeval t p from
      IsFractionRing.lift_algebraMap (g := (Polynomial.aeval (R := K) t).toRingHom)
        (transcendental_iff_injective.mp ht) p]
    rw [show e (algebraMap (Polynomial K) (RatFunc K) p) =
      Polynomial.aeval (AdjoinSimple.gen K t) p from
      RatFunc.algEquivOfTranscendental_algebraMap t ht p]
    exact Polynomial.aeval_algebraMap_apply F (AdjoinSimple.gen K t) p
  have : FunctionField K F := by
    apply RingHom.finite_algebraMap.mp
    rw [he]
    exact (RingHom.finite_algebraMap.mpr inferInstance).comp e.toRingEquiv.finite
  intro x hx z
  have := FunctionField.finiteDimensional_of_adjoin_transcendental hx
  exact IsAlgebraic.of_finite _ _

theorem finite_of_generators (v : Fin 2 → F) (hn : ¬AlgebraicIndependent K v)
    (hg : ∀ L : IntermediateField K F, (∀ i, v i ∈ L) → L = ⊤)
    (i : Fin 2) (hi : Transcendental K (v i)) : FiniteDimensional K⟮v i⟯ F := by
  have ha (j : Fin 2) : IsIntegral K⟮v i⟯ (v j) := by
    by_cases h : i = j
    · subst j
      exact isIntegral_algebraMap (x := (⟨_, mem_adjoin_simple_self K (v i)⟩ : K⟮v i⟯))
    · exact isAlgebraic_iff_isIntegral.mp (two_dependent v hn h hi)
  let L := IntermediateField.adjoin K⟮v i⟯ (Set.range v)
  have hf : FiniteDimensional K⟮v i⟯ L := finiteDimensional_adjoin (by
    rintro _ ⟨j, rfl⟩
    exact ha j)
  have he : L = ⊤ := by
    have hr := hg (L.restrictScalars K) (fun j => subset_adjoin _ _ ⟨j, rfl⟩)
    exact top_unique fun x _ => show x ∈ L.restrictScalars K by rw [hr]; trivial
  rw [he] at hf
  exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap
    IntermediateField.topEquiv.surjective

end Conjectures.CenterManuscripts.PlaneHighAux
