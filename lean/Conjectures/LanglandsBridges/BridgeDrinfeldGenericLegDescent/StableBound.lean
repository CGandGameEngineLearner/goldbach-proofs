import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Bound

namespace GD

theorem pull_int {B N Ω : Type} [Field B] [Field N] [Field Ω] [Algebra B N] [Algebra B Ω]
    (f : N →ₐ[B] Ω) (t x : N)
    (hx : IsIntegral (Algebra.adjoin B {f t}) (f x)) : IsIntegral (Algebra.adjoin B {t}) x := by
  let R := Algebra.adjoin B ({t} : Set N)
  have h : IsIntegral (R.map f) (f x) := by
    unfold R
    rw [AlgHom.map_adjoin, Set.image_singleton]
    exact hx
  let e := R.equivMapOfInjective f f.injective
  letI : Algebra R Ω := (f.toRingHom.comp (algebraMap R N)).toAlgebra
  have hx' : IsIntegral R (f x) :=
    (e.toRingEquiv.isIntegral_iff (S := Ω) rfl (f x)).mpr h
  exact RingHom.IsIntegralElem.of_map (f := algebraMap R N) (g := f.toRingHom) f.injective hx'

set_option maxHeartbeats 400000 in
theorem orbit_finite {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]
    (t : Ω) (ht : Transcendental B t)
    (M : IntermediateField (IntermediateField.adjoin B {t}) Ω)
    [FiniteDimensional (IntermediateField.adjoin B {t}) M]
    (x : ℕ → Ω) (hm : ∀ n, x n ∈ M) (d : ℕ)
    (hint : ∀ n, IsIntegral (Algebra.adjoin B {t}) (x n) ∧
      IsIntegral (Algebra.adjoin B {t⁻¹}) ((t⁻¹)^d * x n)) :
    FiniteDimensional B (Submodule.span B (Set.range x)) := by
  let F := IntermediateField.adjoin B ({t} : Set Ω)
  let t' : M := algebraMap F M (⟨t,IntermediateField.mem_adjoin_simple_self B t⟩ : F)
  let f : M →ₐ[B] Ω := M.val.restrictScalars B
  have he : f t' = t := rfl
  let A := IntermediateField.adjoin B ({t'} : Set M)
  have hA : A.map f = F := by
    unfold A
    rw [IntermediateField.adjoin_map,Set.image_singleton,he]
  have ha (a : F) : algebraMap F M a ∈ A := by
    have hh : a.val ∈ A.map f := hA.ge a.property
    obtain ⟨b,hb,hba⟩ := hh
    have eq : b = algebraMap F M a := f.injective hba
    exact eq ▸ hb
  let φ : F →+* A := (algebraMap F M).codRestrict A ha
  letI : Algebra F A := φ.toAlgebra
  haveI : IsScalarTower F A M := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  haveI : FiniteDimensional A M := Module.Finite.of_restrictScalars_finite F A M
  have ht' : Transcendental B t' := fun hz => ht (hz.algHom f)
  let V := Submodule.span B {y : M | IsIntegral (Algebra.adjoin B {t'}) y ∧
    IsIntegral (Algebra.adjoin B {t'⁻¹}) ((t'⁻¹)^d*y)}
  haveI : FiniteDimensional B V := bound t' ht' d
  apply Submodule.finiteDimensional_of_le (S₂ := V.map f.toLinearMap)
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  let y : M := ⟨x n,hm n⟩
  refine ⟨y,Submodule.subset_span ⟨pull_int f t' y (hint n).1,?_⟩,rfl⟩
  apply pull_int f
  rw [map_mul,map_pow,map_inv₀,he]
  exact (hint n).2

end GD
