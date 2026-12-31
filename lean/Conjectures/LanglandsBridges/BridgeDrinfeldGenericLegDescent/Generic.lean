import Mathlib

namespace GD

theorem basisLift {C L Ω I : Type} [Field C] [Field L] [Algebra C L]
    [Field Ω] [Algebra C Ω] [IsAlgClosed Ω]
    {x : I → L} {y : I → Ω}
    (hx : IsTranscendenceBasis C x) (hy : AlgebraicIndependent C y) :
    ∃ f : L →ₐ[C] Ω, ∀ i, f (x i) = y i := by
  let D := IntermediateField.adjoin C (Set.range x)
  haveI : Algebra.IsAlgebraic D L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mpr hx.isAlgebraic
  let E := IntermediateField.adjoin C (Set.range y)
  let g : D →ₐ[C] Ω := E.val.comp (hy.aevalEquivField.toAlgHom.comp hx.1.reprField)
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) g
  refine ⟨f, fun i => ?_⟩
  let p := algebraMap (MvPolynomial I C) (FractionRing (MvPolynomial I C)) (MvPolynomial.X i)
  have h := DFunLike.congr_fun hf (hx.1.aevalEquivField p)
  change f (hx.1.aevalEquivField p).val =
    (hy.aevalEquivField (hx.1.aevalEquivField.symm (hx.1.aevalEquivField p))).val at h
  rw [AlgEquiv.symm_apply_apply] at h
  simpa [p] using h

theorem basisField (C I : Type) [Field C] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra C Ω) (_ : IsAlgClosed Ω)
      (y : I → Ω), IsTranscendenceBasis C y := by
  let P := MvPolynomial I C
  let Q := FractionRing P
  let Ω := AlgebraicClosure Q
  haveI : Algebra.IsAlgebraic P Q :=
    (IsFractionRing.comap_isAlgebraic_iff (K := Q)).mpr inferInstance
  have hQ := (IsTranscendenceBasis.mvPolynomial I C).algebraMap_comp (A := Q)
  have hΩ := hQ.algebraMap_comp (A := Ω)
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, _, hΩ⟩

theorem basisFunc (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (L : Type) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [IsAlgClosure F L] :
    IsTranscendenceBasis k (fun _ : Unit =>
      algebraMap F L (algebraMap (RatFunc k) F RatFunc.X)) := by
  haveI : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).mpr inferInstance
  have ht := (IsTranscendenceBasis.polynomial Unit k).algebraMap_comp (A := RatFunc k)
  have ht' : IsTranscendenceBasis k (fun _ : Unit => (RatFunc.X : RatFunc k)) := by
    simpa only [Function.comp_def, RatFunc.algebraMap_X] using ht
  exact (ht'.algebraMap_comp (A := F)).algebraMap_comp (A := L)

theorem generic : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
      [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
      [IsScalarTower (Polynomial k) (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F],
    (∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) →
    ∀ (L : Type) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
      [IsAlgClosure F L] (I : Type) [Fintype I] [Nonempty I],
    let t := algebraMap (RatFunc k) F RatFunc.X
    let j := algebraMap F L
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω)
      (u : I → L →ₐ[k] Ω),
      (∀ i h z, IsAlgebraic k z → u i z = u h z) ∧
      AlgebraicIndependent k (fun i => u i (j t)) ∧
      ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i (j t)))) z) := by
  classical
  intro k F _ _ _ _ _ _ _ _ _ _ hconst L _ _ _ _ _ I _ _ t j
  let C := algebraicClosure k L
  obtain ⟨Ω, hfield, hAlg, hclosed, y, hy⟩ := basisField C I
  letI : Algebra k Ω := (algebraMap C Ω).comp (algebraMap k C) |>.toAlgebra
  haveI : IsScalarTower k C Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hb : IsTranscendenceBasis k (fun _ : Unit => j t) := basisFunc k F L
  have hb' := (Algebra.IsAlgebraic.isTranscendenceBasis_iff k C).mp hb
  have he (i : I) : ∃ f : L →ₐ[C] Ω, f (j t) = y i := by
    obtain ⟨f, hf⟩ := basisLift hb' (hy.1.comp (fun _ : Unit => i) (Function.injective_of_subsingleton _))
    exact ⟨f, hf ()⟩
  choose f hf using he
  have hy' : IsTranscendenceBasis k y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff k C).mpr hy
  refine ⟨Ω, hfield, inferInstance, hclosed, fun i => (f i).restrictScalars k, ?_, ?_⟩
  · intro i h z hz
    let a : C := ⟨z, mem_algebraicClosure_iff.mpr hz⟩
    exact ((f i).commutes a).trans ((f h).commutes a).symm
  · change AlgebraicIndependent k (fun i => f i (j t)) ∧
      ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => f i (j t)))) z
    rw [funext hf]
    exact ⟨hy'.1, hy'.isAlgebraic.1⟩

end GD
