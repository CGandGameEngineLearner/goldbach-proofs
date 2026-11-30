import Mathlib.RingTheory.PicardGroup
import New.Derivatives.Vacuum.PrincipalThetaModel
import New.Derivatives.Vacuum.VacuumDescent

/-! # Principalization of the integral theta pushforward -/

noncomputable section

open NumberField New CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace ERH.VacuumDescent

variable {W : Type} [Field W] [CharZero W]

/-- Flat extension identifies the tensor of an ideal with its extended ideal. -/
private def tensorIdealEquivMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] (I : Ideal R) : A ⊗[R] I ≃ₗ[A] I.map (algebraMap R A) := by
  let e := TensorProduct.AlgebraTensorModule.rid R A A
  let p := (I : Submodule R R).baseChange A
  have he : p.map e.toLinearMap = I.map (algebraMap R A) := by
    rw [show p = _ from Submodule.baseChange_eq_span A I, Submodule.map_span]
    change Submodule.span A _ = Ideal.span _
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by simp [e, Algebra.smul_def]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨1 ⊗ₜ[R] r, ⟨r, hr, rfl⟩, by simp [e, Algebra.smul_def]⟩
  exact (Submodule.toBaseChange.toLinearEquiv A I).trans
    ((Submodule.equivMapOfInjective e.toLinearMap e.injective p).trans (.ofEq _ _ he))

/-- A rank-one projective pushforward acquires a single integral frame after a
finite extension. The same extension works after every further enlargement. -/
theorem exists_basis_of_invertible_extension [IsAlgClosed W] (K : IntermediateField ℚ W) [NumberField K]
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] [Module.Invertible (𝓞 K) M] :
    ∃ (L : IntermediateField ℚ W) (_ : NumberField L) (h : K ≤ L),
      ∀ (T : IntermediateField ℚ W) [NumberField T] (j : L ≤ T),
        letI := (ringOfIntegersIncl (h.trans j)).toAlgebra
        Nonempty (Module.Basis Unit (𝓞 T) ((𝓞 T) ⊗[𝓞 K] M)) := by
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal (𝓞 K) M
  have hI : I ≠ ⊥ := by
    intro h
    have : Subsingleton I := h ▸ inferInstanceAs (Subsingleton (⊥ : Ideal (𝓞 K)))
    have : Subsingleton M := e.injective.subsingleton
    exact one_ne_zero (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m ↦ Subsingleton.elim ((1 : 𝓞 K) • m) (0 • m))
  obtain ⟨L, _, h, g, hg, hi⟩ := exists_intermediateField_principalizing_ideal K I hI
  refine ⟨L, inferInstance, h, ?_⟩
  intro T _ j
  let := (ringOfIntegersIncl (h.trans j)).toAlgebra
  have inj {F G : IntermediateField ℚ W} (u : F ≤ G) : Function.Injective (ringOfIntegersIncl u) :=
    fun _ _ eq ↦ RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 G ↦ ((z : G) : W)) eq))
  have : Module.IsTorsionFree (𝓞 K) (𝓞 T) := Module.isTorsionFree_iff_algebraMap_injective.mpr (inj _)
  let J := I.map (ringOfIntegersIncl (h.trans j))
  have hJ : J = Ideal.span {ringOfIntegersIncl j g} := by
    dsimp only [J]
    rw [ideal_map_ringOfIntegersIncl_comp h j, hi, Ideal.map_span, Set.image_singleton]
  have : J.IsPrincipal := ⟨_, hJ⟩
  have ne : J ≠ ⊥ := hJ ▸ Ideal.span_singleton_eq_bot.not.mpr ((map_ne_zero_iff _ (inj j)).mpr hg)
  let t : ((𝓞 T) ⊗[𝓞 K] M) ≃ₗ[𝓞 T] J :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (𝓞 T) (𝓞 T)) e).trans
      (tensorIdealEquivMap I)
  exact ⟨(Module.Basis.singleton Unit (𝓞 T)).map ((Ideal.isoBaseOfIsPrincipal ne).trans t.symm)⟩

open scoped MonoidalCategory

namespace PrincipalThetaModel

variable {K T : IntermediateField ℚ W} [NumberField K] [NumberField T]
variable (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A]
variable {I : Type} (N : New.LineBundle A.left I)

/-- The integral abelian scheme after extending the coefficient field. -/
abbrev groupOver (i : K ≤ T) :=
  (Over.pullback (specMap (ringOfIntegersIncl i))).obj A

/-- Pullback of the same integral line to the extended group. -/
abbrev lineOver (i : K ≤ T) : New.LineBundle (groupOver A i).left I :=
  N.pull (pullback.fst A.hom (specMap (ringOfIntegersIncl i)))

/-- Pulling back the good integral model preserves the rigidification at zero
and the symmetry of the line. Only its pushforward needs a new generator. -/
def ofBaseChange (i : K ≤ T)
    (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
    (hr : (N.pull (0 : 𝟙_ _ ⟶ A).left).IsFrame r)
    (hs : (N.pull (-𝟙 A).left).IsIsomorphic N)
    (b : Module.Basis Unit (𝓞 T) ((lineOver A N i).H0 (𝓞 T))) : PrincipalThetaModel T := by
  let f := specMap (ringOfIntegersIncl i)
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := A) f
  let p := ((Over.mapPullbackAdj f).counit.app A).left
  have hzero : (0 : 𝟙_ _ ⟶ groupOver A i).left ≫ p = f ≫ (0 : 𝟙_ _ ⟶ A).left := by
    simpa only [map_zero] using h.pullSection_comp 0
  have hneg : (-𝟙 (groupOver A i)).left ≫ p = p ≫ (-𝟙 A).left := by
    let π : (Over.map f).obj (groupOver A i) ⟶ A := (Over.mapPullbackAdj f).counit.app A
    have comm : (Over.map f).map (-𝟙 (groupOver A i)) ≫ π = π ≫ (-𝟙 A) := by
      calc
        _ = h.pointEquiv (-𝟙 (groupOver A i)) := rfl
        _ = -h.pointEquiv (𝟙 (groupOver A i)) := h.pointEquiv.map_neg _
        _ = -π := congrArg Neg.neg (by change (Over.map f).map (𝟙 _) ≫ π = π; simp)
        _ = _ := by rw [AddGrpObj.comp_neg, Category.comp_id]
    exact congrArg CommaMorphism.left comm
  refine ⟨groupOver A i, I, lineOver A N i, fun k ↦ (r k).pull f, ?_, ?_, b⟩
  · change ((N.pull p).pull _).IsFrame _
    rw [← New.LineBundle.pull_comp, hzero, New.LineBundle.pull_comp]
    exact hr.pull f
  · apply New.LineBundle.picClass_eq_iff.mp
    change ((N.pull p).pull _).picClass = (N.pull p).picClass
    rw [← New.LineBundle.pull_comp, hneg, New.LineBundle.pull_comp]
    exact congrArg (New.Pic.pull p) (New.LineBundle.picClass_eq_iff.mpr hs)

omit [IsAbelianScheme A] in
/-- The integral generator of the pulled-back theta line exists at every stage
above one principalizing field if the invertible pushforward commutes with that
base change. The pullback comparison is only needed at the chosen extension. -/
theorem exists_basis_on_good_model [IsAlgClosed W] [Module.Invertible (𝓞 K) (N.H0 (𝓞 K))] :
    ∃ (L : IntermediateField ℚ W) (_ : NumberField L) (h : K ≤ L),
      ∀ (T : IntermediateField ℚ W) [NumberField T] (j : L ≤ T),
        letI := (ringOfIntegersIncl (h.trans j)).toAlgebra
        (((𝓞 T) ⊗[𝓞 K] (N.H0 (𝓞 K))) ≃ₗ[𝓞 T] ((lineOver A N (h.trans j)).H0 (𝓞 T))) →
          Nonempty (Module.Basis Unit (𝓞 T) ((lineOver A N (h.trans j)).H0 (𝓞 T))) := by
  obtain ⟨L, _, h, gen⟩ := exists_basis_of_invertible_extension K (N.H0 (𝓞 K))
  refine ⟨L, inferInstance, h, ?_⟩
  intro T _ j bc
  exact (gen T j).map (fun b ↦ b.map bc)

/-- A good symmetric rigidified line with invertible pushforward has a principal
model after one finite extension, functorially in the choice of larger field
at the level of the abelian scheme and line. The basis need not be canonical. -/
theorem exists_principalModel_of_good_extension [IsAlgClosed W] [Module.Invertible (𝓞 K) (N.H0 (𝓞 K))]
    (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
    (hr : (N.pull (0 : 𝟙_ _ ⟶ A).left).IsFrame r)
    (hs : (N.pull (-𝟙 A).left).IsIsomorphic N) :
    ∃ (L : IntermediateField ℚ W) (_ : NumberField L) (h : K ≤ L),
      ∀ (T : IntermediateField ℚ W) [NumberField T] (j : L ≤ T),
        letI := (ringOfIntegersIncl (h.trans j)).toAlgebra
        (((𝓞 T) ⊗[𝓞 K] (N.H0 (𝓞 K))) ≃ₗ[𝓞 T] ((lineOver A N (h.trans j)).H0 (𝓞 T))) →
        ∃ b : Module.Basis Unit (𝓞 T) ((lineOver A N (h.trans j)).H0 (𝓞 T)),
          let D := ofBaseChange A N (h.trans j) r hr hs b
          D.group = groupOver A (h.trans j) ∧ D.section = (b ()).val := by
  obtain ⟨L, _, h, gen⟩ := exists_basis_on_good_model A N
  refine ⟨L, inferInstance, h, ?_⟩
  intro T _ j bc
  obtain ⟨b⟩ := gen T j bc
  exact ⟨b, rfl, rfl⟩

end PrincipalThetaModel

end ERH.VacuumDescent
