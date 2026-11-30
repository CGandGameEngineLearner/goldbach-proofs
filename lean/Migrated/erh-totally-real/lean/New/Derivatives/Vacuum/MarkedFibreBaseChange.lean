import New.Derivatives.Vacuum.MarkedCMConjugation

/-! # Comparing two marked fibres over a coefficient automorphism

Factor the two base changes of the integral group through one another.
Testing a point on the integral model then gives equality with the
pulled-back section. This lets the commutator of translations on the two
complex fibres be compared over the induced map of schemes. -/

noncomputable section
open AlgebraicGeometry CategoryTheory New
open scoped MonoidalCategory

namespace New.IsGroupBaseChange

variable {S U V : Scheme} {O : Type} [Ring O] {A : Over S} {Y : Over U} {Z : Over V}
  [AddObj A] [AddObj Y] [AddObj Z] [ModuleObj O A] [ModuleObj O Y] [ModuleObj O Z]
  {b : U ⟶ S} {d : V ⟶ S} {a : (Over.map b).obj Y ⟶ A} {a' : (Over.map d).obj Z ⟶ A}

/-- The comparison of the two fibres preserves the full scalar action. -/
theorem exists_comparison (h : IsGroupBaseChange b a) (h' : IsGroupBaseChange d a')
    (c : V ⟶ U) (w : c ≫ b = d) :
    ∃ f : (Over.map c).obj Z ⟶ Y, IsGroupBaseChange c f ∧ f.left ≫ a.left = a'.left := by
  let y : (Over.map b).obj ((Over.map c).obj Z) ⟶ A :=
    Over.homMk a'.left (by simp [Over.map, Category.assoc, w])
  let f : (Over.map c).obj Z ⟶ Y := h.pointEquiv.symm y
  have H : f.left ≫ a.left = a'.left :=
    congrArg Over.Hom.left (h.pointEquiv.apply_symm_apply y)
  refine ⟨f, ⟨?_, ?_⟩,H⟩
  · exact IsPullback.of_right (by simpa only [H, w] using h'.isPullback) f.w h.isPullback
  · intro T
    let i : (Over.map b).obj ((Over.map c).obj T) ⟶ (Over.map d).obj T :=
      Over.homMk (𝟙 T.left) (by simp [Over.map, Category.assoc, w])
    have eval (x : T ⟶ Z) : h.pointEquiv ((Over.map c).map x ≫ f) = i ≫ h'.pointEquiv x := by
      apply Over.OverMorphism.ext
      change (x.left ≫ f.left) ≫ a.left = 𝟙 _ ≫ (x.left ≫ a'.left)
      rw [Category.assoc, H, Category.id_comp]
    constructor
    · intro x y
      apply h.pointEquiv.injective
      simp only [map_add, eval, comp_add]
    · intro r x
      apply h.pointEquiv.injective
      simp only [map_smul, eval, ModuleObj.comp_smul]

end New.IsGroupBaseChange

namespace ERH.VacuumDescent.CubicalFibreModel

open New.Variety NumberField
variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
  {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- The projection between the two complex fibres is a base change by σ. A
point of the second fibre is the pullback of a given source point precisely
when their projections to the integral model are conjugate. -/
theorem exists_conjugateFibreProjection (σ : ℂ ≃+* ℂ) :
    let X := (Over.pullback (complexBase η)).obj M.group
    let Y := (Over.pullback (complexBase (σ.toRingHom.comp η))).obj M.group
    let b := specMap σ.toRingHom
    ∃ (f : (Over.map b).obj Y ⟶ X) (H : IsGroupBaseChange (R := ℤ) b f),
      f.left ≫ ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left =
        ((Over.mapPullbackAdj (complexBase (σ.toRingHom.comp η))).counit.app M.group).left ∧
      ∀ (x : ComplexPoint X) (y : ComplexPoint Y),
        H.pullSection x = y ↔
        b ≫ (complexPointEquiv (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase η)) x).left =
          (complexPointEquiv (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase (σ.toRingHom.comp η))) y).left := by
  intro X Y b
  let h := Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)
  let h' := Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase (σ.toRingHom.comp η))
  obtain ⟨f,H,fac⟩ := h.exists_comparison h' b (Spec.map_comp _ _).symm
  refine ⟨f,H,fac,fun x y ↦ ?_⟩
  have key := congrArg (fun k ↦ k ≫ ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left)
    (H.pullSection_comp x)
  rw [Category.assoc,fac,Category.assoc] at key
  rw [← (complexPointEquiv h').injective.eq_iff]
  constructor
  · intro he
    exact key.symm.trans ((complexPointEquiv_left h' _).symm.trans (congrArg Over.Hom.left he))
  · intro he
    apply Over.OverMorphism.ext
    rw [complexPointEquiv_left, key, ← complexPointEquiv_left]
    exact he

end ERH.VacuumDescent.CubicalFibreModel
