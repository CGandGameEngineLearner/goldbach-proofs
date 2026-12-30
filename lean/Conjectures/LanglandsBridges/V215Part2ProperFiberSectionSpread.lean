import Mathlib
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.EtaleCohomology.Descent.RepresentedGeometricFiberProper

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomology

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.V215Part2ProperFiberSectionSpread : (by
  classical
  exact
    ∀ (S X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom (X) (S)) [AlgebraicGeometry.IsProper f]
      (p : Quiver.Hom (Y) (X)) [AlgebraicGeometry.IsFinite p] [AlgebraicGeometry.Etale p]
      (K : Type) [Field K] [IsSepClosed K] (s : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (S))
      (a : Quiver.Hom (CategoryTheory.Limits.pullback f s) (Y)),
      CategoryTheory.CategoryStruct.comp a p = CategoryTheory.Limits.pullback.fst f s →
      ∃ (U : AlgebraicGeometry.Scheme.{0}) (g : Quiver.Hom (U) (S)) (_ : AlgebraicGeometry.Etale g)
        (u : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (U)) (hu : CategoryTheory.CategoryStruct.comp u g = s)
        (t : Quiver.Hom (CategoryTheory.Limits.pullback f g) (Y)),
        CategoryTheory.CategoryStruct.comp t p = CategoryTheory.Limits.pullback.fst f g ∧
        CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst f s) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.snd f s) u)
          (by rw [CategoryTheory.Category.assoc, hu, CategoryTheory.Limits.pullback.condition])) t = a) := by
  classical
  intro S X Y f hf p hp he K hK hK' s a ha
  letI : IsFiniteEtale p := by constructor <;> assumption
  let V := FiniteEtale.mk p
  let W := (finiteEtaleToEtale X).obj V
  let Φ := Scheme.pointSmallEtale s
  let P := ((etaleSetPushforward f).obj (X.smallEtaleTopology.yoneda.obj W)).obj
  let d : pullback s f ⟶ pullback f s :=
    pullback.lift (pullback.snd s f) (pullback.fst s f) pullback.condition.symm
  let e : pullback f s ⟶ pullback s f :=
    pullback.lift (pullback.snd f s) (pullback.fst f s) pullback.condition.symm
  have hd : d ≫ pullback.fst f s = pullback.snd s f := pullback.lift_fst _ _ _
  let A : Over.mk (pullback.snd s f) ⟶ (Scheme.Etale.forget X).obj W :=
    Over.homMk (d ≫ a) (by
      change (d ≫ a) ≫ p = pullback.snd s f
      rw [Category.assoc, ha, hd])
  obtain ⟨x, hx⟩ :=
    (etaleSetPushforwardRepresentableFiberSections_bijective f s V).2 A
  obtain ⟨U, v, b, b', hb, hb'⟩ := Φ.toPresheafFiber_jointly_surjective₂ (P := P) x x
  subst x
  change (etaleBaseChange f).obj U ⟶ W at b
  have hcmp := ConcreteCategory.congr_hom
    (toPresheafFiber_etaleSetPushforwardRepresentableFiberSections f s W U v) b
  let m : pullback s f ⟶ pullback U.hom f := ((Over.pullback f).map v).left
  have hm : m ≫ b.left = d ≫ a :=
    congrArg (fun k => k.left) (hcmp.symm.trans hx)
  have hm₁ : m ≫ pullback.fst U.hom f = pullback.fst s f ≫ v.left :=
    pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd U.hom f = pullback.snd s f :=
    pullback.lift_snd _ _ _
  have hv : v.left ≫ U.hom = s := v.w
  let c : pullback f U.hom ⟶ pullback U.hom f :=
    pullback.lift (pullback.snd f U.hom) (pullback.fst f U.hom) pullback.condition.symm
  have hc : c ≫ pullback.snd U.hom f = pullback.fst f U.hom := pullback.lift_snd _ _ _
  have hw : b.left ≫ p = pullback.snd U.hom f := b.w
  refine ⟨U.left, U.hom, inferInstance, v.left, hv, c ≫ b.left, ?_, ?_⟩
  · exact (Category.assoc c b.left p).trans ((congrArg (c ≫ ·) hw).trans hc)
  · let l : pullback f s ⟶ pullback f U.hom :=
      pullback.lift (pullback.fst f s) (pullback.snd f s ≫ v.left)
        (by exact (pullback.condition (f := f) (g := s)).trans ((congrArg (pullback.snd f s ≫ ·) hv.symm).trans (Category.assoc _ _ _).symm))
    have heq : l ≫ c = e ≫ m := by
      apply pullback.hom_ext
      · erw [Category.assoc, Category.assoc e, hm₁]
        dsimp only [l, c, e]
        erw [pullback.lift_fst, pullback.lift_snd, ← Category.assoc, pullback.lift_fst]
      · erw [Category.assoc, Category.assoc e, hm₂]
        dsimp only [l, c, e]
        erw [pullback.lift_snd, pullback.lift_fst, pullback.lift_snd]
    have hid : e ≫ d = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [e, d]
    change l ≫ c ≫ b.left = a
    erw [← Category.assoc, heq, Category.assoc, hm, ← Category.assoc, hid, Category.id_comp]
