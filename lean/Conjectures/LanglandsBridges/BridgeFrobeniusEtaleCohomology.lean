import Mathlib
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.EtaleTopologicalInvariance

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

private theorem etExt (Z : AlgebraicGeometry.Scheme.{0}) :
    HasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1}) := by
  let _ : IsGrothendieckAbelian.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1,1,0,2,1} Z.smallEtaleTopology AddCommGrpCat.{1}
  exact IsGrothendieckAbelian.hasExt.{1} _

private theorem etEquiv {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [HasExt.{1} C] [HasExt.{1} D]
    (E : C ≌ D) (X : C) (Y : D) (a : E.functor.obj X ≅ Y) (n : ℕ) :
    ∃ e : ∀ A : D, Ext Y A n ≃+ Ext X (E.inverse.obj A) n,
      ∀ (A B : D) (f : A ⟶ B) (x : Ext Y A n),
      e B (x.comp (Ext.mk₀ f) (add_zero n)) =
        (e A x).comp (Ext.mk₀ (E.inverse.map f)) (add_zero n) := by
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
  let e (A : D) : Ext Y A n ≃+ Ext (E.functor.obj X) A n :=
    { toFun := fun t => (Ext.mk₀ a.hom).comp t (zero_add n)
      invFun := fun t => (Ext.mk₀ a.inv).comp t (zero_add n)
      left_inv := by intro t; simp
      right_inv := by intro t; simp
      map_add' := by intros; exact Ext.comp_add .. }
  refine ⟨fun A => (e A).trans E.toAdjunction.extEquiv, ?_⟩
  intro A B f x
  change E.toAdjunction.extEquiv ((Ext.mk₀ a.hom).comp (x.comp (Ext.mk₀ f) (add_zero n)) (zero_add n)) = _
  rw [← Ext.comp_assoc_of_third_deg_zero,E.toAdjunction.extEquiv_naturality_right₀]
  rfl

private theorem etaleCoh (X Y : AlgebraicGeometry.Scheme.{0})
    (B : CategoryTheory.Equivalence Y.Etale X.Etale)
    [B.functor.IsDenseSubsite Y.smallEtaleTopology X.smallEtaleTopology] :
  (by
    classical
    exact (
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun Z : AlgebraicGeometry.Scheme.{0} => CategoryTheory.Sheaf (J Z) AddCommGrpCat.{1}
      ∃ S : CategoryTheory.Equivalence (Sh X) (Sh Y),
        (∃ α : ∀ A : Sh X, CategoryTheory.Iso (S.functor.obj A).obj (B.functor.op.comp A.obj),
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (U : Y.Etale),
          CategoryTheory.CategoryStruct.comp
            ((S.functor.map h).hom.app (Opposite.op U)) ((α C).hom.app (Opposite.op U)) =
          CategoryTheory.CategoryStruct.comp ((α A).hom.app (Opposite.op U))
            (h.hom.app (Opposite.op (B.functor.obj U)))) ∧
        ∃ (_ : CategoryTheory.HasExt.{1} (Sh X)) (_ : CategoryTheory.HasExt.{1} (Sh Y)),
        ∀ n : ℕ, ∃ e : ∀ A : Sh X, CategoryTheory.Sheaf.H A n ≃+
          CategoryTheory.Sheaf.H (S.functor.obj A) n,
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (x : CategoryTheory.Sheaf.H A n),
            e C (CategoryTheory.Sheaf.H.map h n x) =
              CategoryTheory.Sheaf.H.map (S.functor.map h) n (e A x))) := by
  intro J Sh
  let hx : HasExt.{1} (Sh X) := etExt X
  let hy : HasExt.{1} (Sh Y) := etExt Y
  let S := Functor.IsDenseSubsite.sheafEquiv (J Y) (J X) B.functor AddCommGrpCat.{1}
  refine ⟨S.symm,⟨fun A => Iso.refl _,?_⟩,hx,hy,?_⟩
  · intro A C h U
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro n
    let e := equivCommuteConstant (J Y) AddCommGrpCat.{1} (J X) B.functor
      (terminalIsTerminal (C := Y.Etale)) (IsTerminal.isTerminalObj B.functor _ terminalIsTerminal)
    exact etEquiv S _ _ (e.app (AddCommGrpCat.of (ULift ℤ))) n

theorem Conjectures.LanglandsBridges.BridgeFrobeniusEtaleCohomology : (by
  classical
  exact
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X Y),
    AlgebraicGeometry.IsIntegralHom f → AlgebraicGeometry.Surjective f →
    AlgebraicGeometry.UniversallyInjective f →
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun Z : AlgebraicGeometry.Scheme.{0} => CategoryTheory.Sheaf (J Z) AddCommGrpCat.{1}
    ∃ (B : CategoryTheory.Equivalence Y.Etale X.Etale)
      (p : ∀ U : Y.Etale, Quiver.Hom (B.functor.obj U).left U.left),
      (∀ U, CategoryTheory.IsPullback (p U) (B.functor.obj U).hom U.hom f) ∧
      (∀ (U V : Y.Etale) (g : Quiver.Hom U V),
        CategoryTheory.CategoryStruct.comp (p U) g.left =
        CategoryTheory.CategoryStruct.comp (B.functor.map g).left (p V)) ∧
      (∀ (U : Y.Etale) (ι : Type 1) (V : ι → Y.Etale)
          (g : ∀ i, Quiver.Hom (V i) U),
        CategoryTheory.Sieve.ofArrows V g ∈ J Y U ↔
          CategoryTheory.Sieve.ofArrows (fun i => B.functor.obj (V i))
            (fun i => B.functor.map (g i)) ∈ J X (B.functor.obj U)) ∧
      ∃ S : CategoryTheory.Equivalence (Sh X) (Sh Y),
        (∃ α : ∀ A : Sh X, CategoryTheory.Iso (S.functor.obj A).obj (B.functor.op.comp A.obj),
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (U : Y.Etale),
          CategoryTheory.CategoryStruct.comp
            ((S.functor.map h).hom.app (Opposite.op U)) ((α C).hom.app (Opposite.op U)) =
          CategoryTheory.CategoryStruct.comp ((α A).hom.app (Opposite.op U))
            (h.hom.app (Opposite.op (B.functor.obj U)))) ∧
        ∃ (_ : CategoryTheory.HasExt.{1} (Sh X)) (_ : CategoryTheory.HasExt.{1} (Sh Y)),
        ∀ n : ℕ, ∃ e : ∀ A : Sh X, CategoryTheory.Sheaf.H A n ≃+
          CategoryTheory.Sheaf.H (S.functor.obj A) n,
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (x : CategoryTheory.Sheaf.H A n),
            e C (CategoryTheory.Sheaf.H.map h n x) =
              CategoryTheory.Sheaf.H.map (S.functor.map h) n (e A x)) := by
  classical
  intro X Y f hi hs hu J Sh
  let : AlgebraicGeometry.IsUniversalHomeomorphism f := ⟨⟩
  refine ⟨f.etaleEquivalence, fun U => CategoryTheory.Limits.pullback.fst U.hom f,
    fun U => CategoryTheory.IsPullback.of_hasPullback U.hom f,
    fun U V g => (f.etale_map_left_comp_fst g).symm, ?_, ?_⟩
  · intro U ι V g
    have h := f.functorPushforward_mem_smallEtaleTopology_iff (CategoryTheory.Sieve.ofArrows V g)
    rw [CategoryTheory.Sieve.functorPushforward_ofArrows] at h
    exact h.symm
  · let : f.etaleEquivalence.functor.IsDenseSubsite Y.smallEtaleTopology X.smallEtaleTopology :=
      AlgebraicGeometry.Scheme.Hom.isDenseSubsite_etale f
    exact etaleCoh X Y f.etaleEquivalence
