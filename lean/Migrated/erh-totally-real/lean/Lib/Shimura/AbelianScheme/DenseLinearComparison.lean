import Lib.Shimura.AbelianScheme.Pairings

/-! # Linear comparisons tested after schematically dominant base change

For flat source and separated target, the linearity of a given comparison
can be tested on a common schematic fibre. The source need only be flat on
the one- and two-point tests for the group law and the order action. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
namespace New.ModelDescent

private theorem appTop_injective {R A : CommRingCat.{0}} (φ : R ⟶ A) (h : Function.Injective φ) :
    Function.Injective (Spec.map φ).appTop := by
  have e : (Spec.map φ).appTop = (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso A).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality φ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).1.comp
    (h.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1)

theorem isSchemeTheoreticallyDominant_specMap {R A : CommRingCat.{0}} (φ : R ⟶ A)
    (h : Function.Injective φ) : IsSchemeTheoreticallyDominant (Spec.map φ) := by
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine,
    (RingHom.injective_iff_ker_eq_bot (Spec.map φ).appTop.hom).1 (appTop_injective φ h),
    ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_bot]

theorem hom_ext_of_dominant {W X Y Z : Scheme.{0}} {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s]
    (h : f ≫ s = g ≫ s) (w : W ⟶ X) [IsSchemeTheoreticallyDominant w] (hw : w ≫ f = w ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let W' : Over Z := Over.mk (w ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let w' : W' ⟶ X' := Over.homMk w
  have : IsSeparated Y'.hom := ‹_›
  have hw' : w' ≫ f' = w' ≫ g' := Over.OverMorphism.ext hw
  have e : (equalizer.lift w' hw').left ≫ (equalizer.ι f' g').left = w := by
    rw [← Over.comp_left, equalizer.lift_ι]; rfl
  have hk : (equalizer.ι f' g').left.ker = ⊥ := by
    have h₁ := Scheme.Hom.le_ker_comp (equalizer.lift w' hw').left (equalizer.ι f' g').left
    rw [e, w.ker_eq_bot] at h₁
    exact le_bot_iff.1 h₁
  have : IsIso (equalizer.ι f' g').left := IsClosedImmersion.isIso_iff_ker_eq_bot.2 hk
  have c : (equalizer.ι f' g').left ≫ f'.left = (equalizer.ι f' g').left ≫ g'.left := by
    rw [← Over.comp_left, ← Over.comp_left, equalizer.condition]
  exact (cancel_epi _).1 c


/-- Test equality of maps from a flat source to a separated target on a dominant base change. -/
theorem over_ext {S S' : Scheme.{0}} (b : S' ⟶ S)
    [QuasiCompact b] [IsSchemeTheoreticallyDominant b]
    {T B : Over S} [Flat T.hom] [IsSeparated B.hom] (u v : T ⟶ B)
    (eq : (Over.mapPullbackAdj b).counit.app T ≫ u = (Over.mapPullbackAdj b).counit.app T ≫ v) :
    u = v := by
  have : IsSchemeTheoreticallyDominant (pullback.fst T.hom b) :=
    .of_isPullback (IsPullback.of_hasPullback T.hom b).flip
  exact Over.OverMorphism.ext (hom_ext_of_dominant B.hom (u.w.trans v.w.symm)
    (pullback.fst T.hom b) (congrArg CommaMorphism.left eq))

/-- Detect linearity of a morphism by its value between two specified groups
on a schematically dense base change. -/
theorem isLinear_of_fibre_map {S S' : Scheme.{0}} {b : S' ⟶ S}
    [QuasiCompact b] [IsSchemeTheoreticallyDominant b] {O : Type} [Ring O]
    {A B : Over S} [AddObj A] [ModuleObj O A] [Flat A.hom]
    [AddObj B] [ModuleObj O B] [IsSeparated B.hom] {X Y : Over S'} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := O) b p) (hq : IsGroupBaseChange (R := O) b q)
    (g : X ⟶ Y) [IsLinear (R := O) g] (f : A ⟶ B) (eq : p ≫ f = (Over.map b).map g ≫ q) : IsLinear (R := O) f := by
  have compare {T : Over S'} (x : T ⟶ X) : hp.pointEquiv x ≫ f = hq.pointEquiv (x ≫ g) := by
    simp only [IsGroupBaseChange.pointEquiv_apply, Category.assoc, eq, Functor.map_comp]
  have add {T : Over S'} (x y : (Over.map b).obj T ⟶ A) :
      (x + y) ≫ f = x ≫ f + y ≫ f := by
    obtain ⟨x, rfl⟩ := hp.pointEquiv.surjective x
    obtain ⟨y, rfl⟩ := hp.pointEquiv.surjective y
    rw [← hp.pointEquiv.map_add, compare, compare, compare, add_comp, hq.pointEquiv.map_add]
  have smul {T : Over S'} (c : O) (x : (Over.map b).obj T ⟶ A) :
      (c • x) ≫ f = c • x ≫ f := by
    obtain ⟨x, rfl⟩ := hp.pointEquiv.surjective x
    rw [← hp.pointEquiv.map_smul, compare, compare, IsLinear.smul_comp, hq.pointEquiv.map_smul]
  refine { toIsAddMonHom := ?_, smul_id_comp := ?_ }
  · apply isAdditive_of_universal
    have : Flat (A ⊗ A).hom := by
      change Flat (pullback.fst A.hom A.hom ≫ A.hom)
      infer_instance
    apply over_ext b
    simp only [← Category.assoc, comp_add, add]
  · intro c
    apply over_ext b
    simp only [← Category.assoc, ModuleObj.comp_smul, smul]
    exact congrArg (fun z : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A ↦ c • (z ≫ f))
      (Category.comp_id _)

/-- A comparison between two integral models of the same group is linear if
it agrees with their given linear identifications on a dense base change. -/
theorem isLinear_of_common_fibre {S S' : Scheme.{0}} {b : S' ⟶ S}
    [QuasiCompact b] [IsSchemeTheoreticallyDominant b] {O : Type} [Ring O]
    {A B : Over S} [AddObj A] [ModuleObj O A] [Flat A.hom]
    [AddObj B] [ModuleObj O B] [IsSeparated B.hom] {X : Over S'} [AddObj X] [ModuleObj O X]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := O) b p) (hq : IsGroupBaseChange (R := O) b q)
    (f : A ⟶ B) (eq : p ≫ f = q) : IsLinear (R := O) f := by
  have : IsLinear (R := O) (𝟙 X) := ⟨fun _ ↦ by simp⟩
  exact isLinear_of_fibre_map hp hq (𝟙 X) f (by simpa using eq)

end New.ModelDescent
