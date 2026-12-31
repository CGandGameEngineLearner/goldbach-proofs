import Conjectures.LanglandsBridges.Assembly.Core.Stage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace LiuStage
noncomputable section
universe u
variable {S A D : Scheme.{u}} (f : A ⟶ S) (q : D ⟶ A) (t : S ⟶ A) (ht : t ≫ f = 𝟙 S)

set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
local instance : Scheme.etaleTopology.{u}.Subcanonical :=
  .of_le Scheme.etaleTopology_le_proetaleTopology

local instance etCont (X : Scheme.{u}) :
    (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) := by
  change (MorphismProperty.Over.forget @Etale ⊤ X).IsContinuous
    ((MorphismProperty.Over.forget @Etale ⊤ X).restrictedTopology
      (Scheme.overGrothendieckTopology (@Etale) X)) (Scheme.overGrothendieckTopology (@Etale) X)
  let : RepresentablyFlat (MorphismProperty.Over.forget @Etale ⊤ X) :=
    flat_of_preservesFiniteLimits _
  apply Functor.isContinuous_iff_coverPreserving.mpr
  exact Functor.coverPreserving_restrictedTopology _ _

def sectionsSheaf : Sheaf S.smallEtaleTopology (Type u) := by
  let P := (Scheme.etaleTopology.over A).yoneda.obj (Over.mk q)
  let R : Sheaf (Scheme.etaleTopology.over S) (Type u) :=
    ⟨_, (Over.pullback f).op_comp_isSheaf _ _ P⟩
  exact ⟨_, (Scheme.Etale.forget S).op_comp_isSheaf _ _ R⟩

def markedSheaf : Sheaf S.smallEtaleTopology (Type u) := by
  let P := (Scheme.etaleTopology.over A).yoneda.obj (Over.mk q)
  let R : Sheaf (Scheme.etaleTopology.over S) (Type u) :=
    ⟨_, (Over.map t).op_comp_isSheaf _ _ P⟩
  exact ⟨_, (Scheme.Etale.forget S).op_comp_isSheaf _ _ R⟩

abbrev Source (W : Over S) := (Over.pullback f).obj W ⟶ Over.mk q
abbrev Mark (W : Over S) := (Over.map t).obj W ⟶ Over.mk q

def markArrow (W : Over S) (h : t ≫ f = 𝟙 S) :
    (Over.map t).obj W ⟶ (Over.pullback f).obj W :=
  Over.homMk (pullback.lift (𝟙 W.left) (W.hom ≫ t) (by simp [h]))
    (pullback.lift_snd _ _ _)

def restriction (h : t ≫ f = 𝟙 S) : sectionsSheaf f q ⟶ markedSheaf q t where
  hom := {
    app := fun W => ↾(fun a => markArrow f t ((Scheme.Etale.forget S).obj W.unop) h ≫ a)
    naturality := by
      intro U V g
      apply ConcreteCategory.hom_ext
      intro a
      let r := (Scheme.Etale.forget S).map g.unop
      change markArrow f t _ h ≫ (Over.pullback f).map r ≫ a =
        (Over.map t).map r ≫ markArrow f t _ h ≫ a
      rw [← Category.assoc, ← Category.assoc]
      apply congrArg (· ≫ a)
      apply Over.OverMorphism.ext
      apply pullback.hom_ext <;> simp [markArrow]
      rw [← Category.assoc]
      exact (congrArg (· ≫ t) (Over.w r)).symm
  }

def α : (sectionsSheaf f q).obj.obj (op (Scheme.Etale.mk (𝟙 S))) ≃ Sections q where
  toFun a := ⟨pullback.lift f (𝟙 A) (by simp) ≫ (show Source f q (Over.mk (𝟙 S)) from a).left,
    by
      change _ ≫ _ ≫ (Over.mk q).hom = _
      rw [Over.w]
      exact pullback.lift_snd _ _ _⟩
  invFun a := Over.homMk (U := (Over.pullback f).obj (Over.mk (𝟙 S))) (V := Over.mk q)
    (pullback.snd (𝟙 S) f ≫ a.val) (by simp [a.property])
  left_inv a := by
    change Source f q (Over.mk (𝟙 S)) at a
    apply Over.OverMorphism.ext
    change pullback.snd (𝟙 S) f ≫ pullback.lift f (𝟙 A) _ ≫ a.left = a.left
    rw [← Category.assoc]
    suffices pullback.snd (𝟙 S) f ≫ pullback.lift f (𝟙 A) (by simp) = 𝟙 _ by
      exact (congrArg (· ≫ a.left) this).trans (Category.id_comp _)
    apply pullback.hom_ext <;> simp [← pullback.condition]
  right_inv a := by
    apply Subtype.ext
    change pullback.lift f (𝟙 A) _ ≫ pullback.snd (𝟙 S) f ≫ a.val = a.val
    simp

def β : (markedSheaf q t).obj.obj (op (Scheme.Etale.mk (𝟙 S))) ≃ Lifts q t where
  toFun a := ⟨(show Mark q t (Over.mk (𝟙 S)) from a).left,
    by
      change _ ≫ (Over.mk q).hom = _
      rw [Over.w]
      exact Category.id_comp t⟩
  invFun a := Over.homMk (U := (Over.map t).obj (Over.mk (𝟙 S))) (V := Over.mk q)
    a.val (by simp [a.property])
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

theorem global_compat (h : t ≫ f = 𝟙 S)
    (x : (sectionsSheaf f q).obj.obj (op (Scheme.Etale.mk (𝟙 S)))) :
    β q t ((restriction f q t h).hom.app _ x) = restrict q t (α f q x) := by
  change Source f q (Over.mk (𝟙 S)) at x
  apply Subtype.ext
  change (markArrow f t (Over.mk (𝟙 S)) h).left ≫ x.left =
    t ≫ pullback.lift f (𝟙 A) _ ≫ x.left
  rw [← Category.assoc]
  apply congrArg (· ≫ x.left)
  apply pullback.hom_ext <;> simp [markArrow,h]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

abbrev pres (T : Over S ⥤ Over A) :=
  (Scheme.Etale.forget S).op ⋙ T.op ⋙ yoneda.obj (Over.mk q)

def evaluate (T : Over S ⥤ Over A) :
    (Scheme.pointSmallEtale s).presheafFiber.obj (pres q T) ⟶ (T.obj (Over.mk s) ⟶ Over.mk q) :=
  (Scheme.pointSmallEtale s).presheafFiberDesc (P := pres q T)
    (fun X x => ↾(fun a => T.map x ≫ a))
    (by
      intro X Y r x
      apply ConcreteCategory.hom_ext
      intro a
      change T.map x ≫ T.map ((Scheme.Etale.forget S).map r) ≫ a =
        T.map (x ≫ (Scheme.Etale.forget S).map r) ≫ a
      rw [Functor.map_comp,Category.assoc])

lemma evaluate_germ (T : Over S ⥤ Over A)
    (X : S.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj X)
    (a : (pres q T).obj (op X)) :
    evaluate q s T ((Scheme.pointSmallEtale s).toPresheafFiber X x (pres q T) a) =
    T.map x ≫ a := by
  exact ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc
      (P := pres q T) (fun _ x => ↾(fun a => T.map x ≫ a)) _ X x) a

def markToLift {B : Scheme.{u}} (p : B ⟶ S) :
    Mark q t (Over.mk p) ≃ Lifts q (p ≫ t) where
  toFun a := ⟨a.left,Over.w a⟩
  invFun a := Over.homMk a.val a.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

def markedValue (x : (Scheme.pointSmallEtale s).sheafFiber.obj (markedSheaf q t)) :
    Lifts q (s ≫ t) :=
  markToLift q t s (evaluate q s (Over.map t) x)

variable [Etale q]
abbrev tab : S.Etale := Scheme.Etale.mk (pullback.snd q t)

def taut : Mark q t (Over.mk (pullback.snd q t)) :=
  Over.homMk (pullback.fst q t) pullback.condition

def mkGerm (z : Lifts q (s ≫ t)) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (markedSheaf q t) :=
  (Scheme.pointSmallEtale s).toPresheafFiber (tab q t)
    (Over.homMk (pullback.lift z.val s z.property) (pullback.lift_snd _ _ _))
    (pres q (Over.map t)) (taut q t)

theorem val_mkGerm (z : Lifts q (s ≫ t)) :
    markedValue q t s (mkGerm q t s z) = z := by
  unfold markedValue mkGerm
  rw [evaluate_germ]
  apply Subtype.ext
  exact pullback.lift_fst _ _ _

theorem mkGerm_val (z : (Scheme.pointSmallEtale s).sheafFiber.obj (markedSheaf q t)) :
    mkGerm q t s (markedValue q t s z) = z := by
  obtain ⟨X,x,a,rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective
    (P := pres q (Over.map t)) z
  unfold markedValue
  rw [evaluate_germ]
  let u : ((Scheme.Etale.forget S).obj X) ⟶ ((Scheme.Etale.forget S).obj (tab q t)) :=
    Over.homMk (pullback.lift a.left X.hom (Over.w a)) (pullback.lift_snd _ _ _)
  let r := (Scheme.Etale.forget S).preimage u
  have h : (pres q (Over.map t)).map r.op (taut q t) = a := by
    change (Over.map t).map ((Scheme.Etale.forget S).map r) ≫ taut q t = a
    rw [Functor.map_preimage]
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  let l := markToLift q t s ((Over.map t).map x ≫ a)
  have k : (Over.homMk (U := Over.mk s) (V := Over.mk (pullback.snd q t))
      (pullback.lift l.val s l.property) (pullback.lift_snd _ _ _)) =
      x ≫ (Scheme.Etale.forget S).map r := by
    rw [Functor.map_preimage]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [l,markToLift,u]
    · simp [u]
      exact (Over.w x).symm
  have w := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale s).toPresheafFiber_w r x (pres q (Over.map t))) (taut q t)
  change (Scheme.pointSmallEtale s).toPresheafFiber X x (pres q (Over.map t)) ((pres q (Over.map t)).map r.op (taut q t)) =
    (Scheme.pointSmallEtale s).toPresheafFiber (tab q t) (x ≫ (Scheme.Etale.forget S).map r)
      (pres q (Over.map t)) (taut q t) at w
  rw [h, ← k] at w
  exact w.symm

def markedEquiv :
    (Scheme.pointSmallEtale s).sheafFiber.obj (markedSheaf q t) ≃ Lifts q (s ≫ t) :=
  ⟨markedValue q t s, mkGerm q t s, mkGerm_val q t s, val_mkGerm q t s⟩

abbrev fiberCover := pullback.snd q (pullback.snd s f)

def fiberMark (h : t ≫ f = 𝟙 S) : Spec (.of Ω) ⟶ pullback s f :=
  pullback.lift (𝟙 _) (s ≫ t) (by simp [h])

def fiberSections : Source f q (Over.mk s) ≃ Sections (fiberCover f q s) where
  toFun a := ⟨pullback.lift a.left (𝟙 _) (by simpa using Over.w a),pullback.lift_snd _ _ _⟩
  invFun a := Over.homMk (a.val ≫ pullback.fst q (pullback.snd s f))
    (by
      change (_ ≫ _) ≫ q = pullback.snd s f
      rw [Category.assoc,pullback.condition,← Category.assoc]
      change (a.val ≫ fiberCover f q s) ≫ _ = _
      rw [a.property,Category.id_comp])
  left_inv _ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  right_inv a := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans a.property.symm

def fiberLifts (h : t ≫ f = 𝟙 S) :
    Lifts q (s ≫ t) ≃ Lifts (fiberCover f q s) (fiberMark f t s h) where
  toFun z := ⟨pullback.lift z.val (fiberMark f t s h) (by simp [fiberMark, z.property]),
    pullback.lift_snd _ _ _⟩
  invFun z := ⟨z.val ≫ pullback.fst q (pullback.snd s f),
    by
      rw [Category.assoc,pullback.condition,← Category.assoc]
      change (z.val ≫ fiberCover f q s) ≫ _ = _
      rw [z.property]
      exact pullback.lift_snd _ _ _⟩
  left_inv _ := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv z := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans z.property.symm

def stageComparison :
    (Scheme.pointSmallEtale s).sheafFiber.obj (sectionsSheaf f q) →
      Sections (fiberCover f q s) :=
  fun x => fiberSections f q s (evaluate q s (Over.pullback f) x)

def markComparison (h : t ≫ f = 𝟙 S) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (markedSheaf q t) ≃
      Lifts (fiberCover f q s) (fiberMark f t s h) :=
  (markedEquiv q t s).trans (fiberLifts f q t s h)

theorem germ_square (h : t ≫ f = 𝟙 S)
    (z : (Scheme.pointSmallEtale s).sheafFiber.obj (sectionsSheaf f q)) :
    markComparison f q t s h
      ((Scheme.pointSmallEtale s).sheafFiber.map (restriction f q t h) z) =
    restrict (fiberCover f q s) (fiberMark f t s h) (stageComparison f q s z) := by
  obtain ⟨X,x,a,rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective
    (P := pres q (Over.pullback f)) z
  have w := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale s).toPresheafFiber_naturality (restriction f q t h).hom X x) a
  change (Scheme.pointSmallEtale s).sheafFiber.map (restriction f q t h)
    ((Scheme.pointSmallEtale s).toPresheafFiber X x (pres q (Over.pullback f)) a) =
    (Scheme.pointSmallEtale s).toPresheafFiber X x (pres q (Over.map t))
      (markArrow f t ((Scheme.Etale.forget S).obj X) h ≫ a) at w
  rw [w]
  unfold stageComparison
  rw [evaluate_germ]
  change fiberLifts f q t s h (markToLift q t s (evaluate q s (Over.map t) _)) = _
  rw [evaluate_germ]
  have aux : (Over.map t).map x ≫ markArrow f t _ h =
      markArrow f t _ h ≫ (Over.pullback f).map x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [markArrow]
    rw [← Category.assoc]
    exact congrArg (· ≫ t) (Over.w x)
  rw [← Category.assoc,aux,Category.assoc]
  apply Subtype.ext
  apply pullback.hom_ext <;> simp [fiberLifts,markToLift,markArrow,fiberMark,restrict,fiberSections]
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

variable {ι : Type*} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]
  (b : ∀ i, Spec (.of (K i)) ⟶ S) [IsSeparated q]
  [∀ i, PreconnectedSpace ↥(pullback (b i) f : Scheme.{u})]

theorem stageExtension (h : t ≫ f = 𝟙 S)
    (hb : ⋃ i, Set.range (b i) = Set.univ)
    (baseChange : ∀ i, Function.Bijective (stageComparison f q (b i)))
    (split : ∀ i (y : ↥(pullback q (pullback.snd (b i) f) : Scheme.{u})),
      ∃ a : Sections (fiberCover f q (b i)), y ∈ Set.range a.val)
    (z : S ⟶ D) (hz : z ≫ q = t) :
    ∃! a : Sections q, t ≫ a.val = z := by
  exact extendStage (restriction f q t h) b hb
    (fun i => pullback (b i) f) (fun i => pullback q (pullback.snd (b i) f))
    (fun i => fiberCover f q (b i)) (fun i => fiberMark f t (b i) h)
    split (fun i => Equiv.ofBijective _ (baseChange i))
    (fun i => markComparison f q t (b i) h)
    (fun i => germ_square f q t (b i) h)
    q t (α f q) (β q t) (global_compat f q t h) z hz

#print axioms stageExtension
#print axioms germ_square
#print axioms markedEquiv
#print axioms global_compat
