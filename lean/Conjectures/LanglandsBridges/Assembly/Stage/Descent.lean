import Conjectures.LanglandsBridges.Assembly.Stage.Injective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace LiuStage
noncomputable section
universe u
variable {S A D : Scheme.{u}} (f : A ⟶ S) (q : D ⟶ A) (t : S ⟶ A) (ht : t ≫ f = 𝟙 S)

set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable [GeometricallyConnected f]

lemma hits (h : t ≫ f = 𝟙 S) (U : Set A) (hU : IsClopen U)
    (he : Set.range t ⊆ U) : U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hcon := (f.isConnected_preimage_singleton (f x)).2
  exact hcon.subset_isClopen hU
    ⟨t (f x), show f (t (f x)) = f x from congrArg (fun k : S ⟶ S => k (f x)) h,
      he ⟨_,rfl⟩⟩ rfl

variable [Etale q] [IsSeparated q]

theorem uniqueMarked (h : t ≫ f = 𝟙 S) (a c : Sections q) (he : t ≫ a.val = t ≫ c.val) :
    a = c :=
  Subtype.ext (PointedEtaleSection A D S q _ _ t a.property c.property he (hits f t h))

theorem restricted_injective (h : t ≫ f = 𝟙 S) (W : Over S) (a c : Source f q W)
    (he : markArrow f t W h ≫ a = markArrow f t W h ≫ c) : a = c := by
  let m := pullback.snd W.hom f
  let r := pullback.snd q m
  let i : W.left ⟶ pullback W.hom f := (markArrow f t W h).left
  let s (v : Source f q W) : Sections r :=
    ⟨pullback.lift v.left (𝟙 _) (by simpa [m] using Over.w v),pullback.lift_snd _ _ _⟩
  have hs : s a = s c := by
    apply uniqueMarked (pullback.fst W.hom f) r i (pullback.lift_fst _ _ _)
    apply pullback.hom_ext
    · simp only [s,Category.assoc,pullback.lift_fst]
      exact congrArg Over.Hom.left he
    · simp only [s,Category.assoc,pullback.lift_snd]
  apply Over.OverMorphism.ext
  have e := congrArg (fun v : Sections r => v.val ≫ pullback.fst q m) hs
  simpa only [s,pullback.lift_fst] using e

theorem restriction_mono (h : t ≫ f = 𝟙 S) : Mono (restriction f q t h) := by
  apply (sheafToPresheaf _ _).mono_of_mono_map
  let : ∀ X, Mono ((restriction f q t h).hom.app X) := fun X =>
    (mono_iff_injective _).mpr (restricted_injective f q t h ((Scheme.Etale.forget S).obj X.unop))
  exact NatTrans.mono_of_mono_app (restriction f q t h).hom

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

theorem germ_injective (h : t ≫ f = 𝟙 S) :
    Function.Injective ((Scheme.pointSmallEtale s).sheafFiber.map (restriction f q t h)) := by
  let : Mono (restriction f q t h) := restriction_mono f q t h
  apply (mono_iff_injective _).mp
  exact Functor.map_mono _ _

def LocalSection : Prop :=
  ∃ X : S.Etale, Nonempty (Over.mk s ⟶ (Scheme.Etale.forget S).obj X) ∧
    Nonempty (Source f q ((Scheme.Etale.forget S).obj X))

def DeckTransitive : Prop :=
  ∀ a c : Lifts q (s ≫ t), ∃ σ : D ≅ D, σ.hom ≫ q = q ∧ a.val ≫ σ.hom = c.val

omit [GeometricallyConnected f] [IsSeparated q] in
theorem germ_surjective (h : t ≫ f = 𝟙 S)
    (cover : LocalSection f q s) (deck : DeckTransitive q t s) :
    Function.Surjective ((Scheme.pointSmallEtale s).sheafFiber.map (restriction f q t h)) := by
  obtain ⟨X,⟨v⟩,⟨a⟩⟩ := cover
  intro z
  let w := (Scheme.Etale.forget S).obj X
  let m := markToLift q t s ((Over.map t).map v ≫ markArrow f t w h ≫ a)
  obtain ⟨σ,hσ,hz⟩ := deck m (markedEquiv q t s z)
  let k : Over.mk q ⟶ Over.mk q := Over.homMk σ.hom hσ
  let y : (sectionsSheaf f q).obj.obj (op X) := a ≫ k
  refine ⟨(Scheme.pointSmallEtale s).toPresheafFiber X v (pres q (Over.pullback f)) (a ≫ k),?_⟩
  have he := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale s).toPresheafFiber_naturality (restriction f q t h).hom X v) y
  refine he.trans ?_
  apply (markedEquiv q t s).injective
  change markToLift q t s (evaluate q s (Over.map t)
    ((Scheme.pointSmallEtale s).toPresheafFiber X v (pres q (Over.map t))
      (markArrow f t w h ≫ a ≫ k))) = markedEquiv q t s z
  rw [evaluate_germ, ← Category.assoc (markArrow _ _ _ _), ← Category.assoc]
  apply Subtype.ext
  exact hz

variable {ι : Type*} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]
  (b : ∀ i, Spec (.of (K i)) ⟶ S)

theorem extendByDeck (h : t ≫ f = 𝟙 S)
    (hb : ⋃ i, Set.range (b i) = Set.univ)
    (loc : ∀ i, LocalSection f q (b i)) (deck : ∀ i, DeckTransitive q t (b i))
    (z : S ⟶ D) (hz : z ≫ q = t) :
    ∃! a : Sections q, t ≫ a.val = z := by
  let φ := restriction f q t h
  have : IsIso φ := by
    apply +allowSynthFailures (Scheme.isConservative_pointSmallEtale b hb).jointlyReflectIsomorphisms_type.isIso
    rintro ⟨_,⟨i⟩⟩
    apply (isIso_iff_bijective _).mpr
    exact ⟨germ_injective f q t (b i) h,germ_surjective f q t (b i) h (loc i) (deck i)⟩
  obtain ⟨a,ha,_⟩ := extend φ (Scheme.Etale.mk (𝟙 S)) ((β q t).symm ⟨z,hz⟩)
  have eq := (global_compat f q t h a).symm.trans (congrArg (β q t) ha)
  have e : t ≫ (α f q a).val = z :=
    congrArg Subtype.val (eq.trans ((β q t).apply_symm_apply ⟨z,hz⟩))
  exact ⟨_,e,fun c hc => uniqueMarked f q t h c _ (hc.trans e.symm)⟩

#print axioms uniqueMarked
#print axioms restriction_mono
#print axioms extendByDeck
