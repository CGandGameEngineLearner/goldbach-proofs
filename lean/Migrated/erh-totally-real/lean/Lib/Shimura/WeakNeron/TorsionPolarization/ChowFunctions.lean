import Lib.General.Geometry.ProperModelCover
import Lib.Shimura.AbelianScheme.CubePerfAndSeesaw
import Mathlib.RingTheory.RingHom.Integral
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! # Functions on a proper birational modification of a normal scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace New.WeakNeron.TorsionPolarization

private lemma bijective_of_integral_in_fraction_field {A B K : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [CommRing K] [Algebra A K] [IsFractionRing A K]
    (f : A →+* B) (hf : f.IsIntegral) (j : B →+* K) (hj : Function.Injective j)
    (h : j.comp f = algebraMap A K) : Function.Bijective f := by
  refine ⟨fun a b eq ↦ IsFractionRing.injective A K (by simpa [← h] using congrArg j eq), fun b ↦ ?_⟩
  have hint : (algebraMap A K).IsIntegralElem (j b) := by
    rw [← h]
    exact (hf b).map j
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show _root_.IsIntegral A (j b) from hint)
  exact ⟨a,hj ((RingHom.congr_fun h a).trans ha)⟩

set_option backward.isDefEq.respectTransparency false in
private lemma isIntegral_app_affine {X Y : Scheme.{0}} (π : Y ⟶ X) [IsProper π]
    {V : X.Opens} (hV : IsAffineOpen V) : (π.app V).hom.IsIntegral := by
  have : IsAffine V.toScheme := hV
  have h := isIntegral_appTop_of_universallyClosed (π ∣_ V)
  rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.isIntegral_respectsIso.cancel_right_isIso] at h
  change (π.app (V.ι ''ᵁ ⊤)).hom.IsIntegral at h
  rwa [V.ι_image_top] at h

/-- At the generic point a proper modification marked on a common open induces
an isomorphism on function fields. -/
theorem generic_stalk_isIso {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    {U : X.Opens} [Nonempty U] (i : U.toScheme ⟶ Y) [IsOpenImmersion i] (hi : i ≫ π = U.ι) :
    π (genericPoint Y) = genericPoint X ∧ IsIso (π.stalkMap (genericPoint Y)) := by
  have h1 := genericPoint_eq_of_isOpenImmersion i
  have h2 := genericPoint_eq_of_isOpenImmersion U.ι
  have hj : IsOpenImmersion (i ≫ π) := hi ▸ inferInstanceAs (IsOpenImmersion U.ι)
  have : IsIso (π.stalkMap (i (genericPoint U.toScheme)) ≫ i.stalkMap (genericPoint U.toScheme)) := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact (IsOpenImmersion.iff_isIso_stalkMap.mp hj).2 _
  refine ⟨?_,h1 ▸ IsIso.of_isIso_comp_right _ (i.stalkMap (genericPoint U.toScheme))⟩
  rw [← h1, ← Scheme.Hom.comp_apply,hi,h2]

private lemma fractionRing_at_generic {X : Scheme.{0}} [IsIntegral X] {V : X.Opens}
    (hV : IsAffineOpen V) [Nonempty V] (y : X) (hy : y = genericPoint X) (hv : y ∈ V) :
    letI := X.presheaf.algebra_section_stalk (⟨y, hv⟩ : V)
    IsFractionRing Γ(X,V) (X.presheaf.stalk y) := by
  subst y
  exact functionField_isFractionRing_of_isAffineOpen X V hV

set_option backward.isDefEq.respectTransparency false in
/-- Sections on an integrally closed affine open descend uniquely from its inverse
image: properness makes them integral, and the common open identifies their germs. -/
theorem isIso_app_of_normal_affine {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (π : Y ⟶ X) [IsProper π] {U : X.Opens} [Nonempty U] (i : U.toScheme ⟶ Y)
    [IsOpenImmersion i] (hi : i ≫ π = U.ι) (V : X.Opens) (hV : IsAffineOpen V)
    [Nonempty V] [IsIntegrallyClosed Γ(X,V)] : IsIso (π.app V) := by
  obtain ⟨he,hiso⟩ := generic_stalk_isIso π i hi
  have mem : π (genericPoint Y) ∈ V := he ▸ ((genericPoint_spec X).mem_open_set_iff V.isOpen).2
    (by simpa using ‹Nonempty V›)
  have h := Scheme.Hom.germ_stalkMap π V (genericPoint Y) mem
  let x := genericPoint Y
  let D := X.presheaf.stalk (π x)
  let j : Γ(Y,π ⁻¹ᵁ V) ⟶ D := Y.presheaf.germ _ x mem ≫ inv (π.stalkMap x)
  let ox := X.presheaf.germ V (π x) mem
  have heq : (π.app V) ≫ j = ox := by
    dsimp [j,ox]; rw [← Category.assoc,← h,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  let := X.presheaf.algebra_section_stalk (⟨π x, mem⟩ : V)
  have : IsFractionRing Γ(X,V) D := fractionRing_at_generic hV (π x) he mem
  apply (ConcreteCategory.isIso_iff_bijective _).2
  apply bijective_of_integral_in_fraction_field (π.app V).hom (isIntegral_app_affine π hV) j.hom _ (congrArg CommRingCat.Hom.hom heq)
  exact (ConcreteCategory.bijective_of_isIso (inv (π.stalkMap x))).1.comp
    (germ_injective_of_isIntegral Y _ _)

set_option backward.isDefEq.respectTransparency.types false in
/-- Integral closure of stalks implies integral closure of sections on nonempty affines. -/
theorem integrallyClosed_affine_of_stalks {X : Scheme.{0}} [IsIntegral X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {V : X.Opens}
    (hV : IsAffineOpen V) [Nonempty V] : IsIntegrallyClosed Γ(X,V) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let x : PrimeSpectrum Γ(X,V) := ⟨P,hP.isPrime⟩
  let : Algebra Γ(X,V) (X.presheaf.stalk (hV.fromSpec x)) :=
    X.presheaf.algebra_section_stalk (hV.isoSpec.inv x)
  have : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec x)) P :=
    hV.isLocalization_stalk' x (hV.isoSpec.inv x).property
  exact (hnormal _).of_equiv (IsLocalization.algEquiv P.primeCompl
    (X.presheaf.stalk (hV.fromSpec x)) (Localization.AtPrime P)).toRingEquiv

/-- A proper modification over a normal integral scheme preserves all regular functions. -/
theorem isIso_app_of_normal_stalks {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (π : Y ⟶ X) [IsProper π] {U : X.Opens} [Nonempty U] (i : U.toScheme ⟶ Y)
    [IsOpenImmersion i] (hi : i ≫ π = U.ι)
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (V : X.Opens) : IsIso (π.app V) := by
  have h (W : X.affineOpens) : IsIso (π.app W.1) := by
    rcases isEmpty_or_nonempty W.1 with hW | hW
    · have he : W.1 = ⊥ := by ext x; exact ⟨fun hx ↦ (hW.false ⟨x,hx⟩).elim, False.elim⟩
      rw [he]
      apply (ConcreteCategory.isIso_iff_bijective _).2
      have : Subsingleton Γ(Y,π ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
      exact Function.bijective_of_subsingleton' (π.app ⊥)
    · have := integrallyClosed_affine_of_stalks hnormal W.2
      exact isIso_app_of_normal_affine π i hi _ W.2
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward _ π.base).obj Y.sheaf := ⟨π.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis (by simpa using X.isBasis_affineOpens) h
  have : IsIso π.c := (TopCat.Sheaf.forget _ _).map_isIso φ
  exact inferInstanceAs (IsIso (π.c.app (op V)))

end New.WeakNeron.TorsionPolarization
