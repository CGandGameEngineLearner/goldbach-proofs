import Lib.Shimura.AbelianScheme.CMFinitePoints
import Lib.Shimura.AbelianScheme.CMSeparableIsogeny
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # The whole division group over one finite extension

The kernel of an invertible integer multiple is a finite scheme. Its
geometric points can all be viewed over one number field, compatibly with
the original inclusion in the group. -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory AddMonObj
open scoped TensorProduct
namespace New.Variety

/-- Multiplication by an integer invertible on the local base is a finite étale
isogeny of an abelian scheme of the specified relative dimension. -/
theorem finiteEtale_nsmul_of_unit {F : Type} [CommRing F] [IsLocalRing F] {A : Over (Spec (.of F))}
    [IsAbelianScheme A] {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {m : ℕ} (hm : IsUnit (m : F)) : IsIsogeny (m • 𝟙 A) ∧ Etale (m • 𝟙 A).left := by
  let f := m • 𝟙 A
  have : FormallyUnramified f.left := formallyUnramified_nsmul_of_unit dim hm
  have hq : LocallyQuasiFinite f.left := by
    refine ⟨fun {U} hU {V} hV e ↦ ?_⟩
    have h₁ := f.left.formallyUnramified_appLE hU hV e
    have h₂ := f.left.finiteType_appLE hU hV e
    algebraize [(f.left.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  have ha : IsAdditive f := by
    apply isAdditive_of_universal
    simp [f, comp_nsmul, smul_add]
  have H := isIsogeny_of_locallyQuasiFinite f hq (IsAbelianScheme.nsmul_surjective m (by
    rintro rfl
    exact hm.ne_zero Nat.cast_zero))
  have : LocallyOfFinitePresentation f.left := locallyOfFinitePresentation_left
  exact ⟨H, Etale.of_formallyUnramified_of_flat f.left⟩

/-- Multiplication by an integer invertible in the field is a finite étale
isogeny of an abelian variety of the specified relative dimension. -/
theorem finiteEtale_nsmul_of_dimension {F : Type} [Field F] {A : Over (Spec (.of F))}
    [IsAbelianScheme A] {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {m : ℕ} (hm : (m : F) ≠ 0) : IsIsogeny (m • 𝟙 A) ∧ Etale (m • 𝟙 A).left :=
  finiteEtale_nsmul_of_unit dim hm.isUnit

/-- A homomorphism admitting an opposite map with both composites positive integer
multiplication is a finite étale isogeny over the complex numbers. -/
theorem finiteEtale_of_isogeny_pair {X Y : Over (Spec (.of ℂ))} [IsAbelianScheme X] [IsAbelianScheme Y]
    (a : X ⟶ Y) [IsAdditive a] (b : Y ⟶ X) {m : ℕ} (hm : 0 < m) (ab : a ≫ b = m • 𝟙 X) (ba : b ≫ a = m • 𝟙 Y) :
    IsIsogeny a ∧ Etale a.left := by
  have : FormallyUnramified (a.left ≫ b.left) := by
    rw [← Over.comp_left, ab]
    exact formallyUnramified_nsmul (by exact_mod_cast hm.ne')
  have : FormallyUnramified a.left := .of_comp a.left b.left
  have qf : LocallyQuasiFinite a.left := by
    refine ⟨fun {U} hU {V} hV e ↦ ?_⟩
    have h₁ := a.left.formallyUnramified_appLE hU hV e
    have h₂ := a.left.finiteType_appLE hU hV e
    algebraize [(a.left.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  have surj : Surjective (b.left ≫ a.left) := by
    rw [← Over.comp_left, ba]; exact IsAbelianScheme.nsmul_surjective m hm.ne'
  have isog := isIsogeny_of_locallyQuasiFinite a qf (Surjective.of_comp b.left a.left)
  exact ⟨isog, etale_of_comp_eq_nsmul a b (by exact_mod_cast hm.ne') ab⟩

private abbrev baseMap {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) :=
  Spec.map (CommRingCat.ofHom φ)

/-- Every complex point killed by the specified integer, in particular
every point of a marked isogeny kernel inside it, is rational over one
common finite extension of the original number field. -/
theorem exists_field_for_division_points {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (A : Over (Spec (.of k))) [IsAbelianScheme A] {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : IntermediateField ℚ ℂ) (hk : k ≤ K) (_ : FiniteDimensional ℚ K),
      Finite {x : Over.mk (baseMap (algebraMap k ℂ)) ⟶ A // m • x = 0} ∧
      ∀ x : Over.mk (baseMap (algebraMap k ℂ)) ⟶ A, m • x = 0 →
        ∃ y : Over.mk (baseMap (IntermediateField.inclusion hk).toRingHom) ⟶ A,
          m • y = 0 ∧ baseMap (algebraMap K ℂ) ≫ y.left = x.left := by
  let f := m • 𝟙 A
  obtain ⟨hf, _⟩ := finiteEtale_nsmul_of_dimension dim (show (m : k) ≠ 0 by exact_mod_cast hm.ne')
  obtain ⟨S, i, ker⟩ := exists_finite_kernel_ring (f := f) (inferInstance : IsFinite f.left)
  have := ker.finite
  have : Finite (S →ₐ[k] ℂ) := Finite.of_equiv (ℂ ⊗[k] S →ₐ[ℂ] ℂ)
    (Algebra.TensorProduct.liftEquivRight k ℂ S ℂ).symm
  let p (h : S →ₐ[k] ℂ) := baseMap h.toRingHom
  have ps (h : S →ₐ[k] ℂ) : p h ≫ (specOver k S).hom = baseMap (algebraMap k ℂ) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h.commutes))
  let T := specOver k S
  have : IsFinite T.hom := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ker.finite)
  obtain ⟨K, hk, fin, z, hz⟩ := ERH.CMReduction.exists_field_for_points_of_finite T.hom p ps
  have liftPoint (x : Over.mk (baseMap (algebraMap k ℂ)) ⟶ A) (hx : m • x = 0) :
      ∃ h : S →ₐ[k] ℂ, p h ≫ i.left = x.left := by
    obtain ⟨t, ht⟩ := ker.exists_comp_eq x (by simpa only [f, comp_nsmul, Category.comp_id] using hx)
    obtain ⟨a, ha⟩ := Spec.map_surjective t.left
    have compat : a.hom.comp (algebraMap k S) = algebraMap k ℂ := by
      apply_fun (fun r ↦ baseMap r) using fun _ _ e ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective e)
      change Spec.map (CommRingCat.ofHom (algebraMap k S) ≫ a) = _
      rw [Spec.map_comp, ha]
      exact Over.w t
    let h : S →ₐ[k] ℂ := { toRingHom := a.hom, commutes' := RingHom.congr_fun compat }
    exact ⟨h, by rw [show p h = _ from ha, ← Over.comp_left, ht]⟩
  have finite : Finite {x : Over.mk (baseMap (algebraMap k ℂ)) ⟶ A // m • x = 0} := by
    choose embed eqn using fun x : {x : Over.mk (baseMap (algebraMap k ℂ)) ⟶ A // m • x = 0} ↦
      liftPoint x.1 x.2
    exact Finite.of_injective embed fun x y h ↦ Subtype.ext (Over.OverMorphism.ext
      ((eqn x).symm.trans ((congrArg (fun a ↦ p a ≫ i.left) h).trans (eqn y))))
  refine ⟨K, hk, fin, finite, fun x hx ↦ ?_⟩
  obtain ⟨h, hx'⟩ := liftPoint x hx
  let w : Over.mk (baseMap (IntermediateField.inclusion hk).toRingHom) ⟶ T :=
    Over.homMk (z h) (hz h).1
  refine ⟨w ≫ i, ?_, ?_⟩
  · have kill : (w ≫ i) ≫ f = 0 := by rw [Category.assoc, ker.comp_eq_zero, comp_zero]
    simpa only [f, comp_nsmul, Category.comp_id] using kill
  · change baseMap (algebraMap K ℂ) ≫ z h ≫ i.left = _
    rw [← Category.assoc, (hz h).2, hx']

/-- Descend the specified subgroup with its inclusion. Its image after scalar
extension is exactly the original subgroup, and restriction of rational points
is injective. The same finite extension works for all subgroups at this level. -/
theorem exists_field_for_division_subgroups {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (A : Over (Spec (.of k))) [IsAbelianScheme A] {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : IntermediateField ℚ ℂ) (hk : k ≤ K) (_ : FiniteDimensional ℚ K),
      let G := Over.mk (baseMap (algebraMap k ℂ))
      let V := Over.mk (baseMap (IntermediateField.inclusion hk).toRingHom)
      ∃ res : (V ⟶ A) →+ (G ⟶ A), Function.Injective res ∧
        (∀ y, (res y).left = baseMap (algebraMap K ℂ) ≫ y.left) ∧
        ∀ H : AddSubgroup (G ⟶ A), (∀ x ∈ H, m • x = 0) →
          ∃ D : AddSubgroup (V ⟶ A), Finite D ∧ D.map res = H := by
  obtain ⟨K, hk, fin, points, defined⟩ := exists_field_for_division_points A dim m hm
  let β := baseMap (algebraMap K ℂ)
  let G := Over.mk (baseMap (algebraMap k ℂ))
  let V := Over.mk (baseMap (IntermediateField.inclusion hk).toRingHom)
  let t : G ⟶ V := Over.homMk β (Spec.map_comp _ _).symm
  let res : (V ⟶ A) →+ (G ⟶ A) := {
    toFun := fun y ↦ t ≫ y
    map_zero' := comp_zero _
    map_add' := fun y z ↦ comp_add t y z }
  have : Flat β := Flat.SpecMap_iff.mpr (by
    change (algebraMap K ℂ).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective β := ⟨fun y ↦ ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  have : Epi β := Flat.epi_of_flat_of_surjective β
  have inj : Function.Injective res := fun y z eqn ↦ Over.OverMorphism.ext
    ((cancel_epi β).mp (congrArg CommaMorphism.left eqn))
  refine ⟨K, hk, fin, res, inj, fun _ ↦ rfl, fun H killed ↦ ?_⟩
  let D := H.comap res
  have : Finite H := Finite.of_injective (fun x : H ↦
    (⟨x.1, killed _ x.2⟩ : {x : G ⟶ A // m • x = 0})) (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {x : G ⟶ A // m • x = 0} ↦ z.1) h))
  have : Finite D := Finite.of_injective (fun y : D ↦ (⟨res y.1, y.2⟩ : H))
    (fun _ _ h ↦ Subtype.ext (inj (congrArg Subtype.val h)))
  refine ⟨D, this, le_antisymm (AddSubgroup.map_comap_le _ _) (fun x hx ↦ ?_)⟩
  obtain ⟨y, _, hy⟩ := defined x (killed x hx)
  have eqn : res y = x := Over.OverMorphism.ext hy
  exact ⟨y, show res y ∈ H from eqn.symm ▸ hx, eqn⟩

end New.Variety
