import Lib.General.Algebra.SubspaceDescent
import Lib.General.Geometry.LineBundleExtension
import Lib.Shimura.AbelianScheme.CubeAbelianGeometry
import Lib.Shimura.AbelianScheme.GlobalGoodLineBundle

/-!
# Number-field descent of rank-one effective Cartier divisors with countable `Aut(ℂ / K)`-orbit

Let `X` be an abelian variety over a number field `K ⊆ ℂ` (`[NumberField K]`), let `X_ℂ` be its
complex fibre (`hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom)`), and let `L` be a
line bundle on `X_ℂ` such that:
1. `H⁰(X_ℂ, L)` is one-dimensional over `ℂ` (`∃ t ≠ 0, ∀ s, ∃ c, s = c • t`), and
2. the `Aut(ℂ / K)`-orbit `{ (L.pull (baseChangeAut hp σ).hom).picClass | σ : ℂ ≃ₐ[K] ℂ }` is
   countable.

Then `L` descends to a line bundle `N` on `X_{K'}` over a finite extension `K' / K` in `ℂ`
(`[NumberField K']`) whose pullback to `X_ℂ` has the exact same Picard class `L.picClass`.

## Main results

* `New.CartierDescent.baseChangeAut`: the scheme automorphism of `X_ℂ` over `X` induced by
  `σ : ℂ ≃ₐ[K] ℂ`.
* `New.CartierDescent.vanishingIdeal`: the stalkwise vanishing ideal on an affine open of `X_ℂ`
  of a nonzero global section `t : L.H0 ℂ`.
* `New.CartierDescent.exists_lineBundle_descent_of_dim_one_countable_orbit`: descent of `L` to a
  number field `K' ≥ K` in `ℂ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
  IntermediateField NumberField TensorProduct New New.PointFn New.RationalUnits

namespace New.CartierDescent

/-! ## Section 1: Base-change automorphisms of `X_ℂ` over `X` and affine tensor identifications -/

section BaseChangeAut

variable {K : IntermediateField ℚ ℂ} {X : Over (Spec (CommRingCat.of K))}
  {X_ℂ : Over (Spec (CommRingCat.of ℂ))}
  {p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X}

/-- The scheme automorphism of `X_ℂ.left` over `X.left` induced by `σ : ℂ ≃ₐ[K] ℂ`, lying over
`specMap σ.toRingHom : Spec ℂ ⟶ Spec ℂ`. -/
def baseChangeAut (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    (σ : ℂ ≃ₐ[K] ℂ) : X_ℂ.left ≅ X_ℂ.left where
  hom := hp.lift p.left (X_ℂ.hom ≫ specMap σ.toRingHom) (by
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom K.val.toRingHom ≫ CommRingCat.ofHom σ.toRingHom =
        CommRingCat.ofHom K.val.toRingHom := by
      ext x
      exact σ.commutes x
    rw [hcomp]
    exact hp.w)
  inv := hp.lift p.left (X_ℂ.hom ≫ specMap σ.symm.toRingHom) (by
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom K.val.toRingHom ≫ CommRingCat.ofHom σ.symm.toRingHom =
        CommRingCat.ofHom K.val.toRingHom := by
      ext x
      exact σ.symm.commutes x
    rw [hcomp]
    exact hp.w)
  hom_inv_id := by
    apply hp.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, IsPullback.lift_snd, ← Category.assoc, IsPullback.lift_snd,
          Category.assoc, ← Spec.map_comp]
      have h1 : CommRingCat.ofHom σ.symm.toRingHom ≫ CommRingCat.ofHom σ.toRingHom = 𝟙 _ := by
        ext x; exact σ.apply_symm_apply x
      rw [h1, Spec.map_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply hp.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, IsPullback.lift_snd, ← Category.assoc, IsPullback.lift_snd,
          Category.assoc, ← Spec.map_comp]
      have h1 : CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom σ.symm.toRingHom = 𝟙 _ := by
        ext x; exact σ.symm_apply_apply x
      rw [h1, Spec.map_id, Category.comp_id, Category.id_comp]

@[simp]
lemma baseChangeAut_hom_comp_p (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    (σ : ℂ ≃ₐ[K] ℂ) : (baseChangeAut hp σ).hom ≫ p.left = p.left :=
  hp.lift_fst _ _ _

@[simp]
lemma baseChangeAut_inv_comp_p (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    (σ : ℂ ≃ₐ[K] ℂ) : (baseChangeAut hp σ).inv ≫ p.left = p.left :=
  hp.lift_fst _ _ _

@[simp]
lemma baseChangeAut_hom_comp_hom (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    (σ : ℂ ≃ₐ[K] ℂ) : (baseChangeAut hp σ).hom ≫ X_ℂ.hom = X_ℂ.hom ≫ specMap σ.toRingHom :=
  hp.lift_snd _ _ _

@[simp]
lemma baseChangeAut_inv_comp_hom (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    (σ : ℂ ≃ₐ[K] ℂ) : (baseChangeAut hp σ).inv ≫ X_ℂ.hom = X_ℂ.hom ≫ specMap σ.symm.toRingHom :=
  hp.lift_snd _ _ _

/-- For an affine open `U` of `X.left`, `p.left ⁻¹ᵁ U` is affine, and its ring of sections is
canonically isomorphic to `ℂ ⊗_K Γ(X.left, U)` in a way intertwining `(baseChangeAut hp σ).hom.app`
with `σ ⊗ id`. -/
theorem affinePullback_tensorEquiv {K : IntermediateField ℚ ℂ}
    {X : Over (Spec (CommRingCat.of K))} {X_ℂ : Over (Spec (CommRingCat.of ℂ))}
    {p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X}
    (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    let fK : K →+* Γ(X.left, U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appTop ≫
        X.left.presheaf.map (homOfLE le_top).op).hom
    let _ : Algebra K Γ(X.left, U) := fK.toAlgebra
    ∃ (_ : IsAffineOpen (p.left ⁻¹ᵁ U))
      (e : TensorProduct K ℂ Γ(X.left, U) ≃+* Γ(X_ℂ.left, p.left ⁻¹ᵁ U)),
      (∀ (a : Γ(X.left, U)), e ((1 : ℂ) ⊗ₜ[K] a) = p.left.app U a) ∧
      (∀ (c : ℂ), e (c ⊗ₜ[K] (1 : Γ(X.left, U))) =
        X_ℂ.left.presheaf.map (homOfLE le_top).op (X_ℂ.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))) ∧
      (∀ (σ : ℂ ≃ₐ[K] ℂ) (x : TensorProduct K ℂ Γ(X.left, U)),
        ((baseChangeAut hp σ).hom.appLE (p.left ⁻¹ᵁ U) (p.left ⁻¹ᵁ U) (by
          rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p])).hom (e x) =
          e (Algebra.TensorProduct.congr σ (AlgEquiv.refl : Γ(X.left, U) ≃ₐ[K] Γ(X.left, U)) x)) := by
  intro fK _
  -- Build the pullback square for `U_ℂ = p.left ⁻¹ᵁ U ⟶ U` over `Spec ℂ ⟶ Spec K`:
  let U_ℂ : X_ℂ.left.Opens := p.left ⁻¹ᵁ U
  let p_U : (U_ℂ : Scheme.{0}) ⟶ (U : Scheme.{0}) :=
    IsOpenImmersion.lift U.ι (U_ℂ.ι ≫ p.left) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨p.left x.1, x.2⟩, rfl⟩)
  have hp_U : p_U ≫ U.ι = U_ℂ.ι ≫ p.left := IsOpenImmersion.lift_fac _ _ _
  have hpb_U : IsPullback p_U (U_ℂ.ι ≫ X_ℂ.hom) (U.ι ≫ X.hom) (specMap K.val.toRingHom) := by
    have h1 : IsPullback p_U U_ℂ.ι U.ι p.left :=
      IsOpenImmersion.isPullback p_U U_ℂ.ι U.ι p.left hp_U.symm (by
        ext x
        constructor
        · rintro ⟨z, hz⟩
          exact ⟨⟨x, by change p.left x ∈ U; rw [← hz]; exact z.2⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact ⟨⟨p.left y.1, y.2⟩, rfl⟩)
    exact h1.paste_vert hp
  have hU_spec : U.ι ≫ X.hom = hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom fK) := by
    have hnat := Scheme.toSpecΓ_naturality (U.ι ≫ X.hom)
    have h1 := congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv) hnat
    simp only [Category.assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id] at h1
    rw [h1, IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
    congr 2
    have h_ι_top : U.ι.appTop = X.left.presheaf.map (homOfLE le_top).op ≫ U.topIso.inv := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Opens.ι_appLE]
      simp only [Scheme.Opens.topIso]
      exact X.left.presheaf.map_comp _ _
    rw [Scheme.Hom.comp_appTop, h_ι_top, ← Category.assoc, ← Category.assoc]
    rfl
  have hpb_spec : IsPullback (U_ℂ.ι ≫ X_ℂ.hom) (p_U ≫ hU.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X.left, U)))) :=
    (IsPullback.of_iso hpb_U (Iso.refl _) hU.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp only [Iso.refl_hom, Category.comp_id]; exact hU_spec)
      (by simp; rfl)).flip
  let e_sch : (U_ℂ : Scheme.{0}) ≅ Spec (CommRingCat.of (TensorProduct K ℂ Γ(X.left, U))) :=
    hpb_spec.isoPullback ≪≫ pullbackSpecIso K ℂ Γ(X.left, U)
  have hU_ℂ : IsAffineOpen U_ℂ := by
    have : IsAffineHom p.left := MorphismProperty.of_isPullback hp.flip inferInstance
    exact hU.preimage p.left
  let e_cat : CommRingCat.of (TensorProduct K ℂ Γ(X.left, U)) ≅ Γ(X_ℂ.left, U_ℂ) :=
    (Scheme.ΓSpecIso _).symm ≪≫ (Scheme.Γ.mapIso e_sch.op) ≪≫ U_ℂ.topIso
  let e : TensorProduct K ℂ Γ(X.left, U) ≃+* Γ(X_ℂ.left, U_ℂ) :=
    e_cat.commRingCatIsoToRingEquiv
  have h_e_snd : e_sch.inv ≫ (p_U ≫ hU.isoSpec.hom) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := ℂ) (B := Γ(X.left, U))).toRingHom) :=
    calc e_sch.inv ≫ (p_U ≫ hU.isoSpec.hom)
        = (pullbackSpecIso K ℂ Γ(X.left, U)).inv ≫
            (hpb_spec.isoPullback.inv ≫ (p_U ≫ hU.isoSpec.hom)) := Category.assoc _ _ _
      _ = (pullbackSpecIso K ℂ Γ(X.left, U)).inv ≫ pullback.snd _ _ := by
            rw [hpb_spec.isoPullback_inv_snd]
      _ = _ := pullbackSpecIso_inv_snd K ℂ Γ(X.left, U)
  have h_e_fst : e_sch.inv ≫ (U_ℂ.ι ≫ X_ℂ.hom) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := ℂ) (B := Γ(X.left, U)))) :=
    calc e_sch.inv ≫ (U_ℂ.ι ≫ X_ℂ.hom)
        = (pullbackSpecIso K ℂ Γ(X.left, U)).inv ≫
            (hpb_spec.isoPullback.inv ≫ (U_ℂ.ι ≫ X_ℂ.hom)) := Category.assoc _ _ _
      _ = (pullbackSpecIso K ℂ Γ(X.left, U)).inv ≫ pullback.fst _ _ := by
            rw [hpb_spec.isoPullback_inv_fst]
      _ = _ := pullbackSpecIso_inv_fst K ℂ Γ(X.left, U)
  have he_apply (z : TensorProduct K ℂ Γ(X.left, U)) :
      e z = U_ℂ.topIso.hom (e_sch.hom.appTop ((Scheme.ΓSpecIso _).inv z)) := rfl
  have he_right (a : Γ(X.left, U)) : e ((1 : ℂ) ⊗ₜ[K] a) = p.left.app U a := by
    have h1 := congrArg (fun g : Spec (CommRingCat.of (TensorProduct K ℂ Γ(X.left, U))) ⟶ Spec Γ(X.left, U) ↦
      U_ℂ.topIso.hom (e_sch.hom.appTop (g.appTop ((Scheme.ΓSpecIso Γ(X.left, U)).inv a)))) h_e_snd
    have h_rhs : U_ℂ.topIso.hom (e_sch.hom.appTop
        ((Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := ℂ) (B := Γ(X.left, U))).toRingHom)).appTop
          ((Scheme.ΓSpecIso Γ(X.left, U)).inv a))) = e ((1 : ℂ) ⊗ₜ[K] a) := by
      rw [he_apply]
      congr 2
      have hnat := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := ℂ) (B := Γ(X.left, U))).toRingHom)
      exact (congrArg (fun f ↦ f a) hnat).symm
    rw [h_rhs] at h1
    rw [← h1]
    have h_lhs : (e_sch.inv ≫ (p_U ≫ hU.isoSpec.hom)).appTop ≫ e_sch.hom.appTop =
        (p_U ≫ hU.isoSpec.hom).appTop := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop, Category.comp_id]
    have h_app : e_sch.hom.appTop ((e_sch.inv ≫ (p_U ≫ hU.isoSpec.hom)).appTop
        ((Scheme.ΓSpecIso Γ(X.left, U)).inv a)) =
        (p_U ≫ hU.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X.left, U)).inv a) := by
      rw [← ConcreteCategory.comp_apply, h_lhs]
    rw [h_app, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    have h_u : hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X.left, U)).inv a) = U.topIso.inv a := by
      rw [IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_appTop,
          ← ConcreteCategory.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [h_u]
    have h_comm : U.topIso.inv ≫ p_U.appTop = p.left.app U ≫ U_ℂ.topIso.inv := by
      have hV_pre : ⊤ ≤ (U_ℂ.ι ≫ p.left) ⁻¹ᵁ U := fun x _ ↦ x.2
      have ha1 := Scheme.Hom.appLE_comp_appLE p_U U.ι U ⊤ ⊤ (by simp) (by simp)
      have ha2 := Scheme.Hom.appLE_comp_appLE U_ℂ.ι p.left U U_ℂ ⊤ le_rfl (by simp)
      have ha3 : (p_U ≫ U.ι).appLE U ⊤ (hp_U ▸ hV_pre) = (U_ℂ.ι ≫ p.left).appLE U ⊤ hV_pre := by
        congr 1
      rw [← ha1, ← ha2] at ha3
      have hU_eq : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
        rw [Scheme.Opens.ι_appLE]; rfl
      have hV_eq : U_ℂ.ι.appLE U_ℂ ⊤ (by simp) = U_ℂ.topIso.inv := by
        rw [Scheme.Opens.ι_appLE]; rfl
      have hpU_eq : p_U.appLE ⊤ ⊤ (by simp) = p_U.appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl
      have hp_eq : p.left.appLE U U_ℂ le_rfl = p.left.app U := by
        rw [Scheme.Hom.app_eq_appLE]
      rwa [hU_eq, hV_eq, hpU_eq, hp_eq] at ha3
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, h_comm,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he_left (c : ℂ) : e (c ⊗ₜ[K] (1 : Γ(X.left, U))) =
      X_ℂ.left.presheaf.map (homOfLE le_top).op
        (X_ℂ.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
    have h1 := congrArg (fun g : Spec (CommRingCat.of (TensorProduct K ℂ Γ(X.left, U))) ⟶ Spec (CommRingCat.of ℂ) ↦
      U_ℂ.topIso.hom (e_sch.hom.appTop (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)))) h_e_fst
    have h_rhs : U_ℂ.topIso.hom (e_sch.hom.appTop
        ((Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := ℂ) (B := Γ(X.left, U))))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))) = e (c ⊗ₜ[K] (1 : Γ(X.left, U))) := by
      rw [he_apply]
      congr 2
      have hnat := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := ℂ) (B := Γ(X.left, U))))
      exact (congrArg (fun f ↦ f c) hnat).symm
    rw [h_rhs] at h1
    rw [← h1]
    have h_lhs : (e_sch.inv ≫ (U_ℂ.ι ≫ X_ℂ.hom)).appTop ≫ e_sch.hom.appTop =
        (U_ℂ.ι ≫ X_ℂ.hom).appTop := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop, Category.comp_id]
    have h_app : e_sch.hom.appTop ((e_sch.inv ≫ (U_ℂ.ι ≫ X_ℂ.hom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) =
        (U_ℂ.ι ≫ X_ℂ.hom).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) := by
      rw [← ConcreteCategory.comp_apply, h_lhs]
    rw [h_app, Scheme.Hom.comp_appTop]
    have h_ι_top : U_ℂ.ι.appTop = X_ℂ.left.presheaf.map (homOfLE le_top).op ≫ U_ℂ.topIso.inv := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Opens.ι_appLE]
      simp only [Scheme.Opens.topIso]
      exact X_ℂ.left.presheaf.map_comp _ _
    rw [h_ι_top, ← ConcreteCategory.comp_apply, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rfl
  refine ⟨hU_ℂ, e, he_right, he_left, fun σ x ↦ ?_⟩
  refine TensorProduct.inductionOn x (fun c a ↦ ?_) (fun u v hu hv ↦ ?_)
  · have hsplit : c ⊗ₜ[K] a = (c ⊗ₜ[K] (1 : Γ(X.left, U))) * ((1 : ℂ) ⊗ₜ[K] a) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hsplit2 : σ c ⊗ₜ[K] a = (σ c ⊗ₜ[K] (1 : Γ(X.left, U))) * ((1 : ℂ) ⊗ₜ[K] a) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hcongr : Algebra.TensorProduct.congr σ (AlgEquiv.refl : Γ(X.left, U) ≃ₐ[K] Γ(X.left, U))
        (c ⊗ₜ[K] a) = σ c ⊗ₜ[K] a := rfl
    rw [hcongr, hsplit, hsplit2, map_mul, map_mul, map_mul, he_left, he_left, he_right]
    congr 1
    · have hcomm := congrArg Scheme.Hom.appTop (baseChangeAut_hom_comp_hom hp σ)
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hcomm
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.toRingHom)
      have hnat_c := congrArg (fun f ↦ f c) hnat
      have h_app_le : X_ℂ.left.presheaf.map (homOfLE le_top).op ≫
          (baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ (by
            rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p]) =
          (baseChangeAut hp σ).hom.appTop ≫ X_ℂ.left.presheaf.map (homOfLE le_top).op := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        exact ((baseChangeAut hp σ).hom.appLE_map _ _).symm
      change (X_ℂ.left.presheaf.map (homOfLE le_top).op ≫
          (baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ _)
          (X_ℂ.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = _
      rw [h_app_le, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (X_ℂ.hom.appTop),
          hcomm, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (Scheme.ΓSpecIso _).inv,
          ← hnat_c]
      rfl
    · have hpre : U_ℂ ≤ (baseChangeAut hp σ).hom ⁻¹ᵁ U_ℂ := by
        rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p]
      have hcomp_app := Scheme.Hom.appLE_comp_appLE (baseChangeAut hp σ).hom p.left U U_ℂ U_ℂ le_rfl hpre
      have hcomp_eq : ((baseChangeAut hp σ).hom ≫ p.left).appLE U U_ℂ (by
          rw [baseChangeAut_hom_comp_p]) = p.left.app U := by
        have h1 : (baseChangeAut hp σ).hom ≫ p.left = p.left := baseChangeAut_hom_comp_p hp σ
        rw [Scheme.Hom.app_eq_appLE]
        congr 1
      have hp_le : p.left.appLE U U_ℂ le_rfl = p.left.app U := (Scheme.Hom.app_eq_appLE p.left).symm
      rw [hp_le] at hcomp_app
      change (p.left.app U ≫ (baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ hpre) a = p.left.app U a
      rw [hcomp_app]
      exact congrArg (fun f ↦ f a) hcomp_eq
  · rw [map_add, map_add, map_add, map_add, hu, hv]

end BaseChangeAut

/-! ## Section 2: Stalkwise vanishing ideal of a global section on an integral scheme -/

section VanishingIdeal

open scoped Classical

private lemma span_singleton_eq_of_associated {R : Type*} [CommRing R] {a b : R}
    (h : Associated a b) : Ideal.span {a} = Ideal.span {b} := by
  obtain ⟨u, rfl⟩ := h
  refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · change a ∈ Ideal.span {a * ↑u}
    rw [Ideal.mem_span_singleton]
    exact ⟨↑u⁻¹, by rw [mul_assoc, Units.mul_inv, mul_one]⟩
  · change a * ↑u ∈ Ideal.span {a}
    exact Ideal.mem_span_singleton.mpr ⟨↑u, rfl⟩

/-- Choose a regular section on `L.opens i` representing `t.val i`. -/
def secOfH0 {Y : Scheme.{0}} {I R : Type} [CommRing R] [Y.Over (Spec (CommRingCat.of R))]
    {L : LineBundle Y I} (t : L.H0 R) (i : I) : Γ(Y, L.opens i) :=
  ((t.property.1.1 i).exists_ofSection).choose

lemma ofSection_secOfH0 {Y : Scheme.{0}} {I R : Type} [CommRing R]
    [Y.Over (Spec (CommRingCat.of R))] {L : LineBundle Y I} (t : L.H0 R) (i : I)
    (A : CommRingCat.{0}) (x : Spec A ⟶ Y) (hx : LandsIn x (L.opens i)) :
    ofSection (secOfH0 t i) A x = t.val i A x :=
  ((t.property.1.1 i).exists_ofSection).choose_spec A x hx

/-- On any overlap `L.opens i ⊓ L.opens j`, `secOfH0 t i` and `secOfH0 t j` differ by a unit
transition section, hence have associated germs at every point of `L.opens i ⊓ L.opens j`. -/
lemma associated_germ_secOfH0 {Y : Scheme.{0}} {I R : Type} [CommRing R]
    [Y.Over (Spec (CommRingCat.of R))] {L : LineBundle Y I} (t : L.H0 R) {i j : I} {x : Y}
    (hi : x ∈ L.opens i) (hj : x ∈ L.opens j) :
    Associated (Y.presheaf.germ (L.opens i) x hi (secOfH0 t i))
      (Y.presheaf.germ (L.opens j) x hj (secOfH0 t j)) := by
  obtain ⟨g, hg⟩ := L.exists_unit_transition i j
  have hres : Y.presheaf.map (homOfLE (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)).op
      (secOfH0 t i) =
      g.val * Y.presheaf.map (homOfLE (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j)).op
        (secOfH0 t j) := by
    refine section_ext_of_points fun A a ha ↦ ?_
    simp only [map_mul, Pi.mul_apply]
    rw [ofSection_map _ (homOfLE inf_le_left).op ha,
        ofSection_map _ (homOfLE inf_le_right).op ha,
        ofSection_secOfH0 t i A a (ha.mono inf_le_left),
        ofSection_secOfH0 t j A a (ha.mono inf_le_right), hg A a ha]
    exact t.property.1.2 i j A a (ha.mono inf_le_left) (ha.mono inf_le_right)
  have hgerm := congrArg (Y.presheaf.germ (L.opens i ⊓ L.opens j) x ⟨hi, hj⟩) hres
  rw [map_mul] at hgerm
  have hl := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i))
    x ⟨hi, hj⟩ (secOfH0 t i)
  have hr := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j))
    x ⟨hi, hj⟩ (secOfH0 t j)
  rw [hl, hr] at hgerm
  have hu : IsUnit (Y.presheaf.germ (L.opens i ⊓ L.opens j) x ⟨hi, hj⟩ g.val) :=
    g.isUnit.map (Y.presheaf.germ (L.opens i ⊓ L.opens j) x ⟨hi, hj⟩).hom
  exact ⟨hu.unit⁻¹, by rw [hgerm, mul_right_comm, hu.mul_val_inv, one_mul]⟩

/-- The stalkwise vanishing ideal on an open `U` of a global section `t : L.H0 R`: sections `f`
over `U` whose germ at every `x ∈ U ∩ L.opens i` is divisible by the germ of `secOfH0 t i`. -/
def vanishingIdeal {Y : Scheme.{0}} {I R : Type} [CommRing R] [Y.Over (Spec (CommRingCat.of R))]
    (U : Y.Opens) {L : LineBundle Y I} (t : L.H0 R) : Ideal Γ(Y, U) :=
  ⨅ (x : U) (i : I) (hxi : x.1 ∈ L.opens i),
    (Ideal.span {Y.presheaf.germ (L.opens i) x.1 hxi (secOfH0 t i)}).comap
      (Y.presheaf.germ U x.1 x.2).hom

lemma mem_vanishingIdeal_iff {Y : Scheme.{0}} {I R : Type} [CommRing R]
    [Y.Over (Spec (CommRingCat.of R))] {U : Y.Opens} {L : LineBundle Y I} {t : L.H0 R}
    {f : Γ(Y, U)} :
    f ∈ vanishingIdeal U t ↔
      ∀ (x : Y) (hx : x ∈ U) (i : I) (hxi : x ∈ L.opens i),
        Y.presheaf.germ U x hx f ∈ Ideal.span {Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i)} := by
  simp only [vanishingIdeal, Ideal.mem_iInf, Ideal.mem_comap]
  exact ⟨fun h x hx i hxi ↦ h ⟨x, hx⟩ i hxi, fun h ⟨x, hx⟩ i hxi ↦ h x hx i hxi⟩

/-- Because germs of `secOfH0 t i` and `secOfH0 t j` are associated on overlaps, divisibility at
`x ∈ U` can be checked on any single chart `L.opens i` containing `x`. -/
lemma mem_vanishingIdeal_of_exists_chart {Y : Scheme.{0}} {I R : Type} [CommRing R]
    [Y.Over (Spec (CommRingCat.of R))] {U : Y.Opens} {L : LineBundle Y I} {t : L.H0 R}
    {f : Γ(Y, U)}
    (h : ∀ (x : Y) (hx : x ∈ U), ∃ (i : I) (hxi : x ∈ L.opens i),
      Y.presheaf.germ U x hx f ∈ Ideal.span {Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i)}) :
    f ∈ vanishingIdeal U t := by
  rw [mem_vanishingIdeal_iff]
  intro x hx i hxi
  obtain ⟨j, hxj, hdiv⟩ := h x hx
  have hass := associated_germ_secOfH0 t hxj hxi
  rw [← span_singleton_eq_of_associated hass]
  exact hdiv

/-- Scaling a global section by a unit scalar `c : kˣ` (over a field `k`) does not change its
vanishing ideal. -/
lemma vanishingIdeal_smul_ne_zero {k : Type} [Field k] {Y : Scheme.{0}}
    [Y.Over (Spec (CommRingCat.of k))] {I : Type} (U : Y.Opens) {L : LineBundle Y I}
    (t : L.H0 k) {c : k} (hc : c ≠ 0) :
    vanishingIdeal U (c • t) = vanishingIdeal U t := by
  let c_top : Γ(Y, ⊤) := (Y ↘ Spec (CommRingCat.of k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
  have hsec (i : I) :
      secOfH0 (c • t) i = Y.presheaf.map (homOfLE le_top).op c_top * secOfH0 t i := by
    refine section_ext_of_points fun A a ha ↦ ?_
    simp only [map_mul, Pi.mul_apply]
    rw [ofSection_secOfH0 (c • t) i A a ha,
        ofSection_secOfH0 t i A a ha, ofSection_map _ (homOfLE le_top).op ha]
    change (Spec.preimage (a ≫ (Y ↘ Spec (CommRingCat.of k)))).hom c * t.val i A a =
      ofSection c_top A a * t.val i A a
    congr 1
    rw [ofSection_eq landsIn_top, evalSection]
    have hpre := Spec.map_preimage (a ≫ (Y ↘ Spec (CommRingCat.of k)))
    have h1 := congrArg (fun g : Spec A ⟶ Spec (CommRingCat.of k) ↦
      (Scheme.ΓSpecIso A).hom (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) hpre
    have h_lhs : (Scheme.ΓSpecIso A).hom
        ((Spec.map (Spec.preimage (a ≫ (Y ↘ Spec (CommRingCat.of k))))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
        (Spec.preimage (a ≫ (Y ↘ Spec (CommRingCat.of k)))).hom c := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (a ≫ (Y ↘ Spec (CommRingCat.of k))))
      have hnat_c := congrArg (fun f ↦ (Scheme.ΓSpecIso A).hom (f c)) hnat
      rw [← ConcreteCategory.comp_apply (Scheme.ΓSpecIso (CommRingCat.of k)).inv, ← hnat_c]
      change (Scheme.ΓSpecIso A).hom ((Scheme.ΓSpecIso A).inv _) = _
      rw [← ConcreteCategory.comp_apply (Scheme.ΓSpecIso A).inv, Iso.inv_hom_id,
          ConcreteCategory.id_apply]
      rfl
    rw [h_lhs, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at h1
    rw [h1]
    change (Scheme.ΓSpecIso A).hom (a.appTop c_top) =
      (Scheme.ΓSpecIso A).hom ((a.appLE ⊤ ⊤ landsIn_top) c_top)
    rfl
  ext f
  simp only [mem_vanishingIdeal_iff]
  refine forall₄_congr fun x hx i hxi ↦ ?_
  have hass : Associated (Y.presheaf.germ (L.opens i) x hxi (secOfH0 (c • t) i))
      (Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i)) := by
    rw [hsec i, map_mul]
    have hu : IsUnit (Y.presheaf.germ (L.opens i) x hxi (Y.presheaf.map (homOfLE le_top).op c_top)) :=
      (IsUnit.mk0 c hc).map
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Y ↘ Spec (CommRingCat.of k)).appTop ≫
          Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.germ (L.opens i) x hxi).hom)
    exact ⟨hu.unit⁻¹, by rw [mul_comm (Y.presheaf.germ _ _ _ _), mul_assoc, hu.mul_val_inv, mul_one]⟩
  rw [span_singleton_eq_of_associated hass]

/-- Pulling back a global section along a scheme morphism `f : Y ⟶ Z` (over `ℂ`, possibly twisting
the base `Spec ℂ`). -/
def pullH0 {Y Z : Scheme.{0}} [Y.Over (Spec (CommRingCat.of ℂ))]
    [Z.Over (Spec (CommRingCat.of ℂ))] {I : Type} {L : LineBundle Z I} (f : Y ⟶ Z)
    (t : L.H0 ℂ) : (L.pull f).H0 ℂ :=
  ⟨fun i A x ↦ if LandsIn x (f ⁻¹ᵁ L.opens i) then t.val i A (x ≫ f) else 0,
    ⟨⟨fun i A B φ x hx ↦ by
        change LandsIn x (f ⁻¹ᵁ L.opens i) at hx
        simp only [hx.comp (Spec.map φ), hx, ↓reduceIte, Category.assoc]
        exact t.property.1.1 i φ (x ≫ f) (landsIn_preimage.mp hx),
      fun i j A x hi hj ↦ by
        change LandsIn x (f ⁻¹ᵁ L.opens i) at hi
        change LandsIn x (f ⁻¹ᵁ L.opens j) at hj
        simp only [hi, hj, ↓reduceIte]
        exact t.property.1.2 i j A (x ≫ f) (landsIn_preimage.mp hi) (landsIn_preimage.mp hj)⟩,
      fun i A x hnot ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnot⟩⟩

lemma secOfH0_pullH0 {Y Z : Scheme.{0}} [Y.Over (Spec (CommRingCat.of ℂ))]
    [Z.Over (Spec (CommRingCat.of ℂ))] {I : Type} {L : LineBundle Z I} (f : Y ⟶ Z)
    (t : L.H0 ℂ) (i : I) :
    secOfH0 (pullH0 f t) i = f.app (L.opens i) (secOfH0 t i) := by
  refine section_ext_of_points fun A a ha ↦ ?_
  have ha' : LandsIn a (f ⁻¹ᵁ L.opens i) := ha
  have hL : ofSection (secOfH0 (pullH0 f t) i) A a = (pullH0 f t).val i A a :=
    ofSection_secOfH0 (pullH0 f t) i A a ha
  rw [hL]
  change (if LandsIn a (f ⁻¹ᵁ L.opens i) then t.val i A (a ≫ f) else 0) = _
  simp only [ha', ↓reduceIte]
  rw [← ofSection_secOfH0 t i A (a ≫ f) (landsIn_preimage.mp ha'),
      ofSection_eq (landsIn_preimage.mp ha')]
  change evalSection (a ≫ f) (landsIn_preimage.mp ha') (secOfH0 t i) =
    ofSection (f.app (L.opens i) (secOfH0 t i)) A a
  rw [ofSection_eq ha', evalSection, evalSection]
  have h1 := Scheme.Hom.appLE_comp_appLE a f (L.opens i) (f ⁻¹ᵁ L.opens i) ⊤ le_rfl ha'
  rw [← Scheme.Hom.app_eq_appLE] at h1
  change ((a ≫ f).appLE (L.opens i) ⊤ (landsIn_preimage.mp ha') ≫ (Scheme.ΓSpecIso A).hom) (secOfH0 t i) =
    ((f.app (L.opens i) ≫ a.appLE (f ⁻¹ᵁ L.opens i) ⊤ ha') ≫ (Scheme.ΓSpecIso A).hom) (secOfH0 t i)
  rw [← h1]

/-- Transport a nonzero section `t : L₁.H0 ℂ` along an isomorphism `L₁ ≅ L₂` (given by a frame `u`
of `L₁.mul L₂.inv`) to a section `t₂ : L₂.H0 ℂ` with the **exact same** vanishing ideal on every
open `U` (and `t₂ ≠ 0` when `t ≠ 0`). -/
theorem exists_transport_H0_of_isFrame {Y : Scheme.{0}} [Y.Over (Spec (CommRingCat.of ℂ))]
    {I J : Type} {L₁ : LineBundle Y I} {L₂ : LineBundle Y J}
    {u : I × J → PointFn Y} (hu : (L₁.mul L₂.inv).IsFrame u) (t₁ : L₁.H0 ℂ) :
    ∃ t₂ : L₂.H0 ℂ,
      (t₁ ≠ 0 → t₂ ≠ 0) ∧
      ∀ U : Y.Opens, vanishingIdeal U t₁ = vanishingIdeal U t₂ := by
  have hex_u (ij : I × J) : ∃ s : Γ(Y, L₁.opens ij.1 ⊓ L₂.opens ij.2)ˣ,
      ∀ (A : CommRingCat.{0}) (a : Spec A ⟶ Y), LandsIn a (L₁.opens ij.1 ⊓ L₂.opens ij.2) →
        ofSection (s : Γ(Y, L₁.opens ij.1 ⊓ L₂.opens ij.2)) A a = u ij A a := by
    obtain ⟨s₀, hs₀⟩ := (hu.1.1 ij).exists_ofSection
    obtain ⟨s₁₀, hs₁⟩ := (hu.inv.1.1 ij).exists_ofSection
    let s₀' : Γ(Y, L₁.opens ij.1 ⊓ L₂.opens ij.2) := s₀
    let s₁' : Γ(Y, L₁.opens ij.1 ⊓ L₂.opens ij.2) := s₁₀
    have hmul : s₀' * s₁' = 1 := by
      refine section_ext_of_points fun A a ha ↦ ?_
      simp only [map_mul, Pi.mul_apply]
      change ofSection s₀ A a * ofSection s₁₀ A a = ofSection 1 A a
      rw [hs₀ A a ha, hs₁ A a ha, ofSection_eq ha, map_one]
      exact Ring.mul_inverse_cancel _ (hu.2 ij A a ha)
    exact ⟨⟨s₀', s₁', hmul, by rw [mul_comm, hmul]⟩, hs₀⟩
  choose u_sec hu_sec using hex_u
  have hex_t2 (j : J) : ∃ s : Γ(Y, L₂.opens j),
      ∀ (i : I),
        Y.presheaf.map (homOfLE (inf_le_right : L₁.opens i ⊓ L₂.opens j ≤ L₂.opens j)).op s =
          ((u_sec (i, j))⁻¹ : Γ(Y, L₁.opens i ⊓ L₂.opens j)ˣ).val *
            Y.presheaf.map (homOfLE (inf_le_left : L₁.opens i ⊓ L₂.opens j ≤ L₁.opens i)).op
              (secOfH0 t₁ i) := by
    have hcov : L₂.opens j ≤ ⨆ i : I, L₁.opens i ⊓ L₂.opens j := by
      rw [← iSup_inf_eq, L₁.cover, top_inf_eq]
    obtain ⟨s, hs, -⟩ := Y.sheaf.existsUnique_gluing' (fun i : I ↦ L₁.opens i ⊓ L₂.opens j) (L₂.opens j)
      (fun i ↦ homOfLE inf_le_right) hcov
      (fun i ↦ ((u_sec (i, j))⁻¹ : Γ(Y, L₁.opens i ⊓ L₂.opens j)ˣ).val *
        Y.presheaf.map (homOfLE inf_le_left).op (secOfH0 t₁ i))
      (fun i₁ i₂ ↦ by
        refine section_ext_of_points fun A a ha ↦ ?_
        have h1 : LandsIn a (L₁.opens i₁ ⊓ L₂.opens j) := ha.mono inf_le_left
        have h2 : LandsIn a (L₁.opens i₂ ⊓ L₂.opens j) := ha.mono inf_le_right
        have hi1 : LandsIn a (L₁.opens i₁) := (landsIn_inf.mp h1).1
        have hi2 : LandsIn a (L₁.opens i₂) := (landsIn_inf.mp h2).1
        have hj : LandsIn a (L₂.opens j) := (landsIn_inf.mp h1).2
        change ofSection (Y.presheaf.map (homOfLE (inf_le_left : (L₁.opens i₁ ⊓ L₂.opens j) ⊓ (L₁.opens i₂ ⊓ L₂.opens j) ≤
              L₁.opens i₁ ⊓ L₂.opens j)).op _) A a =
          ofSection (Y.presheaf.map (homOfLE (inf_le_right : (L₁.opens i₁ ⊓ L₂.opens j) ⊓ (L₁.opens i₂ ⊓ L₂.opens j) ≤
              L₁.opens i₂ ⊓ L₂.opens j)).op _) A a
        rw [ofSection_map _ (homOfLE (inf_le_left : (L₁.opens i₁ ⊓ L₂.opens j) ⊓ (L₁.opens i₂ ⊓ L₂.opens j) ≤
              L₁.opens i₁ ⊓ L₂.opens j)).op ha,
            ofSection_map _ (homOfLE (inf_le_right : (L₁.opens i₁ ⊓ L₂.opens j) ⊓ (L₁.opens i₂ ⊓ L₂.opens j) ≤
              L₁.opens i₂ ⊓ L₂.opens j)).op ha]
        simp only [map_mul, Pi.mul_apply]
        rw [ofSection_map _ (homOfLE (inf_le_left : L₁.opens i₁ ⊓ L₂.opens j ≤ L₁.opens i₁)).op h1,
            ofSection_map _ (homOfLE (inf_le_left : L₁.opens i₂ ⊓ L₂.opens j ≤ L₁.opens i₂)).op h2,
            ofSection_secOfH0 t₁ i₁ A a hi1, ofSection_secOfH0 t₁ i₂ A a hi2]
        have hinv (k : I) (hk : LandsIn a (L₁.opens k ⊓ L₂.opens j)) :
            ofSection ((u_sec (k, j))⁻¹ : Γ(Y, L₁.opens k ⊓ L₂.opens j)ˣ).val A a * u (k, j) A a = 1 := by
          rw [← hu_sec (k, j) A a hk]
          change (ofSection ((u_sec (k, j))⁻¹ : _ˣ).val * ofSection (u_sec (k, j) : _ˣ).val) A a = 1
          rw [← map_mul, Units.inv_mul, ofSection_eq hk, map_one]
        have hu_tr := hu.1.2 (i₁, j) (i₂, j) A a h1 h2
        have hu_tr' : u (i₁, j) A a = L₁.transition i₁ i₂ A a * u (i₂, j) A a := by
          simpa [LineBundle.mul, LineBundle.inv, L₂.transition_self j A a hj] using hu_tr
        have ht_tr := t₁.property.1.2 i₁ i₂ A a hi1 hi2
        have hmul1 : u (i₁, j) A a *
            (ofSection ((u_sec (i₁, j))⁻¹ : Γ(Y, L₁.opens i₁ ⊓ L₂.opens j)ˣ).val A a * t₁.val i₁ A a) =
            u (i₁, j) A a *
            (ofSection ((u_sec (i₂, j))⁻¹ : Γ(Y, L₁.opens i₂ ⊓ L₂.opens j)ˣ).val A a * t₁.val i₂ A a) := by
          calc u (i₁, j) A a * (ofSection ((u_sec (i₁, j))⁻¹ : _ˣ).val A a * t₁.val i₁ A a)
              = (ofSection ((u_sec (i₁, j))⁻¹ : _ˣ).val A a * u (i₁, j) A a) * t₁.val i₁ A a := by ring
            _ = t₁.val i₁ A a := by rw [hinv i₁ h1, one_mul]
            _ = L₁.transition i₁ i₂ A a * t₁.val i₂ A a := ht_tr
            _ = L₁.transition i₁ i₂ A a *
                  ((ofSection ((u_sec (i₂, j))⁻¹ : _ˣ).val A a * u (i₂, j) A a) * t₁.val i₂ A a) := by
                  rw [hinv i₂ h2, one_mul]
            _ = (L₁.transition i₁ i₂ A a * u (i₂, j) A a) *
                  (ofSection ((u_sec (i₂, j))⁻¹ : _ˣ).val A a * t₁.val i₂ A a) := by ring
            _ = u (i₁, j) A a *
                  (ofSection ((u_sec (i₂, j))⁻¹ : _ˣ).val A a * t₁.val i₂ A a) := by rw [← hu_tr']
        exact (hu.2 (i₁, j) A a h1).mul_left_cancel hmul1)
    exact ⟨s, hs⟩
  choose t2_sec ht2_sec using hex_t2
  have ht2_isSec : L₂.IsSection (fun j ↦ ofSection (t2_sec j)) := by
    refine ⟨fun j ↦ isRegularOn_ofSection _, fun j₁ j₂ A a hj₁ hj₂ ↦ ?_⟩
    have hsec_eq :
        Y.presheaf.map (homOfLE (inf_le_left : L₂.opens j₁ ⊓ L₂.opens j₂ ≤ L₂.opens j₁)).op (t2_sec j₁) =
        (L₂.exists_unit_transition j₁ j₂).choose.val *
          Y.presheaf.map (homOfLE (inf_le_right : L₂.opens j₁ ⊓ L₂.opens j₂ ≤ L₂.opens j₂)).op (t2_sec j₂) := by
      have hg2 := (L₂.exists_unit_transition j₁ j₂).choose_spec
      refine Y.sheaf.eq_of_locally_eq' (fun i : I ↦ L₁.opens i ⊓ (L₂.opens j₁ ⊓ L₂.opens j₂))
        (L₂.opens j₁ ⊓ L₂.opens j₂) (fun i ↦ homOfLE inf_le_right) (by
          rw [← iSup_inf_eq, L₁.cover, top_inf_eq]) _ _ fun i ↦ ?_
      refine section_ext_of_points fun B b hb ↦ ?_
      have hbi : LandsIn b (L₁.opens i) := (landsIn_inf.mp hb).1
      have hb12 : LandsIn b (L₂.opens j₁ ⊓ L₂.opens j₂) := (landsIn_inf.mp hb).2
      have hb1 : LandsIn b (L₂.opens j₁) := (landsIn_inf.mp hb12).1
      have hb2 : LandsIn b (L₂.opens j₂) := (landsIn_inf.mp hb12).2
      have hbi1 : LandsIn b (L₁.opens i ⊓ L₂.opens j₁) := landsIn_inf.mpr ⟨hbi, hb1⟩
      have hbi2 : LandsIn b (L₁.opens i ⊓ L₂.opens j₂) := landsIn_inf.mpr ⟨hbi, hb2⟩
      have hval (j : J) (hbj : LandsIn b (L₂.opens j)) :
          ofSection (t2_sec j) B b =
            ofSection ((u_sec (i, j))⁻¹ : _ˣ).val B b * t₁.val i B b := by
        have h1 := congrArg (fun s ↦ ofSection s B b) (ht2_sec j i)
        simp only [map_mul, Pi.mul_apply] at h1
        rw [ofSection_map _ (homOfLE inf_le_right).op (landsIn_inf.mpr ⟨hbi, hbj⟩),
            ofSection_map _ (homOfLE inf_le_left).op (landsIn_inf.mpr ⟨hbi, hbj⟩),
            ofSection_secOfH0 t₁ i B b hbi] at h1
        exact h1
      change ofSection (Y.presheaf.map (homOfLE (inf_le_right : L₁.opens i ⊓ (L₂.opens j₁ ⊓ L₂.opens j₂) ≤ L₂.opens j₁ ⊓ L₂.opens j₂)).op _) B b =
        ofSection (Y.presheaf.map (homOfLE (inf_le_right : L₁.opens i ⊓ (L₂.opens j₁ ⊓ L₂.opens j₂) ≤ L₂.opens j₁ ⊓ L₂.opens j₂)).op _) B b
      rw [ofSection_map _ (homOfLE (inf_le_right : L₁.opens i ⊓ (L₂.opens j₁ ⊓ L₂.opens j₂) ≤ L₂.opens j₁ ⊓ L₂.opens j₂)).op hb,
          ofSection_map _ (homOfLE (inf_le_right : L₁.opens i ⊓ (L₂.opens j₁ ⊓ L₂.opens j₂) ≤ L₂.opens j₁ ⊓ L₂.opens j₂)).op hb]
      simp only [map_mul, Pi.mul_apply]
      rw [ofSection_map _ (homOfLE (inf_le_left : L₂.opens j₁ ⊓ L₂.opens j₂ ≤ L₂.opens j₁)).op hb12,
          hg2 B b hb12,
          ofSection_map _ (homOfLE (inf_le_right : L₂.opens j₁ ⊓ L₂.opens j₂ ≤ L₂.opens j₂)).op hb12,
          hval j₁ hb1, hval j₂ hb2]
      have hinv (j : J) (hbj : LandsIn b (L₁.opens i ⊓ L₂.opens j)) :
          ofSection ((u_sec (i, j))⁻¹ : _ˣ).val B b * u (i, j) B b = 1 := by
        rw [← hu_sec (i, j) B b hbj]
        change (ofSection ((u_sec (i, j))⁻¹ : _ˣ).val * ofSection (u_sec (i, j) : _ˣ).val) B b = 1
        rw [← map_mul, Units.inv_mul, ofSection_eq hbj, map_one]
      have hu_tr := hu.1.2 (i, j₁) (i, j₂) B b hbi1 hbi2
      have hL1_self : L₁.transition i i B b = 1 := L₁.transition_self i B b hbi
      have hu_tr' : u (i, j₁) B b = L₂.transition j₂ j₁ B b * u (i, j₂) B b := by
        simpa [LineBundle.mul, LineBundle.inv, hL1_self] using hu_tr
      have hL2_inv : L₂.transition j₂ j₁ B b * L₂.transition j₁ j₂ B b = 1 := by
        rw [L₂.transition_trans j₂ j₁ j₂ B b hb2 hb1 hb2, L₂.transition_self j₂ B b hb2]
      have hmul : u (i, j₁) B b * (ofSection ((u_sec (i, j₁))⁻¹ : _ˣ).val B b * t₁.val i B b) =
          u (i, j₁) B b * (L₂.transition j₁ j₂ B b * (ofSection ((u_sec (i, j₂))⁻¹ : _ˣ).val B b * t₁.val i B b)) := by
        calc u (i, j₁) B b * (ofSection ((u_sec (i, j₁))⁻¹ : _ˣ).val B b * t₁.val i B b)
            = (ofSection ((u_sec (i, j₁))⁻¹ : _ˣ).val B b * u (i, j₁) B b) * t₁.val i B b := by ring
          _ = t₁.val i B b := by rw [hinv j₁ hbi1, one_mul]
          _ = (L₂.transition j₂ j₁ B b * L₂.transition j₁ j₂ B b) *
                ((ofSection ((u_sec (i, j₂))⁻¹ : _ˣ).val B b * u (i, j₂) B b) * t₁.val i B b) := by
                rw [hL2_inv, hinv j₂ hbi2, one_mul, one_mul]
          _ = (L₂.transition j₂ j₁ B b * u (i, j₂) B b) *
                (L₂.transition j₁ j₂ B b * (ofSection ((u_sec (i, j₂))⁻¹ : _ˣ).val B b * t₁.val i B b)) := by ring
          _ = u (i, j₁) B b *
                (L₂.transition j₁ j₂ B b * (ofSection ((u_sec (i, j₂))⁻¹ : _ˣ).val B b * t₁.val i B b)) := by
                rw [← hu_tr']
      exact (hu.2 (i, j₁) B b hbi1).mul_left_cancel hmul
    have hval := congrArg (fun s ↦ ofSection s A a) hsec_eq
    have ha12 : LandsIn a (L₂.opens j₁ ⊓ L₂.opens j₂) := landsIn_inf.mpr ⟨hj₁, hj₂⟩
    simp only [map_mul, Pi.mul_apply] at hval
    rw [ofSection_map _ (homOfLE inf_le_left).op ha12,
        (L₂.exists_unit_transition j₁ j₂).choose_spec A a ha12,
        ofSection_map _ (homOfLE inf_le_right).op ha12] at hval
    exact hval
  let t₂ : L₂.H0 ℂ := ⟨fun j ↦ ofSection (t2_sec j), ⟨ht2_isSec, fun j A a hnot ↦
    ofSection_eq_zero hnot _⟩⟩
  have hsec2_eq (j : J) : secOfH0 t₂ j = t2_sec j :=
    section_ext_of_points fun A a ha ↦ ofSection_secOfH0 t₂ j A a ha
  have hass_t (x : Y) (i : I) (j : J) (hi : x ∈ L₁.opens i) (hj : x ∈ L₂.opens j) :
      Associated (Y.presheaf.germ (L₁.opens i) x hi (secOfH0 t₁ i))
        (Y.presheaf.germ (L₂.opens j) x hj (secOfH0 t₂ j)) := by
    rw [hsec2_eq j]
    have hgerm := congrArg (Y.presheaf.germ (L₁.opens i ⊓ L₂.opens j) x ⟨hi, hj⟩) (ht2_sec j i)
    rw [map_mul] at hgerm
    have hr := TopCat.Presheaf.germ_res_apply Y.presheaf
      (homOfLE (inf_le_right : L₁.opens i ⊓ L₂.opens j ≤ L₂.opens j)) x ⟨hi, hj⟩ (t2_sec j)
    have hl := TopCat.Presheaf.germ_res_apply Y.presheaf
      (homOfLE (inf_le_left : L₁.opens i ⊓ L₂.opens j ≤ L₁.opens i)) x ⟨hi, hj⟩ (secOfH0 t₁ i)
    rw [hr, hl] at hgerm
    have hu_g : IsUnit (Y.presheaf.germ (L₁.opens i ⊓ L₂.opens j) x ⟨hi, hj⟩ ((u_sec (i, j))⁻¹ : _ˣ).val) :=
      ((u_sec (i, j))⁻¹).isUnit.map (Y.presheaf.germ (L₁.opens i ⊓ L₂.opens j) x ⟨hi, hj⟩).hom
    exact ⟨hu_g.unit, by rw [hgerm, mul_comm]; rfl⟩
  refine ⟨t₂, fun ht1_ne ht2_zero ↦ ht1_ne ?_, fun U ↦ ?_⟩
  · apply Subtype.ext
    funext i A a
    by_cases ha : LandsIn a (L₁.opens i)
    · rw [← ofSection_secOfH0 t₁ i A a ha]
      have h0 : secOfH0 t₁ i = 0 := by
        refine TopCat.Presheaf.section_ext Y.sheaf (L₁.opens i) _ 0 fun x hx ↦ ?_
        obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (L₂.cover ▸ trivial : x ∈ ⨆ j, L₂.opens j)
        obtain ⟨u_x, hu_x⟩ := hass_t x i j hx hj
        have ht2_j : secOfH0 t₂ j = 0 := section_ext_of_points fun B b hb ↦ by
          rw [ofSection_secOfH0 t₂ j B b hb, ht2_zero]; simp [ofSection]
        rw [ht2_j, map_zero] at hu_x
        rw [map_zero]
        exact (u_x.isUnit.mul_left_eq_zero).mp hu_x
      rw [h0]; simp [ofSection]
    · exact t₁.property.2 i A a ha
  · ext f
    constructor
    · intro hf
      refine mem_vanishingIdeal_of_exists_chart fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (L₁.cover ▸ trivial : x ∈ ⨆ i, L₁.opens i)
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (L₂.cover ▸ trivial : x ∈ ⨆ j, L₂.opens j)
      refine ⟨j, hj, ?_⟩
      rw [← span_singleton_eq_of_associated (hass_t x i j hi hj)]
      exact mem_vanishingIdeal_iff.mp hf x hx i hi
    · intro hf
      refine mem_vanishingIdeal_of_exists_chart fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (L₁.cover ▸ trivial : x ∈ ⨆ i, L₁.opens i)
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (L₂.cover ▸ trivial : x ∈ ⨆ j, L₂.opens j)
      refine ⟨i, hi, ?_⟩
      rw [span_singleton_eq_of_associated (hass_t x i j hi hj)]
      exact mem_vanishingIdeal_iff.mp hf x hx j hj

private lemma appLE_eq_id_of_eq_id {Z : Scheme.{0}} {f : Z ⟶ Z} (h : f = 𝟙 Z)
    (U : Z.Opens) (hpre : U ≤ f ⁻¹ᵁ U) : f.appLE U U hpre = 𝟙 _ := by
  subst h
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Z.presheaf.map_id _

/-- Pulling back a vanishing ideal along `baseChangeAut hp σ` equals the vanishing ideal of the
pulled-back section `pullH0 (baseChangeAut hp σ).hom t`. -/
theorem vanishingIdeal_map_baseChangeAut
    {K : IntermediateField ℚ ℂ} {X : Over (Spec (CommRingCat.of K))}
    {X_ℂ : Over (Spec (CommRingCat.of ℂ))}
    {p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X}
    (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    [X_ℂ.left.Over (Spec (CommRingCat.of ℂ))]
    {I : Type} {L : LineBundle X_ℂ.left I} (t : L.H0 ℂ)
    (U : X.left.Opens) (σ : ℂ ≃ₐ[K] ℂ) :
    let U_ℂ : X_ℂ.left.Opens := p.left ⁻¹ᵁ U
    let hpre : U_ℂ ≤ (baseChangeAut hp σ).hom ⁻¹ᵁ U_ℂ := by
      rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p]
    (vanishingIdeal U_ℂ t).map ((baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ hpre).hom =
      vanishingIdeal U_ℂ (pullH0 (baseChangeAut hp σ).hom t) := by
  intro U_ℂ hpre
  let φ := (baseChangeAut hp σ).hom
  let ψ := (baseChangeAut hp σ).inv
  have hpre_inv : U_ℂ ≤ ψ ⁻¹ᵁ U_ℂ := by
    rw [← Scheme.Hom.comp_preimage, baseChangeAut_inv_comp_p]
  have h_lr : ψ.appLE U_ℂ U_ℂ hpre_inv ≫ φ.appLE U_ℂ U_ℂ hpre = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_id_of_eq_id (baseChangeAut hp σ).hom_inv_id U_ℂ _
  have h_rl : φ.appLE U_ℂ U_ℂ hpre ≫ ψ.appLE U_ℂ U_ℂ hpre_inv = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_id_of_eq_id (baseChangeAut hp σ).inv_hom_id U_ℂ _
  have hmap_mem (f : Γ(X_ℂ.left, U_ℂ)) :
      f ∈ (vanishingIdeal U_ℂ t).map (φ.appLE U_ℂ U_ℂ hpre).hom ↔
        ψ.appLE U_ℂ U_ℂ hpre_inv f ∈ vanishingIdeal U_ℂ t := by
    constructor
    · intro hf
      have hf' := Ideal.mem_map_of_mem (ψ.appLE U_ℂ U_ℂ hpre_inv).hom hf
      rw [Ideal.map_map] at hf'
      have hid : (ψ.appLE U_ℂ U_ℂ hpre_inv).hom.comp (φ.appLE U_ℂ U_ℂ hpre).hom = RingHom.id _ := by
        change (φ.appLE U_ℂ U_ℂ hpre ≫ ψ.appLE U_ℂ U_ℂ hpre_inv).hom = _
        rw [h_rl]; rfl
      rwa [hid, Ideal.map_id] at hf'
    · intro hf
      have hf' := Ideal.mem_map_of_mem (φ.appLE U_ℂ U_ℂ hpre).hom hf
      have heq : (φ.appLE U_ℂ U_ℂ hpre).hom (ψ.appLE U_ℂ U_ℂ hpre_inv f) = f := by
        change (ψ.appLE U_ℂ U_ℂ hpre_inv ≫ φ.appLE U_ℂ U_ℂ hpre) f = f
        rw [h_lr]; rfl
      rwa [heq] at hf'
  ext f
  rw [hmap_mem, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  constructor
  · intro hf x hx i hxi
    have hφx : φ x ∈ U_ℂ := hpre hx
    have hdiv := hf (φ x) hφx i hxi
    have hmap_div := Ideal.mem_map_of_mem (φ.stalkMap x).hom hdiv
    rw [Ideal.map_span, Set.image_singleton] at hmap_div
    have hgerm_f : φ.stalkMap x (X_ℂ.left.presheaf.germ U_ℂ (φ x) hφx (ψ.appLE U_ℂ U_ℂ hpre_inv f)) =
        X_ℂ.left.presheaf.germ U_ℂ x hx f := by
      have h1 := Scheme.Hom.germ_stalkMap_apply φ U_ℂ x hφx (ψ.appLE U_ℂ U_ℂ hpre_inv f)
      have h2 := TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf (homOfLE hpre) x hx
        (φ.app U_ℂ (ψ.appLE U_ℂ U_ℂ hpre_inv f))
      have h3 : X_ℂ.left.presheaf.map (homOfLE hpre).op (φ.app U_ℂ (ψ.appLE U_ℂ U_ℂ hpre_inv f)) = f := by
        change (ψ.appLE U_ℂ U_ℂ hpre_inv ≫ φ.appLE U_ℂ U_ℂ hpre) f = f
        rw [h_lr]; rfl
      rw [h1, ← h2, h3]
    have hgerm_t : φ.stalkMap x (X_ℂ.left.presheaf.germ (L.opens i) (φ x) hxi (secOfH0 t i)) =
        X_ℂ.left.presheaf.germ ((L.pull φ).opens i) x hxi (secOfH0 (pullH0 φ t) i) := by
      rw [secOfH0_pullH0]
      exact Scheme.Hom.germ_stalkMap_apply φ (L.opens i) x hxi (secOfH0 t i)
    change φ.stalkMap x _ ∈ Ideal.span {φ.stalkMap x _} at hmap_div
    rwa [hgerm_f, hgerm_t] at hmap_div
  · intro hf y hy i hyi
    let x : X_ℂ.left := ψ y
    have hφx_eq : φ x = y := by
      change (ψ ≫ φ) y = y
      rw [(baseChangeAut hp σ).inv_hom_id]; rfl
    have hx : x ∈ U_ℂ := hpre_inv hy
    have hxi : x ∈ (L.pull φ).opens i := by
      change φ x ∈ L.opens i
      rwa [hφx_eq]
    have hdiv := hf x hx i hxi
    have hmap_div := Ideal.mem_map_of_mem (ψ.stalkMap y).hom hdiv
    rw [Ideal.map_span, Set.image_singleton] at hmap_div
    have hgerm_f : ψ.stalkMap y (X_ℂ.left.presheaf.germ U_ℂ x hx f) =
        X_ℂ.left.presheaf.germ U_ℂ y hy (ψ.appLE U_ℂ U_ℂ hpre_inv f) := by
      have h1 := Scheme.Hom.germ_stalkMap_apply ψ U_ℂ y hx f
      have h2 := TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf (homOfLE hpre_inv) y hy (ψ.app U_ℂ f)
      rw [h1, ← h2]
      rfl
    have hgerm_t : ψ.stalkMap y (X_ℂ.left.presheaf.germ ((L.pull φ).opens i) x hxi (secOfH0 (pullH0 φ t) i)) =
        X_ℂ.left.presheaf.germ (L.opens i) y hyi (secOfH0 t i) := by
      rw [secOfH0_pullH0]
      change ψ.stalkMap y (X_ℂ.left.presheaf.germ (φ ⁻¹ᵁ L.opens i) (ψ y) hxi
          (φ.app (L.opens i) (secOfH0 t i))) = _
      have h1 := Scheme.Hom.germ_stalkMap_apply ψ (φ ⁻¹ᵁ L.opens i) y hxi (φ.app (L.opens i) (secOfH0 t i))
      rw [h1]
      have hpre_i : L.opens i ≤ ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i) := by
        rw [← Scheme.Hom.comp_preimage, (baseChangeAut hp σ).inv_hom_id]; exact le_rfl
      have h2 := TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf (homOfLE hpre_i) y hyi
        (ψ.app (φ ⁻¹ᵁ L.opens i) (φ.app (L.opens i) (secOfH0 t i)))
      rw [← h2]
      have hcomp_i : X_ℂ.left.presheaf.map (homOfLE hpre_i).op
          (ψ.app (φ ⁻¹ᵁ L.opens i) (φ.app (L.opens i) (secOfH0 t i))) = secOfH0 t i := by
        have hcomp := Scheme.Hom.appLE_comp_appLE ψ φ (L.opens i) (φ ⁻¹ᵁ L.opens i) (L.opens i) le_rfl hpre_i
        rw [← Scheme.Hom.app_eq_appLE] at hcomp
        change (φ.app (L.opens i) ≫ ψ.appLE (φ ⁻¹ᵁ L.opens i) (L.opens i) hpre_i) (secOfH0 t i) = _
        rw [hcomp]
        rw [appLE_eq_id_of_eq_id (baseChangeAut hp σ).inv_hom_id (L.opens i) hpre_i]; rfl
      rw [hcomp_i]
    change ψ.stalkMap y _ ∈ Ideal.span {ψ.stalkMap y _} at hmap_div
    rwa [hgerm_f, hgerm_t] at hmap_div

/-- When `H⁰(X_ℂ, L)` is one-dimensional over `ℂ` and the `Aut(ℂ / K)`-orbit of `L.picClass` is
countable, the `Aut(ℂ / K)`-orbit of `vanishingIdeal (p.left ⁻¹ᵁ U) t` is countable. -/
theorem countable_orbit_vanishingIdeal
    {K : IntermediateField ℚ ℂ} {X : Over (Spec (CommRingCat.of K))}
    {X_ℂ : Over (Spec (CommRingCat.of ℂ))}
    {p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X}
    (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    [X_ℂ.left.Over (Spec (CommRingCat.of ℂ))]
    (_h_over : (X_ℂ.left ↘ Spec (CommRingCat.of ℂ)) = X_ℂ.hom)
    {I : Type} {L : LineBundle X_ℂ.left I} (t : L.H0 ℂ) (ht_ne : t ≠ 0)
    (hdim1 : ∀ s : L.H0 ℂ, ∃ c : ℂ, s = c • t)
    (h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L.pull (baseChangeAut hp σ).hom).picClass).Countable)
    (U : X.left.Opens) :
    let U_ℂ : X_ℂ.left.Opens := p.left ⁻¹ᵁ U
    (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (vanishingIdeal U_ℂ t).map ((baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ (by
        rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p])).hom).Countable := by
  intro U_ℂ
  -- Helper: any nonzero section of `(L.pull φ_τ).H0 ℂ` has the SAME vanishing ideal as `pullH0 φ_τ t`!
  have hsame_ideal (τ : ℂ ≃ₐ[K] ℂ) (s' : (L.pull (baseChangeAut hp τ).hom).H0 ℂ) (hs' : s' ≠ 0) :
      vanishingIdeal U_ℂ s' = vanishingIdeal U_ℂ (pullH0 (baseChangeAut hp τ).hom t) := by
    let φ := (baseChangeAut hp τ).hom
    let ψ := (baseChangeAut hp τ).inv
    have hid_iso : ((L.pull φ).pull ψ).IsIsomorphic L := by
      apply LineBundle.picClass_eq_iff.mp
      rw [← LineBundle.pull_comp, (baseChangeAut hp τ).inv_hom_id, ← Pic.pull_picClass, Pic.pull_id]
    obtain ⟨u_id, hu_id⟩ := hid_iso
    obtain ⟨s₀, hs₀_ne, hs₀_van⟩ := exists_transport_H0_of_isFrame hu_id (pullH0 ψ s')
    have hpull_ne : pullH0 ψ s' ≠ 0 := by
      intro h0
      apply hs'
      apply Subtype.ext
      funext i A a
      by_cases ha : LandsIn a (φ ⁻¹ᵁ L.opens i)
      · have h1 := congrFun (congrFun (congrFun (congrArg Subtype.val h0) i) A) (a ≫ φ)
        have ha_ψ : LandsIn (a ≫ φ) (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i)) := by
          rw [landsIn_preimage, Category.assoc, (baseChangeAut hp τ).hom_inv_id, Category.comp_id]
          exact ha
        change (if LandsIn (a ≫ φ) (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i)) then s'.val i A ((a ≫ φ) ≫ ψ) else 0) = 0 at h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_ψ h, Category.assoc, (baseChangeAut hp τ).hom_inv_id,
            Category.comp_id] at h1
        exact h1
      · exact s'.property.2 i A a ha
    have hs₀_nz : s₀ ≠ 0 := hs₀_ne hpull_ne
    obtain ⟨c, hc⟩ := hdim1 s₀
    have hc_ne : c ≠ 0 := fun h0 ↦ hs₀_nz (by simp [hc, h0])
    have hvan_ψ : vanishingIdeal U_ℂ (pullH0 ψ s') = vanishingIdeal U_ℂ t := by
      rw [hs₀_van U_ℂ, hc, vanishingIdeal_smul_ne_zero U_ℂ t hc_ne]
    -- Now push `hvan_ψ` forward along `φ` via `vanishingIdeal_map_baseChangeAut`!
    have hpre : U_ℂ ≤ φ ⁻¹ᵁ U_ℂ := by rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p]
    have hpre_inv : U_ℂ ≤ ψ ⁻¹ᵁ U_ℂ := by rw [← Scheme.Hom.comp_preimage, baseChangeAut_inv_comp_p]
    have h1 := vanishingIdeal_map_baseChangeAut hp t U τ
    have h2 : (vanishingIdeal U_ℂ (pullH0 ψ s')).map (φ.appLE U_ℂ U_ℂ hpre).hom =
        vanishingIdeal U_ℂ s' := by
      have h_id_pull : vanishingIdeal U_ℂ (pullH0 φ (pullH0 ψ s')) = vanishingIdeal U_ℂ s' := by
        ext f
        have hsec_eq (i : I) :
            X_ℂ.left.presheaf.map (homOfLE (by
              change φ ⁻¹ᵁ (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i)) ≤ φ ⁻¹ᵁ L.opens i
              rw [← Scheme.Hom.comp_preimage, (baseChangeAut hp τ).hom_inv_id]; exact le_rfl)).op
              (secOfH0 s' i) = secOfH0 (pullH0 φ (pullH0 ψ s')) i := by
          rw [secOfH0_pullH0, secOfH0_pullH0]
          have hc1 : ψ.app (φ ⁻¹ᵁ L.opens i) ≫ φ.app (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i)) =
              (φ ≫ ψ).appLE (φ ⁻¹ᵁ L.opens i) (φ ⁻¹ᵁ (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i))) le_rfl := by
            rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
          change _ = (ψ.app (φ ⁻¹ᵁ L.opens i) ≫ φ.app (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i))) (secOfH0 s' i)
          rw [hc1]
          have h3 : ∀ {g : X_ℂ.left ⟶ X_ℂ.left} (hg : g = 𝟙 _) (V W : X_ℂ.left.Opens)
              (hVW : W ≤ V) (hWg : W ≤ g ⁻¹ᵁ V),
              g.appLE V W hWg = X_ℂ.left.presheaf.map (homOfLE hVW).op := by
            intro g hg V W hVW hWg
            subst hg
            simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
            rfl
          exact (congrArg (fun f : Γ(X_ℂ.left, φ ⁻¹ᵁ L.opens i) ⟶ Γ(X_ℂ.left, φ ⁻¹ᵁ (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i))) ↦
            f (secOfH0 s' i))
            (h3 (show φ ≫ ψ = 𝟙 _ from (baseChangeAut hp τ).hom_inv_id)
              (φ ⁻¹ᵁ L.opens i) (φ ⁻¹ᵁ (ψ ⁻¹ᵁ (φ ⁻¹ᵁ L.opens i)))
              (by rw [← Scheme.Hom.comp_preimage, (baseChangeAut hp τ).hom_inv_id]; exact le_rfl) le_rfl)).symm
        have hgerm_eq (x : X_ℂ.left) (i : I) (hxi : x ∈ (L.pull φ).opens i) :
            have hxi' : x ∈ (((L.pull φ).pull ψ).pull φ).opens i := by
              change φ (ψ (φ x)) ∈ L.opens i
              change (φ ≫ ψ ≫ φ) x ∈ L.opens i
              rw [← Category.assoc, (baseChangeAut hp τ).hom_inv_id, Category.id_comp]
              exact hxi
            X_ℂ.left.presheaf.germ (((L.pull φ).pull ψ).pull φ |>.opens i) x hxi'
              (secOfH0 (pullH0 φ (pullH0 ψ s')) i) =
            X_ℂ.left.presheaf.germ ((L.pull φ).opens i) x hxi (secOfH0 s' i) := by
          intro hxi'
          rw [← hsec_eq i]
          exact TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf _ x hxi' (secOfH0 s' i)
        constructor
        · intro hf
          refine mem_vanishingIdeal_of_exists_chart fun x hx ↦ ?_
          obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp ((L.pull φ).cover ▸ trivial : x ∈ ⨆ i, (L.pull φ).opens i)
          refine ⟨i, hxi, ?_⟩
          rw [← hgerm_eq x i hxi]
          exact mem_vanishingIdeal_iff.mp hf x hx i _
        · intro hf
          refine mem_vanishingIdeal_of_exists_chart fun x hx ↦ ?_
          obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp ((L.pull φ).cover ▸ trivial : x ∈ ⨆ i, (L.pull φ).opens i)
          have hxi' : x ∈ (((L.pull φ).pull ψ).pull φ).opens i := by
            change (φ ≫ ψ ≫ φ) x ∈ L.opens i
            rw [← Category.assoc, (baseChangeAut hp τ).hom_inv_id, Category.id_comp]
            exact hxi
          refine ⟨i, hxi', ?_⟩
          rw [hgerm_eq x i hxi]
          exact mem_vanishingIdeal_iff.mp hf x hx i hxi
      rw [← h_id_pull]
      exact vanishingIdeal_map_baseChangeAut hp (pullH0 ψ s') U τ
    rw [← h2, hvan_ψ, h1]
  -- Now factor the orbit through `Set.range (fun σ ↦ (L.pull (baseChangeAut hp σ).hom).picClass)`:
  have : Countable ↥(Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ (L.pull (baseChangeAut hp σ).hom).picClass) :=
    Set.countable_coe_iff.mpr h_orb
  let F : ↥(Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ (L.pull (baseChangeAut hp σ).hom).picClass) → Ideal Γ(X_ℂ.left, U_ℂ) :=
    fun ⟨_, h⟩ ↦ vanishingIdeal U_ℂ (pullH0 (baseChangeAut hp h.choose).hom t)
  refine (Set.countable_range F).mono ?_
  rintro _ ⟨σ, rfl⟩
  let pt : ↥(Set.range fun τ : ℂ ≃ₐ[K] ℂ ↦ (L.pull (baseChangeAut hp τ).hom).picClass) :=
    ⟨(L.pull (baseChangeAut hp σ).hom).picClass, ⟨σ, rfl⟩⟩
  refine ⟨pt, ?_⟩
  change vanishingIdeal U_ℂ (pullH0 (baseChangeAut hp pt.2.choose).hom t) =
    (vanishingIdeal U_ℂ t).map _
  rw [vanishingIdeal_map_baseChangeAut hp t U σ]
  let τ : ℂ ≃ₐ[K] ℂ := pt.2.choose
  have hτ : (L.pull (baseChangeAut hp τ).hom).picClass = (L.pull (baseChangeAut hp σ).hom).picClass :=
    pt.2.choose_spec
  obtain ⟨u, hu⟩ := LineBundle.picClass_eq_iff.mp hτ
  have hpull_τ_ne : pullH0 (baseChangeAut hp τ).hom t ≠ 0 := by
    intro h0
    apply ht_ne
    apply Subtype.ext
    funext i A a
    by_cases ha : LandsIn a (L.opens i)
    · have h1 := congrFun (congrFun (congrFun (congrArg Subtype.val h0) i) A)
        (a ≫ (baseChangeAut hp τ).inv)
      have ha_τ : LandsIn (a ≫ (baseChangeAut hp τ).inv) ((baseChangeAut hp τ).hom ⁻¹ᵁ L.opens i) := by
        rw [landsIn_preimage, Category.assoc, (baseChangeAut hp τ).inv_hom_id, Category.comp_id]
        exact ha
      change (if LandsIn (a ≫ (baseChangeAut hp τ).inv) ((baseChangeAut hp τ).hom ⁻¹ᵁ L.opens i)
          then t.val i A ((a ≫ (baseChangeAut hp τ).inv) ≫ (baseChangeAut hp τ).hom) else 0) = 0 at h1
      simp only [ha_τ, ↓reduceIte, Category.assoc, (baseChangeAut hp τ).inv_hom_id, Category.comp_id] at h1
      exact h1
    · exact t.property.2 i A a ha
  obtain ⟨s', hs'_ne, hs'_van⟩ := exists_transport_H0_of_isFrame hu (pullH0 (baseChangeAut hp τ).hom t)
  rw [hs'_van U_ℂ]
  exact hsame_ideal σ s' (hs'_ne hpull_τ_ne)

/-- **Local principality of `vanishingIdeal U t` on any affine open `U` of a locally Noetherian
integral scheme `Y`:** for every `x ∈ U` (with `x ∈ L.opens i`), there exists `f' ∈ vanishingIdeal U t`
whose germ at `x` is associated to `germ_x (secOfH0 t i)`. In particular, at every prime `𝔔` of
`Γ(Y, U)`, `(vanishingIdeal U t).map (algebraMap Γ(Y, U) (Localization.AtPrime 𝔔))` is principal! -/
theorem exists_mem_vanishingIdeal_associated_germ
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    [Y.Over (Spec (CommRingCat.of ℂ))]
    {I : Type} [Finite I] {L : LineBundle Y I} (t : L.H0 ℂ) (_ht_ne : t ≠ 0)
    {U : Y.Opens} (hU : IsAffineOpen U) {x : Y} (hx : x ∈ U) {i : I} (hxi : x ∈ L.opens i) :
    ∃ f' ∈ vanishingIdeal U t,
      Associated (Y.presheaf.germ U x hx f') (Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i)) := by
  classical
  -- Step 1: pick a basic open `Y.basicOpen h` with `x ∈ Y.basicOpen h ≤ U ⊓ L.opens i`:
  obtain ⟨h, hh_le, hx_h⟩ := hU.exists_basicOpen_le (V := U ⊓ L.opens i) ⟨x, hx, hxi⟩ hx
  have hh_le_U : Y.basicOpen h ≤ U := fun y hy ↦ (hh_le hy).1
  have hh_le_i : Y.basicOpen h ≤ L.opens i := fun y hy ↦ (hh_le hy).2
  -- Step 2: on `Y.basicOpen h`, `Γ(Y, Y.basicOpen h)` is `Localization.Away h` over `Γ(Y, U)`:
  let _ : Algebra Γ(Y, U) Γ(Y, Y.basicOpen h) := (Y.presheaf.map (homOfLE hh_le_U).op).hom.toAlgebra
  have hloc_h : IsLocalization.Away h Γ(Y, Y.basicOpen h) := hU.isLocalization_basicOpen h
  obtain ⟨⟨f₀, ⟨_, ⟨n, rfl⟩⟩⟩, hf₀_eq⟩ := IsLocalization.surj (Submonoid.powers h)
    (Y.presheaf.map (homOfLE hh_le_i).op (secOfH0 t i))
  -- `hf₀_eq` says: `res(secOfH0 t i) * res(h ^ n) = res(f₀)` in `Γ(Y, Y.basicOpen h)`!
  -- Step 3: for each `j : I`, cover `U ⊓ L.opens j` by finitely many basic opens `Y.basicOpen a` (`a ∈ Γ(Y, U)`):
  have : IsAffine (U : Scheme.{0}) := hU
  have : CompactSpace (U : Scheme.{0}) := inferInstance
  have : IsNoetherian (U : Scheme.{0}) := {}
  have hnoeth_U : NoetherianSpace U := inferInstance
  have hex_cover (j : I) : ∃ A : Finset Γ(Y, U),
      (∀ a ∈ A, Y.basicOpen a ≤ U ⊓ L.opens j) ∧
      (U ⊓ L.opens j : Set Y) = ⋃ a ∈ A, (Y.basicOpen a : Set Y) := by
    let W_sub : Set U := {y : U | y.1 ∈ L.opens j}
    have hW_comp : IsCompact W_sub := NoetherianSpace.isCompact W_sub
    have hcover_pts : ∀ y ∈ W_sub, ∃ a : Γ(Y, U), y.1 ∈ Y.basicOpen a ∧ Y.basicOpen a ≤ U ⊓ L.opens j := by
      intro y hy
      obtain ⟨a, ha_le, hya⟩ := hU.exists_basicOpen_le (V := U ⊓ L.opens j) ⟨y.1, y.2, hy⟩ y.2
      exact ⟨a, hya, ha_le⟩
    choose a_pt ha_mem ha_le using fun y : W_sub ↦ hcover_pts y.1 y.2
    have hopen_sub (y : W_sub) : IsOpen ((Subtype.val : U → Y) ⁻¹' (Y.basicOpen (a_pt y) : Set Y)) :=
      (Y.basicOpen (a_pt y)).isOpen.preimage continuous_subtype_val
    have hW_sub_cov : W_sub ⊆ ⋃ y : W_sub, (Subtype.val : U → Y) ⁻¹' (Y.basicOpen (a_pt y) : Set Y) :=
      fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ha_mem ⟨y, hy⟩⟩
    obtain ⟨S_fin, hS_cov⟩ := hW_comp.elim_finite_subcover _ hopen_sub hW_sub_cov
    refine ⟨S_fin.image a_pt, ?_, Set.Subset.antisymm ?_ ?_⟩
    · intro a ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ha
      exact ha_le y
    · intro y ⟨hyU, hyj⟩
      obtain ⟨w, hwS, hyw⟩ := Set.mem_iUnion₂.mp (hS_cov (show (⟨y, hyU⟩ : U) ∈ W_sub from hyj))
      exact Set.mem_iUnion₂.mpr ⟨a_pt w, Finset.mem_image_of_mem a_pt hwS, hyw⟩
    · intro y hy
      obtain ⟨a, haA, hya⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp haA
      exact ha_le w hya
  choose A_cov hA_le hA_eq using hex_cover
  -- Step 4: for each `j : I` and `a ∈ A_cov j`, find `M_{j, a}` such that `h^{M_{j, a}} * f₀|_{D(a)} ∈ (secOfH0 t j|_{D(a)})`:
  have hex_M (j : I) (a : A_cov j) : ∃ (M : ℕ) (s_ja : Γ(Y, Y.basicOpen a.1)),
      Y.presheaf.map (homOfLE (fun y hy ↦ (hA_le j a.1 a.2 hy).1 : Y.basicOpen a.1 ≤ U)).op
        (h ^ M * f₀) =
      s_ja * Y.presheaf.map (homOfLE (fun y hy ↦ (hA_le j a.1 a.2 hy).2 : Y.basicOpen a.1 ≤ L.opens j)).op
        (secOfH0 t j) := by
    have ha_le_U : Y.basicOpen a.1 ≤ U := fun y hy ↦ (hA_le j a.1 a.2 hy).1
    have ha_le_j : Y.basicOpen a.1 ≤ L.opens j := fun y hy ↦ (hA_le j a.1 a.2 hy).2
    let h_a : Γ(Y, Y.basicOpen a.1) := Y.presheaf.map (homOfLE ha_le_U).op h
    have hUa_aff : IsAffineOpen (Y.basicOpen a.1) := hU.basicOpen a.1
    have h_inter : Y.basicOpen h_a = Y.basicOpen a.1 ⊓ Y.basicOpen h := by
      simp [h_a, inf_comm]
    have h_inter_le_ij : Y.basicOpen h_a ≤ L.opens i ⊓ L.opens j := by
      intro y hy
      rw [h_inter] at hy
      exact ⟨hh_le_i hy.2, ha_le_j hy.1⟩
    obtain ⟨g_ij, hg_ij⟩ := L.exists_unit_transition i j
    -- On `Y.basicOpen h_a`, `f₀ = h^n * g_ij * secOfH0 t j`!
    let q_loc : Γ(Y, Y.basicOpen h_a) :=
      Y.presheaf.map (homOfLE (fun y hy ↦ (h_inter ▸ hy).2 : Y.basicOpen h_a ≤ Y.basicOpen h)).op
        (Y.presheaf.map (homOfLE hh_le_U).op (h ^ n)) *
      Y.presheaf.map (homOfLE h_inter_le_ij).op g_ij.val
    let _ : Algebra Γ(Y, Y.basicOpen a.1) Γ(Y, Y.basicOpen h_a) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op).hom.toAlgebra
    have hloc_ha : IsLocalization.Away h_a Γ(Y, Y.basicOpen h_a) :=
      hUa_aff.isLocalization_basicOpen h_a
    obtain ⟨⟨s_ja, ⟨_, ⟨M, rfl⟩⟩⟩, hs_eq⟩ := IsLocalization.surj (Submonoid.powers h_a) q_loc
    refine ⟨M, s_ja, ?_⟩
    -- Check equality in `Γ(Y, Y.basicOpen a.1)`:
    by_cases hne : (Y.basicOpen a.1 : Set Y).Nonempty
    · have hη_a : genericPoint Y ∈ Y.basicOpen a.1 := genericPoint_mem hne.choose_spec
      have hη_h : genericPoint Y ∈ Y.basicOpen h := genericPoint_mem hx_h
      have hη_ha : genericPoint Y ∈ Y.basicOpen h_a := by rw [h_inter]; exact ⟨hη_a, hη_h⟩
      -- Inject into `Γ(Y, Y.basicOpen h_a)` via `germ_injective_of_isIntegral`!
      refine germ_injective_of_isIntegral Y (U := Y.basicOpen a.1) (genericPoint Y) hη_a ?_
      rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (Y.basicOpen_le h_a)) (genericPoint Y) hη_ha,
          ← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (Y.basicOpen_le h_a)) (genericPoint Y) hη_ha]
      congr 1
      -- Now prove equality directly in `Γ(Y, Y.basicOpen h_a)` via `section_ext_of_points`!
      refine section_ext_of_points fun A pt hpt ↦ ?_
      have hpt_a : LandsIn pt (Y.basicOpen a.1) := hpt.mono (Y.basicOpen_le h_a)
      have hpt_h : LandsIn pt (Y.basicOpen h) := hpt.mono (fun y hy ↦ (h_inter ▸ hy).2)
      have hpt_U : LandsIn pt U := hpt_a.mono ha_le_U
      have hpt_i : LandsIn pt (L.opens i) := hpt_h.mono hh_le_i
      have hpt_j : LandsIn pt (L.opens j) := hpt_a.mono ha_le_j
      have hpt_ij : LandsIn pt (L.opens i ⊓ L.opens j) := landsIn_inf.mpr ⟨hpt_i, hpt_j⟩
      -- Evaluate both `hs_eq` and `hf₀_eq` at `pt`:
      have hs_pt := congrArg (fun r ↦ ofSection r A pt) hs_eq
      have hf_pt := congrArg (fun r ↦ ofSection r A pt) hf₀_eq
      simp only [map_mul, Pi.mul_apply, h_a, q_loc] at hs_pt hf_pt
      have h_of_pow (k : ℕ) : ofSection (h ^ k) A pt = ofSection h A pt ^ k := by
        rw [ofSection_eq hpt_U, ofSection_eq hpt_U, map_pow]
      have hL_pt : ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op
            (Y.presheaf.map (homOfLE ha_le_U).op (h ^ M * f₀))) A pt =
          ofSection h A pt ^ M * ofSection f₀ A pt := by
        rw [ofSection_map _ (homOfLE (Y.basicOpen_le h_a)).op hpt,
            ofSection_map _ (homOfLE ha_le_U).op hpt_a]
        simp only [map_mul, Pi.mul_apply, h_of_pow]
      have hR_pt : ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op
            (s_ja * Y.presheaf.map (homOfLE ha_le_j).op (secOfH0 t j))) A pt =
          ofSection s_ja A pt * t.val j A pt := by
        rw [ofSection_map _ (homOfLE (Y.basicOpen_le h_a)).op hpt]
        simp only [map_mul, Pi.mul_apply]
        rw [ofSection_map _ (homOfLE ha_le_j).op hpt_a, ofSection_secOfH0 t j A pt hpt_j]
      change ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op
            (Y.presheaf.map (homOfLE ha_le_U).op (h ^ M * f₀))) A pt =
          ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op
            (s_ja * Y.presheaf.map (homOfLE ha_le_j).op (secOfH0 t j))) A pt
      rw [hL_pt, hR_pt]
      -- Simplify `hs_pt` and `hf_pt`:
      have hs_pt' : ofSection s_ja A pt =
          (ofSection h A pt ^ n * L.transition i j A pt) * ofSection h A pt ^ M := by
        have h1 : ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op s_ja) A pt =
            ofSection s_ja A pt := ofSection_map _ (homOfLE (Y.basicOpen_le h_a)).op hpt
        have h2 : ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op
            (Y.presheaf.map (homOfLE ha_le_U).op h ^ M)) A pt = ofSection h A pt ^ M := by
          rw [ofSection_map _ (homOfLE (Y.basicOpen_le h_a)).op hpt, ← map_pow,
              ofSection_map _ (homOfLE ha_le_U).op hpt_a, h_of_pow]
        have h3 : ofSection (Y.presheaf.map (homOfLE (fun y hy ↦ (h_inter ▸ hy).2 : Y.basicOpen h_a ≤ Y.basicOpen h)).op
            (Y.presheaf.map (homOfLE hh_le_U).op (h ^ n))) A pt = ofSection h A pt ^ n := by
          rw [ofSection_map _ (homOfLE _).op hpt, ofSection_map _ (homOfLE hh_le_U).op hpt_h, h_of_pow]
        have h4 : ofSection (Y.presheaf.map (homOfLE h_inter_le_ij).op g_ij.val) A pt =
            L.transition i j A pt := by
          rw [ofSection_map _ (homOfLE h_inter_le_ij).op hpt, hg_ij A pt hpt_ij]
        change ofSection (Y.presheaf.map (homOfLE (fun y hy ↦ (h_inter ▸ hy).2 : Y.basicOpen h_a ≤ Y.basicOpen h)).op
            (Y.presheaf.map (homOfLE hh_le_U).op (h ^ n))) A pt *
            ofSection (Y.presheaf.map (homOfLE h_inter_le_ij).op g_ij.val) A pt *
            ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op
              (Y.presheaf.map (homOfLE ha_le_U).op h ^ M)) A pt =
            ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le h_a)).op s_ja) A pt at hs_pt
        rw [h1, h2, h3, h4] at hs_pt
        exact hs_pt.symm
      have hf_pt' : ofSection f₀ A pt = t.val i A pt * ofSection h A pt ^ n := by
        have h1 : ofSection (Y.presheaf.map (homOfLE hh_le_i).op (secOfH0 t i)) A pt = t.val i A pt := by
          rw [ofSection_map _ (homOfLE hh_le_i).op hpt_h, ofSection_secOfH0 t i A pt hpt_i]
        have h2 : ofSection (Y.presheaf.map (homOfLE hh_le_U).op (h ^ n)) A pt = ofSection h A pt ^ n := by
          rw [ofSection_map _ (homOfLE hh_le_U).op hpt_h, h_of_pow]
        have h3 : ofSection (Y.presheaf.map (homOfLE hh_le_U).op f₀) A pt = ofSection f₀ A pt :=
          ofSection_map _ (homOfLE hh_le_U).op hpt_h
        change ofSection (Y.presheaf.map (homOfLE hh_le_i).op (secOfH0 t i)) A pt *
            ofSection (Y.presheaf.map (homOfLE hh_le_U).op (h ^ n)) A pt =
            ofSection (Y.presheaf.map (homOfLE hh_le_U).op f₀) A pt at hf_pt
        rw [h1, h2, h3] at hf_pt
        exact hf_pt.symm
      rw [hs_pt', hf_pt', t.property.1.2 i j A pt hpt_i hpt_j]
      ring
    · -- If `Y.basicOpen a.1` is empty, `Γ(Y, Y.basicOpen a.1)` is subsingleton!
      refine TopCat.Presheaf.section_ext Y.sheaf (Y.basicOpen a.1) _ _ fun y hy ↦ ?_
      exact False.elim (hne ⟨y, hy⟩)
  choose M_ja s_ja hs_ja using hex_M
  -- Take one global `M` larger than all `M_ja`:
  let _ : Fintype I := Fintype.ofFinite I
  let M : ℕ := Finset.univ.sup fun j : I ↦ (A_cov j).attach.sup fun a ↦ M_ja j a
  have hM_ge (j : I) (a : A_cov j) : M_ja j a ≤ M :=
    le_trans (Finset.le_sup (f := fun a : A_cov j ↦ M_ja j a) (Finset.mem_attach _ a))
      (Finset.le_sup (f := fun j : I ↦ (A_cov j).attach.sup fun a ↦ M_ja j a) (Finset.mem_univ j))
  refine ⟨h ^ M * f₀, ?_, ?_⟩
  · -- Show `h ^ M * f₀ ∈ vanishingIdeal U t`:
    rw [mem_vanishingIdeal_iff]
    intro y hyU j hyj
    have hy_in : y ∈ ⋃ a ∈ A_cov j, (Y.basicOpen a : Set Y) := by
      rw [← hA_eq j]; exact ⟨hyU, hyj⟩
    obtain ⟨a, haA, hya⟩ := Set.mem_iUnion₂.mp hy_in
    let a' : A_cov j := ⟨a, haA⟩
    have ha_le_U : Y.basicOpen a ≤ U := fun z hz ↦ (hA_le j a haA hz).1
    have ha_le_j : Y.basicOpen a ≤ L.opens j := fun z hz ↦ (hA_le j a haA hz).2
    have hpow_split : h ^ M * f₀ = h ^ (M - M_ja j a') * (h ^ M_ja j a' * f₀) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hM_ge j a')]
    rw [hpow_split, map_mul]
    have h1 : Y.presheaf.germ U y hyU (h ^ M_ja j a' * f₀) =
        Y.presheaf.germ (Y.basicOpen a) y hya
          (Y.presheaf.map (homOfLE ha_le_U).op (h ^ M_ja j a' * f₀)) :=
      (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE ha_le_U) y hya _).symm
    rw [h1, hs_ja j a', map_mul, TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE ha_le_j) y hya]
    rw [Ideal.mem_span_singleton]
    exact ⟨Y.presheaf.germ U y hyU (h ^ (M - M_ja j a')) *
        Y.presheaf.germ (Y.basicOpen a) y hya (s_ja j a'), by ring⟩
  · -- At `x ∈ Y.basicOpen h`, `germ_x (h ^ M * f₀) = germ_x (h ^ (M + n)) * germ_x (secOfH0 t i)`:
    have hgerm_f₀ : Y.presheaf.germ U x hx f₀ =
        Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i) * Y.presheaf.germ U x hx (h ^ n) := by
      have h1 := congrArg (Y.presheaf.germ (Y.basicOpen h) x hx_h) hf₀_eq
      change Y.presheaf.germ (Y.basicOpen h) x hx_h
          (Y.presheaf.map (homOfLE hh_le_i).op (secOfH0 t i) *
            Y.presheaf.map (homOfLE hh_le_U).op (h ^ n)) =
          Y.presheaf.germ (Y.basicOpen h) x hx_h (Y.presheaf.map (homOfLE hh_le_U).op f₀) at h1
      rw [map_mul, TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hh_le_i) x hx_h,
          TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hh_le_U) x hx_h,
          TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hh_le_U) x hx_h] at h1
      exact h1.symm
    have hh_unit : IsUnit (Y.presheaf.germ U x hx h) :=
      (Y.mem_basicOpen h x hx).mp hx_h
    have hpow_unit : IsUnit (Y.presheaf.germ U x hx (h ^ M) * Y.presheaf.germ U x hx (h ^ n)) := by
      rw [map_pow, map_pow]
      exact (hh_unit.pow M).mul (hh_unit.pow n)
    refine ⟨hpow_unit.unit⁻¹, ?_⟩
    rw [map_mul, hgerm_f₀]
    calc Y.presheaf.germ U x hx (h ^ M) *
          (Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i) * Y.presheaf.germ U x hx (h ^ n)) *
          ↑hpow_unit.unit⁻¹
        = Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i) *
            ((Y.presheaf.germ U x hx (h ^ M) * Y.presheaf.germ U x hx (h ^ n)) * ↑hpow_unit.unit⁻¹) := by
            ring
      _ = Y.presheaf.germ (L.opens i) x hxi (secOfH0 t i) := by
            rw [hpow_unit.mul_val_inv, mul_one]

end VanishingIdeal

/-! ## Section 3: Affine base-change tensor equivalence and descent of rank-one Cartier divisors -/

section LineBundleDescent

open scoped Classical

/-- General affine pullback tensor identification for any ring homomorphism `φ : F₁ →+* F₂`
and any pullback square `hp : IsPullback q Y.hom X.hom (specMap φ)`: on every affine open `U` of
`X.left`, `q ⁻¹ᵁ U` is affine and `F₂ ⊗_{F₁} Γ(X.left, U) ≃+* Γ(Y.left, q ⁻¹ᵁ U)` sending
`1 ⊗ₜ a ↦ q.app U a`. -/
theorem affinePullback_tensorEquiv_general {F₁ F₂ : Type} [CommRing F₁] [CommRing F₂]
    [Algebra F₁ F₂] {X : Over (Spec (CommRingCat.of F₁))} {Y : Over (Spec (CommRingCat.of F₂))}
    {q : Y.left ⟶ X.left} (hp : IsPullback q Y.hom X.hom (specMap (algebraMap F₁ F₂)))
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    let f₁ : F₁ →+* Γ(X.left, U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of F₁)).inv ≫ X.hom.appTop ≫
        X.left.presheaf.map (homOfLE le_top).op).hom
    let _ : Algebra F₁ Γ(X.left, U) := f₁.toAlgebra
    ∃ (_ : IsAffineOpen (q ⁻¹ᵁ U))
      (e : TensorProduct F₁ F₂ Γ(X.left, U) ≃+* Γ(Y.left, q ⁻¹ᵁ U)),
      (∀ (a : Γ(X.left, U)), e ((1 : F₂) ⊗ₜ[F₁] a) = q.app U a) ∧
      (∀ (c : F₂), e (c ⊗ₜ[F₁] (1 : Γ(X.left, U))) =
        Y.left.presheaf.map (homOfLE le_top).op
          (Y.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of F₂)).inv c))) := by
  intro f₁ _
  let U_Y : Y.left.Opens := q ⁻¹ᵁ U
  let q_U : (U_Y : Scheme.{0}) ⟶ (U : Scheme.{0}) :=
    IsOpenImmersion.lift U.ι (U_Y.ι ≫ q) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨q x.1, x.2⟩, rfl⟩)
  have hq_U : q_U ≫ U.ι = U_Y.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hpb_U : IsPullback q_U (U_Y.ι ≫ Y.hom) (U.ι ≫ X.hom) (specMap (algebraMap F₁ F₂)) := by
    have h1 : IsPullback q_U U_Y.ι U.ι q :=
      IsOpenImmersion.isPullback q_U U_Y.ι U.ι q hq_U.symm (by
        ext x
        constructor
        · rintro ⟨z, hz⟩; exact ⟨⟨x, by change q x ∈ U; rw [← hz]; exact z.2⟩, rfl⟩
        · rintro ⟨y, rfl⟩; exact ⟨⟨q y.1, y.2⟩, rfl⟩)
    exact h1.paste_vert hp
  have hU_spec : U.ι ≫ X.hom = hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom f₁) := by
    have hnat := Scheme.toSpecΓ_naturality (U.ι ≫ X.hom)
    have h1 := congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of F₁)).inv) hnat
    simp only [Category.assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id] at h1
    rw [h1, IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
    congr 2
    have h_ι_top : U.ι.appTop = X.left.presheaf.map (homOfLE le_top).op ≫ U.topIso.inv := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Opens.ι_appLE]
      simp only [Scheme.Opens.topIso]
      exact X.left.presheaf.map_comp _ _
    rw [Scheme.Hom.comp_appTop, h_ι_top, ← Category.assoc, ← Category.assoc]
    rfl
  have hpb_spec : IsPullback (U_Y.ι ≫ Y.hom) (q_U ≫ hU.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap F₁ F₂)))
      (Spec.map (CommRingCat.ofHom (algebraMap F₁ Γ(X.left, U)))) :=
    (IsPullback.of_iso hpb_U (Iso.refl _) hU.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp only [Iso.refl_hom, Category.comp_id]; exact hU_spec)
      (by simp)).flip
  let e_sch : (U_Y : Scheme.{0}) ≅ Spec (CommRingCat.of (TensorProduct F₁ F₂ Γ(X.left, U))) :=
    hpb_spec.isoPullback ≪≫ pullbackSpecIso F₁ F₂ Γ(X.left, U)
  have hU_Y : IsAffineOpen U_Y := by
    have : IsAffineHom q := MorphismProperty.of_isPullback hp.flip inferInstance
    exact hU.preimage q
  let e_cat : CommRingCat.of (TensorProduct F₁ F₂ Γ(X.left, U)) ≅ Γ(Y.left, U_Y) :=
    (Scheme.ΓSpecIso _).symm ≪≫ (Scheme.Γ.mapIso e_sch.op) ≪≫ U_Y.topIso
  let e : TensorProduct F₁ F₂ Γ(X.left, U) ≃+* Γ(Y.left, U_Y) :=
    e_cat.commRingCatIsoToRingEquiv
  have h_e_snd : e_sch.inv ≫ (q_U ≫ hU.isoSpec.hom) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := F₁) (A := F₂) (B := Γ(X.left, U))).toRingHom) :=
    calc e_sch.inv ≫ (q_U ≫ hU.isoSpec.hom)
        = (pullbackSpecIso F₁ F₂ Γ(X.left, U)).inv ≫
            (hpb_spec.isoPullback.inv ≫ (q_U ≫ hU.isoSpec.hom)) := Category.assoc _ _ _
      _ = (pullbackSpecIso F₁ F₂ Γ(X.left, U)).inv ≫ pullback.snd _ _ := by
            rw [hpb_spec.isoPullback_inv_snd]
      _ = _ := pullbackSpecIso_inv_snd F₁ F₂ Γ(X.left, U)
  have h_e_fst : e_sch.inv ≫ (U_Y.ι ≫ Y.hom) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := F₁) (A := F₂) (B := Γ(X.left, U)))) :=
    calc e_sch.inv ≫ (U_Y.ι ≫ Y.hom)
        = (pullbackSpecIso F₁ F₂ Γ(X.left, U)).inv ≫
            (hpb_spec.isoPullback.inv ≫ (U_Y.ι ≫ Y.hom)) := Category.assoc _ _ _
      _ = (pullbackSpecIso F₁ F₂ Γ(X.left, U)).inv ≫ pullback.fst _ _ := by
            rw [hpb_spec.isoPullback_inv_fst]
      _ = _ := pullbackSpecIso_inv_fst F₁ F₂ Γ(X.left, U)
  have he_apply (z : TensorProduct F₁ F₂ Γ(X.left, U)) :
      e z = U_Y.topIso.hom (e_sch.hom.appTop ((Scheme.ΓSpecIso _).inv z)) := rfl
  refine ⟨hU_Y, e, fun a ↦ ?_, fun c ↦ ?_⟩
  · have h1 := congrArg (fun g : Spec (CommRingCat.of (TensorProduct F₁ F₂ Γ(X.left, U))) ⟶ Spec Γ(X.left, U) ↦
      U_Y.topIso.hom (e_sch.hom.appTop (g.appTop ((Scheme.ΓSpecIso Γ(X.left, U)).inv a)))) h_e_snd
    have h_rhs : U_Y.topIso.hom (e_sch.hom.appTop
        ((Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := F₁) (A := F₂) (B := Γ(X.left, U))).toRingHom)).appTop
          ((Scheme.ΓSpecIso Γ(X.left, U)).inv a))) = e ((1 : F₂) ⊗ₜ[F₁] a) := by
      rw [he_apply]; congr 2
      have hnat := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := F₁) (A := F₂) (B := Γ(X.left, U))).toRingHom)
      exact (congrArg (fun f ↦ f a) hnat).symm
    rw [h_rhs] at h1; rw [← h1]
    have h_lhs : (e_sch.inv ≫ (q_U ≫ hU.isoSpec.hom)).appTop ≫ e_sch.hom.appTop =
        (q_U ≫ hU.isoSpec.hom).appTop := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop, Category.comp_id]
    have h_app : e_sch.hom.appTop ((e_sch.inv ≫ (q_U ≫ hU.isoSpec.hom)).appTop
        ((Scheme.ΓSpecIso Γ(X.left, U)).inv a)) =
        (q_U ≫ hU.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X.left, U)).inv a) := by
      rw [← ConcreteCategory.comp_apply, h_lhs]
    rw [h_app, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    have h_u : hU.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X.left, U)).inv a) = U.topIso.inv a := by
      rw [IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_appTop,
          ← ConcreteCategory.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [h_u]
    have h_comm : U.topIso.inv ≫ q_U.appTop = q.app U ≫ U_Y.topIso.inv := by
      have hV_pre : ⊤ ≤ (U_Y.ι ≫ q) ⁻¹ᵁ U := fun x _ ↦ x.2
      have ha1 := Scheme.Hom.appLE_comp_appLE q_U U.ι U ⊤ ⊤ (by simp) (by simp)
      have ha2 := Scheme.Hom.appLE_comp_appLE U_Y.ι q U U_Y ⊤ le_rfl (by simp)
      have ha3 : (q_U ≫ U.ι).appLE U ⊤ (hq_U ▸ hV_pre) = (U_Y.ι ≫ q).appLE U ⊤ hV_pre := by congr 1
      rw [← ha1, ← ha2] at ha3
      have hU_eq : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by rw [Scheme.Opens.ι_appLE]; rfl
      have hV_eq : U_Y.ι.appLE U_Y ⊤ (by simp) = U_Y.topIso.inv := by rw [Scheme.Opens.ι_appLE]; rfl
      have hqU_eq : q_U.appLE ⊤ ⊤ (by simp) = q_U.appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
      have hq_eq : q.appLE U U_Y le_rfl = q.app U := by rw [Scheme.Hom.app_eq_appLE]
      rwa [hU_eq, hV_eq, hqU_eq, hq_eq] at ha3
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, h_comm,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have h1 := congrArg (fun g : Spec (CommRingCat.of (TensorProduct F₁ F₂ Γ(X.left, U))) ⟶ Spec (CommRingCat.of F₂) ↦
      U_Y.topIso.hom (e_sch.hom.appTop (g.appTop ((Scheme.ΓSpecIso (CommRingCat.of F₂)).inv c)))) h_e_fst
    have h_rhs : U_Y.topIso.hom (e_sch.hom.appTop
        ((Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := F₁) (A := F₂) (B := Γ(X.left, U))))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of F₂)).inv c))) = e (c ⊗ₜ[F₁] (1 : Γ(X.left, U))) := by
      rw [he_apply]; congr 2
      have hnat := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := F₁) (A := F₂) (B := Γ(X.left, U))))
      exact (congrArg (fun f ↦ f c) hnat).symm
    rw [h_rhs] at h1; rw [← h1]
    have h_lhs : (e_sch.inv ≫ (U_Y.ι ≫ Y.hom)).appTop ≫ e_sch.hom.appTop =
        (U_Y.ι ≫ Y.hom).appTop := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop, Category.comp_id]
    have h_app : e_sch.hom.appTop ((e_sch.inv ≫ (U_Y.ι ≫ Y.hom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of F₂)).inv c)) =
        (U_Y.ι ≫ Y.hom).appTop ((Scheme.ΓSpecIso (CommRingCat.of F₂)).inv c) := by
      rw [← ConcreteCategory.comp_apply, h_lhs]
    rw [h_app, Scheme.Hom.comp_appTop]
    have h_ι_top : U_Y.ι.appTop = Y.left.presheaf.map (homOfLE le_top).op ≫ U_Y.topIso.inv := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Opens.ι_appLE]
      simp only [Scheme.Opens.topIso]
      exact Y.left.presheaf.map_comp _ _
    rw [h_ι_top, ← ConcreteCategory.comp_apply, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rfl

private lemma ideal_map_injective_of_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I J : Ideal R} (h : I.map e.toRingHom = J.map e.toRingHom) : I = J := by
  have h1 := congrArg (Ideal.map e.symm.toRingHom) h
  rw [Ideal.map_map, Ideal.map_map] at h1
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext fun x ↦ e.symm_apply_apply x
  rwa [hid, Ideal.map_id, Ideal.map_id] at h1

/-- **Main Number-Field Descent Theorem for Rank-One Effective Cartier Divisors:**
Let `X` be an abelian variety over a number field `K ⊆ ℂ`, let `X_ℂ` be its complex fibre
(`hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom)`), and let `L` be a line bundle
on `X_ℂ` such that `H⁰(X_ℂ, L)` is one-dimensional over `ℂ` and the `Aut(ℂ / K)`-orbit of
`L.picClass` is countable.

Then there exist a finite extension `K' / K` in `ℂ` (`[NumberField K']`, `hKK' : K ≤ K'`), a
line bundle `N` on `X_{K'} := (Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X`,
and the base-change morphism `p' : X_ℂ.left ⟶ X_{K'}.left` (`p' ≫ counit = p.left`) such that
**`(N.pull p').picClass = L.picClass`**! -/
theorem exists_lineBundle_and_section_descent_of_dim_one_countable_orbit
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X]
    {X_ℂ : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme X_ℂ]
    (p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X)
    (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    [X_ℂ.left.Over (Spec (CommRingCat.of ℂ))]
    (h_over : (X_ℂ.left ↘ Spec (CommRingCat.of ℂ)) = X_ℂ.hom)
    {I : Type} [Finite I] (L : LineBundle X_ℂ.left I)
    (t : L.H0 ℂ) (ht_ne : t ≠ 0)
    (hdim1 : ∀ s : L.H0 ℂ, ∃ c : ℂ, s = c • t)
    (h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L.pull (baseChangeAut hp σ).hom).picClass).Countable) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K')
      (J : Type)
      (N : LineBundle ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left J)
      (p' : X_ℂ.left ⟶ ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left)
      (S : J → PointFn ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left)
      (w : (J × I) → PointFn X_ℂ.left),
      p' ≫ ((Over.mapPullbackAdj (specMap (IntermediateField.inclusion hKK').toRingHom)).counit.app X).left = p.left ∧
      p' ≫ ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).hom =
        X_ℂ.hom ≫ specMap K'.val.toRingHom ∧
      N.IsSection S ∧
      ((N.pull p').mul L.inv).IsFrame w ∧
      (∀ j i A (pt : Spec A ⟶ X_ℂ.left),
        LandsIn pt (p' ⁻¹ᵁ N.opens j) → LandsIn pt (L.opens i) →
        S j A (pt ≫ p') = w (j, i) A pt * t.val i A pt) := by
  -- Step 1: finite affine open cover `U : Fin m → X.left.Opens` of the proper scheme `X.left`:
  have hcomp_X : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨m, U, hU_aff, hU_cov⟩ : ∃ (m : ℕ) (U : Fin m → X.left.Opens),
      (∀ r, IsAffineOpen (U r)) ∧ ⨆ r, U r = ⊤ := by
    choose V hV_aff hxV _ using fun x : X.left ↦
      exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    obtain ⟨S, hS⟩ := hcomp_X.isCompact_univ.elim_finite_subcover (fun x : X.left ↦ (V x : Set X.left))
      (fun x ↦ (V x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩)
    let eS := S.equivFin
    refine ⟨S.card, fun r ↦ V (eS.symm r).1, fun r ↦ hV_aff _, eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨eS ⟨y, hyS⟩, by simpa using hxy⟩
  -- Step 2: for each `r : Fin m`, descend `vanishingIdeal (p.left ⁻¹ᵁ U r) t` to a number field `K_r ≥ K`:
  have hex_desc (r : Fin m) :
      let fK : K →+* Γ(X.left, U r) :=
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appTop ≫
          X.left.presheaf.map (homOfLE le_top).op).hom
      let _ : Algebra K Γ(X.left, U r) := fK.toAlgebra
      ∃ (K_r : IntermediateField ℚ ℂ) (_ : NumberField K_r) (hKr : K ≤ K_r)
        (_ : Algebra K K_r) (_ : IsScalarTower K K_r ℂ)
        (J_r : Ideal (TensorProduct K K_r Γ(X.left, U r)))
        (hU_ℂ : IsAffineOpen (p.left ⁻¹ᵁ U r))
        (e_r : TensorProduct K ℂ Γ(X.left, U r) ≃+* Γ(X_ℂ.left, p.left ⁻¹ᵁ U r)),
        (∀ x : K, algebraMap K K_r x = IntermediateField.inclusion hKr x) ∧
        (∀ a : Γ(X.left, U r), e_r ((1 : ℂ) ⊗ₜ[K] a) = p.left.app (U r) a) ∧
        (∀ c : ℂ, e_r (c ⊗ₜ[K] (1 : Γ(X.left, U r))) =
          X_ℂ.left.presheaf.map (homOfLE le_top).op
            (X_ℂ.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))) ∧
        (J_r.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K_r ℂ)
          (AlgHom.id K Γ(X.left, U r))).toRingHom).map e_r.toRingHom =
          vanishingIdeal (p.left ⁻¹ᵁ U r : X_ℂ.left.Opens) t := by
    intro fK _
    obtain ⟨hU_ℂ, e_r, he_right, he_left, he_aut⟩ := affinePullback_tensorEquiv hp (hU_aff r)
    -- `Γ(X.left, U r)` is finite type over `K` since `X.hom` is `LocallyOfFiniteType`:
    have hft_U : Algebra.FiniteType K Γ(X.left, U r) := by
      have h1 : RingHom.FiniteType (Scheme.Hom.appLE X.hom ⊤ (U r) le_top).hom := by
        have htop_aff : IsAffineOpen (⊤ : (Spec (CommRingCat.of K)).Opens) := isAffineOpen_top _
        exact LocallyOfFiniteType.finiteType_appLE X.hom htop_aff (hU_aff r) le_top
      have heq_fK : fK = (Scheme.Hom.appLE X.hom ⊤ (U r) le_top).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
        ext a; rfl
      have h2 : RingHom.FiniteType (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom :=
        RingHom.FiniteType.of_surjective _
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2
      have h3 : RingHom.FiniteType fK := heq_fK ▸ h1.comp h2
      exact RingHom.finiteType_algebraMap.mp h3
    let U_ℂ : X_ℂ.left.Opens := p.left ⁻¹ᵁ U r
    let I_r : Ideal (TensorProduct K ℂ Γ(X.left, U r)) :=
      (vanishingIdeal U_ℂ t).comap e_r.toRingHom
    have hI_map : I_r.map e_r.toRingHom = vanishingIdeal U_ℂ t :=
      Ideal.map_comap_of_surjective _ e_r.surjective _
    have h_orb_r : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
        I_r.map (Algebra.TensorProduct.congr σ (AlgEquiv.refl : Γ(X.left, U r) ≃ₐ[K] Γ(X.left, U r))).toRingHom).Countable := by
      have hcnt := countable_orbit_vanishingIdeal hp h_over t ht_ne hdim1 h_orb (U r)
      have h_eq_orb : ∀ σ : ℂ ≃ₐ[K] ℂ,
          I_r.map (Algebra.TensorProduct.congr σ (AlgEquiv.refl : Γ(X.left, U r) ≃ₐ[K] Γ(X.left, U r))).toRingHom =
          ((vanishingIdeal U_ℂ t).map ((baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ (by
            rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p])).hom).comap e_r.toRingHom := by
        intro σ
        let act_σ := Algebra.TensorProduct.congr σ (AlgEquiv.refl : Γ(X.left, U r) ≃ₐ[K] Γ(X.left, U r))
        let hpre : U_ℂ ≤ (baseChangeAut hp σ).hom ⁻¹ᵁ U_ℂ := by
          rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p]
        have hcomm : ((baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ hpre).hom.comp e_r.toRingHom =
            e_r.toRingHom.comp act_σ.toRingHom := RingHom.ext fun x ↦ he_aut σ x
        apply ideal_map_injective_of_equiv e_r
        rw [Ideal.map_map, ← hcomm, ← Ideal.map_map, hI_map,
            Ideal.map_comap_of_surjective e_r.toRingHom e_r.surjective]
      have hsub : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
          I_r.map (Algebra.TensorProduct.congr σ (AlgEquiv.refl : Γ(X.left, U r) ≃ₐ[K] Γ(X.left, U r))).toRingHom) =
          (fun J : Ideal Γ(X_ℂ.left, U_ℂ) ↦ J.comap e_r.toRingHom) ''
            Set.range (fun σ : ℂ ≃ₐ[K] ℂ ↦
              (vanishingIdeal U_ℂ t).map ((baseChangeAut hp σ).hom.appLE U_ℂ U_ℂ (by
                rw [← Scheme.Hom.comp_preimage, baseChangeAut_hom_comp_p])).hom) := by
        ext J
        simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
        exact exists_congr fun σ ↦ by rw [h_eq_orb σ]
      rw [hsub]
      exact hcnt.image _
    obtain ⟨K_r, hKr_nf, hKr_le, hAlg, hTower, J_r, hAlg_eq, hJ_eq⟩ :=
      exists_numberField_ideal_descent K Γ(X.left, U r) I_r h_orb_r
    refine ⟨K_r, hKr_nf, hKr_le, hAlg, hTower, J_r, hU_ℂ, e_r, hAlg_eq, he_right, he_left, ?_⟩
    rw [hJ_eq, hI_map]
  choose K_r hKr_nf hKr_le hAlg_r hTower_r J_r hU_ℂ e_r hAlg_r_eq he_r_right he_r_left hJ_r_eq using hex_desc
  -- Step 3: take ONE common finite compositum `K' = K ⊔ ⨆ r, K_r`:
  let K' : IntermediateField ℚ ℂ := K ⊔ Finset.univ.sup K_r
  have hfin_sup : FiniteDimensional ℚ ↥(Finset.univ.sup K_r) := by
    have hstep : ∀ s : Finset (Fin m), FiniteDimensional ℚ ↥(s.sup K_r) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          rw [Finset.sup_empty]
          change FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℂ)
          infer_instance
      | insert a s _ ih =>
          rw [Finset.sup_insert]
          exact IntermediateField.finiteDimensional_sup (K_r a) (s.sup K_r)
    exact hstep Finset.univ
  have hfin_K' : FiniteDimensional ℚ K' :=
    IntermediateField.finiteDimensional_sup K (Finset.univ.sup K_r)
  let _ : NumberField K' := { to_finiteDimensional := hfin_K' }
  have hKK' : K ≤ K' := le_sup_left
  have hKr_K' (r : Fin m) : K_r r ≤ K' := le_trans (Finset.le_sup (Finset.mem_univ r)) le_sup_right
  -- Base change `X` to `X'` over `Spec K'`, with pullback square `hp'` from `X_ℂ`:
  let bKK' : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K) :=
    specMap (IntermediateField.inclusion hKK').toRingHom
  let X' : Over (Spec (CommRingCat.of K')) := (Over.pullback bKK').obj X
  let _ : IsAbelianScheme X' := isAbelianScheme_pullback bKK' X
  have hInt_X' : AlgebraicGeometry.IsIntegral X'.left := IsAbelianScheme.isIntegral_over_field X'
  have hInt_Xℂ : AlgebraicGeometry.IsIntegral X_ℂ.left := IsAbelianScheme.isIntegral_over_field X_ℂ
  have hNoeth_X' : IsLocallyNoetherian X'.left := LocallyOfFiniteType.isLocallyNoetherian X'.hom
  have hNoeth_Xℂ : IsLocallyNoetherian X_ℂ.left := LocallyOfFiniteType.isLocallyNoetherian X_ℂ.hom
  let π : X'.left ⟶ X.left := ((Over.mapPullbackAdj bKK').counit.app X).left
  have hpb_π : IsPullback π X'.hom X.hom bKK' := IsPullback.of_hasPullback X.hom bKK'
  let p' : X_ℂ.left ⟶ X'.left := hpb_π.lift p.left (X_ℂ.hom ≫ specMap K'.val.toRingHom) (by
    rw [Category.assoc, ← Spec.map_comp]
    exact hp.w)
  have hp'_π : p' ≫ π = p.left := hpb_π.lift_fst _ _ _
  have hp'_hom : p' ≫ X'.hom = X_ℂ.hom ≫ specMap K'.val.toRingHom := hpb_π.lift_snd _ _ _
  have hp' : IsPullback p' X_ℂ.hom X'.hom (specMap K'.val.toRingHom) := by
    have hcomp : specMap K'.val.toRingHom ≫ bKK' = specMap K.val.toRingHom := (Spec.map_comp _ _).symm
    have hpb_comp : IsPullback (p' ≫ π) X_ℂ.hom X.hom (specMap K'.val.toRingHom ≫ bKK') := by
      rw [hp'_π, hcomp]; exact hp
    exact IsPullback.of_right hpb_comp hp'_hom hpb_π
  -- Check `p'` is surjective and maps `genericPoint X_ℂ.left` to `genericPoint X'.left`:
  have hsurj_spec : Surjective (specMap K'.val.toRingHom) := by
    refine ⟨fun x ↦ ⟨IsLocalRing.closedPoint ℂ, ?_⟩⟩
    apply PrimeSpectrum.ext
    have _ : x.asIdeal.IsPrime := x.isPrime
    have _ : (IsLocalRing.closedPoint ℂ).asIdeal.IsPrime := (IsLocalRing.closedPoint ℂ).isPrime
    have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    have hy : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    change Ideal.comap K'.val.toRingHom (IsLocalRing.closedPoint ℂ).asIdeal = x.asIdeal
    rw [hx, hy, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp K'.val.injective
  have hsurj_p' : Surjective p' := MorphismProperty.of_isPullback hp'.flip hsurj_spec
  have hflat_p' : Flat p' := by
    have hf : Flat (specMap K'.val.toRingHom) := by
      rw [Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.mpr inferInstance
    exact MorphismProperty.of_isPullback hp'.flip hf
  have hη' : p' (genericPoint X_ℂ.left) ⤳ genericPoint X'.left := by
    obtain ⟨y, -, hy⟩ := (Flat.generalizingMap p') (genericPoint_specializes (p' (genericPoint X_ℂ.left)))
    rw [← hy]
    exact (genericPoint_specializes y).map p'.continuous
  -- Step 4: on each affine open `U' r = π ⁻¹ᵁ U r` of `X'`, construct `J'_r : Ideal Γ(X'.left, U' r)`
  -- whose extension along `p'.app (U' r)` is `vanishingIdeal (p' ⁻¹ᵁ U' r) t`!
  let U' (r : Fin m) : X'.left.Opens := π ⁻¹ᵁ U r
  have hex_J' (r : Fin m) : ∃ (hU'_aff : IsAffineOpen (U' r)) (J'_r : Ideal Γ(X'.left, U' r)),
      J'_r.map (p'.app (U' r)).hom = vanishingIdeal (p' ⁻¹ᵁ U' r) t := by
    let fK : K →+* Γ(X.left, U r) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ X.hom.appTop ≫
        X.left.presheaf.map (homOfLE le_top).op).hom
    let _ : Algebra K Γ(X.left, U r) := fK.toAlgebra
    let _ : Algebra K K' := (IntermediateField.inclusion hKK').toRingHom.toAlgebra
    obtain ⟨hU'_aff, e'_r, he'_right, he'_left⟩ :=
      affinePullback_tensorEquiv_general (F₁ := K) (F₂ := K') hpb_π (hU_aff r)
    -- Map `J_r` from `K_r ⊗_K Γ(X.left, U r)` to `K' ⊗_K Γ(X.left, U r)` to `Γ(X'.left, U' r)`:
    let _ : Algebra K (K_r r) := hAlg_r r
    let _ : IsScalarTower K (K_r r) ℂ := hTower_r r
    let incl_Kr_K' : K_r r →ₐ[K] K' :=
      { toRingHom := (IntermediateField.inclusion (hKr_K' r)).toRingHom
        commutes' := fun x ↦ by
          change IntermediateField.inclusion (hKr_K' r) (algebraMap K (K_r r) x) =
            IntermediateField.inclusion hKK' x
          rw [hAlg_r_eq r x]
          rfl }
    let map_Kr : TensorProduct K (K_r r) Γ(X.left, U r) →ₐ[K] TensorProduct K K' Γ(X.left, U r) :=
      Algebra.TensorProduct.map incl_Kr_K' (AlgHom.id K Γ(X.left, U r))
    let J'_r : Ideal Γ(X'.left, U' r) := ((J_r r).map map_Kr.toRingHom).map e'_r.toRingHom
    refine ⟨hU'_aff, J'_r, ?_⟩
    have hpre_eq : (p' ⁻¹ᵁ U' r : X_ℂ.left.Opens) = (p.left ⁻¹ᵁ U r : X_ℂ.left.Opens) := by
      change p' ⁻¹ᵁ (π ⁻¹ᵁ U r) = p.left ⁻¹ᵁ U r
      rw [← Scheme.Hom.comp_preimage, hp'_π]
    let e_cast : Γ(X_ℂ.left, p' ⁻¹ᵁ U' r) ≃+* Γ(X_ℂ.left, p.left ⁻¹ᵁ U r) :=
      (X_ℂ.left.presheaf.mapIso (eqToIso hpre_eq.symm).op).commRingCatIsoToRingEquiv
    have hcomp_eq : (e_cast.toRingHom.comp (p'.app (U' r)).hom).comp
          (e'_r.toRingHom.comp map_Kr.toRingHom) =
        (e_r r).toRingHom.comp
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K (K_r r) ℂ)
            (AlgHom.id K Γ(X.left, U r))).toRingHom := by
      apply RingHom.ext
      intro z
      refine TensorProduct.inductionOn z (fun c a ↦ ?_) (fun u v hu hv ↦ ?_)
      · have hsplit : c ⊗ₜ[K] a = (c ⊗ₜ[K] (1 : Γ(X.left, U r))) * ((1 : K_r r) ⊗ₜ[K] a) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hsplit, map_mul, map_mul]
        congr 1
        · change e_cast (p'.app (U' r) (e'_r (incl_Kr_K' c ⊗ₜ[K] (1 : Γ(X.left, U r))))) =
            e_r r ((c : ℂ) ⊗ₜ[K] (1 : Γ(X.left, U r)))
          rw [he'_left, he_r_left r (c : ℂ)]
          have h1 : p'.app (U' r) (X'.left.presheaf.map (homOfLE le_top).op
              (X'.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K')).inv (incl_Kr_K' c)))) =
              X_ℂ.left.presheaf.map (homOfLE le_top).op
                (X_ℂ.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (c : ℂ))) := by
            have h_res : X'.left.presheaf.map (homOfLE le_top).op ≫ p'.app (U' r) =
                p'.appTop ≫ X_ℂ.left.presheaf.map (homOfLE le_top).op := by
              rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
                  Scheme.Hom.map_appLE]
              exact (p'.appLE_map _ _).symm
            change (X'.left.presheaf.map (homOfLE le_top).op ≫ p'.app (U' r)) _ = _
            rw [h_res, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply X'.hom.appTop,
                ← Scheme.Hom.comp_appTop, hp'_hom, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
            congr 2
            have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom K'.val.toRingHom)
            exact (congrArg (fun f ↦ f (incl_Kr_K' c)) hnat).symm
          rw [h1]
          change (X_ℂ.left.presheaf.map (homOfLE le_top).op ≫
              X_ℂ.left.presheaf.map (eqToHom hpre_eq.symm).op) _ = _
          rw [← Functor.map_comp]; rfl
        · change e_cast (p'.app (U' r) (e'_r ((1 : K') ⊗ₜ[K] a))) = e_r r ((1 : ℂ) ⊗ₜ[K] a)
          rw [he'_right, he_r_right r]
          have hc1 : π.app (U r) ≫ p'.app (U' r) = (p' ≫ π).appLE (U r) (p' ⁻¹ᵁ U' r) le_rfl := by
            rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
          have hcast_le : X_ℂ.left.presheaf.map (eqToHom hpre_eq.symm).op =
              X_ℂ.left.presheaf.map (homOfLE hpre_eq.symm.le).op := rfl
          change (π.app (U r) ≫ p'.app (U' r) ≫ X_ℂ.left.presheaf.map (eqToHom hpre_eq.symm).op) a =
            p.left.app (U r) a
          rw [← Category.assoc, hc1, hcast_le]
          have hcomp2 : (p' ≫ π).appLE (U r) (p' ⁻¹ᵁ U' r) le_rfl ≫
              X_ℂ.left.presheaf.map (homOfLE hpre_eq.symm.le).op =
              (p' ≫ π).appLE (U r) (p.left ⁻¹ᵁ U r) (by rw [hp'_π]) :=
            (p' ≫ π).appLE_map _ _
          rw [hcomp2]
          have h2 : (p' ≫ π).appLE (U r) (p.left ⁻¹ᵁ U r) (by rw [hp'_π]) = p.left.app (U r) := by
            rw [Scheme.Hom.app_eq_appLE]
            congr 1
          exact congrArg (fun f ↦ f a) h2
      · rw [map_add, map_add, hu, hv]
    apply ideal_map_injective_of_equiv e_cast
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_map, RingHom.comp_assoc, hcomp_eq,
        ← Ideal.map_map, hJ_r_eq r]
    -- Show `vanishingIdeal (p.left ⁻¹ᵁ U r) t = (vanishingIdeal (p' ⁻¹ᵁ U' r) t).map e_cast`:
    have hmap_van (f : Γ(X_ℂ.left, p.left ⁻¹ᵁ U r)) :
        f ∈ (vanishingIdeal (p' ⁻¹ᵁ U' r) t).map e_cast.toRingHom ↔
          e_cast.symm f ∈ vanishingIdeal (p' ⁻¹ᵁ U' r) t := by
      constructor
      · intro hf
        have h1 := Ideal.mem_map_of_mem e_cast.symm.toRingHom hf
        rw [Ideal.map_map] at h1
        have hid : e_cast.symm.toRingHom.comp e_cast.toRingHom = RingHom.id _ :=
          RingHom.ext fun x ↦ e_cast.symm_apply_apply x
        rwa [hid, Ideal.map_id] at h1
      · intro hf
        simpa [e_cast.apply_symm_apply] using Ideal.mem_map_of_mem e_cast.toRingHom hf
    ext f
    rw [hmap_van, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    constructor
    · intro hf x hx i hxi
      have hx' : x ∈ (p.left ⁻¹ᵁ U r : X_ℂ.left.Opens) := hpre_eq ▸ hx
      have hgerm : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) x hx (e_cast.symm f) =
          X_ℂ.left.presheaf.germ (p.left ⁻¹ᵁ U r) x hx' f := by
        change X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) x hx
            (X_ℂ.left.presheaf.map (homOfLE hpre_eq.le).op f) = _
        exact TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf (homOfLE hpre_eq.le) x hx f
      rw [hgerm]
      exact hf x hx' i hxi
    · intro hf x hx i hxi
      have hx' : x ∈ (p' ⁻¹ᵁ U' r : X_ℂ.left.Opens) := hpre_eq.symm ▸ hx
      have hgerm : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) x hx' (e_cast.symm f) =
          X_ℂ.left.presheaf.germ (p.left ⁻¹ᵁ U r) x hx f := by
        change X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) x hx'
            (X_ℂ.left.presheaf.map (homOfLE hpre_eq.le).op f) = _
        exact TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf (homOfLE hpre_eq.le) x hx' f
      rw [← hgerm]
      exact hf x hx' i hxi
  choose hU'_aff J'_r hJ'_r using hex_J'
  -- Helper: `secOfH0 t i` is nonzero on every nonempty `L.opens i`:
  have hsec_germ_ne_zero (i : I) {y : X_ℂ.left} (hy : y ∈ L.opens i) :
      X_ℂ.left.presheaf.germ (L.opens i) y hy (secOfH0 t i) ≠ 0 := by
    intro h0
    apply ht_ne
    apply Subtype.ext
    funext j A a
    by_cases ha : LandsIn a (L.opens j)
    · rw [← ofSection_secOfH0 t j A a ha]
      have hsec_j0 : secOfH0 t j = 0 := by
        have hsec_i0 : secOfH0 t i = 0 :=
          germ_injective_of_isIntegral X_ℂ.left (U := L.opens i) y hy (h0.trans (map_zero _).symm)
        refine TopCat.Presheaf.section_ext X_ℂ.left.sheaf (L.opens j) _ 0 fun z hz ↦ ?_
        have hη_i : genericPoint X_ℂ.left ∈ L.opens i := genericPoint_mem hy
        have hη_j : genericPoint X_ℂ.left ∈ L.opens j := genericPoint_mem hz
        obtain ⟨u_η, hu_η⟩ := associated_germ_secOfH0 t hη_i hη_j
        rw [hsec_i0, map_zero, zero_mul] at hu_η
        have hj0 : secOfH0 t j = 0 :=
          germ_injective_of_isIntegral X_ℂ.left (U := L.opens j) (genericPoint X_ℂ.left) hη_j
            (hu_η.symm.trans (map_zero _).symm)
        rw [hj0, map_zero]
      rw [hsec_j0]; simp [ofSection]
    · exact t.property.2 j A a ha
  -- Step 5: for every `x : X'.left`, choose an open `W x` containing `x` and a nonzero local
  -- equation `g_x` generating `J'_r` on `W x`, whose pullback generates `vanishingIdeal` at every `w ∈ p' ⁻¹ᵁ W x`:
  have hex_local (x : X'.left) :
      ∃ (r : Fin m) (W : X'.left.Opens) (hW_le : W ≤ U' r) (_ : x ∈ W)
        (g : Γ(X'.left, U' r)) (_ : g ∈ J'_r r),
        (∀ (w : X_ℂ.left) (hw : w ∈ p' ⁻¹ᵁ W) (i : I) (hwi : w ∈ L.opens i),
          Ideal.span {X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) w (hW_le hw) (p'.app (U' r) g)} =
            Ideal.span {X_ℂ.left.presheaf.germ (L.opens i) w hwi (secOfH0 t i)}) := by
    have hx_cov : π x ∈ ⨆ r : Fin m, U r := hU_cov ▸ trivial
    obtain ⟨r, hxr⟩ := Opens.mem_iSup.mp hx_cov
    have hxr' : x ∈ U' r := hxr
    -- Set up `Algebra K' Γ(X'.left, U' r)` and `eℂ : ℂ ⊗_{K'} Γ(X'.left, U' r) ≃+* Γ(X_ℂ.left, p' ⁻¹ᵁ U' r)`:
    let fK' : K' →+* Γ(X'.left, U' r) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K')).inv ≫ X'.hom.appTop ≫
        X'.left.presheaf.map (homOfLE le_top).op).hom
    let _ : Algebra K' Γ(X'.left, U' r) := fK'.toAlgebra
    obtain ⟨hU'ℂ_aff, eℂ, heℂ_right, -⟩ :=
      affinePullback_tensorEquiv_general (F₁ := K') (F₂ := ℂ) hp' (hU'_aff r)
    have hNoeth_R : IsNoetherianRing Γ(X'.left, U' r) :=
      IsLocallyNoetherian.component_noetherian ⟨U' r, hU'_aff r⟩
    -- Verify local principality of `J'_r.map includeRight` at every prime `𝔔` of `ℂ ⊗_{K'} Γ(X'.left, U' r)`:
    have hloc_tensor : ∀ (𝔔 : Ideal (TensorProduct K' ℂ Γ(X'.left, U' r))) [𝔔.IsPrime],
        (Ideal.map (algebraMap (TensorProduct K' ℂ Γ(X'.left, U' r)) (Localization.AtPrime 𝔔))
          ((J'_r r).map (Algebra.TensorProduct.includeRight (R := K') (A := ℂ)
            (B := Γ(X'.left, U' r))).toRingHom)).IsPrincipal := by
      intro 𝔔 _
      let 𝔔' : Ideal Γ(X_ℂ.left, p' ⁻¹ᵁ U' r) := 𝔔.map eℂ.toRingHom
      have h𝔔'_prime : 𝔔'.IsPrime := Ideal.map_isPrime_of_equiv eℂ
      let y_spec : Spec Γ(X_ℂ.left, p' ⁻¹ᵁ U' r) := ⟨𝔔', h𝔔'_prime⟩
      let y : (p' ⁻¹ᵁ U' r : Scheme.{0}) := hU'ℂ_aff.isoSpec.inv y_spec
      have hy_prime : (hU'ℂ_aff.primeIdealOf y).asIdeal = 𝔔' := by
        have h1 : hU'ℂ_aff.isoSpec.hom y = y_spec := by
          change (hU'ℂ_aff.isoSpec.inv ≫ hU'ℂ_aff.isoSpec.hom) y_spec = y_spec
          rw [Iso.inv_hom_id]; rfl
        exact congrArg PrimeSpectrum.asIdeal h1
      obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp (L.cover ▸ trivial : y.1 ∈ ⨆ i, L.opens i)
      obtain ⟨f', hf'_mem, hf'_ass⟩ :=
        exists_mem_vanishingIdeal_associated_germ t ht_ne hU'ℂ_aff y.2 hyi
      let _ : Algebra Γ(X_ℂ.left, p' ⁻¹ᵁ U' r) (X_ℂ.left.presheaf.stalk y.1) :=
        X_ℂ.left.presheaf.algebra_section_stalk y
      have hloc_stalk : IsLocalization 𝔔'.primeCompl (X_ℂ.left.presheaf.stalk y.1) := by
        have h1 : IsLocalization (hU'ℂ_aff.primeIdealOf y).asIdeal.primeCompl (X_ℂ.left.presheaf.stalk y.1) :=
          hU'ℂ_aff.isLocalization_stalk y
        have hsub : (hU'ℂ_aff.primeIdealOf y).asIdeal.primeCompl = 𝔔'.primeCompl := by
          ext a; simp only [Ideal.mem_primeCompl_iff, hy_prime]
        rwa [hsub] at h1
      have hspan_stalk : (vanishingIdeal (p' ⁻¹ᵁ U' r) t).map
          (X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) y.1 y.2).hom =
          Ideal.span {X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) y.1 y.2 f'} := by
        refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_) ?_
        · change X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) y.1 y.2 g ∈
            Ideal.span {X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) y.1 y.2 f'}
          rw [span_singleton_eq_of_associated hf'_ass]
          exact mem_vanishingIdeal_iff.mp hg y.1 y.2 i hyi
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          exact Ideal.mem_map_of_mem _ hf'_mem
      have hS_loc : 𝔔.primeCompl.map eℂ.toMonoidHom = 𝔔'.primeCompl := by
        ext z
        simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, 𝔔']
        constructor
        · rintro ⟨a, ha, rfl⟩ hmem
          exact ha (by
            have h := Ideal.mem_map_of_mem eℂ.symm.toRingHom hmem
            rw [Ideal.map_map] at h
            have hid : eℂ.symm.toRingHom.comp eℂ.toRingHom = RingHom.id _ :=
              RingHom.ext fun b ↦ eℂ.symm_apply_apply b
            rw [hid, Ideal.map_id] at h
            simpa using h)
        · intro hnot
          refine ⟨eℂ.symm z, fun hm ↦ hnot ?_, eℂ.apply_symm_apply z⟩
          simpa [eℂ.apply_symm_apply] using Ideal.mem_map_of_mem eℂ.toRingHom hm
      let e_loc : Localization.AtPrime 𝔔 ≃+* X_ℂ.left.presheaf.stalk y.1 :=
        IsLocalization.ringEquivOfRingEquiv (M := 𝔔.primeCompl) (T := 𝔔'.primeCompl)
          (Localization.AtPrime 𝔔) (X_ℂ.left.presheaf.stalk y.1) eℂ hS_loc
      have hcomm_loc : e_loc.toRingHom.comp (algebraMap _ (Localization.AtPrime 𝔔)) =
          (X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) y.1 y.2).hom.comp eℂ.toRingHom :=
        RingHom.ext fun z ↦ IsLocalization.ringEquivOfRingEquiv_eq hS_loc z
      have hcomm_J : ((J'_r r).map (Algebra.TensorProduct.includeRight (R := K') (A := ℂ)
            (B := Γ(X'.left, U' r))).toRingHom).map eℂ.toRingHom =
          vanishingIdeal (p' ⁻¹ᵁ U' r) t := by
        rw [Ideal.map_map]
        have heq_p' : eℂ.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := K') (A := ℂ) (B := Γ(X'.left, U' r))).toRingHom =
            (p'.app (U' r)).hom := RingHom.ext fun a ↦ heℂ_right a
        rw [heq_p', hJ'_r r]
      refine ⟨⟨e_loc.symm (X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) y.1 y.2 f'), ?_⟩⟩
      apply ideal_map_injective_of_equiv e_loc
      rw [Ideal.map_map, hcomm_loc, ← Ideal.map_map, hcomm_J, hspan_stalk,
          Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    -- Apply `exists_principal_away_of_tensor_locally_principal` at `𝔭_x`!
    let 𝔭_x := (hU'_aff r).primeIdealOf ⟨x, hxr'⟩
    have h𝔭_prime : 𝔭_x.asIdeal.IsPrime := 𝔭_x.isPrime
    obtain ⟨h_x, hh_not, g_x, hg_mem, hJ_away⟩ :=
      exists_principal_away_of_tensor_locally_principal (K := K') (L := ℂ) (J'_r r) hloc_tensor 𝔭_x.asIdeal
    have hx_W : x ∈ X'.left.basicOpen h_x := by
      have hmem := (hU'_aff r).mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxr'⟩ h_x
      exact hmem.mpr hh_not
    have hW_le : X'.left.basicOpen h_x ≤ U' r := X'.left.basicOpen_le h_x
    refine ⟨r, X'.left.basicOpen h_x, hW_le, hx_W, g_x, hg_mem, fun w hw i hwi ↦ ?_⟩
    -- At `w ∈ p' ⁻¹ᵁ X'.left.basicOpen h_x`, `p'.app (U' r) h_x` is a unit in `stalk w`, so
    -- `germ_w (p'.app (U' r) g_x)` generates `(vanishingIdeal (p' ⁻¹ᵁ U' r) t)_w = (germ_w (secOfH0 t i))`!
    obtain ⟨f', hf'_mem, hf'_ass⟩ :=
      exists_mem_vanishingIdeal_associated_germ t ht_ne hU'ℂ_aff (hW_le hw) hwi
    rw [← span_singleton_eq_of_associated hf'_ass]
    refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [span_singleton_eq_of_associated hf'_ass]
      have hg_van : p'.app (U' r) g_x ∈ vanishingIdeal (p' ⁻¹ᵁ U' r) t := by
        rw [← hJ'_r r]; exact Ideal.mem_map_of_mem _ hg_mem
      exact mem_vanishingIdeal_iff.mp hg_van w (hW_le hw) i hwi
    · -- Since `f' ∈ (J'_r r).map (p'.app (U' r))` and `J'_r r` is generated by `g_x` in `Localization.Away h_x`,
      -- and `germ_w (p'.app (U' r) h_x)` is a unit in `stalk w`, `germ_w f' ∈ Ideal.span {germ_w (p'.app g_x)}`!
      have hunit_h : IsUnit (X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) w (hW_le hw) (p'.app (U' r) h_x)) := by
        have h1 : IsUnit (X'.left.presheaf.germ (U' r) (p' w) (hW_le hw) h_x) :=
          (X'.left.mem_basicOpen h_x (p' w) (hW_le hw)).mp hw
        have h2 := h1.map (p'.stalkMap w).hom
        rwa [Scheme.Hom.germ_stalkMap_apply p' (U' r) w (hW_le hw) h_x] at h2
      -- Lift `X_ℂ.left.presheaf.germ ... ∘ p'.app (U' r)` through `Localization.Away h_x`:
      let ψ_w : Γ(X'.left, U' r) →+* X_ℂ.left.presheaf.stalk w :=
        (X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) w (hW_le hw)).hom.comp (p'.app (U' r)).hom
      let ψ_loc : Localization.Away h_x →+* X_ℂ.left.presheaf.stalk w :=
        IsLocalization.Away.lift (x := h_x) (g := ψ_w) hunit_h
      have hψ_comp : ψ_loc.comp (algebraMap Γ(X'.left, U' r) (Localization.Away h_x)) = ψ_w := by
        ext a; exact IsLocalization.Away.lift_eq (x := h_x) (g := ψ_w) hunit_h a
      have hf'_in : f' ∈ (J'_r r).map (p'.app (U' r)).hom := (hJ'_r r).symm ▸ hf'_mem
      have hf'_germ : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' r) w (hW_le hw) f' ∈
          (J'_r r).map ψ_w := by
        rw [← Ideal.map_map]
        exact Ideal.mem_map_of_mem _ hf'_in
      rw [← hψ_comp, ← Ideal.map_map, hJ_away, Ideal.map_span, Set.image_singleton,
          ← RingHom.comp_apply, hψ_comp] at hf'_germ
      exact hf'_germ
  choose r_x W hW_le hx_W g_x hg_x hstalk_x using hex_local
  -- Step 6: construct rational functions `f_x : X'.left.functionFieldˣ` and prove `f_x / f_y ∈ localUnits z`!
  have hg_ne (x : X'.left) :
      X'.left.presheaf.germ (U' (r_x x)) (genericPoint X'.left) (genericPoint_mem (hW_le x (hx_W x))) (g_x x) ≠ 0 := by
    intro h0
    have hg0 : g_x x = 0 :=
      germ_injective_of_isIntegral X'.left (U := U' (r_x x)) (genericPoint X'.left)
        (genericPoint_mem (hW_le x (hx_W x))) (h0.trans (map_zero _).symm)
    obtain ⟨w, hw_eq⟩ := hsurj_p'.surj x
    have hw_W : w ∈ p' ⁻¹ᵁ W x := by change p' w ∈ W x; rw [hw_eq]; exact hx_W x
    obtain ⟨i, hwi⟩ := Opens.mem_iSup.mp (L.cover ▸ trivial : w ∈ ⨆ i, L.opens i)
    have hsp := hstalk_x x w hw_W i hwi
    rw [hg0, map_zero, map_zero, Ideal.span_singleton_eq_bot.mpr rfl] at hsp
    have hti0 : X_ℂ.left.presheaf.germ (L.opens i) w hwi (secOfH0 t i) = 0 :=
      Ideal.mem_bot.mp (hsp.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    exact hsec_germ_ne_zero i hwi hti0
  let f_x (x : X'.left) : X'.left.functionFieldˣ :=
    Units.mk0 (X'.left.presheaf.germ (U' (r_x x)) (genericPoint X'.left)
      (genericPoint_mem (hW_le x (hx_W x))) (g_x x)) (hg_ne x)
  have hf_ratio (x y : X'.left) (z : X'.left) (hz : z ∈ W x ⊓ W y) :
      f_x x / f_x y ∈ localUnits z := by
    obtain ⟨D, hD_aff, hzD, hD_le⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := W x ⊓ W y) hz
    have hD_x : D ≤ U' (r_x x) := hD_le.trans (inf_le_left.trans (hW_le x))
    have hD_y : D ≤ U' (r_x y) := hD_le.trans (inf_le_right.trans (hW_le y))
    let gxD : Γ(X'.left, D) := X'.left.presheaf.map (homOfLE hD_x).op (g_x x)
    let gyD : Γ(X'.left, D) := X'.left.presheaf.map (homOfLE hD_y).op (g_x y)
    -- Show `Ideal.span {gxD} = Ideal.span {gyD}` in `Γ(X'.left, D)` via `RationalUnits.exists_unit` + `ideal_eq_of_tensor_eq`!
    let fK'_D : K' →+* Γ(X'.left, D) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K')).inv ≫ X'.hom.appTop ≫
        X'.left.presheaf.map (homOfLE le_top).op).hom
    let _ : Algebra K' Γ(X'.left, D) := fK'_D.toAlgebra
    obtain ⟨hDℂ_aff, eD, heD_right, -⟩ :=
      affinePullback_tensorEquiv_general (F₁ := K') (F₂ := ℂ) hp' hD_aff
    have hspan_ℂ : Ideal.span {p'.app D gxD} = Ideal.span {p'.app D gyD} := by
      have hgx_w (w : X_ℂ.left) (hw : w ∈ p' ⁻¹ᵁ D) :
          X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ D) w hw (p'.app D gxD) =
          X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' (r_x x)) w (hD_x hw) (p'.app (U' (r_x x)) (g_x x)) := by
        have hcomm : p'.app D gxD =
            X_ℂ.left.presheaf.map (homOfLE (p'.preimage_mono hD_x)).op (p'.app (U' (r_x x)) (g_x x)) := by
          change (X'.left.presheaf.map (homOfLE hD_x).op ≫ p'.app D) (g_x x) = _
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]
          exact congrArg (fun f : Γ(X'.left, U' (r_x x)) ⟶ Γ(X_ℂ.left, p' ⁻¹ᵁ D) ↦ f (g_x x))
            (p'.appLE_map _ _).symm
        rw [hcomm, TopCat.Presheaf.germ_res_apply]
      have hgy_w (w : X_ℂ.left) (hw : w ∈ p' ⁻¹ᵁ D) :
          X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ D) w hw (p'.app D gyD) =
          X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' (r_x y)) w (hD_y hw) (p'.app (U' (r_x y)) (g_x y)) := by
        have hcomm : p'.app D gyD =
            X_ℂ.left.presheaf.map (homOfLE (p'.preimage_mono hD_y)).op (p'.app (U' (r_x y)) (g_x y)) := by
          change (X'.left.presheaf.map (homOfLE hD_y).op ≫ p'.app D) (g_x y) = _
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]
          exact congrArg (fun f : Γ(X'.left, U' (r_x y)) ⟶ Γ(X_ℂ.left, p' ⁻¹ᵁ D) ↦ f (g_x y))
            (p'.appLE_map _ _).symm
        rw [hcomm, TopCat.Presheaf.germ_res_apply]
      obtain ⟨w₀, hw₀⟩ := hsurj_p'.surj z
      have hw₀D : w₀ ∈ p' ⁻¹ᵁ D := by change p' w₀ ∈ D; rwa [hw₀]
      have hη_D : genericPoint X_ℂ.left ∈ p' ⁻¹ᵁ D := genericPoint_mem hw₀D
      have hgx_η : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ D) (genericPoint X_ℂ.left) hη_D (p'.app D gxD) =
          (unitMap p' hη' (f_x x)).val := by
        rw [hgx_w (genericPoint X_ℂ.left) hη_D]
        change _ = fieldMap p' hη' (X'.left.presheaf.germ (U' (r_x x)) (genericPoint X'.left) _ (g_x x))
        exact (fieldMap_germ p' hη' (genericPoint_mem (hW_le x (hx_W x))) (hD_x hη_D) (g_x x)).symm
      have hgy_η : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ D) (genericPoint X_ℂ.left) hη_D (p'.app D gyD) =
          (unitMap p' hη' (f_x y)).val := by
        rw [hgy_w (genericPoint X_ℂ.left) hη_D]
        change _ = fieldMap p' hη' (X'.left.presheaf.germ (U' (r_x y)) (genericPoint X'.left) _ (g_x y))
        exact (fieldMap_germ p' hη' (genericPoint_mem (hW_le y (hx_W y))) (hD_y hη_D) (g_x y)).symm
      have hu_loc (w : X_ℂ.left) (hw : w ∈ p' ⁻¹ᵁ D) :
          unitMap p' hη' (f_x x) / unitMap p' hη' (f_x y) ∈ localUnits w := by
        obtain ⟨i, hwi⟩ := Opens.mem_iSup.mp (L.cover ▸ trivial : w ∈ ⨆ i, L.opens i)
        have hst : Ideal.span {X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ D) w hw (p'.app D gxD)} =
            Ideal.span {X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ D) w hw (p'.app D gyD)} := by
          rw [hgx_w w hw, hgy_w w hw, hstalk_x x w (hD_le hw).1 i hwi, hstalk_x y w (hD_le hw).2 i hwi]
        obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp (hst ▸ Ideal.subset_span (Set.mem_singleton _))
        obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_singleton.mp (hst.symm ▸ Ideal.subset_span (Set.mem_singleton _))
        rw [mem_localUnits]
        constructor
        · refine ⟨c₁, ?_⟩
          rw [Units.val_div_eq_div_val, eq_div_iff (unitMap p' hη' (f_x y)).ne_zero,
              ← hgx_η, ← hgy_η, ← algebraMap_germ hw hη_D, ← algebraMap_germ hw hη_D,
              hc₁, map_mul, mul_comm]
        · refine ⟨c₂, ?_⟩
          rw [← Units.val_inv_eq_inv_val, inv_div, Units.val_div_eq_div_val,
              eq_div_iff (unitMap p' hη' (f_x x)).ne_zero,
              ← hgx_η, ← hgy_η, ← algebraMap_germ hw hη_D, ← algebraMap_germ hw hη_D,
              hc₂, map_mul, mul_comm]
      obtain ⟨uD, huD⟩ := exists_unit (U := p' ⁻¹ᵁ D) (t := unitMap p' hη' (f_x x) / unitMap p' hη' (f_x y)) hu_loc
      have hmul_D : p'.app D gxD = uD.val * p'.app D gyD := by
        refine germ_injective_of_isIntegral X_ℂ.left (U := p' ⁻¹ᵁ D) (genericPoint X_ℂ.left) hη_D ?_
        rw [map_mul, ← val_unitVal hη_D uD, huD hη_D, hgx_η, hgy_η, Units.val_div_eq_div_val,
            div_mul_cancel₀ _ (unitMap p' hη' (f_x y)).ne_zero]
      exact span_singleton_eq_of_associated ⟨uD⁻¹, by rw [hmul_D, mul_right_comm, Units.mul_inv, one_mul]⟩
    have hspan_D : Ideal.span {gxD} = Ideal.span {gyD} := by
      refine ideal_eq_of_tensor_eq (K := K') (L := ℂ) ?_
      apply ideal_map_injective_of_equiv eD
      rw [Ideal.map_map, Ideal.map_map]
      have heq_p' : eD.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := K') (A := ℂ) (B := Γ(X'.left, D))).toRingHom =
          (p'.app D).hom := RingHom.ext fun a ↦ heD_right a
      rw [heq_p', Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
      exact hspan_ℂ
    -- Extract `a, b ∈ Γ(X'.left, D)` with `gxD = a * gyD` and `gyD = b * gxD`!
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hspan_D ▸ Ideal.subset_span (Set.mem_singleton gxD))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hspan_D.symm ▸ Ideal.subset_span (Set.mem_singleton gyD))
    have hηD : genericPoint X'.left ∈ D := genericPoint_mem hzD
    have hfx_D : (f_x x).val = X'.left.presheaf.germ D (genericPoint X'.left) hηD gxD :=
      (TopCat.Presheaf.germ_res_apply X'.left.presheaf (homOfLE hD_x) (genericPoint X'.left) hηD (g_x x)).symm
    have hfy_D : (f_x y).val = X'.left.presheaf.germ D (genericPoint X'.left) hηD gyD :=
      (TopCat.Presheaf.germ_res_apply X'.left.presheaf (homOfLE hD_y) (genericPoint X'.left) hηD (g_x y)).symm
    rw [mem_localUnits]
    constructor
    · have ha_η : (f_x x / f_x y).val = X'.left.presheaf.germ D (genericPoint X'.left) hηD a := by
        rw [Units.val_div_eq_div_val, div_eq_iff (f_x y).ne_zero, hfx_D, hfy_D, ha, map_mul, mul_comm]
      rw [ha_η]
      exact germ_mem hzD hηD a
    · have hb_η : ((f_x x / f_x y)⁻¹).val = X'.left.presheaf.germ D (genericPoint X'.left) hηD b := by
        rw [inv_div, Units.val_div_eq_div_val, div_eq_iff (f_x x).ne_zero, hfx_D, hfy_D, hb, map_mul, mul_comm]
      rw [← Units.val_inv_eq_inv_val, hb_η]
      exact germ_mem hzD hηD b
  -- Step 7: build the line bundle `N : LineBundle X'.left X'.left` and the frame comparing `N.pull p'` with `L`!
  choose u_tr hu_tr using fun x y : X'.left ↦
    exists_unit (U := W x ⊓ W y) (t := f_x x / f_x y) (hf_ratio x y)
  have hu_self (x : X'.left) : u_tr x x = 1 :=
    unit_ext fun h ↦ by rw [hu_tr x x h, div_self', map_one]
  have hu_cocycle (x y z : X'.left) :
      res (inf_le_left : W x ⊓ W y ⊓ W z ≤ W x ⊓ W y) (u_tr x y) *
      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right : W x ⊓ W y ⊓ W z ≤ W y ⊓ W z) (u_tr y z) =
      res (le_inf (inf_le_left.trans inf_le_left) inf_le_right : W x ⊓ W y ⊓ W z ≤ W x ⊓ W z) (u_tr x z) :=
    unit_ext fun h ↦ by
      rw [map_mul, unitVal_res _ h, unitVal_res _ h, unitVal_res _ h,
          hu_tr x y h.1, hu_tr y z ⟨h.1.2, h.2⟩, hu_tr x z ⟨h.1.1, h.2⟩, div_mul_div_cancel]
  let N : LineBundle X'.left X'.left :=
    { opens := W
      cover := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx_W x⟩
      transition := fun x y ↦ ofSection (u_tr x y : Γ(X'.left, W x ⊓ W y))
      regular := fun x y ↦ isRegularOn_ofSection _
      transition_self := fun x A a ha ↦ by
        rw [hu_self x, Units.val_one, ofSection_eq (landsIn_inf.mpr ⟨ha, ha⟩), map_one]
      transition_trans := fun x y z A a hx hy hz ↦ by
        have h3 : LandsIn a (W x ⊓ W y ⊓ W z) := landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hx, hy⟩, hz⟩
        have h1 := congrArg (fun u ↦ (unitAt a h3 u : A)) (hu_cocycle x y z)
        simp only [map_mul, unitAt_res, Units.val_mul] at h1
        rw [← coe_unitAt (landsIn_inf.mpr ⟨hx, hy⟩), ← coe_unitAt (landsIn_inf.mpr ⟨hy, hz⟩),
            ← coe_unitAt (landsIn_inf.mpr ⟨hx, hz⟩)]
        exact h1 }
  -- Now construct a frame of `(N.pull p').mul L.inv` on `X_ℂ.left`!
  -- For each `i : I`, extract the rational function `τ_i : X_ℂ.left.functionFieldˣ` of `secOfH0 t i`
  -- (when `L.opens i` is nonempty; for empty `L.opens i`, set `τ_i = 1`).
  have hτ_ex (i : I) : ∃ τ : X_ℂ.left.functionFieldˣ,
      ∀ (hη : genericPoint X_ℂ.left ∈ L.opens i),
        τ.val = X_ℂ.left.presheaf.germ (L.opens i) (genericPoint X_ℂ.left) hη (secOfH0 t i) := by
    by_cases hη : genericPoint X_ℂ.left ∈ L.opens i
    · refine ⟨Units.mk0 (X_ℂ.left.presheaf.germ (L.opens i) (genericPoint X_ℂ.left) hη (secOfH0 t i))
        (hsec_germ_ne_zero i hη), fun _ ↦ rfl⟩
    · exact ⟨1, fun h ↦ absurd h hη⟩
  choose τ hτ using hτ_ex
  -- For each `(x, i) : X'.left × I`, `unitMap p' hη' (f_x x) / τ i ∈ localUnits w` for every `w ∈ p' ⁻¹ᵁ W x ⊓ L.opens i`:
  have hframe_mem (p_idx : X'.left × I) (w : X_ℂ.left) (hw : w ∈ p' ⁻¹ᵁ W p_idx.1 ⊓ L.opens p_idx.2) :
      unitMap p' hη' (f_x p_idx.1) / τ p_idx.2 ∈ localUnits w := by
    let x := p_idx.1; let i := p_idx.2
    have hsp := hstalk_x x w hw.1 i hw.2
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hsp ▸ Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hsp.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    have hη_U : genericPoint X_ℂ.left ∈ p' ⁻¹ᵁ U' (r_x x) := genericPoint_mem (hW_le x hw.1)
    have hη_i : genericPoint X_ℂ.left ∈ L.opens i := genericPoint_mem hw.2
    have hfx_ℂ : (unitMap p' hη' (f_x x)).val =
        X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ U' (r_x x)) (genericPoint X_ℂ.left) hη_U (p'.app (U' (r_x x)) (g_x x)) := by
      change fieldMap p' hη' (X'.left.presheaf.germ (U' (r_x x)) (genericPoint X'.left) _ (g_x x)) = _
      exact fieldMap_germ p' hη' (genericPoint_mem (hW_le x (hx_W x))) hη_U (g_x x)
    have hτ_ℂ : (τ i).val =
        X_ℂ.left.presheaf.germ (L.opens i) (genericPoint X_ℂ.left) hη_i (secOfH0 t i) := hτ i hη_i
    rw [mem_localUnits]
    constructor
    · refine ⟨a, ?_⟩
      rw [Units.val_div_eq_div_val, eq_div_iff (τ i).ne_zero, hfx_ℂ, hτ_ℂ,
          ← algebraMap_germ (X := X_ℂ.left) (hW_le x hw.1) hη_U,
          ← algebraMap_germ (X := X_ℂ.left) hw.2 hη_i, ha, map_mul, mul_comm]
    · refine ⟨b, ?_⟩
      rw [← Units.val_inv_eq_inv_val, inv_div, Units.val_div_eq_div_val,
          eq_div_iff (unitMap p' hη' (f_x x)).ne_zero, hfx_ℂ, hτ_ℂ,
          ← algebraMap_germ (X := X_ℂ.left) (hW_le x hw.1) hη_U,
          ← algebraMap_germ (X := X_ℂ.left) hw.2 hη_i, hb, map_mul, mul_comm]
  choose s_fr hs_fr using fun p_idx : X'.left × I ↦
    exists_unit (U := p' ⁻¹ᵁ W p_idx.1 ⊓ L.opens p_idx.2)
      (t := unitMap p' hη' (f_x p_idx.1) / τ p_idx.2) (hframe_mem p_idx)
  choose gL hgL using fun i j : I ↦ L.exists_unit_transition i j
  have hτ_ratio (i j : I) (hi : genericPoint X_ℂ.left ∈ L.opens i) (hj : genericPoint X_ℂ.left ∈ L.opens j) :
      unitVal (L.opens i ⊓ L.opens j) (gL i j) = τ i / τ j := by
    apply Units.ext
    rw [val_unitVal (U := L.opens i ⊓ L.opens j) ⟨hi, hj⟩, Units.val_div_eq_div_val,
        eq_div_iff (τ j).ne_zero, hτ i hi, hτ j hj]
    have hres : X_ℂ.left.presheaf.map (homOfLE (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)).op (secOfH0 t i) =
        (gL i j).val *
          X_ℂ.left.presheaf.map (homOfLE (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j)).op (secOfH0 t j) := by
      refine section_ext_of_points fun A a ha ↦ ?_
      simp only [map_mul, Pi.mul_apply]
      rw [ofSection_map _ (homOfLE inf_le_left).op ha,
          ofSection_map _ (homOfLE inf_le_right).op ha,
          ofSection_secOfH0 t i A a (ha.mono inf_le_left),
          ofSection_secOfH0 t j A a (ha.mono inf_le_right), hgL i j A a ha]
      exact t.property.1.2 i j A a (ha.mono inf_le_left) (ha.mono inf_le_right)
    have hg := congrArg (X_ℂ.left.presheaf.germ (L.opens i ⊓ L.opens j) (genericPoint X_ℂ.left) ⟨hi, hj⟩) hres
    rw [map_mul] at hg
    have hl := TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf
      (homOfLE (inf_le_left : L.opens i ⊓ L.opens j ≤ L.opens i)) (genericPoint X_ℂ.left) ⟨hi, hj⟩ (secOfH0 t i)
    have hr := TopCat.Presheaf.germ_res_apply X_ℂ.left.presheaf
      (homOfLE (inf_le_right : L.opens i ⊓ L.opens j ≤ L.opens j)) (genericPoint X_ℂ.left) ⟨hi, hj⟩ (secOfH0 t j)
    rw [hl, hr] at hg
    exact hg.symm
  have h_frame_eq (a b : X'.left × I) :
      res (inf_le_left : (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
          p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) (s_fr a) =
      res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
          (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
            p' ⁻¹ᵁ (W a.1 ⊓ W b.1)) (pullU p' (W a.1 ⊓ W b.1) (u_tr a.1 b.1)) *
      res (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right) :
          (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
            L.opens b.2 ⊓ L.opens a.2) (gL b.2 a.2) *
      res (inf_le_right : (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
          p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) (s_fr b) :=
    unit_ext fun h ↦ by
      have ha := h.1; have hb := h.2
      have hab : genericPoint X_ℂ.left ∈ p' ⁻¹ᵁ (W a.1 ⊓ W b.1) := ⟨ha.1, hb.1⟩
      have e1 := unitVal_res (inf_le_left : (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓
        (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤ p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) h (s_fr a)
      have e2 := unitVal_res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
        (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
          p' ⁻¹ᵁ (W a.1 ⊓ W b.1)) h (pullU p' (W a.1 ⊓ W b.1) (u_tr a.1 b.1))
      have e2' : unitVal (p' ⁻¹ᵁ W a.1 ⊓ p' ⁻¹ᵁ W b.1) (pullU p' (W a.1 ⊓ W b.1) (u_tr a.1 b.1)) =
          unitMap p' hη' (f_x a.1) / unitMap p' hη' (f_x b.1) := by
        change unitVal (p' ⁻¹ᵁ (W a.1 ⊓ W b.1)) (pullU p' (W a.1 ⊓ W b.1) (u_tr a.1 b.1)) = _
        rw [unitVal_pullU p' hη' hab,
            hu_tr a.1 b.1 (genericPoint_mem (x := p' (genericPoint X_ℂ.left)) hab), map_div]
      have e3 := unitVal_res (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right) :
        (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
          L.opens b.2 ⊓ L.opens a.2) h (gL b.2 a.2)
      have e4 := unitVal_res (inf_le_right : (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓
        (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤ p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) h (s_fr b)
      rw [map_mul, map_mul, e1, e2, e2', e3, e4, hs_fr a ha, hs_fr b hb,
          hτ_ratio b.2 a.2 hb.2 ha.2]
      rw [mul_right_comm, div_mul_div_cancel, div_mul_div_cancel]
  -- Construct the descended global section `S` of `N` over `Spec K'` from the local generators `g_x`:
  let g_W (x : X'.left) : Γ(X'.left, W x) :=
    X'.left.presheaf.map (homOfLE (hW_le x)).op (g_x x)
  let S (x : X'.left) : PointFn X'.left := ofSection (g_W x)
  have hS_sec : N.IsSection S := by
    refine ⟨fun x ↦ isRegularOn_ofSection (g_W x), fun x y A pt hx hy ↦ ?_⟩
    by_cases hsub : Subsingleton A
    · exact Subsingleton.elim _ _
    have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨a⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
    have hxy : LandsIn pt (W x ⊓ W y) := landsIn_inf.mpr ⟨hx, hy⟩
    have hη_xy : genericPoint X'.left ∈ W x ⊓ W y := genericPoint_mem (hxy (x := a) trivial)
    have hsec_eq :
        X'.left.presheaf.map (homOfLE (inf_le_left : W x ⊓ W y ≤ W x)).op (g_W x) =
        (u_tr x y).val *
          X'.left.presheaf.map (homOfLE (inf_le_right : W x ⊓ W y ≤ W y)).op (g_W y) := by
      refine germ_injective_of_isIntegral X'.left (U := W x ⊓ W y) (genericPoint X'.left) hη_xy ?_
      rw [map_mul, ← val_unitVal (U := W x ⊓ W y) hη_xy, hu_tr x y hη_xy,
          Units.val_div_eq_div_val]
      have hl : X'.left.presheaf.germ (W x ⊓ W y) (genericPoint X'.left) hη_xy
          (X'.left.presheaf.map (homOfLE inf_le_left).op (g_W x)) = (f_x x).val := by
        dsimp only [g_W]
        rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
        rfl
      have hr : X'.left.presheaf.germ (W x ⊓ W y) (genericPoint X'.left) hη_xy
          (X'.left.presheaf.map (homOfLE inf_le_right).op (g_W y)) = (f_x y).val := by
        dsimp only [g_W]
        rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
        rfl
      rw [hl, hr, div_mul_cancel₀ _ (f_x y).ne_zero]
    have hev := congrArg (fun r ↦ ofSection r A pt) hsec_eq
    rw [ofSection_map _ (homOfLE inf_le_left).op hxy, map_mul] at hev
    change S x A pt = ofSection (u_tr x y).val A pt * ofSection _ A pt at hev
    rw [ofSection_map _ (homOfLE inf_le_right).op hxy] at hev
    exact hev
  let w : (X'.left × I) → PointFn X_ℂ.left := fun a ↦ ofSection (s_fr a).val
  have hw_frame : ((N.pull p').mul L.inv).IsFrame w := by
    refine ⟨⟨fun a ↦ isRegularOn_ofSection _, fun a b A pt ha hb ↦ ?_⟩, fun a A pt ha ↦ ?_⟩
    · have hpt : LandsIn pt ((p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2)) :=
        landsIn_inf.mpr ⟨ha, hb⟩
      have hpW : LandsIn pt (p' ⁻¹ᵁ (W a.1 ⊓ W b.1)) :=
        landsIn_preimage.mpr (landsIn_inf.mpr ⟨landsIn_preimage.mp (landsIn_inf.mp ha).1,
          landsIn_preimage.mp (landsIn_inf.mp hb).1⟩)
      have hLba : LandsIn pt (L.opens b.2 ⊓ L.opens a.2) :=
        landsIn_inf.mpr ⟨(landsIn_inf.mp hb).2, (landsIn_inf.mp ha).2⟩
      have h1 := congrArg (fun u ↦ (unitAt pt hpt u : A)) (h_frame_eq a b)
      have q1 := unitAt_res (inf_le_left : (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓
        (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤ p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) hpt (s_fr a)
      have q2 := (unitAt_res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
        (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
          p' ⁻¹ᵁ (W a.1 ⊓ W b.1)) hpt (pullU p' (W a.1 ⊓ W b.1) (u_tr a.1 b.1))).trans
        (unitAt_pullU p' hpW (u_tr a.1 b.1))
      have q3 := unitAt_res (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right) :
        (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓ (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤
          L.opens b.2 ⊓ L.opens a.2) hpt (gL b.2 a.2)
      have q4 := unitAt_res (inf_le_right : (p' ⁻¹ᵁ W a.1 ⊓ L.opens a.2) ⊓
        (p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) ≤ p' ⁻¹ᵁ W b.1 ⊓ L.opens b.2) hpt (s_fr b)
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, q1, q2, q3, q4] at h1
      simp only [coe_unitAt, hgL b.2 a.2 A pt hLba] at h1
      exact h1
    · exact (congrArg IsUnit (coe_unitAt ha _)).mp (Units.isUnit _)
  have hS_match (x : X'.left) (i : I) (A : CommRingCat.{0}) (pt : Spec A ⟶ X_ℂ.left)
      (hx : LandsIn pt (p' ⁻¹ᵁ N.opens x)) (hi : LandsIn pt (L.opens i)) :
      S x A (pt ≫ p') = w (x, i) A pt * t.val i A pt := by
    by_cases hsub : Subsingleton A
    · exact Subsingleton.elim _ _
    have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨a⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
    have hxi : LandsIn pt (p' ⁻¹ᵁ W x ⊓ L.opens i) := landsIn_inf.mpr ⟨hx, hi⟩
    have hη_xi : genericPoint X_ℂ.left ∈ p' ⁻¹ᵁ W x ⊓ L.opens i := genericPoint_mem (hxi (x := a) trivial)
    have hsec_eq :
        X_ℂ.left.presheaf.map (homOfLE (inf_le_left : p' ⁻¹ᵁ W x ⊓ L.opens i ≤ p' ⁻¹ᵁ W x)).op
          (p'.app (W x) (g_W x)) =
        (s_fr (x, i)).val *
          X_ℂ.left.presheaf.map (homOfLE (inf_le_right : p' ⁻¹ᵁ W x ⊓ L.opens i ≤ L.opens i)).op
            (secOfH0 t i) := by
      refine germ_injective_of_isIntegral X_ℂ.left (U := p' ⁻¹ᵁ W x ⊓ L.opens i)
        (genericPoint X_ℂ.left) hη_xi ?_
      rw [map_mul, ← val_unitVal (U := p' ⁻¹ᵁ W x ⊓ L.opens i) hη_xi, hs_fr (x, i) hη_xi,
          Units.val_div_eq_div_val]
      have hr : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ W x ⊓ L.opens i) (genericPoint X_ℂ.left) hη_xi
          (X_ℂ.left.presheaf.map (homOfLE inf_le_right).op (secOfH0 t i)) = (τ i).val := by
        rw [TopCat.Presheaf.germ_res_apply, ← hτ i hη_xi.2]
      have hl : X_ℂ.left.presheaf.germ (p' ⁻¹ᵁ W x ⊓ L.opens i) (genericPoint X_ℂ.left) hη_xi
          (X_ℂ.left.presheaf.map (homOfLE inf_le_left).op (p'.app (W x) (g_W x))) =
          (unitMap p' hη' (f_x x)).val := by
        rw [TopCat.Presheaf.germ_res_apply]
        have hcomm : p'.app (W x) (g_W x) =
            X_ℂ.left.presheaf.map (homOfLE (p'.preimage_mono (hW_le x))).op
              (p'.app (U' (r_x x)) (g_x x)) := by
          dsimp only [g_W]
          change (X'.left.presheaf.map (homOfLE (hW_le x)).op ≫ p'.app (W x)) (g_x x) = _
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]
          exact congrArg (fun f : Γ(X'.left, U' (r_x x)) ⟶ Γ(X_ℂ.left, p' ⁻¹ᵁ W x) ↦ f (g_x x))
            (p'.appLE_map _ _).symm
        rw [hcomm, TopCat.Presheaf.germ_res_apply]
        change _ = fieldMap p' hη' (X'.left.presheaf.germ (U' (r_x x)) (genericPoint X'.left) _ (g_x x))
        exact (fieldMap_germ p' hη' (genericPoint_mem (hW_le x (hx_W x)))
          (hW_le x hη_xi.1) (g_x x)).symm
      rw [hl, hr, div_mul_cancel₀ _ (τ i).ne_zero]
    have hev := congrArg (fun r ↦ ofSection r A pt) hsec_eq
    rw [ofSection_map _ (homOfLE inf_le_left).op hxi, map_mul] at hev
    change ofSection (p'.app (W x) (g_W x)) A pt =
      ofSection (s_fr (x, i)).val A pt * ofSection _ A pt at hev
    rw [ofSection_map _ (homOfLE inf_le_right).op hxi, ofSection_secOfH0 t i A pt hi] at hev
    rw [← hev, Scheme.Hom.app_eq_appLE, ofSection_appLE _ _ _ hx]
  exact ⟨K', inferInstance, hKK', X'.left, N, p', S, w, hp'_π, hp'_hom, hS_sec, hw_frame, hS_match⟩

/-- **Number-field descent of rank-1 effective Cartier divisors with countable Galois orbit:**
given an abelian variety `X / K` over a number field `K ⊆ ℂ`, a line bundle `L` on `X_ℂ` with
`dim H⁰(X_ℂ, L) = 1` (spanned by `t ≠ 0`) whose `Aut(ℂ/K)`-orbit in `Pic X_ℂ` is countable, there
exist a finite number-field extension `K' / K` inside `ℂ` and a line bundle `N` on `X_{K'}` whose
base change to `X_ℂ` has the same Picard class as `L`. -/
theorem exists_lineBundle_descent_of_dim_one_countable_orbit
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X]
    {X_ℂ : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme X_ℂ]
    (p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X)
    (hp : IsPullback p.left X_ℂ.hom X.hom (specMap K.val.toRingHom))
    [X_ℂ.left.Over (Spec (CommRingCat.of ℂ))]
    (h_over : (X_ℂ.left ↘ Spec (CommRingCat.of ℂ)) = X_ℂ.hom)
    {I : Type} [Finite I] (L : LineBundle X_ℂ.left I) (t : L.H0 ℂ) (ht_ne : t ≠ 0)
    (hdim1 : ∀ s : L.H0 ℂ, ∃ c : ℂ, s = c • t)
    (h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L.pull (baseChangeAut hp σ).hom).picClass).Countable) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K')
      (J : Type)
      (N : LineBundle ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left J)
      (p' : X_ℂ.left ⟶ ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).left),
      p' ≫ ((Over.mapPullbackAdj (specMap (IntermediateField.inclusion hKK').toRingHom)).counit.app X).left = p.left ∧
      p' ≫ ((Over.pullback (specMap (IntermediateField.inclusion hKK').toRingHom)).obj X).hom =
        X_ℂ.hom ≫ specMap K'.val.toRingHom ∧
      (N.pull p').picClass = L.picClass := by
  obtain ⟨K', hnf, hKK', J, N, p', -, w, hp'_π, hp'_hom, -, hw, -⟩ :=
    exists_lineBundle_and_section_descent_of_dim_one_countable_orbit X p hp h_over L t ht_ne hdim1 h_orb
  exact ⟨K', hnf, hKK', J, N, p', hp'_π, hp'_hom, LineBundle.picClass_eq_iff.mpr ⟨w, hw⟩⟩

end LineBundleDescent

end New.CartierDescent
