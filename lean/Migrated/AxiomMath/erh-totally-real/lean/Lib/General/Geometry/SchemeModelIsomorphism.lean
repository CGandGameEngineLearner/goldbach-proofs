import Lib.General.Geometry.MorphismCoefficients

/-! # Finite coefficients for a specified isomorphism of base changes

Adapted from the release proof in SchemeDescendsToSubalgebra. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace New.ModelDescent

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {B Z : Scheme.{0}}
  (pB : B ⟶ Spec (.of k)) (pZ : Z ⟶ Spec (.of k))

theorem exists_fg_comp_eq_comp [QuasiCompact pB] [LocallyOfFiniteType pZ]
    (R : Subalgebra k A) (hR : R.FG) (a b : pullback pB (specMap (algebraMap k R)) ⟶ Z)
    (ha : a ≫ pZ = pullback.fst _ _ ≫ pB) (hb : b ≫ pZ = pullback.fst _ _ ≫ pB)
    (hab : bcMap pB R.val ≫ a = bcMap pB R.val ≫ b) :
    ∃ (R' : Subalgebra k A) (h : R ≤ R'), R'.FG ∧
      bcMap pB (Subalgebra.inclusion h) ≫ a = bcMap pB (Subalgebra.inclusion h) ≫ b := by
  classical
  obtain ⟨s, rfl⟩ := hR
  obtain ⟨t, f, h⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (bcDiagram pB A) (bcStr pB A) pZ (bcCone pB A) (isLimitBcCone pB A) (i := .op s) a b
    ha.symm hb.symm hab
  exact ⟨Algebra.adjoin k (t.unop : Set A), _, Subalgebra.fg_adjoin_finset _, h⟩

section Iso

variable {V : Type} [CommRing V] [Algebra k V] {P Q T : Scheme.{0}}
  {p : P ⟶ (Spec (.of k))} {q : Q ⟶ (Spec (.of k))} {t : T ⟶ (Spec (.of V))} {τ : T ⟶ P} {τ' : T ⟶ Q}

theorem eq_comp_bcMap (hτ : IsPullback τ t p (specMap (algebraMap k V)))
    (R : Subalgebra k V) (σ : T ⟶ pullback p (specMap (algebraMap k R)))
    (h₁ : σ ≫ pullback.fst _ _ = τ) (h₂ : σ ≫ pullback.snd _ _ = t ≫ specMap R.val.toRingHom) :
    σ = hτ.isoPullback.hom ≫ bcMap p R.val := by
  apply pullback.hom_ext
  · rw [h₁, Category.assoc, bcMap_fst, IsPullback.isoPullback_hom_fst]
  · rw [h₂, Category.assoc, bcMap_snd, IsPullback.isoPullback_hom_snd_assoc]

def up {R R' : Subalgebra k V} (h : R ≤ R') (ψ : pullback p (specMap (algebraMap k R)) ⟶ Q)
    (hψ : ψ ≫ q = pullback.fst _ _ ≫ p) :
    pullback p (specMap (algebraMap k R')) ⟶ pullback q (specMap (algebraMap k R')) :=
  pullback.lift (bcMap p (Subalgebra.inclusion h) ≫ ψ) (pullback.snd _ _)
    (by rw [Category.assoc, hψ, bcMap_fst_assoc, pullback.condition])

@[reassoc]
theorem up_fst {R R' : Subalgebra k V} (h : R ≤ R') (ψ : pullback p (specMap (algebraMap k R)) ⟶ Q)
    (hψ : ψ ≫ q = pullback.fst _ _ ≫ p) :
    up h ψ hψ ≫ pullback.fst _ _ = bcMap p (Subalgebra.inclusion h) ≫ ψ := pullback.lift_fst _ _ _

@[reassoc]
theorem up_snd {R R' : Subalgebra k V} (h : R ≤ R') (ψ : pullback p (specMap (algebraMap k R)) ⟶ Q)
    (hψ : ψ ≫ q = pullback.fst _ _ ≫ p) :
    up h ψ hψ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

@[reassoc]
theorem up_bcMap {R R' R'' : Subalgebra k V} (h : R ≤ R') (h' : R' ≤ R'')
    (ψ : pullback p (specMap (algebraMap k R)) ⟶ Q) (hψ : ψ ≫ q = pullback.fst _ _ ≫ p) :
    up (h.trans h') ψ hψ ≫ bcMap q (Subalgebra.inclusion h') =
      bcMap p (Subalgebra.inclusion h') ≫ up h ψ hψ := by
  apply pullback.hom_ext
  · rw [Category.assoc, bcMap_fst, up_fst, Category.assoc, up_fst,
      bcMap_comp_of_eq_assoc p _ _ (Subalgebra.inclusion (h.trans h')) fun _ ↦ rfl]
  · rw [Category.assoc, bcMap_snd, up_snd_assoc, Category.assoc, up_snd, bcMap_snd]

theorem exists_up_comp_up [LocallyOfFiniteType p] [QuasiCompact p]
    (hτ : IsPullback τ t p (specMap (algebraMap k V)))
    (hτ' : IsPullback τ' t q (specMap (algebraMap k V))) {R₁ R₂ : Subalgebra k V} (hR₁ : R₁.FG) (hR₂ : R₂.FG)
    (ψ : pullback p (specMap (algebraMap k R₁)) ⟶ Q) (hψ : ψ ≫ q = pullback.fst _ _ ≫ p)
    (χ : pullback q (specMap (algebraMap k R₂)) ⟶ P) (hχ : χ ≫ p = pullback.fst _ _ ≫ q)
    (hψ' : bcMap p R₁.val ≫ ψ = hτ.isoPullback.inv ≫ τ')
    (hχ' : bcMap q R₂.val ≫ χ = hτ'.isoPullback.inv ≫ τ) :
    ∃ R : Subalgebra k V, R.FG ∧ ∀ (R' : Subalgebra k V) (h₁ : R₁ ≤ R') (h₂ : R₂ ≤ R'), R ≤ R' →
      up h₁ ψ hψ ≫ up h₂ χ hχ = 𝟙 _ := by
  have l₁ : R₁ ≤ R₁ ⊔ R₂ := le_sup_left
  have l₂ : R₂ ≤ R₁ ⊔ R₂ := le_sup_right
  have h : hτ.isoPullback.hom ≫ bcMap p (R₁ ⊔ R₂).val ≫ up l₁ ψ hψ =
      hτ'.isoPullback.hom ≫ bcMap q (R₁ ⊔ R₂).val := by
    apply eq_comp_bcMap hτ'
    · rw [Category.assoc, Category.assoc, up_fst, bcMap_comp_of_eq_assoc p _ _ R₁.val fun _ ↦ rfl, hψ',
        Iso.hom_inv_id_assoc]
    · rw [Category.assoc, Category.assoc, up_snd, bcMap_snd, IsPullback.isoPullback_hom_snd_assoc]
  obtain ⟨R, hle, hR, e⟩ := exists_fg_comp_eq_comp p p (R₁ ⊔ R₂) (hR₁.sup hR₂)
    (up l₁ ψ hψ ≫ up l₂ χ hχ ≫ pullback.fst _ _) (pullback.fst _ _)
    (by rw [Category.assoc, Category.assoc, pullback.condition, up_snd_assoc, up_snd_assoc]) rfl
    (by rw [← cancel_epi hτ.isoPullback.hom, reassoc_of% h, up_fst,
      bcMap_comp_of_eq_assoc q _ _ R₂.val fun _ ↦ rfl, hχ', Iso.hom_inv_id_assoc, bcMap_fst,
      IsPullback.isoPullback_hom_fst])
  refine ⟨R, hR, fun R' h₁ h₂ h₃ ↦ ?_⟩
  apply pullback.hom_ext
  · have e' := congr(bcMap p (Subalgebra.inclusion h₃) ≫ $e)
    rw [bcMap_comp_of_eq_assoc p _ _ (Subalgebra.inclusion (hle.trans h₃)) fun _ ↦ rfl,
      ← up_bcMap_assoc, ← up_bcMap_assoc, bcMap_fst, bcMap_fst, bcMap_fst] at e'
    rw [Category.assoc, Category.id_comp]
    exact e'
  · rw [Category.assoc, up_snd, up_snd, Category.id_comp]

theorem models_iso [LocallyOfFinitePresentation p] [QuasiSeparated p] [QuasiCompact p]
    [LocallyOfFinitePresentation q] [QuasiSeparated q] [QuasiCompact q]
    (hτ : IsPullback τ t p (specMap (algebraMap k V))) (hτ' : IsPullback τ' t q (specMap (algebraMap k V))) :
    ∃ (R : Subalgebra k V) (e : pullback p (specMap (algebraMap k R)) ≅ pullback q (specMap (algebraMap k R))),
      R.FG ∧ e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ σ : T ⟶ pullback p (specMap (algebraMap k R)), σ ≫ pullback.fst _ _ = τ →
        σ ≫ pullback.snd _ _ = t ≫ specMap R.val.toRingHom → σ ≫ e.hom ≫ pullback.fst _ _ = τ' := by
  obtain ⟨R₁, ψ, hR₁, hψ, hψ'⟩ := exists_fg_comp_eq p q (hτ.isoPullback.inv ≫ τ') (by
    rw [Category.assoc, hτ'.w, ← hτ.w, IsPullback.isoPullback_inv_fst_assoc])
  obtain ⟨R₂, χ, hR₂, hχ, hχ'⟩ := exists_fg_comp_eq q p (hτ'.isoPullback.inv ≫ τ) (by
    rw [Category.assoc, hτ.w, ← hτ'.w, IsPullback.isoPullback_inv_fst_assoc])
  obtain ⟨R₃, hR₃, e₃⟩ := exists_up_comp_up hτ hτ' hR₁ hR₂ ψ hψ χ hχ hψ' hχ'
  obtain ⟨R₄, hR₄, e₄⟩ := exists_up_comp_up hτ' hτ hR₂ hR₁ χ hχ ψ hψ hχ' hψ'
  let R : Subalgebra k V := (R₁ ⊔ R₂) ⊔ (R₃ ⊔ R₄)
  have l₁ : R₁ ≤ R := le_sup_left.trans le_sup_left
  have l₂ : R₂ ≤ R := le_sup_right.trans le_sup_left
  refine ⟨R, ⟨up l₁ ψ hψ, up l₂ χ hχ, e₃ R l₁ l₂ (le_sup_left.trans le_sup_right),
    e₄ R l₂ l₁ (le_sup_right.trans le_sup_right)⟩, (hR₁.sup hR₂).sup (hR₃.sup hR₄), up_snd l₁ ψ hψ,
    fun σ h₁ h₂ ↦ ?_⟩
  rw [eq_comp_bcMap hτ R σ h₁ h₂, Category.assoc]
  change _ ≫ _ ≫ up l₁ ψ hψ ≫ _ = _
  rw [up_fst, bcMap_comp_of_eq_assoc p _ _ R₁.val fun _ ↦ rfl, hψ', Iso.hom_inv_id_assoc]

end Iso

end New.ModelDescent
