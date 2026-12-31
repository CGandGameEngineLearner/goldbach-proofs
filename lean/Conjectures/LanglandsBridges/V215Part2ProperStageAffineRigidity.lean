import Mathlib

theorem Conjectures.LanglandsBridges.V215Part2ProperStageAffineRigidity : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K]
      (X S Y : AlgebraicGeometry.Scheme.{0})
      [AlgebraicGeometry.IsReduced X] [ConnectedSpace X]
      [AlgebraicGeometry.IsAffine S] [AlgebraicGeometry.IsAffine Y]
      (f : Quiver.Hom X (AlgebraicGeometry.Spec (.of K))) [AlgebraicGeometry.IsProper f]
      (g : Quiver.Hom S (AlgebraicGeometry.Spec (.of K)))
      (h : Quiver.Hom (CategoryTheory.Limits.pullback f g) Y),
      ∃! a : Quiver.Hom S Y,
        CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pullback.snd f g) a = h) := by
  classical
  intro K _ _ X S Y _ _ _ _ f _ g h
  have hint : f.appTop.hom.IsIntegral := AlgebraicGeometry.isIntegral_appTop_of_universallyClosed f
  let ψ : K →+* (X.presheaf.obj (Opposite.op ⊤)) := f.appTop.hom.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).inv.hom
  have hψi : ψ.IsIntegral := RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective) hint
  have hidem : ∀ e : (X.presheaf.obj (Opposite.op ⊤)), e * (1 - e) = 0 → e = 0 ∨ e = 1 := by
    intro e he
    have h1 : X.basicOpen e ⊓ X.basicOpen (1 - e) = ⊥ := by
      rw [← AlgebraicGeometry.Scheme.basicOpen_mul, he, AlgebraicGeometry.Scheme.basicOpen_zero]
    have h2 : X.basicOpen e ⊔ X.basicOpen (1 - e) = ⊤ := by
      refine top_le_iff.mp ?_
      have h3 := AlgebraicGeometry.Scheme.basicOpen_add_le X e (1 - e)
      rw [add_sub_cancel, AlgebraicGeometry.Scheme.basicOpen_of_isUnit _ isUnit_one] at h3
      exact h3
    have h4 : IsClopen (X.basicOpen e : Set X) := by
      refine ⟨⟨?_⟩, (X.basicOpen e).isOpen⟩
      have h5 : (X.basicOpen e : Set X)ᶜ = (X.basicOpen (1 - e) : Set X) := by
        refine (IsCompl.of_eq ?_ ?_).compl_eq
        · exact congrArg (fun O : X.Opens => (O : Set X)) h1
        · exact congrArg (fun O : X.Opens => (O : Set X)) h2
      rw [h5]; exact (X.basicOpen (1 - e)).isOpen
    rcases isClopen_iff.mp h4 with h5 | h5
    · left
      exact (AlgebraicGeometry.basicOpen_eq_bot_iff e).mp (TopologicalSpace.Opens.ext h5)
    · right
      have h6 : X.basicOpen e = ⊤ := TopologicalSpace.Opens.ext h5
      rw [h6, top_inf_eq] at h1
      exact (sub_eq_zero.mp ((AlgebraicGeometry.basicOpen_eq_bot_iff _).mp h1)).symm
  have hnt : Nontrivial (X.presheaf.obj (Opposite.op ⊤)) := inferInstance
  have hred : IsReduced (X.presheaf.obj (Opposite.op ⊤)) := inferInstance
  have hunit : ∀ y : (X.presheaf.obj (Opposite.op ⊤)), y = 0 ∨ IsUnit y := by
    intro y
    letI : Algebra K (X.presheaf.obj (Opposite.op ⊤)) := ψ.toAlgebra
    have hy : IsIntegral K y := hψi y
    let R := Algebra.adjoin K {y}
    haveI : Module.Finite K R := Module.Finite.iff_fg.mpr hy.fg_adjoin_singleton
    haveI : IsArtinianRing R := IsArtinianRing.of_finite K R
    let y' : R := ⟨y, Algebra.self_mem_adjoin_singleton K y⟩
    obtain ⟨n, z, hz⟩ := IsArtinian.exists_pow_succ_smul_dvd y' (1 : R)
    have h1 : y ^ (n + 1) * z.val = y ^ n * 1 := congrArg Subtype.val hz
    have h2 : (y * (1 - y * z.val)) ^ (n + 1) = 0 := by
      have h3 : y ^ n * (1 - y * z.val) = 0 := by linear_combination -h1
      calc (y * (1 - y * z.val)) ^ (n + 1) = (y ^ n * (1 - y * z.val)) * (y * (1 - y * z.val) ^ n) := by
            generalize 1 - y * z.val = w
            ring
        _ = 0 := by rw [h3, zero_mul]
    have h3 : y * (1 - y * z.val) = 0 := pow_eq_zero_iff (Nat.succ_ne_zero n) |>.mp h2
    rcases hidem (y * z.val) (by linear_combination z.val * h3) with h4 | h4
    · left; rw [h4, sub_zero, mul_one] at h3; exact h3
    · right; exact IsUnit.of_mul_eq_one _ h4
  have hdom : IsDomain (X.presheaf.obj (Opposite.op ⊤)) := by
    haveI : NoZeroDivisors (X.presheaf.obj (Opposite.op ⊤)) := ⟨fun {a b} hab => by
      rcases hunit a with ha | ha
      · exact Or.inl ha
      · exact Or.inr ((ha.mul_right_eq_zero).mp hab)⟩
    exact NoZeroDivisors.to_isDomain _
  have hψb : Function.Bijective ψ := by
    letI : Algebra K (X.presheaf.obj (Opposite.op ⊤)) := ψ.toAlgebra
    haveI : Algebra.IsIntegral K (X.presheaf.obj (Opposite.op ⊤)) := ⟨hψi⟩
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := (X.presheaf.obj (Opposite.op ⊤)))
  have hfb : Function.Bijective f.appTop.hom := by
    have h1 : Function.Bijective (AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).inv.hom :=
      (AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.bijective
    exact (Function.Bijective.of_comp_iff _ h1).mp hψb
  have hfiso : CategoryTheory.IsIso f.appTop := (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr hfb
  let sn := CategoryTheory.Limits.pullback.snd f g
  have hsn : CategoryTheory.IsIso sn.appTop := by
    have hcX : CompactSpace X := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).mp inferInstance
    have hsX : QuasiSeparatedSpace X := (AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
    have hfl : AlgebraicGeometry.Flat g := inferInstance
    have H := CategoryTheory.IsPullback.of_hasPullback f g
    have h1 := AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
      (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top (top_inf_eq (α := (CategoryTheory.Limits.pullback f g).Opens) ⊤).symm
      (AlgebraicGeometry.isAffineOpen_top _) (AlgebraicGeometry.isAffineOpen_top _) isCompact_univ
      (isQuasiSeparated_univ)
    have h2 := (AlgebraicGeometry.isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top (top_inf_eq (α := (CategoryTheory.Limits.pullback f g).Opens) ⊤).symm).mp h1
    have h3 : CategoryTheory.IsIso (f.appLE ⊤ ⊤ le_top) := by
      have : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
      rw [this]; exact hfiso
    have h4 := h2.isIso_inr_of_isIso
    have h5 : sn.appLE ⊤ ⊤ le_top = sn.appTop := sn.appLE_eq_app
    rw [← h5]; exact h4
  have huniq : ∀ a b : Quiver.Hom S Y, CategoryTheory.CategoryStruct.comp sn a = CategoryTheory.CategoryStruct.comp sn b → a = b := by
    intro a b hab
    refine AlgebraicGeometry.ext_of_isAffine ?_
    have h1 := congrArg AlgebraicGeometry.Scheme.Hom.appTop hab
    rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, AlgebraicGeometry.Scheme.Hom.comp_appTop] at h1
    exact (CategoryTheory.cancel_mono _).mp h1
  let φ := CategoryTheory.CategoryStruct.comp h.appTop (CategoryTheory.inv sn.appTop)
  let a : Quiver.Hom S Y := CategoryTheory.CategoryStruct.comp S.toSpecΓ
    (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Spec.map φ) (CategoryTheory.inv Y.toSpecΓ))
  have ha : CategoryTheory.CategoryStruct.comp sn a = h := by
    refine (CategoryTheory.cancel_mono Y.toSpecΓ).mp ?_
    simp only [a, CategoryTheory.Category.assoc, CategoryTheory.IsIso.inv_hom_id, CategoryTheory.Category.comp_id]
    rw [AlgebraicGeometry.Scheme.toSpecΓ_naturality_assoc, ← AlgebraicGeometry.Spec.map_comp, AlgebraicGeometry.Scheme.toSpecΓ_naturality]
    congr 2
    simp only [φ, CategoryTheory.Category.assoc, CategoryTheory.IsIso.inv_hom_id, CategoryTheory.Category.comp_id]
  exact ⟨a, ha, fun b hb => huniq b a (hb.trans ha.symm)⟩
