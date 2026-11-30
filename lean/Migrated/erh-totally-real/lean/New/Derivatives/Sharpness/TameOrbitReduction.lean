import New.Derivatives.Sharpness.TameCubicalPullback

/-! # Specialization of the integral theta translations -/

noncomputable section
namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry Variety NumberField Module
open scoped Classical

variable {O κ I : Type} [CommRing O] [Field κ] {A : Over (Spec (CommRingCat.of O))}
    {F : Over (Spec (CommRingCat.of κ))} (ι : F.left ⟶ A.left)
    (ρ : O →+* κ) (cart : IsPullback ι F.hom A.hom (specMap ρ))

private def fibreMap (f : A ⟶ A) : F ⟶ F := by
  have sq : (ι ≫ f.left) ≫ A.hom = F.hom ≫ specMap ρ := by rw [Category.assoc, f.w, cart.w]
  exact Over.homMk (cart.lift _ _ sq) (cart.lift_snd _ _ sq)

private theorem fibreMap_comp (f : A ⟶ A) :
    (fibreMap ι ρ cart f).left ≫ ι = ι ≫ f.left := cart.lift_fst _ _ _

private def fibreIso (f : A ≅ A) : F ≅ F where
  hom := fibreMap ι ρ cart f.hom
  inv := fibreMap ι ρ cart f.inv
  hom_inv_id := by
    apply Over.OverMorphism.ext
    apply cart.hom_ext
    · simp only [Over.comp_left, Over.id_left, Category.assoc, fibreMap_comp, Category.id_comp]
      rw [← Category.assoc, fibreMap_comp, Category.assoc, ← Over.comp_left, f.hom_inv_id]
      exact Category.comp_id _
    · simp
  inv_hom_id := by
    apply Over.OverMorphism.ext
    apply cart.hom_ext
    · simp only [Over.comp_left, Over.id_left, Category.assoc, fibreMap_comp, Category.id_comp]
      rw [← Category.assoc, fibreMap_comp, Category.assoc, ← Over.comp_left, f.inv_hom_id]
      exact Category.comp_id _
    · simp

/-- An integral linearization of an automorphism specializes to an injective
operator on the closed fibre, commuting exactly with reduction of sections.
A single section surviving reduction fixes the scalar of the specialization. -/
theorem exists_reduced_operator [AddObj F] (L : LineBundle A.left I) (f : A ≅ A)
    {Ψ : End O (L.H0 O)} (hΨ : IsSectionLift L L f.hom.left Ψ)
    (constF : HasConstFunctions F.hom) {v : L.H0 O}
    (hv : pullSections ρ cart.w rfl v ≠ 0) :
    ∃ T : End κ ((L.pull ι).H0 κ), Function.Injective T ∧
      ∀ w : L.H0 O, T (pullSections ρ cart.w rfl w) = pullSections ρ cart.w rfl (Ψ w) := by
  let g := fibreIso ι ρ cart f
  have sq : g.hom.left ≫ ι = ι ≫ f.hom.left := fibreMap_comp ..
  have iso : IsIso g.hom.left := inferInstanceAs (IsIso ((Over.forget _).map g.hom))
  have cls : (L.pull ι).picClass = (L.pull ι).picClass.pull g.hom.left := by
    change L.picClass.pull ι = (L.picClass.pull ι).pull g.hom.left
    rw [← Pic.pull_comp, sq, Pic.pull_comp, ← hΨ.picClass_eq]
  obtain ⟨T,hT⟩ := exists_isSectionLift g.hom cls
  let red := pullSections (L := L) ρ cart.w rfl
  have hr : IsSectionLift (L.pull ι) L ι red := isSectionLift_pullSections ..
  have h := hT.comp hr
  rw [sq] at h
  obtain ⟨c,hc⟩ := h.exists_eq_smul constF (hr.comp hΨ)
  have scalar (w) : T (red w) = c • red (Ψ w) := hc w
  have hn : c ≠ 0 := by
    rintro rfl
    exact hv (hT.injective ((scalar v).trans (by simp)))
  refine ⟨c⁻¹ • T, fun x y e ↦ hT.injective ((smul_right_injective _ (inv_ne_zero hn)) e), fun w ↦ ?_⟩
  change c⁻¹ • T (red w) = red (Ψ w)
  rw [scalar, inv_smul_smul₀ hn]

/-- Two order-`p` lifts of compatible endomorphisms commute with reduction
on every integral section. The scalar between the composed lifts disappears
in characteristic `p`; sections reducing to zero are handled separately. -/
theorem order_p_sectionLift_reduce [AddObj F] (L : LineBundle A.left I)
    (p : ℕ) [ExpChar κ p] (constF : HasConstFunctions F.hom)
    {f : A ⟶ A} {g : F ⟶ F} (sq : g.left ≫ ι = ι ≫ f.left)
    {U : End O (L.H0 O)} {T : End κ ((L.pull ι).H0 κ)}
    (hU : IsSectionLift L L f.left U) (hT : IsSectionLift (L.pull ι) (L.pull ι) g.left T)
    (uOrder : U ^ p = 1) (tOrder : T ^ p = 1) (s : L.H0 O) :
    T (pullSections ρ cart.w rfl s) = pullSections ρ cart.w rfl (U s) := by
  let red := pullSections (L := L) ρ cart.w rfl
  have hr : IsSectionLift (L.pull ι) L ι red := isSectionLift_pullSections ..
  have other := hT.comp hr
  rw [sq] at other
  obtain ⟨c,hc⟩ := (hr.comp hU).exists_eq_smul constF other
  have law (v) : red (U v) = c • T (red v) := hc v
  have pow (n : ℕ) (v : L.H0 O) : red ((U ^ n) v) = c ^ n • (T ^ n) (red v) := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' c,pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,law,ih,map_smul,smul_smul]
  change T (red s) = red (U s)
  by_cases zero : red s = 0
  · rw [law,zero,map_zero,smul_zero]
  have period := pow p s
  rw [uOrder,tOrder,one_apply_eq_self,one_apply_eq_self] at period
  have root : c ^ p = 1 := smul_left_injective κ zero <| by simpa using period.symm
  have one : c = 1 := by
    simpa using (ExpChar.pow_prime_pow_mul_eq_one_iff p 1 1 c).mp (by simpa using root)
  rw [law,one,one_smul]

end New.LevelPrimeJetImage
