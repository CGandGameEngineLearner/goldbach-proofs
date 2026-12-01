import Lib.CM.Colmez.DualNumbersLocalization

/-!
# Restriction of tangent vectors along a ring homomorphism

For a commutative group scheme `A` over `Spec 𝓞 K` and a ring homomorphism `χ : C → C'`, a point
of `A` with values in the dual numbers `C[ε]` restricts to a point with values in `C'[ε]`
(`dualRestrict`). The restriction of a tangent vector (a point that vanishes modulo `ε`) is a
tangent vector, and its coordinates in a chart are the images of the coordinates
(`tangentCoords_dualRestrict`). If `χ` is injective and the zero `C[ε]`-point lies in an étale
chart, two tangent vectors over `C` with the same restriction are equal
(`eq_of_dualRestrict_eq`): this is how tangent vectors over localisations of `𝓞 K` are compared
on overlaps, through their restrictions to `K`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {ι : Type} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {C C' C'' : Type} [CommRing C] [CommRing C'] [CommRing C'']
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}
  {t' : Spec (of (TrivSqZeroExt C' C')) ⟶ Spec (of (𝓞 K))}
  {t'' : Spec (of (TrivSqZeroExt C'' C'')) ⟶ Spec (of (𝓞 K))}

lemma dualMap_comp (χ : C →+* C') (χ' : C' →+* C'') :
    dualMap (χ'.comp χ) = (dualMap χ').comp (dualMap χ) :=
  RingHom.ext fun x ↦ by
    ext <;> simp [dualMap]

lemma dualMap_injective {χ : C →+* C'} (hχ : Function.Injective χ) :
    Function.Injective (dualMap χ) := fun x y hxy ↦ by
  ext
  · exact hχ (by simpa [dualMap] using congrArg fst hxy)
  · exact hχ (by simpa [dualMap] using congrArg snd hxy)

omit [NumberField K] in
/-- The zero point over `Y`, for `a : Y → X` over the base, is the pull-back of the zero point
over `X`. -/
lemma comp_zero_left {X Y : Scheme} (a : Y ⟶ X) {s : X ⟶ Spec (of (𝓞 K))}
    {s' : Y ⟶ Spec (of (𝓞 K))} (h : a ≫ s = s') :
    a ≫ (0 : Over.mk s ⟶ A).left = (0 : Over.mk s' ⟶ A).left := by
  subst h
  exact congrArg (fun b : Over.mk (a ≫ s) ⟶ A ↦ b.left)
    (comp_zero (Over.homMk a rfl : Over.mk (a ≫ s) ⟶ Over.mk s))

/-- The restriction to `C'[ε]` of a point of `A` with values in `C[ε]`, along `χ : C → C'`. -/
def dualRestrict (χ : C →+* C') (h : Spec.map (ofHom (dualMap χ)) ≫ t = t')
    (y : Over.mk t ⟶ A) : Over.mk t' ⟶ A :=
  (Over.homMk (Spec.map (ofHom (dualMap χ))) h : Over.mk t' ⟶ Over.mk t) ≫ y

omit [NumberField K] [AddObj A] in
lemma dualRestrict_left (χ : C →+* C') (h : Spec.map (ofHom (dualMap χ)) ≫ t = t')
    (y : Over.mk t ⟶ A) :
    (dualRestrict χ h y).left = Spec.map (ofHom (dualMap χ)) ≫ y.left := rfl

omit [NumberField K] [AddObj A] in
lemma dualRestrict_dualRestrict (χ : C →+* C') (χ' : C' →+* C'')
    (h : Spec.map (ofHom (dualMap χ)) ≫ t = t') (h' : Spec.map (ofHom (dualMap χ')) ≫ t' = t'')
    (h'' : Spec.map (ofHom (dualMap (χ'.comp χ))) ≫ t = t'') (y : Over.mk t ⟶ A) :
    dualRestrict χ' h' (dualRestrict χ h y) = dualRestrict (χ'.comp χ) h'' y := by
  ext1
  rw [dualRestrict_left, dualRestrict_left, dualRestrict_left, dualMap_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

omit [NumberField K] in
/-- The restriction of a tangent vector is a tangent vector. -/
lemma isInfinitesimal_dualRestrict (χ : C →+* C') (h : Spec.map (ofHom (dualMap χ)) ≫ t = t')
    {y : Over.mk t ⟶ A} (hy : IsInfinitesimal (dualFst C) y) :
    IsInfinitesimal (dualFst C') (dualRestrict χ h y) :=
  IsInfinitesimal.precomp hy _ rfl (ofHom χ)
    (by rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, fstHom_comp_dualMap])

omit [NumberField K] in
/-- If the zero `C[ε]`-point lies in `V`, so does the zero `C'[ε]`-point. -/
lemma zero_landsIn_of_dualMap (χ : C →+* C') (h : Spec.map (ofHom (dualMap χ)) ≫ t = t')
    (h0 : LandsIn (0 : Over.mk t ⟶ A).left V) : LandsIn (0 : Over.mk t' ⟶ A).left V := by
  rw [← comp_zero_left (A := A) _ h]
  exact h0.comp _

omit [NumberField K] in
/-- **The coordinates of the restriction of a tangent vector** are the images of its
coordinates. -/
lemma tangentCoords_dualRestrict (χ : C →+* C') (h : Spec.map (ofHom (dualMap χ)) ≫ t = t')
    (h0 : LandsIn (0 : Over.mk t ⟶ A).left V) {y : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) :
    tangentCoords z (dualRestrict χ h y) = dualMap χ ∘ tangentCoords z y :=
  IsEtaleChart.tangentCoords_comp (z := z) h0 hy
    (Over.homMk (Spec.map (ofHom (dualMap χ))) h : Over.mk t' ⟶ Over.mk t) rfl

omit [NumberField K] in
/-- **Two tangent vectors with the same restriction along an injective ring homomorphism are
equal**, when the zero point lies in an étale chart. -/
theorem eq_of_dualRestrict_eq (hz : IsEtaleChart A.hom V z)
    (h0 : LandsIn (0 : Over.mk t ⟶ A).left V) {χ : C →+* C'} (hχ : Function.Injective χ)
    (h : Spec.map (ofHom (dualMap χ)) ≫ t = t') {y y' : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) (hy' : IsInfinitesimal (dualFst C) y')
    (h_eq : dualRestrict χ h y = dualRestrict χ h y') : y = y' := by
  have h_coords : tangentCoords z y' = tangentCoords z y := by
    funext i
    apply dualMap_injective hχ
    have h1 := congrFun (tangentCoords_dualRestrict (z := z) χ h h0 hy) i
    have h2 := congrFun (tangentCoords_dualRestrict (z := z) χ h h0 hy') i
    simp only [Function.comp_apply] at h1 h2
    rw [← h1, ← h2, h_eq]
  exact (IsEtaleChart.existsUnique_tangentCoords_eq hz h0
    (isSqZeroExt_fstHom (R := C) (M := C)) (tangentCoords z y)
    (fun k ↦ IsEtaleChart.map_tangentCoords_eq_zero (z := z) h0 hy k)).unique
    ⟨hy, rfl⟩ ⟨hy', h_coords⟩

end New.Arakelov
