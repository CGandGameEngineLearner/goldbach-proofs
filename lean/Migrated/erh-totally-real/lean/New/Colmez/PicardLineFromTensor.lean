import New.Colmez.PicardKernelBaseChange
import New.Colmez.AffineKernelTensor

/-! # A line bundle on the isogeny target over the dual coordinate algebra -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New New.Variety Algebra.TensorProduct
open scoped Classical TensorProduct
namespace ERH.Colmez

variable {R B D : Type} [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]

/-- Read a section on a product of affine schemes in the two specified coordinates. -/
theorem read_tensorSection {C : Scheme} (l : C ⟶ Spec (of B)) (t : C ⟶ Spec (of D))
    (sq : IsPullback l t (specMap (algebraMap R B)) (specMap (algebraMap R D)))
    (w : B ⊗[R] D) (U : CommRingCat) [Algebra R U] (z : Spec U ⟶ C)
    (a : B →ₐ[R] U) (δ : D →ₐ[R] U) (ha : z ≫ l = specMap a.toRingHom) (hδ : z ≫ t = specMap δ.toRingHom) :
    let e := sq.isoPullback ≪≫ pullbackSpecIso R B D
    PointFn.ofSection (e.hom.appTop ((Scheme.ΓSpecIso (of (B ⊗[R] D))).inv w)) U z =
      productMap a δ w := by
  intro e
  have lift : z ≫ e.hom = specMap (productMap a δ).toRingHom := by
    apply (cancel_mono (pullbackSpecIso R B D).inv).mp
    apply pullback.hom_ext
    · simp [e,Category.assoc,← Spec.map_comp,ha]
      exact congrArg (fun g : B →ₐ[R] U ↦ specMap g.toRingHom) (productMap_left a δ).symm
    · simp [e,Category.assoc,← Spec.map_comp,hδ]
      exact congrArg (fun g : D →ₐ[R] U ↦ specMap g.toRingHom) (productMap_right a δ).symm
  rw [PointFn.ofSection_appTop,lift]
  exact PointFn.ofSection_ΓSpecIso_inv _ _

variable {A Y : Over (Spec (of R))} [IsAbelianScheme A] [IsAbelianScheme Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)

variable {C : CommAlgCat D}
  {i : specOver D C ⟶ (Over.pullback (specMap (algebraMap R D))).obj A}
  {k : (Over.map (specMap (algebraMap R D))).obj (specOver D C) ⟶ specOver R B}

/-- Multiplicativity of the tensor in sections on the Cartesian kernel. -/
theorem kernelTensor_section_law
    (sq : IsPullback k.left (specOver D C).hom (specOver R B).hom (specMap (algebraMap R D)))
    (proj : k ≫ j = pbFlat _ i) {w : B ⊗[R] D} (hw : IsKernelEvaluationTensor j w)
    {W : Over (Spec (of D))} (v v' t : W ⟶ specOver D C) (eq : t ≫ i = v ≫ i + v' ≫ i) :
    let e := sq.isoPullback ≪≫ pullbackSpecIso R B D
    let r := e.hom.appTop ((Scheme.ΓSpecIso (of (B ⊗[R] D))).inv w)
    t.left.appTop r = v.left.appTop r * v'.left.appTop r := by
  intro e r
  let b := specMap (algebraMap R D)
  apply PointFn.section_ext_of_points
  intro U z _
  let s := z ≫ W.hom
  let : Algebra R U := (Spec.preimage (s ≫ b)).hom.toAlgebra
  let zz : specOver R U ⟶ (Over.map b).obj W := Over.homMk z (by
    change z ≫ W.hom ≫ b = _
    rw [← Category.assoc]
    exact (Spec.map_preimage _).symm)
  let base : specOver R U ⟶ specOver R D := Over.homMk s (Spec.map_preimage _).symm
  obtain ⟨δ,hδ⟩ := specOver.map_bijective.surjective base
  let pt (g : W ⟶ specOver D C) := zz ≫ (Over.map b).map g ≫ k
  obtain ⟨a,ha⟩ := specOver.map_bijective.surjective (pt v)
  obtain ⟨a',ha'⟩ := specOver.map_bijective.surjective (pt v')
  obtain ⟨c,hc⟩ := specOver.map_bijective.surjective (pt t)
  have read {g : W ⟶ specOver D C} {x : B →ₐ[R] U} (hx : specOver.map x = pt g) :
      PointFn.ofSection (g.left.appTop r) U z = productMap x δ w := by
    rw [PointFn.ofSection_appTop]
    apply read_tensorSection _ _ sq _ U _ x δ
    · change (z ≫ g.left) ≫ k.left = _
      have hp := congrArg Over.Hom.left hx.symm
      change z ≫ g.left ≫ k.left = specMap x.toRingHom at hp
      exact (Category.assoc _ _ _).trans hp
    · rw [Category.assoc,Over.w]
      exact congrArg Over.Hom.left hδ.symm
  have image (g : W ⟶ specOver D C) : pt g ≫ j = zz ≫ pbFlat b (g ≫ i) := by
    simp only [pt,b,Category.assoc,proj,pbFlat,Functor.map_comp]
  have sum : specOver.map c ≫ j = specOver.map a ≫ j + specOver.map a' ≫ j := by
    rw [hc,ha,ha',image,image,image,eq,pbFlat_add,comp_add]
  rw [map_mul,Pi.mul_apply,Pi.mul_apply,read hc,read ha,read ha']
  exact hw.2 U a a' c δ sum

/-- The evaluation tensor is the translation multiplier of a line on the
base change of the isogeny target to the parameter algebra. -/
def HasPicardEvaluationLine (f : A ⟶ Y) (j : specOver R B ⟶ A) (w : B ⊗[R] D) : Prop :=
    let b := specMap (algebraMap R D)
    let F := Over.pullback b
    ∃ (C : CommAlgCat D) (i : specOver D C ⟶ F.obj A)
      (k : (Over.map b).obj (specOver D C) ⟶ specOver R B)
      (sq : IsPullback k.left (specOver D C).hom (specOver R B).hom b)
      (ι : Type) (L : LineBundle (F.obj Y).left ι) (u : ι → PointFn (F.obj A).left),
      IsFiniteKernelRing (F.map f) C i ∧ k ≫ j = pbFlat b i ∧
      (L.pull (F.map f).left).IsFrame u ∧ IsKernelFrameMultiplier (F.map f) i L u
        ((sq.isoPullback ≪≫ pullbackSpecIso R B D).hom.appTop ((Scheme.ΓSpecIso (of (B ⊗[R] D))).inv w))

include ker in
/-- Descent along the base-changed isogeny constructs the parameterized line. -/
theorem exists_picardLine_of_evaluationTensor {w : B ⊗[R] D} (hw : IsKernelEvaluationTensor j w) :
    HasPicardEvaluationLine f j w := by
  unfold HasPicardEvaluationLine
  intro b F
  have := isIsogeny_pullback (f := f) b
  obtain ⟨C,i,k,hC,sq,proj,_⟩ := exists_kernelMultiplier_baseChange ker b
  let e := sq.isoPullback ≪≫ pullbackSpecIso R B D
  let r := e.hom.appTop ((Scheme.ΓSpecIso (of (B ⊗[R] D))).inv w)
  have unit : IsUnit r := (hw.1.map (Scheme.ΓSpecIso (of (B ⊗[R] D))).inv.hom).map e.hom.appTop.hom
  obtain ⟨ι,L,u,hu,hm⟩ := exists_line_of_kernelCharacter hC r unit (kernelTensor_section_law sq proj hw)
  exact ⟨C,i,k,sq,ι,L,u,hC,proj,hu,hm⟩

end ERH.Colmez
