import New.Colmez.PicardLineFromTensor
import New.Colmez.CartierCharacterParameter

/-! # The dual coordinate algebra and Picard pullback after affine base change -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New New.Variety Module Algebra.TensorProduct
open scoped Classical TensorProduct
namespace ERH.Colmez

variable {R B T : Type} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]
  {A : Over (Spec (of R))} [IsAbelianScheme A]
variable {C : CommAlgCat T} {i : specOver T C ⟶ (Over.pullback (specMap (algebraMap R T))).obj A}
  {j : specOver R B ⟶ A} {k : (Over.map (specMap (algebraMap R T))).obj (specOver T C) ⟶ specOver R B}
  (sq : IsPullback k.left (specOver T C).hom (specOver R B).hom (specMap (algebraMap R T)))
  (proj : k ≫ j = pbFlat (specMap (algebraMap R T)) i)

/-- Ring of functions on the base-changed kernel in its tensor coordinates. -/
def kernelSectionEquiv : B ⊗[R] T ≃+* Γ((specOver T C).left, ⊤) :=
  ((Scheme.ΓSpecIso (of (B ⊗[R] T))).symm ≪≫
    Scheme.Γ.mapIso (sq.isoPullback ≪≫ pullbackSpecIso R B T).op).commRingCatIsoToRingEquiv

include proj in
/-- Reading a schematic character in tensor coordinates recovers its character
law on every affine point with its specified map from the parameter ring. -/
theorem kernelTensor_of_sectionCharacter (χ : kernelCharacters i) :
    IsKernelEvaluationTensor j ((kernelSectionEquiv sq).symm χ.val.val) := by
  let w := (kernelSectionEquiv sq).symm χ.val.val
  have exactSection : kernelSectionEquiv sq w = χ.val.val := (kernelSectionEquiv sq).apply_symm_apply _
  refine ⟨χ.val.isUnit.map (kernelSectionEquiv sq).symm,?_⟩
  intro U _ _ a b c t eq
  let W := Over.mk (specMap t.toRingHom)
  let hbase : (Over.map (specMap (algebraMap R T))).obj W ⟶ specOver R U := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ specMap (algebraMap R U) = specMap t.toRingHom ≫ (specMap (algebraMap R T))
    exact (Category.id_comp _).trans (specOver.map t).w.symm)
  have compat (a : B →ₐ[R] U) : (specOver.map a).left ≫ (specOver R B).hom = W.hom ≫ (specMap (algebraMap R T)) :=
    (specOver.map a).w.trans (specOver.map t).w.symm
  let pt (a : B →ₐ[R] U) : W ⟶ specOver T C :=
    Over.homMk (sq.lift (specOver.map a).left W.hom (compat a)) (sq.lift_snd _ _ _)
  have first (a : B →ₐ[R] U) : (pt a).left ≫ k.left = (specOver.map a).left := sq.lift_fst _ _ _
  have image (a : B →ₐ[R] U) : pbFlat (specMap (algebraMap R T)) (pt a ≫ i) = hbase ≫ specOver.map a ≫ j := by
    have hp : (Over.map (specMap (algebraMap R T))).map (pt a) ≫ k = hbase ≫ specOver.map a := Over.OverMorphism.ext (by
      simpa only [Over.comp_left,Over.map_map_left,hbase,Over.homMk_left,Category.id_comp] using first a)
    rw [← Category.assoc,← hp,Category.assoc,proj]
    rfl
  have sum : pt c ≫ i = pt a ≫ i + pt b ≫ i := pbFlat_injective (specMap (algebraMap R T)) (by
    rw [pbFlat_add,image,image,image,eq,comp_add])
  have read (a : B →ₐ[R] U) : PointFn.ofSection χ.val.val (of U) (pt a).left = productMap a t w := by
    rw [← exactSection]
    exact read_tensorSection _ _ sq _ (of U) _ a t (first a) (pt a).w
  have sections : (pt c).left.appTop χ.val.val = (pt a).left.appTop χ.val.val * (pt b).left.appTop χ.val.val :=
    congrArg Units.val (χ.property (pt a) (pt b) (pt c) sum)
  have law := congrArg (fun x : Γ(W.left, ⊤) ↦ PointFn.ofSection x (of U) (𝟙 _)) sections
  simpa only [map_mul,Pi.mul_apply,PointFn.ofSection_appTop,Category.id_comp,read] using law

include proj in
/-- Tensor characters and schematic characters are the same, with the actual
function on the kernel specified for the equivalence. -/
def kernelTensorCharacterEquiv : {v : B ⊗[R] T // IsKernelEvaluationTensor j v} ≃ kernelCharacters i where
  toFun v := ⟨(v.property.1.map (kernelSectionEquiv sq)).unit, fun x y t eq ↦ Units.ext
    (kernelTensor_section_law sq proj v.property x y t eq)⟩
  invFun χ := ⟨_,kernelTensor_of_sectionCharacter sq proj χ⟩
  left_inv v := Subtype.ext ((kernelSectionEquiv sq).symm_apply_apply v.val)
  right_inv χ := Subtype.ext (Units.ext ((kernelSectionEquiv sq).apply_symm_apply χ.val.val))

variable {Y : Over (Spec (of R))} [IsAbelianScheme Y] {f : A ⟶ Y} [IsIsogeny f]
  {D : Type} [CommRing D] [Algebra R D] {ι : Type} [Fintype ι]
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j) (b : Basis ι R B)

/-- On every affine base the points of the dual algebra label exactly the
pullback-trivial classes. Each label evaluates its actual pullback frame through
the specialization of the same universal tensor. -/
def HasRelativePicardParameter (f : A ⟶ Y) (j : specOver R B ⟶ A) (w : B ⊗[R] D) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T], let β := specMap (algebraMap R T)
    let F := Over.pullback β
    ∃ (C : CommAlgCat T) (i : specOver T C ⟶ F.obj A)
      (k : (Over.map β).obj (specOver T C) ⟶ specOver R B)
      (sq : IsPullback k.left (specOver T C).hom (specOver R B).hom β)
      (e : (D →ₐ[R] T) ≃ (Pic.pull (F.map f).left).ker),
      IsFiniteKernelRing (F.map f) C i ∧ k ≫ j = pbFlat β i ∧
      ∀ (g : D →ₐ[R] T) {n : Type} (L : LineBundle (F.obj Y).left n) (u : n → PointFn (F.obj A).left),
        L.picClass = (e g).val → (L.pull (F.map f).left).IsFrame u →
        IsKernelFrameMultiplier (F.map f) i L u
          (kernelSectionEquiv sq (Algebra.TensorProduct.map (AlgHom.id R B) g w))

include b ker in
theorem hasRelativePicardParameter (E : D ≃ₗ[R] Module.Dual R B) {w : B ⊗[R] D}
    (pw : dualTensorHom R B B (E.toLinearMap.rTensor B (TensorProduct.comm R B D w)) = LinearMap.id)
    (hw : IsKernelEvaluationTensor j w) : HasRelativePicardParameter f j w := by
  intro T _ _ β F
  have := isIsogeny_pullback (f := f) β
  obtain ⟨C,i,k,kernel,sq,proj,_⟩ := exists_kernelMultiplier_baseChange ker β
  obtain ⟨pic,act⟩ := exists_picardKernel_schematicCharacterEquiv kernel
  let char := kernelTensorCharacterEquiv sq proj
  let tensor := Equiv.ofBijective _ (kernelCharacterParameter_bijective (T := T) b ker E pw hw)
  let e := (tensor.trans char).trans pic.symm.toEquiv
  refine ⟨C,i,k,sq,e,kernel,proj,?_⟩
  intro g n L u cls frame
  have h := act (e g) L u cls frame
  have id : pic (e g) = char (tensor g) := pic.apply_symm_apply _
  rw [id] at h
  exact h

end ERH.Colmez
