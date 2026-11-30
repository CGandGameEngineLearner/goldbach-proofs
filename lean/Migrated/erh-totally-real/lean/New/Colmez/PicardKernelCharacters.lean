import New.Colmez.SchematicKernelCharacters

/-! # The Picard pullback kernel and the characters of a schematic isogeny kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat New New.Variety
open scoped Classical
namespace ERH.Colmez

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {A Y : Over (Spec (of R))} [IsAbelianScheme A] [AddObj Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)

include ker in
/-- Over an affine base, pullback-trivial line bundles correspond to all group
characters of the represented kernel. The correspondence is characterized on every
affine test and every frame, including over rings with nilpotents. -/
theorem exists_picardKernel_schematicCharacterEquiv [LocallyOfFiniteType Y.hom] :
    ∃ e : (Pic.pull f.left).ker ≃+ Additive (kernelCharacters j),
      ∀ (x : (Pic.pull f.left).ker) {ι : Type} (L : LineBundle Y.left ι) (u : ι → PointFn A.left),
        L.picClass = x.val → (L.pull f.left).IsFrame u →
        IsKernelFrameMultiplier f j L u (e x).toMul.val.val := by
  let W (x : (Pic.pull f.left).ker) (c : Additive (kernelCharacters j)) :=
    ∃ (ι : Type) (L : LineBundle Y.left ι) (u : ι → PointFn A.left),
      L.picClass = x.val ∧ (L.pull f.left).IsFrame u ∧ IsKernelFrameMultiplier f j L u c.toMul.val.val
  have onFrame {ι : Type} (L : LineBundle Y.left ι) (u : ι → PointFn A.left) (hu : (L.pull f.left).IsFrame u) :
      ∃ c : Additive (kernelCharacters j), IsKernelFrameMultiplier f j L u c.toMul.val.val := by
    obtain ⟨r,h⟩ := exists_kernelFrameMultiplier f j L hu ker.comp_eq_zero
    let unit := (isUnit_kernelFrameMultiplier ker hu h).unit
    have mem : IsSchematicCharacter j unit := by
      intro T a b t eq
      exact Units.ext (kernelFrameMultiplier_character ker hu h a b t eq)
    exact ⟨Additive.ofMul ⟨unit,mem⟩,h⟩
  have existsW (x) : ∃ c, W x c := by
    obtain ⟨ι,L,hL⟩ := Pic.exists_picClass_eq x.val
    have trivial : (L.pull f.left).picClass = 0 := by
      rw [← Pic.pull_picClass,hL]
      exact x.property
    obtain ⟨u,hu⟩ := (L.pull f.left).exists_isFrame_of_picClass_eq_zero trivial
    obtain ⟨c,hc⟩ := onFrame L u hu
    exact ⟨c,ι,L,u,hL,hu,hc⟩
  let e x := (existsW x).choose
  have he x : W x (e x) := (existsW x).choose_spec
  have cmp {x y c d} (hx : W x c) (hy : W y d) : c = d ↔ x = y := by
    obtain ⟨_,L,u,hL,hu,lu⟩ := hx
    obtain ⟨_,M,v,hM,hv,mv⟩ := hy
    constructor
    · rintro rfl
      exact Subtype.ext (hL.symm.trans ((picClass_eq_of_eq_kernelMultiplier ker hu hv lu mv).trans hM))
    · rintro rfl
      exact congrArg Additive.ofMul (Subtype.ext (Units.ext
        (kernelMultiplier_eq_of_picClass_eq ker hu hv lu mv (hL.trans hM.symm))))
  have add (x y) : W (x + y) (e x + e y) := by
    obtain ⟨ι,L,u,hL,hu,lu⟩ := he x
    obtain ⟨κ,M,v,hM,hv,mv⟩ := he y
    let w (i : ι × κ) : PointFn A.left := fun T z ↦ u i.1 T z * v i.2 T z
    refine ⟨ι × κ,L.mul M,w,by rw [LineBundle.picClass_mul,hL,hM]; rfl,hu.mul hv,?_⟩
    intro T s z b i hi
    obtain ⟨hl,hm⟩ : LandsIn (z ≫ f).left (L.opens i.1) ∧ LandsIn (z ≫ f).left (M.opens i.2) := landsIn_inf.mp hi
    change u i.1 T _ * v i.2 T _ =
      PointFn.ofSection ((e x).toMul.val.val * (e y).toMul.val.val) T b.left * (u i.1 T _ * v i.2 T _)
    rw [lu T s z b i.1 hl,mv T s z b i.2 hm]
    simp only [PointFn.ofSection_eq (New.landsIn_top (t := b.left)),map_mul]
    ring
  let E : (Pic.pull f.left).ker →+ Additive (kernelCharacters j) :=
    AddMonoidHom.mk' e (fun x y ↦ (cmp (he (x+y)) (add x y)).mpr rfl)
  have onto (c : Additive (kernelCharacters j)) : ∃ x, E x = c := by
    obtain ⟨ι,L,u,hu,hm⟩ := exists_line_of_kernelCharacter ker c.toMul.val.val c.toMul.val.isUnit
      (fun a b t eq ↦ congrArg Units.val (c.toMul.property a b t eq))
    have trivial : (LineBundle.one : LineBundle A.left Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    let x : (Pic.pull f.left).ker := ⟨L.picClass, by
      change (L.pull f.left).picClass = 0
      rw [← LineBundle.picClass_one]
      exact LineBundle.picClass_eq_iff.2 ⟨_,hu.mul trivial.inv⟩⟩
    exact ⟨x,(cmp (he x) (show W x c from ⟨ι,L,u,rfl,hu,hm⟩)).mpr rfl⟩
  refine ⟨AddEquiv.ofBijective E ⟨fun x y h ↦ (cmp (he x) (he y)).mp h,onto⟩,?_⟩
  intro x ι L u hL hu
  obtain ⟨c,hc⟩ := onFrame L u hu
  have eq := (cmp (he x) (show W x c from ⟨ι,L,u,hL,hu,hc⟩)).mpr rfl
  change IsKernelFrameMultiplier f j L u (e x).toMul.val.val
  rwa [eq]

end ERH.Colmez
