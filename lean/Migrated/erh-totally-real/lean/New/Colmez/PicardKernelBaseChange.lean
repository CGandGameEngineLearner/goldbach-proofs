import New.Colmez.PicardKernelCharacters
import New.Derivatives.Vacuum.IdempotentKernelBaseChange

/-! # Base change of the Picard kernel character along any map of affine schemes -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat New New.Variety
open scoped Classical
namespace ERH.Colmez

variable {R B T : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing T]
  {A Y : Over (Spec (of R))} [IsAbelianScheme A] [IsAbelianScheme Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)
  (b : Spec (of T) ⟶ Spec (of R))


/-- The canonical pullback of the isogeny along an arbitrary affine base map
is again a finite, flat, surjective homomorphism. -/
theorem isIsogeny_pullback : IsIsogeny ((Over.pullback b).map f) := by
  have hA := (isGroupBaseChange_counit (O := ℤ) (A := A) b).isPullback
  have hY := (isGroupBaseChange_counit (O := ℤ) (A := Y) b).isPullback
  have sq : ((Over.pullback b).map f).left ≫ ((Over.mapPullbackAdj b).counit.app Y).left = ((Over.mapPullbackAdj b).counit.app A).left ≫ f.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj b).counit.naturality f)
  have h : IsPullback ((Over.mapPullbackAdj b).counit.app A).left ((Over.pullback b).map f).left f.left ((Over.mapPullbackAdj b).counit.app Y).left := by
    rw [← f.w] at hA
    apply IsPullback.of_bot _ sq.symm hY
    simpa only [Over.w] using hA
  have add : IsAdditive ((Over.pullback b).map f) := isAdditive_of_universal (add_comp_pullback_map b f _ _)
  have : IsFinite ((Over.pullback b).map f).left := MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance
  have : Flat ((Over.pullback b).map f).left := MorphismProperty.of_isPullback (P := @Flat) h inferInstance
  have : Surjective ((Over.pullback b).map f).left := MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  exact {}

omit [IsAbelianScheme A] [IsIsogeny f] in
include ker in
/-- The affine kernel obtained on the new base represents the fibre product of
the original kernel with that base, for the very projection used on characters. -/
theorem isPullback_kernelProjection {C : CommAlgCat T} {i : specOver T C ⟶ (Over.pullback b).obj A}
    (hC : IsFiniteKernelRing ((Over.pullback b).map f) C i)
    {k : (Over.map b).obj (specOver T C) ⟶ specOver R B} (hk : k ≫ j = pbFlat b i) :
    IsPullback k.left (specOver T C).hom (specOver R B).hom b := by
  let l := ((Over.mapPullbackAdj b).homEquiv _ _) k
  have hl : pbFlat b l = k := by
    change ((Over.map b).map l) ≫ (Over.mapPullbackAdj b).counit.app _ = k
    simpa only [Adjunction.homEquiv_counit] using
      ((Over.mapPullbackAdj b).homEquiv _ _).symm_apply_apply k
  have hi : l ≫ (Over.pullback b).map j = i := pbFlat_injective b (by rw [pbFlat_comp_map,hl,hk])
  have zero : (Over.pullback b).map j ≫ (Over.pullback b).map f = 0 := by
    apply pbFlat_injective b
    rw [pbFlat_comp_map]
    have read : pbFlat b ((Over.pullback b).map j) =
        (Over.mapPullbackAdj b).counit.app _ ≫ j := (Over.mapPullbackAdj b).counit.naturality j
    rw [read,Category.assoc,ker.comp_eq_zero,comp_zero]
    exact ((isGroupBaseChange_counit (O := ℤ) (A := Y) b).pointEquiv.map_zero).symm
  obtain ⟨v,hv⟩ := hC.exists_comp_eq _ zero
  have := ker.isClosedImmersion
  have := hC.isClosedImmersion
  have := Over.mono_of_mono_left j
  have := Over.mono_of_mono_left i
  have : IsIso l := ⟨⟨v,(cancel_mono i).mp (by rw [Category.assoc,hv,hi,Category.id_comp]),
    (cancel_mono ((Over.pullback b).map j)).mp (by rw [Category.assoc,hi,hv,Category.id_comp])⟩⟩
  exact IsPullback.of_iso_pullback ⟨k.w⟩ ((Over.forget _).mapIso (asIso l))
    (congrArg Over.Hom.left hl) l.w

include ker in
/-- The new schematic kernel maps to the original one. Every frame multiplier pulls
back along that same map, without a flatness or reducedness restriction on the base. -/
theorem exists_kernelMultiplier_baseChange :
    ∃ (C : CommAlgCat T) (i : specOver T C ⟶ (Over.pullback b).obj A)
      (k : (Over.map b).obj (specOver T C) ⟶ specOver R B),
      IsFiniteKernelRing ((Over.pullback b).map f) C i ∧ IsPullback k.left (specOver T C).hom (specOver R B).hom b ∧ k ≫ j = pbFlat b i ∧
      ∀ {ι : Type} (L : LineBundle Y.left ι) (u : ι → PointFn A.left)
        (r : Γ((specOver R B).left, ⊤)),
        (L.pull f.left).IsFrame u → IsKernelFrameMultiplier f j L u r →
        ((L.pull ((Over.mapPullbackAdj b).counit.app Y).left).pull ((Over.pullback b).map f).left).IsFrame (fun a ↦ (u a).pull ((Over.mapPullbackAdj b).counit.app A).left) ∧
        IsKernelFrameMultiplier ((Over.pullback b).map f) i (L.pull ((Over.mapPullbackAdj b).counit.app Y).left) (fun a ↦ (u a).pull ((Over.mapPullbackAdj b).counit.app A).left)
          (k.left.appTop r) := by
  have := isIsogeny_pullback (f := f) b
  obtain ⟨C,i,hC⟩ := exists_finite_kernel_ring (f := (Over.pullback b).map f) inferInstance
  have killed : pbFlat b i ≫ f = 0 := by
    rw [← pbFlat_comp_map,hC.comp_eq_zero]
    exact ((isGroupBaseChange_counit (O := ℤ) (A := Y) b).pointEquiv).map_zero
  obtain ⟨k,hk⟩ := ker.exists_comp_eq _ killed
  refine ⟨C,i,k,hC,isPullback_kernelProjection ker b hC hk,hk,?_⟩
  intro ι L u r hu hr
  have sq : ((Over.pullback b).map f).left ≫ ((Over.mapPullbackAdj b).counit.app Y).left = ((Over.mapPullbackAdj b).counit.app A).left ≫ f.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj b).counit.naturality f)
  refine ⟨?_,?_⟩
  · rw [← LineBundle.pull_comp,sq,LineBundle.pull_comp]
    exact hu.pull ((Over.mapPullbackAdj b).counit.app A).left
  · intro V s x v a ha
    let v' := (Over.map b).map v ≫ k
    have hv : pbFlat b (v ≫ i) = v' ≫ j := by simp only [v',Category.assoc,hk,pbFlat,Functor.map_comp]
    have hx : pbFlat b (x + v ≫ i) = pbFlat b x + v' ≫ j := by rw [pbFlat_add,hv]
    have mem : LandsIn (pbFlat b x ≫ f).left (L.opens a) := by
      change LandsIn ((x.left ≫ ((Over.mapPullbackAdj b).counit.app A).left) ≫ f.left) (L.opens a)
      rw [Category.assoc,← sq,← Category.assoc]
      exact ha
    have act := hr V (s ≫ b) (pbFlat b x) v' a mem
    rw [← hx] at act
    simpa only [PointFn.pull,PointFn.ofSection_appTop,pbFlat,v',Over.comp_left,Over.map_map_left] using act

/-- Restriction of pullback-trivial Picard classes along an affine base map. -/
def picardKernelRestriction (f : A ⟶ Y) :
    (Pic.pull f.left).ker →+ (Pic.pull ((Over.pullback b).map f).left).ker := by
  let g := (Pic.pull ((Over.mapPullbackAdj b).counit.app Y).left).comp (Pic.pull f.left).ker.subtype
  refine g.codRestrict _ (fun x ↦ ?_)
  have sq : ((Over.pullback b).map f).left ≫ ((Over.mapPullbackAdj b).counit.app Y).left =
      ((Over.mapPullbackAdj b).counit.app A).left ≫ f.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj b).counit.naturality f)
  change Pic.pull _ (Pic.pull _ x.val) = 0
  rw [← Pic.pull_comp,sq,Pic.pull_comp,show Pic.pull f.left x.val = 0 from x.property,map_zero]

/-- The Picard kernel after every affine base change is the full group of characters
of the fibre product of the kernel with the new base. Restriction of a line class
pulls its character function back along the kernel projection. -/
def HasPicardKernelBaseChange (j : specOver R B ⟶ A) (f : A ⟶ Y) : Prop :=
  ∀ {T : Type} [CommRing T] (b : Spec (of T) ⟶ Spec (of R)),
    ∃ (C : CommAlgCat T) (i : specOver T C ⟶ (Over.pullback b).obj A)
      (k : (Over.map b).obj (specOver T C) ⟶ specOver R B)
      (e : (Pic.pull ((Over.pullback b).map f).left).ker ≃+ Additive (kernelCharacters i)),
      IsFiniteKernelRing ((Over.pullback b).map f) C i ∧
      IsPullback k.left (specOver T C).hom (specOver R B).hom b ∧ k ≫ j = pbFlat b i ∧
      ∀ (x : (Pic.pull f.left).ker) {ι : Type} (L : LineBundle Y.left ι) (u : ι → PointFn A.left)
        (r : Γ((specOver R B).left, ⊤)), L.picClass = x.val → (L.pull f.left).IsFrame u →
        IsKernelFrameMultiplier f j L u r → (e (picardKernelRestriction b f x)).toMul.val.val = k.left.appTop r

include ker in
/-- Descent and restriction commute for the actual schematic characters. -/
theorem hasPicardKernelBaseChange : HasPicardKernelBaseChange j f := by
  intro T _ b
  have := isIsogeny_pullback (f := f) b
  obtain ⟨C,i,k,hC,sq,proj,spec⟩ := exists_kernelMultiplier_baseChange ker b
  obtain ⟨e,act⟩ := exists_picardKernel_schematicCharacterEquiv hC
  refine ⟨C,i,k,e,hC,sq,proj,?_⟩
  intro x ι L u r cls hu hr
  let p := ((Over.mapPullbackAdj b).counit.app Y).left
  let w a := (u a).pull ((Over.mapPullbackAdj b).counit.app A).left
  obtain ⟨hw,hm⟩ := spec L u r hu hr
  have hc : (L.pull p).picClass = (picardKernelRestriction b f x).val := congrArg (Pic.pull p) cls
  exact kernelMultiplier_eq_of_picClass_eq hC hw hw (act _ (L.pull p) w hc hw) hm rfl

end ERH.Colmez
