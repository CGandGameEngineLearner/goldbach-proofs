import New.Colmez.RelativePicardKernel

/-! # Pullback of the Picard evaluation line to an affine parameter -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New New.Variety Module Algebra.TensorProduct
open scoped Classical TensorProduct
namespace ERH.Colmez

section Comparison
variable {S U V : Scheme} (a : U ⟶ S) (b : V ⟶ S) (c : U ⟶ V) (hc : c ≫ b = a)

private abbrev proj (b : V ⟶ S) (X : Over S) := ((Over.mapPullbackAdj b).counit.app X).left

/-- The morphism of direct base changes over a morphism of parameter schemes. -/
def picardParameterMap (X : Over S) :
    ((Over.pullback a).obj X).left ⟶ ((Over.pullback b).obj X).left :=
  pullback.lift (proj a X) (((Over.pullback a).obj X).hom ≫ c) (by
    rw [Category.assoc,hc]
    exact (pullback.condition (f := X.hom) (g := a)))

@[reassoc] private theorem parameterMap_fst (X : Over S) :
    picardParameterMap a b c hc X ≫ proj b X = proj a X := pullback.lift_fst ..
@[reassoc] private theorem parameterMap_snd (X : Over S) :
    picardParameterMap a b c hc X ≫ ((Over.pullback b).obj X).hom =
      ((Over.pullback a).obj X).hom ≫ c := pullback.lift_snd ..

private lemma baseChange_naturality {X Y : Over S} (f : X ⟶ Y) :
    ((Over.pullback a).map f).left ≫ proj a Y = proj a X ≫ f.left :=
  congrArg Over.Hom.left ((Over.mapPullbackAdj a).counit.naturality f)

private theorem parameterMap_naturality {X Y : Over S} (f : X ⟶ Y) :
    ((Over.pullback a).map f).left ≫ picardParameterMap a b c hc Y =
      picardParameterMap a b c hc X ≫ ((Over.pullback b).map f).left := by
  apply pullback.hom_ext
  · change _ ≫ proj b Y = _ ≫ proj b Y
    simp only [Category.assoc,parameterMap_fst,baseChange_naturality,parameterMap_fst_assoc]
  · change _ ≫ ((Over.pullback b).obj Y).hom = _ ≫ ((Over.pullback b).obj Y).hom
    simp only [Category.assoc,parameterMap_snd,Over.w_assoc,Over.w]

private def parameterPoint {W : Over U} {X : Over S} (x : W ⟶ (Over.pullback a).obj X) :
    (Over.map c).obj W ⟶ (Over.pullback b).obj X :=
  Over.homMk (x.left ≫ picardParameterMap a b c hc X) (by
    rw [Category.assoc,parameterMap_snd,Over.w_assoc]; rfl)

private theorem parameterPoint_add {W : Over U} {X : Over S} [AddObj X]
    (x y : W ⟶ (Over.pullback a).obj X) :
    parameterPoint a b c hc (x + y) = parameterPoint a b c hc x + parameterPoint a b c hc y := by
  let t : (Over.map b).obj ((Over.map c).obj W) ⟶ (Over.map a).obj W :=
    Over.homMk (𝟙 _) (by simp [Category.assoc,hc])
  have comp (x : W ⟶ (Over.pullback a).obj X) :
      pbFlat b (parameterPoint a b c hc x) = t ≫ pbFlat a x := Over.OverMorphism.ext (by
    change (x.left ≫ picardParameterMap a b c hc X) ≫ proj b X = 𝟙 _ ≫ x.left ≫ proj a X
    rw [Category.assoc,parameterMap_fst,Category.id_comp])
  apply pbFlat_injective b
  rw [pbFlat_add,comp,comp,comp,pbFlat_add,comp_add]

end Comparison

variable {R B D T : Type} [CommRing R] [CommRing B] [CommRing D] [CommRing T]
  [Algebra R B] [Algebra R D] [Algebra R T] (g : D →ₐ[R] T)

private abbrev base (R T : Type) [CommRing R] [CommRing T] [Algebra R T] := specMap (algebraMap R T)
private abbrev along (g : D →ₐ[R] T) := specMap g.toRingHom

variable {C : CommAlgCat D} {C' : CommAlgCat T}
  {k : (Over.map (base R D)).obj (specOver D C) ⟶ specOver R B}
  {k' : (Over.map (base R T)).obj (specOver T C') ⟶ specOver R B}
  (sq : IsPullback k.left (specOver D C).hom (specOver R B).hom (base R D))
  (sq' : IsPullback k'.left (specOver T C').hom (specOver R B).hom (base R T))

private def kernelParameterMap : (specOver T C').left ⟶ (specOver D C).left :=
  sq.lift k'.left ((specOver T C').hom ≫ along g)
    (sq'.w.trans (by rw [Category.assoc]; exact congrArg ((specOver T C').hom ≫ ·) (specOver.map g).w.symm))

private theorem tensorMap_read {V : Type} [CommRing V] [Algebra R V] (u : B →ₐ[R] V) (t : T →ₐ[R] V)
    (w : B ⊗[R] D) :
    productMap u t (Algebra.TensorProduct.map (AlgHom.id R B) g w) = productMap u (t.comp g) w := by
  induction w using TensorProduct.inductionOn with
  | tmul b d => simp [productMap_apply_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

private theorem section_specialize (w : B ⊗[R] D) :
    (kernelParameterMap g sq sq').appTop (kernelSectionEquiv sq w) =
      kernelSectionEquiv sq' (Algebra.TensorProduct.map (AlgHom.id R B) g w) := by
  apply PointFn.section_ext_of_points
  intro U z _
  let s := z ≫ (specOver T C').hom
  let : Algebra R U := (Spec.preimage (s ≫ base R T)).hom.toAlgebra
  let tpt : specOver R U ⟶ specOver R T := Over.homMk s (Spec.map_preimage _).symm
  let kpt : specOver R U ⟶ specOver R B := Over.homMk (z ≫ k'.left) (by
    rw [Category.assoc,sq'.w,← Category.assoc]
    exact (Spec.map_preimage _).symm)
  obtain ⟨t,ht⟩ := specOver.map_bijective.surjective tpt
  obtain ⟨u,hu⟩ := specOver.map_bijective.surjective kpt
  have hz : z ≫ k'.left = specMap u.toRingHom := congrArg Over.Hom.left hu.symm
  have ht' : s = specMap t.toRingHom := congrArg Over.Hom.left ht.symm
  rw [PointFn.ofSection_appTop]
  change PointFn.ofSection _ U _ = PointFn.ofSection _ U z
  have right (v : B ⊗[R] T) : PointFn.ofSection (kernelSectionEquiv sq' v) U z = productMap u t v :=
    read_tensorSection _ _ sq' v U z u t hz ht'
  rw [right,tensorMap_read]
  apply read_tensorSection _ _ sq _ U _ u (t.comp g)
  · rw [Category.assoc]; exact (congrArg (z ≫ ·) (sq.lift_fst ..)).trans hz
  · rw [Category.assoc]; change z ≫ (kernelParameterMap g sq sq' ≫ (specOver D C).hom) = _
    rw [show kernelParameterMap g sq sq' ≫ (specOver D C).hom = (specOver T C').hom ≫ along g from sq.lift_snd ..,
      ← Category.assoc,show z ≫ (specOver T C').hom = s from rfl,ht']
    exact congrArg Over.Hom.left (specOver.map_comp g t)


variable {A Y : Over (Spec (of R))} [IsAbelianScheme A] [IsAbelianScheme Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  {i : specOver D C ⟶ (Over.pullback (base R D)).obj A}
  {i' : specOver T C' ⟶ (Over.pullback (base R T)).obj A}
  (projD : k ≫ j = pbFlat _ i) (projT : k' ≫ j = pbFlat _ i')
  {ι : Type} {L : LineBundle ((Over.pullback (base R D)).obj Y).left ι}
  {u : ι → PointFn ((Over.pullback (base R D)).obj A).left}

/-- Map to the universal base change at the specified algebra point. -/
abbrev parameterSchemeMap (g : D →ₐ[R] T) (X : Over (Spec (of R))) :=
  picardParameterMap (base R T) (base R D) (along g) (specOver.map g).w X

omit [IsAbelianScheme Y] [IsIsogeny f] in
include sq sq' projD projT in
/-- Specializing a framed line specializes its actual translation multiplier on the Cartesian kernel. -/
theorem kernelFrame_specialize {w : B ⊗[R] D}
    (frame : (L.pull ((Over.pullback (base R D)).map f).left).IsFrame u)
    (mult : IsKernelFrameMultiplier ((Over.pullback (base R D)).map f) i L u (kernelSectionEquiv sq w)) :
    let N := L.pull (parameterSchemeMap g Y)
    let v := fun n ↦ (u n).pull (parameterSchemeMap g A)
    (N.pull ((Over.pullback (base R T)).map f).left).IsFrame v ∧
      IsKernelFrameMultiplier ((Over.pullback (base R T)).map f) i' N v
        (kernelSectionEquiv sq' (Algebra.TensorProduct.map (AlgHom.id R B) g w)) := by
  intro N v
  have eq := parameterMap_naturality (base R T) (base R D) (along g) (specOver.map g).w f
  refine ⟨?_,?_⟩
  · change ((L.pull (parameterSchemeMap g Y)).pull _).IsFrame _
    rw [← LineBundle.pull_comp,eq,LineBundle.pull_comp]
    exact frame.pull (parameterSchemeMap g A)
  · intro U s x y n lands
    let l := kernelParameterMap g sq sq'
    let yy : (Over.map (along g)).obj (Over.mk s) ⟶ specOver D C :=
      Over.homMk (y.left ≫ l) (by
        rw [Category.assoc,show l ≫ (specOver D C).hom = (specOver T C').hom ≫ along g from sq.lift_snd ..,Over.w_assoc]
        rfl)
    let pt := fun z : Over.mk s ⟶ (Over.pullback (base R T)).obj A ↦
      parameterPoint (base R T) (base R D) (along g) (specOver.map g).w z
    have image : pt (y ≫ i') = yy ≫ i := by
      apply pbFlat_injective (base R D)
      apply Over.OverMorphism.ext
      have eqD : k.left ≫ j.left = i.left ≫ proj (base R D) A := congrArg Over.Hom.left projD
      have eqT : k'.left ≫ j.left = i'.left ≫ proj (base R T) A := congrArg Over.Hom.left projT
      have first : l ≫ k.left = k'.left := sq.lift_fst ..
      change ((y.left ≫ i'.left) ≫ parameterSchemeMap g A) ≫ proj (base R D) A =
        ((y.left ≫ l) ≫ i.left) ≫ proj (base R D) A
      have hp : parameterSchemeMap g A ≫ proj (base R D) A = proj (base R T) A :=
        parameterMap_fst _ _ _ _ _
      simp only [Category.assoc,hp,← eqD,← eqT,reassoc_of% first]
    have sum : pt (x + y ≫ i') = pt x + yy ≫ i :=
      (parameterPoint_add _ _ _ _ _ _).trans (congrArg (pt x + ·) image)
    have lands' : LandsIn (pt x ≫ (Over.pullback (base R D)).map f).left (L.opens n) := by
      change LandsIn ((x.left ≫ parameterSchemeMap g A) ≫ _) _
      change LandsIn ((x.left ≫ _) ≫ parameterSchemeMap g Y) _ at lands
      simpa only [Category.assoc,parameterSchemeMap,eq] using lands
    have action := mult U (s ≫ along g) (pt x) yy n lands'
    rw [← sum] at action
    rw [← section_specialize g sq sq',PointFn.ofSection_appTop]
    exact action


/-- A line on the target over the coordinate algebra whose pullbacks classify
the entire Picard kernel. Its frame over the isogeny evaluates the specified tensor. -/
def HasUniversalPicardLine (f : A ⟶ Y) (j : specOver R B ⟶ A) (w : B ⊗[R] D) : Prop :=
  let β := specMap (algebraMap R D)
  let F := Over.pullback β
  ∃ (C : CommAlgCat D) (i : specOver D C ⟶ F.obj A)
    (k : (Over.map β).obj (specOver D C) ⟶ specOver R B)
    (sq : IsPullback k.left (specOver D C).hom (specOver R B).hom β)
    (n : Type) (L : LineBundle (F.obj Y).left n) (u : n → PointFn (F.obj A).left),
    IsFiniteKernelRing (F.map f) C i ∧ k ≫ j = pbFlat β i ∧
    (L.pull (F.map f).left).IsFrame u ∧ IsKernelFrameMultiplier (F.map f) i L u (kernelSectionEquiv sq w) ∧
    ∀ (T : Type) [CommRing T] [Algebra R T],
      ∃ e : (D →ₐ[R] T) ≃ (Pic.pull ((Over.pullback (specMap (algebraMap R T))).map f).left).ker,
        ∀ g, (L.pull (parameterSchemeMap g Y)).picClass = (e g).val

/-- The descended evaluation line represents pullback-trivial classes by ordinary
pullback of that one line, for every affine parameter algebra. -/
theorem hasUniversalPicardLine {w : B ⊗[R] D}
    (line : HasPicardEvaluationLine f j w) (param : HasRelativePicardParameter f j w) :
    HasUniversalPicardLine f j w := by
  obtain ⟨C,i,k,sq,n,L,u,kernel,projD,frame,mult⟩ := line
  refine ⟨C,i,k,sq,n,L,u,kernel,projD,frame,mult,?_⟩
  intro T _ _
  let F := Over.pullback (specMap (algebraMap R T))
  have := isIsogeny_pullback (f := f) (specMap (algebraMap R T))
  obtain ⟨C',i',k',sq',e,ker',projT,act⟩ := param T
  refine ⟨e,fun g ↦ ?_⟩
  obtain ⟨m,N,hN⟩ := Pic.exists_picClass_eq (e g).val
  have trivial : (N.pull (F.map f).left).picClass = 0 := by
    rw [← Pic.pull_picClass,hN]; exact (e g).property
  obtain ⟨v,hv⟩ := (N.pull (F.map f).left).exists_isFrame_of_picClass_eq_zero trivial
  obtain ⟨hu,hm⟩ := kernelFrame_specialize g sq sq' projD projT frame (w := w) mult
  exact (picClass_eq_of_eq_kernelMultiplier ker' hu hv hm (act g N v hN hv)).trans hN

end ERH.Colmez
