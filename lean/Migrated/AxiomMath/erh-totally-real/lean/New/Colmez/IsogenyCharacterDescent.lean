import New.Colmez.IsogenyKernelFrame
import Lib.General.Geometry.LineFromFlatCocycle

/-! # Descent of a kernel character to a line bundle -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat New New.Variety
open scoped Classical
namespace ERH.Colmez

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {A Y : Over (Spec (of R))} [IsAbelianScheme A] [AddObj Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)

include ker in
/-- The difference of the two universal points of the kernel pair factors
through the specified schematic kernel. Its specialization is functorial. -/
theorem exists_kernelPairDifference :
    ∃ k : pullback f.left f.left ⟶ (specOver R B).left,
      ∀ {W : Over (Spec (of R))} (x y : W ⟶ A) (e : x ≫ f = y ≫ f)
        (v : W ⟶ specOver R B), v ≫ j = x - y →
        pullback.lift x.left y.left (congrArg Over.Hom.left e) ≫ k = v.left := by
  let D := Over.mk (pullback.fst f.left f.left ≫ A.hom)
  let x : D ⟶ A := Over.homMk (pullback.fst _ _) rfl
  let y : D ⟶ A := Over.homMk (pullback.snd _ _) (by
    change pullback.snd _ _ ≫ A.hom = pullback.fst _ _ ≫ A.hom
    rw [← f.w, ← Category.assoc, ← Category.assoc, pullback.condition])
  have exy : x ≫ f = y ≫ f := Over.OverMorphism.ext pullback.condition
  obtain ⟨v,hv⟩ := ker.exists_comp_eq (x-y) (by rw [AddGrpObj.sub_comp, exy, sub_self])
  have := ker.isClosedImmersion
  refine ⟨v.left,?_⟩
  intro W a b e w hw
  let l := pullback.lift a.left b.left (congrArg Over.Hom.left e)
  let t : W ⟶ D := Over.homMk l (by change l ≫ (pullback.fst _ _ ≫ A.hom) = W.hom; simp [l])
  have tx : t ≫ x = a := Over.OverMorphism.ext (pullback.lift_fst ..)
  have ty : t ≫ y = b := Over.OverMorphism.ext (pullback.lift_snd ..)
  have eq : (t ≫ v) ≫ j = w ≫ j := by rw [Category.assoc,hv,AddGrpObj.comp_sub,tx,ty,hw]
  exact (cancel_mono j.left).mp (congrArg Over.Hom.left eq)

include ker in
/-- A unit on the kernel, multiplicative for its actual group law on every
test scheme, occurs as the translation multiplier of a pullback frame. -/
theorem exists_line_of_kernelCharacter [LocallyOfFiniteType Y.hom] (r : Γ((specOver R B).left, ⊤)) (hr : IsUnit r)
    (mul : ∀ {W : Over (Spec (of R))} (v w t : W ⟶ specOver R B),
      t ≫ j = v ≫ j + w ≫ j → t.left.appTop r = v.left.appTop r * w.left.appTop r) :
    ∃ (ι : Type) (L : LineBundle Y.left ι) (u : ι → PointFn A.left),
      (L.pull f.left).IsFrame u ∧ IsKernelFrameMultiplier f j L u r := by
  obtain ⟨k,hk⟩ := exists_kernelPairDifference ker
  let c := k.appTop r
  have specialize {W : Over (Spec (of R))} (x y : W ⟶ A) (e : x ≫ f = y ≫ f) (v : W ⟶ specOver R B)
      (h : v ≫ j = x - y) :
      (pullback.lift x.left y.left (congrArg Over.Hom.left e)).appTop c = v.left.appTop r := by
    rw [← hk x y e v h, Scheme.Hom.comp_appTop]
    rfl
  have cocycle (W : Scheme) (a b d : W ⟶ A.left) (e : a ≫ f.left = b ≫ f.left)
      (g : b ≫ f.left = d ≫ f.left) :
      (pullback.lift a d (e.trans g)).appTop c = (pullback.lift a b e).appTop c * (pullback.lift b d g).appTop c := by
    let S := Over.mk (a ≫ A.hom)
    have base (z : W ⟶ A.left) (hz : a ≫ f.left = z ≫ f.left) : z ≫ A.hom = S.hom := by
      change _ = a ≫ A.hom
      rw [← f.w, ← Category.assoc, ← Category.assoc, hz]
    let x : S ⟶ A := Over.homMk a rfl
    let y : S ⟶ A := Over.homMk b (base b e)
    let z : S ⟶ A := Over.homMk d (base d (e.trans g))
    have xy : x ≫ f = y ≫ f := Over.OverMorphism.ext e
    have yz : y ≫ f = z ≫ f := Over.OverMorphism.ext g
    obtain ⟨v,hv⟩ := ker.exists_comp_eq (x-y) (by rw [AddGrpObj.sub_comp,xy,sub_self])
    obtain ⟨w,hw⟩ := ker.exists_comp_eq (y-z) (by rw [AddGrpObj.sub_comp,yz,sub_self])
    obtain ⟨t,ht⟩ := ker.exists_comp_eq (x-z) (by rw [AddGrpObj.sub_comp,xy,yz,sub_self])
    change (pullback.lift x.left z.left _).appTop c =
      (pullback.lift x.left y.left _).appTop c * (pullback.lift y.left z.left _).appTop c
    rw [specialize x z (xy.trans yz) t ht,specialize x y xy v hv,specialize y z yz w hw]
    exact mul v w t (by rw [ht,hv,hw,sub_add_sub_cancel])
  have : LocallyOfFinitePresentation f.left := locallyOfFinitePresentation_left
  obtain ⟨ι,L,u,frame,act⟩ := New.FlatCocycle.exists_line_of_cocycle f.left c (hr.map k.appTop.hom) cocycle
  refine ⟨ι,L,u,frame,?_⟩
  intro T s x v i hi
  let y := x + v ≫ j
  have eq : y ≫ f = x ≫ f := by simp [y,add_comp,Category.assoc,ker.comp_eq_zero]
  have h := act T y.left x.left (congrArg Over.Hom.left eq) i (show LandsIn (y ≫ f).left (L.opens i) from eq ▸ hi)
  have hj : v ≫ j = y - x := by simp [y]
  have read : PointFn.ofSection c T (pullback.lift y.left x.left (congrArg Over.Hom.left eq)) = PointFn.ofSection r T v.left := by
    change PointFn.ofSection (k.appTop r) _ _ = _
    rw [PointFn.ofSection_appTop,hk y x eq v hj]
  rw [read] at h
  simpa using h

end ERH.Colmez
