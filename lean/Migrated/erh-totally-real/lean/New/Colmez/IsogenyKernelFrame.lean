import Lib.Shimura.AbelianScheme.CubeGlobalFns
import Lib.Shimura.AbelianScheme.Pairings

/-! # Translation of a trivialized line along an isogeny kernel

For the pullback of a line bundle, the quotient of a frame translated by
the universal kernel point and the original frame is a global function
on the kernel. Constancy along the abelian variety holds over that entire
base, including its nonreduced fibres.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety
open MonoidalCategory CartesianMonoidalCategory
open scoped Classical
namespace ERH.Colmez

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
variable {A Y : Over (Spec (CommRingCat.of R))} [IsAbelianScheme A] [AddObj Y]
  (f : A ⟶ Y) [IsAdditive f] (j : specOver R B ⟶ A)
  {ι : Type} (L : LineBundle Y.left ι)
  {u : ι → PointFn A.left} (hu : (L.pull f.left).IsFrame u)

/-- Translation by every kernel point multiplies the chosen frame by
this function evaluated on that point. -/
def IsKernelFrameMultiplier (f : A ⟶ Y) (j : specOver R B ⟶ A) (L : LineBundle Y.left ι)
    (u : ι → PointFn A.left) (r : Γ((specOver R B).left, ⊤)) : Prop :=
  ∀ (T : CommRingCat) (s : Spec T ⟶ Spec (CommRingCat.of R)) (x : Over.mk s ⟶ A) (v : Over.mk s ⟶ specOver R B)
    (i : ι), LandsIn (x ≫ f).left (L.opens i) →
      u i T (x + v ≫ j).left = PointFn.ofSection r T v.left * u i T x.left

include hu in
/-- The multiplier for translation is independent of the abelian point
and the chart. It exists on the represented kernel over the base ring. -/
theorem exists_kernelFrameMultiplier (hj : j ≫ f = 0) :
    ∃ r : Γ((specOver R B).left, ⊤), IsKernelFrameMultiplier f j L u r := by
  let l := fst A (specOver R B)
  let k := snd A (specOver R B)
  let q := l + k ≫ j
  have eq : q ≫ f = l ≫ f := by simp [q, add_comp, Category.assoc, hj]
  have same : (L.pull f.left).pull q.left = (L.pull f.left).pull l.left := by
    rw [← LineBundle.pull_comp, ← LineBundle.pull_comp, ← Over.comp_left, eq, Over.comp_left]
  have moved := hu.pull q.left
  rw [same] at moved
  obtain ⟨w,hw⟩ := (hu.pull l.left).exists_eq_mul moved.1
  let X := (Over.pullback (specOver R B).hom).obj A
  have onto : Function.Surjective k.left.appTop.hom := (CubePerf.globalFns (specOver R B).left X).surjective
  obtain ⟨r,hr⟩ := onto w
  refine ⟨r, fun T s x v i hi ↦ ?_⟩
  let t := lift x v
  have hl : t ≫ l = x := lift_fst ..
  have hk : t ≫ k = v := lift_snd ..
  have hq : t ≫ q = x + v ≫ j := by simp [q, comp_add, ← Category.assoc, hl, hk]
  have h := hw i T t.left (show LandsIn t.left (((L.pull f.left).pull l.left).opens i) by
    change LandsIn ((t.left ≫ l.left) ≫ f.left) (L.opens i)
    rw [← Over.comp_left, hl]
    exact hi)
  change u i T (t.left ≫ q.left) = PointFn.ofSection w T t.left * u i T (t.left ≫ l.left) at h
  rw [← hr, PointFn.ofSection_appTop] at h
  simp only [← Over.comp_left, hk, hq, hl] at h
  exact h

omit [IsAdditive f] in
include hu in
/-- Triviality of a frame's kernel action descends it along the finite
flat isogeny. This checks the action on all tests of its schematic kernel. -/
theorem picClass_eq_zero_of_trivial_kernelMultiplier [IsIsogeny f]
    (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)
    (one : IsKernelFrameMultiplier f j L u 1) : L.picClass = 0 := by
  obtain ⟨w,hw⟩ := LineBundle.exists_isFrame_of_fpqc f.left hu fun i T t t' eq hi ↦ by
    let s := t ≫ A.hom
    let x : Over.mk s ⟶ A := Over.homMk t rfl
    have hs : t' ≫ A.hom = s := by
      change t' ≫ A.hom = t ≫ A.hom
      rw [← f.w, ← Category.assoc, ← Category.assoc, eq]
    let y : Over.mk s ⟶ A := Over.homMk t' hs
    have e : x ≫ f = y ≫ f := Over.OverMorphism.ext eq
    obtain ⟨v,hv⟩ := ker.exists_comp_eq (y - x) (by rw [AddGrpObj.sub_comp, ← e, sub_self])
    have image : x + v ≫ j = y := by rw [hv, add_comm, sub_add_cancel]
    have h := one T s x v i hi
    rw [image] at h
    have oneval : PointFn.ofSection (1 : Γ((specOver R B).left, ⊤)) T v.left = 1 := by
      rw [PointFn.ofSection_eq (New.landsIn_top (t := v.left)), map_one]
    rw [oneval, one_mul] at h
    exact h.symm
  have trivial : (LineBundle.one : LineBundle Y.left Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  rw [← LineBundle.picClass_one]
  exact LineBundle.picClass_eq_iff.2 ⟨_,hw.mul trivial.inv⟩

include hu in
/-- Every frame of the pullback of a trivial line has trivial translation
action on the schematic kernel over its entire base. -/
theorem trivial_kernelMultiplier_of_picClass_eq_zero (hj : j ≫ f = 0) (hL : L.picClass = 0) :
    IsKernelFrameMultiplier f j L u 1 := by
  obtain ⟨v,hv⟩ := L.exists_isFrame_of_picClass_eq_zero hL
  obtain ⟨c,hc⟩ := (hv.pull f.left).exists_eq_mul hu.1
  obtain ⟨b,hb⟩ := (CubePerf.globalFns _ A).surjective c
  intro T s x k i hi
  let y := x + k ≫ j
  have hxy : y ≫ f = x ≫ f := by simp [y, add_comp, Category.assoc, hj]
  have read (q : Over.mk s ⟶ A) (hq : LandsIn (q ≫ f).left (L.opens i)) :
      u i T q.left = PointFn.ofSection b T s * v i T (q ≫ f).left := by
    have eq := hc i T q.left hq
    change u i T q.left = PointFn.ofSection c T q.left * v i T (q ≫ f).left at eq
    rw [← hb, PointFn.ofSection_appTop, q.w] at eq
    exact eq
  have oneval : PointFn.ofSection (1 : Γ((specOver R B).left, ⊤)) T k.left = 1 := by
    rw [PointFn.ofSection_eq (New.landsIn_top (t := k.left)), map_one]
  change u i T y.left = _
  rw [oneval, one_mul, read y (hxy ▸ hi), read x hi, hxy]

omit [IsAdditive f] in
include hu in
/-- On a finite isogeny the trivial translation character characterizes
the zero Picard class among lines whose pullback has the given frame. -/
theorem trivial_kernelMultiplier_iff_picClass_eq_zero [IsIsogeny f]
    (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j) :
    IsKernelFrameMultiplier f j L u 1 ↔ L.picClass = 0 :=
  ⟨picClass_eq_zero_of_trivial_kernelMultiplier f j L hu ker,
    trivial_kernelMultiplier_of_picClass_eq_zero f j L hu ker.comp_eq_zero⟩

end ERH.Colmez
