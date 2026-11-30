import New.Colmez.IsogenyKernelCharacter
import Lib.General.Geometry.LineBundleExtension

/-! # Descent comparison for two lines with the same kernel character -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat New New.Variety
open scoped Classical
namespace ERH.Colmez

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {A Y : Over (Spec (of R))} [IsAbelianScheme A] [AddObj Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)
  {ι κ : Type} {L : LineBundle Y.left ι} {M : LineBundle Y.left κ}
  {u : ι → PointFn A.left} {v : κ → PointFn A.left}
  (hu : (L.pull f.left).IsFrame u) (hv : (M.pull f.left).IsFrame v)

include hu hv ker in
/-- Descent of the ratio of frames on all affine tests of the kernel.
Equal translation multipliers imply that the lines are isomorphic. -/
theorem picClass_eq_of_eq_kernelMultiplier
    {r : Γ((specOver R B).left, ⊤)}
    (lu : IsKernelFrameMultiplier f j L u r) (mv : IsKernelFrameMultiplier f j M v r) :
    L.picClass = M.picClass := by
  let N := L.mul M.inv
  let w (i : ι × κ) : PointFn A.left := fun T x ↦ u i.1 T x * Ring.inverse (v i.2 T x)
  have hw : (N.pull f.left).IsFrame w := hu.mul hv.inv
  have trivial : IsKernelFrameMultiplier f j N w 1 := by
    intro T s x b i hi
    let y := x + b ≫ j
    have hxy : y ≫ f = x ≫ f := by simp [y, add_comp, Category.assoc, ker.comp_eq_zero]
    obtain ⟨hL,hM⟩ : LandsIn (x ≫ f).left (L.opens i.1) ∧ LandsIn (x ≫ f).left (M.opens i.2) := landsIn_inf.mp hi
    have vy : IsUnit (v i.2 T y.left) := hv.2 _ _ _ (show LandsIn (y ≫ f).left (M.opens i.2) from hxy ▸ hM)
    have vx : IsUnit (v i.2 T x.left) := hv.2 _ _ _ hM
    have ly := lu T s x b i.1 hL
    have my := mv T s x b i.2 hM
    change u i.1 T y.left = _ at ly
    change v i.2 T y.left = _ at my
    have oneval : PointFn.ofSection (1 : Γ((specOver R B).left, ⊤)) T b.left = 1 := by
      rw [PointFn.ofSection_eq (New.landsIn_top (t := b.left)), map_one]
    rw [oneval, one_mul]
    change u i.1 T y.left * Ring.inverse (v i.2 T y.left) = u i.1 T x.left * Ring.inverse (v i.2 T x.left)
    apply vy.mul_left_cancel
    calc
      _ = u i.1 T y.left := by rw [mul_left_comm, Ring.mul_inverse_cancel _ vy, mul_one]
      _ = PointFn.ofSection r T b.left * u i.1 T x.left := ly
      _ = v i.2 T y.left * (u i.1 T x.left * Ring.inverse (v i.2 T x.left)) := by
        rw [my]
        linear_combination -PointFn.ofSection r T b.left * u i.1 T x.left * (Ring.mul_inverse_cancel _ vx)
  have cls := picClass_eq_zero_of_trivial_kernelMultiplier f j N hw ker trivial
  change L.picClass + -M.picClass = 0 at cls
  exact sub_eq_zero.mp cls

include hu hv ker in
/-- Isomorphic lines have the same global character function on the schematic kernel,
even when the two pullback frames and their open covers are different. -/
theorem kernelMultiplier_eq_of_picClass_eq {r r' : Γ((specOver R B).left, ⊤)}
    (lu : IsKernelFrameMultiplier f j L u r) (mv : IsKernelFrameMultiplier f j M v r')
    (eq : L.picClass = M.picClass) : r = r' := by
  apply TopCat.Presheaf.section_ext (specOver R B).left.sheaf
  intro o ho
  refine (PointFn.ofSection_fromSpecStalk ho r).symm.trans (Eq.trans ?_ (PointFn.ofSection_fromSpecStalk ho r'))
  let z := (specOver R B).left.fromSpecStalk o
  let T := (specOver R B).left.presheaf.stalk o
  let s := z ≫ (specOver R B).hom
  let k : Over.mk s ⟶ specOver R B := Over.homMk z rfl
  change PointFn.ofSection r T k.left = PointFn.ofSection r' T k.left
  let N := L.mul M.inv
  let w (i : ι × κ) : PointFn A.left := fun T x ↦ u i.1 T x * Ring.inverse (v i.2 T x)
  have hw : (N.pull f.left).IsFrame w := hu.mul hv.inv
  have cls : N.picClass = 0 := sub_eq_zero.mpr eq
  have one := trivial_kernelMultiplier_of_picClass_eq_zero f j N hw ker.comp_eq_zero cls
  let x : Over.mk s ⟶ A := 0
  let y := x + k ≫ j
  have hxy : y ≫ f = x ≫ f := by simp [y, add_comp, Category.assoc, ker.comp_eq_zero]
  obtain ⟨i,hi⟩ := N.exists_landsIn (x ≫ f).left
  obtain ⟨hl,hm⟩ : LandsIn (x ≫ f).left (L.opens i.1) ∧ LandsIn (x ≫ f).left (M.opens i.2) := landsIn_inf.mp hi
  have hm' : LandsIn (y ≫ f).left (M.opens i.2) := hxy ▸ hm
  have ux := hu.2 i.1 T x.left hl
  have vx := hv.2 i.2 T x.left hm
  have vy := hv.2 i.2 T y.left hm'
  have ly := lu T _ x k i.1 hl
  have my := mv T _ x k i.2 hm
  change u i.1 T y.left = _ at ly
  change v i.2 T y.left = _ at my
  have ratio := one T _ x k i hi
  rw [PointFn.ofSection_eq (New.landsIn_top (t := k.left)), map_one, one_mul] at ratio
  change u i.1 T y.left * Ring.inverse (v i.2 T y.left) =
    u i.1 T x.left * Ring.inverse (v i.2 T x.left) at ratio
  apply ux.mul_left_inj.mp
  calc
    PointFn.ofSection r T k.left * u i.1 T x.left = u i.1 T y.left := ly.symm
    _ = v i.2 T y.left * (u i.1 T x.left * Ring.inverse (v i.2 T x.left)) := by
      rw [← ratio, mul_left_comm, Ring.mul_inverse_cancel _ vy, mul_one]
    _ = PointFn.ofSection r' T k.left * u i.1 T x.left := by
      rw [my]
      linear_combination PointFn.ofSection r' T k.left * u i.1 T x.left * (Ring.mul_inverse_cancel _ vx)

include hu hv ker in
/-- Pulling equal schematic characters back to an integral section gives equal readings. -/
theorem kernelMultiplier_read_eq_of_picClass_eq (s : B →ₐ[R] R) {b c : B}
    (lu : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv b))
    (mv : IsKernelFrameMultiplier f j M v ((Scheme.ΓSpecIso (of B)).inv c))
    (eq : L.picClass = M.picClass) : s b = s c := by
  exact congrArg s ((Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective
    (kernelMultiplier_eq_of_picClass_eq ker hu hv lu mv eq))

include hu hv ker in
/-- The cyclic Fourier label distinguishes Picard classes of lines with trivialized
pullback, independently of all choices of the two frames. -/
theorem kernelFrame_label_eq_iff_picClass_eq [IsLocalRing R] {d : ℕ} [NeZero d]
    {ζ : R} (prim : IsPrimitiveRoot ζ d) (s : B →ₐ[R] R) {q : B} (read : s q = ζ)
    {a b : ZMod d}
    (lu : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv (q ^ a.val)))
    (mv : IsKernelFrameMultiplier f j M v ((Scheme.ΓSpecIso (of B)).inv (q ^ b.val))) :
    a = b ↔ L.picClass = M.picClass := by
  constructor
  · rintro rfl
    exact picClass_eq_of_eq_kernelMultiplier ker hu hv lu mv
  · intro h
    have e := kernelMultiplier_read_eq_of_picClass_eq ker hu hv s lu mv h
    rw [map_pow, map_pow, read] at e
    exact ZMod.val_injective d (prim.pow_inj a.val_lt b.val_lt e)

end ERH.Colmez
