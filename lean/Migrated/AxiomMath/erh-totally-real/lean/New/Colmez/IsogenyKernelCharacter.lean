import New.Colmez.IsogenyKernelFrame
import Lib.General.Geometry.PointsOfProperSchemes
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The character of a trivialised isogeny pullback on cyclic sections -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat New New.Variety
open scoped Classical
namespace ERH.Colmez

variable {R B : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  {A Y : Over (Spec (of R))} [IsAbelianScheme A] [AddObj Y]
  {f : A ⟶ Y} [IsAdditive f] {j : specOver R B ⟶ A}
  {ι : Type} {L : LineBundle Y.left ι} {u : ι → PointFn A.left}
  {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- On cyclic labelled sections the schematic translation multiplier is a
character, including at residue characteristic dividing the group order. -/
theorem kernelMultiplier_label_character (hu : (L.pull f.left).IsFrame u)
    (hj : j ≫ f = 0) (s : ZMod d → B →ₐ[R] R)
    (add : ∀ x y, specOver.map (s (x+y)) ≫ j =
      (specOver.map (s x) ≫ j) + (specOver.map (s y) ≫ j))
    (c : B) (hc : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv c)) :
    s 0 c = 1 ∧ ∀ x y, s (x+y) c = s x c * s y c := by
  let p (n) := specOver.map (s n) ≫ j
  let z : specOver R R ⟶ A := 0
  have zero : p 0 = 0 := by
    have h := add 0 0
    change p (0+0) = p 0 + p 0 at h
    simpa only [zero_add, left_eq_add] using h
  obtain ⟨i,hi⟩ := L.exists_landsIn (z ≫ f).left
  have act (x : specOver R R ⟶ A) (n : ZMod d) (hx : LandsIn (x ≫ f).left (L.opens i)) :
      u i (of R) (x + p n).left = s n c * u i (of R) x.left := by
    have h := hc (of R) _ x (specOver.map (s n)) i hx
    change _ = PointFn.ofSection ((Scheme.ΓSpecIso (of B)).inv c) (of R)
      (Spec.map (ofHom (s n).toRingHom)) * _ at h
    rw [PointFn.ofSection_ΓSpecIso_inv (ofHom (s n).toRingHom) c] at h
    exact h
  have unit : IsUnit (u i (of R) z.left) := hu.2 i (of R) z.left hi
  constructor
  · apply unit.mul_left_inj.mp
    simpa [zero] using (act z 0 hi).symm
  · intro x y
    have hxy : z + p (x+y) = (z + p x) + p y := by rw [show p (x+y) = _ from add x y, add_assoc]
    have mem : LandsIn ((z + p x) ≫ f).left (L.opens i) := by
      simpa only [add_comp, p, Category.assoc, hj, comp_zero, add_zero] using hi
    apply unit.mul_left_inj.mp
    calc
      s (x+y) c * u i (of R) z.left = _ := (act z _ hi).symm
      _ = s y c * (s x c * u i (of R) z.left) := by rw [hxy, act _ _ mem, act _ _ hi]
      _ = _ := by ring

omit [NeZero d] [IsAdditive f] [AddObj Y] in
/-- Two multipliers for the same frame have the same value on each integral section. -/
theorem kernelMultiplier_read_unique (hu : (L.pull f.left).IsFrame u)
    (s : B →ₐ[R] R) {b c : B}
    (hb : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv b))
    (hc : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv c)) : s b = s c := by
  let z : specOver R R ⟶ A := 0
  obtain ⟨i,hi⟩ := L.exists_landsIn (z ≫ f).left
  have eq := (hb (of R) _ z (specOver.map s) i hi).symm.trans (hc (of R) _ z (specOver.map s) i hi)
  have unit : IsUnit (u i (of R) z.left) := hu.2 i (of R) z.left hi
  apply unit.mul_left_inj.mp
  have read (x : B) : PointFn.ofSection ((Scheme.ΓSpecIso (of B)).inv x) (of R) (specOver.map s).left = s x :=
    PointFn.ofSection_ΓSpecIso_inv (ofHom s.toRingHom) x
  simpa only [read] using eq

/-- A full integral coordinate is determined by these character values when
the labelled sections separate functions on the kernel. -/
theorem exists_kernelFrame_fourier_character [IsDomain R]
    (hu : (L.pull f.left).IsFrame u) (hj : j ≫ f = 0)
    (s : ZMod d → B →ₐ[R] R)
    (add : ∀ x y, specOver.map (s (x+y)) ≫ j = (specOver.map (s x) ≫ j) + (specOver.map (s y) ≫ j))
    (sep : Function.Injective (fun x : B ↦ fun n ↦ s n x))
    {ζ : R} (hζ : IsPrimitiveRoot ζ d) (q : B) (hq : ∀ n, s n q = ζ ^ n.val) :
    ∃ a : ZMod d, IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv (q ^ a.val)) := by
  obtain ⟨r,hr⟩ := exists_kernelFrameMultiplier f j L hu hj
  let c := (Scheme.ΓSpecIso (of B)).hom r
  have rc : (Scheme.ΓSpecIso (of B)).inv c = r := (Scheme.ΓSpecIso _).hom_inv_id_apply _
  obtain ⟨one,mul⟩ := kernelMultiplier_label_character hu hj s add c (rc.symm ▸ hr)
  have powers (n : ℕ) : s (n : ZMod d) c = (s 1 c) ^ n := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [Nat.cast_succ, mul, ih, pow_succ]
  have ord : (s 1 c) ^ d = 1 := by rw [← powers, ZMod.natCast_self, one]
  obtain ⟨a,ha,eq⟩ := hζ.eq_pow_of_pow_eq_one ord
  refine ⟨(a : ZMod d), ?_⟩
  have val : (a : ZMod d).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  have hc : q ^ a = c := by
    apply sep
    funext n
    change s n (q ^ a) = s n c
    have hn := powers n.val
    rw [ZMod.natCast_zmod_val] at hn
    rw [map_pow, hq, hn, ← eq, ← pow_mul, ← pow_mul, mul_comm]
  simpa only [val, hc, rc] using hr

omit [IsAdditive f] in
/-- The character label of a pullback-trivial line is unique. Its vanishing
is equivalent to triviality of the original line on the target. -/
theorem kernelFrame_fourier_label_iff [IsIsogeny f] {ζ : R} (hζ : IsPrimitiveRoot ζ d)
    (hu : (L.pull f.left).IsFrame u) (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)
    (s : B →ₐ[R] R) {q : B} (read : s q = ζ) {a : ZMod d}
    (ha : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv (q ^ a.val))) :
    (∀ b : ZMod d, IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv (q ^ b.val)) → b = a) ∧
      (a = 0 ↔ L.picClass = 0) := by
  have uniq (b : ZMod d) (hb : IsKernelFrameMultiplier f j L u ((Scheme.ΓSpecIso (of B)).inv (q ^ b.val))) : b = a := by
    have eq := kernelMultiplier_read_unique hu s hb ha
    rw [map_pow, map_pow, read] at eq
    exact ZMod.val_injective d (hζ.pow_inj b.val_lt a.val_lt eq)
  refine ⟨uniq, ?_⟩
  rw [← trivial_kernelMultiplier_iff_picClass_eq_zero f j L hu ker]
  constructor
  · rintro rfl
    simpa using ha
  · intro h
    exact (uniq 0 (by simpa using h)).symm

end ERH.Colmez
