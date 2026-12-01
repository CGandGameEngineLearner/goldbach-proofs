import New.Colmez.IsogenyCharacterDescent
import New.Colmez.KernelFrameComparison

/-! # Characters of the schematic isogeny kernel over arbitrary affine bases -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat New New.Variety
open scoped Classical
namespace ERH.Colmez

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {A Y : Over (Spec (of R))} [IsAbelianScheme A] [AddObj Y]
  {f : A ⟶ Y} [IsIsogeny f] {j : specOver R B ⟶ A}
  (ker : IsFiniteKernelRing f (CommAlgCat.of R B) j)
  {ι : Type} {L : LineBundle Y.left ι} {u : ι → PointFn A.left}
  (hu : (L.pull f.left).IsFrame u) {r : Γ((specOver R B).left, ⊤)}
  (h : IsKernelFrameMultiplier f j L u r)

/-- Multiplicativity of a unit section on the kernel, on all test objects. -/
def IsSchematicCharacter (j : specOver R B ⟶ A) (c : Γ((specOver R B).left, ⊤)ˣ) : Prop :=
  ∀ {W : Over (Spec (of R))} (a b t : W ⟶ specOver R B), t ≫ j = a ≫ j + b ≫ j →
    Units.map t.left.appTop.hom.toMonoidHom c =
      Units.map a.left.appTop.hom.toMonoidHom c * Units.map b.left.appTop.hom.toMonoidHom c

/-- Characters valued in the multiplicative group on all schemes over the base. -/
def kernelCharacters (j : specOver R B ⟶ A) : Subgroup Γ((specOver R B).left, ⊤)ˣ where
  carrier := {c | IsSchematicCharacter j c}
  one_mem' := by intro W a b t eq; simp
  mul_mem' {c d} hc hd := by
    intro W a b t eq
    simp only [map_mul]
    rw [hc a b t eq,hd a b t eq]
    ac_rfl
  inv_mem' {c} hc := by
    intro W a b t eq
    simp only [map_inv,hc a b t eq,mul_inv_rev]
    exact mul_comm _ _

include ker hu h in
/-- A schematic translation multiplier is a unit even at nonreduced points. -/
theorem isUnit_kernelFrameMultiplier : IsUnit r := by
  apply (specOver R B).left.toRingedSpace.isUnit_of_isUnit_germ
  intro o ho
  change IsUnit (((specOver R B).left.presheaf.germ ⊤ o ho) r)
  rw [← PointFn.ofSection_fromSpecStalk ho]
  let z := (specOver R B).left.fromSpecStalk o
  let T := (specOver R B).left.presheaf.stalk o
  let s := z ≫ (specOver R B).hom
  let v : Over.mk s ⟶ specOver R B := Over.homMk z rfl
  let x : Over.mk s ⟶ A := 0
  let y := x + v ≫ j
  have eq : y ≫ f = x ≫ f := by simp [y,add_comp,Category.assoc,ker.comp_eq_zero]
  obtain ⟨i,hi⟩ := L.exists_landsIn (x ≫ f).left
  have uy : IsUnit (u i T y.left) := hu.2 i T y.left (show LandsIn (y ≫ f).left (L.opens i) from eq ▸ hi)
  have act := h T s x v i hi
  change u i T y.left = _ at act
  exact isUnit_of_mul_isUnit_left (act ▸ uy)

include ker hu h in
/-- Associativity of kernel translations makes the global multiplier multiplicative
on all test schemes. Stalks of the test scheme allow one common trivializing chart. -/
theorem kernelFrameMultiplier_character {W : Over (Spec (of R))} (v w t : W ⟶ specOver R B)
    (ht : t ≫ j = v ≫ j + w ≫ j) :
    t.left.appTop r = v.left.appTop r * w.left.appTop r := by
  apply TopCat.Presheaf.section_ext W.left.sheaf
  intro o ho
  refine (PointFn.ofSection_fromSpecStalk ho _).symm.trans (Eq.trans ?_ (PointFn.ofSection_fromSpecStalk ho _))
  simp only [map_mul, Pi.mul_apply, PointFn.ofSection_appTop]
  let z := W.left.fromSpecStalk o
  let T := W.left.presheaf.stalk o
  let s := z ≫ W.hom
  let l : Over.mk s ⟶ W := Over.homMk z rfl
  let x : Over.mk s ⟶ A := 0
  let y := x + (l ≫ v) ≫ j
  have eq : y ≫ f = x ≫ f := by simp [y,add_comp,Category.assoc,ker.comp_eq_zero]
  obtain ⟨i,hi⟩ := L.exists_landsIn (x ≫ f).left
  have unit : IsUnit (u i T x.left) := hu.2 i T x.left hi
  have hw := h T s y (l ≫ w) i (show LandsIn (y ≫ f).left (L.opens i) from eq ▸ hi)
  have hv := h T s x (l ≫ v) i hi
  have hall := h T s x (l ≫ t) i hi
  have same : x + (l ≫ t) ≫ j = y + (l ≫ w) ≫ j := by
    simp only [y,Category.assoc,ht,comp_add,add_assoc]
  change PointFn.ofSection r T (l ≫ t).left = PointFn.ofSection r T (l ≫ v).left * PointFn.ofSection r T (l ≫ w).left
  apply unit.mul_left_inj.mp
  rw [← hall,same,hw]
  change _ * u i T (x + (l ≫ v) ≫ j).left = _
  rw [hv]
  ring

end ERH.Colmez
