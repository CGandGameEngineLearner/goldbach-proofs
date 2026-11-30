import Lib.Shimura.AbelianScheme.CubeLaw

/-! # The universal cube class and its restrictions

The cubic difference is a single class on the third power of the group.
It is normalized along zero over any base, and commutes with pullback
of test points, including pullback along a change of base.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace New.Pic

variable {S S' : Scheme.{0}} {A : Over S} [AddObj A] {T : Over S} (c : Pic A.left)

/-- The alternating class of the eight vertices of the cube of three points. -/
def cubeDifference (x y z : T ⟶ A) : Pic T.left :=
  c.atPoint (x+y+z) + c.atPoint x + c.atPoint y + c.atPoint z -
    (c.atPoint (x+y) + c.atPoint (x+z) + c.atPoint (y+z) + c.atPoint 0)

/-- The cube class on the third power of the group. -/
def universalCube : Pic ((A ⊗ A) ⊗ A).left :=
  c.cubeDifference (fst (A ⊗ A) A ≫ fst A A) (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A)

/-- Evaluating the cube commutes with substitution of test points. -/
theorem pull_cubeDifference {X : Over S} (x y z : T ⟶ A) (p : X ⟶ T) :
    (c.cubeDifference x y z).pull p.left = c.cubeDifference (p ≫ x) (p ≫ y) (p ≫ z) := by
  simp only [cubeDifference, Pic.atPoint, map_sub, map_add, ← Pic.pull_comp, ← Over.comp_left, comp_add, comp_zero]

/-- Pullback of the universal cube to a test triple. -/
theorem pull_universalCube (x y z : T ⟶ A) :
    c.universalCube.pull (lift (lift x y) z).left = c.cubeDifference x y z := by
  simp only [universalCube, pull_cubeDifference, lift_fst_assoc, lift_fst, lift_snd]

/-- The cube identity on every test scheme is equivalent to vanishing of the one universal class. -/
theorem cubeLaw_iff_universalCube_eq_zero : c.CubeLaw ↔ c.universalCube = 0 := by
  constructor
  · intro h
    exact sub_eq_zero.mpr (h _ _ _)
  · intro h T x y z
    apply sub_eq_zero.mp
    change c.cubeDifference x y z = 0
    rw [← pull_universalCube, h, map_zero]

/-- Normalization along zero is automatic, even if the original line is unrigidified. -/
theorem universalCube_atPoint_zero :
    c.universalCube.atPoint (A := (A ⊗ A) ⊗ A) (T := T) 0 = 0 := by
  rw [Pic.atPoint, universalCube, pull_cubeDifference]
  simp only [AddMonObj.zero_comp, cubeDifference, add_zero, sub_self]

/-- Pullback along an additive morphism preserves the cubic identity of a class. -/
theorem CubeLaw.pull_of_additive {B : Over S} [AddObj B] {d : Pic B.left}
    (h : d.CubeLaw) (f : A ⟶ B) [IsAdditive f] : (d.pull f.left).CubeLaw (A := A) := by
  intro T x y z
  simpa only [Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left, add_comp, AddMonObj.zero_comp] using
    h (x ≫ f) (y ≫ f) (z ≫ f)

/-- A cubical class on a field fibre annihilates the restriction of the
universal cube of any lift. The projection used here is the base change
of the third power itself. -/
theorem universalCube_pull_eq_zero {b : S' ⟶ S}
    (h : Pic.CubeLaw (A := (Over.pullback b).obj A)
      (c.pull ((Over.mapPullbackAdj b).counit.app A).left)) :
    c.universalCube.pull ((Over.mapPullbackAdj b).counit.app ((A ⊗ A) ⊗ A)).left = 0 := by
  let P := (A ⊗ A) ⊗ A
  let X := (Over.pullback b).obj P
  let t : (Over.map b).obj X ⟶ P := (Over.mapPullbackAdj b).counit.app P
  let g := Variety.isGroupBaseChange_counit (O := ℤ) (A := A) b
  let f (v : P ⟶ A) : X ⟶ (Over.pullback b).obj A := g.pointEquiv.symm (t ≫ v)
  have atp (v : (Over.map b).obj X ⟶ A) :
      Pic.atPoint (A := (Over.pullback b).obj A)
        (c.pull ((Over.mapPullbackAdj b).counit.app A).left) (g.pointEquiv.symm v) = c.atPoint v := by
    rw [Pic.atPoint, ← Pic.pull_comp]
    apply congrArg (fun p ↦ c.pull p)
    exact congrArg CommaMorphism.left (g.pointEquiv.apply_symm_apply v)
  let x : P ⟶ A := fst (A ⊗ A) A ≫ fst A A
  let y : P ⟶ A := fst (A ⊗ A) A ≫ snd A A
  let z : P ⟶ A := snd (A ⊗ A) A
  change (c.cubeDifference x y z).pull t.left = 0
  rw [pull_cubeDifference, cubeDifference, sub_eq_zero]
  have law := h (f x) (f y) (f z)
  simp only [f, ← map_add, ← g.pointEquiv.symm.map_zero, atp] at law
  exact law

variable {O : Type} [Ring O] [Star O] [ModuleObj O A] (a : O)

/-- The discrepancy between the two candidate adjoints of CM multiplication,
on the product of the physical group with itself. -/
def rosatiDifference : Pic (A ⊗ A).left :=
  c.pairing (a • fst A A) (snd A A) - c.pairing (fst A A) (star a • snd A A)

/-- Pullback of the universal Rosati discrepancy to an arbitrary pair. -/
theorem pull_rosatiDifference (x y : T ⟶ A) :
    (c.rosatiDifference a).pull (lift x y).left = c.pairing (a • x) y - c.pairing x (star a • y) := by
  simp only [rosatiDifference, pairing, atPoint, map_add, map_sub, ← pull_comp, ← Over.comp_left,
    comp_add, comp_zero, ModuleObj.comp_smul, lift_fst, lift_snd]

/-- Rigidification of the Rosati discrepancy at the origin. -/
theorem rosatiDifference_atPoint_zero : (c.rosatiDifference a).atPoint (A := A ⊗ A) (T := T) 0 = 0 := by
  have origin : (0 : T ⟶ A ⊗ A) = lift (0 : T ⟶ A) 0 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [atPoint, origin, pull_rosatiDifference]
  simp

/-- Fibrewise adjunction annihilates the pullback of the universal
arithmetic Rosati discrepancy to the fibre of the square. -/
theorem rosatiDifference_pull_eq_zero {b : S' ⟶ S}
    (h : ∀ {U : Over S'} (x y : U ⟶ (Over.pullback b).obj A),
      let d := c.pull ((Over.mapPullbackAdj b).counit.app A).left
      d.pairing (A := (Over.pullback b).obj A) (a • x) y = d.pairing (A := (Over.pullback b).obj A) x (star a • y)) :
    (c.rosatiDifference a).pull ((Over.mapPullbackAdj b).counit.app (A ⊗ A)).left = 0 := by
  let X := (Over.pullback b).obj (A ⊗ A)
  let t : (Over.map b).obj X ⟶ A ⊗ A := (Over.mapPullbackAdj b).counit.app (A ⊗ A)
  let g := Variety.isGroupBaseChange_counit (O := O) (A := A) b
  let f (v : (Over.map b).obj X ⟶ A) : X ⟶ (Over.pullback b).obj A := g.pointEquiv.symm v
  have ev (v : (Over.map b).obj X ⟶ A) :
      Pic.atPoint (A := (Over.pullback b).obj A) (c.pull ((Over.mapPullbackAdj b).counit.app A).left)
        (f v) = c.atPoint v := by
    rw [Pic.atPoint, ← Pic.pull_comp]
    exact congrArg (fun p ↦ c.pull p) (congrArg CommaMorphism.left (g.pointEquiv.apply_symm_apply v))
  let x := t ≫ fst A A
  let y := t ≫ snd A A
  have arg : (lift x y).left = t.left := by simp [x, y]
  change (c.rosatiDifference a).pull t.left = 0
  rw [← arg, pull_rosatiDifference, sub_eq_zero]
  have law := h (f x) (f y)
  dsimp only at law
  simpa only [pairing, f, ← map_smul, ← map_add, ← g.pointEquiv.symm.map_zero, ev] using law

end New.Pic
