import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Torus
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.PointExchange
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.RayBoundary
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The discrete split-torus Grassmannian over an arbitrary field F.
The same lattice label selects the component, its integral skyscraper,
the weight line in the heart and the corresponding convolution test. -/


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory
open scoped Classical MonoidalCategory
open Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open AlgebraicGeometry CategoryTheory.Limits EtaleOps LAdic
open EtalePoint (skyscraper closedBranch)
open scoped LFInfra.StratifiedSixFunctors.EtalePoint LFInfra.StratifiedSixFunctors

namespace TorusIC
variable (F : Type) [Field F] (n : ℕ) (C : Coeff)

def components (_ : Lat n) : Scheme.{0} := Spec (CommRingCat.of F)

abbrev Grassmannian := ∐ components F n

variable {n}

def component (a : Lat n) : components F n a ⟶ Grassmannian F n := Sigma.ι _ _

theorem on_stratum (a b : Lat n) :
    Set.range (component F a) = Set.range (component F b) ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  by_contra ne
  let x : ↥(components F n a) := (default : ↥(Spec (CommRingCat.of F)))
  have hx : component F a x ∈ Set.range (component F a) := ⟨x, rfl⟩
  rw [h] at hx
  exact Set.disjoint_left.mp (EtalePoint.separate (components F n) a b ne) ⟨x, rfl⟩ hx

def geometric (a : Lat n) : GrothendieckTopology.Point.{0} (components F n a).smallEtaleTopology :=
  Scheme.pointSmallEtale
    (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))))

variable (n)
def model : Six.ICModel (t (CoeffField C) (Lat n)) (point (CoeffField C)) C
    (Grassmannian F n) (Ray.realize (CoeffField C) (components F n) C) where
  sheaf := Ray.sheaf _ _ _
  identify _ := Iso.refl _

variable {n}
theorem support (a : Lat n) :
    ((model F n C).sheaf a).cohom 0 = skyscraper (components F n) a C :=
  Ray.support _ _ _ _

def stalk (a : Lat n) (m : ℕ) :
    (EtalePoint.fibre (geometric F a)).obj ((EtalePoint.restrict (Sigma.ι (components F n) a)).obj
      ((((model F n C).sheaf a).cohom 0).F m)) ≅ AddCommGrpCat.of (ZMod (C.l^(m+1))) := by
  rw [support]
  exact EtalePoint.stalk _ _ _ _ _

theorem nonzero (a : Lat n) (m : ℕ) :
    ¬ IsZero ((((model F n C).sheaf a).cohom 0).F m) := by
  rw [support]
  exact EtalePoint.nonzero _ _ _ _ (geometric F _)

theorem disjoint (a b : Lat n) (h : a ≠ b) (m : ℕ) :
    IsZero ((EtalePoint.restrict (Sigma.ι (components F n) b)).obj
      ((((model F n C).sheaf a).cohom 0).F m)) := by
  rw [support]
  exact EtalePoint.other _ _ _ _ _ h.symm

def proper (a : Lat n) (m : ℕ) {Z A : Scheme.{0}} (i : Z ⟶ Grassmannian F n)
    [Etale i] {g : A ⟶ Z} {i' : A ⟶ components F n a}
    [Etale i'] (sq : IsPullback g i' i (component F a)) :
    (pull (coeff C.l m) i).obj ((((model F n C).sheaf a).cohom 0).level m) ≅
      (push (coeff C.l m) g).obj ((pull (coeff C.l m) i').obj
        ((LAdicTower.constant C.l _).level m)) := by
  rw [support]
  exact EtalePoint.exchange (Sigma.ι (components F n) a) C m i sq

theorem model_read (a : Lat n) (z : Tor n (CoeffField C)) :
    eval z (traceFn ((model F n C).sheaf a).A) =
      ((pairing (CoeffField C) n).onHeart.obj ((model F n C).sheaf a).A).character z ∧
    ((pairing (CoeffField C) n).onHeart.obj ((model F n C).sheaf a).A).character z =
      monomial a z :=
  ⟨(pairing _ _).read z _, read a z⟩

end TorusIC
end LFInfra.StratifiedSixFunctors
end
