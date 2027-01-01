import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Disk
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.SpSatake
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.TorusModel

/-! Closed regressions at the torus element (2,3). -/


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory
open scoped Classical MonoidalCategory
open Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open Exterior TorusIC
open scoped LFInfra.StratifiedSixFunctors
namespace Regression

def z : Tor 2 ℂ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
def a : Lat 2 := ![-1, 2]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem disk :
    (TwoStrata.cut (-1) (DiskImage.imageRep (C := Coeff.complex 5) 2 2 1)).matrices.trace 3 =
      -16 :=
  DiskImage.iterateThree _

theorem unit : traceFn (𝟙_ (Heart ℂ (Lat 2))) = 1 ∧
    ((pairing ℂ 2).onHeart.obj (𝟙_ (Heart ℂ (Lat 2)))).character z = 1 :=
  ⟨trace_unit, (pairing ℂ 2).unit_character z⟩

theorem torus :
    ((pairing ℂ 2).onHeart.obj (point ℂ a)).character z = 9/2 := by
  rw [TorusIC.read]
  norm_num [monomial, Fin.prod_univ_two, z, a]

theorem gl₂ :
    eval z (GeneralLinear.test ℂ 2 1) = 5 ∧
    eval z (GeneralLinear.test ℂ 2 2) = 6 ∧
    ((pairing ℂ 2).onHeart.obj (wedge ℂ e 1 ⊗ wedge ℂ e 2)).character z = 30 := by
  have h : elementary (fun i => (z i : ℂ)) 2 = 6 := by
    have top := elementary_top (fun i => (z i : ℂ))
    rw [Fintype.card_fin] at top
    rw [top]
    norm_num [Fin.prod_univ_two, z]
  rw [GeneralLinear.wedge_read, GeneralLinear.wedge_read, (GeneralLinear.fusion 1 2 z).2,
    h, elementary_one]
  norm_num [Fin.sum_univ_two, z]

theorem sp₄ :
    eval z (SpFour.test ℂ 1) = 41/6 ∧
    eval (SpFour.standardTorus z) (GeneralLinear.test ℂ 5 1) = 41/6 ∧
    ((pairing ℂ 2).onHeart.obj (wedge ℂ SpFour.weight 1 ⊗ wedge ℂ SpFour.weight 1)).character z =
      1681/36 := by
  rw [SpFour.compare, (SpFour.fusion 1 1 z).2, ← SpFour.wedge_read, SpFour.standard]
  norm_num [z]

end Regression
end LFInfra.StratifiedSixFunctors
end
