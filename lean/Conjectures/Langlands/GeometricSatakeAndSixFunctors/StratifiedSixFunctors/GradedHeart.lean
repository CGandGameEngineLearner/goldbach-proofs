import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedPieces
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.RecollementGluing


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open CategoryTheory.Triangulated

namespace Piece
variable (p : Colour Λ → Prop) (X : Space k Λ)
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def other (p : Colour Λ → Prop) (c : Colour Λ) := ¬p c

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sequence :
    Triangle (inclusion p X) (restrict (other p) X) (0 : obj (other p) X ⟶ (obj p X)⟦(1 : ℤ)⟧) := by
  have add (x : X.V) : arrow (cut p X) x + arrow (cut (other p) X) x = x :=
    DFunLike.congr_fun (congrArg (fun f : X ⟶ X => (arrow f).hom) (complementary p X)) x
  have back (z : (obj p X).V) : arrow (restrict p X) (arrow (inclusion p X) z) = z :=
    DFunLike.congr_fun (congrArg (fun f : obj p X ⟶ obj p X => (arrow f).hom) (full p X)) z
  constructor
  · intro x
    rw [← (Im.inj (cut (other p) X)).eq_iff,map_zero,Im.eval]
    constructor
    · intro h
      exact ⟨arrow (restrict p X) x,by
        have a := add x
        rw [h,add_zero] at a
        exact a⟩
    rintro ⟨z,rfl⟩
    have a := add (arrow (inclusion p X) z)
    rw [← factor,show arrow (restrict p X ≫ inclusion p X) _ = _ from
      congrArg (arrow (inclusion p X)) (back z)] at a
    exact add_left_cancel (a.trans (add_zero _).symm)
  · exact fun x => ⟨fun _ => Im.onto _ x,fun _ => rfl⟩
  intro z
  exact ⟨fun e => ⟨0,((Im.inj (cut p X)) (e.trans (map_zero _).symm)).symm⟩,
    by rintro ⟨_,rfl⟩; exact map_zero _⟩
end Piece

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A dimension function on the strata places a pure object on stratum a
in cohomological degree -dim(a). -/
def strataT (k : Type) [Field k] (dim : Λ → ℤ) : TStructure (Space k Λ) where
  le n := Supported fun c => c.1 + dim c.2 ≤ n
  ge n := Supported fun c => n ≤ c.1 + dim c.2
  le_isClosedUnderIsomorphisms _ := ⟨fun e h => h.iso e⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun e h => h.iso e⟩
  le_shift n a b e X h i := by
    change X.I at i
    change (X.wt i).1 - a + dim (X.wt i).2 ≤ b
    have y : (X.wt i).1 + dim (X.wt i).2 ≤ n := h i
    omega
  ge_shift n a b e X h i := by
    change X.I at i
    change b ≤ (X.wt i).1 - a + dim (X.wt i).2
    have y : n ≤ (X.wt i).1 + dim (X.wt i).2 := h i
    omega
  zero' {_ _} f h g := disjoint h g (fun _ a b => by omega) f
  le_zero_le _ h i := (h i).trans (by decide)
  ge_one_le _ h i := le_trans (by decide) (h i)
  exists_triangle_zero_one X := by
    let p := fun c : Colour Λ => c.1 + dim c.2 ≤ 0
    exact ⟨_,_,Piece.support p X,fun i => Int.add_one_le_of_lt
      (lt_of_not_ge (Piece.support (Piece.other p) X i)),_,_,_,Piece.sequence p X⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev t (k Λ : Type) [Field k] := strataT k (fun _ : Λ => 0)
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Heart (k Λ : Type) [Field k] := Six.Perverse (t k Λ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem concentrated (A : Heart k Λ) : Supported (fun c => c.1 = 0) A.obj := by
  intro i
  have a : (A.obj.wt i).1 + 0 ≤ 0 := (PerverseIC.heartLE _ A).le i
  have b : 0 ≤ (A.obj.wt i).1 + 0 := (PerverseIC.heartGE _ A).ge i
  omega

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def heart (X : Space k Λ) (h : Supported (fun c => c.1 = 0) X) : Heart k Λ :=
  ⟨X,⟨fun i => le_of_eq ((add_zero _).trans (h i)),fun i =>
    ge_of_eq ((add_zero _).trans (h i))⟩⟩
end Graded

end LFInfra.StratifiedSixFunctors
end
