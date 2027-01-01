import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedSpace


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
def move (s : ℤ) (c : Colour Λ) : Colour Λ := (c.1 - s,c.2)

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev changeDegree (s : ℤ) (X : Space k Λ) : Space k Λ := { X with wt := move s ∘ X.wt }

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem shiftedProjection (s : ℤ) (c : Colour Λ) :
    (changeDegree s X).pr c = X.pr (move (-s) c) := by
  apply X.b.ext
  intro i
  have e : move s (X.wt i) = c ↔ X.wt i = move (-s) c := by
    simp [move,Prod.ext_iff,sub_eq_iff_eq_add]
  exact ((changeDegree s X).pr_b c i).trans (by
    erw [X.pr_b]
    simp only [changeDegree,Function.comp_apply,e])

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
def change (k Λ : Type) [Field k] (s : ℤ) : Space k Λ ⥤ Space k Λ where
  obj := changeDegree s
  map {D E} f := ⟨f.val,fun c z => by
    exact (DFunLike.congr_fun (shiftedProjection (X := E) s c) (arrow f z)).trans
      ((comm f _ z).trans (congrArg (arrow f)
        (DFunLike.congr_fun (shiftedProjection (X := D) s c).symm z)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
def byZero (k Λ : Type) [Field k] : change k Λ 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Iso.mk
    (⟨𝟙 X.V,fun c z => by
      change X.pr c z = (changeDegree 0 X).pr c z
      simp [shiftedProjection,move]⟩)
    (⟨𝟙 X.V,fun c z => by
      change (changeDegree 0 X).pr c z = X.pr c z
      simp [shiftedProjection,move]⟩) rfl rfl) (fun _ => rfl)

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem shifted_add (n m : ℤ) (c : Colour Λ) :
    (changeDegree (n+m) X).pr c = (changeDegree m (changeDegree n X)).pr c := by
  rw [shiftedProjection,shiftedProjection,shiftedProjection]
  congr 1
  simp [move]
  omega

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
def shiftSum (k Λ : Type) [Field k] (n m : ℤ) :
    change k Λ (n+m) ≅ change k Λ n ⋙ change k Λ m :=
  NatIso.ofComponents (fun X => Iso.mk
    (⟨𝟙 X.V,fun c z => DFunLike.congr_fun (shifted_add (X := X) n m c).symm z⟩)
    (⟨𝟙 X.V,fun c z => DFunLike.congr_fun (shifted_add (X := X) n m c) z⟩) rfl rfl) (fun _ => rfl)

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem shiftCongr {m n : ℤ} (e : m = n) (A : Space k Λ) :
    arrow (eqToHom (congrArg (fun i => (change k Λ i).obj A) e)) = 𝟙 A.V := by
  subst n
  rfl

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance shifts : HasShift (Space k Λ) ℤ :=
  hasShiftMk _ _ {
    F := change k Λ
    zero := byZero k Λ
    add := shiftSum k Λ
    assoc_hom_app a b c A := by
      apply ext
      exact (congrArg (fun f : A.V ⟶ A.V => f ≫ (𝟙 A.V ≫ 𝟙 A.V))
        (shiftCongr (add_assoc a b c) A)).symm
    zero_add_hom_app := fun n A => by
      apply ext
      exact (congrArg (fun f : A.V ⟶ A.V => f ≫ 𝟙 A.V)
        (shiftCongr (zero_add n) A)).symm, add_zero_hom_app := fun n A => by
      apply ext
      exact (congrArg (fun f : A.V ⟶ A.V => f ≫ 𝟙 A.V)
        (shiftCongr (add_zero n) A)).symm }
open scoped LFInfra.StratifiedSixFunctors.Graded

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance shiftAdd (n : ℤ) : (shiftFunctor (Space k Λ) n).Additive := ⟨rfl⟩

set_option maxHeartbeats 210000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem degree_shift (s : ℤ) (i : X.I) :
    (X⟦s⟧).wt i = move s (X.wt i) := rfl
end Graded

end LFInfra.StratifiedSixFunctors
end
