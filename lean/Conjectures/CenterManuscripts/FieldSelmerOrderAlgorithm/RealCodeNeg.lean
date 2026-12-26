import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCodeSpec

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open Conjectures.CenterManuscripts FieldSysCommon Computable PRank.Build

variable {X : Type} [Primcodable X]

variable {K : Type} [Field K] [NumberField K] {H : IntermediateField K (L K)}
  [NumberField H] {β : H} {l x : A} {σ : GalH K H}

def sos (xs : List A) : A := xs.foldr (fun x z => addA (mulA x x) z) []

lemma sosC : Computable sos :=
  foldC Computable.id (const [])
    (addAC.comp (mulAC.comp (fst.comp snd) (fst.comp snd)) (snd.comp snd)).to₂

theorem val_sos (xs : List A) :
    val β (sos xs) = ((xs.map (val β)).map fun y => y^2).sum := by
  induction xs with
  | nil => exact val_nil β
  | cons x xs ih =>
    change val β (addA (mulA x x) (sos xs)) = _
    rw [val_addA,val_mulA,ih]
    simp [pow_two]

def checkNeg (l x : A) (xs : List A) : Bool :=
  xs.all (fun y => eqA l (subA x y) y) && eqA l (sos xs) [-1]

theorem checkNegC {l x : X → A} {xs : X → List A} (hl : Computable l) (hx : Computable x)
    (hs : Computable xs) : Computable (fun a => checkNeg (l a) (x a) (xs a)) :=
  by
    unfold checkNeg
    have h2 := eqAC.comp (hl.pair ((sosC.comp hs).pair (const ([-1] : A))))
    refine Primrec.and.to_comp.comp ?_ (h2.of_eq (fun a => rfl))
    apply allC hs
    unfold Computable₂
    dsimp only
    have h1 := eqAC.comp ((hl.comp (fst (β:=A))).pair ((subAC.comp (hx.comp fst) snd).pair snd))
    exact h1.of_eq fun _ => rfl

theorem checkNeg_iff (hl : valid β l) (hx : Code.Key β x σ) :
    (∃ xs, checkNeg l x xs = true) ↔ Neg σ := by
  have hval : Function.Surjective (val β) := FieldRect.val_onto β hl.2
  have spec (xs : List A) : checkNeg l x xs = true ↔
      (∀ y ∈ xs.map (val β), σ y = y) ∧
      ((xs.map (val β)).map fun y => y^2).sum = -1 := by
    simp only [checkNeg,Bool.and_eq_true,List.all_eq_true,eqA_iff β hl.1,
      Code.transform hx,val_sos,val_single,Rat.cast_neg,Rat.cast_one]
    simp
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨_,(spec _).mp h⟩
  · rintro ⟨ys,h,e⟩
    choose f hf using hval
    refine ⟨ys.map f,(spec _).mpr ?_⟩
    rw [List.map_map,show val β ∘ f = id from funext hf,List.map_id_fun]
    exact ⟨h,e⟩

end RealSel
end
