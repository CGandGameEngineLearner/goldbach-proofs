import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.MordellWeilIndex

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical


section General
variable {B G : Type} [AddCommGroup B] (d : B →+ (G → B))

def Classes (P : (G → B) → Prop) :=
  Quot (fun x y : {z : G → B // P z} => ∃ t : B, ∀ σ, x.val σ - y.val σ = d t σ)

lemma incl {P R : (G → B) → Prop} (h : ∀ z, P z → R z) :
    ∃ f : Classes d P → Classes d R, Function.Injective f := by
  let g : Subtype P → Subtype R := fun z => ⟨z.val,h z.val z.property⟩
  let u := fun x y : Subtype P => ∃ t : B, ∀ σ, x.val σ - y.val σ = d t σ
  let v := fun x y : Subtype R => ∃ t : B, ∀ σ, x.val σ - y.val σ = d t σ
  let f : Quot u → Quot v := Quot.map g (fun _ _ h => h)
  refine ⟨f,?_⟩
  intro a b
  induction a using Quot.inductionOn with | _ a =>
  induction b using Quot.inductionOn with | _ b =>
  intro hab
  change Quot.mk v (g a) = Quot.mk v (g b) at hab
  apply Quot.sound
  have aux (x y : Subtype R) (he : Relation.EqvGen v x y) : v x y := by
    induction he with
    | rel _ _ hr => exact hr
    | refl x => exact ⟨0,fun σ => by simp⟩
    | symm x y _ ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨-t,fun σ => by rw [map_neg,Pi.neg_apply,← ht,neg_sub]⟩
    | trans x y z _ _ ih ik =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨s,hs⟩ := ik
      exact ⟨t+s,fun σ => by rw [map_add,Pi.add_apply,← ht,← hs];abel⟩
  exact aux _ _ (Quot.eq.mp hab)

end General

section Torsion
variable (A : Type) [AddCommGroup A] [Module.Finite ℤ A]

abbrev Tor := {x : A // ∃ m : ℕ, 0 < m ∧ m • x = 0}
abbrev Ker (m : ℕ) := {x : A // m • x = 0}

lemma torsion_finite : Finite (Tor A) := by
  let T := Submodule.torsion ℤ A
  let S := T.toAddSubgroup
  let : AddGroup.FG S := (AddGroup.fg_iff_addSubgroup_fg S).mpr
    ((Submodule.fg_iff_addSubgroup_fg T).mp (IsNoetherian.noetherian T))
  let : Finite S := AddCommGroup.finite_of_fg_isAddTorsion S
    (isAddTorsion_iff_isTorsion_int.mpr (Submodule.torsion_isTorsion (R := ℤ) (M := A)))
  have ht (x : A) : x ∈ S ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
    dsimp [S,T]
    rw [Submodule.torsion_int,AddCommGroup.mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero]
  exact Finite.of_injective (fun x : Tor A => (⟨x.val,(ht _).mpr x.property⟩ : S))
    (fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) he))

lemma kernel_bounds (m : ℕ) (hm : 0 < m) :
    0 < Nat.card (Ker A m) ∧ Nat.card (Ker A m) ≤ Nat.card (Tor A) := by
  let f := fun x : Ker A m => (⟨x.val,m,hm,x.property⟩ : Tor A)
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : Tor A => z.val) he)
  let := torsion_finite A
  let := Finite.of_injective f hi
  haveI : Nonempty (Ker A m) := ⟨⟨0,smul_zero _⟩⟩
  exact ⟨Nat.card_pos,Nat.card_le_card_of_injective f hi⟩

end Torsion

end
end PRank
