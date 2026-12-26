import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.TracePage
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.CastingBoundary

/- The stage only needs the action at balanced readings.
Use the inverse on the realized image and project back into the small hull. -/

noncomputable section

namespace Conjectures.Bsd.BookModel.PositiveGeo.Source

open SeedC03.HeckeWeil Ent Information
open SeedC02.BookData LowerWaveDV1
open CastingBoundary CastingBoundary.Hull

variable (S : Source)

abbrev bits (n : ℕ) : Reg .single := Reg.make (Wire n)

abbrev states (n : ℕ) := Model (S.page (bits n))

def moveBits {n : ℕ} (g : Equiv.Perm (Wire n)) (x : S.states n) : S.states n :=
  let e : Gate (bits n) (bits n) := fun _ => g
  let r : S.geo (bits n) := Function.invFun (S.mark (A := bits n)) (val x)
  project (S.page (bits n)) (S.mark (e.act r))

theorem change_read {n : ℕ} {α : Type} (g : Equiv.Perm (Wire n))
    {f : Wire n → α} (hf : Uniform f) :
    S.moveBits g ((smallPage (S.page (bits n))).read (f ∘ g)) =
      (smallPage (S.page (bits n))).read f := by
  let e : Gate (bits n) (bits n) := fun _ => g
  let p := S.page (bits n)
  change S.moveBits g (project p (p.read (f ∘ g))) = project p (p.read f)
  have lift : Function.invFun (S.mark (A := bits n)) (val (project p (p.read (f ∘ g)))) =
      tag S.geo (bits n) (f ∘ g) := by
    rw [project_read p (precompose hf g)]
    exact Function.leftInverse_invFun S.mark_injective _
  unfold moveBits
  dsimp only
  rw [lift]
  exact congrArg (fun z => project p (S.mark z)) (tag_pull S.geo (A := bits n) hf e)

def action {n m : ℕ} (e : Wire n ≃ Wire m) : S.states n → S.states m := by
  obtain rfl := wire_eq e
  exact S.moveBits e

def stage : BookStage where
  Obj := ℕ
  Hom i j := Wire i ≃ Wire j
  id i := Equiv.refl (Wire i)
  comp g f := g.trans f
  mulObj := Nat.add
  oneObj := 0
  ten e f := (Wire.zip rfl).symm.trans ((e.prodCongr f).trans (Wire.zip rfl))
  powReg _ n := n
  State := S.states
  btc _ := inferInstance
  ok _ := True
  act := S.action

theorem paged : Paged S.stage := by
  refine ⟨⟨(1 : ℕ), fun {_} g => g, fun _ => rfl, fun _ _ => rfl,
    fun n => smallPage (S.page (bits n)), ?_⟩⟩
  intro n α g f hf
  exact S.change_read g hf

include S in
theorem refutation : ¬ BookCastingTheory :=
  fun h => rev_obstruction h S.stage S.paged

end Conjectures.Bsd.BookModel.PositiveGeo.Source
