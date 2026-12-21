import Shifted
import Conjectures.Goldbach.TmEighteenTwoStepHaltDispatchGadget

/-!
A sufficient subproblem for the frozen challenge. The raw slot indices of
the trial core are fixed. Any blank start is allowed in this numbering.
One global permutation transports the complete table to the desk convention.
-/

namespace Mark18.Shifted
open Conjectures.Goldbach

def renameConfig (e : Equiv.Perm Q) (c : Config 18) : Config 18 := (e c.1,c.2)

def renameMove (e : Equiv.Perm Q) (v : Move 18) : Move 18 := (v.1,v.2.1,e v.2.2)

def rename (e : Equiv.Perm Q) (M : Machine 18) : Machine 18 := fun s =>
  let r := M (e.symm s)
  (r.1.map (renameMove e),r.2.map (renameMove e))

theorem rename_step (e : Equiv.Perm Q) (M : Machine 18) (c : Config 18) :
    step (rename e M) (renameConfig e c) = (step M c).map (renameConfig e) := by
  simp only [step,rename,renameConfig,Equiv.symm_apply_apply]
  split <;> simp only [Option.map_map] <;> rfl

theorem rename_run (e : Equiv.Perm Q) (M : Machine 18) (c : Config 18) (n : ℕ) :
    run (rename e M) (renameConfig e c) n = (run M c n).map (renameConfig e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (rename e M) (renameConfig e c) n).bind (step (rename e M)) =
      ((run M c n).bind (step M)).map (renameConfig e)
    rw [ih]
    cases run M c n with
    | none => rfl
    | some d => exact rename_step e M d

theorem rename_reaches (e : Equiv.Perm Q) {M : Machine 18} {c d : Config 18}
    (h : reaches M c d) : reaches (rename e M) (renameConfig e c) (renameConfig e d) := by
  obtain ⟨t,ht,a⟩ := h
  exact ⟨t,ht,by rw [rename_run,a]; rfl⟩

theorem assemble {T : Tm} {w : Bool} {s : Q} (rules : ShiftTrial.Rules T w)
    (off : T 4 false = none) (h : General T w)
    (boot : reaches (rows T) (blank s) (pair 14 2 2)) : Target := by
  let e := Equiv.swap s 0
  have e0 : e s = 0 := Equiv.swap_apply_left _ _
  have pairs := all_pairs rules off h
  have finish := (TmEighteenTwoStepHaltDispatchGadget (rows T) 14 9 4
    rules.r14t rules.r9t off).2
  refine ⟨rename e (rows T),e 14,e 4,fun bad =>
    (by decide : (14 : Q) ≠ 4) (e.injective bad),?_,?_,?_,?_⟩
  · have b : renameConfig e (blank s) = blank (0 : Q) := by simp [renameConfig,blank,e0]
    rw [← b]
    exact rename_reaches e boot
  · intro p q hp hq
    exact ⟨fun ok => rename_reaches e ((pairs p q hp hq).1 ok),
      fun no => rename_reaches e ((pairs p q hp hq).2 no)⟩
  · exact fun q hq => rename_reaches e (finish.1 q hq)
  · intro n
    change step _ (renameConfig e (output 4 n)) = none
    have z : step (rows T) (output 4 n) = none := finish.2 n
    rw [rename_step,z]; rfl

def Fill : Prop := ∃ (w : Bool) (T : Tm) (s : Q),
  ShiftTrial.Rules T w ∧ T 4 false = none ∧ Seven T w ∧
    reaches (rows T) (blank s) (pair 14 2 2)

theorem sufficient : Fill → Target := by
  rintro ⟨w,T,s,rules,off,h,boot⟩
  exact assemble rules off (expand h) boot

end Mark18.Shifted
