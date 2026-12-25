import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

open Conjectures.Bsd.ShaAvSfRestV1.TermAsm

/- One step with zero trim and zero bill. The actual schedule drops
   from zero to negative one, while the parameter r can be zero. -/
theorem Conjectures.Cuts.Refute3d62c62661193a783876d871 : ¬ (Conjectures.Bsd.ShaAvSfRestV1.TermAsm.SfTerminalTail) := by
  intro h
  unfold SfTerminalTail at h
  let s : TailSchedule (n := 1) (k := 1) (X := ULift ℝ) 1 :=
    { T := fun _ => ⟨0⟩
      D := fun _ i => ⟨if i = 0 then 0 else -1⟩
      C := fun _ _ => ⟨0⟩
      start := by intro j; simp
      tail_le := by
        intro j i
        change dist (if i = 0 then (0 : ℝ) else -1) 0 ≤ 1
        split <;> norm_num [Real.dist_eq]
      span := by simp }
  let p : TailPairing s ⟨1⟩ ⟨0⟩ 1 :=
    { pairFn := fun x y => x.down * y.down
      bill := fun _ _ => 0
      symm := fun a b => mul_comm _ _
      cross_le := by
        intro a b c e
        rw [ULift.dist_eq, ULift.dist_eq, Real.dist_eq, Real.dist_eq, ← abs_mul]
        exact le_of_eq (congrArg abs (by ring))
      proj_dist_le := by intro a b; simp
      step_trim := by intro j i; simp [s]
      renew_bound := by
        intro j
        have hn : (Fin.last 1 : Fin 2) ≠ 0 := by decide
        norm_num [s, hn] }
  have bad := (h (r := 0) s ⟨1⟩ ⟨0⟩ p zero_le_one zero_le_one le_rfl).1 0 0
  have hn : (0 : Fin 1).succ ≠ 0 := by decide
  have hz : (0 : Fin 1).castSucc = 0 := rfl
  norm_num [p, s, hn, hz] at bad
