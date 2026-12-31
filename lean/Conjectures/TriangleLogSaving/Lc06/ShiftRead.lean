import Conjectures.TriangleLogSaving.Lc06.ShiftExplicit
import Conjectures.TriangleLogSaving.Lc06.LMember

namespace LC06
open Finset Shift

theorem upper (hd : DiffClaim) (s : Bool) : Upper (Q s) s := by
  intro b
  refine ⟨read_119316825 U_lt Q_sub hd s b, read_159126650 U_lt Q_sub hd s b,
    read_1076357665 U_lt Q_sub hd s b, read_565517316 U_lt Q_sub hd s b,
    read_1641874981 U_lt Q_sub hd s b, ?_⟩
  intro hs
  subst s
  rw [read_786854220 U_lt Q_sub hd true b]
  simp

theorem models (hd : DiffClaim) (s : Bool) (h : ℕ) (hh : h ∈ Icc 1 (k/2)) :
    ∃ c : ℕ, ∃ f : Bits → ℕ, Model s f ∧ ∀ b, C (Q s b) h = c + f b := by
  by_cases he : h ∈ Exceptional
  · simp only [Exceptional, mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨0,_,Model.mono (.neg 4) .one, fun b => ?_⟩
      rw [read_56970345 U_lt Q_sub hd s b, zero_add, mul_one]
    · refine ⟨0,_,Model.add, fun b => ?_⟩
      rw [read_119316825 U_lt Q_sub hd s b, zero_add]
    · exact ⟨1,_,Model.mono (.pos 1) (.pos 0),read_621606146 U_lt Q_sub hd s⟩
    · cases s
      · refine ⟨0,_,Model.mono (.pos 1) (.pos 2), fun b => ?_⟩
        rw [read_688293900 U_lt Q_sub hd false b]
        simp
      · refine ⟨0,_,Model.right rfl, fun b => ?_⟩
        rw [read_688293900 U_lt Q_sub hd true b]
        simp
    · cases s
      · refine ⟨0,_,Model.mono (.pos 0) (.pos 2), fun b => ?_⟩
        rw [read_786854220 U_lt Q_sub hd false b]
        simp
      · refine ⟨0,_,Model.left rfl, fun b => ?_⟩
        rw [read_786854220 U_lt Q_sub hd true b]
        simp
    · refine ⟨0,_,Model.mono (.neg 4) .one, fun b => ?_⟩
      rw [read_920999721 U_lt Q_sub hd s b, zero_add, mul_one]
  by_cases hp : ∃ x ∈ U, (x+h) % k ∈ U
  · obtain ⟨x,hx,hy⟩ := hp
    refine ⟨0,_,Model.mono (hit_lit Q_mem s x) (hit_lit Q_mem s ((x+h) % k)),fun b => ?_⟩
    rw [zero_add]
    exact single U_lt Q_sub hd s b h hh he x _ hx hy rfl
  · refine ⟨0,_,Model.mono .zero .one,fun b => ?_⟩
    rw [Shift.count s b h ∅ ?_, sum_empty]
    · rfl
    intro x hx hy
    exact (hp ⟨x,Q_sub s b hx,Q_sub s b hy⟩).elim

end LC06
