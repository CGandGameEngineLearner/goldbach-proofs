import Conjectures.TriangleLogSaving.Ok04.Mark
import Conjectures.TriangleLogSaving.Ok04.Packing
import Conjectures.TriangleLogSaving.Ok04.Special
import Conjectures.TriangleLogSaving.Oh05.Separation

namespace Summit.OK4
open Finset Summit.Gale

private theorem named_ok : ∀ e ∈ named, e.1 < 176 ∧ e.2 < 176 ∧
    ({e.1,e.2} : Finset ℕ) ∈ special := by decide +kernel

private theorem off {x y : ℕ} (hy : y < 176)
    (bad : ({x,y} : Finset ℕ) ∉ special) (L : List (ℕ × ℕ))
    (hl : ∀ e ∈ L, e.1 < 176 ∧ e.2 < 176 ∧ ({e.1,e.2} : Finset ℕ) ∈ special) :
    (exceptionMask L).testBit (64*(176*x+y)+63) = false := by
  induction L with
  | nil => simp [exceptionMask]
  | cons p t ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨il,jl,s⟩ := hl (i,j) (by simp)
    change i < 176 at il
    change j < 176 at jl
    change ({i,j} : Finset ℕ) ∈ special at s
    have a : 64*(176*i+j)+63 ≠ 64*(176*x+y)+63 := by
      intro eq
      apply bad
      rwa [show x = i by omega,show y = j by omega]
    have b : 64*(176*j+i)+63 ≠ 64*(176*x+y)+63 := by
      intro eq
      apply bad
      rwa [show x = j by omega,show y = i by omega,pair_comm]
    have hh := ih (fun e he => hl e (by simp [he]))
    simp only [exceptionMask,Nat.testBit_or,Nat.testBit_two_pow,hh,
      decide_eq_false a,decide_eq_false b,
      Bool.false_or]

private theorem multiplier : tr = ∑ n ∈ range (176*176), 2^(64*n) := by
  unfold tr
  rw [Nat.mul_assoc 64 176 176]
  exact packed_R _

set_option maxRecDepth 16384 in
theorem detects {a b c x y : ℕ} (ha : a < b) (hb : b < c) (hc : c < 176)
    (hx : x < 176) (hy : y < 176) (hne : x ≠ y)
    (xx : x ∉ ({a,b,c} : Finset ℕ)) (yy : y ∉ ({a,b,c} : Finset ℕ))
    (he : risky a b c = true → ({x,y} : Finset ℕ) ∉ special)
    (test : cross a b c = true) :
    dot (normal (g a) (g b) (g c) (g x)) (g y) ≠ 0 := by
  let M := diag ||| mark a ||| mark b ||| mark c |||
    (if risky a b c then exceptionMask named else 0)
  have clean : M.testBit (64*(176*x+y)+63) = false := by
    simp only [mem_insert,mem_singleton,not_or] at xx yy
    simp only [M,Nat.testBit_or,diag_off hx hy hne,
      mark_off hx hy (ha.trans (hb.trans hc)) xx.1 yy.1,
      mark_off hx hy (hb.trans hc) xx.2.1 yy.2.1,
      mark_off hx hy hc xx.2.2 yy.2.2,Bool.false_or]
    split
    · exact off hy (he ‹_›) named named_ok
    · simp
  have bound (n : ℕ) (hn : n < 176*176) : |entry a b c n| < (2:ℤ)^63 :=
    det_small (mem_range.mpr (ha.trans (hb.trans hc))) (mem_range.mpr (hb.trans hc))
      (mem_range.mpr hc) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
  have t := packed_nonzero (n:=176*176) (entry a b c) tr tm tt
    (((tt:ℤ) + dot (normal (g a) (g b) (g c) giant) packed).toNat) M
    multiplier rfl rfl (by rw [packed_grid]) bound (eq_of_beq test)
    (176*x+y) (by omega) clean
  rwa [read_entry _ _ _ _ _ hy] at t

end Summit.OK4
