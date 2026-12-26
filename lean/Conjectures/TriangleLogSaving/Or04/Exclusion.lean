import Conjectures.TriangleLogSaving.Or04.Weigh

namespace OR04.Cert
open Finset

/- Checking one equality of 171 stripes avoids enumerating all pairs. -/
private def ends : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^(171*n) ||| ends n

private lemma marks (j : ℕ) (n : ℕ) (h : (ends n).testBit j = true) : j % 171 = 0 := by
  induction n with
  | zero => simp [ends] at h
  | succ n ih =>
    rw [ends,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with rfl|e
    · simp
    · exact ih e

private lemma axis_eq : axis = ends 171 := by decide +kernel

private lemma line_case {x z u : ℕ} (lx : x < 171) (lu : u < 171)
    (h : (line x).testBit (171*z+u) = true) : z = x ∨ u = x := by
  simp only [line,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨l,h⟩
  · exact Or.inl (by omega)
  · rw [axis_eq] at h
    have := marks _ _ h
    exact Or.inr (by omega)

private lemma two {x y z u : ℕ} (lx : x < 171) (ly : y < 171) (lu : u < 171)
    (h : (both x y).testBit (171*z+u) = true) :
    (z = x ∧ u = y) ∨ (z = y ∧ u = x) := by
  simp only [both,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
    Nat.testBit_two_pow,decide_eq_true_eq] at h
  omega

lemma exclusion {t : Bool} {x y z u : ℕ} (hx : x ∈ D) (hy : y ∈ D) (_hz : z ∈ D)
    (hu : u ∈ D) (ne : ({x,y} : Finset ℕ) ≠ {z,u}) (na : ¬allowed t x y z u) :
    (exempt t x y).testBit (171*z+u) = false := by
  have lx : x < 171 := mem_range.mp hx
  have ly : y < 171 := mem_range.mp hy
  have lu : u < 171 := mem_range.mp hu
  apply Bool.eq_false_iff.mpr
  intro h
  cases t
  · simp only [exempt,Bool.false_eq_true,ite_false,Nat.testBit_or,Bool.or_eq_true] at h
    apply na
    simp only [allowed,Bool.false_eq_true,ite_false]
    rcases h with h|h
    · have := line_case lx lu h
      tauto
    · have := line_case ly lu h
      tauto
  · simp only [exempt,ite_true,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · apply ne
      rcases two lx ly lu h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact pair_comm ..
    split at h
    · rename_i e
      obtain ⟨rfl,rfl⟩ := show x = 90 ∧ y = 140 by simpa using e
      apply na
      simp only [allowed,ite_true]
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · rcases two (by decide : 40 < 171) (by decide : 142 < 171) lu h with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      · rcases two (by decide : 53 < 171) (by decide : 142 < 171) lu h with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · simp at h

end OR04.Cert
