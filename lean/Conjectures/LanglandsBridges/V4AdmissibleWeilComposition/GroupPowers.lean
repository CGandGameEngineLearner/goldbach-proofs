import Mathlib

namespace AC

theorem groupPowers {U : Type} [Group U] (G H : Subgroup U) (f : G →* H) (P Q : U)
    (h : ∀ x : G, ∃ y : G, y.val = P*x.val*P⁻¹ ∧ (f y).val * Q = Q * (f x).val)
    (s : G) (m : ℕ) (hm : P^m = 1) :
    ∃ t : G, t.val = (s.val*P)^m ∧ ((f s).val*Q)^m = (f t).val * Q^m ∧
      ∀ x : G, Commute (f x).val (Q^m) := by
  have move (n : ℕ) (x : G) :
      ∃ y : G, P^n * x.val = y.val * P^n ∧ Q^n * (f x).val = (f y).val * Q^n := by
    induction n with
    | zero => exact ⟨x,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,fy⟩ := ih
      obtain ⟨z,hz,fz⟩ := h y
      refine ⟨z,?_,?_⟩
      · rw [pow_succ',mul_assoc,hy,← mul_assoc,hz,mul_assoc (P * y.val),
          inv_mul_cancel_left]
      · rw [pow_succ',mul_assoc,fy,← mul_assoc,← fz,mul_assoc]
  have factor (n : ℕ) : ∃ t : G, (s.val*P)^n = t.val * P^n ∧
      ((f s).val*Q)^n = (f t).val * Q^n := by
    induction n with
    | zero => exact ⟨1,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht,ft⟩ := ih
      obtain ⟨y,hy,fy⟩ := move n s
      refine ⟨t*y,?_,?_⟩
      · rw [pow_succ,ht,Subgroup.coe_mul,pow_succ,mul_assoc t.val,
          ← mul_assoc (P ^ n),hy,mul_assoc y.val,mul_assoc t.val]
      · rw [pow_succ,ft,map_mul,Subgroup.coe_mul,pow_succ,mul_assoc (f t).val,
          ← mul_assoc (Q ^ n),fy,mul_assoc (f y).val,mul_assoc (f t).val]
  obtain ⟨t,ht,ft⟩ := factor m
  rw [hm,mul_one] at ht
  refine ⟨t,ht.symm,ft,?_⟩
  intro x
  obtain ⟨y,hy,fy⟩ := move m x
  rw [hm,one_mul,mul_one] at hy
  have eq : x = y := Subtype.ext hy
  subst y
  exact fy.symm

end AC
