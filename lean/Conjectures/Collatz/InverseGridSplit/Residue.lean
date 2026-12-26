import Mathlib

namespace IGRID

theorem unit_mod {k y : ℕ} (hk : 0 < k) (hy : y % 3 ≠ 0) :
    ((2^(2*k)*y) % (3^k)) % 3 ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hk.ne'),pow_mul]
  have h : (2^2)^k % 3 = (1:ℕ) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have h : (2^2)^k % 3 = (1:ℕ) := by
        by_cases h : k = 0
        · subst k;decide
        · exact ih (by omega)
      rw [pow_succ,Nat.mul_mod,h]
      decide
  rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
  exact hy

theorem realize {k r : ℕ} (hk : 0 < k) (hr : r < 3^k) (hu : r % 3 ≠ 0) :
    ∃ y : ℕ, 3^k < y ∧ y < 2*3^k ∧ y % 3 ≠ 0 ∧ (2^(2*k)*y) % (3^k) = r := by
  have hp : 0 < 3^k := by positivity
  let f : Fin (3^k) → Fin (3^k) := fun i => ⟨2^(2*k)*i.val % (3^k),Nat.mod_lt _ hp⟩
  have hf : Function.Injective f := by
    intro a b he
    have h : 2^(2*k)*a.val ≡ 2^(2*k)*b.val [MOD 3^k] := congrArg Fin.val he
    have co : Nat.Coprime (3^k) (2^(2*k)) :=
      ((by decide : Nat.Coprime 3 2).pow_left k).pow_right _
    have eq := Nat.ModEq.cancel_left_of_coprime co h
    unfold Nat.ModEq at eq
    exact Fin.ext ((Nat.mod_eq_of_lt a.isLt).symm.trans (eq.trans (Nat.mod_eq_of_lt b.isLt)))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hf ⟨r,hr⟩
  have e : 2^(2*k)*a.val % (3^k) = r := congrArg Fin.val ha
  have hu' : a.val % 3 ≠ 0 := by
    intro h
    apply hu
    rw [← e,Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hk.ne'),Nat.mul_mod,h]
    simp
  have ha' := a.isLt
  refine ⟨3^k + a.val,by omega,by omega,?_,?_⟩
  · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hk.ne'),zero_add,Nat.mod_mod]
    exact hu'
  · rw [mul_add,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,e]
end IGRID
