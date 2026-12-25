import Mathlib

open Finset

theorem Conjectures.Collatz.ArcFirstDip : (by
  classical
  exact (let run : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q p z u v =>
      0 < u ∧ 0 < v ∧ q % 4 = 3 ∧ p % 8 = 1 ∧ 1 < p ∧ z % 4 = 3 ∧
      2 ^ u * (p + 1) = 3 ^ u * (q + 1) ∧
      4 ^ v * (z - 1) = 3 ^ v * (p - 1);
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop :=
      fun r Q P u v => ∀ i : ℕ, i < r → run (Q i) (P i) (Q (i + 1)) (u i) (v i);
    let R : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ :=
      fun u v s t => ∑ i ∈ Finset.Ico s t, (u i + v i);
    let S : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ :=
      fun u v s t => ∑ i ∈ Finset.Ico s t, (u i + 2 * v i);
    ∀ (r : ℕ) (Q P u v : ℕ → ℕ), 0 < r →
      path r Q P u v → Q r = Q 0 → (∀ j : ℕ, 0 < j → j < r → Q 0 < Q j) →
      (∃ i : ℕ, 0 < i ∧ i ≤ r ∧ (3 : ℕ) ^ R u v 0 i < 2 ^ S u v 0 i ∧
        ∀ j : ℕ, 0 < j → j < i → (2 : ℕ) ^ S u v 0 j < 3 ^ R u v 0 j) ∧
      (∀ j : ℕ, j < r → (3 : ℕ) ^ R u v j r < 2 ^ S u v j r))) := by
  intro run path R S r Q P u v hr h cyc least
  have step (i : ℕ) (hi : i < r) :
      3^(u i+v i) * Q i < 2^(u i+2*v i) * Q (i+1) := by
    obtain ⟨hu,hv,_,_,hp,hq,a,b⟩ := h i hi
    have rise : 3 ^ u i * Q i < 2 ^ u i * P i := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at a
      have := Nat.pow_lt_pow_left (by decide : 2 < 3) hu.ne'
      omega
    have fall : 3 ^ v i * P i < 4 ^ v i * Q (i+1) := by
      have lt := Nat.pow_lt_pow_left (by decide : 3 < 4) hv.ne'
      have a' := Nat.mul_le_mul_left (3 ^ v i) (show 1 ≤ P i by omega)
      have b' := Nat.mul_le_mul_left (4 ^ v i) (show 1 ≤ Q (i+1) by omega)
      rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at b
      omega
    rw [pow_add,pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
    calc
      _ = 3 ^ v i * (3 ^ u i * Q i) := by ring
      _ < 3 ^ v i * (2 ^ u i * P i) := Nat.mul_lt_mul_of_pos_left rise (by positivity)
      _ = 2 ^ u i * (3 ^ v i * P i) := by ring
      _ < _ := by rw [mul_assoc (2^u i) (4^v i)]; exact Nat.mul_lt_mul_of_pos_left fall (by positivity)
  have all (i j : ℕ) (le : i < j) (last : j ≤ r) :
      3^(R u v i j) * Q i < 2^(S u v i j) * Q j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have now := step j (by omega)
      unfold R S
      rw [sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),pow_add,pow_add]
      have prev : 3^(R u v i j)*Q i ≤ 2^(S u v i j)*Q j := by
        rcases (Nat.le_of_lt_succ le).eq_or_lt with e|lt
        · subst j; simp [R,S]
        exact (ih lt (by omega)).le
      calc
        _ = 3^(u j+v j) * (3^(R u v i j)*Q i) := by unfold R; ring
        _ ≤ 3^(u j+v j) * (2^(S u v i j)*Q j) := Nat.mul_le_mul_left _ prev
        _ = 2^(S u v i j) * (3^(u j+v j)*Q j) := by ring
        _ < 2^(S u v i j) * (2^(u j+2*v j)*Q (j+1)) :=
          Nat.mul_lt_mul_of_pos_left now (by positivity)
        _ = _ := by unfold S; ring
  have endDip (j : ℕ) (hj : j < r) : 3^(R u v j r) < 2^(S u v j r) := by
    have hq : Q r ≤ Q j := by
      rw [cyc]
      rcases Nat.eq_zero_or_pos j with rfl|p
      · exact le_rfl
      exact (least _ p hj).le
    exact Nat.lt_of_mul_lt_mul_right ((all j r hj le_rfl).trans_le (Nat.mul_le_mul_left _ hq))
  have ex : ∃ i, 0 < i ∧ i ≤ r ∧ 3^(R u v 0 i) < 2^(S u v 0 i) := ⟨r,hr,le_rfl,endDip 0 hr⟩
  obtain ⟨p,l,lt⟩ := Nat.find_spec ex
  refine ⟨⟨Nat.find ex,p,l,lt,?_⟩,endDip⟩
  intro j hj hlt
  have le : 2^(S u v 0 j) ≤ 3^(R u v 0 j) :=
    Nat.le_of_not_gt (fun e => Nat.find_min ex hlt ⟨hj,by omega,e⟩)
  have s : 0 < S u v 0 j := by
    unfold S
    rw [sum_eq_sum_Ico_succ_bot hj]
    exact Nat.add_pos_left (Nat.add_pos_left (h 0 hr).1 _) _
  apply lt_of_le_of_ne le
  intro he
  have e : 2 ∣ 3^(R u v 0 j) := he ▸ dvd_pow_self 2 s.ne'
  have odd := Nat.odd_iff.mp ((show Odd 3 by decide).pow (n := R u v 0 j))
  omega
