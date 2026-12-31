import Conjectures.TriangleLogSaving.Gu02.World

open Finset
namespace ShiftR

private theorem dyPow (k i : ℕ) (hi : i ≤ k) : dy k (2^i) = 2^i := by
  unfold dy
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    split
    · assumption
    · exact Nat.zero_le _
  · have h := Finset.le_sup (f := fun j : ℕ => if 2^j ≤ (2:ℕ)^i then 2^j else 0)
      (show i ∈ range (k+1) from mem_range.mpr (by omega))
    simpa using h

theorem stages (N : ℕ) : ∃ k h n m d e b : ℕ, N ≤ k ∧ Stage k h n m d e b := by
  let j := N + 17
  let h := 2^j
  let k := h^2
  let m := 2^k
  let e := 2^(k-2*j)
  let d := 2^(k-3*j)
  let n := m*h
  let b := 210*(h/350)
  have hj : 17 ≤ j := by omega
  have high : 100000 ≤ h := calc
    100000 ≤ (2:ℕ)^17 := by decide
    _ ≤ h := Nat.pow_le_pow_right (by decide) hj
  have jh : j < h := Nat.lt_two_pow_self
  have hk : 4*h ≤ k := by
    dsimp only [k]
    nlinarith
  have kp : 0 < k := by omega
  have ek : 10 ≤ k - 2*j := by omega
  have em : 1024 ≤ e := Nat.pow_le_pow_right (by decide : 0 < 2) ek
  have mh : h ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
  have mn : m ≤ n := Nat.le_mul_of_pos_right m (by omega : 0 < h)
  have me : m = h^2*e := by
    dsimp only [m,h,e]
    rw [← pow_mul, ← pow_add, show j*2+(k-2*j) = k by omega]
  have ed : e = h*d := by
    dsimp only [e,h,d]
    rw [← pow_add, show j+(k-3*j) = k-2*j by omega]
  have nd : n = k*k*d := by
    dsimp only [n,k]
    rw [me,ed]
    ring
  refine ⟨k,h,n,m,d,e,b,by omega,high,by omega,by omega,?_,rfl,rfl,me,ed,rfl,
    ?_,?_,dvd_mul_right 210 _,?_,?_,em,?_,?_,mn,?_⟩
  · exact Nat.one_le_pow _ _ (by decide)
  · dsimp only [b]
    omega
  · dsimp only [b]
    omega
  · exact even_iff_two_dvd.mpr (dvd_pow_self 2 kp.ne')
  · exact pow_dvd_pow 2 (show 3 ≤ k-2*j by omega)
  · intro h3
    exact (by decide : ¬ (3:ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  · constructor
    · rw [nd, Nat.mul_div_cancel_left _ (Nat.mul_pos kp kp)]
      exact dyPow k _ (Nat.sub_le _ _)
    · rw [show m = k*e from me, Nat.mul_div_cancel_left _ kp]
      exact dyPow k _ (Nat.sub_le _ _)
  · calc
      n ≤ m*m := Nat.mul_le_mul_left _ mh
      _ = 4^k := by rw [show (4:ℕ) = 2*2 by decide, mul_pow]

end ShiftR
