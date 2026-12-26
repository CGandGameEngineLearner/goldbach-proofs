import Conjectures.Collatz.InverseWindowShift.Combine
import Conjectures.Collatz.InverseWindowShift.Radius.Bounds

namespace IWIN
open Finset IRAD

theorem solve {n m k y p L : ℕ} (hk : 0 < k) (hp : 0 < p) (hm : m ≤ n)
    (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2)) (hn : 3^(L+4)*k ≤ m)
    (hlo : 3^k < y) (hhi : y < 2*3^k) (hy : y % 3 ≠ 0)
    (out : ∀ a : ℕ, let l := min n (m+Nat.log 2 (3^k))
      ((win m a (pool n y)).card:ℝ) ≤ ((win m a (hits n m k y (3^k))).card:ℝ) +
        400 * (k:ℝ) * mass l k / l) :
    let l := min n (m+Nat.log 2 (3^k))
    let B := mass l k
    let U := fun a => (win m a (pool n y)).card
    (∀ a : Fin p → ℕ, sep m a → ∃ i, (U (a i):ℝ) ≤ B / p + 600 * (k:ℝ) * B / l) ∧
    (p ≤ 2 → ∃ a : Fin p → ℕ, sep m a ∧ ∀ i,
        B / p ≤ (U (a i):ℝ) + 1 + 120 * k * B / ((p:ℝ) * l)) ∧
    (3 ≤ p → ∀ a : Fin p → ℕ, sep m a → ∃ i, (U (a i):ℝ) ≤ 400 * k * B / l) := by
  intro l B U
  let C := hits n m k y (3^k)
  have hkl : k ≤ l := (Nat.le_mul_of_pos_left _ (by positivity)).trans
    (hn.trans (le_min hm (Nat.le_add_right _ _)))
  have hd : 0 < (l.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkl
  have hq : 0 < (q k:ℝ) := by unfold q; positivity
  have hB : 0 < B := div_pos hd hq
  obtain ⟨hs,hx,ht⟩ := cluster hm hlo hhi
  refine aggregate hp hs hx ht hB.le ?_ out
  have hrad : |((q k*C.card:ℕ):ℝ) / (l.choose k:ℝ) - 1| ≤ 120*(k:ℝ)/l :=
    radius hk (by positivity) hm hl hc hn hlo hhi hy
  calc
    |(C.card:ℝ)-B| = |(((q k*C.card:ℕ):ℝ) / (l.choose k:ℝ) - 1) * B| := by
      congr 1
      rw [sub_mul,one_mul,Nat.cast_mul]
      apply congrArg (· - B)
      unfold B mass
      field_simp
    _ = _ := abs_mul _ _
    _ ≤ 120*(k:ℝ)/l * B := by rw [abs_of_pos hB];exact mul_le_mul_of_nonneg_right hrad hB.le
    _ = 120*(k:ℝ)*B/l := div_mul_eq_mul_div _ _ _

end IWIN
