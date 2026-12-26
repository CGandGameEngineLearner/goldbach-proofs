import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.CharZero

theorem Conjectures.GeneralizedRamanujan.OrbitIntegralScale : (by
  classical
  exact ∀ (I J : Type) [Fintype I] [Fintype J] (a : I → J → ℚ) (m : ℕ), 0 < m → ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ ∀ i j, ∃ k : ℤ, (n:ℚ)*a i j=k) := by
  -- Volume 4 B1, line 129. Clear all coordinates together with the modulus.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L129
  intro I J _ _ a m hm
  let n := m * ∏ i, ∏ j, (a i j).den
  have h : 0 < n := mul_pos hm (Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j _ => Rat.den_pos _)
  refine ⟨n,h,dvd_mul_right _ _,?_⟩
  intro i j
  have hd : (a i j).den ∣ n := by
    apply dvd_mul_of_dvd_right
    exact (Finset.dvd_prod_of_mem (fun v => (a i v).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun u => ∏ v, (a u v).den) (Finset.mem_univ i))
  obtain ⟨c,hc⟩ := hd
  refine ⟨(c:ℤ) * (a i j).num, ?_⟩
  rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (c:ℚ), mul_assoc]
  congr 1
  exact Rat.den_mul_eq_num _
