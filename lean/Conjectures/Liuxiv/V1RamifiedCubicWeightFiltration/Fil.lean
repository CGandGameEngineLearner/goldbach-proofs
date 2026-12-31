import Mathlib

namespace Cub969

open PowerSeries

theorem fil (k : Type) [Field k] (u v : PowerSeries k) (hv : IsUnit v) (hu : u = PowerSeries.X * v) :
    let E := PowerSeries.expand (R := k) 3 (by decide)
    let pack := fun a : Fin 3 → PowerSeries k => ∑ j, u ^ j.val * E (a j)
    ∀ (a : Fin 3 → PowerSeries k) (n : ℕ), PowerSeries.X ^ n ∣ pack a ↔
      ∀ (j : Fin 3) (m : ℕ), 3 * m + j.val < n → PowerSeries.coeff m (a j) = 0 := by
  intro E pack a n
  have term (j : Fin 3) (r : ℕ) :
      X ^ r ∣ u ^ j.val * E (a j) ↔
        ∀ m : ℕ, 3 * m + j.val < r → coeff m (a j) = 0 := by
    rw [hu, mul_pow, mul_right_comm, (hv.pow j.val).dvd_mul_right, X_pow_dvd_iff]
    constructor
    · intro h m hm
      specialize h (3 * m + j.val) hm
      rw [coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel] at h
      exact (coeff_expand_mul 3 (by decide) (a j) m).symm.trans h
    · intro h d hd
      rw [coeff_X_pow_mul']
      split_ifs with hj
      · by_cases he : 3 ∣ d - j.val
        · obtain ⟨m, hm⟩ := he
          rw [hm]
          exact (coeff_expand_mul 3 (by decide) (a j) m).trans (h m (by omega))
        · exact coeff_expand_of_not_dvd 3 (by decide) (a j) he
      · rfl
  constructor
  · induction n with
    | zero => intro _ _ _ h; omega
    | succ n ih =>
      intro hp j m hm
      have hi := ih ((pow_dvd_pow X (Nat.le_succ n)).trans hp)
      by_cases ht : 3 * m + j.val < n
      · exact hi j m ht
      have hj : X ^ (n + 1) ∣ u ^ j.val * E (a j) := by
        change X ^ (n + 1) ∣ ∑ i : Fin 3, u ^ i.val * E (a i) at hp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hp
        refine (dvd_add_left ?_).mp hp
        refine Finset.dvd_sum fun i hi' => (term i (n+1)).mpr ?_
        intro l hl
        have hne := (Finset.mem_erase.mp hi').1
        exact hi i l (by omega)
      exact (term j (n + 1)).mp hj m hm
  · intro h
    exact Finset.dvd_sum fun i _ => (term i n).mpr (h i)

end Cub969
