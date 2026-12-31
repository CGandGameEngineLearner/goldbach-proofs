import Mathlib
namespace Cub969
open PowerSeries
theorem approx (k : Type) [Field k] (u v : PowerSeries k) (hv : IsUnit v) (hu : u = X * v) :
    let E := PowerSeries.expand (R := k) 3 (by decide)
    let pack := fun a : Fin 3 → PowerSeries k => ∑ j, u ^ j.val * E (a j)
    ∀ f : PowerSeries k, ∀ n : ℕ, ∃ a, X ^ n ∣ f - pack a := by
  intro E pack f n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a,r,hr⟩ := ih
    let j : Fin 3 := ⟨n % 3, by omega⟩
    let m := n / 3
    have hj : j.val + 3 * m = n := by dsimp [j,m]; omega
    let t := constantCoeff r / constantCoeff v ^ j.val
    let b : Fin 3 → PowerSeries k := fun i => if i = j then X ^ m * C t else 0
    have hb : pack b = X ^ n * (v ^ j.val * C t) := by
      unfold pack
      rw [Finset.sum_eq_single j]
      · simp only [b, if_true, E, map_mul, map_pow, expand_X, expand_C, hu, mul_pow,
          ← pow_mul, ← hj, pow_add]
        ring
      · intro i _ hn
        simp [b, hn]
      · simp
    have hab : pack (a + b) = pack a + pack b := by
      simp [pack, mul_add, Finset.sum_add_distrib]
    refine ⟨a+b, ?_⟩
    rw [hab, ← sub_sub, hr, hb, ← mul_sub, pow_succ]
    apply mul_dvd_mul_left
    rw [X_dvd_iff]
    have hz := pow_ne_zero j.val ((isUnit_iff_constantCoeff.mp hv).ne_zero)
    simp [t, mul_div_cancel₀ _ hz]
end Cub969
