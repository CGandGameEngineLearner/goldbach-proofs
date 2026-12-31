import Mathlib
namespace Cub969
open PowerSeries
theorem bij (k : Type) [Field k] (pack : (Fin 3 → PowerSeries k) → PowerSeries k)
    (hs : ∀ a b, pack (a-b) = pack a - pack b)
    (hp : ∀ a n, X ^ (n : ℕ) ∣ pack a ↔
       ∀ (j : Fin 3) (m : ℕ), 3 * m + j.val < n → coeff m (a j) = 0)
    (ha : ∀ f : PowerSeries k, ∀ n : ℕ, ∃ a, X ^ n ∣ f - pack a) :
    Function.Bijective pack := by
  have h (a b : Fin 3 → PowerSeries k) (n : ℕ) :
      X ^ n ∣ pack a - pack b ↔
      ∀ (j : Fin 3) (m : ℕ), 3 * m + j.val < n → coeff m (a j) = coeff m (b j) := by
    rw [← hs, hp]
    simp only [Pi.sub_apply, map_sub, sub_eq_zero]
  constructor
  · intro a b hab
    funext j
    ext m
    exact (h a b (3*m+j.val+1)).mp (by rw [hab,sub_self];exact dvd_zero _) j m (by omega)
  · intro f
    choose a ha' using ha f
    let b := fun j : Fin 3 => PowerSeries.mk fun m => coeff m (a (3*m+j.val+1) j)
    refine ⟨b, ?_⟩
    ext n
    have hb : X ^ (n+1) ∣ pack b - pack (a (n+1)) := by
      apply (h _ _ _).mpr
      intro j m hj
      simp only [b, coeff_mk]
      apply (h (a (3*m+j.val+1)) (a (n+1)) (3*m+j.val+1)).mp _ j m (by omega)
      have h1 := ha' (3*m+j.val+1)
      have h2 := dvd_trans (pow_dvd_pow X (show 3*m+j.val+1 ≤ n+1 by omega)) (ha' (n+1))
      convert dvd_sub h2 h1 using 1
      ring
    have hz := dvd_sub hb (ha' (n+1))
    rw [sub_sub_sub_cancel_right] at hz
    simpa [sub_eq_zero] using X_pow_dvd_iff.mp hz n (by omega)
end Cub969
