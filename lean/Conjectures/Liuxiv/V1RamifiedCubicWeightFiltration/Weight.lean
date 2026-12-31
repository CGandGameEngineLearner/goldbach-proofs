import Mathlib
namespace Cub969
open PowerSeries
theorem weight (k : Type) [Field k] (pack : (Fin 3 → PowerSeries k) → PowerSeries k)
    (hp : ∀ (a : Fin 3 → PowerSeries k) (n : ℕ), PowerSeries.X ^ n ∣ pack a ↔
      ∀ (j : Fin 3) (m : ℕ), 3 * m + j.val < n → PowerSeries.coeff m (a j) = 0) :
    let R := PowerSeries k
    let X := PowerSeries.X (R := k)
    ∀ (a : Fin 8 → Fin 3 → R) (d₆ d₇ : ℕ),
      let val := fun (f : R) (n : ℕ) => X ^ n ∣ f ∧ ¬ X ^ (n + 1) ∣ f
      let wt := fun w : Fin 8 → ℕ => ∏ i, pack (a i) ^ w i
      val (wt ![6,3,4,2,5,4,3,2]) (3 * d₇) →
      val (wt ![12,6,8,4,10,8,6,3]) (3 * d₆) →
      val (wt ![10,5,7,4,8,6,4,2]) (2 * d₆) →
      3 * d₇ ≤ 2 * d₆ ∧ d₆ ≤ 2 * d₇ ∧
      (∀ i : Fin 8, i.val < 6 → IsUnit (a i 0)) ∧
      val (pack (a 6)) (2 * d₆ - 3 * d₇) ∧ val (pack (a 7)) (3 * (2 * d₇ - d₆)) := by
  intro R X a d₆ d₇ val wt h₇ h₆ h₂
  have vv (f : PowerSeries k) (n : ℕ) : val f n ↔ order f = n := by
    dsimp only [val, X]
    rw [X_pow_dvd_iff, X_pow_dvd_iff, order_eq_nat]
    exact ⟨fun h => ⟨fun h0 => h.2 (fun i hi => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · exact h.1 _ hl
      · exact h0), h.1⟩, fun h => ⟨h.2, fun H => h.1 (H n (by omega))⟩⟩
  let r := fun i : Fin 8 => (order (pack (a i))).toNat
  have hr (i : Fin 8) : order (pack (a i)) = r i := by
    apply Eq.symm
    apply coe_toNat_order
    intro hi
    apply h₇.2
    rw [show wt ![6,3,4,2,5,4,3,2] = 0 from by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi, zero_pow (by fin_cases i <;> decide)]]
    exact dvd_zero _
  have vw (w : Fin 8 → ℕ) (n : ℕ) (h : val (wt w) n) : ∑ i, w i * r i = n := by
    have H := (vv _ _).mp h
    dsimp only [wt] at H
    rw [order_prod] at H
    simp only [order_pow, hr, nsmul_eq_mul] at H
    exact_mod_cast H
  have h1 := vw _ _ h₇
  have h2 := vw _ _ h₆
  have h3 := vw _ _ h₂
  simp [Fin.sum_univ_succ] at h1 h2 h3
  refine ⟨by omega, by omega, ?_, (vv _ _).mpr ?_, (vv _ _).mpr ?_⟩
  · intro i hi
    have h0 : r i = 0 := by
      have H : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h
    have hx : X ^ 1 ∣ pack (a i) := by
      apply (hp _ _).mpr
      intro j m hm
      have hj : j = 0 := by omega
      have hm0 : m = 0 := by omega
      subst j m
      simpa using h
    exact ((vv _ 0).mpr (by rw [hr, h0])).2 hx
  · rw [hr]
    congr 1
    omega
  · rw [hr]
    congr 1
    omega
end Cub969
