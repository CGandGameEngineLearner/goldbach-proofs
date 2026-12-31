
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring


/-! The divisor-class calculation over ℤ. The tail condition is written without subtraction
so that degree zero is included when the genus is zero. -/

noncomputable section
namespace LFInfra.CurveHN

/-- A choice of enumeration of the divisor classes in each nonnegative degree. -/
structure DivisorModel where
  q : ℕ
  g : ℕ
  δ : ℕ
  h : ℕ
  fieldSize : 2 ≤ q
  step : 0 < δ
  classNumber : 0 < h
  classes : ℕ → ℕ
  lattice : ∀ n, classes n = if δ ∣ n then h else 0
  ell : ∀ n, Fin (classes n) → ℕ
  rr : ∀ n, 2 * g < n + 2 → ∀ i, ell n i + g = n + 1

namespace DivisorModel

variable (D : DivisorModel)

theorem classes_pos_iff (n : ℕ) : 0 < D.classes n ↔ D.δ ∣ n := by
  rw [D.lattice]
  split <;> simp_all [D.classNumber]

/-- Sum of counts of projective sections. -/
def A (n : ℕ) : ℤ :=
  ∑ i : Fin (D.classes n), ((D.q : ℤ) ^ D.ell n i - 1) / (D.q - 1 : ℤ)

theorem zero_off_lattice {n : ℕ} (hn : ¬D.δ ∣ n) : D.A n = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact (hn ((D.classes_pos_iff n).mp (Nat.zero_lt_of_lt i.isLt))).elim

theorem tail {n : ℕ} (hn : 2 * D.g < n + 2) :
    D.A n = if D.δ ∣ n then
      (D.h : ℤ) * (((D.q : ℤ) ^ (n + 1 - D.g) - 1) / (D.q - 1 : ℤ)) else 0 := by
  have hdim : ∀ i, D.ell n i = n + 1 - D.g := fun i => by
    have := D.rr n hn i
    omega
  by_cases hd : D.δ ∣ n
  · simp [A, hdim, D.lattice n, hd]
  · simp [D.zero_off_lattice hd, hd]

theorem scaled_tail {n : ℕ} (hn : 2 * D.g < n + 2) (hd : D.δ ∣ n) :
    D.A n * (D.q - 1 : ℤ) = D.h * ((D.q : ℤ) ^ (n + 1 - D.g) - 1) := by
  have hq := D.fieldSize
  have hne : (D.q - 1 : ℤ) ≠ 0 := by omega
  rw [D.tail hn, ite_eq_left hd, Int.ediv_eq_of_eq_mul_left hne
    (geom_sum_mul (D.q : ℤ) (n + 1 - D.g)).symm, mul_assoc, geom_sum_mul]

theorem recurrence {n : ℕ} (hn : 2 * D.g < n + 2) :
    D.A (n + 2 * D.δ) - (1 + (D.q : ℤ) ^ D.δ) * D.A (n + D.δ) +
      (D.q : ℤ) ^ D.δ * D.A n = 0 := by
  have h₁ : D.δ ∣ n + D.δ ↔ D.δ ∣ n := Nat.dvd_add_self_right
  have h₂ : D.δ ∣ n + 2 * D.δ ↔ D.δ ∣ n := Nat.dvd_add_left (dvd_mul_left _ _)
  by_cases hd : D.δ ∣ n
  · have hq := D.fieldSize
    apply mul_right_cancel₀ (show (D.q - 1 : ℤ) ≠ 0 by omega)
    rw [add_mul, sub_mul, mul_assoc, mul_assoc, zero_mul,
      D.scaled_tail (by omega) (h₂.mpr hd), D.scaled_tail (by omega) (h₁.mpr hd),
      D.scaled_tail hn hd, show n + 2 * D.δ + 1 - D.g = n + 1 - D.g + D.δ + D.δ by omega,
      show n + D.δ + 1 - D.g = n + 1 - D.g + D.δ by omega, pow_add, pow_add]
    ring
  · simp [D.zero_off_lattice hd, D.zero_off_lattice (mt h₁.mp hd),
      D.zero_off_lattice (mt h₂.mp hd)]

open PowerSeries

def zeta : PowerSeries ℤ := PowerSeries.mk D.A

def cleared : PowerSeries ℤ :=
  (1 - X ^ D.δ) * (1 - C ((D.q : ℤ) ^ D.δ) * X ^ D.δ) * D.zeta

theorem cleared_coeff (m : ℕ) :
    coeff m D.cleared = D.A m -
      (1 + (D.q : ℤ) ^ D.δ) * (if D.δ ≤ m then D.A (m - D.δ) else 0) +
      (D.q : ℤ) ^ D.δ * (if 2 * D.δ ≤ m then D.A (m - 2 * D.δ) else 0) := by
  have hexp : D.cleared = D.zeta -
      (1 + C ((D.q : ℤ) ^ D.δ)) * (X ^ D.δ * D.zeta) +
      C ((D.q : ℤ) ^ D.δ) * (X ^ (2 * D.δ) * D.zeta) := by
    unfold cleared
    rw [mul_comm 2 D.δ, pow_mul]
    ring
  rw [hexp, add_mul, one_mul]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', zeta, coeff_mk]
  ring

theorem cleared_off_lattice {m : ℕ} (hm : ¬D.δ ∣ m) : coeff m D.cleared = 0 := by
  have aux : ∀ t, D.δ ∣ t → (if t ≤ m then D.A (m - t) else 0) = 0 := by
    intro t ht
    split
    · rename_i h
      apply D.zero_off_lattice
      intro hd
      exact hm (by simpa [Nat.sub_add_cancel h] using dvd_add hd ht)
    · rfl
  rw [D.cleared_coeff, D.zero_off_lattice hm, aux _ (dvd_refl _),
    aux _ (dvd_mul_left _ _)]
  ring

theorem cleared_tail {n : ℕ} (hn : 2 * D.g < n + 2) :
    coeff (n + 2 * D.δ) D.cleared = 0 := by
  rw [D.cleared_coeff, ite_eq_left (by omega), ite_eq_left (by omega),
    show n + 2 * D.δ - D.δ = n + D.δ by omega, Nat.add_sub_cancel]
  exact D.recurrence hn

/-- In genus zero the only possible positive term is at the first lattice step.
For step one it cancels as well. In positive genus round the RR cutoff down on the lattice. -/
def bound : ℕ :=
  if D.g = 0 then (if D.δ = 1 then 0 else D.δ)
  else D.δ * ((2 * D.g - 2) / D.δ) + 2 * D.δ

theorem genus_zero_one (hg : D.g = 0) (hd : D.δ = 1) :
    coeff 1 D.cleared = 0 := by
  have hq := D.fieldSize
  rw [D.cleared_coeff, hd]
  norm_num
  apply mul_right_cancel₀ (show (D.q - 1 : ℤ) ≠ 0 by omega)
  rw [sub_mul, mul_assoc, zero_mul, D.scaled_tail (by omega) (by simp [hd]),
    D.scaled_tail (by omega) (by simp), hg]
  norm_num
  ring

theorem above_bound {m : ℕ} (hm : D.bound < m) : coeff m D.cleared = 0 := by
  by_cases hd : D.δ ∣ m
  · unfold bound at hm
    by_cases ht : 2 * D.δ ≤ m
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
      apply D.cleared_tail
      by_contra! hn
      have hdn := (Nat.dvd_add_left (dvd_mul_left D.δ 2)).mp hd
      have hle := Nat.mul_le_mul_left D.δ (Nat.div_le_div_right
        (show n ≤ 2 * D.g - 2 by omega) (c := D.δ))
      rw [Nat.mul_div_cancel' hdn] at hle
      split at hm <;> omega
    · have hg : D.g = 0 := by split at hm <;> omega
      rw [ite_eq_left hg] at hm
      have he : m = D.δ := by
        have hmδ := Nat.le_of_dvd (show 0 < m by omega) hd
        by_contra hne
        have := Nat.le_of_dvd (show 0 < m - D.δ by omega)
          (Nat.dvd_sub hd (dvd_refl D.δ))
        omega
      have hδ : D.δ = 1 := by split at hm <;> omega
      rw [he, hδ]
      exact D.genus_zero_one hg hδ
  · exact D.cleared_off_lattice hd

def numerator : Polynomial ℤ := trunc (D.bound + 1) D.cleared

theorem rationality :
    (1 - X ^ D.δ) * (1 - C ((D.q : ℤ) ^ D.δ) * X ^ D.δ) * D.zeta =
      (D.numerator : PowerSeries ℤ) := by
  change D.cleared = _
  ext m
  rw [Polynomial.coeff_coe, numerator, coeff_trunc]
  split
  · rfl
  · exact D.above_bound (by omega)

theorem degree_bound : D.numerator.natDegree ≤ D.bound :=
  Nat.le_of_lt_succ (natDegree_trunc_lt D.cleared D.bound)

theorem degree_genus_zero (hg : D.g = 0) :
    D.numerator.natDegree ≤ if D.δ = 1 then 0 else D.δ := by
  simpa [bound, hg] using D.degree_bound

theorem degree_positive_genus (hg : 0 < D.g) :
    D.numerator.natDegree ≤ 2 * D.g - 2 + 2 * D.δ := by
  apply D.degree_bound.trans
  rw [bound, ite_eq_right hg.ne']
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem degree_step_one (hd : D.δ = 1) : D.numerator.natDegree ≤ 2 * D.g := by
  have := D.degree_bound
  simp only [bound, hd, Nat.div_one, one_mul, ite_true] at this
  split at this <;> omega

end DivisorModel
end LFInfra.CurveHN
