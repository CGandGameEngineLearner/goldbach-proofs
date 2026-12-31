import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Rows
import Conjectures.TriangleLogSaving.Lc10.Prime

namespace LCTen

open Finset

def cell (t : ℕ) := X (t/3) (t % 3)
def prodX (j : ℕ) := X j 0 * X j 1 * X j 2
def prodY (j : ℕ) := (N-X j 0) * (N-X j 1) * (N-X j 2)

def improve (x r : ℕ) := (r + x/r) / 2

/-- The guess need not be proved correct for general x. Each certificate checks both bounds. -/
def sqGuess (x : ℕ) := improve x (improve x (improve x (improve x 171224)))

def rowOK (x : ℕ) : Bool :=
  decide (1 < x ∧ N ≤ 4*x ∧ 2*x < N ∧ 2 ≤ N-x ∧
    sqGuess x ^ 2 < x ∧ x < (sqGuess x + 1) ^ 2)

private theorem row_ok {x : ℕ} (h : rowOK x = true) :
    1 < x ∧ N ≤ 4*x ∧ 2*x < N ∧ 2 ≤ N-x ∧ x.sqrt ^ 2 ≠ x := by
  unfold rowOK at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := of_decide_eq_true h
  refine ⟨h₀, h₁, h₂, h₃, ?_⟩
  intro he
  by_cases hs : x.sqrt ≤ sqGuess x
  · exact h₄.not_ge (he.ge.trans (Nat.pow_le_pow_left hs 2))
  · exact h₅.not_ge ((Nat.pow_le_pow_left (show sqGuess x + 1 ≤ x.sqrt by omega) 2).trans he.le)

def colOK (j : ℕ) : Bool :=
  decide (j < k) && rowOK (X j 0) && rowOK (X j 1) && rowOK (X j 2)

def witOK (p t u : ℕ) : Bool :=
  colOK (t/3) && colOK (u/3) &&
    decide (2 ≤ p ∧ p ≤ D ∧ cell t ≠ cell u ∧ p ∣ cell t ∧ p ∣ cell u)

private lemma ok_row {j i : ℕ} (h : colOK j = true) (hi : i < 3) :
    1 < X j i ∧ N ≤ 4*X j i ∧ 2*X j i < N ∧ 2 ≤ N-X j i ∧ (X j i).sqrt^2 ≠ X j i := by
  simp only [colOK, Bool.and_eq_true] at h
  have hx : rowOK (X j i) = true := by
    interval_cases i
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  exact row_ok hx

lemma row_dvd_prodX {j i : ℕ} (hi : i < 3) : X j i ∣ prodX j := by
  unfold prodX
  interval_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

lemma row_dvd_prodY {j i : ℕ} (hi : i < 3) : N-X j i ∣ prodY j := by
  unfold prodY
  interval_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

theorem col_of_ok {j M L : ℕ} (h : colOK j = true) (hdx : prodX j ∣ M) (hdy : prodY j ∣ L)
    (hc : Nat.Coprime M low) (hl : Nat.Coprime L (cover 18 0)) : j ∈ A := by
  unfold A
  rw [unwrap]
  refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
  · simp only [colOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hi' := mem_range.mp hi
  obtain ⟨hx₀, hx₁, hx₂, hy, hn⟩ := ok_row h hi'
  have hy' : N-X j i ≤ 2^36 := by
    unfold N at hx₁ ⊢
    omega
  exact ⟨hx₁, hx₂, prime_of_cover hy hy' ((row_dvd_prodY hi').trans hdy) hl,
    rough_of_low hx₀ ((row_dvd_prodX hi').trans hdx) hc, hn⟩

theorem singleton_of_ok {p t u M L : ℕ} (h : witOK p t u = true)
    (hdx : prodX (t/3) * prodX (u/3) ∣ M)
    (hdy : prodY (t/3) * prodY (u/3) ∣ L)
    (hc : Nat.Coprime M low) (hl : Nat.Coprime L (cover 18 0)) : {p} ∈ B := by
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht := h.1.1
  have hu := h.1.2
  have hp := h.2.1
  have hle := h.2.2.1
  have hne := h.2.2.2.1
  have hpt := h.2.2.2.2.1
  have hpu := h.2.2.2.2.2
  have htx : prodX (t/3) ∣ M := (dvd_mul_right _ _).trans hdx
  have htA := col_of_ok ht htx ((dvd_mul_right _ _).trans hdy) hc hl
  have huA := col_of_ok hu ((dvd_mul_left _ _).trans hdx) ((dvd_mul_left _ _).trans hdy) hc hl
  have hti : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have hui : u % 3 < 3 := Nat.mod_lt _ (by decide)
  have ht₀ : 1 < cell t := (ok_row ht hti).1
  have hprime := prime_of_small hp hle hpt
    (rough_of_low ht₀ ((row_dvd_prodX hti).trans htx) hc) ht₀
  exact @singleton_of_pair (cell t) (cell u) p (row_of_col htA hti) (row_of_col huA hui) hne hprime hle hpt hpu

end LCTen

