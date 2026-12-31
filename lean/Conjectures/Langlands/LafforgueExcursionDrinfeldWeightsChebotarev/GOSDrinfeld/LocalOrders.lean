
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-! # Local calculations from equations in a discretely valued field
The zero argument is excluded whenever the integer order is used.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

structure Place (K : Type*) [Field K] where
  v : K → ℤ
  mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b
  sub : ∀ {a b}, a ≠ 0 → b ≠ 0 → a ≠ b → min (v a) (v b) ≤ v (a - b)

namespace Place
variable {K : Type*} [Field K] (P : Place K) {a b : K}

theorem one : P.v 1 = 0 := by
  have h := P.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem pow (ha : a ≠ 0) (n : ℕ) : P.v (a^n) = n * P.v a := by
  induction n with
  | zero => simp [P.one]
  | succ n h =>
    rw [pow_succ, P.mul (pow_ne_zero _ ha) ha, h]
    push_cast
    ring

theorem inv (ha : a ≠ 0) : P.v a⁻¹ = - P.v a := by
  have h := P.mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.one] at h
  omega

theorem zpow (ha : a ≠ 0) (n : ℤ) : P.v (a^n) = n * P.v a := by
  cases n with
  | ofNat n => simpa using P.pow ha n
  | negSucc n =>
    rw [zpow_negSucc, P.inv (pow_ne_zero _ ha), P.pow ha, Int.negSucc_eq]
    push_cast
    ring

theorem neg (ha : a ≠ 0) : P.v (-a) = P.v a := by
  have h := P.pow (neg_ne_zero.mpr ha) 2
  rw [neg_sq, P.pow ha] at h
  omega

theorem sub_eq (ha : a ≠ 0) (hb : b ≠ 0) (h : P.v a < P.v b) :
    a ≠ b ∧ P.v (a - b) = P.v a := by
  have ne : a ≠ b := fun e => (ne_of_lt h) (congrArg P.v e)
  have h₁ := P.sub ha hb ne
  have h₂ := P.sub (sub_ne_zero.mpr ne) (neg_ne_zero.mpr hb)
    (show a - b ≠ -b by intro e; apply ha; linear_combination e)
  rw [sub_neg_eq_add, sub_add_cancel, P.neg hb] at h₂
  exact ⟨ne, by omega⟩

/-- The maximal ideal of the valuation ring, viewed inside the field. -/
def small (a : K) := a = 0 ∨ 0 < P.v a

theorem small_add (ha : P.small a) (hb : P.small b) : P.small (a+b) := by
  by_cases h : a + b = 0
  · exact Or.inl h
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · exact Or.inr (by simpa)
  by_cases h₁ : a = 0
  · exact Or.inr (by simpa [h₁])
  by_cases h₂ : b = 0
  · exact Or.inr (by simpa [h₂])
  have hh := P.sub h₁ (neg_ne_zero.mpr h₂)
    (show a ≠ -b by intro he; exact h (by rw [he, neg_add_cancel]))
  rw [sub_neg_eq_add, P.neg h₂] at hh
  exact Or.inr (by omega)

theorem small_mul (ha : P.small a) (hb : 0 ≤ P.v b) : P.small (a*b) := by
  by_cases hz : a * b = 0
  · exact Or.inl hz
  obtain ⟨hna, hnb⟩ := not_or.mp (mt mul_eq_zero.mpr hz)
  exact Or.inr (by rw [P.mul hna hnb]; exact add_pos_of_pos_of_nonneg (ha.resolve_left hna) hb)

theorem near_unit (ha : a ≠ 0) (h : P.v a = 0) (hb : P.small b) :
    a + b ≠ 0 ∧ P.v (a+b) = 0 := by
  by_cases hz : b = 0
  · simpa [hz] using And.intro ha h
  have e := P.sub_eq ha (neg_ne_zero.mpr hz)
    (by rw [h, P.neg hz]; exact hb.resolve_left hz)
  rw [sub_neg_eq_add, h] at e
  exact ⟨by simpa [sub_neg_eq_add] using sub_ne_zero.mpr e.1, e.2⟩

/-- Geometric sum modulo the maximal ideal, in a form avoiding division. -/
theorem binomial (h : 0 < P.v a) (n : ℕ) :
    ∃ r : K, P.small r ∧ (1+a)^n - 1 = a * ((n : K) + r) := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, he⟩ := ih
    have hu := P.near_unit one_ne_zero P.one (Or.inr h : P.small a)
    have hs : P.small ((1+a)^n - 1) := by
      clear he
      induction n with
      | zero => exact Or.inl (by simp)
      | succ m ih =>
        have hmul := P.small_mul (Or.inr h : P.small a)
          (show 0 ≤ P.v ((1+a)^m) by rw [P.pow hu.1, hu.2]; simp)
        rw [pow_succ, show (1+a)^m * (1+a) - 1 = ((1+a)^m - 1) + a * (1+a)^m by ring]
        exact P.small_add ih hmul
    refine ⟨r + ((1+a)^n - 1), P.small_add hr hs, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination he

theorem pow_break (ha : a ≠ 0) (h : 0 < P.v a) (n : ℕ)
    (hn : (n : K) ≠ 0) (hv : P.v n = 0) :
    (1+a)^n - 1 ≠ 0 ∧ P.v ((1+a)^n - 1) = P.v a := by
  obtain ⟨r, hr, he⟩ := P.binomial h n
  obtain ⟨hne, hz⟩ := P.near_unit hn hv hr
  rw [he, P.mul ha hne, hz, add_zero]
  exact ⟨mul_ne_zero ha hne, rfl⟩

end Place
end LanglandsGaloisGeo.GOSDrinfeld
