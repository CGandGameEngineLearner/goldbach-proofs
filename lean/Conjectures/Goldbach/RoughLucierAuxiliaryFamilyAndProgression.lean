import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.RoughLucierAuxiliaryFamilyAndProgression : (by
  classical
  exact
    (∀ (k : ℕ) (m lam : ℕ → ℕ),
      2 ≤ k → (∀ p : ℕ, Nat.Prime p → 1 ≤ m p ∧ m p ≤ k) →
      lam 1 = 1 → (∀ a b : ℕ, lam (a * b) = lam a * lam b) →
      (∀ p : ℕ, Nat.Prime p → lam p = p ^ (m p)) →
      ∀ D : ℕ, 1 ≤ D → D ∣ lam D ∧ lam D ≤ D ^ k) ∧
    (∀ (l D : ℕ) (rl rlD : ℤ),
      1 ≤ l → 1 ≤ D → -(l : ℤ) < rl → rl ≤ 0 → -(l * D : ℤ) < rlD → rlD ≤ 0 →
      (l : ℤ) ∣ (rl - rlD) →
      (∃! i : ℕ, i < D ∧ rlD = rl - (i : ℤ) * (l : ℤ)) ∧
      ∀ i : ℕ, rlD = rl - (i : ℤ) * (l : ℤ) →
        let T : ℤ → ℕ → Polynomial ℤ := fun a b => Polynomial.C a + Polynomial.C (b : ℤ) * Polynomial.X
        (T rl l).comp (T (-(i : ℤ)) D) = T rlD (l * D)) ∧
    (∀ (h : Polynomial ℚ) (k l D i : ℕ) (rl rlD : ℤ) (lam : ℕ → ℕ),
      h.natDegree = k → 0 < h.leadingCoeff → 1 ≤ l → 1 ≤ D →
      rlD = rl - (i : ℤ) * (l : ℤ) → 1 ≤ lam l → 1 ≤ lam D → lam (l * D) = lam l * lam D →
      let TQ : ℤ → ℕ → Polynomial ℚ := fun a b => Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X
      let hl : ℤ → ℕ → Polynomial ℚ := fun r n => h.comp (TQ r n) * Polynomial.C (1 / (lam n : ℚ))
      (hl rl l).comp (TQ (-(i : ℤ)) D) = Polynomial.C (lam D : ℚ) * hl rlD (l * D) ∧
      0 < (hl rl l).leadingCoeff ∧
      (hl rl l).leadingCoeff = h.leadingCoeff * (l : ℚ) ^ k / (lam l : ℚ)) ∧
    (∀ (A Sl SlD : Set ℤ) (c : ℤ) (L : ℕ),
      1 ≤ L → (∀ y ∈ SlD, (L : ℤ) * y ∈ Sl) →
      (∀ x ∈ A, ∀ y ∈ A, x - y ∈ Sl → x - y = 0) →
      let A1 : Set ℤ := {x : ℤ | (L : ℤ) * x + c ∈ A}
      ∀ x ∈ A1, ∀ y ∈ A1, x - y ∈ SlD → x - y = 0)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k m lam _ hm hone hmul hp D
    induction D using induction_on_primes with
    | zero => omega
    | one => simp [hone]
    | prime_mul p a hprime ih =>
      intro hpa
      have ha : 1 ≤ a := Nat.pos_of_mul_pos_left hpa
      obtain ⟨hd, hle⟩ := ih ha
      rw [hmul, hp p hprime, mul_pow]
      exact ⟨Nat.mul_dvd_mul (dvd_pow_self p (by have := (hm p hprime).1; omega)) hd,
        Nat.mul_le_mul (Nat.pow_le_pow_right hprime.pos (hm p hprime).2) hle⟩
  · intro l D r s hl _ hr hr0 hs hs0 hd
    constructor
    · obtain ⟨z, hz⟩ := hd
      have hl' : 0 < (l : ℤ) := by omega
      have hz0 : 0 ≤ z := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hl'.le
        nlinarith
      have hzD : z < (D : ℤ) := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left hn hl'.le
        nlinarith
      refine ⟨z.toNat, ⟨by omega, ?_⟩, ?_⟩
      · rw [Int.toNat_of_nonneg hz0]; nlinarith
      · rintro j ⟨_, hj⟩
        have he : (j : ℤ) = z := mul_left_cancel₀ hl'.ne' (by nlinarith : (l : ℤ) * j = l * z)
        omega
    · intro i hi
      dsimp only
      rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, hi, Nat.cast_mul, map_sub, map_neg, map_mul, map_mul]
      ring
  · intro h k l D i r s lam hk hc hl _ hs hll hlD hmul
    let T : ℤ → ℕ → Polynomial ℚ := fun a b => Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X
    have hT : (T r l).comp (T (-(i : ℤ)) D) = T s (l * D) := by
      unfold T
      rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp, hs]
      push_cast
      simp only [map_sub, map_mul, map_add, map_neg]
      ring
    have h₁ : (lam l : ℚ) ≠ 0 := by positivity
    have h₂ : (lam D : ℚ) ≠ 0 := by positivity
    have hl' : (l : ℚ) ≠ 0 := by positivity
    have hdeg : (T r l).natDegree ≠ 0 := by
      unfold T
      rw [add_comm, Polynomial.natDegree_linear hl']
      exact one_ne_zero
    have hlead : (T r l).leadingCoeff = (l : ℚ) := by
      unfold T
      rw [add_comm, Polynomial.leadingCoeff_linear hl']
    have hlc : (h.comp (T r l) * Polynomial.C (1 / (lam l : ℚ))).leadingCoeff =
        h.leadingCoeff * (l : ℚ) ^ k / (lam l : ℚ) := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp hdeg, hlead, hk]
      ring
    refine ⟨?_, hlc.symm ▸ (by positivity : 0 < h.leadingCoeff * (l : ℚ) ^ k / (lam l : ℚ)), hlc⟩
    change (h.comp (T r l) * Polynomial.C (1 / (lam l : ℚ))).comp (T (-(i : ℤ)) D) =
      Polynomial.C (lam D : ℚ) * (h.comp (T s (l * D)) * Polynomial.C (1 / (lam (l * D) : ℚ)))
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, hT, hmul, Nat.cast_mul]
    have hsc : (1 / (lam l : ℚ)) = (lam D : ℚ) * (1 / ((lam l : ℚ) * (lam D : ℚ))) := by
      field_simp
    rw [hsc, map_mul]
    ring
  · intro A Sl SlD c L hL hS hA A1 x hx y hy hxy
    have he : (L : ℤ) * x + c - ((L : ℤ) * y + c) = (L : ℤ) * (x - y) := by ring
    have hz := hA _ hx _ hy (he.symm ▸ hS _ hxy)
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
