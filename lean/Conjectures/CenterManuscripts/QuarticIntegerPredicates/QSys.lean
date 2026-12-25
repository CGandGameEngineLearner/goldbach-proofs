import Mathlib

/-!
The quadratic system for quartic-integer-predicates, in nine integer unknowns.
Variable 0 is N, variables 1 to 4 are a b c d, then v u p e.
The equations say v = N - 1 - 5 (a^2+b^2+c^2+d^2), u = N v, p = N - 2 - 5 e and
u p = 0, so N is a projection value exactly when N = 0, or N = 5 k + 1 with k
natural, or N = 5 k + 2 with k an integer.
-/

noncomputable section

namespace QIP

open MvPolynomial

def g1 : MvPolynomial (Fin (8 + 1)) ℤ :=
  X 5 - X 0 + C 1 + C 5 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2)

def g2 : MvPolynomial (Fin (8 + 1)) ℤ := X 6 - X 0 * X 5

def g3 : MvPolynomial (Fin (8 + 1)) ℤ := X 7 - X 0 + C 2 + C 5 * X 8

def g4 : MvPolynomial (Fin (8 + 1)) ℤ := X 6 * X 7

open Classical in
def sysH : Finset (MvPolynomial (Fin (8 + 1)) ℤ) := {g1, g2, g3, g4}

section Deg

variable {σ : Type*}

theorem dg_add {p q : MvPolynomial σ ℤ} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p + q).totalDegree ≤ n :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem dg_sub {p q : MvPolynomial σ ℤ} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ n :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem dg_X (s : σ) {n : ℕ} (hn : 1 ≤ n) : (X s : MvPolynomial σ ℤ).totalDegree ≤ n := by
  rw [totalDegree_X]; exact hn

theorem dg_C (c : ℤ) (n : ℕ) : (C c : MvPolynomial σ ℤ).totalDegree ≤ n := by
  rw [totalDegree_C]; exact Nat.zero_le n

theorem dg_XX (s t : σ) : (X s * X t : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

theorem dg_sq (s : σ) : ((X s) ^ 2 : MvPolynomial σ ℤ).totalDegree ≤ 2 := by
  rw [sq]; exact dg_XX s s

theorem dg_mulC (c : ℤ) {p : MvPolynomial σ ℤ} {n : ℕ} (hp : p.totalDegree ≤ n) :
    (C c * p).totalDegree ≤ n :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)

end Deg

theorem sysH_deg : ∀ g ∈ sysH, g.totalDegree ≤ 2 := by
  have hx : ∀ k : Fin (8 + 1), (X k : MvPolynomial (Fin (8 + 1)) ℤ).totalDegree ≤ 2 :=
    fun k => dg_X _ (by norm_num)
  intro g hg
  simp only [sysH, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact dg_add (dg_add (dg_sub (hx _) (hx _)) (dg_C _ _))
      (dg_mulC _ (dg_add (dg_add (dg_add (dg_sq _) (dg_sq _)) (dg_sq _)) (dg_sq _)))
  · exact dg_sub (hx _) (dg_XX _ _)
  · exact dg_add (dg_add (dg_sub (hx _) (hx _)) (dg_C _ _)) (dg_mulC _ (hx _))
  · exact dg_XX _ _

/-- The projection set. -/
def S0 (N : ℤ) : Prop := N = 0 ∨ (∃ k : ℕ, N = 5 * k + 1) ∨ ∃ k : ℤ, N = 5 * k + 2

theorem sysH_eval (n : Fin (8 + 1) → ℤ) :
    (∀ g ∈ sysH, eval n g = 0) ↔
      (n 5 - n 0 + 1 + 5 * (n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2) = 0 ∧
       n 6 - n 0 * n 5 = 0 ∧ n 7 - n 0 + 2 + 5 * n 8 = 0 ∧ n 6 * n 7 = 0) := by
  simp only [sysH, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    g1, g2, g3, g4, map_sub, map_add, map_mul, map_pow, eval_X, eval_C]

theorem sysH_iff (N : ℤ) :
    (∃ n : Fin (8 + 1) → ℤ, n 0 = N ∧ ∀ g ∈ sysH, eval n g = 0) ↔ S0 N := by
  constructor
  · rintro ⟨n, hn0, hn⟩
    obtain ⟨h1, h2, h3, h4⟩ := (sysH_eval n).1 hn
    have hprod : n 0 * (n 0 - 1 - 5 * (n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2)) *
        (n 0 - 2 - 5 * n 8) = 0 := by
      have e5 : n 5 = n 0 - 1 - 5 * (n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2) := by linarith
      have e6 : n 6 = n 0 * n 5 := by linarith
      have e7 : n 7 = n 0 - 2 - 5 * n 8 := by linarith
      rw [e6, e7, e5] at h4
      exact h4
    rw [hn0] at hprod
    rcases mul_eq_zero.1 hprod with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · right; left
        have hs : 0 ≤ n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2 := by positivity
        refine ⟨(n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2).toNat, ?_⟩
        rw [Int.toNat_of_nonneg hs]
        linarith
    · right; right
      exact ⟨n 8, by linarith⟩
  · intro hS
    have build : ∀ a b c d e : ℤ, N * (N - 1 - 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) *
        (N - 2 - 5 * e) = 0 →
        ∃ n : Fin (8 + 1) → ℤ, n 0 = N ∧ ∀ g ∈ sysH, eval n g = 0 := by
      intro a b c d e hz
      let s : ℤ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
      refine ⟨![N, a, b, c, d, N - 1 - 5 * s, N * (N - 1 - 5 * s), N - 2 - 5 * e, e], rfl, ?_⟩
      rw [sysH_eval]
      simp only [Matrix.cons_val, Matrix.cons_val_zero]
      refine ⟨by ring, by ring, by ring, ?_⟩
      linear_combination hz
    rcases hS with h | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact build 0 0 0 0 0 (by rw [h]; ring)
    · obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares k
      refine build a b c d 0 ?_
      have : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) = k := by
        rw [← habcd]; push_cast; ring
      rw [this, hk]; ring
    · exact build 0 0 0 0 k (by rw [hk]; ring)

end QIP

end
