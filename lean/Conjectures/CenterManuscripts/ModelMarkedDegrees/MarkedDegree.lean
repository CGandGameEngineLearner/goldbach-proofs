import Mathlib

noncomputable section
namespace MarkedDegree
open MvPolynomial
abbrev P := MvPolynomial (Fin 2) ℚ

lemma subDegree (p q : P) (h : p.totalDegree ≠ q.totalDegree) :
    (p-q).totalDegree = max p.totalDegree q.totalDegree := by
  have a := totalDegree_add (p-q) q
  have b := totalDegree_sub p (p-q)
  rw [sub_add_cancel] at a
  rw [sub_sub_cancel] at b
  have c := totalDegree_sub p q
  omega

lemma nonzero (p : P) (h : 0 < p.totalDegree) : p ≠ 0 := by
  rintro rfl
  simp at h

def form (f : P) (m k : ℕ) : P :=
  (X 0^m * X 1 - X 0^k)^2 - (X 0^m)^2 * f

lemma square (p : P) (h : p ≠ 0) : (p^2).totalDegree = 2*p.totalDegree := by
  rw [sq,totalDegree_mul_of_isDomain h h,two_mul]

theorem degree (f : P) (hf : f.totalDegree = 3) (m k : ℕ) (h : m+1 ≠ k) :
    (form f m k).totalDegree = max (2 * max (m+1) k) (2*m+3) := by
  have hx : (X 0 : P)^m ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have h1 : ((X 0 : P)^m * X 1).totalDegree = m+1 := by
    rw [totalDegree_mul_of_isDomain hx (X_ne_zero _),totalDegree_X_pow,totalDegree_X]
  have h2 : ((X 0 : P)^m * X 1 - X 0^k).totalDegree = max (m+1) k := by
    rw [subDegree _ _ (by rw [h1,totalDegree_X_pow]; exact h),h1,totalDegree_X_pow]
  have h3 := square ((X 0 : P)^m * X 1 - X 0^k) (nonzero _ (by rw [h2]; omega))
  rw [h2] at h3
  have h4 : (((X 0 : P)^m)^2 * f).totalDegree = 2*m+3 := by
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hx) (nonzero f (by omega)),
      square _ hx,totalDegree_X_pow,hf]
  unfold form
  rw [subDegree _ _ (by rw [h3,h4]; omega),h3,h4]

theorem allDegrees (f : P) (hf : f.totalDegree = 3) (n : ℕ) (hn : 3 ≤ n) :
    ∃ m k, (m = 0 ∨ k = 0) ∧ (form f m k).totalDegree = n := by
  by_cases he : n % 2 = 0
  · refine ⟨0,n/2,Or.inl rfl,?_⟩
    rw [degree f hf _ _ (by omega)]
    omega
  · refine ⟨(n-3)/2,0,Or.inr rfl,?_⟩
    rw [degree f hf _ _ (by omega)]
    omega

end MarkedDegree
