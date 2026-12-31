import Conjectures.TriangleLogSaving.Eg05.CubicBox

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {S M T W A F D E a b c d i j : ℕ} {x : Seed}

lemma product_four (h₁ : i*A ≤ j*a) (h₂ : i*F ≤ j*b)
    (h₃ : i*D ≤ j*c) (h₄ : i*E ≤ j*d) :
    i^4*(A*F*D*E) ≤ j^4*(a*b*(c*d)) := by
  have he := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ h₄)
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

lemma product_four' (h₁ : i*a ≤ j*A) (h₂ : i*b ≤ j*F)
    (h₃ : i*c ≤ j*D) (h₄ : i*d ≤ j*E) :
    i^4*(a*b*(c*d)) ≤ j^4*(A*F*D*E) := by
  rw [←mul_assoc (a*b),mul_assoc (A*F)]
  exact product_four h₁ h₂ h₃ h₄

lemma Located.det (h : Located A F D E x) :
    2*(↑(A*F*D*E:ℕ):ℤ) ≤ 5*(lift x).det ∧
    5*(lift x).det ≤ 3*(↑(A*F*D*E:ℕ):ℤ) := by
  have h₀ : (x.b*x.c*(x.e*x.h)) = x.c*x.b*(x.h*x.e) := by ring
  have h₁ := product_four (high_bounds h.a).1.le (high_bounds h.f).1.le
    (high_bounds h.d).1.le (high_bounds h.g).1.le
  have h₂ := product_four' (high_bounds h.a).2 (high_bounds h.f).2
    (high_bounds h.d).2 (high_bounds h.g).2
  have h₃ : 100^4*(A*F*D*E) ≤ 100^4*(x.c*x.b*(x.h*x.e)) :=
    product_four (Nat.mul_le_mul_left _ (low_bounds h.c).1.le)
      (Nat.mul_le_mul_left _ (low_bounds h.b).1.le)
      (Nat.mul_le_mul_left _ (low_bounds h.h).1.le)
      (Nat.mul_le_mul_left _ (low_bounds h.e).1.le)
  have h₄ := product_four' (low_bounds h.c).2 (low_bounds h.b).2
    (low_bounds h.h).2 (low_bounds h.e).2
  have he : (lift x).det = (↑(x.a*x.f*(x.d*x.g):ℕ):ℤ) - ↑(x.c*x.b*(x.h*x.e):ℕ) := by
    rw [←h₀]
    simp only [Oct.det,Oct.X,Oct.Y,lift,Oct.map,Nat.cast_mul]
  rw [he]
  norm_num only [Nat.reducePow] at h₁ h₂ h₃ h₄
  omega

lemma Coord.product {L H : ℕ} {t : ℤ} (h : Coord S M A a)
    (g : CubicBounds S M H t) (he : L = A*H) :
    (L:ℤ) ≤ 20*((a:ℤ)*t) := by
  have hp : 0 ≤ t := by have := g.low; omega
  rw [he,Nat.cast_mul]
  exact le_trans (mul_le_mul (by exact_mod_cast h.lo.le : (A:ℤ) ≤ a)
    g.low (by positivity) (by positivity)) (le_of_eq (by ring))

end EG05
end
