import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale

/- Coarse comparison on the predicates used by W1.
   Adapted from openai/math, OAI.NumberTheory.RankCircuits.Trop.Basic,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.Growth

variable {K : Type*} [Field K] [LinearOrder K]

def scale (g : K) := max 2 |g|

variable [IsStrictOrderedRing K] {x y z w g g' : K}

omit [IsStrictOrderedRing K] in
theorem two_le_scale (g : K) : 2 ≤ scale g := le_max_left _ _

theorem scale_pos (g : K) : 0 < scale g := lt_of_lt_of_le zero_lt_two (two_le_scale g)

namespace Grow

omit [IsStrictOrderedRing K] in
theorem of_abs_le (h : |x| ≤ |y|) : Grow g x y := ⟨0, by simpa using h⟩

omit [IsStrictOrderedRing K] in
theorem refl (x : K) : Grow g x x := of_abs_le le_rfl

omit [IsStrictOrderedRing K] in
theorem rfl : Grow g x x := refl x

theorem trans (h : Grow g x y) (h' : Grow g y z) : Grow g x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, hm.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)

theorem zero (y : K) : Grow g 0 y := of_abs_le <| by simp

theorem eq_zero (h : Grow g x 0) : x = 0 := by
  obtain ⟨_, h⟩ := h
  simpa using h

theorem nonzero (h : Grow g x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro e
  subst y
  exact hx h.eq_zero

theorem mul (h : Grow g x y) (h' : Grow g z w) : Grow g (x*z) (y*w) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [abs_mul, abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hm hn (abs_nonneg z) ((abs_nonneg x).trans hm)

theorem pow (h : Grow g x y) (n : ℕ) : Grow g (x^n) (y^n) := by
  induction n with
  | zero => simpa using (refl (g := g) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Grow
end Conjectures.Bsd.ShaAvArenaV2.Growth
