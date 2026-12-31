
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.Taylor


noncomputable section
namespace LFInfra.Excursion
variable {K G : Type*} [Field K] [Group G]
namespace Pseudo2
variable {P : Pseudo2 K G}

/-- Ordered distinct roots at one element. -/
structure Split (P : Pseudo2 K G) where
  u : G
  l : K
  m : K
  ne : l ≠ m
  tr : P.t u = l + m
  det : P.d u = l * m

namespace Split
variable (s : Split P)

def a (g : G) := (P.t (s.u*g) - s.m * P.t g) / (s.l - s.m)
def b (g : G) := P.t g - s.a g
def c (g h : G) := s.a (g*h) - s.a g * s.a h

lemma proj (g : G) : P.t (s.u*g) = (s.l - s.m) * s.a g + s.m * P.t g := by
  unfold a
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr s.ne), sub_add_cancel]

lemma a_one : s.a 1 = 1 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr s.ne)
  have h := s.proj 1
  rw [mul_one, P.one, s.tr] at h
  linear_combination -h

lemma swap (g h : G) : s.c g h = s.b (h*g) - s.b h * s.b g := by
  have H := P.cubic s.u g h
  rw [P.cyc (g*s.u) h, ← mul_assoc, P.cyc (h*g) s.u, mul_assoc s.u,
    s.proj, s.proj, s.proj, s.proj, s.tr, P.cyc h g] at H
  apply mul_left_cancel₀ (sub_ne_zero.mpr s.ne)
  unfold b c
  rw [P.cyc h g]
  linear_combination H

lemma polarA (x y g h : G) :
    s.a (g*x*y*h) + s.a (g*y*x*h) = P.t x * s.a (g*y*h) +
    P.t y * s.a (g*x*h) + (P.t (x*y) - P.t x * P.t y) * s.a (g*h) := by
  have H := P.polar x y (s.u*g) h
  simp only [mul_assoc, s.proj] at H
  have J := P.polar x y g h
  simp only [mul_assoc] at J ⊢
  apply mul_left_cancel₀ (sub_ne_zero.mpr s.ne)
  linear_combination H - s.m * J

variable [CharZero K]

private lemma sandwichT (g h : G) :
    P.t (s.u*g*s.u*h) = P.t (s.u*g) * P.t (s.u*h) +
      P.d s.u * (P.t (g*h) - P.t g * P.t h) := by
  have H := P.cubic s.u g (s.u*h)
  have J := P.chTrace s.u 1 h
  have L := P.chTrace s.u g h
  simp only [one_mul, ← mul_assoc] at H J L
  linear_combination H + P.t g * J - L

lemma sandwich (g h : G) :
    s.a (g*s.u*h) = (s.l - s.m) * s.a g * s.a h + s.m * s.a (g*h) := by
  have H := s.sandwichT g h
  rw [mul_assoc (s.u*g), mul_assoc s.u, s.proj, s.proj, s.proj, s.det] at H
  have J := P.cubic s.u g h
  rw [mul_assoc s.u, s.proj, s.tr, s.proj, s.proj] at J
  apply mul_left_cancel₀ (sub_ne_zero.mpr s.ne)
  rw [mul_assoc g s.u] at J ⊢
  linear_combination H - s.m * J

lemma triple (g h k : G) :
    s.a (g*h*k) = s.a g * s.a (h*k) + s.a (g*h) * s.a k +
      s.b h * s.a (g*k) - s.a g * s.a k * P.t h := by
  have H := s.polarA s.u h g k
  rw [mul_assoc (g*s.u), s.sandwich, s.sandwich, s.tr, s.sandwich, s.proj] at H
  apply mul_left_cancel₀ (sub_ne_zero.mpr s.ne)
  rw [← mul_assoc g h k] at H
  unfold b
  linear_combination -H

lemma left (g h k : G) : s.c (g*h) k = s.a g * s.c h k + s.b h * s.c g k := by
  unfold c
  rw [s.triple]
  unfold b
  ring

lemma right (g h k : G) : s.c g (h*k) = s.c g h * s.a k + s.b h * s.c g k := by
  unfold c
  rw [← mul_assoc, s.triple]
  unfold b
  ring

lemma rankOne (g h i j : G) : s.c g h * s.c i j = s.c g j * s.c i h := by
  have H := congrArg (fun x => s.c x j) (mul_assoc g h i)
  change s.c (g*h*i) j = s.c (g*(h*i)) j at H
  rw [s.left, s.left, s.left g (h*i), s.left h i, show s.a (g*h) = s.c g h +
    s.a g * s.a h by simp [c], show s.b (h*i) = s.c i h + s.b h * s.b i by
      rw [s.swap, sub_add_cancel]] at H
  linear_combination H

lemma prod_det (g : G) : s.a g * s.b g - s.c g g = P.d g := by
  have h := s.swap g g
  unfold b c at *
  linear_combination (-P.newton g - h) / 2

lemma a_u : s.a s.u = s.l := by
  have H := s.sandwich 1 1
  rw [one_mul, mul_one, one_mul, s.a_one] at H
  linear_combination H

lemma cu (g : G) : s.c s.u g = 0 ∧ s.c g s.u = 0 := by
  have H := s.sandwich 1 g
  have J := s.sandwich g 1
  simp only [one_mul, mul_one, s.a_one] at H J
  unfold c
  rw [s.a_u]
  constructor
  · linear_combination H
  · linear_combination J

end Split
end Pseudo2
end LFInfra.Excursion
