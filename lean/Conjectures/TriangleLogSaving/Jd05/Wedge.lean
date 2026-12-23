import Mathlib
/- SPDX-License-Identifier: Apache-2.0
   The angular tests below use a five-dimensional variant of the
   four-dimensional method in Je01 (SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365).
   The fifth column tracks the additional redundancy of the new design. -/
namespace Extra

abbrev GVec := Fin 5 → ℤ
def bil (a b : GVec) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3 + a 4*b 4
def minor (a b c : GVec) (i j k : Fin 5) : ℤ :=
  a i*(b j*c k - b k*c j) - a j*(b i*c k - b k*c i) + a k*(b i*c j - b j*c i)
def cofac (a b c d : GVec) (i j k l : Fin 5) : ℤ :=
  a i*minor b c d j k l - a j*minor b c d i k l +
  a k*minor b c d i j l - a l*minor b c d i j k
def normal (a b c d : GVec) : GVec :=
  ![cofac a b c d 1 2 3 4, -cofac a b c d 0 2 3 4, cofac a b c d 0 1 3 4,
    -cofac a b c d 0 1 2 4, cofac a b c d 0 1 2 3]
def vol (a b c d f : GVec) : ℤ := bil (normal a b c d) f

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
lemma cyclic (a b c d f : GVec) : vol b c d f a = vol a b c d f := by
  simp [vol,bil,normal,cofac,minor]
  ring

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
lemma nulls (a b c d : GVec) :
    vol a b c d a = 0 ∧ vol a b c d b = 0 ∧ vol a b c d c = 0 ∧ vol a b c d d = 0 := by
  simp [vol,bil,normal,cofac,minor]
  exact ⟨by ring,by ring,by ring,by ring⟩

def equation (a b c d f : GVec) (x y z t u : ℝ) : Prop :=
  ∀ l, (a l : ℝ)*x + b l*y + c l*z + d l*t + f l*u = 0
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
lemma last_zero {a b c d f : GVec} {x y z t u : ℝ} (h : vol a b c d f ≠ 0)
    (he : equation a b c d f x y z t u) : u = 0 := by
  have ht : (vol a b c d a : ℝ)*x + vol a b c d b*y + vol a b c d c*z +
      vol a b c d d*t + vol a b c d f*u = 0 := by
    unfold vol bil
    push_cast
    linear_combination ((normal a b c d 0:ℤ):ℝ)*he 0 + ((normal a b c d 1:ℤ):ℝ)*he 1 +
      ((normal a b c d 2:ℤ):ℝ)*he 2 + ((normal a b c d 3:ℤ):ℝ)*he 3 +
      ((normal a b c d 4:ℤ):ℝ)*he 4
  obtain ⟨p,q,s,w⟩ := nulls a b c d
  rw [p,q,s,w] at ht
  simp only [Int.cast_zero,zero_mul,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast h)

lemma spin {a b c d f : GVec} {x y z t u : ℝ} (h : vol a b c d f ≠ 0)
    (he : equation a b c d f x y z t u) :
    vol b c d f a ≠ 0 ∧ equation b c d f a y z t u x := by
  refine ⟨by rwa [cyclic],fun l => ?_⟩
  linarith only [he l]

lemma independent {a b c d f : GVec} {x y z t u : ℝ} (h : vol a b c d f ≠ 0)
    (he : equation a b c d f x y z t u) : x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 ∧ u = 0 := by
  obtain ⟨h1,e1⟩ := spin h he
  obtain ⟨h2,e2⟩ := spin h1 e1
  obtain ⟨h3,e3⟩ := spin h2 e2
  obtain ⟨h4,e4⟩ := spin h3 e3
  exact ⟨last_zero h1 e1,last_zero h2 e2,last_zero h3 e3,last_zero h4 e4,last_zero h he⟩
end Extra
