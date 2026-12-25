import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Interface

/-! Closure of Z + Z ω under the ring operations when ω is a root of a monic integer quadratic,
and integrality of values of integer polynomials (needed for the family hypothesis of CountData). -/

namespace SurfaceImaginaryGrowth

open Polynomial

variable {ω : ℂ}

lemma InL.intCast (n : ℤ) : InL ω (n : ℂ) := ⟨n, 0, by simp⟩

lemma InL.add {z w : ℂ} (hz : InL ω z) (hw : InL ω w) : InL ω (z + w) := by
  obtain ⟨x, y, rfl⟩ := hz
  obtain ⟨x', y', rfl⟩ := hw
  exact ⟨x + x', y + y', by push_cast; ring⟩

lemma InL.mul (a c : ℤ) (hq : ω ^ 2 + a * ω + c = 0) {z w : ℂ} (hz : InL ω z) (hw : InL ω w) :
    InL ω (z * w) := by
  obtain ⟨x, y, rfl⟩ := hz
  obtain ⟨x', y', rfl⟩ := hw
  have h2 : ω ^ 2 = - (a : ℂ) * ω - c := by linear_combination hq
  refine ⟨x * x' - y * y' * c, x * y' + y * x' - y * y' * a, ?_⟩
  push_cast
  linear_combination (y : ℂ) * y' * h2

lemma InL.eval_int (a c : ℤ) (hq : ω ^ 2 + a * ω + c = 0) (p : ℤ[X]) {t : ℂ} (ht : InL ω t) :
    InL ω ((p.map (Int.castRingHom ℂ)).eval t) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    rw [Polynomial.map_add, eval_add]
    exact h1.add h2
  | monomial n k =>
    rw [map_monomial, eval_monomial]
    refine InL.mul a c hq (by simpa using InL.intCast (ω := ω) k) ?_
    induction n with
    | zero => simpa using InL.intCast (ω := ω) 1
    | succ m ih =>
      rw [pow_succ]
      exact InL.mul a c hq ih ht

end SurfaceImaginaryGrowth
