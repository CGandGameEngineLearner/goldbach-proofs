import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Divisors

/-! Jets: the maps B -> Q[T]/(J^3) and Q[T]/(J^2), with S mapped to T/219. -/

open Polynomial

namespace CDB
noncomputable section

def JT (m : ℕ) : ℚ[X] := C 149 + X ^ dd m

abbrev Q3 (m : ℕ) := ℚ[X] ⧸ Ideal.span {JT m ^ 3}
abbrev Q2 (m : ℕ) := ℚ[X] ⧸ Ideal.span {JT m ^ 2}

def mk3 (m : ℕ) : ℚ[X] →+* Q3 m := Ideal.Quotient.mk _
def mk2 (m : ℕ) : ℚ[X] →+* Q2 m := Ideal.Quotient.mk _

theorem span3_le (m : ℕ) : Ideal.span {JT m ^ 3} ≤ Ideal.span {JT m ^ 2} := by
  rw [Ideal.span_singleton_le_span_singleton]; exact ⟨JT m, by ring⟩

def pr (m : ℕ) : Q3 m →+* Q2 m := Ideal.Quotient.factor (span3_le m)

theorem pr_mk (m : ℕ) (a : ℚ[X]) : pr m (mk3 m a) = mk2 m a := Ideal.Quotient.factor_mk _ _

def jj3 (m : ℕ) : Q3 m := mk3 m (JT m)
def jj2 (m : ℕ) : Q2 m := mk2 m (JT m)

theorem jj3_cube (m : ℕ) : jj3 m ^ 3 = 0 := by
  unfold jj3; rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem jj2_sq (m : ℕ) : jj2 m ^ 2 = 0 := by
  unfold jj2; rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- substitution S -> T/219 -/
def sub : ℤ[X] →+* ℚ[X] := eval₂RingHom (Int.castRingHom ℚ[X]) (C (1 / 219) * X)

theorem sub_TT : sub TT = X := by
  simp only [sub, TT, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X]
  rw [← mul_assoc, eq_intCast, show ((219 : ℤ) : ℚ[X]) = C 219 by
    rw [map_ofNat C 219]; norm_cast, ← C_mul]
  norm_num

theorem sub_JJ (m : ℕ) : sub (JJ m) = JT m := by
  simp only [JJ, JT, map_add, map_pow, sub_TT]
  simp [sub, map_ofNat C 149]

theorem sub_gg (m : ℕ) : sub (gg m) = 2 + JT m := by
  rw [gg_eq, map_add, sub_JJ]; simp [sub]

theorem sub_ff (m k : ℕ) : sub (ff m k) = C (eps k : ℚ) * (1 + 2 * X ^ (3 ^ k) * JT m) +
    2 * JT m ^ 3 * (C (rr k : ℚ) + X ^ (2 * k + 2)) := by
  simp only [ff, map_add, map_mul, map_pow, sub_TT, sub_JJ, map_one, map_ofNat]
  simp [sub]

def b3 (m : ℕ) : ℤ[X] →+* Q3 m := (mk3 m).comp sub

theorem b3_gg (m : ℕ) : b3 m (gg m) = 2 + jj3 m := by
  simp [b3, sub_gg, jj3, map_ofNat]

theorem b3_ff (m k : ℕ) : b3 m (ff m k) =
    algebraMap ℚ (Q3 m) (eps k) * (1 + 2 * mk3 m X ^ (3 ^ k) * jj3 m) := by
  have h : mk3 m (JT m ^ 3) = 0 := by rw [map_pow]; exact jj3_cube m
  simp only [b3, RingHom.comp_apply, sub_ff, map_add, map_mul, h, mul_zero, zero_mul, add_zero]
  simp [jj3, mk3, map_ofNat]

theorem nil3 (m : ℕ) (r : Q3 m) : IsNilpotent (jj3 m * r) :=
  ⟨3, by rw [mul_pow, jj3_cube, zero_mul]⟩

theorem unit_c_add (m : ℕ) (c : ℚ) (hc : c ≠ 0) (r : Q3 m) :
    IsUnit (algebraMap ℚ (Q3 m) c + jj3 m * r) :=
  (nil3 m r).isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr hc).map _) (Commute.all _ _)

theorem b3_gg_unit (m : ℕ) : IsUnit (b3 m (gg m)) := by
  rw [b3_gg]
  have := unit_c_add m 2 (by norm_num) 1
  simpa [map_ofNat] using this

theorem b3_ff_unit (m k : ℕ) : IsUnit (b3 m (ff m k)) := by
  rw [b3_ff]
  refine IsUnit.mul ((isUnit_iff_ne_zero.mpr ?_).map _) ?_
  · have := (eps_odd k); intro h; norm_cast at h; rw [h] at this; exact (by decide : ¬ Odd (0 : ℤ)) this
  · have := unit_c_add m 1 one_ne_zero (2 * mk3 m X ^ (3 ^ k))
    rw [map_one] at this; convert this using 2; ring

theorem b3_FF_unit (m : ℕ) : IsUnit (b3 m (FF m)) := by
  unfold FF
  rw [map_mul, map_prod]
  exact (b3_gg_unit m).mul (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb)
    isUnit_one (fun i _ => b3_ff_unit m i))

end
end CDB
