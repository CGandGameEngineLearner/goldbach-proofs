import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Ring

namespace PolynomialMapsFromAlpoge

/-- For the homogeneous sum of two powers, clearing denominators preserves
collisions. In particular, the degree-seven Zagier question can be checked
on integer pairs. -/
theorem rat_pow_pair_injective_iff_int (n : ℕ) (c : ℤ) :
    (Function.Injective fun p : ℚ × ℚ => p.1 ^ n + (c : ℚ) * p.2 ^ n) ↔
      (Function.Injective fun p : ℤ × ℤ => p.1 ^ n + c * p.2 ^ n) := by
  constructor
  · intro h x y hxy
    have hxy' : ((x.1 : ℚ), (x.2 : ℚ)) = ((y.1 : ℚ), (y.2 : ℚ)) := by
      apply h
      change (x.1 : ℚ) ^ n + (c : ℚ) * (x.2 : ℚ) ^ n =
        (y.1 : ℚ) ^ n + (c : ℚ) * (y.2 : ℚ) ^ n
      exact_mod_cast hxy
    exact Prod.ext (Int.cast_inj.mp (congrArg Prod.fst hxy'))
      (Int.cast_inj.mp (congrArg Prod.snd hxy'))
  · intro h x y hxy
    let v : Fin 4 → ℚ := ![x.1, x.2, y.1, y.2]
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors ℤ) v
    choose z hz using hd
    have hscale (i : Fin 4) : (z i : ℚ) = (d.val : ℚ) * v i := by
      simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom] using hz i
    have hne : (d.val : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    change x.1 ^ n + (c : ℚ) * x.2 ^ n = y.1 ^ n + (c : ℚ) * y.2 ^ n at hxy
    have hs : z 0 ^ n + c * z 1 ^ n = z 2 ^ n + c * z 3 ^ n := by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, hscale]
      change ((d.val : ℚ) * x.1) ^ n + (c : ℚ) * ((d.val : ℚ) * x.2) ^ n =
        ((d.val : ℚ) * y.1) ^ n + (c : ℚ) * ((d.val : ℚ) * y.2) ^ n
      calc
        _ = (d.val : ℚ) ^ n * (x.1 ^ n + (c : ℚ) * x.2 ^ n) := by
          simp only [mul_pow]
          ring
        _ = (d.val : ℚ) ^ n * (y.1 ^ n + (c : ℚ) * y.2 ^ n) :=
          congrArg _ hxy
        _ = _ := by
          simp only [mul_pow]
          ring
    have hzPairs : (z 0, z 1) = (z 2, z 3) := h hs
    have hfirst := congrArg (fun p : ℤ × ℤ => (p.1 : ℚ)) hzPairs
    have hsecond := congrArg (fun p : ℤ × ℤ => (p.2 : ℚ)) hzPairs
    change (z 0 : ℚ) = (z 2 : ℚ) at hfirst
    change (z 1 : ℚ) = (z 3 : ℚ) at hsecond
    rw [hscale, hscale] at hfirst hsecond
    exact Prod.ext (mul_left_cancel₀ hne hfirst) (mul_left_cancel₀ hne hsecond)

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.rat_pow_pair_injective_iff_int
