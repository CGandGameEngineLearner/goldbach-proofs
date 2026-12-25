import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaUnitCubes
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748UnitClassCoordinates

/-! Interpreting the finite Eisenstein coordinate computation in a local ring. -/

namespace OEIS.A060748

open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Interpret an integer coordinate pair in a ring containing `w`. -/
def eisensteinPairEval (w : R) (p : ℤ × ℤ) : R :=
  (p.1 : R) + p.2 * w

theorem eisensteinPairEval_map (f : R →+* S) (w : R) (p : ℤ × ℤ) :
    f (eisensteinPairEval w p) = eisensteinPairEval (f w) p := by
  simp [eisensteinPairEval]

theorem eisensteinPairEval_mul {w : R} (hw : w ^ 2 + w + 1 = 0) (p q : ℤ × ℤ) :
    eisensteinPairEval w (eisensteinCoordMul p q) =
      eisensteinPairEval w p * eisensteinPairEval w q := by
  simp only [eisensteinPairEval, eisensteinCoordMul, Int.cast_sub, Int.cast_mul, Int.cast_add]
  linear_combination -((p.2 : R) * (q.2 : R)) * hw

def eisensteinNineIdeal (R : Type*) [CommRing R] : Ideal R :=
  Ideal.span ({(9 : R)} : Set R)

def eisensteinEvalNine (w : R) (p : EisensteinModNine) : R ⧸ eisensteinNineIdeal R :=
  Ideal.Quotient.mk _ (eisensteinPairEval w (eisensteinLiftNine p))

theorem eisensteinEvalNine_reduce (w : R) (p : ℤ × ℤ) :
    eisensteinEvalNine w (eisensteinReduceNine p) =
      Ideal.Quotient.mk (eisensteinNineIdeal R) (eisensteinPairEval w p) := by
  have h₁ : (((p.1 % 9).toNat : ℕ) : ℤ) - p.1 = -(9 * (p.1 / 9)) := by omega
  have h₂ : (((p.2 % 9).toNat : ℕ) : ℤ) - p.2 = -(9 * (p.2 / 9)) := by omega
  have h₁' : ((p.1 % 9).toNat : R) - (p.1 : R) = -(9 * ((p.1 / 9 : ℤ) : R)) := by
    simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      using congrArg (fun n : ℤ => (n : R)) h₁
  have h₂' : ((p.2 % 9).toNat : R) - (p.2 : R) = -(9 * ((p.2 / 9 : ℤ) : R)) := by
    simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      using congrArg (fun n : ℤ => (n : R)) h₂
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨-eisensteinPairEval w (p.1 / 9, p.2 / 9), ?_⟩
  simp only [eisensteinPairEval, eisensteinLiftNine, eisensteinReduceNine, Int.cast_natCast]
  linear_combination h₁' + w * h₂'

theorem eisensteinEvalNine_mul {w : R} (hw : w ^ 2 + w + 1 = 0) (p q : EisensteinModNine) :
    eisensteinEvalNine w (eisensteinMulNine p q) =
      eisensteinEvalNine w p * eisensteinEvalNine w q := by
  rw [eisensteinMulNine, eisensteinEvalNine_reduce, eisensteinPairEval_mul hw, map_mul]
  rfl

theorem eisensteinEvalNine_neg (w : R) (p : EisensteinModNine) :
    eisensteinEvalNine w (eisensteinNegNine p) = -eisensteinEvalNine w p := by
  rw [eisensteinNegNine, eisensteinEvalNine_reduce, eisensteinEvalNine, ← map_neg]
  congr 1
  simp only [eisensteinPairEval, eisensteinLiftNine, Int.cast_neg]
  ring

theorem eisensteinEvalNine_cube {w : R} (hw : w ^ 2 + w + 1 = 0) (p : EisensteinModNine) :
    eisensteinEvalNine w (eisensteinCubeNine p) = eisensteinEvalNine w p ^ 3 := by
  rw [eisensteinCubeNine, eisensteinEvalNine_mul hw, eisensteinEvalNine_mul hw]
  ring

variable [HenselianLocalRing R]

/-- A cube congruence after dividing by a unit lifts to a cube factor. -/
theorem eisenstein_unit_mul_cube_of_mod_nine {w a : R} (hw : w ^ 2 + w + 1 = 0)
    (hwmax : 1 - w ∈ maximalIdeal R) (ha : IsUnit a) (q : Rˣ) (z : R)
    (h : Ideal.Quotient.mk (eisensteinNineIdeal R) a =
      Ideal.Quotient.mk (eisensteinNineIdeal R) ((q : R) * z ^ 3)) :
    ∃ u : R, a = (q : R) * u ^ 3 := by
  let f := Ideal.Quotient.mk (eisensteinNineIdeal R)
  let qInv : R := ↑(q⁻¹)
  have hinv : (q : R) * qInv = 1 := q.mul_inv
  have hquot : f (a * qInv) = (f z) ^ 3 := calc
    f (a * qInv) = f ((q : R) * z ^ 3) * f qInv := by rw [map_mul, h]
    _ = f (((q : R) * z ^ 3) * qInv) := (map_mul f _ _).symm
    _ = (f z) ^ 3 := by rw [mul_right_comm, hinv, one_mul, map_pow]
  have hunit : IsUnit (a * qInv) := ha.mul (q⁻¹).isUnit
  obtain ⟨u, hu⟩ := (eisenstein_unit_cube_iff_mod_nine hw hwmax hunit).mpr ⟨f z, hquot.symm⟩
  refine ⟨u, ?_⟩
  rw [hu, mul_left_comm, hinv, mul_one]

/-- Opposite signs of a quotient representative give the same lifted cube class. -/
theorem eisenstein_unit_mul_cube_of_signed_mod_nine {w a b : R} (hw : w ^ 2 + w + 1 = 0)
    (hwmax : 1 - w ∈ maximalIdeal R) (ha : IsUnit a) (hb : IsUnit b)
    (h : Ideal.Quotient.mk (eisensteinNineIdeal R) a =
          Ideal.Quotient.mk (eisensteinNineIdeal R) b ∨
        Ideal.Quotient.mk (eisensteinNineIdeal R) a =
          -Ideal.Quotient.mk (eisensteinNineIdeal R) b) :
    ∃ u : R, a = b * u ^ 3 := by
  obtain ⟨q, rfl⟩ := hb
  rcases h with h | h
  · apply eisenstein_unit_mul_cube_of_mod_nine hw hwmax ha q 1
    simpa using h
  · apply eisenstein_unit_mul_cube_of_mod_nine hw hwmax ha q (-1)
    simpa [pow_succ] using h

end OEIS.A060748

#print axioms OEIS.A060748.eisensteinEvalNine_reduce
#print axioms OEIS.A060748.eisensteinEvalNine_mul
#print axioms OEIS.A060748.eisenstein_unit_mul_cube_of_signed_mod_nine
