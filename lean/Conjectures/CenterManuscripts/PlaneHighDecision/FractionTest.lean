import Conjectures.CenterManuscripts.PlaneHighDecision.Weierstrass
import Mathlib.FieldTheory.AlgebraicClosure

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

structure FracData (K : Type*) [Field K] where
  p : K[X]
  q : K[X]
  d : K[X]

namespace FracData

variable (a : FracData K) (E : Affine K)

noncomputable def value : E.FunctionField :=
  (aeval (U E) a.p + aeval (U E) a.q * V E) / aeval (U E) a.d

def varying : Prop :=
  a.q ≠ 0 ∨ ∃ i j, a.p.coeff i * a.d.coeff j ≠ a.p.coeff j * a.d.coeff i

theorem exists_rep (z : E.FunctionField) :
    ∃ b : FracData K, b.d ≠ 0 ∧ b.value E = z := by
  obtain ⟨p, q, d, hd, he⟩ := represent E z
  exact ⟨⟨p, q, d⟩, hd, he.symm⟩

theorem denominator_ne (hd : a.d ≠ 0) : aeval (U E) a.d ≠ 0 :=
  fun he => trU E ⟨a.d, hd, he⟩

theorem constant_iff (hd : a.d ≠ 0) (c : K) :
    a.value E = algebraMap K E.FunctionField c ↔ a.p = C c * a.d ∧ a.q = 0 := by
  rw [value, div_eq_iff (a.denominator_ne E hd)]
  constructor
  · intro he
    have hzero : (a.p - C c * a.d) • (1 : E.CoordinateRing) +
        a.q • CoordinateRing.mk E Y = 0 := by
      apply IsFractionRing.injective E.CoordinateRing E.FunctionField
      rw [eval_pair, map_zero, map_sub, map_mul, aeval_C, sub_add_eq_add_sub, he, sub_self]
    obtain ⟨hp, hq⟩ := CoordinateRing.smul_basis_eq_zero hzero
    exact ⟨sub_eq_zero.mp hp, hq⟩
  · rintro ⟨hp, hq⟩
    rw [hp, hq, map_zero, zero_mul, add_zero, map_mul, aeval_C]

theorem fixed_iff (hd : a.d ≠ 0) :
    ¬a.varying ↔ ∃ c : K, a.p = C c * a.d ∧ a.q = 0 := by
  constructor
  · intro h
    have hj := leadingCoeff_ne_zero.mpr hd
    refine ⟨a.p.coeff a.d.natDegree / a.d.leadingCoeff, ?_,
      not_not.mp (fun hn => h (Or.inl hn))⟩
    ext i
    rw [coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hj, leadingCoeff]
    exact not_not.mp fun hn => h (Or.inr ⟨_, _, hn⟩)
  · rintro ⟨c, hp, hq⟩ (hn | ⟨i, j, hn⟩)
    · exact hn hq
    · apply hn
      rw [hp, coeff_C_mul, coeff_C_mul]
      ring

theorem varying_iff [IsAlgClosed K] (hd : a.d ≠ 0) :
    a.varying ↔ ¬IsAlgebraic K (a.value E) := by
  have he : IsAlgebraic K (a.value E) ↔ ¬a.varying := by
    rw [fixed_iff a hd]
    constructor
    · intro h
      have hm := mem_algebraicClosure_iff.mpr h
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E.FunctionField)] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
      exact ⟨c, (a.constant_iff E hd c).mp hc.symm⟩
    · rintro ⟨c, hc⟩
      rw [(a.constant_iff E hd c).mpr hc]
      exact isAlgebraic_algebraMap _
  rw [he, not_not]

end FracData
end Conjectures.CenterManuscripts.PlaneHighAux
