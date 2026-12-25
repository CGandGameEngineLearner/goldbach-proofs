import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Order

/-! The 4-coordinate family in t of an exact word: (t, x(T(t)), y(T(t)), z(T(t))) for integer polynomials
x y z in T (from SurfaceGrowthGap.exact_poly_props) and the substitution T(t) of degree k.
Degree facts needed by countData_of. -/

namespace SurfaceImaginaryGrowth

open Polynomial

/-- The family attached to integer polynomials x y z in T and the substitution Tp. -/
noncomputable def famT (Tp xp yp zp : ℤ[X]) : Fin 4 → ℂ[X] :=
  ![X, (xp.comp Tp).map (Int.castRingHom ℂ), (yp.comp Tp).map (Int.castRingHom ℂ),
    (zp.comp Tp).map (Int.castRingHom ℂ)]

lemma famT_zero (Tp xp yp zp : ℤ[X]) : famT Tp xp yp zp 0 = X := rfl

lemma natDegree_mapc (p : ℤ[X]) : (p.map (Int.castRingHom ℂ)).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) p

lemma famT_deg (Tp xp yp zp : ℤ[X]) (hk : 0 < Tp.natDegree) (hz : 0 < zp.natDegree)
    (hx : xp.natDegree ≤ zp.natDegree) (hy : yp.natDegree ≤ zp.natDegree) :
    (∀ i, (famT Tp xp yp zp i).natDegree ≤ zp.natDegree * Tp.natDegree) ∧
    (famT Tp xp yp zp 3).natDegree = zp.natDegree * Tp.natDegree ∧
    (famT Tp xp yp zp 3).coeff (zp.natDegree * Tp.natDegree) ≠ 0 := by
  have h3 : (famT Tp xp yp zp 3).natDegree = zp.natDegree * Tp.natDegree := by
    simp only [famT, Matrix.cons_val]
    rw [natDegree_mapc, natDegree_comp]
  refine ⟨fun i => ?_, h3, ?_⟩
  · fin_cases i
    · simp only [famT, Fin.zero_eta, Matrix.cons_val_zero, natDegree_X]
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hz.ne' hk.ne')
    · simp only [famT, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [natDegree_mapc, natDegree_comp]
      exact Nat.mul_le_mul_right _ hx
    · simp only [famT]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [natDegree_mapc, natDegree_comp]
      exact Nat.mul_le_mul_right _ hy
    · exact h3.le
  · rw [← h3, coeff_natDegree, leadingCoeff_ne_zero]
    intro h0
    rw [h0, natDegree_zero] at h3
    exact (Nat.mul_ne_zero hz.ne' hk.ne') h3.symm

lemma famT_eval (Tp xp yp zp : ℤ[X]) (t : ℂ) (i : Fin 3) :
    (famT Tp xp yp zp i.succ).eval t =
      ((![xp, yp, zp] i).map (Int.castRingHom ℂ)).eval ((Tp.map (Int.castRingHom ℂ)).eval t) := by
  fin_cases i <;> simp [famT, eval_map, eval₂_comp]

end SurfaceImaginaryGrowth
