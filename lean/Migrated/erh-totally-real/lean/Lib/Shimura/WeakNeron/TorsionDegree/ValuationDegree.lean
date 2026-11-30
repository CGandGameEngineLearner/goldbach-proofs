import Lib.Shimura.WeakNeron.TorsionDegree.Cone
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # A linear coordinate-degree bound by valuation rings of the cone

For a finite family of frame values `uᵢ` in the function field, a common cone
denominator clears all the inverses. If `uᵢⁿ x` is integral at one such frame in
each valuation ring, a power of that common denominator puts `x` in the
normalization. A single conductor element clears every integral element. Taking
leading coefficients recovers an ordinary polynomial of degree affine-linear in `n`.
-/

noncomputable section
open Polynomial
namespace New.WeakNeron.TorsionDegree

theorem exists_valuation_degree_bound {k L : Type} [Field k] [PerfectField k] [Field L] [Algebra k L]
    {m : ℕ} (r : Fin m → L) [IsFractionRing (MvPolynomial.aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range L]
    {I : Type} [Finite I] (u : I → L) :
    ∃ (a b : ℕ) (c d : L), c ≠ 0 ∧ d ≠ 0 ∧
      ∀ n (x : L), (∀ V : ValuationSubring (RatFunc L),
        (∀ p : coordinateCone k r, algebraMap L[X] (RatFunc L) p.1 ∈ V) →
        ∃ i, u i ≠ 0 ∧ RatFunc.C ((u i)^n * x) ∈ V) →
      c * d^n * x ∈ coordinateSpace k r (a+b*n) := by
  classical
  let R := coordinateCone k r
  let K := RatFunc L
  have : IsFractionRing R K := isFractionRing_coordinateCone r
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun i ↦ RatFunc.C (u i)⁻¹)
  obtain ⟨t,ht,ht'⟩ := exists_normalization_denominator k R K
  have sp : (s.1 : L[X]) ≠ 0 := fun eq ↦ nonZeroDivisors.ne_zero s.2 (Subtype.ext eq)
  have tp : (t : L[X]) ≠ 0 := fun eq ↦ ht (Subtype.ext eq)
  refine ⟨t.1.natDegree,s.1.1.natDegree,t.1.leadingCoeff,s.1.1.leadingCoeff,
    leadingCoeff_ne_zero.mpr tp,leadingCoeff_ne_zero.mpr sp,fun n x hV ↦ ?_⟩
  have integral : IsIntegral R ((algebraMap R K s)^n * RatFunc.C x) := by
    refine (integralClosure R K).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge ?_
    apply Subring.mem_iInf.mpr
    intro V
    have incl (p : R) : algebraMap R K p ∈ V.1 := V.2 (isIntegral_algebraMap : IsIntegral R _)
    obtain ⟨i,hi,hux⟩ := hV V.1 incl
    obtain ⟨y,hy⟩ := hs i
    have hy' : algebraMap R K y = algebraMap R K s * RatFunc.C (u i)⁻¹ := by
      simpa only [Algebra.smul_def] using hy
    have h := V.1.toSubring.mul_mem (V.1.pow_mem (incl y) n) hux
    rw [hy',mul_pow,map_mul,map_pow,← mul_assoc, mul_assoc _ _ ((RatFunc.C (u i))^n),
      ← mul_pow,← map_mul,inv_mul_cancel₀ hi,map_one,one_pow,mul_one] at h
    exact h
  obtain ⟨w,hw⟩ := ht' _ integral
  have poly : w.1 = t.1 * s.1.1 ^ n * C x := by
    apply IsFractionRing.injective L[X] K
    change algebraMap L[X] K w.1 = _
    rw [map_mul,map_mul,map_pow]
    change algebraMap R K w = algebraMap R K t * (algebraMap R K s)^n * RatFunc.C x
    rw [hw,mul_assoc]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have cx : C x ≠ 0 := C_ne_zero.mpr hx
    have bound := coeff_mem_coordinateSpace r w.2 w.1.natDegree
    rw [coeff_natDegree, poly, leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C,
      natDegree_mul (mul_ne_zero tp (pow_ne_zero n sp)) cx, natDegree_mul tp (pow_ne_zero n sp),
      natDegree_pow,natDegree_C,add_zero] at bound
    simpa only [Nat.mul_comm n] using bound

end New.WeakNeron.TorsionDegree
