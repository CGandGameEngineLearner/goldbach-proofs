import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Descent of principal ideals from all conjugate character readings

A coefficient functional which is the identity on the base ring descends
polynomial ideal membership. Integration over each orbit uses its monic
minimal polynomial and every one of its roots in the splitting field.
-/

noncomputable section
namespace ERH.DKRibet

open Polynomial
variable {B O R T : Type} [CommRing B] [CommRing O] [Algebra B O] [CommRing R] [CommRing T]

private def polynomialFunctional (l : O →ₗ[B] B) (f : O[X]) : B[X] :=
  AddMonoidAlgebra.ofCoeff (f.coeff.mapRange l l.map_zero)

private theorem functional_coeff (l : O →ₗ[B] B) (f : O[X]) (n : ℕ) :
    (polynomialFunctional l f).coeff n = l (f.coeff n) := rfl

private theorem functional_mul (l : O →ₗ[B] B) (f : B[X]) (w : O[X]) :
    polynomialFunctional l (f.map (algebraMap B O) * w) = f * polynomialFunctional l w := by
  ext n
  rw [functional_coeff, coeff_mul, map_sum, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [coeff_map, ← Algebra.smul_def, l.map_smul, functional_coeff, smul_eq_mul]

private theorem functional_map (l : O →ₗ[B] B) (one : l 1 = 1) (f : B[X]) :
    polynomialFunctional l (f.map (algebraMap B O)) = f := by
  ext n
  rw [functional_coeff, coeff_map, Algebra.algebraMap_eq_smul_one, l.map_smul, one, smul_eq_mul, mul_one]

/-- Extend the coefficient map from a surjective polynomial presentation. -/
def extendPolynomialImage (q : B[X] →+* R) (onto : Function.Surjective q)
    (v : O[X] →+* T) (ker : RingHom.ker q ≤ RingHom.ker (v.comp (mapRingHom (algebraMap B O)))) : R →+* T :=
  (Ideal.Quotient.lift _ _ ker).comp (RingHom.quotientKerEquivOfSurjective onto).symm.toRingHom

theorem extendPolynomialImage_apply (q : B[X] →+* R) (onto : Function.Surjective q)
    (v : O[X] →+* T) (ker : RingHom.ker q ≤ RingHom.ker (v.comp (mapRingHom (algebraMap B O)))) (f : B[X]) :
    extendPolynomialImage q onto v ker (q f) = v (f.map (algebraMap B O)) := by
  simp [extendPolynomialImage, RingHom.quotientKerEquivOfSurjective_symm_apply]
  rfl

/-- A single quotient witness over the splitting order gives a single quotient
witness over the base, even when orbit resultants are nonunits. -/
theorem contractPolynomialImage {I : Type} (m : I → B[X]) (q : B[X] →+* R) (onto : Function.Surjective q)
    (v : O[X] →+* T) (surj : Function.Surjective v)
    (base : ∀ f, q f = 0 ↔ ∀ i, m i ∣ f)
    (split : ∀ f, v f = 0 ↔ ∀ i, (m i).map (algebraMap B O) ∣ f)
    (ker : RingHom.ker q ≤ RingHom.ker (v.comp (mapRingHom (algebraMap B O))))
    (l : O →ₗ[B] B) (one : l 1 = 1) (θ : R) :
    (Ideal.span {extendPolynomialImage q onto v ker θ}).comap (extendPolynomialImage q onto v ker) ≤
      Ideal.span {θ} := by
  obtain ⟨g, rfl⟩ := onto θ
  intro x hx
  obtain ⟨f, rfl⟩ := onto x
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hx)
  obtain ⟨w, rfl⟩ := surj z
  simp only [extendPolynomialImage_apply] at hz
  have hzero : v (f.map (algebraMap B O) - g.map (algebraMap B O) * w) = 0 := by
    rw [map_sub, map_mul, hz, sub_self]
  refine Ideal.mem_span_singleton.mpr ⟨q (polynomialFunctional l w), ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub]
  apply (base _).2
  intro i
  obtain ⟨u, hu⟩ := (split _).1 hzero i
  refine ⟨polynomialFunctional l u, ?_⟩
  have commutes (a b : O[X]) :
      polynomialFunctional l (a - b) = polynomialFunctional l a - polynomialFunctional l b := by
    ext n
    simp only [functional_coeff, coeff_sub, map_sub]
  simpa only [commutes, functional_mul, functional_map l one] using congrArg (polynomialFunctional l) hu

/-- Test a monic factor over the integral coefficient order on its full set of
geometric roots. -/
theorem map_dvd_iff_vanishes_at_roots {K : Type} [IsDomain O] [Field K] [IsAlgClosed K] [Algebra O K]
    [FaithfulSMul O K] {m f : O[X]} (monic : m.Monic) (sep : (m.map (algebraMap O K)).Separable) :
    m ∣ f ↔ ∀ x : K, (m.map (algebraMap O K)).IsRoot x → aeval x f = 0 := by
  let inc := algebraMap O K
  rw [← map_dvd_map _ (FaithfulSMul.algebraMap_injective O K) monic]
  constructor
  · intro h x hx
    have hz := hx.dvd h
    simpa [IsRoot.def, eval_map, aeval_def] using hz
  · intro h
    by_cases hf : f.map inc = 0
    · rw [hf]; exact dvd_zero _
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (monic.map inc).ne_zero
    apply (Multiset.le_iff_subset (nodup_roots sep)).2
    intro x hx
    apply (mem_roots hf).2
    simpa [IsRoot.def, eval_map, aeval_def, inc] using h x (isRoot_of_mem_roots hx)

end ERH.DKRibet
