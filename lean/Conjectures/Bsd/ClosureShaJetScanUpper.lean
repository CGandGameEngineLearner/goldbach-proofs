import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

/- Adapted from openai/math, lean/OAI/NumberTheory/ShaFiniteness/Jets/
   Jet.lean and Toeplitz.lean, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Apache License 2.0. Modified to recover the coefficient identities locally
   from the seed definitions and use polynomial divisibility directly. -/
open OAI.NumberTheory.ShaFiniteness.Jets Polynomial
open OAI.NumberTheory.ShaFiniteness.Jets.Jet

theorem Conjectures.Bsd.ClosureShaJetScanUpper : (∀ {n : ℕ} {R : Type*} [CommRing R] (s : OAI.NumberTheory.ShaFiniteness.Jets.Jet n R →ₐ[R] OAI.NumberTheory.ShaFiniteness.Jets.Jet n R), OAI.NumberTheory.ShaFiniteness.Jets.Jet.ind ∣ s OAI.NumberTheory.ShaFiniteness.Jets.Jet.ind → ∀ {i j : Fin n}, j < i → OAI.NumberTheory.ShaFiniteness.Jets.Jet.scan s.toLinearMap i j = 0) := by
  intro n R _ s h i j hj
  have ht (p : R[X]) : trunc n p = AdjoinRoot.mk _ p := AdjoinRoot.aeval_eq ..
  have hr (p : Jet n R) : trunc n (Jet.rem p) = p := by
    rw [ht]
    exact AdjoinRoot.mk_leftInverse (monic_X_pow n) p
  have hc (p : R[X]) (k : Fin n) : cf k (trunc n p) = p.coeff k := by
    have e := hr (trunc n p)
    rw [← sub_eq_zero, ← map_sub, ht] at e
    have hd : (X : R[X]) ^ n ∣ Jet.rem (trunc n p) - p := AdjoinRoot.mk_eq_zero.mp e
    change (Jet.rem (trunc n p)).coeff k = p.coeff k
    simpa only [coeff_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd k.val k.isLt
  have hx : trunc n (X : R[X]) = ind := aeval_X _
  have hb (k : Fin n) : Jet.basis (R := R) k = ind ^ k.val := by
    apply coordinates.injective
    funext l
    change cf l (Jet.basis k) = cf l ((ind : Jet n R) ^ k.val)
    rw [← hx, ← map_pow, hc, coeff_X_pow]
    change (Jet.basis (R := R)).repr (Jet.basis k) l = _
    simp [Finsupp.single_apply, Fin.val_inj, eq_comm]
  obtain ⟨q, hq⟩ := h
  change LinearMap.toMatrix Jet.basis Jet.basis s.toLinearMap i.rev j.rev = _
  rw [LinearMap.toMatrix_apply, hb, AlgHom.toLinearMap_apply, map_pow, hq, mul_pow]
  change cf i.rev ((ind : Jet n R) ^ j.rev.val * q ^ j.rev.val) = 0
  rw [← hx, ← map_pow, ← hr (q ^ j.rev.val), ← map_mul, hc]
  exact (X_pow_dvd_iff.mp (dvd_mul_right (X ^ j.rev.val : R[X]) _))
    i.rev.val (Fin.rev_lt_rev.mpr hj)
