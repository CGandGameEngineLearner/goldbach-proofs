import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

/- Adapted from openai/math, lean/OAI/NumberTheory/ShaFiniteness/Jets/Jet.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0.
   Modified to use the seed remainder directly and local lemmas. -/
open OAI.NumberTheory.ShaFiniteness.Jets Polynomial
open OAI.NumberTheory.ShaFiniteness.Jets.Jet

theorem Conjectures.Bsd.ClosureShaJetUnitIff : (∀ {n : ℕ} [NeZero n] {R : Type*} [CommRing R] {p : OAI.NumberTheory.ShaFiniteness.Jets.Jet n R}, IsUnit p ↔ IsUnit (OAI.NumberTheory.ShaFiniteness.Jets.Jet.cf (0 : Fin n) p)) := by
  intro n _ R _ p
  have htr (q : Jet n R) : trunc n (Jet.rem q) = q := by
    rw [show trunc n (Jet.rem q) = AdjoinRoot.mk _ (Jet.rem q) from AdjoinRoot.aeval_eq ..]
    exact AdjoinRoot.mk_leftInverse (monic_X_pow n) q
  have aug (q : Jet n R) : augmentation n q = cf 0 q := by
    change augmentation n q = (Jet.rem q).coeff 0
    calc
      _ = augmentation n (trunc n (Jet.rem q)) := by rw [htr]
      _ = (Jet.rem q).eval₂ (RingHom.id _) 0 := by
        rw [show trunc n (Jet.rem q) = AdjoinRoot.mk _ (Jet.rem q) from AdjoinRoot.aeval_eq ..]
        exact AdjoinRoot.lift_mk (h := by simp [NeZero.ne n]) _
      _ = _ := by simp
  refine ⟨fun h => aug p ▸ h.map (augmentation n), fun h => ?_⟩
  have hd : X ∣ Jet.rem p - C (cf 0 p) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero]
    exact sub_self _
  have dv := map_dvd (trunc n) hd
  rw [map_sub, htr, show trunc n (C (cf 0 p)) = con n (cf 0 p) from aeval_C ..] at dv
  have hx : (trunc n (X : R[X])) ^ n = 0 := by
    rw [← map_pow, show trunc n (X ^ n : R[X]) = AdjoinRoot.mk _ (X ^ n : R[X]) from
      AdjoinRoot.aeval_eq ..]
    exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have nil : IsNilpotent (p - con n (cf 0 p)) :=
    ⟨n, zero_dvd_iff.mp (by simpa only [hx] using pow_dvd_pow_of_dvd dv n)⟩
  simpa using nil.isUnit_add_left_of_commute (h.map (con n)) (Commute.all ..)
