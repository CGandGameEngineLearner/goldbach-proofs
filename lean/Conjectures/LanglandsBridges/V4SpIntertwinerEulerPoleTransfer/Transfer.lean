import Mathlib
namespace IE

theorem transfer (gk : ℕ → PowerSeries ℂ) (z : ℂ) (u : PowerSeries ℂ)
    (P Q : Polynomial ℂ) (w : ℕ)
    (hu : ∀ j (T : PowerSeries ℂ), PowerSeries.coeff j (T * gk j) = PowerSeries.coeff j (T*u))
    (hp : P.eval z ≠ 0) (hq : Q ≠ 0) (he : Q.rootMultiplicity z = w)
    (ht : (Q : PowerSeries ℂ) * u = (P : PowerSeries ℂ)) :
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ξ : W) (ℓ : Module.Dual ℂ W)
        (S : Type) [Fintype S] (vol : S → ℝ) (N D : Polynomial ℂ),
        let C := (∏ v, (vol v : ℂ)) * ℓ ξ
        ℓ ξ ≠ 0 → (∀ v, 0 < vol v) → D ≠ 0 →
        (∀ j, N.coeff j = C * PowerSeries.coeff j ((D : PowerSeries ℂ) * gk j)) →
        N ≠ 0 ∧ N * Q = Polynomial.C C * D * P ∧
        D.rootMultiplicity z = N.rootMultiplicity z + w ∧
          (D.rootMultiplicity z ≤ N.rootMultiplicity z + 1 → w ≤ 1) := by
  intro W _ _ ξ ℓ S _ vol N D C hl hv hd hn
  have hc : C ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun v _ =>
    Complex.ofReal_ne_zero.mpr (hv v).ne')) hl
  have hN : (N : PowerSeries ℂ) = PowerSeries.C C * ((D : PowerSeries ℂ) * u) := by
    apply PowerSeries.ext
    intro j
    rw [Polynomial.coeff_coe,hn,hu,PowerSeries.coeff_C_mul]
  have h : N * Q = Polynomial.C C * D * P := by
    have eq : ((N * Q : Polynomial ℂ) : PowerSeries ℂ) =
        ((Polynomial.C C * D * P : Polynomial ℂ) : PowerSeries ℂ) := by
      rw [Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_C,hN,← ht]
      ring
    ext j
    simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff j) eq
  have hp' : P ≠ 0 := fun e => hp (by rw [e,Polynomial.eval_zero])
  have hnz := mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hd) hp'
  have hnz' : N*Q ≠ 0 := h.symm ▸ hnz
  have hw := congrArg (Polynomial.rootMultiplicity z) h
  rw [Polynomial.rootMultiplicity_mul hnz',Polynomial.rootMultiplicity_mul hnz,
    Polynomial.rootMultiplicity_C_mul hc, Polynomial.rootMultiplicity_eq_zero
      (show ¬P.IsRoot z from hp), add_zero,he] at hw
  exact ⟨left_ne_zero_of_mul hnz',h,hw.symm,fun h => by omega⟩
end IE