import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalConst
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LocalMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMain

/-!
Readings (eval24) modulo one place `f = (T - c)^2 - r`.

Over `ℚ[T]`: if `u ≡ E(F α', F β', F γ') (mod f^(n+1))`, `u = F^n X`, the centres satisfy
`(α', β', γ') ≡ D (ρ, b, 1) (mod f^(n+1))`, and the degree `n` part of `E` is `M · sq p`
with `M(ρ, b, 1) = ρ`, then `X ≡ D^n ρ p(r, b^2, 1) (mod f)`.
-/

namespace SurfaceCore

open Polynomial

noncomputable section

/-- Evaluation of `P3` at a point of `ℚ[T]^3`. -/
def evQ (x : Fin 3 → Polynomial ℚ) : P3 →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℚ)) x

theorem evQ_smul {h : P3} {j : ℕ} (hh : h.IsHomogeneous j) (s : Polynomial ℚ)
    (x : Fin 3 → Polynomial ℚ) : evQ (fun i => s * x i) h = s ^ j * evQ x h := by
  simp only [evQ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [hh.degree_eq_sum_deg_support hd]
  ring

theorem evQ_congr (I : Polynomial ℚ) (x y : Fin 3 → Polynomial ℚ) (hxy : ∀ i, I ∣ x i - y i)
    (h : P3) : I ∣ evQ x h - evQ y h := by
  have hx : (Ideal.Quotient.mk (Ideal.span {I})).comp (evQ x) =
      (Ideal.Quotient.mk (Ideal.span {I})).comp (evQ y) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evQ]
    · intro i
      simp only [RingHom.comp_apply, evQ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hxy i
  have := congrArg (fun φ : P3 →+* _ => φ h) hx
  simp only [RingHom.comp_apply] at this
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
  exact this

/-- Values at `(ρ, b, 1)` are `x + y ρ` modulo `f^N` when `ρ^2 ≡ r`. -/
theorem evQ_lin (I ρ : Polynomial ℚ) (r b : ℚ) (hρ2 : I ∣ ρ ^ 2 - C r) (h : P3) :
    ∃ x y : ℚ, I ∣ evQ ![ρ, C b, 1] h - (C x + C y * ρ) := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp [evQ]⟩
  | add p q hp hq =>
    obtain ⟨x1, y1, h1⟩ := hp
    obtain ⟨x2, y2, h2⟩ := hq
    refine ⟨x1 + x2, y1 + y2, ?_⟩
    have := dvd_add h1 h2
    rw [map_add]
    convert this using 1
    simp only [map_add]; ring
  | mul_X p i hp =>
    obtain ⟨x1, y1, h1⟩ := hp
    rw [map_mul]
    fin_cases i
    · refine ⟨y1 * r, x1, ?_⟩
      have := dvd_add (dvd_mul_of_dvd_left h1 ρ) (dvd_mul_of_dvd_right hρ2 (C y1))
      convert this using 1
      simp [evQ]; ring
    · refine ⟨x1 * b, y1 * b, ?_⟩
      have := dvd_mul_of_dvd_left h1 (C b)
      convert this using 1
      simp [evQ]; ring
    · refine ⟨x1, y1, ?_⟩
      convert h1 using 1
      simp [evQ]

end

end SurfaceCore
