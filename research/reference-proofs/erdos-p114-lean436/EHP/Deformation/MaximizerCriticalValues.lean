module

public import EHP.Deformation.FixedLevelDeformation
public import EHP.Deformation.EqualityVelocity
public import EHP.Deformation.LengthIncrease

@[expose] public section

noncomputable section

open Polynomial Metric Set MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- An off-circle critical value gives a strict increase in the actual
Hausdorff length, among centered monic polynomials of the same degree. -/
theorem exists_longer_centered_near_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1)
    (s : Set (Fin n → ℂ)) (hs : s ∈ 𝓝 (Polynomial.toFn n p)) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      Polynomial.toFn n q ∈ s ∧ length p < length q := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨S, hS⟩ := exists_equality_target p hn0
  have hSunit : ∀ v ∈ S, ‖v‖ = 1 := fun v hv => ((hS v).mp hv).2
  have hScover : ∀ a, IsCriticalPoint p a → ‖p.eval a‖ = 1 → p.eval a ∈ S := by
    intro a ha ha1
    exact (hS _).mpr ⟨⟨a, ha, rfl⟩, ha1⟩
  let G := equalityTarget S
  have hGp : G.comp p ≠ 0 := equalityTarget_comp_ne_zero S p hn0
  have hG : G ≠ 0 := by
    intro he
    exact hGp (by rw [he, zero_comp])
  obtain ⟨N, D, d, hN, hD, hcop, _, _⟩ :=
    exists_reduced_polynomial_fraction (G.comp p) p.derivative (derivative_ne_zero.mpr hn0.ne')
  have hN0 : N ≠ 0 := left_ne_zero_of_mul (hN ▸ hGp)
  obtain ⟨R, hR, V, F, Ψ, hV, hcurve, hF0, hF, hΨ0, hΨa, hΨi, hJ, hJ0, hJne, hcomp, hJ1, hcoeff⟩ :=
    exists_fixed_level_deformation n hn p G N D hp hd hc hG hN0
      (equality_reduced_denominator_on_lemniscate p hn0 S hScover N D d hN hD hcop)
      (equality_reduced_field_identity p S N D d hN hD)
  have hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
    have he : (∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
        ∫⁻ z in lemniscate p, ENNReal.ofReal
          (‖deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z‖ ^ 2)
            ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
      intro z hz
      dsimp only
      rw [hJ1 z (hcurve hz)]
    rw [he]
    exact equality_velocity_energy_pos p hn0 S hSunit N D d (G.comp p / p.derivative)
      hN hD hcop ζ hζ hoff
  have hFs : s ∈ 𝓝 (Polynomial.toFn n (F 0)) := by simpa only [hF0] using hs
  have hnear := (hcoeff.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).eventually hFs
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_ball.mem_iff.mp hnear
  let r := min (R / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hδ)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨t, ht, hlong⟩ := exists_length_increase_of_analytic_variation p hn0 F Ψ V hcurve
    R r hr hrR hΨa hΨi
    (fun z hz => hJ z (hcurve hz)) (fun z hz => hJ0 z (hcurve hz))
    (fun t ht z hz => hJne t ht z (hcurve hz)) (by
      intro t ht z hz
      change ‖(F t).eval (Ψ t z)‖ = 1
      rw [hcomp t ht z (hcurve hz)]
      exact hz) hpos
  have htR : t ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall ht)
  exact ⟨F t, (hF t htR).1, (hF t htR).2.1, (hF t htR).2.2,
    hδsub (closedBall_subset_ball hrδ (sphere_subset_closedBall ht)), hlong⟩

theorem exists_longer_centered_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧ length p < length q := by
  obtain ⟨q, hq, hdq, hcq, _, hlong⟩ := exists_longer_centered_near_of_off_circle_critical
    n hn p hp hd hc ζ hζ hoff univ (univ_mem : univ ∈ 𝓝 (Polynomial.toFn n p))
  exact ⟨q, hq, hdq, hcq, hlong⟩

theorem isCriticalPoint_comp_translate (p : ℂ[X]) (a ζ : ℂ) :
    IsCriticalPoint (p.comp (X + C a)) (ζ - a) ↔ IsCriticalPoint p ζ := by
  simp only [IsCriticalPoint, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]

/-- Centering removes no off-circle critical value and preserves length,
so the strict improvement applies to arbitrary monic polynomials. -/
theorem exists_longer_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ length p < length q := by
  obtain ⟨hpc, hdc, hcc, hlc⟩ := centeredPolynomial_spec p hp (by omega)
  have hζc : IsCriticalPoint (centeredPolynomial p) (ζ - centeringShift p) :=
    (isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ
  have heval : (centeredPolynomial p).eval (ζ - centeringShift p) = p.eval ζ := by
    simp only [centeredPolynomial, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  obtain ⟨q, hq, hdq, _, hlong⟩ := exists_longer_centered_of_off_circle_critical n hn
    (centeredPolynomial p) hpc (hdc.trans hd) hcc (ζ - centeringShift p) hζc (by simpa only [heval] using hoff)
  exact ⟨q, hq, hdq, by simpa only [hlc] using hlong⟩

/-- Every global maximizer has all its finite critical values on the unit
circle. This is a necessary condition; it does not assert existence of a
maximizer or prove that its critical values coincide. -/
theorem critical_values_on_unit_circle_of_maximal
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hmax : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) :
    ∀ v ∈ criticalValues p, ‖v‖ = 1 := by
  rintro v ⟨ζ, hζ, rfl⟩
  by_contra hoff
  obtain ⟨q, hq, hdq, hlong⟩ := exists_longer_of_off_circle_critical n hn p hp hd ζ hζ hoff
  exact (not_lt_of_ge (hmax q hq hdq)) hlong

end EHP
