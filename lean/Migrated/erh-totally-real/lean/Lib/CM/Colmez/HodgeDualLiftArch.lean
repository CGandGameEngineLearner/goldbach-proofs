import Mathlib.Analysis.Complex.Basic

/-!
# The archimedean comparison of Theorem 2.2 from the two tangent entries

At one embedding `σ`, let the tangent entries `c`, `c'` of a homomorphism `A → B` and of its dual
`B' → A'` be given by lifts `φ`, `φ'` to the uniformising spaces
(`New.Arakelov.tangent_entry_of_family_lift`):

`t_B · σ(c) = φ · t_A`,  `t_{A'} · σ(c') = φ' · t_{B'}`.

If `|φ'| = |φ|` — the lift of the dual is the complex conjugate of the lift,
`hodgePeriodPairing_diagonal_adjoint` — then

`|t_B| |t_{B'}| |σ(c)| = |t_A| |t_{A'}| |σ(c')|`  (`norm_mul_norm_mul_norm_eq_of_lift_entries`),

the hypothesis `harch` of `hodgeMarkedHeight_eq_of_cm_lifts` at `σ`.
-/

namespace New.Arakelov

/-- **The archimedean comparison from the two tangent entries.** -/
theorem norm_mul_norm_mul_norm_eq_of_lift_entries {tA tA' tB tB' sc sc' φ φ' : ℂ}
    (h1 : tB * sc = φ * tA) (h2 : tA' * sc' = φ' * tB') (hφ : ‖φ'‖ = ‖φ‖) :
    ‖tB‖ * ‖tB'‖ * ‖sc‖ = ‖tA‖ * ‖tA'‖ * ‖sc'‖ := by
  have e1 : ‖tB‖ * ‖sc‖ = ‖φ‖ * ‖tA‖ := by rw [← norm_mul, h1, norm_mul]
  have e2 : ‖tA'‖ * ‖sc'‖ = ‖φ‖ * ‖tB'‖ := by rw [← norm_mul, h2, norm_mul, hφ]
  calc ‖tB‖ * ‖tB'‖ * ‖sc‖ = ‖tB'‖ * (‖tB‖ * ‖sc‖) := by ring
    _ = ‖tB'‖ * (‖φ‖ * ‖tA‖) := by rw [e1]
    _ = ‖tA‖ * (‖φ‖ * ‖tB'‖) := by ring
    _ = ‖tA‖ * (‖tA'‖ * ‖sc'‖) := by rw [e2]
    _ = ‖tA‖ * ‖tA'‖ * ‖sc'‖ := by ring

end New.Arakelov
