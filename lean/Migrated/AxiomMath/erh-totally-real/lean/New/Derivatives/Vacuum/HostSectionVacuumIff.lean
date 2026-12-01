import New.Derivatives.Vacuum.VacuumFromHostAlgebraic
import New.Derivatives.Vacuum.HostSectionAnalytic

/-!
# The integral vacuum is a statement about the host field

For `P : New.Parameters k`, `k` totally real, the input `P.HasIntegralVacuum` of `ERH.main` is
equivalent to a statement about the host field `P.F = k(√-δ)` alone, with no stage of the tower, no
integrality, no unit reading and no bound:

* `New.Parameters.hasIntegralVacuum_iff_exists_hostSection_isAlgebraic`: `P.HasIntegralVacuum` if
  and only if SOME theta function of the host field (`ERH.HostSection P b₀`, `b₀ ≠ 0`) has, up to
  one nonzero scalar, algebraic readings at the points of `P.F`.
* `New.Parameters.hasIntegralVacuum_iff_hasScaledHostSection`: the same with Team C's
  `ERH.HasScaledHostSection P` (integral readings with bounded conjugates) on the right.

The type of host theta functions is inhabited for every totally real `k`
(`ERH.exists_hostSection`, `HostSectionAnalytic.lean`), so the right-hand sides quantify over a
nonempty family; they hold if and only if the readings of one such function are algebraic, which is
what an algebraic model of the torus of `P.F` with its line and one section gives.

Proofs: `←` is `New.Parameters.hasIntegralVacuum_of_hostSection_isAlgebraic` (a number that is
integral at every place above one prime is algebraic); `→` is
`ERH.hasScaledHostSection_of_torsionReadings` applied to the integral readings of the stage `0`.
-/

open NumberField Complex

noncomputable section

namespace New.Parameters

open Space WeilData

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **The integral vacuum is equivalent to the host hypothesis** `ERH.HasScaledHostSection P`:
a theta function of the host field whose scaled readings are integral at every prime with bounded
conjugates. -/
theorem hasIntegralVacuum_iff_hasScaledHostSection :
    P.HasIntegralVacuum ↔ ERH.HasScaledHostSection P := by
  constructor
  · rintro ⟨C, h⟩
    obtain ⟨c, hc, h_int, -, -⟩ := h 0
    refine ERH.hasScaledHostSection_of_torsionReadings (s₀ := 0) hc fun p _ _ γ ↦ ?_
    obtain ⟨x, hx⟩ := (Space.range_mul_vacElem_eq_range_ratShift c).symm.subset ⟨γ, rfl⟩
    dsimp only at hx
    rw [← hx]
    exact h_int p x
  · rintro ⟨b₀, S, lam, M, hb₀, hlam, h_int, -⟩
    refine hasIntegralVacuum_of_hostSection_isAlgebraic S hb₀ hlam fun y ↦ ?_
    exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp ι⟩
      exact h_int 2 y

/-- **The integral vacuum is equivalent to the algebraicity of the readings of one theta function
of the host field**, up to one scalar. -/
theorem hasIntegralVacuum_iff_exists_hostSection_isAlgebraic :
    P.HasIntegralVacuum ↔
      ∃ (b₀ : ℕ) (S : ERH.HostSection P b₀) (lam : ℂ), b₀ ≠ 0 ∧ lam ≠ 0 ∧
        ∀ y : P.F, IsAlgebraic ℚ (lam * S.reading y) := by
  constructor
  · intro h
    obtain ⟨b₀, S, lam, M, hb₀, hlam, h_int, -⟩ := hasIntegralVacuum_iff_hasScaledHostSection.1 h
    refine ⟨b₀, S, lam, hb₀, hlam, fun y ↦ ?_⟩
    exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp ι⟩
      exact h_int 2 y
  · rintro ⟨b₀, S, lam, hb₀, hlam, h_alg⟩
    exact hasIntegralVacuum_of_hostSection_isAlgebraic S hb₀ hlam h_alg

/-- The family over which the two equivalences quantify is not empty: a theta function of the host
field exists for every totally real base field. -/
theorem exists_hostSection_ne_zero (P : Parameters k) :
    ∃ b₀ : ℕ, b₀ ≠ 0 ∧ Nonempty (ERH.HostSection P b₀) :=
  ERH.exists_hostSection P

end New.Parameters
