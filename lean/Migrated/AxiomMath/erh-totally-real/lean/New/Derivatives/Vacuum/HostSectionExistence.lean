import New.Derivatives.Vacuum.RelativeThetaUpperRat
import New.Derivatives.Vacuum.VacuumFromStage

/-!
# The existence statement for the host section

The endpoint `ERH.main_of_thetaModel_hostSection` (`New/Reduction/EndpointInputs.lean`) takes, for
every `P : Parameters k`, a host section with scaled readings that are integral at every prime and
have bounded conjugates. This file names that hypothesis, so that its proof is one declaration that
removes one hypothesis of the endpoint, and records the two facts that make it a genuine target:

* `ERH.HasScaledHostSection P`: there are `b₀ ≠ 0`, a theta function `S` of the host field for the
  lattice `b₀ 𝓞 P.F`, a scalar `lam ≠ 0` and a bound `M` such that every `lam * S.reading y`,
  `y ∈ P.F`, is integral at every prime and has all its conjugates of norm at most `M`.
* `ERH.hasScaledHostSection_rat`: it holds for every `P : Parameters ℚ` (the theta function of the
  curve with complex multiplication by `ℚ(√-d)`, `b₀ = 1`, `lam = 1`): the statement is not empty.
* `ERH.HasScaledHostSection.hasIntegralVacuum`: with a primitive theta model it gives
  `P.HasIntegralVacuum`: it is exactly what the endpoint consumes.

For `[k : ℚ] > 1` the statement is open: it is the algebraicity and integrality, up to one scalar,
of the torsion values of a theta function of the abelian variety with complex multiplication by
`𝓞 P.F` and the type of `P`, together with the description of their conjugates.
-/

open NumberField New

noncomputable section

/-- **The host hypothesis of the endpoint.** There are a nonzero `b₀`, a theta function `S` of the
host field `P.F` for the lattice `b₀ 𝓞 P.F`, a nonzero scalar `lam` and a real `M` such that the
scaled readings `lam * S.reading y`, `y ∈ P.F`, are integral at every prime and all their conjugates
under automorphisms of `ℂ` have norm at most `M`. -/
def ERH.HasScaledHostSection {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) : Prop :=
  ∃ (b₀ : ℕ) (S : ERH.HostSection P b₀) (lam : ℂ) (M : ℝ),
    b₀ ≠ 0 ∧ lam ≠ 0 ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F), ‖ιₚ (lam * S.reading y)‖ ≤ 1) ∧
    (∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (lam * S.reading y)‖ ≤ M)

/-- The host hypothesis holds over `ℚ`. -/
theorem ERH.hasScaledHostSection_rat (P : Parameters ℚ) : ERH.HasScaledHostSection P := by
  obtain ⟨M, hM⟩ := P.exists_ratHostSection_reading_norm_gal_le
  refine ⟨1, P.ratHostSection, 1, M, one_ne_zero, one_ne_zero, fun p _ _ y ↦ ?_, fun σ y ↦ ?_⟩
  · rw [one_mul]
    exact P.ratHostSection_reading_norm_padic_le_one p y
  · rw [one_mul]
    exact hM σ y

/-- The host hypothesis and a primitive theta model give the integral vacuum: this is the use the
endpoint makes of it. -/
theorem ERH.HasScaledHostSection.hasIntegralVacuum {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (h : ERH.HasScaledHostSection P)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (New.ratShift γ (TM s).F_vac 0)‖ = 1) :
    P.HasIntegralVacuum := by
  obtain ⟨b₀, S, lam, M, hb₀, hlam, h_int, h_arch⟩ := h
  exact Parameters.hasIntegralVacuum_of_thetaModel_and_scaled_hostSection S hb₀ hlam h_int h_arch
    TM h_prim

/-- **One stage with bounded conjugate readings gives `ERH.HasScaledHostSection P`** for EVERY
totally real `k` (`erh-25` `exists_hostSection_of_thetaModel` → `erh-30` `HasScaledHostSection`). -/
theorem ERH.hasScaledHostSection_of_stage_bound {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s₀ : ℕ} (M : ERH.ThetaModel P s₀) {M₀ : ℝ}
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀), ‖σ (New.ratShift γ M.F_vac 0)‖ ≤ M₀) :
    ERH.HasScaledHostSection P := by
  obtain ⟨S, ρ, hρ, h_int, h_arch'⟩ := Parameters.exists_hostSection_of_thetaModel M h_arch
  exact ⟨_, S, ρ, _, mul_ne_zero two_ne_zero Module.finrank_pos.ne', hρ, h_int, h_arch'⟩

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel in
/-- **`ActualClassChart` at ONE stage `s₀` gives `ERH.HasScaledHostSection P`** for EVERY
totally real `k` (ZERO Bost, ZERO Colmez, ZERO `BottomCMTransport`, ZERO `M₀`). -/
theorem ERH.hasScaledHostSection_of_oneStage_actualClassChart {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s₀ : ℕ} (M : ERH.ThetaModel P s₀)
    (D : PrincipalThetaModel M.K)
    (par : D.line.picClass.ParallelogramLaw)
    (chart : SignedCharts M.K.val.toRingHom (D.model par) (P.E s₀))
    (hvac : chart.sectionFunction D.section = M.F_vac)
    (fibres : ∀ w : InfinitePlace M.K,
      ActualClassChart P s₀ M.K.val.toRingHom w.embedding (D.model par)
        (BottomCMTransport.canonical P _)) :
    ERH.HasScaledHostSection P := by
  obtain ⟨M₀, hM₀⟩ := Parameters.exists_ratShift_norm_le_of_actualClassChart M D par chart hvac fibres
  exact ERH.hasScaledHostSection_of_stage_bound M hM₀

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel in
/-- **`ActualClassDivisor` at ONE stage `s₀` gives `ERH.HasScaledHostSection P`** for EVERY
totally real `k`. -/
theorem ERH.hasScaledHostSection_of_oneStage_actualClassDivisor {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s₀ : ℕ} (M : ERH.ThetaModel P s₀)
    (D : PrincipalThetaModel M.K)
    (par : D.line.picClass.ParallelogramLaw)
    (chart : SignedCharts M.K.val.toRingHom (D.model par) (P.E s₀))
    (hvac : chart.sectionFunction D.section = M.F_vac)
    (fibres : ∀ w : InfinitePlace M.K,
      ActualClassDivisor P s₀ M.K.val.toRingHom w.embedding (D.model par) D.section
        (BottomCMTransport.canonical P _)) :
    ERH.HasScaledHostSection P :=
  ERH.hasScaledHostSection_of_oneStage_actualClassChart M D par chart hvac
    (fun w ↦ (fibres w).toFibreChart D.isSection)
