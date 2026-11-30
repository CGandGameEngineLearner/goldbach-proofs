import New.Derivatives.Vacuum.MarkedJetIntegrality
import New.Derivatives.Vacuum.StandardDataProducts

/-! # Rational translates for the all-prime marked derivative bound

The integral model evaluates a section at rational torsion points. A generator
of the finite standard module has an adelic translation parameter integral
above the reading prime after multiplication by the level. Approximation
preserves its Heisenberg action up to a root of unity and supplies a rational
denominator prime to the reading. Its adjoint can therefore be removed from
each monomial derivative without changing the norm.
-/

noncomputable section

namespace New.Parameters

open NumberField MvPowerSeries Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
  {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)

/-- A rational factor prime to the reading does not affect a marked monomial jet, in any degree. -/
theorem norm_jet_markedDerivativeScale_natCast_mul (t : P.Φ s → ℂ) (δ : 𝓞 (P.E s))
    (D b : ℕ) (hb : p.Coprime b) (f : 𝒮 V) (α : P.Φ s × n →₀ ℕ) :
    ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1)
      (V.jetSeriesPi (markedDerivativeScale t ((b : 𝓞 (P.E s)) * δ) D) f))‖ =
    ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1)
      (V.jetSeriesPi (markedDerivativeScale t δ D) f))‖ := by
  have hs : markedDerivativeScale t ((b : 𝓞 (P.E s)) * δ) D =
      fun τ ↦ (b : ℂ) * markedDerivativeScale t δ D τ := by
    ext τ
    simp [markedDerivativeScale, mul_left_comm, mul_comm]
  rw [hs, V.jetSeriesPi_mul_eq_rescale, jet_monomial, jet_monomial, coeff_rescale]
  simp [Finsupp.prod, norm_mul, norm_prod, norm_pow, hb.norm_natCast_eq_one ℂ_[p]]

/-- To bound the generators of the local standard module it suffices to test the rational
translates at a globally clearing adjoint. The lattice in the hypothesis uses the physical
finite image, including its Weil idele. -/
theorem integralMarkedTranslateDerivatives_of_rational
    {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)} {D : ℕ}
    (hrat : ∀ (γ : n → P.E s) (b : ℕ), p.Coprime b →
      (∀ i, finiteImage id (b * ((δ : P.E s) * γ i)) ∈ Ô (P.E s)) →
      ∀ α : P.Φ s × n →₀ ℕ, ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1)
        (V.jetSeriesPi (markedDerivativeScale t ((b : 𝓞 (P.E s)) * δ) D)
          (V.ϱ (finVec (finiteImage γ)) (P.intVacuum V))))‖ ≤ 1) :
    IntegralMarkedTranslateDerivatives (p := p) V t δ D := by
  intro x hx α
  have hf : P.intVacuum V ∈ V.finitePart := V.finitePart.smul_mem _ V.vacElem_mem_finitePart
  obtain ⟨γ, b, heq, hb, hγ⟩ := exists_rho_finiteImage_eq_and_coprime_mul_mem hf hx
  obtain ⟨c, hc, h_op⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  have hphase : ‖ιₚ c‖ = 1 := (ιₚ.isOfFinOrder hc).norm_eq_one
  have bound := hrat γ b hb hγ α
  rw [norm_jet_markedDerivativeScale_natCast_mul V t δ D b hb] at bound
  simpa only [h_op, _root_.smul_apply, ← heq, map_smul, smul_eq_mul, map_mul, norm_mul,
    hphase, one_mul] using bound

/-- Geometric frame equations for rational torsion translates after clearing the point
into the physical lattice. The adjoint used for the Taylor chart includes the same `b`. -/
def RationalMarkedFramesAt (t : P.Φ s → ℂ) (δ : 𝓞 (P.E s)) (D : ℕ) : Prop :=
  ∀ (γ : n → P.E s) (b : ℕ), p.Coprime b →
    (∀ i, finiteImage id (b * ((δ : P.E s) * γ i)) ∈ Ô (P.E s)) →
    Nonempty (IntegralFrameFactorization
      ((V.jetSeriesPi (markedDerivativeScale t ((b : 𝓞 (P.E s)) * δ) D)
        (V.ϱ (finVec (finiteImage γ)) (P.intVacuum V))).map ιₚ))

/-- Factorizations of the rational translated sections in the globally cleared charts
give integral jets on every adelic generator at this reading, including level primes. -/
theorem integralMarkedTranslateDerivatives_of_rationalFrames
    {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)} {D : ℕ}
    (hframe : RationalMarkedFramesAt (p := p) V t δ D) :
    IntegralMarkedTranslateDerivatives (p := p) V t δ D := by
  apply integralMarkedTranslateDerivatives_of_rational
  intro γ b hb hγ α
  obtain ⟨A⟩ := hframe γ b hb hγ
  rw [New.map_jet, MvPolynomial.map_monomial, map_one]
  simpa only [MvPolynomial.map_monomial, map_one] using
    A.norm_jet_le_one (φ := (valRingCp p).subtype) (fun a ↦ a.property) (MvPolynomial.monomial α 1)

end New.Parameters
